import sys
import json
import logging
import aiohttp
import asyncio
import re
import pandas as pd
import os
import time
import base64
import shutil
import ssl
import threading
from pathlib import Path
import concurrent.futures
from functools import partial
from PyQt6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout,
                            QHBoxLayout, QLabel, QLineEdit, QSpinBox, QPushButton,
                            QFileDialog, QListWidget, QTableWidget, QTableWidgetItem,
                            QHeaderView, QDialog, QTextEdit, QComboBox, QCheckBox, QListWidgetItem,
                            QTreeWidget, QTreeWidgetItem, QMenu, QInputDialog, QMessageBox,
                            QSplitter, QPlainTextEdit, QGroupBox, QGridLayout, QScrollArea,
                            QFrame, QProgressBar, QTabWidget, QAbstractItemView, QStyledItemDelegate, QStyle)
from PyQt6.QtCore import Qt, pyqtSignal, QObject, QTimer, QSize, pyqtSlot
from PyQt6.QtGui import QPixmap, QImage, QFont, QPalette, QColor, QIcon, QTextOption

# 导入查找替换对话框
from find_replace_dialog import FindReplaceDialog

# 导入声音播放模块
try:
    import winsound  # Windows系统声音
except ImportError:
    winsound = None

try:
    import subprocess  # 跨平台声音播放
except ImportError:
    subprocess = None

# === 统一状态机系统 ===
from enum import Enum
from typing import Dict, Set, Optional, Tuple

# === 阶段完成守卫常量 ===
class DoneGuardReason:
    """阶段完成守卫原因常量"""
    PROCESSED_MISMATCH = "processed_mismatch"
    OPEN_JOBS_REMAIN = "open_jobs_remain"
    ALREADY_EMITTED = "already_emitted"
    CONDITIONS_MET = "conditions_met"

class CleanupReason:
    """上下文清理理由常量"""
    DOWNLOAD_SUCCESS = "download_success"
    DOWNLOAD_FAILED = "download_failed"
    TASK_CANCELED = "task_canceled"
    PHASE_COMPLETE = "phase_complete"

class GenerationState(Enum):
    """生成流程状态机枚举 - 四段式流转"""
    WAITING = "等待中"
    GENERATING = "生成中"
    DOWNLOADING = "下载中"
    SUCCESS = "成功"
    FAILED = "失败"

class Phase(Enum):
    """生成阶段枚举"""
    HEAD = "head"
    TAIL = "tail"

# 状态转移合法性表 - 只允许正向流转
VALID_TRANSITIONS: Dict[GenerationState, Set[GenerationState]] = {
    GenerationState.WAITING: {GenerationState.GENERATING, GenerationState.FAILED},
    GenerationState.GENERATING: {GenerationState.DOWNLOADING, GenerationState.FAILED},
    GenerationState.DOWNLOADING: {GenerationState.SUCCESS, GenerationState.FAILED},
    GenerationState.SUCCESS: set(),  # 终态 - 不允许转移
    GenerationState.FAILED: set()    # 终态 - 不允许转移
}

def is_valid_transition(from_state: GenerationState, to_state: GenerationState) -> bool:
    """检查状态转移是否合法"""
    return to_state in VALID_TRANSITIONS[from_state]

def get_state_from_text(text: str) -> Optional[GenerationState]:
    """从文本获取状态枚举值"""
    state_map = {
        "等待中": GenerationState.WAITING,
        "生成中": GenerationState.GENERATING,
        "下载中": GenerationState.DOWNLOADING,
        "成功": GenerationState.SUCCESS,
        "失败": GenerationState.FAILED
    }
    return state_map.get(text)

def get_text_from_state(state: GenerationState) -> str:
    """从状态枚举值获取文本"""
    return state.value

# === BatchLifecycleController 事件系统 ===
from dataclasses import dataclass
from typing import Optional, Any
from threading import Lock

@dataclass
class BatchEvent:
    """批量生命周期事件基类"""
    job_id: str
    phase: str
    batch_id: str
    timestamp: float = None

    def __post_init__(self):
        if self.timestamp is None:
            self.timestamp = time.time()

@dataclass
class ProgressEvent(BatchEvent):
    """进度事件"""
    status: str = "生成中"

@dataclass
class UrlExtractedEvent(BatchEvent):
    """URL提取事件"""
    image_url: str = ""

@dataclass
class CloseEvent(BatchEvent):
    """结束事件（成功或失败）"""
    success: bool = True
    error_msg: str = ""
    image_url: str = ""
    absolute_path: str = ""

class BatchLifecycleController:
    """批量生命周期控制器 - 集中管理批量生成状态"""

    def __init__(self, main_window):
        self.main_window = main_window
        self.ui_invoker = main_window.ui_invoker

        # 批次状态 - 单一真源
        self._batch_state = {
            'batch_id': None,
            'total': 0,
            'processed': 0,
            'success': 0,
            'failed': 0,
            'open_jobs': 0,
            'done_emitted': False,
            'is_generating': False,
            'phase': None
        }

        # 作业级状态跟踪
        self._job_states = {}  # job_id -> {'state': GenerationState, 'retries': int, 'lock': Lock}
        self._job_locks = {}   # job_id -> Lock
        self._global_lock = Lock()

        # 事件去重 - 防止重复CloseEvent
        self._emitted_close_events = set()  # (batch_id, phase, job_id)

        logging.info("[BATCH-CONTROLLER] 批量生命周期控制器初始化完成")

    def start_batch(self, phase: str, total: int, batch_id: str):
        """开始新批次"""
        with self._global_lock:
            # 防止重复入
            if self._batch_state['is_generating']:
                logging.warning(f"[BTN-GUARD] 批量生成进行中，阻止重入 - phase={phase}")
                return False

            # 重置批次状态
            # [FIXED] 根据实际存在的作业数初始化open_jobs
            actual_open_jobs = len(self.main_window.job_context_map)
            self._batch_state.update({
                'batch_id': batch_id,
                'total': total,
                'processed': 0,
                'success': 0,
                'failed': 0,
                'open_jobs': actual_open_jobs,  # 使用实际作业数而不是0
                'done_emitted': False,
                'is_generating': True,
                'phase': phase
            })

            logging.info(f"[BATCH-START] open_jobs初始化: {actual_open_jobs} (基于现有作业上下文)")

            # 清空作业状态
            self._job_states.clear()
            self._job_locks.clear()
            self._emitted_close_events.clear()

            # 禁用按钮
            self.ui_invoker.update_status_signal.emit(-1, "batch_start", phase)

            logging.info(f"[BATCH-START] 批次开始 - batch_id={batch_id}, phase={phase}, total={total}")
            print(f"[BATCH-START] [NEW] 批次开始 - {phase}, 总计: {total}")

            return True

    def apply(self, event: BatchEvent):
        """应用事件 - 串行化处理每个作业的事件"""
        job_id = event.job_id

        # 获取作业锁，确保串行处理
        if job_id not in self._job_locks:
            self._job_locks[job_id] = Lock()

        with self._job_locks[job_id]:
            self._apply_event_locked(event)

    def _apply_event_locked(self, event: BatchEvent):
        """在作业锁内应用事件"""
        job_id = event.job_id
        phase = event.phase
        batch_id = event.batch_id

        # 初始化作业状态（如需要）
        if job_id not in self._job_states:
            self._job_states[job_id] = {
                'state': GenerationState.WAITING,
                'retries': 3,  # 默认重试次数
                'lock': Lock()
            }

        job_state = self._job_states[job_id]
        current_state = job_state['state']

        # 事件类型处理
        if isinstance(event, ProgressEvent):
            self._handle_progress_event(event, job_state, current_state)
        elif isinstance(event, UrlExtractedEvent):
            self._handle_url_extracted_event(event, job_state, current_state)
        elif isinstance(event, CloseEvent):
            self._handle_close_event(event, job_state, current_state, batch_id, phase)

        # 检查批次完成条件
        self._check_batch_completion()

    def _handle_progress_event(self, event: ProgressEvent, job_state: dict, current_state: GenerationState):
        """处理进度事件"""
        if current_state == GenerationState.WAITING:
            # 自动补齐：WAITING -> GENERATING
            logging.info(f"[FSM-AUTOORDER] enforced seq: waiting->generating - job_id={event.job_id}")
            job_state['state'] = GenerationState.GENERATING
            self._update_job_ui(event.job_id, "生成中", event.phase)
        elif current_state == GenerationState.GENERATING:
            # 正常进度更新
            self._update_job_ui(event.job_id, event.status, event.phase)

    def _handle_url_extracted_event(self, event: UrlExtractedEvent, job_state: dict, current_state: GenerationState):
        """处理URL提取事件"""
        if current_state in [GenerationState.WAITING, GenerationState.GENERATING]:
            # 自动补齐到下载中
            if current_state == GenerationState.WAITING:
                logging.info(f"[FSM-AUTOORDER] enforced seq: waiting->generating - job_id={event.job_id}")
                job_state['state'] = GenerationState.GENERATING

            logging.info(f"[FSM-AUTOORDER] enforced seq: generating->downloading - job_id={event.job_id}")
            job_state['state'] = GenerationState.DOWNLOADING
            self._update_job_ui(event.job_id, "下载中", event.phase)

            # [DL-SUBMIT] 提交下载任务
            if event.image_url:
                logging.info(f"[DL-SUBMIT] 提交下载任务 - job_id={event.job_id}, phase={event.phase}, url={event.image_url[:50]}...")
                self.main_window._schedule_download_with_callback(event.image_url, event.job_id, "", event.phase)
                print(f"[DL-SUBMIT] 📥 下载任务已提交 - job_id={event.job_id}")
            else:
                logging.warning(f"[DL-SUBMIT] skip_reason=no_url - job_id={event.job_id}, phase={event.phase}")
                print(f"[DL-SUBMIT] ⏭️ 跳过下载 - 无有效URL - job_id={event.job_id}")

    def _handle_close_event(self, event: CloseEvent, job_state: dict, current_state: GenerationState, batch_id: str, phase: str):
        """处理结束事件"""
        # [CLOSE-ENTRY] CloseEvent处理入口审计
        logging.info(f"[CLOSE-ENTRY] CloseEvent入口 - job_id={event.job_id}, phase={phase}, success={event.success}")
        logging.info(f"[CLOSE-ENTRY] CloseEvent参数 - absolute_path={event.absolute_path[:50] if event.absolute_path else 'None'}, image_url={event.image_url[:50] if event.image_url else 'None'}")

        # 事件去重检查
        close_key = (batch_id, phase, event.job_id)
        if close_key in self._emitted_close_events:
            logging.info(f"[EVENT] dedup dropped=true - job_id={event.job_id}, phase={phase}")
            return

        self._emitted_close_events.add(close_key)

        # 自动补齐合法路径
        if current_state == GenerationState.WAITING:
            logging.info(f"[FSM-AUTOORDER] enforced seq: waiting->generating->downloading - job_id={event.job_id}")
            job_state['state'] = GenerationState.GENERATING
            # 继续到下一个状态

        if job_state['state'] == GenerationState.GENERATING:
            logging.info(f"[FSM-AUTOORDER] enforced seq: generating->downloading - job_id={event.job_id}")
            job_state['state'] = GenerationState.DOWNLOADING

        # 更新最终状态 - 使用absolute_path而不是image_url
        if event.success:
            job_state['state'] = GenerationState.SUCCESS
            # [PATH-FIX] 使用绝对路径而不是URL进行UI更新
            image_path_for_ui = event.absolute_path if event.absolute_path else event.image_url

            # [PATH-AUDIT] CloseEvent路径选择审计
            logging.info(f"[PATH-AUDIT-CLOSE] CloseEvent路径选择: absolute_path={event.absolute_path[:50] if event.absolute_path else 'None'}, image_url={event.image_url[:50] if event.image_url else 'None'}, final_choice={image_path_for_ui[:50]}")

            self._update_job_ui(event.job_id, "成功", phase, image_path_for_ui)
            logging.info(f"[PATH-FIX] UI更新使用路径: {image_path_for_ui[:50]}... - job_id={event.job_id}, phase={phase}")
        else:
            job_state['state'] = GenerationState.FAILED
            self._update_job_ui(event.job_id, "失败", phase, error_msg=event.error_msg)

        # 更新批次统计
        with self._global_lock:
            self._batch_state['processed'] += 1
            # [FIXED] 使用实际作业数而不是递减计数，避免负数
            actual_open_jobs = len(self.main_window.job_context_map)
            self._batch_state['open_jobs'] = actual_open_jobs

            if event.success:
                self._batch_state['success'] += 1
            else:
                self._batch_state['failed'] += 1

            # 统一计数日志
            stats = self._batch_state
            logging.info(f"[BATCH-COUNTER] processed={stats['processed']}, success={stats['success']}, failed={stats['failed']}, total={stats['total']}, open_jobs={stats['open_jobs']} (synced from context_map)")

    def _update_job_ui(self, job_id: str, status: str, phase: str, image_path: str = "", error_msg: str = ""):
        """更新UI和行数据模型"""
        # [UI-ENTRY] UI更新函数入口审计
        logging.info(f"[UI-ENTRY] _update_job_ui入口 - job_id={job_id}, phase={phase}, status={status}, image_path={image_path[:50] if image_path else 'None'}")

        # 获取行号和场景数据
        context = self.main_window.get_job_context(job_id)
        if not context:
            logging.warning(f"[UI-UPDATE] 找不到job_id={job_id}的上下文")
            return

        index, phase_ctx, target_scene, original_prompt = context

        # [SCENE-AUDIT] 场景数据审计 - 记录当前状态
        logging.info(f"[SCENE-AUDIT] 场景数据当前状态 - row={index}, head_status={target_scene.head_status}, tail_status={target_scene.tail_status}")
        logging.info(f"[SCENE-AUDIT] 场景数据当前路径 - head_image={target_scene.head_image[:50] if target_scene.head_image else 'None'}, tail_image={target_scene.tail_image[:50] if target_scene.tail_image else 'None'}")

        # [STATE-UPDATE] 更新场景数据模型
        logging.info(f"[STATE-UPDATE] 更新行数据 - row={index}, phase={phase}, status={status}, job_id={job_id}")

        if phase == "head":
            old_status = target_scene.head_status
            old_image = target_scene.head_image
            # [STATE-AUDIT] 状态流转审计
            logging.info(f"[STATE-AUDIT] 首帧状态流转: {old_status} -> {status} - row={index}, job_id={job_id}")
            logging.info(f"[STATE-AUDIT] 首帧路径变更前: {old_image[:50] if old_image else 'None'} -> 拟变更: {image_path[:50] if image_path else 'None'} - row={index}")
            target_scene.head_status = status
            logging.info(f"[STATE-UPDATE] 首帧状态更新: {old_status} -> {status} - row={index}")

            # 更新图片路径（如需要）
            if image_path and status == "成功":
                logging.info(f"[PATH-UPDATE] 首帧路径更新执行: {old_image[:50] if old_image else 'None'} -> {image_path[:50]} - row={index}")
                target_scene.head_image = image_path
                logging.info(f"[STATE-UPDATE] 首帧图片路径更新: {image_path[:50]}... - row={index}")
                # [PATH-VERIFICATION] 立即验证路径是否已更新
                logging.info(f"[PATH-VERIFICATION] 首帧路径更新后验证: {target_scene.head_image[:50] if target_scene.head_image else 'None'} - row={index}")
            elif image_path:
                # [PATH-AUDIT] 非成功状态但传入图片路径的审计
                logging.info(f"[PATH-AUDIT] 非成功状态传入图片路径，跳过更新: status={status}, path={image_path[:50]}... - row={index}")

        elif phase == "tail":
            old_status = target_scene.tail_status
            old_image = target_scene.tail_image
            # [STATE-AUDIT] 状态流转审计
            logging.info(f"[STATE-AUDIT] 尾帧状态流转: {old_status} -> {status} - row={index}, job_id={job_id}")
            logging.info(f"[STATE-AUDIT] 尾帧路径变更前: {old_image[:50] if old_image else 'None'} -> 拟变更: {image_path[:50] if image_path else 'None'} - row={index}")
            target_scene.tail_status = status
            logging.info(f"[STATE-UPDATE] 尾帧状态更新: {old_status} -> {status} - row={index}")

            # 更新图片路径（如需要）
            if image_path and status == "成功":
                logging.info(f"[PATH-UPDATE] 尾帧路径更新执行: {old_image[:50] if old_image else 'None'} -> {image_path[:50]} - row={index}")
                target_scene.tail_image = image_path
                logging.info(f"[STATE-UPDATE] 尾帧图片路径更新: {image_path[:50]}... - row={index}")
                # [PATH-VERIFICATION] 立即验证路径是否已更新
                logging.info(f"[PATH-VERIFICATION] 尾帧路径更新后验证: {target_scene.tail_image[:50] if target_scene.tail_image else 'None'} - row={index}")
            elif image_path:
                # [PATH-AUDIT] 非成功状态但传入图片路径的审计
                logging.info(f"[PATH-AUDIT] 非成功状态传入图片路径，跳过更新: status={status}, path={image_path[:50]}... - row={index}")

        # 更新错误信息
        if error_msg:
            target_scene.error_msg = error_msg
            logging.info(f"[STATE-UPDATE] 错误信息更新: {error_msg[:50]}... - row={index}")
        elif status == "成功":
            target_scene.error_msg = ""
            logging.info(f"[STATE-UPDATE] 错误信息清空 - row={index}")

        # 更新UI显示
        self.ui_invoker.update_status_signal.emit(index, status, error_msg)

        # 更新图片（如需要）
        if image_path and status == "成功":
            self.ui_invoker.update_thumbnail_signal.emit(index, image_path, job_id)

        # 刷新行显示
        self.ui_invoker.refresh_row_signal.emit(index)

    def _check_batch_completion(self):
        """检查批次完成条件"""
        with self._global_lock:
            state = self._batch_state

            # 完成条件：已处理数等于总数，且没有开放任务，且未完成事件已发射
            if (state['processed'] == state['total'] and
                state['open_jobs'] == 0 and
                not state['done_emitted'] and
                state['is_generating']):

                # 标记完成已发射
                state['done_emitted'] = True
                state['is_generating'] = False

                # 打印统一的完成日志
                logging.info(f"[BATCH-DONE] 批次完成 - batch_id={state['batch_id']}, phase={state['phase']}, "
                           f"processed={state['processed']}, success={state['success']}, failed={state['failed']}")
                print(f"[BATCH-DONE] [DONE] 批次完成 - {state['phase']}, 成功:{state['success']}, 失败:{state['failed']}")

                # 启用按钮
                self.ui_invoker.update_status_signal.emit(-1, "batch_done", state['phase'])

                # 明确记录按钮复位日志
                logging.info(f"[BTN] set_enabled(true) by=batch_done - phase={state['phase']}")
                print(f"[BTN] [DONE] 按钮复位完成 - phase={state['phase']} (由批次完成触发)")

                # 播放完成音效
                self.main_window.play_completion_sound()

    def is_batch_active(self) -> bool:
        """检查批次是否活跃"""
        with self._global_lock:
            return self._batch_state['is_generating']

    def get_batch_stats(self) -> dict:
        """获取批次统计"""
        with self._global_lock:
            return self._batch_state.copy()

def get_app_path():
    """获取应用程序路径，支持打包后的exe"""
    if getattr(sys, 'frozen', False):
        return Path(sys.executable).parent
    else:
        return Path(__file__).parent

APP_PATH = get_app_path()
IMAGES_PATH = APP_PATH / 'images'

def setup_ssl_context():
    """设置SSL上下文，解决证书验证问题"""
    try:
        # 创建SSL上下文
        ssl_context = ssl.create_default_context()
        
        # 针对macOS系统的特殊处理
        if sys.platform == "darwin":  # macOS
            try:
                # 尝试加载系统证书
                import certifi
                ssl_context.load_verify_locations(certifi.where())
                logging.info("已加载macOS系统证书")
            except ImportError:
                logging.info("certifi库未安装，跳过证书加载")
        
        # 为了兼容性，禁用主机名检查和证书验证
        ssl_context.check_hostname = False
        ssl_context.verify_mode = ssl.CERT_NONE
        
        logging.info("SSL上下文已配置 (跳过证书验证)")
        return ssl_context
        
    except Exception as e:
        logging.warning(f"SSL配置失败，将完全禁用SSL验证: {e}")
        return False

def ensure_images_directory():
    """确保images目录存在"""
    if not IMAGES_PATH.exists():
        IMAGES_PATH.mkdir(parents=True, exist_ok=True)
        logging.info(f"创建图片目录: {IMAGES_PATH}")

def create_category_directory(category_name):
    """创建分类目录"""
    ensure_images_directory()
    category_path = IMAGES_PATH / category_name
    if not category_path.exists():
        category_path.mkdir(parents=True, exist_ok=True)
        logging.info(f"创建分类目录: {category_path}")
    return category_path

def rename_category_directory(old_name, new_name):
    """重命名分类目录"""
    ensure_images_directory()
    old_path = IMAGES_PATH / old_name
    new_path = IMAGES_PATH / new_name
    
    if old_path.exists() and not new_path.exists():
        old_path.rename(new_path)
        logging.info(f"重命名分类目录: {old_path} -> {new_path}")
    elif not old_path.exists():
        # 如果旧目录不存在，创建新目录
        create_category_directory(new_name)

def delete_category_directory(category_name):
    """删除分类目录及其所有内容"""
    ensure_images_directory()
    category_path = IMAGES_PATH / category_name
    if category_path.exists():
        shutil.rmtree(category_path)
        logging.info(f"删除分类目录: {category_path}")

def copy_image_to_category(source_path, category_name, image_name):
    """复制图片到分类目录"""
    category_path = create_category_directory(category_name)
    
    # 获取文件扩展名
    source_ext = Path(source_path).suffix
    if not source_ext:
        source_ext = '.png'  # 默认扩展名
    
    # 构建目标文件路径
    target_filename = f"{image_name}{source_ext}"
    target_path = category_path / target_filename
    
    # 复制文件
    shutil.copy2(source_path, target_path)
    logging.info(f"复制图片: {source_path} -> {target_path}")
    
    # 返回相对路径
    return f"images/{category_name}/{target_filename}"

def get_platform_response_format(api_platform):
    """获取平台的响应格式配置

    返回:
        dict: 平台响应格式配置
    """
    return {
        "apicore": {
            "response_path": "choices[0].message.content",
            "format": "markdown",
            "extraction_patterns": [
                r"!\\<image\\u003e\\u003c(.*?)\\u003e",  # apicore专用格式
                r"!<image><(.*?)>",  # 备用格式
                r"!<image><(.*?)>",  # 标准markdown
                r"!<image><(.*?)>"   # URL格式
            ]
        },
        "云雾": {
            "response_path": "choices[0].message.content",
            "format": "markdown",
            "extraction_patterns": [
                r"!<image><(.*?)>",
                r"!<image><(.*?)>"
            ]
        },
        "API易": {
            "response_path": "choices[0].message.content",
            "format": "markdown",
            "extraction_patterns": [
                r"!<image><(.*?)>",
                r"!<image><(.*?)>"
            ]
        }
    }.get(api_platform, {
        "response_path": "choices[0].message.content",
        "format": "markdown",
        "extraction_patterns": [
            r"!<image><(.*?)>",
            r"!<image><(.*?)>"
        ]
    })

def select_model_for_platform(model, api_platform):
    """根据平台和模型选择有效的模型名

    修复说明：
    - 仅当模型明确为gemini系列或为空时才进行映射
    - 保持sora_image等非gemini模型不变
    - 修复apicore平台下sora_image被错误映射的问题
    """
    # 如果模型为空，根据平台返回合适的Gemini模型
    if not model:
        if api_platform == "apicore":
            return "gemini-2.5-flash-image"
        elif api_platform == "云雾":
            return "gemini-2.5-flash-image-preview"
        else:  # API易或其他平台
            return "gemini-2.5-flash-image"

    # 如果模型明确包含gemini，保持原有映射逻辑
    if "gemini" in model.lower():
        if api_platform == "apicore":
            return "gemini-2.5-flash-image"
        elif api_platform == "云雾":
            return "gemini-2.5-flash-image-preview"
        else:  # API易或其他平台
            return "gemini-2.5-flash-image"

    # 对于非gemini模型（如sora_image），保持不变
    # 这是修复的关键：防止sora_image被错误映射为gemini模型
    return model

def image_to_base64(image_path):
    """将图片文件转换为base64编码"""
    try:
        with open(image_path, 'rb') as image_file:
            encoded = base64.b64encode(image_file.read()).decode('utf-8')
            # 根据文件扩展名确定MIME类型
            ext = Path(image_path).suffix.lower()
            if ext in ['.jpg', '.jpeg']:
                mime_type = 'image/jpeg'
            elif ext == '.png':
                mime_type = 'image/png'
            elif ext == '.gif':
                mime_type = 'image/gif'
            elif ext == '.webp':
                mime_type = 'image/webp'
            else:
                mime_type = 'image/png'  # 默认
            
            return f"data:{mime_type};base64,{encoded}"
    except Exception as e:
        logging.error(f"转换图片为base64失败: {e}")
        return None

def select_endpoint(api_platform, model):
    """纯函数：根据API平台和模型选择端点URL

    Args:
        api_platform: 平台名称 ("云雾", "apicore", "API易")
        model: 模型名称 ("sora_image", "gemini-2.5-flash-image", etc.)

    Returns:
        str: API端点URL
    """
    if api_platform == "云雾":
        return "https://yunwu.ai/v1/chat/completions"
    elif api_platform == "apicore":
        return "https://api.apicore.ai/v1/chat/completions"
    else:  # API易或其他平台
        return "https://vip.apiyi.com/v1/chat/completions"

def build_payload(model, prompt, content_list):
    """纯函数：构建API请求payload

    Args:
        model: 模型名称
        prompt: 提示词文本
        content_list: 内容列表，包含文本和图片

    Returns:
        dict: API请求payload
    """
    # 使用模型名兜底逻辑确保模型名有效
    effective_model = select_model_for_platform(model, "云雾")  # 默认平台，实际平台在调用处处理

    return {
        "model": effective_model,
        "messages": [
            {
                "role": "system",
                "content": "You are a helpful assistant."
            },
            {
                "role": "user",
                "content": content_list
            }
        ]
    }

def extract_image_url_fallback(content):
    """P0兜底层：旧版URL提取逻辑（来自main_before_refactor.py）

    Args:
        content: 响应内容文本

    Returns:
        tuple: (image_url, error_message)
        - image_url: 提取到的图片URL或base64数据
        - error_message: 错误信息（如果失败）
    """
    try:
        # 1. 优先尝试base64图片（来自旧版第368-386行）
        base64_match = re.search(r"!\[.*?\]\((data:image/[^;]+;base64,[^)]+)\)", content)
        if base64_match:
            base64_data = base64_match.group(1)
            logging.info(f"[P0][FALLBACK-BASE64] 命中base64数据，长度: {len(base64_data)}")
            return (base64_data, None)

        # 2. 尝试Markdown格式的图片URL（来自旧版第388-396行）
        # 优先顺序：点击下载 > 图片显示
        url_patterns = [
            r'\[点击下载\]\((https?://[^\)]+)\)',      # [点击下载](URL)
            r'!\[.*?\]\((https?://[^\)]+)\)',         # ![alt](URL)
            r'\[.*?\]\((https?://[^\)]+)\)'          # [text](URL)
        ]

        for pattern in url_patterns:
            url_match = re.search(pattern, content)
            if url_match:
                image_url = url_match.group(1)
                # 验证URL基本格式
                if image_url.startswith(('http://', 'https://')) and len(image_url) > 10:
                    logging.info(f"[P0][FALLBACK-MARKDOWN] 命中Markdown格式: {pattern[:20]}...")
                    return (image_url, None)

        # 3. 兜底：直接搜索图片直链（扩大匹配范围）
        # 匹配指定域名 + 图片后缀
        direct_patterns = [
            # 指定域名优先
            r'https?://[^\s]*videos\.openai\.com[^\s]*\.(png|jpg|jpeg|webp)(\?[^\s]*)?',
            r'https?://[^\s]*filesystem\.site[^\s]*\.(png|jpg|jpeg|webp)(\?[^\s]*)?',
            r'https?://[^\s]*cdn[^\s]*\.(png|jpg|jpeg|webp)(\?[^\s]*)?',
            r'https?://[^\s]*\.openai\.com[^\s]*\.(png|jpg|jpeg|webp)(\?[^\s]*)?',
            # 通用图片直链
            r'https?://[^\s]+\.(png|jpg|jpeg|webp)(\?[^\s]*)?',
            # 纯文本中的URL
            r'https?://[^\s]+'
        ]

        for pattern in direct_patterns:
            matches = re.findall(pattern, content, re.IGNORECASE)
            if matches:
                # 获取完整URL（处理有捕获组的情况）
                if isinstance(matches[0], tuple):
                    url = matches[0][0]  # 取第一个捕获组
                else:
                    url = matches[0]     # 直接取匹配结果

                # 清理URL
                url = url.strip()
                if url.startswith(('http://', 'https://')) and len(url) > 10:
                    # 验证是否为合理的图片URL
                    if any(ext in url.lower() for ext in ['.png', '.jpg', '.jpeg', '.webp']) or \
                       any(domain in url for domain in ['videos.openai.com', 'filesystem.site']):
                        logging.info(f"[P0][FALLBACK-DIRECT] 命中直链: {url[:100]}...")
                        return (url, None)

        # 4. 最终兜底：提取任何看起来合理的HTTPS链接
        all_urls = re.findall(r'https?://[^\s"\'<>]+', content)
        for url in all_urls:
            url = url.strip()
            if len(url) > 15 and any(indicator in url.lower() for indicator in ['image', 'img', 'pic', 'photo']):
                logging.info(f"[P0][FALLBACK-ANY] 命中任意HTTPS链接: {url[:100]}...")
                return (url, None)

        return (None, "兜底提取也未找到图片URL")

    except Exception as e:
        logging.error(f"[P0][FALLBACK-ERROR] 兜底提取异常: {str(e)}")
        return (None, f"兜底提取失败: {str(e)}")


def parse_image_from_response(model, response_text):
    """纯函数：从响应文本中提取图片URL或base64数据

    Args:
        model: 模型名称
        response_text: 响应内容文本

    Returns:
        tuple: (image_url, error_message)
        - image_url: 提取到的图片URL或base64数据
        - error_message: 错误信息（如果失败）
    """
    try:
        # 获取平台特定的响应格式配置
        platform_config = get_platform_response_format(model)

        # Gemini模型优先尝试解析base64图片
        if model and "gemini" in model.lower():
            base64_pattern = r"data:image/(png|jpe?g|webp);base64,([A-Za-z0-9+/=]+)"
            base64_match = re.search(base64_pattern, response_text, re.IGNORECASE)
            if base64_match:
                mime_type = base64_match.group(1)
                base64_data = base64_match.group(2)
                try:
                    # 验证base64数据有效性
                    import base64
                    base64.b64decode(base64_data)
                    # 生成数据URL
                    image_url = f"data:image/{mime_type};base64,{base64_data}"
                    return (image_url, None)
                except Exception:
                    pass  # base64无效，继续尝试URL解析

        # 使用平台特定的提取模式
        extraction_patterns = platform_config.get("extraction_patterns", [
            r'\[点击下载\]\((.*?)\)',
            r'!\[图片\]\((.*?)\)'
        ])

        # 针对apicore平台的特殊格式
        if model == "sora_image" and "apicore" in str(model).lower():
            # apicore专用格式 - 放宽匹配规则
            apicore_patterns = [
                r'!\\u003cimage\\u003e\\u003c(.*?)\\u003e',  # Unicode转义格式
                r'!<image><(.*?)>',  # 标准格式
                r'\[image\]\((.*?)\)',  # Markdown格式
                r'https?://[^\s]+\.(jpg|jpeg|png|webp)(\?[^\s]*)?',  # 直接URL格式，允许查询参数
                r'https?://[^\s]*filesystem\.site[^\s]*\.(jpg|jpeg|png|webp)(\?[^\s]*)?',  # filesystem.site专用
                r'https?://[^\s]*cdn[^\s]*\.(jpg|jpeg|png|webp)(\?[^\s]*)?'  # CDN格式
            ]
            extraction_patterns = apicore_patterns + extraction_patterns

        # 任务B：放宽匹配规则 - 尝试所有提取模式
        candidates = []  # 收集所有候选URL
        for pattern in extraction_patterns:
            matches = re.finditer(pattern, response_text, re.IGNORECASE)
            for match in matches:
                url = match.group(1) if match.groups() else match.group(0)
                if url and len(url) > 10:  # 过滤过短的匹配
                    candidates.append(url)

        # 如果找到候选URL，进行优先级排序
        if candidates:
            logging.info(f"[EXTRACT] 找到 {len(candidates)} 个候选URL，开始优先级排序")
            for i, url in enumerate(candidates[:5]):  # 只显示前5个
                logging.info(f"[EXTRACT] 候选URL {i+1}: {url[:100]}...")

            # 优先级排序：filesystem.site download > filesystem.site cdn > 其他
            def url_priority(url):
                if 'filesystem.site' in url and 'download' in url:
                    return 1  # 最高优先级
                elif 'filesystem.site' in url and 'cdn' in url:
                    return 2  # 次高优先级
                elif 'filesystem.site' in url:
                    return 3  # 第三优先级
                elif url.endswith(('.png', '.jpg', '.jpeg', '.webp')):
                    return 4  # 标准图片扩展名
                else:
                    return 5  # 其他

            candidates.sort(key=url_priority)
            best_url = candidates[0]

            # 清理URL（移除可能的转义字符）
            best_url = best_url.replace('\\u003c', '<').replace('\\u003e', '>').strip()
            logging.info(f"[EXTRACT] 使用模式提取到最佳图片URL: {best_url[:100]}...")
            return (best_url, None)

        return (None, "响应中没有找到图片URL")

    except Exception as e:
        return (None, f"解析响应失败: {str(e)}")

# P0配置：兜底层开关
ENABLE_P0_FALLBACK = True  # 设置为False可一键禁用兜底层
P0_FALLBACK_LOG_PREFIX = "[P0]"  # 统一日志前缀

def is_p0_fallback_enabled():
    """检查兜底层是否启用"""
    return ENABLE_P0_FALLBACK

# 配置日志
logging.basicConfig(
    filename=APP_PATH / 'sora_generator.log',
    level=logging.INFO,
    format='%(asctime)s - %(levelname)s - %(message)s',
    encoding='utf-8'
)

class PasteImportDialog(QDialog):
    """F3：粘贴导入对话框"""
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("粘贴导入CSV文本")
        self.setModal(True)
        self.resize(600, 400)

        layout = QVBoxLayout(self)

        # 说明标签
        label = QLabel("请粘贴CSV格式的文本数据：")
        label.setStyleSheet("font-weight: bold; margin-bottom: 10px;")
        layout.addWidget(label)

        # 文本输入区域
        self.text_edit = QTextEdit()
        self.text_edit.setPlaceholderText(
            "支持格式：\n"
            "1. 序号, 首帧提示词, 尾帧提示词\n"
            "2. 序号, 提示词（自动生成尾帧）\n"
            "3. 仅提示词（自动生成序号和尾帧）\n\n"
            "示例：\n"
            "1, 一个美丽的日出场景, 太阳完全升起的特写\n"
            "2, 城市夜景, 霓虹灯闪烁的街道\n"
            "3, 森林中的小径"
        )
        self.text_edit.setStyleSheet("""
            QTextEdit {
                border: 2px solid #ccc;
                border-radius: 5px;
                padding: 10px;
                font-family: Consolas, Monaco, monospace;
                font-size: 12px;
            }
            QTextEdit:focus {
                border-color: #4CAF50;
            }
        """)
        layout.addWidget(self.text_edit)

        # 格式说明
        help_label = QLabel("提示：每行一个分镜，用逗号分隔字段。空行会被自动跳过。")
        help_label.setStyleSheet("color: #666; font-size: 11px; margin-top: 5px;")
        layout.addWidget(help_label)

        # 按钮区域
        button_layout = QHBoxLayout()
        button_layout.addStretch()

        cancel_button = QPushButton("取消")
        cancel_button.clicked.connect(self.reject)
        button_layout.addWidget(cancel_button)

        ok_button = QPushButton("导入")
        ok_button.setDefault(True)
        ok_button.clicked.connect(self.accept)
        button_layout.addWidget(ok_button)

        layout.addLayout(button_layout)

    def get_text_data(self):
        """获取输入的文本数据"""
        return self.text_edit.toPlainText().strip()

class SceneData:
    """F2改造：分镜数据结构，一组镜头包含首帧和尾帧两行"""
    def __init__(self, number, head_prompt="", tail_prompt="", settings="使用首帧"):
        self.number = number
        self.head_prompt = head_prompt
        self.tail_prompt = tail_prompt
        self.settings = settings  # "使用首帧" 或 "不使用首帧"
        self.head_status = GenerationState.WAITING.value  # 使用统一状态机
        self.tail_status = GenerationState.WAITING.value  # 使用统一状态机
        self.head_image = ""
        self.tail_image = ""
        self.error_msg = ""

    def to_dict(self):
        """转换为字典格式"""
        return {
            'number': self.number,
            'head_prompt': self.head_prompt,
            'tail_prompt': self.tail_prompt,
            'settings': self.settings,
            'head_status': self.head_status,
            'tail_status': self.tail_status,
            'head_image': self.head_image,
            'tail_image': self.tail_image,
            'error_msg': self.error_msg
        }

class WorkerSignals(QObject):
    finished = pyqtSignal(str, str, str, str, str)  # prompt, image_url, job_id, phase, batch_id
    error = pyqtSignal(str, str, str, str, str)     # prompt, error_msg, job_id, phase, batch_id
    progress = pyqtSignal(str, str, str, str)       # prompt, status, job_id, phase

class UiInvoker(QObject):
    """统一UI调用桥接器，确保所有UI操作在主线程执行"""

    # 定义UI更新信号
    update_status_signal = pyqtSignal(int, str, str)  # row, status, error_msg
    update_progress_signal = pyqtSignal(int, int, str)  # done, total, phase
    update_thumbnail_signal = pyqtSignal(int, str, str)  # row, image_path, number
    refresh_row_signal = pyqtSignal(int)  # row
    update_overall_progress_signal = pyqtSignal(str, int, int)  # text, value, maximum

    # [DOWNLOAD-FIX] 新增下载相关信号
    download_success_signal = pyqtSignal(str, str, str, str, str)  # jobId, url, absolute_path, phase, original_prompt
    download_error_signal = pyqtSignal(str, str, str, str)  # jobId, error_msg, phase, original_prompt

    def __init__(self, main_window):
        super().__init__()
        self.main_window = main_window
        self._connect_signals()

    def _connect_signals(self):
        """连接信号到槽函数"""
        # [CONNECT-SIGNAL] 信号连接验证
        current_thread = threading.current_thread()
        print(f"[CONNECT-SIGNAL] 开始连接UiInvoker信号 - thread={current_thread.name}")

        self.update_status_signal.connect(self._on_update_status, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 update_status_signal -> _on_update_status [QueuedConnection]")

        self.update_progress_signal.connect(self._on_update_progress, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 update_progress_signal -> _on_update_progress [QueuedConnection]")

        self.update_thumbnail_signal.connect(self._on_update_thumbnail, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 update_thumbnail_signal -> _on_update_thumbnail [QueuedConnection]")

        self.refresh_row_signal.connect(self._on_refresh_row, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 refresh_row_signal -> _on_refresh_row [QueuedConnection]")

        self.update_overall_progress_signal.connect(self._on_update_overall_progress, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 update_overall_progress_signal -> _on_update_overall_progress [QueuedConnection]")

        # [DOWNLOAD-FIX] 连接下载相关信号
        self.download_success_signal.connect(self._on_download_success, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 download_success_signal -> _on_download_success [QueuedConnection]")

        self.download_error_signal.connect(self._on_download_error, Qt.ConnectionType.QueuedConnection)
        print(f"[CONNECT-SIGNAL] 连接 download_error_signal -> _on_download_error [QueuedConnection]")

        print(f"[CONNECT-SIGNAL] UiInvoker信号连接完成")

    def _on_update_status(self, row, status, error_msg=""):
        """更新指定行的状态 - 包含批次控制逻辑"""
        # [UI-ENTRY] 状态更新槽函数审计
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] === _on_update_status 槽函数入口 ===")
        print(f"[UI-ENTRY] 接收线程: {current_thread.name}")
        print(f"[UI-ENTRY] 参数: row={row}, status={status}, error_msg={error_msg[:50] if error_msg else 'None'}")

        # 批次控制信号处理
        if row == -1:
            # 特殊信号：批次控制
            if status == "batch_start":
                # 批次开始，禁用按钮
                phase = error_msg  # error_msg参数用于传递phase
                if phase == "head":
                    self.main_window.generate_all_head_button.setEnabled(False)
                    self.main_window.generate_all_head_button.setText("🎯 生成首帧中...")
                    logging.info(f"[BTN] set_enabled(false) - 生成全部首帧")
                elif phase == "tail":
                    self.main_window.generate_all_tail_button.setEnabled(False)
                    self.main_window.generate_all_tail_button.setText("🎬 生成尾帧中...")
                    logging.info(f"[BTN] set_enabled(false) - 生成全部尾帧")
                print(f"[BTN] [START] 批次开始，禁用按钮 - phase={phase}")
                return
            elif status == "batch_done":
                # 批次完成，启用按钮
                phase = error_msg  # error_msg参数用于传递phase
                if phase == "head":
                    self.main_window.generate_all_head_button.setEnabled(True)
                    self.main_window.generate_all_head_button.setText("🎯 生成全部首帧")
                    logging.info(f"[BTN] set_enabled(true) - 生成全部首帧")
                elif phase == "tail":
                    self.main_window.generate_all_tail_button.setEnabled(True)
                    self.main_window.generate_all_tail_button.setText("🎬 生成全部尾帧")
                    logging.info(f"[BTN] set_enabled(true) - 生成全部尾帧")
                print(f"[BTN] ✅ 批次完成，启用按钮 - phase={phase}")
                return

        # 正常状态更新
        if 0 <= row < len(self.main_window.scene_data_list):
            scene = self.main_window.scene_data_list[row]
            overall_status = self.main_window._get_overall_status(scene)
            print(f"[UI-ENTRY] 场景信息: number={scene.number}, overall_status={overall_status}")

            # 更新表格显示
            status_item = self.main_window.prompt_table.item(row, 4)
            if status_item:
                print(f"[UI-ENTRY] 更新状态项: old_text={status_item.text()}, new_text={overall_status}")
                status_item.setText(overall_status)
                self.main_window.update_status_style(status_item, overall_status)
                if error_msg:
                    status_item.setToolTip(error_msg)
                    print(f"[UI-ENTRY] 设置错误提示: {error_msg[:50]}")
            else:
                print(f"[UI-ENTRY] [ERROR] 状态项不存在: row={row}")
        else:
            print(f"[UI-ENTRY] [ERROR] 行号超出范围: row={row}, 有效范围=0-{len(self.main_window.scene_data_list)-1}")

        print(f"[UI-ENTRY] === _on_update_status 槽函数完成 ===")

    def _on_update_progress(self, done, total, phase):
        """更新进度显示"""
        # [UI-ENTRY] UI槽函数入口
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] _on_update_progress 入口 - thread={current_thread.name}, done={done}, total={total}, phase={phase}")
        # [DOWNLOAD-FIX] 禁止使用done/total参数，统一基于scene_data_list自动计算
        self.main_window.update_generation_progress(phase=phase)

    def _on_update_thumbnail(self, row, image_path, number):
        """更新缩略图"""
        # [UI-ENTRY] 缩略图更新槽函数审计
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] === _on_update_thumbnail 槽函数入口 ===")
        print(f"[UI-ENTRY] 接收线程: {current_thread.name}")
        print(f"[UI-ENTRY] 参数: row={row}, image_path={image_path[:50] if image_path else 'None'}, number={number}")

        # [PATH-AUDIT] 缩略图更新信号接收审计
        logging.info(f"[PATH-AUDIT-UPDATE] 接收到update_thumbnail_signal - row={row}, image_path={image_path[:50] if image_path else 'None'}, number={number}")

        if image_path and number:
            # [PATH-AUDIT] 检查image_path内容以确定正确的列
            # 注意：这里不能依赖image_path的内容判断，因为可能包含URL或绝对路径
            # 我们需要从job_context中获取正确的phase信息

            # 尝试从job_context获取phase信息
            job_id = str(number)  # number通常是job_id
            context = self.main_window.get_job_context(job_id)
            if context:
                index, phase, target_scene, original_prompt = context
                # 根据phase确定正确的列
                column = 5 if phase == "head" else 6
                logging.info(f"[PATH-AUDIT-UPDATE] 从job_context获取phase: {phase}, 确定列: {column}")
            else:
                # 回退到旧逻辑（不推荐，但保持兼容性）
                column = 5 if "head" in image_path.lower() else 6
                logging.warning(f"[PATH-AUDIT-UPDATE] 无法获取job_context，使用回退逻辑 - column={column}, image_path={image_path[:50]}")

            print(f"[UI-ENTRY] 缩略图列判断: column={column} ({'首帧' if column == 5 else '尾帧'})")
            print(f"[UI-ENTRY] 调用 load_and_set_thumbnail: row={row}, number={number}, column={column}")

            # [PATH-AUDIT] 记录即将调用的缩略图加载
            logging.info(f"[PATH-AUDIT-UPDATE] 即将调用load_and_set_thumbnail - row={row}, number={number}, column={column}, image_path={image_path[:50]}")

            self.main_window.load_and_set_thumbnail(row, number, column)
            print(f"[UI-ENTRY] [OK] 缩略图更新完成")
        else:
            print(f"[UI-ENTRY] [WARN] 缩略图参数无效: image_path={image_path}, number={number}")
            logging.warning(f"[PATH-AUDIT-UPDATE] 缩略图参数无效 - image_path={image_path}, number={number}")

        print(f"[UI-ENTRY] === _on_update_thumbnail 槽函数完成 ===")

    def _on_refresh_row(self, row):
        """刷新单行"""
        # [UI-ENTRY] 行刷新槽函数审计
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] === _on_refresh_row 槽函数入口 ===")
        print(f"[UI-ENTRY] 接收线程: {current_thread.name}")
        print(f"[UI-ENTRY] 参数: row={row}")

        if 0 <= row < len(self.main_window.scene_data_list):
            print(f"[UI-ENTRY] 调用 paint_row: row={row}")
            self.main_window.paint_row(row)
            print(f"[UI-ENTRY] [OK] 行刷新完成")
        else:
            print(f"[UI-ENTRY] [WARN] 行号无效: row={row}, 有效范围=0-{len(self.main_window.scene_data_list)-1}")

        print(f"[UI-ENTRY] === _on_refresh_row 槽函数完成 ===")

    def _on_update_overall_progress(self, text, value, maximum):
        """更新整体进度"""
        # [UI-ENTRY] 整体进度更新槽函数审计
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] === _on_update_overall_progress 槽函数入口 ===")
        print(f"[UI-ENTRY] 接收线程: {current_thread.name}")
        print(f"[UI-ENTRY] 参数: text='{text}', value={value}, maximum={maximum}")

        print(f"[UI-ENTRY] 设置进度标签: {text}")
        self.main_window.overall_progress_label.setText(text)

        print(f"[UI-ENTRY] 设置进度条范围: 0-{maximum}")
        self.main_window.overall_progress_bar.setMaximum(maximum)

        print(f"[UI-ENTRY] 设置进度条值: {value}")
        self.main_window.overall_progress_bar.setValue(value)

        print(f"[UI-ENTRY] [OK] 整体进度更新完成")
        print(f"[UI-ENTRY] === _on_update_overall_progress 槽函数完成 ===")

    def _on_download_success(self, job_id, url, absolute_path, phase, original_prompt):
        """[DOWNLOAD-FIX] 处理下载成功信号 - 在主线程执行"""
        # [UI-ENTRY] 下载成功槽函数审计
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] === _on_download_success 槽函数入口 ===")
        print(f"[UI-ENTRY] 接收线程: {current_thread.name}")
        print(f"[UI-ENTRY] 参数: job_id={job_id}, url={url[:50]}..., absolute_path={absolute_path}, phase={phase}")

        # 从jobId上下文映射中获取完整上下文
        context = self.main_window.get_job_context(job_id)
        if not context:
            logging.error(f"[DOWNLOAD-FIX] 找不到jobId={job_id}的上下文映射")
            print(f"[UI-ENTRY] [ERROR] 找不到jobId={job_id}的上下文映射")
            return

        index, phase, target_scene, original_prompt = context
        print(f"[UI-ENTRY] 从上下文映射恢复: index={index}, phase={phase}, scene={target_scene.number}")

        # [STATUS-UPDATE] 状态更新审计
        print(f"[STATUS-UPDATE] === 下载完成状态更新开始 ===")
        print(f"[STATUS-UPDATE] 场景信息: number={target_scene.number}, phase={phase}")

        if phase == "head":
            old_status = target_scene.head_status
            target_scene.head_status = "成功"
            # [PATH-FIX] 存储绝对路径而不是URL
            target_scene.head_image = absolute_path
            print(f"[STATUS-UPDATE] [OK] 首帧状态更新: head_status={old_status} -> 成功")
            print(f"[STATUS-UPDATE] [PATH-FIX] 首帧绝对路径: {absolute_path}")
        else:
            old_status = target_scene.tail_status
            target_scene.tail_status = "成功"
            # [PATH-FIX] 存储绝对路径而不是URL
            target_scene.tail_image = absolute_path
            print(f"[STATUS-UPDATE] [OK] 尾帧状态更新: tail_status={old_status} -> 成功")
            print(f"[STATUS-UPDATE] [PATH-FIX] 尾帧绝对路径: {absolute_path}")

        print(f"[STATUS-UPDATE] 变更后: head_status={target_scene.head_status}, tail_status={target_scene.tail_status}")
        print(f"[STATUS-UPDATE] 状态变更: {old_status} -> 成功")
        print(f"[STATUS-UPDATE] === 下载完成状态更新结束 ===")

        # 最终态收敛：只在下载成功时更新计数器和进度
        phase_normalized = self.main_window._normalize_phase(phase)

        logging.info(f"[DL-DONE] 下载成功最终态处理 - job_id={job_id}, phase={phase_normalized}, reason=download_completed")

        # [FIXED-ORDER] 先更新控制器，再更新UI - 确保数据一致性
        # 使用BatchLifecycleController处理下载成功事件（第一步）
        event = CloseEvent(
            job_id=str(job_id),
            phase=phase,
            batch_id=self.main_window._current_batch_id,
            success=True,
            image_url=url,
            absolute_path=absolute_path
        )
        self.main_window.batch_controller.apply(event)

        # 更新阶段完成计数器（第二步 - 现在与控制器同步）
        if phase_normalized not in self.main_window._completion_counters:
            self.main_window._completion_counters[phase_normalized] = {"success": 0, "failed": 0, "processed": 0}

        self.main_window._completion_counters[phase_normalized]["success"] += 1
        self.main_window._completion_counters[phase_normalized]["processed"] = (
            self.main_window._completion_counters[phase_normalized]["success"] +
            self.main_window._completion_counters[phase_normalized]["failed"]
        )

        # 统一计数日志（带因果标注）
        counters = self.main_window._completion_counters[phase_normalized]
        logging.info(f"[COUNT] success={counters['success']}, failed={counters['failed']}, processed={counters['processed']}, cause=dl_done, phase={phase_normalized}, job_id={job_id}")
        print(f"[COUNT] 📊 下载完成统计 - success={counters['success']}, failed={counters['failed']}, processed={counters['processed']}, phase={phase_normalized}")

        # 验证processed == success + failed
        if counters["processed"] != counters["success"] + counters["failed"]:
            logging.error(f"[COUNT-ASSERT] 计数不一致: processed={counters['processed']}, success={counters['success']}, failed={counters['failed']}")
            # 立即纠偏
            counters["processed"] = counters["success"] + counters["failed"]
            logging.info(f"[COUNT-ASSERT] 已纠偏: processed={counters['processed']}")

        # 更新进度（现在控制器数据已是最新的）
        self.main_window._update_overall_statistics(phase_normalized, reason="dl_done_final")

        # [UI-FIX] 直接更新UI以确保使用正确的图片路径
        # 由于SceneData已经存储了absolute_path，我们需要确保UI更新使用它
        if phase == "head":
            current_image_path = target_scene.head_image
        else:
            current_image_path = target_scene.tail_image

        # [PATH-AUDIT] 下载成功处理函数中的路径审计
        logging.info(f"[PATH-AUDIT-DL] 下载成功处理-当前SceneData路径: {current_image_path[:50] if current_image_path else 'None'} - row={index}, phase={phase}")

        # [PATH-VALIDATION] 路径验证和日志
        if current_image_path:
            # 检查路径是否以文件扩展名结尾（判断是否为绝对路径）
            is_absolute_path = any(current_image_path.lower().endswith(ext) for ext in ['.png', '.jpg', '.jpeg', '.gif', '.bmp'])
            if is_absolute_path:
                logging.info(f"[PATH-VALIDATION] 检测到绝对路径: {current_image_path[:50]}... - row={index}, phase={phase}")
            else:
                logging.warning(f"[PATH-VALIDATION] 可能不是绝对路径: {current_image_path[:50]}... - row={index}, phase={phase}")

            logging.info(f"[UI-FIX] 直接更新缩略图: {current_image_path[:50]}... - row={index}, phase={phase}")
            self.ui_invoker.update_thumbnail_signal.emit(index, current_image_path, job_id)
        else:
            logging.warning(f"[UI-FIX] 无可用图片路径，跳过缩略图更新 - row={index}, phase={phase}")

        # [PROTECTION] 保护SceneData中的路径不被后续UI更新覆盖
        # 记录当前路径作为基准
        protected_path = current_image_path
        logging.info(f"[PATH-PROTECTION] 保护路径基准: {protected_path[:50] if protected_path else 'None'} - row={index}, phase={phase}")

        # [FIXED-ORDER] 先更新open_jobs再清理上下文，确保生命周期正确
        # 预计算清理后的open_jobs值
        future_open_jobs = len(self.main_window.job_context_map) - 1  # 即将清理1个作业
        if future_open_jobs < 0:
            future_open_jobs = 0

        # 提前更新控制器中的open_jobs（在清理前）
        if hasattr(self.main_window, 'batch_controller') and self.main_window.batch_controller:
            with self.main_window.batch_controller._global_lock:
                self.main_window.batch_controller._batch_state['open_jobs'] = future_open_jobs
            logging.info(f"[OPENJOBS-PRE] 预更新open_jobs: {future_open_jobs} (清理前)")

        # [INVARIANT] 不变式检查 - open_jobs不能为负数
        if future_open_jobs < 0:
            logging.error(f"[INVARIANT-FAIL] open_jobs将为负数: {future_open_jobs}, job_id={job_id}")
            # 强制修正
            future_open_jobs = 0
            if hasattr(self.main_window, 'batch_controller') and self.main_window.batch_controller:
                with self.main_window.batch_controller._global_lock:
                    self.main_window.batch_controller._batch_state['open_jobs'] = 0
            logging.error(f"[INVARIANT-FIX] open_jobs强制修正为0, job_id={job_id}")

        # [INVARIANT] 生命周期一致性检查
        if event.success and phase_normalized in self.main_window._completion_counters:
            counters = self.main_window._completion_counters[phase_normalized]
            processed = counters['processed']
            total = self.main_window.batch_controller._batch_state['total']
            open_jobs = future_open_jobs

            # 检查完成条件
            should_complete = (processed == total and open_jobs == 0 and total > 0)
            logging.info(f"[INVARIANT-CHECK] 完成条件检查: processed={processed}, total={total}, open_jobs={open_jobs}, should_complete={should_complete}")

            if should_complete:
                logging.info(f"[INVARIANT-TRIGGER] 即将触发批次完成: job_id={job_id}, phase={phase_normalized}")

        # [CTX-CLEANUP] 上下文清理审计
        print(f"[CTX-CLEANUP] === 上下文清理开始 ===")
        print(f"[CTX-CLEANUP] jobId={job_id}, reason=download_success")

        # 执行实际的上下文清理
        cleanup_result = self.main_window.cleanup_job_context(job_id, reason=CleanupReason.DOWNLOAD_SUCCESS)

        if cleanup_result:
            logging.info(f"[CTX-CLEANUP] 清理jobId上下文映射: jobId={job_id}, reason=download_success")
            print(f"[CTX-CLEANUP] [OK] 上下文清理完成")
        else:
            logging.warning(f"[CTX-CLEANUP] 清理jobId上下文映射失败: jobId={job_id}, reason=download_success")
            print(f"[CTX-CLEANUP] [WARN] 上下文清理失败")

        print(f"[UI-ENTRY] [OK] 下载成功处理完成")
        print(f"[UI-ENTRY] === _on_download_success 槽函数完成 ===")

        # [BATCH-COMPLETION-CHECK] 下载完成后检查批次完成状态
        # 这是为了确保在最后一个任务完成后立即触发BATCH-DONE
        if hasattr(self.main_window, 'batch_controller') and self.main_window.batch_controller:
            logging.info(f"[BATCH-COMPLETION-CHECK] 下载完成后检查批次状态 - job_id={job_id}, phase={phase_normalized}")
            self.main_window.batch_controller._check_batch_completion()
            logging.info(f"[BATCH-COMPLETION-CHECK] 批次完成检查执行完毕 - job_id={job_id}")

    def _on_download_error(self, job_id, error_msg, phase, original_prompt):
        """[DOWNLOAD-FIX] 处理下载失败信号 - 在主线程执行"""
        # [UI-ENTRY] 下载失败槽函数审计
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] === _on_download_error 槽函数入口 ===")
        print(f"[UI-ENTRY] 接收线程: {current_thread.name}")
        print(f"[UI-ENTRY] 参数: job_id={job_id}, error_msg={error_msg[:50]}..., phase={phase}")

        # 从jobId上下文映射中获取完整上下文
        context = self.main_window.get_job_context(job_id)
        if not context:
            logging.error(f"[DOWNLOAD-FIX] 找不到jobId={job_id}的上下文映射")
            print(f"[UI-ENTRY] [ERROR] 找不到jobId={job_id}的上下文映射")
            return

        index, phase, target_scene, original_prompt = context
        print(f"[UI-ENTRY] 从上下文映射恢复: index={index}, phase={phase}, scene={target_scene.number}")

        # [STATUS-UPDATE] 状态更新审计
        print(f"[STATUS-UPDATE] === 下载失败状态更新开始 ===")
        print(f"[STATUS-UPDATE] 场景信息: number={target_scene.number}, phase={phase}")

        if phase == "head":
            old_status = target_scene.head_status
            target_scene.head_status = "失败"
            print(f"[STATUS-UPDATE] [OK] 首帧状态更新: head_status={old_status} -> 失败")
        else:
            old_status = target_scene.tail_status
            target_scene.tail_status = "失败"
            print(f"[STATUS-UPDATE] [OK] 尾帧状态更新: tail_status={old_status} -> 失败")

        target_scene.error_msg = f"下载失败: {error_msg}"
        print(f"[STATUS-UPDATE] 错误信息: {error_msg[:50]}...")
        print(f"[STATUS-UPDATE] 变更后: head_status={target_scene.head_status}, tail_status={target_scene.tail_status}")
        print(f"[STATUS-UPDATE] 状态变更: {old_status} -> 失败")
        print(f"[STATUS-UPDATE] === 下载失败状态更新结束 ===")

        # 最终态收敛：只在下载失败时更新计数器和进度
        phase_normalized = self.main_window._normalize_phase(phase)

        logging.info(f"[DL-DONE] 下载失败最终态处理 - job_id={job_id}, phase={phase_normalized}, reason=download_failed")

        # [FIXED-ORDER] 先更新控制器，再更新UI - 确保数据一致性
        # 使用BatchLifecycleController处理下载失败事件（第一步）
        event = CloseEvent(
            job_id=str(job_id),
            phase=phase,
            batch_id=self.main_window._current_batch_id,
            success=False,
            error_msg=error_msg
        )
        self.main_window.batch_controller.apply(event)

        # 更新阶段完成计数器（第二步 - 现在与控制器同步）
        if phase_normalized not in self.main_window._completion_counters:
            self.main_window._completion_counters[phase_normalized] = {"success": 0, "failed": 0, "processed": 0}

        self.main_window._completion_counters[phase_normalized]["failed"] += 1
        self.main_window._completion_counters[phase_normalized]["processed"] = (
            self.main_window._completion_counters[phase_normalized]["success"] +
            self.main_window._completion_counters[phase_normalized]["failed"]
        )

        # 统一计数日志（带因果标注）
        counters = self.main_window._completion_counters[phase_normalized]
        logging.info(f"[COUNT] success={counters['success']}, failed={counters['failed']}, processed={counters['processed']}, cause=dl_failed, phase={phase_normalized}, job_id={job_id}")
        print(f"[COUNT] 📊 下载失败统计 - success={counters['success']}, failed={counters['failed']}, processed={counters['processed']}, phase={phase_normalized}")

        # 验证processed == success + failed
        if counters["processed"] != counters["success"] + counters["failed"]:
            logging.error(f"[COUNT-ASSERT] 计数不一致: processed={counters['processed']}, success={counters['success']}, failed={counters['failed']}")
            # 立即纠偏
            counters["processed"] = counters["success"] + counters["failed"]
            logging.info(f"[COUNT-ASSERT] 已纠偏: processed={counters['processed']}")

        # 更新进度（现在控制器数据已是最新的）
        self.main_window._update_overall_statistics(phase_normalized, reason="dl_failed_final")

        # [FIXED-ORDER] 先更新open_jobs再清理上下文，确保生命周期正确（错误处理）
        # 预计算清理后的open_jobs值（错误处理）
        future_open_jobs = len(self.main_window.job_context_map) - 1  # 即将清理1个作业
        if future_open_jobs < 0:
            future_open_jobs = 0

        # 提前更新控制器中的open_jobs（在清理前）
        if hasattr(self.main_window, 'batch_controller') and self.main_window.batch_controller:
            with self.main_window.batch_controller._global_lock:
                self.main_window.batch_controller._batch_state['open_jobs'] = future_open_jobs
            logging.info(f"[OPENJOBS-PRE-ERROR] 预更新open_jobs: {future_open_jobs} (清理前)")

        # [INVARIANT] 生命周期一致性检查（错误处理）
        if phase_normalized in self.main_window._completion_counters:
            counters = self.main_window._completion_counters[phase_normalized]
            processed = counters['processed']
            total = self.main_window.batch_controller._batch_state['total']
            open_jobs = future_open_jobs

            # 检查完成条件
            should_complete = (processed == total and open_jobs == 0 and total > 0)
            logging.info(f"[INVARIANT-CHECK-ERROR] 完成条件检查: processed={processed}, total={total}, open_jobs={open_jobs}, should_complete={should_complete}")

            if should_complete:
                logging.info(f"[INVARIANT-TRIGGER-ERROR] 即将触发批次完成: job_id={job_id}, phase={phase_normalized}")

        # [CTX-CLEANUP] 上下文清理审计
        print(f"[CTX-CLEANUP] === 上下文清理开始 ===")
        print(f"[CTX-CLEANUP] jobId={job_id}, reason=download_error")

        # 执行实际的上下文清理（错误处理）
        cleanup_result = self.main_window.cleanup_job_context(job_id, reason=CleanupReason.DOWNLOAD_FAILED)

        if cleanup_result:
            logging.info(f"[CTX-CLEANUP] 清理jobId上下文映射: jobId={job_id}, reason=download_error")
            print(f"[CTX-CLEANUP] [OK] 上下文清理完成")
        else:
            logging.warning(f"[CTX-CLEANUP] 清理jobId上下文映射失败: jobId={job_id}, reason=download_error")
            print(f"[CTX-CLEANUP] [WARN] 上下文清理失败")

        print(f"[UI-ENTRY] [OK] 下载失败处理完成")
        print(f"[UI-ENTRY] === _on_download_error 槽函数完成 ===")

class AsyncWorker:
    """异步Worker类，使用协程替代线程"""
    def __init__(self, prompt, api_key, image_data=None, api_platform="云雾", retry_count=3, number=None, signals=None, model="sora_image", phase=None,
                 success_callback=None, error_callback=None, progress_callback=None, reference_images=None, batch_id=None):
        # [WORKER-INIT] Worker初始化审计
        current_thread = threading.current_thread()
        print(f"[WORKER-INIT] AsyncWorker创建 - thread={current_thread.name}, jobId={number}, phase={phase}")
        print(f"[WORKER-INIT] 参数: prompt={prompt[:30]}..., api_platform={api_platform}, model={model}")

        self.prompt = prompt
        self.api_key = api_key
        self.image_data = image_data or []  # 现在包含{'name': '', 'url': '', 'path': ''} 的数据
        self.api_platform = api_platform
        self.retry_count = retry_count
        self.number = number
        self.model = model  # 新增：使用指定的模型
        self.phase = phase  # 新增：阶段信息（head/tail）用于日志
        self.batch_id = batch_id or "default"  # 新增：批次ID
        self.reference_images = reference_images or []  # 新增：参考图列表

        # 存储回调函数供后续使用（延迟创建信号对象）
        self.success_callback = success_callback
        self.error_callback = error_callback
        self.progress_callback = progress_callback
        self.signals = signals  # 可能为None，将在run()中处理

        # [WORKER-INIT] 信号对象状态记录
        print(f"[WORKER-INIT] 信号对象: signals={id(signals) if signals else None}, success_callback={id(success_callback) if success_callback else None}")
        print(f"[WORKER-INIT] 错误回调: error_callback={id(error_callback) if error_callback else None}, progress_callback={id(progress_callback) if progress_callback else None}")
        
    async def run(self):
        """修复版：消除threading作用域问题，增强错误回传"""
        try:
            # [FIX] 日志：Worker开始执行，消除threading作用域问题
            logging.info(f"[FIX] AsyncWorker.run()开始执行 - phase={self.phase}, prompt={self.prompt[:30]}...")

            # 获取当前线程信息
            worker_thread = threading.current_thread()

            # 延迟创建信号对象 - 确保在Worker线程上下文中创建
            # [CONNECT-SIGNAL] Worker信号连接审计
            print(f"[CONNECT-SIGNAL] === Worker信号连接开始 ===")
            print(f"[CONNECT-SIGNAL] Worker线程: {worker_thread.name}")
            print(f"[CONNECT-SIGNAL] 作业信息: jobId={self.number}, phase={self.phase}")
            print(f"[CONNECT-SIGNAL] 信号对象状态: signals={id(self.signals) if hasattr(self, 'signals') and self.signals else None}")

            # [MINI-FIX] 检查是否使用直接QObject槽连接
            if hasattr(self, '_target_main_window') and self._target_main_window and self._target_main_window.USE_DIRECT_QOBJECT_SLOT:
                # 使用直接QObject槽连接（最小改动方案）
                print(f"[MINI-FIX] AsyncWorker检测到直接槽连接模式")
                logging.info(f"[MINI-FIX] AsyncWorker使用直接QObject槽连接")

                # 创建信号对象
                self.signals = WorkerSignals()
                print(f"[MINI-FIX] 创建WorkerSignals对象: id={id(self.signals)}")

                # 直接连接到MainWindow的长寿命槽函数
                target_window = self._target_main_window
                print(f"[MINI-FIX] 连接信号到MainWindow槽 - target_window={id(target_window)}")

                # 连接finished信号到最小参数槽
                print(f"[CONNECT-SIGNAL] 连接 finished信号 -> handle_phase_success_minimal [QueuedConnection]")
                self.signals.finished.connect(target_window.handle_phase_success_minimal, Qt.ConnectionType.QueuedConnection)
                print(f"[CONNECT-SIGNAL] [OK] finished信号连接完成 [QueuedConnection]")

                # 连接error信号到最小参数槽
                print(f"[CONNECT-SIGNAL] 连接 error信号 -> handle_phase_error_minimal [QueuedConnection]")
                self.signals.error.connect(target_window.handle_phase_error_minimal, Qt.ConnectionType.QueuedConnection)
                print(f"[CONNECT-SIGNAL] [OK] error信号连接完成 [QueuedConnection]")

                # 连接progress信号到最小参数槽（需要适配器，因为progress信号只有2个参数）
                print(f"[CONNECT-SIGNAL] 连接 progress信号 -> handle_phase_progress_minimal [QueuedConnection]")

                # 创建progress适配器，添加job_id参数
                def progress_adapter(p, status):
                    target_window.handle_phase_progress_minimal(p, status, self.number)

                self.signals.progress.connect(progress_adapter, Qt.ConnectionType.QueuedConnection)
                print(f"[CONNECT-SIGNAL] [OK] progress信号连接完成 [QueuedConnection]")

                print(f"[CONNECT-SIGNAL] [OK] Worker直接槽连接完成")
                logging.info(f"[MINI-FIX] Worker直接槽连接完成 - thread={worker_thread.name}")

            elif (hasattr(self, 'success_callback') and self.success_callback) or \
               (hasattr(self, 'error_callback') and self.error_callback) or \
               (hasattr(self, 'progress_callback') and self.progress_callback):
                # 使用传统回调方式（兼容旧代码）
                # 创建信号对象并连接回调
                self.signals = WorkerSignals()
                print(f"[CONNECT-SIGNAL] 创建新的WorkerSignals对象: id={id(self.signals)}")

                if hasattr(self, 'success_callback') and self.success_callback:
                    print(f"[CONNECT-SIGNAL] 连接 finished信号 -> success_callback: {id(self.success_callback)}")
                    self.signals.finished.connect(self.success_callback, Qt.ConnectionType.QueuedConnection)
                    print(f"[CONNECT-SIGNAL] [OK] finished信号连接完成 [QueuedConnection]")
                else:
                    print(f"[CONNECT-SIGNAL] [WARN] 无success_callback")

                if hasattr(self, 'error_callback') and self.error_callback:
                    print(f"[CONNECT-SIGNAL] 连接 error信号 -> error_callback: {id(self.error_callback)}")
                    self.signals.error.connect(self.error_callback, Qt.ConnectionType.QueuedConnection)
                    print(f"[CONNECT-SIGNAL] [OK] error信号连接完成 [QueuedConnection]")
                else:
                    print(f"[CONNECT-SIGNAL] [WARN] 无error_callback")

                if hasattr(self, 'progress_callback') and self.progress_callback:
                    print(f"[CONNECT-SIGNAL] 连接 progress信号 -> progress_callback: {id(self.progress_callback)}")
                    self.signals.progress.connect(self.progress_callback, Qt.ConnectionType.QueuedConnection)
                    print(f"[CONNECT-SIGNAL] [OK] progress信号连接完成 [QueuedConnection]")
                else:
                    print(f"[CONNECT-SIGNAL] [WARN] 无progress_callback")

                print(f"[CONNECT-SIGNAL] [OK] Worker信号连接完成 (带回调)")
                logging.info(f"[WORKER-SIGNALS] 延迟创建信号对象并连接回调 - thread={worker_thread.name}")
            elif not self.signals:
                # 如果没有回调且没有外部信号，创建一个默认的信号对象
                self.signals = WorkerSignals()
                print(f"[CONNECT-SIGNAL] 创建默认WorkerSignals对象: id={id(self.signals)} (无回调)")
                print(f"[CONNECT-SIGNAL] [WARN] Worker信号连接完成 (无回调)")
                logging.warning(f"[WORKER-SIGNALS] 创建默认信号对象（无回调）- thread={worker_thread.name}")
            else:
                print(f"[CONNECT-SIGNAL] 使用外部signals对象: id={id(self.signals)} (已存在)")
                print(f"[CONNECT-SIGNAL] [WARN] Worker信号连接完成 (外部信号)")

            print(f"[CONNECT-SIGNAL] === Worker信号连接结束 ===")
            print(f"[CONNECT-SIGNAL] 最终signals对象: id={id(self.signals) if hasattr(self, 'signals') and self.signals else None}")
            logging.info(f"[WORKER-ENTER] phase={self.phase}, prompt={self.prompt[:50]}..., thread={worker_thread.name}")

            # 检查是否为主线程
            is_main_thread = worker_thread == threading.main_thread()
            if is_main_thread:
                logging.warning(f"[WORKER-THREAD-WARN] Worker 在主线程执行，可能影响 UI 响应")
            else:
                logging.info(f"[WORKER-THREAD-OK] Worker 在 {worker_thread.name} 线程执行")

            # 发送进度信号 - 首个进度信号强制落地
            # [PROGRESS-FIRST] 首个进度信号强制落地
            print(f"[PROGRESS-FIRST] === 首个进度信号强制落地开始 ===")
            print(f"[PROGRESS-FIRST] 发射线程: {worker_thread.name}")
            print(f"[PROGRESS-FIRST] 作业信息: jobId={self.number}, phase={self.phase}")
            print(f"[PROGRESS-FIRST] 信号对象: signals={id(self.signals) if hasattr(self, 'signals') and self.signals else None}")
            print(f"[PROGRESS-FIRST] 进度参数: prompt={self.prompt[:30]}..., status=生成中...")

            logging.info(f"[PROGRESS-FIRST] 即将发送首个进度信号 - prompt={self.prompt[:50]}..., status=生成中..., thread={worker_thread.name}")

            try:
                if hasattr(self, 'signals') and self.signals:
                    print(f"[PROGRESS-FIRST] 使用signals对象发射进度信号")
                    self.signals.progress.emit(self.prompt, "生成中...", str(self.number), self.phase or "unknown")
                    print(f"[PROGRESS-FIRST] [OK] 首个进度信号发射完成")
                    logging.info(f"[PROGRESS-FIRST] 首个进度信号发送完成 - prompt={self.prompt[:50]}...")
                else:
                    print(f"[PROGRESS-FIRST] [ERROR] 无可用的signals对象")
                    logging.error(f"[PROGRESS-FIRST] 无可用的signals对象")
            except Exception as emit_error:
                print(f"[PROGRESS-FIRST] [ERROR] 首个进度信号发射失败: {emit_error}")
                logging.error(f"[PROGRESS-FIRST] 首个进度信号发射失败: {emit_error}")
            finally:
                print(f"[PROGRESS-FIRST] === 首个进度信号强制落地结束 ===")

            # 验证信号是否成功发出
            if hasattr(self, 'signals') and self.signals:
                logging.info(f"[PROGRESS-FIRST] 信号发射确认 - jobId={self.number}, phase={self.phase}, landed_on_main_thread=queued")

            # 添加详细调试日志
            logging.info(f"[WORKER-DEBUG] 开始执行 Worker 逻辑 - phase={self.phase}, thread={worker_thread.name}")
            logging.info(f"[WORKER-DEBUG] API 平台: {self.api_platform}, 模型: {self.model}")
            logging.info(f"[WORKER-DEBUG] 提示词长度: {len(self.prompt)} 字符")

            # 添加关键调试点 - 确认 Worker 开始执行
            logging.info(f"[WORKER-CRITICAL] Worker 开始执行 - phase={self.phase}, thread={worker_thread.name}")
            logging.info(f"[WORKER-CRITICAL] Worker 配置 - api_platform={self.api_platform}, model={self.model}")
            logging.info(f"[WORKER-CRITICAL] Worker 数据 - image_data_list长度={len(self.image_data)}, retry_count={self.retry_count}")

            # 参考图策略说明
            if len(self.image_data) == 0:
                logging.warning(f"[WARN] image_data_list=0，当前请求为纯文本生成（无参考图）")
            else:
                logging.info(f"[INFO] 检测到参考图数量: {len(self.image_data)}")

            # 添加 Worker 执行的安全包装
            try:
                logging.info(f"[WORKER-SAFE] 开始安全执行 Worker 主体逻辑 - phase={self.phase}")

                # 验证API密钥
                if not self.api_key:
                    raise ValueError("API密钥不能为空")

                logging.info(f"[WORKER-SAFE] API 密钥验证通过 - phase={self.phase}")

                # 构建API请求 - 使用纯函数选择端点
                api_url = select_endpoint(self.api_platform, self.model)
                logging.info(f"[WORKER-SAFE] 端点选择完成 - phase={self.phase}, url={api_url}")

                headers = {
                    "Content-Type": "application/json",
                    "Authorization": f"Bearer {self.api_key}",
                    "X-Group": "default"  # 添加分组头部，与main_before_refactor.py保持一致
                }

                logging.info(f"[WORKER-SAFE] 请求头准备完成 - phase={self.phase}")

                # 构建消息内容
                content = [{"type": "text", "text": self.prompt}]
                logging.info(f"[WORKER-SAFE] 文本内容构建完成 - phase={self.phase}, 内容长度: {len(self.prompt)}")

                # 处理图片数据
                image_path_info = []
                for img_data in self.image_data:
                    if 'path' in img_data and img_data['path']:
                        # 本地图片，转换为base64
                        local_path = APP_PATH / img_data['path']
                        if local_path.exists():
                            base64_url = image_to_base64(local_path)
                            if base64_url:
                                content.append({
                                    "type": "image_url",
                                    "image_url": {"url": base64_url}
                                })
                                # 记录路径信息用于日志
                                image_path_info.append(f"本地图片: {img_data['name']} -> {img_data['path']}")
                                logging.info(f"添加本地图片: {img_data['name']} -> {img_data['path']}")
                            else:
                                logging.warning(f"本地图片转换base64失败: {img_data['path']}")
                        else:
                            logging.warning(f"本地图片文件不存在: {img_data['path']}")
                    elif 'url' in img_data and img_data['url']:
                        # 网络图片，使用URL
                        content.append({
                            "type": "image_url",
                            "image_url": {"url": img_data['url']}
                        })
                        # 记录URL信息用于日志
                        image_path_info.append(f"网络图片: {img_data['name']} -> {img_data['url']}")
                        logging.info(f"添加网络图片: {img_data['name']} -> {img_data['url']}")

                logging.info(f"[WORKER-SAFE] 图片处理完成 - phase={self.phase}, 图片数量: {len(image_path_info)}")

                # 添加参考图（用于尾帧生成）
                if self.reference_images:
                    for ref_img in self.reference_images:
                        if ref_img['type'] == 'base64':
                            content.append({
                                "type": "image_url",
                                "image_url": {"url": ref_img['data']}
                            })
                            logging.info(f"[REF-ADD] 添加参考图(base64): {ref_img['name'][:50]}...")
                        elif ref_img['type'] == 'file' and os.path.exists(ref_img['path']):
                            # 将文件转换为base64
                            try:
                                import base64
                                with open(ref_img['path'], 'rb') as f:
                                    image_data = f.read()
                                    base64_data = base64.b64encode(image_data).decode('utf-8')
                                    # 检测图片类型
                                    if ref_img['path'].lower().endswith('.png'):
                                        mime_type = 'image/png'
                                    else:
                                        mime_type = 'image/jpeg'

                                    content.append({
                                        "type": "image_url",
                                        "image_url": {"url": f"data:{mime_type};base64,{base64_data}"}
                                    })
                                    logging.info(f"[REF-ADD] 添加参考图(file): {ref_img['name']} -> {ref_img['path']}")
                            except Exception as e:
                                logging.warning(f"[REF-ERROR] 参考图转换失败: {e}")

                # 使用纯函数构建payload
                payload = build_payload(self.model, self.prompt, content)
                logging.info(f"[WORKER-SAFE] payload 构建完成 - phase={self.phase}, messages数量: {len(payload.get('messages', []))}")
                logging.info(f"[REF] 总图片数量: {len(image_path_info) + len(self.reference_images)}")

                # 记录请求信息 - 添加模型/平台/URL三元组日志
                logging.info("发送API请求:")
                logging.info(f"[MODEL] {self.model}")
                logging.info(f"[PLATFORM] {self.api_platform}")
                logging.info(f"[URL] {api_url}")
                logging.info(f"URL: {api_url}")
                # 关键验证日志：确认即将真正发送网络请求
                logging.info(f"[GEN][{self.phase}] 即将发送API: {api_url}")
                logging.info(f"[URL] {api_url}")
                logging.info(f"[MODEL] {self.model}")
                logging.info(f"[PLATFORM] {self.api_platform}")
                logging.info(f"[CRITICAL] 即将发送实际网络请求 - 阶段: {self.phase}, 提示词: {self.prompt[:50]}...")

                # 线程检查 - 确保发送操作在正确线程
                current_thread = threading.current_thread()
                logging.info(f"[SEND-THREAD-CHECK] 即将发送HTTP请求 - thread={current_thread.name}, phase={self.phase}")

                # 添加关键调试点 - 确认即将进入 HTTP 请求
                logging.info(f"[WORKER-DEBUG] 即将进入 HTTP 请求发送阶段 - phase={self.phase}, url={api_url}")
                logging.info(f"[WORKER-DEBUG] 请求头已准备好 - Content-Type: {headers.get('Content-Type', 'N/A')}")
                logging.info(f"[WORKER-DEBUG] payload 构建完成 - messages 数量: {len(payload.get('messages', []))}")

                # 获取实际使用的模型名（build_payload已内部处理模型兜底）
                effective_model = payload["model"]
                if effective_model != self.model:
                    logging.info(f"模型名兜底：{self.model} -> {effective_model}")

                logging.info(f"使用模型: {effective_model}")
                logging.info(f"API平台: {self.api_platform}")

                # 更新模型名称
                payload["model"] = effective_model

                # 发送异步请求(带重试机制)
                retry_times = 0

                # 关键诊断日志：确认进入发送链路
                logging.info(f"[DIAGNOSTIC] 进入API发送链路 - 阶段: {self.phase}, Worker: {id(self)}, 线程: {threading.current_thread().name}")

                while retry_times <= self.retry_count:
                    try:
                        # 添加随机延迟，避免同时发送大量请求
                        import random
                        await asyncio.sleep(random.uniform(0.1, 0.5))  # 异步延迟，时间缩短

                        # 使用aiohttp发送异步请求
                        timeout = aiohttp.ClientTimeout(total=600)

                        # 添加关键调试点 - 确认即将创建 HTTP 会话
                        logging.info(f"[WORKER-DEBUG] 即将创建 aiohttp ClientSession - phase={self.phase}")

                        # 使用统一的SSL配置
                        ssl_context = setup_ssl_context()
                        connector = aiohttp.TCPConnector(ssl=ssl_context)

                        logging.info(f"[WORKER-DEBUG] 创建 ClientSession 完成 - phase={self.phase}")

                        async with aiohttp.ClientSession(timeout=timeout, connector=connector) as session:
                            # 添加发送确认日志
                            logging.info(f"[SEND-CONFIRM] phase={self.phase}, url={api_url}, model={effective_model}")

                            try:
                                # 添加关键调试点 - 即将实际发送 HTTP 请求
                                logging.info(f"[WORKER-DEBUG] 即将发送 HTTP POST 请求 - phase={self.phase}, url={api_url}")

                                async with session.post(
                                    api_url,
                                    headers=headers,
                                    json=payload
                                ) as response:
                                    # 添加成功调试点
                                    logging.info(f"[WORKER-DEBUG] HTTP POST 请求成功 - phase={self.phase}, status={response.status}")
                                    # 记录响应信息 - 黄金日志序列
                                    logging.info(f"[RESPONSE] HTTP {response.status} phase={self.phase}")
                                    response_text = await response.text()
                                    logging.info(f"[RESPONSE-BODY] {response_text[:500]}...")  # 只记录前500字符

                                    # 立即处理非2xx响应
                                    if response.status >= 400:
                                        error_msg = f"HTTP {response.status} 错误"
                                        try:
                                            error_data = await response.json()
                                            if 'error' in error_data and 'message' in error_data['error']:
                                                error_msg = error_data['error']['message']
                                            else:
                                                error_msg = f"HTTP {response.status}: {error_data}"
                                        except:
                                            error_msg = f"HTTP {response.status}: {response_text[:200]}"

                                        logging.error(f"[HTTP-ERROR] 立即处理非2xx响应 - status={response.status}, error={error_msg}")
                                        logging.error(f"[FIX] 发送错误信号到UI - prompt={self.prompt[:50]}...")

                                        # 立即发送错误信号
                                        try:
                                            if hasattr(self, 'signals') and self.signals:
                                                self.signals.error.emit(self.prompt, error_msg, str(self.number), self.phase or "unknown", self.batch_id)
                                                logging.error(f"[FIX] 非2xx错误信号发送成功 - prompt={self.prompt[:50]}...")
                                            elif hasattr(self, 'error_callback') and self.error_callback:
                                                self.error_callback(self.prompt, error_msg)
                                                logging.error(f"[FIX] 非2xx错误回调成功 - prompt={self.prompt[:50]}...")
                                            else:
                                                logging.error("[HTTP-ERROR] 无可用错误回传机制")
                                        except Exception as emit_error:
                                            logging.error(f"[HTTP-ERROR] 错误回传失败: {emit_error}")

                                        raise ValueError(error_msg)

                                    # 2xx响应继续正常处理
                                    data = await response.json()

                                    # 任务A：保存完整响应文本
                                    try:
                                        # 获取完整响应内容
                                        full_content = data["choices"][0]["message"]["content"]
                                        content_length = len(full_content)

                                        # 创建responses目录
                                        responses_dir = APP_PATH / "responses"
                                        responses_dir.mkdir(exist_ok=True)

                                        # 生成文件名（包含阶段、行号、时间戳）
                                        timestamp = int(time.time())
                                        filename = f"{self.phase}_row{self.number or 'unknown'}_{timestamp}_full.md"
                                        filepath = responses_dir / filename

                                        # 保存完整响应
                                        with open(filepath, 'w', encoding='utf-8') as f:
                                            f.write(full_content)

                                        # 记录保存信息
                                        preview_length = min(2000, content_length)  # 预览前2KB
                                        logging.info(f"[SAVE-FULL] 保存完整响应：path={filepath}, 完整长度={content_length}, 预览长度={preview_length}")
                                        logging.info(f"[SAVE-FULL] 预览内容：{full_content[:500]}...")

                                    except Exception as save_error:
                                        logging.warning(f"[SAVE-FULL] 保存完整响应失败：{save_error}")
                                        # 继续处理，不中断流程

                                    # 从完整响应内容中提取图片URL（而非之前的预览片段）
                                    content = full_content

                                    # 使用纯函数解析响应中的图片（新版逻辑优先）
                                    image_url, error_message = parse_image_from_response(self.model, content)
                                    extraction_source = "新版"  # 记录提取来源

                                    # P0兜底层：新版失败时触发旧版提取逻辑
                                    if not image_url and is_p0_fallback_enabled():
                                        logging.warning(f"{P0_FALLBACK_LOG_PREFIX}[FALLBACK-TRIGGER] 新版提取失败，触发旧版兜底 - phase={self.phase}")

                                        # 旧版提取逻辑（来自main_before_refactor.py）
                                        fallback_url, fallback_error = extract_image_url_fallback(content)

                                        if fallback_url:
                                            image_url = fallback_url
                                            error_message = None
                                            extraction_source = "兜底"
                                            logging.info(f"{P0_FALLBACK_LOG_PREFIX}[FALLBACK-HIT] 兜底提取成功: {image_url[:100]}...")
                                        else:
                                            # 合并错误信息
                                            error_message = f"新版:{error_message or '无结果'}; 兜底:{fallback_error or '无结果'}"
                                            logging.error(f"{P0_FALLBACK_LOG_PREFIX}[FALLBACK-FAIL] 兜底也失败: {error_message}")
                                    elif not image_url and not is_p0_fallback_enabled():
                                        # 兜底层被禁用，直接记录
                                        logging.warning(f"{P0_FALLBACK_LOG_PREFIX}[FALLBACK-DISABLED] 兜底层已禁用，仅使用新版提取")

                                    if image_url:
                                        if image_url.startswith('data:image'):
                                            logging.info(f"[EXTRACT] 检测到base64图像 phase={self.phase} (来源:{extraction_source})")
                                        else:
                                            logging.info(f"[EXTRACT] 成功提取图片URL: {image_url[:100]}... phase={self.phase} (来源:{extraction_source})")

                                        # [TRACE] Worker即将发出完成信号
                                        print(f"[TRACE] worker extracted URL, jobId={self.number}, phase={self.phase}, url={image_url[:50]}...")
                                        print(f"[TRACE] will notify UI jobId={self.number}, prompt={self.prompt[:30]}...")

                                        # [WORKER-EMIT] Worker成功信号发射审计
                                        current_thread = threading.current_thread()
                                        print(f"[WORKER-EMIT] === 成功信号发射开始 ===")
                                        print(f"[WORKER-EMIT] 发射线程: {current_thread.name}")
                                        print(f"[WORKER-EMIT] 作业信息: jobId={self.number}, phase={self.phase}")
                                        print(f"[WORKER-EMIT] 信号对象: signals={id(self.signals) if hasattr(self, 'signals') and self.signals else None}")
                                        print(f"[WORKER-EMIT] 成功参数: prompt={self.prompt[:30]}..., url={image_url[:30] if image_url else 'None'}, jobId={self.number}")
                                        print(f"[WORKER-EMIT] 回调函数: success_callback={id(self.success_callback) if hasattr(self, 'success_callback') and self.success_callback else None}")

                                        try:
                                            if hasattr(self, 'signals') and self.signals:
                                                print(f"[WORKER-EMIT] 使用signals对象发射成功信号")
                                                self.signals.finished.emit(self.prompt, image_url, str(self.number), self.phase or "unknown", self.batch_id)
                                                print(f"[WORKER-EMIT] [OK] 成功信号发射完成 (signals)")
                                            elif hasattr(self, 'success_callback') and self.success_callback:
                                                print(f"[WORKER-EMIT] 使用回调函数处理成功")
                                                self.success_callback(self.prompt, image_url, self.number or "")
                                                print(f"[WORKER-EMIT] [OK] 成功回调完成 (callback)")
                                            else:
                                                print(f"[WORKER-EMIT] [ERROR] 无可用成功回传机制")
                                        except Exception as emit_error:
                                            print(f"[WORKER-EMIT] [ERROR] 成功信号发射失败: {emit_error}")
                                        finally:
                                            print(f"[WORKER-EMIT] === 成功信号发射结束 ===")
                                        return
                                    else:
                                        # 任务C：失败即时回传UI
                                        error_msg = error_message or "响应中没有找到图片URL"
                                        logging.error(f"{P0_FALLBACK_LOG_PREFIX}[EXTRACT-FAIL] 解析失败: {error_msg}")
                                        logging.error(f"{P0_FALLBACK_LOG_PREFIX}[EXTRACT-FAIL] 响应内容预览: {content[:500]}...")

                                        # 构建用户友好的错误摘要
                                        user_error_summary = f"提取图片URL失败: {error_msg}"
                                        if len(content) < 100:
                                            user_error_summary += f" (响应过短: {len(content)}字符)"
                                        elif "排队中" in content or "生成中" in content:
                                            user_error_summary += " (响应为进度信息，未包含最终图片)"

                                        logging.error(f"{P0_FALLBACK_LOG_PREFIX}[EXTRACT-FAIL] 错误摘要: {user_error_summary}")
                                        logging.error(f"{P0_FALLBACK_LOG_PREFIX}[EXTRACT-FAIL] 最终失败，发送错误信号 - prompt={self.prompt[:50]}..., 行号={self.number or 'unknown'}")

                                        # 立即发送错误信号到UI
                                        # [WORKER-EMIT] 错误信号发射审计
                                        current_thread = threading.current_thread()
                                        print(f"[WORKER-EMIT] === 错误信号发射开始 ===")
                                        print(f"[WORKER-EMIT] 发射线程: {current_thread.name}")
                                        print(f"[WORKER-EMIT] 作业信息: jobId={self.number}, phase={self.phase}")
                                        print(f"[WORKER-EMIT] 信号对象: signals={id(self.signals) if hasattr(self, 'signals') and self.signals else None}")
                                        print(f"[WORKER-EMIT] 错误参数: prompt={self.prompt[:30]}..., error={user_error_summary[:50]}")
                                        print(f"[WORKER-EMIT] 回调函数: error_callback={id(self.error_callback) if hasattr(self, 'error_callback') and self.error_callback else None}")

                                        try:
                                            if hasattr(self, 'signals') and self.signals:
                                                print(f"[WORKER-EMIT] 使用signals对象发射错误信号")
                                                self.signals.error.emit(self.prompt, user_error_summary, str(self.number), self.phase or "unknown", self.batch_id)
                                                logging.error(f"{P0_FALLBACK_LOG_PREFIX}[ERROR-SIGNAL] 错误信号发送成功")
                                                print(f"[WORKER-EMIT] [OK] 错误信号发射完成 (signals)")
                                            elif hasattr(self, 'error_callback') and self.error_callback:
                                                print(f"[WORKER-EMIT] 使用回调函数处理错误")
                                                self.error_callback(self.prompt, user_error_summary)
                                                logging.error(f"{P0_FALLBACK_LOG_PREFIX}[ERROR-CALLBACK] 错误回调成功")
                                                print(f"[WORKER-EMIT] [OK] 错误回调完成 (callback)")
                                            else:
                                                print(f"[WORKER-EMIT] [ERROR] 无可用错误回传机制")
                                                logging.error(f"{P0_FALLBACK_LOG_PREFIX}[ERROR-FAIL] 无可用错误回传机制")
                                        except Exception as emit_error:
                                            print(f"[WORKER-EMIT] [ERROR] 信号发射失败: {emit_error}")
                                            logging.error(f"{P0_FALLBACK_LOG_PREFIX}[ERROR-FAIL] 错误回传失败: {emit_error}")
                                        finally:
                                            print(f"[WORKER-EMIT] === 错误信号发射结束 ===")

                                        # [TRACE] 即将发出错误信号
                                        print(f"[TRACE] worker failed, will emit error signal, jobId={self.number}, error={user_error_summary[:50]}...")

                                        # 返回失败状态
                                        raise ValueError(user_error_summary)

                            except Exception as e:
                                # 添加详细的错误日志
                                logging.error(f"[SEND-FAILED] phase={self.phase}, error={str(e)}")
                                logging.error(f"[SEND-FAILED] 错误类型: {type(e).__name__}")
                                import traceback
                                logging.error(f"[SEND-FAILED] 堆栈跟踪: {traceback.format_exc()}")
                                logging.error(f"[SEND-FAILED] 请求信息 - URL: {api_url}, 模型: {effective_model}")
                                raise

                    except (aiohttp.ClientError, asyncio.TimeoutError, ValueError) as e:
                        retry_times += 1
                        if retry_times <= self.retry_count:
                            logging.warning(f"请求失败,正在进行第{retry_times}次重试: {str(e)}")

                            # [WORKER-EMIT] 重试进度信号发射审计
                            worker_thread = threading.current_thread()
                            print(f"[WORKER-EMIT] === 重试进度信号发射 ===")
                            print(f"[WORKER-EMIT] 重试次数: {retry_times}/{self.retry_count}")
                            print(f"[WORKER-EMIT] 发射线程: {worker_thread.name}")
                            print(f"[WORKER-EMIT] 作业信息: jobId={self.number}, phase={self.phase}")
                            print(f"[WORKER-EMIT] 信号对象: signals={id(self.signals) if hasattr(self, 'signals') and self.signals else None}")
                            print(f"[WORKER-EMIT] 重试参数: prompt={self.prompt[:30]}..., status=重试中 ({retry_times}/{self.retry_count})")

                            try:
                                if hasattr(self, 'signals') and self.signals:
                                    print(f"[WORKER-EMIT] 使用signals对象发射重试进度信号")
                                    self.signals.progress.emit(self.prompt, f"重试中 ({retry_times}/{self.retry_count})...", str(self.number), self.phase or "unknown")
                                    print(f"[WORKER-EMIT] [OK] 重试进度信号发射完成")
                                else:
                                    print(f"[WORKER-EMIT] [ERROR] 无可用的signals对象")
                            except Exception as emit_error:
                                print(f"[WORKER-EMIT] [ERROR] 重试进度信号发射失败: {emit_error}")
                            finally:
                                print(f"[WORKER-EMIT] === 重试进度信号发射结束 ===")

                            await asyncio.sleep(1)  # 异步延迟
                            continue
                        else:
                            error_msg = f"请求失败(已重试{self.retry_count}次): {str(e)}"
                            logging.error(error_msg)
                            logging.error(f"[FIX] 重试失败，发送错误信号 - prompt={self.prompt[:50]}...")

                            # 尝试多种回传方式
                            try:
                                if hasattr(self, 'signals') and self.signals:
                                    self.signals.error.emit(self.prompt, error_msg, str(self.number), self.phase or "unknown", self.batch_id)
                                    logging.error(f"[FIX] 重试失败错误信号发送成功 - prompt={self.prompt[:50]}...")
                                elif hasattr(self, 'error_callback') and self.error_callback:
                                    self.error_callback(self.prompt, error_msg)
                                    logging.error(f"[FIX] 重试失败错误回调成功 - prompt={self.prompt[:50]}...")
                                else:
                                    logging.error("[WORKER-ERROR] 无可用错误回传机制")
                            except Exception as emit_error:
                                logging.error(f"[WORKER-ERROR] 错误回传失败: {emit_error}")
                            return

                # 如果所有重试都失败，返回错误
                error_msg = f"请求失败(已重试{self.retry_count}次)"
                logging.error(error_msg)
                logging.error(f"[FIX] 重试全部失败，发送错误信号 - prompt={self.prompt[:50]}...")

                # 尝试多种回传方式
                try:
                    if hasattr(self, 'signals') and self.signals:
                        self.signals.error.emit(self.prompt, error_msg, str(self.number), self.phase or "unknown", self.batch_id)
                        logging.error(f"[FIX] 重试失败错误信号发送成功 - prompt={self.prompt[:50]}...")
                    elif hasattr(self, 'error_callback') and self.error_callback:
                        self.error_callback(self.prompt, error_msg)
                        logging.error(f"[FIX] 重试失败错误回调成功 - prompt={self.prompt[:50]}...")
                    else:
                        logging.error("[WORKER-ERROR] 无可用错误回传机制")
                except Exception as emit_error:
                    logging.error(f"[WORKER-ERROR] 错误回传失败: {emit_error}")
                return

            except Exception as e:
                # 添加全面的错误日志
                error_msg = f"[WORKER-ERROR] phase={self.phase}, error={str(e)}, type={type(e).__name__}"
                logging.error(error_msg)
                # 添加堆栈跟踪用于调试
                import traceback
                logging.error(f"[WORKER-TRACE] {traceback.format_exc()}")
                logging.error(f"[WORKER-TRACE] Worker 信息 - ID: {id(self)}, 阶段: {self.phase}, 提示词: {self.prompt[:100]}...")
                logging.error(f"[FIX] 捕获Worker异常，发送错误信号 - prompt={self.prompt[:50]}...")

                # 尝试多种回传方式
                try:
                    if hasattr(self, 'signals') and self.signals:
                        self.signals.error.emit(self.prompt, error_msg, str(self.number), self.phase or "unknown", self.batch_id)
                        logging.error(f"[FIX] Worker异常错误信号发送成功 - prompt={self.prompt[:50]}...")
                    elif hasattr(self, 'error_callback') and self.error_callback:
                        self.error_callback(self.prompt, error_msg)
                        logging.error(f"[FIX] Worker异常错误回调成功 - prompt={self.prompt[:50]}...")
                    else:
                        logging.error("[WORKER-ERROR] 无可用错误回传机制")
                except Exception as emit_error:
                    logging.error(f"[WORKER-ERROR] 错误回传失败: {emit_error}")

            except Exception as e:
                # Worker 执行失败的全面错误处理 - 最终防线
                error_msg = f"[WORKER-FATAL] Worker 执行失败 - phase={self.phase}, error={str(e)}, type={type(e).__name__}"
                logging.error(error_msg)
                import traceback
                logging.error(f"[WORKER-FATAL] 堆栈跟踪: {traceback.format_exc()}")
                logging.error(f"[WORKER-FATAL] Worker 详细信息 - ID: {id(self)}, 提示词: {self.prompt[:100]}...")
                logging.error(f"[WORKER-FATAL] 线程信息: {threading.current_thread().name}")
                logging.error(f"[WORKER-FATAL] 信号对象: {self.signals}")

                # 确保错误信号被发送
                try:
                    logging.error(f"[FIX] 正在发送错误信号到UI - prompt={self.prompt[:50]}...")
                    self.signals.error.emit(self.prompt, error_msg)
                    logging.error(f"[FIX] 错误信号发送成功 - prompt={self.prompt[:50]}...")
                except Exception as signal_error:
                    logging.error(f"[WORKER-FATAL] 发送错误信号失败: {signal_error}")
                    logging.error(f"[FIX] 发送错误信号失败: {signal_error}")

                    # 备用回传机制
                    try:
                        if hasattr(self, 'error_callback') and self.error_callback:
                            logging.error(f"[FIX] 尝试通过error_callback回传错误 - prompt={self.prompt[:50]}...")
                            self.error_callback(self.prompt, error_msg)
                            logging.error(f"[FIX] error_callback回传成功 - prompt={self.prompt[:50]}...")
                        else:
                            logging.error("[WORKER-FATAL] error_callback也不可用，无法回传错误到UI")
                    except Exception as callback_error:
                        logging.error(f"[WORKER-FATAL] error_callback回传也失败: {callback_error}")
                return

        except Exception as e:
            # 最终的全面错误处理 - 捕获所有未处理的异常
            error_msg = f"[WORKER-UNCAUGHT-FATAL] Worker 未捕获异常 - phase={self.phase}, error={str(e)}, type={type(e).__name__}"
            logging.error(error_msg)
            import traceback
            logging.error(f"[WORKER-UNCAUGHT-FATAL] 完整堆栈跟踪: {traceback.format_exc()}")
            logging.error(f"[WORKER-UNCAUGHT-FATAL] Worker 状态 - ID: {id(self)}, 提示词: {self.prompt[:100]}...")
            logging.error(f"[WORKER-UNCAUGHT-FATAL] 线程状态: {threading.current_thread().name}")
            logging.error(f"[WORKER-UNCAUGHT-FATAL] 信号状态: {self.signals}")

            # 尝试发送错误信号，但如果连信号都发送失败，记录日志
            try:
                if hasattr(self, 'signals') and self.signals:
                    logging.error(f"[FIX] 正在发送错误信号到UI - prompt={self.prompt[:50]}...")
                    self.signals.error.emit(self.prompt, error_msg)
                    logging.error(f"[FIX] 错误信号发送成功 - prompt={self.prompt[:50]}...")
                else:
                    logging.error("[WORKER-UNCAUGHT-FATAL] 无法发送错误信号 - signals 对象不可用")
                    logging.error("[FIX] signals对象不可用，尝试备用回传机制")

                    # 备用回传机制：尝试使用回调函数
                    try:
                        if hasattr(self, 'error_callback') and self.error_callback:
                            logging.error(f"[FIX] 尝试通过error_callback回传错误 - prompt={self.prompt[:50]}...")
                            self.error_callback(self.prompt, error_msg)
                            logging.error(f"[FIX] error_callback回传成功 - prompt={self.prompt[:50]}...")
                        else:
                            logging.error("[WORKER-UNCAUGHT-FATAL] error_callback也不可用，无法回传错误到UI")
                            logging.error("[FIX] 无任何可用回传机制，错误无法显示到UI")
                    except Exception as callback_error:
                        logging.error(f"[WORKER-UNCAUGHT-FATAL] error_callback回传失败: {callback_error}")
                        logging.error(f"[FIX] 备用回传机制也失败: {callback_error}")
            except Exception as signal_error:
                logging.error(f"[WORKER-UNCAUGHT-FATAL] 发送错误信号失败: {signal_error}")
                logging.error(f"[FIX] 发送错误信号失败: {signal_error}")
            return

class KeyEditDialog(QDialog):
    """密钥编辑对话框"""
    
    def __init__(self, parent=None, key_data=None):
        super().__init__(parent)
        self.setWindowTitle("🔑 密钥编辑" if key_data else "🔑 新建密钥")
        self.resize(400, 300)
        self.setModal(True)
        
        self.key_data = key_data.copy() if key_data else None
        self.setup_ui()
        
        if self.key_data:
            self.load_key_data()
    
    def setup_ui(self):
        """设置UI界面"""
        layout = QVBoxLayout(self)
        layout.setSpacing(20)
        layout.setContentsMargins(20, 20, 20, 20)
        
        # 密钥名称
        name_layout = QHBoxLayout()
        name_layout.addWidget(QLabel("密钥名称:"))
        self.name_input = QLineEdit()
        self.name_input.setPlaceholderText("请输入容易识别的名称，如：我的云雾密钥")
        name_layout.addWidget(self.name_input)
        layout.addLayout(name_layout)
        
        # API平台
        platform_layout = QHBoxLayout()
        platform_layout.addWidget(QLabel("API平台:"))
        self.platform_combo = QComboBox()
        self.platform_combo.addItems(["云雾", "API易", "apicore"])
        platform_layout.addWidget(self.platform_combo)
        layout.addLayout(platform_layout)
        
        # API密钥
        key_layout = QVBoxLayout()
        key_layout.addWidget(QLabel("API密钥:"))
        self.key_input = QLineEdit()
        self.key_input.setPlaceholderText("请输入完整的API密钥...")
        key_layout.addWidget(self.key_input)
        
        # 显示/隐藏密钥按钮
        key_toggle_layout = QHBoxLayout()
        key_toggle_layout.addStretch()
        self.show_key_checkbox = QCheckBox("显示密钥")
        self.show_key_checkbox.toggled.connect(self.toggle_key_visibility)
        key_toggle_layout.addWidget(self.show_key_checkbox)
        key_layout.addLayout(key_toggle_layout)
        
        layout.addLayout(key_layout)
        
        # 提示信息
        tips_label = QLabel("""
<b>提示:</b><br>
• 密钥名称用于在基础配置中快速识别和选择<br>
• 请确保API密钥的有效性和平台匹配<br>
• 密钥信息会加密保存在本地配置文件中
        """)
        tips_label.setWordWrap(True)
        tips_label.setStyleSheet("color: #666; background-color: #f8f9fa; padding: 10px; border-radius: 6px; font-size: 12px;")
        layout.addWidget(tips_label)
        
        layout.addStretch()
        
        # 底部按钮
        button_layout = QHBoxLayout()
        
        self.save_button = QPushButton("[OK] 保存")
        self.cancel_button = QPushButton("[ERROR] 取消")
        
        self.save_button.clicked.connect(self.save_key)
        self.cancel_button.clicked.connect(self.reject)
        
        button_layout.addStretch()
        button_layout.addWidget(self.save_button)
        button_layout.addWidget(self.cancel_button)
        
        layout.addLayout(button_layout)
        
        # 设置默认按钮
        self.save_button.setDefault(True)
        
        # 默认隐藏密钥
        self.key_input.setEchoMode(QLineEdit.EchoMode.Password)
    
    def toggle_key_visibility(self, checked):
        """切换密钥显示/隐藏"""
        if checked:
            self.key_input.setEchoMode(QLineEdit.EchoMode.Normal)
        else:
            self.key_input.setEchoMode(QLineEdit.EchoMode.Password)
    
    def load_key_data(self):
        """加载已有密钥数据"""
        self.name_input.setText(self.key_data['name'])
        self.platform_combo.setCurrentText(self.key_data['platform'])
        self.key_input.setText(self.key_data['api_key'])
    
    def save_key(self):
        """保存密钥"""
        # 验证输入
        name = self.name_input.text().strip()
        platform = self.platform_combo.currentText()
        api_key = self.key_input.text().strip()
        
        if not name:
            QMessageBox.warning(self, "提示", "请输入密钥名称")
            self.name_input.setFocus()
            return
        
        if not api_key:
            QMessageBox.warning(self, "提示", "请输入API密钥")
            self.key_input.setFocus()
            return
        
        # 检查名称是否重复（编辑时排除自己）
        parent_dialog = self.parent()
        if hasattr(parent_dialog, 'key_library'):
            existing_names = set(parent_dialog.key_library.keys())
            if self.key_data:  # 编辑模式，排除自己的原名称
                existing_names.discard(self.key_data['name'])
            
            if name in existing_names:
                QMessageBox.warning(self, "提示", f"密钥名称 '{name}' 已存在，请使用其他名称")
                self.name_input.setFocus()
                return
        
        # 构建密钥数据
        current_time = time.strftime('%Y-%m-%d %H:%M:%S')
        self.result_key_data = {
            'name': name,
            'api_key': api_key,
            'platform': platform,
            'created_time': self.key_data.get('created_time', current_time) if self.key_data else current_time,
            'last_used': self.key_data.get('last_used', '从未使用') if self.key_data else '从未使用'
        }

        logging.warning("[EXIT-PATH] KeyManagementDialog about to accept")
        self.accept()
    
    def get_key_data(self):
        """获取密钥数据"""
        return getattr(self, 'result_key_data', {})

class SettingsDialog(QDialog):
    """统一设置管理对话框"""
    
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("⚙️ 设置管理中心")
        self.resize(1100, 750)
        self.setMinimumSize(900, 650)
        
        # 从父窗口获取数据
        if parent:
            self.api_key = parent.api_key
            self.api_platform = parent.api_platform
            self.thread_count = parent.thread_count
            self.retry_count = parent.retry_count
            self.save_path = parent.save_path
            self.image_ratio = parent.image_ratio
            self.current_model = parent.current_model  # 新增：获取当前模型
            self.style_library = parent.style_library.copy()
            self.category_links = parent.category_links.copy()
            self.current_style = parent.current_style
            self.custom_style_content = parent.custom_style_content
            self.key_library = parent.key_library.copy()
            self.current_key_name = parent.current_key_name
        else:
            self.api_key = ""
            self.api_platform = "云雾"
            self.thread_count = 5
            self.retry_count = 3
            self.save_path = ""
            self.image_ratio = "3:2"
            self.current_model = "sora_image"  # 新增：默认模型
            self.style_library = {}
            self.category_links = {}
            self.current_style = ""
            self.custom_style_content = ""
            self.key_library = {}
            self.current_key_name = ""
        
        self.setup_ui()
        self.load_settings()
        
    def setup_ui(self):
        """设置UI界面"""
        layout = QVBoxLayout(self)
        
        # 创建标签页
        self.tab_widget = QTabWidget()
        
        # 基础配置标签页
        self.create_config_tab()
        
        # 密钥库管理标签页（放在基础配置右边）
        self.create_key_tab()
        
        # 风格库管理标签页
        self.create_style_tab()
        
        # 参考图管理标签页
        self.create_image_tab()
        
        layout.addWidget(self.tab_widget)
        
        # 底部按钮
        button_layout = QHBoxLayout()
        
        self.ok_button = QPushButton("[OK] 确定")
        self.ok_button.clicked.connect(self.accept_settings)
        
        self.cancel_button = QPushButton("[ERROR] 取消")
        self.cancel_button.clicked.connect(self.reject)
        
        button_layout.addStretch()
        button_layout.addWidget(self.ok_button)
        button_layout.addWidget(self.cancel_button)
        
        layout.addLayout(button_layout)
        
        # 设置现代化样式
        self.setStyleSheet("""
            QTabWidget::pane {
                border: 1px solid #ddd;
                border-radius: 8px;
                background-color: white;
            }
            
            QTabWidget::tab-bar {
                alignment: left;
            }
            
            QTabBar::tab {
                background-color: #f0f0f0;
                padding: 12px 20px;
                margin-right: 2px;
                border-top-left-radius: 6px;
                border-top-right-radius: 6px;
                font-weight: 500;
            }
            
            QTabBar::tab:selected {
                background-color: white;
                border-bottom: 2px solid #1976d2;
                color: #1976d2;
            }
            
            QTabBar::tab:hover {
                background-color: #e3f2fd;
            }
        """)
    
    def create_config_tab(self):
        """创建基础配置标签页"""
        config_widget = QWidget()
        layout = QVBoxLayout(config_widget)
        layout.setSpacing(20)
        layout.setContentsMargins(20, 20, 20, 20)
        
        # 密钥选择区域
        key_select_group = QGroupBox("🔑 密钥选择")
        key_select_layout = QGridLayout(key_select_group)
        
        key_select_layout.addWidget(QLabel("选择密钥:"), 0, 0)
        self.key_selector_combo = QComboBox()
        self.key_selector_combo.setMinimumWidth(300)
        self.key_selector_combo.addItem("请先在密钥库中添加密钥...")
        self.key_selector_combo.currentTextChanged.connect(self.on_key_selected)
        key_select_layout.addWidget(self.key_selector_combo, 0, 1)
        
        # 当前密钥信息显示
        key_select_layout.addWidget(QLabel("当前平台:"), 1, 0)
        self.current_platform_label = QLabel("--")
        self.current_platform_label.setStyleSheet("font-weight: bold; color: #1976d2;")
        key_select_layout.addWidget(self.current_platform_label, 1, 1)
        
        key_select_layout.addWidget(QLabel("最后使用:"), 2, 0)
        self.current_last_used_label = QLabel("--")
        self.current_last_used_label.setStyleSheet("color: #666;")
        key_select_layout.addWidget(self.current_last_used_label, 2, 1)
        
        # 提示信息
        tips_label = QLabel("💡 请在「密钥库」标签页中添加和管理您的API密钥")
        tips_label.setStyleSheet("color: #666; font-style: italic; margin-top: 10px;")
        key_select_layout.addWidget(tips_label, 3, 0, 1, 2)
        
        layout.addWidget(key_select_group)
        
        # 生成参数区域
        params_group = QGroupBox("⚡ 生成参数")
        params_layout = QGridLayout(params_group)
        
        params_layout.addWidget(QLabel("并发线程数:"), 0, 0)
        self.thread_spin = QSpinBox()
        self.thread_spin.setRange(1, 2000)
        self.thread_spin.setSuffix(" 个")
        params_layout.addWidget(self.thread_spin, 0, 1)
        
        params_layout.addWidget(QLabel("失败重试次数:"), 0, 2)
        self.retry_spin = QSpinBox()
        self.retry_spin.setRange(0, 5)
        self.retry_spin.setSuffix(" 次")
        params_layout.addWidget(self.retry_spin, 0, 3)
        
        params_layout.addWidget(QLabel("图片比例:"), 1, 0)
        self.ratio_combo = QComboBox()
        self.ratio_combo.addItems(["3:2", "2:3"])
        params_layout.addWidget(self.ratio_combo, 1, 1)

        params_layout.addWidget(QLabel("生成模型:"), 1, 2)
        self.model_combo = QComboBox()
        self.model_combo.addItems(["sora_image", "gemini-2.5-flash-image"])
        self.model_combo.currentTextChanged.connect(self.on_model_changed)
        params_layout.addWidget(self.model_combo, 1, 3)
        
        layout.addWidget(params_group)
        
        # 保存路径区域
        path_group = QGroupBox("📁 保存设置")
        path_layout = QHBoxLayout(path_group)
        
        path_layout.addWidget(QLabel("保存路径:"))
        self.path_input = QLineEdit()
        self.path_input.setPlaceholderText("选择图片保存路径...")
        path_layout.addWidget(self.path_input)
        
        self.path_button = QPushButton("📁 浏览")
        self.path_button.clicked.connect(self.select_save_path)
        path_layout.addWidget(self.path_button)
        
        layout.addWidget(path_group)
        
        # 使用提示
        tips_group = QGroupBox("💡 使用提示")
        tips_layout = QVBoxLayout(tips_group)
        
        tips_text = QLabel("""
<b>API配置提示:</b><br>
• 请确保API密钥有效且有足够额度<br>
• 不同平台的API调用限制可能不同<br><br>

<b>性能优化建议:</b><br>
• 线程数建议根据API平台限制设置（通常1-50个）<br>
• 过多线程可能导致API限流<br>
• 重试次数建议设置2-3次
        """)
        tips_text.setWordWrap(True)
        tips_text.setStyleSheet("color: #666; background-color: #f8f9fa; padding: 15px; border-radius: 6px;")
        tips_layout.addWidget(tips_text)
        
        layout.addWidget(tips_group)
        layout.addStretch()
        
        self.tab_widget.addTab(config_widget, "⚙️ 基础配置")
    
    def create_style_tab(self):
        """创建风格库管理标签页"""
        style_widget = QWidget()
        layout = QVBoxLayout(style_widget)
        layout.setSpacing(16)
        layout.setContentsMargins(20, 20, 20, 20)
        
        # 顶部操作区域
        top_layout = QHBoxLayout()
        
        # 风格选择
        top_layout.addWidget(QLabel("当前风格:"))
        self.style_combo = QComboBox()
        self.style_combo.setMinimumWidth(200)
        self.style_combo.addItem("选择风格...")
        self.style_combo.currentTextChanged.connect(self.on_style_changed)
        top_layout.addWidget(self.style_combo)
        
        top_layout.addStretch()
        
        # 快速操作按钮
        self.new_style_button = QPushButton("➕ 新建")
        self.copy_style_button = QPushButton("📋 复制")
        self.delete_style_button = QPushButton("🗑️ 删除")
        
        self.new_style_button.clicked.connect(self.new_style)
        self.copy_style_button.clicked.connect(self.copy_style)
        self.delete_style_button.clicked.connect(self.delete_style)
        
        top_layout.addWidget(self.new_style_button)
        top_layout.addWidget(self.copy_style_button)
        top_layout.addWidget(self.delete_style_button)
        
        layout.addLayout(top_layout)
        
        # 主要内容区域
        main_splitter = QSplitter(Qt.Orientation.Horizontal)
        
        # 左侧：风格列表
        left_widget = QWidget()
        left_layout = QVBoxLayout(left_widget)
        
        left_layout.addWidget(QLabel("风格列表"))
        self.style_list = QListWidget()
        self.style_list.setMinimumWidth(220)
        self.style_list.currentItemChanged.connect(self.on_style_list_changed)
        left_layout.addWidget(self.style_list)
        
        # 导入导出按钮
        io_layout = QHBoxLayout()
        self.import_style_button = QPushButton("📁 导入")
        self.export_style_button = QPushButton("📤 导出")
        self.reset_style_button = QPushButton("🔄 重置")
        
        self.import_style_button.clicked.connect(self.import_styles)
        self.export_style_button.clicked.connect(self.export_styles)
        self.reset_style_button.clicked.connect(self.reset_default_styles)
        
        io_layout.addWidget(self.import_style_button)
        io_layout.addWidget(self.export_style_button)
        io_layout.addWidget(self.reset_style_button)
        left_layout.addLayout(io_layout)
        
        # 右侧：风格编辑
        right_widget = QWidget()
        right_layout = QVBoxLayout(right_widget)
        
        # 风格名称
        name_layout = QHBoxLayout()
        name_layout.addWidget(QLabel("风格名称:"))
        self.style_name_input = QLineEdit()
        self.style_name_input.setPlaceholderText("请输入风格名称...")
        name_layout.addWidget(self.style_name_input)
        right_layout.addLayout(name_layout)
        
        # 风格内容
        right_layout.addWidget(QLabel("风格内容:"))
        self.style_content_edit = QPlainTextEdit()
        self.style_content_edit.setPlaceholderText("请输入风格描述内容...\n\n例如：\n极致的超写实主义照片风格，画面呈现出顶级数码单反相机的拍摄效果...")
        right_layout.addWidget(self.style_content_edit)
        
        # 字符计数和保存按钮
        bottom_layout = QHBoxLayout()
        self.style_char_count = QLabel("字符数: 0")
        self.style_char_count.setStyleSheet("color: #666;")
        bottom_layout.addWidget(self.style_char_count)
        
        bottom_layout.addStretch()
        
        self.save_style_button = QPushButton("💾 保存风格")
        self.save_style_button.clicked.connect(self.save_current_style)
        bottom_layout.addWidget(self.save_style_button)
        
        right_layout.addLayout(bottom_layout)
        
        # 添加到分割器
        main_splitter.addWidget(left_widget)
        main_splitter.addWidget(right_widget)
        main_splitter.setSizes([250, 550])
        
        layout.addWidget(main_splitter)
        
        # 绑定文本变化事件
        self.style_name_input.textChanged.connect(self.update_style_char_count)
        self.style_content_edit.textChanged.connect(self.update_style_char_count)
        self.style_content_edit.textChanged.connect(self.on_style_content_changed)
        
        self.current_style_name = ""
        self.tab_widget.addTab(style_widget, "🎨 风格库")
    
    def create_image_tab(self):
        """创建参考图管理标签页"""
        image_widget = QWidget()
        layout = QVBoxLayout(image_widget)
        layout.setSpacing(16)
        layout.setContentsMargins(20, 20, 20, 20)
        
        # 顶部操作区域
        top_layout = QHBoxLayout()
        
        top_layout.addWidget(QLabel("分类管理:"))
        
        self.new_category_button = QPushButton("➕ 新建分类")
        self.rename_category_button = QPushButton("📝 重命名")
        self.delete_category_button = QPushButton("🗑️ 删除分类")
        
        self.new_category_button.clicked.connect(self.new_category)
        self.rename_category_button.clicked.connect(self.rename_category)
        self.delete_category_button.clicked.connect(self.delete_category)
        
        top_layout.addWidget(self.new_category_button)
        top_layout.addWidget(self.rename_category_button)
        top_layout.addWidget(self.delete_category_button)
        top_layout.addStretch()
        
        layout.addLayout(top_layout)
        
        # 主要内容区域
        main_splitter = QSplitter(Qt.Orientation.Horizontal)
        
        # 左侧：分类列表
        left_widget = QWidget()
        left_layout = QVBoxLayout(left_widget)
        
        left_layout.addWidget(QLabel("图片分类"))
        self.category_list = QListWidget()
        self.category_list.setMinimumWidth(200)
        self.category_list.currentItemChanged.connect(self.on_category_changed)
        left_layout.addWidget(self.category_list)
        
        # 右侧：图片管理
        right_widget = QWidget()
        right_layout = QVBoxLayout(right_widget)
        
        # 图片操作按钮
        image_buttons_layout = QHBoxLayout()
        image_buttons_layout.addWidget(QLabel("图片管理:"))
        
        self.add_image_button = QPushButton("➕ 添加图片")
        self.delete_image_button = QPushButton("🗑️ 删除选中")
        
        self.add_image_button.clicked.connect(self.add_image)
        self.delete_image_button.clicked.connect(self.delete_image)
        
        image_buttons_layout.addWidget(self.add_image_button)
        image_buttons_layout.addWidget(self.delete_image_button)
        image_buttons_layout.addStretch()
        
        right_layout.addLayout(image_buttons_layout)
        
        # 图片列表表格
        self.image_table = QTableWidget()
        self.image_table.setColumnCount(2)
        self.image_table.setHorizontalHeaderLabels(["图片名称", "路径/链接"])
        self.image_table.horizontalHeader().setSectionResizeMode(0, QHeaderView.ResizeMode.ResizeToContents)
        self.image_table.horizontalHeader().setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
        self.image_table.cellChanged.connect(self.on_image_changed)
        self.image_table.cellDoubleClicked.connect(self.on_image_table_double_clicked)
        right_layout.addWidget(self.image_table)
        
        # 使用说明
        tips_layout = QVBoxLayout()
        tips_label = QLabel("""
<b>使用说明:</b><br>
• 点击"添加图片"选择本地图片文件，系统会自动复制到项目目录<br>
• <b>图片名称在全局范围内必须唯一</b>，不允许在不同分类中有重复名称<br>
• 在提示词中包含图片名称，系统会自动添加对应的参考图<br>
• 建议每个提示词最多包含3-4张参考图<br>
• 支持本地图片（优先）和网络图片链接（兼容旧版本）
        """)
        tips_label.setWordWrap(True)
        tips_label.setStyleSheet("color: #666; background-color: #f8f9fa; padding: 10px; border-radius: 6px; font-size: 12px;")
        tips_layout.addWidget(tips_label)
        
        right_layout.addLayout(tips_layout)
        
        # 添加到分割器
        main_splitter.addWidget(left_widget)
        main_splitter.addWidget(right_widget)
        main_splitter.setSizes([200, 600])
        
        layout.addWidget(main_splitter)
        
        self.current_category = ""
        self.tab_widget.addTab(image_widget, "🖼️ 参考图库")
    
    def create_key_tab(self):
        """创建密钥库管理标签页"""
        key_widget = QWidget()
        layout = QVBoxLayout(key_widget)
        layout.setSpacing(16)
        layout.setContentsMargins(20, 20, 20, 20)
        
        # 顶部操作区域
        top_layout = QHBoxLayout()
        
        top_layout.addWidget(QLabel("密钥管理:"))
        
        self.new_key_button = QPushButton("➕ 新建密钥")
        self.edit_key_button = QPushButton("📝 编辑密钥")
        self.delete_key_button = QPushButton("🗑️ 删除密钥")
        
        self.new_key_button.clicked.connect(self.new_key)
        self.edit_key_button.clicked.connect(self.edit_key)
        self.delete_key_button.clicked.connect(self.delete_key)
        
        top_layout.addWidget(self.new_key_button)
        top_layout.addWidget(self.edit_key_button)
        top_layout.addWidget(self.delete_key_button)
        top_layout.addStretch()
        
        layout.addLayout(top_layout)
        
        # 主要内容区域
        main_splitter = QSplitter(Qt.Orientation.Horizontal)
        
        # 左侧：密钥列表
        left_widget = QWidget()
        left_layout = QVBoxLayout(left_widget)
        
        left_layout.addWidget(QLabel("密钥列表"))
        self.key_list = QListWidget()
        self.key_list.setMinimumWidth(220)
        self.key_list.currentItemChanged.connect(self.on_key_changed)
        left_layout.addWidget(self.key_list)
        
        # 右侧：密钥详情
        right_widget = QWidget()
        right_layout = QVBoxLayout(right_widget)
        
        # 密钥详情标题
        right_layout.addWidget(QLabel("密钥详情"))
        
        # 详情显示区域
        self.key_details_widget = QWidget()
        details_layout = QGridLayout(self.key_details_widget)
        
        # 密钥名称
        details_layout.addWidget(QLabel("名称:"), 0, 0)
        self.key_detail_name = QLabel("--")
        self.key_detail_name.setStyleSheet("font-weight: bold; color: #1976d2;")
        details_layout.addWidget(self.key_detail_name, 0, 1)
        
        # 密钥平台
        details_layout.addWidget(QLabel("平台:"), 1, 0)
        self.key_detail_platform = QLabel("--")
        details_layout.addWidget(self.key_detail_platform, 1, 1)
        
        # 密钥值（加密显示）
        details_layout.addWidget(QLabel("密钥:"), 2, 0)
        key_value_layout = QHBoxLayout()
        self.key_detail_value = QLabel("--")
        self.key_detail_value.setStyleSheet("font-family: monospace; background-color: #f5f5f5; padding: 5px; border-radius: 3px;")
        key_value_layout.addWidget(self.key_detail_value)
        
        self.toggle_key_detail_button = QPushButton("👁️")
        self.toggle_key_detail_button.setMaximumWidth(40)
        self.toggle_key_detail_button.clicked.connect(self.toggle_key_detail_visibility)
        key_value_layout.addWidget(self.toggle_key_detail_button)
        
        details_layout.addLayout(key_value_layout, 2, 1)
        
        # 创建时间
        details_layout.addWidget(QLabel("创建时间:"), 3, 0)
        self.key_detail_created = QLabel("--")
        details_layout.addWidget(self.key_detail_created, 3, 1)
        
        # 最后使用时间
        details_layout.addWidget(QLabel("最后使用:"), 4, 0)
        self.key_detail_last_used = QLabel("--")
        details_layout.addWidget(self.key_detail_last_used, 4, 1)
        
        right_layout.addWidget(self.key_details_widget)
        
        # 使用说明
        tips_layout = QVBoxLayout()
        tips_label = QLabel("""
<b>使用说明:</b><br>
• 点击"新建密钥"添加新的API密钥<br>
• 为每个密钥设置容易识别的名称<br>
• 在基础配置中可以快速切换密钥<br>
• 支持云雾AI、API易、apicore三个平台<br>
• 密钥会安全保存在本地配置文件中
        """)
        tips_label.setWordWrap(True)
        tips_label.setStyleSheet("color: #666; background-color: #f8f9fa; padding: 10px; border-radius: 6px; font-size: 12px;")
        tips_layout.addWidget(tips_label)
        
        right_layout.addLayout(tips_layout)
        right_layout.addStretch()
        
        # 添加到分割器
        main_splitter.addWidget(left_widget)
        main_splitter.addWidget(right_widget)
        main_splitter.setSizes([250, 550])
        
        layout.addWidget(main_splitter)
        
        # 初始化状态
        self.current_selected_key = ""
        self.key_detail_visible = False
        
        self.tab_widget.addTab(key_widget, "🔑 密钥库")
    

    
    def select_save_path(self):
        """选择保存路径"""
        path = QFileDialog.getExistingDirectory(self, "选择保存路径")
        if path:
            self.path_input.setText(path)
    
    def load_settings(self):
        """加载设置到界面"""
        # 基础配置
        self.thread_spin.setValue(self.thread_count)
        self.retry_spin.setValue(self.retry_count)
        self.path_input.setText(self.save_path)
        self.ratio_combo.setCurrentText(self.image_ratio)
        self.model_combo.setCurrentText(self.current_model)  # 新增：设置当前模型
        
        # 风格库
        self.refresh_style_combo()
        self.refresh_style_list()
        if self.current_style and self.current_style in self.style_library:
            self.style_combo.setCurrentText(self.current_style)
            # 确保custom_style_content与选择的风格同步
            if not self.custom_style_content or self.custom_style_content.strip() == "":
                self.custom_style_content = self.style_library[self.current_style]['content']
        
        # 参考图
        self.refresh_category_list()
        
        # 密钥库
        self.refresh_key_list()
        self.refresh_key_selector()
    
    def on_model_changed(self, model_name):
        """模型选择改变"""
        if model_name and self.parent():
            self.current_model = model_name          # 更新本地状态
            self.parent().current_model = model_name # 更新父窗口
            self.parent().save_config()              # 保存配置
            logging.info(f"模型已切换为: {model_name}")

    def accept_settings(self):
        if self.parent():
            # 更新主窗口的配置
            self.parent().thread_count = self.thread_spin.value()
            self.parent().retry_count = self.retry_spin.value()
            self.parent().save_path = self.path_input.text()
            self.parent().image_ratio = self.ratio_combo.currentText()
            self.parent().current_model = self.current_model  # 新增：保存当前模型
            self.parent().style_library = self.style_library
            self.parent().category_links = self.category_links
            self.parent().current_style = self.current_style
            self.parent().custom_style_content = self.custom_style_content
            self.parent().key_library = self.key_library
            self.parent().current_key_name = self.current_key_name
            
            # 刷新主窗口界面
            self.parent().refresh_ui_after_settings()
            
            # 保存配置
            self.parent().save_config()

        # 关闭弹窗
        logging.warning("[EXIT-PATH] KeyLibraryDialog about to accept")
        self.accept()
    
    # ========== 密钥库管理方法 ==========
    
    def refresh_key_list(self):
        """刷新密钥列表"""
        self.key_list.clear()
        for name, key_data in self.key_library.items():
            item = QListWidgetItem(name)
            platform = key_data.get('platform', '未知')
            last_used = key_data.get('last_used', '从未使用')
            item.setToolTip(f"平台: {platform}\n最后使用: {last_used}")
            
            # 如果是当前选中的密钥，高亮显示
            if name == self.current_key_name:
                item.setBackground(QColor("#e3f2fd"))
            
            self.key_list.addItem(item)
    
    def on_key_changed(self, current, previous):
        """密钥选择改变"""
        if current:
            key_name = current.text()
            self.current_selected_key = key_name
            self.load_key_details(key_name)
        else:
            self.current_selected_key = ""
            self.clear_key_details()
    
    def load_key_details(self, key_name):
        """加载密钥详情"""
        if key_name in self.key_library:
            key_data = self.key_library[key_name]
            self.key_detail_name.setText(key_data['name'])
            self.key_detail_platform.setText(key_data['platform'])
            
            # 默认隐藏密钥值
            self.key_detail_visible = False
            self.key_detail_value.setText("*" * 20)
            self.toggle_key_detail_button.setText("👁️")
            
            self.key_detail_created.setText(key_data.get('created_time', '未知'))
            self.key_detail_last_used.setText(key_data.get('last_used', '从未使用'))
    
    def clear_key_details(self):
        """清空密钥详情"""
        self.key_detail_name.setText("--")
        self.key_detail_platform.setText("--")
        self.key_detail_value.setText("--")
        self.key_detail_created.setText("--")
        self.key_detail_last_used.setText("--")
        self.toggle_key_detail_button.setText("👁️")
    
    def toggle_key_detail_visibility(self):
        """切换密钥详情显示/隐藏"""
        if not self.current_selected_key or self.current_selected_key not in self.key_library:
            return
        
        if self.key_detail_visible:
            self.key_detail_value.setText("*" * 20)
            self.toggle_key_detail_button.setText("👁️")
            self.key_detail_visible = False
        else:
            key_data = self.key_library[self.current_selected_key]
            self.key_detail_value.setText(key_data['api_key'])
            self.toggle_key_detail_button.setText("🙈")
            self.key_detail_visible = True
    
    def new_key(self):
        """新建密钥"""
        dialog = KeyEditDialog(self)
        if dialog.exec() == QDialog.DialogCode.Accepted:
            key_data = dialog.get_key_data()
            self.key_library[key_data['name']] = key_data
            self.refresh_key_list()
            self.refresh_key_selector()  # 同时刷新基础配置的密钥选择器
            # 选中新创建的密钥
            items = self.key_list.findItems(key_data['name'], Qt.MatchFlag.MatchExactly)
            if items:
                self.key_list.setCurrentItem(items[0])
    
    def edit_key(self):
        """编辑密钥"""
        if not self.current_selected_key:
            QMessageBox.warning(self, "提示", "请先选择要编辑的密钥")
            return
        
        key_data = self.key_library[self.current_selected_key]
        dialog = KeyEditDialog(self, key_data)
        if dialog.exec() == QDialog.DialogCode.Accepted:
            new_key_data = dialog.get_key_data()
            
            # 如果名称改变了，需要删除旧的密钥
            if new_key_data['name'] != self.current_selected_key:
                del self.key_library[self.current_selected_key]
                # 如果当前使用的密钥名称改变了，需要更新current_key_name
                if self.current_key_name == self.current_selected_key:
                    self.current_key_name = new_key_data['name']
            
            self.key_library[new_key_data['name']] = new_key_data
            self.refresh_key_list()
            self.refresh_key_selector()  # 同时刷新基础配置的密钥选择器
            # 选中编辑后的密钥
            items = self.key_list.findItems(new_key_data['name'], Qt.MatchFlag.MatchExactly)
            if items:
                self.key_list.setCurrentItem(items[0])
    
    def delete_key(self):
        """删除密钥"""
        if not self.current_selected_key:
            QMessageBox.warning(self, "提示", "请先选择要删除的密钥")
            return
        
        reply = QMessageBox.question(
            self, 
            "确认删除", 
            f"确定要删除密钥 '{self.current_selected_key}' 吗？\n此操作不可撤销。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )
        
        if reply == QMessageBox.StandardButton.Yes:
            # 如果删除的是当前使用的密钥，清空当前密钥
            if self.current_key_name == self.current_selected_key:
                self.current_key_name = ""
            
            del self.key_library[self.current_selected_key]
            self.refresh_key_list()
            self.refresh_key_selector()  # 同时刷新基础配置的密钥选择器
            self.clear_key_details()
            self.current_selected_key = ""
    
    def refresh_key_selector(self):
        """刷新密钥选择下拉框"""
        self.key_selector_combo.blockSignals(True)
        self.key_selector_combo.clear()
        
        if not self.key_library:
            self.key_selector_combo.addItem("请先在密钥库中添加密钥...")
        else:
            self.key_selector_combo.addItem("-- 请选择密钥 --")
            # 添加所有密钥
            for key_name in self.key_library.keys():
                self.key_selector_combo.addItem(key_name)
        
        self.key_selector_combo.blockSignals(False)
        
        # 设置当前选中的密钥并更新显示
        if self.current_key_name and self.current_key_name in self.key_library:
            self.key_selector_combo.setCurrentText(self.current_key_name)
            self.update_key_display(self.current_key_name)
        else:
            self.clear_key_display()
    
    def on_key_selected(self, key_name):
        """密钥选择改变"""
        if key_name.startswith("请先在密钥库") or key_name.startswith("-- 请选择密钥"):
            self.current_key_name = ""
            self.clear_key_display()
        else:
            if key_name in self.key_library:
                key_data = self.key_library[key_name]
                self.current_key_name = key_name
                
                # 更新密钥显示
                self.update_key_display(key_name)
                
                # 更新最后使用时间
                key_data['last_used'] = time.strftime('%Y-%m-%d %H:%M:%S')
    
    def update_key_display(self, key_name):
        """更新密钥显示信息"""
        if key_name in self.key_library:
            key_data = self.key_library[key_name]
            self.current_platform_label.setText(key_data['platform'])
            self.current_last_used_label.setText(key_data.get('last_used', '从未使用'))
    
    def clear_key_display(self):
        """清空密钥显示信息"""
        self.current_platform_label.setText("--")
        self.current_last_used_label.setText("--")
    
    # ========== 参考图管理辅助方法 ==========
    
    def check_image_name_unique(self, name, exclude_category=None, exclude_name=None):
        """检查图片名称是否全局唯一"""
        for category, images in self.category_links.items():
            # 如果指定了排除的分类和名称（编辑时使用），则跳过
            if exclude_category and exclude_name and category == exclude_category:
                for img in images:
                    if img['name'] == exclude_name:
                        continue
                    if img['name'] == name:
                        return False, category
            else:
                for img in images:
                    if img['name'] == name:
                        return False, category
        return True, None
    
    def get_unique_image_name(self, base_name, exclude_category=None, exclude_name=None):
        """获取唯一的图片名称"""
        unique, _ = self.check_image_name_unique(base_name, exclude_category, exclude_name)
        if unique:
            return base_name
        
        # 如果名称重复，添加数字后缀
        counter = 1
        while True:
            new_name = f"{base_name}_{counter}"
            unique, _ = self.check_image_name_unique(new_name, exclude_category, exclude_name)
            if unique:
                return new_name
            counter += 1
    
    # ========== 风格库管理方法 ==========
    
    def refresh_style_combo(self):
        """刷新风格选择下拉框"""
        self.style_combo.blockSignals(True)
        self.style_combo.clear()
        self.style_combo.addItem("选择风格...")
        
        for style_name in self.style_library.keys():
            self.style_combo.addItem(style_name)
        
        self.style_combo.blockSignals(False)
        
        # 同步更新主界面的风格选择器（如果主窗口存在且有风格选择器）
        if self.parent() and hasattr(self.parent(), 'main_style_combo'):
            self.parent().refresh_main_style_combo()
    
    def refresh_style_list(self):
        """刷新风格列表"""
        self.style_list.clear()
        for name, style_data in self.style_library.items():
            item = QListWidgetItem(name)
            usage_count = style_data.get('usage_count', 0)
            item.setToolTip(f"使用次数: {usage_count}\n分类: {style_data.get('category', '未分类')}\n创建时间: {style_data.get('created_time', '未知')}")
            self.style_list.addItem(item)
    
    def on_style_changed(self, style_name):
        """风格选择改变时的处理"""
        if style_name == "选择风格..." or style_name == "":
            self.current_style = ""
            self.custom_style_content = ""  # 清空自定义风格内容
        else:
            if style_name in self.style_library:
                self.current_style = style_name
                # 重要：将选中的风格内容同步到custom_style_content
                self.custom_style_content = self.style_library[style_name]['content']
                # 在列表中选中对应项
                items = self.style_list.findItems(style_name, Qt.MatchFlag.MatchExactly)
                if items:
                    self.style_list.setCurrentItem(items[0])
    
    def on_style_list_changed(self, current, previous):
        """风格列表选择改变"""
        if current:
            style_name = current.text()
            if style_name in self.style_library:
                self.load_style_to_editor(style_name)
                self.current_style_name = style_name
                # 更新风格选择状态
                self.current_style = style_name
                self.custom_style_content = self.style_library[style_name]['content']
                # 同步到下拉框
                self.style_combo.blockSignals(True)
                self.style_combo.setCurrentText(style_name)
                self.style_combo.blockSignals(False)
        else:
            self.clear_style_editor()
            self.current_style_name = ""
            self.current_style = ""
            self.custom_style_content = ""
    
    def load_style_to_editor(self, style_name):
        """将风格加载到编辑器"""
        style_data = self.style_library[style_name]
        self.style_name_input.setText(style_name)
        self.style_content_edit.setPlainText(style_data['content'])
        self.update_style_char_count()
    
    def clear_style_editor(self):
        """清空风格编辑器"""
        self.style_name_input.clear()
        self.style_content_edit.clear()
        self.update_style_char_count()
    
    def update_style_char_count(self):
        """更新字符计数"""
        name_len = len(self.style_name_input.text())
        content_len = len(self.style_content_edit.toPlainText())
        self.style_char_count.setText(f"名称: {name_len} 字符 | 内容: {content_len} 字符")
    
    def on_style_content_changed(self):
        """风格内容改变时的处理"""
        # 实时更新custom_style_content，确保与编辑器内容同步
        self.custom_style_content = self.style_content_edit.toPlainText()
    
    def new_style(self):
        """新建风格"""
        new_name = self.generate_new_style_name()
        
        new_style = {
            'name': new_name,
            'content': '',
            'category': '自定义风格',
            'created_time': time.strftime('%Y-%m-%d %H:%M:%S'),
            'usage_count': 0
        }
        
        self.style_library[new_name] = new_style
        self.refresh_style_list()
        self.refresh_style_combo()
        
        items = self.style_list.findItems(new_name, Qt.MatchFlag.MatchExactly)
        if items:
            self.style_list.setCurrentItem(items[0])
    
    def generate_new_style_name(self):
        """生成新的风格名称"""
        base_name = "新风格"
        counter = 1
        new_name = base_name
        
        while new_name in self.style_library:
            new_name = f"{base_name}{counter}"
            counter += 1
        
        return new_name
    
    def copy_style(self):
        """复制当前选中的风格"""
        if not self.current_style_name:
            QMessageBox.warning(self, "提示", "请先选择要复制的风格")
            return
        
        original_style = self.style_library[self.current_style_name]
        copy_name = f"{self.current_style_name}_副本"
        counter = 1
        
        while copy_name in self.style_library:
            copy_name = f"{self.current_style_name}_副本{counter}"
            counter += 1
        
        copied_style = {
            'name': copy_name,
            'content': original_style['content'],
            'category': original_style['category'],
            'created_time': time.strftime('%Y-%m-%d %H:%M:%S'),
            'usage_count': 0
        }
        
        self.style_library[copy_name] = copied_style
        self.refresh_style_list()
        self.refresh_style_combo()
        
        items = self.style_list.findItems(copy_name, Qt.MatchFlag.MatchExactly)
        if items:
            self.style_list.setCurrentItem(items[0])
    
    def delete_style(self):
        """删除当前选中的风格"""
        if not self.current_style_name:
            QMessageBox.warning(self, "提示", "请先选择要删除的风格")
            return
        
        reply = QMessageBox.question(
            self, 
            "确认删除", 
            f"确定要删除风格 '{self.current_style_name}' 吗？\n此操作不可撤销。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )
        
        if reply == QMessageBox.StandardButton.Yes:
            del self.style_library[self.current_style_name]
            self.refresh_style_list()
            self.refresh_style_combo()
            self.clear_style_editor()
            self.current_style_name = ""
    
    def save_current_style(self):
        """保存当前编辑的风格"""
        new_name = self.style_name_input.text().strip()
        new_content = self.style_content_edit.toPlainText().strip()
        
        if not new_name:
            QMessageBox.warning(self, "错误", "风格名称不能为空！")
            return
        
        if not new_content:
            QMessageBox.warning(self, "错误", "风格内容不能为空！")
            return
        
        if new_name != self.current_style_name and new_name in self.style_library:
            QMessageBox.warning(self, "错误", f"风格名称 '{new_name}' 已存在！")
            return
        
        if self.current_style_name and new_name != self.current_style_name:
            old_data = self.style_library[self.current_style_name]
            del self.style_library[self.current_style_name]
            
            self.style_library[new_name] = {
                'name': new_name,
                'content': new_content,
                'category': old_data.get('category', '自定义风格'),
                'created_time': old_data.get('created_time', time.strftime('%Y-%m-%d %H:%M:%S')),
                'usage_count': old_data.get('usage_count', 0)
            }
        else:
            if self.current_style_name in self.style_library:
                self.style_library[self.current_style_name]['content'] = new_content
                if new_name != self.current_style_name:
                    self.style_library[self.current_style_name]['name'] = new_name
            else:
                self.style_library[new_name] = {
                    'name': new_name,
                    'content': new_content,
                    'category': '自定义风格',
                    'created_time': time.strftime('%Y-%m-%d %H:%M:%S'),
                    'usage_count': 0
                }
        
        self.current_style_name = new_name
        self.refresh_style_list()
        self.refresh_style_combo()
        
        items = self.style_list.findItems(new_name, Qt.MatchFlag.MatchExactly)
        if items:
            self.style_list.setCurrentItem(items[0])
        
        QMessageBox.information(self, "成功", f"风格 '{new_name}' 已保存！")
    
    def import_styles(self):
        """从文件导入风格"""
        file_path, _ = QFileDialog.getOpenFileName(
            self, 
            "导入风格文件", 
            "", 
            "JSON Files (*.json);;All Files (*)"
        )
        
        if file_path:
            try:
                with open(file_path, 'r', encoding='utf-8') as f:
                    imported_data = json.load(f)
                
                imported_count = 0
                for name, style_data in imported_data.items():
                    final_name = name
                    counter = 1
                    while final_name in self.style_library:
                        final_name = f"{name}_导入{counter}"
                        counter += 1
                    
                    self.style_library[final_name] = style_data
                    imported_count += 1
                
                self.refresh_style_list()
                self.refresh_style_combo()
                QMessageBox.information(self, "导入成功", f"成功导入 {imported_count} 个风格")
                
            except Exception as e:
                QMessageBox.critical(self, "导入失败", f"导入风格失败: {str(e)}")
    
    def export_styles(self):
        """导出风格到文件"""
        if not self.style_library:
            QMessageBox.warning(self, "提示", "没有可导出的风格")
            return
        
        file_path, _ = QFileDialog.getSaveFileName(
            self,
            "导出风格文件",
            f"sora_styles_{time.strftime('%Y%m%d_%H%M%S')}.json",
            "JSON Files (*.json);;All Files (*)"
        )
        
        if file_path:
            try:
                with open(file_path, 'w', encoding='utf-8') as f:
                    json.dump(self.style_library, f, indent=2, ensure_ascii=False)
                
                QMessageBox.information(self, "导出成功", f"已导出 {len(self.style_library)} 个风格到:\n{file_path}")
                
            except Exception as e:
                QMessageBox.critical(self, "导出失败", f"导出风格失败: {str(e)}")
    
    def reset_default_styles(self):
        """重置为默认风格"""
        reply = QMessageBox.question(
            self,
            "确认重置",
            "确定要重置为默认风格库吗？\n这将清除所有自定义风格！",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )
        
        if reply == QMessageBox.StandardButton.Yes:
            self.style_library = {
                '超写实风格': {
                    'name': '超写实风格',
                    'content': '极致的超写实主义照片风格，画面呈现出顶级数码单反相机（如佳能EOS R5）搭配高质量定焦镜头（如85mm f/1.2）的拍摄效果。明亮、均匀，光影过渡微妙且真实，无明显阴影。绝对真实的全彩照片，无任何色彩滤镜。色彩如同在D65标准光源环境下拍摄，白平衡极其精准，所见即所得。色彩干净通透，类似于现代商业广告摄影风格。严禁任何形式的棕褐色调、复古滤镜或暖黄色偏色。画面高度细腻，细节极其丰富，达到8K分辨率的视觉效果。追求极致的清晰度和纹理表现，所有物体的材质质感都应逼真呈现，无噪点，无失真。',
                    'category': '摄影风格',
                    'created_time': '2024-01-01 12:00:00',
                    'usage_count': 0
                },
                '动漫风格': {
                    'name': '动漫风格',
                    'content': '二次元动漫风格，色彩鲜艳饱满，线条清晰，具有典型的日式动漫美学特征。人物造型精致，表情生动，背景细腻。',
                    'category': '插画风格',
                    'created_time': '2024-01-01 12:01:00',
                    'usage_count': 0
                },
                '油画风格': {
                    'name': '油画风格',
                    'content': '经典油画艺术风格，笔触丰富，色彩层次分明，具有厚重的质感和艺术气息。光影效果自然，构图典雅。',
                    'category': '艺术风格',
                    'created_time': '2024-01-01 12:02:00',
                    'usage_count': 0
                }
            }
            
            self.refresh_style_list()
            self.refresh_style_combo()
            self.clear_style_editor()
            self.current_style_name = ""
            
            QMessageBox.information(self, "重置完成", "已重置为默认风格库")
    
    # ========== 参考图管理方法 ==========
    
    def refresh_category_list(self):
        """刷新分类列表"""
        self.category_list.clear()
        for category in self.category_links.keys():
            item = QListWidgetItem(category)
            image_count = len(self.category_links[category])
            item.setToolTip(f"图片数量: {image_count}")
            self.category_list.addItem(item)
    
    def on_category_changed(self, current, previous):
        """分类选择改变"""
        if current:
            category_name = current.text()
            self.current_category = category_name
            self.load_images_to_table(category_name)
        else:
            self.clear_image_table()
            self.current_category = ""
    
    def load_images_to_table(self, category_name):
        """将图片加载到表格"""
        images = self.category_links.get(category_name, [])
        self.image_table.setRowCount(len(images))
        
        self.image_table.blockSignals(True)
        for row, image in enumerate(images):
            name_item = QTableWidgetItem(image.get('name', ''))
            self.image_table.setItem(row, 0, name_item)
            
            # 显示路径或URL
            if 'path' in image and image['path']:
                # 本地图片，显示路径
                path_item = QTableWidgetItem(image['path'])
                path_item.setToolTip(f"本地图片: {image['path']}")
            else:
                # 网络图片，显示URL
                path_item = QTableWidgetItem(image.get('url', ''))
                path_item.setToolTip(f"网络图片: {image.get('url', '')}")
            
            self.image_table.setItem(row, 1, path_item)
        self.image_table.blockSignals(False)
    
    def clear_image_table(self):
        """清空图片表格"""
        self.image_table.setRowCount(0)
    
    def new_category(self):
        """新建分类"""
        name, ok = QInputDialog.getText(self, "新建分类", "请输入分类名称:")
        if ok and name and name not in self.category_links:
            # 创建分类配置
            self.category_links[name] = []
            # 创建分类目录
            create_category_directory(name)
            self.refresh_category_list()
            items = self.category_list.findItems(name, Qt.MatchFlag.MatchExactly)
            if items:
                self.category_list.setCurrentItem(items[0])
            logging.info(f"创建新分类: {name}")
        elif ok and name in self.category_links:
            QMessageBox.warning(self, "错误", "分类名称已存在！")
    
    def rename_category(self):
        """重命名当前分类"""
        if not self.current_category:
            QMessageBox.warning(self, "提示", "请先选择要重命名的分类")
            return
            
        name, ok = QInputDialog.getText(self, "重命名分类", "请输入新名称:", text=self.current_category)
        if ok and name and name != self.current_category:
            if name in self.category_links:
                QMessageBox.warning(self, "错误", "分类名称已存在！")
                return
            
            # 更新配置
            old_category = self.current_category
            self.category_links[name] = self.category_links.pop(self.current_category)
            
            # 重命名目录
            rename_category_directory(old_category, name)
            
            # 更新图片路径（如果有本地图片的话）
            for image in self.category_links[name]:
                if 'path' in image and image['path'].startswith(f"images/{old_category}/"):
                    image['path'] = image['path'].replace(f"images/{old_category}/", f"images/{name}/")
            
            self.current_category = name
            self.refresh_category_list()
            
            items = self.category_list.findItems(name, Qt.MatchFlag.MatchExactly)
            if items:
                self.category_list.setCurrentItem(items[0])
            
            logging.info(f"重命名分类: {old_category} -> {name}")
    
    def delete_category(self):
        """删除当前选中的分类"""
        if not self.current_category:
            QMessageBox.warning(self, "提示", "请先选择要删除的分类")
            return
        
        reply = QMessageBox.question(
            self, 
            "确认删除", 
            f"确定要删除分类 '{self.current_category}' 吗？\n此操作会删除分类目录下的所有图片文件，不可撤销。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )
        
        if reply == QMessageBox.StandardButton.Yes:
            # 删除目录及其内容
            delete_category_directory(self.current_category)
            # 删除配置
            del self.category_links[self.current_category]
            self.refresh_category_list()
            self.clear_image_table()
            logging.info(f"删除分类: {self.current_category}")
            self.current_category = ""
    
    def add_image(self):
        """添加图片"""
        if not self.current_category:
            QMessageBox.warning(self, "提示", "请先选择分类")
            return
        
        # 弹出文件选择对话框
        file_path, _ = QFileDialog.getOpenFileName(
            self,
            "选择图片文件",
            "",
            "图片文件 (*.png *.jpg *.jpeg *.gif *.bmp *.webp);;所有文件 (*)"
        )
        
        if file_path:
            # 获取图片名称（用户可以修改）
            default_name = Path(file_path).stem
            
            while True:
                name, ok = QInputDialog.getText(
                    self, 
                    "输入图片名称", 
                    "请输入图片名称（用于在提示词中引用）:\n注意：图片名称在全局范围内必须唯一",
                    text=default_name
                )
                
                if not ok:
                    return
                    
                if not name.strip():
                    QMessageBox.warning(self, "提示", "图片名称不能为空")
                    continue
                
                name = name.strip()
                
                # 检查名称是否全局唯一
                unique, existing_category = self.check_image_name_unique(name)
                if not unique:
                    reply = QMessageBox.question(
                        self, 
                        "名称重复", 
                        f"图片名称 '{name}' 已存在于分类 '{existing_category}' 中。\n\n"
                        f"是否使用建议的唯一名称 '{self.get_unique_image_name(name)}' ？",
                        QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No | QMessageBox.StandardButton.Cancel,
                        QMessageBox.StandardButton.Yes
                    )
                    
                    if reply == QMessageBox.StandardButton.Yes:
                        name = self.get_unique_image_name(name)
                        break
                    elif reply == QMessageBox.StandardButton.No:
                        default_name = name  # 保持用户输入的名称作为下次的默认值
                        continue
                    else:  # Cancel
                        return
                else:
                    break
            
            try:
                # 复制图片到分类目录
                relative_path = copy_image_to_category(file_path, self.current_category, name)
                
                # 添加到配置中
                images = self.category_links[self.current_category]
                images.append({
                    'name': name,
                    'path': relative_path,
                    'url': ''  # 保留URL字段以兼容旧版本
                })
                
                self.load_images_to_table(self.current_category)
                QMessageBox.information(self, "成功", f"图片 '{name}' 已添加到分类 '{self.current_category}'")
                
            except Exception as e:
                QMessageBox.critical(self, "错误", f"添加图片失败: {str(e)}")
                logging.error(f"添加图片失败: {e}")
    
    def delete_image(self):
        """删除选中的图片"""
        if not self.current_category:
            QMessageBox.warning(self, "提示", "请先选择分类")
            return
        
        selected_rows = set(idx.row() for idx in self.image_table.selectedIndexes())
        if not selected_rows:
            QMessageBox.warning(self, "提示", "请先选择要删除的图片")
            return
        
        reply = QMessageBox.question(
            self,
            "确认删除",
            f"确定要删除选中的 {len(selected_rows)} 张图片吗？\n此操作会删除本地图片文件，不可撤销。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )
        
        if reply == QMessageBox.StandardButton.Yes:
            images = self.category_links[self.current_category]
            deleted_count = 0
            
            for row in sorted(selected_rows, reverse=True):
                if 0 <= row < len(images):
                    image = images[row]
                    
                    # 删除本地文件（如果存在path字段）
                    if 'path' in image and image['path']:
                        local_path = APP_PATH / image['path']
                        if local_path.exists():
                            try:
                                local_path.unlink()
                                logging.info(f"删除本地图片文件: {local_path}")
                            except Exception as e:
                                logging.error(f"删除本地图片文件失败: {e}")
                    
                    # 从配置中删除
                    images.pop(row)
                    deleted_count += 1
            
            self.load_images_to_table(self.current_category)
            if deleted_count > 0:
                QMessageBox.information(self, "删除完成", f"已删除 {deleted_count} 张图片")
    
    def on_image_changed(self, row, column):
        """图片信息改变时"""
        if not self.current_category:
            return
        
        images = self.category_links[self.current_category]
        if 0 <= row < len(images):
            name = self.image_table.item(row, 0).text() if self.image_table.item(row, 0) else ''
            path_or_url = self.image_table.item(row, 1).text() if self.image_table.item(row, 1) else ''
            
            # 如果修改的是名称列（column 0），需要检查唯一性
            if column == 0 and name.strip():
                old_name = images[row]['name']
                new_name = name.strip()
                
                # 如果名称确实改变了，检查全局唯一性
                if new_name != old_name:
                    unique, existing_category = self.check_image_name_unique(new_name, self.current_category, old_name)
                    if not unique:
                        QMessageBox.warning(
                            self, 
                            "名称重复", 
                            f"图片名称 '{new_name}' 已存在于分类 '{existing_category}' 中。\n"
                            f"图片名称在全局范围内必须唯一。"
                        )
                        # 恢复原名称
                        self.image_table.item(row, 0).setText(old_name)
                        return
            
            # 如果是路径格式（以images/开头），更新path字段；否则更新url字段
            if path_or_url.startswith('images/'):
                images[row] = {'name': name, 'path': path_or_url, 'url': images[row].get('url', '')}
            else:
                images[row] = {'name': name, 'url': path_or_url, 'path': images[row].get('path', '')}
    
    def on_image_table_double_clicked(self, row, column):
        """图片表格双击事件 - 预览图片"""
        if not self.current_category:
            return
        
        images = self.category_links[self.current_category]
        if 0 <= row < len(images):
            image = images[row]
            image_name = image.get('name', '')
            
            if 'path' in image and image['path']:
                # 本地图片预览
                local_path = APP_PATH / image['path']
                if local_path.exists():
                    self.show_image_preview(image_name, str(local_path), is_local=True)
                else:
                    QMessageBox.warning(self, "文件不存在", f"本地图片文件不存在:\n{local_path}")
            elif 'url' in image and image['url']:
                # 网络图片预览（显示URL信息）
                self.show_image_preview(image_name, image['url'], is_local=False)
            else:
                QMessageBox.information(self, "提示", "该图片没有有效的路径或链接")
    
    def show_image_preview(self, image_name, path_or_url, is_local=True):
        """显示图片预览对话框"""
        dialog = QDialog(self)
        dialog.setWindowTitle(f"图片预览 - {image_name}")
        dialog.resize(600, 500)
        
        layout = QVBoxLayout(dialog)
        
        # 图片显示区域
        image_label = QLabel()
        image_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        image_label.setStyleSheet("border: 1px solid #ddd; background-color: #f9f9f9;")
        image_label.setMinimumSize(500, 400)
        
        if is_local:
            # 本地图片
            try:
                pixmap = QPixmap(path_or_url)
                if not pixmap.isNull():
                    # 缩放图片以适应显示区域
                    scaled_pixmap = pixmap.scaled(
                        480, 380,
                        Qt.AspectRatioMode.KeepAspectRatio,
                        Qt.TransformationMode.SmoothTransformation
                    )
                    image_label.setPixmap(scaled_pixmap)
                else:
                    image_label.setText("无法加载图片")
            except Exception as e:
                image_label.setText(f"加载图片失败:\n{str(e)}")
        else:
            # 网络图片显示链接信息
            image_label.setText(f"网络图片:\n{path_or_url}\n\n(双击此区域在浏览器中打开)")
            image_label.setWordWrap(True)
            image_label.mousePressEvent = lambda event: self.open_url_in_browser(path_or_url)
            image_label.setStyleSheet("border: 1px solid #ddd; background-color: #f0f8ff; padding: 20px; cursor: pointer;")
        
        layout.addWidget(image_label)
        
        # 信息标签
        info_label = QLabel(f"图片名称: {image_name}\n路径: {path_or_url}")
        info_label.setStyleSheet("color: #666; font-size: 12px; padding: 10px;")
        info_label.setWordWrap(True)
        layout.addWidget(info_label)
        
        # 关闭按钮
        close_button = QPushButton("关闭")
        close_button.clicked.connect(dialog.close)
        layout.addWidget(close_button)
        
        dialog.exec()
    
    def open_url_in_browser(self, url):
        """在浏览器中打开URL"""
        try:
            import webbrowser
            webbrowser.open(url)
        except Exception as e:
            QMessageBox.warning(self, "错误", f"无法打开链接: {str(e)}")

class PromptEditDialog(QDialog):
    """提示词编辑对话框"""
    
    def __init__(self, prompt_text, prompt_number, parent=None):
        super().__init__(parent)
        self.prompt_text = prompt_text
        self.prompt_number = prompt_number
        self.setWindowTitle(f"编辑提示词 - 编号: {prompt_number}")
        self.setModal(True)
        self.resize(700, 500)
        self.setMinimumSize(600, 400)
        
        # 设置窗口居中
        self.center_on_screen()
        
        self.setup_ui()
        
        # 设置样式
        self.setStyleSheet("""
            QDialog {
                background-color: #f5f5f5;
            }
            QTextEdit {
                border: 2px solid #ddd;
                border-radius: 8px;
                padding: 12px;
                font-size: 14px;
                background-color: white;
                line-height: 1.5;
            }
            QTextEdit:focus {
                border-color: #1976d2;
            }
            QPushButton {
                padding: 10px 20px;
                font-size: 14px;
                font-weight: bold;
                border-radius: 6px;
            }
            QPushButton#confirm {
                background-color: #4caf50;
                color: white;
                border: none;
            }
            QPushButton#confirm:hover {
                background-color: #45a049;
            }
            QPushButton#cancel {
                background-color: #f44336;
                color: white;
                border: none;
            }
            QPushButton#cancel:hover {
                background-color: #da190b;
            }
        """)
    
    def center_on_screen(self):
        """将对话框居中显示"""
        if self.parent():
            parent_geometry = self.parent().geometry()
            x = parent_geometry.x() + (parent_geometry.width() - self.width()) // 2
            y = parent_geometry.y() + (parent_geometry.height() - self.height()) // 2
            self.move(x, y)
    
    def setup_ui(self):
        """设置UI界面"""
        layout = QVBoxLayout(self)
        layout.setSpacing(16)
        layout.setContentsMargins(20, 20, 20, 20)
        
        # 标题和说明
        title_label = QLabel(f"📝 编辑提示词 (编号: {self.prompt_number})")
        title_label.setStyleSheet("font-size: 18px; font-weight: bold; color: #333; margin-bottom: 10px;")
        layout.addWidget(title_label)
        
        # 提示信息
        hint_label = QLabel("💡 在下方文本框中编辑您的提示词，支持多行文本和换行。")
        hint_label.setStyleSheet("color: #666; font-size: 12px; margin-bottom: 10px;")
        layout.addWidget(hint_label)
        
        # 文本编辑区域
        self.text_edit = QPlainTextEdit()
        self.text_edit.setPlainText(self.prompt_text)
        self.text_edit.setPlaceholderText("请输入您的提示词内容...")
        
        # 设置字体
        font = QFont()
        font.setFamily("Microsoft YaHei")
        font.setPointSize(11)
        self.text_edit.setFont(font)
        
        layout.addWidget(self.text_edit)
        
        # 字符计数标签
        self.char_count_label = QLabel()
        self.char_count_label.setStyleSheet("color: #666; font-size: 12px;")
        self.update_char_count()
        layout.addWidget(self.char_count_label)
        
        # 连接文本变化事件
        self.text_edit.textChanged.connect(self.update_char_count)
        
        # 按钮区域
        button_layout = QHBoxLayout()
        button_layout.addStretch()
        
        # 取消按钮
        cancel_button = QPushButton("[ERROR] 取消")
        cancel_button.setObjectName("cancel")
        cancel_button.clicked.connect(self.reject)
        button_layout.addWidget(cancel_button)
        
        # 确认按钮
        confirm_button = QPushButton("[OK] 确认保存")
        confirm_button.setObjectName("confirm")
        confirm_button.clicked.connect(self.accept)
        confirm_button.setDefault(True)  # 设置为默认按钮
        button_layout.addWidget(confirm_button)
        
        layout.addLayout(button_layout)
        
        # 设置焦点到文本编辑框
        self.text_edit.setFocus()
        
        # 选中所有文本，方便编辑
        self.text_edit.selectAll()
        
        # 添加快捷键支持
        from PyQt6.QtGui import QShortcut, QKeySequence
        
        # Ctrl+S 保存
        save_shortcut = QShortcut(QKeySequence("Ctrl+S"), self)
        save_shortcut.activated.connect(self.accept)
        
        # Esc 取消
        cancel_shortcut = QShortcut(QKeySequence("Esc"), self)
        cancel_shortcut.activated.connect(self.reject)
    
    def update_char_count(self):
        """更新字符计数"""
        text = self.text_edit.toPlainText()
        char_count = len(text)
        line_count = len(text.split('\n'))
        self.char_count_label.setText(f"📊 字符数: {char_count} | 行数: {line_count}")
    
    def get_text(self):
        """获取编辑后的文本"""
        return self.text_edit.toPlainText().strip()

class ImageViewDialog(QDialog):
    """图片查看对话框"""
    
    def __init__(self, image_number, prompt_text, save_path, parent=None, actual_filename=None):
        super().__init__(parent)
        self.image_number = image_number
        self.prompt_text = prompt_text
        self.save_path = save_path
        self.actual_filename = actual_filename
        self.setWindowTitle(f"图片预览 - {prompt_text[:30]}...")
        self.setModal(True)
        self.resize(800, 600)
        
        layout = QVBoxLayout(self)
        
        # 图片显示区域
        self.image_label = QLabel()
        self.image_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.image_label.setStyleSheet("border: 1px solid #ddd; background-color: #f9f9f9;")
        self.image_label.setText("正在加载图片...")
        
        layout.addWidget(self.image_label)
        
        # 底部信息和按钮
        info_layout = QHBoxLayout()
        
        info_label = QLabel(f"提示词: {prompt_text}")
        info_label.setWordWrap(True)
        info_label.setStyleSheet("color: #666; font-size: 12px;")
        info_layout.addWidget(info_label)
        
        info_layout.addStretch()
        
        close_button = QPushButton("关闭")
        close_button.clicked.connect(self.close)
        info_layout.addWidget(close_button)
        
        layout.addLayout(info_layout)
        
        # 加载图片
        self.load_image()
    
    def load_image(self):
        """从本地文件加载并显示图片"""
        try:
            # 检查保存路径
            if not self.save_path:
                self.image_label.setText("保存路径未设置")
                return
            
            # 直接使用基础文件名
            filename = f"{self.image_number}.png"
            file_path = os.path.join(self.save_path, filename)
            
            # 检查文件是否存在
            if not os.path.exists(file_path):
                self.image_label.setText(f"本地图片文件不存在:\n{filename}")
                return
            
            # 从本地文件加载图片
            pixmap = QPixmap(file_path)
            
            if not pixmap.isNull():
                # 缩放图片以适应窗口，保持比例
                scaled_pixmap = pixmap.scaled(
                    self.image_label.size() - QSize(20, 20),
                    Qt.AspectRatioMode.KeepAspectRatio,
                    Qt.TransformationMode.SmoothTransformation
                )
                self.image_label.setPixmap(scaled_pixmap)
            else:
                self.image_label.setText("图片文件格式错误")
                
        except Exception as e:
            self.image_label.setText(f"本地图片加载失败:\n{str(e)}")
    
    def find_actual_image_file(self, image_number, save_path):
        """查找实际的图片文件名"""
        import os
        
        # 只查找基础文件名
        base_filename = f"{image_number}.png"
        base_file_path = os.path.join(save_path, base_filename)
        
        # 检查基础文件名是否存在
        if os.path.exists(base_file_path):
            return base_filename
        
        return None

class PromptTableDelegate(QStyledItemDelegate):
    """自定义表格委托，处理编辑和显示"""
    
    def __init__(self, parent=None):
        super().__init__(parent)
    
    def createEditor(self, parent, option, index):
        """创建编辑器 - 修复为支持多行文本编辑"""
        # 允许编辑的列：选择(0)、分镜号(1)、首帧提示词(2)、尾帧提示词(3)
        if index.column() in [0, 1, 2, 3]:
            if index.column() == 0:  # 选择列 - 单行
                editor = QLineEdit(parent)
                editor.setStyleSheet("""
                    QLineEdit {
                        border: 2px solid #1976d2;
                        border-radius: 4px;
                        padding: 4px;
                        background-color: white;
                        selection-background-color: #1976d2;
                        selection-color: white;
                    }
                    QLineEdit:focus {
                        border-color: #0d47a1;
                    }
                """)
            else:  # 分镜号(1)、首帧提示词(2)、尾帧提示词(3) - 多行
                editor = QTextEdit(parent)
                editor.setStyleSheet("""
                    QTextEdit {
                        border: 2px solid #1976d2;
                        border-radius: 4px;
                        padding: 4px;
                        background-color: white;
                        selection-background-color: #1976d2;
                        selection-color: white;
                        font-family: Microsoft YaHei, SimSun, serif;
                        font-size: 11pt;
                        line-height: 1.4;
                    }
                    QTextEdit:focus {
                        border-color: #0d47a1;
                    }
                """)
                # 启用自动换行
                editor.setWordWrapMode(QTextOption.WrapMode.WordWrap)
                # 设置最小尺寸
                editor.setMinimumSize(200, 80)
                # 设置垂直滚动条策略
                editor.setVerticalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
                editor.setHorizontalScrollBarPolicy(Qt.ScrollBarPolicy.ScrollBarAsNeeded)
            return editor
        # 其他列不允许编辑
        return None
    
    def setEditorData(self, editor, index):
        """设置编辑器数据 - 支持多行文本"""
        value = index.model().data(index, Qt.ItemDataRole.EditRole)
        if isinstance(editor, QLineEdit):
            editor.setText(str(value))
            editor.selectAll()
        elif isinstance(editor, QTextEdit):
            # 设置多行文本，保留换行符
            editor.setPlainText(str(value) if value else "")
            # 移动光标到文档开头（可选操作）
            cursor = editor.textCursor()
            cursor.movePosition(cursor.MoveOperation.Start)
            editor.setTextCursor(cursor)
        else:
            super().setEditorData(editor, index)
    
    def setModelData(self, editor, model, index):
        """将编辑器数据设置回模型 - 支持多行文本"""
        if isinstance(editor, QLineEdit):
            # 移除首尾空白字符
            text = editor.text().strip()
            model.setData(index, text, Qt.ItemDataRole.EditRole)
        elif isinstance(editor, QTextEdit):
            # 获取多行文本，保留换行符
            text = editor.toPlainText()
            # 移除首尾空白字符，但保留内部换行
            text = text.strip()
            model.setData(index, text, Qt.ItemDataRole.EditRole)
        else:
            super().setModelData(editor, model, index)
    
    def paint(self, painter, option, index):
        """自定义绘制，支持换行显示 - 修复为多列提示词"""
        if index.column() in [2, 3]:  # 首帧提示词列(2)和尾帧提示词列(3)
            text = index.data(Qt.ItemDataRole.DisplayRole)
            if text:
                # 设置绘制区域
                rect = option.rect
                rect.adjust(8, 5, -8, -5)  # 添加一些边距

                # 设置字体和颜色
                painter.setFont(option.font)
                painter.setPen(option.palette.color(QPalette.ColorRole.Text))

                # 如果选中，设置选中样式
                if option.state & QStyle.StateFlag.State_Selected:
                    painter.fillRect(option.rect, option.palette.color(QPalette.ColorRole.Highlight))
                    painter.setPen(option.palette.color(QPalette.ColorRole.HighlightedText))

                # 绘制文本，支持换行和换行符
                painter.drawText(rect, Qt.TextFlag.TextWordWrap | Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft, text)
                return

        # 其他列使用默认绘制
        super().paint(painter, option, index)
    
    def sizeHint(self, option, index):
        """计算单元格大小提示 - 修复为多列提示词"""
        if index.column() in [2, 3]:  # 首帧提示词列(2)和尾帧提示词列(3)
            text = index.data(Qt.ItemDataRole.DisplayRole)
            if text:
                # 计算文本需要的高度
                font_metrics = option.fontMetrics
                # 获取列宽 - 使用实际的表格列宽
                column_width = 350  # 默认提示词列宽
                if hasattr(option, 'rect'):
                    column_width = option.rect.width() - 16  # 减去边距(8px * 2)

                # 计算换行后的高度
                text_rect = font_metrics.boundingRect(0, 0, column_width, 0, Qt.TextFlag.TextWordWrap, text)
                height = max(200, text_rect.height() + 20)  # 最小200像素，与图片行高保持一致
                return QSize(column_width, height)

        return super().sizeHint(option, index)

class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()

        # 安装全局异常捕获钩子 - 排查期专用
        import sys, traceback, logging, os, hashlib, datetime
        def _log_excepthook(exctype, value, tb):
            logging.error("[UNCAUGHT] %s", "".join(traceback.format_exception(exctype, value, tb)))
        sys.excepthook = _log_excepthook
        logging.info("[BOOT] 全局异常捕获钩子已安装")

        # [BOOT-BANNER] UI通路审计启动横幅
        print(f"\n{'='*60}")
        print(f"[BOOT-BANNER] === UI通路审计启动 ===")
        print(f"[BOOT-BANNER] 时间: {datetime.datetime.now()}")
        print(f"[BOOT-BANNER] 文件: {__file__}")
        print(f"[BOOT-BANNER] 修改时间: {datetime.datetime.fromtimestamp(os.path.getmtime(__file__))}")
        print(f"[BOOT-BANNER] 文件大小: {os.path.getsize(__file__)} 字节")
        try:
            with open(__file__, 'rb') as f:
                file_hash = hashlib.md5(f.read()).hexdigest()
                print(f"[BOOT-BANNER] 文件哈希: {file_hash[:16]}...")
        except:
            print(f"[BOOT-BANNER] 文件哈希: 计算失败")
        print(f"[BOOT-BANNER] Python版本: {sys.version}")
        print(f"[BOOT-BANNER] 工作目录: {os.getcwd()}")
        print(f"{'='*60}\n")

        self._init_done = False
        self.setWindowTitle("Sora API 批量生图工具 V3.4")
        self.resize(1200, 800)
        self.setMinimumSize(1000, 600)
        
        # 配置变量
        self.api_key = ""
        self.api_platform = "云雾"
        self.thread_count = 5
        self.retry_count = 3
        self.save_path = ""
        self.image_ratio = "3:2"
        self.style_library = {}
        self.category_links = {}
        self.current_style = ""
        self.custom_style_content = ""
        self.current_model = "sora_image"  # 新增：当前选择的模型
        
        # 密钥库相关变量
        self.key_library = {}  # 存储所有密钥 {name: {name, api_key, platform, created_time, last_used}}
        self.current_key_name = ""  # 当前选中的密钥名称
        
        # 添加计数器变量
        self.total_images = 0
        self.completed_images = 0
        
        # 提示词数据存储 - 改造为两行一组结构
        self.scene_data_list = []  # F2改造：SceneData对象列表，每个对象代表一组镜头（首帧+尾帧）
        self.prompt_table_data = []  # 兼容旧代码，将逐步替换为scene_data_list
        self.selected_rows = set()  # 记录选中的行索引

        # P3阶段：替换操作撤销栈
        self.replace_undo_stack = []  # 存储替换操作历史，用于撤销
        
        # 设置现代化样式
        self.setup_modern_style()
        
        # 创建主窗口
        self.setup_ui()
        
        # 初始化异步任务管理
        self.async_tasks = set()  # 存储当前运行的异步任务
        self.max_concurrent_tasks = self.thread_count  # 最大并发任务数
        self.semaphore = None  # 并发控制信号量，将在需要时创建

        # [DOWNLOAD-FIX] 创建后台事件循环管理（解决"no running event loop"问题）
        self.bg_loop = None  # 后台事件循环
        self.bg_thread = None  # 后台事件循环线程
        self._init_background_event_loop()
        logging.info("[DOWNLOAD-FIX] 后台事件循环管理已初始化")

        # [DOWNLOAD-FIX] 线程安全锁，保护job_context_map
        self._job_context_lock = threading.Lock()
        logging.info("[DOWNLOAD-FIX] job_context_map线程安全锁已初始化")

        # 初始化UI调用桥接器
        self.ui_invoker = UiInvoker(self)
        # 验证UiInvoker线程位置 - 排查期专用
        from PyQt6.QtWidgets import QApplication
        logging.info("[UIINVOKER] created thread_is_main=%s",
            QApplication.instance().thread() == self.ui_invoker.thread())

        # === BatchLifecycleController 批量生命周期控制器 ===
        self.batch_controller = BatchLifecycleController(self)
        logging.info("[BATCH-CONTROLLER] 批量生命周期控制器已初始化")

        # === 阶段完成守卫相关变量 ===
        self._done_emitted_cache = set()  # 已触发的完成事件缓存 {(batch_id, phase)}
        self._current_batch_id = "default"  # 当前批次ID
        self._completion_counters = {}  # 完成计数器 {phase: {"success": 0, "failed": 0, "processed": 0}}
        self._open_jobs_count = 0  # 开放任务计数
        self._batch_start_time = {}  # 批次开始时间 {batch_id: timestamp}
        
        # 存储提示词和编号的对应关系
        self.prompt_numbers = {}
        
        # 检查并自动生成默认配置文件
        self.check_default_config()
        
        # 加载配置
        self.load_config()
        
        # 确保图片目录存在
        ensure_images_directory()
        
        # 为现有分类创建目录（兼容旧版本）
        for category_name in self.category_links.keys():
            create_category_directory(category_name)
        
        # 存储生成的图片信息
        self.generated_images = {}

        # [MINI-FIX] 最小改动方案：直接QObject槽连接开关
        self.USE_DIRECT_QOBJECT_SLOT = True  # 特性开关，便于回滚
        logging.info(f"[MINI-FIX] 直接QObject槽连接开关: {self.USE_DIRECT_QOBJECT_SLOT}")

        # [MINI-FIX] jobId -> 上下文映射，用于槽函数查表补齐参数
        self.job_context_map = {}  # {jobId: (rowIndex, phase, scene, original_prompt)}
        logging.info(f"[MINI-FIX] jobId上下文映射已初始化")

        self._init_done = True
        
        # 确保主界面风格选择器显示正确的当前风格
        if hasattr(self, 'main_style_combo'):
            self.refresh_main_style_combo()
        
        # 创建状态更新定时器，每秒更新一次线程池状态
        self.status_timer = QTimer()
        self.status_timer.timeout.connect(self.update_thread_status)
        self.status_timer.start(1000)  # 每1000毫秒(1秒)更新一次

        # 禁止主窗口自动退出 - 排查期专用
        from PyQt6.QtWidgets import QApplication
        QApplication.instance().setQuitOnLastWindowClosed(False)
        logging.info("[BOOT] setQuitOnLastWindowClosed(False)")
        
    def setup_modern_style(self):
        """设置现代化样式"""
        self.setStyleSheet("""
            QMainWindow {
                background-color: #f5f5f5;
            }
            
            QGroupBox {
                font-weight: bold;
                border: 2px solid #ddd;
                border-radius: 8px;
                margin-top: 1ex;
                padding-top: 10px;
                background-color: white;
            }
            
            QGroupBox::title {
                subcontrol-origin: margin;
                left: 10px;
                padding: 0 5px 0 5px;
                color: #333;
            }
            
            QPushButton {
                background-color: #1976d2;
                color: white;
                border: none;
                padding: 8px 16px;
                border-radius: 6px;
                font-weight: 500;
            }
            
            QPushButton:hover {
                background-color: #1565c0;
            }
            
            QPushButton:pressed {
                background-color: #0d47a1;
            }
            
            QPushButton:disabled {
                background-color: #ccc;
            }
            
            QLineEdit, QComboBox, QSpinBox {
                padding: 8px;
                border: 1px solid #ddd;
                border-radius: 4px;
                background-color: white;
            }
            
            QLineEdit:focus, QComboBox:focus {
                border-color: #1976d2;
            }
            
            QListWidget {
                border: 1px solid #ddd;
                border-radius: 4px;
                background-color: white;
            }
            
            QListWidget::item {
                padding: 8px;
                border-bottom: 1px solid #eee;
            }
            
            QListWidget::item:selected {
                background-color: #e3f2fd;
                color: #1976d2;
            }
            
            QTableWidget {
                border: 1px solid #ddd;
                border-radius: 4px;
                background-color: white;
                gridline-color: #eee;
                selection-background-color: #e9ecef;
                selection-color: black;
            }
            
            QTableWidget::item {
                padding: 8px;
                border: none;
            }
            
            QTableWidget::item:selected {
                background-color: #e9ecef;
                color: black;
                border: none;
            }
            
            QTableWidget::item:focus {
                background-color: #e9ecef;
                border: none;
                outline: none;
            }
            
            QTextEdit, QPlainTextEdit {
                border: 1px solid #ddd;
                border-radius: 4px;
                background-color: white;
                padding: 8px;
            }
        """)
    
    def setup_ui(self):
        """设置优化后的UI布局"""
        main_widget = QWidget()
        self.setCentralWidget(main_widget)
        
        main_layout = QVBoxLayout(main_widget)
        main_layout.setSpacing(16)
        main_layout.setContentsMargins(16, 16, 16, 16)
        
        # 顶部工具栏
        self.create_toolbar(main_layout)
        
        # 主要内容区域
        self.create_main_content(main_layout)
        
        # 生成控制区域
        self.create_generation_card(main_layout)
    
    def create_toolbar(self, parent_layout):
        """创建顶部工具栏"""
        toolbar_layout = QHBoxLayout()
        
        # 左侧标题
        title_label = QLabel("🚀 Sora 批量生图工具")
        title_label.setStyleSheet("font-size: 18px; font-weight: bold; color: #333; padding: 8px;")
        toolbar_layout.addWidget(title_label)
        
        toolbar_layout.addStretch()
        
        # 右侧工具按钮
        self.settings_button = QPushButton("⚙️ 设置中心")
        self.settings_button.setStyleSheet("""
            QPushButton {
                background-color: #424242;
                font-size: 14px;
                padding: 10px 20px;
            }
            QPushButton:hover {
                background-color: #616161;
            }
        """)
        self.settings_button.clicked.connect(self.open_settings)
        toolbar_layout.addWidget(self.settings_button)
        
        # 快捷状态显示
        self.quick_status_label = QLabel("API平台: 云雾 | 线程: 5 | 保存路径: 未设置")
        self.quick_status_label.setStyleSheet("color: #666; font-size: 12px; padding: 8px;")
        toolbar_layout.addWidget(self.quick_status_label)
        
        parent_layout.addLayout(toolbar_layout)
    
    def create_main_content(self, parent_layout):
        """创建主要内容区域"""
        main_card = QGroupBox("📝 提示词管理与生成")
        parent_layout.addWidget(main_card)
        
        layout = QVBoxLayout(main_card)
        
        # 顶部操作按钮
        button_layout = QHBoxLayout()

        # F3新增：粘贴导入按钮
        self.paste_import_button = QPushButton("📋 粘贴导入")
        self.paste_import_button.clicked.connect(self.import_from_text)
        button_layout.addWidget(self.paste_import_button)

        self.import_csv_button = QPushButton("📁 导入CSV文件")
        self.import_csv_button.clicked.connect(self.import_csv)
        button_layout.addWidget(self.import_csv_button)
        
        self.add_prompt_button = QPushButton("➕ 添加提示词")
        self.add_prompt_button.clicked.connect(self.add_prompt)
        button_layout.addWidget(self.add_prompt_button)
        
        self.delete_prompt_button = QPushButton("🗑️ 删除选中")
        self.delete_prompt_button.clicked.connect(self.delete_selected_prompts)
        button_layout.addWidget(self.delete_prompt_button)
        
        self.clear_prompts_button = QPushButton("🗑️ 清空全部")
        self.clear_prompts_button.clicked.connect(self.clear_prompts)
        button_layout.addWidget(self.clear_prompts_button)
        
        # 导出提示词按钮
        self.export_prompts_button = QPushButton("📤 导出CSV")
        self.export_prompts_button.clicked.connect(self.export_prompts_to_csv)
        button_layout.addWidget(self.export_prompts_button)
        # P3阶段新增按钮
        self.find_replace_button = QPushButton("🔍 查找替换")
        self.find_replace_button.clicked.connect(self.on_open_find_replace_dialog)
        button_layout.addWidget(self.find_replace_button)

        self.insert_row_below_button = QPushButton("➕ 在下方插入一行")
        self.insert_row_below_button.clicked.connect(self.on_insert_row_below)
        self.insert_row_below_button.setEnabled(False)  # 初始禁用
        button_layout.addWidget(self.insert_row_below_button)

        self.undo_replace_button = QPushButton("↶ 撤销替换")
        self.undo_replace_button.clicked.connect(self.on_undo_last_replace)
        button_layout.addWidget(self.undo_replace_button)

        button_layout.addStretch()
        
        # 风格选择
        style_layout = QHBoxLayout()
        style_label = QLabel("🎨 风格:")
        style_label.setStyleSheet("color: #666; font-weight: bold;")
        style_layout.addWidget(style_label)
        
        self.main_style_combo = QComboBox()
        self.main_style_combo.setMinimumWidth(200)
        self.main_style_combo.setStyleSheet("""
            QComboBox {
                padding: 5px;
                border: 1px solid #ccc;
                border-radius: 4px;
                background-color: white;
            }
            QComboBox:hover {
                border-color: #2196f3;
            }
            QComboBox::drop-down {
                border: none;
                padding-right: 10px;
            }
        """)
        self.main_style_combo.currentTextChanged.connect(self.on_main_style_changed)
        style_layout.addWidget(self.main_style_combo)
        
        # 将风格选择添加到button_layout
        style_widget = QWidget()
        style_widget.setLayout(style_layout)
        button_layout.addWidget(style_widget)
        
        # 使用提示
        usage_hint = QLabel("💡 双击提示词可编辑")
        usage_hint.setStyleSheet("color: #666; font-size: 12px; font-style: italic;")
        button_layout.addWidget(usage_hint)
        
        # 统计信息
        self.prompt_stats_label = QLabel("总计: 0 个提示词")
        self.prompt_stats_label.setStyleSheet("color: #666; font-size: 14px;")
        button_layout.addWidget(self.prompt_stats_label)
        
        layout.addLayout(button_layout)
        
        # 提示词表格
        self.prompt_table = QTableWidget()
        self.prompt_table.setColumnCount(8)  # 改造：一行8列结构
        self.prompt_table.setHorizontalHeaderLabels(["选择", "分镜号", "首帧提示词", "尾帧提示词", "状态", "首帧图片", "尾帧图片", "设置"])  # 改造：新表头
        
        # 设置表格属性
        self.prompt_table.setAlternatingRowColors(False)  # 禁用斑马纹，全部白色背景
        self.prompt_table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
        # 允许直接点击、双击和F2键编辑 - 修复为支持直接编辑
        self.prompt_table.setEditTriggers(QAbstractItemView.EditTrigger.AllEditTriggers)

        # 修复点击与滚动冲突：禁用自动滚动，确保点击立即选中
        self.prompt_table.setAutoScroll(False)
        # 设置自动滚动边距为0，避免滚动触发
        self.prompt_table.setAutoScrollMargin(0)
        
        # 设置表格图标尺寸（重要：这决定了缩略图在表格中的显示大小）
        self.prompt_table.setIconSize(QSize(180, 180))
        
        # 设置列宽 - 使用动态分配策略
        # 立即尝试设置，如果不成功则延迟重试
        self._setup_dynamic_column_widths()

        # 延迟重试，确保表格已完全初始化并显示
        QTimer.singleShot(200, self._setup_dynamic_column_widths)
        QTimer.singleShot(500, self._setup_dynamic_column_widths)  # 再试一次
        
        # 设置行高自适应内容
        self.prompt_table.verticalHeader().setSectionResizeMode(QHeaderView.ResizeMode.ResizeToContents)
        self.prompt_table.verticalHeader().setMinimumSectionSize(200)  # 设置足够的行高以完整显示180px缩略图
        
        # 隐藏行号，避免与编号列混淆
        self.prompt_table.verticalHeader().setVisible(False)
        
        # 设置文本换行
        self.prompt_table.setWordWrap(True)
        
        # 设置自定义委托
        self.table_delegate = PromptTableDelegate()
        self.prompt_table.setItemDelegate(self.table_delegate)
        
        # 连接信号
        self.prompt_table.cellChanged.connect(self.on_table_cell_changed)
        self.prompt_table.cellDoubleClicked.connect(self.on_table_cell_double_clicked)
        self.prompt_table.cellClicked.connect(self.on_image_cell_clicked)  # P3阶段：图片预览

        # 连接表格选择变化信号，用于更新插入行按钮状态
        self.prompt_table.itemSelectionChanged.connect(self.on_table_selection_changed)

        # 修复点击与滚动冲突：增强点击事件处理
        self.prompt_table.cellPressed.connect(self.on_cell_pressed_immediate)
        # 也处理鼠标按下事件作为备选方案
        self.prompt_table.mousePressEvent = self.enhanced_mouse_press_event
        
        layout.addWidget(self.prompt_table)
    
    def create_generation_card(self, parent_layout):
        """创建生成控制卡片 - P4阶段：仅保留4个新按钮"""
        generation_card = QGroupBox("🚀 生成控制")
        parent_layout.addWidget(generation_card)

        layout = QVBoxLayout(generation_card)

        # 仅保留P4阶段新增的首帧/尾帧生成按钮
        button_layout = QHBoxLayout()

        # 生成全部首帧按钮
        self.generate_all_head_button = QPushButton("🎯 生成全部首帧")
        self.generate_all_head_button.setMinimumHeight(45)
        self.generate_all_head_button.setStyleSheet("""
            QPushButton {
                background-color: #4caf50;
                font-size: 14px;
                font-weight: bold;
            }
            QPushButton:hover {
                background-color: #45a049;
            }
        """)
        self.generate_all_head_button.clicked.connect(self.start_generate_all_head)
        button_layout.addWidget(self.generate_all_head_button)

        # 生成选中首帧按钮
        self.generate_selected_head_button = QPushButton("🎯 生成选中首帧")
        self.generate_selected_head_button.setMinimumHeight(45)
        self.generate_selected_head_button.setStyleSheet("""
            QPushButton {
                background-color: #2196f3;
                font-size: 14px;
                font-weight: bold;
            }
            QPushButton:hover {
                background-color: #1976d2;
            }
        """)
        self.generate_selected_head_button.clicked.connect(self.start_generate_selected_head)
        button_layout.addWidget(self.generate_selected_head_button)

        # 生成全部尾帧按钮
        self.generate_all_tail_button = QPushButton("🎬 生成全部尾帧")
        self.generate_all_tail_button.setMinimumHeight(45)
        self.generate_all_tail_button.setStyleSheet("""
            QPushButton {
                background-color: #ff9800;
                font-size: 14px;
                font-weight: bold;
            }
            QPushButton:hover {
                background-color: #f57c00;
            }
        """)
        self.generate_all_tail_button.clicked.connect(self.start_generate_all_tail)
        button_layout.addWidget(self.generate_all_tail_button)

        # 生成选中尾帧按钮
        self.generate_selected_tail_button = QPushButton("🎬 生成选中尾帧")
        self.generate_selected_tail_button.setMinimumHeight(45)
        self.generate_selected_tail_button.setStyleSheet("""
            QPushButton {
                background-color: #9c27b0;
                font-size: 14px;
                font-weight: bold;
                color: white;
            }
            QPushButton:hover {
                background-color: #7b1fa2;
            }
        """)
        self.generate_selected_tail_button.clicked.connect(self.start_generate_selected_tail)
        button_layout.addWidget(self.generate_selected_tail_button)

        layout.addLayout(button_layout)

        # 进度信息（保留到新布局中）
        progress_layout = QVBoxLayout()

        self.overall_progress_label = QLabel("等待开始...")
        self.overall_progress_label.setStyleSheet("font-size: 14px; font-weight: bold; color: #333;")
        progress_layout.addWidget(self.overall_progress_label)

        self.overall_progress_bar = QProgressBar()
        self.overall_progress_bar.setVisible(False)
        progress_layout.addWidget(self.overall_progress_bar)

        layout.addLayout(progress_layout)
    
    def open_settings(self):
        """打开设置中心"""
        dialog = SettingsDialog(self)
        dialog.exec()
    
    def refresh_ui_after_settings(self):
        """设置应用后刷新界面"""
        # 更新快捷状态显示
        save_status = "已设置" if self.save_path else "未设置"
        active_tasks = len(self.async_tasks) if hasattr(self, 'async_tasks') else 0
        max_tasks = self.max_concurrent_tasks if hasattr(self, 'max_concurrent_tasks') else self.thread_count
        self.quick_status_label.setText(f"API平台: {self.api_platform} | 并发任务: {active_tasks}/{max_tasks} | 保存路径: {save_status}")
        
        # 更新异步任务的最大并发数
        if hasattr(self, 'max_concurrent_tasks'):
            self.max_concurrent_tasks = self.thread_count
        
        # 刷新主界面的风格选择下拉框
        if hasattr(self, 'main_style_combo'):
            self.refresh_main_style_combo()
            
        # 如果当前密钥存在，自动应用密钥
        if self.current_key_name and self.current_key_name in self.key_library:
            key_data = self.key_library[self.current_key_name]
            self.api_key = key_data['api_key']
            self.api_platform = key_data['platform']
            # 更新最后使用时间
            key_data['last_used'] = time.strftime('%Y-%m-%d %H:%M:%S')
    
    def update_thread_status(self):
        """更新异步任务状态显示"""
        if hasattr(self, 'async_tasks') and hasattr(self, 'quick_status_label'):
            save_status = "已设置" if self.save_path else "未设置"
            active_tasks = len(self.async_tasks)
            max_tasks = self.max_concurrent_tasks
            self.quick_status_label.setText(f"API平台: {self.api_platform} | 并发任务: {active_tasks}/{max_tasks} | 保存路径: {save_status}")
    
    def run_async_worker(self, prompt, image_data_list, number, idx, original_prompt, model=None):
        """运行异步Worker"""
        try:
            # 在事件循环中运行异步任务
            future = asyncio.run_coroutine_threadsafe(
                self._execute_async_worker(prompt, image_data_list, number, idx, original_prompt, model or self.current_model),
                self.get_or_create_event_loop()
            )
            logging.info(f"创建异步任务: {prompt[:50]}...")
        except Exception as e:
            logging.error(f"创建异步任务失败: {e}")
            # 回退到错误处理
            self.handle_error(prompt, f"任务创建失败: {str(e)}", idx, original_prompt)
    
    def get_or_create_event_loop(self):
        """获取或创建事件循环"""
        if not hasattr(self, '_event_loop') or self._event_loop.is_closed():
            self._event_loop = asyncio.new_event_loop()
            # 在新线程中运行事件循环
            import threading
            def run_loop():
                asyncio.set_event_loop(self._event_loop)
                self._event_loop.run_forever()
            self._loop_thread = threading.Thread(target=run_loop, daemon=True)
            self._loop_thread.start()
        return self._event_loop
    
    async def _execute_async_worker(self, prompt, image_data_list, number, idx, original_prompt, model=None):
        """执行异步Worker"""
        logging.info(f"[SIGNAL-CONNECT] 准备创建信号对象和Worker - idx={idx}, original_prompt={original_prompt[:50]}...")

        # 为每个信号创建独立的调试包装器
        def debug_handle_success(p, url, num):
            logging.info(f"[SIGNAL-CALL] 🎯 handle_success 被调用 - prompt={p[:50]}..., url={url[:50]}..., num={num}")
            return self.handle_success(p, url, num, idx, original_prompt)

        def debug_handle_error(p, err):
            logging.info(f"[SIGNAL-CALL] [ERROR] handle_error 被调用 - prompt={p[:50]}..., err={err[:50]}...")
            return self.handle_error(p, err, idx, original_prompt)

        def debug_handle_progress(p, status):
            logging.info(f"[SIGNAL-CALL] ⏳ handle_progress 被调用 - prompt={p[:50]}..., status={status}")
            return self.handle_progress(p, status, original_prompt)

        # 创建异步Worker - 信号对象将在worker线程中创建
        worker = AsyncWorker(prompt, self.api_key, image_data_list, self.api_platform, self.retry_count, number, None, model or self.current_model, debug_handle_success, debug_handle_error, debug_handle_progress)
        
        # 控制并发数量
        if not self.semaphore:
            self.semaphore = asyncio.Semaphore(self.max_concurrent_tasks)
        
        # 获取事件循环并在正确的线程中创建任务
        event_loop = self.get_or_create_event_loop()

        # 确保在事件循环线程中创建任务，而不是主线程
        if threading.current_thread() == threading.main_thread():
            logging.info(f"[THREAD-FIX] 从主线程创建任务，使用事件循环线程: {event_loop}")
            # 使用 call_soon_threadsafe 将任务创建提交到事件循环线程
            future = asyncio.run_coroutine_threadsafe(self._run_with_semaphore(worker), event_loop)
            # 等待结果
            try:
                result = await asyncio.wrap_future(future)
                return result
            except Exception as e:
                logging.error(f"[THREAD-FIX] 异步任务执行失败: {e}")
                raise
        else:
            # 如果已经在事件循环线程中，直接创建任务
            logging.info(f"[THREAD-FIX] 已在事件循环线程中创建任务: {threading.current_thread().name}")
            task = asyncio.create_task(self._run_with_semaphore(worker))
            self.async_tasks.add(task)

            # 任务完成后清理
            task.add_done_callback(self.async_tasks.discard)

            return await task
    
    async def _run_with_semaphore(self, worker):
        """在信号量控制下运行Worker"""
        logging.info(f"[GEN] 进入_run_with_semaphore - 线程: {threading.current_thread().name}")
        logging.info(f"[GEN] 信号量状态 - 当前许可: {self.semaphore._value if self.semaphore else 'None'}")

        async with self.semaphore:
            logging.info(f"[GEN] 信号量获取成功，开始执行worker.run()")
            result = await worker.run()
            logging.info(f"[GEN] worker.run()执行完成 - 结果: {result}")
            return result
    
    def import_csv(self):
        """F2/F3兼容：导入CSV文件，支持新旧格式"""
        file_path, _ = QFileDialog.getOpenFileName(
            self,
            "选择CSV文件",
            "",
            "CSV Files (*.csv)"
        )

        if file_path:
            try:
                # 尝试不同的编码方式读取CSV文件
                encodings = ['utf-8', 'gbk', 'gb2312', 'gb18030']
                df = None

                for encoding in encodings:
                    try:
                        df = pd.read_csv(file_path, encoding=encoding)
                        break
                    except UnicodeDecodeError:
                        continue

                if df is None:
                    QMessageBox.critical(self, "错误", "无法读取CSV文件，请确保文件编码为UTF-8、GBK、GB2312或GB18030")
                    return

                # 清空现有数据
                self.scene_data_list.clear()  # F2改造：使用新的数据结构
                self.prompt_numbers.clear()

                # 检测CSV格式并导入
                self._import_csv_with_format_detection(df)

            except Exception as e:
                QMessageBox.critical(self, "错误", f"导入CSV文件失败: {str(e)}")

    def _import_csv_with_format_detection(self, df):
        """F2/F3兼容：根据CSV格式自动选择导入方式"""
        # 获取列名
        columns = df.columns.tolist()
        column_names_lower = [col.lower() for col in columns]

        # 检测新格式（支持首帧/尾帧分列）
        has_head_prompt = any('首帧' in col or 'head' in col.lower() for col in column_names_lower)
        has_tail_prompt = any('尾帧' in col or 'tail' in col.lower() for col in column_names_lower)
        has_number = any('编号' in col or 'number' in col.lower() or '分镜编号' in col for col in columns)
        has_settings = any('设置' in col or 'settings' in col.lower() for col in column_names_lower)

        # 新格式检测
        if has_head_prompt and has_tail_prompt:
            self._import_new_format_csv(df, has_number, has_settings)
        # 旧格式检测
        elif "分镜提示词" in columns:
            self._import_old_format_csv(df)
        # 通用格式（尝试自动识别）
        else:
            self._import_generic_format_csv(df)

    def _import_new_format_csv(self, df, has_number, has_settings):
        """F2改造：导入新格式CSV（首帧/尾帧分列）"""
        imported_count = 0

        for index, row in df.iterrows():
            # 提取数据
            if has_number:
                # 查找编号列
                number_col = None
                for col in df.columns:
                    if '编号' in col or 'number' in col.lower() or '分镜编号' in col:
                        number_col = col
                        break
                number = str(row[number_col]) if number_col and pd.notna(row[number_col]) else str(index + 1)
            else:
                number = str(index + 1)

            # 查找首帧提示词列
            head_prompt_col = None
            for col in df.columns:
                col_lower = col.lower()
                if '首帧' in col or 'head' in col_lower:
                    head_prompt_col = col
                    break
            head_prompt = str(row[head_prompt_col]) if head_prompt_col and pd.notna(row[head_prompt_col]) else ""

            # 查找尾帧提示词列
            tail_prompt_col = None
            for col in df.columns:
                col_lower = col.lower()
                if '尾帧' in col or 'tail' in col_lower:
                    tail_prompt_col = col
                    break
            tail_prompt = str(row[tail_prompt_col]) if tail_prompt_col and pd.notna(row[tail_prompt_col]) else head_prompt  # 默认使用首帧

            # 查找设置列
            settings = "使用首帧"  # 默认值
            if has_settings:
                for col in df.columns:
                    col_lower = col.lower()
                    if '设置' in col or 'settings' in col_lower:
                        settings_value = str(row[col]) if pd.notna(row[col]) else ""
                        if settings_value in ["使用首帧", "不使用首帧"]:
                            settings = settings_value
                        break

            if head_prompt:  # 必须有首帧提示词
                scene = SceneData(number, head_prompt, tail_prompt, settings)
                self.scene_data_list.append(scene)
                imported_count += 1

        self.refresh_prompt_table()
        QMessageBox.information(self, "成功", f"成功导入 {imported_count} 个分镜")

    def _import_old_format_csv(self, df):
        """F2/F3兼容：导入旧格式CSV（单列提示词）"""
        imported_count = 0
        has_number_column = "分镜编号" in df.columns

        for index, row in df.iterrows():
            prompt = row["分镜提示词"]
            if pd.notna(prompt):
                prompt_str = str(prompt)

                # 确定编号
                if has_number_column:
                    number = row["分镜编号"]
                    if pd.notna(number):
                        display_number = str(number)
                    else:
                        display_number = str(index + 1)
                else:
                    display_number = str(index + 1)

                # 旧格式转换：一个提示词生成首帧和尾帧两行
                scene = SceneData(display_number, prompt_str, prompt_str, "使用首帧")
                self.scene_data_list.append(scene)
                imported_count += 1

        self.refresh_prompt_table()
        QMessageBox.information(self, "成功", f"成功导入 {imported_count} 个分镜")

    def _import_generic_format_csv(self, df):
        """F3兼容：导入通用格式CSV"""
        # 尝试自动识别列
        prompt_columns = []
        number_column = None

        for col in df.columns:
            col_lower = col.lower()
            if any(keyword in col_lower for keyword in ['prompt', '提示词', '分镜', 'scene']):
                prompt_columns.append(col)
            elif any(keyword in col_lower for keyword in ['number', '编号', '序号']):
                number_column = col

        if not prompt_columns:
            # 如果没有找到提示词列，使用第一列作为提示词
            prompt_columns = [df.columns[0]]

        imported_count = 0

        for index, row in df.iterrows():
            # 获取编号
            if number_column and pd.notna(row[number_column]):
                number = str(row[number_column])
            else:
                number = str(index + 1)

            # 获取提示词（优先使用第一个提示词列）
            prompt = ""
            for col in prompt_columns:
                if pd.notna(row[col]):
                    prompt = str(row[col])
                    break

            if prompt:  # 必须有提示词
                # 通用格式转换：一个提示词生成首帧和尾帧两行
                scene = SceneData(number, prompt, prompt, "使用首帧")
                self.scene_data_list.append(scene)
                imported_count += 1

        self.refresh_prompt_table()
        QMessageBox.information(self, "成功", f"成功导入 {imported_count} 个分镜")
    
    def clear_prompts(self):
        """清空导入的提示词列表"""
        if not self.scene_data_list:
            QMessageBox.warning(self, "提示", "当前没有提示词可以清空")
            return

        reply = QMessageBox.question(
            self,
            "确认清空",
            f"确定要清空所有 {len(self.scene_data_list)} 个分镜吗？\n此操作不可撤销。",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )

        if reply == QMessageBox.StandardButton.Yes:
            logging.info("[CLEAR] before rows=%d", self.prompt_table.rowCount())
            logging.info("[CLEAR] clearing all data structures")

            self.scene_data_list.clear()
            self.prompt_table_data.clear()  # 同时清空旧数据结构
            self.prompt_numbers.clear()
            self.selected_rows.clear()  # 清空选择

            logging.info("[UI] setRowCount(0) or _full_refresh_table() called")
            self.refresh_prompt_table()
            self.update_prompt_stats()

            logging.info("[CLEAR] completed - after rows=%d", self.prompt_table.rowCount())
            QMessageBox.information(self, "完成", "已清空所有分镜")
    
    def export_prompts_to_csv(self):
        """导出提示词到CSV文件"""
        if not self.prompt_table_data:
            QMessageBox.warning(self, "提示", "没有可导出的提示词数据")
            return
        
        # 选择保存路径
        file_path, _ = QFileDialog.getSaveFileName(
            self,
            "导出提示词",
            f"sora_prompts_{time.strftime('%Y%m%d_%H%M%S')}.csv",
            "CSV Files (*.csv);;All Files (*)"
        )
        
        if file_path:
            try:
                import pandas as pd
                
                # 准备导出数据
                export_data = []
                for data in self.prompt_table_data:
                    export_data.append({
                        '编号': data['number'],
                        '提示词': data['prompt'],
                        '状态': data['status'],
                        '错误信息': data.get('error_msg', ''),
                        '图片URL': data.get('image_url', '')
                    })
                
                # 创建DataFrame并导出
                df = pd.DataFrame(export_data)
                df.to_csv(file_path, index=False, encoding='utf-8-sig')
                
                QMessageBox.information(self, "导出成功", 
                    f"已成功导出 {len(export_data)} 个提示词到:\n{file_path}")
                
            except ImportError:
                QMessageBox.critical(self, "导出失败", "缺少pandas模块，无法导出CSV文件")
            except Exception as e:
                QMessageBox.critical(self, "导出失败", f"导出过程中出现错误: {str(e)}")
    
    def refresh_main_style_combo(self):
        """刷新主界面的风格选择下拉框"""
        # 阻止信号触发，避免循环调用
        self.main_style_combo.blockSignals(True)
        
        current_text = self.main_style_combo.currentText()
        
        self.main_style_combo.clear()
        self.main_style_combo.addItem("选择风格...")
        
        for style_name in self.style_library.keys():
            self.main_style_combo.addItem(style_name)
        
        # 优先使用当前配置的风格，然后是之前的选择
        target_style = None
        if self.current_style and self.current_style in self.style_library:
            target_style = self.current_style
        elif current_text and current_text != "选择风格..." and current_text in self.style_library:
            target_style = current_text
        
        if target_style:
            self.main_style_combo.setCurrentText(target_style)
        else:
            self.main_style_combo.setCurrentIndex(0)  # 选择"选择风格..."
        
        # 恢复信号
        self.main_style_combo.blockSignals(False)
    
    def on_main_style_changed(self, style_name):
        """主界面风格选择变化处理"""
        if style_name == "选择风格..." or style_name == "":
            self.current_style = ""
            self.custom_style_content = ""
        else:
            if style_name in self.style_library:
                self.current_style = style_name
                self.custom_style_content = self.style_library[style_name]['content']
                
                # 更新使用次数
                self.style_library[style_name]['usage_count'] = self.style_library[style_name].get('usage_count', 0) + 1
        
        # 保存配置
        self.save_config()
    
    def update_prompt_stats(self):
        """更新提示词统计"""
        count = len(self.scene_data_list)
        self.prompt_stats_label.setText(f"总计: {count} 个分镜")

    def sync_scene_data_to_prompt_table(self):
        """同步scene_data_list到prompt_table_data以兼容现有生成逻辑"""
        self.prompt_table_data.clear()
        for scene in self.scene_data_list:
            # 为兼容现有生成逻辑，创建对应的提示词数据
            # 使用首帧提示词作为生成的主要提示词
            prompt_data = {
                'number': scene.number,
                'prompt': scene.head_prompt,  # 使用首帧提示词
                'status': self._get_overall_status(scene),
                'image_url': scene.head_image,
                'error_msg': scene.error_msg,
                'actual_filename': None  # 用于存储实际文件名
            }
            self.prompt_table_data.append(prompt_data)
            # 同时更新编号映射
            self.prompt_numbers[scene.head_prompt] = scene.number
    

    def refresh_prompt_table(self):
        """改造：刷新提示词表格显示，支持一行8列结构 - 现在仅用于初始化/导入"""
        # 线程安全检查 - 确保在主线程执行
        current_thread = threading.current_thread()
        is_main_thread = current_thread == threading.main_thread()

        if not is_main_thread:
            logging.error(f"[UI-THREAD-ERROR] refresh_prompt_table 在 {current_thread.name} 线程执行，可能导致 Qt 跨线程错误")
            # 使用 invoke_on_main_thread 确保在主线程执行，避免递归
            self.invoke_on_main_thread(lambda: self._refresh_prompt_table_impl())
            return

        # 直接执行实现
        self._refresh_prompt_table_impl()

    def _refresh_prompt_table_impl(self):
        """刷新提示词表格的实际实现"""

        # 仅用于初始化场景
        if not hasattr(self, '_table_initialized') or not self._table_initialized:
            self._full_refresh_table()
            self._table_initialized = True
        else:
            # 检查是否需要完整刷新（数据量变化较大时）
            current_rows = self.prompt_table.rowCount()
            new_rows = len(self.scene_data_list)

            if current_rows != new_rows:
                # 行数变化，需要完整刷新
                logging.info(f"[REFRESH] 行数变化: {current_rows} -> {new_rows}，执行完整刷新")
                self._full_refresh_table()
            else:
                # 日常使用单行刷新
                logging.info(f"[REFRESH] 行数未变: {new_rows}，使用单行刷新")
                for row in range(new_rows):
                    self.paint_row(row)

    def _full_refresh_table(self):
        """完整的表格刷新（仅初始化使用）"""
        # 同步数据以兼容现有生成逻辑
        self.sync_scene_data_to_prompt_table()

        # 每行一个分镜，总行数等于场景数
        total_rows = len(self.scene_data_list)
        self.prompt_table.setRowCount(total_rows)

        for row, scene in enumerate(self.scene_data_list):
            self._setup_single_row(row, scene)

    def _setup_single_row(self, row, scene):
        """改造：设置单行8列结构"""
        # 选择列 - 复选框
        checkbox = QCheckBox()
        is_selected = row in self.selected_rows
        checkbox.setChecked(is_selected)  # 保持之前的选择状态
        checkbox.stateChanged.connect(lambda state, r=row: self.on_checkbox_changed(r, state))
        self.prompt_table.setCellWidget(row, 0, checkbox)

        # 分镜号列 - 改为可编辑
        number_item = QTableWidgetItem(scene.number)
        # 保持默认可编辑状态，不移除ItemIsEditable标志
        self.prompt_table.setItem(row, 1, number_item)

        # 首帧提示词列 - 改为直接可编辑
        head_prompt_item = QTableWidgetItem(scene.head_prompt)
        head_prompt_item.setToolTip("直接点击编辑首帧提示词，或按F2键")
        head_prompt_item.setTextAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
        self.prompt_table.setItem(row, 2, head_prompt_item)

        # 尾帧提示词列 - 改为直接可编辑
        tail_prompt_item = QTableWidgetItem(scene.tail_prompt)
        tail_prompt_item.setToolTip("直接点击编辑尾帧提示词，或按F2键")
        tail_prompt_item.setTextAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
        self.prompt_table.setItem(row, 3, tail_prompt_item)

        # 状态列 - 显示整体状态（如果任一帧在生成中则显示生成中，如果都成功则显示成功）
        overall_status = self._get_overall_status(scene)
        status_item = QTableWidgetItem(overall_status)
        status_item.setFlags(status_item.flags() & ~Qt.ItemFlag.ItemIsEditable)
        self.update_status_style(status_item, overall_status)
        self.prompt_table.setItem(row, 4, status_item)

        # 首帧图片列
        head_image_item = QTableWidgetItem()
        head_image_item.setFlags(head_image_item.flags() & ~Qt.ItemFlag.ItemIsEditable)
        head_image_item.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
        self.prompt_table.setItem(row, 5, head_image_item)
        if scene.head_image:
            self.update_image_display(row, {'image_url': scene.head_image, 'number': scene.number}, column=5)

        # 尾帧图片列
        tail_image_item = QTableWidgetItem()
        tail_image_item.setFlags(tail_image_item.flags() & ~Qt.ItemFlag.ItemIsEditable)
        tail_image_item.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
        self.prompt_table.setItem(row, 6, tail_image_item)
        if scene.tail_image:
            self.update_image_display(row, {'image_url': scene.tail_image, 'number': scene.number}, column=6)

        # 设置列 - 下拉框 (第7列)
        self._setup_settings_cell(row, scene)

        # 调整行高以适应内容
        self.prompt_table.resizeRowToContents(row)

    def _get_overall_status(self, scene, current_phase=None):
        """
        计算整体状态，支持并发安全的状态聚合
        优先级：失败 > (生成中/下载中) > 成功 > 等待中
        当前相位优先显示

        Args:
            scene: SceneData对象
            current_phase: 当前正在生成的相位(head/tail)，可选
        """
        head_status = scene.head_status
        tail_status = scene.tail_status

        # 定义状态优先级
        priority = {
            "失败": 4,
            "生成中": 3,
            "下载中": 3,
            "成功": 2,
            "等待中": 1
        }

        # 获取优先级
        head_priority = priority.get(head_status, 0)
        tail_priority = priority.get(tail_status, 0)

        # 如果指定了当前相位，提升其优先级
        if current_phase == "head":
            head_priority = max(head_priority, tail_priority + 0.5)
        elif current_phase == "tail":
            tail_priority = max(tail_priority, head_priority + 0.5)

        # 返回优先级高的状态
        if head_priority >= tail_priority:
            return head_status if head_priority > 0 else "等待中"
        else:
            return tail_status if tail_priority > 0 else "等待中"

    def paint_row(self, row):
        """仅刷新指定行的显示，避免全表刷新导致的性能问题"""
        if not (0 <= row < len(self.scene_data_list)):
            return

        # 线程安全检查
        import threading
        if threading.current_thread() != threading.main_thread():
            self.ui_invoker.refresh_row_signal.emit(row)
            return

        scene = self.scene_data_list[row]

        # 刷新状态列
        status_item = self.prompt_table.item(row, 4)
        if status_item:
            overall_status = self._get_overall_status(scene, getattr(self, '_current_phase', None))
            status_item.setText(overall_status)
            self.update_status_style(status_item, overall_status)

        # 刷新首帧图片列
        if scene.head_image and scene.head_status == "成功":
            self.load_and_set_thumbnail(row, scene.number, 5)

        # 刷新尾帧图片列
        if scene.tail_image and scene.tail_status == "成功":
            self.load_and_set_thumbnail(row, scene.number, 6)

        # 刷新设置列（如果需要）
        settings_combo = self.prompt_table.cellWidget(row, 7)
        if settings_combo:
            settings_combo.setCurrentText(scene.settings)

        # 调整行高
        self.prompt_table.resizeRowToContents(row)

        current_phase = self._normalize_phase(getattr(self, '_current_phase', None))
        logging.info(f"[ROW] row={row} overall_status={overall_status} phase={current_phase} scene_number={scene.number}")

    def _set_generation_buttons_enabled(self, phase, enabled):
        """设置生成按钮状态"""
        if phase == "head":
            self.generate_all_head_button.setEnabled(enabled)
            self.generate_selected_head_button.setEnabled(enabled)
        else:  # tail
            self.generate_all_tail_button.setEnabled(enabled)
            self.generate_selected_tail_button.setEnabled(enabled)

    def _should_generate_row(self, row, phase):
        """判断某行是否应该生成"""
        if not (0 <= row < len(self.scene_data_list)):
            return False

        scene = self.scene_data_list[row]
        if phase == "head":
            return scene.head_status in ["等待中", "失败"]
        else:  # tail
            return scene.tail_status in ["等待中", "失败"]

    # 移除不再使用的旧函数，当前使用单行8列结构

    def import_from_text(self):
        """F3：从文本粘贴导入CSV数据"""
        dialog = PasteImportDialog(self)
        if dialog.exec() == QDialog.DialogCode.Accepted:
            text_data = dialog.get_text_data()
            if text_data:
                try:
                    self._process_paste_import(text_data)
                except Exception as e:
                    QMessageBox.critical(self, "导入失败", f"粘贴导入失败: {str(e)}")

    def _process_paste_import(self, text_data):
        """F3：处理粘贴导入的文本数据"""
        import io
        import csv

        # 使用csv模块解析文本
        csv_reader = csv.reader(io.StringIO(text_data))
        rows = list(csv_reader)

        if not rows:
            QMessageBox.warning(self, "警告", "没有有效的数据")
            return

        # 自动检测格式
        header = rows[0]
        has_header = any(keyword in ','.join(header).lower() for keyword in ['分镜', '提示词', 'prompt'])

        if has_header:
            data_rows = rows[1:]  # 跳过表头
        else:
            data_rows = rows  # 没有表头

        # 开始导入
        imported_count = 0
        current_number = self._get_next_number()

        for row_data in data_rows:
            if not row_data or not any(row_data):  # 跳过空行
                continue

            # 提取数据
            if len(row_data) >= 2:
                # 新格式：序号, 首帧提示词, 尾帧提示词
                number = row_data[0].strip() if row_data[0].strip() else str(current_number)
                head_prompt = row_data[1].strip() if len(row_data) > 1 else ""
                tail_prompt = row_data[2].strip() if len(row_data) > 2 else head_prompt  # 如果没有尾帧，使用首帧
            elif len(row_data) == 1:
                # 单列表：只有提示词
                number = str(current_number)
                head_prompt = row_data[0].strip()
                tail_prompt = head_prompt
            else:
                continue

            if not head_prompt:  # 跳过空提示词
                continue

            # 创建场景数据
            scene = SceneData(number, head_prompt, tail_prompt)
            self.scene_data_list.append(scene)
            imported_count += 1
            current_number += 1

        if imported_count > 0:
            self.refresh_prompt_table()
            QMessageBox.information(self, "成功", f"成功导入 {imported_count} 个分镜")
        else:
            QMessageBox.warning(self, "警告", "没有成功导入任何数据")

    def _get_next_number(self):
        """F3：获取下一个可用的序号"""
        if not self.scene_data_list:
            return 1
        # 提取所有序号中的数字部分
        numbers = []
        for scene in self.scene_data_list:
            try:
                num = int(scene.number)
                numbers.append(num)
            except ValueError:
                continue
        return max(numbers) + 1 if numbers else 1

    def _setup_settings_cell(self, row, scene):
        """F2改造：设置设置列下拉框"""
        combo = QComboBox()
        combo.addItems(["使用首帧", "不使用首帧"])
        combo.setCurrentText(scene.settings)
        combo.currentTextChanged.connect(lambda text, r=row: self.on_settings_changed(r, text))
        self.prompt_table.setCellWidget(row, 7, combo)

    def get_scene_by_row(self, row):
        """F2改造：根据表格行号获取对应的场景数据"""
        scene_index = row // 2  # 每两行对应一个场景
        if 0 <= scene_index < len(self.scene_data_list):
            return self.scene_data_list[scene_index]
        return None

    def get_frame_type_by_row(self, row):
        """F2改造：根据表格行号判断是首帧还是尾帧"""
        return "head" if row % 2 == 0 else "tail"

    def on_checkbox_changed(self, row, state):
        """改造：处理复选框状态变化"""
        if 0 <= row < len(self.scene_data_list):
            scene = self.scene_data_list[row]
            if state:
                self.selected_rows.add(row)
            else:
                self.selected_rows.discard(row)
            logging.info(f"{'选中' if state else '取消选中'} 分镜 {scene.number} (当前选中: {len(self.selected_rows)}行)")

    def on_settings_changed(self, row, text):
        """改造：处理设置变化"""
        if 0 <= row < len(self.scene_data_list):
            scene = self.scene_data_list[row]
            old_settings = scene.settings
            scene.settings = text
            logging.info(f"分镜 {scene.number} 设置从 '{old_settings}' 改为 '{text}'")
    
    def update_status_style(self, item, status):
        """更新状态列样式"""
        if status == "等待中":
            item.setBackground(QColor("#f0f0f0"))
            item.setForeground(QColor("#666"))
        elif status == "生成中":
            item.setBackground(QColor("#e3f2fd"))
            item.setForeground(QColor("#1976d2"))
        elif status == "成功":
            item.setBackground(QColor("#e8f5e8"))
            item.setForeground(QColor("#388e3c"))
        elif status == "失败":
            item.setBackground(QColor("#ffebee"))
            item.setForeground(QColor("#d32f2f"))
    
    def update_image_display(self, row, data, column=3):
        """改造：更新图片显示，支持指定列"""
        item = self.prompt_table.item(row, column)
        if not item:
            return

        if data['status'] == '成功':
            # 加载缩略图
            self.load_and_set_thumbnail(row, data['number'], column)
        elif data['status'] == '下载中':
            # 显示下载中状态
            item.setText("📥 下载中...")
            item.setIcon(QIcon())
            item.setToolTip("图片正在下载中，请稍候...")
            item.setForeground(QColor("#1976d2"))
        elif data['status'] == '失败':
            # 显示详细的失败信息
            error_msg = data.get('error_msg', '生成失败')
            # 简化错误信息，保留关键部分
            if len(error_msg) > 100:
                # 截取关键错误信息
                error_msg = error_msg[:100] + "..."

            item.setText(f"[ERROR] 失败:\n{error_msg}")
            item.setToolTip(data.get('error_msg', '生成失败'))  # 完整错误信息作为提示
            item.setForeground(QColor("#d32f2f"))
            item.setIcon(QIcon())  # 清除图标
        else:
            # 其他状态（等待中、生成中等）
            item.setText("")
            item.setIcon(QIcon())  # 清除图标
            item.setToolTip("")
    
    def load_and_set_thumbnail(self, row, image_number, column=3):
        """改造：从本地文件加载并设置缩略图，支持指定列"""
        # [THUMB-ENTRY] 缩略图加载函数入口审计
        logging.info(f"[THUMB-ENTRY] load_and_set_thumbnail入口 - row={row}, image_number={image_number}, column={column}")

        item = self.prompt_table.item(row, column)
        if not item:
            logging.warning(f"[THUMB-ENTRY] 表格项不存在 - row={row}, column={column}")
            return

        try:
            # 检查保存路径是否设置
            if not self.save_path:
                item.setText("路径未设置")
                item.setToolTip("请先在设置中心配置保存路径")
                item.setForeground(QColor("#ff9800"))
                logging.warning(f"[THUMB-ENTRY] 保存路径未设置 - row={row}")
                return

            # 获取场景数据
            scene = self.scene_data_list[row] if row < len(self.scene_data_list) else None
            if not scene:
                logging.warning(f"[THUMB-ENTRY] 场景数据不存在 - row={row}")
                return

            # 根据列号确定是首帧还是尾帧
            is_head_frame = (column == 5)  # 第5列是首帧图片
            stored_path = scene.head_image if is_head_frame else scene.tail_image

            # [PATH-AUDIT] 缩略图函数接收到的路径审计
            logging.info(f"[PATH-AUDIT-THUMB] 缩略图函数接收到的stored_path: {stored_path[:50] if stored_path else 'None'} - row={row}, column={column}, is_head_frame={is_head_frame}")
            logging.info(f"[PATH-AUDIT-THUMB] 场景数据完整路径信息 - head_image={scene.head_image[:50] if scene.head_image else 'None'}, tail_image={scene.tail_image[:50] if scene.tail_image else 'None'}")

            if stored_path:
                # [PATH-FIX] 判断是绝对路径还是相对文件名
                if os.path.isabs(stored_path):
                    # 使用绝对路径（新机制）
                    file_path = stored_path
                    filename = os.path.basename(file_path)
                    logging.info(f"[PATH-AUDIT-THUMB] 检测到绝对路径 - file_path={file_path}")
                    print(f"[UI-REF] 使用绝对路径: {file_path}")
                else:
                    # 使用相对文件名（向后兼容）
                    filename = stored_path
                    file_path = os.path.join(self.save_path, filename)
                    logging.info(f"[PATH-AUDIT-THUMB] 检测到相对路径 - file_path={file_path}")
                    print(f"[UI-REF] 使用相对路径: {file_path}")
            else:
                # 使用基础文件名（向后兼容）
                filename = f"{image_number}.png"
                file_path = os.path.join(self.save_path, filename)
                logging.info(f"[PATH-AUDIT-THUMB] 无stored_path，使用基础文件名 - file_path={file_path}")
                print(f"[UI-REF] 使用基础文件名: {file_path}")

            # 检查文件是否存在
            print(f"[UI-REF] 检查文件存在性: {file_path}")
            logging.info(f"[PATH-AUDIT-THUMB] 文件存在性检查 - file_path={file_path}, exists={os.path.exists(file_path)}")
            if not os.path.exists(file_path):
                print(f"[UI-REF][MISS] 文件不存在: {file_path}")
                logging.warning(f"[PATH-AUDIT-THUMB] 文件不存在 - file_path={file_path}")
                item.setText("文件未找到")
                item.setToolTip(f"本地图片文件不存在: {file_path}")
                item.setForeground(QColor("#ff9800"))
                logging.warning(f"[UI-REF][MISS] 缩略图文件不存在: {file_path}")
                return
            else:
                print(f"[UI-REF][HIT] 文件存在: {file_path}")
            
            # 从本地文件加载图片
            pixmap = QPixmap(file_path)
            
            if not pixmap.isNull():
                # 缩放为缩略图大小
                thumbnail = pixmap.scaled(180, 180, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
                
                # 设置图标
                item.setIcon(QIcon(thumbnail))
                item.setText("")
                item.setToolTip("双击查看大图")
                logging.info(f"[UI-REF][SUCCESS] 缩略图加载成功: {file_path}")
                print(f"[UI-REF][SUCCESS] 缩略图加载成功: {file_path}")
            else:
                item.setText("格式错误")
                item.setToolTip(f"图片格式无法识别: {file_path}")
                item.setForeground(QColor("#d32f2f"))
                logging.error(f"[UI-REF][ERROR] 图片格式无法识别: {file_path}")
                print(f"[UI-REF][ERROR] 图片格式无法识别: {file_path}")
            
        except Exception as e:
            error_msg = f"本地缩略图加载失败: {str(e)}, 路径: {file_path if 'file_path' in locals() else '未知'}"
            logging.error(f"[UI-REF][EXCEPTION] {error_msg}")
            print(f"[UI-REF][EXCEPTION] {error_msg}")
            item.setText("加载失败")
            item.setToolTip(error_msg)
            item.setIcon(QIcon())  # 清除图标
            item.setForeground(QColor("#d32f2f"))
    
    def add_prompt(self):
        """添加新提示词"""
        try:
            # 生成新编号
            max_number = 0
            for data in self.prompt_table_data:
                try:
                    num = int(data['number'])
                    max_number = max(max_number, num)
                except ValueError:
                    pass
            
            new_number = str(max_number + 1)
            
            # 添加新行数据
            new_data = {
                'number': new_number,
                'prompt': '新提示词',
                'status': '等待中',
                'image_url': '',
                'error_msg': ''
            }
            
            self.prompt_table_data.append(new_data)
            self.refresh_prompt_table()
            self.update_prompt_stats()
            
            # 自动选中新添加的行
            new_row = len(self.prompt_table_data) - 1
            self.prompt_table.selectRow(new_row)
            
            # 使用QTimer延迟编辑，确保表格完全更新后再开始编辑
            QTimer.singleShot(100, lambda: self.edit_new_prompt_item(new_row))
            
        except Exception as e:
            QMessageBox.critical(self, "错误", f"添加提示词失败: {str(e)}")
    
    def edit_new_prompt_item(self, row):
        """延迟编辑新添加的提示词项"""
        try:
            if 0 <= row < self.prompt_table.rowCount():
                item = self.prompt_table.item(row, 1)  # 提示词列
                if item:
                    self.prompt_table.editItem(item)
        except Exception as e:
            # 如果编辑失败，不要崩溃，只是记录错误
            print(f"编辑新项失败: {str(e)}")
    
    def delete_selected_prompts(self):
        """删除选中的提示词"""
        if not self.selected_rows:
            QMessageBox.warning(self, "提示", "请先选择要删除的分镜")
            return

        reply = QMessageBox.question(
            self,
            "确认删除",
            f"确定要删除选中的 {len(self.selected_rows)} 个分镜吗？",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No
        )

        if reply == QMessageBox.StandardButton.Yes:
            deleted_count = len(self.selected_rows)
            logging.info("[DEL] selected_rows=%s", sorted(self.selected_rows))

            # 从大到小删除，避免索引变化
            for row in sorted(self.selected_rows, reverse=True):
                if 0 <= row < len(self.scene_data_list):
                    scene = self.scene_data_list[row]
                    logging.info("[UI] removeRow(row=%d) scene_number=%s", row, scene.number)
                    del self.scene_data_list[row]

            # 清空选择
            self.selected_rows.clear()

            # 同时清空旧数据结构
            self.prompt_table_data.clear()

            self.refresh_prompt_table()
            self.update_prompt_stats()
            logging.info("[DEL] completed - deleted_count=%d", deleted_count)
            QMessageBox.information(self, "完成", f"已删除 {deleted_count} 个分镜")
    
    def on_table_cell_changed(self, row, column):
        """改造：表格单元格内容改变 - 支持直接编辑"""
        if 0 <= row < len(self.scene_data_list):
            item = self.prompt_table.item(row, column)
            if item:
                scene = self.scene_data_list[row]
                if column == 0:  # 选择列（复选框）- 不需要处理
                    pass
                elif column == 1:  # 分镜号列 - 现在支持直接编辑
                    old_number = scene.number
                    new_number = item.text().strip()
                    scene.number = new_number
                    item.setToolTip(f"分镜号: {new_number}")
                    logging.info(f"分镜号从 '{old_number}' 改为 '{new_number}'")
                elif column == 2:  # 首帧提示词列 - 支持直接编辑
                    old_prompt = scene.head_prompt
                    new_prompt = item.text().strip()
                    scene.head_prompt = new_prompt
                    item.setToolTip(new_prompt)
                    # 调整行高以适应新内容
                    self.prompt_table.resizeRowToContents(row)
                    # 如果文本很长，确保表格能正确显示
                    if len(new_prompt) > 100:
                        self.prompt_table.viewport().update()
                    logging.info(f"首帧提示词已更新: {new_prompt[:50]}...")
                elif column == 3:  # 尾帧提示词列 - 支持直接编辑
                    old_prompt = scene.tail_prompt
                    new_prompt = item.text().strip()
                    scene.tail_prompt = new_prompt
                    item.setToolTip(new_prompt)
                    # 调整行高以适应新内容
                    self.prompt_table.resizeRowToContents(row)
                    # 如果文本很长，确保表格能正确显示
                    if len(new_prompt) > 100:
                        self.prompt_table.viewport().update()
                    logging.info(f"尾帧提示词已更新: {new_prompt[:50]}...")

                # 保存配置（实时更新）
                self.save_config()

                # 编辑完成后刷新行高自适应
                self.prompt_table.resizeRowToContents(row)
    
    def on_table_cell_double_clicked(self, row, column):
        """改造：表格单元格双击 - 简化处理，因为现在支持直接编辑"""
        if 0 <= row < len(self.scene_data_list):
            scene = self.scene_data_list[row]
            if column == 5 or column == 6:  # 图片列（首帧或尾帧）
                # 根据列号确定查看首帧还是尾帧图片
                is_head_frame = (column == 5)
                image_status = scene.head_status if is_head_frame else scene.tail_status
                image_path = scene.head_image if is_head_frame else scene.tail_image

                if image_status == '成功' and image_path:
                    # 打开图片查看对话框（从本地文件加载）
                    frame_type = "首帧" if is_head_frame else "尾帧"
                    dialog = ImageViewDialog(scene.number, f"{scene.number} - {frame_type}", self.save_path, self)
                    dialog.exec()
            # 移除对提示词列的双击对话框处理，因为现在支持直接编辑
    
    def get_image_data_map(self):
        """获取所有图片数据映射"""
        image_data_map = {}
        for cat, links in self.category_links.items():
            for link in links:
                if link['name']:
                    image_data_map[link['name']] = link
        return image_data_map
    
    def extract_image_names(self, prompt):
        """从提示词中提取图片名称"""
        image_names = []
        all_names = []
        
        # 收集所有图片名称
        for cat_links in self.category_links.values():
            for link in cat_links:
                name = link['name'].strip()
                if name:
                    all_names.append(name)
        
        # 按长度排序，优先匹配更长的名称
        all_names.sort(key=len, reverse=True)
        
        # 找到所有能匹配的图片名称
        for name in all_names:
            if name in prompt:
                image_names.append(name)
        
        return image_names
    
    # 旧按钮 start_generation 函数已移除 - 使用P4阶段新按钮
    
    # 旧按钮 start_regenerate_selected 函数已移除 - 使用P4阶段新按钮
    
    # 旧按钮 start_regenerate_all 函数已移除 - 使用P4阶段新按钮

    def start_generate_all_head(self):
        """生成全部首帧 - 带重入保护"""
        try:
            logging.info("[CLICK] start_generate_all_head")

            # [BTN-GUARD] 防止批量重入
            if self.batch_controller.is_batch_active():
                logging.warning(f"[BTN-GUARD] reentry_blocked - 批量生成进行中，阻止重入")
                print(f"[BTN-GUARD] ⛔ 批量生成进行中，阻止重入")
                return

            self._start_phase_generation("head", selected_only=False)
        except Exception:
            logging.exception("[FATAL] start_generate_all_head crashed")

    def start_generate_selected_head(self):
        """生成选中首帧"""
        try:
            logging.info("[CLICK] start_generate_selected_head")
            self._start_phase_generation("head", selected_only=True)
        except Exception:
            logging.exception("[FATAL] start_generate_selected_head crashed")

    def start_generate_all_tail(self):
        """生成全部尾帧"""
        try:
            logging.info("[CLICK] start_generate_all_tail")
            self._start_phase_generation("tail", selected_only=False)
        except Exception:
            logging.exception("[FATAL] start_generate_all_tail crashed")

    def start_generate_selected_tail(self):
        """生成选中尾帧"""
        try:
            logging.info("[CLICK] start_generate_selected_tail")
            self._start_phase_generation("tail", selected_only=True)
        except Exception:
            logging.exception("[FATAL] start_generate_selected_tail crashed")

    def _start_phase_generation(self, phase, selected_only=False):
        """P4阶段：开始指定阶段的生成（首帧或尾帧）- 增加防重入机制"""

        # 入口四连打点 - 排查期专用
        logging.info("[ENTRY] phase=%s selected_only=%s model=%s",
                    phase, selected_only, getattr(self, "current_model", "unknown"))
        logging.info("[ENTRY] before_commit_editors thread=%s", threading.current_thread().name)
        logging.info("[ENTRY] table_row_count=%d", self.prompt_table.rowCount())

        # 1. 提交正在编辑的内容 - 关闭所有持久编辑器
        try:
            # 关闭所有可能存在的持久编辑器
            for row in range(self.prompt_table.rowCount()):
                for col in range(self.prompt_table.columnCount()):
                    item = self.prompt_table.item(row, col)
                    if item:
                        self.prompt_table.closePersistentEditor(item)
        except Exception as e:
            logging.warning("[EDITOR] Error closing persistent editors: %s", e)

        # 2. 防重入检查（排查期临时关闭早退）
        if getattr(self, f'_{phase}_generation_running', False):
            logging.warning("[GUARD] %s already running -> blocked (TEMP allowing for diagnostics)", phase)
            # 暂不return，用于排查 - 仅记录日志继续执行

        # 3. 检查配置
        if not self.api_key:
            QMessageBox.warning(self, "配置不完整", "请先在设置中心配置API密钥")
            return

        if not self.save_path:
            QMessageBox.warning(self, "配置不完整", "请先在设置中心设置保存路径")
            return

        # 检查是否有提示词
        if not self.scene_data_list:
            QMessageBox.warning(self, "提示", "请先添加提示词或导入CSV文件")
            return

        # 4. 快照目标行集合
        if selected_only:
            # 获取选中的行
            if not self.selected_rows:
                QMessageBox.warning(self, "提示", "请先选择要生成的分镜")
                return
            target_rows = sorted(self.selected_rows.copy())  # 快照选择
        else:
            target_rows = list(range(len(self.scene_data_list)))  # 全部行

        # 5. 设置运行标志和当前相位
        setattr(self, f'_{phase}_generation_running', True)
        self._current_phase = phase
        self._target_rows_snapshot = target_rows.copy()

        # 6. 禁用对应按钮
        self._set_generation_buttons_enabled(phase, False)

        # 7. 记录入口日志
        target_count = len([r for r in target_rows
                           if self._should_generate_row(r, phase)])

        logging.info(f"[ENTRY] phase={phase} selected_only={selected_only} "
                    f"target_count={target_count} model={self.current_model} "
                    f"api_platform={self.api_platform} thread_count={self.thread_count}")

        self.save_config()

        # 8. 获取要生成的场景数据（基于快照）
        target_scenes = []
        for row in self._target_rows_snapshot:
            if 0 <= row < len(self.scene_data_list):
                scene = self.scene_data_list[row]
                if self._should_generate_row(row, phase):
                    target_scenes.append(scene)

        # 根据阶段筛选要生成的提示词
        prompts = []
        original_prompts = []
        target_indices = []

        for i, scene in enumerate(target_scenes):
            if phase == "head":
                # 首帧生成：检查状态是否为等待中或失败
                if scene.head_status in ["等待中", "失败"]:
                    prompts.append(scene.head_prompt)
                    original_prompts.append(scene.head_prompt)
                    target_indices.append(i)
                    # 重置状态
                    scene.head_status = "等待中"
                    scene.head_image = ""
                    scene.error_msg = ""
            else:  # tail
                # 尾帧生成：根据设置决定使用哪个提示词和参考图
                if scene.settings == "使用首帧":
                    # 使用首帧图片作为参考
                    if not scene.head_image:
                        # 缺少首帧，直接标记失败
                        scene.tail_status = "失败"
                        scene.error_msg = "缺少首帧图片，无法生成尾帧"
                        logging.warning(f"[SKIP] 分镜 {scene.number} 缺少首帧，跳过尾帧生成")
                        continue

                    prompt_to_use = scene.head_prompt
                    logging.info(f"[REF] 使用首帧作为参考图 - scene={scene.number} head_image={scene.head_image[:50]}...")
                else:
                    # 使用尾帧提示词，无额外参考图
                    prompt_to_use = scene.tail_prompt
                    logging.info(f"[REF] 不使用参考图 - scene={scene.number} 使用尾帧提示词")

                # 检查尾帧状态
                if scene.tail_status in ["等待中", "失败"]:
                    prompts.append(prompt_to_use)
                    original_prompts.append(prompt_to_use)
                    target_indices.append(i)
                    # 重置状态
                    scene.tail_status = "等待中"
                    scene.tail_image = ""
                    scene.error_msg = ""

        if not prompts:
            phase_name = "首帧" if phase == "head" else "尾帧"
            QMessageBox.information(self, "提示", f"没有需要生成的{phase_name}分镜！\n\n所有{phase_name}都已生成完成或正在生成中。")
            return

        # 刷新表格显示
        self.refresh_prompt_table()

        # 添加风格提示词和图片比例
        style_content = ""
        if self.custom_style_content.strip():
            style_content = self.custom_style_content.strip()
            if self.current_style and self.current_style in self.style_library:
                self.style_library[self.current_style]['usage_count'] = self.style_library[self.current_style].get('usage_count', 0) + 1
        elif self.current_style and self.current_style in self.style_library:
            style_content = self.style_library[self.current_style]['content'].strip()
            self.style_library[self.current_style]['usage_count'] = self.style_library[self.current_style].get('usage_count', 0) + 1

        ratio = self.image_ratio

        # 处理每个提示词
        processed_prompts = []
        for p in prompts:
            if f"图片比例【{ratio}】" not in p:
                if style_content and style_content not in p:
                    p = f"{p} {style_content}"
                p = f"{p} 图片比例【{ratio}】"
            processed_prompts.append(p)

        prompts = processed_prompts

        # 设置计数器
        self.total_images = len(prompts)
        self.completed_images = 0

        # 记录开始时间
        self.generation_start_time = time.time()

        # 使用BatchLifecycleController启动批次
        batch_id = self.start_new_batch()
        if not self.batch_controller.start_batch(phase, len(prompts), batch_id):
            logging.warning(f"[BATCH] 批次启动失败 - phase={phase}")
            return

        # 显示整体进度
        self.overall_progress_bar.setVisible(True)
        phase_name = "首帧" if phase == "head" else "尾帧"
        scope_name = "选中" if selected_only else "全部"
        self.overall_progress_label.setText(f"🎯 生成{scope_name}{phase_name} {len(prompts)} 张图片...")

        # 更新进度显示
        self.update_generation_progress()

        # 获取图片数据映射
        image_data_map = self.get_image_data_map()

        # 为每个提示词创建异步任务
        for i, prompt in enumerate(prompts):
            # 从提示词中提取图片名称
            image_names = self.extract_image_names(prompt)

            # 获取对应的图片数据
            image_data_list = []
            for name in image_names:
                if name in image_data_map:
                    image_data_list.append(image_data_map[name])

            # 获取对应的编号和场景数据
            original_prompt = original_prompts[i]
            target_scene = target_scenes[target_indices[i]]
            number = target_scene.number

            # 创建异步任务，传入阶段信息
            self.run_async_worker_with_phase(prompt, image_data_list, number, i, original_prompt, phase, target_scene)

    def run_async_worker_with_phase(self, prompt, image_data_list, number, index, original_prompt, phase, target_scene):
        """P4阶段：运行指定阶段的异步Worker"""
        try:
            # 获取后台事件循环
            loop = self.get_or_create_event_loop()

            # [MINI-FIX] 注册jobId上下文映射
            if self.USE_DIRECT_QOBJECT_SLOT:
                self.register_job_context(number, (index, phase, target_scene, original_prompt))
                print(f"[MINI-FIX] 注册jobId上下文映射: jobId={number}, index={index}, phase={phase}")
                logging.info(f"[MINI-FIX] jobId上下文映射已注册: jobId={number}, index={index}, phase={phase}")

            # [MINI-FIX] 根据开关选择连接方式
            if self.USE_DIRECT_QOBJECT_SLOT:
                # 使用直接QObject槽连接（最小改动方案）
                print(f"[MINI-FIX] 使用直接QObject槽连接 - jobId={number}")
                logging.info(f"[MINI-FIX] 使用直接QObject槽连接 - jobId={number}")

                # [MINI-FIX] 防呆日志：本分支不使用任何 handle_*_callback 变量
                print(f"[MINI-FIX] 本分支不使用任何 handle_*_callback 变量")
                logging.info(f"[MINI-FIX] 本分支不使用任何 handle_*_callback 变量")

                # 准备参考图（尾帧生成时使用）
                reference_images = []
                if phase == "tail" and target_scene.settings == "使用首帧" and target_scene.head_image:
                    if target_scene.head_image.startswith('data:image'):
                        reference_images.append({
                            'type': 'base64',
                            'data': target_scene.head_image,
                            'name': f"{target_scene.number}_head_reference"
                        })
                    else:
                        reference_images.append({
                            'type': 'file',
                            'path': target_scene.head_image,
                            'name': f"{target_scene.number}_head_reference"
                        })
                    logging.info(f"[REF-PREP] 准备参考图 - scene={target_scene.number} phase={phase} ref_count={len(reference_images)}")

                # 创建Worker但不传回调，信号将在worker内部直接连接到MainWindow槽
                worker = AsyncWorker(prompt, self.api_key, image_data_list, self.api_platform, self.retry_count, number, None, self.current_model, phase, reference_images=reference_images, batch_id=self._current_batch_id)

                # 在worker的run方法中直接连接信号到MainWindow的长寿命槽
                # 注意：这个连接将在worker线程中完成，确保QueuedConnection
                worker._target_main_window = self  # 传递MainWindow引用给worker

            else:
                # 使用传统回调方式（兼容旧代码）
                print(f"[MINI-FIX] 使用传统回调方式 - jobId={number}")
                logging.info(f"[MINI-FIX] 使用传统回调方式 - jobId={number}")

                # 创建回调函数 - 信号对象将在worker线程中创建
                def handle_success_callback(p, url, num):
                    logging.info(f"[SIGNAL-CALL] 🎯 handle_phase_success 被调用 - prompt={p[:50]}..., url={url[:50]}..., num={num}, phase={phase}")
                    return self.handle_phase_success(p, url, num, index, original_prompt, phase, target_scene)

                def handle_error_callback(p, err):
                    logging.info(f"[SIGNAL-CALL] [ERROR] handle_phase_error 被调用 - prompt={p[:50]}..., err={err[:50]}..., phase={phase}")
                    return self.handle_phase_error(p, err, index, original_prompt, phase, target_scene)

                def handle_progress_callback(p, status):
                    logging.info(f"[SIGNAL-CALL] ⏳ handle_phase_progress 被调用 - prompt={p[:50]}..., status={status}, phase={phase}")
                    return self.handle_phase_progress(p, status, original_prompt, phase, target_scene)

                # 准备参考图（尾帧生成时使用）
                reference_images = []
                if phase == "tail" and target_scene.settings == "使用首帧" and target_scene.head_image:
                    if target_scene.head_image.startswith('data:image'):
                        reference_images.append({
                            'type': 'base64',
                            'data': target_scene.head_image,
                            'name': f"{target_scene.number}_head_reference"
                        })
                    else:
                        reference_images.append({
                            'type': 'file',
                            'path': target_scene.head_image,
                            'name': f"{target_scene.number}_head_reference"
                        })
                    logging.info(f"[REF-PREP] 准备参考图 - scene={target_scene.number} phase={phase} ref_count={len(reference_images)}")

                # 创建异步Worker - 信号对象将在worker线程中创建
                worker = AsyncWorker(prompt, self.api_key, image_data_list, self.api_platform, self.retry_count, number, None, self.current_model, phase,
                                   handle_success_callback, handle_error_callback, handle_progress_callback, reference_images, batch_id=self._current_batch_id)

            # 控制并发数量
            if not self.semaphore:
                self.semaphore = asyncio.Semaphore(self.max_concurrent_tasks)
                logging.info(f"[GEN] Semaphore初始化 - permits={self.max_concurrent_tasks}")
            else:
                logging.info(f"[GEN] Semaphore已存在 - permits={self.semaphore._value}, max={self.max_concurrent_tasks}")

            # 使用与A版本一致的线程安全方式创建任务
            try:
                logging.info(f"[PRE-GEN] phase={phase}, len(image_data_list)={len(image_data_list)}, model={self.current_model}, api_url={self.api_key[:10]}...")
                future = asyncio.run_coroutine_threadsafe(
                    self._execute_async_worker_with_phase(prompt, image_data_list, number, index, original_prompt, phase, target_scene),
                    loop
                )
                logging.info(f"创建{phase}阶段异步任务: {prompt[:50]}..., Future ID: {id(future)}")

                # 创建任务跟踪 - 使用future（可哈希且可跟踪）
                self.async_tasks.add(future)

                # 添加完成回调来清理任务
                def cleanup_future(fut):
                    self.async_tasks.discard(fut)

                future.add_done_callback(cleanup_future)

            except Exception as e:
                logging.error(f"[TASK-CREATE-FAILED] phase={phase}, error={str(e)}, type={type(e).__name__}")
                # 添加堆栈跟踪用于调试
                import traceback
                logging.error(f"[TASK-CREATE-TRACE] {traceback.format_exc()}")
                # 回退到错误处理
                self.handle_phase_error(prompt, f"{phase}阶段任务创建失败: {str(e)}", index, original_prompt, phase, target_scene)
                return

        except Exception as e:
            logging.error(f"[OUTER-ERROR] phase={phase}, error={str(e)}, type={type(e).__name__}")
            # 添加堆栈跟踪用于调试
            import traceback
            logging.error(f"[OUTER-TRACE] {traceback.format_exc()}")
            # 回退到错误处理
            self.handle_phase_error(prompt, f"{phase}阶段任务创建失败: {str(e)}", index, original_prompt, phase, target_scene)

    async def _execute_async_worker_with_phase(self, prompt, image_data_list, number, index, original_prompt, phase, target_scene):
        """P4阶段：执行指定阶段的异步Worker"""
        # [TRACE] Worker创建和参数信息
        print(f"[TRACE] enqueue jobId={number}, row={index}, phase={phase}, prompt={prompt[:30]}...")
        print(f"[TRACE] worker thread: {threading.current_thread().name}")

        # [MINI-FIX] 根据开关选择worker创建方式
        if self.USE_DIRECT_QOBJECT_SLOT:
            # 使用直接QObject槽连接（最小改动方案）
            print(f"[MINI-FIX] _execute_async_worker_with_phase使用直接槽连接 - jobId={number}")
            logging.info(f"[MINI-FIX] _execute_async_worker_with_phase使用直接槽连接")

            # 创建Worker但不传回调，信号将在worker内部直接连接到MainWindow槽
            worker = AsyncWorker(prompt, self.api_key, image_data_list, self.api_platform, self.retry_count, number, None, self.current_model, phase, batch_id=self._current_batch_id)

            # 在worker的run方法中直接连接信号到MainWindow的长寿命槽
            worker._target_main_window = self  # 传递MainWindow引用给worker

        else:
            # 使用传统回调方式（兼容旧代码）
            print(f"[MINI-FIX] _execute_async_worker_with_phase使用传统回调方式 - jobId={number}")
            logging.info(f"[MINI-FIX] _execute_async_worker_with_phase使用传统回调方式")

            # 创建回调函数 - 信号对象将在worker线程中创建
            def handle_success_callback(p, url, num):
                logging.info(f"[SIGNAL-CALL] 🎯 handle_phase_success 被调用 - prompt={p[:50]}..., url={url[:50]}..., num={num}, phase={phase}")
                # [TRACE] 信号回调被触发
                print(f"[TRACE] signal callback triggered, jobId={num}, phase={phase}, thread={threading.current_thread().name}")
                print(f"[TRACE] callback will call handle_phase_success with index={index}")
                return self.handle_phase_success(p, url, num, index, original_prompt, phase, target_scene)

            def handle_error_callback(p, err):
                logging.info(f"[SIGNAL-CALL] [ERROR] handle_phase_error 被调用 - prompt={p[:50]}..., err={err[:50]}..., phase={phase}")
                # [TRACE] 错误信号回调被触发
                print(f"[TRACE] error signal callback triggered, jobId={index}, phase={phase}, thread={threading.current_thread().name}")
                print(f"[TRACE] error callback will call handle_phase_error with index={index}")
                return self.handle_phase_error(p, err, index, original_prompt, phase, target_scene)

            def handle_progress_callback(p, status):
                logging.info(f"[SIGNAL-CALL] ⏳ handle_phase_progress 被调用 - prompt={p[:50]}..., status={status}, phase={phase}")
                return self.handle_phase_progress(p, status, original_prompt, phase, target_scene)

            # 创建异步Worker - 信号对象将在worker线程中创建
            worker = AsyncWorker(prompt, self.api_key, image_data_list, self.api_platform, self.retry_count, number, None, self.current_model, phase,
                               handle_success_callback, handle_error_callback, handle_progress_callback)

        # 控制并发数量
        if not self.semaphore:
            self.semaphore = asyncio.Semaphore(self.max_concurrent_tasks)

        # 获取事件循环并在正确的线程中创建任务
        event_loop = self.get_or_create_event_loop()

        # 确保在事件循环线程中创建任务，而不是主线程
        if threading.current_thread() == threading.main_thread():
            logging.info(f"[THREAD-FIX] 从主线程创建任务，使用事件循环线程: {event_loop}")
            # 使用 call_soon_threadsafe 将任务创建提交到事件循环线程
            future = asyncio.run_coroutine_threadsafe(self._run_with_semaphore(worker), event_loop)
            # 等待结果
            try:
                result = await asyncio.wrap_future(future)
                return result
            except Exception as e:
                logging.error(f"[THREAD-FIX] 异步任务执行失败: {e}")
                raise
        else:
            # 如果已经在事件循环线程中，直接创建任务
            logging.info(f"[THREAD-FIX] 已在事件循环线程中创建任务: {threading.current_thread().name}")
            task = asyncio.create_task(self._run_with_semaphore(worker))
            self.async_tasks.add(task)

            # 任务完成后清理
            task.add_done_callback(self.async_tasks.discard)

            return await task

    def handle_phase_progress(self, prompt, status, original_prompt, phase, target_scene):
        """P4阶段：处理阶段进度更新 - 使用统一状态网关，支持首个进度强制落地"""
        # 线程安全检查
        current_thread = threading.current_thread()
        logging.info(f"[PROGRESS-HANDLER] 处理进度信号 - thread={current_thread.name}, phase={phase}, status={status}")

        # 找到对应的行号
        row_index = None
        for i, scene in enumerate(self.scene_data_list):
            if scene == target_scene:
                row_index = i
                break

        if row_index is None:
            logging.error(f"[STATE-GATEWAY] 找不到对应的场景数据")
            return

        # 使用统一状态网关更新状态
        current_phase = Phase.HEAD if phase == "head" else Phase.TAIL

        # 检查是否为首个进度信号（状态为等待中）
        current_state_text = target_scene.head_status if phase == "head" else target_scene.tail_status
        current_state = get_state_from_text(current_state_text)

        if current_state == GenerationState.WAITING and status == "生成中...":
            # 首个进度信号强制落地
            logging.info(f"[PROGRESS-FIRST] 检测到首个进度信号，强制落地 - row={row_index}, phase={phase}")
            print(f"[PROGRESS-FIRST] row={row_index}, phase={phase}, status={status}, landed_on_main_thread={current_thread.name == 'MainThread'}")

            cause = "progress_first_tick"
            meta = {"first_progress": True, "prompt": prompt, "status": status, "landed_on_main_thread": current_thread.name == 'MainThread'}
        else:
            # 普通进度信号
            cause = "handle_phase_progress"
            meta = {"prompt": prompt, "status": status}

        success = self.apply_row_state(row_index, current_phase, GenerationState.GENERATING,
                                     cause=cause, meta=meta)

        if success:
            logging.info(f"[PROGRESS-HANDLER] 进度信号处理成功 - row={row_index}, phase={phase}, status={status}")
            print(f"[PROGRESS-DONE] 进度处理完成 - row={row_index}, phase={phase}, status={status}")
        else:
            logging.warning(f"[PROGRESS-HANDLER] 进度信号处理失败 - row={row_index}, phase={phase}, status={status}")
            print(f"[PROGRESS-FAIL] 进度处理失败 - row={row_index}, phase={phase}, status={status}")

    def handle_phase_success(self, prompt, image_url, number, index, original_prompt, phase, target_scene):
        """P0修复：处理阶段成功并确保计数器更新 - 使用统一状态网关"""
        # [UI-ENTRY] 主UI处理函数入口
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] handle_phase_success 入口 - thread={current_thread.name}, jobId={number}, index={index}, phase={phase}")
        logging.info(f"[P0][SUCCESS-START] 处理成功信号 - prompt={prompt[:50]}..., url={image_url[:50]}..., num={number}, phase={phase}")

        # [TRACE] handle_phase_success入口
        print(f"[TRACE] handle_phase_success ENTER, jobId={number}, index={index}, phase={phase}, thread={threading.current_thread().name}")
        print(f"[TRACE] target_scene before update: head_status={target_scene.head_status}, tail_status={target_scene.tail_status}")

        # 修复：计数器只在 DOWNLOADING->SUCCESS 或 DOWNLOADING->FAILED 时递增
        # 不再在成功回调中直接递增，而是在状态转移成功后再处理

        # 找到对应的行号
        row_index = None
        for i, scene in enumerate(self.scene_data_list):
            if scene == target_scene:
                row_index = i
                break

        if row_index is None:
            logging.error(f"[STATE-GATEWAY] 找不到对应的场景数据")
            return

        # 使用统一状态网关更新状态
        current_phase = Phase.HEAD if phase == "head" else Phase.TAIL

        # 更新图片URL
        if phase == "head":
            target_scene.head_image = image_url
        else:
            target_scene.tail_image = image_url
        target_scene.error_msg = ""

        # 获取当前状态用于缺口自愈判断
        current_state_text = target_scene.head_status if phase == "head" else target_scene.tail_status
        current_state = get_state_from_text(current_state_text)

        # 缺口自愈逻辑：如果当前状态为等待中，需要先执行 WAITING -> GENERATING
        if current_state == GenerationState.WAITING:
            logging.warning(f"[STATE-AUTO-FILL] 检测到状态缺口，执行自愈补位 - row={row_index}, phase={phase}, current={current_state.value}")
            print(f"[STATE-AUTO-FILL] 状态缺口自愈开始 - row={row_index}, phase={phase}")

            # 第一步：WAITING -> GENERATING (retro_progress)
            step1_success = self.apply_row_state(row_index, current_phase, GenerationState.GENERATING,
                                               cause="retro_progress",
                                               meta={"gap_healing": True, "reason": "missing_progress_signal"})

            if step1_success:
                logging.info(f"[STATE-AUTO-FILL] 缺口自愈第一步成功 - row={row_index}, phase={phase}")
                print(f"[STATE-AUTO-FILL] 第一步完成: {current_state.value} -> {GenerationState.GENERATING.value}")
            else:
                logging.error(f"[STATE-AUTO-FILL] 缺口自愈第一步失败 - row={row_index}, phase={phase}")
                print(f"[STATE-AUTO-FILL] 第一步失败，中止自愈")
                return  # 自愈失败，中止后续流程

            # 更新当前状态为生成中，继续第二步
            current_state = GenerationState.GENERATING

        # 第二步：GENERATING -> DOWNLOADING (url_extracted)
        if current_state == GenerationState.GENERATING:
            logging.info(f"[STATE-APPLY] 执行正常状态转移 - row={row_index}, phase={phase}, {current_state.value} -> {GenerationState.DOWNLOADING.value}")
            success = self.apply_row_state(row_index, current_phase, GenerationState.DOWNLOADING,
                                         cause="url_extracted",
                                         meta={"prompt": prompt, "image_url": image_url, "number": number})
        else:
            # 如果当前状态既不是等待中也不是生成中，说明状态异常
            logging.error(f"[STATE-ERROR] 异常状态无法转移 - row={row_index}, phase={phase}, current={current_state.value}")
            print(f"[STATE-ERROR] 异常状态: {current_state.value}，期望: WAITING 或 GENERATING")
            return  # 状态异常，中止后续流程

        if success:
            # 状态转移成功，记录完成日志
            logging.info(f"[STATE-DONE] 状态转移完成 - row={row_index}, phase={phase}, final_state={GenerationState.DOWNLOADING.value}")
            print(f"[STATE-DONE] ✅ 状态转移成功 - row={row_index}, phase={phase}")

            # 下载前状态断言检查
            final_state_text = target_scene.head_status if phase == "head" else target_scene.tail_status
            final_state = get_state_from_text(final_state_text)

            if final_state != GenerationState.DOWNLOADING:
                logging.error(f"[STATE-GUARD] 下载前状态断言失败 - row={row_index}, phase={phase}, expected={GenerationState.DOWNLOADING.value}, actual={final_state_text}")
                print(f"[STATE-GUARD] 下载前状态异常: {final_state_text}，期望: {GenerationState.DOWNLOADING.value}")

                # 尝试自动补齐到下载状态
                logging.warning(f"[STATE-AUTO-FILL] 尝试自动补齐到下载状态 - row={row_index}, phase={phase}")
                auto_success = self.apply_row_state(row_index, current_phase, GenerationState.DOWNLOADING,
                                                  cause="pre_download_auto_fill",
                                                  meta={"reason": "state_guard_assertion_failed"})

                if not auto_success:
                    logging.error(f"[STATE-GUARD] 自动补齐失败，中止下载 - row={row_index}, phase={phase}")
                    print(f"[STATE-GUARD] 状态保护失败，中止任务")
                    return  # 状态保护失败，中止后续流程

            # 自动保存图片（异步下载）
            if self.save_path:
                # [DOWNLOAD-FIX] 使用后台事件循环调度下载任务
                logging.info(f"[DL-SUBMIT] 提交下载任务 - row={row_index}, phase={phase}, state={final_state_text}")
                print(f"[DL-SUBMIT] 📥 提交下载 - row={row_index}, phase={phase}")
                self._schedule_download_with_callback(image_url, number, original_prompt, phase)
            else:
                # 如果没有保存路径，直接设为成功
                logging.info(f"[DL-SKIP] 无保存路径，直接标记成功 - row={row_index}, phase={phase}")
                print(f"[DL-SKIP] ⏭️ 跳过下载 - row={row_index}, phase={phase}")
                self.mark_phase_download_complete(original_prompt, phase, target_scene)

        logging.info(f"[P0][SUCCESS-END] 成功处理完成 - 计数器: {self.completed_images}")

        # [TRACE] handle_phase_success完成
        print(f"[TRACE] handle_phase_success COMPLETED, jobId={number}, index={index}, phase={phase}")
        print(f"[TRACE] final counter value: {self.completed_images}")

        # 检查是否当前批次全部完成
        self.check_phase_generation_completion(phase)

    def inject_fake_success(self, rowIndex=0, phase='head', jobId='debug-001',
                            status='SUCCESS', imageUrl='https://filesystem.site/cdn/download/test.png'):
        """[TRACE] 调试函数：人工注入成功回调以验证UI更新通路

        功能：
        - 模拟任务完成，直接调用真实的UI更新入口
        - 不调用任何网络请求或修改业务逻辑
        - 仅用于调试期验证UI更新通路是否正常

        参数：
        - rowIndex: 表格行索引
        - phase: 'head' 或 'tail'
        - jobId: 任务ID（用于日志）
        - status: 状态（SUCCESS/FAILURE）
        - imageUrl: 图片URL
        """
        print(f"[TRACE] inject_fake_success called: rowIndex={rowIndex}, phase={phase}, jobId={jobId}, status={status}")
        print(f"[TRACE] current thread: {threading.current_thread().name}")

        try:
            # 验证参数
            if rowIndex < 0 or rowIndex >= len(self.scene_data_list):
                print(f"[TRACE] ERROR: invalid rowIndex={rowIndex}, valid range 0-{len(self.scene_data_list)-1}")
                return False

            target_scene = self.scene_data_list[rowIndex]
            original_prompt = target_scene.head_prompt if phase == 'head' else target_scene.tail_prompt

            print(f"[TRACE] found target_scene: number={target_scene.number}, head_prompt={target_scene.head_prompt[:30]}...")
            print(f"[TRACE] scene status before injection: head_status={target_scene.head_status}, tail_status={target_scene.tail_status}")

            if status == 'SUCCESS':
                # 模拟成功回调
                print(f"[TRACE] injecting SUCCESS callback for rowIndex={rowIndex}, phase={phase}")
                self.handle_phase_success(
                    prompt=original_prompt,
                    image_url=imageUrl,
                    number=jobId,
                    index=rowIndex,
                    original_prompt=original_prompt,
                    phase=phase,
                    target_scene=target_scene
                )
                print(f"[TRACE] SUCCESS callback completed for rowIndex={rowIndex}, phase={phase}")
            else:
                # 模拟失败回调
                print(f"[TRACE] injecting FAILURE callback for rowIndex={rowIndex}, phase={phase}")
                self.handle_phase_error(
                    prompt=original_prompt,
                    error=f"[DEBUG] Injected failure for testing",
                    index=rowIndex,
                    original_prompt=original_prompt,
                    phase=phase,
                    target_scene=target_scene
                )
                print(f"[TRACE] FAILURE callback completed for rowIndex={rowIndex}, phase={phase}")

            print(f"[TRACE] scene status after injection: head_status={target_scene.head_status}, tail_status={target_scene.tail_status}")
            print(f"[TRACE] inject_fake_success completed successfully for rowIndex={rowIndex}, phase={phase}")
            return True

        except Exception as e:
            print(f"[TRACE] inject_fake_success failed with error: {str(e)}")
            import traceback
            traceback.print_exc()
            return False

    def handle_phase_error(self, prompt, error, index, original_prompt, phase, target_scene):
        """P0修复：处理阶段错误并确保计数器更新"""
        # [UI-ENTRY] 错误处理函数入口
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] handle_phase_error 入口 - thread={current_thread.name}, index={index}, phase={phase}")
        logging.error(f"[P0][ERROR-START] 处理错误信号 - prompt={prompt[:50]}..., error={error[:50]}..., num={index}, phase={phase}")

        # P0修复：确保计数器递增（兼容旧版逻辑）
        if hasattr(self, 'completed_images'):
            self.completed_images += 1
            logging.info(f"[P0][COUNTER-INC] 失败计数器递增: {self.completed_images - 1} -> {self.completed_images}")

        # 找到对应的行号
        row_index = None
        for i, scene in enumerate(self.scene_data_list):
            if scene == target_scene:
                row_index = i
                break

        if row_index is None:
            logging.error(f"[STATE-GATEWAY] 找不到对应的场景数据")
            return

        # 获取当前状态用于计数器判断
        current_state_text = target_scene.head_status if phase == "head" else target_scene.tail_status
        current_state = get_state_from_text(current_state_text)

        # 更新错误信息和清空图片URL
        if phase == "head":
            target_scene.head_image = ""
        else:
            target_scene.tail_image = ""
        target_scene.error_msg = error

        # 状态更新：失败（计数器处理在状态网关函数中）
        self.apply_row_state(row_index, current_phase, GenerationState.FAILED,
                           cause="handle_phase_error",
                           meta={"prompt": prompt, "error": error, "index": index, "previous_state": current_state_text})

        # 记录错误
        phase_name = "首帧" if phase == "head" else "尾帧"
        logging.error(f"[P0][ERROR-INFO] 生成{phase_name} {index+1} 失败:")
        logging.error(f"[P0][ERROR-INFO] 提示词: {prompt}")
        logging.error(f"[P0][ERROR-INFO] 错误信息: {error}")

        # 动态计算当前任务状态 - 传递参数
        self.update_generation_progress(phase=phase)

        # 检查是否当前批次全部完成（基于状态而非Future完成数）
        self.check_phase_generation_completion_by_state(phase)

        # 计数器更新在状态转移时处理，这里只记录日志
        logging.info(f"[P0][SUCCESS-END] 成功处理完成 - 当前计数: {getattr(self, 'completed_images', 0)}")

    # [DOWNLOAD-FIX] 新增下载信号触发方法
    def emit_download_success(self, job_id, url, absolute_path, phase, original_prompt):
        """[DOWNLOAD-FIX] 触发下载成功信号"""
        logging.info(f"[DOWNLOAD-SIGNAL] 触发下载成功信号: job_id={job_id}, url={url[:50]}..., absolute_path={absolute_path}, phase={phase}")
        self.ui_invoker.download_success_signal.emit(job_id, url, absolute_path, phase, original_prompt)

    def emit_download_error(self, job_id, error_msg, phase, original_prompt):
        """[DOWNLOAD-FIX] 触发下载失败信号"""
        logging.info(f"[DOWNLOAD-SIGNAL] 触发下载失败信号: job_id={job_id}, error_msg={error_msg[:50]}..., phase={phase}")
        self.ui_invoker.download_error_signal.emit(job_id, error_msg, phase, original_prompt)

    def register_job_context(self, job_id, context):
        """[DOWNLOAD-FIX] 线程安全地注册jobId上下文映射"""
        with self._job_context_lock:
            self.job_context_map[job_id] = context
            print(f"[CTX-REGISTER] 注册jobId上下文映射: jobId={job_id}, context={context}")
            logging.info(f"[CTX-REGISTER] 注册jobId上下文映射: jobId={job_id}")

            # [FIXED] 同步更新控制器的open_jobs计数
            if hasattr(self, 'batch_controller') and self.batch_controller:
                actual_open_jobs = len(self.job_context_map)
                with self.batch_controller._global_lock:
                    self.batch_controller._batch_state['open_jobs'] = actual_open_jobs
                logging.info(f"[CTX-REGISTER] 同步open_jobs: {actual_open_jobs} (注册后)")

    def get_job_context(self, job_id):
        """[DOWNLOAD-FIX] 线程安全地获取jobId上下文映射"""
        with self._job_context_lock:
            context = self.job_context_map.get(job_id)
            if context is None:
                print(f"[CTX-ERROR] 找不到jobId={job_id}的上下文映射")
                logging.error(f"[CTX-ERROR] 找不到jobId={job_id}的上下文映射")
            return context

    def cleanup_job_context(self, job_id, reason="unspecified"):
        """[CTX-CLEANUP] 线程安全地清理jobId上下文映射 - 幂等化实现"""
        with self._job_context_lock:
            if job_id in self.job_context_map:
                # 获取清理前的开放任务数
                old_open_jobs = len(self.job_context_map)

                del self.job_context_map[job_id]
                new_open_jobs = len(self.job_context_map)

                # 统一理由规范化
                normalized_reason = self._normalize_cleanup_reason(reason)

                logging.info(f"[CTX-CLEANUP] 清理成功 - jobId={job_id}, reason={normalized_reason}, open_jobs={old_open_jobs}->{new_open_jobs}")
                print(f"[CTX-CLEANUP] 🧹 清理完成 - jobId={job_id}, reason={normalized_reason}")

                # 更新开放任务计数
                self._open_jobs_count = new_open_jobs

                # [FIXED] 同步更新控制器的open_jobs计数
                if hasattr(self, 'batch_controller') and self.batch_controller:
                    with self.batch_controller._global_lock:
                        self.batch_controller._batch_state['open_jobs'] = new_open_jobs
                    logging.info(f"[CTX-CLEANUP] 同步open_jobs: {new_open_jobs} (清理后)")

                # 在清理后检查阶段完成条件 - 使用BatchLifecycleController
                if hasattr(self, 'batch_controller') and self.batch_controller:
                    self.batch_controller._check_batch_completion()

                return True
            else:
                # 幂等保护 - 重复清理不视为错误
                logging.info(f"[CTX-DEDUP] 跳过重复清理 - jobId={job_id}, reason={reason}")
                print(f"[CTX-DEDUP] ⏭️ 跳过重复清理 - jobId={job_id}")
                return False

    def _normalize_cleanup_reason(self, reason):
        """规范化清理理由"""
        reason_map = {
            "下载成功": CleanupReason.DOWNLOAD_SUCCESS,
            "download_success": CleanupReason.DOWNLOAD_SUCCESS,
            "下载失败": CleanupReason.DOWNLOAD_FAILED,
            "download_error": CleanupReason.DOWNLOAD_FAILED,
            "download_failed": CleanupReason.DOWNLOAD_FAILED,
            "task_canceled": CleanupReason.TASK_CANCELED,
            "phase_complete": CleanupReason.PHASE_COMPLETE,
        }
        return reason_map.get(reason, reason)

    def _schedule_download_with_callback(self, image_url, job_id, original_prompt, phase):
        """[DOWNLOAD-FIX] 使用后台事件循环调度下载任务，并设置回调"""
        # [DL-SUBMIT] 下载提交探针
        print(f"[DL-SUBMIT] === 下载提交开始 ===")
        print(f"[DL-SUBMIT] job_id={job_id}, url={image_url[:50]}..., phase={phase}")
        print(f"[DL-SUBMIT] 调度到后台事件循环")
        logging.info(f"[DL-SUBMIT] 提交下载任务到后台事件循环: job_id={job_id}, phase={phase}")

        # 调度下载任务到后台事件循环
        future = self.schedule_download_task(self.download_image_async, image_url, job_id, original_prompt, phase)

        if future is None:
            print(f"[DL-SUBMIT] [ERROR] 下载任务调度失败")
            logging.error(f"[DL-SUBMIT] 下载任务调度失败: job_id={job_id}")
            # 回退到直接标记失败
            self.emit_download_error(job_id, "下载任务调度失败", phase, original_prompt)
            return

        # 设置成功回调
        def on_download_success(fut):
            """下载成功回调"""
            try:
                result = fut.result()  # 这会重新抛出任何异常
                # 下载成功，触发成功信号
                print(f"[DL-DONE] === 下载完成回调开始 ===")
                print(f"[DL-DONE] job_id={job_id}, 结果: 成功, absolute_path={result}")
                logging.info(f"[DL-DONE] 下载成功回调: job_id={job_id}, phase={phase}")

                # 注意：这个回调在后台线程执行，需要通过信号回到主线程
                self.emit_download_success(job_id, image_url, result if result else "", phase, original_prompt)

                print(f"[DL-DONE] [OK] 下载完成回调结束")
            except Exception as e:
                # 下载失败，触发错误信号
                print(f"[DL-DONE] === 下载完成回调开始（异常）===")
                print(f"[DL-DONE] job_id={job_id}, 结果: 失败, 错误: {str(e)[:50]}")
                logging.error(f"[DL-DONE] 下载失败回调: job_id={job_id}, error={str(e)}")

                # 注意：这个回调在后台线程执行，需要通过信号回到主线程
                self.emit_download_error(job_id, str(e), phase, original_prompt)

                print(f"[DL-DONE] [ERROR] 下载完成回调结束")

        # 添加回调
        future.add_done_callback(on_download_success)
        print(f"[DL-SUBMIT] [OK] 下载回调已设置")
        print(f"[DL-SUBMIT] === 下载提交结束 ===")

    def mark_phase_download_complete(self, original_prompt, phase, target_scene):
        """P4阶段：标记阶段下载完成 - 使用统一状态网关"""
        # 找到对应的行号
        row_index = None
        for i, scene in enumerate(self.scene_data_list):
            if scene == target_scene:
                row_index = i
                break

        if row_index is None:
            logging.error(f"[STATE-GATEWAY] 找不到对应的场景数据")
            return

        # 使用统一状态网关更新状态
        current_phase = Phase.HEAD if phase == "head" else Phase.TAIL
        self.apply_row_state(row_index, current_phase, GenerationState.SUCCESS,
                           cause="mark_phase_download_complete",
                           meta={"original_prompt": original_prompt, "phase": phase})

    # [MINI-FIX] 最小改动方案：直接QObject槽函数（3参数版本）
    @pyqtSlot(str, str, str, str, str)
    def handle_phase_success_minimal(self, prompt, image_url, job_id, phase=None, batch_id=None):
        """处理阶段成功 - 最小参数版本，使用jobId查表补齐上下文"""
        # [UI-ENTRY] 最小改动方案槽函数入口
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] handle_phase_success_minimal 入口 - thread={current_thread.name}, jobId={job_id}")
        logging.info(f"[MINI-FIX][SUCCESS-START] 处理成功信号(最小参数) - prompt={prompt[:50]}..., url={image_url[:50]}..., jobId={job_id}")

        # 检查开关
        if not self.USE_DIRECT_QOBJECT_SLOT:
            print(f"[MINI-FIX] 开关关闭，跳过最小参数槽函数")
            return

        # 从jobId上下文映射中获取完整上下文
        context = self.get_job_context(job_id)
        if not context:
            logging.error(f"[MINI-FIX][ERROR] 找不到jobId={job_id}的上下文映射")
            print(f"[MINI-FIX][ERROR] 找不到jobId={job_id}的上下文映射")
            return

        index, phase, target_scene, original_prompt = context
        print(f"[MINI-FIX] 从上下文映射恢复: index={index}, phase={phase}, scene={target_scene.number}")

        # 使用BatchLifecycleController处理成功事件
        logging.info(f"[EVENT] UrlExtractedEvent - job_id={job_id}, phase={phase}, batch_id={batch_id or 'default'}, url={image_url[:50]}...")

        event = UrlExtractedEvent(
            job_id=str(job_id),
            phase=phase or "unknown",
            batch_id=batch_id or "default",
            image_url=image_url
        )

        self.batch_controller.apply(event)

    @pyqtSlot(str, str, str, str, str)
    def handle_phase_error_minimal(self, prompt, error, job_id, phase=None, batch_id=None, cause="http_error"):
        """处理阶段错误 - 新版本，使用BatchLifecycleController"""
        # [UI-ENTRY] BatchLifecycleController错误处理入口
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] handle_phase_error_minimal 入口 - thread={current_thread.name}, jobId={job_id}, phase={phase}, batch_id={batch_id}")
        logging.info(f"[EVENT] CloseEvent(error) - job_id={job_id}, phase={phase}, batch_id={batch_id}, error={error[:50]}...")

        # 使用BatchLifecycleController处理错误事件
        event = CloseEvent(
            job_id=str(job_id),
            phase=phase or "unknown",
            batch_id=batch_id or "default",
            success=False,
            error_msg=error
        )

        self.batch_controller.apply(event)

    @pyqtSlot(str, str, str, str)
    def handle_phase_progress_minimal(self, prompt, status, job_id, phase=None):
        """处理阶段进度 - 最小参数版本，使用jobId查表补齐上下文"""
        # [UI-ENTRY] 最小改动方案槽函数入口
        current_thread = threading.current_thread()
        print(f"[UI-ENTRY] handle_phase_progress_minimal 入口 - thread={current_thread.name}, jobId={job_id}")
        logging.info(f"[MINI-FIX][PROGRESS-START] 处理进度信号(最小参数) - prompt={prompt[:50]}..., status={status}, jobId={job_id}")

        # 检查开关
        if not self.USE_DIRECT_QOBJECT_SLOT:
            print(f"[MINI-FIX] 开关关闭，跳过最小参数槽函数")
            return

        # 从jobId上下文映射中获取完整上下文
        context = self.get_job_context(job_id)
        if not context:
            logging.error(f"[MINI-FIX][ERROR] 找不到jobId={job_id}的上下文映射")
            print(f"[MINI-FIX][ERROR] 找不到jobId={job_id}的上下文映射")
            return

        index, phase, target_scene, original_prompt = context
        print(f"[MINI-FIX] 从上下文映射恢复: index={index}, phase={phase}, scene={target_scene.number}")

        # 使用BatchLifecycleController处理进度事件
        logging.info(f"[EVENT] ProgressEvent - job_id={job_id}, phase={phase}, status={status}")

        event = ProgressEvent(
            job_id=str(job_id),
            phase=phase or "unknown",
            batch_id="default",  # 进度事件暂时没有batch_id，使用默认值
            status=status
        )

        self.batch_controller.apply(event)

    def start_new_batch(self, batch_id=None):
        """开始新批次"""
        if batch_id is None:
            import uuid
            batch_id = str(uuid.uuid4())[:8]

        old_batch = self._current_batch_id
        self._current_batch_id = batch_id
        self._batch_start_time[batch_id] = time.time()

        # 清理上一批次的完成缓存（但保留当前批次）
        if old_batch and old_batch != batch_id:
            self._done_emitted_cache = {(bid, phase) for bid, phase in self._done_emitted_cache if bid == batch_id}

        # 重置计数器
        self._completion_counters = {}
        self._open_jobs_count = 0

        logging.info(f"[BATCH] 开始新批次 - batch_id={batch_id}, old_batch={old_batch}")
        print(f"[BATCH] [NEW] 新批次开始 - {batch_id}")
        return batch_id

    def check_phase_generation_completion_with_guard(self, phase, trigger_source="unspecified"):
        """阶段完成守卫 - 严格条件检查，防止早完成"""
        # [DONE-GUARD] 阶段完成守卫入口
        phase_str = self._normalize_phase(phase)
        batch_id = self._current_batch_id
        done_key = (batch_id, phase_str)

        logging.info(f"[DONE-GUARD] 检查阶段完成条件 - phase={phase_str}, trigger={trigger_source}, batch={batch_id}")

        # 1. 幂等检查 - 防止重复触发
        if done_key in self._done_emitted_cache:
            logging.info(f"[DONE-DEDUP] 跳过重复完成事件 - key={done_key}, already_emitted=true")
            print(f"[DONE-DEDUP] 🔄 跳过重复完成 - phase={phase_str}")
            return False

        # 2. 统计当前阶段状态
        stats = self._calculate_phase_statistics(phase_str)
        total = stats['total']
        success_count = stats['success']
        failed_count = stats['failed']
        processed = success_count + failed_count
        open_jobs = len(self.job_context_map)

        logging.info(f"[DONE-GUARD] 状态统计 - phase={phase_str}, processed={processed}/{total}, success={success_count}, failed={failed_count}, open_jobs={open_jobs}")

        # 验证统计数据一致性
        self._validate_statistics_consistency(stats)

        # 3. 严格条件检查
        if total == 0:
            logging.info(f"[DONE-GUARD] 跳过 - 无目标任务 - phase={phase_str}")
            return False

        if processed != total:
            logging.info(f"[DONE-GUARD] 跳过 - processed/total不匹配 - phase={phase_str}, processed={processed}, total={total}")
            print(f"[DONE-GUARD] ⏳ 未完成 - 进行中任务: {total - processed}")
            return False

        if open_jobs > 0:
            logging.info(f"[DONE-GUARD] 跳过 - 仍有开放任务 - phase={phase_str}, open_jobs={open_jobs}")
            print(f"[DONE-GUARD] ⏳ 未完成 - 开放任务: {open_jobs}")
            return False

        # 4. 条件满足，触发完成
        logging.info(f"[DONE-GUARD] 条件满足，触发阶段完成 - phase={phase_str}, processed={processed}, total={total}, open_jobs={open_jobs}")
        print(f"[DONE-GUARD] ✅ 条件满足 - phase={phase_str}, 处理完成: {processed}/{total}")

        # 5. 记录完成事件，防止重复
        self._done_emitted_cache.add(done_key)
        self.phase_generation_finished(phase_str, stats)
        return True

    def _normalize_phase(self, phase):
        """规范化相位值，确保不为unknown/None"""
        if phase is None:
            return getattr(self, '_current_phase', 'head') or 'head'
        if isinstance(phase, Phase):
            return phase.value
        if isinstance(phase, str) and phase in ['head', 'tail']:
            return phase
        # 默认返回当前相位或head
        return getattr(self, '_current_phase', 'head') or 'head'

    def _calculate_phase_statistics(self, phase_str):
        """计算指定阶段的统计信息"""
        stats = {
            'total': 0,
            'success': 0,
            'failed': 0,
            'waiting': 0,
            'generating': 0,
            'downloading': 0
        }

        if not hasattr(self, 'scene_data_list') or not self.scene_data_list:
            return stats

        for scene in self.scene_data_list:
            if phase_str == "head":
                status = scene.head_status
            elif phase_str == "tail":
                status = scene.tail_status
            else:
                continue

            stats['total'] += 1

            if status == "成功":
                stats['success'] += 1
            elif status == "失败":
                stats['failed'] += 1
            elif status == "等待中":
                stats['waiting'] += 1
            elif status == "生成中":
                stats['generating'] += 1
            elif status == "下载中":
                stats['downloading'] += 1

        return stats

    def _validate_statistics_consistency(self, stats):
        """验证统计数据一致性"""
        processed = stats.get('success', 0) + stats.get('failed', 0)
        reported_processed = stats.get('processed', processed)

        if processed != reported_processed:
            logging.error(f"[COUNT-ASSERT] 统计不一致: processed={reported_processed}, calculated={processed}, success={stats.get('success', 0)}, failed={stats.get('failed', 0)}")
            # 立即纠偏
            stats['processed'] = processed
            logging.info(f"[COUNT-ASSERT] 统计已纠偏: processed={processed}")
            return False
        return True

    def check_phase_generation_completion_by_state(self, phase):
        """基于行状态检查阶段生成是否完成（已废弃，使用守卫版本）"""
        # [STATE-COMPLETION] 基于状态的完成检查 - 转向守卫函数
        phase_str = self._normalize_phase(phase)
        logging.info(f"[STATE-COMPLETION] 转向守卫函数 - phase={phase_str}")
        self.check_phase_generation_completion_with_guard(phase, "legacy_state_check")

    def check_phase_generation_completion(self, phase):
        """P4阶段：检查阶段生成是否完成"""
        # 检查是否还有正在生成或等待中的任务
        active_tasks = [task for task in self.async_tasks if not task.done()]

        # 如果没有活跃任务，说明当前批次已完成
        if not active_tasks:
            self.phase_generation_finished(phase)

    def phase_generation_finished(self, phase, stats=None):
        """P4阶段：阶段生成完成 - 带统计数据的最终完成"""
        # [DONE] 阶段完成最终入口
        phase_str = self._normalize_phase(phase)
        phase_name = "首帧" if phase_str == "head" else "尾帧"

        logging.info(f"[DONE] === {phase_name}阶段生成完成 ===")
        print(f"[DONE] 🎯 {phase_name}阶段完成 - phase={phase_str}")

        if stats:
            success_count = stats.get('success', 0)
            failed_count = stats.get('failed', 0)
            total_count = stats.get('total', 0)
            logging.info(f"[DONE] 最终统计 - 成功: {success_count}, 失败: {failed_count}, 总计: {total_count}")
            print(f"[DONE] 📊 统计 - 成功: {success_count}, 失败: {failed_count}, 总计: {total_count}")

        # 清除运行标志
        setattr(self, f'_{phase_str}_generation_running', False)

        # 恢复按钮状态
        self._set_generation_buttons_enabled(phase_str, True)

        # 清除当前相位
        self._current_phase = None
        self._target_rows_snapshot = None

        # 计算性能统计
        if hasattr(self, 'generation_start_time'):
            total_time = time.time() - self.generation_start_time
            logging.info(f"[DONE] 总耗时: {total_time:.2f}秒")
            print(f"[DONE] ⏱️ 耗时: {total_time:.2f}秒")

        # 更新状态显示
        self.overall_progress_label.setText(f"🎉 {phase_name}生成完成！")

        # 播放完成提示音
        self.play_completion_sound()

        # 清理完成缓存（可选，根据需求决定是否清理）
        # self._done_emitted_cache.clear()

    def handle_progress(self, prompt, status, original_prompt):
        """处理进度更新"""
        # 添加信号接收日志 - 这个必须最先执行以确认函数被调用
        logging.info(f"[SIGNAL-RECEIVED] ⚡ handle_progress 接收到信号 - prompt={prompt[:50]}..., status={status}, original_prompt={original_prompt[:50]}...")
        logging.info(f"[SIGNAL-RECEIVED] ⚡ 完整参数 - prompt长度={len(prompt)}, original_prompt长度={len(original_prompt)}")

        # 线程安全检查 - 记录当前线程信息
        import threading
        current_thread = threading.current_thread()
        is_main_thread = current_thread == threading.main_thread()
        logging.info(f"[UI-THREAD-CHECK] handle_progress - thread={current_thread.name}, on_main_thread={is_main_thread}")

        # 如果不是主线程，需要小心处理 UI 操作
        if not is_main_thread:
            logging.warning(f"[UI-THREAD-WARN] handle_progress 在 {current_thread.name} 线程执行，可能导致 Qt 跨线程错误")
        else:
            logging.info(f"[UI-THREAD-OK] handle_progress 在主线程执行，安全")

        def update_ui():
            logging.info(f"[UI-UPDATE] 开始更新 UI - original_prompt={original_prompt[:50]}..., status={status}")
            logging.info(f"[UI-UPDATE] 表格数据行数: {len(self.prompt_table_data)}")

            # 找到对应的数据行
            found = False
            for i, data in enumerate(self.prompt_table_data):
                logging.info(f"[UI-UPDATE] 检查第 {i} 行 - data['prompt']={data['prompt'][:50]}..., original_prompt={original_prompt[:50]}..., 匹配: {data['prompt'] == original_prompt}")
                if data['prompt'] == original_prompt:
                    logging.info(f"[UI-UPDATE] 找到匹配的数据行，当前状态: {data.get('status', '未知')}")
                    if "重试" in status:
                        data['status'] = status
                        logging.info(f"[UI-UPDATE] 更新状态为: {status}")
                    else:
                        data['status'] = '生成中'
                        logging.info(f"[UI-UPDATE] 更新状态为: 生成中")
                    found = True
                    break

            if not found:
                logging.warning(f"[UI-UPDATE] 未找到匹配的提示词: {original_prompt[:50]}...")
                logging.info(f"[UI-UPDATE] 当前表格数据中的提示词: {[d['prompt'][:50] for d in self.prompt_table_data]}")

            # 刷新表格显示
            logging.info(f"[UI-UPDATE] 刷新表格显示")
            self.refresh_prompt_table()
            logging.info(f"[UI-UPDATE] UI 更新完成")

        # 确保 UI 更新在主线程执行
        logging.info(f"[INVOKE] 调用 invoke_on_main_thread - from thread={current_thread.name}")
        self.invoke_on_main_thread(update_ui)
        logging.info(f"[INVOKE] invoke_on_main_thread 调用完成")
    
    def handle_success(self, prompt, image_url, number, index, original_prompt):
        """处理成功"""
        # 添加信号接收日志
        logging.info(f"[SIGNAL-RECEIVED] handle_success 接收到信号 - prompt={prompt[:50]}..., image_url={image_url[:50]}..., number={number}")

        # 线程安全检查 - 记录当前线程信息
        import threading
        current_thread = threading.current_thread()
        is_main_thread = current_thread == threading.main_thread()
        logging.info(f"[UI-THREAD-CHECK] handle_success - thread={current_thread.name}, on_main_thread={is_main_thread}")

        # 如果不是主线程，需要小心处理 UI 操作
        if not is_main_thread:
            logging.warning(f"[UI-THREAD-WARN] handle_success 在 {current_thread.name} 线程执行，可能导致 Qt 跨线程错误")

        def update_ui():
            # 找到对应的数据行并更新为下载中状态
            actual_number = number  # 默认使用传入的编号
            found = False
            for data in self.prompt_table_data:
                if data['prompt'] == original_prompt:
                    data['status'] = '下载中'
                    data['image_url'] = image_url
                    data['error_msg'] = ''
                    actual_number = data['number']  # 使用表格中的编号
                    found = True
                    break

            # 同时更新对应的场景数据
            if found:
                for scene in self.scene_data_list:
                    if scene.head_prompt == original_prompt:
                        scene.head_status = '下载中'
                        scene.head_image = image_url
                        scene.error_msg = ''
                        break

            # 存储图片信息
            self.generated_images[prompt] = image_url

            # 刷新表格显示（显示下载中状态）
            self.refresh_prompt_table()

            # 自动保存图片（异步下载）
            if self.save_path:
                # [DOWNLOAD-FIX] 使用后台事件循环调度下载任务
                self._schedule_download_with_callback(image_url, actual_number, original_prompt, "head")
            else:
                # 如果没有保存路径，直接设为成功
                self.mark_download_complete(original_prompt)

            # 动态计算当前任务状态
            self.update_generation_progress()

            # 检查是否当前批次全部完成
            self.check_generation_completion()

        # 确保 UI 更新在主线程执行
        self.invoke_on_main_thread(update_ui)
    
    def get_unique_filename(self, number, phase, save_path):
        """生成符合命名规范的文件名"""
        import time
        timestamp = int(time.time() * 1000)  # 毫秒级时间戳

        if phase == "head":
            filename = f"{number}_head_{timestamp}.png"
        else:  # tail
            filename = f"{number}_tail_{timestamp}.png"

        # 检查文件是否存在，如果存在则添加序号
        base_path = os.path.join(save_path, filename)
        if not os.path.exists(base_path):
            return filename

        # 文件已存在，添加序号
        counter = 1
        while True:
            name_parts = filename.split('_')
            name_parts[-1] = f"{counter}.png"
            new_filename = '_'.join(name_parts)
            new_path = os.path.join(save_path, new_filename)
            if not os.path.exists(new_path):
                return new_filename
            counter += 1
    
    async def download_image_async(self, image_url, number, original_prompt, phase="head"):
        """异步下载图片到本地 - 支持新的命名规范"""
        try:
            # 确保保存目录存在
            os.makedirs(self.save_path, exist_ok=True)
            logging.info(f"[DL-SAVE] 确保保存目录存在: {self.save_path}")
            print(f"[DL-SAVE] 保存目录: {self.save_path}")

            # 生成符合规范的文件名
            filename = self.get_unique_filename(number, phase, self.save_path)
            file_path = os.path.join(self.save_path, filename)
            logging.info(f"[DL-SAVE] 生成文件路径: {file_path}")
            print(f"[DL-SAVE] 文件路径: {file_path}")

            # 检查是否为base64数据URL
            if image_url.startswith('data:image'):
                # 处理base64数据URL
                import re
                base64_pattern = r"data:image/(\w+);base64,(.+)"
                match = re.match(base64_pattern, image_url)
                if match:
                    mime_type = match.group(1)
                    base64_data = match.group(2)
                    try:
                        # 解码base64数据
                        image_data = base64.b64decode(base64_data)
                        # 写入文件
                        with open(file_path, 'wb') as f:
                            f.write(image_data)
                        logging.info(f"[DOWNLOAD] Base64图像保存成功: {filename} phase={phase}")
                        # [PATH-FIX] 返回绝对路径而不是文件名
                        absolute_path = os.path.abspath(file_path)
                        logging.info(f"[DL-SAVE] Base64图像绝对路径: {absolute_path}")
                        return absolute_path
                    except Exception as e:
                        logging.error(f"Base64图像处理失败: {e}")
                        # 抛出异常，让调用者处理
                        raise Exception(f"Base64处理失败: {str(e)}")
                else:
                    logging.error(f"无效的Base64数据URL格式: {image_url[:50]}...")
                    # 抛出异常，让调用者处理
                    raise Exception("无效的Base64格式")

            # 使用aiohttp异步下载图片（原有逻辑，针对普通URL）
            ssl_context = setup_ssl_context()
            connector = aiohttp.TCPConnector(ssl=ssl_context)
            timeout = aiohttp.ClientTimeout(total=300)  # 5分钟超时

            async with aiohttp.ClientSession(timeout=timeout, connector=connector, trust_env=True) as session:
                async with session.get(image_url) as response:
                    if response.status == 200:
                        # 使用aiofiles异步写入文件
                        import aiofiles
                        async with aiofiles.open(file_path, 'wb') as f:
                            async for chunk in response.content.iter_chunked(8192):
                                await f.write(chunk)

                        logging.info(f"[DOWNLOAD] 图片下载成功: {filename} phase={phase}")
                        # [PATH-FIX] 返回绝对路径而不是文件名
                        absolute_path = os.path.abspath(file_path)
                        logging.info(f"[DL-SAVE] 图片下载绝对路径: {absolute_path}")
                        return absolute_path
                    else:
                        logging.error(f"图片下载失败 - HTTP {response.status}: {image_url}")
                        raise Exception(f"HTTP {response.status}: 下载失败")

        except Exception as e:
            error_msg = f"保存图片失败: {str(e)}"
            logging.error(error_msg)
            # 抛出异常，让调用者处理
            raise Exception(error_msg)
    
    def find_actual_image_file(self, image_number, save_path):
        """查找实际的图片文件名"""
        import os
        
        # 只查找基础文件名
        base_filename = f"{image_number}.png"
        base_file_path = os.path.join(save_path, base_filename)
        
        # 检查基础文件名是否存在
        if os.path.exists(base_file_path):
            return base_filename
        
        return None
    

    def mark_download_complete(self, original_prompt, actual_filename=None):
        """标记下载完成"""
        # 线程安全检查 - 确保在主线程执行
        current_thread = threading.current_thread()
        is_main_thread = current_thread == threading.main_thread()

        if not is_main_thread:
            logging.error(f"[UI-THREAD-ERROR] mark_download_complete 在 {current_thread.name} 线程执行，可能导致 Qt 跨线程错误")
            # 使用 invoke_on_main_thread 确保在主线程执行，避免递归
            self.invoke_on_main_thread(lambda: self._mark_download_complete_impl(original_prompt, actual_filename))
            return

        # 直接执行实现
        self._mark_download_complete_impl(original_prompt, actual_filename)

    def _mark_download_complete_impl(self, original_prompt, actual_filename=None):
        """标记下载完成的实际实现"""

        logging.info(f"mark_download_complete被调用，参数: {original_prompt}, 实际文件名: {actual_filename}")
        found = False
        for data in self.prompt_table_data:
            if data['prompt'] == original_prompt:
                logging.info(f"找到匹配的提示词，更新状态为成功")
                data['status'] = '成功'
                # 保存实际文件名用于缩略图加载
                if actual_filename:
                    data['actual_filename'] = actual_filename
                found = True
                break
        if not found:
            logging.warning(f"未找到匹配的提示词: {original_prompt}")
            logging.info(f"当前表格中的提示词: {[data['prompt'] for data in self.prompt_table_data]}")
        self.refresh_prompt_table()
        # [DOWNLOAD-FIX] 禁止使用done/total参数，统一基于scene_data_list自动计算
        if hasattr(self, 'prompt_table_data'):
            phase = getattr(self, '_current_phase', None)
            self.update_generation_progress(phase=phase)
        self.check_generation_completion()
    
    def mark_download_failed(self, original_prompt, error_msg):
        """标记下载失败"""
        for data in self.prompt_table_data:
            if data['prompt'] == original_prompt:
                data['status'] = '失败'
                data['error_msg'] = f"下载失败: {error_msg}"
                break
        self.refresh_prompt_table()
        # [DOWNLOAD-FIX] 禁止使用done/total参数，统一基于scene_data_list自动计算
        if hasattr(self, 'prompt_table_data'):
            phase = getattr(self, '_current_phase', None)
            self.update_generation_progress(phase=phase)
        self.check_generation_completion()
    
    def refresh_thumbnail_for_number(self, number):
        """刷新指定编号的缩略图显示"""
        for row, data in enumerate(self.prompt_table_data):
            if data['number'] == number and data['status'] == '成功':
                self.load_and_set_thumbnail(row, number)
                break
    

    
    def refresh_table_after_download(self, number):
        """图片下载完成后刷新表格显示"""
        logging.info(f"开始刷新编号 {number} 的表格显示")
        
        # 找到对应的行并刷新整行
        for row, data in enumerate(self.prompt_table_data):
            if str(data['number']) == str(number):
                logging.info(f"找到对应行 {row}，状态: {data['status']}")
                if data['status'] == '成功':
                    # 刷新图片显示
                    self.update_image_display(row, data)
                break
    
    def handle_error(self, prompt, error, index, original_prompt):
        """处理错误"""
        # 添加信号接收日志
        logging.info(f"[SIGNAL-RECEIVED] handle_error 接收到信号 - prompt={prompt[:50]}..., error={error[:50]}...")

        # 线程安全检查 - 记录当前线程信息
        import threading
        current_thread = threading.current_thread()
        is_main_thread = current_thread == threading.main_thread()
        logging.info(f"[UI-THREAD-CHECK] handle_error - thread={current_thread.name}, on_main_thread={is_main_thread}")

        # 如果不是主线程，需要小心处理 UI 操作
        if not is_main_thread:
            logging.warning(f"[UI-THREAD-WARN] handle_error 在 {current_thread.name} 线程执行，可能导致 Qt 跨线程错误")

        def update_ui():
            # 找到对应的数据行并更新
            for data in self.prompt_table_data:
                if data['prompt'] == original_prompt:
                    data['status'] = '失败'
                    data['image_url'] = ''
                    data['error_msg'] = error
                    break

            # 同时更新对应的场景数据
            for scene in self.scene_data_list:
                if scene.head_prompt == original_prompt:
                    scene.head_status = '失败'
                    scene.head_image = ''
                    scene.error_msg = error
                    break

            # 刷新表格显示
            self.refresh_prompt_table()

            # 动态计算当前任务状态
            self.update_generation_progress()

            # 检查是否当前批次全部完成
            self.check_generation_completion()

        # 确保 UI 更新在主线程执行
        self.invoke_on_main_thread(update_ui)
    
    def apply_row_state(self, row: int, phase: Phase, new_state: GenerationState, cause: str = "", meta: dict = None) -> bool:
        """
        统一状态网关函数 - 所有行状态更新必须经过此入口

        Args:
            row: 行号
            phase: 阶段(head/tail)
            new_state: 目标状态
            cause: 状态变更原因
            meta: 附加元数据

        Returns:
            bool: 状态变更是否成功
        """
        # [STATE-APPLY] 状态网关入口审计
        current_thread = threading.current_thread()
        logging.info(f"[STATE-APPLY] row={row}, phase={phase.value}, from=>to=?, cause={cause}, thread={current_thread.name}")

        # 参数验证
        if not (0 <= row < len(self.scene_data_list)):
            logging.error(f"[STATE-APPLY] 无效行号: row={row}, total_rows={len(self.scene_data_list)}")
            return False

        scene = self.scene_data_list[row]

        # 获取当前状态
        current_state_text = scene.head_status if phase == Phase.HEAD else scene.tail_status
        current_state = get_state_from_text(current_state_text)

        if current_state is None:
            logging.error(f"[STATE-APPLY] 无法解析当前状态: {current_state_text}")
            return False

        # 幂等检查 - 重复状态直接返回
        if current_state == new_state:
            logging.info(f"[STATE-DEDUPE] 重复状态写入被忽略: row={row}, phase={phase.value}, state={new_state.value}")
            return True

        # 合法性检查
        if not is_valid_transition(current_state, new_state):
            logging.warning(f"[STATE-ILLEGAL] 非法状态转移被拒绝: row={row}, phase={phase.value}, from={current_state.value}, to={new_state.value}")
            return False

        # 执行状态更新
        new_state_text = get_text_from_state(new_state)
        if phase == Phase.HEAD:
            scene.head_status = new_state_text
        else:
            scene.tail_status = new_state_text

        # 记录完整状态变更（带因果标注）
        logging.info(f"[STATE-APPLIED] 状态更新成功: row={row}, phase={phase.value}, {current_state.value}->{new_state.value}, cause={cause}, meta_keys={list(meta.keys()) if meta else 'none'}")
        print(f"[STATE-APPLIED] ✅ 状态转移 - row={row}, phase={phase.value}, {current_state.value}->{new_state.value}, cause={cause}")

        # 注意：计数器现在只在下载完成时更新，不在状态转移时更新
        # 这样可以确保计数只反映最终态（下载成功/失败）

        # 触发UI更新 - 通过主线程
        self.invoke_on_main_thread(lambda: self._refresh_row_after_state_change(row, phase, new_state))

        # 更新顶部统计（使用规范化相位和因果标注）
        phase_normalized = self._normalize_phase(phase)
        self.invoke_on_main_thread(lambda: self._update_overall_statistics(phase_normalized, reason=f"state_change_{cause}"))

        return True

    def _refresh_row_after_state_change(self, row: int, phase: Phase, new_state: GenerationState):
        """状态变更后的单行刷新"""
        # [ROW-PAINT] 单行刷新审计
        current_thread = threading.current_thread()
        logging.info(f"[ROW-PAINT] row={row}, phase={phase.value}, state={new_state.value}, thread={current_thread.name}")

        if 0 <= row < self.prompt_table.rowCount():
            # 更新状态列显示
            status_item = self.prompt_table.item(row, 4)  # 状态列
            if status_item:
                # 状态展示逻辑：失败 > 生成中/下载中 > 成功 > 等待中
                display_status = self._get_display_status_for_row(row)
                status_item.setText(display_status)
                self.update_status_style(status_item, display_status)

            # 更新对应相位的图片列
            if new_state in [GenerationState.SUCCESS, GenerationState.FAILED]:
                self._refresh_image_cell(row, phase)

            logging.info(f"[ROW-PAINT] 单行刷新完成: row={row}")
        else:
            logging.error(f"[ROW-PAINT] 无效行号: row={row}")

    def _get_display_status_for_row(self, row: int) -> str:
        """获取行的展示状态（考虑双相位优先级）"""
        if not (0 <= row < len(self.scene_data_list)):
            return "等待中"

        scene = self.scene_data_list[row]
        head_state = get_state_from_text(scene.head_status) or GenerationState.WAITING
        tail_state = get_state_from_text(scene.tail_status) or GenerationState.WAITING

        # 优先级：失败 > 生成中/下载中 > 成功 > 等待中
        if head_state == GenerationState.FAILED or tail_state == GenerationState.FAILED:
            return GenerationState.FAILED.value
        elif head_state in [GenerationState.GENERATING, GenerationState.DOWNLOADING] or tail_state in [GenerationState.GENERATING, GenerationState.DOWNLOADING]:
            # 如果任一相位在进行中，显示"进行中"
            return "进行中"
        elif head_state == GenerationState.SUCCESS and tail_state == GenerationState.SUCCESS:
            return GenerationState.SUCCESS.value
        else:
            return GenerationState.WAITING.value

    def _update_overall_statistics(self, phase: Phase, reason: str = "unknown"):
        """基于BatchLifecycleController更新顶部统计 - 带因果标注"""
        # [PROGRESS] 顶部统计更新审计 - 从控制器读取数据
        phase_normalized = self._normalize_phase(phase)

        logging.info(f"[PROGRESS] 更新顶部统计 - phase={phase_normalized}, reason={reason}")

        # 从BatchLifecycleController获取统计数据
        batch_stats = self.batch_controller.get_batch_stats()

        if batch_stats['is_generating']:
            # 使用控制器统计数据
            processed = batch_stats['processed']
            total = batch_stats['total']
            success = batch_stats['success']
            failed = batch_stats['failed']
            open_jobs = batch_stats['open_jobs']

            if total > 0:
                progress_text = f"已处理: {processed}/{total} | 成功: {success} | 失败: {failed} | 开放任务: {open_jobs}"
                progress_value = int((processed / total) * 100) if total > 0 else 0
            else:
                progress_text = "就绪"
                progress_value = 0

            logging.info(f"[PROGRESS] 使用控制器统计 - phase={phase_normalized}, processed={processed}, total={total}, success={success}, failed={failed}, open_jobs={open_jobs}, reason={reason}")
            print(f"[PROGRESS] 📈 进度更新(控制器) - phase={phase_normalized}, {processed}/{total}, 成功:{success}, 失败:{failed}, 开放:{open_jobs}, reason={reason}")
        else:
            # 回退到基于scene_data_list的统计
            stats = self._calculate_generation_statistics()
            processed = stats['success'] + stats['failed']
            total = stats['total']

            if total > 0:
                progress_text = f"已处理: {processed}/{total} | 成功: {stats['success']} | 失败: {stats['failed']} | 等待: {stats['waiting']} | 生成: {stats['generating']} | 下载: {stats['downloading']}"
                progress_value = int((processed / total) * 100)
            else:
                progress_text = "就绪"
                progress_value = 0

            logging.info(f"[PROGRESS] 回退到场景统计 - phase={phase_normalized}, done={processed}, total={total}, success={stats['success']}, failed={stats['failed']}, reason={reason}")
            print(f"[PROGRESS] 📈 进度更新(回退) - phase={phase_normalized}, {processed}/{total}, 成功:{stats['success']}, 失败:{stats['failed']}, reason={reason}")

        # 更新UI
        self.ui_invoker.update_overall_progress_signal.emit(progress_text, progress_value, 100)

    def _refresh_image_cell(self, row: int, phase: Phase):
        """刷新指定行的图片单元格"""
        if 0 <= row < self.prompt_table.rowCount():
            # 根据阶段确定图片列号
            image_col = 5 if phase == Phase.HEAD else 6  # 5:首帧图片, 6:尾帧图片

            scene = self.scene_data_list[row]
            image_url = scene.head_image if phase == Phase.HEAD else scene.tail_image

            if image_url:
                # 创建或更新图片项
                image_item = QTableWidgetItem()
                image_item.setData(Qt.ItemDataRole.UserRole, image_url)
                image_item.setText("查看图片")
                self.prompt_table.setItem(row, image_col, image_item)

    def _calculate_generation_statistics(self) -> dict:
        """计算生成统计 - 基于内存数据源"""
        stats = {
            'total': len(self.scene_data_list),
            'waiting': 0,
            'generating': 0,
            'downloading': 0,
            'success': 0,
            'failed': 0
        }

        for scene in self.scene_data_list:
            # 统计首帧状态
            head_state = get_state_from_text(scene.head_status) or GenerationState.WAITING
            if head_state == GenerationState.WAITING:
                stats['waiting'] += 1
            elif head_state == GenerationState.GENERATING:
                stats['generating'] += 1
            elif head_state == GenerationState.DOWNLOADING:
                stats['downloading'] += 1
            elif head_state == GenerationState.SUCCESS:
                stats['success'] += 1
            elif head_state == GenerationState.FAILED:
                stats['failed'] += 1

            # 统计尾帧状态
            tail_state = get_state_from_text(scene.tail_status) or GenerationState.WAITING
            if tail_state == GenerationState.WAITING:
                stats['waiting'] += 1
            elif tail_state == GenerationState.GENERATING:
                stats['generating'] += 1
            elif tail_state == GenerationState.DOWNLOADING:
                stats['downloading'] += 1
            elif tail_state == GenerationState.SUCCESS:
                stats['success'] += 1
            elif tail_state == GenerationState.FAILED:
                stats['failed'] += 1

        return stats

    def update_generation_progress(self, done=None, total=None, phase=None):
        """更新生成进度 - 支持参数透传（已废弃，仅保留兼容性）"""
        # [PROGRESS-ENTER] 进度函数入口标准化 - 兼容性保留
        current_thread = threading.current_thread()
        print(f"[PROGRESS-COMPAT] update_generation_progress 兼容性调用 - thread={current_thread.name}, phase={phase}")

        # 统一走新的统计计算
        normalized_phase = self._normalize_phase(phase) if phase else 'head'
        if phase:
            self._update_overall_statistics(Phase(normalized_phase) if isinstance(normalized_phase, str) else normalized_phase)

        # 线程安全检查 - 确保在主线程执行
        if current_thread != threading.main_thread():
            print(f"[TRACE] not in main thread, redirecting via ui_invoker, thread={current_thread.name}")
            # 通过UI桥接器调用，确保参数传递
            self.ui_invoker.update_progress_signal.emit(done or 0, total or 0, normalized_phase)
            return

        # 如果参数不完整，自动计算
        if done is None or total is None:
            print(f"[TRACE] calculating stats automatically, total_scenes={len(self.scene_data_list)}")
            # [DATA-SOURCE] 数据源一致性检查
            print(f"[DATA-SOURCE] 使用数据结构: scene_data_list (长度={len(self.scene_data_list)})")
            # 使用场景数据计算状态 - 使用与paint_row相同的逻辑
            waiting_count = 0
            generating_count = 0
            success_count = 0
            failed_count = 0

            for scene in self.scene_data_list:
                overall_status = self._get_overall_status(scene)  # 不使用phase参数以避免偏见
                if overall_status == "等待中":
                    waiting_count += 1
                elif overall_status in ["生成中", "下载中"] or "重试" in overall_status:
                    generating_count += 1
                elif overall_status == "成功":
                    success_count += 1
                elif overall_status == "失败":
                    failed_count += 1

            total = len(self.scene_data_list)
            done = success_count + failed_count

            # [PROGRESS-AUDIT] 进度统计详细审计
            print(f"[PROGRESS-AUDIT] === 进度统计计算结果 ===")
            print(f"[PROGRESS-AUDIT] 数据源: scene_data_list (长度={len(self.scene_data_list)})")
            print(f"[PROGRESS-AUDIT] 详细统计: 等待={waiting_count}, 生成中={generating_count}, 成功={success_count}, 失败={failed_count}")
            print(f"[PROGRESS-AUDIT] 总计: total={total}, 完成={done}, 未完成={total-done}")
            print(f"[PROGRESS-AUDIT] 完成率: {done}/{total} = {done/total*100:.1f}%")
            print(f"[PROGRESS-AUDIT] 阶段: phase={normalized_phase}")

            print(f"[DATA-SOURCE] 计算状态: 等待={waiting_count}, 生成中={generating_count}, 成功={success_count}, 失败={failed_count}, 总计={total}, 完成={done}")
            print(f"[TRACE] calculated stats: waiting={waiting_count}, generating={generating_count}, success={success_count}, failed={failed_count}, total={total}, done={done}")
        else:
            # 使用传入的参数计算状态
            print(f"[TRACE] using provided params: done={done}, total={total}")
            # 仍然需要计算各种状态的数量用于显示
            success_count = 0
            failed_count = 0
            generating_count = 0
            waiting_count = 0

            for scene in self.scene_data_list:
                overall_status = self._get_overall_status(scene)  # 不使用phase参数以避免偏见
                if overall_status == "成功":
                    success_count += 1
                elif overall_status == "失败":
                    failed_count += 1
                elif overall_status in ["生成中", "下载中"] or "重试" in overall_status:
                    generating_count += 1
                elif overall_status == "等待中":
                    waiting_count += 1

            print(f"[TRACE] calculated from params: success={success_count}, failed={failed_count}, generating={generating_count}, waiting={waiting_count}")

        # 更新进度条
        if total > 0:
            self.overall_progress_bar.setMaximum(total)
            self.overall_progress_bar.setValue(done)

            # 更新进度标签
            phase_info = f" [{normalized_phase}]" if normalized_phase else ""
            if generating_count > 0:
                label_text = f"进行中: 等待{waiting_count}个 | 生成中{generating_count}个 | 已完成{done}个 | 失败{failed_count}个{phase_info}"
                print(f"[TRACE] setting progress label: {label_text}")
                self.overall_progress_label.setText(label_text)
            else:
                label_text = f"已处理 {done}/{total} 个任务 | 成功{success_count}个 | 失败{failed_count}个{phase_info}"
                print(f"[TRACE] setting progress label: {label_text}")
                self.overall_progress_label.setText(label_text)

        logging.info(f"[PROGRESS] phase={normalized_phase} done={done}/{total} success={success_count} failed={failed_count}")

        # [PROGRESS-RESULT] 最终结果显示与审计
        if total > 0:
            print(f"[PROGRESS-RESULT] === 最终进度显示 ===")
            print(f"[PROGRESS-RESULT] 显示文本: {label_text}")
            print(f"[PROGRESS-RESULT] 详细统计: 已处理={done}/{total}, 成功={success_count}, 失败={failed_count}, 等待={waiting_count}, 生成中={generating_count}")
            print(f"[PROGRESS-RESULT] 完成率: {done/total*100:.1f}%")
            print(f"[PROGRESS-RESULT] 阶段: phase={normalized_phase}")
            print(f"[PROGRESS-RESULT] === 最终进度显示完成 ===")

        # [PROGRESS-AUDIT] 进度统计完成审计
        print(f"[PROGRESS-AUDIT] === 进度统计完成 ===")
        print(f"[PROGRESS-AUDIT] 最终状态: 已处理 {done}/{total} | 成功{success_count} | 失败{failed_count} | 等待{waiting_count} | 生成中{generating_count} | phase={normalized_phase}")
    
    def check_generation_completion(self):
        """检查生成是否完成"""
        # 检查是否还有正在生成或等待中的任务
        active_tasks = [data for data in self.prompt_table_data 
                       if data.get('status', '等待中') in ['等待中', '生成中', '下载中'] or '重试' in data.get('status', '')]
        
        # 如果没有活跃任务，说明当前批次已完成
        if not active_tasks:
            # 检查是否有任何新按钮处于禁用状态（说明有生成任务在进行）
            if (not self.generate_all_head_button.isEnabled() or
                not self.generate_selected_head_button.isEnabled() or
                not self.generate_all_tail_button.isEnabled() or
                not self.generate_selected_tail_button.isEnabled()):
                self.generation_finished()
    
    def generation_finished(self):
        """生成完成 - 更新为仅处理新按钮"""
        # 恢复所有新按钮状态
        self.generate_all_head_button.setEnabled(True)
        self.generate_all_head_button.setText("🎯 生成全部首帧")
        self.generate_selected_head_button.setEnabled(True)
        self.generate_selected_head_button.setText("🎯 生成选中首帧")
        self.generate_all_tail_button.setEnabled(True)
        self.generate_all_tail_button.setText("🎬 生成全部尾帧")
        self.generate_selected_tail_button.setEnabled(True)
        self.generate_selected_tail_button.setText("🎬 生成选中尾帧")
        
        # 计算性能统计
        if hasattr(self, 'generation_start_time'):
            total_time = time.time() - self.generation_start_time
            avg_time = total_time / max(self.completed_images, 1)
            
            # 记录异步性能日志
            logging.info(f"=== 异步生成完成 ===")
            logging.info(f"总耗时: {total_time:.2f}秒")
            logging.info(f"平均每张: {avg_time:.2f}秒")
            logging.info(f"并发任务数: {self.max_concurrent_tasks}")
            logging.info(f"理论加速比: {min(self.total_images, self.max_concurrent_tasks)}x")
        
        # 统计结果
        success_count = len([data for data in self.prompt_table_data if data['status'] == '成功'])
        failed_count = self.total_images - success_count
        
        # 更新状态显示
        self.overall_progress_label.setText(f"🎉 生成完成！成功: {success_count} 张，失败: {failed_count} 张")
        
        # 播放完成提示音
        self.play_completion_sound()
    
    def check_default_config(self):
        """检查并创建默认配置文件"""
        config_path = APP_PATH / 'config.json'
        if not config_path.exists():
            default_config = {
                'api_key': '',
                'api_platform': '云雾',
                'thread_count': 5,
                'retry_count': 3,
                'save_path': '',
                'image_ratio': '3:2',
                'current_model': 'sora_image',  # 新增：默认模型
                'style_library': {
                    '超写实风格': {
                        'name': '超写实风格',
                        'content': '极致的超写实主义照片风格，画面呈现出顶级数码单反相机（如佳能EOS R5）搭配高质量定焦镜头（如85mm f/1.2）的拍摄效果。明亮、均匀，光影过渡微妙且真实，无明显阴影。绝对真实的全彩照片，无任何色彩滤镜。色彩如同在D65标准光源环境下拍摄，白平衡极其精准，所见即所得。色彩干净通透，类似于现代商业广告摄影风格。严禁任何形式的棕褐色调、复古滤镜或暖黄色偏色。画面高度细腻，细节极其丰富，达到8K分辨率的视觉效果。追求极致的清晰度和纹理表现，所有物体的材质质感都应逼真呈现，无噪点，无失真。',
                        'category': '摄影风格',
                        'created_time': '2024-01-01 12:00:00',
                        'usage_count': 0
                    },
                    '动漫风格': {
                        'name': '动漫风格',
                        'content': '二次元动漫风格，色彩鲜艳饱满，线条清晰，具有典型的日式动漫美学特征。人物造型精致，表情生动，背景细腻。',
                        'category': '插画风格',
                        'created_time': '2024-01-01 12:01:00',
                        'usage_count': 0
                    },
                    '油画风格': {
                        'name': '油画风格',
                        'content': '经典油画艺术风格，笔触丰富，色彩层次分明，具有厚重的质感和艺术气息。光影效果自然，构图典雅。',
                        'category': '艺术风格',
                        'created_time': '2024-01-01 12:02:00',
                        'usage_count': 0
                    }
                },
                'current_style': '',
                'custom_style_content': '',
                'window_geometry': {
                    'width': 1200,
                    'height': 800,
                    'x': 100,
                    'y': 100
                },
                'category_links': {},
                'key_library': {},
                'current_key_name': ''
            }
            with open(config_path, 'w', encoding='utf-8') as f:
                json.dump(default_config, f, indent=2, ensure_ascii=False)
    
    def load_config(self):
        """加载配置"""
        try:
            config_path = APP_PATH / 'config.json'
            with open(config_path, 'r', encoding='utf-8') as f:
                config = json.load(f)
                self.api_key = config.get('api_key', '')
                self.api_platform = config.get('api_platform', '云雾')
                self.thread_count = config.get('thread_count', 5)
                self.retry_count = config.get('retry_count', 3)
                self.save_path = config.get('save_path', '')
                self.image_ratio = config.get('image_ratio', '3:2')
                self.current_model = config.get('current_model', 'sora_image')  # 新增：加载当前模型
                
                # 加载风格库
                self.style_library = config.get('style_library', {})
                self.current_style = config.get('current_style', '')
                self.custom_style_content = config.get('custom_style_content', '')
                
                # 加载图片分类链接
                self.category_links = config.get('category_links', {})
                
                # 加载密钥库
                self.key_library = config.get('key_library', {})
                self.current_key_name = config.get('current_key_name', '')
                
                # 恢复窗口大小和位置
                window_geometry = config.get('window_geometry', {})
                if window_geometry:
                    width = window_geometry.get('width', 1200)
                    height = window_geometry.get('height', 800)
                    x = window_geometry.get('x', 100)
                    y = window_geometry.get('y', 100)
                    
                    self.resize(width, height)
                    self.move(x, y)
                
                # 刷新界面显示
                self.refresh_ui_after_settings()

        except FileNotFoundError:
            # 即使没有配置文件，也要刷新UI
            self.refresh_ui_after_settings()
        except Exception as e:
            # 即使配置加载失败，也要刷新UI
            self.refresh_ui_after_settings()
    
    def save_config(self):
        """保存配置"""
        if not self._init_done:
            return
        try:
            config = {
                'api_key': self.api_key,
                'api_platform': self.api_platform,
                'thread_count': self.thread_count,
                'retry_count': self.retry_count,
                'save_path': self.save_path,
                'image_ratio': self.image_ratio,
                'current_model': self.current_model,  # 新增：保存当前模型
                'style_library': self.style_library,
                'current_style': self.current_style,
                'custom_style_content': self.custom_style_content,
                'window_geometry': {
                    'width': self.width(),
                    'height': self.height(),
                    'x': self.x(),
                    'y': self.y()
                },
                'category_links': self.category_links,
                'key_library': self.key_library,
                'current_key_name': self.current_key_name
            }
            config_path = APP_PATH / 'config.json'
            with open(config_path, 'w', encoding='utf-8') as f:
                json.dump(config, f, indent=2, ensure_ascii=False)
                f.flush()
                os.fsync(f.fileno())
        except Exception as e:
            pass
    
    def play_completion_sound(self):
        """播放任务完成提示音"""
        try:
            if winsound:
                # Windows系统：播放系统完成提示音
                winsound.PlaySound("SystemAsterisk", winsound.SND_ALIAS | winsound.SND_ASYNC)
            elif subprocess:
                # 跨平台方案
                if sys.platform.startswith('darwin'):  # macOS
                    subprocess.run(['afplay', '/System/Library/Sounds/Glass.aiff'], check=False)
                elif sys.platform.startswith('linux'):  # Linux
                    subprocess.run(['aplay', '/usr/share/sounds/alsa/Front_Right.wav'], check=False)
        except Exception as e:
            # 如果播放声音失败，忽略错误
            pass
    def on_open_find_replace_dialog(self):
        """打开查找替换对话框"""
        dialog = FindReplaceDialog(self)
        dialog.exec()

    def on_undo_last_replace(self):
        """撤销最后一次替换操作"""
        if not hasattr(self, 'replace_undo_stack') or not self.replace_undo_stack:
            QMessageBox.information(self, "提示", "没有可撤销的替换操作")
            return

        # 获取最后一次操作
        last_operation = self.replace_undo_stack.pop()

        try:
            # 如果是批量操作（列表），撤销整个批次
            if isinstance(last_operation, list):
                for operation in reversed(last_operation):
                    self._undo_single_replace(operation)
                QMessageBox.information(self, "提示", f"已撤销 {len(last_operation)} 个替换操作")
            else:
                # 单个操作
                self._undo_single_replace(last_operation)
                QMessageBox.information(self, "提示", "已撤销替换操作")
        except Exception as e:
            QMessageBox.warning(self, "错误", f"撤销操作失败: {str(e)}")

        # 刷新表格显示
        self.refresh_prompt_table()

    def _undo_single_replace(self, operation):
        """撤销单个替换操作"""
        row = operation['row']
        col = operation['col']
        old_text = operation['old_text']

        # 恢复原始文本
        item = self.prompt_table.item(row, col)
        if item:
            item.setText(old_text)

    def on_insert_row_below(self):
        """在当前选中行下方插入新行"""
        current_row = self.prompt_table.currentRow()
        if current_row < 0:
            QMessageBox.warning(self, "提示", "请先选择要插入位置的行")
            return

        # 获取新分镜号
        new_number = str(self._get_next_number())

        # 创建新场景数据
        new_scene = SceneData(new_number)

        # 在数据列表中插入新场景
        self.scene_data_list.insert(current_row + 1, new_scene)

        # 刷新整个表格
        self.refresh_prompt_table()

        # 选中新建的行
        self.prompt_table.setCurrentCell(current_row + 1, 0)

        # 滚动到新行
        self.prompt_table.scrollToItem(self.prompt_table.item(current_row + 1, 0), QAbstractItemView.ScrollHint.PositionAtCenter)

        QMessageBox.information(self, "提示", f"已在第 {current_row + 2} 行插入新分镜")

    def on_image_cell_clicked(self, row, column):
        """图片单元格点击事件 - 显示图片预览"""
        if column not in [5, 6]:  # 不是图片列
            return

        # 检查是否有保存路径
        if not self.save_path:
            QMessageBox.information(self, "提示", "请先设置图片保存路径")
            return

        # 获取场景数据
        if row < 0 or row >= len(self.scene_data_list):
            return

        scene = self.scene_data_list[row]

        # 根据列号确定是首帧还是尾帧
        is_head_frame = (column == 5)
        image_status = scene.head_status if is_head_frame else scene.tail_status
        image_path = scene.head_image if is_head_frame else scene.tail_image
        frame_name = "首帧" if is_head_frame else "尾帧"

        # 检查图片状态
        if image_status != '成功' or not image_path:
            QMessageBox.information(self, "提示", f"{frame_name}图片尚未生成")
            return

        # 显示图片预览
        self.show_image_preview(f"{scene.number} - {frame_name}", image_path, is_local=True)

    def open_url_in_browser(self, url):
        """在浏览器中打开URL"""
        try:
            import webbrowser
            webbrowser.open(url)
        except Exception as e:
            QMessageBox.warning(self, "错误", f"无法打开链接: {str(e)}")

    def show_image_preview(self, image_name, path_or_url, is_local=True):
        """显示图片预览"""
        try:
            from PyQt6.QtWidgets import QDialog, QLabel, QVBoxLayout, QHBoxLayout, QScrollArea, QPushButton, QTextEdit
            from PyQt6.QtCore import Qt, QSize
            from PyQt6.QtGui import QPixmap

            # 创建预览对话框
            dialog = QDialog(self)
            dialog.setWindowTitle(f"图片预览 - {image_name}")
            dialog.resize(800, 600)

            layout = QVBoxLayout(dialog)

            # 图片信息标签
            info_label = QLabel(f"图片名称: {image_name}")
            info_label.setStyleSheet("font-weight: bold; color: #333;")
            layout.addWidget(info_label)

            # 创建滚动区域
            scroll_area = QScrollArea()
            scroll_area.setWidgetResizable(True)
            layout.addWidget(scroll_area)

            # 创建图片标签
            image_label = QLabel()
            image_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
            image_label.setMinimumSize(400, 300)
            image_label.setStyleSheet("border: 1px solid #ddd; background-color: #f9f9f9;")

            # 加载图片
            pixmap = None
            if is_local:
                # 本地文件路径处理
                if os.path.exists(path_or_url):
                    pixmap = QPixmap(path_or_url)
                else:
                    # 尝试构建完整路径
                    full_path = os.path.join(self.save_path, path_or_url)
                    if os.path.exists(full_path):
                        pixmap = QPixmap(full_path)
                    else:
                        image_label.setText(f"本地图片文件不存在:\n{path_or_url}")
            else:
                # 网络URL处理
                try:
                    import requests
                    from io import BytesIO
                    response = requests.get(path_or_url, timeout=30)
                    if response.status_code == 200:
                        pixmap = QPixmap()
                        pixmap.loadFromData(response.content)
                    else:
                        image_label.setText(f"网络图片加载失败 - HTTP {response.status_code}")
                except Exception as e:
                    image_label.setText(f"网络图片加载失败:\n{str(e)}")

            if pixmap and not pixmap.isNull():
                # 缩放图片以适应窗口，但保持宽高比
                scaled_pixmap = pixmap.scaled(780, 580, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
                image_label.setPixmap(scaled_pixmap)
                image_label.setToolTip(f"点击图片可在浏览器中打开\n{path_or_url}")

                # 添加点击事件（如果是网络URL）
                if not is_local:
                    image_label.mousePressEvent = lambda event: self.open_url_in_browser(path_or_url)
                    image_label.setCursor(Qt.CursorShape.PointingHandCursor)

            scroll_area.setWidget(image_label)

            # 路径信息显示
            path_info = QTextEdit()
            path_info.setPlainText(f"路径: {path_or_url}")
            path_info.setMaximumHeight(60)
            path_info.setReadOnly(True)
            path_info.setStyleSheet("background-color: #f5f5f5; border: 1px solid #ddd; font-size: 11px;")
            layout.addWidget(path_info)

            # 底部按钮布局
            button_layout = QHBoxLayout()
            button_layout.addStretch()

            # 如果是网络图片，添加打开按钮
            if not is_local:
                open_button = QPushButton("在浏览器中打开")
                open_button.clicked.connect(lambda: self.open_url_in_browser(path_or_url))
                button_layout.addWidget(open_button)

            close_button = QPushButton("关闭")
            close_button.clicked.connect(dialog.close)
            button_layout.addWidget(close_button)

            layout.addLayout(button_layout)

            dialog.exec()

        except Exception as e:
            QMessageBox.critical(self, "错误", f"显示图片预览失败: {str(e)}")

    
    def on_cell_pressed_immediate(self, row, column):
        """立即响应单元格按下事件 - 确保点击立即选中"""
        if row >= 0:
            # 立即设置当前行，避免滚动延迟
            self.prompt_table.setCurrentCell(row, column)
            # 确保该行被选中
            self.prompt_table.selectRow(row)

    def enhanced_mouse_press_event(self, event):
        """增强的鼠标按下事件处理 - 优先处理选择逻辑"""
        # 获取点击位置的行
        pos = event.pos()
        item = self.prompt_table.itemAt(pos)

        if item:
            row = item.row()
            # 立即执行选择逻辑
            self.prompt_table.setCurrentCell(row, item.column())
            self.prompt_table.selectRow(row)
            # 确保事件继续传播以处理其他逻辑

        # 调用原始的鼠标按下事件处理
        QTableWidget.mousePressEvent(self.prompt_table, event)

    def on_table_selection_changed(self):
        """表格选择变化时更新按钮状态"""
        # 更新插入行按钮状态
        current_row = self.prompt_table.currentRow()
        self.insert_row_below_button.setEnabled(current_row >= 0)

    def _setup_dynamic_column_widths(self):
        """动态设置列宽，充分利用剩余空间"""
        # 定义固定宽度列（不可调整）
        fixed_widths = {
            0: 60,   # 选择列
            1: 60,   # 分镜号
            4: 100,  # 状态
            5: 220,  # 首帧图片
            6: 220,  # 尾帧图片
            7: 100   # 设置列
        }

        # 获取表格可用宽度
        table_width = self.prompt_table.viewport().width()
        if table_width <= 100:  # 如果宽度太小，使用父容器宽度
            table_width = self.prompt_table.width()
            if table_width <= 100:  # 仍然太小，使用默认值
                table_width = 1200  # 默认窗口宽度

        # 计算固定列总宽度
        total_fixed_width = sum(fixed_widths.values())

        # 计算剩余可用宽度
        remaining_width = table_width - total_fixed_width

        # 为提示词列分配剩余宽度（1:1比例）
        if remaining_width > 700:  # 确保每列至少有350px基础宽度
            prompt_width = remaining_width // 2
            dynamic_widths = {
                2: prompt_width,  # 首帧提示词
                3: prompt_width   # 尾帧提示词
            }
        else:
            # 如果空间不足，使用最小宽度
            dynamic_widths = {
                2: 350,  # 首帧提示词
                3: 350   # 尾帧提示词
            }

        # 应用列宽设置
        for col, width in {**fixed_widths, **dynamic_widths}.items():
            self.prompt_table.setColumnWidth(col, width)

    def resizeEvent(self, event):
        """窗口大小调整事件 - 动态调整列宽"""
        super().resizeEvent(event)
        # 延迟执行列宽调整，避免频繁调用
        QTimer.singleShot(100, self._setup_dynamic_column_widths)

    def _init_background_event_loop(self):
        """[DOWNLOAD-FIX] 初始化后台事件循环，用于下载任务调度"""
        try:
            # 创建新的事件循环
            self.bg_loop = asyncio.new_event_loop()

            # 创建后台线程运行事件循环
            def run_background_loop():
                """在后台线程中运行事件循环"""
                try:
                    asyncio.set_event_loop(self.bg_loop)
                    logging.info("[DOWNLOAD-FIX] 后台事件循环开始运行")
                    self.bg_loop.run_forever()
                    logging.info("[DOWNLOAD-FIX] 后台事件循环已停止")
                except Exception as e:
                    logging.error(f"[DOWNLOAD-FIX] 后台事件循环异常: {e}")
                finally:
                    # 清理事件循环
                    try:
                        self.bg_loop.close()
                    except Exception as e:
                        logging.error(f"[DOWNLOAD-FIX] 关闭后台事件循环失败: {e}")

            # 创建并启动后台线程
            self.bg_thread = threading.Thread(
                target=run_background_loop,
                name="BackgroundDownloadLoop",
                daemon=True
            )
            self.bg_thread.start()

            logging.info("[DOWNLOAD-FIX] 后台事件循环初始化完成")

        except Exception as e:
            logging.error(f"[DOWNLOAD-FIX] 初始化后台事件循环失败: {e}")
            # 回退到使用主线程事件循环（可能导致性能问题，但保证可用性）
            self.bg_loop = None
            self.bg_thread = None

    def _shutdown_background_event_loop(self):
        """[DOWNLOAD-FIX] 安全关闭后台事件循环"""
        if self.bg_loop and self.bg_thread:
            try:
                logging.info("[DOWNLOAD-FIX] 开始关闭后台事件循环")

                # 停止事件循环
                self.bg_loop.call_soon_threadsafe(self.bg_loop.stop)

                # 等待后台线程结束（最多等待5秒）
                self.bg_thread.join(timeout=5.0)

                if self.bg_thread.is_alive():
                    logging.warning("[DOWNLOAD-FIX] 后台线程未能在5秒内结束")
                else:
                    logging.info("[DOWNLOAD-FIX] 后台事件循环已安全关闭")

            except Exception as e:
                logging.error(f"[DOWNLOAD-FIX] 关闭后台事件循环失败: {e}")

    def schedule_download_task(self, coro_func, *args, **kwargs):
        """[DOWNLOAD-FIX] 将下载协程调度到后台事件循环执行"""
        if not self.bg_loop or not self.bg_thread or not self.bg_thread.is_alive():
            logging.error("[DOWNLOAD-FIX] 后台事件循环不可用，无法调度下载任务")
            return None

        try:
            # 创建协程
            coro = coro_func(*args, **kwargs)

            # 调度到后台事件循环
            future = asyncio.run_coroutine_threadsafe(coro, self.bg_loop)

            logging.info(f"[DOWNLOAD-FIX] 下载任务已调度到后台事件循环")
            return future

        except Exception as e:
            logging.error(f"[DOWNLOAD-FIX] 调度下载任务失败: {e}")
            return None

    def closeEvent(self, event):
        """窗口关闭事件"""
        logging.warning("[EXIT-PATH] closeEvent triggered - about to accept close")

        # [DOWNLOAD-FIX] 关闭后台事件循环
        self._shutdown_background_event_loop()

        self.save_config()
        event.accept()

    def save_find_replace_settings(self, settings):
        """保存查找替换设置"""
        self.find_replace_settings = settings
        # 可以在这里添加保存到配置文件的功能
        logging.info(f"查找替换设置已保存: {settings}")

    def get_find_replace_settings(self):
        """获取保存的查找替换设置"""
        # 返回保存的设置，如果没有则返回空字典
        return getattr(self, 'find_replace_settings', {})

    def invoke_on_main_thread(self, func):
        """在主线程中安全执行函数

        Args:
            func: 要在主线程执行的函数
        """
        # 检查当前线程
        import threading
        current_thread = threading.current_thread()

        logging.info(f"[INVOKE-ON-MAIN] invoke_on_main_thread 被调用 - current_thread={current_thread.name}, is_main={current_thread == threading.main_thread()}")

        if current_thread == threading.main_thread():
            # 已经在主线程，直接执行
            logging.info(f"[INVOKE-ON-MAIN] 已在主线程，直接执行函数")
            func()
            logging.info(f"[INVOKE-ON-MAIN] 函数执行完成")
        else:
            # 不在主线程，使用 QTimer 排队到主线程
            # QTimer 是最可靠的跨线程机制，因为它使用 Qt 的事件系统
            logging.info(f"[INVOKE-ON-MAIN] 不在主线程，使用 QTimer 排队 - from {current_thread.name}")

            # 使用 QTimer.singleShot 确保在主线程执行
            # 0 毫秒延迟表示在下一个事件循环迭代执行
            QTimer.singleShot(0, lambda: self._execute_on_main_thread(func))
            logging.info(f"[INVOKE-ON-MAIN] QTimer.singleShot 已设置")

    def _execute_on_main_thread(self, func):
        """在主线程中执行函数的内部方法"""
        logging.info(f"[_EXECUTE-ON-MAIN] 🚀 _execute_on_main_thread 开始执行 - 这应该只出现在主线程")
        try:
            # 再次检查线程，确保我们在主线程
            import threading
            current_thread = threading.current_thread()
            logging.info(f"[_EXECUTE-ON-MAIN] 🔍 检查线程 - current_thread={current_thread.name}, is_main={current_thread == threading.main_thread()}")

            if current_thread != threading.main_thread():
                logging.error(f"[THREAD-ERROR] [ERROR] 不在主线程执行！当前线程: {current_thread.name}")
                return

            logging.info(f"[THREAD-SAFE] [OK] 在主线程执行函数 - thread={current_thread.name}")
            func()
            logging.info(f"[_EXECUTE-ON-MAIN] [OK] 函数执行成功完成")
        except Exception as e:
            logging.error(f"[THREAD-ERROR] 主线程执行失败: {e}")
            import traceback
            logging.error(f"[THREAD-ERROR] 堆栈: {traceback.format_exc()}")

if __name__ == '__main__':
    try:
        # 启动阶段日志
        logging.info("START")

        # 导入sys模块（确保可用）
        import sys

        logging.info("INIT_QT")
        app = QApplication(sys.argv)

        logging.info("INIT_MAINWINDOW")
        window = MainWindow()

        logging.info("SHOW")
        window.show()

        logging.info("APP_EXEC_ENTER")
        logging.warning("[EXIT-PATH] about to call sys.exit(app.exec())")
        sys.exit(app.exec())

    except Exception as e:
        # 捕获任何启动异常并记录
        error_msg = f"启动失败: {str(e)}"
        print(error_msg)
        print(f"异常类型: {type(e).__name__}")

        # 尝试记录到日志文件
        try:
            logging.error(error_msg)
            import traceback
            logging.error(f"启动异常堆栈: {traceback.format_exc()}")
        except:
            # 如果日志也失败，至少打印到控制台
            import traceback
            print("启动异常堆栈:")
            print(traceback.format_exc())

        # 保持窗口打开以便查看错误
        input("按回车键退出...")
        logging.warning("[EXIT-PATH] about to call sys.exit(1) from exception handler")
        sys.exit(1) 