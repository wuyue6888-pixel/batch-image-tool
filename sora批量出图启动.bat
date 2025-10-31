@echo off
chcp 65001 >nul
echo ========================================
echo     Sora批量出图工具 - 优化版界面
echo ========================================
echo.
echo 特性：
echo • 统一设置管理中心
echo • 简洁主界面设计
echo • 三合一弹窗管理（配置+风格库+参考图）
echo.
echo 正在启动优化版界面...
echo.
cd /d "%~dp0"
python main.py
if errorlevel 1 (
    echo.
    echo 启动失败！请查看日志文件 sora_generator.log
    pause
)