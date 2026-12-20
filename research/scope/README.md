# Minc 清单中的大度数方法

[阅读 PDF](minc-scope-zh.pdf) · [LaTeX 源码](minc-scope.tex) · [项目索引](../README.md)

minc-scope.tex 是完整中文稿源文件。用 XeLaTeX 编译两次，可生成正文与书签。所需字体为 Noto Serif CJK SC 和 Noto Sans CJK SC（包括粗体）。随附 PDF 另有页眉和页脚的装饰线。

    xelatex -halt-on-error minc-scope.tex
    xelatex -halt-on-error minc-scope.tex

配套检查仅依赖 Python 3 标准库。请开着断言运行。

    python3 checks.py

程序用有理数检查 4 至 6 阶样本，覆盖一个行列分块不连通的例子、一组交换后的正则矩阵、原矩阵和两个 Gram 矩阵。results.txt 为本次记录。程序核对正文 (4)、(7)、(9)、(10) 及几个矩阵关系，不能据此验证一般的估计。方法评价引用的公开材料见稿件链接，候选推导未作独立核查或优先权认定。
