# Minc 第六猜想的补匹配问题

[阅读 PDF](minc6-extension-zh.pdf) · [LaTeX 源码](c6-extension.tex) · [项目索引](../../README.md)

本目录对应中文研究稿《Minc 第六猜想的补匹配问题》。全文有 17 页。稿件给出若干范围的候选证明，C6 的一般情形仍然开放。

## 数学核对

下列三个脚本只依赖 Python 3.9 及以上版本的标准库。请在本目录运行，保留 Python 断言。

```bash
python3 check_dense.py
python3 check_examples.py
python3 check_integral.py extended
```

- 第 2 至 5 节由 `check_dense.py` 核对有理数递推、分段积分的符号和照录自 Wanless 表 1、2 的若干比较。脚本没有重新枚举 Wanless 的矩阵。
- 第 1、3、4、16 节的若干有限例子由 `check_examples.py` 直接计算积和式核对。十二阶测试矩阵的禁位是循环差 0、2、5。两个交换公式的测试使用八阶循环矩阵，另有第 16 节七阶例子的全部补匹配。样例检查不承担一般定理的证明。
- 第 6 至 8 节的计算证明由 `check_integral.py` 执行。省略 `extended` 参数时只验 r=4 的四个比较。加上该参数会计算全部 24 个比较，各对数字都是乘以一百万后向保守方向舍入的数。所有指数上界和下界都经整数运算核验。程序在普通单核机器上可能需要数分钟。
- `fit3.txt` 至 `fit8.txt` 分别是禁位度数 3 至 8 的试探多项式参数。每行按幂次从低到高给出系数，每个文件有 257 行，代表均匀网格。参数原先由离散线性规划建议，验证器把它们视作任意输入，重新计算每段所需的上移量。没有把浮点优化器的判断作为证明。
- `dense-results.txt`、`example-results.txt` 和 `integral-results.txt` 是运行记录。第 9 至 15 节的解析论证不依赖任何计算证书。

## 制作 PDF

使用 XeLaTeX 并安装 Noto Serif CJK SC、Noto Sans CJK SC 及粗体。执行两次编译即可得到完整正文。也可运行 `bash build.sh`。

```bash
xelatex c6-extension.tex
xelatex c6-extension.tex
```

可选的 `python3 publish.py` 使用 ReportLab 和 PyMuPDF 加上页眉页脚横线和进度标记，输出 `minc6-extension-zh.pdf`。
