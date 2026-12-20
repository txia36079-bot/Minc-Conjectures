# Minc 第五猜想的大度数情形

[阅读 PDF](minc5-review-zh.pdf) · [LaTeX 源码](minc5-zh.tex) · [项目索引](../../README.md)

这是一份未经独立审阅的候选证明。结论只涉及充分大度数，且调用了 Tian Xia 关于 C24 的工作。参考材料及沿用的论证见附录 B。本文没有给出适用于所有参数的证明。

## 编译

主文件 minc5-zh.tex 含全部正文。使用含 XeLaTeX 的 TeX Live 环境，需安装 Noto Serif CJK SC 与 Noto Sans CJK SC 及其粗体。依次运行以下命令以生成带书签的正文。

```
xelatex -halt-on-error minc5-zh.tex
xelatex -halt-on-error minc5-zh.tex
```

随附的成品 PDF 另加了页眉和页脚的线条装饰。

## 精确样例

使用 Python 3 标准库。运行 `python3 check.py`，请保留断言检查。预期通过 380 次式 (24)、60 次式 (25)、8 组式 (31) 和 4 次四次系数差的核对。另逐个计算七阶 Fano 平面 84 个不同的单次交换邻居，积和式均为 24，缺陷 E 均为 8。程序不验证大度数的渐近估计，也不搜索七阶全部正则矩阵。

## 建议审读顺序

先检查第 6 至 8 节的能量估计与谱隙，再检查第 11 至 12 节的实路径估计与形式系数截断，最后检查第 16 至 19 节对缺陷极小时相对误差的控制。
