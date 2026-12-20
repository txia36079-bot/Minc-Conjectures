# Minc 第五猜想的显式度数界

[阅读 PDF](minc5-explicit-zh.pdf) · [LaTeX 源码](minc5-explicit.tex) · [项目索引](../../README.md)

本目录给出以 Tian Xia 的 C24 定量稿为前提的研究推导。候选门槛为 k ≥ 10^23。正文第 1 节写明所需输入。本文没有独立验证该手稿，所有新论证也仍需独立审读。

## 排版

主文件 minc5-explicit.tex 包含全部正文。使用含 XeLaTeX 的 TeX Live 和 Noto Serif CJK SC、Noto Sans CJK SC 两套字体及其粗体。运行两遍以生成书签。

```
xelatex -halt-on-error minc5-explicit.tex
xelatex -halt-on-error minc5-explicit.tex
```

成品 PDF 另加页眉和页脚的装饰线。以上两次编译得到的数学内容与之相同。

## 复算

使用 Python 3 标准库，保留断言。两个程序彼此独立，不需要联网。

```
python3 check_bounds.py
python3 check_examples.py
```

check_bounds.py 用有理数上界检验第 1 至 23 节列出的主要数值预算。适用区间的推广依据附录 B 中的单调性。只修改脚本中的 k 无法自动优化证明，输入的端点、上下界和截断次数须一致调整。

check_examples.py 对五至七阶样本检验局部列方程、能量和混合项恒等式、路径递推、阶乘修正和四次系数差。还复算了 Fano 平面单次交换的 84 个不同邻居。两次复算的输出收录于 results.txt。

这些程序只核对指定的标量不等式和有限样本，不能替代证明核查。建议先审读第 4 至 8 节的混合项和局部定标，第 13 至 15 节的截断和第 16 至 23 节的图计数。
