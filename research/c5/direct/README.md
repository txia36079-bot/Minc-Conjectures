# 大度数下的 Ryser 设计猜想

[阅读 PDF](minc5-direct-zh.pdf) · [LaTeX 源码](minc5-direct.tex) · [项目索引](../../README.md)

这是供独立审读的中文证明稿。结论以前提文献 Tian Xia 的《Minc's Conjecture 24 for Large Degrees》为基础，引用版本见正文附录 B。本文没有给出显式阈值。Davis 的 C5 工作是已知背景，本稿没有调用其定理或划分展开。

## 编译

minc5-direct.tex 是包含全部数学正文的独立 LaTeX 文件，需安装 XeLaTeX、Noto Serif CJK SC 和 Noto Sans CJK SC 字体及相应粗体。编译两次生成书签。

    xelatex -halt-on-error minc5-direct.tex
    xelatex -halt-on-error minc5-direct.tex

成品 PDF 另加了页眉页脚的装饰线，以上编译所得证明内容相同。

## 复算

    python3 check.py

只使用标准库，需保留断言。程序先在五阶至七阶上核对列递推、逆算子、一阶贡献、缺陷恒等式。随后对第 11 节的状态表递推，核对剩余项的尺度及 q=1 的分支。最后用整数子集动态规划计算五个循环设计、补设计及其一个交换结果的积和式，最大到二十一阶。运行记录为 results.txt。

前三部分以整数和有理数运算为主。例子表中的末列为浮点近似。测试可以发现符号、归一化和计数错误，不验证渐近估计或一般定理。

## 阅读建议

从第 5 节、第 9 至 12 节可以单独检查如何用列方程得到行列式项。第 13 至 18 节证明其余项的差相对缺陷可忽略。第 1 至 8 节将极小性转换为通用比较式的假设。适用范围和研究来源见附录 B。
