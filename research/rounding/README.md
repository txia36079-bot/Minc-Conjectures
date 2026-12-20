# 任意阶的整数矩阵取整

[中文 PDF](permanent-rounding-zh.pdf) · [English PDF](permanent-rounding-en.pdf) · [中文源码](zh.tex) · [English source](en.tex) · [文献札记](../../literature/rounding-zh.pdf)

写 $k=an+r$，其中 $0\le r<n$。当 $k>n$ 时，零一矩阵不再可行。均衡矩阵具有形式 $aJ+C$，其中 $C$ 是行列和为 $r$ 的零一矩阵。

**候选结论**　每个固定正整数 $q$ 对应一个阈值 $K(q)$。当 $k\ge K(q)$ 时，对任意阶数 $n$，从每个不均衡的矩阵出发，至多改动 $\lfloor k/q\rfloor$ 行即可严格降低 permanent 并保持行列和。因此充分大度数下每个极小元都均衡。

## 取整后还要比较什么

同一组条目可以有不同的排列。第 16 节以 $n=4$、$r=2$ 为例，比较一个八圈和两个四圈。二者大小至三的匹配数相同，完美匹配数相差二。第 17 节用圈合并研究 $k=an\pm2$，末节讨论额外禁位如何改变问题。适用范围和小阶例外见原稿。

## 计算材料

从仓库根目录运行 `python3 tools/check.py --project rounding --all`。

- [小阶枚举](small.py) 对 $n=3$、$3\le k\le16$ 及 $n=4$、$4\le k\le7$ 列举 611,924 个矩阵，分别报告极小值、极小矩阵数和均衡极小矩阵数。
- [圈分解](cycles.py) 对 $5\le n\le30$ 的若干参数检查合并恒等式和极小圈型。39,193 项包括同一阶数的不同分拆与符号。
- [系数计算](matching_counts.py) 按已用列的子集计数每种大小的匹配。

这些计算可检验小例子和离散恒等式。大度数的一致论证仍待独立核查。
