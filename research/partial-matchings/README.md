# 部分匹配极小问题

[中文 PDF](partial-matchings-zh.pdf) · [English PDF](partial-matchings-en.pdf) · [中文源码](zh.tex) · [English source](en.tex) · [零格选择](zero-selection/README.md)

设 $Z_r(A)$ 为全部 $r$ 阶子矩阵的 permanent 之和。若把 $A_{ij}$ 看作重数，一个匹配中每条边都可以独立选择它的副本。

**候选结论**　存在绝对常数 $K$，对所有 $n\ge k\ge K$ 和 $2\le r\le n$，在行列和均为 $k$ 的非负整数矩阵中，最小化 $Z_r$ 的每个矩阵都是零一矩阵。对于 $r=0,1$，目标分别恒为 $1,nk$。当 $r=n$ 时回到 C24。

## 如何阅读

| 区间 | 方法 |
| --- | --- |
| $r/n\to0$ | 直接展开两边交换，在稀疏区间估计余项。 |
| $r/n\to p\in(0,1)$ | 引入有权匹配分布，分离边际乘积与交替路相关项。 |
| $r/n\to1$ | 引入辅助行列，用切割、两组重分配和空位守恒挑选零格，再比较整数下界与交换上界。 |

完整稿为中英文各 36 页。另附的 [零格选择札记](zero-selection/README.md) 单独列出更窄的适用条件。全文的阈值仍为存在性结论，尚待独立审读。

## 有限检查

从仓库根目录执行 `python3 tools/check.py --project partial-matchings --all`。

- [稠密样例](numerical.py) 和 [稀疏样例](sparse-tests.py) 以固定种子生成正则矩阵。[共享代码](identities.py) 用有理数核对辅助矩阵余子式、列展开和交替路恒等式。
- [整数交换](check_swap.py) 直接以列集动态规划计数，比较交换前后的 $Z_r$。输出中的 `id` 与 `bound` 分别统计交换公式和带参数限制的数值不等式。

[构建中英文 PDF](../../tools/README.md) · [项目索引](../README.md)
