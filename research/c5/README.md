# C5 · Ryser 的对称设计猜想

[原问题](https://yair-lavi.com/mincs-list/conjecture-5/) · [研究索引](../README.md) · [核查程序](../../tools/README.md)

设 $0<\lambda<k<n$，并且存在 $n$ 阶 $k$ 正则零一矩阵 $H$ 满足

$$
HH^\top=(k-\lambda)I+\lambda J=M_0.
$$

这类矩阵称为设计。由 $\lambda(n-1)=k(k-1)$，有 $n\le k^2$。原猜想要求至少有一个同参数设计取到最小 permanent。这里的候选加强命题是，当 $k$ 充分大时每个全局极小元都是设计。不同设计的值仍可不同。

## 三份稿件的分工

| 稿件 | 使用的输入与关键比较 | 复核入口 |
| --- | --- | --- |
| [直接列递推](direct/minc5-direct-zh.pdf) | 用 C24 的局部几何控制极小元，再以列方程和逆算子比较任意满足条件 (S) 的矩阵与设计。附录说明与既有工作的关系。 | [源码和状态表检验](direct/README.md) |
| [比较与高阶项](comparison/minc5-review-zh.pdf) | 用交换、局部能量及谱隙归约到积和式比较，采用已有的划分展开与图计数方法。 | [源码和恒等式检验](comparison/README.md) |
| [显式界](explicit/minc5-explicit-zh.pdf) | 采用 [C24 定量稿](../c24/quantitative/README.md) 的两项输入，提出 $k\ge10^{23}$ 足够。若两项输入仅在 $k\ge K_*$ 成立，门槛变为 $\max(K_*,10^{23})$。 | [标量预算与例子](explicit/README.md) |

三份稿件均待独立复核。显式界是充分条件，不能由它推断最优门槛。直接列递推稿不依赖另一条路线中的划分展开定理。两条路线共同考察设计缺陷 $E=\lVert AA^\top-M_0\rVert_F^2$，精度需足以区分很小的非零缺陷。

## 为什么要保留大度数条件

七阶 Fano 设计的 permanent 为 24。单次交换的 84 个不同邻居也都取值 24，缺陷均为 8。这个有限例子说明，小阶的并列取值会妨碍直接推广“所有极小元都是设计”的结论。复算可运行

```sh
python3 tools/check.py --project c5 --all
```
