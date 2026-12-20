# C24 · Lean 4 形式化证明

[下载工程](../research/c24/minc24-lean.zip?raw=true) · [命题定义](Model.lean) · [主定理](PBFinish.lean) · [核验入口](Minc.lean) · [证明导读](../research/c24/lean.md) · [数学论文](../paper/main.pdf)

这里的模块证明 Minc 第 24 猜想的大度数定理。主定理给出稀疏改行下降和大度数下每个极小元的零一性。显式阈值、C5、C6 和部分匹配研究稿均在该形式化范围之外。

### 从仓库根目录构建

Lean 与 Mathlib 均使用 v4.19.0。安装 elan 和 Git 后，在含有 [lakefile.toml](../lakefile.toml) 的目录运行下列命令。第一条命令用于加速依赖构建。

~~~sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic
lake build
lake env lean lean/Minc.lean
~~~

### Theorem and entry points

The source directory is configured in the root Lake project. Module names are unchanged. Open the repository root in your editor and run the commands above from there. The Lean entry point checks the following statement and reports the axioms used by the proof.

~~~lean
#check Minc.concise_main
#print axioms Minc.concise_main

example : Minc.SparseDescent ∧ Minc.LargeDegree := Minc.concise_main
~~~

The formal result is asymptotic. It does not specify a numerical threshold or certify the other research drafts.
