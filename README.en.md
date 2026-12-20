# Minc conjectures and matchings in regular bipartite graphs

[中文](README.md) · [Lean project ZIP](research/c24/minc24-lean.zip?raw=true) · [C24 paper](paper/main.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25396604) · [Research index](research/README.md) · [Bibliography](literature/README.md) · [Reproduction](tools/README.md)

For a square matrix of nonnegative integers, interpret each entry as the multiplicity of an edge in a bipartite graph. The permanent counts perfect matchings with edge copies distinguished. This project studies which matrices minimize that count under prescribed equal row and column sums.

## The formalized result

Tian Xia's [Minc’s Conjecture 24 for Large Degrees](paper/main.pdf) treats order $n$ and line sum $k$ with $n\ge k$. For all sufficiently large $k$, every minimizer is a zero–one matrix. More precisely, given any positive integer $q$, for $n\ge k\ge K(q)$ every matrix with a repeated edge admits a strict improvement changing at most $\lfloor k/q\rfloor$ rows and preserving all margins.

The [Lean sources](lean/) are grouped under a single directory. The theorem [`Minc.concise_main`](lean/PBFinish.lean) proves [`SparseDescent ∧ LargeDegree`](lean/Model.lean). The [entry point](lean/Minc.lean) prints its axiom dependencies. Run the following from the repository root with elan and Git installed.

```sh
lake exe cache get Mathlib.Analysis.Complex.Polynomial.Basic
lake build
lake env lean lean/Minc.lean
```

The threshold in Lean is existential. The projects below include research drafts and conditional arguments for independent review. Their claims and explicit constants lie outside the Lean theorem.

## Papers and research notes

| Project | Question and scope | Reading |
| --- | --- | --- |
| [C24](research/c24/README.md) | A proposed sufficient degree of $10^{16}$ and a local reduction at degree three | [Quantitative draft](research/c24/quantitative/minc-mixed.pdf), [cubic reduction](research/c24/cubic/README.md) |
| [Partial matchings](research/partial-matchings/README.md) | Proposed simplicity of all minimizers uniformly in matching size $2\le r\le n$ for $n\ge k\ge K$ | [English PDF](research/partial-matchings/partial-matchings-en.pdf), [zero selection](research/partial-matchings/zero-selection/zero-selection-zh-en.pdf) |
| [Integer rounding](research/rounding/README.md) | Arbitrary order including $k>n$, with a proposed floor and ceiling classification | [English PDF](research/rounding/permanent-rounding-en.pdf), [BibTeX](literature/rounding.bib) |
| [C5](research/c5/README.md) | Ryser's design conjecture for large degrees, with the existence of a design assumed | [Column recurrence](research/c5/direct/minc5-direct-zh.pdf), [comparison](research/c5/comparison/minc5-review-zh.pdf), [conditional bound](research/c5/explicit/minc5-explicit-zh.pdf) |
| [C6](research/c6/README.md) | Comparing consecutive normalized minimum permanents and extending a prescribed minimizer by a matching in its complement | [Positive completion](research/c6/flow/minc6-flow-zh.pdf), [all four drafts and erratum](research/c6/README.md) |
| [Further applications](research/scope/README.md) | Restricted forms of P8, C20 and C34 under spectral hypotheses | [Scope and proofs](research/scope/minc-scope-zh.pdf) |

For C6, the minimizing matrices at the two degrees can differ arbitrarily. Requiring every edge of a prescribed starting minimizer to survive is stronger. The [new C6 draft](research/c6/flow/README.md) proposes a positive lower bound at two matching sizes for $n=k^3$. For fixed $D>1$ and sufficiently large $k$ with $k<n\le k^D$, its second theorem gives strict descent for every legal complement matching. The appendix uses averaging to obtain existence for all degrees at sufficiently large orders. The proof relies on the C24 paper, awaits independent review and leaves small orders unresolved.

## Reproducing finite checks

Python 3.11 or later suffices for the default checks. The complete suite adds SymPy and includes exact integral certificates and finite enumerations.

```sh
python3 tools/check.py
python3 tools/check.py --project c6 --all
python3 tools/check.py --all
```

The research drafts, literature notes and checks include AI-assisted work. Finite checks do not certify the asymptotic arguments. When citing a result, specify the manuscript, its hypotheses and the commit. The [original C24 snapshot](https://github.com/txia36079-bot/Minc-Conjectures/tree/5bc2e11b9e102bd6da44ca511f4c440abf16df04) remains available.
