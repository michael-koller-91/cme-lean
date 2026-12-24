# CME Lean

[![Lean Action CI](https://github.com/michael-koller-91/cme-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/michael-koller-91/cme-lean/actions/workflows/lean_action_ci.yml)

This is a Lean 4 (Mathlib) formalization of **Theorem 2** of the paper

> M. Koller, B. Fesl, N. Turan, and W. Utschick, "An Asymptotically MSE-Optimal
> Estimator Based on Gaussian Mixture Models," *IEEE Transactions on Signal
> Processing*, 2022.

[IEEE Explore](https://ieeexplore.ieee.org/document/9842343)
[arXiv](https://arxiv.org/abs/2112.12499)

## New Results

New results have been obtained as well.
Details can be found in the
[Summary PDF](https://michael-koller-91.github.io/cme-lean/summary.pdf).

## Natural Language Proofs

Most results have natural language proofs:
- [Universal weighted L¹ approximation by GMMs](https://michael-koller-91.github.io/cme-lean/WeightedL1ApproxByGMM.pdf)
- [Locally uniform convergence of the CME](https://michael-koller-91.github.io/cme-lean/LocallyUniformCMEConvergence.pdf)
- [Lᵖ convergence and asymptotic MSE optimality of the CME](https://michael-koller-91.github.io/cme-lean/LpAndMSECMEConvergence.pdf)

## Verify / Build

```console
lake build
```

## Miscellaneous Notes

```console
lean-fmt format
lake env lean AxiomCheck.lean
```
