# Universal GMM Approximation and Convergence of the Conditional Mean Estimator

[![Lean Action CI](https://github.com/michael-koller-91/cme-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/michael-koller-91/cme-lean/actions/workflows/lean_action_ci.yml)

A Lean 4 (Mathlib) formalization of universal GMM prior approximation, convergence guarantees for the conditional mean estimator (CME) in linear Gaussian inverse problems $Y = A H + N$, and formal counterexamples delineating the sharpness of the hypotheses.

This repository began as a formalization of Theorem 2 of Koller et al. (*IEEE TSP*, 2022) and expanded into the full machine-checked framework presented in the accompanying Hexagon Math paper.

## Paper & Overview

- **Hexagon Math Paper** (natural language proofs of the main results; LaTeX source in [`paper.tex`](paper.tex)):
  [Universal GMM Approximation and Convergence of the Conditional Mean Estimator](https://hexagonmath.org/2612.09525v1)
- **Summary PDF** (concise overview mapping mathematical definitions and theorems to their Lean declaration names):
  [summary.pdf](https://michael-koller-91.github.io/cme-lean/summary.pdf)

```bibtex
@misc{hexagon:2612.09525v1,
  title={Universal GMM Approximation and Convergence of the Conditional Mean Estimator},
  author={{Michael Koller}},
  key={hexagon:2612.09525v1},
  howpublished={Hexagon preprint hexagon:2612.09525v1},
  year={2026},
  note={Contributor credit: Michael Koller. Text origin: Primarily AI-generated. All parts of this contribution have been checked and understood by a human},
  url={https://hexagonmath.org/2612.09525v1}
}
```

### Background

The project originally started as a formalization of **Theorem 2** of:

> M. Koller, B. Fesl, N. Turan, and W. Utschick, "An Asymptotically MSE-Optimal Estimator Based on Gaussian Mixture Models," *IEEE Transactions on Signal Processing*, 2022.
> ([IEEE Xplore](https://ieeexplore.ieee.org/document/9842343) · [arXiv](https://arxiv.org/abs/2112.12499))

## What Is Formalized

- **Universal GMM prior approximation**
  - *Weighted L¹ approximation* (`WeightedL1ApproxByGMM.lean`): Every measurable PDF on ℝⁿ with finite first moment is the weighted L¹ limit of a sequence of GMM PDFs.
  - *Uniform approximation* (`UniformApproxByGMM.lean`): Every continuous PDF vanishing at infinity (C₀(ℝⁿ)) is the uniform limit of GMM PDFs (Gaussian specialization of Theorem 5(a) of Nguyen et al., 2020).
- **CME convergence & asymptotic MSE optimality** (`Main.lean`)
  - *Locally uniform convergence* on every closed ball in ℝᵐ under weighted L¹ prior convergence for arbitrary A ∈ ℝᵐˣⁿ, as well as under uniform prior convergence for square invertible A (recovering Theorem 2 of Koller et al., 2022).
  - *L¹, L², and MSE convergence* under weighted L¹ prior convergence: convergence of predicted observations A ĥ⁽ᴷ⁾(Y) for arbitrary A, upgrading to full-vector L¹/L² convergence and asymptotic MSE optimality whenever A is injective (plus a.e., in-measure, in-distribution, and total-variation observation-law convergence).
  - *Full-vector convergence via radial clipping*: For arbitrary A and bounded-support priors, radially clipping ĥ⁽ᴷ⁾ restores full-vector locally uniform, L¹, L², and MSE convergence without compact-support assumptions on the approximating priors.
- **Formal counterexamples & limitations** (`Limitations.lean`)
  - Sharpness results showing why stronger statements fail: no uniform GMM approximation for discontinuous or general continuous PDFs, no global uniform CME convergence, failure of full-vector L¹/L² convergence when ker(A) ≠ {0}, necessity of finite second moment for L² convergence, and separation between plain L¹, weighted L¹, and bounded second moments.

## Verify / Build

```console
lake build
```

Additional checks:

```console
lake env lean AxiomCheck.lean
lake env lean DefinitionsCheck.lean
```

Note to self:
```console
lean-fmt format
```
