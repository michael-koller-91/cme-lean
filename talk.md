# Goal

I would like to give a talk.
The audience is singal processing people (electrical engieers) who likely know nothing about Lean
and who might not even know what Lean is.

The talk is meant to first motivate why Lean has become so interesting in recent months.
Then I would like to explain what Lean is and show what a Lean theorem looks like.
I would also like to explain that writing Lean proofs manually is a tedious task and that Agents are really good at it.
Then I want to explain what the setting is: GMM-based channel estimation with observation model `y = A h + n`.
I want to explain the main GMM estimator convergence result and then I want to show what its formalization in Lean looks like.
Lastly, I want to present the new result: the generalization of the GMM estimator convergence theorem to arbitrary matrices A.

# Notes for Talk Slides

### slide: Outline
- Math 2.0
- Lean
- GMM Estimator Convergence Theorem in Lean
- New Result

### slide: What is Lean?
- **programming language for mathematics**: theorems and proofs are written as code
(- **Propositions are types**: proving a statement = writing a program of that type that compiles)
- a tiny **kernel** checks every proof — nothing is taken on trust, it's machine-verified
- ships with **Mathlib**: a large library of already-formalized math that agents can search and reuse
- **it's a compiler for math — either it compiles, or the theorem isn't proved**

## Math 2.0

### slide: Blog Post by Scott Aaronson
- [picture of him](./images/scott_aaronson.jpg)
- [title of blog post](./images/scott_aaronson_title.png)
- [he thinks a Lean certificate is strong proof](./images/scott_aaronson_quote.png)
- source: https://scottaaronson.blog/?p=10379

### slide: Selected Breakthroughs: Agents + Lean
- July 20: counterexample to the Jacobian conjecture
- September 4: complete computer-checked proof of Fermat's Last Theorem
- September 8: Navier–Stokes equations
- October 6: "mathpocalypse": 722 manuscripts
- October 26: disproof of exponential time hypothesis
- November 20: Navier–Stokes equations
- November 20: proof of the generalized Riemann hypothesis
- November 24: matrix multiplication

### slide: Why Lean?
- **Agents write the proofs** — LLMs have gotten genuinely good at generating proof code
- **Mathlib gives them somewhere to search** — a huge existing library of formalized math to build on
- **Compilation is a complete, trustworthy check**
- agents supply the *labor*, Mathlib the *knowledge*, Lean the *trust*

## Lean: A compiler that checks proofs

### slide: A Simple Lean Theorem
- show a simple Lean theorem, probably "if two positive reals are multiplied the result is also positive"
- use it to explain that a theorem consists of three "sections": the assumptions/hypothesis, the claim, the proof
- don't show the proof though; I don't want to show any proofs

### slide: Quirks of Lean
- function calling: `f x` — where Python/MATLAB/C writes `f(x)`
  - `f x y` instead of `f(x, y)`
- two arguments: `A → B → C`, not `A × B → C`
  - `A → B → C` means `A → (B → C)`
    - `ℕ → ℝ → ℂ`
    - give me a `K : ℕ`, I'll give you back a `ℝ → ℂ`
      - sequence of functions `f^(K): ℝ → ℂ`
- a matrix in `R^{k \times n}`
  - `Matrix (Fin k) (Fin n) \R` with `Fin k = {0, 1, dots, k - 1}`

### slide: Custom Definitions
```
import Mathlib

def trace2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 + A 1 1

def commutator (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  A * B - B * A

theorem trace2_commutator
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    trace2 (commutator A B) = 0 := by
  -- proof omitted
```

### slide: Workflow
- a side-by-side slide with two workflows:
  - the Lean workflow:
    - human writes definitions and theorem statements
    - agent proves them by repeatedly generating proof code, calling the Lean compiler, adapting the proof code, and so on, until there are no more compilation errors
  - the "normal" software development workflow:
    - human describes requirements and features
    - agent implements them (for example in C++) by repeatedly generating C++ code, calling the C++ compiler, adapting the C++ code, and so on, until there are no more compilation errors
- but now comes the big difference:
  - in Lean, compilation is the end product: once the code compiles, we're done
  - in C++, compilation produces the actual software which then needs to be tested
  - there are many different software applications so the testing part is different every time
  - by contrast, no matter the mathematical field, the Lean workflow is always the same closed loop
- "Compilation is the product in Lean; in C++ it just gets you to testing!"

### slide: Write Proofs with Agents!
- Main.lean: `~5,200` lines
  - `~70` theorems
- ApproximationByGMM.lean: `7,800` lines
  - `~90` theorems
- Combined:  `~13,000` lines; `~160` theorems/lemmas
- "Not one line of the proofs was written by hand — the human contribution was the definitions and statements."

## GMM Estimator Convergence Theorem in Lean

### slide: GMM Estimator: Big Picture
- observation `y = A h + eta in R^(n)`
- observation matrix `A in R^(n times n)`
- channel with PDF: `h tilde f_h`
- noise with PDF: `eta tilde N(0, S)`
- `y tilde f_y`
- MSE-optimal channel estimation: Conditional Mean Estimator
  - formula `CME^(K)(y) = `
- `f_h` not known!
- measurement/training data `{h_t}_{t=1}^T`
- fit Gaussian Mixture Model `f_h^(K)` with `K` components
- universal approximation: `f_h^(K)` approximates `f_h`
- formula `CME^(K)(y) = `
- GMM Convergence Theorem: `CME^(K)(y) approximates CME(y)`

### slide: GMM Estimator Convergence Theorem
- show the actual GMM convergence theorem

### slide: Theorem in Main.lean

```Lean
theorem cme_uniform_balls_eps
  (n : ℕ)   -- Let n be a natural number.
  (S : Matrix (Fin n) (Fin n) ℝ)    -- Let S be a matrix in R^(n times n).
  (hS : S.PosDef)                   -- Let S be positive definite.
  (A : Matrix (Fin n) (Fin n) ℝ)    -- Let A be a matrix in R^(n times n).
  (hA : IsUnit A.det)               -- det(A) ≠ 0
  (fh : EuclideanSpace ℝ (Fin n) → ℝ)   -- fh is a function from R^n to R.
  (hfhpdf : IsPdf fh)                   -- fh is a PDF.
  (hfhcont : Continuous fh)             -- fh is continuous.
  (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)  -- ∀ K: fhK is a function from R^n to R.
  (hfhKpdf : ∀ K, IsPdf (fhK K))            -- Every fhK is a PDF.
  (hfhKcont : ∀ K, Continuous (fhK K))      -- Every fhK is continuous.
  (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)  -- fhK converges uniformly to fh.
  (r : ℝ) (hr : 0 < r)
  (ε : ℝ) (hε : 0 < ε)
  :
  ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y ∈ Metric.closedBall 0 r,
    ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤ ε
```

### slide: Axiom Check
- compilation is almost enough
- `#print axioms cme_uniform_balls_eps` prints
  `[propext, Classical.choice, Quot.sound]`
  - propositional extensionality: equivalent statements are interchangeable
  - quotient soundness: when you group elements together using an equivalence relation r, any two elements related by r become strictly equal
- you want to see only these three axioms

## New Result

### slide: New Result in Lean Language
```Lean
theorem cme_uniform_balls_eps_R
  (m n : ℕ)
  (S : Matrix (Fin m) (Fin m) ℝ)
  (hS : S.PosDef)
  (A : Matrix (Fin m) (Fin n) ℝ)
  (fh : EuclideanSpace ℝ (Fin n) → ℝ)
  (hfhpdf : IsPdf fh)
  (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
  (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
  (hfhKpdf : ∀ K, IsPdf (fhK K))
  (hw : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
    ∫⁻ h : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume < ENNReal.ofReal ε)
  (r : ℝ) (hr : 0 < r)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
    ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖ ≤ ε
```

### slide: New Result in Natural Language
Setup. Fix:
- two dimensions m, n (number of observations and number of latent variables),
- a positive definite matrix S ∈ ℝᵐˣᵐ (the noise covariance),
- an arbitrary matrix A ∈ ℝᵐˣⁿ (the observation matrix — it need not be square or invertible),
- a probability density f_h on ℝⁿ which has finite first moment, i.e. ∫ ‖h‖ f_h(h) dh < ∞,
- a sequence of probability densities f_h⁽ᴷ⁾ on ℝⁿ,
- a radius r > 0 and a tolerance ε > 0.
Hypothesis (weighted L¹ convergence).
- The densities f_h⁽ᴷ⁾ converge to f_h in the weighted L¹ sense: for every ε > 0 there is an index K₀ such that for all K ≥ K₀
- ∫ (1 + ‖h‖) · |f_h(h) − f_h⁽ᴷ⁾(h)| dh  <  ε.
Conclusion (uniform convergence of the conditional mean estimates).
- There is an index K₀ such that for every K ≥ K₀ and every observation y in the closed ball B_r = {y ∈ ℝᵐ : ‖y‖ ≤ r},
- ‖ĥ⁽ᴷ⁾(y) − ĥ(y)‖  ≤  ε,
where
- ĥ(y) = cme … f_h y is the conditional mean estimate (posterior mean) computed from the prior f_h, and
- ĥ⁽ᴷ⁾(y) = cme … f_h⁽ᴷ⁾ y is the same estimate computed from the prior f_h⁽ᴷ⁾.

- "The GMM-based estimator converges for arbitrary A with no analytic hypothesis on the prior beyond a PDF with finite first moment."
Scope the result:
- *locally* uniform convergence

## Summary

### slide: Summary
- Lean + agents is now a working loop for real math
- we formalized the published GMM estimator theorem
- new result: arbitrary A, no analytic prior assumptions
- repo link → "Verify it yourself!"
- thanks
