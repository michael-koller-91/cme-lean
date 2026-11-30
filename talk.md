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

### slide
- so far, natural language has been translated to Lean
- as a fun little exercise, show the new generalized theorem `cme_uniform_balls_R`
  - since it's a long theorem, leave out the hypotheses that are already known by the audience (for example S being a pos. def. matrix)
- ask the audience to translate it to natural language
- explain the two challenges:
  - the channel density needs to have finite first moment
    - this is not a real restriction for physical systems though
  - GMMs need to converge in the weighted L1 sense
    - this is not a problem, thanks to the second new result: `gmm_density_weighted_L1`

### slide
- emphasize the combined results:
- `cme_uniform_balls_gmm_prior_general` (ApproximationByGMM.lean, line approx 7815) composes `gmm_density_weighted_L1` with `cme_uniform_balls_R`
- "The GMM-based estimator converges for arbitrary A with no analytic hypothesis on the prior beyond a PDF with finite first moment."
- scope the result: say that it is *locally* uniform convergence

### slide
- summary
  - Lean + agents is now a working loop for real math
  - we formalized a published estimator theorem
  - new result: arbitrary A, no analytic prior assumptions → repo link
  - "Verify it yourself!"
- thanks

## Backup Slides

### slide
- show the helper lemma that is used in the convergence theorem proof
- explain what it says
- explain that the explicit upper bound on the integral is not needed but instead all we care about is that the integral is finite
- however, this leads to a pitfall: using the integral in the statement that the integral is finite already assumes that the integral exists
- the correct theorem statement therefore is to say that the function h \to \| h \| f_n(y - Ah) is integrable
- "Formalization taught us something!"

### slide
- show what this lemma looks like in Lean
- this in particular explains:
  - how to write a matrix in Lean
  - how to say that it is invertible
  - how to say that it is positive definite

