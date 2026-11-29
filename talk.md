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
- Formalization of GMM Estimator Convergence Theorem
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

### slide: Selected Breakthroughs: Agents (+ Lean)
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
  - give me an `a : A`, I'll give you back a `B → C`
- a matrix in `R^{k \times n}`
  - `Matrix (Fin k) (Fin n) \R`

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
  sorry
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

### slide
- writing proofs manually is tedious and I would like to convince the audience to use Agents for that
- present numbers:
  - Main.lean is ~5,230 lines
  - ApproximationByGMM.lean approx. 7,800 lines
  - Main.lean: 74 theorem/lemma declarations (83 total defs+theorems)
  - ApproximationByGMM.lean: 96 theorem/lemma declarations
  - Combined: ~170 theorems/lemmas, ~13,000 lines
  - TODO: grep for "theorem" confirm the numbers
  - "Not one line of these proof scripts was written by hand — the human contribution was the definitions and statements."
- maybe even a screenshot from the actual [Main.lean](./Main.lean) code?

## GMM Estimator

### slide
- tell the story of the GMM estimator:
  - the observation model is y = A h + n
  - the channel is assumed to be distributed according to a PDF fh
  - if we knew fh, we could compute optimal channel estimates by means of the CME
  - however, fh is not known
  - main idea: approximate fh by means of a GMM fhK making use of channel measurements (training data)
  - use the CME formula based on fhK as an approximation for the CME based on fh
  - the convergence theorem in the paper [Koller, Fesl, Turan, Utschick] proves that this makes sense and is justified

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

### slide
- show the actual GMM convergence theorem

### slide
- show what this theorem looks like in Lean
- this is the `main_theorem` in [Main.lean](./Main.lean)

### slide
- axio check
  - The axiom check from AxiomCheck.lean: #print axioms main_theorem → [propext, Classical.choice, Quot.sound], i.e. no sorryAx, only the three standard axioms
    - relies only on the three standard assumptions mathematicians already accept (logic, choice, quotients
  - it's the machine-checkable version of Aaronson's quote (close the loop to his quote)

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

