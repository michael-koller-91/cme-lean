#import "@preview/touying:0.8.0": *
#import themes.simple: *

#show: simple-theme.with(aspect-ratio: "16-9")

#let codeblock(raw-size: 0.8em, body) = block(
  fill: rgb("#f6f8fa"),
  stroke: 0.5pt + rgb("#d0d7de"),
  inset: 0.6em,
  radius: 0.3em,
  width: 100%,
)[
  #show raw: set text(size: raw-size)
  #show raw: set par(leading: 0.3em)
  #body
]

#let punchline(body) = block(
  fill: rgb("#eef2ff"),
  inset: 0.8em,
  radius: 0.3em,
  width: 100%,
  align(center, strong(body)),
)

#title-slide[
  = Verification of the GMM Estimator in Lean
  #v(1.5em)
  Michael Koller
  #v(0.5em)
  December 3, 2026
]

== Outline

- Math 2.0
- Lean
- GMM Estimator Convergence Theorem in Lean
- New Result

== What is Lean?

- *programming language for mathematics*: theorems and proofs are written as code
- *Propositions are types*: proving a statement = writing a program of that type that compiles
- a tiny *kernel* checks every proof — nothing is taken on trust, it's machine-verified
- ships with *Mathlib*: a large library of already-formalized math that agents can search and reuse
- *it's a compiler for math — either it compiles, or the theorem isn't proved*

= Math 2.0

== Blog Post by Scott Aaronson

#grid(
  columns: (30%, 1fr),
  gutter: 1.5em,
  [
    #image("images/scott_aaronson.jpg", width: 100%)
    #v(0.6em)
    #text(size: 0.7em)[
      Source: \
      #link("https://scottaaronson.blog/?p=10379")[
        scottaaronson.blog/?p=10379
      ]
    ]
  ],
  [
    #image("images/scott_aaronson_title.png", width: 100%)
    #v(0.8em)
    #image("images/scott_aaronson_quote.png", width: 100%)
  ],
)

== Selected Breakthroughs: Agents + Lean

- July 20: counterexample to the Jacobian conjecture
- September 4: complete Lean-verified proof of Fermat's Last Theorem
- September 8: Navier–Stokes equations
- October 6: "mathpocalypse": 722 manuscripts
- October 26: disproof of exponential time hypothesis
- November 20: Navier–Stokes equations
- November 20: proof of the generalized Riemann hypothesis
- November 24: matrix multiplication

== Why Lean?

- *Agents write the proofs* — LLMs have gotten genuinely good at generating proof code
- *Mathlib gives them somewhere to search* — a huge existing library of formalized math to build on
- *Compilation is a complete, trustworthy check*
- agents supply the _labor_, Mathlib the _knowledge_, Lean the _trust_

= Lean: A compiler that checks proofs

== A Simple Lean Theorem

#codeblock[
  ```lean
  theorem pos_mul_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      0 < a * b := by
    -- proof omitted
  ```
]

- *hypotheses* (what is assumed): `a b : ℝ`, `ha : 0 < a`, `hb : 0 < b`
- *claim* (what is to be shown): `0 < a * b`
- *proof*: omitted — in this talk we only look at statements, never proofs

== Quirks of Lean

- function calling: `f x` — where Python/MATLAB/C writes `f(x)`
  - `f x y` instead of `f(x, y)`
- two arguments: `A → B → C`, not `A × B → C`
  - `A → B → C` means `A → (B → C)`
    - `ℕ → ℝ → ℂ`
    - give me a `K : ℕ`, I'll give you back a `ℝ → ℂ`
      - a sequence of functions `f^K : ℝ → ℂ`
- a matrix in $R^(k × n)$
  - `Matrix (Fin k) (Fin n) ℝ` with `Fin k = {0, 1, …, k - 1}`

== Custom Definitions

#codeblock[
  ```lean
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
]

== Workflow

#text(size: 0.8em)[
  #grid(
    columns: (1fr, 1fr),
    gutter: 1.5em,
    block(
      fill: rgb("#f6f8fa"),
      stroke: 0.5pt + rgb("#d0d7de"),
      inset: 0.8em,
      radius: 0.3em,
    )[
      *The Lean workflow*
      - human writes definitions and theorem statements
      - agent proves them: generate proof code → call the Lean compiler →
        adapt the code → repeat until it compiles
    ],
    block(
      fill: rgb("#f6f8fa"),
      stroke: 0.5pt + rgb("#d0d7de"),
      inset: 0.8em,
      radius: 0.3em,
    )[
      *The "normal" software development workflow*
      - human describes requirements and features
      - agent implements them (for example in C++): generate code → call the
        compiler → adapt the code → repeat until it compiles
    ],
  )
]

== The Big Difference

#text(size: 0.9em)[
  #grid(
    columns: (1fr, 1fr),
    gutter: 1.5em,
    [
      - in Lean, compilation is the end product: once the code compiles, we're done
      - in C++, compilation produces the actual software which then needs to be tested
    ],
    [
      - there are many different software applications, so the testing part is different every time
      - by contrast, no matter the mathematical field, the Lean workflow is always the same closed loop
    ],
  )
]

#v(0.3em)
#text(size: 0.9em)[
  #punchline[Compilation is the product in Lean; in C++ it just gets you to testing!]
]

== Write Proofs with Agents!

#grid(
  columns: (1fr, 1fr),
  gutter: 1.5em,
  block(
    fill: rgb("#f6f8fa"),
    stroke: 0.5pt + rgb("#d0d7de"),
    inset: 0.7em,
    radius: 0.3em,
    align(center)[
      #raw("Main.lean") \
      #text(size: 1.5em, weight: "bold")[\~5,200] lines \
      \~70 theorems
    ],
  ),
  block(
    fill: rgb("#f6f8fa"),
    stroke: 0.5pt + rgb("#d0d7de"),
    inset: 0.7em,
    radius: 0.3em,
    align(center)[
      #raw("ApproximationByGMM.lean") \
      #text(size: 1.5em, weight: "bold")[7,800] lines \
      \~90 theorems
    ],
  ),
)

#v(0.6em)
- *Combined:* \~13,000 lines; \~160 theorems/lemmas

#v(0.5em)
#punchline[
  Not one line of the proofs was written by hand — the human contribution was
  the definitions and statements.
]

= GMM Estimator Convergence Theorem in Lean

== GMM Estimator: Big Picture

#text(size: 0.78em)[
  #grid(
    columns: (1fr, 1fr),
    gutter: 1.5em,
    [
      *The model*
      - observation: $y = A h + eta ∈ RR^n$
      - observation matrix: $A ∈ RR^(n × n)$
      - channel with PDF: $h ∼ f_h$
      - noise with PDF: $eta ∼ cal(N)(0, S)$
      - observation: $y ∼ f_y$
      - *but $f_h$ is not known!*
    ],
    [
      *Estimation*
      - MSE-optimal: Conditional Mean Estimator
        $"CME"(y) = E[h | y] = integral h f_(h | y)(h) dif h$
      - training data: ${h_t}_(t = 1)^T$
      - fit Gaussian mixture $f_h^(K)$ with $K$ components
        — universal approximation: $f_h^(K)$ approximates $f_h$
      - $"CME"^(K)(y)$: same estimator, prior $f_h^(K)$
      - *GMM Convergence Theorem:* $"CME"^(K)(y)$ approximates $"CME"(y)$
    ],
  )
]

== GMM Estimator Convergence Theorem

*Theorem.* Let $S ≻ 0$, $A ∈ RR^(n × n)$ with $det A ≠ 0$, let $f_h$ be a
continuous PDF, and let $f_h^(K)$ be continuous PDFs that converge uniformly
to $f_h$.

Then for every $r > 0$ and every $ε > 0$ there is $K_0$ such that for all
$K ≥ K_0$ and all observations $y$ in the ball $‖y‖ ≤ r$:

$ ‖"CME"^(K)(y) - "CME"(y)‖ ≤ ε $

#v(0.5em)
#text(size: 0.85em)[
  #punchline[$f_h^(K) → f_h$ uniformly $⟹$ $"CME"^(K) → "CME"$ uniformly on every ball]
]

== Theorem in Main.lean

#codeblock(raw-size: 0.7em)[
  ```lean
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
]

== Axiom Check

- compilation is almost enough
- `#print axioms cme_uniform_balls_eps` prints

```lean
[propext, Classical.choice, Quot.sound]
```

- *propositional extensionality*: equivalent statements are interchangeable
- *quotient soundness*: when you group elements together using an equivalence
  relation, any two elements related by it become strictly equal
- you want to see only these three axioms

= New Result

== New Result in Lean Language

#codeblock(raw-size: 0.7em)[
  ```lean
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
]

== New Result in Natural Language: Setup

#text(size: 0.8em)[
  *Setup. Fix:*
  - two dimensions $m$, $n$ (number of observations and number of latent variables),
  - a positive definite matrix $S ∈ RR^(m × m)$ (the noise covariance),
  - an arbitrary matrix $A ∈ RR^(m × n)$ (the observation matrix — it need not
    be square or invertible),
  - a probability density $f_h$ on $RR^n$ which has finite first moment, i.e.
    $integral ‖h‖ f_h(h) "d" h < ∞$,
  - a sequence of probability densities $f_h^(K)$ on $RR^n$,
  - a radius $r > 0$ and a tolerance $ε > 0$.

  #v(0.3em)
  *Hypothesis (weighted $L^1$ convergence).*
  - the densities $f_h^(K)$ converge to $f_h$ in the weighted $L^1$ sense:
    for every $ε > 0$ there is an index $K_0$ such that for all $K ≥ K_0$,
    $integral (1 + ‖h‖) · |f_h(h) - f_h^(K)(h)| "d" h < ε$
]

== New Result in Natural Language: Conclusion

#text(size: 0.75em)[
  *Conclusion (uniform convergence of the conditional mean estimates).*
  - there is an index $K_0$ such that for every $K ≥ K_0$ and every observation
    $y$ in the closed ball $B_r = \{y ∈ RR^m : ‖y‖ ≤ r\}$,
    $‖hat(h)^(K)(y) - hat(h)(y)‖ ≤ ε$

  #v(0.2em)
  *where*
  - $hat(h)(y) = "cme" … f_h y$ is the conditional mean estimate (posterior
    mean) computed from the prior $f_h$, and
  - $hat(h)^(K)(y) = "cme" … f_h^(K) y$ is the same estimate computed from the
    prior $f_h^(K)$.

  #v(0.2em)
  - *Scope:* _locally_ uniform convergence
]

#v(0.2em)
#text(size: 0.8em)[
  #punchline[
    The GMM-based estimator converges for arbitrary $A$ with no analytic
    hypothesis on the prior beyond a PDF with finite first moment.
  ]
]

== Summary

- *Lean + agents* is now a working loop for real math
- we *formalized* the published GMM estimator theorem
- *new result:* arbitrary $A$, no analytic prior assumptions
- *repo link* → "Verify it yourself!"

#v(0.5em)
#punchline[Thanks!]
