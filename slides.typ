//TODO: make all lean code at least 0.8em
#import "@preview/touying:0.8.0": *
#import themes.simple: *
#import "@preview/fletcher:0.6.0" as fletcher: diagram, node, edge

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

// inline `code`: light gray background, matching the codeblock palette
#show raw.where(block: false): it => box(
  fill: rgb("#f6f8fa"),
  stroke: 0.5pt + rgb("#d0d7de"),
  inset: (x: 0.3em, y: 0.1em),
  radius: 0.2em,
  it,
)

#let punchline(body) = block(
  fill: rgb("#eef2ff"),
  inset: 0.8em,
  radius: 0.3em,
  width: 100%,
  align(center, strong(body)),
)

// Star quantities of the GMM story, color-coded so the talk can say
// "replace orange with blue": orange = true density f_h (unknown),
// blue = its GMM approximation f_h^((K)).
#let c-fh = rgb("#ea580c")
#let c-fhk = rgb("#2563eb")
#let fh = text(fill: c-fh)[$f_h$]
#let fhk = text(fill: c-fhk)[$f_h^((K))$]
#let cme = text(fill: c-fh)[$"CME"$]
#let cmek = text(fill: c-fhk)[$"CME"^((K))$]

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
//- *Propositions are types*: proving a statement = writing a program of that type that compiles
- a tiny *kernel* checks every proof: if it compiles, it's correct
#pause
- ships with *Mathlib*: a large library of already-formalized math that agents can search and reuse
#pause
#v(1em)
#text(size: 0.8em)[
  #punchline[
    Lean is a compiler for math --- either it compiles, or the theorem isn't proved
  ]
]

= Math 2.0

== Blog Post by Scott Aaronson

#grid(
  columns: (30%, 1fr),
  gutter: 1.5em,
  [
    #image("images/scott_aaronson.jpg", width: 100%)
    #v(0.5em)
    #pause
    #text(size: 0.7em)[
      Source: \
      #link("https://scottaaronson.blog/?p=10379")[
        scottaaronson.blog/?p=10379
      ]
    ]
  ],
  [
    #image("images/scott_aaronson_title.png", width: 100%)
    #v(0.7em)
    #pause
    #image("images/scott_aaronson_quote.png", width: 100%)
  ],
)

#pause

#v(-1.0em)
#punchline[
  You can trust Lean!
]

== Selected Breakthroughs: Agents + Lean

- July 20: counterexample to the Jacobian conjecture
//#pause
//- September 4: complete Lean-verified proof of Fermat's Last Theorem
#pause
- September 8: Navier–Stokes equations ($f != 0$)
#pause
- October 6: "mathpocalypse": 722 manuscripts
#pause
- October 26: disproof of exponential time hypothesis
#pause
- November 20: Navier–Stokes equations ($f = 0$)
#pause
- November 20: proof of the generalized Riemann hypothesis
#pause
- November 24: matrix multiplication

== Why Lean?

- *Agents write the proofs* --- LLMs have gotten genuinely good at generating proof code
#pause
- *Mathlib gives them somewhere to search* --- a huge library of formalized math to build on
#pause
- *Compilation is a complete, trustworthy check*

= Lean

== A Simple Lean Theorem

#codeblock[
  ```lean
  theorem pos_mul_pos
    (a b : ℝ)     -- hypothesis
    (ha : 0 < a)  -- hypothesis
    (hb : 0 < b)  -- hypothesis
    :             -- "then we have"
    0 < a * b     -- claim
    := by
    -- proof omitted
  ```
]

#pause

- *hypotheses:* what is assumed
- *claim:* what is to be shown
- *proof:* omitted --- the agent's part

== Quirks of Lean

- function calling: `f x` — where Python writes `f(x)`
  #pause
  - e.g.: `Fin k` constructs `{0, 1, ..., k - 1}`
  #pause
  - `f x y` instead of `f(x, y)`
#pause
- two arguments: `A → B → C`, not `A × B → C`
  #pause
  - read as `A → (B → C)`
  #pause
  - e.g.: `ℕ → ℝ → ℂ`
    - give me a `K : ℕ`, I'll give you back an `ℝ → ℂ`
    - a sequence of functions: $f^((K)) : RR → CC$
#pause
- a matrix in $RR^(k times n)$: `Matrix (Fin k) (Fin n) ℝ`

== Custom Definitions

#codeblock[
  ```lean
  import Mathlib

  def trace2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
    A 0 0 + A 1 1

  theorem trace2_transpose
    (A : Matrix (Fin 2) (Fin 2) ℝ)  -- "given a 2-by-2 matrix A"
    :                               -- "then we have"
    trace2 A.transpose = trace2 A
    := by
    -- proof omitted
  ```
]

== Workflow

#v(-0.5em)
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
      - human writes definitions and theorem statement
      #diagram(
        node-stroke: 0.5pt + rgb("#d0d7de"),
        node-fill: white,
        edge-stroke: 0.75pt + rgb("#57606a"),
        node((0, 0), [agent writes proof code], corner-radius: 0.2em),
        edge((0, 0), (0, 1), "-|>", []),
        node((0, 1), [compiles?], shape: "diamond"),
        edge((0, 1), (0, 2), "-|>", [yes]),
        node((0, 2), [theorem is true ✓], corner-radius: 0.2em),
        edge((0, 1), (0.9, 1), (0.9, 0), (0, 0), "-|>", [no]),
      )
    ],
    pause,
    block(
      fill: rgb("#f6f8fa"),
      stroke: 0.5pt + rgb("#d0d7de"),
      inset: 0.8em,
      radius: 0.3em,
    )[
      *The C++ workflow*
      - human describes requirements and features
      #diagram(
        node-stroke: 0.5pt + rgb("#d0d7de"),
        node-fill: white,
        edge-stroke: 0.75pt + rgb("#57606a"),
        node((0, 0), [agent writes C++ code], corner-radius: 0.2em),
        edge((0, 0), (0, 1), "-|>", []),
        node((0, 1), [compiles?], shape: "diamond"),
        edge((0, 1), (0, 2), "-|>", [yes]),
        node((0, 2), [test the software!], corner-radius: 0.2em),
        edge((0, 1), (0.9, 1), (0.9, 0), (0, 0), "-|>", [no]),
      )
    ],
  )
]

#pause

#v(-0.8em)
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

#v(0.4em)
- *Combined:* \~13,000 lines; \~160 theorems

#pause

#v(0.4em)
#punchline[
  Not one line of the proofs was written by hand --- the human contribution was
  the definitions and statements.
]

= GMM (Gaussian Mixture Model) Estimator Convergence Theorem in Lean

== GMM Estimator: Big Picture

#v(-0.5em)
#text(size: 0.78em)[
  #grid(
    columns: (0.8fr, 1.2fr),
    gutter: 0.8em,
    [
      *The model*

      $ y = A h + eta quad ∈ RR^n $

      #pause
      - observation matrix: $A ∈ RR^(n × n)$
      - channel with PDF: $h ∼ #fh$
      - noise with PDF: $eta ∼ cal(N)(0, S)$
      - observation: $y ∼ f_y$
      #pause
      - *but #fh is not known!*
    ],
    pause,
    [
      *Estimation*
      - MSE-optimal: Conditional Mean Estimator
      #v(-0.3em)

      $ #cme#h(0em) (y) = integral h thin (cal(N)(y - A h) #fh (h)) / (f_y (y)) dif h $

      #v(-0.3em)
      #pause
      - training data: ${h_t}_(t = 1)^T$
      - fit GMM #fhk with $K$ components
      - *universal approximation:* #fhk approximates #fh
      #pause
      - surrogate CME:
      #v(-0.3em)

      $ #cmek#h(0em) (y) = integral h thin (cal(N)(y - A h) #fhk (h)) / (f_y (y)) dif h $

      #v(-0.3em)
      #pause
      - *Theorem:* $#cmek#h(0em) (y)$ approximates $#cme#h(0em) (y)$
    ],
  )
]

== GMM Estimator Convergence Theorem

*Theorem.* Let $A ∈ RR^(n × n)$ with $det A ≠ 0$, let $f_h$ be a continuous PDF,
and let $f_h^((K))$ be continuous PDFs that converge uniformly to $f_h$.

Let $r > 0$ and let $ε > 0$.

Then there is $K_0$ such that for all $K ≥ K_0$ and all observations $y$ in the ball $‖y‖ ≤ r$:

$ ‖"CME"(y) - "CME"^((K))(y)‖ ≤ ε $

#text(size: 0.85em)[
  #punchline[$f_h^((K)) → f_h$ uniformly $quad ⟹quad $ $"CME"^((K)) → "CME"$ uniformly on every ball]
]

== Natural Language to Lean (1/4)

*Theorem.* Let $A ∈ RR^(n × n)$ with $det A ≠ 0$, let $f_h$ be a continuous PDF,

#pause

#codeblock(raw-size: 0.8em)[
  ```lean
  theorem cme_uniform_balls_eps
    (n : ℕ)                              -- Let n be a natural number.
    (A : Matrix (Fin n) (Fin n) ℝ)       -- Let A be a matrix in ℝ^{n × n}.
    (hA : IsUnit A.det)                  -- det(A) ≠ 0
    (fh : EuclideanSpace ℝ (Fin n) → ℝ)  -- fh is a function from ℝ^n to ℝ.
    (hfhcont : Continuous fh)            -- fh is continuous.
    (hfhpdf : IsPdf fh)                  -- fh is a PDF.
  ```
]

#pause

We never mentioned the noise covariance matrix but Lean needs it!
#v(-0.5em)

#codeblock(raw-size: 0.8em)[
  ```lean
    (S : Matrix (Fin n) (Fin n) ℝ)       -- Let S be a matrix in ℝ^{n × n}.
    (hS : S.PosDef)                      -- Let S be positive definite.
  ```
]

== Natural Language to Lean (2/4)

and let $f_h^((K))$ be continuous PDFs

#pause

#codeblock(raw-size: 0.8em)[
  ```lean
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)  -- func. sequence: ℝ^n → ℝ
    (hfhKcont : ∀ K, Continuous (fhK K))      -- every func. is continuous
    (hfhKpdf : ∀ K, IsPdf (fhK K))            -- every func. is a PDF
  ```
]

#pause

that converge uniformly to $f_h$.

#pause

#codeblock(raw-size: 0.8em)[
  ```lean
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)
  ```
]
#h(17.5em)$f_h (x) - f_h^((K)) (x)$

== Natural Language to Lean (3/4)

Let $r > 0$ and let $ε > 0$.

#pause

#codeblock(raw-size: 0.8em)[
  ```lean
    (r : ℝ) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε)
  ```
]

== Natural Language to Lean (4/4)

Then there is $K_0$ such that for all $K ≥ K_0$ and all observations $y$ in the ball $‖y‖ ≤ r$:

#pause

#codeblock(raw-size: 0.8em)[
  ```lean
    :                                                 -- "then"
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y ∈ Metric.closedBall 0 r,
  ```
]

#pause

$ ‖"CME"(y) - "CME"^((K))(y)‖ ≤ ε $

#pause

#codeblock(raw-size: 0.8em)[
  ```lean
      ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤ ε
  ```
]

== Theorem in Main.lean

#codeblock(raw-size: 0.83em)[
  ```lean
  theorem cme_uniform_balls_eps (n : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)      -- noise cov.
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)  -- obs. matrix
    (fh : EuclideanSpace ℝ (Fin n) → ℝ)                 -- channel has a
    (hfhcont : Continuous fh) (hfhpdf : IsPdf fh)       --    cont. PDF
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)            -- a sequence of
    (hfhKcont : ∀ K, Continuous (fhK K))                --    cont.
    (hfhKpdf : ∀ K, IsPdf (fhK K))                      --    PDFs
    -- uniform convergence to channel PDF:
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)
    (r : ℝ) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε)
    :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y ∈ Metric.closedBall 0 r,
      ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤ ε
  ```
]

= New Result

== New Result in Lean Language

#v(-1em)
#codeblock(raw-size: 0.8em)[
  ```lean
  theorem cme_uniform_balls_eps_R (m n : ℕ)
   (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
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
- We *formalized* the published GMM estimator theorem
- *New result:* arbitrary $A$, no analytic prior assumptions
- *repo link*

#v(1em)
#punchline[Verify it yourself!]

= Backup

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
