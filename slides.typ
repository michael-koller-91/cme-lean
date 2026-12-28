#import "@preview/touying:0.8.0": *
#import themes.simple: *
#import "@preview/fletcher:0.6.0" as fletcher: diagram, node, edge

#show: simple-theme.with(aspect-ratio: "16-9")

// `hl` optionally names a show-rule function that is applied to the block's
// raw text (e.g. `colorize-fg` below), to color individual identifiers.
#let codeblock(raw-size: 0.8em, hl: none, body) = block(
  fill: rgb("#f6f8fa"),
  stroke: 0.5pt + rgb("#d0d7de"),
  inset: 0.6em,
  radius: 0.3em,
  width: 100%,
)[
  #show raw: set text(size: raw-size)
  #show raw: set par(leading: 0.3em)
  #if hl == none [
    #body
  ] else [
    #show raw.where(block: true): hl
    #body
  ]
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
// "replace orange with blue": orange = true density f (unknown),
// blue = its GMM approximation f^((K)).
#let c-f = rgb("#ea580c")
#let c-fk = rgb("#2563eb")
#let pf = text(fill: c-f)[$f$]
#let pfk = text(fill: c-fk)[$f^((K))$]
#let cme = text(fill: c-f)[$hat(h)$]
#let cmek = text(fill: c-fk)[$hat(h)^((K))$]

// Show rule for Lean code blocks: color the whole-word identifiers `f`
// (orange) and `g` (blue) so they visually match the math slides.
#let colorize-fg(it) = {
  let lines = it.text.split("\n")
  if lines.len() > 1 and lines.last() == "" {
    lines = lines.slice(0, lines.len() - 1)
  }
  lines.map(line => {
    let out = ()
    let stage = line.split(regex("\\bg\\b"))
    for i in range(stage.len()) {
      if i > 0 { out.push(text(fill: c-fk, "g")) }
      let sub = stage.at(i).split(regex("\\bf\\b"))
      for j in range(sub.len()) {
        if j > 0 { out.push(text(fill: c-f, "f")) }
        out.push(text(sub.at(j)))
      }
    }
    out.join()
  }).join(linebreak())
}

#title-slide[
  = Formalizing GMM-Based Conditional Mean Estimation \ in Lean
  #v(1.5em)
  Michael Koller
  #v(0.5em)
  January 2027
]

== Outline

+ Lean
+ Gaussian Mixture Models
+ Conditional Mean Estimation

= Lean

== What is Lean?

- *programming language for mathematics*: theorems and proofs are written as code
#pause
- a tiny *kernel* checks every proof: if it compiles, it's correct
#pause
- ships with *Mathlib*: a large library of already-formalized math that agents can search and reuse
#pause
#v(1em)
#text(size: 1em)[
  #punchline[
    Lean is a compiler for math --- if it compiles, it's proved
  ]
]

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

== Why Lean?

- *Agents write the proofs* --- LLMs have gotten genuinely good at generating proof code
#pause
- *Mathlib gives them somewhere to search* --- a huge library of formalized math to build on
#pause
- *Compilation is a complete, trustworthy check*

== Quirks of Lean

#v(-0.4em)
#text(size: 0.92em)[
  - function calling: `f x` --- where Python writes `f(x)`
    #pause
    - e.g.: `Fin n` constructs `{0, 1, ..., n - 1}`
    #pause
    - `f x y` instead of `f(x, y)`
  #pause
  - function with two arguments: `A → B → C`, not `A × B → C`
    #pause
    - read as `A → (B → C)`
    #pause
    - e.g.: `ℕ → ℝⁿ → ℝ`
      - give me a `K : ℕ`, I'll give you back an `ℝⁿ → ℝ`
      - a sequence of functions: $f^((K)) : RR^n -> RR$
]

== Definitions & Theorems in Lean

#codeblock[
  ```lean
  def IsPdf (f : ℝⁿ → ℝ) : Prop :=
    0 ≤ f                             -- nonnegative
    ∧                                 -- and
    ∫ h, f h = 1                      -- integrates to 1
  ```
]

#pause

#codeblock[
  ```lean
  theorem mixture_isPdf
    (f g : ℝⁿ → ℝ)                    -- given two functions ℝⁿ → ℝ
    (hf : IsPdf f)                    -- f is a PDF
    (hg : IsPdf g)                    -- g is a PDF
    :                                 -- then
    IsPdf (fun h => (f h + g h) / 2)  -- their average is a PDF
    := by
    -- proof omitted (the agent's part)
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
      #pause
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

#v(-0.2em)
In the repository:
#v(0.1em)

#grid(
  columns: (1fr, 1fr, 1fr),
  gutter: 1.0em,
  block(
    fill: rgb("#f6f8fa"),
    stroke: 0.5pt + rgb("#d0d7de"),
    inset: 0.6em,
    radius: 0.3em,
    align(center)[
      #text(size: 1.5em, weight: "bold")[\~23,000] \
      lines of Lean code
    ],
  ),
  block(
    fill: rgb("#f6f8fa"),
    stroke: 0.5pt + rgb("#d0d7de"),
    inset: 0.6em,
    radius: 0.3em,
    align(center)[
      #text(size: 1.5em, weight: "bold")[\~380] \
      theorems & lemmas
    ],
  ),
  block(
    fill: rgb("#f6f8fa"),
    stroke: 0.5pt + rgb("#d0d7de"),
    inset: 0.6em,
    radius: 0.3em,
    align(center)[
      #text(size: 1.5em, weight: "bold")[\~50] \
      definitions
    ],
  ),
)

#pause

#v(0.3em)
#text(size: 0.9em)[
  #punchline[
    Not one line of the proofs was written by hand --- \ the human contribution was
    the definitions and statements.
  ]
]

= Gaussian Mixture Models (GMMs)

== Estimation Setup: Big Picture

#v(-0.5em)
#text(size: 0.78em)[
  #grid(
    columns: (0.85fr, 1.15fr),
    gutter: 0.8em,
    [
      *The model*

      $ Y = A H + N quad in RR^d $

      #pause
      - observation matrix: $A in RR^(d times n)$
      - channel with PDF: $H tilde #pf$ on $RR^n$
      - Gaussian noise with PDF: $N tilde g_(0, S)$ on $RR^d$
      - observation with marginal PDF: $Y tilde f_y$
      #pause
      - *but #pf is not known!*
    ],
    pause,
    [
      *Estimation*
      - MSE-optimal: Conditional Mean Estimator (CME)
      #v(-0.3em)

      $ #cme#h(0em) (y) = integral_(RR^n) h thin (g_(0, S)(y - A h) #pf (h)) / (f_y (y)) dif h $

      #v(-0.3em)
      #pause
      - approximate #pf by a GMM PDF #pfk
      #pause
      - GMM CME (available in *closed form*):
      #v(-0.3em)

      $ #cmek#h(0em) (y) = integral_(RR^n) h thin (g_(0, S)(y - A h) #pfk (h)) / (f_y^((K)) (y)) dif h $

      #v(-0.3em)
      #pause
      - *Goal:* $#cmek#h(0em) (y)$ approximates $#cme#h(0em) (y)$
    ],
  )
]

#slide(repeat: 6, self => [
  #let (uncover, only) = utils.methods(self)
  #place(hide[== Why Weighted $L^1$?])

  #v(-0.2em)
  #text(size: 0.78em)[
    Comparing $#cme#h(0em) (y)$ and $#cmek#h(0em) (y)$ boils down to controlling:
    #v(-0.3em)
    $
      integral_(RR^n) norm(h) thin g_(0, S)(y - A h) thin abs(#pf (h) - #pfk (h)) dif h
    $
    #v(-0.1em)
    #grid(
      columns: (1.25fr, 0.95fr),
      gutter: 0.7em,
      uncover("2-", block(
        fill: rgb("#f6f8fa"),
        stroke: 0.5pt + rgb("#d0d7de"),
        inset: 0.45em,
        radius: 0.3em,
        width: 100%,
      )[
        *(i) Invertible $A$* (uniform convergence)
        #text(size: 0.88em)[
          #only(2)[
            $
              <= sup_h abs(#pf (h) - #pfk (h)) integral_(RR^n) norm(h) thin g_(0, S)(y - A h) dif h
            $
          ]
          #only("3-")[
            $
              <= underbrace(sup_h abs(#pf (h) - #pfk (h)), -> 0) integral_(RR^n) norm(h) thin g_(0, S)(y - A h) dif h
            $
          ]
        ]
      ]),
      uncover("4-", block(
        fill: rgb("#f6f8fa"),
        stroke: 0.5pt + rgb("#d0d7de"),
        inset: 0.45em,
        radius: 0.3em,
        width: 100%,
      )[
        *(ii) Arbitrary $A$* (weighted $L^1$)
        #text(size: 0.88em)[
          #only(4)[
            $
              <= c_0 integral_(RR^n) norm(h) thin abs(#pf (h) - #pfk (h)) dif h
            $
          ]
          #only("5-")[
            $
              <= c_0 underbrace(integral_(RR^n) norm(h) thin abs(#pf (h) - #pfk (h)) dif h, -> 0)
            $
          ]
        ]
      ]),
    )
    #v(-0.2em)
    #uncover("6-", punchline[
      Target the weighted $L^1$ norm: $integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h -> 0$
    ])
  ]
])

== Universal Weighted $L^1$ Approximation by GMMs

#v(-0.3em)
#text(size: 0.85em)[
  *Theorem.* Let $n in NN$, and let $#pf : RR^n -> RR$ be a measurable PDF with $integral_(RR^n) norm(h) thin #pf (h) dif h < oo$.

  #pause

  Then there exists a sequence of GMM PDFs $(#pfk)_(K in NN)$ such that
  #v(-0.2em)
  $
    lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h = 0.
  $
]

#pause
#v(0.2em)
#text(size: 0.85em)[
  #punchline[
    Every PDF with finite first moment is a weighted $L^1$ limit of GMM PDFs.
  ]
]

== Natural Language to Lean (1/3)

#v(-0.3em)
#text(size: 0.85em)[
  *Theorem.* Let $n in NN$, and let $#pf : RR^n -> RR$ be a measurable PDF with $integral_(RR^n) norm(h) thin #pf (h) dif h < oo$.
]

#pause

#codeblock(raw-size: 0.95em, hl: colorize-fg)[
  ```lean
  theorem gmm_density_weighted_L1
    (n : ℕ)
    (f : ℝⁿ → ℝ)
    (hfm : Measurable f)
    (hpdf : IsPdf f)
    (hfmom : Integrable (fun h => ‖h‖ * f h)) :
  ```
]

== Natural Language to Lean (2/3)

#v(-0.3em)
#text(size: 0.85em)[
  Then there exists a sequence of GMM PDFs $(#pfk)_(K in NN)$
]

#pause

#codeblock(raw-size: 0.95em, hl: colorize-fg)[
  ```lean
    ∃ g : ℕ → ℝⁿ → ℝ,
      (∀ K, IsGmmPdf (g K)) ∧
  ```
]

== Natural Language to Lean (3/3)

#v(-0.4em)
#text(size: 0.85em)[
  such that $lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h = 0$, i.e.,
  #v(-0.3em)
  $
    forall epsilon > 0, quad exists K_0 in NN, quad forall K >= K_0, quad integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h < epsilon.
  $
]

#pause

#codeblock(raw-size: 0.95em, hl: colorize-fg)[
  ```lean
      (∀ ε > 0, ∃ K₀, ∀ K ≥ K₀,
        ∫ h, (1 + ‖h‖) * |f h - g K h| < ε)
  ```
]

== Theorem in Lean

#v(-0.2em)
#codeblock(raw-size: 1.0em, hl: colorize-fg)[
  ```lean
  theorem gmm_density_weighted_L1
    (n : ℕ)
    (f : ℝⁿ → ℝ)
    (hfm : Measurable f)
    (hpdf : IsPdf f)
    (hfmom : Integrable (fun h => ‖h‖ * f h))
    :
    ∃ g : ℕ → ℝⁿ → ℝ,
      (∀ K, IsGmmPdf (g K)) ∧
      (∀ ε > 0, ∃ K₀, ∀ K ≥ K₀,
        ∫ h, (1 + ‖h‖) * |f h - g K h| < ε)
  ```
]

= Conditional Mean Estimation

== GMM--CME Universality

#v(-0.5em)
#text(size: 0.76em)[
  *Theorem.* Let $A in RR^(d times n)$ be *arbitrary*, $S succ 0$, and let $#pf$ be a measurable PDF with $integral_(RR^n) norm(h)^2 thin #pf (h) dif h < oo$.

  #pause
  Then there exists a sequence of GMMs $(#pfk)_(K in NN)$ whose CMEs $#cmek$ satisfy:

  #pause
  + *Locally uniform convergence:* for every radius $r > 0$,
    #v(-0.4em)
    $
      lim_(K -> oo) sup_(norm(y) <= r) norm(#cmek#h(0em) (y) - #cme#h(0em) (y)) = 0.
    $
    #v(-0.4em)
  #pause
  + *Full-vector $L^2$ convergence:* if $ker A = {0}$,
    #v(-0.4em)
    $
      lim_(K -> oo) EE[norm(#cmek#h(0em) (Y) - #cme#h(0em) (Y))^2] = 0.
    $
    #v(-0.4em)
  #pause
  + *Asymptotic MSE optimality:* if $ker A = {0}$,
    #v(-0.4em)
    $
      lim_(K -> oo) EE[norm(#cmek#h(0em) (Y) - H)^2] = EE[norm(#cme#h(0em) (Y) - H)^2].
    $
]

== Beyond Injective $A$

#v(-0.5em)
#text(size: 0.78em)[
  - What if $ker A != {0}$ (underdetermined / rank-deficient $A$)?
    #pause
    - *Predicted-observation $L^2$ convergence* still holds for arbitrary $A$:
      #v(-0.3em)
      $
        lim_(K -> oo) EE[norm(A(#cmek#h(0em) (Y) - #cme#h(0em) (Y)))^2] = 0.
      $
      #v(-0.3em)
    #pause
  - *Fix for bounded-support priors* ($#pf (h) = 0$ for $norm(h) > R$):
    - Radially clipping $#cmek$ to $overline(B)(0, R)$ restores full-vector locally uniform, $L^2$, and MSE convergence for *arbitrary* $A in RR^(d times n)$ --- with no compact-support assumption on $#pfk$.
]

#pause
#v(-0.1em)
#text(size: 0.8em)[
  #punchline[
    Full proofs (and all counterexamples) are in the paper & Lean repository.
  ]
]

== Summary

#v(-0.2em)
- *Lean + agents* is a working loop for formalizing real mathematics
- *GMMs* are universal approximators in weighted $L^1$ norm
- *Closed-form GMM CMEs* converge locally uniformly, in $L^2$, and achieve asymptotic MSE optimality

#pause

#v(0.2em)
#punchline[Verify it yourself!]
- Code: #link("https://github.com/michael-koller-91/cme-lean")[github.com/michael-koller-91/cme-lean]
- Paper: #link("https://hexagonmath.org/2612.09525v1")[hexagonmath.org/2612.09525v1]
#place(bottom + right, image("images/qr-code.jpg", width: 26%))
