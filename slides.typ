#import "@preview/touying:0.8.0": *
#import themes.metropolis: *
#import "@preview/fletcher:0.6.0" as fletcher: diagram, edge, node

#show: metropolis-theme.with(
  aspect-ratio: "16-9",
  footer: self => self.info.title,
  config-info(
    title: [Formalizing GMM-Based Conditional Mean Estimation in Lean],
    author: [Michael Koller],
    date: [January 2027],
  ),
)

#set text(font: "Inter")
#set enum(numbering: n => text(number-width: "tabular")[#n.])

// Star quantities of the GMM story, color-coded so the talk can say
// "replace magenta with blue": magenta = true density f (unknown),
// blue = its GMM approximation f^((K)).
#let c-f = rgb("#be185d")
#let c-fk = rgb("#2563eb")
#let pf = text(fill: c-f)[$f$]
#let pfk = text(fill: c-fk)[$f^((K))$]
#let cme = text(fill: c-f)[$hat(h)$]
#let cmek = text(fill: c-fk)[$hat(h)^((K))$]

// `hl` optionally colors whole-word `f` (magenta) and `g` (blue) inside
// the code block while preserving Typst's syntax highlighting.
#let codeblock(raw-size: 0.8em, hl: false, body) = block(
  fill: rgb("#f6f8fa"),
  stroke: 0.5pt + rgb("#d0d7de"),
  inset: 0.6em,
  radius: 0.3em,
  width: 100%,
)[
  #show raw: set text(size: raw-size)
  #show raw: set par(leading: 0.3em)
  #if hl [
    #show regex("\\bf\\b"): set text(fill: c-f)
    #show regex("\\bg\\b"): set text(fill: c-fk)
    #body
  ] else [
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
  fill: rgb("#f3f6f8"),
  stroke: (left: 3pt + rgb("#eb811b")),
  inset: 0.75em,
  radius: (right: 0.3em),
  width: 100%,
  align(center, text(fill: rgb("#23373b"), weight: "semibold", body)),
)

#title-slide()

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

== Definitions & Theorems in Lean

#codeblock(raw-size: 0.92em)[
  ```lean
  def IsPdf (f : ℝⁿ → ℝ) : Prop :=
    0 ≤ f                             -- nonnegative
    ∧                                 -- and
    ∫ h, f h = 1                      -- integrates to 1
  ```
]

#pause

#codeblock(raw-size: 0.92em)[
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

#v(0.5em)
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
#punchline[
  Not one line of the proofs was written by hand --- \ the human contribution was
  definitions and theorem statements.
]

= Gaussian Mixture Models (GMMs)

== What is a GMM?

#v(-0.2em)
A *Gaussian Mixture Model (GMM)* PDF on $RR^n$ is a convex combination of $K$ multivariate Gaussian densities:
$
  #pfk (h) = sum_(i=1)^K w_i thin g_(mu_i, Sigma_i)(h),
$
where $w_i >= 0$, $sum_(i=1)^K w_i = 1$, and $g_(mu_i, Sigma_i)$ is a Gaussian PDF.

== Universal Weighted $L^1$ Approximation by GMMs

*New Theorem.* Let $n in NN$, and let $#pf : RR^n -> RR$ be a PDF with $integral_(RR^n) norm(h) thin #pf (h) dif h < oo$.

#pause

Then there exists a sequence of GMMs $(#pfk)_(K in NN)$ such that
#v(-0.2em)
$
  lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h = 0.
$

#pause
#v(0.2em)
#punchline[
  Every PDF with finite first moment is a weighted $L^1$ limit of GMMs.
]

== Natural Language to Lean (1/3)

*New Theorem.* Let $n in NN$, and let $#pf : RR^n -> RR$ be a PDF with $integral_(RR^n) norm(h) thin #pf (h) dif h < oo$.

#pause

#codeblock(raw-size: 0.95em, hl: true)[
  ```lean
  theorem gmm_density_weighted_L1
    (n : ℕ)
    (f : ℝⁿ → ℝ)
    (hpdf : IsPdf f)
    (hfmom : Integrable (fun h => ‖h‖ * f h))
  ```
]

== Natural Language to Lean (2/3)

Then there exists a sequence of GMMs $(#pfk)_(K in NN)$

#pause

#codeblock(raw-size: 0.95em, hl: true)[
  ```lean
    :                           -- then
    ∃ g : ℕ → ℝⁿ → ℝ,           -- there exists a sequence of functions
      (∀ K, IsGmmPdf (g K)) ∧   -- all functions are GMMs
  ```
]

== Natural Language to Lean (3/3)

such that
#v(-0.2em)
$
  lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h = 0.
$

#pause

#codeblock(raw-size: 0.95em, hl: true)[
  ```lean
      Tendsto (fun K => ∫ h, (1 + ‖h‖) * |f h - g K h|)
        atTop (nhds 0)          -- as K → ∞, converges to 0
  ```
]

== Theorem in Lean

#v(-0.2em)
#codeblock(raw-size: 1.0em, hl: true)[
  ```lean
  theorem gmm_density_weighted_L1
    (n : ℕ)
    (f : ℝⁿ → ℝ)
    (hpdf : IsPdf f)
    (hfmom : Integrable (fun h => ‖h‖ * f h))
    :                           -- then
    ∃ g : ℕ → ℝⁿ → ℝ,           -- there exists a sequence of functions
      (∀ K, IsGmmPdf (g K)) ∧   -- all functions are GMMs
      Tendsto (fun K => ∫ h, (1 + ‖h‖) * |f h - g K h|)
        atTop (nhds 0)          -- as K → ∞, converges to 0
  ```
]

= Conditional Mean Estimation

== Channel Estimation Setup: Big Picture

#v(-0.5em)
#text(size: 0.85em)[
  #grid(
    columns: (0.92fr, 1.08fr),
    gutter: 0.8em,
    align: top,
    [
      *The signal model*

      $ Y = A H + N quad in RR^d $

      #pause
      - observation matrix: $A in RR^(d times n)$
      - channel with PDF: $H tilde #pf$ on $RR^n$
      - Gaussian noise with PDF: $N tilde g_(0, S)$ on $RR^d$
      - observation with PDF: $Y tilde f_y$
      #pause
      - *but #pf is not known!*
    ],
    pause,

    [
      *Estimation*
      - MSE-optimal: Conditional Mean Estimator (CME)
      #v(-0.3em)

      #text(size: 1.15em)[
        $
          #cme#h(0em) (y) = 1 / (f_y (y)) integral_(RR^n) h thin g_(0, S)(y - A h) #pf (h) dif h
        $
      ]

      #v(-0.3em)
      #pause
      - let GMM #pfk approximate #pf
      #pause
      - GMM CME (available in *closed form*):
      #v(-0.3em)

      #text(size: 1.15em)[
        $
          #cmek#h(0em) (y) = 1 / (f_y^((K)) (y)) integral_(RR^n) h thin g_(0, S)(y - A h) #pfk (h) dif h
        $
      ]

      #v(-0.3em)
      #pause
      - *Goal:* $#cmek#h(0em) (y)$ approximates $#cme#h(0em) (y)$
    ],
  )
]

#slide(title: [Why Weighted $L^1$?], repeat: 7, self => [
  #let (uncover, only) = utils.methods(self)

  #v(-0.4em)
  #text(size: 0.9em)[
    Bounding $norm(#cme#h(0em) (y) - #cmek#h(0em) (y))$ boils down to controlling:
    #v(-0.3em)
    $
      integral_(RR^n) norm(h) thin g_(0, S)(y - A h) thin abs(#pf (h) - #pfk (h)) dif h
    $
    #v(-0.1em)
    #grid(
      columns: (1.28fr, 0.92fr),
      gutter: 0.6em,
      uncover("2-", block(
        fill: rgb("#f6f8fa"),
        stroke: 0.5pt + rgb("#d0d7de"),
        inset: 0.45em,
        radius: 0.3em,
        width: 100%,
      )[
        *(i) Invertible $A$* (uniform convergence)
        #block(height: 4.8em, width: 100%, inset: (top: 0.4em))[
          #align(top + center)[
            #text(size: 0.95em)[
              #only(2)[
                $
                  <= sup_h abs(#pf (h) - #pfk (h)) integral_(RR^n) norm(h) thin g_(0, S)(y - A h) dif h
                $
              ]
              #only("3-")[
                $
                  <= underbrace(sup_h abs(#pf (h) - #pfk (h)), -> 0) integral_(RR^n) norm(h) thin g_(0, S)(y - A h) dif h
                $
                #v(-0.4em)
                #uncover("4-", text(size: 0.78em, fill: rgb("#57606a"))[
                  (integral is $oo$ if $A$ is not invertible)
                ])
              ]
            ]
          ]
        ]
      ]),
      uncover("5-", block(
        fill: rgb("#f6f8fa"),
        stroke: 0.5pt + rgb("#d0d7de"),
        inset: 0.45em,
        radius: 0.3em,
        width: 100%,
      )[
        *(ii) Arbitrary $A$* (weighted $L^1$)
        #block(height: 4.8em, width: 100%, inset: (top: 0.4em))[
          #align(top + center)[
            #text(size: 0.95em)[
              #only(5)[
                $
                  <= c_0 thin class("normal", integral_(RR^n) norm(h) thin abs(#pf (h) - #pfk (h)) dif h)
                $
              ]
              #only("6-")[
                $
                  <= c_0 thin underbrace(integral_(RR^n) norm(h) thin abs(#pf (h) - #pfk (h)) dif h, -> 0)
                $
              ]
            ]
          ]
        ]
      ]),
    )
    #v(-0.2em)
    #uncover("7-", punchline[
      From Part 2: GMMs achieve $integral_(RR^n) (1 + norm(h)) thin abs(#pf (h) - #pfk (h)) dif h -> 0$!
    ])
  ]
])

#slide(title: [GMM--CME Universality], repeat: 5, self => [
  #let (uncover, only) = utils.methods(self)

  #v(-0.2em)
  #text(size: 0.86em)[
    *New Theorem.* Let $A in RR^(d times n)$ be *arbitrary* and let $#pf$ be a PDF with $integral_(RR^n) norm(h)^2 thin #pf (h) dif h < oo$.

    Then there exists a sequence of GMMs $(#pfk)_(K in NN)$ whose CMEs $#cmek$ satisfy:

    #v(0.35em)
    #uncover("2-")[
      #enum(start: 1)[
        *Worst-case error on any bounded region:* for every radius $r > 0$,
        #v(-0.1em)
        #text(size: 1.15em)[
          $
            lim_(K -> oo) sup_(norm(y) <= r) norm(#cmek#h(0em) (y) - #cme#h(0em) (y)) = 0.
          $
        ]
      ]
      #v(0.4em)
    ]
    #uncover("3-")[
      #enum(start: 2)[
        *Full-vector $L^2$ convergence:* if $op("null") A = {0}$,
        #v(-0.1em)
        #text(size: 1.15em)[
          $
            lim_(K -> oo) EE[norm(#cmek#h(0em) (Y) - #cme#h(0em) (Y))^2] = 0.
          $
        ]
      ]
      #v(0.4em)
    ]
    #uncover("4-")[
      #enum(start: 3)[
        *Asymptotic MSE optimality:* if $op("null") A = {0}$,
        #v(-0.1em)
        #text(size: 1.15em)[
          $
            lim_(K -> oo) EE[norm(#cmek#h(0em) (Y) - H)^2] = EE[norm(#cme#h(0em) (Y) - H)^2].
          $
        ]
      ]
    ]
  ]

  #only(5)[
    #place(top + left, rect(
      width: 100%,
      height: 100%,
      fill: rgb("#fafafa").transparentize(15%),
      stroke: none,
    ))
    #place(center + horizon, block(
      width: 88%,
      fill: rgb("#f3f6f8"),
      stroke: (left: 4pt + rgb("#eb811b"), rest: 0.75pt + rgb("#d0d7de")),
      inset: 1.0em,
      radius: (right: 0.3em),
      align(center, text(
        size: 1.15em,
        fill: rgb("#23373b"),
        weight: "semibold",
      )[
        One estimator to rule them all:\ closed-form, universal, and asymptotically optimal.
      ]),
    ))
  ]
])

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

#show: appendix

#slide(title: [Backup: What if $op("null") A != {0}$?], repeat: 3, self => [
  #let (uncover, only) = utils.methods(self)

  #v(-0.1em)
  #text(size: 0.95em)[
    - *Predicted-observation $L^2$ convergence* still holds for arbitrary (underdetermined / rank-deficient) $A$:
      #v(-0.2em)
      $
        lim_(K -> oo) EE[norm(#text(fill: rgb("#15803d"))[$A$] (#cmek#h(0em) (Y) - #cme#h(0em) (Y)))^2] = 0.
      $
      #v(0.4em)
    #let item2-part = block(width: 100%, above: 0pt, below: 0pt)[
      - *Bounded-support priors* ($#pf (h) = 0$ for $norm(h) > R$):
        - Radially clipping $#cmek$ to radius $R$ (enforcing $norm(#cmek#h(0em) (y)) <= R$) restores all full-vector results for *arbitrary* $A$.
    ]
    #let item2-full = block(width: 100%, above: 0pt, below: 0pt)[
      - *Bounded-support priors* ($#pf (h) = 0$ for $norm(h) > R$):
        - Radially clipping $#cmek$ to radius $R$ (enforcing $norm(#cmek#h(0em) (y)) <= R$) restores all full-vector results for *arbitrary* $A$.
        - _Intuition:_ the true CME already satisfies $norm(#cme#h(0em) (y)) <= R$, so clipping $#cmek#h(0em) (y)$ can only reduce error.
    ]
    #layout(sz => {
      let h = measure(width: sz.width, item2-full).height
      block(width: 100%, height: h)[
        #align(top)[
          #only(2, item2-part)
          #only("3-", item2-full)
        ]
      ]
    })
  ]
])
