#import "@preview/theorion:0.6.1": *
#import "@preview/equate:0.3.2": equate
#show: show-theorion
#show: equate.with(breakable: true, sub-numbering: false)

#set page(
  paper: "a4",
  margin: 2cm,
  header: align(
    right + horizon,
    context document.title,
  ),
  numbering: "1",
  columns: 1,
)
#set heading(numbering: "1.")
#set math.equation(numbering: "(1)")

#set text(lang: "en")
#set par(justify: true)

#show title: set text(size: 17pt)
#show title: set align(center)

#let lean(name) = box(
  fill: luma(240),
  inset: (x: 4pt, y: 1pt),
  radius: 3pt,
  baseline: 0pt,
  text(size: 0.78em, font: "DejaVu Sans Mono", name),
)

#let make-acronym(short, long) = {
  let uses = counter("acronym-" + short)
  context {
    if uses.get().first() == 0 {
      uses.step()
      [#long (#short)]
    } else {
      [#short]
    }
  }
}

#let cme = make-acronym("CME", "Conditional Mean Estimator")

#title[Locally Uniform Convergence of the CME]
#set document(title: "Locally Uniform Convergence of the CME", author: "Michael Koller")
#align(center)[
  Michael Koller
  #text(size: 9pt, fill: luma(100))[with assistance from Antigravity (Gemini)]
]

This note outlines a proof of the locally uniform convergence of the #cme under weighted $L^1$ convergence of the prior densities (formalized as #lean("cme_uniform_balls_R") in `Main.lean`).

= Setup and Notation

Throughout, let $m, n in NN$, let $norm(dot)$ denote the Euclidean norm (on $RR^m$ or $RR^n$, clear from context), let $S in RR^(m times m)$ be a positive definite covariance matrix, and let $A in RR^(m times n)$ be an arbitrary observation matrix (with no rank assumption).

- *Weighted $L^1$ norm:* For a measurable function $g : RR^n -> RR$, write
  $
    norm(g)_(L^1_w) := integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h,
  $
  and say that $g in L^1_w (RR^n)$ if $norm(g)_(L^1_w) < oo$.

- *Gaussian noise density:* For $y in RR^m$ and $h in RR^n$, let $g_(0, S)$ denote the multivariate Gaussian PDF on $RR^m$ with mean $0$ and covariance $S$, and define the noise likelihood (#lean("noiseDensR"))
  $
    p_n (y, h) := g_(0, S)(y - A h) = c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h)),
  $
  where the normalization constant is
  $
    c_0 := ((2 pi)^(m slash 2) sqrt(det S))^(-1) > 0.
  $

- *Marginal observation density:* Given a measurable PDF $f : RR^n -> RR$, define the induced marginal density on $RR^m$ (#lean("fyPDFR")) by
  $
    f_y (y) := integral_(RR^n) p_n (y, h) thin f(h) thin dif h.
  $
  For a sequence of measurable PDFs $(f^((K)))_(K in NN)$ on $RR^n$, we write $f_y^((K))(y) := integral_(RR^n) p_n (y, h) thin f^((K))(h) thin dif h$.

- *Conditional mean estimator:* Given a measurable PDF $f : RR^n -> RR$, define the #cme $hat(h) : RR^m -> RR^n$ (#lean("cmeR")) by
  $
    hat(h)(y) := integral_(RR^n) (p_n (y, h) thin f(h)) / (f_y (y)) thin h thin dif h.
  $
  Similarly, for each $K in NN$, let $hat(h)^((K))(y)$ denote the #cme associated with $f^((K))$.

- *Closed ball:* For $r > 0$, write $overline(B)(0, r) := {y in RR^m : norm(y) <= r}$.

= Lemmas

#lemma[Properties of the noise and marginal densities #lean("fy_pos_R") #lean("fy_cont_R") #lean("fy_min_pos_R")][
  Let $f : RR^n -> RR$ be a measurable PDF.
  + *(Pointwise bounds)* For all $y in RR^m$ and $h in RR^n$,
    $
      0 < p_n (y, h) <= c_0.
    $
  + *(Strict positivity)* For every $y in RR^m$, $f_y (y) > 0$.
  + *(Continuity)* The function $y |-> f_y (y)$ is continuous on $RR^m$.
  + *(Local lower bound)* For every $r > 0$, there exists $m' > 0$ such that
    $
      f_y (y) >= m' #h(1.5em) forall y in overline(B)(0, r).
    $
] <lem:fy-properties>

#proof[
  + Since $S$ is positive definite, we have $det S > 0$ and thus $c_0 = ((2 pi)^(m slash 2) sqrt(det S))^(-1) > 0$. Because the exponential function is strictly positive on $RR$, it follows immediately that
    $
      p_n (y, h) = c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h)) > 0
    $
    for all $y in RR^m$ and $h in RR^n$.

    For the upper bound, note that $S^(-1)$ is positive semidefinite: since $S$ is symmetric and positive definite, for every $u in RR^m$ we have
    $
      u^top S^(-1) u = (S (S^(-1) u))^top (S^(-1) u) = (S^(-1) u)^top S (S^(-1) u) >= 0.
    $
    Applying this to $u = y - A h$ gives $- 1/2 (y - A h)^top S^(-1) (y - A h) <= 0$, so
    $
      exp(- 1/2 (y - A h)^top S^(-1) (y - A h)) <= 1.
    $
    Multiplying by $c_0 > 0$ yields $p_n (y, h) <= c_0$.

  + Fix $y in RR^m$. Because $f$ is a measurable PDF ($f >= 0$ and $integral_(RR^n) f(h) thin dif h = 1$) and $h |-> p_n (y, h)$ is continuous (hence measurable) with $0 < p_n (y, h) <= c_0$ by part 1, the integrand $h |-> p_n (y, h) thin f(h)$ is measurable, nonnegative, and satisfies
    $
      0 <= p_n (y, h) thin f(h) <= c_0 thin f(h) #h(1.5em) forall h in RR^n.
    $
    Since $c_0 thin f in L^1 (RR^n)$, the integrand is integrable and $f_y (y) = integral_(RR^n) p_n (y, h) thin f(h) thin dif h >= 0$.

    Suppose for the sake of contradiction that $f_y (y) = 0$. Because the integrand is nonnegative and integrable, it must vanish almost everywhere: $p_n (y, h) thin f(h) = 0$ for Lebesgue-almost every $h in RR^n$. Since $p_n (y, h) > 0$ for every $h in RR^n$ by part 1, this forces $f(h) = 0$ almost everywhere on $RR^n$. Hence
    $
      integral_(RR^n) f(h) thin dif h = 0,
    $
    contradicting that $f$ is a PDF. Therefore $f_y (y) > 0$.

  + To show that $f_y (y) = integral_(RR^n) p_n (y, h) thin f(h) thin dif h$ is continuous on $RR^m$, we apply continuity under the integral sign (dominated convergence):
    - For each fixed $y in RR^m$, the map $h |-> p_n (y, h) thin f(h)$ is measurable.
    - For each fixed $h in RR^n$, the Gaussian density $y |-> p_n (y, h) = c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h))$ is continuous on $RR^m$, and hence so is $y |-> p_n (y, h) thin f(h)$.
    - By part 1 and $f >= 0$, we have the uniform domination
      $
        |p_n (y, h) thin f(h)| = p_n (y, h) thin f(h) <= c_0 thin f(h) #h(1.5em) forall y in RR^m, thin forall h in RR^n,
      $
      where $h |-> c_0 thin f(h)$ is integrable on $RR^n$ because $f$ is a PDF.

    By the dominated convergence theorem, $y |-> f_y (y)$ is continuous on $RR^m$.

  + Fix $r > 0$. The closed ball $overline(B)(0, r) subset.eq RR^m$ is nonempty (since $0 in overline(B)(0, r)$) and compact. Because $f_y$ is continuous on $RR^m$ by part 3, the extreme value theorem implies that $f_y$ attains its minimum on $overline(B)(0, r)$ at some point $y_0 in overline(B)(0, r)$. Setting $m' := f_y (y_0)$, part 2 yields $m' > 0$, and by minimality $f_y (y) >= m'$ for all $y in overline(B)(0, r)$.
]

#lemma[Uniform convergence of marginal densities #lean("uniform_convergence_fyR")][
  Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be measurable PDFs such that
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0.
  $
  Then for every $epsilon > 0$, there exists $K_0 in NN$ such that for all $K >= K_0$ and all $y in RR^m$,
  $
    |f_y (y) - f_y^((K))(y)| <= c_0 thin epsilon.
  $
] <lem:fy-uniform-conv>

#proof[
  Fix $epsilon > 0$. Since $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$, there exists $K_0 in NN$ such that $norm(f - f^((K)))_(L^1_w) < epsilon$ for all $K >= K_0$.

  Now fix any $K >= K_0$ and any $y in RR^m$. Because $f$ and $f^((K))$ are measurable PDFs and $0 < p_n (y, h) <= c_0$ by part 1 of @lem:fy-properties, the functions $h |-> p_n (y, h) thin f(h)$ and $h |-> p_n (y, h) thin f^((K))(h)$ are integrable on $RR^n$ (dominated by $c_0 thin f$ and $c_0 thin f^((K))$, respectively). Likewise, $h |-> |f(h) - f^((K))(h)|$ is integrable because $|f(h) - f^((K))(h)| <= f(h) + f^((K))(h)$, and $h |-> (1 + norm(h)) thin |f(h) - f^((K))(h)|$ is integrable because $norm(f - f^((K)))_(L^1_w) < epsilon < oo$.

  By linearity of the integral, the triangle inequality for integrals, the bound $0 < p_n (y, h) <= c_0$ from @lem:fy-properties, and $1 <= 1 + norm(h)$, we obtain
  $
    |f_y (y) - f_y^((K))(y)|
      &= abs(integral_(RR^n) p_n (y, h) thin (f(h) - f^((K))(h)) thin dif h) \
      &<= integral_(RR^n) p_n (y, h) thin |f(h) - f^((K))(h)| thin dif h \
      &<= c_0 integral_(RR^n) |f(h) - f^((K))(h)| thin dif h \
      &<= c_0 integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h \
      &= c_0 thin norm(f - f^((K)))_(L^1_w)
      <= c_0 thin epsilon.
  $
]

#lemma[Uniform posterior moment bound #lean("posterior_moment_bound_R")][
  Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$). Then for every $y in RR^m$,
  $
    norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h)
      <= c_0 integral_(RR^n) norm(h) thin f(h) thin dif h.
  $
] <lem:posterior-moment-bound>

#proof[
  Fix $y in RR^m$. Since $f >= 0$ and $0 < p_n (y, h) <= c_0$ by part 1 of @lem:fy-properties, for every $h in RR^n$ we have
  $
    norm(p_n (y, h) thin f(h) thin h)
      = p_n (y, h) thin f(h) thin norm(h)
      <= c_0 thin norm(h) thin f(h).
  $
  Because $f$ has finite first moment, $h |-> c_0 thin norm(h) thin f(h)$ is integrable on $RR^n$; hence the measurable integrand $h |-> p_n (y, h) thin f(h) thin h$ is also integrable. By the triangle inequality for integrals and monotonicity,
  $
    norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h)
      <= integral_(RR^n) norm(p_n (y, h) thin f(h) thin h) thin dif h
      <= c_0 integral_(RR^n) norm(h) thin f(h) thin dif h.
  $
]

#lemma[Two-term decomposition of the CME difference #lean("cme_decomp_R")][
  Let $f, tilde(f) : RR^n -> RR$ be measurable PDFs such that $f$ has finite first moment and $norm(f - tilde(f))_(L^1_w) < oo$. Let $f_y, tilde(f)_y$ and $hat(h), tilde(h)$ denote the corresponding marginal densities and #cme;s. Then for every $y in RR^m$ with $f_y (y) != 0$ and $tilde(f)_y (y) != 0$, all relevant integrals exist and
  $
    tilde(h)(y) - hat(h)(y)
      = 1 / (tilde(f)_y (y)) integral_(RR^n) p_n (y, h) thin (tilde(f)(h) - f(h)) thin h thin dif h
        + (f_y (y) - tilde(f)_y (y)) / (tilde(f)_y (y) thin f_y (y)) integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h.
  $
] <lem:cme-decomp>

#proof[
  We first show that $tilde(f)$ also has finite first moment. For every $h in RR^n$, since $tilde(f)(h) <= |tilde(f)(h) - f(h)| + f(h)$ and $norm(h) <= 1 + norm(h)$, we have
  $
    0 <= norm(h) thin tilde(f)(h)
      <= (1 + norm(h)) thin |f(h) - tilde(f)(h)| + norm(h) thin f(h).
  $
  The right-hand side is integrable on $RR^n$ because $norm(f - tilde(f))_(L^1_w) < oo$ and $f$ has finite first moment; hence $h |-> norm(h) thin tilde(f)(h)$ is integrable as well.

  Fix $y in RR^m$ with $f_y (y) != 0$ and $tilde(f)_y (y) != 0$ (in fact $f_y (y) > 0$ and $tilde(f)_y (y) > 0$ by part 2 of @lem:fy-properties). Using $0 < p_n (y, h) <= c_0$ from part 1 of @lem:fy-properties and nonnegativity of $f$ and $tilde(f)$, we obtain the pointwise norm bounds
  $
    norm((p_n (y, h) thin f(h)) / (f_y (y)) thin h) &<= c_0 / (f_y (y)) thin norm(h) thin f(h), \
    norm((p_n (y, h) thin tilde(f)(h)) / (tilde(f)_y (y)) thin h) &<= c_0 / (tilde(f)_y (y)) thin norm(h) thin tilde(f)(h), \
    norm(p_n (y, h) thin f(h) thin h) &<= c_0 thin norm(h) thin f(h), \
    norm(p_n (y, h) thin (tilde(f)(h) - f(h)) thin h) &<= c_0 thin (1 + norm(h)) thin |f(h) - tilde(f)(h)|.
  $
  Since each right-hand side is integrable on $RR^n$ and each integrand on the left-hand side is measurable, all four vector-valued integrands on the left-hand side are integrable.

  Next, subtracting and adding $(p_n (y, h) thin f(h)) / (tilde(f)_y (y))$ gives, for every $h in RR^n$,
  $
    (p_n (y, h) thin tilde(f)(h)) / (tilde(f)_y (y)) - (p_n (y, h) thin f(h)) / (f_y (y))
      = 1 / (tilde(f)_y (y)) thin p_n (y, h) thin (tilde(f)(h) - f(h))
        + (f_y (y) - tilde(f)_y (y)) / (tilde(f)_y (y) thin f_y (y)) thin p_n (y, h) thin f(h).
  $
  Multiplying by $h$, integrating over $RR^n$, and applying linearity of the integral (justified by the integrability verified above) yields
  $
    tilde(h)(y) - hat(h)(y)
      &= integral_(RR^n) ((p_n (y, h) thin tilde(f)(h)) / (tilde(f)_y (y)) - (p_n (y, h) thin f(h)) / (f_y (y))) thin h thin dif h \
      &= 1 / (tilde(f)_y (y)) integral_(RR^n) p_n (y, h) thin (tilde(f)(h) - f(h)) thin h thin dif h
        + (f_y (y) - tilde(f)_y (y)) / (tilde(f)_y (y) thin f_y (y)) integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h.
  $
]

= Main Theorem

#theorem[Locally uniform convergence of the CME #lean("cme_uniform_balls_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be positive definite, and let $A in RR^(m times n)$ be an arbitrary matrix. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ converging to $f$ in weighted $L^1$:
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h = 0.
  $
  Then for every radius $r > 0$, the sequence of #cme;s $(hat(h)^((K)))_(K in NN)$ converges to $hat(h)$ uniformly on the closed ball $overline(B)(0, r)$:
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
] <thm:cme-uniform-balls-R>

#proof[
  Fix $r > 0$. By part 4 of @lem:fy-properties, there exists $m' > 0$ such that $f_y (y) >= m'$ for all $y in overline(B)(0, r)$. Set $M_1 := m' slash 2 > 0$, write $I_f := integral_(RR^n) norm(h) thin f(h) thin dif h in [0, oo)$, and define
  $
    D := c_0 / M_1 + c_0^2 / (M_1 m') thin I_f.
  $
  Note that $D > 0$ since $c_0 / M_1 > 0$ and the second term is nonnegative.

  Fix an arbitrary $epsilon > 0$, and let
  $
    delta := min { epsilon / D, thin m' / (2 c_0) } > 0.
  $
  Since $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$, there exists $K_1 in NN$ such that $norm(f - f^((K)))_(L^1_w) < delta$ for all $K >= K_1$. Moreover, by @lem:fy-uniform-conv, there exists $K_2 in NN$ such that $|f_y (y) - f_y^((K))(y)| <= c_0 thin delta$ for all $K >= K_2$ and all $y in RR^m$.

  Set $K_0 := max {K_1, K_2}$, and consider any $K >= K_0$ and any $y in overline(B)(0, r)$. Because $c_0 thin delta <= m' slash 2$, we obtain the uniform lower bound
  $
    f_y^((K))(y)
      >= f_y (y) - |f_y (y) - f_y^((K))(y)|
      >= m' - c_0 thin delta
      >= m' - m' / 2
      = M_1 > 0.
  $
  Since $f_y (y) >= m' > 0$, $f_y^((K))(y) >= M_1 > 0$, $f$ has finite first moment, and $norm(f - f^((K)))_(L^1_w) < delta < oo$, @lem:cme-decomp gives
  $
    hat(h)^((K))(y) - hat(h)(y) = T_1 + T_2,
  $
  where
  $
    T_1 &:= 1 / (f_y^((K))(y)) integral_(RR^n) p_n (y, h) thin (f^((K))(h) - f(h)) thin h thin dif h, \
    T_2 &:= (f_y (y) - f_y^((K))(y)) / (f_y^((K))(y) thin f_y (y)) integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h.
  $

  We bound the two terms separately:
  - For $T_1$, applying the triangle inequality for integrals, $0 < p_n (y, h) <= c_0$ (part 1 of @lem:fy-properties), $norm(h) <= 1 + norm(h)$, and $f_y^((K))(y) >= M_1$, we get
    $
      norm(T_1)
        &<= 1 / (f_y^((K))(y)) integral_(RR^n) p_n (y, h) thin norm(h) thin |f(h) - f^((K))(h)| thin dif h \
        &<= c_0 / M_1 integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h
        = c_0 / M_1 thin norm(f - f^((K)))_(L^1_w)
        <= c_0 / M_1 thin delta.
    $
  - For $T_2$, using $|f_y (y) - f_y^((K))(y)| <= c_0 thin delta$, $f_y^((K))(y) thin f_y (y) >= M_1 m'$, and @lem:posterior-moment-bound, we get
    $
      norm(T_2)
        &= (|f_y (y) - f_y^((K))(y)|) / (f_y^((K))(y) thin f_y (y)) norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h) \
        &<= (c_0 thin delta) / (M_1 m') dot c_0 thin I_f
        = c_0^2 / (M_1 m') thin I_f thin delta.
    $

  Combining both estimates via the triangle inequality and using $delta <= epsilon slash D$, we obtain
  $
    norm(hat(h)(y) - hat(h)^((K))(y))
      = norm(hat(h)^((K))(y) - hat(h)(y))
      <= norm(T_1) + norm(T_2)
      <= (c_0 / M_1 + c_0^2 / (M_1 m') thin I_f) delta
      = D thin delta
      <= epsilon.
  $
  Since this bound holds for every $y in overline(B)(0, r)$, taking the supremum gives
  $
    sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) <= epsilon #h(1.5em) forall K >= K_0.
  $
  As $epsilon > 0$ was arbitrary, we conclude that
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
]
