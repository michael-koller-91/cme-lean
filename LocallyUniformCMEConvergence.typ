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
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    let num = numbering("(1)", ..counter(math.equation).at(el.location()))
    link(el.location(), [Equation #num])
  } else {
    it
  }
}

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

This note outlines proofs of the locally uniform convergence of the #cme in two regimes from a single unified two-term decomposition: under weighted $L^1$ convergence of the prior densities for arbitrary observation matrices $A$ (formalized as #lean("cme_uniform_balls_R") in `Main.lean`), and under uniform convergence of continuous prior densities for square invertible $A$ with no moment assumption (formalized as #lean("cme_uniform_balls_inv") in `Main.lean`).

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

#lemma[Two-term decomposition of the CME difference #lean("cme_decomp_R") #lean("cme_decomp")][
  Let $f, tilde(f) : RR^n -> RR$ be measurable PDFs, and let $f_y, tilde(f)_y$ and $hat(h), tilde(h)$ denote the corresponding marginal densities and #cme;s. Fix $y in RR^m$ with $f_y (y) != 0$ and $tilde(f)_y (y) != 0$, and assume that the vector-valued maps
  $
    h |-> p_n (y, h) thin f(h) thin h
    #h(1.5em) "and" #h(1.5em)
    h |-> p_n (y, h) thin tilde(f)(h) thin h
  $ <eq:decomp-integrable>
  are integrable on $RR^n$. Then the integrals defining $hat(h)(y)$, $tilde(h)(y)$, and the difference term below all exist, and
  $
    tilde(h)(y) - hat(h)(y)
      = 1 / (tilde(f)_y (y)) integral_(RR^n) p_n (y, h) thin (tilde(f)(h) - f(h)) thin h thin dif h
        + (f_y (y) - tilde(f)_y (y)) / (tilde(f)_y (y) thin f_y (y)) integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h.
  $
  In particular, the integrability hypothesis @eq:decomp-integrable holds whenever $f$ has finite first moment and $norm(f - tilde(f))_(L^1_w) < oo$.
] <lem:cme-decomp>

#proof[
  Since $h |-> p_n (y, h) thin f(h) thin h$ and $h |-> p_n (y, h) thin tilde(f)(h) thin h$ are integrable on $RR^n$ and $f_y (y), tilde(f)_y (y) != 0$, scaling by $1 / (f_y (y))$ and $1 / (tilde(f)_y (y))$ shows that the integrands defining $hat(h)(y)$ and $tilde(h)(y)$ are integrable, and subtracting shows that $h |-> p_n (y, h) thin (tilde(f)(h) - f(h)) thin h$ is integrable as well.

  Subtracting and adding $(p_n (y, h) thin f(h)) / (tilde(f)_y (y))$ gives, for every $h in RR^n$,
  $
    (p_n (y, h) thin tilde(f)(h)) / (tilde(f)_y (y)) - (p_n (y, h) thin f(h)) / (f_y (y))
      = 1 / (tilde(f)_y (y)) thin p_n (y, h) thin (tilde(f)(h) - f(h))
        + (f_y (y) - tilde(f)_y (y)) / (tilde(f)_y (y) thin f_y (y)) thin p_n (y, h) thin f(h).
  $
  Multiplying by $h$, integrating over $RR^n$, and applying linearity of the integral (justified by the integrability above) yields
  $
    tilde(h)(y) - hat(h)(y)
      &= integral_(RR^n) ((p_n (y, h) thin tilde(f)(h)) / (tilde(f)_y (y)) - (p_n (y, h) thin f(h)) / (f_y (y))) thin h thin dif h \
      &= 1 / (tilde(f)_y (y)) integral_(RR^n) p_n (y, h) thin (tilde(f)(h) - f(h)) thin h thin dif h
        + (f_y (y) - tilde(f)_y (y)) / (tilde(f)_y (y) thin f_y (y)) integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h.
  $

  Finally, suppose $f$ has finite first moment and $norm(f - tilde(f))_(L^1_w) < oo$. For every $h in RR^n$, since $tilde(f)(h) <= |tilde(f)(h) - f(h)| + f(h)$ and $norm(h) <= 1 + norm(h)$, we have
  $
    0 <= norm(h) thin tilde(f)(h)
      <= (1 + norm(h)) thin |f(h) - tilde(f)(h)| + norm(h) thin f(h).
  $
  The right-hand side is integrable on $RR^n$, so $tilde(f)$ also has finite first moment. By part 1 of @lem:fy-properties ($0 < p_n (y, h) <= c_0$),
  $
    norm(p_n (y, h) thin f(h) thin h) <= c_0 thin norm(h) thin f(h)
    #h(1.5em) "and" #h(1.5em)
    norm(p_n (y, h) thin tilde(f)(h) thin h) <= c_0 thin norm(h) thin tilde(f)(h),
  $
  so both measurable integrands are integrable on $RR^n$.
]

#lemma[Gaussian moment bounds for invertible $A$ #lean("norm_mul_noiseDens_zero_le") #lean("noiseDens_moment_uniform") #lean("posterior_moment_bound")][
  Suppose $m = n$ and $A in RR^(n times n)$ is invertible. Let $r > 0$.
  + *(Noise integral)* For every $y in RR^n$,
    $
      integral_(RR^n) p_n (y, h) thin dif h = 1 / (|det A|).
    $
  + *(Uniform noise first moment on balls)* There exists a constant $M_r >= 0$ (depending only on $n$, $S$, $A$, and $r$) such that for every $y in overline(B)(0, r)$,
    $
      integral_(RR^n) norm(h) thin p_n (y, h) thin dif h <= M_r.
    $
  + *(Uniform posterior numerator bound on balls)* There exists a constant $C_r >= 0$ (depending only on $n$, $S$, $A$, and $r$) such that for every $y in overline(B)(0, r)$ and every $h in RR^n$,
    $
      norm(h) thin p_n (y, h) <= C_r.
    $
    In particular, for every measurable PDF $f : RR^n -> RR$ (with no moment assumption) and every $y in overline(B)(0, r)$, the integrand $h |-> p_n (y, h) thin f(h) thin h$ is integrable on $RR^n$ and satisfies
    $
      norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h) <= C_r.
    $
] <lem:invertible-bounds>

#proof[
  Write $p_n (y, h) = g_(0, S)(y - A h)$ and denote by $norm(A^(-1))_("op")$ the operator norm of $A^(-1)$.

  + Applying the affine change of variables $z = y - A h$ (so $dif z = |det A| thin dif h$) and using that $g_(0, S)$ is a PDF gives
    $
      integral_(RR^n) p_n (y, h) thin dif h
        = 1 / (|det A|) integral_(RR^n) g_(0, S)(z) thin dif z
        = 1 / (|det A|).
    $

  + Let $I_G := integral_(RR^n) norm(z) thin g_(0, S)(z) thin dif z < oo$ denote the finite first moment of the centered Gaussian PDF $g_(0, S)$. With the same substitution $z = y - A h$, we have $h = A^(-1)(y - z)$ and hence $norm(h) <= norm(A^(-1))_("op") (norm(y) + norm(z))$. For every $y in overline(B)(0, r)$,
    $
      integral_(RR^n) norm(h) thin p_n (y, h) thin dif h
        &= 1 / (|det A|) integral_(RR^n) norm(A^(-1)(y - z)) thin g_(0, S)(z) thin dif z \
        &<= (norm(A^(-1))_("op")) / (|det A|) integral_(RR^n) (r + norm(z)) thin g_(0, S)(z) thin dif z
        = (norm(A^(-1))_("op")) / (|det A|) (r + I_G) =: M_r.
    $

  + Since $S^(-1)$ is symmetric and positive definite, its smallest eigenvalue satisfies $alpha > 0$ and $u^top S^(-1) u >= alpha thin norm(u)^2$ for all $u in RR^n$. Using the elementary inequality $t thin e^(-c t^2) <= 1 / (2 sqrt(c))$ (for $t >= 0, c > 0$, following from $e^(c t^2) >= 1 + c t^2 = (sqrt(c) thin t - 1)^2 + 2 sqrt(c) thin t >= 2 sqrt(c) thin t$) with $c = alpha slash 2$ and $t = norm(u)$ gives
    $
      norm(u) thin g_(0, S)(u)
        <= c_0 thin norm(u) thin exp(- alpha / 2 thin norm(u)^2)
        <= c_0 / sqrt(2 alpha) =: D_0 #h(1.5em) forall u in RR^n.
    $
    For any $y in overline(B)(0, r)$ and $h in RR^n$, set $u := y - A h$, so $h = A^(-1)(y - u)$ and $norm(h) <= norm(A^(-1))_("op") (r + norm(u))$. Together with $g_(0, S)(u) <= c_0$ (part 1 of @lem:fy-properties), this yields
    $
      norm(h) thin p_n (y, h)
        <= norm(A^(-1))_("op") (r thin g_(0, S)(u) + norm(u) thin g_(0, S)(u))
        <= norm(A^(-1))_("op") (r thin c_0 + D_0) =: C_r.
    $
    For any measurable PDF $f$ and any $y in overline(B)(0, r)$, it follows that $norm(p_n (y, h) thin f(h) thin h) <= C_r thin f(h) in L^1 (RR^n)$, so the integrand is integrable and the triangle inequality gives
    $
      norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h)
        <= integral_(RR^n) C_r thin f(h) thin dif h
        = C_r.
    $
]

= Unified Principle and Main Theorems

#lemma[Unified locally uniform convergence criterion][
  Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be measurable PDFs, and fix $r > 0$. By part 4 of @lem:fy-properties, choose $m' > 0$ such that $f_y (y) >= m'$ for all $y in overline(B)(0, r)$. Suppose there exist a constant $J_r >= 0$, an index $K_0 in NN$, and nonnegative sequences $(alpha_K)_(K in NN)$, $(beta_K)_(K in NN)$ with $lim_(K -> oo) alpha_K = lim_(K -> oo) beta_K = 0$ such that for all $K >= K_0$ and all $y in overline(B)(0, r)$:
  + the integrands $h |-> p_n (y, h) thin f(h) thin h$ and $h |-> p_n (y, h) thin f^((K))(h) thin h$ are integrable on $RR^n$;
  + $|f_y (y) - f_y^((K))(y)| <= alpha_K$;
  + $norm(integral_(RR^n) p_n (y, h) thin (f^((K))(h) - f(h)) thin h thin dif h) <= beta_K$;
  + $norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h) <= J_r$.

  Then
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
] <lem:unified-balls>

#proof[
  Set $M_1 := m' slash 2 > 0$. Since $alpha_K -> 0$, choose $K_1 >= K_0$ such that $alpha_K <= m' slash 2$ for all $K >= K_1$. Fix any $K >= K_1$ and any $y in overline(B)(0, r)$. By hypothesis (2),
  $
    f_y^((K))(y)
      >= f_y (y) - |f_y (y) - f_y^((K))(y)|
      >= m' - alpha_K
      >= m' - m' / 2
      = M_1 > 0.
  $
  Using hypothesis (1), $f_y (y) >= m' > 0$, and $f_y^((K))(y) >= M_1 > 0$, @lem:cme-decomp gives
  $
    hat(h)^((K))(y) - hat(h)(y) = T_1 + T_2,
  $
  where
  $
    T_1 &:= 1 / (f_y^((K))(y)) integral_(RR^n) p_n (y, h) thin (f^((K))(h) - f(h)) thin h thin dif h, \
    T_2 &:= (f_y (y) - f_y^((K))(y)) / (f_y^((K))(y) thin f_y (y)) integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h.
  $
  By hypotheses (2)–(4) and the lower bounds $f_y (y) >= m'$ and $f_y^((K))(y) >= M_1$,
  $
    norm(T_1) <= beta_K / M_1
    #h(1.5em) "and" #h(1.5em)
    norm(T_2) <= (alpha_K) / (M_1 m') thin J_r.
  $
  The triangle inequality therefore yields, for every $y in overline(B)(0, r)$,
  $
    norm(hat(h)(y) - hat(h)^((K))(y))
      <= norm(T_1) + norm(T_2)
      <= beta_K / M_1 + (J_r) / (M_1 m') thin alpha_K.
  $
  Taking the supremum over $y in overline(B)(0, r)$ and letting $K -> oo$ (since $alpha_K, beta_K -> 0$), we conclude that
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
]

#theorem[Locally uniform convergence under weighted $L^1$ prior convergence #lean("cme_uniform_balls_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be positive definite, and let $A in RR^(m times n)$ be an arbitrary matrix. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ converging to $f$ in weighted $L^1$:
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h = 0.
  $
  Then for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
] <thm:cme-uniform-balls-R>

#proof[
  Fix $r > 0$. Since $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$, choose $K_0 in NN$ such that $norm(f - f^((K)))_(L^1_w) < oo$ for all $K >= K_0$. We verify the hypotheses of @lem:unified-balls with
  $
    alpha_K := c_0 thin norm(f - f^((K)))_(L^1_w),
    #h(1.5em)
    beta_K := c_0 thin norm(f - f^((K)))_(L^1_w),
    #h(1.5em)
    J_r := c_0 integral_(RR^n) norm(h) thin f(h) thin dif h
  $
  for $K >= K_0$ (clearly $alpha_K, beta_K -> 0$ as $K -> oo$):
  + Integrability holds by the last sentence of @lem:cme-decomp, since $f$ has finite first moment and $norm(f - f^((K)))_(L^1_w) < oo$.
  + As in the proof of @lem:fy-uniform-conv, $|f_y (y) - f_y^((K))(y)| <= c_0 thin norm(f - f^((K)))_(L^1_w) = alpha_K$ for all $y in RR^m$.
  + By the triangle inequality, $0 < p_n (y, h) <= c_0$ (part 1 of @lem:fy-properties), and $norm(h) <= 1 + norm(h)$,
    $
      norm(integral_(RR^n) p_n (y, h) thin (f^((K))(h) - f(h)) thin h thin dif h)
        &<= c_0 integral_(RR^n) norm(h) thin |f(h) - f^((K))(h)| thin dif h \
        &<= c_0 integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h
        = beta_K.
    $
  + By @lem:posterior-moment-bound, $norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h) <= J_r$ for all $y in RR^m$.

  Applying @lem:unified-balls yields the claim.
]

#theorem[Locally uniform convergence under uniform prior convergence for invertible $A$ #lean("cme_uniform_balls_inv") #lean("cme_rate_T1") #lean("cme_rate_T2")][
  Let $n in NN$, let $S in RR^(n times n)$ be positive definite, and let $A in RR^(n times n)$ be invertible. Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be continuous PDFs (with no moment assumption on $f$ or $f^((K))$) such that $f^((K)) -> f$ uniformly on $RR^n$:
  $
    lim_(K -> oo) epsilon_K = 0, #h(1.5em) "where" #h(1.5em) epsilon_K := sup_(x in RR^n) |f(x) - f^((K))(x)|.
  $
  Then for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
] <thm:cme-uniform-balls-inv>

#proof[
  Fix $r > 0$. Since $epsilon_K -> 0$, choose $K_0 in NN$ such that $epsilon_K < oo$ for all $K >= K_0$. Let $M_r >= 0$ and $C_r >= 0$ be the constants from parts 2 and 3 of @lem:invertible-bounds. We verify the hypotheses of @lem:unified-balls with
  $
    alpha_K := epsilon_K / (|det A|),
    #h(1.5em)
    beta_K := epsilon_K thin M_r,
    #h(1.5em)
    J_r := C_r
  $
  for $K >= K_0$ (clearly $alpha_K, beta_K -> 0$ as $K -> oo$):
  + Integrability of both $h |-> p_n (y, h) thin f(h) thin h$ and $h |-> p_n (y, h) thin f^((K))(h) thin h$ for all $y in overline(B)(0, r)$ follows directly from part 3 of @lem:invertible-bounds.
  + Using $|f(h) - f^((K))(h)| <= epsilon_K$ and part 1 of @lem:invertible-bounds,
    $
      |f_y (y) - f_y^((K))(y)|
        <= integral_(RR^n) p_n (y, h) thin |f(h) - f^((K))(h)| thin dif h
        <= epsilon_K integral_(RR^n) p_n (y, h) thin dif h
        = epsilon_K / (|det A|) = alpha_K.
    $
  + By the triangle inequality, $|f^((K))(h) - f(h)| <= epsilon_K$, and part 2 of @lem:invertible-bounds,
    $
      norm(integral_(RR^n) p_n (y, h) thin (f^((K))(h) - f(h)) thin h thin dif h)
        <= epsilon_K integral_(RR^n) norm(h) thin p_n (y, h) thin dif h
        <= epsilon_K thin M_r = beta_K.
    $
  + By part 3 of @lem:invertible-bounds, $norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h) <= C_r = J_r$ for all $y in overline(B)(0, r)$.

  Applying @lem:unified-balls yields the claim.
]
