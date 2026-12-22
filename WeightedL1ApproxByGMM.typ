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

#let gmm = make-acronym("GMM", "Gaussian Mixture Model")

#title[Universal Weighted $L^1$ Approximation by GMMs]
#set document(title: "Universal Weighted L¹ Approximation by GMMs", author: "Michael Koller")
#align(center)[
  Michael Koller
  #text(size: 9pt, fill: luma(100))[with assistance from Antigravity (Gemini)]
]

This note outlines a proof of the weighted $L^1$ universal approximation theorem for #gmm PDFs (formalized as #lean("gmm_density_weighted_L1") in `WeightedL1ApproxByGMM.lean`).

= Setup and Notation

Throughout, let $n in NN$ and let $norm(dot)$ denote the Euclidean norm on $RR^n$.

- *Weighted $L^1$ norm:* For a measurable function $g : RR^n -> RR$, write
  $
    norm(g)_(L^1_w) := integral_(RR^n) (1 + norm(x)) thin |g(x)| thin dif x,
  $
  and say that $g in L^1_w (RR^n)$ if $norm(g)_(L^1_w) < oo$.

- *Weighted translation modulus:* For $g in L^1_w (RR^n)$ and $u in RR^n$, define
  $
    G_g (u) := integral_(RR^n) (1 + norm(x)) thin |g(x - u) - g(x)| thin dif x.
  $

- *Half-open box:* For $R > 0$, define $Q_R := [-R, R)^n subset.eq RR^n$.

- *Gaussian PDF and mollifier:* For $mu in RR^n$ and a positive definite matrix $Sigma in RR^(n times n)$, let $g_(mu, Sigma)$ denote the multivariate Gaussian PDF with mean $mu$ and covariance $Sigma$. Given a fixed positive definite matrix $C in RR^(n times n)$ and bandwidth $sigma > 0$, let
  $
    psi_sigma (x) := g_(0, sigma^2 C)(x) = sigma^(-n) g_(0, C)(x slash sigma)
  $
  be the corresponding scaled Gaussian mollifier. Note that $psi_sigma$ is a PDF with finite first moment (i.e., $psi_sigma in L^1_w (RR^n)$), and for any $x_0 in RR^n$ the shifted mollifier satisfies $psi_sigma (x - x_0) = g_(x_0, sigma^2 C)(x)$.

- *GMM PDF:* A finite #gmm PDF with common positive definite covariance $Sigma in RR^(n times n)$ is a function of the form
  $
    f_("GMM")(x) = sum_(i=1)^M w_i thin g_(mu_i, Sigma)(x),
  $
  where $M in NN$, $mu_1, dots, mu_M in RR^n$, $w_i >= 0$ for all $i$, and $sum_(i=1)^M w_i = 1$.

= Lemmas

#lemma[Weighted $L^1$ continuity of translation][
  Let $g in L^1_w (RR^n)$. Then:
  + *(Continuity at zero)* $lim_(u -> 0) G_g (u) = 0$.
  + *(Global linear growth)* For every $u in RR^n$,
    $
      G_g (u) <= (2 + norm(u)) thin norm(g)_(L^1_w).
    $
] <lem:weighted-translation-continuity>

#proof[
  + Set $h(x) := (1 + norm(x)) thin g(x)$. Since $g in L^1_w (RR^n)$, we have $h in L^1 (RR^n)$ with $norm(h)_(L^1) = norm(g)_(L^1_w) < oo$, and also $norm(g)_(L^1) <= norm(g)_(L^1_w) < oo$.

    For any $x, u in RR^n$, adding and subtracting $(1 + norm(x - u)) thin g(x - u) = h(x - u)$ and applying the triangle inequality and reverse triangle inequality yields
    $
      (1 + norm(x)) thin |g(x - u) - g(x)|
        &= |(1 + norm(x)) thin g(x - u) - h(x)| \
        &<= |(1 + norm(x)) thin g(x - u) - (1 + norm(x - u)) thin g(x - u)| + |h(x - u) - h(x)| \
        &= |norm(x) - norm(x - u)| thin |g(x - u)| + |h(x - u) - h(x)| \
        &<= norm(u) thin |g(x - u)| + |h(x - u) - h(x)|.
    $
    Integrating over $x in RR^n$ and using translation invariance of Lebesgue measure on the first term, we obtain
    $
      G_g (u) <= norm(u) thin norm(g)_(L^1) + integral_(RR^n) |h(x - u) - h(x)| thin dif x.
    $

    The first term satisfies $norm(u) thin norm(g)_(L^1) -> 0$ as $u -> 0$. For the second term, fix any $eta > 0$. By density of compactly supported continuous functions $C_c (RR^n)$ in $L^1 (RR^n)$, choose $phi in C_c (RR^n)$ such that $norm(h - phi)_(L^1) < eta slash 3$. Pick $R > 0$ so that $op("supp")(phi) subset.eq B(0, R)$. Then for every $u in RR^n$ with $norm(u) <= 1$, the difference $x |-> phi(x - u) - phi(x)$ vanishes outside the ball $B(0, R + 1)$. Since $phi$ is continuous with compact support, it is uniformly continuous; hence there exists $delta in (0, 1]$ such that whenever $norm(u) < delta$,
    $
      |phi(x - u) - phi(x)| < eta / (3 thin lambda(B(0, R + 1))) #h(1.5em) forall x in RR^n,
    $
    where $lambda$ denotes Lebesgue measure on $RR^n$ (note $0 < lambda(B(0, R + 1)) < oo$). Integrating over $B(0, R + 1)$ gives $norm(phi(dot - u) - phi)_(L^1) < eta slash 3$ for all $norm(u) < delta$. By the triangle inequality and translation invariance of $lambda$,
    $
      norm(h(dot - u) - h)_(L^1)
        &<= norm(h(dot - u) - phi(dot - u))_(L^1) + norm(phi(dot - u) - phi)_(L^1) + norm(phi - h)_(L^1) \
        &= 2 thin norm(h - phi)_(L^1) + norm(phi(dot - u) - phi)_(L^1) < (2 eta) / 3 + eta / 3 = eta.
    $
    Thus $lim_(u -> 0) norm(h(dot - u) - h)_(L^1) = 0$. Combined with $norm(u) thin norm(g)_(L^1) -> 0$, this yields $lim_(u -> 0) G_g (u) = 0$.

  + For every $u in RR^n$, the triangle inequality $|g(x - u) - g(x)| <= |g(x - u)| + |g(x)|$ gives
    $
      G_g (u) <= integral_(RR^n) (1 + norm(x)) thin |g(x - u)| thin dif x + norm(g)_(L^1_w).
    $
    Substituting $z = x - u$ in the first integral and using
    $
      1 + norm(z + u) <= 1 + norm(z) + norm(u) <= (1 + norm(u))(1 + norm(z))
    $
    bounds the first term by $(1 + norm(u)) thin norm(g)_(L^1_w)$. Adding $norm(g)_(L^1_w)$ yields
    $
      G_g (u) <= (1 + norm(u)) thin norm(g)_(L^1_w) + norm(g)_(L^1_w) = (2 + norm(u)) thin norm(g)_(L^1_w).
    $
]

#lemma[Truncation to a bounded box][
  Let $f : RR^n -> RR$ be a measurable PDF with finite first moment (so $f in L^1_w (RR^n)$). For every $R > 0$ large enough that $Z_R := integral_(Q_R) f(h) thin dif h > 0$, define the normalized truncation
  $
    f_R (h) := (f(h) thin bold(1)_(Q_R)(h)) / Z_R.
  $
  Then $f_R$ is a measurable PDF supported in $Q_R$ (hence $f_R in L^1_w (RR^n)$), and
  $
    lim_(R -> oo) norm(f_R - f)_(L^1_w) = 0.
  $
] <lem:truncation>

#proof[
  Since $f$ is a PDF with finite first moment, the nonnegative function $h |-> (1 + norm(h)) f(h)$ belongs to $L^1 (RR^n)$. Moreover, as $R -> oo$, the indicators $bold(1)_(Q_R^c)(h)$ converge pointwise to $0$ (every $h in RR^n$ lies in $Q_R$ once $R > max_i |h_i|$) and satisfy $0 <= bold(1)_(Q_R^c)(h) (1 + norm(h)) f(h) <= (1 + norm(h)) f(h)$. By the dominated convergence theorem,
  $
    lim_(R -> oo) integral_(Q_R^c) (1 + norm(h)) f(h) thin dif h = 0.
  $
  Since $f >= 0$ and $integral_(RR^n) f(h) thin dif h = 1$, we have $Z_R in [0, 1]$ and
  $
    0 <= 1 - Z_R = integral_(Q_R^c) f(h) thin dif h <= integral_(Q_R^c) (1 + norm(h)) f(h) thin dif h -> 0 #h(1.5em) (R -> oo).
  $
  Hence $lim_(R -> oo) Z_R = 1$, and in particular $Z_R > 0$ for all sufficiently large $R$.

  For every such $R$, the function $f_R = (f thin bold(1)_(Q_R)) / Z_R$ is measurable, nonnegative, vanishes outside $Q_R$, and satisfies
  $
    integral_(RR^n) f_R (h) thin dif h = 1 / Z_R integral_(Q_R) f(h) thin dif h = Z_R / Z_R = 1,
  $
  so $f_R$ is a measurable PDF supported in $Q_R$. Because every $h in Q_R = [-R, R)^n$ satisfies $norm(h) <= sqrt(n) R$, we have
  $
    norm(f_R)_(L^1_w) = integral_(Q_R) (1 + norm(h)) f_R (h) thin dif h <= (1 + sqrt(n) R) integral_(Q_R) f_R (h) thin dif h = 1 + sqrt(n) R < oo,
  $
  so $f_R in L^1_w (RR^n)$.

  Finally, splitting the domain of integration into $Q_R$ and $Q_R^c$ and noting that $1 / Z_R - 1 = (1 - Z_R) / Z_R >= 0$ (since $0 < Z_R <= 1$), we obtain
  $
    norm(f_R - f)_(L^1_w)
      &= integral_(Q_R) (1 + norm(h)) abs(f(h) / Z_R - f(h)) thin dif h + integral_(Q_R^c) (1 + norm(h)) abs(0 - f(h)) thin dif h \
      &= (1 - Z_R) / Z_R integral_(Q_R) (1 + norm(h)) f(h) thin dif h + integral_(Q_R^c) (1 + norm(h)) f(h) thin dif h \
      &<= (1 - Z_R) / Z_R thin norm(f)_(L^1_w) + integral_(Q_R^c) (1 + norm(h)) f(h) thin dif h.
  $
  As $R -> oo$, both terms on the right-hand side converge to $0$ (the first because $Z_R -> 1$ and $norm(f)_(L^1_w) < oo$, the second by dominated convergence above). Therefore $lim_(R -> oo) norm(f_R - f)_(L^1_w) = 0$.
]

#lemma[Gaussian smoothing][
  Let $C in RR^(n times n)$ be positive definite, and let $g : RR^n -> RR$ be a measurable PDF with $g in L^1_w (RR^n)$ (in particular, $g = f_R$ from @lem:truncation). For each $sigma > 0$, define the Gaussian-smoothed density
  $
    g_sigma (x) := (psi_sigma * g)(x) = integral_(RR^n) psi_sigma (u) thin g(x - u) thin dif u.
  $
  Then $g_sigma$ is a measurable PDF with $g_sigma in L^1_w (RR^n)$, and
  $
    lim_(sigma -> 0^+) norm(g_sigma - g)_(L^1_w) = 0.
  $
] <lem:gaussian-smoothing>

#proof[
  Since $psi_sigma$ and $g$ are nonnegative and measurable, the map $(x, u) |-> psi_sigma (u) thin g(x - u)$ is nonnegative and measurable on $RR^n times RR^n$. By Tonelli's theorem, $g_sigma$ is measurable, nonnegative, and satisfies
  $
    integral_(RR^n) g_sigma (x) thin dif x
      = integral_(RR^n) psi_sigma (u) (integral_(RR^n) g(x - u) thin dif x) dif u
      = integral_(RR^n) psi_sigma (u) thin dif u
      = 1,
  $
  where we used translation invariance of Lebesgue measure and the fact that both $g$ and $psi_sigma$ are PDFs. Hence $g_sigma$ is a measurable PDF (and in particular finite almost everywhere).

  To check $g_sigma in L^1_w (RR^n)$, apply Tonelli's theorem again, substitute $z = x - u$, and use $1 + norm(z + u) <= (1 + norm(u))(1 + norm(z))$:
  $
    norm(g_sigma)_(L^1_w)
      &= integral_(RR^n) psi_sigma (u) (integral_(RR^n) (1 + norm(x)) thin g(x - u) thin dif x) dif u \
      &= integral_(RR^n) psi_sigma (u) (integral_(RR^n) (1 + norm(z + u)) thin g(z) thin dif z) dif u \
      &<= (integral_(RR^n) (1 + norm(u)) thin psi_sigma (u) thin dif u) norm(g)_(L^1_w)
      = norm(psi_sigma)_(L^1_w) thin norm(g)_(L^1_w) < oo.
  $

  For the convergence, since $integral_(RR^n) psi_sigma (u) thin dif u = 1$, for almost every $x in RR^n$ we may write
  $
    g_sigma (x) - g(x) = integral_(RR^n) psi_sigma (u) (g(x - u) - g(x)) thin dif u.
  $
  By the triangle inequality for integrals and Tonelli's theorem,
  $
    norm(g_sigma - g)_(L^1_w)
      &<= integral_(RR^n) (1 + norm(x)) (integral_(RR^n) psi_sigma (u) thin |g(x - u) - g(x)| thin dif u) dif x \
      &= integral_(RR^n) psi_sigma (u) (integral_(RR^n) (1 + norm(x)) thin |g(x - u) - g(x)| thin dif x) dif u \
      &= integral_(RR^n) psi_sigma (u) thin G_g (u) thin dif u.
  $

  Fix an arbitrary $epsilon > 0$. By part 1 of @lem:weighted-translation-continuity, there exists $delta > 0$ such that $G_g (u) < epsilon / 2$ for all $u in RR^n$ with $norm(u) < delta$. Splitting the domain into ${norm(u) < delta}$ and ${norm(u) >= delta}$, we obtain
  $
    norm(g_sigma - g)_(L^1_w)
      <= integral_(norm(u) < delta) psi_sigma (u) thin G_g (u) thin dif u
        + integral_(norm(u) >= delta) psi_sigma (u) thin G_g (u) thin dif u.
  $
  The first term is bounded by
  $
    integral_(norm(u) < delta) psi_sigma (u) thin G_g (u) thin dif u
      <= epsilon / 2 integral_(RR^n) psi_sigma (u) thin dif u
      = epsilon / 2.
  $
  For the second term, apply part 2 of @lem:weighted-translation-continuity and substitute $u = sigma v$ (noting that $psi_sigma (sigma v) thin sigma^n = g_(0, C)(v) = psi_1 (v)$). For every $sigma in (0, 1]$, this yields
  $
    integral_(norm(u) >= delta) psi_sigma (u) thin G_g (u) thin dif u
      &<= norm(g)_(L^1_w) integral_(norm(u) >= delta) (2 + norm(u)) thin psi_sigma (u) thin dif u \
      &= norm(g)_(L^1_w) integral_(norm(v) >= delta slash sigma) (2 + sigma norm(v)) thin psi_1 (v) thin dif v \
      &<= norm(g)_(L^1_w) integral_(norm(v) >= delta slash sigma) (2 + norm(v)) thin psi_1 (v) thin dif v.
  $
  Because $psi_1 in L^1_w (RR^n)$, the integrand $(2 + norm(v)) thin psi_1 (v)$ lies in $L^1 (RR^n)$. Since $delta slash sigma -> oo$ as $sigma -> 0^+$, the indicators $bold(1)_({norm(v) >= delta slash sigma})(v)$ converge pointwise to $0$, so the dominated convergence theorem implies that this tail integral tends to $0$ as $sigma -> 0^+$. Hence there exists $sigma_0 in (0, 1]$ such that the second term is strictly less than $epsilon / 2$ for all $sigma in (0, sigma_0)$. Combining both bounds gives $norm(g_sigma - g)_(L^1_w) < epsilon$ for all $sigma in (0, sigma_0)$, proving $lim_(sigma -> 0^+) norm(g_sigma - g)_(L^1_w) = 0$.
]

#lemma[Lattice quantization of a smoothed compactly supported PDF][
  Let $C in RR^(n times n)$ be positive definite, let $R > 0$, let $sigma > 0$, and let $g : RR^n -> RR$ be a measurable PDF supported in $Q_R = [-R, R)^n$. For each integer $N >= 1$, set $delta_N := R slash N$ and partition $Q_R$ into the $(2 N)^n$ disjoint half-open cells
  $
    Q_(N, k) := product_(i=1)^n [k_i delta_N, thin (k_i + 1) delta_N), #h(1.5em) k in {-N, dots, N - 1}^n,
  $
  with anchor points $x_(N, k) := delta_N k$ and weights $W_(N, k) := integral_(Q_(N, k)) g(t) thin dif t$. Define
  $
    tilde(g)_(sigma, N)(x) := sum_(k in {-N, dots, N - 1}^n) W_(N, k) thin psi_sigma (x - x_(N, k)) = sum_(k in {-N, dots, N - 1}^n) W_(N, k) thin g_(x_(N, k), thin sigma^2 C)(x).
  $
  Then $tilde(g)_(sigma, N)$ is a #gmm PDF with common covariance $sigma^2 C$, and
  $
    lim_(N -> oo) norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w) = 0,
  $
  where $g_sigma = psi_sigma * g$ as in @lem:gaussian-smoothing.
] <lem:lattice-quantization>

#proof[
  Let $cal(I)_N := {-N, dots, N - 1}^n$. Since $g >= 0$, each weight $W_(N, k) = integral_(Q_(N, k)) g(t) thin dif t$ is nonnegative. Because the $(2 N)^n$ half-open cells ${Q_(N, k)}_(k in cal(I)_N)$ are pairwise disjoint and partition $Q_R = [-R, R)^n$, and $g$ is a PDF supported in $Q_R$, we have
  $
    sum_(k in cal(I)_N) W_(N, k) = sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) thin dif t = integral_(Q_R) g(t) thin dif t = integral_(RR^n) g(t) thin dif t = 1.
  $
  Since $psi_sigma (x - x_(N, k)) = g_(x_(N, k), thin sigma^2 C)(x)$ for every $k in cal(I)_N$, it follows that $tilde(g)_(sigma, N)$ is a finite #gmm PDF with common covariance $sigma^2 C$.

  Next, substituting $t = x - u$ (so $u = x - t$) in the definition of $g_sigma$ and using the partition $Q_R = union.big_(k in cal(I)_N) Q_(N, k)$ together with the support condition $g = 0$ outside $Q_R$, we obtain
  $
    g_sigma (x)
      = integral_(RR^n) psi_sigma (x - t) thin g(t) thin dif t
      = sum_(k in cal(I)_N) integral_(Q_(N, k)) psi_sigma (x - t) thin g(t) thin dif t.
  $
  Writing $W_(N, k) thin psi_sigma (x - x_(N, k)) = integral_(Q_(N, k)) psi_sigma (x - x_(N, k)) thin g(t) thin dif t$ gives
  $
    tilde(g)_(sigma, N)(x) - g_sigma (x)
      = sum_(k in cal(I)_N) integral_(Q_(N, k)) (psi_sigma (x - x_(N, k)) - psi_sigma (x - t)) thin g(t) thin dif t.
  $
  Note that $g_sigma (x)$ is finite for every $x in RR^n$ since $psi_sigma$ is bounded and $g$ integrates to $1$, so this difference is well-defined everywhere.

  Applying the triangle inequality (for the finite sum and the integral) and Tonelli's theorem, we find
  $
    norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w)
      &<= sum_(k in cal(I)_N) integral_(RR^n) (1 + norm(x)) (integral_(Q_(N, k)) g(t) thin |psi_sigma (x - x_(N, k)) - psi_sigma (x - t)| thin dif t) dif x \
      &= sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) (integral_(RR^n) (1 + norm(x)) thin |psi_sigma (x - x_(N, k)) - psi_sigma (x - t)| thin dif x) dif t.
  $
  In the inner integral, substitute $z = x - t$ (so $x = z + t$ and $x - x_(N, k) = z - (x_(N, k) - t)$) and use $1 + norm(z + t) <= (1 + norm(t))(1 + norm(z))$:
  $
    &integral_(RR^n) (1 + norm(x)) thin |psi_sigma (x - x_(N, k)) - psi_sigma (x - t)| thin dif x \
      &quad = integral_(RR^n) (1 + norm(z + t)) thin |psi_sigma (z - (x_(N, k) - t)) - psi_sigma (z)| thin dif z \
      &quad <= (1 + norm(t)) integral_(RR^n) (1 + norm(z)) thin |psi_sigma (z - (x_(N, k) - t)) - psi_sigma (z)| thin dif z \
      &quad = (1 + norm(t)) thin G_(psi_sigma)(x_(N, k) - t).
  $
  For every $k in cal(I)_N$ and every $t in Q_(N, k)$, we have $t in Q_R = [-R, R)^n$ so $norm(t) <= sqrt(n) R$, and $0 <= t_i - (x_(N, k))_i < delta_N$ for each coordinate $i in {1, dots, n}$, so $norm(x_(N, k) - t) <= sqrt(n) thin delta_N = (sqrt(n) R) / N$.

  Now fix an arbitrary $epsilon > 0$. Since $psi_sigma in L^1_w (RR^n)$, part 1 of @lem:weighted-translation-continuity yields $eta > 0$ such that
  $
    G_(psi_sigma)(u) < epsilon / (1 + sqrt(n) R) #h(1.5em) "for all" u in RR^n "with" norm(u) < eta.
  $
  For every integer $N >= 1$ with $(sqrt(n) R) / N < eta$ (i.e., $N > (sqrt(n) R) / eta$), every $k in cal(I)_N$ and every $t in Q_(N, k)$ satisfy $norm(x_(N, k) - t) < eta$, and therefore
  $
    norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w)
      &<= sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) thin (1 + sqrt(n) R) thin G_(psi_sigma)(x_(N, k) - t) thin dif t \
      &< (1 + sqrt(n) R) dot epsilon / (1 + sqrt(n) R) sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) thin dif t
      = epsilon dot 1 = epsilon.
  $
  (The strict inequality holds because $sum_k integral_(Q_(N, k)) g(t) thin dif t = 1 > 0$.) Thus $lim_(N -> oo) norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w) = 0$.
]

= Main Theorem

#theorem[Universal weighted $L^1$ approximation by GMMs #lean("gmm_density_weighted_L1")][
  Let $n in NN$, let $C in RR^(n times n)$ be a positive definite matrix, and let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) f(h) thin dif h < oo$). Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$, each with common covariance $sigma_K^2 C$ for some $sigma_K > 0$, that converges to $f$ in weighted $L^1$:
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h = 0.
  $
] <thm:gmm-density-weighted-L1>

#proof[
  Since $f$ is a PDF with finite first moment, we have
  $
    norm(f)_(L^1_w) = integral_(RR^n) f(h) thin dif h + integral_(RR^n) norm(h) f(h) thin dif h = 1 + integral_(RR^n) norm(h) f(h) thin dif h < oo,
  $
  so $f in L^1_w (RR^n)$.

  Fix an arbitrary $epsilon > 0$. We construct a #gmm PDF $tilde(f)$ with common covariance $sigma^2 C$ (for some $sigma > 0$) satisfying $norm(tilde(f) - f)_(L^1_w) < epsilon$ in three sequential steps:

  + By @lem:truncation, $lim_(R -> oo) norm(f_R - f)_(L^1_w) = 0$. Choose and fix $R > 0$ large enough that $integral_(Q_R) f(h) thin dif h > 0$ and
    $
      norm(f_R - f)_(L^1_w) < epsilon / 3.
    $
    The truncated density $f_R$ is a measurable PDF supported in $Q_R$, and in particular $f_R in L^1_w (RR^n)$.

  + Applying @lem:gaussian-smoothing to $g = f_R$, we have $lim_(sigma -> 0^+) norm(f_(R, sigma) - f_R)_(L^1_w) = 0$, where $f_(R, sigma) := psi_sigma * f_R$. Choose and fix $sigma > 0$ small enough that
    $
      norm(f_(R, sigma) - f_R)_(L^1_w) < epsilon / 3.
    $

  + Applying @lem:lattice-quantization to $g = f_R$ with the fixed parameters $R > 0$ and $sigma > 0$, we have $lim_(N -> oo) norm(tilde(f)_(R, sigma, N) - f_(R, sigma))_(L^1_w) = 0$. Choose and fix an integer $N >= 1$ large enough that
    $
      norm(tilde(f)_(R, sigma, N) - f_(R, sigma))_(L^1_w) < epsilon / 3.
    $

  Setting $tilde(f) := tilde(f)_(R, sigma, N)$, we know from @lem:lattice-quantization that $tilde(f)$ is a finite #gmm PDF with common covariance $sigma^2 C$. By the triangle inequality for $norm(dot)_(L^1_w)$,
  $
    norm(tilde(f) - f)_(L^1_w)
      &<= norm(tilde(f) - f_(R, sigma))_(L^1_w) + norm(f_(R, sigma) - f_R)_(L^1_w) + norm(f_R - f)_(L^1_w) \
      &< epsilon / 3 + epsilon / 3 + epsilon / 3 = epsilon.
  $

  Finally, for each $K in NN$, applying this construction with $epsilon_K := 1 / (K + 1) > 0$ yields a #gmm PDF $f^((K))$ with common covariance $sigma_K^2 C$ (for some $sigma_K > 0$) satisfying
  $
    0 <= norm(f - f^((K)))_(L^1_w) < 1 / (K + 1).
  $
  Letting $K -> oo$ gives $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$.
]
