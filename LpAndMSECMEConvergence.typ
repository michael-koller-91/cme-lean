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

#title[$L^q$ Convergence and Asymptotic MSE Optimality of the CME]
#set document(title: "L^q Convergence and Asymptotic MSE Optimality of the CME", author: "Michael Koller")
#align(center)[
  Michael Koller
  #text(size: 9pt, fill: luma(100))[with assistance from Antigravity (Gemini)]
]

This note outlines proofs of $L^1$ and $L^2$ convergence and asymptotic MSE optimality of the #cme under weighted $L^1$ convergence of the prior densities (formalized as #lean("cme_obs_L1_R"), #lean("cme_L1_R_of_injective"), #lean("cme_L2_R_of_injective"), #lean("cme_obs_L2_R"), and #lean("cme_mse_R_of_injective") in `Main.lean`), building on the locally uniform convergence established in `LocallyUniformCMEConvergence.pdf` (#lean("cme_uniform_balls_R")).

= Setup and Notation

Throughout, let $m, n in NN$, let $norm(dot)$ denote the Euclidean norm (on $RR^m$ or $RR^n$, clear from context), let $S in RR^(m times m)$ be a positive definite covariance matrix, and let $A in RR^(m times n)$ be an arbitrary observation matrix. We reuse the following notation from `LocallyUniformCMEConvergence.pdf`:

- *Weighted $L^1$ norm:* For a measurable function $g : RR^n -> RR$, write
  $
    norm(g)_(L^1_w) := integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h.
  $

- *Gaussian noise density:* For $y in RR^m$ and $h in RR^n$, let $c_0 := ((2 pi)^(m slash 2) sqrt(det S))^(-1) > 0$ and define (#lean("noiseDensR"))
  $
    p_n (y, h) := c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h)).
  $

- *Marginal observation density and observation expectation:* Given a measurable PDF $f : RR^n -> RR$, define the marginal density (#lean("fyPDFR"))
  $
    f_y (y) := integral_(RR^n) p_n (y, h) thin f(h) thin dif h
  $
  for $y in RR^m$. For a measurable function $phi : RR^m -> RR$ (nonnegative or such that $phi thin f_y in L^1 (RR^m)$), define the observation expectation (#lean("obsLaw")) by
  $
    EE[phi(Y)] := integral_(RR^m) phi(y) thin f_y (y) thin dif y.
  $
  (In the Lean formalization, this is represented as integration against the measure $dif P(y) = f_y (y) thin dif y$.)

- *Joint expectation:* Given a measurable PDF $f : RR^n -> RR$, for a measurable function $phi : RR^n times RR^m -> RR$ (nonnegative or integrable against the joint density $f(h) thin p_n (y, h)$), define (#lean("jointLaw"))
  $
    EE[phi(H, Y)] := integral_(RR^n times RR^m) phi(h, y) thin f(h) thin p_n (y, h) thin dif h thin dif y.
  $
  Notice that by Tonelli's theorem, the marginals of this joint density are $f$ (in $h$) and $f_y$ (in $y$), so this expectation agrees with $EE[phi(Y)]$ when $phi$ depends only on $y$, and with $integral_(RR^n) phi(h) thin f(h) thin dif h$ when $phi$ depends only on $h$.

- *Conditional mean estimator:* Given a measurable PDF $f : RR^n -> RR$, define the #cme $hat(h) : RR^m -> RR^n$ (#lean("cmeR")) by
  $
    hat(h)(y) := integral_(RR^n) (p_n (y, h) thin f(h)) / (f_y (y)) thin h thin dif h.
  $
  For a sequence of measurable PDFs $(f^((K)))_(K in NN)$ on $RR^n$, we write $f_y^((K))$ and $hat(h)^((K))$ for the corresponding marginal densities and #cme;s.

- *Observable projection:* Let $Pi : RR^n -> RR^n$ (#lean("obsProj")) denote the orthogonal projection onto $(ker A)^perp subset.eq RR^n$ (in terms of a compact SVD $A = U Sigma V^top$, one has $Pi = V V^top = A^+ A$, where $A^+$ is the Moore–Penrose pseudoinverse).

- *Closed ball:* For $R > 0$, write $overline(B)(0, R) := {h in RR^n : norm(h) <= R}$.

= Lemmas

#lemma[Properties of the orthogonal projection $Pi$ #lean("toEuclideanLin_obsProj") #lean("obsProj_eq_self_of_injective") #lean("norm_obsProj_le") #lean("exists_obsProj_coercive")][
  Let $A in RR^(m times n)$ and let $Pi : RR^n -> RR^n$ be the orthogonal projection onto $(ker A)^perp$.
  + *(Kernel invariance)* For every $h in RR^n$, $A(Pi h) = A h$.
  + *(Injective case)* If $A$ is injective, then $Pi h = h$ for every $h in RR^n$.
  + *(Non-expansiveness)* For every $h in RR^n$, $norm(Pi h) <= norm(h)$.
  + *(Coercivity on $(ker A)^perp$)* There exists $sigma > 0$ such that
    $
      sigma thin norm(Pi h) <= norm(A h) #h(1.5em) forall h in RR^n.
    $
] <lem:obs-proj-properties>

#proof[
  + Since $RR^n = ker A plus.o (ker A)^perp$ is an orthogonal direct sum, every $h in RR^n$ decomposes as $h = h_0 + Pi h$ with $h_0 in ker A$ and $Pi h in (ker A)^perp$. Applying $A$ yields
    $
      A h = A h_0 + A(Pi h) = 0 + A(Pi h) = A(Pi h).
    $

  + If $A$ is injective, then $ker A = {0}$, so $(ker A)^perp = RR^n$. Therefore the orthogonal projection $Pi$ onto $(ker A)^perp$ is the identity map, i.e., $Pi h = h$ for every $h in RR^n$.

  + Using the orthogonal decomposition $h = h_0 + Pi h$ with $h_0 in ker A$ and $Pi h in (ker A)^perp$ from part 1, the Pythagorean theorem gives
    $
      norm(h)^2 = norm(h_0)^2 + norm(Pi h)^2 >= norm(Pi h)^2.
    $
    Taking square roots yields $norm(Pi h) <= norm(h)$.

  + Let $U := (ker A)^perp subset.eq RR^n$. If $U = {0}$, then $Pi h = 0$ for every $h in RR^n$, so the claim holds trivially with $sigma = 1$.

    Otherwise, $U != {0}$, so the unit sphere $S_U := {u in U : norm(u) = 1}$ is nonempty and compact. Since $u |-> norm(A u)$ is continuous, the extreme value theorem implies that it attains its minimum on $S_U$ at some $u_0 in S_U$. Set $sigma := norm(A u_0)$. Notice that $sigma > 0$: if $A u_0 = 0$, then $u_0 in ker A inter (ker A)^perp = {0}$, contradicting $norm(u_0) = 1$.

    Now fix any $h in RR^n$. If $Pi h = 0$, then $sigma thin norm(Pi h) = 0 <= norm(A h)$. If $Pi h != 0$, then $u := (Pi h) / norm(Pi h)$ lies in $S_U$. By minimality of $u_0$ and part 1 ($A(Pi h) = A h$),
    $
      sigma <= norm(A u) = norm(A(Pi h)) / norm(Pi h) = norm(A h) / norm(Pi h),
    $
    and multiplying both sides by $norm(Pi h)$ yields $sigma thin norm(Pi h) <= norm(A h)$.
]

#lemma[Concentration of a PDF on a closed ball #lean("exists_ball_mass_ge_half")][
  Let $f : RR^n -> RR$ be a measurable PDF. Then there exists $R > 0$ such that
  $
    integral_(overline(B)(0, R)) f(h) thin dif h >= 1 / 2.
  $
] <lem:ball-mass>

#proof[
  For each integer $k >= 1$, define $F_k (h) := f(h) thin bold(1)_(overline(B)(0, k))(h)$. Each $F_k$ is measurable, and since $f >= 0$, we have $0 <= F_k (h) <= f(h)$ for all $k >= 1$ and all $h in RR^n$, with $f in L^1 (RR^n)$. Moreover, every $h in RR^n$ lies in $overline(B)(0, k)$ once $k >= norm(h)$, so $lim_(k -> oo) F_k (h) = f(h)$ pointwise on $RR^n$.

  By the dominated convergence theorem,
  $
    lim_(k -> oo) integral_(overline(B)(0, k)) f(h) thin dif h
      = lim_(k -> oo) integral_(RR^n) F_k (h) thin dif h
      = integral_(RR^n) f(h) thin dif h
      = 1.
  $
  In particular, there exists an integer $k >= 1$ such that $integral_(overline(B)(0, k)) f(h) thin dif h >= 1 slash 2$; setting $R := k > 0$ proves the claim.
]

#lemma[Uniform linear growth bound from ball mass #lean("cme_obs_linear_bound_of_ball_mass")][
  Let $R > 0$. Then there exist constants $kappa > 0$ and $C > 0$ (depending only on $A$, $S$, and $R$) such that for every measurable PDF $g : RR^n -> RR$ satisfying
  $
    integral_(overline(B)(0, R)) g(h) thin dif h >= 1 / 4
  $
  and every $y in RR^m$ for which the #cme $hat(h)_g (y)$ associated with $g$ is well-defined (i.e., its integrand is integrable), we have
  $
    norm(Pi hat(h)_g (y)) <= kappa thin norm(y) + C.
  $
] <lem:linear-bound-ball>

#proof[
  Let $sigma > 0$ be the constant from part 4 of @lem:obs-proj-properties, so $sigma thin norm(Pi h) <= norm(A h)$ for all $h in RR^n$. Let $norm(A)_("op") := sup_(norm(u)=1) norm(A u)$ denote the operator norm of $A$. Since $S^(-1)$ is symmetric and positive definite, its smallest and largest eigenvalues satisfy $0 < alpha <= beta$ and
  $
    alpha thin norm(v)^2 <= v^top S^(-1) v <= beta thin norm(v)^2 #h(1.5em) forall v in RR^m.
  $
  Define the positive constants (depending only on $A$, $S$, and $R$)
  $
    kappa := (4 sqrt(beta)) / (sigma sqrt(alpha)),
    #h(1.5em)
    c := (alpha sigma^2) / 4,
    #h(1.5em)
    C_("tail") := 2 / sqrt(c),
    #h(1.5em)
    C := kappa thin norm(A)_("op") R + C_("tail").
  $
  Note that $alpha <= beta$ implies $kappa >= 4 slash sigma$.

  Fix any measurable PDF $g : RR^n -> RR$ with $integral_(overline(B)(0, R)) g(h) thin dif h >= 1 slash 4$, and fix any $y in RR^m$. Set
  $
    M := kappa (norm(y) + norm(A)_("op") R) >= 0,
  $
  so that $M + C_("tail") = kappa thin norm(y) + C$, and denote by $f_(y, g)(y) := integral_(RR^n) p_n (y, h) thin g(h) thin dif h$ the marginal density induced by $g$.

  *Step 1 (Lower bound on $f_(y, g)(y)$).* For every $h in overline(B)(0, R)$, we have
  $
    norm(y - A h) <= norm(y) + norm(A)_("op") norm(h) <= norm(y) + norm(A)_("op") R,
  $
  and therefore $(y - A h)^top S^(-1) (y - A h) <= beta (norm(y) + norm(A)_("op") R)^2$. This yields
  $
    p_n (y, h) >= c_0 thin exp(- beta / 2 (norm(y) + norm(A)_("op") R)^2) #h(1.5em) forall h in overline(B)(0, R).
  $
  Integrating $p_n (y, h) thin g(h)$ over $overline(B)(0, R)$ and using $integral_(overline(B)(0, R)) g(h) thin dif h >= 1 slash 4$ gives
  $
    f_(y, g)(y)
      >= integral_(overline(B)(0, R)) p_n (y, h) thin g(h) thin dif h
      >= c_0 / 4 thin exp(- beta / 2 (norm(y) + norm(A)_("op") R)^2).
  $ <eq:den-lb>
  In particular, $f_(y, g)(y) > 0$. Setting $w(h) := (p_n (y, h) thin g(h)) / (f_(y, g)(y))$ as the posterior density, we have $w(h) >= 0$ and $integral_(RR^n) w(h) thin dif h = 1$.

  *Step 2 (Pointwise bound on $w(h) thin norm(Pi h)$).* We claim that for every $h in RR^n$,
  $
    w(h) thin norm(Pi h) <= M thin w(h) + C_("tail") thin g(h).
  $ <eq:pw-linear-bound>
  Fix $h in RR^n$. If $norm(Pi h) <= M$, then $w(h) thin norm(Pi h) <= M thin w(h) <= M thin w(h) + C_("tail") thin g(h)$ immediately since $C_("tail") thin g(h) >= 0$.

  Suppose now that $norm(Pi h) > M$. Because $kappa >= 4 slash sigma$, we have
  $
    norm(y) <= norm(y) + norm(A)_("op") R = M / kappa < norm(Pi h) / kappa <= sigma / 4 thin norm(Pi h).
  $
  By the reverse triangle inequality and part 4 of @lem:obs-proj-properties,
  $
    norm(y - A h) >= norm(A h) - norm(y) >= sigma thin norm(Pi h) - sigma / 4 thin norm(Pi h) = (3 sigma) / 4 thin norm(Pi h),
  $
  and hence
  $
    (y - A h)^top S^(-1) (y - A h) >= alpha thin norm(y - A h)^2 >= 9 / 16 thin alpha sigma^2 thin norm(Pi h)^2.
  $
  On the other hand, from $norm(y) + norm(A)_("op") R < norm(Pi h) slash kappa$ and the definition of $kappa$,
  $
    beta (norm(y) + norm(A)_("op") R)^2
      <= beta / kappa^2 thin norm(Pi h)^2
      = 1 / 16 thin alpha sigma^2 thin norm(Pi h)^2.
  $
  Combining these two inequalities with @eq:den-lb, the normalization constant $c_0$ cancels and we obtain
  $
    (p_n (y, h)) / (f_(y, g)(y))
      &<= 4 thin exp(- 1/2 ((y - A h)^top S^(-1) (y - A h) - beta (norm(y) + norm(A)_("op") R)^2)) \
      &<= 4 thin exp(- 1/2 (9/16 - 1/16) alpha sigma^2 thin norm(Pi h)^2)
      = 4 thin exp(- c thin norm(Pi h)^2).
  $
  Now note the elementary inequality $t thin e^(-c t^2) <= 1 / (2 sqrt(c))$ for all $t >= 0$, which follows from
  $
    e^(c t^2) >= c t^2 + 1 = (sqrt(c) thin t - 1)^2 + 2 sqrt(c) thin t >= 2 sqrt(c) thin t.
  $
  Applying this with $t = norm(Pi h)$ gives
  $
    norm(Pi h) thin (p_n (y, h)) / (f_(y, g)(y))
      <= 4 thin norm(Pi h) thin exp(- c thin norm(Pi h)^2)
      <= 4 / (2 sqrt(c))
      = C_("tail").
  $
  Multiplying by $g(h) >= 0$ yields $w(h) thin norm(Pi h) <= C_("tail") thin g(h) <= M thin w(h) + C_("tail") thin g(h)$, proving @eq:pw-linear-bound.

  *Step 3 (Integration).* Moving the linear map $Pi$ inside the integral, applying the triangle inequality for integrals, and integrating @eq:pw-linear-bound over $RR^n$ yields
  $
    norm(Pi hat(h)_g (y))
      &= norm(integral_(RR^n) w(h) thin Pi h thin dif h)
      <= integral_(RR^n) w(h) thin norm(Pi h) thin dif h \
      &<= M integral_(RR^n) w(h) thin dif h + C_("tail") integral_(RR^n) g(h) thin dif h
      = M + C_("tail")
      = kappa thin norm(y) + C.
  $
]

#lemma[Uniform linear growth bound for the prior sequence #lean("cme_obs_linear_bound_R")][
  Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be measurable PDFs such that
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0.
  $
  Then there exist $K_0 in NN$ and constants $kappa > 0$, $C > 0$ such that
  $
    norm(Pi hat(h)(y)) <= kappa thin norm(y) + C
  $
  for all $y in RR^m$ where $hat(h)(y)$ is well-defined, and
  $
    norm(Pi hat(h)^((K))(y)) <= kappa thin norm(y) + C
  $
  for all $K >= K_0$ and all $y in RR^m$ where $hat(h)^((K))(y)$ is well-defined.
] <lem:linear-bound-seq>

#proof[
  By @lem:ball-mass, there exists $R > 0$ such that
  $
    integral_(overline(B)(0, R)) f(h) thin dif h >= 1 / 2.
  $
  Let $kappa > 0$ and $C > 0$ be the constants given by @lem:linear-bound-ball for this radius $R$. Since $1 slash 2 >= 1 slash 4$, applying @lem:linear-bound-ball to $g = f$ immediately yields $norm(Pi hat(h)(y)) <= kappa thin norm(y) + C$ for every $y in RR^m$ where $hat(h)(y)$ is well-defined.

  Next, because $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$, choose $K_0 in NN$ such that $norm(f - f^((K)))_(L^1_w) < 1 slash 4$ for all $K >= K_0$. For any $K >= K_0$, using $1 <= 1 + norm(h)$ we obtain
  $
    integral_(overline(B)(0, R)) (f(h) - f^((K))(h)) thin dif h
      &<= integral_(overline(B)(0, R)) |f(h) - f^((K))(h)| thin dif h \
      &<= integral_(RR^n) |f(h) - f^((K))(h)| thin dif h
      <= norm(f - f^((K)))_(L^1_w)
      < 1 / 4.
  $
  Using linearity of the integral together with the two bounds above yields
  $
    integral_(overline(B)(0, R)) f^((K))(h) thin dif h
      = integral_(overline(B)(0, R)) f(h) thin dif h - integral_(overline(B)(0, R)) (f(h) - f^((K))(h)) thin dif h
      >= 1 / 2 - 1 / 4
      = 1 / 4.
  $
  Applying @lem:linear-bound-ball to $g = f^((K))$ yields $norm(Pi hat(h)^((K))(y)) <= kappa thin norm(y) + C$ for all $K >= K_0$ and all $y in RR^m$ where $hat(h)^((K))(y)$ is well-defined.
]

#lemma[Finite moments of the observation #lean("isProbabilityMeasure_obsLaw") #lean("integrable_norm_pow_obsLaw")][
  Let $f : RR^n -> RR$ be a measurable PDF, and let $f_y$ be the induced marginal density on $RR^m$.
  + $f_y$ is a measurable PDF on $RR^m$.
  + If $q in NN$ with $q >= 1$ and $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$, then
    $
      EE[norm(Y)^q] = integral_(RR^m) norm(y)^q thin f_y (y) thin dif y < oo.
    $
] <lem:obs-law-moment>

#proof[
  Write $g_(0, S)(z) := c_0 thin exp(- 1/2 z^top S^(-1) z)$ for the centered Gaussian PDF on $RR^m$ with covariance $S$, so that $p_n (y, h) = g_(0, S)(y - A h)$.

  + Since $p_n (y, h) > 0$ and $f(h) >= 0$, we have $f_y (y) >= 0$ for all $y in RR^m$. By Lemma 2.1(3) of `LocallyUniformCMEConvergence.pdf`, $f_y$ is continuous (and hence measurable) on $RR^m$. Applying Tonelli's theorem and the translation substitution $z = y - A h$ gives
    $
      integral_(RR^m) f_y (y) thin dif y
        &= integral_(RR^n) f(h) (integral_(RR^m) g_(0, S)(y - A h) thin dif y) dif h \
        &= integral_(RR^n) f(h) (integral_(RR^m) g_(0, S)(z) thin dif z) dif h
        = integral_(RR^n) f(h) thin dif h
        = 1,
    $
    where we used that both $g_(0, S)$ and $f$ are PDFs. Thus $f_y$ is a measurable PDF on $RR^m$.

  + By Fernique's theorem (every multivariate Gaussian has finite moments of all orders), the centered Gaussian $q$-th moment $M_q := integral_(RR^m) norm(z)^q thin g_(0, S)(z) thin dif z$ is finite.

    Now apply Tonelli's theorem and the substitution $z = y - A h$ (so $y = z + A h$):
    $
      EE[norm(Y)^q]
        &= integral_(RR^m) norm(y)^q thin f_y (y) thin dif y
        = integral_(RR^n) f(h) (integral_(RR^m) norm(z + A h)^q thin g_(0, S)(z) thin dif z) dif h.
    $
    Using the triangle inequality, the operator-norm bound $norm(A h) <= norm(A)_("op") norm(h)$, and the elementary inequality $(a + b)^q <= (2 max {a, b})^q <= 2^q (a^q + b^q)$ (valid for all $a, b >= 0$), we obtain
    $
      norm(z + A h)^q
        <= (norm(z) + norm(A)_("op") norm(h))^q
        <= 2^q (norm(z)^q + norm(A)_("op")^q norm(h)^q).
    $
    Substituting this bound into the integral yields
    $
      EE[norm(Y)^q]
        &<= 2^q integral_(RR^n) f(h) (integral_(RR^m) norm(z)^q thin g_(0, S)(z) thin dif z + norm(A)_("op")^q norm(h)^q integral_(RR^m) g_(0, S)(z) thin dif z) dif h \
        &= 2^q (M_q integral_(RR^n) f(h) thin dif h + norm(A)_("op")^q integral_(RR^n) norm(h)^q thin f(h) thin dif h) \
        &= 2^q (M_q + norm(A)_("op")^q integral_(RR^n) norm(h)^q thin f(h) thin dif h) < oo.
    $
]

= Main Theorem and Corollaries

#theorem[$L^q$ convergence of the projected CME #lean("cme_obs_Lpow_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be positive definite, let $A in RR^(m times n)$ be an arbitrary matrix, and let $q in NN$ with $q >= 1$. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment and finite $q$-th moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$ and $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ such that
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0.
  $
  Then, with no moment assumptions on $f^((K))$,
  $
    lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
  $
] <thm:cme-obs-Lpow-R>

#proof[
  Since $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$, there exists $K_("mom") in NN$ such that $norm(f - f^((K)))_(L^1_w) < oo$ for all $K >= K_("mom")$. Because $f$ has finite first moment and
  $
    norm(h) thin f^((K))(h) <= (1 + norm(h)) thin |f(h) - f^((K))(h)| + norm(h) thin f(h),
  $
  every $f^((K))$ with $K >= K_("mom")$ also has finite first moment (as in the proof of Lemma 2.4 of `LocallyUniformCMEConvergence.pdf`). Consequently, for all $K >= K_("mom")$ and all $y in RR^m$, both $hat(h)(y)$ and $hat(h)^((K))(y)$ are well-defined. Moreover, both are continuous (hence measurable) in $y$ by continuity under the integral sign, since $y |-> p_n (y, h) thin f(h) thin h$ is dominated by $c_0 thin norm(h) thin f(h) in L^1 (RR^n)$ and $f_y$ is continuous and strictly positive (and similarly for $f^((K))$).

  By @lem:linear-bound-seq, there exist $K_0 in NN$ and constants $kappa > 0$, $C > 0$ such that
  $
    norm(Pi hat(h)(y)) <= kappa thin norm(y) + C
    #h(1.5em) "and" #h(1.5em)
    norm(Pi hat(h)^((K))(y)) <= kappa thin norm(y) + C
  $
  for all $K >= K_0$ and all $y in RR^m$ where the respective #cme is well-defined. Set $K_1 := max {K_0, K_("mom")}$, and for every $K >= K_1$ and $y in RR^m$ define
  $
    F_K (y) := norm(Pi (hat(h)^((K))(y) - hat(h)(y)))^q,
    #h(1.5em)
    B(y) := 2^q ((2 kappa)^q thin norm(y)^q + (2 C)^q).
  $

  We verify the hypotheses of the dominated convergence theorem for the sequence $(F_K thin f_y)_(K >= K_1)$:
  - *Measurability:* For each $K >= K_1$, the function $y |-> F_K (y) thin f_y (y)$ is continuous, hence measurable, on $RR^m$ (since $hat(h)^((K))$, $hat(h)$, $Pi$, and $f_y$ are all continuous).
  - *Integrable domination:* For every $K >= K_1$ and every $y in RR^m$, linearity of $Pi$ and the triangle inequality give
    $
      norm(Pi (hat(h)^((K))(y) - hat(h)(y)))
        <= norm(Pi hat(h)^((K))(y)) + norm(Pi hat(h)(y))
        <= 2 kappa thin norm(y) + 2 C.
    $
    Raising both sides to the $q$-th power and applying the elementary inequality $(a + b)^q <= 2^q (a^q + b^q)$ (valid for $a, b >= 0$) yields
    $
      0 <= F_K (y) <= (2 kappa thin norm(y) + 2 C)^q <= 2^q ((2 kappa)^q thin norm(y)^q + (2 C)^q) = B(y),
    $
    and hence $0 <= F_K (y) thin f_y (y) <= B(y) thin f_y (y)$. By @lem:obs-law-moment, $f_y$ is a PDF on $RR^m$ and $EE[norm(Y)^q] < oo$, so
    $
      integral_(RR^m) B(y) thin f_y (y) thin dif y
        = EE[B(Y)]
        = 2^q ((2 kappa)^q thin EE[norm(Y)^q] + (2 C)^q) < oo.
    $
  - *Pointwise convergence:* Fix any $y in RR^m$. Applying Theorem 3.1 of `LocallyUniformCMEConvergence.pdf` (#lean("cme_uniform_balls_R")) on the closed ball $overline(B)(0, norm(y) + 1)$ gives $lim_(K -> oo) norm(hat(h)^((K))(y) - hat(h)(y)) = 0$. By part 3 of @lem:obs-proj-properties ($norm(Pi v) <= norm(v)$),
    $
      0 <= F_K (y) <= norm(hat(h)^((K))(y) - hat(h)(y))^q -> 0 #h(1.5em) (K -> oo),
    $
    and therefore $lim_(K -> oo) F_K (y) thin f_y (y) = 0$.

  By the dominated convergence theorem,
  $
    lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q]
      = lim_(K -> oo) integral_(RR^m) F_K (y) thin f_y (y) thin dif y
      = 0.
  $
]

#corollary[$L^1$ convergence of the projected CME #lean("cme_obs_L1_R")][
  Under the assumptions of @thm:cme-obs-Lpow-R with $q = 1$ (so only a finite first moment of $f$ is required),
  $
    lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))] = 0.
  $
] <cor:cme-obs-L1>

#proof[
  This is the special case $q = 1$ of @thm:cme-obs-Lpow-R.
]

#corollary[$L^1$ convergence of the CME for injective $A$ #lean("cme_L1_R_of_injective")][
  Under the assumptions of @thm:cme-obs-Lpow-R with $q = 1$, if $A$ is injective, then
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))] = 0.
  $
] <cor:cme-L1-injective>

#proof[
  Because $A$ is injective, part 2 of @lem:obs-proj-properties gives $Pi v = v$ for every $v in RR^n$. Setting $q = 1$ in @thm:cme-obs-Lpow-R therefore yields
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))]
      = lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))]
      = 0.
  $
]

#corollary[$L^2$ convergence of the CME for injective $A$ #lean("cme_L2_R_of_injective")][
  Under the assumptions of @thm:cme-obs-Lpow-R with $q = 2$, if $A$ is injective, then
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^2] = 0.
  $
] <cor:cme-L2-injective>

#proof[
  Because $A$ is injective, part 2 of @lem:obs-proj-properties gives $Pi v = v$ for every $v in RR^n$. Setting $q = 2$ in @thm:cme-obs-Lpow-R therefore yields
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^2]
      = lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^2]
      = 0.
  $
]

#corollary[$L^2$ convergence of predicted observations #lean("cme_obs_L2_R")][
  Under the assumptions of @thm:cme-obs-Lpow-R with $q = 2$ (for an arbitrary matrix $A in RR^(m times n)$),
  $
    lim_(K -> oo) EE[norm(A (hat(h)^((K))(Y) - hat(h)(Y)))^2] = 0.
  $
] <cor:cme-obs-L2>

#proof[
  By part 1 of @lem:obs-proj-properties, every $v in RR^n$ satisfies $A v = A(Pi v)$, and hence
  $
    norm(A v)^2 = norm(A(Pi v))^2 <= norm(A)_("op")^2 thin norm(Pi v)^2.
  $
  For every sufficiently large $K$ (so that $hat(h)^((K))$ is well-defined and continuous and the expectation below is finite, as shown in the proof of @thm:cme-obs-Lpow-R), applying this inequality to $v = hat(h)^((K))(y) - hat(h)(y)$ and integrating against $f_y (y) thin dif y$ gives
  $
    0 <= EE[norm(A (hat(h)^((K))(Y) - hat(h)(Y)))^2]
      <= norm(A)_("op")^2 thin EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^2].
  $
  By @thm:cme-obs-Lpow-R with $q = 2$, the right-hand side converges to $0$ as $K -> oo$. The squeeze theorem yields the claim.
]

#lemma[Excess MSE identity #lean("cme_excess_mse_R")][
  Let $f : RR^n -> RR$ be a measurable PDF with finite first and second moments ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$ and $integral_(RR^n) norm(h)^2 thin f(h) thin dif h < oo$), and let $g : RR^m -> RR^n$ be a measurable estimator satisfying $EE[norm(g(Y))^2] < oo$. Then $EE[norm(hat(h)(Y))^2] < oo$ and
  $
    EE[norm(g(Y) - H)^2] - EE[norm(hat(h)(Y) - H)^2] = EE[norm(g(Y) - hat(h)(Y))^2].
  $
] <lem:excess-mse>

#proof[
  This is the standard orthogonal projection (Pythagorean) property of conditional expectation in $L^2$: since $hat(h)(Y) = EE[H mid(|) Y]$ is the $L^2$-orthogonal projection of $H$ onto the subspace of square-integrable $Y$-measurable estimators, we have $EE[norm(hat(h)(Y))^2] <= EE[norm(H)^2] < oo$ and $EE[chevron.l g(Y) - hat(h)(Y), thin H - hat(h)(Y) chevron.r] = 0$, from which the identity follows immediately (formalized from the joint density as #lean("cme_excess_mse_R") in `Main.lean`).
]

#corollary[Asymptotic MSE optimality for injective $A$ #lean("cme_mse_R_of_injective")][
  Under the assumptions of @thm:cme-obs-Lpow-R with $q = 2$, if $A$ is injective, then
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
] <cor:cme-mse-injective>

#proof[
  As shown in the proof of @thm:cme-obs-Lpow-R, there exists $K_1 in NN$ and constants $kappa > 0$, $C > 0$ such that for all $K >= K_1$, the estimator $hat(h)^((K))$ is well-defined and continuous (hence measurable) on $RR^m$ and satisfies the linear growth bound
  $
    norm(hat(h)^((K))(y)) = norm(Pi hat(h)^((K))(y)) <= kappa thin norm(y) + C #h(1.5em) forall y in RR^m,
  $
  where the equality uses part 2 of @lem:obs-proj-properties (since $A$ is injective). Squaring and using $(a + b)^2 <= 2(a^2 + b^2)$ together with @lem:obs-law-moment gives
  $
    EE[norm(hat(h)^((K))(Y))^2] <= 2 kappa^2 thin EE[norm(Y)^2] + 2 C^2 < oo #h(1.5em) forall K >= K_1.
  $
  Therefore @lem:excess-mse applies with $g = hat(h)^((K))$ for every $K >= K_1$, yielding
  $
    EE[norm(hat(h)^((K))(Y) - H)^2] - EE[norm(hat(h)(Y) - H)^2] = EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^2].
  $
  By @cor:cme-L2-injective, the right-hand side converges to $0$ as $K -> oo$. Hence
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
]

= Clipped CME

When $ker A != {0}$, full-vector $L^1$, $L^2$, and MSE convergence fail in general. However, if the true prior $f$ is supported in a closed ball $overline(B)(0, R)$ ($R >= 0$), radially clipping the approximating estimators restores all three full-vector guarantees for arbitrary rectangular $A in RR^(m times n)$, with no compact-support assumption on $f^((K))$.

For $R >= 0$, define the *radial clipping* map $op("clip")_R : RR^n -> RR^n$ (#lean("ballClip")) by
$
  op("clip")_R (x) := cases(
    x & "if" norm(x) <= R,
    (R / norm(x)) thin x & "if" norm(x) > R.
  )
$

#lemma[Properties of radial clipping #lean("ballClip_eq_self") #lean("norm_ballClip_le") #lean("norm_ballClip_sub_le") #lean("continuous_ballClip")][
  Let $R >= 0$.
  + For every $x in RR^n$, $norm(op("clip")_R (x)) <= R$, and $op("clip")_R (x) = x$ whenever $norm(x) <= R$.
  + For every $x in RR^n$ and every $v in RR^n$ with $norm(v) <= R$,
    $
      norm(op("clip")_R (x) - v) <= norm(x - v).
    $
  + The map $op("clip")_R : RR^n -> RR^n$ is continuous.
] <lem:ball-clip-properties>

#proof[
  + If $norm(x) <= R$, then $op("clip")_R (x) = x$ and the bound holds trivially. If $norm(x) > R$, then $norm(op("clip")_R (x)) = (R slash norm(x)) norm(x) = R$.
  + If $norm(x) <= R$, then $op("clip")_R (x) = x$ and equality holds. Otherwise $norm(x) > R >= 0$; set $t := R slash norm(x) in [0, 1)$, so $t norm(x) = R$. By Cauchy–Schwarz and $norm(v) <= R$, we have $chevron.l x, v chevron.r <= norm(x) norm(v) <= R norm(x)$. Expanding the squared norms gives
    $
      norm(x - v)^2 - norm(t x - v)^2
        &= (1 - t^2) norm(x)^2 - 2(1 - t) chevron.l x, v chevron.r \
        &= (1 - t) ((1 + t) norm(x)^2 - 2 chevron.l x, v chevron.r) \
        &= (1 - t) (norm(x)^2 + R norm(x) - 2 chevron.l x, v chevron.r) \
        &>= (1 - t) (norm(x)^2 - R norm(x))
        = (1 - t) norm(x) (norm(x) - R) >= 0.
    $
    Taking square roots yields $norm(op("clip")_R (x) - v) <= norm(x - v)$.
  + If $R = 0$, then $op("clip")_0 equiv 0$ is constant and hence continuous. If $R > 0$, consider the two open sets ${norm(x) < R}$ and ${x != 0}$, which cover $RR^n$. On ${norm(x) < R}$, we have $op("clip")_R (x) = x$, which is continuous. On ${x != 0}$, we have $norm(x) > 0$, so $x |-> R slash norm(x)$ is continuous; since the pointwise minimum of two continuous functions is continuous, $op("clip")_R (x) = min{1, R slash norm(x)} thin x$ is also continuous on ${x != 0}$. Thus $op("clip")_R$ is continuous on all of $RR^n$.
]

#lemma[Moments and CME bound for bounded-support priors #lean("integrable_norm_pow_of_support_in_ball") #lean("norm_cmeR_le_of_support_in_ball")][
  Let $R >= 0$ and let $f : RR^n -> RR$ be a measurable PDF such that $f(h) = 0$ for all $h in RR^n$ with $norm(h) > R$.
  + For every $q in NN$, $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$.
  + For every $y in RR^m$, $norm(hat(h)(y)) <= R$.
] <lem:bounded-support-cme>

#proof[
  + Since $f >= 0$ vanishes outside $overline(B)(0, R)$, we have $0 <= norm(h)^q thin f(h) <= R^q thin f(h)$ for all $h in RR^n$. As $f$ is a PDF, $integral_(RR^n) norm(h)^q thin f(h) thin dif h <= R^q < oo$.
  + Fix $y in RR^m$. Writing $w_y (h) := (p_n (y, h) thin f(h)) / (f_y (y))$ for the posterior PDF (so $w_y >= 0$, $integral_(RR^n) w_y (h) thin dif h = 1$, and $w_y (h) = 0$ whenever $norm(h) > R$), the triangle inequality for integrals gives
    $
      norm(hat(h)(y))
        <= integral_(RR^n) w_y (h) thin norm(h) thin dif h
        <= R integral_(RR^n) w_y (h) thin dif h
        = R.
    $
]

#theorem[Locally uniform convergence of the clipped CME #lean("clipped_cme_uniform_balls_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be positive definite, let $A in RR^(m times n)$ be an arbitrary matrix, and let $R >= 0$. Let $f : RR^n -> RR$ be a measurable PDF vanishing outside $overline(B)(0, R)$, and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ with $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$. Then for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(norm(y) <= r) norm(hat(h)(y) - op("clip")_R (hat(h)^((K))(y))) = 0.
  $
] <thm:clipped-cme-uniform-balls>

#proof[
  By @lem:bounded-support-cme, $f$ has finite first moment and $norm(hat(h)(y)) <= R$ for all $y in RR^m$. Therefore, part 2 of @lem:ball-clip-properties gives, for every $K in NN$ and every $y in RR^m$,
  $
    norm(hat(h)(y) - op("clip")_R (hat(h)^((K))(y))) <= norm(hat(h)(y) - hat(h)^((K))(y)).
  $
  Taking the supremum over $norm(y) <= r$ and applying Theorem 3.1 of `LocallyUniformCMEConvergence.pdf` (#lean("cme_uniform_balls_R")) yields the claim.
]

#corollary[Full-vector $L^1$ and $L^2$ convergence of the clipped CME #lean("clipped_cme_L1_R") #lean("clipped_cme_L2_R")][
  Under the assumptions of @thm:clipped-cme-uniform-balls (for an arbitrary matrix $A in RR^(m times n)$),
  $
    lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))] = 0
    #h(1.5em) "and" #h(1.5em)
    lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^2] = 0.
  $
] <cor:clipped-cme-L1-L2>

#proof[
  Let $q in {1, 2}$, and set $G_K (y) := norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y))^q$. Since $op("clip")_R$ is continuous (part 3 of @lem:ball-clip-properties) and $hat(h)^((K))$ and $hat(h)$ are measurable (with $hat(h)$ continuous since $f$ has finite first moment by @lem:bounded-support-cme), each $y |-> G_K (y) thin f_y (y)$ is measurable.

  By part 1 of @lem:ball-clip-properties and part 2 of @lem:bounded-support-cme, every $y in RR^m$ satisfies
  $
    0 <= norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y))
      <= norm(op("clip")_R (hat(h)^((K))(y))) + norm(hat(h)(y))
      <= 2 R,
  $
  so $0 <= G_K (y) thin f_y (y) <= (2 R)^q thin f_y (y)$, which is integrable on $RR^m$ since $f_y$ is a PDF (part 1 of @lem:obs-law-moment). Moreover, for every fixed $y in RR^m$, @thm:clipped-cme-uniform-balls (applied on the ball of radius $norm(y) + 1$) implies $lim_(K -> oo) G_K (y) thin f_y (y) = 0$. The dominated convergence theorem then gives $lim_(K -> oo) EE[G_K (Y)] = 0$.
]

#corollary[Asymptotic MSE optimality of the clipped CME #lean("clipped_cme_mse_R")][
  Under the assumptions of @thm:clipped-cme-uniform-balls (for an arbitrary matrix $A in RR^(m times n)$),
  $
    lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
] <cor:clipped-cme-mse>

#proof[
  By part 1 of @lem:bounded-support-cme, $f$ has finite first and second moments. For every $K in NN$, the estimator $g_K := op("clip")_R compose hat(h)^((K))$ is measurable and satisfies $norm(g_K (y)) <= R$ for all $y in RR^m$ (part 1 of @lem:ball-clip-properties), so $EE[norm(g_K (Y))^2] <= R^2 < oo$. Applying @lem:excess-mse to $g_K$ gives
  $
    EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] - EE[norm(hat(h)(Y) - H)^2]
      = EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^2],
  $
  which converges to $0$ as $K -> oo$ by @cor:clipped-cme-L1-L2.
]
