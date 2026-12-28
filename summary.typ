#import "@preview/theorion:0.6.1": *
#show: show-theorion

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
#let gmm = make-acronym("GMM", "Gaussian Mixture Model")
#let mse = make-acronym("MSE", "Mean Squared Error")

#let Lw = $L^1_w$

#title[Summary]
#set document(title: "Summary", author: "Michael Koller")
#align(center)[
  Michael Koller
  #text(size: 9pt, fill: luma(100))[with assistance from Antigravity (Gemini)]
]

This document summarizes the definitions and main results of the accompanying Hexagon Math paper and its Lean 4 (Mathlib) formalization, together with additional formalized results and counterexamples. Inline badges such as #lean("name") indicate the corresponding Lean declaration in this repository. Throughout, $NN = {1, 2, dots}$, $norm(dot)$ denotes the Euclidean norm, and "measurable" refers to Borel measurability.

= Definitions

#definition[Closed balls][
  We reserve $r > 0$ for radii in observation space $RR^m$ and $R >= 0$ for radii in signal space $RR^n$, writing
  $
    overline(B)(0, r) := {y in RR^m : norm(y) <= r}, wide
    overline(B)(0, R) := {h in RR^n : norm(h) <= R}.
  $
] <def:balls>

#definition[Probability densities and weighted $L^1$ space #lean("IsPdf")][
  A _measurable PDF_ on $RR^n$ is a measurable function $f : RR^n -> RR$ satisfying $f(h) >= 0$ for all $h in RR^n$ and $integral_(RR^n) f(h) thin dif h = 1$. For a measurable function $g : RR^n -> RR$, its _weighted $L^1$ norm_ is
  $
    norm(g)_Lw := integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h,
  $
  and we write $g in Lw (RR^n)$ if $norm(g)_Lw < oo$. In particular, a measurable PDF $f$ belongs to $Lw (RR^n)$ if and only if it has a finite first moment, i.e., $integral_(RR^n) norm(h) f(h) thin dif h < oo$. A sequence $(f^((K)))_(K in NN)$ converges to $f$ in _weighted $L^1$_ if $lim_(K -> oo) norm(f - f^((K)))_Lw = 0$.
] <def:weightedL1>

#definition[Multivariate Gaussian PDF #lean("multivariateGaussianPDF")][
  Let $d in NN$, let $mu in RR^d$ be a mean vector, and let $Sigma in RR^(d times d)$ be a symmetric positive definite covariance matrix. The $d$-dimensional multivariate Gaussian PDF at $x in RR^d$ is
  $
    g_(mu, Sigma)(x) := ((2 pi)^(d / 2) sqrt(det(Sigma)))^(-1) exp(-1/2 (x - mu)^top Sigma^(-1) (x - mu)).
  $
] <def:multivariateGaussianPDF>

#definition[Gaussian mixture model #lean("gmmPDF")][
  Let $n, M in NN$, let $Sigma in RR^(n times n)$ be a symmetric positive definite covariance matrix, let $mu_1, dots, mu_M in RR^n$ be component means, and let $w = (w_1, dots, w_M) in RR^M$ be _mixture weights_ (#lean("IsMixtureWeights")), i.e., $w_i >= 0$ for all $i in {1, dots, M}$ and $sum_(i=1)^M w_i = 1$. A #gmm PDF with common covariance $Sigma$ is a function of the form
  $
    f_("GMM")(h) = sum_(i=1)^M w_i thin g_(mu_i, Sigma)(h), wide h in RR^n.
  $
] <def:gmmPDF>

#definition[Linear Gaussian observation model][
  Let $m, n in NN$, let $A in RR^(m times n)$ be an arbitrary observation matrix (with no rank assumption unless explicitly stated), let $S in RR^(m times m)$ be a symmetric positive definite noise covariance matrix, and let $f : RR^n -> RR$ be a measurable prior PDF. The _linear Gaussian observation model_ is
  $
    Y = A H + N,
  $
  where $H tilde f$ and $N tilde cal(N)(0, S)$ are independent. For $y in RR^m$ and $h in RR^n$, the _Gaussian noise likelihood_ is
  $
    p_n (y, h) := g_(0, S)(y - A h).
  $
  In the Lean formalization, we work directly on Euclidean space via the induced joint density $f(h) p_n (y, h)$ on $RR^n times RR^m$. The square case $m = n$ recovers the model used by #lean("noiseDens"), #lean("fyPDF"), and #lean("cme").
] <def:obsModel>

#definition[Marginal density and expectations #lean("fyPDFR") #lean("obsLaw") #lean("jointLaw")][
  Given a measurable PDF $f : RR^n -> RR$, the induced _marginal observation density_ on $RR^m$ is
  $
    f_y (y) := integral_(RR^n) p_n (y, h) f(h) thin dif h, wide y in RR^m.
  $
  For a measurable function $phi : RR^m -> RR$, the _observation expectation_ (#lean("obsLaw")) is
  $
    EE[phi(Y)] := integral_(RR^m) phi(y) f_y (y) thin dif y,
  $
  and for a measurable function $phi : RR^n times RR^m -> RR$, the _joint expectation_ (#lean("jointLaw")) is
  $
    EE[phi(H, Y)] := integral_(RR^n times RR^m) phi(h, y) f(h) p_n (y, h) thin dif h thin dif y.
  $
  For a sequence of measurable PDFs $(f^((K)))_(K in NN)$, we write $f_y^((K))(y) := integral_(RR^n) p_n (y, h) f^((K))(h) thin dif h$. The square case $m = n$ of $f_y$ corresponds to #lean("fyPDF").
] <def:marginal-expectations>

#definition[Conditional mean estimator #lean("cmeR")][
  Given a measurable PDF $f : RR^n -> RR$, the #cme is the function $hat(h) : RR^m -> RR^n$ defined by
  $
    hat(h)(y) := integral_(RR^n) (p_n (y, h) f(h)) / (f_y (y)) thin h thin dif h, wide y in RR^m,
  $
  whenever $f_y (y) > 0$ and the integrand is integrable on $RR^n$. For a sequence of measurable PDFs $(f^((K)))_(K in NN)$, we write $hat(h)^((K))$ for the #cme associated with $f^((K))$. The square case $m = n$ corresponds to #lean("cme").
] <def:cme>

#definition[Observable projection and radial clipping #lean("obsProj") #lean("ballClip")][
  Under the observation model of @def:obsModel, the _observable projection_ $Pi : RR^n -> RR^n$ (#lean("obsProj")) is the orthogonal projection onto $(ker A)^perp subset.eq RR^n$. In particular, $A(Pi h) = A h$ for all $h in RR^n$, and $Pi = I$ whenever $A$ is injective.

  For $R >= 0$, the _radial clipping_ map $op("clip")_R : RR^n -> RR^n$ (#lean("ballClip")) onto $overline(B)(0, R)$ is defined for $h in RR^n$ by
  $
    op("clip")_R (h) := cases(
      h & "if" norm(h) <= R,
      (R / norm(h)) thin h & "if" norm(h) > R.
    )
  $
] <def:proj-clip>

= Universal GMM Approximation

#theorem[Universal weighted $L^1$ approximation by GMMs #lean("gmm_density_weighted_L1")][
  Let $n in NN$, let $Sigma_0 in RR^(n times n)$ be symmetric positive definite, and let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) f(h) thin dif h < oo$). Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ (@def:gmmPDF), each with common covariance $sigma_K^2 Sigma_0$ for some $sigma_K > 0$, that converges to $f$ in weighted $L^1$ (@def:weightedL1):
  $
    lim_(K -> oo) norm(f - f^((K)))_Lw = lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h = 0.
  $
] <thm:gmm-density-weighted-L1>

Weighted $L^1$ convergence cannot in general be strengthened to uniform convergence on $RR^n$ (see @thm:no-uniform-gmm-approximation), nor is it implied by plain $L^1$ convergence together with uniformly bounded first moments (see @thm:plain-L1-bounded-moments-not-weighted-L1).

As an additional formalized result beyond the Hexagon Math paper, we also formalize the #gmm specialization of Theorem 5(a) of @nguyen2020 (choosing $Sigma_0 = I$ gives isotropic components belonging to both @def:gmmPDF and the mixture class of @nguyen2020).

#theorem[Universal uniform approximation of $C_0$ PDFs by GMMs #lean("gmm_density_uniform")][
  Let $n in NN$, let $Sigma_0 in RR^(n times n)$ be symmetric positive definite, and let $f : RR^n -> RR$ be a continuous PDF that vanishes at infinity (#lean("VanishesAtInfinity"), i.e., $lim_(norm(h) -> oo) f(h) = 0$). Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ (@def:gmmPDF), each with common covariance $sigma_K^2 Sigma_0$ for some $sigma_K > 0$, that converges uniformly to $f$ on $RR^n$:
  $
    lim_(K -> oo) sup_(h in RR^n) |f(h) - f^((K))(h)| = 0.
  $
] <thm:gmm-density-uniform>

The vanishing-at-infinity assumption cannot be dropped; see @thm:no-uniform-gmm-approximation-continuous.

= Locally Uniform Convergence of the CME

#theorem[Locally uniform convergence under weighted $L^1$ prior convergence #lean("cme_uniform_balls_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be symmetric positive definite, and let $A in RR^(m times n)$ be an arbitrary matrix. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ converging to $f$ in weighted $L^1$ (@def:weightedL1):
  $
    lim_(K -> oo) norm(f - f^((K)))_Lw = 0.
  $
  Then $hat(h)^((K))$ converges locally uniformly to $hat(h)$ on $RR^m$: for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)^((K))(y) - hat(h)(y)) = 0.
  $
] <thm:cme-uniform-balls-R>

Locally uniform convergence cannot in general be strengthened to global uniform convergence on $RR^m$; see @thm:no-global-uniform-cme-convergence.

#theorem[Locally uniform convergence under uniform prior convergence for invertible $A$ #lean("cme_uniform_balls_inv")][
  Let $n in NN$, let $S in RR^(n times n)$ be symmetric positive definite, and let $A in RR^(n times n)$ be invertible. Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be measurable PDFs (with no moment assumption on $f$ or $f^((K))$) such that $f^((K)) -> f$ uniformly on $RR^n$:
  $
    lim_(K -> oo) sup_(h in RR^n) |f(h) - f^((K))(h)| = 0.
  $
  Then $hat(h)^((K))$ converges locally uniformly to $hat(h)$ on $RR^n$: for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)^((K))(y) - hat(h)(y)) = 0.
  $
] <thm:cme-uniform-balls-inv>

This recovers Theorem 2 of @koller2022 without requiring continuity of the priors (the Lean declaration #lean("cme_uniform_balls_inv") currently assumes continuous PDFs, matching @koller2022). Locally uniform convergence cannot in general be strengthened to global uniform convergence (see @thm:no-global-uniform-cme-inv), and the invertibility assumption on $A$ cannot be dropped (see @thm:no-local-uniform-cme-of-not-invertible).

= $L^q$ Convergence and Asymptotic MSE Optimality

#theorem[$L^q$ convergence of the projected CME #lean("cme_obs_L1_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be symmetric positive definite, let $A in RR^(m times n)$ be an arbitrary matrix with observable projection $Pi : RR^n -> RR^n$ onto $(ker A)^perp$ (@def:proj-clip), and let $q in NN$. Let $f : RR^n -> RR$ be a measurable PDF with finite $q$-th moment ($integral_(RR^n) norm(h)^q f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ such that
  $
    lim_(K -> oo) norm(f - f^((K)))_Lw = 0.
  $
  Then, with no moment assumptions on $f^((K))$,
  $
    lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
  $
] <thm:cme-obs-Lpow-R>

In Lean, #lean("cme_obs_L1_R") formalizes the $q = 1$ case of @thm:cme-obs-Lpow-R.

#corollary[$L^q$ convergence of predicted observations #lean("cme_obs_L2_R")][
  Under the assumptions of @thm:cme-obs-Lpow-R (for an arbitrary matrix $A in RR^(m times n)$ and any $q in NN$),
  $
    lim_(K -> oo) EE[norm(A(hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
  $
] <cor:cme-obs-Lq>

In Lean, #lean("cme_obs_L2_R") formalizes the $q = 2$ case of @cor:cme-obs-Lq. The finite $q$-th moment assumption on $f$ cannot be dropped (for $q = 2$, see @thm:finite-second-moment-necessary-for-L2); note also that weighted $L^1$ convergence does not in general keep the second moments of $f^((K))$ bounded (see @thm:weighted-L1-not-bounded-second-moment).

#corollary[Full-vector $L^q$ convergence of the CME for injective $A$ #lean("cme_L1_R_of_injective") #lean("cme_L2_R_of_injective")][
  Under the assumptions of @thm:cme-obs-Lpow-R (for any $q in NN$), if $A in RR^(m times n)$ is injective ($ker A = {0}$), then
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^q] = 0.
  $
] <cor:cme-Lq-injective>

In Lean, #lean("cme_L1_R_of_injective") and #lean("cme_L2_R_of_injective") formalize $q = 1$ and $q = 2$, respectively. Neither the injectivity assumption (@thm:no-L1-L2-of-ker-nonzero) nor the finite second moment assumption for $q = 2$ (@thm:finite-second-moment-necessary-for-L2) can be dropped.

#lemma[Excess MSE identity #lean("cme_excess_mse_R")][
  Let $f : RR^n -> RR$ be a measurable PDF with finite second moment ($integral_(RR^n) norm(h)^2 f(h) thin dif h < oo$), and let $g : RR^m -> RR^n$ be a measurable estimator satisfying $EE[norm(g(Y))^2] < oo$. Then $EE[norm(hat(h)(Y))^2] < oo$ and
  $
    EE[norm(g(Y) - H)^2] - EE[norm(hat(h)(Y) - H)^2] = EE[norm(g(Y) - hat(h)(Y))^2].
  $
] <lem:excess-mse>

#corollary[Asymptotic MSE optimality for injective $A$ #lean("cme_mse_R_of_injective")][
  Under the assumptions of @thm:cme-obs-Lpow-R with $q = 2$, if $A$ is injective, then the #mse of $hat(h)^((K))$ converges to that of $hat(h)$:
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
] <cor:cme-mse-injective>

Neither the injectivity assumption (@thm:no-L1-L2-of-ker-nonzero) nor the finite second moment assumption (@thm:finite-second-moment-necessary-for-L2) can be dropped.

= Full-Vector Convergence for Arbitrary $A$ via Radial Clipping

When $ker A != {0}$, full-vector $L^1$ and $L^2$ convergence fail in general (@thm:no-L1-L2-of-ker-nonzero). If the true prior $f$ is supported in a closed ball $overline(B)(0, R)$ ($R > 0$), applying the radial clipping map $op("clip")_R$ (@def:proj-clip) to $hat(h)^((K))$ restores all full-vector convergence guarantees for _arbitrary_ rectangular $A in RR^(m times n)$, without requiring the approximating priors $f^((K))$ to be compactly supported or to satisfy moment conditions (in particular, $f^((K))$ may be #gmm PDFs).

#theorem[Full-vector convergence of the radially clipped CME #lean("clipped_cme_uniform_balls_R") #lean("clipped_cme_L1_R") #lean("clipped_cme_L2_R") #lean("clipped_cme_mse_R")][
  Let $m, n in NN$, let $S in RR^(m times m)$ be symmetric positive definite, let $A in RR^(m times n)$ be an arbitrary matrix, and let $R > 0$. Let $f : RR^n -> RR$ be a measurable PDF vanishing outside $overline(B)(0, R)$ (i.e., $f(h) = 0$ whenever $norm(h) > R$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ such that
  $
    lim_(K -> oo) norm(f - f^((K)))_Lw = 0.
  $
  Then, with no compact-support or moment assumptions on $f^((K))$:
  + _(Locally uniform convergence, #lean("clipped_cme_uniform_balls_R"))_ For every radius $r > 0$,
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y)) = 0.
    $
  + _(Full-vector $L^q$ convergence, #lean("clipped_cme_L1_R") / #lean("clipped_cme_L2_R"))_ For every $q in NN$,
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^q] = 0.
    $
  + _(Asymptotic MSE optimality, #lean("clipped_cme_mse_R"))_
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
    $
] <thm:clipped-cme-main>

In Lean, part 2 is formalized for $q = 1$ (#lean("clipped_cme_L1_R")) and $q = 2$ (#lean("clipped_cme_L2_R")). Locally uniform convergence cannot in general be strengthened to global uniform convergence (see @thm:no-global-uniform-clipped-cme), and weighted $L^1$ convergence cannot in general be weakened to plain $L^1$ convergence (see @thm:plain-L1-not-enough-for-clipped-cme).

= End-to-End GMM--CME Universality

Combining @thm:gmm-density-weighted-L1 with @thm:cme-uniform-balls-R, @cor:cme-obs-Lq, @cor:cme-Lq-injective, @cor:cme-mse-injective, and @thm:clipped-cme-main yields end-to-end universal consistency guarantees for closed-form #{gmm}-based #cme sequences.

#corollary[End-to-end GMM--CME universality for general priors][
  Let $m, n in NN$, let $S in RR^(m times m)$ and $Sigma_0 in RR^(n times n)$ be symmetric positive definite, and let $A in RR^(m times n)$ be an arbitrary matrix. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) f(h) thin dif h < oo$). Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ on $RR^n$ (whose component covariances are positive scalar multiples of $Sigma_0$) such that:
  + _(Locally uniform convergence)_ For every radius $r > 0$,
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)^((K))(y) - hat(h)(y)) = 0.
    $
  + _(Predicted-observation $L^q$ convergence)_ For every $q in NN$ such that $integral_(RR^n) norm(h)^q f(h) thin dif h < oo$,
    $
      lim_(K -> oo) EE[norm(A(hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
    $
  + _(Full-vector $L^q$ and MSE convergence for injective $A$)_ If $A$ is injective, then for every $q in NN$ with $integral_(RR^n) norm(h)^q f(h) thin dif h < oo$,
    $
      lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^q] = 0,
    $
    and whenever $integral_(RR^n) norm(h)^2 f(h) thin dif h < oo$,
    $
      lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
    $
] <cor:gmm-cme-general>

#corollary[End-to-end GMM--CME universality for bounded-support priors][
  Let $m, n in NN$, let $S in RR^(m times m)$ and $Sigma_0 in RR^(n times n)$ be symmetric positive definite, let $A in RR^(m times n)$ be an arbitrary matrix, and let $R > 0$. Let $f : RR^n -> RR$ be a measurable PDF vanishing outside $overline(B)(0, R)$. Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ on $RR^n$ (whose component covariances are positive scalar multiples of $Sigma_0$) such that the radially clipped #gmm #cme functions $op("clip")_R compose hat(h)^((K))$ satisfy:
  + _(Locally uniform convergence)_ For every radius $r > 0$,
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y)) = 0.
    $
  + _(Full-vector $L^q$ convergence)_ For every $q in NN$,
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^q] = 0.
    $
  + _(Asymptotic MSE optimality)_
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
    $
] <cor:gmm-cme-clipped>

= Limitations and Counterexamples

The following formal counterexamples (beyond the Hexagon Math paper, formalized in `Limitations.lean`) show why stronger versions of the main theorems do not hold.

#theorem[No uniform GMM approximation for continuous PDFs #lean("no_uniform_gmm_approximation_continuous")][
  The vanishing-at-infinity assumption in @thm:gmm-density-uniform cannot be dropped. Specifically, for $n = 1$, there exists a continuous PDF $f : RR -> RR$ (#lean("spikePDF"), a sum of disjoint triangular spikes of height $2$ and half-width $2^(-(k+2))$ centered at $k + 1$ for $k in NN$) that does not vanish at infinity, and no sequence of #gmm PDFs $(f^((K)))_(K in NN)$ (@def:gmmPDF) converges uniformly to $f$ on $RR$, even when the number of components, covariances, weights, and component means vary arbitrarily with $K$.
] <thm:no-uniform-gmm-approximation-continuous>

#theorem[No global uniform CME convergence (invertible $A$) #lean("no_global_uniform_cme_inv")][
  Locally uniform convergence in @thm:cme-uniform-balls-inv cannot in general be strengthened to global uniform convergence on $RR^n$. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, and $A = 1$ (invertible), and let $f = cal(N)(0, 1)$ and $f^((K)) = cal(N)(0, v_K)$ with $v_K = 1 + 1 / (K + 1)$. Then $f$ and every $f^((K))$ are continuous PDFs, and $f^((K))$ converges uniformly to $f$ on all of $RR$ (indeed, $|f(h) - f^((K))(h)| <= 2 (2 pi)^(-1/2) (v_K - 1)$ for all $h in RR$), so all hypotheses of @thm:cme-uniform-balls-inv hold. Yet $hat(h)(y) = y / 2$ and $hat(h)^((K))(y) = (v_K / (v_K + 1)) y$, so $hat(h)^((K))$ does not converge uniformly to $hat(h)$ on $RR$.
] <thm:no-global-uniform-cme-inv>

#theorem[No locally uniform CME convergence when $A$ is not invertible #lean("no_local_uniform_cme_of_not_invertible")][
  The invertibility assumption on $A$ in @thm:cme-uniform-balls-inv cannot be dropped. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, and $A = 0$ (singular), let $f = cal(N)(0, 1)$, and let
  $
    f^((K))(h) = (1 - 1 / (K + 1)) phi(h) + (1 / (K + 1)) phi(h - (K + 1))
  $
  (#lean("bumpShiftPrior")), where $phi$ is the standard normal density. Then $f$ and every $f^((K))$ are continuous PDFs, and $f^((K))$ converges uniformly to $f$ on all of $RR$ (indeed, $|f(h) - f^((K))(h)| <= (2 pi)^(-1/2) / (K + 1)$ for all $h in RR$), so all remaining hypotheses of @thm:cme-uniform-balls-inv hold. Yet when $A = 0$ the #cme equals the constant prior mean, giving $hat(h)(y) = 0$ and $hat(h)^((K))(y) = 1$ for every $K in NN$ and every $y in RR$. Consequently, for every radius $r > 0$,
  $
    sup_(y in overline(B)(0, r)) norm(hat(h)^((K))(y) - hat(h)(y)) >= 1,
  $
  so $hat(h)^((K))$ fails to converge to $hat(h)$ even pointwise (let alone locally uniformly).
] <thm:no-local-uniform-cme-of-not-invertible>

#theorem[No uniform GMM approximation #lean("no_uniform_gmm_approximation")][
  Weighted $L^1$ convergence in @thm:gmm-density-weighted-L1 cannot in general be strengthened to uniform convergence on $RR^n$. Specifically, for $n = 1$, there exists a measurable PDF $f : RR -> RR$ with finite first moment (namely, the indicator function $f = bold(1)_[0, 1]$, #lean("unitIntervalPDF")) such that no sequence of #gmm PDFs $(f^((K)))_(K in NN)$ (@def:gmmPDF) converges uniformly to $f$ on $RR$, even when the number of components, covariances, weights, and component means are allowed to vary arbitrarily with $K$.
] <thm:no-uniform-gmm-approximation>

#theorem[No global uniform CME convergence #lean("no_global_uniform_cme_convergence")][
  Locally uniform convergence in @thm:cme-uniform-balls-R cannot in general be strengthened to global uniform convergence on $RR^m$. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, and $A = 1$, and let $f = cal(N)(0, 1)$ and $f^((K)) = cal(N)(0, 1 + 1 / (K + 1))$. Then $f$ and every $f^((K))$ are measurable PDFs, $f$ has finite first moment, and $norm(f - f^((K)))_Lw -> 0$, so all hypotheses of @thm:cme-uniform-balls-R hold. Yet $hat(h)(y) = y / 2$ and $hat(h)^((K))(y) = (v_K / (v_K + 1)) y$ with $v_K = 1 + 1 / (K + 1)$, so $hat(h)^((K))$ does not converge uniformly to $hat(h)$ on $RR$.
] <thm:no-global-uniform-cme-convergence>

#theorem[No full-vector $L^1$ or $L^2$ CME convergence when $ker A != {0}$ #lean("no_L1_L2_of_ker_nonzero")][
  The injectivity condition $ker A = {0}$ in @cor:cme-Lq-injective and @cor:cme-mse-injective cannot be dropped. Specifically, consider the observation model of @def:obsModel with $m = 1$, $n = 2$, $S = 1$, and $A = mat(1, 0)$ (#lean("projMatrixA"), which is not injective). There exist a measurable PDF $f : RR^2 -> RR$ (#lean("kerLimitPrior")) with finite first and second moments and a sequence of measurable PDFs $(f^((K)))_(K in NN)$ with $norm(f - f^((K)))_Lw -> 0$ such that the full-vector $L^1$ error diverges:
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))] = oo.
  $
  Consequently, neither $L^1$ nor $L^2$ convergence holds for the full vector.
] <thm:no-L1-L2-of-ker-nonzero>

#theorem[Finite second moment is necessary for $L^2$ CME convergence #lean("finite_second_moment_necessary_for_L2")][
  The finite second moment assumption in @cor:cme-obs-Lq, @cor:cme-Lq-injective (for $q = 2$), and @cor:cme-mse-injective cannot be dropped. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, and $A = 1$, and let $f(h) = (1 + |h|)^(-3)$ (#lean("heavyTailPrior")). Then $f$ is a continuous PDF with finite first moment ($integral_(RR) |h| f(h) thin dif h < oo$) and infinite second moment ($integral_(RR) |h|^2 f(h) thin dif h = oo$), and its #cme $hat(h)$ satisfies
  $
    EE[norm(hat(h)(Y))^2] = oo.
  $
] <thm:finite-second-moment-necessary-for-L2>

#theorem[Plain $L^1$ convergence and bounded first moments do not imply weighted $L^1$ convergence #lean("plain_L1_bounded_moments_not_weighted_L1")][
  Let $f = cal(N)(0, 1)$ and define for each $K in NN$ the mixture PDF
  $
    f^((K))(h) = (1 - 1 / (K + 1)) phi(h) + (1 / (K + 1)) phi(h - (K + 1))
  $
  (#lean("bumpShiftPrior")), where $phi$ is the standard normal density. Then $f$ and every $f^((K))$ are measurable PDFs with finite first moments, $f^((K)) -> f$ in plain $L^1$ ($lim_(K -> oo) integral_(RR) |f(h) - f^((K))(h)| thin dif h = 0$), and the first moments $integral_(RR) |h| f^((K))(h) thin dif h$ are uniformly bounded in $K$. Yet $f^((K))$ does not converge to $f$ in weighted $L^1$ (@def:weightedL1):
  $
    norm(f - f^((K)))_Lw = integral_(RR) (1 + |h|) |f(h) - f^((K))(h)| thin dif h cancel(->) 0.
  $
] <thm:plain-L1-bounded-moments-not-weighted-L1>

#theorem[Weighted $L^1$ convergence does not bound second moments #lean("weighted_L1_not_bounded_second_moment")][
  Let $f = cal(N)(0, 1)$ and define for each $K in NN$ the mixture PDF
  $
    f^((K))(h) = (1 - 1 / (K + 1)) phi(h) + (1 / (K + 1)) phi(h - (K + 1)^(3 slash 4))
  $
  (#lean("bumpShift34Prior")), where $phi$ is the standard normal density. Then $f$ has finite first and second moments, every $f^((K))$ is a measurable PDF with finite second moment, and $norm(f - f^((K)))_Lw -> 0$. Yet the second moments of $f^((K))$ diverge:
  $
    lim_(K -> oo) integral_(RR) |h|^2 f^((K))(h) thin dif h = oo.
  $
] <thm:weighted-L1-not-bounded-second-moment>

#theorem[No global uniform convergence for the clipped CME #lean("no_global_uniform_clipped_cme")][
  Locally uniform convergence in part 1 of @thm:clipped-cme-main cannot in general be strengthened to global uniform convergence on $RR^m$, even for compactly supported priors with clipping. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, $A = 1$, and $R = 1$. Let $f = bold(1)_([-1, 0])$ (#lean("shiftIntervalPDF")), which is a measurable PDF supported in $overline(B)(0, 1)$, and define for each $K in NN$
  $
    f^((K))(h) = (1 - w_K) f(h) + w_K thin bold(1)_([c_K, c_K + 1])(h)
  $
  (#lean("mixShiftPDF")), where $w_K = 1 / (K + 1)^2$ and $c_K = K + 1$. Then every $f^((K))$ is a measurable PDF and $norm(f - f^((K)))_Lw <= 5 / (K + 1) -> 0$. Yet for all $y in RR$ we have $hat(h)(y) <= 0$, whereas at $y = c_K$ for all $K >= 16$ the Gaussian likelihood of $f$ decays exponentially while $w_K$ decays only polynomially, forcing $hat(h)^((K))(c_K) >= 1$ and hence $op("clip")_1 (hat(h)^((K))(c_K)) = 1$. Thus $|op("clip")_1 (hat(h)^((K))(c_K)) - hat(h)(c_K)| >= 1$, so $op("clip")_1 compose hat(h)^((K))$ does not converge uniformly to $hat(h)$ on $RR$.
] <thm:no-global-uniform-clipped-cme>

#theorem[Plain $L^1$ convergence is insufficient for the clipped CME #lean("plain_L1_not_enough_for_clipped_cme")][
  Weighted $L^1$ convergence in @thm:clipped-cme-main cannot in general be weakened to plain $L^1$ convergence when $ker A != {0}$. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, $A = 0$, and $R = 1$. Let $f = bold(1)_([-1, 0])$ (#lean("shiftIntervalPDF")), supported in $overline(B)(0, 1)$, and define for each $K in NN$
  $
    f^((K))(h) = (1 - 1 / (K + 1)) f(h) + (1 / (K + 1)) thin bold(1)_([2(K + 1), thin 2(K + 1) + 1])(h)
  $
  (#lean("mixShiftPDF")). Then every $f^((K))$ is a measurable PDF and $f^((K)) -> f$ in plain $L^1$ (with error at most $2 / (K + 1) -> 0$). Yet because $A = 0$ the #cme equals the constant prior mean: $hat(h)(y) = -1/2$ while $hat(h)^((K))(y) = 3/2 + 1 / (K + 1) >= 1$, so $op("clip")_1 (hat(h)^((K))(y)) = 1$ for every $K in NN$ and every $y in RR$. Consequently,
  $
    norm(op("clip")_1 (hat(h)^((K))(y)) - hat(h)(y)) >= 1
  $
  for all $K$ and $y$, so locally uniform, $L^1$, and $L^2$ convergence all fail simultaneously.
] <thm:plain-L1-not-enough-for-clipped-cme>

#bibliography("refs.bib", style: "ieee")
