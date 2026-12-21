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

#title[Summary]
#set document(title: "Summary", author: "John Doe")
#align(center)[
  Michael Koller
  #text(size: 9pt, fill: luma(100))[with assistance from Antigravity (Gemini)]
]

Inline badges such as #lean("name") indicate that the item corresponds to a Lean declaration of that name in the formalization, whose source code can be found in this repository.

= Definitions

#definition[Multivariate Gaussian PDF #lean("multivariateGaussianPDF")][
  Let $n in NN$, let $mu in RR^n$ be a mean vector, and let $Sigma in RR^(n times n)$ be a positive definite covariance matrix ($Sigma succ 0$). The multivariate Gaussian probability density function (PDF) at $x in RR^n$ is given by
  $
    g_(mu, Sigma)(x) = ((2 pi)^(n / 2) sqrt(det(Sigma)))^(-1) exp(-1/2 (x - mu)^top Sigma^(-1) (x - mu)).
  $
] <def:multivariateGaussianPDF>

#definition[Observation model][
  Let $m, n in NN$, let $A in RR^(m times n)$ be an observation matrix, let $S in RR^(m times m)$ be a positive definite noise covariance matrix ($S succ 0$), and let $f_H : RR^n -> RR$ be a prior PDF. The _linear Gaussian observation model_ is
  $
    Y = A H + N,
  $
  where $H in RR^n$ has prior PDF $f_H$, $N tilde cal(N)(0, S)$ is independent additive Gaussian noise, and $Y in RR^m$ is the observation.

  Throughout, uppercase letters ($H, N, Y$) denote random vectors and lowercase letters ($h, n, y$) denote their Euclidean realizations. In the formalization, we work directly on Euclidean space via the induced joint PDF $f_H (h) thin g_(0, S)(y - A h)$ on $RR^n times RR^m$ (using @def:multivariateGaussianPDF), rather than constructing an explicit underlying probability space. The square case $m = n$ recovers the model used by #lean("noiseDens"), #lean("fyPDF"), and #lean("cme").
] <def:obsModel>

#definition[Observation PDF #lean("fyPDFR")][
  Under the observation model of @def:obsModel, the observation PDF at $y in RR^m$ is given (using @def:multivariateGaussianPDF) by
  $
    f_Y (y) = integral_(RR^n) g_(0, S)(y - A h) f_H (h) thin dif h.
  $
  The square case $m = n$ corresponds to #lean("fyPDF").
] <def:fyPDF>

#definition[Conditional mean estimator #lean("cmeR")][
  Under the observation model of @def:obsModel, the #cme is the function $hat(h) : RR^m -> RR^n$ given at $y in RR^m$ (using @def:multivariateGaussianPDF and @def:fyPDF) by
  $
    hat(h)(y) = integral_(RR^n) (g_(0, S)(y - A h) f_H (h)) / (f_Y (y)) thin h thin dif h.
  $
  Its value $hat(h)(y)$ is called the _conditional mean estimate_ at $y$. The square case $m = n$ corresponds to #lean("cme").
] <def:cme>

#definition[Gaussian mixture model #lean("gmmPDF")][
  Let $n, K in NN$, let $Sigma in RR^(n times n)$ be a positive definite covariance matrix ($Sigma succ 0$), let $mu_1, dots, mu_K in RR^n$ be component means, and let $w = (w_1, dots, w_K) in RR^K$ be _mixture weights_ (#lean("IsMixtureWeights")), i.e., $w_i >= 0$ for all $i in {1, dots, K}$ and $sum_(i=1)^K w_i = 1$. The #gmm PDF with $K$ _mixture components_, evaluated at $x in RR^n$, is given (using @def:multivariateGaussianPDF) by
  $
    f_("GMM")^((K))(x) = sum_(i=1)^K w_i thin g_(mu_i, Sigma)(x).
  $
] <def:gmmPDF>

#definition[Observable projection #lean("obsProj")][
  Under the observation model of @def:obsModel, the _observable projection_ $Pi_A : RR^n -> RR^n$ is the orthogonal projection onto $(ker A)^perp subset.eq RR^n$. It isolates the component of $h in RR^n$ that is visible through the observation matrix $A$, since $A (Pi_A h) = A h$ and all components in $ker A$ are mapped to zero by $A$ (in particular, $Pi_A = I$ when $A$ is injective).
] <def:obsProj>

#definition[Observation expectation #lean("obsLaw")][
  Under the observation model of @def:obsModel, for a function $phi : RR^m -> RR$, the expectation of $phi(Y)$ (using the observation PDF $f_Y$ from @def:fyPDF) is
  $
    EE[phi(Y)] = integral_(RR^m) phi(y) f_Y (y) thin dif y.
  $
  In the Lean formalization, this is represented as integration against the corresponding measure #lean("obsLaw").
] <def:obsLaw>

#definition[Joint expectation #lean("jointLaw")][
  Under the observation model of @def:obsModel, for a function $phi : RR^n times RR^m -> RR$, the expectation of $phi(H, Y)$ (using @def:multivariateGaussianPDF) is
  $
    EE[phi(H, Y)] = integral_(RR^n times RR^m) phi(h, y) f_H (h) thin g_(0, S)(y - A h) thin dif h thin dif y.
  $
  In the Lean formalization, this is represented as integration against the corresponding measure #lean("jointLaw").
] <def:jointLaw>

#definition[Weighted $L^1$ convergence][
  Let $n in NN$, let $f_H : RR^n -> RR$, and let $(f_H^((K)))_(K in NN)$ be a sequence of functions $RR^n -> RR$. We say that $f_H^((K))$ converges to $f_H$ in _weighted $L^1$_ if for every $epsilon > 0$ there exists $K_0 in NN$ such that for all $K >= K_0$,
  $
    integral_(RR^n) (1 + norm(h)) thin |f_H (h) - f_H^((K))(h)| thin dif h < epsilon.
  $
] <def:weightedL1>

#definition[Radial clipping #lean("ballClip")][
  For $R >= 0$, the radial projection (clipping) onto the closed Euclidean ball of radius $R$ centered at $0$ is defined for $x in RR^n$ by
  $
    op("clip")_R (x) = cases(
      x & "if" norm(x) <= R,
      (R / norm(x)) thin x & "if" norm(x) > R.
    )
  $
] <def:ballClip>

= Theorem 5(a) of @nguyen2020

#gmm specialization of Theorem 5(a) of @nguyen2020 (with common covariance $sigma_K^2 C$ for any positive definite matrix $C$; choosing $C = I$ gives isotropic components belonging to both @def:gmmPDF and the mixture class of @nguyen2020).

#theorem[Universal uniform approximation of $C_0$ PDFs by GMMs #lean("gmm_density_uniform")][
  Let $n in NN$, and let $f_H : RR^n -> RR$ be a continuous PDF that vanishes at infinity (#lean("VanishesAtInfinity"), i.e., $lim_(norm(h) -> oo) f_H (h) = 0$). Then there exists a sequence of #gmm PDFs $(f_H^((K)))_(K in NN)$ (@def:gmmPDF) that converges uniformly to $f_H$ on $RR^n$:
  $
    lim_(K -> oo) sup_(x in RR^n) |f_H (x) - f_H^((K))(x)| = 0.
  $
] <thm:gmm-density-uniform>

The vanishing-at-infinity assumption cannot be dropped; see @thm:no-uniform-gmm-approximation-continuous.

= Theorem 2 of @koller2022

#theorem[Locally uniform CME convergence (square case) #lean("cme_uniform_balls_inv")][
  Consider the observation model of @def:obsModel in the square case $m = n$, and assume that $A in RR^(n times n)$ is invertible. Let $f_H : RR^n -> RR$ be a continuous PDF, and let $(f_H^((K)))_(K in NN)$ be a sequence of continuous PDFs converging uniformly to $f_H$, i.e., for every $epsilon > 0$ there exists $K_0 in NN$ such that for all $K >= K_0$ and all $x in RR^n$,
  $
    |f_H (x) - f_H^((K))(x)| < epsilon.
  $
  Let $hat(h)$ and $hat(h)^((K))$ denote the #cme associated with $f_H$ and $f_H^((K))$, respectively (@def:cme). Then $hat(h)^((K))$ converges to $hat(h)$ locally uniformly: for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(norm(y) <= r) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
] <thm:cme-uniform-balls-inv>

Locally uniform convergence cannot in general be strengthened to global uniform convergence (see @thm:no-global-uniform-cme-inv), and the invertibility assumption on $A$ cannot be dropped (see @thm:no-local-uniform-cme-of-not-invertible).

= New Results

== Gaussian Mixture Models

#theorem[Universal weighted $L^1$ approximation by GMMs #lean("gmm_density_weighted_L1")][
  Let $n in NN$, and let $f_H : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) f_H (h) thin dif h < oo$). Then there exists a sequence of #gmm PDFs $(f_H^((K)))_(K in NN)$ (@def:gmmPDF) that converges to $f_H$ in weighted $L^1$ (@def:weightedL1).
] <thm:gmm-density-weighted-L1>

Weighted $L^1$ convergence cannot in general be strengthened to uniform convergence on $RR^n$ (see @thm:no-uniform-gmm-approximation), nor is it implied by plain $L^1$ convergence together with uniformly bounded first moments (see @thm:plain-L1-bounded-moments-not-weighted-L1).

== Conditional Mean Estimator

#theorem[Locally uniform CME convergence #lean("cme_uniform_balls_R")][
  Consider the observation model of @def:obsModel, and assume that the prior PDF $f_H$ has finite first moment ($integral_(RR^n) norm(h) f_H (h) thin dif h < oo$). Let $(f_H^((K)))_(K in NN)$ be a sequence of PDFs converging to $f_H$ in weighted $L^1$ (@def:weightedL1), and let $hat(h)$ and $hat(h)^((K))$ denote the #cme associated with $f_H$ and $f_H^((K))$, respectively (@def:cme). Then $hat(h)^((K))$ converges to $hat(h)$ locally uniformly: for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(norm(y) <= r) norm(hat(h)(y) - hat(h)^((K))(y)) = 0.
  $
] <thm:cme-uniform-balls-R>

Locally uniform convergence cannot in general be strengthened to global uniform convergence on $RR^m$; see @thm:no-global-uniform-cme-convergence.

#theorem[Observable $L^1$ CME convergence #lean("cme_obs_L1_R")][
  Under the hypotheses of @thm:cme-uniform-balls-R, let $Pi_A$ be the observable projection (@def:obsProj). Then, with the expectation as in @def:obsLaw,
  $
    lim_(K -> oo) EE[norm(Pi_A (hat(h)^((K))(Y) - hat(h)(Y)))] = 0.
  $
] <thm:cme-obs-L1-R>

#theorem[$L^1$ CME convergence (injective $A$) #lean("cme_L1_R_of_injective")][
  Under the hypotheses of @thm:cme-uniform-balls-R, assume further that $A$ is injective $(ker A = {0})$. Then, with the expectation as in @def:obsLaw,
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))] = 0.
  $
] <thm:cme-L1-R-of-injective>

The injectivity assumption $ker A = {0}$ cannot be dropped; see @thm:no-L1-L2-of-ker-nonzero.

#theorem[Observable $L^2$ CME convergence #lean("cme_obs_L2_R")][
  Under the hypotheses of @thm:cme-uniform-balls-R, assume further that $f_H$ has finite second moment ($integral_(RR^n) norm(h)^2 f_H (h) thin dif h < oo$). Then, with the expectation as in @def:obsLaw,
  $
    lim_(K -> oo) EE[norm(A(hat(h)^((K))(Y) - hat(h)(Y)))^2] = 0.
  $
] <thm:cme-obs-L2-R>

The finite second moment assumption on $f_H$ cannot be dropped (see @thm:finite-second-moment-necessary-for-L2); note also that weighted $L^1$ convergence does not in general keep the second moments of $f_H^((K))$ bounded (see @thm:weighted-L1-not-bounded-second-moment).

#theorem[$L^2$ CME convergence (injective $A$) #lean("cme_L2_R_of_injective")][
  Under the hypotheses of @thm:cme-uniform-balls-R, assume further that $f_H$ has finite second moment ($integral_(RR^n) norm(h)^2 f_H (h) thin dif h < oo$) and that $A$ is injective $(ker A = {0})$. Then, with the expectation as in @def:obsLaw,
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^2] = 0.
  $
] <thm:cme-L2-R-of-injective>

Neither the injectivity assumption (@thm:no-L1-L2-of-ker-nonzero) nor the finite second moment assumption (@thm:finite-second-moment-necessary-for-L2) can be dropped.

#theorem[Asymptotic MSE optimality (injective $A$) #lean("cme_mse_R_of_injective")][
  Under the hypotheses of @thm:cme-uniform-balls-R, assume further that $f_H$ has finite second moment ($integral_(RR^n) norm(h)^2 f_H (h) thin dif h < oo$) and that $A$ is injective $(ker A = {0})$. Then, with the expectation as in @def:jointLaw, the #mse of $hat(h)^((K))$ converges to that of $hat(h)$:
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
] <thm:cme-mse-R-of-injective>

Neither the injectivity assumption (@thm:no-L1-L2-of-ker-nonzero) nor the finite second moment assumption (@thm:finite-second-moment-necessary-for-L2) can be dropped.

== Clipped Conditional Mean Estimator

When $ker A != {0}$, full-vector $L^1$ and $L^2$ convergence fail in general (@thm:no-L1-L2-of-ker-nonzero). This regime arises in many underdetermined inverse problems—such as compressed sensing, image inpainting, and tomography—where signals naturally lie in a bounded domain (e.g., bounded pixel intensities or physical parameters). If the true prior $f_H$ is supported in a closed ball of radius $R$, radially clipping the approximating estimator via @def:ballClip restores full-vector convergence for *arbitrary* rectangular $A$ without requiring the approximating priors $f_H^((K))$ to be compactly supported (in particular, $f_H^((K))$ may be #gmm PDFs). Because compact support automatically implies finite first and second moments, no separate moment hypotheses on $f_H$ are needed.

#theorem[Locally uniform clipped CME convergence #lean("clipped_cme_uniform_balls_R")][
  Consider the observation model of @def:obsModel (with arbitrary rectangular $A in RR^(m times n)$), let $R >= 0$, and assume that the prior PDF $f_H$ is supported in the closed ball ${h in RR^n : norm(h) <= R}$ (i.e., $f_H (h) = 0$ for all $norm(h) > R$). Let $(f_H^((K)))_(K in NN)$ be a sequence of PDFs converging to $f_H$ in weighted $L^1$ (@def:weightedL1), and let $hat(h)$ and $hat(h)^((K))$ denote the associated #cme functions (@def:cme). Then for every radius $r > 0$,
  $
    lim_(K -> oo) sup_(norm(y) <= r) norm(hat(h)(y) - op("clip")_R (hat(h)^((K))(y))) = 0.
  $
] <thm:clipped-cme-uniform-balls-R>

Locally uniform convergence cannot in general be strengthened to global uniform convergence (see @thm:no-global-uniform-clipped-cme), and weighted $L^1$ convergence cannot in general be weakened to plain $L^1$ convergence (see @thm:plain-L1-not-enough-for-clipped-cme).

#theorem[Full-vector $L^1$ clipped CME convergence #lean("clipped_cme_L1_R")][
  Under the hypotheses of @thm:clipped-cme-uniform-balls-R, with the expectation as in @def:obsLaw,
  $
    lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))] = 0.
  $
] <thm:clipped-cme-L1-R>

Weighted $L^1$ convergence cannot in general be weakened to plain $L^1$ convergence; see @thm:plain-L1-not-enough-for-clipped-cme.

#theorem[Full-vector $L^2$ clipped CME convergence #lean("clipped_cme_L2_R")][
  Under the hypotheses of @thm:clipped-cme-uniform-balls-R, with the expectation as in @def:obsLaw,
  $
    lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^2] = 0.
  $
] <thm:clipped-cme-L2-R>

Weighted $L^1$ convergence cannot in general be weakened to plain $L^1$ convergence; see @thm:plain-L1-not-enough-for-clipped-cme.

#theorem[Asymptotic MSE optimality of clipped CME #lean("clipped_cme_mse_R")][
  Under the hypotheses of @thm:clipped-cme-uniform-balls-R, with the expectation as in @def:jointLaw,
  $
    lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
] <thm:clipped-cme-mse-R>

= Limitations

#theorem[No uniform GMM approximation for continuous PDFs #lean("no_uniform_gmm_approximation_continuous")][
  The vanishing-at-infinity assumption in @thm:gmm-density-uniform cannot be dropped. Specifically, for $n = 1$, there exists a continuous PDF $f_H : RR -> RR$ (#lean("spikePDF"), a sum of disjoint triangular spikes of height $2$ and half-width $2^(-(k+2))$ centered at $k + 1$ for $k in NN$) that does not vanish at infinity, and no sequence of #gmm PDFs $(f_H^((K)))_(K in NN)$ (@def:gmmPDF) converges uniformly to $f_H$ on $RR$, even when the number of components, covariances, weights, and component means vary arbitrarily with $K$.
] <thm:no-uniform-gmm-approximation-continuous>

#theorem[No global uniform CME convergence (square case) #lean("no_global_uniform_cme_inv")][
  Locally uniform convergence in @thm:cme-uniform-balls-inv cannot in general be strengthened to global uniform convergence on $RR^n$. Specifically, consider the observation model of @def:obsModel in the square case $m = n = 1$ with $S = 1$ and $A = 1$ (invertible), and let $f_H = cal(N)(0, 1)$ and $f_H^((K)) = cal(N)(0, v_K)$ with $v_K = 1 + 1 / (K + 1)$. Then $f_H$ and every $f_H^((K))$ are continuous PDFs, and $f_H^((K))$ converges uniformly to $f_H$ on all of $RR$ (indeed, $|f_H (x) - f_H^((K))(x)| <= 2 (2 pi)^(-1/2) (v_K - 1)$ for all $x in RR$), so all hypotheses of @thm:cme-uniform-balls-inv hold. Yet the associated #cme functions satisfy $hat(h)(y) = y / 2$ and $hat(h)^((K))(y) = (v_K / (v_K + 1)) y$, so $hat(h)^((K))$ does not converge uniformly to $hat(h)$ on $RR$.
] <thm:no-global-uniform-cme-inv>

#theorem[No locally uniform CME convergence when $A$ is not invertible #lean("no_local_uniform_cme_of_not_invertible")][
  The invertibility assumption on $A$ in @thm:cme-uniform-balls-inv cannot be dropped. Specifically, consider the observation model of @def:obsModel in the square case $m = n = 1$ with $S = 1$ and $A = 0$ (singular), let $f_H = cal(N)(0, 1)$, and let
  $
    f_H^((K))(h) = (1 - 1 / (K + 1)) phi(h) + (1 / (K + 1)) phi(h - (K + 1))
  $
  (#lean("bumpShiftPrior")), where $phi$ is the standard normal density. Then $f_H$ and every $f_H^((K))$ are continuous PDFs, and $f_H^((K))$ converges uniformly to $f_H$ on all of $RR$ (indeed, $|f_H (x) - f_H^((K))(x)| <= (2 pi)^(-1/2) / (K + 1)$ for all $x in RR$), so all remaining hypotheses of @thm:cme-uniform-balls-inv hold. Yet when $A = 0$ the #cme equals the constant prior mean, giving $hat(h)(y) = 0$ and $hat(h)^((K))(y) = 1$ for every $K in NN$ and every $y in RR$. Consequently, for every radius $r > 0$,
  $
    sup_(norm(y) <= r) norm(hat(h)(y) - hat(h)^((K))(y)) >= 1,
  $
  so $hat(h)^((K))$ fails to converge to $hat(h)$ even pointwise (let alone locally uniformly).
] <thm:no-local-uniform-cme-of-not-invertible>

#theorem[No uniform GMM approximation #lean("no_uniform_gmm_approximation")][
  Weighted $L^1$ convergence in @thm:gmm-density-weighted-L1 cannot in general be strengthened to uniform convergence on $RR^n$. Specifically, for $n = 1$, there exists a measurable PDF $f_H : RR -> RR$ with finite first moment (namely, the indicator function $f_H = bold(1)_[0, 1]$, #lean("unitIntervalPDF")) such that no sequence of #gmm PDFs $(f_H^((K)))_(K in NN)$ (@def:gmmPDF) converges uniformly to $f_H$ on $RR$, even when the number of components, covariances, weights, and component means are allowed to vary arbitrarily with $K$.
] <thm:no-uniform-gmm-approximation>

#theorem[No global uniform CME convergence #lean("no_global_uniform_cme_convergence")][
  Locally uniform convergence in @thm:cme-uniform-balls-R cannot in general be strengthened to global uniform convergence on $RR^m$. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, and $A = 1$, and let $f_H = cal(N)(0, 1)$ and $f_H^((K)) = cal(N)(0, 1 + 1 / (K + 1))$. Then $f_H$ and every $f_H^((K))$ are PDFs, $f_H$ has finite first moment, and $f_H^((K))$ converges to $f_H$ in weighted $L^1$ (@def:weightedL1), so all hypotheses of @thm:cme-uniform-balls-R hold. Yet the associated #cme functions satisfy $hat(h)(y) = y / 2$ and $hat(h)^((K))(y) = (v_K / (v_K + 1)) y$ with $v_K = 1 + 1 / (K + 1)$, so $hat(h)^((K))$ does not converge uniformly to $hat(h)$ on $RR$.
] <thm:no-global-uniform-cme-convergence>

#theorem[No full-vector $L^1$ or $L^2$ CME convergence when $ker A != {0}$ #lean("no_L1_L2_of_ker_nonzero")][
  The injectivity condition $ker A = {0}$ in @thm:cme-L1-R-of-injective, @thm:cme-L2-R-of-injective, and @thm:cme-mse-R-of-injective cannot be dropped. Specifically, consider the observation model of @def:obsModel with $m = 1$, $n = 2$, $S = 1$, and $A = mat(1, 0)$ (#lean("projMatrixA"), which is not injective). There exist a PDF $f_H : RR^2 -> RR$ (#lean("kerLimitPrior")) with finite first and second moments and a sequence of PDFs $(f_H^((K)))_(K in NN)$ converging to $f_H$ in weighted $L^1$ (@def:weightedL1) such that the full-vector $L^1$ error diverges:
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))] = oo,
  $
  where the expectation is as in @def:obsLaw. Consequently, neither $L^1$ nor $L^2$ convergence holds for the full vector.
] <thm:no-L1-L2-of-ker-nonzero>

#theorem[Finite second moment is necessary for $L^2$ CME convergence #lean("finite_second_moment_necessary_for_L2")][
  The finite second moment assumption in @thm:cme-obs-L2-R, @thm:cme-L2-R-of-injective, and @thm:cme-mse-R-of-injective cannot be dropped. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, and $A = 1$, and let $f_H (h) = (1 + |h|)^(-3)$ (#lean("heavyTailPrior")). Then $f_H$ is a continuous PDF with finite first moment ($integral_(RR) |h| f_H (h) thin dif h < oo$) and infinite second moment ($integral_(RR) |h|^2 f_H (h) thin dif h = oo$), and its #cme $hat(h)$ satisfies
  $
    EE[norm(hat(h)(Y))^2] = oo,
  $
  with the expectation as in @def:obsLaw.
] <thm:finite-second-moment-necessary-for-L2>

#theorem[Plain $L^1$ convergence and bounded first moments do not imply weighted $L^1$ convergence #lean("plain_L1_bounded_moments_not_weighted_L1")][
  Let $f_H = cal(N)(0, 1)$ and define for each $K in NN$ the mixture PDF
  $
    f_H^((K))(h) = (1 - 1 / (K + 1)) phi(h) + (1 / (K + 1)) phi(h - (K + 1))
  $
  (#lean("bumpShiftPrior")), where $phi$ is the standard normal density. Then $f_H$ and every $f_H^((K))$ are PDFs with finite first moments, $f_H^((K)) -> f_H$ in plain $L^1$ ($lim_(K -> oo) integral_(RR) |f_H (h) - f_H^((K))(h)| thin dif h = 0$), and the first moments $integral_(RR) |h| f_H^((K))(h) thin dif h$ are uniformly bounded in $K$. Yet $f_H^((K))$ does not converge to $f_H$ in weighted $L^1$ (@def:weightedL1):
  $
    integral_(RR) (1 + |h|) |f_H (h) - f_H^((K))(h)| thin dif h cancel(->) 0.
  $
] <thm:plain-L1-bounded-moments-not-weighted-L1>

#theorem[Weighted $L^1$ convergence does not bound second moments #lean("weighted_L1_not_bounded_second_moment")][
  Let $f_H = cal(N)(0, 1)$ and define for each $K in NN$ the mixture PDF
  $
    f_H^((K))(h) = (1 - 1 / (K + 1)) phi(h) + (1 / (K + 1)) phi(h - (K + 1)^(3 slash 4))
  $
  (#lean("bumpShift34Prior")), where $phi$ is the standard normal density. Then $f_H$ has finite first and second moments, every $f_H^((K))$ is a PDF with finite second moment, and $f_H^((K))$ converges to $f_H$ in weighted $L^1$ (@def:weightedL1). Yet the second moments of $f_H^((K))$ diverge:
  $
    lim_(K -> oo) integral_(RR) |h|^2 f_H^((K))(h) thin dif h = oo.
  $
] <thm:weighted-L1-not-bounded-second-moment>

#theorem[No global uniform convergence for the clipped CME #lean("no_global_uniform_clipped_cme")][
  Locally uniform convergence in @thm:clipped-cme-uniform-balls-R cannot in general be strengthened to global uniform convergence on $RR^m$, even for compactly supported priors with clipping. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, $A = 1$, and $R = 1$. Let $f_H = bold(1)_([-1, 0])$ (#lean("shiftIntervalPDF")), which is a PDF supported in ${h in RR : |h| <= 1}$, and define for each $K in NN$
  $
    f_H^((K))(h) = (1 - w_K) f_H (h) + w_K thin bold(1)_([c_K, c_K + 1])(h)
  $
  (#lean("mixShiftPDF")), where $w_K = 1 / (K + 1)^2$ and $c_K = K + 1$. Then every $f_H^((K))$ is a PDF and $f_H^((K)) -> f_H$ in weighted $L^1$ (@def:weightedL1), since $integral_(RR) (1 + |h|) |f_H (h) - f_H^((K))(h)| thin dif h <= 5 / (K + 1) -> 0$. Yet for all $y in RR$ we have $hat(h)(y) <= 0$, whereas at $y = c_K$ for all $K >= 16$ the Gaussian likelihood of $f_H$ decays exponentially while $w_K$ decays only polynomially, forcing $hat(h)^((K))(c_K) >= 1$ and hence $op("clip")_1 (hat(h)^((K))(c_K)) = 1$. Thus $|hat(h)(c_K) - op("clip")_1 (hat(h)^((K))(c_K))| >= 1$, so $op("clip")_1 compose hat(h)^((K))$ does not converge uniformly to $hat(h)$ on $RR$.
] <thm:no-global-uniform-clipped-cme>

#theorem[Plain $L^1$ convergence is insufficient for the clipped CME #lean("plain_L1_not_enough_for_clipped_cme")][
  Weighted $L^1$ convergence in @thm:clipped-cme-uniform-balls-R, @thm:clipped-cme-L1-R, and @thm:clipped-cme-L2-R cannot in general be weakened to plain $L^1$ convergence when $ker A != {0}$. Specifically, consider the observation model of @def:obsModel with $m = n = 1$, $S = 1$, $A = 0$, and $R = 1$. Let $f_H = bold(1)_([-1, 0])$ (#lean("shiftIntervalPDF")), supported in ${h in RR : |h| <= 1}$, and define for each $K in NN$
  $
    f_H^((K))(h) = (1 - 1 / (K + 1)) f_H (h) + (1 / (K + 1)) thin bold(1)_([2(K + 1), thin 2(K + 1) + 1])(h)
  $
  (#lean("mixShiftPDF")). Then every $f_H^((K))$ is a PDF and $f_H^((K)) -> f_H$ in plain $L^1$ (with error at most $2 / (K + 1) -> 0$). Yet because $A = 0$ the #cme equals the constant prior mean: $hat(h)(y) = -1/2$ while $hat(h)^((K))(y) = 3/2 + 1 / (K + 1) >= 1$, so $op("clip")_1 (hat(h)^((K))(y)) = 1$ for every $K in NN$ and every $y in RR$. Consequently,
  $
    norm(op("clip")_1 (hat(h)^((K))(y)) - hat(h)(y)) >= 1
  $
  for all $K$ and $y$, so locally uniform, $L^1$, and $L^2$ convergence all fail simultaneously.
] <thm:plain-L1-not-enough-for-clipped-cme>

#bibliography("refs.bib", style: "ieee")

