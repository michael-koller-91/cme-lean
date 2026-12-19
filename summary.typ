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

#let cme = make-acronym("CME", "Conditional Mean Estimate")
#let gmm = make-acronym("GMM", "Gaussian Mixture Model")

#title[
  Summary
]

Inline badges such as #lean("name") indicate that the item corresponds to a Lean declaration of that name in the formalization; items without a badge are included for mathematical exposition only.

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

  Throughout, uppercase letters ($H, N, Y$) denote random vectors and lowercase letters ($h, n, y$) denote their Euclidean realizations. In the formalization, we work directly on Euclidean space via the induced joint PDF $f_H (h) thin g_(0, S)(y - A h)$ on $RR^n times RR^m$ (using @def:multivariateGaussianPDF), rather than constructing an explicit underlying probability space. The square case $m = n$ recovers the model used by `noiseDens`, `fyPDF`, and `cme`.
] <def:obsModel>

#definition[Observation PDF #lean("fyPDFR")][
  Under the observation model of @def:obsModel, the observation PDF at $y in RR^m$ is given (using @def:multivariateGaussianPDF) by
  $
    f_Y (y) = integral_(RR^n) g_(0, S)(y - A h) f_H (h) thin dif h.
  $
  The square case $m = n$ corresponds to #lean("fyPDF").
] <def:fyPDF>

#definition[Conditional mean estimate #lean("cmeR")][
  Under the observation model of @def:obsModel, the #cme at $y in RR^m$ is the vector $hat(h)(y) in RR^n$ given (using @def:multivariateGaussianPDF and @def:fyPDF) by
  $
    hat(h)(y) = integral_(RR^n) (g_(0, S)(y - A h) f_H (h)) / (f_Y (y)) thin h thin dif h.
  $
  The square case $m = n$ corresponds to #lean("cme").
] <def:cme>

#definition[Gaussian mixture model #lean("gmmPDF")][
  Let $n, K in NN$, let $Sigma in RR^(n times n)$ be a positive definite covariance matrix ($Sigma succ 0$), let $mu_1, dots, mu_K in RR^n$ be component means, and let $w = (w_1, dots, w_K) in RR^K$ be _mixture weights_ (#lean("IsMixtureWeights")), i.e., $w_i >= 0$ for all $i in {1, dots, K}$ and $sum_(i=1)^K w_i = 1$. The finite #gmm PDF with $K$ _mixture components_, evaluated at $x in RR^n$, is given (using @def:multivariateGaussianPDF) by
  $
    f_("GMM")^((K))(x) = sum_(i=1)^K w_i thin g_(mu_i, Sigma)(x).
  $
] <def:gmmPDF>

#definition[Observable projection #lean("obsProj")][
  Under the observation model of @def:obsModel, the _observable projection_ $Pi_A : RR^n -> RR^n$ is the orthogonal projection onto $(ker A)^perp subset.eq RR^n$.
] <def:obsProj>

#definition[Observation law #lean("obsLaw")][
  Under the observation model of @def:obsModel, the _observation law_ $PP_Y$ is the measure on $RR^m$ that has PDF $f_Y$ (from @def:fyPDF) with respect to Lebesgue measure on $RR^m$. Equivalently,
  $
    dif PP_Y (y) = f_Y (y) thin dif y.
  $
] <def:obsLaw>

#definition[Joint law #lean("jointLaw")][
  Under the observation model of @def:obsModel, the _joint law_ $PP_(H, Y)$ is the measure on $RR^n times RR^m$ with PDF $f_H (h) thin g_(0, S)(y - A h)$ (using @def:multivariateGaussianPDF) with respect to Lebesgue measure on $RR^n times RR^m$, i.e.,
  $
    dif PP_(H, Y)(h, y) = f_H (h) thin g_(0, S)(y - A h) thin dif h thin dif y.
  $
] <def:jointLaw>

#definition[Weighted $L^1$ convergence][
  Let $n in NN$, let $f_H : RR^n -> RR$, and let $(f_H^((K)))_(K in NN)$ be a sequence of functions $RR^n -> RR$. We say that $f_H^((K))$ converges to $f_H$ in _weighted $L^1$_ if for every $epsilon > 0$ there exists $K_0 in NN$ such that for all $K >= K_0$,
  $
    integral_(RR^n) (1 + norm(h)) thin |f_H (h) - f_H^((K))(h)| thin dif h < epsilon.
  $
] <def:weightedL1>

= Theorems

