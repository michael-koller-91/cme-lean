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

#title[
  Summary
]

= Theorems

= Definitions

#definition[multivariateGaussianPDF][
  Let $n in NN$, let $mu in RR^n$ be a mean vector, and let $Sigma in RR^(n times n)$ be a positive definite covariance matrix ($Sigma succ 0$). The multivariate Gaussian probability density function at $x in RR^n$ is given by
  $
    f_(mu, Sigma)(x) = ((2 pi)^(n / 2) sqrt(det(Sigma)))^(-1) exp(-1/2 (x - mu)^top Sigma^(-1) (x - mu)).
  $
] <def:multivariateGaussianPDF>
