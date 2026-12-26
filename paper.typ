#import "@preview/theorion:0.6.1": *
#import "@preview/equate:0.3.2": equate
#show: show-theorion
#let (corollary-counter, corollary-box, corollary, show-corollary) = make-frame(
  "corollary",
  theorion-i18n-map.at("corollary"),
  counter: theorem-counter,
  render: render-fn,
)
#show: show-corollary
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

#title[Universal GMM Approximation and Convergence of the Conditional Mean Estimator]
#set document(title: "Universal GMM Approximation and Convergence of the Conditional Mean Estimator", author: "Michael Koller")
#align(center)[
  Michael Koller
]

#v(0.8em)
#pad(x: 1.5em)[
  #align(center)[*Abstract*]
  #v(0.2em)
  #set text(size: 9.5pt)
  We study the approximation of the conditional mean estimator (CME) $hat(h)(y) = EE[H mid(|) Y = y]$ in linear Gaussian inverse problems $Y = A H + N$ by replacing an arbitrary prior density $f$ on $RR^n$ with a Gaussian mixture model (GMM) density $f^((K))$, whose induced CME $hat(h)^((K))$ is available in closed form. Using the weighted $L^1$ norm $norm(g)_(L^1_w) = integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h$ as a unifying bridge, we first prove a universal approximation theorem showing that every measurable prior PDF with finite first moment is the $L^1_w$-limit of a sequence of GMM PDFs. We then establish a unified stability framework showing that weighted $L^1$ prior convergence implies: (i) locally uniform convergence of $hat(h)^((K))$ to $hat(h)$ on every closed ball in $RR^m$ for arbitrary rectangular matrices $A in RR^(m times n)$; (ii) $L^q$ convergence ($q >= 1$) on the observable subspace $(ker A)^perp$ and for predicted observations $A hat(h)^((K))(Y)$ whenever $f$ has finite $q$-th moment, upgrading to full-vector $L^q$ convergence and asymptotic mean squared error (MSE) optimality whenever $A$ is injective; and (iii) full-vector locally uniform, $L^q$, and MSE convergence for arbitrary $A$ and bounded-support priors via radial clipping of $hat(h)^((K))$, without requiring compactly supported approximating priors. Combining these results yields end-to-end universal convergence guarantees for closed-form GMM-based CMEs.

  *AI Disclaimer.* All results and proofs in this paper are the joint work of discussions with Antigravity (Gemini). The manuscript has been read and verified by the human author, and the theorems and proofs have additionally been formally machine-checked in the Lean 4 proof assistant.
]
#v(0.8em)

#outline(depth: 1, indent: auto)
#v(0.8em)

= Introduction and Main Results

Consider the linear Gaussian inverse problem of estimating an unknown random vector $H in RR^n$ with prior probability density function (PDF) $f$ from a noisy observation
$
  Y = A H + N,
$
where $A in RR^(m times n)$ is an arbitrary observation matrix (possibly rectangular or rank-deficient) and $N ~ cal(N)(0, S)$ is independent additive Gaussian noise with symmetric positive definite covariance $S in RR^(m times m)$. Whenever $H$ has a finite second moment, the estimator minimizing the mean squared error (MSE) $EE[norm(g(Y) - H)^2]$ is the #cme $hat(h)(y) = EE[H mid(|) Y = y]$. For general priors $f$, however, $hat(h)(y)$ requires evaluating intractable high-dimensional posterior integrals.

A tractable approach is to approximate the unknown prior $f$ by a #gmm PDF $f^((K))$ and use the resulting #cme $hat(h)^((K))$ as a surrogate estimator @koller2022. For a #gmm prior $f^((K))$, the resulting #cme $hat(h)^((K))(y)$ is available in closed form as a convex combination of linear MMSE estimators. This strategy raises two fundamental theoretical questions:
+ *Prior approximation:* In what topology can arbitrary prior densities $f$ be universally approximated by #gmm PDFs?
+ *Estimator stability:* When does convergence of a sequence of prior densities $f^((K)) -> f$ guarantee convergence of the induced #cme;s $hat(h)^((K)) -> hat(h)$?

Classical universal approximation results for mixture models (such as @nguyen2020) establish approximation in unweighted $L^p$ or $C_0$ spaces, which alone does not control first-moment posterior integrals for general matrices $A$. The central theme of this paper is that *weighted $L^1$ convergence*,
$
  norm(f - f^((K)))_(L^1_w) := integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h -> 0,
$
provides a clean, unifying bridge between universal #gmm density approximation and the #cme convergence guarantees.

== Summary of Contributions

After establishing our notation in Section 2, we develop the theory in five steps:

- *Universal weighted $L^1$ approximation by GMMs (@sec:gmm):* We prove that every measurable PDF $f$ on $RR^n$ with finite first moment is the $L^1_w$-limit of a sequence of #gmm PDFs (@thm:gmm-density-weighted-L1).
- *Locally uniform CME convergence (@sec:loc-unif):* Using a single unified two-term decomposition, we prove locally uniform convergence $hat(h)^((K)) -> hat(h)$ on every closed ball $overline(B)(0, r) subset.eq RR^m$ in two regimes: under weighted $L^1$ prior convergence for arbitrary $A in RR^(m times n)$ and finite-first-moment priors, and under uniform convergence of continuous priors for square invertible $A in RR^(n times n)$ with no moment assumptions (the latter recovering the result of @koller2022 within the same unified proof).
- *$L^q$ convergence and asymptotic MSE optimality (@sec:lq-mse):* Under weighted $L^1$ prior convergence and a finite $q$-th prior moment ($q >= 1$), we prove $lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0$ for arbitrary $A in RR^(m times n)$, where $Pi$ is the orthogonal projection onto $(ker A)^perp$. As corollaries, we obtain $EE[norm(A (hat(h)^((K))(Y) - hat(h)(Y)))^2] -> 0$ for arbitrary $A$, and full-vector $L^1$, $L^2$, and MSE convergence ($EE[norm(hat(h)^((K))(Y) - H)^2] -> EE[norm(hat(h)(Y) - H)^2]$) whenever $A$ is injective.
- *Full-vector convergence via radial clipping (@sec:clipped):* For arbitrary $A in RR^(m times n)$ and priors supported in $overline(B)(0, R)$, radially clipping $hat(h)^((K))$ to $overline(B)(0, R)$ restores full-vector locally uniform, $L^1$, $L^2$, and MSE convergence without requiring compactly supported $f^((K))$.
- *End-to-end GMM–CME universality (@sec:end-to-end):* Combining @sec:gmm with @sec:loc-unif–@sec:clipped yields end-to-end guarantees that closed-form #gmm;-based #cme;s achieve all of the above convergence modes.

Standard analytical tools invoked along the way are collected in @app:preliminaries.

= Problem Setup and Notation

Throughout this paper, let $m, n in NN$, let $norm(dot)$ and $chevron.l dot, dot chevron.r$ denote the Euclidean norm and inner product on $RR^n$ or $RR^m$ (clear from context), and let $norm(B)_("op") := sup_(norm(u) = 1) norm(B u)$ denote the spectral (operator) norm of a matrix $B$. We denote Lebesgue measure on $RR^n$ by $lambda$, and throughout, "measurable" refers to Borel measurability.

The definitions below establish the notation used throughout the paper; each is followed by a brief note explaining its role in the subsequent sections.

#definition[Closed balls and boxes][
  We reserve $r > 0$ for radii in observation space $RR^m$ and $R >= 0$ for radii or half-widths in signal space $RR^n$, writing
  $
    overline(B)(0, r) := {y in RR^m : norm(y) <= r},
    #h(1.5em)
    overline(B)(0, R) := {h in RR^n : norm(h) <= R}, \
    Q_R := [-R, R)^n subset.eq RR^n #h(0.5em) (R > 0).
  $
] <def:balls-boxes>

We use $overline(B)(0, r)$ to localize #cme convergence and $overline(B)(0, R)$ and $Q_R$ to localize priors.

#definition[Probability densities and weighted $L^1$ space][
  A *measurable PDF* on $RR^n$ is a measurable function $f : RR^n -> RR$ satisfying $f(h) >= 0$ for all $h in RR^n$ and $integral_(RR^n) f(h) thin dif h = 1$. For a measurable function $g : RR^n -> RR$, define its *weighted $L^1$ norm* by
  $
    norm(g)_(L^1_w) := integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h,
  $
  and write $g in L^1_w (RR^n)$ if $norm(g)_(L^1_w) < oo$. In particular, a measurable PDF $f$ belongs to $L^1_w (RR^n)$ if and only if it has a finite first moment, i.e., $integral_(RR^n) norm(h) thin f(h) thin dif h < oo$.
] <def:weighted-L1>

The weighted $L^1$ norm is the central metric of this paper: it simultaneously controls probability-mass and first-moment discrepancies, bridging #gmm prior approximation (@sec:gmm) to #cme convergence (@sec:loc-unif–@sec:clipped).

#definition[Gaussian densities, mollifiers, and GMMs][
  For $d in NN$, $mu in RR^d$, and a symmetric positive definite matrix $Sigma in RR^(d times d)$, let $g_(mu, Sigma)$ denote the $d$-dimensional multivariate Gaussian PDF
  $
    g_(mu, Sigma)(x) := ((2 pi)^(d slash 2) sqrt(det Sigma))^(-1) exp(- 1/2 (x - mu)^top Sigma^(-1) (x - mu)), #h(1.5em) x in RR^d.
  $
  Given a fixed symmetric positive definite base covariance $Sigma_0 in RR^(n times n)$ and bandwidth $sigma > 0$, define the scaled Gaussian mollifier
  $
    psi_sigma (h) := g_(0, sigma^2 Sigma_0)(h) = sigma^(-n) g_(0, Sigma_0)(h slash sigma), #h(1.5em) h in RR^n.
  $
  Note that $psi_sigma$ is a PDF with finite first moment ($psi_sigma in L^1_w (RR^n)$, by Fernique's theorem; see @app:preliminaries), and for any $h_0 in RR^n$ the shifted mollifier satisfies $psi_sigma (h - h_0) = g_(h_0, sigma^2 Sigma_0)(h)$. A *#gmm PDF* with common symmetric positive definite covariance $Sigma in RR^(n times n)$ is a function of the form
  $
    f_("GMM")(h) = sum_(i=1)^M w_i thin g_(mu_i, Sigma)(h),
  $
  where $M in NN$, $mu_1, dots, mu_M in RR^n$, $w_i >= 0$ for all $i$, and $sum_(i=1)^M w_i = 1$.
] <def:gmm>

The mollifier $psi_sigma$ is used in @sec:gmm as a smoothing tool to establish the universal approximation property of #gmm;s; #gmm;s themselves serve as the approximating priors whose induced #cme;s (see @eq:cme below) admit closed-form expressions.

#definition[Linear Gaussian observation model][
  Let $A in RR^(m times n)$ be an arbitrary observation matrix (with no rank assumption unless explicitly stated) and let $S in RR^(m times m)$ be a symmetric positive definite noise covariance matrix. We consider the observation model $Y = A H + N$, where $H ~ f$ and $N ~ cal(N)(0, S)$ are independent. For $y in RR^m$ and $h in RR^n$, define the *Gaussian noise likelihood*
  $
    p_n (y, h) := g_(0, S)(y - A h) = c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h)),
  $
  where the peak constant is
  $
    c_0 := ((2 pi)^(m slash 2) sqrt(det S))^(-1) > 0.
  $
] <def:obs-model>

This model covers general underdetermined, overdetermined, and rank-deficient linear inverse problems under additive Gaussian noise, and its likelihood is uniformly bounded and strictly positive ($0 < p_n (y, h) <= c_0$; see part 1 of @lem:fy-properties) throughout $RR^m times RR^n$.

#definition[Marginal density and expectations][
  Given a measurable PDF $f : RR^n -> RR$, define the induced *marginal observation density* on $RR^m$ by
  $
    f_y (y) := integral_(RR^n) p_n (y, h) thin f(h) thin dif h, #h(1.5em) y in RR^m.
  $
  For a measurable function $phi : RR^m -> RR$ (nonnegative or such that $phi thin f_y in L^1 (RR^m)$), define the *observation expectation* by
  $
    EE[phi(Y)] := integral_(RR^m) phi(y) thin f_y (y) thin dif y.
  $
  For a measurable function $phi : RR^n times RR^m -> RR$ (nonnegative or integrable against the joint density $f(h) thin p_n (y, h)$), define the *joint expectation* by
  $
    EE[phi(H, Y)] := integral_(RR^n times RR^m) phi(h, y) thin f(h) thin p_n (y, h) thin dif h thin dif y.
  $
  By Tonelli's theorem (see @app:preliminaries), the marginals of this joint density are $f$ (in $h$) and $f_y$ (in $y$), so $EE[phi(H, Y)]$ agrees with $EE[phi(Y)]$ when $phi$ depends only on $y$, and with $integral_(RR^n) phi(h) thin f(h) thin dif h$ when $phi$ depends only on $h$.
] <def:marginal-expectations>

The marginal density $f_y$ serves both as the normalizing denominator of the #cme and as the density defining the observation expectation $EE[phi(Y)]$ used for $L^q$ estimator errors, while the joint expectation defines the mean squared error $EE[norm(g(Y) - H)^2]$ analyzed in @sec:lq-mse and @sec:clipped.

#definition[Conditional mean estimator][
  Given a measurable PDF $f : RR^n -> RR$, define the #cme $hat(h) : RR^m -> RR^n$ by
  $
    hat(h)(y) := integral_(RR^n) (p_n (y, h) thin f(h)) / (f_y (y)) thin h thin dif h
  $ <eq:cme>
  whenever $f_y (y) > 0$ and the integrand is integrable on $RR^n$. For a sequence of measurable PDFs $(f^((K)))_(K in NN)$ on $RR^n$, we write $f_y^((K))(y) := integral_(RR^n) p_n (y, h) thin f^((K))(h) thin dif h$ for the corresponding marginal densities and define the associated #cme;s by
  $
    hat(h)^((K))(y) := integral_(RR^n) (p_n (y, h) thin f^((K))(h)) / (f_y^((K))(y)) thin h thin dif h.
  $ <eq:cme-K>
  When emphasizing dependence on a generic prior $g$, we write $f_(y, g)$ and $hat(h)_g$.
] <def:cme>

For priors $f$ with finite second moment, $hat(h)$ is the MMSE-optimal estimator of $H$ from $Y$, and the main goal of @sec:loc-unif–@sec:end-to-end is to determine when $hat(h)^((K))$ (or its clipped counterpart) converges to $hat(h)$.

#definition[Observable projection and radial clipping][
  Let $Pi : RR^n -> RR^n$ denote the orthogonal projection onto $(ker A)^perp subset.eq RR^n$ (in terms of a compact SVD $A = U Sigma V^top$, one has $Pi = V V^top = A^+ A$, where $A^+$ is the Moore–Penrose pseudoinverse). Note that $Pi$ is simply the identity map whenever $A$ is injective (see part 2 of @lem:obs-proj-properties). For $R >= 0$, define the *radial clipping* map $op("clip")_R : RR^n -> RR^n$ by
  $
    op("clip")_R (h) := cases(
      h & "if" norm(h) <= R,
      (R / norm(h)) thin h & "if" norm(h) > R.
    )
  $
] <def:proj-clip>

Because observations $Y = A H + N$ carry no direct information along $ker A$, unclipped global $L^q$ convergence is established on the observable subspace $(ker A)^perp$ via $Pi$ (@sec:lq-mse), whereas $op("clip")_R$ restores full-vector $L^q$ and MSE convergence for arbitrary $A$ whenever the true prior is supported in $overline(B)(0, R)$ (@sec:clipped).

= Universal Weighted $L^1$ Approximation by GMMs <sec:gmm>

This section establishes that #gmm PDFs are universal approximators in the weighted $L^1$ space $L^1_w (RR^n)$: every measurable PDF with a finite first moment can be approximated arbitrarily well in $norm(dot)_(L^1_w)$ by #gmm PDFs sharing a single scaled covariance matrix.

#theorem[Universal weighted $L^1$ approximation by GMMs][
  Let $n in NN$, let $Sigma_0 in RR^(n times n)$ be a symmetric positive definite matrix, and let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$). Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$, each with common covariance $sigma_K^2 Sigma_0$ for some $sigma_K > 0$, that converges to $f$ in weighted $L^1$:
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h = 0.
  $
] <thm:gmm-density-weighted-L1>

We defer the proof of @thm:gmm-density-weighted-L1 to @sec:gmm-proof, where we assemble it from the weighted translation continuity lemma in @sec:weighted-translation and the three-step approximation pipeline (truncation, Gaussian smoothing, and lattice quantization) in @sec:gmm-pipeline.

== Weighted Translation Continuity <sec:weighted-translation>

For $g in L^1_w (RR^n)$ and $u in RR^n$, define the *weighted translation modulus*
$
  G_g (u) := integral_(RR^n) (1 + norm(h)) thin |g(h - u) - g(h)| thin dif h.
$
The following lemma shows that $G_g$ is continuous at zero and grows at most linearly in $norm(u)$.

#lemma[Weighted $L^1$ continuity of translation][
  Let $g in L^1_w (RR^n)$. Then:
  + *(Continuity at zero)* $lim_(u -> 0) G_g (u) = 0$.
  + *(Global linear growth)* For every $u in RR^n$,
    $
      G_g (u) <= (2 + norm(u)) thin norm(g)_(L^1_w).
    $
] <lem:weighted-translation-continuity>

#proof[
  + Set $tilde(g)(h) := (1 + norm(h)) thin g(h)$. Since $g in L^1_w (RR^n)$, we have $tilde(g) in L^1 (RR^n)$ with $norm(tilde(g))_(L^1) = norm(g)_(L^1_w) < oo$, and also $norm(g)_(L^1) <= norm(g)_(L^1_w) < oo$.

    For any $h, u in RR^n$, adding and subtracting $(1 + norm(h - u)) thin g(h - u) = tilde(g)(h - u)$ and applying the triangle inequality and reverse triangle inequality yields
    $
      (1 + norm(h)) thin |g(h - u) - g(h)|
        &= |(1 + norm(h)) thin g(h - u) - tilde(g)(h)| \
        &<= |(1 + norm(h)) thin g(h - u) - (1 + norm(h - u)) thin g(h - u)| + |tilde(g)(h - u) - tilde(g)(h)| \
        &= |norm(h) - norm(h - u)| thin |g(h - u)| + |tilde(g)(h - u) - tilde(g)(h)| \
        &<= norm(u) thin |g(h - u)| + |tilde(g)(h - u) - tilde(g)(h)|.
    $
    Integrating over $h in RR^n$ and using translation invariance of Lebesgue measure on the first term, we obtain
    $
      G_g (u) <= norm(u) thin norm(g)_(L^1) + integral_(RR^n) |tilde(g)(h - u) - tilde(g)(h)| thin dif h.
    $

    The first term satisfies $norm(u) thin norm(g)_(L^1) -> 0$ as $u -> 0$. For the second term, fix any $eta > 0$. By density of compactly supported continuous functions $C_c (RR^n)$ in $L^1 (RR^n)$, choose $phi in C_c (RR^n)$ such that $norm(tilde(g) - phi)_(L^1) < eta slash 3$. Pick $R > 0$ so that $op("supp")(phi) subset.eq B(0, R)$. Then for every $u in RR^n$ with $norm(u) <= 1$, the difference $h |-> phi(h - u) - phi(h)$ vanishes outside the ball $B(0, R + 1)$. Since $phi$ is continuous with compact support, it is uniformly continuous; hence there exists $delta in (0, 1]$ such that whenever $norm(u) < delta$,
    $
      |phi(h - u) - phi(h)| < eta / (3 thin lambda(B(0, R + 1))) #h(1.5em) forall h in RR^n,
    $
    where $0 < lambda(B(0, R + 1)) < oo$. Integrating over $B(0, R + 1)$ gives $norm(phi(dot - u) - phi)_(L^1) < eta slash 3$ for all $norm(u) < delta$. By the triangle inequality and translation invariance of $lambda$,
    $
      norm(tilde(g)(dot - u) - tilde(g))_(L^1)
        &<= norm(tilde(g)(dot - u) - phi(dot - u))_(L^1) + norm(phi(dot - u) - phi)_(L^1) + norm(phi - tilde(g))_(L^1) \
        &= 2 thin norm(tilde(g) - phi)_(L^1) + norm(phi(dot - u) - phi)_(L^1) < (2 eta) / 3 + eta / 3 = eta.
    $
    Thus $lim_(u -> 0) norm(tilde(g)(dot - u) - tilde(g))_(L^1) = 0$. Combined with $norm(u) thin norm(g)_(L^1) -> 0$, this yields $lim_(u -> 0) G_g (u) = 0$.

  + For every $u in RR^n$, the triangle inequality $|g(h - u) - g(h)| <= |g(h - u)| + |g(h)|$ gives
    $
      G_g (u) <= integral_(RR^n) (1 + norm(h)) thin |g(h - u)| thin dif h + norm(g)_(L^1_w).
    $
    Substituting $z = h - u$ in the first integral and using
    $
      1 + norm(z + u) <= 1 + norm(z) + norm(u) <= (1 + norm(u))(1 + norm(z))
    $
    bounds the first term by $(1 + norm(u)) thin norm(g)_(L^1_w)$. Adding $norm(g)_(L^1_w)$ yields
    $
      G_g (u) <= (1 + norm(u)) thin norm(g)_(L^1_w) + norm(g)_(L^1_w) = (2 + norm(u)) thin norm(g)_(L^1_w).
    $
]

== Three-Step Approximation Pipeline <sec:gmm-pipeline>

While the three-step truncation, smoothing, and quantization blueprint is a classical strategy for unweighted mixture approximation (see, e.g., @nguyen2020), extending it to the weighted norm $norm(dot)_(L^1_w)$ requires accounting for the loss of translation invariance—specifically, the linear growth of the weighted translation modulus (@lem:weighted-translation-continuity) and its coupling with the truncation radius $R$ during lattice quantization (@lem:lattice-quantization).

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
  Since $f$ is a PDF with finite first moment, the nonnegative function $h |-> (1 + norm(h)) f(h)$ belongs to $L^1 (RR^n)$. Moreover, as $R -> oo$, the indicators $bold(1)_(Q_R^c)(h)$ converge pointwise to $0$ (every $h in RR^n$ lies in $Q_R$ once $R > max_i |h_i|$) and satisfy $0 <= bold(1)_(Q_R^c)(h) (1 + norm(h)) f(h) <= (1 + norm(h)) f(h)$. By the dominated convergence theorem (@app:preliminaries),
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
  Let $Sigma_0 in RR^(n times n)$ be symmetric positive definite, and let $g : RR^n -> RR$ be a measurable PDF with $g in L^1_w (RR^n)$ (in particular, $g = f_R$ from @lem:truncation). For each $sigma > 0$, define the Gaussian-smoothed density
  $
    g_sigma (h) := (psi_sigma * g)(h) = integral_(RR^n) psi_sigma (u) thin g(h - u) thin dif u.
  $
  Then $g_sigma$ is a measurable PDF with $g_sigma in L^1_w (RR^n)$, and
  $
    lim_(sigma -> 0^+) norm(g_sigma - g)_(L^1_w) = 0.
  $
] <lem:gaussian-smoothing>

#proof[
  Since $psi_sigma$ and $g$ are nonnegative and measurable, the map $(h, u) |-> psi_sigma (u) thin g(h - u)$ is nonnegative and measurable on $RR^n times RR^n$. By Tonelli's theorem (@app:preliminaries), $g_sigma$ is measurable, nonnegative, and satisfies
  $
    integral_(RR^n) g_sigma (h) thin dif h
      = integral_(RR^n) psi_sigma (u) (integral_(RR^n) g(h - u) thin dif h) dif u
      = integral_(RR^n) psi_sigma (u) thin dif u
      = 1,
  $
  where we used translation invariance of Lebesgue measure and the fact that both $g$ and $psi_sigma$ are PDFs. Hence $g_sigma$ is a measurable PDF (and in particular finite almost everywhere).

  To check $g_sigma in L^1_w (RR^n)$, apply Tonelli's theorem again, substitute $z = h - u$, and use $1 + norm(z + u) <= (1 + norm(u))(1 + norm(z))$:
  $
    norm(g_sigma)_(L^1_w)
      &= integral_(RR^n) psi_sigma (u) (integral_(RR^n) (1 + norm(h)) thin g(h - u) thin dif h) dif u \
      &= integral_(RR^n) psi_sigma (u) (integral_(RR^n) (1 + norm(z + u)) thin g(z) thin dif z) dif u \
      &<= (integral_(RR^n) (1 + norm(u)) thin psi_sigma (u) thin dif u) norm(g)_(L^1_w)
      = norm(psi_sigma)_(L^1_w) thin norm(g)_(L^1_w) < oo.
  $

  For the convergence, since $integral_(RR^n) psi_sigma (u) thin dif u = 1$, for almost every $h in RR^n$ we may write
  $
    g_sigma (h) - g(h) = integral_(RR^n) psi_sigma (u) (g(h - u) - g(h)) thin dif u.
  $
  By the triangle inequality for integrals and Tonelli's theorem,
  $
    norm(g_sigma - g)_(L^1_w)
      &<= integral_(RR^n) (1 + norm(h)) (integral_(RR^n) psi_sigma (u) thin |g(h - u) - g(h)| thin dif u) dif h \
      &= integral_(RR^n) psi_sigma (u) (integral_(RR^n) (1 + norm(h)) thin |g(h - u) - g(h)| thin dif h) dif u \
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
  For the second term, apply part 2 of @lem:weighted-translation-continuity and substitute $u = sigma v$ (noting that $psi_sigma (sigma v) thin sigma^n = g_(0, Sigma_0)(v) = psi_1 (v)$). For every $sigma in (0, 1]$, this yields
  $
    integral_(norm(u) >= delta) psi_sigma (u) thin G_g (u) thin dif u
      &<= norm(g)_(L^1_w) integral_(norm(u) >= delta) (2 + norm(u)) thin psi_sigma (u) thin dif u \
      &= norm(g)_(L^1_w) integral_(norm(v) >= delta slash sigma) (2 + sigma norm(v)) thin psi_1 (v) thin dif v \
      &<= norm(g)_(L^1_w) integral_(norm(v) >= delta slash sigma) (2 + norm(v)) thin psi_1 (v) thin dif v.
  $
  Because $psi_1 in L^1_w (RR^n)$, the integrand $(2 + norm(v)) thin psi_1 (v)$ lies in $L^1 (RR^n)$. Since $delta slash sigma -> oo$ as $sigma -> 0^+$, the indicators $bold(1)_({norm(v) >= delta slash sigma})(v)$ converge pointwise to $0$, so the dominated convergence theorem implies that this tail integral tends to $0$ as $sigma -> 0^+$. Hence there exists $sigma_0 in (0, 1]$ such that the second term is strictly less than $epsilon / 2$ for all $sigma in (0, sigma_0)$. Combining both bounds gives $norm(g_sigma - g)_(L^1_w) < epsilon$ for all $sigma in (0, sigma_0)$, proving $lim_(sigma -> 0^+) norm(g_sigma - g)_(L^1_w) = 0$.
]

#lemma[Lattice quantization of a smoothed compactly supported PDF][
  Let $Sigma_0 in RR^(n times n)$ be symmetric positive definite, let $R > 0$, let $sigma > 0$, and let $g : RR^n -> RR$ be a measurable PDF supported in $Q_R = [-R, R)^n$. For each integer $N >= 1$, set $delta_N := R slash N$ and partition $Q_R$ into the $(2 N)^n$ disjoint half-open cells
  $
    Q_(N, k) := product_(i=1)^n [k_i delta_N, thin (k_i + 1) delta_N), #h(1.5em) k in {-N, dots, N - 1}^n,
  $
  with anchor points $h_(N, k) := delta_N k$ and weights $W_(N, k) := integral_(Q_(N, k)) g(t) thin dif t$. Define
  $
    tilde(g)_(sigma, N)(h) := sum_(k in {-N, dots, N - 1}^n) W_(N, k) thin psi_sigma (h - h_(N, k)) = sum_(k in {-N, dots, N - 1}^n) W_(N, k) thin g_(h_(N, k), thin sigma^2 Sigma_0)(h).
  $
  Then $tilde(g)_(sigma, N)$ is a #gmm PDF with common covariance $sigma^2 Sigma_0$, and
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
  Since $psi_sigma (h - h_(N, k)) = g_(h_(N, k), thin sigma^2 Sigma_0)(h)$ for every $k in cal(I)_N$, it follows that $tilde(g)_(sigma, N)$ is a #gmm PDF with common covariance $sigma^2 Sigma_0$.

  Next, substituting $t = h - u$ (so $u = h - t$) in the definition of $g_sigma$ and using the partition $Q_R = union.big_(k in cal(I)_N) Q_(N, k)$ together with the support condition $g = 0$ outside $Q_R$, we obtain
  $
    g_sigma (h)
      = integral_(RR^n) psi_sigma (h - t) thin g(t) thin dif t
      = sum_(k in cal(I)_N) integral_(Q_(N, k)) psi_sigma (h - t) thin g(t) thin dif t.
  $
  Writing $W_(N, k) thin psi_sigma (h - h_(N, k)) = integral_(Q_(N, k)) psi_sigma (h - h_(N, k)) thin g(t) thin dif t$ gives
  $
    tilde(g)_(sigma, N)(h) - g_sigma (h)
      = sum_(k in cal(I)_N) integral_(Q_(N, k)) (psi_sigma (h - h_(N, k)) - psi_sigma (h - t)) thin g(t) thin dif t.
  $
  Note that $g_sigma (h)$ is finite for every $h in RR^n$ since $psi_sigma$ is bounded and $g$ integrates to $1$, so this difference is well-defined everywhere.

  Applying the triangle inequality (for the finite sum and the integral) and Tonelli's theorem, we find
  $
    norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w)
      &<= sum_(k in cal(I)_N) integral_(RR^n) (1 + norm(h)) (integral_(Q_(N, k)) g(t) thin |psi_sigma (h - h_(N, k)) - psi_sigma (h - t)| thin dif t) dif h \
      &= sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) (integral_(RR^n) (1 + norm(h)) thin |psi_sigma (h - h_(N, k)) - psi_sigma (h - t)| thin dif h) dif t.
  $
  In the inner integral, substitute $z = h - t$ (so $h = z + t$ and $h - h_(N, k) = z - (h_(N, k) - t)$) and use $1 + norm(z + t) <= (1 + norm(t))(1 + norm(z))$:
  $
    &integral_(RR^n) (1 + norm(h)) thin |psi_sigma (h - h_(N, k)) - psi_sigma (h - t)| thin dif h \
      &quad = integral_(RR^n) (1 + norm(z + t)) thin |psi_sigma (z - (h_(N, k) - t)) - psi_sigma (z)| thin dif z \
      &quad <= (1 + norm(t)) integral_(RR^n) (1 + norm(z)) thin |psi_sigma (z - (h_(N, k) - t)) - psi_sigma (z)| thin dif z \
      &quad = (1 + norm(t)) thin G_(psi_sigma)(h_(N, k) - t).
  $
  For every $k in cal(I)_N$ and every $t in Q_(N, k)$, we have $t in Q_R = [-R, R)^n$ so $norm(t) <= sqrt(n) R$, and $0 <= t_i - (h_(N, k))_i < delta_N$ for each coordinate $i in {1, dots, n}$, so $norm(h_(N, k) - t) <= sqrt(n) thin delta_N = (sqrt(n) R) / N$.

  Now fix an arbitrary $epsilon > 0$. Since $psi_sigma in L^1_w (RR^n)$, part 1 of @lem:weighted-translation-continuity yields $eta > 0$ such that
  $
    G_(psi_sigma)(u) < epsilon / (1 + sqrt(n) R) #h(1.5em) "for all" u in RR^n "with" norm(u) < eta.
  $
  For every integer $N >= 1$ with $(sqrt(n) R) / N < eta$ (i.e., $N > (sqrt(n) R) / eta$), every $k in cal(I)_N$ and every $t in Q_(N, k)$ satisfy $norm(h_(N, k) - t) < eta$, and therefore
  $
    norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w)
      &<= sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) thin (1 + sqrt(n) R) thin G_(psi_sigma)(h_(N, k) - t) thin dif t \
      &< (1 + sqrt(n) R) dot epsilon / (1 + sqrt(n) R) sum_(k in cal(I)_N) integral_(Q_(N, k)) g(t) thin dif t
      = epsilon dot 1 = epsilon.
  $
  (The strict inequality holds because $sum_k integral_(Q_(N, k)) g(t) thin dif t = 1 > 0$.) Thus $lim_(N -> oo) norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w) = 0$.
]

== Proof of the Main Theorem <sec:gmm-proof>

We now prove @thm:gmm-density-weighted-L1 by chaining the three approximation steps from @sec:gmm-pipeline.

#proof[
  Since $f$ is a PDF with finite first moment, we have
  $
    norm(f)_(L^1_w) = integral_(RR^n) f(h) thin dif h + integral_(RR^n) norm(h) thin f(h) thin dif h = 1 + integral_(RR^n) norm(h) thin f(h) thin dif h < oo,
  $
  so $f in L^1_w (RR^n)$.

  Fix an arbitrary $epsilon > 0$. We construct a #gmm PDF $tilde(f)$ with common covariance $sigma^2 Sigma_0$ (for some $sigma > 0$) satisfying $norm(tilde(f) - f)_(L^1_w) < epsilon$ in three sequential steps:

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

  Setting $tilde(f) := tilde(f)_(R, sigma, N)$, we know from @lem:lattice-quantization that $tilde(f)$ is a #gmm PDF with common covariance $sigma^2 Sigma_0$. By the triangle inequality for $norm(dot)_(L^1_w)$,
  $
    norm(tilde(f) - f)_(L^1_w)
      &<= norm(tilde(f) - f_(R, sigma))_(L^1_w) + norm(f_(R, sigma) - f_R)_(L^1_w) + norm(f_R - f)_(L^1_w) \
      &< epsilon / 3 + epsilon / 3 + epsilon / 3 = epsilon.
  $

  Finally, for each $K in NN$, applying this construction with $epsilon_K := 1 / (K + 1) > 0$ yields a #gmm PDF $f^((K))$ with common covariance $sigma_K^2 Sigma_0$ (for some $sigma_K > 0$) satisfying
  $
    0 <= norm(f - f^((K)))_(L^1_w) < 1 / (K + 1).
  $
  Letting $K -> oo$ gives $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$.
]

= Locally Uniform Convergence of the CME <sec:loc-unif>

In this section, we prove locally uniform convergence of the #cme on every closed ball $overline(B)(0, r) subset.eq RR^m$ in two complementary regimes: under weighted $L^1$ convergence of the prior densities for arbitrary observation matrices $A in RR^(m times n)$ (@thm:cme-uniform-balls-R), and under uniform convergence of continuous prior densities for square invertible $A in RR^(n times n)$ with no moment assumptions (@thm:cme-uniform-balls-inv, recovering the result of @koller2022). Both theorems are deduced from a single unified two-term decomposition and convergence criterion established in @sec:unified-decomp.

== Properties of the Noise and Marginal Densities

We begin by collecting the basic regularity, positivity, and normalization properties of $p_n$ and $f_y$.

#lemma[Properties of the noise and marginal densities][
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
  + *(Normalization)* $f_y$ is a measurable PDF on $RR^m$, i.e., $integral_(RR^m) f_y (y) thin dif y = 1$.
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

  + To show that $f_y (y) = integral_(RR^n) p_n (y, h) thin f(h) thin dif h$ is continuous on $RR^m$, we apply continuity under the integral sign (@app:preliminaries):
    - For each fixed $y in RR^m$, the map $h |-> p_n (y, h) thin f(h)$ is measurable.
    - For each fixed $h in RR^n$, the Gaussian density $y |-> p_n (y, h) = c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h))$ is continuous on $RR^m$, and hence so is $y |-> p_n (y, h) thin f(h)$.
    - By part 1 and $f >= 0$, we have the uniform domination
      $
        |p_n (y, h) thin f(h)| = p_n (y, h) thin f(h) <= c_0 thin f(h) #h(1.5em) forall y in RR^m, thin forall h in RR^n,
      $
      where $h |-> c_0 thin f(h)$ is integrable on $RR^n$ because $f$ is a PDF.

    Hence $y |-> f_y (y)$ is continuous on $RR^m$.

  + Fix $r > 0$. The closed ball $overline(B)(0, r) subset.eq RR^m$ is nonempty (since $0 in overline(B)(0, r)$) and compact. Because $f_y$ is continuous on $RR^m$ by part 3, the extreme value theorem implies that $f_y$ attains its minimum on $overline(B)(0, r)$ at some point $y_0 in overline(B)(0, r)$. Setting $m' := f_y (y_0)$, part 2 yields $m' > 0$, and by minimality $f_y (y) >= m'$ for all $y in overline(B)(0, r)$.

  + By parts 2 and 3, $f_y$ is strictly positive and continuous (hence measurable) on $RR^m$. Applying Tonelli's theorem (@app:preliminaries) and the translation substitution $z = y - A h$ gives
    $
      integral_(RR^m) f_y (y) thin dif y
        &= integral_(RR^n) f(h) (integral_(RR^m) g_(0, S)(y - A h) thin dif y) dif h \
        &= integral_(RR^n) f(h) (integral_(RR^m) g_(0, S)(z) thin dif z) dif h
        = integral_(RR^n) f(h) thin dif h
        = 1,
    $
    where we used that both $g_(0, S)$ and $f$ are PDFs. Thus $f_y$ is a measurable PDF on $RR^m$.
]

== Unified Two-Term Decomposition and Criterion <sec:unified-decomp>

To compare two #cme;s $hat(h)$ and $tilde(h)$, we first isolate the error arising from the posterior numerator and the error arising from the marginal denominator in a simple two-term identity (@lem:cme-decomp). Combined with the local lower bound on $f_y$ from @lem:fy-properties, this yields a general locally uniform convergence criterion (@lem:unified-balls) that we will instantiate for both convergence regimes in Sections 4.3 and 4.4.

#lemma[Two-term decomposition of the CME difference][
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

The next lemma packages @lem:cme-decomp into a somewhat technical, abstract criterion on $overline(B)(0, r)$: its hypotheses simply encode uniform control of the denominator error ($alpha_K$), the numerator error ($beta_K$), and the true posterior numerator ($J_r$), which we verify directly for each regime in Sections 4.3 and 4.4.

#lemma[Unified locally uniform convergence criterion][
  Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be measurable PDFs, and fix $r > 0$. By part 4 of @lem:fy-properties, choose $m' > 0$ such that $f_y (y) >= m'$ for all $y in overline(B)(0, r)$. Suppose there exist a constant $J_r >= 0$, an index $K_0 in NN$, and nonnegative sequences $(alpha_K)_(K in NN)$, $(beta_K)_(K in NN)$ with $lim_(K -> oo) alpha_K = lim_(K -> oo) beta_K = 0$ such that for all $K >= K_0$ and all $y in overline(B)(0, r)$:
  + the integrands $h |-> p_n (y, h) thin f(h) thin h$ and $h |-> p_n (y, h) thin f^((K))(h) thin h$ are integrable on $RR^n$;
  + $|f_y (y) - f_y^((K))(y)| <= alpha_K$;
  + $norm(integral_(RR^n) p_n (y, h) thin (f^((K))(h) - f(h)) thin h thin dif h) <= beta_K$;
  + $norm(integral_(RR^n) p_n (y, h) thin f(h) thin h thin dif h) <= J_r$.

  Then $hat(h)^((K))$ converges uniformly to $hat(h)$ on $overline(B)(0, r)$:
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

== Weighted $L^1$ Prior Convergence (Arbitrary $A$)

We now verify the hypotheses of @lem:unified-balls under weighted $L^1$ prior convergence for an arbitrary observation matrix $A in RR^(m times n)$. This allows us to apply @lem:unified-balls and obtain locally uniform #cme convergence in @thm:cme-uniform-balls-R.

#lemma[Uniform convergence of marginal densities][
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

@lem:fy-uniform-conv verifies condition (2) of @lem:unified-balls; the next lemma provides the uniform posterior numerator bound needed for condition (4).

#lemma[Uniform posterior moment bound][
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

Combining @lem:fy-uniform-conv and @lem:posterior-moment-bound with direct verification of the remaining hypotheses of @lem:unified-balls yields the first main theorem of this section.

#theorem[Locally uniform convergence under weighted $L^1$ prior convergence][
  Let $m, n in NN$, let $S in RR^(m times m)$ be symmetric positive definite, and let $A in RR^(m times n)$ be an arbitrary matrix. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ converging to $f$ in weighted $L^1$:
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = lim_(K -> oo) integral_(RR^n) (1 + norm(h)) thin |f(h) - f^((K))(h)| thin dif h = 0.
  $
  Then $hat(h)^((K))$ converges locally uniformly to $hat(h)$ on $RR^m$: for every radius $r > 0$,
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

== Uniform Prior Convergence (Square Invertible $A$, No Moments)

When $m = n$ and $A in RR^(n times n)$ is invertible, the Gaussian likelihood $p_n (y, h)$ itself provides integrability and moment control in $h$, allowing us to drop all moment assumptions on the priors and obtain locally uniform #cme convergence from uniform prior convergence (recovering @koller2022 via @lem:unified-balls).

The following lemma collects the three Gaussian bounds needed to verify the hypotheses of @lem:unified-balls in this regime: part 1 controls the marginal density difference, part 2 bounds the posterior numerator difference under uniform prior convergence, and part 3 ensures integrability and a uniform posterior numerator bound with no moment assumption on $f$.

#lemma[Gaussian moment bounds for invertible $A$][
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
  Write $p_n (y, h) = g_(0, S)(y - A h)$.

  + Applying the affine change of variables $z = y - A h$ (so $dif z = |det A| thin dif h$) and using that $g_(0, S)$ is a PDF gives
    $
      integral_(RR^n) p_n (y, h) thin dif h
        = 1 / (|det A|) integral_(RR^n) g_(0, S)(z) thin dif z
        = 1 / (|det A|).
    $

  + Let $I_G := integral_(RR^n) norm(z) thin g_(0, S)(z) thin dif z < oo$ denote the finite first moment of the centered Gaussian PDF $g_(0, S)$ (by Fernique's theorem; see @app:preliminaries). With the same substitution $z = y - A h$, we have $h = A^(-1)(y - z)$ and hence $norm(h) <= norm(A^(-1))_("op") (norm(y) + norm(z))$. For every $y in overline(B)(0, r)$,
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

With @lem:invertible-bounds in hand, verifying the hypotheses of @lem:unified-balls immediately yields the second locally uniform convergence theorem.

#theorem[Locally uniform convergence under uniform prior convergence for invertible $A$][
  Let $n in NN$, let $S in RR^(n times n)$ be symmetric positive definite, and let $A in RR^(n times n)$ be invertible. Let $f : RR^n -> RR$ and $f^((K)) : RR^n -> RR$ ($K in NN$) be continuous PDFs (with no moment assumption on $f$ or $f^((K))$) such that $f^((K)) -> f$ uniformly on $RR^n$:
  $
    lim_(K -> oo) epsilon_K = 0, #h(1.5em) "where" #h(1.5em) epsilon_K := sup_(h in RR^n) |f(h) - f^((K))(h)|.
  $
  Then $hat(h)^((K))$ converges locally uniformly to $hat(h)$ on $RR^m$: for every radius $r > 0$,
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

= $L^q$ Convergence and Asymptotic MSE Optimality <sec:lq-mse>

In @sec:loc-unif, we established locally uniform convergence $hat(h)^((K)) -> hat(h)$ on every closed ball $overline(B)(0, r) subset.eq RR^m$ under weighted $L^1$ prior convergence (@thm:cme-uniform-balls-R), which in particular implies pointwise convergence on $RR^m$. To upgrade pointwise convergence to global $L^q$ convergence—and ultimately to asymptotic MSE optimality—via the dominated convergence theorem, we need a uniform integrable dominating bound on the estimator error. On the observable subspace $(ker A)^perp$, this leads to the following master theorem.

#theorem[$L^q$ convergence of the projected CME][
  Let $m, n in NN$, let $S in RR^(m times m)$ be symmetric positive definite, let $A in RR^(m times n)$ be an arbitrary matrix with observable projection $Pi : RR^n -> RR^n$ onto $(ker A)^perp$ (@def:proj-clip), and let $q in NN$ with $q >= 1$. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment and finite $q$-th moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$ and $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ such that
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0.
  $
  Then, with no moment assumptions on $f^((K))$,
  $
    lim_(K -> oo) EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
  $
] <thm:cme-obs-Lpow-R>

We defer the proof of @thm:cme-obs-Lpow-R to @sec:lq-proof-cor, after establishing the needed properties of the observable projection $Pi$ and the observation moments in @sec:obs-proj-moments and the uniform linear growth bound on $Pi hat(h)^((K))$ in @sec:linear-growth. In @sec:lq-proof-cor, we also deduce $L^q$ convergence of predicted observations $A hat(h)^((K))(Y)$ for arbitrary $A$ and full-vector $L^q$ convergence of $hat(h)^((K))(Y)$ itself (without $Pi$ or $A$) for injective $A$. In @sec:mse-opt we establish asymptotic MSE optimality for injective $A$.

== Observable Projection and Observation Moments <sec:obs-proj-moments>

We first collect the basic geometric properties of the orthogonal projection $Pi : RR^n -> RR^n$ onto $(ker A)^perp$ and afterwards show that a finite $q$-th prior moment transfers to a finite $q$-th observation moment.

#lemma[Properties of the orthogonal projection $Pi$][
  Let $A in RR^(m times n)$ and let $Pi : RR^n -> RR^n$ be the orthogonal projection onto $(ker A)^perp$.
  + *(Kernel invariance)* For every $h in RR^n$, $A(Pi h) = A h$.
  + *(Injective case)* If $A$ is injective, then $Pi h = h$ for every $h in RR^n$.
  + *(Non-expansiveness)* For every $h in RR^n$, $norm(Pi h) <= norm(h)$.
  + *(Coercivity on $(ker A)^perp$)* There exists $sigma_(min) > 0$ such that
    $
      sigma_(min) thin norm(Pi h) <= norm(A h) #h(1.5em) forall h in RR^n.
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

  + Let $U := (ker A)^perp subset.eq RR^n$. If $U = {0}$, then $Pi h = 0$ for every $h in RR^n$, so the claim holds trivially with $sigma_(min) = 1$.

    Otherwise, $U != {0}$, so the unit sphere $S_U := {u in U : norm(u) = 1}$ is nonempty and compact. Since $u |-> norm(A u)$ is continuous, the extreme value theorem implies that it attains its minimum on $S_U$ at some $u_0 in S_U$. Set $sigma_(min) := norm(A u_0)$. Notice that $sigma_(min) > 0$: if $A u_0 = 0$, then $u_0 in ker A inter (ker A)^perp = {0}$, contradicting $norm(u_0) = 1$.

    Now fix any $h in RR^n$. If $Pi h = 0$, then $sigma_(min) thin norm(Pi h) = 0 <= norm(A h)$. If $Pi h != 0$, then $u := (Pi h) / norm(Pi h)$ lies in $S_U$. By minimality of $u_0$ and part 1 ($A(Pi h) = A h$),
    $
      sigma_(min) <= norm(A u) = norm(A(Pi h)) / norm(Pi h) = norm(A h) / norm(Pi h),
    $
    and multiplying both sides by $norm(Pi h)$ yields $sigma_(min) thin norm(Pi h) <= norm(A h)$.
]

#lemma[Finite moments of the observation][
  Let $f : RR^n -> RR$ be a measurable PDF, and let $q in NN$ with $q >= 1$. If $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$, then
  $
    EE[norm(Y)^q] = integral_(RR^m) norm(y)^q thin f_y (y) thin dif y < oo.
  $
] <lem:obs-law-moment>

#proof[
  By Fernique's theorem (@app:preliminaries), the centered Gaussian $q$-th moment $M_q := integral_(RR^m) norm(z)^q thin g_(0, S)(z) thin dif z$ is finite. Applying Tonelli's theorem (@app:preliminaries) and the translation substitution $z = y - A h$ (so $y = z + A h$) gives
  $
    EE[norm(Y)^q]
      &= integral_(RR^m) norm(y)^q thin f_y (y) thin dif y
      = integral_(RR^n) f(h) (integral_(RR^m) norm(z + A h)^q thin g_(0, S)(z) thin dif z) dif h.
  $
  Using the triangle inequality, the operator-norm bound $norm(A h) <= norm(A)_("op") norm(h)$, and the elementary power inequality $(a + b)^q <= 2^q (a^q + b^q)$ (@app:preliminaries), we obtain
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

== Uniform Linear Growth of the Projected CME <sec:linear-growth>

The key analytical ingredient for applying the dominated convergence theorem in the proof of @thm:cme-obs-Lpow-R is a linear growth bound $norm(Pi hat(h)_g (y)) <= kappa thin norm(y) + C$ whose constants depend only on $A$, $S$, and a single ball containing a fixed fraction of the prior's mass. Remarkably, this bound requires no moment assumptions on $g$. To obtain such a ball for the true prior $f$, we first note that every PDF concentrates at least half of its mass on some closed ball $overline(B)(0, R)$ (@lem:ball-mass).

#lemma[Concentration of a PDF on a closed ball][
  Let $f : RR^n -> RR$ be a measurable PDF. Then there exists $R > 0$ such that
  $
    integral_(overline(B)(0, R)) f(h) thin dif h >= 1 / 2.
  $
] <lem:ball-mass>

#proof[
  For each integer $k >= 1$, define $F_k (h) := f(h) thin bold(1)_(overline(B)(0, k))(h)$. Each $F_k$ is measurable, and since $f >= 0$, we have $0 <= F_k (h) <= f(h)$ for all $k >= 1$ and all $h in RR^n$, with $f in L^1 (RR^n)$. Moreover, every $h in RR^n$ lies in $overline(B)(0, k)$ once $k >= norm(h)$, so $lim_(k -> oo) F_k (h) = f(h)$ pointwise on $RR^n$.

  By the dominated convergence theorem (@app:preliminaries),
  $
    lim_(k -> oo) integral_(overline(B)(0, k)) f(h) thin dif h
      = lim_(k -> oo) integral_(RR^n) F_k (h) thin dif h
      = integral_(RR^n) f(h) thin dif h
      = 1.
  $
  In particular, there exists an integer $k >= 1$ such that $integral_(overline(B)(0, k)) f(h) thin dif h >= 1 slash 2$; setting $R := k > 0$ proves the claim.
]

#lemma[Uniform linear growth bound from ball mass][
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
  Let $sigma_(min) > 0$ be the constant from part 4 of @lem:obs-proj-properties, so $sigma_(min) thin norm(Pi h) <= norm(A h)$ for all $h in RR^n$. Since $S^(-1)$ is symmetric and positive definite, its smallest and largest eigenvalues satisfy $0 < alpha <= beta$ and
  $
    alpha thin norm(v)^2 <= v^top S^(-1) v <= beta thin norm(v)^2 #h(1.5em) forall v in RR^m.
  $
  Define the positive constants (depending only on $A$, $S$, and $R$)
  $
    kappa := (4 sqrt(beta)) / (sigma_(min) sqrt(alpha)),
    #h(1.5em)
    c := (alpha sigma_(min)^2) / 4,
    #h(1.5em)
    C_("tail") := 2 / sqrt(c),
    #h(1.5em)
    C := kappa thin norm(A)_("op") R + C_("tail").
  $
  Note that $alpha <= beta$ implies $kappa >= 4 slash sigma_(min)$.

  Fix any measurable PDF $g : RR^n -> RR$ with $integral_(overline(B)(0, R)) g(h) thin dif h >= 1 slash 4$, and fix any $y in RR^m$. Set
  $
    M := kappa (norm(y) + norm(A)_("op") R) >= 0,
  $
  so that $M + C_("tail") = kappa thin norm(y) + C$, and write $f_(y, g)(y) := integral_(RR^n) p_n (y, h) thin g(h) thin dif h$.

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

  Suppose now that $norm(Pi h) > M$. Because $kappa >= 4 slash sigma_(min)$, we have
  $
    norm(y) <= norm(y) + norm(A)_("op") R = M / kappa < norm(Pi h) / kappa <= sigma_(min) / 4 thin norm(Pi h).
  $
  By the reverse triangle inequality and part 4 of @lem:obs-proj-properties,
  $
    norm(y - A h) >= norm(A h) - norm(y) >= sigma_(min) thin norm(Pi h) - sigma_(min) / 4 thin norm(Pi h) = (3 sigma_(min)) / 4 thin norm(Pi h),
  $
  and hence
  $
    (y - A h)^top S^(-1) (y - A h) >= alpha thin norm(y - A h)^2 >= 9 / 16 thin alpha sigma_(min)^2 thin norm(Pi h)^2.
  $
  On the other hand, from $norm(y) + norm(A)_("op") R < norm(Pi h) slash kappa$ and the definition of $kappa$,
  $
    beta (norm(y) + norm(A)_("op") R)^2
      <= beta / kappa^2 thin norm(Pi h)^2
      = 1 / 16 thin alpha sigma_(min)^2 thin norm(Pi h)^2.
  $
  Combining these two inequalities with @eq:den-lb, the normalization constant $c_0$ cancels and we obtain
  $
    (p_n (y, h)) / (f_(y, g)(y))
      &<= 4 thin exp(- 1/2 ((y - A h)^top S^(-1) (y - A h) - beta (norm(y) + norm(A)_("op") R)^2)) \
      &<= 4 thin exp(- 1/2 (9/16 - 1/16) alpha sigma_(min)^2 thin norm(Pi h)^2)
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

Once $f$ places mass at least $1 slash 2$ on some ball $overline(B)(0, R)$ (@lem:ball-mass), every approximating prior $f^((K))$ sufficiently close to $f$ in $L^1_w$ still places mass at least $1 slash 4$ on that same ball. Applying @lem:linear-bound-ball therefore yields a single linear growth bound that holds for $Pi hat(h)$ and for $Pi hat(h)^((K))$ for all sufficiently large $K$.

#lemma[Uniform linear growth bound for the prior sequence][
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

== Proof of the Main Theorem and Corollaries <sec:lq-proof-cor>

We now prove @thm:cme-obs-Lpow-R by combining the locally uniform convergence from @thm:cme-uniform-balls-R with the uniform linear growth bound from @lem:linear-bound-seq and the observation moment bound from @lem:obs-law-moment.

#proof[
  Since $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$, there exists $K_("mom") in NN$ such that $norm(f - f^((K)))_(L^1_w) < oo$ for all $K >= K_("mom")$. Because $f$ has finite first moment and
  $
    norm(h) thin f^((K))(h) <= (1 + norm(h)) thin |f(h) - f^((K))(h)| + norm(h) thin f(h),
  $
  every $f^((K))$ with $K >= K_("mom")$ also has finite first moment (as in the proof of @lem:cme-decomp). Consequently, for all $K >= K_("mom")$ and all $y in RR^m$, both $hat(h)(y)$ and $hat(h)^((K))(y)$ are well-defined. Moreover, both are continuous (hence measurable) in $y$ by continuity under the integral sign (@app:preliminaries), since $y |-> p_n (y, h) thin f(h) thin h$ is dominated by $c_0 thin norm(h) thin f(h) in L^1 (RR^n)$ and $f_y$ is continuous and strictly positive by @lem:fy-properties (and similarly for $f^((K))$).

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

  We verify the hypotheses of the dominated convergence theorem (@app:preliminaries) for the sequence $(F_K thin f_y)_(K >= K_1)$:
  - *Measurability:* For each $K >= K_1$, the function $y |-> F_K (y) thin f_y (y)$ is continuous, hence measurable, on $RR^m$ (since $hat(h)^((K))$, $hat(h)$, $Pi$, and $f_y$ are all continuous).
  - *Integrable domination:* For every $K >= K_1$ and every $y in RR^m$, linearity of $Pi$ and the triangle inequality give
    $
      norm(Pi (hat(h)^((K))(y) - hat(h)(y)))
        <= norm(Pi hat(h)^((K))(y)) + norm(Pi hat(h)(y))
        <= 2 kappa thin norm(y) + 2 C.
    $
    Raising both sides to the $q$-th power and applying the elementary power inequality $(a + b)^q <= 2^q (a^q + b^q)$ (@app:preliminaries) yields
    $
      0 <= F_K (y) <= (2 kappa thin norm(y) + 2 C)^q <= 2^q ((2 kappa)^q thin norm(y)^q + (2 C)^q) = B(y),
    $
    and hence $0 <= F_K (y) thin f_y (y) <= B(y) thin f_y (y)$. By part 5 of @lem:fy-properties and @lem:obs-law-moment, $f_y$ is a PDF on $RR^m$ and $EE[norm(Y)^q] < oo$, so
    $
      integral_(RR^m) B(y) thin f_y (y) thin dif y
        = EE[B(Y)]
        = 2^q ((2 kappa)^q thin EE[norm(Y)^q] + (2 C)^q) < oo.
    $
  - *Pointwise convergence:* Fix any $y in RR^m$. Applying @thm:cme-uniform-balls-R on the closed ball $overline(B)(0, norm(y) + 1)$ gives $lim_(K -> oo) norm(hat(h)^((K))(y) - hat(h)(y)) = 0$. By part 3 of @lem:obs-proj-properties ($norm(Pi v) <= norm(v)$),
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

From @thm:cme-obs-Lpow-R, we obtain two immediate consequences that highlight the distinction between arbitrary and injective observation matrices $A in RR^(m times n)$.

First, applying the observation matrix $A$ to the estimates gives the *predicted observations* $A hat(h)(Y)$ and $A hat(h)^((K))(Y)$. Because $A v = A(Pi v)$ depends only on the observable component $Pi v$ (part 1 of @lem:obs-proj-properties), @thm:cme-obs-Lpow-R immediately implies their $L^q$ convergence for arbitrary $A$.

#corollary[$L^q$ convergence of predicted observations][
  Under the assumptions of @thm:cme-obs-Lpow-R (for an arbitrary matrix $A in RR^(m times n)$ and any integer $q >= 1$),
  $
    lim_(K -> oo) EE[norm(A (hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
  $
] <cor:cme-obs-Lq>

#proof[
  By part 1 of @lem:obs-proj-properties, every $v in RR^n$ satisfies $A v = A(Pi v)$, and hence
  $
    norm(A v)^q = norm(A(Pi v))^q <= norm(A)_("op")^q thin norm(Pi v)^q.
  $
  For every sufficiently large $K$ (so that $hat(h)^((K))$ is well-defined and continuous and the expectation below is finite, as shown in the proof of @thm:cme-obs-Lpow-R), applying this inequality to $v = hat(h)^((K))(y) - hat(h)(y)$ and integrating against $f_y (y) thin dif y$ gives
  $
    0 <= EE[norm(A (hat(h)^((K))(Y) - hat(h)(Y)))^q]
      <= norm(A)_("op")^q thin EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q].
  $
  By @thm:cme-obs-Lpow-R, the right-hand side converges to $0$ as $K -> oo$. The squeeze theorem yields the claim.
]

When $A$ is injective, $Pi$ reduces to the identity map (part 2 of @lem:obs-proj-properties), so $A$ is no longer needed inside the error norm and we obtain full-vector $L^q$ convergence.

#corollary[Full-vector $L^q$ convergence of the CME for injective $A$][
  Under the assumptions of @thm:cme-obs-Lpow-R (for any integer $q >= 1$), if $A in RR^(m times n)$ is injective, then
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^q] = 0.
  $
] <cor:cme-Lq-injective>

#proof[
  Because $A$ is injective, part 2 of @lem:obs-proj-properties gives $Pi v = v$ for every $v in RR^n$. Substituting $Pi = I$ directly into @thm:cme-obs-Lpow-R yields the claim.
]

In practice, the most important instances of @thm:cme-obs-Lpow-R, @cor:cme-obs-Lq, and @cor:cme-Lq-injective are $q = 1$ ($L^1$ convergence, requiring only a finite first moment of $f$) and $q = 2$ ($L^2$ convergence, which we use next in @sec:mse-opt to establish asymptotic MSE optimality).

== Asymptotic MSE Optimality <sec:mse-opt>

To convert $L^2$ convergence of the estimator into convergence of the mean squared error, we recall the standard excess MSE (Pythagorean) identity for the #cme.

#lemma[Excess MSE identity][
  Let $f : RR^n -> RR$ be a measurable PDF with finite first and second moments ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$ and $integral_(RR^n) norm(h)^2 thin f(h) thin dif h < oo$), and let $g : RR^m -> RR^n$ be a measurable estimator satisfying $EE[norm(g(Y))^2] < oo$. Then $EE[norm(hat(h)(Y))^2] < oo$ and
  $
    EE[norm(g(Y) - H)^2] - EE[norm(hat(h)(Y) - H)^2] = EE[norm(g(Y) - hat(h)(Y))^2].
  $
] <lem:excess-mse>

#proof[
  This is the standard orthogonal projection (Pythagorean) property of conditional expectation in $L^2$: since $hat(h)(Y) = EE[H mid(|) Y]$ is the $L^2$-orthogonal projection of $H$ onto the subspace of square-integrable $Y$-measurable estimators, we have $EE[norm(hat(h)(Y))^2] <= EE[norm(H)^2] < oo$ and $EE[chevron.l g(Y) - hat(h)(Y), thin H - hat(h)(Y) chevron.r] = 0$, from which the identity follows immediately.
]

Combining @lem:excess-mse with the full-vector $L^2$ convergence from @cor:cme-Lq-injective immediately shows that the approximating estimators $hat(h)^((K))$ achieve the optimal MSE in the limit.

#corollary[Asymptotic MSE optimality for injective $A$][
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
  By @cor:cme-Lq-injective with $q = 2$, the right-hand side converges to $0$ as $K -> oo$. Hence
  $
    lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
  $
]

= Full-Vector Convergence for Arbitrary $A$ via Radial Clipping <sec:clipped>

In @sec:lq-mse, we showed that for an arbitrary observation matrix $A in RR^(m times n)$, weighted $L^1$ prior convergence yields $L^q$ convergence on the observable subspace $(ker A)^perp$, while full-vector $L^q$ convergence and asymptotic MSE optimality require $A$ to be injective. When $ker A != {0}$, full-vector $L^q$ and MSE convergence fail in general because the unobservable component of $hat(h)^((K))(y)$ is not controlled uniformly in $y$.

However, when the true prior $f$ is supported in a closed ball $overline(B)(0, R)$ ($R >= 0$), applying the radial clipping map $op("clip")_R : RR^n -> RR^n$ from @def:proj-clip to the approximating estimators restores all full-vector convergence guarantees for *arbitrary* rectangular matrices $A in RR^(m times n)$—without imposing any compact-support or moment assumptions on the approximating priors $f^((K))$ (in particular, $f^((K))$ may be #gmm PDFs, which are strictly positive everywhere on $RR^n$). This is summarized in the following theorem.

#theorem[Full-vector convergence of the radially clipped CME][
  Let $m, n in NN$, let $S in RR^(m times m)$ be symmetric positive definite, let $A in RR^(m times n)$ be an arbitrary matrix, and let $R >= 0$. Let $f : RR^n -> RR$ be a measurable PDF vanishing outside $overline(B)(0, R)$ (i.e., $f(h) = 0$ whenever $norm(h) > R$), and let $(f^((K)))_(K in NN)$ be a sequence of measurable PDFs on $RR^n$ such that
  $
    lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0.
  $
  Then, with no compact-support or moment assumptions on $f^((K))$:
  + *(Locally uniform convergence)* For every radius $r > 0$,
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y)) = 0.
    $
  + *(Full-vector $L^q$ convergence)* For every integer $q >= 1$,
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^q] = 0.
    $
  + *(Asymptotic MSE optimality)*
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
    $
] <thm:clipped-cme-main>

We defer the proof of @thm:clipped-cme-main to @sec:clipped-proof, after establishing the basic geometric properties of $op("clip")_R$ and the resulting uniform bound on the true #cme $hat(h)$ in @sec:clipped-lemmas.

== Properties of Radial Clipping and Bounded-Support Priors <sec:clipped-lemmas>

Recall from @def:proj-clip that $op("clip")_R (x)$ leaves vectors inside $overline(B)(0, R)$ unchanged and rescales vectors outside $overline(B)(0, R)$ radially onto the sphere of radius $R$. The next lemma records the three properties of $op("clip")_R$ needed in our proof: uniform boundedness by $R$, non-expansiveness toward any point in $overline(B)(0, R)$, and continuity.

#lemma[Properties of radial clipping][
  Let $R >= 0$.
  + For every $x in RR^n$, $norm(op("clip")_R (x)) <= R$, and $op("clip")_R (x) = x$ whenever $norm(x) <= R$.
  + For every $x in RR^n$ and every $v in overline(B)(0, R)$,
    $
      norm(op("clip")_R (x) - v) <= norm(x - v).
    $
  + The map $op("clip")_R : RR^n -> RR^n$ is continuous.
] <lem:ball-clip-properties>

#proof[
  + If $norm(x) <= R$, then $op("clip")_R (x) = x$ and the bound holds trivially. If $norm(x) > R$, then $norm(op("clip")_R (x)) = (R slash norm(x)) thin norm(x) = R$.
  + If $norm(x) <= R$, then $op("clip")_R (x) = x$ and equality holds. Otherwise $norm(x) > R >= 0$; set $t := R slash norm(x) in [0, 1)$, so $t thin norm(x) = R$. By the Cauchy–Schwarz inequality and $norm(v) <= R$, we have $chevron.l x, v chevron.r <= norm(x) thin norm(v) <= R thin norm(x)$. Expanding the squared norms gives
    $
      norm(x - v)^2 - norm(t x - v)^2
        &= (1 - t^2) norm(x)^2 - 2(1 - t) chevron.l x, v chevron.r \
        &= (1 - t) ((1 + t) norm(x)^2 - 2 chevron.l x, v chevron.r) \
        &= (1 - t) (norm(x)^2 + R thin norm(x) - 2 chevron.l x, v chevron.r) \
        &>= (1 - t) (norm(x)^2 - R thin norm(x))
        = (1 - t) norm(x) (norm(x) - R) >= 0.
    $
    Taking square roots yields $norm(op("clip")_R (x) - v) <= norm(x - v)$.
  + If $R = 0$, then $op("clip")_0 equiv 0$ is constant and hence continuous. If $R > 0$, consider the two open sets ${x in RR^n : norm(x) < R}$ and ${x in RR^n : x != 0}$, which cover $RR^n$. On ${norm(x) < R}$, we have $op("clip")_R (x) = x$, which is continuous. On ${x != 0}$, we have $norm(x) > 0$, so $x |-> R slash norm(x)$ is continuous; since the pointwise minimum of two continuous functions is continuous, $op("clip")_R (x) = min {1, R slash norm(x)} thin x$ is also continuous on ${x != 0}$. Thus $op("clip")_R$ is continuous on all of $RR^n$.
]

To apply part 2 of @lem:ball-clip-properties with $v = hat(h)(y)$, we next verify that any prior supported in $overline(B)(0, R)$ has finite moments of all orders and induces a #cme that stays inside $overline(B)(0, R)$ for every observation $y in RR^m$.

#lemma[Moments and CME bound for bounded-support priors][
  Let $R >= 0$ and let $f : RR^n -> RR$ be a measurable PDF such that $f(h) = 0$ for all $h in RR^n$ with $norm(h) > R$.
  + For every $q in NN$, $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$.
  + For every $y in RR^m$, $norm(hat(h)(y)) <= R$.
] <lem:bounded-support-cme>

#proof[
  + Since $f >= 0$ vanishes outside $overline(B)(0, R)$, we have $0 <= norm(h)^q thin f(h) <= R^q thin f(h)$ for all $h in RR^n$. As $f$ is a PDF, $integral_(RR^n) norm(h)^q thin f(h) thin dif h <= R^q < oo$.
  + Fix $y in RR^m$. By part 3 of @lem:fy-properties, $f_y (y) > 0$. Writing $w_y (h) := (p_n (y, h) thin f(h)) / (f_y (y))$ for the posterior PDF (so $w_y >= 0$, $integral_(RR^n) w_y (h) thin dif h = 1$, and $w_y (h) = 0$ whenever $norm(h) > R$), the triangle inequality for integrals gives
    $
      norm(hat(h)(y))
        <= integral_(RR^n) w_y (h) thin norm(h) thin dif h
        <= R integral_(RR^n) w_y (h) thin dif h
        = R.
    $
]

== Proof of the Main Theorem <sec:clipped-proof>

We now combine @lem:ball-clip-properties and @lem:bounded-support-cme with @thm:cme-uniform-balls-R, the dominated convergence theorem, and @lem:excess-mse to prove @thm:clipped-cme-main.

#proof[
  By part 1 of @lem:bounded-support-cme, $f$ has finite moments of all orders (in particular, finite first and second moments), and by part 2 of @lem:bounded-support-cme, $norm(hat(h)(y)) <= R$ for every $y in RR^m$.

  As in the proof of @thm:cme-obs-Lpow-R, since $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$ and $f$ has finite first moment, there exists $K_("mom") in NN$ such that every $f^((K))$ with $K >= K_("mom")$ has finite first moment; consequently, for all $K >= K_("mom")$, both $hat(h)$ and $hat(h)^((K))$ are well-defined and continuous on $RR^m$.

  + *Locally uniform convergence:* Fix any $r > 0$. Since $norm(hat(h)(y)) <= R$ for all $y in RR^m$, part 2 of @lem:ball-clip-properties gives, for every $K >= K_("mom")$ and every $y in RR^m$,
    $
      norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y)) <= norm(hat(h)^((K))(y) - hat(h)(y)).
    $
    Taking the supremum over $y in overline(B)(0, r)$ and applying @thm:cme-uniform-balls-R yields
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y)) = 0.
    $

  + *Full-vector $L^q$ convergence:* Fix any integer $q >= 1$, and for each $K >= K_("mom")$ and $y in RR^m$ set
    $
      G_K (y) := norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y))^q.
    $
    Since $op("clip")_R$ is continuous (part 3 of @lem:ball-clip-properties) and $hat(h)^((K))$, $hat(h)$, and $f_y$ are continuous (by @lem:fy-properties), each function $y |-> G_K (y) thin f_y (y)$ is continuous, hence measurable, on $RR^m$. By part 1 of @lem:ball-clip-properties and part 2 of @lem:bounded-support-cme, every $y in RR^m$ satisfies
    $
      0 <= norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y))
        <= norm(op("clip")_R (hat(h)^((K))(y))) + norm(hat(h)(y))
        <= 2 R,
    $
    and hence $0 <= G_K (y) thin f_y (y) <= (2 R)^q thin f_y (y)$. Because $f_y$ is a PDF on $RR^m$ (part 5 of @lem:fy-properties), the dominating function $(2 R)^q thin f_y$ is integrable on $RR^m$. Moreover, for every fixed $y in RR^m$, part 1 applied on the closed ball $overline(B)(0, norm(y) + 1)$ implies $lim_(K -> oo) G_K (y) thin f_y (y) = 0$. The dominated convergence theorem (@app:preliminaries) therefore yields
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^q]
        = lim_(K -> oo) integral_(RR^m) G_K (y) thin f_y (y) thin dif y
        = 0.
    $

  + *Asymptotic MSE optimality:* For every $K >= K_("mom")$, the clipped estimator $g_K := op("clip")_R compose hat(h)^((K))$ is continuous (hence measurable) on $RR^m$ and satisfies $norm(g_K (y)) <= R$ for all $y in RR^m$ by part 1 of @lem:ball-clip-properties; thus $EE[norm(g_K (Y))^2] <= R^2 < oo$. Applying @lem:excess-mse to $g_K$ gives
    $
      EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] - EE[norm(hat(h)(Y) - H)^2]
        = EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^2].
    $
    By part 2 with $q = 2$, the right-hand side converges to $0$ as $K -> oo$, which proves part 3.
]

= End-to-End GMM–CME Universality Corollaries <sec:end-to-end>

We now bring together the universal #gmm approximation theorem of @sec:gmm and the #cme convergence results of @sec:loc-unif–@sec:clipped. Because @thm:gmm-density-weighted-L1 produces a single sequence of #gmm PDFs $(f^((K)))_(K in NN)$ converging to $f$ in $L^1_w (RR^n)$, the corresponding closed-form #gmm #cme;s $hat(h)^((K))$ simultaneously inherit all convergence guarantees established in @sec:loc-unif–@sec:clipped.

#corollary[End-to-end GMM–CME universality for general priors][
  Let $m, n in NN$, let $S in RR^(m times m)$ and $Sigma_0 in RR^(n times n)$ be symmetric positive definite, and let $A in RR^(m times n)$ be an arbitrary matrix. Let $f : RR^n -> RR$ be a measurable PDF with finite first moment ($integral_(RR^n) norm(h) thin f(h) thin dif h < oo$). Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ on $RR^n$ (whose component covariances are positive scalar multiples of $Sigma_0$) such that:
  + *(Locally uniform convergence)* For every radius $r > 0$,
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(hat(h)^((K))(y) - hat(h)(y)) = 0.
    $
  + *(Predicted-observation $L^q$ convergence)* For every integer $q >= 1$ such that $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$,
    $
      lim_(K -> oo) EE[norm(A (hat(h)^((K))(Y) - hat(h)(Y)))^q] = 0.
    $
  + *(Full-vector $L^q$ and MSE convergence for injective $A$)* If $A$ is injective, then for every integer $q >= 1$ with $integral_(RR^n) norm(h)^q thin f(h) thin dif h < oo$,
    $
      lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - hat(h)(Y))^q] = 0,
    $
    and whenever $integral_(RR^n) norm(h)^2 thin f(h) thin dif h < oo$,
    $
      lim_(K -> oo) EE[norm(hat(h)^((K))(Y) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
    $
] <cor:gmm-cme-general>

#proof[
  By @thm:gmm-density-weighted-L1, there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ on $RR^n$ with component covariances proportional to $Sigma_0$ such that $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$. Part 1 then follows directly from @thm:cme-uniform-balls-R, part 2 follows from @cor:cme-obs-Lq, and part 3 follows from @cor:cme-Lq-injective and @cor:cme-mse-injective.
]

When the true prior $f$ has bounded support, combining @thm:gmm-density-weighted-L1 with @thm:clipped-cme-main yields radially clipped #gmm #cme;s with full-vector convergence for arbitrary rectangular matrices $A in RR^(m times n)$.

#corollary[End-to-end GMM–CME universality for bounded-support priors][
  Let $m, n in NN$, let $S in RR^(m times m)$ and $Sigma_0 in RR^(n times n)$ be symmetric positive definite, let $A in RR^(m times n)$ be an arbitrary matrix, and let $R >= 0$. Let $f : RR^n -> RR$ be a measurable PDF vanishing outside $overline(B)(0, R)$. Then there exists a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ on $RR^n$ (whose component covariances are positive scalar multiples of $Sigma_0$) such that the radially clipped #gmm #cme;s $op("clip")_R compose hat(h)^((K))$ satisfy:
  + *(Locally uniform convergence)* For every radius $r > 0$,
    $
      lim_(K -> oo) sup_(y in overline(B)(0, r)) norm(op("clip")_R (hat(h)^((K))(y)) - hat(h)(y)) = 0.
    $
  + *(Full-vector $L^q$ convergence)* For every integer $q >= 1$,
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - hat(h)(Y))^q] = 0.
    $
  + *(Asymptotic MSE optimality)*
    $
      lim_(K -> oo) EE[norm(op("clip")_R (hat(h)^((K))(Y)) - H)^2] = EE[norm(hat(h)(Y) - H)^2].
    $
] <cor:gmm-cme-clipped>

#proof[
  By part 1 of @lem:bounded-support-cme, $f$ has finite first moment. Applying @thm:gmm-density-weighted-L1 yields a sequence of #gmm PDFs $(f^((K)))_(K in NN)$ on $RR^n$ with component covariances proportional to $Sigma_0$ such that $lim_(K -> oo) norm(f - f^((K)))_(L^1_w) = 0$. All three claims now follow immediately from @thm:clipped-cme-main.
]

= Conclusion and Future Work

We have established a unified theoretical framework for #gmm;-based approximation of the #cme in linear Gaussian inverse problems $Y = A H + N$. The weighted $L^1$ norm $norm(dot)_(L^1_w)$ serves as the central link: in @sec:gmm, we proved that every measurable PDF with finite first moment can be approximated arbitrarily closely in $L^1_w (RR^n)$ by #gmm PDFs; in @sec:loc-unif–@sec:clipped, we showed that weighted $L^1$ prior convergence implies locally uniform #cme convergence on every closed ball for arbitrary $A in RR^(m times n)$, $L^q$ convergence on the observable subspace $(ker A)^perp$ and for predicted observations $A hat(h)^((K))(Y)$, full-vector $L^q$ convergence and asymptotic MSE optimality for injective $A$, and—for bounded-support priors—full-vector locally uniform, $L^q$, and MSE convergence for arbitrary $A$ via radial clipping. Combined in @sec:end-to-end, these results show that closed-form #gmm #cme;s are universally consistent across all of these convergence modes.

Two natural directions for future work emerge directly from our analysis:

- *Quantitative convergence rates:* Under moment assumptions alone, no universal convergence rate in the number of #gmm components $M$ can hold, since both the truncation tail and the weighted translation modulus $G_f (u)$ in @sec:gmm can decay arbitrarily slowly. It is therefore natural to separate quantitative rates into two layers. First, obtaining explicit prior-approximation rates for $norm(f - f^((K)))_(L^1_w)$ in terms of $M$ requires additional tail-decay and regularity assumptions on $f$. Second, for the stability of the #cme in terms of $epsilon_K := norm(f - f^((K)))_(L^1_w)$, the two-term decomposition in @lem:unified-balls already yields a linear $O(epsilon_K)$ bound on every fixed ball $overline(B)(0, r)$, whereas upgrading this to sharp global $L^q$ or MSE rates requires either balancing the ball radius against the observation tail or developing a direct global stability argument.

- *Generalizing the noise and observation model:* Inspecting which properties of the Gaussian likelihood $p_n (y, h) = g_(0, S)(y - A h)$ are used in our proofs suggests three tiers of generalization. First, replacing Gaussian noise by a #gmm noise distribution preserves closed-form #cme;s and all analytical properties used in @sec:loc-unif–@sec:clipped, opening the door to approximating both the prior and the noise density by #gmm;s. Second, for general additive non-Gaussian noise $Y = A H + N$ with density $rho$, our locally uniform and clipped-#cme proofs require only that $rho$ be continuous, strictly positive, and uniformly bounded (covering even heavy-tailed noise without moment assumptions), while the unclipped $L^q$ and MSE results extend naturally to finite-moment, exponential-tail densities (such as generalized Gaussian or Laplace noise) via a tail-ratio bound analogous to @lem:linear-bound-ball. Third, for general likelihoods $p(y mid(|) h)$—including nonlinear forward models $Y = Phi(H) + N$ and heteroscedastic noise (signal-dependent noise covariance)—the locally uniform and clipped-#cme results carry over whenever $p(y mid(|) h)$ is continuous in $y$, measurable in $h$, strictly positive, and uniformly bounded, whereas extending unclipped $L^q$ convergence would require replacing linear coercivity (@lem:obs-proj-properties) by a nonlinear coercivity condition on $Phi$.

#counter(heading).update(0)
#set heading(numbering: "A.")

= Analytical Preliminaries <app:preliminaries>

For completeness and ease of reference, we collect here the standard measure-theoretic and analytical results invoked in our proofs.

- *Elementary power inequality:* For all $a, b >= 0$ and every $q in NN$,
  $
    (a + b)^q <= 2^q (a^q + b^q).
  $
  Indeed, $a + b <= 2 max {a, b}$, so $(a + b)^q <= 2^q (max {a, b})^q = 2^q max {a^q, b^q} <= 2^q (a^q + b^q)$.

- *Dominated convergence theorem* @folland1999: Let $(F_k)_(k in NN)$ be a sequence of measurable functions $F_k : RR^d -> RR^p$ (or $RR$) that converges pointwise almost everywhere to a measurable function $F$. If there exists an integrable function $B : RR^d -> [0, oo)$ such that $norm(F_k (x)) <= B(x)$ for all $k in NN$ and almost every $x in RR^d$, then each $F_k$ and $F$ are integrable and
  $
    lim_(k -> oo) integral_(RR^d) F_k (x) thin dif x = integral_(RR^d) F(x) thin dif x.
  $
  The same conclusion holds when the family $(F_t)$ depends on a continuous parameter (such as $R -> oo$ or $sigma -> 0^+$): if $F_t -> F$ pointwise almost everywhere and $norm(F_t (x)) <= B(x)$ uniformly in $t$, then $lim integral_(RR^d) F_t (x) thin dif x = integral_(RR^d) F(x) thin dif x$.

- *Continuity under the integral sign* @folland1999: Let $F : RR^m times RR^n -> RR^p$ (or $RR$) satisfy:
  + $h |-> F(y, h)$ is measurable for every $y in RR^m$;
  + $y |-> F(y, h)$ is continuous on $RR^m$ for every $h in RR^n$;
  + there exists an integrable function $B : RR^n -> [0, oo)$ such that $norm(F(y, h)) <= B(h)$ for all $y in RR^m$ and $h in RR^n$.
  Then the parametric integral
  $
    y |-> integral_(RR^n) F(y, h) thin dif h
  $
  is continuous on $RR^m$.

- *Tonelli's theorem* @folland1999: Let $F : RR^(d_1) times RR^(d_2) -> [0, oo]$ be a nonnegative measurable function on the product space $RR^(d_1) times RR^(d_2)$. Then the slice functions $x |-> integral_(RR^(d_2)) F(x, y) thin dif y$ and $y |-> integral_(RR^(d_1)) F(x, y) thin dif x$ are measurable, and the double and iterated integrals agree:
  $
    integral_(RR^(d_1) times RR^(d_2)) F(x, y) thin dif x thin dif y
      = integral_(RR^(d_1)) (integral_(RR^(d_2)) F(x, y) thin dif y) dif x
      = integral_(RR^(d_2)) (integral_(RR^(d_1)) F(x, y) thin dif x) dif y,
  $
  with all three quantities either finite and equal or all equal to $+oo$. In our proofs, Tonelli's theorem is primarily used to justify interchanging the order of integration for nonnegative integrands.

- *Fernique's theorem (finite moments of Gaussians)* @bogachev1998: Let $d in NN$ and let $Sigma in RR^(d times d)$ be symmetric positive definite. Then the centered multivariate Gaussian PDF $g_(0, Sigma)$ has finite moments of all orders:
  $
    integral_(RR^d) norm(z)^q thin g_(0, Sigma)(z) thin dif z < oo #h(1.5em) forall q in NN.
  $

#bibliography("refs.bib")
