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
  #text(size: 9pt, fill: luma(100))[with assistance from Antigravity (Gemini)]
]

= Introduction and Main Results

- *Motivation:* Linear Gaussian observation model $Y = A H + N$ with $H ~ f$ on $RR^n$, $N ~ cal(N)(0, S)$ on $RR^m$, and arbitrary $A in RR^(m times n)$. The MMSE-optimal #cme $hat(h)(y) = EE[H mid(|) Y = y]$ is intractable for general priors $f$, whereas a #gmm prior $f^((K))$ yields a closed-form #cme $hat(h)^((K))$.
- *Unifying bridge:* Weighted $L^1$ convergence $norm(f - f^((K)))_(L^1_w) -> 0$ connects universal prior approximation by #gmm;s to locally uniform, $L^q$, and MSE convergence of the induced #cme;s.
- *Summary of contributions:* Overview of the main theorems (universal weighted $L^1$ #gmm approximation, locally uniform #cme convergence in two regimes, $L^q$/MSE convergence for arbitrary and injective $A$, full-vector convergence via radial clipping, and end-to-end #gmm–#cme universality corollaries).
- *Formal verification:* Brief note that all results are machine-checked in Lean 4.

= Problem Setup and Notation

Throughout this paper, let $m, n in NN$, let $norm(dot)$ and $chevron.l dot, dot chevron.r$ denote the Euclidean norm and inner product on $RR^n$ or $RR^m$ (clear from context), and let $norm(B)_("op") := sup_(norm(u) = 1) norm(B u)$ denote the spectral (operator) norm of a matrix $B$. We denote Lebesgue measure on $RR^n$ by $lambda$, and throughout, "measurable" refers to Borel measurability.

The definitions below establish the notation used throughout the paper; each is followed by a brief note explaining its role in the subsequent sections.

- *Closed balls and boxes:* We reserve $r > 0$ for radii in observation space $RR^m$ and $R >= 0$ for radii or half-widths in signal space $RR^n$, writing
  $
    overline(B)(0, r) := {y in RR^m : norm(y) <= r},
    #h(1.5em)
    overline(B)(0, R) := {h in RR^n : norm(h) <= R}, \
    Q_R := [-R, R)^n subset.eq RR^n #h(0.5em) (R > 0).
  $

  We use $overline(B)(0, r)$ to localize #cme convergence and $overline(B)(0, R)$ and $Q_R$ to localize priors.

- *Probability densities and weighted $L^1$ space:* A *measurable PDF* on $RR^n$ is a measurable function $f : RR^n -> RR$ satisfying $f(h) >= 0$ for all $h in RR^n$ and $integral_(RR^n) f(h) thin dif h = 1$. For a measurable function $g : RR^n -> RR$, define its *weighted $L^1$ norm* by
  $
    norm(g)_(L^1_w) := integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h,
  $
  and write $g in L^1_w (RR^n)$ if $norm(g)_(L^1_w) < oo$. In particular, a measurable PDF $f$ belongs to $L^1_w (RR^n)$ if and only if it has a finite first moment, i.e., $integral_(RR^n) norm(h) thin f(h) thin dif h < oo$.

  The weighted $L^1$ norm is the central metric of this paper: it simultaneously controls probability-mass and first-moment discrepancies, bridging #gmm prior approximation (@sec:gmm) to #cme convergence (@sec:loc-unif–@sec:clipped).

- *Gaussian densities, mollifiers, and GMMs:* For $d in NN$, $mu in RR^d$, and a symmetric positive definite matrix $Sigma in RR^(d times d)$, let $g_(mu, Sigma)$ denote the $d$-dimensional multivariate Gaussian PDF
  $
    g_(mu, Sigma)(x) := ((2 pi)^(d slash 2) sqrt(det Sigma))^(-1) exp(- 1/2 (x - mu)^top Sigma^(-1) (x - mu)), #h(1.5em) x in RR^d.
  $
  Given a fixed symmetric positive definite base covariance $Sigma_0 in RR^(n times n)$ and bandwidth $sigma > 0$, define the scaled Gaussian mollifier
  $
    psi_sigma (h) := g_(0, sigma^2 Sigma_0)(h) = sigma^(-n) g_(0, Sigma_0)(h slash sigma), #h(1.5em) h in RR^n.
  $
  Note that $psi_sigma$ is a PDF with finite first moment ($psi_sigma in L^1_w (RR^n)$, by Fernique's theorem; see @app:preliminaries), and for any $h_0 in RR^n$ the shifted mollifier satisfies $psi_sigma (h - h_0) = g_(h_0, sigma^2 Sigma_0)(h)$. A *finite #gmm PDF* with common symmetric positive definite covariance $Sigma in RR^(n times n)$ is a function of the form
  $
    f_("GMM")(h) = sum_(i=1)^M w_i thin g_(mu_i, Sigma)(h),
  $
  where $M in NN$, $mu_1, dots, mu_M in RR^n$, $w_i >= 0$ for all $i$, and $sum_(i=1)^M w_i = 1$.

  The mollifier $psi_sigma$ is used in @sec:gmm as a smoothing tool to establish the universal approximation property of #gmm;s; finite #gmm;s themselves serve as the approximating priors whose induced #cme;s (see @eq:cme below) admit closed-form expressions.

- *Linear Gaussian observation model:* Let $A in RR^(m times n)$ be an arbitrary observation matrix (with no rank assumption unless explicitly stated) and let $S in RR^(m times m)$ be a symmetric positive definite noise covariance matrix. We consider the observation model $Y = A H + N$, where $H ~ f$ and $N ~ cal(N)(0, S)$ are independent. For $y in RR^m$ and $h in RR^n$, define the *Gaussian noise likelihood*
  $
    p_n (y, h) := g_(0, S)(y - A h) = c_0 thin exp(- 1/2 (y - A h)^top S^(-1) (y - A h)),
  $
  where the peak constant is
  $
    c_0 := ((2 pi)^(m slash 2) sqrt(det S))^(-1) > 0.
  $

  This model covers general underdetermined, overdetermined, and rank-deficient linear inverse problems under additive Gaussian noise, and its likelihood is uniformly bounded and strictly positive ($0 < p_n (y, h) <= c_0$) throughout $RR^m times RR^n$.

- *Marginal density and expectations:* Given a measurable PDF $f : RR^n -> RR$, define the induced *marginal observation density* on $RR^m$ by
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

  The marginal density $f_y$ serves both as the normalizing denominator of the #cme and as the density defining the observation expectation $EE[phi(Y)]$ used for $L^q$ estimator errors, while the joint expectation defines the mean squared error $EE[norm(g(Y) - H)^2]$ analyzed in @sec:lq-mse and @sec:clipped.

- *Conditional mean estimator:* Given a measurable PDF $f : RR^n -> RR$, define the #cme $hat(h) : RR^m -> RR^n$ by
  $
    hat(h)(y) := integral_(RR^n) (p_n (y, h) thin f(h)) / (f_y (y)) thin h thin dif h
  $ <eq:cme>
  whenever $f_y (y) > 0$ and the integrand is integrable on $RR^n$. For a sequence of measurable PDFs $(f^((K)))_(K in NN)$ on $RR^n$, we write $f_y^((K))(y) := integral_(RR^n) p_n (y, h) thin f^((K))(h) thin dif h$ for the corresponding marginal densities and define the associated #cme;s by
  $
    hat(h)^((K))(y) := integral_(RR^n) (p_n (y, h) thin f^((K))(h)) / (f_y^((K))(y)) thin h thin dif h.
  $ <eq:cme-K>
  When emphasizing dependence on a generic prior $g$, we write $f_(y, g)$ and $hat(h)_g$.

  For priors $f$ with finite second moment, $hat(h)$ is the MMSE-optimal estimator of $H$ from $Y$, and the main goal of @sec:loc-unif–@sec:end-to-end is to determine when $hat(h)^((K))$ (or its clipped counterpart) converges to $hat(h)$.

- *Observable projection and radial clipping:* Let $Pi : RR^n -> RR^n$ denote the orthogonal projection onto $(ker A)^perp subset.eq RR^n$ (in terms of a compact SVD $A = U Sigma V^top$, one has $Pi = V V^top = A^+ A$, where $A^+$ is the Moore–Penrose pseudoinverse). For $R >= 0$, define the *radial clipping* map $op("clip")_R : RR^n -> RR^n$ by
  $
    op("clip")_R (h) := cases(
      h & "if" norm(h) <= R,
      (R / norm(h)) thin h & "if" norm(h) > R.
    )
  $

  Because observations $Y = A H + N$ carry no direct information along $ker A$, unclipped global $L^q$ convergence is established on the observable subspace $(ker A)^perp$ via $Pi$ (@sec:lq-mse), whereas $op("clip")_R$ restores full-vector $L^q$ and MSE convergence for arbitrary $A$ whenever the true prior is supported in $overline(B)(0, R)$ (@sec:clipped).

= Universal Weighted $L^1$ Approximation by GMMs <sec:gmm>

== Weighted Translation Continuity
- Define the weighted translation modulus $G_g (u) := integral_(RR^n) (1 + norm(h)) thin |g(h - u) - g(h)| thin dif h$.
- Prove continuity at zero ($lim_(u -> 0) G_g (u) = 0$) and global linear growth ($G_g (u) <= (2 + norm(u)) norm(g)_(L^1_w)$).

== Three-Step Approximation Pipeline
- *Truncation to a bounded box:* Normalized truncation $f_R$ on $Q_R$ satisfies $norm(f_R - f)_(L^1_w) -> 0$ as $R -> oo$.
- *Gaussian smoothing:* Convolved density $g_sigma = psi_sigma * g$ satisfies $norm(g_sigma - g)_(L^1_w) -> 0$ as $sigma -> 0^+$.
- *Lattice quantization:* Partitioning $Q_R$ into $(2 N)^n$ cells yields a finite #gmm PDF $tilde(g)_(sigma, N)$ with common covariance $sigma^2 Sigma_0$ satisfying $norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w) -> 0$ as $N -> oo$.

== Main Theorem: Weighted $L^1$ Universality
- Theorem: Every measurable PDF $f$ on $RR^n$ with finite first moment is the $L^1_w$-limit of a sequence of finite #gmm PDFs $(f^((K)))$ with common covariance $sigma_K^2 Sigma_0$.

= Locally Uniform Convergence of the CME <sec:loc-unif>

== Properties of the Noise and Marginal Densities
- Pointwise bounds $0 < p_n (y, h) <= c_0$, strict positivity $f_y (y) > 0$, continuity of $f_y$, positive local lower bound $f_y (y) >= m' > 0$ on $overline(B)(0, r)$, and $integral_(RR^m) f_y (y) thin dif y = 1$.

== Unified Two-Term Decomposition and Criterion
- Two-term algebraic decomposition of $tilde(h)(y) - hat(h)(y)$.
- Abstract locally uniform convergence criterion on $overline(B)(0, r)$ in terms of bounds $(alpha_K, beta_K, J_r)$.

== Weighted $L^1$ Prior Convergence (Arbitrary $A$)
- Uniform convergence of marginal densities $f_y^((K)) -> f_y$ and uniform posterior moment bound.
- Theorem: Locally uniform convergence on every closed ball $overline(B)(0, r)$ for arbitrary $A in RR^(m times n)$ and finite first moment of $f$ (with explicit $O(norm(f - f^((K)))_(L^1_w))$ rate on each ball).

== Uniform Prior Convergence (Square Invertible $A$, No Moments)
- Gaussian noise integral and uniform noise/posterior moment bounds on balls for invertible $A$.
- Theorem: Locally uniform convergence on every closed ball for continuous priors with $f^((K)) -> f$ uniformly on $RR^n$ and no moment assumptions.

= $L^q$ Convergence and Asymptotic MSE Optimality <sec:lq-mse>

== Observable Projection and Observation Moments
- Properties of $Pi$: kernel invariance $A(Pi h) = A h$, $Pi = op("id")$ when $A$ is injective, non-expansiveness, and coercivity $sigma_(min) norm(Pi h) <= norm(A h)$.
- Finite $q$-th observation moment $EE[norm(Y)^q] < oo$ from finite $q$-th prior moment.

== Uniform Linear Growth of the Projected CME
- Concentration of a PDF on a closed ball ($integral_(overline(B)(0, R)) f >= 1 slash 2$).
- Uniform linear growth bound $norm(Pi hat(h)_g (y)) <= kappa norm(y) + C$ from ball mass $>= 1 slash 4$.
- Uniform linear growth along a $L^1_w$-convergent prior sequence $(f^((K)))$ with no moment assumptions on $f^((K))$.

== Main Theorem and Corollaries
- Theorem: $L^q$ convergence of the projected #cme $EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q] -> 0$ for arbitrary $A$ and $q >= 1$.
- Corollaries:
  - Projected $L^1$ convergence and $L^2$ convergence of predicted observations $A(hat(h)^((K))(Y) - hat(h)(Y))$ for arbitrary $A$.
  - Full-vector $L^1$ and $L^2$ convergence when $A$ is injective.
- Excess MSE (Pythagorean) identity and asymptotic MSE optimality for injective $A$.

= Full-Vector Convergence for Arbitrary $A$ via Radial Clipping <sec:clipped>

== Radial Clipping and Bounded-Support Priors
- Motivation: When $ker A != {0}$, full-vector $L^q$/MSE convergence fails in general, but radial clipping restores it for bounded-support priors without requiring compact support of $f^((K))$.
- Properties of $op("clip")_R$: boundedness by $R$, non-expansiveness toward $overline(B)(0, R)$, and continuity.
- Bounded-support priors: finiteness of all moments and uniform bound $norm(hat(h)(y)) <= R$.

== Convergence Theorems for the Clipped CME
- Locally uniform convergence on balls.
- Full-vector $L^1$ and $L^2$ convergence for arbitrary $A$.
- Asymptotic MSE optimality for arbitrary $A$.

= End-to-End GMM–CME Universality Corollaries <sec:end-to-end>

- *General priors:* Combining Section 3 with Sections 4 and 5 yields, for any prior $f$ with finite first (or $q$-th) moment, a sequence of finite #gmm priors whose closed-form #cme;s converge locally uniformly on every ball, in $L^q$ on $(ker A)^perp$, in $L^2$ for predicted observations $A hat(h)^((K))(Y)$, and (for injective $A$) in full-vector $L^1$, $L^2$, and MSE.
- *Bounded-support priors:* Combining Section 3 with Section 6 yields radially clipped #gmm #cme;s achieving full-vector locally uniform, $L^1$, $L^2$, and MSE convergence for arbitrary rectangular $A$.

= Conclusion and Future Work

- Brief summary of the unified framework.
- Quantitative convergence rates (stability rates in $norm(f - f^((K)))_(L^1_w)$ vs. approximation rates in the number of #gmm components under extra tail/regularity assumptions).
- Generalizing the noise and observation model (finite #gmm noise, exponential-tail/non-Gaussian additive noise, and general bounded continuous likelihoods / nonlinear forward models).

#counter(heading).update(0)
#set heading(numbering: "A.")

= Analytical Preliminaries <app:preliminaries>

*TODO: State and briefly explain the following standard results used throughout the proofs:*

- *Continuity under the integral sign:* Parametric integrals $y |-> integral F(y, h) thin dif h$ are continuous under pointwise continuity in $y$ and an integrable dominating function independent of $y$.
- *Tonelli's theorem:* Interchange of order of integration for nonnegative measurable functions on product spaces.
- *Dominated convergence theorem:* Interchange of limits and integrals under pointwise convergence and an integrable dominating function.
- *Elementary power inequality:* $(a + b)^q <= 2^q (a^q + b^q)$ for all $a, b >= 0$ and $q in NN$.
- *Fernique's theorem (Gaussian moments):* Every multivariate Gaussian distribution has finite moments of all orders, i.e., $integral_(RR^d) norm(z)^q thin g_(0, Sigma)(z) thin dif z < oo$ for all $q in NN$.
