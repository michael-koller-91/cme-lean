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

= Problem Setup and Unified Notation

- *Spaces and geometry:* Euclidean norm $norm(dot)$ on $RR^n$ and $RR^m$, operator norm $norm(dot)_("op")$, observation-space closed balls $overline(B)(0, r) subset.eq RR^m$ ($r > 0$), signal-space closed balls $overline(B)(0, R) subset.eq RR^n$ and half-open boxes $Q_R = [-R, R)^n$ ($R > 0$).
- *Weighted $L^1$ space:* $norm(g)_(L^1_w) := integral_(RR^n) (1 + norm(h)) thin |g(h)| thin dif h$ and $L^1_w (RR^n)$.
- *Gaussians and GMMs:* Multivariate Gaussian PDF $g_(mu, Sigma)$, scaled Gaussian mollifier $psi_sigma = g_(0, sigma^2 Sigma_0)$ (base covariance $Sigma_0 succ 0$, bandwidth $sigma > 0$), and finite #gmm PDFs with common covariance.
- *Observation model and CME:* Noise likelihood $p_n (y, h) = g_(0, S)(y - A h)$ with peak constant $c_0$, marginal density $f_y$, observation and joint expectations $EE[phi(Y)]$ and $EE[phi(H, Y)]$, and the #cme $hat(h)(y)$.
- *Operators:* Observable orthogonal projection $Pi : RR^n -> (ker A)^perp$ (with coercivity constant $sigma_(min) > 0$) and radial clipping map $op("clip")_R : RR^n -> RR^n$.

= Universal Weighted $L^1$ Approximation by GMMs

== Weighted Translation Continuity
- Define the weighted translation modulus $G_g (u) := integral_(RR^n) (1 + norm(h)) thin |g(h - u) - g(h)| thin dif h$.
- Prove continuity at zero ($lim_(u -> 0) G_g (u) = 0$) and global linear growth ($G_g (u) <= (2 + norm(u)) norm(g)_(L^1_w)$).

== Three-Step Approximation Pipeline
- *Truncation to a bounded box:* Normalized truncation $f_R$ on $Q_R$ satisfies $norm(f_R - f)_(L^1_w) -> 0$ as $R -> oo$.
- *Gaussian smoothing:* Convolved density $g_sigma = psi_sigma * g$ satisfies $norm(g_sigma - g)_(L^1_w) -> 0$ as $sigma -> 0^+$.
- *Lattice quantization:* Partitioning $Q_R$ into $(2 N)^n$ cells yields a finite #gmm PDF $tilde(g)_(sigma, N)$ with common covariance $sigma^2 Sigma_0$ satisfying $norm(tilde(g)_(sigma, N) - g_sigma)_(L^1_w) -> 0$ as $N -> oo$.

== Main Theorem: Weighted $L^1$ Universality
- Theorem #lean("gmm_density_weighted_L1"): Every measurable PDF $f$ on $RR^n$ with finite first moment is the $L^1_w$-limit of a sequence of finite #gmm PDFs $(f^((K)))$ with common covariance $sigma_K^2 Sigma_0$.

= Locally Uniform Convergence of the CME

== Properties of the Noise and Marginal Densities
- Pointwise bounds $0 < p_n (y, h) <= c_0$, strict positivity $f_y (y) > 0$, continuity of $f_y$, positive local lower bound $f_y (y) >= m' > 0$ on $overline(B)(0, r)$, and $integral_(RR^m) f_y (y) thin dif y = 1$.

== Unified Two-Term Decomposition and Criterion
- Two-term algebraic decomposition of $tilde(h)(y) - hat(h)(y)$ (#lean("cme_decomp_R") / #lean("cme_decomp")).
- Abstract locally uniform convergence criterion on $overline(B)(0, r)$ in terms of bounds $(alpha_K, beta_K, J_r)$.

== Weighted $L^1$ Prior Convergence (Arbitrary $A$)
- Uniform convergence of marginal densities $f_y^((K)) -> f_y$ (#lean("uniform_convergence_fyR")) and uniform posterior moment bound (#lean("posterior_moment_bound_R")).
- Theorem #lean("cme_uniform_balls_R"): Locally uniform convergence on every closed ball $overline(B)(0, r)$ for arbitrary $A in RR^(m times n)$ and finite first moment of $f$ (with explicit $O(norm(f - f^((K)))_(L^1_w))$ rate on each ball).

== Uniform Prior Convergence (Square Invertible $A$, No Moments)
- Gaussian noise integral and uniform noise/posterior moment bounds on balls for invertible $A$ (#lean("noiseDens_moment_uniform"), #lean("posterior_moment_bound")).
- Theorem #lean("cme_uniform_balls_inv"): Locally uniform convergence on every closed ball for continuous priors with $f^((K)) -> f$ uniformly on $RR^n$ and no moment assumptions.

= $L^q$ Convergence and Asymptotic MSE Optimality

== Observable Projection and Observation Moments
- Properties of $Pi$: kernel invariance $A(Pi h) = A h$, $Pi = op("id")$ when $A$ is injective, non-expansiveness, and coercivity $sigma_(min) norm(Pi h) <= norm(A h)$.
- Finite $q$-th observation moment $EE[norm(Y)^q] < oo$ from finite $q$-th prior moment (#lean("integrable_norm_pow_obsLaw")).

== Uniform Linear Growth of the Projected CME
- Concentration of a PDF on a closed ball ($integral_(overline(B)(0, R)) f >= 1 slash 2$).
- Uniform linear growth bound $norm(Pi hat(h)_g (y)) <= kappa norm(y) + C$ from ball mass $>= 1 slash 4$ (#lean("cme_obs_linear_bound_of_ball_mass")).
- Uniform linear growth along a $L^1_w$-convergent prior sequence $(f^((K)))$ with no moment assumptions on $f^((K))$ (#lean("cme_obs_linear_bound_R")).

== Main Theorem and Corollaries
- Theorem #lean("cme_obs_Lpow_R"): $L^q$ convergence of the projected #cme $EE[norm(Pi (hat(h)^((K))(Y) - hat(h)(Y)))^q] -> 0$ for arbitrary $A$ and $q >= 1$.
- Corollaries:
  - Projected $L^1$ convergence (#lean("cme_obs_L1_R")) and $L^2$ convergence of predicted observations $A(hat(h)^((K))(Y) - hat(h)(Y))$ (#lean("cme_obs_L2_R")) for arbitrary $A$.
  - Full-vector $L^1$ and $L^2$ convergence when $A$ is injective (#lean("cme_L1_R_of_injective"), #lean("cme_L2_R_of_injective")).
- Excess MSE (Pythagorean) identity (#lean("cme_excess_mse_R")) and asymptotic MSE optimality for injective $A$ (#lean("cme_mse_R_of_injective")).

= Full-Vector Convergence for Arbitrary $A$ via Radial Clipping

== Radial Clipping and Bounded-Support Priors
- Motivation: When $ker A != {0}$, full-vector $L^q$/MSE convergence fails in general, but radial clipping restores it for bounded-support priors without requiring compact support of $f^((K))$.
- Properties of $op("clip")_R$: boundedness by $R$, non-expansiveness toward $overline(B)(0, R)$, and continuity.
- Bounded-support priors: finiteness of all moments and uniform bound $norm(hat(h)(y)) <= R$.

== Convergence Theorems for the Clipped CME
- Locally uniform convergence on balls (#lean("clipped_cme_uniform_balls_R")).
- Full-vector $L^1$ and $L^2$ convergence for arbitrary $A$ (#lean("clipped_cme_L1_R"), #lean("clipped_cme_L2_R")).
- Asymptotic MSE optimality for arbitrary $A$ (#lean("clipped_cme_mse_R")).

= End-to-End GMM–CME Universality Corollaries

- *General priors:* Combining Section 3 with Sections 4 and 5 yields, for any prior $f$ with finite first (or $q$-th) moment, a sequence of finite #gmm priors whose closed-form #cme;s converge locally uniformly on every ball, in $L^q$ on $(ker A)^perp$, in $L^2$ for predicted observations $A hat(h)^((K))(Y)$, and (for injective $A$) in full-vector $L^1$, $L^2$, and MSE.
- *Bounded-support priors:* Combining Section 3 with Section 6 yields radially clipped #gmm #cme;s achieving full-vector locally uniform, $L^1$, $L^2$, and MSE convergence for arbitrary rectangular $A$.

= Conclusion and Future Work

- Brief summary of the unified framework.
- Quantitative convergence rates (stability rates in $norm(f - f^((K)))_(L^1_w)$ vs. approximation rates in the number of #gmm components under extra tail/regularity assumptions).
- Generalizing the noise and observation model (finite #gmm noise, exponential-tail/non-Gaussian additive noise, and general bounded continuous likelihoods / nonlinear forward models).
