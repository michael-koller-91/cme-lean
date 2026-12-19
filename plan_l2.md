# Plan: Convergence in expectation for the CME sequence (and future directions)

Status: **planning document only** (no code written yet).

This document is split into two parts:

* **Part I — Immediate goal:** a self-contained, actionable roadmap to formalize
  **convergence in expectation (`L¹(P)`)** of the conditional mean estimator (with the
  same proof immediately giving `L²(P)` / `L^q(P)`).
* **Part II — Future work & background:** other probabilistic modes of convergence,
  regularity/TV results, the `E[H | Y=y]` vs `E[H | Y]` bridge, why the full-vector
  theorem is *false* when `ker A ≠ {0}`, and longer-term modeling ideas.

**Context & settled caveat.** `cme_uniform_balls_R` (`Main.lean`, line ~4937) proves
locally uniform convergence of `ĥ^{(K)} := cmeR m n S hS A (fhK K)` to
`ĥ := cmeR m n S hS A fh`:
\[
\sup_{y \in \overline B(0,r)} \|\hat h^{(K)}(y) - \hat h(y)\| \xrightarrow{K\to\infty} 0.
\]
Viewing `Ĥ^{(K)} := ĥ^{(K)}(Y)` and `Ĥ := ĥ(Y)` as random vectors under the limit
observation density `p := fyPDFR m n S hS A fh` and law
`P := volume.withDensity (fun y => ENNReal.ofReal (p y))`, note that `Ĥ^{(K)}`
converges to `Ĥ`, **not** to the channel `H`: for a fixed prior, `E‖Ĥ − H‖² = MMSE(f)`
is generally strictly positive.

---

# Part I — Immediate goal: convergence in expectation (`L¹(P)`)

## 1. Target statements and scope

Convergence in expectation splits sharply on `ker A`:

* **Provable now (no extra assumptions on `fhK`):** whenever `ker A = {0}` (square
  invertible or full-column-rank `A`) — and for the **observable projection**
  `P_∥ ĥ^{(K)}` onto `(ker A)⊥` (hence also `A ĥ^{(K)}`) for *arbitrary* rectangular
  `A` — `L¹(P)` convergence follows from the existing hypotheses of
  `cme_uniform_balls_R` via a uniform linear growth bound and dominated convergence.
* **Out of scope for Part I (false in general):** full-vector `L¹(P)` (and `L²(P)`)
  convergence when `ker A ≠ {0}` fails even under uniform second moments; see §7.2.

Concretely, the immediate Lean targets are:

1. `cme_obs_L1_R` (and `cme_L1_R_of_injective` as the `ker A = {0}` corollary):
   \[
   \int_{\mathbb R^m} \|P_\parallel \hat h^{(K)}(y) - P_\parallel \hat h(y)\|\, p(y)\,dy
   \xrightarrow{K\to\infty} 0.
   \]
2. *(One-line bonus from the same bound)* If we also assume
   `Integrable (fun h => ‖h‖ ^ 2 * fh h) volume` (on `fh` only — nothing extra on
   `fhK`), the same DCT proof gives `L²(P)` convergence (`cme_L2_R_of_injective`,
   `cme_obs_L2_R`) and, for any `1 ≤ q < ∞`, `L^q(P)` from `∫ ‖h‖^q fh < ∞`.

## 2. Step-by-step Lean roadmap

### Step 1 — `isPdf_fyPDFR` (observation law is a probability measure)
Prove `IsPdf (fyPDFR m n S hS A f)` for `f` a PDF. Only the square-case `isPdf_fyPDF`
exists (`Main.lean`, line ~2323). The rectangular proof is shorter: by Tonelli and
translation/unit-mass of the noise density,
\[
\int_y p(y)\,dy
= \int_y \int_h n(y-Ah)f(h)\,dh\,dy
= \int_h f(h)\Big(\int_y n(y-Ah)\,dy\Big)\,dh
= \int_h f(h)\,dh = 1.
\]
No `integral_toLp_trans` / characteristic-function machinery is needed.

### Step 2 — `measurable_cmeR` (measurability in `y`)
Prove `Measurable (fun y => cmeR m n S hS A f y)` (or `AEStronglyMeasurable`), needed
for DCT.

*Implementation note:* `cme_uniform_balls_R` gives `hfmom` for `fh` only, not for
`fhK K`. For `K ≥ K₀`, integrability of `‖h‖ * fhK K h` follows immediately from
`hfmom` + `hw` (via `‖h‖ * fhK K h ≤ ‖h‖ * fh h + (1 + ‖h‖) * |fh h - fhK K h|`). Once
you have that, proving `continuous_cmeR` (§5.4) is almost a direct copy of `fy_cont_R`
(~4344) using `posterior_norm_le_R` (~4586), and gives measurability for free via
`Continuous.measurable`. *(If measurability without `hfmom` is ever needed,
`StronglyMeasurable.integral_prod_right` avoids it.)*

### Step 3 — `cme_tendsto_pointwise_R` (pointwise convergence everywhere)
For every `y : EuclideanSpace ℝ (Fin m)`:
```lean
Tendsto (fun K => cmeR m n S hS A (fhK K) y) atTop (𝓝 (cmeR m n S hS A fh y))
```
Proof: apply `cme_uniform_balls_R` with `r = ‖y‖ + 1` (mirroring the square-case
`cme_pointwise_convergence`, `Main.lean`, line ~4127) and squeeze the pointwise norm
by the supremum.

### Step 4 — `cme_obs_linear_bound_R` (uniform-in-`K` linear growth bound)
This is the core mathematical step (~100 lines in Lean). It uses no Vitali theorem,
no likelihood-ratio bound, and no moment hypothesis on `fhK` (only `IsPdf` and `L¹`
convergence, which is weaker than `hw`).

Let `P_∥` be the orthogonal projection onto `(ker A)⊥`. (If `A = 0`, `P_∥ = 0` and
everything is trivial.) Otherwise there is `σ > 0` with
`‖A h‖ = ‖A (P_∥ h)‖ ≥ σ ‖P_∥ h‖` for all `h ∈ ℝ^n`. Since `S` is positive definite,
there are `0 < α ≤ β` with `α ‖z‖² ≤ zᵀ S⁻¹ z ≤ β ‖z‖²` for all `z ∈ ℝ^m`.

**Claim.** There exist `K₀ : ℕ` and constants `κ, C > 0` (depending only on
`A, S, fh`) such that for all `K ≥ K₀` and all `y ∈ ℝ^m`:
\[
\|P_\parallel \hat h^{(K)}(y)\| \le \kappa \|y\| + C,
\qquad
\|P_\parallel \hat h(y)\| \le \kappa \|y\| + C.
\]

**Proof.**
1. *Uniform lower bound on `p_K(y)`.* Pick `R > 0` such that
   `∫_{‖h‖ ≤ R} fh(h) dh ≥ 1/2`. By `L¹` convergence, there is `K₀` such that
   `∫_{‖h‖ ≤ R} fhK K h dh ≥ 1/4` for all `K ≥ K₀`. For `‖h‖ ≤ R`,
   `‖y - A h‖ ≤ ‖y‖ + ‖A‖ R`, so with `c₀ = ((2π)^{m/2} √(det S))⁻¹`,
   \[
   p_K(y) \ge \frac{c_0}{4} \exp\!\left(-\frac{\beta}{2}(\|y\| + \|A\| R)^2\right)
   \qquad \forall K \ge K_0,\; \forall y \in \mathbb{R}^m.
   \]
2. *Split the posterior integral at `M(y) := κ (‖y‖ + ‖A‖ R)`* with
   `κ := 4 √β / (σ √α)` (note `κ ≥ 4/σ` since `β ≥ α`):
   * **Inner part (`‖P_∥ h‖ < M(y)`):** bounded by `M(y)`, since the nonnegative
     posterior weights `(n(y - Ah) f_K(h)) / p_K(y)` integrate to at most `1`.
   * **Outer part (`‖P_∥ h‖ ≥ M(y)`):** we have `‖y‖ ≤ ‖y‖ + ‖A‖ R ≤ (σ/4) ‖P_∥ h‖`,
     so `‖y - A h‖ ≥ ‖A h‖ - ‖y‖ ≥ (3σ/4) ‖P_∥ h‖`. Subtracting gives
     \[
     (y - Ah)^\top S^{-1} (y - Ah) - \beta(\|y\| + \|A\| R)^2
     \ge \left(\frac{9}{16} - \frac{1}{16}\right) \alpha \sigma^2 \|P_\parallel h\|^2
     = \frac{1}{2} \alpha \sigma^2 \|P_\parallel h\|^2,
     \]
     hence
     \[
     \frac{n(y - A h)}{p_K(y)} \le 4 \exp\!\left(-\frac{1}{4}\alpha\sigma^2 \|P_\parallel h\|^2\right).
     \]
     Since `t ↦ t exp(-α σ² t² / 4)` is globally bounded on `[0, ∞)` and `∫ f_K = 1`,
     the outer integral is bounded by a finite constant `C_tail` independent of `y` and
     `K`.
3. Combine both parts with `C := κ ‖A‖ R + C_tail`. The exact same argument bounds
   `‖P_∥ ĥ(y)‖`.

*Implementation note:* `Main.lean` already has the lower quadratic-form bound
`posDef_quadForm_ge` (~2532). The only two small helpers needed here are:
* the **upper** bound `zᵀ S⁻¹ z ≤ β ‖z‖²` (one line from Cauchy–Schwarz +
  `‖Matrix.toEuclideanCLM S⁻¹‖`), and
* the **lower** bound `σ ‖P_∥ h‖ ≤ ‖A h‖` for `A ≠ 0` (finite-dimensional injectivity
  / compactness of the unit sphere on `(ker A)⊥`, or `posDef_quadForm_ge` applied to
  `Aᵀ A` on `(ker A)⊥`).

### Step 5 — Finite first moment of the observation law `obsLaw`
Show `Integrable (fun y => ‖y‖) obsLaw` (equivalently `∫ ‖y‖ p(y) dy < ∞`) from
`hfmom` (`∫ ‖h‖ fh < ∞`), Tonelli, the bound `‖y‖ ≤ ‖y - Ah‖ + ‖A‖ ‖h‖`, and the
finite first moment of the Gaussian noise `n`. (For `L²`, use `∫ ‖h‖² fh < ∞` and the
Gaussian second moment instead.)

*Implementation note:* `∫ ‖z‖^q n(z) dz < ∞` follows directly from
`posDef_quadForm_ge` by bounding `‖z‖^q exp(-α ‖z‖² / 2) ≤ C exp(-α ‖z‖² / 4)` and
using Gaussian integrability.

### Step 6 — Dominated convergence
From Step 4, for all `K ≥ K₀` and all `y ∈ ℝ^m`:
\[
\|P_\parallel \hat h^{(K)}(y) - P_\parallel \hat h(y)\| \le 2\kappa \|y\| + 2 C.
\]
The RHS is in `L¹(obsLaw)` by Steps 1 and 5. Combine with Step 2 (measurability) and
Step 3 (pointwise convergence) and apply `tendsto_integral_of_dominated_convergence`
(shifting by `K₀`) to obtain `L¹(P)` convergence.

## 3. Suggested Lean statements (Part I)

```lean
-- Prerequisites
noncomputable def obsLaw ... :=
  volume.withDensity (fun y => ENNReal.ofReal (fyPDFR m n S hS A fh y))

theorem isPdf_fyPDFR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    IsPdf (fyPDFR m n S hS A f)

theorem measurable_cmeR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    Measurable (fun y => cmeR m n S hS A f y)

-- Step 3: pointwise convergence
theorem cme_tendsto_pointwise_R ... (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun K => cmeR ... (fhK K) y) atTop (𝓝 (cmeR ... fh y))

-- Step 4: uniform linear growth bound for the observable projection (ker A)⊥
theorem cme_obs_linear_bound_R ... :
    ∃ (K₀ : ℕ) (κ C : ℝ), ∀ K ≥ K₀, ∀ y,
      ‖P_par (cmeR m n S hS A (fhK K) y)‖ ≤ κ * ‖y‖ + C

-- Step 6: convergence in expectation (L¹(P))
theorem cme_obs_L1_R ... :
    Tendsto (fun K => ∫ y, ‖P_par (cmeR ... (fhK K) y - cmeR ... fh y)‖
      ∂(obsLaw ...)) atTop (𝓝 0)

theorem cme_L1_R_of_injective ... (hA : Function.Injective A.mulVec) :
    Tendsto (fun K => ∫ y, ‖cmeR ... (fhK K) y - cmeR ... fh y‖
      ∂(obsLaw ...)) atTop (𝓝 0)

-- Bonus: L²(P) / output MSE from ∫ ‖h‖² fh < ∞ alone (no moment bound on fhK)
theorem cme_L2_R_of_injective ... (hA : Function.Injective A.mulVec)
    (hfmom2 : MeasureTheory.Integrable (fun h => ‖h‖ ^ 2 * fh h) volume) :
    Tendsto (fun K => ∫ y, ‖cmeR ... (fhK K) y - cmeR ... fh y‖ ^ 2
      ∂(obsLaw ...)) atTop (𝓝 0)

theorem cme_obs_L2_R ...
    (hfmom2 : MeasureTheory.Integrable (fun h => ‖h‖ ^ 2 * fh h) volume) :
    Tendsto (fun K => ∫ y, ‖A.mulVec (cmeR ... (fhK K) y - cmeR ... fh y)‖ ^ 2
      ∂(obsLaw ...)) atTop (𝓝 0)
```

## 4. Existing assets for Part I (`Main.lean`)

* Definitions: `cmeR` (~126), `fyPDFR` (~109), `IsPdf` (~143).
* Convergence: `cme_uniform_balls_R` (~4937), `cme_uniform_balls_eps_R` (~5214),
  `cme_pointwise_convergence` (~4127, square-case template for Step 3).
* Marginal density: `fy_pos_R` (~4298), `fy_cont_R` (~4344), `fy_min_pos_R` (~4393).
* Posterior/noise bounds: `noiseDensR_pos` (~4275), `noiseDensR_le_const` (~4286),
  `posterior_norm_le_R` (~4586), `posterior_integrable_R` (~4608),
  `cme_integrable_R` (~4739).
* Quadratic form & Gaussian mass: `posDef_quadForm_ge` (~2532),
  `integral_multivariateGaussianPDF_one` (~780), `integrable_of_isPdf` (~1389).
* Square-case PDF (for comparison only): `isPdf_fyPDF` (~2323).

*(Decision check: if we want the square-case theorem for `main_theorem`, it is an
immediate special case of `ker A = {0}`.)*

---

# Part II — Future work, other modes & background

Everything below is **not** needed for Part I. It collects additional probabilistic
results worth formalizing later, key mathematical caveats (including the `ker A ≠ {0}`
counterexample), and longer-term modeling ideas.

## 5. Additional probabilistic results (mostly free / easy)

### 5.1 Almost sure convergence
Because Step 3 holds for *every* `y`, it holds `P`-almost surely (and in fact under
`p_K` or any other observation law/coupling), with no moment or uniform-integrability
assumptions:
```lean
∀ᵐ y ∂(obsLaw ...), Tendsto (fun K => cmeR ... (fhK K) y) atTop (𝓝 (cmeR ... fh y))
```
This is the strongest "free" probabilistic statement directly implied by
`cme_uniform_balls_R`.

### 5.2 Convergence in probability / in measure
`MeasureTheory.tendstoInMeasure_of_tendsto_ae` gives
`TendstoInMeasure P (fun K y => cmeR ... (fhK K) y) atTop (fun y => cmeR ... fh y)`
using `isPdf_fyPDFR` (finite measure) and `measurable_cmeR`. It is strictly weaker
than §5.1 (pointwise everywhere ⇒ a.s. ⇒ in probability).

### 5.3 Convergence in distribution
`MeasureTheory.tendstoInDistribution_of_ae_tendsto` gives
`TendstoInDistribution (fun K y => Ĥ K y) atTop Ĥ (fun _ => P) P` (all `Ĥ K` evaluated
at the same true observation `Y ∼ P`; varying `p_K` would need law control).

### 5.4 Continuity of `cmeR` in `y`
For fixed `f` with finite first moment, `y ↦ cmeR m n S hS A f y` should be continuous
(strengthening `measurable_cmeR`). Route: use `fy_cont_R` (~4344) and `fy_pos_R` (~4298)
for the denominator, and dominated convergence / continuity under the integral for the
numerator using `noiseDensR_le_const` and `posterior_norm_le_R` /
`posterior_integrable_R` / `cme_integrable_R`.

### 5.5 Mean preservation
Viewing `Ĥ` as a random vector, its mean equals the channel mean:
```lean
∫ y, cmeR m n S hS A fh y ∂(obsLaw ...) = ∫ h, fh h • h
```
Proof: Fubini with `∫_y n(y - A h) dy = 1` and
`∫_y ĥ(y) p(y) dy = ∫_y ∫_h h n(y - Ah) f(h) dh dy`.

### 5.6 `L¹` / total-variation convergence of observation laws
Writing `P_K := p_K(y) dy` and `P := p(y) dy`, total variation satisfies
\[
\|P_K - P\|_{\mathrm{TV}}
= \sup_{B\ \mathrm{measurable}} |P_K(B) - P(B)|
= \frac{1}{2}\int_{\mathbb R^m} |p_K(y) - p(y)|\,dy.
\]
By Tonelli/Fubini and `∫ n(y - Ah) dy = 1`,
\[
\int_{\mathbb R^m} |p_K(y) - p(y)|\,dy
\le \int_{\mathbb R^n} |f_K(h) - f(h)|
      \Big(\int_{\mathbb R^m} n(y-Ah)\,dy\Big)\,dh
= \int_{\mathbb R^n} |f_K(h) - f(h)|\,dh
\le w_K \to 0,
\]
giving the explicit rate `‖P_K - P‖_{TV} ≤ w_K / 2`. This controls bounded observables
(`|E_{P_K}[g(Y)] - E_P[g(Y)]| ≤ ‖g‖_∞ ‖p_K - p‖_{L¹}`), is complementary to
`uniform_convergence_fyR` (sup-norm), and settles distributional closeness of the
observations — but does not imply `L¹(P)`/`L²(P)` CME convergence because the CME error
is unbounded.

## 6. `L²(P)`, excess MSE, and `E[H | Y=y]` vs `E[H | Y]`

### 6.1 Excess-MSE identity & why `L²` matters
For the joint law of `(H, Y)` and the `L²` projection property of conditional
expectation, for every `K`:
\[
E\|\hat h^{(K)}(Y) - H\|^2
= E\|\hat h^{(K)}(Y) - \hat h(Y)\|^2 + E\|\hat h(Y) - H\|^2,
\]
since `Ĥ^{(K)} − Ĥ` is `σ(Y)`-measurable and hence orthogonal to `Ĥ − H`. Thus the
plug-in estimator's MSE converges to the optimal MMSE (asymptotic MSE optimality in the
sense of Koller–Fesl–Turan–Utschick) **iff** `Ĥ^{(K)} → Ĥ` in `L²(P)`. By the bonus
theorems in Part I (§3), this follows for injective `A` (and for output MSE `A ĥ`)
whenever `∫ ‖h‖² fh < ∞`.

### 6.2 `E[H | Y=y]` versus `E[H | Y]`
* **`E[H | Y]` (i.e. `E[H | σ(Y)]`)** is a random vector `Ω → ℝ^n`, measurable w.r.t.
  `σ(Y) = MeasurableSpace.comap Y (borel (EuclideanSpace ℝ (Fin m)))`, defined only
  up to `μ`-a.e. equality by `∫_A E[H|Y] dμ = ∫_A H dμ` for all `A ∈ σ(Y)`
  (`MeasureTheory.condExp`, notation `μ[H | m]`).
* **`E[H | Y=y]`** is a vector in `ℝ^n` for a fixed `y ∈ ℝ^m`: the barycenter of a
  regular conditional distribution / kernel `κ_y`. In general it is only defined
  `P_Y`-a.e.
* **Canonical everywhere kernel in the density model:** because `fy_pos_R` gives
  `p(y) > 0` for *every* `y`,
  \[
  \kappa_y(dh) = \frac{n(y - Ah)\,f(h)\,dh}{p(y)},
  \qquad
  E[H \mid Y = y] = \int h\,\kappa_y(dh) = \texttt{cmeR}\ \ldots\ y
  \]
  is defined for all `y ∈ ℝ^m`.
* **Bridge:** `E[H | Y] = ĥ ∘ Y` `μ`-a.e. (provable via the density formula and
  Fubini). Hence `∫ ‖ĥ^{(K)}(y) − ĥ(y)‖^q p(y) dy → 0` on `(ℝ^m, P)` and
  `E‖Ĥ^{(K)} − Ĥ‖^q → 0` on `(Ω, μ)` are the same integral after pushing forward by `Y`.
  Everything in Part I and §5 works on `(ℝ^m, P)` without needing `condExp`.

### 6.3 Local uniform convergence versus `L²`
Local uniform convergence (`cme_uniform_balls_R`) and `L²(P)` are incomparable in
general: the former gives a deterministic worst-case bound on every fixed bounded
window `‖y‖ ≤ r` (with threshold `K₀(r, ε)`), ignoring the observation law; the latter
controls average risk globally, weighted by `p(y)`, tolerating large errors on
negligible-probability regions. Together they give both worst-case window accuracy and
asymptotic MSE optimality.

## 7. The `ker A ≠ {0}` full-vector case and key counterexamples

### 7.1 Why the naive likelihood-ratio bound fails
From `cme_decomp_R` (`Main.lean`, line ~4799),
\[
\hat h^{(K)}(y) - \hat h(y)
= \frac{1}{p_K(y)} A_K(y)
+ \frac{p(y) - p_K(y)}{p_K(y)\,p(y)} B(y),
\]
with `A_K(y) = ∫ h n(y-Ah)(f_K - f)(h) dh` and `B(y) = ∫ h n(y-Ah) f(h) dh`.
Integrating against `p` gives
\[
\int p\,\|\hat h^{(K)} - \hat h\|
\le \int \|h\|\,|f_K - f|\,dh
+ \int \frac{|p - p_K|}{p_K}\,\|B\|\,dy.
\tag{*}
\]
The first term is controlled by `hw`, but `uniform_convergence_fyR` (~4418) gives no
lower bound on `p_K`, and `∫ |p - p_K|/p_K` can diverge (e.g. 1-D tails `(1+|h|)^{-4}`
vs `(1+|h|)^{-6}` give `|p - p_g|/p_g ~ |y|²`). Even integrating against `p_K` leaves
`∫ p_K ‖ĥ‖`. Part I bypasses `(*)` for `(ker A)⊥`; the counterexample below shows why
it cannot be bypassed for `ker A`.

### 7.2 Counterexample for the full vector when `ker A ≠ {0}`
When `ker A ≠ {0}`, **both `L¹(P)` and `L²(P)` convergence fail** under the hypotheses
of `cme_uniform_balls_R` — even if `fh` has finite second moment and even under
`∫ (1 + ‖h‖²)|f_K - f| dh → 0` (which implies both `hw` and uniform second moments
`sup_K ∫ ‖h‖² f_K dh < ∞`).

Take `m = 1`, `n = 2`, `S = (1)`, and `A = [1, 0]`, so `n(y - Ah) = φ(y - h₁)`
(standard normal PDF in `h₁`; `h₂` is unobservable).

* **Limit prior:** `f(h₁, h₂) = f₁(h₁) φ(h₂)` with `f₁(h₁) = (3/2)(1 + |h₁|)^{-4}`.
  Then `IsPdf f` holds, `∫ ‖h‖² f(h) dh < ∞` (hence `hfmom`), and `ĥ₂(y) = 0` for all
  `y ∈ ℝ` by symmetry of `φ`. On `I_K := [K, K+1]` (for `K ≥ 1`),
  \[
  p(y) \ge \int_{y-1}^{y+1} \phi(y - h_1) f_1(h_1)\,dh_1
  \ge c_1 (K + 3)^{-4},
  \qquad c_1 := \frac{3}{2}\int_{-1}^{1}\phi(z)\,dz > 0.
  \]
* **Approximating priors:** for large `K`, set `g_K(h) := f(h) 1_{h₁ ≤ K/2}`,
  `r_K := 1 - ∫ g_K = (1/2)(1 + K/2)^{-3}`, and `ε_K := exp(-K²/16)` (so
  `0 < ε_K < r_K < 1` for large `K`). Define
  \[
  f_K(h_1, h_2) := \frac{1 - \varepsilon_K}{1 - r_K} g_K(h_1, h_2)
  + \varepsilon_K\,\phi(h_1 - K)\,\phi(h_2 - K^5).
  \]
  Then `IsPdf (f_K)` holds, and `∫ (1 + ‖h‖²)|f_K - f| dh → 0`: the rescaling term is
  `O(K^{-3})`, the deleted tail `∫_{h₁ > K/2} (2 + h₁²) f₁(h₁) dh₁` is `O(K^{-1})`,
  and the bump contributes `ε_K(3 + K² + K^{10}) = e^{-K²/16}(3 + K² + K^{10}) → 0`.
  (Since `1 + ‖h‖ ≤ 2(1 + ‖h‖²)`, `hw` holds automatically.)
* **Divergence:** for `y ∈ [K, K+1]`:
  * The truncated term contributes `0` to the `h₂`-numerator and denominator
    `D₁(y) ≤ (2/√(2π)) e^{-K²/8}` (for `1/(1 - r_K) ≤ 2`, since `y - h₁ ≥ K/2`).
  * The bump contributes denominator
    `D₂(y) = (ε_K / √(4π)) e^{-(y-K)²/4} ≥ (e^{-1/4}/√(4π)) e^{-K²/16}` and
    `h₂`-numerator `K⁵ D₂(y)`.
  * Hence `D₁(y)/D₂(y) ≤ 2√2 e^{1/4} e^{-K²/16} → 0`, so for all large `K` and all
    `y ∈ [K, K+1]`, `‖ĥ^{(K)}(y) - ĥ(y)‖ ≥ |ĥ₂^{(K)}(y)| ≥ K⁵/2`.
  * Therefore
    \[
    E_{Y \sim p}\|\hat h^{(K)}(Y) - \hat h(Y)\|
    \ge \int_K^{K+1} p(y)\,\frac{1}{2} K^5\,dy
    \ge \frac{c_1}{2}\frac{K^5}{(K+3)^4}
    \xrightarrow{K\to\infty} +\infty.
    \]

Remarks:
* Putting the bump at `K⁴` gives a non-vanishing `L¹(P)` error (`liminf ≥ c₁/2 > 0`)
  while `L²(P)` still diverges.
* Multiplying the tail `h₁ > K/2` by `e^{-K²/8}` instead of zeroing it keeps every
  `f_K` strictly positive everywhere, and using `f₁(h₁) = (2/π)(1 + h₁²)^{-2}` makes
  `f` smooth (`C^∞`).
* The same construction breaks `L¹(P)` and `L²(P)` for any fixed finite moment order
  `q`: take `f₁(h₁) ∝ (1 + |h₁|)^{-(q+2)}` and shift the bump in `ker A` to `K^{q+3}`.

### 7.3 Extra-hypothesis options for the full vector when `ker A ≠ {0}`
If full-vector `L¹`/`L²` convergence for underdetermined `A` is ever wanted:
* **Explicit domination (easy, DCT):** assume `g ∈ L¹(P)` (or `L²(P)`) with
  `∀ K y, ‖Ĥ K y − Ĥ y‖ ≤ g y`.
* **Uniformly compact support of priors:** all `f_K` and `fh` supported in a fixed ball
  implies uniform boundedness of `ĥ^{(K)}`, `ĥ`, so bounded convergence applies.
* **Uniform likelihood-ratio lower bound + tail control:** e.g., `p_K ≥ c p` uniformly
  plus control of `∫ |p − p_K| ‖ĥ‖`, packaged via Vitali convergence.

### 7.4 Moment hypotheses & why global uniform convergence fails
* **Finite second moment of `fh` is needed for `L²(P)`:** with `m = n = 1`, `A = 1`,
  `S = 1`, and `fh(h) ∝ (1+|h|)^{-3}`, `hfmom` holds but `∫ |h|² fh = ∞`; `p(y) ~ |y|^{-3}`
  and `ĥ(y) ~ y`, so `∫ ‖ĥ(y)‖² p(y) dy ~ ∫ |y|^{-1} dy = ∞`.
* **`hw` does not bound second moments of `fhK`:** `fhK = (1 - m_K) fh + m_K g_K` with
  `m_K = 1/K` and a narrow bump at `z_K = K^{3/4}` satisfies `hw` (`~ K^{-1/4} → 0`)
  while `∫ ‖h‖² fhK ~ K^{1/2} → ∞`. (Irrelevant for Part I, fatal for naive UI proofs.)
* **Even all moments bounded does not give global uniform convergence:** for
  `m = n = 1`, `A = 1`, `S = 1`, `f = N(0, v)`, and `f_K = N(0, v_K)` with `v_K → v`,
  `v_K ≠ v`, we have `ĥ^{(K)}(y) - ĥ(y) = (v_K/(v_K+1) - v/(v+1)) y`, so
  `sup_{y∈ℝ} |ĥ^{(K)}(y) - ĥ(y)| = ∞` for every such `K`.

## 8. Far-future modeling TODOs

1. **Skew-normal mixtures as an alternative to GMMs.** Linear Gaussian models preserve
   skew-normality componentwise and yield analytic posterior means in terms of `φ` and
   `Φ`. Using them in `cme_uniform_balls_R` would require proving density /
   weighted-`L¹` approximation (`∫ (1+‖h‖)|fhK - fh| dh → 0`) of general
   finite-first-moment PDFs by finite skew-normal mixtures (currently open here).
2. **Fitting the prior from observations `y_j`, not latent samples `h_j`.** Given
   `y_j = A h_j + n_j` (`n_j ∼ N(0, S)`) with `h_j` unobserved, natural directions are
   noisy/deconvolution EM: for GMM priors, predictive density `N(A μ_i, A Λ_i Aᵀ + S)`
   and covariance M-step correction `+ V_i`; for skew-normal priors, noisy GEM/ECM with
   closed-form responsibilities/posterior means and numerical shape/covariance updates.
   Naively fitting to `A⁻¹ y_j` biases latent covariances upward (and fails for
   rank-deficient `A`). High SNR makes Monte Carlo or variational EM attractive.

## 9. Additional Lean statements & Mathlib references (Part II)

```lean
theorem continuous_cmeR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Continuous (fun y => cmeR m n S hS A f y)

theorem cme_tendsto_ae_R ... :
    ∀ᵐ y ∂(obsLaw ...), Tendsto (fun K => cmeR ... (fhK K) y) atTop (𝓝 (cmeR ... fh y))

theorem cme_tendstoInMeasure_R ... :
    MeasureTheory.TendstoInMeasure (obsLaw ...)
      (fun K y => cmeR ... (fhK K) y) atTop (fun y => cmeR ... fh y)

theorem cme_tendstoInDistribution_R ... :
    MeasureTheory.TendstoInDistribution (fun K y => cmeR ... (fhK K) y) atTop
      (fun y => cmeR ... fh y) (fun _ => obsLaw ...) (obsLaw ...)

noncomputable def obsLawK ... :=
  volume.withDensity (fun y => ENNReal.ofReal (fyPDFR m n S hS A (fhK K) y))

theorem tendstoTV_obsLawK_R ... :
    Tendsto (fun K => MeasureTheory.totalVariation ((obsLawK ...) - (obsLaw ...)))
      atTop (𝓝 0)

theorem integral_cmeR_eq_integral_mul_R ... :
    ∫ y, cmeR m n S hS A fh y ∂(obsLaw ...) = ∫ h, fh h • h

-- Excess MSE / asymptotic optimality (injective A, or with extra nullspace-tail hypothesis)
theorem cme_mse_R ... :
    Tendsto (fun K => ∫ ω, ‖cmeR ... (fhK K) (Y ω) - H ω‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, ‖cmeR ... fh (Y ω) - H ω‖ ^ 2 ∂μ))
```

Mathlib (`.lake/packages/mathlib/Mathlib/MeasureTheory/`):
* `TendstoInMeasure` (`Function/ConvergenceInMeasure.lean` ~57),
  `tendstoInMeasure_of_tendsto_ae` (~219), `tendstoInMeasure_iff_norm` (~119),
  `tendstoInMeasure_iff_measureReal_norm` (~129).
* `TendstoInDistribution` (`Function/ConvergenceInDistribution.lean` ~64),
  `tendstoInDistribution_of_ae_tendsto` (~152).
* `UnifIntegrable` / `UniformIntegrable` (`Function/UniformIntegrable.lean` ~67/~72),
  `tendsto_Lp_finite_of_tendstoInMeasure` (~557),
  `tendsto_Lp_finite_of_tendsto_ae` (~507),
  `tendstoInMeasure_iff_tendsto_Lp_finite` (~561).
* `MeasureTheory.condExp` (`Function/ConditionalExpectation/Basic.lean` ~101).

Other `Main.lean` assets referenced in Part II: `uniform_convergence_fyR` (~4418),
`posterior_moment_bound_R` (~4630), `weighted_diff_integrable` (~4662),
`cme_decomp_R` (~4799), `fyPDF_eq_map` (~2421), `tendsto_iSup_norm_eps` (~4156).
