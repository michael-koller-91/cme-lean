module

public import Definitions
public import Main
public import GeneralLikelihood
public import WeightedL1ApproxByGMM

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped Matrix MatrixOrder ENNReal

/-!
# End-to-End GMM-Prior CME Universality Corollaries

Chains the universal weighted-`L¹` GMM prior approximation (`hw_gmmPriorSeq` /
`isPdf_gmmPriorSeq` from `WeightedL1ApproxByGMM.lean`) with:
1. All nonlinear additive Gaussian CME theorems in `Main.lean` (`section NonlinearObs`), and
2. All general-likelihood CME theorems in `GeneralLikelihood.lean` (covering arbitrary
   `IsLikelihoodKernel` / `IsProbLikelihood`, including non-Gaussian additive noise and
   heteroscedastic Gaussian noise).
-/

private theorem integrable_norm_mul_of_support_in_ball_e2e {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume := by
  have hint := integrable_of_isPdf hf
  refine (hint.const_mul R).mono'
    (continuous_norm.aestronglyMeasurable.mul hint.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (hf.1 h))]
  by_cases hh : ‖h‖ ≤ R
  · exact mul_le_mul_of_nonneg_right hh (hf.1 h)
  · rw [hsupp h (lt_of_not_ge hh), mul_zero, mul_zero]

/-! ## Nonlinear Additive Gaussian Observations (`Y = Φ(H) + N`) -/

section NonlinearEndToEnd

/-- **End-to-end locally uniform CME convergence for arbitrary measurable `Φ`**:
for any measurable PDF prior `f` with finite first moment, the nonlinear CMEs induced by
the explicit finite GMM priors `gmmPriorSeq n f C hC K` converge uniformly to `cmeNL f`
on every closed ball in `ℝ^m`. -/
public theorem cme_uniform_balls_gmm_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun K : ℕ =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal
            ‖cmeNL m n S hS Φ f y - cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) y‖)
      atTop (𝓝 0) :=
  cme_uniform_balls_NL m n S hS Φ hΦ f hpdf hfmom (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC) (hw_gmmPriorSeq n f hfm hpdf hfmom C hC) r hr

/-- **End-to-end full-vector `L^q` convergence for globally bounded measurable `Φ`**:
uses only a finite *first* moment of `f` for every integer `q ≥ 1`. -/
public theorem cme_Lpow_gmm_NL_of_bounded (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (B : ℝ) (hB : 0 ≤ B) (hΦ_bdd : ∀ h, ‖Φ h‖ ≤ B)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto
      (fun K : ℕ =>
        ∫ y,
          ‖cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) y - cmeNL m n S hS Φ f y‖ ^
            q ∂(obsLawNL m n S hS Φ f))
      atTop (𝓝 0) :=
  cme_Lpow_NL_of_bounded m n S hS Φ hΦ B hB hΦ_bdd f hpdf hfmom (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC) (hw_gmmPriorSeq n f hfm hpdf hfmom C hC) hq

/-- **End-to-end asymptotic MSE optimality for globally bounded measurable `Φ`**. -/
public theorem cme_mse_gmm_NL_of_bounded (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (B : ℝ) (hB : 0 ≤ B) (hΦ_bdd : ∀ h, ‖Φ h‖ ≤ B)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    Tendsto
      (fun K : ℕ =>
        ∫ p, ‖cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ f))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ f p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ f))) :=
  cme_mse_NL_of_bounded m n S hS Φ hΦ B hB hΦ_bdd f hpdf hfmom hfmom2 (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC) (hw_gmmPriorSeq n f hfm hpdf hfmom C hC)

/-- **End-to-end full-vector `L^q` convergence for coercive + affine-growth measurable `Φ`**. -/
public theorem cme_Lpow_gmm_NL_of_coercive (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΦ_coerc : ∀ h, c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) {q : ℕ} (hq : 1 ≤ q)
    (hfmom_q : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * f h) volume) :
    Tendsto
      (fun K : ℕ =>
        ∫ y,
          ‖cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) y - cmeNL m n S hS Φ f y‖ ^
            q ∂(obsLawNL m n S hS Φ f))
      atTop (𝓝 0) :=
  cme_Lpow_NL_of_coercive m n S hS Φ hΦ L B hL hB hΦ_upper c₁ c₂ hc₁ hc₂ hΦ_coerc f hpdf hfmom
    (gmmPriorSeq n f C hC) (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf hfmom C hC) hq hfmom_q

/-- **End-to-end asymptotic MSE optimality for coercive + affine-growth measurable `Φ`**. -/
public theorem cme_mse_gmm_NL_of_coercive (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΦ_coerc : ∀ h, c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    Tendsto
      (fun K : ℕ =>
        ∫ p, ‖cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ f))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ f p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ f))) :=
  cme_mse_NL_of_coercive m n S hS Φ hΦ L B hL hB hΦ_upper c₁ c₂ hc₁ hc₂ hΦ_coerc f hpdf hfmom
    hfmom2 (gmmPriorSeq n f C hC) (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf hfmom C hC)

/-- **End-to-end locally uniform convergence of the radially clipped nonlinear GMM-CME**. -/
public theorem clipped_cme_uniform_balls_gmm_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun K : ℕ =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal
            ‖cmeNL m n S hS Φ f y - ballClip R (cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) y)‖)
      atTop (𝓝 0) :=
  clipped_cme_uniform_balls_NL m n S hS Φ hΦ R hR f hpdf hsupp (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf (integrable_norm_mul_of_support_in_ball_e2e R f hpdf hsupp) C hC)
    r hr

/-- **End-to-end full-vector `L^q` convergence of the radially clipped nonlinear GMM-CME**. -/
public theorem clipped_cme_Lpow_gmm_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto
      (fun K : ℕ =>
        ∫ y,
          ‖ballClip R (cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) y) - cmeNL m n S hS Φ f y‖ ^
            q ∂(obsLawNL m n S hS Φ f))
      atTop (𝓝 0) :=
  clipped_cme_Lpow_NL m n S hS Φ hΦ R hR f hpdf hsupp (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf (integrable_norm_mul_of_support_in_ball_e2e R f hpdf hsupp) C hC)
    hq

/-- **End-to-end asymptotic MSE optimality of the radially clipped nonlinear GMM-CME**. -/
public theorem clipped_cme_mse_gmm_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    Tendsto
      (fun K : ℕ =>
        ∫ p,
          ‖ballClip R (cmeNL m n S hS Φ (gmmPriorSeq n f C hC K) p.2) - p.1‖ ^
            2 ∂(jointLawNL m n S hS Φ f))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ f p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ f))) :=
  clipped_cme_mse_NL m n S hS Φ hΦ R hR f hpdf hsupp (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf (integrable_norm_mul_of_support_in_ball_e2e R f hpdf hsupp) C hC)

end NonlinearEndToEnd

/-! ## General Likelihood Kernels (`IsLikelihoodKernel` / `IsProbLikelihood`) -/

section GeneralLikelihoodEndToEnd

/-- **End-to-end locally uniform CME convergence for any `IsLikelihoodKernel`**. -/
public theorem cme_uniform_balls_gmm_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun K : ℕ =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal
            ‖cmeGen m n p f y - cmeGen m n p (gmmPriorSeq n f C hC K) y‖)
      atTop (𝓝 0) :=
  cme_uniform_balls_Gen m n p hp f hpdf hfmom (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC) (hw_gmmPriorSeq n f hfm hpdf hfmom C hC) r hr

/-- **End-to-end unclipped `L^q` convergence for any `IsProbLikelihood`** given a dominating
envelope `B_dom`. -/
public theorem cme_Lpow_gmm_Gen_of_dom (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) {q : ℕ} (hq : 1 ≤ q)
    (B_dom : EuclideanSpace ℝ (Fin m) → ℝ)
    (hB_int : Integrable (fun y => B_dom y ^ q) (obsLawGen m n p f))
    (hB_f : ∀ y, ‖cmeGen m n p f y‖ ≤ B_dom y)
    (hB_fK : ∀ᶠ K in atTop, ∀ y, ‖cmeGen m n p (gmmPriorSeq n f C hC K) y‖ ≤ B_dom y) :
    Tendsto
      (fun K : ℕ =>
        ∫ y,
          ‖cmeGen m n p (gmmPriorSeq n f C hC K) y - cmeGen m n p f y‖ ^
            q ∂(obsLawGen m n p f))
      atTop (𝓝 0) :=
  cme_Lpow_Gen_of_dom m n p hp f hpdf hfmom (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC) (hw_gmmPriorSeq n f hfm hpdf hfmom C hC) hq B_dom hB_int
    hB_f hB_fK

/-- **End-to-end unclipped asymptotic MSE optimality for any `IsProbLikelihood`** given a
square-integrable dominating envelope `B_dom`. -/
public theorem cme_mse_gmm_Gen_of_dom (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * f h) volume)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (B_dom : EuclideanSpace ℝ (Fin m) → ℝ)
    (hB_int : Integrable (fun y => B_dom y ^ 2) (obsLawGen m n p f))
    (hB_f : ∀ y, ‖cmeGen m n p f y‖ ≤ B_dom y)
    (hB_fK : ∀ᶠ K in atTop, ∀ y, ‖cmeGen m n p (gmmPriorSeq n f C hC K) y‖ ≤ B_dom y) :
    Tendsto
      (fun K : ℕ =>
        ∫ q, ‖cmeGen m n p (gmmPriorSeq n f C hC K) q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p f))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p f q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p f))) :=
  cme_mse_Gen_of_dom m n p hp f hpdf hfmom hfmom2 (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC) (hw_gmmPriorSeq n f hfm hpdf hfmom C hC) B_dom hB_int
    hB_f hB_fK

/-- **End-to-end locally uniform convergence of the radially clipped general-likelihood GMM-CME**. -/
public theorem clipped_cme_uniform_balls_gmm_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun K : ℕ =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal
            ‖cmeGen m n p f y - ballClip R (cmeGen m n p (gmmPriorSeq n f C hC K) y)‖)
      atTop (𝓝 0) :=
  clipped_cme_uniform_balls_Gen m n p hp R hR f hpdf hsupp (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf (integrable_norm_mul_of_support_in_ball_e2e R f hpdf hsupp) C hC)
    r hr

/-- **End-to-end full-vector `L^q` convergence of the radially clipped general-likelihood GMM-CME**. -/
public theorem clipped_cme_Lpow_gmm_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) {q : ℕ} (hq : 1 ≤ q) :
    Tendsto
      (fun K : ℕ =>
        ∫ y,
          ‖ballClip R (cmeGen m n p (gmmPriorSeq n f C hC K) y) - cmeGen m n p f y‖ ^
            q ∂(obsLawGen m n p f))
      atTop (𝓝 0) :=
  clipped_cme_Lpow_Gen m n p hp R hR f hpdf hsupp (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf (integrable_norm_mul_of_support_in_ball_e2e R f hpdf hsupp) C hC)
    hq

/-- **End-to-end asymptotic MSE optimality of the radially clipped general-likelihood GMM-CME**. -/
public theorem clipped_cme_mse_gmm_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hpdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    Tendsto
      (fun K : ℕ =>
        ∫ q,
          ‖ballClip R (cmeGen m n p (gmmPriorSeq n f C hC K) q.2) - q.1‖ ^
            2 ∂(jointLawGen m n p f))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p f q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p f))) :=
  clipped_cme_mse_Gen m n p hp R hR f hpdf hsupp (gmmPriorSeq n f C hC)
    (isPdf_gmmPriorSeq n f hpdf C hC)
    (hw_gmmPriorSeq n f hfm hpdf (integrable_norm_mul_of_support_in_ball_e2e R f hpdf hsupp) C hC)

end GeneralLikelihoodEndToEnd
