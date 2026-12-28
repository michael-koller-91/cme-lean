module

public import Definitions
public import Main
public import WeightedL1ApproxByGMM
public import UniformApproxByGMM
import Mathlib.Analysis.PSeries

/-!
# Counterexamples

This file collects formal counterexamples showing why stronger versions of the main theorems
do not hold:

1. **No uniform GMM approximation (`no_uniform_gmm_approximation`)**:
   In `gmm_density_weighted_L1`, weighted `L¹` convergence cannot be strengthened to uniform
   convergence on `ℝⁿ`. Every finite Gaussian mixture is continuous, so no discontinuous PDF
   (such as the indicator of `[0, 1]` on `ℝ`) can be uniformly approximated by GMMs, even though
   it is a measurable PDF with finite first moment.

2. **No global uniform CME convergence (`no_global_uniform_cme_convergence`)**:
   In `cme_uniform_balls_R`, locally uniform convergence (on every closed ball) cannot be
   strengthened to global uniform convergence on `ℝᵐ`, even for 1D Gaussian priors satisfying
   all hypotheses of `cme_uniform_balls_R` (`IsPdf`, finite first moment, and weighted `L¹`
   convergence): for `H ~ N(0, v)` and `Y = H + N` with `N ~ N(0, 1)`, the CME is linear,
   `ĥ(y) = (v / (v + 1)) • y`, so two Gaussians with distinct variances differ linearly in `y`
   and their difference is unbounded on `ℝ`.

   The same family also yields `no_global_uniform_cme_inv` for `cme_uniform_balls_inv`, since
   `N(0, 1 + 1/(K+1))` converges uniformly on all of `ℝ` to `N(0, 1)`.
-/

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped ENNReal

section NoUniformGMM

/-- Every finite Gaussian mixture PDF is continuous. -/
public theorem continuous_gmmPDF (n k : ℕ) (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (μ : Fin k → Fin n → ℝ) : Continuous (gmmPDF n k Cov hC w μ) := by
  unfold gmmPDF
  exact
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (multivariateGaussianPDF_continuous n (μ i) Cov hC)

/-- The indicator function of the unit interval `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
public noncomputable def unitIntervalPDF : EuclideanSpace ℝ (Fin 1) → ℝ :=
  Set.indicator {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} (fun _ => (1 : ℝ))

/-- The set `{x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}` is measurable. -/
private lemma measurableSet_unitIntervalSet :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    EuclideanSpace.proj (0 : Fin 1) |>.continuous
  exact
    (isClosed_le continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet

/-- `unitIntervalPDF` is measurable. -/
public theorem measurable_unitIntervalPDF : Measurable unitIntervalPDF :=
  measurable_const.indicator measurableSet_unitIntervalSet

/-- `unitIntervalPDF` is a probability density function w.r.t. `volume` on
`EuclideanSpace ℝ (Fin 1)`. -/
public theorem isPdf_unitIntervalPDF : IsPdf unitIntervalPDF := by
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x, ?_⟩
  unfold unitIntervalPDF
  change
    ∫ x : EuclideanSpace ℝ (Fin 1),
        Set.indicator {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} 1 x ∂volume =
      1
  rw [integral_indicator_one measurableSet_unitIntervalSet]
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hpre :
    {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} =
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))) ⁻¹'
        Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [Set.mem_Icc]
  rw [hpre]
  have hvol :
    volume
        (((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))) ⁻¹'
          Set.Icc (0 : ℝ) 1) =
      volume (Set.Icc (0 : ℝ) 1) :=
    (hmp2.comp hmp).measure_preimage measurableSet_Icc.nullMeasurableSet
  rw [Measure.real, hvol, Real.volume_Icc]
  norm_num

/-- `unitIntervalPDF` has finite first moment. -/
public theorem integrable_norm_mul_unitIntervalPDF :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * unitIntervalPDF h) volume := by
  have hint := integrable_of_isPdf isPdf_unitIntervalPDF
  have hmeas :
    AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * unitIntervalPDF h) volume :=
    (continuous_norm.measurable.mul measurable_unitIntervalPDF).aestronglyMeasurable
  refine hint.mono' hmeas (Filter.Eventually.of_forall fun h => ?_)
  by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}
  · have hval : unitIntervalPDF h = 1 := Set.indicator_of_mem hh _
    have hnorm_eq : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    have hnorm_le : ‖h‖ ≤ 1 := by
      rw [hnorm_eq, abs_of_nonneg hh.1]
      exact hh.2
    rw [hval, mul_one, Real.norm_of_nonneg (norm_nonneg h)]
    exact hnorm_le
  · have hval : unitIntervalPDF h = 0 := Set.indicator_of_notMem hh _
    simp [hval]

/-- `unitIntervalPDF` is not continuous (it jumps at `0`). -/
public theorem not_continuous_unitIntervalPDF : ¬Continuous unitIntervalPDF := by
  intro hcont
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k =>
    WithLp.toLp 2 (fun _ => -((1 : ℝ) / ((k : ℝ) + 1)))
  have hseq_tend : Tendsto seq atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ k, ‖seq k - 0‖ = (1 : ℝ) / ((k : ℝ) + 1) := by
      intro k
      rw [sub_zero, EuclideanSpace.norm_eq]
      simp [seq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    simp_rw [hnorm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_tend : Tendsto (fun k => unitIntervalPDF (seq k)) atTop (𝓝 (unitIntervalPDF 0)) :=
    (hcont.tendsto 0).comp hseq_tend
  have hf_seq : ∀ k, unitIntervalPDF (seq k) = 0 := by
    intro k
    apply Set.indicator_of_notMem
    intro hh
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ -((1 : ℝ) / ((k : ℝ) + 1)) := hh.1
    linarith
  have hf_zero : unitIntervalPDF 0 = 1 := by
    apply Set.indicator_of_mem
    simp
  simp_rw [hf_seq, hf_zero] at hf_tend
  have : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hf_tend
  norm_num at this

/-- No sequence of continuous functions can converge uniformly to `unitIntervalPDF`. -/
public theorem not_tendstoUniformly_unitIntervalPDF (g : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (hcont : ∀ K, Continuous (g K)) : ¬TendstoUniformly g unitIntervalPDF atTop := by
  intro hunif
  exact
    not_continuous_unitIntervalPDF (hunif.continuous (Filter.Eventually.of_forall hcont).frequently)

/-- **Counterexample to uniform GMM approximation**: there exists a measurable PDF `f` on
`ℝ` with finite first moment such that no sequence of finite Gaussian mixture PDFs (even with
varying component counts, covariances, weights, and locations) converges uniformly to `f`. -/
public theorem no_uniform_gmm_approximation :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsPdf f ∧
        Measurable f ∧
        Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * f h) volume ∧
        ∀ (k : ℕ → ℕ) (Cov : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (hC : ∀ K, (Cov K).PosDef)
          (w : ∀ K, Fin (k K) → ℝ) (μ : ∀ K, Fin (k K) → Fin 1 → ℝ),
          ¬TendstoUniformly (fun K => gmmPDF 1 (k K) (Cov K) (hC K) (w K) (μ K)) f atTop :=
  ⟨unitIntervalPDF, isPdf_unitIntervalPDF, measurable_unitIntervalPDF,
    integrable_norm_mul_unitIntervalPDF, fun k Cov hC w μ =>
    not_tendstoUniformly_unitIntervalPDF _ fun K =>
      continuous_gmmPDF 1 (k K) (Cov K) (hC K) (w K) (μ K)⟩

end NoUniformGMM

section NoGlobalUniformCME

/-- The 1D centered Gaussian PDF `N(0, v)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
public noncomputable def gauss1D (v : ℝ) (hv : 0 < v) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  multivariateGaussianPDF 1 0 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (Matrix.PosDef.smul Matrix.PosDef.one hv)

/-- `gauss1D v hv` is a PDF. -/
public theorem isPdf_gauss1D (v : ℝ) (hv : 0 < v) : IsPdf (gauss1D v hv) := by
  refine ⟨fun x => le_of_lt ?_, ?_⟩
  · unfold gauss1D
    rw [multivariateGaussianPDF_eq]
    refine mul_pos (inv_pos.mpr ?_) (Real.exp_pos _)
    exact
      mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
        (Real.sqrt_pos.mpr (Matrix.PosDef.smul Matrix.PosDef.one hv).det_pos)
  · unfold gauss1D
    have hcast :
      ∀ x : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDF 1 (WithLp.toLp 2 (0 : Fin 1 → ℝ))
            (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Matrix.PosDef.smul Matrix.PosDef.one hv) x =
          multivariateGaussianPDF 1 (0 : Fin 1 → ℝ) (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            (Matrix.PosDef.smul Matrix.PosDef.one hv) x :=
      fun _ => rfl
    exact
      (integral_congr_ae (Filter.Eventually.of_forall fun x => (hcast x).symm)).trans
        (integral_multivariateGaussianPDF_one 1 (WithLp.toLp 2 (0 : Fin 1 → ℝ))
          (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Matrix.PosDef.smul Matrix.PosDef.one hv))

/-- Explicit scalar formula for `gauss1D v hv`. -/
private lemma gauss1D_eq (v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) :
    gauss1D v hv x =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ * Real.exp (-(x 0 ^ 2 / (2 * v))) := by
  unfold gauss1D
  rw [multivariateGaussianPDF_eq]
  have hdet : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = v := by simp
  have hinv : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.inv_eq_left_inv]
    simp [smul_smul, mul_inv_cancel₀ hv.ne']
  rw [hdet, hinv]
  have hq : (v⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x.ofLp ⬝ᵥ x.ofLp = v⁻¹ * x.ofLp 0 ^ 2 := by
    simp [Matrix.mulVec, dotProduct, sq, mul_assoc]
  simp only [sub_zero, hq]
  ring_nf

/-- Explicit formula for the 1D noise density with `S = 1`, `A = 1`. -/
private lemma noiseDens1D_eq (y h : EuclideanSpace ℝ (Fin 1)) :
    noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) y
        h =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - h 0) ^ 2 / 2)) := by
  unfold noiseDensR
  rw [multivariateGaussianPDF_eq]
  simp [dotProduct, sq]

/-- The product `noiseDensR(y, h) * gauss1D v(h)` factors into a positive `h`-independent
constant times a shifted Gaussian `gauss1D (v / (v + 1))` centered at `(v / (v + 1)) * y`. -/
private lemma noiseDens1D_mul_gauss1D (v : ℝ) (hv : 0 < v) (y h : EuclideanSpace ℝ (Fin 1)) :
    let τ := v / (v + 1)
    let hτ : 0 < τ := div_pos hv (by linarith)
    let c :=
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
        Real.exp (-(y 0 ^ 2 / (2 * (v + 1))))
    noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) y
          h *
        gauss1D v hv h =
      c * gauss1D τ hτ (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ))) := by
  intro τ hτ c
  rw [noiseDens1D_eq, gauss1D_eq v hv h, gauss1D_eq τ hτ]
  have hsqrt : Real.sqrt (v + 1) * Real.sqrt τ = Real.sqrt v := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ v + 1)]
    congr 1
    dsimp [τ]
    field_simp
  have hexp :
    -((y 0 - h 0) ^ 2 / 2) + -(h 0 ^ 2 / (2 * v)) =
      -(y 0 ^ 2 / (2 * (v + 1))) + -((h 0 - τ * y 0) ^ 2 / (2 * τ)) := by
    dsimp [τ]
    field_simp
    ring
  have harg :
    (WithLp.toLp 2 (-(τ • (y : Fin 1 → ℝ)) + (h : Fin 1 → ℝ)) : EuclideanSpace ℝ (Fin 1)) 0 =
      h 0 - τ * y 0 := by
    simp [sub_eq_add_neg, add_comm]
  rw [harg]
  dsimp [c]
  have hpi : (2 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
  have hsv : Real.sqrt (v + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hst : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hnorm :
    ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹) =
      (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹) *
        (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹) := by
    rw [← hsqrt]
    field_simp
  calc
    ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - h 0) ^ 2 / 2)) *
          (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ * Real.exp (-(h 0 ^ 2 / (2 * v)))) =
        (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹) *
          (Real.exp (-((y 0 - h 0) ^ 2 / 2)) * Real.exp (-(h 0 ^ 2 / (2 * v)))) :=
      by ring
    _ =
        (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
            ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹) *
          Real.exp (-((y 0 - h 0) ^ 2 / 2) + -(h 0 ^ 2 / (2 * v))) :=
      by rw [hnorm, ← Real.exp_add]
    _ =
        (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
            ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹) *
          (Real.exp (-(y 0 ^ 2 / (2 * (v + 1)))) * Real.exp (-((h 0 - τ * y 0) ^ 2 / (2 * τ)))) :=
      by rw [hexp, Real.exp_add]
    _ =
        ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
          Real.exp (-(y 0 ^ 2 / (2 * (v + 1)))) *
          (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹ *
            Real.exp (-((h 0 - τ * y 0) ^ 2 / (2 * τ)))) :=
      by ring

/-- The centered Gaussian `gauss1D v hv` has zero mean. -/
private lemma integral_gauss1D_smul_eq_zero (v : ℝ) (hv : 0 < v) :
    ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume = 0 := by
  have heven : ∀ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv (-h) = gauss1D v hv h := by
    intro h
    rw [gauss1D_eq, gauss1D_eq]
    simp
  have hneg :
    ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv (-h) • (-h) ∂volume =
      ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume :=
    MeasureTheory.integral_neg_eq_self (fun h : EuclideanSpace ℝ (Fin 1) => gauss1D v hv h • h)
      volume
  have hswap :
    ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume =
      -(∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume) := by
    calc
      ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume =
          ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv (-h) • (-h) ∂volume :=
        hneg.symm
      _ = ∫ h : EuclideanSpace ℝ (Fin 1), -(gauss1D v hv h • h) ∂volume := by
        simp_rw [heven, smul_neg]
      _ = -(∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume) := integral_neg _
  have h2 : (2 : ℝ) • ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hswap
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `gauss1D v hv` has finite first moment. -/
public theorem integrable_norm_mul_gauss1D (v : ℝ) (hv : 0 < v) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * gauss1D v hv h) volume := by
  have hcov := Matrix.PosDef.smul (Matrix.PosDef.one (n := Fin 1) (R := ℝ)) hv
  have hg :=
    integral_gaussian_bounded 1 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hcov
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp) (0 : EuclideanSpace ℝ (Fin 1))
  refine hg.congr (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  congr 1
  unfold gauss1D
  rw [multivariateGaussianPDF_eq, multivariateGaussianPDF_eq]
  simp

/-- For `H ~ N(0, v)` and `Y = H + N` with `N ~ N(0, 1)`, the CME is the linear estimator
`ĥ(y) = (v / (v + 1)) • y`. -/
public theorem cmeR_gauss1D (v : ℝ) (hv : 0 < v) (y : EuclideanSpace ℝ (Fin 1)) :
    cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (gauss1D v hv) y =
      (v / (v + 1)) • y := by
  let τ : ℝ := v / (v + 1)
  let hτ : 0 < τ := div_pos hv (by linarith)
  let c : ℝ :=
    ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
      Real.exp (-(y 0 ^ 2 / (2 * (v + 1))))
  have hc_pos : 0 < c := by
    dsimp [c]
    exact
      mul_pos
        (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _))
          (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))))
        (Real.exp_pos _)
  have hfac :
    ∀ h : EuclideanSpace ℝ (Fin 1),
      noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
            y h *
          gauss1D v hv h =
        c * gauss1D τ hτ (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ))) :=
    noiseDens1D_mul_gauss1D v hv y
  have hpdf_τ := isPdf_gauss1D τ hτ
  have hmeas_τ : Measurable (gauss1D τ hτ) :=
    multivariateGaussianPDF_continuous 1 0 _ _ |>.measurable
  have hfy :
    fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (gauss1D v hv) y =
      c := by
    unfold fyPDFR
    simp_rw [hfac, integral_const_mul]
    rw [integral_toLp_trans 1 (-(τ • (y : Fin 1 → ℝ))) (gauss1D τ hτ) hmeas_τ.aestronglyMeasurable]
    rw [hpdf_τ.2, mul_one]
  unfold cmeR
  rw [hfy]
  have hratio :
    ∀ h : EuclideanSpace ℝ (Fin 1),
      (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            gauss1D v hv h) /
          c =
        gauss1D τ hτ (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ))) := by
    intro h
    rw [hfac h, mul_div_cancel_left₀ _ hc_pos.ne']
  simp_rw [hratio]
  have hshift :
    ∫ h : EuclideanSpace ℝ (Fin 1),
        gauss1D τ hτ (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ))) • h ∂volume =
      ∫ u : EuclideanSpace ℝ (Fin 1), gauss1D τ hτ u • (u + τ • y) ∂volume := by
    have hfun :
      (fun h : EuclideanSpace ℝ (Fin 1) =>
          gauss1D τ hτ (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ))) • h) =
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          (fun u : EuclideanSpace ℝ (Fin 1) => gauss1D τ hτ u • (u + τ • y))
            (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ)))) := by
      funext h
      congr 1
      apply WithLp.ofLp_injective 2
      simp [add_assoc]
    rw [hfun]
    have hmeas_g : Measurable (fun u : EuclideanSpace ℝ (Fin 1) => gauss1D τ hτ u • (u + τ • y)) :=
      hmeas_τ.smul (continuous_id.add continuous_const).measurable
    exact integral_toLp_trans 1 (-(τ • (y : Fin 1 → ℝ))) _ hmeas_g.aestronglyMeasurable
  rw [hshift]
  have hint1 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) => gauss1D τ hτ u • u) volume := by
    have hnm := integrable_norm_mul_gauss1D τ hτ
    refine
      hnm.mono' (hmeas_τ.smul measurable_id).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hpdf_τ.1 u), mul_comm]
  have hint2 : Integrable (fun u : EuclideanSpace ℝ (Fin 1) => gauss1D τ hτ u • (τ • y)) volume :=
    (integrable_of_isPdf hpdf_τ).smul_const (τ • y)
  simp_rw [smul_add]
  rw [integral_add hint1 hint2, integral_gauss1D_smul_eq_zero τ hτ, zero_add]
  rw [integral_smul_const, hpdf_τ.2, one_smul]

/-- **Counterexample to global uniform CME convergence**: for `m = n = 1`, `S = 1`, `A = 1`,
with true prior `f = N(0, 1)` and approximating priors `f_K = N(0, 1 + 1/(K+1))`, every
hypothesis of `cme_uniform_balls_R` holds (`IsPdf`, finite first moment, and weighted `L¹`
convergence), yet the CMEs `cmeR ... (f_K)` do **not** converge uniformly on all of `ℝ` to
`cmeR ... f`. -/
public theorem no_global_uniform_cme_convergence :
    ∃ (fh : EuclideanSpace ℝ (Fin 1) → ℝ) (fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsPdf fh ∧
        Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume ∧
        (∀ K, IsPdf (fhK K)) ∧
        (∀ ε > 0,
          ∃ K₀ : ℕ,
            ∀ K ≥ K₀,
              ∫⁻ h : EuclideanSpace ℝ (Fin 1),
                  ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
                ENNReal.ofReal ε) ∧
        ¬TendstoUniformly
            (fun K =>
              cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K))
            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) fh)
            atTop := by
  let vK : ℕ → ℝ := fun K => 1 + (1 : ℝ) / ((K : ℝ) + 1)
  have hvK_pos : ∀ K, 0 < vK K := fun K => by
    dsimp [vK]; positivity
  have hvK_le : ∀ K, vK K ≤ 2 := fun K => by
    dsimp [vK]
    have h1 : (1 : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) K]
    linarith
  have hvK_ge : ∀ K, 1 ≤ vK K := fun K => by
    dsimp [vK]
    linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((K : ℝ) + 1) by positivity]
  let fh : EuclideanSpace ℝ (Fin 1) → ℝ := gauss1D 1 zero_lt_one
  let fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun K => gauss1D (vK K) (hvK_pos K)
  refine
    ⟨fh, fhK, isPdf_gauss1D 1 zero_lt_one, integrable_norm_mul_gauss1D 1 zero_lt_one, fun K =>
      isPdf_gauss1D (vK K) (hvK_pos K), ?_, ?_⟩
  · -- Weighted L¹ convergence by DCT with dominator `2 * (1 + ‖h‖) * gauss1D 2`.
    have hbound_int :
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => 2 * (1 + ‖h‖) * gauss1D 2 (by norm_num) h)
        volume := by
      have h1 := (integrable_of_isPdf (isPdf_gauss1D 2 (by norm_num))).const_mul 2
      have h2 := (integrable_norm_mul_gauss1D 2 (by norm_num)).const_mul 2
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun h => ?_)
      simp [Pi.add_apply]; ring
    have hgauss_le :
      ∀ (v : ℝ) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (h : EuclideanSpace ℝ (Fin 1)),
        gauss1D v (by linarith) h ≤ Real.sqrt 2 * gauss1D 2 (by norm_num) h := by
      intro v hv1 hv2 h
      rw [gauss1D_eq v (by linarith) h, gauss1D_eq 2 (by norm_num) h]
      have hexp : Real.exp (-(h 0 ^ 2 / (2 * v))) ≤ Real.exp (-(h 0 ^ 2 / (2 * 2))) := by
        apply Real.exp_le_exp.mpr
        have hsq : 0 ≤ h 0 ^ 2 := sq_nonneg _
        have hdiv : h 0 ^ 2 / (2 * 2) ≤ h 0 ^ 2 / (2 * v) := by
          exact div_le_div_of_nonneg_left hsq (by linarith) (by linarith)
        linarith
      have hpi_pos : 0 < (2 * Real.pi) ^ ((1 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _
      have hsv_ge : (1 : ℝ) ≤ Real.sqrt v := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt hv1
      have hcoeff :
        ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ ≤
          Real.sqrt 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2)⁻¹ := by
        have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hpi : (2 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 := hpi_pos.ne'
        have hcancel :
          Real.sqrt 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2)⁻¹ =
            ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by
          field_simp
        rw [hcancel]
        exact inv_anti₀ hpi_pos (by nlinarith)
      have hmul :=
        mul_le_mul hcoeff hexp (Real.exp_pos _).le
          (mul_nonneg (Real.sqrt_nonneg _)
            (inv_nonneg.mpr (mul_nonneg hpi_pos.le (Real.sqrt_nonneg _))))
      linarith [hmul,
        show
          Real.sqrt 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2)⁻¹ *
              Real.exp (-(h 0 ^ 2 / (2 * 2))) =
            Real.sqrt 2 *
              (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2)⁻¹ * Real.exp (-(h 0 ^ 2 / (2 * 2))))
          by ring]
    have hdom_int :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h)
        volume := by
      refine (hbound_int.const_mul (Real.sqrt 2)).congr (Filter.Eventually.of_forall fun h => ?_)
      ring
    have hconv :
      Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume) atTop
        (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 1), (0 : ℝ) ∂volume by simp]
      refine
        tendsto_integral_of_dominated_convergence
          (fun h => (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h) ?_ hdom_int ?_ ?_
      · intro K
        exact
          ((continuous_const.add continuous_norm).mul
              ((multivariateGaussianPDF_continuous 1 0 _ _).sub
                  (multivariateGaussianPDF_continuous 1 0 _ _)).abs).aestronglyMeasurable
      · intro K
        refine Filter.Eventually.of_forall fun h => ?_
        have hnn1 : 0 ≤ fh h := (isPdf_gauss1D 1 zero_lt_one).1 h
        have hnn2 : 0 ≤ fhK K h := (isPdf_gauss1D (vK K) (hvK_pos K)).1 h
        have habs : |fh h - fhK K h| ≤ fh h + fhK K h := by
          rw [abs_le]
          constructor <;> linarith
        have h1 : fh h ≤ Real.sqrt 2 * gauss1D 2 (by norm_num) h :=
          hgauss_le 1 le_rfl (by norm_num) h
        have h2 : fhK K h ≤ Real.sqrt 2 * gauss1D 2 (by norm_num) h :=
          hgauss_le (vK K) (hvK_ge K) (hvK_le K) h
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
        calc
          (1 + ‖h‖) * |fh h - fhK K h| ≤ (1 + ‖h‖) * (fh h + fhK K h) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
          _ ≤ (1 + ‖h‖) * (2 * Real.sqrt 2 * gauss1D 2 (by norm_num) h) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h := by ring
      · refine Filter.Eventually.of_forall fun h => ?_
        have hvK_tend : Tendsto vK atTop (𝓝 1) := by
          dsimp [vK]
          simpa [one_div] using
            (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        have hfg : Tendsto (fun K => fhK K h) atTop (𝓝 (fh h)) := by
          simp_rw [show
              ∀ K,
                fhK K h =
                  ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (vK K))⁻¹ *
                    Real.exp (-(h 0 ^ 2 / (2 * vK K)))
              from fun K => gauss1D_eq (vK K) (hvK_pos K) h,
            show
              fh h =
                ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 1)⁻¹ * Real.exp (-(h 0 ^ 2 / (2 * 1)))
              from gauss1D_eq 1 zero_lt_one h]
          refine Tendsto.mul ?_ ?_
          · exact
              Tendsto.inv₀
                (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hvK_tend))
                (mul_ne_zero (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
                  (by simp))
          · exact
              Real.continuous_exp.continuousAt.tendsto.comp
                (((tendsto_const_nhds.div (tendsto_const_nhds.mul hvK_tend) (by norm_num))).neg)
        have habs_tend : Tendsto (fun K => |fh h - fhK K h|) atTop (𝓝 0) := by
          simpa [sub_self] using ((tendsto_const_nhds (x := fh h)).sub hfg).abs
        simpa using tendsto_const_nhds.mul habs_tend
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hconv ε hε)
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_int :
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h|) volume := by
      refine
        hdom_int.mono'
          (((continuous_const.add continuous_norm).mul
              ((multivariateGaussianPDF_continuous 1 0 _ _).sub
                  (multivariateGaussianPDF_continuous 1 0 _ _)).abs).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun h => ?_)
      have hnn1 : 0 ≤ fh h := (isPdf_gauss1D 1 zero_lt_one).1 h
      have hnn2 : 0 ≤ fhK K h := (isPdf_gauss1D (vK K) (hvK_pos K)).1 h
      have habs : |fh h - fhK K h| ≤ fh h + fhK K h := by
        rw [abs_le]; constructor <;> linarith
      have h1 := hgauss_le 1 le_rfl (by norm_num) h
      have h2 := hgauss_le (vK K) (hvK_ge K) (hvK_le K) h
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      calc
        (1 + ‖h‖) * |fh h - fhK K h| ≤ (1 + ‖h‖) * (fh h + fhK K h) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ (1 + ‖h‖) * (2 * Real.sqrt 2 * gauss1D 2 (by norm_num) h) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h := by ring
    have hnn : 0 ≤ᵐ[volume] fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h| :=
      Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hK_int hnn]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
    have hdist := hK₀ K hK
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun h => mul_nonneg (by positivity) (abs_nonneg _))] at hdist
    exact hdist
  · -- Not uniformly convergent: for every K, the difference is a nonzero linear map.
    intro hunif
    obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one).exists
    have hslope_pos : 0 < vK K / (vK K + 1) - (1 : ℝ) / ((1 : ℝ) + 1) := by
      have hvgt : 1 < vK K := by
        dsimp [vK]
        linarith [show (0 : ℝ) < (1 : ℝ) / ((K : ℝ) + 1) by positivity]
      have h1 : (0 : ℝ) < vK K + 1 := by linarith
      rw [sub_pos]
      rw [div_lt_div_iff₀ (by norm_num) h1]
      linarith
    let slope : ℝ := vK K / (vK K + 1) - (1 : ℝ) / ((1 : ℝ) + 1)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 2 / slope)
    have hbd := hK y
    rw [cmeR_gauss1D 1 zero_lt_one y, cmeR_gauss1D (vK K) (hvK_pos K) y] at hbd
    rw [dist_eq_norm, ← sub_smul, norm_smul] at hbd
    have hnorm_y : ‖y‖ = 2 / slope := by
      rw [EuclideanSpace.norm_eq]
      simp only [y, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
      rw [abs_of_pos (show 0 < slope from hslope_pos)]
    have hnorm_slope : ‖(1 : ℝ) / ((1 : ℝ) + 1) - vK K / (vK K + 1)‖ = slope := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hslope_pos]
    rw [hnorm_slope, hnorm_y, mul_div_cancel₀ _ hslope_pos.ne'] at hbd
    linarith

/-- Elementary uniform bound between `gauss1D 1` and `gauss1D v` for `v ≥ 1`:
`|gauss1D 1 x - gauss1D v x| ≤ 2 * (2π)^(-1/2) * (v - 1)` for all `x`. -/
private lemma abs_gauss1D_one_sub_le (v : ℝ) (hv : 1 ≤ v) (x : EuclideanSpace ℝ (Fin 1)) :
    |gauss1D 1 zero_lt_one x - gauss1D v (by linarith) x| ≤
      2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (v - 1) := by
  have hv_pos : 0 < v := by linarith
  have hpi_pos : 0 < (2 * Real.pi) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _
  let c₀ : ℝ := ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hpi_pos
  rw [gauss1D_eq 1 zero_lt_one x, gauss1D_eq v hv_pos x]
  simp only [Real.sqrt_one, mul_one]
  let t : ℝ := x 0 ^ 2 / (2 * v)
  have ht_nn : 0 ≤ t := by
    dsimp [t]; positivity
  have hvt : x 0 ^ 2 / 2 = v * t := by
    dsimp [t]
    field_simp
  rw [hvt]
  change
    |c₀ * Real.exp (-(v * t)) - ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ * Real.exp (-t)| ≤
      2 * c₀ * (v - 1)
  have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hsv_ge : 1 ≤ Real.sqrt v := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hv
  have hrewrite :
    c₀ * Real.exp (-(v * t)) - (c₀ * (Real.sqrt v)⁻¹) * Real.exp (-t) =
      c₀ * ((Real.exp (-(v * t)) - Real.exp (-t)) + (1 - (Real.sqrt v)⁻¹) * Real.exp (-t)) := by
    ring
  have hinv : ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ = c₀ * (Real.sqrt v)⁻¹ := by
    dsimp [c₀]; rw [_root_.mul_inv_rev, mul_comm]
  rw [hinv, hrewrite, abs_mul, abs_of_pos hc₀_pos]
  -- Term 1: `|exp(-v*t) - exp(-t)| = exp(-t) * (1 - exp(-(v-1)*t)) ≤ v - 1`
  have hterm1 : |Real.exp (-(v * t)) - Real.exp (-t)| ≤ v - 1 := by
    have hle : Real.exp (-(v * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have hfact :
      Real.exp (-t) - Real.exp (-(v * t)) = Real.exp (-t) * (1 - Real.exp (-((v - 1) * t))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    rw [hfact]
    have h1 : 1 - Real.exp (-((v - 1) * t)) ≤ (v - 1) * t := by
      linarith [Real.add_one_le_exp (-((v - 1) * t))]
    have h2 : Real.exp (-t) * t ≤ 1 := by
      have hexp_t : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc
        Real.exp (-t) * t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_left hexp_t (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-t) * (1 - Real.exp (-((v - 1) * t))) ≤ Real.exp (-t) * ((v - 1) * t) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (v - 1) * (Real.exp (-t) * t) := by ring
      _ ≤ (v - 1) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = v - 1 := mul_one _
  -- Term 2: `|(1 - (√v)⁻¹) * exp(-t)| ≤ 1 - v⁻¹ ≤ v - 1`
  have hterm2 : |(1 - (Real.sqrt v)⁻¹) * Real.exp (-t)| ≤ v - 1 := by
    have hinv_le : (Real.sqrt v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsv_ge
    have hnn : 0 ≤ (1 - (Real.sqrt v)⁻¹) * Real.exp (-t) :=
      mul_nonneg (sub_nonneg.mpr hinv_le) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsqrt_le : Real.sqrt v ≤ v := by
      have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
      nlinarith
    have hsub_le : 1 - (Real.sqrt v)⁻¹ ≤ v - 1 := by
      have h1 : v⁻¹ ≤ (Real.sqrt v)⁻¹ := inv_anti₀ hsv_pos hsqrt_le
      have h2 : 1 - v⁻¹ = (v - 1) / v := by field_simp
      have h3 : (v - 1) / v ≤ v - 1 := div_le_self (by linarith) hv
      linarith
    calc
      (1 - (Real.sqrt v)⁻¹) * Real.exp (-t) ≤ (1 - (Real.sqrt v)⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr hinv_le)
      _ = 1 - (Real.sqrt v)⁻¹ := mul_one _
      _ ≤ v - 1 := hsub_le
  have hsum :
    |(Real.exp (-(v * t)) - Real.exp (-t)) + (1 - (Real.sqrt v)⁻¹) * Real.exp (-t)| ≤
      2 * (v - 1) := by
    calc
      |(Real.exp (-(v * t)) - Real.exp (-t)) + (1 - (Real.sqrt v)⁻¹) * Real.exp (-t)| ≤
          |Real.exp (-(v * t)) - Real.exp (-t)| + |(1 - (Real.sqrt v)⁻¹) * Real.exp (-t)| :=
        abs_add_le _ _
      _ ≤ (v - 1) + (v - 1) := add_le_add hterm1 hterm2
      _ = 2 * (v - 1) := by ring
  calc
    c₀ * |(Real.exp (-(v * t)) - Real.exp (-t)) + (1 - (Real.sqrt v)⁻¹) * Real.exp (-t)| ≤
        c₀ * (2 * (v - 1)) :=
      mul_le_mul_of_nonneg_left hsum hc₀_pos.le
    _ = 2 * c₀ * (v - 1) := by ring

/-- **Counterexample to global uniform CME convergence (invertible case)**: for `n = 1`, `S = 1`,
`A = 1`, with true prior `f = N(0, 1)` and approximating priors `f_K = N(0, 1 + 1/(K+1))`, every
hypothesis of `cme_uniform_balls_inv` holds (`IsUnit A.det`, `IsPdf`, `Continuous`, and global
uniform convergence `|f x - f_K x| < ε`), yet the CMEs `cme ... (f_K)` do **not** converge
uniformly on all of `ℝ` to `cme ... f`. -/
public theorem no_global_uniform_cme_inv :
    ∃ (fh : EuclideanSpace ℝ (Fin 1) → ℝ) (fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ).det ∧
        IsPdf fh ∧
        Continuous fh ∧
        (∀ K, IsPdf (fhK K)) ∧
        (∀ K, Continuous (fhK K)) ∧
        (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε) ∧
        ¬TendstoUniformly
            (fun K =>
              cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
                (fhK K))
            (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
              fh)
            atTop := by
  let vK : ℕ → ℝ := fun K => 1 + (1 : ℝ) / ((K : ℝ) + 1)
  have hvK_pos : ∀ K, 0 < vK K := fun K => by
    dsimp [vK]; positivity
  have hvK_ge : ∀ K, 1 ≤ vK K := fun K => by
    dsimp [vK]
    linarith [show (0 : ℝ) ≤ (1 : ℝ) / ((K : ℝ) + 1) by positivity]
  let fh : EuclideanSpace ℝ (Fin 1) → ℝ := gauss1D 1 zero_lt_one
  let fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun K => gauss1D (vK K) (hvK_pos K)
  refine
    ⟨fh, fhK, by simp, isPdf_gauss1D 1 zero_lt_one, multivariateGaussianPDF_continuous 1 0 _ _,
      fun K => isPdf_gauss1D (vK K) (hvK_pos K), fun K =>
      multivariateGaussianPDF_continuous 1 0 _ _, ?_, ?_⟩
  · -- Global uniform convergence via `abs_gauss1D_one_sub_le`.
    intro ε hε
    let C : ℝ := 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹
    have hC_pos : 0 < C := by
      dsimp [C]
      positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C / ε)
    refine ⟨K₀, fun K hK x => ?_⟩
    have hbd := abs_gauss1D_one_sub_le (vK K) (hvK_ge K) x
    have hvsub : vK K - 1 = (1 : ℝ) / ((K : ℝ) + 1) := by
      dsimp [vK]; ring
    rw [hvsub] at hbd
    have hlt : C * ((1 : ℝ) / ((K : ℝ) + 1)) < ε := by
      have hK_real : C / ε < (K : ℝ) + 1 := by
        have : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hK_real
      linarith
    exact lt_of_le_of_lt hbd hlt
  · -- Not uniformly convergent: for every K, the difference is a nonzero linear map.
    intro hunif
    obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one).exists
    have hslope_pos : 0 < vK K / (vK K + 1) - (1 : ℝ) / ((1 : ℝ) + 1) := by
      have hvgt : 1 < vK K := by
        dsimp [vK]
        linarith [show (0 : ℝ) < (1 : ℝ) / ((K : ℝ) + 1) by positivity]
      have h1 : (0 : ℝ) < vK K + 1 := by linarith
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) h1]
      linarith
    let slope : ℝ := vK K / (vK K + 1) - (1 : ℝ) / ((1 : ℝ) + 1)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 2 / slope)
    have hbd := hK y
    change
      dist
          (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
            fh y)
          (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
            (fhK K) y) <
        1 at hbd
    rw [cmeR_gauss1D 1 zero_lt_one y, cmeR_gauss1D (vK K) (hvK_pos K) y] at hbd
    rw [dist_eq_norm, ← sub_smul, norm_smul] at hbd
    have hnorm_y : ‖y‖ = 2 / slope := by
      rw [EuclideanSpace.norm_eq]
      simp only [y, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
      rw [abs_of_pos hslope_pos]
    have hnorm_slope : ‖(1 : ℝ) / ((1 : ℝ) + 1) - vK K / (vK K + 1)‖ = slope := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hslope_pos]
    rw [hnorm_slope, hnorm_y, mul_div_cancel₀ _ hslope_pos.ne'] at hbd
    linarith

end NoGlobalUniformCME

section NoUniformGMMContinuous

/-- Half-width of the `k`-th triangular spike: `r_k = (1/2)^(k+2) ≤ 1/4`. -/
@[expose]
public noncomputable def spikeRadius (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 2)

private lemma spikeRadius_pos (k : ℕ) : 0 < spikeRadius k := by
  unfold spikeRadius; positivity

private lemma spikeRadius_le_quarter (k : ℕ) : spikeRadius k ≤ 1 / 4 := by
  unfold spikeRadius
  calc
    (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by rw [pow_add]
    _ ≤ 1 * (1 / 2 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 4 := by norm_num

/-- The `k`-th triangular tent spike centered at `k + 1` with height `2` and half-width
`spikeRadius k = (1/2)^(k+2)`. -/
@[expose]
public noncomputable def spikeTerm (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (2 * (1 - |x 0 - ((k : ℝ) + 1)| / spikeRadius k))

private lemma spikeTerm_nonneg (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ spikeTerm k x :=
  le_max_left _ _

private lemma spikeTerm_continuous (k : ℕ) : Continuous (spikeTerm k) := by
  unfold spikeTerm
  have hx : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  exact
    continuous_const.max
      (continuous_const.mul (continuous_const.sub (((hx.sub continuous_const).abs).div_const _)))

private lemma spikeTerm_eq_zero_of_ge (k : ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : spikeRadius k ≤ |x 0 - ((k : ℝ) + 1)|) : spikeTerm k x = 0 := by
  unfold spikeTerm
  apply max_eq_left
  have hdiv : 1 ≤ |x 0 - ((k : ℝ) + 1)| / spikeRadius k := (one_le_div (spikeRadius_pos k)).mpr hx
  linarith

private lemma spikeTerm_center (k : ℕ) :
    spikeTerm k (WithLp.toLp 2 (fun _ => ((k : ℝ) + 1))) = 2 := by
  unfold spikeTerm
  simp

private lemma spikeTerm_eq_zero_of_ne (j k : ℕ) (hjk : j ≠ k) (x : EuclideanSpace ℝ (Fin 1))
    (hx : |x 0 - ((k : ℝ) + 1)| ≤ 1 / 2) : spikeTerm j x = 0 := by
  apply spikeTerm_eq_zero_of_ge
  have hdist : (1 : ℝ) ≤ |((j : ℝ) + 1) - ((k : ℝ) + 1)| := by
    have : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have hne : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast hjk
      have h1 : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast h1
    simpa [sub_eq_add_neg, add_assoc] using this
  have htri : |((j : ℝ) + 1) - ((k : ℝ) + 1)| ≤ |x 0 - ((j : ℝ) + 1)| + |x 0 - ((k : ℝ) + 1)| := by
    have := abs_sub_le ((j : ℝ) + 1) (x 0) ((k : ℝ) + 1)
    rwa [abs_sub_comm ((j : ℝ) + 1) (x 0)] at this
  linarith [spikeRadius_le_quarter j]

/-- Continuous PDF on `ℝ` with disjoint triangular spikes of height `2` centered at `k + 1`. -/
@[expose]
public noncomputable def spikePDF : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => ∑' k : ℕ, spikeTerm k x

private lemma spikePDF_eq_of_near (k : ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : |x 0 - ((k : ℝ) + 1)| ≤ 1 / 2) : spikePDF x = spikeTerm k x := by
  unfold spikePDF
  exact tsum_eq_single k (fun j hjk => spikeTerm_eq_zero_of_ne j k hjk x hx)

private lemma spikePDF_eq_zero_of_far (x : EuclideanSpace ℝ (Fin 1))
    (hfar : ∀ k : ℕ, 1 / 4 ≤ |x 0 - ((k : ℝ) + 1)|) : spikePDF x = 0 := by
  unfold spikePDF
  have hzero : ∀ k : ℕ, spikeTerm k x = 0 := fun k =>
    spikeTerm_eq_zero_of_ge k x (by linarith [spikeRadius_le_quarter k, hfar k])
  simp [hzero]

/-- `spikePDF` is nonnegative everywhere. -/
public theorem spikePDF_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ spikePDF x :=
  tsum_nonneg fun k => spikeTerm_nonneg k x

/-- `spikePDF` is continuous on all of `ℝ` (locally equal to at most one tent). -/
public theorem continuous_spikePDF : Continuous spikePDF := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hnear : ∃ k : ℕ, |x₀ 0 - ((k : ℝ) + 1)| < 1 / 2
  · obtain ⟨k, hk⟩ := hnear
    have hcont_at : ContinuousAt (spikeTerm k) x₀ := (spikeTerm_continuous k).continuousAt
    refine hcont_at.congr ?_
    have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in 𝓝 x₀, |x 0 - ((k : ℝ) + 1)| < 1 / 2 := by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => |x 0 - ((k : ℝ) + 1)|) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub continuous_const).abs
      exact hc.continuousAt.eventually (gt_mem_nhds hk)
    filter_upwards [hev] with x hx
    exact (spikePDF_eq_of_near k x hx.le).symm
  · push Not at hnear
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    -- Every point within `1/4` of `x₀` has distance `≥ 1/4` from every `k + 1`.
    have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in 𝓝 x₀, |x 0 - x₀ 0| < 1 / 4 := by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => |x 0 - x₀ 0|) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub continuous_const).abs
      exact hc.continuousAt.eventually (gt_mem_nhds (by simp : |x₀ 0 - x₀ 0| < 1 / 4))
    filter_upwards [hev] with x hx
    symm
    apply spikePDF_eq_zero_of_far
    intro k
    have htri : |x₀ 0 - ((k : ℝ) + 1)| ≤ |x₀ 0 - x 0| + |x 0 - ((k : ℝ) + 1)| := abs_sub_le _ _ _
    rw [abs_sub_comm (x₀ 0) (x 0)] at htri
    linarith [hnear k]

/-- Exact integral of a single tent spike on `ℝ`: `∫ spikeTerm k = 2 * spikeRadius k = (1/2)^(k+1)`. -/
private lemma integral_spikeTerm (k : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume = (1 / 2 : ℝ) ^ (k + 1) := by
  let c : ℝ := (k : ℝ) + 1
  let r : ℝ := spikeRadius k
  have hr : 0 < r := spikeRadius_pos k
  let g1 : ℝ → ℝ := fun t => max 0 (2 * (1 - |t - c| / r))
  have hmp1 : MeasurePreserving (@WithLp.ofLp 2 (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have hmp2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume := hmp2.comp hmp1
  have hcast : ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume = ∫ t : ℝ, g1 t ∂volume := by
    have heq : spikeTerm k = fun x => g1 (e x) := by
      funext x; rfl
    rw [heq]
    exact hmp.integral_comp' (g := g1)
  rw [hcast]
  have hshift : ∫ t : ℝ, g1 t ∂volume = ∫ u : ℝ, max 0 (2 * (1 - |u| / r)) ∂volume := by
    have := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) g1 c
    simpa [g1, sub_eq_add_neg] using this.symm
  rw [hshift]
  have hsupp :
    ∫ u : ℝ, max 0 (2 * (1 - |u| / r)) ∂volume =
      ∫ u in Set.Icc (-r) r, max 0 (2 * (1 - |u| / r)) ∂volume := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Icc (-r) r
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      have habs : r < |u| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
        rw [lt_abs]
        rcases hu with h1 | h2
        · right; linarith
        · left; exact h2
      apply max_eq_left
      have : 1 ≤ |u| / r := (one_le_div hr).mpr habs.le
      linarith
  rw [hsupp, MeasureTheory.integral_Icc_eq_integral_Ioc, ←
    intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hcont_u : Continuous (fun u : ℝ => max 0 (2 * (1 - |u| / r))) :=
    continuous_const.max (continuous_const.mul (continuous_const.sub (continuous_abs.div_const r)))
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (hcont_u.intervalIntegrable (-r) 0)
      (hcont_u.intervalIntegrable 0 r)]
  have hleft : ∫ u in (-r)..0, max 0 (2 * (1 - |u| / r)) = r := by
    have hcongr :
      Set.EqOn (fun u : ℝ => max 0 (2 * (1 - |u| / r))) (fun u : ℝ => 2 * (1 + u / r))
        (Set.uIcc (-r) 0) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le (by linarith : -r ≤ 0)] at hu
      rw [abs_of_nonpos hu.2, neg_div, sub_neg_eq_add]
      apply max_eq_right
      have : -1 ≤ u / r := (le_div_iff₀ hr).mpr (by linarith [hu.1])
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv :
      ∀ u ∈ Set.uIcc (-r) 0,
        HasDerivAt (fun t : ℝ => 2 * (t + t ^ 2 / (2 * r))) (2 * (1 + u / r)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => t + t ^ 2 / (2 * r)) (1 + u / r) u := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        have hdiv : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * r)) (u / r) u := by
          convert hsq.div_const (2 * r) using 1
          field_simp
        exact (hasDerivAt_id u).add hdiv
      exact h1.const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul
              (continuous_const.add (continuous_id.div_const r))).intervalIntegrable
          _ _)]
    field_simp
    ring
  have hright : ∫ u in 0..r, max 0 (2 * (1 - |u| / r)) = r := by
    have hcongr :
      Set.EqOn (fun u : ℝ => max 0 (2 * (1 - |u| / r))) (fun u : ℝ => 2 * (1 - u / r))
        (Set.uIcc 0 r) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le hr.le] at hu
      rw [abs_of_nonneg hu.1]
      apply max_eq_right
      have : u / r ≤ 1 := (div_le_one hr).mpr hu.2
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv :
      ∀ u ∈ Set.uIcc 0 r,
        HasDerivAt (fun t : ℝ => 2 * (t - t ^ 2 / (2 * r))) (2 * (1 - u / r)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * r)) (1 - u / r) u := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
        have hdiv : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * r)) (u / r) u := by
          convert hsq.div_const (2 * r) using 1
          field_simp
        exact (hasDerivAt_id u).sub hdiv
      exact h1.const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul
              (continuous_const.sub (continuous_id.div_const r))).intervalIntegrable
          _ _)]
    field_simp
    ring
  rw [hleft, hright]
  dsimp [r, spikeRadius]
  rw [pow_succ]
  ring

private lemma integrable_spikeTerm (k : ℕ) : Integrable (spikeTerm k) volume := by
  let c : ℝ := (k : ℝ) + 1
  let r : ℝ := spikeRadius k
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | c - r ≤ x 0 ∧ x 0 ≤ c + r}
  have hSmeas : MeasurableSet S := by
    have hx : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
    exact
      (isClosed_le continuous_const hx).measurableSet.inter
        (isClosed_le hx continuous_const).measurableSet
  have hSfin : volume S < ⊤ := by
    have hmp :
      MeasurePreserving ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ)))
        volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
    have hpre :
      S =
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))) ⁻¹'
          Set.Icc (c - r) (c + r) := by
      ext x; simp [S, Set.mem_Icc]
    rw [hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hdom : Integrable (Set.indicator S (fun _ => (2 : ℝ))) volume :=
    (integrableOn_const (hs := hSfin.ne)).integrable_indicator hSmeas
  refine
    hdom.mono' (spikeTerm_continuous k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (spikeTerm_nonneg k x)]
    unfold spikeTerm
    refine max_le (by norm_num) ?_
    have : 0 ≤ |x 0 - c| / r := div_nonneg (abs_nonneg _) (spikeRadius_pos k).le
    linarith
  · rw [Set.indicator_of_notMem hx]
    have hge : r ≤ |x 0 - c| := by
      simp only [S, Set.mem_ofPred_eq, not_and_or, not_le] at hx
      rw [le_abs]
      rcases hx with h1 | h2
      · right; linarith
      · left; linarith
    rw [spikeTerm_eq_zero_of_ge k x hge, norm_zero]

/-- `spikePDF` is a probability density function w.r.t. `volume` on `EuclideanSpace ℝ (Fin 1)`. -/
public theorem isPdf_spikePDF : IsPdf spikePDF := by
  refine ⟨spikePDF_nonneg, ?_⟩
  have hsum_int :
    Summable (fun k : ℕ => ∫ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ ∂volume) := by
    have heq :
      ∀ k : ℕ, ∫ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ ∂volume = (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      calc
        ∫ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ ∂volume =
            ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume :=
          integral_congr_ae
            (Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (spikeTerm_nonneg k x))
        _ = (1 / 2 : ℝ) ^ (k + 1) := integral_spikeTerm k
    simp_rw [heq]
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, mul_comm] using hgeom.mul_left (1 / 2 : ℝ)
  have htsum_eq :
    ∫ x : EuclideanSpace ℝ (Fin 1), (∑' k : ℕ, spikeTerm k x) ∂volume =
      ∑' k : ℕ, ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume :=
    MeasureTheory.integral_tsum (fun k => (spikeTerm_continuous k).aestronglyMeasurable)
      (by
        have hlt : ∑' k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ₑ ∂volume < ⊤ := by
          have hbridge :
            ∀ k : ℕ,
              ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ₑ ∂volume =
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
            intro k
            rw [← integral_spikeTerm k,
              ofReal_integral_eq_lintegral_ofReal (integrable_spikeTerm k)
                (Filter.Eventually.of_forall (spikeTerm_nonneg k))]
            exact lintegral_congr fun x => (Real.enorm_eq_ofReal (spikeTerm_nonneg k x))
          simp_rw [hbridge]
          rw [←
            ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              (by
                have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
                  summable_geometric_of_lt_one (by norm_num) (by norm_num)
                simpa [pow_succ, mul_comm] using hgeom.mul_left (1 / 2 : ℝ))]
          exact ENNReal.ofReal_lt_top
        exact hlt.ne)
  unfold spikePDF
  rw [htsum_eq]
  simp_rw [integral_spikeTerm]
  have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hrew :
    (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    funext k; rw [pow_succ]; ring
  rw [hrew, tsum_mul_left, hgeom]
  norm_num

/-- `spikePDF` does **not** vanish at infinity (it takes the value `2` at every positive integer). -/
public theorem not_vanishesAtInfinity_spikePDF : ¬VanishesAtInfinity spikePDF := by
  intro hv
  obtain ⟨R, _, hR⟩ := exists_norm_gt_abs_lt_of_vanishesAtInfinity hv (by norm_num : (0 : ℝ) < 1)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => ((k : ℝ) + 1))
  have hnorm : R ≤ ‖xk‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [xk, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    linarith
  have hlt := hR xk hnorm
  have hval : spikePDF xk = 2 := by
    rw [spikePDF_eq_of_near k xk (by simp [xk])]
    exact spikeTerm_center k
  rw [hval] at hlt
  norm_num at hlt

/-- Every finite Gaussian mixture PDF vanishes at infinity. -/
public theorem vanishesAtInfinity_gmmPDF (n k : ℕ) (Cov : Matrix (Fin n) (Fin n) ℝ)
    (hC : Cov.PosDef) (w : Fin k → ℝ) (μ : Fin k → Fin n → ℝ) :
    VanishesAtInfinity (gmmPDF n k Cov hC w μ) := by
  unfold VanishesAtInfinity gmmPDF
  have hlim :
    ∀ i : Fin k,
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) => w i * multivariateGaussianPDF n (μ i) Cov hC x)
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) :=
    fun i => by
    simpa using (vanishesAtInfinity_multivariateGaussianPDF n (μ i) Cov hC).const_mul (w i)
  simpa using tendsto_finsetSum Finset.univ fun i _ => hlim i

/-- A uniform limit of functions that vanish at infinity also vanishes at infinity. -/
private lemma vanishesAtInfinity_of_tendstoUniformly {n : ℕ} {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hunif : TendstoUniformly g f atTop)
    (hv : ∀ K, VanishesAtInfinity (g K)) : VanishesAtInfinity f := by
  unfold VanishesAtInfinity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)).exists
  obtain ⟨R, _, hR⟩ := exists_norm_gt_abs_lt_of_vanishesAtInfinity (hv K) (half_pos hε)
  rw [Filter.Eventually, mem_cocompact]
  refine
    ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, isCompact_closedBall _ _, fun x hx => ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
  have h1 : |f x - g K x| < ε / 2 := by simpa [Real.dist_eq] using hK x
  have h2 : |g K x| < ε / 2 := hR x hx.le
  calc
    |f x| = |(f x - g K x) + g K x| := by ring_nf
    _ ≤ |f x - g K x| + |g K x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Counterexample to uniform GMM approximation for continuous PDFs**: there exists a
**continuous** PDF `f` on `ℝ` (namely `spikePDF`) such that no sequence of finite Gaussian mixture
PDFs (even with varying component counts, covariances, weights, and locations) converges uniformly
to `f`. This shows that `VanishesAtInfinity` in `gmm_density_uniform` cannot be dropped. -/
public theorem no_uniform_gmm_approximation_continuous :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsPdf f ∧
        Continuous f ∧
        ∀ (k : ℕ → ℕ) (Cov : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (hC : ∀ K, (Cov K).PosDef)
          (w : ∀ K, Fin (k K) → ℝ) (μ : ∀ K, Fin (k K) → Fin 1 → ℝ),
          ¬TendstoUniformly (fun K => gmmPDF 1 (k K) (Cov K) (hC K) (w K) (μ K)) f atTop :=
  ⟨spikePDF, isPdf_spikePDF, continuous_spikePDF, fun k Cov hC w μ hunif =>
    not_vanishesAtInfinity_spikePDF
      (vanishesAtInfinity_of_tendstoUniformly hunif fun K =>
        vanishesAtInfinity_gmmPDF 1 (k K) (Cov K) (hC K) (w K) (μ K))⟩

end NoUniformGMMContinuous

section KerNonzeroCounterexample

/-- Standard 1D Gaussian PDF `φ(t) = (2π)^(-1/2) exp(-t^2/2)`. -/
@[expose]
public noncomputable def stdGauss1 (t : ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 2))

private lemma stdGauss1_pos (t : ℝ) : 0 < stdGauss1 t := by
  unfold stdGauss1
  exact
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _))
      (Real.exp_pos _)

private lemma stdGauss1_continuous : Continuous stdGauss1 := by
  unfold stdGauss1
  exact continuous_const.mul (Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg))

private lemma stdGauss1_even (t : ℝ) : stdGauss1 (-t) = stdGauss1 t := by
  unfold stdGauss1; simp

private lemma stdGauss1_le_peak (t : ℝ) : stdGauss1 t ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by
  unfold stdGauss1
  have hpi : 0 ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).le
  have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  simpa using mul_le_mul_of_nonneg_left hexp hpi

private lemma stdGauss1_eq_gauss1D (t : ℝ) :
    stdGauss1 t = gauss1D 1 zero_lt_one (WithLp.toLp 2 (fun _ => t)) := by
  rw [gauss1D_eq 1 zero_lt_one]; unfold stdGauss1; simp

/-- Measure-preserving identification `EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ`. -/
private noncomputable def equivFin1Real : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_equivFin1Real : MeasurePreserving equivFin1Real volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma equivFin1Real_symm_eq (x : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 (fun _ : Fin 1 => equivFin1Real x) = x := by
  apply WithLp.ofLp_injective 2
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rfl

private lemma integral_stdGauss1 : ∫ t : ℝ, stdGauss1 t ∂volume = 1 := by
  have h1 :
    ∫ x : EuclideanSpace ℝ (Fin 1), gauss1D 1 zero_lt_one x ∂volume =
      ∫ t : ℝ, stdGauss1 t ∂volume := by
    have heq : gauss1D 1 zero_lt_one = fun x => stdGauss1 (equivFin1Real x) := by
      funext x; rw [stdGauss1_eq_gauss1D, equivFin1Real_symm_eq]
    rw [heq]
    exact measurePreserving_equivFin1Real.integral_comp' (g := stdGauss1)
  rw [← h1]
  exact (isPdf_gauss1D 1 zero_lt_one).2

private lemma integrable_stdGauss1 : Integrable stdGauss1 volume :=
  integrable_of_integral_eq_one integral_stdGauss1

private lemma integrable_abs_mul_stdGauss1 :
    Integrable (fun t : ℝ => |t| * stdGauss1 t) volume := by
  have heq :
    (fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖ * gauss1D 1 zero_lt_one x) = fun x =>
      (fun t : ℝ => |t| * stdGauss1 t) (equivFin1Real x) := by
    funext x
    have hn : ‖x‖ = |equivFin1Real x| := by
      rw [EuclideanSpace.norm_eq]
      simp [equivFin1Real, Real.sqrt_sq_eq_abs]
    rw [hn,
      show gauss1D 1 zero_lt_one x = stdGauss1 (equivFin1Real x) by
        rw [stdGauss1_eq_gauss1D, equivFin1Real_symm_eq]]
  have hint := integrable_norm_mul_gauss1D 1 zero_lt_one
  rw [heq] at hint
  exact
    (measurePreserving_equivFin1Real.integrable_comp_emb equivFin1Real.measurableEmbedding).mp hint

private lemma integrable_sq_mul_stdGauss1 :
    Integrable (fun t : ℝ => t ^ 2 * stdGauss1 t) volume := by
  have hdom_int :
    Integrable (fun t : ℝ => 4 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 4)))
      volume := by
    have hg := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    refine
      (hg.const_mul (4 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).congr
        (Filter.Eventually.of_forall fun t => ?_)
    ring_nf
  refine
    hdom_int.mono' ((continuous_pow 2).mul stdGauss1_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (stdGauss1_pos t).le)]
  unfold stdGauss1
  have hu : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [Real.add_one_le_exp (t ^ 2 / 4)]
  have hexp_le : t ^ 2 / 4 * Real.exp (-(t ^ 2 / 4)) ≤ 1 := by
    calc
      t ^ 2 / 4 * Real.exp (-(t ^ 2 / 4)) ≤ Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hkey : t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤ 4 * Real.exp (-(t ^ 2 / 4)) := by
    have hsplit : Real.exp (-(t ^ 2 / 2)) = Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc
      t ^ 2 * (Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4))) =
          4 * (t ^ 2 / 4 * Real.exp (-(t ^ 2 / 4))) * Real.exp (-(t ^ 2 / 4)) :=
        by ring
      _ ≤ 4 * 1 * Real.exp (-(t ^ 2 / 4)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith
      _ = 4 * Real.exp (-(t ^ 2 / 4)) := by ring
  have hpi : 0 ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).le
  calc
    t ^ 2 * (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 2))) =
        ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (t ^ 2 * Real.exp (-(t ^ 2 / 2))) :=
      by ring
    _ ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (4 * Real.exp (-(t ^ 2 / 4))) :=
      mul_le_mul_of_nonneg_left hkey hpi
    _ = 4 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 4)) := by ring

private lemma integral_mul_stdGauss1_eq_zero : ∫ t : ℝ, t * stdGauss1 t ∂volume = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self (fun t : ℝ => t * stdGauss1 t) volume
  have hswap : ∫ t : ℝ, t * stdGauss1 t ∂volume = -(∫ t : ℝ, t * stdGauss1 t ∂volume) := by
    calc
      ∫ t : ℝ, t * stdGauss1 t ∂volume = ∫ t : ℝ, (-t) * stdGauss1 (-t) ∂volume := hneg.symm
      _ = ∫ t : ℝ, -(t * stdGauss1 t) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only; rw [stdGauss1_even]; ring
      _ = -(∫ t : ℝ, t * stdGauss1 t ∂volume) := integral_neg _
  linarith

private lemma integral_mul_stdGauss1_shift (a : ℝ) :
    ∫ t : ℝ, t * stdGauss1 (t - a) ∂volume = a := by
  have hshift :=
    MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => (u + a) * stdGauss1 u) (-a)
  have heq :
    (fun t : ℝ => t * stdGauss1 (t - a)) = fun t : ℝ => (t + (-a) + a) * stdGauss1 (t + (-a)) := by
    funext t; simp [sub_eq_add_neg]
  rw [heq, hshift]
  have h1 : Integrable (fun u : ℝ => u * stdGauss1 u) volume :=
    integrable_abs_mul_stdGauss1.mono' (continuous_id.mul stdGauss1_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos u)])
  have h2 : Integrable (fun u : ℝ => a * stdGauss1 u) volume := integrable_stdGauss1.const_mul a
  calc
    ∫ u : ℝ, (u + a) * stdGauss1 u ∂volume = ∫ u : ℝ, (u * stdGauss1 u + a * stdGauss1 u) ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    _ = (∫ u : ℝ, u * stdGauss1 u ∂volume) + ∫ u : ℝ, a * stdGauss1 u ∂volume := integral_add h1 h2
    _ = 0 + a * 1 := by rw [integral_mul_stdGauss1_eq_zero, integral_const_mul, integral_stdGauss1]
    _ = a := by ring

private lemma integral_stdGauss1_sub (a : ℝ) : ∫ t : ℝ, stdGauss1 (t - a) ∂volume = 1 := by
  have := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) stdGauss1 (-a)
  simpa [sub_eq_add_neg] using this.trans integral_stdGauss1

private lemma integrable_stdGauss1_sub (a : ℝ) :
    Integrable (fun t : ℝ => stdGauss1 (t - a)) volume :=
  integrable_of_integral_eq_one (integral_stdGauss1_sub a)

private lemma integral_stdGauss1_conv (y k : ℝ) :
    ∫ t : ℝ, stdGauss1 (y - t) * stdGauss1 (t - k) ∂volume =
      ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - k) ^ 2 / 4)) := by
  have hfac :
    ∀ t : ℝ,
      stdGauss1 (y - t) * stdGauss1 (t - k) =
        ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - k) ^ 2 / 4)) *
          gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => t - (y + k) / 2)) := by
    intro t
    unfold stdGauss1
    rw [gauss1D_eq (1 / 2) (by norm_num)]
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
    have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 2) := by
      rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
        Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow]
    have hnorm :
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ =
        ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
          ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (1 / 2 : ℝ))⁻¹ := by
      rw [h4pi, hsqrt]
      have hpi : (2 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    have hexp :
      -((y - t) ^ 2 / 2) + -((t - k) ^ 2 / 2) =
        -((y - k) ^ 2 / 4) + -((t - (y + k) / 2) ^ 2 / (2 * (1 / 2 : ℝ))) := by
      ring
    calc
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - t) ^ 2 / 2)) *
            (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((t - k) ^ 2 / 2))) =
          (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) *
            Real.exp (-((y - t) ^ 2 / 2) + -((t - k) ^ 2 / 2)) :=
        by
        rw [Real.exp_add]; ring
      _ =
          ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
            ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (1 / 2 : ℝ))⁻¹ *
            (Real.exp (-((y - k) ^ 2 / 4)) *
              Real.exp (-((t - (y + k) / 2) ^ 2 / (2 * (1 / 2 : ℝ))))) :=
        by rw [hnorm, hexp, Real.exp_add]
      _ =
          ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - k) ^ 2 / 4)) *
            (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (1 / 2 : ℝ))⁻¹ *
              Real.exp (-((t - (y + k) / 2) ^ 2 / (2 * (1 / 2 : ℝ))))) :=
        by ring
  simp_rw [hfac, integral_const_mul]
  have h1 :
    ∫ t : ℝ, gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => t - (y + k) / 2)) ∂volume =
      1 := by
    have hshift :=
      MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => u))) (-((y + k) / 2))
    simp only [sub_eq_add_neg] at hshift ⊢
    rw [hshift]
    have heq :
      gauss1D (1 / 2) (by norm_num) = fun x =>
        (fun u : ℝ => gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => u)))
          (equivFin1Real x) := by
      funext x; dsimp only; rw [equivFin1Real_symm_eq]
    rw [←
      (measurePreserving_equivFin1Real.integral_comp' (g := fun u : ℝ =>
        gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => u)))),
      ← heq]
    exact (isPdf_gauss1D (1 / 2) (by norm_num)).2
  rw [h1, mul_one]

/-- The polynomial tail marginal PDF `f₁(t) = (3/2) (1 + |t|)^(-4)`. -/
@[expose]
public noncomputable def polyTail1 (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (1 + |t|) ^ (-4 : ℤ)

private lemma polyTail1_pos (t : ℝ) : 0 < polyTail1 t := by
  unfold polyTail1
  exact mul_pos (by norm_num) (zpow_pos (by linarith [abs_nonneg t]) _)

private lemma polyTail1_continuous : Continuous polyTail1 := by
  unfold polyTail1
  refine continuous_const.mul ((continuous_const.add continuous_abs).zpow₀ (-4 : ℤ) fun t => ?_)
  exact Or.inl (by linarith [abs_nonneg t] : 1 + |t| ≠ 0)

private lemma polyTail1_even (t : ℝ) : polyTail1 (-t) = polyTail1 t := by
  unfold polyTail1; simp

private lemma integrableOn_one_add_rpow_Ioi (a p : ℝ) (ha : 0 ≤ a) (hp : p < -1) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ p) (Set.Ioi a) volume := by
  have hbase : IntegrableOn (fun u : ℝ => u ^ p) (Set.Ioi (1 + a)) volume :=
    integrableOn_Ioi_rpow_of_lt hp (by linarith)
  have h :=
    (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ)
        (1 : ℝ)) |>.integrableOn_comp_preimage
      (s := Set.Ioi (1 + a)) (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding (f :=
      fun u : ℝ => u ^ p)
  have hpre : (fun t : ℝ => (1 : ℝ) + t) ⁻¹' Set.Ioi (1 + a) = Set.Ioi a := by
    ext t; simp
  have h1 := h.mpr hbase
  rw [hpre] at h1
  exact h1

/-- Tail integral `∫_{a}^∞ (3/2) (1 + t)^(-4) dt = (1/2) (1 + a)^(-3)` for `a ≥ 0`. -/
private lemma setIntegral_polyTail1_Ioi (a : ℝ) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, polyTail1 t ∂volume = (1 / 2 : ℝ) * (1 + a) ^ (-3 : ℤ) := by
  have hcongr : Set.EqOn polyTail1 (fun t : ℝ => (3 / 2 : ℝ) * (1 + t) ^ (-4 : ℝ)) (Set.Ioi a) := by
    intro t ht
    unfold polyTail1
    rw [abs_of_nonneg (by linarith [ht.out] : 0 ≤ t)]
    norm_cast
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hderiv :
    ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * (1 + u) ^ (-3 : ℝ)) ((3 / 2 : ℝ) * (1 + t) ^ (-4 : ℝ))
        t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.out]
    have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 :
      HasDerivAt (fun u : ℝ => (1 + u) ^ (-3 : ℝ)) ((-3 : ℝ) * (1 + t) ^ ((-3 : ℝ) - 1)) t := by
      convert hd1.rpow_const (Or.inl hpos.ne') using 1; ring
    convert hd2.const_mul (-(1 / 2 : ℝ)) using 1
    norm_num; ring
  have hlim : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * (1 + u) ^ (-3 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 + u) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun u : ℝ => (1 + u) ^ (-3 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp h1
    simpa using h2.const_mul (-(1 / 2 : ℝ))
  have hint : IntegrableOn (fun t : ℝ => (3 / 2 : ℝ) * (1 + t) ^ (-4 : ℝ)) (Set.Ioi a) volume :=
    (integrableOn_one_add_rpow_Ioi a (-4) ha (by norm_num)).const_mul (3 / 2 : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  norm_cast; ring

private lemma integrable_polyTail1 : Integrable polyTail1 volume := by
  have hpos : IntegrableOn polyTail1 (Set.Ioi 0) volume := by
    have hbase := (integrableOn_one_add_rpow_Ioi 0 (-4) le_rfl (by norm_num)).const_mul (3 / 2 : ℝ)
    exact
      IntegrableOn.congr_fun hbase
        (fun t ht => by
          unfold polyTail1
          rw [abs_of_nonneg (le_of_lt ht.out)]
          norm_cast)
        measurableSet_Ioi
  have hneg : IntegrableOn polyTail1 (Set.Iio 0) volume := by
    have h :=
      (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integrableOn_comp_preimage (s :=
        Set.Ioi (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding (f := polyTail1)
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t; simp
    have h' : IntegrableOn (fun t : ℝ => polyTail1 (-t)) (Set.Iio 0) volume := by
      rw [← hpre]; exact h.mpr hpos
    exact IntegrableOn.congr_fun h' (fun t _ => polyTail1_even t) measurableSet_Iio
  have hzero : IntegrableOn polyTail1 ({0} : Set ℝ) volume :=
    integrableOn_singleton (x := (0 : ℝ)) (hx := by simp)
  have hunion : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
    ext t; simp
  rw [← integrableOn_univ, hunion]
  exact hneg.union (hzero.union hpos)

private lemma integral_polyTail1 : ∫ t : ℝ, polyTail1 t ∂volume = 1 := by
  have hpos : ∫ t in Set.Ioi (0 : ℝ), polyTail1 t ∂volume = 1 / 2 := by
    simpa using setIntegral_polyTail1_Ioi 0 le_rfl
  have hneg : ∫ t in Set.Iio (0 : ℝ), polyTail1 t ∂volume = 1 / 2 := by
    have h :=
      (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding polyTail1 (Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t; simp
    rw [hpre] at h
    calc
      ∫ t in Set.Iio (0 : ℝ), polyTail1 t ∂volume =
          ∫ t in Set.Iio (0 : ℝ), polyTail1 (-t) ∂volume :=
        setIntegral_congr_fun measurableSet_Iio fun t _ => (polyTail1_even t).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), polyTail1 t ∂volume := h
      _ = 1 / 2 := hpos
  have h1 :
    ∫ t : ℝ, polyTail1 t ∂volume =
      (∫ t in Set.Iic (0 : ℝ), polyTail1 t ∂volume) +
        ∫ t in Set.Ioi (0 : ℝ), polyTail1 t ∂volume := by
    rw [←
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_polyTail1.integrableOn integrable_polyTail1.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  rw [h1, MeasureTheory.integral_Iic_eq_integral_Iio, hneg, hpos]
  norm_num

private lemma integrable_sq_mul_polyTail1 :
    Integrable (fun t : ℝ => t ^ 2 * polyTail1 t) volume := by
  have hpos : IntegrableOn (fun t : ℝ => t ^ 2 * polyTail1 t) (Set.Ioi 0) volume := by
    refine
      ((integrableOn_one_add_rpow_Ioi 0 (-2) le_rfl (by norm_num)).const_mul (3 / 2 : ℝ)).mono'
        ((continuous_pow 2).mul polyTail1_continuous).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (polyTail1_pos t).le)]
    unfold polyTail1
    rw [abs_of_nonneg (le_of_lt ht.out)]
    have h1t : 0 < 1 + t := by linarith [ht.out]
    have hsq_le : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith [ht.out]
    have hpow : (1 + t) ^ 2 * (1 + t) ^ (-4 : ℤ) = (1 + t) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, ← zpow_natCast (1 + t) 2, ←
        zpow_add₀ h1t.ne']
      norm_num
    calc
      t ^ 2 * ((3 / 2 : ℝ) * (1 + t) ^ (-4 : ℤ)) ≤
          (1 + t) ^ 2 * ((3 / 2 : ℝ) * (1 + t) ^ (-4 : ℤ)) :=
        mul_le_mul_of_nonneg_right hsq_le (mul_nonneg (by norm_num) (zpow_pos h1t _).le)
      _ = (3 / 2 : ℝ) * ((1 + t) ^ 2 * (1 + t) ^ (-4 : ℤ)) := by ring
      _ = (3 / 2 : ℝ) * (1 + t) ^ (-2 : ℝ) := by rw [hpow]
  have hneg : IntegrableOn (fun t : ℝ => t ^ 2 * polyTail1 t) (Set.Iio 0) volume := by
    have h :=
      (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integrableOn_comp_preimage (s :=
        Set.Ioi (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ =>
        t ^ 2 * polyTail1 t)
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t; simp
    have h' : IntegrableOn (fun t : ℝ => (-t) ^ 2 * polyTail1 (-t)) (Set.Iio 0) volume := by
      rw [← hpre]; exact h.mpr hpos
    exact IntegrableOn.congr_fun h' (fun t _ => by simp [polyTail1_even t]) measurableSet_Iio
  have hzero : IntegrableOn (fun t : ℝ => t ^ 2 * polyTail1 t) ({0} : Set ℝ) volume :=
    integrableOn_singleton (x := (0 : ℝ)) (hx := by simp)
  have hunion : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
    ext t; simp
  rw [← integrableOn_univ, hunion]
  exact hneg.union (hzero.union hpos)

/-- Observation matrix `A = [1, 0] : ℝ² → ℝ¹`, so `ker A = span {e₂} ≠ {0}`. -/
@[expose]
public def projMatrixA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j => if j = 0 then 1 else 0

private lemma projMatrixA_mulVec (h : Fin 2 → ℝ) : projMatrixA.mulVec h = fun _ => h 0 := by
  ext i; simp [projMatrixA, Matrix.mulVec, dotProduct]

private lemma not_injective_projMatrixA : ¬Function.Injective projMatrixA.mulVec := by
  intro hinj
  have heq :
    projMatrixA.mulVec (fun j : Fin 2 => if j = 1 then (1 : ℝ) else 0) = projMatrixA.mulVec 0 := by
    rw [projMatrixA_mulVec, projMatrixA_mulVec]; ext i; simp
  have h1 := congr_fun (hinj heq) 1
  simp at h1

private lemma noiseDens_projMatrixA (y : EuclideanSpace ℝ (Fin 1)) (h : EuclideanSpace ℝ (Fin 2)) :
    noiseDensR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA y h =
      stdGauss1 (y 0 - h 0) := by
  unfold noiseDensR stdGauss1
  rw [multivariateGaussianPDF_eq]
  simp [projMatrixA_mulVec, dotProduct, sq]

/-- Measure-preserving identification `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`. -/
private noncomputable def equivFin2Prod : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_equivFin2Prod :
    MeasurePreserving equivFin2Prod volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma integral_fin2_mul {u v : ℝ → ℝ} (hu : Integrable u volume)
    (hv : Integrable v volume) :
    ∫ h : EuclideanSpace ℝ (Fin 2), u (h 0) * v (h 1) ∂volume =
      (∫ t : ℝ, u t ∂volume) * ∫ s : ℝ, v s ∂volume := by
  have heq :
    (fun h : EuclideanSpace ℝ (Fin 2) => u (h 0) * v (h 1)) = fun h =>
      (fun p : ℝ × ℝ => u p.1 * v p.2) (equivFin2Prod h) := by
    funext h; simp [equivFin2Prod]
  rw [heq, measurePreserving_equivFin2Prod.integral_comp' (g := fun p : ℝ × ℝ => u p.1 * v p.2),
    integral_prod _ (hu.mul_prod hv)]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

private lemma integrable_fin2_mul {u v : ℝ → ℝ} (hu : Integrable u volume)
    (hv : Integrable v volume) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 2) => u (h 0) * v (h 1)) volume := by
  have h :=
    (measurePreserving_equivFin2Prod.integrable_comp_emb equivFin2Prod.measurableEmbedding).mpr
      (hu.mul_prod hv)
  exact h.congr (Filter.Eventually.of_forall fun h => by simp [equivFin2Prod])

/-- Limit prior `f(h₀, h₁) = polyTail1(h₀) * stdGauss1(h₁)` on `ℝ²`. -/
@[expose]
public noncomputable def kerLimitPrior (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  polyTail1 (h 0) * stdGauss1 (h 1)

private lemma kerLimitPrior_continuous : Continuous kerLimitPrior :=
  (polyTail1_continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mul
    (stdGauss1_continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)

private lemma isPdf_kerLimitPrior : IsPdf kerLimitPrior := by
  refine ⟨fun h => mul_nonneg (polyTail1_pos _).le (stdGauss1_pos _).le, ?_⟩
  unfold kerLimitPrior
  rw [integral_fin2_mul integrable_polyTail1 integrable_stdGauss1, integral_polyTail1,
    integral_stdGauss1, mul_one]

private lemma integrable_sq_kerLimitPrior :
    Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ ^ 2 * kerLimitPrior h) volume := by
  have h1 := integrable_fin2_mul integrable_sq_mul_polyTail1 integrable_stdGauss1
  have h2 := integrable_fin2_mul integrable_polyTail1 integrable_sq_mul_stdGauss1
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun h => ?_)
  dsimp only [Pi.add_apply]
  have hn : ‖h‖ ^ 2 = (h 0) ^ 2 + (h 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  unfold kerLimitPrior
  rw [hn]
  ring

private lemma integrable_norm_kerLimitPrior :
    Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ * kerLimitPrior h) volume := by
  refine
    ((integrable_of_isPdf isPdf_kerLimitPrior).add integrable_sq_kerLimitPrior).mono'
      (continuous_norm.mul kerLimitPrior_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => ?_)
  have hnn : 0 ≤ kerLimitPrior h := isPdf_kerLimitPrior.1 h
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) hnn), Pi.add_apply]
  have hle : ‖h‖ ≤ 1 + ‖h‖ ^ 2 := by nlinarith [sq_nonneg (‖h‖ - 1)]
  calc
    ‖h‖ * kerLimitPrior h ≤ (1 + ‖h‖ ^ 2) * kerLimitPrior h := mul_le_mul_of_nonneg_right hle hnn
    _ = kerLimitPrior h + ‖h‖ ^ 2 * kerLimitPrior h := by ring

/-- Observation PDF of `kerLimitPrior`: `p(y) = ∫ stdGauss1(y₀ - t) * polyTail1(t) dt`. -/
private lemma fyPDFR_kerLimitPrior (y : EuclideanSpace ℝ (Fin 1)) :
    fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior y =
      ∫ t : ℝ, stdGauss1 (y 0 - t) * polyTail1 t ∂volume := by
  unfold fyPDFR kerLimitPrior
  have hrew :
    (fun h : EuclideanSpace ℝ (Fin 2) =>
        noiseDensR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA y h *
          (polyTail1 (h 0) * stdGauss1 (h 1))) =
      fun h => (stdGauss1 (y 0 - h 0) * polyTail1 (h 0)) * stdGauss1 (h 1) := by
    funext h; rw [noiseDens_projMatrixA]; ring
  rw [hrew]
  have hu : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t) volume := by
    refine
      (integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
        ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
            polyTail1_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
    exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le
  rw [integral_fin2_mul hu integrable_stdGauss1, integral_stdGauss1, mul_one]

private lemma continuous_fyPDFR_kerLimitPrior :
    Continuous
      (fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior) := by
  have heq :
    fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior = fun y =>
      ∫ t : ℝ, stdGauss1 (y 0 - t) * polyTail1 t ∂volume :=
    funext fyPDFR_kerLimitPrior
  rw [heq]
  exact
    continuous_of_dominated (bound := fun t => ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * polyTail1 t)
      (fun y =>
        ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
            polyTail1_continuous).aestronglyMeasurable)
      (fun y =>
        Filter.Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
          exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le)
      (integrable_polyTail1.const_mul _)
      (Filter.Eventually.of_forall fun t =>
        (stdGauss1_continuous.comp
              ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const)).mul
          continuous_const)

private lemma fyPDFR_kerLimitPrior_pos (y : EuclideanSpace ℝ (Fin 1)) :
    0 <
      fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior y := by
  rw [fyPDFR_kerLimitPrior]
  have hint : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t) volume := by
    refine
      (integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
        ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
            polyTail1_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
    exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le
  rw [integral_pos_iff_support_of_nonneg
      (fun t => mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le) hint]
  have hsupp : Function.support (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t) = Set.univ := by
    ext t; simp [(stdGauss1_pos (y 0 - t)).ne', (polyTail1_pos t).ne']
  rw [hsupp, Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- Second coordinate of the limit CME is identically `0` (by symmetry of `stdGauss1` in `h₁`). -/
private lemma cmeR_kerLimitPrior_snd (y : EuclideanSpace ℝ (Fin 1)) :
    (cmeR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior y) 1 =
      0 := by
  unfold cmeR
  let p := fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior y
  have hp_pos : 0 < p := fyPDFR_kerLimitPrior_pos y
  have hint_vec :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin 2) =>
        ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) • h)
      volume := by
    have hcont :
      Continuous
        (fun h : EuclideanSpace ℝ (Fin 2) =>
          ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) • h) := by
      have hcn :
        Continuous
          (fun h : EuclideanSpace ℝ (Fin 2) =>
            noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) := by
        have :
          (fun h : EuclideanSpace ℝ (Fin 2) => noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) =
            fun h => stdGauss1 (y 0 - h 0) :=
          funext fun h => noiseDens_projMatrixA y h
        rw [this]
        exact
          stdGauss1_continuous.comp
            (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
      exact ((hcn.mul kerLimitPrior_continuous).div_const p).smul continuous_id
    refine
      (integrable_norm_kerLimitPrior.const_mul ((((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) / p)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
    rw [noiseDens_projMatrixA, norm_smul,
      Real.norm_of_nonneg
        (div_nonneg (mul_nonneg (stdGauss1_pos _).le (isPdf_kerLimitPrior.1 h)) hp_pos.le)]
    calc
      stdGauss1 (y 0 - h 0) * kerLimitPrior h / p * ‖h‖ ≤
          ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * kerLimitPrior h / p * ‖h‖ :=
        by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        apply div_le_div_of_nonneg_right _ hp_pos.le
        exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (isPdf_kerLimitPrior.1 h)
      _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ / p) * (‖h‖ * kerLimitPrior h) := by ring
  have hproj :
    (∫ h : EuclideanSpace ℝ (Fin 2),
          ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) • h ∂volume)
        1 =
      ∫ h : EuclideanSpace ℝ (Fin 2),
        ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) *
          h 1 ∂volume := by
    have hclm :=
      ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hint_vec
    exact hclm.symm
  rw [hproj]
  have hrew :
    (fun h : EuclideanSpace ℝ (Fin 2) =>
        ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) * h 1) =
      fun h => (stdGauss1 (y 0 - h 0) * polyTail1 (h 0) / p) * (h 1 * stdGauss1 (h 1)) := by
    funext h; rw [noiseDens_projMatrixA]; unfold kerLimitPrior; ring
  rw [hrew]
  have hu : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t / p) volume := by
    refine
      ((integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).div_const p).mono'
        (((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
                polyTail1_continuous).div_const
            p).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg
        (div_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le) hp_pos.le)]
    exact
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le) hp_pos.le
  have hv : Integrable (fun s : ℝ => s * stdGauss1 s) volume :=
    integrable_abs_mul_stdGauss1.mono' (continuous_id.mul stdGauss1_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos s)])
  rw [integral_fin2_mul hu hv, integral_mul_stdGauss1_eq_zero, mul_zero]

/-- Lower bound on the observation PDF on `[k, k+1]`: `p(y) ≥ c₁ * (k + 3)^(-4)`. -/
private lemma fyPDFR_kerLimitPrior_lower (k : ℕ) (y : EuclideanSpace ℝ (Fin 1))
    (hy1 : (k : ℝ) ≤ y 0) (hy2 : y 0 ≤ (k : ℝ) + 1) :
    (3 / 2 : ℝ) * (∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume) * ((k : ℝ) + 3) ^ (-4 : ℤ) ≤
      fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y := by
  rw [fyPDFR_kerLimitPrior]
  have hint_full : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t) volume := by
    refine
      (integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
        ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
            polyTail1_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
    exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le
  have hsub :
    ∫ t in Set.Icc (y 0 - 1) (y 0 + 1), stdGauss1 (y 0 - t) * polyTail1 t ∂volume ≤
      ∫ t : ℝ, stdGauss1 (y 0 - t) * polyTail1 t ∂volume :=
    setIntegral_le_integral hint_full
      (Filter.Eventually.of_forall fun t => mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)
  refine le_trans ?_ hsub
  have hpt :
    ∀ t ∈ Set.Icc (y 0 - 1) (y 0 + 1),
      (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-4 : ℤ) * stdGauss1 (y 0 - t) ≤
        stdGauss1 (y 0 - t) * polyTail1 t := by
    intro t ht
    have h1 : 1 + |t| ≤ (k : ℝ) + 3 := by
      have habs : |t| ≤ (k : ℝ) + 2 :=
        abs_le.mpr
          ⟨by linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) k], by
            linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) k]⟩
      linarith
    have hpow : ((k : ℝ) + 3) ^ (-4 : ℤ) ≤ (1 + |t|) ^ (-4 : ℤ) := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, _root_.zpow_neg,
        zpow_natCast, zpow_natCast]
      exact
        inv_anti₀ (pow_pos (by linarith [abs_nonneg t]) 4)
          (pow_le_pow_left₀ (by linarith [abs_nonneg t]) h1 4)
    unfold polyTail1
    rw [mul_comm (stdGauss1 (y 0 - t))]
    exact
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (stdGauss1_pos _).le
  have hmono :
    ∫ t in Set.Icc (y 0 - 1) (y 0 + 1),
        (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-4 : ℤ) * stdGauss1 (y 0 - t) ∂volume ≤
      ∫ t in Set.Icc (y 0 - 1) (y 0 + 1), stdGauss1 (y 0 - t) * polyTail1 t ∂volume :=
    setIntegral_mono_on
      (((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).const_mul
          _).integrableOn_Icc)
      hint_full.integrableOn measurableSet_Icc hpt
  refine le_trans ?_ hmono
  rw [integral_const_mul]
  have hch :
    ∫ t in Set.Icc (y 0 - 1) (y 0 + 1), stdGauss1 (y 0 - t) ∂volume =
      ∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc, ←
      intervalIntegral.integral_of_le (by linarith : y 0 - 1 ≤ y 0 + 1), ←
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcomp :=
      intervalIntegral.integral_comp_sub_left stdGauss1 (y 0) (a := y 0 - 1) (b := y 0 + 1)
    rw [show y 0 - (y 0 + 1) = -1 by ring, show y 0 - (y 0 - 1) = 1 by ring] at hcomp
    exact hcomp
  rw [hch]
  linarith [show
      (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-4 : ℤ) * ∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume =
        (3 / 2 : ℝ) * (∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume) * ((k : ℝ) + 3) ^ (-4 : ℤ)
      by ring]

private noncomputable def kerTailMass (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ (-3 : ℤ)

private lemma kerTailMass_pos (k : ℕ) : 0 < kerTailMass k := by
  unfold kerTailMass; exact mul_pos (by norm_num) (zpow_pos (by positivity) _)

private lemma kerTailMass_le_half (k : ℕ) : kerTailMass k ≤ 1 / 2 := by
  unfold kerTailMass
  have h1 : (1 : ℝ) ≤ 1 + (k : ℝ) / 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
  have hpow : (1 + (k : ℝ) / 2) ^ (-3 : ℤ) ≤ 1 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  linarith

private lemma kerTailMass_tendsto_zero : Tendsto kerTailMass atTop (𝓝 0) := by
  unfold kerTailMass
  have h1 : Tendsto (fun k : ℕ => 1 + (k : ℝ) / 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h2 : Tendsto (fun k : ℕ => (1 + (k : ℝ) / 2) ^ (-3 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp h1
  have h3 :
    (fun k : ℕ => (1 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ (-3 : ℤ)) =
      (fun k : ℕ => (1 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ (-3 : ℝ)) := by
    funext k; congr 1; norm_cast
  rw [h3]
  simpa using h2.const_mul (1 / 2 : ℝ)

private noncomputable def kerEps (k : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) ^ 2 / 16))

private lemma kerEps_pos (k : ℕ) : 0 < kerEps k :=
  Real.exp_pos _

private lemma tendsto_pow_mul_exp_neg_div16 (d : ℕ) :
    Tendsto (fun x : ℝ => x ^ d * Real.exp (-(x / 16))) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have hcomp := h.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 16))
  have hrew :
    (fun x : ℝ => x ^ d * Real.exp (-(x / 16))) = fun x : ℝ =>
      (16 : ℝ) ^ d * ((x / 16) ^ d * Real.exp (-(x / 16))) := by
    funext x
    rw [div_pow]
    field_simp
  rw [hrew]
  simpa using hcomp.const_mul ((16 : ℝ) ^ d)

private lemma kerEps_lt_kerTailMass_eventually : ∀ᶠ k : ℕ in atTop, kerEps k < kerTailMass k := by
  have hprod :
    Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) ^ 2 / 16)) * (1 + (k : ℝ) / 2) ^ 3) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 16)) * (1 + x / 2) ^ 3) atTop (𝓝 0) := by
      have hbd :
        ∀ᶠ x : ℝ in atTop,
          0 ≤ Real.exp (-(x ^ 2 / 16)) * (1 + x / 2) ^ 3 ∧
            Real.exp (-(x ^ 2 / 16)) * (1 + x / 2) ^ 3 ≤ x ^ 3 * Real.exp (-(x / 16)) := by
        filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        refine ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) 3), ?_⟩
        rw [mul_comm (x ^ 3)]
        exact
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
            (pow_le_pow_left₀ (by linarith) (by linarith) 3) (pow_nonneg (by linarith) 3)
            (Real.exp_pos _).le
      exact
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_pow_mul_exp_neg_div16 3) (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
    exact hreal.comp tendsto_natCast_atTop_atTop
  filter_upwards [hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  unfold kerEps kerTailMass
  have hpos : 0 < (1 + (k : ℝ) / 2) ^ 3 := pow_pos (by positivity) 3
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast,
    show (1 / 2 : ℝ) * ((1 + (k : ℝ) / 2) ^ 3)⁻¹ = (1 / 2 : ℝ) / (1 + (k : ℝ) / 2) ^ 3 by ring]
  exact (lt_div_iff₀ hpos).mpr hk

private noncomputable def kerTrunc (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h 0 ≤ (k : ℝ) / 2 then kerLimitPrior h else 0

private lemma kerTrunc_nonneg (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) : 0 ≤ kerTrunc k h := by
  unfold kerTrunc; split_ifs
  · exact isPdf_kerLimitPrior.1 h
  · exact le_rfl

private lemma kerTrunc_le (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) :
    kerTrunc k h ≤ kerLimitPrior h := by
  unfold kerTrunc; split_ifs
  · exact le_rfl
  · exact isPdf_kerLimitPrior.1 h

private lemma measurable_kerTrunc (k : ℕ) : Measurable (kerTrunc k) :=
  kerLimitPrior_continuous.measurable.ite
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).measurableSet
    measurable_const

private lemma kerTrunc_eq_sep (k : ℕ) :
    kerTrunc k = fun h =>
      Set.indicator (Set.Iic ((k : ℝ) / 2)) polyTail1 (h 0) * stdGauss1 (h 1) := by
  funext h; unfold kerTrunc kerLimitPrior
  by_cases hh : h 0 ≤ (k : ℝ) / 2
  · rw [ite_eq_left hh, Set.indicator_of_mem (show h 0 ∈ Set.Iic ((k : ℝ) / 2) from hh)]
  · rw [ite_eq_right hh, Set.indicator_of_notMem (show h 0 ∉ Set.Iic ((k : ℝ) / 2) from hh),
      zero_mul]

private lemma integrable_kerTrunc (k : ℕ) : Integrable (kerTrunc k) volume := by
  rw [kerTrunc_eq_sep]
  exact integrable_fin2_mul (integrable_polyTail1.indicator measurableSet_Iic) integrable_stdGauss1

private lemma integral_kerTrunc (k : ℕ) :
    ∫ h : EuclideanSpace ℝ (Fin 2), kerTrunc k h ∂volume = 1 - kerTailMass k := by
  rw [kerTrunc_eq_sep,
    integral_fin2_mul (integrable_polyTail1.indicator measurableSet_Iic) integrable_stdGauss1,
    integral_stdGauss1, mul_one, integral_indicator measurableSet_Iic]
  have hsplit :=
    integral_add_compl (s := Set.Iic ((k : ℝ) / 2)) measurableSet_Iic integrable_polyTail1
  rw [Set.compl_Iic, setIntegral_polyTail1_Ioi ((k : ℝ) / 2) (by positivity)] at hsplit
  unfold kerTailMass
  linarith [integral_polyTail1]

private noncomputable def kerBump (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)

private lemma kerBump_nonneg (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) : 0 ≤ kerBump k h :=
  mul_nonneg (stdGauss1_pos _).le (stdGauss1_pos _).le

private lemma kerBump_continuous (k : ℕ) : Continuous (kerBump k) :=
  (stdGauss1_continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const)).mul
    (stdGauss1_continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.sub continuous_const))

private lemma integrable_kerBump (k : ℕ) : Integrable (kerBump k) volume :=
  integrable_fin2_mul (integrable_stdGauss1_sub _) (integrable_stdGauss1_sub _)

private lemma integral_kerBump (k : ℕ) :
    ∫ h : EuclideanSpace ℝ (Fin 2), kerBump k h ∂volume = 1 := by
  unfold kerBump
  rw [integral_fin2_mul (integrable_stdGauss1_sub _) (integrable_stdGauss1_sub _),
    integral_stdGauss1_sub, integral_stdGauss1_sub, mul_one]

private lemma integrable_abs_mul_stdGauss1_sub (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun t : ℝ => |t| * stdGauss1 (t - a)) volume := by
  refine
    ((integrable_abs_mul_stdGauss1.comp_sub_right a).add
          ((integrable_stdGauss1_sub a).const_mul a)).mono'
      (continuous_abs.mul
          (stdGauss1_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (stdGauss1_pos _).le), Pi.add_apply]
  have htri : |t| ≤ |t - a| + a := by
    calc
      |t| = |(t - a) + a| := by ring_nf
      _ ≤ |t - a| + |a| := abs_add_le _ _
      _ = |t - a| + a := by rw [abs_of_nonneg ha]
  calc
    |t| * stdGauss1 (t - a) ≤ (|t - a| + a) * stdGauss1 (t - a) :=
      mul_le_mul_of_nonneg_right htri (stdGauss1_pos _).le
    _ = |t - a| * stdGauss1 (t - a) + a * stdGauss1 (t - a) := by ring

private lemma norm_fin2_le_sum_abs (h : EuclideanSpace ℝ (Fin 2)) : ‖h‖ ≤ |h 0| + |h 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : (h 0) ^ 2 + (h 1) ^ 2 ≤ (|h 0| + |h 1|) ^ 2 := by
    nlinarith [sq_abs (h 0), sq_abs (h 1), abs_nonneg (h 0), abs_nonneg (h 1)]
  calc
    Real.sqrt (‖h 0‖ ^ 2 + ‖h 1‖ ^ 2) = Real.sqrt ((h 0) ^ 2 + (h 1) ^ 2) := by
      simp [Real.norm_eq_abs]
    _ ≤ Real.sqrt ((|h 0| + |h 1|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |h 0| + |h 1| := Real.sqrt_sq (by positivity)

private lemma abs_coord_le_norm_fin2 (i : Fin 2) (h : EuclideanSpace ℝ (Fin 2)) : |h i| ≤ ‖h‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsq : (h i) ^ 2 ≤ ∑ j : Fin 2, ‖h j‖ ^ 2 := by
    have :=
      Finset.single_le_sum (f := fun j : Fin 2 => ‖h j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using this
  calc
    |h i| = Real.sqrt ((h i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ j : Fin 2, ‖h j‖ ^ 2) := Real.sqrt_le_sqrt hsq

private lemma integrable_norm_mul_kerBump (k : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ * kerBump k h) volume := by
  have ha1 := integrable_abs_mul_stdGauss1_sub (k : ℝ) (Nat.cast_nonneg k)
  have ha2 := integrable_abs_mul_stdGauss1_sub ((k : ℝ) ^ 5) (by positivity)
  refine
    ((integrable_fin2_mul ha1 (integrable_stdGauss1_sub ((k : ℝ) ^ 5))).add
          (integrable_fin2_mul (integrable_stdGauss1_sub (k : ℝ)) ha2)).mono'
      (continuous_norm.mul (kerBump_continuous k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (kerBump_nonneg k h)), Pi.add_apply]
  unfold kerBump
  calc
    ‖h‖ * (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) ≤
        (|h 0| + |h 1|) * (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) :=
      mul_le_mul_of_nonneg_right (norm_fin2_le_sum_abs h) (kerBump_nonneg k h)
    _ =
        |h 0| * stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5) +
          stdGauss1 (h 0 - (k : ℝ)) * (|h 1| * stdGauss1 (h 1 - (k : ℝ) ^ 5)) :=
      by ring

private noncomputable def kerApproxPrior (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if kerEps k < kerTailMass k then
    ((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h
  else kerLimitPrior h

private lemma isPdf_kerApproxPrior (k : ℕ) : IsPdf (kerApproxPrior k) := by
  unfold kerApproxPrior; split_ifs with hlt
  · have hr_lt1 : 0 < 1 - kerTailMass k := by linarith [kerTailMass_le_half k]
    have he_lt1 : 0 < 1 - kerEps k := by linarith [kerTailMass_le_half k]
    refine
      ⟨fun h =>
        add_nonneg (mul_nonneg (div_nonneg he_lt1.le hr_lt1.le) (kerTrunc_nonneg k h))
          (mul_nonneg (kerEps_pos k).le (kerBump_nonneg k h)),
        ?_⟩
    rw [integral_add ((integrable_kerTrunc k).const_mul _) ((integrable_kerBump k).const_mul _),
      integral_const_mul, integral_const_mul, integral_kerTrunc, integral_kerBump]
    field_simp; ring
  · exact isPdf_kerLimitPrior

/-- **Counterexample to full-vector `L¹` and `L²` CME convergence when `ker A ≠ {0}`**
([plan_l2.md §7.2](plan_l2.md)): with `m = 1`, `n = 2`, `S = 1`, and `A = [1, 0]` (non-injective),
there exist a PDF `fh` with finite first and second moments and a sequence of PDFs `fhK`
converging to `fh` in weighted `L¹` (`hw`), such that the full-vector `L¹` error
`∫⁻ ‖ĥ^(K)(y) - ĥ(y)‖ₑ ∂obsLaw` diverges to `⊤` (so neither `L¹` nor `L²` convergence can hold). -/
public theorem no_L1_L2_of_ker_nonzero :
    ∃ (fh : EuclideanSpace ℝ (Fin 2) → ℝ) (fhK : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      ¬Function.Injective projMatrixA.mulVec ∧
        IsPdf fh ∧
        Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ * fh h) volume ∧
        Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ ^ 2 * fh h) volume ∧
        (∀ K, IsPdf (fhK K)) ∧
        (∀ ε > 0,
          ∃ K₀ : ℕ,
            ∀ K ≥ K₀,
              ∫⁻ h : EuclideanSpace ℝ (Fin 2),
                  ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
                ENNReal.ofReal ε) ∧
        Tendsto
          (fun K =>
            ∫⁻ y : EuclideanSpace ℝ (Fin 1),
              ENNReal.ofReal
                ‖cmeR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA (fhK K) y -
                    cmeR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA fh
                      y‖ ∂(obsLaw 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA
                fh))
          atTop (𝓝 ⊤) := by
  refine
    ⟨kerLimitPrior, kerApproxPrior, not_injective_projMatrixA, isPdf_kerLimitPrior,
      integrable_norm_kerLimitPrior, integrable_sq_kerLimitPrior, isPdf_kerApproxPrior, ?_, ?_⟩
  · -- Part 1: Weighted `L¹` convergence `hw`.
    have hw_int :
      Integrable (fun h : EuclideanSpace ℝ (Fin 2) => (1 + ‖h‖) * kerLimitPrior h) volume :=
      ((integrable_of_isPdf isPdf_kerLimitPrior).add integrable_norm_kerLimitPrior).congr
        (Filter.Eventually.of_forall fun h => by
          simp [Pi.add_apply]; ring)
    have ht1 :
      Tendsto
        (fun k : ℕ =>
          (kerTailMass k / (1 - kerTailMass k)) *
            ∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => kerTailMass k / (1 - kerTailMass k)) atTop (𝓝 0) := by
        simpa [Pi.div_def] using
          kerTailMass_tendsto_zero.div
            ((tendsto_const_nhds (x := (1 : ℝ))).sub kerTailMass_tendsto_zero) (by norm_num)
      simpa using h1.mul_const _
    have ht2 :
      Tendsto
        (fun k : ℕ =>
          ∫ h : EuclideanSpace ℝ (Fin 2),
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂volume by simp]
      refine
        tendsto_integral_of_dominated_convergence (fun h => (1 + ‖h‖) * kerLimitPrior h) ?_ hw_int
          ?_ ?_
      · intro k
        have hms : MeasurableSet {h : EuclideanSpace ℝ (Fin 2) | h 0 ≤ (k : ℝ) / 2} :=
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
              continuous_const).measurableSet
        refine
          (hw_int.aestronglyMeasurable.indicator hms.compl).congr
            (Filter.Eventually.of_forall fun h => ?_)
        by_cases hh : h 0 ≤ (k : ℝ) / 2 <;> simp [hh]
      · intro k
        refine Filter.Eventually.of_forall fun h => ?_
        by_cases hh : h 0 ≤ (k : ℝ) / 2
        · simp only [ite_eq_left hh, integral_zero, norm_zero]
          exact mul_nonneg (add_nonneg zero_le_one (norm_nonneg h)) (isPdf_kerLimitPrior.1 h)
        · simp only [ite_eq_right hh]
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (isPdf_kerLimitPrior.1 h))]
      · refine Filter.Eventually.of_forall fun h => ?_
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * h 0)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
        have hle : h 0 ≤ (k : ℝ) / 2 := by
          have : 2 * h 0 < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast hk)
          linarith
        simp [hle]
    let m1 : ℝ := ∫ t : ℝ, |t| * stdGauss1 t ∂volume
    have hm1_nn : 0 ≤ m1 := integral_nonneg fun t => mul_nonneg (abs_nonneg t) (stdGauss1_pos t).le
    have ht3 :
      Tendsto (fun k : ℕ => kerEps k * (1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1)) atTop (𝓝 0) := by
      have hreal :
        Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1)) atTop (𝓝 0) := by
        have hbd :
          ∀ᶠ x : ℝ in atTop,
            0 ≤ Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1) ∧
              Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1) ≤
                (3 + 2 * m1) * (x ^ 5 * Real.exp (-(x / 16))) := by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          have hpoly : 1 + x + x ^ 5 + 2 * m1 ≤ (3 + 2 * m1) * x ^ 5 := by
            have h1 : 1 ≤ x ^ 5 := one_le_pow₀ hx
            have h2 : x ≤ x ^ 5 := le_self_pow₀ hx (by norm_num : 5 ≠ 0)
            nlinarith
          refine ⟨mul_nonneg (Real.exp_pos _).le (by positivity), ?_⟩
          calc
            Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1) ≤
                Real.exp (-(x / 16)) * ((3 + 2 * m1) * x ^ 5) :=
              mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hpoly (by positivity)
                (Real.exp_pos _).le
            _ = (3 + 2 * m1) * (x ^ 5 * Real.exp (-(x / 16))) := by ring
        exact
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa using (tendsto_pow_mul_exp_neg_div16 5).const_mul (3 + 2 * m1))
            (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
      exact hreal.comp tendsto_natCast_atTop_atTop
    have hsum_tend :
      Tendsto
        (fun k : ℕ =>
          (kerTailMass k / (1 - kerTailMass k)) *
              (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) +
            (∫ h : EuclideanSpace ℝ (Fin 2),
              (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume) +
            kerEps k * (1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1))
        atTop (𝓝 0) := by
      simpa using (ht1.add ht2).add ht3
    intro ε hε
    obtain ⟨K₀, hK₀⟩ :=
      Filter.eventually_atTop.mp
        (kerEps_lt_kerTailMass_eventually.and (hsum_tend.eventually (gt_mem_nhds hε)))
    refine ⟨K₀, fun k hk => ?_⟩
    obtain ⟨helt, hsum_lt⟩ := hK₀ k hk
    have hr_lt1 : 0 < 1 - kerTailMass k := by linarith [kerTailMass_le_half k]
    have hcoeff_nn : 0 ≤ (1 - kerEps k) / (1 - kerTailMass k) - 1 := by
      rw [show
          (1 - kerEps k) / (1 - kerTailMass k) - 1 =
            (kerTailMass k - kerEps k) / (1 - kerTailMass k)
          by
          field_simp; ring]
      exact div_nonneg (sub_nonneg.mpr helt.le) hr_lt1.le
    have hcoeff_le :
      (1 - kerEps k) / (1 - kerTailMass k) - 1 ≤ kerTailMass k / (1 - kerTailMass k) := by
      rw [show
          (1 - kerEps k) / (1 - kerTailMass k) - 1 =
            (kerTailMass k - kerEps k) / (1 - kerTailMass k)
          by
          field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [kerEps_pos k]) hr_lt1.le
    have hbump_w_int :
      Integrable (fun h : EuclideanSpace ℝ (Fin 2) => (1 + ‖h‖) * kerBump k h) volume :=
      ((integrable_kerBump k).add (integrable_norm_mul_kerBump k)).congr
        (Filter.Eventually.of_forall fun h => by
          simp [Pi.add_apply]; ring)
    have hbump_w_le :
      ∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerBump k h ∂volume ≤
        1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1 := by
      have ha1_int : Integrable (fun t : ℝ => |t - (k : ℝ)| * stdGauss1 (t - (k : ℝ))) volume :=
        integrable_abs_mul_stdGauss1.comp_sub_right (k : ℝ)
      have ha2_int :
        Integrable (fun s : ℝ => |s - (k : ℝ) ^ 5| * stdGauss1 (s - (k : ℝ) ^ 5)) volume :=
        integrable_abs_mul_stdGauss1.comp_sub_right ((k : ℝ) ^ 5)
      have hdom1 :
        Integrable (fun h : EuclideanSpace ℝ (Fin 2) => (1 + (k : ℝ) + (k : ℝ) ^ 5) * kerBump k h)
          volume :=
        (integrable_kerBump k).const_mul _
      have hdom2 :
        Integrable
          (fun h : EuclideanSpace ℝ (Fin 2) =>
            (|h 0 - (k : ℝ)| * stdGauss1 (h 0 - (k : ℝ))) * stdGauss1 (h 1 - (k : ℝ) ^ 5))
          volume :=
        integrable_fin2_mul ha1_int (integrable_stdGauss1_sub ((k : ℝ) ^ 5))
      have hdom3 :
        Integrable
          (fun h : EuclideanSpace ℝ (Fin 2) =>
            stdGauss1 (h 0 - (k : ℝ)) * (|h 1 - (k : ℝ) ^ 5| * stdGauss1 (h 1 - (k : ℝ) ^ 5)))
          volume :=
        integrable_fin2_mul (integrable_stdGauss1_sub (k : ℝ)) ha2_int
      have hle :=
        integral_mono hbump_w_int (hdom1.add (hdom2.add hdom3)) fun h => by
          dsimp only [Pi.add_apply]
          have htri1 : |h 0| ≤ |h 0 - (k : ℝ)| + (k : ℝ) := by
            have := abs_add_le (h 0 - (k : ℝ)) (k : ℝ)
            rw [sub_add_cancel] at this
            linarith [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
          have htri2 : |h 1| ≤ |h 1 - (k : ℝ) ^ 5| + (k : ℝ) ^ 5 := by
            have := abs_add_le (h 1 - (k : ℝ) ^ 5) ((k : ℝ) ^ 5)
            rw [sub_add_cancel] at this
            linarith [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 5)]
          have hnb := norm_fin2_le_sum_abs h
          unfold kerBump
          calc
            (1 + ‖h‖) * (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) ≤
                (1 + (k : ℝ) + (k : ℝ) ^ 5 + |h 0 - (k : ℝ)| + |h 1 - (k : ℝ) ^ 5|) *
                  (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) :=
              mul_le_mul_of_nonneg_right (by linarith) (kerBump_nonneg k h)
            _ =
                (1 + (k : ℝ) + (k : ℝ) ^ 5) *
                    (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) +
                  (|h 0 - (k : ℝ)| * stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5) +
                    stdGauss1 (h 0 - (k : ℝ)) *
                      (|h 1 - (k : ℝ) ^ 5| * stdGauss1 (h 1 - (k : ℝ) ^ 5))) :=
              by ring
      refine le_trans hle ?_
      dsimp only [Pi.add_apply]
      have hadd1 := integral_add hdom2 hdom3
      have hadd2 := integral_add hdom1 (hdom2.add hdom3)
      dsimp only [Pi.add_apply] at hadd2
      rw [hadd2, hadd1, integral_const_mul, integral_kerBump, mul_one,
        integral_fin2_mul ha1_int (integrable_stdGauss1_sub ((k : ℝ) ^ 5)),
        integral_fin2_mul (integrable_stdGauss1_sub (k : ℝ)) ha2_int, integral_stdGauss1_sub,
        integral_stdGauss1_sub, mul_one, one_mul]
      have hs1 : ∫ t : ℝ, |t - (k : ℝ)| * stdGauss1 (t - (k : ℝ)) ∂volume = m1 := by
        simpa [m1, sub_eq_add_neg] using
          MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ => |u| * stdGauss1 u) (-(k : ℝ))
      have hs2 : ∫ s : ℝ, |s - (k : ℝ) ^ 5| * stdGauss1 (s - (k : ℝ) ^ 5) ∂volume = m1 := by
        simpa [m1, sub_eq_add_neg] using
          MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ => |u| * stdGauss1 u) (-((k : ℝ) ^ 5))
      rw [hs1, hs2]; linarith
    have ht2_int :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 2) =>
          if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h)
        volume := by
      have hms : MeasurableSet {h : EuclideanSpace ℝ (Fin 2) | h 0 ≤ (k : ℝ) / 2} :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
            continuous_const).measurableSet
      have hrew :
        (fun h : EuclideanSpace ℝ (Fin 2) =>
            if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) =
          Set.indicator {h : EuclideanSpace ℝ (Fin 2) | h 0 ≤ (k : ℝ) / 2}ᶜ
            (fun h => (1 + ‖h‖) * kerLimitPrior h) := by
        funext h; by_cases hh : h 0 ≤ (k : ℝ) / 2 <;> simp [hh]
      rw [hrew]; exact hw_int.indicator hms.compl
    have hpt_bd :
      ∀ h : EuclideanSpace ℝ (Fin 2),
        (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h| ≤
          (kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h) +
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) +
            kerEps k * ((1 + ‖h‖) * kerBump k h) := by
      intro h
      unfold kerApproxPrior; rw [ite_eq_left helt]
      have habs :
        |kerLimitPrior h -
              (((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h)| ≤
          (kerTailMass k / (1 - kerTailMass k)) * kerLimitPrior h +
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else kerLimitPrior h) +
            kerEps k * kerBump k h := by
        by_cases hh : h 0 ≤ (k : ℝ) / 2
        · simp only [kerTrunc, ite_eq_left hh]
          have hrew :
            kerLimitPrior h -
                ((1 - kerEps k) / (1 - kerTailMass k) * kerLimitPrior h + kerEps k * kerBump k h) =
              -(((1 - kerEps k) / (1 - kerTailMass k) - 1) * kerLimitPrior h +
                  kerEps k * kerBump k h) := by
            ring
          rw [hrew, abs_neg,
            abs_of_nonneg
              (add_nonneg (mul_nonneg hcoeff_nn (isPdf_kerLimitPrior.1 h))
                (mul_nonneg (kerEps_pos k).le (kerBump_nonneg k h)))]
          linarith [mul_le_mul_of_nonneg_right hcoeff_le (isPdf_kerLimitPrior.1 h)]
        · simp only [kerTrunc, ite_eq_right hh, mul_zero, zero_add]
          calc
            |kerLimitPrior h - kerEps k * kerBump k h| ≤
                |kerLimitPrior h| + |kerEps k * kerBump k h| :=
              abs_sub _ _
            _ = kerLimitPrior h + kerEps k * kerBump k h := by
              rw [abs_of_nonneg (isPdf_kerLimitPrior.1 h),
                abs_of_nonneg (mul_nonneg (kerEps_pos k).le (kerBump_nonneg k h))]
            _ ≤
                (kerTailMass k / (1 - kerTailMass k)) * kerLimitPrior h + kerLimitPrior h +
                  kerEps k * kerBump k h :=
              by
              linarith [mul_nonneg (div_nonneg (kerTailMass_pos k).le hr_lt1.le)
                  (isPdf_kerLimitPrior.1 h)]
      calc
        (1 + ‖h‖) *
              |kerLimitPrior h -
                  ((1 - kerEps k) / (1 - kerTailMass k) * kerTrunc k h + kerEps k * kerBump k h)| ≤
            (1 + ‖h‖) *
              ((kerTailMass k / (1 - kerTailMass k)) * kerLimitPrior h +
                (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else kerLimitPrior h) +
                kerEps k * kerBump k h) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
        _ =
            (kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h) +
              (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) +
              kerEps k * ((1 + ‖h‖) * kerBump k h) :=
          by split_ifs <;> ring
    have hdom_int :=
      ((hw_int.const_mul (kerTailMass k / (1 - kerTailMass k))).add ht2_int).add
        (hbump_w_int.const_mul (kerEps k))
    have hdiff_int :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 2) => (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h|)
        volume := by
      have hmeas :
        Measurable
          (fun h : EuclideanSpace ℝ (Fin 2) =>
            (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h|) := by
        have hmA : Measurable (kerApproxPrior k) := by
          have hdef :
            kerApproxPrior k = fun h =>
              ((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h := by
            funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
          rw [hdef]
          exact
            (measurable_const.mul (measurable_kerTrunc k)).add
              (measurable_const.mul (kerBump_continuous k).measurable)
        exact
          (continuous_const.add continuous_norm).measurable.mul
            (continuous_abs.measurable.comp (kerLimitPrior_continuous.measurable.sub hmA))
      refine
        hdom_int.mono' hmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => by
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
            exact hpt_bd h)
    rw [←
      ofReal_integral_eq_lintegral_ofReal hdiff_int
        (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
    calc
      ∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h| ∂volume ≤
          ∫ h : EuclideanSpace ℝ (Fin 2),
            ((kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h) +
              (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) +
              kerEps k * ((1 + ‖h‖) * kerBump k h)) ∂volume :=
        integral_mono hdiff_int hdom_int hpt_bd
      _ =
          (kerTailMass k / (1 - kerTailMass k)) *
              (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) +
            (∫ h : EuclideanSpace ℝ (Fin 2),
              (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume) +
            kerEps k * (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerBump k h ∂volume) :=
        by
        have ha :
          Integrable
            (fun h : EuclideanSpace ℝ (Fin 2) =>
              (kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h))
            volume :=
          hw_int.const_mul _
        have hc :
          Integrable (fun h : EuclideanSpace ℝ (Fin 2) => kerEps k * ((1 + ‖h‖) * kerBump k h))
            volume :=
          hbump_w_int.const_mul _
        have hadd1 := integral_add ha ht2_int
        have hadd2 := integral_add (ha.add ht2_int) hc
        dsimp only [Pi.add_apply] at hadd2
        rw [hadd2, hadd1, integral_const_mul, integral_const_mul]
      _ ≤
          (kerTailMass k / (1 - kerTailMass k)) *
              (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) +
            (∫ h : EuclideanSpace ℝ (Fin 2),
              (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume) +
            kerEps k * (1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1) :=
        by linarith [mul_le_mul_of_nonneg_left hbump_w_le (kerEps_pos k).le]
      _ < ε := hsum_lt
  · -- Part 2: `∫⁻ ‖ĥ^(K)(y) - ĥ(y)‖ₑ ∂obsLaw → ⊤`.
    let c1 : ℝ := (3 / 2 : ℝ) * ∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume
    have hc1_pos : 0 < c1 := by
      dsimp [c1]
      refine mul_pos (by norm_num) ?_
      rw [setIntegral_pos_iff_support_of_nonneg_ae
          (Filter.Eventually.of_forall fun z => (stdGauss1_pos z).le)
          stdGauss1_continuous.integrableOn_Icc]
      have hsupp : Function.support stdGauss1 ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
        ext z; simp [(stdGauss1_pos z).ne']
      rw [hsupp, Real.volume_Icc]; norm_num
    have hlow_real :
      Tendsto (fun k : ℕ => (c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)) atTop atTop := by
      have hcomp : Tendsto (fun k : ℕ => (k : ℝ) / 16) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 16)
      refine
        tendsto_atTop_mono' atTop ?_
          (hcomp.const_mul_atTop (div_pos hc1_pos (by norm_num : (0 : ℝ) < 2)))
      filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpow : ((k : ℝ) + 3) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
      have hk4_pos : 0 < ((k : ℝ) + 3) ^ 4 := pow_pos (by linarith) 4
      have hrat : (k : ℝ) / 16 ≤ (k : ℝ) ^ 5 / ((k : ℝ) + 3) ^ 4 := by
        rw [div_le_div_iff₀ (by norm_num) hk4_pos]
        calc
          (k : ℝ) * ((k : ℝ) + 3) ^ 4 ≤ (k : ℝ) * (2 * (k : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
          _ = (k : ℝ) ^ 5 * 16 := by ring
      calc
        c1 / 2 * ((k : ℝ) / 16) ≤ c1 / 2 * ((k : ℝ) ^ 5 / ((k : ℝ) + 3) ^ 4) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = c1 / 2 * (k : ℝ) ^ 5 * (((k : ℝ) + 3) ^ 4)⁻¹ := by ring
    have hlow_enn :
      Tendsto (fun k : ℕ => ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)))
        atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp hlow_real
    have hD_cond :
      ∀ᶠ k : ℕ in atTop,
        2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) ≤
          kerEps k * ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
      have hlim : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) ^ 2 / 16))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => -((k : ℝ) ^ 2 / 16)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                  (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const
              (by norm_num : (0 : ℝ) < 16))
        exact Real.tendsto_exp_atBot.comp h1
      let thr : ℝ := (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ))⁻¹
      filter_upwards [hlim.eventually
          (gt_mem_nhds
            (by
              dsimp [thr]; positivity : 0 < thr))] with
        k hk
      unfold kerEps
      have hsplit :
        Real.exp (-((k : ℝ) ^ 2 / 8)) =
          Real.exp (-((k : ℝ) ^ 2 / 16)) * Real.exp (-((k : ℝ) ^ 2 / 16)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4pi :
        ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ =
          (Real.sqrt 2)⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
          Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow, mul_inv]
      rw [hsplit, h4pi]
      have hpi_pos : 0 < ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ :=
        inv_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
      have hbound :
        2 * Real.exp (-((k : ℝ) ^ 2 / 16)) ≤ (Real.sqrt 2)⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
        have hlt := hk.le; dsimp [thr] at hlt
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have he14 : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
        rw [Real.exp_neg (1 / 4 : ℝ)]
        calc
          2 * Real.exp (-((k : ℝ) ^ 2 / 16)) ≤ 2 * (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hlt (by norm_num)
          _ = (Real.sqrt 2)⁻¹ * (Real.exp (1 / 4 : ℝ))⁻¹ := by field_simp
      calc
        2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
              (Real.exp (-((k : ℝ) ^ 2 / 16)) * Real.exp (-((k : ℝ) ^ 2 / 16))) =
            (2 * Real.exp (-((k : ℝ) ^ 2 / 16))) *
              (Real.exp (-((k : ℝ) ^ 2 / 16)) * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) :=
          by ring
        _ ≤
            ((Real.sqrt 2)⁻¹ * Real.exp (-(1 / 4 : ℝ))) *
              (Real.exp (-((k : ℝ) ^ 2 / 16)) * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) :=
          mul_le_mul_of_nonneg_right hbound (mul_nonneg (Real.exp_pos _).le hpi_pos.le)
        _ =
            Real.exp (-((k : ℝ) ^ 2 / 16)) * ((Real.sqrt 2)⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) *
              Real.exp (-(1 / 4 : ℝ)) :=
          by ring
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_enn tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun _ => le_top)
    filter_upwards [kerEps_lt_kerTailMass_eventually, hD_cond] with k helt hDk
    have hcoeff_le2 : (1 - kerEps k) / (1 - kerTailMass k) ≤ 2 := by
      have hr_lt : 1 / 2 ≤ 1 - kerTailMass k := by linarith [kerTailMass_le_half k]
      rw [div_le_iff₀ (by linarith)]; linarith [kerEps_pos k]
    have hcme_lower :
      ∀ y : EuclideanSpace ℝ (Fin 1),
        (k : ℝ) ≤ y 0 →
          y 0 ≤ (k : ℝ) + 1 →
          (k : ℝ) ^ 5 / 2 ≤
            ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ := by
      intro y hy1 hy2
      have hcoord :
        |(cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) 1| ≤
          ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
              cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ := by
        have h0 := cmeR_kerLimitPrior_snd y
        have hle :=
          abs_coord_le_norm_fin2 (1 : Fin 2)
            (cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
              cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y)
        simpa [h0] using hle
      refine le_trans ?_ hcoord
      let cK : ℝ := (1 - kerEps k) / (1 - kerTailMass k)
      have hcK_nn : 0 ≤ cK :=
        div_nonneg (by linarith [kerTailMass_le_half k]) (by linarith [kerTailMass_le_half k])
      let D1 : ℝ :=
        cK * ∫ h : EuclideanSpace ℝ (Fin 2), stdGauss1 (y 0 - h 0) * kerTrunc k h ∂volume
      let D2 : ℝ :=
        kerEps k * ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - (k : ℝ)) ^ 2 / 4))
      have hD1_int :
        Integrable (fun h : EuclideanSpace ℝ (Fin 2) => stdGauss1 (y 0 - h 0) * kerTrunc k h)
          volume := by
        refine
          ((integrable_kerTrunc k).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
            (((stdGauss1_continuous.comp
                    (continuous_const.sub
                      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).measurable.mul
                (measurable_kerTrunc k)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun h => by
              rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (kerTrunc_nonneg k h))]
              exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (kerTrunc_nonneg k h))
      have hD2_int :
        Integrable (fun h : EuclideanSpace ℝ (Fin 2) => stdGauss1 (y 0 - h 0) * kerBump k h)
          volume := by
        refine
          ((integrable_kerBump k).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
            ((stdGauss1_continuous.comp
                    (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).mul
                (kerBump_continuous k)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun h => by
              rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (kerBump_nonneg k h))]
              exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (kerBump_nonneg k h))
      have hD2_val :
        kerEps k * ∫ h : EuclideanSpace ℝ (Fin 2), stdGauss1 (y 0 - h 0) * kerBump k h ∂volume =
          D2 := by
        have hrew :
          (fun h : EuclideanSpace ℝ (Fin 2) => stdGauss1 (y 0 - h 0) * kerBump k h) = fun h =>
            (stdGauss1 (y 0 - h 0) * stdGauss1 (h 0 - (k : ℝ))) *
              stdGauss1 (h 1 - (k : ℝ) ^ 5) := by
          funext h; unfold kerBump; ring
        have hu_int :
          Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * stdGauss1 (t - (k : ℝ))) volume :=
          ((integrable_stdGauss1_sub (k : ℝ)).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
            ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
                (stdGauss1_continuous.comp
                  (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (stdGauss1_pos _).le)]
              exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (stdGauss1_pos _).le)
        rw [hrew, integral_fin2_mul hu_int (integrable_stdGauss1_sub _), integral_stdGauss1_sub,
          mul_one, integral_stdGauss1_conv]
        dsimp [D2]; ring
      have hfy_eq : fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y = D1 + D2 := by
        have hdef : kerApproxPrior k = fun h => cK * kerTrunc k h + kerEps k * kerBump k h := by
          funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
        unfold fyPDFR
        rw [hdef]
        simp_rw [noiseDens_projMatrixA]
        rw [show
            (fun h : EuclideanSpace ℝ (Fin 2) =>
                stdGauss1 (y 0 - h 0) * (cK * kerTrunc k h + kerEps k * kerBump k h)) =
              fun h =>
              cK * (stdGauss1 (y 0 - h 0) * kerTrunc k h) +
                kerEps k * (stdGauss1 (y 0 - h 0) * kerBump k h)
            by
            funext h; ring]
        rw [integral_add (hD1_int.const_mul cK) (hD2_int.const_mul (kerEps k)), integral_const_mul,
          integral_const_mul, hD2_val]
      have hD2_pos : 0 < D2 := by
        dsimp [D2]
        exact mul_pos (mul_pos (kerEps_pos k) (by positivity)) (Real.exp_pos _)
      have hD1_nn : 0 ≤ D1 :=
        mul_nonneg hcK_nn
          (integral_nonneg fun h => mul_nonneg (stdGauss1_pos _).le (kerTrunc_nonneg k h))
      have hD1_le_D2 : D1 ≤ D2 := by
        have hD1_bd :
          D1 ≤ 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) := by
          have hint_bd :
            ∫ h : EuclideanSpace ℝ (Fin 2), stdGauss1 (y 0 - h 0) * kerTrunc k h ∂volume ≤
              ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) := by
            refine
              le_trans
                (integral_mono hD1_int
                  ((integrable_kerTrunc k).const_mul
                    (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8))))
                  fun h => ?_)
                ?_
            · by_cases hh : h 0 ≤ (k : ℝ) / 2
              · apply mul_le_mul_of_nonneg_right _ (kerTrunc_nonneg k h)
                unfold stdGauss1
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply Real.exp_le_exp.mpr
                have hd : (k : ℝ) / 2 ≤ y 0 - h 0 := by linarith
                nlinarith
              · simp [kerTrunc, hh]
            · rw [integral_const_mul, integral_kerTrunc]
              exact mul_le_of_le_one_right (by positivity) (by linarith [kerTailMass_pos k])
          calc
            D1 =
                cK * ∫ h : EuclideanSpace ℝ (Fin 2), stdGauss1 (y 0 - h 0) * kerTrunc k h ∂volume :=
              rfl
            _ ≤ 2 * (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8))) :=
              mul_le_mul hcoeff_le2 hint_bd
                (integral_nonneg fun h => mul_nonneg (stdGauss1_pos _).le (kerTrunc_nonneg k h))
                (by norm_num)
            _ = 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) := by ring
        have hD2_lb :
          kerEps k * ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(1 / 4 : ℝ)) ≤ D2 := by
          dsimp [D2]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (kerEps_pos k).le (by positivity))
          apply Real.exp_le_exp.mpr
          nlinarith
        exact le_trans hD1_bd (le_trans hDk hD2_lb)
      have hnum_eq :
        (cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) 1 =
          (k : ℝ) ^ 5 * D2 / (D1 + D2) := by
        unfold cmeR
        have hfy_pos : 0 < fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y := by
          rw [hfy_eq]; linarith
        have hint_vec :
          Integrable
            (fun h : EuclideanSpace ℝ (Fin 2) =>
              ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
                  fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) •
                h)
            volume := by
          have hmA : Measurable (kerApproxPrior k) := by
            have hdef : kerApproxPrior k = fun h => cK * kerTrunc k h + kerEps k * kerBump k h := by
              funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
            rw [hdef]
            exact
              (measurable_const.mul (measurable_kerTrunc k)).add
                (measurable_const.mul (kerBump_continuous k).measurable)
          have hmn :
            Measurable
              (fun h : EuclideanSpace ℝ (Fin 2) =>
                noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) := by
            have :
              (fun h : EuclideanSpace ℝ (Fin 2) =>
                  noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) =
                fun h => stdGauss1 (y 0 - h 0) :=
              funext fun h => noiseDens_projMatrixA y h
            rw [this]
            exact
              (stdGauss1_continuous.comp
                  (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).measurable
          have hdom :=
            ((integrable_norm_kerLimitPrior.const_mul cK).add
                  ((integrable_norm_mul_kerBump k).const_mul (kerEps k))).const_mul
              (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ /
                fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y)
          refine
            hdom.mono' (((hmn.mul hmA).div_const _).smul measurable_id).aestronglyMeasurable
              (Filter.Eventually.of_forall fun h => ?_)
          rw [norm_smul,
            Real.norm_of_nonneg
              (div_nonneg
                (mul_nonneg
                  (by
                    rw [noiseDens_projMatrixA]; exact (stdGauss1_pos _).le)
                  ((isPdf_kerApproxPrior k).1 h))
                hfy_pos.le),
            noiseDens_projMatrixA, Pi.add_apply]
          have hAle : kerApproxPrior k h ≤ cK * kerLimitPrior h + kerEps k * kerBump k h := by
            have hdef : kerApproxPrior k h = cK * kerTrunc k h + kerEps k * kerBump k h := by
              unfold kerApproxPrior; rw [ite_eq_left helt]
            rw [hdef]
            linarith [mul_le_mul_of_nonneg_left (kerTrunc_le k h) hcK_nn]
          calc
            stdGauss1 (y 0 - h 0) * kerApproxPrior k h /
                    fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y *
                  ‖h‖ ≤
                ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
                      (cK * kerLimitPrior h + kerEps k * kerBump k h) /
                    fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y *
                  ‖h‖ :=
              by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
              apply div_le_div_of_nonneg_right _ hfy_pos.le
              exact
                mul_le_mul (stdGauss1_le_peak _) hAle ((isPdf_kerApproxPrior k).1 h) (by positivity)
            _ =
                (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ /
                    fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) *
                  (cK * (‖h‖ * kerLimitPrior h) + kerEps k * (‖h‖ * kerBump k h)) :=
              by ring
        have hproj :
          (∫ h : EuclideanSpace ℝ (Fin 2),
                ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
                    fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) •
                  h ∂volume)
              1 =
            ∫ h : EuclideanSpace ℝ (Fin 2),
              ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
                  fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) *
                h 1 ∂volume :=
          (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
              hint_vec).symm
        rw [hproj, hfy_eq]
        have hrew :
          (fun h : EuclideanSpace ℝ (Fin 2) =>
              ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
                  (D1 + D2)) *
                h 1) =
            fun h =>
            (D1 + D2)⁻¹ *
              (cK *
                  ((Set.indicator (Set.Iic ((k : ℝ) / 2))
                      (fun t => stdGauss1 (y 0 - t) * polyTail1 t) (h 0)) *
                    (h 1 * stdGauss1 (h 1))) +
                kerEps k *
                  ((stdGauss1 (y 0 - h 0) * stdGauss1 (h 0 - (k : ℝ))) *
                    (h 1 * stdGauss1 (h 1 - (k : ℝ) ^ 5)))) := by
          funext h; rw [noiseDens_projMatrixA]
          unfold kerApproxPrior; rw [ite_eq_left helt]
          unfold kerTrunc kerLimitPrior kerBump
          by_cases hh : h 0 ≤ (k : ℝ) / 2
          · rw [ite_eq_left hh, Set.indicator_of_mem (show h 0 ∈ Set.Iic ((k : ℝ) / 2) from hh)];
            ring
          · rw [ite_eq_right hh,
              Set.indicator_of_notMem (show h 0 ∉ Set.Iic ((k : ℝ) / 2) from hh)];
            ring
        rw [hrew, integral_const_mul]
        have hu1 :
          Integrable
            (Set.indicator (Set.Iic ((k : ℝ) / 2)) (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t))
            volume :=
          ((integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).indicator
                measurableSet_Iic).mono'
            ((((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
                    polyTail1_continuous).aestronglyMeasurable).indicator
              measurableSet_Iic)
            (Filter.Eventually.of_forall fun t => by
              by_cases ht : t ∈ Set.Iic ((k : ℝ) / 2)
              · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
                  Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
                exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le
              · simp [ht])
        have hv1 : Integrable (fun s : ℝ => s * stdGauss1 s) volume :=
          integrable_abs_mul_stdGauss1.mono'
            (continuous_id.mul stdGauss1_continuous).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos s)])
        have hu2 : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * stdGauss1 (t - (k : ℝ))) volume :=
          ((integrable_stdGauss1_sub (k : ℝ)).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
            ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
                (stdGauss1_continuous.comp
                  (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (stdGauss1_pos _).le)]
              exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (stdGauss1_pos _).le)
        have hv2 : Integrable (fun s : ℝ => s * stdGauss1 (s - (k : ℝ) ^ 5)) volume :=
          (integrable_abs_mul_stdGauss1_sub ((k : ℝ) ^ 5) (by positivity)).mono'
            (continuous_id.mul
                (stdGauss1_continuous.comp
                  (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos _)])
        rw [integral_add ((integrable_fin2_mul hu1 hv1).const_mul cK)
            ((integrable_fin2_mul hu2 hv2).const_mul (kerEps k)),
          integral_const_mul, integral_const_mul, integral_fin2_mul hu1 hv1,
          integral_fin2_mul hu2 hv2, integral_mul_stdGauss1_eq_zero, mul_zero, mul_zero, zero_add,
          integral_mul_stdGauss1_shift, integral_stdGauss1_conv]
        dsimp [D2]; ring
      rw [hnum_eq, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_div_iff₀ (by norm_num) (by linarith)]
      have hk5_nn : 0 ≤ (k : ℝ) ^ 5 := by positivity
      nlinarith
    -- Compute the `lintegral` lower bound over `S_k = [k, k+1]` (no integrability required!).
    have hp_meas :
      AEMeasurable
        (fun y : EuclideanSpace ℝ (Fin 1) =>
          ENNReal.ofReal (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y))
        volume :=
      (ENNReal.continuous_ofReal.comp continuous_fyPDFR_kerLimitPrior).measurable.aemeasurable
    have hm_cme_meas :
      ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsPdf f → Measurable f → Measurable (cmeR 1 2 1 Matrix.PosDef.one projMatrixA f) := by
      intro f _ hfm
      unfold cmeR
      have hfy_m : Measurable (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA f) := by
        unfold fyPDFR
        have hj :
          Measurable
            (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
              noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA p.1 p.2 * f p.2) := by
          simp_rw [noiseDens_projMatrixA]
          exact
            (stdGauss1_continuous.comp
                  (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
                    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
                      continuous_snd))).measurable.mul
              (hfm.comp measurable_snd)
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      have hj :
        Measurable
          (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
            ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA p.1 p.2 * f p.2) /
                fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA f p.1) •
              p.2) := by
        simp_rw [noiseDens_projMatrixA]
        exact
          (((stdGauss1_continuous.comp
                        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
                          ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
                            continuous_snd))).measurable.mul
                    (hfm.comp measurable_snd)).div
                (hfy_m.comp measurable_fst)).smul
            measurable_snd
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    have hmA_k : Measurable (kerApproxPrior k) := by
      have hdef :
        kerApproxPrior k = fun h =>
          ((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h := by
        funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
      rw [hdef]
      exact
        (measurable_const.mul (measurable_kerTrunc k)).add
          (measurable_const.mul (kerBump_continuous k).measurable)
    unfold obsLaw
    have hwd :=
      lintegral_withDensity_eq_lintegral_mul₀ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        hp_meas (g := fun y : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal
          ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
              cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖)
        (ENNReal.continuous_ofReal.measurable.comp
            ((hm_cme_meas (kerApproxPrior k) (isPdf_kerApproxPrior k) hmA_k).sub
                (hm_cme_meas kerLimitPrior isPdf_kerLimitPrior
                  kerLimitPrior_continuous.measurable)).norm).aemeasurable
    rw [hwd]
    let S_k : Set (EuclideanSpace ℝ (Fin 1)) := {y | (k : ℝ) ≤ y 0 ∧ y 0 ≤ (k : ℝ) + 1}
    have hSk_meas : MeasurableSet S_k :=
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurableSet.inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).measurableSet
    have hSk_vol : volume S_k = 1 := by
      have hpre : S_k = equivFin1Real ⁻¹' Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        ext y; simp [S_k, equivFin1Real, Set.mem_Icc]
      rw [hpre,
        measurePreserving_equivFin1Real.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]
      norm_num
    calc
      ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)) =
          ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)) * volume S_k :=
        by rw [hSk_vol, mul_one]
      _ = ∫⁻ _ in S_k, ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)) ∂volume :=
        by rw [setLIntegral_const]
      _ ≤
          ∫⁻ y in S_k,
            ENNReal.ofReal (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y) *
              ENNReal.ofReal
                ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                    cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ ∂volume :=
        by
        refine setLIntegral_mono' hSk_meas fun y hy => ?_
        have hp := fyPDFR_kerLimitPrior_lower k y hy.1 hy.2
        have hc := hcme_lower y hy.1 hy.2
        rw [← ENNReal.ofReal_mul (fyPDFR_kerLimitPrior_pos y).le]
        apply ENNReal.ofReal_le_ofReal
        calc
          (c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ) =
              (c1 * ((k : ℝ) + 3) ^ (-4 : ℤ)) * ((k : ℝ) ^ 5 / 2) :=
            by ring
          _ ≤
              fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y *
                ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                    cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ :=
            mul_le_mul hp hc (by positivity) (fyPDFR_kerLimitPrior_pos y).le
      _ ≤
          ∫⁻ y : EuclideanSpace ℝ (Fin 1),
            ENNReal.ofReal (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y) *
              ENNReal.ofReal
                ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                    cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ ∂volume :=
        setLIntegral_le_lintegral _ _

end KerNonzeroCounterexample

/-! ### Counterexample 5: Finite second moment is necessary for `L²` CME convergence -/

section FiniteSecondMomentNecessary

/-- Helper: `∫⁻_{t > k₀} c * (1 + t)⁻¹ dt = ⊤` for any `c > 0` and `k₀ : ℕ`. -/
private lemma lintegral_inv_one_add_eq_top (c : ℝ) (hc : 0 < c) (k0 : ℕ) :
    ∫⁻ t in Set.Ioi (k0 : ℝ), ENNReal.ofReal (c * (1 + t)⁻¹) ∂volume = ⊤ := by
  by_contra hne
  have hfin : ∫⁻ t in Set.Ioi (k0 : ℝ), ENNReal.ofReal (c * (1 + t)⁻¹) ∂volume < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  let s : ℕ → Set ℝ := fun j => Set.Ioc ((k0 + j : ℕ) : ℝ) ((k0 + j + 1 : ℕ) : ℝ)
  have hs_meas : ∀ j, MeasurableSet (s j) := fun _ => measurableSet_Ioc
  have hs_sub : ∀ j, s j ⊆ Set.Ioi (k0 : ℝ) := fun j t ht => by
    have : (k0 : ℝ) ≤ ((k0 + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k0 j
    exact lt_of_le_of_lt this ht.1
  have hs_disj : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with h | h
    · have : ((k0 + i + 1 : ℕ) : ℝ) ≤ ((k0 + j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k0 + i + 1 ≤ k0 + j)
      linarith [hti.2, htj.1]
    · have : ((k0 + j + 1 : ℕ) : ℝ) ≤ ((k0 + i : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k0 + j + 1 ≤ k0 + i)
      linarith [htj.2, hti.1]
  have htsum_le :
    (∑' j : ℕ, ENNReal.ofReal (c / ((k0 + j + 2 : ℕ) : ℝ))) ≤
      ∫⁻ t in Set.Ioi (k0 : ℝ), ENNReal.ofReal (c * (1 + t)⁻¹) ∂volume := by
    calc
      (∑' j : ℕ, ENNReal.ofReal (c / ((k0 + j + 2 : ℕ) : ℝ))) =
          ∑' j : ℕ, ENNReal.ofReal (c / ((k0 + j + 2 : ℕ) : ℝ)) * volume (s j) :=
        by
        refine tsum_congr fun j => ?_
        have hvol : volume (s j) = 1 := by
          rw [Real.volume_Ioc]
          norm_num [Nat.cast_add]
        rw [hvol, mul_one]
      _ = ∑' j : ℕ, ∫⁻ _ in s j, ENNReal.ofReal (c / ((k0 + j + 2 : ℕ) : ℝ)) ∂volume := by
        refine tsum_congr fun j => (setLIntegral_const _ _).symm
      _ ≤ ∑' j : ℕ, ∫⁻ t in s j, ENNReal.ofReal (c * (1 + t)⁻¹) ∂volume := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine setLIntegral_mono' (hs_meas j) fun t ht => ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 < 1 + t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) (k0 + j)]
        have hle : 1 + t ≤ ((k0 + j + 2 : ℕ) : ℝ) := by
          have := ht.2
          push_cast at this ⊢
          linarith
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hle) hc.le
      _ = ∫⁻ t in ⋃ j, s j, ENNReal.ofReal (c * (1 + t)⁻¹) ∂volume :=
        (lintegral_iUnion hs_meas hs_disj _).symm
      _ ≤ ∫⁻ t in Set.Ioi (k0 : ℝ), ENNReal.ofReal (c * (1 + t)⁻¹) ∂volume :=
        lintegral_mono_set (Set.iUnion_subset hs_sub)
  have htsum_ne_top : (∑' j : ℕ, ENNReal.ofReal (c / ((k0 + j + 2 : ℕ) : ℝ))) ≠ ⊤ :=
    (lt_of_le_of_lt htsum_le hfin).ne
  have hsumm_enn : Summable (fun j : ℕ => (ENNReal.ofReal (c / ((k0 + j + 2 : ℕ) : ℝ))).toReal) :=
    ENNReal.summable_toReal htsum_ne_top
  have hsumm_r : Summable (fun j : ℕ => c / ((k0 + j + 2 : ℕ) : ℝ)) := by
    refine hsumm_enn.congr fun j => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hsumm_inv : Summable (fun j : ℕ => (1 : ℝ) / ((j + (k0 + 2) : ℕ) : ℝ)) := by
    have h := hsumm_r.mul_left c⁻¹
    refine h.congr fun j => ?_
    have hcj : c⁻¹ * (c / ((k0 + j + 2 : ℕ) : ℝ)) = (1 : ℝ) / ((j + (k0 + 2) : ℕ) : ℝ) := by
      have hcast : ((k0 + j + 2 : ℕ) : ℝ) = ((j + (k0 + 2) : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcast]
      field_simp [hc.ne']
    exact hcj
  have hnot : ¬Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := Real.not_summable_one_div_natCast
  exact hnot ((summable_nat_add_iff (k0 + 2)).mp hsumm_inv)

/-- 1D heavy-tailed density `(1 + |t|)⁻³` (has finite first moment, infinite second moment). -/
@[expose]
public noncomputable def heavyTail1 (t : ℝ) : ℝ :=
  (1 + |t|) ^ (-3 : ℤ)

private lemma heavyTail1_pos (t : ℝ) : 0 < heavyTail1 t := by
  unfold heavyTail1
  exact zpow_pos (by linarith [abs_nonneg t]) _

private lemma heavyTail1_continuous : Continuous heavyTail1 := by
  unfold heavyTail1
  exact
    (continuous_const.add continuous_abs).zpow₀ (-3 : ℤ) fun t =>
      Or.inl (by linarith [abs_nonneg t] : 1 + |t| ≠ 0)

private lemma heavyTail1_even (t : ℝ) : heavyTail1 (-t) = heavyTail1 t := by
  unfold heavyTail1; simp

private lemma setIntegral_heavyTail1_Ioi (a : ℝ) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, heavyTail1 t ∂volume = (1 / 2 : ℝ) * (1 + a) ^ (-2 : ℤ) := by
  have hcongr : Set.EqOn heavyTail1 (fun t : ℝ => (1 + t) ^ (-3 : ℝ)) (Set.Ioi a) := by
    intro t ht
    unfold heavyTail1
    rw [abs_of_nonneg (by linarith [ht.out] : 0 ≤ t)]
    norm_cast
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hderiv :
    ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * (1 + u) ^ (-2 : ℝ)) ((1 + t) ^ (-3 : ℝ)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.out]
    have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 :
      HasDerivAt (fun u : ℝ => (1 + u) ^ (-2 : ℝ)) ((-2 : ℝ) * (1 + t) ^ ((-2 : ℝ) - 1)) t := by
      convert hd1.rpow_const (Or.inl hpos.ne') using 1; ring
    convert hd2.const_mul (-(1 / 2 : ℝ)) using 1
    norm_num; ring
  have hlim : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * (1 + u) ^ (-2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 1 + u) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have h2 : Tendsto (fun u : ℝ => (1 + u) ^ (-2 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
    simpa using h2.const_mul (-(1 / 2 : ℝ))
  have hint : IntegrableOn (fun t : ℝ => (1 + t) ^ (-3 : ℝ)) (Set.Ioi a) volume :=
    integrableOn_one_add_rpow_Ioi a (-3) ha (by norm_num)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  norm_cast; ring

private lemma integrable_heavyTail1 : Integrable heavyTail1 volume := by
  have hpos : IntegrableOn heavyTail1 (Set.Ioi 0) volume := by
    have hbase := integrableOn_one_add_rpow_Ioi 0 (-3) le_rfl (by norm_num)
    exact
      IntegrableOn.congr_fun hbase
        (fun t ht => by
          unfold heavyTail1
          rw [abs_of_nonneg (le_of_lt ht.out)]
          norm_cast)
        measurableSet_Ioi
  have hneg : IntegrableOn heavyTail1 (Set.Iio 0) volume := by
    have h :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)) |>.integrableOn_comp_preimage (s :=
        Set.Ioi 0) (MeasurableEquiv.neg ℝ).measurableEmbedding (f := heavyTail1)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext t; simp
    have h1 := h.mpr hpos
    rw [hpre] at h1
    exact h1.congr_fun (fun t _ => heavyTail1_even t) measurableSet_Iio
  have hzero : IntegrableOn heavyTail1 ({0} : Set ℝ) volume :=
    integrableOn_singleton (x := (0 : ℝ)) (hx := by simp)
  have hcov : (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0 = Set.univ := by
    ext t; simp
  rw [← integrableOn_univ, ← hcov]
  exact (hneg.union hzero).union hpos

private lemma integral_heavyTail1 : ∫ t : ℝ, heavyTail1 t ∂volume = 1 := by
  have hpos_eq : ∫ t in Set.Ioi (0 : ℝ), heavyTail1 t ∂volume = 1 / 2 := by
    rw [setIntegral_heavyTail1_Ioi 0 le_rfl]; norm_num
  have hneg_eq : ∫ t in Set.Iio (0 : ℝ), heavyTail1 t ∂volume = 1 / 2 := by
    have h :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)) |>.setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding heavyTail1 (Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext t; simp
    rw [hpre] at h
    have heq :
      ∫ t in Set.Iio (0 : ℝ), heavyTail1 (-t) ∂volume =
        ∫ t in Set.Iio (0 : ℝ), heavyTail1 t ∂volume := by
      congr 1; funext t; exact heavyTail1_even t
    rw [← heq, h, hpos_eq]
  have hcov : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext t; simp
  have hsplit :
    ∫ t : ℝ, heavyTail1 t ∂volume =
      (∫ t in Set.Iio (0 : ℝ), heavyTail1 t ∂volume) +
        (∫ t in Set.Ici (0 : ℝ), heavyTail1 t ∂volume) := by
    rw [← setIntegral_univ, ← hcov]
    exact
      setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h2 h1) measurableSet_Ici
        integrable_heavyTail1.integrableOn integrable_heavyTail1.integrableOn
  have hIci :
    ∫ t in Set.Ici (0 : ℝ), heavyTail1 t ∂volume = ∫ t in Set.Ioi (0 : ℝ), heavyTail1 t ∂volume :=
    integral_Ici_eq_integral_Ioi
  rw [hsplit, hIci, hneg_eq, hpos_eq]; norm_num

private lemma integrable_abs_mul_heavyTail1 :
    Integrable (fun t : ℝ => |t| * heavyTail1 t) volume := by
  have hdom : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) volume := by
    have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) (Set.Ioi 0) volume := by
      have hbase := integrableOn_one_add_rpow_Ioi 0 (-2) le_rfl (by norm_num)
      exact
        IntegrableOn.congr_fun hbase
          (fun t ht => by
            rw [abs_of_nonneg (le_of_lt ht.out)]; norm_cast)
          measurableSet_Ioi
    have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) (Set.Iio 0) volume := by
      have h :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)) |>.integrableOn_comp_preimage (s :=
          Set.Ioi 0) (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ =>
          (1 + |t|) ^ (-2 : ℤ))
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
        ext t; simp
      have h1 := h.mpr hpos
      rw [hpre] at h1
      exact h1.congr_fun (fun t _ => by simp) measurableSet_Iio
    have hzero : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-2 : ℤ)) ({0} : Set ℝ) volume :=
      integrableOn_singleton (x := (0 : ℝ)) (hx := by simp)
    have hcov : (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0 = Set.univ := by
      ext t; simp
    rw [← integrableOn_univ, ← hcov]
    exact (hneg.union hzero).union hpos
  refine
    hdom.mono' ((continuous_abs.mul heavyTail1_continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
  have hpos : 0 < 1 + |t| := by linarith [abs_nonneg t]
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (heavyTail1_pos t).le)]
  unfold heavyTail1
  calc
    |t| * (1 + |t|) ^ (-3 : ℤ) ≤ (1 + |t|) * (1 + |t|) ^ (-3 : ℤ) :=
      mul_le_mul_of_nonneg_right (by linarith) (zpow_pos hpos _).le
    _ = (1 + |t|) ^ (-2 : ℤ) := by
      rw [← zpow_one_add₀ hpos.ne']; norm_num

/-- Heavy-tailed prior density on `EuclideanSpace ℝ (Fin 1)`: `h ↦ (1 + |h 0|)⁻³`. -/
@[expose]
public noncomputable def heavyTailPrior (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  heavyTail1 (h 0)

public theorem isPdf_heavyTailPrior : IsPdf heavyTailPrior := by
  refine ⟨fun h => (heavyTail1_pos (h 0)).le, ?_⟩
  have hcomp :
    ∫ h : EuclideanSpace ℝ (Fin 1), heavyTailPrior h ∂volume = ∫ t : ℝ, heavyTail1 t ∂volume :=
    measurePreserving_equivFin1Real.integral_comp' (g := heavyTail1)
  rw [hcomp, integral_heavyTail1]

public theorem integrable_norm_mul_heavyTailPrior :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * heavyTailPrior h) volume := by
  have heq :
    (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * heavyTailPrior h) =
      (fun t : ℝ => |t| * heavyTail1 t) ∘ equivFin1Real := by
    funext h
    have hnorm : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    simp [heavyTailPrior, equivFin1Real, hnorm]
  rw [heq]
  exact measurePreserving_equivFin1Real.integrable_comp_of_integrable integrable_abs_mul_heavyTail1

/-- **Counterexample 5 (`finite_second_moment_necessary_for_L2`)**:
The heavy-tailed prior `f_H(h) = (1 + |h₀|)⁻³` on `ℝ` is a continuous PDF with finite first
moment, yet has infinite second moment and its CME under `Y = H + N` (`N ~ N(0, 1)`) satisfies
`E[‖ĥ(Y)‖²] = ∞`. -/
public theorem finite_second_moment_necessary_for_L2 :
    let fh := heavyTailPrior
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hS : S.PosDef := Matrix.PosDef.one
    IsPdf fh ∧
      Continuous fh ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume ∧
      (∫⁻ h : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (‖h‖ ^ 2 * fh h) ∂volume = ⊤) ∧
      (∫⁻ y : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (‖cmeR 1 1 S hS A fh y‖ ^ 2) ∂(obsLaw 1 1 S hS A fh) =
        ⊤) := by
  intro fh A S hS
  have hpdf : IsPdf fh := isPdf_heavyTailPrior
  have hcont : Continuous fh :=
    heavyTail1_continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume :=
    integrable_norm_mul_heavyTailPrior
  have hnoise :
    ∀ y h : EuclideanSpace ℝ (Fin 1), noiseDensR 1 1 S hS A y h = stdGauss1 (y 0 - h 0) := by
    intro y h
    rw [noiseDens1D_eq y h]
    unfold stdGauss1
    simp
  -- Infinite second moment of `fh`
  have hsmom_top :
    ∫⁻ h : EuclideanSpace ℝ (Fin 1), ENNReal.ofReal (‖h‖ ^ 2 * fh h) ∂volume = ⊤ := by
    have heq :
      (fun h : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (‖h‖ ^ 2 * fh h)) = fun h =>
        ENNReal.ofReal ((equivFin1Real h) ^ 2 * heavyTail1 (equivFin1Real h)) := by
      funext h
      have hnorm : ‖h‖ = |h 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      simp [fh, heavyTailPrior, equivFin1Real, hnorm]
    rw [heq,
      measurePreserving_equivFin1Real.lintegral_comp_emb equivFin1Real.measurableEmbedding (f :=
        fun t : ℝ => ENNReal.ofReal (t ^ 2 * heavyTail1 t))]
    refine top_unique ?_
    rw [← lintegral_inv_one_add_eq_top (1 / 4) (by norm_num) 1]
    push_cast
    calc
      ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal ((1 / 4) * (1 + t)⁻¹) ∂volume ≤
          ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ 2 * heavyTail1 t) ∂volume :=
        by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
        have ht1 : 1 < t := ht.out
        have hpos : 0 < 1 + t := by linarith
        have hht_eq : heavyTail1 t = (1 + t) ^ (-3 : ℤ) := by
          unfold heavyTail1; rw [abs_of_pos (by linarith)]
        rw [hht_eq]
        have ht2 : (1 + t) ^ 2 / 4 ≤ t ^ 2 := by nlinarith
        calc
          (1 / 4 : ℝ) * (1 + t)⁻¹ = (1 + t) ^ 2 / 4 * (1 + t) ^ (-3 : ℤ) := by
            have hinv : (1 + t)⁻¹ = (1 + t) ^ (-1 : ℤ) := by rw [_root_.zpow_neg_one]
            rw [hinv]
            have hpow : (1 + t) ^ 2 * (1 + t) ^ (-3 : ℤ) = (1 + t) ^ (-1 : ℤ) := by
              rw [← zpow_natCast (1 + t) 2, ← zpow_add₀ hpos.ne']; norm_num
            calc
              (1 / 4 : ℝ) * (1 + t) ^ (-1 : ℤ) = (1 / 4 : ℝ) * ((1 + t) ^ 2 * (1 + t) ^ (-3 : ℤ)) :=
                by rw [hpow]
              _ = (1 + t) ^ 2 / 4 * (1 + t) ^ (-3 : ℤ) := by ring
          _ ≤ t ^ 2 * (1 + t) ^ (-3 : ℤ) := mul_le_mul_of_nonneg_right ht2 (zpow_pos hpos _).le
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * heavyTail1 t) ∂volume := setLIntegral_le_lintegral _ _
  -- Formula for `fyPDFR` in 1D
  have hfy_eq :
    ∀ y : EuclideanSpace ℝ (Fin 1),
      fyPDFR 1 1 S hS A fh y = ∫ t : ℝ, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume := by
    intro y
    unfold fyPDFR
    have heq :
      (fun h : EuclideanSpace ℝ (Fin 1) => noiseDensR 1 1 S hS A y h * fh h) = fun h =>
        stdGauss1 (y 0 - equivFin1Real h) * heavyTail1 (equivFin1Real h) := by
      funext h; rw [hnoise y h]; rfl
    rw [heq]
    exact
      measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
        stdGauss1 (y 0 - t) * heavyTail1 t)
  have hint_fy :
    ∀ y : EuclideanSpace ℝ (Fin 1),
      Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * heavyTail1 t) volume := by
    intro y
    refine
      (integrable_heavyTail1.const_mul ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹).mono'
        ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
            heavyTail1_continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos t).le)]
    exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (heavyTail1_pos t).le
  have hfy_pos : ∀ y : EuclideanSpace ℝ (Fin 1), 0 < fyPDFR 1 1 S hS A fh y := by
    intro y
    rw [hfy_eq y]
    refine
      integral_pos_of_integrable_nonneg_nonzero (f := fun t => stdGauss1 (y 0 - t) * heavyTail1 t)
        ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul heavyTail1_continuous)
        (hint_fy y) (fun t => mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos t).le) (x := 0)
        (mul_pos (stdGauss1_pos _) (heavyTail1_pos _)).ne'
  -- Lower bound `p(y) ≥ c₁ * (y + 2)⁻³` for `y ≥ 1`
  let c1 : ℝ := stdGauss1 1
  have hc1_pos : 0 < c1 := stdGauss1_pos 1
  have hfy_lower :
    ∀ y : EuclideanSpace ℝ (Fin 1),
      1 ≤ y 0 → c1 * (y 0 + 2) ^ (-3 : ℤ) ≤ fyPDFR 1 1 S hS A fh y := by
    intro y hy
    rw [hfy_eq y]
    have hvol : (volume.real (Set.Icc (y 0) (y 0 + 1))) = 1 := by
      rw [Measure.real, Real.volume_Icc]; norm_num
    calc
      c1 * (y 0 + 2) ^ (-3 : ℤ) =
          ∫ _ in Set.Icc (y 0) (y 0 + 1), c1 * (y 0 + 2) ^ (-3 : ℤ) ∂volume :=
        by rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
      _ ≤ ∫ t in Set.Icc (y 0) (y 0 + 1), stdGauss1 (y 0 - t) * heavyTail1 t ∂volume := by
        refine
          setIntegral_mono_on
            (integrableOn_const
              (by
                rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
            (hint_fy y).integrableOn measurableSet_Icc fun t ht => ?_
        have hphi : c1 ≤ stdGauss1 (y 0 - t) := by
          unfold c1 stdGauss1
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [ht.1, ht.2]
        have hht : (y 0 + 2) ^ (-3 : ℤ) ≤ heavyTail1 t := by
          unfold heavyTail1
          have ht0 : 0 ≤ t := by linarith [ht.1]
          rw [abs_of_nonneg ht0]
          have hle : 1 + t ≤ y 0 + 2 := by linarith [ht.2]
          have hpos : 0 < 1 + t := by linarith
          rw [_root_.zpow_neg, _root_.zpow_neg]
          exact inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hle 3)
        exact
          mul_le_mul hphi hht (zpow_pos (by linarith : (0 : ℝ) < y 0 + 2) _).le (stdGauss1_pos _).le
      _ ≤ ∫ t : ℝ, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume :=
        setIntegral_le_integral (hint_fy y)
          (Filter.Eventually.of_forall fun t =>
            mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos t).le)
  -- Coordinate-0 formula for `cmeR`
  have hcme0_eq :
    ∀ y : EuclideanSpace ℝ (Fin 1),
      (cmeR 1 1 S hS A fh y) 0 =
        (∫ t : ℝ, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume) / fyPDFR 1 1 S hS A fh y := by
    intro y
    unfold cmeR
    have hint_vec :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          ((noiseDensR 1 1 S hS A y h * fh h) / fyPDFR 1 1 S hS A fh y) • h)
        volume := by
      have hmeas :
        AEStronglyMeasurable
          (fun h : EuclideanSpace ℝ (Fin 1) =>
            ((noiseDensR 1 1 S hS A y h * fh h) / fyPDFR 1 1 S hS A fh y) • h)
          volume := by
        refine
          ((((stdGauss1_continuous.comp
                            ((continuous_const (y := y 0)).sub
                              (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).mul
                        hcont).div_const
                    (fyPDFR 1 1 S hS A fh y)).smul
                continuous_id).aestronglyMeasurable.congr
            (Filter.Eventually.of_forall fun h => by
              change
                (stdGauss1 (y 0 - h 0) * fh h / fyPDFR 1 1 S hS A fh y) • h =
                  (noiseDensR 1 1 S hS A y h * fh h / fyPDFR 1 1 S hS A fh y) • h
              rw [hnoise y h])
      refine
        (hfmom.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ / fyPDFR 1 1 S hS A fh y)).mono' hmeas
          (Filter.Eventually.of_forall fun h => ?_)
      rw [hnoise y h, norm_smul,
        Real.norm_of_nonneg
          (show 0 ≤ stdGauss1 (y 0 - h 0) * fh h / fyPDFR 1 1 S hS A fh y from
            div_nonneg (mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos (h 0)).le) (hfy_pos y).le)]
      calc
        (stdGauss1 (y 0 - h 0) * fh h) / fyPDFR 1 1 S hS A fh y * ‖h‖ ≤
            (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * fh h) / fyPDFR 1 1 S hS A fh y * ‖h‖ :=
          by
          have hfh_nn : 0 ≤ fh h := (heavyTail1_pos (h 0)).le
          have hfy_nn : 0 ≤ fyPDFR 1 1 S hS A fh y := (hfy_pos y).le
          have hle := stdGauss1_le_peak (y 0 - h 0)
          exact
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hfh_nn) hfy_nn)
              (norm_nonneg h)
        _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ / fyPDFR 1 1 S hS A fh y) * (‖h‖ * fh h) := by ring
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_vec
    change
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
          (∫ h, ((noiseDensR 1 1 S hS A y h * fh h) / fyPDFR 1 1 S hS A fh y) • h ∂volume) =
        _
    rw [← hproj]
    have hsimp :
      (fun h : EuclideanSpace ℝ (Fin 1) =>
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
            (((noiseDensR 1 1 S hS A y h * fh h) / fyPDFR 1 1 S hS A fh y) • h)) =
        fun h =>
        equivFin1Real h * (stdGauss1 (y 0 - equivFin1Real h) * heavyTail1 (equivFin1Real h)) /
          fyPDFR 1 1 S hS A fh y := by
      funext h
      change ((noiseDensR 1 1 S hS A y h * fh h) / fyPDFR 1 1 S hS A fh y) * h 0 = _
      rw [hnoise y h]
      change
        (stdGauss1 (y 0 - h 0) * heavyTail1 (h 0) / fyPDFR 1 1 S hS A fh y) * h 0 =
          h 0 * (stdGauss1 (y 0 - h 0) * heavyTail1 (h 0)) / fyPDFR 1 1 S hS A fh y
      ring
    rw [hsimp,
      measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
        t * (stdGauss1 (y 0 - t) * heavyTail1 t) / fyPDFR 1 1 S hS A fh y),
      integral_div]
  -- Lower bound `cmeR(y) 0 ≥ y 0 / 4` for all sufficiently large `y 0`
  let M1 : ℝ := ∫ t : ℝ, |t| * heavyTail1 t ∂volume
  have hM1_nonneg : 0 ≤ M1 :=
    integral_nonneg fun t => mul_nonneg (abs_nonneg t) (heavyTail1_pos t).le
  have htail_lim :
    Tendsto (fun u : ℝ => (2 + 4 * M1) * (u + 2) ^ 3 * Real.exp (-u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (u + 2) ^ 3 * Real.exp (-(u + 2))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_id)
    have h2 :
      Tendsto (fun u : ℝ => (2 + 4 * M1) * Real.exp 2 * ((u + 2) ^ 3 * Real.exp (-(u + 2)))) atTop
        (𝓝 0) := by
      simpa using h1.const_mul ((2 + 4 * M1) * Real.exp 2)
    refine h2.congr fun u => ?_
    have hexp : Real.exp 2 * Real.exp (-(u + 2)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (2 + 4 * M1) * Real.exp 2 * ((u + 2) ^ 3 * Real.exp (-(u + 2))) =
          (2 + 4 * M1) * (u + 2) ^ 3 * (Real.exp 2 * Real.exp (-(u + 2))) :=
        by ring
      _ = (2 + 4 * M1) * (u + 2) ^ 3 * Real.exp (-u) := by rw [hexp]
  have hev_y : ∀ᶠ u : ℝ in atTop, (2 + 4 * M1) * (u + 2) ^ 3 * Real.exp (-u) ≤ c1 := by
    filter_upwards [htail_lim.eventually (ge_mem_nhds hc1_pos)] with u hu
    exact hu
  obtain ⟨R0, hR0⟩ := Filter.eventually_atTop.mp hev_y
  let k0 : ℕ := max 8 (Nat.ceil R0)
  have hk0_ge8 : (8 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast le_max_left 8 (Nat.ceil R0)
  have hk0_geR0 : R0 ≤ (k0 : ℝ) :=
    le_trans (Nat.le_ceil R0) (by exact_mod_cast le_max_right 8 (Nat.ceil R0))
  have hcme_lower :
    ∀ y : EuclideanSpace ℝ (Fin 1), (k0 : ℝ) ≤ y 0 → y 0 / 4 ≤ (cmeR 1 1 S hS A fh y) 0 := by
    intro y hy
    have hy1 : 1 ≤ y 0 := by linarith
    have hy8 : 8 ≤ y 0 := by linarith
    have hbound : (2 + 4 * M1) * (y 0 + 2) ^ 3 * Real.exp (-(y 0)) ≤ c1 :=
      hR0 (y 0) (le_trans hk0_geR0 hy)
    have hexp_cmp : Real.exp (-(y 0 ^ 2 / 8)) ≤ Real.exp (-(y 0)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpeak_le1 : ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ ((1 : ℝ) / 2) := Real.one_le_rpow h1 (by norm_num)
      exact inv_le_one_of_one_le₀ h2
    have hphi_tail : ∀ t : ℝ, t < y 0 / 2 → stdGauss1 (y 0 - t) ≤ Real.exp (-(y 0 ^ 2 / 8)) := by
      intro t ht
      unfold stdGauss1
      calc
        ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - t) ^ 2 / 2)) ≤
            1 * Real.exp (-(y 0 ^ 2 / 8)) :=
          by
          refine mul_le_mul hpeak_le1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le zero_le_one
          nlinarith
        _ = Real.exp (-(y 0 ^ 2 / 8)) := one_mul _
    have hint_num : Integrable (fun t : ℝ => t * (stdGauss1 (y 0 - t) * heavyTail1 t)) volume := by
      refine
        (integrable_abs_mul_heavyTail1.const_mul ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹).mono'
          (continuous_id.mul
              ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
                heavyTail1_continuous)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdGauss1_pos _).le,
        Real.norm_of_nonneg (heavyTail1_pos _).le]
      calc
        |t| * (stdGauss1 (y 0 - t) * heavyTail1 t) ≤
            |t| * (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * heavyTail1 t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (heavyTail1_pos t).le) (abs_nonneg t)
        _ = ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (|t| * heavyTail1 t) := by ring
    let S_low : Set ℝ := Set.Iio (y 0 / 2)
    let S_hi : Set ℝ := Set.Ici (y 0 / 2)
    have hcov : S_low ∪ S_hi = Set.univ := by
      ext t; simp [S_low, S_hi]
    have hdisj : Disjoint S_low S_hi := Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h2 h1
    have hlow_mass :
      ∫ t in S_low, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume ≤ Real.exp (-(y 0 ^ 2 / 8)) := by
      calc
        ∫ t in S_low, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume ≤
            ∫ t in S_low, Real.exp (-(y 0 ^ 2 / 8)) * heavyTail1 t ∂volume :=
          by
          refine
            setIntegral_mono_on (hint_fy y).integrableOn
              (integrable_heavyTail1.const_mul _).integrableOn measurableSet_Iio fun t ht =>
              mul_le_mul_of_nonneg_right (hphi_tail t ht) (heavyTail1_pos t).le
        _ ≤ ∫ t : ℝ, Real.exp (-(y 0 ^ 2 / 8)) * heavyTail1 t ∂volume :=
          setIntegral_le_integral (integrable_heavyTail1.const_mul _)
            (Filter.Eventually.of_forall fun t =>
              mul_nonneg (Real.exp_pos _).le (heavyTail1_pos t).le)
        _ = Real.exp (-(y 0 ^ 2 / 8)) * 1 := by rw [integral_const_mul, integral_heavyTail1]
        _ = Real.exp (-(y 0 ^ 2 / 8)) := mul_one _
    have hlow_num :
      -(M1 * Real.exp (-(y 0 ^ 2 / 8))) ≤
        ∫ t in S_low, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume := by
      have hint_abs :
        Integrable (fun t : ℝ => |t| * (stdGauss1 (y 0 - t) * heavyTail1 t)) volume := by
        refine hint_num.norm.congr (Filter.Eventually.of_forall fun t => ?_)
        change
          ‖t * (stdGauss1 (y 0 - t) * heavyTail1 t)‖ = |t| * (stdGauss1 (y 0 - t) * heavyTail1 t)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (stdGauss1_pos _) (heavyTail1_pos _))]
      have habs_le :
        ∫ t in S_low, |t| * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume ≤
          M1 * Real.exp (-(y 0 ^ 2 / 8)) := by
        calc
          ∫ t in S_low, |t| * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume ≤
              ∫ t in S_low, Real.exp (-(y 0 ^ 2 / 8)) * (|t| * heavyTail1 t) ∂volume :=
            by
            refine
              setIntegral_mono_on hint_abs.integrableOn
                (integrable_abs_mul_heavyTail1.const_mul _).integrableOn measurableSet_Iio
                fun t ht => ?_
            have hle := hphi_tail t ht
            calc
              |t| * (stdGauss1 (y 0 - t) * heavyTail1 t) =
                  stdGauss1 (y 0 - t) * (|t| * heavyTail1 t) :=
                by ring
              _ ≤ Real.exp (-(y 0 ^ 2 / 8)) * (|t| * heavyTail1 t) :=
                mul_le_mul_of_nonneg_right hle (mul_nonneg (abs_nonneg t) (heavyTail1_pos t).le)
          _ ≤ ∫ t : ℝ, Real.exp (-(y 0 ^ 2 / 8)) * (|t| * heavyTail1 t) ∂volume :=
            setIntegral_le_integral (integrable_abs_mul_heavyTail1.const_mul _)
              (Filter.Eventually.of_forall fun t =>
                mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg t) (heavyTail1_pos t).le))
          _ = M1 * Real.exp (-(y 0 ^ 2 / 8)) := by
            rw [integral_const_mul]; dsimp [M1]; ring
      have h1 :
        -(∫ t in S_low, |t| * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume) ≤
          ∫ t in S_low, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume := by
        rw [← integral_neg]
        refine
          setIntegral_mono_on hint_abs.neg.integrableOn hint_num.integrableOn measurableSet_Iio
            fun t _ => ?_
        have hpos : 0 ≤ stdGauss1 (y 0 - t) * heavyTail1 t :=
          mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos t).le
        have := neg_abs_le t
        nlinarith
      linarith
    have hhi_num :
      (y 0 / 2) * (fyPDFR 1 1 S hS A fh y - Real.exp (-(y 0 ^ 2 / 8))) ≤
        ∫ t in S_hi, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume := by
      have hsplit_p :
        fyPDFR 1 1 S hS A fh y =
          (∫ t in S_low, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume) +
            (∫ t in S_hi, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume) := by
        rw [hfy_eq y, ← setIntegral_univ, ← hcov,
          setIntegral_union hdisj measurableSet_Ici (hint_fy y).integrableOn
            (hint_fy y).integrableOn]
      have hhi_mass :
        fyPDFR 1 1 S hS A fh y - Real.exp (-(y 0 ^ 2 / 8)) ≤
          ∫ t in S_hi, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume := by
        linarith
      calc
        (y 0 / 2) * (fyPDFR 1 1 S hS A fh y - Real.exp (-(y 0 ^ 2 / 8))) ≤
            (y 0 / 2) * ∫ t in S_hi, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume :=
          mul_le_mul_of_nonneg_left hhi_mass (by linarith)
        _ = ∫ t in S_hi, (y 0 / 2) * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume :=
          (integral_const_mul _ _).symm
        _ ≤ ∫ t in S_hi, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume := by
          refine
            setIntegral_mono_on ((hint_fy y).const_mul _).integrableOn hint_num.integrableOn
              measurableSet_Ici fun t ht =>
              mul_le_mul_of_nonneg_right ht (mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos t).le)
    have hsplit_num :
      ∫ t : ℝ, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume =
        (∫ t in S_low, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume) +
          (∫ t in S_hi, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume) := by
      rw [← setIntegral_univ, ← hcov,
        setIntegral_union hdisj measurableSet_Ici hint_num.integrableOn hint_num.integrableOn]
    have hnum_ge :
      (y 0 / 4) * fyPDFR 1 1 S hS A fh y ≤
        ∫ t : ℝ, t * (stdGauss1 (y 0 - t) * heavyTail1 t) ∂volume := by
      have hp_lo := hfy_lower y hy1
      have hpos3 : 0 < (y 0 + 2) ^ 3 := by positivity
      have herr_le :
        (y 0 / 2 + M1) * Real.exp (-(y 0 ^ 2 / 8)) ≤ (y 0 / 4) * fyPDFR 1 1 S hS A fh y := by
        have hstep1 : (y 0 / 2 + M1) ≤ (y 0 / 4) * (2 + 4 * M1) := by nlinarith
        have hstep2 : (2 + 4 * M1) * Real.exp (-(y 0 ^ 2 / 8)) ≤ c1 * (y 0 + 2) ^ (-3 : ℤ) := by
          have : (2 + 4 * M1) * Real.exp (-(y 0 ^ 2 / 8)) * (y 0 + 2) ^ 3 ≤ c1 := by
            calc
              (2 + 4 * M1) * Real.exp (-(y 0 ^ 2 / 8)) * (y 0 + 2) ^ 3 =
                  (2 + 4 * M1) * (y 0 + 2) ^ 3 * Real.exp (-(y 0 ^ 2 / 8)) :=
                by ring
              _ ≤ (2 + 4 * M1) * (y 0 + 2) ^ 3 * Real.exp (-(y 0)) := by gcongr
              _ ≤ c1 := hbound
          rw [_root_.zpow_neg, show (y 0 + 2) ^ (3 : ℤ) = (y 0 + 2) ^ 3 by norm_cast, ←
            div_eq_mul_inv, le_div_iff₀ hpos3]
          exact this
        calc
          (y 0 / 2 + M1) * Real.exp (-(y 0 ^ 2 / 8)) ≤
              (y 0 / 4) * (2 + 4 * M1) * Real.exp (-(y 0 ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
          _ = (y 0 / 4) * ((2 + 4 * M1) * Real.exp (-(y 0 ^ 2 / 8))) := by ring
          _ ≤ (y 0 / 4) * (c1 * (y 0 + 2) ^ (-3 : ℤ)) :=
            mul_le_mul_of_nonneg_left hstep2 (by linarith)
          _ ≤ (y 0 / 4) * fyPDFR 1 1 S hS A fh y := mul_le_mul_of_nonneg_left hp_lo (by linarith)
      linarith
    rw [hcme0_eq y, le_div_iff₀ (hfy_pos y)]
    exact hnum_ge
  -- Conclude `∫⁻ ‖ĥ(y)‖² ∂obsLaw = ⊤`
  have hp_meas :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (fyPDFR 1 1 S hS A fh y))
      volume := by
    have hcont_fy : Continuous (fyPDFR 1 1 S hS A fh) := by
      have heq :
        fyPDFR 1 1 S hS A fh = fun y => ∫ t : ℝ, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume :=
        funext hfy_eq
      rw [heq]
      refine
        continuous_of_dominated (bound := fun t => ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * heavyTail1 t)
          (fun y =>
            ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
                heavyTail1_continuous).aestronglyMeasurable)
          (fun y => Filter.Eventually.of_forall fun t => ?_) (integrable_heavyTail1.const_mul _)
          (Filter.Eventually.of_forall fun t =>
            (stdGauss1_continuous.comp
                  ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const)).mul
              continuous_const)
      rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (heavyTail1_pos t).le)]
      exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (heavyTail1_pos t).le
    exact (ENNReal.continuous_ofReal.comp hcont_fy).measurable.aemeasurable
  have hcme_meas : Measurable (cmeR 1 1 S hS A fh) := by
    unfold cmeR
    have hfy_m : Measurable (fyPDFR 1 1 S hS A fh) := by
      have heq :
        fyPDFR 1 1 S hS A fh = fun y => ∫ t : ℝ, stdGauss1 (y 0 - t) * heavyTail1 t ∂volume :=
        funext hfy_eq
      rw [heq]
      have hj :
        Measurable
          (fun p : EuclideanSpace ℝ (Fin 1) × ℝ => stdGauss1 (p.1 0 - p.2) * heavyTail1 p.2) :=
        (stdGauss1_continuous.comp
              (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
                continuous_snd)).measurable.mul
          (heavyTail1_continuous.measurable.comp measurable_snd)
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    have hj :
      Measurable
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
          ((noiseDensR 1 1 S hS A p.1 p.2 * fh p.2) / fyPDFR 1 1 S hS A fh p.1) • p.2) := by
      simp_rw [hnoise]
      exact
        (((stdGauss1_continuous.comp
                      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
                        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
                          continuous_snd))).measurable.mul
                  (hcont.measurable.comp measurable_snd)).div
              (hfy_m.comp measurable_fst)).smul
          measurable_snd
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨hpdf, hcont, hfmom, hsmom_top, ?_⟩
  unfold obsLaw
  have hwd :=
    lintegral_withDensity_eq_lintegral_mul₀ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      hp_meas (g := fun y : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (‖cmeR 1 1 S hS A fh y‖ ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp (hcme_meas.norm.pow_const 2)).aemeasurable
  rw [hwd]
  refine top_unique ?_
  rw [← lintegral_inv_one_add_eq_top (c1 / 512) (by positivity) k0]
  have hsub :
    ∫⁻ t in Set.Ioi (k0 : ℝ), ENNReal.ofReal ((c1 / 512) * (1 + t)⁻¹) ∂volume ≤
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin 1) | (k0 : ℝ) < y 0},
        ENNReal.ofReal (fyPDFR 1 1 S hS A fh y) *
          ENNReal.ofReal (‖cmeR 1 1 S hS A fh y‖ ^ 2) ∂volume := by
    have hpre :
      {y : EuclideanSpace ℝ (Fin 1) | (k0 : ℝ) < y 0} = equivFin1Real ⁻¹' Set.Ioi (k0 : ℝ) := by
      ext y; simp [equivFin1Real]
    rw [hpre]
    have heq_l :
      ∫⁻ t in Set.Ioi (k0 : ℝ), ENNReal.ofReal ((c1 / 512) * (1 + t)⁻¹) ∂volume =
        ∫⁻ y in equivFin1Real ⁻¹' Set.Ioi (k0 : ℝ),
          ENNReal.ofReal ((c1 / 512) * (1 + y 0)⁻¹) ∂volume :=
      (measurePreserving_equivFin1Real.setLIntegral_comp_preimage_emb
          equivFin1Real.measurableEmbedding (fun t => ENNReal.ofReal ((c1 / 512) * (1 + t)⁻¹))
          (Set.Ioi (k0 : ℝ))).symm
    rw [heq_l]
    refine setLIntegral_mono' (measurableSet_Ioi.preimage equivFin1Real.measurable) fun y hy => ?_
    have hyk : (k0 : ℝ) ≤ y 0 := le_of_lt hy
    have hy1 : 1 ≤ y 0 := by linarith
    have hp_lo := hfy_lower y hy1
    have hc_lo := hcme_lower y hyk
    have hnorm_eq : ‖cmeR 1 1 S hS A fh y‖ = |(cmeR 1 1 S hS A fh y) 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hsq_lo : y 0 ^ 2 / 16 ≤ ‖cmeR 1 1 S hS A fh y‖ ^ 2 := by
      rw [hnorm_eq, sq_abs]
      have hy0_nonneg : 0 ≤ y 0 / 4 := by linarith
      nlinarith
    rw [← ENNReal.ofReal_mul (hfy_pos y).le]
    apply ENNReal.ofReal_le_ofReal
    have hpos1 : 0 < 1 + y 0 := by linarith
    have hle1 : y 0 + 2 ≤ 2 * (1 + y 0) := by linarith
    have hp_lo' : (c1 / 8) * (1 + y 0) ^ (-3 : ℤ) ≤ fyPDFR 1 1 S hS A fh y := by
      calc
        (c1 / 8) * (1 + y 0) ^ (-3 : ℤ) = c1 * (2 * (1 + y 0)) ^ (-3 : ℤ) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, mul_zpow]; norm_num; ring
        _ ≤ c1 * (y 0 + 2) ^ (-3 : ℤ) := by
          refine mul_le_mul_of_nonneg_left ?_ hc1_pos.le
          rw [_root_.zpow_neg, _root_.zpow_neg]
          exact inv_anti₀ (pow_pos (by linarith) 3) (pow_le_pow_left₀ (by linarith) hle1 3)
        _ ≤ fyPDFR 1 1 S hS A fh y := hp_lo
    have hsq_lo' : (1 + y 0) ^ 2 / 64 ≤ ‖cmeR 1 1 S hS A fh y‖ ^ 2 := by
      have : (1 + y 0) ^ 2 / 4 ≤ y 0 ^ 2 := by nlinarith
      linarith
    calc
      (c1 / 512) * (1 + y 0)⁻¹ = ((c1 / 8) * (1 + y 0) ^ (-3 : ℤ)) * ((1 + y 0) ^ 2 / 64) := by
        have hinv : (1 + y 0)⁻¹ = (1 + y 0) ^ (-1 : ℤ) := by rw [_root_.zpow_neg_one]
        rw [hinv]
        have hpow : (1 + y 0) ^ (-3 : ℤ) * (1 + y 0) ^ 2 = (1 + y 0) ^ (-1 : ℤ) := by
          rw [← zpow_natCast (1 + y 0) 2, ← zpow_add₀ hpos1.ne']; norm_num
        calc
          (c1 / 512) * (1 + y 0) ^ (-1 : ℤ) = (c1 / 512) * ((1 + y 0) ^ (-3 : ℤ) * (1 + y 0) ^ 2) :=
            by rw [hpow]
          _ = ((c1 / 8) * (1 + y 0) ^ (-3 : ℤ)) * ((1 + y 0) ^ 2 / 64) := by ring
      _ ≤ fyPDFR 1 1 S hS A fh y * ‖cmeR 1 1 S hS A fh y‖ ^ 2 :=
        mul_le_mul hp_lo' hsq_lo' (by positivity) (hfy_pos y).le
  exact hsub.trans (setLIntegral_le_lintegral _ _)

end FiniteSecondMomentNecessary

/-! ### Counterexample 6: Plain `L¹` + bounded first moments ⇏ weighted `L¹` -/

section PlainL1NotWeightedL1

/-- Shifted Gaussian bump mixture `f_K(h) = (1 - 1/(K+1)) φ(h₀) + (1/(K+1)) φ(h₀ - (K+1))`. -/
@[expose]
public noncomputable def bumpShiftPrior (K : ℕ) (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 - 1 / ((K : ℝ) + 1)) * stdGauss1 (h 0) + (1 / ((K : ℝ) + 1)) * stdGauss1 (h 0 - ((K : ℝ) + 1))

private lemma bumpShiftPrior_nonneg (K : ℕ) (h : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ bumpShiftPrior K h := by
  unfold bumpShiftPrior
  have hw : 0 ≤ 1 - 1 / ((K : ℝ) + 1) := by
    have : 1 / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) K]
    linarith
  exact
    add_nonneg (mul_nonneg hw (stdGauss1_pos _).le)
      (mul_nonneg (by positivity) (stdGauss1_pos _).le)

private lemma bumpShiftPrior_continuous (K : ℕ) : Continuous (bumpShiftPrior K) := by
  unfold bumpShiftPrior
  exact
    (continuous_const.mul
          (stdGauss1_continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).add
      (continuous_const.mul
        (stdGauss1_continuous.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const)))

private lemma isPdf_bumpShiftPrior (K : ℕ) : IsPdf (bumpShiftPrior K) := by
  refine ⟨bumpShiftPrior_nonneg K, ?_⟩
  have hcomp :
    ∫ h : EuclideanSpace ℝ (Fin 1), bumpShiftPrior K h ∂volume =
      ∫ t : ℝ,
        (1 - 1 / ((K : ℝ) + 1)) * stdGauss1 t +
          (1 / ((K : ℝ) + 1)) * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume :=
    measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
      (1 - 1 / ((K : ℝ) + 1)) * stdGauss1 t + (1 / ((K : ℝ) + 1)) * stdGauss1 (t - ((K : ℝ) + 1)))
  rw [hcomp]
  have hadd :=
    integral_add (integrable_stdGauss1.const_mul (1 - 1 / ((K : ℝ) + 1)))
      ((integrable_stdGauss1_sub ((K : ℝ) + 1)).const_mul (1 / ((K : ℝ) + 1)))
  rw [hadd, integral_const_mul, integral_const_mul, integral_stdGauss1, integral_stdGauss1_sub]
  ring

private lemma integrable_norm_mul_bumpShiftPrior (K : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * bumpShiftPrior K h) volume := by
  have heq :
    (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * bumpShiftPrior K h) =
      (fun t : ℝ =>
          |t| *
            ((1 - 1 / ((K : ℝ) + 1)) * stdGauss1 t +
              (1 / ((K : ℝ) + 1)) * stdGauss1 (t - ((K : ℝ) + 1)))) ∘
        equivFin1Real := by
    funext h
    have hnorm : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    simp [bumpShiftPrior, equivFin1Real, hnorm]
  rw [heq]
  refine measurePreserving_equivFin1Real.integrable_comp_of_integrable ?_
  have h1 : Integrable (fun t : ℝ => (1 - 1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 t)) volume :=
    integrable_abs_mul_stdGauss1.const_mul _
  have h2 :
    Integrable (fun t : ℝ => (1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 (t - ((K : ℝ) + 1)))) volume :=
    (integrable_abs_mul_stdGauss1_sub ((K : ℝ) + 1) (by positivity)).const_mul _
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]; ring

/-- **Counterexample 6 (`plain_L1_bounded_moments_not_weighted_L1`)**:
With `f_H = N(0, 1)` and `f_K = (1 - 1/(K+1)) N(0, 1) + (1/(K+1)) N(K+1, 1)` on `ℝ`:
all are continuous PDFs with finite first moments, `∫ |f_H - f_K| → 0`, and `∫ ‖h‖ f_K` is
uniformly bounded, yet weighted `L¹` error `∫ (1 + ‖h‖) |f_H - f_K|` does not tend to `0`. -/
public theorem plain_L1_bounded_moments_not_weighted_L1 :
    let fh := gauss1D 1 zero_lt_one
    let fhK := bumpShiftPrior
    IsPdf fh ∧
      (∀ K, IsPdf (fhK K)) ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume ∧
      (∀ K, Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fhK K h) volume) ∧
      Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), |fh h - fhK K h| ∂volume) atTop (𝓝 0) ∧
      (∃ B : ℝ, ∀ K, ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ * fhK K h ∂volume ≤ B) ∧
      ¬Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume) atTop
          (𝓝 0) := by
  intro fh fhK
  have hfh_eq : ∀ h : EuclideanSpace ℝ (Fin 1), fh h = stdGauss1 (h 0) := fun h => by
    change gauss1D 1 zero_lt_one h = stdGauss1 (h 0)
    rw [stdGauss1_eq_gauss1D]
    congr 1; apply WithLp.ofLp_injective 2; ext i; have : i = 0 := Subsingleton.elim i 0;
    subst this; rfl
  have hpdf : IsPdf fh := isPdf_gauss1D 1 zero_lt_one
  have hpdfK : ∀ K, IsPdf (fhK K) := isPdf_bumpShiftPrior
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume :=
    integrable_norm_mul_gauss1D 1 zero_lt_one
  have hfmomK : ∀ K, Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fhK K h) volume :=
    integrable_norm_mul_bumpShiftPrior
  -- Plain L¹ convergence: `∫ |fh - fhK K| ≤ 2 / (K + 1) → 0`
  have hL1_tend :
    Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), |fh h - fhK K h| ∂volume) atTop (𝓝 0) := by
    refine
      squeeze_zero (fun K => integral_nonneg fun _ => abs_nonneg _) (g := fun K : ℕ =>
        2 / ((K : ℝ) + 1)) ?_ ?_
    · intro K
      have hdiff_eq :
        (fun h : EuclideanSpace ℝ (Fin 1) => |fh h - fhK K h|) = fun h =>
          (1 / ((K : ℝ) + 1)) *
            |stdGauss1 (equivFin1Real h) - stdGauss1 (equivFin1Real h - ((K : ℝ) + 1))| := by
        funext h
        rw [hfh_eq h]
        unfold fhK bumpShiftPrior
        have hlin :
          stdGauss1 (h 0) -
              ((1 - 1 / ((K : ℝ) + 1)) * stdGauss1 (h 0) +
                (1 / ((K : ℝ) + 1)) * stdGauss1 (h 0 - ((K : ℝ) + 1))) =
            (1 / ((K : ℝ) + 1)) * (stdGauss1 (h 0) - stdGauss1 (h 0 - ((K : ℝ) + 1))) := by
          ring
        change |stdGauss1 (h 0) - _| = _
        rw [hlin, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))]
        rfl
      rw [hdiff_eq,
        measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
          (1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|)]
      have hint_d :
        Integrable
          (fun t : ℝ => (1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|)
          volume :=
        ((integrable_stdGauss1.sub (integrable_stdGauss1_sub ((K : ℝ) + 1))).norm).const_mul _
      have hint_u :
        Integrable
          (fun t : ℝ => (1 / ((K : ℝ) + 1)) * (stdGauss1 t + stdGauss1 (t - ((K : ℝ) + 1))))
          volume :=
        (integrable_stdGauss1.add (integrable_stdGauss1_sub ((K : ℝ) + 1))).const_mul _
      calc
        ∫ t : ℝ, (1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))| ∂volume ≤
            ∫ t : ℝ, (1 / ((K : ℝ) + 1)) * (stdGauss1 t + stdGauss1 (t - ((K : ℝ) + 1))) ∂volume :=
          by
          refine integral_mono hint_d hint_u fun t => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact
            (abs_sub _ _).trans (by rw [abs_of_pos (stdGauss1_pos _), abs_of_pos (stdGauss1_pos _)])
        _ = (1 / ((K : ℝ) + 1)) * ∫ t : ℝ, stdGauss1 t + stdGauss1 (t - ((K : ℝ) + 1)) ∂volume :=
          integral_const_mul _ _
        _ = 2 / ((K : ℝ) + 1) := by
          have hadd := integral_add integrable_stdGauss1 (integrable_stdGauss1_sub ((K : ℝ) + 1))
          rw [hadd, integral_stdGauss1, integral_stdGauss1_sub]
          ring
    · have h : Tendsto (fun K : ℕ => (2 : ℝ) * (1 / ((K : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2
      simpa [div_eq_mul_inv] using h
  -- Uniformly bounded first moments
  have hbdd : ∃ B : ℝ, ∀ K, ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ * fhK K h ∂volume ≤ B := by
    let m1 : ℝ := ∫ t : ℝ, |t| * stdGauss1 t ∂volume
    have hm1_nonneg : 0 ≤ m1 :=
      integral_nonneg fun t => mul_nonneg (abs_nonneg t) (stdGauss1_pos t).le
    refine ⟨2 * m1 + 1, fun K => ?_⟩
    have hcomp :
      ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ * fhK K h ∂volume =
        ∫ t : ℝ,
          (1 - 1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 t) +
            (1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 (t - ((K : ℝ) + 1))) ∂volume := by
      have heq :
        (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fhK K h) =
          (fun t : ℝ =>
              (1 - 1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 t) +
                (1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 (t - ((K : ℝ) + 1)))) ∘
            equivFin1Real := by
        funext h
        have hnorm : ‖h‖ = |h 0| := by
          rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
        simp [fhK, bumpShiftPrior, equivFin1Real, hnorm]; ring
      rw [heq]
      exact
        measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
          (1 - 1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 t) +
            (1 / ((K : ℝ) + 1)) * (|t| * stdGauss1 (t - ((K : ℝ) + 1))))
    rw [hcomp]
    have hadd :=
      integral_add (integrable_abs_mul_stdGauss1.const_mul (1 - 1 / ((K : ℝ) + 1)))
        ((integrable_abs_mul_stdGauss1_sub ((K : ℝ) + 1) (by positivity)).const_mul
          (1 / ((K : ℝ) + 1)))
    rw [hadd, integral_const_mul, integral_const_mul]
    have hshift_le : ∫ t : ℝ, |t| * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume ≤ m1 + ((K : ℝ) + 1) := by
      have hdom :
        Integrable
          (fun t : ℝ => (|t - ((K : ℝ) + 1)| + ((K : ℝ) + 1)) * stdGauss1 (t - ((K : ℝ) + 1)))
          volume := by
        have h1 :
          Integrable (fun t : ℝ => |t - ((K : ℝ) + 1)| * stdGauss1 (t - ((K : ℝ) + 1))) volume :=
          (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
              ((K : ℝ) + 1)) |>.integrable_comp_of_integrable
            integrable_abs_mul_stdGauss1
        have h2 : Integrable (fun t : ℝ => ((K : ℝ) + 1) * stdGauss1 (t - ((K : ℝ) + 1))) volume :=
          (integrable_stdGauss1_sub ((K : ℝ) + 1)).const_mul _
        exact
          (h1.add h2).congr
            (Filter.Eventually.of_forall fun t => by
              dsimp only [Pi.add_apply]; ring)
      calc
        ∫ t : ℝ, |t| * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume ≤
            ∫ t : ℝ,
              (|t - ((K : ℝ) + 1)| + ((K : ℝ) + 1)) * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume :=
          by
          refine
            integral_mono (integrable_abs_mul_stdGauss1_sub ((K : ℝ) + 1) (by positivity)) hdom
              fun t => mul_le_mul_of_nonneg_right ?_ (stdGauss1_pos _).le
          have := abs_add_le (t - ((K : ℝ) + 1)) ((K : ℝ) + 1)
          simpa [abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) + 1)] using this
        _ =
            (∫ t : ℝ, |t - ((K : ℝ) + 1)| * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume) +
              ((K : ℝ) + 1) * ∫ t : ℝ, stdGauss1 (t - ((K : ℝ) + 1)) ∂volume :=
          by
          have h1 :
            Integrable (fun t : ℝ => |t - ((K : ℝ) + 1)| * stdGauss1 (t - ((K : ℝ) + 1))) volume :=
            (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
                ((K : ℝ) + 1)) |>.integrable_comp_of_integrable
              integrable_abs_mul_stdGauss1
          have h2 :
            Integrable (fun t : ℝ => ((K : ℝ) + 1) * stdGauss1 (t - ((K : ℝ) + 1))) volume :=
            (integrable_stdGauss1_sub ((K : ℝ) + 1)).const_mul _
          have hsimp :
            (fun t : ℝ => (|t - ((K : ℝ) + 1)| + ((K : ℝ) + 1)) * stdGauss1 (t - ((K : ℝ) + 1))) =
              fun t =>
              |t - ((K : ℝ) + 1)| * stdGauss1 (t - ((K : ℝ) + 1)) +
                ((K : ℝ) + 1) * stdGauss1 (t - ((K : ℝ) + 1)) := by
            funext t; ring
          rw [hsimp]
          have ha := integral_add h1 h2
          rw [ha, integral_const_mul]
        _ = m1 + ((K : ℝ) + 1) := by
          rw [integral_sub_right_eq_self (fun t => |t| * stdGauss1 t) ((K : ℝ) + 1),
            integral_stdGauss1_sub, mul_one]
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hinv_le1 : 1 / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hK_pos]; linarith [Nat.cast_nonneg (α := ℝ) K]
    have h1_term : (1 - 1 / ((K : ℝ) + 1)) * m1 ≤ m1 := by
      have : 0 ≤ (1 / ((K : ℝ) + 1)) * m1 := mul_nonneg (by positivity) hm1_nonneg
      linarith
    have h2_term :
      (1 / ((K : ℝ) + 1)) * ∫ t : ℝ, |t| * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume ≤ m1 + 1 := by
      calc
        (1 / ((K : ℝ) + 1)) * ∫ t : ℝ, |t| * stdGauss1 (t - ((K : ℝ) + 1)) ∂volume ≤
            (1 / ((K : ℝ) + 1)) * (m1 + ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hshift_le (by positivity)
        _ = (1 / ((K : ℝ) + 1)) * m1 + 1 := by field_simp [hK_pos.ne']
        _ ≤ m1 + 1 := by nlinarith
    linarith
  -- Weighted L¹ does NOT tend to 0
  have hnot_wL1 :
    ¬Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume) atTop
        (𝓝 0) := by
    intro htend
    let c0 : ℝ := stdGauss1 1 - stdGauss1 2
    have hc0_pos : 0 < c0 := by
      unfold c0 stdGauss1
      have hpos_p : (0 : ℝ) < ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by positivity
      have hlt : Real.exp (-(2 ^ 2 / 2)) < Real.exp (-(1 ^ 2 / 2)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith [mul_lt_mul_of_pos_left hlt hpos_p]
    have hev := htend.eventually (gt_mem_nhds hc0_pos)
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
    let K : ℕ := max 1 K0
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left 1 K0
    have hK_lt : ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume < c0 :=
      hK0 K (le_max_right 1 K0)
    have hlower : c0 ≤ ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume := by
      have heq :
        (fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h|) = fun h =>
          (1 + |equivFin1Real h|) *
            ((1 / ((K : ℝ) + 1)) *
              |stdGauss1 (equivFin1Real h) - stdGauss1 (equivFin1Real h - ((K : ℝ) + 1))|) := by
        funext h
        rw [hfh_eq h]
        have hnorm : ‖h‖ = |h 0| := by
          rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
        unfold fhK bumpShiftPrior
        have hlin :
          stdGauss1 (h 0) -
              ((1 - 1 / ((K : ℝ) + 1)) * stdGauss1 (h 0) +
                (1 / ((K : ℝ) + 1)) * stdGauss1 (h 0 - ((K : ℝ) + 1))) =
            (1 / ((K : ℝ) + 1)) * (stdGauss1 (h 0) - stdGauss1 (h 0 - ((K : ℝ) + 1))) := by
          ring
        change (1 + ‖h‖) * |stdGauss1 (h 0) - _| = _
        rw [hnorm, hlin, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))]
        rfl
      rw [heq,
        measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
          (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|))]
      have hint_w :
        Integrable
          (fun t : ℝ =>
            (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|))
          volume := by
        have hdom1 : Integrable (fun t : ℝ => (1 + |t|) * stdGauss1 t) volume :=
          (integrable_stdGauss1.add integrable_abs_mul_stdGauss1).congr
            (Filter.Eventually.of_forall fun t => by
              dsimp only [Pi.add_apply]; ring)
        have hdom2 : Integrable (fun t : ℝ => (1 + |t|) * stdGauss1 (t - ((K : ℝ) + 1))) volume :=
          ((integrable_stdGauss1_sub ((K : ℝ) + 1)).add
                (integrable_abs_mul_stdGauss1_sub ((K : ℝ) + 1) (by positivity))).congr
            (Filter.Eventually.of_forall fun t => by
              dsimp only [Pi.add_apply]; ring)
        refine
          ((hdom1.add hdom2).const_mul (1 / ((K : ℝ) + 1))).mono'
            (((continuous_const.add continuous_abs).mul
                (continuous_const.mul
                  (stdGauss1_continuous.sub
                      (stdGauss1_continuous.comp
                        (continuous_id.sub continuous_const))).abs)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg
            (mul_nonneg (by linarith [abs_nonneg t]) (mul_nonneg (by positivity) (abs_nonneg _)))]
        have htri :
          |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))| ≤
            stdGauss1 t + stdGauss1 (t - ((K : ℝ) + 1)) :=
          (abs_sub _ _).trans (by rw [abs_of_pos (stdGauss1_pos _), abs_of_pos (stdGauss1_pos _)])
        calc
          (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|) ≤
              (1 + |t|) * ((1 / ((K : ℝ) + 1)) * (stdGauss1 t + stdGauss1 (t - ((K : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity))
              (by linarith [abs_nonneg t])
          _ =
              (1 / ((K : ℝ) + 1)) *
                ((1 + |t|) * stdGauss1 t + (1 + |t|) * stdGauss1 (t - ((K : ℝ) + 1))) :=
            by ring
      have hvol : volume.real (Set.Icc ((K : ℝ) + 1) ((K : ℝ) + 2)) = 1 := by
        rw [Measure.real, Real.volume_Icc]; norm_num
      calc
        c0 = ∫ _ in Set.Icc ((K : ℝ) + 1) ((K : ℝ) + 2), c0 ∂volume := by
          rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
        _ ≤
            ∫ t in Set.Icc ((K : ℝ) + 1) ((K : ℝ) + 2),
              (1 + |t|) *
                ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|) ∂volume :=
          by
          refine
            setIntegral_mono_on
              (integrableOn_const
                (by
                  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              hint_w.integrableOn measurableSet_Icc fun t ht => ?_
          have ht0 : 0 ≤ t := by linarith [ht.1]
          have hw_ge1 : (1 : ℝ) ≤ (1 + |t|) * (1 / ((K : ℝ) + 1)) := by
            rw [abs_of_nonneg ht0]
            have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
            rw [mul_one_div, one_le_div hK_pos]
            linarith [ht.1]
          have hp_bump : stdGauss1 1 ≤ stdGauss1 (t - ((K : ℝ) + 1)) := by
            unfold stdGauss1
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith [ht.1, ht.2]
          have hp_base : stdGauss1 t ≤ stdGauss1 2 := by
            unfold stdGauss1
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith [ht.1]
          have habs_ge : c0 ≤ |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))| := by
            have :
              stdGauss1 (t - ((K : ℝ) + 1)) - stdGauss1 t ≤
                |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith
          calc
            c0 = 1 * c0 := (one_mul _).symm
            _ ≤ ((1 + |t|) * (1 / ((K : ℝ) + 1))) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))| :=
              mul_le_mul hw_ge1 habs_ge hc0_pos.le (by linarith)
            _ = (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|) :=
              by ring
        _ ≤
            ∫ t : ℝ,
              (1 + |t|) *
                ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - ((K : ℝ) + 1))|) ∂volume :=
          setIntegral_le_integral hint_w
            (Filter.Eventually.of_forall fun t =>
              mul_nonneg (by linarith [abs_nonneg t]) (mul_nonneg (by positivity) (abs_nonneg _)))
    linarith
  exact ⟨hpdf, hpdfK, hfmom, hfmomK, hL1_tend, hbdd, hnot_wL1⟩

end PlainL1NotWeightedL1

/-! ### Counterexample 7: Weighted `L¹` convergence does not bound second moments -/

section WeightedL1NotBoundedSecondMoment

@[expose]
public noncomputable def shift34 (K : ℕ) : ℝ :=
  ((K : ℝ) + 1) ^ ((3 : ℝ) / 4)

/-- Mixture `f_K(h) = (1 - 1/(K+1)) φ(h₀) + (1/(K+1)) φ(h₀ - (K+1)^{3/4})`. -/
@[expose]
public noncomputable def bumpShift34Prior (K : ℕ) (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 - 1 / ((K : ℝ) + 1)) * stdGauss1 (h 0) + (1 / ((K : ℝ) + 1)) * stdGauss1 (h 0 - shift34 K)

private lemma bumpShift34Prior_nonneg (K : ℕ) (h : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ bumpShift34Prior K h := by
  unfold bumpShift34Prior
  have hw : 0 ≤ 1 - 1 / ((K : ℝ) + 1) := by
    have : 1 / ((K : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) K]
    linarith
  exact
    add_nonneg (mul_nonneg hw (stdGauss1_pos _).le)
      (mul_nonneg (by positivity) (stdGauss1_pos _).le)

private lemma isPdf_bumpShift34Prior (K : ℕ) : IsPdf (bumpShift34Prior K) := by
  refine ⟨bumpShift34Prior_nonneg K, ?_⟩
  have hcomp :
    ∫ h : EuclideanSpace ℝ (Fin 1), bumpShift34Prior K h ∂volume =
      ∫ t : ℝ,
        (1 - 1 / ((K : ℝ) + 1)) * stdGauss1 t +
          (1 / ((K : ℝ) + 1)) * stdGauss1 (t - shift34 K) ∂volume :=
    measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
      (1 - 1 / ((K : ℝ) + 1)) * stdGauss1 t + (1 / ((K : ℝ) + 1)) * stdGauss1 (t - shift34 K))
  rw [hcomp]
  have hadd :=
    integral_add (integrable_stdGauss1.const_mul (1 - 1 / ((K : ℝ) + 1)))
      ((integrable_stdGauss1_sub (shift34 K)).const_mul (1 / ((K : ℝ) + 1)))
  rw [hadd, integral_const_mul, integral_const_mul, integral_stdGauss1, integral_stdGauss1_sub]
  ring

private lemma integrable_sq_mul_stdGauss1_sub (a : ℝ) :
    Integrable (fun t : ℝ => t ^ 2 * stdGauss1 (t - a)) volume := by
  have h1 : Integrable (fun t : ℝ => (t - a) ^ 2 * stdGauss1 (t - a)) volume :=
    (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
        a) |>.integrable_comp_of_integrable
      integrable_sq_mul_stdGauss1
  have h2 : Integrable (fun t : ℝ => a ^ 2 * stdGauss1 (t - a)) volume :=
    (integrable_stdGauss1_sub a).const_mul _
  refine
    ((h1.add h2).const_mul 2).mono'
      ((continuous_pow 2).mul
          (stdGauss1_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (stdGauss1_pos _).le)]
  have hsq : t ^ 2 ≤ 2 * ((t - a) ^ 2 + a ^ 2) := by nlinarith [sq_nonneg ((t - a) - a)]
  dsimp only [Pi.add_apply]
  calc
    t ^ 2 * stdGauss1 (t - a) ≤ 2 * ((t - a) ^ 2 + a ^ 2) * stdGauss1 (t - a) :=
      mul_le_mul_of_nonneg_right hsq (stdGauss1_pos _).le
    _ = 2 * ((t - a) ^ 2 * stdGauss1 (t - a) + a ^ 2 * stdGauss1 (t - a)) := by ring

private lemma integrable_sq_mul_bumpShift34Prior (K : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * bumpShift34Prior K h) volume := by
  have heq :
    (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * bumpShift34Prior K h) =
      (fun t : ℝ =>
          (1 - 1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 t) +
            (1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 (t - shift34 K))) ∘
        equivFin1Real := by
    funext h
    have hnorm : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    simp [bumpShift34Prior, equivFin1Real, hnorm]; ring
  rw [heq]
  exact
    measurePreserving_equivFin1Real.integrable_comp_of_integrable
      ((integrable_sq_mul_stdGauss1.const_mul _).add
        ((integrable_sq_mul_stdGauss1_sub (shift34 K)).const_mul _))

/-- **Counterexample 7 (`weighted_L1_not_bounded_second_moment`)**:
With `f_H = N(0, 1)` and `f_K = (1 - 1/(K+1)) N(0, 1) + (1/(K+1)) N((K+1)^{3/4}, 1)` on `ℝ`:
`f_H` has finite first and second moments, each `f_K` is a PDF with finite second moment,
and the weighted `L¹` error `∫ (1 + ‖h‖) |f_H - f_K|` tends to `0`, yet the second moments
`∫ ‖h‖² f_K` diverge to `+∞`. -/
public theorem weighted_L1_not_bounded_second_moment :
    let fh := gauss1D 1 zero_lt_one
    let fhK := bumpShift34Prior
    IsPdf fh ∧
      (∀ K, IsPdf (fhK K)) ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * fh h) volume ∧
      (∀ K, Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * fhK K h) volume) ∧
      Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume) atTop
        (𝓝 0) ∧
      Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ^ 2 * fhK K h ∂volume) atTop atTop := by
  intro fh fhK
  have hfh_eq : ∀ h : EuclideanSpace ℝ (Fin 1), fh h = stdGauss1 (h 0) := fun h => by
    change gauss1D 1 zero_lt_one h = stdGauss1 (h 0)
    rw [stdGauss1_eq_gauss1D]
    congr 1; apply WithLp.ofLp_injective 2; ext i; have : i = 0 := Subsingleton.elim i 0;
    subst this; rfl
  have hpdf : IsPdf fh := isPdf_gauss1D 1 zero_lt_one
  have hpdfK : ∀ K, IsPdf (fhK K) := isPdf_bumpShift34Prior
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume :=
    integrable_norm_mul_gauss1D 1 zero_lt_one
  have hsmom : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * fh h) volume := by
    have heq :
      (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * fh h) =
        (fun t : ℝ => t ^ 2 * stdGauss1 t) ∘ equivFin1Real := by
      funext h
      have hnorm : ‖h‖ = |h 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      simp [hfh_eq h, equivFin1Real, hnorm]
    rw [heq]
    exact measurePreserving_equivFin1Real.integrable_comp_of_integrable integrable_sq_mul_stdGauss1
  have hsmomK : ∀ K, Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * fhK K h) volume :=
    integrable_sq_mul_bumpShift34Prior
  -- Weighted L¹ convergence: `≤ (2 + 2 m₁) / (K + 1) + (K + 1)^{-1/4} → 0`
  let m1 : ℝ := ∫ t : ℝ, |t| * stdGauss1 t ∂volume
  have hwL1_tend :
    Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume) atTop
      (𝓝 0) := by
    refine
      squeeze_zero
        (fun K => integral_nonneg fun x => mul_nonneg (by linarith [norm_nonneg x]) (abs_nonneg _))
        (g := fun K : ℕ => (2 + 2 * m1) / ((K : ℝ) + 1) + ((K : ℝ) + 1) ^ (-(1 : ℝ) / 4)) ?_ ?_
    · intro K
      have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hz_nonneg : 0 ≤ shift34 K := Real.rpow_nonneg hK_pos.le _
      have heq :
        (fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h|) = fun h =>
          (1 + |equivFin1Real h|) *
            ((1 / ((K : ℝ) + 1)) *
              |stdGauss1 (equivFin1Real h) - stdGauss1 (equivFin1Real h - shift34 K)|) := by
        funext h
        rw [hfh_eq h]
        have hnorm : ‖h‖ = |h 0| := by
          rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
        unfold fhK bumpShift34Prior
        have hlin :
          stdGauss1 (h 0) -
              ((1 - 1 / ((K : ℝ) + 1)) * stdGauss1 (h 0) +
                (1 / ((K : ℝ) + 1)) * stdGauss1 (h 0 - shift34 K)) =
            (1 / ((K : ℝ) + 1)) * (stdGauss1 (h 0) - stdGauss1 (h 0 - shift34 K)) := by
          ring
        change (1 + ‖h‖) * |stdGauss1 (h 0) - _| = _
        rw [hnorm, hlin, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))]
        rfl
      rw [heq,
        measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
          (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - shift34 K)|))]
      have hdom1 : Integrable (fun t : ℝ => (1 + |t|) * stdGauss1 t) volume :=
        (integrable_stdGauss1.add integrable_abs_mul_stdGauss1).congr
          (Filter.Eventually.of_forall fun t => by
            dsimp only [Pi.add_apply]; ring)
      have hdom2 : Integrable (fun t : ℝ => (1 + |t|) * stdGauss1 (t - shift34 K)) volume :=
        ((integrable_stdGauss1_sub (shift34 K)).add
              (integrable_abs_mul_stdGauss1_sub (shift34 K) hz_nonneg)).congr
          (Filter.Eventually.of_forall fun t => by
            dsimp only [Pi.add_apply]; ring)
      have hint_w :
        Integrable
          (fun t : ℝ =>
            (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - shift34 K)|))
          volume := by
        refine
          ((hdom1.add hdom2).const_mul (1 / ((K : ℝ) + 1))).mono'
            (((continuous_const.add continuous_abs).mul
                (continuous_const.mul
                  (stdGauss1_continuous.sub
                      (stdGauss1_continuous.comp
                        (continuous_id.sub continuous_const))).abs)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t => ?_)
        rw [Real.norm_of_nonneg
            (mul_nonneg (by linarith [abs_nonneg t]) (mul_nonneg (by positivity) (abs_nonneg _)))]
        have htri :
          |stdGauss1 t - stdGauss1 (t - shift34 K)| ≤ stdGauss1 t + stdGauss1 (t - shift34 K) :=
          (abs_sub _ _).trans (by rw [abs_of_pos (stdGauss1_pos _), abs_of_pos (stdGauss1_pos _)])
        calc
          (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - shift34 K)|) ≤
              (1 + |t|) * ((1 / ((K : ℝ) + 1)) * (stdGauss1 t + stdGauss1 (t - shift34 K))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity))
              (by linarith [abs_nonneg t])
          _ =
              (1 / ((K : ℝ) + 1)) *
                ((1 + |t|) * stdGauss1 t + (1 + |t|) * stdGauss1 (t - shift34 K)) :=
            by ring
      have hshift_le : ∫ t : ℝ, |t| * stdGauss1 (t - shift34 K) ∂volume ≤ m1 + shift34 K := by
        have h1 : Integrable (fun t : ℝ => |t - shift34 K| * stdGauss1 (t - shift34 K)) volume :=
          (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
              (shift34 K)) |>.integrable_comp_of_integrable
            integrable_abs_mul_stdGauss1
        have h2 : Integrable (fun t : ℝ => shift34 K * stdGauss1 (t - shift34 K)) volume :=
          (integrable_stdGauss1_sub (shift34 K)).const_mul _
        have hdom :
          Integrable
            (fun t : ℝ =>
              |t - shift34 K| * stdGauss1 (t - shift34 K) + shift34 K * stdGauss1 (t - shift34 K))
            volume :=
          h1.add h2
        calc
          ∫ t : ℝ, |t| * stdGauss1 (t - shift34 K) ∂volume ≤
              ∫ t : ℝ,
                |t - shift34 K| * stdGauss1 (t - shift34 K) +
                  shift34 K * stdGauss1 (t - shift34 K) ∂volume :=
            by
            refine
              integral_mono (integrable_abs_mul_stdGauss1_sub (shift34 K) hz_nonneg) hdom fun t =>
                ?_
            have htri := abs_add_le (t - shift34 K) (shift34 K)
            rw [sub_add_cancel, abs_of_nonneg hz_nonneg] at htri
            calc
              |t| * stdGauss1 (t - shift34 K) ≤
                  (|t - shift34 K| + shift34 K) * stdGauss1 (t - shift34 K) :=
                mul_le_mul_of_nonneg_right htri (stdGauss1_pos _).le
              _ =
                  |t - shift34 K| * stdGauss1 (t - shift34 K) +
                    shift34 K * stdGauss1 (t - shift34 K) :=
                by ring
          _ = m1 + shift34 K := by
            have ha := integral_add h1 h2
            rw [ha, integral_const_mul,
              integral_sub_right_eq_self (fun t => |t| * stdGauss1 t) (shift34 K),
              integral_stdGauss1_sub, mul_one]
      calc
        ∫ t : ℝ,
              (1 + |t|) *
                ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - shift34 K)|) ∂volume ≤
            ∫ t : ℝ,
              (1 / ((K : ℝ) + 1)) *
                ((1 + |t|) * stdGauss1 t + (1 + |t|) * stdGauss1 (t - shift34 K)) ∂volume :=
          by
          refine integral_mono hint_w ((hdom1.add hdom2).const_mul _) fun t => ?_
          have htri :
            |stdGauss1 t - stdGauss1 (t - shift34 K)| ≤ stdGauss1 t + stdGauss1 (t - shift34 K) :=
            (abs_sub _ _).trans (by rw [abs_of_pos (stdGauss1_pos _), abs_of_pos (stdGauss1_pos _)])
          calc
            (1 + |t|) * ((1 / ((K : ℝ) + 1)) * |stdGauss1 t - stdGauss1 (t - shift34 K)|) ≤
                (1 + |t|) * ((1 / ((K : ℝ) + 1)) * (stdGauss1 t + stdGauss1 (t - shift34 K))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity))
                (by linarith [abs_nonneg t])
            _ =
                (1 / ((K : ℝ) + 1)) *
                  ((1 + |t|) * stdGauss1 t + (1 + |t|) * stdGauss1 (t - shift34 K)) :=
              by ring
        _ =
            (1 / ((K : ℝ) + 1)) *
              ((∫ t : ℝ, (1 + |t|) * stdGauss1 t ∂volume) +
                (∫ t : ℝ, (1 + |t|) * stdGauss1 (t - shift34 K) ∂volume)) :=
          by
          rw [integral_const_mul]
          have ha := integral_add hdom1 hdom2
          rw [ha]
        _ ≤ (1 / ((K : ℝ) + 1)) * ((1 + m1) + (1 + m1 + shift34 K)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · have hsimp :
              (fun t : ℝ => (1 + |t|) * stdGauss1 t) = fun t =>
                stdGauss1 t + |t| * stdGauss1 t := by
              funext t; ring
            rw [hsimp]
            have ha := integral_add integrable_stdGauss1 integrable_abs_mul_stdGauss1
            rw [ha, integral_stdGauss1]
          · have hsimp :
              (fun t : ℝ => (1 + |t|) * stdGauss1 (t - shift34 K)) = fun t =>
                stdGauss1 (t - shift34 K) + |t| * stdGauss1 (t - shift34 K) := by
              funext t; ring
            rw [hsimp]
            have ha :=
              integral_add (integrable_stdGauss1_sub (shift34 K))
                (integrable_abs_mul_stdGauss1_sub (shift34 K) hz_nonneg)
            rw [ha, integral_stdGauss1_sub]
            linarith
        _ = (2 + 2 * m1) / ((K : ℝ) + 1) + ((K : ℝ) + 1) ^ (-(1 : ℝ) / 4) := by
          unfold shift34
          have hpow :
            (1 / ((K : ℝ) + 1)) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) =
              ((K : ℝ) + 1) ^ (-(1 : ℝ) / 4) := by
            rw [one_div, ← Real.rpow_neg_one ((K : ℝ) + 1), ← Real.rpow_add hK_pos]
            congr 1; norm_num
          calc
            (1 / ((K : ℝ) + 1)) * ((1 + m1) + (1 + m1 + ((K : ℝ) + 1) ^ ((3 : ℝ) / 4))) =
                (2 + 2 * m1) / ((K : ℝ) + 1) +
                  (1 / ((K : ℝ) + 1)) * ((K : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
              by ring
            _ = (2 + 2 * m1) / ((K : ℝ) + 1) + ((K : ℝ) + 1) ^ (-(1 : ℝ) / 4) := by rw [hpow]
    · have h1 : Tendsto (fun K : ℕ => (2 + 2 * m1) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_comm] using
          (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 + 2 * m1)
      have h2 : Tendsto (fun K : ℕ => ((K : ℝ) + 1) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
        have hbase : Tendsto (fun K : ℕ => (K : ℝ) + 1) atTop atTop :=
          (tendsto_atTop_add_const_right atTop 1 tendsto_id).comp tendsto_natCast_atTop_atTop
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp hbase
        refine h.congr fun K => ?_
        change ((K : ℝ) + 1) ^ (-((1 : ℝ) / 4)) = ((K : ℝ) + 1) ^ (-(1 : ℝ) / 4)
        ring_nf
      simpa using h1.add h2
  -- Second moments diverge: `≥ stdGauss1 1 * (K + 1)^{1/2} → +∞`
  have hsmom_top :
    Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ^ 2 * fhK K h ∂volume) atTop atTop := by
    have hlow_lim :
      Tendsto (fun K : ℕ => stdGauss1 1 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 2)) atTop atTop := by
      have hbase : Tendsto (fun K : ℕ => (K : ℝ) + 1) atTop atTop :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_id).comp tendsto_natCast_atTop_atTop
      exact
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).comp hbase).const_mul_atTop
          (stdGauss1_pos 1)
    refine tendsto_atTop_mono (fun K => ?_) hlow_lim
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hz_nonneg : 0 ≤ shift34 K := Real.rpow_nonneg hK_pos.le _
    have hcomp :
      ∫ h : EuclideanSpace ℝ (Fin 1), ‖h‖ ^ 2 * fhK K h ∂volume =
        ∫ t : ℝ,
          (1 - 1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 t) +
            (1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 (t - shift34 K)) ∂volume := by
      have heq :
        (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ ^ 2 * fhK K h) =
          (fun t : ℝ =>
              (1 - 1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 t) +
                (1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 (t - shift34 K))) ∘
            equivFin1Real := by
        funext h
        have hnorm : ‖h‖ = |h 0| := by
          rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
        simp [fhK, bumpShift34Prior, equivFin1Real, hnorm]; ring
      rw [heq]
      exact
        measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
          (1 - 1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 t) +
            (1 / ((K : ℝ) + 1)) * (t ^ 2 * stdGauss1 (t - shift34 K)))
    rw [hcomp]
    have hadd :=
      integral_add (integrable_sq_mul_stdGauss1.const_mul (1 - 1 / ((K : ℝ) + 1)))
        ((integrable_sq_mul_stdGauss1_sub (shift34 K)).const_mul (1 / ((K : ℝ) + 1)))
    rw [hadd, integral_const_mul, integral_const_mul]
    have h1_nonneg : 0 ≤ (1 - 1 / ((K : ℝ) + 1)) * ∫ t : ℝ, t ^ 2 * stdGauss1 t ∂volume := by
      have hw : 0 ≤ 1 - 1 / ((K : ℝ) + 1) := by
        have : 1 / ((K : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hK_pos]; linarith [Nat.cast_nonneg (α := ℝ) K]
        linarith
      exact mul_nonneg hw (integral_nonneg fun t => mul_nonneg (sq_nonneg t) (stdGauss1_pos t).le)
    have hvol : volume.real (Set.Icc (shift34 K) (shift34 K + 1)) = 1 := by
      rw [Measure.real, Real.volume_Icc]; norm_num
    have h2_ge :
      stdGauss1 1 * (shift34 K) ^ 2 ≤ ∫ t : ℝ, t ^ 2 * stdGauss1 (t - shift34 K) ∂volume := by
      calc
        stdGauss1 1 * (shift34 K) ^ 2 =
            ∫ _ in Set.Icc (shift34 K) (shift34 K + 1), stdGauss1 1 * (shift34 K) ^ 2 ∂volume :=
          by rw [setIntegral_const, smul_eq_mul, hvol, one_mul]
        _ ≤ ∫ t in Set.Icc (shift34 K) (shift34 K + 1), t ^ 2 * stdGauss1 (t - shift34 K) ∂volume :=
          by
          refine
            setIntegral_mono_on
              (integrableOn_const
                (by
                  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              (integrable_sq_mul_stdGauss1_sub (shift34 K)).integrableOn measurableSet_Icc
              fun t ht => ?_
          have hphi : stdGauss1 1 ≤ stdGauss1 (t - shift34 K) := by
            unfold stdGauss1
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            nlinarith [ht.1, ht.2]
          have hsq : (shift34 K) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hz_nonneg]
          calc
            stdGauss1 1 * (shift34 K) ^ 2 = (shift34 K) ^ 2 * stdGauss1 1 := by ring
            _ ≤ t ^ 2 * stdGauss1 (t - shift34 K) :=
              mul_le_mul hsq hphi (stdGauss1_pos 1).le (sq_nonneg t)
        _ ≤ ∫ t : ℝ, t ^ 2 * stdGauss1 (t - shift34 K) ∂volume :=
          setIntegral_le_integral (integrable_sq_mul_stdGauss1_sub (shift34 K))
            (Filter.Eventually.of_forall fun t => mul_nonneg (sq_nonneg t) (stdGauss1_pos _).le)
    have hpow : (1 / ((K : ℝ) + 1)) * (shift34 K) ^ 2 = ((K : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
      unfold shift34
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK_pos.le, one_div, ←
        Real.rpow_neg_one ((K : ℝ) + 1), ← Real.rpow_add hK_pos]
      congr 1; norm_num
    calc
      stdGauss1 1 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 2) =
          (1 / ((K : ℝ) + 1)) * (stdGauss1 1 * (shift34 K) ^ 2) :=
        by
        rw [← hpow]; ring
      _ ≤ (1 / ((K : ℝ) + 1)) * ∫ t : ℝ, t ^ 2 * stdGauss1 (t - shift34 K) ∂volume :=
        mul_le_mul_of_nonneg_left h2_ge (by positivity)
      _ ≤
          (1 - 1 / ((K : ℝ) + 1)) * (∫ t : ℝ, t ^ 2 * stdGauss1 t ∂volume) +
            (1 / ((K : ℝ) + 1)) * ∫ t : ℝ, t ^ 2 * stdGauss1 (t - shift34 K) ∂volume :=
        by linarith
  exact ⟨hpdf, hpdfK, hfmom, hsmom, hsmomK, hwL1_tend, hsmom_top⟩

end WeightedL1NotBoundedSecondMoment

/-! ### Counterexample 8: Invertibility of `A` is necessary for locally uniform CME convergence -/

section NotInvertibleCounterexample

/-- When `A = 0` and `f` is a PDF, the CME is constant and equals the prior mean `∫ f(h) • h`. -/
private lemma cme_zero_matrix (f : EuclideanSpace ℝ (Fin 1) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin 1)) :
    cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ) f y =
      ∫ h : EuclideanSpace ℝ (Fin 1), f h • h ∂volume := by
  let g : ℝ :=
    multivariateGaussianPDF 1 (0 : Fin 1 → ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one y
  have hg_pos : 0 < g := by
    dsimp [g]
    rw [multivariateGaussianPDF_eq]
    refine mul_pos (inv_pos.mpr ?_) (Real.exp_pos _)
    exact
      mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
        (Real.sqrt_pos.mpr (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).det_pos)
  have hnoise :
    ∀ h : EuclideanSpace ℝ (Fin 1),
      noiseDens 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ) y
          h =
        g := by
    intro h
    dsimp [noiseDens, g]
    congr 1
    apply WithLp.ofLp_injective 2
    simp
  have hfy :
    fyPDF 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ) f y =
      g := by
    unfold fyPDF
    simp_rw [hnoise, integral_const_mul, hf.2, mul_one]
  unfold cme
  rw [hfy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  rw [hnoise h, mul_div_cancel_left₀ _ hg_pos.ne']

/-- **Counterexample to locally uniform CME convergence when `A` is not invertible**:
for `n = 1`, `S = 1`, and `A = 0` (singular), with true prior `fh(h) = φ(h₀)` and approximating
priors `fhK K = bumpShiftPrior K = (1 - 1/(K+1)) φ(h₀) + (1/(K+1)) φ(h₀ - (K+1))`, all
remaining hypotheses of `cme_uniform_balls_inv` hold (`IsPdf`, `Continuous`, and global uniform
convergence `|fh x - fhK K x| < ε`). Yet the CME equals the constant prior mean, so
`cme ... fh y = 0` and `cme ... (fhK K) y = 1` for every `K` and every `y`. Hence for every
radius `r > 0`, the supremum over `Metric.closedBall 0 r` is at least `1` and does not tend to
`0`. -/
public theorem no_local_uniform_cme_of_not_invertible :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (fh : EuclideanSpace ℝ (Fin 1) → ℝ) (fhK :
      ℕ → EuclideanSpace ℝ (Fin 1) → ℝ),
      ¬IsUnit A.det ∧
        IsPdf fh ∧
        Continuous fh ∧
        (∀ K, IsPdf (fhK K)) ∧
        (∀ K, Continuous (fhK K)) ∧
        (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε) ∧
        ∀ r : ℝ,
          0 < r →
            ¬Tendsto
                (fun K =>
                  ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
                    ENNReal.ofReal
                      ‖cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one A fh y -
                          cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one A (fhK K) y‖)
                atTop (nhds 0) := by
  let fh : EuclideanSpace ℝ (Fin 1) → ℝ := fun h => stdGauss1 (h 0)
  let fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := bumpShiftPrior
  have hfh_pdf : IsPdf fh := by
    refine ⟨fun h => (stdGauss1_pos (h 0)).le, ?_⟩
    have hcomp : ∫ h : EuclideanSpace ℝ (Fin 1), fh h ∂volume = ∫ t : ℝ, stdGauss1 t ∂volume :=
      measurePreserving_equivFin1Real.integral_comp' (g := stdGauss1)
    rw [hcomp, integral_stdGauss1]
  have hfh_cont : Continuous fh :=
    stdGauss1_continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hfhK_pdf : ∀ K, IsPdf (fhK K) := isPdf_bumpShiftPrior
  have hfhK_cont : ∀ K, Continuous (fhK K) := bumpShiftPrior_continuous
  refine ⟨0, fh, fhK, by simp, hfh_pdf, hfh_cont, hfhK_pdf, hfhK_cont, ?_, ?_⟩
  · -- Global uniform convergence: `|fh x - fhK K x| ≤ peak / (K + 1) < ε`.
    intro ε hε
    let peak : ℝ := ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹
    have hpeak_pos : 0 < peak := by
      dsimp [peak]
      positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (peak / ε)
    refine ⟨K₀, fun K hK x => ?_⟩
    have hdiff :
      fh x - fhK K x =
        (1 / ((K : ℝ) + 1)) * (stdGauss1 (x 0) - stdGauss1 (x 0 - ((K : ℝ) + 1))) := by
      dsimp [fh, fhK, bumpShiftPrior]
      ring
    have habs : |stdGauss1 (x 0) - stdGauss1 (x 0 - ((K : ℝ) + 1))| ≤ peak := by
      have h1 := stdGauss1_pos (x 0)
      have h2 := stdGauss1_pos (x 0 - ((K : ℝ) + 1))
      have h3 : stdGauss1 (x 0) ≤ peak := stdGauss1_le_peak (x 0)
      have h4 : stdGauss1 (x 0 - ((K : ℝ) + 1)) ≤ peak := stdGauss1_le_peak (x 0 - ((K : ℝ) + 1))
      rw [abs_le]
      constructor <;> linarith
    have hbd : |fh x - fhK K x| ≤ peak / ((K : ℝ) + 1) := by
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1))]
      calc
        (1 / ((K : ℝ) + 1)) * |stdGauss1 (x 0) - stdGauss1 (x 0 - ((K : ℝ) + 1))| ≤
            (1 / ((K : ℝ) + 1)) * peak :=
          mul_le_mul_of_nonneg_left habs (by positivity)
        _ = peak / ((K : ℝ) + 1) := by ring
    have hlt : peak / ((K : ℝ) + 1) < ε := by
      have hK_real : peak / ε < (K : ℝ) + 1 := by
        have : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hK_real
      linarith
    exact lt_of_le_of_lt hbd hlt
  · -- Not even pointwise convergent at `y = 0`: `cme fh 0 = 0` while `(cme (fhK K) 0) 0 = 1`.
    intro r hr htend
    have hproj_fh : (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh 0) 0 = 0 := by
      rw [cme_zero_matrix fh hfh_pdf 0]
      have hint_fh : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => fh h • h) volume := by
        have hnm : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) volume := by
          have heq :
            (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * fh h) = fun h =>
              |equivFin1Real h| * stdGauss1 (equivFin1Real h) := by
            funext h
            have hnorm : ‖h‖ = |h 0| := by
              rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
            simp [fh, equivFin1Real, hnorm]
          rw [heq]
          exact
            measurePreserving_equivFin1Real.integrable_comp_emb
                equivFin1Real.measurableEmbedding |>.mpr
              integrable_abs_mul_stdGauss1
        refine
          hnm.mono' (hfh_cont.smul continuous_id).aestronglyMeasurable
            (Filter.Eventually.of_forall fun h => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hfh_pdf.1 h), mul_comm]
      have hcomm :
        (∫ h : EuclideanSpace ℝ (Fin 1), fh h • h ∂volume) 0 =
          ∫ h : EuclideanSpace ℝ (Fin 1), (fh h • h) 0 ∂volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_fh).symm
      rw [hcomm]
      have hcomp :
        ∫ h : EuclideanSpace ℝ (Fin 1), (fh h • h) 0 ∂volume =
          ∫ t : ℝ, t * stdGauss1 t ∂volume := by
        have heq :
          (fun h : EuclideanSpace ℝ (Fin 1) => (fh h • h) 0) = fun h =>
            equivFin1Real h * stdGauss1 (equivFin1Real h) := by
          funext h; simp [fh, equivFin1Real, mul_comm]
        rw [heq]
        exact measurePreserving_equivFin1Real.integral_comp' (g := fun t => t * stdGauss1 t)
      rw [hcomp, integral_mul_stdGauss1_eq_zero]
    have hproj_fhK :
      ∀ K, (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) 0) 0 = 1 := by
      intro K
      rw [cme_zero_matrix (fhK K) (hfhK_pdf K) 0]
      have hint_K : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => fhK K h • h) volume := by
        refine
          (integrable_norm_mul_bumpShiftPrior K).mono'
            ((hfhK_cont K).smul continuous_id).aestronglyMeasurable
            (Filter.Eventually.of_forall fun h => ?_)
        rw [norm_smul, Real.norm_of_nonneg ((hfhK_pdf K).1 h), mul_comm]
      have hcomm :
        (∫ h : EuclideanSpace ℝ (Fin 1), fhK K h • h ∂volume) 0 =
          ∫ h : EuclideanSpace ℝ (Fin 1), (fhK K h • h) 0 ∂volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint_K).symm
      rw [hcomm]
      have hcomp :
        ∫ h : EuclideanSpace ℝ (Fin 1), (fhK K h • h) 0 ∂volume =
          ∫ t : ℝ,
            (1 - 1 / ((K : ℝ) + 1)) * (t * stdGauss1 t) +
              (1 / ((K : ℝ) + 1)) * (t * stdGauss1 (t - ((K : ℝ) + 1))) ∂volume := by
        have heq :
          (fun h : EuclideanSpace ℝ (Fin 1) => (fhK K h • h) 0) = fun h =>
            (1 - 1 / ((K : ℝ) + 1)) * (equivFin1Real h * stdGauss1 (equivFin1Real h)) +
              (1 / ((K : ℝ) + 1)) *
                (equivFin1Real h * stdGauss1 (equivFin1Real h - ((K : ℝ) + 1))) := by
          funext h; simp [fhK, bumpShiftPrior, equivFin1Real]; ring
        rw [heq]
        exact
          measurePreserving_equivFin1Real.integral_comp' (g := fun t =>
            (1 - 1 / ((K : ℝ) + 1)) * (t * stdGauss1 t) +
              (1 / ((K : ℝ) + 1)) * (t * stdGauss1 (t - ((K : ℝ) + 1))))
      rw [hcomp]
      have h1 : Integrable (fun t : ℝ => t * stdGauss1 t) volume :=
        integrable_abs_mul_stdGauss1.mono'
          (continuous_id.mul stdGauss1_continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos t)])
      have h2 : Integrable (fun t : ℝ => t * stdGauss1 (t - ((K : ℝ) + 1))) volume :=
        (integrable_abs_mul_stdGauss1_sub ((K : ℝ) + 1) (by positivity)).mono'
          ((continuous_id.mul
              (stdGauss1_continuous.comp
                (continuous_id.sub continuous_const))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos _)])
      rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
        integral_mul_stdGauss1_eq_zero, integral_mul_stdGauss1_shift]
      field_simp
      ring
    have hge :
      ∀ K,
        (1 : ℝ≥0∞) ≤
          ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
            ENNReal.ofReal
              ‖cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh y -
                  cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) y‖ := by
      intro K
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 r :=
        Metric.mem_closedBall_self hr.le
      have hnorm_ge :
        (1 : ℝ) ≤
          ‖cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh 0 -
              cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) 0‖ := by
        have hcoord :=
          PiLp.norm_apply_le
            (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh 0 -
              cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) 0)
            0
        have hval :
          (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh 0 -
                cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) 0)
              0 =
            -1 := by
          simp [hproj_fh, hproj_fhK K]
        rw [hval] at hcoord
        simpa using hcoord
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
        _ ≤
            ENNReal.ofReal
              ‖cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh 0 -
                  cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) 0‖ :=
          ENNReal.ofReal_le_ofReal hnorm_ge
        _ ≤
            ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
              ENNReal.ofReal
                ‖cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh y -
                    cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) y‖ :=
          le_biSup (f := fun y =>
            ENNReal.ofReal
              ‖cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 fh y -
                  cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one 0 (fhK K) y‖)
            h0_mem
    have hle : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge)
    simp at hle

end NotInvertibleCounterexample

/-! ### Counterexamples 9 & 10: Limitations of the clipped CME -/

section ClippedCMELimitations

/-- Indicator PDF of the unit-length interval `[a, a + 1]` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
public noncomputable def shiftIntervalPDF (a : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  Set.indicator {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ a + 1} (fun _ => (1 : ℝ))

private lemma measurableSet_shiftIntervalSet (a : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ a + 1} := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  exact
    (isClosed_le continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet

private lemma measurable_shiftIntervalPDF (a : ℝ) : Measurable (shiftIntervalPDF a) :=
  measurable_const.indicator (measurableSet_shiftIntervalSet a)

private lemma shiftIntervalPDF_nonneg (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ shiftIntervalPDF a x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private lemma shiftIntervalPDF_le_one (a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    shiftIntervalPDF a x ≤ 1 := by
  unfold shiftIntervalPDF
  by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ a + 1}
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private lemma isPdf_shiftIntervalPDF (a : ℝ) : IsPdf (shiftIntervalPDF a) := by
  refine ⟨shiftIntervalPDF_nonneg a, ?_⟩
  unfold shiftIntervalPDF
  change
    ∫ x : EuclideanSpace ℝ (Fin 1),
        Set.indicator {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ a + 1} 1 x ∂volume =
      1
  rw [integral_indicator_one (measurableSet_shiftIntervalSet a)]
  have hpre :
    {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ a + 1} =
      equivFin1Real ⁻¹' Set.Icc a (a + 1) := by
    ext x; simp [equivFin1Real, Set.mem_Icc]
  rw [hpre]
  have hvol : volume (equivFin1Real ⁻¹' Set.Icc a (a + 1)) = volume (Set.Icc a (a + 1)) :=
    measurePreserving_equivFin1Real.measure_preimage measurableSet_Icc.nullMeasurableSet
  rw [Measure.real, hvol, Real.volume_Icc]
  norm_num

private lemma integrable_norm_mul_shiftIntervalPDF (a : ℝ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * shiftIntervalPDF a h) volume := by
  have hint := (integrable_of_isPdf (isPdf_shiftIntervalPDF a)).const_mul (max |a| |a + 1|)
  have hmeas :
    AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * shiftIntervalPDF a h) volume :=
    (continuous_norm.measurable.mul (measurable_shiftIntervalPDF a)).aestronglyMeasurable
  refine hint.mono' hmeas (Filter.Eventually.of_forall fun h => ?_)
  by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ a + 1}
  · have hval : shiftIntervalPDF a h = 1 := Set.indicator_of_mem hh _
    have hnorm_eq : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have hle : |h 0| ≤ max |a| |a + 1| := by
      rw [abs_le]
      constructor
      · linarith [hh.1, neg_abs_le a, le_max_left |a| |a + 1|]
      · linarith [hh.2, le_abs_self (a + 1), le_max_right |a| |a + 1|]
    rw [hval, mul_one, Real.norm_of_nonneg (norm_nonneg h), hnorm_eq, mul_one]
    exact hle
  · have hval : shiftIntervalPDF a h = 0 := Set.indicator_of_notMem hh _
    simp [hval]

private lemma integral_coord_mul_shiftIntervalPDF (a : ℝ) :
    ∫ h : EuclideanSpace ℝ (Fin 1), shiftIntervalPDF a h * h 0 ∂volume = a + 1 / 2 := by
  have hcomp :
    ∫ h : EuclideanSpace ℝ (Fin 1), shiftIntervalPDF a h * h 0 ∂volume =
      ∫ t : ℝ, Set.indicator (Set.Icc a (a + 1)) (fun t => t) t ∂volume := by
    have heq :
      (fun h : EuclideanSpace ℝ (Fin 1) => shiftIntervalPDF a h * h 0) = fun h =>
        Set.indicator (Set.Icc a (a + 1)) (fun t => t) (equivFin1Real h) := by
      funext h
      by_cases hh : a ≤ h 0 ∧ h 0 ≤ a + 1
      · simp [shiftIntervalPDF, equivFin1Real, Set.mem_Icc, hh]
      · simp [shiftIntervalPDF, equivFin1Real, Set.mem_Icc, hh]
    rw [heq]
    exact
      measurePreserving_equivFin1Real.integral_comp' (g :=
        Set.indicator (Set.Icc a (a + 1)) (fun t => t))
  rw [hcomp, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc, ←
    intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  have hderiv : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
    intro t _
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable _ _)]
  ring

private lemma ballClip1_coord_eq_one {x : EuclideanSpace ℝ (Fin 1)} (hx : 1 ≤ x 0) :
    (ballClip 1 x) 0 = 1 := by
  have hnorm : ‖x‖ = x 0 := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x 0)]
  unfold ballClip
  by_cases hle : ‖x‖ ≤ 1
  · simp [hle]
    linarith
  · rw [hnorm] at hle
    simp [hnorm, hle]
    have hpos : x 0 ≠ 0 := by linarith
    field_simp

/-- Mixture PDF `(1 - w) * 1_{[-1, 0]} + w * 1_{[c, c + 1]}` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
public noncomputable def mixShiftPDF (w c : ℝ) (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 - w) * shiftIntervalPDF (-1) h + w * shiftIntervalPDF c h

private lemma isPdf_mixShiftPDF {w c : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsPdf (mixShiftPDF w c) := by
  refine
    ⟨fun h =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (shiftIntervalPDF_nonneg (-1) h))
        (mul_nonneg hw0 (shiftIntervalPDF_nonneg c h)),
      ?_⟩
  unfold mixShiftPDF
  rw [integral_add ((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).const_mul (1 - w))
      ((integrable_of_isPdf (isPdf_shiftIntervalPDF c)).const_mul w),
    integral_const_mul, integral_const_mul, (isPdf_shiftIntervalPDF (-1)).2,
    (isPdf_shiftIntervalPDF c).2]
  ring

private lemma noiseDensR1_eq (y h : EuclideanSpace ℝ (Fin 1)) :
    noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) y
        h =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - h 0) ^ 2 / 2)) := by
  unfold noiseDensR
  rw [multivariateGaussianPDF_eq]
  simp [dotProduct, sq]

private lemma fyPDFR_mix_pos (w a b : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (y : EuclideanSpace ℝ (Fin 1)) :
    0 <
      fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun h => (1 - w) * shiftIntervalPDF a h + w * shiftIntervalPDF b h) y := by
  let c₀ : ℝ := ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]; positivity
  have hlower :
    ∀ (d : ℝ),
      0 <
        ∫ h : EuclideanSpace ℝ (Fin 1),
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF d h ∂volume := by
    intro d
    let M : ℝ := max ((y 0 - d) ^ 2) ((y 0 - (d + 1)) ^ 2)
    have hn_cont :
      Continuous
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h) := by
      simp_rw [noiseDensR1_eq]
      exact
        continuous_const.mul
          (Real.continuous_exp.comp
            ((((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2).div_const
                2).neg))
    have hn_le :
      ∀ h,
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h ≤
          c₀ :=
      fun h => by
      rw [noiseDensR1_eq]
      exact
        mul_le_of_le_one_right hc₀_pos.le
          (Real.exp_le_one_iff.mpr
            (by linarith [div_nonneg (sq_nonneg (y 0 - h 0)) (by norm_num : (0 : ℝ) ≤ 2)]))
    have hInt :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF d h)
        volume := by
      refine
        ((integrable_of_isPdf (isPdf_shiftIntervalPDF d)).const_mul c₀).mono'
          (hn_cont.measurable.mul (measurable_shiftIntervalPDF d)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => ?_)
      have hn_nn :
        0 ≤
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
        rw [noiseDensR1_eq]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hn_nn (shiftIntervalPDF_nonneg d h))]
      exact mul_le_mul_of_nonneg_right (hn_le h) (shiftIntervalPDF_nonneg d h)
    have hge :
      c₀ * Real.exp (-(M / 2)) ≤
        ∫ h,
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF d h ∂volume := by
      calc
        c₀ * Real.exp (-(M / 2)) = ∫ h, (c₀ * Real.exp (-(M / 2))) * shiftIntervalPDF d h ∂volume :=
          by rw [integral_const_mul, (isPdf_shiftIntervalPDF d).2, mul_one]
        _ ≤ _ :=
          integral_mono ((integrable_of_isPdf (isPdf_shiftIntervalPDF d)).const_mul _) hInt fun h =>
            by
            by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | d ≤ x 0 ∧ x 0 ≤ d + 1}
            · refine mul_le_mul_of_nonneg_right ?_ (shiftIntervalPDF_nonneg d h)
              rw [noiseDensR1_eq]
              apply mul_le_mul_of_nonneg_left _ hc₀_pos.le
              apply Real.exp_le_exp.mpr
              have hsq : (y 0 - h 0) ^ 2 ≤ M := by
                have h1 : (y 0 - h 0) ^ 2 ≤ max ((y 0 - d) ^ 2) ((y 0 - (d + 1)) ^ 2) := by
                  by_cases hmid : h 0 ≤ y 0
                  · exact le_trans (by nlinarith [hh.1, hmid]) (le_max_left _ _)
                  · exact le_trans (by nlinarith [hh.2, hmid]) (le_max_right _ _)
                exact h1
              linarith
            · have : shiftIntervalPDF d h = 0 := Set.indicator_of_notMem hh _
              simp [this]
    exact lt_of_lt_of_le (by positivity) hge
  have hInt_d :
    ∀ d,
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF d h)
        volume := by
    intro d
    have hn_cont :
      Continuous
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h) := by
      simp_rw [noiseDensR1_eq]
      exact
        continuous_const.mul
          (Real.continuous_exp.comp
            ((((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2).div_const
                2).neg))
    refine
      ((integrable_of_isPdf (isPdf_shiftIntervalPDF d)).const_mul c₀).mono'
        (hn_cont.measurable.mul (measurable_shiftIntervalPDF d)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => ?_)
    have hn_nn :
      0 ≤
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
      rw [noiseDensR1_eq]; positivity
    have hn_le :
      noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
          y h ≤
        c₀ := by
      rw [noiseDensR1_eq]
      exact
        mul_le_of_le_one_right hc₀_pos.le
          (Real.exp_le_one_iff.mpr
            (by linarith [div_nonneg (sq_nonneg (y 0 - h 0)) (by norm_num : (0 : ℝ) ≤ 2)]))
    rw [Real.norm_of_nonneg (mul_nonneg hn_nn (shiftIntervalPDF_nonneg d h))]
    exact mul_le_mul_of_nonneg_right hn_le (shiftIntervalPDF_nonneg d h)
  unfold fyPDFR
  have hsplit :
    (fun h : EuclideanSpace ℝ (Fin 1) =>
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
          ((1 - w) * shiftIntervalPDF a h + w * shiftIntervalPDF b h)) =
      fun h =>
      (1 - w) *
          (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF a h) +
        w *
          (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF b h) := by
    funext h; ring
  rw [hsplit, integral_add ((hInt_d a).const_mul _) ((hInt_d b).const_mul _), integral_const_mul,
    integral_const_mul]
  have ha := hlower a
  have hb := hlower b
  by_cases hw : w = 0
  · subst hw; linarith
  · have hwp : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
    have h1 :
      0 ≤
        (1 - w) *
          ∫ h,
            noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
              shiftIntervalPDF a h ∂volume :=
      mul_nonneg (sub_nonneg.mpr hw1) ha.le
    linarith [mul_pos hwp hb]

private lemma cmeR_shiftNegOne_coord_nonpos (y : EuclideanSpace ℝ (Fin 1)) :
    (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (shiftIntervalPDF (-1)) y)
        0 ≤
      0 := by
  let fh := shiftIntervalPDF (-1)
  have hfy_pos :
    0 <
      fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) fh
        y := by
    have h := fyPDFR_mix_pos 0 (-1) (-1) le_rfl zero_le_one y
    have heq :
      (fun h : EuclideanSpace ℝ (Fin 1) =>
          (1 - (0 : ℝ)) * shiftIntervalPDF (-1) h + 0 * shiftIntervalPDF (-1) h) =
        fh := by
      funext h; simp [fh]
    rwa [heq] at h
  have hint :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin 1) =>
        ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
              fh h) /
            fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) •
          h)
      volume := by
    have hpeak :
      ∀ h,
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h ≤
          ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by
      intro h
      rw [noiseDensR1_eq]
      have hexp : Real.exp (-((y 0 - h 0) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (by linarith [div_nonneg (sq_nonneg (y 0 - h 0)) (by norm_num : (0 : ℝ) ≤ 2)])
      exact mul_le_of_le_one_right (by positivity) hexp
    have hmeas :
      AEStronglyMeasurable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                fh h) /
              fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) •
            h)
        volume := by
      have hn_cont :
        Continuous
          (fun h : EuclideanSpace ℝ (Fin 1) =>
            noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h) := by
        simp_rw [noiseDensR1_eq]
        exact
          continuous_const.mul
            (Real.continuous_exp.comp
              ((((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2).div_const
                  2).neg))
      exact
        (((hn_cont.measurable.mul (measurable_shiftIntervalPDF (-1))).div_const _).smul
            measurable_id).aestronglyMeasurable
    refine
      ((integrable_norm_mul_shiftIntervalPDF (-1)).const_mul
            ((((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) /
              fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y)).mono'
        hmeas (Filter.Eventually.of_forall fun h => ?_)
    have hn_nn :
      0 ≤
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
      rw [noiseDensR1_eq]; positivity
    rw [norm_smul,
      Real.norm_of_nonneg
        (div_nonneg (mul_nonneg hn_nn (shiftIntervalPDF_nonneg (-1) h)) hfy_pos.le)]
    calc
      (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                fh h /
              fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) *
            ‖h‖ ≤
          ((((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * fh h) /
              fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) *
            ‖h‖ :=
        by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        apply div_le_div_of_nonneg_right _ hfy_pos.le
        exact mul_le_mul_of_nonneg_right (hpeak h) (shiftIntervalPDF_nonneg (-1) h)
      _ =
          (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ /
              fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) *
            (‖h‖ * fh h) :=
        by ring
  unfold cmeR
  have hcomm :
    (∫ h : EuclideanSpace ℝ (Fin 1),
          ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                fh h) /
              fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) •
            h ∂volume)
        0 =
      ∫ h : EuclideanSpace ℝ (Fin 1),
        ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
              fh h) /
            fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) fh y) *
          h 0 ∂volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint).symm
  rw [hcomm]
  refine integral_nonpos fun h => ?_
  by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ -1 + 1}
  · have hn_nn :
      0 ≤
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
      rw [noiseDensR1_eq]; positivity
    have hcoeff_nn :
      0 ≤
        (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            fh h) /
          fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
            fh y :=
      div_nonneg (mul_nonneg hn_nn (shiftIntervalPDF_nonneg (-1) h)) hfy_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (by linarith [hh.2])
  · have hzero : fh h = 0 := Set.indicator_of_notMem hh _
    simp [hzero]

/-- **Counterexample to global uniform convergence of the clipped CME**: for `m = n = 1`, `S = 1`,
`A = 1`, `R = 1`, with compactly supported prior `f_H = 1_{[-1, 0]}` (supported in `closedBall 0 1`)
and approximating priors `f_K = (1 - w_K) f_H + w_K 1_{[c_K, c_K + 1]}` where `w_K = 1/(K+1)²` and
`c_K = K + 1`, all hypotheses of `clipped_cme_uniform_balls_R` hold (including weighted `L¹`
convergence), yet `clip₁ ∘ ĥ^(K)` does **not** converge uniformly on all of `ℝ` to `ĥ`. -/
public theorem no_global_uniform_clipped_cme :
    ∃ (fh : EuclideanSpace ℝ (Fin 1) → ℝ) (fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsPdf fh ∧
        (∀ h, 1 < ‖h‖ → fh h = 0) ∧
        (∀ K, IsPdf (fhK K)) ∧
        (∀ ε > 0,
          ∃ K₀ : ℕ,
            ∀ K ≥ K₀,
              ∫⁻ h : EuclideanSpace ℝ (Fin 1),
                  ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
                ENNReal.ofReal ε) ∧
        ¬TendstoUniformly
            (fun K y =>
              ballClip 1
                (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y))
            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) fh)
            atTop := by
  let fh : EuclideanSpace ℝ (Fin 1) → ℝ := shiftIntervalPDF (-1)
  let wK : ℕ → ℝ := fun K => 1 / ((K : ℝ) + 1) ^ 2
  let cK : ℕ → ℝ := fun K => (K : ℝ) + 1
  let fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun K => mixShiftPDF (wK K) (cK K)
  have hwK_pos : ∀ K, 0 < wK K := fun K => by
    dsimp [wK]; positivity
  have hwK_le : ∀ K, wK K ≤ 1 := fun K => by
    dsimp [wK]
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hcK_ge : ∀ K, 1 ≤ cK K := fun K => by
    dsimp [cK]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hfh_supp : ∀ h : EuclideanSpace ℝ (Fin 1), 1 < ‖h‖ → fh h = 0 := by
    intro h hh
    apply Set.indicator_of_notMem
    intro hmem
    have hnorm : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm] at hh
    have : |h 0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    linarith
  refine
    ⟨fh, fhK, isPdf_shiftIntervalPDF (-1), hfh_supp, fun K =>
      isPdf_mixShiftPDF (hwK_pos K).le (hwK_le K), ?_, ?_⟩
  · -- Weighted L¹ convergence: `∫ (1 + ‖h‖) |fh - fhK K| ≤ 5 / (K + 1)`.
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (5 / ε)
    refine ⟨K₀, fun K hK => ?_⟩
    have hdom_int :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          wK K * ((1 + ‖h‖) * fh h + (1 + ‖h‖) * shiftIntervalPDF (cK K) h))
        volume := by
      have h1 : Integrable (fun h => (1 + ‖h‖) * fh h) volume := by
        refine
          ((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).add
                (integrable_norm_mul_shiftIntervalPDF (-1))).congr
            (Filter.Eventually.of_forall fun h => by
              simp [Pi.add_apply]; ring)
      have h2 : Integrable (fun h => (1 + ‖h‖) * shiftIntervalPDF (cK K) h) volume := by
        refine
          ((integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K))).add
                (integrable_norm_mul_shiftIntervalPDF (cK K))).congr
            (Filter.Eventually.of_forall fun h => by
              simp [Pi.add_apply]; ring)
      exact (h1.add h2).const_mul (wK K)
    have hpt_le :
      ∀ h : EuclideanSpace ℝ (Fin 1),
        (1 + ‖h‖) * |fh h - fhK K h| ≤
          wK K * ((1 + ‖h‖) * fh h + (1 + ‖h‖) * shiftIntervalPDF (cK K) h) := by
      intro h
      have hdiff : fh h - fhK K h = wK K * (fh h - shiftIntervalPDF (cK K) h) := by
        dsimp [fhK, mixShiftPDF, fh]; ring
      rw [hdiff, abs_mul, abs_of_pos (hwK_pos K)]
      have habs : |fh h - shiftIntervalPDF (cK K) h| ≤ fh h + shiftIntervalPDF (cK K) h := by
        rw [abs_le]
        constructor <;> linarith [shiftIntervalPDF_nonneg (-1) h, shiftIntervalPDF_nonneg (cK K) h]
      calc
        (1 + ‖h‖) * (wK K * |fh h - shiftIntervalPDF (cK K) h|) =
            wK K * ((1 + ‖h‖) * |fh h - shiftIntervalPDF (cK K) h|) :=
          by ring
        _ ≤ wK K * ((1 + ‖h‖) * (fh h + shiftIntervalPDF (cK K) h)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs (by positivity)) (hwK_pos K).le
        _ = wK K * ((1 + ‖h‖) * fh h + (1 + ‖h‖) * shiftIntervalPDF (cK K) h) := by ring
    have hK_int :
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h|) volume := by
      have hmeas :
        AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h|)
          volume := by
        have hm1 : Measurable fh := measurable_shiftIntervalPDF (-1)
        have hm2 : Measurable (fhK K) :=
          (measurable_const.mul hm1).add (measurable_const.mul (measurable_shiftIntervalPDF (cK K)))
        exact
          ((continuous_const.add continuous_norm).measurable.mul
              (continuous_abs.measurable.comp (hm1.sub hm2))).aestronglyMeasurable
      refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      exact hpt_le h
    have h1_le : ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * fh h ∂volume ≤ 2 := by
      have hle : ∀ h, (1 + ‖h‖) * fh h ≤ 2 * fh h := fun h => by
        by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ -1 + 1}
        · have hnorm : ‖h‖ = |h 0| := by
            rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
          have : ‖h‖ ≤ 1 := by
            rw [hnorm, abs_le]; constructor <;> linarith [hh.1, hh.2]
          nlinarith [shiftIntervalPDF_nonneg (-1) h]
        · have : fh h = 0 := Set.indicator_of_notMem hh _
          simp [this]
      calc
        ∫ h, (1 + ‖h‖) * fh h ∂volume ≤ ∫ h, 2 * fh h ∂volume :=
          integral_mono
            (((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).add
                  (integrable_norm_mul_shiftIntervalPDF (-1))).congr
              (Filter.Eventually.of_forall fun h => by
                simp [Pi.add_apply]; ring))
            ((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).const_mul 2) hle
        _ = 2 := by rw [integral_const_mul, (isPdf_shiftIntervalPDF (-1)).2, mul_one]
    have h2_le :
      ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * shiftIntervalPDF (cK K) h ∂volume ≤ 2 + cK K := by
      have hle :
        ∀ h, (1 + ‖h‖) * shiftIntervalPDF (cK K) h ≤ (2 + cK K) * shiftIntervalPDF (cK K) h :=
        fun h => by
        by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | cK K ≤ x 0 ∧ x 0 ≤ cK K + 1}
        · have hnorm : ‖h‖ = |h 0| := by
            rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
          have hpos : 0 ≤ h 0 := by linarith [hh.1, hcK_ge K]
          have : ‖h‖ ≤ cK K + 1 := by
            rw [hnorm, abs_of_nonneg hpos]; exact hh.2
          nlinarith [shiftIntervalPDF_nonneg (cK K) h]
        · have : shiftIntervalPDF (cK K) h = 0 := Set.indicator_of_notMem hh _
          simp [this]
      calc
        ∫ h, (1 + ‖h‖) * shiftIntervalPDF (cK K) h ∂volume ≤
            ∫ h, (2 + cK K) * shiftIntervalPDF (cK K) h ∂volume :=
          integral_mono
            (((integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K))).add
                  (integrable_norm_mul_shiftIntervalPDF (cK K))).congr
              (Filter.Eventually.of_forall fun h => by
                simp [Pi.add_apply]; ring))
            ((integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K))).const_mul (2 + cK K)) hle
        _ = 2 + cK K := by rw [integral_const_mul, (isPdf_shiftIntervalPDF (cK K)).2, mul_one]
    have hint_le :
      ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ 5 / ((K : ℝ) + 1) := by
      calc
        ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤
            ∫ h, wK K * ((1 + ‖h‖) * fh h + (1 + ‖h‖) * shiftIntervalPDF (cK K) h) ∂volume :=
          integral_mono hK_int hdom_int hpt_le
        _ =
            wK K *
              ((∫ h, (1 + ‖h‖) * fh h ∂volume) +
                ∫ h, (1 + ‖h‖) * shiftIntervalPDF (cK K) h ∂volume) :=
          by
          rw [integral_const_mul,
            integral_add
              (((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).add
                    (integrable_norm_mul_shiftIntervalPDF (-1))).congr
                (Filter.Eventually.of_forall fun h => by
                  simp [Pi.add_apply]; ring))
              (((integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K))).add
                    (integrable_norm_mul_shiftIntervalPDF (cK K))).congr
                (Filter.Eventually.of_forall fun h => by
                  simp [Pi.add_apply]; ring))]
        _ ≤ wK K * (2 + (2 + cK K)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le) (hwK_pos K).le
        _ = (4 + ((K : ℝ) + 1)) / ((K : ℝ) + 1) ^ 2 := by
          dsimp [wK, cK]; ring
        _ ≤ (5 * ((K : ℝ) + 1)) / ((K : ℝ) + 1) ^ 2 := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) K]
        _ = 5 / ((K : ℝ) + 1) := by
          have hne : (K : ℝ) + 1 ≠ 0 := by positivity
          field_simp
    have hnn : 0 ≤ᵐ[volume] fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h| :=
      Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hK_int hnn]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
    have hlt : 5 / ((K : ℝ) + 1) < ε := by
      have hK_real : 5 / ε < (K : ℝ) + 1 := by
        have : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hK_real
      linarith
    exact lt_of_le_of_lt hint_le hlt
  · -- Not uniformly convergent: at `y = c_K` for large `K`, `clip₁(ĥ^(K)(y)) = 1` while `ĥ(y) ≤ 0`.
    intro hunif
    obtain ⟨K₀, hK₀⟩ :=
      Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one)
    let K : ℕ := max K₀ 16
    have hK_ge_K₀ : K₀ ≤ K := le_max_left _ _
    have hc_ge : (17 : ℝ) ≤ cK K := by
      dsimp [cK]
      have : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_max_right K₀ 16)
      linarith
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => cK K)
    have hbd := hK₀ K hK_ge_K₀ y
    -- Show `(cmeR ... (fhK K) y) 0 ≥ 1`.
    let c₀ : ℝ := ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]; positivity
    let fK := fhK K
    have hfK_pdf : IsPdf fK := isPdf_mixShiftPDF (hwK_pos K).le (hwK_le K)
    let fy : ℝ :=
      fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) fK
        y
    have hfy_pos : 0 < fy := fyPDFR_mix_pos (wK K) (-1) (cK K) (hwK_pos K).le (hwK_le K) y
    -- Bound the `fh` contribution to `fy` from above and the bump contribution from below.
    let I₁ : ℝ :=
      ∫ h : EuclideanSpace ℝ (Fin 1),
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
          fh h ∂volume
    let I₂ : ℝ :=
      ∫ h : EuclideanSpace ℝ (Fin 1),
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
          shiftIntervalPDF (cK K) h ∂volume
    have hn_le_peak :
      ∀ h,
        noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h ≤
          c₀ := by
      intro h; rw [noiseDensR1_eq]
      exact
        mul_le_of_le_one_right hc₀_pos.le
          (Real.exp_le_one_iff.mpr
            (by linarith [div_nonneg (sq_nonneg (y 0 - h 0)) (by norm_num : (0 : ℝ) ≤ 2)]))
    have hn_cont :
      Continuous
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h) := by
      simp_rw [noiseDensR1_eq]
      exact
        continuous_const.mul
          (Real.continuous_exp.comp
            ((((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).pow 2).div_const
                2).neg))
    have hInt₁ :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            fh h)
        volume := by
      refine
        ((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).const_mul c₀).mono'
          (hn_cont.measurable.mul (measurable_shiftIntervalPDF (-1))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => ?_)
      have hn_nn :
        0 ≤
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
        rw [noiseDensR1_eq]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hn_nn (shiftIntervalPDF_nonneg (-1) h))]
      exact mul_le_mul_of_nonneg_right (hn_le_peak h) (shiftIntervalPDF_nonneg (-1) h)
    have hInt₂ :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
            shiftIntervalPDF (cK K) h)
        volume := by
      refine
        ((integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K))).const_mul c₀).mono'
          (hn_cont.measurable.mul (measurable_shiftIntervalPDF (cK K))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => ?_)
      have hn_nn :
        0 ≤
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
        rw [noiseDensR1_eq]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hn_nn (shiftIntervalPDF_nonneg (cK K) h))]
      exact mul_le_mul_of_nonneg_right (hn_le_peak h) (shiftIntervalPDF_nonneg (cK K) h)
    have hI₁_le : I₁ ≤ c₀ * Real.exp (-(cK K ^ 2 / 2)) := by
      calc
        I₁ ≤ ∫ h, (c₀ * Real.exp (-(cK K ^ 2 / 2))) * fh h ∂volume :=
          integral_mono hInt₁ ((integrable_of_isPdf (isPdf_shiftIntervalPDF (-1))).const_mul _)
            fun h => by
            by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ -1 + 1}
            · refine mul_le_mul_of_nonneg_right ?_ (shiftIntervalPDF_nonneg (-1) h)
              rw [noiseDensR1_eq]
              apply mul_le_mul_of_nonneg_left _ hc₀_pos.le
              apply Real.exp_le_exp.mpr
              have hy0 : y 0 = cK K := rfl
              rw [hy0]
              have hsq : cK K ^ 2 ≤ (cK K - h 0) ^ 2 := by nlinarith [hh.2, hc_ge]
              linarith
            · have : fh h = 0 := Set.indicator_of_notMem hh _
              simp [this]
        _ = c₀ * Real.exp (-(cK K ^ 2 / 2)) := by
          rw [integral_const_mul, (isPdf_shiftIntervalPDF (-1)).2, mul_one]
    have hI₂_ge : c₀ * Real.exp (-(1 / 2 : ℝ)) ≤ I₂ := by
      calc
        c₀ * Real.exp (-(1 / 2 : ℝ)) =
            ∫ h, (c₀ * Real.exp (-(1 / 2 : ℝ))) * shiftIntervalPDF (cK K) h ∂volume :=
          by rw [integral_const_mul, (isPdf_shiftIntervalPDF (cK K)).2, mul_one]
        _ ≤ I₂ :=
          integral_mono ((integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K))).const_mul _) hInt₂
            fun h => by
            by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | cK K ≤ x 0 ∧ x 0 ≤ cK K + 1}
            · refine mul_le_mul_of_nonneg_right ?_ (shiftIntervalPDF_nonneg (cK K) h)
              rw [noiseDensR1_eq]
              apply mul_le_mul_of_nonneg_left _ hc₀_pos.le
              apply Real.exp_le_exp.mpr
              have hy0 : y 0 = cK K := rfl
              rw [hy0]
              have hsq : (cK K - h 0) ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
              linarith
            · have : shiftIntervalPDF (cK K) h = 0 := Set.indicator_of_notMem hh _
              simp [this]
    have hI₁_nn : 0 ≤ I₁ :=
      integral_nonneg fun h =>
        mul_nonneg
          (by
            rw [noiseDensR1_eq]; positivity)
          (shiftIntervalPDF_nonneg (-1) h)
    have hI₂_nn : 0 ≤ I₂ :=
      integral_nonneg fun h =>
        mul_nonneg
          (by
            rw [noiseDensR1_eq]; positivity)
          (shiftIntervalPDF_nonneg (cK K) h)
    have hfy_eq : fy = (1 - wK K) * I₁ + wK K * I₂ := by
      dsimp only [fy, fyPDFR, fK, fhK, mixShiftPDF, fh, I₁, I₂]
      have hsplit :
        (fun h : EuclideanSpace ℝ (Fin 1) =>
            noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
              ((1 - wK K) * shiftIntervalPDF (-1) h + wK K * shiftIntervalPDF (cK K) h)) =
          fun h =>
          (1 - wK K) *
              (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                shiftIntervalPDF (-1) h) +
            wK K *
              (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                shiftIntervalPDF (cK K) h) := by
        funext h; ring
      rw [hsplit, integral_add (hInt₁.const_mul _) (hInt₂.const_mul _), integral_const_mul,
        integral_const_mul]
    have hfy_ge : wK K * (c₀ * Real.exp (-(1 / 2 : ℝ))) ≤ fy := by
      rw [hfy_eq]
      have h1 : 0 ≤ (1 - wK K) * I₁ := mul_nonneg (sub_nonneg.mpr (hwK_le K)) hI₁_nn
      have h2 : wK K * (c₀ * Real.exp (-(1 / 2 : ℝ))) ≤ wK K * I₂ :=
        mul_le_mul_of_nonneg_left hI₂_ge (hwK_pos K).le
      linarith
    -- Lower bound `(cmeR ... fK y) 0 ≥ cK K - (cK K + 1) * (I₁ / fy)`.
    have hInt_cme :
      Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                fK h) /
              fy) •
            h)
        volume := by
      have hm_fK : Measurable fK :=
        (measurable_const.mul (measurable_shiftIntervalPDF (-1))).add
          (measurable_const.mul (measurable_shiftIntervalPDF (cK K)))
      have hmeas :
        AEStronglyMeasurable
          (fun h : EuclideanSpace ℝ (Fin 1) =>
            ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                  fK h) /
                fy) •
              h)
          volume :=
        (((hn_cont.measurable.mul hm_fK).div_const fy).smul measurable_id).aestronglyMeasurable
      have hdom :
        Integrable
          (fun h : EuclideanSpace ℝ (Fin 1) =>
            (c₀ / fy) * ((1 - wK K) * (‖h‖ * fh h) + wK K * (‖h‖ * shiftIntervalPDF (cK K) h)))
          volume :=
        (((integrable_norm_mul_shiftIntervalPDF (-1)).const_mul _).add
              ((integrable_norm_mul_shiftIntervalPDF (cK K)).const_mul _)).const_mul
          _
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun h => ?_)
      have hn_nn :
        0 ≤
          noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
            (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
        rw [noiseDensR1_eq]; positivity
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hn_nn (hfK_pdf.1 h)) hfy_pos.le)]
      calc
        (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                  fK h /
                fy) *
              ‖h‖ ≤
            (c₀ * fK h / fy) * ‖h‖ :=
          by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
          apply div_le_div_of_nonneg_right _ hfy_pos.le
          exact mul_le_mul_of_nonneg_right (hn_le_peak h) (hfK_pdf.1 h)
        _ = (c₀ / fy) * ((1 - wK K) * (‖h‖ * fh h) + wK K * (‖h‖ * shiftIntervalPDF (cK K) h)) := by
          dsimp [fK, fhK, mixShiftPDF, fh]; ring
    have hcme_coord_ge :
      cK K - (cK K + 1) * (I₁ / fy) ≤
        (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) fK
            y)
          0 := by
      unfold cmeR
      have hcomm :
        (∫ h : EuclideanSpace ℝ (Fin 1),
              ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    fK h) /
                  fy) •
                h ∂volume)
            0 =
          ∫ h : EuclideanSpace ℝ (Fin 1),
            ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                  fK h) /
                fy) *
              h 0 ∂volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hInt_cme).symm
      rw [hcomm]
      have hlow_int :
        Integrable
          (fun h : EuclideanSpace ℝ (Fin 1) =>
            (cK K *
                  (wK K *
                    (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                        (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                      shiftIntervalPDF (cK K) h)) -
                (1 - wK K) *
                  (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    fh h)) /
              fy)
          volume :=
        (((hInt₂.const_mul (wK K)).const_mul (cK K)).sub (hInt₁.const_mul (1 - wK K))).div_const fy
      have hlow_val :
        ∫ h : EuclideanSpace ℝ (Fin 1),
            (cK K *
                  (wK K *
                    (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                        (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                      shiftIntervalPDF (cK K) h)) -
                (1 - wK K) *
                  (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    fh h)) /
              fy ∂volume =
          cK K - (cK K + 1) * ((1 - wK K) * I₁ / fy) := by
        rw [integral_div, integral_sub ((hInt₂.const_mul _).const_mul _) (hInt₁.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        have hsub : wK K * I₂ = fy - (1 - wK K) * I₁ := by linarith [hfy_eq]
        change
          (cK K * (wK K * I₂) - (1 - wK K) * I₁) / fy = cK K - (cK K + 1) * ((1 - wK K) * I₁ / fy)
        rw [hsub]
        field_simp [hfy_pos.ne']
        ring
      have hpt :
        ∀ h : EuclideanSpace ℝ (Fin 1),
          (cK K *
                  (wK K *
                    (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                        (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                      shiftIntervalPDF (cK K) h)) -
                (1 - wK K) *
                  (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    fh h)) /
              fy ≤
            ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                  fK h) /
                fy) *
              h 0 := by
        intro h
        have hn_nn :
          0 ≤
            noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) y h := by
          rw [noiseDensR1_eq]; positivity
        have h1 : -fh h ≤ fh h * h 0 := by
          by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0 ∧ x 0 ≤ -1 + 1}
          · have : fh h = 1 := Set.indicator_of_mem hh _
            rw [this]; linarith [hh.1]
          · have : fh h = 0 := Set.indicator_of_notMem hh _
            simp [this]
        have h2 : cK K * shiftIntervalPDF (cK K) h ≤ shiftIntervalPDF (cK K) h * h 0 := by
          by_cases hh : h ∈ {x : EuclideanSpace ℝ (Fin 1) | cK K ≤ x 0 ∧ x 0 ≤ cK K + 1}
          · have : shiftIntervalPDF (cK K) h = 1 := Set.indicator_of_mem hh _
            rw [this]; linarith [hh.1]
          · have : shiftIntervalPDF (cK K) h = 0 := Set.indicator_of_notMem hh _
            simp [this]
        have hnum :
          cK K *
                (wK K *
                  (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    shiftIntervalPDF (cK K) h)) -
              (1 - wK K) *
                (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                  fh h) ≤
            (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                fK h) *
              h 0 := by
          have hw0 := (hwK_pos K).le
          have hw1 := sub_nonneg.mpr (hwK_le K)
          dsimp [fK, fhK, mixShiftPDF, fh] at *
          nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hw1 hn_nn),
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hw0 hn_nn)]
        calc
          _ ≤
              ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    fK h) *
                  h 0) /
                fy :=
            div_le_div_of_nonneg_right hnum hfy_pos.le
          _ =
              ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                    fK h) /
                  fy) *
                h 0 :=
            by ring
      have hint_rhs :
        Integrable
          (fun h : EuclideanSpace ℝ (Fin 1) =>
            ((noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (1 : Matrix (Fin 1) (Fin 1) ℝ) y h *
                  fK h) /
                fy) *
              h 0)
          volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hInt_cme
      have hmono := integral_mono hlow_int hint_rhs hpt
      rw [hlow_val] at hmono
      have hdrop : (1 - wK K) * I₁ / fy ≤ I₁ / fy := by
        apply div_le_div_of_nonneg_right _ hfy_pos.le
        nlinarith [hwK_pos K, hI₁_nn]
      nlinarith [hc_ge]
    -- Show `(cK K + 1) * (I₁ / fy) ≤ 1` using `exp(u) ≥ u^2 / 2`.
    have hratio_le : (cK K + 1) * (I₁ / fy) ≤ 1 := by
      have h1 :
        I₁ / fy ≤ (c₀ * Real.exp (-(cK K ^ 2 / 2))) / (wK K * (c₀ * Real.exp (-(1 / 2 : ℝ)))) :=
        div_le_div₀ (by positivity) hI₁_le (by positivity) hfy_ge
      have hsimp :
        (c₀ * Real.exp (-(cK K ^ 2 / 2))) / (wK K * (c₀ * Real.exp (-(1 / 2 : ℝ)))) =
          cK K ^ 2 * Real.exp (-((cK K ^ 2 - 1) / 2)) := by
        have hw : wK K = (cK K ^ 2)⁻¹ := by
          dsimp [wK, cK]; rw [one_div]
        rw [hw]
        have hc0ne : c₀ ≠ 0 := hc₀_pos.ne'
        have hcne : cK K ≠ 0 := by linarith
        have hexp_eq :
          Real.exp (-(cK K ^ 2 / 2)) / Real.exp (-(1 / 2 : ℝ)) =
            Real.exp (-((cK K ^ 2 - 1) / 2)) := by
          rw [← Real.exp_sub]; congr 1; ring
        calc
          (c₀ * Real.exp (-(cK K ^ 2 / 2))) / ((cK K ^ 2)⁻¹ * (c₀ * Real.exp (-(1 / 2 : ℝ)))) =
              cK K ^ 2 * (Real.exp (-(cK K ^ 2 / 2)) / Real.exp (-(1 / 2 : ℝ))) :=
            by field_simp [hc0ne, hcne]
          _ = cK K ^ 2 * Real.exp (-((cK K ^ 2 - 1) / 2)) := by rw [hexp_eq]
      let u : ℝ := (cK K ^ 2 - 1) / 2
      have hu_nn : 0 ≤ u := by
        dsimp [u]; nlinarith [hc_ge]
      have hexp_lb : u ^ 2 / 2 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu_nn 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
        linarith
      have hpoly : (cK K + 1) * cK K ^ 2 ≤ u ^ 2 / 2 := by
        dsimp [u]
        nlinarith [hc_ge]
      have hprod : (cK K + 1) * (cK K ^ 2 * Real.exp (-u)) ≤ 1 := by
        rw [Real.exp_neg, ← mul_assoc]
        calc
          (cK K + 1) * cK K ^ 2 * (Real.exp u)⁻¹ ≤ (u ^ 2 / 2) * (Real.exp u)⁻¹ := by gcongr
          _ ≤ Real.exp u * (Real.exp u)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ (Real.exp_pos u).ne'
      calc
        (cK K + 1) * (I₁ / fy) ≤ (cK K + 1) * (cK K ^ 2 * Real.exp (-u)) := by
          rw [← hsimp]
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ 1 := hprod
    have hcme_ge_one :
      1 ≤
        (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) fK
            y)
          0 := by
      linarith [hcme_coord_ge, hratio_le]
    have hclip_eq :
      (ballClip 1
            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) fK y))
          0 =
        1 :=
      ballClip1_coord_eq_one hcme_ge_one
    have hfh_le :
      (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ) fh
            y)
          0 ≤
        0 :=
      cmeR_shiftNegOne_coord_nonpos y
    have hnorm_ge :
      1 ≤
        dist
          (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
            fh y)
          (ballClip 1
            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (1 : Matrix (Fin 1) (Fin 1) ℝ) fK y)) := by
      rw [dist_eq_norm]
      have hcoord :=
        PiLp.norm_apply_le
          (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
              fh y -
            ballClip 1
              (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (1 : Matrix (Fin 1) (Fin 1) ℝ) fK y))
          0
      simp only [PiLp.sub_apply, hclip_eq, Real.norm_eq_abs] at hcoord
      have :
        1 ≤
          |(cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (1 : Matrix (Fin 1) (Fin 1) ℝ)
                  fh y)
                0 -
              1| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    linarith

/-- **Counterexample: plain `L¹` convergence is not enough for the clipped CME** (when `ker A ≠ 0`).
For `m = n = 1`, `S = 1`, `A = 0`, `R = 1`, with compactly supported prior `f_H = 1_{[-1, 0]}`
(supported in `closedBall 0 1`) and `f_K = (1 - 1/(K+1)) f_H + (1/(K+1)) 1_{[2(K+1), 2(K+1)+1]}`,
`f_K → f_H` in plain `L¹`. Yet because `A = 0`, the CME equals the constant prior mean:
`ĥ(y) = -1/2` while `ĥ^(K)(y) = 3/2 + 1/(K+1) ≥ 1`, so `clip₁(ĥ^(K)(y)) = 1` for every `K` and
every `y`. Thus locally uniform, `L¹`, `L²`, and MSE convergence all fail simultaneously. -/
public theorem plain_L1_not_enough_for_clipped_cme :
    ∃ (fh : EuclideanSpace ℝ (Fin 1) → ℝ) (fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ),
      IsPdf fh ∧
        (∀ h, 1 < ‖h‖ → fh h = 0) ∧
        (∀ K, IsPdf (fhK K)) ∧
        Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), |fh h - fhK K h| ∂volume) atTop (nhds 0) ∧
        (∀ r : ℝ,
          0 < r →
            ¬Tendsto
                (fun K =>
                  ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
                    ENNReal.ofReal
                      ‖cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                            (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y -
                          ballClip 1
                            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                              (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y)‖)
                atTop (nhds 0)) ∧
        (¬Tendsto
            (fun K =>
              ∫ y : EuclideanSpace ℝ (Fin 1),
                ‖ballClip 1
                      (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                        (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
                    cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (0 : Matrix (Fin 1) (Fin 1) ℝ) fh
                      y‖ ∂(obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) fh))
            atTop (nhds 0)) ∧
        (¬Tendsto
            (fun K =>
              ∫ y : EuclideanSpace ℝ (Fin 1),
                ‖ballClip 1
                        (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                          (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
                      cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                        (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y‖ ^
                  2 ∂(obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) fh))
            atTop (nhds 0)) := by
  let fh : EuclideanSpace ℝ (Fin 1) → ℝ := shiftIntervalPDF (-1)
  let wK : ℕ → ℝ := fun K => 1 / ((K : ℝ) + 1)
  let cK : ℕ → ℝ := fun K => 2 * ((K : ℝ) + 1)
  let fhK : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun K => mixShiftPDF (wK K) (cK K)
  have hwK_pos : ∀ K, 0 < wK K := fun K => by
    dsimp [wK]; positivity
  have hwK_le : ∀ K, wK K ≤ 1 := fun K => by
    dsimp [wK]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hfh_pdf : IsPdf fh := isPdf_shiftIntervalPDF (-1)
  have hfhK_pdf : ∀ K, IsPdf (fhK K) := fun K => isPdf_mixShiftPDF (hwK_pos K).le (hwK_le K)
  have hfh_supp : ∀ h : EuclideanSpace ℝ (Fin 1), 1 < ‖h‖ → fh h = 0 := by
    intro h hh
    apply Set.indicator_of_notMem
    intro hmem
    have hnorm : ‖h‖ = |h 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm] at hh
    have : |h 0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
    linarith
  -- Plain L¹ error is bounded by `2 / (K + 1) → 0`.
  have hL1_tend :
    Tendsto (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), |fh h - fhK K h| ∂volume) atTop (nhds 0) := by
    refine
      squeeze_zero (fun K => integral_nonneg fun _ => abs_nonneg _) (fun K => ?_)
        (show Tendsto (fun K : ℕ => 2 / ((K : ℝ) + 1)) atTop (nhds 0) by
          simpa [div_eq_mul_inv] using
            (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    have hdom_int :
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => wK K * (fh h + shiftIntervalPDF (cK K) h))
        volume :=
      ((integrable_of_isPdf hfh_pdf).add
            (integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K)))).const_mul
        (wK K)
    have hpt : ∀ h, |fh h - fhK K h| ≤ wK K * (fh h + shiftIntervalPDF (cK K) h) := by
      intro h
      have hdiff : fh h - fhK K h = wK K * (fh h - shiftIntervalPDF (cK K) h) := by
        dsimp [fhK, mixShiftPDF, fh]; ring
      rw [hdiff, abs_mul, abs_of_pos (hwK_pos K)]
      apply mul_le_mul_of_nonneg_left _ (hwK_pos K).le
      rw [abs_le]
      constructor <;> linarith [shiftIntervalPDF_nonneg (-1) h, shiftIntervalPDF_nonneg (cK K) h]
    have hmeas : AEStronglyMeasurable (fun h => |fh h - fhK K h|) volume := by
      have hm1 : Measurable fh := measurable_shiftIntervalPDF (-1)
      have hm2 : Measurable (fhK K) :=
        (measurable_const.mul hm1).add (measurable_const.mul (measurable_shiftIntervalPDF (cK K)))
      exact (continuous_abs.measurable.comp (hm1.sub hm2)).aestronglyMeasurable
    have hInt : Integrable (fun h => |fh h - fhK K h|) volume :=
      hdom_int.mono' hmeas
        (Filter.Eventually.of_forall fun h => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt h)
    calc
      ∫ h, |fh h - fhK K h| ∂volume ≤ ∫ h, wK K * (fh h + shiftIntervalPDF (cK K) h) ∂volume :=
        integral_mono hInt hdom_int hpt
      _ = wK K * ((∫ h, fh h ∂volume) + ∫ h, shiftIntervalPDF (cK K) h ∂volume) := by
        rw [integral_const_mul,
          integral_add (integrable_of_isPdf hfh_pdf)
            (integrable_of_isPdf (isPdf_shiftIntervalPDF (cK K)))]
      _ = 2 / ((K : ℝ) + 1) := by
        rw [hfh_pdf.2, (isPdf_shiftIntervalPDF (cK K)).2]; dsimp [wK]; ring
  -- Pointwise lower bound: for every `K` and every `y`, `‖clip₁(ĥ^(K)(y)) - ĥ(y)‖ ≥ 1`.
  have hpt_lb :
    ∀ (K : ℕ) (y : EuclideanSpace ℝ (Fin 1)),
      1 ≤
        ‖ballClip 1
              (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
            cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ)
              fh y‖ := by
    intro K y
    have hfh_coord :
      (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ) fh
            y)
          0 =
        -(1 / 2 : ℝ) := by
      change
        (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y)
            0 =
          -(1 / 2 : ℝ)
      rw [cme_zero_matrix fh hfh_pdf y]
      have hint : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => fh h • h) volume :=
        (integrable_norm_mul_shiftIntervalPDF (-1)).mono'
          ((measurable_shiftIntervalPDF (-1)).smul measurable_id).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => by
            rw [norm_smul, Real.norm_of_nonneg (hfh_pdf.1 h), mul_comm])
      have hcomm :
        (∫ h : EuclideanSpace ℝ (Fin 1), fh h • h ∂volume) 0 =
          ∫ h : EuclideanSpace ℝ (Fin 1), (fh h • h) 0 ∂volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint).symm
      rw [hcomm]
      change ∫ h, shiftIntervalPDF (-1) h * h 0 ∂volume = -(1 / 2 : ℝ)
      rw [integral_coord_mul_shiftIntervalPDF (-1)]
      norm_num
    have hfhK_coord :
      1 ≤
        (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ)
            (fhK K) y)
          0 := by
      change
        1 ≤
          (cme 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ)
              (fhK K) y)
            0
      rw [cme_zero_matrix (fhK K) (hfhK_pdf K) y]
      have hint1 : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => fh h • h) volume :=
        (integrable_norm_mul_shiftIntervalPDF (-1)).mono'
          ((measurable_shiftIntervalPDF (-1)).smul measurable_id).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => by
            rw [norm_smul, Real.norm_of_nonneg (hfh_pdf.1 h), mul_comm])
      have hint2 :
        Integrable (fun h : EuclideanSpace ℝ (Fin 1) => shiftIntervalPDF (cK K) h • h) volume :=
        (integrable_norm_mul_shiftIntervalPDF (cK K)).mono'
          ((measurable_shiftIntervalPDF (cK K)).smul measurable_id).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => by
            rw [norm_smul, Real.norm_of_nonneg (shiftIntervalPDF_nonneg (cK K) h), mul_comm])
      have hint : Integrable (fun h : EuclideanSpace ℝ (Fin 1) => fhK K h • h) volume := by
        have heq :
          (fun h => fhK K h • h) = fun h =>
            (1 - wK K) • (fh h • h) + wK K • (shiftIntervalPDF (cK K) h • h) := by
          funext h; dsimp [fhK, mixShiftPDF, fh]; rw [add_smul, mul_smul, mul_smul]
        rw [heq]
        exact (hint1.smul (1 - wK K)).add (hint2.smul (wK K))
      have hcomm :
        (∫ h : EuclideanSpace ℝ (Fin 1), fhK K h • h ∂volume) 0 =
          ∫ h : EuclideanSpace ℝ (Fin 1), (fhK K h • h) 0 ∂volume :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint).symm
      rw [hcomm]
      have hsplit :
        (fun h : EuclideanSpace ℝ (Fin 1) => (fhK K h • h) 0) = fun h =>
          (1 - wK K) * (shiftIntervalPDF (-1) h * h 0) +
            wK K * (shiftIntervalPDF (cK K) h * h 0) := by
        funext h; dsimp [fhK, mixShiftPDF, fh]; simp [add_mul, mul_assoc]
      have hInt_p1 :
        Integrable (fun h : EuclideanSpace ℝ (Fin 1) => shiftIntervalPDF (-1) h * h 0) volume := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint1
        refine h.congr (Filter.Eventually.of_forall fun h => by simp [fh])
      have hInt_p2 :
        Integrable (fun h : EuclideanSpace ℝ (Fin 1) => shiftIntervalPDF (cK K) h * h 0)
          volume := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hint2
        refine h.congr (Filter.Eventually.of_forall fun h => by simp)
      change ∫ h, (fhK K h • h) 0 ∂volume ≥ 1
      rw [hsplit, integral_add (hInt_p1.const_mul _) (hInt_p2.const_mul _), integral_const_mul,
        integral_const_mul, integral_coord_mul_shiftIntervalPDF (-1),
        integral_coord_mul_shiftIntervalPDF (cK K)]
      dsimp [wK, cK]
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hval :
        (1 - 1 / ((K : ℝ) + 1)) * (-1 + 1 / 2) + 1 / ((K : ℝ) + 1) * (2 * ((K : ℝ) + 1) + 1 / 2) =
          3 / 2 + 1 / ((K : ℝ) + 1) := by
        field_simp
        ring
      rw [hval]
      linarith [show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity]
    have hclip_eq :
      (ballClip 1
            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y))
          0 =
        1 :=
      ballClip1_coord_eq_one hfhK_coord
    have hcoord :=
      PiLp.norm_apply_le
        (ballClip 1
            (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
          cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ)
            fh y)
        0
    simp only [PiLp.sub_apply, hclip_eq, hfh_coord, Real.norm_eq_abs] at hcoord
    norm_num at hcoord
    linarith
  have hobs_prob :
    obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one (0 : Matrix (Fin 1) (Fin 1) ℝ) fh
        Set.univ =
      1 := by
    have h :=
      isProbabilityMeasure_obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
        (0 : Matrix (Fin 1) (Fin 1) ℝ) fh hfh_pdf
    exact h.measure_univ
  refine ⟨fh, fhK, hfh_pdf, hfh_supp, hfhK_pdf, hL1_tend, ?_, ?_, ?_⟩
  · -- Not locally uniform.
    intro r hr htend
    have hge :
      ∀ K,
        (1 : ℝ≥0∞) ≤
          ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r,
            ENNReal.ofReal
              ‖cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y -
                  ballClip 1
                    (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y)‖ := by
      intro K
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 r :=
        Metric.mem_closedBall_self hr.le
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
        _ ≤
            ENNReal.ofReal
              ‖cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (0 : Matrix (Fin 1) (Fin 1) ℝ) fh 0 -
                  ballClip 1
                    (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) 0)‖ :=
          by
          apply ENNReal.ofReal_le_ofReal
          rw [norm_sub_rev]
          exact hpt_lb K 0
        _ ≤ _ :=
          le_biSup (f := fun y =>
            ENNReal.ofReal
              ‖cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y -
                  ballClip 1
                    (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y)‖)
            h0_mem
    have hle : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge)
    simp at hle
  · -- Not L¹ convergent (constant integrand `≥ 1` over a probability measure).
    intro htend
    have hprob :=
      isProbabilityMeasure_obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
        (0 : Matrix (Fin 1) (Fin 1) ℝ) fh hfh_pdf
    have hge :
      ∀ K,
        (1 : ℝ) ≤
          ∫ y : EuclideanSpace ℝ (Fin 1),
            ‖ballClip 1
                  (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
                cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) fh
                  y‖ ∂(obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (0 : Matrix (Fin 1) (Fin 1) ℝ) fh) := by
      intro K
      have hconst :
        ∀ y,
          ballClip 1
                (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
              cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y =
            ballClip 1
                (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) 0) -
              cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (0 : Matrix (Fin 1) (Fin 1) ℝ) fh 0 := by
        intro y
        change
          ballClip 1 (cme 1 _ _ 0 (fhK K) y) - cme 1 _ _ 0 fh y =
            ballClip 1 (cme 1 _ _ 0 (fhK K) 0) - cme 1 _ _ 0 fh 0
        rw [cme_zero_matrix (fhK K) (hfhK_pdf K) y, cme_zero_matrix (fhK K) (hfhK_pdf K) 0,
          cme_zero_matrix fh hfh_pdf y, cme_zero_matrix fh hfh_pdf 0]
      simp_rw [hconst, integral_const, Measure.real, hobs_prob, ENNReal.toReal_one, one_smul]
      exact hpt_lb K 0
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge)
    linarith
  · -- Not L² convergent (constant integrand `≥ 1` over a probability measure).
    intro htend
    have hge :
      ∀ K,
        (1 : ℝ) ≤
          ∫ y : EuclideanSpace ℝ (Fin 1),
            ‖ballClip 1
                    (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                      (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
                  cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                    (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y‖ ^
              2 ∂(obsLaw 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
              (0 : Matrix (Fin 1) (Fin 1) ℝ) fh) := by
      intro K
      have hconst :
        ∀ y,
          ballClip 1
                (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) y) -
              cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (0 : Matrix (Fin 1) (Fin 1) ℝ) fh y =
            ballClip 1
                (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                  (0 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K) 0) -
              cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
                (0 : Matrix (Fin 1) (Fin 1) ℝ) fh 0 := by
        intro y
        change
          ballClip 1 (cme 1 _ _ 0 (fhK K) y) - cme 1 _ _ 0 fh y =
            ballClip 1 (cme 1 _ _ 0 (fhK K) 0) - cme 1 _ _ 0 fh 0
        rw [cme_zero_matrix (fhK K) (hfhK_pdf K) y, cme_zero_matrix (fhK K) (hfhK_pdf K) 0,
          cme_zero_matrix fh hfh_pdf y, cme_zero_matrix fh hfh_pdf 0]
      simp_rw [hconst, integral_const, Measure.real, hobs_prob, ENNReal.toReal_one, one_smul]
      nlinarith [hpt_lb K 0]
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge)
    linarith

end ClippedCMELimitations
