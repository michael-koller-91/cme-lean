module

public import Definitions
public import Main
public import WeightedL1ApproxByGMM
public import UniformApproxByGMM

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
-/

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped ENNReal

section NoUniformGMM

/-- Every finite Gaussian mixture PDF is continuous. -/
public theorem continuous_gmmPDF (n k : ℕ) (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (μ : Fin k → Fin n → ℝ) :
    Continuous (gmmPDF n k Cov hC w μ) := by
  unfold gmmPDF
  exact continuous_finsetSum _ fun i _ =>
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
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isClosed_le hcont continuous_const).measurableSet

/-- `unitIntervalPDF` is measurable. -/
public theorem measurable_unitIntervalPDF : Measurable unitIntervalPDF :=
  measurable_const.indicator measurableSet_unitIntervalSet

/-- `unitIntervalPDF` is a probability density function w.r.t. `volume` on
`EuclideanSpace ℝ (Fin 1)`. -/
public theorem isPdf_unitIntervalPDF : IsPdf unitIntervalPDF := by
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x, ?_⟩
  unfold unitIntervalPDF
  change ∫ x : EuclideanSpace ℝ (Fin 1),
    Set.indicator {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} 1 x ∂volume = 1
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
      volume (((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))) ⁻¹'
          Set.Icc (0 : ℝ) 1) =
        volume (Set.Icc (0 : ℝ) 1) :=
    (hmp2.comp hmp).measure_preimage measurableSet_Icc.nullMeasurableSet
  rw [Measure.real, hvol, Real.volume_Icc]
  norm_num

/-- `unitIntervalPDF` has finite first moment. -/
public theorem integrable_norm_mul_unitIntervalPDF :
    Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * unitIntervalPDF h) volume := by
  have hint := integrable_of_isPdf isPdf_unitIntervalPDF
  have hmeas : AEStronglyMeasurable
      (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * unitIntervalPDF h) volume :=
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
public theorem not_continuous_unitIntervalPDF : ¬ Continuous unitIntervalPDF := by
  intro hcont
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k => WithLp.toLp 2 (fun _ => -((1 : ℝ) / ((k : ℝ) + 1)))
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
public theorem not_tendstoUniformly_unitIntervalPDF
    (g : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (hcont : ∀ K, Continuous (g K)) :
    ¬ TendstoUniformly g unitIntervalPDF atTop := by
  intro hunif
  exact not_continuous_unitIntervalPDF (hunif.continuous (Filter.Eventually.of_forall hcont).frequently)

/-- **Counterexample to uniform GMM approximation**: there exists a measurable PDF `f` on
`ℝ` with finite first moment such that no sequence of finite Gaussian mixture PDFs (even with
varying component counts, covariances, weights, and locations) converges uniformly to `f`. -/
public theorem no_uniform_gmm_approximation :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsPdf f ∧ Measurable f ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 1) => ‖h‖ * f h) volume ∧
      ∀ (k : ℕ → ℕ) (Cov : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (hC : ∀ K, (Cov K).PosDef)
        (w : ∀ K, Fin (k K) → ℝ) (μ : ∀ K, Fin (k K) → Fin 1 → ℝ),
        ¬ TendstoUniformly (fun K => gmmPDF 1 (k K) (Cov K) (hC K) (w K) (μ K)) f atTop :=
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
    exact mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
      (Real.sqrt_pos.mpr (Matrix.PosDef.smul Matrix.PosDef.one hv).det_pos)
  · unfold gauss1D
    have hcast : ∀ x : EuclideanSpace ℝ (Fin 1),
        multivariateGaussianPDF 1 (WithLp.toLp 2 (0 : Fin 1 → ℝ))
          (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Matrix.PosDef.smul Matrix.PosDef.one hv) x =
        multivariateGaussianPDF 1 (0 : Fin 1 → ℝ)
          (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Matrix.PosDef.smul Matrix.PosDef.one hv) x :=
      fun _ => rfl
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x => (hcast x).symm)).trans
      (integral_multivariateGaussianPDF_one 1 (WithLp.toLp 2 (0 : Fin 1 → ℝ))
        (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Matrix.PosDef.smul Matrix.PosDef.one hv))

/-- Explicit scalar formula for `gauss1D v hv`. -/
private lemma gauss1D_eq (v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) :
    gauss1D v hv x =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ * Real.exp (-(x 0 ^ 2 / (2 * v))) := by
  unfold gauss1D
  rw [multivariateGaussianPDF_eq]
  have hdet : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = v := by
    simp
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
    noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
        (1 : Matrix (Fin 1) (Fin 1) ℝ) y h =
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - h 0) ^ 2 / 2)) := by
  unfold noiseDensR
  rw [multivariateGaussianPDF_eq]
  simp [dotProduct, sq]

/-- The product `noiseDensR(y, h) * gauss1D v(h)` factors into a positive `h`-independent
constant times a shifted Gaussian `gauss1D (v / (v + 1))` centered at `(v / (v + 1)) * y`. -/
private lemma noiseDens1D_mul_gauss1D (v : ℝ) (hv : 0 < v)
    (y h : EuclideanSpace ℝ (Fin 1)) :
    let τ := v / (v + 1)
    let hτ : 0 < τ := div_pos hv (by linarith)
    let c := ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
      (Real.sqrt (v + 1))⁻¹ * Real.exp (-(y 0 ^ 2 / (2 * (v + 1))))
    noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
        (1 : Matrix (Fin 1) (Fin 1) ℝ) y h * gauss1D v hv h =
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
      ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
        (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹) =
      (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹) *
        (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹) := by
    rw [← hsqrt]
    field_simp
  calc
    ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y 0 - h 0) ^ 2 / 2)) *
        (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹ * Real.exp (-(h 0 ^ 2 / (2 * v))))
      = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
          ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt v)⁻¹) *
          (Real.exp (-((y 0 - h 0) ^ 2 / 2)) * Real.exp (-(h 0 ^ 2 / (2 * v)))) := by ring
    _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
          ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹) *
          Real.exp (-((y 0 - h 0) ^ 2 / 2) + -(h 0 ^ 2 / (2 * v))) := by
        rw [hnorm, ← Real.exp_add]
    _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
          ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹) *
          (Real.exp (-(y 0 ^ 2 / (2 * (v + 1)))) * Real.exp (-((h 0 - τ * y 0) ^ 2 / (2 * τ)))) := by
        rw [hexp, Real.exp_add]
    _ = ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (Real.sqrt (v + 1))⁻¹ *
          Real.exp (-(y 0 ^ 2 / (2 * (v + 1)))) *
          (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt τ)⁻¹ *
            Real.exp (-((h 0 - τ * y 0) ^ 2 / (2 * τ)))) := by ring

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
    MeasureTheory.integral_neg_eq_self
      (fun h : EuclideanSpace ℝ (Fin 1) => gauss1D v hv h • h) volume
  have hswap :
      ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume =
        -(∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume) := by
    calc
      ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv h • h ∂volume
        = ∫ h : EuclideanSpace ℝ (Fin 1), gauss1D v hv (-h) • (-h) ∂volume := hneg.symm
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
  have hg := integral_gaussian_bounded 1 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hcov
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
    cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (gauss1D v hv) y =
      (v / (v + 1)) • y := by
  let τ : ℝ := v / (v + 1)
  let hτ : 0 < τ := div_pos hv (by linarith)
  let c : ℝ := ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
    (Real.sqrt (v + 1))⁻¹ * Real.exp (-(y 0 ^ 2 / (2 * (v + 1))))
  have hc_pos : 0 < c := by
    dsimp [c]
    exact mul_pos
      (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _))
        (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))))
      (Real.exp_pos _)
  have hfac : ∀ h : EuclideanSpace ℝ (Fin 1),
      noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) y h * gauss1D v hv h =
        c * gauss1D τ hτ (WithLp.toLp 2 ((-(τ • (y : Fin 1 → ℝ))) + (h : Fin 1 → ℝ))) :=
    noiseDens1D_mul_gauss1D v hv y
  have hpdf_τ := isPdf_gauss1D τ hτ
  have hmeas_τ : Measurable (gauss1D τ hτ) :=
    multivariateGaussianPDF_continuous 1 0 _ _ |>.measurable
  have hfy :
      fyPDFR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (gauss1D v hv) y = c := by
    unfold fyPDFR
    simp_rw [hfac, integral_const_mul]
    rw [integral_toLp_trans 1 (-(τ • (y : Fin 1 → ℝ))) (gauss1D τ hτ) hmeas_τ.aestronglyMeasurable]
    rw [hpdf_τ.2, mul_one]
  unfold cmeR
  rw [hfy]
  have hratio : ∀ h : EuclideanSpace ℝ (Fin 1),
      (noiseDensR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) y h * gauss1D v hv h) / c =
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
    refine hnm.mono' (hmeas_τ.smul measurable_id).aestronglyMeasurable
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
      (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        ∫⁻ h : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume < ENNReal.ofReal ε) ∧
      ¬ TendstoUniformly
        (fun K => cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (fhK K))
        (cmeR 1 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
          (1 : Matrix (Fin 1) (Fin 1) ℝ) fh)
        atTop := by
  let vK : ℕ → ℝ := fun K => 1 + (1 : ℝ) / ((K : ℝ) + 1)
  have hvK_pos : ∀ K, 0 < vK K := fun K => by dsimp [vK]; positivity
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
  refine ⟨fh, fhK, isPdf_gauss1D 1 zero_lt_one, integrable_norm_mul_gauss1D 1 zero_lt_one,
    fun K => isPdf_gauss1D (vK K) (hvK_pos K), ?_, ?_⟩
  · -- Weighted L¹ convergence by DCT with dominator `2 * (1 + ‖h‖) * gauss1D 2`.
    have hbound_int : Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) => 2 * (1 + ‖h‖) * gauss1D 2 (by norm_num) h) volume := by
      have h1 := (integrable_of_isPdf (isPdf_gauss1D 2 (by norm_num))).const_mul 2
      have h2 := (integrable_norm_mul_gauss1D 2 (by norm_num)).const_mul 2
      refine (h1.add h2).congr (Filter.Eventually.of_forall fun h => ?_)
      simp [Pi.add_apply]; ring
    have hgauss_le : ∀ (v : ℝ) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (h : EuclideanSpace ℝ (Fin 1)),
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
      have hmul := mul_le_mul hcoeff hexp (Real.exp_pos _).le
        (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (mul_nonneg hpi_pos.le (Real.sqrt_nonneg _))))
      linarith [hmul, show Real.sqrt 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2)⁻¹ *
          Real.exp (-(h 0 ^ 2 / (2 * 2))) =
        Real.sqrt 2 * (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 2)⁻¹ *
          Real.exp (-(h 0 ^ 2 / (2 * 2)))) by ring]
    have hdom_int : Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) =>
          (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h) volume := by
      refine (hbound_int.const_mul (Real.sqrt 2)).congr (Filter.Eventually.of_forall fun h => ?_)
      ring
    have hconv : Tendsto
        (fun K => ∫ h : EuclideanSpace ℝ (Fin 1), (1 + ‖h‖) * |fh h - fhK K h| ∂volume)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 1), (0 : ℝ) ∂volume by simp]
      refine tendsto_integral_of_dominated_convergence
        (fun h => (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h) ?_ hdom_int ?_ ?_
      · intro K
        exact ((continuous_const.add continuous_norm).mul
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
          (1 + ‖h‖) * |fh h - fhK K h|
            ≤ (1 + ‖h‖) * (fh h + fhK K h) := mul_le_mul_of_nonneg_left habs (by positivity)
          _ ≤ (1 + ‖h‖) * (2 * Real.sqrt 2 * gauss1D 2 (by norm_num) h) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (2 * Real.sqrt 2) * (1 + ‖h‖) * gauss1D 2 (by norm_num) h := by ring
      · refine Filter.Eventually.of_forall fun h => ?_
        have hvK_tend : Tendsto vK atTop (𝓝 1) := by
          dsimp [vK]
          simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hfg : Tendsto (fun K => fhK K h) atTop (𝓝 (fh h)) := by
          simp_rw [show ∀ K, fhK K h =
              ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (vK K))⁻¹ *
                Real.exp (-(h 0 ^ 2 / (2 * vK K))) from fun K => gauss1D_eq (vK K) (hvK_pos K) h,
            show fh h =
              ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt 1)⁻¹ *
                Real.exp (-(h 0 ^ 2 / (2 * 1))) from gauss1D_eq 1 zero_lt_one h]
          refine Tendsto.mul ?_ ?_
          · exact Tendsto.inv₀
              (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hvK_tend))
              (mul_ne_zero (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
                (by simp))
          · exact Real.continuous_exp.continuousAt.tendsto.comp
              (((tendsto_const_nhds.div (tendsto_const_nhds.mul hvK_tend) (by norm_num))).neg)
        have habs_tend : Tendsto (fun K => |fh h - fhK K h|) atTop (𝓝 0) := by
          simpa [sub_self] using ((tendsto_const_nhds (x := fh h)).sub hfg).abs
        simpa using tendsto_const_nhds.mul habs_tend
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hconv ε hε)
    refine ⟨K₀, fun K hK => ?_⟩
    have hK_int : Integrable
        (fun h : EuclideanSpace ℝ (Fin 1) => (1 + ‖h‖) * |fh h - fhK K h|) volume := by
      refine hdom_int.mono'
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
        (1 + ‖h‖) * |fh h - fhK K h|
          ≤ (1 + ‖h‖) * (fh h + fhK K h) := mul_le_mul_of_nonneg_left habs (by positivity)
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
      simp only [y, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
      rw [abs_of_pos (show 0 < slope from hslope_pos)]
    have hnorm_slope : ‖(1 : ℝ) / ((1 : ℝ) + 1) - vK K / (vK K + 1)‖ = slope := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hslope_pos]
    rw [hnorm_slope, hnorm_y, mul_div_cancel₀ _ hslope_pos.ne'] at hbd
    linarith

end NoGlobalUniformCME

section NoUniformGMMContinuous

/-- Half-width of the `k`-th triangular spike: `r_k = (1/2)^(k+2) ≤ 1/4`. -/
@[expose]
public noncomputable def spikeRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

private lemma spikeRadius_pos (k : ℕ) : 0 < spikeRadius k := by
  unfold spikeRadius; positivity

private lemma spikeRadius_le_quarter (k : ℕ) : spikeRadius k ≤ 1 / 4 := by
  unfold spikeRadius
  calc (1 / 2 : ℝ) ^ (k + 2)
      = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by rw [pow_add]
    _ ≤ 1 * (1 / 2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 4 := by norm_num

/-- The `k`-th triangular tent spike centered at `k + 1` with height `2` and half-width
`spikeRadius k = (1/2)^(k+2)`. -/
@[expose]
public noncomputable def spikeTerm (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (2 * (1 - |x 0 - ((k : ℝ) + 1)| / spikeRadius k))

private lemma spikeTerm_nonneg (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ spikeTerm k x := le_max_left _ _

private lemma spikeTerm_continuous (k : ℕ) : Continuous (spikeTerm k) := by
  unfold spikeTerm
  have hx : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  exact continuous_const.max
    (continuous_const.mul (continuous_const.sub (((hx.sub continuous_const).abs).div_const _)))

private lemma spikeTerm_eq_zero_of_ge (k : ℕ) (x : EuclideanSpace ℝ (Fin 1))
    (hx : spikeRadius k ≤ |x 0 - ((k : ℝ) + 1)|) : spikeTerm k x = 0 := by
  unfold spikeTerm
  apply max_eq_left
  have hdiv : 1 ≤ |x 0 - ((k : ℝ) + 1)| / spikeRadius k :=
    (one_le_div (spikeRadius_pos k)).mpr hx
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
  have htri : |((j : ℝ) + 1) - ((k : ℝ) + 1)| ≤
      |x 0 - ((j : ℝ) + 1)| + |x 0 - ((k : ℝ) + 1)| := by
    have := abs_sub_le ((j : ℝ) + 1) (x 0) ((k : ℝ) + 1)
    rwa [abs_sub_comm ((j : ℝ) + 1) (x 0)] at this
  linarith [spikeRadius_le_quarter j]

/-- Continuous PDF on `ℝ` with disjoint triangular spikes of height `2` centered at `k + 1`. -/
@[expose]
public noncomputable def spikePDF : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun x => ∑' k : ℕ, spikeTerm k x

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
    have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in 𝓝 x₀,
        |x 0 - ((k : ℝ) + 1)| < 1 / 2 := by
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
    have htri : |x₀ 0 - ((k : ℝ) + 1)| ≤ |x₀ 0 - x 0| + |x 0 - ((k : ℝ) + 1)| :=
      abs_sub_le _ _ _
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
  have hcast :
      ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume = ∫ t : ℝ, g1 t ∂volume := by
    have heq : spikeTerm k = fun x => g1 (e x) := by funext x; rfl
    rw [heq]
    exact hmp.integral_comp' (g := g1)
  rw [hcast]
  have hshift : ∫ t : ℝ, g1 t ∂volume = ∫ u : ℝ, max 0 (2 * (1 - |u| / r)) ∂volume := by
    have := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ)) g1 c
    simpa [g1, sub_eq_add_neg] using this.symm
  rw [hshift]
  have hsupp : ∫ u : ℝ, max 0 (2 * (1 - |u| / r)) ∂volume =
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
  rw [hsupp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have hcont_u : Continuous (fun u : ℝ => max 0 (2 * (1 - |u| / r))) :=
    continuous_const.max (continuous_const.mul (continuous_const.sub (continuous_abs.div_const r)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_u.intervalIntegrable (-r) 0) (hcont_u.intervalIntegrable 0 r)]
  have hleft : ∫ u in (-r)..0, max 0 (2 * (1 - |u| / r)) = r := by
    have hcongr : Set.EqOn (fun u : ℝ => max 0 (2 * (1 - |u| / r)))
        (fun u : ℝ => 2 * (1 + u / r)) (Set.uIcc (-r) 0) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le (by linarith : -r ≤ 0)] at hu
      rw [abs_of_nonpos hu.2, neg_div, sub_neg_eq_add]
      apply max_eq_right
      have : -1 ≤ u / r := (le_div_iff₀ hr).mpr (by linarith [hu.1])
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (-r) 0,
        HasDerivAt (fun t : ℝ => 2 * (t + t ^ 2 / (2 * r))) (2 * (1 + u / r)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => t + t ^ 2 / (2 * r)) (1 + u / r) u := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hdiv : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * r)) (u / r) u := by
          convert hsq.div_const (2 * r) using 1
          field_simp
        exact (hasDerivAt_id u).add hdiv
      exact h1.const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.add (continuous_id.div_const r))).intervalIntegrable _ _)]
    field_simp
    ring
  have hright : ∫ u in 0..r, max 0 (2 * (1 - |u| / r)) = r := by
    have hcongr : Set.EqOn (fun u : ℝ => max 0 (2 * (1 - |u| / r)))
        (fun u : ℝ => 2 * (1 - u / r)) (Set.uIcc 0 r) := by
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le hr.le] at hu
      rw [abs_of_nonneg hu.1]
      apply max_eq_right
      have : u / r ≤ 1 := (div_le_one hr).mpr hu.2
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ u ∈ Set.uIcc 0 r,
        HasDerivAt (fun t : ℝ => 2 * (t - t ^ 2 / (2 * r))) (2 * (1 - u / r)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / (2 * r)) (1 - u / r) u := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hdiv : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * r)) (u / r) u := by
          convert hsq.div_const (2 * r) using 1
          field_simp
        exact (hasDerivAt_id u).sub hdiv
      exact h1.const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).intervalIntegrable _ _)]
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
    exact (isClosed_le continuous_const hx).measurableSet.inter
      (isClosed_le hx continuous_const).measurableSet
  have hSfin : volume S < ⊤ := by
    have hmp : MeasurePreserving
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))) volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
    have hpre : S = ((MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))) ⁻¹'
        Set.Icc (c - r) (c + r) := by
      ext x; simp [S, Set.mem_Icc]
    rw [hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hdom : Integrable (Set.indicator S (fun _ => (2 : ℝ))) volume :=
    (integrableOn_const (hs := hSfin.ne)).integrable_indicator hSmeas
  refine hdom.mono' (spikeTerm_continuous k).aestronglyMeasurable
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
  have hsum_int : Summable (fun k : ℕ => ∫ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ ∂volume) := by
    have heq : ∀ k : ℕ, ∫ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ ∂volume =
        (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      calc ∫ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ ∂volume
          = ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume :=
            integral_congr_ae (Filter.Eventually.of_forall fun x =>
              Real.norm_of_nonneg (spikeTerm_nonneg k x))
        _ = (1 / 2 : ℝ) ^ (k + 1) := integral_spikeTerm k
    simp_rw [heq]
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, mul_comm] using hgeom.mul_left (1 / 2 : ℝ)
  have htsum_eq : ∫ x : EuclideanSpace ℝ (Fin 1), (∑' k : ℕ, spikeTerm k x) ∂volume =
      ∑' k : ℕ, ∫ x : EuclideanSpace ℝ (Fin 1), spikeTerm k x ∂volume :=
    MeasureTheory.integral_tsum (fun k => (spikeTerm_continuous k).aestronglyMeasurable)
      (by
        have hlt : ∑' k : ℕ, ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ₑ ∂volume < ⊤ := by
          have hbridge : ∀ k : ℕ,
              ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖spikeTerm k x‖ₑ ∂volume =
                ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
            intro k
            rw [← integral_spikeTerm k, ofReal_integral_eq_lintegral_ofReal
              (integrable_spikeTerm k) (Filter.Eventually.of_forall (spikeTerm_nonneg k))]
            exact lintegral_congr fun x => (Real.enorm_eq_ofReal (spikeTerm_nonneg k x))
          simp_rw [hbridge]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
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
  have hrew : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    funext k; rw [pow_succ]; ring
  rw [hrew, tsum_mul_left, hgeom]
  norm_num

/-- `spikePDF` does **not** vanish at infinity (it takes the value `2` at every positive integer). -/
public theorem not_vanishesAtInfinity_spikePDF : ¬ VanishesAtInfinity spikePDF := by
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
public theorem vanishesAtInfinity_gmmPDF (n k : ℕ) (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (μ : Fin k → Fin n → ℝ) :
    VanishesAtInfinity (gmmPDF n k Cov hC w μ) := by
  unfold VanishesAtInfinity gmmPDF
  have hlim : ∀ i : Fin k,
      Tendsto (fun x : EuclideanSpace ℝ (Fin n) =>
        w i * multivariateGaussianPDF n (μ i) Cov hC x)
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := fun i => by
    simpa using (vanishesAtInfinity_multivariateGaussianPDF n (μ i) Cov hC).const_mul (w i)
  simpa using tendsto_finsetSum Finset.univ fun i _ => hlim i

/-- A uniform limit of functions that vanish at infinity also vanishes at infinity. -/
private lemma vanishesAtInfinity_of_tendstoUniformly {n : ℕ}
    {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunif : TendstoUniformly g f atTop) (hv : ∀ K, VanishesAtInfinity (g K)) :
    VanishesAtInfinity f := by
  unfold VanishesAtInfinity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)).exists
  obtain ⟨R, _, hR⟩ := exists_norm_gt_abs_lt_of_vanishesAtInfinity (hv K) (half_pos hε)
  rw [Filter.Eventually, mem_cocompact]
  refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, isCompact_closedBall _ _,
    fun x hx => ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
  have h1 : |f x - g K x| < ε / 2 := by simpa [Real.dist_eq] using hK x
  have h2 : |g K x| < ε / 2 := hR x hx.le
  calc |f x| = |(f x - g K x) + g K x| := by ring_nf
    _ ≤ |f x - g K x| + |g K x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Counterexample to uniform GMM approximation for continuous PDFs**: there exists a
**continuous** PDF `f` on `ℝ` (namely `spikePDF`) such that no sequence of finite Gaussian mixture
PDFs (even with varying component counts, covariances, weights, and locations) converges uniformly
to `f`. This shows that `VanishesAtInfinity` in `gmm_density_uniform` cannot be dropped. -/
public theorem no_uniform_gmm_approximation_continuous :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsPdf f ∧ Continuous f ∧
      ∀ (k : ℕ → ℕ) (Cov : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (hC : ∀ K, (Cov K).PosDef)
        (w : ∀ K, Fin (k K) → ℝ) (μ : ∀ K, Fin (k K) → Fin 1 → ℝ),
        ¬ TendstoUniformly (fun K => gmmPDF 1 (k K) (Cov K) (hC K) (w K) (μ K)) f atTop :=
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
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _))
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

private lemma measurePreserving_equivFin1Real :
    MeasurePreserving equivFin1Real volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma equivFin1Real_symm_eq (x : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 (fun _ : Fin 1 => equivFin1Real x) = x := by
  apply WithLp.ofLp_injective 2
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rfl

private lemma integral_stdGauss1 : ∫ t : ℝ, stdGauss1 t ∂volume = 1 := by
  have h1 : ∫ x : EuclideanSpace ℝ (Fin 1), gauss1D 1 zero_lt_one x ∂volume =
      ∫ t : ℝ, stdGauss1 t ∂volume := by
    have heq : gauss1D 1 zero_lt_one = fun x => stdGauss1 (equivFin1Real x) := by
      funext x; rw [stdGauss1_eq_gauss1D, equivFin1Real_symm_eq]
    rw [heq]
    exact measurePreserving_equivFin1Real.integral_comp' (g := stdGauss1)
  rw [← h1]
  exact (isPdf_gauss1D 1 zero_lt_one).2

private lemma integrable_stdGauss1 : Integrable stdGauss1 volume :=
  integrable_of_integral_eq_one integral_stdGauss1

private lemma integrable_abs_mul_stdGauss1 : Integrable (fun t : ℝ => |t| * stdGauss1 t) volume := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖ * gauss1D 1 zero_lt_one x) =
      fun x => (fun t : ℝ => |t| * stdGauss1 t) (equivFin1Real x) := by
    funext x
    have hn : ‖x‖ = |equivFin1Real x| := by
      rw [EuclideanSpace.norm_eq]
      simp [equivFin1Real, Real.sqrt_sq_eq_abs]
    rw [hn, show gauss1D 1 zero_lt_one x = stdGauss1 (equivFin1Real x) by
      rw [stdGauss1_eq_gauss1D, equivFin1Real_symm_eq]]
  have hint := integrable_norm_mul_gauss1D 1 zero_lt_one
  rw [heq] at hint
  exact (measurePreserving_equivFin1Real.integrable_comp_emb
    equivFin1Real.measurableEmbedding).mp hint

private lemma integrable_sq_mul_stdGauss1 : Integrable (fun t : ℝ => t ^ 2 * stdGauss1 t) volume := by
  have hdom_int : Integrable (fun t : ℝ =>
      4 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 4))) volume := by
    have hg := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    refine (hg.const_mul (4 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    ring_nf
  refine hdom_int.mono'
    ((continuous_pow 2).mul stdGauss1_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (stdGauss1_pos t).le)]
  unfold stdGauss1
  have hu : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [Real.add_one_le_exp (t ^ 2 / 4)]
  have hexp_le : t ^ 2 / 4 * Real.exp (-(t ^ 2 / 4)) ≤ 1 := by
    calc t ^ 2 / 4 * Real.exp (-(t ^ 2 / 4))
        ≤ Real.exp (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hkey : t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤ 4 * Real.exp (-(t ^ 2 / 4)) := by
    have hsplit : Real.exp (-(t ^ 2 / 2)) =
        Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc t ^ 2 * (Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)))
        = 4 * (t ^ 2 / 4 * Real.exp (-(t ^ 2 / 4))) * Real.exp (-(t ^ 2 / 4)) := by ring
      _ ≤ 4 * 1 * Real.exp (-(t ^ 2 / 4)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith
      _ = 4 * Real.exp (-(t ^ 2 / 4)) := by ring
  have hpi : 0 ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).le
  calc t ^ 2 * (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 2)))
      = ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by ring
    _ ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * (4 * Real.exp (-(t ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hkey hpi
    _ = 4 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(t ^ 2 / 4)) := by ring

private lemma integral_mul_stdGauss1_eq_zero : ∫ t : ℝ, t * stdGauss1 t ∂volume = 0 := by
  have hneg := MeasureTheory.integral_neg_eq_self (fun t : ℝ => t * stdGauss1 t) volume
  have hswap : ∫ t : ℝ, t * stdGauss1 t ∂volume = -(∫ t : ℝ, t * stdGauss1 t ∂volume) := by
    calc ∫ t : ℝ, t * stdGauss1 t ∂volume
        = ∫ t : ℝ, (-t) * stdGauss1 (-t) ∂volume := hneg.symm
      _ = ∫ t : ℝ, -(t * stdGauss1 t) ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only; rw [stdGauss1_even]; ring
      _ = -(∫ t : ℝ, t * stdGauss1 t ∂volume) := integral_neg _
  linarith

private lemma integral_mul_stdGauss1_shift (a : ℝ) :
    ∫ t : ℝ, t * stdGauss1 (t - a) ∂volume = a := by
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure ℝ)) (fun u : ℝ => (u + a) * stdGauss1 u) (-a)
  have heq : (fun t : ℝ => t * stdGauss1 (t - a)) =
      fun t : ℝ => (t + (-a) + a) * stdGauss1 (t + (-a)) := by
    funext t; simp [sub_eq_add_neg]
  rw [heq, hshift]
  have h1 : Integrable (fun u : ℝ => u * stdGauss1 u) volume :=
    integrable_abs_mul_stdGauss1.mono'
      (continuous_id.mul stdGauss1_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos u)])
  have h2 : Integrable (fun u : ℝ => a * stdGauss1 u) volume :=
    integrable_stdGauss1.const_mul a
  calc ∫ u : ℝ, (u + a) * stdGauss1 u ∂volume
      = ∫ u : ℝ, (u * stdGauss1 u + a * stdGauss1 u) ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
    _ = (∫ u : ℝ, u * stdGauss1 u ∂volume) + ∫ u : ℝ, a * stdGauss1 u ∂volume :=
        integral_add h1 h2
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
  have hfac : ∀ t : ℝ,
      stdGauss1 (y - t) * stdGauss1 (t - k) =
        ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - k) ^ 2 / 4)) *
          gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => t - (y + k) / 2)) := by
    intro t
    unfold stdGauss1
    rw [gauss1D_eq (1 / 2) (by norm_num)]
    have hsqrt : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
    have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) =
        Real.sqrt 2 * (2 * Real.pi) ^ ((1 : ℝ) / 2) := by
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
          -((y - k) ^ 2 / 4) + -((t - (y + k) / 2) ^ 2 / (2 * (1 / 2 : ℝ))) := by ring
    calc ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - t) ^ 2 / 2)) *
          (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((t - k) ^ 2 / 2)))
        = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) *
            Real.exp (-((y - t) ^ 2 / 2) + -((t - k) ^ 2 / 2)) := by
          rw [Real.exp_add]; ring
      _ = ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
            ((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (1 / 2 : ℝ))⁻¹ *
            (Real.exp (-((y - k) ^ 2 / 4)) *
              Real.exp (-((t - (y + k) / 2) ^ 2 / (2 * (1 / 2 : ℝ))))) := by
          rw [hnorm, hexp, Real.exp_add]
      _ = ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((y - k) ^ 2 / 4)) *
            (((2 * Real.pi) ^ ((1 : ℝ) / 2) * Real.sqrt (1 / 2 : ℝ))⁻¹ *
              Real.exp (-((t - (y + k) / 2) ^ 2 / (2 * (1 / 2 : ℝ))))) := by ring
  simp_rw [hfac, integral_const_mul]
  have h1 : ∫ t : ℝ, gauss1D (1 / 2) (by norm_num)
      (WithLp.toLp 2 (fun _ => t - (y + k) / 2)) ∂volume = 1 := by
    have hshift := MeasureTheory.integral_add_right_eq_self
      (μ := (volume : Measure ℝ))
      (fun u : ℝ => gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => u))) (-((y + k) / 2))
    simp only [sub_eq_add_neg] at hshift ⊢
    rw [hshift]
    have heq : gauss1D (1 / 2) (by norm_num) =
        fun x => (fun u : ℝ => gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => u)))
          (equivFin1Real x) := by
      funext x; dsimp only; rw [equivFin1Real_symm_eq]
    rw [← (measurePreserving_equivFin1Real.integral_comp' (g := fun u : ℝ =>
      gauss1D (1 / 2) (by norm_num) (WithLp.toLp 2 (fun _ => u)))), ← heq]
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
  have h := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ))
    |>.integrableOn_comp_preimage (s := Set.Ioi (1 + a))
      (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding (f := fun u : ℝ => u ^ p)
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
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * (1 + u) ^ (-3 : ℝ))
        ((3 / 2 : ℝ) * (1 + t) ^ (-4 : ℝ)) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.out]
    have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun u : ℝ => (1 + u) ^ (-3 : ℝ))
        ((-3 : ℝ) * (1 + t) ^ ((-3 : ℝ) - 1)) t := by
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
    exact IntegrableOn.congr_fun hbase (fun t ht => by
      unfold polyTail1
      rw [abs_of_nonneg (le_of_lt ht.out)]
      norm_cast) measurableSet_Ioi
  have hneg : IntegrableOn polyTail1 (Set.Iio 0) volume := by
    have h := (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integrableOn_comp_preimage
      (s := Set.Ioi (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding (f := polyTail1)
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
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
    have h := (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding polyTail1 (Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
    rw [hpre] at h
    calc ∫ t in Set.Iio (0 : ℝ), polyTail1 t ∂volume
        = ∫ t in Set.Iio (0 : ℝ), polyTail1 (-t) ∂volume :=
          setIntegral_congr_fun measurableSet_Iio fun t _ => (polyTail1_even t).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), polyTail1 t ∂volume := h
      _ = 1 / 2 := hpos
  have h1 : ∫ t : ℝ, polyTail1 t ∂volume =
      (∫ t in Set.Iic (0 : ℝ), polyTail1 t ∂volume) +
        ∫ t in Set.Ioi (0 : ℝ), polyTail1 t ∂volume := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_polyTail1.integrableOn integrable_polyTail1.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  rw [h1, MeasureTheory.integral_Iic_eq_integral_Iio, hneg, hpos]
  norm_num

private lemma integrable_sq_mul_polyTail1 :
    Integrable (fun t : ℝ => t ^ 2 * polyTail1 t) volume := by
  have hpos : IntegrableOn (fun t : ℝ => t ^ 2 * polyTail1 t) (Set.Ioi 0) volume := by
    refine ((integrableOn_one_add_rpow_Ioi 0 (-2) le_rfl (by norm_num)).const_mul (3 / 2 : ℝ)).mono'
      ((continuous_pow 2).mul polyTail1_continuous).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (polyTail1_pos t).le)]
    unfold polyTail1
    rw [abs_of_nonneg (le_of_lt ht.out)]
    have h1t : 0 < 1 + t := by linarith [ht.out]
    have hsq_le : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith [ht.out]
    have hpow : (1 + t) ^ 2 * (1 + t) ^ (-4 : ℤ) = (1 + t) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        ← zpow_natCast (1 + t) 2, ← zpow_add₀ h1t.ne']
      norm_num
    calc t ^ 2 * ((3 / 2 : ℝ) * (1 + t) ^ (-4 : ℤ))
        ≤ (1 + t) ^ 2 * ((3 / 2 : ℝ) * (1 + t) ^ (-4 : ℤ)) :=
          mul_le_mul_of_nonneg_right hsq_le (mul_nonneg (by norm_num) (zpow_pos h1t _).le)
      _ = (3 / 2 : ℝ) * ((1 + t) ^ 2 * (1 + t) ^ (-4 : ℤ)) := by ring
      _ = (3 / 2 : ℝ) * (1 + t) ^ (-2 : ℝ) := by rw [hpow]
  have hneg : IntegrableOn (fun t : ℝ => t ^ 2 * polyTail1 t) (Set.Iio 0) volume := by
    have h := (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integrableOn_comp_preimage
      (s := Set.Ioi (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun t : ℝ => t ^ 2 * polyTail1 t)
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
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

private lemma not_injective_projMatrixA : ¬ Function.Injective projMatrixA.mulVec := by
  intro hinj
  have heq : projMatrixA.mulVec (fun j : Fin 2 => if j = 1 then (1 : ℝ) else 0) =
      projMatrixA.mulVec 0 := by
    rw [projMatrixA_mulVec, projMatrixA_mulVec]; ext i; simp
  have h1 := congr_fun (hinj heq) 1
  simp at h1

private lemma noiseDens_projMatrixA (y : EuclideanSpace ℝ (Fin 1))
    (h : EuclideanSpace ℝ (Fin 2)) :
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
  have heq : (fun h : EuclideanSpace ℝ (Fin 2) => u (h 0) * v (h 1)) =
      fun h => (fun p : ℝ × ℝ => u p.1 * v p.2) (equivFin2Prod h) := by
    funext h; simp [equivFin2Prod]
  rw [heq, measurePreserving_equivFin2Prod.integral_comp' (g := fun p : ℝ × ℝ => u p.1 * v p.2),
    integral_prod _ (hu.mul_prod hv)]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

private lemma integrable_fin2_mul {u v : ℝ → ℝ} (hu : Integrable u volume)
    (hv : Integrable v volume) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 2) => u (h 0) * v (h 1)) volume := by
  have h := (measurePreserving_equivFin2Prod.integrable_comp_emb
    equivFin2Prod.measurableEmbedding).mpr (hu.mul_prod hv)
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
  rw [integral_fin2_mul integrable_polyTail1 integrable_stdGauss1,
    integral_polyTail1, integral_stdGauss1, mul_one]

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
  refine ((integrable_of_isPdf isPdf_kerLimitPrior).add integrable_sq_kerLimitPrior).mono'
    (continuous_norm.mul kerLimitPrior_continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun h => ?_)
  have hnn : 0 ≤ kerLimitPrior h := isPdf_kerLimitPrior.1 h
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) hnn), Pi.add_apply]
  have hle : ‖h‖ ≤ 1 + ‖h‖ ^ 2 := by nlinarith [sq_nonneg (‖h‖ - 1)]
  calc ‖h‖ * kerLimitPrior h ≤ (1 + ‖h‖ ^ 2) * kerLimitPrior h :=
        mul_le_mul_of_nonneg_right hle hnn
    _ = kerLimitPrior h + ‖h‖ ^ 2 * kerLimitPrior h := by ring

/-- Observation PDF of `kerLimitPrior`: `p(y) = ∫ stdGauss1(y₀ - t) * polyTail1(t) dt`. -/
private lemma fyPDFR_kerLimitPrior (y : EuclideanSpace ℝ (Fin 1)) :
    fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior y =
      ∫ t : ℝ, stdGauss1 (y 0 - t) * polyTail1 t ∂volume := by
  unfold fyPDFR kerLimitPrior
  have hrew : (fun h : EuclideanSpace ℝ (Fin 2) =>
      noiseDensR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA y h *
        (polyTail1 (h 0) * stdGauss1 (h 1))) =
      fun h => (stdGauss1 (y 0 - h 0) * polyTail1 (h 0)) * stdGauss1 (h 1) := by
    funext h; rw [noiseDens_projMatrixA]; ring
  rw [hrew]
  have hu : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t) volume := by
    refine (integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
      ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
        polyTail1_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
    exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le
  rw [integral_fin2_mul hu integrable_stdGauss1, integral_stdGauss1, mul_one]

private lemma continuous_fyPDFR_kerLimitPrior :
    Continuous (fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
      projMatrixA kerLimitPrior) := by
  have heq : fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
      projMatrixA kerLimitPrior =
      fun y => ∫ t : ℝ, stdGauss1 (y 0 - t) * polyTail1 t ∂volume :=
    funext fyPDFR_kerLimitPrior
  rw [heq]
  exact continuous_of_dominated
    (bound := fun t => ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * polyTail1 t)
    (fun y => ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
      polyTail1_continuous).aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
      exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le)
    (integrable_polyTail1.const_mul _)
    (Filter.Eventually.of_forall fun t =>
      (stdGauss1_continuous.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const)).mul continuous_const)

private lemma fyPDFR_kerLimitPrior_pos (y : EuclideanSpace ℝ (Fin 1)) :
    0 < fyPDFR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA kerLimitPrior y := by
  rw [fyPDFR_kerLimitPrior]
  have hint : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t) volume := by
    refine (integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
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
  have hint_vec : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
      ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) • h) volume := by
    have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin 2) =>
        ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) • h) := by
      have hcn : Continuous (fun h : EuclideanSpace ℝ (Fin 2) =>
          noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) := by
        have : (fun h : EuclideanSpace ℝ (Fin 2) =>
            noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) =
            fun h => stdGauss1 (y 0 - h 0) := funext fun h => noiseDens_projMatrixA y h
        rw [this]
        exact stdGauss1_continuous.comp
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
      exact ((hcn.mul kerLimitPrior_continuous).div_const p).smul continuous_id
    refine (integrable_norm_kerLimitPrior.const_mul
      ((((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) / p)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => ?_)
    rw [noiseDens_projMatrixA, norm_smul, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (stdGauss1_pos _).le (isPdf_kerLimitPrior.1 h)) hp_pos.le)]
    calc stdGauss1 (y 0 - h 0) * kerLimitPrior h / p * ‖h‖
        ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * kerLimitPrior h / p * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
          apply div_le_div_of_nonneg_right _ hp_pos.le
          exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (isPdf_kerLimitPrior.1 h)
      _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ / p) * (‖h‖ * kerLimitPrior h) := by ring
  have hproj :
      (∫ h : EuclideanSpace ℝ (Fin 2),
        ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) • h ∂volume) 1 =
      ∫ h : EuclideanSpace ℝ (Fin 2),
        ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) * h 1 ∂volume := by
    have hclm := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hint_vec
    exact hclm.symm
  rw [hproj]
  have hrew : (fun h : EuclideanSpace ℝ (Fin 2) =>
      ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerLimitPrior h) / p) * h 1) =
      fun h => (stdGauss1 (y 0 - h 0) * polyTail1 (h 0) / p) * (h 1 * stdGauss1 (h 1)) := by
    funext h; rw [noiseDens_projMatrixA]; unfold kerLimitPrior; ring
  rw [hrew]
  have hu : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t / p) volume := by
    refine ((integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).div_const p).mono'
      (((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
        polyTail1_continuous).div_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le) hp_pos.le)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le) hp_pos.le
  have hv : Integrable (fun s : ℝ => s * stdGauss1 s) volume :=
    integrable_abs_mul_stdGauss1.mono'
      (continuous_id.mul stdGauss1_continuous).aestronglyMeasurable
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
    refine (integrable_polyTail1.const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
      ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
        polyTail1_continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)]
    exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (polyTail1_pos _).le
  have hsub : ∫ t in Set.Icc (y 0 - 1) (y 0 + 1), stdGauss1 (y 0 - t) * polyTail1 t ∂volume ≤
      ∫ t : ℝ, stdGauss1 (y 0 - t) * polyTail1 t ∂volume :=
    setIntegral_le_integral hint_full
      (Filter.Eventually.of_forall fun t => mul_nonneg (stdGauss1_pos _).le (polyTail1_pos _).le)
  refine le_trans ?_ hsub
  have hpt : ∀ t ∈ Set.Icc (y 0 - 1) (y 0 + 1),
      (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-4 : ℤ) * stdGauss1 (y 0 - t) ≤
        stdGauss1 (y 0 - t) * polyTail1 t := by
    intro t ht
    have h1 : 1 + |t| ≤ (k : ℝ) + 3 := by
      have habs : |t| ≤ (k : ℝ) + 2 :=
        abs_le.mpr ⟨by linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) k],
          by linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) k]⟩
      linarith
    have hpow : ((k : ℝ) + 3) ^ (-4 : ℤ) ≤ (1 + |t|) ^ (-4 : ℤ) := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, _root_.zpow_neg,
        zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos (by linarith [abs_nonneg t]) 4)
        (pow_le_pow_left₀ (by linarith [abs_nonneg t]) h1 4)
    unfold polyTail1
    rw [mul_comm (stdGauss1 (y 0 - t))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) (stdGauss1_pos _).le
  have hmono :
      ∫ t in Set.Icc (y 0 - 1) (y 0 + 1),
        (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-4 : ℤ) * stdGauss1 (y 0 - t) ∂volume ≤
      ∫ t in Set.Icc (y 0 - 1) (y 0 + 1),
        stdGauss1 (y 0 - t) * polyTail1 t ∂volume :=
    setIntegral_mono_on
      (((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).const_mul _).integrableOn_Icc)
      hint_full.integrableOn measurableSet_Icc hpt
  refine le_trans ?_ hmono
  rw [integral_const_mul]
  have hch : ∫ t in Set.Icc (y 0 - 1) (y 0 + 1), stdGauss1 (y 0 - t) ∂volume =
      ∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : y 0 - 1 ≤ y 0 + 1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcomp := intervalIntegral.integral_comp_sub_left stdGauss1 (y 0)
      (a := y 0 - 1) (b := y 0 + 1)
    rw [show y 0 - (y 0 + 1) = -1 by ring, show y 0 - (y 0 - 1) = 1 by ring] at hcomp
    exact hcomp
  rw [hch]
  linarith [show (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-4 : ℤ) *
      ∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume =
    (3 / 2 : ℝ) * (∫ z in Set.Icc (-1 : ℝ) 1, stdGauss1 z ∂volume) *
      ((k : ℝ) + 3) ^ (-4 : ℤ) by ring]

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
  have h3 : (fun k : ℕ => (1 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ (-3 : ℤ)) =
      (fun k : ℕ => (1 / 2 : ℝ) * (1 + (k : ℝ) / 2) ^ (-3 : ℝ)) := by
    funext k; congr 1; norm_cast
  rw [h3]
  simpa using h2.const_mul (1 / 2 : ℝ)

private noncomputable def kerEps (k : ℕ) : ℝ := Real.exp (-((k : ℝ) ^ 2 / 16))

private lemma kerEps_pos (k : ℕ) : 0 < kerEps k := Real.exp_pos _

private lemma tendsto_pow_mul_exp_neg_div16 (d : ℕ) :
    Tendsto (fun x : ℝ => x ^ d * Real.exp (-(x / 16))) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have hcomp := h.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 16))
  have hrew : (fun x : ℝ => x ^ d * Real.exp (-(x / 16))) =
      fun x : ℝ => (16 : ℝ) ^ d * ((x / 16) ^ d * Real.exp (-(x / 16))) := by
    funext x
    rw [div_pow]
    field_simp
  rw [hrew]
  simpa using hcomp.const_mul ((16 : ℝ) ^ d)

private lemma kerEps_lt_kerTailMass_eventually :
    ∀ᶠ k : ℕ in atTop, kerEps k < kerTailMass k := by
  have hprod : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) ^ 2 / 16)) * (1 + (k : ℝ) / 2) ^ 3)
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2 / 16)) * (1 + x / 2) ^ 3)
        atTop (𝓝 0) := by
      have hbd : ∀ᶠ x : ℝ in atTop,
          0 ≤ Real.exp (-(x ^ 2 / 16)) * (1 + x / 2) ^ 3 ∧
            Real.exp (-(x ^ 2 / 16)) * (1 + x / 2) ^ 3 ≤ x ^ 3 * Real.exp (-(x / 16)) := by
        filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        refine ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) 3), ?_⟩
        rw [mul_comm (x ^ 3)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
          (pow_le_pow_left₀ (by linarith) (by linarith) 3)
          (pow_nonneg (by linarith) 3) (Real.exp_pos _).le
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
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
    kerTrunc k = fun h => Set.indicator (Set.Iic ((k : ℝ) / 2)) polyTail1 (h 0) * stdGauss1 (h 1) := by
  funext h; unfold kerTrunc kerLimitPrior
  by_cases hh : h 0 ≤ (k : ℝ) / 2
  · rw [ite_eq_left hh, Set.indicator_of_mem (show h 0 ∈ Set.Iic ((k : ℝ) / 2) from hh)]
  · rw [ite_eq_right hh, Set.indicator_of_notMem (show h 0 ∉ Set.Iic ((k : ℝ) / 2) from hh), zero_mul]

private lemma integrable_kerTrunc (k : ℕ) : Integrable (kerTrunc k) volume := by
  rw [kerTrunc_eq_sep]
  exact integrable_fin2_mul (integrable_polyTail1.indicator measurableSet_Iic) integrable_stdGauss1

private lemma integral_kerTrunc (k : ℕ) :
    ∫ h : EuclideanSpace ℝ (Fin 2), kerTrunc k h ∂volume = 1 - kerTailMass k := by
  rw [kerTrunc_eq_sep, integral_fin2_mul (integrable_polyTail1.indicator measurableSet_Iic)
    integrable_stdGauss1, integral_stdGauss1, mul_one, integral_indicator measurableSet_Iic]
  have hsplit := integral_add_compl (s := Set.Iic ((k : ℝ) / 2)) measurableSet_Iic integrable_polyTail1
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
  refine ((integrable_abs_mul_stdGauss1.comp_sub_right a).add
    ((integrable_stdGauss1_sub a).const_mul a)).mono'
    (continuous_abs.mul (stdGauss1_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (stdGauss1_pos _).le), Pi.add_apply]
  have htri : |t| ≤ |t - a| + a := by
    calc |t| = |(t - a) + a| := by ring_nf
      _ ≤ |t - a| + |a| := abs_add_le _ _
      _ = |t - a| + a := by rw [abs_of_nonneg ha]
  calc |t| * stdGauss1 (t - a) ≤ (|t - a| + a) * stdGauss1 (t - a) :=
        mul_le_mul_of_nonneg_right htri (stdGauss1_pos _).le
    _ = |t - a| * stdGauss1 (t - a) + a * stdGauss1 (t - a) := by ring

private lemma norm_fin2_le_sum_abs (h : EuclideanSpace ℝ (Fin 2)) : ‖h‖ ≤ |h 0| + |h 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : (h 0) ^ 2 + (h 1) ^ 2 ≤ (|h 0| + |h 1|) ^ 2 := by
    nlinarith [sq_abs (h 0), sq_abs (h 1), abs_nonneg (h 0), abs_nonneg (h 1)]
  calc Real.sqrt (‖h 0‖ ^ 2 + ‖h 1‖ ^ 2)
      = Real.sqrt ((h 0) ^ 2 + (h 1) ^ 2) := by simp [Real.norm_eq_abs]
    _ ≤ Real.sqrt ((|h 0| + |h 1|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |h 0| + |h 1| := Real.sqrt_sq (by positivity)

private lemma abs_coord_le_norm_fin2 (i : Fin 2) (h : EuclideanSpace ℝ (Fin 2)) :
    |h i| ≤ ‖h‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsq : (h i) ^ 2 ≤ ∑ j : Fin 2, ‖h j‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun j : Fin 2 => ‖h j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using this
  calc |h i| = Real.sqrt ((h i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ j : Fin 2, ‖h j‖ ^ 2) := Real.sqrt_le_sqrt hsq

private lemma integrable_norm_mul_kerBump (k : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ * kerBump k h) volume := by
  have ha1 := integrable_abs_mul_stdGauss1_sub (k : ℝ) (Nat.cast_nonneg k)
  have ha2 := integrable_abs_mul_stdGauss1_sub ((k : ℝ) ^ 5) (by positivity)
  refine ((integrable_fin2_mul ha1 (integrable_stdGauss1_sub ((k : ℝ) ^ 5))).add
    (integrable_fin2_mul (integrable_stdGauss1_sub (k : ℝ)) ha2)).mono'
    (continuous_norm.mul (kerBump_continuous k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (kerBump_nonneg k h)), Pi.add_apply]
  unfold kerBump
  calc ‖h‖ * (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5))
      ≤ (|h 0| + |h 1|) * (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) :=
        mul_le_mul_of_nonneg_right (norm_fin2_le_sum_abs h) (kerBump_nonneg k h)
    _ = |h 0| * stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5) +
          stdGauss1 (h 0 - (k : ℝ)) * (|h 1| * stdGauss1 (h 1 - (k : ℝ) ^ 5)) := by ring

private noncomputable def kerApproxPrior (k : ℕ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if kerEps k < kerTailMass k then
    ((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h
  else
    kerLimitPrior h

private lemma isPdf_kerApproxPrior (k : ℕ) : IsPdf (kerApproxPrior k) := by
  unfold kerApproxPrior; split_ifs with hlt
  · have hr_lt1 : 0 < 1 - kerTailMass k := by linarith [kerTailMass_le_half k]
    have he_lt1 : 0 < 1 - kerEps k := by linarith [kerTailMass_le_half k]
    refine ⟨fun h => add_nonneg
      (mul_nonneg (div_nonneg he_lt1.le hr_lt1.le) (kerTrunc_nonneg k h))
      (mul_nonneg (kerEps_pos k).le (kerBump_nonneg k h)), ?_⟩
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
      ¬ Function.Injective projMatrixA.mulVec ∧
      IsPdf fh ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ * fh h) volume ∧
      Integrable (fun h : EuclideanSpace ℝ (Fin 2) => ‖h‖ ^ 2 * fh h) volume ∧
      (∀ K, IsPdf (fhK K)) ∧
      (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀,
        ∫⁻ h : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume < ENNReal.ofReal ε) ∧
      Tendsto (fun K => ∫⁻ y : EuclideanSpace ℝ (Fin 1),
        ENNReal.ofReal
          ‖cmeR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA (fhK K) y -
            cmeR 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA fh y‖
        ∂(obsLaw 1 2 (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one projMatrixA fh))
        atTop (𝓝 ⊤) := by
  refine ⟨kerLimitPrior, kerApproxPrior, not_injective_projMatrixA, isPdf_kerLimitPrior,
    integrable_norm_kerLimitPrior, integrable_sq_kerLimitPrior, isPdf_kerApproxPrior, ?_, ?_⟩
  · -- Part 1: Weighted `L¹` convergence `hw`.
    have hw_int : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
        (1 + ‖h‖) * kerLimitPrior h) volume :=
      ((integrable_of_isPdf isPdf_kerLimitPrior).add integrable_norm_kerLimitPrior).congr
        (Filter.Eventually.of_forall fun h => by simp [Pi.add_apply]; ring)
    have ht1 : Tendsto (fun k : ℕ =>
        (kerTailMass k / (1 - kerTailMass k)) *
          ∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => kerTailMass k / (1 - kerTailMass k)) atTop (𝓝 0) := by
        simpa [Pi.div_def] using kerTailMass_tendsto_zero.div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub kerTailMass_tendsto_zero) (by norm_num)
      simpa using h1.mul_const _
    have ht2 : Tendsto (fun k : ℕ =>
        ∫ h : EuclideanSpace ℝ (Fin 2),
          (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂volume by simp]
      refine tendsto_integral_of_dominated_convergence
        (fun h => (1 + ‖h‖) * kerLimitPrior h) ?_ hw_int ?_ ?_
      · intro k
        have hms : MeasurableSet {h : EuclideanSpace ℝ (Fin 2) | h 0 ≤ (k : ℝ) / 2} :=
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
            continuous_const).measurableSet
        refine (hw_int.aestronglyMeasurable.indicator hms.compl).congr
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
    have ht3 : Tendsto (fun k : ℕ => kerEps k * (1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun x : ℝ =>
          Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1)) atTop (𝓝 0) := by
        have hbd : ∀ᶠ x : ℝ in atTop,
            0 ≤ Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1) ∧
              Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1) ≤
                (3 + 2 * m1) * (x ^ 5 * Real.exp (-(x / 16))) := by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          have hpoly : 1 + x + x ^ 5 + 2 * m1 ≤ (3 + 2 * m1) * x ^ 5 := by
            have h1 : 1 ≤ x ^ 5 := one_le_pow₀ hx
            have h2 : x ≤ x ^ 5 := le_self_pow₀ hx (by norm_num : 5 ≠ 0)
            nlinarith
          refine ⟨mul_nonneg (Real.exp_pos _).le (by positivity), ?_⟩
          calc Real.exp (-(x ^ 2 / 16)) * (1 + x + x ^ 5 + 2 * m1)
              ≤ Real.exp (-(x / 16)) * ((3 + 2 * m1) * x ^ 5) :=
                mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) hpoly
                  (by positivity) (Real.exp_pos _).le
            _ = (3 + 2 * m1) * (x ^ 5 * Real.exp (-(x / 16))) := by ring
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (tendsto_pow_mul_exp_neg_div16 5).const_mul (3 + 2 * m1))
          (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
      exact hreal.comp tendsto_natCast_atTop_atTop
    have hsum_tend : Tendsto (fun k : ℕ =>
        (kerTailMass k / (1 - kerTailMass k)) *
          (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) +
        (∫ h : EuclideanSpace ℝ (Fin 2),
          (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume) +
        kerEps k * (1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1)) atTop (𝓝 0) := by
      simpa using (ht1.add ht2).add ht3
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (kerEps_lt_kerTailMass_eventually.and (hsum_tend.eventually (gt_mem_nhds hε)))
    refine ⟨K₀, fun k hk => ?_⟩
    obtain ⟨helt, hsum_lt⟩ := hK₀ k hk
    have hr_lt1 : 0 < 1 - kerTailMass k := by linarith [kerTailMass_le_half k]
    have hcoeff_nn : 0 ≤ (1 - kerEps k) / (1 - kerTailMass k) - 1 := by
      rw [show (1 - kerEps k) / (1 - kerTailMass k) - 1 =
          (kerTailMass k - kerEps k) / (1 - kerTailMass k) by field_simp; ring]
      exact div_nonneg (sub_nonneg.mpr helt.le) hr_lt1.le
    have hcoeff_le : (1 - kerEps k) / (1 - kerTailMass k) - 1 ≤
        kerTailMass k / (1 - kerTailMass k) := by
      rw [show (1 - kerEps k) / (1 - kerTailMass k) - 1 =
          (kerTailMass k - kerEps k) / (1 - kerTailMass k) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [kerEps_pos k]) hr_lt1.le
    have hbump_w_int : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
        (1 + ‖h‖) * kerBump k h) volume :=
      ((integrable_kerBump k).add (integrable_norm_mul_kerBump k)).congr
        (Filter.Eventually.of_forall fun h => by simp [Pi.add_apply]; ring)
    have hbump_w_le :
        ∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerBump k h ∂volume ≤
          1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1 := by
      have ha1_int : Integrable (fun t : ℝ => |t - (k : ℝ)| * stdGauss1 (t - (k : ℝ))) volume :=
        integrable_abs_mul_stdGauss1.comp_sub_right (k : ℝ)
      have ha2_int : Integrable (fun s : ℝ => |s - (k : ℝ) ^ 5| * stdGauss1 (s - (k : ℝ) ^ 5)) volume :=
        integrable_abs_mul_stdGauss1.comp_sub_right ((k : ℝ) ^ 5)
      have hdom1 : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
          (1 + (k : ℝ) + (k : ℝ) ^ 5) * kerBump k h) volume :=
        (integrable_kerBump k).const_mul _
      have hdom2 : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
          (|h 0 - (k : ℝ)| * stdGauss1 (h 0 - (k : ℝ))) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) volume :=
        integrable_fin2_mul ha1_int (integrable_stdGauss1_sub ((k : ℝ) ^ 5))
      have hdom3 : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
          stdGauss1 (h 0 - (k : ℝ)) * (|h 1 - (k : ℝ) ^ 5| * stdGauss1 (h 1 - (k : ℝ) ^ 5))) volume :=
        integrable_fin2_mul (integrable_stdGauss1_sub (k : ℝ)) ha2_int
      have hle := integral_mono hbump_w_int (hdom1.add (hdom2.add hdom3)) fun h => by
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
        calc (1 + ‖h‖) * (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5))
            ≤ (1 + (k : ℝ) + (k : ℝ) ^ 5 + |h 0 - (k : ℝ)| + |h 1 - (k : ℝ) ^ 5|) *
                (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) :=
              mul_le_mul_of_nonneg_right (by linarith) (kerBump_nonneg k h)
          _ = (1 + (k : ℝ) + (k : ℝ) ^ 5) *
                (stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5)) +
              (|h 0 - (k : ℝ)| * stdGauss1 (h 0 - (k : ℝ)) * stdGauss1 (h 1 - (k : ℝ) ^ 5) +
                stdGauss1 (h 0 - (k : ℝ)) *
                  (|h 1 - (k : ℝ) ^ 5| * stdGauss1 (h 1 - (k : ℝ) ^ 5))) := by ring
      refine le_trans hle ?_
      dsimp only [Pi.add_apply]
      have hadd1 := integral_add hdom2 hdom3
      have hadd2 := integral_add hdom1 (hdom2.add hdom3)
      dsimp only [Pi.add_apply] at hadd2
      rw [hadd2, hadd1,
        integral_const_mul, integral_kerBump, mul_one,
        integral_fin2_mul ha1_int (integrable_stdGauss1_sub ((k : ℝ) ^ 5)),
        integral_fin2_mul (integrable_stdGauss1_sub (k : ℝ)) ha2_int,
        integral_stdGauss1_sub, integral_stdGauss1_sub, mul_one, one_mul]
      have hs1 : ∫ t : ℝ, |t - (k : ℝ)| * stdGauss1 (t - (k : ℝ)) ∂volume = m1 := by
        simpa [m1, sub_eq_add_neg] using
          MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ => |u| * stdGauss1 u) (-(k : ℝ))
      have hs2 : ∫ s : ℝ, |s - (k : ℝ) ^ 5| * stdGauss1 (s - (k : ℝ) ^ 5) ∂volume = m1 := by
        simpa [m1, sub_eq_add_neg] using
          MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
            (fun u : ℝ => |u| * stdGauss1 u) (-((k : ℝ) ^ 5))
      rw [hs1, hs2]; linarith
    have ht2_int : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
        if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) volume := by
      have hms : MeasurableSet {h : EuclideanSpace ℝ (Fin 2) | h 0 ≤ (k : ℝ) / 2} :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          continuous_const).measurableSet
      have hrew : (fun h : EuclideanSpace ℝ (Fin 2) =>
          if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) =
          Set.indicator {h : EuclideanSpace ℝ (Fin 2) | h 0 ≤ (k : ℝ) / 2}ᶜ
            (fun h => (1 + ‖h‖) * kerLimitPrior h) := by
        funext h; by_cases hh : h 0 ≤ (k : ℝ) / 2 <;> simp [hh]
      rw [hrew]; exact hw_int.indicator hms.compl
    have hpt_bd : ∀ h : EuclideanSpace ℝ (Fin 2),
        (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h| ≤
          (kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h) +
          (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) +
          kerEps k * ((1 + ‖h‖) * kerBump k h) := by
      intro h
      unfold kerApproxPrior; rw [ite_eq_left helt]
      have habs : |kerLimitPrior h - (((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h +
          kerEps k * kerBump k h)| ≤
          (kerTailMass k / (1 - kerTailMass k)) * kerLimitPrior h +
          (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else kerLimitPrior h) +
          kerEps k * kerBump k h := by
        by_cases hh : h 0 ≤ (k : ℝ) / 2
        · simp only [kerTrunc, ite_eq_left hh]
          have hrew : kerLimitPrior h -
              ((1 - kerEps k) / (1 - kerTailMass k) * kerLimitPrior h + kerEps k * kerBump k h) =
              -(((1 - kerEps k) / (1 - kerTailMass k) - 1) * kerLimitPrior h +
                kerEps k * kerBump k h) := by ring
          rw [hrew, abs_neg, abs_of_nonneg (add_nonneg
            (mul_nonneg hcoeff_nn (isPdf_kerLimitPrior.1 h))
            (mul_nonneg (kerEps_pos k).le (kerBump_nonneg k h)))]
          linarith [mul_le_mul_of_nonneg_right hcoeff_le (isPdf_kerLimitPrior.1 h)]
        · simp only [kerTrunc, ite_eq_right hh, mul_zero, zero_add]
          calc |kerLimitPrior h - kerEps k * kerBump k h|
              ≤ |kerLimitPrior h| + |kerEps k * kerBump k h| := abs_sub _ _
            _ = kerLimitPrior h + kerEps k * kerBump k h := by
                rw [abs_of_nonneg (isPdf_kerLimitPrior.1 h),
                  abs_of_nonneg (mul_nonneg (kerEps_pos k).le (kerBump_nonneg k h))]
            _ ≤ (kerTailMass k / (1 - kerTailMass k)) * kerLimitPrior h +
                  kerLimitPrior h + kerEps k * kerBump k h := by
                linarith [mul_nonneg (div_nonneg (kerTailMass_pos k).le hr_lt1.le)
                  (isPdf_kerLimitPrior.1 h)]
      calc (1 + ‖h‖) * |kerLimitPrior h -
              ((1 - kerEps k) / (1 - kerTailMass k) * kerTrunc k h + kerEps k * kerBump k h)|
          ≤ (1 + ‖h‖) * ((kerTailMass k / (1 - kerTailMass k)) * kerLimitPrior h +
              (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else kerLimitPrior h) +
              kerEps k * kerBump k h) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h) +
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) +
            kerEps k * ((1 + ‖h‖) * kerBump k h) := by
          split_ifs <;> ring
    have hdom_int := ((hw_int.const_mul (kerTailMass k / (1 - kerTailMass k))).add ht2_int).add
      (hbump_w_int.const_mul (kerEps k))
    have hdiff_int : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
        (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h|) volume := by
      have hmeas : Measurable (fun h : EuclideanSpace ℝ (Fin 2) =>
          (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h|) := by
        have hmA : Measurable (kerApproxPrior k) := by
          have hdef : kerApproxPrior k = fun h =>
              ((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h := by
            funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
          rw [hdef]
          exact (measurable_const.mul (measurable_kerTrunc k)).add
            (measurable_const.mul (kerBump_continuous k).measurable)
        exact (continuous_const.add continuous_norm).measurable.mul
          (continuous_abs.measurable.comp (kerLimitPrior_continuous.measurable.sub hmA))
      refine hdom_int.mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
          exact hpt_bd h)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))]
    refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
    calc ∫ h : EuclideanSpace ℝ (Fin 2),
            (1 + ‖h‖) * |kerLimitPrior h - kerApproxPrior k h| ∂volume
        ≤ ∫ h : EuclideanSpace ℝ (Fin 2),
            ((kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h) +
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) +
            kerEps k * ((1 + ‖h‖) * kerBump k h)) ∂volume :=
          integral_mono hdiff_int hdom_int hpt_bd
      _ = (kerTailMass k / (1 - kerTailMass k)) *
            (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) +
          (∫ h : EuclideanSpace ℝ (Fin 2),
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume) +
          kerEps k * (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerBump k h ∂volume) := by
          have ha : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
              (kerTailMass k / (1 - kerTailMass k)) * ((1 + ‖h‖) * kerLimitPrior h)) volume :=
            hw_int.const_mul _
          have hc : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
              kerEps k * ((1 + ‖h‖) * kerBump k h)) volume :=
            hbump_w_int.const_mul _
          have hadd1 := integral_add ha ht2_int
          have hadd2 := integral_add (ha.add ht2_int) hc
          dsimp only [Pi.add_apply] at hadd2
          rw [hadd2, hadd1, integral_const_mul, integral_const_mul]
      _ ≤ (kerTailMass k / (1 - kerTailMass k)) *
            (∫ h : EuclideanSpace ℝ (Fin 2), (1 + ‖h‖) * kerLimitPrior h ∂volume) +
          (∫ h : EuclideanSpace ℝ (Fin 2),
            (if h 0 ≤ (k : ℝ) / 2 then (0 : ℝ) else (1 + ‖h‖) * kerLimitPrior h) ∂volume) +
          kerEps k * (1 + (k : ℝ) + (k : ℝ) ^ 5 + 2 * m1) := by
          linarith [mul_le_mul_of_nonneg_left hbump_w_le (kerEps_pos k).le]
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
    have hlow_real : Tendsto (fun k : ℕ => (c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ))
        atTop atTop := by
      have hcomp : Tendsto (fun k : ℕ => (k : ℝ) / 16) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 16)
      refine tendsto_atTop_mono' atTop ?_
        (hcomp.const_mul_atTop (div_pos hc1_pos (by norm_num : (0 : ℝ) < 2)))
      filter_upwards [Filter.eventually_ge_atTop 3] with k hk
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpow : ((k : ℝ) + 3) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
      have hk4_pos : 0 < ((k : ℝ) + 3) ^ 4 := pow_pos (by linarith) 4
      have hrat : (k : ℝ) / 16 ≤ (k : ℝ) ^ 5 / ((k : ℝ) + 3) ^ 4 := by
        rw [div_le_div_iff₀ (by norm_num) hk4_pos]
        calc (k : ℝ) * ((k : ℝ) + 3) ^ 4 ≤ (k : ℝ) * (2 * (k : ℝ)) ^ 4 :=
              mul_le_mul_of_nonneg_left hpow (by linarith)
          _ = (k : ℝ) ^ 5 * 16 := by ring
      calc c1 / 2 * ((k : ℝ) / 16) ≤ c1 / 2 * ((k : ℝ) ^ 5 / ((k : ℝ) + 3) ^ 4) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = c1 / 2 * (k : ℝ) ^ 5 * (((k : ℝ) + 3) ^ 4)⁻¹ := by ring
    have hlow_enn : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ))) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp hlow_real
    have hD_cond : ∀ᶠ k : ℕ in atTop,
        2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) ≤
          kerEps k * ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
      have hlim : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) ^ 2 / 16))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => -((k : ℝ) ^ 2 / 16)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const (by norm_num : (0 : ℝ) < 16))
        exact Real.tendsto_exp_atBot.comp h1
      let thr : ℝ := (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ))⁻¹
      filter_upwards [hlim.eventually (gt_mem_nhds (by dsimp [thr]; positivity : 0 < thr))] with k hk
      unfold kerEps
      have hsplit : Real.exp (-((k : ℝ) ^ 2 / 8)) =
          Real.exp (-((k : ℝ) ^ 2 / 16)) * Real.exp (-((k : ℝ) ^ 2 / 16)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4pi : ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ =
          (Real.sqrt 2)⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring,
          Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow, mul_inv]
      rw [hsplit, h4pi]
      have hpi_pos : 0 < ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ :=
        inv_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
      have hbound : 2 * Real.exp (-((k : ℝ) ^ 2 / 16)) ≤
          (Real.sqrt 2)⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
        have hlt := hk.le; dsimp [thr] at hlt
        have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have he14 : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
        rw [Real.exp_neg (1 / 4 : ℝ)]
        calc 2 * Real.exp (-((k : ℝ) ^ 2 / 16))
            ≤ 2 * (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left hlt (by norm_num)
          _ = (Real.sqrt 2)⁻¹ * (Real.exp (1 / 4 : ℝ))⁻¹ := by field_simp
      calc 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
            (Real.exp (-((k : ℝ) ^ 2 / 16)) * Real.exp (-((k : ℝ) ^ 2 / 16)))
          = (2 * Real.exp (-((k : ℝ) ^ 2 / 16))) *
              (Real.exp (-((k : ℝ) ^ 2 / 16)) * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) := by ring
        _ ≤ ((Real.sqrt 2)⁻¹ * Real.exp (-(1 / 4 : ℝ))) *
              (Real.exp (-((k : ℝ) ^ 2 / 16)) * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) :=
            mul_le_mul_of_nonneg_right hbound (mul_nonneg (Real.exp_pos _).le hpi_pos.le)
        _ = Real.exp (-((k : ℝ) ^ 2 / 16)) *
              ((Real.sqrt 2)⁻¹ * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹) *
              Real.exp (-(1 / 4 : ℝ)) := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_enn tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ => le_top)
    filter_upwards [kerEps_lt_kerTailMass_eventually, hD_cond] with k helt hDk
    have hcoeff_le2 : (1 - kerEps k) / (1 - kerTailMass k) ≤ 2 := by
      have hr_lt : 1 / 2 ≤ 1 - kerTailMass k := by linarith [kerTailMass_le_half k]
      rw [div_le_iff₀ (by linarith)]; linarith [kerEps_pos k]
    have hcme_lower : ∀ y : EuclideanSpace ℝ (Fin 1), (k : ℝ) ≤ y 0 → y 0 ≤ (k : ℝ) + 1 →
        (k : ℝ) ^ 5 / 2 ≤
          ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
            cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ := by
      intro y hy1 hy2
      have hcoord :
          |(cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) 1| ≤
            ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
              cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ := by
        have h0 := cmeR_kerLimitPrior_snd y
        have hle := abs_coord_le_norm_fin2 (1 : Fin 2)
          (cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
            cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y)
        simpa [h0] using hle
      refine le_trans ?_ hcoord
      let cK : ℝ := (1 - kerEps k) / (1 - kerTailMass k)
      have hcK_nn : 0 ≤ cK :=
        div_nonneg (by linarith [kerTailMass_le_half k]) (by linarith [kerTailMass_le_half k])
      let D1 : ℝ := cK * ∫ h : EuclideanSpace ℝ (Fin 2),
        stdGauss1 (y 0 - h 0) * kerTrunc k h ∂volume
      let D2 : ℝ := kerEps k * ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
        Real.exp (-((y 0 - (k : ℝ)) ^ 2 / 4))
      have hD1_int : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
          stdGauss1 (y 0 - h 0) * kerTrunc k h) volume := by
        refine ((integrable_kerTrunc k).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
          (((stdGauss1_continuous.comp
            (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).measurable.mul
            (measurable_kerTrunc k)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun h => by
            rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (kerTrunc_nonneg k h))]
            exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (kerTrunc_nonneg k h))
      have hD2_int : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
          stdGauss1 (y 0 - h 0) * kerBump k h) volume := by
        refine ((integrable_kerBump k).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
          ((stdGauss1_continuous.comp
            (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).mul
            (kerBump_continuous k)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => by
            rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (kerBump_nonneg k h))]
            exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (kerBump_nonneg k h))
      have hD2_val : kerEps k * ∫ h : EuclideanSpace ℝ (Fin 2),
          stdGauss1 (y 0 - h 0) * kerBump k h ∂volume = D2 := by
        have hrew : (fun h : EuclideanSpace ℝ (Fin 2) => stdGauss1 (y 0 - h 0) * kerBump k h) =
            fun h => (stdGauss1 (y 0 - h 0) * stdGauss1 (h 0 - (k : ℝ))) *
              stdGauss1 (h 1 - (k : ℝ) ^ 5) := by
          funext h; unfold kerBump; ring
        have hu_int : Integrable (fun t : ℝ => stdGauss1 (y 0 - t) * stdGauss1 (t - (k : ℝ))) volume :=
          ((integrable_stdGauss1_sub (k : ℝ)).const_mul (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).mono'
            ((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
              (stdGauss1_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (stdGauss1_pos _).le)]
              exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (stdGauss1_pos _).le)
        rw [hrew, integral_fin2_mul hu_int (integrable_stdGauss1_sub _),
          integral_stdGauss1_sub, mul_one, integral_stdGauss1_conv]
        dsimp [D2]; ring
      have hfy_eq : fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y = D1 + D2 := by
        have hdef : kerApproxPrior k = fun h => cK * kerTrunc k h + kerEps k * kerBump k h := by
          funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
        unfold fyPDFR
        rw [hdef]
        simp_rw [noiseDens_projMatrixA]
        rw [show (fun h : EuclideanSpace ℝ (Fin 2) =>
            stdGauss1 (y 0 - h 0) * (cK * kerTrunc k h + kerEps k * kerBump k h)) =
            fun h => cK * (stdGauss1 (y 0 - h 0) * kerTrunc k h) +
              kerEps k * (stdGauss1 (y 0 - h 0) * kerBump k h) by funext h; ring]
        rw [integral_add (hD1_int.const_mul cK) (hD2_int.const_mul (kerEps k)),
          integral_const_mul, integral_const_mul, hD2_val]
      have hD2_pos : 0 < D2 := by
        dsimp [D2]
        exact mul_pos (mul_pos (kerEps_pos k) (by positivity)) (Real.exp_pos _)
      have hD1_nn : 0 ≤ D1 :=
        mul_nonneg hcK_nn (integral_nonneg fun h =>
          mul_nonneg (stdGauss1_pos _).le (kerTrunc_nonneg k h))
      have hD1_le_D2 : D1 ≤ D2 := by
        have hD1_bd : D1 ≤ 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
            Real.exp (-((k : ℝ) ^ 2 / 8)) := by
          have hint_bd : ∫ h : EuclideanSpace ℝ (Fin 2),
              stdGauss1 (y 0 - h 0) * kerTrunc k h ∂volume ≤
              ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) := by
            refine le_trans (integral_mono hD1_int
              ((integrable_kerTrunc k).const_mul
                (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8))))
              fun h => ?_) ?_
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
          calc D1 = cK * ∫ h : EuclideanSpace ℝ (Fin 2),
                  stdGauss1 (y 0 - h 0) * kerTrunc k h ∂volume := rfl
            _ ≤ 2 * (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8))) :=
                mul_le_mul hcoeff_le2 hint_bd
                  (integral_nonneg fun h => mul_nonneg (stdGauss1_pos _).le (kerTrunc_nonneg k h))
                  (by norm_num)
            _ = 2 * ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-((k : ℝ) ^ 2 / 8)) := by ring
        have hD2_lb : kerEps k * ((4 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-(1 / 4 : ℝ)) ≤ D2 := by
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
        have hint_vec : Integrable (fun h : EuclideanSpace ℝ (Fin 2) =>
            ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
              fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) • h) volume := by
          have hmA : Measurable (kerApproxPrior k) := by
            have hdef : kerApproxPrior k = fun h => cK * kerTrunc k h + kerEps k * kerBump k h := by
              funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
            rw [hdef]
            exact (measurable_const.mul (measurable_kerTrunc k)).add
              (measurable_const.mul (kerBump_continuous k).measurable)
          have hmn : Measurable (fun h : EuclideanSpace ℝ (Fin 2) =>
              noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) := by
            have : (fun h : EuclideanSpace ℝ (Fin 2) =>
                noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h) =
                fun h => stdGauss1 (y 0 - h 0) := funext fun h => noiseDens_projMatrixA y h
            rw [this]
            exact (stdGauss1_continuous.comp
              (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)).measurable
          have hdom := ((integrable_norm_kerLimitPrior.const_mul cK).add
            ((integrable_norm_mul_kerBump k).const_mul (kerEps k))).const_mul
            (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ /
              fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y)
          refine hdom.mono' (((hmn.mul hmA).div_const _).smul measurable_id).aestronglyMeasurable
            (Filter.Eventually.of_forall fun h => ?_)
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg
            (mul_nonneg (by rw [noiseDens_projMatrixA]; exact (stdGauss1_pos _).le)
              ((isPdf_kerApproxPrior k).1 h)) hfy_pos.le), noiseDens_projMatrixA, Pi.add_apply]
          have hAle : kerApproxPrior k h ≤ cK * kerLimitPrior h + kerEps k * kerBump k h := by
            have hdef : kerApproxPrior k h = cK * kerTrunc k h + kerEps k * kerBump k h := by
              unfold kerApproxPrior; rw [ite_eq_left helt]
            rw [hdef]
            linarith [mul_le_mul_of_nonneg_left (kerTrunc_le k h) hcK_nn]
          calc stdGauss1 (y 0 - h 0) * kerApproxPrior k h /
                fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y * ‖h‖
              ≤ ((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ *
                  (cK * kerLimitPrior h + kerEps k * kerBump k h) /
                  fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y * ‖h‖ := by
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
                apply div_le_div_of_nonneg_right _ hfy_pos.le
                exact mul_le_mul (stdGauss1_le_peak _) hAle
                  ((isPdf_kerApproxPrior k).1 h) (by positivity)
            _ = (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹ /
                  fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) *
                (cK * (‖h‖ * kerLimitPrior h) + kerEps k * (‖h‖ * kerBump k h)) := by ring
        have hproj :
            (∫ h : EuclideanSpace ℝ (Fin 2),
              ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
                fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) • h ∂volume) 1 =
            ∫ h : EuclideanSpace ℝ (Fin 2),
              ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
                fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y) * h 1 ∂volume :=
          (ContinuousLinearMap.integral_comp_comm
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hint_vec).symm
        rw [hproj, hfy_eq]
        have hrew : (fun h : EuclideanSpace ℝ (Fin 2) =>
            ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA y h * kerApproxPrior k h) /
              (D1 + D2)) * h 1) =
            fun h => (D1 + D2)⁻¹ *
              (cK * ((Set.indicator (Set.Iic ((k : ℝ) / 2))
                  (fun t => stdGauss1 (y 0 - t) * polyTail1 t) (h 0)) * (h 1 * stdGauss1 (h 1))) +
                kerEps k * ((stdGauss1 (y 0 - h 0) * stdGauss1 (h 0 - (k : ℝ))) *
                  (h 1 * stdGauss1 (h 1 - (k : ℝ) ^ 5)))) := by
          funext h; rw [noiseDens_projMatrixA]
          unfold kerApproxPrior; rw [ite_eq_left helt]
          unfold kerTrunc kerLimitPrior kerBump
          by_cases hh : h 0 ≤ (k : ℝ) / 2
          · rw [ite_eq_left hh, Set.indicator_of_mem (show h 0 ∈ Set.Iic ((k : ℝ) / 2) from hh)]; ring
          · rw [ite_eq_right hh, Set.indicator_of_notMem (show h 0 ∉ Set.Iic ((k : ℝ) / 2) from hh)]; ring
        rw [hrew, integral_const_mul]
        have hu1 : Integrable (Set.indicator (Set.Iic ((k : ℝ) / 2))
            (fun t : ℝ => stdGauss1 (y 0 - t) * polyTail1 t)) volume :=
          ((integrable_polyTail1.const_mul
            (((2 * Real.pi) ^ ((1 : ℝ) / 2))⁻¹)).indicator measurableSet_Iic).mono'
            ((((stdGauss1_continuous.comp (continuous_const.sub continuous_id)).mul
              polyTail1_continuous).aestronglyMeasurable).indicator measurableSet_Iic)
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
              (stdGauss1_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_of_nonneg (mul_nonneg (stdGauss1_pos _).le (stdGauss1_pos _).le)]
              exact mul_le_mul_of_nonneg_right (stdGauss1_le_peak _) (stdGauss1_pos _).le)
        have hv2 : Integrable (fun s : ℝ => s * stdGauss1 (s - (k : ℝ) ^ 5)) volume :=
          (integrable_abs_mul_stdGauss1_sub ((k : ℝ) ^ 5) (by positivity)).mono'
            (continuous_id.mul (stdGauss1_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss1_pos _)])
        rw [integral_add ((integrable_fin2_mul hu1 hv1).const_mul cK)
          ((integrable_fin2_mul hu2 hv2).const_mul (kerEps k)),
          integral_const_mul, integral_const_mul,
          integral_fin2_mul hu1 hv1, integral_fin2_mul hu2 hv2,
          integral_mul_stdGauss1_eq_zero, mul_zero, mul_zero, zero_add,
          integral_mul_stdGauss1_shift, integral_stdGauss1_conv]
        dsimp [D2]; ring
      rw [hnum_eq, abs_of_nonneg (div_nonneg (by positivity) (by linarith)),
        div_le_div_iff₀ (by norm_num) (by linarith)]
      have hk5_nn : 0 ≤ (k : ℝ) ^ 5 := by positivity
      nlinarith
    -- Compute the `lintegral` lower bound over `S_k = [k, k+1]` (no integrability required!).
    have hp_meas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y)) volume :=
      (ENNReal.continuous_ofReal.comp continuous_fyPDFR_kerLimitPrior).measurable.aemeasurable
    have hm_cme_meas : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ), IsPdf f → Measurable f →
        Measurable (cmeR 1 2 1 Matrix.PosDef.one projMatrixA f) := by
      intro f _ hfm
      unfold cmeR
      have hfy_m : Measurable (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA f) := by
        unfold fyPDFR
        have hj : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
            noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA p.1 p.2 * f p.2) := by
          simp_rw [noiseDens_projMatrixA]
          exact (stdGauss1_continuous.comp
            (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
              ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd))).measurable.mul
            (hfm.comp measurable_snd)
        exact hj.stronglyMeasurable.integral_prod_right.measurable
      have hj : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) =>
          ((noiseDensR 1 2 1 Matrix.PosDef.one projMatrixA p.1 p.2 * f p.2) /
            fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA f p.1) • p.2) := by
        simp_rw [noiseDens_projMatrixA]
        exact (((stdGauss1_continuous.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_fst).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd))).measurable.mul
          (hfm.comp measurable_snd)).div (hfy_m.comp measurable_fst)).smul measurable_snd
      exact hj.stronglyMeasurable.integral_prod_right.measurable
    have hmA_k : Measurable (kerApproxPrior k) := by
      have hdef : kerApproxPrior k = fun h =>
          ((1 - kerEps k) / (1 - kerTailMass k)) * kerTrunc k h + kerEps k * kerBump k h := by
        funext h; unfold kerApproxPrior; rw [ite_eq_left helt]
      rw [hdef]
      exact (measurable_const.mul (measurable_kerTrunc k)).add
        (measurable_const.mul (kerBump_continuous k).measurable)
    unfold obsLaw
    have hwd := lintegral_withDensity_eq_lintegral_mul₀
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      hp_meas
      (g := fun y : EuclideanSpace ℝ (Fin 1) =>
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
      rw [hpre, measurePreserving_equivFin1Real.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]
      norm_num
    calc ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ))
        = ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)) * volume S_k := by
          rw [hSk_vol, mul_one]
      _ = ∫⁻ _ in S_k,
            ENNReal.ofReal ((c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in S_k,
            ENNReal.ofReal (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y) *
              ENNReal.ofReal
                ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                  cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ ∂volume := by
          refine setLIntegral_mono' hSk_meas fun y hy => ?_
          have hp := fyPDFR_kerLimitPrior_lower k y hy.1 hy.2
          have hc := hcme_lower y hy.1 hy.2
          rw [← ENNReal.ofReal_mul (fyPDFR_kerLimitPrior_pos y).le]
          apply ENNReal.ofReal_le_ofReal
          calc (c1 / 2) * (k : ℝ) ^ 5 * ((k : ℝ) + 3) ^ (-4 : ℤ)
              = (c1 * ((k : ℝ) + 3) ^ (-4 : ℤ)) * ((k : ℝ) ^ 5 / 2) := by ring
            _ ≤ fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y *
                  ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                    cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ :=
                mul_le_mul hp hc (by positivity) (fyPDFR_kerLimitPrior_pos y).le
      _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 1),
            ENNReal.ofReal (fyPDFR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y) *
              ENNReal.ofReal
                ‖cmeR 1 2 1 Matrix.PosDef.one projMatrixA (kerApproxPrior k) y -
                  cmeR 1 2 1 Matrix.PosDef.one projMatrixA kerLimitPrior y‖ ∂volume :=
          setLIntegral_le_lintegral _ _

end KerNonzeroCounterexample
