module

public import Definitions
public import Main
public import WeightedL1ApproxByGMM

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
