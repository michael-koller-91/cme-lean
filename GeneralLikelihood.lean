module

public import Definitions
public import Main

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped Matrix MatrixOrder ENNReal

/-!
# General Likelihood CME Stability & Convergence

This module abstracts the nonlinear additive Gaussian CME theorems of `Main.lean` to an
arbitrary likelihood kernel `p : ℝ^m → ℝ^n → ℝ` satisfying `IsLikelihoodKernel` or
`IsProbLikelihood` (defined in `Definitions.lean`).

Main public results:
- Locally uniform convergence on closed balls (`cme_uniform_balls_Gen`, `cme_uniform_balls_eps_Gen`),
  requiring only `IsLikelihoodKernel`.
- Measure & excess-MSE infrastructure (`isPdf_fyPDFGen`, `isProbabilityMeasure_obsLawGen`,
  `continuous_cmeGen`, `cme_tendsto_pointwise_Gen`, `jointLawGen_map_fst`, `jointLawGen_map_snd`,
  `integrable_norm_sq_cmeGen_obsLaw`, `cme_excess_mse_Gen`).
- Abstract unclipped `L^q` and MSE master theorems (`cme_Lpow_Gen_of_dom`, `cme_mse_Gen_of_dom`)
  parameterized by a uniform dominating function `B_dom`.
- Radially clipped full-vector locally uniform, `L^q`, and MSE convergence
  (`clipped_cme_uniform_balls_Gen`, `clipped_cme_Lpow_Gen`, `clipped_cme_mse_Gen`).
- Concrete instantiations:
  1. General additive non-Gaussian noise `p(y, h) = ρ(y − Φ h)` (`isProbLikelihood_additiveNoise`),
  2. Heteroscedastic Gaussian noise `p(y, h) = N(y − Φ h; 0, S(h))` with `det S(h) ≥ δ > 0`
     (`isProbLikelihood_heteroscedasticGaussian`),
  3. Homoscedastic nonlinear Gaussian noise `noiseDensNL` (`isProbLikelihood_noiseDensNL`).
-/

section Helpers

private theorem tendsto_iSup_ofReal_of_eventually_le_gen {E : Type*} {F : Type*}
    [NormedAddCommGroup F] {s : Set E} (g : ℕ → E → F)
    (h : ∀ ε > 0, ∀ᶠ K in atTop, ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖ ≤ ENNReal.ofReal ε) :
    Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (𝓝 0) := by
  show Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (𝓝 (⊥ : ℝ≥0∞))
  rw [nhds_bot_basis.tendsto_right_iff]
  intro a ha
  by_cases htop : a = ⊤
  · subst htop
    refine Filter.Eventually.mono (h 1 one_pos) fun K hK =>
      Set.mem_Iio.2 (lt_of_le_of_lt hK ENNReal.ofReal_lt_top)
  · have hε : 0 < a.toReal := ENNReal.toReal_pos (ne_of_gt ha) htop
    refine Filter.Eventually.mono (h (a.toReal / 2) (div_pos hε two_pos)) fun K hK =>
      Set.mem_Iio.2
        (lt_of_le_of_lt hK
          ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr (div_lt_self hε one_lt_two)))

private theorem tendsto_iSup_norm_eps_gen {E : Type*} {F : Type*} [NormedAddCommGroup F] {s : Set E}
    (g : ℕ → E → F) (h : Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (𝓝 0)) (ε : ℝ)
    (hε : 0 < ε) : ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y ∈ s, ‖g K y‖ ≤ ε := by
  classical
  have h' : Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (𝓝 (⊥ : ℝ≥0∞)) := h
  rw [nhds_bot_basis.tendsto_right_iff] at h'
  have h1 := h' (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp h1
  refine ⟨K₀, fun K hK y hy => ?_⟩
  have hpt : ENNReal.ofReal ‖g K y‖ ≤ ⨆ y' ∈ s, ENNReal.ofReal ‖g K y'‖ :=
    le_iSup₂_of_le y hy (le_refl _)
  have hlt : ENNReal.ofReal ‖g K y‖ < ENNReal.ofReal ε :=
    lt_of_le_of_lt hpt (Set.mem_Iio.mp (hK₀ K hK))
  exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff').mp hlt).1

private theorem weighted_diff_integrable_gen (n : ℕ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hwK : ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |u h - v h|) ∂volume < ⊤) :
    Integrable (fun h => (1 + ‖h‖) * |u h - v h|) volume := by
  classical
  have huM : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  have hvM : AEStronglyMeasurable v volume := hv.aestronglyMeasurable
  have hgnneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ (1 + ‖h‖) * |u h - v h| := fun h =>
    mul_nonneg (by positivity) (abs_nonneg _)
  have hfm : AEStronglyMeasurable (fun h => (1 + ‖h‖) * |u h - v h|) volume := by
    fun_prop
  have hmemLp : MemLp (fun h => (1 + ‖h‖) * |u h - v h|) 1 volume := by
    rw [memLp_iff, eLpNorm_one_eq_lintegral_enorm hfm]
    have h2 :
      ∫⁻ x, ‖(fun h => (1 + ‖h‖) * |u h - v h|) x‖ₑ ∂volume =
        ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) * |u x - v x|) ∂volume := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact Real.enorm_eq_ofReal (hgnneg x)
    rw [h2]
    exact lt_of_lt_of_le hwK le_top
  exact memLp_one_iff_integrable.mp hmemLp

private theorem eventually_integrable_norm_mul_of_hw_gen {n : ℕ}
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    ∀ᶠ K in atTop, Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fhK K h) volume := by
  obtain ⟨K₀, hK₀⟩ := hw 1 one_pos
  refine Filter.eventually_atTop.mpr ⟨K₀, fun K hK => ?_⟩
  have hdiff_aem :
    AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |fh h - fhK K h|)
      volume := by
    have h1 : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin n) => 1 + ‖h‖) volume :=
      (continuous_const.add continuous_norm).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin n) => |fh h - fhK K h|) volume :=
      ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.sub
          (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable).norm
    exact h1.mul h2
  have hdiff_nonneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ (1 + ‖h‖) * |fh h - fhK K h| := fun h =>
    mul_nonneg (by positivity) (abs_nonneg _)
  have hdiff_int :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |fh h - fhK K h|) volume := by
    refine ⟨hdiff_aem, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hdiff_nonneg)]
    exact lt_trans (hK₀ K hK) ENNReal.ofReal_lt_top
  have hK_aem : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fhK K h) volume :=
    continuous_norm.aestronglyMeasurable.mul (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
  refine Integrable.mono' (hfmom.add hdiff_int) hK_aem (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) ((hfhKpdf K).1 h))]
  have hle1 : fhK K h ≤ fh h + |fh h - fhK K h| := by
    have := neg_abs_le (fh h - fhK K h); linarith
  have hle2 : ‖h‖ * fhK K h ≤ ‖h‖ * fh h + ‖h‖ * |fh h - fhK K h| := by
    calc
      ‖h‖ * fhK K h ≤ ‖h‖ * (fh h + |fh h - fhK K h|) :=
        mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ = ‖h‖ * fh h + ‖h‖ * |fh h - fhK K h| := by ring
  have hle3 : ‖h‖ * |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| :=
    mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
  show ‖h‖ * fhK K h ≤ ‖h‖ * fh h + (1 + ‖h‖) * |fh h - fhK K h|
  linarith

private theorem ballClip_eq_self_gen {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) : ballClip R x = x := by
  simp [ballClip, hx]

private theorem norm_ballClip_le_gen {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) : ‖ballClip R x‖ ≤ R := by
  unfold ballClip
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

private theorem norm_ballClip_sub_le_gen {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ ≤ R) :
    ‖ballClip R x - y‖ ≤ ‖x - y‖ := by
  unfold ballClip
  split_ifs with hx
  · exact le_rfl
  · have hlt : R < ‖x‖ := lt_of_not_ge hx
    have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR hlt
    set t : ℝ := R / ‖x‖
    have ht_nn : 0 ≤ t := div_nonneg hR hpos.le
    have ht_lt : t < 1 := (div_lt_one hpos).mpr hlt
    have hsq : ‖t • x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_nn,
        real_inner_smul_left]
      have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hxy : inner ℝ x y ≤ ‖x‖ * R := hcs.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
      have ht_eq : t * ‖x‖ = R := div_mul_cancel₀ R hpos.ne'
      have hdiff : 0 ≤ (1 - t) * ((1 + t) * ‖x‖ ^ 2 - 2 * inner ℝ x y) := by
        refine mul_nonneg (by linarith) ?_
        have h1 : (1 + t) * ‖x‖ ^ 2 = ‖x‖ ^ 2 + R * ‖x‖ := by
          calc
            (1 + t) * ‖x‖ ^ 2 = ‖x‖ ^ 2 + (t * ‖x‖) * ‖x‖ := by ring
            _ = ‖x‖ ^ 2 + R * ‖x‖ := by rw [ht_eq]
        nlinarith
      nlinarith
    nlinarith [norm_nonneg (t • x - y), norm_nonneg (x - y)]

private theorem continuous_ballClip_gen {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Continuous (ballClip (n := n) R) := by
  by_cases hR0 : R = 0
  · subst hR0
    have hzero : ballClip (n := n) 0 = fun _ => 0 := by
      funext x; unfold ballClip; split_ifs with hx
      · exact norm_le_zero_iff.mp hx
      · simp
    rw [hzero]; exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ < R
    · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < R} :=
        isOpen_lt continuous_norm continuous_const
      refine continuousAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact ballClip_eq_self_gen (le_of_lt hz)
    · have hne : x ≠ 0 := by
        intro h0; subst h0; simp at hx
        exact hR0 (le_antisymm hx hR)
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | z ≠ 0} := isOpen_ne
      have hcont_at : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) => min 1 (R / ‖z‖) • z) x :=
        ((continuousAt_const.min
              (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hne))).smul
          continuousAt_id)
      refine hcont_at.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hne] with z hz
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      unfold ballClip
      split_ifs with hle
      · have h1 : 1 ≤ R / ‖z‖ := (one_le_div hz_pos).mpr hle
        simp [min_eq_left h1]
      · have h1 : R / ‖z‖ ≤ 1 := (div_le_one hz_pos).mpr (le_of_not_ge hle)
        simp [min_eq_right h1]

private theorem integrable_norm_pow_of_support_in_ball_gen {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0) (q : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * f h) volume := by
  have hint := integrable_of_isPdf hf
  refine
    (hint.const_mul (R ^ q)).mono'
      ((continuous_norm.pow q).aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg h) q) (hf.1 h))]
  by_cases hh : ‖h‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg h) hh q) (hf.1 h)
  · rw [hsupp h (lt_of_not_ge hh), mul_zero, mul_zero]

end Helpers

/-! ## Core Regularity & Locally Uniform Convergence (`IsLikelihoodKernel`) -/

section GeneralKernel

private theorem measurable_likelihood_h {m n : ℕ}
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsLikelihoodKernel m n p) (y : EuclideanSpace ℝ (Fin m)) :
    Measurable (fun h : EuclideanSpace ℝ (Fin n) => p y h) :=
  hp.measurable.comp (measurable_id.prodMk measurable_const)

private theorem measurable_likelihood_y {m n : ℕ}
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsLikelihoodKernel m n p) (h : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin m) => p y h) :=
  (hp.continuous_y h).measurable

private theorem measurable_likelihood_swap {m n : ℕ}
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsLikelihoodKernel m n p) :
    Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => p q.1 q.2) :=
  hp.measurable.comp measurable_swap

private theorem integrable_likelihood_mul_pdf {m n : ℕ}
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsLikelihoodKernel m n p) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => p y h * f h) volume := by
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hprodM : AEStronglyMeasurable (fun h => p y h * f h) volume :=
    ((measurable_likelihood_h hp y).aemeasurable.mul
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' ((integrable_of_isPdf hf).smul c₀) hprodM
    (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.pos y h).le (hf.1 h))]
  exact mul_le_mul_of_nonneg_right (hp_le y h) (hf.1 h)

/-- Strict positivity of the general marginal observation density `fyPDFGen`. -/
public theorem fy_pos_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) : 0 < fyPDFGen m n p f y := by
  classical
  have hposintegrand : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ p y h * f h :=
    fun h => mul_nonneg (hp.pos y h).le (hf.1 h)
  have hinteg := integrable_likelihood_mul_pdf hp f hf y
  have hnonneg : 0 ≤ fyPDFGen m n p f y := integral_nonneg hposintegrand
  by_contra hcon
  have hzero : fyPDFGen m n p f y = 0 := le_antisymm (le_of_not_gt hcon) hnonneg
  have haezero : (fun h => p y h * f h) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hposintegrand) hinteg).mp hzero
  have hfeq : f =ᵐ[volume] 0 := by
    filter_upwards [haezero] with h hval
    rcases mul_eq_zero.mp hval with h0' | h0'
    · exact absurd h0' (hp.pos y h).ne'
    · exact h0'
  have hintf : ∫ x, f x ∂volume = 0 := by
    rw [integral_congr_ae hfeq]; simp
  rw [hf.2] at hintf
  exact one_ne_zero hintf

/-- Continuity of the general marginal observation density `fyPDFGen`. -/
public theorem fy_cont_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    Continuous (fyPDFGen m n p f) := by
  classical
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hFm : ∀ y : EuclideanSpace ℝ (Fin m),
      AEStronglyMeasurable (fun h => p y h * f h) volume := fun y =>
    ((measurable_likelihood_h hp y).aemeasurable.mul
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hbnd : ∀ (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
      ‖p y h * f h‖ ≤ c₀ * f h := by
    intro y h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.pos y h).le (hf.1 h))]
    exact mul_le_mul_of_nonneg_right (hp_le y h) (hf.1 h)
  have hbint : Integrable (fun h => c₀ * f h) volume := (integrable_of_isPdf hf).smul c₀
  have hcont : ∀ h : EuclideanSpace ℝ (Fin n), Continuous (fun y => p y h * f h) :=
    fun h => (hp.continuous_y h).mul continuous_const
  unfold fyPDFGen
  refine continuous_iff_continuousAt.mpr fun y => ?_
  exact continuousAt_of_dominated (x₀ := y) (bound := fun h => c₀ * f h)
    (Filter.Eventually.of_forall hFm)
    (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) hbint
    (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)

/-- Positive lower bound on `fyPDFGen` on every closed ball in `ℝ^m`. -/
private theorem fy_min_pos_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (r : ℝ) (hr : 0 < r) :
    ∃ mm : ℝ, 0 < mm ∧ ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ r → mm ≤ fyPDFGen m n p f y := by
  classical
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :=
    ProperSpace.isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y₀, _, hy₀min⟩ := hcomp.exists_isMinOn hne (fy_cont_Gen m n p hp f hf).continuousOn
  refine ⟨fyPDFGen m n p f y₀, fy_pos_Gen m n p hp f hf y₀, fun y hy => ?_⟩
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]; exact hy
  exact isMinOn_iff.mp hy₀min y hmem

/-- Uniform convergence of `fyPDFGen` over all of `ℝ^m` under weighted `L¹` prior convergence. -/
private theorem uniform_convergence_fyGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hp_le : ∀ y h, p y h ≤ c₀)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ,
      ∀ K ≥ K₀,
        ∀ y : EuclideanSpace ℝ (Fin m),
          |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| ≤ c₀ * ε := by
  classical
  obtain ⟨K₀, hK₀⟩ := hw ε hε
  refine ⟨K₀, fun K hK y => ?_⟩
  have hwK := hK₀ K hK
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun h => (1 + ‖h‖) * |fh h - fhK K h|
  have hfhm : AEStronglyMeasurable fh volume := (integrable_of_isPdf hfhpdf).aestronglyMeasurable
  have hfhKm : AEStronglyMeasurable (fhK K) volume :=
    (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
  have hgnneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ g h :=
    fun h => mul_nonneg (by positivity) (abs_nonneg _)
  have hfm : AEStronglyMeasurable g volume := by
    show AEStronglyMeasurable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume; fun_prop
  have hintW : Integrable g volume :=
    weighted_diff_integrable_gen n fh (fhK K) (integrable_of_isPdf hfhpdf)
      (integrable_of_isPdf (hfhKpdf K)) (lt_of_lt_of_le hwK le_top)
  have hintAbs : Integrable (fun h => |fh h - fhK K h|) volume := by
    have hsum : Integrable (fun h => fh h + (fhK K) h) volume :=
      (integrable_of_isPdf hfhpdf).add (integrable_of_isPdf (hfhKpdf K))
    have habsM : AEStronglyMeasurable (fun h => |fh h - fhK K h|) volume := by fun_prop
    refine Integrable.mono' hsum habsM (Filter.Eventually.of_forall fun h => ?_)
    show ‖|fh h - fhK K h|‖ ≤ fh h + (fhK K) h
    rw [Real.norm_eq_abs, abs_le]
    have hFK : (0 : ℝ) ≤ fh h := hfhpdf.1 h
    have hF : (0 : ℝ) ≤ (fhK K) h := (hfhKpdf K).1 h
    have habsnn : (0 : ℝ) ≤ |fh h - fhK K h| := abs_nonneg _
    have htri : |fh h - fhK K h| ≤ fh h + (fhK K) h := by
      have h2' := abs_sub (fh h) (fhK K h)
      rwa [abs_of_nonneg hFK, abs_of_nonneg hF] at h2'
    exact ⟨by linarith, by linarith⟩
  have hIfh := integrable_likelihood_mul_pdf hp fh hfhpdf y
  have hIfhK := integrable_likelihood_mul_pdf hp (fhK K) (hfhKpdf K) y
  have hstep1 :
    |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| ≤
      ∫ h : EuclideanSpace ℝ (Fin n), p y h * |fh h - fhK K h| ∂volume := by
    simp only [fyPDFGen]
    rw [← integral_sub hIfh hIfhK]
    refine le_trans (abs_integral_le_integral_abs (μ := volume) (f := fun h =>
      p y h * fh h - p y h * (fhK K) h)) ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)]
    show |p y h * fh h - p y h * (fhK K) h| = p y h * |fh h - fhK K h|
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp.pos y h).le]
  have hstep2 :
    ∫ h : EuclideanSpace ℝ (Fin n), p y h * |fh h - fhK K h| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), c₀ * |fh h - fhK K h| ∂volume :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun h => mul_nonneg (hp.pos y h).le (abs_nonneg _))
      (hintAbs.smul c₀)
      (Filter.Eventually.of_forall fun h => mul_le_mul_of_nonneg_right (hp_le y h) (abs_nonneg _))
  have hstep3 :
    ∫ h : EuclideanSpace ℝ (Fin n), |fh h - fhK K h| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), g h ∂volume := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => abs_nonneg _) hintW
      (Filter.Eventually.of_forall fun h => ?_)
    have h1le : (1 : ℝ) ≤ 1 + ‖h‖ := by linarith [norm_nonneg h]
    calc
      |fh h - fhK K h| = |fh h - fhK K h| * 1 := by ring
      _ ≤ |fh h - fhK K h| * (1 + ‖h‖) := mul_le_mul_of_nonneg_left h1le (abs_nonneg _)
      _ = (1 + ‖h‖) * |fh h - fhK K h| := by ring
  have hwK' : ∫ h : EuclideanSpace ℝ (Fin n), g h ∂volume ≤ ε := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgnneg) hfm]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hwK.le
  refine le_trans hstep1 (le_trans hstep2 ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_trans hstep3 hwK') hc₀.le

private theorem posterior_norm_le_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (c₀ : ℝ) (hp_le : ∀ y h, p y h ≤ c₀)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ‖(p y h * f h) • h‖ ≤ c₀ * (‖h‖ * f h) := by
  calc
    ‖(p y h * f h) • h‖ = ‖h‖ * (p y h * f h) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hp.pos y h).le, abs_of_nonneg (hf.1 h)]; ring
    _ ≤ ‖h‖ * (c₀ * f h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp_le y h) (hf.1 h)) (norm_nonneg _)
    _ = c₀ * (‖h‖ * f h) := by ring

private theorem posterior_integrable_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin m))
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Integrable (fun h => (p y h * f h) • h) volume := by
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hfm : AEStronglyMeasurable (fun h => (p y h * f h) • h) volume :=
    (((measurable_likelihood_h hp y).aemeasurable.mul
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).smul
      measurable_id.aemeasurable).aestronglyMeasurable
  exact Integrable.mono' (hfmom.smul c₀) hfm
    (Filter.Eventually.of_forall fun h => posterior_norm_le_Gen m n p hp c₀ hp_le f hf y h)

private theorem posterior_moment_bound_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (c₀ : ℝ) (hp_le : ∀ y h, p y h ≤ c₀)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin m))
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    ‖∫ h : EuclideanSpace ℝ (Fin n), (p y h * f h) • h ∂volume‖ ≤
      c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume := by
  have hmono :
    ∫ h : EuclideanSpace ℝ (Fin n), ‖(p y h * f h) • h‖ ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), c₀ * (‖h‖ * f h) ∂volume :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hfmom.smul c₀)
      (Filter.Eventually.of_forall fun h => posterior_norm_le_Gen m n p hp c₀ hp_le f hf y h)
  refine le_trans (norm_integral_le_integral_norm _) ?_
  rw [← integral_const_mul]
  exact hmono

private theorem posterior_diff_integrable_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK) (y : EuclideanSpace ℝ (Fin m))
    (hintW : Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |f h - fK h|) volume) :
    Integrable (fun h => (p y h * (fK h - f h)) • h) volume := by
  obtain ⟨c₀, hc₀, hp_le⟩ := hp.bounded
  have hndM : AEMeasurable (fun h => p y h) volume := (measurable_likelihood_h hp y).aemeasurable
  have hfhM := (integrable_of_isPdf hf).aestronglyMeasurable
  have hfhKM := (integrable_of_isPdf hfK).aestronglyMeasurable
  have hdiffM : AEMeasurable (fun h => p y h * (fK h - f h)) volume := by
    have h1 : (fun h => p y h * (fK h - f h)) =
        (fun h => p y h * fK h) - (fun h => p y h * f h) := by
      funext h; rw [Pi.sub_apply, mul_sub]
    rw [h1]
    exact (hndM.mul hfhKM.aemeasurable).sub (hndM.mul hfhM.aemeasurable)
  have hvecM : AEStronglyMeasurable (fun h => (p y h * (fK h - f h)) • h) volume :=
    (hdiffM.smul measurable_id.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (hintW.smul c₀) hvecM (Filter.Eventually.of_forall fun h => ?_)
  calc
    ‖(p y h * (fK h - f h)) • h‖ = (p y h * ‖h‖) * |fK h - f h| := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hp.pos y h).le]; ring
    _ ≤ (c₀ * (1 + ‖h‖)) * |fK h - f h| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hp_le y h) (by linarith [norm_nonneg h]) (norm_nonneg _) hc₀.le)
        (abs_nonneg _)
    _ = c₀ * ((1 + ‖h‖) * |f h - fK h|) := by rw [mul_assoc, abs_sub_comm (fK h) (f h)]

/-- Integrability of the general CME integrand under a finite first moment. -/
public theorem cme_integrable_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin m))
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Integrable (fun h => ((p y h * f h) / fyPDFGen m n p f y) • h) volume := by
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hfypos : 0 < fyPDFGen m n p f y := fy_pos_Gen m n p hp f hf y
  have hprod : AEMeasurable (fun h => p y h * f h) volume :=
    (measurable_likelihood_h hp y).aemeasurable.mul
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable
  have hsM : AEMeasurable (fun h => (p y h * f h) / fyPDFGen m n p f y) volume := by
    have h2 : (fun h => (p y h * f h) / fyPDFGen m n p f y) =
        fun h => (1 / fyPDFGen m n p f y) * (p y h * f h) := by funext h; ring
    rw [h2]; exact hprod.const_mul _
  have hvecM : AEStronglyMeasurable (fun h => ((p y h * f h) / fyPDFGen m n p f y) • h) volume :=
    (hsM.smul measurable_id.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' (hfmom.smul (c₀ / fyPDFGen m n p f y)) hvecM
    (Filter.Eventually.of_forall fun h => ?_)
  calc
    ‖((p y h * f h) / fyPDFGen m n p f y) • h‖ =
        ‖h‖ * ((p y h * f h) / fyPDFGen m n p f y) := by
      rw [norm_smul, norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hp.pos y h).le, abs_of_nonneg (hf.1 h), abs_of_nonneg hfypos.le]; ring
    _ ≤ ‖h‖ * ((c₀ / fyPDFGen m n p f y) * f h) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 : p y h * f h ≤ c₀ * f h := mul_le_mul_of_nonneg_right (hp_le y h) (hf.1 h)
      exact ((div_le_div_iff_of_pos_right hfypos).mpr h2).trans (le_of_eq (by ring))
    _ = (c₀ / fyPDFGen m n p f y) * (‖h‖ * f h) := by ring

private theorem cme_decomp_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK) (y : EuclideanSpace ℝ (Fin m))
    (hfyK : fyPDFGen m n p fK y ≠ 0) (hfy : fyPDFGen m n p f y ≠ 0)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (hintW : Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |f h - fK h|) volume) :
    cmeGen m n p fK y - cmeGen m n p f y =
      (1 / fyPDFGen m n p fK y) •
          ∫ h : EuclideanSpace ℝ (Fin n), (p y h * (fK h - f h)) • h ∂volume +
        ((fyPDFGen m n p f y - fyPDFGen m n p fK y) /
            (fyPDFGen m n p fK y * fyPDFGen m n p f y)) •
          ∫ h : EuclideanSpace ℝ (Fin n), (p y h * f h) • h ∂volume := by
  classical
  have hfhM := (integrable_of_isPdf hf).aestronglyMeasurable
  have hfhKM := (integrable_of_isPdf hfK).aestronglyMeasurable
  have hfmomK : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fK h) volume := by
    have h1 : Integrable (fun h => ‖h‖ * |f h - fK h|) volume := by
      refine Integrable.mono' hintW ?_ (Filter.Eventually.of_forall fun h => ?_)
      · exact ((Continuous.aemeasurable
            (by fun_prop : Continuous (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖))).mul
          ((by fun_prop : AEStronglyMeasurable (fun h => |f h - fK h|) volume).aemeasurable)).aestronglyMeasurable
      · show ‖‖h‖ * |f h - fK h|‖ ≤ (1 + ‖h‖) * |f h - fK h|
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
    have hfKm : AEStronglyMeasurable (fun h => ‖h‖ * fK h) volume :=
      (continuous_norm.aemeasurable.mul hfhKM.aemeasurable).aestronglyMeasurable
    refine Integrable.mono' (h1.add hfmom) hfKm (Filter.Eventually.of_forall fun h => ?_)
    show ‖‖h‖ * fK h‖ ≤ ‖h‖ * |f h - fK h| + ‖h‖ * f h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg h) (hfK.1 h))]
    have hmid : ‖h‖ * (|f h - fK h| + f h) = ‖h‖ * |f h - fK h| + ‖h‖ * f h := mul_add _ _ _
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hmid.le
    have h2 := le_abs_self (fK h - f h)
    have h3 := abs_sub_comm (fK h) (f h)
    linarith
  have hI1 := cme_integrable_Gen m n p hp fK hfK y hfmomK
  have hI2 := cme_integrable_Gen m n p hp f hf y hfmom
  have hIa := posterior_diff_integrable_Gen m n p hp f hf fK hfK y hintW
  have hIb := posterior_integrable_Gen m n p hp f hf y hfmom
  calc
    cmeGen m n p fK y - cmeGen m n p f y =
        ∫ h, (((p y h * fK h) / fyPDFGen m n p fK y) • h -
          ((p y h * f h) / fyPDFGen m n p f y) • h) ∂volume :=
      (integral_sub hI1 hI2).symm
    _ = ∫ h, ((1 / fyPDFGen m n p fK y) • ((p y h * (fK h - f h)) • h) +
          ((fyPDFGen m n p f y - fyPDFGen m n p fK y) /
            (fyPDFGen m n p fK y * fyPDFGen m n p f y)) • ((p y h * f h) • h)) ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      have hscal :
        (p y h * fK h) / fyPDFGen m n p fK y - (p y h * f h) / fyPDFGen m n p f y =
          (1 / fyPDFGen m n p fK y) * (p y h * (fK h - f h)) +
            ((fyPDFGen m n p f y - fyPDFGen m n p fK y) /
              (fyPDFGen m n p fK y * fyPDFGen m n p f y)) * (p y h * f h) := by
        field_simp; ring
      rw [← sub_smul, hscal, add_smul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
    _ = (1 / fyPDFGen m n p fK y) •
          ∫ h, (p y h * (fK h - f h)) • h ∂volume +
        ((fyPDFGen m n p f y - fyPDFGen m n p fK y) /
            (fyPDFGen m n p fK y * fyPDFGen m n p f y)) •
          ∫ h, (p y h * f h) • h ∂volume := by
      have hIa' : Integrable (fun h => (1 / fyPDFGen m n p fK y) • ((p y h * (fK h - f h)) • h))
          volume :=
        (hIa.smul (1 / fyPDFGen m n p fK y)).congr (Filter.Eventually.of_forall fun _ => rfl)
      have hIb' :
        Integrable
          (fun h => ((fyPDFGen m n p f y - fyPDFGen m n p fK y) /
            (fyPDFGen m n p fK y * fyPDFGen m n p f y)) • ((p y h * f h) • h))
          volume :=
        (hIb.smul ((fyPDFGen m n p f y - fyPDFGen m n p fK y) /
          (fyPDFGen m n p fK y * fyPDFGen m n p f y))).congr
          (Filter.Eventually.of_forall fun _ => rfl)
      rw [integral_add hIa' hIb', integral_smul, integral_smul]

/-- **Locally uniform convergence of the CME for general likelihood kernels**: for any
`IsLikelihoodKernel m n p`, if `fh` is a PDF with finite first moment and `fhK → fh` in
weighted `L¹`, then `cmeGen fhK → cmeGen fh` uniformly on every closed ball in `ℝ^m`. -/
public theorem cme_uniform_balls_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun K =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖)
      atTop (𝓝 0) := by
  classical
  obtain ⟨c₀, hc₀pos, hp_le⟩ := hp.bounded
  obtain ⟨m', hm'pos, hmin⟩ := fy_min_pos_Gen m n p hp fh hfhpdf r hr
  have hMfnneg : 0 ≤ ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume :=
    integral_nonneg fun h => mul_nonneg (norm_nonneg _) (hfhpdf.1 h)
  set M₁ : ℝ := m' / 2
  have hM₁pos : 0 < M₁ := div_pos hm'pos two_pos
  have hApos : 0 < (1 / M₁) * c₀ := mul_pos (div_pos one_pos hM₁pos) hc₀pos
  have hBnneg : 0 ≤ (c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume) :=
    mul_nonneg (div_nonneg hc₀pos.le (mul_pos hM₁pos hm'pos).le) (mul_nonneg hc₀pos.le hMfnneg)
  set D : ℝ :=
    (1 / M₁) * c₀ +
      (c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume) with hDdef
  have hDpos : 0 < D := by linarith [hApos, hBnneg, hDdef]
  have hmach :
    ∀ ε' > 0,
      ∀ᶠ K in atTop,
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
            ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖ ≤
          ENNReal.ofReal ε' := by
    intro ε' hε'
    set Bud : ℝ := ε' / D
    set Bnd : ℝ := m' / (2 * c₀)
    have hBudpos : 0 < Bud := div_pos hε' hDpos
    have hBndpos : 0 < Bnd := div_pos hm'pos (mul_pos two_pos hc₀pos)
    set ε₂ : ℝ := Bud * Bnd / (Bud + Bnd) with hε₂def
    have hε₂pos : 0 < ε₂ := div_pos (mul_pos hBudpos hBndpos) (add_pos hBudpos hBndpos)
    have hε₂leBud : ε₂ ≤ Bud := by
      rw [hε₂def]
      refine (div_le_iff₀ (add_pos hBudpos hBndpos)).mpr ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hBudpos.le) hBudpos.le
    have hε₂leBnd : ε₂ ≤ Bnd := by
      rw [hε₂def, mul_comm]
      refine (div_le_iff₀ (add_pos hBudpos hBndpos)).mpr ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBndpos.le) hBndpos.le
    obtain ⟨K₀₁, hK₀₁⟩ := hw ε₂ hε₂pos
    obtain ⟨K₀₂, hK₀₂⟩ :=
      uniform_convergence_fyGen m n p hp c₀ hc₀pos hp_le fh hfhpdf fhK hfhKpdf hw ε₂ hε₂pos
    filter_upwards [Filter.eventually_ge_atTop (max K₀₁ K₀₂)] with K hK
    have hK₁ : K ≥ K₀₁ := le_trans (le_max_left _ _) hK
    have hK₂ : K ≥ K₀₂ := le_trans (le_max_right _ _) hK
    have hwK := hK₀₁ K hK₁
    have hfhm := (integrable_of_isPdf hfhpdf).aestronglyMeasurable
    have hfhKm := (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
    have hintW : Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
      weighted_diff_integrable_gen n fh (fhK K) (integrable_of_isPdf hfhpdf)
        (integrable_of_isPdf (hfhKpdf K)) (lt_of_lt_of_le hwK le_top)
    have hwReal : ∫ h : EuclideanSpace ℝ (Fin n), (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ ε₂ := by
      rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
          (by fun_prop : AEStronglyMeasurable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume)]
      exact ENNReal.toReal_le_of_le_ofReal hε₂pos.le hwK.le
    have hΔfy : ∀ y : EuclideanSpace ℝ (Fin m),
        |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| ≤ c₀ * ε₂ :=
      fun y => hK₀₂ K hK₂ y
    refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hy' : ‖y‖ ≤ r := by rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy; exact hy
    have hminy : m' ≤ fyPDFGen m n p fh y := hmin y hy'
    have hΔy := hΔfy y
    have hc₀ε₂le : c₀ * ε₂ ≤ m' / 2 := by
      calc
        c₀ * ε₂ ≤ c₀ * Bnd := mul_le_mul_of_nonneg_left hε₂leBnd hc₀pos.le
        _ = m' / 2 := by simp only [Bnd]; field_simp
    have hfyKlb : m' / 2 ≤ fyPDFGen m n p (fhK K) y := by
      have h1 : fyPDFGen m n p fh y - |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| ≤
          fyPDFGen m n p (fhK K) y := by
        have hw2 := le_abs_self (fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y); linarith
      linarith [h1, hΔy, hminy, hc₀ε₂le]
    have hfyKpos : 0 < fyPDFGen m n p (fhK K) y := lt_of_lt_of_le hM₁pos hfyKlb
    have hfypos : 0 < fyPDFGen m n p fh y := lt_of_lt_of_le hm'pos hminy
    have hdec :=
      cme_decomp_Gen m n p hp fh hfhpdf (fhK K) (hfhKpdf K) y hfyKpos.ne' hfypos.ne' hfmom hintW
    have hT1 :
      ‖(1 / fyPDFGen m n p (fhK K) y) •
            ∫ h : EuclideanSpace ℝ (Fin n), (p y h * ((fhK K) h - fh h)) • h ∂volume‖ ≤
        ε₂ * ((1 / M₁) * c₀) := by
      have hscal : 0 ≤ 1 / fyPDFGen m n p (fhK K) y := (div_pos one_pos hfyKpos).le
      have hpt : ∀ h : EuclideanSpace ℝ (Fin n),
          ‖(p y h * ((fhK K) h - fh h)) • h‖ ≤ c₀ * (‖h‖ * |fh h - (fhK K) h|) := by
        intro h
        calc
          ‖(p y h * ((fhK K) h - fh h)) • h‖ = (p y h * ‖h‖) * |(fhK K) h - fh h| := by
            rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hp.pos y h).le]; ring
          _ ≤ (c₀ * ‖h‖) * |(fhK K) h - fh h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hp_le y h) le_rfl (norm_nonneg _) hc₀pos.le) (abs_nonneg _)
          _ = c₀ * (‖h‖ * |fh h - (fhK K) h|) := by rw [abs_sub_comm ((fhK K) h) (fh h)]; ring
      have hintAbs : Integrable (fun h => ‖h‖ * |fh h - fhK K h|) volume := by
        have habsM : AEStronglyMeasurable (fun h => ‖h‖ * |fh h - fhK K h|) volume := by fun_prop
        refine Integrable.mono' hintW habsM (Filter.Eventually.of_forall fun h => ?_)
        show ‖‖h‖ * |fh h - fhK K h|‖ ≤ (1 + ‖h‖) * |fh h - fhK K h|
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
      calc
        ‖(1 / fyPDFGen m n p (fhK K) y) •
              ∫ h, (p y h * ((fhK K) h - fh h)) • h ∂volume‖ =
            (1 / fyPDFGen m n p (fhK K) y) *
              ‖∫ h, (p y h * ((fhK K) h - fh h)) • h ∂volume‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscal]
        _ ≤ (1 / fyPDFGen m n p (fhK K) y) *
              ∫ h, ‖(p y h * ((fhK K) h - fh h)) • h‖ ∂volume :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hscal
        _ ≤ (1 / fyPDFGen m n p (fhK K) y) *
              ∫ h, c₀ * (‖h‖ * |fh h - fhK K h|) ∂volume :=
          mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hintAbs.smul c₀) (Filter.Eventually.of_forall hpt)) hscal
        _ ≤ (1 / fyPDFGen m n p (fhK K) y) *
              (c₀ * ∫ h, ‖h‖ * |fh h - fhK K h| ∂volume) := by rw [integral_const_mul]
        _ ≤ (1 / M₁) * (c₀ * ε₂) := by
          have h1 : 1 / fyPDFGen m n p (fhK K) y ≤ 1 / M₁ :=
            (div_le_div_iff_of_pos_left zero_lt_one hfyKpos hM₁pos).mpr hfyKlb
          have h2 : ∫ h, ‖h‖ * |fh h - fhK K h| ∂volume ≤
              ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume :=
            integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun h => mul_nonneg (norm_nonneg _) (abs_nonneg _))
              hintW
              (Filter.Eventually.of_forall fun h =>
                mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _))
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left (le_trans h2 hwReal) hc₀pos.le)
            (by positivity) (div_pos one_pos hM₁pos).le
        _ = ε₂ * ((1 / M₁) * c₀) := by ring
    have hT2 :
      ‖((fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y) /
            (fyPDFGen m n p (fhK K) y * fyPDFGen m n p fh y)) •
          ∫ h : EuclideanSpace ℝ (Fin n), (p y h * fh h) • h ∂volume‖ ≤
        ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) := by
      have hBpos : 0 < fyPDFGen m n p (fhK K) y * fyPDFGen m n p fh y := mul_pos hfyKpos hfypos
      have hJ := posterior_moment_bound_Gen m n p hp c₀ hp_le fh hfhpdf y hfmom
      calc
        ‖((fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y) /
              (fyPDFGen m n p (fhK K) y * fyPDFGen m n p fh y)) •
            ∫ h, (p y h * fh h) • h ∂volume‖ =
            |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| /
              (fyPDFGen m n p (fhK K) y * fyPDFGen m n p fh y) *
              ‖∫ h, (p y h * fh h) • h ∂volume‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hBpos]
        _ ≤ (c₀ * ε₂ / (fyPDFGen m n p (fhK K) y * fyPDFGen m n p fh y)) *
              ‖∫ h, (p y h * fh h) • h ∂volume‖ :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hBpos).mpr hΔy) (norm_nonneg _)
        _ ≤ (c₀ * ε₂ / (M₁ * m')) * ‖∫ h, (p y h * fh h) • h ∂volume‖ := by
          have hBle : M₁ * m' ≤ fyPDFGen m n p (fhK K) y * fyPDFGen m n p fh y :=
            mul_le_mul hfyKlb hminy hm'pos.le hfyKpos.le
          exact mul_le_mul_of_nonneg_right
            ((div_le_div_iff_of_pos_left (mul_pos hc₀pos hε₂pos) hBpos
              (mul_pos hM₁pos hm'pos)).mpr hBle) (norm_nonneg _)
        _ ≤ (c₀ * ε₂ / (M₁ * m')) * (c₀ * ∫ h, ‖h‖ * fh h ∂volume) :=
          mul_le_mul_of_nonneg_left hJ
            (div_nonneg (mul_pos hc₀pos hε₂pos).le (mul_pos hM₁pos hm'pos).le)
        _ = ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h, ‖h‖ * fh h ∂volume)) := by ring
    rw [norm_sub_rev, hdec]
    refine le_trans (norm_add_le _ _) ?_
    have hDsplit :
      ε₂ * D = ε₂ * ((1 / M₁) * c₀) +
        ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) := by
      rw [hDdef]; ring
    have hε₂D : ε₂ * D ≤ ε' := by
      have h2 : ε₂ * D ≤ (ε' / D) * D := mul_le_mul_of_nonneg_right hε₂leBud hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at h2
    linarith [hT1, hT2, hDsplit, hε₂D]
  exact tendsto_iSup_ofReal_of_eventually_le_gen
    (fun K y => cmeGen m n p fh y - cmeGen m n p (fhK K) y) hmach

/-- Epsilon–delta form of `cme_uniform_balls_Gen`. -/
public theorem cme_uniform_balls_eps_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ,
      ∀ K ≥ K₀,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖ ≤ ε :=
  tendsto_iSup_norm_eps_gen (fun K y => cmeGen m n p fh y - cmeGen m n p (fhK K) y)
    (cme_uniform_balls_Gen m n p hp fh hfhpdf hfmom fhK hfhKpdf hw r hr) ε hε

private theorem cmeGen_eq_inv_smul_integral (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    cmeGen m n p f y =
      (fyPDFGen m n p f y)⁻¹ •
        ∫ h : EuclideanSpace ℝ (Fin n), (p y h * f h) • h ∂volume := by
  unfold cmeGen
  have heq :
    (fun h : EuclideanSpace ℝ (Fin n) => ((p y h * f h) / fyPDFGen m n p f y) • h) =
      fun h => (fyPDFGen m n p f y)⁻¹ • ((p y h * f h) • h) := by
    funext h; rw [div_eq_inv_mul, mul_smul]
  rw [heq, integral_smul]

/-- Continuity of `y ↦ cmeGen m n p f y` on `ℝ^m`. -/
public theorem continuous_cmeGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Continuous (fun y => cmeGen m n p f y) := by
  classical
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hnum_cont :
    Continuous (fun y : EuclideanSpace ℝ (Fin m) =>
      ∫ h : EuclideanSpace ℝ (Fin n), (p y h * f h) • h ∂volume) := by
    have hFm : ∀ y : EuclideanSpace ℝ (Fin m),
        AEStronglyMeasurable (fun h => (p y h * f h) • h) volume := fun y =>
      (((measurable_likelihood_h hp y).aemeasurable.mul
        (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).smul
        measurable_id.aemeasurable).aestronglyMeasurable
    have hbnd : ∀ (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
        ‖(p y h * f h) • h‖ ≤ c₀ * (‖h‖ * f h) :=
      fun y h => posterior_norm_le_Gen m n p hp c₀ hp_le f hf y h
    have hcont : ∀ h : EuclideanSpace ℝ (Fin n),
        Continuous (fun y : EuclideanSpace ℝ (Fin m) => (p y h * f h) • h) :=
      fun h => ((hp.continuous_y h).mul continuous_const).smul continuous_const
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact continuousAt_of_dominated (x₀ := y)
      (bound := fun h : EuclideanSpace ℝ (Fin n) => c₀ * (‖h‖ * f h))
      (Filter.Eventually.of_forall hFm)
      (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) (hfmom.smul c₀)
      (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)
  have hden_cont : Continuous (fun y => (fyPDFGen m n p f y)⁻¹) :=
    (fy_cont_Gen m n p hp f hf).inv₀ fun y => (fy_pos_Gen m n p hp f hf y).ne'
  have heq : (fun y => cmeGen m n p f y) = fun y =>
      (fyPDFGen m n p f y)⁻¹ •
        ∫ h : EuclideanSpace ℝ (Fin n), (p y h * f h) • h ∂volume :=
    funext fun y => cmeGen_eq_inv_smul_integral m n p f y
  rw [heq]
  exact hden_cont.smul hnum_cont

/-- Pointwise convergence everywhere of the general CME sequence `ĥ^{(K)}(y) → ĥ(y)`. -/
public theorem cme_tendsto_pointwise_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun K => cmeGen m n p (fhK K) y) atTop (𝓝 (cmeGen m n p fh y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set r : ℝ := ‖y‖ + 1
  have hr : 0 < r := by positivity
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hsup := cme_uniform_balls_Gen m n p hp fh hfhpdf hfmom fhK hfhKpdf hw r hr
  have h0 :
    Tendsto (fun K => ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup (fun _ => bot_le)
      (fun K => le_iSup₂_of_le y hy_mem le_rfl)
  have h1 :
    Tendsto (fun K => ENNReal.toReal (ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖))
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) (by simp)).tendsto.comp h0
  have h2 : Tendsto (fun K => ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖) atTop (𝓝 0) :=
    Tendsto.congr' (Filter.Eventually.of_forall fun K => by simp) h1
  simpa only [norm_sub_rev] using h2

end GeneralKernel

/-! ## Measure & Excess-MSE Infrastructure (`IsProbLikelihood`) -/

section ProbKernel

/-- For any `IsProbLikelihood m n p` and prior PDF `f`, the induced marginal `fyPDFGen` is a
PDF on `ℝ^m`. -/
public theorem isPdf_fyPDFGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    IsPdf (fyPDFGen m n p f) := by
  have hfy_nonneg : ∀ y : EuclideanSpace ℝ (Fin m), 0 ≤ fyPDFGen m n p f y :=
    fun y => integral_nonneg fun h => mul_nonneg (hp.pos y h).le (hf.1 h)
  refine ⟨hfy_nonneg, ?_⟩
  have hnd_meas := measurable_likelihood_swap hp.toIsLikelihoodKernel
  have hf_aem :
    AEMeasurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => f q.2)
      (volume.prod volume) :=
    (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hprod_aem :
    AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (p q.1 q.2 * f q.2))
      (volume.prod volume) :=
    (hnd_meas.aemeasurable.mul hf_aem).ennreal_ofReal
  have hfy_lint : ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFGen m n p f y) =
        ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (p y h * f h) ∂volume := fun y =>
    ofReal_integral_eq_lintegral_ofReal (integrable_likelihood_mul_pdf hp.toIsLikelihoodKernel f hf y)
      (Filter.Eventually.of_forall fun h => mul_nonneg (hp.pos y h).le (hf.1 h))
  have hlint_one :
    ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (fyPDFGen m n p f y) ∂volume = 1 := by
    calc
      ∫⁻ y, ENNReal.ofReal (fyPDFGen m n p f y) ∂volume =
          ∫⁻ y, ∫⁻ h, ENNReal.ofReal (p y h * f h) ∂volume ∂volume := by simp_rw [hfy_lint]
      _ = ∫⁻ h, ∫⁻ y, ENNReal.ofReal (p y h * f h) ∂volume ∂volume :=
        lintegral_lintegral_swap hprod_aem
      _ = ∫⁻ h, (∫⁻ y, ENNReal.ofReal (p y h) ∂volume) * ENNReal.ofReal (f h) ∂volume := by
        refine lintegral_congr fun h => ?_
        have hfac : (fun y : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (p y h * f h)) =
            fun y => ENNReal.ofReal (p y h) * ENNReal.ofReal (f h) :=
          funext fun y => ENNReal.ofReal_mul (hp.pos y h).le
        rw [hfac, lintegral_mul_const]
        exact (measurable_likelihood_y hp.toIsLikelihoodKernel h).ennreal_ofReal
      _ = ∫⁻ h, ENNReal.ofReal (f h) ∂volume := by
        refine lintegral_congr fun h => by rw [hp.lintegral_one h, one_mul]
      _ = ENNReal.ofReal (∫ h, f h ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hf)
          (Filter.Eventually.of_forall hf.1)).symm
      _ = 1 := by rw [hf.2, ENNReal.ofReal_one]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfy_nonneg)
      (fy_cont_Gen m n p hp.toIsLikelihoodKernel f hf).aestronglyMeasurable,
    hlint_one]
  simp

/-- `obsLawGen` is a probability measure whenever `fh` is a PDF and `hp : IsProbLikelihood`. -/
public theorem isProbabilityMeasure_obsLawGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    IsProbabilityMeasure (obsLawGen m n p fh) := by
  have hpdf := isPdf_fyPDFGen m n p hp fh hfhpdf
  refine ⟨?_⟩
  rw [obsLawGen, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hpdf)
      (Filter.Eventually.of_forall hpdf.1),
    hpdf.2, ENNReal.ofReal_one]

private theorem aemeasurable_jointDensity_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => fh q.1 * p q.2 q.1)
      (volume.prod volume) :=
  ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hp.measurable.aemeasurable

/-- The `H`-marginal of `jointLawGen` has density `fh`. -/
public theorem jointLawGen_map_fst (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    (jointLawGen m n p fh).map Prod.fst =
      volume.withDensity (fun h => ENNReal.ofReal (fh h)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, jointLawGen, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hprod_aem :
    AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh q.1 * p q.2 q.1))
      ((volume.restrict s).prod volume) :=
    ((aemeasurable_jointDensity_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).ennreal_ofReal
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := by
    ext q; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hprod_aem]
  refine lintegral_congr fun h => ?_
  have hfac : (fun y : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (fh h * p y h)) =
      fun y => ENNReal.ofReal (fh h) * ENNReal.ofReal (p y h) :=
    funext fun y => ENNReal.ofReal_mul (hfhpdf.1 h)
  rw [hfac, lintegral_const_mul, hp.lintegral_one h, mul_one]
  exact (measurable_likelihood_y hp.toIsLikelihoodKernel h).ennreal_ofReal

/-- The `Y`-marginal of `jointLawGen` is `obsLawGen`. -/
public theorem jointLawGen_map_snd (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    (jointLawGen m n p fh).map Prod.snd = obsLawGen m n p fh := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht, jointLawGen, obsLawGen,
    withDensity_apply _ (measurable_snd ht), withDensity_apply _ ht]
  have hprod_aem :
    AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh q.1 * p q.2 q.1))
      (volume.prod (volume.restrict t)) :=
    ((aemeasurable_jointDensity_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)).ennreal_ofReal
  have hpre : Prod.snd ⁻¹' t = (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ t := by
    ext q; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hprod_aem]
  refine lintegral_congr fun y => ?_
  have hinteg := integrable_likelihood_mul_pdf hp.toIsLikelihoodKernel fh hfhpdf y
  rw [show fyPDFGen m n p fh y = ∫ h, p y h * fh h ∂volume from rfl,
    ofReal_integral_eq_lintegral_ofReal hinteg
      (Filter.Eventually.of_forall fun h => mul_nonneg (hp.pos y h).le (hfhpdf.1 h))]
  exact lintegral_congr fun h => by rw [mul_comm]

private theorem norm_sq_cmeGen_le (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖cmeGen m n p fh y‖ ^ 2 ≤
      (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ^ 2 * (p y h * fh h) ∂volume) /
        fyPDFGen m n p fh y := by
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hden_pos : 0 < fyPDFGen m n p fh y := fy_pos_Gen m n p hp fh hfhpdf y
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun h => (p y h * fh h) / fyPDFGen m n p fh y
  have hw_nn : ∀ h, 0 ≤ w h := fun h =>
    div_nonneg (mul_nonneg (hp.pos y h).le (hfhpdf.1 h)) hden_pos.le
  have hnd_int := integrable_likelihood_mul_pdf hp fh hfhpdf y
  have hw_int : Integrable w volume := hnd_int.div_const (fyPDFGen m n p fh y)
  have hw_one : ∫ h, w h ∂volume = 1 := by
    show ∫ h, (p y h * fh h) / fyPDFGen m n p fh y ∂volume = 1
    rw [integral_div]; exact div_self hden_pos.ne'
  have hwn_int : Integrable (fun h => w h * ‖h‖) volume := by
    have hint := (posterior_integrable_Gen m n p hp fh hfhpdf y hfmom).norm.div_const
      (fyPDFGen m n p fh y)
    refine hint.congr (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.pos y h).le (hfhpdf.1 h))]
    simp only [w]; ring
  have hw2_int : Integrable (fun h => w h * ‖h‖ ^ 2) volume := by
    have hpm : AEStronglyMeasurable (fun h => w h * ‖h‖ ^ 2) volume :=
      hw_int.aestronglyMeasurable.mul (continuous_norm.pow 2).aestronglyMeasurable
    refine Integrable.mono' (hfmom2.const_mul (c₀ / fyPDFGen m n p fh y)) hpm
      (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn h) (sq_nonneg _))]
    calc
      w h * ‖h‖ ^ 2 = (p y h / fyPDFGen m n p fh y) * (‖h‖ ^ 2 * fh h) := by simp only [w]; ring
      _ ≤ (c₀ / fyPDFGen m n p fh y) * (‖h‖ ^ 2 * fh h) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hp_le y h) hden_pos.le)
          (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))
  set t : ℝ := ‖cmeGen m n p fh y‖
  have ht_le : t ≤ ∫ h, w h * ‖h‖ ∂volume := by
    calc
      t = ‖∫ h, w h • h ∂volume‖ := rfl
      _ ≤ ∫ h, ‖w h • h‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ h, w h * ‖h‖ ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn h)]
  have hamgm : 2 * t * (∫ h, w h * ‖h‖ ∂volume) ≤ t ^ 2 + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
    have hpt : ∀ h, 2 * t * (w h * ‖h‖) ≤ t ^ 2 * w h + w h * ‖h‖ ^ 2 :=
      fun h => by nlinarith [sq_nonneg (t - ‖h‖), hw_nn h]
    calc
      2 * t * (∫ h, w h * ‖h‖ ∂volume) = ∫ h, 2 * t * (w h * ‖h‖) ∂volume := by
        rw [integral_const_mul]
      _ ≤ ∫ h, (t ^ 2 * w h + w h * ‖h‖ ^ 2) ∂volume :=
        integral_mono (hwn_int.const_mul (2 * t)) ((hw_int.const_mul (t ^ 2)).add hw2_int) hpt
      _ = t ^ 2 * (∫ h, w h ∂volume) + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
        rw [integral_add (hw_int.const_mul (t ^ 2)) hw2_int, integral_const_mul]
      _ = t ^ 2 + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by rw [hw_one, mul_one]
  have hsq_le : t ^ 2 ≤ ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
    have ht_nn : 0 ≤ t := norm_nonneg _; nlinarith
  have hrhs_eq :
    ∫ h, w h * ‖h‖ ^ 2 ∂volume =
      (∫ h, ‖h‖ ^ 2 * (p y h * fh h) ∂volume) / fyPDFGen m n p fh y := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [w]; ring
  rw [← hrhs_eq]; exact hsq_le

/-- If `fh` has finite second moment, then the optimal general CME lies in `L²(obsLawGen)`. -/
public theorem integrable_norm_sq_cmeGen_obsLaw (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume) :
    Integrable (fun y => ‖cmeGen m n p fh y‖ ^ 2) (obsLawGen m n p fh) := by
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hcme_cont := continuous_cmeGen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom
  refine ⟨(hcme_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hfy_meas : Measurable (fyPDFGen m n p fh) :=
    (fy_cont_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf).measurable
  rw [obsLawGen,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun y => ENNReal.ofReal (fyPDFGen m n p fh y))
      (g := fun y => ENNReal.ofReal (‖cmeGen m n p fh y‖ ^ 2))
      hfy_meas.ennreal_ofReal.aemeasurable
      ((hcme_cont.measurable.norm.pow_const 2).ennreal_ofReal).aemeasurable]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFGen m n p fh y) * ENNReal.ofReal (‖cmeGen m n p fh y‖ ^ 2) ≤
        ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖h‖ ^ 2 * (fh h * p y h)) ∂volume := by
    intro y
    have hden_pos : 0 < fyPDFGen m n p fh y := fy_pos_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf y
    have hle := norm_sq_cmeGen_le m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom hfmom2 y
    have hmul :
      fyPDFGen m n p fh y * ‖cmeGen m n p fh y‖ ^ 2 ≤
        ∫ h, ‖h‖ ^ 2 * (p y h * fh h) ∂volume := by
      have := mul_le_mul_of_nonneg_left hle hden_pos.le
      rwa [mul_div_cancel₀ _ hden_pos.ne'] at this
    have hint : Integrable (fun h => ‖h‖ ^ 2 * (p y h * fh h)) volume := by
      have hpm : AEStronglyMeasurable (fun h => ‖h‖ ^ 2 * (p y h * fh h)) volume :=
        (continuous_norm.pow 2).aestronglyMeasurable.mul
          ((measurable_likelihood_h hp.toIsLikelihoodKernel y).aemeasurable.mul
            (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine Integrable.mono' (hfmom2.const_mul c₀) hpm (Filter.Eventually.of_forall fun h => ?_)
      have hnn : 0 ≤ ‖h‖ ^ 2 * (p y h * fh h) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (hp.pos y h).le (hfhpdf.1 h))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        ‖h‖ ^ 2 * (p y h * fh h) = p y h * (‖h‖ ^ 2 * fh h) := by ring
        _ ≤ c₀ * (‖h‖ ^ 2 * fh h) :=
          mul_le_mul_of_nonneg_right (hp_le y h) (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))
    calc
      ENNReal.ofReal (fyPDFGen m n p fh y) * ENNReal.ofReal (‖cmeGen m n p fh y‖ ^ 2) =
          ENNReal.ofReal (fyPDFGen m n p fh y * ‖cmeGen m n p fh y‖ ^ 2) :=
        (ENNReal.ofReal_mul hden_pos.le).symm
      _ ≤ ENNReal.ofReal (∫ h, ‖h‖ ^ 2 * (p y h * fh h) ∂volume) := ENNReal.ofReal_le_ofReal hmul
      _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (p y h * fh h)) ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun h =>
            mul_nonneg (sq_nonneg _) (mul_nonneg (hp.pos y h).le (hfhpdf.1 h)))
      _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * p y h)) ∂volume :=
        lintegral_congr fun h => by congr 1; ring
  have hprod_aem :
    AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (‖q.1‖ ^ 2 * (fh q.1 * p q.2 q.1)))
      (volume.prod volume) :=
    (((continuous_norm.pow 2).measurable.comp measurable_fst).aemeasurable.mul
      (aemeasurable_jointDensity_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf)).ennreal_ofReal
  calc
    ∫⁻ y, ENNReal.ofReal (fyPDFGen m n p fh y) * ENNReal.ofReal (‖cmeGen m n p fh y‖ ^ 2) ∂volume ≤
        ∫⁻ y, ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * p y h)) ∂volume ∂volume := lintegral_mono hpt
    _ = ∫⁻ h, ∫⁻ y, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * p y h)) ∂volume ∂volume :=
      (lintegral_lintegral_swap hprod_aem).symm
    _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * fh h) ∂volume := by
      refine lintegral_congr fun h => ?_
      have hfac :
        (fun y : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (‖h‖ ^ 2 * (fh h * p y h))) =
          fun y => ENNReal.ofReal (‖h‖ ^ 2 * fh h) * ENNReal.ofReal (p y h) := by
        funext y
        rw [show ‖h‖ ^ 2 * (fh h * p y h) = (‖h‖ ^ 2 * fh h) * p y h by ring,
          ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      rw [hfac, lintegral_const_mul, hp.lintegral_one h, mul_one]
      exact (measurable_likelihood_y hp.toIsLikelihoodKernel h).ennreal_ofReal
    _ = ENNReal.ofReal (∫ h, ‖h‖ ^ 2 * fh h ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hfmom2
        (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private theorem integral_inner_sub_cmeGen_eq_zero (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hg_meas : AEStronglyMeasurable g (obsLawGen m n p fh))
    (hg_L2 : Integrable (fun y => ‖g y‖ ^ 2) (obsLawGen m n p fh)) :
    ∫ q, inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1) ∂(jointLawGen m n p fh) =
      0 := by
  have hmap_fst := jointLawGen_map_fst m n p hp fh hfhpdf
  have hmap_snd := jointLawGen_map_snd m n p hp fh hfhpdf
  have hcme_L2 := integrable_norm_sq_cmeGen_obsLaw m n p hp fh hfhpdf hfmom hfmom2
  have hcme_cont := continuous_cmeGen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom
  have hg_sq_j :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g q.2‖ ^ 2)
      (jointLawGen m n p fh) :=
    (integrable_map_measure (μ := jointLawGen m n p fh) (f := Prod.snd) (g := fun y => ‖g y‖ ^ 2)
      (by rw [hmap_snd]; exact hg_L2.aestronglyMeasurable) measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hcme_sq_j :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖cmeGen m n p fh q.2‖ ^ 2)
      (jointLawGen m n p fh) :=
    (integrable_map_measure (μ := jointLawGen m n p fh) (f := Prod.snd)
      (g := fun y => ‖cmeGen m n p fh y‖ ^ 2)
      (by rw [hmap_snd]; exact hcme_L2.aestronglyMeasurable) measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hH_sq_j :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖q.1‖ ^ 2)
      (jointLawGen m n p fh) := by
    have hH_marg :
      Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2)
        (volume.withDensity (fun h => ENNReal.ofReal (fh h))) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun h => ENNReal.ofReal (fh h))
          (g := fun h => ENNReal.ofReal (‖h‖ ^ 2))
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          ((continuous_norm.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have heq :
        (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2)) =
          fun h => ENNReal.ofReal (‖h‖ ^ 2 * fh h) :=
        funext fun h => by rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ∫⁻ h, ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2) ∂volume < ⊤
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hfmom2
        (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      exact ENNReal.ofReal_lt_top
    exact (integrable_map_measure (μ := jointLawGen m n p fh) (f := Prod.fst) (g := fun h => ‖h‖ ^ 2)
      (by rw [hmap_fst]; exact hH_marg.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (by rwa [hmap_fst])
  have hprod_aem :
    AEMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh q.1 * p q.2 q.1))
      (volume.prod volume) :=
    (aemeasurable_jointDensity_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf).ennreal_ofReal
  have hg_aem_j :
    AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => g q.2)
      (jointLawGen m n p fh) :=
    hg_meas.comp_quasiMeasurePreserving ⟨measurable_snd, by rw [hmap_snd]⟩
  have hinner_aem :
    AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1))
      (jointLawGen m n p fh) :=
    (hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).inner
      ((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub continuous_fst.aestronglyMeasurable)
  have hinner_int_j :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1))
      (jointLawGen m n p fh) := by
    have hdom := (((hg_sq_j.add hcme_sq_j).const_mul 2).add ((hcme_sq_j.add hH_sq_j).const_mul 2))
    refine Integrable.mono' hdom hinner_aem (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1)
    have hamgm :
      ‖g q.2 - cmeGen m n p fh q.2‖ * ‖cmeGen m n p fh q.2 - q.1‖ ≤
        ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 + ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g q.2 - cmeGen m n p fh q.2‖ - ‖cmeGen m n p fh q.2 - q.1‖)]
    have h1 : ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 ≤ 2 * (‖g q.2‖ ^ 2 + ‖cmeGen m n p fh q.2‖ ^ 2) := by
      have := norm_sub_le (g q.2) (cmeGen m n p fh q.2)
      nlinarith [sq_nonneg (‖g q.2‖ - ‖cmeGen m n p fh q.2‖), norm_nonneg (g q.2),
        norm_nonneg (cmeGen m n p fh q.2), norm_nonneg (g q.2 - cmeGen m n p fh q.2)]
    have h2 : ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ≤ 2 * (‖cmeGen m n p fh q.2‖ ^ 2 + ‖q.1‖ ^ 2) := by
      have := norm_sub_le (cmeGen m n p fh q.2) q.1
      nlinarith [sq_nonneg (‖cmeGen m n p fh q.2‖ - ‖q.1‖), norm_nonneg (cmeGen m n p fh q.2),
        norm_nonneg q.1, norm_nonneg (cmeGen m n p fh q.2 - q.1)]
    change |inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1)| ≤
      2 * (‖g q.2‖ ^ 2 + ‖cmeGen m n p fh q.2‖ ^ 2) +
        2 * (‖cmeGen m n p fh q.2‖ ^ 2 + ‖q.1‖ ^ 2)
    linarith
  have hwd_eq :
    ∫ q, inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1) ∂(jointLawGen m n p fh) =
      ∫ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        (fh q.1 * p q.2 q.1) *
          inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1) ∂(volume.prod volume) := by
    rw [jointLawGen,
      integral_withDensity_eq_integral_toReal_smul₀ hprod_aem
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (hfhpdf.1 q.1) (hp.pos q.2 q.1).le), smul_eq_mul]
  have hprod_int :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        (fh q.1 * p q.2 q.1) *
          inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1))
      (volume.prod volume) := by
    have h := (integrable_withDensity_iff_integrable_smul₀' hprod_aem
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hinner_int_j
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (hfhpdf.1 q.1) (hp.pos q.2 q.1).le), smul_eq_mul]
  rw [hwd_eq, integral_prod_symm _ hprod_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  have hnd_int := integrable_likelihood_mul_pdf hp.toIsLikelihoodKernel fh hfhpdf y
  have hpost_int := posterior_integrable_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf y hfmom
  have hvec_int :
    Integrable (fun h => (fh h * p y h) • (cmeGen m n p fh y - h)) volume := by
    have hrew : (fun h => (fh h * p y h) • (cmeGen m n p fh y - h)) = fun h =>
        (p y h * fh h) • cmeGen m n p fh y - (p y h * fh h) • h := by
      funext h; rw [mul_comm (fh h), smul_sub]
    rw [hrew]; exact (hnd_int.smul_const (cmeGen m n p fh y)).sub hpost_int
  have hvec_zero : ∫ h, (fh h * p y h) • (cmeGen m n p fh y - h) ∂volume = 0 := by
    have hrew : (fun h => (fh h * p y h) • (cmeGen m n p fh y - h)) = fun h =>
        (p y h * fh h) • cmeGen m n p fh y - (p y h * fh h) • h := by
      funext h; rw [mul_comm (fh h), smul_sub]
    rw [hrew, integral_sub (hnd_int.smul_const _) hpost_int, integral_smul_const]
    have hcme_eq := cmeGen_eq_inv_smul_integral m n p fh y
    have hden_ne : fyPDFGen m n p fh y ≠ 0 := (fy_pos_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf y).ne'
    have hnum_eq :
      ∫ h, (p y h * fh h) • h ∂volume = fyPDFGen m n p fh y • cmeGen m n p fh y := by
      rw [hcme_eq, smul_smul, mul_inv_cancel₀ hden_ne, one_smul]
    rw [hnum_eq]; exact sub_self _
  have hpull :
    ∫ h, (fh h * p y h) * inner ℝ (g y - cmeGen m n p fh y) (cmeGen m n p fh y - h) ∂volume =
      inner ℝ (g y - cmeGen m n p fh y)
        (∫ h, (fh h * p y h) • (cmeGen m n p fh y - h) ∂volume) := by
    have hcomm := (innerSL ℝ (g y - cmeGen m n p fh y)).integral_comp_comm hvec_int
    calc
      ∫ h, (fh h * p y h) * inner ℝ (g y - cmeGen m n p fh y) (cmeGen m n p fh y - h) ∂volume =
          ∫ h, innerSL ℝ (g y - cmeGen m n p fh y)
            ((fh h * p y h) • (cmeGen m n p fh y - h)) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only [innerSL_apply_apply, real_inner_smul_right]
      _ = innerSL ℝ (g y - cmeGen m n p fh y)
            (∫ h, (fh h * p y h) • (cmeGen m n p fh y - h) ∂volume) := hcomm
      _ = inner ℝ (g y - cmeGen m n p fh y)
            (∫ h, (fh h * p y h) • (cmeGen m n p fh y - h) ∂volume) := rfl
  dsimp only
  rw [hpull, hvec_zero, inner_zero_right]
  rfl

/-- **Excess-MSE identity for general likelihoods**: for any `IsProbLikelihood m n p` and any
`g ∈ L²(obsLawGen)`, `E‖g(Y) − H‖² = E‖g(Y) − ĥ(Y)‖² + E‖ĥ(Y) − H‖²`. -/
public theorem cme_excess_mse_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hg_meas : AEStronglyMeasurable g (obsLawGen m n p fh))
    (hg_L2 : Integrable (fun y => ‖g y‖ ^ 2) (obsLawGen m n p fh)) :
    ∫ q, ‖g q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh) =
      (∫ y, ‖g y - cmeGen m n p fh y‖ ^ 2 ∂(obsLawGen m n p fh)) +
        ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh) := by
  have hmap_fst := jointLawGen_map_fst m n p hp fh hfhpdf
  have hmap_snd := jointLawGen_map_snd m n p hp fh hfhpdf
  have hcme_L2 := integrable_norm_sq_cmeGen_obsLaw m n p hp fh hfhpdf hfmom hfmom2
  have hcme_cont := continuous_cmeGen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom
  have hg_sq_j :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g q.2‖ ^ 2)
      (jointLawGen m n p fh) :=
    (integrable_map_measure (μ := jointLawGen m n p fh) (f := Prod.snd) (g := fun y => ‖g y‖ ^ 2)
      (by rw [hmap_snd]; exact hg_L2.aestronglyMeasurable) measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hcme_sq_j :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖cmeGen m n p fh q.2‖ ^ 2)
      (jointLawGen m n p fh) :=
    (integrable_map_measure (μ := jointLawGen m n p fh) (f := Prod.snd)
      (g := fun y => ‖cmeGen m n p fh y‖ ^ 2)
      (by rw [hmap_snd]; exact hcme_L2.aestronglyMeasurable) measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hH_sq_j :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖q.1‖ ^ 2)
      (jointLawGen m n p fh) := by
    have hH_marg :
      Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2)
        (volume.withDensity (fun h => ENNReal.ofReal (fh h))) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun h => ENNReal.ofReal (fh h))
          (g := fun h => ENNReal.ofReal (‖h‖ ^ 2))
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          ((continuous_norm.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have heq :
        (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2)) =
          fun h => ENNReal.ofReal (‖h‖ ^ 2 * fh h) :=
        funext fun h => by rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ∫⁻ h, ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2) ∂volume < ⊤
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hfmom2
        (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      exact ENNReal.ofReal_lt_top
    exact (integrable_map_measure (μ := jointLawGen m n p fh) (f := Prod.fst) (g := fun h => ‖h‖ ^ 2)
      (by rw [hmap_fst]; exact hH_marg.aestronglyMeasurable) measurable_fst.aemeasurable).mp
      (by rwa [hmap_fst])
  have hg_aem_j :
    AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => g q.2)
      (jointLawGen m n p fh) :=
    hg_meas.comp_quasiMeasurePreserving ⟨measurable_snd, by rw [hmap_snd]⟩
  have h1_int :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2)
      (jointLawGen m n p fh) := by
    refine Integrable.mono' ((hg_sq_j.add hcme_sq_j).const_mul 2)
      ((hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).norm.pow 2)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sub_le (g q.2) (cmeGen m n p fh q.2)
    change ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 ≤ 2 * (‖g q.2‖ ^ 2 + ‖cmeGen m n p fh q.2‖ ^ 2)
    nlinarith [sq_nonneg (‖g q.2‖ - ‖cmeGen m n p fh q.2‖), norm_nonneg (g q.2),
      norm_nonneg (cmeGen m n p fh q.2), norm_nonneg (g q.2 - cmeGen m n p fh q.2)]
  have h2_int :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖cmeGen m n p fh q.2 - q.1‖ ^ 2)
      (jointLawGen m n p fh) := by
    refine Integrable.mono' ((hcme_sq_j.add hH_sq_j).const_mul 2)
      (((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub
        continuous_fst.aestronglyMeasurable).norm.pow 2)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sub_le (cmeGen m n p fh q.2) q.1
    change ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ≤ 2 * (‖cmeGen m n p fh q.2‖ ^ 2 + ‖q.1‖ ^ 2)
    nlinarith [sq_nonneg (‖cmeGen m n p fh q.2‖ - ‖q.1‖), norm_nonneg (cmeGen m n p fh q.2),
      norm_nonneg q.1, norm_nonneg (cmeGen m n p fh q.2 - q.1)]
  have hcross_int :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        2 * inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1))
      (jointLawGen m n p fh) := by
    refine Integrable.mono' (h1_int.add h2_int)
      ((((hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).inner
        ((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub
          continuous_fst.aestronglyMeasurable)).const_mul 2))
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hcs := abs_real_inner_le_norm (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1)
    change 2 * |inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1)| ≤
      ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 + ‖cmeGen m n p fh q.2 - q.1‖ ^ 2
    nlinarith [sq_nonneg (‖g q.2 - cmeGen m n p fh q.2‖ - ‖cmeGen m n p fh q.2 - q.1‖)]
  have hexp :
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g q.2 - q.1‖ ^ 2) = fun q =>
      (‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 +
          2 * inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1)) +
        ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 := by
    funext q
    have hsplit : g q.2 - q.1 = (g q.2 - cmeGen m n p fh q.2) + (cmeGen m n p fh q.2 - q.1) := by
      abel
    rw [hsplit, norm_add_sq_real]
  have h12_int :
    Integrable
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 +
          2 * inner ℝ (g q.2 - cmeGen m n p fh q.2) (cmeGen m n p fh q.2 - q.1))
      (jointLawGen m n p fh) := h1_int.add hcross_int
  rw [hexp, integral_add h12_int h2_int, integral_add h1_int hcross_int,
    integral_const_mul,
    integral_inner_sub_cmeGen_eq_zero m n p hp fh hfhpdf hfmom hfmom2 g hg_meas hg_L2,
    mul_zero, add_zero]
  have h1_push :
    ∫ q, ‖g q.2 - cmeGen m n p fh q.2‖ ^ 2 ∂(jointLawGen m n p fh) =
      ∫ y, ‖g y - cmeGen m n p fh y‖ ^ 2 ∂(obsLawGen m n p fh) := by
    have haesm :
      AEStronglyMeasurable (fun y => ‖g y - cmeGen m n p fh y‖ ^ 2)
        ((jointLawGen m n p fh).map Prod.snd) := by
      rw [hmap_snd]; exact (hg_meas.sub hcme_cont.aestronglyMeasurable).norm.pow 2
    rw [← hmap_snd, integral_map measurable_snd.aemeasurable haesm]
  rw [h1_push]

end ProbKernel

/-! ## Abstract Unclipped `L^q` and MSE Master Theorems -/

section AbstractMaster

/-- **Abstract unclipped `L^q` master theorem**: for any `IsProbLikelihood m n p`, if there
exists a uniform dominating function `B_dom` with `B_dom^q ∈ L¹(obsLawGen)` eventually
bounding `‖cmeGen fhK y‖` and `‖cmeGen fh y‖`, then `E‖ĥ^{(K)}(Y) − ĥ(Y)‖^q → 0`. -/
public theorem cme_Lpow_Gen_of_dom (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    {q : ℕ} (hq : 1 ≤ q)
    (B_dom : EuclideanSpace ℝ (Fin m) → ℝ)
    (hB_int : Integrable (fun y => B_dom y ^ q) (obsLawGen m n p fh))
    (hB_fh : ∀ y, ‖cmeGen m n p fh y‖ ≤ B_dom y)
    (hB_fhK : ∀ᶠ K in atTop, ∀ y, ‖cmeGen m n p (fhK K) y‖ ≤ B_dom y) :
    Tendsto
      (fun K => ∫ y, ‖cmeGen m n p (fhK K) y - cmeGen m n p fh y‖ ^ q ∂(obsLawGen m n p fh))
      atTop (𝓝 0) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hB_fhK
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_gen fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun y => 2 ^ q * B_dom y ^ q
  have hbound_int : Integrable bound (obsLawGen m n p fh) := hB_int.const_mul (2 ^ q)
  have htend_shift :
    Tendsto
      (fun k =>
        ∫ y, ‖cmeGen m n p (fhK (k + K₁)) y - cmeGen m n p fh y‖ ^ q ∂(obsLawGen m n p fh))
      atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLawGen m n p fh) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have hk_mom : K_mom ≤ k + K₁ := le_trans (le_max_right K₀ K_mom) (Nat.le_add_left K₁ k)
      have hc1 := continuous_cmeGen m n p hp.toIsLikelihoodKernel (fhK (k + K₁)) (hfhKpdf (k + K₁))
        (hK_mom (k + K₁) hk_mom)
      have hc2 := continuous_cmeGen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom
      exact ((hc1.sub hc2).norm.pow q).aestronglyMeasurable
    · intro k
      have hk₀ : K₀ ≤ k + K₁ := le_trans (le_max_left K₀ K_mom) (Nat.le_add_left K₁ k)
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      have hsub : ‖cmeGen m n p (fhK (k + K₁)) y - cmeGen m n p fh y‖ ≤ 2 * B_dom y := by
        have h1 := hK₀ (k + K₁) hk₀ y
        have h2 := hB_fh y
        linarith [norm_sub_le (cmeGen m n p (fhK (k + K₁)) y) (cmeGen m n p fh y)]
      calc
        ‖cmeGen m n p (fhK (k + K₁)) y - cmeGen m n p fh y‖ ^ q ≤ (2 * B_dom y) ^ q :=
          pow_le_pow_left₀ (norm_nonneg _) hsub q
        _ = bound y := mul_pow 2 (B_dom y) q
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom fhK
        hfhKpdf hw y
      have hsub :
        Tendsto (fun k => cmeGen m n p (fhK (k + K₁)) y - cmeGen m n p fh y) atTop (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr (hpt.comp (tendsto_add_atTop_nat K₁))
      have hnorm :
        Tendsto (fun k => ‖cmeGen m n p (fhK (k + K₁)) y - cmeGen m n p fh y‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hsub.norm
      have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
      simpa only [zero_pow hq_ne] using hnorm.pow q
  exact (tendsto_add_atTop_iff_nat K₁).mp htend_shift

/-- **Abstract unclipped MSE master theorem**: under a square-integrable dominating function
`B_dom` and finite prior second moment, the MSE of `cmeGen fhK` converges to the optimal MMSE
of `cmeGen fh`. -/
public theorem cme_mse_Gen_of_dom (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (B_dom : EuclideanSpace ℝ (Fin m) → ℝ)
    (hB_int : Integrable (fun y => B_dom y ^ 2) (obsLawGen m n p fh))
    (hB_fh : ∀ y, ‖cmeGen m n p fh y‖ ≤ B_dom y)
    (hB_fhK : ∀ᶠ K in atTop, ∀ y, ‖cmeGen m n p (fhK K) y‖ ≤ B_dom y) :
    Tendsto
      (fun K => ∫ q, ‖cmeGen m n p (fhK K) q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hB_fhK
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_gen fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  have hev :
    (fun K => ∫ q, ‖cmeGen m n p (fhK K) q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh)) =ᶠ[atTop]
      fun K =>
      (∫ y, ‖cmeGen m n p (fhK K) y - cmeGen m n p fh y‖ ^ 2 ∂(obsLawGen m n p fh)) +
        ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh) := by
    refine Filter.eventually_atTop.mpr ⟨K₁, fun K hK => ?_⟩
    have hk₀ : K₀ ≤ K := le_trans (le_max_left K₀ K_mom) hK
    have hk_mom : K_mom ≤ K := le_trans (le_max_right K₀ K_mom) hK
    have hg_cont := continuous_cmeGen m n p hp.toIsLikelihoodKernel (fhK K) (hfhKpdf K)
      (hK_mom K hk_mom)
    have hg_L2 : Integrable (fun y => ‖cmeGen m n p (fhK K) y‖ ^ 2) (obsLawGen m n p fh) := by
      refine Integrable.mono' hB_int (hg_cont.norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK₀ K hk₀ y) 2
    exact cme_excess_mse_Gen m n p hp fh hfhpdf hfmom hfmom2 (cmeGen m n p (fhK K))
      hg_cont.aestronglyMeasurable hg_L2
  have hL2 := cme_Lpow_Gen_of_dom m n p hp fh hfhpdf hfmom fhK hfhKpdf hw (q := 2) (by norm_num)
    B_dom hB_int hB_fh hB_fhK
  have hsum :
    Tendsto
      (fun K =>
        (∫ y, ‖cmeGen m n p (fhK K) y - cmeGen m n p fh y‖ ^ 2 ∂(obsLawGen m n p fh)) +
          ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

end AbstractMaster

/-! ## Radially Clipped Full-Vector Convergence (`IsLikelihoodKernel` / `IsProbLikelihood`) -/

section ClippedGen

private theorem norm_cmeGen_le_of_support_in_ball (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (R : ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (y : EuclideanSpace ℝ (Fin m)) : ‖cmeGen m n p fh y‖ ≤ R := by
  unfold cmeGen
  have hfy_pos : 0 < fyPDFGen m n p fh y := fy_pos_Gen m n p hp fh hfhpdf y
  have hpost_int := integrable_likelihood_mul_pdf hp fh hfhpdf y
  have hpost_nn : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ (p y h * fh h) / fyPDFGen m n p fh y :=
    fun h => div_nonneg (mul_nonneg (hp.pos y h).le (hfhpdf.1 h)) hfy_pos.le
  calc
    ‖∫ h, ((p y h * fh h) / fyPDFGen m n p fh y) • h ∂volume‖ ≤
        ∫ h, ‖((p y h * fh h) / fyPDFGen m n p fh y) • h‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h, ((p y h * fh h) / fyPDFGen m n p fh y) * R ∂volume := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((hpost_int.div_const _).mul_const R) (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hpost_nn h)]
      by_cases hh : ‖h‖ ≤ R
      · exact mul_le_mul_of_nonneg_left hh (hpost_nn h)
      · simp [hsupp h (lt_of_not_ge hh)]
    _ = (∫ h, (p y h * fh h) / fyPDFGen m n p fh y ∂volume) * R := integral_mul_const _ _
    _ = ((∫ h, p y h * fh h ∂volume) / fyPDFGen m n p fh y) * R := by rw [integral_div]
    _ = R := by
      change (fyPDFGen m n p fh y / fyPDFGen m n p fh y) * R = R
      rw [div_self hfy_pos.ne', one_mul]

/-- **Locally uniform convergence of the radially clipped general CME**: for any
`IsLikelihoodKernel m n p`, if `fh` is supported in `closedBall 0 R` and `fhK → fh` in
weighted `L¹`, then `ballClip R ∘ ĥ^{(K)}` converges uniformly to `ĥ` on every closed ball. -/
public theorem clipped_cme_uniform_balls_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (r : ℝ) (hr : 0 < r) :
    Tendsto
      (fun K =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal ‖cmeGen m n p fh y - ballClip R (cmeGen m n p (fhK K) y)‖)
      atTop (𝓝 0) := by
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_gen R fh hfhpdf hsupp 1
  have hunif := cme_uniform_balls_Gen m n p hp fh hfhpdf hfmom fhK hfhKpdf hw r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ => bot_le) fun K => ?_
  refine iSup₂_le fun y hy => ?_
  refine le_trans ?_
    (le_iSup₂ (f := fun y _ => ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖) y hy)
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_rev, norm_sub_rev (cmeGen m n p fh y)]
  exact norm_ballClip_sub_le_gen hR (cmeGen m n p (fhK K) y) (cmeGen m n p fh y)
    (norm_cmeGen_le_of_support_in_ball m n p hp R fh hfhpdf hsupp y)

/-- **Full-vector `L^q` convergence of the radially clipped general CME**: for any
`IsProbLikelihood m n p`, if `fh` is supported in `closedBall 0 R` and `fhK → fh` in weighted
`L¹`, then `E‖ballClip R (ĥ^{(K)}(Y)) − ĥ(Y)‖^q → 0` for every integer `q ≥ 1`. -/
public theorem clipped_cme_Lpow_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    {q : ℕ} (hq : 1 ≤ q) :
    Tendsto
      (fun K =>
        ∫ y, ‖ballClip R (cmeGen m n p (fhK K) y) - cmeGen m n p fh y‖ ^ q ∂(obsLawGen m n p fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLawGen m n p fh) :=
    isProbabilityMeasure_obsLawGen m n p hp fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_gen R fh hfhpdf hsupp 1
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_gen fh hfhpdf hfmom fhK hfhKpdf hw)
  have hcme_cont := continuous_cmeGen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip_gen hR
  have htend_shift :
    Tendsto
      (fun k =>
        ∫ y, ‖ballClip R (cmeGen m n p (fhK (k + K_mom)) y) - cmeGen m n p fh y‖ ^
          q ∂(obsLawGen m n p fh))
      atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLawGen m n p fh) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * R) ^ q) ?_
      (integrable_const ((2 * R) ^ q)) ?_ ?_
    · intro k
      have hcK := continuous_cmeGen m n p hp.toIsLikelihoodKernel (fhK (k + K_mom))
        (hfhKpdf (k + K_mom)) (hK_mom (k + K_mom) (Nat.le_add_left K_mom k))
      exact (((hclip_cont.comp hcK).sub hcme_cont).norm.pow q).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      have h1 : ‖ballClip R (cmeGen m n p (fhK (k + K_mom)) y)‖ ≤ R := norm_ballClip_le_gen hR _
      have h2 : ‖cmeGen m n p fh y‖ ≤ R :=
        norm_cmeGen_le_of_support_in_ball m n p hp.toIsLikelihoodKernel R fh hfhpdf hsupp y
      have hsub : ‖ballClip R (cmeGen m n p (fhK (k + K_mom)) y) - cmeGen m n p fh y‖ ≤ 2 * R := by
        linarith [norm_sub_le (ballClip R (cmeGen m n p (fhK (k + K_mom)) y)) (cmeGen m n p fh y)]
      exact pow_le_pow_left₀ (norm_nonneg _) hsub q
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_Gen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom fhK
        hfhKpdf hw y
      have hpt_shift := hpt.comp (tendsto_add_atTop_nat K_mom)
      have hpt_pow :
        Tendsto (fun k => ‖cmeGen m n p (fhK (k + K_mom)) y - cmeGen m n p fh y‖ ^ q)
          atTop (𝓝 0) := by
        have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
        simpa only [Function.comp_def, zero_pow hq_ne] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hpt_shift).pow q
      refine squeeze_zero (fun _ => pow_nonneg (norm_nonneg _) q) (fun k => ?_) hpt_pow
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_ballClip_sub_le_gen hR (cmeGen m n p (fhK (k + K_mom)) y) (cmeGen m n p fh y)
          (norm_cmeGen_le_of_support_in_ball m n p hp.toIsLikelihoodKernel R fh hfhpdf hsupp y)) q
  exact (tendsto_add_atTop_iff_nat K_mom).mp htend_shift

/-- **Asymptotic MSE optimality of the radially clipped general CME**: for any
`IsProbLikelihood m n p`, if `fh` is supported in `closedBall 0 R` and `fhK → fh` in weighted
`L¹`, then the MSE of `ballClip R ∘ ĥ^{(K)}` converges to the optimal MMSE of `ĥ`. -/
public theorem clipped_cme_mse_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K => ∫ q, ‖ballClip R (cmeGen m n p (fhK K) q.2) - q.1‖ ^ 2 ∂(jointLawGen m n p fh))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))) := by
  have : IsProbabilityMeasure (obsLawGen m n p fh) :=
    isProbabilityMeasure_obsLawGen m n p hp fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_gen R fh hfhpdf hsupp 1
  have hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume :=
    integrable_norm_pow_of_support_in_ball_gen R fh hfhpdf hsupp 2
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_gen fh hfhpdf hfmom fhK hfhKpdf hw)
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip_gen hR
  have hev :
    (fun K => ∫ q, ‖ballClip R (cmeGen m n p (fhK K) q.2) - q.1‖ ^ 2 ∂(jointLawGen m n p fh)) =ᶠ[atTop]
      fun K =>
      (∫ y, ‖ballClip R (cmeGen m n p (fhK K) y) - cmeGen m n p fh y‖ ^ 2 ∂(obsLawGen m n p fh)) +
        ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh) := by
    refine Filter.eventually_atTop.mpr ⟨K_mom, fun K hK => ?_⟩
    have hcK := continuous_cmeGen m n p hp.toIsLikelihoodKernel (fhK K) (hfhKpdf K) (hK_mom K hK)
    have hg_meas :
      AEStronglyMeasurable (fun y => ballClip R (cmeGen m n p (fhK K) y)) (obsLawGen m n p fh) :=
      (hclip_cont.comp hcK).aestronglyMeasurable
    have hg_L2 :
      Integrable (fun y => ‖ballClip R (cmeGen m n p (fhK K) y)‖ ^ 2) (obsLawGen m n p fh) :=
      (integrable_const (R ^ 2)).mono' (hg_meas.norm.pow 2)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_ballClip_le_gen hR _) 2)
    exact cme_excess_mse_Gen m n p hp fh hfhpdf hfmom hfmom2
      (fun y => ballClip R (cmeGen m n p (fhK K) y)) hg_meas hg_L2
  have hL2 := clipped_cme_Lpow_Gen m n p hp R hR fh hfhpdf hsupp fhK hfhKpdf hw (q := 2) (by norm_num)
  have hsum :
    Tendsto
      (fun K =>
        (∫ y, ‖ballClip R (cmeGen m n p (fhK K) y) - cmeGen m n p fh y‖ ^ 2 ∂(obsLawGen m n p fh)) +
          ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

end ClippedGen

/-! ## Concrete Instantiations -/

section ConcreteInstantiations

/-- **General additive non-Gaussian noise instantiation**: for any continuous, strictly positive,
uniformly bounded PDF `ρ` on `ℝ^m` (covering GMM, Laplace, Student-`t`, Cauchy, etc.) and any
measurable observation operator `Φ : ℝ^n → ℝ^m`, `p(y, h) = ρ(y − Φ h)` is a normalized
likelihood kernel (`IsProbLikelihood`). -/
public theorem isProbLikelihood_additiveNoise (m n : ℕ)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hρ_pdf : IsPdf ρ)
    (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ z, 0 < ρ z)
    (hρ_bdd : ∃ c₀ > 0, ∀ z, ρ z ≤ c₀)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hΦ : Measurable Φ) :
    IsProbLikelihood m n (additiveNoiseDens m n ρ Φ) where
  pos := fun y h => hρ_pos (y - Φ h)
  bounded := by
    obtain ⟨c₀, hc₀, hle⟩ := hρ_bdd
    exact ⟨c₀, hc₀, fun y h => hle (y - Φ h)⟩
  measurable := hρ_cont.measurable.comp (measurable_snd.sub (hΦ.comp measurable_fst))
  continuous_y := fun h => hρ_cont.comp (continuous_id.sub continuous_const)
  lintegral_one := fun h => by
    have hshift := MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (ρ z)) (Φ h)
    calc
      ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (additiveNoiseDens m n ρ Φ y h) ∂volume =
          ∫⁻ z : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (ρ z) ∂volume := hshift
      _ = ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin m), ρ z ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hρ_pdf)
          (Filter.Eventually.of_forall hρ_pdf.1)).symm
      _ = 1 := by rw [hρ_pdf.2, ENNReal.ofReal_one]

private theorem measurable_matrix_det (m : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ => A.det) := by
  simp only [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact (Finset.measurable_prod _ fun i _ =>
    (measurable_pi_apply i).comp (measurable_pi_apply (σ i))).const_smul _

private theorem measurable_matrix_inv (m : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ => A⁻¹) := by
  have hmeas_det := measurable_matrix_det m
  have hmeas_adj : Measurable (fun A : Matrix (Fin m) (Fin m) ℝ => A.adjugate) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    simp only [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ => ?_
    refine (Finset.measurable_prod _ fun k _ => ?_).const_smul _
    by_cases hk : σ k = j
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]
      exact (measurable_pi_apply k).comp (measurable_pi_apply (σ k))
  have h_eq : (fun A : Matrix (Fin m) (Fin m) ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h_eq]
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact hmeas_det.inv.mul (measurable_pi_iff.mp (measurable_pi_iff.mp hmeas_adj i) j)

/-- **Heteroscedastic Gaussian noise instantiation**: for any measurable observation operator
`Φ : ℝ^n → ℝ^m` and measurable positive-definite covariance field `S : ℝ^n → Matrix (Fin m) (Fin m) ℝ`
with determinant uniformly bounded below by `δ > 0`, `p(y, h) = N(y − Φ h; 0, S(h))` is a
normalized likelihood kernel (`IsProbLikelihood`). -/
public theorem isProbLikelihood_heteroscedasticGaussian (m n : ℕ)
    (S : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hS : ∀ h, (S h).PosDef)
    (hS_meas : Measurable S)
    (δ : ℝ) (hδ : 0 < δ) (hdet_lb : ∀ h, δ ≤ (S h).det)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hΦ : Measurable Φ) :
    IsProbLikelihood m n (heteroscedasticGaussianDens m n S hS Φ) where
  pos := fun y h => by
    have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have hSqrtpos : 0 < Real.sqrt (S h).det := Real.sqrt_pos.mpr (hS h).det_pos
    simp only [heteroscedasticGaussianDens]
    rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) (S h) (hS h) (y - Φ h)]
    exact mul_pos (inv_pos.mpr (mul_pos h2pi hSqrtpos)) (Real.exp_pos _)
  bounded := by
    refine ⟨((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt δ)⁻¹, by positivity, fun y h => ?_⟩
    simp only [heteroscedasticGaussianDens]
    refine le_trans (multivariateGaussianPDF_le_const m (0 : Fin m → ℝ) (S h) (hS h) (y - Φ h)) ?_
    have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt (S h).det := Real.sqrt_le_sqrt (hdet_lb h)
    have hmul_pos : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt δ :=
      mul_pos h2pi (Real.sqrt_pos.mpr hδ)
    exact inv_anti₀ hmul_pos (mul_le_mul_of_nonneg_left hsqrt_le h2pi.le)
  measurable := by
    have hS_fst : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => S q.1) :=
      hS_meas.comp measurable_fst
    have hSinv : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => (S q.1)⁻¹) :=
      (measurable_matrix_inv m).comp hS_fst
    have hdet : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => (S q.1).det) :=
      (measurable_matrix_det m).comp hS_fst
    have hd : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => q.2 - Φ q.1) :=
      measurable_snd.sub (hΦ.comp measurable_fst)
    have hd_coord : ∀ j : Fin m,
        Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => (q.2 - Φ q.1).ofLp j) :=
      fun j => ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ))).measurable.comp hd
    have hSinv_entry : ∀ i j : Fin m,
        Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => (S q.1)⁻¹ i j) :=
      fun i j => measurable_pi_iff.mp (measurable_pi_iff.mp hSinv i) j
    have hquad : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ((S q.1)⁻¹ *ᵥ (q.2 - Φ q.1).ofLp) ⬝ᵥ (q.2 - Φ q.1).ofLp) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.measurable_sum _ fun i _ => ?_
      refine (Finset.measurable_sum _ fun j _ => ?_).mul (hd_coord i)
      exact (hSinv_entry i j).mul (hd_coord j)
    have hnorm : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (S q.1).det)⁻¹) :=
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp hdet)).inv
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        heteroscedasticGaussianDens m n S hS Φ q.2 q.1) =
        fun q => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt (S q.1).det)⁻¹ *
          Real.exp (-(((S q.1)⁻¹ *ᵥ (q.2 - Φ q.1).ofLp) ⬝ᵥ (q.2 - Φ q.1).ofLp / 2)) := by
      funext q
      simp only [heteroscedasticGaussianDens]
      rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) (S q.1) (hS q.1) (q.2 - Φ q.1)]
      simp only [sub_zero]
    rw [heq]
    exact hnorm.mul (Real.continuous_exp.measurable.comp ((hquad.div_const 2).neg))
  continuous_y := fun h =>
    (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) (S h) (hS h)).comp
      (continuous_id.sub continuous_const)
  lintegral_one := fun h => by
    have hshift := MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) z)) (Φ h)
    have hint1 :
      ∫ z : EuclideanSpace ℝ (Fin m),
        multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) z ∂volume = 1 := by
      simpa using integral_multivariateGaussianPDF_one m (0 : EuclideanSpace ℝ (Fin m)) (S h) (hS h)
    have hinteg :
      Integrable (fun z : EuclideanSpace ℝ (Fin m) =>
        multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) z) volume :=
      Integrable.of_integral_ne_zero (by rw [hint1]; norm_num)
    have hnn : ∀ z : EuclideanSpace ℝ (Fin m),
        0 ≤ multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) z := fun z => by
      rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) (S h) (hS h) z]
      have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
      have hSqrtpos : 0 < Real.sqrt (S h).det := Real.sqrt_pos.mpr (hS h).det_pos
      exact mul_nonneg (inv_nonneg.mpr (mul_pos h2pi hSqrtpos).le) (Real.exp_pos _).le
    calc
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (heteroscedasticGaussianDens m n S hS Φ y h) ∂volume =
          ∫⁻ z : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) z) ∂volume :=
        hshift
      _ = ENNReal.ofReal
            (∫ z : EuclideanSpace ℝ (Fin m),
              multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) z ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hnn)).symm
      _ = 1 := by rw [hint1, ENNReal.ofReal_one]

/-- **Homoscedastic nonlinear Gaussian instantiation**: `noiseDensNL` is a special case of
`IsProbLikelihood` (via constant covariance `S`). -/
public theorem isProbLikelihood_noiseDensNL (m n : ℕ)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ) :
    IsProbLikelihood m n (noiseDensNL m n S hS Φ) :=
  isProbLikelihood_heteroscedasticGaussian m n (fun _ => S) (fun _ => hS) measurable_const
    S.det hS.det_pos (fun _ => le_rfl) Φ hΦ

end ConcreteInstantiations
