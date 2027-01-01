module

public import Definitions
public import Main
public import GeneralLikelihood
public import WeightedL1ApproxByGMM
public import UniformApproxByGMM

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped Matrix MatrixOrder ENNReal

/-!
# Joint Prior & Likelihood Stability and GMM-Prior + GMM-Noise Universality (Workstream 3)

This module proves:
1. **Two-argument CME stability** (`cme_uniform_balls_joint_Gen`, `clipped_cme_uniform_balls_joint_Gen`,
   `clipped_cme_Lpow_joint_Gen`, `clipped_cme_mse_joint_Gen`): if `fhK → fh` in weighted `L¹`
   **and** `pK → p` uniformly on `ℝ^m × ℝ^n`, then `cmeGen (pK K) (fhK K) → cmeGen p fh`
   locally uniformly on every closed ball (and, with radial clipping for bounded-support `fh`,
   in full-vector `L^q` and MSE).
2. **End-to-end GMM-prior + GMM-noise universality** (`gmm_joint_cme_uniform_balls`,
   `gmm_joint_clipped_cme_uniform_balls`, `gmm_joint_clipped_cme_Lpow`,
   `gmm_joint_clipped_cme_mse`, and their explicit linear-observation specializations
   `gmm_joint_linear_cme_uniform_balls`, `gmm_joint_linear_clipped_cme_Lpow`,
   `gmm_joint_linear_clipped_cme_mse`): for any continuous, strictly positive `C₀` noise PDF `ρ`
   and measurable prior PDF `f`, approximating `f` by `gmmPriorSeq` (in `L¹_w`) and `ρ` by
   `gmm_density_uniform` (uniformly) yields a sequence of finite GMM priors and finite GMM noise
   densities whose induced CMEs converge to the true CME. For linear observations `Y = A H + N`,
   `(H, Y)` is a finite mixture of Gaussians, so every approximating CME is in exact closed form.
-/

section Helpers

private theorem tendsto_iSup_ofReal_of_eventually_le_joint {E : Type*} {F : Type*}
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

private theorem weighted_diff_integrable_joint (n : ℕ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hwK : ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |u h - v h|) ∂volume < ⊤) :
    Integrable (fun h => (1 + ‖h‖) * |u h - v h|) volume := by
  classical
  have huM : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  have hvM : AEStronglyMeasurable v volume := hv.aestronglyMeasurable
  have hgnneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ (1 + ‖h‖) * |u h - v h| := fun h =>
    mul_nonneg (by positivity) (abs_nonneg _)
  have hfm : AEStronglyMeasurable (fun h => (1 + ‖h‖) * |u h - v h|) volume := by fun_prop
  have hmemLp : MemLp (fun h => (1 + ‖h‖) * |u h - v h|) 1 volume := by
    rw [memLp_iff, eLpNorm_one_eq_lintegral_enorm hfm]
    have h2 :
      ∫⁻ x, ‖(fun h => (1 + ‖h‖) * |u h - v h|) x‖ₑ ∂volume =
        ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) * |u x - v x|) ∂volume :=
      lintegral_congr_ae (Filter.Eventually.of_forall fun x => Real.enorm_eq_ofReal (hgnneg x))
    rw [h2]; exact lt_of_lt_of_le hwK le_top
  exact memLp_one_iff_integrable.mp hmemLp

private theorem eventually_integrable_norm_mul_of_hw_joint {n : ℕ}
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
  have hdiff_int : Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
    weighted_diff_integrable_joint n fh (fhK K) (integrable_of_isPdf hfhpdf)
      (integrable_of_isPdf (hfhKpdf K)) (lt_trans (hK₀ K hK) ENNReal.ofReal_lt_top)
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

private theorem integrable_norm_pow_of_support_in_ball_joint {n : ℕ} (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0) (q : ℕ) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * f h) volume := by
  have hint := integrable_of_isPdf hf
  refine (hint.const_mul (R ^ q)).mono'
    ((continuous_norm.pow q).aestronglyMeasurable.mul hint.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg h) q) (hf.1 h))]
  by_cases hh : ‖h‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg h) hh q) (hf.1 h)
  · rw [hsupp h (lt_of_not_ge hh), mul_zero, mul_zero]

private theorem norm_ballClip_le_joint {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) : ‖ballClip R x‖ ≤ R := by
  unfold ballClip
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

private theorem norm_ballClip_sub_le_joint {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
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

private theorem continuous_ballClip_joint {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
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
      simp [ballClip, le_of_lt hz]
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

private theorem norm_cmeGen_le_of_support_in_ball_joint (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p) (R : ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (y : EuclideanSpace ℝ (Fin m)) : ‖cmeGen m n p fh y‖ ≤ R := by
  unfold cmeGen
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hfy_pos : 0 < fyPDFGen m n p fh y := fy_pos_Gen m n p hp fh hfhpdf y
  have hmeas_h : Measurable (fun h : EuclideanSpace ℝ (Fin n) => p y h) :=
    hp.measurable.comp (measurable_id.prodMk measurable_const)
  have hpost_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) => p y h * fh h) volume := by
    have hpm : AEStronglyMeasurable (fun h => p y h * fh h) volume :=
      (hmeas_h.aemeasurable.mul
        (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine ((integrable_of_isPdf hfhpdf).const_mul c₀).mono' hpm
      (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.pos y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (hp_le y h) (hfhpdf.1 h)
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

end Helpers

/-! ## Two-Argument Stability (Joint Prior + Likelihood Convergence) -/

section JointStability

private theorem integrable_likelihood_mul_pdf_joint {m n : ℕ}
    {p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsLikelihoodKernel m n p) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => p y h * f h) volume := by
  obtain ⟨c₀, _, hp_le⟩ := hp.bounded
  have hmeas_h : Measurable (fun h : EuclideanSpace ℝ (Fin n) => p y h) :=
    hp.measurable.comp (measurable_id.prodMk measurable_const)
  have hprodM : AEStronglyMeasurable (fun h => p y h * f h) volume :=
    (hmeas_h.aemeasurable.mul
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine Integrable.mono' ((integrable_of_isPdf hf).smul c₀) hprodM
    (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.pos y h).le (hf.1 h))]
  exact mul_le_mul_of_nonneg_right (hp_le y h) (hf.1 h)

private theorem abs_fyPDFGen_sub_le_of_unif {m n : ℕ}
    (p q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p) (hq : IsLikelihoodKernel m n q)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (δ : ℝ) (_hδ : 0 ≤ δ) (hdiff : ∀ y h, |p y h - q y h| ≤ δ)
    (y : EuclideanSpace ℝ (Fin m)) :
    |fyPDFGen m n p f y - fyPDFGen m n q f y| ≤ δ := by
  have hIp := integrable_likelihood_mul_pdf_joint hp f hf y
  have hIq := integrable_likelihood_mul_pdf_joint hq f hf y
  calc
    |fyPDFGen m n p f y - fyPDFGen m n q f y| =
        |∫ h, (p y h * f h - q y h * f h) ∂volume| := by
      simp only [fyPDFGen]; rw [integral_sub hIp hIq]
    _ ≤ ∫ h, |p y h * f h - q y h * f h| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ h, δ * f h ∂volume := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        ((integrable_of_isPdf hf).const_mul δ) (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      rw [← sub_mul, abs_mul, abs_of_nonneg (hf.1 h)]
      exact mul_le_mul_of_nonneg_right (hdiff y h) (hf.1 h)
    _ = δ * ∫ h, f h ∂volume := integral_const_mul _ _
    _ = δ := by rw [hf.2, mul_one]

private theorem norm_cmeGen_sub_likelihood_le {m n : ℕ}
    (p q : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p) (hq : IsLikelihoodKernel m n q)
    (c₀ : ℝ) (_hc₀ : 0 < c₀) (hp_le : ∀ y h, p y h ≤ c₀)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (δ : ℝ) (hδ : 0 ≤ δ) (hdiff : ∀ y h, |p y h - q y h| ≤ δ)
    (y : EuclideanSpace ℝ (Fin m))
    (m_lb : ℝ) (hm_lb : 0 < m_lb)
    (hfy_p : m_lb ≤ fyPDFGen m n p f y) (hfy_q : m_lb ≤ fyPDFGen m n q f y) :
    ‖cmeGen m n q f y - cmeGen m n p f y‖ ≤
      δ * ((1 / m_lb) + c₀ / (m_lb * m_lb)) * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume := by
  have hfy_p_pos : 0 < fyPDFGen m n p f y := lt_of_lt_of_le hm_lb hfy_p
  have hfy_q_pos : 0 < fyPDFGen m n q f y := lt_of_lt_of_le hm_lb hfy_q
  have hI1 := cme_integrable_Gen m n q hq f hf y hfmom
  have hI2 := cme_integrable_Gen m n p hp f hf y hfmom
  have hmeas_p : Measurable (fun h : EuclideanSpace ℝ (Fin n) => p y h) :=
    hp.measurable.comp (measurable_id.prodMk measurable_const)
  have hmeas_q : Measurable (fun h : EuclideanSpace ℝ (Fin n) => q y h) :=
    hq.measurable.comp (measurable_id.prodMk measurable_const)
  have hpost_p : Integrable (fun h : EuclideanSpace ℝ (Fin n) => (p y h * f h) • h) volume := by
    have hfm : AEStronglyMeasurable (fun h => (p y h * f h) • h) volume :=
      ((hmeas_p.aemeasurable.mul
        (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).smul
        measurable_id.aemeasurable).aestronglyMeasurable
    refine Integrable.mono' (hfmom.const_mul c₀) hfm (Filter.Eventually.of_forall fun h => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.pos y h).le (hf.1 h))]
    calc
      p y h * f h * ‖h‖ = p y h * (‖h‖ * f h) := by ring
      _ ≤ c₀ * (‖h‖ * f h) :=
        mul_le_mul_of_nonneg_right (hp_le y h) (mul_nonneg (norm_nonneg _) (hf.1 h))
  have hpost_diff : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ((q y h - p y h) * f h) • h)
      volume := by
    have hfm : AEStronglyMeasurable (fun h => ((q y h - p y h) * f h) • h) volume :=
      (((hmeas_q.sub hmeas_p).aemeasurable.mul
        (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).smul
        measurable_id.aemeasurable).aestronglyMeasurable
    refine Integrable.mono' (hfmom.const_mul δ) hfm (Filter.Eventually.of_forall fun h => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 h), abs_sub_comm]
    calc
      |p y h - q y h| * f h * ‖h‖ = |p y h - q y h| * (‖h‖ * f h) := by ring
      _ ≤ δ * (‖h‖ * f h) :=
        mul_le_mul_of_nonneg_right (hdiff y h) (mul_nonneg (norm_nonneg _) (hf.1 h))
  have hdecomp :
    cmeGen m n q f y - cmeGen m n p f y =
      (1 / fyPDFGen m n q f y) • ∫ h, ((q y h - p y h) * f h) • h ∂volume +
        ((fyPDFGen m n p f y - fyPDFGen m n q f y) /
          (fyPDFGen m n q f y * fyPDFGen m n p f y)) • ∫ h, (p y h * f h) • h ∂volume := by
    have hIa' : Integrable (fun h => (1 / fyPDFGen m n q f y) • (((q y h - p y h) * f h) • h))
        volume :=
      (hpost_diff.smul (1 / fyPDFGen m n q f y)).congr (Filter.Eventually.of_forall fun _ => rfl)
    have hIb' :
      Integrable (fun h => ((fyPDFGen m n p f y - fyPDFGen m n q f y) /
        (fyPDFGen m n q f y * fyPDFGen m n p f y)) • ((p y h * f h) • h)) volume :=
      (hpost_p.smul ((fyPDFGen m n p f y - fyPDFGen m n q f y) /
        (fyPDFGen m n q f y * fyPDFGen m n p f y))).congr (Filter.Eventually.of_forall fun _ => rfl)
    calc
      cmeGen m n q f y - cmeGen m n p f y =
          ∫ h, (((q y h * f h) / fyPDFGen m n q f y) • h -
            ((p y h * f h) / fyPDFGen m n p f y) • h) ∂volume :=
        (integral_sub hI1 hI2).symm
      _ = ∫ h, ((1 / fyPDFGen m n q f y) • (((q y h - p y h) * f h) • h) +
            ((fyPDFGen m n p f y - fyPDFGen m n q f y) /
              (fyPDFGen m n q f y * fyPDFGen m n p f y)) • ((p y h * f h) • h)) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        have hscal :
          (q y h * f h) / fyPDFGen m n q f y - (p y h * f h) / fyPDFGen m n p f y =
            (1 / fyPDFGen m n q f y) * ((q y h - p y h) * f h) +
              ((fyPDFGen m n p f y - fyPDFGen m n q f y) /
                (fyPDFGen m n q f y * fyPDFGen m n p f y)) * (p y h * f h) := by
          have h1 := hfy_q_pos.ne'
          have h2 := hfy_p_pos.ne'
          field_simp; ring
        rw [← sub_smul, hscal, add_smul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
      _ = (1 / fyPDFGen m n q f y) • ∫ h, ((q y h - p y h) * f h) • h ∂volume +
            ((fyPDFGen m n p f y - fyPDFGen m n q f y) /
              (fyPDFGen m n q f y * fyPDFGen m n p f y)) • ∫ h, (p y h * f h) • h ∂volume := by
        rw [integral_add hIa' hIb', integral_smul, integral_smul]
  have hM_nn : 0 ≤ ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume :=
    integral_nonneg fun h => mul_nonneg (norm_nonneg _) (hf.1 h)
  have hN1 : ‖∫ h, ((q y h - p y h) * f h) • h ∂volume‖ ≤
      δ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume := by
    calc
      ‖∫ h, ((q y h - p y h) * f h) • h ∂volume‖ ≤
          ∫ h, ‖((q y h - p y h) * f h) • h‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ h, δ * (‖h‖ * f h) ∂volume := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hfmom.const_mul δ) (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.1 h), abs_sub_comm]
        calc
          |p y h - q y h| * f h * ‖h‖ = |p y h - q y h| * (‖h‖ * f h) := by ring
          _ ≤ δ * (‖h‖ * f h) :=
            mul_le_mul_of_nonneg_right (hdiff y h) (mul_nonneg (norm_nonneg _) (hf.1 h))
      _ = δ * ∫ h, ‖h‖ * f h ∂volume := integral_const_mul _ _
  have hN2 : ‖∫ h, (p y h * f h) • h ∂volume‖ ≤
      c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume := by
    calc
      ‖∫ h, (p y h * f h) • h ∂volume‖ ≤ ∫ h, ‖(p y h * f h) • h‖ ∂volume :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ h, c₀ * (‖h‖ * f h) ∂volume := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hfmom.const_mul c₀) (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.pos y h).le (hf.1 h))]
        calc
          p y h * f h * ‖h‖ = p y h * (‖h‖ * f h) := by ring
          _ ≤ c₀ * (‖h‖ * f h) :=
            mul_le_mul_of_nonneg_right (hp_le y h) (mul_nonneg (norm_nonneg _) (hf.1 h))
      _ = c₀ * ∫ h, ‖h‖ * f h ∂volume := integral_const_mul _ _
  have hT1 :
    ‖(1 / fyPDFGen m n q f y) • ∫ h, ((q y h - p y h) * f h) • h ∂volume‖ ≤
      (1 / m_lb) * (δ * ∫ h, ‖h‖ * f h ∂volume) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hfy_q_pos)]
    have hinv : 1 / fyPDFGen m n q f y ≤ 1 / m_lb :=
      (div_le_div_iff_of_pos_left one_pos hfy_q_pos hm_lb).mpr hfy_q
    exact mul_le_mul hinv hN1 (norm_nonneg _) (div_pos one_pos hm_lb).le
  have hT2 :
    ‖((fyPDFGen m n p f y - fyPDFGen m n q f y) /
        (fyPDFGen m n q f y * fyPDFGen m n p f y)) • ∫ h, (p y h * f h) • h ∂volume‖ ≤
      (δ / (m_lb * m_lb)) * (c₀ * ∫ h, ‖h‖ * f h ∂volume) := by
    have hden_pos : 0 < fyPDFGen m n q f y * fyPDFGen m n p f y := mul_pos hfy_q_pos hfy_p_pos
    have hden_lb : m_lb * m_lb ≤ fyPDFGen m n q f y * fyPDFGen m n p f y :=
      mul_le_mul hfy_q hfy_p hm_lb.le hfy_q_pos.le
    have hΔ := abs_fyPDFGen_sub_le_of_unif p q hp hq f hf δ hδ hdiff y
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hfrac :
      |fyPDFGen m n p f y - fyPDFGen m n q f y| / (fyPDFGen m n q f y * fyPDFGen m n p f y) ≤
        δ / (m_lb * m_lb) := by
      calc
        |fyPDFGen m n p f y - fyPDFGen m n q f y| / (fyPDFGen m n q f y * fyPDFGen m n p f y) ≤
            δ / (fyPDFGen m n q f y * fyPDFGen m n p f y) :=
          div_le_div_of_nonneg_right hΔ hden_pos.le
        _ ≤ δ / (m_lb * m_lb) :=
          div_le_div_of_nonneg_left hδ (mul_pos hm_lb hm_lb) hden_lb
    exact mul_le_mul hfrac hN2 (norm_nonneg _) (div_nonneg hδ (mul_pos hm_lb hm_lb).le)
  rw [hdecomp]
  refine le_trans (norm_add_le _ _) ?_
  calc
    ‖(1 / fyPDFGen m n q f y) • ∫ h, ((q y h - p y h) * f h) • h ∂volume‖ +
        ‖((fyPDFGen m n p f y - fyPDFGen m n q f y) /
          (fyPDFGen m n q f y * fyPDFGen m n p f y)) • ∫ h, (p y h * f h) • h ∂volume‖ ≤
        (1 / m_lb) * (δ * ∫ h, ‖h‖ * f h ∂volume) +
          (δ / (m_lb * m_lb)) * (c₀ * ∫ h, ‖h‖ * f h ∂volume) := add_le_add hT1 hT2
    _ = δ * ((1 / m_lb) + c₀ / (m_lb * m_lb)) * ∫ h, ‖h‖ * f h ∂volume := by ring

/-- **Two-argument locally uniform CME stability**: if `fhK → fh` in weighted `L¹` and
`pK → p` uniformly on `ℝ^m × ℝ^n`, then `cmeGen (pK K) (fhK K) → cmeGen p fh` uniformly
on every closed ball `closedBall 0 r`. -/
public theorem cme_uniform_balls_joint_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (pK : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hpK : ∀ K, IsLikelihoodKernel m n (pK K))
    (hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h, |p y h - pK K y h| ≤ ε)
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
          ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y‖)
      atTop (𝓝 0) := by
  classical
  obtain ⟨c₀, hc₀, hp_le⟩ := hp.bounded
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :=
    ProperSpace.isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y₀, _, hy₀min⟩ := hcomp.exists_isMinOn hne (fy_cont_Gen m n p hp fh hfhpdf).continuousOn
  set m' : ℝ := fyPDFGen m n p fh y₀
  have hm'_pos : 0 < m' := fy_pos_Gen m n p hp fh hfhpdf y₀
  have hmin : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r, m' ≤ fyPDFGen m n p fh y :=
    fun y hy => isMinOn_iff.mp hy₀min y hy
  set m_lb : ℝ := m' / 2
  have hm_lb_pos : 0 < m_lb := div_pos hm'_pos two_pos
  set M_f : ℝ := ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume
  have hMf_nn : 0 ≤ M_f := integral_nonneg fun h => mul_nonneg (norm_nonneg _) (hfhpdf.1 h)
  set C_joint : ℝ := ((1 / m_lb) + c₀ / (m_lb * m_lb)) * (M_f + 1)
  have hCj_pos : 0 < C_joint := by positivity
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_joint fh hfhpdf hfmom fhK hfhKpdf hw)
  set δ_w : ℝ := min 1 (m' / (4 * c₀))
  have hδw_pos : 0 < δ_w := lt_min one_pos (div_pos hm'_pos (by positivity))
  obtain ⟨K_w, hK_w⟩ := hw δ_w hδw_pos
  have hunif_prior := cme_uniform_balls_eps_Gen m n p hp fh hfhpdf hfmom fhK hfhKpdf hw r hr
  refine tendsto_iSup_ofReal_of_eventually_le_joint
    (fun K y => cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y) fun ε hε => ?_
  obtain ⟨K_a, hK_a⟩ := hunif_prior (ε / 2) (half_pos hε)
  set δ_p : ℝ := min (m' / 4) (ε / (2 * C_joint))
  have hδp_pos : 0 < δ_p := lt_min (div_pos hm'_pos (by norm_num)) (div_pos hε (by positivity))
  obtain ⟨K_p, hK_p⟩ := hp_unif δ_p hδp_pos
  set K_all : ℕ := max (max K_mom K_w) (max K_a K_p)
  filter_upwards [Filter.eventually_ge_atTop K_all] with K hK
  have hKm : K_mom ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKw : K_w ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKa : K_a ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hKp : K_p ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hintW : Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
    weighted_diff_integrable_joint n fh (fhK K) (integrable_of_isPdf hfhpdf)
      (integrable_of_isPdf (hfhKpdf K)) (lt_trans (hK_w K hKw) ENNReal.ofReal_lt_top)
  have hW_le : ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ δ_w := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
        hintW.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hδw_pos.le (hK_w K hKw).le
  have hmomK_le : ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fhK K h ∂volume ≤ M_f + 1 := by
    calc
      ∫ h, ‖h‖ * fhK K h ∂volume ≤
          ∫ h, (‖h‖ * fh h + (1 + ‖h‖) * |fh h - fhK K h|) ∂volume := by
        refine integral_mono (hK_mom K hKm) (hfmom.add hintW) fun h => ?_
        have h1 : fhK K h ≤ fh h + |fh h - fhK K h| := by
          have := neg_abs_le (fh h - fhK K h); linarith
        have h2 : ‖h‖ * fhK K h ≤ ‖h‖ * fh h + ‖h‖ * |fh h - fhK K h| := by
          calc
            ‖h‖ * fhK K h ≤ ‖h‖ * (fh h + |fh h - fhK K h|) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = ‖h‖ * fh h + ‖h‖ * |fh h - fhK K h| := by ring
        have h3 : ‖h‖ * |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
        linarith
      _ = M_f + ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume := integral_add hfmom hintW
      _ ≤ M_f + 1 := by linarith [min_le_left (1 : ℝ) (m' / (4 * c₀))]
  refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
  have hΔfy_prior : |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| ≤ m' / 4 := by
    have hIp := integrable_likelihood_mul_pdf_joint hp fh hfhpdf y
    have hIpK := integrable_likelihood_mul_pdf_joint hp (fhK K) (hfhKpdf K) y
    calc
      |fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y| =
          |∫ h, (p y h * fh h - p y h * fhK K h) ∂volume| := by
        simp only [fyPDFGen]; rw [integral_sub hIp hIpK]
      _ ≤ ∫ h, |p y h * fh h - p y h * fhK K h| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ h, c₀ * ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hintW.const_mul c₀) (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp.pos y h).le]
        have h1 : |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| := by
          have : (1 : ℝ) ≤ 1 + ‖h‖ := by linarith [norm_nonneg h]
          nlinarith [abs_nonneg (fh h - fhK K h)]
        exact mul_le_mul (hp_le y h) h1 (abs_nonneg _) hc₀.le
      _ = c₀ * ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume := integral_const_mul _ _
      _ ≤ c₀ * (m' / (4 * c₀)) :=
        mul_le_mul_of_nonneg_left (le_trans hW_le (min_le_right _ _)) hc₀.le
      _ = m' / 4 := by field_simp
  have hfy_p_lb : 3 * m' / 4 ≤ fyPDFGen m n p (fhK K) y := by
    have h1 := hmin y hy
    have h2 := le_abs_self (fyPDFGen m n p fh y - fyPDFGen m n p (fhK K) y)
    linarith
  have hΔfy_lik : |fyPDFGen m n p (fhK K) y - fyPDFGen m n (pK K) (fhK K) y| ≤ m' / 4 :=
    le_trans (abs_fyPDFGen_sub_le_of_unif p (pK K) hp (hpK K) (fhK K) (hfhKpdf K) δ_p hδp_pos.le
      (hK_p K hKp) y) (min_le_left _ _)
  have hfy_pK_lb : m_lb ≤ fyPDFGen m n (pK K) (fhK K) y := by
    have h2 := le_abs_self (fyPDFGen m n p (fhK K) y - fyPDFGen m n (pK K) (fhK K) y)
    change m' / 2 ≤ fyPDFGen m n (pK K) (fhK K) y
    linarith
  have hstep1 : ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖ ≤ ε / 2 := hK_a K hKa y hy
  have hstep2 : ‖cmeGen m n (pK K) (fhK K) y - cmeGen m n p (fhK K) y‖ ≤ ε / 2 := by
    have hraw := norm_cmeGen_sub_likelihood_le p (pK K) hp (hpK K) c₀ hc₀ hp_le (fhK K)
      (hfhKpdf K) (hK_mom K hKm) δ_p hδp_pos.le (hK_p K hKp) y m_lb hm_lb_pos
      (by show m' / 2 ≤ fyPDFGen m n p (fhK K) y; linarith)
      hfy_pK_lb
    have hcoef_nn : 0 ≤ δ_p * ((1 / m_lb) + c₀ / (m_lb * m_lb)) := by positivity
    calc
      ‖cmeGen m n (pK K) (fhK K) y - cmeGen m n p (fhK K) y‖ ≤
          δ_p * ((1 / m_lb) + c₀ / (m_lb * m_lb)) *
            ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fhK K h ∂volume := hraw
      _ ≤ δ_p * ((1 / m_lb) + c₀ / (m_lb * m_lb)) * (M_f + 1) :=
        mul_le_mul_of_nonneg_left hmomK_le hcoef_nn
      _ = δ_p * C_joint := by simp only [C_joint]; ring
      _ ≤ (ε / (2 * C_joint)) * C_joint :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hCj_pos.le
      _ = ε / 2 := by field_simp
  have htri :
    ‖cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y‖ ≤
      ‖cmeGen m n p fh y - cmeGen m n p (fhK K) y‖ +
        ‖cmeGen m n (pK K) (fhK K) y - cmeGen m n p (fhK K) y‖ := by
    have heq :
      cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y =
        (cmeGen m n p fh y - cmeGen m n p (fhK K) y) -
          (cmeGen m n (pK K) (fhK K) y - cmeGen m n p (fhK K) y) := by abel
    rw [heq]; exact norm_sub_le _ _
  linarith

/-- Pointwise convergence everywhere for joint prior + likelihood approximation. -/
public theorem cme_tendsto_pointwise_joint_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (pK : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hpK : ∀ K, IsLikelihoodKernel m n (pK K))
    (hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h, |p y h - pK K y h| ≤ ε)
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
    Tendsto (fun K => cmeGen m n (pK K) (fhK K) y) atTop (𝓝 (cmeGen m n p fh y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set r : ℝ := ‖y‖ + 1
  have hr : 0 < r := by positivity
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hsup := cme_uniform_balls_joint_Gen m n p hp pK hpK hp_unif fh hfhpdf hfmom fhK hfhKpdf hw
    r hr
  have h0 :
    Tendsto (fun K => ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup (fun _ => bot_le)
      (fun K => le_iSup₂_of_le y hy_mem le_rfl)
  have h1 :
    Tendsto
      (fun K => ENNReal.toReal (ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y‖))
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) (by simp)).tendsto.comp h0
  have h2 :
    Tendsto (fun K => ‖cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y‖) atTop (𝓝 0) :=
    Tendsto.congr' (Filter.Eventually.of_forall fun K => by simp) h1
  simpa only [norm_sub_rev] using h2

/-- **Locally uniform convergence of the radially clipped joint CME** under simultaneous prior
and likelihood approximation. -/
public theorem clipped_cme_uniform_balls_joint_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsLikelihoodKernel m n p)
    (pK : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hpK : ∀ K, IsLikelihoodKernel m n (pK K))
    (hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h, |p y h - pK K y h| ≤ ε)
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
          ENNReal.ofReal ‖cmeGen m n p fh y - ballClip R (cmeGen m n (pK K) (fhK K) y)‖)
      atTop (𝓝 0) := by
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_joint R fh hfhpdf hsupp 1
  have hunif := cme_uniform_balls_joint_Gen m n p hp pK hpK hp_unif fh hfhpdf hfmom fhK hfhKpdf hw
    r hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ => bot_le) fun K => ?_
  refine iSup₂_le fun y hy => ?_
  refine le_trans ?_
    (le_iSup₂ (f := fun y _ => ENNReal.ofReal ‖cmeGen m n p fh y - cmeGen m n (pK K) (fhK K) y‖)
      y hy)
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_rev, norm_sub_rev (cmeGen m n p fh y)]
  exact norm_ballClip_sub_le_joint hR (cmeGen m n (pK K) (fhK K) y) (cmeGen m n p fh y)
    (norm_cmeGen_le_of_support_in_ball_joint m n p hp R fh hfhpdf hsupp y)

/-- **Full-vector `L^q` convergence of the radially clipped joint CME** under simultaneous prior
and likelihood approximation. -/
public theorem clipped_cme_Lpow_joint_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (pK : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hpK : ∀ K, IsLikelihoodKernel m n (pK K))
    (hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h, |p y h - pK K y h| ≤ ε)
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
        ∫ y,
          ‖ballClip R (cmeGen m n (pK K) (fhK K) y) - cmeGen m n p fh y‖ ^
            q ∂(obsLawGen m n p fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLawGen m n p fh) :=
    isProbabilityMeasure_obsLawGen m n p hp fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_joint R fh hfhpdf hsupp 1
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_joint fh hfhpdf hfmom fhK hfhKpdf hw)
  have hcme_cont := continuous_cmeGen m n p hp.toIsLikelihoodKernel fh hfhpdf hfmom
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip_joint hR
  have htend_shift :
    Tendsto
      (fun k =>
        ∫ y,
          ‖ballClip R (cmeGen m n (pK (k + K_mom)) (fhK (k + K_mom)) y) - cmeGen m n p fh y‖ ^
            q ∂(obsLawGen m n p fh))
      atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLawGen m n p fh) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * R) ^ q) ?_
      (integrable_const ((2 * R) ^ q)) ?_ ?_
    · intro k
      have hcK := continuous_cmeGen m n (pK (k + K_mom)) (hpK (k + K_mom)) (fhK (k + K_mom))
        (hfhKpdf (k + K_mom)) (hK_mom (k + K_mom) (Nat.le_add_left K_mom k))
      exact (((hclip_cont.comp hcK).sub hcme_cont).norm.pow q).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      have h1 : ‖ballClip R (cmeGen m n (pK (k + K_mom)) (fhK (k + K_mom)) y)‖ ≤ R :=
        norm_ballClip_le_joint hR _
      have h2 : ‖cmeGen m n p fh y‖ ≤ R :=
        norm_cmeGen_le_of_support_in_ball_joint m n p hp.toIsLikelihoodKernel R fh hfhpdf hsupp y
      have hsub :
        ‖ballClip R (cmeGen m n (pK (k + K_mom)) (fhK (k + K_mom)) y) - cmeGen m n p fh y‖ ≤
          2 * R := by
        linarith [norm_sub_le (ballClip R (cmeGen m n (pK (k + K_mom)) (fhK (k + K_mom)) y))
          (cmeGen m n p fh y)]
      exact pow_le_pow_left₀ (norm_nonneg _) hsub q
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_joint_Gen m n p hp.toIsLikelihoodKernel pK hpK hp_unif
        fh hfhpdf hfmom fhK hfhKpdf hw y
      have hpt_shift := hpt.comp (tendsto_add_atTop_nat K_mom)
      have hpt_pow :
        Tendsto (fun k => ‖cmeGen m n (pK (k + K_mom)) (fhK (k + K_mom)) y - cmeGen m n p fh y‖ ^ q)
          atTop (𝓝 0) := by
        have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
        simpa only [Function.comp_def, zero_pow hq_ne] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hpt_shift).pow q
      refine squeeze_zero (fun _ => pow_nonneg (norm_nonneg _) q) (fun k => ?_) hpt_pow
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_ballClip_sub_le_joint hR (cmeGen m n (pK (k + K_mom)) (fhK (k + K_mom)) y)
          (cmeGen m n p fh y)
          (norm_cmeGen_le_of_support_in_ball_joint m n p hp.toIsLikelihoodKernel R fh hfhpdf hsupp y))
        q
  exact (tendsto_add_atTop_iff_nat K_mom).mp htend_shift

/-- **Asymptotic MSE optimality of the radially clipped joint CME** under simultaneous prior
and likelihood approximation. -/
public theorem clipped_cme_mse_joint_Gen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : IsProbLikelihood m n p)
    (pK : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (hpK : ∀ K, IsLikelihoodKernel m n (pK K))
    (hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h, |p y h - pK K y h| ≤ ε)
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
      (fun K =>
        ∫ q, ‖ballClip R (cmeGen m n (pK K) (fhK K) q.2) - q.1‖ ^ 2 ∂(jointLawGen m n p fh))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))) := by
  have : IsProbabilityMeasure (obsLawGen m n p fh) :=
    isProbabilityMeasure_obsLawGen m n p hp fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_joint R fh hfhpdf hsupp 1
  have hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume :=
    integrable_norm_pow_of_support_in_ball_joint R fh hfhpdf hsupp 2
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw_joint fh hfhpdf hfmom fhK hfhKpdf hw)
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip_joint hR
  have hev :
    (fun K =>
        ∫ q, ‖ballClip R (cmeGen m n (pK K) (fhK K) q.2) - q.1‖ ^ 2 ∂(jointLawGen m n p fh)) =ᶠ[atTop]
      fun K =>
      (∫ y,
          ‖ballClip R (cmeGen m n (pK K) (fhK K) y) - cmeGen m n p fh y‖ ^
            2 ∂(obsLawGen m n p fh)) +
        ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh) := by
    refine Filter.eventually_atTop.mpr ⟨K_mom, fun K hK => ?_⟩
    have hcK := continuous_cmeGen m n (pK K) (hpK K) (fhK K) (hfhKpdf K) (hK_mom K hK)
    have hg_meas :
      AEStronglyMeasurable (fun y => ballClip R (cmeGen m n (pK K) (fhK K) y))
        (obsLawGen m n p fh) :=
      (hclip_cont.comp hcK).aestronglyMeasurable
    have hg_L2 :
      Integrable (fun y => ‖ballClip R (cmeGen m n (pK K) (fhK K) y)‖ ^ 2)
        (obsLawGen m n p fh) :=
      (integrable_const (R ^ 2)).mono' (hg_meas.norm.pow 2)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_ballClip_le_joint hR _) 2)
    exact cme_excess_mse_Gen m n p hp fh hfhpdf hfmom hfmom2
      (fun y => ballClip R (cmeGen m n (pK K) (fhK K) y)) hg_meas hg_L2
  have hL2 := clipped_cme_Lpow_joint_Gen m n p hp pK hpK hp_unif R hR fh hfhpdf hsupp fhK hfhKpdf
    hw (q := 2) (by norm_num)
  have hsum :
    Tendsto
      (fun K =>
        (∫ y,
            ‖ballClip R (cmeGen m n (pK K) (fhK K) y) - cmeGen m n p fh y‖ ^
              2 ∂(obsLawGen m n p fh)) +
          ∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))
      atTop
      (𝓝 (∫ q, ‖cmeGen m n p fh q.2 - q.1‖ ^ 2 ∂(jointLawGen m n p fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

end JointStability

/-! ## End-to-End GMM-Prior + GMM-Noise Universality -/

section JointGMM

private theorem gmmPDF_pos {m k : ℕ} (Cov : Matrix (Fin m) (Fin m) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (hw : IsMixtureWeights w) (μ : Fin k → Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    0 < gmmPDF m k Cov hC w μ z := by
  have hex : ∃ i : Fin k, 0 < w i := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i : Fin k, w i = 0 := fun i => le_antisymm (hno i) (hw.1 i)
    have hsum : ∑ i : Fin k, w i = 0 := by simp [hzero]
    linarith [hw.2]
  obtain ⟨i₀, hi₀⟩ := hex
  have hgauss_pos : ∀ i : Fin k, 0 < multivariateGaussianPDF m (μ i) Cov hC z := by
    intro i
    have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have hSqrtpos : 0 < Real.sqrt Cov.det := Real.sqrt_pos.mpr hC.det_pos
    rw [multivariateGaussianPDF_eq m (μ i) Cov hC z]
    exact mul_pos (inv_pos.mpr (mul_pos h2pi hSqrtpos)) (Real.exp_pos _)
  have hterm : 0 < w i₀ * multivariateGaussianPDF m (μ i₀) Cov hC z :=
    mul_pos hi₀ (hgauss_pos i₀)
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (fun i _ => mul_nonneg (hw.1 i) (hgauss_pos i).le) (Finset.mem_univ i₀)

private theorem gmmPDF_continuous {m k : ℕ} (Cov : Matrix (Fin m) (Fin m) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (μ : Fin k → Fin m → ℝ) :
    Continuous (gmmPDF m k Cov hC w μ) := by
  unfold gmmPDF
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (multivariateGaussianPDF_continuous m (μ i) Cov hC)

private theorem gmmPDF_bounded {m k : ℕ} (Cov : Matrix (Fin m) (Fin m) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (hw : IsMixtureWeights w) (μ : Fin k → Fin m → ℝ) :
    ∃ c₀ > 0, ∀ z : EuclideanSpace ℝ (Fin m), gmmPDF m k Cov hC w μ z ≤ c₀ := by
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt Cov.det)⁻¹
  have hc₀ : 0 < c₀ := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt Cov.det := Real.sqrt_pos.mpr hC.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  refine ⟨c₀, hc₀, fun z => ?_⟩
  unfold gmmPDF
  calc
    ∑ i, w i * multivariateGaussianPDF m (μ i) Cov hC z ≤ ∑ i, w i * c₀ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (multivariateGaussianPDF_le_const m (μ i) Cov hC z) (hw.1 i)
    _ = (∑ i, w i) * c₀ := (Finset.sum_mul _ _ _).symm
    _ = c₀ := by rw [hw.2, one_mul]

private theorem bounded_of_continuous_vanishesAtInfinity {m : ℕ}
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hcont : Continuous ρ) (hvan : VanishesAtInfinity ρ) :
    ∃ c₀ > 0, ∀ z : EuclideanSpace ℝ (Fin m), ρ z ≤ c₀ := by
  have hev : {z : EuclideanSpace ℝ (Fin m) | ρ z < 1} ∈ cocompact (EuclideanSpace ℝ (Fin m)) :=
    hvan.eventually (Iio_mem_nhds one_pos)
  rw [Filter.mem_cocompact] at hev
  obtain ⟨K, hK_comp, hK_out⟩ := hev
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, _, hz₀max⟩ := hK_comp.exists_isMaxOn hne hcont.continuousOn
    refine ⟨max 1 (ρ z₀), lt_of_lt_of_le one_pos (le_max_left _ _), fun z => ?_⟩
    by_cases hz : z ∈ K
    · exact le_trans (isMaxOn_iff.mp hz₀max z hz) (le_max_right _ _)
    · exact le_trans (le_of_lt (hK_out hz)) (le_max_left _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun z => le_of_lt (hK_out (by simp [hne]))⟩

/-- **End-to-end joint GMM-prior + GMM-noise locally uniform CME convergence** for any
measurable observation operator `Φ : ℝ^n → ℝ^m`, any measurable finite-first-moment prior PDF `f`,
and any continuous, strictly positive `C₀` noise PDF `ρ`. -/
public theorem gmm_joint_cme_uniform_balls (m n : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hf_pdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ_pdf : IsPdf ρ) (hρ_cont : Continuous ρ)
    (hρ_van : VanishesAtInfinity ρ) (hρ_pos : ∀ z, 0 < ρ z)
    (C_h : Matrix (Fin n) (Fin n) ℝ) (hC_h : C_h.PosDef)
    (C_n : Matrix (Fin m) (Fin m) ℝ) (hC_n : C_n.PosDef) :
    ∃ ρK : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ K, IsPdf (ρK K)) ∧
        (∀ K,
          ∃ (k : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin k → ℝ) (μ : Fin k → Fin m → ℝ),
            IsMixtureWeights w ∧
              ρK K = gmmPDF m k ((σ ^ 2) • C_n) (posDef_sq_smul hC_n hσ) w μ) ∧
        ∀ r > 0,
          Tendsto
            (fun K : ℕ =>
              ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
                ENNReal.ofReal
                  ‖cmeGen m n (additiveNoiseDens m n ρ Φ) f y -
                      cmeGen m n (additiveNoiseDens m n (ρK K) Φ) (gmmPriorSeq n f C_h hC_h K) y‖)
            atTop (𝓝 0) := by
  obtain ⟨ρK, hρK_pdf, hρK_gmm, hρK_unif⟩ := gmm_density_uniform m ρ hρ_pdf hρ_cont hρ_van C_n hC_n
  refine ⟨ρK, hρK_pdf, hρK_gmm, fun r hr => ?_⟩
  have hp := isProbLikelihood_additiveNoise m n ρ hρ_pdf hρ_cont hρ_pos
    (bounded_of_continuous_vanishesAtInfinity ρ hρ_cont hρ_van) Φ hΦ
  have hpK : ∀ K, IsLikelihoodKernel m n (additiveNoiseDens m n (ρK K) Φ) := fun K => by
    obtain ⟨k, σ, hσ, w, μ, hw, heq⟩ := hρK_gmm K
    have hρK_cont : Continuous (ρK K) := by rw [heq]; exact gmmPDF_continuous _ _ w μ
    have hρK_pos : ∀ z, 0 < ρK K z := fun z => by rw [heq]; exact gmmPDF_pos _ _ w hw μ z
    have hρK_bdd : ∃ c₀ > 0, ∀ z, ρK K z ≤ c₀ := by rw [heq]; exact gmmPDF_bounded _ _ w hw μ
    exact (isProbLikelihood_additiveNoise m n (ρK K) (hρK_pdf K) hρK_cont hρK_pos hρK_bdd Φ
      hΦ).toIsLikelihoodKernel
  have hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h,
      |additiveNoiseDens m n ρ Φ y h - additiveNoiseDens m n (ρK K) Φ y h| ≤ ε := by
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hρK_unif
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hρK_unif ε hε)
    refine ⟨K₀, fun K hK y h => ?_⟩
    have h1 := hK₀ K hK (y - Φ h)
    rw [Real.dist_eq] at h1
    exact h1.le
  exact cme_uniform_balls_joint_Gen m n (additiveNoiseDens m n ρ Φ) hp.toIsLikelihoodKernel
    (fun K => additiveNoiseDens m n (ρK K) Φ) hpK hp_unif f hf_pdf hfmom
    (gmmPriorSeq n f C_h hC_h) (isPdf_gmmPriorSeq n f hf_pdf C_h hC_h)
    (hw_gmmPriorSeq n f hfm hf_pdf hfmom C_h hC_h) r hr

/-- **End-to-end joint GMM-prior + GMM-noise radially clipped universality** (simultaneously
locally uniform, full-vector `L^q` for every `q ≥ 1`, and asymptotically MSE-optimal) for any
measurable `Φ`, bounded-support prior `f` in `closedBall 0 R`, and continuous strictly positive
`C₀` noise PDF `ρ`. -/
public theorem gmm_joint_clipped_cme_universality (m n : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hf_pdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ_pdf : IsPdf ρ) (hρ_cont : Continuous ρ)
    (hρ_van : VanishesAtInfinity ρ) (hρ_pos : ∀ z, 0 < ρ z)
    (C_h : Matrix (Fin n) (Fin n) ℝ) (hC_h : C_h.PosDef)
    (C_n : Matrix (Fin m) (Fin m) ℝ) (hC_n : C_n.PosDef) :
    ∃ ρK : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ K, IsPdf (ρK K)) ∧
        (∀ K,
          ∃ (k : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin k → ℝ) (μ : Fin k → Fin m → ℝ),
            IsMixtureWeights w ∧
              ρK K = gmmPDF m k ((σ ^ 2) • C_n) (posDef_sq_smul hC_n hσ) w μ) ∧
        (∀ r > 0,
          Tendsto
            (fun K : ℕ =>
              ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
                ENNReal.ofReal
                  ‖cmeGen m n (additiveNoiseDens m n ρ Φ) f y -
                      ballClip R
                        (cmeGen m n (additiveNoiseDens m n (ρK K) Φ)
                          (gmmPriorSeq n f C_h hC_h K) y)‖)
            atTop (𝓝 0)) ∧
        (∀ {q : ℕ}, 1 ≤ q →
          Tendsto
            (fun K : ℕ =>
              ∫ y,
                ‖ballClip R
                      (cmeGen m n (additiveNoiseDens m n (ρK K) Φ)
                        (gmmPriorSeq n f C_h hC_h K) y) -
                    cmeGen m n (additiveNoiseDens m n ρ Φ) f y‖ ^
                  q ∂(obsLawGen m n (additiveNoiseDens m n ρ Φ) f))
            atTop (𝓝 0)) ∧
        Tendsto
          (fun K : ℕ =>
            ∫ q,
              ‖ballClip R
                    (cmeGen m n (additiveNoiseDens m n (ρK K) Φ)
                      (gmmPriorSeq n f C_h hC_h K) q.2) -
                  q.1‖ ^
                2 ∂(jointLawGen m n (additiveNoiseDens m n ρ Φ) f))
          atTop
          (𝓝 (∫ q,
            ‖cmeGen m n (additiveNoiseDens m n ρ Φ) f q.2 - q.1‖ ^
              2 ∂(jointLawGen m n (additiveNoiseDens m n ρ Φ) f))) := by
  obtain ⟨ρK, hρK_pdf, hρK_gmm, hρK_unif⟩ := gmm_density_uniform m ρ hρ_pdf hρ_cont hρ_van C_n hC_n
  have hp := isProbLikelihood_additiveNoise m n ρ hρ_pdf hρ_cont hρ_pos
    (bounded_of_continuous_vanishesAtInfinity ρ hρ_cont hρ_van) Φ hΦ
  have hpK : ∀ K, IsLikelihoodKernel m n (additiveNoiseDens m n (ρK K) Φ) := fun K => by
    obtain ⟨k, σ, hσ, w, μ, hw, heq⟩ := hρK_gmm K
    have hρK_cont : Continuous (ρK K) := by rw [heq]; exact gmmPDF_continuous _ _ w μ
    have hρK_pos : ∀ z, 0 < ρK K z := fun z => by rw [heq]; exact gmmPDF_pos _ _ w hw μ z
    have hρK_bdd : ∃ c₀ > 0, ∀ z, ρK K z ≤ c₀ := by rw [heq]; exact gmmPDF_bounded _ _ w hw μ
    exact (isProbLikelihood_additiveNoise m n (ρK K) (hρK_pdf K) hρK_cont hρK_pos hρK_bdd Φ
      hΦ).toIsLikelihoodKernel
  have hp_unif : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y h,
      |additiveNoiseDens m n ρ Φ y h - additiveNoiseDens m n (ρK K) Φ y h| ≤ ε := by
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at hρK_unif
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hρK_unif ε hε)
    refine ⟨K₀, fun K hK y h => ?_⟩
    have h1 := hK₀ K hK (y - Φ h)
    rw [Real.dist_eq] at h1
    exact h1.le
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball_joint R f hf_pdf hsupp 1
  have hw := hw_gmmPriorSeq n f hfm hf_pdf hfmom C_h hC_h
  have hpdfK := isPdf_gmmPriorSeq n f hf_pdf C_h hC_h
  refine ⟨ρK, hρK_pdf, hρK_gmm, ?_, ?_, ?_⟩
  · intro r hr
    exact clipped_cme_uniform_balls_joint_Gen m n (additiveNoiseDens m n ρ Φ)
      hp.toIsLikelihoodKernel (fun K => additiveNoiseDens m n (ρK K) Φ) hpK hp_unif R hR f hf_pdf
      hsupp (gmmPriorSeq n f C_h hC_h) hpdfK hw r hr
  · intro q hq
    exact clipped_cme_Lpow_joint_Gen m n (additiveNoiseDens m n ρ Φ) hp
      (fun K => additiveNoiseDens m n (ρK K) Φ) hpK hp_unif R hR f hf_pdf hsupp
      (gmmPriorSeq n f C_h hC_h) hpdfK hw hq
  · exact clipped_cme_mse_joint_Gen m n (additiveNoiseDens m n ρ Φ) hp
      (fun K => additiveNoiseDens m n (ρK K) Φ) hpK hp_unif R hR f hf_pdf hsupp
      (gmmPriorSeq n f C_h hC_h) hpdfK hw

/-- **Linear-observation specialization (closed-form double-GMM CME, locally uniform)**:
for `Y = A H + N` with linear `A`, approximating the prior `f` by `gmmPriorSeq` and the
non-Gaussian noise `ρ ∈ C₀` by a finite GMM `ρK` keeps `(H, Y)` a finite Gaussian mixture
(hence exact closed-form CME) and converges locally uniformly to the true CME. -/
public theorem gmm_joint_linear_cme_uniform_balls (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hf_pdf : IsPdf f)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ_pdf : IsPdf ρ) (hρ_cont : Continuous ρ)
    (hρ_van : VanishesAtInfinity ρ) (hρ_pos : ∀ z, 0 < ρ z)
    (C_h : Matrix (Fin n) (Fin n) ℝ) (hC_h : C_h.PosDef)
    (C_n : Matrix (Fin m) (Fin m) ℝ) (hC_n : C_n.PosDef) :
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun h => WithLp.toLp 2 (A *ᵥ h.ofLp)
    ∃ ρK : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ K, IsPdf (ρK K)) ∧
        (∀ K,
          ∃ (k : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin k → ℝ) (μ : Fin k → Fin m → ℝ),
            IsMixtureWeights w ∧
              ρK K = gmmPDF m k ((σ ^ 2) • C_n) (posDef_sq_smul hC_n hσ) w μ) ∧
        ∀ r > 0,
          Tendsto
            (fun K : ℕ =>
              ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
                ENNReal.ofReal
                  ‖cmeGen m n (additiveNoiseDens m n ρ Φ) f y -
                      cmeGen m n (additiveNoiseDens m n (ρK K) Φ) (gmmPriorSeq n f C_h hC_h K) y‖)
            atTop (𝓝 0) := by
  have hΦ : Measurable (fun h : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (A *ᵥ h.ofLp)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      ((Matrix.mulVecLin A).continuous_of_finiteDimensional.comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))).measurable
  exact gmm_joint_cme_uniform_balls m n (fun h => WithLp.toLp 2 (A *ᵥ h.ofLp)) hΦ f hfm hf_pdf
    hfmom ρ hρ_pdf hρ_cont hρ_van hρ_pos C_h hC_h C_n hC_n

/-- **Linear-observation specialization (closed-form double-GMM clipped CME universality)**:
for `Y = A H + N` with linear `A`, bounded-support prior `f` in `closedBall 0 R`, and
non-Gaussian `C₀` noise `ρ`, the radially clipped double-GMM CME converges locally uniformly,
in full-vector `L^q` for every `q ≥ 1`, and is asymptotically MSE-optimal. -/
public theorem gmm_joint_linear_clipped_cme_universality (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (R : ℝ) (hR : 0 ≤ R) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hfm : Measurable f) (hf_pdf : IsPdf f)
    (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → f h = 0)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ) (hρ_pdf : IsPdf ρ) (hρ_cont : Continuous ρ)
    (hρ_van : VanishesAtInfinity ρ) (hρ_pos : ∀ z, 0 < ρ z)
    (C_h : Matrix (Fin n) (Fin n) ℝ) (hC_h : C_h.PosDef)
    (C_n : Matrix (Fin m) (Fin m) ℝ) (hC_n : C_n.PosDef) :
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun h => WithLp.toLp 2 (A *ᵥ h.ofLp)
    ∃ ρK : ℕ → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ K, IsPdf (ρK K)) ∧
        (∀ K,
          ∃ (k : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin k → ℝ) (μ : Fin k → Fin m → ℝ),
            IsMixtureWeights w ∧
              ρK K = gmmPDF m k ((σ ^ 2) • C_n) (posDef_sq_smul hC_n hσ) w μ) ∧
        (∀ r > 0,
          Tendsto
            (fun K : ℕ =>
              ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
                ENNReal.ofReal
                  ‖cmeGen m n (additiveNoiseDens m n ρ Φ) f y -
                      ballClip R
                        (cmeGen m n (additiveNoiseDens m n (ρK K) Φ)
                          (gmmPriorSeq n f C_h hC_h K) y)‖)
            atTop (𝓝 0)) ∧
        (∀ {q : ℕ}, 1 ≤ q →
          Tendsto
            (fun K : ℕ =>
              ∫ y,
                ‖ballClip R
                      (cmeGen m n (additiveNoiseDens m n (ρK K) Φ)
                        (gmmPriorSeq n f C_h hC_h K) y) -
                    cmeGen m n (additiveNoiseDens m n ρ Φ) f y‖ ^
                  q ∂(obsLawGen m n (additiveNoiseDens m n ρ Φ) f))
            atTop (𝓝 0)) ∧
        Tendsto
          (fun K : ℕ =>
            ∫ q,
              ‖ballClip R
                    (cmeGen m n (additiveNoiseDens m n (ρK K) Φ)
                      (gmmPriorSeq n f C_h hC_h K) q.2) -
                  q.1‖ ^
                2 ∂(jointLawGen m n (additiveNoiseDens m n ρ Φ) f))
          atTop
          (𝓝 (∫ q,
            ‖cmeGen m n (additiveNoiseDens m n ρ Φ) f q.2 - q.1‖ ^
              2 ∂(jointLawGen m n (additiveNoiseDens m n ρ Φ) f))) := by
  have hΦ : Measurable (fun h : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (A *ᵥ h.ofLp)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      ((Matrix.mulVecLin A).continuous_of_finiteDimensional.comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))).measurable
  exact gmm_joint_clipped_cme_universality m n (fun h => WithLp.toLp 2 (A *ᵥ h.ofLp)) hΦ R hR f
    hfm hf_pdf hsupp ρ hρ_pdf hρ_cont hρ_van hρ_pos C_h hC_h C_n hC_n

end JointGMM
