module

public import Definitions
public import Main
public import WeightedL1ApproxByGMM

/-!
# Uniform approximation of `C₀` PDFs by finite Gaussian mixtures

This file formalizes the Gaussian specialization of Theorem 5(a) of Nguyen, Nguyen, Chamroukhi,
and McLachlan (2020), *"Approximation by finite mixtures of continuous density functions that
vanish at infinity"*:

For any continuous probability density function `f : EuclideanSpace ℝ (Fin n) → ℝ` that vanishes
at infinity (`VanishesAtInfinity f`, i.e., `f ∈ C₀(ℝⁿ)`), and any positive definite base
covariance matrix `C` (in particular `C = 1` for isotropic Gaussians), there exists a sequence of
finite Gaussian mixture PDFs (`gmmPDF`) with common covariance `σ_K² • C` converging **uniformly**
on all of `ℝⁿ` to `f`.

Because every approximant uses a single common isotropic covariance `σ_K² • 1` when `C = 1`, the
sequence belongs simultaneously to our `gmmPDF` class and to Nguyen et al.'s class `ℳ_m^φ`.
-/

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped ENNReal

/-- On `EuclideanSpace ℝ (Fin n)`, `VanishesAtInfinity f` gives an explicit norm threshold. -/
public lemma exists_norm_gt_abs_lt_of_vanishesAtInfinity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : VanishesAtInfinity f) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → |f x| < ε := by
  have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin n) in cocompact _, dist (f x) 0 < ε :=
    Metric.tendsto_nhds.mp hf0 ε hε
  rw [Filter.Eventually, mem_cocompact] at hev
  obtain ⟨K, hKc, hKsub⟩ := hev
  obtain ⟨r, hr⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨max r 0 + 1, by positivity, fun x hx => ?_⟩
  have hxnot : x ∉ K := by
    intro hxK
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := hr hxK
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [le_max_left r 0]
  have hdist : dist (f x) 0 < ε := hKsub hxnot
  simpa [Real.dist_eq] using hdist

/-- Every continuous function on `EuclideanSpace ℝ (Fin n)` that vanishes at infinity is bounded. -/
public lemma exists_bound_of_vanishesAtInfinity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfc : Continuous f) (hf0 : VanishesAtInfinity f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : EuclideanSpace ℝ (Fin n), |f x| ≤ M := by
  obtain ⟨R, hRpos, hR⟩ := exists_norm_gt_abs_lt_of_vanishesAtInfinity hf0 zero_lt_one
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hfc.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    have hbx := hB x hmem
    rw [Real.norm_eq_abs] at hbx
    exact le_trans hbx (le_max_left B 1)
  · push Not at hx
    exact le_trans (hR x hx.le).le (le_max_right B 1)

/-- Every continuous function on `EuclideanSpace ℝ (Fin n)` that vanishes at infinity is
uniformly continuous on all of `ℝⁿ`. -/
public theorem uniformContinuous_of_vanishesAtInfinity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfc : Continuous f) (hf0 : VanishesAtInfinity f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨R, hRpos, hR⟩ := exists_norm_gt_abs_lt_of_vanishesAtInfinity hf0 (half_pos hε)
  have huc : UniformContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous hfc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hball⟩ := huc ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {x y} hxy => ?_⟩
  have hxy_lt1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right δ₀ 1)
  have hxy_ltδ : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left δ₀ 1)
  by_cases hx : ‖x‖ ≤ R + 1
  · by_cases hy : ‖y‖ ≤ R + 1
    · exact
        hball x
          (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
          y
          (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hy)
          hxy_ltδ
    · push Not at hy
      have hxR : R ≤ ‖x‖ := by
        have htri : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
        rw [← dist_eq_norm, dist_comm] at htri
        linarith
      rw [Real.dist_eq]
      calc
        |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hR x hxR) (hR y (by linarith))
        _ = ε := add_halves ε
  · push Not at hx
    have hyR : R ≤ ‖y‖ := by
      have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      rw [← dist_eq_norm] at htri
      linarith
    rw [Real.dist_eq]
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hR x (by linarith)) (hR y hyR)
      _ = ε := add_halves ε

/-- Helper: every multivariate Gaussian PDF is strictly positive everywhere. -/
private lemma multivariateGaussianPDF_pos' (n : ℕ) (m : Fin n → ℝ) (Cov : Matrix (Fin n) (Fin n) ℝ)
    (hC : Cov.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 < multivariateGaussianPDF n m Cov hC x := by
  rw [multivariateGaussianPDF_eq n m Cov hC x]
  refine mul_pos (inv_pos.mpr ?_) (Real.exp_pos _)
  exact
    mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
      (Real.sqrt_pos.mpr hC.det_pos)

/-- Helper: every multivariate Gaussian PDF is a PDF. -/
private lemma isPdf_multivariateGaussianPDF' (n : ℕ) (m : Fin n → ℝ)
    (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef) :
    IsPdf (multivariateGaussianPDF n m Cov hC) := by
  refine ⟨fun x => (multivariateGaussianPDF_pos' n m Cov hC x).le, ?_⟩
  have hcast :
    ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF n (WithLp.toLp 2 m) Cov hC x = multivariateGaussianPDF n m Cov hC x :=
    fun _ => rfl
  exact
    (integral_congr_ae (Filter.Eventually.of_forall fun x => (hcast x).symm)).trans
      (integral_multivariateGaussianPDF_one n (WithLp.toLp 2 m) Cov hC)

/-- Helper: `mollifier` is nonnegative. -/
private lemma mollifier_nonneg' (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ)
    (hσ : 0 < σ) (u : EuclideanSpace ℝ (Fin n)) : 0 ≤ mollifier n C hC σ hσ u := by
  have h := mollifier_sub_eq_multivariateGaussianPDF n C hC σ hσ 0 u
  have heq :
    mollifier n C hC σ hσ u =
      multivariateGaussianPDF n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) u := by
    simpa using h
  rw [heq]
  exact (multivariateGaussianPDF_pos' n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) u).le

/-- Helper: `mollifier` attains its maximum at `0`. -/
private lemma mollifier_le_zero' (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ)
    (hσ : 0 < σ) (u : EuclideanSpace ℝ (Fin n)) :
    mollifier n C hC σ hσ u ≤ mollifier n C hC σ hσ 0 := by
  have hu :
    mollifier n C hC σ hσ u =
      multivariateGaussianPDF n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) u := by
    simpa using mollifier_sub_eq_multivariateGaussianPDF n C hC σ hσ 0 u
  have h0 :
    mollifier n C hC σ hσ 0 =
      multivariateGaussianPDF n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) 0 := by
    simpa using mollifier_sub_eq_multivariateGaussianPDF n C hC σ hσ 0 0
  rw [hu, h0]
  rw [multivariateGaussianPDF_eq, multivariateGaussianPDF_eq]
  refine
    mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr
        (mul_nonneg (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).le
          (Real.sqrt_nonneg _)))
  apply Real.exp_le_exp.mpr
  simp only [sub_zero, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, zero_div, neg_zero]
  have hpos := (posDef_sq_smul hC hσ).inv
  have hnn : 0 ≤ (((σ ^ 2) • C)⁻¹ *ᵥ u.ofLp) ⬝ᵥ u.ofLp := by
    by_cases hu0 : u.ofLp = 0
    · simp [hu0]
    · have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hu0
      have h' : 0 < (((σ ^ 2) • C)⁻¹ *ᵥ u.ofLp) ⬝ᵥ u.ofLp := by simpa [dotProduct_comm] using h
      exact h'.le
  linarith

/-- Helper: change of variables `u = σ • v` for `mollifier`. -/
private lemma integral_mollifier_mul' (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ)
    (hσ : 0 < σ) (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin n), mollifier n C hC σ hσ u * H u ∂volume =
      ∫ v : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n 0 C hC v * H (σ • v) ∂volume := by
  have hrew :
    (fun u : EuclideanSpace ℝ (Fin n) => mollifier n C hC σ hσ u * H u) =
      (fun u : EuclideanSpace ℝ (Fin n) =>
        σ⁻¹ ^ n * (multivariateGaussianPDF n 0 C hC (σ⁻¹ • u) * H (σ • (σ⁻¹ • u)))) := by
    funext u
    unfold mollifier
    have hinv : σ • (σ⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [hinv, mul_assoc]
    rfl
  rw [hrew, integral_const_mul]
  have hsc :=
    MeasureTheory.Measure.integral_comp_smul volume
      (fun v : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n 0 C hC v * H (σ • v)) σ⁻¹
  simp only [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hσ n),
    smul_eq_mul] at hsc
  rw [hsc, ← mul_assoc]
  have hcancel : σ⁻¹ ^ n * σ ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow]
  rw [hcancel, one_mul]

/-- Helper: complement of a closed ball `{y | r < ‖y‖}` is measurable. -/
private lemma measurableSet_norm_gt' {n : ℕ} (r : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin n) | r < ‖y‖} := by
  have heq :
    {y : EuclideanSpace ℝ (Fin n) | r < ‖y‖} =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ := by
    ext y; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact Metric.isClosed_closedBall.measurableSet.compl

/-- Helper: tail integral of a nonnegative integrable function tends to `0`. -/
private lemma setIntegral_tail_tendsto' {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Integrable g volume) (hnn : 0 ≤ᵐ[volume] g) :
    Tendsto (fun k : ℕ => ∫ x in {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖y‖}, g x ∂volume) atTop
      (𝓝 0) := by
  have heq :
    ∀ k : ℕ,
      ∫ x in {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖y‖}, g x ∂volume =
        ∫ x, Set.indicator {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖y‖} g x ∂volume :=
    fun k => (integral_indicator (measurableSet_norm_gt' (k : ℝ))).symm
  simp_rw [heq]
  rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ∂volume by simp]
  refine tendsto_integral_of_dominated_convergence g ?_ hg ?_ ?_
  · intro k; exact hg.aestronglyMeasurable.indicator (measurableSet_norm_gt' (k : ℝ))
  · intro k
    filter_upwards [hnn] with x hx
    by_cases hmem : x ∈ {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖y‖}
    · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg hx]
    · rw [Set.indicator_of_notMem hmem, norm_zero]; exact hx
  · refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    have hnot : x ∉ {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < ‖y‖} := by
      simp only [Set.mem_ofPred_eq, not_lt]
      exact le_trans hk₀.le (by exact_mod_cast hk)
    rw [Set.indicator_of_notMem hnot]

/-- Helper: quadratic-form coercivity for a positive definite matrix. -/
private lemma posDef_quadForm_ge' (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → ℝ, c * (∑ i : Fin n, (v i) ^ 2) ≤ (M *ᵥ v) ⬝ᵥ v := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, zero_lt_one, fun v => by simp⟩
  · have : NeZero n := ⟨hn⟩
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (M *ᵥ x.ofLp) ⬝ᵥ x.ofLp
    have hq_cont : Continuous q := by
      dsimp [q]
      refine continuous_finsetSum _ fun i _ => ?_
      refine Continuous.mul ?_ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      simp only [Matrix.mulVec, dotProduct]
      exact
        continuous_finsetSum _ fun j _ =>
          continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hs_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_sphere 0 1
    have hs_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
      refine ⟨WithLp.toLp 2 (Pi.single (0 : Fin n) (1 : ℝ)), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Pi.single_apply]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hs_comp.exists_isMinOn hs_ne hq_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀_mem
    have hx₀_ne : x₀.ofLp ≠ 0 := by
      intro h0
      have : x₀ = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    refine
      ⟨q x₀,
        (Matrix.posDef_iff_dotProduct_mulVec.mp hM |>.2 hx₀_ne |> fun h => by
          simpa [q, dotProduct_comm] using h),
        fun v => ?_⟩
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hsum_eq : ∑ i : Fin n, (v i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      congr 1; ext i; simp [x, Real.norm_eq_abs]
    rw [hsum_eq]
    by_cases hv : x = 0
    · have hv0 : v = 0 := congr_arg WithLp.ofLp hv
      simp [hv, hv0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hv
      let u : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹) • x
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
      have hmin : q x₀ ≤ q u := hx₀_min hu_mem
      have hscale : q u = ‖x‖⁻¹ ^ 2 * ((M *ᵥ v) ⬝ᵥ v) := by
        dsimp [q, u, x]
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * ((M *ᵥ v) ⬝ᵥ v)) = (M *ᵥ v) ⬝ᵥ v := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hxn.ne', one_pow, one_mul]
      linarith

/-- Every multivariate Gaussian PDF vanishes at infinity. -/
public theorem vanishesAtInfinity_multivariateGaussianPDF (n : ℕ) (m : Fin n → ℝ)
    (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef) :
    VanishesAtInfinity (multivariateGaussianPDF n m Cov hC) := by
  unfold VanishesAtInfinity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc_pos, hc⟩ := posDef_quadForm_ge' n Cov⁻¹ hC.inv
  let normC : ℝ := ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt Cov.det)⁻¹
  have hnorm_pos : 0 < normC := by
    dsimp [normC]
    exact
      inv_pos.mpr
        (mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)
          (Real.sqrt_pos.mpr hC.det_pos))
  -- Choose `R` so large that `normC * exp (-(c * R^2 / 2)) < ε`.
  have hexp_tend : Tendsto (fun t : ℝ => normC * Real.exp (-(c * t ^ 2 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(c * t ^ 2 / 2)) atTop atBot := by
      have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hmul : Tendsto (fun t : ℝ => c * t ^ 2 / 2) atTop atTop := by
        have h' : (fun t : ℝ => c * t ^ 2 / 2) = (fun t : ℝ => (c / 2) * t ^ 2) := by
          funext t; ring
        rw [h']
        exact hsq.const_mul_atTop (div_pos hc_pos (by norm_num : (0 : ℝ) < 2))
      exact tendsto_neg_atTop_atBot.comp hmul
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul normC
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hexp_tend.eventually (gt_mem_nhds hε))
  rw [Filter.Eventually, mem_cocompact]
  refine
    ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0 + ‖WithLp.toLp 2 m‖),
      isCompact_closedBall _ _, fun x hx => ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hd : max R 0 ≤ ‖x - WithLp.toLp 2 m‖ := by
    have htri := norm_sub_norm_le x (WithLp.toLp 2 m)
    linarith
  have hdR : R ≤ ‖x - WithLp.toLp 2 m‖ := le_trans (le_max_left R 0) hd
  have hd0 : 0 ≤ ‖x - WithLp.toLp 2 m‖ := norm_nonneg _
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
    abs_of_pos (multivariateGaussianPDF_pos' n m Cov hC x)]
  rw [multivariateGaussianPDF_eq n m Cov hC x]
  have hqf : c * ‖x - WithLp.toLp 2 m‖ ^ 2 ≤ (Cov⁻¹ *ᵥ (x.ofLp - m)) ⬝ᵥ (x.ofLp - m) := by
    have h := hc (x.ofLp - m)
    have hnorm_eq : ‖x - WithLp.toLp 2 m‖ ^ 2 = ∑ i : Fin n, (x.ofLp i - m i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      congr 1; ext i; simp [Real.norm_eq_abs]
    rw [hnorm_eq]
    exact h
  have hle_exp :
    Real.exp (-((Cov⁻¹ *ᵥ (x.ofLp - m)) ⬝ᵥ (x.ofLp - m) / 2)) ≤
      Real.exp (-(c * ‖x - WithLp.toLp 2 m‖ ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    normC * Real.exp (-((Cov⁻¹ *ᵥ (x.ofLp - m)) ⬝ᵥ (x.ofLp - m) / 2)) ≤
        normC * Real.exp (-(c * ‖x - WithLp.toLp 2 m‖ ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hle_exp hnorm_pos.le
    _ < ε := hR ‖x - WithLp.toLp 2 m‖ hdR

/-- Every scaled Gaussian mollifier `mollifier n C hC σ hσ` is continuous and vanishes at
infinity, hence uniformly continuous on `ℝⁿ`. -/
public theorem uniformContinuous_mollifier (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (σ : ℝ) (hσ : 0 < σ) : UniformContinuous (mollifier n C hC σ hσ) := by
  have heq :
    mollifier n C hC σ hσ = multivariateGaussianPDF n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) := by
    funext x
    have h := mollifier_sub_eq_multivariateGaussianPDF n C hC σ hσ 0 x
    simpa using h
  rw [heq]
  exact
    uniformContinuous_of_vanishesAtInfinity
      (multivariateGaussianPDF_continuous n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ))
      (vanishesAtInfinity_multivariateGaussianPDF n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ))

/-- **Step 1 (uniform smoothing)**: for a continuous PDF `f ∈ C₀(ℝⁿ)`, the Gaussian-smoothed
prior `gaussSmoothed n f C hC σ hσ` approximates `f` uniformly on `ℝⁿ` for sufficiently small
bandwidth `σ > 0`. -/
public theorem gaussSmoothed_uniform_approx (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (_hpdf : IsPdf f) (hfc : Continuous f) (hf0 : VanishesAtInfinity f)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : ℝ) (hσ : 0 < σ),
      ∀ x : EuclideanSpace ℝ (Fin n), |gaussSmoothed n f C hC σ hσ x - f x| < ε := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_of_vanishesAtInfinity hfc hf0
  have huc := uniformContinuous_of_vanishesAtInfinity hfc hf0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := multivariateGaussianPDF n 0 C hC
  have hφpdf : IsPdf φ := isPdf_multivariateGaussianPDF' n 0 C hC
  have hφint : Integrable φ volume := integrable_of_isPdf hφpdf
  -- Choose a natural radius `R` so that the Gaussian tail mass is `< ε / (4 M)`.
  have htail := setIntegral_tail_tendsto' hφint (Filter.Eventually.of_forall hφpdf.1)
  have htgt : 0 < ε / (4 * M) := by positivity
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htail (ε / (4 * M)) htgt)
  have hRtail :
    ∫ v in {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖}, φ v ∂volume < ε / (4 * M) := by
    have hd := hR R le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg
        (setIntegral_nonneg (measurableSet_norm_gt' (R : ℝ)) fun v _ => hφpdf.1 v)] at hd
    exact hd
  let σ : ℝ := δ / ((R : ℝ) + 1)
  have hσpos : 0 < σ := by
    dsimp [σ]; positivity
  refine ⟨σ, hσpos, fun x => ?_⟩
  have hdiff_id :
    gaussSmoothed n f C hC σ hσpos x - f x =
      ∫ v : EuclideanSpace ℝ (Fin n),
        φ v * (f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x) ∂volume := by
    have hgs :
      gaussSmoothed n f C hC σ hσpos x =
        ∫ v : EuclideanSpace ℝ (Fin n),
          φ v * f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) ∂volume := by
      unfold gaussSmoothed
      exact integral_mollifier_mul' n C hC σ hσpos _
    have hconst : f x = ∫ v : EuclideanSpace ℝ (Fin n), φ v * f x ∂volume := by
      rw [integral_mul_const, hφpdf.2, one_mul]
    have hint1 :
      Integrable
        (fun v : EuclideanSpace ℝ (Fin n) =>
          φ v * f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))))
        volume := by
      refine (hφint.mul_const M).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
      · exact
          ((multivariateGaussianPDF_continuous n 0 C hC).mul
              (hfc.comp (continuous_const.sub (continuous_const_smul σ)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφpdf.1 v)]
        exact mul_le_mul_of_nonneg_left (hM _) (hφpdf.1 v)
    have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin n) => φ v * f x) volume :=
      hφint.mul_const (f x)
    have hdiff_sub :
      (∫ v : EuclideanSpace ℝ (Fin n),
            φ v * f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) ∂volume) -
          (∫ v : EuclideanSpace ℝ (Fin n), φ v * f x ∂volume) =
        ∫ v : EuclideanSpace ℝ (Fin n),
          φ v * (f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x) ∂volume := by
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun v => (mul_sub _ _ _).symm)
    rw [← hdiff_sub, hgs]; congr 1
  rw [hdiff_id]
  have hdom :
    ∀ v : EuclideanSpace ℝ (Fin n),
      |φ v * (f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x)| ≤
        φ v * (ε / 2) +
          Set.indicator {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖} (fun v => (2 * M) * φ v)
            v := by
    intro v
    rw [abs_mul, abs_of_nonneg (hφpdf.1 v)]
    by_cases hv : ‖v‖ ≤ (R : ℝ)
    · have hnot : v ∉ {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖} := by simp [not_lt.mpr hv]
      rw [Set.indicator_of_notMem hnot, add_zero]
      have hdist : dist (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) x < δ := by
        rw [dist_eq_norm]
        have hsub : WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ)) - x = -(σ • v) := by
          apply WithLp.ofLp_injective 2
          ext i; simp
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hσpos.le]
        dsimp [σ]
        calc
          δ / ((R : ℝ) + 1) * ‖v‖ ≤ δ / ((R : ℝ) + 1) * (R : ℝ) :=
            mul_le_mul_of_nonneg_left hv (by positivity)
          _ < δ / ((R : ℝ) + 1) * ((R : ℝ) + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = δ := div_mul_cancel₀ _ (by positivity)
      have hfdiff : |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x| ≤ ε / 2 := by
        have := hδ hdist
        rw [Real.dist_eq] at this
        exact this.le
      exact mul_le_mul_of_nonneg_left hfdiff (hφpdf.1 v)
    · push Not at hv
      have hmem : v ∈ {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖} := hv
      rw [Set.indicator_of_mem hmem]
      have hfdiff : |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x| ≤ 2 * M := by
        calc
          |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x| ≤
              |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ)))| + |f x| :=
            abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      have h1 :
        φ v * |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x| ≤
          (2 * M) * φ v := by
        rw [mul_comm (2 * M)]; exact mul_le_mul_of_nonneg_left hfdiff (hφpdf.1 v)
      linarith [mul_nonneg (hφpdf.1 v) (half_pos hε).le]
  have hint_abs :
    Integrable
      (fun v : EuclideanSpace ℝ (Fin n) =>
        |φ v * (f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x)|)
      volume := by
    refine (hφint.mul_const (2 * M)).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact
        (((multivariateGaussianPDF_continuous n 0 C hC).mul
              ((hfc.comp (continuous_const.sub (continuous_const_smul σ))).sub
                continuous_const)).abs).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hφpdf.1 v)]
      have hfdiff : |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x| ≤ 2 * M := by
        calc
          |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x| ≤
              |f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ)))| + |f x| :=
            abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      exact mul_le_mul_of_nonneg_left hfdiff (hφpdf.1 v)
  have hint_d1 : Integrable (fun v : EuclideanSpace ℝ (Fin n) => φ v * (ε / 2)) volume :=
    hφint.mul_const (ε / 2)
  have hint_d2 :
    Integrable
      (Set.indicator {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖} (fun v => (2 * M) * φ v))
      volume :=
    (hφint.const_mul (2 * M)).indicator (measurableSet_norm_gt' (R : ℝ))
  calc
    |∫ v : EuclideanSpace ℝ (Fin n),
            φ v * (f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x) ∂volume| ≤
        ∫ v : EuclideanSpace ℝ (Fin n),
          |φ v * (f (WithLp.toLp 2 ((x : Fin n → ℝ) - σ • (v : Fin n → ℝ))) - f x)| ∂volume :=
      abs_integral_le_integral_abs
    _ ≤
        ∫ v : EuclideanSpace ℝ (Fin n),
          (φ v * (ε / 2) +
            Set.indicator {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖} (fun v => (2 * M) * φ v)
              v) ∂volume :=
      integral_mono hint_abs (hint_d1.add hint_d2) hdom
    _ =
        (∫ v : EuclideanSpace ℝ (Fin n), φ v * (ε / 2) ∂volume) +
          ∫ v in {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖}, (2 * M) * φ v ∂volume :=
      by rw [integral_add hint_d1 hint_d2, integral_indicator (measurableSet_norm_gt' (R : ℝ))]
    _ = ε / 2 + (2 * M) * ∫ v in {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖}, φ v ∂volume := by
      rw [integral_mul_const, hφpdf.2, one_mul, integral_const_mul]
    _ < ε / 2 + (2 * M) * (ε / (4 * M)) := by
      have hlt := mul_lt_mul_of_pos_left hRtail (by positivity : 0 < 2 * M)
      linarith
    _ = ε := by
      field_simp; ring

/-- **Step 2 (uniform quantization)**: for a fixed bandwidth `σ > 0`, a measurable PDF `f`, and
any `ε > 0`, there exist a lattice spacing `δ > 0` and integer half-width `N : ℕ` such that the
finite GMM `gmmApprox n f C hC σ hσ δ N` approximates `gaussSmoothed n f C hC σ hσ` within `ε`
uniformly on all of `ℝⁿ`. -/
public theorem gmmApprox_uniform_approx (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hpdf : IsPdf f)
    (hfm : Measurable f) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ) (hσ : 0 < σ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (N : ℕ),
      ∀ x : EuclideanSpace ℝ (Fin n),
        |gmmApprox n f C hC σ hσ δ N x - gaussSmoothed n f C hC σ hσ x| < ε := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := mollifier n C hC σ hσ
  have hψ_nn : ∀ u, 0 ≤ ψ u := mollifier_nonneg' n C hC σ hσ
  have hψ_le0 : ∀ u, ψ u ≤ ψ 0 := mollifier_le_zero' n C hC σ hσ
  have hψ0_pos : 0 < ψ 0 := by
    have heq := mollifier_sub_eq_multivariateGaussianPDF n C hC σ hσ 0 0
    have h0 : ψ 0 = multivariateGaussianPDF n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) 0 := by
      simpa [ψ] using heq
    rw [h0]
    exact multivariateGaussianPDF_pos' n 0 ((σ ^ 2) • C) (posDef_sq_smul hC hσ) 0
  have hψ_uc := uniformContinuous_mollifier n C hC σ hσ
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuous_iff.mp hψ_uc (ε / 2) (half_pos hε)
  -- Pick `δ > 0` so that `δ * √n < η`.
  let δ : ℝ := η / (Real.sqrt (n : ℝ) + 1)
  have hδpos : 0 < δ := by
    dsimp [δ]; positivity
  -- Pick `N : ℕ` so that the outside-the-box mass of `f` is `< ε / (4 * ψ 0)`.
  have hfint : Integrable f volume := integrable_of_isPdf hpdf
  have htail := setIntegral_tail_tendsto' hfint (Filter.Eventually.of_forall hpdf.1)
  have htgt : 0 < ε / (4 * ψ 0) := by positivity
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htail (ε / (4 * ψ 0)) htgt)
  have hRtail :
    ∫ t in {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖}, f t ∂volume < ε / (4 * ψ 0) := by
    have hd := hR R le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg (measurableSet_norm_gt' (R : ℝ)) fun t _ => hpdf.1 t)] at hd
    exact hd
  let N : ℕ := ⌈(R : ℝ) / δ⌉₊ + 1
  have hNδ : (R : ℝ) < (N : ℝ) * δ := by
    have h1 : (R : ℝ) / δ ≤ (⌈(R : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(R : ℝ) / δ⌉₊ : ℝ) < (N : ℝ) := by
      dsimp [N]; push_cast; linarith
    exact (div_lt_iff₀ hδpos).mp (lt_of_le_of_lt h1 h2)
  have hcomp_sub : (coveredBox n δ N)ᶜ ⊆ {y : EuclideanSpace ℝ (Fin n) | (R : ℝ) < ‖y‖} :=
    compl_coveredBox_subset_norm_gt hδpos hNδ
  have hbox_meas : MeasurableSet (coveredBox n δ N) := measurableSet_coveredBox n δ N
  have hmass_compl :
    1 - ∑ k ∈ gridFinset n N, cellWeight f δ k = ∫ t in (coveredBox n δ N)ᶜ, f t ∂volume := by
    have hsum : ∑ k ∈ gridFinset n N, cellWeight f δ k = ∫ t in coveredBox n δ N, f t ∂volume :=
      sum_setIntegral_cell hδpos N f hfint
    rw [hsum]
    have hsplit :
      (∫ t in coveredBox n δ N, f t ∂volume) + ∫ t in (coveredBox n δ N)ᶜ, f t ∂volume =
        ∫ t, f t ∂volume :=
      integral_add_compl hbox_meas hfint
    linarith [hpdf.2]
  have hmass_compl_lt : 1 - ∑ k ∈ gridFinset n N, cellWeight f δ k < ε / (4 * ψ 0) := by
    rw [hmass_compl]
    refine lt_of_le_of_lt ?_ hRtail
    exact
      setIntegral_mono_set hfint.integrableOn (Filter.Eventually.of_forall hpdf.1)
        hcomp_sub.eventuallyLE
  have hmass_compl_nn : 0 ≤ 1 - ∑ k ∈ gridFinset n N, cellWeight f δ k := by
    rw [hmass_compl]
    exact setIntegral_nonneg hbox_meas.compl fun t _ => hpdf.1 t
  refine ⟨δ, hδpos, N, fun x => ?_⟩
  -- Rewrite `gaussSmoothed` as `∫ t, ψ (x - t) * f t`.
  have hgs_eq :
    gaussSmoothed n f C hC σ hσ x =
      ∫ t : EuclideanSpace ℝ (Fin n),
        f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) ∂volume := by
    unfold gaussSmoothed
    have hfun2 :
      (fun t : EuclideanSpace ℝ (Fin n) =>
          ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) * f t) =
        (fun t : EuclideanSpace ℝ (Fin n) =>
          f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) := by
      funext t; ring
    have htrans_neg :
      ∫ u : EuclideanSpace ℝ (Fin n),
          ψ u * f (WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ))) ∂volume =
        ∫ t : EuclideanSpace ℝ (Fin n),
          ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) * f t ∂volume := by
      have hneg :=
        MeasureTheory.integral_neg_eq_self
          (fun u : EuclideanSpace ℝ (Fin n) =>
            ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ))) * f u)
          volume
      have hadd :=
        MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (fun u : EuclideanSpace ℝ (Fin n) =>
            ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ))) * f u)
          x
      have hneg' :
        ∫ u : EuclideanSpace ℝ (Fin n),
            ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (x + -u : EuclideanSpace ℝ (Fin n)).ofLp)) *
              f (x + -u) ∂volume =
          ∫ u : EuclideanSpace ℝ (Fin n),
            ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (x + u : EuclideanSpace ℝ (Fin n)).ofLp)) *
              f (x + u) ∂volume :=
        MeasureTheory.integral_neg_eq_self
          (fun u : EuclideanSpace ℝ (Fin n) =>
            ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (x + u : EuclideanSpace ℝ (Fin n)).ofLp)) *
              f (x + u))
          volume
      calc
        ∫ u : EuclideanSpace ℝ (Fin n),
              ψ u * f (WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ))) ∂volume =
            ∫ u : EuclideanSpace ℝ (Fin n),
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (x + -u : EuclideanSpace ℝ (Fin n)).ofLp)) *
                f (x + -u) ∂volume :=
          by
          congr 1; funext u
          have h1 : WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ)) = x + -u := by
            apply WithLp.ofLp_injective 2; ext i; simp [sub_eq_add_neg]
          have h2 :
            WithLp.toLp 2 ((x : Fin n → ℝ) - (x + -u : EuclideanSpace ℝ (Fin n)).ofLp) = u := by
            apply WithLp.ofLp_injective 2; ext i; simp
          rw [h1, h2]
        _ =
            ∫ u : EuclideanSpace ℝ (Fin n),
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (x + u : EuclideanSpace ℝ (Fin n)).ofLp)) *
                f (x + u) ∂volume :=
          hneg'
        _ =
            ∫ t : EuclideanSpace ℝ (Fin n),
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) * f t ∂volume :=
          hadd
    rw [htrans_neg, hfun2]
  -- Bound the pointwise difference on `coveredBox` by `ε / 2` and outside by `ε / 4 + ε / 4`.
  have hcell_int :
    ∀ k ∈ gridFinset n N,
      IntegrableOn
        (fun t : EuclideanSpace ℝ (Fin n) =>
          f t *
            (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))))
        (cell δ k) volume := by
    intro k _
    refine
      (hfint.const_mul (2 * ψ 0)).integrableOn.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact
        (hfm.mul
            (measurable_const.sub
              ((measurable_mollifier n C hC σ hσ).comp
                (continuous_const.sub continuous_id).measurable))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdf.1 t)]
      have hbd :
        |ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))| ≤
          2 * ψ 0 := by
        calc
          |ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                  ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))| ≤
              |ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ)))| +
                |ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))| :=
            abs_sub _ _
          _ =
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) +
                ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) :=
            by rw [abs_of_nonneg (hψ_nn _), abs_of_nonneg (hψ_nn _)]
          _ ≤ ψ 0 + ψ 0 := add_le_add (hψ_le0 _) (hψ_le0 _)
          _ = 2 * ψ 0 := by ring
      rw [mul_comm (2 * ψ 0)]
      exact mul_le_mul_of_nonneg_left hbd (hpdf.1 t)
  have hcell_bound :
    ∀ k ∈ gridFinset n N,
      |∫ t in cell δ k,
            f t *
              (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume| ≤
        (ε / 2) * cellWeight f δ k := by
    intro k _
    calc
      |∫ t in cell δ k,
              f t *
                (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                  ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume| ≤
          ∫ t in cell δ k,
            |f t *
                (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                  ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))))| ∂volume :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t in cell δ k, (ε / 2) * f t ∂volume := by
        refine
          setIntegral_mono_on ?_ (hfint.const_mul (ε / 2)).integrableOn (measurableSet_cell δ k)
            fun t ht => ?_
        · exact (hcell_int k (by assumption)).abs
        · rw [abs_mul, abs_of_nonneg (hpdf.1 t), mul_comm (ε / 2)]
          have hdist :
            dist (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ)))
                (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) <
              η := by
            rw [dist_eq_norm]
            have hsub :
              WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ)) -
                  WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)) =
                t - gridPoint δ k := by
              apply WithLp.ofLp_injective 2; ext i; simp
            rw [hsub, norm_sub_rev]
            have hgp := norm_gridPoint_sub_le_of_mem_cell hδpos ht
            dsimp [δ] at hgp
            calc
              ‖gridPoint δ k - t‖ ≤ η / (Real.sqrt (n : ℝ) + 1) * Real.sqrt (n : ℝ) := hgp
              _ < η / (Real.sqrt (n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) :=
                mul_lt_mul_of_pos_left (by linarith) (by positivity)
              _ = η := div_mul_cancel₀ _ (by positivity)
          have hψdiff := hη hdist
          rw [Real.dist_eq] at hψdiff
          exact mul_le_mul_of_nonneg_left hψdiff.le (hpdf.1 t)
      _ = (ε / 2) * cellWeight f δ k := by
        rw [integral_const_mul]; rfl
  have hsum_int :
    ∀ k ∈ gridFinset n N,
      IntegrableOn
        (fun t : EuclideanSpace ℝ (Fin n) =>
          f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))))
        (cell δ k) volume := by
    intro k _
    refine (hfint.const_mul (ψ 0)).integrableOn.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact
        (hfm.mul
            ((measurable_mollifier n C hC σ hσ).comp
              (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdf.1 t), abs_of_nonneg (hψ_nn _),
        mul_comm (ψ 0)]
      exact mul_le_mul_of_nonneg_left (hψ_le0 _) (hpdf.1 t)
  have hfull_int :
    Integrable
      (fun t : EuclideanSpace ℝ (Fin n) =>
        f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))))
      volume := by
    refine (hfint.const_mul (ψ 0)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact
        (hfm.mul
            ((measurable_mollifier n C hC σ hσ).comp
              (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdf.1 t), abs_of_nonneg (hψ_nn _),
        mul_comm (ψ 0)]
      exact mul_le_mul_of_nonneg_left (hψ_le0 _) (hpdf.1 t)
  have hbox_decomp :
    gmmApprox n f C hC σ hσ δ N x - gaussSmoothed n f C hC σ hσ x =
      (∑ k ∈ gridFinset n N,
            ∫ t in cell δ k,
              f t *
                (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                  ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume) +
          (1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ x -
        ∫ t in (coveredBox n δ N)ᶜ,
          f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) ∂volume := by
    unfold gmmApprox
    rw [hgs_eq, ← integral_add_compl hbox_meas hfull_int, ←
      sum_setIntegral_cell hδpos N _ hfull_int]
    have hsum_eq :
      ∑ k ∈ gridFinset n N,
            cellWeight f δ k * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
          ∑ k ∈ gridFinset n N,
            ∫ t in cell δ k, f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) ∂volume =
        ∑ k ∈ gridFinset n N,
          ∫ t in cell δ k,
            f t *
              (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcw :
        cellWeight f δ k * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) =
          ∫ t in cell δ k,
            f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) ∂volume := by
        rw [integral_mul_const]; rfl
      rw [hcw, ← integral_sub (hfint.mul_const _).integrableOn (hsum_int k hk)]
      congr 1; ext t; ring
    linarith
  rw [hbox_decomp]
  have hterm1 :
    |∑ k ∈ gridFinset n N,
          ∫ t in cell δ k,
            f t *
              (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume| ≤
      ε / 2 := by
    calc
      |∑ k ∈ gridFinset n N,
              ∫ t in cell δ k,
                f t *
                  (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                    ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume| ≤
          ∑ k ∈ gridFinset n N,
            |∫ t in cell δ k,
                f t *
                  (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                    ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ gridFinset n N, (ε / 2) * cellWeight f δ k :=
        Finset.sum_le_sum fun k hk => hcell_bound k hk
      _ = (ε / 2) * ∑ k ∈ gridFinset n N, cellWeight f δ k := by rw [← Finset.mul_sum]
      _ ≤ (ε / 2) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (half_pos hε).le
        linarith
      _ = ε / 2 := mul_one _
  have hterm2 : |(1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ x| < ε / 4 := by
    rw [abs_of_nonneg (mul_nonneg hmass_compl_nn (hψ_nn x))]
    calc
      (1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ x ≤
          (1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ 0 :=
        mul_le_mul_of_nonneg_left (hψ_le0 x) hmass_compl_nn
      _ < (ε / (4 * ψ 0)) * ψ 0 := mul_lt_mul_of_pos_right hmass_compl_lt hψ0_pos
      _ = ε / 4 := by field_simp
  have hterm3 :
    |∫ t in (coveredBox n δ N)ᶜ,
          f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) ∂volume| <
      ε / 4 := by
    rw [abs_of_nonneg
        (setIntegral_nonneg hbox_meas.compl fun t _ => mul_nonneg (hpdf.1 t) (hψ_nn _))]
    calc
      ∫ t in (coveredBox n δ N)ᶜ,
            f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) ∂volume ≤
          ∫ t in (coveredBox n δ N)ᶜ, f t * ψ 0 ∂volume :=
        setIntegral_mono_on hfull_int.integrableOn (hfint.mul_const (ψ 0)).integrableOn
          hbox_meas.compl fun t _ => mul_le_mul_of_nonneg_left (hψ_le0 _) (hpdf.1 t)
      _ = (∫ t in (coveredBox n δ N)ᶜ, f t ∂volume) * ψ 0 := integral_mul_const _ _
      _ = (1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ 0 := by rw [← hmass_compl]
      _ < (ε / (4 * ψ 0)) * ψ 0 := mul_lt_mul_of_pos_right hmass_compl_lt hψ0_pos
      _ = ε / 4 := by field_simp
  have htri1 :=
    abs_sub
      ((∑ k ∈ gridFinset n N,
          ∫ t in cell δ k,
            f t *
              (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
                ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume) +
        (1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ x)
      (∫ t in (coveredBox n δ N)ᶜ,
        f t * ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ))) ∂volume)
  have htri2 :=
    abs_add_le
      (∑ k ∈ gridFinset n N,
        ∫ t in cell δ k,
          f t *
            (ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ))) -
              ψ (WithLp.toLp 2 ((x : Fin n → ℝ) - (t : Fin n → ℝ)))) ∂volume)
      ((1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * ψ x)
  linarith

/-- **Theorem (Uniform GMM approximation of `C₀` PDFs, `gmm_density_uniform`)**:
Let `f : EuclideanSpace ℝ (Fin n) → ℝ` be a continuous probability density function (`IsPdf f`)
that vanishes at infinity (`VanishesAtInfinity f`), and let `C` be any positive definite matrix
(e.g., `C = 1` for isotropic Gaussians). Then there exists a sequence `g : ℕ → EuclideanSpace ℝ
(Fin n) → ℝ` such that:
1. every `g K` is a PDF (`IsPdf (g K)`);
2. every `g K` is a finite Gaussian mixture (`gmmPDF`) with common covariance `σ_K² • C`
   (`σ_K > 0`), nonnegative mixture weights summing to `1` (`IsMixtureWeights w`), and bounded
   locations;
3. `g` converges **uniformly** to `f` on all of `ℝⁿ` (`TendstoUniformly g f atTop`).

For `C = 1`, this gives the Gaussian specialization of Theorem 5(a) of Nguyen, Nguyen, Chamroukhi,
and McLachlan (2020), while landing directly in our `gmmPDF` class. -/
public theorem gmm_density_uniform (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hpdf : IsPdf f)
    (hfc : Continuous f) (hf0 : VanishesAtInfinity f) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosDef) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ K : ℕ, IsPdf (g K)) ∧
        (∀ K : ℕ,
          ∃ (m : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin m → ℝ) (μ : Fin m → Fin n → ℝ),
            IsMixtureWeights w ∧ g K = gmmPDF n m ((σ ^ 2) • C) (posDef_sq_smul hC hσ) w μ) ∧
        TendstoUniformly g f atTop := by
  have hex :
    ∀ K : ℕ,
      ∃ (gK : EuclideanSpace ℝ (Fin n) → ℝ),
        IsPdf gK ∧
          (∃ (m : ℕ) (σ : ℝ) (hσ : 0 < σ) (w : Fin m → ℝ) (μ : Fin m → Fin n → ℝ),
            IsMixtureWeights w ∧ gK = gmmPDF n m ((σ ^ 2) • C) (posDef_sq_smul hC hσ) w μ) ∧
          ∀ x : EuclideanSpace ℝ (Fin n), |f x - gK x| < (1 : ℝ) / ((K : ℝ) + 1) := by
    intro K
    let ε : ℝ := (1 : ℝ) / ((K : ℝ) + 1)
    have hε : 0 < ε := by
      dsimp [ε]; positivity
    obtain ⟨σ, hσ, hsm⟩ := gaussSmoothed_uniform_approx n f hpdf hfc hf0 C hC (half_pos hε)
    obtain ⟨δ, hδ, N, hq⟩ :=
      gmmApprox_uniform_approx n f hpdf hfc.measurable C hC σ hσ (half_pos hε)
    obtain ⟨m, w, μ, hw, _, hgmm_eq⟩ := gmmApprox_eq_gmmPDF n f hpdf C hC σ hσ hδ N
    refine
      ⟨gmmApprox n f C hC σ hσ δ N, isPdf_gmmApprox n f hpdf C hC σ hσ hδ N,
        ⟨m, σ, hσ, w, μ, hw, hgmm_eq⟩, fun x => ?_⟩
    rw [abs_sub_comm]
    have htri := abs_sub_le (gmmApprox n f C hC σ hσ δ N x) (gaussSmoothed n f C hC σ hσ x) (f x)
    linarith [hq x, hsm x]
  choose g hg_pdf hg_gmm hg_bd using hex
  refine ⟨g, hg_pdf, hg_gmm, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
  rw [Filter.eventually_atTop]
  refine ⟨K₀, fun K hK x => ?_⟩
  rw [Real.dist_eq]
  have hle : (1 : ℝ) / ((K : ℝ) + 1) ≤ (1 : ℝ) / ((K₀ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hK 1)
  exact lt_of_lt_of_le (hg_bd K x) (le_trans hle hK₀.le)
