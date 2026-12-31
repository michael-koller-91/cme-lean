module

public import Definitions
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped Matrix MatrixOrder ENNReal

/-- `(Aᵀ)⁻¹ = (A⁻¹)ᵀ` for a matrix with unit determinant, used to give the transposed matrix of
the change of variables `h ↦ y - A h` a unit. -/
theorem transpose_nonsing_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    (Aᵀ)⁻¹ = (A⁻¹)ᵀ := by
  have hTT : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul (M := A⁻¹) (N := A), Matrix.nonsing_inv_mul A hA,
      Matrix.transpose_one]
  rw [Matrix.inv_eq_right_inv hTT]

/-- The covariance matrix `Σ̃ = A⁻¹ S A⁻ᵀ` of the Gaussian obtained from the change of
variables `h ↦ y - A h` is positive definite (Step 1 of
`plan_integral_norm_gaussian_bounded.md`: "first construct `hΣ̃`"). -/
theorem sigmaTilde_posDef (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) : (A⁻¹ * S * A⁻¹ᵀ).PosDef := by
  have hATU : IsUnit Aᵀ :=
    Matrix.isUnit_iff_isUnit_det Aᵀ |>.mpr
      (by
        rw [Matrix.det_transpose]; exact hA)
  have hTU : IsUnit ((A⁻¹)ᵀ) := by
    rw [← transpose_nonsing_inv A hA]
    exact Matrix.isUnit_nonsing_inv_iff.mpr hATU
  have hstar : star ((A⁻¹)ᵀ) = A⁻¹ := by
    ext i j
    simp
  have hMid : star ((A⁻¹)ᵀ) * S * (A⁻¹)ᵀ = A⁻¹ * S * (A⁻¹)ᵀ := by rw [hstar]
  rw [← hMid, Matrix.posDef_iff_posSemidef_and_mulVec_injective]
  refine ⟨(Matrix.IsUnit.posSemidef_star_left_conjugate_iff hTU).mpr hS.posSemidef, ?_⟩
  have hcancelT : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul (M := A⁻¹) (N := A), Matrix.nonsing_inv_mul A hA,
      Matrix.transpose_one]
  have hAT : Function.Injective ((A⁻¹)ᵀ).mulVec := by
    intro x y hxy
    have h' := congrArg (fun t => (Aᵀ *ᵥ t)) hxy
    simp only [Matrix.mulVec_mulVec, hcancelT, Matrix.one_mulVec] at h'
    exact h'
  have hAS : Function.Injective S.mulVec := hS.mulVec_injective
  have hAinv : Function.Injective A⁻¹.mulVec := by
    have hNN : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
    intro x y hxy
    have h' := congrArg (fun t => (A *ᵥ t)) hxy
    simp only [Matrix.mulVec_mulVec, hNN, Matrix.one_mulVec] at h'
    exact h'
  intro v w hvw
  simp only [← Matrix.mulVec_mulVec] at hvw
  exact hAT (hAS (hAinv hvw))

/-- Auxiliary quadratic-form identity for the change of variables: with `Σ̃ = A⁻¹ S A⁻ᵀ`
and `Σ̃⁻¹ = Aᵀ S⁻¹ A`, the quadratic form of the shifted variable `h ↦ h - A⁻¹ w` equals the
quadratic form of the original variable `w ↦ w - A u` (Step 1 of
`plan_integral_norm_gaussian_bounded.md`; cf. the exponent computation in `appendix_1.tex`). -/
theorem quadForm_eq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hSdet : IsUnit S.det)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (u w : Fin n → ℝ) :
    (((A⁻¹ * S * (A⁻¹)ᵀ)⁻¹ *ᵥ (u - A⁻¹ *ᵥ w)) ⬝ᵥ (u - A⁻¹ *ᵥ w)) =
      ((S⁻¹ *ᵥ (w - A *ᵥ u)) ⬝ᵥ (w - A *ᵥ u)) := by
  have hAA : A * ((A⁻¹ * S) * (A⁻¹)ᵀ) = S * (A⁻¹)ᵀ := by
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  have h1 : Aᵀ * S⁻¹ * A * ((A⁻¹ * S) * (A⁻¹)ᵀ) = 1 := by
    have h2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
    calc
      Aᵀ * S⁻¹ * A * ((A⁻¹ * S) * (A⁻¹)ᵀ) = Aᵀ * S⁻¹ * (A * ((A⁻¹ * S) * (A⁻¹)ᵀ)) :=
        Matrix.mul_assoc _ _ _
      _ = Aᵀ * S⁻¹ * (S * (A⁻¹)ᵀ) := by rw [hAA]
      _ = (Aᵀ * S⁻¹) * (S * (A⁻¹)ᵀ) := rfl
      _ = Aᵀ * (S⁻¹ * (S * (A⁻¹)ᵀ)) := Matrix.mul_assoc _ _ _
      _ = Aᵀ * ((S⁻¹ * S) * (A⁻¹)ᵀ) := by rw [← Matrix.mul_assoc S⁻¹]
      _ = Aᵀ * (1 * (A⁻¹)ᵀ) := by rw [h2]
      _ = Aᵀ * (A⁻¹)ᵀ := by rw [Matrix.one_mul]
      _ = (A⁻¹ * A)ᵀ := by rw [← Matrix.transpose_mul (M := A⁻¹) (N := A)]
      _ = 1 := by rw [Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
  rw [Matrix.inv_eq_left_inv h1]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  rw [← neg_sub, Matrix.mulVec_neg, neg_dotProduct_neg]

/-- Step 1 of `plan_integral_norm_gaussian_bounded.md` (density identification): the weighted
Gaussian density `c * f_S (y - A h)` with `c = 1 / √det(A⁻¹ A⁻ᵀ)` is exactly the Gaussian PDF
with mean `A⁻¹ y` and covariance `Σ̃ = A⁻¹ S A⁻ᵀ` — the computation in `appendix_1.tex`
(Lemma `bound_norm`): the exponent satisfies
`(y - A h)ᵀ S⁻¹ (y - A h) = (h - A⁻¹ y)ᵀ (Aᵀ S⁻¹ A) (h - A⁻¹ y)` and `det(A⁻¹ A⁻ᵀ) = (det A)⁻²`. -/
theorem density_id (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (y : EuclideanSpace ℝ (Fin n))
    (hSig : (A⁻¹ * S * A⁻¹ᵀ).PosDef) (h : EuclideanSpace ℝ (Fin n)) :
    (1 / Real.sqrt ((A⁻¹ * A⁻¹ᵀ).det)) *
        multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) =
      multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig h := by
  have hSdetPos : 0 < S.det := hS.det_pos
  have hSU : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hSdetPos)
  have hd1 : (A⁻¹).det = (A.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv]; norm_num
  have hSigdet : ((A⁻¹ * S * (A⁻¹)ᵀ).det) = S.det / (A.det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd1, mul_comm ((A.det)⁻¹) S.det,
      mul_assoc S.det ((A.det)⁻¹) ((A.det)⁻¹), div_eq_mul_inv, ← inv_pow (A.det) 2,
      pow_two ((A.det)⁻¹)]
  have hAdet2 : ((A⁻¹ * (A⁻¹)ᵀ).det) = ((A⁻¹).det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two ((A⁻¹).det)]
  have hAdetc : (1 / Real.sqrt ((A⁻¹ * (A⁻¹)ᵀ).det)) = abs A.det := by
    rw [hAdet2, hd1, inv_pow (A.det) 2, Real.sqrt_inv, Real.sqrt_sq_eq_abs, one_div, inv_inv]
  have hKey :
    (1 / Real.sqrt ((A⁻¹ * (A⁻¹)ᵀ).det)) * (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt (S.det))⁻¹) =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt ((A⁻¹ * S * (A⁻¹)ᵀ).det))⁻¹) := by
    have hAp : A.det ≠ 0 := isUnit_iff_ne_zero.mp hA
    have hSdne : Real.sqrt S.det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSdetPos)
    have hZne : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    have hAbsne : abs A.det ≠ 0 := abs_ne_zero.mpr hAp
    rw [hAdetc, hSigdet, Real.sqrt_div (le_of_lt hSdetPos), Real.sqrt_sq_eq_abs]
    field_simp [hZne, hSdne, hAbsne]
  simp only [multivariateGaussianPDF, sub_zero]
  rw [quadForm_eq S hSU A hA]
  rw [←
    mul_assoc (1 / Real.sqrt ((A⁻¹ * (A⁻¹)ᵀ).det))
      (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹),
    hKey]

/-- Sub-step 2a of `plan_integral_norm_gaussian_bounded.md` (Step 2): the standard Gaussian
density `(2π)^(-card ι / 2) · exp(-‖x‖²/2)` integrates to `1` over `EuclideanSpace ℝ ι`.
This makes `volume.withDensity` of it a probability measure (needed for
`Measure.ext_of_charFun` in sub-step 2c) and is the `c = 0` case of Mathlib's Gaussian
Fourier integral `GaussianFourier.integral_rexp_neg_mul_sq_norm` with `b = 1/2`. -/
theorem stdGaussianDensity_integral_one {ι : Type*} [Fintype ι] :
    ∫ x : EuclideanSpace ℝ ι,
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) =
      1 := by
  have hb : 0 < (1 / 2 : ℝ) := by norm_num
  have hf : ∀ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-(1 / 2) * ‖x‖ ^ 2) :=
    fun x => by
    congr 1; ring
  have h0 :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
    simp only [hf]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ ι) hb]
    rw [finrank_euclideanSpace]
    rw [show (Real.pi / (1 / 2 : ℝ)) = 2 * Real.pi from by ring]
  have hne : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) ≠ 0 := by positivity
  rw [integral_const_mul, h0, neg_div, Real.rpow_neg, inv_mul_cancel₀ hne]
  positivity

/-- Sub-step 2b of `plan_integral_norm_gaussian_bounded.md` (Step 2): the characteristic
function of `volume.withDensity` of the standard Gaussian density is `exp(-‖t‖²/2)`,
i.e. it coincides with `charFun_stdGaussian` from Mathlib. Combined with 2a (the density
measure is a probability measure) this feeds `Measure.ext_of_charFun` in sub-step 2c. -/
theorem charFun_stdGaussianDensity {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι) :
    charFun
        (volume.withDensity
          (fun x =>
            ENNReal.ofReal
              ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2))))
        t =
      Complex.exp (-‖t‖ ^ 2 / 2) := by
  have hb : 0 < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hne : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) ≠ 0 := by positivity
  have hpos :
    ∀ x : EuclideanSpace ℝ ι,
      0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2) :=
    fun x => by positivity
  have hpoint :
    ∀ x : EuclideanSpace ℝ ι,
      (ENNReal.ofReal
              ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
                Real.exp (-(1 / 2) * ‖x‖ ^ 2))).toReal •
          Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I) =
        (Complex.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2))) *
          (Complex.ofReal (Real.exp (-(1 / 2) * ‖x‖ ^ 2)) *
            Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I)) := by
    intro x
    rw [ENNReal.toReal_ofReal (hpos x), Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have hint :
    ∀ x : EuclideanSpace ℝ ι,
      Complex.ofReal (Real.exp (-(1 / 2) * ‖x‖ ^ 2)) *
          Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I) =
        Complex.exp
          (-(Complex.ofReal (1 / 2)) * Complex.ofReal ‖x‖ ^ 2 +
            Complex.I * Complex.ofReal (inner ℝ t x)) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, real_inner_comm t x, mul_comm (Complex.ofReal (inner ℝ t x)) Complex.I]
  rw [charFun_apply]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (by simp)]
  simp only [hpoint, hint]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I t,
    finrank_euclideanSpace, ← Complex.ofReal_div,
    show (Real.pi / (1 / 2 : ℝ)) = 2 * Real.pi from by ring,
    show (((Fintype.card ι : ℕ) : ℂ) / (2 : ℂ)) = Complex.ofReal ((Fintype.card ι : ℝ) / 2) from by
      push_cast; rfl,
    ← Complex.ofReal_cpow h2pi.le ((Fintype.card ι : ℝ) / 2), neg_div,
    Real.rpow_neg h2pi.le ((Fintype.card ι : ℝ) / 2), ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul, Complex.I_sq, neg_one_mul,
    show ((4 : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 2 from by norm_num]

/-- Sub-step 2c of `plan_integral_norm_gaussian_bounded.md` (Step 2): the standard Gaussian
measure `stdGaussian` equals `volume.withDensity` of the standard Gaussian density.
Via `Measure.ext_of_charFun` it suffices to compare characteristic functions, using
`charFun_stdGaussian` (Mathlib) and `charFun_stdGaussianDensity` (sub-step 2b); the
`IsFiniteMeasure` instance on the density side is derived from sub-step 2a
(`isFiniteMeasure_withDensity` needs `∫⁻ x, ENNReal.ofReal f ∂volume ≠ ∞`, which follows
from `∫ x, f x = 1` via `ofReal_integral_eq_lintegral_ofReal`). -/
theorem stdGaussian_eq_withDensity {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity
        (fun x =>
          ENNReal.ofReal
            ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2))) := by
  have hexp : ∀ x : EuclideanSpace ℝ ι, Real.exp (-(1 / 2) * ‖x‖ ^ 2) = Real.exp (-‖x‖ ^ 2 / 2) :=
    fun x => by
    congr 1; ring
  have hint :
    ∫ x : EuclideanSpace ℝ ι,
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2) =
      1 := by
    simp only [hexp]
    exact stdGaussianDensity_integral_one
  have hfin :
    Integrable
      (fun x : EuclideanSpace ℝ ι =>
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2))
      volume :=
    Integrable.of_integral_ne_zero
      (by
        rw [hint]; norm_num)
  have hlint :
    ∫⁻ x : EuclideanSpace ℝ ι,
        ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) ∂volume =
      1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfin (Eventually.of_forall fun x => by positivity)]
    rw [hint, ENNReal.ofReal_one]
  have hmeas :
    IsFiniteMeasure
      (volume.withDensity
        (fun x : EuclideanSpace ℝ ι =>
          ENNReal.ofReal
            ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2)))) :=
    isFiniteMeasure_withDensity
      (by
        rw [hlint]; simp)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_stdGaussianDensity]

/-- Linear change of variables for integrals over `EuclideanSpace ℝ (Fin n)`: for a matrix
`B` with positive determinant, pulling the integrand back along `x ↦ μ + B x` scales the
integral by `B.det` (Step 3 of `plan_integral_norm_gaussian_bounded.md`: the substitution
`x ↦ μ + √Σ x` in the Fourier integral of the Gaussian density). -/
public theorem integral_subst {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [OpensMeasurableSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F] (n : ℕ)
    (μ : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) (hBdet : 0 < B.det)
    (f : EuclideanSpace ℝ (Fin n) → F) (hf : AEMeasurable f volume) :
    ∫ x, f x ∂volume =
      (B.det : ℝ) • ∫ x, f (μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume := by
  have hLdet : LinearMap.det (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) = B.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hLne : LinearMap.det (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) ≠ 0 := by
    rw [hLdet]; exact ne_of_gt hBdet
  have hmapL :
    Measure.map (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) volume =
      ENNReal.ofReal (B.det)⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hLne, hLdet,
      abs_of_pos (inv_pos.mpr hBdet)]
  have hmeasg :
    Measurable fun x : EuclideanSpace ℝ (Fin n) =>
      μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x := by
    fun_prop
  have hmapg :
    Measure.map
        (fun x : EuclideanSpace ℝ (Fin n) => μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
        volume =
      ENNReal.ofReal (B.det)⁻¹ • volume := by
    rw [show
        (fun x : EuclideanSpace ℝ (Fin n) =>
            μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) =
          (μ + ·) ∘ (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B)
        from rfl,
      ←
      Measure.map_map (by fun_prop : Measurable (μ + ·))
        (by fun_prop : Measurable (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B)),
      hmapL, Measure.map_smul _ (by fun_prop), MeasureTheory.map_add_left_eq_self volume μ]
  have hac :
    Measure.map
        (fun x : EuclideanSpace ℝ (Fin n) => μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
        volume ≪
      volume := by
    rw [hmapg]; exact Measure.smul_absolutelyContinuous
  have hf' :
    AEStronglyMeasurable f
      (Measure.map
        (fun x : EuclideanSpace ℝ (Fin n) => μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
        volume) :=
    (hf.mono_ac hac).aestronglyMeasurable
  have H :
    ∫ x, f (μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume =
      (B.det)⁻¹ • ∫ x, f x ∂volume := by
    calc
      ∫ x, f (μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume =
          ∫ y,
            f
              y ∂(Measure.map
              (fun x : EuclideanSpace ℝ (Fin n) =>
                μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
              volume) :=
        (integral_map (hmeasg.aemeasurable) hf').symm
      _ = ∫ y, f y ∂(ENNReal.ofReal (B.det)⁻¹ • volume) := by rw [hmapg]
      _ = (ENNReal.ofReal (B.det)⁻¹).toReal • ∫ y, f y ∂volume := integral_smul_measure _ _
      _ = (B.det)⁻¹ • ∫ y, f y ∂volume := by rw [ENNReal.toReal_ofReal (by positivity)]
  rw [H, smul_smul, mul_inv_cancel₀ (ne_of_gt hBdet), one_smul]

/-- The quadratic form of `√Σ`: with `B = CFC.sqrt S` the positive square root of a positive
definite matrix `S`, the quadratic form of the transformed variable `h ↦ B h` collapses to
`‖h‖²` (Step 3: reduction of the Gaussian integral to the standard Gaussian integral). -/
theorem quadForm_sqrt_eq_norm_sq (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∀ h : EuclideanSpace ℝ (Fin n),
      (S⁻¹ *ᵥ (CFC.sqrt S *ᵥ (h : Fin n → ℝ))) ⬝ᵥ (CFC.sqrt S *ᵥ (h : Fin n → ℝ)) = ‖h‖ ^ 2 := by
  have hSdetpos : 0 < S.det := hS.det_pos
  have hS0 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S with hBdef
  have hBB : B * B = S := CFC.sqrt_mul_sqrt_self S hS0
  have hBnn : 0 ≤ B := by
    rw [hBdef]; exact CFC.sqrt_nonneg S
  have hBher : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hBnn).1
  have hBdetSq : B.det ^ 2 = S.det := by rw [pow_two, ← Matrix.det_mul, hBB]
  have hBdetNN : 0 ≤ B.det := (Matrix.nonneg_iff_posSemidef.mp hBnn).det_nonneg
  have hBdetEq : B.det = Real.sqrt S.det :=
    ((Real.sqrt_eq_iff_eq_sq (le_of_lt hSdetpos) hBdetNN).mpr hBdetSq.symm).symm
  have hBdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr
      (by
        rw [hBdetEq]; exact ne_of_gt (Real.sqrt_pos.mpr hSdetpos))
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hSdetpos)
  have hBT : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hBher
  have h1eq : (S⁻¹ * B) * B = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.mul_assoc, hBB, Matrix.nonsing_inv_mul S hSdet]
  have h1 : B⁻¹ = S⁻¹ * B := Matrix.inv_eq_left_inv h1eq
  intro h
  set h' : Fin n → ℝ := (h : Fin n → ℝ) with hh'
  calc
    (S⁻¹ *ᵥ (B *ᵥ h')) ⬝ᵥ (B *ᵥ h') = ((S⁻¹ * B) *ᵥ h') ⬝ᵥ (B *ᵥ h') := by rw [Matrix.mulVec_mulVec]
    _ = (B⁻¹ *ᵥ h') ⬝ᵥ (B *ᵥ h') := by rw [h1]
    _ = h' ⬝ᵥ (Bᵀ *ᵥ (B⁻¹ *ᵥ h')) := (Matrix.dotProduct_transpose_mulVec B h' (B⁻¹ *ᵥ h')).symm
    _ = h' ⬝ᵥ ((B * B⁻¹) *ᵥ h') := by rw [hBT, Matrix.mulVec_mulVec]
    _ = h' ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ h') := by rw [Matrix.mul_nonsing_inv B hBdet]
    _ = h' ⬝ᵥ h' := by rw [Matrix.one_mulVec]
    _ = ‖h‖ ^ 2 := by
      calc
        h' ⬝ᵥ h' = h' ⬝ᵥ star h' := by rw [show star h' = h' from by simp]
        _ = inner ℝ (WithLp.toLp 2 h') (WithLp.toLp 2 h') :=
          (EuclideanSpace.inner_toLp_toLp h' h').symm
        _ = ‖WithLp.toLp 2 h'‖ ^ 2 := real_inner_self_eq_norm_sq _
        _ = ‖h‖ ^ 2 := rfl

/-- Core: Fourier transform of the standard Gaussian density at general frequency `w`. -/
theorem stdGaussianDensity_ft {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι,
        Complex.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) *
          Complex.exp (Complex.ofReal (inner ℝ x w) * Complex.I) =
      ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) : ℝ) * Complex.exp (-‖w‖ ^ 2 / 2) := by
  have hb : 0 < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hexp : ∀ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-(1 / 2) * ‖x‖ ^ 2) :=
    fun x => by
    congr 1; ring
  have hint :
    ∀ x : EuclideanSpace ℝ ι,
      Complex.ofReal (Real.exp (-(1 / 2) * ‖x‖ ^ 2)) *
          Complex.exp (Complex.ofReal (inner ℝ x w) * Complex.I) =
        Complex.exp
          (-(Complex.ofReal (1 / 2)) * Complex.ofReal ‖x‖ ^ 2 +
            Complex.I * Complex.ofReal (inner ℝ w x)) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, real_inner_comm w x, mul_comm (Complex.ofReal (inner ℝ w x)) Complex.I]
  simp only [hexp, hint]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w, finrank_euclideanSpace, ←
    Complex.ofReal_div, show (Real.pi / (1 / 2 : ℝ)) = 2 * Real.pi from by ring,
    show (((Fintype.card ι : ℕ) : ℂ) / (2 : ℂ)) = Complex.ofReal ((Fintype.card ι : ℝ) / 2) from by
      push_cast; rfl,
    ← Complex.ofReal_cpow h2pi.le ((Fintype.card ι : ℝ) / 2), Complex.I_sq, neg_one_mul,
    show ((4 : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 2 from by norm_num]

/-- Step 3 of `plan_integral_norm_gaussian_bounded.md` (Fourier characterization): the
characteristic function of the Gaussian measure with mean `μ` and positive definite
covariance `S`, realized as `volume.withDensity` of the Gaussian PDF
`multivariateGaussianPDF`, is `exp(i⟨t, μ⟩ - ⟨t, S t⟩ / 2)`, matching the characteristic
function of Mathlib's `multivariateGaussian μ S` (via `charFun_multivariateGaussian`).
The proof substitutes `x ↦ μ + √Σ x` (`integral_subst`), splits the pointwise integrand
(`hsplit`), extracts the constant factors, and evaluates the remaining standard Gaussian
Fourier integral (`stdGaussianDensity_ft`). -/
theorem multivariateGaussian_eq_withDensity (n : ℕ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (t : EuclideanSpace ℝ (Fin n)) :
    charFun
        (volume.withDensity
          (fun x => ENNReal.ofReal (multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x)))
        t =
      Complex.exp
        (Complex.ofReal (inner ℝ t μ) * Complex.I -
          Complex.ofReal ((t : Fin n → ℝ) ⬝ᵥ S *ᵥ (t : Fin n → ℝ)) / 2) := by
  -- CFC bundle
  have hSdetpos : 0 < S.det := hS.det_pos
  have hS0 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S with hBdef
  have hBB : B * B = S := CFC.sqrt_mul_sqrt_self S hS0
  have hBnn : 0 ≤ B := by
    rw [hBdef]; exact CFC.sqrt_nonneg S
  have hBher : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hBnn).1
  have hBdetSq : B.det ^ 2 = S.det := by rw [pow_two, ← Matrix.det_mul, hBB]
  have hBdetNN : 0 ≤ B.det := (Matrix.nonneg_iff_posSemidef.mp hBnn).det_nonneg
  have hBdetEq : B.det = Real.sqrt S.det :=
    ((Real.sqrt_eq_iff_eq_sq (le_of_lt hSdetpos) hBdetNN).mpr hBdetSq.symm).symm
  have hBdetpos : 0 < B.det := by
    rw [hBdetEq]; exact Real.sqrt_pos.mpr hSdetpos
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hBdetpos)
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hSdetpos)
  have hBT : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hBher
  have hquad' :
    ∀ h : EuclideanSpace ℝ (Fin n),
      (S⁻¹ *ᵥ (B *ᵥ (h : Fin n → ℝ))) ⬝ᵥ (B *ᵥ (h : Fin n → ℝ)) = ‖h‖ ^ 2 := by
    intro h; rw [← hBdef] at *; exact quadForm_sqrt_eq_norm_sq n S hS h
  -- bridges
  have hcoep :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ((μ + Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B x : EuclideanSpace ℝ (Fin n)) :
            Fin n → ℝ) -
          (μ : Fin n → ℝ) =
        B *ᵥ (x : Fin n → ℝ) := by
    intro x
    rw [WithLp.ofLp_add, add_sub_cancel_left]
    rfl
  have hinner :
    ∀ (x y : EuclideanSpace ℝ (Fin n)),
      inner ℝ x (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B y) = x ⬝ᵥ B *ᵥ (y : Fin n → ℝ) :=
    fun x y => Matrix.inner_toEuclideanCLM B x y
  have hcoLt :
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t : Fin n → ℝ) = B *ᵥ (t : Fin n → ℝ) := rfl
  have hbridge :
    ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℝ (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B x) t =
        inner ℝ x (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t) := by
    intro x
    rw [real_inner_comm, hinner t x, ← Matrix.dotProduct_transpose_mulVec, hBT, ← hinner]
  -- PDF facts
  have hpdf :
    ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x =
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
          Real.exp
            (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                  ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                2)) :=
    fun _ => rfl
  have hP' : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hP'0 : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have hSqrt0 : Real.sqrt S.det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSdetpos)
  have hpos :
    ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x := by
    intro x
    rw [hpdf x]
    exact
      mul_nonneg
        (inv_nonneg.mpr (mul_nonneg (le_of_lt hP') (le_of_lt (Real.sqrt_pos.mpr hSdetpos))))
        (le_of_lt (Real.exp_pos _))
  have hpoint :
    ∀ x : EuclideanSpace ℝ (Fin n),
      (ENNReal.ofReal (multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x)).toReal •
          Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I) =
        Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
          (Complex.ofReal
              (Real.exp
                (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                      ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                    2))) *
            Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I)) := by
    intro x
    rw [ENNReal.toReal_ofReal (hpos x), hpdf x, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have hmeasP :
    AEMeasurable (fun x => ENNReal.ofReal (multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x))
      volume := by
    have hinner_meas :
      Measurable
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
            Real.exp
              (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                    ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                  2))) := by
      fun_prop
    have hRHS :
      AEMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal
            (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
              Real.exp
                (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                      ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                    2))))
        volume :=
      (ENNReal.measurable_ofReal.comp hinner_meas).aemeasurable
    exact hRHS.congr (Filter.Eventually.of_forall (fun x => by simp only [hpdf]))
  have htop :
    ∀ᵐ x ∂volume, ENNReal.ofReal (multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x) < ∞ := by simp
  -- norm bridge and scalar identities
  have hnorm2 :
    ‖Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t‖ ^ 2 =
      (t : Fin n → ℝ) ⬝ᵥ S *ᵥ (t : Fin n → ℝ) := by
    rw [← real_inner_self_eq_norm_sq, hinner (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t) t,
      hcoLt, ← Matrix.dotProduct_transpose_mulVec, hBT, Matrix.mulVec_mulVec, hBB]
  have hscal :
    B.det * (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (2 * Real.pi) ^ ((n : ℝ) / 2)) =
      1 := by
    rw [hBdetEq,
      mul_comm (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹)
        ((2 * Real.pi) ^ ((n : ℝ) / 2)),
      ← mul_assoc, mul_comm (Real.sqrt S.det) ((2 * Real.pi) ^ ((n : ℝ) / 2)),
      mul_inv_cancel₀ (mul_ne_zero hP'0 hSqrt0)]
  have hscalC :
    Complex.ofReal B.det *
        (Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
          Complex.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2))) =
      1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hscal, Complex.ofReal_one]
  have hfin :
    Complex.exp (Complex.ofReal (inner ℝ t μ) * Complex.I) *
        Complex.exp (Complex.ofReal (-((t : Fin n → ℝ) ⬝ᵥ S *ᵥ (t : Fin n → ℝ))) / 2) =
      Complex.exp
        (Complex.ofReal (inner ℝ t μ) * Complex.I -
          Complex.ofReal ((t : Fin n → ℝ) ⬝ᵥ S *ᵥ (t : Fin n → ℝ)) / 2) := by
    rw [Complex.ofReal_neg, neg_div, ← Complex.exp_add, sub_eq_add_neg]
  -- pointwise splitting after substitution
  have hsplit :
    ∀ x : EuclideanSpace ℝ (Fin n),
      Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
          (Complex.ofReal
              (Real.exp
                (-(((S⁻¹ *ᵥ
                        (((μ + Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B x :
                              EuclideanSpace ℝ (Fin n)) :
                            Fin n → ℝ) -
                          (μ : Fin n → ℝ))) ⬝ᵥ
                      (((μ + Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B x :
                            EuclideanSpace ℝ (Fin n)) :
                          Fin n → ℝ) -
                        (μ : Fin n → ℝ))) /
                    2))) *
            Complex.exp
              (Complex.ofReal (inner ℝ (μ + Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B x) t) *
                Complex.I)) =
        (Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
            Complex.exp (Complex.ofReal (inner ℝ μ t) * Complex.I)) *
          (Complex.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) *
            Complex.exp
              (Complex.ofReal (inner ℝ x (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t)) *
                Complex.I)) := by
    intro x
    rw [hcoep x, hquad' x, ← neg_div, inner_add_left, Complex.ofReal_add, add_mul, hbridge x,
      Complex.exp_add]
    ring
  -- rearrangement and exponent normalization for the endgame
  have hrearr :
    Complex.ofReal B.det *
        ((Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
            Complex.exp (Complex.ofReal (inner ℝ μ t) * Complex.I)) *
          (Complex.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)) *
            Complex.exp (Complex.ofReal (-((t : Fin n → ℝ) ⬝ᵥ S *ᵥ (t : Fin n → ℝ))) / 2))) =
      (Complex.ofReal B.det *
          (Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
            Complex.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)))) *
        (Complex.exp (Complex.ofReal (inner ℝ μ t) * Complex.I) *
          Complex.exp (Complex.ofReal (-((t : Fin n → ℝ) ⬝ᵥ S *ᵥ (t : Fin n → ℝ))) / 2)) := by
    ring
  -- substitution
  have hsub :=
    integral_subst n μ B hBdetpos
      (fun x =>
        Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
          (Complex.ofReal
              (Real.exp
                (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                      ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                    2))) *
            Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I)))
      (by fun_prop)
  -- substitution + pointwise splitting + const extraction, in one step (defeq-chained,
  -- no brittle `rw` matching of the substituted integrand)
  have hstep2 :
    ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
          (Complex.ofReal
              (Real.exp
                (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                      ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                    2))) *
            Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I)) ∂volume =
      (B.det : ℝ) •
        ((Complex.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) *
            Complex.exp (Complex.ofReal (inner ℝ μ t) * Complex.I)) *
          ∫ x : EuclideanSpace ℝ (Fin n),
            Complex.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) *
              Complex.exp
                (Complex.ofReal (inner ℝ x (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t)) *
                  Complex.I) ∂volume) := by
    refine
      Eq.trans hsub
        (congrArg ((B.det : ℝ) • ·)
          (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun y => hsplit y)))
            (integral_const_mul _
              (fun x : EuclideanSpace ℝ (Fin n) =>
                Complex.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) *
                  Complex.exp
                    (Complex.ofReal (inner ℝ x (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t)) *
                      Complex.I)))))
  rw [charFun_apply]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeasP htop]
  simp only [hpoint]
  rw [hstep2, Complex.real_smul,
    stdGaussianDensity_ft (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B t)]
  simp only [Fintype.card_fin]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, hnorm2, hrearr, hscalC, one_mul,
    real_inner_comm t μ, hfin]

/-- Step 4 of `plan_integral_norm_gaussian_bounded.md`: the multivariate Gaussian PDF with mean
`μ` and positive definite covariance `S` integrates to `1` over `EuclideanSpace ℝ (Fin n)`
(substitution `x ↦ μ + √Σ x` via `integral_subst`, reducing to the standard Gaussian integral
`stdGaussianDensity_integral_one`). -/
public theorem integral_multivariateGaussianPDF_one (n : ℕ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x ∂volume =
      1 := by
  -- CFC bundle (same as in `multivariateGaussian_eq_withDensity`)
  have hSdetpos : 0 < S.det := hS.det_pos
  have hS0 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S with hBdef
  have hBB : B * B = S := CFC.sqrt_mul_sqrt_self S hS0
  have hBnn : 0 ≤ B := by
    rw [hBdef]; exact CFC.sqrt_nonneg S
  have hBher : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hBnn).1
  have hBdetSq : B.det ^ 2 = S.det := by rw [pow_two, ← Matrix.det_mul, hBB]
  have hBdetNN : 0 ≤ B.det := (Matrix.nonneg_iff_posSemidef.mp hBnn).det_nonneg
  have hBdetEq : B.det = Real.sqrt S.det :=
    ((Real.sqrt_eq_iff_eq_sq (le_of_lt hSdetpos) hBdetNN).mpr hBdetSq.symm).symm
  have hBdetpos : 0 < B.det := by
    rw [hBdetEq]; exact Real.sqrt_pos.mpr hSdetpos
  have hquad' :
    ∀ h : EuclideanSpace ℝ (Fin n),
      (S⁻¹ *ᵥ (B *ᵥ (h : Fin n → ℝ))) ⬝ᵥ (B *ᵥ (h : Fin n → ℝ)) = ‖h‖ ^ 2 := by
    intro h; rw [← hBdef] at *; exact quadForm_sqrt_eq_norm_sq n S hS h
  have hcoep :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ((μ + Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B x : EuclideanSpace ℝ (Fin n)) :
            Fin n → ℝ) -
          (μ : Fin n → ℝ) =
        B *ᵥ (x : Fin n → ℝ) := by
    intro x
    rw [WithLp.ofLp_add, add_sub_cancel_left]
    rfl
  -- PDF facts
  have hpdf :
    ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x =
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
          Real.exp
            (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                  ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                2)) :=
    fun _ => rfl
  have hP'0 : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have hSqrt0 : Real.sqrt S.det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSdetpos)
  have hmeasRHS :
    Measurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
          Real.exp
            (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) ⬝ᵥ
                  ((x : Fin n → ℝ) - (μ : Fin n → ℝ))) /
                2))) := by
    fun_prop
  have hf :
    AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x)
      volume :=
    hmeasRHS.aemeasurable.congr (Filter.Eventually.of_forall (fun x => by simp only [hpdf]))
  -- shifted PDF reduces to the standard Gaussian density
  have hshift :
    ∀ y : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF n (μ : Fin n → ℝ) S hS
          (μ + Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B y) =
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ * Real.exp (-‖y‖ ^ 2 / 2) := by
    intro y
    rw [hpdf, hcoep y, hquad' y, ← neg_div]
  -- substitution + pointwise shift + constant extraction, in one step (defeq-chained,
  -- no brittle `rw` matching of the substituted integrand)
  have hsub :=
    integral_subst n μ B hBdetpos (fun x => multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x) hf
  have hstep :
    ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n (μ : Fin n → ℝ) S hS x ∂volume =
      (B.det : ℝ) •
        (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2 / 2) ∂volume) := by
    refine
      Eq.trans hsub
        (congrArg ((B.det : ℝ) • ·)
          (Eq.trans (integral_congr_ae (Filter.Eventually.of_forall (fun y => hshift y)))
            (integral_const_mul _ (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-‖x‖ ^ 2 / 2)))))
  -- extract the standard Gaussian integral
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hPne : (2 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have h0 := stdGaussianDensity_integral_one (ι := Fin n)
  simp only [Fintype.card_fin] at h0
  rw [integral_const_mul] at h0
  rw [show (-(↑n : ℝ)) / 2 = -((↑n : ℝ) / 2) from by ring] at h0
  rw [Real.rpow_neg h2pi.le ((n : ℝ) / 2)] at h0
  have h1 :
    ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2 / 2) ∂volume =
      (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    have h3 := congrArg (fun t : ℝ => (2 * Real.pi) ^ ((n : ℝ) / 2) * t) h0
    rw [← mul_assoc, mul_inv_cancel₀ hPne, one_mul, mul_one] at h3
    exact h3
  have hscal :
    B.det * (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (2 * Real.pi) ^ ((n : ℝ) / 2)) =
      1 := by
    rw [hBdetEq,
      mul_comm (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹)
        ((2 * Real.pi) ^ ((n : ℝ) / 2)),
      ← mul_assoc, mul_comm (Real.sqrt S.det) ((2 * Real.pi) ^ ((n : ℝ) / 2)),
      mul_inv_cancel₀ (mul_ne_zero hP'0 hSqrt0)]
  rw [hstep, smul_eq_mul, h1]
  rw [hscal]

/-- Step 5 of `plan_integral_norm_gaussian_bounded.md`: `volume.withDensity` of
`ENNReal.ofReal ∘ (multivariateGaussianPDF …)` is a finite measure (feeds
`Measure.ext_of_charFun`; the `∫⁻ … ≠ ∞` side condition follows from the integral being `1`,
via `ofReal_integral_eq_lintegral_ofReal`). -/
theorem isFiniteMeasure_gaussianPDF_withDensity (n : ℕ) (mean : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    IsFiniteMeasure
      (volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal (multivariateGaussianPDF n mean S hS x))) := by
  have hpdf :
    ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF n (WithLp.toLp 2 mean : EuclideanSpace ℝ (Fin n)) S hS x =
        multivariateGaussianPDF n mean S hS x :=
    fun _ => rfl
  have hint :
    ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n mean S hS x ∂volume = 1 := by
    have h1 := integral_multivariateGaussianPDF_one n (WithLp.toLp 2 mean) S hS
    exact (integral_congr_ae (Filter.Eventually.of_forall (fun x => (hpdf x).symm))).trans h1
  have hSdetpos : 0 < S.det := hS.det_pos
  have hpos : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ multivariateGaussianPDF n mean S hS x := by
    intro x
    rw [show
        multivariateGaussianPDF n mean S hS x =
          ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
            Real.exp (-(((S⁻¹ *ᵥ ((x : Fin n → ℝ) - mean)) ⬝ᵥ ((x : Fin n → ℝ) - mean)) / 2))
        from rfl]
    exact
      mul_nonneg
        (inv_nonneg.mpr
          (mul_nonneg (le_of_lt (by positivity)) (le_of_lt (Real.sqrt_pos.mpr hSdetpos))))
        (le_of_lt (Real.exp_pos _))
  have hfin :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n mean S hS x) volume :=
    Integrable.of_integral_ne_zero
      (by
        rw [hint]; norm_num)
  have hlint :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (multivariateGaussianPDF n mean S hS x) ∂volume =
      1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfin (Eventually.of_forall fun x => hpos x)]
    rw [hint, ENNReal.ofReal_one]
  exact
    isFiniteMeasure_withDensity
      (by
        rw [hlint]; simp)

/-- Pointwise unfolding of `multivariateGaussianPDF` for a general mean and covariance. -/
public theorem multivariateGaussianPDF_eq (n : ℕ) (m : Fin n → ℝ) (Cov : Matrix (Fin n) (Fin n) ℝ)
    (hC : Cov.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDF n m Cov hC x =
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt Cov.det)⁻¹ *
        Real.exp (-(((Cov⁻¹ *ᵥ ((x : Fin n → ℝ) - m)) ⬝ᵥ ((x : Fin n → ℝ) - m)) / 2)) :=
  rfl

/-- Measurability of the multivariate Gaussian PDF. -/
public theorem measurable_multivariateGaussianPDF (n : ℕ) (m : Fin n → ℝ)
    (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n m Cov hC x) := by
  simp only [multivariateGaussianPDF_eq n m Cov hC]
  fun_prop

theorem integral_normalized_gaussian_bounded (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (y : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Integrable
      (fun (h : EuclideanSpace ℝ (Fin n)) =>
        ‖h‖ *
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
            (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) *
          (1 / Real.sqrt ((A⁻¹ * A⁻¹ᵀ).det)))
      volume := by
  have hSig : (A⁻¹ * S * A⁻¹ᵀ).PosDef := sigmaTilde_posDef n S hS A hA
  -- PDF with mean `A⁻¹ y` and covariance `Σ̃ = A⁻¹ S A⁻ᵀ` (mean in plain form, matching
  -- `density_id`'s RHS verbatim)
  have hP' : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSigdetpos : 0 < (A⁻¹ * S * A⁻¹ᵀ).det := hSig.det_pos
  have hposT :
    ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x := by
    intro x
    rw [multivariateGaussianPDF_eq n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x]
    exact
      mul_nonneg
        (inv_nonneg.mpr (mul_nonneg (le_of_lt hP') (le_of_lt (Real.sqrt_pos.mpr hSigdetpos))))
        (le_of_lt (Real.exp_pos _))
  have hmeasPT :
    AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal
          (multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x))
      volume :=
    (ENNReal.measurable_ofReal.comp
        (measurable_multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ)
          hSig)).aemeasurable
  have htopT :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal
          (multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x) <
        ∞ := by
    simp
  -- the cast mean (as produced by instantiating the EuclideanSpace-typed lemmas) agrees
  -- pointwise with the plain `(A⁻¹).mulVec y` mean
  have hcast :
    ∀ x : EuclideanSpace ℝ (Fin n),
      multivariateGaussianPDF n
          ((WithLp.toLp 2 ((A⁻¹).mulVec (y : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ)
          (A⁻¹ * S * A⁻¹ᵀ) hSig x =
        multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x :=
    fun _ => rfl
  -- the density measure is finite (feeds `Measure.ext_of_charFun`)
  have hfin :
    IsFiniteMeasure
      (volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal
            (multivariateGaussianPDF n
              ((WithLp.toLp 2 ((A⁻¹).mulVec (y : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) :
                Fin n → ℝ)
              (A⁻¹ * S * A⁻¹ᵀ) hSig x))) :=
    isFiniteMeasure_gaussianPDF_withDensity n
      ((WithLp.toLp 2 ((A⁻¹).mulVec (y : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ)
      (A⁻¹ * S * A⁻¹ᵀ) hSig
  -- the density measure is the multivariate Gaussian measure
  have hEqL :
    volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal
            (multivariateGaussianPDF n
              ((WithLp.toLp 2 ((A⁻¹).mulVec (y : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) :
                Fin n → ℝ)
              (A⁻¹ * S * A⁻¹ᵀ) hSig x)) =
      volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal
            (multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x)) :=
    congrArg volume.withDensity (funext fun x => congrArg ENNReal.ofReal (hcast x))
  have hEq :
    volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal
            (multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x)) =
      multivariateGaussian (WithLp.toLp 2 ((A⁻¹).mulVec (y : Fin n → ℝ))) (A⁻¹ * S * A⁻¹ᵀ) := by
    refine hEqL.symm.trans ?_
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [multivariateGaussian_eq_withDensity n (WithLp.toLp 2 ((A⁻¹).mulVec (y : Fin n → ℝ)))
        (A⁻¹ * S * A⁻¹ᵀ) hSig t,
      charFun_multivariateGaussian hSig.posSemidef t]
  -- withDensity bridge: identity is integrable w.r.t. the density measure
  have hwithD :
    MeasureTheory.Integrable id
      (volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal
            (multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig
              x))) := by
    rw [hEq]
    exact ProbabilityTheory.IsGaussian.integrable_id
  have hbridge := (integrable_withDensity_iff_integrable_smul₀' hmeasPT htopT).mp hwithD
  have hnormed := hbridge.norm
  -- pointwise: ‖toReal ofReal pdf • x‖ = ‖x‖ * pdf
  have hpt :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(ENNReal.ofReal
                (multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig
                  x)).toReal •
            id x‖ =
        ‖x‖ * multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig x := by
    intro x
    rw [norm_smul, ENNReal.toReal_ofReal (hposT x), Real.norm_eq_abs, abs_of_nonneg (hposT x),
      show ‖id x‖ = ‖x‖ from rfl, mul_comm]
  have hkey := hnormed.congr (Filter.Eventually.of_forall hpt)
  -- bridge to the goal integrand via `density_id`
  have hcongr1 :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ‖h‖ *
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
            (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) *
          (1 / Real.sqrt ((A⁻¹ * A⁻¹ᵀ).det)) =
        ‖h‖ * multivariateGaussianPDF n ((A⁻¹).mulVec (y : Fin n → ℝ)) (A⁻¹ * S * A⁻¹ᵀ) hSig h := by
    intro h
    rw [mul_assoc,
      mul_comm
        (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))))
        (1 / Real.sqrt ((A⁻¹ * A⁻¹ᵀ).det)),
      ← density_id n S hS A hA y hSig h]
  exact hkey.congr (Filter.Eventually.of_forall (fun h => (hcongr1 h).symm))

public theorem integral_gaussian_bounded (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (y : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Integrable
      (fun (h : EuclideanSpace ℝ (Fin n)) =>
        ‖h‖ *
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
            (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))))
      volume := by
  have hAdet2 : ((A⁻¹ * A⁻¹ᵀ).det) = ((A⁻¹).det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, ← pow_two ((A⁻¹).det)]
  have hAdetinv : (A⁻¹).det = (A.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv]; norm_num
  have hne : Real.sqrt ((A⁻¹ * A⁻¹ᵀ).det) ≠ 0 := by
    rw [hAdet2, Real.sqrt_sq_eq_abs, ne_eq, abs_eq_zero, hAdetinv, inv_eq_zero]
    exact isUnit_iff_ne_zero.mp hA
  have hnorm := integral_normalized_gaussian_bounded n S hS A hA y
  have h1 := hnorm.smul (Real.sqrt ((A⁻¹ * A⁻¹ᵀ).det))
  refine h1.congr (Filter.Eventually.of_forall (fun h => ?_))
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-! ## Uniform convergence of the observation densities (appendix_1.tex)

Setup: the latent `h` has density `f_h`, the measurement noise `n ~ N(0, S)` is independent,
and `y = A h + n`. By the convolution formula (change of variables `s = y - A h`), the density
of `y` is `f_y(y) = ∫ f_n(y - A h) f_h(h) dh`. The first part of the proof of the main result
shows: uniform convergence of `f_h^{(K)}` to `f_h` implies uniform convergence of the induced
observation densities, with quantitative bound
`|f_y(y) - f_y^{(K)}(y)| ≤ ‖f_h - f_h^{(K)}‖_∞ / |det A|`. -/

/-- Pointwise identity of `noiseDens` with the Gaussian pdf evaluated at the linear-map form
`y + (-A) h` (the shape required by `integral_subst_unit`). -/
theorem noiseDens_eq (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n)) :
    noiseDens n S hS A y h =
      multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
        (y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
  simp only [noiseDens]
  rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
      (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))),
    multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
      (y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h)]
  have hco :
    ((WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) : Fin n → ℝ) =
      ((y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) : Fin n → ℝ) := by
    rw [WithLp.ofLp_toLp]
    show
      (y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ) =
        (y : Fin n → ℝ) + ((-1 : ℝ) • A) *ᵥ (h : Fin n → ℝ)
    rw [Matrix.smul_mulVec, neg_one_smul, sub_eq_add_neg]
  rw [hco, WithLp.ofLp_add]

/-- Generalized linear change of variables over `EuclideanSpace ℝ (Fin n)`: `integral_subst`
of Step 3 with `0 < B.det` weakened to `IsUnit B.det`; the scaling factor is the absolute
value of the inverse Jacobian determinant. -/
theorem integral_subst_unit (n : ℕ) (μ : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : AEMeasurable f volume) :
    ∫ x, f (μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume =
      (|(B.det : ℝ)⁻¹|) • ∫ x, f x ∂volume := by
  have hLdet : LinearMap.det (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) = B.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hLne : LinearMap.det (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) ≠ 0 := by
    rw [hLdet]; exact isUnit_iff_ne_zero.mp hB
  have hmapL :
    Measure.map (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) volume =
      ENNReal.ofReal (|(B.det : ℝ)⁻¹|) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hLne, hLdet]
  have hmeasg :
    Measurable fun x : EuclideanSpace ℝ (Fin n) =>
      μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x := by
    fun_prop
  have hmapg :
    Measure.map
        (fun x : EuclideanSpace ℝ (Fin n) => μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
        volume =
      ENNReal.ofReal (|(B.det : ℝ)⁻¹|) • volume := by
    rw [show
        (fun x : EuclideanSpace ℝ (Fin n) =>
            μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) =
          (μ + ·) ∘ (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B)
        from rfl,
      ←
      Measure.map_map (by fun_prop : Measurable (μ + ·))
        (by fun_prop : Measurable (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B)),
      hmapL, Measure.map_smul _ (by fun_prop), MeasureTheory.map_add_left_eq_self volume μ]
  have hac :
    Measure.map
        (fun x : EuclideanSpace ℝ (Fin n) => μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
        volume ≪
      volume := by
    rw [hmapg]; exact Measure.smul_absolutelyContinuous
  have hf' :
    AEStronglyMeasurable f
      (Measure.map
        (fun x : EuclideanSpace ℝ (Fin n) => μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
        volume) :=
    (hf.mono_ac hac).aestronglyMeasurable
  have H :
    ∫ x, f (μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume =
      (|(B.det : ℝ)⁻¹|) • ∫ x, f x ∂volume := by
    calc
      ∫ x, f (μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume =
          ∫ y,
            f
              y ∂(Measure.map
              (fun x : EuclideanSpace ℝ (Fin n) =>
                μ + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x)
              volume) :=
        (integral_map hmeasg.aemeasurable hf').symm
      _ = ∫ y, f y ∂(ENNReal.ofReal (|(B.det : ℝ)⁻¹|) • volume) := by rw [hmapg]
      _ = (ENNReal.ofReal (|(B.det : ℝ)⁻¹|)).toReal • ∫ y, f y ∂volume := integral_smul_measure _ _
      _ = (|(B.det : ℝ)⁻¹|) • ∫ y, f y ∂volume := by rw [ENNReal.toReal_ofReal (by positivity)]
  rw [H, abs_inv]

/-- Mass of the pulled-back noise density: `∫ f_n(y - A h) dh = |det A|⁻¹` — the appendix's
change of variables `s = y - A h` in `∫ f_n(s) ds = 1`. -/
theorem integral_noise_pullback (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (y : EuclideanSpace ℝ (Fin n)) :
    ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h ∂volume = (|A.det| : ℝ)⁻¹ := by
  set B : Matrix (Fin n) (Fin n) ℝ := (-1 : ℝ) • A with hBdef
  have hBdet : B.det = (-1 : ℝ) ^ n * A.det := by rw [hBdef, Matrix.det_smul, Fintype.card_fin]
  have hBunit : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr
      (by
        rw [hBdet]
        exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (isUnit_iff_ne_zero.mp hA))
  have hBabs : |B.det| = |A.det| := by
    rw [hBdet, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hmeas :
    AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x)
      volume :=
    (measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).aemeasurable
  have hint :=
    integral_subst_unit n y B hBunit (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x)
      hmeas
  have h1 := integral_multivariateGaussianPDF_one n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS
  calc
    ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h ∂volume =
        ∫ x,
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
            (y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) B) x) ∂volume :=
      by rw [integral_congr_ae (Filter.Eventually.of_forall (fun h => noiseDens_eq n S hS A y h))]
    _ = (|(B.det : ℝ)⁻¹|) • ∫ x, multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x ∂volume := hint
    _ = (|B.det| : ℝ)⁻¹ • ∫ x, multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x ∂volume := by
      rw [abs_inv]
    _ = (|A.det| : ℝ)⁻¹ := by
      rw [hBabs]
      have h2 :
        (|A.det| : ℝ)⁻¹ • ∫ x, multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x ∂volume =
          (|A.det| : ℝ)⁻¹ • 1 :=
        congrArg _ h1
      rw [h2, smul_eq_mul, mul_one]

/-- The multivariate Gaussian pdf is bounded above by its normalizing constant: the quadratic
form `uᵀ Σ⁻¹ u` in the exponent is nonnegative, so the exponential factor is at most `1`. -/
public theorem multivariateGaussianPDF_le_const (n : ℕ) (m : Fin n → ℝ)
    (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDF n m Cov hC x ≤
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt Cov.det)⁻¹ := by
  rw [multivariateGaussianPDF_eq n m Cov hC x]
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hSqrtdet : 0 < Real.sqrt Cov.det := Real.sqrt_pos.mpr hC.det_pos
  have hc₀ : 0 < ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt Cov.det)⁻¹ :=
    inv_pos.mpr (mul_pos h2pi hSqrtdet)
  have hCdet : IsUnit Cov.det := isUnit_iff_ne_zero.mpr (ne_of_gt hC.det_pos)
  have hCH : Covᵀ = Cov := by
    ext i j
    simpa using hC.1.apply i j
  have hCinvH : Cov⁻¹.IsHermitian := by
    have h1 : Cov⁻¹ᵀ = Cov⁻¹ := by rw [← transpose_nonsing_inv Cov hCdet, hCH]
    exact
      Matrix.ext
        (fun i j => by simpa using (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) h1).symm)
  have hCinvPSD : Cov⁻¹.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hCinvH
      (fun u => by
        have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hC.posSemidef (Cov⁻¹ *ᵥ u)
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Cov hCdet, Matrix.one_mulVec] at h
        simpa [dotProduct_comm] using h)
  have hquad : ∀ u : Fin n → ℝ, 0 ≤ (Cov⁻¹ *ᵥ u) ⬝ᵥ u := by
    intro u
    have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hCinvPSD u
    rwa [dotProduct_comm] at h
  have hquadx : 0 ≤ (Cov⁻¹ *ᵥ ((x : Fin n → ℝ) - m)) ⬝ᵥ ((x : Fin n → ℝ) - m) :=
    hquad ((x : Fin n → ℝ) - m)
  have hexp :
    Real.exp (-(((Cov⁻¹ *ᵥ ((x : Fin n → ℝ) - m)) ⬝ᵥ ((x : Fin n → ℝ) - m)) / 2)) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (Cov⁻¹ *ᵥ ((x : Fin n → ℝ) - m)) ⬝ᵥ ((x : Fin n → ℝ) - m) / 2 :=
      div_nonneg hquadx (by norm_num)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbound := mul_le_mul_of_nonneg_left hexp hc₀.le
  rwa [mul_one] at hbound

/-- Uniform convergence transfer (appendix_1.tex, first part of the proof of the main result):
if `f_h^{(K)} → f_h` uniformly then `f_y^{(K)} → f_y` uniformly, where
`f_y(y) = ∫ f_n(y - A h) f(h) dh`. Only integrability of the densities is assumed; the
pdf property is not needed for this step. -/
theorem uniform_convergence_fy (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfh : MeasureTheory.Integrable fh volume) (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhK : ∀ K, MeasureTheory.Integrable (fhK K) volume)
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ,
      ∀ K ≥ K₀,
        ∀ y : EuclideanSpace ℝ (Fin n), |fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y| < ε := by
  have hAbs : 0 < |A.det| := abs_pos.mpr (isUnit_iff_ne_zero.mp hA)
  have hne : |A.det| ≠ 0 := ne_of_gt hAbs
  obtain ⟨K₁, hK₁⟩ := hconv (ε * |A.det| / 2) (div_pos (mul_pos hε hAbs) two_pos)
  refine ⟨K₁, fun K hK y => ?_⟩
  simp only [fyPDF]
  -- measurability and mass of the pulled-back noise density
  have haM : AEStronglyMeasurable (noiseDens n S hS A y) volume := by
    have hcomp :
      noiseDens n S hS A y =
        (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
          (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
      funext h
      exact noiseDens_eq n S hS A y h
    rw [hcomp]
    exact
      ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
          (by fun_prop :
            Measurable
              (fun h : EuclideanSpace ℝ (Fin n) =>
                y +
                  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A))
                    h))).aestronglyMeasurable
  have haint : MeasureTheory.Integrable (noiseDens n S hS A y) volume :=
    Integrable.of_integral_ne_zero
      (by
        rw [integral_noise_pullback n S hS A hA y]
        exact inv_ne_zero hne)
  have hposa : ∀ h, 0 ≤ noiseDens n S hS A y h := by
    intro h
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    positivity
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hSqrtdet : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  have hc₀ : ∀ h, noiseDens n S hS A y h ≤ ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ := by
    intro h
    simp only [noiseDens]
    exact
      multivariateGaussianPDF_le_const n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))
  -- the products are integrable by domination against `c₀ * |f|`
  have hmeas1 : AEStronglyMeasurable (fun h => noiseDens n S hS A y h * fh h) volume :=
    haM.mul hfh.aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun h => noiseDens n S hS A y h * fhK K h) volume :=
    haM.mul (hfhK K).aestronglyMeasurable
  have hprod1 : MeasureTheory.Integrable (fun h => noiseDens n S hS A y h * fh h) volume := by
    have hg1 :
      MeasureTheory.Integrable
        (fun h => ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ * |fh h|) volume :=
      (Integrable.smul (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) hfh.abs).congr
        (Filter.Eventually.of_forall fun h => by simp)
    refine Integrable.mono' hg1 hmeas1 (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hposa h)]
    exact mul_le_mul_of_nonneg_right (hc₀ h) (abs_nonneg _)
  have hprod2 : MeasureTheory.Integrable (fun h => noiseDens n S hS A y h * fhK K h) volume := by
    have hg2 :
      MeasureTheory.Integrable
        (fun h => ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ * |fhK K h|) volume :=
      (Integrable.smul (((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹) (hfhK K).abs).congr
        (Filter.Eventually.of_forall fun h => by simp)
    refine Integrable.mono' hg2 hmeas2 (Filter.Eventually.of_forall (fun h => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hposa h)]
    exact mul_le_mul_of_nonneg_right (hc₀ h) (abs_nonneg _)
  have hdif :
    MeasureTheory.Integrable (fun h => noiseDens n S hS A y h * (fh h - fhK K h)) volume := by
    have hEq :
      (fun h => noiseDens n S hS A y h * (fh h - fhK K h)) =
        (fun h => noiseDens n S hS A y h * fh h) - (fun h => noiseDens n S hS A y h * fhK K h) := by
      funext h
      simp only [Pi.sub_apply]
      ring
    rw [hEq]
    exact hprod1.sub hprod2
  -- the quantitative chain
  rw [← integral_sub hprod1 hprod2]
  rw [integral_congr_ae
      (Filter.Eventually.of_forall
        (fun h =>
          show
            noiseDens n S hS A y h * fh h - noiseDens n S hS A y h * fhK K h =
              noiseDens n S hS A y h * (fh h - fhK K h)
            from by ring))]
  calc
    |∫ h, noiseDens n S hS A y h * (fh h - fhK K h) ∂volume| ≤
        ∫ h, |noiseDens n S hS A y h * (fh h - fhK K h)| ∂volume :=
      MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ h, (ε * |A.det| / 2) * noiseDens n S hS A y h ∂volume := by
      refine integral_mono_ae hdif.abs ?_ (Filter.Eventually.of_forall (fun h => ?_))
      · exact Integrable.smul (ε * |A.det| / 2) haint
      · show
          |noiseDens n S hS A y h * (fh h - fhK K h)| ≤ (ε * |A.det| / 2) * noiseDens n S hS A y h
        rw [abs_mul, abs_of_nonneg (hposa h), mul_comm (ε * |A.det| / 2) (noiseDens n S hS A y h)]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hK₁ K hK h)) (hposa h)
    _ = (ε * |A.det| / 2) * ∫ h, noiseDens n S hS A y h ∂volume := integral_const_mul _ _
    _ = (ε * |A.det| / 2) * (|A.det| : ℝ)⁻¹ := by rw [integral_noise_pullback n S hS A hA y]
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-! ## Pdf-side setup for the uniform convergence theorem (appendix_1.tex)

The uniformly convergent approximating sequence `f_h^{(K)}` is *assumed*, not constructed
(Gaussian mixture models are the motivating example, but play no role here). All that is
needed of `f_h` and every `f_h^{(K)}` for the convergence transfer is that they are pdfs
(nonnegative with total mass 1); continuity and vanishing at infinity are recorded as separate
hypotheses on `f_h` to match the setting of `appendix_1.tex`. -/

/-- A pdf is integrable: in Mathlib's definition of the Lebesgue integral, a function with
nonzero integral is automatically integrable (non-integrable functions have integral `0`). -/
public theorem integrable_of_isPdf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsPdf f) :
    MeasureTheory.Integrable f volume :=
  Integrable.of_integral_ne_zero
    (by
      rw [hf.2]; norm_num)

/-- Uniform convergence of the observation densities for a uniformly convergent sequence of
pdfs (`appendix_1.tex`, first part of the proof of the main result): if `f_h` is a continuous
pdf vanishing at infinity and `f_h^{(K)}` is a sequence of pdfs converging uniformly to `f_h`
(an assumption motivated by, but independent of, Theorem 5(a) of
Nguyen–Nguyen–Chamroukhi–McLachlan 2020), then the induced observation densities
`f_y^{(K)} → f_y` uniformly, where `f_y(y) = ∫ f_n(y - A h) f_h(h) dh`.

Continuity and vanishing at infinity are not needed for the convergence transfer; they are
recorded to match the setting of `appendix_1.tex` (`f_h ∈ C₀`). -/
theorem uniform_convergence_fy_pdf (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (_hfhcont : Continuous fh) (_hfh0 : VanishesAtInfinity fh)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ,
      ∀ K ≥ K₀,
        ∀ y : EuclideanSpace ℝ (Fin n), |fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y| < ε :=
  uniform_convergence_fy n S hS A hA fh (integrable_of_isPdf hfhpdf) fhK
    (fun K => integrable_of_isPdf (hfhKpdf K)) hconv ε hε

/-! ## Step 3: `f_y` is the density of the observation law

Here we prove that `f_y(y) = ∫ f_n(y - A h) f(h) dh` is indeed the density (w.r.t. `volume`)
of the random variable `y = A h + n` where `h` has density `f` and, independently,
`n ~ N(0, S)` has density `f_n = multivariateGaussianPDF n 0 S hS` (`appendix_1.tex`,
the identification of `f_y` as the pdf of the observations). The route is characteristic
functions (`Measure.ext_of_charFun`): the law `map (A · + ·) (μ_h ×ᵐ μ_n)` and
`volume.withDensity (fun y => ENNReal.ofReal (f_y y))` are finite measures whose
characteristic functions are computed and shown to coincide; both factor as

  `(∫ h, exp(i⟪A h, t⟫) f(h) dh) * charFun(μ_n)(t)`. -/

/-- The characteristic function of the law of `y = A h + n`: the map `p ↦ A p.1 + p.2`
pushes forward the product of the law of `h` (density `f`) and the law of `n`
(density `f_n = N(0, S)`); its characteristic function factors into the `h`-integral
against `f` times the characteristic function of the noise. -/
theorem charFun_map_fy (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (t : EuclideanSpace ℝ (Fin n)) :
    charFun
        (Measure.map
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
            WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2)
          ((volume.withDensity (fun h => ENNReal.ofReal (f h))).prod
            (volume.withDensity
              (fun y => ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)))))
        t =
      (∫ h : EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            f h ∂volume) *
        charFun
          (volume.withDensity
            (fun y => ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)))
          t := by
  have hposf : 0 ≤ f := hf.1
  have hfint : MeasureTheory.Integrable f volume := integrable_of_isPdf hf
  -- finiteness of the two density measures
  have hlintf : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfint (Eventually.of_forall fun x => hposf x), hf.2,
      ENNReal.ofReal_one]
  set μh : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (f h)) with hμhdef
  set μn : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity
      (fun y : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)) with
    hμndef
  have hμhfin : MeasureTheory.IsFiniteMeasure μh :=
    isFiniteMeasure_withDensity
      (by
        rw [hlintf]; simp)
  have hμnfin : MeasureTheory.IsFiniteMeasure μn :=
    isFiniteMeasure_gaussianPDF_withDensity n (0 : Fin n → ℝ) S hS
  -- measurability of the joint map and of the complex exponential
  have hFmeas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2) := by
    fun_prop
  have hexpmeas :
    Measurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I)) := by
    fun_prop
  -- the exponential splits over the two summands of `A p.1 + p.2`
  have hsplit :
    ∀ (a y : EuclideanSpace ℝ (Fin n)),
      Complex.exp
          (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (a : Fin n → ℝ)) + y) t) * Complex.I) =
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (a : Fin n → ℝ))) t) * Complex.I) *
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) := by
    intro a y
    rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  -- the integrand is bounded by 1, hence integrable on the product measure
  have hint1 :
    MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        Complex.exp
          (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2) t) *
            Complex.I))
      (μh.prod μn) := by
    have h1 :
      MeasureTheory.Integrable
        (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (1 : ℝ)) (μh.prod μn) :=
      integrable_const (1 : ℝ)
    refine
      h1.mono' (hexpmeas.comp hFmeas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => le_of_eq ?_)
    rw [hsplit p.1 p.2, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  -- the same integrand in split form (a.e.-equal, hence integrable)
  have hint1' :
    MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ))) t) * Complex.I) *
          Complex.exp (Complex.ofReal (inner ℝ p.2 t) * Complex.I))
      (μh.prod μn) :=
    hint1.congr (Filter.Eventually.of_forall fun p => hsplit p.1 p.2)
  -- split the exponential inside the pair integral (before Fubini, to keep the
  -- subsequent rewrites away from beta-redexes)
  have hpre :
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        Complex.exp
          (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2) t) *
            Complex.I) ∂(μh.prod μn) =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ))) t) * Complex.I) *
          Complex.exp (Complex.ofReal (inner ℝ p.2 t) * Complex.I) ∂(μh.prod μn) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => hsplit p.1 p.2)
  -- the inner `y`-integral is against the withDensity of `f` ...
  have hcongr :
    ∫ h : EuclideanSpace ℝ (Fin n),
        (ENNReal.ofReal (f h)).toReal •
          Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
              Complex.I) ∂volume =
      ∫ h : EuclideanSpace ℝ (Fin n),
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
          f h ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    show
      (ENNReal.ofReal (f h)).toReal •
          Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) =
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
          f h
    rw [ENNReal.toReal_ofReal (hposf h), Complex.real_smul, mul_comm]
  -- inner `y`-integral: factor off the constant and recognize the noise characteristic
  -- function (as a pointwise statement so that `h` is a free variable during the rewrite)
  have hinner :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) ∂μn =
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
          charFun μn t := by
    intro h
    rw [integral_const_mul _ (fun y => Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)), ←
      charFun_apply]
  have houter :
    ∫ h : EuclideanSpace ℝ (Fin n),
        ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) ∂μn ∂μh =
      ∫ h : EuclideanSpace ℝ (Fin n),
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
          charFun μn t ∂μh :=
    integral_congr_ae (Filter.Eventually.of_forall hinner)
  have houter2 :
    ∫ h : EuclideanSpace ℝ (Fin n),
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
          charFun μn t ∂μh =
      (∫ h : EuclideanSpace ℝ (Fin n),
          Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
              Complex.I) ∂μh) *
        charFun μn t :=
    integral_mul_const (charFun μn t)
      (fun (h : EuclideanSpace ℝ (Fin n)) =>
        Complex.exp
          (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I))
  have hmeasφ : AEMeasurable (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (f h)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hfint.aemeasurable
  have hdens :
    ∫ h : EuclideanSpace ℝ (Fin n),
        Complex.exp
          (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) ∂μh =
      ∫ h : EuclideanSpace ℝ (Fin n),
        Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
          f h ∂volume := by
    rw [hμhdef,
      integral_withDensity_eq_integral_toReal_smul₀ hmeasφ (by simp)
        (fun h =>
          Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I))]
    exact hcongr
  calc
    charFun
          (Measure.map
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
              WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2)
            (μh.prod μn))
          t =
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2) t) *
              Complex.I) ∂(μh.prod μn) :=
      by rw [charFun_apply, integral_map hFmeas.aemeasurable hexpmeas.aestronglyMeasurable]
    _ =
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ))) t) *
                Complex.I) *
            Complex.exp (Complex.ofReal (inner ℝ p.2 t) * Complex.I) ∂(μh.prod μn) :=
      hpre
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          ∫ y : EuclideanSpace ℝ (Fin n),
            Complex.exp
                (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                  Complex.I) *
              Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) ∂μn ∂μh :=
      by rw [integral_prod _ hint1']
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            charFun μn t ∂μh :=
      houter
    _ =
        (∫ h : EuclideanSpace ℝ (Fin n),
            Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                Complex.I) ∂μh) *
          charFun μn t :=
      houter2
    _ =
        (∫ h : EuclideanSpace ℝ (Fin n),
            Complex.exp
                (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                  Complex.I) *
              f h ∂volume) *
          charFun
            (volume.withDensity
              (fun y => ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)))
            t :=
      congrArg (fun I : ℂ => I * charFun μn t) hdens

/-- Left-translation invariance of `volume` integrals on `EuclideanSpace ℝ (Fin n)`: for any
`c`, integrals along `y ↦ toLp 2 (c + y)` are unchanged. -/
public theorem integral_toLp_trans {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [OpensMeasurableSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F] (n : ℕ) (c : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → F) (hg : MeasureTheory.AEStronglyMeasurable g volume) :
    ∫ y : EuclideanSpace ℝ (Fin n), g (WithLp.toLp 2 (c + (y : Fin n → ℝ))) ∂volume =
      ∫ y : EuclideanSpace ℝ (Fin n), g y ∂volume := by
  have hTmeas :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) := by
    fun_prop
  have hTmap :
    MeasureTheory.Measure.map
        (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) volume =
      volume := by
    have heq :
      (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) =
        (WithLp.toLp 2 c + ·) := by
      funext y
      simp only [WithLp.toLp_add, WithLp.toLp_ofLp]
    rw [heq, MeasureTheory.map_add_left_eq_self volume (WithLp.toLp 2 c)]
  calc
    ∫ y : EuclideanSpace ℝ (Fin n), g (WithLp.toLp 2 (c + (y : Fin n → ℝ))) ∂volume =
        ∫ y : EuclideanSpace ℝ (Fin n),
          g
            y ∂(MeasureTheory.Measure.map
            (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) volume) :=
      (integral_map hTmeas.aemeasurable
          (by
            rw [hTmap]; exact hg)).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin n), g y ∂volume := by rw [hTmap]

/-- Left-translation invariance of `volume` integrals on `EuclideanSpace ℝ (Fin n)`: for any
`c`, integrals along `y ↦ toLp 2 (c + y)` are unchanged (ℝ≥0∞ version). -/
public theorem lintegral_toLp_trans (n : ℕ) (c : Fin n → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), g (WithLp.toLp 2 (c + (y : Fin n → ℝ))) ∂volume =
      ∫⁻ y : EuclideanSpace ℝ (Fin n), g y ∂volume := by
  have hTmeas :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) := by
    fun_prop
  have hTmap :
    MeasureTheory.Measure.map
        (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) volume =
      volume := by
    have heq :
      (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) =
        (WithLp.toLp 2 c + ·) := by
      funext y
      simp only [WithLp.toLp_add, WithLp.toLp_ofLp]
    rw [heq, MeasureTheory.map_add_left_eq_self volume (WithLp.toLp 2 c)]
  calc
    ∫⁻ y : EuclideanSpace ℝ (Fin n), g (WithLp.toLp 2 (c + (y : Fin n → ℝ))) ∂volume =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          g
            y ∂(MeasureTheory.Measure.map
            (fun y : EuclideanSpace ℝ (Fin n) => WithLp.toLp 2 (c + (y : Fin n → ℝ))) volume) :=
      (lintegral_map hg hTmeas).symm
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin n), g y ∂volume := by rw [hTmap]

/-- For fixed `h`, the density `y ↦ f_n(y - A h)` is the noise pdf translated by `-A h`, so it
has Lebesgue mass `1`. -/
theorem lintegral_noiseDens_mass (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (noiseDens n S hS A y x) ∂volume = 1 := by
  have hposn :
    ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z := by
    intro z
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS z]
    positivity
  have hintn :
    ∫ z : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z ∂volume =
      1 := by
    have h1 := integral_multivariateGaussianPDF_one n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS
    have hpdf :
      ∀ z : EuclideanSpace ℝ (Fin n),
        multivariateGaussianPDF n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS z =
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z :=
      fun _ => rfl
    exact (integral_congr_ae (Filter.Eventually.of_forall fun z => (hpdf z).symm)).trans h1
  have hfnint :
    MeasureTheory.Integrable
      (fun z : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z)
      volume :=
    MeasureTheory.Integrable.of_integral_ne_zero
      (by
        rw [hintn]; exact one_ne_zero)
  have hlintn :
    ∫⁻ z : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z) ∂volume =
      1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfnint (Filter.Eventually.of_forall fun z => hposn z),
      hintn, ENNReal.ofReal_one]
  have hndT :
    ∀ y : EuclideanSpace ℝ (Fin n),
      noiseDens n S hS A y x =
        multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((-(A.mulVec (x : Fin n → ℝ)) + (y : Fin n → ℝ)))) := by
    intro y
    simp only [noiseDens]
    rw [show
        ((y : Fin n → ℝ) - A.mulVec (x : Fin n → ℝ)) =
          (-(A.mulVec (x : Fin n → ℝ)) + (y : Fin n → ℝ))
        from by ring]
  calc
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (noiseDens n S hS A y x) ∂volume =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal
            (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
              (WithLp.toLp 2 ((-(A.mulVec (x : Fin n → ℝ)) + (y : Fin n → ℝ))))) ∂volume :=
      lintegral_congr (fun y => by rw [hndT y])
    _ =
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y) ∂volume :=
      lintegral_toLp_trans n (-(A.mulVec (x : Fin n → ℝ)))
        (fun y => ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y))
        (ENNReal.measurable_ofReal.comp (measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS))
    _ = 1 := hlintn

/-- Tonelli's theorem on the coupled integrand `(y, h) ↦ f_n(y - A h) f(h)`: the `ℝ≥0∞`-norm
integral of the Bochner integrand in `charFun_fyPDF_density` over `volume.prod volume` equals
`1`, so the integrand is integrable although both factors have infinite mass. -/
theorem lintegral_enorm_noiseDens_mul (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖(noiseDens n S hS A p.1 p.2 * f p.2 : ℝ)‖ₑ ∂(volume.prod volume) =
      1 := by
  have hposf : 0 ≤ f := hf.1
  have hfint : MeasureTheory.Integrable f volume := integrable_of_isPdf hf
  have hposa : ∀ (y h : EuclideanSpace ℝ (Fin n)), 0 ≤ noiseDens n S hS A y h := by
    intro y h
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    positivity
  have hfnmeas :
    Measurable
      (fun z : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z) :=
    measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
  have hndmeas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        noiseDens n S hS A p.1 p.2) := by
    simp only [noiseDens]
    exact hfnmeas.comp (by fun_prop)
  have hpt :
    ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ‖(noiseDens n S hS A p.1 p.2 * f p.2 : ℝ)‖ₑ =
        ENNReal.ofReal (noiseDens n S hS A p.1 p.2) * ENNReal.ofReal (f p.2) := by
    intro p
    have habs : |noiseDens n S hS A p.1 p.2 * f p.2| = noiseDens n S hS A p.1 p.2 * f p.2 := by
      rw [abs_mul, abs_of_nonneg (hposa p.1 p.2), abs_of_nonneg (hposf p.2)]
    calc
      ‖(noiseDens n S hS A p.1 p.2 * f p.2 : ℝ)‖ₑ =
          ENNReal.ofReal |noiseDens n S hS A p.1 p.2 * f p.2| :=
        Real.enorm_eq_ofReal_abs _
      _ = ENNReal.ofReal (noiseDens n S hS A p.1 p.2 * f p.2) := by rw [habs]
      _ = ENNReal.ofReal (noiseDens n S hS A p.1 p.2) * ENNReal.ofReal (f p.2) :=
        ENNReal.ofReal_mul (hposa p.1 p.2)
  have hmeas2 :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (noiseDens n S hS A p.2 p.1) * ENNReal.ofReal (f p.1))
      (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp (hndmeas.comp measurable_swap)).aemeasurable.mul
      (ENNReal.measurable_ofReal.comp_aemeasurable hfint.aemeasurable.comp_fst)
  have hswap :
    ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (noiseDens n S hS A p.1 p.2) * ENNReal.ofReal (f p.2) ∂(volume.prod volume) =
      ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (noiseDens n S hS A p.2 p.1) *
          ENNReal.ofReal (f p.1) ∂(volume.prod volume) :=
    (lintegral_prod_swap
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal (noiseDens n S hS A p.1 p.2) * ENNReal.ofReal (f p.2))).symm
  have hton :
    ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (noiseDens n S hS A p.2 p.1) * ENNReal.ofReal (f p.1) ∂(volume.prod volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDens n S hS A y x) * ENNReal.ofReal (f x) ∂volume ∂volume :=
    lintegral_prod
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (noiseDens n S hS A p.2 p.1) * ENNReal.ofReal (f p.1))
      hmeas2
  have hinner :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDens n S hS A y x) * ENNReal.ofReal (f x) ∂volume =
        ENNReal.ofReal (f x) := by
    intro x
    have hmeasY :
      Measurable (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (noiseDens n S hS A y x)) := by
      have h0 :
        Measurable
          ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
              ENNReal.ofReal (noiseDens n S hS A p.1 p.2)) ∘
            (fun y : EuclideanSpace ℝ (Fin n) => (y, x))) :=
        (ENNReal.measurable_ofReal.comp hndmeas).comp
          (by fun_prop : Measurable (fun y : EuclideanSpace ℝ (Fin n) => (y, x)))
      have hfun :
        ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
              ENNReal.ofReal (noiseDens n S hS A p.1 p.2)) ∘
            (fun y : EuclideanSpace ℝ (Fin n) => (y, x))) =
          (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (noiseDens n S hS A y x)) := by
        funext y
        simp [Function.comp]
      rw [hfun] at h0
      exact h0
    have h1 := lintegral_mul_const (μ := volume) (ENNReal.ofReal (f x)) hmeasY
    rw [lintegral_noiseDens_mass n S hS A x, one_mul] at h1
    exact h1
  calc
    ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖(noiseDens n S hS A p.1 p.2 * f p.2 : ℝ)‖ₑ ∂(volume.prod volume) =
        ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDens n S hS A p.1 p.2) *
            ENNReal.ofReal (f p.2) ∂(volume.prod volume) :=
      lintegral_congr hpt
    _ =
        ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDens n S hS A p.2 p.1) *
            ENNReal.ofReal (f p.1) ∂(volume.prod volume) :=
      hswap
    _ =
        ∫⁻ x : EuclideanSpace ℝ (Fin n),
          ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (noiseDens n S hS A y x) * ENNReal.ofReal (f x) ∂volume ∂volume :=
      hton
    _ = ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) ∂volume :=
      lintegral_congr (fun x => hinner x)
    _ = 1 := by
      rw [←
        ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall fun x => hposf x),
        hf.2, ENNReal.ofReal_one]

/-- The density-side characteristic function: the characteristic function of the measure with
density `f_y(y) = ∫ f_n(y - A h) f(h) dh` factors into the same `h`-integral times the
characteristic function of the noise. Fubini is applied on `volume.prod volume` (both factors
infinite measures!), so integrability of the joint integrand is proved by Tonelli:
`∫⁻ ‖G‖ = (∫⁻ f)(∫⁻ f_n) = 1`. -/
theorem charFun_fyPDF_density (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (t : EuclideanSpace ℝ (Fin n)) :
    charFun (volume.withDensity (fun y => ENNReal.ofReal (fyPDF n S hS A f y))) t =
      (∫ h : EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            f h ∂volume) *
        charFun
          (volume.withDensity
            (fun y => ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)))
          t := by
  classical
  -- pointwise nonnegativity and integrability of the two pdfs
  have hposf : 0 ≤ f := hf.1
  have hfint : MeasureTheory.Integrable f volume := integrable_of_isPdf hf
  have hposn :
    ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x := by
    intro x
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS x]
    positivity
  have hposa : ∀ (y h : EuclideanSpace ℝ (Fin n)), 0 ≤ noiseDens n S hS A y h := by
    intro y h
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    positivity
  have hposfy : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ fyPDF n S hS A f y := by
    intro y
    simp only [fyPDF]
    exact integral_nonneg fun h => mul_nonneg (hposa y h) (hposf h)
  -- mass of the noise pdf
  have hintn :
    ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x ∂volume =
      1 := by
    have h1 := integral_multivariateGaussianPDF_one n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS
    have hpdf :
      ∀ x : EuclideanSpace ℝ (Fin n),
        multivariateGaussianPDF n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS x =
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x :=
      fun _ => rfl
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x => (hpdf x).symm)).trans h1
  have hfnint :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x)
      volume :=
    MeasureTheory.Integrable.of_integral_ne_zero
      (by
        rw [hintn]; exact one_ne_zero)
  have hlintf : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall fun x => hposf x),
      hf.2, ENNReal.ofReal_one]
  have hlintn :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∂volume =
      1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfnint (Filter.Eventually.of_forall fun x => hposn x),
      hintn, ENNReal.ofReal_one]
  -- translation invariance of `volume` is provided by `integral_toLp_trans` and
  -- `lintegral_toLp_trans`; the Tonelli integrability is provided by
  -- `lintegral_enorm_noiseDens_mul`
  -- `noiseDens` as the noise pdf evaluated along the translation `y ↦ y - A h`
  have hndT :
    ∀ (h y : EuclideanSpace ℝ (Fin n)),
      noiseDens n S hS A y h =
        multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ)))) := by
    intro h y
    simp only [noiseDens]
    rw [show
        ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) =
          (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))
        from by ring]
  -- measurability facts
  have hfnmeas :
    Measurable
      (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) :=
    measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
  have hndmeas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        noiseDens n S hS A p.1 p.2) := by
    simp only [noiseDens]
    exact hfnmeas.comp (by fun_prop)
  have hφmeas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        Complex.exp (Complex.ofReal (inner ℝ p.1 t) * Complex.I)) := by
    fun_prop
  -- replace `f` by a measurable representative
  have hfae : AEMeasurable f volume := hfint.aemeasurable
  set f' : EuclideanSpace ℝ (Fin n) → ℝ := hfae.mk f with hf'def
  have hf'meas : Measurable f' := hfae.measurable_mk
  have hf'ae : f =ᵐ[volume] f' := hfae.ae_eq_mk
  -- inner integrals agree a.e., hence pointwise after swapping the integrand
  have hfy' :
    ∀ y : EuclideanSpace ℝ (Fin n),
      ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f' h ∂volume =
        ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume := by
    intro y
    exact integral_congr_ae (hf'ae.mono fun x hx => by simp only [hx])
  -- measurability of the map `y ↦ ∫ f_n(y - A h) f'(h) dh` via Fubini's measurability lemma
  have hmeasF' :
    StronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) =>
        ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f' h ∂volume) :=
    (hndmeas.comp measurable_swap).mul
        (hf'meas.comp measurable_fst) |>.stronglyMeasurable.integral_prod_left
  -- hence a.e.-measurability of the density `f_y`
  have hmeasrho :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fyPDF n S hS A f y)) volume :=
    AEMeasurable.congr (ENNReal.measurable_ofReal.comp_aemeasurable hmeasF'.aemeasurable)
      (Filter.Eventually.of_forall fun y => by
        simp only [fyPDF]
        exact congrArg ENNReal.ofReal (hfy' y))
  -- Tonelli: the coupled integrand is integrable on the product
  have hDint :
    MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        noiseDens n S hS A p.1 p.2 * f p.2)
      (volume.prod volume) :=
    ⟨hndmeas.aestronglyMeasurable.mul hfint.1.comp_snd, by
      rw [hasFiniteIntegral_iff_enorm, lintegral_enorm_noiseDens_mul n S hS A f hf]
      exact ENNReal.one_lt_top⟩
  -- the noise measure, as a named local abbreviation
  set μn : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.withDensity
      (fun y : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)) with
    hμndef
  have hexpmeas :
    Measurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (Complex.ofReal (inner ℝ x t) * Complex.I)) := by
    fun_prop
  -- the characteristic function of the noise in integral form
  have hmeasφn :
    AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x))
      volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hfnint.aemeasurable
  have hcharN :
    ∫ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
          Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z) ∂volume =
      charFun μn t := by
    rw [hμndef, charFun_apply,
      integral_withDensity_eq_integral_toReal_smul₀ hmeasφn (by simp)
        (fun z => Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show
      Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
          Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z) =
        (ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z)).toReal •
          Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I)
    rw [Complex.real_smul, ENNReal.toReal_ofReal (hposn z), mul_comm]
  -- Fubini: the complex integrand is dominated by the Tonelli-integrable `hDint`
  have hGaes :
    MeasureTheory.AEStronglyMeasurable
      (Function.uncurry fun (y h : EuclideanSpace ℝ (Fin n)) =>
        Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
          (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)))
      (volume.prod volume) :=
    (hφmeas.aestronglyMeasurable.mul
      ((Complex.measurable_ofReal.comp hndmeas).aemeasurable.aestronglyMeasurable.mul
        ((Complex.measurable_ofReal.comp_aemeasurable
            hfint.aemeasurable.comp_snd).aestronglyMeasurable)))
  have hintH :
    MeasureTheory.Integrable
      (Function.uncurry fun (y h : EuclideanSpace ℝ (Fin n)) =>
        Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
          (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)))
      (volume.prod volume) := by
    refine hDint.mono' hGaes (Filter.Eventually.of_forall fun p => le_of_eq ?_)
    show
      ‖(Complex.exp (Complex.ofReal (inner ℝ p.1 t) * Complex.I)) *
            (Complex.ofReal (noiseDens n S hS A p.1 p.2) * Complex.ofReal (f p.2))‖ =
        noiseDens n S hS A p.1 p.2 * f p.2
    have hn1 : ‖Complex.ofReal (noiseDens n S hS A p.1 p.2)‖ = |noiseDens n S hS A p.1 p.2| :=
      RCLike.norm_ofReal _
    have hf1 : ‖Complex.ofReal (f p.2)‖ = |f p.2| := RCLike.norm_ofReal _
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hn1, hf1,
      abs_of_nonneg (hposa p.1 p.2), abs_of_nonneg (hposf p.2)]
  -- per `y`: move the constant factor out of the `h`-integral
  have hinner :
    ∀ y : EuclideanSpace ℝ (Fin n),
      Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
          Complex.ofReal (∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume) =
        ∫ h : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)) ∂volume := by
    intro y
    have h1 :=
      integral_const_mul (μ := volume) (Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I))
        (fun h : EuclideanSpace ℝ (Fin n) =>
          Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h))
    have h2 :
      ∫ h : EuclideanSpace ℝ (Fin n),
          Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h) ∂volume =
        Complex.ofReal (∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume) := by
      rw [integral_congr_ae
          (Filter.Eventually.of_forall fun h =>
            (Complex.ofReal_mul (noiseDens n S hS A y h) (f h)).symm)]
      exact integral_ofReal
    calc
      Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            Complex.ofReal (∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume) =
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            ∫ h : EuclideanSpace ℝ (Fin n),
              Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h) ∂volume :=
        by rw [h2]
      _ =
          ∫ h : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
              (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)) ∂volume :=
        h1.symm
  -- per `h`: move the `f`-factor out of the `y`-integral
  have hstep4 :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)) ∂volume =
        (∫ y : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
              Complex.ofReal (noiseDens n S hS A y h) ∂volume) *
          Complex.ofReal (f h) := by
    intro h
    have h1 :=
      integral_mul_const (μ := volume) (Complex.ofReal (f h))
        (fun y : EuclideanSpace ℝ (Fin n) =>
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            Complex.ofReal (noiseDens n S hS A y h))
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans h1
    ring
  -- per `h`: the translated inner `y`-integral is the noise characteristic function
  have hinner2 :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            Complex.ofReal (noiseDens n S hS A y h) ∂volume =
        charFun μn t *
          Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
              Complex.I) := by
    intro h
    have hφsh :
      ∀ y : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) =
          Complex.exp
              (Complex.ofReal
                  (inner ℝ (WithLp.toLp 2 (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))) t) *
                Complex.I) *
            Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                Complex.I) := by
      intro y
      have heq :
        (WithLp.toLp 2 (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))) +
            (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) =
          y := by
        rw [← WithLp.toLp_add,
          show
            (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ)) + A.mulVec (h : Fin n → ℝ) =
              (y : Fin n → ℝ)
            by ring]
      conv_lhs => rw [← heq]
      rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hGtrans :
      ∀ y : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            Complex.ofReal (noiseDens n S hS A y h) =
          (fun z : EuclideanSpace ℝ (Fin n) =>
                Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
                  Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z))
              (WithLp.toLp 2 (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))) *
            Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                Complex.I) := by
      intro y
      rw [hndT h y, hφsh y, mul_right_comm]
    have hmeasg :
      MeasureTheory.AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) =>
          Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
            Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z))
        volume :=
      (hexpmeas.mul (Complex.measurable_ofReal.comp hfnmeas)).aestronglyMeasurable
    calc
      ∫ y : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
              Complex.ofReal (noiseDens n S hS A y h) ∂volume =
          ∫ y : EuclideanSpace ℝ (Fin n),
            (fun z : EuclideanSpace ℝ (Fin n) =>
                  Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
                    Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z))
                (WithLp.toLp 2 (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))) *
              Complex.exp
                (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                  Complex.I) ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall hGtrans)
      _ =
          (∫ y : EuclideanSpace ℝ (Fin n),
              (fun z : EuclideanSpace ℝ (Fin n) =>
                  Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
                    Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z))
                (WithLp.toLp 2 (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))) ∂volume) *
            Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) :=
        integral_mul_const
          (Complex.exp
            (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I))
          (fun y : EuclideanSpace ℝ (Fin n) =>
            (fun z : EuclideanSpace ℝ (Fin n) =>
                Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
                  Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z))
              (WithLp.toLp 2 (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))))
      _ =
          (∫ y : EuclideanSpace ℝ (Fin n),
              Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
                Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y) ∂volume) *
            Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) :=
        congrArg
          (fun I : ℂ =>
            I *
              Complex.exp
                (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I))
          (integral_toLp_trans n (-(A.mulVec (h : Fin n → ℝ)))
            (fun z : EuclideanSpace ℝ (Fin n) =>
              Complex.exp (Complex.ofReal (inner ℝ z t) * Complex.I) *
                Complex.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z))
            hmeasg)
      _ =
          charFun μn t *
            Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) :=
        by rw [hcharN]
  -- final assembly
  calc
    charFun
          (volume.withDensity
            (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fyPDF n S hS A f y)))
          t =
        ∫ y : EuclideanSpace ℝ (Fin n),
          (ENNReal.ofReal (fyPDF n S hS A f y)).toReal •
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) ∂volume :=
      by
      rw [charFun_apply,
        integral_withDensity_eq_integral_toReal_smul₀ hmeasrho (by simp)
          (fun y => Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I))]
    _ =
        ∫ y : EuclideanSpace ℝ (Fin n),
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            Complex.ofReal
              (∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume) ∂volume :=
      by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show
        (ENNReal.ofReal (fyPDF n S hS A f y)).toReal •
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) =
          Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
            Complex.ofReal (∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume)
      rw [Complex.real_smul, ENNReal.toReal_ofReal (hposfy y), mul_comm]
      simp only [fyPDF]
    _ =
        ∫ y : EuclideanSpace ℝ (Fin n),
          ∫ h : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
              (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)) ∂volume ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          ∫ y : EuclideanSpace ℝ (Fin n),
            Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
              (Complex.ofReal (noiseDens n S hS A y h) * Complex.ofReal (f h)) ∂volume ∂volume :=
      integral_integral_swap hintH
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          (∫ y : EuclideanSpace ℝ (Fin n),
              Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
                Complex.ofReal (noiseDens n S hS A y h) ∂volume) *
            Complex.ofReal (f h) ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall hstep4)
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          (charFun μn t *
              Complex.exp
                (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                  Complex.I)) *
            Complex.ofReal (f h) ∂volume :=
      integral_congr_ae
        (Filter.Eventually.of_forall fun h => by
          show
            (∫ y : EuclideanSpace ℝ (Fin n),
                  Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I) *
                    Complex.ofReal (noiseDens n S hS A y h) ∂volume) *
                Complex.ofReal (f h) =
              (charFun μn t *
                  Complex.exp
                    (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                      Complex.I)) *
                Complex.ofReal (f h)
          rw [hinner2 h])
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            f h *
            charFun μn t ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall fun h => by ring)
    _ =
        (∫ h : EuclideanSpace ℝ (Fin n),
            Complex.exp
                (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) *
                  Complex.I) *
              f h ∂volume) *
          charFun μn t :=
      integral_mul_const (charFun μn t)
        (fun h : EuclideanSpace ℝ (Fin n) =>
          Complex.exp
              (Complex.ofReal (inner ℝ (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) t) * Complex.I) *
            f h)

/-- `f_y(y) = ∫ f_n(y - A h) f(h) dh` is a pdf: nonnegative (integrandwise) with total
mass `1` (Fubini on the Tonelli-integrable joint integrand, then the translation `y ↦ y - A h`
in the inner integral). -/
theorem isPdf_fyPDF (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    IsPdf (fyPDF n S hS A f) := by
  classical
  have hposf : 0 ≤ f := hf.1
  have hfint : MeasureTheory.Integrable f volume := integrable_of_isPdf hf
  have hfnmeas :
    Measurable
      (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) :=
    measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
  have hndmeas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        noiseDens n S hS A p.1 p.2) := by
    simp only [noiseDens]
    exact hfnmeas.comp (by fun_prop)
  have hndT :
    ∀ (h y : EuclideanSpace ℝ (Fin n)),
      noiseDens n S hS A y h =
        multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ)))) := by
    intro h y
    simp only [noiseDens]
    rw [show
        ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) =
          (-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ))
        from by ring]
  have hintn :
    ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x ∂volume =
      1 := by
    have h1 := integral_multivariateGaussianPDF_one n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS
    have hpdf :
      ∀ x : EuclideanSpace ℝ (Fin n),
        multivariateGaussianPDF n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS x =
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x :=
      fun _ => rfl
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x => (hpdf x).symm)).trans h1
  -- mass of the translated noise density along each `h`
  have hmassy :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ∫ y : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h ∂volume = 1 := by
    intro h
    calc
      ∫ y : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h ∂volume =
          ∫ y : EuclideanSpace ℝ (Fin n),
            multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
              (WithLp.toLp 2 ((-(A.mulVec (h : Fin n → ℝ)) + (y : Fin n → ℝ)))) ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => hndT h y)
      _ =
          ∫ y : EuclideanSpace ℝ (Fin n),
            multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y ∂volume :=
        integral_toLp_trans n (-(A.mulVec (h : Fin n → ℝ)))
          (fun z : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS z)
          hfnmeas.aestronglyMeasurable
      _ = 1 := hintn
  -- Fubini on the ℝ-valued joint integrand
  have hDint :
    MeasureTheory.Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        noiseDens n S hS A p.1 p.2 * f p.2)
      (volume.prod volume) :=
    ⟨hndmeas.aestronglyMeasurable.mul hfint.1.comp_snd, by
      rw [hasFiniteIntegral_iff_enorm, lintegral_enorm_noiseDens_mul n S hS A f hf]
      exact ENNReal.one_lt_top⟩
  refine ⟨?_, ?_⟩
  · intro y
    simp only [fyPDF]
    exact
      integral_nonneg fun h =>
        mul_nonneg
          (by
            simp only [noiseDens]
            rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
                (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
            positivity)
          (hposf h)
  · calc
      ∫ y : EuclideanSpace ℝ (Fin n), fyPDF n S hS A f y ∂volume =
          ∫ y : EuclideanSpace ℝ (Fin n),
            ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume ∂volume :=
        by simp only [fyPDF]
      _ =
          ∫ h : EuclideanSpace ℝ (Fin n),
            ∫ y : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume ∂volume :=
        integral_integral_swap hDint
      _ = ∫ h : EuclideanSpace ℝ (Fin n), f h ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        have h1 :=
          integral_mul_const (μ := volume) (f h)
            (fun y : EuclideanSpace ℝ (Fin n) => noiseDens n S hS A y h)
        rw [hmassy h, one_mul] at h1
        exact h1
      _ = 1 := hf.2

/-- Assembly of Step 3: the law of `y = A h + n` equals `volume.withDensity (fun y =>
ENNReal.ofReal (f_y y))`, i.e. `f_y` is the pdf of the observations. Both sides are finite
measures on `EuclideanSpace ℝ (Fin n)` with equal characteristic functions
(`charFun_map_fy` and `charFun_fyPDF_density`), so `Measure.ext_of_charFun` applies. -/
theorem fyPDF_eq_map (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    Measure.map
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          WithLp.toLp 2 (A.mulVec (p.1 : Fin n → ℝ)) + p.2)
        ((volume.withDensity (fun h => ENNReal.ofReal (f h))).prod
          (volume.withDensity
            (fun y => ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y)))) =
      volume.withDensity (fun y => ENNReal.ofReal (fyPDF n S hS A f y)) := by
  classical
  have hposf : 0 ≤ f := hf.1
  have hfint : MeasureTheory.Integrable f volume := integrable_of_isPdf hf
  have hpdfpdf : IsPdf (fyPDF n S hS A f) := isPdf_fyPDF n S hS A f hf
  have hposfy : 0 ≤ fyPDF n S hS A f := hpdfpdf.1
  have hpdfint : MeasureTheory.Integrable (fyPDF n S hS A f) volume := integrable_of_isPdf hpdfpdf
  -- finiteness of the two density measures on the left
  have hlintf : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f x) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall fun x => hposf x),
      hf.2, ENNReal.ofReal_one]
  have hposn :
    ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x := by
    intro x
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS x]
    positivity
  have hintn :
    ∫ x : EuclideanSpace ℝ (Fin n), multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x ∂volume =
      1 := by
    have h1 := integral_multivariateGaussianPDF_one n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS
    have hpdf :
      ∀ x : EuclideanSpace ℝ (Fin n),
        multivariateGaussianPDF n (WithLp.toLp 2 (0 : Fin n → ℝ)) S hS x =
          multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x :=
      fun _ => rfl
    exact (integral_congr_ae (Filter.Eventually.of_forall fun x => (hpdf x).symm)).trans h1
  have hfnint :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x)
      volume :=
    MeasureTheory.Integrable.of_integral_ne_zero
      (by
        rw [hintn]; exact one_ne_zero)
  have hlintn :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∂volume =
      1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfnint (Filter.Eventually.of_forall fun x => hposn x),
      hintn, ENNReal.ofReal_one]
  have hμhfin :
    MeasureTheory.IsFiniteMeasure
      (volume.withDensity (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (f h))) :=
    isFiniteMeasure_withDensity
      (by
        rw [hlintf]; simp)
  have hμnfin :
    MeasureTheory.IsFiniteMeasure
      (volume.withDensity
        (fun y : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal (multivariateGaussianPDF n (0 : Fin n → ℝ) S hS y))) :=
    isFiniteMeasure_gaussianPDF_withDensity n (0 : Fin n → ℝ) S hS
  -- finiteness of the right-hand side: `f_y` has mass `1`
  have hrhsfin :
    MeasureTheory.IsFiniteMeasure
      (volume.withDensity
        (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fyPDF n S hS A f y))) :=
    isFiniteMeasure_withDensity
      (by
        rw [←
          ofReal_integral_eq_lintegral_ofReal hpdfint
            (Filter.Eventually.of_forall fun y => hposfy y),
          hpdfpdf.2, ENNReal.ofReal_one]
        exact ENNReal.one_ne_top)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_fy n S hS A f hf t, charFun_fyPDF_density n S hS A f hf t]

/-! ## The main result (appendix_1.tex, `thm:main_result`)

The conditional mean estimate (CME) for the model `y = A h + n` is
`ĥ(y) = ∫ h · f_n(y - A h) f_h(h) / f_y(y) dh`. The main theorem states that if `f_h^{(K)}`
is a sequence of continuous pdfs converging uniformly to `f_h`, then the corresponding CMEs
converge to `ĥ` pointwise, and uniformly on every closed ball `B_r = {y : ‖y‖ ≤ r}`.

Notes on the formalization:
* Membership in the set `C` of continuous pdfs is expressed as `IsPdf f ∧ Continuous f`
  (`IsPdf` is the existing predicate; continuity is a separate hypothesis, as in
  `uniform_convergence_fy_pdf`).
* `f_n = N(0, Σ)` is not an arbitrary member of `C` but *the* Gaussian pdf
  `multivariateGaussianPDF n 0 S hS` (via `noiseDens`/`fyPDF`); its membership in `C`
  (positivity, mass, continuity) is derivable from `S.PosDef` and is not a hypothesis.
* Invertibility of `A` is `IsUnit A.det`, matching `uniform_convergence_fy`.
* The statement does *not* need `VanishesAtInfinity fh`: the `K`-independent factor
  `∫ ‖h‖ f_n(y - A h) dh` in the proof is bounded via `lem:bound_norm`'s Gaussian moment
  computation, which involves only `f_n`.
* `ĥ` and `ĥ^{(K)}` are the same construction applied to `fh` and `fhK K` respectively
  (one definition `cme`, instantiated twice).
* Division by `f_y^{(K)}(y)` is total in `ℝ`; positivity of `f_y^{(K)}` (proved in the
  appendix) is a fact about the construction, not a hypothesis of the statement. -/

/-! ## Step B.1 of `plan_main_theorem.md`: quantitative Gaussian domination -/

/-- The Euclidean norm squared of a plain vector agrees with its dot product with itself. -/
theorem dotProduct_self_eq_norm_sq {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  calc
    v ⬝ᵥ v = v ⬝ᵥ star v := by rw [show star v = v from by simp]
    _ = inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 v) := (EuclideanSpace.inner_toLp_toLp v v).symm
    _ = ‖WithLp.toLp 2 v‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Quantitative positive definiteness (Step B.1 of `plan_main_theorem.md`): a positive
definite matrix has a quadratic form dominating a positive multiple of `v ⬝ᵥ v`. Via the
positive square root `B = √M` and the operator norm of `B⁻¹`:
`‖v‖ = ‖B⁻¹ (B v)‖ ≤ ‖B⁻¹‖ ‖B v‖`. -/
theorem posDef_quadForm_ge (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : Fin n → ℝ, lam * (v ⬝ᵥ v) ≤ (M *ᵥ v) ⬝ᵥ v := by
  classical
  have hM0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef
  set B : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt M with hBdef
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M hM0
  have hBnn : 0 ≤ B := by
    rw [hBdef]; exact CFC.sqrt_nonneg M
  have hBher : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hBnn).1
  have hBT : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hBher
  have hBdetSq : B.det ^ 2 = M.det := by rw [pow_two, ← Matrix.det_mul, hBB]
  have hBdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr
      (by
        intro h0
        have h2 : M.det = 0 := by
          rw [← hBdetSq, h0]; simp
        exact absurd h2 (ne_of_gt hM.det_pos))
  -- the shift identity
  have hinv : ∀ u : Fin n → ℝ, B⁻¹ *ᵥ (B *ᵥ u) = u := by
    intro u
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]
  -- the mulVec of `B⁻¹` as a continuous linear map, with its operator norm
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B⁻¹ with hLdef
  have hLapply : ∀ x : EuclideanSpace ℝ (Fin n), (L x).ofLp = B⁻¹ *ᵥ x.ofLp := fun x =>
    Matrix.ofLp_toEuclideanCLM B⁻¹ x
  set K : ℝ := ‖L‖ with hKdef
  -- the key element identity: `v = B⁻¹ *ᵥ (B *ᵥ v)` at the `EuclideanSpace` level
  have h1 :
    ∀ v : Fin n → ℝ, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) = L (WithLp.toLp 2 (B *ᵥ v)) := by
    intro v
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, hLapply (WithLp.toLp 2 (B *ᵥ v)), WithLp.ofLp_toLp]
    exact (hinv v).symm
  by_cases hK0 : K = 0
  · -- trivial space: every quadratic form vanishes
    refine ⟨1, one_pos, fun v => ?_⟩
    have hnorm0 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ = 0 := by
      have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (B *ᵥ v))
      rw [← h1 v, ← hKdef, hK0, zero_mul] at h2
      exact le_antisymm h2 (norm_nonneg _)
    have hRHS : 0 ≤ (M *ᵥ v) ⬝ᵥ v := by
      have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hM.posSemidef v
      rwa [dotProduct_comm] at h
    rw [dotProduct_self_eq_norm_sq v, hnorm0]
    simp
    exact hRHS
  · have hKpos : 0 < K := by
      rw [hKdef]
      refine norm_pos_iff.mpr ?_
      intro hL0
      exact
        hK0
          (by
            rw [hKdef, hL0]; exact norm_zero)
    refine ⟨K⁻¹ * K⁻¹, by positivity, fun v => ?_⟩
    have hbound :
      K⁻¹ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ := by
      have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (B *ᵥ v))
      rw [← h1 v, ← hKdef] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hKpos))
      rwa [← mul_assoc, inv_mul_cancel₀ hK0, one_mul] at h3
    have hmove : (M *ᵥ v) ⬝ᵥ v = ‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have hid : (M *ᵥ v) = B *ᵥ (B *ᵥ v) := by rw [Matrix.mulVec_mulVec, ← hBB]
      have ht : v ⬝ᵥ Bᵀ *ᵥ (B *ᵥ v) = (B *ᵥ v) ⬝ᵥ B *ᵥ v :=
        Matrix.dotProduct_transpose_mulVec B v (B *ᵥ v)
      rw [hBT] at ht
      calc
        (M *ᵥ v) ⬝ᵥ v = (B *ᵥ (B *ᵥ v)) ⬝ᵥ v := by rw [hid]
        _ = v ⬝ᵥ (B *ᵥ (B *ᵥ v)) := dotProduct_comm _ _
        _ = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := ht
        _ = ‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
          dotProduct_self_eq_norm_sq (B *ᵥ v)
    calc
      K⁻¹ * K⁻¹ * (v ⬝ᵥ v) = (K⁻¹ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖) ^ 2 := by
        rw [dotProduct_self_eq_norm_sq v]
        ring
      _ ≤ ‖(WithLp.toLp 2 (B *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr (le_of_lt hKpos)) (norm_nonneg _))
              (norm_nonneg _)).mpr
          hbound
      _ = (M *ᵥ v) ⬝ᵥ v := hmove.symm

/-- Quantitative Gaussian domination (Step B.1 of `plan_main_theorem.md`): the noise density
along `y − A·` decays like a Gaussian in `‖h‖`, with an `exp(κ‖y‖²)` factor; all constants
depend only on `S` and `A`. -/
theorem noiseDens_decay (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    ∃ κ c cS : ℝ,
      0 < κ ∧
        0 < c ∧
        0 < cS ∧
        ∀ (y h : EuclideanSpace ℝ (Fin n)),
          noiseDens n S hS A y h ≤ cS * Real.exp (κ * ‖y‖ ^ 2) * Real.exp (-(c * ‖h‖ ^ 2)) := by
  classical
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSdetpos : 0 < S.det := hS.det_pos
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hSdetpos
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hSdetpos)
  have hSU : IsUnit (S : Matrix (Fin n) (Fin n) ℝ) := (Matrix.isUnit_iff_isUnit_det S).mpr hSdet
  have hSinvU : IsUnit (S⁻¹ : Matrix (Fin n) (Fin n) ℝ) := Matrix.isUnit_nonsing_inv_iff.mpr hSU
  -- the operator norm of the mulVec of `A⁻¹`
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A⁻¹ with hLdef
  have hLapply : ∀ x : EuclideanSpace ℝ (Fin n), (L x).ofLp = A⁻¹ *ᵥ x.ofLp := fun x =>
    Matrix.ofLp_toEuclideanCLM A⁻¹ x
  have hAinv : ∀ u : Fin n → ℝ, A⁻¹ *ᵥ (A *ᵥ u) = u := by
    intro u
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  have h1 :
    ∀ v : Fin n → ℝ, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) = L (WithLp.toLp 2 (A *ᵥ v)) := by
    intro v
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, hLapply (WithLp.toLp 2 (A *ᵥ v)), WithLp.ofLp_toLp]
    exact (hAinv v).symm
  set K : ℝ := ‖L‖ with hKdef
  by_cases hK0 : K = 0
  · -- trivial space (n = 0): all norms vanish
    refine
      ⟨1, 1, ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹, one_pos, one_pos,
        inv_pos.mpr (mul_pos h2pi hSqrtpos), ?_⟩
    intro y h
    have hnorm0y : ‖y‖ = 0 := by
      have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (A *ᵥ (y : Fin n → ℝ)))
      rw [← h1 (y : Fin n → ℝ), ← hKdef, hK0, zero_mul] at h2
      exact le_antisymm h2 (norm_nonneg _)
    have hnorm0h : ‖h‖ = 0 := by
      have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (A *ᵥ (h : Fin n → ℝ)))
      rw [← h1 (h : Fin n → ℝ), ← hKdef, hK0, zero_mul] at h2
      exact le_antisymm h2 (norm_nonneg _)
    rw [show (y : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 ((y : Fin n → ℝ)) from rfl, hnorm0y,
      show (h : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 ((h : Fin n → ℝ)) from rfl, hnorm0h]
    simp only [mul_zero, zero_pow two_ne_zero, Real.exp_zero, mul_one, neg_zero]
    simp only [noiseDens]
    exact
      multivariateGaussianPDF_le_const n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))
  · have hKpos : 0 < K := by
      refine norm_pos_iff.mpr ?_
      intro hL0
      exact
        hK0
          (by
            rw [hKdef, hL0]; exact norm_zero)
    have hAge :
      ∀ v : Fin n → ℝ,
        K⁻¹ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤
          ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ (Fin n))‖ := by
      intro v
      have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (A *ᵥ v))
      rw [← h1 v, ← hKdef] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hKpos))
      rwa [← mul_assoc, inv_mul_cancel₀ hK0, one_mul] at h3
    -- `S⁻¹` is positive definite
    have hSH : S.IsHermitian := hS.1
    have hST : Sᵀ = S := by
      ext i j
      simpa using hSH.apply i j
    have hSinvH : S⁻¹.IsHermitian := by
      have h1 : S⁻¹ᵀ = S⁻¹ := by rw [← transpose_nonsing_inv S hSdet, hST]
      exact
        Matrix.ext
          (fun i j => by simpa using (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) h1).symm)
    have hSinvPD : S⁻¹.PosDef := by
      refine
        Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
          ⟨?_, mulVec_injective_of_isUnit hSinvU⟩
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSinvH ?_
      intro u
      have h := Matrix.PosSemidef.dotProduct_mulVec_nonneg hS.posSemidef (S⁻¹ *ᵥ u)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec] at h
      simpa [dotProduct_comm] using h
    obtain ⟨lamS, hlamS, hquadS⟩ := posDef_quadForm_ge n S⁻¹ hSinvPD
    refine
      ⟨lamS / 2, lamS / (4 * K * K), ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹,
        div_pos hlamS two_pos,
        div_pos hlamS (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hKpos) hKpos),
        inv_pos.mpr (mul_pos h2pi hSqrtpos), ?_⟩
    intro y h
    -- the explicit form of the noise density
    have hform :
      noiseDens n S hS A y h =
        ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
          Real.exp
            (-(((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
                  ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) /
                2)) := by
      simp only [noiseDens]
      rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))),
        WithLp.ofLp_toLp, sub_zero]
    -- the reverse triangle: `|K⁻¹‖h‖ − ‖y‖| ≤ ‖y − A·h‖`
    have h1' :
      (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) =
        y -
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
            EuclideanSpace ℝ (Fin n)) := by
      rw [WithLp.toLp_sub, WithLp.toLp_ofLp, WithLp.toLp_ofLp, sub_sub_cancel]
    have htri1 :
      ‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ +
          ‖y‖ := by
      have h2 :
        ‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤
          ‖y - (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ + ‖y‖ := by
        have h1 :=
          norm_add_le ((WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) - y) y
        rw [sub_add_cancel, norm_sub_rev] at h1
        exact h1
      have hyd :
        ‖y - (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ =
          ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
              EuclideanSpace ℝ (Fin n))‖ := by
        have h3 :
          y - (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) =
            (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
              EuclideanSpace ℝ (Fin n)) := by
          rw [h1', sub_sub_cancel]
        rw [h3]
      linarith [h2, hyd]
    have htri2 :
      ‖y‖ ≤
        ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ +
          ‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ := by
      have h2' :
        y =
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) +
            (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) := by
        have h3 := (eq_sub_iff_add_eq).mp h1'
        rw [add_comm]
        exact h3.symm
      calc
        ‖y‖ =
            ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
                  EuclideanSpace ℝ (Fin n)) +
                (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ :=
          by exact congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) h2'
        _ ≤
            ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
                  EuclideanSpace ℝ (Fin n))‖ +
              ‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ :=
          norm_add_le _ _
    have habs :
      |‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ - ‖y‖| ≤
        ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ :=
      abs_le.mpr ⟨by linarith [htri1], by linarith [htri2]⟩
    have hsq :
      (‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ - ‖y‖) ^ 2 ≤
        ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^
          2 := by
      have h2 := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr habs
      rwa [sq_abs] at h2
    have hAh2 :
      (K⁻¹ * ‖h‖) ^ 2 ≤
        ‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have h1 :=
        mul_le_mul (hAge h) (hAge h) (mul_nonneg (inv_nonneg.mpr hKpos.le) (norm_nonneg _))
          (norm_nonneg _)
      rw [← pow_two, ← pow_two] at h1
      exact h1
    have hK2 :
      K⁻¹ * K⁻¹ * ‖h‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      have h1d : (K⁻¹ * ‖h‖) ^ 2 = K⁻¹ * K⁻¹ * ‖h‖ ^ 2 := by ring
      rw [← h1d]
      exact hAh2
    have hlin :
      -(((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
              ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) /
            2) ≤
        (lamS / 2) * ‖y‖ ^ 2 + -(lamS / (4 * K * K) * ‖h‖ ^ 2) := by
      have h1 :
        lamS * (K⁻¹ * K⁻¹ * ‖h‖ ^ 2 / 2 - ‖y‖ ^ 2) ≤
          (S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
            ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) := by
        have h2 :
          lamS * (K⁻¹ * K⁻¹ * ‖h‖ ^ 2 / 2 - ‖y‖ ^ 2) ≤
            lamS *
              (‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2 -
                ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hK2]) (le_of_lt hlamS)
        have h3 :
          lamS *
              (‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2 -
                ‖y‖ ^ 2) ≤
            lamS *
              ((‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ - ‖y‖) ^
                2) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlamS)
          nlinarith [sq_nonneg
              (‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ / 2 - ‖y‖)]
        have h4 :
          lamS *
              ((‖(WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ - ‖y‖) ^
                2) ≤
            lamS *
              ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
                    EuclideanSpace ℝ (Fin n))‖ ^
                2 :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hlamS)
        have h5 :
          lamS *
              ‖(WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :
                    EuclideanSpace ℝ (Fin n))‖ ^
                2 ≤
            lamS *
              (((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) ⬝ᵥ
                ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) := by
          rw [dotProduct_self_eq_norm_sq]
        linarith [h2, h3, h4, h5, hquadS ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))]
      have h1' :
        (lamS / (4 * K * K)) * ‖h‖ ^ 2 - (lamS / 2) * ‖y‖ ^ 2 ≤
          ((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
              ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) /
            2 := by
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [show
            ((1 : ℝ) / 2) * (lamS * (K⁻¹ * K⁻¹ * ‖h‖ ^ 2 / 2 - ‖y‖ ^ 2)) =
              (lamS / (4 * K * K)) * ‖h‖ ^ 2 - (lamS / 2) * ‖y‖ ^ 2
            from by ring,
          show
            ((1 : ℝ) / 2) *
                ((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
                  ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) =
              ((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
                  ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) /
                2
            from by ring] at h2
        exact h2
      have hnn :
        0 ≤
          (S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
            ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) := by
        have h :=
          Matrix.PosSemidef.dotProduct_mulVec_nonneg hSinvPD.posSemidef
            ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))
        simpa [dotProduct_comm] using h
      have hhalf :
        ((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
              ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) /
            2 ≤
          (S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
            ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)) :=
        div_le_self hnn (by norm_num)
      linarith [h1', hhalf]
    -- the exponential bound and the conclusion
    have hexp :
      Real.exp
          (-(((S⁻¹ *ᵥ ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) ⬝ᵥ
                ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ))) /
              2)) ≤
        Real.exp ((lamS / 2) * ‖y‖ ^ 2) * Real.exp (-(lamS / (4 * K * K) * ‖h‖ ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hlin
    rw [hform, mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp (le_of_lt (inv_pos.mpr (mul_pos h2pi hSqrtpos)))

/-- Uniform moment bound (Step A.1 of `plan_main_theorem.md`): on the ball `‖y‖ ≤ r` the
`K`-independent factor `∫ ‖h‖ f_n(y − A h) dh` is bounded by a constant depending only on
`n, S, A, r`. Via the translation `h = h' + A⁻¹ y` (`integral_toLp_trans`), the triangle
inequality, and the per-`y` integrability `integral_gaussian_bounded`. -/
theorem noiseDens_moment_uniform (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (r : ℝ) (_hr : 0 < r) :
    ∃ C : ℝ,
      ∀ y : EuclideanSpace ℝ (Fin n),
        ‖y‖ ≤ r → ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume ≤ C := by
  classical
  -- the operator-norm constant of `A⁻¹`
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A⁻¹ with hLdef
  have hLapply : ∀ x : EuclideanSpace ℝ (Fin n), (L x).ofLp = A⁻¹ *ᵥ x.ofLp := fun x =>
    Matrix.ofLp_toEuclideanCLM A⁻¹ x
  set K : ℝ := ‖L‖ with hKdef
  have hK0 : 0 ≤ K := norm_nonneg _
  have hAYle :
    ∀ y : EuclideanSpace ℝ (Fin n),
      ‖(WithLp.toLp 2 (A⁻¹.mulVec (y : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ K * ‖y‖ := by
    intro y
    have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (y : Fin n → ℝ))
    have h3 :
      (WithLp.toLp 2 (A⁻¹.mulVec (y : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) =
        L (WithLp.toLp 2 (y : Fin n → ℝ)) := by
      apply WithLp.ofLp_injective
      show A⁻¹ *ᵥ (y : Fin n → ℝ) = A⁻¹ *ᵥ (y : Fin n → ℝ)
      rfl
    rw [← h3] at h2
    exact h2
  -- the mass and integrability of the noise density at `y = 0`
  have hint0 : ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A 0 h ∂volume = (|A.det| : ℝ)⁻¹ :=
    integral_noise_pullback n S hS A hA 0
  have hnd0 : MeasureTheory.Integrable (noiseDens n S hS A 0) volume :=
    MeasureTheory.Integrable.of_integral_ne_zero
      (by
        rw [hint0]
        exact inv_ne_zero (abs_ne_zero.mpr (isUnit_iff_ne_zero.mp hA)))
  refine
    ⟨(∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A 0 h ∂volume) +
        K * r * (|A.det| : ℝ)⁻¹,
      ?_⟩
  intro y hy
  set c : Fin n → ℝ := A⁻¹.mulVec (y : Fin n → ℝ) with hc
  have hAc : A.mulVec c = (y : Fin n → ℝ) := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  -- the measurability of the translated integrand
  have hG :
    MeasureTheory.AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ * noiseDens n S hS A y w) volume := by
    have hndY : MeasureTheory.AEStronglyMeasurable (noiseDens n S hS A y) volume := by
      have hcomp :
        noiseDens n S hS A y =
          (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
            (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
        funext h
        exact noiseDens_eq n S hS A y h
      rw [hcomp]
      exact
        ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
            (by fun_prop :
              Measurable
                (fun h : EuclideanSpace ℝ (Fin n) =>
                  y +
                    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A))
                      h))).aestronglyMeasurable
    exact ((Continuous.aemeasurable continuous_norm).aestronglyMeasurable).mul hndY
  calc
    ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume =
        ∫ x : EuclideanSpace ℝ (Fin n),
          ‖(WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ *
            noiseDens n S hS A y (WithLp.toLp 2 (c + (x : Fin n → ℝ))) ∂volume :=
      (integral_toLp_trans n c (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ * noiseDens n S hS A y w)
          hG).symm
    _ =
        ∫ x : EuclideanSpace ℝ (Fin n),
          ‖(WithLp.toLp 2 (x : Fin n → ℝ)) + (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n))‖ *
            noiseDens n S hS A 0 x ∂volume :=
      by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show
        ‖(WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ *
            noiseDens n S hS A y (WithLp.toLp 2 (c + (x : Fin n → ℝ))) =
          ‖(WithLp.toLp 2 (x : Fin n → ℝ)) + (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n))‖ *
            noiseDens n S hS A 0 x
      have hndEq :
        noiseDens n S hS A y (WithLp.toLp 2 (c + (x : Fin n → ℝ))) = noiseDens n S hS A 0 x := by
        simp only [noiseDens]
        rw [Matrix.mulVec_add, hAc, WithLp.ofLp_zero]
        rw [show ((y : Fin n → ℝ) - (y + A.mulVec (x : Fin n → ℝ))) = (0 - A.mulVec (x : Fin n → ℝ))
            from by ring]
      have hnormEq :
        (WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) =
          (WithLp.toLp 2 (x : Fin n → ℝ)) + (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n)) := by
        rw [WithLp.toLp_add, add_comm]
      rw [hndEq, hnormEq]
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ + K * ‖y‖) * noiseDens n S hS A 0 x ∂volume := by
      refine
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x =>
            mul_nonneg (norm_nonneg _)
              (by
                simp only [noiseDens]
                rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
                    (WithLp.toLp 2 (WithLp.ofLp 0 - A.mulVec (x : Fin n → ℝ)))]
                positivity))
          ?_ (Filter.Eventually.of_forall fun x => ?_)
      · -- integrability of the dominating integrand
        have hA :
          MeasureTheory.Integrable
            (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ * noiseDens n S hS A 0 x) volume := by
          simpa only [noiseDens] using integral_gaussian_bounded n S hS A hA 0
        have hB :
          MeasureTheory.Integrable
            (fun x : EuclideanSpace ℝ (Fin n) => (K * ‖y‖) * noiseDens n S hS A 0 x) volume := by
          exact
            (MeasureTheory.Integrable.smul (K * ‖y‖) hnd0).congr
              (Filter.Eventually.of_forall fun x => by simp)
        have hpt :
          ∀ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ * noiseDens n S hS A 0 x + (K * ‖y‖) * noiseDens n S hS A 0 x =
              (‖x‖ + K * ‖y‖) * noiseDens n S hS A 0 x :=
          fun x => by rw [add_mul]
        exact (hA.add hB).congr (Filter.Eventually.of_forall fun x => hpt x)
      · -- the pointwise bound
        refine
          mul_le_mul_of_nonneg_right (le_trans (norm_add_le _ _) (add_le_add (le_refl _) (hAYle y)))
            (by
              simp only [noiseDens]
              rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
                  (WithLp.toLp 2 (WithLp.ofLp 0 - A.mulVec (x : Fin n → ℝ)))]
              positivity)
  -- the split and the final bound
  have hA :
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ * noiseDens n S hS A 0 x)
      volume := by
    simpa only [noiseDens] using integral_gaussian_bounded n S hS A hA 0
  have hB :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => (K * ‖y‖) * noiseDens n S hS A 0 x) volume := by
    exact
      (MeasureTheory.Integrable.smul (K * ‖y‖) hnd0).congr
        (Filter.Eventually.of_forall fun x => by simp)
  have hpt :
    ∀ x : EuclideanSpace ℝ (Fin n),
      (‖x‖ + K * ‖y‖) * noiseDens n S hS A 0 x =
        ‖x‖ * noiseDens n S hS A 0 x + (K * ‖y‖) * noiseDens n S hS A 0 x :=
    fun x => by rw [add_mul]
  have hsplit :
    ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ + K * ‖y‖) * noiseDens n S hS A 0 x ∂volume =
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ * noiseDens n S hS A 0 x ∂volume) +
        (∫ x : EuclideanSpace ℝ (Fin n), (K * ‖y‖) * noiseDens n S hS A 0 x ∂volume) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => hpt x), integral_add hA hB]
  have hc' :
    ∫ x : EuclideanSpace ℝ (Fin n), (K * ‖y‖) * noiseDens n S hS A 0 x ∂volume ≤
      (K * r) * (|A.det| : ℝ)⁻¹ := by
    rw [integral_const_mul, hint0]
    exact
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK0)
        (inv_nonneg.mpr (abs_nonneg A.det))
  linarith [hsplit, hc']

/-- Step B.2 of `plan_main_theorem.md` (first part): the function `h ↦ ‖h‖ · f_n(−A h)`
is globally bounded by a positive constant. From the decay bound B.1 at `y = 0`, with the
two-case split `‖h‖ ≤ 1` / `‖h‖ ≥ 1` and the elementary estimates
`Real.exp (-(c * ‖h‖ ^ 2)) ≤ 1` and `c * ‖h‖ ≤ Real.exp (c * ‖h‖ ^ 2)`
(via `Real.add_one_le_exp`), so that `‖h‖ * exp(−c‖h‖²) ≤ max(1, 1/c)`. -/
theorem norm_mul_noiseDens_zero_le (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A 0 h ≤ D₀ := by
  classical
  obtain ⟨κ, c, cS, hκ, hc, hcS, hdecay⟩ := noiseDens_decay n S hS A hA
  refine ⟨cS * max 1 c⁻¹, mul_pos hcS (by positivity), ?_⟩
  intro h
  have hnorm0 : (0 : ℝ) ≤ ‖h‖ := norm_nonneg _
  -- the decay bound B.1 evaluated at `y = 0`
  have h0 : noiseDens n S hS A 0 h ≤ cS * Real.exp (-(c * ‖h‖ ^ 2)) := by
    have h2 := hdecay 0 h
    rwa [show (κ * (‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2)) = 0 from by simp, Real.exp_zero,
      mul_one] at h2
  rcases le_or_gt ‖h‖ 1 with h1 | h1
  · -- small case: `‖h‖ ≤ 1`, `exp(−c‖h‖²) ≤ 1`
    have hexpNonNeg : 0 ≤ c * ‖h‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have he1 : Real.exp (-(c * ‖h‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : ‖h‖ * Real.exp (-(c * ‖h‖ ^ 2)) ≤ 1 :=
      (mul_le_mul h1 he1 (Real.exp_nonneg _) zero_le_one).trans (by norm_num)
    calc
      ‖h‖ * noiseDens n S hS A 0 h ≤ ‖h‖ * (cS * Real.exp (-(c * ‖h‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h0 hnorm0
      _ = cS * (‖h‖ * Real.exp (-(c * ‖h‖ ^ 2))) := by ring
      _ ≤ cS * max 1 c⁻¹ := mul_le_mul_of_nonneg_left (hprod.trans (le_max_left (1 : ℝ) c⁻¹)) hcS.le
  · -- large case: `‖h‖ ≥ 1`, `‖h‖ * exp(−c‖h‖²) ≤ 1/c`
    have hpos : 0 < c * ‖h‖ := mul_pos hc (zero_lt_one.trans h1)
    have hne : ‖h‖ ≠ 0 := ne_of_gt (zero_lt_one.trans h1)
    have h1le : (1 : ℝ) ≤ ‖h‖ := h1.le
    have hge : c * ‖h‖ ≤ c * ‖h‖ ^ 2 := by
      calc
        c * ‖h‖ = (c * ‖h‖) * 1 := by ring
        _ ≤ (c * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_left h1le (mul_nonneg hc.le hnorm0)
        _ = c * ‖h‖ ^ 2 := by ring
    have hexple : c * ‖h‖ ≤ Real.exp (c * ‖h‖ ^ 2) := by
      have h1' := Real.add_one_le_exp (c * ‖h‖)
      have h2' := Real.exp_monotone hge
      linarith
    have hle : Real.exp (-(c * ‖h‖ ^ 2)) ≤ (c * ‖h‖)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hexple
    calc
      ‖h‖ * noiseDens n S hS A 0 h ≤ ‖h‖ * (cS * Real.exp (-(c * ‖h‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h0 hnorm0
      _ = cS * (‖h‖ * Real.exp (-(c * ‖h‖ ^ 2))) := by ring
      _ ≤ cS * (‖h‖ * (c * ‖h‖)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hnorm0) hcS.le
      _ = cS * c⁻¹ := by rw [_root_.mul_inv_rev, mul_inv_cancel_left₀ hne]
      _ ≤ cS * max 1 c⁻¹ := mul_le_mul_of_nonneg_left (le_max_right _ _) hcS.le

/-- Step B.2 of `plan_main_theorem.md` (second part): the posterior moment
`J(y) = ∫ h, (noiseDens n S hS A y h * f h) • h` is uniformly bounded on every ball
`‖y‖ ≤ r`, with a constant depending only on `n, S, A, f, r`. Via the translation
`h = h' + A⁻¹ y` (`integral_toLp_trans`), the triangle inequality, the `D₀`-bound of
`norm_mul_noiseDens_zero_le`, the pointwise Gaussian bound
`multivariateGaussianPDF_le_const` (so `noiseDens n S hS A 0 ≤ c₀`), and the translation
invariance `∫ f (toLp (c + x)) = ∫ f = 1`. -/
theorem posterior_moment_bound (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (r : ℝ) (_hr : 0 < r) :
    ∃ C : ℝ,
      ∀ y : EuclideanSpace ℝ (Fin n),
        ‖y‖ ≤ r →
          ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ ≤ C := by
  classical
  obtain ⟨D₀, _, hD₀⟩ := norm_mul_noiseDens_zero_le n S hS A hA
  -- `c₀`: the constant pointwise bound on the Gaussian pdf
  set c₀ : ℝ := ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSdetpos : 0 < S.det := hS.det_pos
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hSdetpos
  have hc₀pos : 0 < c₀ := by
    rw [hc₀def]; positivity
  have hnd0le : ∀ x : EuclideanSpace ℝ (Fin n), noiseDens n S hS A 0 x ≤ c₀ := by
    intro x
    simp only [noiseDens]
    exact
      multivariateGaussianPDF_le_const n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 (WithLp.ofLp 0 - A.mulVec (x : Fin n → ℝ)))
  -- the operator-norm constant of `A⁻¹`
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A⁻¹ with hLdef
  set K : ℝ := ‖L‖ with hKdef
  have hK0 : 0 ≤ K := norm_nonneg _
  have hAYle :
    ∀ z : EuclideanSpace ℝ (Fin n),
      ‖(WithLp.toLp 2 (A⁻¹.mulVec (z : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ K * ‖z‖ := by
    intro z
    have h2 := ContinuousLinearMap.le_opNorm L (WithLp.toLp 2 (z : Fin n → ℝ))
    have h3 :
      (WithLp.toLp 2 (A⁻¹.mulVec (z : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) =
        L (WithLp.toLp 2 (z : Fin n → ℝ)) := by
      apply WithLp.ofLp_injective
      show A⁻¹ *ᵥ (z : Fin n → ℝ) = A⁻¹ *ᵥ (z : Fin n → ℝ)
      rfl
    rw [← h3] at h2
    exact h2
  refine ⟨D₀ + K * r * c₀, ?_⟩
  intro y hy
  set c : Fin n → ℝ := A⁻¹.mulVec (y : Fin n → ℝ) with hc
  have hAc : A.mulVec c = (y : Fin n → ℝ) := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  set Cc : ℝ := ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n))‖ with hCc
  -- AES-strong measurability of the (vector-valued) translated integrand
  have hGm :
    MeasureTheory.AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin n) => (noiseDens n S hS A y w * f w) • w) volume := by
    have hndM : AEMeasurable (noiseDens n S hS A y) volume := by
      have hcomp :
        noiseDens n S hS A y =
          (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
            (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
        funext h
        exact noiseDens_eq n S hS A y h
      rw [hcomp]
      exact
        ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
            (by fun_prop :
              Measurable
                (fun h : EuclideanSpace ℝ (Fin n) =>
                  y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))).aemeasurable
    exact
      ((hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).smul
          (measurable_id.aemeasurable)).aestronglyMeasurable
  -- the translated mass of `f`
  have hTint :
    ∫ x : EuclideanSpace ℝ (Fin n), f (WithLp.toLp 2 (c + (x : Fin n → ℝ))) ∂volume = 1 := by
    rw [integral_toLp_trans n c f ((integrable_of_isPdf hf).aestronglyMeasurable)]
    exact hf.2
  have hTfint :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) volume :=
    MeasureTheory.Integrable.of_integral_ne_zero
      (by
        rw [hTint]; exact one_ne_zero)
  have hKint :
    MeasureTheory.Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => (D₀ + Cc * c₀) * f (WithLp.toLp 2 (c + (x : Fin n → ℝ))))
      volume :=
    MeasureTheory.Integrable.smul (D₀ + Cc * c₀) hTfint
  -- pointwise bound on the norm of the translated integrand
  have hpw :
    ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) •
            (WithLp.toLp 2 (c + (x : Fin n → ℝ)))‖ ≤
        (D₀ + Cc * c₀) * f (WithLp.toLp 2 (c + (x : Fin n → ℝ))) := by
    intro x
    have hsnd : 0 ≤ noiseDens n S hS A 0 x := by
      simp only [noiseDens]
      rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 (WithLp.ofLp 0 - A.mulVec (x : Fin n → ℝ)))]
      positivity
    have hfT : 0 ≤ f (WithLp.toLp 2 (c + (x : Fin n → ℝ))) := hf.1 _
    have hnormT :
      ‖(WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖x‖ + Cc := by
      have hnormEq :
        (WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n)) =
          (WithLp.toLp 2 (x : Fin n → ℝ)) + (WithLp.toLp 2 c : EuclideanSpace ℝ (Fin n)) := by
        rw [WithLp.toLp_add, add_comm]
      rw [hnormEq]
      exact le_trans (norm_add_le _ _) (add_le_add (le_refl _) (le_refl Cc))
    have hsplit1 :
      ‖(noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) •
            (WithLp.toLp 2 (c + (x : Fin n → ℝ)))‖ =
        (noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) *
          ‖(WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsnd hfT)]
    calc
      ‖(noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) •
              (WithLp.toLp 2 (c + (x : Fin n → ℝ)))‖ =
          (noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) *
            ‖(WithLp.toLp 2 (c + (x : Fin n → ℝ)) : EuclideanSpace ℝ (Fin n))‖ :=
        hsplit1
      _ ≤ (noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) * (‖x‖ + Cc) :=
        mul_le_mul_of_nonneg_left hnormT (mul_nonneg hsnd hfT)
      _ =
          (‖x‖ * noiseDens n S hS A 0 x + Cc * noiseDens n S hS A 0 x) *
            f (WithLp.toLp 2 (c + (x : Fin n → ℝ))) :=
        by ring
      _ ≤ (D₀ + Cc * c₀) * f (WithLp.toLp 2 (c + (x : Fin n → ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ hfT
        have h1 : ‖x‖ * noiseDens n S hS A 0 x ≤ D₀ := hD₀ x
        have h2 : Cc * noiseDens n S hS A 0 x ≤ Cc * c₀ :=
          mul_le_mul_of_nonneg_left (hnd0le x) (norm_nonneg _)
        linarith
  calc
    ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ =
        ‖∫ x : EuclideanSpace ℝ (Fin n),
            (noiseDens n S hS A y (WithLp.toLp 2 (c + (x : Fin n → ℝ))) *
                f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) •
              (WithLp.toLp 2 (c + (x : Fin n → ℝ))) ∂volume‖ :=
      congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖)
        (integral_toLp_trans n c
            (fun w : EuclideanSpace ℝ (Fin n) => (noiseDens n S hS A y w * f w) • w) hGm).symm
    _ =
        ‖∫ x : EuclideanSpace ℝ (Fin n),
            (noiseDens n S hS A 0 x * f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) •
              (WithLp.toLp 2 (c + (x : Fin n → ℝ))) ∂volume‖ :=
      by
      refine congrArg (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖) ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show
        (noiseDens n S hS A y (WithLp.toLp 2 (c + (x : Fin n → ℝ))) *
              f (WithLp.toLp 2 (c + (x : Fin n → ℝ)))) •
            (WithLp.toLp 2 (c + (x : Fin n → ℝ))) =
          _
      have hndEq :
        noiseDens n S hS A y (WithLp.toLp 2 (c + (x : Fin n → ℝ))) = noiseDens n S hS A 0 x := by
        simp only [noiseDens]
        rw [Matrix.mulVec_add, hAc, WithLp.ofLp_zero]
        rw [show ((y : Fin n → ℝ) - (y + A.mulVec (x : Fin n → ℝ))) = (0 - A.mulVec (x : Fin n → ℝ))
            from by ring]
      rw [hndEq]
    _ ≤
        ∫ x : EuclideanSpace ℝ (Fin n),
          (D₀ + Cc * c₀) * f (WithLp.toLp 2 (c + (x : Fin n → ℝ))) ∂volume :=
      MeasureTheory.norm_integral_le_of_norm_le hKint (Filter.Eventually.of_forall hpw)
    _ = (D₀ + Cc * c₀) * 1 := by rw [MeasureTheory.integral_const_mul, hTint]
    _ = D₀ + Cc * c₀ := by ring
    _ ≤ D₀ + K * r * c₀ := by
      refine add_le_add_right ?_ _
      exact
        mul_le_mul_of_nonneg_right ((hAYle y).trans (mul_le_mul_of_nonneg_left hy hK0)) hc₀pos.le

/-- Step B.3 of `plan_main_theorem.md`: the marginal density `f_y(y) = ∫ f_n(y − A h) f(h) dh`
is strictly positive for every `y` and every pdf `f`. The integrand is nonnegative
(pointwise positivity of the Gaussian pdf); if the integral vanished, the integrand would be
zero a.e., and since `f_n > 0` everywhere this forces `f = 0` a.e., contradicting
`∫ f = 1`. -/
theorem fy_pos (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (A : Matrix (Fin n) (Fin n) ℝ)
    (_hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < fyPDF n S hS A f y := by
  classical
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  -- the integrand is nonnegative
  have hposintegrand : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ noiseDens n S hS A y h * f h := by
    intro h
    refine mul_nonneg ?_ (hf.1 h)
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le)) (Real.exp_nonneg _)
  -- pointwise strict positivity of `noiseDens`
  have hndpos : ∀ h : EuclideanSpace ℝ (Fin n), 0 < noiseDens n S hS A y h := by
    intro h
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    exact mul_pos (inv_pos.mpr (mul_pos h2pi hSqrtpos)) (Real.exp_pos _)
  -- integrability of the integrand, via the pointwise bound `noiseDens ≤ c₀`
  have hndle : ∀ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h ≤ c₀ := by
    intro h
    simp only [noiseDens]
    exact
      multivariateGaussianPDF_le_const n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))
  have hinteg : MeasureTheory.Integrable (fun h => noiseDens n S hS A y h * f h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDens n S hS A y h * f h) volume := by
      have hndM : AEMeasurable (noiseDens n S hS A y) volume := by
        have hcomp :
          noiseDens n S hS A y =
            (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
              (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
          funext h
          exact noiseDens_eq n S hS A y h
        rw [hcomp]
        exact
          ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
              (by fun_prop :
                Measurable
                  (fun h : EuclideanSpace ℝ (Fin n) =>
                    y +
                      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))).aemeasurable
      exact
        (hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hfint : MeasureTheory.Integrable (fun h => c₀ * f h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hf)
    refine MeasureTheory.Integrable.mono' hfint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_eq_self.mpr (hposintegrand h)]
    exact mul_le_mul_of_nonneg_right (hndle h) (hf.1 h)
  have hnonneg : 0 ≤ fyPDF n S hS A f y := by
    rw [fyPDF]
    exact MeasureTheory.integral_nonneg hposintegrand
  by_contra hcon
  have hle : fyPDF n S hS A f y ≤ 0 := le_of_not_gt hcon
  have hzero : fyPDF n S hS A f y = 0 := le_antisymm hle hnonneg
  have haezero : (fun h => noiseDens n S hS A y h * f h) =ᵐ[volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hposintegrand)
          hinteg).mp
      hzero
  -- therefore `f = 0` a.e., contradicting `∫ f = 1`
  have hfeq : f =ᵐ[volume] 0 := by
    filter_upwards [haezero] with h hval
    rcases mul_eq_zero.mp hval with h0' | h0'
    · exact absurd h0' (ne_of_gt (hndpos h))
    · exact h0'
  have hintf : ∫ x, f x ∂volume = 0 := by
    rw [MeasureTheory.integral_congr_ae hfeq]
    simp
  rw [hf.2] at hintf
  exact one_ne_zero hintf

/-- Continuity of the Gaussian pdf (used by Step B.4 `fy_cont`). -/
public theorem multivariateGaussianPDF_continuous (n : ℕ) (m : Fin n → ℝ)
    (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => multivariateGaussianPDF n m Cov hC x) := by
  simp only [multivariateGaussianPDF]
  fun_prop

/-- Step B.4 of `plan_main_theorem.md`: for a continuous pdf `f` the marginal density
`f_y = ∫ f_n(y − A h) f(h) dh` is continuous in `y`, by dominated convergence in the
parameter (the integrand is dominated by `c₀ · f` and continuous in `y` for each `h`). -/
theorem fy_cont (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (_hfc : Continuous f) : Continuous (fyPDF n S hS A f) := by
  classical
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  -- measurability of the parameter-dependent integrand
  have hFm :
    ∀ y : EuclideanSpace ℝ (Fin n),
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDens n S hS A y h * f h) volume := by
    intro y
    have hndM : AEMeasurable (noiseDens n S hS A y) volume := by
      have hcomp :
        noiseDens n S hS A y =
          (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
            (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
        funext h
        exact noiseDens_eq n S hS A y h
      rw [hcomp]
      exact
        ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
            (by fun_prop :
              Measurable
                (fun h : EuclideanSpace ℝ (Fin n) =>
                  y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))).aemeasurable
    exact
      (hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  -- the domination `‖noiseDens(y,h) · f h‖ ≤ c₀ · f h`
  have hbnd :
    ∀ (y : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n)),
      ‖noiseDens n S hS A y h * f h‖ ≤ c₀ * f h := by
    intro y h
    have hsnd : 0 ≤ noiseDens n S hS A y h := by
      simp only [noiseDens]
      rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le)) (Real.exp_nonneg _)
    have hndle : noiseDens n S hS A y h ≤ c₀ := by
      simp only [noiseDens]
      exact
        multivariateGaussianPDF_le_const n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))
    rw [Real.norm_eq_abs, abs_eq_self.mpr (mul_nonneg hsnd (hf.1 h))]
    exact mul_le_mul_of_nonneg_right hndle (hf.1 h)
  have hbint : MeasureTheory.Integrable (fun h => c₀ * f h) volume :=
    MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hf)
  -- continuity in `y` for every fixed `h`
  have hcont :
    ∀ h : EuclideanSpace ℝ (Fin n), Continuous (fun y => noiseDens n S hS A y h * f h) := by
    intro h
    have hndc : Continuous (fun y => noiseDens n S hS A y h) := by
      have hcomp :
        (fun y : EuclideanSpace ℝ (Fin n) => noiseDens n S hS A y h) =
          (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
            (fun y => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
        funext y
        exact noiseDens_eq n S hS A y h
      rw [hcomp]
      exact
        (multivariateGaussianPDF_continuous n (0 : Fin n → ℝ) S hS).comp
          (by fun_prop :
            Continuous
              (fun y : EuclideanSpace ℝ (Fin n) =>
                y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))
    exact hndc.mul continuous_const
  unfold fyPDF
  refine continuous_iff_continuousAt.mpr fun y => ?_
  refine
    MeasureTheory.continuousAt_of_dominated (x₀ := y) (bound := fun h => c₀ * f h)
      (Filter.Eventually.of_forall hFm)
      (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) hbint
      (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)

/-- Step B.5 of `plan_main_theorem.md`: on every ball `‖y‖ ≤ r` the marginal density `f_y`
admits a positive lower bound `m` (its minimum over the compact ball, by B.3 `fy_pos` and
B.4 `fy_cont`). -/
theorem fy_min_pos (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (hfc : Continuous f) (r : ℝ) (hr : 0 < r) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ r → m ≤ fyPDF n S hS A f y := by
  classical
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    ProperSpace.isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y₀, hy₀mem, hy₀min⟩ :=
    hcomp.exists_isMinOn hne ((fy_cont n S hS A hA f hf hfc).continuousOn)
  have hpos : 0 < fyPDF n S hS A f y₀ := fy_pos n S hS A hA f hf y₀
  refine ⟨fyPDF n S hS A f y₀, hpos, ?_⟩
  intro y hy
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact hy
  exact isMinOn_iff.mp hy₀min y hmem

/-- Step B.6 of `plan_main_theorem.md`: for `K` large enough, the marginal density of the
approximating model admits the uniform lower bound `m / 2` on every ball `‖y‖ ≤ r`, where
`m` is the lower bound of `f_y` (B.5) and the convergence of `f_y^{(K)}` to `f_y` is
`uniform_convergence_fy` at `ε = m / 2`. -/
theorem fyK_lower_bound (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hfhcont : Continuous fh) (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhKpdf : ∀ K, IsPdf (fhK K)) (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)
    (r : ℝ) (hr : 0 < r) :
    ∃ M₁ : ℝ,
      0 < M₁ ∧
        ∃ N₁ : ℕ,
          ∀ K ≥ N₁, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ r → M₁ ≤ fyPDF n S hS A (fhK K) y := by
  classical
  obtain ⟨m, hm, hmin⟩ := fy_min_pos n S hS A hA fh hfhpdf hfhcont r hr
  obtain ⟨N₁, hN₁⟩ :=
    uniform_convergence_fy n S hS A hA fh (integrable_of_isPdf hfhpdf) fhK
      (fun K => integrable_of_isPdf (hfhKpdf K)) hconv (m / 2) (by linarith)
  refine ⟨m / 2, by linarith, N₁, fun K hK y hy => ?_⟩
  have hΔ := hN₁ K hK y
  have h2 :
    fyPDF n S hS A fh y - |fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y| ≤
      fyPDF n S hS A (fhK K) y := by
    have hw :
      fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y ≤
        |fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y| :=
      le_abs_self _
    linarith
  have h3 : m - m / 2 ≤ fyPDF n S hS A fh y - |fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y| := by
    have h4 : m ≤ fyPDF n S hS A fh y := hmin y hy
    linarith
  linarith

/-- Step B.2 of `plan_main_theorem.md` (generalization of `norm_mul_noiseDens_zero_le`):
for every `y` the function `h ↦ ‖h‖ · f_n(y − A h)` is bounded by a positive constant
(depending on `y` through `exp(κ‖y‖²)`). -/
theorem norm_mul_noiseDens_le (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ≤ C := by
  classical
  obtain ⟨κ, c, cS, _, hc, hcS, hdecay⟩ := noiseDens_decay n S hS A hA
  have hfac : 0 ≤ Real.exp (κ * ‖y‖ ^ 2) := Real.exp_nonneg _
  refine
    ⟨cS * Real.exp (κ * ‖y‖ ^ 2) * max 1 c⁻¹,
      mul_pos (mul_pos hcS (Real.exp_pos _)) (by positivity), ?_⟩
  intro h
  have hnorm0 : (0 : ℝ) ≤ ‖h‖ := norm_nonneg _
  rcases le_or_gt ‖h‖ 1 with h1 | h1
  · -- small case: `‖h‖ ≤ 1`
    have hexpNonNeg : 0 ≤ c * ‖h‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have he1 : Real.exp (-(c * ‖h‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hprod : ‖h‖ * Real.exp (-(c * ‖h‖ ^ 2)) ≤ 1 :=
      (mul_le_mul h1 he1 (Real.exp_nonneg _) zero_le_one).trans (by norm_num)
    calc
      ‖h‖ * noiseDens n S hS A y h ≤
          ‖h‖ * (cS * Real.exp (κ * ‖y‖ ^ 2) * Real.exp (-(c * ‖h‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hdecay y h) hnorm0
      _ = cS * Real.exp (κ * ‖y‖ ^ 2) * (‖h‖ * Real.exp (-(c * ‖h‖ ^ 2))) := by ring
      _ ≤ cS * Real.exp (κ * ‖y‖ ^ 2) * max 1 c⁻¹ :=
        mul_le_mul_of_nonneg_left (hprod.trans (le_max_left (1 : ℝ) c⁻¹)) (mul_nonneg hcS.le hfac)
  · -- large case: `‖h‖ ≥ 1`
    have hpos : 0 < c * ‖h‖ := mul_pos hc (zero_lt_one.trans h1)
    have hne : ‖h‖ ≠ 0 := ne_of_gt (zero_lt_one.trans h1)
    have h1le : (1 : ℝ) ≤ ‖h‖ := h1.le
    have hge : c * ‖h‖ ≤ c * ‖h‖ ^ 2 := by
      calc
        c * ‖h‖ = (c * ‖h‖) * 1 := by ring
        _ ≤ (c * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_left h1le (mul_nonneg hc.le hnorm0)
        _ = c * ‖h‖ ^ 2 := by ring
    have hexple : c * ‖h‖ ≤ Real.exp (c * ‖h‖ ^ 2) := by
      have ha := Real.add_one_le_exp (c * ‖h‖)
      have hb := Real.exp_monotone hge
      linarith
    have hle : Real.exp (-(c * ‖h‖ ^ 2)) ≤ (c * ‖h‖)⁻¹ := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hexple
    calc
      ‖h‖ * noiseDens n S hS A y h ≤
          ‖h‖ * (cS * Real.exp (κ * ‖y‖ ^ 2) * Real.exp (-(c * ‖h‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hdecay y h) hnorm0
      _ = cS * Real.exp (κ * ‖y‖ ^ 2) * (‖h‖ * Real.exp (-(c * ‖h‖ ^ 2))) := by ring
      _ ≤ cS * Real.exp (κ * ‖y‖ ^ 2) * (‖h‖ * (c * ‖h‖)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hnorm0) (mul_nonneg hcS.le hfac)
      _ = cS * Real.exp (κ * ‖y‖ ^ 2) * c⁻¹ := by rw [_root_.mul_inv_rev, mul_inv_cancel_left₀ hne]
      _ ≤ cS * Real.exp (κ * ‖y‖ ^ 2) * max 1 c⁻¹ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hcS.le hfac)

/-- Step B.2 of `plan_main_theorem.md` (last part): the `cme` integrand
`fun h => ((noiseDens n S hS A y h * f h) / f_y(y)) • h` is Bochner integrable for every
pdf `f` and every `y` (domination by `(C(y) / f_y(y)) • f`, using B.3 `fy_pos` and the
per-`y` bound `norm_mul_noiseDens_le`). -/
theorem cme_integrable (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Integrable
      (fun h : EuclideanSpace ℝ (Fin n) =>
        ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h)
      volume := by
  classical
  obtain ⟨C, _, hC⟩ := norm_mul_noiseDens_le n S hS A hA y
  have hfypos : 0 < fyPDF n S hS A f y := fy_pos n S hS A hA f hf y
  -- measurability of the integrand
  have hM :
    MeasureTheory.AEStronglyMeasurable
      (fun h => ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h) volume := by
    have hndM : AEMeasurable (noiseDens n S hS A y) volume := by
      have hcomp :
        noiseDens n S hS A y =
          (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
            (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
        funext h
        exact noiseDens_eq n S hS A y h
      rw [hcomp]
      exact
        ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
            (by fun_prop :
              Measurable
                (fun h : EuclideanSpace ℝ (Fin n) =>
                  y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))).aemeasurable
    have hprod : AEMeasurable (fun h => noiseDens n S hS A y h * f h) volume :=
      hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)
    have hsM :
      AEMeasurable (fun h => (noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) volume := by
      have h1 :
        AEMeasurable (fun h => (1 / fyPDF n S hS A f y) * (noiseDens n S hS A y h * f h)) volume :=
        hprod.const_mul (1 / fyPDF n S hS A f y)
      have h2 :
        (fun h => (noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) = fun h =>
          (1 / fyPDF n S hS A f y) * (noiseDens n S hS A y h * f h) := by
        funext h
        ring
      rw [h2]
      exact h1
    exact (hsM.smul (measurable_id.aemeasurable)).aestronglyMeasurable
  -- domination by `(C / f_y) • f`
  have hgint : MeasureTheory.Integrable (fun h => (C / fyPDF n S hS A f y) * f h) volume :=
    MeasureTheory.Integrable.smul (C / fyPDF n S hS A f y) (integrable_of_isPdf hf)
  refine MeasureTheory.Integrable.mono' hgint hM (Filter.Eventually.of_forall fun h => ?_)
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  have hsnd : 0 ≤ noiseDens n S hS A y h := by
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le)) (Real.exp_nonneg _)
  rw [norm_smul, Real.norm_eq_abs,
    abs_eq_self.mpr (div_nonneg (mul_nonneg hsnd (hf.1 h)) hfypos.le)]
  have h1 :
    (noiseDens n S hS A y h * f h) / fyPDF n S hS A f y * ‖h‖ =
      (‖h‖ * noiseDens n S hS A y h) * (f h / fyPDF n S hS A f y) := by
    ring
  rw [h1]
  have h2 : (C / fyPDF n S hS A f y) * f h = C * (f h / fyPDF n S hS A f y) := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (hC h) (div_nonneg (hf.1 h) hfypos.le)

/-- Step B.2 auxiliary: the posterior-moment integrand `fun h => (f_n(y − A h) f(h)) • h`
is Bochner integrable (domination by `C(y) · f`, using `norm_mul_noiseDens_le`). -/
theorem posterior_integrable (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Integrable (fun h => (noiseDens n S hS A y h * f h) • h) volume := by
  classical
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  obtain ⟨C, _, hC⟩ := norm_mul_noiseDens_le n S hS A hA y
  have hndM : AEMeasurable (noiseDens n S hS A y) volume := by
    have hcomp :
      noiseDens n S hS A y =
        (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
          (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
      funext h
      exact noiseDens_eq n S hS A y h
    rw [hcomp]
    exact
      ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
          (by fun_prop :
            Measurable
              (fun h : EuclideanSpace ℝ (Fin n) =>
                y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))).aemeasurable
  have hprodM : MeasureTheory.AEStronglyMeasurable (fun h => noiseDens n S hS A y h * f h) volume :=
    (hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hvecM :
    MeasureTheory.AEStronglyMeasurable (fun h => (noiseDens n S hS A y h * f h) • h) volume :=
    hprodM.smul aestronglyMeasurable_id
  have hgint : MeasureTheory.Integrable (fun h => C * f h) volume :=
    MeasureTheory.Integrable.smul C (integrable_of_isPdf hf)
  refine MeasureTheory.Integrable.mono' hgint hvecM (Filter.Eventually.of_forall fun h => ?_)
  have hsnd : 0 ≤ noiseDens n S hS A y h := by
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le)) (Real.exp_nonneg _)
  calc
    ‖(noiseDens n S hS A y h * f h) • h‖ = ‖noiseDens n S hS A y h * f h‖ * ‖h‖ := by rw [norm_smul]
    _ = noiseDens n S hS A y h * f h * ‖h‖ := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_self.mpr hsnd,
        abs_eq_self.mpr (hf.1 h)]
    _ = (‖h‖ * noiseDens n S hS A y h) * f h := by ring
    _ ≤ C * f h := mul_le_mul_of_nonneg_right (hC h) (hf.1 h)

/-- Step B.2 auxiliary: the integrand `fun h => (f_n(y − A h) (fK − f)(h)) • h` is Bochner
integrable (domination by `C(y) · (fK + f)`, using `norm_mul_noiseDens_le` and the triangle
bound `|fK − f| ≤ fK + f` for nonnegative pdfs). -/
theorem posterior_diff_integrable (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK)
    (y : EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.Integrable (fun h => (noiseDens n S hS A y h * (fK h - f h)) • h) volume := by
  classical
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  obtain ⟨C, _, hC⟩ := norm_mul_noiseDens_le n S hS A hA y
  have hndM : AEMeasurable (noiseDens n S hS A y) volume := by
    have hcomp :
      noiseDens n S hS A y =
        (fun x => multivariateGaussianPDF n (0 : Fin n → ℝ) S hS x) ∘
          (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h) := by
      funext h
      exact noiseDens_eq n S hS A y h
    rw [hcomp]
    exact
      ((measurable_multivariateGaussianPDF n (0 : Fin n → ℝ) S hS).comp
          (by fun_prop :
            Measurable
              (fun h : EuclideanSpace ℝ (Fin n) =>
                y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) ((-1 : ℝ) • A)) h))).aemeasurable
  have hdiffM : AEMeasurable (fun h => noiseDens n S hS A y h * (fK h - f h)) volume := by
    have h1 :
      (fun h => noiseDens n S hS A y h * (fK h - f h)) =
        (fun h => noiseDens n S hS A y h * fK h) - (fun h => noiseDens n S hS A y h * f h) := by
      funext h
      rw [Pi.sub_apply, mul_sub]
    rw [h1]
    exact
      (hndM.mul ((integrable_of_isPdf hfK).aestronglyMeasurable.aemeasurable)).sub
        (hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable))
  have hvecM :
    MeasureTheory.AEStronglyMeasurable (fun h => (noiseDens n S hS A y h * (fK h - f h)) • h)
      volume :=
    (hdiffM.smul (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint : MeasureTheory.Integrable (fun h => C * (fK h + f h)) volume :=
    (MeasureTheory.Integrable.smul C ((integrable_of_isPdf hfK).add (integrable_of_isPdf hf))).congr
      (Filter.Eventually.of_forall fun h => by simp)
  refine MeasureTheory.Integrable.mono' hgint hvecM (Filter.Eventually.of_forall fun h => ?_)
  have hsnd : 0 ≤ noiseDens n S hS A y h := by
    simp only [noiseDens]
    rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
        (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le)) (Real.exp_nonneg _)
  have hFK : (0 : ℝ) ≤ fK h := hfK.1 h
  have hF : (0 : ℝ) ≤ f h := hf.1 h
  have hsub : |fK h - f h| ≤ fK h + f h := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  calc
    ‖(noiseDens n S hS A y h * (fK h - f h)) • h‖ = ‖noiseDens n S hS A y h * (fK h - f h)‖ * ‖h‖ :=
      by rw [norm_smul]
    _ = noiseDens n S hS A y h * |fK h - f h| * ‖h‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_eq_self.mpr hsnd, Real.norm_eq_abs]
    _ ≤ noiseDens n S hS A y h * (fK h + f h) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hsnd) (norm_nonneg _)
    _ = (‖h‖ * noiseDens n S hS A y h) * (fK h + f h) := by ring
    _ ≤ C * (fK h + f h) := mul_le_mul_of_nonneg_right (hC h) (add_nonneg (hfK.1 h) (hf.1 h))

/-- Step C.1 of `plan_main_theorem.md`: the two-term decomposition of the `cme` difference:
for pdfs `f`, `fK` and `f_y^{(K)}(y) ≠ 0 ≠ f_y(y)`,

`cme(fK) − cme(f) = (1/f_y^{(K)}(y)) • ∫ h, (f_n(y−Ah) (fK − f)(h)) • h`
`  + ((f_y(y) − f_y^{(K)}(y))/(f_y^{(K)}(y) f_y(y))) • ∫ h, (f_n(y−Ah) f(h)) • h`. -/
theorem cme_decomp (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK)
    (y : EuclideanSpace ℝ (Fin n)) (hfyK : fyPDF n S hS A fK y ≠ 0) (hfy : fyPDF n S hS A f y ≠ 0) :
    cme n S hS A fK y - cme n S hS A f y =
      (1 / fyPDF n S hS A fK y) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * (fK h - f h)) • h ∂volume +
        ((fyPDF n S hS A f y - fyPDF n S hS A fK y) / (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume := by
  classical
  obtain ⟨C, _, hC⟩ := norm_mul_noiseDens_le n S hS A hA y
  -- integrability of the two `cme` integrands
  have hI1 :
    MeasureTheory.Integrable (fun h => ((noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y) • h)
      volume :=
    cme_integrable n S hS A hA fK hfK y
  have hI2 :
    MeasureTheory.Integrable (fun h => ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h)
      volume :=
    cme_integrable n S hS A hA f hf y
  -- integrability of the two summand integrands
  have hIa := posterior_diff_integrable n S hS A hA f hf fK hfK y
  have hIb := posterior_integrable n S hS A hA f hf y
  -- the difference-of-integrals identity (`MeasureTheory.integral_sub`)
  have hstep1 :
    ∫ h : EuclideanSpace ℝ (Fin n),
        (((noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y) • h -
          ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h) ∂volume =
      ∫ h : EuclideanSpace ℝ (Fin n),
          ((noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y) • h ∂volume -
        ∫ h : EuclideanSpace ℝ (Fin n),
          ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h ∂volume :=
    MeasureTheory.integral_sub hI1 hI2
  calc
    cme n S hS A fK y - cme n S hS A f y =
        ∫ h : EuclideanSpace ℝ (Fin n),
            ((noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y) • h ∂volume -
          ∫ h : EuclideanSpace ℝ (Fin n),
            ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h ∂volume :=
      by
      unfold cme
      rfl
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          (((noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y) • h -
            ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h) ∂volume :=
      hstep1.symm
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          ((1 / fyPDF n S hS A fK y) • ((noiseDens n S hS A y h * (fK h - f h)) • h) +
            ((fyPDF n S hS A f y - fyPDF n S hS A fK y) /
                (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
              ((noiseDens n S hS A y h * f h) • h)) ∂volume :=
      by
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      show
        ((noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y) • h -
            ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h =
          (1 / fyPDF n S hS A fK y) • ((noiseDens n S hS A y h * (fK h - f h)) • h) +
            ((fyPDF n S hS A f y - fyPDF n S hS A fK y) /
                (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
              ((noiseDens n S hS A y h * f h) • h)
      have hscal :
        (noiseDens n S hS A y h * fK h) / fyPDF n S hS A fK y -
            (noiseDens n S hS A y h * f h) / fyPDF n S hS A f y =
          (1 / fyPDF n S hS A fK y) * (noiseDens n S hS A y h * (fK h - f h)) +
            ((fyPDF n S hS A f y - fyPDF n S hS A fK y) /
                (fyPDF n S hS A fK y * fyPDF n S hS A f y)) *
              (noiseDens n S hS A y h * f h) := by
        field_simp
        ring
      rw [← sub_smul, hscal, add_smul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
    _ =
        (1 / fyPDF n S hS A fK y) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * (fK h - f h)) • h ∂volume +
          ((fyPDF n S hS A f y - fyPDF n S hS A fK y) /
              (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume :=
      by
      have hIa' :
        MeasureTheory.Integrable
          (fun h => (1 / fyPDF n S hS A fK y) • ((noiseDens n S hS A y h * (fK h - f h)) • h))
          volume :=
        (MeasureTheory.Integrable.smul (1 / fyPDF n S hS A fK y) hIa).congr
          (Filter.Eventually.of_forall fun h => by simp)
      have hIb' :
        MeasureTheory.Integrable
          (fun h =>
            ((fyPDF n S hS A f y - fyPDF n S hS A fK y) /
                (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
              ((noiseDens n S hS A y h * f h) • h))
          volume :=
        (MeasureTheory.Integrable.smul
              ((fyPDF n S hS A f y - fyPDF n S hS A fK y) /
                (fyPDF n S hS A fK y * fyPDF n S hS A f y))
              hIb).congr
          (Filter.Eventually.of_forall fun h => by simp)
      rw [integral_add hIa' hIb', integral_smul _ _, integral_smul _ _]

/-- Step C.2 of `plan_main_theorem.md` (first rate): if `f_y^{(K)}(y) ≠ 0` and the sup-norm
bound `|f_h^{(K)} − f_h| ≤ ε` holds everywhere, then the first summand of `cme_decomp` is
bounded by `(1/f_y^{(K)}(y)) · ε · ∫ ‖h‖ f_n(y − A h) dh` (the last factor is bounded
uniformly on balls by Step A.1 `noiseDens_moment_uniform`). -/
theorem cme_rate_T1 (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK)
    (y : EuclideanSpace ℝ (Fin n)) (_hfyK : fyPDF n S hS A fK y ≠ 0) (ε : ℝ) (_hε : 0 < ε)
    (hδ : ∀ x, |fK x - f x| ≤ ε) :
    ‖(1 / fyPDF n S hS A fK y) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * (fK h - f h)) • h ∂volume‖ ≤
      (1 / fyPDF n S hS A fK y) * ε *
        ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume := by
  classical
  have hIa := posterior_diff_integrable n S hS A hA f hf fK hfK y
  have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  have hfyKpos : 0 < fyPDF n S hS A fK y := fy_pos n S hS A hA fK hfK y
  have hscal : 0 ≤ 1 / fyPDF n S hS A fK y := le_of_lt (div_pos one_pos hfyKpos)
  have hint : MeasureTheory.Integrable (fun h => ε * (‖h‖ * noiseDens n S hS A y h)) volume := by
    have h2 : MeasureTheory.Integrable (fun h => ‖h‖ * noiseDens n S hS A y h) volume := by
      simpa only [noiseDens] using integral_gaussian_bounded n S hS A hA y
    exact (MeasureTheory.Integrable.smul ε h2).congr (Filter.Eventually.of_forall fun h => by simp)
  have hpt :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ‖(noiseDens n S hS A y h * (fK h - f h)) • h‖ ≤ ε * (‖h‖ * noiseDens n S hS A y h) := by
    intro h
    have hsnd : 0 ≤ noiseDens n S hS A y h := by
      simp only [noiseDens]
      rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
          (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le)) (Real.exp_nonneg _)
    calc
      ‖(noiseDens n S hS A y h * (fK h - f h)) • h‖ =
          ‖noiseDens n S hS A y h * (fK h - f h)‖ * ‖h‖ :=
        by rw [norm_smul]
      _ = noiseDens n S hS A y h * |fK h - f h| * ‖h‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_eq_self.mpr hsnd, Real.norm_eq_abs]
      _ ≤ noiseDens n S hS A y h * ε * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hδ h) hsnd) (norm_nonneg _)
      _ = ε * (‖h‖ * noiseDens n S hS A y h) := by ring
  calc
    ‖(1 / fyPDF n S hS A fK y) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * (fK h - f h)) • h ∂volume‖ =
        (1 / fyPDF n S hS A fK y) *
          ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * (fK h - f h)) • h ∂volume‖ :=
      by rw [norm_smul, Real.norm_eq_abs, abs_eq_self.mpr hscal]
    _ ≤
        (1 / fyPDF n S hS A fK y) *
          ∫ h : EuclideanSpace ℝ (Fin n), ‖(noiseDens n S hS A y h * (fK h - f h)) • h‖ ∂volume :=
      mul_le_mul_of_nonneg_left
        (norm_integral_le_integral_norm (fun h => (noiseDens n S hS A y h * (fK h - f h)) • h))
        hscal
    _ ≤
        (1 / fyPDF n S hS A fK y) *
          (ε * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume) :=
      by
      refine mul_le_mul_of_nonneg_left ?_ hscal
      refine
        le_trans
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => norm_nonneg _) hint
            (Filter.Eventually.of_forall hpt))
          ?_
      rw [integral_const_mul]
    _ =
        (1 / fyPDF n S hS A fK y) * ε *
          ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume :=
      by ring

/-- Step C.2 of `plan_main_theorem.md` (second rate): if `f_y^{(K)}(y) ≠ 0` and
`|f_y(y) − f_y^{(K)}(y)| ≤ ε` then the second summand of `cme_decomp` is bounded by
`(ε/(f_y^{(K)}(y) f_y(y))) · ‖J(y)‖` (Step D bounds `‖J(y)‖` via
`posterior_moment_bound`). -/
theorem cme_rate_T2 (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : IsPdf f) (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK)
    (y : EuclideanSpace ℝ (Fin n)) (_hfyK : fyPDF n S hS A fK y ≠ 0) (ε : ℝ)
    (hδ : |fyPDF n S hS A f y - fyPDF n S hS A fK y| ≤ ε) :
    ‖((fyPDF n S hS A f y - fyPDF n S hS A fK y) / (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ ≤
      (ε / (fyPDF n S hS A fK y * fyPDF n S hS A f y)) *
        ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ := by
  classical
  have hfyKpos : 0 < fyPDF n S hS A fK y := fy_pos n S hS A hA fK hfK y
  have hfypos : 0 < fyPDF n S hS A f y := fy_pos n S hS A hA f hf y
  have hpos : 0 < fyPDF n S hS A fK y * fyPDF n S hS A f y := mul_pos hfyKpos hfypos
  calc
    ‖((fyPDF n S hS A f y - fyPDF n S hS A fK y) / (fyPDF n S hS A fK y * fyPDF n S hS A f y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ =
        |fyPDF n S hS A f y - fyPDF n S hS A fK y| / (fyPDF n S hS A fK y * fyPDF n S hS A f y) *
          ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ :=
      by rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    _ ≤
        ε / (fyPDF n S hS A fK y * fyPDF n S hS A f y) *
          ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * f h) • h ∂volume‖ :=
      by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ hpos, div_mul_cancel₀ _ hpos.ne']
      exact hδ

/-
Take a look at `cme_uniform_balls_eps` for the eps-delta formulation of locally uniform convergence.
-/
public theorem cme_uniform_balls_inv
    -- Let n be a natural number.
    (n : ℕ)
    -- Let S be an n-by-n matrix.
    (S : Matrix (Fin n) (Fin n) ℝ)
    -- Let S be positive definite. (S is the noise covariance matrix.)
    (hS : S.PosDef)
    -- Let A be an n-by-n matrix.
    (A : Matrix (Fin n) (Fin n) ℝ)
    -- Let A be invertible.
    (hA : IsUnit A.det)
    -- Let fh be a function from R^n to R.
    (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let fh be a PDF.
    (hfhpdf : IsPdf fh)
    -- Let fh be continuous.
    (hfhcont : Continuous fh)
    -- For every K, let fhK be a function from R^n to R.
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    -- For every K, let fhK be a PDF.
    (hfhKpdf : ∀ K, IsPdf (fhK K))
    -- For every K, let fhK be continuous.
    (_hfhKcont : ∀ K, Continuous (fhK K))
    -- Let fhK converge uniformly to fh.
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε) :
    -- Then we have locally uniform convergence:
    -- For every radius r > 0,
    ∀ r : ℝ,
      0 < r →
        Tendsto
          (fun K =>
            -- the supremum over the closed ball around 0 with radius r
            ⨆ y ∈ Metric.closedBall 0 r,
              -- of the norm of the CME difference
              ENNReal.ofReal ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖)
          -- tends to 0 as K → ∞.
          atTop (nhds 0) := by
  classical
  intro r hr
  -- the constants from Steps A/B
  obtain ⟨m, hm, hmin⟩ := fy_min_pos n S hS A hA fh hfhpdf hfhcont r hr
  obtain ⟨M₁, hM₁pos, N₁, hM₁⟩ :=
    fyK_lower_bound n S hS A hA fh hfhpdf hfhcont fhK hfhKpdf hconv r hr
  obtain ⟨C, hC⟩ := noiseDens_moment_uniform n S hS A hA r hr
  obtain ⟨D, hD⟩ := posterior_moment_bound n S hS A hA fh hfhpdf r hr
  -- the positive envelopes `C'`, `D'`
  have hC'pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD'pos : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCle :
    ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ≤ r → (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume) ≤ max C 1 :=
    fun y hy => le_trans (hC y hy) (le_max_left _ _)
  have hDle :
    ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ≤ r →
        ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * fh h) • h ∂volume‖ ≤ max D 1 :=
    fun y hy => le_trans (hD y hy) (le_max_left _ _)
  -- reduce the limit to the `Iio`-basis of `nhds 0` in `ℝ≥0∞`
  show
    Tendsto
      (fun K =>
        ⨆ y ∈ Metric.closedBall 0 r, ENNReal.ofReal ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖)
      atTop (𝓝 (⊥ : ℝ≥0∞))
  rw [nhds_bot_basis.tendsto_right_iff]
  -- the uniform machinery: for each `ε > 0`, eventually the sup is at most `ofReal ε`
  have hmach :
    ∀ ε > 0,
      ∀ᶠ K in atTop,
        ⨆ y ∈ Metric.closedBall 0 r, ENNReal.ofReal ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤
          ENNReal.ofReal ε := by
    intro ε hε
    have h2pi : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) := by positivity
    have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
    obtain ⟨K₀₁, hK₀₁⟩ :=
      hconv (M₁ * ε / (2 * max C 1)) (div_pos (mul_pos hM₁pos hε) (by positivity))
    obtain ⟨K₀₂, hK₀₂⟩ :=
      uniform_convergence_fy n S hS A hA fh (integrable_of_isPdf hfhpdf) fhK
        (fun K => integrable_of_isPdf (hfhKpdf K)) hconv (M₁ * m * ε / (2 * max D 1))
        (div_pos (mul_pos (mul_pos hM₁pos hm) hε) (by positivity))
    filter_upwards [Filter.eventually_ge_atTop (max (max K₀₁ K₀₂) N₁)] with K hK
    have hK₁ : K ≥ K₀₁ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
    have hK₂ : K ≥ K₀₂ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
    have hN₁ : K ≥ N₁ := le_trans (le_max_right _ _) hK
    refine iSup₂_le fun y hy => ?_
    have hy' : ‖y‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy
      exact hy
    have hfyKpos : 0 < fyPDF n S hS A (fhK K) y := lt_of_lt_of_le hM₁pos (hM₁ K hN₁ y hy')
    have hfypos : 0 < fyPDF n S hS A fh y := lt_of_lt_of_le hm (hmin y hy')
    have hfyKne : fyPDF n S hS A (fhK K) y ≠ 0 := ne_of_gt hfyKpos
    have hfyne : fyPDF n S hS A fh y ≠ 0 := ne_of_gt hfypos
    -- the two accuracy thresholds
    set δ₁ : ℝ := M₁ * ε / (2 * max C 1) with hδ₁def
    set δ₂ : ℝ := M₁ * m * ε / (2 * max D 1) with hδ₂def
    have hδ₁pos : 0 < δ₁ := div_pos (mul_pos hM₁pos hε) (by positivity)
    have hδ₂pos : 0 < δ₂ := div_pos (mul_pos (mul_pos hM₁pos hm) hε) (by positivity)
    have hconv1 := hK₀₁ K hK₁
    have hconv2 := hK₀₂ K hK₂
    -- the `T₁` rate
    have hT1 :
      ‖(1 / fyPDF n S hS A (fhK K) y) •
            ∫ h : EuclideanSpace ℝ (Fin n),
              (noiseDens n S hS A y h * ((fhK K) h - fh h)) • h ∂volume‖ ≤
        (1 / M₁) * δ₁ * max C 1 := by
      refine
        le_trans
          (cme_rate_T1 n S hS A hA fh hfhpdf (fhK K) (hfhKpdf K) y hfyKne δ₁ hδ₁pos
            (fun x => by
              rw [abs_sub_comm]
              exact le_of_lt (hconv1 x)))
          ?_
      have hfac2 : 0 ≤ (1 / M₁) * δ₁ := mul_nonneg (le_of_lt (div_pos one_pos hM₁pos)) hδ₁pos.le
      calc
        (1 / fyPDF n S hS A (fhK K) y) * δ₁ *
              (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume) ≤
            (1 / M₁) * δ₁ *
              (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * noiseDens n S hS A y h ∂volume) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_left zero_lt_one hfyKpos hM₁pos).mpr (hM₁ K hN₁ y hy'))
              hδ₁pos.le)
            (MeasureTheory.integral_nonneg fun h =>
              mul_nonneg (norm_nonneg _)
                (by
                  simp only [noiseDens]
                  rw [multivariateGaussianPDF_eq n (0 : Fin n → ℝ) S hS
                      (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))]
                  exact
                    mul_nonneg (inv_nonneg.mpr (mul_nonneg h2pi.le hSqrtpos.le))
                      (Real.exp_nonneg _)))
        _ ≤ (1 / M₁) * δ₁ * max C 1 := mul_le_mul_of_nonneg_left (hCle y hy') hfac2
    -- the `T₂` rate
    have hT2 :
      ‖((fyPDF n S hS A fh y - fyPDF n S hS A (fhK K) y) /
              (fyPDF n S hS A (fhK K) y * fyPDF n S hS A fh y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * fh h) • h ∂volume‖ ≤
        (δ₂ / (M₁ * m)) * max D 1 := by
      refine
        le_trans
          (cme_rate_T2 n S hS A hA fh hfhpdf (fhK K) (hfhKpdf K) y hfyKne δ₂ (le_of_lt (hconv2 y)))
          ?_
      have hBle : M₁ * m ≤ fyPDF n S hS A (fhK K) y * fyPDF n S hS A fh y :=
        mul_le_mul (hM₁ K hN₁ y hy') (hmin y hy') hm.le hfyKpos.le
      have hBpos : 0 < fyPDF n S hS A (fhK K) y * fyPDF n S hS A fh y := mul_pos hfyKpos hfypos
      calc
        (δ₂ / (fyPDF n S hS A (fhK K) y * fyPDF n S hS A fh y)) *
              ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * fh h) • h ∂volume‖ ≤
            (δ₂ / (M₁ * m)) *
              ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDens n S hS A y h * fh h) • h ∂volume‖ :=
          mul_le_mul_of_nonneg_right
            ((div_le_div_iff_of_pos_left hδ₂pos (mul_pos hfyKpos hfypos) (mul_pos hM₁pos hm)).mpr
              hBle)
            (norm_nonneg _)
        _ ≤ (δ₂ / (M₁ * m)) * max D 1 :=
          mul_le_mul_of_nonneg_left (hDle y hy')
            (div_nonneg hδ₂pos.le (le_of_lt (mul_pos hM₁pos hm)))
    -- the field algebra of the thresholds
    have hval1 : (1 / M₁) * δ₁ * max C 1 = ε / 2 := by
      rw [hδ₁def]; field_simp
    have hval2 : (δ₂ / (M₁ * m)) * max D 1 = ε / 2 := by
      rw [hδ₂def]; field_simp
    -- the decomposition and the final bound
    have hdec := cme_decomp n S hS A hA fh hfhpdf (fhK K) (hfhKpdf K) y hfyKne hfyne
    have hnormle : ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤ ε := by
      rw [norm_sub_rev, hdec]
      exact le_trans (norm_add_le _ _) (by linarith [hT1, hT2, hval1, hval2])
    exact ENNReal.ofReal_le_ofReal hnormle
  -- conclude via the `Iio`-basis of `nhds 0`
  intro a ha
  by_cases htop : a = ⊤
  · subst htop
    refine
      Filter.Eventually.mono (hmach 1 one_pos) fun K hK =>
        Set.mem_Iio.2 (lt_of_le_of_lt hK ENNReal.ofReal_lt_top)
  · have hε : 0 < a.toReal := ENNReal.toReal_pos (ne_of_gt ha) htop
    refine
      Filter.Eventually.mono (hmach (a.toReal / 2) (div_pos hε two_pos)) fun K hK =>
        Set.mem_Iio.2
          (lt_of_le_of_lt hK
            ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr (div_lt_self hε one_lt_two)))

/-- Pointwise convergence of the conditional mean estimates (appendix_1.tex, Eq.
(pointwise_convergence) of `thm:main_result`): an immediate consequence of
`main_theorem`, since every point lies in some sufficiently large ball. -/
theorem cme_pointwise_convergence (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hfhcont : Continuous fh) (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhKpdf : ∀ K, IsPdf (fhK K)) (hfhKcont : ∀ K, Continuous (fhK K))
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun K => ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖) atTop (nhds 0) := by
  have hr : 0 < ‖y‖ + 1 := by linarith [norm_nonneg y]
  have hmem : y ∈ Metric.closedBall 0 (‖y‖ + 1) :=
    Metric.mem_closedBall'.2
      (by
        rw [dist_eq_norm, zero_sub, norm_neg]
        linarith [norm_nonneg y])
  have hsup :=
    cme_uniform_balls_inv n S hS A hA fh hfhpdf hfhcont fhK hfhKpdf hfhKcont hconv (‖y‖ + 1) hr
  have h0 :
    Tendsto (fun K => ENNReal.ofReal ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds hsup
      (fun _ => zero_le) (fun K => le_iSup₂_of_le y hmem (le_refl _))
  have h1 :
    Tendsto (fun K => ENNReal.toReal (ENNReal.ofReal ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖))
      atTop (nhds 0) :=
    (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) (by simp)).tendsto.comp h0
  exact Tendsto.congr' (Filter.Eventually.of_forall fun K => by simp) h1

/-! ## Epsilon–delta form and compact-set generalization of `main_theorem` -/

/-- Bridge between the `ℝ≥0∞`-supremum limit form of uniform convergence and the ε-δ form:
if the suprema of `ofReal ‖g K y‖` over `s` tend to `0`, then for every `ε > 0` there is a
threshold beyond which `‖g K y‖ ≤ ε` holds for all `y ∈ s` simultaneously. -/
theorem tendsto_iSup_norm_eps {E : Type*} {F : Type*} [NormedAddCommGroup F] {s : Set E}
    (g : ℕ → E → F) (h : Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (nhds 0)) (ε : ℝ)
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

/-- Epsilon–delta restatement of `main_theorem`: uniform convergence of the conditional
mean estimates on the closed ball `B_r`, in the familiar form

`∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, ∀ y ∈ B_r, ‖ĥ^{(K)}(y) − ĥ(y)‖ ≤ ε`. -/
theorem cme_uniform_balls_eps (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hfhcont : Continuous fh) (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhKpdf : ∀ K, IsPdf (fhK K)) (hfhKcont : ∀ K, Continuous (fhK K))
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε) (r : ℝ) (hr : 0 < r) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ K₀ : ℕ,
      ∀ K ≥ K₀, ∀ y ∈ Metric.closedBall 0 r, ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤ ε :=
  tendsto_iSup_norm_eps (fun K y => cme n S hS A fh y - cme n S hS A (fhK K) y)
    (cme_uniform_balls_inv n S hS A hA fh hfhpdf hfhcont fhK hfhKpdf hfhKcont hconv r hr) ε hε

/-- Generalization of `main_theorem` from closed balls to arbitrary compact sets: the
conditional mean estimates converge uniformly on every compact subset of `ℝ^N`
(compact convergence). A compact set is contained in some closed ball, so this follows
from `main_theorem` by monotonicity of the supremum. -/
theorem cme_uniform_compact (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hfhcont : Continuous fh) (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhKpdf : ∀ K, IsPdf (fhK K)) (hfhKcont : ∀ K, Continuous (fhK K))
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsCompact s) :
    Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖) atTop
      (nhds 0) := by
  classical
  obtain ⟨R, hRpos, hR⟩ := hs.isBounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin n))
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds
      (cme_uniform_balls_inv n S hS A hA fh hfhpdf hfhcont fhK hfhKpdf hfhKcont hconv R hRpos)
      (fun _ => zero_le) (fun K => iSup₂_le fun y hy => le_iSup₂_of_le y (hR hy) (le_refl _))

/-- Epsilon–delta form of `cme_uniform_compact`: for every compact set `s` and every
`ε > 0` there is a threshold beyond which `‖ĥ^{(K)}(y) − ĥ(y)‖ ≤ ε` holds for all
`y ∈ s` simultaneously. -/
theorem cme_uniform_compact_eps (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hfhcont : Continuous fh) (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhKpdf : ∀ K, IsPdf (fhK K)) (hfhKcont : ∀ K, Continuous (fhK K))
    (hconv : ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ x, |fh x - fhK K x| < ε)
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : IsCompact s) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ y ∈ s, ‖cme n S hS A fh y - cme n S hS A (fhK K) y‖ ≤ ε :=
  tendsto_iSup_norm_eps (fun K y => cme n S hS A fh y - cme n S hS A (fhK K) y)
    (cme_uniform_compact n S hS A hA fh hfhpdf hfhcont fhK hfhKpdf hfhKcont hconv s hs) ε hε

/-! ## Rectangular observation matrices (`A : Fin m × Fin n`, Tracks A + B)

For `m < n` (more latent coordinates than observations) `A` cannot be invertible, and the
likelihood `f_n(y − A h)` is constant along the fibers `h₀ + ker A`, so the square-case
mechanisms (the `|det A|⁻¹` change of variables, the translation `h = h' + A⁻¹y`, and the
decay `‖h‖ · f_n(y − A h) ≤ C(y)`) all fail. What survives — for *every* rectangular `A`,
with no rank hypothesis — is the denominator side of the theory (positivity, continuity
and compact lower bounds of `f_y`), because it only uses that the nondegenerate Gaussian
noise density is positive and bounded everywhere. Uniform convergence of the marginals
over *all* of `ℝ^m` then holds under weighted-L¹ convergence of the priors
(`uniform_convergence_fyR`); that hypothesis is phrased with the `ℝ≥0∞`-valued integral,
since the real Bochner integral of a non-integrable nonnegative function vanishes in
Mathlib (non-integrable functions have integral `0`), which would make a real-integral
hypothesis vacuous. -/

/-- Pointwise identity of the rectangular noise density with the Gaussian pdf evaluated
at the linear-map form `y + (−A) h`. -/
theorem noiseDensR_eq (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    noiseDensR m n S hS A y h =
      multivariateGaussianPDF m (0 : Fin m → ℝ) S hS
        (y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h) := by
  simp only [noiseDensR]
  rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS
      (WithLp.toLp 2 ((y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ))),
    multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS
      (y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h)]
  have hco :
    ((WithLp.toLp 2 ((y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ))) : Fin m → ℝ) =
      ((y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h) : Fin m → ℝ) := by
    rw [WithLp.ofLp_toLp]
    show
      (y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ) =
        (y : Fin m → ℝ) + ((-1 : ℝ) • A) *ᵥ (h : Fin n → ℝ)
    rw [Matrix.smul_mulVec, neg_one_smul, sub_eq_add_neg]
  rw [hco, WithLp.ofLp_add]

/-- Measurability of the rectangular noise density in `h`. -/
theorem aemeasurable_noiseDensR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    AEMeasurable (noiseDensR m n S hS A y) volume := by
  have hcomp :
    noiseDensR m n S hS A y =
      (fun x => multivariateGaussianPDF m (0 : Fin m → ℝ) S hS x) ∘
        (fun h => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h) := by
    funext h
    exact noiseDensR_eq m n S hS A y h
  rw [hcomp]
  exact
    ((measurable_multivariateGaussianPDF m (0 : Fin m → ℝ) S hS).comp
        (by fun_prop :
          Measurable
            (fun h : EuclideanSpace ℝ (Fin n) =>
              y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h))).aemeasurable

/-- Pointwise positivity of the rectangular noise density (the Gaussian is positive
everywhere on `ℝ^m`). -/
theorem noiseDensR_pos (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    0 < noiseDensR m n S hS A y h := by
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  simp only [noiseDensR]
  rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS
      (WithLp.toLp 2 ((y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ)))]
  exact mul_pos (inv_pos.mpr (mul_pos h2pi hSqrtpos)) (Real.exp_pos _)

/-- The constant pointwise bound on the rectangular noise density (the Gaussian sup). -/
theorem noiseDensR_le_const (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    noiseDensR m n S hS A y h ≤ ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ := by
  simp only [noiseDensR]
  exact
    multivariateGaussianPDF_le_const m (0 : Fin m → ℝ) S hS
      (WithLp.toLp 2 ((y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ)))

/-- Rectangular version of `fy_pos` (Step B.3): the marginal density `f_y(y)` is strictly
positive for every pdf `f` on `ℝ^n`, every `y ∈ ℝ^m`, and **every** observation matrix
`A : Matrix (Fin m) (Fin n) ℝ` — no rank hypothesis is needed, since only the pointwise
positivity and boundedness of the Gaussian noise density are used. -/
theorem fy_pos_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) : 0 < fyPDFR m n S hS A f y := by
  classical
  have hposintegrand : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ noiseDensR m n S hS A y h * f h := by
    intro h
    exact mul_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)) (hf.1 h)
  have hndposF : ∀ h : EuclideanSpace ℝ (Fin n), 0 < noiseDensR m n S hS A y h := fun h =>
    noiseDensR_pos m n S hS A y h
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hndle : ∀ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h ≤ c₀ := fun h =>
    noiseDensR_le_const m n S hS A y h
  have hinteg : MeasureTheory.Integrable (fun h => noiseDensR m n S hS A y h * f h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * f h) volume :=
      ((aemeasurable_noiseDensR m n S hS A y).mul
          ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hfint : MeasureTheory.Integrable (fun h => c₀ * f h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hf)
    refine MeasureTheory.Integrable.mono' hfint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_eq_self.mpr (hposintegrand h)]
    exact mul_le_mul_of_nonneg_right (hndle h) (hf.1 h)
  have hnonneg : 0 ≤ fyPDFR m n S hS A f y := by
    rw [fyPDFR]
    exact MeasureTheory.integral_nonneg hposintegrand
  by_contra hcon
  have hle : fyPDFR m n S hS A f y ≤ 0 := le_of_not_gt hcon
  have hzero : fyPDFR m n S hS A f y = 0 := le_antisymm hle hnonneg
  have haezero : (fun h => noiseDensR m n S hS A y h * f h) =ᵐ[volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hposintegrand)
          hinteg).mp
      hzero
  have hfeq : f =ᵐ[volume] 0 := by
    filter_upwards [haezero] with h hval
    rcases mul_eq_zero.mp hval with h0' | h0'
    · exact absurd h0' (ne_of_gt (hndposF h))
    · exact h0'
  have hintf : ∫ x, f x ∂volume = 0 := by
    rw [MeasureTheory.integral_congr_ae hfeq]
    simp
  rw [hf.2] at hintf
  exact one_ne_zero hintf

/-- Rectangular version of `fy_cont` (Step B.4): the marginal density `f_y` is continuous
in `y ∈ ℝ^m` for every rectangular `A` — no rank hypothesis and no continuity of `f`
needed (dominated convergence with the integrable dominator `c₀ · f`). -/
theorem fy_cont_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    Continuous (fyPDFR m n S hS A f) := by
  classical
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hFm :
    ∀ y : EuclideanSpace ℝ (Fin m),
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * f h) volume := by
    intro y
    exact
      ((aemeasurable_noiseDensR m n S hS A y).mul
          ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hbnd :
    ∀ (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
      ‖noiseDensR m n S hS A y h * f h‖ ≤ c₀ * f h := by
    intro y h
    rw [Real.norm_eq_abs,
      abs_eq_self.mpr (mul_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)) (hf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hf.1 h)
  have hbint : MeasureTheory.Integrable (fun h => c₀ * f h) volume :=
    MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hf)
  have hcont :
    ∀ h : EuclideanSpace ℝ (Fin n), Continuous (fun y => noiseDensR m n S hS A y h * f h) := by
    intro h
    have hndc : Continuous (fun y => noiseDensR m n S hS A y h) := by
      have hcomp :
        (fun y : EuclideanSpace ℝ (Fin m) => noiseDensR m n S hS A y h) =
          (fun x => multivariateGaussianPDF m (0 : Fin m → ℝ) S hS x) ∘
            (fun y => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h) := by
        funext y
        exact noiseDensR_eq m n S hS A y h
      rw [hcomp]
      exact
        (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).comp
          (by fun_prop :
            Continuous
              (fun y : EuclideanSpace ℝ (Fin m) =>
                y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h))
    exact hndc.mul continuous_const
  unfold fyPDFR
  refine continuous_iff_continuousAt.mpr fun y => ?_
  refine
    MeasureTheory.continuousAt_of_dominated (x₀ := y) (bound := fun h => c₀ * f h)
      (Filter.Eventually.of_forall hFm)
      (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) hbint
      (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)

/-- Rectangular version of `fy_min_pos` (Step B.5): on every ball in `ℝ^m` the marginal
density admits a positive lower bound, for every rectangular `A`. -/
theorem fy_min_pos_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (r : ℝ)
    (hr : 0 < r) :
    ∃ mm : ℝ, 0 < mm ∧ ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ r → mm ≤ fyPDFR m n S hS A f y := by
  classical
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :=
    ProperSpace.isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y₀, hy₀mem, hy₀min⟩ := hcomp.exists_isMinOn hne ((fy_cont_R m n S hS A f hf).continuousOn)
  have hpos : 0 < fyPDFR m n S hS A f y₀ := fy_pos_R m n S hS A f hf y₀
  refine ⟨fyPDFR m n S hS A f y₀, hpos, ?_⟩
  intro y hy
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact hy
  exact isMinOn_iff.mp hy₀min y hmem

/-- **Track B**: uniform convergence of the rectangular marginal densities over **all** of
`ℝ^m`, for every observation matrix `A : Matrix (Fin m) (Fin n) ℝ` (no rank hypothesis),
under weighted-L¹ convergence of the priors. The hypothesis is phrased with the
`ℝ≥0∞`-valued (upper) integral: the real Bochner integral of a non-integrable nonnegative
function vanishes in Mathlib, so a real-integral hypothesis would be vacuous. The rate
constant `c₀ = ((2π)^{m/2} √det S)⁻¹` is the Gaussian sup, the rectangular analogue of the
square-case rate `|det A|⁻¹`. -/
theorem uniform_convergence_fyR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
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
          |fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y| ≤
            ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * ε := by
  classical
  obtain ⟨K₀, hK₀⟩ := hw ε hε
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  refine ⟨K₀, fun K hK y => ?_⟩
  have hwK := hK₀ K hK
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun h => (1 + ‖h‖) * |fh h - fhK K h| with hgdef
  -- measurability, nonnegativity and integrability of the weighted difference
  have hfhm : MeasureTheory.AEStronglyMeasurable fh volume :=
    (integrable_of_isPdf hfhpdf).aestronglyMeasurable
  have hfhKm : MeasureTheory.AEStronglyMeasurable (fhK K) volume :=
    (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
  have hgnneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ g h := by
    intro h
    exact mul_nonneg (by positivity) (abs_nonneg _)
  have hfm : MeasureTheory.AEStronglyMeasurable g volume := by
    show MeasureTheory.AEStronglyMeasurable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume
    fun_prop
  have hintW : MeasureTheory.Integrable g volume := by
    have hmemLp : MeasureTheory.MemLp g 1 volume := by
      rw [MeasureTheory.memLp_iff, MeasureTheory.eLpNorm_one_eq_lintegral_enorm hfm]
      have h2 : ∫⁻ x, ‖g x‖ₑ ∂volume = ∫⁻ x, ENNReal.ofReal (g x) ∂volume := by
        refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact Real.enorm_eq_ofReal (hgnneg x)
      rw [h2]
      exact lt_of_lt_of_le hwK le_top
    exact MeasureTheory.memLp_one_iff_integrable.mp hmemLp
  -- integrability of the unweighted difference and of the two `cme`-type integrands
  have hintAbs : MeasureTheory.Integrable (fun h => |fh h - fhK K h|) volume := by
    have hsum : MeasureTheory.Integrable (fun h => fh h + (fhK K) h) volume :=
      (integrable_of_isPdf hfhpdf).add (integrable_of_isPdf (hfhKpdf K))
    have habsM : MeasureTheory.AEStronglyMeasurable (fun h => |fh h - fhK K h|) volume := by
      fun_prop
    refine MeasureTheory.Integrable.mono' hsum habsM (Filter.Eventually.of_forall fun h => ?_)
    show ‖|fh h - fhK K h|‖ ≤ fh h + (fhK K) h
    rw [Real.norm_eq_abs, abs_le]
    have hFK : (0 : ℝ) ≤ fh h := hfhpdf.1 h
    have hF : (0 : ℝ) ≤ (fhK K) h := (hfhKpdf K).1 h
    have habsnn : (0 : ℝ) ≤ |fh h - fhK K h| := abs_nonneg _
    have htri : |fh h - fhK K h| ≤ fh h + (fhK K) h := by
      have h2' := abs_sub (fh h) (fhK K h)
      rwa [abs_of_nonneg hFK, abs_of_nonneg hF] at h2'
    constructor
    · linarith
    · linarith
  have hIfh : MeasureTheory.Integrable (fun h => noiseDensR m n S hS A y h * fh h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * fh h) volume :=
      ((aemeasurable_noiseDensR m n S hS A y).mul
          ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hgint : MeasureTheory.Integrable (fun h => c₀ * fh h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hfhpdf)
    refine MeasureTheory.Integrable.mono' hgint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_eq_self.mpr (mul_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)) (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hfhpdf.1 h)
  have hIfhK :
    MeasureTheory.Integrable (fun h => noiseDensR m n S hS A y h * (fhK K) h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * (fhK K) h) volume :=
      ((aemeasurable_noiseDensR m n S hS A y).mul
          ((integrable_of_isPdf
              (hfhKpdf K)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hgint : MeasureTheory.Integrable (fun h => c₀ * (fhK K) h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf (hfhKpdf K))
    refine MeasureTheory.Integrable.mono' hgint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_eq_self.mpr (mul_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)) ((hfhKpdf K).1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) ((hfhKpdf K).1 h)
  -- the chain: |f_y − f_y^{(K)}| ≤ c₀ ∫ (1+‖h‖) |f − f^{(K)}| ≤ c₀ ε
  have hstep1 :
    |fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y| ≤
      ∫ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h * |fh h - fhK K h| ∂volume := by
    simp only [fyPDFR]
    rw [← MeasureTheory.integral_sub hIfh hIfhK]
    refine
      le_trans
        (MeasureTheory.abs_integral_le_integral_abs (μ := volume) (f :=
          fun h : EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A y h * fh h - noiseDensR m n S hS A y h * (fhK K) h))
        ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)]
    show
      |noiseDensR m n S hS A y h * fh h - noiseDensR m n S hS A y h * (fhK K) h| =
        noiseDensR m n S hS A y h * |fh h - fhK K h|
    rw [← mul_sub, abs_mul, abs_of_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h))]
  have hstep2 :
    ∫ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h * |fh h - fhK K h| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), c₀ * |fh h - fhK K h| ∂volume := by
    have hf2 : 0 ≤ᵐ[volume] (fun h => noiseDensR m n S hS A y h * |fh h - fhK K h|) :=
      Filter.Eventually.of_forall fun h =>
        mul_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)) (abs_nonneg _)
    have hg2 : MeasureTheory.Integrable (fun h => c₀ * |fh h - fhK K h|) volume :=
      MeasureTheory.Integrable.smul c₀ hintAbs
    have hle2 :
      (fun h => noiseDensR m n S hS A y h * |fh h - fhK K h|) ≤ᵐ[volume]
        (fun h => c₀ * |fh h - fhK K h|) :=
      Filter.Eventually.of_forall fun h =>
        mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (abs_nonneg _)
    exact integral_mono_of_nonneg hf2 hg2 hle2
  have hstep3 :
    ∫ h : EuclideanSpace ℝ (Fin n), |fh h - fhK K h| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), g h ∂volume := by
    have hf3 : 0 ≤ᵐ[volume] (fun h => |fh h - fhK K h|) :=
      Filter.Eventually.of_forall fun h => abs_nonneg _
    have hle3 : (fun h => |fh h - fhK K h|) ≤ᵐ[volume] g := by
      refine Filter.Eventually.of_forall fun h => ?_
      have h1le : (1 : ℝ) ≤ 1 + ‖h‖ := by linarith [norm_nonneg h]
      calc
        |fh h - fhK K h| = |fh h - fhK K h| * 1 := by ring
        _ ≤ |fh h - fhK K h| * (1 + ‖h‖) := mul_le_mul_of_nonneg_left h1le (abs_nonneg _)
        _ = (1 + ‖h‖) * |fh h - fhK K h| := by ring
    exact integral_mono_of_nonneg hf3 hintW hle3
  have hwK' : ∫ h : EuclideanSpace ℝ (Fin n), g h ∂volume ≤ ε := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgnneg) hfm]
    exact ENNReal.toReal_le_of_le_ofReal (le_of_lt hε) (le_of_lt hwK)
  refine le_trans hstep1 (le_trans hstep2 ?_)
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_trans hstep3 hwK') hc₀pos.le

/-! ## Track C: the CME convergence for rectangular `A` (`m < n`)

The square-case mechanisms that fail for `m < n` (the `|det A|⁻¹` change of variables, the
translation `h = h' + A⁻¹y`, and the decay `‖h‖ · f_n(y − A h) ≤ C(y)`) are replaced by
the `c₀`-domination plus a finite-first-moment hypothesis on the prior
`∫ ‖h‖ f(h) dh < ∞` (without which the posterior mean itself may fail to exist), together
with the weighted-L¹ convergence of the priors from Track B. -/

/-- Bridge from the eventually-bounded sup-form to the `Tendsto` form (the generalization
of the ending of `main_theorem`, reusable for any uniform-convergence statement whose
suprema are eventually bounded by `ofReal ε`). -/
theorem tendsto_iSup_ofReal_of_eventually_le {E : Type*} {F : Type*} [NormedAddCommGroup F]
    {s : Set E} (g : ℕ → E → F)
    (h : ∀ ε > 0, ∀ᶠ K in atTop, ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖ ≤ ENNReal.ofReal ε) :
    Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (nhds 0) := by
  show Tendsto (fun K => ⨆ y ∈ s, ENNReal.ofReal ‖g K y‖) atTop (𝓝 (⊥ : ℝ≥0∞))
  rw [nhds_bot_basis.tendsto_right_iff]
  intro a ha
  by_cases htop : a = ⊤
  · subst htop
    refine
      Filter.Eventually.mono (h 1 one_pos) fun K hK =>
        Set.mem_Iio.2 (lt_of_le_of_lt hK ENNReal.ofReal_lt_top)
  · have hε : 0 < a.toReal := ENNReal.toReal_pos (ne_of_gt ha) htop
    refine
      Filter.Eventually.mono (h (a.toReal / 2) (div_pos hε two_pos)) fun K hK =>
        Set.mem_Iio.2
          (lt_of_le_of_lt hK
            ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) htop).mpr (div_lt_self hε one_lt_two)))

/-- Pointwise norm bound for the rectangular posterior-moment integrand. -/
theorem posterior_norm_le_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ‖(noiseDensR m n S hS A y h * f h) • h‖ ≤
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h) := by
  classical
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  calc
    ‖(noiseDensR m n S hS A y h * f h) • h‖ = ‖h‖ * (noiseDensR m n S hS A y h * f h) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)), abs_of_nonneg (hf.1 h)]
      ring
    _ ≤ ‖h‖ * (c₀ * f h) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hf.1 h)) (norm_nonneg _)
    _ = c₀ * (‖h‖ * f h) := by ring

/-- Integrability of the rectangular posterior-moment integrand, given the finite first
moment of the prior. -/
theorem posterior_integrable_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m))
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    MeasureTheory.Integrable (fun h => (noiseDensR m n S hS A y h * f h) • h) volume := by
  classical
  have hfm :
    MeasureTheory.AEStronglyMeasurable (fun h => (noiseDensR m n S hS A y h * f h) • h) volume :=
    (((aemeasurable_noiseDensR m n S hS A y).mul
            ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).smul
        (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint :
    MeasureTheory.Integrable
      (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h)) volume :=
    MeasureTheory.Integrable.smul ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ hfmom
  refine
    MeasureTheory.Integrable.mono' hgint hfm
      (Filter.Eventually.of_forall fun h => posterior_norm_le_R m n S hS A f hf y h)

/-- Rectangular version of `posterior_moment_bound`: the posterior moment is bounded by
`c₀ · ∫ ‖h‖ f(h) dh`, **uniformly over all `y ∈ ℝ^m`** — the finite-first-moment
hypothesis on the prior replaces the square-case translation argument. -/
theorem posterior_moment_bound_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m))
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume‖ ≤
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
        ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume := by
  classical
  have hmono :
    ∫ h : EuclideanSpace ℝ (Fin n), ‖(noiseDensR m n S hS A y h * f h) • h‖ ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n),
        ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h) ∂volume := by
    have hf2 : 0 ≤ᵐ[volume] (fun h => ‖(noiseDensR m n S hS A y h * f h) • h‖) :=
      Filter.Eventually.of_forall fun h => norm_nonneg _
    have hg2 :
      MeasureTheory.Integrable
        (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h)) volume :=
      MeasureTheory.Integrable.smul ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ hfmom
    have hle2 :
      (fun h => ‖(noiseDensR m n S hS A y h * f h) • h‖) ≤ᵐ[volume]
        (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h)) :=
      Filter.Eventually.of_forall fun h => posterior_norm_le_R m n S hS A f hf y h
    exact integral_mono_of_nonneg hf2 hg2 hle2
  refine
    le_trans
      (MeasureTheory.norm_integral_le_integral_norm (μ := volume) (f :=
        fun h : EuclideanSpace ℝ (Fin n) => (noiseDensR m n S hS A y h * f h) • h))
      ?_
  rw [← MeasureTheory.integral_const_mul]
  exact hmono

/-- Integrability of the weighted prior difference `(1+‖h‖)·|u − v|` from the `∫⁻`-bound. -/
theorem weighted_diff_integrable (n : ℕ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : MeasureTheory.Integrable u volume) (hv : MeasureTheory.Integrable v volume)
    (hwK : ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |u h - v h|) ∂volume < ⊤) :
    MeasureTheory.Integrable (fun h => (1 + ‖h‖) * |u h - v h|) volume := by
  classical
  have huM : MeasureTheory.AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  have hvM : MeasureTheory.AEStronglyMeasurable v volume := hv.aestronglyMeasurable
  have hgnneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ (1 + ‖h‖) * |u h - v h| := fun h =>
    mul_nonneg (by positivity) (abs_nonneg _)
  have hfm : MeasureTheory.AEStronglyMeasurable (fun h => (1 + ‖h‖) * |u h - v h|) volume := by
    fun_prop
  have hmemLp : MeasureTheory.MemLp (fun h => (1 + ‖h‖) * |u h - v h|) 1 volume := by
    rw [MeasureTheory.memLp_iff, MeasureTheory.eLpNorm_one_eq_lintegral_enorm hfm]
    have h2 :
      ∫⁻ x, ‖(fun h => (1 + ‖h‖) * |u h - v h|) x‖ₑ ∂volume =
        ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) * |u x - v x|) ∂volume := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact Real.enorm_eq_ofReal (hgnneg x)
    rw [h2]
    exact lt_of_lt_of_le hwK le_top
  exact MeasureTheory.memLp_one_iff_integrable.mp hmemLp

/-- Integrability of the rectangular posterior-difference integrand, given the weighted-L¹
control of the prior difference. -/
theorem posterior_diff_integrable_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK) (y : EuclideanSpace ℝ (Fin m))
    (hintW :
      MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |f h - fK h|)
        volume) :
    MeasureTheory.Integrable (fun h => (noiseDensR m n S hS A y h * (fK h - f h)) • h) volume := by
  classical
  have hndM := aemeasurable_noiseDensR m n S hS A y
  have hfhM : MeasureTheory.AEStronglyMeasurable f volume :=
    (integrable_of_isPdf hf).aestronglyMeasurable
  have hfhKM : MeasureTheory.AEStronglyMeasurable fK volume :=
    (integrable_of_isPdf hfK).aestronglyMeasurable
  have hdiffM : AEMeasurable (fun h => noiseDensR m n S hS A y h * (fK h - f h)) volume := by
    have h1 :
      (fun h => noiseDensR m n S hS A y h * (fK h - f h)) =
        (fun h => noiseDensR m n S hS A y h * fK h) -
          (fun h => noiseDensR m n S hS A y h * f h) := by
      funext h
      rw [Pi.sub_apply, mul_sub]
    rw [h1]
    exact (hndM.mul hfhKM.aemeasurable).sub (hndM.mul hfhM.aemeasurable)
  have hvecM :
    MeasureTheory.AEStronglyMeasurable (fun h => (noiseDensR m n S hS A y h * (fK h - f h)) • h)
      volume :=
    (hdiffM.smul (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint :
    MeasureTheory.Integrable
      (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * ((1 + ‖h‖) * |f h - fK h|))
      volume :=
    MeasureTheory.Integrable.smul ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ hintW
  have hnormle : ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ ≤ 1 + ‖h‖ := fun h => by
    linarith [norm_nonneg h]
  refine MeasureTheory.Integrable.mono' hgint hvecM (Filter.Eventually.of_forall fun h => ?_)
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  calc
    ‖(noiseDensR m n S hS A y h * (fK h - f h)) • h‖ =
        noiseDensR m n S hS A y h * |fK h - f h| * ‖h‖ :=
      by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h))]
    _ = (noiseDensR m n S hS A y h * ‖h‖) * |fK h - f h| := by ring
    _ ≤ (c₀ * (1 + ‖h‖)) * |fK h - f h| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (noiseDensR_le_const m n S hS A y h) (hnormle h) (norm_nonneg _) hc₀pos.le)
        (abs_nonneg (fK h - f h))
    _ = c₀ * ((1 + ‖h‖) * |f h - fK h|) := by rw [mul_assoc, abs_sub_comm (fK h) (f h)]

/-- Integrability of the rectangular `cme` integrand, given the finite first moment of the
prior (which makes the domination `(c₀/f_y) · ‖h‖ f(h)` integrable). -/
theorem cme_integrable_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m))
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    MeasureTheory.Integrable
      (fun h => ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h) volume := by
  classical
  have hfypos : 0 < fyPDFR m n S hS A f y := fy_pos_R m n S hS A f hf y
  have hndM := aemeasurable_noiseDensR m n S hS A y
  have hprod : AEMeasurable (fun h => noiseDensR m n S hS A y h * f h) volume :=
    hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)
  have hsM :
    AEMeasurable (fun h => (noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) volume := by
    have h1 :
      AEMeasurable (fun h => (1 / fyPDFR m n S hS A f y) * (noiseDensR m n S hS A y h * f h))
        volume :=
      hprod.const_mul (1 / fyPDFR m n S hS A f y)
    have h2 :
      (fun h => (noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) = fun h =>
        (1 / fyPDFR m n S hS A f y) * (noiseDensR m n S hS A y h * f h) := by
      funext h
      ring
    rw [h2]
    exact h1
  have hvecM :
    MeasureTheory.AEStronglyMeasurable
      (fun h => ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h) volume :=
    (hsM.smul (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint :
    MeasureTheory.Integrable
      (fun h =>
        (((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ / fyPDFR m n S hS A f y) * (‖h‖ * f h))
      volume :=
    MeasureTheory.Integrable.smul
      (((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ / fyPDFR m n S hS A f y) hfmom
  refine MeasureTheory.Integrable.mono' hgint hvecM (Filter.Eventually.of_forall fun h => ?_)
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  calc
    ‖((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h‖ =
        ‖h‖ * ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) :=
      by
      rw [norm_smul, norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h)), abs_of_nonneg (hf.1 h),
        abs_of_nonneg (le_of_lt hfypos)]
      ring
    _ ≤ ‖h‖ * ((c₀ / fyPDFR m n S hS A f y) * f h) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 : noiseDensR m n S hS A y h * f h ≤ c₀ * f h :=
        mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hf.1 h)
      have h3 :
        (noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y ≤
          (c₀ * f h) / fyPDFR m n S hS A f y :=
        (div_le_div_iff_of_pos_right hfypos).mpr h2
      exact h3.trans (le_of_eq (by ring))
    _ = (c₀ / fyPDFR m n S hS A f y) * (‖h‖ * f h) := by ring

/-- Rectangular version of `cme_decomp` (Step C.1): the two-term decomposition of the
`cmeR` difference. The finite-first-moment hypothesis `hfmom` makes the two `cme`
integrand candidates integrable; `hintW` (the weighted-L¹ control of the prior
difference) makes the `f_y^{(K)}`-side integrable. -/
theorem cme_decomp_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK) (y : EuclideanSpace ℝ (Fin m))
    (hfyK : fyPDFR m n S hS A fK y ≠ 0) (hfy : fyPDFR m n S hS A f y ≠ 0)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (hintW :
      MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |f h - fK h|)
        volume) :
    cmeR m n S hS A fK y - cmeR m n S hS A f y =
      (1 / fyPDFR m n S hS A fK y) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * (fK h - f h)) • h ∂volume +
        ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
            (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y)) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume := by
  classical
  have hfhM : MeasureTheory.AEStronglyMeasurable f volume :=
    (integrable_of_isPdf hf).aestronglyMeasurable
  have hfhKM : MeasureTheory.AEStronglyMeasurable fK volume :=
    (integrable_of_isPdf hfK).aestronglyMeasurable
  -- the first moment of `fK`, controlled by the weighted-L¹ hypothesis and `hfmom`
  have hfmomK :
    MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fK h) volume := by
    have h1 : MeasureTheory.Integrable (fun h => ‖h‖ * |f h - fK h|) volume := by
      refine MeasureTheory.Integrable.mono' hintW ?_ (Filter.Eventually.of_forall fun h => ?_)
      · exact
          ((Continuous.aemeasurable
                  (by fun_prop : Continuous (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖))).mul
              ((by fun_prop :
                  MeasureTheory.AEStronglyMeasurable (fun h => |f h - fK h|)
                    volume).aemeasurable)).aestronglyMeasurable
      · show ‖‖h‖ * |f h - fK h|‖ ≤ (1 + ‖h‖) * |f h - fK h|
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
    have hsum : MeasureTheory.Integrable (fun h => ‖h‖ * |f h - fK h| + ‖h‖ * f h) volume :=
      h1.add hfmom
    have hfKm : MeasureTheory.AEStronglyMeasurable (fun h => ‖h‖ * fK h) volume :=
      ((Continuous.aemeasurable
              (by fun_prop : Continuous (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖))).mul
          hfhKM.aemeasurable).aestronglyMeasurable
    refine MeasureTheory.Integrable.mono' hsum hfKm (Filter.Eventually.of_forall fun h => ?_)
    show ‖‖h‖ * fK h‖ ≤ ‖h‖ * |f h - fK h| + ‖h‖ * f h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg h) (hfK.1 h))]
    have hmid : ‖h‖ * (|f h - fK h| + f h) = ‖h‖ * |f h - fK h| + ‖h‖ * f h := by rw [mul_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hmid.le
    · have h2 := le_abs_self (fK h - f h)
      have h3 := abs_sub_comm (fK h) (f h)
      linarith
  have hI1 :
    MeasureTheory.Integrable
      (fun h => ((noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y) • h) volume :=
    cme_integrable_R m n S hS A fK hfK y hfmomK
  have hI2 :
    MeasureTheory.Integrable
      (fun h => ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h) volume :=
    cme_integrable_R m n S hS A f hf y hfmom
  have hIa := posterior_diff_integrable_R m n S hS A f hf fK hfK y hintW
  have hIb := posterior_integrable_R m n S hS A f hf y hfmom
  -- the difference-of-integrals identity (`MeasureTheory.integral_sub`)
  have hstep1 :
    ∫ h : EuclideanSpace ℝ (Fin n),
        (((noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y) • h -
          ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h) ∂volume =
      ∫ h : EuclideanSpace ℝ (Fin n),
          ((noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y) • h ∂volume -
        ∫ h : EuclideanSpace ℝ (Fin n),
          ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h ∂volume :=
    MeasureTheory.integral_sub hI1 hI2
  calc
    cmeR m n S hS A fK y - cmeR m n S hS A f y =
        ∫ h : EuclideanSpace ℝ (Fin n),
            ((noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y) • h ∂volume -
          ∫ h : EuclideanSpace ℝ (Fin n),
            ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h ∂volume :=
      by
      unfold cmeR
      rfl
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          (((noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y) • h -
            ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h) ∂volume :=
      hstep1.symm
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          ((1 / fyPDFR m n S hS A fK y) • ((noiseDensR m n S hS A y h * (fK h - f h)) • h) +
            ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
                (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y)) •
              ((noiseDensR m n S hS A y h * f h) • h)) ∂volume :=
      by
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      show
        ((noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y) • h -
            ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h =
          (1 / fyPDFR m n S hS A fK y) • ((noiseDensR m n S hS A y h * (fK h - f h)) • h) +
            ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
                (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y)) •
              ((noiseDensR m n S hS A y h * f h) • h)
      have hscal :
        (noiseDensR m n S hS A y h * fK h) / fyPDFR m n S hS A fK y -
            (noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y =
          (1 / fyPDFR m n S hS A fK y) * (noiseDensR m n S hS A y h * (fK h - f h)) +
            ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
                (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y)) *
              (noiseDensR m n S hS A y h * f h) := by
        field_simp
        ring
      rw [← sub_smul, hscal, add_smul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
    _ =
        (1 / fyPDFR m n S hS A fK y) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * (fK h - f h)) • h ∂volume +
          ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
              (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume :=
      by
      have hIa' :
        MeasureTheory.Integrable
          (fun h => (1 / fyPDFR m n S hS A fK y) • ((noiseDensR m n S hS A y h * (fK h - f h)) • h))
          volume :=
        (MeasureTheory.Integrable.smul (1 / fyPDFR m n S hS A fK y) hIa).congr
          (Filter.Eventually.of_forall fun h => by simp)
      have hIb' :
        MeasureTheory.Integrable
          (fun h =>
            ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
                (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y)) •
              ((noiseDensR m n S hS A y h * f h) • h))
          volume :=
        (MeasureTheory.Integrable.smul
              ((fyPDFR m n S hS A f y - fyPDFR m n S hS A fK y) /
                (fyPDFR m n S hS A fK y * fyPDFR m n S hS A f y))
              hIb).congr
          (Filter.Eventually.of_forall fun h => by simp)
      rw [integral_add hIa' hIb', integral_smul _ _, integral_smul _ _]

/-- **The rectangular main theorem (Track C)**: for `m < n` (underdetermined model
`y = A h + n` with an *arbitrary* observation matrix `A : Matrix (Fin m) (Fin n) ℝ`), and
priors `f^{(K)} → f` converging in the weighted-L¹ sense together with a finite first
moment of the limit prior, the conditional mean estimates `ĥ^{(K)}(y)` converge to `ĥ(y)`
uniformly on every ball in `ℝ^m`. -/
public theorem cme_uniform_balls_R
    -- Let m, n be natural numbers.
    (m n : ℕ)
    -- Let S be a matrix in R^{m × m}.
    (S : Matrix (Fin m) (Fin m) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{m × n}.
    (A : Matrix (Fin m) (Fin n) ℝ)
    -- Let fh be a function from R^n to R.
    (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let fh be a PDF.
    (hfhpdf : IsPdf fh)
    -- Let fh have finite first moment.
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    -- For every K, let fhK be a function from R^n to R.
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let fhK be a PDF.
    (hfhKpdf : ∀ K, IsPdf (fhK K))
    -- Weighted L¹ convergence of fhK to fh.
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    -- Let r > 0 be a radius.
    (r : ℝ) (hr : 0 < r) :
    -- Then we have locally uniform convergence.
    Tendsto
      (fun K =>
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
          ENNReal.ofReal ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖)
      atTop (nhds 0) := by
  classical
  -- the marginal lower bound for `fh` on the ball
  obtain ⟨m', hm'pos, hmin⟩ := fy_min_pos_R m n S hS A fh hfhpdf r hr
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  -- the first moment of the limit prior
  have hMfnneg : 0 ≤ ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume :=
    MeasureTheory.integral_nonneg fun h => mul_nonneg (norm_nonneg _) (hfhpdf.1 h)
  -- the per-unit-`w` envelope
  set M₁ : ℝ := m' / 2 with hM₁def
  have hM₁pos : 0 < M₁ := by linarith
  have hApos : 0 < (1 / M₁) * c₀ := mul_pos (div_pos one_pos hM₁pos) hc₀pos
  have hBnneg : 0 ≤ (c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume) :=
    mul_nonneg (div_nonneg hc₀pos.le (mul_pos hM₁pos hm'pos).le) (mul_nonneg hc₀pos.le hMfnneg)
  set D : ℝ :=
    (1 / M₁) * c₀ +
      (c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume) with
    hDdef
  have hDpos : 0 < D := by linarith [hApos, hBnneg, hDdef]
  -- the machinery: for each `ε' > 0`, eventually the sup is at most `ofReal ε'`
  have hmach :
    ∀ ε' > 0,
      ∀ᶠ K in atTop,
        ⨆ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
            ENNReal.ofReal ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖ ≤
          ENNReal.ofReal ε' := by
    intro ε' hε'
    -- the budget: a positive quantity below both `ε' / D` and `m' / (2 * c₀)`
    -- (harmonic-type: `Bud * Bnd / (Bud + Bnd)` avoids `min`, whose API is unusable here)
    set Bud : ℝ := ε' / D with hBuddef
    set Bnd : ℝ := m' / (2 * c₀) with hBnddef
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
    obtain ⟨K₀₂, hK₀₂⟩ := uniform_convergence_fyR m n S hS A fh hfhpdf fhK hfhKpdf hw ε₂ hε₂pos
    filter_upwards [Filter.eventually_ge_atTop (max K₀₁ K₀₂)] with K hK
    have hK₁ : K ≥ K₀₁ := le_trans (le_max_left _ _) hK
    have hK₂ : K ≥ K₀₂ := le_trans (le_max_right _ _) hK
    -- the real weighted bound
    have hwK := hK₀₁ K hK₁
    have hfhm : MeasureTheory.AEStronglyMeasurable fh volume :=
      (integrable_of_isPdf hfhpdf).aestronglyMeasurable
    have hfhKm : MeasureTheory.AEStronglyMeasurable (fhK K) volume :=
      (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
    have hintW : MeasureTheory.Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
      weighted_diff_integrable n fh (fhK K) (integrable_of_isPdf hfhpdf)
        (integrable_of_isPdf (hfhKpdf K)) (lt_of_lt_of_le hwK le_top)
    -- the real weighted integral is at most `ε₂`
    have hwReal : ∫ h : EuclideanSpace ℝ (Fin n), (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ ε₂ := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
          (by fun_prop :
            MeasureTheory.AEStronglyMeasurable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume)]
      exact ENNReal.toReal_le_of_le_ofReal (le_of_lt hε₂pos) (le_of_lt hwK)
    have hΔfy :
      ∀ y : EuclideanSpace ℝ (Fin m),
        |fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y| ≤ c₀ * ε₂ :=
      fun y => hK₀₂ K hK₂ y
    refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hy' : ‖y‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy
      exact hy
    have hminy : m' ≤ fyPDFR m n S hS A fh y := hmin y hy'
    have hΔy := hΔfy y
    -- the `f_y^{(K)}` lower bound `M₁ = m'/2`
    have hc₀ε₂le : c₀ * ε₂ ≤ m' / 2 := by
      have h1 : c₀ * ε₂ ≤ c₀ * Bnd := mul_le_mul_of_nonneg_left hε₂leBnd hc₀pos.le
      calc
        c₀ * ε₂ ≤ c₀ * Bnd := h1
        _ = c₀ * (m' / (2 * c₀)) := rfl
        _ = m' / 2 := by field_simp
    have hfyKlb : m' / 2 ≤ fyPDFR m n S hS A (fhK K) y := by
      have h1 :
        fyPDFR m n S hS A fh y - |fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y| ≤
          fyPDFR m n S hS A (fhK K) y := by
        have hw2 :
          fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y ≤
            |fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y| :=
          le_abs_self _
        linarith
      linarith [h1, hΔy, hminy, hc₀ε₂le]
    have hfyKpos : 0 < fyPDFR m n S hS A (fhK K) y := lt_of_lt_of_le hM₁pos hfyKlb
    have hfypos : 0 < fyPDFR m n S hS A fh y := lt_of_lt_of_le hm'pos hminy
    have hfyKne : fyPDFR m n S hS A (fhK K) y ≠ 0 := ne_of_gt hfyKpos
    have hfyne : fyPDFR m n S hS A fh y ≠ 0 := ne_of_gt hfypos
    -- the decomposition and the two rates
    have hdec := cme_decomp_R m n S hS A fh hfhpdf (fhK K) (hfhKpdf K) y hfyKne hfyne hfmom hintW
    have hT1 :
      ‖(1 / fyPDFR m n S hS A (fhK K) y) •
            ∫ h : EuclideanSpace ℝ (Fin n),
              (noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h ∂volume‖ ≤
        ε₂ * ((1 / M₁) * c₀) := by
      have hscal : 0 ≤ 1 / fyPDFR m n S hS A (fhK K) y := le_of_lt (div_pos one_pos hfyKpos)
      have hpt :
        ∀ h : EuclideanSpace ℝ (Fin n),
          ‖(noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h‖ ≤
            c₀ * (‖h‖ * |fh h - (fhK K) h|) := by
        intro h
        calc
          ‖(noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h‖ =
              (noiseDensR m n S hS A y h * ‖h‖) * |(fhK K) h - fh h| :=
            by
            rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (le_of_lt (noiseDensR_pos m n S hS A y h))]
            ring
          _ ≤ (c₀ * ‖h‖) * |(fhK K) h - fh h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (noiseDensR_le_const m n S hS A y h) le_rfl (norm_nonneg _) hc₀pos.le)
              (abs_nonneg ((fhK K) h - fh h))
          _ = c₀ * (‖h‖ * |fh h - (fhK K) h|) := by
            rw [abs_sub_comm ((fhK K) h) (fh h)]
            ring
      have hintAbs : MeasureTheory.Integrable (fun h => ‖h‖ * |fh h - fhK K h|) volume := by
        have habsM :
          MeasureTheory.AEStronglyMeasurable (fun h => ‖h‖ * |fh h - fhK K h|) volume := by fun_prop
        refine MeasureTheory.Integrable.mono' hintW habsM (Filter.Eventually.of_forall fun h => ?_)
        show ‖‖h‖ * |fh h - fhK K h|‖ ≤ (1 + ‖h‖) * |fh h - fhK K h|
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg (fh h - fhK K h))
      calc
        ‖(1 / fyPDFR m n S hS A (fhK K) y) •
                ∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h ∂volume‖ =
            (1 / fyPDFR m n S hS A (fhK K) y) *
              ‖∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h ∂volume‖ :=
          by rw [norm_smul, Real.norm_eq_abs, abs_eq_self.mpr hscal]
        _ ≤
            (1 / fyPDFR m n S hS A (fhK K) y) *
              ∫ h : EuclideanSpace ℝ (Fin n),
                ‖(noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h‖ ∂volume :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.norm_integral_le_integral_norm (μ := volume) (f :=
              fun h : EuclideanSpace ℝ (Fin n) =>
              (noiseDensR m n S hS A y h * ((fhK K) h - fh h)) • h))
            hscal
        _ ≤
            (1 / fyPDFR m n S hS A (fhK K) y) *
              ∫ h : EuclideanSpace ℝ (Fin n), c₀ * (‖h‖ * |fh h - fhK K h|) ∂volume :=
          mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => norm_nonneg _)
              (MeasureTheory.Integrable.smul c₀ hintAbs)
              (Filter.Eventually.of_forall fun h => hpt h))
            hscal
        _ ≤
            (1 / fyPDFR m n S hS A (fhK K) y) *
              (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume) :=
          by rw [MeasureTheory.integral_const_mul]
        _ ≤ (1 / M₁) * (c₀ * ε₂) := by
          have h1 : 1 / fyPDFR m n S hS A (fhK K) y ≤ 1 / M₁ :=
            (div_le_div_iff_of_pos_left zero_lt_one hfyKpos hM₁pos).mpr hfyKlb
          have h2 :
            ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume ≤
              ∫ h : EuclideanSpace ℝ (Fin n), (1 + ‖h‖) * |fh h - fhK K h| ∂volume := by
            have hf2 : 0 ≤ᵐ[volume] (fun h => ‖h‖ * |fh h - fhK K h|) :=
              Filter.Eventually.of_forall fun h => mul_nonneg (norm_nonneg _) (abs_nonneg _)
            have hle2 :
              (fun h => ‖h‖ * |fh h - fhK K h|) ≤ᵐ[volume]
                (fun h => (1 + ‖h‖) * |fh h - fhK K h|) :=
              Filter.Eventually.of_forall fun h =>
                mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
            exact integral_mono_of_nonneg hf2 hintW hle2
          have hwReal2 : ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume ≤ ε₂ :=
            le_trans h2 hwReal
          have hcap :
            c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume ≤ c₀ * ε₂ :=
            mul_le_mul_of_nonneg_left hwReal2 hc₀pos.le
          exact mul_le_mul h1 hcap (by positivity) (le_of_lt (div_pos one_pos hM₁pos))
        _ = ε₂ * ((1 / M₁) * c₀) := by ring
    have hT2 :
      ‖((fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y) /
              (fyPDFR m n S hS A (fhK K) y * fyPDFR m n S hS A fh y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * fh h) • h ∂volume‖ ≤
        ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) := by
      have hBpos : 0 < fyPDFR m n S hS A (fhK K) y * fyPDFR m n S hS A fh y :=
        mul_pos hfyKpos hfypos
      have hJ := posterior_moment_bound_R m n S hS A fh hfhpdf y hfmom
      calc
        ‖((fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y) /
                  (fyPDFR m n S hS A (fhK K) y * fyPDFR m n S hS A fh y)) •
                ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * fh h) • h ∂volume‖ =
            |fyPDFR m n S hS A fh y - fyPDFR m n S hS A (fhK K) y| /
                (fyPDFR m n S hS A (fhK K) y * fyPDFR m n S hS A fh y) *
              ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * fh h) • h ∂volume‖ :=
          by rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hBpos]
        _ ≤
            (c₀ * ε₂ / (fyPDFR m n S hS A (fhK K) y * fyPDFR m n S hS A fh y)) *
              ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * fh h) • h ∂volume‖ :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hBpos).mpr hΔy) (norm_nonneg _)
        _ ≤
            (c₀ * ε₂ / (M₁ * m')) *
              ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * fh h) • h ∂volume‖ :=
          by
          have hBle : M₁ * m' ≤ fyPDFR m n S hS A (fhK K) y * fyPDFR m n S hS A fh y :=
            mul_le_mul hfyKlb hminy hm'pos.le hfyKpos.le
          exact
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_left (mul_pos hc₀pos hε₂pos) hBpos
                    (mul_pos hM₁pos hm'pos)).mpr
                hBle)
              (norm_nonneg _)
        _ ≤ (c₀ * ε₂ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume) :=
          mul_le_mul_of_nonneg_left hJ
            (div_nonneg (le_of_lt (mul_pos hc₀pos hε₂pos)) (le_of_lt (mul_pos hM₁pos hm'pos)))
        _ = ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) :=
          by ring
    -- the sum
    have hnormle : ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖ ≤ ε' := by
      rw [norm_sub_rev, hdec]
      refine le_trans (norm_add_le _ _) ?_
      have hDsplit :
        ε₂ * D =
          ε₂ * ((1 / M₁) * c₀) +
            ε₂ *
              ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) := by
        rw [hDdef]; ring
      have hε₂D : ε₂ * D ≤ ε' := by
        -- `ε₂ ≤ Bud = ε' / D`
        have hmin1 : ε₂ ≤ ε' / D := hε₂leBud
        have h2 : ε₂ * D ≤ (ε' / D) * D := mul_le_mul_of_nonneg_right hmin1 (le_of_lt hDpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hDpos)] at h2
        exact h2
      linarith [hT1, hT2, hDsplit, hε₂D]
    exact hnormle
  -- conclude via the Iio-basis helper
  refine
    tendsto_iSup_ofReal_of_eventually_le
      (fun K y => cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y) hmach

/-- Epsilon–delta form of `cme_uniform_balls_R`: for every `ε > 0` there is a threshold
beyond which `‖ĥ^{(K)}(y) − ĥ(y)‖ ≤ ε` holds for all `y` in the ball simultaneously. -/
theorem cme_uniform_balls_eps_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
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
          ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖ ≤ ε :=
  tendsto_iSup_norm_eps (fun K y => cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y)
    (cme_uniform_balls_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw r hr) ε hε

--
-- Part I: Probabilistic convergence of the rectangular CME sequence
--

/-- Rewrite `noiseDensR` as a multivariate Gaussian PDF centered at `A h`, evaluated at `y`. -/
theorem noiseDensR_eq_shifted (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    noiseDensR m n S hS A y h = multivariateGaussianPDF m (A.mulVec (h : Fin n → ℝ)) S hS y := by
  rw [noiseDensR,
    multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS
      (WithLp.toLp 2 ((y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ))),
    multivariateGaussianPDF_eq m (A.mulVec (h : Fin n → ℝ)) S hS y]
  simp

/-- For each fixed `h ∈ ℝ^n`, the rectangular noise density `y ↦ n(y − A h)` has unit Lebesgue
mass on `ℝ^m`. -/
theorem lintegral_noiseDensR_one (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume = 1 := by
  simp_rw [noiseDensR_eq_shifted m n S hS A _ h]
  have hint1 :
    ∫ y : EuclideanSpace ℝ (Fin m),
        multivariateGaussianPDF m (A.mulVec (h : Fin n → ℝ)) S hS y ∂volume =
      1 := by
    simpa using
      integral_multivariateGaussianPDF_one m (WithLp.toLp 2 (A.mulVec (h : Fin n → ℝ))) S hS
  have hinteg :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin m) =>
        multivariateGaussianPDF m (A.mulVec (h : Fin n → ℝ)) S hS y)
      volume :=
    Integrable.of_integral_ne_zero
      (by
        rw [hint1]; norm_num)
  have hnonneg :
    ∀ y : EuclideanSpace ℝ (Fin m),
      0 ≤ multivariateGaussianPDF m (A.mulVec (h : Fin n → ℝ)) S hS y := by
    intro y
    rw [← noiseDensR_eq_shifted m n S hS A y h]
    exact (noiseDensR_pos m n S hS A y h).le
  rw [← ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hnonneg), hint1,
    ENNReal.ofReal_one]

/-- **Step 1 (`isPdf_fyPDFR`)**: for any observation matrix `A : Matrix (Fin m) (Fin n) ℝ` and any
prior PDF `f` on `ℝ^n`, the induced observation density `fyPDFR m n S hS A f` is a PDF on `ℝ^m`.
Unlike the square-case `isPdf_fyPDF`, this follows directly by Tonelli and unit mass of the
shifted Gaussian noise density. -/
theorem isPdf_fyPDFR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    IsPdf (fyPDFR m n S hS A f) := by
  have hfy_nonneg : ∀ y : EuclideanSpace ℝ (Fin m), 0 ≤ fyPDFR m n S hS A f y := fun y =>
    MeasureTheory.integral_nonneg fun h => mul_nonneg (noiseDensR_pos m n S hS A y h).le (hf.1 h)
  refine ⟨hfy_nonneg, ?_⟩
  · have hnd_meas :
      Measurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A p.1 p.2) := by
      have heq :
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
            noiseDensR m n S hS A p.1 p.2) =
          (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS) ∘
            (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
              p.1 + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) p.2) :=
        funext fun p => noiseDensR_eq m n S hS A p.1 p.2
      rw [heq]
      refine (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp ?_
      exact
        measurable_fst.add
          ((LinearMap.continuous_of_finiteDimensional
                (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A))).measurable.comp
            measurable_snd)
    have hf_aem :
      AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => f p.2)
        (volume.prod volume) :=
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hprod_aem :
      AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal (noiseDensR m n S hS A p.1 p.2 * f p.2))
        (volume.prod volume) :=
      (hnd_meas.aemeasurable.mul hf_aem).ennreal_ofReal
    -- For each `y`, `ofReal (fyPDFR y) = ∫⁻ h, ofReal (n(y - Ah) * f h)`
    set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
    have hfy_lint :
      ∀ y : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (fyPDFR m n S hS A f y) =
          ∫⁻ h : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (noiseDensR m n S hS A y h * f h) ∂volume := by
      intro y
      have hpos : ∀ h, 0 ≤ noiseDensR m n S hS A y h * f h := fun h =>
        mul_nonneg (noiseDensR_pos m n S hS A y h).le (hf.1 h)
      have hprodM : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * f h) volume :=
        ((aemeasurable_noiseDensR m n S hS A y).mul
            (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have hinteg : Integrable (fun h => noiseDensR m n S hS A y h * f h) volume := by
        refine
          Integrable.mono' ((integrable_of_isPdf hf).smul c₀) hprodM
            (Filter.Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
        exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hf.1 h)
      exact ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hpos)
    have hlint_one :
      ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (fyPDFR m n S hS A f y) ∂volume = 1 := by
      calc
        ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (fyPDFR m n S hS A f y) ∂volume =
            ∫⁻ y : EuclideanSpace ℝ (Fin m),
              ∫⁻ h : EuclideanSpace ℝ (Fin n),
                ENNReal.ofReal (noiseDensR m n S hS A y h * f h) ∂volume ∂volume :=
          by simp_rw [hfy_lint]
        _ =
            ∫⁻ h : EuclideanSpace ℝ (Fin n),
              ∫⁻ y : EuclideanSpace ℝ (Fin m),
                ENNReal.ofReal (noiseDensR m n S hS A y h * f h) ∂volume ∂volume :=
          by rw [lintegral_lintegral_swap hprod_aem]
        _ =
            ∫⁻ h : EuclideanSpace ℝ (Fin n),
              (∫⁻ y : EuclideanSpace ℝ (Fin m),
                  ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume) *
                ENNReal.ofReal (f h) ∂volume :=
          by
          refine lintegral_congr fun h => ?_
          have hfac :
            (fun y : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (noiseDensR m n S hS A y h * f h)) =
              fun y => ENNReal.ofReal (noiseDensR m n S hS A y h) * ENNReal.ofReal (f h) :=
            funext fun y => ENNReal.ofReal_mul (noiseDensR_pos m n S hS A y h).le
          rw [hfac, lintegral_mul_const]
          exact (hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        _ = ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f h) ∂volume := by
          refine lintegral_congr fun h => ?_
          rw [lintegral_noiseDensR_one m n S hS A h, one_mul]
        _ = ENNReal.ofReal (∫ h : EuclideanSpace ℝ (Fin n), f h ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hf)
              (Filter.Eventually.of_forall hf.1)).symm
        _ = 1 := by rw [hf.2, ENNReal.ofReal_one]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfy_nonneg)
        (fy_cont_R m n S hS A f hf).aestronglyMeasurable,
      hlint_one]
    simp

/-- Factor the observation density `fyPDFR` out of `cmeR`. -/
theorem cmeR_eq_inv_smul_integral (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    cmeR m n S hS A f y =
      (fyPDFR m n S hS A f y)⁻¹ •
        ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume := by
  unfold cmeR
  have heq :
    (fun h : EuclideanSpace ℝ (Fin n) =>
        ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h) =
      fun h => (fyPDFR m n S hS A f y)⁻¹ • ((noiseDensR m n S hS A y h * f h) • h) := by
    funext h
    rw [div_eq_inv_mul, mul_smul]
  rw [heq, integral_smul]

/-- **Step 2 (`continuous_cmeR`)**: for a prior PDF `f` with finite first moment, the rectangular
CME `y ↦ cmeR m n S hS A f y` is continuous on `ℝ^m`. -/
theorem continuous_cmeR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Continuous (fun y => cmeR m n S hS A f y) := by
  classical
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ with hc₀def
  have hnum_cont :
    Continuous
      (fun y : EuclideanSpace ℝ (Fin m) =>
        ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume) := by
    have hFm :
      ∀ y : EuclideanSpace ℝ (Fin m),
        AEStronglyMeasurable
          (fun h : EuclideanSpace ℝ (Fin n) => (noiseDensR m n S hS A y h * f h) • h) volume :=
      fun y =>
      (((aemeasurable_noiseDensR m n S hS A y).mul
              (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).smul
          measurable_id.aemeasurable).aestronglyMeasurable
    have hbnd :
      ∀ (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
        ‖(noiseDensR m n S hS A y h * f h) • h‖ ≤ c₀ * (‖h‖ * f h) :=
      fun y h => posterior_norm_le_R m n S hS A f hf y h
    have hbint : Integrable (fun h : EuclideanSpace ℝ (Fin n) => c₀ * (‖h‖ * f h)) volume :=
      hfmom.smul c₀
    have hcont :
      ∀ h : EuclideanSpace ℝ (Fin n),
        Continuous (fun y : EuclideanSpace ℝ (Fin m) => (noiseDensR m n S hS A y h * f h) • h) := by
      intro h
      have hndc : Continuous (fun y : EuclideanSpace ℝ (Fin m) => noiseDensR m n S hS A y h) := by
        have hcomp :
          (fun y : EuclideanSpace ℝ (Fin m) => noiseDensR m n S hS A y h) =
            (fun x => multivariateGaussianPDF m (0 : Fin m → ℝ) S hS x) ∘
              (fun y => y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h) :=
          funext fun y => noiseDensR_eq m n S hS A y h
        rw [hcomp]
        exact
          (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).comp
            (by fun_prop :
              Continuous
                (fun y : EuclideanSpace ℝ (Fin m) =>
                  y + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) h))
      exact (hndc.mul continuous_const).smul continuous_const
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact
      MeasureTheory.continuousAt_of_dominated (x₀ := y) (bound :=
        fun h : EuclideanSpace ℝ (Fin n) => c₀ * (‖h‖ * f h)) (Filter.Eventually.of_forall hFm)
        (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) hbint
        (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)
  have hden_cont : Continuous (fun y => (fyPDFR m n S hS A f y)⁻¹) :=
    (fy_cont_R m n S hS A f hf).inv₀ fun y => (fy_pos_R m n S hS A f hf y).ne'
  have heq :
    (fun y => cmeR m n S hS A f y) = fun y =>
      (fyPDFR m n S hS A f y)⁻¹ •
        ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume :=
    funext fun y => cmeR_eq_inv_smul_integral m n S hS A f y
  rw [heq]
  exact hden_cont.smul hnum_cont

/-- Measurability of `y ↦ cmeR m n S hS A f y` as a corollary of `continuous_cmeR`. -/
theorem measurable_cmeR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Measurable (fun y => cmeR m n S hS A f y) :=
  (continuous_cmeR m n S hS A f hf hfmom).measurable

/-- Weighted-`L¹` convergence `hw` together with `hfmom` implies finite first moment of `fhK K`
for all sufficiently large `K`. -/
theorem eventually_integrable_norm_mul_of_hw {n : ℕ} (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    ∀ᶠ K in atTop,
      MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fhK K h) volume := by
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
    have := neg_abs_le (fh h - fhK K h)
    linarith
  have hle2 : ‖h‖ * fhK K h ≤ ‖h‖ * fh h + ‖h‖ * |fh h - fhK K h| := by
    calc
      ‖h‖ * fhK K h ≤ ‖h‖ * (fh h + |fh h - fhK K h|) :=
        mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
      _ = ‖h‖ * fh h + ‖h‖ * |fh h - fhK K h| := by ring
  have hle3 : ‖h‖ * |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  change ‖h‖ * fhK K h ≤ ‖h‖ * fh h + (1 + ‖h‖) * |fh h - fhK K h|
  linarith

/-- **Step 3 (norm form)**: pointwise convergence of the norm error for the rectangular CME,
derived directly from `cme_uniform_balls_R` on the ball of radius `‖y‖ + 1`. -/
theorem cme_pointwise_norm_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun K => ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖) atTop (𝓝 0) := by
  have hr : 0 < ‖y‖ + 1 := by linarith [norm_nonneg y]
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (‖y‖ + 1) :=
    Metric.mem_closedBall'.2
      (by
        rw [dist_eq_norm, zero_sub, norm_neg]; linarith)
  have hsup := cme_uniform_balls_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw (‖y‖ + 1) hr
  have h0 :
    Tendsto (fun K => ENNReal.ofReal ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds hsup
      (fun _ => zero_le) (fun K => le_iSup₂_of_le y hmem (le_refl _))
  have h1 :
    Tendsto
      (fun K => ENNReal.toReal (ENNReal.ofReal ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖))
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) (by simp)).tendsto.comp h0
  exact Tendsto.congr' (Filter.Eventually.of_forall fun K => by simp) h1

/-- **Step 3 (`cme_tendsto_pointwise_R`)**: pointwise convergence everywhere of the rectangular
CME sequence `ĥ^{(K)}(y) → ĥ(y)`. -/
theorem cme_tendsto_pointwise_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun K => cmeR m n S hS A (fhK K) y) atTop (𝓝 (cmeR m n S hS A fh y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev] using cme_pointwise_norm_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw y

--
-- Step 4: Uniform-in-K linear growth bound for the observable projection
--

/-- `A` vanishes on `h - obsProj m n A h`, so `A (obsProj h) = A h`. -/
theorem toEuclideanLin_obsProj (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A (obsProj m n A h) =
      Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A h := by
  set L := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
  have hval : obsProj m n A h = h - (LinearMap.ker L).starProjection h :=
    Submodule.starProjection_orthogonal_val h
  rw [hval, map_sub]
  have hker : L ((LinearMap.ker L).starProjection h) = 0 :=
    Submodule.starProjection_apply_mem (LinearMap.ker L) h
  rw [hker, sub_zero]

/-- When `A.mulVec` is injective, `obsProj m n A` is the identity. -/
theorem obsProj_eq_self_of_injective (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.mulVec) (h : EuclideanSpace ℝ (Fin n)) : obsProj m n A h = h := by
  set L := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
  have hker_bot : LinearMap.ker L = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      have hvec : A.mulVec x.ofLp = 0 := congrArg WithLp.ofLp hx
      have hx0 : x.ofLp = 0 := hA (by simpa using hvec)
      exact WithLp.ofLp_injective 2 hx0
    · intro hx; rw [hx, map_zero]
  rw [obsProj]
  exact
    Submodule.starProjection_eq_self_iff.mpr
      (by
        rw [hker_bot]; simp)

/-- `‖obsProj m n A h‖ ≤ ‖h‖` (orthogonal projection is 1-Lipschitz). -/
theorem norm_obsProj_le (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    ‖obsProj m n A h‖ ≤ ‖h‖ :=
  Submodule.norm_starProjection_apply_le _ h

/-- `‖x‖² = x.ofLp ⬝ᵥ x.ofLp` in `EuclideanSpace ℝ (Fin m)`. -/
theorem euclidean_norm_sq_eq_dotProduct {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- Upper quadratic-form bound `M v ⬝ᵥ v ≤ β (v ⬝ᵥ v)` with `β > 0`. -/
theorem matrix_quadForm_le (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∀ v : Fin m → ℝ, (M *ᵥ v) ⬝ᵥ v ≤ β * (v ⬝ᵥ v) := by
  set L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) M
  refine ⟨‖L‖ + 1, by linarith [norm_nonneg L], fun v => ?_⟩
  set z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hinner : (M *ᵥ v) ⬝ᵥ v = inner ℝ (L z) z := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have hL : (L z).ofLp = M *ᵥ v := Matrix.ofLp_toEuclideanCLM M z
    rw [hL]
    simp [z, dotProduct_comm]
  rw [hinner, ← euclidean_norm_sq_eq_dotProduct z]
  calc
    inner ℝ (L z) z ≤ ‖L z‖ * ‖z‖ := real_inner_le_norm (L z) z
    _ ≤ (‖L‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (L.le_opNorm z) (norm_nonneg z)
    _ = ‖L‖ * ‖z‖ ^ 2 := by ring
    _ ≤ (‖L‖ + 1) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

/-- Coercivity of `A` on `(ker A)⊥`: `∃ σ > 0, ∀ h, σ * ‖obsProj m n A h‖ ≤ ‖A h‖`. -/
theorem exists_obsProj_coercive (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ σ : ℝ,
      0 < σ ∧
        ∀ h : EuclideanSpace ℝ (Fin n),
          σ * ‖obsProj m n A h‖ ≤ ‖Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A h‖ := by
  classical
  set L := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
  set U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (LinearMap.ker L)ᗮ
  by_cases hU : U = ⊥
  · refine ⟨1, one_pos, fun h => ?_⟩
    have h0 : obsProj m n A h = 0 := by
      have hmem : U.starProjection h ∈ U := Submodule.starProjection_apply_mem U h
      have hbot : U.starProjection h ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := hU ▸ hmem
      exact hbot
    simp [h0]
  · have hnt : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    have hne : (Metric.sphere (0 : U) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcomp : IsCompact (Metric.sphere (0 : U) 1) := isCompact_sphere 0 1
    have hcont : Continuous (fun u : U => ‖L u.val‖) :=
      (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val |>.norm
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hu₀_norm : ‖u₀.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
    have hσ_pos : 0 < ‖L u₀.val‖ := by
      rw [norm_pos_iff]
      intro hzero
      have hker : u₀.val ∈ LinearMap.ker L := hzero
      have hinf : u₀.val ∈ LinearMap.ker L ⊓ U := ⟨hker, u₀.property⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hinf
      have h0 : u₀.val = 0 := hinf
      rw [h0, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    refine ⟨‖L u₀.val‖, hσ_pos, fun h => ?_⟩
    set p := obsProj m n A h
    have hp_mem : p ∈ U := Submodule.starProjection_apply_mem U h
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      set u : U := ⟨‖p‖⁻¹ • p, U.smul_mem ‖p‖⁻¹ hp_mem⟩
      have hu_mem : u ∈ Metric.sphere (0 : U) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hp_pos.ne']
      have hmin : ‖L u₀.val‖ ≤ ‖L u.val‖ := hu₀_min hu_mem
      have hLu : ‖L u.val‖ = ‖p‖⁻¹ * ‖L h‖ := by
        have hLp : L p = L h := toEuclideanLin_obsProj m n A h
        simp [u, map_smul, hLp, norm_smul]
      rw [hLu] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hp_pos.le
      calc
        ‖L u₀.val‖ * ‖p‖ ≤ ‖p‖⁻¹ * ‖L h‖ * ‖p‖ := hmul
        _ = ‖L h‖ := by field_simp [hp_pos.ne']

/-- Elementary bound `t * exp (-c * t²) ≤ 1 / (2 * √c)` for `t ≥ 0` and `c > 0`. -/
theorem mul_exp_neg_sq_le {c t : ℝ} (hc : 0 < c) (_ht : 0 ≤ t) :
    t * Real.exp (-(c * t ^ 2)) ≤ 1 / (2 * Real.sqrt c) := by
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hden_pos : 0 < 2 * Real.sqrt c := by positivity
  have hexp_pos : 0 < Real.exp (c * t ^ 2) := Real.exp_pos _
  rw [Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
  have h1 : c * t ^ 2 + 1 ≤ Real.exp (c * t ^ 2) := Real.add_one_le_exp _
  have h2 : 2 * Real.sqrt c * t ≤ c * t ^ 2 + 1 := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    nlinarith [sq_nonneg (Real.sqrt c * t - 1)]
  have h3 : 2 * Real.sqrt c * t ≤ Real.exp (c * t ^ 2) := le_trans h2 h1
  have h4 := div_le_div_of_nonneg_right h3 hden_pos.le
  rw [mul_div_cancel_left₀ _ hden_pos.ne'] at h4
  calc
    t ≤ Real.exp (c * t ^ 2) / (2 * Real.sqrt c) := h4
    _ = 1 / (2 * Real.sqrt c) * Real.exp (c * t ^ 2) := by ring

/-- Any PDF on `ℝ^n` puts mass at least `1/2` in some closed ball `closedBall 0 R` (`R > 0`). -/
theorem exists_ball_mass_ge_half {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    ∃ R : ℝ, 0 < R ∧ (1 / 2 : ℝ) ≤ ∫ h in Metric.closedBall 0 R, f h ∂volume := by
  have hf_int : Integrable f volume := integrable_of_isPdf hf
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k =>
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)).indicator f
  have htend : Tendsto (fun k : ℕ => ∫ h, F k h ∂volume) atTop (𝓝 (∫ h, f h ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
    · intro k
      exact hf_int.aestronglyMeasurable.indicator measurableSet_closedBall
    · intro k
      refine Filter.Eventually.of_forall fun h => ?_
      by_cases hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
      · simp [F, hh, Real.norm_eq_abs, abs_of_nonneg (hf.1 h)]
      · simp [F, hh]
        exact hf.1 h
    · refine Filter.Eventually.of_forall fun h => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖h‖) fun k hk => ?_
      have hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hceil : ‖h‖ ≤ (Nat.ceil ‖h‖ : ℝ) := Nat.le_ceil ‖h‖
        have hk' : (Nat.ceil ‖h‖ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      simp [F, hh]
  rw [hf.2] at htend
  have hev : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) < ∫ h, F k h ∂volume :=
    (tendsto_order.mp htend).1 (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
  have heq : ∫ h in Metric.closedBall 0 ((k : ℝ) + 1), f h ∂volume = ∫ h, F k h ∂volume := by
    rw [← integral_indicator measurableSet_closedBall]
  rw [heq]
  exact hk.le

/-- **Core bound for Step 4**: if a PDF `g` has mass at least `1/4` in `closedBall 0 R`, then
`‖obsProj m n A (cmeR ... g y)‖ ≤ κ * ‖y‖ + C` uniformly in `g` and `y ∈ ℝ^m`, with constants
depending only on `A, S, R` (and no moment assumption on `g`). -/
theorem cme_obs_linear_bound_of_ball_mass (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ κ C : ℝ,
      0 < κ ∧
        0 < C ∧
        ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ),
          IsPdf g →
            (1 / 4 : ℝ) ≤ ∫ h in Metric.closedBall 0 R, g h ∂volume →
            ∀ y : EuclideanSpace ℝ (Fin m),
              ‖obsProj m n A (cmeR m n S hS A g y)‖ ≤ κ * ‖y‖ + C := by
  classical
  set A_lin := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
  set A_clm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := A_lin.toContinuousLinearMap
  have hA_eq : ∀ h, A_lin h = A_clm h := fun _ => rfl
  obtain ⟨σ, hσ_pos, hσ⟩ := exists_obsProj_coercive m n A
  obtain ⟨α, hα_pos, hα⟩ := posDef_quadForm_ge m S⁻¹ hS.inv
  obtain ⟨β₀, hβ₀_pos, hβ₀⟩ := matrix_quadForm_le m S⁻¹
  set β : ℝ := max α β₀
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos (le_max_left α β₀)
  have hα_le_β : α ≤ β := le_max_left α β₀
  have hβ : ∀ v : Fin m → ℝ, (S⁻¹ *ᵥ v) ⬝ᵥ v ≤ β * (v ⬝ᵥ v) := fun v =>
    le_trans (hβ₀ v)
      (mul_le_mul_of_nonneg_right (le_max_right α β₀)
        (by
          have := euclidean_norm_sq_eq_dotProduct (WithLp.toLp 2 v)
          rw [← this]; exact sq_nonneg _))
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  set κ : ℝ := 4 * Real.sqrt β / (σ * Real.sqrt α)
  have hκ_pos : 0 < κ := by
    have : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    positivity
  have hκ_ge : 4 / σ ≤ κ := by
    have hsq : Real.sqrt α ≤ Real.sqrt β := Real.sqrt_le_sqrt hα_le_β
    have hαs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    rw [show κ = (4 / σ) * (Real.sqrt β / Real.sqrt α) by ring]
    have hratio : 1 ≤ Real.sqrt β / Real.sqrt α := (one_le_div hαs).mpr hsq
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hσ_pos]
  set c : ℝ := α * σ ^ 2 / 4
  have hc_pos : 0 < c := by positivity
  set C_tail : ℝ := 2 / Real.sqrt c
  have hCtail_pos : 0 < C_tail := by positivity
  set C : ℝ := κ * ‖A_clm‖ * R + C_tail
  have hC_pos : 0 < C := by
    have : 0 ≤ κ * ‖A_clm‖ * R := by positivity
    linarith
  refine ⟨κ, C, hκ_pos, hC_pos, fun g hg hball y => ?_⟩
  set M : ℝ := κ * (‖y‖ + ‖A_clm‖ * R)
  have hM_nonneg : 0 ≤ M := by positivity
  have hMC : M + C_tail = κ * ‖y‖ + C := by
    simp only [M, C]; ring
  -- If the integrand of `cmeR` is not integrable, `cmeR` is `0` by convention and the bound is trivial.
  by_cases hint :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin n) =>
        ((noiseDensR m n S hS A y h * g h) / fyPDFR m n S hS A g y) • h)
      volume
  · -- Lower bound on `fyPDFR m n S hS A g y` from the ball mass `≥ 1/4`.
    have hden_pos : 0 < fyPDFR m n S hS A g y := fy_pos_R m n S hS A g hg y
    have hden_lb :
      (c₀ / 4) * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) ≤ fyPDFR m n S hS A g y := by
      have hpt :
        ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          c₀ * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) * g h ≤
            noiseDensR m n S hS A y h * g h := by
        intro h hh
        refine mul_le_mul_of_nonneg_right ?_ (hg.1 h)
        rw [noiseDensR, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
        simp only [sub_zero]
        have hvec_norm : ‖WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp)‖ ≤ ‖y‖ + ‖A_clm‖ * R := by
          have heq_v : WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp) = y - A_clm h := by
            ext i; simp [A_clm, A_lin]
          rw [heq_v]
          have hhR : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
          calc
            ‖y - A_clm h‖ ≤ ‖y‖ + ‖A_clm h‖ := norm_sub_le y (A_clm h)
            _ ≤ ‖y‖ + ‖A_clm‖ * ‖h‖ := by linarith [A_clm.le_opNorm h]
            _ ≤ ‖y‖ + ‖A_clm‖ * R := by linarith [mul_le_mul_of_nonneg_left hhR (norm_nonneg A_clm)]
        have hq_le :
          (S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) ≤
            β * (‖y‖ + ‖A_clm‖ * R) ^ 2 := by
          calc
            (S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) ≤
                β * ((y.ofLp - A.mulVec h.ofLp) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp)) :=
              hβ _
            _ = β * ‖WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp)‖ ^ 2 := by
              rw [euclidean_norm_sq_eq_dotProduct]
            _ ≤ β * (‖y‖ + ‖A_clm‖ * R) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvec_norm 2) hβ_pos.le
        linarith
      have hnd_int : Integrable (fun h => noiseDensR m n S hS A y h * g h) volume := by
        have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * g h) volume :=
          ((aemeasurable_noiseDensR m n S hS A y).mul
              (integrable_of_isPdf hg).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        refine
          Integrable.mono' ((integrable_of_isPdf hg).smul c₀) hpm
            (Filter.Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hg.1 h))]
        exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hg.1 h)
      have hset_le :
        ∫ h in Metric.closedBall 0 R, noiseDensR m n S hS A y h * g h ∂volume ≤
          fyPDFR m n S hS A g y :=
        setIntegral_le_integral hnd_int
          (Filter.Eventually.of_forall fun h =>
            mul_nonneg (noiseDensR_pos m n S hS A y h).le (hg.1 h))
      have hg_set_int : IntegrableOn g (Metric.closedBall 0 R) volume :=
        (integrable_of_isPdf hg).integrableOn
      calc
        (c₀ / 4) * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) =
            c₀ * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) * (1 / 4) :=
          by ring
        _ ≤
            c₀ * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) *
              ∫ h in Metric.closedBall 0 R, g h ∂volume :=
          mul_le_mul_of_nonneg_left hball (by positivity)
        _ =
            ∫ h in Metric.closedBall 0 R,
              c₀ * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) * g h ∂volume :=
          by rw [← integral_const_mul]
        _ ≤ ∫ h in Metric.closedBall 0 R, noiseDensR m n S hS A y h * g h ∂volume :=
          setIntegral_mono_on (hg_set_int.const_mul _) hnd_int.integrableOn measurableSet_closedBall
            hpt
        _ ≤ fyPDFR m n S hS A g y := hset_le
    -- Commute `obsProj` with the integral and take norms inside.
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun h =>
      (noiseDensR m n S hS A y h * g h) / fyPDFR m n S hS A g y
    have hw_nonneg : ∀ h, 0 ≤ w h := fun h =>
      div_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hg.1 h)) hden_pos.le
    have hnd_int : Integrable (fun h => noiseDensR m n S hS A y h * g h) volume := by
      have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * g h) volume :=
        ((aemeasurable_noiseDensR m n S hS A y).mul
            (integrable_of_isPdf hg).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine
        Integrable.mono' ((integrable_of_isPdf hg).smul c₀) hpm
          (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hg.1 h))]
      exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hg.1 h)
    have hw_int : Integrable w volume := hnd_int.div_const (fyPDFR m n S hS A g y)
    have hw_one : ∫ h, w h ∂volume = 1 := by
      show ∫ h, (noiseDensR m n S hS A y h * g h) / fyPDFR m n S hS A g y ∂volume = 1
      rw [integral_div]
      exact div_self hden_pos.ne'
    have hcomm : obsProj m n A (cmeR m n S hS A g y) = ∫ h, w h • obsProj m n A h ∂volume := by
      unfold cmeR
      rw [← (obsProj m n A).integral_comp_comm hint]
      exact integral_congr_ae (Filter.Eventually.of_forall fun h => map_smul _ _ _)
    -- Key pointwise bound avoiding any set split!
    have hpw :
      ∀ h : EuclideanSpace ℝ (Fin n), ‖w h • obsProj m n A h‖ ≤ M * w h + C_tail * g h := by
      intro h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg h)]
      by_cases hinner : ‖obsProj m n A h‖ ≤ M
      · have h1 : w h * ‖obsProj m n A h‖ ≤ M * w h := by
          rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hinner (hw_nonneg h)
        linarith [mul_nonneg hCtail_pos.le (hg.1 h)]
      · have houter : M ≤ ‖obsProj m n A h‖ := le_of_not_ge hinner
        have hsum_le : ‖y‖ + ‖A_clm‖ * R ≤ (σ / 4) * ‖obsProj m n A h‖ := by
          have h4 : (4 / σ) * (‖y‖ + ‖A_clm‖ * R) ≤ ‖obsProj m n A h‖ :=
            le_trans (mul_le_mul_of_nonneg_right hκ_ge (by positivity)) houter
          have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ σ / 4)
          have hcancel : (σ / 4) * ((4 / σ) * (‖y‖ + ‖A_clm‖ * R)) = ‖y‖ + ‖A_clm‖ * R := by
            field_simp [hσ_pos.ne']
          linarith
        have hy_le : ‖y‖ ≤ (σ / 4) * ‖obsProj m n A h‖ :=
          le_trans (le_add_of_nonneg_right (by positivity)) hsum_le
        have hdiff_ge :
          (3 * σ / 4) * ‖obsProj m n A h‖ ≤ ‖WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp)‖ := by
          have heq_v : WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp) = y - A_clm h := by
            ext i; simp [A_clm, A_lin]
          rw [heq_v]
          have hrev : ‖A_clm h‖ - ‖y‖ ≤ ‖y - A_clm h‖ := by
            rw [norm_sub_rev]
            exact norm_sub_norm_le (A_clm h) y
          have hAh : σ * ‖obsProj m n A h‖ ≤ ‖A_clm h‖ := hσ h
          linarith
        have hq_ge :
          α * (9 / 16) * σ ^ 2 * ‖obsProj m n A h‖ ^ 2 ≤
            (S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) := by
          have h1 :
            α * ‖WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp)‖ ^ 2 ≤
              (S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) := by
            rw [euclidean_norm_sq_eq_dotProduct]
            exact hα _
          have h2 :
            ((3 * σ / 4) * ‖obsProj m n A h‖) ^ 2 ≤
              ‖WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff_ge 2
          nlinarith [hα_pos]
        have hball_le :
          β * (‖y‖ + ‖A_clm‖ * R) ^ 2 ≤ (1 / 16) * α * σ ^ 2 * ‖obsProj m n A h‖ ^ 2 := by
          have h1 : ‖y‖ + ‖A_clm‖ * R ≤ ‖obsProj m n A h‖ / κ := by
            rw [le_div_iff₀ hκ_pos]
            simpa only [M, mul_comm κ] using houter
          have h2 : (‖y‖ + ‖A_clm‖ * R) ^ 2 ≤ (‖obsProj m n A h‖ / κ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 :
            β * (‖obsProj m n A h‖ / κ) ^ 2 = (1 / 16) * α * σ ^ 2 * ‖obsProj m n A h‖ ^ 2 := by
            have hαs : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
            have hβs : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
            simp only [κ, div_pow, mul_pow, hαs, hβs]
            field_simp [hβ_pos.ne', hα_pos.ne', hσ_pos.ne']
            ring
          nlinarith [hβ_pos]
        have hratio_le :
          noiseDensR m n S hS A y h / fyPDFR m n S hS A g y ≤
            4 * Real.exp (-(c * ‖obsProj m n A h‖ ^ 2)) := by
          have hnum :
            noiseDensR m n S hS A y h =
              c₀ *
                Real.exp
                  (-((S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) / 2)) := by
            rw [noiseDensR, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS]
            simp only [c₀, sub_zero, mul_inv]
          have hden_pos' : 0 < (c₀ / 4) * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) := by
            positivity
          calc
            noiseDensR m n S hS A y h / fyPDFR m n S hS A g y ≤
                noiseDensR m n S hS A y h /
                  ((c₀ / 4) * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2))) :=
              div_le_div_of_nonneg_left (noiseDensR_pos m n S hS A y h).le hden_pos' hden_lb
            _ =
                4 *
                  Real.exp
                    (-((S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) / 2 -
                        β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2)) :=
              by
              rw [hnum]
              have hdiv :
                c₀ *
                      Real.exp
                        (-((S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) / 2)) /
                    ((c₀ / 4) * Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2))) =
                  4 *
                    (Real.exp
                        (-((S⁻¹ *ᵥ (y.ofLp - A.mulVec h.ofLp)) ⬝ᵥ (y.ofLp - A.mulVec h.ofLp) / 2)) /
                      Real.exp (-(β * (‖y‖ + ‖A_clm‖ * R) ^ 2 / 2))) := by
                field_simp [hc₀_pos.ne']
              rw [hdiv, ← Real.exp_sub]
              congr 2; ring
            _ ≤ 4 * Real.exp (-(c * ‖obsProj m n A h‖ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              simp only [c]
              linarith
        have htail :
          ‖obsProj m n A h‖ * (noiseDensR m n S hS A y h / fyPDFR m n S hS A g y) ≤ C_tail := by
          calc
            ‖obsProj m n A h‖ * (noiseDensR m n S hS A y h / fyPDFR m n S hS A g y) ≤
                ‖obsProj m n A h‖ * (4 * Real.exp (-(c * ‖obsProj m n A h‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left hratio_le (norm_nonneg _)
            _ = 4 * (‖obsProj m n A h‖ * Real.exp (-(c * ‖obsProj m n A h‖ ^ 2))) := by ring
            _ ≤ 4 * (1 / (2 * Real.sqrt c)) :=
              mul_le_mul_of_nonneg_left (mul_exp_neg_sq_le hc_pos (norm_nonneg _)) (by norm_num)
            _ = C_tail := by
              simp only [C_tail]; ring
        have hrew :
          w h * ‖obsProj m n A h‖ =
            (‖obsProj m n A h‖ * (noiseDensR m n S hS A y h / fyPDFR m n S hS A g y)) * g h := by
          simp only [w]; ring
        have h2 : w h * ‖obsProj m n A h‖ ≤ C_tail * g h := by
          rw [hrew]
          exact mul_le_mul_of_nonneg_right htail (hg.1 h)
        linarith [mul_nonneg hM_nonneg (hw_nonneg h)]
    have hnorm_int : Integrable (fun h => ‖w h • obsProj m n A h‖) volume := by
      have hint_p : Integrable (fun h => w h • obsProj m n A h) volume := by
        simpa [w, map_smul] using (obsProj m n A).integrable_comp hint
      exact hint_p.norm
    have hrhs_int : Integrable (fun h => M * w h + C_tail * g h) volume :=
      (hw_int.const_mul M).add ((integrable_of_isPdf hg).const_mul C_tail)
    calc
      ‖obsProj m n A (cmeR m n S hS A g y)‖ = ‖∫ h, w h • obsProj m n A h ∂volume‖ := by rw [hcomm]
      _ ≤ ∫ h, ‖w h • obsProj m n A h‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ h, (M * w h + C_tail * g h) ∂volume := integral_mono hnorm_int hrhs_int hpw
      _ = M * (∫ h, w h ∂volume) + C_tail * (∫ h, g h ∂volume) := by
        rw [integral_add (hw_int.const_mul M) ((integrable_of_isPdf hg).const_mul C_tail),
          integral_const_mul, integral_const_mul]
      _ = M + C_tail := by rw [hw_one, hg.2, mul_one, mul_one]
      _ = κ * ‖y‖ + C := hMC
  · -- Non-integrable case: `cmeR` is `0`.
    have hcme0 : cmeR m n S hS A g y = 0 := integral_undef hint
    rw [hcme0, map_zero, norm_zero]
    positivity

/-- **Step 4 (`cme_obs_linear_bound_R`)**: uniform-in-`K` linear growth bound on the observable
projection `P_∥ ĥ^{(K)}(y)` (and `P_∥ ĥ(y)`), requiring no moment assumptions on `fhK`. -/
theorem cme_obs_linear_bound_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    ∃ (K₀ : ℕ) (κ C : ℝ),
      0 < κ ∧
        0 < C ∧
        (∀ y : EuclideanSpace ℝ (Fin m), ‖obsProj m n A (cmeR m n S hS A fh y)‖ ≤ κ * ‖y‖ + C) ∧
        (∀ K ≥ K₀,
          ∀ y : EuclideanSpace ℝ (Fin m),
            ‖obsProj m n A (cmeR m n S hS A (fhK K) y)‖ ≤ κ * ‖y‖ + C) := by
  obtain ⟨R, hR_pos, hR_mass⟩ := exists_ball_mass_ge_half fh hfhpdf
  obtain ⟨κ, C, hκ_pos, hC_pos, hbound⟩ := cme_obs_linear_bound_of_ball_mass m n S hS A R hR_pos
  obtain ⟨K₀, hK₀⟩ := hw (1 / 4) (by norm_num)
  refine ⟨K₀, κ, C, hκ_pos, hC_pos, ?_, ?_⟩
  · exact hbound fh hfhpdf (by linarith)
  · intro K hK
    have hdiff_aem :
      AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin n) => |fh h - fhK K h|) volume :=
      ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.sub
          (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable).norm
    have hlint_le :
      ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |fh h - fhK K h| ∂volume <
        ENNReal.ofReal (1 / 4) := by
      refine lt_of_le_of_lt ?_ (hK₀ K hK)
      refine lintegral_mono fun h => ENNReal.ofReal_le_ofReal ?_
      have : 1 * |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
      linarith
    have hdiff_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) => |fh h - fhK K h|) volume := by
      refine ⟨hdiff_aem, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => abs_nonneg _)]
      exact lt_trans hlint_le ENNReal.ofReal_lt_top
    have hL1_le : ∫ h : EuclideanSpace ℝ (Fin n), |fh h - fhK K h| ∂volume ≤ 1 / 4 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le.le
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h1
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun h => abs_nonneg _)
          hdiff_aem]
      exact h1
    have hball_K : (1 / 4 : ℝ) ≤ ∫ h in Metric.closedBall 0 R, fhK K h ∂volume := by
      have hsub :
        ∫ h in Metric.closedBall 0 R, (fh h - fhK K h) ∂volume =
          (∫ h in Metric.closedBall 0 R, fh h ∂volume) -
            (∫ h in Metric.closedBall 0 R, fhK K h ∂volume) :=
        integral_sub (integrable_of_isPdf hfhpdf).integrableOn
          (integrable_of_isPdf (hfhKpdf K)).integrableOn
      have hsub_le : ∫ h in Metric.closedBall 0 R, (fh h - fhK K h) ∂volume ≤ 1 / 4 := by
        calc
          ∫ h in Metric.closedBall 0 R, (fh h - fhK K h) ∂volume ≤
              ∫ h in Metric.closedBall 0 R, |fh h - fhK K h| ∂volume :=
            setIntegral_mono_on
              ((integrable_of_isPdf hfhpdf).sub (integrable_of_isPdf (hfhKpdf K))).integrableOn
              hdiff_int.integrableOn measurableSet_closedBall (fun h _ => le_abs_self _)
          _ ≤ ∫ h, |fh h - fhK K h| ∂volume :=
            setIntegral_le_integral hdiff_int (Filter.Eventually.of_forall fun h => abs_nonneg _)
          _ ≤ 1 / 4 := hL1_le
      linarith
    exact hbound (fhK K) (hfhKpdf K) hball_K

--
-- Step 5: Observation law `obsLaw` and its finite `q`-th moments
--

/-- For a prior PDF `fh`, `obsLaw` is a probability measure. -/
public theorem isProbabilityMeasure_obsLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    IsProbabilityMeasure (obsLaw m n S hS A fh) := by
  have hpdf := isPdf_fyPDFR m n S hS A fh hfhpdf
  refine ⟨?_⟩
  rw [obsLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [←
    ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hpdf)
      (Filter.Eventually.of_forall hpdf.1),
    hpdf.2, ENNReal.ofReal_one]

/-- Pointwise bound `t^q * exp (-c * t²) ≤ (1 / (2 * √(c / q)))^q` for `q ≥ 1`, `c > 0`, `t ≥ 0`. -/
theorem pow_mul_exp_neg_sq_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) {q : ℕ} (hq : 1 ≤ q) :
    t ^ q * Real.exp (-(c * t ^ 2)) ≤ (1 / (2 * Real.sqrt (c / q))) ^ q := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have hcq_pos : 0 < c / q := div_pos hc hq_pos
  have hexp : Real.exp (-(c * t ^ 2)) = Real.exp (-((c / q) * t ^ 2)) ^ q := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hq_pos.ne']
  rw [hexp, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_exp_neg_sq_le hcq_pos ht) q

/-- Any centered multivariate Gaussian PDF with positive definite covariance `S` has finite
`q`-th moment (`q ≥ 1`). -/
theorem integrable_norm_pow_multivariateGaussianPDF (m : ℕ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) {q : ℕ} (hq : 1 ≤ q) :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin m) =>
        ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z)
      volume := by
  obtain ⟨α, hα_pos, hα⟩ := posDef_quadForm_ge m S⁻¹ hS.inv
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  -- Compare against the isotropic Gaussian with covariance `(2 / α) • 1`.
  set S_iso : Matrix (Fin m) (Fin m) ℝ := (2 / α) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hS_iso : S_iso.PosDef := by
    have h2α : 0 < (2 : ℝ) / α := by positivity
    exact Matrix.PosDef.smul Matrix.PosDef.one h2α
  set c_iso : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S_iso.det)⁻¹
  have hc_iso_pos : 0 < c_iso := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt S_iso.det := Real.sqrt_pos.mpr hS_iso.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  have hS_iso_inv : S_iso⁻¹ = (α / 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hmul : S_iso * ((α / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
      simp only [S_iso, Matrix.mul_smul, mul_one, smul_smul]
      have : (α / 2) * (2 / α) = 1 := by field_simp [hα_pos.ne']
      rw [this, one_smul]
    exact Matrix.inv_eq_right_inv hmul
  have hiso_int :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin m) => multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso z)
      volume := by
    have h1 :
      ∫ z : EuclideanSpace ℝ (Fin m),
          multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso z ∂volume =
        1 := by
      simpa using integral_multivariateGaussianPDF_one m (0 : EuclideanSpace ℝ (Fin m)) S_iso hS_iso
    exact
      Integrable.of_integral_ne_zero
        (by
          rw [h1]; norm_num)
  set C_q : ℝ := (1 / (2 * Real.sqrt ((α / 4) / q))) ^ q
  have hC_q_pos : 0 < C_q := by positivity
  set K_dom : ℝ := c₀ * C_q / c_iso
  have hdom_int :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin m) =>
        K_dom * multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso z)
      volume :=
    hiso_int.const_mul K_dom
  have haesm :
    AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin m) =>
        ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z)
      volume :=
    ((continuous_norm.pow q).mul
        (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS)).aestronglyMeasurable
  refine Integrable.mono' hdom_int haesm (Filter.Eventually.of_forall fun z => ?_)
  have hnonneg : 0 ≤ multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z := by
    rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
    exact mul_nonneg hc₀_pos.le (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z) q) hnonneg)]
  have hquad_ge : α * ‖z‖ ^ 2 ≤ (S⁻¹ *ᵥ z.ofLp) ⬝ᵥ z.ofLp := by
    rw [euclidean_norm_sq_eq_dotProduct]
    exact hα z.ofLp
  have hpdf_le :
    multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z ≤
      c₀ * Real.exp (-(α / 4 * ‖z‖ ^ 2)) * Real.exp (-(α / 4 * ‖z‖ ^ 2)) := by
    rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
    simp only [sub_zero]
    change c₀ * Real.exp (-((S⁻¹ *ᵥ z.ofLp) ⬝ᵥ z.ofLp / 2)) ≤ _
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
    linarith
  have hiso_eq :
    multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso z =
      c_iso * Real.exp (-(α / 4 * ‖z‖ ^ 2)) := by
    rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S_iso hS_iso z]
    simp only [sub_zero, hS_iso_inv, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
      smul_eq_mul, ← euclidean_norm_sq_eq_dotProduct z]
    change c_iso * Real.exp (-(α / 2 * ‖z‖ ^ 2 / 2)) = c_iso * Real.exp (-(α / 4 * ‖z‖ ^ 2))
    congr 2; ring
  have hpow_le : ‖z‖ ^ q * Real.exp (-(α / 4 * ‖z‖ ^ 2)) ≤ C_q :=
    pow_mul_exp_neg_sq_le (by positivity) (norm_nonneg z) hq
  calc
    ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z ≤
        ‖z‖ ^ q * (c₀ * Real.exp (-(α / 4 * ‖z‖ ^ 2)) * Real.exp (-(α / 4 * ‖z‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left hpdf_le (pow_nonneg (norm_nonneg z) q)
    _ = c₀ * (‖z‖ ^ q * Real.exp (-(α / 4 * ‖z‖ ^ 2))) * Real.exp (-(α / 4 * ‖z‖ ^ 2)) := by ring
    _ ≤ c₀ * C_q * Real.exp (-(α / 4 * ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc₀_pos.le) (Real.exp_pos _).le
    _ = K_dom * (c_iso * Real.exp (-(α / 4 * ‖z‖ ^ 2))) := by
      simp only [K_dom]; field_simp [hc_iso_pos.ne']
    _ = K_dom * multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso z := by rw [hiso_eq]

/-- Elementary inequality `(a + b)^q ≤ 2^q * (a^q + b^q)` for `a, b ≥ 0`. -/
theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc
    (a + b) ^ q ≤ (2 * max a b) ^ q := pow_le_pow_left₀ (by linarith) h1 q
    _ = 2 ^ q * (max a b) ^ q := mul_pow 2 (max a b) q
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [pow_nonneg ha q]
      · rw [max_eq_left hba]; linarith [pow_nonneg hb q]

/-- **Step 5 (`integrable_norm_pow_obsLaw`)**: if the limit prior `fh` has finite `q`-th moment
(`q ≥ 1`), then `y ↦ ‖y‖^q` is integrable under `obsLaw`. -/
theorem integrable_norm_pow_obsLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) {q : ℕ}
    (hq : 1 ≤ q) (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * fh h) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ q) (obsLaw m n S hS A fh) := by
  set A_lin := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
  set A_clm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := A_lin.toContinuousLinearMap
  have haesm :
    AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ q) (obsLaw m n S hS A fh) :=
    (continuous_norm.pow q).aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun y => pow_nonneg (norm_nonneg y) q)]
  have hfy_meas : Measurable (fyPDFR m n S hS A fh) := (fy_cont_R m n S hS A fh hfhpdf).measurable
  rw [obsLaw,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun y => ENNReal.ofReal (fyPDFR m n S hS A fh y))
      (g := fun y => ENNReal.ofReal (‖y‖ ^ q)) hfy_meas.ennreal_ofReal.aemeasurable
      ((continuous_norm.pow q).measurable.ennreal_ofReal).aemeasurable]
  -- Bound the Gaussian `q`-th moment `M_q`.
  have hMq_int := integrable_norm_pow_multivariateGaussianPDF m S hS hq
  set M_q : ℝ :=
    ∫ z : EuclideanSpace ℝ (Fin m),
      ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z ∂volume
  have hMq_lint :
    ∫⁻ z : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (‖z‖ ^ q) *
          ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z) ∂volume =
      ENNReal.ofReal M_q := by
    have hnn : ∀ z, 0 ≤ ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z := by
      intro z
      refine mul_nonneg (pow_nonneg (norm_nonneg z) q) ?_
      rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    have hrew :
      (fun z : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (‖z‖ ^ q) *
            ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z)) =
        fun z => ENNReal.ofReal (‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z) :=
      funext fun z => (ENNReal.ofReal_mul (pow_nonneg (norm_nonneg z) q)).symm
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hMq_int (Filter.Eventually.of_forall hnn)]
  -- Joint `AEMeasurable` for Tonelli.
  have hnd_meas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        noiseDensR m n S hS A p.1 p.2) := by
    have heq :
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A p.1 p.2) =
        (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS) ∘
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
            p.1 + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) p.2) :=
      funext fun p => noiseDensR_eq m n S hS A p.1 p.2
    rw [heq]
    exact
      (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
        (measurable_fst.add
          ((LinearMap.continuous_of_finiteDimensional
                (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A))).measurable.comp
            measurable_snd))
  have hf_aem :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => fh p.2)
      (volume.prod volume) :=
    (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (‖p.1‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A p.1 p.2 * fh p.2))
      (volume.prod volume) :=
    (((continuous_norm.pow q).measurable.comp measurable_fst).ennreal_ofReal.aemeasurable).mul
      ((hnd_meas.aemeasurable.mul hf_aem).ennreal_ofReal)
  -- Express `ofReal (fyPDFR y)` as a `lintegral`.
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hfy_lint :
    ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFR m n S hS A fh y) =
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDensR m n S hS A y h * fh h) ∂volume := by
    intro y
    have hpos : ∀ h, 0 ≤ noiseDensR m n S hS A y h * fh h := fun h =>
      mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h)
    have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * fh h) volume :=
      ((aemeasurable_noiseDensR m n S hS A y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hinteg : Integrable (fun h => noiseDensR m n S hS A y h * fh h) volume := by
      refine
        Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
          (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
      exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hfhpdf.1 h)
    exact ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hpos)
  -- Inner bound for each fixed `h`.
  have hinner :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume ≤
        ENNReal.ofReal (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) := by
    intro h
    have hpw :
      ∀ y : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h) ≤
          ENNReal.ofReal (2 ^ q) *
              (ENNReal.ofReal (‖y - A_clm h‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h)) +
            ENNReal.ofReal (2 ^ q * (‖A_clm‖ ^ q * ‖h‖ ^ q)) *
              ENNReal.ofReal (noiseDensR m n S hS A y h) := by
      intro y
      have htri : ‖y‖ ≤ ‖y - A_clm h‖ + ‖A_clm‖ * ‖h‖ := by
        calc
          ‖y‖ = ‖(y - A_clm h) + A_clm h‖ := by abel_nf
          _ ≤ ‖y - A_clm h‖ + ‖A_clm h‖ := norm_add_le _ _
          _ ≤ ‖y - A_clm h‖ + ‖A_clm‖ * ‖h‖ := by linarith [A_clm.le_opNorm h]
      have hpow : ‖y‖ ^ q ≤ 2 ^ q * (‖y - A_clm h‖ ^ q + ‖A_clm‖ ^ q * ‖h‖ ^ q) := by
        calc
          ‖y‖ ^ q ≤ (‖y - A_clm h‖ + ‖A_clm‖ * ‖h‖) ^ q := pow_le_pow_left₀ (norm_nonneg y) htri q
          _ ≤ 2 ^ q * (‖y - A_clm h‖ ^ q + (‖A_clm‖ * ‖h‖) ^ q) :=
            add_pow_le_two_pow_mul (norm_nonneg _) (by positivity) q
          _ = 2 ^ q * (‖y - A_clm h‖ ^ q + ‖A_clm‖ ^ q * ‖h‖ ^ q) := by rw [mul_pow]
      have hnd_nn : 0 ≤ noiseDensR m n S hS A y h := (noiseDensR_pos m n S hS A y h).le
      calc
        ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h) =
            ENNReal.ofReal (‖y‖ ^ q * noiseDensR m n S hS A y h) :=
          (ENNReal.ofReal_mul (pow_nonneg (norm_nonneg y) q)).symm
        _ ≤
            ENNReal.ofReal
              (2 ^ q * (‖y - A_clm h‖ ^ q * noiseDensR m n S hS A y h) +
                (2 ^ q * (‖A_clm‖ ^ q * ‖h‖ ^ q)) * noiseDensR m n S hS A y h) :=
          by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right hpow hnd_nn
          linarith
        _ =
            ENNReal.ofReal (2 ^ q) *
                (ENNReal.ofReal (‖y - A_clm h‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h)) +
              ENNReal.ofReal (2 ^ q * (‖A_clm‖ ^ q * ‖h‖ ^ q)) *
                ENNReal.ofReal (noiseDensR m n S hS A y h) :=
          by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) q),
            ENNReal.ofReal_mul (by positivity)]
    have hshift :
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (‖y - A_clm h‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume =
        ENNReal.ofReal M_q := by
      let φ : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun z =>
        ENNReal.ofReal (‖z‖ ^ q) * ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z)
      have heq_fn :
        (fun y : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal (‖y - A_clm h‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h)) =
          fun y => φ (y + (-A_clm h)) := by
        funext y
        have harg : WithLp.toLp 2 (y.ofLp - A.mulVec h.ofLp) = y + (-A_clm h) := by
          ext i; simp [A_clm, A_lin, sub_eq_add_neg]
        dsimp only [φ, noiseDensR]
        rw [harg, sub_eq_add_neg]
      rw [heq_fn, lintegral_add_right_eq_self φ (-A_clm h), hMq_lint]
    have hmeas1 :
      Measurable
        (fun y : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (2 ^ q) *
            (ENNReal.ofReal (‖y - A_clm h‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h))) :=
      measurable_const.mul
        ((((continuous_id.sub continuous_const).norm.pow q).measurable.ennreal_ofReal).mul
          ((hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal))
    have hMq_nn : 0 ≤ M_q :=
      integral_nonneg fun z => by
        refine mul_nonneg (pow_nonneg (norm_nonneg z) q) ?_
        rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
    calc
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume ≤
          ∫⁻ y : EuclideanSpace ℝ (Fin m),
            (ENNReal.ofReal (2 ^ q) *
                (ENNReal.ofReal (‖y - A_clm h‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h)) +
              ENNReal.ofReal (2 ^ q * (‖A_clm‖ ^ q * ‖h‖ ^ q)) *
                ENNReal.ofReal (noiseDensR m n S hS A y h)) ∂volume :=
        lintegral_mono hpw
      _ =
          ENNReal.ofReal (2 ^ q) * ENNReal.ofReal M_q +
            ENNReal.ofReal (2 ^ q * (‖A_clm‖ ^ q * ‖h‖ ^ q)) * 1 :=
        by
        rw [lintegral_add_left hmeas1, lintegral_const_mul, lintegral_const_mul, hshift,
          lintegral_noiseDensR_one m n S hS A h]
        · exact (hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        · exact
            (((continuous_id.sub continuous_const).norm.pow q).measurable.ennreal_ofReal).mul
              ((hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
      _ = ENNReal.ofReal (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) := by
        rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ←
          ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  -- Conclude via Tonelli.
  have hdom_h :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) * fh h)
      volume := by
    have heq :
      (fun h : EuclideanSpace ℝ (Fin n) => (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) * fh h) =
        fun h => (2 ^ q * M_q) * fh h + (2 ^ q * ‖A_clm‖ ^ q) * (‖h‖ ^ q * fh h) := by
      funext h; ring
    rw [heq]
    exact ((integrable_of_isPdf hfhpdf).const_mul _).add (hfmom.const_mul _)
  have hdom_nn :
    ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) * fh h := by
    intro h
    have hMq_nn : 0 ≤ M_q :=
      integral_nonneg fun z => by
        refine mul_nonneg (pow_nonneg (norm_nonneg z) q) ?_
        rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
        exact mul_nonneg (by positivity) (Real.exp_pos _).le
    exact mul_nonneg (by positivity) (hfhpdf.1 h)
  calc
    ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (fyPDFR m n S hS A fh y) * ENNReal.ofReal (‖y‖ ^ q) ∂volume =
        ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (‖y‖ ^ q) *
            ∫⁻ h : EuclideanSpace ℝ (Fin n),
              ENNReal.ofReal (noiseDensR m n S hS A y h * fh h) ∂volume ∂volume :=
      by
      refine lintegral_congr fun y => ?_
      rw [mul_comm, hfy_lint y]
    _ =
        ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ∫⁻ h : EuclideanSpace ℝ (Fin n),
            ENNReal.ofReal (‖y‖ ^ q) *
              ENNReal.ofReal (noiseDensR m n S hS A y h * fh h) ∂volume ∂volume :=
      by
      refine lintegral_congr fun y => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ =
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ∫⁻ y : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal (‖y‖ ^ q) *
              ENNReal.ofReal (noiseDensR m n S hS A y h * fh h) ∂volume ∂volume :=
      lintegral_lintegral_swap hprod_aem
    _ =
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          (∫⁻ y : EuclideanSpace ℝ (Fin m),
              ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume) *
            ENNReal.ofReal (fh h) ∂volume :=
      by
      refine lintegral_congr fun h => ?_
      have hfac :
        (fun y : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h * fh h)) =
          fun y =>
          (ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensR m n S hS A y h)) *
            ENNReal.ofReal (fh h) := by
        funext y
        rw [ENNReal.ofReal_mul (noiseDensR_pos m n S hS A y h).le, mul_assoc]
      rw [hfac, lintegral_mul_const]
      exact
        ((continuous_norm.pow q).measurable.ennreal_ofReal).mul
          ((hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
    _ ≤
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) * ENNReal.ofReal (fh h) ∂volume :=
      lintegral_mono fun h => mul_le_mul_left (hinner h) _
    _ =
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal ((2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) * fh h) ∂volume :=
      by
      refine lintegral_congr fun h => ?_
      have hMq_nn : 0 ≤ M_q :=
        integral_nonneg fun z => by
          refine mul_nonneg (pow_nonneg (norm_nonneg z) q) ?_
          rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
          exact mul_nonneg (by positivity) (Real.exp_pos _).le
      exact (ENNReal.ofReal_mul (by positivity)).symm
    _ =
        ENNReal.ofReal
          (∫ h : EuclideanSpace ℝ (Fin n),
            (2 ^ q * (M_q + ‖A_clm‖ ^ q * ‖h‖ ^ q)) * fh h ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hdom_h (Filter.Eventually.of_forall hdom_nn)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

--
-- Step 6: Dominated convergence — L¹(P), L²(P), and L^q(P) convergence
--

/-- **Step 6 (general `L^q(P)` form)**: for any `1 ≤ q < ∞`, if the limit prior `fh` has finite
`q`-th moment (`∫ ‖h‖^q fh < ∞`), then the observable projection `P_∥ ĥ^{(K)}` converges to
`P_∥ ĥ` in `L^q(obsLaw)` — with no moment assumptions on `fhK`. -/
theorem cme_obs_Lpow_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    {q : ℕ} (hq : 1 ≤ q)
    (hfmom_q : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * fh h) volume) :
    Tendsto
      (fun K =>
        ∫ y,
          ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^
            q ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  obtain ⟨K₀, κ, C, hκ_pos, hC_pos, hbound_fh, hbound_fhK⟩ :=
    cme_obs_linear_bound_R m n S hS A fh hfhpdf fhK hfhKpdf hw
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  let F : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun K y =>
    ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^ q
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun y => 2 ^ q * ((2 * κ) ^ q * ‖y‖ ^ q + (2 * C) ^ q)
  have hbound_int : Integrable bound (obsLaw m n S hS A fh) := by
    have hpow_int := integrable_norm_pow_obsLaw m n S hS A fh hfhpdf hq hfmom_q
    exact
      ((hpow_int.const_mul ((2 * κ) ^ q)).add (integrable_const ((2 * C) ^ q))).const_mul (2 ^ q)
  have htend_shift : Tendsto (fun k => ∫ y, F (k + K₁) y ∂(obsLaw m n S hS A fh)) atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLaw m n S hS A fh) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have hk_mom : K_mom ≤ k + K₁ := le_trans (le_max_right K₀ K_mom) (Nat.le_add_left K₁ k)
      have hc1 : Continuous (fun y => cmeR m n S hS A (fhK (k + K₁)) y) :=
        continuous_cmeR m n S hS A (fhK (k + K₁)) (hfhKpdf (k + K₁)) (hK_mom (k + K₁) hk_mom)
      have hc2 : Continuous (fun y => cmeR m n S hS A fh y) :=
        continuous_cmeR m n S hS A fh hfhpdf hfmom
      exact (((obsProj m n A).continuous.comp (hc1.sub hc2)).norm.pow q).aestronglyMeasurable
    · intro k
      have hk₀ : K₀ ≤ k + K₁ := le_trans (le_max_left K₀ K_mom) (Nat.le_add_left K₁ k)
      refine Filter.Eventually.of_forall fun y => ?_
      have hnn : 0 ≤ F (k + K₁) y := pow_nonneg (norm_nonneg _) q
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hlin :
        ‖obsProj m n A (cmeR m n S hS A (fhK (k + K₁)) y - cmeR m n S hS A fh y)‖ ≤
          (2 * κ) * ‖y‖ + 2 * C := by
        rw [map_sub]
        have h1 := hbound_fhK (k + K₁) hk₀ y
        have h2 := hbound_fh y
        linarith [norm_sub_le (obsProj m n A (cmeR m n S hS A (fhK (k + K₁)) y))
            (obsProj m n A (cmeR m n S hS A fh y))]
      calc
        F (k + K₁) y ≤ ((2 * κ) * ‖y‖ + 2 * C) ^ q := pow_le_pow_left₀ (norm_nonneg _) hlin q
        _ ≤ 2 ^ q * (((2 * κ) * ‖y‖) ^ q + (2 * C) ^ q) :=
          add_pow_le_two_pow_mul (by positivity) (by positivity) q
        _ = bound y := by simp only [bound, mul_pow]
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw y
      have hpt_shift :
        Tendsto (fun k => cmeR m n S hS A (fhK (k + K₁)) y) atTop (𝓝 (cmeR m n S hS A fh y)) :=
        hpt.comp (tendsto_add_atTop_nat K₁)
      have hsub :
        Tendsto (fun k => cmeR m n S hS A (fhK (k + K₁)) y - cmeR m n S hS A fh y) atTop (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr hpt_shift
      have hproj :
        Tendsto (fun k => obsProj m n A (cmeR m n S hS A (fhK (k + K₁)) y - cmeR m n S hS A fh y))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using
          ((obsProj m n A).continuous.tendsto 0).comp hsub
      have hnorm :
        Tendsto (fun k => ‖obsProj m n A (cmeR m n S hS A (fhK (k + K₁)) y - cmeR m n S hS A fh y)‖)
          atTop (𝓝 0) := by
        simpa only [norm_zero] using hproj.norm
      have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
      simpa only [F, zero_pow hq_ne] using hnorm.pow q
  exact (tendsto_add_atTop_iff_nat K₁).mp htend_shift

/-- **Step 6 (`cme_obs_L1_R`)**: convergence in expectation (`L¹(P)`) of the observable projection
`P_∥ ĥ^{(K)} → P_∥ ĥ`, requiring only `hfmom` (no moment assumptions on `fhK`). -/
public theorem cme_obs_L1_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K =>
        ∫ y,
          ‖obsProj m n A
              (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  simpa using
    cme_obs_Lpow_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw (q := 1) le_rfl (by simpa using hfmom)

/-- **Step 6 (`cme_L1_R_of_injective`)**: convergence in expectation (`L¹(P)`) of the full CME
vector whenever `A.mulVec` is injective (square invertible or full-column-rank `A`), from `hfmom`
alone. -/
public theorem cme_L1_R_of_injective (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K => ∫ y, ‖cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y‖ ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  simpa only [obsProj_eq_self_of_injective m n A hA] using
    cme_obs_L1_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw

/-- **Bonus (`cme_L2_R_of_injective`)**: `L²(P)` convergence of the full CME vector whenever
`A.mulVec` is injective, from `∫ ‖h‖² fh < ∞` alone (no moment assumptions on `fhK`). -/
public theorem cme_L2_R_of_injective (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K => ∫ y, ‖cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y‖ ^ 2 ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  simpa only [obsProj_eq_self_of_injective m n A hA] using
    cme_obs_Lpow_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw (q := 2) (by norm_num) hfmom2

/-- **Bonus (`cme_obs_L2_R`)**: `L²(P)` convergence of the predicted observations
`A ĥ^{(K)} → A ĥ` for *arbitrary* rectangular `A`, from `∫ ‖h‖² fh < ∞` alone. -/
public theorem cme_obs_L2_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K =>
        ∫ y,
          ‖Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
                (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^
            2 ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  set A_lin := Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A
  set A_clm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := A_lin.toContinuousLinearMap
  have hobs :=
    cme_obs_Lpow_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw (q := 2) (by norm_num) hfmom2
  have hupper :
    Tendsto
      (fun K =>
        ‖A_clm‖ ^ 2 *
          ∫ y,
            ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^
              2 ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
    simpa using hobs.const_mul (‖A_clm‖ ^ 2)
  obtain ⟨K₀, κ, C, hκ_pos, hC_pos, hbound_fh, hbound_fhK⟩ :=
    cme_obs_linear_bound_R m n S hS A fh hfhpdf fhK hfhKpdf hw
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  have hle_ev :
    ∀ᶠ K in atTop,
      ∫ y, ‖A_lin (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^ 2 ∂(obsLaw m n S hS A fh) ≤
        ‖A_clm‖ ^ 2 *
          ∫ y,
            ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^
              2 ∂(obsLaw m n S hS A fh) := by
    refine Filter.eventually_atTop.mpr ⟨K₁, fun K hK => ?_⟩
    have hk₀ : K₀ ≤ K := le_trans (le_max_left K₀ K_mom) hK
    have hk_mom : K_mom ≤ K := le_trans (le_max_right K₀ K_mom) hK
    have hc1 := continuous_cmeR m n S hS A (fhK K) (hfhKpdf K) (hK_mom K hk_mom)
    have hc2 := continuous_cmeR m n S hS A fh hfhpdf hfmom
    have hrhs_int :
      Integrable (fun y => ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^ 2)
        (obsLaw m n S hS A fh) := by
      have hpow_int := integrable_norm_pow_obsLaw m n S hS A fh hfhpdf (q := 2) (by norm_num) hfmom2
      have hdom :=
        ((hpow_int.const_mul ((2 * κ) ^ 2)).add (integrable_const ((2 * C) ^ 2))).const_mul (2 ^ 2)
      refine
        Integrable.mono' hdom
          ((((obsProj m n A).continuous.comp (hc1.sub hc2)).norm.pow 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hlin :
        ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ≤
          (2 * κ) * ‖y‖ + 2 * C := by
        rw [map_sub]
        linarith [hbound_fhK K hk₀ y, hbound_fh y,
          norm_sub_le (obsProj m n A (cmeR m n S hS A (fhK K) y))
            (obsProj m n A (cmeR m n S hS A fh y))]
      calc
        ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^ 2 ≤
            ((2 * κ) * ‖y‖ + 2 * C) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlin 2
        _ ≤ 2 ^ 2 * (((2 * κ) * ‖y‖) ^ 2 + (2 * C) ^ 2) :=
          add_pow_le_two_pow_mul (by positivity) (by positivity) 2
        _ = 2 ^ 2 * ((2 * κ) ^ 2 * ‖y‖ ^ 2 + (2 * C) ^ 2) := by rw [mul_pow]
    have hpt :
      ∀ y : EuclideanSpace ℝ (Fin m),
        ‖A_lin (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^ 2 ≤
          ‖A_clm‖ ^ 2 * ‖obsProj m n A (cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y)‖ ^ 2 := by
      intro y
      set v := cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y
      have hnorm_eq : ‖A_lin v‖ = ‖A_clm (obsProj m n A v)‖ := by
        have hv : A_clm (obsProj m n A v) = A_lin v := toEuclideanLin_obsProj m n A v
        rw [hv]
      have hle : ‖A_lin v‖ ≤ ‖A_clm‖ * ‖obsProj m n A v‖ := by
        rw [hnorm_eq]; exact A_clm.le_opNorm _
      calc
        ‖A_lin v‖ ^ 2 ≤ (‖A_clm‖ * ‖obsProj m n A v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖A_clm‖ ^ 2 * ‖obsProj m n A v‖ ^ 2 := mul_pow _ _ 2
    rw [← integral_const_mul]
    exact
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
        (hrhs_int.const_mul _) (Filter.Eventually.of_forall hpt)
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun K => integral_nonneg fun y => sq_nonneg _) hle_ev

--
-- Part II: Joint law, excess-MSE identity, and asymptotic MSE optimality
--

/-- Joint measurability of `(h, y) ↦ noiseDensR m n S hS A y h`. -/
theorem measurable_noiseDensR_prod (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        noiseDensR m n S hS A p.2 p.1) := by
  have heq :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => noiseDensR m n S hS A p.2 p.1) =
      (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS) ∘
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
          p.2 + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) p.1) :=
    funext fun p => noiseDensR_eq m n S hS A p.2 p.1
  rw [heq]
  exact
    (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
      (measurable_snd.add
        ((LinearMap.continuous_of_finiteDimensional
              (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A))).measurable.comp
          measurable_fst))

/-- Joint `AEMeasurable` of the joint density `(h, y) ↦ fh h * noiseDensR m n S hS A y h`. -/
theorem aemeasurable_jointDensity (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        fh p.1 * noiseDensR m n S hS A p.2 p.1)
      (volume.prod volume) :=
  ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
    (measurable_noiseDensR_prod m n S hS A).aemeasurable

/-- The `H`-marginal of `jointLaw` has density `fh`. -/
theorem jointLaw_map_fst (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    (jointLaw m n S hS A fh).map Prod.fst =
      volume.withDensity (fun h => ENNReal.ofReal (fh h)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, jointLaw, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh p.1 * noiseDensR m n S hS A p.2 p.1))
      ((volume.restrict s).prod volume) :=
    ((aemeasurable_jointDensity m n S hS A fh hfhpdf).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).ennreal_ofReal
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := by
    ext p; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hprod_aem]
  refine lintegral_congr fun h => ?_
  have hfac :
    (fun y : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (fh h * noiseDensR m n S hS A y h)) =
      fun y => ENNReal.ofReal (fh h) * ENNReal.ofReal (noiseDensR m n S hS A y h) :=
    funext fun y => ENNReal.ofReal_mul (hfhpdf.1 h)
  rw [hfac, lintegral_const_mul, lintegral_noiseDensR_one m n S hS A h, mul_one]
  exact
    ((measurable_noiseDensR_prod m n S hS A).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal

/-- The `Y`-marginal of `jointLaw` is `obsLaw`. -/
theorem jointLaw_map_snd (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    (jointLaw m n S hS A fh).map Prod.snd = obsLaw m n S hS A fh := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht, jointLaw, obsLaw,
    withDensity_apply _ (measurable_snd ht), withDensity_apply _ ht]
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh p.1 * noiseDensR m n S hS A p.2 p.1))
      (volume.prod (volume.restrict t)) :=
    ((aemeasurable_jointDensity m n S hS A fh hfhpdf).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).ennreal_ofReal
  have hpre : Prod.snd ⁻¹' t = (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ t := by
    ext p; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hprod_aem]
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  refine lintegral_congr fun y => ?_
  have hpos : ∀ h, 0 ≤ noiseDensR m n S hS A y h * fh h := fun h =>
    mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h)
  have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * fh h) volume :=
    ((aemeasurable_noiseDensR m n S hS A y).mul
        (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hinteg : Integrable (fun h => noiseDensR m n S hS A y h * fh h) volume := by
    refine
      Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
    exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hfhpdf.1 h)
  rw [show fyPDFR m n S hS A fh y = ∫ h, noiseDensR m n S hS A y h * fh h ∂volume from rfl,
    ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hpos)]
  refine lintegral_congr fun h => by rw [mul_comm]

/-- `jointLaw` is a probability measure whenever `fh` is a PDF. -/
theorem isProbabilityMeasure_jointLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    IsProbabilityMeasure (jointLaw m n S hS A fh) := by
  have hobs : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  refine ⟨?_⟩
  have h :=
    congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin m)) => μ Set.univ)
      (jointLaw_map_snd m n S hS A fh hfhpdf)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
  exact h.trans hobs.measure_univ

/-- Conditional Jensen inequality for the posterior mean: `‖ĥ(y)‖² ≤ (∫ ‖h‖² n(y−Ah) f(h) dh)/p(y)`
for every `y ∈ ℝ^m` and every matrix `A` (no rank hypothesis needed). -/
theorem norm_sq_cmeR_le (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖cmeR m n S hS A fh y‖ ^ 2 ≤
      (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h) ∂volume) /
        fyPDFR m n S hS A fh y := by
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hden_pos : 0 < fyPDFR m n S hS A fh y := fy_pos_R m n S hS A fh hfhpdf y
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun h =>
    (noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y
  have hw_nn : ∀ h, 0 ≤ w h := fun h =>
    div_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h)) hden_pos.le
  have hnd_int : Integrable (fun h => noiseDensR m n S hS A y h * fh h) volume := by
    have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * fh h) volume :=
      ((aemeasurable_noiseDensR m n S hS A y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine
      Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hfhpdf.1 h)
  have hw_int : Integrable w volume := hnd_int.div_const (fyPDFR m n S hS A fh y)
  have hw_one : ∫ h, w h ∂volume = 1 := by
    show ∫ h, (noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y ∂volume = 1
    rw [integral_div]
    exact div_self hden_pos.ne'
  have hwn_int : Integrable (fun h => w h * ‖h‖) volume := by
    have hint :=
      (posterior_integrable_R m n S hS A fh hfhpdf y hfmom).norm.div_const (fyPDFR m n S hS A fh y)
    refine hint.congr (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h))]
    simp only [w]; ring
  have hw2_int : Integrable (fun h => w h * ‖h‖ ^ 2) volume := by
    have hpm : AEStronglyMeasurable (fun h => w h * ‖h‖ ^ 2) volume :=
      hw_int.aestronglyMeasurable.mul (continuous_norm.pow 2).aestronglyMeasurable
    refine
      Integrable.mono' (hfmom2.const_mul (c₀ / fyPDFR m n S hS A fh y)) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn h) (sq_nonneg _))]
    calc
      w h * ‖h‖ ^ 2 = (noiseDensR m n S hS A y h / fyPDFR m n S hS A fh y) * (‖h‖ ^ 2 * fh h) := by
        simp only [w]; ring
      _ ≤ (c₀ / fyPDFR m n S hS A fh y) * (‖h‖ ^ 2 * fh h) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (noiseDensR_le_const m n S hS A y h) hden_pos.le)
          (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))
  -- Apply `2 t ‖h‖ ≤ t² + ‖h‖²` with `t := ‖cmeR ... y‖` and integrate against `w`.
  set t : ℝ := ‖cmeR m n S hS A fh y‖
  have ht_le : t ≤ ∫ h, w h * ‖h‖ ∂volume := by
    calc
      t = ‖∫ h, w h • h ∂volume‖ := rfl
      _ ≤ ∫ h, ‖w h • h‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ h, w h * ‖h‖ ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn h)]
  have hamgm : 2 * t * (∫ h, w h * ‖h‖ ∂volume) ≤ t ^ 2 + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
    have hpt : ∀ h, 2 * t * (w h * ‖h‖) ≤ t ^ 2 * w h + w h * ‖h‖ ^ 2 := fun h => by
      nlinarith [sq_nonneg (t - ‖h‖), hw_nn h]
    calc
      2 * t * (∫ h, w h * ‖h‖ ∂volume) = ∫ h, 2 * t * (w h * ‖h‖) ∂volume := by
        rw [integral_const_mul]
      _ ≤ ∫ h, (t ^ 2 * w h + w h * ‖h‖ ^ 2) ∂volume :=
        integral_mono (hwn_int.const_mul (2 * t)) ((hw_int.const_mul (t ^ 2)).add hw2_int) hpt
      _ = t ^ 2 * (∫ h, w h ∂volume) + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
        rw [integral_add (hw_int.const_mul (t ^ 2)) hw2_int, integral_const_mul]
      _ = t ^ 2 + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by rw [hw_one, mul_one]
  have hsq_le : t ^ 2 ≤ ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
    have ht_nn : 0 ≤ t := norm_nonneg _
    nlinarith
  have hrhs_eq :
    ∫ h, w h * ‖h‖ ^ 2 ∂volume =
      (∫ h, ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h) ∂volume) / fyPDFR m n S hS A fh y := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [w]; ring
  rw [← hrhs_eq]
  exact hsq_le

/-- If `fh` has finite second moment, then the optimal CME `ĥ = cmeR ... fh` lies in `L²(obsLaw)`
for every matrix `A` (no rank hypothesis needed). -/
theorem integrable_norm_sq_cmeR_obsLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume) :
    Integrable (fun y => ‖cmeR m n S hS A fh y‖ ^ 2) (obsLaw m n S hS A fh) := by
  have haesm : AEStronglyMeasurable (fun y => ‖cmeR m n S hS A fh y‖ ^ 2) (obsLaw m n S hS A fh) :=
    ((continuous_cmeR m n S hS A fh hfhpdf hfmom).norm.pow 2).aestronglyMeasurable
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg _)]
  have hfy_meas : Measurable (fyPDFR m n S hS A fh) := (fy_cont_R m n S hS A fh hfhpdf).measurable
  have hcme_meas : Measurable (cmeR m n S hS A fh) := measurable_cmeR m n S hS A fh hfhpdf hfmom
  rw [obsLaw,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun y => ENNReal.ofReal (fyPDFR m n S hS A fh y))
      (g := fun y => ENNReal.ofReal (‖cmeR m n S hS A fh y‖ ^ 2))
      hfy_meas.ennreal_ofReal.aemeasurable
      ((hcme_meas.norm.pow_const 2).ennreal_ofReal).aemeasurable]
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hpt :
    ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFR m n S hS A fh y) * ENNReal.ofReal (‖cmeR m n S hS A fh y‖ ^ 2) ≤
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensR m n S hS A y h)) ∂volume := by
    intro y
    have hden_pos : 0 < fyPDFR m n S hS A fh y := fy_pos_R m n S hS A fh hfhpdf y
    have hle := norm_sq_cmeR_le m n S hS A fh hfhpdf hfmom hfmom2 y
    have hmul :
      fyPDFR m n S hS A fh y * ‖cmeR m n S hS A fh y‖ ^ 2 ≤
        ∫ h, ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h) ∂volume := by
      have := mul_le_mul_of_nonneg_left hle hden_pos.le
      rwa [mul_div_cancel₀ _ hden_pos.ne'] at this
    have hint : Integrable (fun h => ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h)) volume := by
      have hpm :
        AEStronglyMeasurable (fun h => ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h)) volume :=
        (continuous_norm.pow 2).aestronglyMeasurable.mul
          ((aemeasurable_noiseDensR m n S hS A y).mul
              (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine Integrable.mono' (hfmom2.const_mul c₀) hpm (Filter.Eventually.of_forall fun h => ?_)
      have hnn : 0 ≤ ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h) =
            noiseDensR m n S hS A y h * (‖h‖ ^ 2 * fh h) :=
          by ring
        _ ≤ c₀ * (‖h‖ ^ 2 * fh h) :=
          mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h)
            (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))
    calc
      ENNReal.ofReal (fyPDFR m n S hS A fh y) * ENNReal.ofReal (‖cmeR m n S hS A fh y‖ ^ 2) =
          ENNReal.ofReal (fyPDFR m n S hS A fh y * ‖cmeR m n S hS A fh y‖ ^ 2) :=
        (ENNReal.ofReal_mul hden_pos.le).symm
      _ ≤ ENNReal.ofReal (∫ h, ‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h) ∂volume) :=
        ENNReal.ofReal_le_ofReal hmul
      _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (noiseDensR m n S hS A y h * fh h)) ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun h =>
            mul_nonneg (sq_nonneg _) (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h)))
      _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensR m n S hS A y h)) ∂volume :=
        lintegral_congr fun h => by
          congr 1; ring
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (‖p.1‖ ^ 2 * (fh p.1 * noiseDensR m n S hS A p.2 p.1)))
      (volume.prod volume) :=
    (((continuous_norm.pow 2).measurable.comp measurable_fst).aemeasurable.mul
        (aemeasurable_jointDensity m n S hS A fh hfhpdf)).ennreal_ofReal
  calc
    ∫⁻ y,
          ENNReal.ofReal (fyPDFR m n S hS A fh y) *
            ENNReal.ofReal (‖cmeR m n S hS A fh y‖ ^ 2) ∂volume ≤
        ∫⁻ y, ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensR m n S hS A y h)) ∂volume ∂volume :=
      lintegral_mono hpt
    _ = ∫⁻ h, ∫⁻ y, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensR m n S hS A y h)) ∂volume ∂volume :=
      (lintegral_lintegral_swap hprod_aem).symm
    _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * fh h) ∂volume := by
      refine lintegral_congr fun h => ?_
      have hfac :
        (fun y : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensR m n S hS A y h))) =
          fun y =>
          ENNReal.ofReal (‖h‖ ^ 2 * fh h) * ENNReal.ofReal (noiseDensR m n S hS A y h) := by
        funext y
        rw [show
            ‖h‖ ^ 2 * (fh h * noiseDensR m n S hS A y h) =
              (‖h‖ ^ 2 * fh h) * noiseDensR m n S hS A y h
            by ring,
          ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      rw [hfac, lintegral_const_mul, lintegral_noiseDensR_one m n S hS A h, mul_one]
      exact
        ((measurable_noiseDensR_prod m n S hS A).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal
    _ = ENNReal.ofReal (∫ h, ‖h‖ ^ 2 * fh h ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hfmom2
          (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Orthogonality identity** (via direct Fubini on `jointLaw`): for any `g ∈ L²(obsLaw)`, the
error `ĥ(Y) − H` is orthogonal to `g(Y) − ĥ(Y)`. -/
theorem integral_inner_sub_cmeR_eq_zero (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hg_meas : AEStronglyMeasurable g (obsLaw m n S hS A fh))
    (hg_L2 : Integrable (fun y => ‖g y‖ ^ 2) (obsLaw m n S hS A fh)) :
    ∫ p,
        inner ℝ (g p.2 - cmeR m n S hS A fh p.2)
          (cmeR m n S hS A fh p.2 - p.1) ∂(jointLaw m n S hS A fh) =
      0 := by
  have hmap_fst := jointLaw_map_fst m n S hS A fh hfhpdf
  have hmap_snd := jointLaw_map_snd m n S hS A fh hfhpdf
  have hcme_L2 : Integrable (fun y => ‖cmeR m n S hS A fh y‖ ^ 2) (obsLaw m n S hS A fh) :=
    integrable_norm_sq_cmeR_obsLaw m n S hS A fh hfhpdf hfmom hfmom2
  have hcme_cont : Continuous (cmeR m n S hS A fh) := continuous_cmeR m n S hS A fh hfhpdf hfmom
  -- Lift `L²` integrability of `g`, `ĥ`, and `H` to `jointLaw`.
  have hg_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g p.2‖ ^ 2)
      (jointLaw m n S hS A fh) := by
    have h :=
      (integrable_map_measure (μ := jointLaw m n S hS A fh) (f := Prod.snd) (g := fun y =>
            ‖g y‖ ^ 2)
            (by
              rw [hmap_snd]; exact hg_L2.aestronglyMeasurable)
            measurable_snd.aemeasurable).mp
        (by rwa [hmap_snd])
    exact h
  have hcme_sq_j :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖cmeR m n S hS A fh p.2‖ ^ 2)
      (jointLaw m n S hS A fh) := by
    have h :=
      (integrable_map_measure (μ := jointLaw m n S hS A fh) (f := Prod.snd) (g := fun y =>
            ‖cmeR m n S hS A fh y‖ ^ 2)
            (by
              rw [hmap_snd]; exact hcme_L2.aestronglyMeasurable)
            measurable_snd.aemeasurable).mp
        (by rwa [hmap_snd])
    exact h
  have hH_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖p.1‖ ^ 2)
      (jointLaw m n S hS A fh) := by
    have hH_marg :
      Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2)
        (volume.withDensity (fun h => ENNReal.ofReal (fh h))) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => sq_nonneg _),
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun h => ENNReal.ofReal (fh h)) (g := fun h =>
          ENNReal.ofReal (‖h‖ ^ 2))
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          ((continuous_norm.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have heq :
        (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2)) =
          fun h => ENNReal.ofReal (‖h‖ ^ 2 * fh h) :=
        funext fun h => by rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ∫⁻ h, ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2) ∂volume < ⊤
      rw [heq, ←
        ofReal_integral_eq_lintegral_ofReal hfmom2
          (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      exact ENNReal.ofReal_lt_top
    have h :=
      (integrable_map_measure (μ := jointLaw m n S hS A fh) (f := Prod.fst) (g := fun h => ‖h‖ ^ 2)
            (by
              rw [hmap_fst]; exact hH_marg.aestronglyMeasurable)
            measurable_fst.aemeasurable).mp
        (by rwa [hmap_fst])
    exact h
  -- Rewrite the `jointLaw` integral as an iterated Lebesgue integral via `withDensity` + Fubini.
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh p.1 * noiseDensR m n S hS A p.2 p.1))
      (volume.prod volume) :=
    (aemeasurable_jointDensity m n S hS A fh hfhpdf).ennreal_ofReal
  have hg_aem_j :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => g p.2)
      (jointLaw m n S hS A fh) :=
    hg_meas.comp_quasiMeasurePreserving ⟨measurable_snd, by rw [hmap_snd]⟩
  have hinner_aem :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1))
      (jointLaw m n S hS A fh) := by
    have hu :
      AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
          g p.2 - cmeR m n S hS A fh p.2)
        (jointLaw m n S hS A fh) :=
      hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable
    have hv :
      AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
          cmeR m n S hS A fh p.2 - p.1)
        (jointLaw m n S hS A fh) :=
      (hcme_cont.comp continuous_snd).aestronglyMeasurable.sub continuous_fst.aestronglyMeasurable
    exact hu.inner hv
  have hinner_int_j :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1))
      (jointLaw m n S hS A fh) := by
    have hdom := (((hg_sq_j.add hcme_sq_j).const_mul 2).add ((hcme_sq_j.add hH_sq_j).const_mul 2))
    refine Integrable.mono' hdom hinner_aem (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have hcs :=
      abs_real_inner_le_norm (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1)
    have hamgm :
      ‖g p.2 - cmeR m n S hS A fh p.2‖ * ‖cmeR m n S hS A fh p.2 - p.1‖ ≤
        ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 + ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g p.2 - cmeR m n S hS A fh p.2‖ - ‖cmeR m n S hS A fh p.2 - p.1‖)]
    have h1 :
      ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 ≤ 2 * (‖g p.2‖ ^ 2 + ‖cmeR m n S hS A fh p.2‖ ^ 2) := by
      have := norm_sub_le (g p.2) (cmeR m n S hS A fh p.2)
      nlinarith [sq_nonneg (‖g p.2‖ - ‖cmeR m n S hS A fh p.2‖), norm_nonneg (g p.2),
        norm_nonneg (cmeR m n S hS A fh p.2), norm_nonneg (g p.2 - cmeR m n S hS A fh p.2)]
    have h2 :
      ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ≤ 2 * (‖cmeR m n S hS A fh p.2‖ ^ 2 + ‖p.1‖ ^ 2) := by
      have := norm_sub_le (cmeR m n S hS A fh p.2) p.1
      nlinarith [sq_nonneg (‖cmeR m n S hS A fh p.2‖ - ‖p.1‖), norm_nonneg (cmeR m n S hS A fh p.2),
        norm_nonneg p.1, norm_nonneg (cmeR m n S hS A fh p.2 - p.1)]
    change
      |inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1)| ≤
        2 * (‖g p.2‖ ^ 2 + ‖cmeR m n S hS A fh p.2‖ ^ 2) +
          2 * (‖cmeR m n S hS A fh p.2‖ ^ 2 + ‖p.1‖ ^ 2)
    linarith
  have hwd_eq :
    ∫ p,
        inner ℝ (g p.2 - cmeR m n S hS A fh p.2)
          (cmeR m n S hS A fh p.2 - p.1) ∂(jointLaw m n S hS A fh) =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        (fh p.1 * noiseDensR m n S hS A p.2 p.1) *
          inner ℝ (g p.2 - cmeR m n S hS A fh p.2)
            (cmeR m n S hS A fh p.2 - p.1) ∂(volume.prod volume) := by
    rw [jointLaw,
      integral_withDensity_eq_integral_toReal_smul₀ hprod_aem
        (Filter.Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hnn : 0 ≤ fh p.1 * noiseDensR m n S hS A p.2 p.1 :=
      mul_nonneg (hfhpdf.1 p.1) (noiseDensR_pos m n S hS A p.2 p.1).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  have hprod_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        (fh p.1 * noiseDensR m n S hS A p.2 p.1) *
          inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1))
      (volume.prod volume) := by
    have h :=
      (integrable_withDensity_iff_integrable_smul₀' hprod_aem
            (Filter.Eventually.of_forall fun p => ENNReal.ofReal_lt_top)).mp
        hinner_int_j
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hnn : 0 ≤ fh p.1 * noiseDensR m n S hS A p.2 p.1 :=
      mul_nonneg (hfhpdf.1 p.1) (noiseDensR_pos m n S hS A p.2 p.1).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  rw [hwd_eq, integral_prod_symm _ hprod_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  -- For every fixed `y`, the inner integral is `⟪g y - ĥ y, p(y) • ĥ y - p(y) • ĥ y⟫ = 0`.
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hnd_int : Integrable (fun h => noiseDensR m n S hS A y h * fh h) volume := by
    have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * fh h) volume :=
      ((aemeasurable_noiseDensR m n S hS A y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine
      Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hfhpdf.1 h)
  have hpost_int := posterior_integrable_R m n S hS A fh hfhpdf y hfmom
  have hvec_int :
    Integrable (fun h => (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h))
      volume := by
    have hrew :
      (fun h => (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h)) = fun h =>
        (noiseDensR m n S hS A y h * fh h) • cmeR m n S hS A fh y -
          (noiseDensR m n S hS A y h * fh h) • h := by
      funext h; rw [mul_comm (fh h), smul_sub]
    rw [hrew]
    exact (hnd_int.smul_const (cmeR m n S hS A fh y)).sub hpost_int
  have hvec_zero :
    ∫ h, (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h) ∂volume = 0 := by
    have hrew :
      (fun h => (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h)) = fun h =>
        (noiseDensR m n S hS A y h * fh h) • cmeR m n S hS A fh y -
          (noiseDensR m n S hS A y h * fh h) • h := by
      funext h; rw [mul_comm (fh h), smul_sub]
    rw [hrew, integral_sub (hnd_int.smul_const _) hpost_int, integral_smul_const]
    have hcme_eq := cmeR_eq_inv_smul_integral m n S hS A fh y
    have hden_ne : fyPDFR m n S hS A fh y ≠ 0 := (fy_pos_R m n S hS A fh hfhpdf y).ne'
    have hnum_eq :
      ∫ h, (noiseDensR m n S hS A y h * fh h) • h ∂volume =
        fyPDFR m n S hS A fh y • cmeR m n S hS A fh y := by
      rw [hcme_eq, smul_smul, mul_inv_cancel₀ hden_ne, one_smul]
    rw [hnum_eq]
    show
      fyPDFR m n S hS A fh y • cmeR m n S hS A fh y -
          fyPDFR m n S hS A fh y • cmeR m n S hS A fh y =
        0
    exact sub_self _
  have hpull :
    ∫ h,
        (fh h * noiseDensR m n S hS A y h) *
          inner ℝ (g y - cmeR m n S hS A fh y) (cmeR m n S hS A fh y - h) ∂volume =
      inner ℝ (g y - cmeR m n S hS A fh y)
        (∫ h, (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h) ∂volume) := by
    have hcomm := (innerSL ℝ (g y - cmeR m n S hS A fh y)).integral_comp_comm hvec_int
    calc
      ∫ h,
            (fh h * noiseDensR m n S hS A y h) *
              inner ℝ (g y - cmeR m n S hS A fh y) (cmeR m n S hS A fh y - h) ∂volume =
          ∫ h,
            innerSL ℝ (g y - cmeR m n S hS A fh y)
              ((fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h)) ∂volume :=
        by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only [innerSL_apply_apply, real_inner_smul_right]
      _ =
          innerSL ℝ (g y - cmeR m n S hS A fh y)
            (∫ h, (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h) ∂volume) :=
        hcomm
      _ =
          inner ℝ (g y - cmeR m n S hS A fh y)
            (∫ h, (fh h * noiseDensR m n S hS A y h) • (cmeR m n S hS A fh y - h) ∂volume) :=
        rfl
  dsimp only
  rw [hpull, hvec_zero, inner_zero_right]
  rfl

/-- **Excess-MSE identity**: for any `g ∈ L²(obsLaw)`,
`E‖g(Y) − H‖² = E‖g(Y) − ĥ(Y)‖² + E‖ĥ(Y) − H‖²`. -/
public theorem cme_excess_mse_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hg_meas : AEStronglyMeasurable g (obsLaw m n S hS A fh))
    (hg_L2 : Integrable (fun y => ‖g y‖ ^ 2) (obsLaw m n S hS A fh)) :
    ∫ p, ‖g p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh) =
      ∫ y, ‖g y - cmeR m n S hS A fh y‖ ^ 2 ∂(obsLaw m n S hS A fh) +
        ∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh) := by
  have hmap_fst := jointLaw_map_fst m n S hS A fh hfhpdf
  have hmap_snd := jointLaw_map_snd m n S hS A fh hfhpdf
  have hcme_L2 : Integrable (fun y => ‖cmeR m n S hS A fh y‖ ^ 2) (obsLaw m n S hS A fh) :=
    integrable_norm_sq_cmeR_obsLaw m n S hS A fh hfhpdf hfmom hfmom2
  have hcme_cont : Continuous (cmeR m n S hS A fh) := continuous_cmeR m n S hS A fh hfhpdf hfmom
  have hg_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g p.2‖ ^ 2)
      (jointLaw m n S hS A fh) :=
    (integrable_map_measure (μ := jointLaw m n S hS A fh) (f := Prod.snd) (g := fun y => ‖g y‖ ^ 2)
          (by
            rw [hmap_snd]; exact hg_L2.aestronglyMeasurable)
          measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hcme_sq_j :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖cmeR m n S hS A fh p.2‖ ^ 2)
      (jointLaw m n S hS A fh) :=
    (integrable_map_measure (μ := jointLaw m n S hS A fh) (f := Prod.snd) (g := fun y =>
          ‖cmeR m n S hS A fh y‖ ^ 2)
          (by
            rw [hmap_snd]; exact hcme_L2.aestronglyMeasurable)
          measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hH_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖p.1‖ ^ 2)
      (jointLaw m n S hS A fh) := by
    have hH_marg :
      Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2)
        (volume.withDensity (fun h => ENNReal.ofReal (fh h))) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => sq_nonneg _),
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun h => ENNReal.ofReal (fh h)) (g := fun h =>
          ENNReal.ofReal (‖h‖ ^ 2))
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          ((continuous_norm.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have heq :
        (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2)) =
          fun h => ENNReal.ofReal (‖h‖ ^ 2 * fh h) :=
        funext fun h => by rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ∫⁻ h, ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2) ∂volume < ⊤
      rw [heq, ←
        ofReal_integral_eq_lintegral_ofReal hfmom2
          (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      exact ENNReal.ofReal_lt_top
    exact
      (integrable_map_measure (μ := jointLaw m n S hS A fh) (f := Prod.fst) (g := fun h => ‖h‖ ^ 2)
            (by
              rw [hmap_fst]; exact hH_marg.aestronglyMeasurable)
            measurable_fst.aemeasurable).mp
        (by rwa [hmap_fst])
  have hg_aem_j :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => g p.2)
      (jointLaw m n S hS A fh) :=
    hg_meas.comp_quasiMeasurePreserving ⟨measurable_snd, by rw [hmap_snd]⟩
  have h1_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2)
      (jointLaw m n S hS A fh) := by
    refine
      Integrable.mono' ((hg_sq_j.add hcme_sq_j).const_mul 2)
        ((hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).norm.pow 2)
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sub_le (g p.2) (cmeR m n S hS A fh p.2)
    change ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 ≤ 2 * (‖g p.2‖ ^ 2 + ‖cmeR m n S hS A fh p.2‖ ^ 2)
    nlinarith [sq_nonneg (‖g p.2‖ - ‖cmeR m n S hS A fh p.2‖), norm_nonneg (g p.2),
      norm_nonneg (cmeR m n S hS A fh p.2), norm_nonneg (g p.2 - cmeR m n S hS A fh p.2)]
  have h2_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2)
      (jointLaw m n S hS A fh) := by
    refine
      Integrable.mono' ((hcme_sq_j.add hH_sq_j).const_mul 2)
        (((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub
              continuous_fst.aestronglyMeasurable).norm.pow
          2)
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sub_le (cmeR m n S hS A fh p.2) p.1
    change ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ≤ 2 * (‖cmeR m n S hS A fh p.2‖ ^ 2 + ‖p.1‖ ^ 2)
    nlinarith [sq_nonneg (‖cmeR m n S hS A fh p.2‖ - ‖p.1‖), norm_nonneg (cmeR m n S hS A fh p.2),
      norm_nonneg p.1, norm_nonneg (cmeR m n S hS A fh p.2 - p.1)]
  have hcross_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        2 * inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1))
      (jointLaw m n S hS A fh) := by
    refine
      Integrable.mono' (h1_int.add h2_int)
        ((((hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).inner
              ((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub
                continuous_fst.aestronglyMeasurable)).const_mul
          2))
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hcs :=
      abs_real_inner_le_norm (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1)
    change
      2 * |inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1)| ≤
        ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 + ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2
    nlinarith [sq_nonneg (‖g p.2 - cmeR m n S hS A fh p.2‖ - ‖cmeR m n S hS A fh p.2 - p.1‖)]
  have hexp :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g p.2 - p.1‖ ^ 2) = fun p =>
      (‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 +
          2 * inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1)) +
        ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 := by
    funext p
    have hsplit :
      g p.2 - p.1 = (g p.2 - cmeR m n S hS A fh p.2) + (cmeR m n S hS A fh p.2 - p.1) := by abel
    rw [hsplit, norm_add_sq_real]
  have h12_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 +
          2 * inner ℝ (g p.2 - cmeR m n S hS A fh p.2) (cmeR m n S hS A fh p.2 - p.1))
      (jointLaw m n S hS A fh) :=
    h1_int.add hcross_int
  rw [hexp, integral_add h12_int h2_int, integral_add h1_int hcross_int, integral_const_mul,
    integral_inner_sub_cmeR_eq_zero m n S hS A fh hfhpdf hfmom hfmom2 g hg_meas hg_L2, mul_zero,
    add_zero]
  have h1_push :
    ∫ p, ‖g p.2 - cmeR m n S hS A fh p.2‖ ^ 2 ∂(jointLaw m n S hS A fh) =
      ∫ y, ‖g y - cmeR m n S hS A fh y‖ ^ 2 ∂(obsLaw m n S hS A fh) := by
    have haesm :
      AEStronglyMeasurable (fun y => ‖g y - cmeR m n S hS A fh y‖ ^ 2)
        ((jointLaw m n S hS A fh).map Prod.snd) := by
      rw [hmap_snd]
      exact (hg_meas.sub hcme_cont.aestronglyMeasurable).norm.pow 2
    rw [← hmap_snd, integral_map measurable_snd.aemeasurable haesm]
  rw [h1_push]

/-- **Asymptotic MSE optimality for injective `A`**: when `A.mulVec` is injective and `fh` has
finite second moment, the MSE of the plug-in CME `ĥ^{(K)}(Y)` converges to the optimal MMSE of
`ĥ(Y)` — with no moment assumptions on `fhK`. -/
public theorem cme_mse_R_of_injective (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto (fun K => ∫ p, ‖cmeR m n S hS A (fhK K) p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh)) atTop
      (𝓝 (∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh))) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  obtain ⟨K₀, κ, C, hκ_pos, hC_pos, _, hbound_fhK⟩ :=
    cme_obs_linear_bound_R m n S hS A fh hfhpdf fhK hfhKpdf hw
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  have hpow_int : Integrable (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ 2) (obsLaw m n S hS A fh) :=
    integrable_norm_pow_obsLaw m n S hS A fh hfhpdf (q := 2) (by norm_num) hfmom2
  have hev :
    (fun K => ∫ p, ‖cmeR m n S hS A (fhK K) p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh)) =ᶠ[atTop]
      fun K =>
      (∫ y, ‖cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y‖ ^ 2 ∂(obsLaw m n S hS A fh)) +
        ∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh) := by
    refine Filter.eventually_atTop.mpr ⟨K₁, fun K hK => ?_⟩
    have hk₀ : K₀ ≤ K := le_trans (le_max_left K₀ K_mom) hK
    have hk_mom : K_mom ≤ K := le_trans (le_max_right K₀ K_mom) hK
    have hg_cont : Continuous (cmeR m n S hS A (fhK K)) :=
      continuous_cmeR m n S hS A (fhK K) (hfhKpdf K) (hK_mom K hk_mom)
    have hg_L2 : Integrable (fun y => ‖cmeR m n S hS A (fhK K) y‖ ^ 2) (obsLaw m n S hS A fh) := by
      have hdom := ((hpow_int.const_mul (κ ^ 2)).add (integrable_const (C ^ 2))).const_mul (2 ^ 2)
      refine
        Integrable.mono' hdom (hg_cont.norm.pow 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hlin : ‖cmeR m n S hS A (fhK K) y‖ ≤ κ * ‖y‖ + C := by
        simpa only [obsProj_eq_self_of_injective m n A hA] using hbound_fhK K hk₀ y
      calc
        ‖cmeR m n S hS A (fhK K) y‖ ^ 2 ≤ (κ * ‖y‖ + C) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlin 2
        _ ≤ 2 ^ 2 * ((κ * ‖y‖) ^ 2 + C ^ 2) :=
          add_pow_le_two_pow_mul (by positivity) (by positivity) 2
        _ = 2 ^ 2 * (κ ^ 2 * ‖y‖ ^ 2 + C ^ 2) := by rw [mul_pow]
    exact
      cme_excess_mse_R m n S hS A fh hfhpdf hfmom hfmom2 (cmeR m n S hS A (fhK K))
        hg_cont.aestronglyMeasurable hg_L2
  have hL2 := cme_L2_R_of_injective m n S hS A hA fh hfhpdf hfmom hfmom2 fhK hfhKpdf hw
  have hsum :
    Tendsto
      (fun K =>
        (∫ y, ‖cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y‖ ^ 2 ∂(obsLaw m n S hS A fh)) +
          ∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh))
      atTop (𝓝 (∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

--
-- Part II §5: Free probabilistic corollaries (a.s., in measure, in distribution,
--             mean preservation, and L¹/TV convergence of observation laws)
--

/-- Measurability of `y ↦ cmeR m n S hS A f y` for any PDF `f`, without requiring a finite
first moment (replaces `f` by a strongly measurable a.e. representative and applies
`StronglyMeasurable.integral_prod_right`). -/
theorem measurable_cmeR_of_isPdf (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    Measurable (fun y => cmeR m n S hS A f y) := by
  let f' : EuclideanSpace ℝ (Fin n) → ℝ := (integrable_of_isPdf hf).aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' :=
    (integrable_of_isPdf hf).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_ae : f =ᵐ[volume] f' := (integrable_of_isPdf hf).aestronglyMeasurable.ae_eq_mk
  have hnd_meas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        noiseDensR m n S hS A p.1 p.2) := by
    have heq :
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A p.1 p.2) =
        (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS) ∘
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
            p.1 + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) p.2) :=
      funext fun p => noiseDensR_eq m n S hS A p.1 p.2
    rw [heq]
    exact
      (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
        (measurable_fst.add
          ((LinearMap.continuous_of_finiteDimensional
                (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A))).measurable.comp
            measurable_snd))
  have hfy_meas : Measurable (fyPDFR m n S hS A f) := (fy_cont_R m n S hS A f hf).measurable
  have hjoint_sm :
    StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        ((noiseDensR m n S hS A p.1 p.2 * f' p.2) / fyPDFR m n S hS A f p.1) • p.2) :=
    (((hnd_meas.mul (hf'_meas.comp measurable_snd)).div (hfy_meas.comp measurable_fst)).smul
        measurable_snd).stronglyMeasurable
  have heq_cme :
    (fun y => cmeR m n S hS A f y) = fun y =>
      ∫ h : EuclideanSpace ℝ (Fin n),
        ((noiseDensR m n S hS A y h * f' h) / fyPDFR m n S hS A f y) • h ∂volume := by
    funext y
    refine integral_congr_ae ?_
    filter_upwards [hf'_ae] with h hh
    rw [hh]
  rw [heq_cme]
  exact hjoint_sm.integral_prod_right.measurable

/-- **§5.1 Almost sure convergence**: immediate from pointwise-everywhere convergence
(`cme_tendsto_pointwise_R`); holds under `obsLaw` (and in fact under any measure). -/
public theorem cme_tendsto_ae_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    ∀ᵐ y ∂(obsLaw m n S hS A fh),
      Tendsto (fun K => cmeR m n S hS A (fhK K) y) atTop (𝓝 (cmeR m n S hS A fh y)) :=
  Filter.Eventually.of_forall (cme_tendsto_pointwise_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw)

/-- **§5.2 Convergence in probability / in measure** under `obsLaw`. -/
public theorem cme_tendstoInMeasure_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    TendstoInMeasure (obsLaw m n S hS A fh) (fun K y => cmeR m n S hS A (fhK K) y) atTop
      (fun y => cmeR m n S hS A fh y) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  exact
    tendstoInMeasure_of_tendsto_ae
      (fun K => (measurable_cmeR_of_isPdf m n S hS A (fhK K) (hfhKpdf K)).aestronglyMeasurable)
      (cme_tendsto_ae_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw)

/-- **§5.3 Convergence in distribution** under `obsLaw` (all `Ĥ^{(K)}` evaluated at true
observations `Y ∼ obsLaw`). -/
public theorem cme_tendstoInDistribution_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    haveI := isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
    TendstoInDistribution (fun K y => cmeR m n S hS A (fhK K) y) atTop
      (fun y => cmeR m n S hS A fh y) (fun _ => obsLaw m n S hS A fh) (obsLaw m n S hS A fh) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  exact
    tendstoInDistribution_of_ae_tendsto
      (fun K => (measurable_cmeR_of_isPdf m n S hS A (fhK K) (hfhKpdf K)).aemeasurable)
      (measurable_cmeR_of_isPdf m n S hS A fh hfhpdf).aemeasurable
      (cme_tendsto_ae_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw)

/-- **§5.5 Mean preservation** (law of total expectation): for any prior PDF `f` with finite first
moment, `∫ y, ĥ(y) ∂obsLaw = ∫ h, f(h) • h`. -/
public theorem integral_cmeR_eq_integral_mul_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    ∫ y, cmeR m n S hS A f y ∂(obsLaw m n S hS A f) =
      ∫ h : EuclideanSpace ℝ (Fin n), f h • h ∂volume := by
  have hfy_meas : Measurable (fyPDFR m n S hS A f) := (fy_cont_R m n S hS A f hf).measurable
  have hfy_nn : ∀ y, 0 ≤ fyPDFR m n S hS A f y := fun y => (fy_pos_R m n S hS A f hf y).le
  rw [obsLaw,
    integral_withDensity_eq_integral_toReal_smul₀ hfy_meas.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcancel :
    (fun y : EuclideanSpace ℝ (Fin m) =>
        (ENNReal.ofReal (fyPDFR m n S hS A f y)).toReal • cmeR m n S hS A f y) =
      fun y => ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensR m n S hS A y h * f h) • h ∂volume := by
    funext y
    rw [ENNReal.toReal_ofReal (hfy_nn y), cmeR_eq_inv_smul_integral, smul_smul,
      mul_inv_cancel₀ (fy_pos_R m n S hS A f hf y).ne', one_smul]
  rw [hcancel]
  -- Joint integrability of `(y, h) ↦ (n(y - Ah) * f h) • h` via Tonelli.
  have hnd_meas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        noiseDensR m n S hS A p.1 p.2) := by
    have heq :
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A p.1 p.2) =
        (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS) ∘
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
            p.1 + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) p.2) :=
      funext fun p => noiseDensR_eq m n S hS A p.1 p.2
    rw [heq]
    exact
      (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
        (measurable_fst.add
          ((LinearMap.continuous_of_finiteDimensional
                (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A))).measurable.comp
            measurable_snd))
  have hprod_aem :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        (noiseDensR m n S hS A p.1 p.2 * f p.2) • p.2)
      (volume.prod volume) := by
    have hf_aem :
      AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => f p.2)
        (volume.prod volume) :=
      (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact ((hnd_meas.aemeasurable.mul hf_aem).smul measurable_snd.aemeasurable).aestronglyMeasurable
  have hprod_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        (noiseDensR m n S hS A p.1 p.2 * f p.2) • p.2)
      (volume.prod volume) := by
    refine ⟨hprod_aem, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hnorm_aem :
      AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          ‖(noiseDensR m n S hS A p.1 p.2 * f p.2) • p.2‖ₑ)
        (volume.prod volume) :=
      hprod_aem.enorm
    rw [lintegral_prod_symm _ hnorm_aem]
    calc
      ∫⁻ h : EuclideanSpace ℝ (Fin n),
            ∫⁻ y : EuclideanSpace ℝ (Fin m),
              ‖(noiseDensR m n S hS A y h * f h) • h‖ₑ ∂volume ∂volume =
          ∫⁻ h : EuclideanSpace ℝ (Fin n),
            (∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume) *
              ENNReal.ofReal (‖h‖ * f h) ∂volume :=
        by
        refine lintegral_congr fun h => ?_
        have hfac :
          (fun y : EuclideanSpace ℝ (Fin m) => ‖(noiseDensR m n S hS A y h * f h) • h‖ₑ) = fun y =>
            ENNReal.ofReal (noiseDensR m n S hS A y h) * ENNReal.ofReal (‖h‖ * f h) := by
          funext y
          rw [← ofReal_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hf.1 h)),
            show (noiseDensR m n S hS A y h * f h) * ‖h‖ = noiseDensR m n S hS A y h * (‖h‖ * f h)
              by ring,
            ENNReal.ofReal_mul (noiseDensR_pos m n S hS A y h).le]
        rw [hfac, lintegral_mul_const]
        exact (hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      _ = ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖h‖ * f h) ∂volume := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_noiseDensR_one m n S hS A h, one_mul]
      _ = ENNReal.ofReal (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hfmom
            (Filter.Eventually.of_forall fun h => mul_nonneg (norm_nonneg _) (hf.1 h))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  rw [← integral_prod _ hprod_int, integral_prod_symm _ hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  have hrew :
    (fun y : EuclideanSpace ℝ (Fin m) => (noiseDensR m n S hS A y h * f h) • h) = fun y =>
      noiseDensR m n S hS A y h • (f h • h) := by
    funext y; rw [smul_smul]
  rw [hrew, integral_smul_const]
  have hint1 : ∫ y : EuclideanSpace ℝ (Fin m), noiseDensR m n S hS A y h ∂volume = 1 := by
    have heq :
      (fun y : EuclideanSpace ℝ (Fin m) => noiseDensR m n S hS A y h) = fun y =>
        multivariateGaussianPDF m (A.mulVec h.ofLp) S hS y :=
      funext fun y => noiseDensR_eq_shifted m n S hS A y h
    rw [heq]
    simpa using integral_multivariateGaussianPDF_one m (WithLp.toLp 2 (A.mulVec h.ofLp)) S hS
  rw [hint1, one_smul]

/-- **§5.6 `L¹` density error bound**: `∫ |p_K − p| dy ≤ ∫ |f_K − f| dh`. -/
theorem fyPDFR_L1_le (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hg : IsPdf g) :
    ∫ y : EuclideanSpace ℝ (Fin m), |fyPDFR m n S hS A g y - fyPDFR m n S hS A f y| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), |g h - f h| ∂volume := by
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hnd_meas :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        noiseDensR m n S hS A p.1 p.2) := by
    have heq :
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A p.1 p.2) =
        (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS) ∘
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
            p.1 + (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A)) p.2) :=
      funext fun p => noiseDensR_eq m n S hS A p.1 p.2
    rw [heq]
    exact
      (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
        (measurable_fst.add
          ((LinearMap.continuous_of_finiteDimensional
                (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) ((-1 : ℝ) • A))).measurable.comp
            measurable_snd))
  have hdiff_int : Integrable (fun h : EuclideanSpace ℝ (Fin n) => |g h - f h|) volume :=
    ((integrable_of_isPdf hg).sub (integrable_of_isPdf hf)).norm
  have hpt :
    ∀ y : EuclideanSpace ℝ (Fin m),
      |fyPDFR m n S hS A g y - fyPDFR m n S hS A f y| ≤
        ∫ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h * |g h - f h| ∂volume := by
    intro y
    have hgi : Integrable (fun h => noiseDensR m n S hS A y h * g h) volume := by
      have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * g h) volume :=
        ((aemeasurable_noiseDensR m n S hS A y).mul
            (integrable_of_isPdf hg).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine
        Integrable.mono' ((integrable_of_isPdf hg).smul c₀) hpm
          (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hg.1 h))]
      exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hg.1 h)
    have hfi : Integrable (fun h => noiseDensR m n S hS A y h * f h) volume := by
      have hpm : AEStronglyMeasurable (fun h => noiseDensR m n S hS A y h * f h) volume :=
        ((aemeasurable_noiseDensR m n S hS A y).mul
            (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine
        Integrable.mono' ((integrable_of_isPdf hf).smul c₀) hpm
          (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hf.1 h))]
      exact mul_le_mul_of_nonneg_right (noiseDensR_le_const m n S hS A y h) (hf.1 h)
    have hsub :
      fyPDFR m n S hS A g y - fyPDFR m n S hS A f y =
        ∫ h, noiseDensR m n S hS A y h * (g h - f h) ∂volume := by
      unfold fyPDFR
      rw [← integral_sub hgi hfi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => by ring)
    rw [hsub, ← Real.norm_eq_abs]
    calc
      ‖∫ h, noiseDensR m n S hS A y h * (g h - f h) ∂volume‖ ≤
          ∫ h, ‖noiseDensR m n S hS A y h * (g h - f h)‖ ∂volume :=
        norm_integral_le_integral_norm _
      _ = ∫ h, noiseDensR m n S hS A y h * |g h - f h| ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (noiseDensR_pos m n S hS A y h).le]
  have hrhs_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        noiseDensR m n S hS A p.1 p.2 * |g p.2 - f p.2|)
      (volume.prod volume) := by
    have haem :
      AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          noiseDensR m n S hS A p.1 p.2 * |g p.2 - f p.2|)
        (volume.prod volume) :=
      (hnd_meas.aemeasurable.mul
          (hdiff_int.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).aestronglyMeasurable
    refine ⟨haem, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hnorm_aem :
      AEMeasurable
        (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
          ‖noiseDensR m n S hS A p.1 p.2 * |g p.2 - f p.2|‖ₑ)
        (volume.prod volume) :=
      haem.enorm
    rw [lintegral_prod_symm _ hnorm_aem]
    calc
      ∫⁻ h : EuclideanSpace ℝ (Fin n),
            ∫⁻ y : EuclideanSpace ℝ (Fin m),
              ‖noiseDensR m n S hS A y h * |g h - f h|‖ₑ ∂volume ∂volume =
          ∫⁻ h : EuclideanSpace ℝ (Fin n),
            (∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (noiseDensR m n S hS A y h) ∂volume) *
              ENNReal.ofReal |g h - f h| ∂volume :=
        by
        refine lintegral_congr fun h => ?_
        have hfac :
          (fun y : EuclideanSpace ℝ (Fin m) => ‖noiseDensR m n S hS A y h * |g h - f h|‖ₑ) =
            fun y => ENNReal.ofReal (noiseDensR m n S hS A y h) * ENNReal.ofReal |g h - f h| := by
          funext y
          rw [← ofReal_norm, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (noiseDensR_pos m n S hS A y h).le, abs_abs,
            ENNReal.ofReal_mul (noiseDensR_pos m n S hS A y h).le]
        rw [hfac, lintegral_mul_const]
        exact (hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      _ = ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |g h - f h| ∂volume := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_noiseDensR_one m n S hS A h, one_mul]
      _ = ENNReal.ofReal (∫ h : EuclideanSpace ℝ (Fin n), |g h - f h| ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hdiff_int
            (Filter.Eventually.of_forall fun h => abs_nonneg _)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have houter_int :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin m) =>
        ∫ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h * |g h - f h| ∂volume)
      volume :=
    hrhs_int.integral_prod_left
  have hlhs_int :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => |fyPDFR m n S hS A g y - fyPDFR m n S hS A f y|)
      volume :=
    ((integrable_of_isPdf (isPdf_fyPDFR m n S hS A g hg)).sub
        (integrable_of_isPdf (isPdf_fyPDFR m n S hS A f hf))).norm
  have hrhs_eval :
    ∫ y : EuclideanSpace ℝ (Fin m),
        ∫ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h * |g h - f h| ∂volume ∂volume =
      ∫ h : EuclideanSpace ℝ (Fin n), |g h - f h| ∂volume := by
    rw [← integral_prod _ hrhs_int, integral_prod_symm _ hrhs_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [integral_mul_const]
    have hint1 : ∫ y : EuclideanSpace ℝ (Fin m), noiseDensR m n S hS A y h ∂volume = 1 := by
      have heq :
        (fun y : EuclideanSpace ℝ (Fin m) => noiseDensR m n S hS A y h) = fun y =>
          multivariateGaussianPDF m (A.mulVec h.ofLp) S hS y :=
        funext fun y => noiseDensR_eq_shifted m n S hS A y h
      rw [heq]
      simpa using integral_multivariateGaussianPDF_one m (WithLp.toLp 2 (A.mulVec h.ofLp)) S hS
    rw [hint1, one_mul]
  calc
    ∫ y, |fyPDFR m n S hS A g y - fyPDFR m n S hS A f y| ∂volume ≤
        ∫ y, ∫ h, noiseDensR m n S hS A y h * |g h - f h| ∂volume ∂volume :=
      integral_mono hlhs_int houter_int hpt
    _ = ∫ h, |g h - f h| ∂volume := hrhs_eval

/-- **§5.6 `L¹` convergence of observation densities**: `∫ |p_K − p| dy → 0`. -/
public theorem tendstoL1_fyPDFR (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K =>
        ∫ y : EuclideanSpace ℝ (Fin m),
          |fyPDFR m n S hS A (fhK K) y - fyPDFR m n S hS A fh y| ∂volume)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hw ε hε
  refine ⟨K₀, fun K hK => ?_⟩
  have hnn :
    0 ≤
      ∫ y : EuclideanSpace ℝ (Fin m),
        |fyPDFR m n S hS A (fhK K) y - fyPDFR m n S hS A fh y| ∂volume :=
    integral_nonneg fun y => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hdiff_aem :
    AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin n) => |fhK K h - fh h|) volume :=
    ((integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable.sub
        (integrable_of_isPdf hfhpdf).aestronglyMeasurable).norm
  have hlint_lt :
    ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |fhK K h - fh h| ∂volume <
      ENNReal.ofReal ε := by
    refine lt_of_le_of_lt ?_ (hK₀ K hK)
    refine lintegral_mono fun h => ENNReal.ofReal_le_ofReal ?_
    rw [abs_sub_comm]
    have : 1 * |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| :=
      mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
    linarith
  have hL1_lt : ∫ h : EuclideanSpace ℝ (Fin n), |fhK K h - fh h| ∂volume < ε := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun h => abs_nonneg _)
        hdiff_aem]
    exact
      (ENNReal.toReal_lt_toReal (lt_trans hlint_lt ENNReal.ofReal_lt_top).ne
              ENNReal.ofReal_ne_top).mpr
          hlint_lt |>.trans_eq
        (ENNReal.toReal_ofReal hε.le)
  exact lt_of_le_of_lt (fyPDFR_L1_le m n S hS A fh (fhK K) hfhpdf (hfhKpdf K)) hL1_lt

/-- **Scheffé's bound**: for any two PDFs `f, g` on `ℝ^m` and any measurable set `B`,
`|(volume.withDensity g).real B − (volume.withDensity f).real B| ≤ (1/2) ∫ |g − f|`. -/
theorem measureReal_withDensity_sub_le_half_L1 {m : ℕ} (f g : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : IsPdf f) (hg : IsPdf g) {B : Set (EuclideanSpace ℝ (Fin m))} (hB : MeasurableSet B) :
    |(volume.withDensity (fun y => ENNReal.ofReal (g y))).real B -
          (volume.withDensity (fun y => ENNReal.ofReal (f y))).real B| ≤
      (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin m), |g y - f y| ∂volume := by
  have hfi := integrable_of_isPdf hf
  have hgi := integrable_of_isPdf hg
  have hreal_eq :
    ∀ (p : EuclideanSpace ℝ (Fin m) → ℝ),
      IsPdf p →
        (volume.withDensity (fun y => ENNReal.ofReal (p y))).real B = ∫ y in B, p y ∂volume := by
    intro p hp
    have hpi := integrable_of_isPdf hp
    rw [Measure.real, withDensity_apply _ hB, ←
      ofReal_integral_eq_lintegral_ofReal hpi.integrableOn (Filter.Eventually.of_forall hp.1),
      ENNReal.toReal_ofReal (setIntegral_nonneg hB fun y _ => hp.1 y)]
  rw [hreal_eq g hg, hreal_eq f hf, ← integral_sub hgi.integrableOn hfi.integrableOn]
  let pos : EuclideanSpace ℝ (Fin m) → ℝ := fun y => max (g y - f y) 0
  let neg : EuclideanSpace ℝ (Fin m) → ℝ := fun y => max (f y - g y) 0
  have hpos_int : Integrable pos volume := by
    refine
      Integrable.mono' (hgi.sub hfi).norm
        ((hgi.sub hfi).aestronglyMeasurable.sup aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [pos]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hneg_int : Integrable neg volume := by
    refine
      Integrable.mono' (hfi.sub hgi).norm
        ((hfi.sub hgi).aestronglyMeasurable.sup aestronglyMeasurable_const)
        (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [neg]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hsub_eq : (fun y => g y - f y) = fun y => pos y - neg y := by
    funext y
    dsimp only [pos, neg]
    rcases le_total (f y) (g y) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have habs_eq : (fun y => |g y - f y|) = fun y => pos y + neg y := by
    funext y
    dsimp only [pos, neg]
    rcases le_total (f y) (g y) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hbal : ∫ y, pos y ∂volume = ∫ y, neg y ∂volume := by
    have h0 : ∫ y, (g y - f y) ∂volume = 0 := by rw [integral_sub hgi hfi, hg.2, hf.2, sub_self]
    rw [hsub_eq, integral_sub hpos_int hneg_int] at h0
    linarith
  have hhalf : ∫ y, pos y ∂volume = (1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume := by
    have hsum : ∫ y, |g y - f y| ∂volume = ∫ y, pos y ∂volume + ∫ y, neg y ∂volume := by
      rw [habs_eq, integral_add hpos_int hneg_int]
    linarith
  have hhalf_neg : ∫ y, neg y ∂volume = (1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume := by linarith
  have hup : ∫ y in B, (g y - f y) ∂volume ≤ (1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume := by
    calc
      ∫ y in B, (g y - f y) ∂volume ≤ ∫ y in B, pos y ∂volume :=
        setIntegral_mono_on (hgi.sub hfi).integrableOn hpos_int.integrableOn hB
          (fun y _ => le_max_left _ _)
      _ ≤ ∫ y, pos y ∂volume :=
        setIntegral_le_integral hpos_int (Filter.Eventually.of_forall fun y => le_max_right _ _)
      _ = (1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume := hhalf
  have hlow : -((1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume) ≤ ∫ y in B, (g y - f y) ∂volume := by
    have hneg_up : ∫ y in B, (f y - g y) ∂volume ≤ (1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume := by
      calc
        ∫ y in B, (f y - g y) ∂volume ≤ ∫ y in B, neg y ∂volume :=
          setIntegral_mono_on (hfi.sub hgi).integrableOn hneg_int.integrableOn hB
            (fun y _ => le_max_left _ _)
        _ ≤ ∫ y, neg y ∂volume :=
          setIntegral_le_integral hneg_int (Filter.Eventually.of_forall fun y => le_max_right _ _)
        _ = (1 / 2 : ℝ) * ∫ y, |g y - f y| ∂volume := hhalf_neg
    have hflip : ∫ y in B, (f y - g y) ∂volume = -∫ y in B, (g y - f y) ∂volume := by
      rw [← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    linarith
  exact abs_le.mpr ⟨hlow, hup⟩

/-- **§5.6 Total-variation convergence of observation laws**:
`sup_{B measurable} |P_K(B) − P(B)| → 0` (bounded by `(1/2) ∫ |p_K − p| dy → 0`). -/
public theorem tendstoTV_obsLawK_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K =>
        ⨆ B : { B : Set (EuclideanSpace ℝ (Fin m)) // MeasurableSet B },
          |(obsLaw m n S hS A (fhK K)).real B.val - (obsLaw m n S hS A fh).real B.val|)
      atTop (𝓝 0) := by
  have hL1 := tendstoL1_fyPDFR m n S hS A fh hfhpdf fhK hfhKpdf hw
  have hupper :
    Tendsto
      (fun K =>
        (1 / 2 : ℝ) *
          ∫ y : EuclideanSpace ℝ (Fin m),
            |fyPDFR m n S hS A (fhK K) y - fyPDFR m n S hS A fh y| ∂volume)
      atTop (𝓝 0) := by
    simpa using hL1.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro K
    have : Nonempty { B : Set (EuclideanSpace ℝ (Fin m)) // MeasurableSet B } :=
      ⟨⟨∅, MeasurableSet.empty⟩⟩
    exact
      le_ciSup_of_le
        (⟨(1 / 2 : ℝ) * ∫ y, |fyPDFR m n S hS A (fhK K) y - fyPDFR m n S hS A fh y| ∂volume, by
          rintro _ ⟨B, rfl⟩
          exact
            measureReal_withDensity_sub_le_half_L1 _ _ (isPdf_fyPDFR m n S hS A fh hfhpdf)
              (isPdf_fyPDFR m n S hS A (fhK K) (hfhKpdf K)) B.property⟩)
        ⟨∅, MeasurableSet.empty⟩ (abs_nonneg _)
  · intro K
    have : Nonempty { B : Set (EuclideanSpace ℝ (Fin m)) // MeasurableSet B } :=
      ⟨⟨∅, MeasurableSet.empty⟩⟩
    refine ciSup_le fun B => ?_
    exact
      measureReal_withDensity_sub_le_half_L1 _ _ (isPdf_fyPDFR m n S hS A fh hfhpdf)
        (isPdf_fyPDFR m n S hS A (fhK K) (hfhKpdf K)) B.property

/-!
## Clipped CME for compactly supported priors (arbitrary rectangular `A`)

When the true prior `fh` is supported in a closed Euclidean ball `closedBall 0 R`,
the true CME automatically lies in `closedBall 0 R` everywhere. Radially clipping
any approximating CME `ĥ^{(K)}` onto `closedBall 0 R` via `ballClip R` restores
full-vector `L¹(obsLaw)`, `L²(obsLaw)`, and asymptotic MSE optimality for
*arbitrary* rectangular `A` (even when `ker A ≠ {0}`) — without requiring `fhK`
to be compactly supported (in particular, `fhK` may be GMMs).
-/

section ClippedCME

/-- `ballClip R` fixes every point inside the closed ball of radius `R`. -/
lemma ballClip_eq_self {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R) :
    ballClip R x = x := by
  unfold ballClip; exact ite_eq_left hx

/-- `ballClip R` maps every point into the closed ball of radius `R` (for `0 ≤ R`). -/
lemma norm_ballClip_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖ballClip R x‖ ≤ R := by
  unfold ballClip
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Radial clipping onto the closed ball of radius `R` cannot increase distance to any
point already inside that ball. -/
lemma norm_ballClip_sub_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x y : EuclideanSpace ℝ (Fin n))
    (hy : ‖y‖ ≤ R) : ‖ballClip R x - y‖ ≤ ‖x - y‖ := by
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

/-- `ballClip R` is continuous on `EuclideanSpace ℝ (Fin n)` for every `R ≥ 0`. -/
lemma continuous_ballClip {n : ℕ} {R : ℝ} (hR : 0 ≤ R) : Continuous (ballClip (n := n) R) := by
  by_cases hR0 : R = 0
  · subst hR0
    have hzero : ballClip (n := n) 0 = fun _ => 0 := by
      funext x; unfold ballClip; split_ifs with hx
      · exact norm_le_zero_iff.mp hx
      · simp
    rw [hzero]; exact continuous_const
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ‖x‖ < R
    · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < R} :=
        isOpen_lt continuous_norm continuous_const
      refine continuousAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact ballClip_eq_self (le_of_lt hz)
    · have hne : x ≠ 0 := by
        intro h0; subst h0; simp at hx; linarith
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

/-- A PDF supported in the closed ball of radius `R` has finite `q`-th moment for all `q : ℕ`. -/
lemma integrable_norm_pow_of_support_in_ball {n : ℕ} (R : ℝ) (_hR : 0 ≤ R)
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

/-- If the prior `fh` is supported in the closed ball of radius `R`, then the true CME
satisfies `‖cmeR m n S hS A fh y‖ ≤ R` for every `y ∈ ℝ^m`. -/
lemma norm_cmeR_le_of_support_in_ball (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : ℝ) (_hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (y : EuclideanSpace ℝ (Fin m)) : ‖cmeR m n S hS A fh y‖ ≤ R := by
  unfold cmeR
  have hfy_pos : 0 < fyPDFR m n S hS A fh y := fy_pos_R m n S hS A fh hfhpdf y
  have hpost_int :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => noiseDensR m n S hS A y h * fh h) volume := by
    have hcont_nd : Continuous (fun h : EuclideanSpace ℝ (Fin n) => noiseDensR m n S hS A y h) := by
      unfold noiseDensR
      refine (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).comp ?_
      have hsub :
        Continuous
          (fun h : EuclideanSpace ℝ (Fin n) => (y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ)) :=
        continuous_const.sub
          ((Matrix.mulVecLin A).continuous_of_finiteDimensional.comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp hsub
    have hbound : ∃ C : ℝ, ∀ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h ≤ C := by
      refine ⟨((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹, fun h => ?_⟩
      exact noiseDensR_le_const m n S hS A y h
    obtain ⟨C, hC⟩ := hbound
    refine
      ((integrable_of_isPdf hfhpdf).const_mul C).mono'
        (hcont_nd.aestronglyMeasurable.mul (integrable_of_isPdf hfhpdf).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (hC h) (hfhpdf.1 h)
  have hpost_nn :
    ∀ h : EuclideanSpace ℝ (Fin n),
      0 ≤ (noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y :=
    fun h => div_nonneg (mul_nonneg (noiseDensR_pos m n S hS A y h).le (hfhpdf.1 h)) hfy_pos.le
  calc
    ‖∫ h, ((noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y) • h ∂volume‖ ≤
        ∫ h, ‖((noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y) • h‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h, ((noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y) * R ∂volume := by
      refine
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => norm_nonneg _)
          ((hpost_int.div_const _).mul_const R) (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hpost_nn h)]
      by_cases hh : ‖h‖ ≤ R
      · exact mul_le_mul_of_nonneg_left hh (hpost_nn h)
      · simp [hsupp h (lt_of_not_ge hh)]
    _ = (∫ h, (noiseDensR m n S hS A y h * fh h) / fyPDFR m n S hS A fh y ∂volume) * R :=
      integral_mul_const _ _
    _ = ((∫ h, noiseDensR m n S hS A y h * fh h ∂volume) / fyPDFR m n S hS A fh y) * R := by
      rw [integral_div]
    _ = R := by
      change (fyPDFR m n S hS A fh y / fyPDFR m n S hS A fh y) * R = R
      rw [div_self hfy_pos.ne', one_mul]

/-- **Locally uniform convergence of the radially clipped CME**: for arbitrary rectangular `A`,
if `fh` is supported in the closed ball of radius `R` and `fhK` converges to `fh` in weighted `L¹`
(with no compact-support assumption on `fhK`), then `ballClip R ∘ ĥ^{(K)}` converges uniformly
to `ĥ` on every closed ball in `ℝ^m`. -/
public theorem clipped_cme_uniform_balls_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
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
          ENNReal.ofReal ‖cmeR m n S hS A fh y - ballClip R (cmeR m n S hS A (fhK K) y)‖)
      atTop (𝓝 0) := by
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  have hunif := cme_uniform_balls_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw r hr
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ => bot_le) fun K => ?_
  refine iSup₂_le fun y hy => ?_
  refine
    le_trans ?_
      (le_iSup₂ (f := fun y _ => ENNReal.ofReal ‖cmeR m n S hS A fh y - cmeR m n S hS A (fhK K) y‖)
        y hy)
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_rev, norm_sub_rev (cmeR m n S hS A fh y)]
  exact
    norm_ballClip_sub_le hR (cmeR m n S hS A (fhK K) y) (cmeR m n S hS A fh y)
      (norm_cmeR_le_of_support_in_ball m n S hS A R hR fh hfhpdf hsupp y)

/-- **Full-vector `L¹(P)` convergence of the radially clipped CME (arbitrary rectangular `A`)**:
if `fh` is supported in `closedBall 0 R` and `fhK` converges to `fh` in weighted `L¹` (with no
injectivity assumption on `A` and no compact-support assumption on `fhK`), then
`E‖ballClip R (ĥ^{(K)}(Y)) − ĥ(Y)‖ → 0`. -/
public theorem clipped_cme_L1_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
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
        ∫ y,
          ‖ballClip R (cmeR m n S hS A (fhK K) y) - cmeR m n S hS A fh y‖ ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  have hcme_cont : Continuous (cmeR m n S hS A fh) := continuous_cmeR m n S hS A fh hfhpdf hfmom
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip hR
  have hlim :
    Tendsto
      (fun K =>
        ∫ y,
          ‖ballClip R (cmeR m n S hS A (fhK K) y) - cmeR m n S hS A fh y‖ ∂(obsLaw m n S hS A fh))
      atTop (𝓝 (∫ _y, (0 : ℝ) ∂(obsLaw m n S hS A fh))) := by
    refine
      tendsto_integral_of_dominated_convergence (fun _ => 2 * R) ?_ (integrable_const (2 * R)) ?_ ?_
    · intro K
      exact
        ((hclip_cont.measurable.comp (measurable_cmeR_of_isPdf m n S hS A (fhK K) (hfhKpdf K))).sub
            hcme_cont.measurable).norm.aestronglyMeasurable
    · intro K
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 : ‖ballClip R (cmeR m n S hS A (fhK K) y)‖ ≤ R := norm_ballClip_le hR _
      have h2 : ‖cmeR m n S hS A fh y‖ ≤ R :=
        norm_cmeR_le_of_support_in_ball m n S hS A R hR fh hfhpdf hsupp y
      linarith [norm_sub_le (ballClip R (cmeR m n S hS A (fhK K) y)) (cmeR m n S hS A fh y)]
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw y
      have hpt_norm :
        Tendsto (fun K => ‖cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hpt
      refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) hpt_norm
      exact
        norm_ballClip_sub_le hR (cmeR m n S hS A (fhK K) y) (cmeR m n S hS A fh y)
          (norm_cmeR_le_of_support_in_ball m n S hS A R hR fh hfhpdf hsupp y)
  simpa using hlim

/-- **Full-vector `L²(P)` convergence of the radially clipped CME (arbitrary rectangular `A`)**:
if `fh` is supported in `closedBall 0 R` and `fhK` converges to `fh` in weighted `L¹` (with no
injectivity assumption on `A` and no compact-support assumption on `fhK`), then
`E‖ballClip R (ĥ^{(K)}(Y)) − ĥ(Y)‖² → 0`. -/
public theorem clipped_cme_L2_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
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
        ∫ y,
          ‖ballClip R (cmeR m n S hS A (fhK K) y) - cmeR m n S hS A fh y‖ ^
            2 ∂(obsLaw m n S hS A fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  have hcme_cont : Continuous (cmeR m n S hS A fh) := continuous_cmeR m n S hS A fh hfhpdf hfmom
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip hR
  have hlim :
    Tendsto
      (fun K =>
        ∫ y,
          ‖ballClip R (cmeR m n S hS A (fhK K) y) - cmeR m n S hS A fh y‖ ^
            2 ∂(obsLaw m n S hS A fh))
      atTop (𝓝 (∫ _y, (0 : ℝ) ∂(obsLaw m n S hS A fh))) := by
    refine
      tendsto_integral_of_dominated_convergence (fun _ => (2 * R) ^ 2) ?_
        (integrable_const ((2 * R) ^ 2)) ?_ ?_
    · intro K
      exact
        (((hclip_cont.measurable.comp (measurable_cmeR_of_isPdf m n S hS A (fhK K) (hfhKpdf K))).sub
                hcme_cont.measurable).norm.pow_const
            2).aestronglyMeasurable
    · intro K
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖ballClip R (cmeR m n S hS A (fhK K) y)‖ ≤ R := norm_ballClip_le hR _
      have h2 : ‖cmeR m n S hS A fh y‖ ≤ R :=
        norm_cmeR_le_of_support_in_ball m n S hS A R hR fh hfhpdf hsupp y
      have hle : ‖ballClip R (cmeR m n S hS A (fhK K) y) - cmeR m n S hS A fh y‖ ≤ 2 * R := by
        linarith [norm_sub_le (ballClip R (cmeR m n S hS A (fhK K) y)) (cmeR m n S hS A fh y)]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_R m n S hS A fh hfhpdf hfmom fhK hfhKpdf hw y
      have hpt_sq :
        Tendsto (fun K => ‖cmeR m n S hS A (fhK K) y - cmeR m n S hS A fh y‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hpt).pow 2
      refine squeeze_zero (fun _ => sq_nonneg _) (fun K => ?_) hpt_sq
      exact
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_ballClip_sub_le hR (cmeR m n S hS A (fhK K) y) (cmeR m n S hS A fh y)
            (norm_cmeR_le_of_support_in_ball m n S hS A R hR fh hfhpdf hsupp y))
          2
  simpa using hlim

/-- **Asymptotic MSE optimality of the radially clipped CME (arbitrary rectangular `A`)**:
if `fh` is supported in `closedBall 0 R` and `fhK` converges to `fh` in weighted `L¹` (with no
injectivity assumption on `A` and no compact-support assumption on `fhK`), then the MSE of
`ballClip R ∘ ĥ^{(K)}` converges to the optimal MMSE of `ĥ`. -/
public theorem clipped_cme_mse_R (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K => ∫ p, ‖ballClip R (cmeR m n S hS A (fhK K) p.2) - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh))
      atTop (𝓝 (∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh))) := by
  have : IsProbabilityMeasure (obsLaw m n S hS A fh) :=
    isProbabilityMeasure_obsLaw m n S hS A fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  have hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume :=
    integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 2
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip hR
  have heq :
    (fun K => ∫ p, ‖ballClip R (cmeR m n S hS A (fhK K) p.2) - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh)) =
      fun K =>
      (∫ y,
          ‖ballClip R (cmeR m n S hS A (fhK K) y) - cmeR m n S hS A fh y‖ ^
            2 ∂(obsLaw m n S hS A fh)) +
        ∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh) := by
    funext K
    have hg_meas :
      AEStronglyMeasurable (fun y => ballClip R (cmeR m n S hS A (fhK K) y))
        (obsLaw m n S hS A fh) :=
      (hclip_cont.measurable.comp
          (measurable_cmeR_of_isPdf m n S hS A (fhK K) (hfhKpdf K))).aestronglyMeasurable
    have hg_L2 :
      Integrable (fun y => ‖ballClip R (cmeR m n S hS A (fhK K) y)‖ ^ 2) (obsLaw m n S hS A fh) :=
      (integrable_const (R ^ 2)).mono' (hg_meas.norm.pow 2)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_ballClip_le hR _) 2)
    exact
      cme_excess_mse_R m n S hS A fh hfhpdf hfmom hfmom2
        (fun y => ballClip R (cmeR m n S hS A (fhK K) y)) hg_meas hg_L2
  rw [heq]
  have hL2 := clipped_cme_L2_R m n S hS A R hR fh hfhpdf hsupp fhK hfhKpdf hw
  simpa using hL2.add_const (∫ p, ‖cmeR m n S hS A fh p.2 - p.1‖ ^ 2 ∂(jointLaw m n S hS A fh))

end ClippedCME

/-! ## Nonlinear observation operators (`Φ : ℝ^n → ℝ^m`)

Generalization of `cme_uniform_balls_R` to an arbitrary Borel measurable nonlinear observation
operator `Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` in the additive Gaussian
model `Y = Φ(H) + N` with `N ~ N(0, S)`. Neither continuity nor boundedness of `Φ` is needed:
for every fixed `h`, `y ↦ g_{0,S}(y − Φ h)` is continuous in `y` and uniformly bounded by `c₀`,
and measurability of `Φ` gives measurability in `h`. -/

section NonlinearObs

/-- Measurability of the nonlinear noise density in `h`, given measurability of `Φ`. -/
theorem aemeasurable_noiseDensNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (y : EuclideanSpace ℝ (Fin m)) :
    AEMeasurable (noiseDensNL m n S hS Φ y) volume :=
  ((measurable_multivariateGaussianPDF m (0 : Fin m → ℝ) S hS).comp
    (measurable_const.sub hΦ)).aemeasurable

/-- Pointwise positivity of the nonlinear noise density. -/
theorem noiseDensNL_pos (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    0 < noiseDensNL m n S hS Φ y h := by
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  simp only [noiseDensNL]
  rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h)]
  exact mul_pos (inv_pos.mpr (mul_pos h2pi hSqrtpos)) (Real.exp_pos _)

/-- The constant pointwise upper bound on the nonlinear noise density (the Gaussian sup). -/
theorem noiseDensNL_le_const (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    noiseDensNL m n S hS Φ y h ≤ ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ := by
  simp only [noiseDensNL]
  exact multivariateGaussianPDF_le_const m (0 : Fin m → ℝ) S hS (y - Φ h)

/-- Strict positivity of the nonlinear marginal density `f_y(y)` for every PDF `f`, every
measurable `Φ`, and every `y ∈ ℝ^m`. -/
theorem fy_pos_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) : 0 < fyPDFNL m n S hS Φ f y := by
  classical
  have hposintegrand : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ noiseDensNL m n S hS Φ y h * f h :=
    fun h => mul_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)) (hf.1 h)
  have hndposF : ∀ h : EuclideanSpace ℝ (Fin n), 0 < noiseDensNL m n S hS Φ y h :=
    fun h => noiseDensNL_pos m n S hS Φ y h
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hndle : ∀ h : EuclideanSpace ℝ (Fin n), noiseDensNL m n S hS Φ y h ≤ c₀ :=
    fun h => noiseDensNL_le_const m n S hS Φ y h
  have hinteg : MeasureTheory.Integrable (fun h => noiseDensNL m n S hS Φ y h * f h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * f h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hfint : MeasureTheory.Integrable (fun h => c₀ * f h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hf)
    refine MeasureTheory.Integrable.mono' hfint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_eq_self.mpr (hposintegrand h)]
    exact mul_le_mul_of_nonneg_right (hndle h) (hf.1 h)
  have hnonneg : 0 ≤ fyPDFNL m n S hS Φ f y := by
    rw [fyPDFNL]
    exact MeasureTheory.integral_nonneg hposintegrand
  by_contra hcon
  have hzero : fyPDFNL m n S hS Φ f y = 0 := le_antisymm (le_of_not_gt hcon) hnonneg
  have haezero : (fun h => noiseDensNL m n S hS Φ y h * f h) =ᵐ[volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hposintegrand)
          hinteg).mp
      hzero
  have hfeq : f =ᵐ[volume] 0 := by
    filter_upwards [haezero] with h hval
    rcases mul_eq_zero.mp hval with h0' | h0'
    · exact absurd h0' (ne_of_gt (hndposF h))
    · exact h0'
  have hintf : ∫ x, f x ∂volume = 0 := by
    rw [MeasureTheory.integral_congr_ae hfeq]
    simp
  rw [hf.2] at hintf
  exact one_ne_zero hintf

/-- Continuity of the nonlinear marginal density `f_y` in `y ∈ ℝ^m` for every measurable `Φ`
and every PDF `f` (no continuity of `Φ` or `f` needed). -/
theorem fy_cont_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    Continuous (fyPDFNL m n S hS Φ f) := by
  classical
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hFm :
    ∀ y : EuclideanSpace ℝ (Fin m),
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * f h) volume :=
    fun y =>
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hbnd :
    ∀ (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
      ‖noiseDensNL m n S hS Φ y h * f h‖ ≤ c₀ * f h := by
    intro y h
    rw [Real.norm_eq_abs,
      abs_eq_self.mpr (mul_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)) (hf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hf.1 h)
  have hbint : MeasureTheory.Integrable (fun h => c₀ * f h) volume :=
    MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hf)
  have hcont :
    ∀ h : EuclideanSpace ℝ (Fin n), Continuous (fun y => noiseDensNL m n S hS Φ y h * f h) := by
    intro h
    have hndc : Continuous (fun y => noiseDensNL m n S hS Φ y h) :=
      (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).comp
        (continuous_id.sub continuous_const)
    exact hndc.mul continuous_const
  unfold fyPDFNL
  refine continuous_iff_continuousAt.mpr fun y => ?_
  refine
    MeasureTheory.continuousAt_of_dominated (x₀ := y) (bound := fun h => c₀ * f h)
      (Filter.Eventually.of_forall hFm)
      (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) hbint
      (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)

/-- Positive lower bound on `f_y` on every closed ball in `ℝ^m`, for every measurable `Φ`. -/
theorem fy_min_pos_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (r : ℝ) (hr : 0 < r) :
    ∃ mm : ℝ, 0 < mm ∧ ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ r → mm ≤ fyPDFNL m n S hS Φ f y := by
  classical
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) :=
    ProperSpace.isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨y₀, _, hy₀min⟩ :=
    hcomp.exists_isMinOn hne ((fy_cont_NL m n S hS Φ hΦ f hf).continuousOn)
  have hpos : 0 < fyPDFNL m n S hS Φ f y₀ := fy_pos_NL m n S hS Φ hΦ f hf y₀
  refine ⟨fyPDFNL m n S hS Φ f y₀, hpos, ?_⟩
  intro y hy
  have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact hy
  exact isMinOn_iff.mp hy₀min y hmem

/-- Uniform convergence of the nonlinear marginal densities over all of `ℝ^m` under weighted `L¹`
convergence of the priors. -/
theorem uniform_convergence_fyNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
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
          |fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y| ≤
            ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * ε := by
  classical
  obtain ⟨K₀, hK₀⟩ := hw ε hε
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  refine ⟨K₀, fun K hK y => ?_⟩
  have hwK := hK₀ K hK
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun h => (1 + ‖h‖) * |fh h - fhK K h|
  have hfhm : MeasureTheory.AEStronglyMeasurable fh volume :=
    (integrable_of_isPdf hfhpdf).aestronglyMeasurable
  have hfhKm : MeasureTheory.AEStronglyMeasurable (fhK K) volume :=
    (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
  have hgnneg : ∀ h : EuclideanSpace ℝ (Fin n), 0 ≤ g h :=
    fun h => mul_nonneg (by positivity) (abs_nonneg _)
  have hfm : MeasureTheory.AEStronglyMeasurable g volume := by
    show MeasureTheory.AEStronglyMeasurable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume
    fun_prop
  have hintW : MeasureTheory.Integrable g volume :=
    weighted_diff_integrable n fh (fhK K) (integrable_of_isPdf hfhpdf)
      (integrable_of_isPdf (hfhKpdf K)) (lt_of_lt_of_le hwK le_top)
  have hintAbs : MeasureTheory.Integrable (fun h => |fh h - fhK K h|) volume := by
    have hsum : MeasureTheory.Integrable (fun h => fh h + (fhK K) h) volume :=
      (integrable_of_isPdf hfhpdf).add (integrable_of_isPdf (hfhKpdf K))
    have habsM : MeasureTheory.AEStronglyMeasurable (fun h => |fh h - fhK K h|) volume := by
      fun_prop
    refine MeasureTheory.Integrable.mono' hsum habsM (Filter.Eventually.of_forall fun h => ?_)
    show ‖|fh h - fhK K h|‖ ≤ fh h + (fhK K) h
    rw [Real.norm_eq_abs, abs_le]
    have hFK : (0 : ℝ) ≤ fh h := hfhpdf.1 h
    have hF : (0 : ℝ) ≤ (fhK K) h := (hfhKpdf K).1 h
    have habsnn : (0 : ℝ) ≤ |fh h - fhK K h| := abs_nonneg _
    have htri : |fh h - fhK K h| ≤ fh h + (fhK K) h := by
      have h2' := abs_sub (fh h) (fhK K h)
      rwa [abs_of_nonneg hFK, abs_of_nonneg hF] at h2'
    exact ⟨by linarith, by linarith⟩
  have hIfh : MeasureTheory.Integrable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hgint : MeasureTheory.Integrable (fun h => c₀ * fh h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf hfhpdf)
    refine MeasureTheory.Integrable.mono' hgint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_eq_self.mpr (mul_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)) (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
  have hIfhK :
    MeasureTheory.Integrable (fun h => noiseDensNL m n S hS Φ y h * (fhK K) h) volume := by
    have hprodM :
      MeasureTheory.AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * (fhK K) h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          ((integrable_of_isPdf
              (hfhKpdf K)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hgint : MeasureTheory.Integrable (fun h => c₀ * (fhK K) h) volume :=
      MeasureTheory.Integrable.smul c₀ (integrable_of_isPdf (hfhKpdf K))
    refine MeasureTheory.Integrable.mono' hgint hprodM (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_eq_self.mpr (mul_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)) ((hfhKpdf K).1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) ((hfhKpdf K).1 h)
  have hstep1 :
    |fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y| ≤
      ∫ h : EuclideanSpace ℝ (Fin n), noiseDensNL m n S hS Φ y h * |fh h - fhK K h| ∂volume := by
    simp only [fyPDFNL]
    rw [← MeasureTheory.integral_sub hIfh hIfhK]
    refine
      le_trans
        (MeasureTheory.abs_integral_le_integral_abs (μ := volume) (f :=
          fun h : EuclideanSpace ℝ (Fin n) =>
          noiseDensNL m n S hS Φ y h * fh h - noiseDensNL m n S hS Φ y h * (fhK K) h))
        ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)]
    show
      |noiseDensNL m n S hS Φ y h * fh h - noiseDensNL m n S hS Φ y h * (fhK K) h| =
        noiseDensNL m n S hS Φ y h * |fh h - fhK K h|
    rw [← mul_sub, abs_mul, abs_of_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h))]
  have hstep2 :
    ∫ h : EuclideanSpace ℝ (Fin n), noiseDensNL m n S hS Φ y h * |fh h - fhK K h| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), c₀ * |fh h - fhK K h| ∂volume := by
    have hf2 : 0 ≤ᵐ[volume] (fun h => noiseDensNL m n S hS Φ y h * |fh h - fhK K h|) :=
      Filter.Eventually.of_forall fun h =>
        mul_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)) (abs_nonneg _)
    have hg2 : MeasureTheory.Integrable (fun h => c₀ * |fh h - fhK K h|) volume :=
      MeasureTheory.Integrable.smul c₀ hintAbs
    have hle2 :
      (fun h => noiseDensNL m n S hS Φ y h * |fh h - fhK K h|) ≤ᵐ[volume]
        (fun h => c₀ * |fh h - fhK K h|) :=
      Filter.Eventually.of_forall fun h =>
        mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (abs_nonneg _)
    exact integral_mono_of_nonneg hf2 hg2 hle2
  have hstep3 :
    ∫ h : EuclideanSpace ℝ (Fin n), |fh h - fhK K h| ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n), g h ∂volume := by
    have hf3 : 0 ≤ᵐ[volume] (fun h => |fh h - fhK K h|) :=
      Filter.Eventually.of_forall fun h => abs_nonneg _
    have hle3 : (fun h => |fh h - fhK K h|) ≤ᵐ[volume] g := by
      refine Filter.Eventually.of_forall fun h => ?_
      have h1le : (1 : ℝ) ≤ 1 + ‖h‖ := by linarith [norm_nonneg h]
      calc
        |fh h - fhK K h| = |fh h - fhK K h| * 1 := by ring
        _ ≤ |fh h - fhK K h| * (1 + ‖h‖) := mul_le_mul_of_nonneg_left h1le (abs_nonneg _)
        _ = (1 + ‖h‖) * |fh h - fhK K h| := by ring
    exact integral_mono_of_nonneg hf3 hintW hle3
  have hwK' : ∫ h : EuclideanSpace ℝ (Fin n), g h ∂volume ≤ ε := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hgnneg) hfm]
    exact ENNReal.toReal_le_of_le_ofReal (le_of_lt hε) (le_of_lt hwK)
  refine le_trans hstep1 (le_trans hstep2 ?_)
  rw [MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (le_trans hstep3 hwK') hc₀pos.le

/-- Pointwise norm bound for the nonlinear posterior-moment integrand. -/
theorem posterior_norm_le_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ‖(noiseDensNL m n S hS Φ y h * f h) • h‖ ≤
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h) := by
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  calc
    ‖(noiseDensNL m n S hS Φ y h * f h) • h‖ = ‖h‖ * (noiseDensNL m n S hS Φ y h * f h) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)), abs_of_nonneg (hf.1 h)]
      ring
    _ ≤ ‖h‖ * (c₀ * f h) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hf.1 h)) (norm_nonneg _)
    _ = c₀ * (‖h‖ * f h) := by ring

/-- Integrability of the nonlinear posterior-moment integrand, given a finite first moment. -/
theorem posterior_integrable_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin m))
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    MeasureTheory.Integrable (fun h => (noiseDensNL m n S hS Φ y h * f h) • h) volume := by
  have hfm :
    MeasureTheory.AEStronglyMeasurable (fun h => (noiseDensNL m n S hS Φ y h * f h) • h) volume :=
    (((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
            ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)).smul
        (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint :
    MeasureTheory.Integrable
      (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h)) volume :=
    MeasureTheory.Integrable.smul ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ hfmom
  refine
    MeasureTheory.Integrable.mono' hgint hfm
      (Filter.Eventually.of_forall fun h => posterior_norm_le_NL m n S hS Φ f hf y h)

/-- Uniform posterior moment bound for nonlinear observations: bounded by `c₀ · ∫ ‖h‖ f(h) dh`
uniformly over all `y ∈ ℝ^m`. -/
theorem posterior_moment_bound_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin m))
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    ‖∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * f h) • h ∂volume‖ ≤
      ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ *
        ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * f h ∂volume := by
  have hmono :
    ∫ h : EuclideanSpace ℝ (Fin n), ‖(noiseDensNL m n S hS Φ y h * f h) • h‖ ∂volume ≤
      ∫ h : EuclideanSpace ℝ (Fin n),
        ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h) ∂volume := by
    have hf2 : 0 ≤ᵐ[volume] (fun h => ‖(noiseDensNL m n S hS Φ y h * f h) • h‖) :=
      Filter.Eventually.of_forall fun h => norm_nonneg _
    have hg2 :
      MeasureTheory.Integrable
        (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h)) volume :=
      MeasureTheory.Integrable.smul ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ hfmom
    have hle2 :
      (fun h => ‖(noiseDensNL m n S hS Φ y h * f h) • h‖) ≤ᵐ[volume]
        (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * (‖h‖ * f h)) :=
      Filter.Eventually.of_forall fun h => posterior_norm_le_NL m n S hS Φ f hf y h
    exact integral_mono_of_nonneg hf2 hg2 hle2
  refine
    le_trans
      (MeasureTheory.norm_integral_le_integral_norm (μ := volume) (f :=
        fun h : EuclideanSpace ℝ (Fin n) => (noiseDensNL m n S hS Φ y h * f h) • h))
      ?_
  rw [← MeasureTheory.integral_const_mul]
  exact hmono

/-- Integrability of the nonlinear posterior-difference integrand under weighted `L¹` control. -/
theorem posterior_diff_integrable_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK) (y : EuclideanSpace ℝ (Fin m))
    (hintW :
      MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |f h - fK h|)
        volume) :
    MeasureTheory.Integrable (fun h => (noiseDensNL m n S hS Φ y h * (fK h - f h)) • h) volume := by
  have hndM := aemeasurable_noiseDensNL m n S hS Φ hΦ y
  have hfhM : MeasureTheory.AEStronglyMeasurable f volume :=
    (integrable_of_isPdf hf).aestronglyMeasurable
  have hfhKM : MeasureTheory.AEStronglyMeasurable fK volume :=
    (integrable_of_isPdf hfK).aestronglyMeasurable
  have hdiffM : AEMeasurable (fun h => noiseDensNL m n S hS Φ y h * (fK h - f h)) volume := by
    have h1 :
      (fun h => noiseDensNL m n S hS Φ y h * (fK h - f h)) =
        (fun h => noiseDensNL m n S hS Φ y h * fK h) -
          (fun h => noiseDensNL m n S hS Φ y h * f h) := by
      funext h
      rw [Pi.sub_apply, mul_sub]
    rw [h1]
    exact (hndM.mul hfhKM.aemeasurable).sub (hndM.mul hfhM.aemeasurable)
  have hvecM :
    MeasureTheory.AEStronglyMeasurable (fun h => (noiseDensNL m n S hS Φ y h * (fK h - f h)) • h)
      volume :=
    (hdiffM.smul (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint :
    MeasureTheory.Integrable
      (fun h => ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ * ((1 + ‖h‖) * |f h - fK h|))
      volume :=
    MeasureTheory.Integrable.smul ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ hintW
  have hnormle : ∀ h : EuclideanSpace ℝ (Fin n), ‖h‖ ≤ 1 + ‖h‖ :=
    fun h => by linarith [norm_nonneg h]
  refine MeasureTheory.Integrable.mono' hgint hvecM (Filter.Eventually.of_forall fun h => ?_)
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  calc
    ‖(noiseDensNL m n S hS Φ y h * (fK h - f h)) • h‖ =
        noiseDensNL m n S hS Φ y h * |fK h - f h| * ‖h‖ := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h))]
    _ = (noiseDensNL m n S hS Φ y h * ‖h‖) * |fK h - f h| := by ring
    _ ≤ (c₀ * (1 + ‖h‖)) * |fK h - f h| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (noiseDensNL_le_const m n S hS Φ y h) (hnormle h) (norm_nonneg _) hc₀pos.le)
        (abs_nonneg (fK h - f h))
    _ = c₀ * ((1 + ‖h‖) * |f h - fK h|) := by rw [mul_assoc, abs_sub_comm (fK h) (f h)]

/-- Integrability of the nonlinear `cmeNL` integrand, given a finite first moment of the prior. -/
theorem cme_integrable_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) (y : EuclideanSpace ℝ (Fin m))
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    MeasureTheory.Integrable
      (fun h => ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h) volume := by
  have hfypos : 0 < fyPDFNL m n S hS Φ f y := fy_pos_NL m n S hS Φ hΦ f hf y
  have hndM := aemeasurable_noiseDensNL m n S hS Φ hΦ y
  have hprod : AEMeasurable (fun h => noiseDensNL m n S hS Φ y h * f h) volume :=
    hndM.mul ((integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable)
  have hsM :
    AEMeasurable (fun h => (noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) volume := by
    have h1 :
      AEMeasurable (fun h => (1 / fyPDFNL m n S hS Φ f y) * (noiseDensNL m n S hS Φ y h * f h))
        volume :=
      hprod.const_mul (1 / fyPDFNL m n S hS Φ f y)
    have h2 :
      (fun h => (noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) = fun h =>
        (1 / fyPDFNL m n S hS Φ f y) * (noiseDensNL m n S hS Φ y h * f h) := by
      funext h
      ring
    rw [h2]
    exact h1
  have hvecM :
    MeasureTheory.AEStronglyMeasurable
      (fun h => ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h) volume :=
    (hsM.smul (measurable_id.aemeasurable)).aestronglyMeasurable
  have hgint :
    MeasureTheory.Integrable
      (fun h =>
        (((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ / fyPDFNL m n S hS Φ f y) *
          (‖h‖ * f h))
      volume :=
    MeasureTheory.Integrable.smul
      (((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹ / fyPDFNL m n S hS Φ f y) hfmom
  refine MeasureTheory.Integrable.mono' hgint hvecM (Filter.Eventually.of_forall fun h => ?_)
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  calc
    ‖((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h‖ =
        ‖h‖ * ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) := by
      rw [norm_smul, norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h)), abs_of_nonneg (hf.1 h),
        abs_of_nonneg (le_of_lt hfypos)]
      ring
    _ ≤ ‖h‖ * ((c₀ / fyPDFNL m n S hS Φ f y) * f h) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 : noiseDensNL m n S hS Φ y h * f h ≤ c₀ * f h :=
        mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hf.1 h)
      have h3 :
        (noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y ≤
          (c₀ * f h) / fyPDFNL m n S hS Φ f y :=
        (div_le_div_iff_of_pos_right hfypos).mpr h2
      exact h3.trans (le_of_eq (by ring))
    _ = (c₀ / fyPDFNL m n S hS Φ f y) * (‖h‖ * f h) := by ring

/-- Two-term decomposition of the nonlinear CME difference `cmeNL fK y − cmeNL f y`. -/
theorem cme_decomp_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (fK : EuclideanSpace ℝ (Fin n) → ℝ) (hfK : IsPdf fK) (y : EuclideanSpace ℝ (Fin m))
    (hfyK : fyPDFNL m n S hS Φ fK y ≠ 0) (hfy : fyPDFNL m n S hS Φ f y ≠ 0)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume)
    (hintW :
      MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => (1 + ‖h‖) * |f h - fK h|)
        volume) :
    cmeNL m n S hS Φ fK y - cmeNL m n S hS Φ f y =
      (1 / fyPDFNL m n S hS Φ fK y) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * (fK h - f h)) • h ∂volume +
        ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
            (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y)) •
          ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * f h) • h ∂volume := by
  classical
  have hfhM : MeasureTheory.AEStronglyMeasurable f volume :=
    (integrable_of_isPdf hf).aestronglyMeasurable
  have hfhKM : MeasureTheory.AEStronglyMeasurable fK volume :=
    (integrable_of_isPdf hfK).aestronglyMeasurable
  have hfmomK :
    MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fK h) volume := by
    have h1 : MeasureTheory.Integrable (fun h => ‖h‖ * |f h - fK h|) volume := by
      refine MeasureTheory.Integrable.mono' hintW ?_ (Filter.Eventually.of_forall fun h => ?_)
      · exact
          ((Continuous.aemeasurable
                  (by fun_prop : Continuous (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖))).mul
              ((by fun_prop :
                  MeasureTheory.AEStronglyMeasurable (fun h => |f h - fK h|)
                    volume).aemeasurable)).aestronglyMeasurable
      · show ‖‖h‖ * |f h - fK h|‖ ≤ (1 + ‖h‖) * |f h - fK h|
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
    have hsum : MeasureTheory.Integrable (fun h => ‖h‖ * |f h - fK h| + ‖h‖ * f h) volume :=
      h1.add hfmom
    have hfKm : MeasureTheory.AEStronglyMeasurable (fun h => ‖h‖ * fK h) volume :=
      ((Continuous.aemeasurable
              (by fun_prop : Continuous (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖))).mul
          hfhKM.aemeasurable).aestronglyMeasurable
    refine MeasureTheory.Integrable.mono' hsum hfKm (Filter.Eventually.of_forall fun h => ?_)
    show ‖‖h‖ * fK h‖ ≤ ‖h‖ * |f h - fK h| + ‖h‖ * f h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg h) (hfK.1 h))]
    have hmid : ‖h‖ * (|f h - fK h| + f h) = ‖h‖ * |f h - fK h| + ‖h‖ * f h := by rw [mul_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hmid.le
    have h2 := le_abs_self (fK h - f h)
    have h3 := abs_sub_comm (fK h) (f h)
    linarith
  have hI1 := cme_integrable_NL m n S hS Φ hΦ fK hfK y hfmomK
  have hI2 := cme_integrable_NL m n S hS Φ hΦ f hf y hfmom
  have hIa := posterior_diff_integrable_NL m n S hS Φ hΦ f hf fK hfK y hintW
  have hIb := posterior_integrable_NL m n S hS Φ hΦ f hf y hfmom
  have hstep1 :
    ∫ h : EuclideanSpace ℝ (Fin n),
        (((noiseDensNL m n S hS Φ y h * fK h) / fyPDFNL m n S hS Φ fK y) • h -
          ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h) ∂volume =
      ∫ h : EuclideanSpace ℝ (Fin n),
          ((noiseDensNL m n S hS Φ y h * fK h) / fyPDFNL m n S hS Φ fK y) • h ∂volume -
        ∫ h : EuclideanSpace ℝ (Fin n),
          ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h ∂volume :=
    MeasureTheory.integral_sub hI1 hI2
  calc
    cmeNL m n S hS Φ fK y - cmeNL m n S hS Φ f y =
        ∫ h : EuclideanSpace ℝ (Fin n),
            ((noiseDensNL m n S hS Φ y h * fK h) / fyPDFNL m n S hS Φ fK y) • h ∂volume -
          ∫ h : EuclideanSpace ℝ (Fin n),
            ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h ∂volume := by
      unfold cmeNL
      rfl
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          (((noiseDensNL m n S hS Φ y h * fK h) / fyPDFNL m n S hS Φ fK y) • h -
            ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h) ∂volume :=
      hstep1.symm
    _ =
        ∫ h : EuclideanSpace ℝ (Fin n),
          ((1 / fyPDFNL m n S hS Φ fK y) • ((noiseDensNL m n S hS Φ y h * (fK h - f h)) • h) +
            ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
                (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y)) •
              ((noiseDensNL m n S hS Φ y h * f h) • h)) ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      show
        ((noiseDensNL m n S hS Φ y h * fK h) / fyPDFNL m n S hS Φ fK y) • h -
            ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h =
          (1 / fyPDFNL m n S hS Φ fK y) • ((noiseDensNL m n S hS Φ y h * (fK h - f h)) • h) +
            ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
                (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y)) •
              ((noiseDensNL m n S hS Φ y h * f h) • h)
      have hscal :
        (noiseDensNL m n S hS Φ y h * fK h) / fyPDFNL m n S hS Φ fK y -
            (noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y =
          (1 / fyPDFNL m n S hS Φ fK y) * (noiseDensNL m n S hS Φ y h * (fK h - f h)) +
            ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
                (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y)) *
              (noiseDensNL m n S hS Φ y h * f h) := by
        field_simp
        ring
      rw [← sub_smul, hscal, add_smul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
    _ =
        (1 / fyPDFNL m n S hS Φ fK y) •
            ∫ h : EuclideanSpace ℝ (Fin n),
              (noiseDensNL m n S hS Φ y h * (fK h - f h)) • h ∂volume +
          ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
              (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * f h) • h ∂volume := by
      have hIa' :
        MeasureTheory.Integrable
          (fun h =>
            (1 / fyPDFNL m n S hS Φ fK y) • ((noiseDensNL m n S hS Φ y h * (fK h - f h)) • h))
          volume :=
        (MeasureTheory.Integrable.smul (1 / fyPDFNL m n S hS Φ fK y) hIa).congr
          (Filter.Eventually.of_forall fun h => by simp)
      have hIb' :
        MeasureTheory.Integrable
          (fun h =>
            ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
                (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y)) •
              ((noiseDensNL m n S hS Φ y h * f h) • h))
          volume :=
        (MeasureTheory.Integrable.smul
              ((fyPDFNL m n S hS Φ f y - fyPDFNL m n S hS Φ fK y) /
                (fyPDFNL m n S hS Φ fK y * fyPDFNL m n S hS Φ f y))
              hIb).congr
          (Filter.Eventually.of_forall fun h => by simp)
      rw [integral_add hIa' hIb', integral_smul _ _, integral_smul _ _]

/-- **Locally uniform convergence of the CME for nonlinear observations**: for any Borel
measurable observation operator `Φ : ℝ^n → ℝ^m` in the additive Gaussian model `Y = Φ(H) + N`
(`N ~ N(0, S)`), if `fh` is a PDF with finite first moment and `fhK` converges to `fh` in
weighted `L¹`, then `cmeNL fhK` converges to `cmeNL fh` uniformly on every closed ball in `ℝ^m`. -/
public theorem cme_uniform_balls_NL
    (m n : ℕ)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhKpdf : ∀ K, IsPdf (fhK K))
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
          ENNReal.ofReal ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖)
      atTop (nhds 0) := by
  classical
  obtain ⟨m', hm'pos, hmin⟩ := fy_min_pos_NL m n S hS Φ hΦ fh hfhpdf r hr
  have h2pi : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  have hSqrtpos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀pos : 0 < c₀ := inv_pos.mpr (mul_pos h2pi hSqrtpos)
  have hMfnneg : 0 ≤ ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume :=
    MeasureTheory.integral_nonneg fun h => mul_nonneg (norm_nonneg _) (hfhpdf.1 h)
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
            ENNReal.ofReal ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖ ≤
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
      uniform_convergence_fyNL m n S hS Φ hΦ fh hfhpdf fhK hfhKpdf hw ε₂ hε₂pos
    filter_upwards [Filter.eventually_ge_atTop (max K₀₁ K₀₂)] with K hK
    have hK₁ : K ≥ K₀₁ := le_trans (le_max_left _ _) hK
    have hK₂ : K ≥ K₀₂ := le_trans (le_max_right _ _) hK
    have hwK := hK₀₁ K hK₁
    have hfhm : MeasureTheory.AEStronglyMeasurable fh volume :=
      (integrable_of_isPdf hfhpdf).aestronglyMeasurable
    have hfhKm : MeasureTheory.AEStronglyMeasurable (fhK K) volume :=
      (integrable_of_isPdf (hfhKpdf K)).aestronglyMeasurable
    have hintW : MeasureTheory.Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
      weighted_diff_integrable n fh (fhK K) (integrable_of_isPdf hfhpdf)
        (integrable_of_isPdf (hfhKpdf K)) (lt_of_lt_of_le hwK le_top)
    have hwReal : ∫ h : EuclideanSpace ℝ (Fin n), (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ ε₂ := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
          (by fun_prop :
            MeasureTheory.AEStronglyMeasurable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume)]
      exact ENNReal.toReal_le_of_le_ofReal (le_of_lt hε₂pos) (le_of_lt hwK)
    have hΔfy :
      ∀ y : EuclideanSpace ℝ (Fin m),
        |fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y| ≤ c₀ * ε₂ :=
      fun y => hK₀₂ K hK₂ y
    refine iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal ?_
    have hy' : ‖y‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hy
      exact hy
    have hminy : m' ≤ fyPDFNL m n S hS Φ fh y := hmin y hy'
    have hΔy := hΔfy y
    have hc₀ε₂le : c₀ * ε₂ ≤ m' / 2 := by
      calc
        c₀ * ε₂ ≤ c₀ * Bnd := mul_le_mul_of_nonneg_left hε₂leBnd hc₀pos.le
        _ = c₀ * (m' / (2 * c₀)) := rfl
        _ = m' / 2 := by field_simp
    have hfyKlb : m' / 2 ≤ fyPDFNL m n S hS Φ (fhK K) y := by
      have h1 :
        fyPDFNL m n S hS Φ fh y - |fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y| ≤
          fyPDFNL m n S hS Φ (fhK K) y := by
        have hw2 :
          fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y ≤
            |fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y| :=
          le_abs_self _
        linarith
      linarith [h1, hΔy, hminy, hc₀ε₂le]
    have hfyKpos : 0 < fyPDFNL m n S hS Φ (fhK K) y := lt_of_lt_of_le hM₁pos hfyKlb
    have hfypos : 0 < fyPDFNL m n S hS Φ fh y := lt_of_lt_of_le hm'pos hminy
    have hfyKne : fyPDFNL m n S hS Φ (fhK K) y ≠ 0 := ne_of_gt hfyKpos
    have hfyne : fyPDFNL m n S hS Φ fh y ≠ 0 := ne_of_gt hfypos
    have hdec :=
      cme_decomp_NL m n S hS Φ hΦ fh hfhpdf (fhK K) (hfhKpdf K) y hfyKne hfyne hfmom hintW
    have hT1 :
      ‖(1 / fyPDFNL m n S hS Φ (fhK K) y) •
            ∫ h : EuclideanSpace ℝ (Fin n),
              (noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h ∂volume‖ ≤
        ε₂ * ((1 / M₁) * c₀) := by
      have hscal : 0 ≤ 1 / fyPDFNL m n S hS Φ (fhK K) y := le_of_lt (div_pos one_pos hfyKpos)
      have hpt :
        ∀ h : EuclideanSpace ℝ (Fin n),
          ‖(noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h‖ ≤
            c₀ * (‖h‖ * |fh h - (fhK K) h|) := by
        intro h
        calc
          ‖(noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h‖ =
              (noiseDensNL m n S hS Φ y h * ‖h‖) * |(fhK K) h - fh h| := by
            rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (le_of_lt (noiseDensNL_pos m n S hS Φ y h))]
            ring
          _ ≤ (c₀ * ‖h‖) * |(fhK K) h - fh h| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (noiseDensNL_le_const m n S hS Φ y h) le_rfl (norm_nonneg _) hc₀pos.le)
              (abs_nonneg ((fhK K) h - fh h))
          _ = c₀ * (‖h‖ * |fh h - (fhK K) h|) := by
            rw [abs_sub_comm ((fhK K) h) (fh h)]
            ring
      have hintAbs : MeasureTheory.Integrable (fun h => ‖h‖ * |fh h - fhK K h|) volume := by
        have habsM :
          MeasureTheory.AEStronglyMeasurable (fun h => ‖h‖ * |fh h - fhK K h|) volume := by fun_prop
        refine MeasureTheory.Integrable.mono' hintW habsM (Filter.Eventually.of_forall fun h => ?_)
        show ‖‖h‖ * |fh h - fhK K h|‖ ≤ (1 + ‖h‖) * |fh h - fhK K h|
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg (fh h - fhK K h))
      calc
        ‖(1 / fyPDFNL m n S hS Φ (fhK K) y) •
                ∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h ∂volume‖ =
            (1 / fyPDFNL m n S hS Φ (fhK K) y) *
              ‖∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h ∂volume‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_eq_self.mpr hscal]
        _ ≤
            (1 / fyPDFNL m n S hS Φ (fhK K) y) *
              ∫ h : EuclideanSpace ℝ (Fin n),
                ‖(noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h‖ ∂volume :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.norm_integral_le_integral_norm (μ := volume) (f :=
              fun h : EuclideanSpace ℝ (Fin n) =>
              (noiseDensNL m n S hS Φ y h * ((fhK K) h - fh h)) • h))
            hscal
        _ ≤
            (1 / fyPDFNL m n S hS Φ (fhK K) y) *
              ∫ h : EuclideanSpace ℝ (Fin n), c₀ * (‖h‖ * |fh h - fhK K h|) ∂volume :=
          mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => norm_nonneg _)
              (MeasureTheory.Integrable.smul c₀ hintAbs)
              (Filter.Eventually.of_forall fun h => hpt h))
            hscal
        _ ≤
            (1 / fyPDFNL m n S hS Φ (fhK K) y) *
              (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume) := by
          rw [MeasureTheory.integral_const_mul]
        _ ≤ (1 / M₁) * (c₀ * ε₂) := by
          have h1 : 1 / fyPDFNL m n S hS Φ (fhK K) y ≤ 1 / M₁ :=
            (div_le_div_iff_of_pos_left zero_lt_one hfyKpos hM₁pos).mpr hfyKlb
          have h2 :
            ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume ≤
              ∫ h : EuclideanSpace ℝ (Fin n), (1 + ‖h‖) * |fh h - fhK K h| ∂volume := by
            have hf2 : 0 ≤ᵐ[volume] (fun h => ‖h‖ * |fh h - fhK K h|) :=
              Filter.Eventually.of_forall fun h => mul_nonneg (norm_nonneg _) (abs_nonneg _)
            have hle2 :
              (fun h => ‖h‖ * |fh h - fhK K h|) ≤ᵐ[volume]
                (fun h => (1 + ‖h‖) * |fh h - fhK K h|) :=
              Filter.Eventually.of_forall fun h =>
                mul_le_mul_of_nonneg_right (by linarith [norm_nonneg h]) (abs_nonneg _)
            exact integral_mono_of_nonneg hf2 hintW hle2
          have hwReal2 : ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume ≤ ε₂ :=
            le_trans h2 hwReal
          have hcap :
            c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * |fh h - fhK K h| ∂volume ≤ c₀ * ε₂ :=
            mul_le_mul_of_nonneg_left hwReal2 hc₀pos.le
          exact mul_le_mul h1 hcap (by positivity) (le_of_lt (div_pos one_pos hM₁pos))
        _ = ε₂ * ((1 / M₁) * c₀) := by ring
    have hT2 :
      ‖((fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y) /
              (fyPDFNL m n S hS Φ (fhK K) y * fyPDFNL m n S hS Φ fh y)) •
            ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * fh h) • h ∂volume‖ ≤
        ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) := by
      have hBpos : 0 < fyPDFNL m n S hS Φ (fhK K) y * fyPDFNL m n S hS Φ fh y :=
        mul_pos hfyKpos hfypos
      have hJ := posterior_moment_bound_NL m n S hS Φ fh hfhpdf y hfmom
      calc
        ‖((fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y) /
                  (fyPDFNL m n S hS Φ (fhK K) y * fyPDFNL m n S hS Φ fh y)) •
                ∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensNL m n S hS Φ y h * fh h) • h ∂volume‖ =
            |fyPDFNL m n S hS Φ fh y - fyPDFNL m n S hS Φ (fhK K) y| /
                (fyPDFNL m n S hS Φ (fhK K) y * fyPDFNL m n S hS Φ fh y) *
              ‖∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensNL m n S hS Φ y h * fh h) • h ∂volume‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hBpos]
        _ ≤
            (c₀ * ε₂ / (fyPDFNL m n S hS Φ (fhK K) y * fyPDFNL m n S hS Φ fh y)) *
              ‖∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensNL m n S hS Φ y h * fh h) • h ∂volume‖ :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hBpos).mpr hΔy) (norm_nonneg _)
        _ ≤
            (c₀ * ε₂ / (M₁ * m')) *
              ‖∫ h : EuclideanSpace ℝ (Fin n),
                  (noiseDensNL m n S hS Φ y h * fh h) • h ∂volume‖ := by
          have hBle : M₁ * m' ≤ fyPDFNL m n S hS Φ (fhK K) y * fyPDFNL m n S hS Φ fh y :=
            mul_le_mul hfyKlb hminy hm'pos.le hfyKpos.le
          exact
            mul_le_mul_of_nonneg_right
              ((div_le_div_iff_of_pos_left (mul_pos hc₀pos hε₂pos) hBpos
                    (mul_pos hM₁pos hm'pos)).mpr
                hBle)
              (norm_nonneg _)
        _ ≤ (c₀ * ε₂ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume) :=
          mul_le_mul_of_nonneg_left hJ
            (div_nonneg (le_of_lt (mul_pos hc₀pos hε₂pos)) (le_of_lt (mul_pos hM₁pos hm'pos)))
        _ = ε₂ * ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) :=
          by ring
    rw [norm_sub_rev, hdec]
    refine le_trans (norm_add_le _ _) ?_
    have hDsplit :
      ε₂ * D =
        ε₂ * ((1 / M₁) * c₀) +
          ε₂ *
            ((c₀ / (M₁ * m')) * (c₀ * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume)) := by
      rw [hDdef]; ring
    have hε₂D : ε₂ * D ≤ ε' := by
      have h2 : ε₂ * D ≤ (ε' / D) * D := mul_le_mul_of_nonneg_right hε₂leBud (le_of_lt hDpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hDpos)] at h2
      exact h2
    linarith [hT1, hT2, hDsplit, hε₂D]
  refine
    tendsto_iSup_ofReal_of_eventually_le
      (fun K y => cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y) hmach

/-- Epsilon–delta form of `cme_uniform_balls_NL`: for every `ε > 0` there is a threshold
beyond which `‖ĥ^{(K)}(y) − ĥ(y)‖ ≤ ε` holds for all `y` in the ball simultaneously. -/
public theorem cme_uniform_balls_eps_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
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
          ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖ ≤ ε :=
  tendsto_iSup_norm_eps (fun K y => cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y)
    (cme_uniform_balls_NL m n S hS Φ hΦ fh hfhpdf hfmom fhK hfhKpdf hw r hr) ε hε

--
-- Shared nonlinear measure, continuity, pointwise convergence, and excess-MSE lemmas
--

/-- Rewrite `noiseDensNL` as a multivariate Gaussian PDF centered at `Φ h`, evaluated at `y`. -/
theorem noiseDensNL_eq_shifted (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    noiseDensNL m n S hS Φ y h = multivariateGaussianPDF m (Φ h).ofLp S hS y := by
  rw [noiseDensNL, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h),
    multivariateGaussianPDF_eq m (Φ h).ofLp S hS y]
  simp

/-- For each fixed `h ∈ ℝ^n`, the nonlinear noise density `y ↦ n(y − Φ h)` has unit Lebesgue
mass on `ℝ^m`. -/
theorem lintegral_noiseDensNL_one (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ∂volume = 1 := by
  simp_rw [noiseDensNL_eq_shifted m n S hS Φ _ h]
  have hint1 :
    ∫ y : EuclideanSpace ℝ (Fin m), multivariateGaussianPDF m (Φ h).ofLp S hS y ∂volume = 1 := by
    simpa using integral_multivariateGaussianPDF_one m (Φ h) S hS
  have hinteg :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => multivariateGaussianPDF m (Φ h).ofLp S hS y)
      volume :=
    Integrable.of_integral_ne_zero (by rw [hint1]; norm_num)
  have hnonneg :
    ∀ y : EuclideanSpace ℝ (Fin m), 0 ≤ multivariateGaussianPDF m (Φ h).ofLp S hS y := by
    intro y
    rw [← noiseDensNL_eq_shifted m n S hS Φ y h]
    exact (noiseDensNL_pos m n S hS Φ y h).le
  rw [← ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hnonneg), hint1,
    ENNReal.ofReal_one]

/-- Joint measurability of `(h, y) ↦ noiseDensNL m n S hS Φ y h` for measurable `Φ`. -/
theorem measurable_noiseDensNL_prod (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        noiseDensNL m n S hS Φ p.2 p.1) :=
  (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
    (measurable_snd.sub (hΦ.comp measurable_fst))

/-- Joint measurability of `(y, h) ↦ noiseDensNL m n S hS Φ y h` for measurable `Φ`. -/
theorem measurable_noiseDensNL_prod_swap (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ) :
    Measurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        noiseDensNL m n S hS Φ p.1 p.2) :=
  (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).measurable.comp
    (measurable_fst.sub (hΦ.comp measurable_snd))

/-- For any measurable `Φ` and any prior PDF `f`, the induced observation density `fyPDFNL` is a
PDF on `ℝ^m`. -/
theorem isPdf_fyPDFNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f) :
    IsPdf (fyPDFNL m n S hS Φ f) := by
  have hfy_nonneg : ∀ y : EuclideanSpace ℝ (Fin m), 0 ≤ fyPDFNL m n S hS Φ f y := fun y =>
    MeasureTheory.integral_nonneg fun h => mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hf.1 h)
  refine ⟨hfy_nonneg, ?_⟩
  have hnd_meas := measurable_noiseDensNL_prod_swap m n S hS Φ hΦ
  have hf_aem :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => f p.2)
      (volume.prod volume) :=
    (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (noiseDensNL m n S hS Φ p.1 p.2 * f p.2))
      (volume.prod volume) :=
    (hnd_meas.aemeasurable.mul hf_aem).ennreal_ofReal
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hfy_lint :
    ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFNL m n S hS Φ f y) =
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDensNL m n S hS Φ y h * f h) ∂volume := by
    intro y
    have hpos : ∀ h, 0 ≤ noiseDensNL m n S hS Φ y h * f h := fun h =>
      mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hf.1 h)
    have hprodM : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * f h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hinteg : Integrable (fun h => noiseDensNL m n S hS Φ y h * f h) volume := by
      refine
        Integrable.mono' ((integrable_of_isPdf hf).smul c₀) hprodM
          (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
      exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hf.1 h)
    exact ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hpos)
  have hlint_one :
    ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (fyPDFNL m n S hS Φ f y) ∂volume = 1 := by
    calc
      ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (fyPDFNL m n S hS Φ f y) ∂volume =
          ∫⁻ y : EuclideanSpace ℝ (Fin m),
            ∫⁻ h : EuclideanSpace ℝ (Fin n),
              ENNReal.ofReal (noiseDensNL m n S hS Φ y h * f h) ∂volume ∂volume := by
        simp_rw [hfy_lint]
      _ =
          ∫⁻ h : EuclideanSpace ℝ (Fin n),
            ∫⁻ y : EuclideanSpace ℝ (Fin m),
              ENNReal.ofReal (noiseDensNL m n S hS Φ y h * f h) ∂volume ∂volume := by
        rw [lintegral_lintegral_swap hprod_aem]
      _ =
          ∫⁻ h : EuclideanSpace ℝ (Fin n),
            (∫⁻ y : EuclideanSpace ℝ (Fin m),
                ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ∂volume) *
              ENNReal.ofReal (f h) ∂volume := by
        refine lintegral_congr fun h => ?_
        have hfac :
          (fun y : EuclideanSpace ℝ (Fin m) =>
              ENNReal.ofReal (noiseDensNL m n S hS Φ y h * f h)) =
            fun y => ENNReal.ofReal (noiseDensNL m n S hS Φ y h) * ENNReal.ofReal (f h) :=
          funext fun y => ENNReal.ofReal_mul (noiseDensNL_pos m n S hS Φ y h).le
        rw [hfac, lintegral_mul_const]
        exact (hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      _ = ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (f h) ∂volume := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_noiseDensNL_one m n S hS Φ h, one_mul]
      _ = ENNReal.ofReal (∫ h : EuclideanSpace ℝ (Fin n), f h ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hf)
            (Filter.Eventually.of_forall hf.1)).symm
      _ = 1 := by rw [hf.2, ENNReal.ofReal_one]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfy_nonneg)
      (fy_cont_NL m n S hS Φ hΦ f hf).aestronglyMeasurable,
    hlint_one]
  simp

/-- `obsLawNL` is a probability measure whenever `fh` is a PDF and `Φ` is measurable. -/
theorem isProbabilityMeasure_obsLawNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    IsProbabilityMeasure (obsLawNL m n S hS Φ fh) := by
  have hpdf := isPdf_fyPDFNL m n S hS Φ hΦ fh hfhpdf
  refine ⟨?_⟩
  rw [obsLawNL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_isPdf hpdf)
      (Filter.Eventually.of_forall hpdf.1),
    hpdf.2, ENNReal.ofReal_one]

/-- Factor the observation density `fyPDFNL` out of `cmeNL`. -/
theorem cmeNL_eq_inv_smul_integral (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    cmeNL m n S hS Φ f y =
      (fyPDFNL m n S hS Φ f y)⁻¹ •
        ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * f h) • h ∂volume := by
  unfold cmeNL
  have heq :
    (fun h : EuclideanSpace ℝ (Fin n) =>
        ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h) =
      fun h => (fyPDFNL m n S hS Φ f y)⁻¹ • ((noiseDensNL m n S hS Φ y h * f h) • h) := by
    funext h
    rw [div_eq_inv_mul, mul_smul]
  rw [heq, integral_smul]

/-- Continuity of `y ↦ cmeNL m n S hS Φ f y` on `ℝ^m` for any measurable `Φ` and finite-first-moment
PDF `f`. -/
theorem continuous_cmeNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsPdf f)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * f h) volume) :
    Continuous (fun y => cmeNL m n S hS Φ f y) := by
  classical
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hnum_cont :
    Continuous
      (fun y : EuclideanSpace ℝ (Fin m) =>
        ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * f h) • h ∂volume) := by
    have hFm :
      ∀ y : EuclideanSpace ℝ (Fin m),
        AEStronglyMeasurable
          (fun h : EuclideanSpace ℝ (Fin n) => (noiseDensNL m n S hS Φ y h * f h) • h) volume :=
      fun y =>
      (((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
              (integrable_of_isPdf hf).aestronglyMeasurable.aemeasurable).smul
          measurable_id.aemeasurable).aestronglyMeasurable
    have hbnd :
      ∀ (y : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
        ‖(noiseDensNL m n S hS Φ y h * f h) • h‖ ≤ c₀ * (‖h‖ * f h) :=
      fun y h => posterior_norm_le_NL m n S hS Φ f hf y h
    have hbint : Integrable (fun h : EuclideanSpace ℝ (Fin n) => c₀ * (‖h‖ * f h)) volume :=
      hfmom.smul c₀
    have hcont :
      ∀ h : EuclideanSpace ℝ (Fin n),
        Continuous
          (fun y : EuclideanSpace ℝ (Fin m) => (noiseDensNL m n S hS Φ y h * f h) • h) := by
      intro h
      have hndc : Continuous (fun y : EuclideanSpace ℝ (Fin m) => noiseDensNL m n S hS Φ y h) :=
        (multivariateGaussianPDF_continuous m (0 : Fin m → ℝ) S hS).comp
          (continuous_id.sub continuous_const)
      exact (hndc.mul continuous_const).smul continuous_const
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact
      MeasureTheory.continuousAt_of_dominated (x₀ := y)
        (bound := fun h : EuclideanSpace ℝ (Fin n) => c₀ * (‖h‖ * f h))
        (Filter.Eventually.of_forall hFm)
        (Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall (hbnd x)) hbint
        (Filter.Eventually.of_forall fun h => (hcont h).continuousAt)
  have hden_cont : Continuous (fun y => (fyPDFNL m n S hS Φ f y)⁻¹) :=
    (fy_cont_NL m n S hS Φ hΦ f hf).inv₀ fun y => (fy_pos_NL m n S hS Φ hΦ f hf y).ne'
  have heq :
    (fun y => cmeNL m n S hS Φ f y) = fun y =>
      (fyPDFNL m n S hS Φ f y)⁻¹ •
        ∫ h : EuclideanSpace ℝ (Fin n), (noiseDensNL m n S hS Φ y h * f h) • h ∂volume :=
    funext fun y => cmeNL_eq_inv_smul_integral m n S hS Φ f y
  rw [heq]
  exact hden_cont.smul hnum_cont

/-- Pointwise convergence everywhere of the nonlinear CME sequence `ĥ^{(K)}(y) → ĥ(y)`. -/
theorem cme_tendsto_pointwise_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : MeasureTheory.Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun K => cmeNL m n S hS Φ (fhK K) y) atTop (𝓝 (cmeNL m n S hS Φ fh y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set r : ℝ := ‖y‖ + 1
  have hr : 0 < r := by positivity
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hsup := cme_uniform_balls_NL m n S hS Φ hΦ fh hfhpdf hfmom fhK hfhKpdf hw r hr
  have h0 :
    Tendsto (fun K => ENNReal.ofReal ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup (fun _ => bot_le)
      (fun K => le_iSup₂_of_le y hy_mem le_rfl)
  have h1 :
    Tendsto
      (fun K =>
        ENNReal.toReal (ENNReal.ofReal ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖))
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) (by simp)).tendsto.comp h0
  have h2 :
    Tendsto (fun K => ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖) atTop (𝓝 0) :=
    Tendsto.congr' (Filter.Eventually.of_forall fun K => by simp) h1
  simpa only [norm_sub_rev] using h2

/-- Joint `AEMeasurable` of the nonlinear joint density `(h, y) ↦ fh h * noiseDensNL m n S hS Φ y h`. -/
theorem aemeasurable_jointDensity_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        fh p.1 * noiseDensNL m n S hS Φ p.2 p.1)
      (volume.prod volume) :=
  ((integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
    (measurable_noiseDensNL_prod m n S hS Φ hΦ).aemeasurable

/-- The `H`-marginal of `jointLawNL` has density `fh`. -/
theorem jointLawNL_map_fst (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    (jointLawNL m n S hS Φ fh).map Prod.fst =
      volume.withDensity (fun h => ENNReal.ofReal (fh h)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, jointLawNL, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1))
      ((volume.restrict s).prod volume) :=
    ((aemeasurable_jointDensity_NL m n S hS Φ hΦ fh hfhpdf).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)).ennreal_ofReal
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := by
    ext p; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hprod_aem]
  refine lintegral_congr fun h => ?_
  have hfac :
    (fun y : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (fh h * noiseDensNL m n S hS Φ y h)) =
      fun y => ENNReal.ofReal (fh h) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) :=
    funext fun y => ENNReal.ofReal_mul (hfhpdf.1 h)
  rw [hfac, lintegral_const_mul, lintegral_noiseDensNL_one m n S hS Φ h, mul_one]
  exact
    ((measurable_noiseDensNL_prod m n S hS Φ hΦ).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal

/-- The `Y`-marginal of `jointLawNL` is `obsLawNL`. -/
theorem jointLawNL_map_snd (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) :
    (jointLawNL m n S hS Φ fh).map Prod.snd = obsLawNL m n S hS Φ fh := by
  ext t ht
  rw [Measure.map_apply measurable_snd ht, jointLawNL, obsLawNL,
    withDensity_apply _ (measurable_snd ht), withDensity_apply _ ht]
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1))
      (volume.prod (volume.restrict t)) :=
    ((aemeasurable_jointDensity_NL m n S hS Φ hΦ fh hfhpdf).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)).ennreal_ofReal
  have hpre : Prod.snd ⁻¹' t = (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ t := by
    ext p; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hprod_aem]
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  refine lintegral_congr fun y => ?_
  have hpos : ∀ h, 0 ≤ noiseDensNL m n S hS Φ y h * fh h := fun h =>
    mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h)
  have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
    ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
        (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hinteg : Integrable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume := by
    refine
      Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
  rw [show fyPDFNL m n S hS Φ fh y = ∫ h, noiseDensNL m n S hS Φ y h * fh h ∂volume from rfl,
    ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hpos)]
  refine lintegral_congr fun h => by rw [mul_comm]

/-- Conditional Jensen inequality for the nonlinear posterior mean. -/
theorem norm_sq_cmeNL_le (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖cmeNL m n S hS Φ fh y‖ ^ 2 ≤
      (∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h) ∂volume) /
        fyPDFNL m n S hS Φ fh y := by
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hden_pos : 0 < fyPDFNL m n S hS Φ fh y := fy_pos_NL m n S hS Φ hΦ fh hfhpdf y
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun h =>
    (noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y
  have hw_nn : ∀ h, 0 ≤ w h := fun h =>
    div_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h)) hden_pos.le
  have hnd_int : Integrable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume := by
    have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine
      Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
  have hw_int : Integrable w volume := hnd_int.div_const (fyPDFNL m n S hS Φ fh y)
  have hw_one : ∫ h, w h ∂volume = 1 := by
    show ∫ h, (noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y ∂volume = 1
    rw [integral_div]
    exact div_self hden_pos.ne'
  have hwn_int : Integrable (fun h => w h * ‖h‖) volume := by
    have hint :=
      (posterior_integrable_NL m n S hS Φ hΦ fh hfhpdf y hfmom).norm.div_const
        (fyPDFNL m n S hS Φ fh y)
    refine hint.congr (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h))]
    simp only [w]; ring
  have hw2_int : Integrable (fun h => w h * ‖h‖ ^ 2) volume := by
    have hpm : AEStronglyMeasurable (fun h => w h * ‖h‖ ^ 2) volume :=
      hw_int.aestronglyMeasurable.mul (continuous_norm.pow 2).aestronglyMeasurable
    refine
      Integrable.mono' (hfmom2.const_mul (c₀ / fyPDFNL m n S hS Φ fh y)) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn h) (sq_nonneg _))]
    calc
      w h * ‖h‖ ^ 2 = (noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ fh y) * (‖h‖ ^ 2 * fh h) :=
        by simp only [w]; ring
      _ ≤ (c₀ / fyPDFNL m n S hS Φ fh y) * (‖h‖ ^ 2 * fh h) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) hden_pos.le)
          (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))
  set t : ℝ := ‖cmeNL m n S hS Φ fh y‖
  have ht_le : t ≤ ∫ h, w h * ‖h‖ ∂volume := by
    calc
      t = ‖∫ h, w h • h ∂volume‖ := rfl
      _ ≤ ∫ h, ‖w h • h‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ h, w h * ‖h‖ ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn h)]
  have hamgm : 2 * t * (∫ h, w h * ‖h‖ ∂volume) ≤ t ^ 2 + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
    have hpt : ∀ h, 2 * t * (w h * ‖h‖) ≤ t ^ 2 * w h + w h * ‖h‖ ^ 2 := fun h => by
      nlinarith [sq_nonneg (t - ‖h‖), hw_nn h]
    calc
      2 * t * (∫ h, w h * ‖h‖ ∂volume) = ∫ h, 2 * t * (w h * ‖h‖) ∂volume := by
        rw [integral_const_mul]
      _ ≤ ∫ h, (t ^ 2 * w h + w h * ‖h‖ ^ 2) ∂volume :=
        integral_mono (hwn_int.const_mul (2 * t)) ((hw_int.const_mul (t ^ 2)).add hw2_int) hpt
      _ = t ^ 2 * (∫ h, w h ∂volume) + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
        rw [integral_add (hw_int.const_mul (t ^ 2)) hw2_int, integral_const_mul]
      _ = t ^ 2 + ∫ h, w h * ‖h‖ ^ 2 ∂volume := by rw [hw_one, mul_one]
  have hsq_le : t ^ 2 ≤ ∫ h, w h * ‖h‖ ^ 2 ∂volume := by
    have ht_nn : 0 ≤ t := norm_nonneg _
    nlinarith
  have hrhs_eq :
    ∫ h, w h * ‖h‖ ^ 2 ∂volume =
      (∫ h, ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h) ∂volume) / fyPDFNL m n S hS Φ fh y := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [w]; ring
  rw [← hrhs_eq]
  exact hsq_le

/-- If `fh` has finite second moment, then the optimal nonlinear CME lies in `L²(obsLawNL)`. -/
theorem integrable_norm_sq_cmeNL_obsLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume) :
    Integrable (fun y => ‖cmeNL m n S hS Φ fh y‖ ^ 2) (obsLawNL m n S hS Φ fh) := by
  have hcme_cont := continuous_cmeNL m n S hS Φ hΦ fh hfhpdf hfmom
  refine ⟨(hcme_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg _)]
  have hfy_meas : Measurable (fyPDFNL m n S hS Φ fh) :=
    (fy_cont_NL m n S hS Φ hΦ fh hfhpdf).measurable
  rw [obsLawNL,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun y => ENNReal.ofReal (fyPDFNL m n S hS Φ fh y))
      (g := fun y => ENNReal.ofReal (‖cmeNL m n S hS Φ fh y‖ ^ 2))
      hfy_meas.ennreal_ofReal.aemeasurable
      ((hcme_cont.measurable.norm.pow_const 2).ennreal_ofReal).aemeasurable]
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hpt :
    ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFNL m n S hS Φ fh y) * ENNReal.ofReal (‖cmeNL m n S hS Φ fh y‖ ^ 2) ≤
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensNL m n S hS Φ y h)) ∂volume := by
    intro y
    have hden_pos : 0 < fyPDFNL m n S hS Φ fh y := fy_pos_NL m n S hS Φ hΦ fh hfhpdf y
    have hle := norm_sq_cmeNL_le m n S hS Φ hΦ fh hfhpdf hfmom hfmom2 y
    have hmul :
      fyPDFNL m n S hS Φ fh y * ‖cmeNL m n S hS Φ fh y‖ ^ 2 ≤
        ∫ h, ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h) ∂volume := by
      have := mul_le_mul_of_nonneg_left hle hden_pos.le
      rwa [mul_div_cancel₀ _ hden_pos.ne'] at this
    have hint : Integrable (fun h => ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h)) volume := by
      have hpm :
        AEStronglyMeasurable (fun h => ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h)) volume :=
        (continuous_norm.pow 2).aestronglyMeasurable.mul
          ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
              (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine Integrable.mono' (hfmom2.const_mul c₀) hpm (Filter.Eventually.of_forall fun h => ?_)
      have hnn : 0 ≤ ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h) =
            noiseDensNL m n S hS Φ y h * (‖h‖ ^ 2 * fh h) := by ring
        _ ≤ c₀ * (‖h‖ ^ 2 * fh h) :=
          mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h)
            (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))
    calc
      ENNReal.ofReal (fyPDFNL m n S hS Φ fh y) * ENNReal.ofReal (‖cmeNL m n S hS Φ fh y‖ ^ 2) =
          ENNReal.ofReal (fyPDFNL m n S hS Φ fh y * ‖cmeNL m n S hS Φ fh y‖ ^ 2) :=
        (ENNReal.ofReal_mul hden_pos.le).symm
      _ ≤ ENNReal.ofReal (∫ h, ‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h) ∂volume) :=
        ENNReal.ofReal_le_ofReal hmul
      _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (noiseDensNL m n S hS Φ y h * fh h)) ∂volume :=
        ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun h =>
            mul_nonneg (sq_nonneg _) (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h)))
      _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensNL m n S hS Φ y h)) ∂volume :=
        lintegral_congr fun h => by congr 1; ring
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (‖p.1‖ ^ 2 * (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1)))
      (volume.prod volume) :=
    (((continuous_norm.pow 2).measurable.comp measurable_fst).aemeasurable.mul
        (aemeasurable_jointDensity_NL m n S hS Φ hΦ fh hfhpdf)).ennreal_ofReal
  calc
    ∫⁻ y,
          ENNReal.ofReal (fyPDFNL m n S hS Φ fh y) *
            ENNReal.ofReal (‖cmeNL m n S hS Φ fh y‖ ^ 2) ∂volume ≤
        ∫⁻ y, ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensNL m n S hS Φ y h)) ∂volume ∂volume :=
      lintegral_mono hpt
    _ = ∫⁻ h, ∫⁻ y, ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensNL m n S hS Φ y h)) ∂volume ∂volume :=
      (lintegral_lintegral_swap hprod_aem).symm
    _ = ∫⁻ h, ENNReal.ofReal (‖h‖ ^ 2 * fh h) ∂volume := by
      refine lintegral_congr fun h => ?_
      have hfac :
        (fun y : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal (‖h‖ ^ 2 * (fh h * noiseDensNL m n S hS Φ y h))) =
          fun y =>
          ENNReal.ofReal (‖h‖ ^ 2 * fh h) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) := by
        funext y
        rw [show
            ‖h‖ ^ 2 * (fh h * noiseDensNL m n S hS Φ y h) =
              (‖h‖ ^ 2 * fh h) * noiseDensNL m n S hS Φ y h
            by ring,
          ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      rw [hfac, lintegral_const_mul, lintegral_noiseDensNL_one m n S hS Φ h, mul_one]
      exact
        ((measurable_noiseDensNL_prod m n S hS Φ hΦ).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal
    _ = ENNReal.ofReal (∫ h, ‖h‖ ^ 2 * fh h ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hfmom2
          (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Orthogonality identity for nonlinear observations on `jointLawNL`. -/
theorem integral_inner_sub_cmeNL_eq_zero (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hg_meas : AEStronglyMeasurable g (obsLawNL m n S hS Φ fh))
    (hg_L2 : Integrable (fun y => ‖g y‖ ^ 2) (obsLawNL m n S hS Φ fh)) :
    ∫ p,
        inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2)
          (cmeNL m n S hS Φ fh p.2 - p.1) ∂(jointLawNL m n S hS Φ fh) =
      0 := by
  have hmap_fst := jointLawNL_map_fst m n S hS Φ hΦ fh hfhpdf
  have hmap_snd := jointLawNL_map_snd m n S hS Φ hΦ fh hfhpdf
  have hcme_L2 := integrable_norm_sq_cmeNL_obsLaw m n S hS Φ hΦ fh hfhpdf hfmom hfmom2
  have hcme_cont := continuous_cmeNL m n S hS Φ hΦ fh hfhpdf hfmom
  have hg_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g p.2‖ ^ 2)
      (jointLawNL m n S hS Φ fh) :=
    (integrable_map_measure (μ := jointLawNL m n S hS Φ fh) (f := Prod.snd) (g := fun y =>
          ‖g y‖ ^ 2)
          (by rw [hmap_snd]; exact hg_L2.aestronglyMeasurable)
          measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hcme_sq_j :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖cmeNL m n S hS Φ fh p.2‖ ^ 2)
      (jointLawNL m n S hS Φ fh) :=
    (integrable_map_measure (μ := jointLawNL m n S hS Φ fh) (f := Prod.snd) (g := fun y =>
          ‖cmeNL m n S hS Φ fh y‖ ^ 2)
          (by rw [hmap_snd]; exact hcme_L2.aestronglyMeasurable)
          measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hH_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖p.1‖ ^ 2)
      (jointLawNL m n S hS Φ fh) := by
    have hH_marg :
      Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2)
        (volume.withDensity (fun h => ENNReal.ofReal (fh h))) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => sq_nonneg _),
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun h => ENNReal.ofReal (fh h)) (g := fun h =>
          ENNReal.ofReal (‖h‖ ^ 2))
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          ((continuous_norm.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have heq :
        (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2)) =
          fun h => ENNReal.ofReal (‖h‖ ^ 2 * fh h) :=
        funext fun h => by rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ∫⁻ h, ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2) ∂volume < ⊤
      rw [heq, ←
        ofReal_integral_eq_lintegral_ofReal hfmom2
          (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      exact ENNReal.ofReal_lt_top
    exact
      (integrable_map_measure (μ := jointLawNL m n S hS Φ fh) (f := Prod.fst) (g := fun h =>
            ‖h‖ ^ 2)
            (by rw [hmap_fst]; exact hH_marg.aestronglyMeasurable)
            measurable_fst.aemeasurable).mp
        (by rwa [hmap_fst])
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1))
      (volume.prod volume) :=
    (aemeasurable_jointDensity_NL m n S hS Φ hΦ fh hfhpdf).ennreal_ofReal
  have hg_aem_j :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => g p.2)
      (jointLawNL m n S hS Φ fh) :=
    hg_meas.comp_quasiMeasurePreserving ⟨measurable_snd, by rw [hmap_snd]⟩
  have hinner_aem :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1))
      (jointLawNL m n S hS Φ fh) :=
    (hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).inner
      ((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub continuous_fst.aestronglyMeasurable)
  have hinner_int_j :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1))
      (jointLawNL m n S hS Φ fh) := by
    have hdom := (((hg_sq_j.add hcme_sq_j).const_mul 2).add ((hcme_sq_j.add hH_sq_j).const_mul 2))
    refine Integrable.mono' hdom hinner_aem (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have hcs :=
      abs_real_inner_le_norm (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1)
    have hamgm :
      ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ * ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ≤
        ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 + ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g p.2 - cmeNL m n S hS Φ fh p.2‖ - ‖cmeNL m n S hS Φ fh p.2 - p.1‖)]
    have h1 :
      ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 ≤ 2 * (‖g p.2‖ ^ 2 + ‖cmeNL m n S hS Φ fh p.2‖ ^ 2) := by
      have := norm_sub_le (g p.2) (cmeNL m n S hS Φ fh p.2)
      nlinarith [sq_nonneg (‖g p.2‖ - ‖cmeNL m n S hS Φ fh p.2‖), norm_nonneg (g p.2),
        norm_nonneg (cmeNL m n S hS Φ fh p.2), norm_nonneg (g p.2 - cmeNL m n S hS Φ fh p.2)]
    have h2 :
      ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ≤ 2 * (‖cmeNL m n S hS Φ fh p.2‖ ^ 2 + ‖p.1‖ ^ 2) := by
      have := norm_sub_le (cmeNL m n S hS Φ fh p.2) p.1
      nlinarith [sq_nonneg (‖cmeNL m n S hS Φ fh p.2‖ - ‖p.1‖),
        norm_nonneg (cmeNL m n S hS Φ fh p.2), norm_nonneg p.1,
        norm_nonneg (cmeNL m n S hS Φ fh p.2 - p.1)]
    change
      |inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1)| ≤
        2 * (‖g p.2‖ ^ 2 + ‖cmeNL m n S hS Φ fh p.2‖ ^ 2) +
          2 * (‖cmeNL m n S hS Φ fh p.2‖ ^ 2 + ‖p.1‖ ^ 2)
    linarith
  have hwd_eq :
    ∫ p,
        inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2)
          (cmeNL m n S hS Φ fh p.2 - p.1) ∂(jointLawNL m n S hS Φ fh) =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1) *
          inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2)
            (cmeNL m n S hS Φ fh p.2 - p.1) ∂(volume.prod volume) := by
    rw [jointLawNL,
      integral_withDensity_eq_integral_toReal_smul₀ hprod_aem
        (Filter.Eventually.of_forall fun p => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hnn : 0 ≤ fh p.1 * noiseDensNL m n S hS Φ p.2 p.1 :=
      mul_nonneg (hfhpdf.1 p.1) (noiseDensNL_pos m n S hS Φ p.2 p.1).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  have hprod_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1) *
          inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1))
      (volume.prod volume) := by
    have h :=
      (integrable_withDensity_iff_integrable_smul₀' hprod_aem
            (Filter.Eventually.of_forall fun p => ENNReal.ofReal_lt_top)).mp
        hinner_int_j
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hnn : 0 ≤ fh p.1 * noiseDensNL m n S hS Φ p.2 p.1 :=
      mul_nonneg (hfhpdf.1 p.1) (noiseDensNL_pos m n S hS Φ p.2 p.1).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
  rw [hwd_eq, integral_prod_symm _ hprod_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hnd_int : Integrable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume := by
    have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine
      Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
  have hpost_int := posterior_integrable_NL m n S hS Φ hΦ fh hfhpdf y hfmom
  have hvec_int :
    Integrable (fun h => (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h))
      volume := by
    have hrew :
      (fun h => (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h)) = fun h =>
        (noiseDensNL m n S hS Φ y h * fh h) • cmeNL m n S hS Φ fh y -
          (noiseDensNL m n S hS Φ y h * fh h) • h := by
      funext h; rw [mul_comm (fh h), smul_sub]
    rw [hrew]
    exact (hnd_int.smul_const (cmeNL m n S hS Φ fh y)).sub hpost_int
  have hvec_zero :
    ∫ h, (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h) ∂volume = 0 := by
    have hrew :
      (fun h => (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h)) = fun h =>
        (noiseDensNL m n S hS Φ y h * fh h) • cmeNL m n S hS Φ fh y -
          (noiseDensNL m n S hS Φ y h * fh h) • h := by
      funext h; rw [mul_comm (fh h), smul_sub]
    rw [hrew, integral_sub (hnd_int.smul_const _) hpost_int, integral_smul_const]
    have hcme_eq := cmeNL_eq_inv_smul_integral m n S hS Φ fh y
    have hden_ne : fyPDFNL m n S hS Φ fh y ≠ 0 := (fy_pos_NL m n S hS Φ hΦ fh hfhpdf y).ne'
    have hnum_eq :
      ∫ h, (noiseDensNL m n S hS Φ y h * fh h) • h ∂volume =
        fyPDFNL m n S hS Φ fh y • cmeNL m n S hS Φ fh y := by
      rw [hcme_eq, smul_smul, mul_inv_cancel₀ hden_ne, one_smul]
    rw [hnum_eq]
    exact sub_self _
  have hpull :
    ∫ h,
        (fh h * noiseDensNL m n S hS Φ y h) *
          inner ℝ (g y - cmeNL m n S hS Φ fh y) (cmeNL m n S hS Φ fh y - h) ∂volume =
      inner ℝ (g y - cmeNL m n S hS Φ fh y)
        (∫ h, (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h) ∂volume) := by
    have hcomm := (innerSL ℝ (g y - cmeNL m n S hS Φ fh y)).integral_comp_comm hvec_int
    calc
      ∫ h,
            (fh h * noiseDensNL m n S hS Φ y h) *
              inner ℝ (g y - cmeNL m n S hS Φ fh y) (cmeNL m n S hS Φ fh y - h) ∂volume =
          ∫ h,
            innerSL ℝ (g y - cmeNL m n S hS Φ fh y)
              ((fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h)) ∂volume := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        simp only [innerSL_apply_apply, real_inner_smul_right]
      _ =
          innerSL ℝ (g y - cmeNL m n S hS Φ fh y)
            (∫ h, (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h) ∂volume) :=
        hcomm
      _ =
          inner ℝ (g y - cmeNL m n S hS Φ fh y)
            (∫ h, (fh h * noiseDensNL m n S hS Φ y h) • (cmeNL m n S hS Φ fh y - h) ∂volume) :=
        rfl
  dsimp only
  rw [hpull, hvec_zero, inner_zero_right]
  rfl

/-- **Excess-MSE identity for nonlinear observations**: for any measurable `Φ` and any
`g ∈ L²(obsLawNL)`, `E‖g(Y) − H‖² = E‖g(Y) − ĥ(Y)‖² + E‖ĥ(Y) − H‖²`. -/
public theorem cme_excess_mse_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hg_meas : AEStronglyMeasurable g (obsLawNL m n S hS Φ fh))
    (hg_L2 : Integrable (fun y => ‖g y‖ ^ 2) (obsLawNL m n S hS Φ fh)) :
    ∫ p, ‖g p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh) =
      ∫ y, ‖g y - cmeNL m n S hS Φ fh y‖ ^ 2 ∂(obsLawNL m n S hS Φ fh) +
        ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh) := by
  have hmap_fst := jointLawNL_map_fst m n S hS Φ hΦ fh hfhpdf
  have hmap_snd := jointLawNL_map_snd m n S hS Φ hΦ fh hfhpdf
  have hcme_L2 := integrable_norm_sq_cmeNL_obsLaw m n S hS Φ hΦ fh hfhpdf hfmom hfmom2
  have hcme_cont := continuous_cmeNL m n S hS Φ hΦ fh hfhpdf hfmom
  have hg_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g p.2‖ ^ 2)
      (jointLawNL m n S hS Φ fh) :=
    (integrable_map_measure (μ := jointLawNL m n S hS Φ fh) (f := Prod.snd) (g := fun y =>
          ‖g y‖ ^ 2)
          (by rw [hmap_snd]; exact hg_L2.aestronglyMeasurable)
          measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hcme_sq_j :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖cmeNL m n S hS Φ fh p.2‖ ^ 2)
      (jointLawNL m n S hS Φ fh) :=
    (integrable_map_measure (μ := jointLawNL m n S hS Φ fh) (f := Prod.snd) (g := fun y =>
          ‖cmeNL m n S hS Φ fh y‖ ^ 2)
          (by rw [hmap_snd]; exact hcme_L2.aestronglyMeasurable)
          measurable_snd.aemeasurable).mp
      (by rwa [hmap_snd])
  have hH_sq_j :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖p.1‖ ^ 2)
      (jointLawNL m n S hS Φ fh) := by
    have hH_marg :
      Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2)
        (volume.withDensity (fun h => ENNReal.ofReal (fh h))) := by
      refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun h => sq_nonneg _),
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun h => ENNReal.ofReal (fh h)) (g := fun h =>
          ENNReal.ofReal (‖h‖ ^ 2))
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.ennreal_ofReal
          ((continuous_norm.pow 2).measurable.ennreal_ofReal).aemeasurable]
      have heq :
        (fun h : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2)) =
          fun h => ENNReal.ofReal (‖h‖ ^ 2 * fh h) :=
        funext fun h => by rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      change ∫⁻ h, ENNReal.ofReal (fh h) * ENNReal.ofReal (‖h‖ ^ 2) ∂volume < ⊤
      rw [heq, ←
        ofReal_integral_eq_lintegral_ofReal hfmom2
          (Filter.Eventually.of_forall fun h => mul_nonneg (sq_nonneg _) (hfhpdf.1 h))]
      exact ENNReal.ofReal_lt_top
    exact
      (integrable_map_measure (μ := jointLawNL m n S hS Φ fh) (f := Prod.fst) (g := fun h =>
            ‖h‖ ^ 2)
            (by rw [hmap_fst]; exact hH_marg.aestronglyMeasurable)
            measurable_fst.aemeasurable).mp
        (by rwa [hmap_fst])
  have hg_aem_j :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => g p.2)
      (jointLawNL m n S hS Φ fh) :=
    hg_meas.comp_quasiMeasurePreserving ⟨measurable_snd, by rw [hmap_snd]⟩
  have h1_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2)
      (jointLawNL m n S hS Φ fh) := by
    refine
      Integrable.mono' ((hg_sq_j.add hcme_sq_j).const_mul 2)
        ((hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).norm.pow 2)
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sub_le (g p.2) (cmeNL m n S hS Φ fh p.2)
    change ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 ≤ 2 * (‖g p.2‖ ^ 2 + ‖cmeNL m n S hS Φ fh p.2‖ ^ 2)
    nlinarith [sq_nonneg (‖g p.2‖ - ‖cmeNL m n S hS Φ fh p.2‖), norm_nonneg (g p.2),
      norm_nonneg (cmeNL m n S hS Φ fh p.2), norm_nonneg (g p.2 - cmeNL m n S hS Φ fh p.2)]
  have h2_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2)
      (jointLawNL m n S hS Φ fh) := by
    refine
      Integrable.mono' ((hcme_sq_j.add hH_sq_j).const_mul 2)
        (((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub
              continuous_fst.aestronglyMeasurable).norm.pow
          2)
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := norm_sub_le (cmeNL m n S hS Φ fh p.2) p.1
    change ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ≤ 2 * (‖cmeNL m n S hS Φ fh p.2‖ ^ 2 + ‖p.1‖ ^ 2)
    nlinarith [sq_nonneg (‖cmeNL m n S hS Φ fh p.2‖ - ‖p.1‖), norm_nonneg (cmeNL m n S hS Φ fh p.2),
      norm_nonneg p.1, norm_nonneg (cmeNL m n S hS Φ fh p.2 - p.1)]
  have hcross_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        2 * inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1))
      (jointLawNL m n S hS Φ fh) := by
    refine
      Integrable.mono' (h1_int.add h2_int)
        ((((hg_aem_j.sub (hcme_cont.comp continuous_snd).aestronglyMeasurable).inner
              ((hcme_cont.comp continuous_snd).aestronglyMeasurable.sub
                continuous_fst.aestronglyMeasurable)).const_mul
          2))
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hcs :=
      abs_real_inner_le_norm (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1)
    change
      2 * |inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1)| ≤
        ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 + ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2
    nlinarith [sq_nonneg (‖g p.2 - cmeNL m n S hS Φ fh p.2‖ - ‖cmeNL m n S hS Φ fh p.2 - p.1‖)]
  have hexp :
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => ‖g p.2 - p.1‖ ^ 2) = fun p =>
      (‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 +
          2 * inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1)) +
        ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 := by
    funext p
    have hsplit :
      g p.2 - p.1 = (g p.2 - cmeNL m n S hS Φ fh p.2) + (cmeNL m n S hS Φ fh p.2 - p.1) := by abel
    rw [hsplit, norm_add_sq_real]
  have h12_int :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 +
          2 * inner ℝ (g p.2 - cmeNL m n S hS Φ fh p.2) (cmeNL m n S hS Φ fh p.2 - p.1))
      (jointLawNL m n S hS Φ fh) :=
    h1_int.add hcross_int
  rw [hexp, integral_add h12_int h2_int, integral_add h1_int hcross_int, integral_const_mul,
    integral_inner_sub_cmeNL_eq_zero m n S hS Φ hΦ fh hfhpdf hfmom hfmom2 g hg_meas hg_L2,
    mul_zero, add_zero]
  have h1_push :
    ∫ p, ‖g p.2 - cmeNL m n S hS Φ fh p.2‖ ^ 2 ∂(jointLawNL m n S hS Φ fh) =
      ∫ y, ‖g y - cmeNL m n S hS Φ fh y‖ ^ 2 ∂(obsLawNL m n S hS Φ fh) := by
    have haesm :
      AEStronglyMeasurable (fun y => ‖g y - cmeNL m n S hS Φ fh y‖ ^ 2)
        ((jointLawNL m n S hS Φ fh).map Prod.snd) := by
      rw [hmap_snd]
      exact (hg_meas.sub hcme_cont.aestronglyMeasurable).norm.pow 2
    rw [← hmap_snd, integral_map measurable_snd.aemeasurable haesm]
  rw [h1_push]

--
-- Case (1): Globally bounded measurable observation operators (`‖Φ h‖ ≤ B`)
--

/-- Integrability of `y ↦ exp(A_exp * ‖y‖ - c_gauss * ‖y‖²)` on `ℝ^m` for `c_gauss > 0`. -/
theorem integrable_exp_linear_sub_quad (m : ℕ) (A_exp c_gauss : ℝ) (hc : 0 < c_gauss) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (A_exp * ‖y‖ - c_gauss * ‖y‖ ^ 2)) volume := by
  set S_iso : Matrix (Fin m) (Fin m) ℝ := (1 / c_gauss) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hS_iso : S_iso.PosDef := Matrix.PosDef.smul Matrix.PosDef.one (by positivity)
  set c_iso : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S_iso.det)⁻¹
  have hc_iso_pos : 0 < c_iso := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt S_iso.det := Real.sqrt_pos.mpr hS_iso.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  have hS_iso_inv : S_iso⁻¹ = c_gauss • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hmul : S_iso * (c_gauss • (1 : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
      simp only [S_iso, Matrix.mul_smul, mul_one, smul_smul]
      have : c_gauss * (1 / c_gauss) = 1 := by field_simp [hc.ne']
      rw [this, one_smul]
    exact Matrix.inv_eq_right_inv hmul
  have hiso_int :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin m) => multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso y)
      volume := by
    have h1 :
      ∫ y : EuclideanSpace ℝ (Fin m),
          multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso y ∂volume = 1 := by
      simpa using integral_multivariateGaussianPDF_one m (0 : EuclideanSpace ℝ (Fin m)) S_iso hS_iso
    exact Integrable.of_integral_ne_zero (by rw [h1]; norm_num)
  set K_dom : ℝ := Real.exp (A_exp ^ 2 / (2 * c_gauss)) / c_iso
  have haesm :
    AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (A_exp * ‖y‖ - c_gauss * ‖y‖ ^ 2)) volume :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_norm).sub
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  refine Integrable.mono' (hiso_int.const_mul K_dom) haesm (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hiso_eq :
    multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso y =
      c_iso * Real.exp (-(c_gauss / 2 * ‖y‖ ^ 2)) := by
    rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S_iso hS_iso y]
    simp only [sub_zero, hS_iso_inv, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
      smul_eq_mul, ← euclidean_norm_sq_eq_dotProduct y]
    change c_iso * Real.exp (-(c_gauss * ‖y‖ ^ 2 / 2)) =
      c_iso * Real.exp (-(c_gauss / 2 * ‖y‖ ^ 2))
    congr 2; ring
  have hcsq :
    A_exp * ‖y‖ - c_gauss * ‖y‖ ^ 2 ≤ A_exp ^ 2 / (2 * c_gauss) - c_gauss / 2 * ‖y‖ ^ 2 := by
    have hsq : 0 ≤ (c_gauss / 2) * (‖y‖ - A_exp / c_gauss) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hident :
      (c_gauss / 2) * (‖y‖ - A_exp / c_gauss) ^ 2 =
        c_gauss / 2 * ‖y‖ ^ 2 - A_exp * ‖y‖ + A_exp ^ 2 / (2 * c_gauss) := by
      field_simp [hc.ne']; ring
    linarith
  calc
    Real.exp (A_exp * ‖y‖ - c_gauss * ‖y‖ ^ 2) ≤
        Real.exp (A_exp ^ 2 / (2 * c_gauss) + -(c_gauss / 2 * ‖y‖ ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A_exp ^ 2 / (2 * c_gauss)) * Real.exp (-(c_gauss / 2 * ‖y‖ ^ 2)) :=
      Real.exp_add _ _
    _ = K_dom * multivariateGaussianPDF m (0 : Fin m → ℝ) S_iso hS_iso y := by
      rw [hiso_eq]
      simp only [K_dom]
      field_simp [hc_iso_pos.ne']

/-- Exponential growth bound on `cmeNL` when `‖Φ h‖ ≤ B` globally:
`‖cmeNL g y‖ ≤ exp(L₁ * ‖y‖ + C₁) * ∫ ‖h‖ * g h`. -/
theorem cme_exp_bound_of_bounded_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (B : ℝ) (hB : 0 ≤ B) (hΦ_bdd : ∀ h, ‖Φ h‖ ≤ B) :
    ∃ L₁ C₁ : ℝ,
      0 ≤ L₁ ∧ 0 ≤ C₁ ∧
        ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ),
          IsPdf g →
            Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * g h) volume →
            ∀ y : EuclideanSpace ℝ (Fin m),
              ‖cmeNL m n S hS Φ g y‖ ≤
                Real.exp (L₁ * ‖y‖ + C₁) * ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * g h ∂volume := by
  set Sinv_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) S⁻¹).toContinuousLinearMap
  obtain ⟨α, hα_pos, hα⟩ := posDef_quadForm_ge m S⁻¹ hS.inv
  obtain ⟨β, hβ_pos, hβ⟩ := matrix_quadForm_le m S⁻¹
  set L₁ : ℝ := 2 * ‖Sinv_clm‖ * B
  set C₁ : ℝ := β * B ^ 2 / 2
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
    have h := hS.inv.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hsym : ∀ a b : Fin m → ℝ, (S⁻¹ *ᵥ a) ⬝ᵥ b = (S⁻¹ *ᵥ b) ⬝ᵥ a := by
    intro a b
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSinv_symm]
  have hratio_pt :
    ∀ (y : EuclideanSpace ℝ (Fin m)) (h h' : EuclideanSpace ℝ (Fin n)),
      noiseDensNL m n S hS Φ y h ≤ Real.exp (L₁ * ‖y‖ + C₁) * noiseDensNL m n S hS Φ y h' := by
    intro y h h'
    set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
    have hc₀_pos : 0 < c₀ := by
      have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
      have h2 : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
      exact inv_pos.mpr (mul_pos h1 h2)
    rw [noiseDensNL, noiseDensNL, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h),
      multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h')]
    simp only [sub_zero]
    change
      c₀ * Real.exp (-((S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp / 2)) ≤
        Real.exp (L₁ * ‖y‖ + C₁) *
          (c₀ * Real.exp (-((S⁻¹ *ᵥ (y - Φ h').ofLp) ⬝ᵥ (y - Φ h').ofLp / 2)))
    rw [← mul_assoc, mul_comm (Real.exp (L₁ * ‖y‖ + C₁)) c₀, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
    have hexpand :
      ∀ u : EuclideanSpace ℝ (Fin m),
        (S⁻¹ *ᵥ (y - u).ofLp) ⬝ᵥ (y - u).ofLp =
          (S⁻¹ *ᵥ y.ofLp) ⬝ᵥ y.ofLp - 2 * ((S⁻¹ *ᵥ y.ofLp) ⬝ᵥ u.ofLp) +
            (S⁻¹ *ᵥ u.ofLp) ⬝ᵥ u.ofLp := by
      intro u
      have hsub : (y - u).ofLp = y.ofLp - u.ofLp := rfl
      rw [hsub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hsym u.ofLp y.ofLp]
      ring
    have hQdiff :
      (S⁻¹ *ᵥ (y - Φ h').ofLp) ⬝ᵥ (y - Φ h').ofLp - (S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp =
        -2 * ((S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h' - Φ h).ofLp) +
          (S⁻¹ *ᵥ (Φ h').ofLp) ⬝ᵥ (Φ h').ofLp - (S⁻¹ *ᵥ (Φ h).ofLp) ⬝ᵥ (Φ h).ofLp := by
      rw [hexpand (Φ h'), hexpand (Φ h)]
      have hlin :
        (S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h' - Φ h).ofLp =
          (S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h').ofLp - (S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h).ofLp := by
        exact dotProduct_sub _ _ _
      rw [hlin]; ring
    have hQu_nn : 0 ≤ (S⁻¹ *ᵥ (Φ h).ofLp) ⬝ᵥ (Φ h).ofLp := by
      have := hα (Φ h).ofLp
      rw [← euclidean_norm_sq_eq_dotProduct (Φ h)] at this
      nlinarith [sq_nonneg ‖Φ h‖]
    have hQu'_le : (S⁻¹ *ᵥ (Φ h').ofLp) ⬝ᵥ (Φ h').ofLp ≤ β * B ^ 2 := by
      calc
        (S⁻¹ *ᵥ (Φ h').ofLp) ⬝ᵥ (Φ h').ofLp ≤ β * ((Φ h').ofLp ⬝ᵥ (Φ h').ofLp) := hβ _
        _ = β * ‖Φ h'‖ ^ 2 := by rw [euclidean_norm_sq_eq_dotProduct]
        _ ≤ β * B ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bdd h') 2) hβ_pos.le
    have hcross :
      |(S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h' - Φ h).ofLp| ≤ ‖Sinv_clm‖ * ‖y‖ * (2 * B) := by
      have hinner :
        (S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h' - Φ h).ofLp = inner ℝ (Sinv_clm y) (Φ h' - Φ h) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rfl
      rw [hinner]
      calc
        |inner ℝ (Sinv_clm y) (Φ h' - Φ h)| ≤ ‖Sinv_clm y‖ * ‖Φ h' - Φ h‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (‖Sinv_clm‖ * ‖y‖) * (2 * B) := by
          refine mul_le_mul (Sinv_clm.le_opNorm y) ?_ (norm_nonneg _) (by positivity)
          calc
            ‖Φ h' - Φ h‖ ≤ ‖Φ h'‖ + ‖Φ h‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (hΦ_bdd h') (hΦ_bdd h)
            _ = 2 * B := by ring
    have hcross_neg : -((S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (Φ h' - Φ h).ofLp) ≤ ‖Sinv_clm‖ * ‖y‖ * (2 * B) :=
      le_trans (neg_le_abs _) hcross
    simp only [L₁, C₁]
    linarith
  refine ⟨L₁, C₁, by positivity, by positivity, fun g hg hgmom y => ?_⟩
  have hden_pos : 0 < fyPDFNL m n S hS Φ g y := fy_pos_NL m n S hS Φ hΦ g hg y
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hnd_int : Integrable (fun h' => noiseDensNL m n S hS Φ y h' * g h') volume := by
    have hpm : AEStronglyMeasurable (fun h' => noiseDensNL m n S hS Φ y h' * g h') volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          (integrable_of_isPdf hg).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine Integrable.mono' ((integrable_of_isPdf hg).smul c₀) hpm
      (Filter.Eventually.of_forall fun h' => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h').le (hg.1 h'))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h') (hg.1 h')
  have hratio_den :
    ∀ h : EuclideanSpace ℝ (Fin n),
      noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y ≤ Real.exp (L₁ * ‖y‖ + C₁) := by
    intro h
    rw [div_le_iff₀ hden_pos]
    calc
      noiseDensNL m n S hS Φ y h =
          ∫ h', noiseDensNL m n S hS Φ y h * g h' ∂volume := by
        rw [integral_const_mul, hg.2, mul_one]
      _ ≤ ∫ h', Real.exp (L₁ * ‖y‖ + C₁) * (noiseDensNL m n S hS Φ y h' * g h') ∂volume := by
        refine integral_mono ((integrable_of_isPdf hg).const_mul _) (hnd_int.const_mul _) fun h' => ?_
        have := mul_le_mul_of_nonneg_right (hratio_pt y h h') (hg.1 h')
        linarith
      _ = Real.exp (L₁ * ‖y‖ + C₁) * fyPDFNL m n S hS Φ g y := by
        rw [integral_const_mul]; rfl
  have hcme_int := cme_integrable_NL m n S hS Φ hΦ g hg y hgmom
  calc
    ‖cmeNL m n S hS Φ g y‖ ≤
        ∫ h, ‖((noiseDensNL m n S hS Φ y h * g h) / fyPDFNL m n S hS Φ g y) • h‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h, Real.exp (L₁ * ‖y‖ + C₁) * (‖h‖ * g h) ∂volume := by
      refine integral_mono hcme_int.norm (hgmom.const_mul _) fun h => ?_
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg
          (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hg.1 h)) hden_pos.le)]
      calc
        noiseDensNL m n S hS Φ y h * g h / fyPDFNL m n S hS Φ g y * ‖h‖ =
            (noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y) * (‖h‖ * g h) := by ring
        _ ≤ Real.exp (L₁ * ‖y‖ + C₁) * (‖h‖ * g h) :=
          mul_le_mul_of_nonneg_right (hratio_den h) (mul_nonneg (norm_nonneg _) (hg.1 h))
    _ = Real.exp (L₁ * ‖y‖ + C₁) * ∫ h, ‖h‖ * g h ∂volume := integral_const_mul _ _

/-- Integrability of `y ↦ exp(A_exp * ‖y‖)` under `obsLawNL` when `‖Φ h‖ ≤ B` globally. -/
theorem integrable_exp_obsLawNL_of_bounded (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (B : ℝ) (_hB : 0 ≤ B) (hΦ_bdd : ∀ h, ‖Φ h‖ ≤ B)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) (A_exp : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (A_exp * ‖y‖))
      (obsLawNL m n S hS Φ fh) := by
  obtain ⟨α, hα_pos, hα⟩ := posDef_quadForm_ge m S⁻¹ hS.inv
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  set C_fy : ℝ := c₀ * Real.exp (α * B ^ 2 / 2)
  have hC_fy_pos : 0 < C_fy := by positivity
  have hfy_le : ∀ y : EuclideanSpace ℝ (Fin m),
      fyPDFNL m n S hS Φ fh y ≤ C_fy * Real.exp (-(α / 4 * ‖y‖ ^ 2)) := by
    intro y
    have hnd_int : Integrable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume := by
      have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
        ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
            (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h))]
      exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
    calc
      fyPDFNL m n S hS Φ fh y ≤
          ∫ h, (C_fy * Real.exp (-(α / 4 * ‖y‖ ^ 2))) * fh h ∂volume := by
        refine integral_mono hnd_int ((integrable_of_isPdf hfhpdf).const_mul _) fun h => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hfhpdf.1 h)
        rw [noiseDensNL, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h)]
        simp only [sub_zero]
        change
          c₀ * Real.exp (-((S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp / 2)) ≤
            c₀ * Real.exp (α * B ^ 2 / 2) * Real.exp (-(α / 4 * ‖y‖ ^ 2))
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
        have htri : ‖y‖ ≤ ‖y - Φ h‖ + B := by
          calc
            ‖y‖ = ‖(y - Φ h) + Φ h‖ := by abel_nf
            _ ≤ ‖y - Φ h‖ + ‖Φ h‖ := norm_add_le _ _
            _ ≤ ‖y - Φ h‖ + B := by linarith [hΦ_bdd h]
        have hsq : ‖y‖ ^ 2 ≤ 2 * ‖y - Φ h‖ ^ 2 + 2 * B ^ 2 := by
          nlinarith [sq_nonneg (‖y - Φ h‖ - B), norm_nonneg y, norm_nonneg (y - Φ h)]
        have hq : α * ‖y - Φ h‖ ^ 2 ≤ (S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp := by
          rw [euclidean_norm_sq_eq_dotProduct]
          exact hα _
        nlinarith [hα_pos]
      _ = C_fy * Real.exp (-(α / 4 * ‖y‖ ^ 2)) := by
        rw [integral_const_mul, hfhpdf.2, mul_one]
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)]
  have hfy_meas : Measurable (fyPDFNL m n S hS Φ fh) :=
    (fy_cont_NL m n S hS Φ hΦ fh hfhpdf).measurable
  rw [obsLawNL,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun y => ENNReal.ofReal (fyPDFNL m n S hS Φ fh y))
      (g := fun y => ENNReal.ofReal (Real.exp (A_exp * ‖y‖)))
      hfy_meas.ennreal_ofReal.aemeasurable
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).measurable.ennreal_ofReal).aemeasurable]
  have hdom_int :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin m) => C_fy * Real.exp (A_exp * ‖y‖ - α / 4 * ‖y‖ ^ 2))
      volume :=
    (integrable_exp_linear_sub_quad m A_exp (α / 4) (by positivity)).const_mul C_fy
  calc
    ∫⁻ y, ENNReal.ofReal (fyPDFNL m n S hS Φ fh y) * ENNReal.ofReal (Real.exp (A_exp * ‖y‖)) ∂volume
        ≤ ∫⁻ y, ENNReal.ofReal (C_fy * Real.exp (A_exp * ‖y‖ - α / 4 * ‖y‖ ^ 2)) ∂volume := by
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_mul (fy_pos_NL m n S hS Φ hΦ fh hfhpdf y).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        fyPDFNL m n S hS Φ fh y * Real.exp (A_exp * ‖y‖) ≤
            (C_fy * Real.exp (-(α / 4 * ‖y‖ ^ 2))) * Real.exp (A_exp * ‖y‖) :=
          mul_le_mul_of_nonneg_right (hfy_le y) (Real.exp_pos _).le
        _ = C_fy * Real.exp (A_exp * ‖y‖ - α / 4 * ‖y‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = ENNReal.ofReal
          (∫ y, C_fy * Real.exp (A_exp * ‖y‖ - α / 4 * ‖y‖ ^ 2) ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hdom_int
        (Filter.Eventually.of_forall fun y => mul_nonneg hC_fy_pos.le (Real.exp_pos _).le)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Full-vector `L^q` convergence for globally bounded measurable `Φ`**: if `‖Φ h‖ ≤ B`
globally, `fh` has finite first moment, and `fhK → fh` in weighted `L¹`, then
`E‖ĥ^{(K)}(Y) − ĥ(Y)‖^q → 0` for *every* integer `q ≥ 1` (requiring no higher moment on `fh`
and no coercivity or clipping). -/
public theorem cme_Lpow_NL_of_bounded (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (B : ℝ) (hB : 0 ≤ B) (hΦ_bdd : ∀ h, ‖Φ h‖ ≤ B)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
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
          ‖cmeNL m n S hS Φ (fhK K) y - cmeNL m n S hS Φ fh y‖ ^ q ∂(obsLawNL m n S hS Φ fh))
      atTop (𝓝 0) := by
  obtain ⟨L₁, C₁, _, _, hexp_bnd⟩ := cme_exp_bound_of_bounded_NL m n S hS Φ hΦ B hB hΦ_bdd
  obtain ⟨K₀, hK₀⟩ := hw 1 one_pos
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  set M_f : ℝ := ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fh h ∂volume
  have hMf_nn : 0 ≤ M_f := integral_nonneg fun h => mul_nonneg (norm_nonneg _) (hfhpdf.1 h)
  -- Uniform first-moment bound `∫ ‖h‖ * fhK K h ≤ M_f + 1` for `K ≥ K₁`.
  have hmomK_le : ∀ K ≥ K₁, ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fhK K h ∂volume ≤ M_f + 1 := by
    intro K hK
    have hK₀' : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hKm' : K_mom ≤ K := le_trans (le_max_right _ _) hK
    have hintW : Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
      weighted_diff_integrable n fh (fhK K) (integrable_of_isPdf hfhpdf)
        (integrable_of_isPdf (hfhKpdf K)) (lt_trans (hK₀ K hK₀') ENNReal.ofReal_lt_top)
    have hW_le : ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
          hintW.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (le_of_lt (hK₀ K hK₀'))
    calc
      ∫ h, ‖h‖ * fhK K h ∂volume ≤
          ∫ h, (‖h‖ * fh h + (1 + ‖h‖) * |fh h - fhK K h|) ∂volume := by
        refine integral_mono (hK_mom K hKm') (hfmom.add hintW) fun h => ?_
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
      _ ≤ M_f + 1 := by linarith
  set M_dom : ℝ := (2 * M_f + 1) ^ q * Real.exp ((q : ℝ) * C₁)
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun y => M_dom * Real.exp (((q : ℝ) * L₁) * ‖y‖)
  have hbound_int : Integrable bound (obsLawNL m n S hS Φ fh) :=
    (integrable_exp_obsLawNL_of_bounded m n S hS Φ hΦ B hB hΦ_bdd fh hfhpdf
      ((q : ℝ) * L₁)).const_mul M_dom
  have htend_shift :
    Tendsto
      (fun k =>
        ∫ y,
          ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖ ^
            q ∂(obsLawNL m n S hS Φ fh))
      atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLawNL m n S hS Φ fh) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have hk_mom : K_mom ≤ k + K₁ := le_trans (le_max_right K₀ K_mom) (Nat.le_add_left K₁ k)
      have hc1 := continuous_cmeNL m n S hS Φ hΦ (fhK (k + K₁)) (hfhKpdf (k + K₁))
        (hK_mom (k + K₁) hk_mom)
      have hc2 := continuous_cmeNL m n S hS Φ hΦ fh hfhpdf hfmom
      exact ((hc1.sub hc2).norm.pow q).aestronglyMeasurable
    · intro k
      have hk₁ : K₁ ≤ k + K₁ := Nat.le_add_left K₁ k
      have hk_mom : K_mom ≤ k + K₁ := le_trans (le_max_right K₀ K_mom) hk₁
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      have h1 := hexp_bnd (fhK (k + K₁)) (hfhKpdf (k + K₁)) (hK_mom (k + K₁) hk_mom) y
      have h2 := hexp_bnd fh hfhpdf hfmom y
      have h3 := hmomK_le (k + K₁) hk₁
      have hsub :
        ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖ ≤
          (2 * M_f + 1) * Real.exp (L₁ * ‖y‖ + C₁) := by
        have htri := norm_sub_le (cmeNL m n S hS Φ (fhK (k + K₁)) y) (cmeNL m n S hS Φ fh y)
        have hexp_nn : 0 ≤ Real.exp (L₁ * ‖y‖ + C₁) := (Real.exp_pos _).le
        have h1' :
          ‖cmeNL m n S hS Φ (fhK (k + K₁)) y‖ ≤ Real.exp (L₁ * ‖y‖ + C₁) * (M_f + 1) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h3 hexp_nn)
        linarith
      calc
        ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖ ^ q ≤
            ((2 * M_f + 1) * Real.exp (L₁ * ‖y‖ + C₁)) ^ q :=
          pow_le_pow_left₀ (norm_nonneg _) hsub q
        _ = (2 * M_f + 1) ^ q * Real.exp (L₁ * ‖y‖ + C₁) ^ q := mul_pow _ _ _
        _ = (2 * M_f + 1) ^ q * Real.exp ((q : ℝ) * (L₁ * ‖y‖ + C₁)) := by
          rw [← Real.exp_nat_mul]
        _ = bound y := by
          simp only [bound, M_dom]
          rw [show (q : ℝ) * (L₁ * ‖y‖ + C₁) = (q : ℝ) * C₁ + ((q : ℝ) * L₁) * ‖y‖ by ring,
            Real.exp_add]
          ring
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_NL m n S hS Φ hΦ fh hfhpdf hfmom fhK hfhKpdf hw y
      have hsub :
        Tendsto (fun k => cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y) atTop
          (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr (hpt.comp (tendsto_add_atTop_nat K₁))
      have hnorm :
        Tendsto (fun k => ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖) atTop
          (𝓝 0) := by
        simpa only [norm_zero] using hsub.norm
      have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
      simpa only [zero_pow hq_ne] using hnorm.pow q
  exact (tendsto_add_atTop_iff_nat K₁).mp htend_shift

/-- **Asymptotic MSE optimality for globally bounded measurable `Φ`**: if `‖Φ h‖ ≤ B`
globally, `fh` has finite second moment, and `fhK → fh` in weighted `L¹`, then the MSE of
`cmeNL fhK` converges to the optimal MMSE of `cmeNL fh`. -/
public theorem cme_mse_NL_of_bounded (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (B : ℝ) (hB : 0 ≤ B) (hΦ_bdd : ∀ h, ‖Φ h‖ ≤ B)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K => ∫ p, ‖cmeNL m n S hS Φ (fhK K) p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))) := by
  obtain ⟨L₁, C₁, _, _, hexp_bnd⟩ := cme_exp_bound_of_bounded_NL m n S hS Φ hΦ B hB hΦ_bdd
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  have hev :
    (fun K => ∫ p, ‖cmeNL m n S hS Φ (fhK K) p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh)) =ᶠ[atTop]
      fun K =>
      (∫ y, ‖cmeNL m n S hS Φ (fhK K) y - cmeNL m n S hS Φ fh y‖ ^ 2 ∂(obsLawNL m n S hS Φ fh)) +
        ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh) := by
    refine Filter.eventually_atTop.mpr ⟨K_mom, fun K hK => ?_⟩
    have hg_cont := continuous_cmeNL m n S hS Φ hΦ (fhK K) (hfhKpdf K) (hK_mom K hK)
    set M_K : ℝ := ∫ h : EuclideanSpace ℝ (Fin n), ‖h‖ * fhK K h ∂volume
    have hMK_nn : 0 ≤ M_K := integral_nonneg fun h => mul_nonneg (norm_nonneg _) ((hfhKpdf K).1 h)
    have hg_L2 : Integrable (fun y => ‖cmeNL m n S hS Φ (fhK K) y‖ ^ 2) (obsLawNL m n S hS Φ fh) := by
      have hdom :=
        (integrable_exp_obsLawNL_of_bounded m n S hS Φ hΦ B hB hΦ_bdd fh hfhpdf
          (2 * L₁)).const_mul (M_K ^ 2 * Real.exp (2 * C₁))
      refine Integrable.mono' hdom (hg_cont.norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hexp_bnd (fhK K) (hfhKpdf K) (hK_mom K hK) y
      calc
        ‖cmeNL m n S hS Φ (fhK K) y‖ ^ 2 ≤ (Real.exp (L₁ * ‖y‖ + C₁) * M_K) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = M_K ^ 2 * Real.exp (L₁ * ‖y‖ + C₁) ^ 2 := by ring
        _ = M_K ^ 2 * Real.exp (2 * (L₁ * ‖y‖ + C₁)) := by
          rw [← Real.exp_nat_mul]; norm_cast
        _ = M_K ^ 2 * Real.exp (2 * C₁) * Real.exp (2 * L₁ * ‖y‖) := by
          rw [show 2 * (L₁ * ‖y‖ + C₁) = 2 * C₁ + 2 * L₁ * ‖y‖ by ring, Real.exp_add]
          ring
    exact
      cme_excess_mse_NL m n S hS Φ hΦ fh hfhpdf hfmom hfmom2 (cmeNL m n S hS Φ (fhK K))
        hg_cont.aestronglyMeasurable hg_L2
  have hL2 :=
    cme_Lpow_NL_of_bounded m n S hS Φ hΦ B hB hΦ_bdd fh hfhpdf hfmom fhK hfhKpdf hw
      (q := 2) (by norm_num)
  have hsum :
    Tendsto
      (fun K =>
        (∫ y, ‖cmeNL m n S hS Φ (fhK K) y - cmeNL m n S hS Φ fh y‖ ^ 2 ∂(obsLawNL m n S hS Φ fh)) +
          ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

--
-- Case (2): Coercive + affine-growth measurable observation operators
--

/-- Uniform linear growth bound on `cmeNL` from ball mass `≥ 1/4`, under affine upper growth
`‖Φ h‖ ≤ L * ‖h‖ + B` and linear coercivity `c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖`. -/
theorem cme_linear_bound_of_ball_mass_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΦ_coerc : ∀ h, c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖)
    (R : ℝ) (hR : 0 < R) :
    ∃ κ C : ℝ,
      0 < κ ∧
        0 < C ∧
        ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ),
          IsPdf g →
            (1 / 4 : ℝ) ≤ ∫ h in Metric.closedBall 0 R, g h ∂volume →
            ∀ y : EuclideanSpace ℝ (Fin m),
              ‖cmeNL m n S hS Φ g y‖ ≤ κ * ‖y‖ + C := by
  classical
  obtain ⟨α, hα_pos, hα⟩ := posDef_quadForm_ge m S⁻¹ hS.inv
  obtain ⟨β₀, _, hβ₀⟩ := matrix_quadForm_le m S⁻¹
  set β : ℝ := max α β₀
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos (le_max_left α β₀)
  have hα_le_β : α ≤ β := le_max_left α β₀
  have hβ : ∀ v : Fin m → ℝ, (S⁻¹ *ᵥ v) ⬝ᵥ v ≤ β * (v ⬝ᵥ v) := fun v =>
    le_trans (hβ₀ v)
      (mul_le_mul_of_nonneg_right (le_max_right α β₀)
        (by
          have := euclidean_norm_sq_eq_dotProduct (WithLp.toLp 2 v)
          rw [← this]; exact sq_nonneg _))
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
    have h2 : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
    exact inv_pos.mpr (mul_pos h1 h2)
  set M_R : ℝ := L * R + B
  have hMR_nn : 0 ≤ M_R := by positivity
  set κ : ℝ := 4 * Real.sqrt β / (c₁ * Real.sqrt α)
  have hκ_pos : 0 < κ := by
    have : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    have : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    positivity
  have hκ_ge : 4 / c₁ ≤ κ := by
    have hsq : Real.sqrt α ≤ Real.sqrt β := Real.sqrt_le_sqrt hα_le_β
    have hαs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    rw [show κ = (4 / c₁) * (Real.sqrt β / Real.sqrt α) by ring]
    have hratio : 1 ≤ Real.sqrt β / Real.sqrt α := (one_le_div hαs).mpr hsq
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hc₁]
  set c : ℝ := α * c₁ ^ 2 / 4
  have hc_pos : 0 < c := by positivity
  set C_tail : ℝ := 2 / Real.sqrt c
  have hCtail_pos : 0 < C_tail := by positivity
  set C : ℝ := κ * (M_R + c₂) + C_tail
  have hC_pos : 0 < C := by
    have : 0 ≤ κ * (M_R + c₂) := by positivity
    linarith
  refine ⟨κ, C, hκ_pos, hC_pos, fun g hg hball y => ?_⟩
  set M : ℝ := κ * (‖y‖ + M_R + c₂)
  have hM_nonneg : 0 ≤ M := by positivity
  have hMC : M + C_tail = κ * ‖y‖ + C := by simp only [M, C]; ring
  by_cases hint :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin n) =>
        ((noiseDensNL m n S hS Φ y h * g h) / fyPDFNL m n S hS Φ g y) • h)
      volume
  · have hden_pos : 0 < fyPDFNL m n S hS Φ g y := fy_pos_NL m n S hS Φ hΦ g hg y
    have hnd_int : Integrable (fun h => noiseDensNL m n S hS Φ y h * g h) volume := by
      have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * g h) volume :=
        ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
            (integrable_of_isPdf hg).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      refine Integrable.mono' ((integrable_of_isPdf hg).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hg.1 h))]
      exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hg.1 h)
    have hden_lb :
      (c₀ / 4) * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) ≤ fyPDFNL m n S hS Φ g y := by
      have hpt :
        ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          c₀ * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) * g h ≤
            noiseDensNL m n S hS Φ y h * g h := by
        intro h hh
        refine mul_le_mul_of_nonneg_right ?_ (hg.1 h)
        rw [noiseDensNL, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
        simp only [sub_zero]
        have hhR : ‖h‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
        have hvec_norm : ‖y - Φ h‖ ≤ ‖y‖ + M_R := by
          calc
            ‖y - Φ h‖ ≤ ‖y‖ + ‖Φ h‖ := norm_sub_le y (Φ h)
            _ ≤ ‖y‖ + (L * ‖h‖ + B) := by linarith [hΦ_upper h]
            _ ≤ ‖y‖ + (L * R + B) := by linarith [mul_le_mul_of_nonneg_left hhR hL]
        have hq_le :
          (S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp ≤ β * (‖y‖ + M_R) ^ 2 := by
          calc
            (S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp ≤ β * ((y - Φ h).ofLp ⬝ᵥ (y - Φ h).ofLp) :=
              hβ _
            _ = β * ‖y - Φ h‖ ^ 2 := by rw [euclidean_norm_sq_eq_dotProduct]
            _ ≤ β * (‖y‖ + M_R) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvec_norm 2) hβ_pos.le
        linarith
      have hset_le :
        ∫ h in Metric.closedBall 0 R, noiseDensNL m n S hS Φ y h * g h ∂volume ≤
          fyPDFNL m n S hS Φ g y :=
        setIntegral_le_integral hnd_int
          (Filter.Eventually.of_forall fun h =>
            mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hg.1 h))
      have hg_set_int : IntegrableOn g (Metric.closedBall 0 R) volume :=
        (integrable_of_isPdf hg).integrableOn
      calc
        (c₀ / 4) * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) =
            c₀ * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) * (1 / 4) := by ring
        _ ≤
            c₀ * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) *
              ∫ h in Metric.closedBall 0 R, g h ∂volume :=
          mul_le_mul_of_nonneg_left hball (by positivity)
        _ =
            ∫ h in Metric.closedBall 0 R,
              c₀ * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) * g h ∂volume := by
          rw [← integral_const_mul]
        _ ≤ ∫ h in Metric.closedBall 0 R, noiseDensNL m n S hS Φ y h * g h ∂volume :=
          setIntegral_mono_on (hg_set_int.const_mul _) hnd_int.integrableOn measurableSet_closedBall
            hpt
        _ ≤ fyPDFNL m n S hS Φ g y := hset_le
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun h =>
      (noiseDensNL m n S hS Φ y h * g h) / fyPDFNL m n S hS Φ g y
    have hw_nonneg : ∀ h, 0 ≤ w h := fun h =>
      div_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hg.1 h)) hden_pos.le
    have hw_int : Integrable w volume := hnd_int.div_const (fyPDFNL m n S hS Φ g y)
    have hw_one : ∫ h, w h ∂volume = 1 := by
      show ∫ h, (noiseDensNL m n S hS Φ y h * g h) / fyPDFNL m n S hS Φ g y ∂volume = 1
      rw [integral_div]
      exact div_self hden_pos.ne'
    have hpw : ∀ h : EuclideanSpace ℝ (Fin n), ‖w h • h‖ ≤ M * w h + C_tail * g h := by
      intro h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg h)]
      by_cases hinner : ‖h‖ ≤ M
      · have h1 : w h * ‖h‖ ≤ M * w h := by
          rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hinner (hw_nonneg h)
        linarith [mul_nonneg hCtail_pos.le (hg.1 h)]
      · have houter : M ≤ ‖h‖ := le_of_not_ge hinner
        have hsum_le : ‖y‖ + M_R + c₂ ≤ (c₁ / 4) * ‖h‖ := by
          have h4 : (4 / c₁) * (‖y‖ + M_R + c₂) ≤ ‖h‖ :=
            le_trans (mul_le_mul_of_nonneg_right hκ_ge (by positivity)) houter
          have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ c₁ / 4)
          have hcancel : (c₁ / 4) * ((4 / c₁) * (‖y‖ + M_R + c₂)) = ‖y‖ + M_R + c₂ := by
            field_simp [hc₁.ne']
          linarith
        have hdiff_ge : (3 * c₁ / 4) * ‖h‖ ≤ ‖y - Φ h‖ := by
          have hrev : ‖Φ h‖ - ‖y‖ ≤ ‖y - Φ h‖ := by
            rw [norm_sub_rev]
            exact norm_sub_norm_le (Φ h) y
          linarith [hΦ_coerc h]
        have hq_ge :
          α * (9 / 16) * c₁ ^ 2 * ‖h‖ ^ 2 ≤ (S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp := by
          have h1 : α * ‖y - Φ h‖ ^ 2 ≤ (S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp := by
            rw [euclidean_norm_sq_eq_dotProduct]
            exact hα _
          have h2 : ((3 * c₁ / 4) * ‖h‖) ^ 2 ≤ ‖y - Φ h‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff_ge 2
          nlinarith [hα_pos]
        have hball_le : β * (‖y‖ + M_R) ^ 2 ≤ (1 / 16) * α * c₁ ^ 2 * ‖h‖ ^ 2 := by
          have h1 : ‖y‖ + M_R ≤ ‖h‖ / κ := by
            rw [le_div_iff₀ hκ_pos]
            have : κ * (‖y‖ + M_R) ≤ κ * (‖y‖ + M_R + c₂) :=
              mul_le_mul_of_nonneg_left (by linarith) hκ_pos.le
            linarith
          have h2 : (‖y‖ + M_R) ^ 2 ≤ (‖h‖ / κ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : β * (‖h‖ / κ) ^ 2 = (1 / 16) * α * c₁ ^ 2 * ‖h‖ ^ 2 := by
            have hαs : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
            have hβs : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ_pos.le
            simp only [κ, div_pow, mul_pow, hαs, hβs]
            field_simp [hβ_pos.ne', hα_pos.ne', hc₁.ne']
            ring
          nlinarith [hβ_pos]
        have hratio_le :
          noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y ≤ 4 * Real.exp (-(c * ‖h‖ ^ 2)) := by
          have hnum :
            noiseDensNL m n S hS Φ y h =
              c₀ * Real.exp (-((S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp / 2)) := by
            rw [noiseDensNL, multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS (y - Φ h)]
            simp only [c₀, sub_zero, mul_inv]
          have hden_pos' : 0 < (c₀ / 4) * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2)) := by positivity
          calc
            noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y ≤
                noiseDensNL m n S hS Φ y h /
                  ((c₀ / 4) * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2))) :=
              div_le_div_of_nonneg_left (noiseDensNL_pos m n S hS Φ y h).le hden_pos' hden_lb
            _ =
                4 *
                  Real.exp
                    (-((S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp / 2 -
                        β * (‖y‖ + M_R) ^ 2 / 2)) := by
              rw [hnum]
              have hdiv :
                c₀ * Real.exp (-((S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp / 2)) /
                    ((c₀ / 4) * Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2))) =
                  4 *
                    (Real.exp (-((S⁻¹ *ᵥ (y - Φ h).ofLp) ⬝ᵥ (y - Φ h).ofLp / 2)) /
                      Real.exp (-(β * (‖y‖ + M_R) ^ 2 / 2))) := by
                field_simp [hc₀_pos.ne']
              rw [hdiv, ← Real.exp_sub]
              congr 2; ring
            _ ≤ 4 * Real.exp (-(c * ‖h‖ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              simp only [c]; linarith
        have htail : ‖h‖ * (noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y) ≤ C_tail := by
          calc
            ‖h‖ * (noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y) ≤
                ‖h‖ * (4 * Real.exp (-(c * ‖h‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left hratio_le (norm_nonneg _)
            _ = 4 * (‖h‖ * Real.exp (-(c * ‖h‖ ^ 2))) := by ring
            _ ≤ 4 * (1 / (2 * Real.sqrt c)) :=
              mul_le_mul_of_nonneg_left (mul_exp_neg_sq_le hc_pos (norm_nonneg _)) (by norm_num)
            _ = C_tail := by simp only [C_tail]; ring
        have hrew :
          w h * ‖h‖ = (‖h‖ * (noiseDensNL m n S hS Φ y h / fyPDFNL m n S hS Φ g y)) * g h := by
          simp only [w]; ring
        have h2 : w h * ‖h‖ ≤ C_tail * g h := by
          rw [hrew]
          exact mul_le_mul_of_nonneg_right htail (hg.1 h)
        linarith [mul_nonneg hM_nonneg (hw_nonneg h)]
    have hrhs_int : Integrable (fun h => M * w h + C_tail * g h) volume :=
      (hw_int.const_mul M).add ((integrable_of_isPdf hg).const_mul C_tail)
    calc
      ‖cmeNL m n S hS Φ g y‖ = ‖∫ h, w h • h ∂volume‖ := rfl
      _ ≤ ∫ h, ‖w h • h‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ h, (M * w h + C_tail * g h) ∂volume := integral_mono hint.norm hrhs_int hpw
      _ = M * (∫ h, w h ∂volume) + C_tail * (∫ h, g h ∂volume) := by
        rw [integral_add (hw_int.const_mul M) ((integrable_of_isPdf hg).const_mul C_tail),
          integral_const_mul, integral_const_mul]
      _ = M + C_tail := by rw [hw_one, hg.2, mul_one, mul_one]
      _ = κ * ‖y‖ + C := hMC
  · have hcme0 : cmeNL m n S hS Φ g y = 0 := integral_undef hint
    rw [hcme0, norm_zero]
    positivity

/-- Uniform-in-`K` linear growth bound for the nonlinear CME sequence under affine upper growth
and coercivity of `Φ`. -/
theorem cme_linear_bound_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΦ_coerc : ∀ h, c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    ∃ (K₀ : ℕ) (κ C : ℝ),
      0 < κ ∧
        0 < C ∧
        (∀ y : EuclideanSpace ℝ (Fin m), ‖cmeNL m n S hS Φ fh y‖ ≤ κ * ‖y‖ + C) ∧
        ∀ K ≥ K₀, ∀ y : EuclideanSpace ℝ (Fin m), ‖cmeNL m n S hS Φ (fhK K) y‖ ≤ κ * ‖y‖ + C := by
  obtain ⟨R, hR_pos, hR_mass⟩ := exists_ball_mass_ge_half fh hfhpdf
  obtain ⟨κ, C, hκ_pos, hC_pos, hbound⟩ :=
    cme_linear_bound_of_ball_mass_NL m n S hS Φ hΦ L B hL hB hΦ_upper c₁ c₂ hc₁ hc₂ hΦ_coerc R
      hR_pos
  obtain ⟨K₀, hK₀⟩ := hw (1 / 4) (by norm_num)
  refine ⟨K₀, κ, C, hκ_pos, hC_pos, hbound fh hfhpdf (by linarith), fun K hK => ?_⟩
  refine hbound (fhK K) (hfhKpdf K) ?_
  have hwK := hK₀ K hK
  have hintW : Integrable (fun h => (1 + ‖h‖) * |fh h - fhK K h|) volume :=
    weighted_diff_integrable n fh (fhK K) (integrable_of_isPdf hfhpdf)
      (integrable_of_isPdf (hfhKpdf K)) (lt_trans hwK ENNReal.ofReal_lt_top)
  have hW_le : ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume ≤ 1 / 4 := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
        hintW.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_of_lt hwK)
  have hdiff_le : ∫ h in Metric.closedBall 0 R, (fh h - fhK K h) ∂volume ≤ 1 / 4 := by
    have hsub_int : Integrable (fun h => fh h - fhK K h) volume :=
      (integrable_of_isPdf hfhpdf).sub (integrable_of_isPdf (hfhKpdf K))
    calc
      ∫ h in Metric.closedBall 0 R, (fh h - fhK K h) ∂volume ≤
          ∫ h in Metric.closedBall 0 R, (1 + ‖h‖) * |fh h - fhK K h| ∂volume := by
        refine setIntegral_mono_on hsub_int.integrableOn hintW.integrableOn
          measurableSet_closedBall fun h _ => ?_
        have h1 : fh h - fhK K h ≤ |fh h - fhK K h| := le_abs_self _
        have h2 : |fh h - fhK K h| ≤ (1 + ‖h‖) * |fh h - fhK K h| := by
          have : (1 : ℝ) ≤ 1 + ‖h‖ := by linarith [norm_nonneg h]
          nlinarith [abs_nonneg (fh h - fhK K h)]
        linarith
      _ ≤ ∫ h, (1 + ‖h‖) * |fh h - fhK K h| ∂volume :=
        setIntegral_le_integral hintW
          (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (abs_nonneg _))
      _ ≤ 1 / 4 := hW_le
  have hsplit :
    ∫ h in Metric.closedBall 0 R, (fh h - fhK K h) ∂volume =
      (∫ h in Metric.closedBall 0 R, fh h ∂volume) -
        ∫ h in Metric.closedBall 0 R, fhK K h ∂volume :=
    integral_sub (integrable_of_isPdf hfhpdf).integrableOn
      (integrable_of_isPdf (hfhKpdf K)).integrableOn
  linarith

/-- Finite `q`-th moment of `obsLawNL` under affine upper growth `‖Φ h‖ ≤ L * ‖h‖ + B` and
finite `q`-th prior moment. -/
theorem integrable_norm_pow_obsLawNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh) {q : ℕ} (hq : 1 ≤ q)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * fh h) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => ‖y‖ ^ q) (obsLawNL m n S hS Φ fh) := by
  refine ⟨(continuous_norm.pow q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun y => pow_nonneg (norm_nonneg y) q)]
  have hfy_meas : Measurable (fyPDFNL m n S hS Φ fh) :=
    (fy_cont_NL m n S hS Φ hΦ fh hfhpdf).measurable
  rw [obsLawNL,
    lintegral_withDensity_eq_lintegral_mul₀ (f := fun y => ENNReal.ofReal (fyPDFNL m n S hS Φ fh y))
      (g := fun y => ENNReal.ofReal (‖y‖ ^ q)) hfy_meas.ennreal_ofReal.aemeasurable
      ((continuous_norm.pow q).measurable.ennreal_ofReal).aemeasurable]
  have hMq_int := integrable_norm_pow_multivariateGaussianPDF m S hS hq
  set M_q : ℝ :=
    ∫ z : EuclideanSpace ℝ (Fin m),
      ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z ∂volume
  have hMq_nn : 0 ≤ M_q := integral_nonneg fun z => by
    refine mul_nonneg (pow_nonneg (norm_nonneg z) q) ?_
    rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hMq_lint :
    ∫⁻ z : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (‖z‖ ^ q) *
          ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z) ∂volume =
      ENNReal.ofReal M_q := by
    have hnn : ∀ z, 0 ≤ ‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z := by
      intro z
      refine mul_nonneg (pow_nonneg (norm_nonneg z) q) ?_
      rw [multivariateGaussianPDF_eq m (0 : Fin m → ℝ) S hS z]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    have hrew :
      (fun z : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (‖z‖ ^ q) *
            ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z)) =
        fun z => ENNReal.ofReal (‖z‖ ^ q * multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z) :=
      funext fun z => (ENNReal.ofReal_mul (pow_nonneg (norm_nonneg z) q)).symm
    rw [hrew, ← ofReal_integral_eq_lintegral_ofReal hMq_int (Filter.Eventually.of_forall hnn)]
  have hnd_meas := measurable_noiseDensNL_prod_swap m n S hS Φ hΦ
  have hf_aem :
    AEMeasurable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) => fh p.2)
      (volume.prod volume) :=
    (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hprod_aem :
    AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (‖p.1‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ p.1 p.2 * fh p.2))
      (volume.prod volume) :=
    (((continuous_norm.pow q).measurable.comp measurable_fst).ennreal_ofReal.aemeasurable).mul
      ((hnd_meas.aemeasurable.mul hf_aem).ennreal_ofReal)
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hfy_lint :
    ∀ y : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (fyPDFNL m n S hS Φ fh y) =
        ∫⁻ h : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (noiseDensNL m n S hS Φ y h * fh h) ∂volume := by
    intro y
    have hpos : ∀ h, 0 ≤ noiseDensNL m n S hS Φ y h * fh h := fun h =>
      mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h)
    have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hinteg : Integrable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume := by
      refine Integrable.mono' ((integrable_of_isPdf hfhpdf).smul c₀) hpm
        (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos h)]
      exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
    exact ofReal_integral_eq_lintegral_ofReal hinteg (Filter.Eventually.of_forall hpos)
  have hinner :
    ∀ h : EuclideanSpace ℝ (Fin n),
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ∂volume ≤
        ENNReal.ofReal (2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) := by
    intro h
    have hpw :
      ∀ y : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ≤
          ENNReal.ofReal (2 ^ q) *
              (ENNReal.ofReal (‖y - Φ h‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) +
            ENNReal.ofReal (2 ^ q * (2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) *
              ENNReal.ofReal (noiseDensNL m n S hS Φ y h) := by
      intro y
      have htri : ‖y‖ ≤ ‖y - Φ h‖ + (L * ‖h‖ + B) := by
        calc
          ‖y‖ = ‖(y - Φ h) + Φ h‖ := by abel_nf
          _ ≤ ‖y - Φ h‖ + ‖Φ h‖ := norm_add_le _ _
          _ ≤ ‖y - Φ h‖ + (L * ‖h‖ + B) := by linarith [hΦ_upper h]
      have hpow : ‖y‖ ^ q ≤ 2 ^ q * (‖y - Φ h‖ ^ q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q)) := by
        have hLB : (L * ‖h‖ + B) ^ q ≤ 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q) := by
          calc
            (L * ‖h‖ + B) ^ q ≤ 2 ^ q * ((L * ‖h‖) ^ q + B ^ q) :=
              add_pow_le_two_pow_mul (by positivity) hB q
            _ = 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q) := by rw [mul_pow]
        calc
          ‖y‖ ^ q ≤ (‖y - Φ h‖ + (L * ‖h‖ + B)) ^ q :=
            pow_le_pow_left₀ (norm_nonneg y) htri q
          _ ≤ 2 ^ q * (‖y - Φ h‖ ^ q + (L * ‖h‖ + B) ^ q) :=
            add_pow_le_two_pow_mul (norm_nonneg _) (by positivity) q
          _ ≤ 2 ^ q * (‖y - Φ h‖ ^ q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hLB) (by positivity)
      have hnd_nn : 0 ≤ noiseDensNL m n S hS Φ y h := (noiseDensNL_pos m n S hS Φ y h).le
      calc
        ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) =
            ENNReal.ofReal (‖y‖ ^ q * noiseDensNL m n S hS Φ y h) :=
          (ENNReal.ofReal_mul (pow_nonneg (norm_nonneg y) q)).symm
        _ ≤
            ENNReal.ofReal
              (2 ^ q * (‖y - Φ h‖ ^ q * noiseDensNL m n S hS Φ y h) +
                (2 ^ q * (2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) * noiseDensNL m n S hS Φ y h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right hpow hnd_nn
          linarith
        _ =
            ENNReal.ofReal (2 ^ q) *
                (ENNReal.ofReal (‖y - Φ h‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) +
              ENNReal.ofReal (2 ^ q * (2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) *
                ENNReal.ofReal (noiseDensNL m n S hS Φ y h) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) q),
            ENNReal.ofReal_mul (by positivity)]
    have hshift :
      ∫⁻ y : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (‖y - Φ h‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ∂volume =
        ENNReal.ofReal M_q := by
      have htr :=
        MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
          (fun z : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal (‖z‖ ^ q) *
              ENNReal.ofReal (multivariateGaussianPDF m (0 : Fin m → ℝ) S hS z))
          (Φ h)
      rw [← hMq_lint]
      simpa only [noiseDensNL] using htr
    have hnd_y_meas : Measurable (fun y => ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) :=
      (hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    have hm1' :
      Measurable
        (fun y : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (‖y - Φ h‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) :=
      (((continuous_id.sub continuous_const).norm.pow q).measurable.ennreal_ofReal).mul hnd_y_meas
    have hm1 :
      Measurable
        (fun y : EuclideanSpace ℝ (Fin m) =>
          ENNReal.ofReal (2 ^ q) *
            (ENNReal.ofReal (‖y - Φ h‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h))) :=
      measurable_const.mul hm1'
    calc
      ∫⁻ y, ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ∂volume ≤
          ∫⁻ y,
            (ENNReal.ofReal (2 ^ q) *
                (ENNReal.ofReal (‖y - Φ h‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) +
              ENNReal.ofReal (2 ^ q * (2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) *
                ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) ∂volume :=
        lintegral_mono hpw
      _ =
          ENNReal.ofReal (2 ^ q) * ENNReal.ofReal M_q +
            ENNReal.ofReal (2 ^ q * (2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) * 1 := by
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm1',
          lintegral_const_mul _ hnd_y_meas, hshift, lintegral_noiseDensNL_one m n S hS Φ h]
      _ = ENNReal.ofReal (2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) := by
        rw [mul_one, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hrhs_int :
    Integrable
      (fun h : EuclideanSpace ℝ (Fin n) =>
        2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q)) * fh h)
      volume := by
    have hrew :
      (fun h : EuclideanSpace ℝ (Fin n) =>
          2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q)) * fh h) =
        fun h =>
        (2 ^ q * (M_q + 2 ^ q * B ^ q)) * fh h + (2 ^ q * 2 ^ q * L ^ q) * (‖h‖ ^ q * fh h) := by
      funext h; ring
    rw [hrew]
    exact ((integrable_of_isPdf hfhpdf).const_mul _).add (hfmom.const_mul _)
  calc
    ∫⁻ y, ENNReal.ofReal (fyPDFNL m n S hS Φ fh y) * ENNReal.ofReal (‖y‖ ^ q) ∂volume =
        ∫⁻ y,
          ENNReal.ofReal (‖y‖ ^ q) *
            ∫⁻ h, ENNReal.ofReal (noiseDensNL m n S hS Φ y h * fh h) ∂volume ∂volume := by
      refine lintegral_congr fun y => by rw [mul_comm, hfy_lint y]
    _ =
        ∫⁻ y,
          ∫⁻ h,
            ENNReal.ofReal (‖y‖ ^ q) *
              ENNReal.ofReal (noiseDensNL m n S hS Φ y h * fh h) ∂volume ∂volume := by
      refine lintegral_congr fun y => ?_
      rw [← lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
    _ =
        ∫⁻ h,
          ∫⁻ y,
            ENNReal.ofReal (‖y‖ ^ q) *
              ENNReal.ofReal (noiseDensNL m n S hS Φ y h * fh h) ∂volume ∂volume :=
      lintegral_lintegral_swap hprod_aem
    _ =
        ∫⁻ h,
          (∫⁻ y, ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h) ∂volume) *
            ENNReal.ofReal (fh h) ∂volume := by
      refine lintegral_congr fun h => ?_
      have hfac :
        (fun y : EuclideanSpace ℝ (Fin m) =>
            ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h * fh h)) =
          fun y =>
          (ENNReal.ofReal (‖y‖ ^ q) * ENNReal.ofReal (noiseDensNL m n S hS Φ y h)) *
            ENNReal.ofReal (fh h) := by
        funext y
        rw [ENNReal.ofReal_mul (noiseDensNL_pos m n S hS Φ y h).le, mul_assoc]
      rw [hfac, lintegral_mul_const]
      exact
        ((continuous_norm.pow q).measurable.ennreal_ofReal).mul
          ((hnd_meas.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
    _ ≤
        ∫⁻ h,
          ENNReal.ofReal (2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q))) *
            ENNReal.ofReal (fh h) ∂volume :=
      lintegral_mono fun h => mul_le_mul_of_nonneg_right (hinner h) bot_le
    _ =
        ∫⁻ h,
          ENNReal.ofReal (2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q)) * fh h) ∂volume := by
      refine lintegral_congr fun h => (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal
          (∫ h, 2 ^ q * (M_q + 2 ^ q * (L ^ q * ‖h‖ ^ q + B ^ q)) * fh h ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Filter.Eventually.of_forall fun h => mul_nonneg (by positivity) (hfhpdf.1 h))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Full-vector `L^q` convergence for coercive + affine-growth measurable `Φ`**: if
`c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖ ≤ L * ‖h‖ + B` (`c₁ > 0`), `fh` has finite `q`-th moment, and
`fhK → fh` in weighted `L¹`, then `E‖ĥ^{(K)}(Y) − ĥ(Y)‖^q → 0`. -/
public theorem cme_Lpow_NL_of_coercive (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΦ_coerc : ∀ h, c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖)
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
    (hfmom_q : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ q * fh h) volume) :
    Tendsto
      (fun K =>
        ∫ y,
          ‖cmeNL m n S hS Φ (fhK K) y - cmeNL m n S hS Φ fh y‖ ^ q ∂(obsLawNL m n S hS Φ fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLawNL m n S hS Φ fh) :=
    isProbabilityMeasure_obsLawNL m n S hS Φ hΦ fh hfhpdf
  obtain ⟨K₀, κ, C, hκ_pos, hC_pos, hbound_fh, hbound_fhK⟩ :=
    cme_linear_bound_NL m n S hS Φ hΦ L B hL hB hΦ_upper c₁ c₂ hc₁ hc₂ hΦ_coerc fh hfhpdf fhK
      hfhKpdf hw
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  let bound : EuclideanSpace ℝ (Fin m) → ℝ := fun y => 2 ^ q * ((2 * κ) ^ q * ‖y‖ ^ q + (2 * C) ^ q)
  have hbound_int : Integrable bound (obsLawNL m n S hS Φ fh) := by
    have hpow_int :=
      integrable_norm_pow_obsLawNL m n S hS Φ hΦ L B hL hB hΦ_upper fh hfhpdf hq hfmom_q
    exact
      ((hpow_int.const_mul ((2 * κ) ^ q)).add (integrable_const ((2 * C) ^ q))).const_mul (2 ^ q)
  have htend_shift :
    Tendsto
      (fun k =>
        ∫ y,
          ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖ ^
            q ∂(obsLawNL m n S hS Φ fh))
      atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLawNL m n S hS Φ fh) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      have hk_mom : K_mom ≤ k + K₁ := le_trans (le_max_right K₀ K_mom) (Nat.le_add_left K₁ k)
      have hc1 := continuous_cmeNL m n S hS Φ hΦ (fhK (k + K₁)) (hfhKpdf (k + K₁))
        (hK_mom (k + K₁) hk_mom)
      have hc2 := continuous_cmeNL m n S hS Φ hΦ fh hfhpdf hfmom
      exact ((hc1.sub hc2).norm.pow q).aestronglyMeasurable
    · intro k
      have hk₀ : K₀ ≤ k + K₁ := le_trans (le_max_left K₀ K_mom) (Nat.le_add_left K₁ k)
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      have hlin :
        ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖ ≤ (2 * κ) * ‖y‖ + 2 * C := by
        have h1 := hbound_fhK (k + K₁) hk₀ y
        have h2 := hbound_fh y
        linarith [norm_sub_le (cmeNL m n S hS Φ (fhK (k + K₁)) y) (cmeNL m n S hS Φ fh y)]
      calc
        ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖ ^ q ≤
            ((2 * κ) * ‖y‖ + 2 * C) ^ q := pow_le_pow_left₀ (norm_nonneg _) hlin q
        _ ≤ 2 ^ q * (((2 * κ) * ‖y‖) ^ q + (2 * C) ^ q) :=
          add_pow_le_two_pow_mul (by positivity) (by positivity) q
        _ = bound y := by simp only [bound, mul_pow]
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_NL m n S hS Φ hΦ fh hfhpdf hfmom fhK hfhKpdf hw y
      have hsub :
        Tendsto (fun k => cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y) atTop
          (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr (hpt.comp (tendsto_add_atTop_nat K₁))
      have hnorm :
        Tendsto (fun k => ‖cmeNL m n S hS Φ (fhK (k + K₁)) y - cmeNL m n S hS Φ fh y‖) atTop
          (𝓝 0) := by
        simpa only [norm_zero] using hsub.norm
      have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
      simpa only [zero_pow hq_ne] using hnorm.pow q
  exact (tendsto_add_atTop_iff_nat K₁).mp htend_shift

/-- **Asymptotic MSE optimality for coercive + affine-growth measurable `Φ`**: if
`c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖ ≤ L * ‖h‖ + B` (`c₁ > 0`), `fh` has finite second moment, and
`fhK → fh` in weighted `L¹`, then the MSE of `cmeNL fhK` converges to the optimal MMSE of
`cmeNL fh`. -/
public theorem cme_mse_NL_of_coercive (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hΦ_upper : ∀ h, ‖Φ h‖ ≤ L * ‖h‖ + B)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΦ_coerc : ∀ h, c₁ * ‖h‖ - c₂ ≤ ‖Φ h‖)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) (hfhpdf : IsPdf fh)
    (hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume)
    (hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume)
    (fhK : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hfhKpdf : ∀ K, IsPdf (fhK K))
    (hw :
      ∀ ε > 0,
        ∃ K₀ : ℕ,
          ∀ K ≥ K₀,
            ∫⁻ h : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖h‖) * |fh h - fhK K h|) ∂volume <
              ENNReal.ofReal ε) :
    Tendsto
      (fun K => ∫ p, ‖cmeNL m n S hS Φ (fhK K) p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))) := by
  have : IsProbabilityMeasure (obsLawNL m n S hS Φ fh) :=
    isProbabilityMeasure_obsLawNL m n S hS Φ hΦ fh hfhpdf
  obtain ⟨K₀, κ, C, hκ_pos, hC_pos, _, hbound_fhK⟩ :=
    cme_linear_bound_NL m n S hS Φ hΦ L B hL hB hΦ_upper c₁ c₂ hc₁ hc₂ hΦ_coerc fh hfhpdf fhK
      hfhKpdf hw
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  set K₁ : ℕ := max K₀ K_mom
  have hpow_int :=
    integrable_norm_pow_obsLawNL m n S hS Φ hΦ L B hL hB hΦ_upper fh hfhpdf (q := 2) (by norm_num)
      hfmom2
  have hev :
    (fun K => ∫ p, ‖cmeNL m n S hS Φ (fhK K) p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh)) =ᶠ[atTop]
      fun K =>
      (∫ y, ‖cmeNL m n S hS Φ (fhK K) y - cmeNL m n S hS Φ fh y‖ ^ 2 ∂(obsLawNL m n S hS Φ fh)) +
        ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh) := by
    refine Filter.eventually_atTop.mpr ⟨K₁, fun K hK => ?_⟩
    have hk₀ : K₀ ≤ K := le_trans (le_max_left K₀ K_mom) hK
    have hk_mom : K_mom ≤ K := le_trans (le_max_right K₀ K_mom) hK
    have hg_cont := continuous_cmeNL m n S hS Φ hΦ (fhK K) (hfhKpdf K) (hK_mom K hk_mom)
    have hg_L2 : Integrable (fun y => ‖cmeNL m n S hS Φ (fhK K) y‖ ^ 2) (obsLawNL m n S hS Φ fh) := by
      have hdom := ((hpow_int.const_mul (κ ^ 2)).add (integrable_const (C ^ 2))).const_mul (2 ^ 2)
      refine Integrable.mono' hdom (hg_cont.norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        ‖cmeNL m n S hS Φ (fhK K) y‖ ^ 2 ≤ (κ * ‖y‖ + C) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbound_fhK K hk₀ y) 2
        _ ≤ 2 ^ 2 * ((κ * ‖y‖) ^ 2 + C ^ 2) :=
          add_pow_le_two_pow_mul (by positivity) (by positivity) 2
        _ = 2 ^ 2 * (κ ^ 2 * ‖y‖ ^ 2 + C ^ 2) := by rw [mul_pow]
    exact
      cme_excess_mse_NL m n S hS Φ hΦ fh hfhpdf hfmom hfmom2 (cmeNL m n S hS Φ (fhK K))
        hg_cont.aestronglyMeasurable hg_L2
  have hL2 :=
    cme_Lpow_NL_of_coercive m n S hS Φ hΦ L B hL hB hΦ_upper c₁ c₂ hc₁ hc₂ hΦ_coerc fh hfhpdf
      hfmom fhK hfhKpdf hw (q := 2) (by norm_num) hfmom2
  have hsum :
    Tendsto
      (fun K =>
        (∫ y, ‖cmeNL m n S hS Φ (fhK K) y - cmeNL m n S hS Φ fh y‖ ^ 2 ∂(obsLawNL m n S hS Φ fh)) +
          ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

--
-- Case (3): Radially clipped full-vector convergence for arbitrary measurable `Φ`
--

/-- If a prior PDF `fh` vanishes outside `closedBall 0 R`, then for any measurable `Φ` its
nonlinear CME satisfies `‖cmeNL m n S hS Φ fh y‖ ≤ R` for every `y ∈ ℝ^m`. -/
lemma norm_cmeNL_le_of_support_in_ball (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
    (R : ℝ) (_hR : 0 ≤ R) (fh : EuclideanSpace ℝ (Fin n) → ℝ)
    (hfhpdf : IsPdf fh) (hsupp : ∀ h : EuclideanSpace ℝ (Fin n), R < ‖h‖ → fh h = 0)
    (y : EuclideanSpace ℝ (Fin m)) : ‖cmeNL m n S hS Φ fh y‖ ≤ R := by
  unfold cmeNL
  have hfy_pos : 0 < fyPDFNL m n S hS Φ fh y := fy_pos_NL m n S hS Φ hΦ fh hfhpdf y
  set c₀ : ℝ := ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.sqrt S.det)⁻¹
  have hpost_int :
    Integrable (fun h : EuclideanSpace ℝ (Fin n) => noiseDensNL m n S hS Φ y h * fh h) volume := by
    have hpm : AEStronglyMeasurable (fun h => noiseDensNL m n S hS Φ y h * fh h) volume :=
      ((aemeasurable_noiseDensNL m n S hS Φ hΦ y).mul
          (integrable_of_isPdf hfhpdf).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine ((integrable_of_isPdf hfhpdf).const_mul c₀).mono' hpm (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h))]
    exact mul_le_mul_of_nonneg_right (noiseDensNL_le_const m n S hS Φ y h) (hfhpdf.1 h)
  have hpost_nn :
    ∀ h : EuclideanSpace ℝ (Fin n),
      0 ≤ (noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y :=
    fun h => div_nonneg (mul_nonneg (noiseDensNL_pos m n S hS Φ y h).le (hfhpdf.1 h)) hfy_pos.le
  calc
    ‖∫ h, ((noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y) • h ∂volume‖ ≤
        ∫ h, ‖((noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y) • h‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ h, ((noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y) * R ∂volume := by
      refine
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun h => norm_nonneg _)
          ((hpost_int.div_const _).mul_const R) (Filter.Eventually.of_forall fun h => ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (hpost_nn h)]
      by_cases hh : ‖h‖ ≤ R
      · exact mul_le_mul_of_nonneg_left hh (hpost_nn h)
      · simp [hsupp h (lt_of_not_ge hh)]
    _ = (∫ h, (noiseDensNL m n S hS Φ y h * fh h) / fyPDFNL m n S hS Φ fh y ∂volume) * R :=
      integral_mul_const _ _
    _ = ((∫ h, noiseDensNL m n S hS Φ y h * fh h ∂volume) / fyPDFNL m n S hS Φ fh y) * R := by
      rw [integral_div]
    _ = R := by
      change (fyPDFNL m n S hS Φ fh y / fyPDFNL m n S hS Φ fh y) * R = R
      rw [div_self hfy_pos.ne', one_mul]

/-- **Locally uniform convergence of the radially clipped nonlinear CME**: for an arbitrary
Borel measurable `Φ`, if `fh` is supported in `closedBall 0 R` and `fhK → fh` in weighted `L¹`,
then `ballClip R ∘ ĥ^{(K)}` converges uniformly to `ĥ` on every closed ball in `ℝ^m`. -/
public theorem clipped_cme_uniform_balls_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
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
          ENNReal.ofReal ‖cmeNL m n S hS Φ fh y - ballClip R (cmeNL m n S hS Φ (fhK K) y)‖)
      atTop (𝓝 0) := by
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  have hunif := cme_uniform_balls_NL m n S hS Φ hΦ fh hfhpdf hfmom fhK hfhKpdf hw r hr
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ => bot_le) fun K => ?_
  refine iSup₂_le fun y hy => ?_
  refine
    le_trans ?_
      (le_iSup₂
        (f := fun y _ => ENNReal.ofReal ‖cmeNL m n S hS Φ fh y - cmeNL m n S hS Φ (fhK K) y‖)
        y hy)
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_rev, norm_sub_rev (cmeNL m n S hS Φ fh y)]
  exact
    norm_ballClip_sub_le hR (cmeNL m n S hS Φ (fhK K) y) (cmeNL m n S hS Φ fh y)
      (norm_cmeNL_le_of_support_in_ball m n S hS Φ hΦ R hR fh hfhpdf hsupp y)

/-- **Full-vector `L^q` convergence of the radially clipped nonlinear CME**: for an arbitrary
Borel measurable `Φ` (no boundedness, coercivity, or continuity needed), if `fh` is supported
in `closedBall 0 R` and `fhK → fh` in weighted `L¹`, then
`E‖ballClip R (ĥ^{(K)}(Y)) − ĥ(Y)‖^q → 0` for every integer `q ≥ 1`. -/
public theorem clipped_cme_Lpow_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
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
          ‖ballClip R (cmeNL m n S hS Φ (fhK K) y) - cmeNL m n S hS Φ fh y‖ ^
            q ∂(obsLawNL m n S hS Φ fh))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (obsLawNL m n S hS Φ fh) :=
    isProbabilityMeasure_obsLawNL m n S hS Φ hΦ fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  have hcme_cont := continuous_cmeNL m n S hS Φ hΦ fh hfhpdf hfmom
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip hR
  have htend_shift :
    Tendsto
      (fun k =>
        ∫ y,
          ‖ballClip R (cmeNL m n S hS Φ (fhK (k + K_mom)) y) - cmeNL m n S hS Φ fh y‖ ^
            q ∂(obsLawNL m n S hS Φ fh))
      atTop (𝓝 0) := by
    have h0 : ∫ _y : EuclideanSpace ℝ (Fin m), (0 : ℝ) ∂(obsLawNL m n S hS Φ fh) = 0 := by simp
    rw [← h0]
    refine
      tendsto_integral_of_dominated_convergence (fun _ => (2 * R) ^ q) ?_
        (integrable_const ((2 * R) ^ q)) ?_ ?_
    · intro k
      have hcK :=
        continuous_cmeNL m n S hS Φ hΦ (fhK (k + K_mom)) (hfhKpdf (k + K_mom))
          (hK_mom (k + K_mom) (Nat.le_add_left K_mom k))
      exact (((hclip_cont.comp hcK).sub hcme_cont).norm.pow q).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
      have h1 : ‖ballClip R (cmeNL m n S hS Φ (fhK (k + K_mom)) y)‖ ≤ R := norm_ballClip_le hR _
      have h2 : ‖cmeNL m n S hS Φ fh y‖ ≤ R :=
        norm_cmeNL_le_of_support_in_ball m n S hS Φ hΦ R hR fh hfhpdf hsupp y
      have hsub :
        ‖ballClip R (cmeNL m n S hS Φ (fhK (k + K_mom)) y) - cmeNL m n S hS Φ fh y‖ ≤ 2 * R := by
        linarith [norm_sub_le (ballClip R (cmeNL m n S hS Φ (fhK (k + K_mom)) y))
          (cmeNL m n S hS Φ fh y)]
      exact pow_le_pow_left₀ (norm_nonneg _) hsub q
    · refine Filter.Eventually.of_forall fun y => ?_
      have hpt := cme_tendsto_pointwise_NL m n S hS Φ hΦ fh hfhpdf hfmom fhK hfhKpdf hw y
      have hpt_shift := hpt.comp (tendsto_add_atTop_nat K_mom)
      have hpt_pow :
        Tendsto (fun k => ‖cmeNL m n S hS Φ (fhK (k + K_mom)) y - cmeNL m n S hS Φ fh y‖ ^ q)
          atTop (𝓝 0) := by
        have hq_ne : q ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hq)
        simpa only [Function.comp_def, zero_pow hq_ne] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hpt_shift).pow q
      refine squeeze_zero (fun _ => pow_nonneg (norm_nonneg _) q) (fun k => ?_) hpt_pow
      exact
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_ballClip_sub_le hR (cmeNL m n S hS Φ (fhK (k + K_mom)) y) (cmeNL m n S hS Φ fh y)
            (norm_cmeNL_le_of_support_in_ball m n S hS Φ hΦ R hR fh hfhpdf hsupp y))
          q
  exact (tendsto_add_atTop_iff_nat K_mom).mp htend_shift

/-- **Asymptotic MSE optimality of the radially clipped nonlinear CME**: for an arbitrary
Borel measurable `Φ`, if `fh` is supported in `closedBall 0 R` and `fhK → fh` in weighted `L¹`,
then the MSE of `ballClip R ∘ ĥ^{(K)}` converges to the optimal MMSE of `ĥ`. -/
public theorem clipped_cme_mse_NL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hΦ : Measurable Φ)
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
        ∫ p, ‖ballClip R (cmeNL m n S hS Φ (fhK K) p.2) - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))) := by
  have : IsProbabilityMeasure (obsLawNL m n S hS Φ fh) :=
    isProbabilityMeasure_obsLawNL m n S hS Φ hΦ fh hfhpdf
  have hfmom : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ * fh h) volume := by
    simpa only [pow_one] using integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 1
  have hfmom2 : Integrable (fun h : EuclideanSpace ℝ (Fin n) => ‖h‖ ^ 2 * fh h) volume :=
    integrable_norm_pow_of_support_in_ball R hR fh hfhpdf hsupp 2
  obtain ⟨K_mom, hK_mom⟩ :=
    Filter.eventually_atTop.mp (eventually_integrable_norm_mul_of_hw fh hfhpdf hfmom fhK hfhKpdf hw)
  have hclip_cont : Continuous (ballClip (n := n) R) := continuous_ballClip hR
  have hev :
    (fun K =>
        ∫ p, ‖ballClip R (cmeNL m n S hS Φ (fhK K) p.2) - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh)) =ᶠ[atTop]
      fun K =>
      (∫ y,
          ‖ballClip R (cmeNL m n S hS Φ (fhK K) y) - cmeNL m n S hS Φ fh y‖ ^
            2 ∂(obsLawNL m n S hS Φ fh)) +
        ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh) := by
    refine Filter.eventually_atTop.mpr ⟨K_mom, fun K hK => ?_⟩
    have hcK := continuous_cmeNL m n S hS Φ hΦ (fhK K) (hfhKpdf K) (hK_mom K hK)
    have hg_meas :
      AEStronglyMeasurable (fun y => ballClip R (cmeNL m n S hS Φ (fhK K) y))
        (obsLawNL m n S hS Φ fh) :=
      (hclip_cont.comp hcK).aestronglyMeasurable
    have hg_L2 :
      Integrable (fun y => ‖ballClip R (cmeNL m n S hS Φ (fhK K) y)‖ ^ 2)
        (obsLawNL m n S hS Φ fh) :=
      (integrable_const (R ^ 2)).mono' (hg_meas.norm.pow 2)
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_ballClip_le hR _) 2)
    exact
      cme_excess_mse_NL m n S hS Φ hΦ fh hfhpdf hfmom hfmom2
        (fun y => ballClip R (cmeNL m n S hS Φ (fhK K) y)) hg_meas hg_L2
  have hL2 :=
    clipped_cme_Lpow_NL m n S hS Φ hΦ R hR fh hfhpdf hsupp fhK hfhKpdf hw (q := 2) (by norm_num)
  have hsum :
    Tendsto
      (fun K =>
        (∫ y,
            ‖ballClip R (cmeNL m n S hS Φ (fhK K) y) - cmeNL m n S hS Φ fh y‖ ^
              2 ∂(obsLawNL m n S hS Φ fh)) +
          ∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))
      atTop
      (𝓝 (∫ p, ‖cmeNL m n S hS Φ fh p.2 - p.1‖ ^ 2 ∂(jointLawNL m n S hS Φ fh))) := by
    simpa only [zero_add] using hL2.add tendsto_const_nhds
  exact hsum.congr' hev.symm

end NonlinearObs
