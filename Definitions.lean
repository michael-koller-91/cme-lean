module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Matrix Topology Filter ProbabilityTheory
open scoped Matrix MatrixOrder ENNReal

/-!
# Shared Definitions

All 27 definitions extracted from `Main.lean` (12) and `WeightedL1ApproxByGMM.lean` (15).
-/

--
-- Definitions from `Main.lean`
--

/-- The multivariate Gaussian probability density function. -/
@[expose]
public noncomputable def multivariateGaussianPDF
    -- Let n be a natural number.
    (n : ℕ)
    -- Mean vector in R^n.
    (mean : Fin n → ℝ)
    -- Covariance matrix in R^{n × n}.
    (Cov : Matrix (Fin n) (Fin n) ℝ)
    -- The covariance matrix should be positive definite.
    (_ : Cov.PosDef)
    -- The argument of the PDF lives in Eucledian R^n.
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -- The usual multivariate Gaussian PDF formula.
  let d := x - mean
  let quadForm := (mulVec (Cov⁻¹) d) ⬝ᵥ d
  let normalization := ((2 * Real.pi) ^ ((n : ℝ) / 2) * Real.sqrt (Cov.det))⁻¹
  normalization * Real.exp (-(quadForm / 2))

/-- The Gaussian noise density `n ~ N(0, S)` evaluated along the affine map `h ↦ y - A h`. -/
@[expose]
public noncomputable def noiseDens
    -- Let n be a natural number.
    (n : ℕ)
    -- Let S be a matrix in R^{n × n}.
    (S : Matrix (Fin n) (Fin n) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{n × n}.
    (A : Matrix (Fin n) (Fin n) ℝ)
    -- Let y be a vector in R^n.
    (y : EuclideanSpace ℝ (Fin n))
    -- Let h be a vector in R^n.
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDF n (0 : Fin n → ℝ) S hS
    (WithLp.toLp 2 ((y : Fin n → ℝ) - A.mulVec (h : Fin n → ℝ)))

/-- The observation density induced by the measurement model `y = A h + n` with independent Gaussian noise `n ~ N(0, S)`.
Convolution after the change of variables `s = y - A h`: `f_y(y) = ∫ f_n(y - A h) f(h) dh`. -/
@[expose]
public noncomputable def fyPDF
    -- Let n be a natural number.
    (n : ℕ)
    -- Let S be a matrix in R^{n × n}.
    (S : Matrix (Fin n) (Fin n) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{n × n}.
    (A : Matrix (Fin n) (Fin n) ℝ)
    -- Let f be a function from R^n to R.
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let y be a vector in R^n.
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -- Note that `noiseDens` does the flip `y - A h`.
  ∫ h : EuclideanSpace ℝ (Fin n), noiseDens n S hS A y h * f h ∂volume

/-- The conditional mean estimate associated with a pdf `f` in the model `y = A h + n`.
This is a Bochner integral of a `EuclideanSpace ℝ (Fin n)`-valued integrand.
For `f := fhK K` this is `ĥ^{(K)}` and for `f := fh` this is `ĥ`. -/
@[expose]
public noncomputable def cme
    -- Let n be a natural number.
    (n : ℕ)
    -- Let S be a matrix in R^{n × n}.
    (S : Matrix (Fin n) (Fin n) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{n × n}.
    (A : Matrix (Fin n) (Fin n) ℝ)
    -- Let f be a function from R^n to R.
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let y be a vector in R^n.
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -- `∫ h · f_n(y - A h) f(h) / f_y(y) dh`, where `f_y` is the observation density `fyPDF` induced by `f`.
  ∫ h : EuclideanSpace ℝ (Fin n), ((noiseDens n S hS A y h * f h) / fyPDF n S hS A f y) • h

/-- Rectangular noise density: the Gaussian `f_n = N(0, S)` on `ℝ^m` evaluated at
`y − A h`, for an observation matrix `A : ℝ^n → ℝ^m`. -/
@[expose]
public noncomputable def noiseDensR
    -- Let m, n be natural numbers.
    (m n : ℕ)
    -- Let S be a matrix in R^{m × m}.
    (S : Matrix (Fin m) (Fin m) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{m × n}.
    (A : Matrix (Fin m) (Fin n) ℝ)
    -- Let y be a vector in R^m.
    (y : EuclideanSpace ℝ (Fin m))
    -- Let h be a vector in R^n.
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDF m (0 : Fin m → ℝ) S hS
    (WithLp.toLp 2 ((y : Fin m → ℝ) - A.mulVec (h : Fin n → ℝ)))

/-- Rectangular marginal density `f_y(y) = ∫ f_n(y − A h) f(h) dh`. -/
@[expose]
public noncomputable def fyPDFR
    -- Let m, n be natural numbers.
    (m n : ℕ)
    -- Let S be a matrix in R^{m × m}.
    (S : Matrix (Fin m) (Fin m) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{m × n}.
    (A : Matrix (Fin m) (Fin n) ℝ)
    -- Let f be a function from R^n to R.
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let y be a vector in R^m.
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -- Note that `noiseDensR` does the flip `y - A h`.
  ∫ h : EuclideanSpace ℝ (Fin n), noiseDensR m n S hS A y h * f h ∂volume

/-- Rectangular conditional mean estimate `ĥ(y) = ∫ h f_n(y − A h) f(h) / f_y(y) dh ∈ ℝ^n`. -/
@[expose]
public noncomputable def cmeR
    -- Let m, n be natural numbers.
    (m n : ℕ)
    -- Let S be a matrix in R^{m × m}.
    (S : Matrix (Fin m) (Fin m) ℝ)
    -- Let S be positive definite.
    (hS : S.PosDef)
    -- Let A be a matrix in R^{m × n}.
    (A : Matrix (Fin m) (Fin n) ℝ)
    -- Let f be a function from R^n to R.
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    -- Let y be a vector in R^m.
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ∫ h : EuclideanSpace ℝ (Fin n), ((noiseDensR m n S hS A y h * f h) / fyPDFR m n S hS A f y) • h

/-- `f` is a probability density function w.r.t. `volume` on `EuclideanSpace ℝ (Fin n)`: nonnegative with total mass `1`. -/
@[expose]
public def IsPdf (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 ≤ f ∧ ∫ x, f x ∂volume = 1

/-- `f` vanishes at infinity: `f x → 0` as `x` leaves every compact set. On the proper space
`EuclideanSpace ℝ (Fin n)` this is equivalent to `f x → 0` as `‖x‖ → ∞`. -/
@[expose]
public def VanishesAtInfinity (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Tendsto f (cocompact (EuclideanSpace ℝ (Fin n))) (nhds 0)

/-- Orthogonal projection onto `(ker A)⊥` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
public noncomputable def obsProj (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((LinearMap.ker (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) A))ᗮ).starProjection

/-- The observation probability measure `P = p(y) dy` induced by prior `fh`. -/
@[expose]
public noncomputable def obsLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun y => ENNReal.ofReal (fyPDFR m n S hS A fh y))

/-- The joint probability law of `(H, Y)` on `ℝ^n × ℝ^m` with density `f(h) · n(y − A h)`. -/
@[expose]
public noncomputable def jointLaw (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (A : Matrix (Fin m) (Fin n) ℝ) (fh : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (volume.prod volume).withDensity
    (fun p => ENNReal.ofReal (fh p.1 * noiseDensR m n S hS A p.2 p.1))

--
-- Definitions from `WeightedL1ApproxByGMM.lean`
--

/-- Weights of a finite mixture: nonnegative and summing to one. -/
@[expose]
public def IsMixtureWeights {k : ℕ} (w : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- A finite Gaussian mixture: the weighted sum of multivariate Gaussian pdfs with a
common positive definite covariance `Cov`, mixture weights `w`, and locations `μ`. -/
@[expose]
public noncomputable def gmmPDF (n k : ℕ) (Cov : Matrix (Fin n) (Fin n) ℝ) (hC : Cov.PosDef)
    (w : Fin k → ℝ) (μ : Fin k → Fin n → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
  ∑ i, w i * multivariateGaussianPDF n (μ i) Cov hC x

/-- The scaled Gaussian mollifier `ψ_σ = σ^{-n} · φ_C(·/σ)` for a fixed positive definite
covariance `C` (the density of `N(0, σ² C)`). -/
@[expose]
public noncomputable def mollifier (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ)
    (_hσ : 0 < σ) : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
  (σ : ℝ)⁻¹ ^ n * multivariateGaussianPDF n 0 C hC (WithLp.toLp 2 ((σ : ℝ)⁻¹ • (x : Fin n → ℝ)))

/-- The Gaussian-smoothed prior: the (continuum) mixture
`x ↦ ∫ ψ_σ(u) · f (x − u) du`. -/
@[expose]
public noncomputable def gaussSmoothed (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ) (_hσ : 0 < σ) :
    EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
  ∫ u : EuclideanSpace ℝ (Fin n),
    mollifier n C hC σ _hσ u * f (WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ))) ∂volume

/-- The weighted translation modulus (the `(T)`-integrand of `weighted_modulus_tendsto_seq`,
packaged as a function of the shift `u`):
`G(u) = ∫ (1 + ‖x‖) * |f (x − u) − f x| ∂volume`. -/
@[expose]
public noncomputable def weightedModulus (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n),
    (1 + ‖x‖) * |f (WithLp.toLp 2 ((x : Fin n → ℝ) - (u : Fin n → ℝ))) - f x| ∂volume

/-- The smoothed-prior sequence: `K ↦ gaussSmoothed … (1/(K+1))`, with `1/(K+1) → 0`. -/
@[expose]
public noncomputable def smoothedPriorSeq (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun K =>
  gaussSmoothed n f C hC ((1 : ℝ) / ((K : ℝ) + 1)) (by positivity)

/-- The finite index set `[-N, N)^n ∩ ℤ^n` of integer grid vectors for a box of integer
half-width `N : ℕ`. -/
@[expose]
public def gridFinset (n : ℕ) (N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Ico (-(N : ℤ)) (N : ℤ))

/-- Componentwise floor-index map `t ↦ (⌊t_i / δ⌋)_i`. -/
@[expose]
public noncomputable def latticeIdx {n : ℕ} (δ : ℝ) (t : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊(t : Fin n → ℝ) i / δ⌋

/-- Componentwise lattice floor-quantizer `Q_δ(t) = (δ * ⌊t_i / δ⌋)_i`. -/
@[expose]
public noncomputable def latticeQ {n : ℕ} (δ : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => δ * (⌊(t : Fin n → ℝ) i / δ⌋ : ℝ))

/-- The lattice center point `x_k = (δ * k_i)_i` of cell `k : Fin n → ℤ`. -/
@[expose]
public noncomputable def gridPoint {n : ℕ} (δ : ℝ) (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => δ * (k i : ℝ))

/-- The half-open lattice cell `∏_i [k_i δ, (k_i + 1) δ)`. -/
@[expose]
public def cell {n : ℕ} (δ : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {t | ∀ i : Fin n, (k i : ℝ) * δ ≤ (t : Fin n → ℝ) i ∧ (t : Fin n → ℝ) i < ((k i : ℝ) + 1) * δ}

/-- The union of the half-open cells `cell δ k` over `k ∈ gridFinset n N`, equal to
`[-Nδ, Nδ)^n`. -/
@[expose]
public def coveredBox (n : ℕ) (δ : ℝ) (N : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ k ∈ gridFinset n N, cell δ k

/-- The prior mass on cell `k`: `W_k = ∫_{cell δ k} f(t) dt`. -/
@[expose]
public noncomputable def cellWeight {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (k : Fin n → ℤ) : ℝ :=
  ∫ t in cell δ k, f t ∂volume

/-- The finite Gaussian mixture approximation to a prior `f` on `coveredBox n δ N`, with
lattice cell weights `cellWeight f δ k` at centers `gridPoint δ k` (`k ∈ gridFinset n N`)
and a residual origin component of weight `1 - ∑ k ∈ gridFinset n N, cellWeight f δ k`. -/
@[expose]
public noncomputable def gmmApprox (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (σ : ℝ) (hσ : 0 < σ) (δ : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
  (∑ k ∈ gridFinset n N,
      cellWeight f δ k *
        mollifier n C hC σ hσ (WithLp.toLp 2 ((x : Fin n → ℝ) - (gridPoint δ k : Fin n → ℝ)))) +
    (1 - ∑ k ∈ gridFinset n N, cellWeight f δ k) * mollifier n C hC σ hσ x

/-- The explicit diagonal sequence of finite Gaussian mixture priors approximating `f`:
at index `K`, bandwidth `σ_K = 1 / (K + 1)`, lattice spacing `δ_K = 1 / (K + 1)²`, and
integer half-width `N_K = (K + 1)³` (so the covered box radius is `N_K * δ_K = K + 1`). -/
@[expose]
public noncomputable def gmmPriorSeq (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun K =>
  gmmApprox n f C hC ((1 : ℝ) / ((K : ℝ) + 1)) (by positivity) ((1 : ℝ) / ((K : ℝ) + 1) ^ 2)
    ((K + 1) ^ 3)

/-- Radial projection (clipping) onto the closed Euclidean ball of radius `R` centered at `0`:
fixes points with `‖x‖ ≤ R` and rescales points with `‖x‖ > R` to norm `R`. -/
@[expose]
public noncomputable def ballClip {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Nonlinear noise density: the Gaussian `f_n = N(0, S)` on `ℝ^m` evaluated at
`y − Φ h`, for an arbitrary observation operator `Φ : ℝ^n → ℝ^m`. -/
@[expose]
public noncomputable def noiseDensNL
    (m n : ℕ)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDF m (0 : Fin m → ℝ) S hS (y - Φ h)

/-- Nonlinear marginal observation density `f_y(y) = ∫ f_n(y − Φ h) f(h) dh`. -/
@[expose]
public noncomputable def fyPDFNL
    (m n : ℕ)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ h : EuclideanSpace ℝ (Fin n), noiseDensNL m n S hS Φ y h * f h ∂volume

/-- Nonlinear conditional mean estimate `ĥ(y) = ∫ h f_n(y − Φ h) f(h) / f_y(y) dh ∈ ℝ^n`. -/
@[expose]
public noncomputable def cmeNL
    (m n : ℕ)
    (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ∫ h : EuclideanSpace ℝ (Fin n),
    ((noiseDensNL m n S hS Φ y h * f h) / fyPDFNL m n S hS Φ f y) • h

/-- The nonlinear observation probability measure `P = p(y) dy` induced by prior `fh` and
observation operator `Φ`. -/
@[expose]
public noncomputable def obsLawNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun y => ENNReal.ofReal (fyPDFNL m n S hS Φ fh y))

/-- The joint probability law of `(H, Y)` on `ℝ^n × ℝ^m` with density `f(h) · n(y − Φ h)`. -/
@[expose]
public noncomputable def jointLawNL (m n : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (volume.prod volume).withDensity
    (fun p => ENNReal.ofReal (fh p.1 * noiseDensNL m n S hS Φ p.2 p.1))

--
-- General likelihood definitions (`GeneralLikelihood.lean`)
--

/-- Regularity hypotheses for a general likelihood kernel `p(y, h)` on `ℝ^m × ℝ^n`,
sufficient for locally uniform CME convergence (`cme_uniform_balls_Gen`). -/
public structure IsLikelihoodKernel (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  pos : ∀ y h, 0 < p y h
  bounded : ∃ c₀ > 0, ∀ y h, p y h ≤ c₀
  measurable :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => p q.2 q.1)
  continuous_y : ∀ h, Continuous (fun y => p y h)

/-- Normalized likelihood kernel: a regular likelihood kernel `p(y, h)` that integrates to `1`
in `y` for every `h`, sufficient for `obsLawGen`, `jointLawGen`, excess MSE, clipped `L^q`/MSE,
and the abstract `B_dom` master theorem. -/
public structure IsProbLikelihood (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop
    extends IsLikelihoodKernel m n p where
  lintegral_one : ∀ h, ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (p y h) ∂volume = 1

/-- General marginal observation density `f_y(y) = ∫ p(y, h) f(h) dh`. -/
@[expose]
public noncomputable def fyPDFGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ h : EuclideanSpace ℝ (Fin n), p y h * f h ∂volume

/-- General conditional mean estimate `ĥ(y) = ∫ (p(y, h) f(h) / f_y(y)) • h dh ∈ ℝ^n`. -/
@[expose]
public noncomputable def cmeGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ∫ h : EuclideanSpace ℝ (Fin n), ((p y h * f h) / fyPDFGen m n p f y) • h

/-- General observation probability measure `P = f_y(y) dy` induced by prior `fh` and
likelihood kernel `p`. -/
@[expose]
public noncomputable def obsLawGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun y => ENNReal.ofReal (fyPDFGen m n p fh y))

/-- General joint probability law of `(H, Y)` on `ℝ^n × ℝ^m` with density `f(h) · p(y, h)`. -/
@[expose]
public noncomputable def jointLawGen (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (fh : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (volume.prod volume).withDensity (fun q => ENNReal.ofReal (fh q.1 * p q.2 q.1))

/-- Additive non-Gaussian noise likelihood `p(y, h) = ρ(y − Φ h)`. -/
@[expose]
public noncomputable def additiveNoiseDens (m n : ℕ)
    (ρ : EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ (y - Φ h)

/-- Heteroscedastic Gaussian likelihood `p(y, h) = N(y − Φ h; 0, S(h))`. -/
@[expose]
public noncomputable def heteroscedasticGaussianDens (m n : ℕ)
    (S : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (hS : ∀ h, (S h).PosDef)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDF m (0 : Fin m → ℝ) (S h) (hS h) (y - Φ h)
