module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Cedeño-Pérez, Alexis E.
   López-Velázquez, "Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
   Statistical Physics", arXiv:2604.25066 (v2), https://arxiv.org/abs/2604.25066. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25066.BoltzmannLegendre
public import Papers.arxiv_2604_25066.Defs
public import Papers.arxiv_2604_25066.LiouvilleCoarea
public import Papers.arxiv_2604_25066.MicrocanonicalInvariance
public import Papers.arxiv_2604_25066.PartitionFunctions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# Concrete Harmonic Oscillator Examples and Errata Counterexamples

This module provides explicit phase-space examples and compiling counterexamples for the
formalization of `arXiv:2604.25066v2` (*Invariant Measures in Hamiltonian Systems: The Analytical
Foundations of Statistical Physics* by Luis A. Cedeño-Pérez and Alexis E. López-Velázquez):

1. **1D and 2D Harmonic Oscillators (`PhaseSpace 1` and `compoundHamiltonian`)**:
   Explicit evaluation of `stateDensity`, `microcanonicalPartition`, `canonicalPartition`,
   `IsProbabilityMeasure (microcanonicalMeasure ...)`, completeness of the Hamiltonian vector
   field, long-time microcanonical flow invariance and global flow preservation, multiplicativity
   of the canonical partition function, convolutivity of the microcanonical partition function,
   and an explicit thermodynamic example combining Boltzmann's principle, Legendre duality, and
   free-energy asymptotics.
2. **Compiling counterexamples for `README.md#formalization-notes`**:
   - Non-existence of a uniform short-time interval `(-ε, ε)` on a regular level set of a general
     `C²` Hamiltonian (Section 2.1), witnessed by `H(q, p) = q³ p` on `H⁻¹({1})`.
   - Non-differentiability of `E ↦ λ(𝒜 ∩ H_E)` for an arbitrary ambient open set `𝒜`
     (Section 2.1, Eq. (3), `\label{MicroDerivada}`), witnessed by `𝒜 = H₁⁻¹((1, 2))` at `E₀ = 1`.
   - Failure of the unamended Legendre inversion identity for strictly decreasing concave functions
     even at `p = 1 > 0`, as well as for negative parameters `p < 0` (Section 3.2, Theorem 3.1).
   - Failure of the earlier `v1` Laplace approximation formulas at order `0` and at interior maxima
     of order `1` (retained for historical reference alongside the `v2` Theorem 3.2 repair in
     `BoltzmannLegendre.lean`).

## Main declarations

- `Papers.«arxiv-2604.25066».harmonicOsc1D`, `harmonicOsc1D_apply`, `contDiff_harmonicOsc1D`,
  `harmonicOsc1D_nonneg`, `gradient_harmonicOsc1D`, `volume_gradient_harmonicOsc1D_eq_zero`,
  `isRegularValue_harmonicOsc1D`, `isCompleteVectorField_harmonicOsc1D`
- `Papers.«arxiv-2604.25066».stateDensity_harmonicOsc1D`, `microcanonicalPartition_harmonicOsc1D`,
  `canonicalPartition_harmonicOsc1D`, `isProbabilityMeasure_microcanonicalMeasure_harmonicOsc1D`,
  `harmonicOsc1D_invariance_and_preservation`
- `Papers.«arxiv-2604.25066».canonicalPartition_harmonicOsc2D`,
  `microcanonicalPartition_harmonicOsc2D_ae`, `harmonicOsc2D_boltzmann_legendre_asymptotics`
- `Papers.«arxiv-2604.25066».blowupHamiltonian`, `blowupHamiltonian_apply`,
  `contDiff_blowupHamiltonian`, `isRegularValue_blowupHamiltonian_one`,
  `erratum_no_uniform_short_time_domain`
- `Papers.«arxiv-2604.25066».erratumOpenSet`, `mem_erratumOpenSet_iff`, `isOpen_erratumOpenSet`,
  `erratumOpenSet_inter_levelSet_one`, `erratum_coarea_deriv_open_set_not_differentiable`
- `Papers.«arxiv-2604.25066».erratum_legendre_inv_neg_param`, `erratum_legendre_inv_decreasing`
- `Papers.«arxiv-2604.25066».negExpLinear`, `negExpLinear_lt_zero`, `negExpLinear_of_nonneg`,
  `erratum_laplace_approx_order_zero`, `erratum_laplace_approx_order_one_interior`

## Source correspondence

- Section 2.1 (`\label{SubsecMicro}`): uniform short-time existence claim on regular energy
  surfaces and differentiated coarea formula (`\label{MicroDerivada}`, Eq. (3)) for arbitrary
  ambient open sets
- Section 3.2, Theorem 3.1: Legendre inversion identity
- Section 3.2, Theorem 3.2 (and historical `v1` formulation): Laplace approximation formulas
-/

public section

open Filter MeasureTheory Measure Metric Module Set TauCeti Topology
open scoped ENNReal InnerProductSpace Gradient Manifold Pointwise

namespace Papers.arxiv_2604_25066

/-! ### 1. 1D Harmonic Oscillator on `PhaseSpace 1` -/

section HarmonicOscillator1D

/-- The 1D harmonic oscillator Hamiltonian `H₁(q, p) = (1 / 2) * ‖(q, p)‖²` on `PhaseSpace 1`. -/
noncomputable def harmonicOsc1D (x : PhaseSpace 1) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Evaluation lemma for `harmonicOsc1D`. -/
@[simp]
theorem harmonicOsc1D_apply (x : PhaseSpace 1) :
    harmonicOsc1D x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- The 1D harmonic oscillator Hamiltonian is `C²` (in fact smooth). -/
theorem contDiff_harmonicOsc1D : ContDiff ℝ 2 harmonicOsc1D :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

/-- The 1D harmonic oscillator Hamiltonian is everywhere nonnegative. -/
theorem harmonicOsc1D_nonneg (x : PhaseSpace 1) : 0 ≤ harmonicOsc1D x := by
  rw [harmonicOsc1D_apply]
  positivity

private lemma hasFDerivAt_harmonicOsc1D (x : PhaseSpace 1) :
    HasFDerivAt harmonicOsc1D (InnerProductSpace.toDual ℝ (PhaseSpace 1) x) x := by
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).const_mul
    (1 / 2 : ℝ)
  have heq : (fun y : PhaseSpace 1 ↦ (1 / 2 : ℝ) * ⟪id y, id y⟫_ℝ) = harmonicOsc1D :=
    funext fun y ↦ by rw [harmonicOsc1D_apply, id_eq, real_inner_self_eq_norm_sq]
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  ring

/-- The gradient of `harmonicOsc1D` at `x` is `x`. -/
theorem gradient_harmonicOsc1D (x : PhaseSpace 1) :
    gradient harmonicOsc1D x = x :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_harmonicOsc1D x)).gradient

/-- The critical set of `harmonicOsc1D` is `{0}`, which has Lebesgue measure zero. -/
theorem volume_gradient_harmonicOsc1D_eq_zero :
    volume {x : PhaseSpace 1 | gradient harmonicOsc1D x = 0} = 0 := by
  have hset : {x : PhaseSpace 1 | gradient harmonicOsc1D x = 0} = {(0 : PhaseSpace 1)} := by
    ext x
    simp [gradient_harmonicOsc1D]
  have : Nontrivial (PhaseSpace 1) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [finrank_phaseSpace])
  rw [hset, measure_singleton]

/-- Every positive energy `E₀ > 0` is a regular value of `harmonicOsc1D`. -/
theorem isRegularValue_harmonicOsc1D {E₀ : ℝ} (hE₀ : 0 < E₀) :
    IsRegularValue 𝓘(ℝ, PhaseSpace 1) 𝓘(ℝ) harmonicOsc1D E₀ := by
  rw [isRegularValue_iff]
  intro x hx
  rw [isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_harmonicOsc1D x).fderiv]
  intro r
  have hnorm_sq : ‖x‖ ^ 2 = 2 * E₀ := by
    have h1 : (1 / 2 : ℝ) * ‖x‖ ^ 2 = E₀ := hx
    linarith
  have hne : ‖x‖ ≠ 0 := by
    intro h0
    rw [h0] at hnorm_sq
    norm_num at hnorm_sq
    linarith
  refine ⟨(r / ‖x‖ ^ 2) • x, ?_⟩
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hne]

private lemma hamiltonianVectorField_harmonicOsc1D (x : PhaseSpace 1) :
    (stdPhaseSymplecticForm 1).hamiltonianVectorField harmonicOsc1D x =
      WithLp.toLp 2 (x.ofLp.2, -x.ofLp.1) := by
  refine stdPhaseSymplecticForm_hamiltonianVectorField
    ((hasFDerivAt_harmonicOsc1D x).congr_fderiv ?_)
  ext v
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]

/-- The Hamiltonian vector field of `harmonicOsc1D` is complete on `PhaseSpace 1`, with explicit
planar rotation integral curves. -/
theorem isCompleteVectorField_harmonicOsc1D :
    IsCompleteVectorField (I := 𝓘(ℝ, PhaseSpace 1))
      ((stdPhaseSymplecticForm 1).hamiltonianVectorField harmonicOsc1D) := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
  let e : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] PhaseSpace 1 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).symm.toContinuousLinearMap
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ Real.cos t • x.ofLp.1 + Real.sin t • x.ofLp.2
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (-Real.sin t) • x.ofLp.1 + Real.cos t • x.ofLp.2
  let γ : ℝ → PhaseSpace 1 := fun t ↦ e (γ₁ t, γ₂ t)
  refine ⟨γ, ?_, ?_⟩
  · change WithLp.toLp 2 (Real.cos 0 • x.ofLp.1 + Real.sin 0 • x.ofLp.2,
      (-Real.sin 0) • x.ofLp.1 + Real.cos 0 • x.ofLp.2) = x
    apply WithLp.ofLp_injective 2
    simp only [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero, neg_zero, zero_add]
  · refine (isMIntegralCurve_iff_isMIntegralCurveOn (I := 𝓘(ℝ, PhaseSpace 1))).mpr ?_
    refine (isMIntegralCurveOn_iff_isIntegralCurveOn
      (v := (stdPhaseSymplecticForm 1).hamiltonianVectorField harmonicOsc1D)).mpr ?_
    intro t _
    have h₁ : HasDerivAt γ₁ (γ₂ t) t := by
      have h := ((Real.hasDerivAt_cos t).smul_const x.ofLp.1).add
        ((Real.hasDerivAt_sin t).smul_const x.ofLp.2)
      refine h.congr_deriv ?_
      simp [γ₂]
    have h₂ : HasDerivAt γ₂ (-γ₁ t) t := by
      have h := (((Real.hasDerivAt_sin t).neg).smul_const x.ofLp.1).add
        ((Real.hasDerivAt_cos t).smul_const x.ofLp.2)
      refine h.congr_deriv ?_
      simp only [γ₁, neg_add_rev, neg_smul]
      abel
    have hγ : HasDerivAt γ (e (γ₂ t, -γ₁ t)) t :=
      e.hasFDerivAt.comp_hasDerivAt t (h₁.prodMk h₂)
    have hv : (stdPhaseSymplecticForm 1).hamiltonianVectorField harmonicOsc1D (γ t) =
        e (γ₂ t, -γ₁ t) := by
      rw [hamiltonianVectorField_harmonicOsc1D]
      rfl
    dsimp only
    rw [hv]
    exact hγ.hasDerivWithinAt

private lemma subenergySet_harmonicOsc1D_eq_closedBall {E₀ : ℝ} (hE₀ : 0 ≤ E₀) :
    subenergySet harmonicOsc1D E₀ =
      Metric.closedBall (0 : PhaseSpace 1) (Real.sqrt (2 * E₀)) := by
  ext x
  rw [mem_subenergySet_iff, harmonicOsc1D_apply, Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun ⟨_, hle⟩ ↦ Real.le_sqrt_of_sq_le (by linarith), fun hle ↦ ⟨by positivity, ?_⟩⟩
  have hsq : ‖x‖ ^ 2 ≤ Real.sqrt (2 * E₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
  rw [Real.sq_sqrt (by linarith)] at hsq
  linarith

private lemma volume_subenergySet_harmonicOsc1D {E₀ : ℝ} (hE₀ : 0 ≤ E₀) :
    volume (subenergySet harmonicOsc1D E₀) = ENNReal.ofReal (2 * Real.pi * E₀) := by
  have : Nontrivial (PhaseSpace 1) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [finrank_phaseSpace])
  rw [subenergySet_harmonicOsc1D_eq_closedBall hE₀,
    InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (finrank_phaseSpace 1),
    finrank_phaseSpace, mul_one, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  simp [mul_comm, mul_left_comm]

/-- For every `E₀ ≥ 0`, the state density of the 1D harmonic oscillator is `2 π E₀`. -/
theorem stateDensity_harmonicOsc1D {E₀ : ℝ} (hE₀ : 0 ≤ E₀) :
    stateDensity harmonicOsc1D E₀ = 2 * Real.pi * E₀ := by
  rw [stateDensity_def, measureReal_def, volume_subenergySet_harmonicOsc1D hE₀,
    ENNReal.toReal_ofReal (by positivity)]

private lemma levelSet_harmonicOsc1D_eq_smul_unitSphere {E₀ : ℝ} (hE₀ : 0 < E₀) :
    harmonicOsc1D ⁻¹' {E₀} =
      Real.sqrt (2 * E₀) • Metric.sphere (0 : PhaseSpace 1) 1 := by
  set r : ℝ := Real.sqrt (2 * E₀)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  ext x
  simp only [mem_preimage, mem_singleton_iff, harmonicOsc1D_apply, mem_smul_set,
    Metric.mem_sphere, dist_zero_right]
  constructor
  · intro hx
    have hnorm : ‖x‖ = r := by
      have hsq : ‖x‖ ^ 2 = r ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
      nlinarith [norm_nonneg x, hr]
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hnorm, inv_mul_cancel₀ hr.ne']
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rintro ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hy, mul_one, Real.sq_sqrt (by linarith)]
    ring

private lemma unnormMicrocanonicalMeasure_harmonicOsc1D_eq_sphere {E₀ : ℝ} (hE₀ : 0 < E₀) :
    unnormMicrocanonicalMeasure harmonicOsc1D E₀ Set.univ =
      μHE[1] (Metric.sphere (0 : PhaseSpace 1) 1) := by
  set r : ℝ := Real.sqrt (2 * E₀)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hlvl_meas : MeasurableSet (harmonicOsc1D ⁻¹' {E₀}) :=
    (measurableSet_singleton E₀).preimage contDiff_harmonicOsc1D.continuous.measurable
  rw [unnormMicrocanonicalMeasure_apply harmonicOsc1D E₀ MeasurableSet.univ, univ_inter,
    finrank_phaseSpace]
  have hcongr : Set.EqOn (fun x : PhaseSpace 1 ↦ ‖gradient harmonicOsc1D x‖ₑ⁻¹)
      (fun _ ↦ (ENNReal.ofReal r)⁻¹) (harmonicOsc1D ⁻¹' {E₀}) := by
    intro x hx
    dsimp only
    have hnorm : ‖x‖ = r := by
      have h1 : (1 / 2 : ℝ) * ‖x‖ ^ 2 = E₀ := hx
      have hsq : ‖x‖ ^ 2 = r ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
      nlinarith [norm_nonneg x, hr]
    rw [gradient_harmonicOsc1D, ← ofReal_norm, hnorm]
  rw [show 2 * 1 - 1 = 1 by rfl, setLIntegral_congr_fun hlvl_meas hcongr, setLIntegral_const,
    levelSet_harmonicOsc1D_eq_smul_unitSphere hE₀,
    Measure.euclideanHausdorffMeasure_smul₀ 1 hr.ne', pow_one, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc]
  have hnorm_eq : (‖r‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    congr 1; ext; simp [abs_of_pos hr]
  rw [hnorm_eq, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    one_mul]

private lemma unnormMicrocanonicalMeasure_harmonicOsc1D_univ {E₀ : ℝ} (hE₀ : 0 < E₀) :
    unnormMicrocanonicalMeasure harmonicOsc1D E₀ Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  have hcrit : volume (Set.univ ∩ harmonicOsc1D ⁻¹' Set.Icc 0 1 ∩
      {x | gradient harmonicOsc1D x = 0}) = 0 :=
    measure_mono_null Set.inter_subset_right volume_gradient_harmonicOsc1D_eq_zero
  have hcoarea := coarea_formula_measure (contDiff_harmonicOsc1D.differentiable (by norm_num))
    measurableSet_Icc MeasurableSet.univ hcrit
  have hlhs : volume (Set.univ ∩ harmonicOsc1D ⁻¹' Set.Icc 0 1) = ENNReal.ofReal (2 * Real.pi) := by
    have hsub : Set.univ ∩ harmonicOsc1D ⁻¹' Set.Icc 0 1 = subenergySet harmonicOsc1D 1 := by
      ext x; simp [mem_subenergySet_iff]
    rw [hsub, volume_subenergySet_harmonicOsc1D zero_le_one, mul_one]
  rw [hlhs, setLIntegral_congr Ioc_ae_eq_Icc.symm] at hcoarea
  have hcongr : Set.EqOn (fun E ↦ unnormMicrocanonicalMeasure harmonicOsc1D E Set.univ)
      (fun _ ↦ μHE[1] (Metric.sphere (0 : PhaseSpace 1) 1)) (Set.Ioc 0 1) :=
    fun E hE ↦ unnormMicrocanonicalMeasure_harmonicOsc1D_eq_sphere hE.1
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, mul_one] at hcoarea
  rw [unnormMicrocanonicalMeasure_harmonicOsc1D_eq_sphere hE₀, ← hcoarea]

/-- For every `E₀ > 0`, the microcanonical partition function of the 1D harmonic oscillator is
`Ω(E₀) = 2 π`. -/
theorem microcanonicalPartition_harmonicOsc1D {E₀ : ℝ} (hE₀ : 0 < E₀) :
    microcanonicalPartition harmonicOsc1D E₀ = 2 * Real.pi := by
  have hfin : unnormMicrocanonicalMeasure harmonicOsc1D E₀ Set.univ ≠ ∞ := by
    rw [unnormMicrocanonicalMeasure_harmonicOsc1D_univ hE₀]
    exact ENNReal.ofReal_ne_top
  rw [← unnormMicrocanonicalMeasure_real_univ_eq_microcanonicalPartition hfin, measureReal_def,
    unnormMicrocanonicalMeasure_harmonicOsc1D_univ hE₀,
    ENNReal.toReal_ofReal (by positivity)]

/-- For every `β > 0`, the canonical partition function of the 1D harmonic oscillator is
`𝒵(β) = 2 π / β`. -/
theorem canonicalPartition_harmonicOsc1D {β : ℝ} (hβ : 0 < β) :
    canonicalPartition harmonicOsc1D β = 2 * Real.pi / β := by
  rw [canonicalPartition_def]
  have hcongr : Set.EqOn
      (fun E₀ ↦ microcanonicalPartition harmonicOsc1D E₀ * Real.exp (-(β * E₀)))
      (fun E₀ ↦ (2 * Real.pi) * Real.exp ((-β) * E₀)) (Set.Ioi 0) := by
    intro E₀ hE₀
    dsimp only
    rw [microcanonicalPartition_harmonicOsc1D hE₀]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0]
  simp [div_eq_mul_inv]

/-- For every `E₀ > 0`, the normalized microcanonical measure of the 1D harmonic oscillator is a
probability measure. -/
theorem isProbabilityMeasure_microcanonicalMeasure_harmonicOsc1D {E₀ : ℝ} (hE₀ : 0 < E₀) :
    IsProbabilityMeasure (microcanonicalMeasure harmonicOsc1D E₀) := by
  refine isProbabilityMeasure_microcanonicalMeasure ?_ ?_ <;>
    rw [unnormMicrocanonicalMeasure_harmonicOsc1D_univ hE₀]
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact ENNReal.ofReal_ne_top

/-- For every positive energy `E₀ > 0`, the normalized microcanonical measure of the 1D harmonic
oscillator on `PhaseSpace 1` is a probability measure, is invariant under the maximal Hamiltonian
flow for all times, and globally preserves the Hamiltonian flow. -/
theorem harmonicOsc1D_invariance_and_preservation {E₀ : ℝ} (hE₀ : 0 < E₀) :
    IsProbabilityMeasure (microcanonicalMeasure harmonicOsc1D E₀) ∧
      IsFlowInvariantOn (hamFlow (stdPhaseSymplecticForm 1) harmonicOsc1D)
        (hamFlowDomain (stdPhaseSymplecticForm 1) harmonicOsc1D)
        (harmonicOsc1D ⁻¹' {E₀}) (microcanonicalMeasure harmonicOsc1D E₀) ∧
      PreservesFlowOn (hamFlow (stdPhaseSymplecticForm 1) harmonicOsc1D)
        Set.univ (microcanonicalMeasure harmonicOsc1D E₀) :=
  ⟨isProbabilityMeasure_microcanonicalMeasure_harmonicOsc1D hE₀,
    microcanonicalMeasure_invariance_long_times (stdPhaseSymplecticForm 1)
      contDiff_harmonicOsc1D isOpen_Ioi (fun _ hE ↦ isRegularValue_harmonicOsc1D hE) hE₀,
    microcanonicalMeasure_preservesFlow contDiff_harmonicOsc1D
      (isRegularValue_harmonicOsc1D hE₀) fun t _ ↦
        ⟨fun x _ ↦ by
          rw [mem_hamFlowSlice_iff, hamFlowDomain_def]
          exact isCompleteVectorField_harmonicOsc1D.mem_flowDomain t x,
         fun x _ ↦ by
          rw [mem_hamFlowSlice_iff, hamFlowDomain_def]
          exact isCompleteVectorField_harmonicOsc1D.mem_flowDomain (-t) x⟩⟩

end HarmonicOscillator1D

/-! ### 2. 2D Compound Harmonic Oscillator and Thermodynamic Benchmark -/

section HarmonicOscillator2D

private lemma integrable_exp_harmonicOsc1D {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : PhaseSpace 1 ↦ Real.exp (-(β * harmonicOsc1D x))) volume := by
  have hcont : Continuous (fun x : PhaseSpace 1 ↦ Real.exp (-(β * harmonicOsc1D x))) :=
    Real.continuous_exp.comp ((continuous_const.mul contDiff_harmonicOsc1D.continuous).neg)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpre : harmonicOsc1D ⁻¹' Set.Ioi (0 : ℝ) = {(0 : PhaseSpace 1)}ᶜ := by
    ext x
    simp only [mem_preimage, mem_Ioi, harmonicOsc1D_apply, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun h hx ↦ by rw [hx, norm_zero] at h; norm_num at h,
      fun hx ↦ by have : 0 < ‖x‖ := norm_pos_iff.mpr hx; positivity⟩
  have hae_univ : (harmonicOsc1D ⁻¹' Set.Ioi (0 : ℝ) : Set (PhaseSpace 1)) =ᵐ[volume] Set.univ := by
    have : Nontrivial (PhaseSpace 1) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [finrank_phaseSpace])
    rw [hpre, ae_eq_set]
    refine ⟨by simp, ?_⟩
    have hdiff :
        (Set.univ : Set (PhaseSpace 1)) \ {(0 : PhaseSpace 1)}ᶜ = {(0 : PhaseSpace 1)} := by
      ext x; simp
    rw [hdiff, measure_singleton]
  have hcrit : volume (harmonicOsc1D ⁻¹' Set.Ioi (0 : ℝ) ∩
      {x | gradient harmonicOsc1D x = 0}) = 0 :=
    measure_mono_null Set.inter_subset_right volume_gradient_harmonicOsc1D_eq_zero
  have hcoarea := coarea_formula_lintegral (contDiff_harmonicOsc1D.differentiable (by norm_num))
    measurableSet_Ioi hcrit
    (g := fun x ↦ ENNReal.ofReal (Real.exp (-(β * harmonicOsc1D x))))
    (ENNReal.measurable_ofReal.comp hcont.measurable)
  have hlhs : ∫⁻ x : PhaseSpace 1, ‖Real.exp (-(β * harmonicOsc1D x))‖ₑ =
      ∫⁻ x in harmonicOsc1D ⁻¹' Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(β * harmonicOsc1D x))) := by
    rw [← setLIntegral_univ, ← setLIntegral_congr hae_univ]
    exact lintegral_congr fun x ↦ Real.eNorm_of_nonneg (Real.exp_pos _).le
  rw [hlhs, hcoarea]
  have hrhs_eq : Set.EqOn
      (fun E₀ ↦ ∫⁻ x in harmonicOsc1D ⁻¹' {E₀},
        ENNReal.ofReal (Real.exp (-(β * harmonicOsc1D x)))
          ∂unnormMicrocanonicalMeasure harmonicOsc1D E₀)
      (fun E₀ ↦ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.exp ((-β) * E₀)))
      (Set.Ioi (0 : ℝ)) := by
    intro E₀ hE₀
    dsimp only
    have hlvl_meas : MeasurableSet (harmonicOsc1D ⁻¹' {E₀}) :=
      (measurableSet_singleton E₀).preimage contDiff_harmonicOsc1D.continuous.measurable
    have hcongr_fib : Set.EqOn (fun x : PhaseSpace 1 ↦
        ENNReal.ofReal (Real.exp (-(β * harmonicOsc1D x))))
        (fun _ ↦ ENNReal.ofReal (Real.exp ((-β) * E₀))) (harmonicOsc1D ⁻¹' {E₀}) := by
      intro x hx
      dsimp only
      have hHx : harmonicOsc1D x = E₀ := hx
      rw [hHx]
      congr 2; ring
    rw [setLIntegral_congr_fun hlvl_meas hcongr_fib, setLIntegral_const]
    have hmeas_eq : unnormMicrocanonicalMeasure harmonicOsc1D E₀ (harmonicOsc1D ⁻¹' {E₀}) =
        unnormMicrocanonicalMeasure harmonicOsc1D E₀ Set.univ := by
      rw [unnormMicrocanonicalMeasure_apply harmonicOsc1D E₀ hlvl_meas,
        unnormMicrocanonicalMeasure_apply harmonicOsc1D E₀ MeasurableSet.univ,
        Set.inter_self, Set.univ_inter]
    rw [hmeas_eq, unnormMicrocanonicalMeasure_harmonicOsc1D_univ hE₀, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi hrhs_eq, lintegral_const_mul _ (by fun_prop)]
  have hint_exp : ∫⁻ E₀ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((-β) * E₀)) < ∞ := by
    have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).2
    have hcongr : ∫⁻ E₀ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((-β) * E₀)) =
        ∫⁻ E₀ in Set.Ioi (0 : ℝ), ‖Real.exp ((-β) * E₀)‖ₑ :=
      lintegral_congr fun E₀ ↦ (Real.eNorm_of_nonneg (Real.exp_pos _).le).symm
    rwa [hcongr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_exp

/-- For every `β > 0`, the canonical partition function of the 2D compound harmonic oscillator is
`𝒵(β) = (2 π / β)²`. -/
theorem canonicalPartition_harmonicOsc2D {β : ℝ} (hβ : 0 < β) :
    canonicalPartition (compoundHamiltonian harmonicOsc1D harmonicOsc1D) β =
      (2 * Real.pi / β) ^ 2 := by
  have hdiff := contDiff_harmonicOsc1D.differentiable (by norm_num)
  rw [canonicalPartition_add_eq_mul hdiff hdiff harmonicOsc1D_nonneg harmonicOsc1D_nonneg
      volume_gradient_harmonicOsc1D_eq_zero volume_gradient_harmonicOsc1D_eq_zero
      (integrable_exp_harmonicOsc1D hβ) (integrable_exp_harmonicOsc1D hβ),
    canonicalPartition_harmonicOsc1D hβ, sq]

/-- The microcanonical partition function of the 2D compound harmonic oscillator agrees almost
everywhere on `(0, ∞)` with `E ↦ (2 π)² E`. -/
theorem microcanonicalPartition_harmonicOsc2D_ae :
    microcanonicalPartition (compoundHamiltonian harmonicOsc1D harmonicOsc1D)
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun E ↦ (2 * Real.pi) ^ 2 * E := by
  have hdiff := contDiff_harmonicOsc1D.differentiable (by norm_num)
  have hconv := microcanonicalPartition_add_ae_eq_convolution hdiff hdiff
    harmonicOsc1D_nonneg harmonicOsc1D_nonneg
    volume_gradient_harmonicOsc1D_eq_zero volume_gradient_harmonicOsc1D_eq_zero
    ⟨1, integrable_exp_harmonicOsc1D zero_lt_one, integrable_exp_harmonicOsc1D zero_lt_one⟩
  refine hconv.trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  have hE_pos : 0 < E := hE
  rw [halfLineConvolution_def, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hcongr : Set.EqOn
      (fun u ↦ microcanonicalPartition harmonicOsc1D u *
        microcanonicalPartition harmonicOsc1D (E - u))
      (fun _ ↦ (2 * Real.pi) ^ 2) (Set.Ioo 0 E) := by
    intro u hu
    dsimp only
    rw [microcanonicalPartition_harmonicOsc1D hu.1,
      microcanonicalPartition_harmonicOsc1D (sub_pos.mpr hu.2), sq]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hE_pos.le, mul_comm]

private lemma sSup_mul_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) :
    BddAbove ((fun E : ℝ ↦ E * Real.exp (-(β * E))) '' Set.Ioi 0) ∧
      sSup ((fun E : ℝ ↦ E * Real.exp (-(β * E))) '' Set.Ioi 0) = Real.exp (-1) / β := by
  have hub : ∀ E ∈ Set.Ioi (0 : ℝ), E * Real.exp (-(β * E)) ≤ Real.exp (-1) / β := by
    intro E _
    have h1 : β * E ≤ Real.exp (β * E - 1) := by linarith [Real.add_one_le_exp (β * E - 1)]
    have h2 : β * E * Real.exp (-(β * E)) ≤ Real.exp (-1) :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    exact (le_div_iff₀' hβ).mpr (by linarith)
  have hbdd : BddAbove ((fun E : ℝ ↦ E * Real.exp (-(β * E))) '' Set.Ioi 0) :=
    ⟨Real.exp (-1) / β, by rintro _ ⟨E, hE, rfl⟩; exact hub E hE⟩
  have hmem : Real.exp (-1) / β ∈ (fun E : ℝ ↦ E * Real.exp (-(β * E))) '' Set.Ioi 0 := by
    refine ⟨1 / β, one_div_pos.mpr hβ, ?_⟩
    dsimp only
    rw [mul_one_div_cancel hβ.ne']
    ring
  refine ⟨hbdd, le_antisymm ?_ (le_csSup hbdd hmem)⟩
  refine csSup_le ⟨_, hmem⟩ ?_
  rintro _ ⟨E, hE, rfl⟩
  exact hub E hE

/-- For the 2D compound harmonic oscillator density `Ω(E) = (2 π)² E`, Boltzmann entropy
`S(E) = k_B ln Ω(E)` on `(0, ∞)`, and internal energy `U(s) = exp (s / k_B) / (2 π)²`, the
Boltzmann-Legendre duality, logarithmic supremum identity, and asymptotic equivalence of the
Helmholtz and canonical free energies all hold for every `k_B > 0`. -/
theorem harmonicOsc2D_boltzmann_legendre_asymptotics {kB : ℝ} (hkB : 0 < kB) :
    let Ω : ℝ → ℝ := fun E ↦ (2 * Real.pi) ^ 2 * E
    let U : ℝ → ℝ := fun s ↦ Real.exp (s / kB) / (2 * Real.pi) ^ 2
    (∀ T : ℝ, 0 < T →
      let β := 1 / (kB * T)
      concaveLegendre (Set.Ioi 0) (fun E ↦ boltzmannEntropy kB Ω E / kB) β =
          -β * helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U T ∧
        -β * helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U T =
          Real.log (sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0))) ∧
      Tendsto
        (fun β ↦
          helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U (1 / (kB * β)) -
            (-(1 / β) * Real.log (canonicalPartition
              (compoundHamiltonian harmonicOsc1D harmonicOsc1D) β)))
        atTop (𝓝 0) := by
  intro Ω U
  have hc_pos : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hΩ_pos : ∀ E ∈ Set.Ioi (0 : ℝ), 0 < Ω E := fun E hE ↦ mul_pos hc_pos hE
  have hinv : ∀ E ∈ Set.Ioi (0 : ℝ), U (boltzmannEntropy kB Ω E) = E := by
    intro E hE
    dsimp only [U]
    rw [boltzmannEntropy_def, mul_div_cancel_left₀ _ hkB.ne', Real.exp_log (hΩ_pos E hE)]
    dsimp only [Ω]
    field_simp [hc_pos.ne']
  have hM_eq : ∀ {β : ℝ}, 0 < β →
      BddAbove ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0) ∧
      sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0) =
        (2 * Real.pi) ^ 2 * (Real.exp (-1) / β) := by
    intro β hβ
    obtain ⟨hbdd0, hsup0⟩ := sSup_mul_exp_neg_mul_Ioi hβ
    have hbdd : BddAbove ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0) := by
      refine ⟨(2 * Real.pi) ^ 2 * (Real.exp (-1) / β), ?_⟩
      rintro _ ⟨E, hE, rfl⟩
      dsimp only [Ω]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsup0 ▸ le_csSup hbdd0 ⟨E, hE, rfl⟩) hc_pos.le
    have hmem : (2 * Real.pi) ^ 2 * (Real.exp (-1) / β) ∈
        (fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0 := by
      refine ⟨1 / β, one_div_pos.mpr hβ, ?_⟩
      dsimp only [Ω]
      rw [mul_one_div_cancel hβ.ne']
      ring
    refine ⟨hbdd, le_antisymm ?_ (le_csSup hbdd hmem)⟩
    refine csSup_le ⟨_, hmem⟩ ?_
    rintro _ ⟨E, hE, rfl⟩
    dsimp only [Ω]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsup0 ▸ le_csSup hbdd0 ⟨E, hE, rfl⟩) hc_pos.le
  have hduality : ∀ T : ℝ, 0 < T →
      let β := 1 / (kB * T)
      concaveLegendre (Set.Ioi 0) (fun E ↦ boltzmannEntropy kB Ω E / kB) β =
          -β * helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U T ∧
        -β * helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U T =
          Real.log (sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0)) := by
    intro T hT
    set β : ℝ := 1 / (kB * T)
    have hβ : 0 < β := by positivity
    obtain ⟨hbddW, hsupW⟩ := hM_eq hβ
    have hbddS : BddAbove ((fun E ↦ boltzmannEntropy kB Ω E / kB - β * E) '' Set.Ioi 0) := by
      refine ⟨Real.log ((2 * Real.pi) ^ 2 * (Real.exp (-1) / β)), ?_⟩
      rintro _ ⟨E, hE, rfl⟩
      dsimp only
      rw [boltzmannEntropy_def, mul_div_cancel_left₀ _ hkB.ne']
      have hlog : Real.log (Ω E) - β * E = Real.log (Ω E * Real.exp (-(β * E))) := by
        rw [Real.log_mul (hΩ_pos E hE).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [hlog]
      exact Real.log_le_log (mul_pos (hΩ_pos E hE) (Real.exp_pos _))
        (hsupW ▸ le_csSup hbddW ⟨E, hE, rfl⟩)
    exact ⟨boltzmann_legendre_freeEnergy hkB hT rfl nonempty_Ioi hinv hbddS,
      neg_beta_mul_helmholtzFreeEnergy_eq_log_sSup hkB hT rfl nonempty_Ioi hΩ_pos hinv hbddW⟩
  refine ⟨hduality, ?_⟩
  let Z : ℝ → ℝ := fun β ↦ canonicalPartition (compoundHamiltonian harmonicOsc1D harmonicOsc1D) β
  let M : ℝ → ℝ := fun β ↦ sSup ((fun E ↦ Ω E * Real.exp (-(β * E))) '' Set.Ioi 0)
  have hZ_pos : ∀ᶠ β in atTop, 0 < Z β :=
    (eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ by
      dsimp only [Z]; rw [canonicalPartition_harmonicOsc2D hβ]; positivity
  have hM_pos : ∀ᶠ β in atTop, 0 < M β :=
    (eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ by
      dsimp only [M]; rw [(hM_eq hβ).2]; positivity
  have hratio : Tendsto (fun β : ℝ ↦ β ^ (1 : ℝ) * Z β / M β) atTop (𝓝 (Real.exp 1)) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ ?_)
    dsimp only [Z, M]
    rw [Real.rpow_one, canonicalPartition_harmonicOsc2D hβ, (hM_eq hβ).2, Real.exp_neg]
    field_simp [hβ.ne', hc_pos.ne', (Real.exp_pos 1).ne']
  have hlim := tendsto_freeEnergy_sub_neg_log_partition_zero (Real.exp_pos 1) hZ_pos hM_pos hratio
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ ?_)
  dsimp only [Z]
  have hT : 0 < 1 / (kB * β) := by positivity
  have hβ_eq : 1 / (kB * (1 / (kB * β))) = β := by field_simp [hkB.ne', hβ.ne']
  have hF_eq : -β * helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U (1 / (kB * β)) =
      Real.log (M β) := by
    have h := (hduality (1 / (kB * β)) hT).2
    simpa only [hβ_eq] using h
  have hF : helmholtzFreeEnergy (boltzmannEntropy kB Ω '' Set.Ioi 0) U (1 / (kB * β)) =
      -(1 / β) * Real.log (M β) := by
    rw [← hF_eq]; field_simp [hβ.ne']
  rw [hF]

end HarmonicOscillator2D

/-! ### 3. Erratum 1: Finite-Time Blowup on a Regular Energy Surface -/

section Erratum1

private noncomputable def coordQLM : PhaseSpace 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap)

private noncomputable def coordPLM : PhaseSpace 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap)

private lemma coordQLM_apply (x : PhaseSpace 1) : coordQLM x = x.ofLp.1 0 := rfl

private lemma coordPLM_apply (x : PhaseSpace 1) : coordPLM x = x.ofLp.2 0 := rfl

/-- The `C^∞` Hamiltonian `H(q, p) = q³ p` on `PhaseSpace 1`, whose Hamiltonian flow escapes to
infinity in arbitrarily short time from points on the regular energy surface `H⁻¹({1})`. -/
def blowupHamiltonian (x : PhaseSpace 1) : ℝ :=
  (x.ofLp.1 0) ^ 3 * (x.ofLp.2 0)

/-- Evaluation lemma for `blowupHamiltonian`. -/
@[simp]
theorem blowupHamiltonian_apply (x : PhaseSpace 1) :
    blowupHamiltonian x = (x.ofLp.1 0) ^ 3 * (x.ofLp.2 0) := by rfl

/-- `blowupHamiltonian` is `C²` (in fact polynomial). -/
theorem contDiff_blowupHamiltonian : ContDiff ℝ 2 blowupHamiltonian :=
  (coordQLM.contDiff.pow 3).mul coordPLM.contDiff

private lemma hasFDerivAt_blowupHamiltonian (x : PhaseSpace 1) :
    HasFDerivAt blowupHamiltonian
      ((3 * (x.ofLp.1 0) ^ 2 * x.ofLp.2 0) • coordQLM + ((x.ofLp.1 0) ^ 3) • coordPLM) x := by
  have hmul := ((coordQLM.hasFDerivAt (x := x)).pow 3).mul (coordPLM.hasFDerivAt (x := x))
  refine hmul.congr_fderiv ?_
  ext v
  simp [coordQLM_apply, coordPLM_apply]
  ring

private lemma hamiltonianVectorField_blowupHamiltonian (x : PhaseSpace 1) :
    (stdPhaseSymplecticForm 1).hamiltonianVectorField blowupHamiltonian x =
      WithLp.toLp 2
        (((x.ofLp.1 0) ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
         -((3 * (x.ofLp.1 0) ^ 2 * x.ofLp.2 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  refine stdPhaseSymplecticForm_hamiltonianVectorField
    ((hasFDerivAt_blowupHamiltonian x).congr_fderiv ?_)
  ext v
  simp [coordQLM_apply, coordPLM_apply, EuclideanSpace.inner_single_left]

/-- `1` is a regular value of `blowupHamiltonian`. -/
theorem isRegularValue_blowupHamiltonian_one :
    IsRegularValue 𝓘(ℝ, PhaseSpace 1) 𝓘(ℝ) blowupHamiltonian 1 := by
  rw [isRegularValue_iff]
  intro x hx
  rw [isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_blowupHamiltonian x).fderiv]
  intro r
  have hq3 : (x.ofLp.1 0) ^ 3 ≠ 0 := by
    intro h0
    have h1 : (x.ofLp.1 0) ^ 3 * x.ofLp.2 0 = 1 := hx
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨WithLp.toLp 2 (0, (r / (x.ofLp.1 0) ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, coordQLM_apply, coordPLM_apply,
    PiLp.zero_apply, mul_zero, zero_add, PiLp.smul_apply, PiLp.single_apply, ite_true, mul_one]
  exact mul_div_cancel₀ r hq3

/-- Counterexample to uniform short-time existence on a regular level set:
for every `ε > 0`, there is a point `x` on the regular level set `blowupHamiltonian ⁻¹' {1}` whose
maximal Hamiltonian trajectory does not survive up to time `ε / 2`. -/
theorem erratum_no_uniform_short_time_domain :
    ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ blowupHamiltonian ⁻¹' {1},
        x ∉ hamFlowSlice (stdPhaseSymplecticForm 1) blowupHamiltonian (ε / 2) := by
  intro ε hε
  set q₀ : ℝ := Real.sqrt (1 / ε) + 1
  have hq₀_pos : 0 < q₀ := by positivity
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₀ : PhaseSpace 1 := WithLp.toLp 2 (q₀ • e₀, (q₀ ^ 3)⁻¹ • e₀)
  have hx₀_lvl : x₀ ∈ blowupHamiltonian ⁻¹' {1} := by
    simp only [mem_preimage, mem_singleton_iff, blowupHamiltonian_apply, x₀, e₀,
      PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
    exact mul_inv_cancel₀ (pow_ne_zero 3 hq₀_pos.ne')
  refine ⟨x₀, hx₀_lvl, fun hmem ↦ ?_⟩
  set ω := stdPhaseSymplecticForm 1
  set t₀ : ℝ := ε / 2
  have ht₀_pos : 0 < t₀ := half_pos hε
  set I : Set ℝ := maximalIntegralCurveInterval (I := 𝓘(ℝ, PhaseSpace 1))
    (ω.hamiltonianVectorField blowupHamiltonian) x₀
  have ht₀_I : t₀ ∈ I :=
    mem_flowDomain.mp (hamFlowDomain_def ω blowupHamiltonian ▸ mem_hamFlowSlice_iff.mp hmem)
  have h0_I : (0 : ℝ) ∈ I := zero_mem_maximalIntegralCurveInterval_of_mem ht₀_I
  have hIcc_I : Set.Icc (0 : ℝ) t₀ ⊆ I :=
    (ordConnected_maximalIntegralCurveInterval (I := 𝓘(ℝ, PhaseSpace 1))
      (v := ω.hamiltonianVectorField blowupHamiltonian) (x := x₀)).out h0_I ht₀_I
  have hv := contMDiff_hamiltonianVectorField_tangent (ω := ω) contDiff_blowupHamiltonian
  have hcurve : IsIntegralCurveOn (fun s ↦ hamFlow ω blowupHamiltonian s x₀)
      (fun _ y ↦ ω.hamiltonianVectorField blowupHamiltonian y) I := by
    have h1 := isMIntegralCurveOn_flowOf hv x₀
    have hdom : {s | (s, x₀) ∈ flowDomain (I := 𝓘(ℝ, PhaseSpace 1))
        (ω.hamiltonianVectorField blowupHamiltonian)} = I := by
      ext s; exact mem_flowDomain
    rw [hdom] at h1
    simpa only [hamFlow_def] using
      (isMIntegralCurveOn_iff_isIntegralCurveOn
        (v := ω.hamiltonianVectorField blowupHamiltonian)).mp h1
  let q : ℝ → ℝ := fun s ↦ coordQLM (hamFlow ω blowupHamiltonian s x₀)
  have hq0 : q 0 = q₀ := by
    simp [q, hamFlow_zero, coordQLM_apply, x₀, e₀]
  have hq_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t₀, HasDerivAt q ((q s) ^ 3) s := by
    intro s hs
    have hsI : s ∈ I := hIcc_I hs
    have hI_nhds : I ∈ 𝓝 s :=
      (isOpen_maximalIntegralCurveInterval (I := 𝓘(ℝ, PhaseSpace 1))
        (v := ω.hamiltonianVectorField blowupHamiltonian) (x := x₀)).mem_nhds hsI
    have hγ : HasDerivAt (fun r ↦ hamFlow ω blowupHamiltonian r x₀)
        (ω.hamiltonianVectorField blowupHamiltonian (hamFlow ω blowupHamiltonian s x₀)) s :=
      (hcurve s hsI).hasDerivAt hI_nhds
    refine (coordQLM.hasFDerivAt.comp_hasDerivAt s hγ).congr_deriv ?_
    rw [hamiltonianVectorField_blowupHamiltonian]
    simp [q, coordQLM_apply]
  have hq_ne : ∀ s ∈ Set.Icc (0 : ℝ) t₀, q s ≠ 0 := by
    intro s hs h0
    have hs_slice : x₀ ∈ hamFlowSlice ω blowupHamiltonian s :=
      mem_hamFlowSlice_iff.mpr
        (hamFlowDomain_def ω blowupHamiltonian ▸ mem_flowDomain.mpr (hIcc_I hs))
    have hcons : blowupHamiltonian (hamFlow ω blowupHamiltonian s x₀) = 1 := by
      rw [hamFlow_conserves contDiff_blowupHamiltonian hs_slice]
      exact hx₀_lvl
    have hq_eq : (hamFlow ω blowupHamiltonian s x₀).ofLp.1 0 = 0 := h0
    simp only [blowupHamiltonian_apply, hq_eq, zero_pow (by norm_num : 3 ≠ 0), zero_mul] at hcons
    exact zero_ne_one hcons
  let F : ℝ → ℝ := fun s ↦ -(2 * (q s) ^ 2)⁻¹
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t₀, HasDerivAt F 1 s := by
    intro s hs
    have hq_ne_s : q s ≠ 0 := hq_ne s hs
    have hd1 : HasDerivAt (fun r ↦ 2 * (q r) ^ 2) (2 * (2 * q s * (q s) ^ 3)) s := by
      refine (((hq_deriv s hs).pow 2).const_mul 2).congr_deriv ?_
      ring
    refine ((hd1.inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq_ne_s))).neg).congr_deriv ?_
    field_simp [hq_ne_s]
  have hF_cont : ContinuousOn F (Set.Icc 0 t₀) := fun s hs ↦
    (hF_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 1) ht₀_pos hF_cont
    (fun s hs ↦ hF_deriv s (Set.Ioo_subset_Icc_self hs))
  have hFt : F t₀ - F 0 = t₀ := by
    rw [sub_zero, eq_div_iff ht₀_pos.ne'] at hc
    linarith
  have ht_le : t₀ ≤ (2 * q₀ ^ 2)⁻¹ := by
    dsimp only [F] at hFt
    rw [hq0] at hFt
    have hnn : 0 ≤ (2 * (q t₀) ^ 2)⁻¹ := by positivity
    linarith
  have hq₀_sq : 1 / ε < q₀ ^ 2 := by
    have h1 : Real.sqrt (1 / ε) < q₀ := by dsimp only [q₀]; linarith
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hlt : (2 * q₀ ^ 2)⁻¹ < t₀ := by
    have h1 : 2 * (1 / ε) < 2 * q₀ ^ 2 := by linarith
    have hprod : 1 < t₀ * (2 * q₀ ^ 2) := by
      have h2 : t₀ * (2 * (1 / ε)) = 1 := by dsimp only [t₀]; field_simp [hε.ne']
      nlinarith [ht₀_pos, h1]
    exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr hprod
  linarith

end Erratum1

/-! ### 4. Erratum 2: Open-Set Differentiated Coarea Failure -/

section Erratum2

/-- The ambient open energy shell `𝒜 = H₁⁻¹((1, 2))` in `PhaseSpace 1`. -/
def erratumOpenSet : Set (PhaseSpace 1) :=
  {x : PhaseSpace 1 | 1 < harmonicOsc1D x ∧ harmonicOsc1D x < 2}

/-- Membership characterization for `erratumOpenSet`. -/
@[simp]
theorem mem_erratumOpenSet_iff {x : PhaseSpace 1} :
    x ∈ erratumOpenSet ↔ 1 < harmonicOsc1D x ∧ harmonicOsc1D x < 2 := by rfl

/-- `erratumOpenSet` is open in `PhaseSpace 1`. -/
theorem isOpen_erratumOpenSet : IsOpen erratumOpenSet :=
  isOpen_Ioo.preimage contDiff_harmonicOsc1D.continuous

/-- `erratumOpenSet` is disjoint from the regular energy level `harmonicOsc1D ⁻¹' {1}`. -/
theorem erratumOpenSet_inter_levelSet_one :
    erratumOpenSet ∩ harmonicOsc1D ⁻¹' {1} = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_erratumOpenSet_iff, mem_preimage, mem_singleton_iff,
    mem_empty_iff_false, iff_false, not_and]
  rintro ⟨h1, _⟩ h2
  linarith

/-- Counterexample to unconditional differentiability of `E ↦ λ(𝒜 ∩ H_E)` for arbitrary ambient
open sets: even on the smooth, coercive 1D harmonic oscillator at the regular value `E₀ = 1`,
`E ↦ volume.real (𝒜 ∩ H_E)` has left derivative `0` and right derivative `2 π`, hence is not
differentiable at `1`. -/
theorem erratum_coarea_deriv_open_set_not_differentiable :
    ¬ DifferentiableAt ℝ
      (fun E ↦ volume.real (erratumOpenSet ∩ subenergySet harmonicOsc1D E)) 1 := by
  intro hdiff
  let f : ℝ → ℝ := fun E ↦ volume.real (erratumOpenSet ∩ subenergySet harmonicOsc1D E)
  have hf_le : ∀ E ≤ 1, f E = 0 := by
    intro E hE
    have hempty : erratumOpenSet ∩ subenergySet harmonicOsc1D E = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_erratumOpenSet_iff, mem_subenergySet_iff,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, ⟨_, hle⟩⟩
      linarith
    simp [f, hempty]
  have hleft : HasDerivWithinAt f 0 (Set.Iic 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr
      (fun E hE ↦ hf_le E hE) (hf_le 1 le_rfl)
  have hf_right : ∀ E ∈ Set.Ico (1 : ℝ) 2, f E = 2 * Real.pi * (E - 1) := by
    intro E hE
    have hset : erratumOpenSet ∩ subenergySet harmonicOsc1D E =
        subenergySet harmonicOsc1D E \ subenergySet harmonicOsc1D 1 := by
      ext x
      simp only [mem_inter_iff, mem_erratumOpenSet_iff, mem_subenergySet_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h0, hle⟩
        exact ⟨⟨h0, hle⟩, fun h ↦ by linarith [h.2]⟩
      · rintro ⟨⟨h0, hle⟩, hnot⟩
        have h1 : 1 < harmonicOsc1D x := by
          by_contra hle1
          exact hnot ⟨h0, le_of_not_gt hle1⟩
        exact ⟨⟨h1, lt_of_le_of_lt hle hE.2⟩, ⟨h0, hle⟩⟩
    have hsub : subenergySet harmonicOsc1D 1 ⊆ subenergySet harmonicOsc1D E := fun x hx ↦ by
      rw [mem_subenergySet_iff] at hx ⊢
      exact ⟨hx.1, hx.2.trans hE.1⟩
    have hm1 : MeasurableSet (subenergySet harmonicOsc1D 1) := by
      rw [subenergySet_harmonicOsc1D_eq_closedBall zero_le_one]
      exact measurableSet_closedBall
    have hfinE : volume (subenergySet harmonicOsc1D E) ≠ ∞ := by
      rw [volume_subenergySet_harmonicOsc1D (by linarith [hE.1])]
      exact ENNReal.ofReal_ne_top
    dsimp only [f]
    rw [hset, measureReal_sdiff hsub hm1 hfinE, ← stateDensity_def, ← stateDensity_def,
      stateDensity_harmonicOsc1D (by linarith [hE.1]), stateDensity_harmonicOsc1D zero_le_one]
    ring
  have hlin : HasDerivWithinAt (fun E : ℝ ↦ 2 * Real.pi * (E - 1)) (2 * Real.pi) (Set.Ici 1) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (2 * Real.pi)).hasDerivWithinAt
      (s := Set.Ici 1)
  have hright : HasDerivWithinAt f (2 * Real.pi) (Set.Ici 1) 1 := by
    refine hlin.congr_of_eventuallyEq ?_ (hf_right 1 ⟨le_rfl, one_lt_two⟩)
    filter_upwards [Ico_mem_nhdsGE one_lt_two] with E hE
    exact hf_right E hE
  have h0 : deriv f 1 = 0 :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iic 1)).derivWithin
      (uniqueDiffWithinAt_Iic 1)).symm.trans (hleft.derivWithin (uniqueDiffWithinAt_Iic 1))
  have h2pi : deriv f 1 = 2 * Real.pi :=
    ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ici 1)).derivWithin
      (uniqueDiffWithinAt_Ici 1)).symm.trans (hright.derivWithin (uniqueDiffWithinAt_Ici 1))
  linarith [Real.pi_pos]

end Erratum2

/-! ### 5. Erratum 3: Legendre Inversion Counterexamples -/

section Erratum3

/-- Counterexample to the unamended Legendre inversion identity for negative parameters `p < 0`:
on `A = [1, 2]`, `f(x) = √x` is concave and strictly increasing with convex inverse `g(y) = y²` on
`f(A) = [1, √2]`, yet at `p = -1 ≠ 0` one has
`convexLegendre (f '' A) g (-1) = 2 ≠ 2 + √2 = -(-1) * concaveLegendre A f (1 / (-1))`. -/
theorem erratum_legendre_inv_neg_param :
    let A : Set ℝ := Set.Icc (1 : ℝ) 2
    let f : ℝ → ℝ := Real.sqrt
    let g : ℝ → ℝ := fun y ↦ y ^ 2
    ConcaveOn ℝ A f ∧ StrictMonoOn f A ∧ (∀ x ∈ A, g (f x) = x) ∧
      ConvexOn ℝ (f '' A) g ∧ ¬ ConcaveOn ℝ (f '' A) g ∧
      convexLegendre (f '' A) g (-1) ≠ -(-1) * concaveLegendre A f (1 / (-1)) ∧
      legendreTransform (f '' A) g (-1) ≠ -(-1) * legendreTransform A f (1 / (-1)) := by
  intro A f g
  have hA_nn : A ⊆ Set.Ici (0 : ℝ) := fun x hx ↦ le_trans zero_le_one hx.1
  have hf_conc : ConcaveOn ℝ A f :=
    Real.strictConcaveOn_sqrt.concaveOn.subset hA_nn (convex_Icc 1 2)
  have hf_mono : StrictMonoOn f A := Real.strictMonoOn_sqrt.mono hA_nn
  have hinv : ∀ x ∈ A, g (f x) = x := fun x hx ↦ Real.sq_sqrt (hA_nn hx)
  have himg : f '' A = Set.Icc (1 : ℝ) (Real.sqrt 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx.1, Real.sqrt_le_sqrt hx.2⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨y ^ 2, ⟨by nlinarith, ?_⟩, Real.sqrt_sq (by linarith)⟩
      have hsq := pow_le_pow_left₀ (by linarith) hy2 2
      rwa [Real.sq_sqrt zero_le_two] at hsq
  have hg_conv : ConvexOn ℝ (f '' A) g := by
    rw [himg]
    exact (convexOn_pow 2).subset (fun y hy ↦ le_trans zero_le_one hy.1)
      (convex_Icc 1 (Real.sqrt 2))
  have hg_not_conc : ¬ ConcaveOn ℝ (f '' A) g := by
    intro hconc
    have h1 : (1 : ℝ) ∈ f '' A := ⟨1, ⟨le_rfl, by norm_num⟩, Real.sqrt_one⟩
    have h2 : Real.sqrt 2 ∈ f '' A := ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hineq := hconc.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [g, smul_eq_mul] at hineq
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hlt2 : Real.sqrt 2 < 3 / 2 := by
      have : Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    nlinarith
  have hLHS : convexLegendre (f '' A) g (-1) = 2 := by
    rw [convexLegendre_def]
    have hmem : (2 : ℝ) ∈ (fun y ↦ g y - (-1) * y) '' (f '' A) := by
      refine ⟨1, ⟨1, ⟨le_rfl, by norm_num⟩, Real.sqrt_one⟩, ?_⟩
      dsimp only [g]; ring
    have hlb : ∀ z ∈ (fun y ↦ g y - (-1) * y) '' (f '' A), (2 : ℝ) ≤ z := by
      rintro _ ⟨y, hy, rfl⟩
      rw [himg] at hy
      dsimp only [g]
      nlinarith [hy.1]
    exact le_antisymm (csInf_le ⟨2, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  have hRHS : concaveLegendre A f (1 / (-1)) = Real.sqrt 2 + 2 := by
    rw [concaveLegendre_def]
    have hmem : Real.sqrt 2 + 2 ∈ (fun x ↦ f x - (1 / (-1)) * x) '' A := by
      refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      dsimp only [f]; ring
    have hub : ∀ z ∈ (fun x ↦ f x - (1 / (-1)) * x) '' A, z ≤ Real.sqrt 2 + 2 := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [f]
      linarith [Real.sqrt_le_sqrt hx.2, hx.2]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨Real.sqrt 2 + 2, hub⟩ hmem)
  have hne : convexLegendre (f '' A) g (-1) ≠ -(-1) * concaveLegendre A f (1 / (-1)) := by
    rw [hLHS, hRHS]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    linarith
  refine ⟨hf_conc, hf_mono, hinv, hg_conv, hg_not_conc, hne, ?_⟩
  rw [legendreTransform_of_not_concaveOn hg_not_conc, legendreTransform_of_concaveOn hf_conc]
  exact hne

/-- Counterexample to the unamended Legendre inversion identity for strictly decreasing concave
functions: on `A = [1, 2]`, `f(x) = -x²` is concave and strictly decreasing with concave inverse
`g(y) = √(-y)` on `f(A) = [-4, -1]`, yet at `p = 1 ≠ 0` one has
`concaveLegendre (f '' A) g 1 = 6 ≠ 2 = -1 * concaveLegendre A f (1 / 1)`. -/
theorem erratum_legendre_inv_decreasing :
    let A : Set ℝ := Set.Icc (1 : ℝ) 2
    let f : ℝ → ℝ := fun x ↦ -(x ^ 2)
    let g : ℝ → ℝ := fun y ↦ Real.sqrt (-y)
    ConcaveOn ℝ A f ∧ StrictAntiOn f A ∧ (∀ x ∈ A, g (f x) = x) ∧
      ConcaveOn ℝ (f '' A) g ∧
      concaveLegendre (f '' A) g 1 ≠ -1 * concaveLegendre A f (1 / 1) ∧
      legendreTransform (f '' A) g 1 ≠ -1 * legendreTransform A f (1 / 1) := by
  intro A f g
  have hA_nn : A ⊆ Set.Ici (0 : ℝ) := fun x hx ↦ le_trans zero_le_one hx.1
  have hf_conc : ConcaveOn ℝ A f :=
    ((convexOn_pow 2).subset hA_nn (convex_Icc 1 2)).neg
  have hf_anti : StrictAntiOn f A := fun x hx y hy hxy ↦ by
    dsimp only [f]
    nlinarith [hx.1, hy.1]
  have hinv : ∀ x ∈ A, g (f x) = x := fun x hx ↦ by
    dsimp only [f, g]
    rw [neg_neg, Real.sqrt_sq (hA_nn hx)]
  have himg : f '' A = Set.Icc (-4 : ℝ) (-1) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp only [f]
      exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨Real.sqrt (-y), ⟨?_, ?_⟩, ?_⟩
      · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      · have h := Real.sqrt_le_sqrt (show -y ≤ (2 : ℝ) ^ 2 by linarith)
        rwa [Real.sqrt_sq zero_le_two] at h
      · dsimp only [f]
        rw [Real.sq_sqrt (by linarith)]
        ring
  have hg_conc : ConcaveOn ℝ (f '' A) g := by
    rw [himg]
    refine ⟨convex_Icc (-4) (-1), fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩
    have h := Real.strictConcaveOn_sqrt.concaveOn.2 (show (0 : ℝ) ≤ -y₁ by linarith [hy₁.2])
      (show (0 : ℝ) ≤ -y₂ by linarith [hy₂.2]) hu hv huv
    have hpt : -(u • y₁ + v • y₂) = u • (-y₁) + v • (-y₂) := by simp only [smul_eq_mul]; ring
    dsimp only [g]
    rwa [hpt]
  have hLHS : concaveLegendre (f '' A) g 1 = 6 := by
    rw [concaveLegendre_def]
    have hmem : (6 : ℝ) ∈ (fun y ↦ g y - 1 * y) '' (f '' A) := by
      refine ⟨-4, ⟨2, ⟨by norm_num, le_rfl⟩, by dsimp only [f]; norm_num⟩, ?_⟩
      dsimp only [g]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [show -(-4 : ℝ) = 4 by norm_num, h4]
      norm_num
    have hub : ∀ z ∈ (fun y ↦ g y - 1 * y) '' (f '' A), z ≤ 6 := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      rw [hinv x hx]
      dsimp only [f]
      nlinarith [hx.1, hx.2]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨6, hub⟩ hmem)
  have hRHS : concaveLegendre A f (1 / 1) = -2 := by
    rw [concaveLegendre_def]
    have hmem : (-2 : ℝ) ∈ (fun x ↦ f x - (1 / 1) * x) '' A := by
      refine ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
      dsimp only [f]; norm_num
    have hub : ∀ z ∈ (fun x ↦ f x - (1 / 1) * x) '' A, z ≤ -2 := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [f]
      nlinarith [hx.1]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨-2, hub⟩ hmem)
  have hne : concaveLegendre (f '' A) g 1 ≠ -1 * concaveLegendre A f (1 / 1) := by
    rw [hLHS, hRHS]
    norm_num
  refine ⟨hf_conc, hf_anti, hinv, hg_conc, hne, ?_⟩
  rw [legendreTransform_of_concaveOn hg_conc, legendreTransform_of_concaveOn hf_conc]
  exact hne

end Erratum3

/-! ### 6. Erratum 4: Laplace Approximation Counterexamples -/

section Erratum4

/-- A globally negative phase function agreeing with `E ↦ -(E + 1)` on `[0, ∞)` and with
`-Real.exp E` on `(-∞, 0)`. -/
noncomputable def negExpLinear (E : ℝ) : ℝ :=
  if 0 ≤ E then -(E + 1) else -Real.exp E

/-- `negExpLinear` is strictly negative on all of `ℝ`. -/
theorem negExpLinear_lt_zero (E : ℝ) : negExpLinear E < 0 := by
  dsimp only [negExpLinear]
  split_ifs with h
  · linarith
  · exact neg_lt_zero.mpr (Real.exp_pos E)

/-- On `[0, ∞)`, `negExpLinear E = -(E + 1)`. -/
@[simp]
theorem negExpLinear_of_nonneg {E : ℝ} (hE : 0 ≤ E) :
    negExpLinear E = -(E + 1) := by
  simp [negExpLinear, hE]

private lemma deriv_negExpLinear_of_pos {E : ℝ} (hE : 0 < E) :
    deriv negExpLinear E = -1 := by
  have hev : negExpLinear =ᶠ[𝓝 E] fun t ↦ -(t + 1) := by
    filter_upwards [Ioi_mem_nhds hE] with t ht
    exact negExpLinear_of_nonneg (le_of_lt ht)
  have hd : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) E :=
    (((hasDerivAt_id E).add_const 1).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma integrableOn_and_integral_id_mul_exp_neg_mul {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun E : ℝ ↦ E * Real.exp (-(β * E))) (Set.Ioi 0) volume ∧
      ∫ E in Set.Ioi (0 : ℝ), E * Real.exp (-(β * E)) = 1 / β ^ 2 := by
  let F : ℝ → ℝ := fun E ↦ -((β * E + 1) / β ^ 2) * Real.exp (-(β * E))
  have hF_deriv : ∀ E ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (E * Real.exp (-(β * E))) E := by
    intro E _
    have hd1 : HasDerivAt (fun t : ℝ ↦ -((β * t + 1) / β ^ 2)) (-(1 / β)) E := by
      have h := (((((hasDerivAt_id E).const_mul β).add_const 1).div_const (β ^ 2)).neg)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      field_simp [hβ.ne']
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(β * t))) (-β * Real.exp (-(β * E))) E := by
      have h := (((hasDerivAt_id E).const_mul β).neg).exp
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [mul_comm]
    refine (hd1.mul hd2).congr_deriv ?_
    field_simp [hβ.ne']
    ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) atTop (𝓝 0) := by
      have h := (Real.isLittleO_pow_exp_atTop (n := 1)).tendsto_div_nhds_zero
      refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
      dsimp only
      rw [pow_one, Real.exp_neg, div_eq_mul_inv]
    have hscale : Tendsto (fun E : ℝ ↦ β * E) atTop atTop :=
      tendsto_id.const_mul_atTop hβ
    have h1 : Tendsto (fun E : ℝ ↦ (β * E) * Real.exp (-(β * E))) atTop (𝓝 0) :=
      hlin.comp hscale
    have h2 : Tendsto (fun E : ℝ ↦ Real.exp (-(β * E))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale)
    have hsum : Tendsto
        (fun E : ℝ ↦ -(1 / β ^ 2) * ((β * E) * Real.exp (-(β * E)) + Real.exp (-(β * E))))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (h1.add h2).const_mul (-(1 / β ^ 2))
    refine hsum.congr fun E ↦ ?_
    dsimp only [F]
    ring
  have hint : IntegrableOn (fun E : ℝ ↦ E * Real.exp (-(β * E))) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv
      (fun E hE ↦ mul_nonneg (le_of_lt hE) (Real.exp_pos _).le) hF_tendsto
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_tendsto
  refine ⟨hint, ?_⟩
  rw [hval]
  dsimp only [F]
  simp [div_eq_mul_inv]

/-- Counterexample to the order-`0` Laplace approximation claim: for `f ≡ 1` and the globally
negative phase `φ = negExpLinear` (equal to `-(E + 1)` on `[0, ∞)`), the ratio `I(β) / I₀(β)`
equals `-1 / β` for every `β > 0` and tends to `0 ≠ 1` as `β → ∞`. -/
theorem erratum_laplace_approx_order_zero :
    let f : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := negExpLinear
    let I₀ : ℝ → ℝ := fun β ↦ -sSup ((fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0)
    (∀ E : ℝ, φ E < 0) ∧
      IntegrableOn (fun E ↦ f E * Real.exp (φ E)) (Set.Ioi 0) volume ∧
      (∀ β : ℝ, 0 < β → laplaceIntegral f φ β / I₀ β = -(1 / β)) ∧
      Tendsto (fun β ↦ laplaceIntegral f φ β / I₀ β) atTop (𝓝 0) ∧
      ¬ Tendsto (fun β ↦ laplaceIntegral f φ β / I₀ β) atTop (𝓝 1) := by
  intro f φ I₀
  have hneg : ∀ E : ℝ, φ E < 0 := negExpLinear_lt_zero
  have hint : IntegrableOn (fun E ↦ f E * Real.exp (φ E)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun E : ℝ ↦ Real.exp (-1) * Real.exp ((-1 : ℝ) * E))
        (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (Real.exp (-1))
    refine h1.congr_fun (fun E hE ↦ ?_) measurableSet_Ioi
    dsimp only [f, φ]
    rw [negExpLinear_of_nonneg (le_of_lt hE), one_mul, ← Real.exp_add]
    congr 1; ring
  have hratio : ∀ β : ℝ, 0 < β → laplaceIntegral f φ β / I₀ β = -(1 / β) := by
    intro β hβ
    have hI : laplaceIntegral f φ β = Real.exp (-β) / β := by
      rw [laplaceIntegral_def]
      have hcongr : Set.EqOn (fun E ↦ f E * Real.exp (β * φ E))
          (fun E ↦ Real.exp (-β) * Real.exp ((-β) * E)) (Set.Ioi 0) := by
        intro E hE
        dsimp only [f, φ]
        rw [negExpLinear_of_nonneg (le_of_lt hE), one_mul, ← Real.exp_add]
        congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0]
      simp [div_eq_mul_inv]
    have hsup : sSup ((fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0) = Real.exp (-β) := by
      have hmem : Real.exp (-β) ∈ (fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0 := by
        refine ⟨0, Set.self_mem_Ici, ?_⟩
        simp [f, φ]
      have hub : ∀ z ∈ (fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0, z ≤ Real.exp (-β) := by
        rintro _ ⟨E, hE, rfl⟩
        dsimp only [f, φ]
        rw [negExpLinear_of_nonneg hE, one_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hE])
      exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨Real.exp (-β), hub⟩ hmem)
    dsimp only [I₀]
    rw [hI, hsup]
    field_simp [hβ.ne', (Real.exp_pos (-β)).ne']
  have hlim : Tendsto (fun β ↦ laplaceIntegral f φ β / I₀ β) atTop (𝓝 0) := by
    have h0 : Tendsto (fun β : ℝ ↦ -(1 / β)) atTop (𝓝 0) := by
      simpa only [id_eq, neg_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg
    exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ (hratio β hβ).symm)
  refine ⟨hneg, hint, hratio, hlim, fun h1 ↦ zero_ne_one (tendsto_nhds_unique hlim h1)⟩

/-- Counterexample to the interior order-`1` Laplace approximation claim: for `f(E) = E` and
`φ = negExpLinear`, for every `β > 0` the integrand attains its maximum on `[0, ∞)` at the
interior point `E₀ = 1 / β > 0` where `φ'(E₀) = -1 ≠ 0`, yet `I(β) / I₁(β) = e ≠ 1` for all
`β > 0`. -/
theorem erratum_laplace_approx_order_one_interior :
    let f : ℝ → ℝ := id
    let φ : ℝ → ℝ := negExpLinear
    let I₁ : ℝ → ℝ := fun β ↦
      -(1 / (β * deriv φ (1 / β))) * sSup ((fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0)
    (∀ E : ℝ, φ E < 0) ∧
      IntegrableOn (fun E ↦ f E * Real.exp (φ E)) (Set.Ioi 0) volume ∧
      (∀ β : ℝ, 0 < β → deriv φ (1 / β) = -1) ∧
      (∀ β : ℝ, 0 < β → IsMaxOn (fun E ↦ f E * Real.exp (β * φ E)) (Set.Ici 0) (1 / β)) ∧
      (∀ β : ℝ, 0 < β → laplaceIntegral f φ β / I₁ β = Real.exp 1) ∧
      Tendsto (fun β ↦ laplaceIntegral f φ β / I₁ β) atTop (𝓝 (Real.exp 1)) ∧
      ¬ Tendsto (fun β ↦ laplaceIntegral f φ β / I₁ β) atTop (𝓝 1) := by
  intro f φ I₁
  have hneg : ∀ E : ℝ, φ E < 0 := negExpLinear_lt_zero
  have hint : IntegrableOn (fun E ↦ f E * Real.exp (φ E)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun E : ℝ ↦ Real.exp (-1) * (E * Real.exp (-(1 * E))))
        (Set.Ioi 0) volume :=
      (integrableOn_and_integral_id_mul_exp_neg_mul zero_lt_one).1.const_mul (Real.exp (-1))
    refine h1.congr_fun (fun E hE ↦ ?_) measurableSet_Ioi
    dsimp only [f, φ, id_eq]
    rw [negExpLinear_of_nonneg (le_of_lt hE), mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hderiv : ∀ β : ℝ, 0 < β → deriv φ (1 / β) = -1 := fun β hβ ↦
    deriv_negExpLinear_of_pos (one_div_pos.mpr hβ)
  have hmax : ∀ β : ℝ, 0 < β →
      IsMaxOn (fun E ↦ f E * Real.exp (β * φ E)) (Set.Ici 0) (1 / β) := by
    intro β hβ E hE
    change E * Real.exp (β * negExpLinear E) ≤ (1 / β) * Real.exp (β * negExpLinear (1 / β))
    have hE0 : 0 ≤ E := hE
    have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
    rw [negExpLinear_of_nonneg hE0, negExpLinear_of_nonneg hinv_pos.le]
    have h1 : β * E ≤ Real.exp (β * E - 1) := by linarith [Real.add_one_le_exp (β * E - 1)]
    have h2 : β * E * Real.exp (β * -(E + 1)) ≤ Real.exp (β * -(1 / β + 1)) :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; field_simp [hβ.ne']; ring)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hβ).le
    calc E * Real.exp (β * -(E + 1))
        = β⁻¹ * (β * E * Real.exp (β * -(E + 1))) := by field_simp [hβ.ne']
      _ ≤ β⁻¹ * Real.exp (β * -(1 / β + 1)) := h3
      _ = 1 / β * Real.exp (β * -(1 / β + 1)) := by rw [one_div]
  have hratio : ∀ β : ℝ, 0 < β → laplaceIntegral f φ β / I₁ β = Real.exp 1 := by
    intro β hβ
    have hI : laplaceIntegral f φ β = Real.exp (-β) / β ^ 2 := by
      rw [laplaceIntegral_def]
      have hcongr : Set.EqOn (fun E ↦ f E * Real.exp (β * φ E))
          (fun E ↦ Real.exp (-β) * (E * Real.exp (-(β * E)))) (Set.Ioi 0) := by
        intro E hE
        dsimp only [f, φ, id_eq]
        rw [negExpLinear_of_nonneg (le_of_lt hE), mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        (integrableOn_and_integral_id_mul_exp_neg_mul hβ).2]
      ring
    have hsup : sSup ((fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0) =
        Real.exp (-β) * Real.exp (-1) / β := by
      have hval : f (1 / β) * Real.exp (β * φ (1 / β)) = Real.exp (-β) * Real.exp (-1) / β := by
        dsimp only [f, φ, id_eq]
        rw [negExpLinear_of_nonneg (one_div_pos.mpr hβ).le, ← Real.exp_add]
        have hexp : β * -(1 / β + 1) = -β + -1 := by field_simp [hβ.ne']; ring
        rw [hexp]; ring
      have hmem : Real.exp (-β) * Real.exp (-1) / β ∈
          (fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0 :=
        ⟨1 / β, (one_div_pos.mpr hβ).le, hval⟩
      have hub : ∀ z ∈ (fun E ↦ f E * Real.exp (β * φ E)) '' Set.Ici 0,
          z ≤ Real.exp (-β) * Real.exp (-1) / β := by
        rintro _ ⟨E, hE, rfl⟩
        exact hval ▸ hmax β hβ hE
      exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)
    dsimp only [I₁]
    rw [hI, hderiv β hβ, hsup]
    simp_rw [Real.exp_neg]
    field_simp [hβ.ne', (Real.exp_pos β).ne', (Real.exp_pos 1).ne']
  have hlim : Tendsto (fun β ↦ laplaceIntegral f φ β / I₁ β) atTop (𝓝 (Real.exp 1)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ (hratio β hβ).symm)
  have hexp_ne : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  refine ⟨hneg, hint, hderiv, hmax, hratio, hlim,
    fun h1 ↦ hexp_ne (tendsto_nhds_unique hlim h1)⟩

end Erratum4

end Papers.arxiv_2604_25066
