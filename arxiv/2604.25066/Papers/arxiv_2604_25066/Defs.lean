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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for Microcanonical Measures and Thermodynamic Transforms

This module introduces the canonical carriers and core definitions for the formalization of
`arXiv:2604.25066v2` (*Invariant Measures in Hamiltonian Systems: The Analytical Foundations of
Statistical Physics* by Luis A. Cedeño-Pérez and Alexis E. López-Velázquez):

- The canonical Euclidean phase space `PhaseSpace n` of dimension `2 * n` equipped with the
  standard symplectic form `stdPhaseSymplecticForm n`, reproducing Hamilton's equations
  `q̇ = ∇_p H`, `ṗ = -∇_q H`.
- The maximal Hamiltonian flow `hamFlow`, its open domain `hamFlowDomain`, and time slices
  `hamFlowSlice`.
- Flow invariance (`IsFlowInvariantOn`, `IsFlowInvariantOnTime`, `IsSetFlowInvariant`) and
  flow preservation (`PreservesFlowOn`).
- The non-normalized and normalized microcanonical measures (`unnormMicrocanonicalMeasure`,
  `microcanonicalMeasure`) on level sets `H⁻¹({E₀})` using the `(finrank E - 1)`-dimensional
  Euclidean Hausdorff measure `μHE[finrank ℝ E - 1]`.
- Subenergy sets `subenergySet`, the microcanonical partition function `microcanonicalPartition`,
  the state density function `stateDensity`, the canonical partition function `canonicalPartition`,
  compound Hamiltonians `compoundHamiltonian`, and half-line convolution `halfLineConvolution`.
- The Legendre transforms (`concaveLegendre`, `convexLegendre`, `legendreTransform`), Boltzmann
  entropy `boltzmannEntropy`, Helmholtz free energy `helmholtzFreeEnergy`, and the Laplace
  integral `laplaceIntegral`.

## Main declarations

- `Papers.«arxiv-2604.25066».PhaseSpace`, `stdPhaseSymplecticForm`,
  `stdPhaseSymplecticForm_hamiltonianVectorField`
- `Papers.«arxiv-2604.25066».hamFlow`, `hamFlowDomain`, `hamFlowSlice`
- `Papers.«arxiv-2604.25066».IsFlowInvariantOn`, `IsFlowInvariantOnTime`, `IsSetFlowInvariant`,
  `PreservesFlowOn`
- `Papers.«arxiv-2604.25066».unnormMicrocanonicalMeasure`, `microcanonicalMeasure`,
  `microcanonicalPartition`, `subenergySet`, `stateDensity`, `canonicalPartition`,
  `compoundHamiltonian`, `halfLineConvolution`
- `Papers.«arxiv-2604.25066».concaveLegendre`, `convexLegendre`, `legendreTransform`,
  `boltzmannEntropy`, `helmholtzFreeEnergy`, `laplaceIntegral`

## Source correspondence

- Section 2.1 (`\label{SubsecMicro}`): phase space, Hamilton's equations, flow invariance,
  microcanonical measure (`\label{Eqdefomega}`), subenergy sets
- Section 2.2: flow preservation
- Section 2.3: microcanonical partition function, state density, compound Hamiltonian, canonical
  partition function
- Section 3.1–3.2: Boltzmann entropy, Legendre transform, Helmholtz free energy, Laplace integral
-/

public section

open MeasureTheory Measure Set Module TauCeti
open scoped ENNReal InnerProductSpace Gradient Manifold

namespace Papers.arxiv_2604_25066

/-! ### 1. Euclidean Phase Space and Standard Symplectic Structure -/

/-- The canonical Euclidean phase space `ℝ^{2n}` of position-momentum pairs `(q, p)` with `L²`
inner product norm. -/
abbrev PhaseSpace (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- The standard symplectic form `ω₀((q₁, p₁), (q₂, p₂)) = ⟪q₁, p₂⟫ - ⟪p₁, q₂⟫` on
`PhaseSpace n`, obtained by transporting `TauCeti.stdSymplecticForm` along `WithLp.linearEquiv`. -/
noncomputable def stdPhaseSymplecticForm (n : ℕ) : SymplecticForm (PhaseSpace n) :=
  (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).transport
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).symm

/-- Evaluation formula for `stdPhaseSymplecticForm`. -/
@[simp]
theorem stdPhaseSymplecticForm_apply (n : ℕ) (u v : PhaseSpace n) :
    stdPhaseSymplecticForm n u v =
      ⟪u.ofLp.1, v.ofLp.2⟫_ℝ - ⟪u.ofLp.2, v.ofLp.1⟫_ℝ := by
  simp [stdPhaseSymplecticForm, stdSymplecticForm_apply]

/-- The real dimension of `PhaseSpace n` is `2 * n`. -/
theorem finrank_phaseSpace (n : ℕ) : finrank ℝ (PhaseSpace n) = 2 * n := by
  have e : PhaseSpace n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    WithLp.linearEquiv 2 ℝ _
  rw [e.finrank_eq, finrank_prod, finrank_euclideanSpace_fin, two_mul]

/-- **Hamilton's equations on `PhaseSpace n`.** If `H` has partial gradients `∇_q H = a` and
`∇_p H = b` at `x`, then its Hamiltonian vector field is `(b, -a)`. -/
theorem stdPhaseSymplecticForm_hamiltonianVectorField {n : ℕ} {H : PhaseSpace n → ℝ}
    {x : PhaseSpace n} {a b : EuclideanSpace ℝ (Fin n)}
    (hH : HasFDerivAt H (((innerSL ℝ a).coprod (innerSL ℝ b)).comp
      (WithLp.linearEquiv 2 ℝ _).toContinuousLinearEquiv.toContinuousLinearMap) x) :
    (stdPhaseSymplecticForm n).hamiltonianVectorField H x = WithLp.toLp 2 (b, -a) := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  intro v
  simp [inner_neg_left, add_comm]

/-! ### 2. Maximal Hamiltonian Flow -/

section HamiltonianFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The maximal temporal-spatial domain of the Hamiltonian flow generated by `H` with respect to
the symplectic form `ω`. -/
noncomputable def hamFlowDomain (ω : SymplecticForm E) (H : E → ℝ) : Set (ℝ × E) :=
  flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H)

/-- Unfolding lemma for `hamFlowDomain`. -/
theorem hamFlowDomain_def (ω : SymplecticForm E) (H : E → ℝ) :
    hamFlowDomain ω H = flowDomain (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) := by rfl

/-- The maximal Hamiltonian flow `Φ_t(x)` generated by `ω.hamiltonianVectorField H`. -/
noncomputable def hamFlow (ω : SymplecticForm E) (H : E → ℝ) (t : ℝ) (x : E) : E :=
  flowOf (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) t x

/-- Unfolding lemma for `hamFlow`. -/
theorem hamFlow_def (ω : SymplecticForm E) (H : E → ℝ) :
    hamFlow ω H = flowOf (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) := by rfl

/-- The spatial domain of definition of the time-`t` Hamiltonian flow map `hamFlow ω H t`. -/
noncomputable def hamFlowSlice (ω : SymplecticForm E) (H : E → ℝ) (t : ℝ) : Set E :=
  {x : E | (t, x) ∈ hamFlowDomain ω H}

/-- Membership characterization for `hamFlowSlice`. -/
@[simp]
theorem mem_hamFlowSlice_iff {ω : SymplecticForm E} {H : E → ℝ} {t : ℝ} {x : E} :
    x ∈ hamFlowSlice ω H t ↔ (t, x) ∈ hamFlowDomain ω H := by rfl

/-- At time `t = 0`, the Hamiltonian flow is the identity map. -/
@[simp]
theorem hamFlow_zero (ω : SymplecticForm E) (H : E → ℝ) (x : E) :
    hamFlow ω H 0 x = x :=
  flowOf_zero (I := 𝓘(ℝ, E)) (ω.hamiltonianVectorField H) x

/-- A `C²` Hamiltonian has a `C¹` Hamiltonian vector field as a smooth section of the tangent
bundle of `E`. -/
theorem contMDiff_hamiltonianVectorField_tangent {ω : SymplecticForm E} {H : E → ℝ}
    (hH : ContDiff ℝ 2 H) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ (⟨y, ω.hamiltonianVectorField H y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (ω.contDiff_hamiltonianVectorField hH)

/-- The maximal flow domain of a `C²` Hamiltonian is open in `ℝ × E`. -/
theorem isOpen_hamFlowDomain {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H) :
    IsOpen (hamFlowDomain ω H) :=
  isOpen_flowDomain (contMDiff_hamiltonianVectorField_tangent hH)

/-- Each time slice `hamFlowSlice ω H t` of a `C²` Hamiltonian is open in `E`. -/
theorem isOpen_hamFlowSlice {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H) (t : ℝ) :
    IsOpen (hamFlowSlice ω H t) :=
  (isOpen_hamFlowDomain hH).preimage (continuous_const.prodMk continuous_id)

/-- Every point lies in the time-`0` flow slice of a `C²` Hamiltonian. -/
theorem mem_hamFlowSlice_zero {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H) (x : E) :
    x ∈ hamFlowSlice ω H 0 :=
  mem_flowDomain_zero (contMDiff_hamiltonianVectorField_tangent hH) x

/-- If `x ∈ hamFlowSlice ω H t`, then `hamFlow ω H t x ∈ hamFlowSlice ω H (-t)`. -/
theorem hamFlow_mem_hamFlowSlice_neg {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    hamFlow ω H t x ∈ hamFlowSlice ω H (-t) :=
  neg_mem_flowDomain_flowOf (contMDiff_hamiltonianVectorField_tangent hH) hx

/-- Reversibility of the maximal Hamiltonian flow: `Φ_{-t}(Φ_t(x)) = x` on `hamFlowSlice ω H t`. -/
theorem hamFlow_neg_hamFlow {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {t : ℝ} {x : E} (hx : x ∈ hamFlowSlice ω H t) :
    hamFlow ω H (-t) (hamFlow ω H t x) = x :=
  flowOf_neg_flowOf (contMDiff_hamiltonianVectorField_tangent hH) hx

/-- The time-`t` Hamiltonian flow is injective on `hamFlowSlice ω H t`. -/
theorem injOn_hamFlow {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H) (t : ℝ) :
    InjOn (hamFlow ω H t) (hamFlowSlice ω H t) := by
  intro x hx y hy hxy
  have h1 := hamFlow_neg_hamFlow hH hx
  have h2 := hamFlow_neg_hamFlow hH hy
  rw [← h1, hxy, h2]

/-- The time-`t` Hamiltonian flow maps `hamFlowSlice ω H t` onto `hamFlowSlice ω H (-t)`. -/
theorem hamFlow_image_slice {ω : SymplecticForm E} {H : E → ℝ} (hH : ContDiff ℝ 2 H) (t : ℝ) :
    hamFlow ω H t '' hamFlowSlice ω H t = hamFlowSlice ω H (-t) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hamFlow_mem_hamFlowSlice_neg hH hx
  · intro hy
    refine ⟨hamFlow ω H (-t) y, ?_, ?_⟩
    · simpa only [neg_neg] using hamFlow_mem_hamFlowSlice_neg hH hy
    · simpa only [neg_neg] using hamFlow_neg_hamFlow hH hy

private lemma norm_gradient_eq_norm_fderiv (H : E → ℝ) (x : E) :
    ‖gradient H x‖ = ‖fderiv ℝ H x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma enorm_gradient_eq_enorm_fderiv (H : E → ℝ) (x : E) :
    ‖gradient H x‖ₑ = ‖fderiv ℝ H x‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm]
  congr 1
  ext
  exact norm_gradient_eq_norm_fderiv H x

end HamiltonianFlow

/-! ### 3. Flow Invariance, Flow Preservation, and Subenergy Sets -/

section FlowInvarianceDefs

variable {E : Type*}

/-- A measure `μ` supported on `S` is **flow invariant over times in `T`** if `μ(Φ_t(A)) = μ(A)`
for every `t ∈ T` and every measurable subset `A ⊆ S` lying in the time-`t` flow domain whose
image `Φ_t(A)` is measurable. -/
def IsFlowInvariantOnTime [MeasurableSpace E] (Φ : ℝ → E → E) (D : Set (ℝ × E)) (T : Set ℝ)
    (S : Set E) (μ : Measure E) : Prop :=
  ∀ t ∈ T, ∀ A : Set E, A ⊆ S → (∀ x ∈ A, (t, x) ∈ D) →
    MeasurableSet A → MeasurableSet (Φ t '' A) → μ (Φ t '' A) = μ A

/-- Characterization of `IsFlowInvariantOnTime`. -/
theorem isFlowInvariantOnTime_iff [MeasurableSpace E] {Φ : ℝ → E → E} {D : Set (ℝ × E)}
    {T : Set ℝ} {S : Set E} {μ : Measure E} :
    IsFlowInvariantOnTime Φ D T S μ ↔
      ∀ t ∈ T, ∀ A : Set E, A ⊆ S → (∀ x ∈ A, (t, x) ∈ D) →
        MeasurableSet A → MeasurableSet (Φ t '' A) → μ (Φ t '' A) = μ A := by rfl

/-- A measure `μ` supported on `S` is **invariant under the flow** if it is flow invariant for all
real times `t ∈ ℝ`. -/
def IsFlowInvariantOn [MeasurableSpace E] (Φ : ℝ → E → E) (D : Set (ℝ × E)) (S : Set E)
    (μ : Measure E) : Prop :=
  IsFlowInvariantOnTime Φ D Set.univ S μ

/-- Characterization of `IsFlowInvariantOn`. -/
theorem isFlowInvariantOn_iff [MeasurableSpace E] {Φ : ℝ → E → E} {D : Set (ℝ × E)} {S : Set E}
    {μ : Measure E} :
    IsFlowInvariantOn Φ D S μ ↔
      ∀ t : ℝ, ∀ A : Set E, A ⊆ S → (∀ x ∈ A, (t, x) ∈ D) →
        MeasurableSet A → MeasurableSet (Φ t '' A) → μ (Φ t '' A) = μ A := by
  simp [IsFlowInvariantOn, IsFlowInvariantOnTime]

/-- A measurable set `A` has **flow-invariant measure** under `μ` if `μ(Φ_t(A)) = μ(A)` for every
time `t` where `Φ_t` is defined on `A` and `Φ_t(A)` is measurable. -/
def IsSetFlowInvariant [MeasurableSpace E] (Φ : ℝ → E → E) (D : Set (ℝ × E)) (A : Set E)
    (μ : Measure E) : Prop :=
  ∀ t : ℝ, (∀ x ∈ A, (t, x) ∈ D) → MeasurableSet (Φ t '' A) → μ (Φ t '' A) = μ A

/-- Characterization of `IsSetFlowInvariant`. -/
theorem isSetFlowInvariant_iff [MeasurableSpace E] {Φ : ℝ → E → E} {D : Set (ℝ × E)} {A : Set E}
    {μ : Measure E} :
    IsSetFlowInvariant Φ D A μ ↔
      ∀ t : ℝ, (∀ x ∈ A, (t, x) ∈ D) → MeasurableSet (Φ t '' A) → μ (Φ t '' A) = μ A := by rfl

/-- A measure `μ` **preserves the flow** over times `t ∈ T` if `(Φ_t)_* μ = μ` for all `t ∈ T`. -/
def PreservesFlowOn [MeasurableSpace E] (Φ : ℝ → E → E) (T : Set ℝ) (μ : Measure E) : Prop :=
  ∀ t ∈ T, Measure.map (Φ t) μ = μ

/-- Characterization of `PreservesFlowOn`. -/
theorem preservesFlowOn_iff [MeasurableSpace E] {Φ : ℝ → E → E} {T : Set ℝ} {μ : Measure E} :
    PreservesFlowOn Φ T μ ↔ ∀ t ∈ T, Measure.map (Φ t) μ = μ := by rfl

/-- The **subenergy set** `H_E = H⁻¹([0, E])`. -/
def subenergySet (H : E → ℝ) (E₀ : ℝ) : Set E :=
  H ⁻¹' Set.Icc 0 E₀

/-- Membership characterization for `subenergySet`. -/
@[simp]
theorem mem_subenergySet_iff {H : E → ℝ} {E₀ : ℝ} {x : E} :
    x ∈ subenergySet H E₀ ↔ 0 ≤ H x ∧ H x ≤ E₀ := by rfl

/-- The **compound Hamiltonian** `H(x₁, x₂) = H₁(x₁) + H₂(x₂)` on the `L²` product phase space
`WithLp 2 (E₁ × E₂)`. -/
def compoundHamiltonian {E₁ E₂ : Type*} (H₁ : E₁ → ℝ) (H₂ : E₂ → ℝ) :
    WithLp 2 (E₁ × E₂) → ℝ :=
  fun x ↦ H₁ x.ofLp.1 + H₂ x.ofLp.2

/-- Evaluation of `compoundHamiltonian`. -/
@[simp]
theorem compoundHamiltonian_apply {E₁ E₂ : Type*} (H₁ : E₁ → ℝ) (H₂ : E₂ → ℝ)
    (x : WithLp 2 (E₁ × E₂)) :
    compoundHamiltonian H₁ H₂ x = H₁ x.ofLp.1 + H₂ x.ofLp.2 := by rfl

end FlowInvarianceDefs

/-! ### 4. Microcanonical Measure, Partition Functions, and State Density -/

section Microcanonical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **non-normalized microcanonical measure** on the energy surface `H⁻¹({E₀})`:
`ω_{E₀}(A) = ∫_{A ∩ H⁻¹({E₀})} ‖∇H‖⁻¹ dμ_{E₀}`, realized as a Borel measure on `E` supported on
`H⁻¹({E₀})`, where `μ_{E₀}` is the `(finrank E - 1)`-dimensional Euclidean Hausdorff measure. -/
noncomputable def unnormMicrocanonicalMeasure (H : E → ℝ) (E₀ : ℝ) : Measure E :=
  (μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀})).withDensity (fun x ↦ ‖gradient H x‖ₑ⁻¹)

/-- Unfolding lemma for `unnormMicrocanonicalMeasure`. -/
theorem unnormMicrocanonicalMeasure_def (H : E → ℝ) (E₀ : ℝ) :
    unnormMicrocanonicalMeasure H E₀ =
      (μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀})).withDensity (fun x ↦ ‖gradient H x‖ₑ⁻¹) := by
  rfl

/-- Evaluation of `unnormMicrocanonicalMeasure` on a measurable set `A`. -/
theorem unnormMicrocanonicalMeasure_apply (H : E → ℝ) (E₀ : ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    unnormMicrocanonicalMeasure H E₀ A =
      ∫⁻ x in A ∩ H ⁻¹' {E₀}, ‖gradient H x‖ₑ⁻¹ ∂μHE[finrank ℝ E - 1] := by
  rw [unnormMicrocanonicalMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- Evaluation of `unnormMicrocanonicalMeasure` in terms of `‖fderiv ℝ H x‖ₑ⁻¹`. -/
theorem unnormMicrocanonicalMeasure_apply_fderiv (H : E → ℝ) (E₀ : ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    unnormMicrocanonicalMeasure H E₀ A =
      ∫⁻ x in A ∩ H ⁻¹' {E₀}, ‖fderiv ℝ H x‖ₑ⁻¹ ∂μHE[finrank ℝ E - 1] := by
  rw [unnormMicrocanonicalMeasure_apply H E₀ hA]
  exact lintegral_congr fun x ↦ by rw [enorm_gradient_eq_enorm_fderiv]

/-- Evaluation of `unnormMicrocanonicalMeasure` on a measurable subset `A ⊆ H⁻¹({E₀})`. -/
theorem unnormMicrocanonicalMeasure_apply_of_subset (H : E → ℝ) (E₀ : ℝ) {A : Set E}
    (hA : MeasurableSet A) (hsub : A ⊆ H ⁻¹' {E₀}) :
    unnormMicrocanonicalMeasure H E₀ A = ∫⁻ x in A, ‖gradient H x‖ₑ⁻¹ ∂μHE[finrank ℝ E - 1] := by
  rw [unnormMicrocanonicalMeasure_apply H E₀ hA, inter_eq_left.mpr hsub]

/-- `unnormMicrocanonicalMeasure H E₀` vanishes on measurable sets disjoint from `H⁻¹({E₀})`. -/
theorem unnormMicrocanonicalMeasure_eq_zero_of_disjoint (H : E → ℝ) (E₀ : ℝ) {A : Set E}
    (hA : MeasurableSet A) (hdisj : Disjoint A (H ⁻¹' {E₀})) :
    unnormMicrocanonicalMeasure H E₀ A = 0 := by
  rw [unnormMicrocanonicalMeasure_apply H E₀ hA, hdisj.inter_eq, setLIntegral_empty]

/-- When `H⁻¹({E₀})` is measurable (e.g. for continuous `H`), `unnormMicrocanonicalMeasure H E₀`
assigns measure zero to its complement. -/
theorem unnormMicrocanonicalMeasure_compl_levelSet {H : E → ℝ} {E₀ : ℝ}
    (hH : MeasurableSet (H ⁻¹' {E₀})) :
    unnormMicrocanonicalMeasure H E₀ (H ⁻¹' {E₀})ᶜ = 0 :=
  unnormMicrocanonicalMeasure_eq_zero_of_disjoint H E₀ hH.compl disjoint_compl_left

/-- The **normalized microcanonical measure** on `H⁻¹({E₀})`:
`ω_{E₀}(A) = Ω(E₀)⁻¹ ∫_{A ∩ H⁻¹({E₀})} ‖∇H‖⁻¹ dμ_{E₀}`. -/
noncomputable def microcanonicalMeasure (H : E → ℝ) (E₀ : ℝ) : Measure E :=
  (unnormMicrocanonicalMeasure H E₀ Set.univ)⁻¹ • unnormMicrocanonicalMeasure H E₀

/-- Unfolding lemma for `microcanonicalMeasure`. -/
theorem microcanonicalMeasure_def (H : E → ℝ) (E₀ : ℝ) :
    microcanonicalMeasure H E₀ =
      (unnormMicrocanonicalMeasure H E₀ Set.univ)⁻¹ • unnormMicrocanonicalMeasure H E₀ := by rfl

/-- Evaluation of `microcanonicalMeasure` on any set `A`. -/
@[simp]
theorem microcanonicalMeasure_apply (H : E → ℝ) (E₀ : ℝ) (A : Set E) :
    microcanonicalMeasure H E₀ A =
      (unnormMicrocanonicalMeasure H E₀ Set.univ)⁻¹ * unnormMicrocanonicalMeasure H E₀ A := by
  simp [microcanonicalMeasure_def]

/-- When `0 < ω_{E₀}(H⁻¹({E₀})) < ∞`, the normalized microcanonical measure is a probability
measure. -/
theorem isProbabilityMeasure_microcanonicalMeasure {H : E → ℝ} {E₀ : ℝ}
    (hpos : unnormMicrocanonicalMeasure H E₀ Set.univ ≠ 0)
    (hfin : unnormMicrocanonicalMeasure H E₀ Set.univ ≠ ∞) :
    IsProbabilityMeasure (microcanonicalMeasure H E₀) :=
  ⟨by rw [microcanonicalMeasure_apply, ENNReal.inv_mul_cancel hpos hfin]⟩

/-- The **microcanonical partition function** `Ω(E₀) = ∫_{H⁻¹({E₀})} ‖∇H‖⁻¹ dμ_{E₀}`. -/
noncomputable def microcanonicalPartition (H : E → ℝ) (E₀ : ℝ) : ℝ :=
  ∫ x in H ⁻¹' {E₀}, ‖gradient H x‖⁻¹ ∂μHE[finrank ℝ E - 1]

/-- Unfolding lemma for `microcanonicalPartition`. -/
theorem microcanonicalPartition_def (H : E → ℝ) (E₀ : ℝ) :
    microcanonicalPartition H E₀ =
      ∫ x in H ⁻¹' {E₀}, ‖gradient H x‖⁻¹ ∂μHE[finrank ℝ E - 1] := by rfl

/-- Evaluation of `microcanonicalPartition` in terms of `‖fderiv ℝ H x‖⁻¹`. -/
theorem microcanonicalPartition_eq_fderiv (H : E → ℝ) (E₀ : ℝ) :
    microcanonicalPartition H E₀ =
      ∫ x in H ⁻¹' {E₀}, ‖fderiv ℝ H x‖⁻¹ ∂μHE[finrank ℝ E - 1] := by
  rw [microcanonicalPartition_def]
  congr 1
  funext x
  rw [norm_gradient_eq_norm_fderiv]

/-- `microcanonicalPartition H E₀` is always nonnegative. -/
theorem microcanonicalPartition_nonneg (H : E → ℝ) (E₀ : ℝ) :
    0 ≤ microcanonicalPartition H E₀ :=
  integral_nonneg fun _ ↦ inv_nonneg.mpr (norm_nonneg _)

/-- When `unnormMicrocanonicalMeasure H E₀ Set.univ ≠ ∞`, its real total mass equals
`microcanonicalPartition H E₀`. -/
theorem unnormMicrocanonicalMeasure_real_univ_eq_microcanonicalPartition {H : E → ℝ} {E₀ : ℝ}
    (hfin : unnormMicrocanonicalMeasure H E₀ Set.univ ≠ ∞) :
    (unnormMicrocanonicalMeasure H E₀).real Set.univ = microcanonicalPartition H E₀ := by
  rw [Measure.real, unnormMicrocanonicalMeasure_apply H E₀ MeasurableSet.univ, univ_inter,
    microcanonicalPartition_def]
  have hmeas : AEMeasurable (fun x ↦ ‖gradient H x‖ₑ⁻¹)
      (μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀})) := by
    have : (fun x ↦ ‖gradient H x‖ₑ⁻¹) = (fun x ↦ ‖fderiv ℝ H x‖ₑ⁻¹) :=
      funext fun x ↦ by rw [enorm_gradient_eq_enorm_fderiv]
    rw [this]
    exact (measurable_fderiv ℝ H).eNorm.inv.aemeasurable
  have hae : ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict (H ⁻¹' {E₀})),
      ‖gradient H x‖ₑ⁻¹ < ∞ :=
    ae_lt_top' hmeas (by
      rwa [unnormMicrocanonicalMeasure_apply H E₀ MeasurableSet.univ, univ_inter] at hfin)
  rw [← integral_toReal hmeas hae]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_inv, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

/-- The **state density function** `g(E) = λ(H_E)`. -/
noncomputable def stateDensity (H : E → ℝ) (E₀ : ℝ) : ℝ :=
  volume.real (subenergySet H E₀)

/-- Unfolding lemma for `stateDensity`. -/
theorem stateDensity_def (H : E → ℝ) (E₀ : ℝ) :
    stateDensity H E₀ = volume.real (subenergySet H E₀) := by rfl

/-- The **canonical partition function** `𝒵(β) = ∫₀^∞ Ω(E) e^{-βE} dE`. -/
noncomputable def canonicalPartition (H : E → ℝ) (β : ℝ) : ℝ :=
  ∫ E₀ in Set.Ioi (0 : ℝ), microcanonicalPartition H E₀ * Real.exp (-(β * E₀))

/-- Unfolding lemma for `canonicalPartition`. -/
theorem canonicalPartition_def (H : E → ℝ) (β : ℝ) :
    canonicalPartition H β =
      ∫ E₀ in Set.Ioi (0 : ℝ), microcanonicalPartition H E₀ * Real.exp (-(β * E₀)) := by rfl

/-- `canonicalPartition H β` can equivalently be written over `Set.Ici 0`. -/
theorem canonicalPartition_eq_setIntegral_Ici (H : E → ℝ) (β : ℝ) :
    canonicalPartition H β =
      ∫ E₀ in Set.Ici (0 : ℝ), microcanonicalPartition H E₀ * Real.exp (-(β * E₀)) :=
  setIntegral_congr_set Ioi_ae_eq_Ici

end Microcanonical

/-! ### 5. Half-Line Convolution, Legendre Transforms, and Laplace Integrals -/

section Thermodynamics

/-- The **half-line convolution** `(f * g)(E) = ∫₀^E f(u) g(E - u) du` for functions on `[0, ∞)`. -/
noncomputable def halfLineConvolution (f g : ℝ → ℝ) (E : ℝ) : ℝ :=
  ∫ u in Set.Ioc (0 : ℝ) E, f u * g (E - u)

/-- Unfolding lemma for `halfLineConvolution`. -/
theorem halfLineConvolution_def (f g : ℝ → ℝ) (E : ℝ) :
    halfLineConvolution f g E = ∫ u in Set.Ioc (0 : ℝ) E, f u * g (E - u) := by rfl

/-- `halfLineConvolution f g E` agrees with Mathlib's `MeasureTheory.convolution` of the
nonnegative-half-line indicators `(Set.Ici 0).indicator f` and `(Set.Ici 0).indicator g`. -/
theorem halfLineConvolution_eq_convolution (f g : ℝ → ℝ) (E : ℝ) :
    halfLineConvolution f g E =
      convolution ((Set.Ici (0 : ℝ)).indicator f) ((Set.Ici (0 : ℝ)).indicator g)
        (ContinuousLinearMap.mul ℝ ℝ) volume E := by
  rw [halfLineConvolution_def, convolution_def]
  have h1 : (∫ t : ℝ, (ContinuousLinearMap.mul ℝ ℝ)
      ((Set.Ici (0 : ℝ)).indicator f t) ((Set.Ici (0 : ℝ)).indicator g (E - t))) =
      ∫ t in Set.Icc (0 : ℝ) E, f t * g (E - t) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc (0 : ℝ) E
    · have ht0 : t ∈ Set.Ici (0 : ℝ) := ht.1
      have htE : E - t ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr ht.2
      simp [indicator_of_mem ht, indicator_of_mem ht0, indicator_of_mem htE]
    · rw [indicator_of_notMem ht]
      by_cases ht0 : t ∈ Set.Ici (0 : ℝ)
      · have hnot : E - t ∉ Set.Ici (0 : ℝ) := by
          intro h
          exact ht ⟨ht0, by linarith [Set.mem_Ici.mp h]⟩
        simp [indicator_of_mem ht0, indicator_of_notMem hnot]
      · simp [indicator_of_notMem ht0]
  rw [h1]
  exact setIntegral_congr_set Ioc_ae_eq_Icc

/-- The **concave Legendre transform** `L^+_{xp} f(p) = sup_{x ∈ A} (f(x) - p x)`. -/
noncomputable def concaveLegendre (A : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  sSup ((fun x ↦ f x - p * x) '' A)

/-- Unfolding lemma for `concaveLegendre`. -/
theorem concaveLegendre_def (A : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    concaveLegendre A f p = sSup ((fun x ↦ f x - p * x) '' A) := by rfl

/-- The **convex Legendre transform** `L^-_{xp} f(p) = inf_{x ∈ A} (f(x) - p x)`. -/
noncomputable def convexLegendre (A : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  sInf ((fun x ↦ f x - p * x) '' A)

/-- Unfolding lemma for `convexLegendre`. -/
theorem convexLegendre_def (A : Set ℝ) (f : ℝ → ℝ) (p : ℝ) :
    convexLegendre A f p = sInf ((fun x ↦ f x - p * x) '' A) := by rfl

/-- The `EReal` extension of `f : ℝ → ℝ` on `A` by `⊤` outside `A`, used to bridge
`convexLegendre` with `TauCeti.fenchelConjugate`. -/
noncomputable def erealExtend (A : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : EReal := by
  classical
  exact if x ∈ A then (f x : EReal) else ⊤

/-- Value of `erealExtend` on `A`. -/
@[simp]
theorem erealExtend_of_mem {A : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ A) :
    erealExtend A f x = (f x : EReal) := by
  classical
  simp [erealExtend, hx]

/-- Value of `erealExtend` outside `A`. -/
@[simp]
theorem erealExtend_of_notMem {A : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hx : x ∉ A) :
    erealExtend A f x = ⊤ := by
  classical
  simp [erealExtend, hx]

/-- Bridge from `convexLegendre` to `TauCeti.fenchelConjugate`: when `A` is nonempty and
`f(x) - p x` is bounded below on `A`, `convexLegendre A f p` equals the negative of the
real value of the Fenchel conjugate of `erealExtend A f`. -/
theorem convexLegendre_eq_neg_fenchelConjugate {A : Set ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hA : A.Nonempty) (hbdd : BddBelow ((fun x ↦ f x - p * x) '' A)) :
    convexLegendre A f p =
      -(fenchelConjugate (LinearMap.mul ℝ ℝ) (erealExtend A f) p).toReal := by
  have hsup : fenchelConjugate (LinearMap.mul ℝ ℝ) (erealExtend A f) p =
      ((-convexLegendre A f p : ℝ) : EReal) := by
    rw [fenchelConjugate_apply]
    apply le_antisymm
    · refine iSup_le fun x ↦ ?_
      by_cases hx : x ∈ A
      · rw [erealExtend_of_mem hx, LinearMap.mul_apply']
        have hle : convexLegendre A f p ≤ f x - p * x :=
          csInf_le hbdd ⟨x, hx, rfl⟩
        have hneg : x * p - f x ≤ -convexLegendre A f p := by linarith
        exact_mod_cast hneg
      · rw [erealExtend_of_notMem hx]
        simp
    · have ⟨x₀, hx₀⟩ := hA
      have hne_bot : (⨆ x, ((LinearMap.mul ℝ ℝ x p : EReal) - erealExtend A f x)) ≠ ⊥ := by
        intro hbot
        have hle : ((x₀ * p : ℝ) : EReal) - (f x₀ : EReal) ≤ ⊥ := by
          have h1 := le_iSup (fun x ↦ ((LinearMap.mul ℝ ℝ x p : EReal) - erealExtend A f x)) x₀
          rw [hbot, erealExtend_of_mem hx₀, LinearMap.mul_apply'] at h1
          exact h1
        have : ((x₀ * p - f x₀ : ℝ) : EReal) ≤ ⊥ := by exact_mod_cast hle
        exact EReal.coe_ne_bot _ (le_bot_iff.mp this)
      have hne_top : (⨆ x, ((LinearMap.mul ℝ ℝ x p : EReal) - erealExtend A f x)) ≠ ⊤ := by
        obtain ⟨m, hm⟩ := hbdd
        have hle :
            (⨆ x, ((LinearMap.mul ℝ ℝ x p : EReal) - erealExtend A f x)) ≤ ((-m : ℝ) : EReal) := by
          refine iSup_le fun x ↦ ?_
          by_cases hx : x ∈ A
          · rw [erealExtend_of_mem hx, LinearMap.mul_apply']
            have hxle : m ≤ f x - p * x := hm ⟨x, hx, rfl⟩
            have hneg : x * p - f x ≤ -m := by linarith
            exact_mod_cast hneg
          · rw [erealExtend_of_notMem hx]
            simp
        intro htop
        rw [htop] at hle
        exact EReal.coe_ne_top (-m) (top_le_iff.mp hle)
      set s : EReal := ⨆ x, ((LinearMap.mul ℝ ℝ x p : EReal) - erealExtend A f x)
      have hs_eq : (s.toReal : EReal) = s := EReal.coe_toReal hne_top hne_bot
      rw [← hs_eq]
      norm_cast
      have hlb : -s.toReal ∈ lowerBounds ((fun x ↦ f x - p * x) '' A) := by
        rintro _ ⟨x, hx, rfl⟩
        have hle : ((x * p - f x : ℝ) : EReal) ≤ (s.toReal : EReal) := by
          rw [hs_eq]
          have h1 := le_iSup (fun y ↦ ((LinearMap.mul ℝ ℝ y p : EReal) - erealExtend A f y)) x
          rw [erealExtend_of_mem hx, LinearMap.mul_apply'] at h1
          exact_mod_cast h1
        have hreal : x * p - f x ≤ s.toReal := by exact_mod_cast hle
        linarith
      have hle_inf : -s.toReal ≤ convexLegendre A f p :=
        le_csInf (Set.Nonempty.image (fun x ↦ f x - p * x) hA) hlb
      linarith
  rw [hsup, EReal.toReal_coe, neg_neg]

/-- The **Legendre transform** `L_{xp} f(p)` of a concave or convex function `f` on `A`, taking
the supremum when `f` is concave on `A` and the infimum otherwise. -/
noncomputable def legendreTransform (A : Set ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ := by
  classical
  exact if ConcaveOn ℝ A f then concaveLegendre A f p else convexLegendre A f p

/-- For a concave function on `A`, `legendreTransform` agrees with `concaveLegendre`. -/
theorem legendreTransform_of_concaveOn {A : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ A f) (p : ℝ) :
    legendreTransform A f p = concaveLegendre A f p := by
  classical
  simp [legendreTransform, hf]

/-- For a function on `A` that is not concave on `A`, `legendreTransform` agrees with
`convexLegendre`. -/
theorem legendreTransform_of_not_concaveOn {A : Set ℝ} {f : ℝ → ℝ} (hf : ¬ ConcaveOn ℝ A f)
    (p : ℝ) :
    legendreTransform A f p = convexLegendre A f p := by
  classical
  simp [legendreTransform, hf]

/-- **Boltzmann's Principle**: the entropy `S(E) = k_B ln Ω(E)`. -/
noncomputable def boltzmannEntropy (kB : ℝ) (Ω : ℝ → ℝ) (E : ℝ) : ℝ :=
  kB * Real.log (Ω E)

/-- Unfolding lemma for `boltzmannEntropy`. -/
theorem boltzmannEntropy_def (kB : ℝ) (Ω : ℝ → ℝ) (E : ℝ) :
    boltzmannEntropy kB Ω E = kB * Real.log (Ω E) := by rfl

/-- The **Helmholtz free energy** `F(T) = L_{ST} U(T)` obtained as the convex Legendre transform
of the internal energy `U(S)` with respect to the temperature `T`. -/
noncomputable def helmholtzFreeEnergy (A_S : Set ℝ) (U : ℝ → ℝ) (T : ℝ) : ℝ :=
  convexLegendre A_S U T

/-- Unfolding lemma for `helmholtzFreeEnergy`. -/
theorem helmholtzFreeEnergy_def (A_S : Set ℝ) (U : ℝ → ℝ) (T : ℝ) :
    helmholtzFreeEnergy A_S U T = convexLegendre A_S U T := by rfl

/-- The **Laplace integral** `I(β) = ∫₀^∞ f(E) e^{β φ(E)} dE`. -/
noncomputable def laplaceIntegral (f φ : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ E in Set.Ioi (0 : ℝ), f E * Real.exp (β * φ E)

/-- Unfolding lemma for `laplaceIntegral`. -/
theorem laplaceIntegral_def (f φ : ℝ → ℝ) (β : ℝ) :
    laplaceIntegral f φ β = ∫ E in Set.Ioi (0 : ℝ), f E * Real.exp (β * φ E) := by rfl

end Thermodynamics

end Papers.arxiv_2604_25066
