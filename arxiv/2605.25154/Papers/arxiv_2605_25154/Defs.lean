module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, "Eigenvalues and
   eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric
   kernel", arXiv:2605.25154, https://arxiv.org/abs/2605.25154. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import PaperLib.Analysis.IntegralOperator.Multiplier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions, Operators, and Assumptions for Non-Local Neumann Dispersal

Defines the non-local Neumann and Dirichlet dispersal operators on $L^2(\Omega)$ over a bounded
open spatial domain $\Omega \subset \mathbb{R}^n$, the kernel regularity hypotheses `(J1)`--`(J4)`,
the three geometric domain sufficiency assumptions, the admissible Rayleigh variational sets
$A_1$ and $A_k$, and fundamental operator properties (compactness of the integral part,
self-adjointness, symmetrization of the quadratic form, and the trivial constant eigenpair).

## Main declarations

- `IsBoundedOpenDomain`, `KernelProperties`, `secondMoment`: standing domain and kernel assumptions.
- `localPotential`, `minLocalPotential`, `supContinuousSpectrum`: retained-mass potential
  $b(x) = \int_\Omega J(x-y)\,dy$ and the upper edge of the essential spectrum.
- `nonlocalKernelOp`, `nonlocalMultOp`, `nonlocalNeumannOp`, `nonlocalDirichletOp`: bounded
  self-adjoint operators on `Lp ℝ 2 (volume.restrict Ω)`.
- `trivialEigenfunction`, `nonlocalNeumannOp_trivialEigenfunction`: the mass-conserving constant
  eigenpair $(0, |\Omega|^{-1/2})$ (Remark 2.1).
- `IsNonlocalEigenpair`, `admissibleFirstSet`, `admissibleOrthoSet`, `principalRayleighSup`,
  `orthoRayleighSup`: variational eigenvalue formulation.
- `DomainProperties1`, `maxMomentOfInertia`, `DomainProperties2`, `IsGeometricLipConst`,
  `DomainProperties3`: geometric spectral-gap assumptions.

## Source correspondence

- `main.tex` (`arXiv:2605.25154`):
  - `\eqref{EQ:NonLocalNeumann}`, `\eqref{eq:nonlocal_eigenvalue_problem}`: `nonlocalNeumannOp`,
    `IsNonlocalEigenpair`.
  - `\label{asm:KernelProperties}`: `KernelProperties`.
  - `\label{asm:DomainProperties_1}`, `\eqref{eq:sufficient_cond}`: `DomainProperties1`.
  - `\label{asm:DomainProperties_2}`, `\eqref{eq:variance_condition}`: `DomainProperties2`.
  - `\label{asm:DomainProperties_3}`: `DomainProperties3`.
  - Remark 2.1 (`main.tex:262-267`): `trivialEigenfunction`,
    `nonlocalNeumannOp_trivialEigenfunction`.
  - `\eqref{eq:beta1_def}`, `\eqref{eq:eigenvalue_problem_1}`, `\eqref{eq:A_set_Def}`,
    `main.tex:802`: `admissibleFirstSet`, `admissibleOrthoSet`, `principalRayleighSup`,
    `orthoRayleighSup`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2605_25154

/-! ### Standing domain and kernel assumptions -/

section Assumptions

/-- Standing geometric condition on the spatial domain `Ω ⊆ ℝⁿ`: open, bounded, and nonempty. -/
@[expose] def IsBoundedOpenDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty

/-- Definitional unfolding of `IsBoundedOpenDomain`. -/
theorem isBoundedOpenDomain_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsBoundedOpenDomain Ω = (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty) :=
  rfl

theorem IsBoundedOpenDomain.isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : IsOpen Ω := hΩ.1

theorem IsBoundedOpenDomain.isBounded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : Bornology.IsBounded Ω := hΩ.2.1

theorem IsBoundedOpenDomain.nonempty {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : Ω.Nonempty := hΩ.2.2

theorem IsBoundedOpenDomain.measurableSet {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : MeasurableSet Ω := hΩ.1.measurableSet

theorem IsBoundedOpenDomain.volume_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : 0 < volume Ω :=
  hΩ.1.measure_pos volume hΩ.2.2

theorem IsBoundedOpenDomain.volume_lt_top {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : volume Ω < ⊤ :=
  hΩ.2.1.measure_lt_top

theorem IsBoundedOpenDomain.volume_ne_top {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : volume Ω ≠ ⊤ :=
  hΩ.volume_lt_top.ne

theorem IsBoundedOpenDomain.volume_real_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : 0 < volume.real Ω :=
  ENNReal.toReal_pos hΩ.volume_pos.ne' hΩ.volume_ne_top

theorem IsBoundedOpenDomain.isCompact_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : IsCompact (closure Ω) :=
  hΩ.2.1.isCompact_closure

theorem IsBoundedOpenDomain.nonempty_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : (closure Ω).Nonempty :=
  hΩ.2.2.closure

theorem IsBoundedOpenDomain.isFiniteMeasure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by simpa using hΩ.volume_lt_top⟩

/-- Assumption 1.1 (`asm:KernelProperties`): the integral kernel `J ∈ C⁰(ℝⁿ)` satisfies
nonnegativity with `J 0 > 0`, symmetry `J (-z) = J z`, unit integral `∫ z, J z = 1`, and finite
second moment `∫ z, J z * ‖z‖ ^ 2 < ∞`. -/
@[expose] def KernelProperties {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous J ∧
    ((∀ z, 0 ≤ J z) ∧ 0 < J 0) ∧
    (∀ z, J (-z) = J z) ∧
    (Integrable J volume ∧ ∫ z, J z = 1) ∧
    Integrable (fun z ↦ J z * ‖z‖ ^ 2) volume

/-- Definitional unfolding of `KernelProperties`. -/
theorem kernelProperties_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ) :
    KernelProperties J =
      (Continuous J ∧
        ((∀ z, 0 ≤ J z) ∧ 0 < J 0) ∧
        (∀ z, J (-z) = J z) ∧
        (Integrable J volume ∧ ∫ z, J z = 1) ∧
        Integrable (fun z ↦ J z * ‖z‖ ^ 2) volume) :=
  rfl

theorem KernelProperties.continuous {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) : Continuous J := hJ.1

theorem KernelProperties.nonneg {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ J z := hJ.2.1.1 z

theorem KernelProperties.pos_zero {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) : 0 < J 0 := hJ.2.1.2

theorem KernelProperties.symm {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) (z : EuclideanSpace ℝ (Fin n)) : J (-z) = J z := hJ.2.2.1 z

theorem KernelProperties.integrable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) : Integrable J volume := hJ.2.2.2.1.1

theorem KernelProperties.integral_eq_one {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) : ∫ z, J z = 1 := hJ.2.2.2.1.2

theorem KernelProperties.integrable_secondMoment {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) : Integrable (fun z ↦ J z * ‖z‖ ^ 2) volume := hJ.2.2.2.2

/-- The second moment `m₂(J) = ∫ z, J z * ‖z‖ ^ 2` of the dispersal kernel `J`. -/
@[expose] def secondMoment {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ z, J z * ‖z‖ ^ 2

/-- Definitional unfolding of `secondMoment`. -/
theorem secondMoment_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ) :
    secondMoment J = ∫ z, J z * ‖z‖ ^ 2 :=
  rfl

theorem secondMoment_nonneg {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) : 0 ≤ secondMoment J :=
  integral_nonneg fun z ↦ mul_nonneg (hJ.nonneg z) (sq_nonneg _)

end Assumptions

/-! ### Local retained-mass potential and upper edge of the essential spectrum -/

section LocalPotential

/-- The local retained-mass potential `b(x) = ∫ y in Ω, J (x - y)`. -/
@[expose] def localPotential {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y in Ω, J (x - y)

/-- Definitional unfolding of `localPotential`. -/
theorem localPotential_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    localPotential J Ω x = ∫ y in Ω, J (x - y) :=
  rfl

/-- Continuity of `x ↦ ∫ y in Ω, J (x - y)` for continuous `J` on bounded `Ω`. -/
theorem continuous_localPotential {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    Continuous (localPotential J Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ closure Ω) :=
    (isCompact_closedBall x₀ 1).prod hΩ.isCompact_closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hJc.comp (continuous_fst.sub continuous_snd)).continuousOn
  refine continuousAt_of_dominated
    (bound := fun _ ↦ max M 0) ?_ ?_ (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun x ↦
      (hJc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hxy : (x, y) ∈ Metric.closedBall x₀ 1 ×ˢ closure Ω := ⟨hx, subset_closure hy⟩
    exact (hM (x, y) hxy).trans (le_max_left M 0)
  · exact Filter.Eventually.of_forall fun y ↦
      (hJc.comp (continuous_id.sub continuous_const)).continuousAt

theorem localPotential_nonneg {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ localPotential J Ω x :=
  integral_nonneg fun _ ↦ hJ.nonneg _

theorem localPotential_le_one {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : KernelProperties J) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : localPotential J Ω x ≤ 1 := by
  have hint : Integrable (fun y ↦ J (x - y)) volume := by
    have h1 : Integrable (fun y ↦ J (-(y + -x))) volume :=
      (hJ.integrable.comp_neg).comp_add_right (-x)
    simpa [neg_add, sub_eq_neg_add, add_comm] using h1
  calc localPotential J Ω x
      = ∫ y in Ω, J (x - y) := rfl
    _ ≤ ∫ y, J (x - y) := setIntegral_le_integral hint (ae_of_all _ fun y ↦ hJ.nonneg _)
    _ = ∫ z, J z := integral_sub_left_eq_self J volume x
    _ = 1 := hJ.integral_eq_one

/-- Minimum retained mass `min_{x ∈ closure Ω} ∫ y in Ω, J (x - y)`. -/
@[expose] def minLocalPotential {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (localPotential J Ω '' closure Ω)

/-- Definitional unfolding of `minLocalPotential`. -/
theorem minLocalPotential_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    minLocalPotential J Ω = sInf (localPotential J Ω '' closure Ω) :=
  rfl

/-- Upper edge `sup σ_c(𝓛) = sup_{x ∈ closure Ω} (-b(x))` of the essential spectrum. -/
@[expose] def supContinuousSpectrum {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ -localPotential J Ω x) '' closure Ω)

/-- Definitional unfolding of `supContinuousSpectrum`. -/
theorem supContinuousSpectrum_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    supContinuousSpectrum J Ω = sSup ((fun x ↦ -localPotential J Ω x) '' closure Ω) :=
  rfl

/-- Attainment of `minLocalPotential` at a point of `closure Ω`. -/
theorem exists_mem_closure_localPotential_eq_min {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    ∃ x₀ ∈ closure Ω, localPotential J Ω x₀ = minLocalPotential J Ω := by
  obtain ⟨x₀, hx₀, hmin⟩ := hΩ.isCompact_closure.exists_isMinOn hΩ.nonempty_closure
    (continuous_localPotential hΩ hJc).continuousOn
  refine ⟨x₀, hx₀, le_antisymm ?_ (csInf_le (hΩ.isCompact_closure.image
    (continuous_localPotential hΩ hJc)).bddBelow ⟨x₀, hx₀, rfl⟩)⟩
  exact le_csInf (hΩ.nonempty_closure.image _) fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hmin hx

theorem minLocalPotential_le_localPotential {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    minLocalPotential J Ω ≤ localPotential J Ω x :=
  csInf_le (hΩ.isCompact_closure.image (continuous_localPotential hΩ hJc)).bddBelow
    ⟨x, hx, rfl⟩

theorem supContinuousSpectrum_eq_neg_minLocalPotential {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    supContinuousSpectrum J Ω = -minLocalPotential J Ω := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_mem_closure_localPotential_eq_min hΩ hJc
  refine le_antisymm ?_ ?_
  · refine csSup_le (hΩ.nonempty_closure.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (minLocalPotential_le_localPotential hΩ hJc hx)
  · rw [← hmin]
    have hbdd : BddAbove ((fun x ↦ -localPotential J Ω x) '' closure Ω) :=
      (hΩ.isCompact_closure.image (continuous_localPotential hΩ hJc).neg).bddAbove
    exact le_csSup hbdd ⟨x₀, hx₀, rfl⟩

end LocalPotential

/-! ### Non-local integral, multiplication, Neumann, and Dirichlet operators on `L²(Ω)` -/

section Operators

private lemma memLp_two_diff_kernel {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    MemLp (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦ J (x - y)) 2
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hcont : Continuous (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦ J (x - y)) :=
    hJc.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
    hcont.continuousOn
  have htop : MemLp (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦ J (x - y)) ∞
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable M ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod hΩ.measurableSet)] with p hp
    exact hM p ⟨subset_closure hp.1, subset_closure hp.2⟩
  exact htop.mono_exponent le_top

private lemma isRegularKernelLp_diff {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    IsRegularKernelLp (volume.restrict Ω) 2 (fun x y ↦ J (x - y)) :=
  isRegularKernelLp_two_of_memLp (memLp_two_diff_kernel hΩ hJc)

private lemma memLp_top_localPotential {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    MemLp (localPotential J Ω) ∞ (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (continuous_localPotential hΩ hJc).continuousOn
  refine memLp_top_of_bound (continuous_localPotential hΩ hJc).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact hM x (subset_closure hx)

private noncomputable def localPotentialLinfty {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    Lp ℝ ∞ (volume.restrict Ω) :=
  (memLp_top_localPotential hΩ hJc).toLp (localPotential J Ω)

/-- The compact integral part `(𝓚 v)(x) = ∫ y in Ω, J (x - y) * v y` on `L²(Ω)`. -/
def nonlocalKernelOp {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := by
  classical
  exact if h : IsBoundedOpenDomain Ω ∧ Continuous J then
    regularKernelCLM (fun x y ↦ J (x - y)) 2 (isRegularKernelLp_diff h.1 h.2)
  else
    0

/-- The multiplication part `(𝓜 v)(x) = b(x) * v(x)` on `L²(Ω)` where
`b(x) = ∫ y in Ω, J (x - y)`. -/
def nonlocalMultOp {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := by
  classical
  exact if h : IsBoundedOpenDomain Ω ∧ Continuous J then
    Lp.mulOp (localPotentialLinfty J Ω h.1 h.2)
  else
    0

/-- The non-local Neumann dispersal operator `𝓛 = 𝓚 - 𝓜`, acting by
`(𝓛 v)(x) = ∫ y in Ω, J (x - y) * (v y - v x)` (`\eqref{EQ:NonLocalNeumann}`). -/
@[expose] def nonlocalNeumannOp {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  nonlocalKernelOp J Ω - nonlocalMultOp J Ω

/-- Definitional unfolding of `nonlocalNeumannOp`. -/
theorem nonlocalNeumannOp_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nonlocalNeumannOp J Ω = nonlocalKernelOp J Ω - nonlocalMultOp J Ω :=
  rfl

@[simp]
theorem nonlocalNeumannOp_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (v : Lp ℝ 2 (volume.restrict Ω)) :
    nonlocalNeumannOp J Ω v = nonlocalKernelOp J Ω v - nonlocalMultOp J Ω v :=
  rfl

/-- The non-local Dirichlet dispersal operator `𝓛_D = 𝓚 - 1` on `L²(Ω)` for unit-integral
kernels (`\int_{\mathbb{R}^n} J(z) dz = 1`). -/
@[expose] def nonlocalDirichletOp {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  nonlocalKernelOp J Ω - 1

/-- Definitional unfolding of `nonlocalDirichletOp`. -/
theorem nonlocalDirichletOp_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    nonlocalDirichletOp J Ω = nonlocalKernelOp J Ω - 1 :=
  rfl

@[simp]
theorem nonlocalDirichletOp_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (v : Lp ℝ 2 (volume.restrict Ω)) :
    nonlocalDirichletOp J Ω v = nonlocalKernelOp J Ω v - v :=
  rfl

private lemma nonlocalKernelOp_eq_of {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    nonlocalKernelOp J Ω =
      regularKernelCLM (fun x y ↦ J (x - y)) 2 (isRegularKernelLp_diff hΩ hJc) := by
  classical
  exact dite_eq_left ⟨hΩ, hJc⟩

private lemma nonlocalMultOp_eq_of {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    nonlocalMultOp J Ω = Lp.mulOp (localPotentialLinfty J Ω hΩ hJc) := by
  classical
  exact dite_eq_left ⟨hΩ, hJc⟩

/-- Compactness of the integral operator `nonlocalKernelOp J Ω : L²(Ω) →L[ℝ] L²(Ω)`. -/
theorem isCompactOperator_nonlocalKernelOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    IsCompactOperator (nonlocalKernelOp J Ω) := by
  rw [nonlocalKernelOp_eq_of hΩ hJc]
  exact isCompactOperator_regularKernelCLM_two (memLp_two_diff_kernel hΩ hJc)
    (isRegularKernelLp_diff hΩ hJc)

/-- Self-adjointness of `nonlocalKernelOp J Ω` on `L²(Ω)` when `J (-z) = J z`. -/
theorem isSelfAdjoint_nonlocalKernelOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (hJsymm : ∀ z, J (-z) = J z) :
    IsSelfAdjoint (nonlocalKernelOp J Ω) := by
  rw [nonlocalKernelOp_eq_of hΩ hJc]
  refine isSelfAdjoint_regularKernelCLM_two (memLp_two_diff_kernel hΩ hJc)
    (isRegularKernelLp_diff hΩ hJc) fun x y ↦ ?_
  simpa [star_trivial, neg_sub] using hJsymm (x - y)

/-- Almost-everywhere evaluation of `nonlocalKernelOp J Ω v`. -/
theorem coeFn_nonlocalKernelOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    (nonlocalKernelOp J Ω v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∫ y in Ω, J (x - y) * v y := by
  rw [nonlocalKernelOp_eq_of hΩ hJc]
  exact coeFn_regularKernelCLM (isRegularKernelLp_diff hΩ hJc) v

/-- Almost-everywhere evaluation of `nonlocalMultOp J Ω v`. -/
theorem coeFn_nonlocalMultOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    (nonlocalMultOp J Ω v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ localPotential J Ω x * v x := by
  rw [nonlocalMultOp_eq_of hΩ hJc]
  filter_upwards [(Lp.mulOp_eq_iff (localPotentialLinfty J Ω hΩ hJc) v _).1 rfl,
    (memLp_top_localPotential hΩ hJc).coeFn_toLp] with x hx1 hx2
  rw [← hx1]
  change ((memLp_top_localPotential hΩ hJc).toLp (localPotential J Ω) :
    EuclideanSpace ℝ (Fin n) → ℝ) x • v x = localPotential J Ω x * v x
  rw [hx2, smul_eq_mul]

/-- Self-adjointness of the multiplication operator `nonlocalMultOp J Ω` on `L²(Ω)`. -/
theorem isSelfAdjoint_nonlocalMultOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    IsSelfAdjoint (nonlocalMultOp J Ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪nonlocalMultOp J Ω u, v⟫_ℝ = ⟪u, nonlocalMultOp J Ω v⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_nonlocalMultOp hΩ hJc u, coeFn_nonlocalMultOp hΩ hJc v] with x hxL hxR
  simp only [inner, RCLike.re_to_real, star_trivial, hxL, hxR]
  ring

/-- Self-adjointness of `nonlocalNeumannOp J Ω` on `L²(Ω)`. -/
theorem isSelfAdjoint_nonlocalNeumannOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (hJsymm : ∀ z, J (-z) = J z) :
    IsSelfAdjoint (nonlocalNeumannOp J Ω) :=
  (isSelfAdjoint_nonlocalKernelOp hΩ hJc hJsymm).sub (isSelfAdjoint_nonlocalMultOp hΩ hJc)

/-- Self-adjointness of `nonlocalDirichletOp J Ω` on `L²(Ω)`. -/
theorem isSelfAdjoint_nonlocalDirichletOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (hJsymm : ∀ z, J (-z) = J z) :
    IsSelfAdjoint (nonlocalDirichletOp J Ω) := by
  have hone : IsSelfAdjoint (1 : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun _ _ ↦ rfl
  exact (isSelfAdjoint_nonlocalKernelOp hΩ hJc hJsymm).sub hone

/-- Almost-everywhere evaluation of `nonlocalNeumannOp J Ω v`. -/
theorem coeFn_nonlocalNeumannOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    (nonlocalNeumannOp J Ω v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∫ y in Ω, J (x - y) * (v y - v x) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  filter_upwards [Lp.coeFn_sub (nonlocalKernelOp J Ω v) (nonlocalMultOp J Ω v),
    coeFn_nonlocalKernelOp hΩ hJc v, coeFn_nonlocalMultOp hΩ hJc v] with x hsub hK hM
  rw [nonlocalNeumannOp_apply, hsub, Pi.sub_apply, hK, hM, localPotential_def]
  have hv_int : Integrable (v : EuclideanSpace ℝ (Fin n) → ℝ) (volume.restrict Ω) :=
    (Lp.memLp v).integrable one_le_two
  have hint1 : Integrable (fun y ↦ J (x - y) * v y) (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      (hJc.comp (continuous_const.sub continuous_id)).continuousOn
    refine hv_int.bdd_mul (c := M)
      ((hJc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact hM y (subset_closure hy)
  have hint2 : Integrable (fun y ↦ J (x - y) * v x) (volume.restrict Ω) :=
    ((hJc.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure |>.mul_const _
  have hlin : (fun y ↦ J (x - y) * (v y - v x)) =
      fun y ↦ J (x - y) * v y - J (x - y) * v x := by
    ext y; ring
  rw [hlin, integral_sub hint1 hint2, integral_mul_const]

/-- Symmetrization identity for the bilinear form of `nonlocalNeumannOp J Ω`:
`⟪𝓛 u, v⟫ = -(1 / 2) * ∬_{Ω × Ω} J(x - y)(u(x) - u(y))(v(x) - v(y)) dx dy`. -/
theorem inner_nonlocalNeumannOp_eq_symm {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (hJsymm : ∀ z, J (-z) = J z) (u v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪nonlocalNeumannOp J Ω u, v⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.1 - u p.2) * (v p.1 - v p.2) := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hprod_eq : (volume.restrict Ω).prod (volume.restrict Ω) = volume.restrict (Ω ×ˢ Ω) :=
    Measure.prod_restrict Ω Ω
  obtain ⟨M, hM⟩ := (hΩ.isCompact_closure.prod hΩ.isCompact_closure).exists_bound_of_continuousOn
    (hJc.comp (continuous_fst.sub continuous_snd)).continuousOn
  have hu2 : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ u p.1) 2
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (Lp.memLp u).comp_fst (volume.restrict Ω)
  have hu2' : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ u p.2) 2
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (Lp.memLp u).comp_snd (volume.restrict Ω)
  have hv2 : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ v p.1) 2
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (Lp.memLp v).comp_fst (volume.restrict Ω)
  have hv2' : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ v p.2) 2
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (Lp.memLp v).comp_snd (volume.restrict Ω)
  have hJ_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ J (p.1 - p.2))
      ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (hJc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hJ_bdd : ∀ᵐ p ∂((volume.restrict Ω).prod (volume.restrict Ω)), ‖J (p.1 - p.2)‖ ≤ M := by
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod hΩ.measurableSet)] with p hp
    exact hM p ⟨subset_closure hp.1, subset_closure hp.2⟩
  have hint_fn (f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : MemLp f 2 ((volume.restrict Ω).prod (volume.restrict Ω)))
      (hg : MemLp g 2 ((volume.restrict Ω).prod (volume.restrict Ω))) :
      Integrable (fun p ↦ J (p.1 - p.2) * (f p * g p))
        ((volume.restrict Ω).prod (volume.restrict Ω)) :=
    (hf.integrable_mul hg).bdd_mul (c := M) hJ_meas hJ_bdd
  have hI1 : ⟪nonlocalNeumannOp J Ω u, v⟫_ℝ =
      ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.2 - u p.1) * v p.1 := by
    rw [L2.inner_def, ← hprod_eq, integral_prod]
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_nonlocalNeumannOp hΩ hJc u] with x hx
      simp only [inner, RCLike.re_to_real, star_trivial, hx]
      rw [mul_comm (v x), ← integral_mul_const]
    · have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          J (p.1 - p.2) * (u p.2 - u p.1) * v p.1) =
        fun p ↦ J (p.1 - p.2) * (u p.2 * v p.1) - J (p.1 - p.2) * (u p.1 * v p.1) := by
        ext p; ring
      rw [heq]
      exact (hint_fn _ _ hu2' hv2).sub (hint_fn _ _ hu2 hv2)
  have hI2 : ⟪nonlocalNeumannOp J Ω u, v⟫_ℝ =
      ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.1 - u p.2) * v p.2 := by
    rw [hI1, ← hprod_eq, ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hsym : J (p.2 - p.1) = J (p.1 - p.2) := by
      simpa [neg_sub] using hJsymm (p.1 - p.2)
    simp [hsym]
  have hsum := congrArg₂ (· + ·) hI1 hI2
  have hlin : (∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.2 - u p.1) * v p.1) +
      (∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.1 - u p.2) * v p.2) =
      -∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (u p.1 - u p.2) * (v p.1 - v p.2) := by
    rw [← hprod_eq, ← integral_add, ← integral_neg]
    · refine integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    · have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          J (p.1 - p.2) * (u p.2 - u p.1) * v p.1) =
        fun p ↦ J (p.1 - p.2) * (u p.2 * v p.1) - J (p.1 - p.2) * (u p.1 * v p.1) := by
        ext p; ring
      rw [heq]; exact (hint_fn _ _ hu2' hv2).sub (hint_fn _ _ hu2 hv2)
    · have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          J (p.1 - p.2) * (u p.1 - u p.2) * v p.2) =
        fun p ↦ J (p.1 - p.2) * (u p.1 * v p.2) - J (p.1 - p.2) * (u p.2 * v p.2) := by
        ext p; ring
      rw [heq]; exact (hint_fn _ _ hu2 hv2').sub (hint_fn _ _ hu2' hv2')
  linarith

/-- Quadratic form identity `⟪𝓛 v, v⟫ = -(1 / 2) * ∬_{Ω × Ω} J(x - y)(v(x) - v(y))² dx dy`. -/
theorem inner_nonlocalNeumannOp_self {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J)
    (hJsymm : ∀ z, J (-z) = J z) (v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ =
      -(1 / 2 : ℝ) * ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 := by
  rw [inner_nonlocalNeumannOp_eq_symm hΩ hJc hJsymm v v]
  congr 1
  refine setIntegral_congr_fun (hΩ.measurableSet.prod hΩ.measurableSet) fun p _ ↦ by ring

/-- Negative semi-definiteness `⟪𝓛 v, v⟫ ≤ 0` of `nonlocalNeumannOp J Ω`. -/
theorem inner_nonlocalNeumannOp_self_nonpos {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ ≤ 0 := by
  rw [inner_nonlocalNeumannOp_self hΩ hJ.continuous hJ.symm v]
  have hnonneg : 0 ≤ ∫ p in Ω ×ˢ Ω, J (p.1 - p.2) * (v p.1 - v p.2) ^ 2 :=
    setIntegral_nonneg (hΩ.measurableSet.prod hΩ.measurableSet) fun p _ ↦
      mul_nonneg (hJ.nonneg _) (sq_nonneg _)
  linarith

/-- The normalized constant eigenfunction `v₀(x) = |Ω|⁻¹ᐟ²` (Remark 2.1). -/
def trivialEigenfunction {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Lp ℝ 2 (volume.restrict Ω) := by
  classical
  exact if hΩ : IsBoundedOpenDomain Ω then
    have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
    (memLp_const ((volume.real Ω) ^ (-(1 : ℝ) / 2))).toLp
      (fun _ ↦ (volume.real Ω) ^ (-(1 : ℝ) / 2))
  else
    0

/-- Almost-everywhere constancy of `trivialEigenfunction Ω`. -/
theorem coeFn_trivialEigenfunction {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) :
    (trivialEigenfunction Ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun _ ↦ (volume.real Ω) ^ (-(1 : ℝ) / 2) := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have heq : trivialEigenfunction Ω =
      (memLp_const ((volume.real Ω) ^ (-(1 : ℝ) / 2))).toLp
        (fun _ ↦ (volume.real Ω) ^ (-(1 : ℝ) / 2)) :=
    dite_eq_left hΩ
  rw [heq]
  exact (memLp_const _).coeFn_toLp

/-- Unit `L²(Ω)` norm of `trivialEigenfunction Ω` (Remark 2.1). -/
theorem norm_trivialEigenfunction {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) :
    ‖trivialEigenfunction Ω‖ = 1 := by
  have : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure
  have hvol : 0 < volume.real Ω := hΩ.volume_real_pos
  have hsq : ‖trivialEigenfunction Ω‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ x, ⟪trivialEigenfunction Ω x, trivialEigenfunction Ω x⟫_ℝ
        ∂(volume.restrict Ω) =
        ∫ _ : EuclideanSpace ℝ (Fin n), ((volume.real Ω) ^ (-(1 : ℝ) / 2)) ^ 2
        ∂(volume.restrict Ω) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_trivialEigenfunction hΩ] with x hx
      simp [inner, hx, sq]
    rw [hcongr, integral_const, smul_eq_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hvol.le]
    norm_num
    simp only [Measure.real, Real.rpow_neg_one]
    exact mul_inv_cancel₀ hvol.ne'
  nlinarith [norm_nonneg (trivialEigenfunction Ω)]

theorem trivialEigenfunction_ne_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) :
    trivialEigenfunction Ω ≠ 0 := by
  intro h0
  have h1 := norm_trivialEigenfunction hΩ
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- Remark 2.1: `𝓛 v₀ = 0`, so `(0, |Ω|⁻¹ᐟ²)` solves the non-local Neumann eigenvalue problem. -/
theorem nonlocalNeumannOp_trivialEigenfunction {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    nonlocalNeumannOp J Ω (trivialEigenfunction Ω) = 0 := by
  ext
  filter_upwards [coeFn_nonlocalNeumannOp hΩ hJc (trivialEigenfunction Ω),
    coeFn_trivialEigenfunction hΩ, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx1 hx2 hx0
  rw [hx1, hx0, Pi.zero_apply]
  have hzero : ∫ y in Ω, J (x - y) * (trivialEigenfunction Ω y - trivialEigenfunction Ω x) =
      ∫ _ in Ω, (0 : ℝ) := by
    refine setIntegral_congr_ae hΩ.measurableSet ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 (coeFn_trivialEigenfunction hΩ)] with
      y hy hyΩ
    rw [hx2, hy hyΩ, sub_self, mul_zero]
  rw [hzero, integral_zero]

end Operators

/-! ### Eigenvalue problem, admissible Rayleigh sets, and domain sufficiency assumptions -/

section EigenvalueProblem

/-- Non-local Neumann eigenvalue equation `𝓛 v = β • v` with `v ≠ 0`
(`\eqref{eq:nonlocal_eigenvalue_problem}`). -/
@[expose] def IsNonlocalEigenpair {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) (v : Lp ℝ 2 (volume.restrict Ω)) : Prop :=
  nonlocalNeumannOp J Ω v = β • v ∧ v ≠ 0

/-- Definitional unfolding of `IsNonlocalEigenpair`. -/
theorem isNonlocalEigenpair_def {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (β : ℝ) (v : Lp ℝ 2 (volume.restrict Ω)) :
    IsNonlocalEigenpair J Ω β v = (nonlocalNeumannOp J Ω v = β • v ∧ v ≠ 0) :=
  rfl

/-- Remark 2.1: `(0, trivialEigenfunction Ω)` is an eigenpair of `nonlocalNeumannOp J Ω`. -/
theorem trivialEigenpair_isNonlocalEigenpair {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJc : Continuous J) :
    IsNonlocalEigenpair J Ω 0 (trivialEigenfunction Ω) :=
  ⟨by rw [nonlocalNeumannOp_trivialEigenfunction hΩ hJc, zero_smul],
   trivialEigenfunction_ne_zero hΩ⟩

/-- First admissible set `A₁ = {v ∈ L²(Ω) : ‖v‖ = 1 ∧ ∫ x in Ω, v x = 0}`
(`\eqref{eq:A_set_Def}`). -/
@[expose] def admissibleFirstSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {v | ‖v‖ = 1 ∧ ∫ x in Ω, v x = 0}

@[simp]
theorem mem_admissibleFirstSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : Lp ℝ 2 (volume.restrict Ω)} :
    v ∈ admissibleFirstSet Ω ↔ ‖v‖ = 1 ∧ ∫ x in Ω, v x = 0 :=
  Iff.rfl

/-- Orthogonality to `trivialEigenfunction Ω` is equivalent to zero integral on `Ω`. -/
theorem inner_trivialEigenfunction_eq_zero_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (v : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪v, trivialEigenfunction Ω⟫_ℝ = 0 ↔ ∫ x in Ω, v x = 0 := by
  have hvol : (volume.real Ω) ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hΩ.volume_real_pos _).ne'
  rw [L2.inner_def]
  have heq : ∫ x, ⟪v x, trivialEigenfunction Ω x⟫_ℝ ∂(volume.restrict Ω) =
      (volume.real Ω) ^ (-(1 : ℝ) / 2) * ∫ x in Ω, v x := by
    have hcongr : ∫ x, ⟪v x, trivialEigenfunction Ω x⟫_ℝ ∂(volume.restrict Ω) =
        ∫ x in Ω, v x * (volume.real Ω) ^ (-(1 : ℝ) / 2) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_trivialEigenfunction hΩ] with x hx
      simp [inner, hx, mul_comm]
    rw [hcongr, integral_mul_const, mul_comm]
  rw [heq, mul_eq_zero]
  simp [hvol]

/-- Higher admissible set `A_k = {v ∈ L²(Ω) : ‖v‖ = 1 ∧ ∀ i, ⟪v, prev i⟫ = 0}` (`main.tex:802`). -/
@[expose] def admissibleOrthoSet {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) {k : ℕ}
    (prev : Fin k → Lp ℝ 2 (volume.restrict Ω)) :
    Set (Lp ℝ 2 (volume.restrict Ω)) :=
  {v | ‖v‖ = 1 ∧ ∀ i, ⟪v, prev i⟫_ℝ = 0}

@[simp]
theorem mem_admissibleOrthoSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {prev : Fin k → Lp ℝ 2 (volume.restrict Ω)} {v : Lp ℝ 2 (volume.restrict Ω)} :
    v ∈ admissibleOrthoSet Ω prev ↔ ‖v‖ = 1 ∧ ∀ i, ⟪v, prev i⟫_ℝ = 0 :=
  Iff.rfl

/-- Variational Rayleigh supremum `β₁ = sup_{v ∈ A₁} ⟪𝓛 v, v⟫` (`\eqref{eq:beta1_def}`). -/
@[expose] def principalRayleighSup {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (Set.range fun v : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ)

/-- Variational Rayleigh supremum `β_{k+1} = sup_{v ∈ A_{k+1}} ⟪𝓛 v, v⟫`
(`\eqref{eq:next_beta_inequality}`). -/
@[expose] def orthoRayleighSup {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {k : ℕ}
    (prev : Fin k → Lp ℝ 2 (volume.restrict Ω)) : ℝ :=
  sSup (Set.range fun v : admissibleOrthoSet Ω prev ↦ ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ)

theorem bddAbove_rayleigh_first {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J) :
    BddAbove (Set.range fun v : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact inner_nonlocalNeumannOp_self_nonpos hΩ hJ v.1⟩

theorem bddAbove_rayleigh_ortho {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {k : ℕ} (prev : Fin k → Lp ℝ 2 (volume.restrict Ω)) :
    BddAbove (Set.range fun v : admissibleOrthoSet Ω prev ↦
      ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact inner_nonlocalNeumannOp_self_nonpos hΩ hJ v.1⟩

theorem inner_le_principalRayleighSup {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv : v ∈ admissibleFirstSet Ω) :
    ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ ≤ principalRayleighSup J Ω :=
  le_csSup (bddAbove_rayleigh_first hΩ hJ) ⟨⟨v, hv⟩, rfl⟩

theorem inner_le_orthoRayleighSup {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {k : ℕ} {prev : Fin k → Lp ℝ 2 (volume.restrict Ω)}
    {v : Lp ℝ 2 (volume.restrict Ω)} (hv : v ∈ admissibleOrthoSet Ω prev) :
    ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ ≤ orthoRayleighSup J Ω prev :=
  le_csSup (bddAbove_rayleigh_ortho hΩ hJ prev) ⟨⟨v, hv⟩, rfl⟩

/-- Assumption 1.2 (`asm:DomainProperties_1`, `\eqref{eq:sufficient_cond}`): `Ω` splits into two
disjoint equal-measure subsets `Ω₁, Ω₂` whose cross-dispersal mass is strictly smaller than the
minimum retained mass. -/
@[expose] def DomainProperties1 {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsBoundedOpenDomain Ω ∧
    ∃ Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet Ω₁ ∧ MeasurableSet Ω₂ ∧
      Disjoint Ω₁ Ω₂ ∧ Ω₁ ∪ Ω₂ = Ω ∧ volume Ω₁ = volume Ω₂ ∧
      (4 / volume.real Ω) * ∫ p in Ω₁ ×ˢ Ω₂, J (p.1 - p.2) < minLocalPotential J Ω

/-- Central maximal coordinate moment of inertia
`I_max = max_{1 ≤ i ≤ n} ∫_{Ω₀} (xᵢ - (x̄₀)ᵢ)² dx` around the barycenter `x̄₀` of a normalized
reference domain `Ω₀ ⊆ ℝⁿ`. -/
@[expose] def maxMomentOfInertia {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  let xbar : EuclideanSpace ℝ (Fin n) := (volume.real Ω₀)⁻¹ • ∫ y in Ω₀, y
  sSup (Set.range fun i : Fin n ↦ ∫ x in Ω₀, (x i - xbar i) ^ 2)

/-- Definitional unfolding of `maxMomentOfInertia`. -/
theorem maxMomentOfInertia_def {n : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) :
    maxMomentOfInertia Ω₀ =
      let xbar : EuclideanSpace ℝ (Fin n) := (volume.real Ω₀)⁻¹ • ∫ y in Ω₀, y
      sSup (Set.range fun i : Fin n ↦ ∫ x in Ω₀, (x i - xbar i) ^ 2) :=
  rfl

/-- Assumption 1.3 (`asm:DomainProperties_2`, `\eqref{eq:variance_condition}`): large-domain
variance condition for the first non-trivial eigenvalue on `Ω₀ = |Ω|⁻¹/ⁿ Ω`, using the central
maximal moment of inertia around the barycenter of `Ω₀`. -/
@[expose] def DomainProperties2 {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsBoundedOpenDomain Ω ∧ 1 ≤ n ∧
    let Ω₀ := ((volume.real Ω) ^ (-(1 : ℝ) / (n : ℝ))) • Ω
    (1 / (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ))) *
      (secondMoment J / (2 * maxMomentOfInertia Ω₀)) < minLocalPotential J Ω

/-- Geometric Lipschitz-to-`L²` constant `C > 0` on a reference domain `Ω₀ ⊆ ℝⁿ` at mode `k`:
there exists a `(k + 1)`-dimensional subspace `W₀` of continuous functions on `Ω₀` whose
`L²(Ω₀)`-normalized members `u` satisfy `(u x - u y)² ≤ 2 * C * ‖x - y‖²` for all `x, y ∈ Ω₀`
(`main.tex:212-216`, `538-542`). -/
@[expose] def IsGeometricLipConst {n : ℕ} (k : ℕ) (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (C : ℝ) : Prop :=
  0 < C ∧ ∃ W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ),
    Module.finrank ℝ W₀ = k + 1 ∧
    (∀ u ∈ W₀, (∀ x ∈ Ω₀, u x = 0) → u = 0) ∧
    (∀ u ∈ W₀, ContinuousOn u (closure Ω₀)) ∧
    ∀ u ∈ W₀, (∫ x in Ω₀, (u x) ^ 2) = 1 →
      ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (u x - u y) ^ 2 ≤ 2 * C * ‖x - y‖ ^ 2

/-- Assumption 1.4 (`asm:DomainProperties_3`): large-domain variance condition for the `k`-th
spectral gap (`k ≥ 1`) with geometric constant `C(k, n, Ω₀)` on `Ω₀ = |Ω|⁻¹/ⁿ Ω`. -/
@[expose] def DomainProperties3 {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  IsBoundedOpenDomain Ω ∧ 1 ≤ n ∧ 1 ≤ k ∧
    let Ω₀ := ((volume.real Ω) ^ (-(1 : ℝ) / (n : ℝ))) • Ω
    ∃ C : ℝ, IsGeometricLipConst k Ω₀ C ∧
      C * (secondMoment J / (volume.real Ω) ^ ((2 : ℝ) / (n : ℝ))) < minLocalPotential J Ω

end EigenvalueProblem

end Papers.arxiv_2605_25154
