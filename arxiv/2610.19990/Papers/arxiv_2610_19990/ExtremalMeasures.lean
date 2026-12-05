module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Jenkinson and Mark Pollicott, "An elementary proof of Brémont's theorem on the convergence
of equilibrium measures at temperature zero", arXiv:2610.19990v1 (source cold12.tex, submitted
2026-10-14, updated 2026-10-15), https://arxiv.org/abs/2610.19990v1. Original paper copyright (c)
2026 Oliver Jenkinson and Mark Pollicott, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_19990/README.md. -/

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import PaperLib.Dynamics.ThermodynamicFormalism.ConvexPressureApprox.Basic

/-!
# Maximizing, Extremal, and Equilibrium Measures on One-Sided Shifts of Finite Type

Shift-invariant Borel probability measures on `Dynamics.OneSidedMarkovSpace T`, weak-$*$
continuity of continuous-observable integration, weak-$*$ upper semicontinuity and finite-alphabet
entropy bound for Kolmogorov–Sinai metric entropy, existence and weak-$*$ compactness/convexity of
$f$-maximizing and $f$-extremal measures, and the zero-temperature accumulation-point theorem for
families of equilibrium measures $m_{tf}$ as $t \to \infty$.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2610_19990`:

* Definitions & API: `ergodicMaxAverage`, `maximizingShiftMeasures`,
  `maxMaximizingEntropy`, `IsExtremalMeasure`, `IsEquilibriumMeasure`,
  `sftEquilibriumMeasure`, `isEquilibriumMeasure_sftEquilibriumMeasure`,
  `eq_sftEquilibriumMeasure_of_isEquilibriumMeasure`.
* Invariant measures, entropy upper semicontinuity, and attainment:
  `isCompact_invariantShiftMeasures`, `nonempty_invariantShiftMeasures`,
  `continuous_integral_oneSidedMarkov`, `isClopen_oneSidedAtomSet`,
  `isClopen_mem_dynamicalRefinement_atomPartition`,
  `upperSemicontinuousOn_ksEntropy_oneSidedMarkovShift`,
  `ksEntropy_oneSidedMarkovShift_le_log_card`,
  `bddAbove_integral_invariantShiftMeasures`, `integral_le_ergodicMaxAverage`,
  `bddAbove_ksEntropy_maximizingShiftMeasures`,
  `ksEntropy_le_maxMaximizingEntropy`, `isCompact_maximizingShiftMeasures`,
  `nonempty_maximizingShiftMeasures`, `convex_toMeasure_maximizingShiftMeasures`,
  `exists_isExtremalMeasure`.
* Zero-temperature accumulation-point lemma:
  `antitone_pressure_sub_mul_ergodicMaxAverage`,
  `tendsto_pressure_sub_mul_ergodicMaxAverage`,
  `isExtremalMeasure_of_mapClusterPt`,
  `antitone_pressure_sub_mul_ergodicMaxAverage_of_isLocallyConstant`,
  `tendsto_pressure_sub_mul_ergodicMaxAverage_of_isLocallyConstant`,
  `isExtremalMeasure_of_mapClusterPt_of_isLocallyConstant`.

## Source correspondence

Corresponds to `cold12.tex` (arXiv:2610.19990v1):
* Preliminaries (lines 174–196): `ergodicMaxAverage` ($\beta(f)$),
  `maximizingShiftMeasures` ($\mathcal{M}_{\max}(f)$),
  `maxMaximizingEntropy` ($h_{\max}(f)$), `IsExtremalMeasure`,
  `IsEquilibriumMeasure`, `isCompact_invariantShiftMeasures`,
  `upperSemicontinuousOn_ksEntropy_oneSidedMarkovShift`,
  `isCompact_maximizingShiftMeasures`, `nonempty_maximizingShiftMeasures`,
  `convex_toMeasure_maximizingShiftMeasures`, `exists_isExtremalMeasure`.
* `\label{lem:extremal}` (lines 197–202):
  `antitone_pressure_sub_mul_ergodicMaxAverage`,
  `tendsto_pressure_sub_mul_ergodicMaxAverage`,
  `isExtremalMeasure_of_mapClusterPt` and their locally constant primitive
  specializations `*_of_isLocallyConstant`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal
open Dynamics

namespace Papers.arxiv_2610_19990

/-! ### 1. Definitions and Basic API -/

section Definitions

section Measurable
variable {ι : Type*} [MeasurableSpace ι]

/-- Maximum ergodic average `\beta(f) = \sup_{m \in \mathcal{M}} \int f \, dm` over
`oneSidedMarkovShift T`-invariant Borel probability measures on `OneSidedMarkovSpace T`. -/
noncomputable def ergodicMaxAverage (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sSup ((fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦ ∫ x, f x ∂(m : Measure _)) ''
    invariantProbMeasures (oneSidedMarkovShift T))
lemma ergodicMaxAverage_def (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ) :
    ergodicMaxAverage T f =
      sSup ((fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦ ∫ x, f x ∂(m : Measure _)) ''
        invariantProbMeasures (oneSidedMarkovShift T)) := rfl

/-- Set `\mathcal{M}_{\max}(f)` of `oneSidedMarkovShift T`-invariant Borel probability measures
attaining `ergodicMaxAverage T f`. -/
def maximizingShiftMeasures (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ) :
    Set (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
  {m ∈ invariantProbMeasures (oneSidedMarkovShift T) |
    ∫ x, f x ∂(m : Measure _) = ergodicMaxAverage T f}
lemma maximizingShiftMeasures_def (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ) :
    maximizingShiftMeasures T f =
      {m ∈ invariantProbMeasures (oneSidedMarkovShift T) |
        ∫ x, f x ∂(m : Measure _) = ergodicMaxAverage T f} := rfl
@[simp, grind =] lemma mem_maximizingShiftMeasures_iff {T : ι → ι → Prop}
    {f : OneSidedMarkovSpace T → ℝ} {m : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    m ∈ maximizingShiftMeasures T f ↔
      m ∈ invariantProbMeasures (oneSidedMarkovShift T) ∧
        ∫ x, f x ∂(m : Measure _) = ergodicMaxAverage T f := Iff.rfl

/-- Maximum Kolmogorov–Sinai entropy `h_{\max}(f)` among `f`-maximizing invariant Borel probability
measures on `OneSidedMarkovSpace T`. -/
noncomputable def maxMaximizingEntropy (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sSup ((fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal) ''
      maximizingShiftMeasures T f)
lemma maxMaximizingEntropy_def (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ) :
    maxMaximizingEntropy T f =
      sSup ((fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal) ''
          maximizingShiftMeasures T f) := rfl

/-- Predicate characterizing an `f`-extremal measure: an `f`-maximizing invariant Borel probability
measure attaining `maxMaximizingEntropy T f`. -/
def IsExtremalMeasure (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ)
    (m : ProbabilityMeasure (OneSidedMarkovSpace T)) : Prop :=
  m ∈ maximizingShiftMeasures T f ∧
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal =
      maxMaximizingEntropy T f
lemma isExtremalMeasure_def (T : ι → ι → Prop) (f : OneSidedMarkovSpace T → ℝ)
    (m : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    IsExtremalMeasure T f m = (m ∈ maximizingShiftMeasures T f ∧
      (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal =
        maxMaximizingEntropy T f) := rfl
@[simp, grind =] lemma isExtremalMeasure_iff {T : ι → ι → Prop} {f : OneSidedMarkovSpace T → ℝ}
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    IsExtremalMeasure T f m ↔ m ∈ maximizingShiftMeasures T f ∧
      (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal =
        maxMaximizingEntropy T f := Iff.rfl
end Measurable

section EquilibriumDef
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- Predicate asserting that `m` is an equilibrium Borel probability measure for `φ` on
`OneSidedMarkovSpace T`, i.e., `m` is shift-invariant and its free energy attains
`sftTopologicalPressure T φ`. -/
def IsEquilibriumMeasure (T : ι → ι → Prop) (φ : OneSidedMarkovSpace T → ℝ)
    (m : ProbabilityMeasure (OneSidedMarkovSpace T)) : Prop :=
  m ∈ invariantProbMeasures (oneSidedMarkovShift T) ∧
    measureFreeEnergy (oneSidedMarkovShift T) φ (m : Measure _) = sftTopologicalPressure T φ
lemma isEquilibriumMeasure_def (T : ι → ι → Prop) (φ : OneSidedMarkovSpace T → ℝ)
    (m : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    IsEquilibriumMeasure T φ m = (m ∈ invariantProbMeasures (oneSidedMarkovShift T) ∧
      measureFreeEnergy (oneSidedMarkovShift T) φ (m : Measure _) =
        sftTopologicalPressure T φ) := rfl
@[simp, grind =] lemma isEquilibriumMeasure_iff {T : ι → ι → Prop}
    {φ : OneSidedMarkovSpace T → ℝ} {m : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    IsEquilibriumMeasure T φ m ↔ m ∈ invariantProbMeasures (oneSidedMarkovShift T) ∧
      measureFreeEnergy (oneSidedMarkovShift T) φ (m : Measure _) =
        sftTopologicalPressure T φ := Iff.rfl
end EquilibriumDef

section UniqueEquilibriumChoice
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Canonical unique equilibrium Borel probability measure on a primitive one-sided shift of
finite type for a `ρ`-Hölder potential (`0 < ρ < 1`), extracted from
`existsUnique_oneSided_equilibrium`. -/
noncomputable def sftEquilibriumMeasure {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    ProbabilityMeasure (OneSidedMarkovSpace T) :=
  ⟨(existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose,
    (existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose_spec.1⟩
lemma sftEquilibriumMeasure_def {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    sftEquilibriumMeasure hprim hρ0 hρ1 hψ =
      ⟨(existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose,
        (existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose_spec.1⟩ := rfl

/-- `sftEquilibriumMeasure` satisfies `IsEquilibriumMeasure`. -/
theorem isEquilibriumMeasure_sftEquilibriumMeasure {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) :
    IsEquilibriumMeasure T ψ (sftEquilibriumMeasure hprim hρ0 hρ1 hψ) := by
  have hspec := (existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose_spec
  rw [isEquilibriumMeasure_iff, mem_invariantProbMeasures_iff]
  exact ⟨hspec.2.1, hspec.2.2⟩

/-- Uniqueness of equilibrium probability measures on a primitive shift of finite type. -/
theorem eq_sftEquilibriumMeasure_of_isEquilibriumMeasure {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)} (hm : IsEquilibriumMeasure T ψ m) :
    m = sftEquilibriumMeasure hprim hρ0 hρ1 hψ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  have huniq := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ
  exact huniq.unique ⟨inferInstance, hm.1, hm.2⟩
    ⟨(existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose_spec.1,
      (existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hψ).exists.choose_spec.2⟩
end UniqueEquilibriumChoice

end Definitions

/-! ### 2. Invariant Measures, Weak-* Continuity, and Entropy Upper Semicontinuity -/

section EntropyAndAttainment

section ClopenAtoms
variable {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι]

/-- Every zero-coordinate atom set `oneSidedAtomSet T a` is clopen in `OneSidedMarkovSpace T`. -/
theorem isClopen_oneSidedAtomSet (T : ι → ι → Prop) (a : ι) :
    IsClopen (oneSidedAtomSet T a) := by
  rw [oneSidedAtomSet_def]
  exact (isClopen_discrete {a}).preimage ((continuous_apply 0).comp continuous_subtype_val)

private lemma isClopen_preimage_finpartition {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Finpartition (Set.univ : Set Y)} (hP : ∀ A ∈ P.parts, IsClopen A)
    {f : X → Y} (hf : Continuous f) {B : Set X} (hB : B ∈ (P.preimage f).parts) :
    IsClopen B := by
  obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
  exact (hP A hA).preimage hf

private lemma isClopen_inf_finpartition {X : Type*} [TopologicalSpace X]
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, IsClopen A)
    (hQ : ∀ B ∈ Q.parts, IsClopen B) {C : Set X} (hC : C ∈ (P ⊓ Q).parts) :
    IsClopen C := by
  classical
  rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hC
  obtain ⟨_, ab, hab, rfl⟩ := hC
  rw [Finset.mem_product] at hab
  exact (hP ab.1 hab.1).inter (hQ ab.2 hab.2)

/-- Every part of the `n`-step dynamical refinement of `oneSidedAtomPartition T` is clopen in
`OneSidedMarkovSpace T`. -/
theorem isClopen_mem_dynamicalRefinement_atomPartition [Finite ι] (T : ι → ι → Prop) (n : ℕ)
    {B : Set (OneSidedMarkovSpace T)}
    (hB : B ∈ ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n).parts) :
    IsClopen B := by
  induction n generalizing B with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero] at hB
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)) ▸ isClopen_univ
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ] at hB
    refine isClopen_inf_finpartition (fun A hA ↦ ?_)
      (fun C hC ↦ isClopen_preimage_finpartition (fun _ hD ↦ ih hD)
        (continuous_oneSidedMarkovShift T) hC) hB
    rw [oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts] at hA
    obtain ⟨x, rfl⟩ := hA
    exact isClopen_oneSidedAtomSet T (x.1 0)
end ClopenAtoms

section FiniteAlphabet
variable {ι : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Weak-$*$ compactness of the set of shift-invariant Borel probability measures on
`OneSidedMarkovSpace T`. -/
theorem isCompact_invariantShiftMeasures (T : ι → ι → Prop) :
    IsCompact (invariantProbMeasures (oneSidedMarkovShift T)) :=
  isCompact_invariantProbMeasures (continuous_oneSidedMarkovShift T)

/-- Nonemptiness of the set of shift-invariant Borel probability measures when
`OneSidedMarkovSpace T` is nonempty. -/
theorem nonempty_invariantShiftMeasures (T : ι → ι → Prop) [Nonempty (OneSidedMarkovSpace T)] :
    (invariantProbMeasures (oneSidedMarkovShift T)).Nonempty :=
  nonempty_invariantProbMeasures (continuous_oneSidedMarkovShift T)

/-- Weak-$*$ continuity of `m ↦ ∫ x, f x ∂(m : Measure _)` for any continuous observable `f` on
`OneSidedMarkovSpace T`. -/
theorem continuous_integral_oneSidedMarkov (T : ι → ι → Prop) {f : OneSidedMarkovSpace T → ℝ}
    (hf : Continuous f) :
    Continuous (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦ ∫ x, f x ∂(m : Measure _)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (ContinuousMap.equivBoundedOfCompact (OneSidedMarkovSpace T) ℝ ⟨f, hf⟩)

private lemma continuous_indicator_of_isClopen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClopen s) : Continuous (s.indicator (fun _ : X ↦ (1 : ℝ))) := by
  classical
  rw [show s.indicator (fun _ : X ↦ (1 : ℝ)) = fun x ↦ if x ∈ s then (1 : ℝ) else 0 from
    funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]]
  refine continuous_if (fun x hx ↦ ?_) continuousOn_const continuousOn_const
  simp [hs.frontier_eq] at hx

private lemma continuous_measureReal_of_isClopen (T : ι → ι → Prop)
    {B : Set (OneSidedMarkovSpace T)} (hB : IsClopen B) :
    Continuous (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦ (m : Measure _).real B) := by
  have heq : (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦ (m : Measure _).real B) =
      fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        ∫ x, B.indicator (fun _ ↦ (1 : ℝ)) x ∂(m : Measure _) := by
    ext m
    rw [integral_indicator_const _ hB.isClosed.measurableSet, smul_eq_mul, mul_one]
  rw [heq]
  exact continuous_integral_oneSidedMarkov T (continuous_indicator_of_isClopen hB)

private lemma continuous_inv_mul_partitionEntropy_atomRefinement (T : ι → ι → Prop) (n : ℕ+) :
    Continuous (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
      ((n : ℕ) : ℝ)⁻¹ * MeasureTheory.partitionEntropy (m : Measure _)
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n)) := by
  have heq : (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
      ((n : ℕ) : ℝ)⁻¹ * MeasureTheory.partitionEntropy (m : Measure _)
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n)) =
      fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        ((n : ℕ) : ℝ)⁻¹ * ∑ B ∈ ((oneSidedAtomPartition T).dynamicalRefinement
          (oneSidedMarkovShift T) n).parts, Real.negMulLog ((m : Measure _).real B) := by
    ext m
    rw [MeasureTheory.partitionEntropy_def]
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun B hB ↦ Real.continuous_negMulLog.comp
    (continuous_measureReal_of_isClopen T (isClopen_mem_dynamicalRefinement_atomPartition T n hB)))

omit [TopologicalSpace ι] [DiscreteTopology ι] in
private lemma ksEntropy_toReal_eq_iInf_atomRefinement (T : ι → ι → Prop)
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : m ∈ invariantProbMeasures (oneSidedMarkovShift T)) :
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal =
      ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * MeasureTheory.partitionEntropy (m : Measure _)
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n) := by
  rw [kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical (mem_invariantProbMeasures_iff.mp hm),
    ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _),
    MeasureTheory.dynamicalPartitionEntropy_def]
  have himg : (fun n : ℕ ↦ MeasureTheory.partitionEntropy (m : Measure _)
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n) / (n : ℝ)) ''
        Set.Ici 1 =
      Set.range (fun n : ℕ+ ↦ ((n : ℕ) : ℝ)⁻¹ * MeasureTheory.partitionEntropy (m : Measure _)
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n)) := by
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
    refine ⟨fun ⟨n, hn, hr⟩ ↦ ⟨⟨n, hn⟩, by simpa [div_eq_inv_mul] using hr⟩,
      fun ⟨n, hr⟩ ↦ ⟨n, n.pos, by simpa [div_eq_inv_mul] using hr⟩⟩
  rw [himg, sInf_range]

/-- Weak-$*$ upper semicontinuity of Kolmogorov–Sinai metric entropy on the set of
`oneSidedMarkovShift T`-invariant Borel probability measures. -/
theorem upperSemicontinuousOn_ksEntropy_oneSidedMarkovShift (T : ι → ι → Prop) :
    UpperSemicontinuousOn
      (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal)
      (invariantProbMeasures (oneSidedMarkovShift T)) := by
  let G : ProbabilityMeasure (OneSidedMarkovSpace T) → ℝ := fun m ↦
    ⨅ n : ℕ+, ((n : ℕ) : ℝ)⁻¹ * MeasureTheory.partitionEntropy (m : Measure _)
      ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n)
  have hG_bdd : ∀ m : ProbabilityMeasure (OneSidedMarkovSpace T), BddBelow (Set.range fun n : ℕ+ ↦
      ((n : ℕ) : ℝ)⁻¹ * MeasureTheory.partitionEntropy (m : Measure _)
        ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n)) := by
    intro m
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (MeasureTheory.partitionEntropy_nonneg _)
  have hG_usc : UpperSemicontinuous G := upperSemicontinuous_ciInf hG_bdd fun n ↦
    (continuous_inv_mul_partitionEntropy_atomRefinement T n).upperSemicontinuous
  intro m hm
  exact UpperSemicontinuousWithinAt.congr_of_eventuallyEq (hG_usc.upperSemicontinuousOn _ m hm) hm
    (eventually_nhdsWithin_of_forall fun _ hν ↦ (ksEntropy_toReal_eq_iInf_atomRefinement T hν).symm)

/-- Upper bound for `∫ x, f x ∂(m : Measure _)` over `invariantProbMeasures` when `f` is
continuous. -/
theorem bddAbove_integral_invariantShiftMeasures (T : ι → ι → Prop)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f) :
    BddAbove ((fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦ ∫ x, f x ∂(m : Measure _)) ''
      invariantProbMeasures (oneSidedMarkovShift T)) :=
  (isCompact_invariantShiftMeasures T).bddAbove_image
    (continuous_integral_oneSidedMarkov T hf).continuousOn

/-- Any shift-invariant probability measure has integral bounded above by `ergodicMaxAverage T f`
for continuous `f`. -/
theorem integral_le_ergodicMaxAverage {T : ι → ι → Prop} {f : OneSidedMarkovSpace T → ℝ}
    (hf : Continuous f) {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : m ∈ invariantProbMeasures (oneSidedMarkovShift T)) :
    ∫ x, f x ∂(m : Measure _) ≤ ergodicMaxAverage T f :=
  le_csSup (bddAbove_integral_invariantShiftMeasures T hf) ⟨m, hm, rfl⟩

/-- Weak-$*$ compactness of the set `maximizingShiftMeasures T f` for continuous `f`. -/
theorem isCompact_maximizingShiftMeasures (T : ι → ι → Prop) {f : OneSidedMarkovSpace T → ℝ}
    (hf : Continuous f) : IsCompact (maximizingShiftMeasures T f) := by
  have heq : maximizingShiftMeasures T f = invariantProbMeasures (oneSidedMarkovShift T) ∩
      {m : ProbabilityMeasure (OneSidedMarkovSpace T) |
        ∫ x, f x ∂(m : Measure _) = ergodicMaxAverage T f} := by
    ext m; simp only [mem_maximizingShiftMeasures_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact (isCompact_invariantShiftMeasures T).inter_right
    (isClosed_eq (continuous_integral_oneSidedMarkov T hf) continuous_const)

/-- Nonemptiness of `maximizingShiftMeasures T f` for continuous `f` when
`OneSidedMarkovSpace T` is nonempty. -/
theorem nonempty_maximizingShiftMeasures (T : ι → ι → Prop) [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f) :
    (maximizingShiftMeasures T f).Nonempty := by
  obtain ⟨m₀, hm₀, hmax⟩ := (isCompact_invariantShiftMeasures T).exists_isMaxOn
    (nonempty_invariantShiftMeasures T) (continuous_integral_oneSidedMarkov T hf).continuousOn
  refine ⟨m₀, hm₀, le_antisymm (integral_le_ergodicMaxAverage hf hm₀) ?_⟩
  rw [ergodicMaxAverage_def]
  exact csSup_le ((nonempty_invariantShiftMeasures T).image _)
    fun _ ⟨m, hm, hr⟩ ↦ hr ▸ hmax hm

/-- `ℝ≥0`-convexity of the underlying measure image of `maximizingShiftMeasures T f` for
continuous `f`. -/
theorem convex_toMeasure_maximizingShiftMeasures (T : ι → ι → Prop)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure (OneSidedMarkovSpace T) →
      Measure (OneSidedMarkovSpace T)) '' maximizingShiftMeasures T f) := by
  rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ a b ha hb hab
  obtain ⟨ν, hν_inv, hν_eq⟩ := convex_toMeasure_image_invariantProbMeasures
    (oneSidedMarkovShift T) ⟨m₁, hm₁.1, rfl⟩ ⟨m₂, hm₂.1, rfl⟩ ha hb hab
  refine ⟨ν, ⟨hν_inv, ?_⟩, hν_eq⟩
  have h1 : Integrable f (a • (m₁ : Measure (OneSidedMarkovSpace T))) :=
    (hf.integrable_of_hasCompactSupport (.of_compactSpace f)).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f (b • (m₂ : Measure (OneSidedMarkovSpace T))) :=
    (hf.integrable_of_hasCompactSupport (.of_compactSpace f)).smul_measure ENNReal.coe_ne_top
  rw [hν_eq, integral_add_measure h1 h2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    hm₁.2, hm₂.2, ← add_mul]
  have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [habR, one_mul]
end FiniteAlphabet

section EntropyBoundsAndAttainment

section CardBound
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma oneSidedAtomPartition_card_le (T : ι → ι → Prop) :
    (oneSidedAtomPartition T).parts.card ≤ Fintype.card ι := by
  classical
  have hsub : (oneSidedAtomPartition T).parts ⊆
      Finset.univ.image (fun a : ι ↦ (fun x : OneSidedMarkovSpace T ↦ x.1 0) ⁻¹' {a}) := by
    intro A hA
    rw [oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts] at hA
    obtain ⟨x, rfl⟩ := hA
    exact Finset.mem_image.mpr ⟨x.1 0, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- Kolmogorov–Sinai entropy of any `oneSidedMarkovShift T`-invariant Borel probability measure is
bounded above by `Real.log (Fintype.card ι)`. -/
theorem ksEntropy_oneSidedMarkovShift_le_log_card {T : ι → ι → Prop}
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm : m ∈ invariantProbMeasures (oneSidedMarkovShift T)) :
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal ≤
      Real.log (Fintype.card ι) := by
  have hmp := mem_invariantProbMeasures_iff.mp hm
  rw [kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hmp,
    ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _)]
  have hpart_meas : ∀ A ∈ (oneSidedAtomPartition T).parts, MeasurableSet A := fun _ hA ↦
    measurableSet_of_mem_oneSidedAtomPartition T hA
  have huniv_ne : (Set.univ : Set (OneSidedMarkovSpace T)) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := (m : Measure _))).symm.trans
      (by rw [h, Set.bot_eq_empty, measure_empty]))
  have hcard_pos : (0 : ℝ) < ((oneSidedAtomPartition T).parts.card : ℝ) :=
    Nat.cast_pos.mpr ((oneSidedAtomPartition T).parts_nonempty huniv_ne).card_pos
  have hle_part := hmp.dynamicalPartitionEntropy_le_partitionEntropy hpart_meas
  have hle_log := MeasureTheory.partitionEntropy_le_log_card (μ := (m : Measure _)) hpart_meas
  have hlog_card : Real.log ((oneSidedAtomPartition T).parts.card : ℝ) ≤
      Real.log (Fintype.card ι : ℝ) :=
    Real.log_le_log hcard_pos (Nat.cast_le.mpr (oneSidedAtomPartition_card_le T))
  exact hle_part.trans (hle_log.trans hlog_card)
end CardBound

section EntropyBound
variable {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Upper boundedness of Kolmogorov–Sinai entropy on `maximizingShiftMeasures T f`. -/
theorem bddAbove_ksEntropy_maximizingShiftMeasures (T : ι → ι → Prop)
    (f : OneSidedMarkovSpace T → ℝ) :
    BddAbove ((fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
      (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal) ''
        maximizingShiftMeasures T f) := by
  have := Fintype.ofFinite ι
  exact ⟨Real.log (Fintype.card ι), fun _ ⟨_, hm, hr⟩ ↦
    hr ▸ ksEntropy_oneSidedMarkovShift_le_log_card hm.1⟩

/-- Any `f`-maximizing invariant probability measure has entropy at most `maxMaximizingEntropy T f`.
-/
theorem ksEntropy_le_maxMaximizingEntropy {T : ι → ι → Prop} {f : OneSidedMarkovSpace T → ℝ}
    {m : ProbabilityMeasure (OneSidedMarkovSpace T)} (hm : m ∈ maximizingShiftMeasures T f) :
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal ≤
      maxMaximizingEntropy T f :=
  le_csSup (bddAbove_ksEntropy_maximizingShiftMeasures T f) ⟨m, hm, rfl⟩
end EntropyBound

section ExtremalAttainment
variable {ι : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Existence of extremal measures**: for every continuous observable `f` on a nonempty
`OneSidedMarkovSpace T`, there exists an `f`-extremal invariant Borel probability measure. -/
theorem exists_isExtremalMeasure (T : ι → ι → Prop) [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f) :
    ∃ m : ProbabilityMeasure (OneSidedMarkovSpace T), IsExtremalMeasure T f m := by
  have husc : UpperSemicontinuousOn
      (fun m : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal)
      (maximizingShiftMeasures T f) :=
    (upperSemicontinuousOn_ksEntropy_oneSidedMarkovShift T).mono fun _ hm ↦ hm.1
  obtain ⟨m, hm, hmax⟩ := husc.exists_isMaxOn (nonempty_maximizingShiftMeasures T hf)
    (isCompact_maximizingShiftMeasures T hf)
  refine ⟨m, hm, le_antisymm (ksEntropy_le_maxMaximizingEntropy hm) ?_⟩
  rw [maxMaximizingEntropy_def]
  exact csSup_le ((nonempty_maximizingShiftMeasures T hf).image _)
    fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ hmax hν
end ExtremalAttainment

end EntropyBoundsAndAttainment

end EntropyAndAttainment

/-! ### 3. Zero-Temperature Accumulation-Point Lemma (`\label{lem:extremal}`) -/

section ExtremalAccumulation

section GeneralEquilibriumFamily

private lemma measureFreeEnergy_smul_eq {ι : Type*} [MeasurableSpace ι] {T : ι → ι → Prop}
    (t : ℝ) (f : OneSidedMarkovSpace T → ℝ) (m : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) =
      (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal +
        t * ∫ x, f x ∂(m : Measure _) := by
  rw [measureFreeEnergy_def, show (t • f : OneSidedMarkovSpace T → ℝ) = fun x ↦ t • f x from rfl,
    integral_smul, smul_eq_mul]

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : ι → ι → Prop}

/-- **Monotonicity of normalized pressure** (`\label{lem:extremal}`): for any continuous `f`,
`t ↦ P(t • f) - t * β(f)` is antitone on `ℝ` whenever each `t • f` admits an equilibrium
measure satisfying the variational upper bound. -/
theorem antitone_pressure_sub_mul_ergodicMaxAverage {f : OneSidedMarkovSpace T → ℝ}
    (hf : Continuous f) {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f)) :
    Antitone (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f) := by
  intro t₁ t₂ ht
  have heq2 := (hm_eq t₂).2
  have hinv2 := (hm_eq t₂).1
  have hle1 := hvar t₁ (m_eq t₂) hinv2
  rw [measureFreeEnergy_smul_eq] at heq2 hle1
  have hbeta := integral_le_ergodicMaxAverage hf hinv2
  nlinarith

private lemma maxMaximizingEntropy_le_pressure_sub_mul [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f)
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f)) (t : ℝ) :
    maxMaximizingEntropy T f ≤ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f := by
  obtain ⟨m_max, hm_max⟩ := exists_isExtremalMeasure T hf
  have hle := hvar t m_max hm_max.1.1
  rw [measureFreeEnergy_smul_eq, hm_max.1.2, hm_max.2] at hle
  linarith

private lemma tendsto_integral_equilibrium [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f)) :
    Tendsto (fun t : ℝ ↦ ∫ x, f x ∂(m_eq t : Measure _)) atTop
      (𝓝 (ergodicMaxAverage T f)) := by
  obtain ⟨m₀, hm₀⟩ := nonempty_maximizingShiftMeasures T hf
  have hlo : Tendsto (fun t : ℝ ↦ ergodicMaxAverage T f - Real.log (Fintype.card ι) / t)
      atTop (𝓝 (ergodicMaxAverage T f)) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := ergodicMaxAverage T f)).sub
      ((tendsto_const_nhds (x := Real.log (Fintype.card ι))).div_atTop
        (tendsto_id : Tendsto id atTop atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun t _ ↦ integral_le_ergodicMaxAverage hf (hm_eq t).1⟩)
  have ht0 : 0 < t := by linarith
  have hm₀_le := hvar t m₀ hm₀.1
  rw [measureFreeEnergy_smul_eq, hm₀.2] at hm₀_le
  have h0_le : 0 ≤ (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T)
      (m₀ : Measure _)).toReal := ENNReal.toReal_nonneg
  have heq_t := (hm_eq t).2
  rw [measureFreeEnergy_smul_eq] at heq_t
  have hlog_t := ksEntropy_oneSidedMarkovShift_le_log_card (hm_eq t).1
  have hdiv : (t * ergodicMaxAverage T f - Real.log (Fintype.card ι)) / t ≤
      ∫ x, f x ∂(m_eq t : Measure _) := (div_le_iff₀ ht0).mpr (by linarith)
  simpa [sub_div, mul_div_cancel_left₀ _ ht0.ne'] using hdiv

private lemma mem_maximizing_and_iInf_le_of_mapClusterPt [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f))
    {mStar : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hmStar : MapClusterPt mStar atTop m_eq) :
    mStar ∈ maximizingShiftMeasures T f ∧
      (⨅ t : ℝ, (sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f)) ≤
        (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T)
          (mStar : Measure _)).toReal := by
  have hmStar_inv : mStar ∈ invariantProbMeasures (oneSidedMarkovShift T) :=
    (isCompact_invariantShiftMeasures T).isClosed.mem_of_mapClusterPt hmStar
      (Eventually.of_forall fun t ↦ (hm_eq t).1)
  have hclus_int : MapClusterPt (∫ x, f x ∂(mStar : Measure _)) atTop
      (fun t ↦ ∫ x, f x ∂(m_eq t : Measure _)) :=
    hmStar.continuousAt_comp (continuous_integral_oneSidedMarkov T hf).continuousAt
  have hmStar_max : mStar ∈ maximizingShiftMeasures T f := ⟨hmStar_inv,
    eq_of_nhds_neBot (hclus_int.clusterPt.mono (tendsto_integral_equilibrium hf hm_eq hvar))⟩
  let g : ℝ → ℝ := fun t ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f
  let L : ℝ := ⨅ t : ℝ, g t
  have hbdd : BddBelow (Set.range g) := ⟨maxMaximizingEntropy T f, by
    rintro _ ⟨t, rfl⟩; exact maxMaximizingEntropy_le_pressure_sub_mul hf hvar t⟩
  have hg_tend : Tendsto g atTop (𝓝 L) :=
    tendsto_atTop_ciInf (antitone_pressure_sub_mul_ergodicMaxAverage hf hm_eq hvar) hbdd
  refine ⟨hmStar_max, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hnhds : ∀ᶠ (m : ProbabilityMeasure (OneSidedMarkovSpace T)) in
      𝓝[invariantProbMeasures (oneSidedMarkovShift T)] mStar,
      (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) (m : Measure _)).toReal <
        (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T)
          (mStar : Measure _)).toReal + ε / 2 :=
    upperSemicontinuousOn_ksEntropy_oneSidedMarkovShift T mStar hmStar_inv _
      (lt_add_of_pos_right _ (half_pos hε))
  rw [eventually_nhdsWithin_iff] at hnhds
  obtain ⟨t, ht_usc, ht0, hgt⟩ := ((hmStar.frequently hnhds).and_eventually
    ((eventually_ge_atTop (0 : ℝ)).and
      (hg_tend.eventually (lt_mem_nhds (sub_lt_self L (half_pos hε)))))).exists
  have hm_lt := ht_usc (hm_eq t).1
  have hgt_le : g t ≤
      (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T)
        (m_eq t : Measure _)).toReal := by
    have heq_t := (hm_eq t).2
    rw [measureFreeEnergy_smul_eq] at heq_t
    have hbeta := integral_le_ergodicMaxAverage hf (hm_eq t).1
    dsimp only [g]; nlinarith
  linarith

/-- **Zero-temperature pressure convergence** (`\label{lem:extremal}`): for any continuous `f`,
`P(t • f) - t * β(f)` decreases to `h_{\max}(f)` as `t → ∞`. -/
theorem tendsto_pressure_sub_mul_ergodicMaxAverage [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f)) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f)
      atTop (𝓝 (maxMaximizingEntropy T f)) := by
  let g : ℝ → ℝ := fun t ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f
  let L : ℝ := ⨅ t : ℝ, g t
  have hbdd : BddBelow (Set.range g) := ⟨maxMaximizingEntropy T f, by
    rintro _ ⟨t, rfl⟩; exact maxMaximizingEntropy_le_pressure_sub_mul hf hvar t⟩
  have hg_tend : Tendsto g atTop (𝓝 L) :=
    tendsto_atTop_ciInf (antitone_pressure_sub_mul_ergodicMaxAverage hf hm_eq hvar) hbdd
  obtain ⟨mStar, _, hmStar⟩ := (isCompact_invariantShiftMeasures T).exists_mapClusterPt
    (f := (atTop : Filter ℝ)) (u := m_eq)
    (tendsto_principal.mpr (Eventually.of_forall fun t ↦ (hm_eq t).1))
  obtain ⟨hmStar_max, hL_le⟩ := mem_maximizing_and_iInf_le_of_mapClusterPt hf hm_eq hvar hmStar
  have hL_eq : L = maxMaximizingEntropy T f := le_antisymm
    (hL_le.trans (ksEntropy_le_maxMaximizingEntropy hmStar_max))
    (le_ciInf fun t ↦ maxMaximizingEntropy_le_pressure_sub_mul hf hvar t)
  rwa [← hL_eq]

/-- **Zero-temperature accumulation points are extremal** (`\label{lem:extremal}`): every weak-$*$
cluster point `mStar` of `m_eq t` as `t → ∞` is an `f`-extremal measure. -/
theorem isExtremalMeasure_of_mapClusterPt [Nonempty (OneSidedMarkovSpace T)]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Continuous f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f))
    {mStar : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hmStar : MapClusterPt mStar atTop m_eq) :
    IsExtremalMeasure T f mStar := by
  obtain ⟨hmStar_max, hL_le⟩ := mem_maximizing_and_iInf_le_of_mapClusterPt hf hm_eq hvar hmStar
  have hmax_le_L : maxMaximizingEntropy T f ≤
      ⨅ t : ℝ, (sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f) :=
    le_ciInf fun t ↦ maxMaximizingEntropy_le_pressure_sub_mul hf hvar t
  exact ⟨hmStar_max, le_antisymm (ksEntropy_le_maxMaximizingEntropy hmStar_max)
    (hmax_le_L.trans hL_le)⟩
end GeneralEquilibriumFamily

section LocallyConstantPrimitive
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma var_bound_of_isLocallyConstant {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f) := fun t _ hm ↦
  measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) ((hf.smul t).isOneSidedHolder (by norm_num))
    (mem_invariantProbMeasures_iff.mp hm)

/-- **Monotonicity of normalized pressure for locally constant potentials**
(`\label{lem:extremal}`): on a primitive one-sided shift of finite type, `t ↦ P(t • f) - t * β(f)`
is antitone for every locally constant potential `f`. -/
theorem antitone_pressure_sub_mul_ergodicMaxAverage_of_isLocallyConstant {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    Antitone (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f) :=
  antitone_pressure_sub_mul_ergodicMaxAverage hf.continuous
    (m_eq := fun t ↦ sftEquilibriumMeasure hprim (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ((hf.smul t).isOneSidedHolder (by norm_num)))
    (fun t ↦ isEquilibriumMeasure_sftEquilibriumMeasure hprim (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ((hf.smul t).isOneSidedHolder (by norm_num)))
    (var_bound_of_isLocallyConstant hprim hf)

/-- **Zero-temperature pressure convergence for locally constant potentials**
(`\label{lem:extremal}`): on a primitive one-sided shift of finite type,
`P(t • f) - t * β(f) → h_{\max}(f)` as `t → ∞` for every locally constant potential `f`. -/
theorem tendsto_pressure_sub_mul_ergodicMaxAverage_of_isLocallyConstant {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f)
      atTop (𝓝 (maxMaximizingEntropy T f)) := by
  have : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact tendsto_pressure_sub_mul_ergodicMaxAverage hf.continuous
    (m_eq := fun t ↦ sftEquilibriumMeasure hprim (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ((hf.smul t).isOneSidedHolder (by norm_num)))
    (fun t ↦ isEquilibriumMeasure_sftEquilibriumMeasure hprim (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ((hf.smul t).isOneSidedHolder (by norm_num)))
    (var_bound_of_isLocallyConstant hprim hf)

/-- **Zero-temperature accumulation points are extremal for locally constant potentials**
(`\label{lem:extremal}`): on a primitive one-sided shift of finite type, if `f` is locally constant
and `m_eq t` is an equilibrium measure for `t • f` for each `t`, then every weak-$*$ cluster point
of `m_eq` as `t → ∞` is an `f`-extremal measure. -/
theorem isExtremalMeasure_of_mapClusterPt_of_isLocallyConstant {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {f : OneSidedMarkovSpace T → ℝ} (hf : IsLocallyConstantPotential T f)
    {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    {mStar : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hmStar : MapClusterPt mStar atTop m_eq) :
    IsExtremalMeasure T f mStar := by
  have : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  exact isExtremalMeasure_of_mapClusterPt hf.continuous hm_eq
    (var_bound_of_isLocallyConstant hprim hf) hmStar
end LocallyConstantPrimitive

end ExtremalAccumulation

end Papers.arxiv_2610_19990
