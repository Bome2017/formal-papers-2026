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
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import PaperLib.Dynamics.ThermodynamicFormalism.ConvexPressureApprox.Basic

/-!
# Cylinders, Locally Constant Potentials, and Higher-Block Presentations for SFTs

Cylinders and admissible words, density and cylinder indicators for locally constant potentials,
matrix-primitivity vs. topological-mixing bridges, higher-block presentations on
`AdmissibleWord T m`, and conjugacy invariance of transfer operators, pressure, weak-$*$ invariant
measures, Kolmogorov–Sinai entropy, free energy, and equilibrium measures.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2610_19990`:

- Cylinders & words: `IsCylinderOfLength`, `IsCylinder`,
  `AdmissibleWord`, `card_admissibleWord_eq_ncard_cylinders`.
- Locally constant potentials: `isLocallyConstantPotential_iff_exists_pos`,
  `isLocallyConstantAtLevel_iff_const_on_cylinders`,
  `exists_isLocallyConstantPotential_dist_lt`,
  `continuous_indicator_oneSidedCylinder`,
  `isLocallyConstantAtLevel_indicator_oneSidedCylinder`,
  `isLocallyConstantAtLevel_indicator_oneSidedCylinder_of_le`,
  `indicator_oneSidedCylinder_mem_range_rat`.
- Primitivity vs. mixing: `oneSidedMarkovSpaceEquivSubshift`,
  `isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitive`,
  `isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive`,
  `nonempty_oneSidedMarkovSpace_of_isPrimitiveNat`,
  `isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitiveNat`.
- Higher-block presentation: `higherBlockRel`, `higherBlockEquiv`,
  `higherBlockEquiv_shift`, `measurable_higherBlockEquiv`,
  `measurable_higherBlockEquiv_symm`, `higherBlockMeasurableEquiv`,
  `isPrimitive_higherBlockRel_of_isTopologicallyMixing`,
  `twoCoordOfLocallyConstant`, `twoCoordOfLocallyConstant_apply`,
  `twoCoordOfLocallyConstant_mem_rat`.
- Conjugacy & equilibria: `sftTransferOp_higherBlock`,
  `sftPartitionSum_higherBlock`, `sftTopologicalPressure_higherBlock`,
  `higherBlockProbEquiv`, `mem_invariantProbMeasures_higherBlockProbEquiv_iff`,
  `kolmogorovSinaiEntropy_higherBlock`, `measureFreeEnergy_higherBlock`,
  `isEquilibrium_higherBlock_iff`,
  `existsUnique_equilibriumMeasure_of_isTopologicallyMixing`,
  `sftTopologicalPressure_eq_sSup_measureFreeEnergy_of_isTopologicallyMixing`.

## Source correspondence
Formalizes Section 1 (`sec:prelim`, lines 156–184) and the higher-block reduction in
Section 2 (`sec:formula`, lines 241–250) of `cold12.tex` (`arXiv:2610.19990v1`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped Matrix
open Dynamics

namespace Papers.arxiv_2610_19990

/-! ### 1. Cylinders and Admissible Words -/

section CylindersAndAdmissibleWords
variable {ι : Type*}

/-- `C` is a cylinder of length `n ≥ 1` on `OneSidedMarkovSpace T`. -/
def IsCylinderOfLength (T : ι → ι → Prop) (n : ℕ) (C : Set (OneSidedMarkovSpace T)) : Prop :=
  1 ≤ n ∧ ∃ w : Fin n → ι, C.Nonempty ∧ C = oneSidedCylinder T w
lemma isCylinderOfLength_def (T : ι → ι → Prop) (n : ℕ) (C : Set (OneSidedMarkovSpace T)) :
    IsCylinderOfLength T n C = (1 ≤ n ∧ ∃ w : Fin n → ι, C.Nonempty ∧ C = oneSidedCylinder T w) :=
  rfl
@[simp, grind =] lemma isCylinderOfLength_iff {T : ι → ι → Prop} {n : ℕ}
    {C : Set (OneSidedMarkovSpace T)} : IsCylinderOfLength T n C ↔
      1 ≤ n ∧ ∃ w : Fin n → ι, C.Nonempty ∧ C = oneSidedCylinder T w := Iff.rfl
/-- `C` is a cylinder on `OneSidedMarkovSpace T` if it is a cylinder of some length `n ≥ 1`. -/
def IsCylinder (T : ι → ι → Prop) (C : Set (OneSidedMarkovSpace T)) : Prop :=
  ∃ n : ℕ, IsCylinderOfLength T n C
lemma isCylinder_def (T : ι → ι → Prop) (C : Set (OneSidedMarkovSpace T)) :
    IsCylinder T C = ∃ n : ℕ, IsCylinderOfLength T n C := rfl
@[simp, grind =] lemma isCylinder_iff {T : ι → ι → Prop} {C : Set (OneSidedMarkovSpace T)} :
    IsCylinder T C ↔ ∃ n : ℕ, IsCylinderOfLength T n C := Iff.rfl

private lemma isClopen_oneSidedCylinder_local [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) : IsClopen (oneSidedCylinder T w) := by
  rw [show oneSidedCylinder T w =
      ⋂ j : Fin n, (fun x : OneSidedMarkovSpace T ↦ x.1 j.1) ⁻¹' {w j} by ext x; simp]
  exact isClopen_iInter_of_finite fun j ↦
    (isClopen_discrete {w j}).preimage ((continuous_apply j.1).comp continuous_subtype_val)

/-- Every cylinder of length `n` is nonempty. -/
theorem IsCylinderOfLength.nonempty {T : ι → ι → Prop} {n : ℕ} {C : Set (OneSidedMarkovSpace T)}
    (hC : IsCylinderOfLength T n C) : C.Nonempty := let ⟨_, _, hne, _⟩ := hC; hne
/-- Over discrete `ι`, every cylinder of length `n` is clopen. -/
theorem IsCylinderOfLength.isClopen [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {n : ℕ} {C : Set (OneSidedMarkovSpace T)}
    (hC : IsCylinderOfLength T n C) : IsClopen C := by
  obtain ⟨_, w, _, rfl⟩ := hC; exact isClopen_oneSidedCylinder_local T w
/-- Over a measurable-singleton alphabet, every cylinder of length `n` is measurable. -/
theorem IsCylinderOfLength.measurableSet [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {n : ℕ} {C : Set (OneSidedMarkovSpace T)}
    (hC : IsCylinderOfLength T n C) : MeasurableSet C := by
  obtain ⟨_, w, _, rfl⟩ := hC; exact measurableSet_oneSidedCylinder T w
/-- Every cylinder is nonempty. -/
theorem IsCylinder.nonempty {T : ι → ι → Prop} {C : Set (OneSidedMarkovSpace T)}
    (hC : IsCylinder T C) : C.Nonempty := let ⟨_, hn⟩ := hC; hn.nonempty
/-- Over discrete `ι`, every cylinder is clopen. -/
theorem IsCylinder.isClopen [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinder T C) : IsClopen C :=
  let ⟨_, hn⟩ := hC; hn.isClopen
/-- Over a measurable-singleton alphabet, every cylinder is measurable. -/
theorem IsCylinder.measurableSet [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {C : Set (OneSidedMarkovSpace T)} (hC : IsCylinder T C) :
    MeasurableSet C := let ⟨_, hn⟩ := hC; hn.measurableSet

/-- Admissible words of length `m` on `OneSidedMarkovSpace T` (words with nonempty cylinder). -/
def AdmissibleWord (T : ι → ι → Prop) (m : ℕ) : Type _ :=
  {w : Fin m → ι // (oneSidedCylinder T w).Nonempty}
@[ext] lemma AdmissibleWord.ext {T : ι → ι → Prop} {m : ℕ} {u v : AdmissibleWord T m}
    (h : u.1 = v.1) : u = v := Subtype.ext h
/-- Fintype instance on `AdmissibleWord T m` for a finite alphabet. -/
noncomputable instance instFintypeAdmissibleWord [Finite ι] {T : ι → ι → Prop} {m : ℕ} :
    Fintype (AdmissibleWord T m) := by
  classical exact Fintype.ofFinite {w : Fin m → ι // (oneSidedCylinder T w).Nonempty}
/-- Subtype topological space on `AdmissibleWord T m`. -/
instance instTopologicalSpaceAdmissibleWord [TopologicalSpace ι] {T : ι → ι → Prop} {m : ℕ} :
    TopologicalSpace (AdmissibleWord T m) := instTopologicalSpaceSubtype
/-- Discrete topology on `AdmissibleWord T m` over a discrete alphabet. -/
instance instDiscreteTopologyAdmissibleWord [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {m : ℕ} : DiscreteTopology (AdmissibleWord T m) :=
  inferInstanceAs (DiscreteTopology {w : Fin m → ι // (oneSidedCylinder T w).Nonempty})
/-- Subtype measurable space on `AdmissibleWord T m`. -/
instance instMeasurableSpaceAdmissibleWord [MeasurableSpace ι] {T : ι → ι → Prop} {m : ℕ} :
    MeasurableSpace (AdmissibleWord T m) := Subtype.instMeasurableSpace
/-- Singleton-measurable instance on `AdmissibleWord T m`. -/
instance instMeasurableSingletonClassAdmissibleWord [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {m : ℕ} : MeasurableSingletonClass (AdmissibleWord T m) :=
  inferInstanceAs (MeasurableSingletonClass {w : Fin m → ι // (oneSidedCylinder T w).Nonempty})
/-- Decidable equality on `AdmissibleWord T m`. -/
instance instDecidableEqAdmissibleWord [DecidableEq ι] {T : ι → ι → Prop} {m : ℕ} :
    DecidableEq (AdmissibleWord T m) := Subtype.instDecidableEq
/-- Nonemptiness of `AdmissibleWord T m` whenever `OneSidedMarkovSpace T` is nonempty. -/
instance instNonemptyAdmissibleWord {T : ι → ι → Prop} [hne : Nonempty (OneSidedMarkovSpace T)]
    {m : ℕ} : Nonempty (AdmissibleWord T m) :=
  ⟨⟨fun j ↦ hne.some.1 j.1, ⟨hne.some, fun _ ↦ rfl⟩⟩⟩

/-- For `1 ≤ m`, `Fintype.card (AdmissibleWord T m)` equals the number of length-`m` cylinders. -/
theorem card_admissibleWord_eq_ncard_cylinders [Finite ι] (T : ι → ι → Prop) {m : ℕ}
    (hm : 1 ≤ m) :
    Fintype.card (AdmissibleWord T m) =
      {C : Set (OneSidedMarkovSpace T) | IsCylinderOfLength T m C}.ncard := by
  let e : AdmissibleWord T m ≃
      {C : Set (OneSidedMarkovSpace T) | IsCylinderOfLength T m C} :=
    { toFun := fun u ↦ ⟨oneSidedCylinder T u.1, hm, u.1, u.2, rfl⟩
      invFun := fun C ↦
        ⟨Classical.choose C.2.2, (Classical.choose_spec C.2.2).2 ▸ (Classical.choose_spec C.2.2).1⟩
      left_inv := fun u ↦ AdmissibleWord.ext <| funext fun j ↦ by
        have hspec := Classical.choose_spec (isCylinderOfLength_iff.mp ⟨hm, u.1, u.2, rfl⟩).2
        obtain ⟨x, hx⟩ := u.2
        have hx' : x ∈ oneSidedCylinder T (Classical.choose _) := hspec.2 ▸ hx
        exact (hx' j).symm.trans (hx j)
      right_inv := fun C ↦ Subtype.ext (Classical.choose_spec C.2.2).2.symm }
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_coe_set_eq]
end CylindersAndAdmissibleWords

/-! ### 2. Locally Constant Potentials, Density, and Cylinder Indicators -/

section LocallyConstantPotentials
variable {ι : Type*}

/-- A potential is locally constant iff it is locally constant at some positive level `n ≥ 1`. -/
theorem isLocallyConstantPotential_iff_exists_pos {T : ι → ι → Prop}
    {φ : OneSidedMarkovSpace T → ℝ} :
    IsLocallyConstantPotential T φ ↔ ∃ n : ℕ, 1 ≤ n ∧ IsLocallyConstantAtLevel T n φ := by
  rw [isLocallyConstantPotential_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨max n 1, le_max_right n 1, hn.mono (le_max_left n 1)⟩,
    fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩

/-- For `1 ≤ n`, `IsLocallyConstantAtLevel T n φ` iff `φ` is constant on length-`n` cylinders. -/
theorem isLocallyConstantAtLevel_iff_const_on_cylinders {T : ι → ι → Prop} {n : ℕ} (hn : 1 ≤ n)
    {φ : OneSidedMarkovSpace T → ℝ} :
    IsLocallyConstantAtLevel T n φ ↔
      ∀ C : Set (OneSidedMarkovSpace T), IsCylinderOfLength T n C →
        ∀ x ∈ C, ∀ y ∈ C, φ x = φ y := by
  rw [isLocallyConstantAtLevel_iff]
  refine ⟨fun h C hC x hx y hy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨_, w, _, hCeq⟩ := hC; rw [hCeq] at hx hy
    exact h x y fun k hk ↦ (hx ⟨k, hk⟩).trans (hy ⟨k, hk⟩).symm
  · let w : Fin n → ι := fun j ↦ x.1 j.1
    exact h (oneSidedCylinder T w) ⟨hn, w, ⟨x, fun _ ↦ rfl⟩, rfl⟩ x (fun _ ↦ rfl) y
      fun j ↦ (hxy j.1 j.2).symm

/-- Density of locally constant potentials in `C(OneSidedMarkovSpace T, ℝ)`. -/
theorem exists_isLocallyConstantPotential_dist_lt [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] (T : ι → ι → Prop) (g : C(OneSidedMarkovSpace T, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ φ : C(OneSidedMarkovSpace T, ℝ), IsLocallyConstantPotential T φ ∧ ∀ x, |g x - φ x| < ε := by
  classical
  have hcyl_open (x : OneSidedMarkovSpace T) (N : ℕ) :
      IsOpen {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo N y x} := by
    rw [show {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo N y x} =
        ⋂ k : Fin N, (fun y : OneSidedMarkovSpace T ↦ y.1 k.1) ⁻¹' {x.1 k.1} by
      ext y; simp only [Set.mem_ofPred_eq, oneSidedAgreesUpTo_iff, mem_iInter, Set.mem_preimage,
        mem_singleton_iff]; exact ⟨fun h i ↦ h i.1 i.2, fun h k hk ↦ h ⟨k, hk⟩⟩]
    exact isOpen_iInter_of_finite fun k ↦
      (isOpen_discrete _).preimage ((continuous_apply k.1).comp continuous_subtype_val)
  have hloc (x : OneSidedMarkovSpace T) :
      ∃ N : ℕ, ∀ y : OneSidedMarkovSpace T, OneSidedAgreesUpTo N y x → |g y - g x| < ε / 2 := by
    have hmem : {y : OneSidedMarkovSpace T | |g y - g x| < ε / 2} ∈ 𝓝 x :=
      (Metric.isOpen_ball.preimage g.continuous).mem_nhds (Metric.mem_ball_self (half_pos hε))
    rw [nhds_induced, mem_comap] at hmem; obtain ⟨U, hU_nhds, hU_sub⟩ := hmem
    rw [nhds_pi, mem_pi'] at hU_nhds; obtain ⟨I, t, ht_nhds, ht_sub⟩ := hU_nhds
    refine ⟨I.sup (· + 1), fun y hy ↦ hU_sub (ht_sub fun i hi ↦ ?_)⟩
    rw [hy i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_sup (f := (· + 1)) hi))]
    exact mem_of_mem_nhds (ht_nhds i)
  choose N_of hN_of using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ {y : OneSidedMarkovSpace T | OneSidedAgreesUpTo (N_of x) y x})
    (fun x ↦ hcyl_open x (N_of x)) fun x _ ↦ mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩
  let k : ℕ := max 1 (s.sup N_of)
  let f : (Fin k → ι) → ℝ := fun w ↦ if hw : (oneSidedCylinder T w).Nonempty then g hw.some else 0
  let φFun : OneSidedMarkovSpace T → ℝ := fun x ↦ f fun i : Fin k ↦ x.1 i.1
  have hφ_pot : IsLocallyConstantPotential T φFun := ⟨k, isLocallyConstantAtLevel_of_word T k f⟩
  refine ⟨⟨φFun, hφ_pot.continuous⟩, hφ_pot, fun x ↦ ?_⟩
  let w : Fin k → ι := fun i ↦ x.1 i.1
  have hw_ne : (oneSidedCylinder T w).Nonempty := ⟨x, fun _ ↦ rfl⟩
  have hφx : φFun x = g hw_ne.some := by dsimp only [φFun, f]; rw [dite_eq_left hw_ne]
  obtain ⟨z, hz_mem, hxz⟩ : ∃ z ∈ s, x ∈ {y | OneSidedAgreesUpTo (N_of z) y z} := by
    simpa only [mem_iUnion, exists_prop] using hs (mem_univ x)
  have hyz : OneSidedAgreesUpTo (N_of z) hw_ne.some z := fun j hj ↦
    (hw_ne.some_mem ⟨j, lt_of_lt_of_le hj ((Finset.le_sup hz_mem).trans (le_max_right 1 _))⟩).trans
      (hxz j hj)
  change |g x - φFun x| < ε
  rw [hφx, show g x - g hw_ne.some = (g x - g z) - (g hw_ne.some - g z) by ring]
  exact (abs_sub _ _).trans_lt (by linarith [hN_of z x hxz, hN_of z hw_ne.some hyz])

/-- Over discrete `ι`, the indicator of any cylinder `oneSidedCylinder T w` is continuous. -/
theorem continuous_indicator_oneSidedCylinder [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) :
    Continuous ((oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  have hcl := isClopen_oneSidedCylinder_local T w
  rw [show (oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)) =
      fun x ↦ if x ∈ oneSidedCylinder T w then (1 : ℝ) else 0 from
    funext fun x ↦ by by_cases hx : x ∈ oneSidedCylinder T w <;> simp [hx]]
  refine continuous_if (fun x hx ↦ ?_) continuousOn_const continuousOn_const
  change x ∈ frontier (oneSidedCylinder T w) at hx; rw [hcl.frontier_eq] at hx; exact False.elim hx

/-- The indicator of `oneSidedCylinder T w` (`w : Fin n → ι`) is locally constant at level `n`. -/
theorem isLocallyConstantAtLevel_indicator_oneSidedCylinder (T : ι → ι → Prop) {n : ℕ}
    (w : Fin n → ι) :
    IsLocallyConstantAtLevel T n ((oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ))) := by
  intro x y hxy
  have hiff : x ∈ oneSidedCylinder T w ↔ y ∈ oneSidedCylinder T w := by
    rw [mem_oneSidedCylinder_iff, mem_oneSidedCylinder_iff]
    exact forall_congr' fun j ↦ by rw [hxy j.1 j.2]
  by_cases hx : x ∈ oneSidedCylinder T w <;> [simp [hx, hiff.mp hx]; simp [hx, mt hiff.mpr hx]]

/-- For `n ≤ r`, the indicator of `oneSidedCylinder T w` is locally constant at level `r`. -/
theorem isLocallyConstantAtLevel_indicator_oneSidedCylinder_of_le (T : ι → ι → Prop)
    {n r : ℕ} (hnr : n ≤ r) (w : Fin n → ι) :
    IsLocallyConstantAtLevel T r ((oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ))) :=
  (isLocallyConstantAtLevel_indicator_oneSidedCylinder T w).mono hnr
/-- The indicator of any `oneSidedCylinder T w` is a locally constant potential. -/
theorem isLocallyConstantPotential_indicator_oneSidedCylinder (T : ι → ι → Prop) {n : ℕ}
    (w : Fin n → ι) :
    IsLocallyConstantPotential T ((oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ))) :=
  ⟨n, isLocallyConstantAtLevel_indicator_oneSidedCylinder T w⟩
/-- The indicator of `oneSidedCylinder T w` takes values in `ℚ`. -/
theorem indicator_oneSidedCylinder_mem_range_rat (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι)
    (x : OneSidedMarkovSpace T) :
    (oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_cases hx : x ∈ oneSidedCylinder T w <;> [exact ⟨1, by simp [hx]⟩; exact ⟨0, by simp [hx]⟩]
end LocallyConstantPotentials

/-! ### 3. Matrix Primitivity and Topological Mixing Bridge -/

section PrimitivityMixingBridge
variable {ι : Type*}

/-- Topological conjugacy between `Dynamics.OneSidedMarkovSpace T` and
`SymbolicDynamics.FullShift.oneSidedMarkovShift (Matrix.transitionMatrix ℕ T)`. -/
noncomputable def oneSidedMarkovSpaceEquivSubshift [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) :
    OneSidedMarkovSpace T ≃ₜ
      SymbolicDynamics.FullShift.oneSidedMarkovShift (Matrix.transitionMatrix ℕ T) :=
  Homeomorph.setCongr <| by
    ext x; simp only [mem_oneSidedMarkovSet_iff, isOneSidedMarkovAdmissible_iff, SetLike.mem_coe,
      SymbolicDynamics.FullShift.mem_oneSidedMarkovShift_iff, Matrix.transitionMatrix_eq_one_iff]
@[simp, grind =] lemma coe_oneSidedMarkovSpaceEquivSubshift [TopologicalSpace ι]
    [DiscreteTopology ι] (T : ι → ι → Prop) (x : OneSidedMarkovSpace T) :
    ((oneSidedMarkovSpaceEquivSubshift T x :
      SymbolicDynamics.FullShift.oneSidedMarkovShift (Matrix.transitionMatrix ℕ T)) : ℕ → ι) =
      x.1 := rfl
@[simp, grind =] lemma coe_oneSidedMarkovSpaceEquivSubshift_symm [TopologicalSpace ι]
    [DiscreteTopology ι] (T : ι → ι → Prop)
    (y : SymbolicDynamics.FullShift.oneSidedMarkovShift (Matrix.transitionMatrix ℕ T)) :
    ((oneSidedMarkovSpaceEquivSubshift T).symm y : ℕ → ι) = y.1 := rfl
/-- `oneSidedMarkovSpaceEquivSubshift` intertwines `oneSidedMarkovShift T` and `restrictShift 1`.
-/
theorem oneSidedMarkovSpaceEquivSubshift_shift [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (x : OneSidedMarkovSpace T) :
    oneSidedMarkovSpaceEquivSubshift T (oneSidedMarkovShift T x) =
      (SymbolicDynamics.FullShift.oneSidedMarkovShift (Matrix.transitionMatrix ℕ T)).restrictShift
        1 (oneSidedMarkovSpaceEquivSubshift T x) := by
  ext n; simp [oneSidedMarkovShift_val_apply, SymbolicDynamics.FullShift.shift_apply, add_comm]

private lemma isPrimitive_transitionMatrix_real_iff_isPrimitiveNat [Fintype ι] [DecidableEq ι]
    (T : ι → ι → Prop) :
    (Matrix.transitionMatrix ℝ T).IsPrimitive ↔ (Matrix.transitionMatrix ℕ T).IsPrimitiveNat := by
  rw [← Matrix.transitionMatrix_map (Nat.castRingHom ℝ) T]; exact Matrix.isPrimitive_map_natCast_iff

private theorem exists_step_of_isPrimitiveNat [Fintype ι] {M : Matrix ι ι ℕ} (hM : M.IsZeroOne)
    (hprim : M.IsPrimitiveNat) (a : ι) : ∃ b : ι, M a b = 1 := by
  classical
  obtain ⟨K, hK, hpos⟩ := Matrix.isPrimitiveNat_iff_pow.mp hprim
  have hKa : 0 < (M ^ K) a a := hpos a a; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [pow_succ', Matrix.mul_apply] at hKa
  have hex : ∃ b ∈ Finset.univ, M a b * (M ^ m) b a ≠ 0 := by
    by_contra! hall; have hsum : ∑ b : ι, M a b * (M ^ m) b a = 0 := Finset.sum_eq_zero hall; omega
  obtain ⟨b, _, hne⟩ := hex; exact ⟨b, (hM a b).resolve_left fun h0 ↦ hne (by simp [h0])⟩

/-- Primitivity of `Matrix.transitionMatrix ℝ T` implies row-essentiality `∀ a, ∃ b, T a b`. -/
theorem exists_step_of_isPrimitive [Fintype ι] [DecidableEq ι] {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) (a : ι) : ∃ b : ι, T a b := by
  have hM : (Matrix.transitionMatrix ℕ T).IsZeroOne := fun i j ↦
    Matrix.isZeroOneMatrix_transitionMatrix ℕ T i j
  obtain ⟨b, hb⟩ := exists_step_of_isPrimitiveNat hM
    ((isPrimitive_transitionMatrix_real_iff_isPrimitiveNat T).mp hprim) a
  exact ⟨b, (Matrix.transitionMatrix_eq_one_iff ℕ).mp hb⟩

private lemma isTopologicallyMixing_iff_subshift [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) :
    IsTopologicallyMixing (oneSidedMarkovShift T) ↔
      IsTopologicallyMixing
        ((SymbolicDynamics.FullShift.oneSidedMarkovShift
          (Matrix.transitionMatrix ℕ T)).restrictShift 1) := by
  let e := oneSidedMarkovSpaceEquivSubshift T
  refine ⟨fun h ↦ h.of_semiconjugate e.continuous e.surjective
      (oneSidedMarkovSpaceEquivSubshift_shift T),
    fun h ↦ h.of_semiconjugate e.symm.continuous e.symm.surjective fun y ↦ e.injective ?_⟩
  rw [e.apply_symm_apply, oneSidedMarkovSpaceEquivSubshift_shift, e.apply_symm_apply]

/-- Under row-essentiality (`∀ a, ∃ b, T a b`), `oneSidedMarkovShift T` is topologically mixing
iff `Matrix.transitionMatrix ℝ T` is primitive. -/
theorem isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitive [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {T : ι → ι → Prop}
    (hrow : ∀ a : ι, ∃ b : ι, T a b) :
    IsTopologicallyMixing (oneSidedMarkovShift T) ↔ (Matrix.transitionMatrix ℝ T).IsPrimitive := by
  have hM : (Matrix.transitionMatrix ℕ T).IsZeroOne := fun i j ↦
    Matrix.isZeroOneMatrix_transitionMatrix ℕ T i j
  have hrow' : ∀ a : ι, ∃ b : ι, Matrix.transitionMatrix ℕ T a b = 1 := fun a ↦
    let ⟨b, hb⟩ := hrow a; ⟨b, (Matrix.transitionMatrix_eq_one_iff ℕ).mpr hb⟩
  rw [isTopologicallyMixing_iff_subshift,
    SymbolicDynamics.FullShift.isTopologicallyMixing_oneSidedMarkovShift_iff hM hrow',
    isPrimitive_transitionMatrix_real_iff_isPrimitiveNat]

/-- Primitive real transition matrices induce topologically mixing one-sided Markov shifts. -/
theorem isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitive [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {T : ι → ι → Prop}
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    IsTopologicallyMixing (oneSidedMarkovShift T) :=
  (isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitive
    (exists_step_of_isPrimitive hprim)).mpr hprim

private lemma transitionMatrix_nat_eq_of_isZeroOne {A : Matrix ι ι ℕ} (hA : A.IsZeroOne) :
    Matrix.transitionMatrix ℕ (fun i j ↦ A i j = 1) = A := by
  classical ext i j; rw [Matrix.transitionMatrix_apply]
  rcases hA i j with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Primitive `{0, 1}`-`ℕ`-matrices over nonempty finite alphabets yield nonempty SFTs. -/
theorem nonempty_oneSidedMarkovSpace_of_isPrimitiveNat [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℕ} (hA : A.IsZeroOne) (hprim : A.IsPrimitiveNat) :
    Nonempty (OneSidedMarkovSpace (fun i j ↦ A i j = 1)) := by
  classical
  have hprimR : (Matrix.transitionMatrix ℝ (fun i j ↦ A i j = 1)).IsPrimitive := by
    rwa [isPrimitive_transitionMatrix_real_iff_isPrimitiveNat,
      transitionMatrix_nat_eq_of_isZeroOne hA]
  exact nonempty_oneSidedMarkovSpace_of_isPrimitive hprimR

/-- Under row-essentiality (`∀ a, ∃ b, A a b = 1`), `oneSidedMarkovShift (fun i j ↦ A i j = 1)`
is topologically mixing iff `A.IsPrimitiveNat`. -/
theorem isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitiveNat [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {A : Matrix ι ι ℕ} (hA : A.IsZeroOne)
    (hrow : ∀ a : ι, ∃ b : ι, A a b = 1) :
    IsTopologicallyMixing (oneSidedMarkovShift (fun i j ↦ A i j = 1)) ↔ A.IsPrimitiveNat := by
  classical
  rw [isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitive hrow,
    isPrimitive_transitionMatrix_real_iff_isPrimitiveNat, transitionMatrix_nat_eq_of_isZeroOne hA]

/-- Primitive `{0, 1}`-`ℕ`-matrices induce topologically mixing one-sided Markov shifts. -/
theorem isTopologicallyMixing_oneSidedMarkovShift_of_isPrimitiveNat [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {A : Matrix ι ι ℕ} (hA : A.IsZeroOne)
    (hprim : A.IsPrimitiveNat) :
    IsTopologicallyMixing (oneSidedMarkovShift (fun i j ↦ A i j = 1)) :=
  (isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitiveNat hA
    (exists_step_of_isPrimitiveNat hA hprim)).mpr hprim
end PrimitivityMixingBridge

/-! ### 4. Higher-Block Presentation on `AdmissibleWord T m` -/

section HigherBlockPresentation
variable {ι : Type*}

/-- Higher-block transition relation on `AdmissibleWord T m`: overlapping coordinates match and,
for `m > 0`, the final coordinates satisfy `T`. -/
def higherBlockRel (T : ι → ι → Prop) (m : ℕ) (u v : AdmissibleWord T m) : Prop :=
  (∀ (j : ℕ) (hj : j + 1 < m), u.1 ⟨j + 1, hj⟩ = v.1 ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
    (∀ hm : 0 < m, T (u.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      (v.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩))
lemma higherBlockRel_def (T : ι → ι → Prop) (m : ℕ) (u v : AdmissibleWord T m) :
    higherBlockRel T m u v =
      ((∀ (j : ℕ) (hj : j + 1 < m), u.1 ⟨j + 1, hj⟩ = v.1 ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
        (∀ hm : 0 < m, T (u.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
          (v.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩))) := rfl
@[simp, grind =] lemma higherBlockRel_iff {T : ι → ι → Prop} {m : ℕ} {u v : AdmissibleWord T m} :
    higherBlockRel T m u v ↔
      (∀ (j : ℕ) (hj : j + 1 < m), u.1 ⟨j + 1, hj⟩ = v.1 ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
        (∀ hm : 0 < m, T (u.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
          (v.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) := Iff.rfl

private lemma higherBlock_right_inv_aux {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (y : OneSidedMarkovSpace (higherBlockRel T m)) (n k : ℕ) (hk : k < m) :
    (y.1 (n + k)).1 ⟨0, hm⟩ = (y.1 n).1 ⟨k, hk⟩ := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [(y.2 n).1 k hk, ← ih (n + 1) (Nat.lt_of_succ_lt hk), show n + 1 + k = n + (k + 1) by omega]

/-- Topological conjugacy `OneSidedMarkovSpace T ≃ₜ OneSidedMarkovSpace (higherBlockRel T m)`
for `0 < m`. -/
def higherBlockEquiv [TopologicalSpace ι] (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m) :
    OneSidedMarkovSpace T ≃ₜ OneSidedMarkovSpace (higherBlockRel T m) where
  toFun x := ⟨fun n ↦ ⟨fun j ↦ x.1 (n + j.1),
    ⟨(oneSidedMarkovShift T)^[n] x, mem_oneSidedCylinder_iff.mpr fun j ↦ by
      rw [oneSidedMarkovShift_iterate_val_apply, add_comm j.1 n]⟩⟩,
    fun n ↦ ⟨fun j hj ↦ by dsimp only; exact congrArg x.1 (by omega), fun hm' ↦ by
      dsimp only; rw [show n + 1 + (m - 1) = n + (m - 1) + 1 by omega]; exact x.2 (n + (m - 1))⟩⟩
  invFun y := ⟨fun n ↦ (y.1 n).1 ⟨0, hm⟩, fun n ↦ by
    by_cases hm1 : m = 1
    · have hidx : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by simp [hm1])
      simpa only [hidx] using (y.2 n).2 hm
    · have hlt : 0 + 1 < m := by omega
      have hov : (y.1 n).1 ⟨1, hlt⟩ = (y.1 (n + 1)).1 ⟨0, hm⟩ := (y.2 n).1 0 hlt
      dsimp only; rw [← hov]; obtain ⟨z, hz⟩ := (y.1 n).2
      rw [← hz ⟨0, hm⟩, ← hz ⟨1, hlt⟩]; exact z.2 0⟩
  left_inv x := Subtype.ext (funext fun n ↦ congrArg x.1 (add_zero n))
  right_inv y := by ext n ⟨k, hk⟩; exact higherBlock_right_inv_aux hm y n k hk
  continuous_toFun := continuous_induced_rng.mpr <| continuous_pi fun n ↦
    continuous_induced_rng.mpr <| continuous_pi fun j ↦
      (continuous_apply (n + j.1)).comp continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr <| continuous_pi fun n ↦
    (continuous_apply (⟨0, hm⟩ : Fin m)).comp
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val))

@[simp, grind =] lemma higherBlockEquiv_val_apply [TopologicalSpace ι] (T : ι → ι → Prop)
    {m : ℕ} (hm : 0 < m) (x : OneSidedMarkovSpace T) (n : ℕ) (j : Fin m) :
    ((higherBlockEquiv T hm x).1 n).1 j = x.1 (n + j.1) := rfl
@[simp, grind =] lemma higherBlockEquiv_symm_val_apply [TopologicalSpace ι] (T : ι → ι → Prop)
    {m : ℕ} (hm : 0 < m) (y : OneSidedMarkovSpace (higherBlockRel T m)) (n : ℕ) :
    ((higherBlockEquiv T hm).symm y).1 n = (y.1 n).1 ⟨0, hm⟩ := rfl
/-- `higherBlockEquiv T hm` intertwines the one-sided shifts. -/
theorem higherBlockEquiv_shift [TopologicalSpace ι] (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m)
    (x : OneSidedMarkovSpace T) :
    higherBlockEquiv T hm (oneSidedMarkovShift T x) =
      oneSidedMarkovShift (higherBlockRel T m) (higherBlockEquiv T hm x) := by
  ext n j; simp only [higherBlockEquiv_val_apply, oneSidedMarkovShift_val_apply]
  exact congrArg x.1 (by omega)
@[simp] theorem higherBlockEquiv_symm_shift [TopologicalSpace ι] (T : ι → ι → Prop) {m : ℕ}
    (hm : 0 < m) (y : OneSidedMarkovSpace (higherBlockRel T m)) :
    (higherBlockEquiv T hm).symm (oneSidedMarkovShift (higherBlockRel T m) y) =
      oneSidedMarkovShift T ((higherBlockEquiv T hm).symm y) := by ext n; simp

/-- Measurability of `higherBlockEquiv T hm`. -/
theorem measurable_higherBlockEquiv [TopologicalSpace ι] [MeasurableSpace ι] (T : ι → ι → Prop)
    {m : ℕ} (hm : 0 < m) : Measurable (higherBlockEquiv T hm) :=
  Measurable.subtype_mk <| Measurable.of_eval fun n ↦
    Measurable.subtype_mk <| Measurable.of_eval fun j : Fin m ↦
      measurable_val_apply_oneSided T (n + j.1)
/-- Measurability of `(higherBlockEquiv T hm).symm`. -/
theorem measurable_higherBlockEquiv_symm [TopologicalSpace ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m) : Measurable (higherBlockEquiv T hm).symm :=
  Measurable.subtype_mk <| Measurable.of_eval fun n ↦
    (measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp
      (measurable_subtype_coe.comp (measurable_val_apply_oneSided (higherBlockRel T m) n))
/-- Measurable equivalence `OneSidedMarkovSpace T ≃ᵐ OneSidedMarkovSpace (higherBlockRel T m)`. -/
def higherBlockMeasurableEquiv [TopologicalSpace ι] [MeasurableSpace ι] (T : ι → ι → Prop)
    {m : ℕ} (hm : 0 < m) :
    OneSidedMarkovSpace T ≃ᵐ OneSidedMarkovSpace (higherBlockRel T m) where
  toEquiv := (higherBlockEquiv T hm).toEquiv
  measurable_toFun := measurable_higherBlockEquiv T hm
  measurable_invFun := measurable_higherBlockEquiv_symm T hm
@[simp, grind =] lemma higherBlockMeasurableEquiv_apply [TopologicalSpace ι] [MeasurableSpace ι]
    (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m) (x : OneSidedMarkovSpace T) :
    higherBlockMeasurableEquiv T hm x = higherBlockEquiv T hm x := rfl
@[simp, grind =] lemma higherBlockMeasurableEquiv_symm_apply [TopologicalSpace ι]
    [MeasurableSpace ι] (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m)
    (y : OneSidedMarkovSpace (higherBlockRel T m)) :
    (higherBlockMeasurableEquiv T hm).symm y = (higherBlockEquiv T hm).symm y := rfl

/-- On `AdmissibleWord T m` (`0 < m`), topological mixing of `oneSidedMarkovShift T` implies
primitivity of `Matrix.transitionMatrix ℝ (higherBlockRel T m)`. -/
theorem isPrimitive_higherBlockRel_of_isTopologicallyMixing [Finite ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι] {T : ι → ι → Prop}
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T)) {m : ℕ} (hm : 0 < m) :
    (Matrix.transitionMatrix ℝ (higherBlockRel T m)).IsPrimitive := by
  have hrow : ∀ u : AdmissibleWord T m, ∃ v : AdmissibleWord T m, higherBlockRel T m u v := by
    intro u; obtain ⟨x, hx⟩ := u.2; let y := higherBlockEquiv T hm x
    have hy0 : y.1 0 = u := AdmissibleWord.ext (funext fun j ↦ by
      simp only [y, higherBlockEquiv_val_apply, zero_add]; exact hx j)
    exact ⟨y.1 1, hy0 ▸ y.2 0⟩
  exact (isTopologicallyMixing_oneSidedMarkovShift_iff_isPrimitive hrow).mp <|
    hmix.of_semiconjugate (higherBlockEquiv T hm).continuous (higherBlockEquiv T hm).surjective
      (higherBlockEquiv_shift T hm)

/-- Extract a two-coordinate function on `AdmissibleWord T (r - 1) × AdmissibleWord T (r - 1)` from
a potential `φ` on `OneSidedMarkovSpace T` (`r ≥ 2`). -/
noncomputable def twoCoordOfLocallyConstant [TopologicalSpace ι] (T : ι → ι → Prop) {r : ℕ}
    (hr : 2 ≤ r) (φ : OneSidedMarkovSpace T → ℝ)
    (p : AdmissibleWord T (r - 1) × AdmissibleWord T (r - 1)) : ℝ := by
  classical
  exact if h : ∃ y : OneSidedMarkovSpace (higherBlockRel T (r - 1)), y.1 0 = p.1 ∧ y.1 1 = p.2
    then φ ((higherBlockEquiv T (Nat.sub_pos_of_lt hr)).symm h.choose) else 0

/-- For `r ≥ 2` and a level-`r` locally constant potential `φ`, `φ ∘ (higherBlockEquiv _).symm`
depends only on coordinates `0` and `1` via `twoCoordOfLocallyConstant`. -/
theorem twoCoordOfLocallyConstant_apply [TopologicalSpace ι] (T : ι → ι → Prop) {r : ℕ}
    (hr : 2 ≤ r) {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantAtLevel T r φ)
    (y : OneSidedMarkovSpace (higherBlockRel T (r - 1))) :
    φ ((higherBlockEquiv T (by omega : 0 < r - 1)).symm y) =
      twoCoordOfLocallyConstant T hr φ (y.1 0, y.1 1) := by
  classical
  have hm : 0 < r - 1 := by omega
  have hex : ∃ y' : OneSidedMarkovSpace (higherBlockRel T (r - 1)),
      y'.1 0 = y.1 0 ∧ y'.1 1 = y.1 1 := ⟨y, rfl, rfl⟩
  dsimp only [twoCoordOfLocallyConstant]; rw [dite_eq_left hex]; refine hφ _ _ fun k hk ↦ ?_
  by_cases hkm : k < r - 1
  · have h1 := higherBlockEquiv_val_apply T hm ((higherBlockEquiv T hm).symm y) 0 ⟨k, hkm⟩
    have h2 := higherBlockEquiv_val_apply T hm ((higherBlockEquiv T hm).symm hex.choose) 0 ⟨k, hkm⟩
    rw [(higherBlockEquiv T hm).apply_symm_apply, zero_add] at h1 h2
    rw [← h1, ← h2, hex.choose_spec.1]
  · obtain rfl : k = r - 1 := by omega
    have h1 := higherBlockEquiv_val_apply T hm ((higherBlockEquiv T hm).symm y) 1
      ⟨r - 1 - 1, Nat.sub_lt hm zero_lt_one⟩
    have h2 := higherBlockEquiv_val_apply T hm ((higherBlockEquiv T hm).symm hex.choose) 1
      ⟨r - 1 - 1, Nat.sub_lt hm zero_lt_one⟩
    rw [(higherBlockEquiv T hm).apply_symm_apply, show 1 + (r - 1 - 1) = r - 1 by omega] at h1 h2
    rw [← h1, ← h2, hex.choose_spec.2]

/-- If `φ` takes rational values, then `twoCoordOfLocallyConstant T hr φ` takes rational values.
-/
theorem twoCoordOfLocallyConstant_mem_rat [TopologicalSpace ι] (T : ι → ι → Prop) {r : ℕ}
    (hr : 2 ≤ r) {φ : OneSidedMarkovSpace T → ℝ} (hφ : ∀ x, φ x ∈ Set.range ((↑) : ℚ → ℝ))
    (p : AdmissibleWord T (r - 1) × AdmissibleWord T (r - 1)) :
    twoCoordOfLocallyConstant T hr φ p ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical dsimp only [twoCoordOfLocallyConstant]; split_ifs
  · exact hφ _
  · exact ⟨0, by simp⟩

/-- `fun y ↦ twoCoordOfLocallyConstant T hr φ (y.1 0, y.1 1)` is locally constant at level `2`.
-/
theorem isLocallyConstantAtLevel_twoCoord [TopologicalSpace ι] (T : ι → ι → Prop) {r : ℕ}
    (hr : 2 ≤ r) (φ : OneSidedMarkovSpace T → ℝ) :
    IsLocallyConstantAtLevel (higherBlockRel T (r - 1)) 2
      (fun y ↦ twoCoordOfLocallyConstant T hr φ (y.1 0, y.1 1)) := fun _ _ hy ↦ by
  dsimp only; rw [hy 0 (by omega), hy 1 (by omega)]
end HigherBlockPresentation

/-! ### 5. Conjugacy Invariance of Thermodynamic Formalism -/

section ConjugacyThermodynamicFormalism
section PotentialTransfer
variable {ι : Type*} [TopologicalSpace ι]

/-- Pulling back along `(higherBlockEquiv T hm).symm` preserves `IsLocallyConstantAtLevel`. -/
theorem isLocallyConstantAtLevel_comp_higherBlockEquiv_symm {T : ι → ι → Prop} {m n : ℕ}
    (hm : 0 < m) {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantAtLevel T n φ) :
    IsLocallyConstantAtLevel (higherBlockRel T m) n (φ ∘ (higherBlockEquiv T hm).symm) :=
  fun _ _ hy ↦ hφ _ _ fun k hk ↦ by simp only [higherBlockEquiv_symm_val_apply, hy k hk]

/-- Pulling back along `(higherBlockEquiv T hm).symm` preserves `IsLocallyConstantPotential`. -/
theorem isLocallyConstantPotential_comp_higherBlockEquiv_symm {T : ι → ι → Prop} {m : ℕ}
    (hm : 0 < m) {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    IsLocallyConstantPotential (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm) :=
  let ⟨n, hn⟩ := hφ; ⟨n, isLocallyConstantAtLevel_comp_higherBlockEquiv_symm hm hn⟩

private lemma agreesUpTo_higherBlock_symm {T : ι → ι → Prop} {m n : ℕ} (hm : 0 < m)
    {y₁ y₂ : OneSidedMarkovSpace (higherBlockRel T m)} (hy : OneSidedAgreesUpTo n y₁ y₂) :
    OneSidedAgreesUpTo n ((higherBlockEquiv T hm).symm y₁) ((higherBlockEquiv T hm).symm y₂) :=
  fun k hk ↦ by simp only [higherBlockEquiv_symm_val_apply, hy k hk]

/-- Pulling back along `(higherBlockEquiv T hm).symm` preserves `IsOneSidedHolder`. -/
theorem isOneSidedHolder_comp_higherBlockEquiv_symm {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    {ρ : ℝ} {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) :
    IsOneSidedHolder ρ (φ ∘ (higherBlockEquiv T hm).symm) := by
  rw [isOneSidedHolder_iff] at hφ ⊢
  obtain ⟨S, hS⟩ := hφ.2.1; obtain ⟨H, hH⟩ := hφ.2.2
  have hvar_bdd : ∀ n, BddAbove {r : ℝ | ∃ x₁ x₂ : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo n x₁ x₂ ∧ r = |φ x₁ - φ x₂|} := fun n ↦
    ⟨2 * S, fun _ ⟨x₁, x₂, _, hr⟩ ↦ hr ▸ (abs_sub _ _).trans
      (by linarith [hS ⟨x₁, rfl⟩, hS ⟨x₂, rfl⟩])⟩
  refine ⟨hφ.1, ⟨S, fun _ ⟨y, hr⟩ ↦ hr ▸ hS ⟨_, rfl⟩⟩, ⟨H, fun _ ⟨n, hr⟩ ↦ hr ▸ ?_⟩⟩
  refine le_trans (div_le_div_of_nonneg_right (Real.sSup_le
    (fun _ ⟨y₁, y₂, hy, hr'⟩ ↦ hr' ▸ le_csSup (hvar_bdd n)
      ⟨_, _, agreesUpTo_higherBlock_symm hm hy, rfl⟩)
    (oneSidedVar_nonneg n φ)) (pow_nonneg hφ.1.le n)) (hH ⟨n, rfl⟩)
end PotentialTransfer

section TransferAndPressure
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι]

private lemma sum_dite_eq_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (F : ∀ a, P a → ℝ) :
    (∑ a : α, if h : P a then F a h else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then F a h else 0 := by
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all

/-- `higherBlockEquiv` preserves `sftTransferOp`. -/
theorem sftTransferOp_higherBlock {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (φ f : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sftTransferOp (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm)
        (f ∘ (higherBlockEquiv T hm).symm) (higherBlockEquiv T hm x) =
      sftTransferOp T φ f x := by
  classical
  let e := higherBlockEquiv T hm
  rw [sftTransferOp_def, sftTransferOp_def, sum_dite_eq_filter, sum_dite_eq_filter]
  let p : AdmissibleWord T m → ι := fun u ↦ u.1 ⟨0, hm⟩
  let q : ι → AdmissibleWord T m := fun a ↦
    if h : T a (x.1 0) then (e (oneSidedMarkovCons a x h)).1 0 else (e x).1 0
  have hp_mem : ∀ u ∈ Finset.univ.filter (fun u : AdmissibleWord T m ↦
      higherBlockRel T m u ((e x).1 0)),
      p u ∈ Finset.univ.filter (fun a : ι ↦ T a (x.1 0)) := fun u hu ↦ by
    have hu' := (Finset.mem_filter.mp hu).2; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hm1 : m = 1
    · have hidx : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (by simp [hm1])
      simpa [p, e, hidx] using hu'.2 hm
    · have hlt : 0 + 1 < m := by omega
      have hov := hu'.1 0 hlt; change u.1 ⟨1, hlt⟩ = x.1 0 at hov
      obtain ⟨z, hz⟩ := u.2; change T (u.1 ⟨0, hm⟩) (x.1 0)
      rw [← hz ⟨0, hm⟩, ← hov, ← hz ⟨1, hlt⟩]; exact z.2 0
  have hq_mem : ∀ a ∈ Finset.univ.filter (fun a : ι ↦ T a (x.1 0)),
      q a ∈ Finset.univ.filter (fun u : AdmissibleWord T m ↦ higherBlockRel T m u ((e x).1 0)) := by
    intro a ha; have ha' := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [q]; rw [dite_eq_left ha']
    have hsh : oneSidedMarkovShift (higherBlockRel T m) (e (oneSidedMarkovCons a x ha')) = e x := by
      rw [← higherBlockEquiv_shift, oneSidedMarkovShift_oneSidedMarkovCons]
    have h0 : (e (oneSidedMarkovCons a x ha')).1 1 = (e x).1 0 := by
      have := congrArg (fun y : OneSidedMarkovSpace (higherBlockRel T m) ↦ y.1 0) hsh
      simpa [oneSidedMarkovShift_val_apply] using this
    rw [← h0]; exact (e (oneSidedMarkovCons a x ha')).2 0
  refine Finset.sum_nbij' p q hp_mem hq_mem ?_ ?_ ?_
  · intro u hu; have hu' := (Finset.mem_filter.mp hu).2
    dsimp only [q]; rw [dite_eq_left (Finset.mem_filter.mp (hp_mem u hu)).2]
    apply AdmissibleWord.ext; funext ⟨k, hk⟩; cases k with
    | zero => simp [p, e]
    | succ r => simpa [e, Nat.succ_eq_add_one] using (hu'.1 r hk).symm
  · intro a ha; simp [p, q, dite_eq_left (Finset.mem_filter.mp ha).2, e]
  · intro u hu; have hu' := (Finset.mem_filter.mp hu).2
    have ha : T (p u) (x.1 0) := (Finset.mem_filter.mp (hp_mem u hu)).2
    rw [dite_eq_left hu', dite_eq_left ha]
    have hsymm : (higherBlockEquiv T hm).symm (oneSidedMarkovCons u (e x) hu') =
        oneSidedMarkovCons (p u) x ha := by ext k; cases k <;> simp [p, e]
    simp only [Function.comp_apply]; rw [hsymm]

/-- `higherBlockEquiv` preserves iterates of `sftTransferOp`. -/
theorem sftTransferOp_iterate_higherBlock {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (φ f : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftTransferOp (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm))^[n]
        (f ∘ (higherBlockEquiv T hm).symm) (higherBlockEquiv T hm x) =
      (sftTransferOp T φ)^[n] f x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (sftTransferOp (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm))^[k]
          (f ∘ (higherBlockEquiv T hm).symm) =
        ((sftTransferOp T φ)^[k] f) ∘ (higherBlockEquiv T hm).symm := funext fun y ↦ by
      have hy := ih ((higherBlockEquiv T hm).symm y)
      rwa [(higherBlockEquiv T hm).apply_symm_apply] at hy
    rw [hfun]; exact sftTransferOp_higherBlock hm φ ((sftTransferOp T φ)^[k] f) x

/-- `higherBlockEquiv` preserves `sftPartitionSum`. -/
theorem sftPartitionSum_higherBlock {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) :
    sftPartitionSum (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm) n =
      sftPartitionSum T φ n := by
  rw [sftPartitionSum_def, sftPartitionSum_def]; congr 1; ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(higherBlockEquiv T hm).symm y, ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨higherBlockEquiv T hm x, ?_⟩⟩
  · have h1 := sftTransferOp_iterate_higherBlock hm φ (fun _ ↦ 1) n ((higherBlockEquiv T hm).symm y)
    rw [(higherBlockEquiv T hm).apply_symm_apply] at h1; exact h1.symm.trans hy
  · rw [← hx]; exact sftTransferOp_iterate_higherBlock hm φ (fun _ ↦ 1) n x

/-- `higherBlockEquiv` preserves `sftTopologicalPressure`. -/
theorem sftTopologicalPressure_higherBlock {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (φ : OneSidedMarkovSpace T → ℝ) :
    sftTopologicalPressure (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm) =
      sftTopologicalPressure T φ := by
  rw [sftTopologicalPressure_def, sftTopologicalPressure_def]
  simp_rw [sftPartitionSum_higherBlock hm φ]

/-- Symmetric form of pressure preservation under `higherBlockEquiv`. -/
theorem sftTopologicalPressure_comp_higherBlockEquiv {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (ψ : OneSidedMarkovSpace (higherBlockRel T m) → ℝ) :
    sftTopologicalPressure T (ψ ∘ higherBlockEquiv T hm) =
      sftTopologicalPressure (higherBlockRel T m) ψ := by
  have h := sftTopologicalPressure_higherBlock hm (ψ ∘ higherBlockEquiv T hm)
  rw [show (ψ ∘ higherBlockEquiv T hm) ∘ (higherBlockEquiv T hm).symm = ψ from by ext y; simp] at h
  exact h.symm
end TransferAndPressure

section MeasureAndEntropy
variable {ι : Type*} [TopologicalSpace ι] [MeasurableSpace ι]

/-- Weak-$*$ homeomorphism on Borel probability measures induced by `higherBlockEquiv T hm`. -/
noncomputable def higherBlockProbEquiv [Finite ι] [DiscreteTopology ι] [MeasurableSingletonClass ι]
    (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m) :
    ProbabilityMeasure (OneSidedMarkovSpace T) ≃ₜ
      ProbabilityMeasure (OneSidedMarkovSpace (higherBlockRel T m)) where
  toFun μ := μ.map (higherBlockEquiv T hm)
  invFun ν := ν.map (higherBlockEquiv T hm).symm
  left_inv μ := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_higherBlockEquiv_symm T hm) (measurable_higherBlockEquiv T hm)]
    simp
  right_inv ν := ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_higherBlockEquiv T hm) (measurable_higherBlockEquiv_symm T hm)]
    simp
  continuous_toFun := ProbabilityMeasure.continuous_map (higherBlockEquiv T hm).continuous
  continuous_invFun := ProbabilityMeasure.continuous_map (higherBlockEquiv T hm).symm.continuous

@[simp, grind =] lemma higherBlockProbEquiv_apply [Finite ι] [DiscreteTopology ι]
    [MeasurableSingletonClass ι] (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m)
    (μ : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    higherBlockProbEquiv T hm μ = μ.map (higherBlockEquiv T hm) := rfl
@[simp, grind =] lemma higherBlockProbEquiv_symm_apply [Finite ι] [DiscreteTopology ι]
    [MeasurableSingletonClass ι] (T : ι → ι → Prop) {m : ℕ} (hm : 0 < m)
    (ν : ProbabilityMeasure (OneSidedMarkovSpace (higherBlockRel T m))) :
    (higherBlockProbEquiv T hm).symm ν = ν.map (higherBlockEquiv T hm).symm := rfl

/-- `higherBlockEquiv` preserves shift-invariance of measures. -/
theorem measurePreserving_higherBlock_iff {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (μ : Measure (OneSidedMarkovSpace T)) :
    MeasurePreserving (oneSidedMarkovShift (higherBlockRel T m))
        (μ.map (higherBlockEquiv T hm)) (μ.map (higherBlockEquiv T hm)) ↔
      MeasurePreserving (oneSidedMarkovShift T) μ μ := by
  let e := higherBlockEquiv T hm
  have he_m := measurable_higherBlockEquiv T hm
  have he_symm_m := measurable_higherBlockEquiv_symm T hm
  have hsh_m := measurable_oneSidedMarkovShift T
  have hsh'_m := measurable_oneSidedMarkovShift (higherBlockRel T m)
  refine ⟨fun h ↦ ⟨hsh_m, ?_⟩, fun h ↦ ⟨hsh'_m, ?_⟩⟩
  · have hcomp : oneSidedMarkovShift T = e.symm ∘ oneSidedMarkovShift (higherBlockRel T m) ∘ e :=
      funext fun x ↦ by ext k; simp [e]
    rw [hcomp, ← Measure.map_map he_symm_m (hsh'_m.comp he_m),
      ← Measure.map_map hsh'_m he_m, h.map_eq, Measure.map_map he_symm_m he_m]; simp
  · rw [Measure.map_map hsh'_m he_m,
      show oneSidedMarkovShift (higherBlockRel T m) ∘ e = e ∘ oneSidedMarkovShift T from
        funext fun x ↦ (higherBlockEquiv_shift T hm x).symm,
      ← Measure.map_map he_m hsh_m, h.map_eq]

/-- `higherBlockProbEquiv` preserves `invariantProbMeasures`. -/
theorem mem_invariantProbMeasures_higherBlockProbEquiv_iff [Finite ι] [DiscreteTopology ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    (μ : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    higherBlockProbEquiv T hm μ ∈ invariantProbMeasures (oneSidedMarkovShift (higherBlockRel T m)) ↔
      μ ∈ invariantProbMeasures (oneSidedMarkovShift T) := by
  rw [mem_invariantProbMeasures_iff, mem_invariantProbMeasures_iff,
    higherBlockProbEquiv_apply, ProbabilityMeasure.toMeasure_map]
  exact measurePreserving_higherBlock_iff hm (μ : Measure (OneSidedMarkovSpace T))

/-- `higherBlockEquiv` preserves Kolmogorov–Sinai metric entropy. -/
theorem kolmogorovSinaiEntropy_higherBlock {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    {μ : Measure (OneSidedMarkovSpace T)} (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (higherBlockRel T m))
        (μ.map (higherBlockEquiv T hm)) =
      MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ := by
  have he_mp : MeasurePreserving (higherBlockMeasurableEquiv T hm) μ
      (μ.map (higherBlockEquiv T hm)) := ⟨measurable_higherBlockEquiv T hm, rfl⟩
  exact (hμ.kolmogorovSinaiEntropy_congr_equiv ((measurePreserving_higherBlock_iff hm μ).mpr hμ)
    he_mp (higherBlockEquiv_shift T hm)).symm

/-- `higherBlockEquiv` preserves `measureFreeEnergy`. -/
theorem measureFreeEnergy_higherBlock {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    {μ : Measure (OneSidedMarkovSpace T)} (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (φ : OneSidedMarkovSpace T → ℝ) :
    measureFreeEnergy (oneSidedMarkovShift (higherBlockRel T m))
        (φ ∘ (higherBlockEquiv T hm).symm) (μ.map (higherBlockEquiv T hm)) =
      measureFreeEnergy (oneSidedMarkovShift T) φ μ := by
  rw [measureFreeEnergy_def, measureFreeEnergy_def, kolmogorovSinaiEntropy_higherBlock hm hμ]
  congr 1; have he : (⇑(higherBlockEquiv T hm)) = ⇑(higherBlockMeasurableEquiv T hm) := rfl; rw [he]
  simpa using MeasureTheory.integral_map_equiv (μ := μ) (higherBlockMeasurableEquiv T hm)
    (φ ∘ (higherBlockEquiv T hm).symm)

/-- `higherBlockEquiv` preserves equilibrium measures. -/
theorem isEquilibrium_higherBlock_iff [Fintype ι] {T : ι → ι → Prop} {m : ℕ} (hm : 0 < m)
    {μ : Measure (OneSidedMarkovSpace T)} (φ : OneSidedMarkovSpace T → ℝ) :
    (MeasurePreserving (oneSidedMarkovShift (higherBlockRel T m))
        (μ.map (higherBlockEquiv T hm)) (μ.map (higherBlockEquiv T hm)) ∧
      measureFreeEnergy (oneSidedMarkovShift (higherBlockRel T m))
        (φ ∘ (higherBlockEquiv T hm).symm) (μ.map (higherBlockEquiv T hm)) =
        sftTopologicalPressure (higherBlockRel T m) (φ ∘ (higherBlockEquiv T hm).symm)) ↔
      (MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
        measureFreeEnergy (oneSidedMarkovShift T) φ μ = sftTopologicalPressure T φ) := by
  rw [measurePreserving_higherBlock_iff hm μ, sftTopologicalPressure_higherBlock hm φ]
  refine ⟨fun ⟨hmp, hfe⟩ ↦ ⟨hmp, ?_⟩, fun ⟨hmp, hfe⟩ ↦ ⟨hmp, ?_⟩⟩
  · rwa [measureFreeEnergy_higherBlock hm hmp φ] at hfe
  · rwa [measureFreeEnergy_higherBlock hm hmp φ]
end MeasureAndEntropy

section MixingEquilibriumStates
variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : ι → ι → Prop}
  [Nonempty (OneSidedMarkovSpace T)]

/-- Variational upper bound for locally constant potentials on topologically mixing SFTs. -/
theorem measureFreeEnergy_le_sftTopologicalPressure_of_isTopologicallyMixing
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ)
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    measureFreeEnergy (oneSidedMarkovShift T) φ μ ≤ sftTopologicalPressure T φ := by
  classical
  have hprim := isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix zero_lt_one
  have hφ' := (isLocallyConstantPotential_comp_higherBlockEquiv_symm zero_lt_one
    hφ).isOneSidedHolder (by norm_num : (0 : ℝ) < 1 / 2)
  have hprob : IsProbabilityMeasure (μ.map (higherBlockEquiv T zero_lt_one)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_higherBlockEquiv T zero_lt_one).aemeasurable).mpr inferInstance
  have hle := measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hφ'
    ((measurePreserving_higherBlock_iff zero_lt_one μ).mpr hμ)
  rwa [measureFreeEnergy_higherBlock zero_lt_one hμ φ,
    sftTopologicalPressure_higherBlock zero_lt_one φ] at hle

/-- **Existence and uniqueness of the equilibrium measure** for any locally constant potential
on a nonempty topologically mixing one-sided SFT. -/
theorem existsUnique_equilibriumMeasure_of_isTopologicallyMixing
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    ∃! ν : Measure (OneSidedMarkovSpace T),
      IsProbabilityMeasure ν ∧ MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
        measureFreeEnergy (oneSidedMarkovShift T) φ ν = sftTopologicalPressure T φ := by
  classical
  let e := higherBlockEquiv T zero_lt_one
  have hprim := isPrimitive_higherBlockRel_of_isTopologicallyMixing hmix zero_lt_one
  have hφ' := (isLocallyConstantPotential_comp_higherBlockEquiv_symm zero_lt_one
    hφ).isOneSidedHolder (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ν', ⟨hν'_prob, hν'_mp, hν'_fe⟩, hν'_uniq⟩ :=
    existsUnique_oneSided_equilibrium hprim (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hφ'
  let ν : Measure (OneSidedMarkovSpace T) := ν'.map e.symm
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_higherBlockEquiv_symm T zero_lt_one).aemeasurable).mpr inferInstance
  have hν_map : ν.map e = ν' := by
    dsimp only [ν]
    rw [Measure.map_map (measurable_higherBlockEquiv T zero_lt_one)
      (measurable_higherBlockEquiv_symm T zero_lt_one)]; simp
  have hν_eq : MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
      measureFreeEnergy (oneSidedMarkovShift T) φ ν = sftTopologicalPressure T φ := by
    rw [← isEquilibrium_higherBlock_iff zero_lt_one φ, hν_map]; exact ⟨hν'_mp, hν'_fe⟩
  refine ⟨ν, ⟨hν_prob, hν_eq.1, hν_eq.2⟩, fun μ ⟨_, hμ_mp, hμ_fe⟩ ↦ ?_⟩
  have hμ'_prob : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_higherBlockEquiv T zero_lt_one).aemeasurable).mpr inferInstance
  have hμ'_eq := (isEquilibrium_higherBlock_iff zero_lt_one φ).mpr ⟨hμ_mp, hμ_fe⟩
  have heq : μ.map e = ν' := hν'_uniq (μ.map e) ⟨hμ'_prob, hμ'_eq.1, hμ'_eq.2⟩
  calc μ = μ.map (e.symm ∘ e) := by simp [e]
    _ = (μ.map e).map e.symm :=
      (Measure.map_map (measurable_higherBlockEquiv_symm T zero_lt_one)
        (measurable_higherBlockEquiv T zero_lt_one)).symm
    _ = ν := by rw [heq]

/-- `ProbabilityMeasure` form of `existsUnique_equilibriumMeasure_of_isTopologicallyMixing`. -/
theorem existsUnique_probEquilibriumMeasure_of_isTopologicallyMixing
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    ∃! ν : ProbabilityMeasure (OneSidedMarkovSpace T),
      ν ∈ invariantProbMeasures (oneSidedMarkovShift T) ∧
        measureFreeEnergy (oneSidedMarkovShift T) φ (ν : Measure (OneSidedMarkovSpace T)) =
          sftTopologicalPressure T φ := by
  obtain ⟨ν, ⟨hν_prob, hν_mp, hν_fe⟩, hν_uniq⟩ :=
    existsUnique_equilibriumMeasure_of_isTopologicallyMixing hmix hφ
  exact ⟨⟨ν, hν_prob⟩, ⟨hν_mp, hν_fe⟩, fun μ ⟨hμ_mp, hμ_fe⟩ ↦
    ProbabilityMeasure.toMeasure_injective (hν_uniq μ ⟨μ.prop, hμ_mp, hμ_fe⟩)⟩

/-- **Variational principle** for locally constant potentials on nonempty topologically mixing
one-sided SFTs. -/
theorem sftTopologicalPressure_eq_sSup_measureFreeEnergy_of_isTopologicallyMixing
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    sftTopologicalPressure T φ =
      sSup {r : ℝ | ∃ μ : Measure (OneSidedMarkovSpace T),
        IsProbabilityMeasure μ ∧ MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
          r = measureFreeEnergy (oneSidedMarkovShift T) φ μ} := by
  obtain ⟨ν, ⟨hν_prob, hν_mp, hν_fe⟩, _⟩ :=
    existsUnique_equilibriumMeasure_of_isTopologicallyMixing hmix hφ
  refine le_antisymm (le_csSup ⟨sftTopologicalPressure T φ, by
      rintro _ ⟨μ, _, hμ, rfl⟩
      exact measureFreeEnergy_le_sftTopologicalPressure_of_isTopologicallyMixing hmix hφ hμ⟩
    ⟨ν, hν_prob, hν_mp, hν_fe.symm⟩)
    (csSup_le ⟨_, ν, hν_prob, hν_mp, hν_fe.symm⟩ fun _ ⟨μ, _, hμ, hr⟩ ↦
      hr ▸ measureFreeEnergy_le_sftTopologicalPressure_of_isTopologicallyMixing hmix hφ hμ)

/-- `invariantProbMeasures` form of the variational principle on topologically mixing SFTs. -/
theorem sftTopologicalPressure_eq_sSup_invariantProbMeasures_of_isTopologicallyMixing
    (hmix : IsTopologicallyMixing (oneSidedMarkovShift T))
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsLocallyConstantPotential T φ) :
    sftTopologicalPressure T φ =
      sSup ((fun μ : ProbabilityMeasure (OneSidedMarkovSpace T) ↦
        measureFreeEnergy (oneSidedMarkovShift T) φ (μ : Measure (OneSidedMarkovSpace T))) ''
          invariantProbMeasures (oneSidedMarkovShift T)) := by
  rw [sftTopologicalPressure_eq_sSup_measureFreeEnergy_of_isTopologicallyMixing hmix hφ]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_invariantProbMeasures_iff]
  exact ⟨fun ⟨μ, hprob, hmp, hr⟩ ↦ ⟨⟨μ, hprob⟩, hmp, hr.symm⟩,
    fun ⟨μ, hmp, hr⟩ ↦ ⟨μ, μ.prop, hmp, hr.symm⟩⟩
end MixingEquilibriumStates

end ConjugacyThermodynamicFormalism

end Papers.arxiv_2610_19990
