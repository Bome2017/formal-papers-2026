module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import Papers.arxiv_2601_19058.ErgodicMeasuresY
public import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Subshift Prefix Cylinders and Kolmogorov–Sinai Entropy Generators

This module establishes prefix cylinder partitions and one-sided and two-sided Kolmogorov–Sinai
generator theorems on arbitrary shift spaces $\Lambda \subseteq A^G$ ($G = \mathbb{N}$ and
$G = \mathbb{Z}$) over any finite discrete alphabet $A$, supporting Theorem 2.4 (`\label{wsmb}`)
and Theorem 1.1 (`\label{thm1}`) of Arantha Ranu, *Failure of the Gibbs inequality for continuous
potentials* (`arXiv:2601.19058`):

1. **Prefix cylinders and full-shift bridge**: `prefixWord`, `subshiftPrefixCyl`,
   `topFullShiftUniformEquiv`, `topFullShiftMeasurableEquiv`, `topologicalPressure_top_subshift_eq`,
   `birkhoffSum_top_subshift_eq`, and `measureReal_subshiftPrefixCyl_top_eq`.
2. **Coordinate partitions and dynamical refinements**: `subshiftZeroPartition`,
   `dynamicalRefinement_subshiftZeroPartition_eq_ofFibers`, and
   `subshiftPrefixCyl_mem_dynamicalRefinement`.
3. **Kolmogorov–Sinai generator identities on general subshifts**:
   `kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy` (one-sided subshifts
   `Λ : Subshift A ℕ`), `kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy` (two-sided
   subshifts `Λ : Subshift A ℤ`), and the `(Z, σ)` specialization
   `kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy`.

## Main declarations

- `Papers.arxiv_2601_19058.subshiftPrefixCyl`,
- `Papers.arxiv_2601_19058.subshiftZeroPartition`,
- `Papers.arxiv_2601_19058.kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy`,
- `Papers.arxiv_2601_19058.kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy`,
- `Papers.arxiv_2601_19058.kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy`.

## Source correspondence

Corresponds to Section 1 (Definition 1.1, Theorem `\label{thm1}`), Section 2 (`\label{prelim}`),
and Section 6 (`\label{a.e.}`) of `main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology Uniformity symmDiff

namespace Papers.arxiv_2601_19058

/-! ### 1. Prefix Cylinders on Subshifts and Full-Shift Equivalence -/

/-- The prefix word $z_0 z_1 \dots z_{n-1}$ of length $n$ of a configuration $z \in Z$. -/
def prefixWord (n : ℕ) (z : FullShiftSpace) : List Bool :=
  List.ofFn fun i : Fin n ↦ z (i.1 : ℤ)

theorem prefixWord_def (n : ℕ) (z : FullShiftSpace) :
    prefixWord n z = List.ofFn fun i : Fin n ↦ z (i.1 : ℤ) := rfl

@[simp]
theorem prefixWord_getElem (n : ℕ) (z : FullShiftSpace) (i : ℕ)
    (hi : i < (prefixWord n z).length) :
    (prefixWord n z)[i] = z (i : ℤ) := by
  simp [prefixWord]

@[simp]
theorem length_prefixWord (n : ℕ) (z : FullShiftSpace) : (prefixWord n z).length = n :=
  List.length_ofFn

theorem mem_wordCyl_prefixWord_self (n : ℕ) (z : FullShiftSpace) :
    z ∈ wordCyl (prefixWord n z) := by
  intro i hi
  simp [prefixWord]

theorem wordCyl_prefixWord_eq_iff {n : ℕ} {z z' : FullShiftSpace} :
    wordCyl (prefixWord n z) = wordCyl (prefixWord n z') ↔
      ∀ i : ℕ, i < n → z (i : ℤ) = z' (i : ℤ) := by
  refine ⟨fun heq i hi ↦ ?_, fun hall ↦ ?_⟩
  · have hmem : z ∈ wordCyl (prefixWord n z') := heq ▸ mem_wordCyl_prefixWord_self n z
    have h1 := hmem i (by simpa using hi)
    simpa [prefixWord] using h1
  · congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hi' : i < n := by simpa using hi1
    simp [prefixWord, hall i hi']

/-- The $n$-cylinder $[z_0 \dots z_{n-1}]_\Lambda = \{w \in \Lambda : \forall i < n,\, w_i = z_i\}$
containing $z \in \Lambda$ in a shift space $\Lambda \subseteq A^G$ ($G = \mathbb{Z}$ or
$G = \mathbb{N}$). -/
def subshiftPrefixCyl {A G : Type*} [TopologicalSpace A] [AddMonoidWithOne G]
    (Λ : Subshift A G) (n : ℕ) (z : Λ) : Set Λ :=
  {w : Λ | ∀ i : ℕ, i < n → w.1 (i : G) = z.1 (i : G)}

theorem subshiftPrefixCyl_def {A G : Type*} [TopologicalSpace A] [AddMonoidWithOne G]
    (Λ : Subshift A G) (n : ℕ) (z : Λ) :
    subshiftPrefixCyl Λ n z = {w : Λ | ∀ i : ℕ, i < n → w.1 (i : G) = z.1 (i : G)} := rfl

@[simp, grind =]
theorem mem_subshiftPrefixCyl_iff {A G : Type*} [TopologicalSpace A] [AddMonoidWithOne G]
    {Λ : Subshift A G} {n : ℕ} {z w : Λ} :
    w ∈ subshiftPrefixCyl Λ n z ↔ ∀ i : ℕ, i < n → w.1 (i : G) = z.1 (i : G) := Iff.rfl

theorem mem_subshiftPrefixCyl_self {A G : Type*} [TopologicalSpace A] [AddMonoidWithOne G]
    (Λ : Subshift A G) (n : ℕ) (z : Λ) : z ∈ subshiftPrefixCyl Λ n z :=
  fun _ _ ↦ rfl

@[simp]
theorem subshiftPrefixCyl_zero {A G : Type*} [TopologicalSpace A] [AddMonoidWithOne G]
    (Λ : Subshift A G) (z : Λ) : subshiftPrefixCyl Λ 0 z = Set.univ := by
  ext w; simp

theorem measurableSet_subshiftPrefixCyl {A G : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [AddMonoidWithOne G]
    (Λ : Subshift A G) (n : ℕ) (z : Λ) : MeasurableSet (subshiftPrefixCyl Λ n z) := by
  have heq : subshiftPrefixCyl Λ n z =
      ⋂ i : Fin n, (fun w : Λ ↦ w.1 (i.1 : G)) ⁻¹' {z.1 (i.1 : G)} := by
    ext w
    simp only [mem_subshiftPrefixCyl_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    ((measurable_pi_apply (i.1 : G)).comp measurable_subtype_coe) (measurableSet_singleton _)

/-- Canonical uniform equivalence identifying `(⊤ : Subshift Bool ℤ)` with `FullShiftSpace`. -/
def topFullShiftUniformEquiv : (⊤ : Subshift Bool ℤ) ≃ᵤ FullShiftSpace where
  toEquiv := Equiv.Set.univ FullShiftSpace
  uniformContinuous_toFun := uniformContinuous_subtype_val
  uniformContinuous_invFun := uniformContinuous_id.subtype_mk _

/-- Canonical measurable equivalence identifying `(⊤ : Subshift Bool ℤ)` with `FullShiftSpace`. -/
def topFullShiftMeasurableEquiv : (⊤ : Subshift Bool ℤ) ≃ᵐ FullShiftSpace :=
  MeasurableEquiv.Set.univ FullShiftSpace

@[simp]
theorem topFullShiftUniformEquiv_apply (z : (⊤ : Subshift Bool ℤ)) :
    topFullShiftUniformEquiv z = z.1 := rfl

@[simp]
theorem topFullShiftMeasurableEquiv_apply (z : (⊤ : Subshift Bool ℤ)) :
    topFullShiftMeasurableEquiv z = z.1 := rfl

@[simp]
theorem topFullShiftMeasurableEquiv_symm_apply (z : FullShiftSpace) :
    topFullShiftMeasurableEquiv.symm z = ⟨z, trivial⟩ := rfl

theorem semiconj_subtype_val_topFullShift :
    Function.Semiconj (Subtype.val : (⊤ : Subshift Bool ℤ) → FullShiftSpace)
      ((⊤ : Subshift Bool ℤ).restrictShift (1 : ℤ)) fullShiftMap := by
  intro z
  ext k
  simp [Subshift.coe_restrictShift, fullShiftMap_apply, shift_apply, add_comm]

theorem topologicalPressure_top_subshift_eq (ψ : FullShiftSpace → ℝ) :
    Dynamics.topologicalPressure ((⊤ : Subshift Bool ℤ).restrictShift (1 : ℤ))
        (ψ ∘ Subtype.val) Set.univ =
      Dynamics.topologicalPressure fullShiftMap ψ Set.univ := by
  have hsemi : Function.Semiconj topFullShiftUniformEquiv
      ((⊤ : Subshift Bool ℤ).restrictShift (1 : ℤ)) fullShiftMap :=
    semiconj_subtype_val_topFullShift
  have h := topFullShiftUniformEquiv.topologicalPressure_image hsemi ψ Set.univ
  have himg : (topFullShiftUniformEquiv : (⊤ : Subshift Bool ℤ) → FullShiftSpace) '' Set.univ =
      Set.univ := by
    ext w
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨w, trivial⟩, trivial, rfl⟩⟩
  rw [himg] at h
  exact h.symm

theorem birkhoffSum_top_subshift_eq (ψ : FullShiftSpace → ℝ) (n : ℕ) (z : FullShiftSpace) :
    birkhoffSum ((⊤ : Subshift Bool ℤ).restrictShift (1 : ℤ)) (ψ ∘ Subtype.val) n
        ⟨z, trivial⟩ =
      birkhoffSum fullShiftMap ψ n z := by
  unfold birkhoffSum
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hit := semiconj_subtype_val_topFullShift.iterate_right k ⟨z, trivial⟩
  exact congrArg ψ hit

theorem measureReal_subshiftPrefixCyl_top_eq (η : Measure FullShiftSpace) (n : ℕ)
    (z : FullShiftSpace) :
    (η.map topFullShiftMeasurableEquiv.symm).real
        (subshiftPrefixCyl (⊤ : Subshift Bool ℤ) n ⟨z, trivial⟩) =
      η.real (wordCyl (prefixWord n z)) := by
  rw [Measure.real, Measure.real,
    topFullShiftMeasurableEquiv.symm.map_apply (subshiftPrefixCyl _ n _)]
  congr 2
  ext w
  simp only [Set.mem_preimage, topFullShiftMeasurableEquiv_symm_apply, mem_subshiftPrefixCyl_iff,
    mem_wordCyl_iff, length_prefixWord]
  exact forall₂_congr fun i hi ↦ by simp [prefixWord_getElem n z i (by simpa using hi)]

/-! ### 2. Coordinate Partitions and Generator Entropy on General Subshifts -/

private lemma preimage_ofFibers {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (Finpartition.ofFibers g).preimage f = Finpartition.ofFibers (g ∘ f) := by
  ext B
  simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts,
    Function.comp_apply]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma ofFibers_inf {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (g₁ : X → κ₁) (g₂ : X → κ₂) :
    Finpartition.ofFibers g₁ ⊓ Finpartition.ofFibers g₂ =
      Finpartition.ofFibers fun x ↦ (g₁ x, g₂ x) := by
  ext C
  simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, Finpartition.mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, _, _,
    ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, by rw [← h]; ext z; simp [Prod.ext_iff]⟩⟩
  rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx₁, hx₂⟩ := Set.nonempty_iff_ne_empty.mpr hC
  exact ⟨x, by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
    ext z; simp [hx₁, hx₂]⟩

private lemma ofFibers_congr_iff {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {g₁ : X → κ₁} {g₂ : X → κ₂} (h : ∀ x y : X, g₁ x = g₁ y ↔ g₂ x = g₂ y) :
    Finpartition.ofFibers g₁ = Finpartition.ofFibers g₂ := by
  ext C
  simp only [Finpartition.mem_ofFibers_parts]
  refine exists_congr fun x ↦ ?_
  have hpre : g₁ ⁻¹' {g₁ x} = g₂ ⁻¹' {g₂ x} := by
    ext y; simp [h y x]
  rw [hpre]

private lemma ofFibers_le_of_comp {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (g : X → κ₁) (π : κ₁ → κ₂) :
    Finpartition.ofFibers g ≤ Finpartition.ofFibers (π ∘ g) := by
  intro C hC
  obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  refine ⟨(π ∘ g) ⁻¹' {(π ∘ g) x}, Finpartition.mem_ofFibers_parts.mpr ⟨x, rfl⟩, ?_⟩
  intro y hy
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hy ⊢
  rw [hy]

private lemma generateFrom_parts_mono_of_le {Ω : Type*}
    {Q P : Finpartition (Set.univ : Set Ω)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) := by
  classical
  refine MeasurableSpace.generateFrom_le fun B hB ↦ ?_
  have hBeq : B = ⋃ C ∈ Q.parts.filter (· ⊆ B), C := by
    ext x
    simp only [Finset.mem_filter, Set.mem_iUnion, exists_prop]
    refine ⟨fun hxB ↦ ?_, fun ⟨C, ⟨_, hCB⟩, hxC⟩ ↦ hCB hxC⟩
    have hsup : (⋃ C ∈ Q.parts, C) = Set.univ := by simpa [sup_id_set_eq_sUnion] using Q.sup_parts
    obtain ⟨C, hCQ, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    obtain ⟨B', hB', hCB'⟩ := hQP hCQ
    have hBB' : B = B' := by_contra fun hne ↦
      Set.disjoint_left.mp (P.disjoint hB hB' hne) hxB (hCB' hxC)
    exact ⟨C, ⟨hCQ, hBB' ▸ hCB'⟩, hxC⟩
  rw [hBeq]
  exact Finset.measurableSet_biUnion _ fun C hC ↦
    MeasurableSpace.measurableSet_generateFrom (Finset.mem_filter.mp hC).1

theorem measurable_subshiftRestrictShift {A G : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [AddMonoid G] (Λ : Subshift A G) (g : G) :
    Measurable (Λ.restrictShift g) :=
  (measurable_pi_iff.mpr fun h ↦
    (measurable_pi_apply (g + h)).comp measurable_subtype_coe :
      Measurable fun (z : Λ) (h : G) ↦ z.1 (g + h)).subtype_mk

/-- The time-zero coordinate partition $\{[a]_\Lambda \neq \emptyset : a \in A\}$ of a subshift
$\Lambda \subseteq A^G$ over a finite alphabet $A$. -/
noncomputable def subshiftZeroPartition {A G : Type*} [TopologicalSpace A] [Finite A]
    [AddMonoidWithOne G] (Λ : Subshift A G) : Finpartition (Set.univ : Set Λ) :=
  Finpartition.ofFibers fun z : Λ ↦ z.1 0

theorem measurableSet_of_mem_subshiftZeroPartition {A G : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] [AddMonoidWithOne G]
    {Λ : Subshift A G} {C : Set Λ} (hC : C ∈ (subshiftZeroPartition Λ).parts) :
    MeasurableSet C :=
  Finpartition.measurableSet_of_mem_ofFibers
    ((measurable_pi_apply (0 : G)).comp measurable_subtype_coe) hC

theorem coe_restrictShift_one_iterate {A G : Type*} [TopologicalSpace A]
    [AddCommMonoidWithOne G] (Λ : Subshift A G) (i : ℕ) (z : Λ) (g : G) :
    (((Λ.restrictShift 1)^[i] z : Λ) : G → A) g = z.1 (g + (i : G)) := by
  induction i generalizing z g with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, Subshift.coe_restrictShift, shift_apply]
    refine congrArg z.1 ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : G) (g + (i : G)), add_assoc]

theorem dynamicalRefinement_subshiftZeroPartition_eq_ofFibers {A G : Type*} [TopologicalSpace A]
    [Finite A] [AddCommMonoidWithOne G] (Λ : Subshift A G) (n : ℕ) :
    (subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift 1) n =
      Finpartition.ofFibers fun (z : Λ) (i : Fin n) ↦ z.1 (i.1 : G) := by
  induction n with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero]
    ext C
    by_cases hne : Nonempty Λ
    · obtain ⟨z₀⟩ := hne
      have huniv : (Set.univ : Set Λ) ≠ ⊥ :=
        Set.bot_eq_empty ▸ Set.nonempty_iff_ne_empty.mp ⟨z₀, trivial⟩
      rw [Finpartition.parts_top huniv, Finset.mem_singleton, Finpartition.mem_ofFibers_parts]
      refine ⟨fun hC ↦ ⟨z₀, ?_⟩, fun ⟨z, hz⟩ ↦ ?_⟩
      · rw [hC]
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact funext fun i ↦ Fin.elim0 i
      · rw [← hz]
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact funext fun i ↦ Fin.elim0 i
    · rw [not_nonempty_iff] at hne
      refine ⟨fun hC ↦ False.elim ((⊤ : Finpartition (Set.univ : Set Λ)).ne_bot hC
        (Set.eq_empty_of_isEmpty C)), ?_⟩
      rw [Finpartition.mem_ofFibers_parts]
      rintro ⟨z, _⟩
      exact isEmptyElim z
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, preimage_ofFibers, subshiftZeroPartition,
      ofFibers_inf]
    refine ofFibers_congr_iff fun w z ↦ ?_
    simp only [Prod.mk.injEq, Function.comp_apply, funext_iff, Subshift.coe_restrictShift,
      shift_apply]
    refine ⟨fun ⟨h0, hsucc⟩ i ↦ ?_, fun hall ↦ ⟨by simpa using hall 0, fun i ↦ ?_⟩⟩
    · refine Fin.cases (by simpa using h0) (fun j ↦ ?_) i
      have hj := hsucc j
      simpa [Nat.cast_add, Nat.cast_one, add_comm (1 : G)] using hj
    · have hj := hall i.succ
      simpa [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_comm (1 : G)] using hj

theorem subshiftPrefixCyl_mem_dynamicalRefinement {A G : Type*} [TopologicalSpace A]
    [Finite A] [AddCommMonoidWithOne G] (Λ : Subshift A G) (n : ℕ) (z : Λ) :
    subshiftPrefixCyl Λ n z ∈
      ((subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift 1) n).parts := by
  rw [dynamicalRefinement_subshiftZeroPartition_eq_ofFibers, Finpartition.mem_ofFibers_parts]
  refine ⟨z, ?_⟩
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, mem_subshiftPrefixCyl_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- For any one-sided subshift $\Lambda \subseteq A^{\mathbb{N}}$ over a finite discrete-measurable
alphabet $A$, the time-zero coordinate partition is a Kolmogorov–Sinai generator for every
shift-invariant probability measure $\eta$ on $\Lambda$. -/
theorem kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy {A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A]
    (Λ : Subshift A ℕ) {η : Measure Λ} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving (Λ.restrictShift 1) η η) :
    kolmogorovSinaiEntropy (Λ.restrictShift 1) η =
      ENNReal.ofReal (dynamicalPartitionEntropy (Λ.restrictShift 1) η (subshiftZeroPartition Λ)) :=
  hmp.kolmogorovSinaiEntropy_eq_of_generateFrom_eq <| by
    let mGen := MeasurableSpace.generateFrom
      (⋃ j : ℕ, (((subshiftZeroPartition Λ).preimage ((Λ.restrictShift 1)^[j])).parts :
        Set (Set Λ)))
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun C hC ↦ ?_)
    · change MeasurableSpace.comap (Subtype.val : Λ → ℕ → A) MeasurableSpace.pi ≤ mGen
      rw [MeasurableSpace.comap_le_iff_le_map]
      change MeasurableSpace.pi ≤ MeasurableSpace.map (Subtype.val : Λ → ℕ → A) mGen
      rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨j, s, _, rfl⟩
      change MeasurableSet[mGen] ((fun z : Λ ↦ z.1 j) ⁻¹' s)
      have hs_eq : (fun z : Λ ↦ z.1 j) ⁻¹' s =
          ⋃ a ∈ s.toFinite.toFinset, (fun z : Λ ↦ z.1 j) ⁻¹' {a} := by
        ext z; simp
      rw [hs_eq]
      refine Finset.measurableSet_biUnion _ fun a _ ↦ ?_
      rcases Set.eq_empty_or_nonempty ((fun z : Λ ↦ z.1 j) ⁻¹' {a}) with hemp | ⟨z₀, hz₀⟩
      · rw [hemp]; exact @MeasurableSet.empty Λ mGen
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
        refine MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        rw [Finset.mem_coe, subshiftZeroPartition, preimage_ofFibers,
          Finpartition.mem_ofFibers_parts]
        refine ⟨z₀, ?_⟩
        ext w
        simp [Function.comp_apply, coe_restrictShift_one_iterate, hz₀]
    · obtain ⟨j, hCj⟩ := Set.mem_iUnion.mp hC
      obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hCj
      exact (measurableSet_of_mem_subshiftZeroPartition hD).preimage
        ((measurable_subshiftRestrictShift Λ 1).iterate j)

theorem kolmogorovSinaiEntropy_subshiftNat_ne_top {A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A]
    (Λ : Subshift A ℕ) {η : Measure Λ} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving (Λ.restrictShift 1) η η) :
    kolmogorovSinaiEntropy (Λ.restrictShift 1) η ≠ ⊤ := by
  rw [kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy Λ hmp]
  exact ENNReal.coe_ne_top

/-- Symmetric cylinder partition of a two-sided subshift $\Lambda \subseteq A^{\mathbb{Z}}$ on the
window $[-m, m]$. -/
noncomputable def symmSubshiftPartition {A : Type*} [TopologicalSpace A] [Finite A]
    (Λ : Subshift A ℤ) (m : ℕ) : Finpartition (Set.univ : Set Λ) :=
  ((subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift (1 : ℤ)) (2 * m + 1)).preimage
    (Λ.restrictShift (-(m : ℤ)))

theorem symmSubshiftPartition_eq_ofFibers {A : Type*} [TopologicalSpace A] [Finite A]
    (Λ : Subshift A ℤ) (m : ℕ) :
    symmSubshiftPartition Λ m =
      Finpartition.ofFibers fun (z : Λ) (k : Fin (2 * m + 1)) ↦ z.1 (-(m : ℤ) + (k.1 : ℤ)) := by
  rw [symmSubshiftPartition, dynamicalRefinement_subshiftZeroPartition_eq_ofFibers,
    preimage_ofFibers]
  rfl

theorem measurableSet_of_mem_symmSubshiftPartition {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] {Λ : Subshift A ℤ} {m : ℕ}
    {C : Set Λ} (hC : C ∈ (symmSubshiftPartition Λ m).parts) : MeasurableSet C := by
  obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
  exact (Finpartition.measurableSet_of_mem_dynamicalRefinement
    (fun _ ↦ measurableSet_of_mem_subshiftZeroPartition)
    (measurable_subshiftRestrictShift Λ 1) (2 * m + 1) hD).preimage
    (measurable_subshiftRestrictShift Λ (-(m : ℤ)))

private lemma restrictShift_natCast_eq_iterate {A : Type*} [TopologicalSpace A]
    (Λ : Subshift A ℤ) (m : ℕ) :
    Λ.restrictShift (m : ℤ) = (Λ.restrictShift (1 : ℤ))^[m] := by
  induction m with
  | zero =>
    ext z k
    simp
  | succ m ih =>
    ext z k
    rw [Function.iterate_succ_apply', ← ih]
    simp only [Subshift.coe_restrictShift, shift_apply, Nat.cast_add, Nat.cast_one]
    exact congrArg z.1 (by ring)

theorem dynamicalPartitionEntropy_symmSubshiftPartition {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] {Λ : Subshift A ℤ}
    {η : Measure Λ} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving (Λ.restrictShift (1 : ℤ)) η η) (m : ℕ) :
    dynamicalPartitionEntropy (Λ.restrictShift (1 : ℤ)) η (symmSubshiftPartition Λ m) =
      dynamicalPartitionEntropy (Λ.restrictShift (1 : ℤ)) η (subshiftZeroPartition Λ) := by
  have hmp_pos : MeasurePreserving (Λ.restrictShift (m : ℤ)) η η := by
    rw [restrictShift_natCast_eq_iterate]
    exact hmp.iterate m
  have hmp_neg : MeasurePreserving (Λ.restrictShift (-(m : ℤ))) η η := by
    refine ⟨measurable_subshiftRestrictShift Λ (-(m : ℤ)), Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply (measurable_subshiftRestrictShift Λ (-(m : ℤ))) hs,
      ← hmp_pos.measure_preimage
        (hs.preimage (measurable_subshiftRestrictShift Λ (-(m : ℤ)))).nullMeasurableSet]
    congr 1
    ext z
    simp [← Subshift.restrictShift_add]
  have hsemi : Function.Semiconj (Λ.restrictShift (1 : ℤ))
      (Λ.restrictShift (-(m : ℤ))) (Λ.restrictShift (-(m : ℤ))) := by
    intro z
    rw [← Subshift.restrictShift_add, ← Subshift.restrictShift_add, add_comm]
  have hpre_dyn : ∀ n : ℕ,
      (symmSubshiftPartition Λ m).dynamicalRefinement (Λ.restrictShift 1) n =
        (((subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift 1)
          (2 * m + 1)).dynamicalRefinement (Λ.restrictShift 1) n).preimage
          (Λ.restrictShift (-(m : ℤ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      nth_rw 1 [Finpartition.dynamicalRefinement_succ]
      rw [ih, ← Finpartition.preimage_comp, ← hsemi.comp_eq, Finpartition.preimage_comp,
        symmSubshiftPartition, ← Finpartition.preimage_inf]
      rfl
  have h1 : dynamicalPartitionEntropy (Λ.restrictShift 1) η (symmSubshiftPartition Λ m) =
      dynamicalPartitionEntropy (Λ.restrictShift 1) η
        ((subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift 1) (2 * m + 1)) := by
    rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
    congr 1
    ext r
    simp only [Set.mem_image]
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    rw [hpre_dyn n, hmp_neg.partitionEntropy_preimage
      (fun _ hB ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
        (fun _ hC ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
          (fun _ hD ↦ measurableSet_of_mem_subshiftZeroPartition hD) hmp.measurable _ hC)
        hmp.measurable n hB)]
  rw [h1, hmp.dynamicalPartitionEntropy_dynamicalRefinement
    (fun _ ↦ measurableSet_of_mem_subshiftZeroPartition) (by omega)]

private noncomputable def condPartTerm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (Q : Finpartition (Set.univ : Set Ω)) : ℝ :=
  ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B)

private lemma condPartitionEntropy_eq_sum_condPartTerm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q = ∑ A ∈ P.parts, condPartTerm μ A Q := by
  classical
  have hsum_inf : ∑ C ∈ (P ⊓ Q).parts, Real.negMulLog (μ.real C) =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, Real.negMulLog (μ.real (A ∩ B)) := by
    let S := (P.parts ×ˢ Q.parts).filter fun p ↦ p.1 ∩ p.2 ≠ ∅
    have herase : (P ⊓ Q).parts = S.image fun p ↦ p.1 ∩ p.2 := by
      ext C
      simp only [S, Finpartition.parts_inf, Set.bot_eq_empty, Finset.mem_erase, Finset.mem_image,
        Finset.mem_filter]
      exact ⟨fun ⟨hC, p, hp, hEq⟩ ↦ ⟨p, ⟨hp, hEq ▸ hC⟩, hEq⟩,
        fun ⟨p, ⟨hp, hne⟩, hEq⟩ ↦ ⟨hEq ▸ hne, p, hp, hEq⟩⟩
    rw [herase, Finset.sum_image, Finset.sum_filter, Finset.sum_product]
    · refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      split_ifs with hne
      · rfl
      · push Not at hne
        rw [hne, measureReal_empty, Real.negMulLog_zero]
    · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ h12
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr h₁.2
      have hx12 : x ∈ A₂ ∩ B₂ := by
        change x ∈ (fun p : Set Ω × Set Ω ↦ p.1 ∩ p.2) (A₂, B₂)
        rw [← h12]
        exact ⟨hx1, hx2⟩
      exact Prod.ext
        (by_contra fun hne ↦ Set.disjoint_left.mp (P.disjoint h₁.1.1 h₂.1.1 hne) hx1 hx12.1)
        (by_contra fun hne ↦ Set.disjoint_left.mp (Q.disjoint h₁.1.2 h₂.1.2 hne) hx2 hx12.2)
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def, hsum_inf,
    Finset.sum_comm]
  have hsumP (B : Set Ω) (hB : MeasurableSet B) : ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
    have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
    have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
      Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
        let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
        Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
    conv_rhs => rw [← hunion]
    exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
      (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun A hA ↦ (hP A hA).inter hB)).symm
  have hterm (B : Set Ω) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set Ω) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, Finset.sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set Ω) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
          (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        hsumP B (hQ B hB), div_self hB0, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]
  rfl

private lemma condPartTerm_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R Q : Finpartition (Set.univ : Set Ω)} {A : Set Ω}
    (hA : MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    condPartTerm μ A R ≤ condPartTerm μ A Q := by
  classical
  have hbi : R.parts = Q.parts.biUnion fun B ↦ R.parts.filter (· ⊆ B) :=
    Finset.Subset.antisymm (fun C hC ↦ let ⟨B, hB, hCB⟩ := hRQ hC
      Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_filter.mpr ⟨hC, hCB⟩⟩)
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hdisj : (Q.parts : Set (Set Ω)).PairwiseDisjoint fun B ↦ R.parts.filter (· ⊆ B) :=
    fun B₁ h₁ B₂ h₂ hne ↦ Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ R.ne_bot
      (Finset.mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp
        ((Q.disjoint h₁ h₂ hne).mono (Finset.mem_filter.mp hC₁).2 (Finset.mem_filter.mp hC₂).2))
  dsimp only [condPartTerm]
  nth_rw 1 [hbi]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  let S := R.parts.filter (· ⊆ B)
  have hBM : MeasurableSet B := by
    have hBeq : B = ⋃ C ∈ S, C := by
      ext x
      simp only [S, Finset.mem_filter, Set.mem_iUnion, exists_prop]
      refine ⟨fun hxB ↦ ?_, fun ⟨C, ⟨_, hCB⟩, hxC⟩ ↦ hCB hxC⟩
      have hsup : (⋃ C ∈ R.parts, C) = Set.univ := by simpa [sup_id_set_eq_sUnion] using R.sup_parts
      obtain ⟨C, hCR, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      rcases hRQ hCR with ⟨B', hB', hCB'⟩
      have hBB' : B = B' := by_contra fun hne ↦
        Set.disjoint_left.mp (Q.disjoint hB hB' hne) hxB (hCB' hxC)
      exact ⟨C, ⟨hCR, hBB' ▸ hCB'⟩, hxC⟩
    rw [hBeq]
    exact Finset.measurableSet_biUnion _ fun C hC ↦ hR C (Finset.mem_filter.mp hC).1
  have hsumP (D : Set Ω) (hD : MeasurableSet D) : ∑ C ∈ R.parts, μ.real (C ∩ D) = μ.real D := by
    have hsup : (⋃ C ∈ R.parts, C) = Set.univ := by simpa [sup_id_set_eq_sUnion] using R.sup_parts
    have hunion : (⋃ C ∈ R.parts, C ∩ D) = D :=
      Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxD ↦
        let ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
        Set.mem_iUnion₂.mpr ⟨C, hC, hxC, hxD⟩
    conv_rhs => rw [← hunion]
    exact (measureReal_biUnion_finset (μ := μ) (f := fun C ↦ C ∩ D)
      (fun _ h₁ _ h₂ hne ↦ (R.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun C hC ↦ (hR C hC).inter hD)).symm
  have hsumD (D : Set Ω) (hD : MeasurableSet D) : ∑ C ∈ S, μ.real (D ∩ C) = μ.real (D ∩ B) := by
    have hrest : ∑ C ∈ R.parts.filter (fun C ↦ ¬C ⊆ B), μ.real (C ∩ (D ∩ B)) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hRQ (Finset.mem_filter.mp hC).1 hB
          with hCB | hCB
        · exact absurd (Set.inter_eq_left.mp hCB) (Finset.mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ B) = D ∩ (C ∩ B) by ac_rfl, hCB, Set.inter_empty, measureReal_empty]
    rw [← hsumP (D ∩ B) (hD.inter hBM), ← Finset.sum_filter_add_sum_filter_not R.parts (· ⊆ B),
      hrest, add_zero]
    exact Finset.sum_congr rfl fun C hC ↦ by
      rw [Set.inter_left_comm, Set.inter_eq_left.mpr (Finset.mem_filter.mp hC).2]
  by_cases hB0 : μ.real B = 0
  · rw [Finset.sum_eq_zero fun C hC ↦ by rw [le_antisymm ((measureReal_mono (μ := μ)
      (Finset.mem_filter.mp hC).2).trans_eq hB0) measureReal_nonneg, zero_mul], hB0, zero_mul]
  · have hw1 : ∑ C ∈ S, μ.real C / μ.real B = 1 := by
      rw [← Finset.sum_div, show ∑ C ∈ S, μ.real C = μ.real B by simpa using hsumD Set.univ .univ,
        div_self hB0]
    have hj := Real.concaveOn_negMulLog.le_map_sum (p := fun C ↦ μ.real (A ∩ C) / μ.real C)
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hw1
      fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
    have hpt (C : Set Ω) (_ : C ∈ S) : (μ.real C / μ.real B) • (μ.real (A ∩ C) / μ.real C) =
        μ.real (A ∩ C) / μ.real B := by
      by_cases hC0 : μ.real C = 0
      · have hAC0 : μ.real (A ∩ C) = 0 := le_antisymm
          ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hC0) measureReal_nonneg
        simp [hC0, hAC0]
      · rw [smul_eq_mul]
        field_simp [hB0, hC0]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, hsumD A hA] at hj
    dsimp only [S] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (measureReal_nonneg (μ := μ) (s := B))
    simp only [smul_eq_mul, Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun C _ ↦ ?_).trans_le hmul
    rw [← mul_assoc, mul_div_cancel₀ _ hB0]

private lemma condPartTerm_bipartition_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B A : Set Ω} (hB : MeasurableSet B) :
    condPartTerm μ B (Finpartition.bipartition A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) := by
  classical
  let f (E : Set Ω) : ℝ := μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E)
  have hf_nn (E : Set Ω) : 0 ≤ f E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : condPartTerm μ B (Finpartition.bipartition A) ≤ f A + f Aᶜ := by
    dsimp only [condPartTerm]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finpartition.parts_bipartition A ▸ Finset.erase_subset _ _) fun E _ _ ↦ hf_nn E).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hf_nn A]; rw [Finset.sum_pair hAA]]
  have hfA : f A ≤ μ.real (B ∆ A) := by
    by_cases hA0 : μ.real A = 0; · simp [f, hA0]
    have hq_nn : 0 ≤ μ.real (B ∩ A) / μ.real A := div_nonneg measureReal_nonneg measureReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
      (measureReal_nonneg (μ := μ) (s := A))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0, show μ.real A - μ.real (B ∩ A) = μ.real (A \ B) by
      rw [← measureReal_inter_add_sdiff (μ := μ) hB (s := A), Set.inter_comm,
        add_sub_cancel_left]] at h1
    exact h1.trans (measureReal_mono (μ := μ) (fun _ hx ↦ Or.inr hx : A \ B ⊆ B ∆ A))
  have hfAc : f Aᶜ ≤ Real.negMulLog (μ.real (B \ A)) := by
    by_cases hAc0 : μ.real Aᶜ = 0
    · have hBA0 : μ.real (B \ A) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) (s₁ := B \ A) (s₂ := Aᶜ) fun _ hx ↦ hx.2).trans_eq hAc0)
        measureReal_nonneg
      simp [f, hAc0, hBA0]
    · have hexp : Real.negMulLog (μ.real (B \ A)) =
          (μ.real (B \ A) / μ.real Aᶜ) * Real.negMulLog (μ.real Aᶜ) + f Aᶜ := by
        dsimp only [f]; rw [show B ∩ Aᶜ = B \ A from rfl]
        conv_lhs => rw [show μ.real (B \ A) = μ.real Aᶜ * (μ.real (B \ A) / μ.real Aᶜ) from
          (mul_div_cancel₀ _ hAc0).symm]
        exact Real.negMulLog_mul _ _
      linarith [mul_nonneg (div_nonneg (measureReal_nonneg (μ := μ) (s := B \ A))
        (measureReal_nonneg (μ := μ) (s := Aᶜ))) (Real.negMulLog_nonneg measureReal_nonneg
          ((measureReal_mono (μ := μ) (Set.subset_univ Aᶜ)).trans_eq probReal_univ))]
  linarith

private lemma le_bipartition_of_measurableSet_generateFrom {Ω : Type*} [DecidableEq (Set Ω)]
    {P : Finpartition (Set.univ : Set Ω)} {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set Ω))] A) :
    P ≤ Finpartition.bipartition A := by
  have hsplit : ∀ C ∈ P.parts, C ⊆ A ∨ Disjoint C A := by
    refine MeasurableSpace.generateFrom_induction (P.parts : Set (Set Ω))
      (fun S _ ↦ ∀ C ∈ P.parts, C ⊆ S ∨ Disjoint C S) ?_ ?_ ?_ ?_ A hA
    · intro t ht _ C hC
      by_cases hCt : C = t
      · exact Or.inl hCt.subset
      · exact Or.inr (P.disjoint hC ht hCt)
    · intro C _; exact Or.inr disjoint_bot_right
    · intro t _ ih C hC
      rcases ih C hC with hsub | hdisj
      · exact Or.inr (Set.disjoint_compl_right_iff_subset.mpr hsub)
      · exact Or.inl (Set.subset_compl_iff_disjoint_right.mpr hdisj)
    · intro f _ ih C hC
      by_cases hex : ∃ n : ℕ, C ⊆ f n
      · obtain ⟨n, hn⟩ := hex
        exact Or.inl (hn.trans (Set.subset_iUnion f n))
      · push Not at hex
        refine Or.inr (Set.disjoint_iUnion_right.mpr fun n ↦ ?_)
        exact (ih n C hC).resolve_left (hex n)
  intro C hC
  rcases hsplit C hC with hsub | hdisj
  · exact ⟨A, Finpartition.mem_bipartition_of_ne_bot
      (fun hemp ↦ P.ne_bot hC (eq_bot_iff.mpr (hemp ▸ hsub))), hsub⟩
  · have hsub' : C ⊆ Aᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
    have hAc_ne : Aᶜ ≠ ⊥ := fun hemp ↦ P.ne_bot hC (eq_bot_iff.mpr (hemp ▸ hsub'))
    refine ⟨Aᶜ, ?_, hsub'⟩
    rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hAc_ne, Or.inr rfl⟩

/-- For any two-sided subshift $\Lambda \subseteq A^{\mathbb{Z}}$ over a finite discrete-measurable
alphabet $A$, the time-zero coordinate partition is a two-sided Kolmogorov–Sinai generator for
every shift-invariant probability measure $\eta$ on $\Lambda$. -/
theorem kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy {A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A]
    (Λ : Subshift A ℤ) {η : Measure Λ} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving (Λ.restrictShift 1) η η) :
    kolmogorovSinaiEntropy (Λ.restrictShift 1) η =
      ENNReal.ofReal
        (dynamicalPartitionEntropy (Λ.restrictShift 1) η (subshiftZeroPartition Λ)) := by
  classical
  refine le_antisymm (iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_))
    (le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set Λ))
      (_ : ∀ C ∈ P₁.parts, MeasurableSet C) ↦
        ENNReal.ofReal (dynamicalPartitionEntropy (Λ.restrictShift 1) η P₁))
      (subshiftZeroPartition Λ) (fun _ hC ↦ measurableSet_of_mem_subshiftZeroPartition hC))
  let mGen (m : ℕ) :=
    MeasurableSpace.generateFrom ((symmSubshiftPartition Λ m).parts : Set (Set Λ))
  have hm_mono : Monotone mGen := by
    intro m₁ m₂ hm
    refine generateFrom_parts_mono_of_le ?_
    rw [symmSubshiftPartition_eq_ofFibers, symmSubshiftPartition_eq_ofFibers]
    let res : (Fin (2 * m₂ + 1) → A) → (Fin (2 * m₁ + 1) → A) := fun f k₁ ↦
      f ⟨(-(m₁ : ℤ) + (k₁.1 : ℤ) + (m₂ : ℤ)).toNat, by
        have := k₁.isLt
        have hnn : 0 ≤ -(m₁ : ℤ) + (k₁.1 : ℤ) + (m₂ : ℤ) := by omega
        zify [hnn]; omega⟩
    have hcomp : (fun (z : Λ) (k₁ : Fin (2 * m₁ + 1)) ↦ z.1 (-(m₁ : ℤ) + (k₁.1 : ℤ))) =
        res ∘ fun (z : Λ) (k₂ : Fin (2 * m₂ + 1)) ↦ z.1 (-(m₂ : ℤ) + (k₂.1 : ℤ)) := by
      ext z k₁
      simp only [Function.comp_apply, res]
      have hnn : 0 ≤ -(m₁ : ℤ) + (k₁.1 : ℤ) + (m₂ : ℤ) := by omega
      exact congrArg z.1 (by rw [Int.toNat_of_nonneg hnn]; ring)
    rw [hcomp]
    exact ofFibers_le_of_comp _ res
  let C : Set (Set Λ) := ⋃ m : ℕ, {S : Set Λ | MeasurableSet[mGen m] S}
  have hop {op : Set Λ → Set Λ → Set Λ}
      (h : ∀ m s t, MeasurableSet[mGen m] s → MeasurableSet[mGen m] t →
        MeasurableSet[mGen m] (op s t)) ⦃s t : Set Λ⦄ (hs : s ∈ C) (ht : t ∈ C) :
      op s t ∈ C := by
    obtain ⟨m₁, hs₁⟩ := Set.mem_iUnion.mp hs
    obtain ⟨m₂, ht₂⟩ := Set.mem_iUnion.mp ht
    exact Set.mem_iUnion.mpr ⟨max m₁ m₂,
      h _ _ _ (hm_mono (le_max_left m₁ m₂) s hs₁) (hm_mono (le_max_right m₁ m₂) t ht₂)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty Λ (mGen 0)⟩
      union_mem := hop fun m _ _ ↦ @MeasurableSet.union Λ (mGen m) _ _
      sdiff_mem := hop fun m _ _ ↦ @MeasurableSet.diff Λ (mGen m) _ _ }
  have hC_cov : ∃ D : Set (Set Λ), D.Countable ∧ D ⊆ C ∧ η (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ Λ (mGen 0)⟩), by simp⟩
  have hmX_C : (inferInstance : MeasurableSpace Λ) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS ↦ ?_)
    · change MeasurableSpace.comap (Subtype.val : Λ → ℤ → A) MeasurableSpace.pi ≤
        MeasurableSpace.generateFrom C
      rw [MeasurableSpace.comap_le_iff_le_map]
      change MeasurableSpace.pi ≤
        MeasurableSpace.map (Subtype.val : Λ → ℤ → A) (MeasurableSpace.generateFrom C)
      rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨k, s, _, rfl⟩
      change MeasurableSet[MeasurableSpace.generateFrom C] ((fun z : Λ ↦ z.1 k) ⁻¹' s)
      have hs_eq : (fun z : Λ ↦ z.1 k) ⁻¹' s =
          ⋃ a ∈ s.toFinite.toFinset, (fun z : Λ ↦ z.1 k) ⁻¹' {a} := by
        ext z; simp
      rw [hs_eq]
      refine Finset.measurableSet_biUnion _ fun a _ ↦ ?_
      rcases Set.eq_empty_or_nonempty ((fun z : Λ ↦ z.1 k) ⁻¹' {a}) with hemp | ⟨z₀, hz₀⟩
      · rw [hemp]; exact @MeasurableSet.empty Λ (MeasurableSpace.generateFrom C)
      · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
        let m : ℕ := k.natAbs
        have hnn : 0 ≤ k + (m : ℤ) := by cases k <;> simp [m]; omega
        have hlt : (k + (m : ℤ)).toNat < 2 * m + 1 := by
          have hk_hi : k ≤ (m : ℤ) := by cases k <;> simp [m]; omega
          zify [hnn]; omega
        let idx : Fin (2 * m + 1) := ⟨(k + (m : ℤ)).toNat, hlt⟩
        have hcomp : (fun z : Λ ↦ z.1 k) =
            (fun f : Fin (2 * m + 1) → A ↦ f idx) ∘
              fun (z : Λ) (j : Fin (2 * m + 1)) ↦ z.1 (-(m : ℤ) + (j.1 : ℤ)) := by
          ext z
          simp only [Function.comp_apply, idx]
          exact congrArg z.1 (by rw [Int.toNat_of_nonneg hnn]; ring)
        have href : symmSubshiftPartition Λ m ≤ Finpartition.ofFibers (fun z : Λ ↦ z.1 k) := by
          rw [symmSubshiftPartition_eq_ofFibers, hcomp]
          exact ofFibers_le_of_comp _ _
        have hmem_fib : (fun z : Λ ↦ z.1 k) ⁻¹' {a} ∈
            (Finpartition.ofFibers fun z : Λ ↦ z.1 k).parts :=
          Finpartition.mem_ofFibers_parts.mpr ⟨z₀, by rw [hz₀]⟩
        have hm_meas : MeasurableSet[mGen m] ((fun z : Λ ↦ z.1 k) ⁻¹' {a}) :=
          generateFrom_parts_mono_of_le href _
            (MeasurableSpace.measurableSet_generateFrom hmem_fib)
        exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨m, hm_meas⟩)
    · obtain ⟨m, hSm⟩ := Set.mem_iUnion.mp hS
      exact (MeasurableSpace.generateFrom_le fun _ hB ↦
        measurableSet_of_mem_symmSubshiftPartition hB) S hSm
  have huniv_ne : (Set.univ : Set Λ) ≠ ⊥ := by
    have : Nonempty Λ := nonempty_of_isProbabilityMeasure η
    rw [Set.bot_eq_empty]
    exact Set.univ_nonempty.ne_empty
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (R.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη_cont⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ : ℝ := min (ε' / 2) δ₁
  have hex_AB : ∀ B : R.parts, ∃ (m : ℕ) (S : Set Λ),
      MeasurableSet[mGen m] S ∧ η (B.1 ∆ S) < ENNReal.ofReal δ := by
    intro B
    obtain ⟨S, hSC, hlt⟩ := MeasureTheory.exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      hC_ring hC_cov hmX_C (hR B.1 B.2) (ENNReal.ofReal_pos.mpr (lt_min (half_pos hε') hδ₁))
    obtain ⟨m, hmS⟩ := Set.mem_iUnion.mp hSC
    exact ⟨m, S, hmS, by rwa [symmDiff_comm]⟩
  choose mB AB hAB_meas hAB_lt using hex_AB
  let m : ℕ := Finset.univ.sup mB
  have hPm : ∀ S ∈ (symmSubshiftPartition Λ m).parts, MeasurableSet S :=
    fun _ hS ↦ measurableSet_of_mem_symmSubshiftPartition hS
  have hlt_each (B : R.parts) :
      condPartTerm η B.1 (symmSubshiftPartition Λ m) < ε' := by
    have href : symmSubshiftPartition Λ m ≤ Finpartition.bipartition (AB B) :=
      le_bipartition_of_measurableSet_generateFrom
        (hm_mono (Finset.le_sup (mem_univ B)) (AB B) (hAB_meas B))
    have hterm_le := (condPartTerm_mono (μ := η) (hR B.1 B.2) hPm href).trans
      (condPartTerm_bipartition_le (hR B.1 B.2))
    have hreal_lt : η.real (B.1 ∆ AB B) < δ := ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B)
    have hd := hη_cont (x := η.real (B.1 \ AB B)) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact ((measureReal_mono (μ := η) (s₁ := B.1 \ AB B) (s₂ := B.1 ∆ AB B)
        fun _ hx ↦ Or.inl hx).trans_lt hreal_lt).trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
    linarith [(le_abs_self _).trans_lt hd, hreal_lt.trans_le (min_le_left (ε' / 2) δ₁)]
  have hcond_lt : condPartitionEntropy η R (symmSubshiftPartition Λ m) < ε := by
    rw [condPartitionEntropy_eq_sum_condPartTerm hR hPm, ← Finset.sum_coe_sort R.parts]
    let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hlt_each B).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard_pos.ne']
  have hadd := hmp.dynamicalPartitionEntropy_le_add hPm hR
  rw [dynamicalPartitionEntropy_symmSubshiftPartition hmp m] at hadd
  linarith

theorem kolmogorovSinaiEntropy_subshiftZ_ne_top {A : Type*}
    [TopologicalSpace A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A]
    (Λ : Subshift A ℤ) {η : Measure Λ} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving (Λ.restrictShift 1) η η) :
    kolmogorovSinaiEntropy (Λ.restrictShift 1) η ≠ ⊤ := by
  rw [kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy Λ hmp]
  exact ENNReal.coe_ne_top

/-! ### 3. Full-Shift Cylinder Partition Compatibility on `(Z, σ)` -/

/-- The time-zero two-atom cylinder partition $\{[\alpha]_Z, [\beta]_Z\}$ of $(Z, \sigma)$. -/
noncomputable def unitCylinderPartition : Finpartition (Set.univ : Set FullShiftSpace) :=
  Finpartition.bipartition (wordCyl [true])

theorem parts_unitCylinderPartition :
    unitCylinderPartition.parts = {wordCyl [true], wordCyl [false]} := by
  have hcompl : (wordCyl [true])ᶜ = wordCyl [false] := by
    ext z
    simp only [Set.mem_compl_iff, mem_wordCyl_iff, List.length_singleton, Nat.lt_one_iff,
      List.getElem_singleton]
    refine ⟨fun h i hi ↦ ?_, fun h hall ↦ ?_⟩
    · subst hi
      cases hz0 : z 0
      · rfl
      · exact False.elim (h fun i hi ↦ by subst hi; exact hz0)
    · have h0 := hall 0 rfl
      have h1 := h 0 rfl
      rw [h0] at h1
      cases h1
  have hne1 : wordCyl [true] ≠ ⊥ := by
    rw [Set.bot_eq_empty]
    refine Set.nonempty_iff_ne_empty.mp ⟨allBeta, fun i hi ↦ ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi; rfl
  have hne2 : (wordCyl [true])ᶜ ≠ ⊥ := by
    rw [hcompl, Set.bot_eq_empty]
    refine Set.nonempty_iff_ne_empty.mp ⟨fun _ ↦ false, fun i hi ↦ ?_⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi; rfl
  rw [unitCylinderPartition, Finpartition.parts_bipartition, Finset.erase_eq_of_notMem, hcompl]
  rw [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hne1.symm, hne2.symm⟩

theorem measurableSet_of_mem_unitCylinderPartition {A : Set FullShiftSpace}
    (hA : A ∈ unitCylinderPartition.parts) : MeasurableSet A := by
  rw [parts_unitCylinderPartition, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl <;> exact measurableSet_wordCyl _

theorem mem_parts_dynamicalRefinement_unitCylinderPartition_iff {n : ℕ} {A : Set FullShiftSpace} :
    A ∈ (unitCylinderPartition.dynamicalRefinement fullShiftMap n).parts ↔
      ∃ w : List Bool, w.length = n ∧ wordCyl w = A := by
  induction n generalizing A with
  | zero =>
    have huniv_ne : (Set.univ : Set FullShiftSpace) ≠ ⊥ := by
      rw [Set.bot_eq_empty]; exact Set.univ_nonempty.ne_empty
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv_ne,
      Finset.mem_singleton]
    refine ⟨fun hA ↦ ⟨[], rfl, ?_⟩, ?_⟩
    · ext z; simp [← hA, wordCyl_def]
    · rintro ⟨w, hw0, rfl⟩
      rw [List.length_eq_zero_iff] at hw0
      subst hw0
      ext z; simp [wordCyl_def]
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Set.bot_eq_empty, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hAne, ⟨B, C⟩, hBC, rfl⟩
      rcases Finset.mem_product.mp hBC with ⟨hB, hC⟩
      obtain ⟨_, D, hD, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hC
      obtain ⟨w, hwn, rfl⟩ := ih.mp hD
      rw [parts_unitCylinderPartition, Finset.mem_insert, Finset.mem_singleton] at hB
      have hb_ex : ∃ b : Bool, B = wordCyl [b] := by
        rcases hB with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      obtain ⟨b, rfl⟩ := hb_ex
      refine ⟨b :: w, by simp [hwn], ?_⟩
      ext z
      simp only [Set.mem_inter_iff, mem_wordCyl_iff, List.length_cons, Set.mem_preimage,
        fullShiftMap_apply]
      refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun h i hi ↦ ?_⟩
      · have hi0 : i = 0 := by
          simp only [List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi; exact hi
        subst hi0; exact h 0 (Nat.zero_lt_succ _)
      · have h1 := h (i + 1) (Nat.succ_lt_succ hi)
        have hidx : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by omega
        rw [hidx]
        exact h1
      · cases i with
        | zero => exact h.1 0 (Nat.zero_lt_succ _)
        | succ i =>
          have h1 := h.2 i (Nat.lt_of_succ_lt_succ hi)
          have hidx : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by omega
          rw [← hidx]
          exact h1
    · rintro ⟨w, hwn, rfl⟩
      cases w with
      | nil => simp at hwn
      | cons b w' =>
        have hwn' : w'.length = n := by simpa using hwn
        have heq : wordCyl [b] ∩ fullShiftMap ⁻¹' wordCyl w' = wordCyl (b :: w') := by
          ext z
          simp only [Set.mem_inter_iff, mem_wordCyl_iff, List.length_cons, Set.mem_preimage,
            fullShiftMap_apply]
          refine ⟨fun h i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
          · cases i with
            | zero => exact h.1 0 (Nat.zero_lt_succ _)
            | succ i =>
              have h1 := h.2 i (Nat.lt_of_succ_lt_succ hi)
              have hidx : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by omega
              rw [← hidx]
              exact h1
          · have hi0 : i = 0 := by
              simp only [List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi; exact hi
            subst hi0; exact h 0 (Nat.zero_lt_succ _)
          · have h1 := h (i + 1) (Nat.succ_lt_succ hi)
            have hidx : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by omega
            rw [hidx]
            exact h1
        have hne : wordCyl (b :: w') ≠ ∅ := by
          refine Set.nonempty_iff_ne_empty.mp
            ⟨fun i ↦ if hk : 0 ≤ i ∧ i.toNat < (b :: w').length then
              (b :: w')[i.toNat] else false, fun i hi ↦ ?_⟩
          have hk : 0 ≤ (i : ℤ) ∧ (i : ℤ).toNat < (b :: w').length := ⟨by omega, by simpa using hi⟩
          dsimp only
          split_ifs
          simp
        refine ⟨hne, ⟨wordCyl [b], fullShiftMap ⁻¹' wordCyl w'⟩,
          Finset.mem_product.mpr ⟨?_, ?_⟩, heq⟩
        · rw [parts_unitCylinderPartition, Finset.mem_insert, Finset.mem_singleton]
          cases b
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rw [Finpartition.mem_parts_preimage_iff]
          refine ⟨?_, wordCyl w', ih.mpr ⟨w', hwn', rfl⟩, rfl⟩
          intro hemp
          dsimp only at hemp
          rw [hemp, Set.inter_empty] at heq
          exact hne heq.symm

theorem wordCyl_prefixWord_mem_dynamicalRefinement (n : ℕ) (z : FullShiftSpace) :
    wordCyl (prefixWord n z) ∈ (unitCylinderPartition.dynamicalRefinement fullShiftMap n).parts :=
  mem_parts_dynamicalRefinement_unitCylinderPartition_iff.mpr
    ⟨prefixWord n z, length_prefixWord n z, rfl⟩

/-- The two-atom partition $\{[\alpha]_Z, [\beta]_Z\}$ is a two-sided Kolmogorov–Sinai generator
for every $\sigma$-invariant probability measure $\eta$ on $(Z, \sigma)$. -/
theorem kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (hmp : MeasurePreserving fullShiftMap η η) :
    kolmogorovSinaiEntropy fullShiftMap η =
      ENNReal.ofReal (dynamicalPartitionEntropy fullShiftMap η unitCylinderPartition) := by
  let e := topFullShiftMeasurableEquiv
  let η' : Measure (⊤ : Subshift Bool ℤ) := η.map e.symm
  have _ : IsProbabilityMeasure η' :=
    { measure_univ := by rw [Measure.map_apply e.symm.measurable .univ, Set.preimage_univ,
        measure_univ] }
  have he : MeasurePreserving e η' η :=
    ⟨e.measurable, by rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  have hsemi : Function.Semiconj e ((⊤ : Subshift Bool ℤ).restrictShift 1) fullShiftMap :=
    semiconj_subtype_val_topFullShift
  have hmp' : MeasurePreserving ((⊤ : Subshift Bool ℤ).restrictShift 1) η' η' := by
    refine ⟨measurable_subshiftRestrictShift _ 1, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply (measurable_subshiftRestrictShift _ 1) hs]
    have hpre : (⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' s =
        e ⁻¹' (fullShiftMap ⁻¹' (e.symm ⁻¹' s)) := by
      ext z
      simp only [Set.mem_preimage]
      rw [← hsemi z, e.symm_apply_apply]
    have hs' : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
    rw [hpre, he.measure_preimage (hs'.preimage hmp.measurable).nullMeasurableSet,
      hmp.measure_preimage hs'.nullMeasurableSet, ← he.measure_preimage hs'.nullMeasurableSet]
    exact rfl
  have hpart_eq : unitCylinderPartition.preimage e =
      subshiftZeroPartition (⊤ : Subshift Bool ℤ) := by
    ext C
    rw [Finpartition.mem_parts_preimage_iff, parts_unitCylinderPartition, subshiftZeroPartition,
      Finpartition.mem_ofFibers_parts]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, B, hB, rfl⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · refine ⟨⟨allBeta, trivial⟩, ?_⟩
        ext z
        simp [e, allBeta_apply, mem_wordCyl_iff]
      · refine ⟨⟨fun _ ↦ false, trivial⟩, ?_⟩
        ext z
        simp [e, mem_wordCyl_iff]
    · rintro ⟨z, rfl⟩
      cases hz0 : z.1 0
      · refine ⟨Set.nonempty_iff_ne_empty.mp ⟨z, by simp [hz0]⟩, wordCyl [false], by simp, ?_⟩
        ext w
        simp [e, mem_wordCyl_iff]
      · refine ⟨Set.nonempty_iff_ne_empty.mp ⟨z, by simp [hz0]⟩, wordCyl [true], by simp, ?_⟩
        ext w
        simp [e, mem_wordCyl_iff]
  rw [← hmp'.kolmogorovSinaiEntropy_congr_equiv hmp he hsemi,
    kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy _ hmp', ← hpart_eq,
    hmp.dynamicalPartitionEntropy_semiconj he hsemi
      (fun _ ↦ measurableSet_of_mem_unitCylinderPartition)]

theorem kolmogorovSinaiEntropy_fullShift_ne_top {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (hmp : MeasurePreserving fullShiftMap η η) :
    kolmogorovSinaiEntropy fullShiftMap η ≠ ⊤ := by
  rw [kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy hmp]
  exact ENNReal.coe_ne_top

end Papers.arxiv_2601_19058
