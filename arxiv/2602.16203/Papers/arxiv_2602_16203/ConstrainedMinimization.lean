module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Fujishige, Ryuhei Mizutani, "A Note
   on Ordinal Submodularity", arXiv:2602.16203 (v1), https://arxiv.org/abs/2602.16203. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_16203.Hierarchical

/-!
# `(Qh)`-Submodularity Separation Witnesses and Complement Minimization

This module formalizes the separation witnesses and constrained minimization theory in Section 4
("Discussions") of Satoru Fujishige and Ryuhei Mizutani, *A Note on Ordinal Submodularity*
(`arXiv:2602.16203v1`), under standard Lean axioms, building on
`Papers.«arxiv-2602.16203».Hierarchical`.

It establishes the strict separation of `(Qh)`-submodularity from `(Q1)`–`(Q4)` and
quasisubmodularity, existence of constrained global minimizers over `{X | f X > μₖ} = Fₖᶜ`
(Problem `(4.2)`), sublattice restriction of ordinal and ordinary submodular objectives, ordinal
uncrossing dominance lemmas, the Birkhoff-type decomposition of the complement of a `1`-hierarchical
lattice into principal sublattices together with the resulting reduction of Problem `(4.2)` for
`k = 1`, and an explicit non-vacuous benchmark with an ordinary submodular objective.

## Main declarations

- `Papers.«arxiv-2602.16203».q1NotQhWitnessFinTwo`,
  `Papers.«arxiv-2602.16203».qhNotQ4WitnessFinTwo`,
  `Papers.«arxiv-2602.16203».qhNotQ4WitnessFinThree`,
  `Papers.«arxiv-2602.16203».figure_qh_independence`: strict separation of `(Qh)`-submodularity
  from `(Q1)`–`(Q4)` and quasisubmodularity, including a non-injective `(Qh)`-submodular witness on
  `Finset (Fin 3)` failing `(Q4)` and `(Q3)` and an injective non-`(Q4)` witness on
  `Finset (Fin 2)`.
- `Papers.«arxiv-2602.16203».compl_sublevelFamily_nonempty`,
  `Papers.«arxiv-2602.16203».problem42_exists_isMinOn`,
  `Papers.«arxiv-2602.16203».problem42_exists_isMinOn_finset`: feasibility and existence of global
  minimizers for Problem `(4.2)` over `{X | f X > μₖ} = Fₖᶜ`.
- `Papers.«arxiv-2602.16203».IsQuasisubmodular.comp_sublattice`,
  `Papers.«arxiv-2602.16203».isSubmodular_comp_sublattice`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.apply_sup_le_of_isMinOn_univ`,
  `Papers.«arxiv-2602.16203».IsQ2Submodular.apply_inf_le_of_isMinOn_univ`,
  `Papers.«arxiv-2602.16203».IsQ3Submodular.le_of_mem_sublevelFamily_of_inf_notMem`,
  `Papers.«arxiv-2602.16203».IsQ1Submodular.inf_lt_of_mem_sublevelFamily_of_sup_notMem`: sublattice
  restriction and ordinal uncrossing dominance lemmas.
- `Papers.«arxiv-2602.16203».isSublattice_notMem_finset`,
  `Papers.«arxiv-2602.16203».isSublattice_mem_and_notMem_finset`,
  `Papers.«arxiv-2602.16203».finset_compl_sublattice_eq_union_principal_sublattices`,
  `Papers.«arxiv-2602.16203».isMinOn_compl_sublattice_iff_forall_principal_sublattices`,
  `Papers.«arxiv-2602.16203».problem42_one_reduces_to_principal_sublattices`: Birkhoff-type
  complement decomposition and principal-sublattice reduction of Problem `(4.2)` for `k = 1`.
- `Papers.«arxiv-2602.16203».isSubmodular_benchmarkObjFinTwo`,
  `Papers.«arxiv-2602.16203».benchmarkFinTwo_problem42`: explicit non-vacuous benchmark on
  `Finset (Fin 2)` with a verified ordinary submodular objective.

## Source correspondence

From `note02-27a.tex` (`arXiv:2602.16203v1`, Section 4):

- Lines 411–422: non-converse of `IsQuasisubmodular.isQhSubmodular` and independence of `(Qh)`
  relative to `(Q1)`–`(Q4)` (`figure_qh_independence`).
- Lines 439–451 and Equation `(4.2)` (`\label{eq:4-2}`): constrained minimization over
  `{X | f X > μₖ} = (sublevelFamily f k)ᶜ`, sublattice restriction of ordinal and ordinary
  submodular objectives, ordinal uncrossing, and `k = 1` complement decomposition into principal
  sublattices.
-/

@[expose] public section

namespace Papers.arxiv_2602_16203

section Witnesses

private lemma finset_fin2_cases (X : Finset (Fin 2)) :
    X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inr (Or.inl ?_)
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]
  · refine Or.inl ?_
    ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]

private lemma finset_fin2_pair_cases (X Y : Finset (Fin 2)) :
    X ⊆ Y ∨ Y ⊆ X ∨ (X = {0} ∧ Y = {1}) ∨ (X = {1} ∧ Y = {0}) := by
  rcases finset_fin2_cases X with rfl | rfl | rfl | rfl <;>
    rcases finset_fin2_cases Y with rfl | rfl | rfl | rfl
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact Or.inl (Finset.Subset.refl _)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (Finset.empty_subset _))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (Finset.Subset.refl _)

private lemma isQ1_of_comparable {L P : Type*} [Lattice L] [Preorder P] {f : L → P}
    {x y : L} (h : x ≤ y ∨ y ≤ x) : f x ≤ f (x ⊓ y) → f (x ⊔ y) ≤ f y := by
  rcases h with hxy | hyx
  · rw [inf_eq_left.mpr hxy, sup_eq_right.mpr hxy]; exact fun _ ↦ le_rfl
  · rw [inf_eq_right.mpr hyx, sup_eq_left.mpr hyx]; exact id

/-- Explicit witness on `Finset (Fin 2) → ℤ` (`∅ ↦ 2`, others `↦ 1`) that is `(Q1)`-submodular
(hence `(Q3)`- and `(Q4)`-submodular) without being `(Qh)`-submodular. -/
def q1NotQhWitnessFinTwo (X : Finset (Fin 2)) : ℤ :=
  if X = ∅ then 2 else 1

/-- Value of `q1NotQhWitnessFinTwo` on `∅`. -/
@[simp, grind =]
lemma q1NotQhWitnessFinTwo_empty : q1NotQhWitnessFinTwo ∅ = 2 := rfl

/-- Value of `q1NotQhWitnessFinTwo` on `{0}`. -/
@[simp, grind =]
lemma q1NotQhWitnessFinTwo_singleton_zero : q1NotQhWitnessFinTwo {0} = 1 := by
  decide

/-- Value of `q1NotQhWitnessFinTwo` on `{1}`. -/
@[simp, grind =]
lemma q1NotQhWitnessFinTwo_singleton_one : q1NotQhWitnessFinTwo {1} = 1 := by
  decide

/-- Value of `q1NotQhWitnessFinTwo` on `{0, 1}`. -/
@[simp, grind =]
lemma q1NotQhWitnessFinTwo_univ : q1NotQhWitnessFinTwo {0, 1} = 1 := by
  decide

/-- `q1NotQhWitnessFinTwo` is `(Q1)`-submodular. -/
theorem isQ1Submodular_q1NotQhWitnessFinTwo : IsQ1Submodular q1NotQhWitnessFinTwo := by
  rw [isQ1Submodular_iff]
  intro X Y hle
  rcases finset_fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isQ1_of_comparable (Or.inl hXY) hle
  · exact isQ1_of_comparable (Or.inr hYX) hle
  · have hunion : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
    rw [hunion]
    simp
  · have hunion : ({1} : Finset (Fin 2)) ⊔ {0} = {0, 1} := by decide
    rw [hunion]
    simp

/-- `q1NotQhWitnessFinTwo` is not `(Qh)`-submodular. -/
theorem not_isQhSubmodular_q1NotQhWitnessFinTwo : ¬ IsQhSubmodular q1NotQhWitnessFinTwo := by
  intro h
  have hinter : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
  have hunion : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
  have h01 := h.apply (x := ({0} : Finset (Fin 2))) (y := {1}) (by simp)
  rw [hinter, hunion] at h01
  simp at h01

/-- There exists a `(Q1)`-submodular function on `Finset (Fin 2) → ℤ` that is not
`(Qh)`-submodular. -/
theorem exists_isQ1Submodular_not_isQhSubmodular :
    ∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ IsQhSubmodular f :=
  ⟨q1NotQhWitnessFinTwo, isQ1Submodular_q1NotQhWitnessFinTwo,
    not_isQhSubmodular_q1NotQhWitnessFinTwo⟩

/-- There exists a `(Q2)`-submodular function on `Finset (Fin 2) → ℤ` that is not
`(Qh)`-submodular. -/
theorem exists_isQ2Submodular_not_isQhSubmodular :
    ∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ IsQhSubmodular f := by
  refine ⟨fun X ↦ q1NotQhWitnessFinTwo Xᶜ, ?_, ?_⟩
  · exact (isQ1Submodular_iff_isQ2Submodular_compl q1NotQhWitnessFinTwo).mp
      isQ1Submodular_q1NotQhWitnessFinTwo
  · intro h
    exact not_isQhSubmodular_q1NotQhWitnessFinTwo
      ((isQhSubmodular_compl_iff q1NotQhWitnessFinTwo).mp h)

/-- An injective witness on `Finset (Fin 2) → ℤ` (`∅ ↦ 2`, `{0} ↦ 0`, `{1} ↦ 1`, `{0, 1} ↦ 3`)
that is `(Qh)`-submodular without being `(Q4)`-submodular or quasisubmodular. -/
def qhNotQ4WitnessFinTwo (X : Finset (Fin 2)) : ℤ :=
  if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then 3 else 0)
  else (if (1 : Fin 2) ∈ X then 1 else 2)

/-- `qhNotQ4WitnessFinTwo` is injective, `(Qh)`-submodular, and not `(Q4)`-submodular (hence
also fails `(Q3)` and quasisubmodularity). -/
theorem qhNotQ4WitnessFinTwo_spec :
    Function.Injective qhNotQ4WitnessFinTwo ∧
      IsQhSubmodular qhNotQ4WitnessFinTwo ∧
      ¬ IsQ4Submodular qhNotQ4WitnessFinTwo ∧
      ¬ IsQ3Submodular qhNotQ4WitnessFinTwo ∧
      ¬ IsQuasisubmodular qhNotQ4WitnessFinTwo := by
  have hinj : Function.Injective qhNotQ4WitnessFinTwo := by
    intro X Y hXY
    rcases finset_fin2_cases X with rfl | rfl | rfl | rfl <;>
      rcases finset_fin2_cases Y with rfl | rfl | rfl | rfl <;>
      simp [qhNotQ4WitnessFinTwo] at hXY ⊢
  have hqh : IsQhSubmodular qhNotQ4WitnessFinTwo := IsQhSubmodular.of_injective hinj
  have hnot4 : ¬ IsQ4Submodular qhNotQ4WitnessFinTwo := by
    intro h4
    have h01 := h4.apply ({0} : Finset (Fin 2)) {1}
    have hinter : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
    have hunion : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
    rw [hinter, hunion] at h01
    simp [qhNotQ4WitnessFinTwo] at h01
  exact ⟨hinj, hqh, hnot4, fun h3 ↦ hnot4 h3.isQ4Submodular,
    fun hq ↦ hnot4 hq.isQ4Submodular⟩

/-- Concrete non-injective witness on `Finset (Fin 3) → ℤ` taking values
`∅ ↦ 0`, `{0, 2} ↦ 1`, `{1, 2} ↦ 2`, `{2} ↦ 3`, `{0, 1, 2} ↦ 4`, `{0} ↦ 5`, `{1} ↦ 5`,
`{0, 1} ↦ 6`. It is `(Qh)`-submodular, non-injective, and fails `(Q4)`, `(Q3)`, and
quasisubmodularity. -/
def qhNotQ4WitnessFinThree (X : Finset (Fin 3)) : ℤ :=
  if X = ∅ then 0
  else if X = {0, 2} then 1
  else if X = {1, 2} then 2
  else if X = {2} then 3
  else if X = {0, 1, 2} then 4
  else if X = {0} then 5
  else if X = {1} then 5
  else 6

/-- `qhNotQ4WitnessFinThree` takes equal values at `{0}` and `{1}`, so it is not injective. -/
theorem not_injective_qhNotQ4WitnessFinThree :
    ¬ Function.Injective qhNotQ4WitnessFinThree := by
  intro hinj
  have heq : qhNotQ4WitnessFinThree {0} = qhNotQ4WitnessFinThree {1} := by decide
  have h01 : ({0} : Finset (Fin 3)) = {1} := hinj heq
  exact absurd h01 (by decide)

/-- `qhNotQ4WitnessFinThree` is `(Qh)`-submodular (checked over all pairs in `Finset (Fin 3)`). -/
theorem isQhSubmodular_qhNotQ4WitnessFinThree : IsQhSubmodular qhNotQ4WitnessFinThree := by
  rw [isQhSubmodular_iff]
  have hdec : ∀ X Y : Finset (Fin 3),
      qhNotQ4WitnessFinThree X = qhNotQ4WitnessFinThree Y →
        (qhNotQ4WitnessFinThree (X ⊔ Y) = qhNotQ4WitnessFinThree X ∧
            qhNotQ4WitnessFinThree (X ⊓ Y) = qhNotQ4WitnessFinThree X) ∨
          qhNotQ4WitnessFinThree (X ⊔ Y) < qhNotQ4WitnessFinThree X ∨
          qhNotQ4WitnessFinThree (X ⊓ Y) < qhNotQ4WitnessFinThree X := by
    decide
  exact hdec

/-- `qhNotQ4WitnessFinThree` fails `(Q4)`-submodularity at `{0, 2}` and `{1, 2}` (where
`{0, 2} ⊓ {1, 2} = {2}` and `{0, 2} ⊔ {1, 2} = {0, 1, 2}`). -/
theorem not_isQ4Submodular_qhNotQ4WitnessFinThree : ¬ IsQ4Submodular qhNotQ4WitnessFinThree := by
  intro h4
  have hpair := h4.apply ({0, 2} : Finset (Fin 3)) {1, 2}
  have hinter : ({0, 2} : Finset (Fin 3)) ⊓ {1, 2} = {2} := by decide
  have hunion : ({0, 2} : Finset (Fin 3)) ⊔ {1, 2} = {0, 1, 2} := by decide
  rw [hinter, hunion] at hpair
  have hlt : max (qhNotQ4WitnessFinThree {0, 2}) (qhNotQ4WitnessFinThree {1, 2}) <
      min (qhNotQ4WitnessFinThree {0, 1, 2}) (qhNotQ4WitnessFinThree {2}) := by
    decide
  exact not_le_of_gt hlt hpair

/-- Combined specification of the non-injective `(Qh)`-submodular witness on `Finset (Fin 3)`. -/
theorem qhNotQ4WitnessFinThree_spec :
    IsQhSubmodular qhNotQ4WitnessFinThree ∧
      ¬ Function.Injective qhNotQ4WitnessFinThree ∧
      ¬ IsQ4Submodular qhNotQ4WitnessFinThree ∧
      ¬ IsQ3Submodular qhNotQ4WitnessFinThree ∧
      ¬ IsQuasisubmodular qhNotQ4WitnessFinThree :=
  ⟨isQhSubmodular_qhNotQ4WitnessFinThree,
    not_injective_qhNotQ4WitnessFinThree,
    not_isQ4Submodular_qhNotQ4WitnessFinThree,
    fun h3 ↦ not_isQ4Submodular_qhNotQ4WitnessFinThree h3.isQ4Submodular,
    fun hq ↦ not_isQ4Submodular_qhNotQ4WitnessFinThree hq.isQ4Submodular⟩

/-- Summary of `(Qh)`-submodularity relative to the `(Q1)`–`(Q4)` hierarchy: every
quasisubmodular function is `(Qh)`-submodular, neither `(Q1)` nor `(Q2)` implies `(Qh)`, and
`(Qh)`-submodularity (even for non-injective functions) does not imply `(Q4)`, `(Q3)`, or
quasisubmodularity. -/
theorem figure_qh_independence.{u, v} :
    (∀ {L : Type u} {P : Type v} [Lattice L] [LinearOrder P] (f : L → P),
      IsQuasisubmodular f → IsQhSubmodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ, IsQ1Submodular f ∧ ¬ IsQhSubmodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ, IsQ2Submodular f ∧ ¬ IsQhSubmodular f) ∧
    (∃ f : Finset (Fin 2) → ℤ,
      Function.Injective f ∧ IsQhSubmodular f ∧ ¬ IsQ4Submodular f) ∧
    (∃ f : Finset (Fin 3) → ℤ,
      IsQhSubmodular f ∧ ¬ Function.Injective f ∧ ¬ IsQ4Submodular f ∧
        ¬ IsQ3Submodular f ∧ ¬ IsQuasisubmodular f) :=
  ⟨fun _ hf ↦ hf.isQhSubmodular,
    exists_isQ1Submodular_not_isQhSubmodular,
    exists_isQ2Submodular_not_isQhSubmodular,
    ⟨qhNotQ4WitnessFinTwo, qhNotQ4WitnessFinTwo_spec.1,
      qhNotQ4WitnessFinTwo_spec.2.1, qhNotQ4WitnessFinTwo_spec.2.2.1⟩,
    ⟨qhNotQ4WitnessFinThree, qhNotQ4WitnessFinThree_spec⟩⟩

end Witnesses

section ConstrainedMinimization

variable {E L P Q : Type*}

/-- For `1 ≤ k < numValues f`, the complement of `sublevelFamily f k` coincides with the feasible
set `{x | sortedValue f ⟨k - 1, _⟩ < f x}` of Problem `(4.2)`. -/
theorem compl_sublevelFamily_eq_setOf_lt [Finite L] [LinearOrder P] (f : L → P)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < numValues f) :
    (sublevelFamily f k)ᶜ = {x : L | sortedValue f ⟨k - 1, by omega⟩ < f x} := by
  ext x; simp [Set.mem_compl_iff, mem_sublevelFamily_iff_le f hk1 (le_of_lt hkp) x]

/-- For `k < numValues f` (`1 ≤ k`), the feasible region `(sublevelFamily f k)ᶜ` is nonempty. -/
theorem compl_sublevelFamily_nonempty [Finite L] [LinearOrder P] (f : L → P)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < numValues f) :
    (sublevelFamily f k)ᶜ.Nonempty := by
  rcases exists_apply_eq_sortedValue_of_index f ⟨k, hkp⟩ with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [compl_sublevelFamily_eq_setOf_lt f hk1 hkp]
  change sortedValue f ⟨k - 1, by omega⟩ < f x
  rw [hx]
  exact sortedValue_strictMono f (by change k - 1 < k; omega)

/-- Existence of a constrained global minimizer of `φ : L → Q` over `{x : L | μₖ < f x}`
(Problem `(4.2)`) whenever `1 ≤ k < numValues f` on a finite lattice `L`. -/
theorem problem42_exists_isMinOn [Finite L] [LinearOrder P] [LinearOrder Q]
    (f : L → P) (φ : L → Q) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < numValues f) :
    ∃ x : L, sortedValue f ⟨k - 1, by omega⟩ < f x ∧
      IsMinOn φ {y : L | sortedValue f ⟨k - 1, by omega⟩ < f y} x := by
  have hne : {y : L | sortedValue f ⟨k - 1, by omega⟩ < f y}.Nonempty := by
    simpa [compl_sublevelFamily_eq_setOf_lt f hk1 hkp] using
      compl_sublevelFamily_nonempty f hk1 hkp
  rcases Set.exists_min_image _ φ (Set.toFinite _) hne with ⟨x, hx, hmin⟩
  exact ⟨x, hx, by simpa [isMinOn_iff] using hmin⟩

/-- Specialization of `problem42_exists_isMinOn` to real-valued ordinary submodular or ordinal
objectives `φ : Finset E → Q` over `Finset E`. -/
theorem problem42_exists_isMinOn_finset [Finite E] [LinearOrder P] [LinearOrder Q]
    (f : Finset E → P) (φ : Finset E → Q) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < numValues f) :
    ∃ X : Finset E, sortedValue f ⟨k - 1, by omega⟩ < f X ∧
      IsMinOn φ {Y : Finset E | sortedValue f ⟨k - 1, by omega⟩ < f Y} X :=
  problem42_exists_isMinOn f φ hk1 hkp

/-- Restricting a `(Q1)`-submodular function to any `Sublattice L` preserves `(Q1)`-submodularity.
-/
theorem IsQ1Submodular.comp_sublattice [Lattice L] [LE Q] {φ : L → Q}
    (hφ : IsQ1Submodular φ) (S : Sublattice L) : IsQ1Submodular (φ ∘ S.subtype) :=
  hφ.comp_latticeHom S.subtype

/-- Restricting a `(Q2)`-submodular function to any `Sublattice L` preserves `(Q2)`-submodularity.
-/
theorem IsQ2Submodular.comp_sublattice [Lattice L] [LT Q] {φ : L → Q}
    (hφ : IsQ2Submodular φ) (S : Sublattice L) : IsQ2Submodular (φ ∘ S.subtype) :=
  hφ.comp_latticeHom S.subtype

/-- Restricting a quasisubmodular function to any `Sublattice L` preserves quasisubmodularity. -/
theorem IsQuasisubmodular.comp_sublattice [Lattice L] [Preorder Q] {φ : L → Q}
    (hφ : IsQuasisubmodular φ) (S : Sublattice L) : IsQuasisubmodular (φ ∘ S.subtype) :=
  hφ.comp_latticeHom S.subtype

/-- Restricting an ordinary submodular function to any `Sublattice L` preserves ordinary
submodularity. -/
theorem isSubmodular_comp_sublattice {K : Type*} [Add K] [LE K] [Lattice L] {φ : L → K}
    (hφ : TauCeti.IsSubmodular φ) (S : Sublattice L) : TauCeti.IsSubmodular (φ ∘ S.subtype) :=
  hφ.comp_latticeHom S.subtype

/-- Ordinal uncrossing dominance for `(Q1)`-submodular objectives: if `x` is a global minimizer
of `φ` on `L`, then for any `y : L`, `φ (x ⊔ y) ≤ φ y`. -/
theorem IsQ1Submodular.apply_sup_le_of_isMinOn_univ [Lattice L] [Preorder Q] {φ : L → Q}
    (hφ : IsQ1Submodular φ) {x : L} (hx : IsMinOn φ Set.univ x) (y : L) :
    φ (x ⊔ y) ≤ φ y :=
  hφ.apply (x := x) (y := y) (hx (Set.mem_univ (x ⊓ y)))

/-- Ordinal uncrossing dominance for `(Q2)`-submodular objectives: if `φ x < φ (x ⊓ y)`, then
`φ (x ⊔ y) < φ y`. -/
theorem IsQ2Submodular.apply_sup_lt_of_lt_inf [Lattice L] [LT Q] {φ : L → Q}
    (hφ : IsQ2Submodular φ) {x y : L} (hx : φ x < φ (x ⊓ y)) :
    φ (x ⊔ y) < φ y :=
  hφ.apply hx

/-- Ordinal uncrossing dominance for `(Q2)`-submodular objectives in dual form (`inf`): if `y` is
a global minimizer of `φ` on `L`, then over a linear order `φ (x ⊓ y) ≤ φ x`. -/
theorem IsQ2Submodular.apply_inf_le_of_isMinOn_univ [Lattice L] [LinearOrder Q] {φ : L → Q}
    (hφ : IsQ2Submodular φ) {y : L} (hy : IsMinOn φ Set.univ y) (x : L) :
    φ (x ⊓ y) ≤ φ x := by
  by_contra hlt
  exact absurd (hφ.apply (lt_of_not_ge hlt)) (not_lt_of_ge (hy (Set.mem_univ (x ⊔ y))))

/-- Sublevel separation uncrossing for `(Q3)`-submodular constraints `f`: if `x` lies in
`sublevelFamily f k` and `x ⊓ y` lies in the complement, then `f (x ⊔ y) ≤ f y`. -/
theorem IsQ3Submodular.le_of_mem_sublevelFamily_of_inf_notMem [Lattice L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ3Submodular f) {k : ℕ} (hk1 : 1 ≤ k)
    (hkp : k ≤ numValues f) {x y : L} (hx : x ∈ sublevelFamily f k)
    (hinf : x ⊓ y ∉ sublevelFamily f k) :
    f (x ⊔ y) ≤ f y := by
  rw [mem_sublevelFamily_iff_le f hk1 hkp] at hx hinf
  exact hf.apply (lt_of_le_of_lt hx (lt_of_not_ge hinf))

/-- Sublevel complement uncrossing for `(Q1)`-submodular constraints `f`: if `y` lies in
`sublevelFamily f k` while `x ⊔ y ∉ sublevelFamily f k`, then `f (x ⊓ y) < f x`. -/
theorem IsQ1Submodular.inf_lt_of_mem_sublevelFamily_of_sup_notMem [Lattice L] [Finite L]
    [LinearOrder P] {f : L → P} (hf : IsQ1Submodular f) {k : ℕ} (hk1 : 1 ≤ k)
    (hkp : k ≤ numValues f) {x y : L} (hy : y ∈ sublevelFamily f k)
    (hsup : x ⊔ y ∉ sublevelFamily f k) :
    f (x ⊓ y) < f x := by
  rw [mem_sublevelFamily_iff_le f hk1 hkp] at hy hsup
  have hlt : f y < f (x ⊔ y) := lt_of_le_of_lt hy (lt_of_not_ge hsup)
  by_contra hle
  exact absurd (hf.apply (le_of_not_gt hle)) (not_le_of_gt hlt)

/-- For `k = 1` over `Finset E`, `{S : Finset E | a ∉ S}` is a sublattice of `Finset E`. -/
theorem isSublattice_notMem_finset [DecidableEq E] (a : E) :
    IsSublattice {S : Finset E | a ∉ S} := by
  refine ⟨fun S hS T hT ↦ ?_, fun S hS T hT ↦ ?_⟩
  · change a ∉ S ∪ T; simp only [Finset.mem_union, not_or]; exact ⟨hS, hT⟩
  · change a ∉ S ∩ T; simp only [Finset.mem_inter, not_and]; exact fun h ↦ absurd h hS

/-- For `k = 1` over `Finset E`, `{S : Finset E | b ∈ S}` is a sublattice of `Finset E`. -/
theorem isSublattice_mem_finset [DecidableEq E] (b : E) :
    IsSublattice {S : Finset E | b ∈ S} := by
  refine ⟨fun S hS T hT ↦ ?_, fun S hS T hT ↦ ?_⟩
  · change b ∈ S ∪ T; exact Finset.mem_union_left T hS
  · change b ∈ S ∩ T; exact Finset.mem_inter.mpr ⟨hS, hT⟩

/-- For `k = 1` over `Finset E`, `{S : Finset E | a ∈ S ∧ b ∉ S}` is a sublattice of
`Finset E`. -/
theorem isSublattice_mem_and_notMem_finset [DecidableEq E] (a b : E) :
    IsSublattice {S : Finset E | a ∈ S ∧ b ∉ S} :=
  (isSublattice_mem_finset a).inter (isSublattice_notMem_finset b)

/-- Birkhoff-type characterization of the complement of any finite nonempty sublattice `F` of
`Finset E`: an element `S : Finset E` lies outside `F` if and only if either some element `a`
common to all sets in `F` is absent from `S`, or some element `b` absent from all sets in `F`
belongs to `S`, or some implication `(∀ T ∈ F, a ∈ T → b ∈ T)` is violated (`a ∈ S ∧ b ∉ S`).
Equivalently, `Fᶜ` is the union of principal sublattices. -/
theorem mem_compl_sublattice_finset_iff [Finite E] [DecidableEq E] {F : Set (Finset E)}
    (hFne : F.Nonempty) (hFsub : IsSublattice F) (S : Finset E) :
    S ∉ F ↔
      (∃ a : E, (∀ T ∈ F, a ∈ T) ∧ a ∉ S) ∨
      (∃ b : E, (∀ T ∈ F, b ∉ T) ∧ b ∈ S) ∨
      (∃ a b : E, (∀ T ∈ F, a ∈ T → b ∈ T) ∧ a ∈ S ∧ b ∉ S) := by
  constructor
  · intro hSnot
    classical
    have hfinE : Fintype E := Fintype.ofFinite E
    let Ffin : Finset (Finset E) := (Set.toFinite F).toFinset
    have hFfin_mem : ∀ T : Finset E, T ∈ Ffin ↔ T ∈ F := fun T ↦ by simp [Ffin]
    have hFfin_ne : Ffin.Nonempty := by
      rcases hFne with ⟨T, hT⟩; exact ⟨T, (hFfin_mem T).mpr hT⟩
    let minF : Finset E := Ffin.inf' hFfin_ne id
    let maxF : Finset E := Ffin.sup' hFfin_ne id
    have hminF_mem : minF ∈ F :=
      hFsub.infClosed.finsetInf'_mem hFfin_ne (fun T hT ↦ (hFfin_mem T).mp hT)
    have hmaxF_mem : maxF ∈ F :=
      hFsub.supClosed.finsetSup'_mem hFfin_ne (fun T hT ↦ (hFfin_mem T).mp hT)
    by_cases hsubMin : minF ⊆ S
    · by_cases hsubMax : S ⊆ maxF
      · refine Or.inr (Or.inr ?_)
        by_contra hno
        push Not at hno
        have hwitness : ∀ a ∈ S, ∃ Ta ∈ F, a ∈ Ta ∧ Ta ⊆ S := by
          intro a haS
          let Fa : Finset (Finset E) := Ffin.filter (fun T ↦ a ∈ T)
          have hFa_ne : Fa.Nonempty := by
            have hmem_sup : a ∈ Ffin.sup' hFfin_ne id := hsubMax haS
            rw [Finset.mem_sup'] at hmem_sup
            rcases hmem_sup with ⟨T, hTF, haT⟩
            exact ⟨T, Finset.mem_filter.mpr ⟨hTF, haT⟩⟩
          let Ta : Finset E := Fa.inf' hFa_ne id
          have hTa_mem : Ta ∈ F :=
            hFsub.infClosed.finsetInf'_mem hFa_ne
              (fun T hT ↦ (hFfin_mem T).mp (Finset.mem_filter.mp hT).1)
          have ha_Ta : a ∈ Ta := by
            change a ∈ Fa.inf' hFa_ne id
            rw [Finset.mem_inf']; intro T hT; exact (Finset.mem_filter.mp hT).2
          have hTa_sub : Ta ⊆ S := by
            intro b hbTa; by_contra hbnot
            have himp : ∀ T ∈ F, a ∈ T → b ∈ T := fun T hTF haT ↦
              Finset.inf'_le (f := id) (Finset.mem_filter.mpr ⟨(hFfin_mem T).mpr hTF, haT⟩) hbTa
            exact hbnot (hno a b himp haS)
          exact ⟨Ta, hTa_mem, ha_Ta, hTa_sub⟩
        have hSne : S.Nonempty := by
          by_contra hSemp; rw [Finset.not_nonempty_iff_eq_empty] at hSemp; subst hSemp
          have hmin_emp : minF = ∅ := Finset.subset_empty.mp hsubMin
          rw [hmin_emp] at hminF_mem; exact hSnot hminF_mem
        choose Ta hTa_mem ha_Ta hTa_sub using fun a : {x // x ∈ S} ↦ hwitness a.1 a.2
        let Ssub : Finset {x // x ∈ S} := S.attach
        have hSsub_ne : Ssub.Nonempty := Finset.Nonempty.attach hSne
        have hSeq : S = Ssub.sup' hSsub_ne Ta := by
          ext b; simp only [Finset.mem_sup', Subtype.exists]
          constructor
          · intro hbS; exact ⟨b, hbS, by simp [Ssub], ha_Ta ⟨b, hbS⟩⟩
          · rintro ⟨a, haS, _, hbTa⟩; exact hTa_sub ⟨a, haS⟩ hbTa
        exact hSnot (hSeq ▸ hFsub.supClosed.finsetSup'_mem hSsub_ne (fun a _ ↦ hTa_mem a))
      · rw [Finset.not_subset] at hsubMax
        rcases hsubMax with ⟨b, hbS, hbnot⟩
        refine Or.inr (Or.inl ⟨b, fun T hTF hbT ↦ hbnot ?_, hbS⟩)
        exact Finset.le_sup' (f := id) ((hFfin_mem T).mpr hTF) hbT
    · rw [Finset.not_subset] at hsubMin
      rcases hsubMin with ⟨a, haMin, hanot⟩
      refine Or.inl ⟨a, fun T hTF ↦ ?_, hanot⟩
      exact Finset.inf'_le (f := id) ((hFfin_mem T).mpr hTF) haMin
  · rintro (⟨a, ha, hanot⟩ | ⟨b, hb, hbS⟩ | ⟨a, b, hab, haS, hbnot⟩) hSF
    · exact hanot (ha S hSF)
    · exact hb S hSF hbS
    · exact hbnot (hab S hSF haS)

/-- Birkhoff-type decomposition of the complement of a `1`-hierarchical lattice `F` (e.g.
`sublevelFamily f 1` for any `(Qh)`-submodular `f`) on `Finset E` as a union of principal
sublattices. -/
theorem finset_compl_sublattice_eq_union_principal_sublattices [Finite E] [DecidableEq E]
    {F : Set (Finset E)} (hFne : F.Nonempty) (hFsub : IsSublattice F) :
    Fᶜ =
      (⋃ a ∈ {a : E | ∀ T ∈ F, a ∈ T}, {S : Finset E | a ∉ S}) ∪
      (⋃ b ∈ {b : E | ∀ T ∈ F, b ∉ T}, {S : Finset E | b ∈ S}) ∪
      (⋃ a : E, ⋃ b ∈ {b : E | ∀ T ∈ F, a ∈ T → b ∈ T}, {S : Finset E | a ∈ S ∧ b ∉ S}) := by
  ext S
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [mem_compl_sublattice_finset_iff hFne hFsub S]
  simp only [or_assoc]

/-- Reduction of minimization over the complement `Fᶜ` of a finite nonempty sublattice `F` of
`Finset E`: for any candidate `X : Finset E` (in particular any feasible `X ∈ Fᶜ`),
`IsMinOn φ Fᶜ X` holds if and only if `φ X ≤ φ S` on every principal sublattice `{S | a ∉ S}`
(for `a` with `∀ T ∈ F, a ∈ T`), `{S | b ∈ S}` (for `b` with `∀ T ∈ F, b ∉ T`), and
`{S | a ∈ S ∧ b ∉ S}` (for `a, b` with `∀ T ∈ F, a ∈ T → b ∈ T`). -/
theorem isMinOn_compl_sublattice_iff_forall_principal_sublattices
    [Finite E] [DecidableEq E] [Preorder Q]
    {F : Set (Finset E)} (hFne : F.Nonempty) (hFsub : IsSublattice F)
    (φ : Finset E → Q) (X : Finset E) :
    IsMinOn φ Fᶜ X ↔
      (∀ a : E, (∀ T ∈ F, a ∈ T) →
        ∀ S ∈ ({S : Finset E | a ∉ S} : Set (Finset E)), φ X ≤ φ S) ∧
      (∀ b : E, (∀ T ∈ F, b ∉ T) →
        ∀ S ∈ ({S : Finset E | b ∈ S} : Set (Finset E)), φ X ≤ φ S) ∧
      (∀ a b : E, (∀ T ∈ F, a ∈ T → b ∈ T) →
        ∀ S ∈ ({S : Finset E | a ∈ S ∧ b ∉ S} : Set (Finset E)), φ X ≤ φ S) := by
  have hdecomp := finset_compl_sublattice_eq_union_principal_sublattices hFne hFsub
  constructor
  · intro hmin
    refine ⟨fun a ha S hS ↦ hmin ?_, fun b hb S hS ↦ hmin ?_,
      fun a b hab S hS ↦ hmin ?_⟩
    · rw [hdecomp]
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion ha hS))
    · rw [hdecomp]
      exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_biUnion hb hS))
    · rw [hdecomp]
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨a, Set.mem_biUnion hab hS⟩)
  · rintro ⟨ha, hb, hab⟩ S hS
    rw [hdecomp] at hS
    rcases hS with (hS | hS) | hS
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hS
      rcases hS with ⟨a, haF, haS⟩
      exact ha a haF S haS
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hS
      rcases hS with ⟨b, hbF, hbS⟩
      exact hb b hbF S hbS
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hS
      rcases hS with ⟨a, b, habF, hSab⟩
      exact hab a b habF S hSab

/-- Reduction of Problem `(4.2)` for `k = 1` to principal sublattices: for any `(Qh)`-submodular
function `f : Finset E → P` with `1 < numValues f`, a subset `X : Finset E` is a feasible global
minimizer of `φ : Finset E → Q` subject to `sortedValue f ⟨0, _⟩ < f X` if and only if `X`
satisfies the strict threshold and `φ X ≤ φ S` on every principal sublattice in the Birkhoff
decomposition of `(sublevelFamily f 1)ᶜ`. -/
theorem problem42_one_reduces_to_principal_sublattices
    [Finite E] [DecidableEq E] [LinearOrder P] [Preorder Q]
    {f : Finset E → P} (hf : IsQhSubmodular f) (hnum : 1 < numValues f)
    (φ : Finset E → Q) (X : Finset E) :
    (sortedValue f ⟨0, by omega⟩ < f X ∧
      IsMinOn φ {Y : Finset E | sortedValue f ⟨0, by omega⟩ < f Y} X) ↔
    sortedValue f ⟨0, by omega⟩ < f X ∧
      (∀ a : E, (∀ T ∈ sublevelFamily f 1, a ∈ T) →
        ∀ S ∈ ({S : Finset E | a ∉ S} : Set (Finset E)), φ X ≤ φ S) ∧
      (∀ b : E, (∀ T ∈ sublevelFamily f 1, b ∉ T) →
        ∀ S ∈ ({S : Finset E | b ∈ S} : Set (Finset E)), φ X ≤ φ S) ∧
      (∀ a b : E, (∀ T ∈ sublevelFamily f 1, a ∈ T → b ∈ T) →
        ∀ S ∈ ({S : Finset E | a ∈ S ∧ b ∉ S} : Set (Finset E)), φ X ≤ φ S) := by
  have hsub : (sublevelFamily f 1).Nonempty ∧ IsSublattice (sublevelFamily f 1) :=
    hf.isSublattice_sublevelFamily_one
  rw [← compl_sublevelFamily_eq_setOf_lt f le_rfl hnum,
    isMinOn_compl_sublattice_iff_forall_principal_sublattices hsub.1 hsub.2 φ X]

end ConstrainedMinimization

section Benchmark

/-- Concrete `(Qh)`-submodular function on `Finset (Fin 2) → ℤ` attaining `p = 3` distinct values
(`∅ ↦ 0`, `{0} ↦ 0`, `{1} ↦ 1`, `{0, 1} ↦ 2`). -/
def benchmarkQhFinTwo (X : Finset (Fin 2)) : ℤ :=
  if X = ∅ ∨ X = {0} then 0
  else if X = {1} then 1
  else 2

/-- Concrete ordinary submodular objective `φ : Finset (Fin 2) → ℝ` given by `φ X = 3` on `∅`,
`5` on `{0}`, `2` on `{1}`, and `1` on `{0, 1}`. -/
noncomputable def benchmarkObjFinTwo (X : Finset (Fin 2)) : ℝ :=
  if X = ∅ then 3
  else if X = {0} then 5
  else if X = {1} then 2
  else 1

@[simp]
private lemma benchmarkObjFinTwo_empty : benchmarkObjFinTwo ∅ = 3 := rfl

@[simp]
private lemma benchmarkObjFinTwo_singleton_zero : benchmarkObjFinTwo {0} = 5 := by
  have h : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  simp [benchmarkObjFinTwo, h]

@[simp]
private lemma benchmarkObjFinTwo_singleton_one : benchmarkObjFinTwo {1} = 2 := by
  have h1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp [benchmarkObjFinTwo, h1, h2]

@[simp]
private lemma benchmarkObjFinTwo_univ : benchmarkObjFinTwo {0, 1} = 1 := by
  have h1 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  simp [benchmarkObjFinTwo, h1, h2, h3]

/-- `benchmarkQhFinTwo` is `(Qh)`-submodular. -/
theorem isQhSubmodular_benchmarkQhFinTwo : IsQhSubmodular benchmarkQhFinTwo := by
  rw [isQhSubmodular_iff]
  have hdec : ∀ X Y : Finset (Fin 2),
      benchmarkQhFinTwo X = benchmarkQhFinTwo Y →
        (benchmarkQhFinTwo (X ⊔ Y) = benchmarkQhFinTwo X ∧
            benchmarkQhFinTwo (X ⊓ Y) = benchmarkQhFinTwo X) ∨
          benchmarkQhFinTwo (X ⊔ Y) < benchmarkQhFinTwo X ∨
          benchmarkQhFinTwo (X ⊓ Y) < benchmarkQhFinTwo X := by
    decide
  exact hdec

/-- `benchmarkObjFinTwo` is an ordinary submodular function (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_benchmarkObjFinTwo : TauCeti.IsSubmodular benchmarkObjFinTwo := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  rcases finset_fin2_pair_cases X Y with hXY | hYX | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sup_eq_right.mpr hXY, inf_eq_left.mpr hXY, add_comm]
  · rw [sup_eq_left.mpr hYX, inf_eq_right.mpr hYX]
  · have hunion : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
    have hinter : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
    rw [hunion, hinter]
    simp only [benchmarkObjFinTwo_univ, benchmarkObjFinTwo_empty,
      benchmarkObjFinTwo_singleton_zero, benchmarkObjFinTwo_singleton_one]
    exact_mod_cast (by decide : (1 : ℕ) + 3 ≤ 5 + 2)
  · have hunion : ({1} : Finset (Fin 2)) ⊔ {0} = {0, 1} := by decide
    have hinter : ({1} : Finset (Fin 2)) ⊓ {0} = ∅ := by decide
    rw [hunion, hinter]
    simp only [benchmarkObjFinTwo_univ, benchmarkObjFinTwo_empty,
      benchmarkObjFinTwo_singleton_one, benchmarkObjFinTwo_singleton_zero]
    exact_mod_cast (by decide : (1 : ℕ) + 3 ≤ 2 + 5)

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨i, hi⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
    · exact Or.inr (Or.inl (Fin.ext h1.symm))
    · have hi2 : i = 2 := by omega
      exact Or.inr (Or.inr (Fin.ext hi2))

/-- Benchmark verification on `Finset (Fin 2)`: `benchmarkQhFinTwo` is `(Qh)`-submodular and
attains `p = 3` distinct values (`0 < 1 < 2`), `benchmarkObjFinTwo` is ordinary submodular
(`TauCeti.IsSubmodular`), `benchmarkQhFinTwo` produces `1`- and `2`-hierarchical sublevel
lattices `{∅, {0}}` and `{∅, {0}, {1}}`, and `benchmarkObjFinTwo` attains its constrained minimum
over both complements at `{0, 1}`. -/
theorem benchmarkFinTwo_problem42 :
    IsQhSubmodular benchmarkQhFinTwo ∧
      TauCeti.IsSubmodular benchmarkObjFinTwo ∧
      numValues benchmarkQhFinTwo = 3 ∧
      IsKHierarchicalLattice 1 (sublevelFamily benchmarkQhFinTwo 1) ∧
      IsKHierarchicalLattice 2 (sublevelFamily benchmarkQhFinTwo 2) ∧
      ({0, 1} : Finset (Fin 2)) ∈ (sublevelFamily benchmarkQhFinTwo 1)ᶜ ∧
      IsMinOn benchmarkObjFinTwo (sublevelFamily benchmarkQhFinTwo 1)ᶜ {0, 1} ∧
      ({0, 1} : Finset (Fin 2)) ∈ (sublevelFamily benchmarkQhFinTwo 2)ᶜ ∧
      IsMinOn benchmarkObjFinTwo (sublevelFamily benchmarkQhFinTwo 2)ᶜ {0, 1} := by
  have hval : valueFinset benchmarkQhFinTwo = {0, 1, 2} := by
    ext z; rw [mem_valueFinset_iff]
    constructor
    · rintro ⟨X, rfl⟩; rcases finset_fin2_cases X with rfl | rfl | rfl | rfl <;> decide
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨∅, by decide⟩
      · exact ⟨{1}, by decide⟩
      · exact ⟨{0, 1}, by decide⟩
  have hnum : numValues benchmarkQhFinTwo = 3 := by
    rw [numValues_eq_card_valueFinset, hval]; decide
  let emb : Fin 3 ↪o ℤ :=
    { toFun := ![0, 1, 2]
      inj' := fun a b hab ↦ by
        rcases fin_three_cases a with rfl | rfl | rfl <;>
          rcases fin_three_cases b with rfl | rfl | rfl <;>
          first | rfl | exact absurd hab (by decide)
      map_rel_iff' := fun {a b} ↦ by
        rcases fin_three_cases a with rfl | rfl | rfl <;>
          rcases fin_three_cases b with rfl | rfl | rfl <;> decide }
  have hemb_mem : ∀ i : Fin 3, emb i ∈ valueFinset benchmarkQhFinTwo := by
    intro i; rw [hval]
    rcases fin_three_cases i with rfl | rfl | rfl <;> decide
  have hsort : sortedValue benchmarkQhFinTwo =
      (Fin.castOrderIso hnum).toOrderEmbedding.trans emb := by
    apply RelEmbedding.ext; intro i
    have huniq := Finset.orderEmbOfFin_unique' hnum hemb_mem
    have hcoe : (sortedValue benchmarkQhFinTwo : Fin (numValues benchmarkQhFinTwo) → ℤ) =
        ((valueFinset benchmarkQhFinTwo).orderEmbOfFin hnum : Fin 3 → ℤ) ∘ Fin.cast hnum := by
      ext j
      change (valueFinset benchmarkQhFinTwo).orderEmbOfFin rfl j =
        (valueFinset benchmarkQhFinTwo).orderEmbOfFin hnum (Fin.cast hnum j)
      exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
        (s := valueFinset benchmarkQhFinTwo) (i := j) (j := Fin.cast hnum j)
        (h := rfl) (h' := hnum)).mpr rfl
    have h1 := congrArg (fun (g : Fin (numValues benchmarkQhFinTwo) → ℤ) ↦ g i) hcoe
    rw [← huniq] at h1; exact h1
  have hzero : sortedValue benchmarkQhFinTwo ⟨0, by omega⟩ = 0 := by rw [hsort]; rfl
  have hone : sortedValue benchmarkQhFinTwo ⟨1, by omega⟩ = 1 := by rw [hsort]; rfl
  have hk1 : IsKHierarchicalLattice 1 (sublevelFamily benchmarkQhFinTwo 1) :=
    isQhSubmodular_benchmarkQhFinTwo.isKHierarchicalLattice_sublevelFamily (by decide) (by omega)
  have hk2 : IsKHierarchicalLattice 2 (sublevelFamily benchmarkQhFinTwo 2) :=
    isQhSubmodular_benchmarkQhFinTwo.isKHierarchicalLattice_sublevelFamily (by decide) (by omega)
  have hcompl1_mem : ({0, 1} : Finset (Fin 2)) ∈ (sublevelFamily benchmarkQhFinTwo 1)ᶜ := by
    rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
      hzero]
    have hv : benchmarkQhFinTwo {0, 1} = 2 := by decide
    omega
  have hcompl2_mem : ({0, 1} : Finset (Fin 2)) ∈ (sublevelFamily benchmarkQhFinTwo 2)ᶜ := by
    rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
      hone]
    have hv : benchmarkQhFinTwo {0, 1} = 2 := by decide
    omega
  have hmin1 : IsMinOn benchmarkObjFinTwo (sublevelFamily benchmarkQhFinTwo 1)ᶜ {0, 1} := by
    intro X hX
    change benchmarkObjFinTwo {0, 1} ≤ benchmarkObjFinTwo X
    rw [benchmarkObjFinTwo_univ]
    rcases finset_fin2_cases X with rfl | rfl | rfl | rfl
    · rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
        hzero] at hX
      exact absurd (by decide : benchmarkQhFinTwo ∅ ≤ 0) hX
    · rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
        hzero] at hX
      exact absurd (by decide : benchmarkQhFinTwo {0} ≤ 0) hX
    · rw [benchmarkObjFinTwo_singleton_one]; norm_num
    · rw [benchmarkObjFinTwo_univ]
  have hmin2 : IsMinOn benchmarkObjFinTwo (sublevelFamily benchmarkQhFinTwo 2)ᶜ {0, 1} := by
    intro X hX
    change benchmarkObjFinTwo {0, 1} ≤ benchmarkObjFinTwo X
    rw [benchmarkObjFinTwo_univ]
    rcases finset_fin2_cases X with rfl | rfl | rfl | rfl
    · rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
        hone] at hX
      exact absurd (by decide : benchmarkQhFinTwo ∅ ≤ 1) hX
    · rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
        hone] at hX
      exact absurd (by decide : benchmarkQhFinTwo {0} ≤ 1) hX
    · rw [Set.mem_compl_iff, mem_sublevelFamily_iff_le benchmarkQhFinTwo (by decide) (by omega),
        hone] at hX
      exact absurd (by decide : benchmarkQhFinTwo {1} ≤ 1) hX
    · rw [benchmarkObjFinTwo_univ]
  exact ⟨isQhSubmodular_benchmarkQhFinTwo, isSubmodular_benchmarkObjFinTwo, hnum, hk1, hk2,
    hcompl1_mem, hmin1, hcompl2_mem, hmin2⟩

end Benchmark

end Papers.arxiv_2602_16203
