module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "On The Number of
   Irreducible FAT Colorings", arXiv:2606.22374, https://arxiv.org/abs/2606.22374v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2606_22374.Coarsening
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Irreducible FAT Colorings of $K_{s-1} \cup K_1$ for $s \ge 3$

This module formalizes the case $s \ge 3$ of Section 3 (The Main Result) of Saeed Shaebani,
*On The Number of Irreducible FAT Colorings* (`arXiv:2606.22374`), classifying all irreducible FAT
colorings of `completePlusIsolated s` (`K_{s-1} ∪ K_1` on `Fin s`, with isolated vertex `0` and
clique `{1, …, s - 1}`) into `isolatedSplitColoring s` (`{{0}, {1, …, s - 1}}`, when `{0}` is a
color class) and `mergedZeroColoring s j` (`f_j` for `1 ≤ j ≤ s - 1`, when `{0}` is not a color
class), proving under standard Lean axioms that `completePlusIsolated s` has `s` irreducible FAT
colorings.

## Main declarations

* `Papers.arxiv_2606_22374.completePlusIsolated`, `completePlusIsolatedIsoSum`: the graph
  `K_{s-1} ∪ K_1` on `Fin s` and its isomorphism with
  `(⊤ : SimpleGraph (Fin 1)) ⊕g completeGraph (Fin (s - 1))`.
* `Papers.arxiv_2606_22374.isolatedSplitColoring`,
  `eq_isolatedSplitColoring_of_singleton_zero_mem`,
  `isIrreducibleFatColoring_isolatedSplitColoring`: the `2`-coloring `{{0}, {1, …, s - 1}}`, its
  uniqueness among FAT colorings with `{0}` as a color class, and its irreducibility.
* `Papers.arxiv_2606_22374.mergedZeroColoring`, `isIrreducibleFatColoring_mergedZeroColoring`,
  `exists_mergedZeroColoring_of_isIrreducibleFatColoring_of_notMem`: the `(s - 1)`-colorings `f_j`
  for `j ≠ 0`, their irreducibility, and completeness when `{0}` is not a color class.
* `Papers.arxiv_2606_22374.isIrreducibleFatColoring_completePlusIsolated_iff`,
  `ncard_irreducibleFatColorings_completePlusIsolated`: full classification and exact count `s`.

## Source correspondence

* `Irreducible.tex`, Lines 291–295: `completePlusIsolated`,
  `completePlusIsolatedIsoSum`, neighbor-set and degree lemmas.
* `Irreducible.tex`, Lines 303–335: `isolatedSplitColoring`,
  `isFatColoringWith_isolatedSplitColoring`, `eq_isolatedSplitColoring_of_singleton_zero_mem`,
  `singleton_zero_mem_of_le_isolatedSplitColoring`,
  `isIrreducibleFatColoring_isolatedSplitColoring`.
* `Irreducible.tex`, Lines 337–390: `mergedZeroColoring`,
  `isFatColoringWith_mergedZeroColoring`, `eq_singletonPartition_of_lt_mergedZeroColoring`,
  `not_isFatColoring_singletonPartition_completePlusIsolated`,
  `isIrreducibleFatColoring_mergedZeroColoring`,
  `exists_strictlyCoarsens_mergedZeroColoring_of_notMem`,
  `exists_mergedZeroColoring_of_isIrreducibleFatColoring_of_notMem`.
* `Irreducible.tex`, Lines 392–396:
  `isIrreducibleFatColoring_completePlusIsolated_iff`,
  `ncard_irreducibleFatColorings_completePlusIsolated`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_22374

open Finset SimpleGraph

/-! ### The graph $K_{s-1} \cup K_1$ on `Fin s` -/

/-- The graph `K_{s-1} ∪ K_1` on vertex set `Fin s = {0, 1, …, s - 1}`, in which vertex `0` is
isolated and vertices `{1, …, s - 1}` form a clique. -/
def completePlusIsolated (s : ℕ) : SimpleGraph (Fin s) where
  Adj i j := i ≠ j ∧ i.val ≠ 0 ∧ j.val ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem completePlusIsolated_adj (s : ℕ) (i j : Fin s) :
    (completePlusIsolated s).Adj i j ↔ i ≠ j ∧ i.val ≠ 0 ∧ j.val ≠ 0 := by
  rfl

private def finSplitZeroEquiv {s : ℕ} (hs : 1 ≤ s) : Fin s ≃ Fin 1 ⊕ Fin (s - 1) where
  toFun i := if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by have := i.isLt; omega⟩
  invFun
    | Sum.inl _ => ⟨0, hs⟩
    | Sum.inr j => ⟨j.val + 1, by have := j.isLt; omega⟩
  left_inv i := by
    by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceDIte]
    · exact Fin.ext hi.symm
    · exact Fin.ext (by dsimp; omega)
  right_inv := fun | Sum.inl a => by simp [Subsingleton.elim a 0] | Sum.inr _ => by simp

/-- For `1 ≤ s`, `completePlusIsolated s` is isomorphic as a simple graph to the disjoint union
`(⊤ : SimpleGraph (Fin 1)) ⊕g completeGraph (Fin (s - 1))` (`K_1 ⊔ K_{s-1}`). -/
def completePlusIsolatedIsoSum {s : ℕ} (hs : 1 ≤ s) :
    completePlusIsolated s ≃g (⊤ : SimpleGraph (Fin 1)) ⊕g completeGraph (Fin (s - 1)) where
  toEquiv := finSplitZeroEquiv hs
  map_rel_iff' {i j} := by
    dsimp [finSplitZeroEquiv]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte, sum_adj, top_adj, ne_eq, Fin.ext_iff,
        completePlusIsolated_adj, not_false_eq_true, and_true]
      omega

/-- Any vertex of `completePlusIsolated s` with value `0` has empty neighbor set. -/
theorem neighborSet_completePlusIsolated_of_val_eq_zero {s : ℕ} {v : Fin s} (hv : v.val = 0) :
    (completePlusIsolated s).neighborSet v = ∅ := by
  ext x
  simp [hv]

@[simp]
theorem neighborSet_completePlusIsolated_zero {s : ℕ} (hs : 1 ≤ s) :
    (completePlusIsolated s).neighborSet ⟨0, hs⟩ = ∅ :=
  neighborSet_completePlusIsolated_of_val_eq_zero rfl

/-- Any vertex of `completePlusIsolated s` with value `0` has degree `0`. -/
theorem ncard_neighborSet_completePlusIsolated_of_val_eq_zero {s : ℕ} {v : Fin s}
    (hv : v.val = 0) : ((completePlusIsolated s).neighborSet v).ncard = 0 := by
  simp [neighborSet_completePlusIsolated_of_val_eq_zero hv]

private theorem edgeCount_completePlusIsolated_of_val_eq_zero {s : ℕ} {v : Fin s}
    (hv : v.val = 0) (S : Set (Fin s)) :
    edgeCount (completePlusIsolated s) v S = 0 := by
  rw [edgeCount_def, neighborSet_completePlusIsolated_of_val_eq_zero hv, Set.empty_inter,
    Set.ncard_empty]

/-- For `i : Fin s` with `i ≠ 0`, the neighbor set of `i` in `completePlusIsolated s` is
`{0, i}ᶜ`. -/
theorem neighborSet_completePlusIsolated_of_val_ne_zero {s : ℕ} (hs : 1 ≤ s) {i : Fin s}
    (hi : i.val ≠ 0) :
    (completePlusIsolated s).neighborSet i = ({⟨0, hs⟩, i} : Set (Fin s))ᶜ := by
  ext x
  simp only [mem_neighborSet, completePlusIsolated_adj, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  exact ⟨fun ⟨hne, _, hx0⟩ ↦ ⟨fun h ↦ hx0 (h ▸ rfl), Ne.symm hne⟩,
    fun ⟨hx0, hne⟩ ↦ ⟨Ne.symm hne, hi, fun h ↦ hx0 (Fin.ext h)⟩⟩

/-- For `s ≥ 2` and `i : Fin s` with `i ≠ 0`, vertex `i` has degree `s - 2` in
`completePlusIsolated s`. -/
theorem ncard_neighborSet_completePlusIsolated_of_val_ne_zero {s : ℕ} (hs : 2 ≤ s) {i : Fin s}
    (hi : i.val ≠ 0) :
    ((completePlusIsolated s).neighborSet i).ncard = s - 2 := by
  have hs1 : 1 ≤ s := by omega
  rw [neighborSet_completePlusIsolated_of_val_ne_zero hs1 hi]
  have hsum := Set.ncard_add_ncard_compl ({⟨0, hs1⟩, i} : Set (Fin s))
  have hne : (⟨0, hs1⟩ : Fin s) ≠ i := fun h ↦ hi (Fin.ext_iff.mp h).symm
  rw [Set.ncard_pair hne, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  omega

/-! ### Part 1: Irreducible FAT colorings with `{0}` as a color class -/

/-- The partition `{{0}, {1, …, s - 1}}` of `Fin s` separating vertex `0` from `{1, …, s - 1}`. -/
noncomputable def isolatedSplitColoring (s : ℕ) : Finpartition (Set.univ : Set (Fin s)) :=
  Finpartition.ofFibers (fun i : Fin s ↦ decide (i.val = 0))

theorem isolatedSplitColoring_def (s : ℕ) :
    isolatedSplitColoring s = Finpartition.ofFibers (fun i : Fin s ↦ decide (i.val = 0)) := by
  rfl

theorem partOf_isolatedSplitColoring_of_val_eq_zero {s : ℕ} {v : Fin s} (hv : v.val = 0) :
    partOf (isolatedSplitColoring s) v = {v} := by
  rw [isolatedSplitColoring, partOf_ofFibers]
  ext x
  simp [hv, Fin.ext_iff]

theorem partOf_isolatedSplitColoring_of_val_ne_zero {s : ℕ} (hs : 1 ≤ s) {v : Fin s}
    (hv : v.val ≠ 0) :
    partOf (isolatedSplitColoring s) v = ({⟨0, hs⟩} : Set (Fin s))ᶜ := by
  rw [isolatedSplitColoring, partOf_ofFibers]
  ext x
  simp [hv, Fin.ext_iff]

/-- For `s ≥ 2`, the color classes of `isolatedSplitColoring s` are `{0}` and `{0}ᶜ`. -/
theorem parts_isolatedSplitColoring {s : ℕ} (hs : 2 ≤ s) :
    (isolatedSplitColoring s).parts =
      {({⟨0, by omega⟩} : Set (Fin s)), ({⟨0, by omega⟩} : Set (Fin s))ᶜ} := by
  let z₀ : Fin s := ⟨0, by omega⟩
  let v₁ : Fin s := ⟨1, by omega⟩
  ext U
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr ((isolatedSplitColoring s).ne_bot hU)
    rw [eq_partOf_of_mem hU hx]
    by_cases hx0 : x.val = 0
    · exact (Fin.ext hx0 : x = z₀) ▸ Or.inl (partOf_isolatedSplitColoring_of_val_eq_zero rfl)
    · exact Or.inr (partOf_isolatedSplitColoring_of_val_ne_zero (by omega) hx0)
  · rintro (rfl | rfl)
    · exact partOf_isolatedSplitColoring_of_val_eq_zero (v := z₀) rfl ▸
        partOf_mem (isolatedSplitColoring s) z₀
    · have hv₁ : v₁.val ≠ 0 := by simp [v₁]
      exact partOf_isolatedSplitColoring_of_val_ne_zero (by omega) hv₁ ▸
        partOf_mem (isolatedSplitColoring s) v₁

theorem singleton_zero_mem_isolatedSplitColoring {s : ℕ} (hs : 1 ≤ s) :
    ({⟨0, hs⟩} : Set (Fin s)) ∈ (isolatedSplitColoring s).parts :=
  partOf_isolatedSplitColoring_of_val_eq_zero (v := ⟨0, hs⟩) rfl ▸
    partOf_mem (isolatedSplitColoring s) ⟨0, hs⟩

theorem card_parts_isolatedSplitColoring {s : ℕ} (hs : 2 ≤ s) :
    #(isolatedSplitColoring s).parts = 2 := by
  rw [parts_isolatedSplitColoring hs, Finset.card_pair]
  exact fun h ↦ (h ▸ Set.mem_singleton (⟨0, by omega⟩ : Fin s)) (Set.mem_singleton _)

/-- The partition `isolatedSplitColoring s` (`{{0}, {1, …, s - 1}}`) is a FAT coloring of
`completePlusIsolated s` with parameters `α = 0` and `β = 1`. -/
theorem isFatColoringWith_isolatedSplitColoring (s : ℕ) :
    IsFatColoringWith (completePlusIsolated s) (isolatedSplitColoring s) 0 1 := by
  refine isFatColoringWith_iff.mpr ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, fun v U hU ↦ ?_⟩
  by_cases hv0 : v.val = 0
  · simp [ncard_neighborSet_completePlusIsolated_of_val_eq_zero hv0,
      edgeCount_completePlusIsolated_of_val_eq_zero hv0]
  · have hs1 : 1 ≤ s := Nat.zero_lt_of_lt v.isLt
    refine ⟨fun hvU ↦ ?_, fun hvU ↦ ?_⟩
    · rw [eq_partOf_of_mem hU hvU, partOf_isolatedSplitColoring_of_val_ne_zero hs1 hv0, one_mul]
      have hsub : (completePlusIsolated s).neighborSet v ⊆ ({⟨0, hs1⟩} : Set (Fin s))ᶜ :=
        fun x hx ↦ by simpa [Fin.ext_iff] using ((completePlusIsolated_adj s v x).mp hx).2.2
      rw [edgeCount_def, Set.inter_eq_self_of_subset_left hsub]
    · rw [zero_mul]
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr ((isolatedSplitColoring s).ne_bot hU)
      have hw0 : w.val = 0 := by_contra fun hne ↦ hvU (by
        rw [eq_partOf_of_mem hU hw, partOf_isolatedSplitColoring_of_val_ne_zero hs1 hne]
        simp [Fin.ext_iff, hv0])
      rw [eq_partOf_of_mem hU hw, partOf_isolatedSplitColoring_of_val_eq_zero hw0]
      exact_mod_cast edgeCount_singleton_of_not_adj (G := completePlusIsolated s) (by simp [hw0])

/-- For `s ≥ 2`, `isolatedSplitColoring s` is a FAT `2`-coloring of `completePlusIsolated s`. -/
theorem isFatKColoring_isolatedSplitColoring {s : ℕ} (hs : 2 ≤ s) :
    IsFatKColoring (completePlusIsolated s) 2 (isolatedSplitColoring s) :=
  isFatKColoring_iff.mpr ⟨card_parts_isolatedSplitColoring hs, 0, 1,
    isFatColoringWith_isolatedSplitColoring s⟩

/-- For `s ≥ 3`, `isolatedSplitColoring s` (`{{0}, {1, …, s - 1}}`) is the unique FAT coloring of
`completePlusIsolated s` having `{0}` as a color class. -/
theorem eq_isolatedSplitColoring_of_singleton_zero_mem {s : ℕ} (hs : 3 ≤ s)
    {W : Finpartition (Set.univ : Set (Fin s))}
    (hfat : IsFatColoring (completePlusIsolated s) W)
    (h0 : ({⟨0, by omega⟩} : Set (Fin s)) ∈ W.parts) :
    W = isolatedSplitColoring s := by
  let z₀ : Fin s := ⟨0, by omega⟩
  let v₁ : Fin s := ⟨1, by omega⟩
  have hv₁0 : v₁.val ≠ 0 := by simp [v₁]
  have hv₁_not_z₀ : v₁ ∉ ({z₀} : Set (Fin s)) := by simp [z₀, v₁]
  obtain ⟨α, β, hW⟩ := isFatColoring_iff.mp hfat
  have htwo : ∀ U ∈ W.parts, U = {z₀} ∨ U = partOf W v₁ := by
    intro U hU
    by_contra hnot
    push Not at hnot
    obtain ⟨hUz₀, hUv₁⟩ := hnot
    have hv₁U : v₁ ∉ U := fun hv ↦ hUv₁ (eq_partOf_of_mem hU hv)
    have heq_nat : edgeCount (completePlusIsolated s) v₁ {z₀} =
        edgeCount (completePlusIsolated s) v₁ U :=
      Nat.cast_injective ((hW.edgeCount_eq_of_notMem h0 hv₁_not_z₀).trans
        (hW.edgeCount_eq_of_notMem hU hv₁U).symm)
    have he_z₀ : edgeCount (completePlusIsolated s) v₁ {z₀} = 0 :=
      edgeCount_singleton_of_not_adj (by simp [z₀])
    have hsub : U ⊆ (completePlusIsolated s).neighborSet v₁ := fun u hu ↦
      ⟨fun h ↦ hv₁U (h ▸ hu), hv₁0, fun hu0 ↦
        Set.disjoint_left.mp (W.disjoint hU h0 hUz₀) hu
          ((Fin.ext hu0 : u = z₀) ▸ Set.mem_singleton z₀)⟩
    rw [he_z₀, edgeCount_eq_ncard_of_subset hsub] at heq_nat
    exact W.ne_bot hU ((Set.ncard_eq_zero).mp heq_nat.symm)
  have hpart_ne_zero : ∀ y : Fin s, y.val ≠ 0 → partOf W y = partOf W v₁ := fun y hy0 ↦
    (htwo (partOf W y) (partOf_mem W y)).resolve_left fun h ↦
      hy0 (Fin.ext_iff.mp (Set.mem_singleton_iff.mp (h ▸ mem_partOf_self W y)))
  have hv₁_eq_compl : partOf W v₁ = ({z₀} : Set (Fin s))ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hy hyz ↦ ?_, fun hy ↦ hpart_ne_zero y (fun h ↦ hy (Fin.ext h)) ▸
        mem_partOf_self W y⟩
    subst hyz
    exact hv₁_not_z₀ (((eq_partOf_of_mem (partOf_mem W v₁) hy).trans
      (eq_partOf_of_mem h0 (Set.mem_singleton z₀)).symm) ▸ mem_partOf_self W v₁)
  refine ext_partOf fun x ↦ ?_
  by_cases hx0 : x.val = 0
  · rw [(Fin.ext hx0 : x = z₀), ← eq_partOf_of_mem h0 (Set.mem_singleton z₀),
      partOf_isolatedSplitColoring_of_val_eq_zero rfl]
  · rw [hpart_ne_zero x hx0, hv₁_eq_compl,
      partOf_isolatedSplitColoring_of_val_ne_zero (by omega) hx0]

/-- Every partition `X` that refines `isolatedSplitColoring s` retains `{0}` as a color class. -/
theorem singleton_zero_mem_of_le_isolatedSplitColoring {s : ℕ} (hs : 3 ≤ s)
    {X : Finpartition (Set.univ : Set (Fin s))} (hX : X ≤ isolatedSplitColoring s) :
    ({⟨0, by omega⟩} : Set (Fin s)) ∈ X.parts := by
  let z₀ : Fin s := ⟨0, by omega⟩
  have hsub := partOf_isolatedSplitColoring_of_val_eq_zero (v := z₀) rfl ▸
    le_iff_forall_partOf_subset.mp hX z₀
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (mem_partOf_self X z₀)) ▸
    partOf_mem X z₀

/-- For `s ≥ 3`, `isolatedSplitColoring s` (`{{0}, {1, …, s - 1}}`) is an irreducible FAT
coloring of `completePlusIsolated s`. -/
theorem isIrreducibleFatColoring_isolatedSplitColoring {s : ℕ} (hs : 3 ≤ s) :
    IsIrreducibleFatColoring (completePlusIsolated s) (isolatedSplitColoring s) := by
  refine isIrreducibleFatColoring_iff.mpr
    ⟨(isFatColoringWith_isolatedSplitColoring s).isFatColoring, fun Q hQ hPQ ↦ ?_⟩
  rw [coarsens_iff] at hPQ
  exact (eq_isolatedSplitColoring_of_singleton_zero_mem hs hQ
    (singleton_zero_mem_of_le_isolatedSplitColoring hs hPQ)).symm

/-- For `s ≥ 3`, `isolatedSplitColoring s` is the unique irreducible FAT coloring of
`completePlusIsolated s` having `{0}` as a color class. -/
theorem isIrreducibleFatColoring_and_singleton_zero_mem_iff {s : ℕ} (hs : 3 ≤ s)
    {P : Finpartition (Set.univ : Set (Fin s))} :
    IsIrreducibleFatColoring (completePlusIsolated s) P ∧
        ({⟨0, by omega⟩} : Set (Fin s)) ∈ P.parts ↔
      P = isolatedSplitColoring s :=
  ⟨fun ⟨hirr, h0⟩ ↦
    eq_isolatedSplitColoring_of_singleton_zero_mem hs (isIrreducibleFatColoring_iff.mp hirr).1 h0,
    fun h ↦ h ▸ ⟨isIrreducibleFatColoring_isolatedSplitColoring hs,
      singleton_zero_mem_isolatedSplitColoring (by omega)⟩⟩

/-! ### Part 2: Irreducible FAT colorings without `{0}` as a color class -/

/-- For `j : Fin s` with `j ≠ 0`, the `(s - 1)`-coloring `f_j` of `Fin s` whose color classes are
`{0, j}` together with the singletons `{i}` for `i ∉ {0, j}`. -/
noncomputable def mergedZeroColoring (s : ℕ) (j : Fin s) :
    Finpartition (Set.univ : Set (Fin s)) :=
  Finpartition.ofFibers (fun i : Fin s ↦ if i.val = 0 then j else i)

theorem mergedZeroColoring_def (s : ℕ) (j : Fin s) :
    mergedZeroColoring s j =
      Finpartition.ofFibers (fun i : Fin s ↦ if i.val = 0 then j else i) := by
  rfl

theorem partOf_mergedZeroColoring_of_val_eq_zero {s : ℕ} (j : Fin s) {v : Fin s}
    (hv : v.val = 0) :
    partOf (mergedZeroColoring s j) v = {v, j} := by
  rw [mergedZeroColoring, partOf_ofFibers]
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hv, ↓reduceIte, Set.mem_insert_iff]
  split_ifs with hx
  · simp [Fin.ext (hx.trans hv.symm)]
  · have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    simp [hxv]

theorem partOf_mergedZeroColoring_self {s : ℕ} (j : Fin s) :
    partOf (mergedZeroColoring s j) j = {⟨0, Nat.zero_lt_of_lt j.isLt⟩, j} := by
  let z₀ : Fin s := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hmem : j ∈ partOf (mergedZeroColoring s j) z₀ := by
    rw [partOf_mergedZeroColoring_of_val_eq_zero j rfl]
    exact Set.mem_insert_of_mem z₀ (Set.mem_singleton j)
  rw [← eq_partOf_of_mem (partOf_mem (mergedZeroColoring s j) z₀) hmem,
    partOf_mergedZeroColoring_of_val_eq_zero j rfl]

theorem partOf_mergedZeroColoring_of_ne {s : ℕ} {j i : Fin s} (hi0 : i.val ≠ 0) (hij : i ≠ j) :
    partOf (mergedZeroColoring s j) i = {i} := by
  rw [mergedZeroColoring, partOf_ofFibers]
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hi0, ↓reduceIte]
  split_ifs with hx
  · have hxi : x ≠ i := fun h ↦ hi0 (h ▸ hx)
    simp [hij.symm, hxi]
  · rfl

/-- Explicit description of the color classes of `mergedZeroColoring s j`: `{0, j}` together with
all singletons `{i}` for `i ∉ {0, j}`. -/
theorem mem_parts_mergedZeroColoring_iff {s : ℕ} (j : Fin s) {U : Set (Fin s)} :
    U ∈ (mergedZeroColoring s j).parts ↔
      U = {⟨0, Nat.zero_lt_of_lt j.isLt⟩, j} ∨ ∃ i : Fin s, i.val ≠ 0 ∧ i ≠ j ∧ U = {i} := by
  let z₀ : Fin s := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr ((mergedZeroColoring s j).ne_bot hU)
    rw [eq_partOf_of_mem hU hx]
    by_cases hx0 : x.val = 0
    · exact (Fin.ext hx0 : x = z₀) ▸ Or.inl (partOf_mergedZeroColoring_of_val_eq_zero j rfl)
    · by_cases hxj : x = j
      · rw [hxj]
        exact Or.inl (partOf_mergedZeroColoring_self j)
      · exact Or.inr ⟨x, hx0, hxj, partOf_mergedZeroColoring_of_ne hx0 hxj⟩
  · rintro (rfl | ⟨i, hi0, hij, rfl⟩)
    · exact partOf_mergedZeroColoring_self j ▸ partOf_mem (mergedZeroColoring s j) j
    · exact partOf_mergedZeroColoring_of_ne hi0 hij ▸ partOf_mem (mergedZeroColoring s j) i

/-- For `j ≠ 0`, `mergedZeroColoring s j` has `s - 1` color classes. -/
theorem card_parts_mergedZeroColoring {s : ℕ} {j : Fin s} (hj : j.val ≠ 0) :
    #(mergedZeroColoring s j).parts = s - 1 := by
  classical
  let z₀ : Fin s := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hP₀_mem : ({z₀, j} : Set (Fin s)) ∈ (mergedZeroColoring s j).parts :=
    partOf_mergedZeroColoring_self j ▸ partOf_mem (mergedZeroColoring s j) j
  have hsum := sum_ncard_parts (mergedZeroColoring s j) Set.univ
  simp only [Set.univ_inter, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  rw [← Finset.sum_erase_add _ _ hP₀_mem] at hsum
  have hP₀_card : ({z₀, j} : Set (Fin s)).ncard = 2 :=
    Set.ncard_pair fun hzj ↦ hj (Fin.ext_iff.mp hzj).symm
  have herase : ∀ U ∈ (mergedZeroColoring s j).parts.erase {z₀, j}, U.ncard = 1 := fun U hU ↦
    ((mem_parts_mergedZeroColoring_iff j).mp (Finset.mem_erase.mp hU).2).elim
      (fun h ↦ False.elim ((Finset.mem_erase.mp hU).1 h))
      fun ⟨i, _, _, hUi⟩ ↦ hUi ▸ Set.ncard_singleton i
  rw [Finset.sum_congr rfl herase, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem hP₀_mem, hP₀_card] at hsum
  have hpos : 1 ≤ #(mergedZeroColoring s j).parts := Finset.card_pos.mpr ⟨{z₀, j}, hP₀_mem⟩
  omega

/-- For `j ≠ 0`, `{0}` is not a color class of `mergedZeroColoring s j`. -/
theorem singleton_zero_notMem_mergedZeroColoring {s : ℕ} (hs : 1 ≤ s) {j : Fin s}
    (hj : j.val ≠ 0) :
    ({⟨0, hs⟩} : Set (Fin s)) ∉ (mergedZeroColoring s j).parts := by
  let z₀ : Fin s := ⟨0, hs⟩
  intro hmem
  have heq : ({z₀} : Set (Fin s)) = {z₀, j} :=
    (eq_partOf_of_mem hmem (Set.mem_singleton z₀)).trans
      (partOf_mergedZeroColoring_of_val_eq_zero j rfl)
  exact hj (Fin.ext_iff.mp (Set.mem_singleton_iff.mp
    (heq.symm ▸ Set.mem_insert_of_mem z₀ (Set.mem_singleton j))))

/-- The map `j ↦ mergedZeroColoring s j` is injective on `Fin s`. -/
theorem mergedZeroColoring_injective (s : ℕ) :
    Function.Injective (mergedZeroColoring s) := by
  intro j₁ j₂ h
  have hs0 : 0 < s := Nat.zero_lt_of_lt j₁.isLt
  let z₀ : Fin s := ⟨0, hs0⟩
  have hp : partOf (mergedZeroColoring s j₁) z₀ = partOf (mergedZeroColoring s j₂) z₀ := by rw [h]
  rw [partOf_mergedZeroColoring_of_val_eq_zero j₁ rfl,
    partOf_mergedZeroColoring_of_val_eq_zero j₂ rfl] at hp
  by_cases hj₁ : j₁ = z₀
  · rw [hj₁] at hp ⊢
    have hj₂_mem : j₂ ∈ ({z₀, z₀} : Set (Fin s)) :=
      hp ▸ Set.mem_insert_of_mem z₀ (Set.mem_singleton j₂)
    exact (Set.mem_insert_iff.mp hj₂_mem).elim Eq.symm fun h' ↦ (Set.mem_singleton_iff.mp h').symm
  · have hj₁_mem : j₁ ∈ ({z₀, j₂} : Set (Fin s)) :=
      hp ▸ Set.mem_insert_of_mem z₀ (Set.mem_singleton j₁)
    exact (Set.mem_insert_iff.mp hj₁_mem).elim (fun h0 ↦ False.elim (hj₁ h0))
      Set.mem_singleton_iff.mp

@[simp]
theorem mergedZeroColoring_eq_iff {s : ℕ} {j₁ j₂ : Fin s} :
    mergedZeroColoring s j₁ = mergedZeroColoring s j₂ ↔ j₁ = j₂ :=
  (mergedZeroColoring_injective s).eq_iff

/-- For `s ≥ 3` and `j ≠ 0`, `mergedZeroColoring s j` (`f_j`) is a FAT coloring of
`completePlusIsolated s` with parameters `α = 1 / (s - 2)` and `β = 0`. -/
theorem isFatColoringWith_mergedZeroColoring {s : ℕ} (hs : 3 ≤ s) {j : Fin s} (hj : j.val ≠ 0) :
    IsFatColoringWith (completePlusIsolated s) (mergedZeroColoring s j)
      (1 / ((s : ℝ) - 2)) 0 := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  refine isFatColoringWith_iff.mpr ⟨by positivity, div_le_one_of_le₀ hs_real (by linarith),
    le_rfl, zero_le_one, fun v U hU ↦ ?_⟩
  by_cases hv0 : v.val = 0
  · simp [ncard_neighborSet_completePlusIsolated_of_val_eq_zero hv0,
      edgeCount_completePlusIsolated_of_val_eq_zero hv0]
  · have hdeg : ((completePlusIsolated s).neighborSet v).ncard = s - 2 :=
      ncard_neighborSet_completePlusIsolated_of_val_ne_zero (by omega) hv0
    have hdeg_real : (((s - 2 : ℕ) : ℝ)) = (s : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hmul_one : 1 / ((s : ℝ) - 2) * ((s : ℝ) - 2) = 1 := one_div_mul_cancel (by linarith)
    let z₀ : Fin s := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    refine ⟨fun hvU ↦ ?_, fun hvU ↦ ?_⟩
    · rw [zero_mul]
      rcases (mem_parts_mergedZeroColoring_iff j).mp hU with rfl | ⟨i, _, _, rfl⟩
      · have hvj : v = j := (Set.mem_insert_iff.mp hvU).elim (fun h ↦ False.elim (hv0 (h ▸ rfl)))
          Set.mem_singleton_iff.mp
        subst hvj
        have h0 : edgeCount (completePlusIsolated s) v {z₀, v} = 0 :=
          edgeCount_eq_zero_iff.mpr (Set.disjoint_right.mpr fun x hx hnx ↦
            (Set.mem_insert_iff.mp hx).elim
              (fun h ↦ (completePlusIsolated_adj s v x).mp hnx |>.2.2 (h ▸ rfl))
              fun h ↦ (completePlusIsolated_adj s v x).mp hnx |>.1
                (Set.mem_singleton_iff.mp h).symm)
        exact_mod_cast h0
      · rw [Set.mem_singleton_iff.mp hvU]
        exact_mod_cast edgeCount_singleton_of_not_adj ((completePlusIsolated s).loopless.irrefl i)
    · rw [hdeg, hdeg_real, hmul_one]
      rcases (mem_parts_mergedZeroColoring_iff j).mp hU with rfl | ⟨i, hi0, _, rfl⟩
      · have hvj : v ≠ j := fun h ↦ hvU (by simp [h])
        have hinter : (completePlusIsolated s).neighborSet v ∩ {z₀, j} = {j} := by
          ext x
          simp only [Set.mem_inter_iff, mem_neighborSet, completePlusIsolated_adj,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨_, _, hx0⟩, hxz⟩ ↦ hxz.resolve_left fun h ↦ hx0 (h ▸ rfl),
            by rintro rfl; exact ⟨⟨hvj, hv0, hj⟩, Or.inr rfl⟩⟩
        rw [edgeCount_def, hinter, Set.ncard_singleton, Nat.cast_one]
      · exact_mod_cast edgeCount_singleton_of_adj (G := completePlusIsolated s)
          ⟨fun h ↦ hvU (Set.mem_singleton_iff.mpr h), hv0, hi0⟩

/-- For `s ≥ 3` and `j ≠ 0`, `mergedZeroColoring s j` is a FAT `(s - 1)`-coloring of
`completePlusIsolated s`. -/
theorem isFatKColoring_mergedZeroColoring {s : ℕ} (hs : 3 ≤ s) {j : Fin s} (hj : j.val ≠ 0) :
    IsFatKColoring (completePlusIsolated s) (s - 1) (mergedZeroColoring s j) :=
  isFatKColoring_iff.mpr ⟨card_parts_mergedZeroColoring hj, _, _,
    isFatColoringWith_mergedZeroColoring hs hj⟩

/-- The unique partition strictly finer than `mergedZeroColoring s j` is
`singletonPartition (Fin s)`. -/
theorem eq_singletonPartition_of_lt_mergedZeroColoring {s : ℕ} {j : Fin s}
    {Q : Finpartition (Set.univ : Set (Fin s))} (hQ : Q < mergedZeroColoring s j) :
    Q = singletonPartition (Fin s) := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hQ
  let z₀ : Fin s := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hsingle_other : ∀ i : Fin s, i.val ≠ 0 → i ≠ j → partOf Q i = {i} := fun i hi0 hij ↦
    Set.Subset.antisymm ((partOf_mergedZeroColoring_of_ne hi0 hij) ▸
      le_iff_forall_partOf_subset.mp hle i) (Set.singleton_subset_iff.mpr (mem_partOf_self Q i))
  have hz₀_sub : partOf Q z₀ ⊆ {z₀, j} := by
    simpa only [partOf_mergedZeroColoring_of_val_eq_zero j (v := z₀) rfl] using
      le_iff_forall_partOf_subset.mp hle z₀
  have hj_not_in_z₀ : j ∉ partOf Q z₀ := by
    intro hjQ
    have heq : partOf Q z₀ = {z₀, j} := Set.Subset.antisymm hz₀_sub fun y hy ↦
      (Set.mem_insert_iff.mp hy).elim (fun h ↦ h ▸ mem_partOf_self Q z₀)
        (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hjQ)
    refine hne (ext_partOf fun x ↦ ?_)
    by_cases hx0 : x.val = 0
    · rw [(Fin.ext hx0 : x = z₀), heq, partOf_mergedZeroColoring_of_val_eq_zero j rfl]
    · by_cases hxj : x = j
      · subst hxj
        rw [← eq_partOf_of_mem (partOf_mem Q z₀) hjQ, heq, partOf_mergedZeroColoring_self x]
      · rw [hsingle_other x hx0 hxj, partOf_mergedZeroColoring_of_ne hx0 hxj]
  have hz₀_eq : partOf Q z₀ = {z₀} := Set.Subset.antisymm
    (fun x hx ↦ (Set.mem_insert_iff.mp (hz₀_sub hx)).elim Set.mem_singleton_iff.mpr
      fun hxj ↦ False.elim (hj_not_in_z₀ (Set.mem_singleton_iff.mp hxj ▸ hx)))
    (Set.singleton_subset_iff.mpr (mem_partOf_self Q z₀))
  have hj_eq : partOf Q j = {j} := by
    have hj_sub : partOf Q j ⊆ {z₀, j} := by
      simpa only [partOf_mergedZeroColoring_self j] using le_iff_forall_partOf_subset.mp hle j
    exact Set.Subset.antisymm (fun x hx ↦ (Set.mem_insert_iff.mp (hj_sub hx)).elim
      (fun hxz ↦ False.elim (hj_not_in_z₀ (mem_partOf_comm.mp (hxz ▸ hx)))) id)
      (Set.singleton_subset_iff.mpr (mem_partOf_self Q j))
  refine ext_partOf fun x ↦ ?_
  rw [partOf_singletonPartition]
  by_cases hx0 : x.val = 0
  · rw [(Fin.ext hx0 : x = z₀), hz₀_eq]
  · by_cases hxj : x = j
    · rw [hxj, hj_eq]
    · exact hsingle_other x hx0 hxj

/-- For `s ≥ 3`, `singletonPartition (Fin s)` is not a FAT coloring of `completePlusIsolated s`. -/
theorem not_isFatColoring_singletonPartition_completePlusIsolated {s : ℕ} (hs : 3 ≤ s) :
    ¬ IsFatColoring (completePlusIsolated s) (singletonPartition (Fin s)) := by
  intro hfat
  obtain ⟨α, β, h⟩ := isFatColoring_iff.mp hfat
  let z₀ : Fin s := ⟨0, by omega⟩
  let v₁ : Fin s := ⟨1, by omega⟩
  let v₂ : Fin s := ⟨2, by omega⟩
  have he0 := h.edgeCount_eq_of_notMem (singleton_mem_parts_singletonPartition z₀)
    (v := v₁) (by simp [z₀, v₁])
  have he2 := h.edgeCount_eq_of_notMem (singleton_mem_parts_singletonPartition v₂)
    (v := v₁) (by simp [v₁, v₂])
  rw [edgeCount_singleton_of_not_adj (by simp [z₀]), Nat.cast_zero] at he0
  rw [edgeCount_singleton_of_adj (by simp [v₁, v₂]), Nat.cast_one] at he2
  linarith

/-- For `s ≥ 3` and `j ≠ 0`, `mergedZeroColoring s j` (`f_j`) is an irreducible FAT coloring of
`completePlusIsolated s`. -/
theorem isIrreducibleFatColoring_mergedZeroColoring {s : ℕ} (hs : 3 ≤ s) {j : Fin s}
    (hj : j.val ≠ 0) :
    IsIrreducibleFatColoring (completePlusIsolated s) (mergedZeroColoring s j) := by
  refine isIrreducibleFatColoring_iff_not_exists_strictlyCoarsens.mpr
    ⟨(isFatColoringWith_mergedZeroColoring hs hj).isFatColoring, ?_⟩
  rintro ⟨Q, hQfat, hlt⟩
  rw [strictlyCoarsens_iff_lt] at hlt
  exact not_isFatColoring_singletonPartition_completePlusIsolated hs
    (eq_singletonPartition_of_lt_mergedZeroColoring hlt ▸ hQfat)

/-- Every partition `M` of `Fin s` (`s ≥ 3`) that does not have `{0}` as a color class and is
distinct from `mergedZeroColoring s j` (`f_j`) for all `j ≠ 0` is strictly coarser than some
`mergedZeroColoring s j` with `j ≠ 0`. -/
theorem exists_strictlyCoarsens_mergedZeroColoring_of_notMem {s : ℕ} (hs : 3 ≤ s)
    {M : Finpartition (Set.univ : Set (Fin s))}
    (h0 : ({⟨0, by omega⟩} : Set (Fin s)) ∉ M.parts)
    (hne : ∀ j : Fin s, j.val ≠ 0 → M ≠ mergedZeroColoring s j) :
    ∃ j : Fin s, j.val ≠ 0 ∧ StrictlyCoarsens M (mergedZeroColoring s j) := by
  let z₀ : Fin s := ⟨0, by omega⟩
  let W : Set (Fin s) := partOf M z₀ \ {z₀}
  have hW_nonempty : W.Nonempty := by
    by_contra hW_empty
    have heq : partOf M z₀ = {z₀} := Set.Subset.antisymm
      (fun w hw ↦ by_contra fun hwz ↦ hW_empty ⟨w, hw, hwz⟩)
      (Set.singleton_subset_iff.mpr (mem_partOf_self M z₀))
    exact h0 (heq ▸ partOf_mem M z₀)
  obtain ⟨j₁, hj₁W⟩ := hW_nonempty
  have hj₁0 : j₁.val ≠ 0 := fun hval ↦ hj₁W.2 (Set.mem_singleton_iff.mpr (Fin.ext hval))
  refine ⟨j₁, hj₁0, ?_⟩
  rw [strictlyCoarsens_iff_lt, lt_iff_le_and_ne]
  have hle : mergedZeroColoring s j₁ ≤ M := by
    rw [le_iff_forall_partOf_subset]
    intro x
    by_cases hx0 : x.val = 0
    · rw [(Fin.ext hx0 : x = z₀), partOf_mergedZeroColoring_of_val_eq_zero j₁ rfl]
      exact fun y hy ↦ (Set.mem_insert_iff.mp hy).elim (fun h ↦ h ▸ mem_partOf_self M z₀)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hj₁W.1
    · by_cases hxj : x = j₁
      · subst hxj
        rw [partOf_mergedZeroColoring_self x, ← eq_partOf_of_mem (partOf_mem M z₀) hj₁W.1]
        exact fun y hy ↦ (Set.mem_insert_iff.mp hy).elim (fun h ↦ h ▸ mem_partOf_self M z₀)
          fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hj₁W.1
      · rw [partOf_mergedZeroColoring_of_ne hx0 hxj]
        exact Set.singleton_subset_iff.mpr (mem_partOf_self M x)
  exact ⟨hle, (hne j₁ hj₁0).symm⟩

/-- For `s ≥ 3`, every irreducible FAT coloring of `completePlusIsolated s` that does not have
`{0}` as a color class is equal to `mergedZeroColoring s j` (`f_j`) for some `j ≠ 0`. -/
theorem exists_mergedZeroColoring_of_isIrreducibleFatColoring_of_notMem {s : ℕ} (hs : 3 ≤ s)
    {M : Finpartition (Set.univ : Set (Fin s))}
    (hM : IsIrreducibleFatColoring (completePlusIsolated s) M)
    (h0 : ({⟨0, by omega⟩} : Set (Fin s)) ∉ M.parts) :
    ∃ j : Fin s, j.val ≠ 0 ∧ M = mergedZeroColoring s j := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hj0, hlt⟩ := exists_strictlyCoarsens_mergedZeroColoring_of_notMem hs h0 hno
  exact (isIrreducibleFatColoring_iff_not_exists_strictlyCoarsens.mp hM).2
    ⟨mergedZeroColoring s j, (isFatColoringWith_mergedZeroColoring hs hj0).isFatColoring, hlt⟩

/-! ### Complete classification and exact count of irreducible FAT colorings -/

/-- For `s ≥ 3`, a partition `P` of `Fin s` is an irreducible FAT coloring of
`completePlusIsolated s` (`K_{s-1} ∪ K_1`) if and only if either `P = isolatedSplitColoring s`
(`{{0}, {1, …, s - 1}}`) or `P = mergedZeroColoring s j` (`f_j`) for some `j ≠ 0`. -/
theorem isIrreducibleFatColoring_completePlusIsolated_iff {s : ℕ} (hs : 3 ≤ s)
    {P : Finpartition (Set.univ : Set (Fin s))} :
    IsIrreducibleFatColoring (completePlusIsolated s) P ↔
      P = isolatedSplitColoring s ∨ ∃ j : Fin s, j.val ≠ 0 ∧ P = mergedZeroColoring s j := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · by_cases h0 : ({⟨0, by omega⟩} : Set (Fin s)) ∈ P.parts
    · exact Or.inl
        (eq_isolatedSplitColoring_of_singleton_zero_mem hs (isIrreducibleFatColoring_iff.mp hP).1
          h0)
    · exact Or.inr (exists_mergedZeroColoring_of_isIrreducibleFatColoring_of_notMem hs hP h0)
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact isIrreducibleFatColoring_isolatedSplitColoring hs
    · exact isIrreducibleFatColoring_mergedZeroColoring hs hj

/-- For every integer `s ≥ 3`, the graph `completePlusIsolated s` (`K_{s-1} ∪ K_1`) possesses `s`
irreducible FAT colorings. -/
theorem ncard_irreducibleFatColorings_completePlusIsolated {s : ℕ} (hs : 3 ≤ s) :
    {P : Finpartition (Set.univ : Set (Fin s)) |
      IsIrreducibleFatColoring (completePlusIsolated s) P}.ncard = s := by
  let z₀ : Fin s := ⟨0, by omega⟩
  let J : Set (Fin s) := {j : Fin s | j.val ≠ 0}
  have hset : {P : Finpartition (Set.univ : Set (Fin s)) |
        IsIrreducibleFatColoring (completePlusIsolated s) P} =
      insert (isolatedSplitColoring s) (mergedZeroColoring s '' J) := by
    ext P
    simp only [Set.mem_ofPred_eq, isIrreducibleFatColoring_completePlusIsolated_iff hs,
      Set.mem_insert_iff, Set.mem_image, J]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨j, hj, hP⟩ ↦ Or.inr ⟨j, hj, hP.symm⟩,
      fun h ↦ h.elim Or.inl fun ⟨j, hj, hP⟩ ↦ Or.inr ⟨j, hj, hP.symm⟩⟩
  have hnotMem : isolatedSplitColoring s ∉ mergedZeroColoring s '' J := fun ⟨j, hj, heq⟩ ↦
    singleton_zero_notMem_mergedZeroColoring (by omega) hj
      (heq.symm ▸ singleton_zero_mem_isolatedSplitColoring (by omega))
  have hJ_compl : J = ({z₀} : Set (Fin s))ᶜ := by ext x; simp [J, z₀, Fin.ext_iff]
  have hJ_ncard : J.ncard = s - 1 := by
    have hsum := Set.ncard_add_ncard_compl ({z₀} : Set (Fin s))
    rw [← hJ_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  rw [hset, Set.ncard_insert_of_notMem hnotMem (J.toFinite.image _),
    Set.ncard_image_of_injective _ (mergedZeroColoring_injective s), hJ_ncard]
  omega

end Papers.arxiv_2606_22374
