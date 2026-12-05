module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Jacques Verstraete, "Kalai's
   Conjecture for Tight Trees", arXiv:2609.08012, https://arxiv.org/abs/2609.08012. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TightTree
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic.FinCases

/-!
# Permutation and Marked-State Framework

This module formalizes the permutation and marked-state framework for finite `r`-uniform
hypergraphs `H` on a finite vertex type `V` of cardinality `n ≥ r ≥ 2`.

For each bijection `π : Fin (Fintype.card V) ≃ V` representing an ordering `(v₀, ..., v_{n-1})`
of `V`:

- `KalaiTightTrees.permShadowSet` is the initial `(r - 1)`-element vertex subset
  `{π(0), ..., π(r - 2)}`.
- `KalaiTightTrees.permPrefixVerts` is the prefix vertex subset `{π(0), ..., π(j)}` of size
  `j.1 + 1`.
- `KalaiTightTrees.goodPermutations` is the finset `\mathcal{W}` of permutations `π` whose
  initial `(r - 1)`-set belongs to the shadow `H.shadow`.
- `KalaiTightTrees.markedStates` is the finset `\Omega` of marked states `(π, j)` with
  `π ∈ goodPermutations H hr hn`, `r - 1 ≤ j.1`, and
  `insert (π j) (permShadowSet hr hn π) ∈ H.edges`.

Explicit bijections (`KalaiTightTrees.permSplitEquiv`, `KalaiTightTrees.goodPermutationsEquiv`,
and `KalaiTightTrees.markedStatesEquiv`) establish the exact counting formulas
`W = (r - 1)! * #H.shadow * (n - r + 1)!` and `M = r! * #H.edges * (n - r + 1)!`.

## Main declarations

- `KalaiTightTrees.permShadowSet`, `KalaiTightTrees.permShadowSet_def`,
  `KalaiTightTrees.mem_permShadowSet_iff`, `KalaiTightTrees.card_permShadowSet`,
  `KalaiTightTrees.permShadowSet_eq_image`, `KalaiTightTrees.insert_permShadowSet_card`:
  initial `(r - 1)`-set of a vertex permutation and its membership, image, and cardinality API.
- `KalaiTightTrees.permPrefixVerts`, `KalaiTightTrees.permPrefixVerts_def`,
  `KalaiTightTrees.mem_permPrefixVerts_iff`, `KalaiTightTrees.card_permPrefixVerts`,
  `KalaiTightTrees.permPrefixVerts_mono`, `KalaiTightTrees.permShadowSet_subset_permPrefixVerts`,
  `KalaiTightTrees.apply_mem_permPrefixVerts`, `KalaiTightTrees.apply_notMem_permShadowSet`:
  prefix vertex sets of a vertex permutation and containment relations.
- `KalaiTightTrees.goodPermutations`, `KalaiTightTrees.goodPermutations_def`,
  `KalaiTightTrees.mem_goodPermutations_iff`, `KalaiTightTrees.markedStates`,
  `KalaiTightTrees.markedStates_def`, `KalaiTightTrees.mem_markedStates_iff`,
  `KalaiTightTrees.fst_mem_goodPermutations_of_mem_markedStates`:
  good permutations and marked states.
- `KalaiTightTrees.permSplitEquiv`, `KalaiTightTrees.goodPermutationsEquiv`,
  `KalaiTightTrees.card_goodPermutations`, `KalaiTightTrees.markedStatesEquiv`,
  `KalaiTightTrees.card_markedStates`:
  explicit counting bijections and exact cardinality formulas for `goodPermutations` and
  `markedStates`.
- `KalaiTightTrees.empty_two_fin3_markedStates_witness`,
  `KalaiTightTrees.complete_two_fin3_markedStates_witness`,
  `KalaiTightTrees.singleEdge_two_fin3_markedStates_witness`:
  concrete `Fin 3` non-vacuity witnesses.

## Source correspondence

- `TightTreesArxiv.tex` (Section 3.1, lines 189–214):
  - Initial tuple support, prefix sets $V_j(\pi)$, $\mathcal{W}$, and $\Omega$
    (, , lines 189–201):
    `KalaiTightTrees.permShadowSet`, `KalaiTightTrees.permPrefixVerts`,
    `KalaiTightTrees.goodPermutations`, `KalaiTightTrees.markedStates`.
  - Exact counting identities for $W = |\mathcal{W}|$ and $M = |\Omega|$
    (, lines 202–214): `KalaiTightTrees.permSplitEquiv`,
    `KalaiTightTrees.goodPermutationsEquiv`, `KalaiTightTrees.card_goodPermutations`,
    `KalaiTightTrees.markedStatesEquiv`, `KalaiTightTrees.card_markedStates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KalaiTightTrees

open scoped Finset Nat

section PermPrefixVerts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The prefix vertex set `{π(0), ..., π(j)}` of a permutation `π : Fin (Fintype.card V) ≃ V`
up to index `j` (corresponding to `V_{j+1}(π)` in 1-based indexing). -/
def permPrefixVerts (π : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V)) : Finset V :=
  (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k ≤ j).image π

/-- Definitional unfolding of `permPrefixVerts π j`. -/
lemma permPrefixVerts_def (π : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V)) :
    permPrefixVerts π j =
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k ≤ j).image π :=
  rfl

/-- A vertex `v` belongs to `permPrefixVerts π j` iff its position `π.symm v` satisfies
`π.symm v ≤ j`. -/
@[simp, grind =]
lemma mem_permPrefixVerts_iff {π : Fin (Fintype.card V) ≃ V} {j : Fin (Fintype.card V)}
    {v : V} : v ∈ permPrefixVerts π j ↔ π.symm v ≤ j := by
  rw [permPrefixVerts_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using (Finset.mem_filter.mp hk).2
  · intro hv
    exact ⟨π.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, π.apply_symm_apply v⟩

/-- The prefix vertex set `permPrefixVerts π j` has cardinality `j.1 + 1`. -/
@[simp, grind =]
lemma card_permPrefixVerts (π : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V)) :
    #(permPrefixVerts π j) = j.1 + 1 := by
  rw [permPrefixVerts_def, Finset.card_image_of_injective _ π.injective]
  have hbij :
      #(Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k ≤ j) = #(Finset.range (j.1 + 1)) := by
    refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
    · intro k₁ _ k₂ _ hEq
      exact Fin.ext hEq
    · intro m hm
      have hmj : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ⟨⟨m, lt_of_le_of_lt hmj j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr hmj⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Prefix vertex sets are monotone with respect to the cutoff index `j`. -/
@[gcongr]
lemma permPrefixVerts_mono (π : Fin (Fintype.card V) ≃ V) {j₁ j₂ : Fin (Fintype.card V)}
    (hj : j₁ ≤ j₂) : permPrefixVerts π j₁ ⊆ permPrefixVerts π j₂ := by
  intro v hv
  rw [mem_permPrefixVerts_iff] at hv ⊢
  exact hv.trans hj

/-- The `j`-th vertex `π j` belongs to `permPrefixVerts π j`. -/
lemma apply_mem_permPrefixVerts (π : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V)) :
    π j ∈ permPrefixVerts π j := by
  rw [mem_permPrefixVerts_iff, π.symm_apply_apply]

end PermPrefixVerts

section PermShadowSet

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The initial `(r - 1)`-element vertex subset `{π(0), ..., π(r - 2)}` of a permutation
`π : Fin (Fintype.card V) ≃ V`. -/
def permShadowSet (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) (π : Fin (Fintype.card V) ≃ V) :
    Finset V :=
  (Finset.univ : Finset (Fin (r - 1))).image fun i ↦ π ⟨i.1, by omega⟩

/-- Definitional unfolding of `permShadowSet hr hn π`. -/
lemma permShadowSet_def (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) :
    permShadowSet hr hn π =
      (Finset.univ : Finset (Fin (r - 1))).image fun i ↦ π ⟨i.1, by omega⟩ :=
  rfl

/-- A vertex `v` belongs to `permShadowSet hr hn π` iff its position satisfies
`(π.symm v).1 < r - 1`. -/
@[simp, grind =]
lemma mem_permShadowSet_iff {hr : 2 ≤ r} {hn : r ≤ Fintype.card V}
    {π : Fin (Fintype.card V) ≃ V} {v : V} :
    v ∈ permShadowSet hr hn π ↔ (π.symm v).1 < r - 1 := by
  rw [permShadowSet_def, Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    simp
  · intro hv
    exact ⟨⟨(π.symm v).1, hv⟩, Finset.mem_univ _, by simp⟩

/-- The initial subset `permShadowSet hr hn π` has cardinality `r - 1`. -/
@[simp, grind =]
lemma card_permShadowSet (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) : #(permShadowSet hr hn π) = r - 1 := by
  rw [permShadowSet_def, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ hEq
    exact Fin.ext (Fin.mk.inj (π.injective hEq))

/-- Image characterization of `permShadowSet hr hn π` via filtering `Fin (Fintype.card V)` by
`k.1 < r - 1`. -/
lemma permShadowSet_eq_image (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) :
    permShadowSet hr hn π =
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k.1 < r - 1).image π := by
  ext v
  simp only [mem_permShadowSet_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun hv ↦ ⟨π.symm v, hv, π.apply_symm_apply v⟩, fun ⟨k, hk, hkv⟩ ↦ by simpa [← hkv]⟩

/-- Whenever `r - 1 ≤ j.1`, the initial `(r - 1)`-set `permShadowSet hr hn π` is contained in
`permPrefixVerts π j`. -/
lemma permShadowSet_subset_permPrefixVerts (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) :
    permShadowSet hr hn π ⊆ permPrefixVerts π j := by
  intro v hv
  rw [mem_permShadowSet_iff] at hv
  rw [mem_permPrefixVerts_iff]
  exact Fin.le_def.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le hv hj))

/-- Whenever `r - 1 ≤ j.1`, the `j`-th vertex `π j` does not lie in `permShadowSet hr hn π`. -/
lemma apply_notMem_permShadowSet (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) :
    π j ∉ permShadowSet hr hn π := by
  rw [mem_permShadowSet_iff, π.symm_apply_apply]
  omega

/-- Whenever `r - 1 ≤ j.1`, inserting `π j` into `permShadowSet hr hn π` yields a vertex set of
cardinality `r`. -/
lemma insert_permShadowSet_card (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (π : Fin (Fintype.card V) ≃ V) {j : Fin (Fintype.card V)} (hj : r - 1 ≤ j.1) :
    #(insert (π j) (permShadowSet hr hn π)) = r := by
  rw [Finset.card_insert_of_notMem (apply_notMem_permShadowSet hr hn π hj), card_permShadowSet]
  omega

end PermShadowSet

section GoodPermutationsAndMarkedStates

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset `\mathcal{W}` of permutations `π : Fin (Fintype.card V) ≃ V` whose initial
`(r - 1)`-set `permShadowSet hr hn π` lies in the `(r - 1)`-shadow `H.shadow`. -/
def goodPermutations (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) : Finset (Fin (Fintype.card V) ≃ V) :=
  Finset.univ.filter fun π ↦ permShadowSet hr hn π ∈ H.shadow

/-- Definitional unfolding of `goodPermutations H hr hn`. -/
lemma goodPermutations_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    goodPermutations H hr hn = Finset.univ.filter fun π ↦ permShadowSet hr hn π ∈ H.shadow :=
  rfl

/-- A permutation `π` lies in `goodPermutations H hr hn` iff `permShadowSet hr hn π ∈ H.shadow`. -/
@[simp, grind =]
lemma mem_goodPermutations_iff {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {π : Fin (Fintype.card V) ≃ V} :
    π ∈ goodPermutations H hr hn ↔ permShadowSet hr hn π ∈ H.shadow := by
  simp [goodPermutations_def]

/-- The finset `\Omega` of marked states `(π, j)` with `π ∈ goodPermutations H hr hn`,
`r - 1 ≤ j.1` (corresponding to `r ≤ j ≤ n` in 1-based indexing), and
`insert (π j) (permShadowSet hr hn π) ∈ H.edges`. -/
def markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) :
    Finset ((Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)) :=
  (goodPermutations H hr hn ×ˢ Finset.univ).filter fun s ↦
    r - 1 ≤ s.2.1 ∧ insert (s.1 s.2) (permShadowSet hr hn s.1) ∈ H.edges

/-- Definitional unfolding of `markedStates H hr hn`. -/
lemma markedStates_def (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    markedStates H hr hn =
      (goodPermutations H hr hn ×ˢ Finset.univ).filter fun s ↦
        r - 1 ≤ s.2.1 ∧ insert (s.1 s.2) (permShadowSet hr hn s.1) ∈ H.edges :=
  rfl

/-- A state `s = (π, j)` belongs to `markedStates H hr hn` iff `r - 1 ≤ s.2.1` and
`insert (s.1 s.2) (permShadowSet hr hn s.1) ∈ H.edges`; membership of `s.1` in
`goodPermutations H hr hn` follows automatically by erasing `s.1 s.2` from that hyperedge. -/
@[simp, grind =]
lemma mem_markedStates_iff {H : TauCeti.UniformHypergraph r V} {hr : 2 ≤ r}
    {hn : r ≤ Fintype.card V} {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)} :
    s ∈ markedStates H hr hn ↔
      r - 1 ≤ s.2.1 ∧ insert (s.1 s.2) (permShadowSet hr hn s.1) ∈ H.edges := by
  rw [markedStates_def, Finset.mem_filter, Finset.mem_product, mem_goodPermutations_iff]
  constructor
  · rintro ⟨_, hrj, hed⟩
    exact ⟨hrj, hed⟩
  · rintro ⟨hrj, hed⟩
    have hnot : s.1 s.2 ∉ permShadowSet hr hn s.1 :=
      apply_notMem_permShadowSet hr hn s.1 hrj
    have hsh : permShadowSet hr hn s.1 ∈ H.shadow := by
      have her := H.erase_mem_shadow hed (Finset.mem_insert_self (s.1 s.2) _)
      rwa [Finset.erase_insert hnot] at her
    exact ⟨⟨hsh, Finset.mem_univ _⟩, hrj, hed⟩

/-- Every marked state `s ∈ markedStates H hr hn` has first component in
`goodPermutations H hr hn`. -/
lemma fst_mem_goodPermutations_of_mem_markedStates {H : TauCeti.UniformHypergraph r V}
    {hr : 2 ≤ r} {hn : r ≤ Fintype.card V}
    {s : (Fin (Fintype.card V) ≃ V) × Fin (Fintype.card V)}
    (hs : s ∈ markedStates H hr hn) :
    s.1 ∈ goodPermutations H hr hn := by
  rw [markedStates_def, Finset.mem_filter, Finset.mem_product] at hs
  exact hs.1.1

end GoodPermutationsAndMarkedStates

section Counting

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Splitting equivalence for permutations with a prescribed initial `(r - 1)`-set `S`:
linear orderings of `S` and `Sᶜ` correspond bijectively to permutations
`π : Fin (Fintype.card V) ≃ V` satisfying `permShadowSet hr hn π = S`. -/
def permSplitEquiv (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) (S : Finset V) :
    ((Fin (r - 1) ≃ ↥S) × (Fin (Fintype.card V - r + 1) ≃ ↥(Sᶜ))) ≃
      {π : Fin (Fintype.card V) ≃ V // permShadowSet hr hn π = S} where
  toFun p :=
    let α := p.1
    let β := p.2
    let π : Fin (Fintype.card V) ≃ V :=
      { toFun := fun i ↦
          if hi : i.1 < r - 1 then (α ⟨i.1, hi⟩).1
          else (β ⟨i.1 - (r - 1), by omega⟩).1
        invFun := fun v ↦
          if hv : v ∈ S then ⟨(α.symm ⟨v, hv⟩).1, by omega⟩
          else ⟨(r - 1) + (β.symm ⟨v, Finset.mem_compl.mpr hv⟩).1, by omega⟩
        left_inv := fun i ↦ by
          by_cases hi : i.1 < r - 1
          · have hmem : (α ⟨i.1, hi⟩).1 ∈ S := (α ⟨i.1, hi⟩).2
            simp only [hi, ↓reduceDIte, hmem]
            ext
            simp
          · have hnot : (β ⟨i.1 - (r - 1), by omega⟩).1 ∉ S :=
              Finset.mem_compl.mp (β ⟨i.1 - (r - 1), by omega⟩).2
            have hsub :
                (⟨(β ⟨i.1 - (r - 1), by omega⟩).1, Finset.mem_compl.mpr hnot⟩ : ↥(Sᶜ)) =
                  β ⟨i.1 - (r - 1), by omega⟩ :=
              Subtype.eta _ _
            simp only [hi, ↓reduceDIte, hnot]
            ext
            dsimp only
            rw [hsub, β.symm_apply_apply]
            dsimp only
            omega
        right_inv := fun v ↦ by
          by_cases hv : v ∈ S
          · have hlt : (α.symm ⟨v, hv⟩).1 < r - 1 := (α.symm ⟨v, hv⟩).2
            simp only [hv, ↓reduceDIte, hlt]
            exact congrArg Subtype.val (α.apply_symm_apply ⟨v, hv⟩)
          · have hge : ¬ (r - 1) + (β.symm ⟨v, Finset.mem_compl.mpr hv⟩).1 < r - 1 := by omega
            simp only [hv, ↓reduceDIte, hge]
            have hidx :
                (⟨(r - 1) + (β.symm ⟨v, Finset.mem_compl.mpr hv⟩).1 - (r - 1), by omega⟩ :
                  Fin (Fintype.card V - r + 1)) = β.symm ⟨v, Finset.mem_compl.mpr hv⟩ :=
              Fin.ext (by simp)
            rw [hidx]
            exact congrArg Subtype.val (β.apply_symm_apply ⟨v, Finset.mem_compl.mpr hv⟩) }
    have hπ : permShadowSet hr hn π = S := by
      ext v
      rw [mem_permShadowSet_iff]
      change (if hv : v ∈ S then (⟨(α.symm ⟨v, hv⟩).1, by omega⟩ : Fin (Fintype.card V))
        else ⟨(r - 1) + (β.symm ⟨v, Finset.mem_compl.mpr hv⟩).1, by omega⟩).1 < r - 1 ↔ v ∈ S
      by_cases hv : v ∈ S
      · simp [hv, (α.symm ⟨v, hv⟩).2]
      · simp [hv]
    ⟨π, hπ⟩
  invFun q :=
    let π := q.1
    have hS : permShadowSet hr hn π = S := q.2
    let α : Fin (r - 1) ≃ ↥S :=
      { toFun := fun i ↦
          have hmem : π ⟨i.1, by omega⟩ ∈ S := by
            rw [← hS]
            exact mem_permShadowSet_iff.mpr (by simp)
          ⟨π ⟨i.1, by omega⟩, hmem⟩
        invFun := fun x ↦
          have hlt : (π.symm x.1).1 < r - 1 := by
            have hx : x.1 ∈ permShadowSet hr hn π := by
              rw [hS]
              exact x.2
            exact mem_permShadowSet_iff.mp hx
          ⟨(π.symm x.1).1, hlt⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun x ↦ by
          have hlt : (π.symm x.1).1 < r - 1 := by
            have hx : x.1 ∈ permShadowSet hr hn π := by
              rw [hS]
              exact x.2
            exact mem_permShadowSet_iff.mp hx
          have hidx : (⟨(π.symm x.1).1, by omega⟩ : Fin (Fintype.card V)) = π.symm x.1 :=
            Fin.ext rfl
          exact Subtype.ext (by dsimp only; rw [hidx, π.apply_symm_apply]) }
    let β : Fin (Fintype.card V - r + 1) ≃ ↥(Sᶜ) :=
      { toFun := fun i ↦
          have hmem : π ⟨(r - 1) + i.1, by omega⟩ ∈ Sᶜ := by
            refine Finset.mem_compl.mpr ?_
            rw [← hS]
            exact mem_permShadowSet_iff.not.mpr (by simp)
          ⟨π ⟨(r - 1) + i.1, by omega⟩, hmem⟩
        invFun := fun x ↦ ⟨(π.symm x.1).1 - (r - 1), by have := (π.symm x.1).2; omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun x ↦ by
          have hnot : ¬ (π.symm x.1).1 < r - 1 := by
            have hxc : x.1 ∉ permShadowSet hr hn π := by
              rw [hS]
              exact Finset.mem_compl.mp x.2
            exact mem_permShadowSet_iff.not.mp hxc
          have hidx :
              (⟨(r - 1) + ((π.symm x.1).1 - (r - 1)), by have := (π.symm x.1).2; omega⟩ :
                Fin (Fintype.card V)) = π.symm x.1 :=
            Fin.ext (by dsimp; omega)
          exact Subtype.ext (by dsimp only; rw [hidx, π.apply_symm_apply]) }
    (α, β)
  left_inv p := by
    rcases p with ⟨α, β⟩
    apply Prod.ext
    · ext i
      have hi : i.1 < r - 1 := i.2
      change (if h : i.1 < r - 1 then (α ⟨i.1, h⟩).1 else (β ⟨i.1 - (r - 1), by omega⟩).1) =
        (α i).1
      simp [hi]
    · ext i
      have hi : ¬ (r - 1 + i.1) < r - 1 := by omega
      change (if h : (r - 1 + i.1) < r - 1 then (α ⟨r - 1 + i.1, h⟩).1
        else (β ⟨(r - 1 + i.1) - (r - 1), by omega⟩).1) = (β i).1
      simp only [hi, ↓reduceDIte]
      congr 2
      exact Fin.ext (by simp)
  right_inv q := by
    rcases q with ⟨π, hS⟩
    apply Subtype.ext
    ext i
    change (if hi : i.1 < r - 1 then π ⟨i.1, by omega⟩
      else π ⟨(r - 1) + (i.1 - (r - 1)), by omega⟩) = π i
    by_cases hi : i.1 < r - 1
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)

/-- The initial `(r - 1)`-set of `permSplitEquiv hr hn S p` equals `S`. -/
@[simp]
lemma permShadowSet_permSplitEquiv (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) (S : Finset V)
    (p : (Fin (r - 1) ≃ ↥S) × (Fin (Fintype.card V - r + 1) ≃ ↥(Sᶜ))) :
    permShadowSet hr hn (permSplitEquiv hr hn S p).1 = S :=
  (permSplitEquiv hr hn S p).2

/-- On indices `i.1 < r - 1`, `permSplitEquiv hr hn S (α, β)` evaluates to `(α ⟨i.1, hi⟩).1`. -/
lemma permSplitEquiv_apply_lt (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) (S : Finset V)
    (α : Fin (r - 1) ≃ ↥S) (β : Fin (Fintype.card V - r + 1) ≃ ↥(Sᶜ))
    {i : Fin (Fintype.card V)} (hi : i.1 < r - 1) :
    (permSplitEquiv hr hn S (α, β)).1 i = (α ⟨i.1, hi⟩).1 := by
  change (if h : i.1 < r - 1 then (α ⟨i.1, h⟩).1
    else (β ⟨i.1 - (r - 1), by omega⟩).1) = _
  simp [hi]

/-- On indices `¬ i.1 < r - 1`, `permSplitEquiv hr hn S (α, β)` evaluates to
`(β ⟨i.1 - (r - 1), _⟩).1`. -/
lemma permSplitEquiv_apply_ge (hr : 2 ≤ r) (hn : r ≤ Fintype.card V) (S : Finset V)
    (α : Fin (r - 1) ≃ ↥S) (β : Fin (Fintype.card V - r + 1) ≃ ↥(Sᶜ))
    {i : Fin (Fintype.card V)} (hi : ¬ i.1 < r - 1) :
    (permSplitEquiv hr hn S (α, β)).1 i = (β ⟨i.1 - (r - 1), by omega⟩).1 := by
  change (if h : i.1 < r - 1 then (α ⟨i.1, h⟩).1
    else (β ⟨i.1 - (r - 1), by omega⟩).1) = _
  simp [hi]

private lemma sigma_prod_equiv_eq {I α β : Type*} {F : I → Finset V}
    {i₁ i₂ : I} (hi : i₁ = i₂)
    (p₁ : (α ≃ ↥(F i₁)) × (β ≃ ↥((F i₁)ᶜ)))
    (p₂ : (α ≃ ↥(F i₂)) × (β ≃ ↥((F i₂)ᶜ)))
    (h₁ : ∀ a, (p₁.1 a).1 = (p₂.1 a).1) (h₂ : ∀ b, (p₁.2 b).1 = (p₂.2 b).1) :
    (⟨i₁, p₁⟩ : Σ i : I, (α ≃ ↥(F i)) × (β ≃ ↥((F i)ᶜ))) = ⟨i₂, p₂⟩ := by
  subst hi
  have hp : p₁ = p₂ :=
    Prod.ext (Equiv.ext fun a ↦ Subtype.ext (h₁ a)) (Equiv.ext fun b ↦ Subtype.ext (h₂ b))
  rw [hp]

private lemma nested_sigma_prod_eq {I α β : Type*} {E : I → Finset V}
    {i₁ i₂ : I} (hi : i₁ = i₂) {v₁ : ↥(E i₁)} {v₂ : ↥(E i₂)} (hv : v₁.1 = v₂.1)
    (p₁ : (α ≃ ↥((E i₁).erase v₁.1)) × (β ≃ ↥(((E i₁).erase v₁.1)ᶜ)))
    (p₂ : (α ≃ ↥((E i₂).erase v₂.1)) × (β ≃ ↥(((E i₂).erase v₂.1)ᶜ)))
    (h₁ : ∀ a, (p₁.1 a).1 = (p₂.1 a).1) (h₂ : ∀ b, (p₁.2 b).1 = (p₂.2 b).1) :
    (⟨i₁, ⟨v₁, p₁⟩⟩ : Σ i : I, Σ v : ↥(E i),
      (α ≃ ↥((E i).erase v.1)) × (β ≃ ↥(((E i).erase v.1)ᶜ))) = ⟨i₂, ⟨v₂, p₂⟩⟩ := by
  subst hi
  obtain rfl : v₁ = v₂ := Subtype.ext hv
  have hp : p₁ = p₂ :=
    Prod.ext (Equiv.ext fun a ↦ Subtype.ext (h₁ a)) (Equiv.ext fun b ↦ Subtype.ext (h₂ b))
  rw [hp]

/-- Explicit decomposition bijection for `goodPermutations H hr hn`: each good permutation is
uniquely determined by its initial `(r - 1)`-shadow edge `A ∈ H.shadow`, a linear ordering of `A`,
and a linear ordering of `Aᶜ`. -/
def goodPermutationsEquiv (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    (Σ A : H.shadow,
      (Fin (r - 1) ≃ ↥A.1) × (Fin (Fintype.card V - r + 1) ≃ ↥(A.1ᶜ))) ≃
      ↥(goodPermutations H hr hn) where
  toFun x :=
    let q := permSplitEquiv hr hn x.1.1 x.2
    ⟨q.1, mem_goodPermutations_iff.mpr (by rw [q.2]; exact x.1.2)⟩
  invFun π :=
    let A : H.shadow := ⟨permShadowSet hr hn π.1, mem_goodPermutations_iff.mp π.2⟩
    ⟨A, (permSplitEquiv hr hn A.1).symm ⟨π.1, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨A, p⟩
    let q := permSplitEquiv hr hn A.1 p
    have hA : (⟨permShadowSet hr hn q.1, mem_goodPermutations_iff.mp
        (mem_goodPermutations_iff.mpr (by rw [q.2]; exact A.2))⟩ : H.shadow) = A :=
      Subtype.ext q.2
    refine sigma_prod_equiv_eq (F := fun B : H.shadow ↦ B.1) hA _ _ ?_ ?_
    · intro a
      have ha : a.1 < r - 1 := a.2
      change q.1 ⟨a.1, by omega⟩ = (p.1 a).1
      have hinv := congrArg Prod.fst ((permSplitEquiv hr hn A.1).left_inv p)
      exact congrArg (fun (e : Fin (r - 1) ≃ ↥A.1) ↦ (e a).1) hinv
    · intro b
      change q.1 ⟨(r - 1) + b.1, by omega⟩ = (p.2 b).1
      have hinv := congrArg Prod.snd ((permSplitEquiv hr hn A.1).left_inv p)
      exact congrArg (fun (e : Fin (Fintype.card V - r + 1) ≃ ↥(A.1ᶜ)) ↦ (e b).1) hinv
  right_inv π := by
    rcases π with ⟨π, hπ⟩
    apply Subtype.ext
    have hrinv := congrArg Subtype.val
      ((permSplitEquiv hr hn (permShadowSet hr hn π)).right_inv ⟨π, rfl⟩)
    exact hrinv

/-- Forward evaluation of `goodPermutationsEquiv` as a permutation `Fin (Fintype.card V) ≃ V`. -/
@[simp]
lemma goodPermutationsEquiv_apply_coe (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V)
    (x : Σ A : H.shadow,
      (Fin (r - 1) ≃ ↥A.1) × (Fin (Fintype.card V - r + 1) ≃ ↥(A.1ᶜ))) :
    (goodPermutationsEquiv H hr hn x : Fin (Fintype.card V) ≃ V) =
      (permSplitEquiv hr hn x.1.1 x.2).1 :=
  rfl

/-- Inverse evaluation of `goodPermutationsEquiv` on the initial shadow subset. -/
@[simp]
lemma goodPermutationsEquiv_symm_fst_coe (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (π : ↥(goodPermutations H hr hn)) :
    ((goodPermutationsEquiv H hr hn).symm π).1.1 = permShadowSet hr hn π.1 :=
  rfl

/-- **Good-permutation counting formula**:
`#(goodPermutations H hr hn) = (r - 1)! * #H.shadow * (Fintype.card V - r + 1)!`. -/
theorem card_goodPermutations (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    #(goodPermutations H hr hn) = (r - 1)! * #H.shadow * (Fintype.card V - r + 1)! := by
  have hcard :
      #(goodPermutations H hr hn) =
        Fintype.card (Σ A : H.shadow,
          (Fin (r - 1) ≃ ↥A.1) × (Fin (Fintype.card V - r + 1) ≃ ↥(A.1ᶜ))) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (goodPermutationsEquiv H hr hn).symm
  rw [hcard, Fintype.card_sigma]
  have hterm :
      ∀ A : H.shadow,
        Fintype.card ((Fin (r - 1) ≃ ↥A.1) × (Fin (Fintype.card V - r + 1) ≃ ↥(A.1ᶜ))) =
          (r - 1)! * (Fintype.card V - r + 1)! := fun A ↦ by
    have hA_card : Fintype.card ↥A.1 = r - 1 := by
      rw [Fintype.card_coe, H.card_eq_of_mem_shadow A.2]
    have hAc_card : Fintype.card ↥(A.1ᶜ) = Fintype.card V - r + 1 := by
      rw [Fintype.card_coe, Finset.card_compl, H.card_eq_of_mem_shadow A.2]
      omega
    have eA : Fin (r - 1) ≃ ↥A.1 := (Fintype.equivFinOfCardEq hA_card).symm
    have eAc : Fin (Fintype.card V - r + 1) ≃ ↥(A.1ᶜ) :=
      (Fintype.equivFinOfCardEq hAc_card).symm
    rw [Fintype.card_prod, Fintype.card_equiv eA, Fintype.card_equiv eAc, Fintype.card_fin,
      Fintype.card_fin]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  rw [← mul_assoc, mul_comm #H.shadow (r - 1)!]

/-- Explicit decomposition bijection for `markedStates H hr hn`: each marked state `(π, j)` is
uniquely determined by the marked edge `e ∈ H.edges`, the marked vertex `v ∈ e`, an ordering of
`e.erase v` at positions `0, ..., r - 2`, and an ordering of `(e.erase v)ᶜ` at positions
`r - 1, ..., n - 1` (with `j` given by the position of `v`). -/
def markedStatesEquiv (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    (Σ (e : H.edges) (v : ↥e.1),
      (Fin (r - 1) ≃ ↥(e.1.erase v.1)) ×
        (Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ))) ≃
      ↥(markedStates H hr hn) where
  toFun x :=
    let e := x.1
    let v := x.2.1
    let q := permSplitEquiv hr hn (e.1.erase v.1) x.2.2
    let π := q.1
    let j := π.symm v.1
    have hj : r - 1 ≤ j.1 := by
      have hnot : v.1 ∉ permShadowSet hr hn π := by
        rw [q.2]
        exact Finset.notMem_erase v.1 e.1
      have hlt := mem_permShadowSet_iff.not.mp hnot
      omega
    have hed : insert (π j) (permShadowSet hr hn π) ∈ H.edges := by
      rw [π.apply_symm_apply, q.2, Finset.insert_erase v.2]
      exact e.2
    ⟨(π, j), mem_markedStates_iff.mpr ⟨hj, hed⟩⟩
  invFun s :=
    let π := s.1.1
    let j := s.1.2
    have hs := mem_markedStates_iff.mp s.2
    let e : H.edges := ⟨insert (π j) (permShadowSet hr hn π), hs.2⟩
    let v : ↥e.1 := ⟨π j, Finset.mem_insert_self _ _⟩
    have hsh : permShadowSet hr hn π = e.1.erase v.1 := by
      have hnot : π j ∉ permShadowSet hr hn π := apply_notMem_permShadowSet hr hn π hs.1
      change permShadowSet hr hn π = (insert (π j) (permShadowSet hr hn π)).erase (π j)
      rw [Finset.erase_insert hnot]
    ⟨e, ⟨v, (permSplitEquiv hr hn (e.1.erase v.1)).symm ⟨π, hsh⟩⟩⟩
  left_inv x := by
    rcases x with ⟨e, ⟨v, p⟩⟩
    let q := permSplitEquiv hr hn (e.1.erase v.1) p
    let π := q.1
    let j := π.symm v.1
    have he_eq :
        (⟨insert (π j) (permShadowSet hr hn π), by
          rw [π.apply_symm_apply, q.2, Finset.insert_erase v.2]
          exact e.2⟩ : H.edges) = e := by
      apply Subtype.ext
      change insert (π (π.symm v.1)) (permShadowSet hr hn π) = e.1
      rw [π.apply_symm_apply, q.2, Finset.insert_erase v.2]
    refine nested_sigma_prod_eq (E := fun f : H.edges ↦ f.1) he_eq (π.apply_symm_apply v.1)
      _ _ ?_ ?_
    · intro a
      have ha : a.1 < r - 1 := a.2
      change π ⟨a.1, by omega⟩ = (p.1 a).1
      have hinv := congrArg Prod.fst ((permSplitEquiv hr hn (e.1.erase v.1)).left_inv p)
      exact congrArg (fun (e' : Fin (r - 1) ≃ ↥(e.1.erase v.1)) ↦ (e' a).1) hinv
    · intro b
      change π ⟨(r - 1) + b.1, by omega⟩ = (p.2 b).1
      have hinv := congrArg Prod.snd ((permSplitEquiv hr hn (e.1.erase v.1)).left_inv p)
      exact congrArg (fun (e' : Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ)) ↦ (e' b).1)
        hinv
  right_inv s := by
    rcases s with ⟨⟨π, j⟩, hs⟩
    have hs' := mem_markedStates_iff.mp hs
    let e : H.edges := ⟨insert (π j) (permShadowSet hr hn π), hs'.2⟩
    let v : ↥e.1 := ⟨π j, Finset.mem_insert_self _ _⟩
    have hsh : permShadowSet hr hn π = e.1.erase v.1 := by
      have hnot : π j ∉ permShadowSet hr hn π := apply_notMem_permShadowSet hr hn π hs'.1
      change permShadowSet hr hn π = (insert (π j) (permShadowSet hr hn π)).erase (π j)
      rw [Finset.erase_insert hnot]
    have hrinv :
        (permSplitEquiv hr hn (e.1.erase v.1)
          ((permSplitEquiv hr hn (e.1.erase v.1)).symm ⟨π, hsh⟩)).1 = π :=
      congrArg Subtype.val ((permSplitEquiv hr hn (e.1.erase v.1)).right_inv ⟨π, hsh⟩)
    apply Subtype.ext
    ext1
    · exact hrinv
    · change (permSplitEquiv hr hn (e.1.erase v.1)
          ((permSplitEquiv hr hn (e.1.erase v.1)).symm ⟨π, hsh⟩)).1.symm (π j) = j
      rw [hrinv, π.symm_apply_apply]

/-- Forward evaluation of `markedStatesEquiv` on the permutation component. -/
@[simp]
lemma markedStatesEquiv_apply_fst (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V)
    (x : Σ (e : H.edges) (v : ↥e.1),
      (Fin (r - 1) ≃ ↥(e.1.erase v.1)) ×
        (Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ))) :
    (markedStatesEquiv H hr hn x).1.1 =
      (permSplitEquiv hr hn (x.1.1.erase x.2.1.1) x.2.2).1 :=
  rfl

/-- Forward evaluation of `markedStatesEquiv` on the marked index component. -/
@[simp]
lemma markedStatesEquiv_apply_snd (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V)
    (x : Σ (e : H.edges) (v : ↥e.1),
      (Fin (r - 1) ≃ ↥(e.1.erase v.1)) ×
        (Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ))) :
    (markedStatesEquiv H hr hn x).1.2 =
      (permSplitEquiv hr hn (x.1.1.erase x.2.1.1) x.2.2).1.symm x.2.1.1 :=
  rfl

/-- Inverse evaluation of `markedStatesEquiv` on the marked hyperedge. -/
@[simp]
lemma markedStatesEquiv_symm_fst_coe (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (s : ↥(markedStates H hr hn)) :
    ((markedStatesEquiv H hr hn).symm s).1.1 =
      insert (s.1.1 s.1.2) (permShadowSet hr hn s.1.1) :=
  rfl

/-- Inverse evaluation of `markedStatesEquiv` on the marked vertex. -/
@[simp]
lemma markedStatesEquiv_symm_snd_fst_coe (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) (s : ↥(markedStates H hr hn)) :
    ((markedStatesEquiv H hr hn).symm s).2.1.1 = s.1.1 s.1.2 :=
  rfl

/-- **Marked-state counting formula**:
`#(markedStates H hr hn) = r! * #H.edges * (Fintype.card V - r + 1)!`. -/
theorem card_markedStates (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r)
    (hn : r ≤ Fintype.card V) :
    #(markedStates H hr hn) = r ! * #H.edges * (Fintype.card V - r + 1)! := by
  have hcard :
      #(markedStates H hr hn) =
        Fintype.card (Σ (e : H.edges) (v : ↥e.1),
          (Fin (r - 1) ≃ ↥(e.1.erase v.1)) ×
            (Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ))) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (markedStatesEquiv H hr hn).symm
  rw [hcard, Fintype.card_sigma]
  have hterm :
      ∀ (e : H.edges) (v : ↥e.1),
        Fintype.card ((Fin (r - 1) ≃ ↥(e.1.erase v.1)) ×
            (Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ))) =
          (r - 1)! * (Fintype.card V - r + 1)! := fun e v ↦ by
    have her_card : #(e.1.erase v.1) = r - 1 := by
      rw [Finset.card_erase_of_mem v.2, H.edge_card e.1 e.2]
    have hE_card : Fintype.card ↥(e.1.erase v.1) = r - 1 := by
      rw [Fintype.card_coe, her_card]
    have hEc_card : Fintype.card ↥((e.1.erase v.1)ᶜ) = Fintype.card V - r + 1 := by
      rw [Fintype.card_coe, Finset.card_compl, her_card]
      omega
    have eE : Fin (r - 1) ≃ ↥(e.1.erase v.1) := (Fintype.equivFinOfCardEq hE_card).symm
    have eEc : Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ) :=
      (Fintype.equivFinOfCardEq hEc_card).symm
    rw [Fintype.card_prod, Fintype.card_equiv eE, Fintype.card_equiv eEc, Fintype.card_fin,
      Fintype.card_fin]
  have hedge :
      ∀ e : H.edges,
        Fintype.card (Σ v : ↥e.1,
          (Fin (r - 1) ≃ ↥(e.1.erase v.1)) ×
            (Fin (Fintype.card V - r + 1) ≃ ↥((e.1.erase v.1)ᶜ))) =
          r ! * (Fintype.card V - r + 1)! := fun e ↦ by
    rw [Fintype.card_sigma]
    simp_rw [hterm e, Finset.sum_const, Finset.card_univ, Fintype.card_coe, H.edge_card e.1 e.2,
      smul_eq_mul]
    rw [← mul_assoc, Nat.mul_factorial_pred (by omega)]
  simp_rw [hedge, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  rw [← mul_assoc, mul_comm #H.edges (r !)]

end Counting

section Witnesses

/-- Concrete witness on `Fin 3`: the empty `2`-uniform hypergraph has `0` good permutations and
`0` marked states. -/
theorem empty_two_fin3_markedStates_witness :
    let H := TauCeti.UniformHypergraph.empty 2 (Fin 3);
    #(goodPermutations H (by decide) (by decide)) = 0 ∧
      #(markedStates H (by decide) (by decide)) = 0 := by
  intro H
  rw [card_goodPermutations, card_markedStates]
  simp [H]

/-- Concrete witness on `Fin 3`: the complete `2`-uniform hypergraph has `#H.shadow = 3`,
`#H.edges = 3`, `#(goodPermutations H) = 6`, and `#(markedStates H) = 12`. -/
theorem complete_two_fin3_markedStates_witness :
    let H := TauCeti.UniformHypergraph.complete 2 (Fin 3);
    #H.shadow = 3 ∧
      #H.edges = 3 ∧
      #(goodPermutations H (by decide) (by decide)) = 6 ∧
      #(markedStates H (by decide) (by decide)) = 12 := by
  intro H
  have hsh : H.shadow = (Finset.univ : Finset (Fin 3)).powersetCard 1 := by
    ext A
    rw [TauCeti.UniformHypergraph.mem_shadow_iff (by decide), Finset.mem_powersetCard]
    refine ⟨fun ⟨hA, _⟩ ↦ ⟨Finset.subset_univ A, hA⟩, fun ⟨_, hA⟩ ↦ ⟨hA, ?_⟩⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
    fin_cases x
    · exact ⟨{0, 1}, TauCeti.UniformHypergraph.mem_edges_complete.mpr (by decide), by decide⟩
    · exact ⟨{0, 1}, TauCeti.UniformHypergraph.mem_edges_complete.mpr (by decide), by decide⟩
    · exact ⟨{0, 2}, TauCeti.UniformHypergraph.mem_edges_complete.mpr (by decide), by decide⟩
  have hsh_card : #H.shadow = 3 := by
    rw [hsh, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hed_card : #H.edges = 3 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  refine ⟨hsh_card, hed_card, ?_, ?_⟩
  · rw [card_goodPermutations, hsh_card, Fintype.card_fin]
    decide
  · rw [card_markedStates, hed_card, Fintype.card_fin]
    decide

/-- Concrete witness on `Fin 3`: a single-edge `2`-uniform hypergraph has `#H.shadow = 2`,
`#H.edges = 1`, `#(goodPermutations H) = 4`, and `#(markedStates H) = 4`. -/
theorem singleEdge_two_fin3_markedStates_witness :
    let H := (TauCeti.UniformHypergraph.empty 2 (Fin 3)).insertEdge {0, 1} (by decide);
    #H.shadow = 2 ∧
      #H.edges = 1 ∧
      #(goodPermutations H (by decide) (by decide)) = 4 ∧
      #(markedStates H (by decide) (by decide)) = 4 := by
  intro H
  have hsh : H.shadow = ({({0} : Finset (Fin 3)), {1}} : Finset (Finset (Fin 3))) := by
    ext A
    rw [TauCeti.UniformHypergraph.mem_shadow_iff (by decide)]
    constructor
    · rintro ⟨hA, e, he, hsub⟩
      rw [TauCeti.UniformHypergraph.edges_insertEdge, TauCeti.UniformHypergraph.edges_empty,
        Finset.mem_insert] at he
      rcases he with rfl | hbot
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
        have hx : x ∈ ({0, 1} : Finset (Fin 3)) := hsub (Finset.mem_singleton_self x)
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hbot (Finset.notMem_empty _)
    · intro hA
      rcases Finset.mem_insert.mp hA with rfl | hA1
      · exact ⟨by decide, {0, 1}, by simp [H], by decide⟩
      · rw [Finset.mem_singleton.mp hA1]
        exact ⟨by decide, {0, 1}, by simp [H], by decide⟩
  have hsh_card : #H.shadow = 2 := by
    rw [hsh]
    decide
  have hed_card : #H.edges = 1 := by
    simp [H]
  refine ⟨hsh_card, hed_card, ?_, ?_⟩
  · rw [card_goodPermutations, hsh_card, Fintype.card_fin]
    decide
  · rw [card_markedStates, hed_card, Fintype.card_fin]
    decide

end Witnesses

end KalaiTightTrees
