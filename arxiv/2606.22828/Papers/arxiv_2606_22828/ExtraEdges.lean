module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.Preliminaries

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Linearly Many Extra Edges in $C_{4k+2}^4$-Free $4$-Graphs Beyond Complete Odd-Bipartite Templates

This module formalizes the concluding construction and quantitative Turán lower bound for full
$4$-uniform tight cycles $C_{4k+2}^4$ from Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`), proved
in Lean with standard axioms:

1. **Sunflower petal families and augmented odd-bipartite $4$-graphs**: `petalEdges`,
   `oddBipartiteWithPetals`, pairwise core intersection `inter_eq_of_mem_petalEdges`, disjointness
   from `oddBipartite 2 A B`, and `card_edges_oddBipartiteWithPetals`.
2. **Cyclic arc double-counting and opposite-parity arc intersections**: parity-class vertex
   double-counting on even tight cycles, `card_inter_cyclicArcFinset_four_of_odd_dist` (showing
   opposite-parity $4$-arcs on `Fin m` for even `m ≥ 10` meet in `0`, `1`, or `3` vertices), and
   the six-vertex case analysis on `Fin 6`.
3. **$C_{4k+2}^4$-freeness and $\Omega(n)$ extra edges**:
   `not_embeds_tightCycle_oddBipartiteWithPetals`,
   `exists_tightCycle_free_superset_oddBipartite`, `exists_tightCycle_free_extra_edges`,
   `b4_add_linear_le_singleTuranNumber_tightCycle`, and strict non-extremality
   `b4_lt_singleTuranNumber_tightCycle` for `n ≥ 7`.

## Main declarations

- `Papers.arxiv_2606_22828.petalEdges`, `oddBipartiteWithPetals`,
  `inter_eq_of_mem_petalEdges`, `card_edges_oddBipartiteWithPetals`
- `Papers.arxiv_2606_22828.card_inter_cyclicArcFinset_four_of_odd_dist`,
  `not_embeds_tightCycle_oddBipartiteWithPetals`
- `Papers.arxiv_2606_22828.exists_tightCycle_free_superset_oddBipartite`,
  `exists_tightCycle_free_extra_edges`, `b4_add_linear_le_singleTuranNumber_tightCycle`,
  `b4_lt_singleTuranNumber_tightCycle`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{SEC:Remarks}` (L1537–1538): `b4_lt_singleTuranNumber_tightCycle`.
- `\label{prop:full-cycle-extra-edges}` (L1540–1573): `petalEdges`, `oddBipartiteWithPetals`,
  `card_inter_cyclicArcFinset_four_of_odd_dist`,
  `not_embeds_tightCycle_oddBipartiteWithPetals`,
  `exists_tightCycle_free_superset_oddBipartite`,
  `exists_tightCycle_free_extra_edges`,
  `b4_add_linear_le_singleTuranNumber_tightCycle`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Sunflower petal families and augmented odd-bipartite $4$-graphs -/

/-- Given a fixed core finset `P` and a family `𝒬` of petal finsets, `petalEdges P 𝒬` is the
finset `{P ∪ Q | Q ∈ 𝒬}` of augmented hyperedges sharing `P`. -/
def petalEdges {V : Type*} [DecidableEq V] (P : Finset V) (𝒬 : Finset (Finset V)) :
    Finset (Finset V) :=
  𝒬.image (fun Q ↦ P ∪ Q)

/-- Definitional unfolding of `petalEdges P 𝒬`. -/
lemma petalEdges_def {V : Type*} [DecidableEq V] (P : Finset V) (𝒬 : Finset (Finset V)) :
    petalEdges P 𝒬 = 𝒬.image (fun Q ↦ P ∪ Q) := by rfl

/-- Membership characterization for `petalEdges P 𝒬`. -/
@[simp, grind =]
lemma mem_petalEdges_iff {V : Type*} [DecidableEq V] {P : Finset V} {𝒬 : Finset (Finset V)}
    {E : Finset V} :
    E ∈ petalEdges P 𝒬 ↔ ∃ Q ∈ 𝒬, P ∪ Q = E := by
  rw [petalEdges_def, mem_image]

/-- When every `Q ∈ 𝒬` is disjoint from `P`, `petalEdges P 𝒬` has cardinality `#𝒬`. -/
theorem card_petalEdges {V : Type*} [DecidableEq V] {P : Finset V} {𝒬 : Finset (Finset V)}
    (hdisj : ∀ Q ∈ 𝒬, Disjoint P Q) :
    #(petalEdges P 𝒬) = #𝒬 := by
  rw [petalEdges_def]
  refine card_image_of_injOn fun Q₁ hQ₁ Q₂ hQ₂ hEq ↦ ?_
  have hs₁ : (P ∪ Q₁) \ P = Q₁ := union_sdiff_cancel_left (hdisj Q₁ (mem_coe.mp hQ₁))
  have hs₂ : (P ∪ Q₂) \ P = Q₂ := union_sdiff_cancel_left (hdisj Q₂ (mem_coe.mp hQ₂))
  rw [← hs₁, ← hs₂, hEq]

/-- If `𝒬` is pairwise disjoint, any two distinct hyperedges in `petalEdges P 𝒬` intersect in
the core `P`. -/
theorem inter_eq_of_mem_petalEdges {V : Type*} [DecidableEq V] {P : Finset V}
    {𝒬 : Finset (Finset V)} (hpair : (𝒬 : Set (Finset V)).PairwiseDisjoint id)
    {E₁ E₂ : Finset V} (hE₁ : E₁ ∈ petalEdges P 𝒬) (hE₂ : E₂ ∈ petalEdges P 𝒬)
    (hne : E₁ ≠ E₂) :
    E₁ ∩ E₂ = P := by
  rcases mem_petalEdges_iff.mp hE₁ with ⟨Q₁, hQ₁, rfl⟩
  rcases mem_petalEdges_iff.mp hE₂ with ⟨Q₂, hQ₂, rfl⟩
  have hQne : Q₁ ≠ Q₂ := fun h ↦ hne (by rw [h])
  have hd : Disjoint Q₁ Q₂ := hpair (mem_coe.mpr hQ₁) (mem_coe.mpr hQ₂) hQne
  rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp hd, union_empty]

private lemma subset_and_card_of_mem_petalEdges {V : Type*} [DecidableEq V] {A P : Finset V}
    {𝒬 : Finset (Finset V)} (hPA : P ⊆ A) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2) {E : Finset V} (hE : E ∈ petalEdges P 𝒬) :
    E ⊆ A ∧ #E = 4 ∧ #(E ∩ A) = 4 := by
  rcases mem_petalEdges_iff.mp hE with ⟨Q, hQ, rfl⟩
  rcases h𝒬 Q hQ with ⟨hQsub, hQcard⟩
  have hd : Disjoint P Q := disjoint_sdiff_self_right.mono_right hQsub
  have hsub : P ∪ Q ⊆ A := union_subset hPA (hQsub.trans sdiff_subset)
  have hcard : #(P ∪ Q) = 4 := by rw [card_union_of_disjoint hd, hP, hQcard]
  exact ⟨hsub, hcard, by rw [inter_eq_left.mpr hsub, hcard]⟩

/-- When `P ⊆ A` has size `2` and every `Q ∈ 𝒬` is a $2$-subset of `A \ P`, `petalEdges P 𝒬` is
disjoint from `(oddBipartite 2 A B).edges` because every petal edge meets `A` in `4` vertices. -/
theorem disjoint_oddBipartite_petalEdges {V : Type*} [DecidableEq V] {A B P : Finset V}
    {𝒬 : Finset (Finset V)} (hPA : P ⊆ A) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2) :
    Disjoint (oddBipartite 2 A B).edges (petalEdges P 𝒬) := by
  rw [disjoint_left]
  intro E hodd hpet
  rcases mem_oddBipartite_edges_iff.mp hodd with ⟨_, _, hOddCard⟩
  have h4 := (subset_and_card_of_mem_petalEdges hPA hP h𝒬 hpet).2.2
  rw [h4] at hOddCard
  exact absurd hOddCard (by decide)

/-- The $4$-uniform hypergraph $\mathbb{B}_4^{\mathrm{odd}}(A, B) \cup \mathcal{M}$ obtained by
adjoining the sunflower family `petalEdges P 𝒬` of $4$-sets `P ∪ Q` (`Q ∈ 𝒬`) to
`oddBipartite 2 A B`. -/
def oddBipartiteWithPetals {V : Type*} [DecidableEq V] (A B P : Finset V)
    (𝒬 : Finset (Finset V)) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Disjoint P Q ∧ #Q = 2) : UniformHypergraph 4 V where
  edges := (oddBipartite 2 A B).edges ∪ petalEdges P 𝒬
  edge_card E hE := by
    rcases mem_union.mp hE with hodd | hpet
    · exact (oddBipartite 2 A B).edge_card E hodd
    · rcases mem_petalEdges_iff.mp hpet with ⟨Q, hQ, rfl⟩
      rw [card_union_of_disjoint (h𝒬 Q hQ).1, hP, (h𝒬 Q hQ).2]

/-- Definitional unfolding of `oddBipartiteWithPetals`. -/
lemma oddBipartiteWithPetals_def {V : Type*} [DecidableEq V] (A B P : Finset V)
    (𝒬 : Finset (Finset V)) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Disjoint P Q ∧ #Q = 2) :
    (oddBipartiteWithPetals A B P 𝒬 hP h𝒬).edges =
      (oddBipartite 2 A B).edges ∪ petalEdges P 𝒬 := by rfl

/-- Membership characterization for `(oddBipartiteWithPetals A B P 𝒬 hP h𝒬).edges`. -/
@[simp, grind =]
lemma mem_oddBipartiteWithPetals_edges_iff {V : Type*} [DecidableEq V] {A B P : Finset V}
    {𝒬 : Finset (Finset V)} {hP : #P = 2} {h𝒬 : ∀ Q ∈ 𝒬, Disjoint P Q ∧ #Q = 2}
    {E : Finset V} :
    E ∈ (oddBipartiteWithPetals A B P 𝒬 hP h𝒬).edges ↔
      E ∈ (oddBipartite 2 A B).edges ∨ E ∈ petalEdges P 𝒬 := by
  rw [oddBipartiteWithPetals_def, mem_union]

/-- Every hyperedge of `oddBipartite 2 A B` is a hyperedge of `oddBipartiteWithPetals`. -/
theorem oddBipartite_edges_subset_oddBipartiteWithPetals {V : Type*} [DecidableEq V]
    (A B P : Finset V) (𝒬 : Finset (Finset V)) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Disjoint P Q ∧ #Q = 2) :
    (oddBipartite 2 A B).edges ⊆ (oddBipartiteWithPetals A B P 𝒬 hP h𝒬).edges := by
  rw [oddBipartiteWithPetals_def]
  exact subset_union_left

/-- When `P ⊆ A` has size `2` and every `Q ∈ 𝒬` is a $2$-subset of `A \ P`, the augmented
hypergraph `oddBipartiteWithPetals` has `#(oddBipartite 2 A B).edges + #𝒬` hyperedges. -/
theorem card_edges_oddBipartiteWithPetals {V : Type*} [DecidableEq V] {A B P : Finset V}
    {𝒬 : Finset (Finset V)} (hPA : P ⊆ A) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2) :
    #(oddBipartiteWithPetals A B P 𝒬 hP
        (fun Q hQ ↦ ⟨disjoint_sdiff_self_right.mono_right (h𝒬 Q hQ).1, (h𝒬 Q hQ).2⟩)).edges =
      #(oddBipartite 2 A B).edges + #𝒬 := by
  rw [oddBipartiteWithPetals_def,
    card_union_of_disjoint (disjoint_oddBipartite_petalEdges hPA hP h𝒬),
    card_petalEdges (fun Q hQ ↦ disjoint_sdiff_self_right.mono_right (h𝒬 Q hQ).1)]

private lemma exists_disjoint_petal_pairs {V : Type*} [DecidableEq V] (A : Finset V)
    (hA : 2 ≤ #A) :
    ∃ (P : Finset V) (𝒬 : Finset (Finset V)),
      P ⊆ A ∧ #P = 2 ∧ #𝒬 = (#A - 2) / 2 ∧
      (∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2) ∧
      (𝒬 : Set (Finset V)).PairwiseDisjoint id := by
  let e : Fin #A ≃ A := A.equivFin.symm
  have he_val : ∀ {i₁ i₂ : Fin #A}, (e i₁).1 = (e i₂).1 → i₁.1 = i₂.1 :=
    fun h ↦ congrArg Fin.val (e.injective (Subtype.ext h))
  let P : Finset V := {(e ⟨0, by omega⟩).1, (e ⟨1, by omega⟩).1}
  have hPA : P ⊆ A := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact (e _).2
    · rw [mem_singleton.mp hv]; exact (e _).2
  have hPcard : #P = 2 := card_pair fun hEq ↦ by have := he_val hEq; dsimp only at this; omega
  let pairAt : Fin ((#A - 2) / 2) → Finset V := fun j ↦
    {(e ⟨2 + 2 * j.1, by omega⟩).1, (e ⟨3 + 2 * j.1, by omega⟩).1}
  have hpair_card : ∀ j : Fin ((#A - 2) / 2), #(pairAt j) = 2 := fun j ↦
    card_pair fun hEq ↦ by have := he_val hEq; dsimp only at this; omega
  have hnotP : ∀ (i : Fin #A), 2 ≤ i.1 → (e i).1 ∉ P := fun i hi hmemP ↦ by
    rcases mem_insert.mp hmemP with h0 | h1
    · have := he_val h0; dsimp only at this; omega
    · have := he_val (mem_singleton.mp h1); dsimp only at this; omega
  have hpair_sub : ∀ j : Fin ((#A - 2) / 2), pairAt j ⊆ A \ P := fun j v hv ↦ by
    rw [mem_sdiff]
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨(e _).2, hnotP _ (by dsimp; omega)⟩
    · rw [mem_singleton.mp hv]; exact ⟨(e _).2, hnotP _ (by dsimp; omega)⟩
  have hpair_disj : ∀ j₁ j₂ : Fin ((#A - 2) / 2),
      j₁ ≠ j₂ → Disjoint (pairAt j₁) (pairAt j₂) := by
    intro j₁ j₂ hne
    rw [disjoint_left]
    intro v hv₁ hv₂
    rcases mem_insert.mp hv₁ with rfl | hv₁ <;> rcases mem_insert.mp hv₂ with hEq | hv₂
    · have := he_val hEq; dsimp only at this; exact hne (Fin.ext (by omega))
    · have := he_val (mem_singleton.mp hv₂); dsimp only at this; exact hne (Fin.ext (by omega))
    · rw [mem_singleton.mp hv₁] at hEq
      have := he_val hEq; dsimp only at this; exact hne (Fin.ext (by omega))
    · have := he_val ((mem_singleton.mp hv₁).symm.trans (mem_singleton.mp hv₂))
      dsimp only at this; exact hne (Fin.ext (by omega))
  have hinj : Function.Injective pairAt := fun j₁ j₂ hEq ↦ by
    by_contra hne
    have hd := hpair_disj j₁ j₂ hne
    rw [hEq, disjoint_self, bot_eq_empty] at hd
    have hc := hpair_card j₂
    rw [hd, card_empty] at hc
    omega
  let 𝒬 : Finset (Finset V) := univ.image pairAt
  refine ⟨P, 𝒬, hPA, hPcard, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro Q hQ
    rcases mem_image.mp hQ with ⟨j, _, rfl⟩
    exact ⟨hpair_sub j, hpair_card j⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases mem_image.mp (mem_coe.mp hQ₁) with ⟨j₁, _, rfl⟩
    rcases mem_image.mp (mem_coe.mp hQ₂) with ⟨j₂, _, rfl⟩
    exact hpair_disj j₁ j₂ fun hj ↦ hne (by rw [hj])

/-! ### 2. Cyclic arc parity double-counting and opposite-parity arc intersections -/

private lemma mod_lt_two_mul {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hadd : a = (a - m) + m * 1 := by omega
    conv_lhs => rw [hadd]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma image_eq_imp_eq {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (h : s.image f = t.image f) : s = t := by
  ext x
  constructor
  · intro hx
    have hfx : f x ∈ t.image f := by rw [← h]; exact mem_image_of_mem f hx
    rcases mem_image.mp hfx with ⟨y, hy, hyx⟩
    rwa [← hf hyx]
  · intro hx
    have hfx : f x ∈ s.image f := by rw [h]; exact mem_image_of_mem f hx
    rcases mem_image.mp hfx with ⟨y, hy, hyx⟩
    rwa [← hf hyx]

private lemma card_parity_indices (k : ℕ) {s : ℕ} (hs : s < 2) :
    #(univ.filter (fun i : Fin (4 * k + 2) ↦ i.1 % 2 = s)) = 2 * k + 1 := by
  calc #(univ.filter (fun i : Fin (4 * k + 2) ↦ i.1 % 2 = s))
      = #(univ : Finset (Fin (2 * k + 1))) := by
        refine card_bij (fun i _ ↦ ⟨i.1 / 2, by omega⟩)
          (fun _ _ ↦ mem_univ _)
          (fun i₁ h₁ i₂ h₂ hEq ↦ ?_)
          (fun j _ ↦ ⟨⟨2 * j.1 + s, by omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
        have hp₁ := (mem_filter.mp h₁).2
        have hp₂ := (mem_filter.mp h₂).2
        have hv := congrArg Fin.val hEq
        dsimp only at hv
        exact Fin.ext (by omega)
    _ = 2 * k + 1 := by rw [card_univ, Fintype.card_fin]

private lemma mem_cyclicArcFinset_four_iff_prev {m : ℕ} (hm : 6 ≤ m) (i x : Fin m) :
    x ∈ cyclicArcFinset m 4 i ↔
      ∃ r < 4, i = ⟨(x.1 + (m - r)) % m, Nat.mod_lt _ (by omega)⟩ := by
  rw [mem_cyclicArcFinset_iff]
  constructor
  · rintro ⟨r, hr, hxr⟩
    refine ⟨r, hr, Fin.ext ?_⟩
    dsimp only
    rw [← hxr, mod_lt_two_mul (a := i.1 + r) (m := m) (by omega),
      mod_lt_two_mul (m := m) (by split_ifs <;> omega)]
    split_ifs <;> omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    dsimp only
    rw [mod_lt_two_mul (a := x.1 + (m - r)) (m := m) (by omega),
      mod_lt_two_mul (m := m) (by split_ifs <;> omega)]
    split_ifs <;> omega

private lemma card_parity_arcs_containing {m : ℕ} (hm : 6 ≤ m) (heven : m % 2 = 0)
    {s : ℕ} (hs : s < 2) (x : Fin m) :
    #(univ.filter (fun i : Fin m ↦ i.1 % 2 = s ∧ x ∈ cyclicArcFinset m 4 i)) = 2 := by
  let u : ℕ → Fin m := fun r ↦ ⟨(x.1 + (m - r)) % m, Nat.mod_lt _ (by omega)⟩
  have hu_ne : ∀ r₁ r₂ : ℕ, r₁ < 4 → r₂ < 4 → r₁ ≠ r₂ → u r₁ ≠ u r₂ := by
    intro r₁ r₂ hr₁ hr₂ hne hEq
    have hv := congrArg Fin.val hEq
    dsimp only [u] at hv
    rw [mod_lt_two_mul (m := m) (by omega), mod_lt_two_mul (m := m) (by omega)] at hv
    split_ifs at hv <;> omega
  have hu_par : ∀ r < 4, (u r).1 % 2 = (x.1 + r) % 2 := fun r hr ↦ by
    dsimp only [u]
    rw [mod_lt_two_mul (m := m) (by omega)]
    split_ifs <;> omega
  by_cases hxs : x.1 % 2 = s
  · have hfilt : univ.filter (fun i : Fin m ↦ i.1 % 2 = s ∧ x ∈ cyclicArcFinset m 4 i) =
        {u 0, u 2} := by
      ext i
      rw [mem_filter, mem_cyclicArcFinset_four_iff_prev hm, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, hpar, r, hr, rfl⟩
        change u r = u 0 ∨ u r = u 2
        have hpar' := hu_par r hr
        rw [hpar] at hpar'
        have : r = 0 ∨ r = 2 := by omega
        rcases this with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨mem_univ _, by rw [hu_par 0 (by decide)]; omega, 0, by decide, rfl⟩
        · exact ⟨mem_univ _, by rw [hu_par 2 (by decide)]; omega, 2, by decide, rfl⟩
    rw [hfilt, card_pair (hu_ne 0 2 (by decide) (by decide) (by decide))]
  · have hfilt : univ.filter (fun i : Fin m ↦ i.1 % 2 = s ∧ x ∈ cyclicArcFinset m 4 i) =
        {u 1, u 3} := by
      ext i
      rw [mem_filter, mem_cyclicArcFinset_four_iff_prev hm, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, hpar, r, hr, rfl⟩
        change u r = u 1 ∨ u r = u 3
        have hpar' := hu_par r hr
        rw [hpar] at hpar'
        have : r = 1 ∨ r = 3 := by omega
        rcases this with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨mem_univ _, by rw [hu_par 1 (by decide)]; omega, 1, by decide, rfl⟩
        · exact ⟨mem_univ _, by rw [hu_par 3 (by decide)]; omega, 3, by decide, rfl⟩
    rw [hfilt, card_pair (hu_ne 1 3 (by decide) (by decide) (by decide))]

private lemma sum_parity_arcs_even {m : ℕ} (hm : 6 ≤ m) (heven : m % 2 = 0)
    {s : ℕ} (hs : s < 2) {V : Type*} [DecidableEq V] {f : Fin m → V}
    (hfinj : Function.Injective f) (A : Finset V) :
    (∑ i ∈ univ.filter (fun i : Fin m ↦ i.1 % 2 = s),
      #((cyclicArcFinset m 4 i).image f ∩ A)) % 2 = 0 := by
  let P_s : Finset (Fin m) := univ.filter (fun i : Fin m ↦ i.1 % 2 = s)
  have hterm : ∀ i : Fin m, #((cyclicArcFinset m 4 i).image f ∩ A) =
      ∑ x ∈ cyclicArcFinset m 4 i, if f x ∈ A then 1 else 0 := fun i ↦ by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    refine (card_bij (fun x _ ↦ f x)
      (fun x hx ↦ mem_inter.mpr ⟨mem_image_of_mem f (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ hfinj h)
      (fun v hv ↦ ?_)).symm
    rcases mem_inter.mp hv with ⟨himg, hvA⟩
    rcases mem_image.mp himg with ⟨x, hx, rfl⟩
    exact ⟨x, mem_filter.mpr ⟨hx, hvA⟩, rfl⟩
  have hsum : ∑ i ∈ P_s, #((cyclicArcFinset m 4 i).image f ∩ A) =
      2 * ∑ x : Fin m, if f x ∈ A then 1 else 0 := by
    calc ∑ i ∈ P_s, #((cyclicArcFinset m 4 i).image f ∩ A)
        = ∑ i ∈ P_s, ∑ x ∈ cyclicArcFinset m 4 i, if f x ∈ A then 1 else 0 :=
          sum_congr rfl fun i _ ↦ hterm i
      _ = ∑ i ∈ P_s, ∑ x : Fin m,
            if x ∈ cyclicArcFinset m 4 i then (if f x ∈ A then 1 else 0) else 0 := by
          refine sum_congr rfl fun i _ ↦ ?_
          conv_rhs => rw [← sum_filter]
          have hfeq : univ.filter (fun x ↦ x ∈ cyclicArcFinset m 4 i) = cyclicArcFinset m 4 i := by
            ext x; simp
          rw [hfeq]
      _ = ∑ x : Fin m, ∑ i ∈ P_s,
            if x ∈ cyclicArcFinset m 4 i then (if f x ∈ A then 1 else 0) else 0 := sum_comm
      _ = ∑ x : Fin m, 2 * (if f x ∈ A then 1 else 0) := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [← sum_filter, sum_const, smul_eq_mul]
          have hfeq : P_s.filter (fun i ↦ x ∈ cyclicArcFinset m 4 i) =
              univ.filter (fun i : Fin m ↦ i.1 % 2 = s ∧ x ∈ cyclicArcFinset m 4 i) := by
            ext i; simp [P_s]
          rw [hfeq, card_parity_arcs_containing hm heven hs x]
      _ = 2 * ∑ x : Fin m, if f x ∈ A then 1 else 0 := (mul_sum _ _ _).symm
  rw [hsum, Nat.mul_mod_right]

private lemma card_inter_cyclicArcFinset_four_of_half_odd {m : ℕ} (hm : 10 ≤ m)
    {i₀ i₁ : Fin m} {d : ℕ} (hd_eq : d = (i₁.1 + (m - i₀.1)) % m)
    (hd_half : d ≤ m / 2) (hd_odd : d % 2 = 1) :
    #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 0 ∨
      #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 1 ∨
      #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 3 := by
  have hi₁ : (i₀.1 + d) % m = i₁.1 := by
    rw [hd_eq, mod_lt_two_mul (m := m) (by omega), mod_lt_two_mul (m := m) (by omega)]
    split_ifs <;> omega
  let v : ℕ → Fin m := fun r ↦ ⟨(i₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩
  have hv_ne : ∀ r₁ r₂ : ℕ, r₁ < 4 → r₂ < 4 → r₁ ≠ r₂ → v r₁ ≠ v r₂ := by
    intro r₁ r₂ hr₁ hr₂ hne hEq
    have hv := congrArg Fin.val hEq
    dsimp only [v] at hv
    rw [mod_lt_two_mul (m := m) (by omega), mod_lt_two_mul (m := m) (by omega)] at hv
    split_ifs at hv <;> omega
  have hinter : ∀ x : Fin m,
      x ∈ cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁ ↔
        ∃ r₀ < 4, d ≤ r₀ ∧ x = v r₀ := by
    intro x
    rw [mem_inter, mem_cyclicArcFinset_iff, mem_cyclicArcFinset_iff]
    constructor
    · rintro ⟨⟨r₀, hr₀, hx₀⟩, ⟨r₁, hr₁, hx₁⟩⟩
      refine ⟨r₀, hr₀, ?_, Fin.ext hx₀.symm⟩
      have hEq : (i₀.1 + r₀) % m = (i₁.1 + r₁) % m := hx₀.trans hx₁.symm
      rw [mod_lt_two_mul (m := m) (by omega), mod_lt_two_mul (m := m) (by omega)] at hEq
      rw [mod_lt_two_mul (m := m) (by omega)] at hi₁
      split_ifs at hEq hi₁ <;> omega
    · rintro ⟨r₀, hr₀, hdr₀, rfl⟩
      refine ⟨⟨r₀, hr₀, rfl⟩, ⟨r₀ - d, by omega, ?_⟩⟩
      dsimp only [v]
      rw [mod_lt_two_mul (m := m) (by omega), mod_lt_two_mul (m := m) (by omega)]
      rw [mod_lt_two_mul (m := m) (by omega)] at hi₁
      split_ifs at hi₁ ⊢ <;> omega
  have hd_cases : d = 1 ∨ d = 3 ∨ 5 ≤ d := by omega
  rcases hd_cases with rfl | rfl | hd5
  · right; right
    have heq : cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁ = {v 1, v 2, v 3} := by
      ext x
      rw [hinter, mem_insert, mem_insert, mem_singleton]
      exact ⟨fun ⟨r₀, hr₀, hdr₀, hxv⟩ ↦ by
          have : r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 3 := by omega
          rcases this with rfl | rfl | rfl <;> simp [hxv],
        by rintro (rfl | rfl | rfl)
           · exact ⟨1, by decide, by decide, rfl⟩
           · exact ⟨2, by decide, by decide, rfl⟩
           · exact ⟨3, by decide, by decide, rfl⟩⟩
    rw [heq, card_insert_of_notMem, card_pair (hv_ne 2 3 (by decide) (by decide) (by decide))]
    simp [hv_ne 1 2 (by decide) (by decide) (by decide),
      hv_ne 1 3 (by decide) (by decide) (by decide)]
  · right; left
    have heq : cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁ = {v 3} := by
      ext x
      rw [hinter, mem_singleton]
      exact ⟨fun ⟨r₀, hr₀, hdr₀, hxv⟩ ↦ by
          have hr3 : r₀ = 3 := by omega
          rw [← hr3]
          exact hxv,
        fun hxv ↦ ⟨3, by decide, by decide, hxv⟩⟩
    rw [heq, card_singleton]
  · left
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rcases (hinter x).mp hx with ⟨r₀, hr₀, hdr₀, _⟩
    omega

/-- On `Fin m` with `m ≥ 10` even, any two cyclic $4$-arcs whose starting indices have opposite
parity intersect in `0`, `1`, or `3` vertices (never `2`). -/
theorem card_inter_cyclicArcFinset_four_of_odd_dist {m : ℕ} (hm : 10 ≤ m) (heven : m % 2 = 0)
    {i₀ i₁ : Fin m} (hpar : i₀.1 % 2 ≠ i₁.1 % 2) :
    #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 0 ∨
      #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 1 ∨
      #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 3 := by
  let d₀₁ : ℕ := (i₁.1 + (m - i₀.1)) % m
  let d₁₀ : ℕ := (i₀.1 + (m - i₁.1)) % m
  have hd₀₁_odd : d₀₁ % 2 = 1 := by
    dsimp only [d₀₁]
    rw [mod_lt_two_mul (m := m) (by omega)]
    split_ifs <;> omega
  have hd₁₀_odd : d₁₀ % 2 = 1 := by
    dsimp only [d₁₀]
    rw [mod_lt_two_mul (m := m) (by omega)]
    split_ifs <;> omega
  have hsum : d₀₁ + d₁₀ = m := by
    dsimp only [d₀₁, d₁₀]
    rw [mod_lt_two_mul (m := m) (by omega), mod_lt_two_mul (m := m) (by omega)]
    split_ifs <;> omega
  have hhalf : d₀₁ ≤ m / 2 ∨ d₁₀ ≤ m / 2 := by omega
  rcases hhalf with h₀₁ | h₁₀
  · exact card_inter_cyclicArcFinset_four_of_half_odd hm rfl h₀₁ hd₀₁_odd
  · rw [inter_comm]
    exact card_inter_cyclicArcFinset_four_of_half_odd hm rfl h₁₀ hd₁₀_odd

/-! ### 3. Six-vertex arc lemmas and $C_{4k+2}^4$-freeness of augmented odd-bipartite $4$-graphs -/

private lemma six_even_arcs_inter_ne :
    cyclicArcFinset 6 4 ⟨0, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨2, by decide⟩ ≠
      cyclicArcFinset 6 4 ⟨2, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨4, by decide⟩ := by
  intro hEq
  have hmem : (⟨2, by decide⟩ : Fin 6) ∈
      cyclicArcFinset 6 4 ⟨2, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨4, by decide⟩ :=
    hEq ▸ mem_inter.mpr
      ⟨mem_cyclicArcFinset_iff.mpr ⟨2, by decide, rfl⟩,
       mem_cyclicArcFinset_iff.mpr ⟨0, by decide, rfl⟩⟩
  rcases mem_cyclicArcFinset_iff.mp (mem_inter.mp hmem).2 with ⟨j, hj, hval⟩
  dsimp only at hval
  omega

private lemma six_odd_arcs_inter_ne :
    cyclicArcFinset 6 4 ⟨1, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨3, by decide⟩ ≠
      cyclicArcFinset 6 4 ⟨3, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨5, by decide⟩ := by
  intro hEq
  have hmem : (⟨3, by decide⟩ : Fin 6) ∈
      cyclicArcFinset 6 4 ⟨3, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨5, by decide⟩ :=
    hEq ▸ mem_inter.mpr
      ⟨mem_cyclicArcFinset_iff.mpr ⟨2, by decide, rfl⟩,
       mem_cyclicArcFinset_iff.mpr ⟨0, by decide, rfl⟩⟩
  rcases mem_cyclicArcFinset_iff.mp (mem_inter.mp hmem).2 with ⟨j, hj, hval⟩
  dsimp only at hval
  omega

private lemma six_arc_inter_eq_two_imp_union_univ {i₀ i₁ : Fin 6}
    (h0 : i₀.1 % 2 = 0) (h1 : i₁.1 % 2 = 1)
    (hcard : #(cyclicArcFinset 6 4 i₀ ∩ cyclicArcFinset 6 4 i₁) = 2) :
    i₁.1 = (i₀.1 + 3) % 6 ∧ cyclicArcFinset 6 4 i₀ ∪ cyclicArcFinset 6 4 i₁ = univ := by
  have hnot1 : i₁.1 ≠ (i₀.1 + 1) % 6 := fun h ↦ by
    have hi₁ : i₁ = ⟨(i₀.1 + 1) % 6, Nat.mod_lt _ (Fin.pos i₀)⟩ := Fin.ext h
    rw [hi₁, card_inter_cyclicArcFinset_succ (by decide : 4 < 6) i₀] at hcard
    omega
  have hnot5 : i₀.1 ≠ (i₁.1 + 1) % 6 := fun h ↦ by
    have hi₀ : i₀ = ⟨(i₁.1 + 1) % 6, Nat.mod_lt _ (Fin.pos i₁)⟩ := Fin.ext h
    rw [inter_comm, hi₀, card_inter_cyclicArcFinset_succ (by decide : 4 < 6) i₁] at hcard
    omega
  have h3 : i₁.1 = (i₀.1 + 3) % 6 := by omega
  refine ⟨h3, ?_⟩
  ext x
  simp only [mem_union, mem_cyclicArcFinset_iff, mem_univ, iff_true]
  let r : ℕ := (x.1 + (6 - i₀.1)) % 6
  have hr_lt : r < 6 := Nat.mod_lt _ (by decide)
  have hxr : (i₀.1 + r) % 6 = x.1 := by dsimp [r]; omega
  by_cases hr4 : r < 4
  · exact Or.inl ⟨r, hr4, hxr⟩
  · exact Or.inr ⟨r - 3, by omega, by omega⟩

private lemma odd_card_petal_indices {k : ℕ} (hk : 1 ≤ k) {V : Type*} [DecidableEq V]
    {A B P : Finset V} {𝒬 : Finset (Finset V)}
    (hPA : P ⊆ A) (hP : #P = 2) (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2)
    {f : Fin (4 * k + 2) → V} (hfinj : Function.Injective f)
    (hfhom : (tightCycle 4 (4 * k + 2) (by omega)).IsHom
      (oddBipartiteWithPetals A B P 𝒬 hP
        (fun Q hQ ↦ ⟨disjoint_sdiff_self_right.mono_right (h𝒬 Q hQ).1, (h𝒬 Q hQ).2⟩)) f)
    {s : ℕ} (hs : s < 2) :
    Odd #(univ.filter (fun i : Fin (4 * k + 2) ↦
      i.1 % 2 = s ∧ (cyclicArcFinset (4 * k + 2) 4 i).image f ∈ petalEdges P 𝒬)) := by
  let m : ℕ := 4 * k + 2
  let E : Fin m → Finset V := fun i ↦ (cyclicArcFinset m 4 i).image f
  let P_s : Finset (Fin m) := univ.filter (fun i : Fin m ↦ i.1 % 2 = s)
  let I_s : Finset (Fin m) := P_s.filter (fun i ↦ E i ∈ petalEdges P 𝒬)
  let J_s : Finset (Fin m) := P_s.filter (fun i ↦ E i ∉ petalEdges P 𝒬)
  have hE_mem : ∀ i : Fin m, E i ∈ (oddBipartite 2 A B).edges ∨ E i ∈ petalEdges P 𝒬 := by
    intro i
    have harc : cyclicArcFinset m 4 i ∈ (tightCycle 4 m (by omega)).edges :=
      (mem_tightCycle_edges_iff (by omega)).mpr ⟨i, rfl⟩
    exact mem_oddBipartiteWithPetals_edges_iff.mp (isHom_iff.mp hfhom _ harc)
  have hsum_even : (∑ i ∈ P_s, #(E i ∩ A)) % 2 = 0 :=
    sum_parity_arcs_even (m := m) (by dsimp [m]; omega) (by dsimp [m]; omega) hs hfinj A
  have hcast_zero : ((∑ i ∈ P_s, #(E i ∩ A) : ℕ) : ZMod 2) = 0 := by
    rw [← ZMod.natCast_mod _ 2, hsum_even, Nat.cast_zero]
  have hsplit : P_s = I_s ∪ J_s := (filter_union_filter_not_eq _ P_s).symm
  have hdisjIJ : Disjoint I_s J_s := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hsum_I : ∑ i ∈ I_s, (#(E i ∩ A) : ZMod 2) = 0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    have h4 := (subset_and_card_of_mem_petalEdges hPA hP h𝒬 (mem_filter.mp hi).2).2.2
    rw [h4]
    decide
  have hsum_J : ∑ i ∈ J_s, (#(E i ∩ A) : ZMod 2) = (#J_s : ZMod 2) := by
    have hone : ∀ i ∈ J_s, (#(E i ∩ A) : ZMod 2) = 1 := fun i hi ↦ by
      have hnot : E i ∉ petalEdges P 𝒬 := (mem_filter.mp hi).2
      have hodd : Odd #(E i ∩ A) :=
        (mem_oddBipartite_edges_iff.mp ((hE_mem i).resolve_right hnot)).2.2
      rw [Nat.odd_iff] at hodd
      have h1 : ((#(E i ∩ A) % 2 : ℕ) : ZMod 2) = 1 := by rw [hodd, Nat.cast_one]
      rwa [ZMod.natCast_mod] at h1
    rw [sum_congr rfl hone, sum_const, nsmul_one]
  have hJ_zero : (#J_s : ZMod 2) = 0 := by
    rw [Nat.cast_sum, hsplit, sum_union hdisjIJ, hsum_I, hsum_J, zero_add] at hcast_zero
    exact hcast_zero
  have hcard_IJ : #I_s + #J_s = 2 * k + 1 := by
    rw [← card_union_of_disjoint hdisjIJ, ← hsplit]
    exact card_parity_indices k hs
  have hI_one : (#I_s : ZMod 2) = 1 := by
    have hcast_IJ : ((#I_s + #J_s : ℕ) : ZMod 2) = ((2 * k + 1 : ℕ) : ZMod 2) :=
      congrArg Nat.cast hcard_IJ
    push_cast at hcast_IJ
    rw [hJ_zero, add_zero, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add] at hcast_IJ
    exact hcast_IJ
  have hI_odd : Odd #I_s := by
    rw [Nat.odd_iff]
    have hv := congrArg ZMod.val hI_one
    rwa [ZMod.val_natCast] at hv
  have hI_eq : I_s = univ.filter (fun i : Fin m ↦ i.1 % 2 = s ∧ E i ∈ petalEdges P 𝒬) := by
    ext i; simp [I_s, P_s]
  rwa [← hI_eq]

private lemma not_embeds_tightCycle_six_oddBipartiteWithPetals
    {V : Type*} [DecidableEq V] {A B P : Finset V} {𝒬 : Finset (Finset V)}
    (hPA : P ⊆ A) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2)
    (hpair : (𝒬 : Set (Finset V)).PairwiseDisjoint id) :
    ¬ (tightCycle 4 6 (by decide)).Embeds
      (oddBipartiteWithPetals A B P 𝒬 hP
        (fun Q hQ ↦ ⟨disjoint_sdiff_self_right.mono_right (h𝒬 Q hQ).1, (h𝒬 Q hQ).2⟩)) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let E : Fin 6 → Finset V := fun i ↦ (cyclicArcFinset 6 4 i).image f
  have hE_inj : Function.Injective E := fun i₁ i₂ hEq ↦
    cyclicArcFinset_injective (by decide) (by decide) (image_eq_imp_eq hfinj hEq)
  have hE_inter_card : ∀ i₁ i₂ : Fin 6,
      #(E i₁ ∩ E i₂) = #(cyclicArcFinset 6 4 i₁ ∩ cyclicArcFinset 6 4 i₂) := fun i₁ i₂ ↦ by
    dsimp only [E]
    rw [← image_inter _ _ hfinj, card_image_of_injective _ hfinj]
  let I : ℕ → Finset (Fin 6) := fun s ↦
    univ.filter (fun i : Fin 6 ↦ i.1 % 2 = s ∧ E i ∈ petalEdges P 𝒬)
  have hI0_odd : Odd #(I 0) :=
    odd_card_petal_indices (k := 1) le_rfl hPA hP h𝒬 hfinj hfhom (by decide)
  have hI1_odd : Odd #(I 1) :=
    odd_card_petal_indices (k := 1) le_rfl hPA hP h𝒬 hfinj hfhom (by decide)
  have hI_le : ∀ s < 2, #(I s) ≤ 3 := fun s hs ↦ by
    calc #(I s)
        ≤ #(univ.filter (fun i : Fin 6 ↦ i.1 % 2 = s)) :=
          card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
      _ = 3 := card_parity_indices 1 hs
  have hI0_not3 : #(I 0) ≠ 3 := fun h3 ↦ by
    have heq : I 0 = univ.filter (fun i : Fin 6 ↦ i.1 % 2 = 0) :=
      eq_of_subset_of_card_le
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩)
        (by rw [card_parity_indices 1 (by decide), h3])
    have hm0 : (⟨0, by decide⟩ : Fin 6) ∈ I 0 := by rw [heq]; decide
    have hm2 : (⟨2, by decide⟩ : Fin 6) ∈ I 0 := by rw [heq]; decide
    have hm4 : (⟨4, by decide⟩ : Fin 6) ∈ I 0 := by rw [heq]; decide
    have hp02 : E ⟨0, by decide⟩ ∩ E ⟨2, by decide⟩ = P :=
      inter_eq_of_mem_petalEdges hpair (mem_filter.mp hm0).2.2 (mem_filter.mp hm2).2.2
        (hE_inj.ne (by decide))
    have hp24 : E ⟨2, by decide⟩ ∩ E ⟨4, by decide⟩ = P :=
      inter_eq_of_mem_petalEdges hpair (mem_filter.mp hm2).2.2 (mem_filter.mp hm4).2.2
        (hE_inj.ne (by decide))
    have himg : (cyclicArcFinset 6 4 ⟨0, by decide⟩ ∩
          cyclicArcFinset 6 4 ⟨2, by decide⟩).image f =
        (cyclicArcFinset 6 4 ⟨2, by decide⟩ ∩
          cyclicArcFinset 6 4 ⟨4, by decide⟩).image f := by
      rw [image_inter _ _ hfinj, image_inter _ _ hfinj]
      exact hp02.trans hp24.symm
    exact six_even_arcs_inter_ne (image_eq_imp_eq hfinj himg)
  have hI1_not3 : #(I 1) ≠ 3 := fun h3 ↦ by
    have heq : I 1 = univ.filter (fun i : Fin 6 ↦ i.1 % 2 = 1) :=
      eq_of_subset_of_card_le
        (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩)
        (by rw [card_parity_indices 1 (by decide), h3])
    have hm1 : (⟨1, by decide⟩ : Fin 6) ∈ I 1 := by rw [heq]; decide
    have hm3 : (⟨3, by decide⟩ : Fin 6) ∈ I 1 := by rw [heq]; decide
    have hm5 : (⟨5, by decide⟩ : Fin 6) ∈ I 1 := by rw [heq]; decide
    have hp13 : E ⟨1, by decide⟩ ∩ E ⟨3, by decide⟩ = P :=
      inter_eq_of_mem_petalEdges hpair (mem_filter.mp hm1).2.2 (mem_filter.mp hm3).2.2
        (hE_inj.ne (by decide))
    have hp35 : E ⟨3, by decide⟩ ∩ E ⟨5, by decide⟩ = P :=
      inter_eq_of_mem_petalEdges hpair (mem_filter.mp hm3).2.2 (mem_filter.mp hm5).2.2
        (hE_inj.ne (by decide))
    have himg : (cyclicArcFinset 6 4 ⟨1, by decide⟩ ∩
          cyclicArcFinset 6 4 ⟨3, by decide⟩).image f =
        (cyclicArcFinset 6 4 ⟨3, by decide⟩ ∩
          cyclicArcFinset 6 4 ⟨5, by decide⟩).image f := by
      rw [image_inter _ _ hfinj, image_inter _ _ hfinj]
      exact hp13.trans hp35.symm
    exact six_odd_arcs_inter_ne (image_eq_imp_eq hfinj himg)
  have hI0_one : #(I 0) = 1 := by
    have := hI_le 0 (by decide); rw [Nat.odd_iff] at hI0_odd; omega
  have hI1_one : #(I 1) = 1 := by
    have := hI_le 1 (by decide); rw [Nat.odd_iff] at hI1_odd; omega
  rcases card_eq_one.mp hI0_one with ⟨i₀, hi₀_eq⟩
  rcases card_eq_one.mp hI1_one with ⟨i₁, hi₁_eq⟩
  have hi₀_mem : i₀ ∈ I 0 := by rw [hi₀_eq]; exact mem_singleton_self i₀
  have hi₁_mem : i₁ ∈ I 1 := by rw [hi₁_eq]; exact mem_singleton_self i₁
  rcases (mem_filter.mp hi₀_mem).2 with ⟨hp₀, hpet₀⟩
  rcases (mem_filter.mp hi₁_mem).2 with ⟨hp₁, hpet₁⟩
  have hne_i : i₀ ≠ i₁ := fun h ↦ by rw [h, hp₁] at hp₀; exact absurd hp₀ (by decide)
  have hcard_two : #(cyclicArcFinset 6 4 i₀ ∩ cyclicArcFinset 6 4 i₁) = 2 := by
    rw [← hE_inter_card, inter_eq_of_mem_petalEdges hpair hpet₀ hpet₁ (hE_inj.ne hne_i), hP]
  have hunion_univ : cyclicArcFinset 6 4 i₀ ∪ cyclicArcFinset 6 4 i₁ = univ :=
    (six_arc_inter_eq_two_imp_union_univ hp₀ hp₁ hcard_two).2
  have hall_A : ∀ x : Fin 6, f x ∈ A := fun x ↦ by
    have hx : x ∈ cyclicArcFinset 6 4 i₀ ∪ cyclicArcFinset 6 4 i₁ := by
      rw [hunion_univ]; exact mem_univ x
    rcases mem_union.mp hx with hx₀ | hx₁
    · exact (subset_and_card_of_mem_petalEdges hPA hP h𝒬 hpet₀).1 (mem_image_of_mem f hx₀)
    · exact (subset_and_card_of_mem_petalEdges hPA hP h𝒬 hpet₁).1 (mem_image_of_mem f hx₁)
  have hall_pet : ∀ i : Fin 6, E i ∈ petalEdges P 𝒬 := fun i ↦ by
    have harc : cyclicArcFinset 6 4 i ∈ (tightCycle 4 6 (by decide)).edges :=
      (mem_tightCycle_edges_iff (by decide)).mpr ⟨i, rfl⟩
    rcases mem_oddBipartiteWithPetals_edges_iff.mp (isHom_iff.mp hfhom _ harc) with hodd | hpet
    · exfalso
      have hsub : E i ⊆ A := by
        intro v hv
        rcases mem_image.mp hv with ⟨x, _, rfl⟩
        exact hall_A x
      have hcard4 : #(E i ∩ A) = 4 := by
        rw [inter_eq_left.mpr hsub, card_image_of_injective _ hfinj,
          card_cyclicArcFinset (by decide)]
      have hOddCard := (mem_oddBipartite_edges_iff.mp hodd).2.2
      rw [hcard4] at hOddCard
      exact absurd hOddCard (by decide)
    · exact hpet
  have hadj : #(cyclicArcFinset 6 4 ⟨0, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨1, by decide⟩) = 2 := by
    rw [← hE_inter_card,
      inter_eq_of_mem_petalEdges hpair (hall_pet ⟨0, by decide⟩) (hall_pet ⟨1, by decide⟩)
        (hE_inj.ne (by decide)),
      hP]
  have hadj3 : #(cyclicArcFinset 6 4 ⟨0, by decide⟩ ∩ cyclicArcFinset 6 4 ⟨1, by decide⟩) = 3 :=
    card_inter_cyclicArcFinset_succ (by decide : 4 < 6) ⟨0, by decide⟩
  omega

/-- Adjoining any sunflower family `petalEdges P 𝒬` of $4$-subsets of `A` with core `P` of size `2`
and pairwise disjoint $2$-element petals in `A \ P` to `oddBipartite 2 A B` yields a
$C_{4k+2}^4$-free $4$-graph for every `k ≥ 1`. -/
theorem not_embeds_tightCycle_oddBipartiteWithPetals {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [DecidableEq V] {A B P : Finset V} {𝒬 : Finset (Finset V)}
    (hPA : P ⊆ A) (hP : #P = 2)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ⊆ A \ P ∧ #Q = 2)
    (hpair : (𝒬 : Set (Finset V)).PairwiseDisjoint id) :
    ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds
      (oddBipartiteWithPetals A B P 𝒬 hP
        (fun Q hQ ↦ ⟨disjoint_sdiff_self_right.mono_right (h𝒬 Q hQ).1, (h𝒬 Q hQ).2⟩)) := by
  by_cases hk2 : 2 ≤ k
  · let m : ℕ := 4 * k + 2
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let E : Fin m → Finset V := fun i ↦ (cyclicArcFinset m 4 i).image f
    have hE_inj : Function.Injective E := fun i₁ i₂ hEq ↦
      cyclicArcFinset_injective (by decide) (by dsimp [m]; omega) (image_eq_imp_eq hfinj hEq)
    have hE_inter_card : ∀ i₁ i₂ : Fin m,
        #(E i₁ ∩ E i₂) = #(cyclicArcFinset m 4 i₁ ∩ cyclicArcFinset m 4 i₂) := fun i₁ i₂ ↦ by
      dsimp only [E]
      rw [← image_inter _ _ hfinj, card_image_of_injective _ hfinj]
    let I : ℕ → Finset (Fin m) := fun s ↦
      univ.filter (fun i : Fin m ↦ i.1 % 2 = s ∧ E i ∈ petalEdges P 𝒬)
    have hI0_odd : Odd #(I 0) :=
      odd_card_petal_indices hk hPA hP h𝒬 hfinj hfhom (by decide)
    have hI1_odd : Odd #(I 1) :=
      odd_card_petal_indices hk hPA hP h𝒬 hfinj hfhom (by decide)
    have h0_ne : (I 0).Nonempty := card_pos.mp (by rw [Nat.odd_iff] at hI0_odd; omega)
    have h1_ne : (I 1).Nonempty := card_pos.mp (by rw [Nat.odd_iff] at hI1_odd; omega)
    rcases h0_ne with ⟨i₀, hi₀⟩
    rcases h1_ne with ⟨i₁, hi₁⟩
    rcases (mem_filter.mp hi₀).2 with ⟨hp₀, hpet₀⟩
    rcases (mem_filter.mp hi₁).2 with ⟨hp₁, hpet₁⟩
    have hne_i : i₀ ≠ i₁ := fun h ↦ by rw [h, hp₁] at hp₀; exact absurd hp₀ (by decide)
    have hcard_two : #(cyclicArcFinset m 4 i₀ ∩ cyclicArcFinset m 4 i₁) = 2 := by
      rw [← hE_inter_card, inter_eq_of_mem_petalEdges hpair hpet₀ hpet₁ (hE_inj.ne hne_i), hP]
    have hcases := card_inter_cyclicArcFinset_four_of_odd_dist (m := m)
      (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega : i₀.1 % 2 ≠ i₁.1 % 2)
    omega
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    exact not_embeds_tightCycle_six_oddBipartiteWithPetals hPA hP h𝒬 hpair

/-! ### 4. Exact superset construction and quantitative $\Omega(n)$ lower bounds -/

private lemma exists_tightCycle_free_superset_left {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [DecidableEq V] (A B : Finset V) :
    ∃ H : UniformHypergraph 4 V,
      (oddBipartite 2 A B).edges ⊆ H.edges ∧
      #H.edges = #(oddBipartite 2 A B).edges + (#A - 2) / 2 ∧
      ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds H := by
  by_cases hA2 : 2 ≤ #A
  · rcases exists_disjoint_petal_pairs A hA2 with ⟨P, 𝒬, hPA, hP, h𝒬_card, h𝒬, hpair⟩
    refine ⟨oddBipartiteWithPetals A B P 𝒬 hP
        (fun Q hQ ↦ ⟨disjoint_sdiff_self_right.mono_right (h𝒬 Q hQ).1, (h𝒬 Q hQ).2⟩),
      oddBipartite_edges_subset_oddBipartiteWithPetals _ _ _ _ _ _,
      by rw [card_edges_oddBipartiteWithPetals hPA hP h𝒬, h𝒬_card],
      not_embeds_tightCycle_oddBipartiteWithPetals hk hPA hP h𝒬 hpair⟩
  · have hzero : (#A - 2) / 2 = 0 := by omega
    refine ⟨oddBipartite 2 A B, Subset.rfl, by rw [hzero, add_zero],
      not_embeds_tightCycle_oddBipartite_of_not_dvd (by omega) (by omega) A B⟩

/-- For every `k ≥ 1` and every pair of disjoint vertex finsets `A, B : Finset V`, one can adjoin
`(max #A #B - 2) / 2` hyperedges to `oddBipartite 2 A B` without creating an embedded copy of
$C_{4k+2}^4$. -/
theorem exists_tightCycle_free_superset_oddBipartite {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [DecidableEq V] {A B : Finset V} (hdisj : Disjoint A B) :
    ∃ H : UniformHypergraph 4 V,
      (oddBipartite 2 A B).edges ⊆ H.edges ∧
      #H.edges = #(oddBipartite 2 A B).edges + (max #A #B - 2) / 2 ∧
      ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds H := by
  rcases le_total #B #A with hBA | hAB
  · rw [max_eq_left hBA]
    exact exists_tightCycle_free_superset_left hk A B
  · rw [max_eq_right hAB, oddBipartite_comm 2 hdisj]
    exact exists_tightCycle_free_superset_left hk B A

universe u in
/-- Quantitative $\Omega(n)$ extra-edge refinement on extremal odd-bipartite partitions: for every
`k ≥ 1`, there exist `c > 0` and `N₀ : ℕ` such that every vertex partition `A ⊔ B = univ` on at
least `N₀` vertices attaining `b4 (Fintype.card V)` extends to a $C_{4k+2}^4$-free $4$-graph with
at least `b4 (Fintype.card V) + c * Fintype.card V` hyperedges. -/
theorem exists_tightCycle_free_extra_edges {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V],
        N₀ ≤ Fintype.card V →
        ∀ {A B : Finset V}, Disjoint A B → A ∪ B = univ →
          #(oddBipartite 2 A B).edges = b4 (Fintype.card V) →
          ∃ H : UniformHypergraph 4 V,
            (oddBipartite 2 A B).edges ⊆ H.edges ∧
            ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds H ∧
            (b4 (Fintype.card V) : ℝ) + c * (Fintype.card V : ℝ) ≤ (#H.edges : ℝ) := by
  refine ⟨1 / 8, by norm_num, 12, fun {V} _ _ hn {A B} hdisj hunion hb4 ↦ ?_⟩
  rcases exists_tightCycle_free_superset_oddBipartite hk hdisj with ⟨H, hsub, hcard, hfree⟩
  refine ⟨H, hsub, hfree, ?_⟩
  have hsum : #A + #B = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hlin_nat : Fintype.card V ≤ 8 * ((max #A #B - 2) / 2) := by omega
  have hlin_real : (Fintype.card V : ℝ) ≤ 8 * (((max #A #B - 2) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hlin_nat
  rw [hcard, hb4, Nat.cast_add]
  linarith

/-- Quantitative Turán lower bound for full $4$-uniform tight cycles $C_{4k+2}^4$: for every
`k ≥ 1`, there exist `c > 0` and `N₀ : ℕ` such that
`b4 n + c * n ≤ singleTuranNumber (tightCycle 4 (4 * k + 2) _) n` for all `n ≥ N₀`. -/
theorem b4_add_linear_le_singleTuranNumber_tightCycle {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (b4 n : ℝ) + c * (n : ℝ) ≤
        (singleTuranNumber (tightCycle 4 (4 * k + 2) (by omega)) n : ℝ) := by
  rcases exists_tightCycle_free_extra_edges.{0} hk with ⟨c, hc, N₀, hV⟩
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  rcases exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n) with ⟨G, hG, hb4⟩
  rcases isCompleteOddBipartite_iff.mp hG with ⟨A, B, hdisj, hunion, rfl⟩
  rcases hV (V := Fin n) (by simpa using hn) hdisj hunion hb4 with ⟨H, _, hfree, hbound⟩
  rw [Fintype.card_fin] at hbound
  have hle : (#H.edges : ℝ) ≤
      (singleTuranNumber (tightCycle 4 (4 * k + 2) (by omega)) n : ℝ) :=
    Nat.cast_le.mpr (card_edges_le_singleTuranNumber hfree)
  exact hbound.trans hle

/-- Strict non-extremality of complete odd-bipartite $4$-graphs for full tight cycles $C_{4k+2}^4$:
for every `k ≥ 1` and `n ≥ 7`, `b4 n < singleTuranNumber (tightCycle 4 (4 * k + 2) _) n`. -/
theorem b4_lt_singleTuranNumber_tightCycle {k n : ℕ} (hk : 1 ≤ k) (hn : 7 ≤ n) :
    b4 n < singleTuranNumber (tightCycle 4 (4 * k + 2) (by omega)) n := by
  rcases exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n) with ⟨G, hG, hb4⟩
  rcases isCompleteOddBipartite_iff.mp hG with ⟨A, B, hdisj, hunion, rfl⟩
  rw [Fintype.card_fin] at hb4
  rcases exists_tightCycle_free_superset_oddBipartite hk hdisj with ⟨H, _, hcard, hfree⟩
  have hsum : #A + #B = n := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hpos : 1 ≤ (max #A #B - 2) / 2 := by omega
  have hlt : b4 n < #H.edges := by omega
  exact hlt.trans_le (card_edges_le_singleTuranNumber hfree)

end Papers.arxiv_2606_22828
