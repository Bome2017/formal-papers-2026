module

/- Source paper attribution (adapted work):
   Author: Chunqiu Fang (Chun-Qiu Fang).
   Title: "On the Exact Turán Number of $F^-_{4,3}$", arXiv:2609.29903 (v1, 2026-09-24),
   https://arxiv.org/abs/2609.29903v1.
   Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & Section 5 disclaimer of warranties:
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint; the
   original work is provided without warranties, and this adaptation does not imply author
   endorsement. -/

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

import Mathlib.GroupTheory.Perm.Basic

/-!
# Core-Outer Forbidden `3`-Graphs, Link-Slice Identities, and Four-Set Incidence

Concrete forbidden `3`-uniform hypergraphs and local link/slice counting identities for the exact
Turán problem of $F^-_{4,3}$ (`arXiv:2609.29903v1`):

1. **Core-outer `3`-uniform hypergraphs $F_{s,t}$**: `coreOuter3 s t` on `Fin s ⊕ Fin t`, meeting
   the core `Fin s` in `3` or `1` vertices, with edge count `s.choose 3 + s * t.choose 2`.
2. **Concrete `7`-vertex forbidden `3`-graphs on `Fin 7`**: `f43` ($F_{4,3}$), `f43Minus`
   ($F^-_{4,3} = F_{4,3} \setminus \{045\}$), symmetry of the deleted core-outer triple
   (`f43_erase_isIso_f43Minus`), `coreOuter3 3 3` inside `f43Minus`, `4`-set edge containment on
   `f43Minus`, and the Frankl–Huang–Rödl `3`-graphs `fhrGraph1`, `fhrGraph2`, and `fhrFamily`.
3. **Local slice, link, and core-weight identities**: `IsCompleteSet`, `sliceEdges`,
   `touchingCount`, `linkEdges`, and `coreWeight` with double-counting decompositions.
4. **Core-outer `f43Minus` embedding and four-set incidence**: `embeds_f43Minus_of_core_outer`, its
   contrapositive weight bounds, and complete `4`-set existence above density `3 / 4`.

## Main declarations

- `TauCeti.UniformHypergraph.coreOuter3`, `mem_coreOuter3_edges_iff`, `card_coreOuter3_edges`
- `TauCeti.UniformHypergraph.f43`, `card_f43_edges`, `coreOuter3_four_three_isIso_f43`, `f43Minus`,
  `card_f43Minus_edges`, `f43Minus_edges_nonempty`, `f43_erase_isIso_f43Minus`,
  `coreOuter3_three_three_embeds_f43Minus`, `exists_edge_subset_of_card_four_f43Minus`
- `TauCeti.UniformHypergraph.fhrGraph1`, `fhrGraph2`, `fhrFamily`, `card_fhrGraph1_edges`,
  `card_fhrGraph2_edges`, `isFree_fhrFamily_iff`, `fhrGraph1_embeds_f43Minus`,
  `fhrGraph2_embeds_f43Minus`, `not_embeds_f43Minus_of_isFree_fhrFamily`
- `TauCeti.UniformHypergraph.IsCompleteSet`, `card_induce_edges_eq_choose_iff_isCompleteSet`,
  `embeds_complete_iff_exists_isCompleteSet`, `not_embeds_complete_iff_forall_not_isCompleteSet`,
  `sliceEdges`, `touchingCount`, `linkEdges`, `coreWeight`
- `TauCeti.UniformHypergraph.embeds_f43Minus_of_core_outer`,
  `sum_coreWeight_le_ten_of_not_embeds_f43Minus`, `coreWeight_triple_le_ten_of_not_embeds_f43Minus`,
  `exists_complete_four_set_of_three_mul_choose_lt`, `exists_complete_four_set_of_gt_three_fourths`

## Source correspondence

All labels below refer to `arXiv:2609.29903v1` (`The_Exact_Turan_Number_of_F43.tex`):

- `\label{sec:introduction}`: `coreOuter3`, `card_coreOuter3_edges`, `f43`, `card_f43_edges`,
  `coreOuter3_four_three_isIso_f43`, `f43Minus`, `card_f43Minus_edges`, `f43Minus_edges_nonempty`,
  `f43_erase_isIso_f43Minus`, `coreOuter3_three_three_embeds_f43Minus`, `fhrGraph1`, `fhrGraph2`,
  `fhrFamily`, `card_fhrGraph1_edges`, `card_fhrGraph2_edges`, `isFree_fhrFamily_iff`,
  `fhrGraph1_embeds_f43Minus`, `fhrGraph2_embeds_f43Minus`,
  `not_embeds_f43Minus_of_isFree_fhrFamily`.
- `\label{sec:prelim}`: `exists_edge_subset_of_card_four_f43Minus`, `IsCompleteSet`,
  `card_induce_edges_eq_choose_iff_isCompleteSet`, `embeds_complete_iff_exists_isCompleteSet`,
  `not_embeds_complete_iff_forall_not_isCompleteSet`, `sliceEdges`,
  `sliceEdges_zero_eq_induce_compl`, `sliceEdges_three_eq_induce`,
  `card_sliceEdges_three_of_isCompleteSet`, `touchingCount`, `touchingCount_add_card_induce_compl`,
  `touchingCount_eq_sub`, `touchingCount_eq_sum_sliceEdges`, `linkEdges`,
  `sum_card_linkEdges_eq_card_sliceEdges_two`, `card_induce_insert_eq`, `coreWeight`,
  `sum_coreWeight_eq_card_filter`, `sum_coreWeight_compl_eq_card_sliceEdges_one`,
  `embeds_f43Minus_of_core_outer`, `sum_coreWeight_le_ten_of_not_embeds_f43Minus`,
  `coreWeight_triple_le_ten_of_not_embeds_f43Minus`.
- `\label{obs:four-set-incidence}`: `exists_complete_four_set_of_three_mul_choose_lt`,
  `exists_complete_four_set_of_gt_three_fourths`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Core-outer `3`-uniform hypergraphs $F_{s,t}$ -/

section CoreOuter3

/-- Core-outer `3`-graph $F_{s,t}$ on `Fin s ⊕ Fin t`, meeting `Fin s` in `3` or `1` vertices. -/
def coreOuter3 (s t : ℕ) : UniformHypergraph 3 (Fin s ⊕ Fin t) where
  edges := ((univ : Finset (Fin s ⊕ Fin t)).powersetCard 3).filter
    fun e ↦ #(e.filter (fun x ↦ Sum.isLeft x)) = 3 ∨ #(e.filter (fun x ↦ Sum.isLeft x)) = 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma coreOuter3_def (s t : ℕ) :
    coreOuter3 s t = ⟨((univ : Finset (Fin s ⊕ Fin t)).powersetCard 3).filter
      fun e ↦ #(e.filter (fun x ↦ Sum.isLeft x)) = 3 ∨ #(e.filter (fun x ↦ Sum.isLeft x)) = 1,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =] lemma mem_coreOuter3_edges_iff {s t : ℕ} {e : Finset (Fin s ⊕ Fin t)} :
    e ∈ (coreOuter3 s t).edges ↔ #e = 3 ∧ (#(e.filter (fun x ↦ Sum.isLeft x)) = 3 ∨
      #(e.filter (fun x ↦ Sum.isLeft x)) = 1) := by rw [coreOuter3_def]; simp [mem_powersetCard]

/-- The `3`-uniform hypergraph `coreOuter3 s t` has `s.choose 3 + s * t.choose 2` hyperedges. -/
theorem card_coreOuter3_edges (s t : ℕ) :
    #(coreOuter3 s t).edges = s.choose 3 + s * t.choose 2 := by
  let S₀ : Finset (Finset (Fin s ⊕ Fin t)) := (univ : Finset (Fin s ⊕ Fin t)).powersetCard 3
  let E₃ := S₀.filter fun e ↦ #(e.filter (fun x ↦ Sum.isLeft x)) = 3
  let E₁ := S₀.filter fun e ↦ #(e.filter (fun x ↦ Sum.isLeft x)) = 1
  have hunion : (coreOuter3 s t).edges = E₃ ∪ E₁ :=
    Finset.ext fun e ↦ by simp only [coreOuter3_def, E₃, E₁, S₀, mem_union, mem_filter]; tauto
  have hdisj : Disjoint E₃ E₁ := disjoint_filter.mpr fun _ _ h₃ h₁ ↦ by omega
  have hcard₃ : #E₃ = s.choose 3 := by
    let L : Finset (Fin s ⊕ Fin t) := (univ : Finset (Fin s)).map Function.Embedding.inl
    have hE₃ : E₃ = L.powersetCard 3 := Finset.ext fun e ↦ by
      simp only [E₃, S₀, L, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨fun ⟨he, h₃⟩ ↦ ⟨fun x hx ↦ ?_, he⟩, fun ⟨heL, he⟩ ↦ ⟨he, ?_⟩⟩
      · have hfeq : e.filter (fun z ↦ Sum.isLeft z) = e :=
          eq_of_subset_of_card_le (filter_subset _ e) (by omega)
        have hx' : x ∈ e.filter (fun z ↦ Sum.isLeft z) := by rwa [hfeq]
        have hxl : Sum.isLeft x = true := (mem_filter.mp hx').2
        cases x with | inl u => exact mem_map.mpr ⟨u, mem_univ u, rfl⟩ | inr _ => simp at hxl
      · rw [filter_true_of_mem fun x hx ↦ by rcases mem_map.mp (heL hx) with ⟨_, _, rfl⟩; rfl, he]
    rw [hE₃, card_powersetCard, card_map, card_univ, Fintype.card_fin]
  have hcard₁ : #E₁ = s * t.choose 2 := by
    let P₀ := (univ : Finset (Fin s)) ×ˢ ((univ : Finset (Fin t)).powersetCard 2)
    let ins : Fin s × Finset (Fin t) → Finset (Fin s ⊕ Fin t) :=
      fun p ↦ insert (Sum.inl p.1) (p.2.map Function.Embedding.inr)
    have hbij : #P₀ = #E₁ := card_bij (fun p _ ↦ ins p)
      (fun p hp ↦ by
        have hp₂ : #p.2 = 2 := (mem_powersetCard.mp (mem_product.mp hp).2).2
        have hcard : #(ins p) = 3 := by
          dsimp only [ins]; rw [card_insert_of_notMem (by simp), card_map, hp₂]
        have hfilt : (ins p).filter (fun x ↦ Sum.isLeft x) = {Sum.inl p.1} := Finset.ext fun z ↦ by
          simp only [ins, mem_filter, mem_insert, mem_map, Function.Embedding.inr_apply,
            mem_singleton]
          refine ⟨?_, fun hz ↦ ⟨Or.inl hz, by simp [hz]⟩⟩
          rintro ⟨rfl | ⟨_, _, rfl⟩, hzl⟩ <;> [rfl; simp at hzl]
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
          by rw [hfilt, card_singleton]⟩)
      (fun p₁ _ p₂ _ hEq ↦ by
        have hL := congrArg (Finset.filter (fun x ↦ Sum.isLeft x)) hEq
        have hu₁ : p₁.1 = p₂.1 := by
          have hmem : (Sum.inl p₁.1 : Fin s ⊕ Fin t) ∈ (ins p₂).filter (fun x ↦ Sum.isLeft x) := by
            rw [← hL]; exact mem_filter.mpr ⟨mem_insert_self _ _, rfl⟩
          rcases mem_insert.mp (mem_filter.mp hmem).1 with h | h <;>
            [exact Sum.inl.inj h; simp at h]
        refine Prod.ext hu₁ (Finset.ext fun v ↦ ?_)
        simpa [ins] using (show (Sum.inr v : Fin s ⊕ Fin t) ∈ ins p₁ ↔
          (Sum.inr v : Fin s ⊕ Fin t) ∈ ins p₂ by rw [hEq]))
      (fun e he ↦ by
        rcases mem_filter.mp he with ⟨heS, h₁⟩
        have hecard : #e = 3 := (mem_powersetCard.mp heS).2
        rcases card_eq_one.mp h₁ with ⟨x₀, hx₀⟩
        have hx₀mem : x₀ ∈ e ∧ Sum.isLeft x₀ = true :=
          mem_filter.mp (hx₀ ▸ mem_singleton_self x₀)
        cases x₀ with
        | inr _ => simp at hx₀mem
        | inl u =>
          let P : Finset (Fin t) := univ.filter fun v ↦ Sum.inr v ∈ e
          have hPmap : P.map Function.Embedding.inr =
              e.filter (fun x ↦ ¬ Sum.isLeft x = true) := Finset.ext fun z ↦ by
            simp only [P, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inr_apply]
            refine ⟨fun ⟨v, hv, hEq⟩ ↦ ⟨hEq ▸ hv, by simp [← hEq]⟩, fun ⟨hze, hzr⟩ ↦ ?_⟩
            cases z with | inl _ => simp at hzr | inr v => exact ⟨v, hze, rfl⟩
          have hPcard : #P = 2 := by
            have hadd := card_filter_add_card_filter_not (s := e) (p := fun x ↦ Sum.isLeft x = true)
            rw [hx₀, card_singleton, ← hPmap, card_map, hecard] at hadd; omega
          refine ⟨(u, P),
            mem_product.mpr ⟨mem_univ u, mem_powersetCard.mpr ⟨subset_univ P, hPcard⟩⟩, ?_⟩
          dsimp only [ins]; rw [hPmap, ← singleton_union, ← hx₀, filter_union_filter_not_eq])
    rw [← hbij, card_product, card_powersetCard, card_univ, Fintype.card_fin, card_univ,
      Fintype.card_fin]
  rw [hunion, card_union_of_disjoint hdisj, hcard₃, hcard₁]

end CoreOuter3

/-! ### Concrete `7`-vertex forbidden `3`-graphs on `Fin 7` -/

section ConcreteSevenVertex

/-- The `7`-vertex core-outer `3`-graph $F_{4,3}$ on `Fin 7` (core `{0,1,2,3}`, outer `{4,5,6}`). -/
def f43 : UniformHypergraph 3 (Fin 7) where
  edges := ((univ : Finset (Fin 7)).powersetCard 3).filter fun e ↦
    #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 3 ∨ #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 1
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

lemma f43_def :
    f43 = ⟨((univ : Finset (Fin 7)).powersetCard 3).filter fun e ↦
      #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 3 ∨ #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 1,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =] lemma mem_f43_edges_iff {e : Finset (Fin 7)} :
    e ∈ f43.edges ↔ #e = 3 ∧ (#(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 3 ∨
      #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 1) := by rw [f43_def]; simp [mem_powersetCard]

/-- The `3`-uniform hypergraph `f43` has `16` hyperedges. -/
@[simp] theorem card_f43_edges : #f43.edges = 16 := by decide

private lemma finSumFinEquiv_lt_four_iff (x : Fin 4 ⊕ Fin 3) :
    (finSumFinEquiv x).val < 4 ↔ Sum.isLeft x = true := by
  cases x with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.isLeft_inl, iff_true]; exact i.isLt
  | inr j =>
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.isLeft_inr, Bool.false_eq_true,
      iff_false]; omega

/-- The canonical bijection `finSumFinEquiv` induces `(coreOuter3 4 3).IsIso f43`. -/
theorem coreOuter3_four_three_isIso_f43 : (coreOuter3 4 3).IsIso f43 := by
  refine isIso_iff.mpr ⟨⟨finSumFinEquiv, fun e he ↦ ?_⟩⟩
  have hfilt : #(Finset.filter (fun i : Fin 7 ↦ i.val < 4) (e.map finSumFinEquiv.toEmbedding)) =
      #(e.filter (fun x ↦ Sum.isLeft x)) := by
    rw [filter_map, card_map]; congr 1; ext x
    simp only [mem_filter, Function.comp_apply, Equiv.coe_toEmbedding, and_congr_right_iff]
    exact fun _ ↦ finSumFinEquiv_lt_four_iff x
  simp [he, hfilt]

/-- The forbidden `3`-graph $F^-_{4,3}$ on `Fin 7`, deleting `{0, 4, 5}` from `f43`. -/
def f43Minus : UniformHypergraph 3 (Fin 7) where
  edges := f43.edges.erase {0, 4, 5}
  edge_card e he := f43.edge_card e (mem_of_mem_erase he)

lemma f43Minus_def :
    f43Minus = ⟨f43.edges.erase {0, 4, 5}, fun e he ↦ f43.edge_card e (mem_of_mem_erase he)⟩ := by
  rfl

@[simp, grind =] lemma mem_f43Minus_edges_iff {e : Finset (Fin 7)} :
    e ∈ f43Minus.edges ↔ e ≠ {0, 4, 5} ∧ e ∈ f43.edges := by rw [f43Minus_def, mem_erase]

/-- The `3`-uniform hypergraph `f43Minus` has `15` hyperedges. -/
@[simp] theorem card_f43Minus_edges : #f43Minus.edges = 15 := by decide

/-- The edge set of `f43Minus` is nonempty. -/
theorem f43Minus_edges_nonempty : f43Minus.edges.Nonempty := by
  rw [← card_pos, card_f43Minus_edges]; omega

private lemma swap_lt_four_iff {a b : Fin 7} (hab : a.val < 4 ↔ b.val < 4) (i : Fin 7) :
    (Equiv.swap a b i).val < 4 ↔ i.val < 4 := by
  by_cases hia : i = a; · rw [hia, Equiv.swap_apply_left]; exact hab.symm
  by_cases hib : i = b
  · rw [hib, Equiv.swap_apply_right]; exact hab
  · rw [Equiv.swap_apply_of_ne_of_ne hia hib]

private lemma map_mem_f43_iff_of_lt_four {σ : Equiv.Perm (Fin 7)}
    (hσ : ∀ i : Fin 7, (σ i).val < 4 ↔ i.val < 4) {e : Finset (Fin 7)} :
    e.map σ.toEmbedding ∈ f43.edges ↔ e ∈ f43.edges := by
  have hfilt : #(Finset.filter (fun i : Fin 7 ↦ i.val < 4) (e.map σ.toEmbedding)) =
      #(e.filter (fun i : Fin 7 ↦ i.val < 4)) := by
    rw [filter_map, card_map]; congr 1; ext i
    simp only [mem_filter, Function.comp_apply, Equiv.coe_toEmbedding, and_congr_right_iff]
    exact fun _ ↦ hσ i
  simp [hfilt]

/-- Deleting any hyperedge `{u, x, y}` with one core vertex `u` (`u.val < 4`) and two distinct
outer vertices `x, y` (`4 ≤ x.val`, `4 ≤ y.val`, `x ≠ y`) from `f43` yields a `3`-uniform
hypergraph isomorphic to `f43Minus`. -/
theorem f43_erase_isIso_f43Minus {u x y : Fin 7} (hu : u.val < 4) (hx : 4 ≤ x.val)
    (hy : 4 ≤ y.val) (hxy : x ≠ y) :
    (⟨f43.edges.erase {u, x, y}, fun e he ↦ f43.edge_card e (mem_of_mem_erase he)⟩ :
      UniformHypergraph 3 (Fin 7)).IsIso f43Minus := by
  let σ₁ : Equiv.Perm (Fin 7) := Equiv.swap u 0
  let τ₁ : Equiv.Perm (Fin 7) := Equiv.swap x 4
  let τ₂ : Equiv.Perm (Fin 7) := Equiv.swap (τ₁ y) 5
  let σ : Equiv.Perm (Fin 7) := (σ₁.trans τ₁).trans τ₂
  have hτ₁y_ge : 4 ≤ (τ₁ y).val := by
    dsimp only [τ₁]
    by_cases hyx : y = x; · exact absurd hyx.symm hxy
    by_cases hy4 : y = 4
    · rw [hy4, Equiv.swap_apply_right]; exact hx
    · rw [Equiv.swap_apply_of_ne_of_ne hyx hy4]; exact hy
  have hτ₁y_ne4 : τ₁ y ≠ 4 := fun hEq ↦
    hxy (τ₁.injective (hEq.trans (Equiv.swap_apply_left x 4).symm)).symm
  have h0_ne_τ₁y : (0 : Fin 7) ≠ τ₁ y := fun h0 ↦ by
    have hv := congrArg Fin.val h0; simp only [Fin.val_zero] at hv; omega
  have hσcore : ∀ i : Fin 7, (σ i).val < 4 ↔ i.val < 4 := fun i ↦ by
    dsimp only [σ, Equiv.trans_apply]
    refine (swap_lt_four_iff (by omega) _).trans
      ((swap_lt_four_iff (by omega) _).trans (swap_lt_four_iff ⟨fun _ ↦ by decide, fun _ ↦ hu⟩ i))
  have hσu : σ u = 0 := by
    dsimp only [σ, σ₁, τ₂, Equiv.trans_apply]
    rw [Equiv.swap_apply_left,
      show τ₁ 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by omega : (0 : Fin 7) ≠ x) (by decide),
      Equiv.swap_apply_of_ne_of_ne h0_ne_τ₁y (by decide)]
  have hσx : σ x = 4 := by
    dsimp only [σ, σ₁, τ₁, τ₂, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega : x ≠ u) (by omega : x ≠ 0), Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hτ₁y_ne4.symm (by decide)]
  have hσy : σ y = 5 := by
    dsimp only [σ, σ₁, τ₂, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by omega : y ≠ u) (by omega : y ≠ 0), Equiv.swap_apply_left]
  have hmap_triple : ({u, x, y} : Finset (Fin 7)).map σ.toEmbedding = {0, 4, 5} := by
    simp [hσu, hσx, hσy]
  refine isIso_iff.mpr ⟨⟨σ, fun e _ ↦ ?_⟩⟩
  rw [mem_erase, mem_f43Minus_edges_iff, map_mem_f43_iff_of_lt_four hσcore, ← hmap_triple]
  exact and_congr_left' (Finset.map_injective σ.toEmbedding).ne_iff.symm

/-- The `6`-vertex core-outer `3`-graph `coreOuter3 3 3` embeds into `f43Minus` on the vertex set
`{1, 2, 3, 4, 5, 6}`. -/
theorem coreOuter3_three_three_embeds_f43Minus : (coreOuter3 3 3).Embeds f43Minus := by
  let f : Fin 3 ⊕ Fin 3 → Fin 7 := fun
    | Sum.inl i => ⟨i.val + 1, by omega⟩ | Sum.inr j => ⟨j.val + 4, by omega⟩
  have hfinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq <;> simp only [f, Fin.mk.injEq] at hEq
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rcases mem_coreOuter3_edges_iff.mp he with ⟨hecard, hcore⟩
  have hnot0 : (0 : Fin 7) ∉ e.image f := fun h0 ↦ by
    rcases mem_image.mp h0 with ⟨i | j, _, hEq⟩ <;>
      simp only [f, Fin.ext_iff, Fin.val_zero] at hEq <;> omega
  have hfilt : #((e.image f).filter (fun i : Fin 7 ↦ i.val < 4)) =
      #(e.filter (fun x ↦ Sum.isLeft x)) := by
    rw [filter_image, card_image_of_injective _ hfinj]; congr 1; ext z
    cases z with | inl i => simp [f]; omega | inr j => simp [f]
  exact mem_f43Minus_edges_iff.mpr ⟨fun hEq ↦ hnot0 (hEq ▸ by simp),
    mem_f43_edges_iff.mpr ⟨by rw [card_image_of_injective _ hfinj, hecard], hfilt ▸ hcore⟩⟩

/-- Every `4`-element vertex subset of `Fin 7` contains at least one hyperedge of `f43Minus`. -/
theorem exists_edge_subset_of_card_four_f43Minus {W : Finset (Fin 7)} (hW : #W = 4) :
    ∃ e ∈ f43Minus.edges, e ⊆ W := by
  let W₁ := W.filter fun i : Fin 7 ↦ i.val < 4
  let W₂ := W.filter fun i : Fin 7 ↦ ¬ i.val < 4
  have hadd : #W₁ + #W₂ = 4 := (card_filter_add_card_filter_not _).trans hW
  have hW₂_sub : W₂ ⊆ ({4, 5, 6} : Finset (Fin 7)) := fun i hi ↦ by
    have hi' := Nat.le_of_not_lt (mem_filter.mp hi).2; have hlt := i.isLt
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    change i.val = 4 ∨ i.val = 5 ∨ i.val = 6; omega
  have hW₂_le : #W₂ ≤ 3 := (card_le_card hW₂_sub).trans_eq (by decide)
  by_cases h3 : 3 ≤ #W₁
  · rcases exists_subset_card_eq h3 with ⟨e, heW₁, hecard⟩
    have hfilt : e.filter (fun i : Fin 7 ↦ i.val < 4) = e :=
      filter_true_of_mem fun i hi ↦ (mem_filter.mp (heW₁ hi)).2
    have hnot4 : (4 : Fin 7) ∉ e := fun h4 ↦ by
      have hlt := (mem_filter.mp (heW₁ h4)).2; simp at hlt
    exact ⟨e, mem_f43Minus_edges_iff.mpr ⟨fun hEq ↦ hnot4 (hEq ▸ by simp),
      mem_f43_edges_iff.mpr ⟨hecard, Or.inl (by rw [hfilt, hecard])⟩⟩,
      heW₁.trans (filter_subset _ W)⟩
  · by_cases h2 : #W₁ = 2
    · have herase : 0 < #(W₁.erase 0) := by
        by_cases h0 : (0 : Fin 7) ∈ W₁ <;>
          [rw [card_erase_of_mem h0, h2]; rw [erase_eq_of_notMem h0, h2]] <;> omega
      rcases card_pos.mp herase with ⟨u, hu⟩
      have huW₁ : u ∈ W₁ := mem_of_mem_erase hu
      have hult : u.val < 4 := (mem_filter.mp huW₁).2
      let e : Finset (Fin 7) := insert u W₂
      have hecard : #e = 3 := by
        rw [card_insert_of_notMem fun (hmem : u ∈ W₂) ↦ (mem_filter.mp hmem).2 hult]; omega
      have hnot0 : (0 : Fin 7) ∉ e := fun h0 ↦
        (mem_insert.mp h0).elim (fun h ↦ ne_of_mem_erase hu h.symm)
          (fun h ↦ (mem_filter.mp h).2 (by decide))
      have hfilt : e.filter (fun i : Fin 7 ↦ i.val < 4) = {u} := by
        ext i; simp only [e, mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hilt⟩ ↦ h.resolve_right fun hi₂ ↦ (mem_filter.mp hi₂).2 hilt,
          fun hi ↦ ⟨Or.inl hi, hi ▸ hult⟩⟩
      exact ⟨e, mem_f43Minus_edges_iff.mpr ⟨fun hEq ↦ hnot0 (hEq ▸ by simp),
        mem_f43_edges_iff.mpr ⟨hecard, Or.inr (by rw [hfilt, card_singleton])⟩⟩,
        insert_subset ((filter_subset _ W) huW₁) (filter_subset _ W)⟩
    · have hW₂_card : #W₂ = 3 := by omega
      have hW₂_eq : W₂ = {4, 5, 6} :=
        eq_of_subset_of_card_le hW₂_sub (by rw [hW₂_card]; decide)
      have hW₂W : ({4, 5, 6} : Finset (Fin 7)) ⊆ W := hW₂_eq ▸ filter_subset _ W
      rcases card_eq_one.mp (show #W₁ = 1 by omega) with ⟨u, hu_eq⟩
      have huW₁ : u ∈ W₁ := hu_eq ▸ mem_singleton_self u
      have hult : u.val < 4 := (mem_filter.mp huW₁).2
      let e : Finset (Fin 7) := {u, 4, 6}
      have hecard : #e = 3 := by
        rw [card_insert_of_notMem (by simp; omega), card_pair (by decide)]
      have hnot5 : (5 : Fin 7) ∉ e := by
        simp only [e, mem_insert, mem_singleton]
        rintro (rfl | h | h) <;> [simp at hult; exact absurd h (by decide);
          exact absurd h (by decide)]
      have hfilt : e.filter (fun i : Fin 7 ↦ i.val < 4) = {u} := by
        ext i; simp only [e, mem_filter, mem_insert, mem_singleton]
        refine ⟨?_, fun hi ↦ ⟨Or.inl hi, hi ▸ hult⟩⟩
        rintro ⟨rfl | rfl | rfl, hilt⟩ <;> [rfl; simp at hilt; simp at hilt]
      have heW : e ⊆ W := fun i hi ↦ by
        rcases (by simpa [e] using hi : i = u ∨ i = 4 ∨ i = 6) with rfl | rfl | rfl
        · exact (filter_subset _ W) huW₁
        · exact hW₂W (by simp)
        · exact hW₂W (by simp)
      exact ⟨e, mem_f43Minus_edges_iff.mpr ⟨fun hEq ↦ hnot5 (hEq ▸ by simp),
        mem_f43_edges_iff.mpr ⟨hecard, Or.inr (by rw [hfilt, card_singleton])⟩⟩, heW⟩

/-- The first `13`-edge Frankl–Huang–Rödl `3`-uniform hypergraph on `Fin 7`, obtained from `f43`
by deleting `{0, 4, 5}`, `{1, 4, 6}`, and `{2, 5, 6}`. -/
def fhrGraph1 : UniformHypergraph 3 (Fin 7) where
  edges := ((f43.edges.erase {0, 4, 5}).erase {1, 4, 6}).erase {2, 5, 6}
  edge_card e he := f43.edge_card e (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he)))

lemma fhrGraph1_def :
    fhrGraph1 = ⟨((f43.edges.erase {0, 4, 5}).erase {1, 4, 6}).erase {2, 5, 6},
      fun e he ↦ f43.edge_card e (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he)))⟩ := by
  rfl

@[simp, grind =] lemma mem_fhrGraph1_edges_iff {e : Finset (Fin 7)} :
    e ∈ fhrGraph1.edges ↔ e ≠ {2, 5, 6} ∧ e ≠ {1, 4, 6} ∧ e ≠ {0, 4, 5} ∧ e ∈ f43.edges := by
  rw [fhrGraph1_def]; simp

/-- The `3`-uniform hypergraph `fhrGraph1` has `13` hyperedges. -/
@[simp] theorem card_fhrGraph1_edges : #fhrGraph1.edges = 13 := by decide

/-- The second `13`-edge Frankl–Huang–Rödl `3`-uniform hypergraph on `Fin 7`, obtained from `f43`
by deleting `{0, 4, 5}`, `{0, 4, 6}`, and `{2, 5, 6}`. -/
def fhrGraph2 : UniformHypergraph 3 (Fin 7) where
  edges := ((f43.edges.erase {0, 4, 5}).erase {0, 4, 6}).erase {2, 5, 6}
  edge_card e he := f43.edge_card e (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he)))

lemma fhrGraph2_def :
    fhrGraph2 = ⟨((f43.edges.erase {0, 4, 5}).erase {0, 4, 6}).erase {2, 5, 6},
      fun e he ↦ f43.edge_card e (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he)))⟩ := by
  rfl

@[simp, grind =] lemma mem_fhrGraph2_edges_iff {e : Finset (Fin 7)} :
    e ∈ fhrGraph2.edges ↔ e ≠ {2, 5, 6} ∧ e ≠ {0, 4, 6} ∧ e ≠ {0, 4, 5} ∧ e ∈ f43.edges := by
  rw [fhrGraph2_def]; simp

/-- The `3`-uniform hypergraph `fhrGraph2` has `13` hyperedges. -/
@[simp] theorem card_fhrGraph2_edges : #fhrGraph2.edges = 13 := by decide

/-- The two-element Frankl–Huang–Rödl forbidden family `{⟨7, fhrGraph1⟩, ⟨7, fhrGraph2⟩}`. -/
def fhrFamily : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)) := {⟨7, fhrGraph1⟩, ⟨7, fhrGraph2⟩}

lemma fhrFamily_def :
    fhrFamily = ({⟨7, fhrGraph1⟩, ⟨7, fhrGraph2⟩} :
      Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) := by rfl

/-- A `3`-uniform hypergraph `H` is `fhrFamily`-free if and only if neither `fhrGraph1` nor
`fhrGraph2` embeds into `H`. -/
@[grind =] lemma isFree_fhrFamily_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    H.IsFree fhrFamily ↔ ¬ fhrGraph1.Embeds H ∧ ¬ fhrGraph2.Embeds H := by
  rw [isFree_iff, fhrFamily_def]; simp

/-- `fhrGraph1` embeds into `f43Minus` as a spanning subhypergraph. -/
theorem fhrGraph1_embeds_f43Minus : fhrGraph1.Embeds f43Minus :=
  embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
    fhrGraph1.isHom_id.mono_right fun _ he ↦ (erase_subset _ _).trans (erase_subset _ _) he⟩⟩

/-- `fhrGraph2` embeds into `f43Minus` as a spanning subhypergraph. -/
theorem fhrGraph2_embeds_f43Minus : fhrGraph2.Embeds f43Minus :=
  embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
    fhrGraph2.isHom_id.mono_right fun _ he ↦ (erase_subset _ _).trans (erase_subset _ _) he⟩⟩

/-- Every `fhrFamily`-free `3`-uniform hypergraph is also `f43Minus`-free. -/
theorem not_embeds_f43Minus_of_isFree_fhrFamily {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : H.IsFree fhrFamily) : ¬ f43Minus.Embeds H := by
  intro hemb
  rcases embeds_iff.mp fhrGraph1_embeds_f43Minus with ⟨f, hf⟩
  rcases embeds_iff.mp hemb with ⟨g, hg⟩
  exact (isFree_fhrFamily_iff.mp hH).1 (hg.comp hf).embeds

end ConcreteSevenVertex

/-! ### Complete vertex subsets, slices, touching counts, links, and core weights -/

section LocalCounting

variable {V : Type*}

/-- A finite vertex subset `S ⊆ V` is complete in `H` if `S.powersetCard 3 ⊆ H.edges`. -/
def IsCompleteSet (H : UniformHypergraph 3 V) (S : Finset V) : Prop := S.powersetCard 3 ⊆ H.edges

lemma isCompleteSet_def (H : UniformHypergraph 3 V) (S : Finset V) :
    H.IsCompleteSet S = (S.powersetCard 3 ⊆ H.edges) := by rfl

@[simp, grind =] lemma isCompleteSet_iff {H : UniformHypergraph 3 V} {S : Finset V} :
    H.IsCompleteSet S ↔ S.powersetCard 3 ⊆ H.edges := Iff.rfl

/-- Every `3`-element subset of a complete set `S` is a hyperedge of `H`. -/
lemma IsCompleteSet.mem_edges {H : UniformHypergraph 3 V} {S e : Finset V}
    (hS : H.IsCompleteSet S) (heS : e ⊆ S) (he : #e = 3) : e ∈ H.edges :=
  hS (mem_powersetCard.mpr ⟨heS, he⟩)

/-- Any subset of a complete vertex set in `H` is complete in `H`. -/
lemma IsCompleteSet.mono {H : UniformHypergraph 3 V} {S T : Finset V}
    (hT : H.IsCompleteSet T) (hST : S ⊆ T) : H.IsCompleteSet S := (powersetCard_mono hST).trans hT

end LocalCounting

section LocalCountingDecidable

variable {V : Type*} [DecidableEq V]

/-- `#(H.induce S).edges = (#S).choose 3` if and only if `H.IsCompleteSet S`. -/
theorem card_induce_edges_eq_choose_iff_isCompleteSet {H : UniformHypergraph 3 V} {S : Finset V} :
    #(H.induce S).edges = (#S).choose 3 ↔ H.IsCompleteSet S := by
  have hsub : (H.induce S).edges ⊆ S.powersetCard 3 := by
    rw [edges_induce]; exact H.filter_edges_subset_powersetCard S
  rw [← card_powersetCard 3 S, isCompleteSet_iff]
  refine ⟨fun hcard e he ↦ ?_, fun hcomp ↦ le_antisymm (card_le_card hsub) (card_le_card
    fun e he ↦ mem_induce_edges_iff.mpr ⟨hcomp he, (mem_powersetCard.mp he).1⟩)⟩
  exact (mem_induce_edges_iff.mp (eq_of_subset_of_card_le hsub (le_of_eq hcard.symm) ▸ he)).1

/-- `(complete 3 (Fin k)).Embeds H` iff `H` has a complete vertex subset of cardinality `k`. -/
theorem embeds_complete_iff_exists_isCompleteSet {H : UniformHypergraph 3 V} {k : ℕ} :
    (complete 3 (Fin k)).Embeds H ↔ ∃ S : Finset V, #S = k ∧ H.IsCompleteSet S := by
  refine ⟨fun hemb ↦ ?_, fun ⟨S, hScard, hScomp⟩ ↦ ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨(univ : Finset (Fin k)).image f,
      by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin],
      isCompleteSet_iff.mpr fun e' he' ↦ ?_⟩
    rcases mem_powersetCard.mp he' with ⟨he'sub, he'card⟩
    let e : Finset (Fin k) := univ.filter fun i ↦ f i ∈ e'
    have himg : e.image f = e' := Finset.ext fun v ↦ by
      simp only [e, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hv ↦ ?_⟩
      rcases mem_image.mp (he'sub hv) with ⟨i, _, rfl⟩; exact ⟨i, hv, rfl⟩
    rw [← himg]; exact (isHom_iff.mp hfhom) e
      (mem_edges_complete.mpr (by rw [← card_image_of_injective _ hfinj, himg, he'card]))
  · let φ : Fin k ≃ ↥S := (S.equivFin.trans (finCongr hScard)).symm
    let f : Fin k → V := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    exact hScomp.mem_edges (fun v hv ↦ by rcases mem_image.mp hv with ⟨i, _, rfl⟩; exact (φ i).2)
      (by rw [card_image_of_injective _ hfinj, mem_edges_complete.mp he])

/-- `¬ (complete 3 (Fin k)).Embeds H` iff no `k`-element vertex subset is complete in `H`. -/
theorem not_embeds_complete_iff_forall_not_isCompleteSet {H : UniformHypergraph 3 V} {k : ℕ} :
    ¬ (complete 3 (Fin k)).Embeds H ↔ ∀ S : Finset V, #S = k → ¬ H.IsCompleteSet S := by
  rw [embeds_complete_iff_exists_isCompleteSet]; push Not; rfl

/-- The `j`-slice `H.sliceEdges S j`: the hyperedges of `H` meeting `S` in `j` vertices. -/
def sliceEdges (H : UniformHypergraph 3 V) (S : Finset V) (j : ℕ) : Finset (Finset V) :=
  H.edges.filter fun e ↦ #(e ∩ S) = j

lemma sliceEdges_def (H : UniformHypergraph 3 V) (S : Finset V) (j : ℕ) :
    H.sliceEdges S j = H.edges.filter (fun e ↦ #(e ∩ S) = j) := by rfl

@[simp, grind =] lemma mem_sliceEdges_iff {H : UniformHypergraph 3 V} {S : Finset V} {j : ℕ}
    {e : Finset V} : e ∈ H.sliceEdges S j ↔ e ∈ H.edges ∧ #(e ∩ S) = j := by
  rw [sliceEdges_def, mem_filter]

/-- The `0`-slice `H.sliceEdges S 0` coincides with the hyperedges of `H.induce (univ \ S)`. -/
theorem sliceEdges_zero_eq_induce_compl [Fintype V] (H : UniformHypergraph 3 V) (S : Finset V) :
    H.sliceEdges S 0 = (H.induce (univ \ S)).edges := by
  ext e; simp only [mem_sliceEdges_iff, mem_induce_edges_iff, card_eq_zero,
    ← disjoint_iff_inter_eq_empty]
  exact ⟨fun ⟨he, hdisj⟩ ↦ ⟨he, subset_sdiff.mpr ⟨subset_univ e, hdisj⟩⟩,
    fun ⟨he, hsub⟩ ↦ ⟨he, (subset_sdiff.mp hsub).2⟩⟩

/-- The `3`-slice `H.sliceEdges S 3` coincides with the hyperedges of `H.induce S`. -/
theorem sliceEdges_three_eq_induce (H : UniformHypergraph 3 V) (S : Finset V) :
    H.sliceEdges S 3 = (H.induce S).edges := by
  ext e; simp only [mem_sliceEdges_iff, mem_induce_edges_iff]
  refine ⟨fun ⟨he, hcard⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hsub⟩ ↦ ⟨he, by
    rw [inter_eq_left.mpr hsub, H.edge_card e he]⟩⟩
  have hEq : e ∩ S = e :=
    eq_of_subset_of_card_le inter_subset_left (by rw [H.edge_card e he, hcard])
  rw [← hEq]; exact inter_subset_right

/-- If `S` is complete in `H`, then `#(H.sliceEdges S 3) = (#S).choose 3`. -/
theorem card_sliceEdges_three_of_isCompleteSet {H : UniformHypergraph 3 V} {S : Finset V}
    (hS : H.IsCompleteSet S) : #(H.sliceEdges S 3) = (#S).choose 3 := by
  rw [H.sliceEdges_three_eq_induce S, card_induce_edges_eq_choose_iff_isCompleteSet.mpr hS]

/-- The touching-edge count `H.touchingCount S`: the number of hyperedges of `H` meeting `S`. -/
def touchingCount (H : UniformHypergraph 3 V) (S : Finset V) : ℕ :=
  #(H.edges.filter fun e ↦ (e ∩ S).Nonempty)

lemma touchingCount_def (H : UniformHypergraph 3 V) (S : Finset V) :
    H.touchingCount S = #(H.edges.filter fun e ↦ (e ∩ S).Nonempty) := by rfl

/-- Partitioning `H.edges` into hyperedges meeting `S` and hyperedges contained in `univ \ S`. -/
theorem touchingCount_add_card_induce_compl [Fintype V] (H : UniformHypergraph 3 V)
    (S : Finset V) : H.touchingCount S + #(H.induce (univ \ S)).edges = #H.edges := by
  rw [touchingCount_def, ← H.sliceEdges_zero_eq_induce_compl S, sliceEdges_def]
  have hnot : H.edges.filter (fun e ↦ #(e ∩ S) = 0) =
      H.edges.filter (fun e ↦ ¬ (e ∩ S).Nonempty) := by
    congr 1; ext e; rw [card_eq_zero, not_nonempty_iff_eq_empty]
  rw [hnot, card_filter_add_card_filter_not]

/-- Expressing `H.touchingCount S` as `#H.edges - #(H.induce (univ \ S)).edges`. -/
theorem touchingCount_eq_sub [Fintype V] (H : UniformHypergraph 3 V) (S : Finset V) :
    H.touchingCount S = #H.edges - #(H.induce (univ \ S)).edges := by
  have hadd := H.touchingCount_add_card_induce_compl S; omega

/-- Decomposing `H.touchingCount S` into the `1`-, `2`-, and `3`-element intersection slices. -/
theorem touchingCount_eq_sum_sliceEdges (H : UniformHypergraph 3 V) (S : Finset V) :
    H.touchingCount S = #(H.sliceEdges S 1) + #(H.sliceEdges S 2) + #(H.sliceEdges S 3) := by
  have hunion : H.edges.filter (fun e ↦ (e ∩ S).Nonempty) =
      (H.sliceEdges S 1 ∪ H.sliceEdges S 2) ∪ H.sliceEdges S 3 := by
    ext e; simp only [mem_filter, mem_union, mem_sliceEdges_iff, ← card_pos]
    refine ⟨fun ⟨he, hpos⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hle : #(e ∩ S) ≤ 3 := (card_le_card inter_subset_left).trans_eq (H.edge_card e he)
      rcases (show #(e ∩ S) = 1 ∨ #(e ∩ S) = 2 ∨ #(e ∩ S) = 3 by omega) with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · exact Or.inl (Or.inr ⟨he, h2⟩)
      · exact Or.inr ⟨he, h3⟩
    · rcases h with (⟨he, h1⟩ | ⟨he, h2⟩) | ⟨he, h3⟩ <;> exact ⟨he, by omega⟩
  have hdisj₁₂ : Disjoint (H.sliceEdges S 1) (H.sliceEdges S 2) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ by
      have hc₁ := (mem_sliceEdges_iff.mp h₁).2; have hc₂ := (mem_sliceEdges_iff.mp h₂).2; omega
  have hdisj₁₂₃ : Disjoint (H.sliceEdges S 1 ∪ H.sliceEdges S 2) (H.sliceEdges S 3) :=
    disjoint_left.mpr fun _ h₁₂ h₃ ↦ by
      have hc₃ := (mem_sliceEdges_iff.mp h₃).2
      rcases mem_union.mp h₁₂ with h₁ | h₂ <;>
        [have hc₁ := (mem_sliceEdges_iff.mp h₁).2; have hc₂ := (mem_sliceEdges_iff.mp h₂).2] <;>
        omega
  rw [touchingCount_def, hunion, card_union_of_disjoint hdisj₁₂₃, card_union_of_disjoint hdisj₁₂]

/-- The restricted link `2`-set family `H.linkEdges v X`: all `2`-element subsets `P ⊆ X` such
that `insert v P ∈ H.edges`. -/
def linkEdges (H : UniformHypergraph 3 V) (v : V) (X : Finset V) : Finset (Finset V) :=
  (X.powersetCard 2).filter fun P ↦ insert v P ∈ H.edges

lemma linkEdges_def (H : UniformHypergraph 3 V) (v : V) (X : Finset V) :
    H.linkEdges v X = (X.powersetCard 2).filter (fun P ↦ insert v P ∈ H.edges) := by rfl

@[simp, grind =] lemma mem_linkEdges_iff {H : UniformHypergraph 3 V} {v : V} {X P : Finset V} :
    P ∈ H.linkEdges v X ↔ P ⊆ X ∧ #P = 2 ∧ insert v P ∈ H.edges := by
  rw [linkEdges_def, mem_filter, mem_powersetCard, and_assoc]

/-- Every member of `H.linkEdges v X` is a `2`-element subset of `X`. -/
lemma linkEdges_subset_powersetCard_two (H : UniformHypergraph 3 V) (v : V) (X : Finset V) :
    H.linkEdges v X ⊆ X.powersetCard 2 := filter_subset _ _

/-- The restricted link `H.linkEdges v X` contains at most `(#X).choose 2` pairs. -/
theorem card_linkEdges_le_choose_two (H : UniformHypergraph 3 V) (v : V) (X : Finset V) :
    #(H.linkEdges v X) ≤ (#X).choose 2 :=
  (card_le_card (H.linkEdges_subset_powersetCard_two v X)).trans_eq (card_powersetCard 2 X)

/-- Summing `#(H.linkEdges v S)` over all vertices `v ∈ univ \ S` counts `H.sliceEdges S 2`. -/
theorem sum_card_linkEdges_eq_card_sliceEdges_two [Fintype V] (H : UniformHypergraph 3 V)
    (S : Finset V) : ∑ v ∈ univ \ S, #(H.linkEdges v S) = #(H.sliceEdges S 2) := by
  rw [← card_sigma]; refine card_bij (fun p _ ↦ insert p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rcases mem_sigma.mp hp with ⟨hv, hP⟩
    rcases mem_linkEdges_iff.mp hP with ⟨hPS, hPcard, he⟩
    exact mem_sliceEdges_iff.mpr ⟨he, by
      rw [insert_inter_of_notMem (mem_sdiff.mp hv).2, inter_eq_left.mpr hPS, hPcard]⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_sigma.mp hp₁ with ⟨hv₁, hP₁⟩; rcases mem_sigma.mp hp₂ with ⟨hv₂, hP₂⟩
    have hPeq : p₁.2 = p₂.2 := by
      have hS := congrArg (· ∩ S) hEq
      rwa [insert_inter_of_notMem (mem_sdiff.mp hv₁).2,
        inter_eq_left.mpr (mem_linkEdges_iff.mp hP₁).1,
        insert_inter_of_notMem (mem_sdiff.mp hv₂).2,
        inter_eq_left.mpr (mem_linkEdges_iff.mp hP₂).1] at hS
    have hsdiff_ins : ∀ {v : V} {P : Finset V}, v ∈ univ \ S → P ∈ H.linkEdges v S →
        insert v P \ S = {v} := fun {v} {P} hv hP ↦ Finset.ext fun z ↦ by
      simp only [mem_sdiff, mem_insert, mem_singleton]
      exact ⟨fun ⟨hz, hnotS⟩ ↦ hz.resolve_right fun hzp ↦ hnotS ((mem_linkEdges_iff.mp hP).1 hzp),
        fun hz ↦ ⟨Or.inl hz, hz ▸ (mem_sdiff.mp hv).2⟩⟩
    have hC := congrArg (· \ S) hEq; rw [hsdiff_ins hv₁ hP₁, hsdiff_ins hv₂ hP₂] at hC
    exact Sigma.ext (singleton_injective hC) (heq_of_eq hPeq)
  · intro e he
    rcases mem_sliceEdges_iff.mp he with ⟨heH, heS⟩
    have hsdiff : #(e \ S) = 1 := by
      have hadd := card_sdiff_add_card_inter e S; have hc := H.edge_card e heH; omega
    rcases card_eq_one.mp hsdiff with ⟨v, hv⟩
    have hve : v ∈ e ∧ v ∉ S := mem_sdiff.mp (hv ▸ mem_singleton_self v)
    have hins : insert v (e ∩ S) = e := by rw [← singleton_union, ← hv, sdiff_union_inter]
    exact ⟨⟨v, e ∩ S⟩, mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hve.2⟩,
      mem_linkEdges_iff.mpr ⟨inter_subset_right, heS, hins.symm ▸ heH⟩⟩, hins⟩

/-- Adding a vertex `v ∉ X` increases `#(H.induce X).edges` by `#(H.linkEdges v X)`. -/
theorem card_induce_insert_eq {H : UniformHypergraph 3 V} {X : Finset V} {v : V} (hv : v ∉ X) :
    #(H.induce (insert v X)).edges = #(H.induce X).edges + #(H.linkEdges v X) := by
  have hpart := (card_filter_add_card_filter_not (s := (H.induce (insert v X)).edges)
    (p := fun e ↦ v ∉ e)).symm
  have hnotv : ((H.induce (insert v X)).edges).filter (fun e ↦ v ∉ e) = (H.induce X).edges :=
    Finset.ext fun e ↦ by
      simp only [mem_filter, mem_induce_edges_iff]
      exact ⟨fun ⟨⟨heH, hesub⟩, hvnot⟩ ↦ ⟨heH, fun x hx ↦
        (mem_insert.mp (hesub hx)).resolve_left fun hxv ↦ hvnot (hxv ▸ hx)⟩,
        fun ⟨heH, hesub⟩ ↦ ⟨⟨heH, hesub.trans (subset_insert v X)⟩, fun hve ↦ hv (hesub hve)⟩⟩
  have hhasv : #(((H.induce (insert v X)).edges).filter (fun e ↦ ¬ v ∉ e)) =
      #(H.linkEdges v X) := (card_bij (fun P _ ↦ insert v P)
    (fun P hP ↦ let ⟨hPX, _, he⟩ := mem_linkEdges_iff.mp hP
      mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨he, insert_subset_insert v hPX⟩,
        not_not.mpr (mem_insert_self v P)⟩)
    (fun P₁ hP₁ P₂ hP₂ hEq ↦ by
      have her := congrArg (Finset.erase · v) hEq
      rwa [erase_insert (fun h ↦ hv ((mem_linkEdges_iff.mp hP₁).1 h)),
        erase_insert (fun h ↦ hv ((mem_linkEdges_iff.mp hP₂).1 h))] at her)
    (fun e he ↦ by
      rcases mem_filter.mp he with ⟨heind, hve⟩
      rcases mem_induce_edges_iff.mp heind with ⟨heH, hesub⟩
      have hve' : v ∈ e := not_not.mp hve
      exact ⟨e.erase v, mem_linkEdges_iff.mpr ⟨fun x hx ↦
        (mem_insert.mp (hesub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx),
        by rw [card_erase_of_mem hve', H.edge_card e heH], by rwa [insert_erase hve']⟩,
        insert_erase hve'⟩)).symm
  rw [hpart, hnotv, hhasv]

/-- The core-extension pair weight `H.coreWeight S P`: `#{u ∈ S | insert u P ∈ H.edges}`. -/
def coreWeight (H : UniformHypergraph 3 V) (S P : Finset V) : ℕ :=
  #(S.filter fun u ↦ insert u P ∈ H.edges)

lemma coreWeight_def (H : UniformHypergraph 3 V) (S P : Finset V) :
    H.coreWeight S P = #(S.filter fun u ↦ insert u P ∈ H.edges) := by rfl

/-- The core weight `H.coreWeight S P` never exceeds `#S`. -/
theorem coreWeight_le_card (H : UniformHypergraph 3 V) (S P : Finset V) :
    H.coreWeight S P ≤ #S := card_filter_le _ _

/-- For disjoint `S` and `U`, summing `H.coreWeight S P` over `P ∈ U.powersetCard 2` counts the
hyperedges of `H` meeting `S` once and `U` twice. -/
theorem sum_coreWeight_eq_card_filter (H : UniformHypergraph 3 V) {S U : Finset V}
    (hdisj : Disjoint S U) : ∑ P ∈ U.powersetCard 2, H.coreWeight S P =
      #(H.edges.filter fun e ↦ #(e ∩ S) = 1 ∧ #(e ∩ U) = 2) := by
  simp_rw [coreWeight_def]; rw [← card_sigma]; refine card_bij (fun p _ ↦ insert p.2 p.1) ?_ ?_ ?_
  · intro p hp
    rcases mem_sigma.mp hp with ⟨hP, hu⟩; rcases mem_powersetCard.mp hP with ⟨hPU, hPcard⟩
    rcases mem_filter.mp hu with ⟨huS, heH⟩
    have hinterS : insert p.2 p.1 ∩ S = {p.2} := by
      rw [insert_inter_of_mem huS,
        disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hPU hdisj.symm), insert_empty_eq]
    have hinterU : insert p.2 p.1 ∩ U = p.1 := by
      rw [insert_inter_of_notMem (disjoint_left.mp hdisj huS), inter_eq_left.mpr hPU]
    exact mem_filter.mpr ⟨heH, by rw [hinterS, card_singleton], by rw [hinterU, hPcard]⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_sigma.mp hp₁ with ⟨hP₁, hu₁⟩; rcases mem_sigma.mp hp₂ with ⟨hP₂, hu₂⟩
    have hPU₁ : p₁.1 ⊆ U := (mem_powersetCard.mp hP₁).1
    have hPU₂ : p₂.1 ⊆ U := (mem_powersetCard.mp hP₂).1
    have huS₁ : p₁.2 ∈ S := (mem_filter.mp hu₁).1; have huS₂ : p₂.2 ∈ S := (mem_filter.mp hu₂).1
    have hPeq : p₁.1 = p₂.1 := by
      have hU := congrArg (· ∩ U) hEq
      rwa [insert_inter_of_notMem (disjoint_left.mp hdisj huS₁), inter_eq_left.mpr hPU₁,
        insert_inter_of_notMem (disjoint_left.mp hdisj huS₂), inter_eq_left.mpr hPU₂] at hU
    have hS := congrArg (· ∩ S) hEq
    rw [insert_inter_of_mem huS₁,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hPU₁ hdisj.symm),
      insert_inter_of_mem huS₂,
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hPU₂ hdisj.symm)] at hS
    exact Sigma.ext hPeq (heq_of_eq (singleton_injective hS))
  · intro e he
    rcases mem_filter.mp he with ⟨heH, heS, heU⟩; rcases card_eq_one.mp heS with ⟨u, hu⟩
    have huS : u ∈ S := (mem_inter.mp (hu ▸ mem_singleton_self u)).2
    have hunion : (e ∩ S) ∪ (e ∩ U) = e :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) <| by
        rw [card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj),
          heS, heU, H.edge_card e heH]
    have hins : insert u (e ∩ U) = e := by rw [← singleton_union, ← hu, hunion]
    exact ⟨⟨e ∩ U, u⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, heU⟩,
      mem_filter.mpr ⟨huS, hins.symm ▸ heH⟩⟩, hins⟩

/-- Summing `H.coreWeight S P` over all pairs `P ⊆ univ \ S` counts `H.sliceEdges S 1`. -/
theorem sum_coreWeight_compl_eq_card_sliceEdges_one [Fintype V] (H : UniformHypergraph 3 V)
    (S : Finset V) : ∑ P ∈ (univ \ S).powersetCard 2, H.coreWeight S P = #(H.sliceEdges S 1) := by
  rw [H.sum_coreWeight_eq_card_filter disjoint_sdiff_self_right, sliceEdges_def]
  congr 1; ext e; simp only [mem_filter]
  refine ⟨fun ⟨he, h1, _⟩ ↦ ⟨he, h1⟩, fun ⟨he, h1⟩ ↦ ⟨he, h1, ?_⟩⟩
  have hEq : e ∩ (univ \ S) = e \ S := Finset.ext fun x ↦ by
    simp only [mem_inter, mem_sdiff, mem_univ, true_and]
  have hadd := card_sdiff_add_card_inter e S; have hecard := H.edge_card e he; rw [hEq]; omega

end LocalCountingDecidable

/-! ### Core-outer `f43Minus` embedding and missing-extension bounds -/

section CoreOuterEmbedding

variable {V : Type*} [DecidableEq V]

private lemma embeds_f43Minus_of_core_and_inter {H₀ : UniformHypergraph 3 (Fin 7)}
    (hcore : ∀ e : Finset (Fin 7), #e = 3 →
      #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 3 → e ∈ H₀.edges)
    (hinter : 15 ≤ #(f43.edges ∩ H₀.edges)) : f43Minus.Embeds H₀ := by
  have hsdiff_le : #(f43.edges \ H₀.edges) ≤ 1 := by
    have hadd := card_sdiff_add_card_inter f43.edges H₀.edges; rw [card_f43_edges] at hadd; omega
  by_cases hempty : (f43.edges \ H₀.edges) = ∅
  · exact embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
      f43Minus.isHom_id.mono_right
        ((erase_subset _ _).trans (sdiff_eq_empty_iff_subset.mp hempty))⟩⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨e₀, he₀⟩
    rcases card_eq_one.mp (le_antisymm hsdiff_le (card_pos.mpr ⟨e₀, he₀⟩)) with ⟨d, hd⟩
    have hd_mem : d ∈ f43.edges ∧ d ∉ H₀.edges := mem_sdiff.mp (hd ▸ mem_singleton_self d)
    rcases mem_f43_edges_iff.mp hd_mem.1 with ⟨hd_card, hd_three | hd_one⟩
    · exact absurd (hcore d hd_card hd_three) hd_mem.2
    · rcases card_eq_one.mp hd_one with ⟨u, hu_eq⟩
      have hu_in : u ∈ d.filter (fun i : Fin 7 ↦ i.val < 4) := by
        rw [hu_eq]; exact mem_singleton_self u
      have hout_card : #(d.filter (fun i : Fin 7 ↦ ¬ i.val < 4)) = 2 := by
        have hadd := card_filter_add_card_filter_not (s := d) (p := fun i : Fin 7 ↦ i.val < 4)
        rw [hd_one, hd_card] at hadd; omega
      rcases card_eq_two.mp hout_card with ⟨x, y, hxy, hxy_eq⟩
      have hx_in : x ∈ d.filter (fun i : Fin 7 ↦ ¬ i.val < 4) := by
        rw [hxy_eq]; exact mem_insert_self x {y}
      have hy_in : y ∈ d.filter (fun i : Fin 7 ↦ ¬ i.val < 4) := by
        rw [hxy_eq]; exact mem_insert_of_mem (mem_singleton_self y)
      have hd_triple : d = {u, x, y} := by
        rw [← filter_union_filter_not_eq (s := d) (p := fun i : Fin 7 ↦ i.val < 4),
          hu_eq, hxy_eq, singleton_union]
      let G : UniformHypergraph 3 (Fin 7) :=
        ⟨f43.edges.erase {u, x, y}, fun e he ↦ f43.edge_card e (mem_of_mem_erase he)⟩
      rcases isIso_iff.mp (f43_erase_isIso_f43Minus (mem_filter.mp hu_in).2
        (Nat.le_of_not_lt (mem_filter.mp hx_in).2)
        (Nat.le_of_not_lt (mem_filter.mp hy_in).2) hxy).symm with ⟨φ⟩
      have hG_sub : G.edges ⊆ H₀.edges := fun e he ↦ by
        rcases mem_erase.mp he with ⟨hne, hef⟩; by_contra hnot
        have hmem_sdiff : e ∈ f43.edges \ H₀.edges := mem_sdiff.mpr ⟨hef, hnot⟩
        rw [hd, mem_singleton, hd_triple] at hmem_sdiff; exact hne hmem_sdiff
      exact ((isEmbed_iff.mpr ⟨Function.injective_id, G.isHom_id.mono_right hG_sub⟩).comp
        φ.isInducedEmbed.isEmbed).embeds

/-- If `S` is a complete `4`-element vertex set, `T` is a `3`-element vertex set disjoint from `S`,
and the sum of `H.coreWeight S P` over the `3` pairs `P ⊆ T` is at least `11`, then `f43Minus`
embeds into `H`. -/
theorem embeds_f43Minus_of_core_outer {H : UniformHypergraph 3 V} {S T : Finset V}
    (hS : #S = 4) (hT : #T = 3) (hdisj : Disjoint S T) (hcomp : H.IsCompleteSet S)
    (hsum : 11 ≤ ∑ P ∈ T.powersetCard 2, H.coreWeight S P) :
    f43Minus.Embeds H := by
  let φS : Fin 4 ≃ ↥S := (S.equivFin.trans (finCongr hS)).symm
  let φT : Fin 3 ≃ ↥T := (T.equivFin.trans (finCongr hT)).symm
  let φST : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv
  let g₀ : Fin 4 ⊕ Fin 3 → V := Sum.elim (Subtype.val ∘ φS) (Subtype.val ∘ φT)
  let g : Fin 7 → V := g₀ ∘ φST.symm
  have hg₀inj : Function.Injective g₀ := by
    rintro (a₁ | b₁) (a₂ | b₂) hEq <;>
      simp only [g₀, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hEq
    · exact congrArg Sum.inl (φS.injective (Subtype.ext hEq))
    · exact absurd (hEq ▸ (φS a₁).2) (disjoint_right.mp hdisj (φT b₂).2)
    · exact absurd (hEq.symm ▸ (φS a₂).2) (disjoint_right.mp hdisj (φT b₁).2)
    · exact congrArg Sum.inr (φT.injective (Subtype.ext hEq))
  have hginj : Function.Injective g := hg₀inj.comp φST.symm.injective
  have hgS : ∀ i : Fin 7, g i ∈ S ↔ i.val < 4 := fun i ↦ by
    rw [← φST.apply_symm_apply i, show (φST (φST.symm i)).val < 4 ↔
      Sum.isLeft (φST.symm i) = true from finSumFinEquiv_lt_four_iff (φST.symm i)]
    cases φST.symm i with
    | inl a =>
      simp only [g, g₀, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.isLeft_inl, iff_true]; exact (φS a).2
    | inr b =>
      simp only [g, g₀, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        Sum.isLeft_inr, Bool.false_eq_true, iff_false]; exact disjoint_right.mp hdisj (φT b).2
  have hrange : ∀ v : V, v ∈ S ∨ v ∈ T → ∃ i : Fin 7, g i = v := by
    rintro v (hvS | hvT)
    · exact ⟨φST (Sum.inl (φS.symm ⟨v, hvS⟩)), by
        simp only [g, g₀, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
        exact congrArg Subtype.val (φS.apply_symm_apply _)⟩
    · exact ⟨φST (Sum.inr (φT.symm ⟨v, hvT⟩)), by
        simp only [g, g₀, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
        exact congrArg Subtype.val (φT.apply_symm_apply _)⟩
  let pull : Finset V → Finset (Fin 7) := fun f ↦ univ.filter fun i : Fin 7 ↦ g i ∈ f
  have hpull_img : ∀ {f : Finset V}, (∀ v ∈ f, v ∈ S ∨ v ∈ T) → (pull f).image g = f :=
    fun {f} hf ↦ Finset.ext fun v ↦ by
      simp only [pull, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hvf ↦
        let ⟨i, hiEq⟩ := hrange v (hf v hvf); ⟨i, hiEq ▸ hvf, hiEq⟩⟩
  let H₀ : UniformHypergraph 3 (Fin 7) :=
    ⟨((univ : Finset (Fin 7)).powersetCard 3).filter (fun e ↦ e.image g ∈ H.edges),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
  have hH₀_emb : H₀.IsEmbed H g :=
    isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun _ he ↦ (mem_filter.mp he).2⟩
  have hcore_in : ∀ e : Finset (Fin 7), #e = 3 →
      #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 3 → e ∈ H₀.edges := fun e hecard h₃ ↦ by
    have hfeq : e.filter (fun i : Fin 7 ↦ i.val < 4) = e :=
      eq_of_subset_of_card_le (filter_subset _ e) (by omega)
    have himgS : e.image g ⊆ S := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      have hi' : i ∈ e.filter (fun j : Fin 7 ↦ j.val < 4) := by rwa [hfeq]
      exact (hgS i).mpr (mem_filter.mp hi').2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ e, hecard⟩,
      hcomp.mem_edges himgS (by rw [card_image_of_injective _ hginj, hecard])⟩
  let E₁ := f43.edges.filter fun e ↦ #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 1 ∧ e ∈ H₀.edges
  have hf_in_ST : ∀ {f : Finset V}, f ∈ H.edges.filter (fun f ↦ #(f ∩ S) = 1 ∧ #(f ∩ T) = 2) →
      ∀ v ∈ f, v ∈ S ∨ v ∈ T := fun {f} hf v hv ↦ by
    rcases mem_filter.mp hf with ⟨hfH, hfS, hfT⟩
    have hunion : (f ∩ S) ∪ (f ∩ T) = f :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) <| by
        rw [card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hdisj),
          hfS, hfT, H.edge_card f hfH]
    exact (mem_union.mp (hunion ▸ hv)).imp (fun h ↦ (mem_inter.mp h).2)
      (fun h ↦ (mem_inter.mp h).2)
  have hE₁_ge : 11 ≤ #E₁ := by
    rw [H.sum_coreWeight_eq_card_filter hdisj] at hsum
    refine hsum.trans (card_le_card_of_injOn pull ?_ fun f₁ hf₁ f₂ hf₂ hEq ↦ by
      rw [← hpull_img (hf_in_ST hf₁), ← hpull_img (hf_in_ST hf₂), hEq])
    intro f hf
    have himg : (pull f).image g = f := hpull_img (hf_in_ST hf)
    rcases mem_filter.mp hf with ⟨hfH, hfS, _⟩
    have hecard : #(pull f) = 3 := by
      rw [← card_image_of_injective _ hginj, himg, H.edge_card f hfH]
    have he₁ : #((pull f).filter (fun i : Fin 7 ↦ i.val < 4)) = 1 := by
      rw [← card_image_of_injective _ hginj]
      have hfeq : ((pull f).filter (fun i : Fin 7 ↦ i.val < 4)).image g = f ∩ S :=
        Finset.ext fun v ↦ by
          simp only [pull, mem_image, mem_filter, mem_univ, true_and, mem_inter]
          refine ⟨fun ⟨i, ⟨hi, hlt⟩, hEq⟩ ↦ ⟨hEq ▸ hi, hEq ▸ (hgS i).mpr hlt⟩, fun ⟨hvf, hvS⟩ ↦ ?_⟩
          rcases hrange v (Or.inl hvS) with ⟨i, hiEq⟩
          exact ⟨i, ⟨hiEq ▸ hvf, (hgS i).mp (hiEq ▸ hvS)⟩, hiEq⟩
      rw [hfeq, hfS]
    exact mem_filter.mpr ⟨mem_f43_edges_iff.mpr ⟨hecard, Or.inr he₁⟩, he₁,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hecard⟩, by rwa [himg]⟩⟩
  let E₃ := f43.edges.filter fun e ↦ #(e.filter (fun i : Fin 7 ↦ i.val < 4)) = 3
  have hE₃_card : #E₃ = 4 := by decide
  have hE₃_sub : E₃ ⊆ f43.edges ∩ H₀.edges := fun e he ↦
    mem_inter.mpr ⟨(mem_filter.mp he).1,
      hcore_in e (f43.edge_card e (mem_filter.mp he).1) (mem_filter.mp he).2⟩
  have hE₁_sub : E₁ ⊆ f43.edges ∩ H₀.edges := fun e he ↦
    mem_inter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2⟩
  have hdisj₃₁ : Disjoint E₃ E₁ := disjoint_left.mpr fun _ h₃ h₁ ↦ by
    have hc₃ := (mem_filter.mp h₃).2; have hc₁ := (mem_filter.mp h₁).2.1; omega
  have hinter_ge : 15 ≤ #(f43.edges ∩ H₀.edges) :=
    (Nat.add_le_add (le_of_eq hE₃_card.symm) hE₁_ge).trans
      ((card_union_of_disjoint hdisj₃₁).symm.le.trans
        (card_le_card (union_subset hE₃_sub hE₁_sub)))
  rcases embeds_iff.mp (embeds_f43Minus_of_core_and_inter hcore_in hinter_ge) with ⟨f₀, hf₀⟩
  exact (hH₀_emb.comp hf₀).embeds

/-- In an `f43Minus`-free `3`-uniform hypergraph `H`, the sum of `H.coreWeight S P` over the `3`
pairs `P` of any `3`-element set `T` disjoint from a complete `4`-set `S` is at most `10`. -/
theorem sum_coreWeight_le_ten_of_not_embeds_f43Minus {H : UniformHypergraph 3 V}
    {S T : Finset V} (hfree : ¬ f43Minus.Embeds H) (hS : #S = 4) (hT : #T = 3)
    (hdisj : Disjoint S T) (hcomp : H.IsCompleteSet S) :
    ∑ P ∈ T.powersetCard 2, H.coreWeight S P ≤ 10 := by
  by_contra hlt; exact hfree (embeds_f43Minus_of_core_outer hS hT hdisj hcomp (by omega))

/-- For pairwise distinct vertices `x, y, z ∉ S` outside a complete `4`-set `S` in an
`f43Minus`-free `3`-uniform hypergraph `H`,
`H.coreWeight S {x, y} + H.coreWeight S {x, z} + H.coreWeight S {y, z} ≤ 10`. -/
theorem coreWeight_triple_le_ten_of_not_embeds_f43Minus {H : UniformHypergraph 3 V}
    {S : Finset V} {x y z : V} (hfree : ¬ f43Minus.Embeds H) (hS : #S = 4)
    (hcomp : H.IsCompleteSet S) (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    H.coreWeight S {x, y} + H.coreWeight S {x, z} + H.coreWeight S {y, z} ≤ 10 := by
  let T : Finset V := {x, y, z}
  have hTcard : #T = 3 := by rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hdisj : Disjoint S T := by simp [T, hx, hy, hz]
  have hpair_ne : ∀ {a b c : V}, a ≠ b → b ≠ c → ({a, b} : Finset V) ≠ {a, c} :=
    fun {a} {b} {c} hab hbc hEq ↦
      (mem_insert.mp (hEq ▸ mem_insert_of_mem (mem_singleton_self b))).elim
        (fun hba ↦ hab hba.symm) (fun hbc' ↦ hbc (mem_singleton.mp hbc'))
  have hne₁ : ({x, y} : Finset V) ≠ {x, z} := hpair_ne hxy hyz
  have hne₂ : ({x, y} : Finset V) ≠ {y, z} := by rw [pair_comm x y]; exact hpair_ne hxy.symm hxz
  have hne₃ : ({x, z} : Finset V) ≠ {y, z} := by
    rw [pair_comm x z, pair_comm y z]; exact hpair_ne hxz.symm hxy
  let Q : Finset (Finset V) := {{x, y}, {x, z}, {y, z}}
  have hQsub : Q ⊆ T.powersetCard 2 := fun P hP ↦ by
    simp only [Q, T, mem_insert, mem_singleton, mem_powersetCard] at hP ⊢
    rcases hP with rfl | rfl | rfl <;>
      refine ⟨fun w hw ↦ by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, ?_⟩
    · exact card_pair hxy
    · exact card_pair hxz
    · exact card_pair hyz
  have hQcard : #Q = 3 := by rw [card_insert_of_notMem (by simp [hne₁, hne₂]), card_pair hne₃]
  have hpow : T.powersetCard 2 = Q :=
    (eq_of_subset_of_card_le hQsub (by rw [card_powersetCard, hTcard, hQcard]; decide)).symm
  rw [← show ∑ P ∈ T.powersetCard 2, H.coreWeight S P =
      H.coreWeight S {x, y} + H.coreWeight S {x, z} + H.coreWeight S {y, z} by
    rw [hpow, sum_insert (by simp [hne₁, hne₂]), sum_insert (by simp [hne₃]), sum_singleton,
      add_assoc]]
  exact sum_coreWeight_le_ten_of_not_embeds_f43Minus hfree hS hTcard hdisj hcomp

end CoreOuterEmbedding

/-! ### Four-set incidence bound -/

section FourSetIncidence

variable {V : Type*} [Fintype V]

/-- Every `3`-uniform hypergraph `H` on at least `4` vertices satisfying
`3 * (Fintype.card V).choose 3 < 4 * #H.edges` contains a complete `4`-element vertex subset. -/
theorem exists_complete_four_set_of_three_mul_choose_lt {H : UniformHypergraph 3 V}
    (hn : 4 ≤ Fintype.card V) (hgt : 3 * (Fintype.card V).choose 3 < 4 * #H.edges) :
    ∃ R : Finset V, #R = 4 ∧ H.IsCompleteSet R := by
  classical
  by_contra hnone; push Not at hnone
  have havg := H.sum_card_edges_induce_powersetCard (univ : Finset V) (m := 4) (by omega)
    (by simpa using hn)
  rw [induce_univ, card_univ, show 4 - 3 = 1 by rfl, Nat.choose_one_right] at havg
  have hle_three : ∀ R ∈ (univ : Finset V).powersetCard 4, #(H.induce R).edges ≤ 3 := fun R hR ↦ by
    have hRcard : #R = 4 := (mem_powersetCard.mp hR).2
    have hle4 : #(H.induce R).edges ≤ 4 := by
      rw [edges_induce]; exact (H.card_filter_edges_le R).trans_eq (by rw [hRcard]; decide)
    have hne4 : #(H.induce R).edges ≠ 4 := fun hEq ↦
      hnone R hRcard (card_induce_edges_eq_choose_iff_isCompleteSet.mp (by rwa [hRcard]))
    omega
  have hsum_le : #H.edges * (Fintype.card V - 3) ≤ (Fintype.card V).choose 4 * 3 :=
    havg.symm.trans_le ((sum_le_sum hle_three).trans_eq
      (by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]))
  have hmul : 4 * #H.edges * (Fintype.card V - 3) ≤
      3 * (Fintype.card V).choose 3 * (Fintype.card V - 3) :=
    calc 4 * #H.edges * (Fintype.card V - 3)
        ≤ 4 * ((Fintype.card V).choose 4 * 3) := by linarith
      _ = 3 * ((Fintype.card V).choose 4 * 4) := by ring
      _ = 3 * (Fintype.card V).choose 3 * (Fintype.card V - 3) := by
          rw [Nat.choose_succ_right_eq (Fintype.card V) 3]; ring
  exact absurd (Nat.le_of_mul_le_mul_right hmul (by omega)) (by omega)

/-- Every `3`-graph `H` on `≥ 4` vertices with `#H.edges > (3 / 4) * |V|.choose 3` contains a
complete `4`-element vertex subset. -/
theorem exists_complete_four_set_of_gt_three_fourths {H : UniformHypergraph 3 V}
    (hn : 4 ≤ Fintype.card V)
    (hgt : (3 / 4 : ℝ) * ((Fintype.card V).choose 3 : ℝ) < (#H.edges : ℝ)) :
    ∃ R : Finset V, #R = 4 ∧ H.IsCompleteSet R :=
  exists_complete_four_set_of_three_mul_choose_lt hn <| by
    exact_mod_cast (show ((3 * (Fintype.card V).choose 3 : ℕ) : ℝ) < ((4 * #H.edges : ℕ) : ℝ) by
      push_cast; linarith)

end FourSetIncidence

end TauCeti.UniformHypergraph
