module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubin Shaikh, "Variance of random greedy
   independent sets in triangle-free graphs", arXiv:2609.14826,
   https://arxiv.org/abs/2609.14826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2609_14826.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Complete Bipartite Graphs and Connected Stars

Exact random-greedy independent set formulas on complete bipartite graphs $K_{a,b}$ and star
graphs $K_{1,n-1}$, the complete bipartite equality criterion $\min(a, b) = 1$, and the star
variance-to-edge ratio $v(K_{1,n-1}) / e(K_{1,n-1}) = (1 - 2 / n)^2$ from Mubin Shaikh,
*"Variance of random greedy independent sets in triangle-free graphs"* (`arXiv:2609.14826v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_14826.randomGreedyIndepSet_completeBipartite_of_first_inl`,
  `Papers.arxiv_2609_14826.randomGreedyIndepSet_completeBipartite_of_first_inr`:
  the first vertex determines the accepted part in `completeBipartiteGraph A B`.
- `Papers.arxiv_2609_14826.greedyIndepMean_completeBipartiteGraph`,
  `Papers.arxiv_2609_14826.greedyIndepVar_completeBipartiteGraph`,
  `Papers.arxiv_2609_14826.card_edgeFinset_completeBipartiteGraph`,
  `Papers.arxiv_2609_14826.greedyIndepVar_completeBipartite_eq_iff`:
  exact mean, variance, edge count, and equality equivalence (`card A = 1 ∨ card B = 1`) for
  `completeBipartiteGraph A B`.
- `Papers.arxiv_2609_14826.starGraphIsoCompleteBipartite`,
  `Papers.arxiv_2609_14826.card_edgeFinset_starGraph`,
  `Papers.arxiv_2609_14826.greedyIndepMean_starGraph`,
  `Papers.arxiv_2609_14826.greedyIndepVar_starGraph`,
  `Papers.arxiv_2609_14826.greedyIndepVar_div_edgeFinset_starGraph`,
  `Papers.arxiv_2609_14826.completeBipartite_fin_one_iso_starGraph`,
  `Papers.arxiv_2609_14826.greedyIndepVar_completeBipartite_eq_iff_iso_one`:
  star graph isomorphism, edge count, variance, star variance-to-edge ratio, and equivalence with
  $K_{1, n-1}$.

## Source correspondence

Source file: `variance-triangle-free-graphs.tex`
(`arXiv:2609.14826v1`):
- Lines 208--212 ($K_{a,b}$ first-vertex law, exact variance $ab(a-b)^2/(a+b)^2$, edge count $ab$,
  and star equality $\min(a,b) = 1$):
  `randomGreedyIndepSet_completeBipartite_of_first_inl`,
  `randomGreedyIndepSet_completeBipartite_of_first_inr`,
  `greedyIndepVar_completeBipartiteGraph`, `card_edgeFinset_completeBipartiteGraph`,
  `greedyIndepVar_completeBipartite_eq_iff`, `greedyIndepVar_starGraph_eq_edgeFinset_mul_coeffSeq`.
- Line 227 ($v(K_{1,n-1}) / e(K_{1,n-1}) = (1 - 2 / n)^2$):
  `greedyIndepVar_div_edgeFinset_starGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14826

open Finset SimpleGraph

/-! ### Complete Bipartite Graphs -/

section CompleteBipartite

/-- If the first vertex in `σ` is `Sum.inl a₀`, then `randomGreedyIndepSet` on
`completeBipartiteGraph A B` accepts precisely the entire left part. -/
theorem randomGreedyIndepSet_completeBipartite_of_first_inl
    {A B : Type*} [Fintype A] [Fintype B] [NeZero (Fintype.card (A ⊕ B))]
    (σ : A ⊕ B ≃ Fin (Fintype.card (A ⊕ B))) {a₀ : A} (hσ : σ (Sum.inl a₀) = 0) :
    randomGreedyIndepSet (completeBipartiteGraph A B) σ =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  symm
  refine eq_randomGreedyIndepSet_of_forall_iff (completeBipartiteGraph A B) σ fun v ↦ ?_
  rcases v with a | b
  · refine ⟨fun _ w hadj _ hmem ↦ ?_, fun _ ↦ Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    rcases w with a' | b'
    · simp at hadj
    · obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
      exact Sum.inl_ne_inr hx
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
      exact False.elim (Sum.inl_ne_inr ha)
    · exfalso
      refine h (Sum.inl a₀) (by simp) ?_ (Finset.mem_map.mpr ⟨a₀, Finset.mem_univ a₀, rfl⟩)
      rw [Fin.lt_def, hσ, Fin.val_zero]
      exact Nat.pos_of_ne_zero fun h0 ↦
        Sum.inl_ne_inr (σ.injective (hσ.trans (Fin.ext h0).symm))

/-- If the first vertex in `σ` is `Sum.inr b₀`, then `randomGreedyIndepSet` on
`completeBipartiteGraph A B` accepts precisely the entire right part. -/
theorem randomGreedyIndepSet_completeBipartite_of_first_inr
    {A B : Type*} [Fintype A] [Fintype B] [NeZero (Fintype.card (A ⊕ B))]
    (σ : A ⊕ B ≃ Fin (Fintype.card (A ⊕ B))) {b₀ : B} (hσ : σ (Sum.inr b₀) = 0) :
    randomGreedyIndepSet (completeBipartiteGraph A B) σ =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  symm
  refine eq_randomGreedyIndepSet_of_forall_iff (completeBipartiteGraph A B) σ fun v ↦ ?_
  rcases v with a | b
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨b, -, hb⟩ := Finset.mem_map.mp h
      exact False.elim (Sum.inr_ne_inl hb)
    · exfalso
      refine h (Sum.inr b₀) (by simp) ?_ (Finset.mem_map.mpr ⟨b₀, Finset.mem_univ b₀, rfl⟩)
      rw [Fin.lt_def, hσ, Fin.val_zero]
      exact Nat.pos_of_ne_zero fun h0 ↦
        Sum.inr_ne_inl (σ.injective (hσ.trans (Fin.ext h0).symm))
  · refine ⟨fun _ w hadj _ hmem ↦ ?_, fun _ ↦ Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
    rcases w with a' | b'
    · obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
      exact Sum.inr_ne_inl hx
    · simp at hadj

/-- When the first vertex in `σ` lies on the left, the greedy independent set on
`completeBipartiteGraph A B` has cardinality `Fintype.card A`. -/
theorem card_randomGreedyIndepSet_completeBipartite_of_first_inl
    {A B : Type*} [Fintype A] [Fintype B] [NeZero (Fintype.card (A ⊕ B))]
    (σ : A ⊕ B ≃ Fin (Fintype.card (A ⊕ B))) {a₀ : A} (hσ : σ (Sum.inl a₀) = 0) :
    (randomGreedyIndepSet (completeBipartiteGraph A B) σ).card = Fintype.card A := by
  rw [randomGreedyIndepSet_completeBipartite_of_first_inl σ hσ, Finset.card_map, Finset.card_univ]

/-- When the first vertex in `σ` lies on the right, the greedy independent set on
`completeBipartiteGraph A B` has cardinality `Fintype.card B`. -/
theorem card_randomGreedyIndepSet_completeBipartite_of_first_inr
    {A B : Type*} [Fintype A] [Fintype B] [NeZero (Fintype.card (A ⊕ B))]
    (σ : A ⊕ B ≃ Fin (Fintype.card (A ⊕ B))) {b₀ : B} (hσ : σ (Sum.inr b₀) = 0) :
    (randomGreedyIndepSet (completeBipartiteGraph A B) σ).card = Fintype.card B := by
  rw [randomGreedyIndepSet_completeBipartite_of_first_inr σ hσ, Finset.card_map, Finset.card_univ]

/-- Every residual graph of `completeBipartiteGraph A B` at a left vertex is edgeless. -/
theorem residualGraph_completeBipartite_inl {A B : Type*} (a₀ : A) :
    (completeBipartiteGraph A B).residualGraph (Sum.inl a₀) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [residualGraph_adj, bot_adj]
  rw [mem_residualVerts_iff] at hu hv
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂ <;> simp_all

/-- Every residual graph of `completeBipartiteGraph A B` at a right vertex is edgeless. -/
theorem residualGraph_completeBipartite_inr {A B : Type*} (b₀ : B) :
    (completeBipartiteGraph A B).residualGraph (Sum.inr b₀) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [residualGraph_adj, bot_adj]
  rw [mem_residualVerts_iff] at hu hv
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂ <;> simp_all

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, show Fintype.card {x : α // x = a} = 1 from
    Fintype.card_eq_one_iff.mpr ⟨⟨a, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩]

/-- The residual vertex set at `Sum.inl a₀` in `completeBipartiteGraph A B` has cardinality
`Fintype.card A - 1`. -/
theorem card_residualVerts_completeBipartite_inl {A B : Type*} [Fintype A] [Fintype B]
    (a₀ : A) :
    Fintype.card ((completeBipartiteGraph A B).residualVerts (Sum.inl a₀)) =
      Fintype.card A - 1 := by
  classical
  let e : {a : A // a ≠ a₀} ≃ (completeBipartiteGraph A B).residualVerts (Sum.inl a₀) :=
    { toFun := fun a ↦ ⟨Sum.inl a.1, mem_residualVerts_iff.mpr
        ⟨fun h ↦ a.2 (Sum.inl.inj h), by simp⟩⟩
      invFun := fun v ↦ match hv : v.1 with
        | Sum.inl a => ⟨a, fun h ↦ (mem_residualVerts_iff.mp v.2).1 (hv ▸ congrArg Sum.inl h)⟩
        | Sum.inr _ => False.elim ((mem_residualVerts_iff.mp v.2).2 (hv ▸ by simp))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with a | b
        · rfl
        · exact False.elim ((mem_residualVerts_iff.mp hv).2 (by simp)) }
  rw [← Fintype.card_congr e, card_subtype_ne]

/-- The residual vertex set at `Sum.inr b₀` in `completeBipartiteGraph A B` has cardinality
`Fintype.card B - 1`. -/
theorem card_residualVerts_completeBipartite_inr {A B : Type*} [Fintype A] [Fintype B]
    (b₀ : B) :
    Fintype.card ((completeBipartiteGraph A B).residualVerts (Sum.inr b₀)) =
      Fintype.card B - 1 := by
  classical
  let e : {b : B // b ≠ b₀} ≃ (completeBipartiteGraph A B).residualVerts (Sum.inr b₀) :=
    { toFun := fun b ↦ ⟨Sum.inr b.1, mem_residualVerts_iff.mpr
        ⟨fun h ↦ b.2 (Sum.inr.inj h), by simp⟩⟩
      invFun := fun v ↦ match hv : v.1 with
        | Sum.inr b => ⟨b, fun h ↦ (mem_residualVerts_iff.mp v.2).1 (hv ▸ congrArg Sum.inr h)⟩
        | Sum.inl _ => False.elim ((mem_residualVerts_iff.mp v.2).2 (hv ▸ by simp))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with a | b
        · exact False.elim ((mem_residualVerts_iff.mp hv).2 (by simp))
        · rfl }
  rw [← Fintype.card_congr e, card_subtype_ne]

/-- Conditional expected greedy independent set size on `completeBipartiteGraph A B` given that
`Sum.inl a₀` arrives first equals `Fintype.card A`. -/
theorem firstChoiceMean_completeBipartite_inl {A B : Type*} [Fintype A] [Fintype B] (a₀ : A) :
    firstChoiceMean (completeBipartiteGraph A B) (Sum.inl a₀) = (Fintype.card A : ℝ) := by
  rw [firstChoiceMean_eq, residualGraph_completeBipartite_inl, greedyIndepMean_bot,
    card_residualVerts_completeBipartite_inl]
  have hpos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨a₀⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]
  ring

/-- Conditional expected greedy independent set size on `completeBipartiteGraph A B` given that
`Sum.inr b₀` arrives first equals `Fintype.card B`. -/
theorem firstChoiceMean_completeBipartite_inr {A B : Type*} [Fintype A] [Fintype B] (b₀ : B) :
    firstChoiceMean (completeBipartiteGraph A B) (Sum.inr b₀) = (Fintype.card B : ℝ) := by
  rw [firstChoiceMean_eq, residualGraph_completeBipartite_inr, greedyIndepMean_bot,
    card_residualVerts_completeBipartite_inr]
  have hpos : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨b₀⟩
  rw [Nat.cast_sub hpos, Nat.cast_one]
  ring

private lemma greedyIndepVar_residualGraph_completeBipartite_eq_zero {A B : Type*}
    [Fintype A] [Fintype B] (u : A ⊕ B) :
    ((completeBipartiteGraph A B).residualGraph u).greedyIndepVar = 0 := by
  rcases u with a₀ | b₀
  · rw [residualGraph_completeBipartite_inl, greedyIndepVar_bot]
  · rw [residualGraph_completeBipartite_inr, greedyIndepVar_bot]

/-- Exact mean of the random-greedy independent set size on `completeBipartiteGraph A B`:
`(|A|^2 + |B|^2) / (|A| + |B|)`. -/
theorem greedyIndepMean_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).greedyIndepMean =
      ((Fintype.card A : ℝ) ^ 2 + (Fintype.card B : ℝ) ^ 2) /
        ((Fintype.card A : ℝ) + (Fintype.card B : ℝ)) := by
  rcases isEmpty_or_nonempty (A ⊕ B) with hempty | hne
  · have hA : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun a ↦ hempty.false (Sum.inl a)⟩
    have hB : Fintype.card B = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun b ↦ hempty.false (Sum.inr b)⟩
    rw [greedyIndepMean_of_isEmpty, hA, hB]
    norm_num
  · rw [greedyIndepMean_eq_avg_firstChoiceMean, Fintype.card_sum, Nat.cast_add,
      Fintype.sum_sum_type]
    simp only [firstChoiceMean_completeBipartite_inl, firstChoiceMean_completeBipartite_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_eq_inv_mul]
    ring

/-- Exact variance of the random-greedy independent set size on `completeBipartiteGraph A B`:
`|A| * |B| * (|A| - |B|)^2 / (|A| + |B|)^2`. -/
theorem greedyIndepVar_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).greedyIndepVar =
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        ((Fintype.card A : ℝ) - (Fintype.card B : ℝ)) ^ 2 /
        ((Fintype.card A : ℝ) + (Fintype.card B : ℝ)) ^ 2 := by
  rcases isEmpty_or_nonempty (A ⊕ B) with hempty | hne
  · have hA : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun a ↦ hempty.false (Sum.inl a)⟩
    have hB : Fintype.card B = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨fun b ↦ hempty.false (Sum.inr b)⟩
    rw [greedyIndepVar_of_isEmpty, hA, hB]
    norm_num
  · rw [greedyIndepVar_eq_avg_add_bias_sq]
    simp only [greedyIndepVar_residualGraph_completeBipartite_eq_zero, Finset.sum_const_zero,
      mul_zero, zero_add, firstChoiceBias_eq, Fintype.sum_sum_type,
      firstChoiceMean_completeBipartite_inl, firstChoiceMean_completeBipartite_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      greedyIndepMean_completeBipartiteGraph, Fintype.card_sum, Nat.cast_add]
    have hpos : (0 : ℝ) < (Fintype.card A : ℝ) + (Fintype.card B : ℝ) := by
      have : 0 < Fintype.card (A ⊕ B) := Fintype.card_pos
      rw [Fintype.card_sum] at this
      exact_mod_cast this
    field_simp
    ring

/-- Number of edges in `completeBipartiteGraph A B`: `Fintype.card A * Fintype.card B`. -/
theorem card_edgeFinset_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B]
    [Fintype (completeBipartiteGraph A B).edgeSet] :
    (completeBipartiteGraph A B).edgeFinset.card = Fintype.card A * Fintype.card B := by
  classical
  let L : Finset (A ⊕ B) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (A ⊕ B) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hbip : (completeBipartiteGraph A B).IsBipartiteWith (L : Set (A ⊕ B)) (R : Set (A ⊕ B)) :=
    { disjoint := Set.disjoint_left.mpr fun x hxL hxR ↦ by
        simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range,
          Function.Embedding.coeFn_mk, L, R] at hxL hxR
        obtain ⟨a, rfl⟩ := hxL
        obtain ⟨b, h⟩ := hxR
        exact Sum.inl_ne_inr h.symm
      mem_of_adj := fun u v hadj ↦ by
        rcases u with a | b <;> rcases v with a' | b'
        · simp at hadj
        · exact Or.inl ⟨by simp [L], by simp [R]⟩
        · exact Or.inr ⟨by simp [R], by simp [L]⟩
        · simp at hadj }
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges hbip
  have hdeg : ∀ a : A, (completeBipartiteGraph A B).degree (Sum.inl a) = Fintype.card B := by
    intro a
    rw [← card_neighborFinset_eq_degree]
    have heq : (completeBipartiteGraph A B).neighborFinset (Sum.inl a) = R := by
      ext v
      rcases v with a' | b' <;> simp [R]
    rw [heq, Finset.card_map, Finset.card_univ]
  have hsum_val :
      ∑ v ∈ L, (completeBipartiteGraph A B).degree v = Fintype.card A * Fintype.card B := by
    dsimp only [L]
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hedge : (completeBipartiteGraph A B).edgeFinset.card =
      ∑ v ∈ L, (completeBipartiteGraph A B).degree v := by
    convert hsum.symm
  exact hedge.trans hsum_val

/-- The sharp finite-order variance bound holds on every complete bipartite graph
`completeBipartiteGraph A B`. -/
theorem greedyIndepVar_completeBipartite_le {A B : Type*} [Fintype A] [Fintype B]
    [Fintype (completeBipartiteGraph A B).edgeSet] :
    (completeBipartiteGraph A B).greedyIndepVar ≤
      ((completeBipartiteGraph A B).edgeFinset.card : ℝ) *
        coeffSeq (Fintype.card (A ⊕ B)) ^ 2 := by
  rw [greedyIndepVar_completeBipartiteGraph, card_edgeFinset_completeBipartiteGraph, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card A) with hA0 | hApos
  · simp [hA0]
  rcases Nat.eq_zero_or_pos (Fintype.card B) with hB0 | hBpos
  · simp [hB0]
  have h2 : 2 ≤ Fintype.card (A ⊕ B) := by
    rw [Fintype.card_sum]
    omega
  rw [coeffSeq_of_two_le h2, Fintype.card_sum, Nat.cast_add]
  have ha : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hApos
  have hb : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast hBpos
  have hden : (0 : ℝ) < ((Fintype.card A : ℝ) + (Fintype.card B : ℝ)) ^ 2 := by positivity
  rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right hden]
  have hdiff : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
      ((Fintype.card A : ℝ) + (Fintype.card B : ℝ) - 2) ^ 2 -
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        ((Fintype.card A : ℝ) - (Fintype.card B : ℝ)) ^ 2 =
      4 * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        ((Fintype.card A : ℝ) - 1) * ((Fintype.card B : ℝ) - 1) := by ring
  have hnonneg : (0 : ℝ) ≤ 4 * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
      ((Fintype.card A : ℝ) - 1) * ((Fintype.card B : ℝ) - 1) := by
    have ha1 : (0 : ℝ) ≤ (Fintype.card A : ℝ) - 1 := sub_nonneg.mpr ha
    have hb1 : (0 : ℝ) ≤ (Fintype.card B : ℝ) - 1 := sub_nonneg.mpr hb
    positivity
  linarith

/-- For nonempty finite parts `A` and `B`, `completeBipartiteGraph A B` attains equality in
`v(G) ≤ e(G) * c_n^2` if and only if `Fintype.card A = 1 ∨ Fintype.card B = 1`. -/
theorem greedyIndepVar_completeBipartite_eq_iff {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype (completeBipartiteGraph A B).edgeSet] :
    (completeBipartiteGraph A B).greedyIndepVar =
      ((completeBipartiteGraph A B).edgeFinset.card : ℝ) * coeffSeq (Fintype.card (A ⊕ B)) ^ 2 ↔
      Fintype.card A = 1 ∨ Fintype.card B = 1 := by
  have hApos : 0 < Fintype.card A := Fintype.card_pos
  have hBpos : 0 < Fintype.card B := Fintype.card_pos
  have h2 : 2 ≤ Fintype.card (A ⊕ B) := by
    rw [Fintype.card_sum]
    omega
  rw [greedyIndepVar_completeBipartiteGraph, card_edgeFinset_completeBipartiteGraph,
    coeffSeq_of_two_le h2, Fintype.card_sum, Nat.cast_mul, Nat.cast_add, div_pow, mul_div_assoc']
  have ha : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast hApos
  have hb : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast hBpos
  have hden : ((Fintype.card A : ℝ) + (Fintype.card B : ℝ)) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden, mul_left_inj' hden]
  have hid : (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
      ((Fintype.card A : ℝ) - (Fintype.card B : ℝ)) ^ 2 =
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
        ((Fintype.card A : ℝ) + (Fintype.card B : ℝ) - 2) ^ 2 ↔
      ((Fintype.card A : ℝ) - 1) * ((Fintype.card B : ℝ) - 1) = 0 := by
    constructor
    · intro h
      have h0 : 4 * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
          (((Fintype.card A : ℝ) - 1) * ((Fintype.card B : ℝ) - 1)) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hleft | hright
      · exfalso
        have hpos : 0 < 4 * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by positivity
        linarith
      · exact hright
    · intro h
      have h0 : 4 * (Fintype.card A : ℝ) * (Fintype.card B : ℝ) *
          (((Fintype.card A : ℝ) - 1) * ((Fintype.card B : ℝ) - 1)) = 0 := by
        rw [h, mul_zero]
      linarith
  rw [hid, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_cast

end CompleteBipartite

/-! ### Star Graphs and Isomorphism with `K_{1, n-1}` -/

section StarGraph

/-- Any vertex bijection sending `r` to `s` induces a graph isomorphism
`starGraph r ≃g starGraph s`. -/
def starGraphCongr {V W : Type*} {r : V} {s : W} (e : V ≃ W) (he : e r = s) :
    starGraph r ≃g starGraph s where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp only [starGraph_adj, e.injective.ne_iff]
    rw [← he, e.injective.eq_iff, e.injective.eq_iff]

private lemma starGraphCongr_apply_aux {V W : Type*} {r : V} {s : W} (e : V ≃ W) (he : e r = s)
    (v : V) : starGraphCongr e he v = e v :=
  rfl

@[simp, grind =]
theorem starGraphCongr_apply {V W : Type*} {r : V} {s : W} (e : V ≃ W) (he : e r = s) (v : V) :
    starGraphCongr e he v = e v :=
  starGraphCongr_apply_aux e he v

private lemma starGraphCongr_symm_apply_aux {V W : Type*} {r : V} {s : W} (e : V ≃ W)
    (he : e r = s) (w : W) : (starGraphCongr e he).symm w = e.symm w :=
  rfl

@[simp, grind =]
theorem starGraphCongr_symm_apply {V W : Type*} {r : V} {s : W} (e : V ≃ W) (he : e r = s)
    (w : W) :
    (starGraphCongr e he).symm w = e.symm w :=
  starGraphCongr_symm_apply_aux e he w

/-- Canonical isomorphism between the star graph `starGraph r` on `V` and the complete bipartite
graph `completeBipartiteGraph Unit {v : V // v ≠ r}`. -/
noncomputable def starGraphIsoCompleteBipartite {V : Type*} (r : V) :
    starGraph r ≃g completeBipartiteGraph Unit {v : V // v ≠ r} :=
  let _ := Classical.decEq V
  { toFun := fun v ↦ if h : v = r then Sum.inl () else Sum.inr ⟨v, h⟩
    invFun := Sum.elim (fun _ ↦ r) Subtype.val
    left_inv := fun v ↦ by
      by_cases h : v = r <;> simp [h]
    right_inv := fun s ↦ by
      rcases s with ⟨⟩ | ⟨v, hv⟩
      · simp
      · simp [hv]
    map_rel_iff' := by
      intro x y
      rcases eq_or_ne x r with hx | hx <;> rcases eq_or_ne y r with hy | hy
      · subst hx hy
        simp
      · subst hx
        simp [hy, hy.symm]
      · subst hy
        simp [hx]
      · simp [hx, hy] }

private lemma starGraphIsoCompleteBipartite_apply_self_aux {V : Type*} (r : V) :
    starGraphIsoCompleteBipartite r r = Sum.inl () := by
  unfold starGraphIsoCompleteBipartite
  change (let _ := Classical.decEq V;
    if h : r = r then Sum.inl () else Sum.inr (⟨r, h⟩ : {v : V // v ≠ r})) = Sum.inl ()
  dsimp only
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

@[simp, grind =]
theorem starGraphIsoCompleteBipartite_apply_self {V : Type*} (r : V) :
    starGraphIsoCompleteBipartite r r = Sum.inl () :=
  starGraphIsoCompleteBipartite_apply_self_aux r

private lemma starGraphIsoCompleteBipartite_apply_ne_aux {V : Type*} {r v : V} (hv : v ≠ r) :
    starGraphIsoCompleteBipartite r v = Sum.inr ⟨v, hv⟩ := by
  unfold starGraphIsoCompleteBipartite
  change (let _ := Classical.decEq V;
    if h : v = r then Sum.inl () else Sum.inr (⟨v, h⟩ : {w : V // w ≠ r})) = Sum.inr ⟨v, hv⟩
  dsimp only
  split_ifs with h
  · exact False.elim (hv h)
  · rfl

@[simp, grind =]
theorem starGraphIsoCompleteBipartite_apply_ne {V : Type*} {r v : V} (hv : v ≠ r) :
    starGraphIsoCompleteBipartite r v = Sum.inr ⟨v, hv⟩ :=
  starGraphIsoCompleteBipartite_apply_ne_aux hv

private lemma starGraphIsoCompleteBipartite_symm_apply_inl_aux {V : Type*} (r : V) (u : Unit) :
    (starGraphIsoCompleteBipartite r).symm (Sum.inl u) = r :=
  rfl

@[simp, grind =]
theorem starGraphIsoCompleteBipartite_symm_apply_inl {V : Type*} (r : V) (u : Unit) :
    (starGraphIsoCompleteBipartite r).symm (Sum.inl u) = r :=
  starGraphIsoCompleteBipartite_symm_apply_inl_aux r u

private lemma starGraphIsoCompleteBipartite_symm_apply_inr_aux {V : Type*} (r : V)
    (v : {v : V // v ≠ r}) :
    (starGraphIsoCompleteBipartite r).symm (Sum.inr v) = v.1 :=
  rfl

@[simp, grind =]
theorem starGraphIsoCompleteBipartite_symm_apply_inr {V : Type*} (r : V)
    (v : {v : V // v ≠ r}) :
    (starGraphIsoCompleteBipartite r).symm (Sum.inr v) = v.1 :=
  starGraphIsoCompleteBipartite_symm_apply_inr_aux r v

/-- Number of edges in the star graph `starGraph r` on a finite vertex type `V`:
`Fintype.card V - 1`. -/
theorem card_edgeFinset_starGraph {V : Type*} [Fintype V] (r : V)
    [Fintype (starGraph r).edgeSet] :
    (starGraph r).edgeFinset.card = Fintype.card V - 1 := by
  classical
  rw [(starGraphIsoCompleteBipartite r).card_edgeFinset_eq,
    card_edgeFinset_completeBipartiteGraph, Fintype.card_unit, one_mul, card_subtype_ne]

/-- Exact mean of the random-greedy independent set size on `starGraph r`:
`(1 + (n - 1)^2) / n`. -/
theorem greedyIndepMean_starGraph {V : Type*} [Fintype V] (r : V) :
    (starGraph r).greedyIndepMean =
      (1 + ((Fintype.card V : ℝ) - 1) ^ 2) / (Fintype.card V : ℝ) := by
  classical
  rw [(starGraphIsoCompleteBipartite r).greedyIndepMean_eq,
    greedyIndepMean_completeBipartiteGraph, Fintype.card_unit, card_subtype_ne]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [Nat.cast_one, Nat.cast_sub hpos, Nat.cast_one]
  ring_nf

/-- Exact variance of the random-greedy independent set size on `starGraph r`:
`(n - 1) * (n - 2)^2 / n^2`. -/
theorem greedyIndepVar_starGraph {V : Type*} [Fintype V] (r : V) :
    (starGraph r).greedyIndepVar =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 /
        (Fintype.card V : ℝ) ^ 2 := by
  classical
  rw [(starGraphIsoCompleteBipartite r).greedyIndepVar_eq,
    greedyIndepVar_completeBipartiteGraph, Fintype.card_unit, card_subtype_ne]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [Nat.cast_one, Nat.cast_sub hpos, Nat.cast_one]
  ring_nf

/-- Every star graph `starGraph r` attains equality in `v(G) ≤ e(G) * c_n^2`. -/
theorem greedyIndepVar_starGraph_eq_edgeFinset_mul_coeffSeq {V : Type*} [Fintype V] (r : V)
    [Fintype (starGraph r).edgeSet] :
    (starGraph r).greedyIndepVar =
      ((starGraph r).edgeFinset.card : ℝ) * coeffSeq (Fintype.card V) ^ 2 := by
  rw [greedyIndepVar_starGraph, card_edgeFinset_starGraph]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rcases eq_or_lt_of_le hpos with h1 | h2
  · rw [← h1]
    simp
  · rw [coeffSeq_of_two_le h2, Nat.cast_sub hpos, Nat.cast_one]
    ring

/-- Variance-to-edge ratio on `starGraph r` for `2 ≤ Fintype.card V`:
`v(starGraph r) / e(starGraph r) = (1 - 2 / n)^2`. -/
theorem greedyIndepVar_div_edgeFinset_starGraph {V : Type*} [Fintype V] (r : V)
    [Fintype (starGraph r).edgeSet] (hn : 2 ≤ Fintype.card V) :
    (starGraph r).greedyIndepVar / ((starGraph r).edgeFinset.card : ℝ) =
      (1 - 2 / (Fintype.card V : ℝ)) ^ 2 := by
  rw [greedyIndepVar_starGraph_eq_edgeFinset_mul_coeffSeq, coeffSeq_of_two_le hn]
  have he_pos : (0 : ℝ) < ((starGraph r).edgeFinset.card : ℝ) := by
    rw [card_edgeFinset_starGraph]
    exact_mod_cast (by omega : 0 < Fintype.card V - 1)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card V ≠ 0)
  rw [mul_div_cancel_left₀ _ he_pos.ne']
  congr 1
  field_simp

/-- Any star graph `starGraph r` on a finite vertex type `V` is isomorphic to
`completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))`. -/
theorem starGraph_iso_completeBipartite_fin_one {V : Type*} [Fintype V] (r : V) :
    Nonempty (starGraph r ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  let eL : Unit ≃ Fin 1 := Fintype.equivFinOfCardEq (by simp)
  let eR : {v : V // v ≠ r} ≃ Fin (Fintype.card V - 1) :=
    Fintype.equivFinOfCardEq (card_subtype_ne r)
  exact ⟨(starGraphIsoCompleteBipartite r).trans (completeBipartiteGraphCongr eL eR)⟩

/-- Explicit isomorphism `completeBipartiteGraph (Fin 1) (Fin (n - 1)) ≃g starGraph (0 : Fin n)`
for every `n ≥ 1`. -/
def completeBipartite_fin_one_iso_starGraph {n : ℕ} [NeZero n] :
    completeBipartiteGraph (Fin 1) (Fin (n - 1)) ≃g starGraph (0 : Fin n) :=
  let eFin : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' NeZero.one_le))
  let eStar : completeBipartiteGraph (Fin 1) (Fin (n - 1)) ≃g starGraph (Sum.inl (0 : Fin 1)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro u v
        rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
        · have : a₁ = 0 := Subsingleton.elim a₁ 0
          have : a₂ = 0 := Subsingleton.elim a₂ 0
          simp_all
        · simp [Subsingleton.elim a₁ 0]
        · simp [Subsingleton.elim a₂ 0]
        · simp }
  eStar.trans (starGraphCongr eFin (Fin.ext (by simp [eFin])))

/-- A graph `G` on a nonempty finite vertex set `V` is isomorphic to
`completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))` if and only if `G = starGraph r` for
some center `r : V`. -/
theorem nonempty_iso_completeBipartite_one_iff_exists_starGraph {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} :
    Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) ↔
      ∃ r : V, G = starGraph r := by
  let _ : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  constructor
  · rintro ⟨e⟩
    let eStar : G ≃g starGraph (0 : Fin (Fintype.card V)) :=
      e.trans completeBipartite_fin_one_iso_starGraph
    refine ⟨eStar.symm 0, ?_⟩
    ext u v
    rw [← eStar.map_rel_iff]
    simp only [starGraph_adj, eStar.injective.ne_iff]
    exact and_congr_right' (or_congr eStar.eq_symm_apply.symm eStar.eq_symm_apply.symm)
  · rintro ⟨r, rfl⟩
    exact starGraph_iso_completeBipartite_fin_one r

/-- When `Fintype.card A = 1 ∨ Fintype.card B = 1`, `completeBipartiteGraph A B` is isomorphic to
`completeBipartiteGraph (Fin 1) (Fin (Fintype.card (A ⊕ B) - 1))`. -/
theorem completeBipartite_one_iso_fin_one {A B : Type*} [Fintype A] [Fintype B]
    (h : Fintype.card A = 1 ∨ Fintype.card B = 1) :
    Nonempty (completeBipartiteGraph A B ≃g
      completeBipartiteGraph (Fin 1) (Fin (Fintype.card (A ⊕ B) - 1))) := by
  rcases h with hA | hB
  · have hB_eq : Fintype.card B = Fintype.card (A ⊕ B) - 1 := by
      rw [Fintype.card_sum, hA]
      omega
    exact ⟨completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hA)
      (Fintype.equivFinOfCardEq hB_eq)⟩
  · have hA_eq : Fintype.card A = Fintype.card (A ⊕ B) - 1 := by
      rw [Fintype.card_sum, hB]
      omega
    let eSwap : completeBipartiteGraph A B ≃g completeBipartiteGraph B A :=
      { toEquiv := Equiv.sumComm A B
        map_rel_iff' := by
          intro u v
          rcases u with a | b <;> rcases v with a' | b' <;> simp }
    exact ⟨eSwap.trans (completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hB)
      (Fintype.equivFinOfCardEq hA_eq))⟩

/-- For nonempty finite parts `A` and `B`, `completeBipartiteGraph A B` attains equality in
`v(G) ≤ e(G) * c_n^2` if and only if it is isomorphic to
`completeBipartiteGraph (Fin 1) (Fin (Fintype.card (A ⊕ B) - 1))`. -/
theorem greedyIndepVar_completeBipartite_eq_iff_iso_one {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype (completeBipartiteGraph A B).edgeSet] :
    (completeBipartiteGraph A B).greedyIndepVar =
      ((completeBipartiteGraph A B).edgeFinset.card : ℝ) * coeffSeq (Fintype.card (A ⊕ B)) ^ 2 ↔
      Nonempty (completeBipartiteGraph A B ≃g
        completeBipartiteGraph (Fin 1) (Fin (Fintype.card (A ⊕ B) - 1))) := by
  refine ⟨fun h ↦ completeBipartite_one_iso_fin_one
    (greedyIndepVar_completeBipartite_eq_iff.mp h), fun ⟨e⟩ ↦ ?_⟩
  let _ : NeZero (Fintype.card (A ⊕ B)) := ⟨Fintype.card_ne_zero⟩
  classical
  let eStar : completeBipartiteGraph A B ≃g starGraph (0 : Fin (Fintype.card (A ⊕ B))) :=
    e.trans completeBipartite_fin_one_iso_starGraph
  rw [eStar.greedyIndepVar_eq, eStar.card_edgeFinset_eq,
    greedyIndepVar_starGraph_eq_edgeFinset_mul_coeffSeq, Fintype.card_fin]

end StarGraph

end Papers.arxiv_2609_14826

end
