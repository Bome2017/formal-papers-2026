module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_24740.Defs
public import Papers.arxiv_2608_24740.GraphRegularity
public import Papers.arxiv_2608_24740.ScottPhi
public import Papers.arxiv_2608_24740.SlicingStep
public import Papers.arxiv_2608_24740.SparseRegularityStep1
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_24740.BipartiteRegularity
import Papers.arxiv_2608_24740.CrowdedTriads

/-!
# Index Increment Lemma for Sparse Hypergraph Regularity (`arXiv:2608.24740v1`)

This module formalizes the crossing and good subhypergraphs (`crossingHypergraph`,
`IsGoodFinePair`, `goodHypergraph`, `card_edges_HQ_sdiff_Hprime_le`) and the index increment lemma
(`index_increment`) for $K_{1,2,2}$-free `3`-uniform hypergraphs from Section 6 of
Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Good subhypergraph (Claim 6.9)**: `crossingHypergraph`, `mem_crossingHypergraph_edges_iff`,
  `IsGoodFinePair`, `isGoodFinePair_iff`, `goodHypergraph`, `mem_goodHypergraph_edges_iff`, and
  `card_edges_HQ_sdiff_Hprime_le`.
- **Index increment (Lemma 6.2)**: `index_increment`.

## Source correspondence

- Section 6 (`sparse-removal.tex`, lines 1650–2038, Claim 6.9 `\label{clm:HminusHprime}` and
  Lemma 6.2 `\label{lem:indinc}`): `crossingHypergraph`, `IsGoodFinePair`, `goodHypergraph`,
  `card_edges_HQ_sdiff_Hprime_le`, and `index_increment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Crossing Subhypergraph, Good Fine Pairs, and Claim 6.9 -/

section CrossingAndGoodHypergraph

/-- Subhypergraph `H_Q` of `H` consisting of hyperedges whose three vertices lie in three pairwise
distinct non-exceptional classes `P.part i`, `P.part j`, `P.part k`. -/
noncomputable def crossingHypergraph {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) : UniformHypergraph 3 V where
  edges := by
    classical
    exact H.edges.filter fun e ↦ ∃ (i j k : Fin t), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∃ x ∈ P.part i, ∃ y ∈ P.part j, ∃ z ∈ P.part k, ({x, y, z} : Finset V) = e
  edge_card e he := by
    classical
    exact H.edge_card e (mem_filter.mp he).1

/-- Membership characterization for `crossingHypergraph H P`. -/
@[simp] theorem mem_crossingHypergraph_edges_iff {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {e : Finset V} :
    e ∈ (crossingHypergraph H P).edges ↔
      e ∈ H.edges ∧ ∃ (i j k : Fin t), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        ∃ x ∈ P.part i, ∃ y ∈ P.part j, ∃ z ∈ P.part k, ({x, y, z} : Finset V) = e := by
  classical
  simp [crossingHypergraph]

/-- A pair `(x, y)` in fine classes `(R.part u, R.part v)` is good with respect to `(R, P₁, ε')`
when `oldParent u ≠ oldParent v`, `(u, v) ∈ reg2Pairs R ε'`, and the unique `α : Fin ℓ₁` with
`(P₁.pairGraph u v α).Adj x y` is not in `badSlices R P₁ u v`. -/
def IsGoodFinePair {V : Type*} {t t' ℓ' ℓ₁ : ℕ}
    (R : VertexPairPartition V (t * t') ℓ') (P₁ : VertexPairPartition V (t * t') ℓ₁)
    (ε' : ℝ) (u v : Fin (t * t')) (x y : V) : Prop :=
  oldParent u ≠ oldParent v ∧
    (u, v) ∈ reg2Pairs R ε' ∧
    ∃ α : Fin ℓ₁, α ∉ badSlices R P₁ u v ∧ (P₁.pairGraph u v α).Adj x y

/-- Characterization of `IsGoodFinePair`. -/
theorem isGoodFinePair_iff {V : Type*} {t t' ℓ' ℓ₁ : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {P₁ : VertexPairPartition V (t * t') ℓ₁}
    {ε' : ℝ} {u v : Fin (t * t')} {x y : V} :
    IsGoodFinePair R P₁ ε' u v x y ↔
      oldParent u ≠ oldParent v ∧
        (u, v) ∈ reg2Pairs R ε' ∧
        ∃ α : Fin ℓ₁, α ∉ badSlices R P₁ u v ∧ (P₁.pairGraph u v α).Adj x y := by
  rfl

/-- Subhypergraph `H'` of `crossingHypergraph H P` consisting of hyperedges `{x, y, z}` lying in
fine classes `W_u, W_v, W_w` with pairwise distinct old parents and all three pairs `(x, y)`,
`(x, z)`, `(y, z)` good. -/
noncomputable def goodHypergraph {V : Type*} [DecidableEq V] {t t' ℓ ℓ' ℓ₁ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ)
    (R : VertexPairPartition V (t * t') ℓ') (P₁ : VertexPairPartition V (t * t') ℓ₁)
    (ε' : ℝ) : UniformHypergraph 3 V where
  edges := by
    classical
    exact (crossingHypergraph H P).edges.filter fun e ↦
      ∃ (u v w : Fin (t * t')),
        oldParent u ≠ oldParent v ∧ oldParent u ≠ oldParent w ∧ oldParent v ≠ oldParent w ∧
        ∃ x ∈ P₁.part u, ∃ y ∈ P₁.part v, ∃ z ∈ P₁.part w,
          ({x, y, z} : Finset V) = e ∧
          IsGoodFinePair R P₁ ε' u v x y ∧
          IsGoodFinePair R P₁ ε' u w x z ∧
          IsGoodFinePair R P₁ ε' v w y z
  edge_card e he := by
    classical
    exact (crossingHypergraph H P).edge_card e (mem_filter.mp he).1

/-- Membership characterization for `goodHypergraph`. -/
@[simp] theorem mem_goodHypergraph_edges_iff {V : Type*} [DecidableEq V] {t t' ℓ ℓ' ℓ₁ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    {R : VertexPairPartition V (t * t') ℓ'} {P₁ : VertexPairPartition V (t * t') ℓ₁}
    {ε' : ℝ} {e : Finset V} :
    e ∈ (goodHypergraph H P R P₁ ε').edges ↔
      e ∈ (crossingHypergraph H P).edges ∧
      ∃ (u v w : Fin (t * t')),
        oldParent u ≠ oldParent v ∧ oldParent u ≠ oldParent w ∧ oldParent v ≠ oldParent w ∧
        ∃ x ∈ P₁.part u, ∃ y ∈ P₁.part v, ∃ z ∈ P₁.part w,
          ({x, y, z} : Finset V) = e ∧
          IsGoodFinePair R P₁ ε' u v x y ∧
          IsGoodFinePair R P₁ ε' u w x z ∧
          IsGoodFinePair R P₁ ε' v w y z := by
  classical
  simp [goodHypergraph]

private lemma n_sq_mul_sqrt_eq {V : Type*} [Fintype V] (hn : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) ^ 2 * Real.sqrt (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow,
    show (Fintype.card V : ℝ) ^ 2 = (Fintype.card V : ℝ) ^ (2 : ℝ) by norm_cast,
    ← Real.rpow_add hn_pos]
  norm_num

private lemma rpow_neg_half_eq_inv_sqrt {V : Type*} [Fintype V] :
    (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (Fintype.card V : ℝ))⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
    Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]

private lemma card_edges_meeting_set_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) :
    (#(H.edges.filter fun e ↦ ¬ Disjoint e S) : ℝ) ≤ (#S : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hsub : H.edges.filter (fun e ↦ ¬ Disjoint e S) ⊆
      S.biUnion fun s ↦
        (Finset.univ : Finset (V × V)).image fun ab ↦ ({s, ab.1, ab.2} : Finset V) := by
    intro e he
    rcases mem_filter.mp he with ⟨heH, hnd⟩
    rcases not_disjoint_iff.mp hnd with ⟨s, hes, hsS⟩
    have hcard : #(e.erase s) = 2 := by rw [card_erase_of_mem hes, H.edge_card e heH]
    rcases card_eq_two.mp hcard with ⟨a, b, _, hab⟩
    have heq : ({s, a, b} : Finset V) = e := by rw [← hab]; exact insert_erase hes
    exact mem_biUnion.mpr ⟨s, hsS, mem_image.mpr ⟨(a, b), mem_univ _, heq⟩⟩
  have hcard_le : #(H.edges.filter fun e ↦ ¬ Disjoint e S) ≤ #S * Fintype.card V ^ 2 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hpt : ∀ s ∈ S,
        #((Finset.univ : Finset (V × V)).image fun ab ↦ ({s, ab.1, ab.2} : Finset V)) ≤
          Fintype.card V ^ 2 := fun s _ ↦
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_prod, sq])
    exact (sum_le_sum hpt).trans_eq (by rw [sum_const, smul_eq_mul])
  exact_mod_cast hcard_le

private lemma card_supportedEdges_lt_of_not_crowded {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (P : TriadGraph V) {C p : ℝ}
    (hnot : ¬ C * p ≤ triadDensity H P) :
    (supportedEdgeCount H P : ℝ) ≤ C * p * (#(triadPaths P) : ℝ) := by
  have hlt : triadDensity H P < C * p := lt_of_not_ge hnot
  by_cases h0 : #(triadPaths P) = 0
  · have he0 : supportedEdgeCount H P = 0 :=
      Nat.eq_zero_of_le_zero ((supportedEdgeCount_le_card_triadPaths H P).trans_eq h0)
    simp only [he0, h0, Nat.cast_zero, mul_zero, le_rfl]
  · have hpos : (0 : ℝ) < (#(triadPaths P) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [triadDensity_def, div_lt_iff₀ hpos] at hlt
    exact hlt.le

private lemma mem_supportedEdges_triadOf {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    {a b c : Fin t} {θ₁ θ₂ : Fin ℓ} {x y z : V} {e : Finset V}
    (heH : e ∈ H.edges) (hx : x ∈ P.part a) (hy : y ∈ P.part b) (hz : z ∈ P.part c)
    (hL : (P.pairGraph a b θ₁).Adj x y) (hR : (P.pairGraph b c θ₂).Adj y z)
    (hset : ({x, y, z} : Finset V) = e) :
    e ∈ supportedEdges H (P.triadOf a b c θ₁ θ₂) := by
  refine mem_supportedEdges_iff.mpr ⟨heH, x, y, z, ?_, hset⟩
  rw [mem_triadPaths_iff, VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
    VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
    VertexPairPartition.triadOf_rightGraph]
  exact ⟨hx, hy, hz, hL, hR⟩

/-- Claim 6.9: under the Step 1–3 setup hypotheses (`1 ≤ t`,
`1 ≤ t'`, `1 ≤ ℓ'`, `ℓ₁ = 4 * ℓ' ^ 2`, `ε' = (ε₁) ^ 6`, `0 < ε₁ ≤ (8 * ℓ₁ ^ 2)⁻¹`, `τ₁ ≤ 1 / 4`,
`(32 * ℓ₁ * (t * t')) ^ 2 ≤ |V|`, `(t * t') * |V| ^ 2 ≤ |V| ^ (5 / 2) / √ℓ'`), the crossing
subhypergraph `H_Q` and good subhypergraph `H'` satisfy
`#(H_Q.edges \ H'.edges) ≤ 5 * |V| ^ (5 / 2) / √ℓ'`. -/
theorem card_edges_HQ_sdiff_Hprime_le {V : Type*} [Fintype V] [DecidableEq V]
    {t t' ℓ ℓ' ℓ₁ m' : ℕ} {τ τ₁ ε₁ ε' p : ℝ}
    (ht : 1 ≤ t) (ht' : 1 ≤ t') (hℓ' : 1 ≤ ℓ') (hℓ₁ : ℓ₁ = 4 * ℓ' ^ 2)
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹) (hε' : ε' = ε₁ ^ 6)
    (hτ₁ : τ₁ ≤ 1 / 4) (hp : p = (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2))
    (hn_cr : (32 * ℓ₁ * (t * t')) ^ 2 ≤ Fintype.card V)
    (hn_t1 : ((t * t' : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (ℓ' : ℝ))
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {W₀ : Finset V} {W : Fin t → Fin t' → Finset V}
    {R : VertexPairPartition V (t * t') ℓ'} (hR : IsPairPartition τ₁ R)
    (hR_V₀ : R.V₀ = W₀)
    (hR_part : ∀ u : Fin (t * t'), R.part u = W (oldParent u) (fineSubindex u))
    (hW_sub : ∀ i : Fin t, ∀ j : Fin t', W i j ⊆ P.part i)
    (hW₀_sdiff : #(W₀ \ P.V₀) ≤ t * t')
    (hR_irreg : (#(Finset.univ.filter fun uv : Fin (t * t') × Fin (t * t') ↦
      oldParent uv.1 ≠ oldParent uv.2 ∧ uv ∉ reg2Pairs R ε') : ℝ) ≤
        ε' * ((t * t' : ℕ) : ℝ) ^ 2)
    {P₁ : VertexPairPartition V (t * t') ℓ₁} (hP₁_V₀ : P₁.V₀ = R.V₀)
    (hP₁_part : P₁.part = R.part) (hP₁_eq : IsEquitablePartition τ₁ ε₁ P₁)
    (hP₁_bad : ∀ u v : Fin (t * t'), (u, v) ∈ reg2Pairs R ε' →
      (∑ α ∈ badSlices R P₁ u v,
        (bipEdgeCount (P₁.pairGraph u v α) (R.part u) (R.part v) : ℝ)) ≤
          (m' : ℝ) ^ 2 / (ℓ' : ℝ))
    (hR_card : ∀ u : Fin (t * t'), #(R.part u) = m') :
    (#((crossingHypergraph H P).edges \ (goodHypergraph H P R P₁ ε').edges) : ℝ) ≤
      5 * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (ℓ' : ℝ) := by
  classical
  set n := Fintype.card V
  have htt'_pos : 1 ≤ t * t' := Nat.mul_pos ht ht'
  have hℓ₁_pos : 1 ≤ ℓ₁ := by rw [hℓ₁]; nlinarith
  have hn_pos : 0 < n := by
    have : 1 ≤ 32 * ℓ₁ * (t * t') := by nlinarith
    have : 1 ≤ (32 * ℓ₁ * (t * t')) ^ 2 := by nlinarith
    omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsqrtℓ' : 0 < Real.sqrt (ℓ' : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ')
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
  have hC : 1 ≤ Real.sqrt (ℓ' : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hℓ')
  set C : ℝ := Real.sqrt (ℓ' : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hp_pos : 0 < p := by rw [hp]; positivity
  have hn_p_eq : (n : ℝ) ^ ((5 : ℝ) / 2) = p * (n : ℝ) ^ 3 := by
    rw [hp, rpow_neg_half_eq_inv_sqrt, ← n_sq_mul_sqrt_eq hn_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_posR.le
    calc
      (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)
        = (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
            field_simp [hsqn.ne']
      _ = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ 3 := by rw [hsq]; ring
  let E_cr : Finset (Finset V) := (crowdedQuintuples H P₁ C p).biUnion fun q ↦
    supportedEdges H (P₁.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  have hE_cr_le : (#E_cr : ℝ) ≤ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
    have hcr := card_biUnion_crowdedQuintuples_le hC htt'_pos hℓ₁_pos hε₁_le hτ₁ hn_cr hp
      hfree hP₁_eq
    change (#E_cr : ℝ) ≤ (2 / C) * p * (n : ℝ) ^ 3 at hcr
    rw [mul_assoc, ← hn_p_eq] at hcr
    exact hcr.trans_eq (by ring)
  let E_W₀ : Finset (Finset V) := H.edges.filter fun e ↦ ¬ Disjoint e (W₀ \ P.V₀)
  have hE_W₀_le : (#E_W₀ : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
    have hc := card_edges_meeting_set_le H (W₀ \ P.V₀)
    have hsdiffR : (#(W₀ \ P.V₀) : ℝ) ≤ ((t * t' : ℕ) : ℝ) := Nat.cast_le.mpr hW₀_sdiff
    exact hc.trans ((mul_le_mul_of_nonneg_right hsdiffR (by positivity)).trans hn_t1)
  let B : Finset (Fin (t * t') × Fin (t * t')) := Finset.univ.filter fun uv ↦
    oldParent uv.1 ≠ oldParent uv.2 ∧ uv ∉ reg2Pairs R ε'
  let E_B : Finset (Finset V) := B.biUnion fun uv ↦
    (Finset.univ : Finset (Fin (t * t') × Fin ℓ₁ × Fin ℓ₁)).biUnion fun kαβ ↦
      if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
        let P_tr := P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2
        if triadDensity H P_tr < C * p then supportedEdges H P_tr else ∅
      else ∅
  let E_bad : Finset (Finset V) := (reg2Pairs R ε').biUnion fun uv ↦
    (badSlices R P₁ uv.1 uv.2).biUnion fun α ↦
      (Finset.univ : Finset (Fin (t * t') × Fin ℓ₁)).biUnion fun kβ ↦
        if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
          let P_tr := P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2
          if triadDensity H P_tr < C * p then supportedEdges H P_tr else ∅
        else ∅
  have hP₁_part_eq : IsPairPartition τ₁ P₁ := hP₁_eq.isPairPartition
  have hP_part_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  have hP_disj₀ := (isPairPartition_iff.mp hP).2.2.2.1
  have hP₁_covV := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.2.1
  have hP₁_disj := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.1
  have hP₁_sym := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.2.2.2.2.1
  have hP₁_pair_disj := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.2.2.2.2.2.2.1
  have hP₁_cov := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.2.2.2.2.2.2.2
  have hsub_union :
      (crossingHypergraph H P).edges \ (goodHypergraph H P R P₁ ε').edges ⊆
        E_cr ∪ E_W₀ ∪ E_B ∪ E_bad := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heHQ, he_not_good⟩
    rcases mem_crossingHypergraph_edges_iff.mp heHQ with
      ⟨heH, i, j, k, hij, hik, hjk, x, hxPi, y, hyPj, z, hzPk, hxyz⟩
    by_cases hcr : e ∈ E_cr
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hcr))
    by_cases hW₀ : e ∈ E_W₀
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hW₀))
    have hdisj_diff : Disjoint e (W₀ \ P.V₀) := by
      by_contra hnd; exact hW₀ (mem_filter.mpr ⟨heH, hnd⟩)
    have hnotW₀ : ∀ (v : V) (i₀ : Fin t), v ∈ e → v ∈ P.part i₀ → v ∉ P₁.V₀ := by
      intro v i₀ hve hvi hvP₁
      rw [hP₁_V₀, hR_V₀] at hvP₁
      have hv0 : v ∉ P.V₀ := fun h0 ↦ disjoint_left.mp (hP_disj₀ i₀) h0 hvi
      exact disjoint_left.mp hdisj_diff hve (mem_sdiff.mpr ⟨hvP₁, hv0⟩)
    have hv_fine : ∀ (v : V) (i₀ : Fin t), v ∈ e → v ∈ P.part i₀ →
        ∃ u : Fin (t * t'), oldParent u = i₀ ∧ v ∈ P₁.part u := by
      intro v i₀ hve hvi
      rcases hP₁_covV v with hv0 | ⟨u, hvu⟩
      · exact absurd hv0 (hnotW₀ v i₀ hve hvi)
      · have hvu' : v ∈ W (oldParent u) (fineSubindex u) := by
          rwa [hP₁_part, hR_part] at hvu
        have hv_par : v ∈ P.part (oldParent u) := hW_sub (oldParent u) (fineSubindex u) hvu'
        have hpar : oldParent u = i₀ := by
          by_contra hne; exact disjoint_left.mp (hP_part_disj hne) hv_par hvi
        exact ⟨u, hpar, hvu⟩
    obtain ⟨u, hu_par, hxu⟩ := hv_fine x i (hxyz ▸ mem_insert_self _ _) hxPi
    obtain ⟨v, hv_par, hyv⟩ :=
      hv_fine y j (hxyz ▸ mem_insert_of_mem (mem_insert_self _ _)) hyPj
    obtain ⟨w, hw_par, hzw⟩ :=
      hv_fine z k (hxyz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) hzPk
    have huv_par : oldParent u ≠ oldParent v := hu_par ▸ hv_par ▸ hij
    have huw_par : oldParent u ≠ oldParent w := hu_par ▸ hw_par ▸ hik
    have hvw_par : oldParent v ≠ oldParent w := hv_par ▸ hw_par ▸ hjk
    have huv : u ≠ v := ne_of_oldParent_ne huv_par
    have huw : u ≠ w := ne_of_oldParent_ne huw_par
    have hvw : v ≠ w := ne_of_oldParent_ne hvw_par
    obtain ⟨α, hα⟩ := hP₁_cov u v huv x hxu y hyv
    obtain ⟨β, hβ⟩ := hP₁_cov v w hvw y hyv z hzw
    obtain ⟨γ, hγ⟩ := hP₁_cov u w huw x hxu z hzw
    have hnot_cr : ∀ {a b c : Fin (t * t')} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (θ₁ θ₂ : Fin ℓ₁),
        e ∈ supportedEdges H (P₁.triadOf a b c θ₁ θ₂) →
        triadDensity H (P₁.triadOf a b c θ₁ θ₂) < C * p := by
      intro a b c hab hac hbc θ₁ θ₂ hsupp
      by_contra hge; push Not at hge
      exact hcr (mem_biUnion.mpr ⟨(a, b, c, θ₁, θ₂),
        mk_mem_crowdedQuintuples_iff.mpr ⟨hab, hac, hbc, hge⟩, hsupp⟩)
    have hnot_good : ¬ (IsGoodFinePair R P₁ ε' u v x y ∧
        IsGoodFinePair R P₁ ε' u w x z ∧ IsGoodFinePair R P₁ ε' v w y z) := fun hgood ↦
      he_not_good (mem_goodHypergraph_edges_iff.mpr ⟨heHQ, u, v, w, huv_par, huw_par, hvw_par,
        x, hxu, y, hyv, z, hzw, hxyz, hgood.1, hgood.2.1, hgood.2.2⟩)
    have he_supp_uvw : e ∈ supportedEdges H (P₁.triadOf u v w α β) :=
      mem_supportedEdges_triadOf heH hxu hyv hzw hα hβ hxyz
    have he_supp_uwv : e ∈ supportedEdges H (P₁.triadOf u w v γ β) := by
      have hset : ({x, z, y} : Finset V) = e := by
        rw [← hxyz]; exact congrArg (insert x) (pair_comm z y)
      exact mem_supportedEdges_triadOf heH hxu hzw hyv hγ ((hP₁_sym w v β) ▸ hβ.symm) hset
    have hfail_case : ∀ {a b c : Fin (t * t')} {p₁ p₂ : V}
        (hab_par : oldParent a ≠ oldParent b) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        {θ₁ θ₂ : Fin ℓ₁},
        (P₁.pairGraph a b θ₁).Adj p₁ p₂ →
        e ∈ supportedEdges H (P₁.triadOf a b c θ₁ θ₂) →
        ¬ IsGoodFinePair R P₁ ε' a b p₁ p₂ →
        e ∈ E_B ∪ E_bad := by
      intro a b c p₁ p₂ hab_par hab hac hbc θ₁ θ₂ hadj hsupp hng
      have hlt := hnot_cr hab hac hbc θ₁ θ₂ hsupp
      by_cases hreg2 : (a, b) ∈ reg2Pairs R ε'
      · have hbad_mem : θ₁ ∈ badSlices R P₁ a b := by
          by_contra hnbad
          exact hng ⟨hab_par, hreg2, θ₁, hnbad, hadj⟩
        refine mem_union_right _ (mem_biUnion.mpr ⟨(a, b), hreg2,
          mem_biUnion.mpr ⟨θ₁, hbad_mem, mem_biUnion.mpr ⟨(c, θ₂), mem_univ _, ?_⟩⟩⟩)
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hac, hbc⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        exact hsupp
      · refine mem_union_left _ (mem_biUnion.mpr ⟨(a, b),
          mem_filter.mpr ⟨mem_univ _, hab_par, hreg2⟩,
          mem_biUnion.mpr ⟨(c, θ₁, θ₂), mem_univ _, ?_⟩⟩)
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hac, hbc⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        exact hsupp
    have hEB_or_bad : e ∈ E_B ∪ E_bad := by
      by_cases h1 : IsGoodFinePair R P₁ ε' u v x y
      · by_cases h2 : IsGoodFinePair R P₁ ε' u w x z
        · have h3 : ¬ IsGoodFinePair R P₁ ε' v w y z := fun h3 ↦ hnot_good ⟨h1, h2, h3⟩
          have he_supp_vwu : e ∈ supportedEdges H (P₁.triadOf v w u β γ) := by
            have hset : ({y, z, x} : Finset V) = e := by
              rw [← hxyz]; exact insert_comm y z {x} |>.trans
                (congrArg (insert z) (pair_comm y x)) |>.trans (insert_comm z x {y}) |>.trans
                (congrArg (insert x) (pair_comm z y))
            exact mem_supportedEdges_triadOf heH hyv hzw hxu hβ
              ((hP₁_sym w u γ) ▸ hγ.symm) hset
          exact hfail_case hvw_par hvw huv.symm huw.symm hβ he_supp_vwu h3
        · exact hfail_case huw_par huw huv hvw.symm hγ he_supp_uwv h2
      · exact hfail_case huv_par huv huw hvw hα he_supp_uvw h1
    rcases mem_union.mp hEB_or_bad with hB | hbad
    · exact mem_union_left _ (mem_union_right _ hB)
    · exact mem_union_right _ hbad
  have hpath_mass_slice : ∀ (a b : Fin (t * t')) (α : Fin ℓ₁),
      (∑ k : Fin (t * t'), ∑ β : Fin ℓ₁,
        if a ≠ k ∧ b ≠ k then #(triadPaths (P₁.triadOf a b k α β)) else 0) ≤
          bipEdgeCount (P₁.pairGraph a b α) (R.part a) (R.part b) * n := by
    intro a b α
    let T_ab := (R.part a ×ˢ R.part b).filter fun xy ↦ (P₁.pairGraph a b α).Adj xy.1 xy.2
    have hT_card : #T_ab = bipEdgeCount (P₁.pairGraph a b α) (R.part a) (R.part b) := by
      rw [bipEdgeCount_def]
    let f : Fin (t * t') × Fin ℓ₁ → Finset (V × V × V) := fun kβ ↦
      if a ≠ kβ.1 ∧ b ≠ kβ.1 then triadPaths (P₁.triadOf a b kβ.1 α kβ.2) else ∅
    have hdisj_terms :
        ((Finset.univ : Finset (Fin (t * t') × Fin ℓ₁)) :
            Set (Fin (t * t') × Fin ℓ₁)).PairwiseDisjoint f := by
      intro ⟨k₁, β₁⟩ _ ⟨k₂, β₂⟩ _ hne
      rw [Function.onFun, disjoint_left]
      intro tr h1 h2
      dsimp only [f] at h1 h2
      split_ifs at h1 with hk1
      · split_ifs at h2 with hk2
        · rcases mem_triadPaths_iff.mp h1 with ⟨_, _, hz1, _, hR1⟩
          rcases mem_triadPaths_iff.mp h2 with ⟨_, _, hz2, _, hR2⟩
          simp only [VertexPairPartition.triadOf_Z,
            VertexPairPartition.triadOf_rightGraph] at hz1 hR1 hz2 hR2
          have hk : k₁ = k₂ := by
            by_contra hk_ne
            exact disjoint_left.mp (hP₁_disj hk_ne) hz1 hz2
          subst hk
          have hβ : β₁ = β₂ := by
            by_contra hβ_ne
            exact (hP₁_pair_disj b k₁ hk1.2 hβ_ne).le_bot ⟨hR1, hR2⟩
          exact hne (Prod.ext rfl hβ)
        · exact absurd h2 (notMem_empty _)
      · exact absurd h1 (notMem_empty _)
    have hbi_sub : (Finset.univ.biUnion f) ⊆
        (T_ab ×ˢ (Finset.univ : Finset V)).image fun xyz ↦ (xyz.1.1, xyz.1.2, xyz.2) := by
      intro tr htr
      rcases mem_biUnion.mp htr with ⟨⟨k, β⟩, _, hmem⟩
      dsimp only [f] at hmem
      split_ifs at hmem with hk
      · rcases mem_triadPaths_iff.mp hmem with ⟨hx, hy, _, hL, _⟩
        simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
          VertexPairPartition.triadOf_leftGraph] at hx hy hL
        rw [hP₁_part] at hx hy
        exact mem_image.mpr ⟨((tr.1, tr.2.1), tr.2.2),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hL⟩, mem_univ _⟩, rfl⟩
      · exact absurd hmem (notMem_empty _)
    calc
      (∑ k : Fin (t * t'), ∑ β : Fin ℓ₁,
          if a ≠ k ∧ b ≠ k then #(triadPaths (P₁.triadOf a b k α β)) else 0)
        = ∑ kβ : Fin (t * t') × Fin ℓ₁, #(f kβ) := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun k _ ↦ sum_congr rfl fun β _ ↦ ?_
            dsimp only [f]
            split_ifs <;> simp
      _ = #(Finset.univ.biUnion f) := (card_biUnion hdisj_terms).symm
      _ ≤ #((T_ab ×ˢ (Finset.univ : Finset V)).image fun xyz ↦ (xyz.1.1, xyz.1.2, xyz.2)) :=
          card_le_card hbi_sub
      _ ≤ #(T_ab ×ˢ (Finset.univ : Finset V)) := card_image_le
      _ = bipEdgeCount (P₁.pairGraph a b α) (R.part a) (R.part b) * n := by
          rw [card_product, hT_card, card_univ]
  have hpath_mass_ab : ∀ {a b : Fin (t * t')}, a ≠ b →
      (∑ α : Fin ℓ₁, ∑ k : Fin (t * t'), ∑ β : Fin ℓ₁,
        if a ≠ k ∧ b ≠ k then #(triadPaths (P₁.triadOf a b k α β)) else 0) ≤
          m' ^ 2 * n := by
    intro a b hab
    have hdisj_g : ((Finset.univ : Finset (Fin ℓ₁)) : Set (Fin ℓ₁)).PairwiseDisjoint
        fun α ↦ (R.part a ×ˢ R.part b).filter fun xy ↦ (P₁.pairGraph a b α).Adj xy.1 xy.2 := by
      intro α₁ _ α₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro xy h1 h2
      exact (hP₁_pair_disj a b hab hne).le_bot ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    have hsum_bip : ∑ α : Fin ℓ₁, bipEdgeCount (P₁.pairGraph a b α) (R.part a) (R.part b) ≤
        #(R.part a) * #(R.part b) := by
      simp_rw [bipEdgeCount_def]
      rw [← card_biUnion hdisj_g, ← card_product]
      exact card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)
    calc
      (∑ α : Fin ℓ₁, ∑ k : Fin (t * t'), ∑ β : Fin ℓ₁,
          if a ≠ k ∧ b ≠ k then #(triadPaths (P₁.triadOf a b k α β)) else 0)
        ≤ ∑ α : Fin ℓ₁, bipEdgeCount (P₁.pairGraph a b α) (R.part a) (R.part b) * n :=
            sum_le_sum fun α _ ↦ hpath_mass_slice a b α
      _ = (∑ α : Fin ℓ₁, bipEdgeCount (P₁.pairGraph a b α) (R.part a) (R.part b)) * n :=
            (sum_mul _ _ _).symm
      _ ≤ (#(R.part a) * #(R.part b)) * n := Nat.mul_le_mul_right n hsum_bip
      _ = m' ^ 2 * n := by rw [hR_card a, hR_card b, sq]
  have htm_le : ((t * t' : ℕ) : ℝ) * (m' : ℝ) ≤ (n : ℝ) := by
    have := hR.mul_card_part_le_card ⟨0, htt'_pos⟩
    rw [hR_card] at this
    exact_mod_cast this
  have htm2_le : ((t * t' : ℕ) : ℝ) ^ 2 * (m' : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) htm_le 2]
  have hsum_m2_le : (∑ uv : Fin (t * t') × Fin (t * t'), (m' : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    calc
      ((t * t' * (t * t') : ℕ) : ℝ) * (m' : ℝ) ^ 2
        = ((t * t' : ℕ) : ℝ) ^ 2 * (m' : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (n : ℝ) ^ 2 := htm2_le
  have hε'_le_inv : ε' ≤ (ℓ' : ℝ)⁻¹ := by
    have h8 : (1 : ℝ) ≤ 8 * (ℓ₁ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (ℓ₁ : ℝ) := Nat.one_le_cast.mpr hℓ₁_pos
      nlinarith
    have hε₁_le1 : ε₁ ≤ 1 := hε₁_le.trans (inv_le_one_of_one_le₀ h8)
    have hpow5 : ε₁ ^ 5 ≤ 1 := pow_le_one₀ hε₁_pos.le hε₁_le1
    have h1 : (ℓ' : ℝ) ≤ 8 * (ℓ₁ : ℝ) ^ 2 := by
      have hℓ'R : (1 : ℝ) ≤ (ℓ' : ℝ) := Nat.one_le_cast.mpr hℓ'
      have hℓ₁R : (ℓ₁ : ℝ) = 4 * (ℓ' : ℝ) ^ 2 := by exact_mod_cast hℓ₁
      have hℓ'3 : (ℓ' : ℝ) ≤ (ℓ' : ℝ) ^ 4 := by
        nlinarith [sq_nonneg ((ℓ' : ℝ) - 1), mul_nonneg (Nat.cast_nonneg ℓ') (sq_nonneg (ℓ' : ℝ))]
      linarith [show 8 * (ℓ₁ : ℝ) ^ 2 = 128 * (ℓ' : ℝ) ^ 4 by rw [hℓ₁R]; ring]
    have hε₁_inv : ε₁ ≤ (ℓ' : ℝ)⁻¹ :=
      hε₁_le.trans (inv_anti₀ (Nat.cast_pos.mpr hℓ') h1)
    calc
      ε' = ε₁ ^ 5 * ε₁ := by rw [hε']; ring
      _ ≤ 1 * (ℓ' : ℝ)⁻¹ := mul_le_mul hpow5 hε₁_inv hε₁_pos.le zero_le_one
      _ = (ℓ' : ℝ)⁻¹ := one_mul _
  have hcard_ite : ∀ (q₁ q₂ : Prop) [Decidable q₁] [Decidable q₂] (P_tr : TriadGraph V),
      (#(if q₁ then if q₂ then supportedEdges H P_tr else ∅ else ∅) : ℝ) =
        if q₁ then (if q₂ then (supportedEdgeCount H P_tr : ℝ) else 0) else 0 := by
    intro q₁ q₂ _ _ P_tr
    split_ifs <;> simp [supportedEdgeCount_def]
  have hle_ite : ∀ (q₁ : Prop) [Decidable q₁] (P_tr : TriadGraph V),
      (if q₁ then (if triadDensity H P_tr < C * p then (supportedEdgeCount H P_tr : ℝ) else 0)
        else 0) ≤ C * p * if q₁ then (#(triadPaths P_tr) : ℝ) else 0 := by
    intro q₁ _ P_tr
    split_ifs with h1 h2
    · exact card_supportedEdges_lt_of_not_crowded H P_tr (not_le.mpr h2)
    · exact mul_nonneg (mul_nonneg hC_pos.le hp_pos.le) (Nat.cast_nonneg _)
    · rw [mul_zero]
  have hE_B_le : (#E_B : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
    have hpair_le : ∀ uv ∈ B,
        (#((Finset.univ : Finset (Fin (t * t') × Fin ℓ₁ × Fin ℓ₁)).biUnion fun kαβ ↦
          if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
            let P_tr := P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2
            if triadDensity H P_tr < C * p then supportedEdges H P_tr else ∅
          else ∅) : ℝ) ≤ C * p * (m' : ℝ) ^ 2 * (n : ℝ) := by
      intro uv huv
      have huv_ne : uv.1 ≠ uv.2 := ne_of_oldParent_ne (mem_filter.mp huv).2.1
      have h1 : (#((Finset.univ : Finset (Fin (t * t') × Fin ℓ₁ × Fin ℓ₁)).biUnion fun kαβ ↦
            if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
              let P_tr := P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2
              if triadDensity H P_tr < C * p then supportedEdges H P_tr else ∅
            else ∅) : ℝ) ≤
          ∑ kαβ : Fin (t * t') × Fin ℓ₁ × Fin ℓ₁,
            if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
              let P_tr := P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2
              if triadDensity H P_tr < C * p then (supportedEdgeCount H P_tr : ℝ) else 0
            else 0 := by
        refine (Nat.cast_le.mpr card_biUnion_le).trans_eq ?_
        rw [Nat.cast_sum]
        exact sum_congr rfl fun kαβ _ ↦ hcard_ite _ _ _
      have h2 :
          (∑ kαβ : Fin (t * t') × Fin ℓ₁ × Fin ℓ₁,
            if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
              let P_tr := P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2
              if triadDensity H P_tr < C * p then (supportedEdgeCount H P_tr : ℝ) else 0
            else 0) ≤
          C * p * ∑ kαβ : Fin (t * t') × Fin ℓ₁ × Fin ℓ₁,
            if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
              (#(triadPaths (P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2)) : ℝ)
            else 0 := by
        rw [mul_sum]
        exact sum_le_sum fun kαβ _ ↦ hle_ite _ _
      have h3 :
          (∑ kαβ : Fin (t * t') × Fin ℓ₁ × Fin ℓ₁,
            if uv.1 ≠ kαβ.1 ∧ uv.2 ≠ kαβ.1 then
              (#(triadPaths (P₁.triadOf uv.1 uv.2 kαβ.1 kαβ.2.1 kαβ.2.2)) : ℝ)
            else 0) ≤ (m' : ℝ) ^ 2 * (n : ℝ) := by
        have hnat := hpath_mass_ab huv_ne
        have hcast : ((∑ α : Fin ℓ₁, ∑ k : Fin (t * t'), ∑ β : Fin ℓ₁,
              if uv.1 ≠ k ∧ uv.2 ≠ k then
                #(triadPaths (P₁.triadOf uv.1 uv.2 k α β)) else 0 : ℕ) : ℝ) ≤
            (m' : ℝ) ^ 2 * (n : ℝ) := by
          exact_mod_cast hnat
        refine le_trans ?_ hcast
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [sum_comm]
        push_cast
        refine le_of_eq (sum_congr rfl fun k _ ↦ sum_congr rfl fun α _ ↦
          sum_congr rfl fun β _ ↦ ?_)
        split_ifs <;> simp
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3
        (mul_nonneg hC_pos.le hp_pos.le)).trans_eq (by ring)))
    have hE_B_sum : (#E_B : ℝ) ≤ (#B : ℝ) * (C * p * (m' : ℝ) ^ 2 * (n : ℝ)) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      exact (sum_le_sum hpair_le).trans_eq (by rw [sum_const, nsmul_eq_mul])
    calc
      (#E_B : ℝ) ≤ (#B : ℝ) * (C * p * (m' : ℝ) ^ 2 * (n : ℝ)) := hE_B_sum
      _ ≤ (ε' * ((t * t' : ℕ) : ℝ) ^ 2) * (C * p * (m' : ℝ) ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hR_irreg (by positivity)
      _ = C * ε' * (((t * t' : ℕ) : ℝ) ^ 2 * (m' : ℝ) ^ 2) * (p * (n : ℝ)) := by ring
      _ ≤ C * (ℓ' : ℝ)⁻¹ * (n : ℝ) ^ 2 * (p * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hε'_le_inv hC_pos.le) htm2_le
            (by positivity) (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
          have hC_sq : C * C = (ℓ' : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          rw [hn_p_eq, ← hC_sq]
          field_simp [hC_pos.ne']
  have hE_bad_le : (#E_bad : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
    have huv_le : ∀ uv ∈ reg2Pairs R ε',
        (#((badSlices R P₁ uv.1 uv.2).biUnion fun α ↦
          (Finset.univ : Finset (Fin (t * t') × Fin ℓ₁)).biUnion fun kβ ↦
            if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
              let P_tr := P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2
              if triadDensity H P_tr < C * p then supportedEdges H P_tr else ∅
            else ∅) : ℝ) ≤ C * p * (m' : ℝ) ^ 2 * (n : ℝ) / (ℓ' : ℝ) := by
      intro uv huv
      have h1 :
          (#((badSlices R P₁ uv.1 uv.2).biUnion fun α ↦
            (Finset.univ : Finset (Fin (t * t') × Fin ℓ₁)).biUnion fun kβ ↦
              if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
                let P_tr := P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2
                if triadDensity H P_tr < C * p then supportedEdges H P_tr else ∅
              else ∅) : ℝ) ≤
          ∑ α ∈ badSlices R P₁ uv.1 uv.2,
            ∑ kβ : Fin (t * t') × Fin ℓ₁,
              if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
                let P_tr := P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2
                if triadDensity H P_tr < C * p then (supportedEdgeCount H P_tr : ℝ) else 0
              else 0 := by
        refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        refine sum_le_sum fun α _ ↦ (Nat.cast_le.mpr card_biUnion_le).trans_eq ?_
        rw [Nat.cast_sum]
        exact sum_congr rfl fun kβ _ ↦ hcard_ite _ _ _
      have h2 :
          (∑ α ∈ badSlices R P₁ uv.1 uv.2,
            ∑ kβ : Fin (t * t') × Fin ℓ₁,
              if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
                let P_tr := P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2
                if triadDensity H P_tr < C * p then (supportedEdgeCount H P_tr : ℝ) else 0
              else 0) ≤
          C * p * ∑ α ∈ badSlices R P₁ uv.1 uv.2,
            ((bipEdgeCount (P₁.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) * n : ℕ) :
              ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun α _ ↦ ?_
        have hstep :
            (∑ kβ : Fin (t * t') × Fin ℓ₁,
              if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
                let P_tr := P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2
                if triadDensity H P_tr < C * p then (supportedEdgeCount H P_tr : ℝ) else 0
              else 0) ≤
            C * p * ∑ kβ : Fin (t * t') × Fin ℓ₁,
              if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
                (#(triadPaths (P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2)) : ℝ)
              else 0 := by
          rw [mul_sum]
          exact sum_le_sum fun kβ _ ↦ hle_ite _ _
        have hslice := hpath_mass_slice uv.1 uv.2 α
        have hsliceR :
            (∑ kβ : Fin (t * t') × Fin ℓ₁,
              if uv.1 ≠ kβ.1 ∧ uv.2 ≠ kβ.1 then
                (#(triadPaths (P₁.triadOf uv.1 uv.2 kβ.1 α kβ.2)) : ℝ)
              else 0) ≤
            ((bipEdgeCount (P₁.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) * n : ℕ) :
              ℝ) := by
          have hcast : ((∑ k : Fin (t * t'), ∑ β : Fin ℓ₁,
                if uv.1 ≠ k ∧ uv.2 ≠ k then
                  #(triadPaths (P₁.triadOf uv.1 uv.2 k α β)) else 0 : ℕ) : ℝ) ≤
              ((bipEdgeCount (P₁.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) * n : ℕ) :
                ℝ) :=
            Nat.cast_le.mpr hslice
          refine le_trans ?_ hcast
          rw [Fintype.sum_prod_type]
          push_cast
          refine le_of_eq (sum_congr rfl fun k _ ↦ sum_congr rfl fun β _ ↦ ?_)
          split_ifs <;> simp
        exact hstep.trans (mul_le_mul_of_nonneg_left hsliceR (mul_nonneg hC_pos.le hp_pos.le))
      have hbad := hP₁_bad uv.1 uv.2 huv
      calc
        (#((badSlices R P₁ uv.1 uv.2).biUnion _) : ℝ)
          ≤ C * p * ∑ α ∈ badSlices R P₁ uv.1 uv.2,
              ((bipEdgeCount (P₁.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) * n : ℕ) :
                ℝ) :=
            h1.trans h2
        _ = C * p * (n : ℝ) * ∑ α ∈ badSlices R P₁ uv.1 uv.2,
              (bipEdgeCount (P₁.pairGraph uv.1 uv.2 α) (R.part uv.1) (R.part uv.2) : ℝ) := by
            push_cast [← sum_mul]; ring
        _ ≤ C * p * (n : ℝ) * ((m' : ℝ) ^ 2 / (ℓ' : ℝ)) :=
            mul_le_mul_of_nonneg_left hbad (by positivity)
        _ = C * p * (m' : ℝ) ^ 2 * (n : ℝ) / (ℓ' : ℝ) := by ring
    have hE_bad_sum : (#E_bad : ℝ) ≤
        ∑ _uv ∈ reg2Pairs R ε', C * p * (m' : ℝ) ^ 2 * (n : ℝ) / (ℓ' : ℝ) := by
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      exact sum_le_sum huv_le
    calc
      (#E_bad : ℝ)
        ≤ ∑ _uv ∈ reg2Pairs R ε', C * p * (m' : ℝ) ^ 2 * (n : ℝ) / (ℓ' : ℝ) := hE_bad_sum
      _ ≤ ∑ _uv : Fin (t * t') × Fin (t * t'),
            C * p * (m' : ℝ) ^ 2 * (n : ℝ) / (ℓ' : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
      _ = (C * p * (n : ℝ) / (ℓ' : ℝ)) *
            ∑ _uv : Fin (t * t') × Fin (t * t'), (m' : ℝ) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (C * p * (n : ℝ) / (ℓ' : ℝ)) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_m2_le (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
          have hC_sq : C * C = (ℓ' : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          rw [hn_p_eq, ← hC_sq]
          field_simp [hC_pos.ne']
  have hcard_union :
      (#((crossingHypergraph H P).edges \ (goodHypergraph H P R P₁ ε').edges) : ℝ) ≤
        (#E_cr : ℝ) + (#E_W₀ : ℝ) + (#E_B : ℝ) + (#E_bad : ℝ) := by
    have h1 := card_le_card hsub_union
    have h2 := h1.trans (card_union_le _ _)
    have h3 := h2.trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h4 := h3.trans (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _)
    exact_mod_cast h4
  calc
    (#((crossingHypergraph H P).edges \ (goodHypergraph H P R P₁ ε').edges) : ℝ)
      ≤ (#E_cr : ℝ) + (#E_W₀ : ℝ) + (#E_B : ℝ) + (#E_bad : ℝ) := hcard_union
    _ ≤ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) / C + (n : ℝ) ^ ((5 : ℝ) / 2) / C +
          (n : ℝ) ^ ((5 : ℝ) / 2) / C + (n : ℝ) ^ ((5 : ℝ) / 2) / C := by
        exact add_le_add (add_le_add (add_le_add hE_cr_le hE_W₀_le) hE_B_le) hE_bad_le
    _ = 5 * (n : ℝ) ^ ((5 : ℝ) / 2) / C := by ring

end CrossingAndGoodHypergraph

/-! ### 2. Index Increment Lemma (Lemma 6.2) -/

section IndexIncrement

private def triadQuints (t ℓ : ℕ) : Finset (Quintuple t ℓ) :=
  (Finset.univ : Finset (Quintuple t ℓ)).filter
    fun q ↦ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1

private lemma mem_triadQuints_iff {t ℓ : ℕ} {q : Quintuple t ℓ} :
    q ∈ triadQuints t ℓ ↔ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 := by
  simp only [triadQuints, mem_filter, mem_univ, true_and]

private lemma triadDensity_div_mul_card_triadPaths_local {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (P : TriadGraph V) (p : ℝ) :
    (triadDensity H P / p) * (#(triadPaths P) : ℝ) = (supportedEdgeCount H P : ℝ) / p := by
  rw [triadDensity_def]
  by_cases h0 : #(triadPaths P) = 0
  · have he0 : supportedEdgeCount H P = 0 :=
      Nat.eq_zero_of_le_zero ((supportedEdgeCount_le_card_triadPaths H P).trans_eq h0)
    simp only [h0, he0, Nat.cast_zero, zero_div, mul_zero]
  · have hpos : (#(triadPaths P) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [div_right_comm, div_mul_cancel₀ _ hpos]

private lemma partitionIndex_mono_edges {V : Type*} [Fintype V] [DecidableEq V] {t ℓ : ℕ}
    {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p) {H₁ H₂ : UniformHypergraph 3 V}
    (hsub : H₁.edges ⊆ H₂.edges) (P : VertexPairPartition V t ℓ) :
    partitionIndex D p H₁ P ≤ partitionIndex D p H₂ P := by
  rw [partitionIndex_def, partitionIndex_def]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _)) (by positivity)
  refine scottPhi_mono hD (div_nonneg (triadDensity_nonneg _ _) hp.le) ?_
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [triadDensity_def, triadDensity_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (supportedEdgeCount_mono_edges hsub _)) (Nat.cast_nonneg _)

private lemma isGoodFinePair_symm {V : Type*} {t t' ℓ' ℓ₁ : ℕ}
    {R : VertexPairPartition V (t * t') ℓ'} {P₁ : VertexPairPartition V (t * t') ℓ₁} {ε' : ℝ}
    (hR_sym : ∀ u v α, R.pairGraph u v α = R.pairGraph v u α)
    (hP₁_sym : ∀ u v α, P₁.pairGraph u v α = P₁.pairGraph v u α)
    {u v : Fin (t * t')} {x y : V} (h : IsGoodFinePair R P₁ ε' u v x y) :
    IsGoodFinePair R P₁ ε' v u y x := by
  rcases h with ⟨hpar, hreg2, α, hbad, hadj⟩
  refine ⟨hpar.symm, (swap_mem_reg2Pairs_iff hR_sym u v).mpr hreg2, α, ?_, ?_⟩
  · rwa [← badSlices_comm (hR_sym u v) (hP₁_sym u v)]
  · rw [← hP₁_sym u v α]; exact hadj.symm

private lemma exists_pairGraph_adj_of_equitable {V : Type*} [Fintype V] {t₁ ℓ₁ m' : ℕ}
    {τ₁ ε₁ : ℝ} {P₁ : VertexPairPartition V t₁ ℓ₁}
    (hP₁ : IsEquitablePartition τ₁ ε₁ P₁) (hε₁ : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹)
    (hm' : 1 ≤ m') (hcard : ∀ u : Fin t₁, #(P₁.part u) = m')
    {u v : Fin t₁} (huv : u ≠ v) (α : Fin ℓ₁) :
    ∃ x ∈ P₁.part u, ∃ y ∈ P₁.part v, (P₁.pairGraph u v α).Adj x y := by
  classical
  rcases isEquitablePartition_iff.mp hP₁ with ⟨hpair, _, hreg⟩
  have hℓ₁ : 1 ≤ ℓ₁ := (isPairPartition_iff.mp hpair).2.2.1
  have hℓ₁_pos : (0 : ℝ) < (ℓ₁ : ℝ) := Nat.cast_pos.mpr hℓ₁
  have hℓ₁_lt : (ℓ₁ : ℝ) < 8 * (ℓ₁ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (ℓ₁ : ℝ) := Nat.one_le_cast.mpr hℓ₁
    nlinarith
  have hε₁_lt : ε₁ < 1 / (ℓ₁ : ℝ) := by
    refine hε₁.trans_lt ?_
    rw [← one_div]
    exact one_div_lt_one_div_of_lt hℓ₁_pos hℓ₁_lt
  have hreg_uv := (abs_le.mp (isBipartiteRegular_iff.mp (hreg u v huv α)
    (P₁.part u) Subset.rfl (P₁.part v) Subset.rfl)).1
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  rw [hcard u, hcard v] at hreg_uv
  have hcnt_pos : 0 < (bipEdgeCount (P₁.pairGraph u v α) (P₁.part u) (P₁.part v) : ℝ) := by
    have hgap : 0 < (1 / (ℓ₁ : ℝ) - ε₁) * (m' : ℝ) * (m' : ℝ) :=
      mul_pos (mul_pos (sub_pos.mpr hε₁_lt) hm'_pos) hm'_pos
    linarith
  have hnat_pos : 0 < bipEdgeCount (P₁.pairGraph u v α) (P₁.part u) (P₁.part v) :=
    Nat.cast_pos.mp hcnt_pos
  rw [bipEdgeCount_def, card_pos] at hnat_pos
  rcases hnat_pos with ⟨⟨x, y⟩, hxy⟩
  rcases mem_filter.mp hxy with ⟨hprod, hadj⟩
  rcases mem_product.mp hprod with ⟨hx, hy⟩
  exact ⟨x, hx, y, hy, hadj⟩

private lemma partitionIndex_HQ_sub_Hprime {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ' : ℕ} {τ D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p) (hn : 0 < Fintype.card V)
    (H : UniformHypergraph 3 V) {P : VertexPairPartition V t ℓ'}
    (Q : VertexPairPartition V t ℓ') (hQ_part : Q.part = P.part) (hQ : IsPairPartition τ Q)
    (H' : UniformHypergraph 3 V) (hH'_sub : H'.edges ⊆ (crossingHypergraph H P).edges) :
    partitionIndex D p H Q -
        4 * D * (#((crossingHypergraph H P).edges \ H'.edges) : ℝ) /
          (p * (Fintype.card V : ℝ) ^ 3) ≤
      partitionIndex D p H' Q := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hn
  let HQ := crossingHypergraph H P
  let H'' : UniformHypergraph 3 V :=
    { edges := HQ.edges \ H'.edges
      edge_card e he := HQ.edge_card e (mem_sdiff.mp he).1 }
  have hHQ_eq : ∀ q ∈ triadQuints t ℓ',
      supportedEdges H (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
        supportedEdges HQ (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    intro q hq
    rcases mem_triadQuints_iff.mp hq with ⟨hij, hik, hjk⟩
    ext e
    simp only [mem_supportedEdges_iff, HQ, mem_crossingHypergraph_edges_iff]
    constructor
    · rintro ⟨heH, x, y, z, htr, hset⟩
      rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, _⟩
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z, hQ_part] at hx hy hz
      exact ⟨⟨heH, q.1, q.2.1, q.2.2.1, hij, hik, hjk, x, hx, y, hy, z, hz, hset⟩,
        x, y, z, htr, hset⟩
    · rintro ⟨⟨heH, _⟩, x, y, z, htr, hset⟩
      exact ⟨heH, x, y, z, htr, hset⟩
  have hsupp_split : ∀ q ∈ triadQuints t ℓ',
      supportedEdgeCount H (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
        supportedEdgeCount H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) +
          supportedEdgeCount H'' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    intro q hq
    set Q_tr := Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have hunion : supportedEdges HQ Q_tr = supportedEdges H' Q_tr ∪ supportedEdges H'' Q_tr := by
      ext e
      simp only [mem_union, mem_supportedEdges_iff, H'']
      constructor
      · rintro ⟨heHQ, hex⟩
        by_cases he' : e ∈ H'.edges
        · exact Or.inl ⟨he', hex⟩
        · exact Or.inr ⟨mem_sdiff.mpr ⟨heHQ, he'⟩, hex⟩
      · rintro (⟨he', hex⟩ | ⟨he'', hex⟩)
        · exact ⟨hH'_sub he', hex⟩
        · exact ⟨(mem_sdiff.mp he'').1, hex⟩
    have hdisj : Disjoint (supportedEdges H' Q_tr) (supportedEdges H'' Q_tr) := by
      rw [disjoint_left]
      intro e h1 h2
      exact (mem_sdiff.mp (mem_supportedEdges_iff.mp h2).1).2 (mem_supportedEdges_iff.mp h1).1
    rw [supportedEdgeCount_def, hHQ_eq q hq, hunion, card_union_of_disjoint hdisj,
      supportedEdgeCount_def, supportedEdgeCount_def]
  have hterm_lip : ∀ q ∈ triadQuints t ℓ',
      scottPhi D (triadDensity H (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
          (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) -
        scottPhi D (triadDensity H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
          (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
        (4 * D / p) *
          (supportedEdgeCount H'' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) := by
    intro q hq
    set Q_tr := Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have hd_eq : triadDensity H Q_tr = triadDensity H' Q_tr + triadDensity H'' Q_tr := by
      rw [triadDensity_def, triadDensity_def, triadDensity_def, hsupp_split q hq, Nat.cast_add,
        add_div]
    have hx_le : triadDensity H' Q_tr / p ≤ triadDensity H Q_tr / p := by
      rw [hd_eq, add_div]
      exact le_add_of_nonneg_right (div_nonneg (triadDensity_nonneg _ _) hp.le)
    have hdiff_eq :
        triadDensity H Q_tr / p - triadDensity H' Q_tr / p = triadDensity H'' Q_tr / p := by
      rw [hd_eq, add_div]; ring
    have hlip := scottPhi_sub_le_lipschitz hD (div_nonneg (triadDensity_nonneg _ _) hp.le) hx_le
    rw [hdiff_eq] at hlip
    calc
      scottPhi D (triadDensity H Q_tr / p) * (#(triadPaths Q_tr) : ℝ) -
          scottPhi D (triadDensity H' Q_tr / p) * (#(triadPaths Q_tr) : ℝ)
        = (scottPhi D (triadDensity H Q_tr / p) - scottPhi D (triadDensity H' Q_tr / p)) *
            (#(triadPaths Q_tr) : ℝ) := by ring
      _ ≤ (4 * D * (triadDensity H'' Q_tr / p)) * (#(triadPaths Q_tr) : ℝ) :=
            mul_le_mul_of_nonneg_right hlip (Nat.cast_nonneg _)
      _ = 4 * D * ((triadDensity H'' Q_tr / p) * (#(triadPaths Q_tr) : ℝ)) := by ring
      _ = 4 * D * ((supportedEdgeCount H'' Q_tr : ℝ) / p) := by
            rw [triadDensity_div_mul_card_triadPaths_local]
      _ = (4 * D / p) * (supportedEdgeCount H'' Q_tr : ℝ) := by ring
  have hsum_H'' :
      (∑ q ∈ triadQuints t ℓ',
        (supportedEdgeCount H'' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) ≤
        6 * (#H''.edges : ℝ) := by
    exact_mod_cast sum_supportedEdgeCount_le_six_mul_edges H'' hQ
  have hdiff_ind :
      partitionIndex D p H Q - partitionIndex D p H' Q ≤
        4 * D * (#H''.edges : ℝ) / (p * n ^ 3) := by
    rw [partitionIndex_def, partitionIndex_def]
    change (1 / (6 * n ^ 3)) * ∑ q ∈ triadQuints t ℓ', _ -
        (1 / (6 * n ^ 3)) * ∑ q ∈ triadQuints t ℓ', _ ≤ _
    rw [← mul_sub, ← sum_sub_distrib]
    calc
      (1 / (6 * n ^ 3)) * ∑ q ∈ triadQuints t ℓ',
          (scottPhi D (triadDensity H (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
              (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) -
            scottPhi D (triadDensity H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
              (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ))
        ≤ (1 / (6 * n ^ 3)) * ∑ q ∈ triadQuints t ℓ',
            (4 * D / p) *
              (supportedEdgeCount H'' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm_lip) (by positivity)
      _ = (1 / (6 * n ^ 3)) * ((4 * D / p) * ∑ q ∈ triadQuints t ℓ',
            (supportedEdgeCount H'' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) := by
          rw [← mul_sum]
      _ ≤ (1 / (6 * n ^ 3)) * ((4 * D / p) * (6 * (#H''.edges : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_H'' (by positivity))
            (by positivity)
      _ = 4 * D * (#H''.edges : ℝ) / (p * n ^ 3) := by
          field_simp [hp.ne', hn_pos.ne']
  linarith

private lemma partitionIndex_Hprime_Q_le_P1 {V : Type*} [Fintype V] [DecidableEq V]
    {t t' ℓ ℓ' ℓ₁ m' : ℕ} {τ τ₁ ε₁ ε' D p : ℝ}
    (hD : 0 ≤ D) (hp : 0 < p) (hm' : 1 ≤ m')
    (hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹)
    (H : UniformHypergraph 3 V)
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {W : Fin t → Fin t' → Finset V}
    {Q : VertexPairPartition V t ℓ'} (hQ : IsPairPartition τ Q) (hQ_part : Q.part = P.part)
    {R : VertexPairPartition V (t * t') ℓ'} (hR : IsPairPartition τ₁ R)
    (hR_part : ∀ u : Fin (t * t'), R.part u = W (oldParent u) (fineSubindex u))
    (hW_sub : ∀ i : Fin t, ∀ j : Fin t', W i j ⊆ P.part i)
    (hR_sub_Q : ∀ u v : Fin (t * t'), oldParent u ≠ oldParent v → ∀ α : Fin ℓ',
      R.pairGraph u v α ≤ Q.pairGraph (oldParent u) (oldParent v) α)
    {P₁ : VertexPairPartition V (t * t') ℓ₁} (hP₁_part : P₁.part = R.part)
    (hP₁_eq : IsEquitablePartition τ₁ ε₁ P₁)
    (hR_card : ∀ u : Fin (t * t'), #(R.part u) = m') :
    partitionIndex D p (goodHypergraph H P R P₁ ε') Q ≤
      partitionIndex D p (goodHypergraph H P R P₁ ε') P₁ := by
  classical
  set H' := goodHypergraph H P R P₁ ε'
  have hQ_disj := (isPairPartition_iff.mp hQ).2.2.2.2.1
  have hQ_pair_disj := (isPairPartition_iff.mp hQ).2.2.2.2.2.2.2.2.2.2.1
  have hR_pair_disj := (isPairPartition_iff.mp hR).2.2.2.2.2.2.2.2.2.2.1
  have hR_sym := (isPairPartition_iff.mp hR).2.2.2.2.2.2.2.2.1
  have hP₁_part_eq := hP₁_eq.isPairPartition
  have hP₁_disj := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.1
  have hP₁_sym := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.2.2.2.2.1
  have hP₁_pair_disj := (isPairPartition_iff.mp hP₁_part_eq).2.2.2.2.2.2.2.2.2.2.1
  have hP_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  have hP₁_card : ∀ u : Fin (t * t'), #(P₁.part u) = m' := fun u ↦ by
    rw [hP₁_part, hR_card]
  have hsub_P : ∀ u : Fin (t * t'), P₁.part u ⊆ P.part (oldParent u) := fun u ↦ by
    rw [hP₁_part, hR_part]
    exact hW_sub (oldParent u) (fineSubindex u)
  let S : Quintuple t ℓ' → Finset (Quintuple (t * t') ℓ₁) := fun q ↦
    (triadQuints (t * t') ℓ₁).filter fun q' ↦
      oldParent q'.1 = q.1 ∧ oldParent q'.2.1 = q.2.1 ∧ oldParent q'.2.2.1 = q.2.2.1 ∧
      (∀ x ∈ P₁.part q'.1, ∀ y ∈ P₁.part q'.2.1,
        (P₁.pairGraph q'.1 q'.2.1 q'.2.2.2.1).Adj x y →
          (R.pairGraph q'.1 q'.2.1 q.2.2.2.1).Adj x y) ∧
      (∀ y ∈ P₁.part q'.2.1, ∀ z ∈ P₁.part q'.2.2.1,
        (P₁.pairGraph q'.2.1 q'.2.2.1 q'.2.2.2.2).Adj y z →
          (R.pairGraph q'.2.1 q'.2.2.1 q.2.2.2.2).Adj y z)
  have hS_disj : (triadQuints t ℓ' : Set (Quintuple t ℓ')).PairwiseDisjoint S := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro q' h1 h2
    rcases mem_filter.mp h1 with ⟨hq't, ho1, ho2, ho3, hL1, hR1⟩
    rcases mem_filter.mp h2 with ⟨_, ho1', ho2', ho3', hL2, hR2⟩
    rcases mem_triadQuints_iff.mp hq't with ⟨huv, _, hvw⟩
    have h1_eq : q₁.1 = q₂.1 := ho1.symm.trans ho1'
    have h2_eq : q₁.2.1 = q₂.2.1 := ho2.symm.trans ho2'
    have h3_eq : q₁.2.2.1 = q₂.2.2.1 := ho3.symm.trans ho3'
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      exists_pairGraph_adj_of_equitable hP₁_eq hε₁_le hm' hP₁_card huv q'.2.2.2.1
    have hα_eq : q₁.2.2.2.1 = q₂.2.2.2.1 := by
      by_contra hα_ne
      exact (hR_pair_disj q'.1 q'.2.1 huv hα_ne).le_bot ⟨hL1 x hx y hy hxy, hL2 x hx y hy hxy⟩
    obtain ⟨y', hy', z', hz', hyz⟩ :=
      exists_pairGraph_adj_of_equitable hP₁_eq hε₁_le hm' hP₁_card hvw q'.2.2.2.2
    have hβ_eq : q₁.2.2.2.2 = q₂.2.2.2.2 := by
      by_contra hβ_ne
      exact (hR_pair_disj q'.2.1 q'.2.2.1 hvw hβ_ne).le_bot
        ⟨hR1 y' hy' z' hz' hyz, hR2 y' hy' z' hz' hyz⟩
    rcases q₁ with ⟨a₁, b₁, c₁, α₁, β₁⟩
    rcases q₂ with ⟨a₂, b₂, c₂, α₂, β₂⟩
    dsimp only at h1_eq h2_eq h3_eq hα_eq hβ_eq
    subst h1_eq; subst h2_eq; subst h3_eq; subst hα_eq; subst hβ_eq
    exact hne rfl
  have hS_sub : ∀ q ∈ triadQuints t ℓ', S q ⊆ triadQuints (t * t') ℓ₁ := by
    intro q _; exact filter_subset _ _
  have hcell_sub : ∀ q ∈ triadQuints t ℓ', ∀ q' ∈ S q,
      triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) ⊆
        triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    intro q hq q' hq' tr htr
    rcases mem_triadQuints_iff.mp hq with ⟨hij, _, hjk⟩
    rcases mem_filter.mp hq' with ⟨_, ho1, ho2, ho3, hL, hR⟩
    rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, hLtr, hRtr⟩
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
      VertexPairPartition.triadOf_rightGraph] at hx hy hz hLtr hRtr
    refine mem_triadPaths_iff.mpr ?_
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
      VertexPairPartition.triadOf_rightGraph]
    refine ⟨hQ_part ▸ ho1 ▸ hsub_P q'.1 hx, hQ_part ▸ ho2 ▸ hsub_P q'.2.1 hy,
      hQ_part ▸ ho3 ▸ hsub_P q'.2.2.1 hz, ?_, ?_⟩
    · have h1 := hR_sub_Q q'.1 q'.2.1 (ho1 ▸ ho2 ▸ hij) q.2.2.2.1 (hL tr.1 hx tr.2.1 hy hLtr)
      rwa [ho1, ho2] at h1
    · have h2 := hR_sub_Q q'.2.1 q'.2.2.1 (ho2 ▸ ho3 ▸ hjk) q.2.2.2.2
        (hR tr.2.1 hy tr.2.2 hz hRtr)
      rwa [ho2, ho3] at h2
  have hcell_disj : ∀ q ∈ triadQuints t ℓ',
      ((S q : Set (Quintuple (t * t') ℓ₁))).PairwiseDisjoint
        fun q' ↦ triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) := by
    intro q hq q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, disjoint_left]
    intro tr h1 h2
    rcases mem_filter.mp hq₁ with ⟨hq₁t, _⟩
    rcases mem_triadQuints_iff.mp hq₁t with ⟨huv1, _, hvw1⟩
    rcases mem_triadPaths_iff.mp h1 with ⟨hx1, hy1, hz1, hL1, hR1⟩
    rcases mem_triadPaths_iff.mp h2 with ⟨hx2, hy2, hz2, hL2, hR2⟩
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
      VertexPairPartition.triadOf_rightGraph] at hx1 hy1 hz1 hL1 hR1 hx2 hy2 hz2 hL2 hR2
    have h1_eq : q₁.1 = q₂.1 := by_contra fun h ↦ disjoint_left.mp (hP₁_disj h) hx1 hx2
    have h2_eq : q₁.2.1 = q₂.2.1 := by_contra fun h ↦ disjoint_left.mp (hP₁_disj h) hy1 hy2
    have h3_eq : q₁.2.2.1 = q₂.2.2.1 := by_contra fun h ↦ disjoint_left.mp (hP₁_disj h) hz1 hz2
    have hα_eq : q₁.2.2.2.1 = q₂.2.2.2.1 := by
      by_contra hα
      exact (hP₁_pair_disj q₁.1 q₁.2.1 huv1 hα).le_bot
        ⟨hL1, h1_eq ▸ h2_eq ▸ hL2⟩
    have hβ_eq : q₁.2.2.2.2 = q₂.2.2.2.2 := by
      by_contra hβ
      exact (hP₁_pair_disj q₁.2.1 q₁.2.2.1 hvw1 hβ).le_bot
        ⟨hR1, h2_eq ▸ h3_eq ▸ hR2⟩
    rcases q₁ with ⟨a₁, b₁, c₁, α₁, β₁⟩
    rcases q₂ with ⟨a₂, b₂, c₂, α₂, β₂⟩
    dsimp only at h1_eq h2_eq h3_eq hα_eq hβ_eq
    subst h1_eq; subst h2_eq; subst h3_eq; subst hα_eq; subst hβ_eq
    exact hne rfl
  have hQ_sum_edges : ∀ q ∈ triadQuints t ℓ',
      (supportedEdgeCount H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) ≤
        ∑ q' ∈ S q,
          (supportedEdgeCount H' (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) : ℝ) := by
    intro q hq
    rcases mem_triadQuints_iff.mp hq with ⟨hij, hik, hjk⟩
    have hsub_edges :
        supportedEdges H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ⊆
          (S q).biUnion fun q' ↦
            supportedEdges H' (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) := by
      intro e he
      rcases mem_supportedEdges_iff.mp he with ⟨heH', x, y, z, htr, hxyz⟩
      rcases mem_triadPaths_iff.mp htr with ⟨hxQ, hyQ, hzQ, hL_Q, hR_Q⟩
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
        VertexPairPartition.triadOf_rightGraph, hQ_part] at hxQ hyQ hzQ hL_Q hR_Q
      rcases mem_goodHypergraph_edges_iff.mp heH' with
        ⟨_, u₀, v₀, w₀, huv₀, huw₀, hvw₀, a, ha, b, hb, c, hc, habc, hg_ab, hg_ac, hg_bc⟩
      have he_mem : ∀ s : V, s ∈ e → s ∈ ({a, b, c} : Finset V) := fun s hs ↦ by
        rw [habc]; exact hs
      have hx_in : x ∈ ({a, b, c} : Finset V) :=
        he_mem x (hxyz ▸ mem_insert_self _ _)
      have hy_in : y ∈ ({a, b, c} : Finset V) :=
        he_mem y (hxyz ▸ mem_insert_of_mem (mem_insert_self _ _))
      have hz_in : z ∈ ({a, b, c} : Finset V) :=
        he_mem z (hxyz ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have h_tag : ∀ (s : V) (i₀ : Fin t), s ∈ P.part i₀ → s ∈ ({a, b, c} : Finset V) →
          (s = a ∧ oldParent u₀ = i₀ ∧ s ∈ P₁.part u₀) ∨
          (s = b ∧ oldParent v₀ = i₀ ∧ s ∈ P₁.part v₀) ∨
          (s = c ∧ oldParent w₀ = i₀ ∧ s ∈ P₁.part w₀) := by
        intro s i₀ hs hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact Or.inl ⟨rfl,
            by_contra fun hne ↦ disjoint_left.mp (hP_disj hne) (hsub_P u₀ ha) hs, ha⟩
        · exact Or.inr (Or.inl ⟨rfl, by_contra fun hne ↦
            disjoint_left.mp (hP_disj hne) (hsub_P v₀ hb) hs, hb⟩)
        · exact Or.inr (Or.inr ⟨rfl, by_contra fun hne ↦
            disjoint_left.mp (hP_disj hne) (hsub_P w₀ hc) hs, hc⟩)
      have h_good_pair : ∀ (s₁ s₂ : V) (i₁ i₂ : Fin t) (α₀ : Fin ℓ'),
          i₁ ≠ i₂ → s₁ ∈ P.part i₁ → s₂ ∈ P.part i₂ →
          s₁ ∈ ({a, b, c} : Finset V) → s₂ ∈ ({a, b, c} : Finset V) →
          (Q.pairGraph i₁ i₂ α₀).Adj s₁ s₂ →
          ∃ u₁ u₂ : Fin (t * t'),
            oldParent u₁ = i₁ ∧ oldParent u₂ = i₂ ∧ s₁ ∈ P₁.part u₁ ∧ s₂ ∈ P₁.part u₂ ∧
            ∃ θ : Fin ℓ₁,
              (P₁.pairGraph u₁ u₂ θ).Adj s₁ s₂ ∧
              (∀ p₁ ∈ P₁.part u₁, ∀ p₂ ∈ P₁.part u₂,
                (P₁.pairGraph u₁ u₂ θ).Adj p₁ p₂ → (R.pairGraph u₁ u₂ α₀).Adj p₁ p₂) := by
        intro s₁ s₂ i₁ i₂ α₀ hi₁₂ hs₁ hs₂ hm₁ hm₂ hadjQ
        have hg12 : ∃ u₁ u₂, oldParent u₁ = i₁ ∧ oldParent u₂ = i₂ ∧
            s₁ ∈ P₁.part u₁ ∧ s₂ ∈ P₁.part u₂ ∧ IsGoodFinePair R P₁ ε' u₁ u₂ s₁ s₂ := by
          rcases h_tag s₁ i₁ hs₁ hm₁ with ⟨rfl, ho1, hs1⟩ | ⟨rfl, ho1, hs1⟩ | ⟨rfl, ho1, hs1⟩ <;>
          rcases h_tag s₂ i₂ hs₂ hm₂ with ⟨h2, ho2, hs2⟩ | ⟨h2, ho2, hs2⟩ | ⟨h2, ho2, hs2⟩
          · subst h2; exact absurd (ho1.symm.trans ho2) hi₁₂
          · subst h2; exact ⟨u₀, v₀, ho1, ho2, hs1, hs2, hg_ab⟩
          · subst h2; exact ⟨u₀, w₀, ho1, ho2, hs1, hs2, hg_ac⟩
          · subst h2; exact ⟨v₀, u₀, ho1, ho2, hs1, hs2, isGoodFinePair_symm hR_sym hP₁_sym hg_ab⟩
          · subst h2; exact absurd (ho1.symm.trans ho2) hi₁₂
          · subst h2; exact ⟨v₀, w₀, ho1, ho2, hs1, hs2, hg_bc⟩
          · subst h2; exact ⟨w₀, u₀, ho1, ho2, hs1, hs2, isGoodFinePair_symm hR_sym hP₁_sym hg_ac⟩
          · subst h2; exact ⟨w₀, v₀, ho1, ho2, hs1, hs2, isGoodFinePair_symm hR_sym hP₁_sym hg_bc⟩
          · subst h2; exact absurd (ho1.symm.trans ho2) hi₁₂
        rcases hg12 with ⟨u₁, u₂, ho1, ho2, hs1, hs2, _, _, θ, hnbad, hadjθ⟩
        rw [mem_badSlices_iff, not_not] at hnbad
        rcases hnbad with ⟨β₀, hβ₀⟩
        have hβ_eq : β₀ = α₀ := by
          have hR_adj := hβ₀ s₁ (hP₁_part ▸ hs1) s₂ (hP₁_part ▸ hs2) hadjθ
          have hQ_adj := hR_sub_Q u₁ u₂ (ho1 ▸ ho2 ▸ hi₁₂) β₀ hR_adj
          rw [ho1, ho2] at hQ_adj
          by_contra hne
          exact (hQ_pair_disj i₁ i₂ hi₁₂ hne).le_bot ⟨hQ_adj, hadjQ⟩
        subst hβ_eq
        refine ⟨u₁, u₂, ho1, ho2, hs1, hs2, θ, hadjθ, fun p₁ hp₁ p₂ hp₂ hp ↦
          hβ₀ p₁ (hP₁_part ▸ hp₁) p₂ (hP₁_part ▸ hp₂) hp⟩
      obtain ⟨ux, uy, hox1, hoy1, hxp, hyp, θ₁, hL_P₁, hL_sub⟩ :=
        h_good_pair x y q.1 q.2.1 q.2.2.2.1 hij hxQ hyQ hx_in hy_in hL_Q
      obtain ⟨uy', uz, hoy2, hoz1, hyp', hzp, θ₂, hR_P₁, hR_sub⟩ :=
        h_good_pair y z q.2.1 q.2.2.1 q.2.2.2.2 hjk hyQ hzQ hy_in hz_in hR_Q
      have huy_eq : uy = uy' := by
        by_contra hne; exact disjoint_left.mp (hP₁_disj hne) hyp hyp'
      subst huy_eq
      have hux_uz : oldParent ux ≠ oldParent uz := hox1 ▸ hoz1 ▸ hik
      have hux_uy : ux ≠ uy := ne_of_oldParent_ne (hox1 ▸ hoy1 ▸ hij)
      have hux_uz' : ux ≠ uz := ne_of_oldParent_ne hux_uz
      have huy_uz : uy ≠ uz := ne_of_oldParent_ne (hoy1 ▸ hoz1 ▸ hjk)
      refine mem_biUnion.mpr ⟨(ux, uy, uz, θ₁, θ₂), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_triadQuints_iff.mpr ⟨hux_uy, hux_uz', huy_uz⟩,
          hox1, hoy1, hoz1, hL_sub, hR_sub⟩
      · exact mem_supportedEdges_triadOf heH' hxp hyp hzp hL_P₁ hR_P₁ hxyz
    have hnat : supportedEdgeCount H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤
        ∑ q' ∈ S q,
          supportedEdgeCount H' (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) := by
      rw [supportedEdgeCount_def]
      refine (card_le_card hsub_edges).trans (card_biUnion_le.trans (le_of_eq ?_))
      exact sum_congr rfl fun q' _ ↦ (supportedEdgeCount_def _ _).symm
    exact_mod_cast hnat
  have hterm_jensen : ∀ q ∈ triadQuints t ℓ',
      scottPhi D (triadDensity H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
          (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
        ∑ q' ∈ S q,
          scottPhi D (triadDensity H' (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) / p) *
            (#(triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) : ℝ) := by
    intro q hq
    set Q_tr := Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    let w : Quintuple (t * t') ℓ₁ → ℝ := fun q' ↦
      (#(triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) : ℝ)
    let e_fn : Quintuple (t * t') ℓ₁ → ℝ := fun q' ↦
      (supportedEdgeCount H' (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) : ℝ)
    have hK_le : ∑ q' ∈ S q, w q' ≤ (#(triadPaths Q_tr) : ℝ) := by
      have hbi : (S q).biUnion
          (fun q' ↦ triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) ⊆
          triadPaths Q_tr := biUnion_subset.mpr (hcell_sub q hq)
      have hnat : ∑ q' ∈ S q,
            #(triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) ≤
          #(triadPaths Q_tr) := by
        rw [← card_biUnion (hcell_disj q hq)]
        exact card_le_card hbi
      simpa only [w, Nat.cast_sum] using (Nat.cast_le.mpr hnat : (_ : ℝ) ≤ _)
    have hzero : ∀ q' ∈ S q, w q' = 0 → e_fn q' = 0 := by
      intro q' _ hw0
      have hw0N : #(triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) = 0 :=
        Nat.cast_eq_zero.mp hw0
      have he0 : supportedEdgeCount H'
          (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) = 0 :=
        Nat.eq_zero_of_le_zero ((supportedEdgeCount_le_card_triadPaths H' _).trans_eq hw0N)
      simp only [e_fn, he0, Nat.cast_zero]
    have hj := scottPhi_jensen_subpartition_of_density (S q) w e_fn hD hp
      (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _) hzero hK_le
    have hmono :
        scottPhi D (triadDensity H' Q_tr / p) * (#(triadPaths Q_tr) : ℝ) ≤
          scottPhi D (((∑ q' ∈ S q, e_fn q') / (#(triadPaths Q_tr) : ℝ)) / p) *
            (#(triadPaths Q_tr) : ℝ) := by
      refine mul_le_mul_of_nonneg_right (scottPhi_mono hD
        (div_nonneg (triadDensity_nonneg _ _) hp.le) ?_) (Nat.cast_nonneg _)
      rw [triadDensity_def]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hQ_sum_edges q hq)
        (Nat.cast_nonneg _)) hp.le
    refine hmono.trans ?_
    simpa only [w, e_fn, triadDensity_def] using hj
  have hsum_all :
      (∑ q ∈ triadQuints t ℓ',
        scottPhi D (triadDensity H' (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
          (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)) ≤
      ∑ q' ∈ triadQuints (t * t') ℓ₁,
        scottPhi D (triadDensity H' (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) / p) *
          (#(triadPaths (P₁.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) : ℝ) := by
    refine (sum_le_sum hterm_jensen).trans ?_
    rw [← sum_biUnion hS_disj]
    refine sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun q hq ↦ filter_subset _ _)
      fun q' _ _ ↦ mul_nonneg (scottPhi_nonneg hD (div_nonneg (triadDensity_nonneg _ _) hp.le))
        (Nat.cast_nonneg _)
  rw [partitionIndex_def, partitionIndex_def]
  exact mul_le_mul_of_nonneg_left hsum_all (by positivity)

/-- Lemma 6.2: given `0 < τ`, `0 < δ ≤ 1 / 4`, `ε : ℕ → ℝ` with
`0 < ε x ≤ (8 * x ^ 2)⁻¹` for `1 ≤ x`, and `1 ≤ t, ℓ` satisfying `τ + δ / 2 ^ ℓ ≤ 1 / 4`, there
exist positive integers `T, L, N₀` such that for any `K_{1,2,2}`-free `3`-uniform hypergraph `H` on
`n ≥ N₀` vertices (with `p = n ^ (-1 / 2)`) and any `(τ, t, ℓ, ε ℓ)`-equitable partition `P`
having at least `δ * ℓ ^ 2 * t ^ 3` irregular triads, there exists a
`(τ + δ / 2 ^ ℓ, t₁, ℓ₁, ε ℓ₁)`-equitable partition `P₁` with `t ≤ t₁ ≤ T`, `ℓ < ℓ₁ ≤ L`, and
`partitionIndex (48 / δ ^ 2) p H P₁ ≥ partitionIndex (48 / δ ^ 2) p H P + δ ^ 4 / 48 -
20 * (48 / δ ^ 2) / √(ℓ * 2 ^ (2 * t * ℓ))`. -/
theorem index_increment {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (ε : ℕ → ℝ) (hε : ∀ x : ℕ, 1 ≤ x → 0 < ε x ∧ ε x ≤ (8 * (x : ℝ) ^ 2)⁻¹)
    {t ℓ : ℕ} (ht : 1 ≤ t) (hℓ : 1 ≤ ℓ) (hτδ : τ + δ / (2 : ℝ) ^ ℓ ≤ 1 / 4) :
    ∃ T L N₀ : ℕ, 1 ≤ T ∧ 1 ≤ L ∧ 1 ≤ N₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V],
        N₀ ≤ Fintype.card V →
        let p : ℝ := (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2)
        let D : ℝ := 48 / δ ^ 2
        ∀ (H : UniformHypergraph 3 V),
          ¬ k122.Embeds H →
          ∀ {P : VertexPairPartition V t ℓ},
            IsEquitablePartition τ (ε ℓ) P →
            δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (#(irregularTriads H P δ p) : ℝ) →
            ∃ (t₁ ℓ₁ : ℕ) (P₁ : VertexPairPartition V t₁ ℓ₁),
              t ≤ t₁ ∧ t₁ ≤ T ∧ ℓ < ℓ₁ ∧ ℓ₁ ≤ L ∧
              IsEquitablePartition (τ + δ / (2 : ℝ) ^ ℓ) (ε ℓ₁) P₁ ∧
              partitionIndex D p H P + δ ^ 4 / 48 -
                  20 * D / Real.sqrt ((ℓ * 2 ^ (2 * t * ℓ) : ℕ) : ℝ) ≤
                partitionIndex D p H P₁ := by
  let ℓ' : ℕ := ℓ * 2 ^ (2 * t * ℓ)
  let ℓ₁ : ℕ := 4 * ℓ' ^ 2
  let ε₁ : ℝ := ε ℓ₁
  let ε' : ℝ := ε₁ ^ 6
  let T : ℕ := szrlBound ε' (t.choose 2 * ℓ') t
  let m'_min : ℕ := step3MinPartSize ε₁ ℓ'
  have hℓ' : 1 ≤ ℓ' := Nat.mul_pos hℓ Nat.one_le_two_pow
  have hℓ₁ : 1 ≤ ℓ₁ := by dsimp [ℓ₁]; nlinarith
  have hε₁_pos : 0 < ε₁ := (hε ℓ₁ hℓ₁).1
  have hε₁_le : ε₁ ≤ (8 * (ℓ₁ : ℝ) ^ 2)⁻¹ := (hε ℓ₁ hℓ₁).2
  have hε' : 0 < ε' := pow_pos hε₁_pos 6
  have hT_pos : 1 ≤ T := szrlBound_pos ε' (t.choose 2 * ℓ') t
  have hm'_pos : 1 ≤ m'_min := one_le_step3MinPartSize ε₁ ℓ'
  let N_step2 : ℕ := ⌈(T : ℝ) / (δ / (2 : ℝ) ^ ℓ)⌉₊
  let N_cr : ℕ := (32 * ℓ₁ * T) ^ 2
  let N_t1 : ℕ := T ^ 2 * ℓ'
  let N_m' : ℕ := 2 * T * m'_min
  let N₀ : ℕ := max (max (max 1 N_step2) (max N_cr N_t1)) N_m'
  refine ⟨T, ℓ₁, N₀, hT_pos, hℓ₁, (le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro V _ _ hn p D H hfree P hP hirreg
  set n := Fintype.card V
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_one)
    (((le_max_left 1 N_step2).trans (le_max_left _ _)).trans (le_max_left _ _)) |>.trans_le hn
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hτ_pos : 0 < τ := hτ
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hτ_le : τ ≤ 1 / 4 := by
    have : 0 ≤ δ / (2 : ℝ) ^ ℓ := by positivity
    linarith
  have hεℓ_le : ε ℓ ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹ := (hε ℓ hℓ).2
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
  have hn_p_eq : (n : ℝ) ^ ((5 : ℝ) / 2) = p * (n : ℝ) ^ 3 := by
    dsimp only [p]
    rw [rpow_neg_half_eq_inv_sqrt, ← n_sq_mul_sqrt_eq hn_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_posR.le
    calc (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)
        = (Real.sqrt (n : ℝ))⁻¹ *
            ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
            field_simp [hsqn.ne']
      _ = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ 3 := by rw [hsq]; ring
  have hedges : (#H.edges : ℝ) ≤ p * (Fintype.card V : ℝ) ^ 3 :=
    (card_edges_le_rpow_of_k122_free hfree).trans_eq hn_p_eq
  obtain ⟨Q, _, hQ_part, hQ_pair, _, hQ_ind⟩ :=
    step1_refinement hδ0 hδ1 rfl hp_pos hτ_le hεℓ_le hP hedges hirreg
  have hN_step2 : (T : ℝ) ≤ (δ / (2 : ℝ) ^ ℓ) * (n : ℝ) := by
    have hδℓ_pos : 0 < δ / (2 : ℝ) ^ ℓ := by positivity
    have hN_step2_le : N_step2 ≤ n :=
      ((le_max_right 1 N_step2).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hn
    have hceil : (T : ℝ) / (δ / (2 : ℝ) ^ ℓ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hN_step2_le)
    rw [mul_comm]
    exact (div_le_iff₀ hδℓ_pos).mp hceil
  obtain ⟨t', W₀, W, R, ht', hbound, hR_V₀, hR_part, hW_sub, _, _, _, hW₀_sdiff, _,
      hR_pair, hR_sub_Q, _, _, hR_irreg⟩ := step2_refinement hQ_pair hε' hδ0.le hN_step2
  have ht'_le_T : t * t' ≤ T := hbound.le
  have hn_cr : (32 * ℓ₁ * (t * t')) ^ 2 ≤ n := by
    have h1 : 32 * ℓ₁ * (t * t') ≤ 32 * ℓ₁ * T := Nat.mul_le_mul_left _ ht'_le_T
    have h2 : (32 * ℓ₁ * (t * t')) ^ 2 ≤ N_cr := Nat.pow_le_pow_left h1 2
    have hN_cr_le : N_cr ≤ n :=
      ((le_max_left N_cr N_t1).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hn
    exact h2.trans hN_cr_le
  have hn_t1 : ((t * t' : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (ℓ' : ℝ) := by
    have hN_t1_le : T ^ 2 * ℓ' ≤ n :=
      (((le_max_right N_cr N_t1).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
    have hsq_le : ((t * t' : ℕ) : ℝ) ^ 2 * (ℓ' : ℝ) ≤ (n : ℝ) := by
      have h1 : (t * t') ^ 2 * ℓ' ≤ T ^ 2 * ℓ' :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht'_le_T 2)
      exact_mod_cast h1.trans hN_t1_le
    have hsqrt_le : ((t * t' : ℕ) : ℝ) * Real.sqrt (ℓ' : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (t * t')), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    have hsqrtℓ' : 0 < Real.sqrt (ℓ' : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ')
    rw [le_div_iff₀ hsqrtℓ', ← n_sq_mul_sqrt_eq hn_pos]
    calc
      ((t * t' : ℕ) : ℝ) * (n : ℝ) ^ 2 * Real.sqrt (ℓ' : ℝ)
        = (((t * t' : ℕ) : ℝ) * Real.sqrt (ℓ' : ℝ)) * (n : ℝ) ^ 2 := by ring
      _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)
      _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by ring
  obtain ⟨m', hR_card⟩ : ∃ m' : ℕ, ∀ u : Fin (t * t'), #(R.part u) = m' := by
    have htt' : 0 < t * t' := Nat.mul_pos ht ht'
    exact ⟨#(R.part ⟨0, htt'⟩), fun u ↦ (isPairPartition_iff.mp hR_pair).2.2.2.2.2.2.2.1 u _⟩
  have hm'_ge : m'_min ≤ m' := by
    have h14 : τ + δ / (2 : ℝ) ^ ℓ ≤ 1 / 4 := hτδ
    have htt'_pos : 0 < t * t' := Nat.mul_pos ht ht'
    have hlow := hR_pair.one_sub_tau_mul_card_le ⟨0, htt'_pos⟩
    rw [hR_card] at hlow
    have h34 : (3 / 4 : ℝ) * (n : ℝ) ≤ ((t * t' : ℕ) : ℝ) * (m' : ℝ) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := hn_posR.le
      nlinarith
    have hN_m'_le : 2 * T * m'_min ≤ n := (le_max_right _ _).trans hn
    have hmul_le : (2 * (t * t') * m'_min : ℕ) ≤ n := by
      have h1 : 2 * (t * t') ≤ 2 * T := Nat.mul_le_mul_left 2 ht'_le_T
      exact (Nat.mul_le_mul_right m'_min h1).trans hN_m'_le
    have hmul_leR : (2 : ℝ) * ((t * t' : ℕ) : ℝ) * (m'_min : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hmul_le
    have htt'_R : (0 : ℝ) < ((t * t' : ℕ) : ℝ) := Nat.cast_pos.mpr htt'_pos
    have hcmp : ((t * t' : ℕ) : ℝ) * (m'_min : ℝ) ≤ ((t * t' : ℕ) : ℝ) * (m' : ℝ) := by
      linarith
    exact_mod_cast le_of_mul_le_mul_left hcmp htt'_R
  have hm'_pos_val : 1 ≤ m' := hm'_pos.trans hm'_ge
  obtain ⟨P₁, hP₁_V₀, hP₁_part, hP₁_eq, hP₁_bad⟩ :=
    step3_slicing_reg2Pairs hR_pair rfl hε₁_pos hε₁_le rfl hR_card hm'_ge
  have hsdiff_card := card_edges_HQ_sdiff_Hprime_le ht ht' hℓ' rfl hε₁_pos hε₁_le rfl hτδ rfl
    hn_cr hn_t1 hfree hQ_pair hR_pair hR_V₀ hR_part (fun i j ↦ hQ_part ▸ hW_sub i j)
    hW₀_sdiff hR_irreg hP₁_V₀ hP₁_part hP₁_eq hP₁_bad hR_card
  have hH'_sub : (goodHypergraph H Q R P₁ ε').edges ⊆ (crossingHypergraph H Q).edges := fun e he ↦
    (mem_goodHypergraph_edges_iff.mp he).1
  have hstep_HQ := partitionIndex_HQ_sub_Hprime hD0 hp_pos hn_pos H Q rfl hQ_pair
    (goodHypergraph H Q R P₁ ε') hH'_sub
  have hstep_jensen := partitionIndex_Hprime_Q_le_P1 (ε' := ε') hD0 hp_pos hm'_pos_val hε₁_le
    H hQ_pair hQ_pair rfl hR_pair hR_part (fun i j ↦ hQ_part ▸ hW_sub i j) hR_sub_Q hP₁_part
    hP₁_eq hR_card
  have hstep_mono : partitionIndex D p (goodHypergraph H Q R P₁ ε') P₁ ≤ partitionIndex D p H P₁ :=
    partitionIndex_mono_edges hD0 hp_pos
      (fun e he ↦ by
        classical
        exact (mem_crossingHypergraph_edges_iff.mp (mem_goodHypergraph_edges_iff.mp he).1).1) P₁
  have hsqrt_le : 4 * D * (#((crossingHypergraph H Q).edges \
        (goodHypergraph H Q R P₁ ε').edges) : ℝ) / (p * (n : ℝ) ^ 3) ≤
      20 * D / Real.sqrt (ℓ' : ℝ) := by
    have hsqrtℓ' : 0 < Real.sqrt (ℓ' : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓ')
    have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_posR
    have hn_p_eq : (n : ℝ) ^ ((5 : ℝ) / 2) = p * (n : ℝ) ^ 3 := by
      dsimp only [p]
      rw [rpow_neg_half_eq_inv_sqrt, ← n_sq_mul_sqrt_eq hn_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_posR.le
      calc (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)
          = (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
              field_simp [hsqn.ne']
        _ = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ 3 := by rw [hsq]; ring
    calc 4 * D * (#((crossingHypergraph H Q).edges \
            (goodHypergraph H Q R P₁ ε').edges) : ℝ) / (p * (n : ℝ) ^ 3)
        = (4 * D / (p * (n : ℝ) ^ 3)) * (#((crossingHypergraph H Q).edges \
            (goodHypergraph H Q R P₁ ε').edges) : ℝ) := by ring
      _ ≤ (4 * D / (p * (n : ℝ) ^ 3)) * (5 * (n : ℝ) ^ ((5 : ℝ) / 2) / Real.sqrt (ℓ' : ℝ)) :=
          mul_le_mul_of_nonneg_left hsdiff_card (by positivity)
      _ = 20 * D / Real.sqrt (ℓ' : ℝ) := by
          rw [hn_p_eq]; field_simp [hp_pos.ne', hn_posR.ne', hsqrtℓ'.ne']; ring
  have hℓ_lt_ℓ₁ : ℓ < ℓ₁ := by
    have h1 : ℓ ≤ ℓ' := Nat.le_mul_of_pos_right ℓ Nat.one_le_two_pow
    have h2 : ℓ' ≤ ℓ' ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) ℓ'
    dsimp only [ℓ₁]; omega
  refine ⟨t * t', ℓ₁, P₁, Nat.le_mul_of_pos_right t ht', ht'_le_T, hℓ_lt_ℓ₁, le_rfl, hP₁_eq, ?_⟩
  linarith

end IndexIncrement

end Papers.arxiv_2608_24740
