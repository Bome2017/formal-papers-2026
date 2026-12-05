module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_24740.ConspiracyRemoval
public import Papers.arxiv_2608_24740.Defs
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_24740.BipartiteRegularity
import all Papers.arxiv_2608_24740.CountingLemma

/-!
# Reachability and Sparse Counting Lemma for $\mathcal{C}_7^-$ (`arXiv:2608.24740v1`)

This module completes Section 4 of Basu, Reiher, Rödl, and Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`), proving the reachable-pair density bound in
equitable partitions (Claim 4.4, `card_reachable_pairs_half_part`) and the sparse counting lemma
for $\mathcal{C}_7^-$ in $K_{1,2,2}$-free `3`-uniform hypergraphs (Proposition 2.7,
`sparse_counting_c7Minus`) under standard Lean axioms.

## Main declarations

- **Candidate triads and reachable pairs**: `leftTriadCandidates`, `mem_leftTriadCandidates_iff`,
  `rightTriadCandidates`, `mem_rightTriadCandidates_iff`, `reachablePairsLeft`,
  `mem_reachablePairsLeft_iff`, `reachablePairsRight`, and `mem_reachablePairsRight_iff`.
- **Claim 4.4 and Proposition 2.7**: `card_reachable_pairs_half_part` and
  `sparse_counting_c7Minus`.

## Source correspondence

- Section 2 (`sparse-removal.tex`, lines 639–654, Proposition 2.7 `\label{prop:counting}`):
  `sparse_counting_c7Minus`.
- Section 4 (`sparse-removal.tex`, lines 1336–1509, Claim 4.4 `\label{clm:44}` and proof of
  Proposition 2.7): `leftTriadCandidates`, `rightTriadCandidates`, `reachablePairsLeft`,
  `reachablePairsRight`, `card_reachable_pairs_half_part`, and `sparse_counting_c7Minus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Candidate Triads and Reachable Pairs -/

section ReachabilityDefs

/-- Left triad extension candidates `(i₁, j₀₁, j₁₂) ∈ T₁ × [ℓ] × [ℓ]` connecting `i₀` to
`(i₂, i₃, j₂₃)` in a `(t, ℓ)`-quintuple system `Q`. -/
noncomputable def leftTriadCandidates {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) (i₀ i₂ i₃ : Fin t)
    (j₂₃ : Fin ℓ) (T₁ : Finset (Fin t)) : Finset (Fin t × Fin ℓ × Fin ℓ) := by
  classical
  exact (T₁ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun s ↦
    (i₀, s.1, i₂, s.2.1, s.2.2) ∈ Q ∧ (s.1, i₂, i₃, s.2.2, j₂₃) ∈ Q

/-- Membership characterization for `leftTriadCandidates`. -/
@[simp] theorem mem_leftTriadCandidates_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)}
    {i₀ i₂ i₃ : Fin t} {j₂₃ : Fin ℓ} {T₁ : Finset (Fin t)} {s : Fin t × Fin ℓ × Fin ℓ} :
    s ∈ leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁ ↔
      s.1 ∈ T₁ ∧ (i₀, s.1, i₂, s.2.1, s.2.2) ∈ Q ∧ (s.1, i₂, i₃, s.2.2, j₂₃) ∈ Q := by
  classical
  unfold leftTriadCandidates
  rw [mem_filter, mem_product, mem_product]
  simp only [mem_univ, true_and]
  tauto

/-- Right triad extension candidates `(i₆, j₅₆, j₆₀) ∈ T₆ × [ℓ] × [ℓ]` connecting `(i₄, i₅, j₄₅)`
back to `i₀` in a `(t, ℓ)`-quintuple system `Q`. -/
noncomputable def rightTriadCandidates {t ℓ : ℕ} (Q : Finset (Quintuple t ℓ)) (i₀ i₄ i₅ : Fin t)
    (j₄₅ : Fin ℓ) (T₆ : Finset (Fin t)) : Finset (Fin t × Fin ℓ × Fin ℓ) := by
  classical
  exact (T₆ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun s ↦
    (i₄, i₅, s.1, j₄₅, s.2.1) ∈ Q ∧ (i₅, s.1, i₀, s.2.1, s.2.2) ∈ Q

/-- Membership characterization for `rightTriadCandidates`. -/
@[simp] theorem mem_rightTriadCandidates_iff {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)}
    {i₀ i₄ i₅ : Fin t} {j₄₅ : Fin ℓ} {T₆ : Finset (Fin t)} {s : Fin t × Fin ℓ × Fin ℓ} :
    s ∈ rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆ ↔
      s.1 ∈ T₆ ∧ (i₄, i₅, s.1, j₄₅, s.2.1) ∈ Q ∧ (i₅, s.1, i₀, s.2.1, s.2.2) ∈ Q := by
  classical
  unfold rightTriadCandidates
  rw [mem_filter, mem_product, mem_product]
  simp only [mem_univ, true_and]
  tauto

/-- Pairs `(v₂, v₃) ∈ V_{i₂} × V_{i₃}` in `P^{i₂i₃}_{j₂₃}` reachable from `v₀` by a tight path
`v₀ v₁ v₂ v₃` in `H` with `v₁ ∈ ⋃_{i₁ ∈ T₁} V_{i₁}`. -/
noncomputable def reachablePairsLeft {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ)
    (i₂ i₃ : Fin t) (j₂₃ : Fin ℓ) (T₁ : Finset (Fin t)) (v₀ : V) : Finset (V × V) := by
  classical
  exact (P.part i₂ ×ˢ P.part i₃).filter fun q ↦
    (P.pairGraph i₂ i₃ j₂₃).Adj q.1 q.2 ∧ ∃ v₁ ∈ T₁.biUnion P.part, IsTightPath H v₀ v₁ q.1 q.2

/-- Membership characterization for `reachablePairsLeft`. -/
theorem mem_reachablePairsLeft_iff {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    {i₂ i₃ : Fin t} {j₂₃ : Fin ℓ} {T₁ : Finset (Fin t)} {v₀ : V} {q : V × V} :
    q ∈ reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀ ↔
      q.1 ∈ P.part i₂ ∧ q.2 ∈ P.part i₃ ∧ (P.pairGraph i₂ i₃ j₂₃).Adj q.1 q.2 ∧
        ∃ v₁ ∈ T₁.biUnion P.part, IsTightPath H v₀ v₁ q.1 q.2 := by
  classical
  unfold reachablePairsLeft
  rw [mem_filter, mem_product]
  tauto

/-- Pairs `(v₄, v₅) ∈ V_{i₄} × V_{i₅}` in `P^{i₄i₅}_{j₄₅}` reachable from `v₀` by a tight path
`v₀ v₆ v₅ v₄` in `H` with `v₆ ∈ ⋃_{i₆ ∈ T₆} V_{i₆}`. -/
noncomputable def reachablePairsRight {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ)
    (i₄ i₅ : Fin t) (j₄₅ : Fin ℓ) (T₆ : Finset (Fin t)) (v₀ : V) : Finset (V × V) := by
  classical
  exact (P.part i₄ ×ˢ P.part i₅).filter fun q ↦
    (P.pairGraph i₄ i₅ j₄₅).Adj q.1 q.2 ∧ ∃ v₆ ∈ T₆.biUnion P.part, IsTightPath H v₀ v₆ q.2 q.1

/-- Membership characterization for `reachablePairsRight`. -/
theorem mem_reachablePairsRight_iff {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    {i₄ i₅ : Fin t} {j₄₅ : Fin ℓ} {T₆ : Finset (Fin t)} {v₀ : V} {q : V × V} :
    q ∈ reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀ ↔
      q.1 ∈ P.part i₄ ∧ q.2 ∈ P.part i₅ ∧ (P.pairGraph i₄ i₅ j₄₅).Adj q.1 q.2 ∧
        ∃ v₆ ∈ T₆.biUnion P.part, IsTightPath H v₀ v₆ q.2 q.1 := by
  classical
  unfold reachablePairsRight
  rw [mem_filter, mem_product]
  tauto

end ReachabilityDefs

/-! ### 2. Four-Partite Setup Helpers, Triad Symmetry, and Claim 4.4 -/

section Claim44

private lemma tightPathExtCount_eq_card {V : Type*} [DecidableEq V] (S : FourPartiteSetup V)
    (H : UniformHypergraph 3 V) (w : V) (F : Finset (V × V × V))
    (hF : ∀ t : V × V × V, t ∈ F ↔
      t.1 ∈ S.X ∧ t.2.1 ∈ S.Y ∧ t.2.2 ∈ S.Z ∧
        S.P.Adj w t.1 ∧ S.P.Adj t.1 t.2.1 ∧ S.P.Adj t.2.1 t.2.2 ∧
        IsTightPath H w t.1 t.2.1 t.2.2) :
    tightPathExtCount S H w = #F := by
  classical
  unfold tightPathExtCount
  congr 1
  ext t
  rw [mem_filter, mem_product, mem_product, hF]
  tauto

private lemma tightPathBridgeCount_eq_card {V : Type*} [DecidableEq V]
    (S : FourPartiteSetup V) (H : UniformHypergraph 3 V) (Q : SimpleGraph V)
    (F : Finset (V × V × V × V))
    (hF : ∀ q : V × V × V × V, q ∈ F ↔
      q.1 ∈ S.W ∧ q.2.1 ∈ S.X ∧ q.2.2.1 ∈ S.Y ∧ q.2.2.2 ∈ S.Z ∧
        Q.Adj q.1 q.2.1 ∧ S.P.Adj q.2.1 q.2.2.1 ∧ Q.Adj q.2.2.1 q.2.2.2 ∧
        IsTightPath H q.1 q.2.1 q.2.2.1 q.2.2.2) :
    tightPathBridgeCount S H Q = #F := by
  classical
  unfold tightPathBridgeCount
  congr 1
  ext q
  rw [mem_filter, mem_product, mem_product, mem_product, hF]
  tauto

private lemma p_sq_mul_card_ge_one {n : ℕ} {p : ℝ} (hn1 : 1 ≤ n)
    (hp : (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ p) :
    0 < p ∧ 1 ≤ p ^ 2 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrp : 0 < (n : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hp_pos : 0 < p := lt_of_lt_of_le hrp hp
  have hsq : ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  have hinv_le : (n : ℝ)⁻¹ ≤ p ^ 2 := hsq ▸ sq_le_sq' (by linarith) hp
  have hmul := mul_le_mul_of_nonneg_right hinv_le hn_pos.le
  rw [inv_mul_cancel₀ hn_pos.ne'] at hmul
  exact ⟨hp_pos, hmul⟩

private lemma mem_reducedQuintuples_symm {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ δ d p : ℝ} {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P) {a b c : Fin t} {α β : Fin ℓ}
    (hq : (a, b, c, α, β) ∈ reducedQuintuples H P δ d p) :
    (c, b, a, β, α) ∈ reducedQuintuples H P δ d p := by
  rw [mk_mem_reducedQuintuples_iff] at hq ⊢
  have hsym := (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.2.1
  have hT : P.triadOf c b a β α = triadReverse (P.triadOf a b c α β) := by
    rw [VertexPairPartition.triadOf_def, VertexPairPartition.triadOf_def]
    dsimp only [triadReverse]
    rw [hsym c b β, hsym b a α]
  refine ⟨hq.2.2.1.symm, hq.2.1.symm, hq.1.symm, ?_, ?_⟩
  · rw [hT, triadDensity_triadReverse]; exact hq.2.2.2.1
  · rw [hT]; exact isTriadSelfRegular_triadReverse H hq.2.2.2.2

private lemma card_rightTriadCandidates_eq_left {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ δ d p : ℝ} {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P) (i₀ i₄ i₅ : Fin t) (j₄₅ : Fin ℓ) (T₆ : Finset (Fin t)) :
    #(rightTriadCandidates (reducedQuintuples H P δ d p) i₀ i₄ i₅ j₄₅ T₆) =
      #(leftTriadCandidates (reducedQuintuples H P δ d p) i₀ i₅ i₄ j₄₅ T₆) := by
  refine card_bij (fun s _ ↦ (s.1, s.2.2, s.2.1)) (fun s hs ↦ ?_)
    (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ hEq ↦ by
      simp only [Prod.mk.injEq] at hEq; rw [hEq.1, hEq.2.1, hEq.2.2])
    (fun s hs ↦ ?_)
  · rw [mem_rightTriadCandidates_iff] at hs
    rw [mem_leftTriadCandidates_iff]
    exact ⟨hs.1, mem_reducedQuintuples_symm hP hs.2.2, mem_reducedQuintuples_symm hP hs.2.1⟩
  · rw [mem_leftTriadCandidates_iff] at hs
    refine ⟨(s.1, s.2.2, s.2.1), mem_rightTriadCandidates_iff.mpr ?_, rfl⟩
    exact ⟨hs.1, mem_reducedQuintuples_symm hP hs.2.2, mem_reducedQuintuples_symm hP hs.2.1⟩

private lemma card_reachablePairsRight_eq_left {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ : ℝ} (H : UniformHypergraph 3 V) {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P) (i₄ i₅ : Fin t) (j₄₅ : Fin ℓ) (T₆ : Finset (Fin t)) (v₀ : V) :
    #(reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀) =
      #(reachablePairsLeft H P i₅ i₄ j₄₅ T₆ v₀) := by
  have hsym := (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.2.1 i₄ i₅ j₄₅
  refine card_bij (fun q _ ↦ (q.2, q.1)) (fun q hq ↦ ?_)
    (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq ↦ by
      simp only [Prod.mk.injEq] at hEq; rw [hEq.1, hEq.2])
    (fun ⟨v₅, v₄⟩ hq ↦ ?_)
  · rw [mem_reachablePairsRight_iff] at hq
    rw [mem_reachablePairsLeft_iff]
    exact ⟨hq.2.1, hq.1, hsym ▸ hq.2.2.1.symm, hq.2.2.2⟩
  · rw [mem_reachablePairsLeft_iff] at hq
    refine ⟨(v₄, v₅), mem_reachablePairsRight_iff.mpr ?_, rfl⟩
    exact ⟨hq.2.1, hq.1, (hsym ▸ hq.2.2.1).symm, hq.2.2.2⟩

private def fourPartiteGraph {V : Type*} {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (a b c d_idx : Fin t) (α β γ : Fin ℓ) : SimpleGraph V :=
  P.pairGraph a b α ⊔ P.pairGraph b c β ⊔ P.pairGraph c d_idx γ

private def fourPartiteSetupOf {V : Type*} {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (a b c d_idx : Fin t) (α β γ : Fin ℓ) : FourPartiteSetup V :=
  ⟨P.part a, P.part b, P.part c, P.part d_idx, fourPartiteGraph P a b c d_idx α β γ⟩

private lemma pairGraph_adj_disjoint_of_ne {V : Type*} [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {x y p : Fin t} (hxy : x ≠ y) (hpx : p ≠ x) (hpy : p ≠ y) (α : Fin ℓ)
    {u v : V} (hu : u ∈ P.part p) : ¬ (P.pairGraph x y α).Adj u v := by
  intro hadj
  have hpart_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  have hcross := (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.2.2.1 x y hxy α u v hadj
  rcases hcross with ⟨hux, _⟩ | ⟨huy, _⟩
  · exact Finset.disjoint_left.mp (hpart_disj hpx) hu hux
  · exact Finset.disjoint_left.mp (hpart_disj hpy) hu huy

private lemma fourPartiteGraph_adj_ab {V : Type*} [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {a b c d_idx : Fin t} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d_idx)
    (hbc : b ≠ c) (hcd : c ≠ d_idx) (α β γ : Fin ℓ)
    {u v : V} (hu : u ∈ P.part a) :
    (fourPartiteGraph P a b c d_idx α β γ).Adj u v ↔ (P.pairGraph a b α).Adj u v := by
  dsimp only [fourPartiteGraph]
  simp only [SimpleGraph.sup_adj]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact h1
    · exact absurd h2 (pairGraph_adj_disjoint_of_ne hP hbc hab hac β hu)
    · exact absurd h3 (pairGraph_adj_disjoint_of_ne hP hcd hac had γ hu)
  · exact fun h ↦ Or.inl (Or.inl h)

private lemma fourPartiteGraph_adj_bc {V : Type*} [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {a b c d_idx : Fin t} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d_idx)
    (hcd : c ≠ d_idx) (α β γ : Fin ℓ) {u v : V} (hu : u ∈ P.part b) (hv : v ∈ P.part c) :
    (fourPartiteGraph P a b c d_idx α β γ).Adj u v ↔ (P.pairGraph b c β).Adj u v := by
  dsimp only [fourPartiteGraph]
  simp only [SimpleGraph.sup_adj]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact absurd h1.symm (pairGraph_adj_disjoint_of_ne hP hab hac.symm hbc.symm α hv)
    · exact h2
    · exact absurd h3 (pairGraph_adj_disjoint_of_ne hP hcd hbc hbd γ hu)
  · exact fun h ↦ Or.inl (Or.inr h)

private lemma fourPartiteGraph_adj_cd {V : Type*} [Fintype V] {t ℓ : ℕ} {τ : ℝ}
    {P : VertexPairPartition V t ℓ} (hP : IsPairPartition τ P)
    {a b c d_idx : Fin t} (hab : a ≠ b) (had : a ≠ d_idx) (hbc : b ≠ c) (hbd : b ≠ d_idx)
    (hcd : c ≠ d_idx) (α β γ : Fin ℓ) {u v : V} (hv : v ∈ P.part d_idx) :
    (fourPartiteGraph P a b c d_idx α β γ).Adj u v ↔ (P.pairGraph c d_idx γ).Adj u v := by
  dsimp only [fourPartiteGraph]
  simp only [SimpleGraph.sup_adj]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact absurd h1.symm (pairGraph_adj_disjoint_of_ne hP hab had.symm hbd.symm α hv)
    · exact absurd h2.symm (pairGraph_adj_disjoint_of_ne hP hbc hbd.symm hcd.symm β hv)
    · exact h3
  · exact fun h ↦ Or.inr h

private lemma fourPartiteSetupOf_isRegular {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ ε δ d p : ℝ} {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P) (hδ0 : 0 < δ) (hd0 : 0 < d) (hp0 : 0 < p)
    {a b c d_idx : Fin t} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d_idx)
    (hbc : b ≠ c) (hbd : b ≠ d_idx) (hcd : c ≠ d_idx) {α β γ : Fin ℓ}
    (hq₁ : (a, b, c, α, β) ∈ reducedQuintuples H P δ d p)
    (hq₂ : (b, c, d_idx, β, γ) ∈ reducedQuintuples H P δ d p) :
    (fourPartiteSetupOf P a b c d_idx α β γ).IsRegular H ℓ ε δ d p := by
  have hp_part := hP.isPairPartition
  rcases isEquitablePartition_iff.mp hP with ⟨hp_raw, hε0, hreg_bip⟩
  rcases isPairPartition_iff.mp hp_raw with
    ⟨_, _, hℓ1, _, hpart_disj, _, _, _, _, hcross, _, _⟩
  rw [mk_mem_reducedQuintuples_iff] at hq₁ hq₂
  have hG_ab : ∀ u ∈ P.part a, ∀ v ∈ P.part b,
      (fourPartiteGraph P a b c d_idx α β γ).Adj u v ↔ (P.pairGraph a b α).Adj u v :=
    fun u hu _ _ ↦ fourPartiteGraph_adj_ab hp_part hab hac had hbc hcd α β γ hu
  have hG_bc : ∀ u ∈ P.part b, ∀ v ∈ P.part c,
      (fourPartiteGraph P a b c d_idx α β γ).Adj u v ↔ (P.pairGraph b c β).Adj u v :=
    fun _ hu _ hv ↦ fourPartiteGraph_adj_bc hp_part hab hac hbc hbd hcd α β γ hu hv
  have hG_cd : ∀ u ∈ P.part c, ∀ v ∈ P.part d_idx,
      (fourPartiteGraph P a b c d_idx α β γ).Adj u v ↔ (P.pairGraph c d_idx γ).Adj u v :=
    fun _ _ _ hv ↦ fourPartiteGraph_adj_cd hp_part hab had hbc hbd hcd α β γ hv
  have hL_X : (P.triadOf a b c α β).X = (fourPartiteSetupOf P a b c d_idx α β γ).leftTriad.X := by
    simp [fourPartiteSetupOf]
  have hL_Y : (P.triadOf a b c α β).Y = (fourPartiteSetupOf P a b c d_idx α β γ).leftTriad.Y := by
    simp [fourPartiteSetupOf]
  have hL_Z : (P.triadOf a b c α β).Z = (fourPartiteSetupOf P a b c d_idx α β γ).leftTriad.Z := by
    simp [fourPartiteSetupOf]
  have hR_X : (P.triadOf b c d_idx β γ).X =
      (fourPartiteSetupOf P a b c d_idx α β γ).rightTriad.X := by simp [fourPartiteSetupOf]
  have hR_Y : (P.triadOf b c d_idx β γ).Y =
      (fourPartiteSetupOf P a b c d_idx α β γ).rightTriad.Y := by simp [fourPartiteSetupOf]
  have hR_Z : (P.triadOf b c d_idx β γ).Z =
      (fourPartiteSetupOf P a b c d_idx α β γ).rightTriad.Z := by simp [fourPartiteSetupOf]
  have hL_reg : IsTriadSelfRegular H δ p
      (fourPartiteSetupOf P a b c d_idx α β γ).leftTriad := by
    refine (isTriadSelfRegular_congr H hL_X hL_Y hL_Z ?_ ?_).mp hq₁.2.2.2.2
    · intro x hx y hy
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y] at hx hy
      simp only [VertexPairPartition.triadOf_leftGraph, FourPartiteSetup.leftTriad_leftGraph]
      exact (hG_ab x hx y hy).symm
    · intro y hy z hz
      simp only [VertexPairPartition.triadOf_Y, VertexPairPartition.triadOf_Z] at hy hz
      simp only [VertexPairPartition.triadOf_rightGraph, FourPartiteSetup.leftTriad_rightGraph]
      exact (hG_bc y hy z hz).symm
  have hR_reg : IsTriadSelfRegular H δ p
      (fourPartiteSetupOf P a b c d_idx α β γ).rightTriad := by
    refine (isTriadSelfRegular_congr H hR_X hR_Y hR_Z ?_ ?_).mp hq₂.2.2.2.2
    · intro x hx y hy
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y] at hx hy
      simp only [VertexPairPartition.triadOf_leftGraph, FourPartiteSetup.rightTriad_leftGraph]
      exact (hG_bc x hx y hy).symm
    · intro y hy z hz
      simp only [VertexPairPartition.triadOf_Y, VertexPairPartition.triadOf_Z] at hy hz
      simp only [VertexPairPartition.triadOf_rightGraph, FourPartiteSetup.rightTriad_rightGraph]
      exact (hG_cd y hy z hz).symm
  have hL_den : triadDensity H (P.triadOf a b c α β) =
      triadDensity H (fourPartiteSetupOf P a b c d_idx α β γ).leftTriad := by
    refine triadDensity_congr H hL_X hL_Y hL_Z ?_ ?_
    · intro x hx y hy
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y] at hx hy
      simp only [VertexPairPartition.triadOf_leftGraph, FourPartiteSetup.leftTriad_leftGraph]
      exact (hG_ab x hx y hy).symm
    · intro y hy z hz
      simp only [VertexPairPartition.triadOf_Y, VertexPairPartition.triadOf_Z] at hy hz
      simp only [VertexPairPartition.triadOf_rightGraph, FourPartiteSetup.leftTriad_rightGraph]
      exact (hG_bc y hy z hz).symm
  have hR_den : triadDensity H (P.triadOf b c d_idx β γ) =
      triadDensity H (fourPartiteSetupOf P a b c d_idx α β γ).rightTriad := by
    refine triadDensity_congr H hR_X hR_Y hR_Z ?_ ?_
    · intro x hx y hy
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y] at hx hy
      simp only [VertexPairPartition.triadOf_leftGraph, FourPartiteSetup.rightTriad_leftGraph]
      exact (hG_bc x hx y hy).symm
    · intro y hy z hz
      simp only [VertexPairPartition.triadOf_Y, VertexPairPartition.triadOf_Z] at hy hz
      simp only [VertexPairPartition.triadOf_rightGraph, FourPartiteSetup.rightTriad_rightGraph]
      exact (hG_cd y hy z hz).symm
  refine FourPartiteSetup.isRegular_iff.mpr ⟨FourPartiteSetup.isDisjoint_iff.mpr
    ⟨hpart_disj hab, hpart_disj hac, hpart_disj had, hpart_disj hbc, hpart_disj hbd,
      hpart_disj hcd⟩,
    fun u v huv ↦ ?_, hℓ1, hε0, hδ0, hd0, hp0,
    (isBipartiteRegular_congr hG_ab).mpr (hreg_bip a b hab α),
    (isBipartiteRegular_congr hG_bc).mpr (hreg_bip b c hbc β),
    (isBipartiteRegular_congr hG_cd).mpr (hreg_bip c d_idx hcd γ),
    hL_reg, hR_reg, hL_den ▸ hq₁.2.2.2.1, hR_den ▸ hq₂.2.2.2.1⟩
  dsimp only [fourPartiteSetupOf, fourPartiteGraph] at huv ⊢
  simp only [SimpleGraph.sup_adj] at huv
  rcases huv with (h1 | h2) | h3
  · rcases hcross a b hab α u v h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
  · rcases hcross b c hbc β u v h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩)))
  · rcases hcross c d_idx hcd γ u v h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))))

private lemma card_reachable_pairs_left_three_quarters {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {d η τ δ ε p : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hτ : τ ≤ 1 / 65)
    (hδ0 : 0 < δ) (hδ : δ ≤ d ^ 6 * η ^ 3 / 2 ^ 27)
    (hε : ε ≤ d ^ 4 * η ^ 2 / (2 ^ 21 * (ℓ : ℝ) ^ 2))
    (hn1 : 1 ≤ Fintype.card V) (hp : (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2) ≤ p)
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P)
    {i₀ i₂ i₃ : Fin t} (hi₀₂ : i₀ ≠ i₂) (hi₀₃ : i₀ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    {j₂₃ : Fin ℓ} {T₁ : Finset (Fin t)} (hT₁ : i₀ ∉ T₁ ∧ i₂ ∉ T₁ ∧ i₃ ∉ T₁)
    (hM₁ : (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
      (#(leftTriadCandidates (reducedQuintuples H P δ d p) i₀ i₂ i₃ j₂₃ T₁) : ℝ)) :
    ∃ W₀ ⊆ P.part i₀, (3 / 4 : ℝ) * (#(P.part i₀) : ℝ) ≤ (#W₀ : ℝ) ∧
      ∀ v₀ ∈ W₀,
        (d ^ 2 * η / 65) * (#(P.part i₀) : ℝ) ^ 2 / (ℓ : ℝ) ≤
          (#(reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀) : ℝ) := by
  classical
  have hp_part := hP.isPairPartition
  rcases isPairPartition_iff.mp hp_part with
    ⟨_, ht1, hℓ1, _, hpart_disj, _, _, hpart_eq, _, _, _, _⟩
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hp_pos, hp_sq_n⟩ := p_sq_mul_card_ge_one hn1 hp
  set n := Fintype.card V
  set m := #(P.part i₀)
  have htm_ge : (64 / 65 : ℝ) * (n : ℝ) ≤ (t : ℝ) * (m : ℝ) := by
    have h1 := hp_part.one_sub_tau_mul_card_le i₀
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hp2tm : (64 / 65 : ℝ) ≤ p ^ 2 * (t : ℝ) * (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left htm_ge (sq_nonneg p)
    nlinarith
  have hd_pow : ∀ k : ℕ, d ^ k ≤ 1 := fun k ↦ pow_le_one₀ hd0.le hd1
  have hη_pow : ∀ k : ℕ, η ^ k ≤ 1 := fun k ↦ pow_le_one₀ hη0.le hη1
  have hε_ext : ε ≤ 1 / (2 ^ 8 * (ℓ : ℝ) ^ 2) := by
    have hnum : d ^ 4 * η ^ 2 ≤ 1 := by
      have := mul_le_mul (hd_pow 4) (hη_pow 2) (pow_nonneg hη0.le 2) (by norm_num)
      linarith
    have hden : (2 ^ 8 : ℝ) * (ℓ : ℝ) ^ 2 ≤ 2 ^ 21 * (ℓ : ℝ) ^ 2 := by nlinarith [sq_nonneg (ℓ : ℝ)]
    exact hε.trans ((div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden))
  have hδ_ext : δ ≤ min (d / 2 ^ 4) (1 / 2 ^ 7) := by
    have h63_1 : d ^ 6 * η ^ 3 ≤ 1 := by
      have := mul_le_mul (hd_pow 6) (hη_pow 3) (pow_nonneg hη0.le 3) (by norm_num)
      linarith
    have h53 : d ^ 5 * η ^ 3 ≤ 1 := by
      have := mul_le_mul (hd_pow 5) (hη_pow 3) (pow_nonneg hη0.le 3) (by norm_num)
      linarith
    have h63_d : d ^ 6 * η ^ 3 ≤ d := by nlinarith [mul_le_mul_of_nonneg_left h53 hd0.le]
    exact le_min (hδ.trans (by nlinarith)) (hδ.trans (by nlinarith))
  set Q := reducedQuintuples H P δ d p
  set M₁ := leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁
  have hM₁_pos : 0 < (#M₁ : ℝ) := lt_of_lt_of_le (by positivity) hM₁
  let S_of (s : Fin t × Fin ℓ × Fin ℓ) : FourPartiteSetup V :=
    fourPartiteSetupOf P i₀ s.1 i₂ i₃ s.2.1 s.2.2 j₂₃
  let W_good (s : Fin t × Fin ℓ × Fin ℓ) : Finset V :=
    (P.part i₀).filter fun w ↦
      d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3) ≤
        (tightPathExtCount (S_of s) H w : ℝ)
  have hW_good_card : ∀ s ∈ M₁, (7 / 8 : ℝ) * (m : ℝ) ≤ (#(W_good s) : ℝ) := by
    intro s hs
    rw [mem_leftTriadCandidates_iff] at hs
    have hi₁₀ : i₀ ≠ s.1 := fun hEq ↦ hT₁.1 (hEq ▸ hs.1)
    have hi₁₂ : s.1 ≠ i₂ := fun hEq ↦ hT₁.2.1 (hEq ▸ hs.1)
    have hi₁₃ : s.1 ≠ i₃ := fun hEq ↦ hT₁.2.2 (hEq ▸ hs.1)
    have hS_reg := fourPartiteSetupOf_isRegular hP hδ0 hd0 hp_pos hi₁₀ hi₀₂ hi₀₃ hi₁₂ hi₁₃ hi₂₃
      hs.2.1 hs.2.2
    have hext := fourPartite_tightPath_extension hS_reg hε_ext hδ_ext
    have hmW : (S_of s).W = P.part i₀ := rfl
    have hmX : #(S_of s).X = m := hpart_eq s.1 i₀
    have hmY : #(S_of s).Y = m := hpart_eq i₂ i₀
    have hmZ : #(S_of s).Z = m := hpart_eq i₃ i₀
    have hfilt_eq : (S_of s).W.filter (fun w ↦ @decide (
        d ^ 2 * p ^ 2 * (#(S_of s).X : ℝ) * (#(S_of s).Y : ℝ) * (#(S_of s).Z : ℝ) /
            (4 * (ℓ : ℝ) ^ 3) ≤
          (tightPathExtCount (S_of s) H w : ℝ)) (Classical.propDecidable _)) = W_good s := by
      ext w
      rw [mem_filter, hmW, hmX, hmY, hmZ, decide_eq_true_eq]
      dsimp only [W_good]
      rw [mem_filter]
      have heq_mul : d ^ 2 * p ^ 2 * (m : ℝ) * (m : ℝ) * (m : ℝ) / (4 * (ℓ : ℝ) ^ 3) =
          d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3) := by ring
      rw [heq_mul]
    rw [hfilt_eq, hmW] at hext
    exact hext
  let X_good : Finset V :=
    (P.part i₀).filter fun v₀ ↦ (1 / 2 : ℝ) * (#M₁ : ℝ) ≤ (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ)
  have hX_good_sub : X_good ⊆ P.part i₀ := filter_subset _ _
  have hdouble :
      ∑ s ∈ M₁, (#(W_good s) : ℝ) =
        ∑ v₀ ∈ P.part i₀, (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ) := by
    have hdouble_nat :
        ∑ s ∈ M₁, #(W_good s) = ∑ v₀ ∈ P.part i₀, #(M₁.filter fun s ↦ v₀ ∈ W_good s) := by
      have h1 : ∀ s ∈ M₁, #(W_good s) = ∑ v₀ ∈ P.part i₀, if v₀ ∈ W_good s then 1 else 0 := by
        intro s _
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _),
          card_eq_sum_ones]
      have h2 : ∀ v₀ ∈ P.part i₀,
          #(M₁.filter fun s ↦ v₀ ∈ W_good s) = ∑ s ∈ M₁, if v₀ ∈ W_good s then 1 else 0 := by
        intro v₀ _
        rw [card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    exact_mod_cast hdouble_nat
  have hsum_ge : (7 / 8 : ℝ) * (#M₁ : ℝ) * (m : ℝ) ≤ ∑ s ∈ M₁, (#(W_good s) : ℝ) := by
    calc
      (7 / 8 : ℝ) * (#M₁ : ℝ) * (m : ℝ)
        = ∑ _s ∈ M₁, (7 / 8 : ℝ) * (m : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ M₁, (#(W_good s) : ℝ) := sum_le_sum hW_good_card
  have hsum_le :
      ∑ v₀ ∈ P.part i₀, (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ) ≤
        (#X_good : ℝ) * (#M₁ : ℝ) +
          ((m : ℝ) - (#X_good : ℝ)) * ((1 / 2 : ℝ) * (#M₁ : ℝ)) := by
    have hsplit := sum_sdiff (s₁ := X_good) (s₂ := P.part i₀) hX_good_sub
      (f := fun v₀ ↦ (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ))
    have hcard_sd : (#(P.part i₀ \ X_good) : ℝ) = (m : ℝ) - (#X_good : ℝ) := by
      have h : (#(P.part i₀ \ X_good) : ℝ) + (#X_good : ℝ) = (m : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card hX_good_sub
      linarith
    have hbad :
        ∑ v₀ ∈ P.part i₀ \ X_good, (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ) ≤
          ((m : ℝ) - (#X_good : ℝ)) * ((1 / 2 : ℝ) * (#M₁ : ℝ)) := by
      calc
        ∑ v₀ ∈ P.part i₀ \ X_good, (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ)
          ≤ ∑ _v₀ ∈ P.part i₀ \ X_good, (1 / 2 : ℝ) * (#M₁ : ℝ) := by
            refine sum_le_sum fun v₀ hv₀ ↦ ?_
            rw [mem_sdiff] at hv₀
            by_contra! hlt
            exact hv₀.2 (mem_filter.mpr ⟨hv₀.1, hlt.le⟩)
        _ = ((m : ℝ) - (#X_good : ℝ)) * ((1 / 2 : ℝ) * (#M₁ : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, hcard_sd]
    have hgood :
        ∑ v₀ ∈ X_good, (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ) ≤
          (#X_good : ℝ) * (#M₁ : ℝ) := by
      calc
        ∑ v₀ ∈ X_good, (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ)
          ≤ ∑ _v₀ ∈ X_good, (#M₁ : ℝ) :=
            sum_le_sum fun _ _ ↦ by exact_mod_cast card_filter_le M₁ _
        _ = (#X_good : ℝ) * (#M₁ : ℝ) := by rw [sum_const, nsmul_eq_mul]
    linarith
  have hX_good_card : (3 / 4 : ℝ) * (m : ℝ) ≤ (#X_good : ℝ) := by
    have hcomb :
        (3 / 8 : ℝ) * (m : ℝ) * (#M₁ : ℝ) ≤ (1 / 2 : ℝ) * (#X_good : ℝ) * (#M₁ : ℝ) := by
      linarith
    linarith [le_of_mul_le_mul_right hcomb hM₁_pos]
  refine ⟨X_good, hX_good_sub, hX_good_card, fun v₀ hv₀ ↦ ?_⟩
  have hv₀_part : v₀ ∈ P.part i₀ := hX_good_sub hv₀
  have hMv_ge : (1 / 2 : ℝ) * (#M₁ : ℝ) ≤ (#(M₁.filter fun s ↦ v₀ ∈ W_good s) : ℝ) :=
    (mem_filter.mp hv₀).2
  let M_v := M₁.filter fun s ↦ v₀ ∈ W_good s
  let Ext (s : Fin t × Fin ℓ × Fin ℓ) : Finset (V × V × V) :=
    (P.part s.1 ×ˢ P.part i₂ ×ˢ P.part i₃).filter fun t ↦
      (S_of s).P.Adj v₀ t.1 ∧ (S_of s).P.Adj t.1 t.2.1 ∧ (S_of s).P.Adj t.2.1 t.2.2 ∧
        IsTightPath H v₀ t.1 t.2.1 t.2.2
  have hExt_card : ∀ s ∈ M_v,
      d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3) ≤ (#(Ext s) : ℝ) := by
    intro s hs
    have hsW := (mem_filter.mp hs).2
    have hcard_eq : tightPathExtCount (S_of s) H v₀ = #(Ext s) :=
      tightPathExtCount_eq_card (S_of s) H v₀ (Ext s) fun t ↦ by
        dsimp only [Ext]
        rw [mem_filter, mem_product, mem_product]
        tauto
    rw [← hcard_eq]
    exact (mem_filter.mp hsW).2
  have h_le_reach : #(M_v.sigma Ext) ≤ #(reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀) := by
    refine card_le_card_of_injOn (fun x ↦ (x.2.2.1, x.2.2.2)) ?_ ?_
    · rintro ⟨s, v₁, v₂, v₃⟩ hx
      rw [mem_coe, mem_sigma] at hx
      rcases hx with ⟨hsM, htex⟩
      have hs₁ := (mem_filter.mp hsM).1
      rw [mem_leftTriadCandidates_iff] at hs₁
      have hi₁₀ : i₀ ≠ s.1 := fun hEq ↦ hT₁.1 (hEq ▸ hs₁.1)
      have hi₁₂ : s.1 ≠ i₂ := fun hEq ↦ hT₁.2.1 (hEq ▸ hs₁.1)
      have hi₁₃ : s.1 ≠ i₃ := fun hEq ↦ hT₁.2.2 (hEq ▸ hs₁.1)
      rw [mem_filter, mem_product, mem_product] at htex
      rcases htex with ⟨⟨hv₁, hv₂, hv₃⟩, _, _, hadj23, htp⟩
      have hadj_g : (P.pairGraph i₂ i₃ j₂₃).Adj v₂ v₃ :=
        (fourPartiteGraph_adj_cd hp_part hi₁₀ hi₀₃ hi₁₂ hi₁₃ hi₂₃ s.2.1 s.2.2 j₂₃ hv₃).mp
          hadj23
      rw [mem_coe, mem_reachablePairsLeft_iff]
      exact ⟨hv₂, hv₃, hadj_g, v₁, mem_biUnion.mpr ⟨s.1, hs₁.1, hv₁⟩, htp⟩
    · rintro ⟨s, v₁, v₂, v₃⟩ hx ⟨s', v₁', v₂', v₃'⟩ hx' hEq
      rw [mem_coe, mem_sigma] at hx hx'
      rcases hx with ⟨hsM, htex⟩
      rcases hx' with ⟨hsM', htex'⟩
      have hs₁ := (mem_filter.mp hsM).1
      have hs₁' := (mem_filter.mp hsM').1
      rw [mem_leftTriadCandidates_iff] at hs₁ hs₁'
      have hi₁₀ : i₀ ≠ s.1 := fun hEq0 ↦ hT₁.1 (hEq0 ▸ hs₁.1)
      have hi₁₂ : s.1 ≠ i₂ := fun hEq0 ↦ hT₁.2.1 (hEq0 ▸ hs₁.1)
      have hi₁₃ : s.1 ≠ i₃ := fun hEq0 ↦ hT₁.2.2 (hEq0 ▸ hs₁.1)
      have hi₁₀' : i₀ ≠ s'.1 := fun hEq0 ↦ hT₁.1 (hEq0 ▸ hs₁'.1)
      have hi₁₂' : s'.1 ≠ i₂ := fun hEq0 ↦ hT₁.2.1 (hEq0 ▸ hs₁'.1)
      have hi₁₃' : s'.1 ≠ i₃ := fun hEq0 ↦ hT₁.2.2 (hEq0 ▸ hs₁'.1)
      rw [mem_filter, mem_product, mem_product] at htex htex'
      rcases htex with ⟨⟨hv₁, hv₂, hv₃⟩, hadj01, hadj12, _, htp⟩
      rcases htex' with ⟨⟨hv₁', hv₂', hv₃'⟩, hadj01', hadj12', _, htp'⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hv₀₃ : v₀ ≠ v₃ := fun hEq0 ↦
        Finset.disjoint_left.mp (hpart_disj hi₀₃) hv₀_part (hEq0 ▸ hv₃)
      have hv₁_eq : v₁ = v₁' := tightPath_mid_unique_of_k122_free hfree hv₀₃ htp htp'
      subst hv₁_eq
      have hs1_eq : s.1 = s'.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hpart_disj hne) hv₁ hv₁'
      have hadj_01 : (P.pairGraph i₀ s.1 s.2.1).Adj v₀ v₁ :=
        (fourPartiteGraph_adj_ab hp_part hi₁₀ hi₀₂ hi₀₃ hi₁₂ hi₂₃ s.2.1 s.2.2 j₂₃
          hv₀_part).mp hadj01
      have hadj_01' : (P.pairGraph i₀ s.1 s'.2.1).Adj v₀ v₁ := by
        rw [hs1_eq]
        exact (fourPartiteGraph_adj_ab hp_part hi₁₀' hi₀₂ hi₀₃ hi₁₂' hi₂₃ s'.2.1 s'.2.2 j₂₃
          hv₀_part).mp hadj01'
      have hj01_eq : s.2.1 = s'.2.1 :=
        (hp_part.existsUnique_pairGraph_adj hi₁₀ hv₀_part hv₁).unique hadj_01 hadj_01'
      have hadj_12 : (P.pairGraph s.1 i₂ s.2.2).Adj v₁ v₂ :=
        (fourPartiteGraph_adj_bc hp_part hi₁₀ hi₀₂ hi₁₂ hi₁₃ hi₂₃ s.2.1 s.2.2 j₂₃
          hv₁ hv₂).mp hadj12
      have hadj_12' : (P.pairGraph s.1 i₂ s'.2.2).Adj v₁ v₂ := by
        rw [hs1_eq]
        exact (fourPartiteGraph_adj_bc hp_part hi₁₀' hi₀₂ hi₁₂' hi₁₃' hi₂₃ s'.2.1 s'.2.2 j₂₃
          hv₁' hv₂').mp hadj12'
      have hj12_eq : s.2.2 = s'.2.2 :=
        (hp_part.existsUnique_pairGraph_adj hi₁₂ hv₁ hv₂).unique hadj_12 hadj_12'
      have hs_eq : s = s' := Prod.ext hs1_eq (Prod.ext hj01_eq hj12_eq)
      subst hs_eq
      rfl
  have hsum_ext :
      (#M_v : ℝ) * (d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3)) ≤
        (#(M_v.sigma Ext) : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
    calc
      (#M_v : ℝ) * (d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3))
        = ∑ _s ∈ M_v, (d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3)) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ M_v, (#(Ext s) : ℝ) := sum_le_sum hExt_card
  have h_chain :
      (d ^ 2 * η / 65) * (m : ℝ) ^ 2 / (ℓ : ℝ) ≤
        (#M_v : ℝ) * (d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3)) := by
    have hcoeff_nn : 0 ≤ d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3) := by positivity
    have h1 := mul_le_mul_of_nonneg_right
      (le_trans (mul_le_mul_of_nonneg_left hM₁ (by norm_num)) hMv_ge) hcoeff_nn
    have h2 : (d ^ 2 * η / 64) * (64 / 65 : ℝ) * (m : ℝ) ^ 2 / (ℓ : ℝ) ≤
        (d ^ 2 * η / 64) * (p ^ 2 * (t : ℝ) * (m : ℝ)) * (m : ℝ) ^ 2 / (ℓ : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp2tm (by positivity)) (sq_nonneg (m : ℝ))) hℓ0.le
    have hEq1 :
        ((1 / 2 : ℝ) * ((1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ))) *
            (d ^ 2 * p ^ 2 * (m : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 3)) =
          (d ^ 2 * η / 64) * (p ^ 2 * (t : ℝ) * (m : ℝ)) * (m : ℝ) ^ 2 / (ℓ : ℝ) := by
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ0.ne'; field_simp; ring
    have hEq2 : (d ^ 2 * η / 64) * (64 / 65 : ℝ) * (m : ℝ) ^ 2 / (ℓ : ℝ) =
        (d ^ 2 * η / 65) * (m : ℝ) ^ 2 / (ℓ : ℝ) := by ring
    linarith
  exact h_chain.trans (hsum_ext.trans (by exact_mod_cast h_le_reach))

/-- **Claim 4.4**: Given pairwise distinct `i₀, i₂, i₃, i₄, i₅ : Fin t`, disjoint subsets
`T₁, T₆ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅}`, and candidate sets `M₁ = leftTriadCandidates ...`
and `M₆ = rightTriadCandidates ...` each of size at least `(1 / 8) * η * ℓ ^ 2 * t`, at least
half of the vertices `v₀ ∈ P.part i₀` satisfy both
`(d ^ 2 * η / 65) * (#(P.part i₀)) ^ 2 / ℓ ≤ #(reachablePairsLeft ... v₀)` and
`(d ^ 2 * η / 65) * (#(P.part i₀)) ^ 2 / ℓ ≤ #(reachablePairsRight ... v₀)`. -/
theorem card_reachable_pairs_half_part {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {d η τ δ ε p : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 65)
    (hδ0 : 0 < δ) (hδ : δ ≤ d ^ 6 * η ^ 3 / 2 ^ 27)
    (hε0 : 0 < ε) (hε : ε ≤ d ^ 4 * η ^ 2 / (2 ^ 21 * (ℓ : ℝ) ^ 2))
    (hn1 : 1 ≤ Fintype.card V)
    (hp : (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2) ≤ p)
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P)
    {i₀ i₂ i₃ i₄ i₅ : Fin t}
    (hi₀₂ : i₀ ≠ i₂) (hi₀₃ : i₀ ≠ i₃) (hi₀₄ : i₀ ≠ i₄) (hi₀₅ : i₀ ≠ i₅)
    (hi₂₃ : i₂ ≠ i₃) (hi₂₄ : i₂ ≠ i₄) (hi₂₅ : i₂ ≠ i₅)
    (hi₃₄ : i₃ ≠ i₄) (hi₃₅ : i₃ ≠ i₅) (hi₄₅ : i₄ ≠ i₅)
    {j₂₃ j₄₅ : Fin ℓ} {T₁ T₆ : Finset (Fin t)}
    (hT₁ : T₁ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅})
    (hT₆ : T₆ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅})
    (hT_disj : Disjoint T₁ T₆)
    (hM₁ : (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
      (#(leftTriadCandidates (reducedQuintuples H P δ d p) i₀ i₂ i₃ j₂₃ T₁) : ℝ))
    (hM₆ : (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
      (#(rightTriadCandidates (reducedQuintuples H P δ d p) i₀ i₄ i₅ j₄₅ T₆) : ℝ)) :
    ∃ W₀ ⊆ P.part i₀, (1 / 2 : ℝ) * (#(P.part i₀) : ℝ) ≤ (#W₀ : ℝ) ∧
      ∀ v₀ ∈ W₀,
        (d ^ 2 * η / 65) * (#(P.part i₀) : ℝ) ^ 2 / (ℓ : ℝ) ≤
          (#(reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀) : ℝ) ∧
        (d ^ 2 * η / 65) * (#(P.part i₀) : ℝ) ^ 2 / (ℓ : ℝ) ≤
          (#(reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀) : ℝ) := by
  let _ := hτ0; let _ := hε0; let _ := hi₂₄; let _ := hi₂₅
  let _ := hi₃₄; let _ := hi₃₅; let _ := hT_disj
  have hT₁' : i₀ ∉ T₁ ∧ i₂ ∉ T₁ ∧ i₃ ∉ T₁ :=
    ⟨fun h ↦ (mem_sdiff.mp (hT₁ h)).2 (by simp),
     fun h ↦ (mem_sdiff.mp (hT₁ h)).2 (by simp),
     fun h ↦ (mem_sdiff.mp (hT₁ h)).2 (by simp)⟩
  have hT₆' : i₀ ∉ T₆ ∧ i₅ ∉ T₆ ∧ i₄ ∉ T₆ :=
    ⟨fun h ↦ (mem_sdiff.mp (hT₆ h)).2 (by simp),
     fun h ↦ (mem_sdiff.mp (hT₆ h)).2 (by simp),
     fun h ↦ (mem_sdiff.mp (hT₆ h)).2 (by simp)⟩
  have hM₆' : (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
      (#(leftTriadCandidates (reducedQuintuples H P δ d p) i₀ i₅ i₄ j₄₅ T₆) : ℝ) := by
    rw [← card_rightTriadCandidates_eq_left hP.isPairPartition]; exact hM₆
  obtain ⟨W₁, hW₁_sub, hW₁_card, hW₁_good⟩ := card_reachable_pairs_left_three_quarters
    hd0 hd1 hη0 hη1 hτ hδ0 hδ hε hn1 hp hfree hP hi₀₂ hi₀₃ hi₂₃ hT₁' hM₁
  obtain ⟨W₂, hW₂_sub, hW₂_card, hW₂_good⟩ := card_reachable_pairs_left_three_quarters
    hd0 hd1 hη0 hη1 hτ hδ0 hδ hε hn1 hp hfree hP hi₀₅ hi₀₄ hi₄₅.symm hT₆' hM₆'
  refine ⟨W₁ ∩ W₂, inter_subset_left.trans hW₁_sub, ?_, fun v₀ hv₀ ↦ ?_⟩
  · have hu : (#(W₁ ∪ W₂) : ℝ) ≤ (#(P.part i₀) : ℝ) := by
      exact_mod_cast card_le_card (union_subset hW₁_sub hW₂_sub)
    have hadd : (#(W₁ ∩ W₂) : ℝ) + (#(W₁ ∪ W₂) : ℝ) = (#W₁ : ℝ) + (#W₂ : ℝ) := by
      exact_mod_cast card_inter_add_card_union W₁ W₂
    linarith
  · rcases mem_inter.mp hv₀ with ⟨hv₁, hv₂⟩
    refine ⟨hW₁_good v₀ hv₁, ?_⟩
    rw [card_reachablePairsRight_eq_left H hP.isPairPartition]
    exact hW₂_good v₀ hv₂

end Claim44

/-! ### 3. Proposition 2.7: Sparse Counting Lemma for $\mathcal{C}_7^-$ -/

section CountingLemmaProp27

private def allowedRepeatedPairs : Finset (ZMod 7 × ZMod 7) :=
  {(1, 6), (0, 3), (1, 4), (2, 5), (3, 6), (4, 0), (5, 1), (6, 2)}

private lemma card_allowedRepeatedPairs : #allowedRepeatedPairs = 8 := by decide

private lemma zmod7_pair_cases (r s : ZMod 7) (hrs : r ≠ s) :
    (r, s) ∈ allowedRepeatedPairs ∨ (s, r) ∈ allowedRepeatedPairs ∨
      ∃ k : ZMod 7, k ≠ 0 ∧ (r = k - 1 ∨ r = k ∨ r = k + 1) ∧
        (s = k - 1 ∨ s = k ∨ s = k + 1) := by
  revert r s
  decide

private lemma card_noninj_conspiracies_le {t ℓ : ℕ} {Q : Finset (Quintuple t ℓ)}
    (hQ : IsQuintupleSystem Q) :
    (#((conspiracies Q).filter fun c ↦ ¬ Function.Injective c.1) : ℝ) ≤
      8 * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 6 := by
  classical
  set S_bad := (conspiracies Q).filter fun c ↦ ¬ Function.Injective c.1
  let B (p : ZMod 7 × ZMod 7) : Finset (Conspiracy t ℓ) :=
    (conspiracies Q).filter fun c ↦ c.1 p.1 = c.1 p.2
  have hcov : S_bad ⊆ allowedRepeatedPairs.biUnion B := by
    intro c hc
    rcases mem_filter.mp hc with ⟨hcQ, hninj⟩
    have hc_consp := mem_conspiracies_iff.mp hcQ
    unfold Function.Injective at hninj
    push Not at hninj
    rcases hninj with ⟨r, s, hEq, hrs⟩
    rcases zmod7_pair_cases r s hrs with h1 | h2 | ⟨k, hk0, hrk, hsk⟩
    · exact mem_biUnion.mpr ⟨(r, s), h1, mem_filter.mpr ⟨hcQ, hEq⟩⟩
    · exact mem_biUnion.mpr ⟨(s, r), h2, mem_filter.mpr ⟨hcQ, hEq.symm⟩⟩
    · exfalso
      have hq := (isQuintupleSystem_iff.mp hQ) _ (hc_consp.mem_of_ne_zero hk0)
      rcases hrk with rfl | rfl | rfl <;> rcases hsk with h' | h' | h' <;>
        subst h' <;> simp only [ne_eq, not_true_eq_false] at hrs <;>
        first | exact hq.1 hEq | exact hq.2.1 hEq | exact hq.2.2 hEq |
          exact hq.1 hEq.symm | exact hq.2.1 hEq.symm | exact hq.2.2 hEq.symm
  have hB_le : ∀ p ∈ allowedRepeatedPairs, #(B p) ≤ ℓ ^ 7 * t ^ 6 := by
    intro ⟨r, s⟩ hp
    have hrs : r ≠ s := by
      have : ∀ q ∈ allowedRepeatedPairs, q.1 ≠ q.2 := by decide
      exact this (r, s) hp
    let Φ : Conspiracy t ℓ → ({k : ZMod 7 // k ≠ s} → Fin t) × (ZMod 7 → Fin ℓ) :=
      fun c ↦ (fun k ↦ c.1 k.1, c.2)
    have hΦ_inj : Set.InjOn Φ (B (r, s) : Set (Conspiracy t ℓ)) := by
      intro c₁ hc₁ c₂ hc₂ hEq
      have h1 := (mem_filter.mp hc₁).2
      have h2 := (mem_filter.mp hc₂).2
      rcases Prod.mk.inj hEq with ⟨hfst, hsnd⟩
      apply Prod.ext _ hsnd
      funext k
      by_cases hk : k = s
      · subst hk
        calc
          c₁.1 k = c₁.1 r := h1.symm
          _ = c₂.1 r := congrFun hfst ⟨r, hrs⟩
          _ = c₂.1 k := h2
      · exact congrFun hfst ⟨k, hk⟩
    have hcard_le := card_le_card_of_injOn Φ (fun _ _ ↦ mem_univ _) hΦ_inj
    have hcard_sub : Fintype.card {k : ZMod 7 // k ≠ s} = 6 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase s) (fun _ ↦ by simp),
        card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hcard_univ : #(Finset.univ :
        Finset (({k : ZMod 7 // k ≠ s} → Fin t) × (ZMod 7 → Fin ℓ))) = ℓ ^ 7 * t ^ 6 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hcard_sub, ZMod.card,
        Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact hcard_le.trans hcard_univ.le
  have hnat : #S_bad ≤ 8 * (ℓ ^ 7 * t ^ 6) :=
    (card_le_card hcov).trans (card_biUnion_le.trans ((sum_le_sum hB_le).trans_eq (by
      rw [sum_const, card_allowedRepeatedPairs, smul_eq_mul])))
  have hreal : (#S_bad : ℝ) ≤ (8 * (ℓ ^ 7 * t ^ 6) : ℕ) := Nat.cast_le.mpr hnat
  push_cast at hreal
  linarith

private lemma exists_partition_product_ge {α β γ : Type*} [DecidableEq γ]
    (D : Finset (α × β)) (R : Finset γ) (f : α → γ) (g : β → γ)
    (hD : ∀ p ∈ D, f p.1 ∈ R ∧ g p.2 ∈ R ∧ f p.1 ≠ g p.2) :
    ∃ T₁ ⊆ R, #D ≤ 4 * #(D.filter fun p ↦ f p.1 ∈ T₁ ∧ g p.2 ∈ R \ T₁) := by
  classical
  have hgoodT : ∀ p ∈ D,
      4 * #(R.powerset.filter fun T₁ ↦ f p.1 ∈ T₁ ∧ g p.2 ∉ T₁) = #(R.powerset) := by
    intro p hp
    rcases hD p hp with ⟨hp1, hp2, hp12⟩
    have hbij : #(R.powerset.filter fun T₁ ↦ f p.1 ∈ T₁ ∧ g p.2 ∉ T₁) =
        #((R \ {f p.1, g p.2}).powerset) := by
      refine card_bij (fun T₁ _ ↦ T₁ \ {f p.1}) ?_ ?_ ?_
      · intro T₁ hT₁
        rw [mem_filter, mem_powerset] at hT₁
        rw [mem_powerset]
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hxT₁, hx1⟩
        rw [mem_sdiff, mem_insert, mem_singleton]
        refine ⟨hT₁.1 hxT₁, fun h ↦ ?_⟩
        rcases h with rfl | rfl
        · exact hx1 (mem_singleton.mpr rfl)
        · exact hT₁.2.2 hxT₁
      · intro T₁ hT₁ T₁' hT₁' hEq
        calc
          T₁ = insert (f p.1) (T₁ \ {f p.1}) :=
              (insert_sdiff_self_of_mem (mem_filter.mp hT₁).2.1).symm
          _ = insert (f p.1) (T₁' \ {f p.1}) := by rw [hEq]
          _ = T₁' := insert_sdiff_self_of_mem (mem_filter.mp hT₁').2.1
      · intro S hS
        rw [mem_powerset] at hS
        refine ⟨insert (f p.1) S, mem_filter.mpr ⟨mem_powerset.mpr
            (insert_subset hp1 (hS.trans sdiff_subset)), mem_insert_self _ _, ?_⟩, ?_⟩
        · simp only [mem_insert, not_or]
          exact ⟨hp12.symm, fun h ↦ (mem_sdiff.mp (hS h)).2 (by simp)⟩
        · ext x
          simp only [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
            fun hx ↦ ⟨Or.inr hx, fun hEq ↦ (mem_sdiff.mp (hS (hEq ▸ hx))).2 (by simp)⟩⟩
    have hsub2 : ({f p.1, g p.2} : Finset γ) ⊆ R := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact hp1
      · rw [mem_singleton.mp hx']; exact hp2
    have hcard_sd : #(R \ {f p.1, g p.2}) + 2 = #R := by
      rw [← card_pair hp12]; exact card_sdiff_add_card_eq_card hsub2
    rw [hbij, card_powerset, card_powerset, ← hcard_sd, pow_add]; ring
  have hdouble :
      ∑ p ∈ D, #(R.powerset.filter fun T₁ ↦ f p.1 ∈ T₁ ∧ g p.2 ∉ T₁) =
        ∑ T₁ ∈ R.powerset, #(D.filter fun p ↦ f p.1 ∈ T₁ ∧ g p.2 ∈ R \ T₁) := by
    have hL : ∀ p ∈ D, #(R.powerset.filter fun T₁ ↦ f p.1 ∈ T₁ ∧ g p.2 ∉ T₁) =
        ∑ T₁ ∈ R.powerset, if f p.1 ∈ T₁ ∧ g p.2 ∉ T₁ then 1 else 0 := fun _ _ ↦ by
      rw [card_filter]
    have hR : ∀ T₁ ∈ R.powerset, #(D.filter fun p ↦ f p.1 ∈ T₁ ∧ g p.2 ∈ R \ T₁) =
        ∑ p ∈ D, if f p.1 ∈ T₁ ∧ g p.2 ∉ T₁ then 1 else 0 := fun T₁ _ ↦ by
      rw [card_filter]
      refine sum_congr rfl fun p hp ↦ ?_
      simp only [mem_sdiff, (hD p hp).2.1, true_and]
    rw [sum_congr rfl hL, sum_comm, sum_congr rfl hR]
  have hsum_eq : #D * #(R.powerset) =
      4 * ∑ T₁ ∈ R.powerset, #(D.filter fun p ↦ f p.1 ∈ T₁ ∧ g p.2 ∈ R \ T₁) := by
    calc
      #D * #(R.powerset)
        = ∑ _p ∈ D, #(R.powerset) := by rw [sum_const, smul_eq_mul]
      _ = ∑ p ∈ D, 4 * #(R.powerset.filter fun T₁ ↦ f p.1 ∈ T₁ ∧ g p.2 ∉ T₁) :=
          sum_congr rfl fun p hp ↦ (hgoodT p hp).symm
      _ = 4 * ∑ p ∈ D, #(R.powerset.filter fun T₁ ↦ f p.1 ∈ T₁ ∧ g p.2 ∉ T₁) := by rw [mul_sum]
      _ = 4 * ∑ T₁ ∈ R.powerset, #(D.filter fun p ↦ f p.1 ∈ T₁ ∧ g p.2 ∈ R \ T₁) := by
          rw [hdouble]
  by_contra! hlt
  have hpow_ne : R.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset R)⟩
  have hsum_lt := sum_lt_sum_of_nonempty hpow_ne fun T₁ hT₁ ↦ hlt T₁ (mem_powerset.mp hT₁)
  rw [sum_const, smul_eq_mul, mul_comm #(R.powerset) #D] at hsum_lt
  rw [← mul_sum] at hsum_lt
  omega

private lemma exists_common_fiber_and_partition {t ℓ : ℕ} {η : ℝ}
    {Q : Finset (Quintuple t ℓ)} (hQ : IsQuintupleSystem Q)
    (hη0 : 0 < η) (ht1 : 1 ≤ t) (hℓ1 : 1 ≤ ℓ) (ht : 16 / η ≤ (t : ℝ))
    (hconsp : η * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 ≤ (#(conspiracies Q) : ℝ)) :
    ∃ (i₀ i₂ i₃ i₄ i₅ : Fin t) (j₂₃ j₃₄ j₄₅ : Fin ℓ) (T₁ T₆ : Finset (Fin t)),
      i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₀ ≠ i₄ ∧ i₀ ≠ i₅ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₂ ≠ i₅ ∧
        i₃ ≠ i₄ ∧ i₃ ≠ i₅ ∧ i₄ ≠ i₅ ∧
      T₁ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅} ∧
      T₆ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅} ∧
      Disjoint T₁ T₆ ∧
      (i₂, i₃, i₄, j₂₃, j₃₄) ∈ Q ∧ (i₃, i₄, i₅, j₃₄, j₄₅) ∈ Q ∧
      (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤ (#(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) : ℝ) ∧
      (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
        (#(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆) : ℝ) := by
  classical
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  set C := (conspiracies Q).filter fun c ↦ Function.Injective c.1
  have hC_ge : (1 / 2 : ℝ) * η * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 ≤ (#C : ℝ) := by
    have hsplit : #C + #((conspiracies Q).filter fun c ↦ ¬ Function.Injective c.1) =
        #(conspiracies Q) :=
      card_filter_add_card_filter_not (s := conspiracies Q) (p := fun c ↦ Function.Injective c.1)
    have hbad := card_noninj_conspiracies_le hQ
    have h16 : 16 ≤ η * (t : ℝ) := by linarith [(div_le_iff₀ hη0).mp ht]
    have h8_le : 8 * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 6 ≤ (1 / 2 : ℝ) * η * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 := by
      have hmul := mul_le_mul_of_nonneg_right h16
        (show 0 ≤ (1 / 2 : ℝ) * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 6 by positivity)
      linarith
    have hsplitR : (#C : ℝ) + (#((conspiracies Q).filter fun c ↦ ¬ Function.Injective c.1) : ℝ) =
        (#(conspiracies Q) : ℝ) := by exact_mod_cast hsplit
    linarith
  let proj : Conspiracy t ℓ → Fin t × Fin t × Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ × Fin ℓ :=
    fun c ↦ (c.1 0, c.1 2, c.1 3, c.1 4, c.1 5, c.2 2, c.2 3, c.2 4)
  let fiber (a) := C.filter fun c ↦ proj c = a
  have hcard_target :
      (#(Finset.univ :
        Finset (Fin t × Fin t × Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ × Fin ℓ)) : ℝ) =
          (t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3 := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have hex_fiber :
      ∃ a, (#C : ℝ) ≤ (#(fiber a) : ℝ) * ((t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3) := by
    by_contra! hlt
    have hsum_eq : ∑ a ∈ (Finset.univ :
        Finset (Fin t × Fin t × Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ × Fin ℓ)),
          #(fiber a) = #C := by
      simpa only [mem_univ, true_and] using
        (card_eq_sum_card_fiberwise (f := proj) (s := C) (t := Finset.univ)
          fun _ _ ↦ mem_univ _).symm
    have hne : (Finset.univ :
        Finset (Fin t × Fin t × Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ × Fin ℓ)).Nonempty :=
      ⟨(⟨0, ht1⟩, ⟨0, ht1⟩, ⟨0, ht1⟩, ⟨0, ht1⟩, ⟨0, ht1⟩, ⟨0, hℓ1⟩, ⟨0, hℓ1⟩, ⟨0, hℓ1⟩), mem_univ _⟩
    have hsum_lt := sum_lt_sum_of_nonempty hne fun a _ ↦ hlt a
    rw [sum_const, nsmul_eq_mul, hcard_target, ← sum_mul, ← Nat.cast_sum, hsum_eq] at hsum_lt
    linarith
  rcases hex_fiber with ⟨⟨i₀, i₂, i₃, i₄, i₅, j₂₃, j₃₄, j₄₅⟩, hfib⟩
  set C_a := fiber (i₀, i₂, i₃, i₄, i₅, j₂₃, j₃₄, j₄₅)
  have hCa_ge : (1 / 2 : ℝ) * η * (ℓ : ℝ) ^ 4 * (t : ℝ) ^ 2 ≤ (#C_a : ℝ) := by
    have hden_pos : (0 : ℝ) < (t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3 := by positivity
    have hmul : ((1 / 2 : ℝ) * η * (ℓ : ℝ) ^ 4 * (t : ℝ) ^ 2) * ((t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3) ≤
        (#C_a : ℝ) * ((t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3) := by
      calc
        ((1 / 2 : ℝ) * η * (ℓ : ℝ) ^ 4 * (t : ℝ) ^ 2) * ((t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3)
          = (1 / 2 : ℝ) * η * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 := by ring
        _ ≤ (#C : ℝ) := hC_ge
        _ ≤ (#C_a : ℝ) * ((t : ℝ) ^ 5 * (ℓ : ℝ) ^ 3) := hfib
    exact le_of_mul_le_mul_right hmul hden_pos
  have hCa_ne : C_a.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hCa_ge))
  rcases hCa_ne with ⟨c₀, hc₀⟩
  rcases mem_filter.mp hc₀ with ⟨hc₀C, hc₀_proj⟩
  rcases mem_filter.mp hc₀C with ⟨hc₀Q, hc₀_inj⟩
  have h0 : c₀.1 0 = i₀ := congrArg Prod.fst hc₀_proj
  have h2 : c₀.1 2 = i₂ := congrArg (Prod.fst ∘ Prod.snd) hc₀_proj
  have h3 : c₀.1 3 = i₃ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hc₀_proj
  have h4 : c₀.1 4 = i₄ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc₀_proj
  have h5 : c₀.1 5 = i₅ :=
    congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc₀_proj
  have hj23 : c₀.2 2 = j₂₃ :=
    congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc₀_proj
  have hj34 : c₀.2 3 = j₃₄ :=
    congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc₀_proj
  have hj45 : c₀.2 4 = j₄₅ :=
    congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc₀_proj
  have hi₀₂ : i₀ ≠ i₂ := by rw [← h0, ← h2]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₀₃ : i₀ ≠ i₃ := by rw [← h0, ← h3]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₀₄ : i₀ ≠ i₄ := by rw [← h0, ← h4]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₀₅ : i₀ ≠ i₅ := by rw [← h0, ← h5]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₂₃ : i₂ ≠ i₃ := by rw [← h2, ← h3]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₂₄ : i₂ ≠ i₄ := by rw [← h2, ← h4]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₂₅ : i₂ ≠ i₅ := by rw [← h2, ← h5]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₃₄ : i₃ ≠ i₄ := by rw [← h3, ← h4]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₃₅ : i₃ ≠ i₅ := by rw [← h3, ← h5]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hi₄₅ : i₄ ≠ i₅ := by rw [← h4, ← h5]; exact fun h ↦ absurd (hc₀_inj h) (by decide)
  have hq234 : (i₂, i₃, i₄, j₂₃, j₃₄) ∈ Q := by
    have hmem := (mem_conspiracies_iff.mp hc₀Q).mem_of_ne_zero (k := 3) (by decide)
    have hz3 : (3 - 1 : ZMod 7) = 2 ∧ (3 + 1 : ZMod 7) = 4 := by decide
    simpa only [hz3.1, hz3.2, h2, h3, h4, hj23, hj34] using hmem
  have hq345 : (i₃, i₄, i₅, j₃₄, j₄₅) ∈ Q := by
    have hmem := (mem_conspiracies_iff.mp hc₀Q).mem_of_ne_zero (k := 4) (by decide)
    have hz4 : (4 - 1 : ZMod 7) = 3 ∧ (4 + 1 : ZMod 7) = 5 := by decide
    simpa only [hz4.1, hz4.2, h3, h4, h5, hj34, hj45] using hmem
  let ψ : Conspiracy t ℓ → (Fin t × Fin ℓ × Fin ℓ) × (Fin t × Fin ℓ × Fin ℓ) :=
    fun c ↦ ((c.1 1, c.2 0, c.2 1), (c.1 6, c.2 5, c.2 6))
  set D := C_a.image ψ
  have hD_card : #D = #C_a := by
    refine card_image_of_injOn fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_
    have hproj : proj c₁ = proj c₂ := (mem_filter.mp hc₁).2.trans (mem_filter.mp hc₂).2.symm
    apply Prod.ext <;> funext k <;> fin_cases k
    · exact congrArg Prod.fst hproj
    · exact congrArg (Prod.fst ∘ Prod.fst) hEq
    · exact congrArg (Prod.fst ∘ Prod.snd) hproj
    · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hproj
    · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hproj
    · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hproj
    · exact congrArg (Prod.fst ∘ Prod.snd) hEq
    · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.fst) hEq
    · exact congrArg (Prod.snd ∘ Prod.snd ∘ Prod.fst) hEq
    · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hproj
    · exact congrArg
        (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hproj
    · exact congrArg
        (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hproj
    · exact congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hEq
    · exact congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hEq
  let R : Finset (Fin t) := Finset.univ \ {i₀, i₂, i₃, i₄, i₅}
  have hD_mem : ∀ p ∈ D, p.1.1 ∈ R ∧ p.2.1 ∈ R ∧ p.1.1 ≠ p.2.1 ∧
      (i₀, p.1.1, i₂, p.1.2.1, p.1.2.2) ∈ Q ∧ (p.1.1, i₂, i₃, p.1.2.2, j₂₃) ∈ Q ∧
      (i₄, i₅, p.2.1, j₄₅, p.2.2.1) ∈ Q ∧ (i₅, p.2.1, i₀, p.2.2.1, p.2.2.2) ∈ Q := by
    intro p hp
    rcases mem_image.mp hp with ⟨c, hc, rfl⟩
    rcases mem_filter.mp hc with ⟨hcC, hc_proj⟩
    rcases mem_filter.mp hcC with ⟨hcQ, hc_inj⟩
    have hc_consp := mem_conspiracies_iff.mp hcQ
    have hc0 : c.1 0 = i₀ := congrArg Prod.fst hc_proj
    have hc2 : c.1 2 = i₂ := congrArg (Prod.fst ∘ Prod.snd) hc_proj
    have hc3 : c.1 3 = i₃ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hc_proj
    have hc4 : c.1 4 = i₄ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc_proj
    have hc5 : c.1 5 = i₅ :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc_proj
    have hcj23 : c.2 2 = j₂₃ :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc_proj
    have hcj45 : c.2 4 = j₄₅ :=
      congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hc_proj
    have hR_mem : ∀ idx : ZMod 7, idx ≠ 0 → idx ≠ 2 → idx ≠ 3 → idx ≠ 4 → idx ≠ 5 →
        c.1 idx ∈ R := fun idx h0' h2' h3' h4' h5' ↦ by
      rw [mem_sdiff]; refine ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton, ← hc0, ← hc2, ← hc3, ← hc4, ← hc5]
      rintro (h | h | h | h | h)
      · exact h0' (hc_inj h)
      · exact h2' (hc_inj h)
      · exact h3' (hc_inj h)
      · exact h4' (hc_inj h)
      · exact h5' (hc_inj h)
    have h16 : c.1 1 ≠ c.1 6 := fun h ↦ absurd (hc_inj h) (by decide)
    have hz1 : (1 - 1 : ZMod 7) = 0 ∧ (1 + 1 : ZMod 7) = 2 := by decide
    have hz2 : (2 - 1 : ZMod 7) = 1 ∧ (2 + 1 : ZMod 7) = 3 := by decide
    have hz5 : (5 - 1 : ZMod 7) = 4 ∧ (5 + 1 : ZMod 7) = 6 := by decide
    have hz6 : (6 - 1 : ZMod 7) = 5 ∧ (6 + 1 : ZMod 7) = 0 := by decide
    exact ⟨hR_mem 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      hR_mem 6 (by decide) (by decide) (by decide) (by decide) (by decide), h16,
      by simpa only [hz1.1, hz1.2, hc0, hc2] using hc_consp.mem_of_ne_zero (k := 1) (by decide),
      by simpa only [hz2.1, hz2.2, hc2, hc3, hcj23] using
        hc_consp.mem_of_ne_zero (k := 2) (by decide),
      by simpa only [hz5.1, hz5.2, hc4, hc5, hcj45] using
        hc_consp.mem_of_ne_zero (k := 5) (by decide),
      by simpa only [hz6.1, hz6.2, hc5, hc0] using hc_consp.mem_of_ne_zero (k := 6) (by decide)⟩
  obtain ⟨T₁, hT₁_sub, hD_part⟩ := exists_partition_product_ge D R Prod.fst Prod.fst
    fun p hp ↦ ⟨(hD_mem p hp).1, (hD_mem p hp).2.1, (hD_mem p hp).2.2.1⟩
  set T₆ := R \ T₁
  have hprod_nat : #D ≤ 4 * (#(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) *
      #(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆)) := by
    refine hD_part.trans (Nat.mul_le_mul_left 4 ?_)
    rw [← card_product]
    refine card_le_card fun p hp ↦ ?_
    rcases mem_filter.mp hp with ⟨hpD, hp1, hp2⟩
    rcases hD_mem p hpD with ⟨_, _, _, hq1, hq2, hq5, hq6⟩
    exact mem_product.mpr ⟨mem_leftTriadCandidates_iff.mpr ⟨hp1, hq1, hq2⟩,
      mem_rightTriadCandidates_iff.mpr ⟨hp2, hq5, hq6⟩⟩
  have hprod_real :
      (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 4 * (t : ℝ) ^ 2 ≤
        (#(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) : ℝ) *
          (#(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆) : ℝ) := by
    have h4 : (#D : ℝ) ≤ 4 * ((#(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) : ℝ) *
        (#(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆) : ℝ)) := by exact_mod_cast hprod_nat
    rw [hD_card] at h4
    linarith
  have h_univ_card : (#(Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ :
      Finset (Fin t × Fin ℓ × Fin ℓ)) : ℝ) = (ℓ : ℝ) ^ 2 * (t : ℝ) := by
    have h : #(Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin ℓ × Fin ℓ)) =
        ℓ ^ 2 * t := by simp [sq]; ring
    exact_mod_cast h
  have hM₁_up : (#(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) : ℝ) ≤ (ℓ : ℝ) ^ 2 * (t : ℝ) := by
    have hle : #(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) ≤
        #(Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin ℓ × Fin ℓ)) := by
      unfold leftTriadCandidates
      exact card_le_card ((filter_subset _ _).trans (product_subset_product (subset_univ _)
        Subset.rfl))
    exact (Nat.cast_le.mpr hle).trans_eq h_univ_card
  have hM₆_up : (#(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆) : ℝ) ≤ (ℓ : ℝ) ^ 2 * (t : ℝ) := by
    have hle : #(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆) ≤
        #(Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ : Finset (Fin t × Fin ℓ × Fin ℓ)) := by
      unfold rightTriadCandidates
      exact card_le_card ((filter_subset _ _).trans (product_subset_product (subset_univ _)
        Subset.rfl))
    exact (Nat.cast_le.mpr hle).trans_eq h_univ_card
  have hM₁_ge : (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
      (#(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁) : ℝ) := by
    by_contra! hlt
    have hlt1 := mul_lt_mul_of_pos_right hlt (show 0 < (ℓ : ℝ) ^ 2 * (t : ℝ) by positivity)
    have hle2 := mul_le_mul_of_nonneg_left hM₆_up
      (Nat.cast_nonneg #(leftTriadCandidates Q i₀ i₂ i₃ j₂₃ T₁))
    linarith [show ((1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ)) * ((ℓ : ℝ) ^ 2 * (t : ℝ)) =
      (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 4 * (t : ℝ) ^ 2 by ring]
  have hM₆_ge : (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ) ≤
      (#(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆) : ℝ) := by
    by_contra! hlt
    have hlt1 := mul_lt_mul_of_pos_left hlt (show 0 < (ℓ : ℝ) ^ 2 * (t : ℝ) by positivity)
    have hle2 := mul_le_mul_of_nonneg_right hM₁_up
      (Nat.cast_nonneg #(rightTriadCandidates Q i₀ i₄ i₅ j₄₅ T₆))
    linarith [show ((ℓ : ℝ) ^ 2 * (t : ℝ)) * ((1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 2 * (t : ℝ)) =
      (1 / 8 : ℝ) * η * (ℓ : ℝ) ^ 4 * (t : ℝ) ^ 2 by ring]
  exact ⟨i₀, i₂, i₃, i₄, i₅, j₂₃, j₃₄, j₄₅, T₁, T₆,
    hi₀₂, hi₀₃, hi₀₄, hi₀₅, hi₂₃, hi₂₄, hi₂₅, hi₃₄, hi₃₅, hi₄₅,
    hT₁_sub, sdiff_subset, disjoint_sdiff_self_right, hq234, hq345, hM₁_ge, hM₆_ge⟩

private def pairGraphOf {V : Type*} (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma pairGraphOf_bridge_props {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ : ℝ} (H : UniformHypergraph 3 V) {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P) {i₂ i₃ i₄ i₅ : Fin t}
    (hi₂₃ : i₂ ≠ i₃) (hi₂₄ : i₂ ≠ i₄) (hi₂₅ : i₂ ≠ i₅)
    (hi₃₄ : i₃ ≠ i₄) (hi₃₅ : i₃ ≠ i₅) (hi₄₅ : i₄ ≠ i₅)
    (j₂₃ j₃₄ j₄₅ : Fin ℓ) (T₁ T₆ : Finset (Fin t)) (v₀ : V) :
    let Q := pairGraphOf
      (reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀ ∪ reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀)
    Q ≤ fourPartiteGraph P i₂ i₃ i₄ i₅ j₂₃ j₃₄ j₄₅ ∧
      (∀ u ∈ P.part i₂, ∀ v ∈ P.part i₃,
        Q.Adj u v ↔ (u, v) ∈ reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀) ∧
      (∀ u ∈ P.part i₄, ∀ v ∈ P.part i₅,
        Q.Adj u v ↔ (u, v) ∈ reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀) := by
  classical
  have hpart_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  set E_L := reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀
  set E_R := reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀
  set Q := pairGraphOf (E_L ∪ E_R)
  refine ⟨?_, ?_, ?_⟩
  · rintro u v ⟨_, huv | hvu⟩
    · rcases mem_union.mp huv with hL | hR
      · rw [mem_reachablePairsLeft_iff] at hL
        exact (fourPartiteGraph_adj_ab hP hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₄₅ j₂₃ j₃₄ j₄₅ hL.1).mpr hL.2.2.1
      · rw [mem_reachablePairsRight_iff] at hR
        exact (fourPartiteGraph_adj_cd hP hi₂₃ hi₂₅ hi₃₄ hi₃₅ hi₄₅ j₂₃ j₃₄ j₄₅ hR.2.1).mpr hR.2.2.1
    · rcases mem_union.mp hvu with hL | hR
      · rw [mem_reachablePairsLeft_iff] at hL
        exact ((fourPartiteGraph_adj_ab hP hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₄₅ j₂₃ j₃₄ j₄₅ hL.1).mpr
          hL.2.2.1).symm
      · rw [mem_reachablePairsRight_iff] at hR
        exact ((fourPartiteGraph_adj_cd hP hi₂₃ hi₂₅ hi₃₄ hi₃₅ hi₄₅ j₂₃ j₃₄ j₄₅ hR.2.1).mpr
          hR.2.2.1).symm
  · intro u hu v hv
    have huv : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp (hpart_disj hi₂₃) hu (hEq ▸ hv)
    refine ⟨fun hadj ↦ ?_, fun hmem ↦ ⟨huv, Or.inl (mem_union.mpr (Or.inl hmem))⟩⟩
    rcases hadj.2 with h1 | h1 <;> rcases mem_union.mp h1 with hL | hR
    · exact hL
    · rw [mem_reachablePairsRight_iff] at hR
      exact absurd hR.1 (Finset.disjoint_left.mp (hpart_disj hi₂₄) hu)
    · rw [mem_reachablePairsLeft_iff] at hL
      exact absurd hL.2.1 (Finset.disjoint_left.mp (hpart_disj hi₂₃) hu)
    · rw [mem_reachablePairsRight_iff] at hR
      exact absurd hR.1 (Finset.disjoint_left.mp (hpart_disj hi₃₄) hv)
  · intro u hu v hv
    have huv : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp (hpart_disj hi₄₅) hu (hEq ▸ hv)
    refine ⟨fun hadj ↦ ?_, fun hmem ↦ ⟨huv, Or.inl (mem_union.mpr (Or.inr hmem))⟩⟩
    rcases hadj.2 with h1 | h1 <;> rcases mem_union.mp h1 with hL | hR
    · rw [mem_reachablePairsLeft_iff] at hL
      exact absurd hL.1 (Finset.disjoint_left.mp (hpart_disj hi₂₄.symm) hu)
    · exact hR
    · rw [mem_reachablePairsLeft_iff] at hL
      exact absurd hL.1 (Finset.disjoint_left.mp (hpart_disj hi₂₅.symm) hv)
    · rw [mem_reachablePairsRight_iff] at hR
      exact absurd hR.2.1 (Finset.disjoint_left.mp (hpart_disj hi₄₅) hu)

private def pick7 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : α) (k : ZMod 7) : α :=
  match k.val with
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃
  | 4 => a₄
  | 5 => a₅
  | _ => a₆

private lemma isHom_c7Minus_of_tightPaths {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V} (hpL : IsTightPath H v₀ v₁ v₂ v₃)
    (hpM : IsTightPath H v₂ v₃ v₄ v₅) (hpR : IsTightPath H v₀ v₆ v₅ v₄) :
    c7Minus.IsHom H (pick7 v₀ v₁ v₂ v₃ v₄ v₅ v₆) := by
  rw [UniformHypergraph.isHom_iff]
  intro e he
  rcases mem_c7Minus_edges_iff.mp he with ⟨k, hk, rfl⟩
  rw [isTightPath_iff] at hpL hpM hpR
  have hperm : ∀ {a b c a' b' c' : V}, ({a, b, c} : Finset V) = {a', b', c'} →
      ({a, b, c} : Finset V) ∈ H.edges → ({a', b', c'} : Finset V) ∈ H.edges := fun h he ↦ h ▸ he
  have hset_eq : ∀ k : ZMod 7, (tightCycleEdge 7 k).image (pick7 v₀ v₁ v₂ v₃ v₄ v₅ v₆) =
      {pick7 v₀ v₁ v₂ v₃ v₄ v₅ v₆ (k - 1), pick7 v₀ v₁ v₂ v₃ v₄ v₅ v₆ k,
        pick7 v₀ v₁ v₂ v₃ v₄ v₅ v₆ (k + 1)} := fun k ↦ by
    simp only [tightCycleEdge_def, image_insert, image_singleton]
  rw [hset_eq]
  fin_cases k
  · exact absurd rfl hk
  · simp only [pick7]; exact hpL.1
  · simp only [pick7]; exact hpL.2
  · simp only [pick7]; exact hpM.1
  · simp only [pick7]; exact hpM.2
  · simp only [pick7]
    exact hperm (by ext z; simp only [mem_insert, mem_singleton]; tauto) hpR.2
  · simp only [pick7]
    exact hperm (by ext z; simp only [mem_insert, mem_singleton]; tauto) hpR.1

private lemma pairwise_disjoint_pick7_classes {t : ℕ} {i₀ i₂ i₃ i₄ i₅ : Fin t}
    {T₁ T₆ : Finset (Fin t)}
    (hi₀₂ : i₀ ≠ i₂) (hi₀₃ : i₀ ≠ i₃) (hi₀₄ : i₀ ≠ i₄) (hi₀₅ : i₀ ≠ i₅)
    (hi₂₃ : i₂ ≠ i₃) (hi₂₄ : i₂ ≠ i₄) (hi₂₅ : i₂ ≠ i₅)
    (hi₃₄ : i₃ ≠ i₄) (hi₃₅ : i₃ ≠ i₅) (hi₄₅ : i₄ ≠ i₅)
    (hT₁ : T₁ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅})
    (hT₆ : T₆ ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅})
    (hT_disj : Disjoint T₁ T₆) :
    Pairwise fun u₁ u₂ : ZMod 7 ↦
      Disjoint (pick7 {i₀} T₁ {i₂} {i₃} {i₄} {i₅} T₆ u₁)
        (pick7 {i₀} T₁ {i₂} {i₃} {i₄} {i₅} T₆ u₂) := by
  classical
  let slot (x : Fin t) : ZMod 7 :=
    if x = i₀ then 0 else if x = i₂ then 2 else if x = i₃ then 3 else
      if x = i₄ then 4 else if x = i₅ then 5 else if x ∈ T₁ then 1 else 6
  have hslot : ∀ u x, x ∈ pick7 {i₀} T₁ {i₂} {i₃} {i₄} {i₅} T₆ u → slot x = u := by
    intro u x hx
    have hnot5 : ∀ T : Finset (Fin t), T ⊆ Finset.univ \ {i₀, i₂, i₃, i₄, i₅} → x ∈ T →
        x ≠ i₀ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄ ∧ x ≠ i₅ := fun T hT hxT ↦ by
      have hm := (mem_sdiff.mp (hT hxT)).2
      simp only [mem_insert, mem_singleton, not_or] at hm
      exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
    fin_cases u <;> dsimp only [pick7] at hx <;> dsimp only [slot]
    · rw [mem_singleton.mp hx]; simp; rfl
    · change x ∈ T₁ at hx
      obtain ⟨h0, h2, h3, h4, h5⟩ := hnot5 T₁ hT₁ hx
      simp only [h0, h2, h3, h4, h5, hx, ↓reduceIte]; rfl
    · rw [mem_singleton.mp hx, ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀₂.symm)]; simp; rfl
    · rw [mem_singleton.mp hx, ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀₃.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₂₃.symm)]; simp; rfl
    · rw [mem_singleton.mp hx, ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀₄.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₂₄.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₃₄.symm)]; simp; rfl
    · rw [mem_singleton.mp hx, ite_eq_right_iff.mpr (fun h ↦ absurd h hi₀₅.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₂₅.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₃₅.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₄₅.symm)]; simp; rfl
    · obtain ⟨h0, h2, h3, h4, h5⟩ := hnot5 T₆ hT₆ hx
      have hx1 : x ∉ T₁ := Finset.disjoint_right.mp hT_disj hx
      simp only [h0, h2, h3, h4, h5, hx1, ↓reduceIte]; rfl
  intro u₁ u₂ hne
  exact disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ((hslot u₁ x hx₁).symm.trans (hslot u₂ x hx₂))

/-- **Proposition 2.7 (Sparse counting lemma for $\mathcal{C}_7^-$)**: If a $K_{1,2,2}$-free
`3`-uniform hypergraph `H` on `n` vertices admits a `(τ, t, ℓ, ε)`-equitable partition `P` whose
reduced quintuple system `reducedQuintuples H P δ d p` (with `p ≥ n ^ (-1 / 2)`) contains at least
`η * ℓ ^ 7 * t ^ 7` distinct $\mathcal{C}_7^-$-conspiracies, under
`τ ≤ 1 / 65`, `δ ≤ d ^ 6 * η ^ 3 / 2 ^ 27`, `ε ≤ d ^ 4 * η ^ 2 / (2 ^ 21 * ℓ ^ 2)`,
`16 / η ≤ t`, and `lam = d ^ 10 * η ^ 4 / (2 ^ 31 * ℓ ^ 3 * t ^ 5)`, then `H` contains at least
`lam * n ^ 4` copies of $\mathcal{C}_7^-$. -/
theorem sparse_counting_c7Minus {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {d η τ δ ε lam p : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 65)
    (hδ0 : 0 < δ) (hδ : δ ≤ d ^ 6 * η ^ 3 / 2 ^ 27)
    (hε0 : 0 < ε) (hε : ε ≤ d ^ 4 * η ^ 2 / (2 ^ 21 * (ℓ : ℝ) ^ 2))
    (hlam : lam = d ^ 10 * η ^ 4 / (2 ^ 31 * (ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5))
    (ht1 : 1 ≤ t) (hℓ1 : 1 ≤ ℓ) (ht : 16 / η ≤ (t : ℝ))
    (hp : (Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2) ≤ p)
    {H : UniformHypergraph 3 V} (hfree : ¬ k122.Embeds H)
    {P : VertexPairPartition V t ℓ} (hP : IsEquitablePartition τ ε P)
    (hconsp : η * (ℓ : ℝ) ^ 7 * (t : ℝ) ^ 7 ≤
      (#(conspiracies (reducedQuintuples H P δ d p)) : ℝ)) :
    lam * (Fintype.card V : ℝ) ^ 4 ≤ (copyCount c7Minus H : ℝ) := by
  classical
  set n := Fintype.card V
  by_cases hn0 : n = 0
  · rw [hn0, Nat.cast_zero, zero_pow (by decide), mul_zero]
    exact Nat.cast_nonneg _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hp_pos, hp_sq_n⟩ := p_sq_mul_card_ge_one hn1 hp
    set Q_sys := reducedQuintuples H P δ d p
    have hQ_sys : IsQuintupleSystem Q_sys := isQuintupleSystem_reducedQuintuples H P δ d p
    obtain ⟨i₀, i₂, i₃, i₄, i₅, j₂₃, j₃₄, j₄₅, T₁, T₆,
        hi₀₂, hi₀₃, hi₀₄, hi₀₅, hi₂₃, hi₂₄, hi₂₅, hi₃₄, hi₃₅, hi₄₅,
        hT₁, hT₆, hT_disj, hq234, hq345, hM₁, hM₆⟩ :=
      exists_common_fiber_and_partition hQ_sys hη0 ht1 hℓ1 ht hconsp
    obtain ⟨W₀, hW₀_sub, hW₀_card, hW₀_good⟩ := card_reachable_pairs_half_part
      hd0 hd1 hη0 hη1 hτ0 hτ hδ0 hδ hε0 hε hn1 hp hfree hP
      hi₀₂ hi₀₃ hi₀₄ hi₀₅ hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₃₅ hi₄₅ hT₁ hT₆ hT_disj hM₁ hM₆
    have hp_part := hP.isPairPartition
    have hpart_disj := (isPairPartition_iff.mp hp_part).2.2.2.2.1
    have hpart_eq := (isPairPartition_iff.mp hp_part).2.2.2.2.2.2.2.1
    set m := #(P.part i₀)
    have htm_ge : (64 / 65 : ℝ) * (n : ℝ) ≤ (t : ℝ) * (m : ℝ) := by
      have h1 := hp_part.one_sub_tau_mul_card_le i₀; nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    set ζ : ℝ := d ^ 2 * η / 65
    set θ : ℝ := ζ ^ 4 * d ^ 2 / (2 ^ 5 * (ℓ : ℝ) ^ 3)
    have hζ0 : 0 < ζ := by positivity
    have hζ1 : ζ ≤ 1 := by
      have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd0.le hd1
      have h21 : d ^ 2 * η ≤ 1 := by
        have := mul_le_mul hd2 hη1 hη0.le (by norm_num)
        linarith
      dsimp only [ζ]; linarith
    have hε_br : ε ≤ ζ ^ 2 / (2 ^ 8 * (ℓ : ℝ) ^ 2) := by
      have hden : 2 ^ 8 * (ℓ : ℝ) ^ 2 * 65 ^ 2 ≤ 2 ^ 21 * (ℓ : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (ℓ : ℝ)]
      have h1 : d ^ 4 * η ^ 2 / (2 ^ 21 * (ℓ : ℝ) ^ 2) ≤
          d ^ 4 * η ^ 2 / (2 ^ 8 * (ℓ : ℝ) ^ 2 * 65 ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h2 : d ^ 4 * η ^ 2 / (2 ^ 8 * (ℓ : ℝ) ^ 2 * 65 ^ 2) = ζ ^ 2 / (2 ^ 8 * (ℓ : ℝ) ^ 2) := by
        dsimp only [ζ]; ring
      exact hε.trans (h1.trans_eq h2)
    have hδ_br : δ ≤ min (d / 2 ^ 3) (ζ ^ 3 / 2 ^ 8) := by
      have hd5 : d ^ 5 ≤ 1 := pow_le_one₀ hd0.le hd1
      have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη1
      have h53 : d ^ 5 * η ^ 3 ≤ 1 := by
        have := mul_le_mul hd5 hη3 (pow_nonneg hη0.le 3) (by norm_num)
        linarith
      have h63 : d ^ 6 * η ^ 3 ≤ d := by nlinarith [mul_le_mul_of_nonneg_left h53 hd0.le]
      have hconst : (65 ^ 3 * 2 ^ 8 : ℝ) ≤ 2 ^ 27 := by norm_num
      have h1 : d ^ 6 * η ^ 3 / 2 ^ 27 ≤ ζ ^ 3 / 2 ^ 8 := by
        calc
          d ^ 6 * η ^ 3 / 2 ^ 27 ≤ d ^ 6 * η ^ 3 / (65 ^ 3 * 2 ^ 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hconst
          _ = ζ ^ 3 / 2 ^ 8 := by dsimp only [ζ]; ring
      exact le_min (hδ.trans (by nlinarith)) (hδ.trans h1)
    set S_br := fourPartiteSetupOf P i₂ i₃ i₄ i₅ j₂₃ j₃₄ j₄₅
    have hS_reg : S_br.IsRegular H ℓ ε δ d p :=
      fourPartiteSetupOf_isRegular hP hδ0 hd0 hp_pos hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₃₅ hi₄₅ hq234 hq345
    let Q_v (v₀ : V) : SimpleGraph V := pairGraphOf
      (reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀ ∪ reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀)
    let Target (v₀ : V) : Finset (V × V × V × V) :=
      (S_br.W ×ˢ S_br.X ×ˢ S_br.Y ×ˢ S_br.Z).filter fun q ↦
        (Q_v v₀).Adj q.1 q.2.1 ∧ S_br.P.Adj q.2.1 q.2.2.1 ∧ (Q_v v₀).Adj q.2.2.1 q.2.2.2 ∧
          IsTightPath H q.1 q.2.1 q.2.2.1 q.2.2.2
    have hTarget_ge : ∀ v₀ ∈ W₀, θ * p ^ 2 * (m : ℝ) ^ 4 ≤ (#(Target v₀) : ℝ) := by
      intro v₀ hv₀
      obtain ⟨hQv_le, hQv_L, hQv_R⟩ :=
        pairGraphOf_bridge_props H hp_part hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₃₅ hi₄₅ j₂₃ j₃₄ j₄₅ T₁ T₆ v₀
      have he_L : bipEdgeCount (Q_v v₀) S_br.W S_br.X =
          #(reachablePairsLeft H P i₂ i₃ j₂₃ T₁ v₀) := by
        rw [bipEdgeCount_def]; dsimp only [S_br, fourPartiteSetupOf]
        congr 1; ext q; simp only [mem_filter, mem_product]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hadj⟩ ↦ (hQv_L q.1 hq1 q.2 hq2).mp hadj, fun hq ↦ by
          have hq' := hq; rw [mem_reachablePairsLeft_iff] at hq'
          exact ⟨⟨hq'.1, hq'.2.1⟩, (hQv_L q.1 hq'.1 q.2 hq'.2.1).mpr hq⟩⟩
      have he_R : bipEdgeCount (Q_v v₀) S_br.Y S_br.Z =
          #(reachablePairsRight H P i₄ i₅ j₄₅ T₆ v₀) := by
        rw [bipEdgeCount_def]; dsimp only [S_br, fourPartiteSetupOf]
        congr 1; ext q; simp only [mem_filter, mem_product]
        exact ⟨fun ⟨⟨hq1, hq2⟩, hadj⟩ ↦ (hQv_R q.1 hq1 q.2 hq2).mp hadj, fun hq ↦ by
          have hq' := hq; rw [mem_reachablePairsRight_iff] at hq'
          exact ⟨⟨hq'.1, hq'.2.1⟩, (hQv_R q.1 hq'.1 q.2 hq'.2.1).mpr hq⟩⟩
      have hmW : #S_br.W = m := hpart_eq i₂ i₀
      have hmX : #S_br.X = m := hpart_eq i₃ i₀
      have hmY : #S_br.Y = m := hpart_eq i₄ i₀
      have hmZ : #S_br.Z = m := hpart_eq i₅ i₀
      have hWX_ge : ζ * (#S_br.W : ℝ) * (#S_br.X : ℝ) / (ℓ : ℝ) ≤
          (bipEdgeCount (Q_v v₀) S_br.W S_br.X : ℝ) := by
        rw [he_L, hmW, hmX]
        exact (hW₀_good v₀ hv₀).1.trans_eq' (by dsimp only [ζ]; ring)
      have hYZ_ge : ζ * (#S_br.Y : ℝ) * (#S_br.Z : ℝ) / (ℓ : ℝ) ≤
          (bipEdgeCount (Q_v v₀) S_br.Y S_br.Z : ℝ) := by
        rw [he_R, hmY, hmZ]
        exact (hW₀_good v₀ hv₀).2.trans_eq' (by dsimp only [ζ]; ring)
      have hbr := fourPartite_tightPath_bridge hS_reg hζ0 hζ1 hε_br hδ_br rfl hQv_le hWX_ge hYZ_ge
      have hcard_eq : tightPathBridgeCount S_br H (Q_v v₀) = #(Target v₀) :=
        tightPathBridgeCount_eq_card S_br H (Q_v v₀) (Target v₀) fun q ↦ by
          dsimp only [Target]; rw [mem_filter, mem_product, mem_product, mem_product]; tauto
      rw [hcard_eq, hmW, hmX, hmY, hmZ] at hbr
      exact hbr.trans_eq' (by dsimp only [θ]; ring)
    let classOf : ZMod 7 → Finset (Fin t) := pick7 {i₀} T₁ {i₂} {i₃} {i₄} {i₅} T₆
    have hclass_disj : Pairwise fun u₁ u₂ : ZMod 7 ↦ Disjoint (classOf u₁) (classOf u₂) :=
      pairwise_disjoint_pick7_classes hi₀₂ hi₀₃ hi₀₄ hi₀₅ hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₃₅ hi₄₅
        hT₁ hT₆ hT_disj
    let S7 : ZMod 7 → Finset V := fun u ↦ (classOf u).biUnion P.part
    have hS7_disj : Pairwise fun u₁ u₂ : ZMod 7 ↦ Disjoint (S7 u₁) (S7 u₂) := by
      intro u₁ u₂ hne
      rw [disjoint_biUnion_left]
      intro a ha
      rw [disjoint_biUnion_right]
      intro b hb
      exact hpart_disj fun hEq ↦ Finset.disjoint_left.mp (hclass_disj hne) ha (hEq ▸ hb)
    let chooseV₁ (v₀ v₂ v₃ : V) : V :=
      if h : ∃ v₁ ∈ T₁.biUnion P.part, IsTightPath H v₀ v₁ v₂ v₃ then h.choose else v₀
    let chooseV₆ (v₀ v₄ v₅ : V) : V :=
      if h : ∃ v₆ ∈ T₆.biUnion P.part, IsTightPath H v₀ v₆ v₅ v₄ then h.choose else v₀
    let toMap (x : Σ _ : V, V × V × V × V) : ZMod 7 → V :=
      pick7 x.1 (chooseV₁ x.1 x.2.1 x.2.2.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        (chooseV₆ x.1 x.2.2.2.1 x.2.2.2.2)
    have htoMap_inj : Function.Injective toMap := by
      rintro ⟨v₀, v₂, v₃, v₄, v₅⟩ ⟨v₀', v₂', v₃', v₄', v₅'⟩ hEq
      have h0 : v₀ = v₀' := congrFun hEq 0
      have h2 : v₂ = v₂' := congrFun hEq 2
      have h3 : v₃ = v₃' := congrFun hEq 3
      have h4 : v₄ = v₄' := congrFun hEq 4
      have h5 : v₅ = v₅' := congrFun hEq 5
      subst h0 h2 h3 h4 h5; rfl
    set T_hom := (W₀.sigma Target).image toMap
    have hT_hom_spec : ∀ g ∈ T_hom, (∀ u, g u ∈ S7 u) ∧ c7Minus.IsHom H g := by
      intro g hg
      rcases mem_image.mp hg with ⟨⟨v₀, v₂, v₃, v₄, v₅⟩, hx, rfl⟩
      rcases mem_sigma.mp hx with ⟨hv₀, hq⟩
      rw [mem_filter, mem_product, mem_product, mem_product] at hq
      rcases hq with ⟨⟨hv₂, hv₃, hv₄, hv₅⟩, hQ23, _, hQ45, htp2345⟩
      obtain ⟨_, hQv_L, hQv_R⟩ :=
        pairGraphOf_bridge_props H hp_part hi₂₃ hi₂₄ hi₂₅ hi₃₄ hi₃₅ hi₄₅ j₂₃ j₃₄ j₄₅ T₁ T₆ v₀
      have hL := (hQv_L v₂ hv₂ v₃ hv₃).mp hQ23
      have hR := (hQv_R v₄ hv₄ v₅ hv₅).mp hQ45
      rw [mem_reachablePairsLeft_iff] at hL
      rw [mem_reachablePairsRight_iff] at hR
      have hex₁ : ∃ v₁ ∈ T₁.biUnion P.part, IsTightPath H v₀ v₁ v₂ v₃ := hL.2.2.2
      have hex₆ : ∃ v₆ ∈ T₆.biUnion P.part, IsTightPath H v₀ v₆ v₅ v₄ := hR.2.2.2
      have hv₁_mem : chooseV₁ v₀ v₂ v₃ ∈ T₁.biUnion P.part := by
        dsimp only [chooseV₁]; split_ifs; exact ‹∃ v₁ ∈ T₁.biUnion P.part,
          IsTightPath H v₀ v₁ v₂ v₃›.choose_spec.1
      have htp₁ : IsTightPath H v₀ (chooseV₁ v₀ v₂ v₃) v₂ v₃ := by
        dsimp only [chooseV₁]; split_ifs; exact ‹∃ v₁ ∈ T₁.biUnion P.part,
          IsTightPath H v₀ v₁ v₂ v₃›.choose_spec.2
      have hv₆_mem : chooseV₆ v₀ v₄ v₅ ∈ T₆.biUnion P.part := by
        dsimp only [chooseV₆]; split_ifs; exact ‹∃ v₆ ∈ T₆.biUnion P.part,
          IsTightPath H v₀ v₆ v₅ v₄›.choose_spec.1
      have htp₆ : IsTightPath H v₀ (chooseV₆ v₀ v₄ v₅) v₅ v₄ := by
        dsimp only [chooseV₆]; split_ifs; exact ‹∃ v₆ ∈ T₆.biUnion P.part,
          IsTightPath H v₀ v₆ v₅ v₄›.choose_spec.2
      refine ⟨fun u ↦ ?_, isHom_c7Minus_of_tightPaths htp₁ htp2345 htp₆⟩
      fin_cases u <;> dsimp only [toMap, S7, classOf, pick7]
      · exact mem_biUnion.mpr ⟨i₀, mem_singleton_self i₀, hW₀_sub hv₀⟩
      · exact hv₁_mem
      · exact mem_biUnion.mpr ⟨i₂, mem_singleton_self i₂, hv₂⟩
      · exact mem_biUnion.mpr ⟨i₃, mem_singleton_self i₃, hv₃⟩
      · exact mem_biUnion.mpr ⟨i₄, mem_singleton_self i₄, hv₄⟩
      · exact mem_biUnion.mpr ⟨i₅, mem_singleton_self i₅, hv₅⟩
      · exact hv₆_mem
    have hcopy_ge : (#(W₀.sigma Target) : ℝ) ≤ (copyCount c7Minus H : ℝ) := by
      have hcard_hom : #T_hom = #(W₀.sigma Target) := card_image_of_injective _ htoMap_inj
      have hle := card_disjoint_tuples_le_copyCount hS7_disj hT_hom_spec
      rw [hcard_hom] at hle
      exact_mod_cast hle
    have hsigma_ge : (1 / 2 : ℝ) * θ * p ^ 2 * (m : ℝ) ^ 5 ≤ (#(W₀.sigma Target) : ℝ) := by
      rw [card_sigma, Nat.cast_sum]
      calc
        (1 / 2 : ℝ) * θ * p ^ 2 * (m : ℝ) ^ 5
          = ((1 / 2 : ℝ) * (m : ℝ)) * (θ * p ^ 2 * (m : ℝ) ^ 4) := by ring
        _ ≤ (#W₀ : ℝ) * (θ * p ^ 2 * (m : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hW₀_card (by positivity)
        _ = ∑ _v₀ ∈ W₀, (θ * p ^ 2 * (m : ℝ) ^ 4) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v₀ ∈ W₀, (#(Target v₀) : ℝ) := sum_le_sum hTarget_ge
    have hm_lower : (64 / 65 : ℝ) * (n : ℝ) / (t : ℝ) ≤ (m : ℝ) :=
      (div_le_iff₀ ht0).mpr (by linarith)
    have hm5_lower : ((64 / 65 : ℝ) * (n : ℝ) / (t : ℝ)) ^ 5 ≤ (m : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hm_lower 5
    have hconst_le : (1 : ℝ) / 2 ^ 31 ≤ 2 ^ 24 / 65 ^ 9 := by norm_num
    have hcore_nn : 0 ≤ d ^ 10 * η ^ 4 * p ^ 2 * (n : ℝ) ^ 5 / ((ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5) := by
      positivity
    have hfinal_le : lam * (n : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * θ * p ^ 2 * (m : ℝ) ^ 5 := by
      calc
        lam * (n : ℝ) ^ 4
          = lam * (n : ℝ) ^ 4 * 1 := by ring
        _ ≤ lam * (n : ℝ) ^ 4 * (p ^ 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hp_sq_n (by rw [hlam]; positivity)
        _ = ((1 : ℝ) / 2 ^ 31) *
              (d ^ 10 * η ^ 4 * p ^ 2 * (n : ℝ) ^ 5 / ((ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5)) := by
            rw [hlam]; ring
        _ ≤ (2 ^ 24 / 65 ^ 9 : ℝ) *
              (d ^ 10 * η ^ 4 * p ^ 2 * (n : ℝ) ^ 5 / ((ℓ : ℝ) ^ 3 * (t : ℝ) ^ 5)) :=
            mul_le_mul_of_nonneg_right hconst_le hcore_nn
        _ = (1 / 2 : ℝ) * θ * p ^ 2 * ((64 / 65 : ℝ) * (n : ℝ) / (t : ℝ)) ^ 5 := by
            dsimp only [θ, ζ]; ring
        _ ≤ (1 / 2 : ℝ) * θ * p ^ 2 * (m : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left hm5_lower (by positivity)
    exact hfinal_le.trans (hsigma_ge.trans hcopy_ge)

end CountingLemmaProp27

end Papers.arxiv_2608_24740
