module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_24740.ScottPhi
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_24740.BipartiteRegularity

/-!
# Scott Partition Index and Step 1 Refinement (`arXiv:2608.24740v1`)

This module formalizes Scott's partition index (`partitionIndex`), the triad path lower bound for
equitable partitions (`card_triadPaths_ge_of_equitable`), the single-triad irregularity index
boost (`irregular_triad_scottPhi_boost`), the bounded-density irregular-triad count
(`card_irregular_bounded_triads_ge`), and the Step 1 witness refinement (`step1_refinement`) from
Section 6 of Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Partition index and sixfold edge bound**: `partitionIndex`, `partitionIndex_def`,
  `partitionIndex_nonneg`, `sum_supportedEdgeCount_le_six_mul_edges`, and
  `partitionIndex_le_four_mul`.
- **Setup path bound and Step 1 index increment**: `card_triadPaths_ge_of_equitable`,
  `irregular_triad_scottPhi_boost`, `irregularTriads`, `boundedIrregularTriads`,
  `card_irregular_bounded_triads_ge`, and `step1_refinement`.

## Source correspondence

- Section 6 (`sparse-removal.tex`, lines 1603–1648, 1768–1813, 2040–2172): `partitionIndex`,
  `sum_supportedEdgeCount_le_six_mul_edges`, `partitionIndex_le_four_mul`,
  `card_triadPaths_ge_of_equitable`, `irregular_triad_scottPhi_boost`,
  `card_irregular_bounded_triads_ge`, and `step1_refinement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Partition Index and Sixfold Hyperedge Counting -/

section PartitionIndex

private def triadQuintuples (t ℓ : ℕ) : Finset (Quintuple t ℓ) :=
  (Finset.univ : Finset (Quintuple t ℓ)).filter
    fun q ↦ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1

private lemma mem_triadQuintuples_iff {t ℓ : ℕ} {q : Quintuple t ℓ} :
    q ∈ triadQuintuples t ℓ ↔ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 := by
  simp only [triadQuintuples, mem_filter, mem_univ, true_and]

private lemma triadDensity_div_mul_card_triadPaths {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (P : TriadGraph V) (p : ℝ) :
    (triadDensity H P / p) * (#(triadPaths P) : ℝ) = (supportedEdgeCount H P : ℝ) / p := by
  rw [triadDensity_def]
  by_cases h0 : #(triadPaths P) = 0
  · have he0 : supportedEdgeCount H P = 0 :=
      Nat.eq_zero_of_le_zero ((supportedEdgeCount_le_card_triadPaths H P).trans_eq h0)
    simp only [h0, he0, Nat.cast_zero, zero_div, mul_zero]
  · have hpos : (#(triadPaths P) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [div_right_comm, div_mul_cancel₀ _ hpos]

/-- Scott's partition index `\mathrm{Ind}(H; \mathcal{P})` with truncation parameter `D` and
normalizing density `p` over all ordered triads of `P`. -/
noncomputable def partitionIndex {V : Type*} [Fintype V] [DecidableEq V] {t ℓ : ℕ}
    (D p : ℝ) (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) : ℝ :=
  (1 / (6 * (Fintype.card V : ℝ) ^ 3)) *
    ∑ q ∈ (Finset.univ : Finset (Quintuple t ℓ)).filter
        (fun q ↦ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1),
      scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
        (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)

/-- Definitional unfolding of `partitionIndex`. -/
theorem partitionIndex_def {V : Type*} [Fintype V] [DecidableEq V] {t ℓ : ℕ}
    (D p : ℝ) (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) :
    partitionIndex D p H P =
      (1 / (6 * (Fintype.card V : ℝ) ^ 3)) *
        ∑ q ∈ (Finset.univ : Finset (Quintuple t ℓ)).filter
            (fun q ↦ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1),
          scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
            (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) := by
  rfl

/-- Nonnegativity of `partitionIndex D p H P` when `0 ≤ D` and `0 ≤ p`. -/
theorem partitionIndex_nonneg {V : Type*} [Fintype V] [DecidableEq V] {t ℓ : ℕ}
    {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) (H : UniformHypergraph 3 V)
    (P : VertexPairPartition V t ℓ) :
    0 ≤ partitionIndex D p H P := by
  rw [partitionIndex_def]
  refine mul_nonneg (by positivity) (sum_nonneg fun q _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _))
  exact scottPhi_nonneg hD (div_nonneg (triadDensity_nonneg H _) hp)

private lemma card_supporting_quintuples_le_six {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ : ℝ} (H : UniformHypergraph 3 V) {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P) {e : Finset V} (he : e ∈ H.edges) :
    #((triadQuintuples t ℓ).filter fun q ↦
        e ∈ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤ 6 := by
  classical
  have hp_disj := (isPairPartition_iff.mp hP).2.2.2.2.1
  have hg_disj := (isPairPartition_iff.mp hP).2.2.2.2.2.2.2.2.2.2.1
  rcases card_eq_three.mp (H.edge_card e he) with ⟨a, b, c, hab, hac, hbc, rfl⟩
  let S6 : Finset (V × V × V) :=
    {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
  have hS6_card : #S6 ≤ 6 := by
    repeat' refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact le_of_eq (card_singleton _)
  let F := (triadQuintuples t ℓ).filter fun q ↦
    ({a, b, c} : Finset V) ∈ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  have hex : ∀ q ∈ F, ∃ tr : V × V × V,
      tr ∈ triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∧
        ({tr.1, tr.2.1, tr.2.2} : Finset V) = {a, b, c} := by
    intro q hq
    rcases mem_supportedEdges_iff.mp (mem_filter.mp hq).2 with ⟨_, x, y, z, htr, hEq⟩
    exact ⟨(x, y, z), htr, hEq⟩
  let φ : Quintuple t ℓ → V × V × V := fun q ↦
    if hq : q ∈ F then (hex q hq).choose else (a, b, c)
  refine (card_le_card_of_injOn φ (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ hEq ↦ ?_)).trans hS6_card
  · rw [mem_coe] at hq ⊢
    have hφ : φ q = (hex q hq).choose := by
      dsimp only [φ]
      split_ifs with h
      · rfl
      · exact absurd hq h
    obtain ⟨htr, hset⟩ := (hex q hq).choose_spec
    rw [hφ]
    generalize (hex q hq).choose = tr at htr hset ⊢
    rcases mem_triadQuintuples_iff.mp (mem_filter.mp hq).1 with ⟨hij, hik, hjk⟩
    rcases mem_triadPaths_iff.mp htr with ⟨hx, hy, hz, _, _⟩
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z] at hx hy hz
    have hxy : tr.1 ≠ tr.2.1 := fun h ↦ disjoint_left.mp (hp_disj hij) hx (h ▸ hy)
    have hxz : tr.1 ≠ tr.2.2 := fun h ↦ disjoint_left.mp (hp_disj hik) hx (h ▸ hz)
    have hyz : tr.2.1 ≠ tr.2.2 := fun h ↦ disjoint_left.mp (hp_disj hjk) hy (h ▸ hz)
    have hmem : ∀ v ∈ ({tr.1, tr.2.1, tr.2.2} : Finset V), v = a ∨ v = b ∨ v = c := by
      intro v hv
      rw [hset] at hv
      simpa only [mem_insert, mem_singleton] using hv
    rcases tr with ⟨x, y, z⟩
    have hx' := hmem x (mem_insert_self _ _)
    have hy' := hmem y (mem_insert_of_mem (mem_insert_self _ _))
    have hz' := hmem z (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    dsimp only at hxy hxz hyz
    simp only [S6, mem_insert, mem_singleton, Prod.mk.injEq]
    rcases hx' with rfl | rfl | rfl
    · rcases hy' with rfl | rfl | rfl
      · exact absurd rfl hxy
      · rcases hz' with rfl | rfl | rfl
        · exact absurd rfl hxz
        · exact absurd rfl hyz
        · exact Or.inl ⟨rfl, rfl, rfl⟩
      · rcases hz' with rfl | rfl | rfl
        · exact absurd rfl hxz
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact absurd rfl hyz
    · rcases hy' with rfl | rfl | rfl
      · rcases hz' with rfl | rfl | rfl
        · exact absurd rfl hyz
        · exact absurd rfl hxz
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact absurd rfl hxy
      · rcases hz' with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · exact absurd rfl hxz
        · exact absurd rfl hyz
    · rcases hy' with rfl | rfl | rfl
      · rcases hz' with rfl | rfl | rfl
        · exact absurd rfl hyz
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
        · exact absurd rfl hxz
      · rcases hz' with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
        · exact absurd rfl hyz
        · exact absurd rfl hxz
      · exact absurd rfl hxy
  · rw [mem_coe] at hq₁ hq₂
    have h1 : φ q₁ = (hex q₁ hq₁).choose := by
      dsimp only [φ]; split_ifs with h <;> [rfl; exact absurd hq₁ h]
    have h2 : φ q₂ = (hex q₂ hq₂).choose := by
      dsimp only [φ]; split_ifs with h <;> [rfl; exact absurd hq₂ h]
    have htr1 := mem_triadPaths_iff.mp (hex q₁ hq₁).choose_spec.1
    have htr2 := mem_triadPaths_iff.mp (hex q₂ hq₂).choose_spec.1
    simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
      VertexPairPartition.triadOf_rightGraph] at htr1 htr2
    rw [← h1] at htr1
    rw [← h2, ← hEq] at htr2
    rcases mem_triadQuintuples_iff.mp (mem_filter.mp hq₁).1 with ⟨hij₁, _, hjk₁⟩
    have hi : q₁.1 = q₂.1 := by_contra fun hne ↦ disjoint_left.mp (hp_disj hne) htr1.1 htr2.1
    have hj : q₁.2.1 = q₂.2.1 :=
      by_contra fun hne ↦ disjoint_left.mp (hp_disj hne) htr1.2.1 htr2.2.1
    have hk : q₁.2.2.1 = q₂.2.2.1 :=
      by_contra fun hne ↦ disjoint_left.mp (hp_disj hne) htr1.2.2.1 htr2.2.2.1
    rcases q₁ with ⟨i₁, j₁, k₁, α₁, β₁⟩
    rcases q₂ with ⟨i₂, j₂, k₂, α₂, β₂⟩
    dsimp only at hi hj hk hij₁ hjk₁ htr1 htr2
    subst hi; subst hj; subst hk
    have hα : α₁ = α₂ :=
      by_contra fun hne ↦ (hg_disj i₁ j₁ hij₁ hne).le_bot ⟨htr1.2.2.2.1, htr2.2.2.2.1⟩
    have hβ : β₁ = β₂ :=
      by_contra fun hne ↦ (hg_disj j₁ k₁ hjk₁ hne).le_bot ⟨htr1.2.2.2.2, htr2.2.2.2.2⟩
    subst hα; subst hβ; rfl

/-- Every hyperedge of `H` is supported by at most six ordered triads of a `(τ, t, ℓ)`-partition
`P`, so the sum of `supportedEdgeCount` over all ordered triads is at most `6 * #H.edges`. -/
theorem sum_supportedEdgeCount_le_six_mul_edges {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ : ℝ} (H : UniformHypergraph 3 V) {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P) :
    (∑ q ∈ (Finset.univ : Finset (Quintuple t ℓ)).filter
        (fun q ↦ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1),
      supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤
      6 * #H.edges := by
  classical
  change (∑ q ∈ triadQuintuples t ℓ,
      supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) ≤ 6 * #H.edges
  have hterm : ∀ q ∈ triadQuintuples t ℓ,
      supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
        ∑ e ∈ H.edges,
          if e ∈ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
          then 1 else 0 := by
    intro q _
    rw [← card_filter, supportedEdgeCount_def]
    congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun he ↦ ⟨supportedEdges_subset_edges H _ he, he⟩, fun h ↦ h.2⟩
  rw [sum_congr rfl hterm, sum_comm]
  calc
    (∑ e ∈ H.edges, ∑ q ∈ triadQuintuples t ℓ,
        if e ∈ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) then 1 else 0)
      = ∑ e ∈ H.edges,
          #((triadQuintuples t ℓ).filter fun q ↦
            e ∈ supportedEdges H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :=
        sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
    _ ≤ ∑ _e ∈ H.edges, 6 :=
        sum_le_sum fun _ he ↦ card_supporting_quintuples_le_six H hP he
    _ = 6 * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Global upper bound `partitionIndex D p H P ≤ 4 * D` whenever `#H.edges ≤ p * |V| ^ 3`,
`0 ≤ D`, and `0 < p`. -/
theorem partitionIndex_le_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p)
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsPairPartition τ P)
    (hedges : (#H.edges : ℝ) ≤ p * (Fintype.card V : ℝ) ^ 3) :
    partitionIndex D p H P ≤ 4 * D := by
  set n : ℝ := (Fintype.card V : ℝ)
  by_cases hn0 : Fintype.card V = 0
  · simp only [partitionIndex_def, hn0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, div_zero, zero_mul]
    linarith
  · have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hterm : ∀ q ∈ triadQuintuples t ℓ,
        scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
            (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
          (4 * D / p) *
            (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) := by
      intro q _
      set P_tr := P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      have hphi := scottPhi_le_four_mul hD (div_nonneg (triadDensity_nonneg H P_tr) hp.le)
      calc
        scottPhi D (triadDensity H P_tr / p) * (#(triadPaths P_tr) : ℝ)
          ≤ (4 * D * (triadDensity H P_tr / p)) * (#(triadPaths P_tr) : ℝ) :=
            mul_le_mul_of_nonneg_right hphi (Nat.cast_nonneg _)
        _ = 4 * D * ((triadDensity H P_tr / p) * (#(triadPaths P_tr) : ℝ)) := by ring
        _ = 4 * D * ((supportedEdgeCount H P_tr : ℝ) / p) := by
            rw [triadDensity_div_mul_card_triadPaths]
        _ = (4 * D / p) * (supportedEdgeCount H P_tr : ℝ) := by ring
    have hsum_supp :
        (∑ q ∈ triadQuintuples t ℓ,
          (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) ≤
          6 * (#H.edges : ℝ) := by
      exact_mod_cast sum_supportedEdgeCount_le_six_mul_edges H hP
    rw [partitionIndex_def]
    change (1 / (6 * n ^ 3)) * ∑ q ∈ triadQuintuples t ℓ, _ ≤ 4 * D
    calc
      (1 / (6 * n ^ 3)) *
          ∑ q ∈ triadQuintuples t ℓ,
            scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
              (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)
        ≤ (1 / (6 * n ^ 3)) *
            ∑ q ∈ triadQuintuples t ℓ,
              (4 * D / p) *
                (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = (1 / (6 * n ^ 3)) * ((4 * D / p) *
            ∑ q ∈ triadQuintuples t ℓ,
              (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) := by
          rw [← mul_sum]
      _ ≤ (1 / (6 * n ^ 3)) * ((4 * D / p) * (6 * (p * n ^ 3))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (hsum_supp.trans (by linarith)) (by positivity)
      _ = 4 * D := by
          field_simp [hn_pos.ne', hp.ne']

end PartitionIndex

/-! ### 2. Triad Path Lower Bound and Step 1 Irregularity Refinement -/

section Step1Refinement

/-- Lower bound `|V| ^ 3 / (4 * ℓ ^ 2 * t ^ 3) ≤ #(triadPaths (P.triadOf i j k α β))` for any
`(τ, t, ℓ, ε)`-equitable partition `P` with `τ ≤ 1 / 4` and `ε ≤ (8 * ℓ ^ 2)⁻¹`. -/
theorem card_triadPaths_ge_of_equitable {V : Type*} [Fintype V]
    {t ℓ : ℕ} {τ ε : ℝ} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P) (hτ : τ ≤ 1 / 4) (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹)
    {i j k : Fin t} (hij : i ≠ j) (hjk : j ≠ k) (α β : Fin ℓ) :
    (Fintype.card V : ℝ) ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) ≤
      (#(triadPaths (P.triadOf i j k α β)) : ℝ) := by
  rcases isEquitablePartition_iff.mp hP with ⟨hp_part, _, hreg⟩
  rcases isPairPartition_iff.mp hp_part with
    ⟨_, ht, hℓ, _, _, _, _, hpart_eq, _, _, _, _⟩
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (#(P.part i) : ℝ)
  have hj_eq : (#(P.part j) : ℝ) = m := congrArg (Nat.cast : ℕ → ℝ) (hpart_eq j i)
  have hk_eq : (#(P.part k) : ℝ) = m := congrArg (Nat.cast : ℕ → ℝ) (hpart_eq k i)
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hL : IsBipartiteRegular (P.triadOf i j k α β).leftGraph
      (P.triadOf i j k α β).X (P.triadOf i j k α β).Y ε (1 / (ℓ : ℝ)) := by
    simp only [VertexPairPartition.triadOf_leftGraph, VertexPairPartition.triadOf_X,
      VertexPairPartition.triadOf_Y]
    exact hreg i j hij α
  have hR : IsBipartiteRegular (P.triadOf i j k α β).rightGraph
      (P.triadOf i j k α β).Y (P.triadOf i j k α β).Z ε (1 / (ℓ : ℝ)) := by
    simp only [VertexPairPartition.triadOf_rightGraph, VertexPairPartition.triadOf_Y,
      VertexPairPartition.triadOf_Z]
    exact hreg j k hjk β
  have htriad := card_triadPaths_ge_of_regular hℓ hL hR
  simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
    VertexPairPartition.triadOf_Z, hj_eq, hk_eq] at htriad
  have hcoeff : 3 / (4 * (ℓ : ℝ) ^ 2) ≤ 1 / (ℓ : ℝ) ^ 2 - 2 * ε / (ℓ : ℝ) := by
    have hdiv_le : 2 * ε / (ℓ : ℝ) ≤ 2 * ε := div_le_self (by positivity) hℓ1
    have h2ε : 2 * ε ≤ 1 / (4 * (ℓ : ℝ) ^ 2) := by
      have h1 : 2 * ε ≤ 2 * (8 * (ℓ : ℝ) ^ 2)⁻¹ := by linarith
      have h2 : (2 : ℝ) * (8 * (ℓ : ℝ) ^ 2)⁻¹ = 1 / (4 * (ℓ : ℝ) ^ 2) := by ring
      linarith
    have h3 : (1 : ℝ) / (ℓ : ℝ) ^ 2 - 1 / (4 * (ℓ : ℝ) ^ 2) = 3 / (4 * (ℓ : ℝ) ^ 2) := by ring
    linarith
  have hm_ge : (3 / 4 : ℝ) * n ≤ (t : ℝ) * m := by
    have hsub := hp_part.one_sub_tau_mul_card_le i
    have hn_nn : 0 ≤ n := Nat.cast_nonneg _
    nlinarith
  have hm3_ge : n ^ 3 ≤ 3 * ((t : ℝ) * m) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hm_ge 3
    have hn3_nn : 0 ≤ n ^ 3 := by positivity
    linarith [show ((3 / 4 : ℝ) * n) ^ 3 = (27 / 64 : ℝ) * n ^ 3 by ring]
  have hdiv_le : n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) ≤
      (3 / (4 * (ℓ : ℝ) ^ 2)) * (m * m * m) := by
    rw [div_le_iff₀ (by positivity)]
    calc
      n ^ 3 ≤ 3 * ((t : ℝ) * m) ^ 3 := hm3_ge
      _ = (3 / (4 * (ℓ : ℝ) ^ 2)) * (m * m * m) * (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) := by
          field_simp [hℓ_pos.ne']
  exact hdiv_le.trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans htriad)

private def sdiffGraph {V : Type*} (G H : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ H.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private lemma triad_grid_partition {V ι₁ ι₂ : Type*} [DecidableEq V] [Fintype ι₁] [Fintype ι₂]
    (P_tr : TriadGraph V) (GL : ι₁ → SimpleGraph V) (GR : ι₂ → SimpleGraph V)
    (hGL_disj : Pairwise fun a₁ a₂ ↦ Disjoint (GL a₁) (GL a₂))
    (hGL_cov : ∀ x ∈ P_tr.X, ∀ y ∈ P_tr.Y, P_tr.leftGraph.Adj x y ↔ ∃ a, (GL a).Adj x y)
    (hGR_disj : Pairwise fun b₁ b₂ ↦ Disjoint (GR b₁) (GR b₂))
    (hGR_cov : ∀ y ∈ P_tr.Y, ∀ z ∈ P_tr.Z, P_tr.rightGraph.Adj y z ↔ ∃ b, (GR b).Adj y z) :
    ((Finset.univ : Finset (ι₁ × ι₂)) : Set (ι₁ × ι₂)).PairwiseDisjoint
      (fun ab ↦ triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) ∧
    (Finset.univ.biUnion fun ab : ι₁ × ι₂ ↦
      triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) = triadPaths P_tr := by
  refine ⟨fun ab₁ _ ab₂ _ hne ↦ ?_, ?_⟩
  · rw [Function.onFun, disjoint_left]
    intro tr h₁ h₂
    rcases mem_triadPaths_iff.mp h₁ with ⟨_, _, _, hL₁, hR₁⟩
    rcases mem_triadPaths_iff.mp h₂ with ⟨_, _, _, hL₂, hR₂⟩
    apply hne
    have ha : ab₁.1 = ab₂.1 := by_contra fun ha ↦ (hGL_disj ha).le_bot ⟨hL₁, hL₂⟩
    have hb : ab₁.2 = ab₂.2 := by_contra fun hb ↦ (hGR_disj hb).le_bot ⟨hR₁, hR₂⟩
    exact Prod.ext ha hb
  · ext tr
    simp only [mem_biUnion, mem_univ, true_and, mem_triadPaths_iff]
    constructor
    · rintro ⟨ab, hx, hy, hz, hL, hR⟩
      exact ⟨hx, hy, hz, (hGL_cov tr.1 hx tr.2.1 hy).mpr ⟨ab.1, hL⟩,
        (hGR_cov tr.2.1 hy tr.2.2 hz).mpr ⟨ab.2, hR⟩⟩
    · rintro ⟨hx, hy, hz, hL, hR⟩
      rcases (hGL_cov tr.1 hx tr.2.1 hy).mp hL with ⟨a, ha⟩
      rcases (hGR_cov tr.2.1 hy tr.2.2 hz).mp hR with ⟨b, hb⟩
      exact ⟨(a, b), hx, hy, hz, ha, hb⟩

private lemma triad_grid_sums {V ι₁ ι₂ : Type*} [DecidableEq V] [Fintype ι₁] [Fintype ι₂]
    (H : UniformHypergraph 3 V) {P_tr : TriadGraph V} (hdisj : P_tr.IsDisjoint)
    (GL : ι₁ → SimpleGraph V) (GR : ι₂ → SimpleGraph V)
    (hGL_disj : Pairwise fun a₁ a₂ ↦ Disjoint (GL a₁) (GL a₂))
    (hGL_cov : ∀ x ∈ P_tr.X, ∀ y ∈ P_tr.Y, P_tr.leftGraph.Adj x y ↔ ∃ a, (GL a).Adj x y)
    (hGR_disj : Pairwise fun b₁ b₂ ↦ Disjoint (GR b₁) (GR b₂))
    (hGR_cov : ∀ y ∈ P_tr.Y, ∀ z ∈ P_tr.Z, P_tr.rightGraph.Adj y z ↔ ∃ b, (GR b).Adj y z) :
    (∑ ab : ι₁ × ι₂, #(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩)) =
        #(triadPaths P_tr) ∧
      (∑ ab : ι₁ × ι₂,
          supportedEdgeCount H ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) =
        supportedEdgeCount H P_tr := by
  obtain ⟨hpw, hbi⟩ := triad_grid_partition P_tr GL GR hGL_disj hGL_cov hGR_disj hGR_cov
  refine ⟨by rw [← hbi, card_biUnion hpw], ?_⟩
  have hdisj_cell : ∀ ab : ι₁ × ι₂,
      (⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩ : TriadGraph V).IsDisjoint := fun ab ↦ by
    rw [TriadGraph.isDisjoint_iff] at hdisj ⊢; exact hdisj
  rw [supportedEdgeCount_eq_card_filter_triadPaths H hdisj]
  have hterm : ∀ ab : ι₁ × ι₂,
      supportedEdgeCount H ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩ =
        #((triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩).filter
          fun tr ↦ ({tr.1, tr.2.1, tr.2.2} : Finset V) ∈ H.edges) :=
    fun ab ↦ supportedEdgeCount_eq_card_filter_triadPaths H (hdisj_cell ab)
  rw [sum_congr rfl fun ab _ ↦ hterm ab, ← hbi, filter_biUnion, card_biUnion]
  intro ab₁ h₁ ab₂ h₂ hne
  exact (hpw h₁ h₂ hne).mono (filter_subset _ _) (filter_subset _ _)

/-- Single-triad index increment: every `(δ, p)`-irregular disjoint triad `P_tr` of density at
most `δ * D * p` (`D = 48 / δ ^ 2`, `0 < δ ≤ 1 / 4`, `0 < p`, `0 < #(triadPaths P_tr)`) admits
edge-disjoint bipartitions `ΘL` of `P_tr.leftGraph` and `ΘR` of `P_tr.rightGraph` boosting the
path-weighted `scottPhi` sum by at least `δ ^ 3 * #(triadPaths P_tr)`. -/
theorem irregular_triad_scottPhi_boost {V : Type*} [DecidableEq V]
    {δ D p : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hD : D = 48 / δ ^ 2) (hp : 0 < p)
    (H : UniformHypergraph 3 V) {P_tr : TriadGraph V} (hdisj : P_tr.IsDisjoint)
    (hpaths : 0 < #(triadPaths P_tr))
    (hirreg : ¬ IsTriadSelfRegular H δ p P_tr)
    (hdens : triadDensity H P_tr ≤ δ * D * p) :
    ∃ ΘL ΘR : Fin 2 → SimpleGraph V,
      ΘL 0 ⊔ ΘL 1 = P_tr.leftGraph ∧
      Disjoint (ΘL 0) (ΘL 1) ∧
      ΘR 0 ⊔ ΘR 1 = P_tr.rightGraph ∧
      Disjoint (ΘR 0) (ΘR 1) ∧
      (scottPhi D (triadDensity H P_tr / p) + δ ^ 3) * (#(triadPaths P_tr) : ℝ) ≤
        ∑ a : Fin 2, ∑ b : Fin 2,
          scottPhi D (triadDensity H ⟨P_tr.X, P_tr.Y, P_tr.Z, ΘL a, ΘR b⟩ / p) *
            (#(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, ΘL a, ΘR b⟩) : ℝ) := by
  rw [isTriadSelfRegular_iff, isTriadRegular_iff] at hirreg
  push Not at hirreg
  obtain ⟨Q_w, hsub, hQ_paths, hQ_dev⟩ := hirreg
  rcases TriadGraph.isSubtriad_iff.mp hsub with ⟨hQX, hQY, hQZ, hQL, hQR⟩
  let ΘL : Fin 2 → SimpleGraph V := fun a ↦
    if a = 0 then P_tr.leftGraph ⊓ Q_w.leftGraph else sdiffGraph P_tr.leftGraph Q_w.leftGraph
  let ΘR : Fin 2 → SimpleGraph V := fun b ↦
    if b = 0 then P_tr.rightGraph ⊓ Q_w.rightGraph else sdiffGraph P_tr.rightGraph Q_w.rightGraph
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hΘL_sup : ΘL 0 ⊔ ΘL 1 = P_tr.leftGraph := by
    ext u v
    simp only [SimpleGraph.sup_adj, ΘL, ↓reduceIte, h10, SimpleGraph.inf_adj, sdiffGraph]
    by_cases hq : Q_w.leftGraph.Adj u v <;> tauto
  have hΘL_disj : Disjoint (ΘL 0) (ΘL 1) :=
    SimpleGraph.disjoint_left.mpr fun _ _ h0 h1 ↦ h1.2 h0.2
  have hΘR_sup : ΘR 0 ⊔ ΘR 1 = P_tr.rightGraph := by
    ext u v
    simp only [SimpleGraph.sup_adj, ΘR, ↓reduceIte, h10, SimpleGraph.inf_adj, sdiffGraph]
    by_cases hq : Q_w.rightGraph.Adj u v <;> tauto
  have hΘR_disj : Disjoint (ΘR 0) (ΘR 1) :=
    SimpleGraph.disjoint_left.mpr fun _ _ h0 h1 ↦ h1.2 h0.2
  have hΘL_pw : Pairwise fun a₁ a₂ : Fin 2 ↦ Disjoint (ΘL a₁) (ΘL a₂) := fun a₁ a₂ hne ↦ by
    fin_cases a₁ <;> fin_cases a₂
    · exact absurd rfl hne
    · exact hΘL_disj
    · exact hΘL_disj.symm
    · exact absurd rfl hne
  have hΘR_pw : Pairwise fun b₁ b₂ : Fin 2 ↦ Disjoint (ΘR b₁) (ΘR b₂) := fun b₁ b₂ hne ↦ by
    fin_cases b₁ <;> fin_cases b₂
    · exact absurd rfl hne
    · exact hΘR_disj
    · exact hΘR_disj.symm
    · exact absurd rfl hne
  have hΘL_cov : ∀ x ∈ P_tr.X, ∀ y ∈ P_tr.Y, P_tr.leftGraph.Adj x y ↔ ∃ a, (ΘL a).Adj x y := by
    intro x _ y _
    rw [← hΘL_sup, SimpleGraph.sup_adj]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩),
      fun ⟨a, ha⟩ ↦ by fin_cases a <;> [exact Or.inl ha; exact Or.inr ha]⟩
  have hΘR_cov : ∀ y ∈ P_tr.Y, ∀ z ∈ P_tr.Z, P_tr.rightGraph.Adj y z ↔ ∃ b, (ΘR b).Adj y z := by
    intro y _ z _
    rw [← hΘR_sup, SimpleGraph.sup_adj]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩),
      fun ⟨b, hb⟩ ↦ by fin_cases b <;> [exact Or.inl hb; exact Or.inr hb]⟩
  let Θ : Fin 2 → Fin 2 → TriadGraph V := fun a b ↦ ⟨P_tr.X, P_tr.Y, P_tr.Z, ΘL a, ΘR b⟩
  have hΘ00_paths : triadPaths (Θ 0 0) = triadPaths Q_w := by
    ext tr
    simp only [mem_triadPaths_iff, Θ, ΘL, ΘR, ↓reduceIte, SimpleGraph.inf_adj, hQX, hQY, hQZ]
    exact ⟨fun ⟨hx, hy, hz, ⟨_, hL⟩, ⟨_, hR⟩⟩ ↦ ⟨hx, hy, hz, hL, hR⟩,
      fun ⟨hx, hy, hz, hL, hR⟩ ↦
        ⟨hx, hy, hz, ⟨hQL tr.1 hx tr.2.1 hy hL, hL⟩, ⟨hQR tr.2.1 hy tr.2.2 hz hR, hR⟩⟩⟩
  have hΘ00_dens : triadDensity H (Θ 0 0) = triadDensity H Q_w := by
    simp only [triadDensity_def, supportedEdgeCount_def, supportedEdges_def, hΘ00_paths]
  obtain ⟨hsum_paths, hsum_supp⟩ :=
    triad_grid_sums H hdisj ΘL ΘR hΘL_pw hΘL_cov hΘR_pw hΘR_cov
  set K : ℝ := (#(triadPaths P_tr) : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr hpaths
  let w : Fin 2 × Fin 2 → ℝ := fun ab ↦ (#(triadPaths (Θ ab.1 ab.2)) : ℝ) / K
  let x : Fin 2 × Fin 2 → ℝ := fun ab ↦ triadDensity H (Θ ab.1 ab.2) / p
  let x₀ : ℝ := triadDensity H P_tr / p
  have hwsum : ∑ ab : Fin 2 × Fin 2, w ab = 1 := by
    dsimp only [w]
    rw [← sum_div, ← Nat.cast_sum, hsum_paths, div_self hK_pos.ne']
  have hxavg : ∑ ab : Fin 2 × Fin 2, w ab * x ab = x₀ := by
    have hterm : ∀ ab : Fin 2 × Fin 2,
        w ab * x ab = ((supportedEdgeCount H (Θ ab.1 ab.2) : ℝ) / p) / K := by
      intro ab
      dsimp only [w, x]
      calc
        (#(triadPaths (Θ ab.1 ab.2)) : ℝ) / K * (triadDensity H (Θ ab.1 ab.2) / p)
          = (triadDensity H (Θ ab.1 ab.2) / p * (#(triadPaths (Θ ab.1 ab.2)) : ℝ)) / K := by ring
        _ = ((supportedEdgeCount H (Θ ab.1 ab.2) : ℝ) / p) / K := by
            rw [triadDensity_div_mul_card_triadPaths]
    rw [sum_congr rfl fun ab _ ↦ hterm ab, ← sum_div, ← sum_div, ← Nat.cast_sum, hsum_supp]
    dsimp only [x₀, K]
    calc
      (supportedEdgeCount H P_tr : ℝ) / p / (#(triadPaths P_tr) : ℝ)
        = ((triadDensity H P_tr / p) * (#(triadPaths P_tr) : ℝ)) / (#(triadPaths P_tr) : ℝ) := by
            rw [triadDensity_div_mul_card_triadPaths]
      _ = triadDensity H P_tr / p := mul_div_cancel_right₀ _ hK_pos.ne'
  have hx₀_le : x₀ ≤ δ * D := (div_le_iff₀ hp).mpr hdens
  have hw₀ : δ ≤ w (0, 0) := by
    dsimp only [w]
    rw [hΘ00_paths, le_div_iff₀ hK_pos]
    exact hQ_paths
  have hdev : δ < |x (0, 0) - x₀| := by
    dsimp only [x, x₀]
    rw [hΘ00_dens, ← sub_div, abs_div, abs_of_pos hp, lt_div_iff₀ hp]
    exact hQ_dev
  have hboost := scottPhi_irregular_boost Finset.univ ((0 : Fin 2), (0 : Fin 2)) (mem_univ _)
    w x hδ0 hδ1 hD (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hK_pos.le) hwsum
    (fun ab _ ↦ div_nonneg (triadDensity_nonneg H (Θ ab.1 ab.2)) hp.le)
    hxavg hx₀_le hw₀ hdev
  refine ⟨ΘL, ΘR, hΘL_sup, hΘL_disj, hΘR_sup, hΘR_disj, ?_⟩
  refine (mul_le_mul_of_nonneg_right hboost hK_pos.le).trans_eq ?_
  rw [sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  dsimp only [w, x, Θ]
  rw [mul_comm ((#(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, ΘL a, ΘR b⟩) : ℝ) / K),
    mul_assoc, div_mul_cancel₀ _ hK_pos.ne']

/-- Finset of `(δ, p)`-irregular ordered triads of `P`. -/
noncomputable def irregularTriads {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) (δ p : ℝ) :
    Finset (Quintuple t ℓ) := by
  classical
  exact (Finset.univ : Finset (Quintuple t ℓ)).filter fun q ↦
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
    ¬ IsTriadSelfRegular H δ p (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

/-- Membership characterization for `irregularTriads`. -/
@[simp] theorem mem_irregularTriads_iff {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {δ p : ℝ}
    {q : Quintuple t ℓ} :
    q ∈ irregularTriads H P δ p ↔
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
      ¬ IsTriadSelfRegular H δ p (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  classical
  simp [irregularTriads]

/-- Finset of `(δ, p)`-irregular ordered triads of `P` with density at most `δ * D * p`. -/
noncomputable def boundedIrregularTriads {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    (H : UniformHypergraph 3 V) (P : VertexPairPartition V t ℓ) (δ D p : ℝ) :
    Finset (Quintuple t ℓ) := by
  classical
  exact (irregularTriads H P δ p).filter fun q ↦
    triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ δ * D * p

/-- Membership characterization for `boundedIrregularTriads`. -/
@[simp] theorem mem_boundedIrregularTriads_iff {V : Type*} [DecidableEq V] {t ℓ : ℕ}
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ} {δ D p : ℝ}
    {q : Quintuple t ℓ} :
    q ∈ boundedIrregularTriads H P δ D p ↔
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
      ¬ IsTriadSelfRegular H δ p (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∧
      triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ δ * D * p := by
  classical
  simp only [boundedIrregularTriads, mem_filter, mem_irregularTriads_iff]
  tauto

private lemma isTriadSelfRegular_of_card_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (P_tr : TriadGraph V) (hcard0 : Fintype.card V = 0) :
    IsTriadSelfRegular H δ p P_tr := by
  rw [isTriadSelfRegular_iff, isTriadRegular_iff]
  intro Q_sub _ _
  have hemp : ∀ R : TriadGraph V, triadPaths R = ∅ := fun R ↦ by
    rw [eq_empty_iff_forall_notMem]
    intro tr htr
    have hle : #R.X ≤ 0 := hcard0 ▸ card_le_univ R.X
    exact notMem_empty tr.1 (card_eq_zero.mp (Nat.eq_zero_of_le_zero hle) ▸
      (mem_triadPaths_iff.mp htr).1)
  simp only [hemp Q_sub, hemp P_tr, triadDensity_of_triadPaths_empty, sub_self, abs_zero]
  exact mul_nonneg hδ hp

/-- Lower bound `(δ / 2) * ℓ ^ 2 * t ^ 3` on the number of `(δ, p)`-irregular ordered triads of
`P` that also satisfy `triadDensity H (P.triadOf ...) ≤ δ * D * p` (`D = 48 / δ ^ 2`). -/
theorem card_irregular_bounded_triads_ge {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ ε δ D p : ℝ}
    (hδ0 : 0 < δ) (hD : D = 48 / δ ^ 2) (hp : 0 < p)
    (hτ : τ ≤ 1 / 4) (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹)
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P)
    (hedges : (#H.edges : ℝ) ≤ p * (Fintype.card V : ℝ) ^ 3)
    (hirreg : δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (#(irregularTriads H P δ p) : ℝ)) :
    (δ / 2) * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (#(boundedIrregularTriads H P δ D p) : ℝ) := by
  classical
  rcases isPairPartition_iff.mp hP.isPairPartition with
    ⟨_, ht, hℓ, _, _, _, _, _, _, _, _, _⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hirreg_pos : 0 < #(irregularTriads H P δ p) :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hirreg)
  have hn_pos : 0 < Fintype.card V := by
    by_contra hn0
    rcases card_pos.mp hirreg_pos with ⟨q, hq⟩
    exact (mem_irregularTriads_iff.mp hq).2.2.2
      (isTriadSelfRegular_of_card_zero H hδ0.le hp.le _ (by omega))
  set n : ℝ := (Fintype.card V : ℝ)
  let badSet := (irregularTriads H P δ p).filter fun q ↦
    ¬ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ δ * D * p
  have hsplit :
      (#(boundedIrregularTriads H P δ D p) : ℝ) + (#badSet : ℝ) =
        (#(irregularTriads H P δ p) : ℝ) := by
    rw [boundedIrregularTriads]
    exact_mod_cast (irregularTriads H P δ p).card_filter_add_card_filter_not
      (fun q ↦ triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ≤ δ * D * p)
  have hbad_sub : badSet ⊆ triadQuintuples t ℓ := fun q hq ↦ by
    rcases mem_irregularTriads_iff.mp (mem_filter.mp hq).1 with ⟨h1, h2, h3, _⟩
    exact mem_triadQuintuples_iff.mpr ⟨h1, h2, h3⟩
  have hD_pos : 0 < D := by rw [hD]; positivity
  have hbad_term : ∀ q ∈ badSet,
      (δ * D * p) * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) ≤
        (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hq_ir, hnot_le⟩
    rcases mem_irregularTriads_iff.mp hq_ir with ⟨hij, _, hjk, _⟩
    set P_tr := P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have hpath_lb := card_triadPaths_ge_of_equitable hP hτ hε hij hjk q.2.2.2.1 q.2.2.2.2
    have hpath_pos : 0 < (#(triadPaths P_tr) : ℝ) := lt_of_lt_of_le (by positivity) hpath_lb
    have hdens_ge : δ * D * p ≤ triadDensity H P_tr := le_of_not_ge hnot_le
    rw [triadDensity_def, le_div_iff₀ hpath_pos] at hdens_ge
    exact (mul_le_mul_of_nonneg_left hpath_lb (by positivity)).trans hdens_ge
  have hbad_sum :
      (#badSet : ℝ) * ((δ * D * p) * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3))) ≤
        6 * p * n ^ 3 := by
    have hsum_all :
        (∑ q ∈ triadQuintuples t ℓ,
          (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ)) ≤
          6 * (#H.edges : ℝ) := by
      exact_mod_cast sum_supportedEdgeCount_le_six_mul_edges H hP.isPairPartition
    calc
      (#badSet : ℝ) * ((δ * D * p) * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)))
        = ∑ _q ∈ badSet, ((δ * D * p) * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3))) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ badSet,
            (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) :=
          sum_le_sum hbad_term
      _ ≤ ∑ q ∈ triadQuintuples t ℓ,
            (supportedEdgeCount H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ 6 * (#H.edges : ℝ) := hsum_all
      _ ≤ 6 * (p * n ^ 3) := mul_le_mul_of_nonneg_left hedges (by norm_num)
      _ = 6 * p * n ^ 3 := by ring
  have hbad_le : (#badSet : ℝ) ≤ (δ / 2) * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
    have hn_posR : 0 < n := Nat.cast_pos.mpr hn_pos
    have hident :
        ((δ / 2) * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) *
            ((δ * D * p) * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3))) =
          6 * p * n ^ 3 := by
      rw [hD]
      field_simp [hδ0.ne', hℓ_pos.ne', ht_pos.ne']
      ring
    exact le_of_mul_le_mul_right (hbad_sum.trans_eq hident.symm) (by positivity)
  linarith

private lemma triadPaths_flip {V : Type*} [DecidableEq V] (P_tr : TriadGraph V) :
    triadPaths ⟨P_tr.Z, P_tr.Y, P_tr.X, P_tr.rightGraph, P_tr.leftGraph⟩ =
      (triadPaths P_tr).image fun tr ↦ (tr.2.2, tr.2.1, tr.1) := by
  ext tr
  simp only [mem_triadPaths_iff, mem_image, Prod.exists]
  constructor
  · rintro ⟨hx, hy, hz, hL, hR⟩
    exact ⟨tr.2.2, tr.2.1, tr.1, ⟨hz, hy, hx, hR.symm, hL.symm⟩, rfl⟩
  · rintro ⟨x, y, z, ⟨hx, hy, hz, hL, hR⟩, rfl⟩
    exact ⟨hz, hy, hx, hR.symm, hL.symm⟩

private lemma triadOf_reverse_eq {V : Type*} {t ℓ : ℕ} (P : VertexPairPartition V t ℓ)
    (hsym : ∀ (i j : Fin t) (α : Fin ℓ), P.pairGraph i j α = P.pairGraph j i α)
    (i j k : Fin t) (α β : Fin ℓ) :
    P.triadOf k j i β α =
      ⟨(P.triadOf i j k α β).Z, (P.triadOf i j k α β).Y, (P.triadOf i j k α β).X,
        (P.triadOf i j k α β).rightGraph, (P.triadOf i j k α β).leftGraph⟩ := by
  simp only [VertexPairPartition.triadOf_def, hsym k j β, hsym j i α]

private lemma supportedEdgeCount_flip {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (P_tr : TriadGraph V) :
    supportedEdgeCount H ⟨P_tr.Z, P_tr.Y, P_tr.X, P_tr.rightGraph, P_tr.leftGraph⟩ =
      supportedEdgeCount H P_tr := by
  rw [supportedEdgeCount_def, supportedEdgeCount_def, supportedEdges_def, supportedEdges_def]
  congr 1
  ext e
  simp only [mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [triadPaths_flip]
  constructor
  · rintro ⟨tr, htr, hset⟩
    rcases mem_image.mp htr with ⟨s, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [← hset]; ext u; simp only [mem_insert, mem_singleton]; tauto
  · rintro ⟨s, hs, hset⟩
    refine ⟨(s.2.2, s.2.1, s.1), mem_image_of_mem _ hs, ?_⟩
    rw [← hset]; ext u; simp only [mem_insert, mem_singleton]; tauto

private lemma card_triadPaths_flip {V : Type*} (P_tr : TriadGraph V) :
    #(triadPaths ⟨P_tr.Z, P_tr.Y, P_tr.X, P_tr.rightGraph, P_tr.leftGraph⟩) =
      #(triadPaths P_tr) := by
  classical
  rw [triadPaths_flip]
  exact card_image_of_injOn fun t₁ _ t₂ _ hEq ↦ by
    rcases Prod.mk.inj hEq with ⟨hz, hEq'⟩
    rcases Prod.mk.inj hEq' with ⟨hy, hx⟩
    exact Prod.ext hx (Prod.ext hy hz)

private lemma triadDensity_flip {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (P_tr : TriadGraph V) :
    triadDensity H ⟨P_tr.Z, P_tr.Y, P_tr.X, P_tr.rightGraph, P_tr.leftGraph⟩ =
      triadDensity H P_tr := by
  simp only [triadDensity_def, supportedEdgeCount_flip, card_triadPaths_flip]

private lemma isTriadSelfRegular_flip_imp {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {δ p : ℝ} (P_tr : TriadGraph V)
    (hreg : IsTriadSelfRegular H δ p
      ⟨P_tr.Z, P_tr.Y, P_tr.X, P_tr.rightGraph, P_tr.leftGraph⟩) :
    IsTriadSelfRegular H δ p P_tr := by
  rw [isTriadSelfRegular_iff, isTriadRegular_iff] at hreg ⊢
  intro Q_sub hsub hpaths
  let Q_rev : TriadGraph V := ⟨Q_sub.Z, Q_sub.Y, Q_sub.X, Q_sub.rightGraph, Q_sub.leftGraph⟩
  have hsub_rev :
      Q_rev.IsSubtriad ⟨P_tr.Z, P_tr.Y, P_tr.X, P_tr.rightGraph, P_tr.leftGraph⟩ := by
    rcases TriadGraph.isSubtriad_iff.mp hsub with ⟨hX, hY, hZ, hL, hR⟩
    exact TriadGraph.isSubtriad_iff.mpr
      ⟨hZ, hY, hX, fun z hz y hy hadj ↦ (hR y hy z hz hadj.symm).symm,
        fun y hy x hx hadj ↦ (hL x hx y hy hadj.symm).symm⟩
  have hinst := hreg Q_rev hsub_rev
    (by rwa [card_triadPaths_flip Q_sub, card_triadPaths_flip P_tr])
  rwa [triadDensity_flip, triadDensity_flip] at hinst

private lemma scottPhi_sum_le_common_refinement {V ι₁ ι₂ : Type*} [DecidableEq V]
    [Fintype ι₁] [Fintype ι₂] {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p)
    (H : UniformHypergraph 3 V) {P_tr : TriadGraph V} (hdisj : P_tr.IsDisjoint)
    (GL : ι₁ → SimpleGraph V) (GR : ι₂ → SimpleGraph V)
    (hGL_disj : Pairwise fun a₁ a₂ ↦ Disjoint (GL a₁) (GL a₂))
    (hGL_cov : ∀ x ∈ P_tr.X, ∀ y ∈ P_tr.Y, P_tr.leftGraph.Adj x y ↔ ∃ a, (GL a).Adj x y)
    (hGR_disj : Pairwise fun b₁ b₂ ↦ Disjoint (GR b₁) (GR b₂))
    (hGR_cov : ∀ y ∈ P_tr.Y, ∀ z ∈ P_tr.Z, P_tr.rightGraph.Adj y z ↔ ∃ b, (GR b).Adj y z) :
    scottPhi D (triadDensity H P_tr / p) * (#(triadPaths P_tr) : ℝ) ≤
      ∑ ab : ι₁ × ι₂,
        scottPhi D (triadDensity H ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩ / p) *
          (#(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) : ℝ) := by
  obtain ⟨hsum_paths, hsum_supp⟩ :=
    triad_grid_sums H hdisj GL GR hGL_disj hGL_cov hGR_disj hGR_cov
  let w : ι₁ × ι₂ → ℝ :=
    fun ab ↦ (#(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) : ℝ)
  let e : ι₁ × ι₂ → ℝ :=
    fun ab ↦ (supportedEdgeCount H ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩ : ℝ)
  have hzero : ∀ ab ∈ (univ : Finset (ι₁ × ι₂)), w ab = 0 → e ab = 0 := by
    intro ab _ hw0
    have hcard0 : #(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) = 0 :=
      Nat.cast_eq_zero.mp hw0
    have hle := supportedEdgeCount_le_card_triadPaths H
      ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩
    exact Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero (hle.trans_eq hcard0))
  have hjensen := scottPhi_jensen_of_density univ w e hD hp
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _) hzero
  have hw_sum : (∑ ab : ι₁ × ι₂, w ab) = (#(triadPaths P_tr) : ℝ) := by
    dsimp only [w]; rw [← Nat.cast_sum, hsum_paths]
  have he_sum : (∑ ab : ι₁ × ι₂, e ab) = (supportedEdgeCount H P_tr : ℝ) := by
    dsimp only [e]; rw [← Nat.cast_sum, hsum_supp]
  rw [hw_sum, he_sum] at hjensen
  simpa only [w, e, triadDensity_def] using hjensen

private lemma scottPhi_sum_le_common_refinement_subgrid {V ι₁ ι₂ κ₁ κ₂ : Type*}
    [DecidableEq V] [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    {D p : ℝ} (hD : 0 ≤ D) (hp : 0 < p) (H : UniformHypergraph 3 V) {P_tr : TriadGraph V}
    (hdisj : P_tr.IsDisjoint)
    (GL : ι₁ → SimpleGraph V) (GR : ι₂ → SimpleGraph V)
    (FL : ι₁ → κ₁ → SimpleGraph V) (FR : ι₂ → κ₂ → SimpleGraph V)
    (hFL_disj : ∀ a, Pairwise fun c₁ c₂ ↦ Disjoint (FL a c₁) (FL a c₂))
    (hFL_cov : ∀ a, ∀ x ∈ P_tr.X, ∀ y ∈ P_tr.Y, (GL a).Adj x y ↔ ∃ c, (FL a c).Adj x y)
    (hFR_disj : ∀ b, Pairwise fun d₁ d₂ ↦ Disjoint (FR b d₁) (FR b d₂))
    (hFR_cov : ∀ b, ∀ y ∈ P_tr.Y, ∀ z ∈ P_tr.Z, (GR b).Adj y z ↔ ∃ d, (FR b d).Adj y z) :
    ∑ ab : ι₁ × ι₂,
        scottPhi D (triadDensity H ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩ / p) *
          (#(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩) : ℝ) ≤
      ∑ ab : ι₁ × ι₂, ∑ cd : κ₁ × κ₂,
        scottPhi D
          (triadDensity H ⟨P_tr.X, P_tr.Y, P_tr.Z, FL ab.1 cd.1, FR ab.2 cd.2⟩ / p) *
          (#(triadPaths ⟨P_tr.X, P_tr.Y, P_tr.Z, FL ab.1 cd.1, FR ab.2 cd.2⟩) : ℝ) := by
  refine sum_le_sum fun ab _ ↦ ?_
  have hdisj_ab : (⟨P_tr.X, P_tr.Y, P_tr.Z, GL ab.1, GR ab.2⟩ : TriadGraph V).IsDisjoint := by
    rw [TriadGraph.isDisjoint_iff] at hdisj ⊢; exact hdisj
  exact scottPhi_sum_le_common_refinement hD hp H hdisj_ab (FL ab.1) (FR ab.2)
    (hFL_disj ab.1) (hFL_cov ab.1) (hFR_disj ab.2) (hFR_cov ab.2)

private lemma inf_biPartition_disjoint {V ι : Type*}
    (B : ι → Fin 2 → SimpleGraph V) (G : SimpleGraph V)
    (hB_disj : ∀ s, Disjoint (B s 0) (B s 1)) :
    Pairwise fun c₁ c₂ : ι → Fin 2 ↦
      Disjoint (G ⊓ ⨅ s, B s (c₁ s)) (G ⊓ ⨅ s, B s (c₂ s)) := by
  intro c₁ c₂ hne
  rw [SimpleGraph.disjoint_left]
  intro u v h₁ h₂
  have hdiff : ∃ s : ι, c₁ s ≠ c₂ s := by by_contra! hall; exact hne (funext hall)
  rcases hdiff with ⟨s, hs⟩
  have hB1 : (B s (c₁ s)).Adj u v := (SimpleGraph.iInf_adj.mp h₁.2).1 s
  have hB2 : (B s (c₂ s)).Adj u v := (SimpleGraph.iInf_adj.mp h₂.2).1 s
  have h01 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
  rcases h01 (c₁ s) with hc1 | hc1 <;> rcases h01 (c₂ s) with hc2 | hc2
  · exact hs (hc1.trans hc2.symm)
  · exact (hB_disj s).le_bot ⟨hc1 ▸ hB1, hc2 ▸ hB2⟩
  · exact (hB_disj s).symm.le_bot ⟨hc1 ▸ hB1, hc2 ▸ hB2⟩
  · exact hs (hc1.trans hc2.symm)

private lemma inf_biPartition_cov {V ι : Type*}
    (B : ι → Fin 2 → SimpleGraph V) (G : SimpleGraph V)
    (hB_sup : ∀ s, B s 0 ⊔ B s 1 = G) :
    ∀ x y, G.Adj x y ↔ ∃ c : ι → Fin 2, (G ⊓ ⨅ s, B s (c s)).Adj x y := by
  intro x y
  refine ⟨fun hadj ↦ ?_, fun ⟨_, hG, _⟩ ↦ hG⟩
  have hbit : ∀ s : ι, ∃ b : Fin 2, (B s b).Adj x y := fun s ↦ by
    have hadj' : (B s 0 ⊔ B s 1).Adj x y := (hB_sup s).symm ▸ hadj
    exact (SimpleGraph.sup_adj _ _ x y).mp hadj' |>.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  choose c hc using hbit
  exact ⟨c, hadj, SimpleGraph.iInf_adj.mpr ⟨hc, G.ne_of_adj hadj⟩⟩

private lemma inf_biPartition_factor_disjoint {V ι : Type*}
    (B : ι → Fin 2 → SimpleGraph V) (G : SimpleGraph V) (s₀ : ι)
    (hB_disj : ∀ s, Disjoint (B s 0) (B s 1)) (b : Fin 2) :
    Pairwise fun g₁ g₂ : {s : ι // s ≠ s₀} → Fin 2 ↦
      Disjoint
        ((G ⊓ B s₀ b) ⊓ ⨅ r : {s : ι // s ≠ s₀}, B r.1 (g₁ r))
        ((G ⊓ B s₀ b) ⊓ ⨅ r : {s : ι // s ≠ s₀}, B r.1 (g₂ r)) := by
  intro g₁ g₂ hne
  rw [SimpleGraph.disjoint_left]
  intro u v h₁ h₂
  have hdiff : ∃ r : {s : ι // s ≠ s₀}, g₁ r ≠ g₂ r := by
    by_contra! hall; exact hne (funext hall)
  rcases hdiff with ⟨r, hr⟩
  have hB1 : (B r.1 (g₁ r)).Adj u v := (SimpleGraph.iInf_adj.mp h₁.2).1 r
  have hB2 : (B r.1 (g₂ r)).Adj u v := (SimpleGraph.iInf_adj.mp h₂.2).1 r
  have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c ↦ by fin_cases c <;> simp
  rcases h01 (g₁ r) with hc1 | hc1 <;> rcases h01 (g₂ r) with hc2 | hc2
  · exact hr (hc1.trans hc2.symm)
  · exact (hB_disj r.1).le_bot ⟨hc1 ▸ hB1, hc2 ▸ hB2⟩
  · exact (hB_disj r.1).symm.le_bot ⟨hc1 ▸ hB1, hc2 ▸ hB2⟩
  · exact hr (hc1.trans hc2.symm)

private lemma inf_biPartition_factor_cov {V ι : Type*}
    (B : ι → Fin 2 → SimpleGraph V) (G : SimpleGraph V) (s₀ : ι)
    (hB_sup : ∀ s, B s 0 ⊔ B s 1 = G) (b : Fin 2) (x y : V) :
    (B s₀ b).Adj x y ↔
      ∃ g : {s : ι // s ≠ s₀} → Fin 2,
        ((G ⊓ B s₀ b) ⊓ ⨅ r : {s : ι // s ≠ s₀}, B r.1 (g r)).Adj x y := by
  refine ⟨fun hadj_b ↦ ?_, fun ⟨_, ⟨_, hadj_b⟩, _⟩ ↦ hadj_b⟩
  have hadj_G : G.Adj x y := by
    rw [← hB_sup s₀, SimpleGraph.sup_adj]
    fin_cases b <;> [exact Or.inl hadj_b; exact Or.inr hadj_b]
  have hbit : ∀ r : {s : ι // s ≠ s₀}, ∃ c : Fin 2, (B r.1 c).Adj x y := fun r ↦ by
    have hadj' : (B r.1 0 ⊔ B r.1 1).Adj x y := (hB_sup r.1).symm ▸ hadj_G
    exact (SimpleGraph.sup_adj _ _ x y).mp hadj' |>.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  choose g hg using hbit
  exact ⟨g, ⟨hadj_G, hadj_b⟩, SimpleGraph.iInf_adj.mpr ⟨hg, G.ne_of_adj hadj_G⟩⟩

private lemma inf_biPartition_eq_factor {V ι : Type*} [DecidableEq ι]
    (B : ι → Fin 2 → SimpleGraph V) (G : SimpleGraph V) (s₀ : ι) (b : Fin 2)
    (g : {s : ι // s ≠ s₀} → Fin 2) :
    (G ⊓ ⨅ s, B s (if hs : s = s₀ then b else g ⟨s, hs⟩)) =
      ((G ⊓ B s₀ b) ⊓ ⨅ r : {s : ι // s ≠ s₀}, B r.1 (g r)) := by
  ext u v
  simp only [SimpleGraph.inf_adj, SimpleGraph.iInf_adj]
  constructor
  · rintro ⟨hG, ⟨hall, hne⟩⟩
    have hb := hall s₀
    simp only [↓reduceDIte] at hb
    refine ⟨⟨hG, hb⟩, fun r ↦ ?_, hne⟩
    have hr := hall r.1
    split_ifs at hr with h
    · exact absurd h r.2
    · exact hr
  · rintro ⟨⟨hG, hb⟩, ⟨hrest, hne⟩⟩
    refine ⟨hG, fun s ↦ ?_, hne⟩
    by_cases hs : s = s₀
    · subst hs; simpa only [↓reduceDIte] using hb
    · simpa only [hs, ↓reduceDIte] using hrest ⟨s, hs⟩

private noncomputable def factorEquiv {ι : Type*} [DecidableEq ι] (s₀ : ι) :
    (Fin 2 × ({s : ι // s ≠ s₀} → Fin 2)) ≃ (ι → Fin 2) where
  toFun bg s := if hs : s = s₀ then bg.1 else bg.2 ⟨s, hs⟩
  invFun c := (c s₀, fun r ↦ c r.1)
  left_inv bg := by
    rcases bg with ⟨b, g⟩
    ext1
    · simp only [↓reduceDIte]
    · funext r
      dsimp only
      split_ifs with h
      · exact absurd h r.2
      · rfl
  right_inv c := by
    funext s
    by_cases hs : s = s₀
    · subst hs; simp only [↓reduceDIte]
    · simp only [hs, ↓reduceDIte]

/-- Step 1 refinement (Fact 6.5): refining each bipartite pair graph `P.pairGraph i j α` into
`2 ^ (2 * t * ℓ)` subgraphs yields a `(τ, t, ℓ * 2 ^ (2 * t * ℓ))`-partition `Q` on the same
vertex classes `(P.V₀, P.part)` such that `Q.pairEdgeFamily` refines `P.pairEdgeFamily` and
`partitionIndex D p H P + δ ^ 4 / 48 ≤ partitionIndex D p H Q`. -/
theorem step1_refinement {V : Type*} [Fintype V] [DecidableEq V]
    {t ℓ : ℕ} {τ ε δ D p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hD : D = 48 / δ ^ 2) (hp : 0 < p)
    (hτ : τ ≤ 1 / 4) (hε : ε ≤ (8 * (ℓ : ℝ) ^ 2)⁻¹)
    {H : UniformHypergraph 3 V} {P : VertexPairPartition V t ℓ}
    (hP : IsEquitablePartition τ ε P)
    (hedges : (#H.edges : ℝ) ≤ p * (Fintype.card V : ℝ) ^ 3)
    (hirreg : δ * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ (#(irregularTriads H P δ p) : ℝ)) :
    ∃ Q : VertexPairPartition V t (ℓ * 2 ^ (2 * t * ℓ)),
      Q.V₀ = P.V₀ ∧
      Q.part = P.part ∧
      IsPairPartition τ Q ∧
      RefinesFamily Q.pairEdgeFamily P.pairEdgeFamily ∧
      partitionIndex D p H P + δ ^ 4 / 48 ≤ partitionIndex D p H Q := by
  classical
  have hp_part := hP.isPairPartition
  rcases isPairPartition_iff.mp hp_part with
    ⟨hτ0, ht, hℓ, hdisj₀, hdisj_part, hcov_V, hV₀_le, hpart_eq, hPsym, hPcross, hPdisj, hPcov⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hbounded := card_irregular_bounded_triads_ge hδ0 hD hp hτ hε hP hedges hirreg
  have hbounded_pos : 0 < #(boundedIrregularTriads H P δ D p) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hbounded)
  have hn_pos : 0 < Fintype.card V := by
    by_contra hn0
    rcases card_pos.mp hbounded_pos with ⟨q, hq⟩
    exact (mem_boundedIrregularTriads_iff.mp hq).2.2.2.1
      (isTriadSelfRegular_of_card_zero H hδ0.le hp.le _ (by omega))
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_posR : 0 < n := Nat.cast_pos.mpr hn_pos
  let canon : Quintuple t ℓ → Quintuple t ℓ := fun q ↦
    if q.1 < q.2.2.1 then q else (q.2.2.1, q.2.1, q.1, q.2.2.2.2, q.2.2.2.1)
  have hcanon_mem : ∀ q : Quintuple t ℓ,
      q ∈ boundedIrregularTriads H P δ D p → canon q ∈ boundedIrregularTriads H P δ D p := by
    intro ⟨i, j, k, α, β⟩ hq
    rcases mem_boundedIrregularTriads_iff.mp hq with ⟨hij, hik, hjk, hnotreg, hdens⟩
    dsimp only [canon]
    split_ifs with hlt
    · exact hq
    · refine mem_boundedIrregularTriads_iff.mpr ⟨hjk.symm, hik.symm, hij.symm, ?_, ?_⟩
      · intro hreg_rev
        rw [triadOf_reverse_eq P hPsym] at hreg_rev
        exact hnotreg (isTriadSelfRegular_flip_imp H _ hreg_rev)
      · rw [triadOf_reverse_eq P hPsym, triadDensity_flip]
        exact hdens
  have hboost_ex : ∀ q : Quintuple t ℓ,
      ∃ ΘL ΘR : Fin 2 → SimpleGraph V,
        ΘL 0 ⊔ ΘL 1 = P.pairGraph q.1 q.2.1 q.2.2.2.1 ∧
        Disjoint (ΘL 0) (ΘL 1) ∧
        ΘR 0 ⊔ ΘR 1 = P.pairGraph q.2.1 q.2.2.1 q.2.2.2.2 ∧
        Disjoint (ΘR 0) (ΘR 1) ∧
        (q ∈ boundedIrregularTriads H P δ D p →
          (scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) +
              δ ^ 3) * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) ≤
            ∑ a : Fin 2, ∑ b : Fin 2,
              scottPhi D
                (triadDensity H ⟨P.part q.1, P.part q.2.1, P.part q.2.2.1, ΘL a, ΘR b⟩ / p) *
                (#(triadPaths ⟨P.part q.1, P.part q.2.1, P.part q.2.2.1, ΘL a, ΘR b⟩) : ℝ)) := by
    intro q
    by_cases hq : q ∈ boundedIrregularTriads H P δ D p
    · rcases mem_boundedIrregularTriads_iff.mp hq with ⟨hij, hik, hjk, hnotreg, hdens⟩
      have hdisj_tr := hp_part.isDisjoint_triadOf hij hik hjk q.2.2.2.1 q.2.2.2.2
      have hpath_lb := card_triadPaths_ge_of_equitable hP hτ hε hij hjk q.2.2.2.1 q.2.2.2.2
      have hpath_pos : 0 < #(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) :=
        Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hpath_lb)
      obtain ⟨ΘL, ΘR, hLsup, hLdisj, hRsup, hRdisj, hsum⟩ :=
        irregular_triad_scottPhi_boost hδ0 hδ1 hD hp H hdisj_tr hpath_pos hnotreg hdens
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z, VertexPairPartition.triadOf_leftGraph,
        VertexPairPartition.triadOf_rightGraph] at hLsup hRsup hsum
      exact ⟨ΘL, ΘR, hLsup, hLdisj, hRsup, hRdisj, fun _ ↦ hsum⟩
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      refine ⟨fun a ↦ if a = 0 then P.pairGraph q.1 q.2.1 q.2.2.2.1 else ⊥,
        fun b ↦ if b = 0 then P.pairGraph q.2.1 q.2.2.1 q.2.2.2.2 else ⊥, ?_, ?_, ?_, ?_,
        fun hmem ↦ absurd hmem hq⟩
      · simp only [↓reduceIte, h10, sup_bot_eq]
      · simp only [↓reduceIte, h10, disjoint_bot_right]
      · simp only [↓reduceIte, h10, sup_bot_eq]
      · simp only [↓reduceIte, h10, disjoint_bot_right]
  choose ΘL₀ ΘR₀ hΘL₀_sup hΘL₀_disj hΘR₀_sup hΘR₀_disj hΘ_boost using hboost_ex
  let S := Fin 2 × Fin t × Fin ℓ
  let pieceFor : Fin t → Fin t → Fin ℓ → S → Fin 2 → SimpleGraph V :=
    fun i j α s c ↦
      if i = j then ⊥
      else
        let q : Quintuple t ℓ :=
          if s.1 = 0 then (min i j, max i j, s.2.1, α, s.2.2)
          else (max i j, min i j, s.2.1, α, s.2.2)
        if q.1 < q.2.2.1 then ΘL₀ (canon q) c else ΘR₀ (canon q) c
  have hpieceFor_sym : ∀ i j α s c, pieceFor i j α s c = pieceFor j i α s c := by
    intro i j α s c
    dsimp only [pieceFor]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
    · simp only [hij, Ne.symm hij, ↓reduceIte, min_comm i j, max_comm i j]
  have hpieceFor_sup : ∀ i j (hij : i ≠ j) α s,
      pieceFor i j α s 0 ⊔ pieceFor i j α s 1 = P.pairGraph i j α := by
    intro i j hij α s
    dsimp only [pieceFor]
    simp only [hij, ↓reduceIte]
    have hcanon_sup : ∀ (u v w : Fin t) (a b : Fin ℓ),
        (u = i ∧ v = j ∨ u = j ∧ v = i) →
        (if u < w then ΘL₀ (canon (u, v, w, a, b)) 0 else ΘR₀ (canon (u, v, w, a, b)) 0) ⊔
        (if u < w then ΘL₀ (canon (u, v, w, a, b)) 1 else ΘR₀ (canon (u, v, w, a, b)) 1) =
          P.pairGraph i j a := by
      intro u v w a b huv
      have hpair : P.pairGraph u v a = P.pairGraph i j a :=
        huv.elim (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hPsym _ _ a)
      split_ifs with hlt
      · have hc : canon (u, v, w, a, b) = (u, v, w, a, b) := by
          dsimp only [canon]; simp only [hlt, ↓reduceIte]
        rw [hc, hΘL₀_sup, hpair]
      · have hc : canon (u, v, w, a, b) = (w, v, u, b, a) := by
          dsimp only [canon]; simp only [hlt, ↓reduceIte]
        rw [hc, hΘR₀_sup, hPsym v u a, hpair]
    by_cases hs : s.1 = 0 <;> rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [hs, ↓reduceIte, min_eq_left hlt.le, max_eq_right hlt.le]
      exact hcanon_sup i j s.2.1 α s.2.2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hs, ↓reduceIte, min_eq_right hgt.le, max_eq_left hgt.le]
      exact hcanon_sup j i s.2.1 α s.2.2 (Or.inr ⟨rfl, rfl⟩)
    · simp only [hs, ↓reduceIte, min_eq_left hlt.le, max_eq_right hlt.le]
      exact hcanon_sup j i s.2.1 α s.2.2 (Or.inr ⟨rfl, rfl⟩)
    · simp only [hs, ↓reduceIte, min_eq_right hgt.le, max_eq_left hgt.le]
      exact hcanon_sup i j s.2.1 α s.2.2 (Or.inl ⟨rfl, rfl⟩)
  have hpieceFor_disj : ∀ i j (hij : i ≠ j) α s,
      Disjoint (pieceFor i j α s 0) (pieceFor i j α s 1) := by
    intro i j hij α s
    dsimp only [pieceFor]
    simp only [hij, ↓reduceIte]
    split_ifs <;> first | exact hΘL₀_disj _ | exact hΘR₀_disj _
  have hcardS : Fintype.card (S → Fin 2) = 2 ^ (2 * t * ℓ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  let eC : Fin (2 ^ (2 * t * ℓ)) ≃ (S → Fin 2) := (Fintype.equivFinOfCardEq hcardS).symm
  let eProd : Fin (ℓ * 2 ^ (2 * t * ℓ)) ≃ Fin ℓ × (S → Fin 2) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) eC)
  let atom : Fin t → Fin t → Fin ℓ → (S → Fin 2) → SimpleGraph V :=
    fun i j α c ↦ P.pairGraph i j α ⊓ ⨅ s : S, pieceFor i j α s (c s)
  let Q : VertexPairPartition V t (ℓ * 2 ^ (2 * t * ℓ)) :=
    { V₀ := P.V₀
      part := P.part
      pairGraph := fun i j γ ↦ atom i j (eProd γ).1 (eProd γ).2 }
  have hQ_part : IsPairPartition τ Q := by
    refine isPairPartition_iff.mpr ⟨hτ0, ht, Nat.mul_pos hℓ Nat.one_le_two_pow, hdisj₀,
      hdisj_part, hcov_V, hV₀_le, hpart_eq, ?_, ?_, ?_, ?_⟩
    · intro i j γ
      dsimp only [Q, atom]
      rw [hPsym i j (eProd γ).1]
      congr 1
      exact iInf_congr fun s ↦ by rw [hpieceFor_sym i j (eProd γ).1 s]
    · exact fun i j hij γ u v hadj ↦ hPcross i j hij (eProd γ).1 u v hadj.1
    · intro i j hij γ₁ γ₂ hne
      have hp_ne : eProd γ₁ ≠ eProd γ₂ := eProd.injective.ne hne
      dsimp only [Q, atom]
      by_cases hα : (eProd γ₁).1 = (eProd γ₂).1
      · have hc_ne : (eProd γ₁).2 ≠ (eProd γ₂).2 := fun hc ↦ hp_ne (Prod.ext hα hc)
        rw [hα]
        exact inf_biPartition_disjoint (pieceFor i j (eProd γ₂).1) (P.pairGraph i j (eProd γ₂).1)
          (hpieceFor_disj i j hij (eProd γ₂).1) hc_ne
      · exact (hPdisj i j hij hα).mono inf_le_left inf_le_left
    · intro i j hij x hx y hy
      rcases hPcov i j hij x hx y hy with ⟨α, hα⟩
      rcases (inf_biPartition_cov (pieceFor i j α) (P.pairGraph i j α)
        (hpieceFor_sup i j hij α) x y).mp hα with ⟨c, hc⟩
      exact ⟨eProd.symm (α, c), by simpa only [Q, Equiv.apply_symm_apply] using hc⟩
  have hQ_ref : RefinesFamily Q.pairEdgeFamily P.pairEdgeFamily := by
    rw [refinesFamily_iff]
    refine ⟨isFinerThan_iff.mpr ?_, ?_⟩
    · intro E hE
      rcases VertexPairPartition.mem_pairEdgeFamily_iff.mp hE with ⟨i, j, γ, hij, rfl⟩
      refine ⟨(P.pairGraph i j (eProd γ).1).edgeSet,
        VertexPairPartition.mem_pairEdgeFamily_iff.mpr ⟨i, j, (eProd γ).1, hij, rfl⟩, ?_⟩
      rw [SimpleGraph.edgeSet_subset_edgeSet]
      exact inf_le_left
    · ext e
      simp only [Set.mem_sUnion, VertexPairPartition.mem_pairEdgeFamily_iff]
      constructor
      · rintro ⟨E, ⟨i, j, γ, hij, rfl⟩, he⟩
        exact ⟨(P.pairGraph i j (eProd γ).1).edgeSet, ⟨i, j, (eProd γ).1, hij, rfl⟩,
          SimpleGraph.edgeSet_mono inf_le_left he⟩
      · rintro ⟨E, ⟨i, j, α, hij, rfl⟩, he⟩
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases (inf_biPartition_cov (pieceFor i j α) (P.pairGraph i j α)
          (hpieceFor_sup i j hij α) u v).mp he with ⟨c, hc⟩
        refine ⟨(Q.pairGraph i j (eProd.symm (α, c))).edgeSet,
          ⟨i, j, eProd.symm (α, c), hij, rfl⟩, ?_⟩
        simpa only [Q, SimpleGraph.mem_edgeSet, Equiv.apply_symm_apply] using hc
  have hsum_triad_reidx : ∀ (i j k : Fin t) (α β : Fin ℓ),
      (∑ c : (S → Fin 2) × (S → Fin 2),
        scottPhi D (triadDensity H ⟨P.part i, P.part j, P.part k,
          atom i j α c.1, atom j k β c.2⟩ / p) *
        (#(triadPaths ⟨P.part i, P.part j, P.part k, atom i j α c.1, atom j k β c.2⟩) : ℝ)) =
      ∑ γ : Fin (2 ^ (2 * t * ℓ)) × Fin (2 ^ (2 * t * ℓ)),
        scottPhi D (triadDensity H (Q.triadOf i j k
          (finProdFinEquiv (α, γ.1)) (finProdFinEquiv (β, γ.2))) / p) *
        (#(triadPaths (Q.triadOf i j k
          (finProdFinEquiv (α, γ.1)) (finProdFinEquiv (β, γ.2)))) : ℝ) := by
    intro i j k α β
    refine Fintype.sum_equiv (Equiv.prodCongr eC.symm eC.symm) _ _ fun ⟨c₁, c₂⟩ ↦ ?_
    have he1 : ∀ (a : Fin ℓ) (c : S → Fin 2), eProd (finProdFinEquiv (a, eC.symm c)) = (a, c) :=
      fun a c ↦ by simp only [eProd, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
    rw [VertexPairPartition.triadOf_def]
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Q, he1]
  have htriad_ge : ∀ q ∈ triadQuintuples t ℓ,
      scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
          (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) +
        (if q ∈ boundedIrregularTriads H P δ D p then
          δ ^ 3 * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)
        else 0) ≤
      ∑ γ : Fin (2 ^ (2 * t * ℓ)) × Fin (2 ^ (2 * t * ℓ)),
        scottPhi D (triadDensity H (Q.triadOf q.1 q.2.1 q.2.2.1
          (finProdFinEquiv (q.2.2.2.1, γ.1)) (finProdFinEquiv (q.2.2.2.2, γ.2))) / p) *
        (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1
          (finProdFinEquiv (q.2.2.2.1, γ.1)) (finProdFinEquiv (q.2.2.2.2, γ.2)))) : ℝ) := by
    rintro ⟨i, j, k, α, β⟩ hq_mem
    rcases mem_triadQuintuples_iff.mp hq_mem with ⟨hij, hik, hjk⟩
    dsimp only
    rw [← hsum_triad_reidx i j k α β]
    have hdisj_tr : (P.triadOf i j k α β).IsDisjoint := hp_part.isDisjoint_triadOf hij hik hjk α β
    have hcovL : ∀ x ∈ P.part i, ∀ y ∈ P.part j,
        (P.pairGraph i j α).Adj x y ↔ ∃ c, (atom i j α c).Adj x y := fun x _ y _ ↦
      inf_biPartition_cov (pieceFor i j α) (P.pairGraph i j α) (hpieceFor_sup i j hij α) x y
    have hcovR : ∀ y ∈ P.part j, ∀ z ∈ P.part k,
        (P.pairGraph j k β).Adj y z ↔ ∃ c, (atom j k β c).Adj y z := fun y _ z _ ↦
      inf_biPartition_cov (pieceFor j k β) (P.pairGraph j k β) (hpieceFor_sup j k hjk β) y z
    have hdisjL := inf_biPartition_disjoint (pieceFor i j α) (P.pairGraph i j α)
      (hpieceFor_disj i j hij α)
    have hdisjR := inf_biPartition_disjoint (pieceFor j k β) (P.pairGraph j k β)
      (hpieceFor_disj j k hjk β)
    have hcovL_tr : ∀ x ∈ (P.triadOf i j k α β).X, ∀ y ∈ (P.triadOf i j k α β).Y,
        (P.triadOf i j k α β).leftGraph.Adj x y ↔ ∃ c, (atom i j α c).Adj x y := by
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_leftGraph]; exact hcovL
    have hcovR_tr : ∀ y ∈ (P.triadOf i j k α β).Y, ∀ z ∈ (P.triadOf i j k α β).Z,
        (P.triadOf i j k α β).rightGraph.Adj y z ↔ ∃ c, (atom j k β c).Adj y z := by
      simp only [VertexPairPartition.triadOf_Y, VertexPairPartition.triadOf_Z,
        VertexPairPartition.triadOf_rightGraph]; exact hcovR
    split_ifs with hbir
    · let q_can := canon (i, j, k, α, β)
      have hcan_bir : q_can ∈ boundedIrregularTriads H P δ D p :=
        hcanon_mem (i, j, k, α, β) hbir
      let sL : S := if i < j then (0, k, β) else (1, k, β)
      let sR : S := if j < k then (1, i, α) else (0, i, α)
      have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      have hpieceL_eq : ∀ b : Fin 2,
          pieceFor i j α sL b =
            if i < k then ΘL₀ (i, j, k, α, β) b else ΘR₀ (k, j, i, β, α) b := fun b ↦ by
        dsimp only [pieceFor, sL, canon]
        rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
        · simp only [hij, hlt_ij, ↓reduceIte, min_eq_left hlt_ij.le, max_eq_right hlt_ij.le]
          split_ifs <;> rfl
        · simp only [hij, asymm hgt_ij, ↓reduceIte, h10, min_eq_right hgt_ij.le,
            max_eq_left hgt_ij.le]
          split_ifs <;> rfl
      have hpieceR_eq : ∀ b : Fin 2,
          pieceFor j k β sR b =
            if i < k then ΘR₀ (i, j, k, α, β) b else ΘL₀ (k, j, i, β, α) b := fun b ↦ by
        dsimp only [pieceFor, sR, canon]
        rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
        · simp only [hjk, hlt_jk, ↓reduceIte, h10, min_eq_left hlt_jk.le,
            max_eq_right hlt_jk.le]
          by_cases hik_lt : i < k
          · simp only [asymm hik_lt, hik_lt, ↓reduceIte]
          · have hki : k < i := lt_of_le_of_ne (not_lt.mp hik_lt) hik.symm
            simp only [hki, hik_lt, ↓reduceIte]
        · simp only [hjk, asymm hgt_jk, ↓reduceIte, min_eq_right hgt_jk.le,
            max_eq_left hgt_jk.le]
          by_cases hik_lt : i < k
          · simp only [asymm hik_lt, hik_lt, ↓reduceIte]
          · have hki : k < i := lt_of_le_of_ne (not_lt.mp hik_lt) hik.symm
            simp only [hki, hik_lt, ↓reduceIte]
      let GL : Fin 2 → SimpleGraph V := fun a ↦
        if i < k then ΘL₀ (i, j, k, α, β) a else ΘR₀ (k, j, i, β, α) a
      let GR : Fin 2 → SimpleGraph V := fun b ↦
        if i < k then ΘR₀ (i, j, k, α, β) b else ΘL₀ (k, j, i, β, α) b
      have h2x2_boost :
          scottPhi D (triadDensity H (P.triadOf i j k α β) / p) *
              (#(triadPaths (P.triadOf i j k α β)) : ℝ) +
            δ ^ 3 * (#(triadPaths (P.triadOf i j k α β)) : ℝ) ≤
            ∑ ab : Fin 2 × Fin 2,
              scottPhi D (triadDensity H ⟨P.part i, P.part j, P.part k, GL ab.1, GR ab.2⟩ / p) *
                (#(triadPaths ⟨P.part i, P.part j, P.part k, GL ab.1, GR ab.2⟩) : ℝ) := by
        rw [← add_mul, Fintype.sum_prod_type]
        by_cases hik_lt : i < k
        · simpa only [GL, GR, hik_lt, ↓reduceIte] using hΘ_boost (i, j, k, α, β) hbir
        · have hc : canon (i, j, k, α, β) = (k, j, i, β, α) := by
            dsimp only [canon]; simp only [hik_lt, ↓reduceIte]
          have hb_rev := hΘ_boost (k, j, i, β, α) (hc ▸ hcan_bir)
          rw [triadOf_reverse_eq P hPsym, triadDensity_flip, card_triadPaths_flip] at hb_rev
          refine hb_rev.trans_eq ?_
          rw [sum_comm]
          refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
          have hGL_eq : GL a = ΘR₀ (k, j, i, β, α) a := by simp only [GL, hik_lt, ↓reduceIte]
          have hGR_eq : GR b = ΘL₀ (k, j, i, β, α) b := by simp only [GR, hik_lt, ↓reduceIte]
          rw [hGL_eq, hGR_eq, ← card_triadPaths_flip
            ⟨P.part k, P.part j, P.part i, ΘL₀ (k, j, i, β, α) b, ΘR₀ (k, j, i, β, α) a⟩,
            ← triadDensity_flip H
            ⟨P.part k, P.part j, P.part i, ΘL₀ (k, j, i, β, α) b, ΘR₀ (k, j, i, β, α) a⟩]
      let κL := {s : S // s ≠ sL} → Fin 2
      let κR := {s : S // s ≠ sR} → Fin 2
      let FL : Fin 2 → κL → SimpleGraph V := fun a g ↦
        (P.pairGraph i j α ⊓ GL a) ⊓ ⨅ r : {s : S // s ≠ sL}, pieceFor i j α r.1 (g r)
      let FR : Fin 2 → κR → SimpleGraph V := fun b g ↦
        (P.pairGraph j k β ⊓ GR b) ⊓ ⨅ r : {s : S // s ≠ sR}, pieceFor j k β r.1 (g r)
      have hpieceL_GL : pieceFor i j α sL = GL := funext hpieceL_eq
      have hpieceR_GR : pieceFor j k β sR = GR := funext hpieceR_eq
      have hFL_disj : ∀ a, Pairwise fun g₁ g₂ ↦ Disjoint (FL a g₁) (FL a g₂) := fun a ↦ by
        simpa only [FL, hpieceL_GL] using inf_biPartition_factor_disjoint (pieceFor i j α)
          (P.pairGraph i j α) sL (hpieceFor_disj i j hij α) a
      have hFR_disj : ∀ b, Pairwise fun g₁ g₂ ↦ Disjoint (FR b g₁) (FR b g₂) := fun b ↦ by
        simpa only [FR, hpieceR_GR] using inf_biPartition_factor_disjoint (pieceFor j k β)
          (P.pairGraph j k β) sR (hpieceFor_disj j k hjk β) b
      have hFL_cov : ∀ a, ∀ x ∈ (P.triadOf i j k α β).X, ∀ y ∈ (P.triadOf i j k α β).Y,
          (GL a).Adj x y ↔ ∃ g : κL, (FL a g).Adj x y := fun a x _ y _ ↦ by
        simpa only [FL, hpieceL_GL] using inf_biPartition_factor_cov (pieceFor i j α)
          (P.pairGraph i j α) sL (hpieceFor_sup i j hij α) a x y
      have hFR_cov : ∀ b, ∀ y ∈ (P.triadOf i j k α β).Y, ∀ z ∈ (P.triadOf i j k α β).Z,
          (GR b).Adj y z ↔ ∃ g : κR, (FR b g).Adj y z := fun b y _ z _ ↦ by
        simpa only [FR, hpieceR_GR] using inf_biPartition_factor_cov (pieceFor j k β)
          (P.pairGraph j k β) sR (hpieceFor_sup j k hjk β) b y z
      have hsubgrid := scottPhi_sum_le_common_refinement_subgrid hD0 hp H hdisj_tr
        GL GR FL FR hFL_disj hFL_cov hFR_disj hFR_cov
      simp only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z] at hsubgrid
      have hreidx_sum :
          (∑ ab : Fin 2 × Fin 2, ∑ cd : κL × κR,
            scottPhi D (triadDensity H
              ⟨P.part i, P.part j, P.part k, FL ab.1 cd.1, FR ab.2 cd.2⟩ / p) *
            (#(triadPaths ⟨P.part i, P.part j, P.part k, FL ab.1 cd.1, FR ab.2 cd.2⟩) : ℝ)) =
          ∑ c : (S → Fin 2) × (S → Fin 2),
            scottPhi D (triadDensity H
              ⟨P.part i, P.part j, P.part k, atom i j α c.1, atom j k β c.2⟩ / p) *
            (#(triadPaths ⟨P.part i, P.part j, P.part k, atom i j α c.1, atom j k β c.2⟩) : ℝ) := by
        rw [← Fintype.sum_prod_type']
        let eTot : ((Fin 2 × Fin 2) × (κL × κR)) ≃ ((S → Fin 2) × (S → Fin 2)) :=
          Equiv.trans (Equiv.prodProdProdComm (Fin 2) (Fin 2) κL κR)
            (Equiv.prodCongr (factorEquiv sL) (factorEquiv sR))
        refine Fintype.sum_equiv eTot _ _ fun ⟨⟨a, b⟩, ⟨gL, gR⟩⟩ ↦ ?_
        have hL_eq : FL a gL = atom i j α (factorEquiv sL (a, gL)) := by
          dsimp only [FL, atom, factorEquiv]; rw [← hpieceL_GL]
          exact (inf_biPartition_eq_factor (pieceFor i j α) (P.pairGraph i j α) sL a gL).symm
        have hR_eq : FR b gR = atom j k β (factorEquiv sR (b, gR)) := by
          dsimp only [FR, atom, factorEquiv]; rw [← hpieceR_GR]
          exact (inf_biPartition_eq_factor (pieceFor j k β) (P.pairGraph j k β) sR b gR).symm
        simp only [eTot, Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply,
          Prod.map_apply, hL_eq, hR_eq]
      exact (h2x2_boost.trans hsubgrid).trans_eq hreidx_sum
    · rw [add_zero]
      have hcomm := scottPhi_sum_le_common_refinement hD0 hp H hdisj_tr (atom i j α) (atom j k β)
        hdisjL hcovL_tr hdisjR hcovR_tr
      simpa only [VertexPairPartition.triadOf_X, VertexPairPartition.triadOf_Y,
        VertexPairPartition.triadOf_Z] using hcomm
  have hQ_ind : partitionIndex D p H P + δ ^ 4 / 48 ≤ partitionIndex D p H Q := by
    let eQ : Quintuple t (ℓ * 2 ^ (2 * t * ℓ)) ≃
        Quintuple t ℓ × (Fin (2 ^ (2 * t * ℓ)) × Fin (2 ^ (2 * t * ℓ))) :=
      { toFun := fun q' ↦
          ((q'.1, q'.2.1, q'.2.2.1, (finProdFinEquiv.symm q'.2.2.2.1).1,
              (finProdFinEquiv.symm q'.2.2.2.2).1),
            ((finProdFinEquiv.symm q'.2.2.2.1).2, (finProdFinEquiv.symm q'.2.2.2.2).2))
        invFun := fun x ↦
          (x.1.1, x.1.2.1, x.1.2.2.1,
            finProdFinEquiv (x.1.2.2.2.1, x.2.1), finProdFinEquiv (x.1.2.2.2.2, x.2.2))
        left_inv := fun ⟨a, b, c, α, β⟩ ↦ by
          dsimp only
          rw [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
        right_inv := fun ⟨⟨a, b, c, α, β⟩, ⟨γ₁, γ₂⟩⟩ ↦ by
          simp only [Equiv.symm_apply_apply] }
    have hsum_Q_split :
        (∑ q' ∈ triadQuintuples t (ℓ * 2 ^ (2 * t * ℓ)),
          scottPhi D (triadDensity H (Q.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) / p) *
            (#(triadPaths (Q.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) : ℝ)) =
        ∑ q ∈ triadQuintuples t ℓ,
          ∑ γ : Fin (2 ^ (2 * t * ℓ)) × Fin (2 ^ (2 * t * ℓ)),
            scottPhi D (triadDensity H (Q.triadOf q.1 q.2.1 q.2.2.1
              (finProdFinEquiv (q.2.2.2.1, γ.1)) (finProdFinEquiv (q.2.2.2.2, γ.2))) / p) *
            (#(triadPaths (Q.triadOf q.1 q.2.1 q.2.2.1
              (finProdFinEquiv (q.2.2.2.1, γ.1)) (finProdFinEquiv (q.2.2.2.2, γ.2)))) : ℝ) := by
      rw [← sum_product']
      refine sum_bij (fun q' _ ↦ eQ q') (fun q' hq' ↦ ?_)
        (fun q₁ _ q₂ _ hEq ↦ eQ.injective hEq) (fun x hx ↦ ?_) (fun q' _ ↦ ?_)
      · have hdist := mem_triadQuintuples_iff.mp hq'
        exact mem_product.mpr ⟨mem_triadQuintuples_iff.mpr hdist, mem_univ _⟩
      · have hdist := mem_triadQuintuples_iff.mp (mem_product.mp hx).1
        refine ⟨eQ.symm x, mem_triadQuintuples_iff.mpr ?_, eQ.apply_symm_apply x⟩
        exact hdist
      · simp only [eQ, Equiv.coe_fn_mk, finProdFinEquiv.apply_symm_apply]
    have hsum_all := sum_le_sum htriad_ge
    rw [sum_add_distrib, ← hsum_Q_split] at hsum_all
    have hbir_sub : boundedIrregularTriads H P δ D p ⊆ triadQuintuples t ℓ := fun q hq ↦ by
      rcases mem_boundedIrregularTriads_iff.mp hq with ⟨h1, h2, h3, _⟩
      exact mem_triadQuintuples_iff.mpr ⟨h1, h2, h3⟩
    have hboost_sum :
        (δ ^ 4 / 8) * n ^ 3 ≤
          ∑ q ∈ triadQuintuples t ℓ,
            if q ∈ boundedIrregularTriads H P δ D p then
              δ ^ 3 * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)
            else 0 := by
      rw [← sum_filter, filter_mem_eq_inter.trans (inter_eq_right.mpr hbir_sub)]
      have hterm_lb : ∀ q ∈ boundedIrregularTriads H P δ D p,
          δ ^ 3 * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3)) ≤
            δ ^ 3 * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) := by
        intro q hq
        rcases mem_boundedIrregularTriads_iff.mp hq with ⟨hij, _, hjk, _⟩
        exact mul_le_mul_of_nonneg_left
          (card_triadPaths_ge_of_equitable hP hτ hε hij hjk q.2.2.2.1 q.2.2.2.2) (by positivity)
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
      calc
        (δ ^ 4 / 8) * n ^ 3
          = ((δ / 2) * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3) *
              (δ ^ 3 * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3))) := by
              field_simp [hℓ_pos.ne', ht_pos.ne']; ring
        _ ≤ (#(boundedIrregularTriads H P δ D p) : ℝ) *
              (δ ^ 3 * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3))) :=
            mul_le_mul_of_nonneg_right hbounded (by positivity)
        _ = ∑ _q ∈ boundedIrregularTriads H P δ D p,
              (δ ^ 3 * (n ^ 3 / (4 * (ℓ : ℝ) ^ 2 * (t : ℝ) ^ 3))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ boundedIrregularTriads H P δ D p,
              δ ^ 3 * (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ) :=
            sum_le_sum hterm_lb
    rw [partitionIndex_def, partitionIndex_def]
    change (1 / (6 * n ^ 3)) *
        (∑ q ∈ triadQuintuples t ℓ,
          scottPhi D (triadDensity H (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) / p) *
            (#(triadPaths (P.triadOf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) : ℝ)) +
        δ ^ 4 / 48 ≤
      (1 / (6 * n ^ 3)) *
        ∑ q' ∈ triadQuintuples t (ℓ * 2 ^ (2 * t * ℓ)),
          scottPhi D (triadDensity H (Q.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) / p) *
            (#(triadPaths (Q.triadOf q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2)) : ℝ)
    have hcoeff_eq : δ ^ 4 / 48 = (1 / (6 * n ^ 3)) * ((δ ^ 4 / 8) * n ^ 3) := by
      field_simp [hn_posR.ne']; ring
    rw [hcoeff_eq, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((add_le_add_right hboost_sum _).trans hsum_all) (by positivity)
  exact ⟨Q, rfl, rfl, hQ_part, hQ_ref, hQ_ind⟩

end Step1Refinement

end Papers.arxiv_2608_24740
