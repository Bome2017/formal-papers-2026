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

public import Papers.arxiv_2606_22828.LinkExtension
public import Papers.arxiv_2606_22828.LocalLinkStability

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Bipartite Partition Bounds and Vertex-Wise Missing/Bad Edge Control

This module formalizes the odd-bipartite template decomposition, maximum odd-bipartite partitions,
and Claims 4.11, 4.12, and 4.13 from Section 4.3 of `arXiv:2606.22828` in Lean under standard Lean
axioms:

1. **Template decomposition (`badEdges` and `missingEdges`)**: `badEdges`, `missingEdges`,
   and the exact edge-counting identity `card_edges_add_card_missingEdges_eq`.
2. **Maximum odd-bipartite partitions and global/balance bounds**: `IsMaxOddPartition`,
   `exists_isMaxOddPartition`, `max_card_badEdges_missingEdges_le`, and
   `part_size_balance_of_badEdges_le`.
3. **Vertex-wise missing and bad edge control**: `vertex_missing_and_bad_le`, combining
`p_extension` and `local_link_stability`.

## Main declarations

- `Papers.arxiv_2606_22828.badEdges`, `Papers.arxiv_2606_22828.missingEdges`,
  `Papers.arxiv_2606_22828.card_edges_add_card_missingEdges_eq`
- `Papers.arxiv_2606_22828.IsMaxOddPartition`,
  `Papers.arxiv_2606_22828.exists_isMaxOddPartition`
- `Papers.arxiv_2606_22828.max_card_badEdges_missingEdges_le`
- `Papers.arxiv_2606_22828.part_size_balance_of_badEdges_le`
- `Papers.arxiv_2606_22828.vertex_missing_and_bad_le`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{eq:H-decomposition-final}`: `card_edges_add_card_missingEdges_eq`.
- `\label{clm:BM-upper}`: `max_card_badEdges_missingEdges_le`.
- `\label{clm:part-size}`: `part_size_balance_of_badEdges_le`.
- `\label{clm:vertex-missing}`: `vertex_missing_and_bad_le`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Bad and missing template edges and maximum odd-bipartite partitions -/

/-- The family `\mathcal{B} = H \setminus \mathbb{B}_4^{\mathrm{odd}}(V_1, V_2)` of bad
hyperedges of `H` relative to `(V₁, V₂)`. -/
def badEdges {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    Finset (Finset V) :=
  H.edges \ (oddBipartite 2 V₁ V₂).edges

/-- Definitional unfolding of `badEdges H V₁ V₂`. -/
lemma badEdges_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    badEdges H V₁ V₂ = H.edges \ (oddBipartite 2 V₁ V₂).edges := by rfl

/-- Membership characterization for `badEdges H V₁ V₂`. -/
@[simp, grind =] lemma mem_badEdges_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ e : Finset V} :
    e ∈ badEdges H V₁ V₂ ↔ e ∈ H.edges ∧ e ∉ (oddBipartite 2 V₁ V₂).edges := mem_sdiff

/-- Every bad edge has cardinality `4`. -/
lemma card_eq_four_of_mem_badEdges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ e : Finset V} (he : e ∈ badEdges H V₁ V₂) : #e = 4 :=
  H.edge_card e (mem_badEdges_iff.mp he).1

/-- Swapping disjoint parts `V₁` and `V₂` leaves `badEdges H V₁ V₂` unchanged. -/
lemma badEdges_comm {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) : badEdges H V₁ V₂ = badEdges H V₂ V₁ := by
  rw [badEdges_def, badEdges_def, oddBipartite_comm 2 hdisj]

/-- The family `\mathcal{M} = \mathbb{B}_4^{\mathrm{odd}}(V_1, V_2) \setminus H` of missing
template hyperedges relative to `(V₁, V₂)`. -/
def missingEdges {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    Finset (Finset V) :=
  (oddBipartite 2 V₁ V₂).edges \ H.edges

/-- Definitional unfolding of `missingEdges H V₁ V₂`. -/
lemma missingEdges_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    missingEdges H V₁ V₂ = (oddBipartite 2 V₁ V₂).edges \ H.edges := by rfl

/-- Membership characterization for `missingEdges H V₁ V₂`. -/
@[simp, grind =] lemma mem_missingEdges_iff {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ e : Finset V} :
    e ∈ missingEdges H V₁ V₂ ↔ e ∈ (oddBipartite 2 V₁ V₂).edges ∧ e ∉ H.edges := mem_sdiff

/-- Every missing template edge has cardinality `4`. -/
lemma card_eq_four_of_mem_missingEdges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ e : Finset V} (he : e ∈ missingEdges H V₁ V₂) :
    #e = 4 :=
  (oddBipartite 2 V₁ V₂).edge_card e (mem_missingEdges_iff.mp he).1

/-- Swapping disjoint parts `V₁` and `V₂` leaves `missingEdges H V₁ V₂` unchanged. -/
lemma missingEdges_comm {V : Type*} [DecidableEq V] (H : UniformHypergraph 4 V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) :
    missingEdges H V₁ V₂ = missingEdges H V₂ V₁ := by
  rw [missingEdges_def, missingEdges_def, oddBipartite_comm 2 hdisj]

/-- Decomposition identity:
`#H.edges + #(missingEdges H V₁ V₂) = #(oddBipartite 2 V₁ V₂).edges + #(badEdges H V₁ V₂)`. -/
theorem card_edges_add_card_missingEdges_eq {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    #H.edges + #(missingEdges H V₁ V₂) =
      #(oddBipartite 2 V₁ V₂).edges + #(badEdges H V₁ V₂) := by
  have h1 := card_inter_add_card_sdiff H.edges (oddBipartite 2 V₁ V₂).edges
  have h2 := card_inter_add_card_sdiff (oddBipartite 2 V₁ V₂).edges H.edges
  rw [inter_comm] at h2; rw [badEdges_def, missingEdges_def]; omega

/-- A bipartition `V₁ ⊔ V₂ = univ` is a **maximum odd-bipartite partition** of `H` if it
maximizes `#(H.edges ∩ (oddBipartite 2 V₁ V₂).edges)` over all bipartitions of `V`. -/
def IsMaxOddPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) : Prop :=
  Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧
    ∀ U₁ U₂ : Finset V, Disjoint U₁ U₂ → U₁ ∪ U₂ = univ →
      #(H.edges ∩ (oddBipartite 2 U₁ U₂).edges) ≤ #(H.edges ∩ (oddBipartite 2 V₁ V₂).edges)

/-- Definitional unfolding of `IsMaxOddPartition H V₁ V₂`. -/
lemma isMaxOddPartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) :
    IsMaxOddPartition H V₁ V₂ =
      (Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧
        ∀ U₁ U₂ : Finset V, Disjoint U₁ U₂ → U₁ ∪ U₂ = univ →
          #(H.edges ∩ (oddBipartite 2 U₁ U₂).edges) ≤
            #(H.edges ∩ (oddBipartite 2 V₁ V₂).edges)) := by rfl

/-- Characterization of `IsMaxOddPartition H V₁ V₂`. -/
@[grind =] lemma isMaxOddPartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V} :
    IsMaxOddPartition H V₁ V₂ ↔
      Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = univ ∧
        ∀ U₁ U₂ : Finset V, Disjoint U₁ U₂ → U₁ ∪ U₂ = univ →
          #(H.edges ∩ (oddBipartite 2 U₁ U₂).edges) ≤
            #(H.edges ∩ (oddBipartite 2 V₁ V₂).edges) := Iff.rfl

/-- Disjointness of parts in a maximum odd-bipartite partition. -/
lemma IsMaxOddPartition.disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V} (h : IsMaxOddPartition H V₁ V₂) :
    Disjoint V₁ V₂ := h.1

/-- Union coverage of parts in a maximum odd-bipartite partition. -/
lemma IsMaxOddPartition.union_eq_univ {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V} (h : IsMaxOddPartition H V₁ V₂) :
    V₁ ∪ V₂ = univ := h.2.1

/-- Maximality property of a maximum odd-bipartite partition. -/
lemma IsMaxOddPartition.le_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V} (h : IsMaxOddPartition H V₁ V₂)
    {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) (hunion : U₁ ∪ U₂ = univ) :
    #(H.edges ∩ (oddBipartite 2 U₁ U₂).edges) ≤ #(H.edges ∩ (oddBipartite 2 V₁ V₂).edges) :=
  h.2.2 U₁ U₂ hdisj hunion

/-- Swapping parts preserves `IsMaxOddPartition`. -/
lemma IsMaxOddPartition.symm {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V} (h : IsMaxOddPartition H V₁ V₂) :
    IsMaxOddPartition H V₂ V₁ :=
  ⟨h.1.symm, union_comm V₁ V₂ ▸ h.2.1, fun U₁ U₂ hd hu ↦ by
    rw [oddBipartite_comm 2 h.1.symm]; exact h.2.2 U₁ U₂ hd hu⟩

/-- Every $4$-uniform hypergraph `H` on a finite vertex type admits a maximum odd-bipartite
partition `IsMaxOddPartition H V₁ V₂`. -/
theorem exists_isMaxOddPartition {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) : ∃ V₁ V₂ : Finset V, IsMaxOddPartition H V₁ V₂ := by
  obtain ⟨V₁, _, hmax⟩ := exists_max_image ((univ : Finset V).powerset)
    (fun X ↦ #(H.edges ∩ (oddBipartite 2 X (univ \ X)).edges))
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  refine ⟨V₁, univ \ V₁, disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ V₁), ?_⟩
  intro U₁ U₂ hdisj hunion
  have hU₂ : U₂ = univ \ U₁ := by
    ext x; simp only [Finset.mem_sdiff, mem_univ, true_and]
    exact ⟨fun hx2 hx1 ↦ disjoint_left.mp hdisj hx1 hx2,
      fun hnot1 ↦ (mem_union.mp (hunion.symm ▸ mem_univ x)).resolve_left hnot1⟩
  subst hU₂; exact hmax U₁ (mem_powerset.mpr (subset_univ U₁))

/-! ### 2. Global template-distance and part-size balance bounds (Claims 4.11 and 4.12) -/

/-- **Claim 4.11**: if `IsMaxOddPartition H V₁ V₂`, `b4 n ≤ #H.edges`, and
some bipartition `(U₁, U₂)` has `H.editDist (oddBipartite 2 U₁ U₂) ≤ ε₄ * n^4`, then both
`#(badEdges H V₁ V₂)` and `#(missingEdges H V₁ V₂)` are at most `ε₄ * n^4`. -/
theorem max_card_badEdges_missingEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ U₁ U₂ : Finset V} {ε₄ : ℝ}
    (hmax : IsMaxOddPartition H V₁ V₂) (hb4 : b4 (Fintype.card V) ≤ #H.edges)
    (hU_disj : Disjoint U₁ U₂) (hU_union : U₁ ∪ U₂ = univ)
    (hedit : (H.editDist (oddBipartite 2 U₁ U₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4) :
    (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 ∧
      (#(missingEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 := by
  have hbad_le_U : #(badEdges H V₁ V₂) ≤ H.editDist (oddBipartite 2 U₁ U₂) := by
    have h1 := card_inter_add_card_sdiff H.edges (oddBipartite 2 V₁ V₂).edges
    have h2 := card_inter_add_card_sdiff H.edges (oddBipartite 2 U₁ U₂).edges
    have h3 := hmax.2.2 U₁ U₂ hU_disj hU_union
    have h5 := card_le_card (s := H.edges \ (oddBipartite 2 U₁ U₂).edges)
      (t := H.edges ∆ (oddBipartite 2 U₁ U₂).edges)
      fun _ he ↦ mem_symmDiff.mpr (Or.inl (mem_sdiff.mp he))
    rw [badEdges_def, editDist_def]; omega
  have hT_le_b4 : #(oddBipartite 2 V₁ V₂).edges ≤ b4 (Fintype.card V) :=
    card_edges_le_b4_of_isCompleteOddBipartite
      (isCompleteOddBipartite_iff.mpr ⟨V₁, V₂, hmax.1, hmax.2.1, rfl⟩)
  have hmiss_le_bad : #(missingEdges H V₁ V₂) ≤ #(badEdges H V₁ V₂) := by
    have := card_edges_add_card_missingEdges_eq H V₁ V₂; omega
  have hbad_R : (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 :=
    (Nat.cast_le.mpr hbad_le_U).trans hedit
  exact ⟨hbad_R, (Nat.cast_le.mpr hmiss_le_bad).trans hbad_R⟩

/-- **Claim 4.12**: for every `0 < α_L ≤ 1 / 100`, there exist `ε₄ > 0`
and `N₀ : ℕ` such that on `n ≥ N₀` vertices, `b4 n ≤ #H.edges` and
`#(badEdges H V₁ V₂) ≤ ε₄ * n^4` for a bipartition `V₁ ⊔ V₂ = univ` imply
`|(#V₁ : ℝ) - (#V₂ : ℝ)| ≤ (α_L / 20) * n` and `(49 / 100) * n ≤ min (#V₁ : ℝ) (#V₂ : ℝ)`. -/
theorem part_size_balance_of_badEdges_le {α_L : ℝ} (hα_pos : 0 < α_L) (hα_le : α_L ≤ 1 / 100) :
    ∃ ε₄ : ℝ, 0 < ε₄ ∧ ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V),
        N₀ ≤ Fintype.card V → Disjoint V₁ V₂ → V₁ ∪ V₂ = univ →
        b4 (Fintype.card V) ≤ #H.edges →
        (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 →
        |(#V₁ : ℝ) - (#V₂ : ℝ)| ≤ (α_L / 20) * (Fintype.card V : ℝ) ∧
          (49 / 100) * (Fintype.card V : ℝ) ≤ min (#V₁ : ℝ) (#V₂ : ℝ) := by
  obtain ⟨C, _, hC⟩ := abs_48_mul_b4_sub_pow4_le
  let q : ℝ := (α_L / 20) ^ 4
  have hq_pos : 0 < q := by positivity
  refine ⟨q / 192, by positivity, max 2 (⌈4 * C / q⌉₊ + 1), ?_⟩
  intro V _ _ H V₁ V₂ hn hdisj hunion hb4 hbad
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_card : #V₁ + #V₂ = n := by rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hT_card : #(oddBipartite 2 V₁ V₂).edges = b4PartCount n #V₁ := by
    rw [card_edges_oddBipartite_two hdisj, show #V₂ = n - #V₁ by omega, b4PartCount_def]
  have hT_ge : (b4 n : ℝ) - (q / 192) * (n : ℝ) ^ 4 ≤ (b4PartCount n #V₁ : ℝ) := by
    have h1 := card_inter_add_card_sdiff H.edges (oddBipartite 2 V₁ V₂).edges
    rw [← badEdges_def] at h1
    have h2 : #(H.edges ∩ (oddBipartite 2 V₁ V₂).edges) ≤ #(oddBipartite 2 V₁ V₂).edges :=
      card_le_card inter_subset_right
    have h3 : (#H.edges : ℝ) ≤ (#(oddBipartite 2 V₁ V₂).edges : ℝ) + (#(badEdges H V₁ V₂) : ℝ) := by
      exact_mod_cast (by omega : #H.edges ≤ #(oddBipartite 2 V₁ V₂).edges + #(badEdges H V₁ V₂))
    have hb4_R : (b4 n : ℝ) ≤ (#H.edges : ℝ) := by exact_mod_cast hb4
    rw [← hT_card]; linarith
  have hid_R : 48 * (b4PartCount n #V₁ : ℝ) =
      ((n : ℝ) ^ 2 - |2 * (#V₁ : ℝ) - (n : ℝ)| ^ 2) *
        ((n : ℝ) ^ 2 + |2 * (#V₁ : ℝ) - (n : ℝ)| ^ 2 - 6 * (n : ℝ) + 8) := by
    exact_mod_cast (mul_48_b4PartCount_eq (by omega : #V₁ ≤ n)).1
  let D : ℝ := |(#V₁ : ℝ) - (#V₂ : ℝ)|
  have hsum_R : (#V₁ : ℝ) + (#V₂ : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
  have hD_eq : |2 * (#V₁ : ℝ) - (n : ℝ)| = D := by dsimp only [D]; congr 1; linarith
  rw [hD_eq] at hid_R
  have hD_le_n : D ≤ (n : ℝ) := by
    dsimp only [D]; rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ (#V₁ : ℝ) from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ (#V₂ : ℝ) from Nat.cast_nonneg _]
  have hD2_le : D ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD_le_n 2
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hD4_le_sub : D ^ 4 ≤ (n : ℝ) ^ 4 - 48 * (b4PartCount n #V₁ : ℝ) := by
    have hrem : 0 ≤ (6 * (n : ℝ) - 8) * ((n : ℝ) ^ 2 - D ^ 2) := by nlinarith
    have hpoly : D ^ 4 + (6 * (n : ℝ) - 8) * ((n : ℝ) ^ 2 - D ^ 2) =
        (n : ℝ) ^ 4 - 48 * (b4PartCount n #V₁ : ℝ) := by rw [hid_R]; ring
    linarith
  have hb4_err : (n : ℝ) ^ 4 - C * (n : ℝ) ^ 3 ≤ 48 * (b4 n : ℝ) := by
    linarith [(abs_le.mp (hC n)).1]
  have hCn_le : C / (n : ℝ) ≤ q / 4 := by
    have hceil : 4 * C / q ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by have := (le_max_right 2 _).trans hn; omega))
    have hmul : 4 * C ≤ q * (n : ℝ) := by linarith [(div_le_iff₀ hq_pos).mp hceil]
    rw [div_le_iff₀ hn_pos]; linarith
  have hD4_le_q : D ^ 4 ≤ ((α_L / 20) * (n : ℝ)) ^ 4 := by
    have h2 : C * (n : ℝ) ^ 3 = (C / (n : ℝ)) * (n : ℝ) ^ 4 := by field_simp [hn_pos.ne']
    have h3 : D ^ 4 ≤ (48 * (q / 192) + C / (n : ℝ)) * (n : ℝ) ^ 4 := by linarith
    have h4 : (48 * (q / 192) + C / (n : ℝ)) * (n : ℝ) ^ 4 ≤ q * (n : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc D ^ 4 ≤ q * (n : ℝ) ^ 4 := h3.trans h4
      _ = ((α_L / 20) * (n : ℝ)) ^ 4 := by dsimp only [q]; ring
  have hD_le_alpha : D ≤ (α_L / 20) * (n : ℝ) := by
    by_contra hgt; push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0)]
  have habs := abs_le.mp hD_le_alpha
  exact ⟨hD_le_alpha, le_min (by nlinarith) (by nlinarith)⟩

/-! ### 3. Vertex-wise missing and bad edge control (Claim 4.13) -/

private lemma insert_v_mem_oddBipartite_iff {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    {v : V} (hv₁ : v ∈ V₁) {T : Finset {u : V // u ≠ v}} (hT3 : #T = 3) :
    (insert v (T.map (Function.Embedding.subtype _)) ∈ (oddBipartite 2 V₁ V₂).edges ↔
      Odd #(T ∩ V₂.subtype (· ≠ v))) ∧
    (insert v (T.map (Function.Embedding.subtype _)) ∈
        (oddBipartite 2 (V₁.erase v) (insert v V₂)).edges ↔
      Even #(T ∩ V₂.subtype (· ≠ v))) := by
  let E := insert v (T.map (Function.Embedding.subtype _))
  have hnotv : v ∉ T.map (Function.Embedding.subtype _) := fun hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
  have hE4 : #E = 4 := by dsimp [E]; rw [card_insert_of_notMem hnotv, card_map, hT3]
  have hv2 : v ∉ V₂ := disjoint_left.mp hdisj hv₁
  have hcardB : #(E ∩ V₂) = #(T ∩ V₂.subtype (· ≠ v)) := by
    refine card_bij (fun x hx ↦ ⟨x, fun hxv ↦ hv2 (hxv ▸ (mem_inter.mp hx).2)⟩) ?_
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    · intro x hx
      rcases mem_inter.mp hx with ⟨hxE, hx2⟩
      rcases Finset.mem_map.mp ((mem_insert.mp hxE).resolve_left fun h ↦ hv2 (h ▸ hx2)) with
        ⟨y, hyT, rfl⟩
      exact mem_inter.mpr ⟨hyT, mem_subtype.mpr hx2⟩
    · intro y hy
      rcases mem_inter.mp hy with ⟨hyT, hy2⟩
      exact ⟨y.1, mem_inter.mpr ⟨mem_insert_of_mem (mem_map_of_mem _ hyT), mem_subtype.mp hy2⟩,
        rfl⟩
  have hunion' : V₁.erase v ∪ insert v V₂ = univ := by
    ext x; simp only [mem_union, mem_erase, mem_insert, mem_univ, iff_true]
    by_cases hxv : x = v
    · exact Or.inr (Or.inl hxv)
    · rcases mem_union.mp (hunion.symm ▸ mem_univ x) with hx1 | hx2
      · exact Or.inl ⟨hxv, hx1⟩
      · exact Or.inr (Or.inr hx2)
  have hdisj' : Disjoint (V₁.erase v) (insert v V₂) :=
    disjoint_insert_right.mpr ⟨notMem_erase v V₁, hdisj.mono_left (erase_subset _ _)⟩
  have hsum1 : #(E ∩ V₁) + #(E ∩ V₂) = 4 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hunion, inter_univ, hE4]
  have hsum2 : #(E ∩ V₁.erase v) + #(E ∩ insert v V₂) = 4 := by
    rw [← card_union_of_disjoint (hdisj'.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, hunion', inter_univ, hE4]
  have hcard_ins : #(E ∩ insert v V₂) = #(E ∩ V₂) + 1 := by
    rw [show E ∩ insert v V₂ = insert v (E ∩ V₂) by
        ext x; simp only [E, mem_inter, mem_insert]; tauto,
      card_insert_of_notMem fun h ↦ hv2 (mem_inter.mp h).2]
  refine ⟨?_, ?_⟩
  · change E ∈ (oddBipartite 2 V₁ V₂).edges ↔ Odd #(T ∩ V₂.subtype (· ≠ v))
    rw [mem_oddBipartite_edges_iff, hunion, ← hcardB]
    simp only [subset_univ, hE4, true_and, Nat.odd_iff]; omega
  · change E ∈ (oddBipartite 2 (V₁.erase v) (insert v V₂)).edges ↔
        Even #(T ∩ V₂.subtype (· ≠ v))
    rw [mem_oddBipartite_edges_iff, hunion', ← hcardB]
    simp only [subset_univ, hE4, true_and, Nat.odd_iff, Nat.even_iff]; omega

private lemma erase_union_eq_univ_erase {V : Type*} [Fintype V] [DecidableEq V]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (hunion : V₁ ∪ V₂ = univ)
    {v : V} (hv₁ : v ∈ V₁) : V₁.erase v ∪ V₂ = univ.erase v := by
  ext x; simp only [mem_union, mem_erase]
  constructor
  · rintro (⟨hxv, _⟩ | hx2)
    · exact ⟨hxv, mem_univ x⟩
    · exact ⟨fun hxv ↦ disjoint_left.mp hdisj hv₁ (hxv ▸ hx2), mem_univ x⟩
  · rintro ⟨hxv, _⟩
    rcases mem_union.mp (hunion.symm ▸ mem_univ x) with hx1 | hx2
    · exact Or.inl ⟨hxv, hx1⟩
    · exact Or.inr hx2

private lemma sum_filter_mem_bad_missing_eq_link_editDist {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂)
    (hunion : V₁ ∪ V₂ = univ) {v : V} (hv₁ : v ∈ V₁) :
    let A : Finset V := V₁.erase v; let B : Finset V := V₂;
    have hdisj' : Disjoint A B := hdisj.mono_left (erase_subset _ _);
    have hunion' : A ∪ B = univ.erase v := erase_union_eq_univ_erase hdisj hunion hv₁;
    let L := vertexLinkColored H v A B hdisj' hunion';
    #(missingEdges H V₁ V₂ |>.filter (v ∈ ·)) + #(badEdges H V₁ V₂ |>.filter (v ∈ ·)) =
      L.graph.editDist (oddTriples L.partA L.partB) := by
  intro A B hdisj' hunion' L
  have hbij_miss : #((oddTriples L.partA L.partB).edges \ L.graph.edges) =
      #(missingEdges H V₁ V₂ |>.filter (v ∈ ·)) := by
    have hrew : (oddTriples L.partA L.partB).edges \ L.graph.edges =
        ((univ : Finset {u : V // u ≠ v}).powersetCard 3).filter fun T ↦
          Odd #(T ∩ B.subtype (· ≠ v)) ∧
            insert v (T.map (Function.Embedding.subtype _)) ∉ H.edges := by
      ext T
      rw [Finset.mem_sdiff, mem_oddTriples_edges_iff, L.partA_union_partB]
      simp only [L, mem_edges_vertexLinkColored_iff, subset_univ, true_and,
        vertexLinkColored_partB, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨h3, hO⟩, hH⟩ ↦ ⟨h3, hO, hH⟩, fun ⟨h3, hO, hH⟩ ↦ ⟨⟨h3, hO⟩, hH⟩⟩
    rw [hrew]
    refine card_link_filter_eq_edge_filter v (missingEdges H V₁ V₂)
      (fun _ ↦ card_eq_four_of_mem_missingEdges) _ fun T hT3 ↦ ?_
    rw [mem_missingEdges_iff, (insert_v_mem_oddBipartite_iff hdisj hunion hv₁ hT3).1]
  have hbij_bad : #(L.graph.edges \ (oddTriples L.partA L.partB).edges) =
      #(badEdges H V₁ V₂ |>.filter (v ∈ ·)) := by
    have hrew : L.graph.edges \ (oddTriples L.partA L.partB).edges =
        ((univ : Finset {u : V // u ≠ v}).powersetCard 3).filter fun T ↦
          insert v (T.map (Function.Embedding.subtype _)) ∈ H.edges ∧
            ¬ Odd #(T ∩ B.subtype (· ≠ v)) := by
      ext T
      rw [Finset.mem_sdiff, mem_filter, mem_powersetCard]
      simp only [subset_univ, true_and]
      exact ⟨fun ⟨hTL, hnotO⟩ ↦ ⟨L.graph.edge_card T hTL, mem_edges_vertexLinkColored_iff.mp hTL,
          fun hodd ↦ hnotO (mem_oddTriples_edges_iff.mpr
            ⟨L.partA_union_partB ▸ subset_univ T, L.graph.edge_card T hTL,
              by simpa [L] using hodd⟩)⟩,
        fun ⟨_, hTH, hnotO⟩ ↦ ⟨mem_edges_vertexLinkColored_iff.mpr hTH,
          fun hTO ↦ hnotO (by simpa [L] using (mem_oddTriples_edges_iff.mp hTO).2.2)⟩⟩
    rw [hrew]
    refine card_link_filter_eq_edge_filter v (badEdges H V₁ V₂)
      (fun _ ↦ card_eq_four_of_mem_badEdges) _ fun T hT3 ↦ ?_
    rw [mem_badEdges_iff, (insert_v_mem_oddBipartite_iff hdisj hunion hv₁ hT3).1]
  rw [editDist_def, Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff,
    ← hbij_miss, ← hbij_bad, add_comm]

private lemma card_link_inter_evenTriples_le_oddTriples {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {V₁ V₂ : Finset V} (hmax : IsMaxOddPartition H V₁ V₂)
    {v : V} (hv₁ : v ∈ V₁) :
    let A : Finset V := V₁.erase v; let B : Finset V := V₂;
    have hdisj' : Disjoint A B := hmax.1.mono_left (erase_subset _ _);
    have hunion' : A ∪ B = univ.erase v := erase_union_eq_univ_erase hmax.1 hmax.2.1 hv₁;
    let L := vertexLinkColored H v A B hdisj' hunion';
    #(L.graph.edges ∩ (evenTriples L.partA L.partB).edges) ≤
      #(L.graph.edges ∩ (oddTriples L.partA L.partB).edges) := by
  intro A B hdisj' hunion' L
  let V₁' : Finset V := A; let V₂' : Finset V := insert v B
  have hdisj_new : Disjoint V₁' V₂' := disjoint_insert_right.mpr ⟨notMem_erase v V₁, hdisj'⟩
  have hunion_new : V₁' ∪ V₂' = univ := by
    ext x; simp only [V₁', V₂', A, B, mem_union, mem_erase, mem_insert, mem_univ, iff_true]
    by_cases hxv : x = v
    · exact Or.inr (Or.inl hxv)
    · rcases mem_union.mp (hmax.2.1.symm ▸ mem_univ x) with hx1 | hx2
      · exact Or.inl ⟨hxv, hx1⟩
      · exact Or.inr (Or.inr hx2)
  let O_old := H.edges ∩ (oddBipartite 2 V₁ V₂).edges
  let O_new := H.edges ∩ (oddBipartite 2 V₁' V₂').edges
  have hoff_eq : O_old.filter (v ∉ ·) = O_new.filter (v ∉ ·) := by
    ext E; simp only [O_old, O_new, mem_filter, mem_inter, mem_oddBipartite_edges_iff,
      hmax.2.1, hunion_new, subset_univ, true_and]
    have hinter : ∀ hvE : v ∉ E, E ∩ V₁' = E ∩ V₁ := fun hvE ↦ by
      ext x; simp only [V₁', A, mem_inter, mem_erase]
      exact ⟨fun ⟨hxE, _, hx1⟩ ↦ ⟨hxE, hx1⟩,
        fun ⟨hxE, hx1⟩ ↦ ⟨hxE, fun h ↦ hvE (h ▸ hxE), hx1⟩⟩
    exact ⟨fun ⟨⟨h1, h2, h3⟩, hvE⟩ ↦ ⟨⟨h1, h2, by rwa [hinter hvE]⟩, hvE⟩,
      fun ⟨⟨h1, h2, h3⟩, hvE⟩ ↦ ⟨⟨h1, h2, by rwa [hinter hvE] at h3⟩, hvE⟩⟩
  have hon_old : #(L.graph.edges ∩ (oddTriples L.partA L.partB).edges) =
      #(O_old.filter (v ∈ ·)) := by
    rw [show L.graph.edges ∩ (oddTriples L.partA L.partB).edges =
        ((univ : Finset {u : V // u ≠ v}).powersetCard 3).filter fun T ↦
          insert v (T.map (Function.Embedding.subtype _)) ∈ H.edges ∧
            Odd #(T ∩ B.subtype (· ≠ v)) by
      ext T
      rw [mem_inter, mem_oddTriples_edges_iff, L.partA_union_partB]
      simp only [L, mem_edges_vertexLinkColored_iff, subset_univ, true_and,
        vertexLinkColored_partB, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨hH, h3, hO⟩ ↦ ⟨h3, hH, hO⟩, fun ⟨h3, hH, hO⟩ ↦ ⟨hH, h3, hO⟩⟩]
    refine card_link_filter_eq_edge_filter v O_old
      (fun _ hE ↦ H.edge_card _ (mem_inter.mp hE).1) _ fun T hT3 ↦ ?_
    rw [mem_inter, (insert_v_mem_oddBipartite_iff hmax.1 hmax.2.1 hv₁ hT3).1]
  have hon_new : #(L.graph.edges ∩ (evenTriples L.partA L.partB).edges) =
      #(O_new.filter (v ∈ ·)) := by
    rw [show L.graph.edges ∩ (evenTriples L.partA L.partB).edges =
        ((univ : Finset {u : V // u ≠ v}).powersetCard 3).filter fun T ↦
          insert v (T.map (Function.Embedding.subtype _)) ∈ H.edges ∧
            Even #(T ∩ B.subtype (· ≠ v)) by
      ext T
      rw [mem_inter, mem_evenTriples_edges_iff, L.partA_union_partB]
      simp only [L, mem_edges_vertexLinkColored_iff, subset_univ, true_and,
        vertexLinkColored_partB, mem_filter, mem_powersetCard]
      exact ⟨fun ⟨hH, h3, hE⟩ ↦ ⟨h3, hH, hE⟩, fun ⟨h3, hH, hE⟩ ↦ ⟨hH, h3, hE⟩⟩]
    refine card_link_filter_eq_edge_filter v O_new
      (fun _ hE ↦ H.edge_card _ (mem_inter.mp hE).1) _ fun T hT3 ↦ ?_
    rw [mem_inter, (insert_v_mem_oddBipartite_iff hmax.1 hmax.2.1 hv₁ hT3).2]
  have hsplit_old := card_filter_add_card_filter_not (v ∈ ·) (s := O_old)
  have hsplit_new := card_filter_add_card_filter_not (v ∈ ·) (s := O_new)
  rw [hon_old, hon_new]
  have hle_new : #O_new ≤ #O_old := hmax.2.2 V₁' V₂' hdisj_new hunion_new
  rw [hoff_eq] at hsplit_old; omega

private def auxLinkGraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (v : V) (A B : Finset V) (hdisj : Disjoint A B)
    (hunion : A ∪ B = univ.erase v) : UniformHypergraph 4 V where
  edges := (oddBipartite 2 A B).edges ∪
    (vertexLinkColored H v A B hdisj hunion).graph.edges.image
      fun T ↦ insert v (T.map (Function.Embedding.subtype _))
  edge_card e he := by
    rcases mem_union.mp he with he1 | he2
    · exact (oddBipartite 2 A B).edge_card e he1
    · rcases Finset.mem_image.mp he2 with ⟨T, hTL, rfl⟩
      have hnotv : v ∉ T.map (Function.Embedding.subtype _) := fun hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
      rw [card_insert_of_notMem hnotv, card_map,
        (vertexLinkColored H v A B hdisj hunion).graph.edge_card T hTL]

private lemma colorCopyCount_link_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂)
    (hunion : V₁ ∪ V₂ = univ) {v : V} (hv₁ : v ∈ V₁) {k : ℕ} (hk : 1 ≤ k)
    (hfree : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H)
    {c_k ζ₀ ε₄ : ℝ} (hc_k : 0 < c_k) (hε₄_pos : 0 < ε₄) (hn101 : 101 ≤ Fintype.card V)
    (hmiss : (#(missingEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4)
    (hε₄_le : ε₄ ≤ c_k * ζ₀ / (32 * 24 * ((4 * k + 2 : ℕ) : ℝ) + 1)) :
    let A : Finset V := V₁.erase v; let B : Finset V := V₂;
    have hdisj' : Disjoint A B := hdisj.mono_left (erase_subset _ _);
    have hunion' : A ∪ B = univ.erase v := erase_union_eq_univ_erase hdisj hunion hv₁;
    let L := vertexLinkColored H v A B hdisj' hunion';
    let G_v := auxLinkGraph H v A B hdisj' hunion';
    (∀ (i : Fin 4) (ψ : Fin 5 → {u : V // u ≠ v}), IsColorEmbed (configP i) L ψ →
      c_k * (Fintype.card V : ℝ) ^ (4 * k + 2 - 6) ≤ #(pExtensionSet G_v v hk ψ)) →
    ∀ i : Fin 4,
      (colorCopyCount (configP i) L : ℝ) ≤ ζ₀ * (Fintype.card {u : V // u ≠ v} : ℝ) ^ 5 := by
  intro A B hdisj' hunion' L G_v hP_Gv i
  let m : ℕ := 4 * k + 2; set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let Ψ := univ.filter fun ψ : Fin 5 → {u : V // u ≠ v} ↦ IsColorEmbed (configP i) L ψ
  have hΨ_card : #Ψ = colorCopyCount (configP i) L :=
    card_filter_isColorEmbed_eq_colorCopyCount (configP i) L
  let ℳ := missingEdges H V₁ V₂
  let S_v : Finset (Fin m) := {⟨m - 1, by omega⟩}; let f_v : Fin m → V := fun _ ↦ v
  let BadArc (j : Fin m) : Finset (Fin m → V) := univ.filter fun f : Fin m → V ↦
    Function.Injective f ∧ (∀ t ∈ S_v, f t = f_v t) ∧ (cyclicArcFinset m 4 j).image f ∈ ℳ
  let J_off : Finset (Fin m) :=
    univ.filter fun j : Fin m ↦ ⟨m - 1, by omega⟩ ∉ cyclicArcFinset m 4 j
  have hsub_bad : Ψ.biUnion (pExtensionSet G_v v hk) ⊆ J_off.biUnion BadArc := by
    intro f hf
    rcases mem_biUnion.mp hf with ⟨_, _, hf_ext⟩
    rcases mem_pExtensionSet_iff.mp hf_ext with ⟨hf_emb, hfv, _, _, _, _, _⟩
    rcases isEmbed_iff.mp hf_emb with ⟨hfinj, hfhom⟩
    have hex_notH : ∃ e ∈ (tightCycleMinus 4 m (by omega)).edges, e.image f ∉ H.edges := by
      by_contra hall; push Not at hall
      exact hfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr hall⟩⟩)
    rcases hex_notH with ⟨e, he_cyc, he_notH⟩
    rcases (mem_tightCycle_edges_iff (by omega)).mp
      (mem_tightCycleMinus_edges_iff.mp he_cyc).2.2 with ⟨j, rfl⟩
    have he_oddAB : (cyclicArcFinset m 4 j).image f ∈ (oddBipartite 2 A B).edges := by
      rcases mem_union.mp (isHom_iff.mp hfhom _ he_cyc) with h1 | h2
      · exact h1
      · rcases Finset.mem_image.mp h2 with ⟨T, hTL, hEq⟩
        exact absurd (hEq ▸ mem_edges_vertexLinkColored_iff.mp hTL) he_notH
    have hv_not_img : v ∉ (cyclicArcFinset m 4 j).image f := fun hv_im ↦
      (mem_erase.mp (hunion' ▸ (mem_oddBipartite_edges_iff.mp he_oddAB).1 hv_im)).1 rfl
    have he_ℳ : (cyclicArcFinset m 4 j).image f ∈ ℳ := by
      refine mem_missingEdges_iff.mpr ⟨?_, he_notH⟩
      rcases mem_oddBipartite_edges_iff.mp he_oddAB with ⟨_, hcard4, hoddA⟩
      rw [mem_oddBipartite_edges_iff, hunion]
      refine ⟨subset_univ _, hcard4, ?_⟩
      rwa [show (cyclicArcFinset m 4 j).image f ∩ V₁ = (cyclicArcFinset m 4 j).image f ∩ A by
        ext x; simp only [A, mem_inter, mem_erase]
        exact ⟨fun ⟨hx, hx1⟩ ↦ ⟨hx, fun h ↦ hv_not_img (h ▸ hx), hx1⟩,
          fun ⟨hx, _, hx1⟩ ↦ ⟨hx, hx1⟩⟩]
    exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, fun hm1 ↦
      hv_not_img (hfv ▸ mem_image_of_mem f hm1)⟩,
      mem_filter.mpr ⟨mem_univ _, hfinj, fun t ht ↦ (mem_singleton.mp ht).symm ▸ hfv, he_ℳ⟩⟩
  have hBadArc_le : ∀ j ∈ J_off, #(BadArc j) ≤ 24 * #ℳ * n ^ (m - 5) := fun j hj ↦ by
    have hm1_not : ⟨m - 1, by omega⟩ ∉ cyclicArcFinset m 4 j := (mem_filter.mp hj).2
    have hA_card : #(cyclicArcFinset m 4 j) = 4 := card_cyclicArcFinset (by omega) j
    have hinj_Sv : Set.InjOn f_v ↑S_v := fun _ hx _ hy _ ↦ by
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy; exact hx.trans hy.symm
    have hbound := card_inj_ext_arc_mem_le ℳ (fun _ ↦ card_eq_four_of_mem_missingEdges) S_v f_v
      hinj_Sv (cyclicArcFinset m 4 j) hA_card
    rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hm1_not), image_empty,
      setCodegree_empty, sdiff_eq_left.mpr (disjoint_singleton_right.mpr hm1_not),
      card_union_of_disjoint (disjoint_singleton_left.mpr hm1_not), card_singleton, hA_card,
      show Nat.factorial 4 = 24 by decide, show m - (1 + 4) = m - 5 by omega] at hbound
    calc #(BadArc j) ≤ #ℳ * 24 * n ^ (m - 5) := hbound
      _ = 24 * #ℳ * n ^ (m - 5) := by ring
  have hunion_le : #(Ψ.biUnion (pExtensionSet G_v v hk)) ≤ 24 * m * #ℳ * n ^ (m - 5) := by
    calc #(Ψ.biUnion (pExtensionSet G_v v hk))
        ≤ #(J_off.biUnion BadArc) := card_le_card hsub_bad
      _ ≤ ∑ j ∈ J_off, #(BadArc j) := card_biUnion_le
      _ ≤ ∑ _j ∈ J_off, 24 * #ℳ * n ^ (m - 5) := sum_le_sum hBadArc_le
      _ ≤ m * (24 * #ℳ * n ^ (m - 5)) := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans_eq (card_fin m))
      _ = 24 * m * #ℳ * n ^ (m - 5) := by ring
  have hunion_ge : (#Ψ : ℝ) * (c_k * (n : ℝ) ^ (m - 6)) ≤
      (#(Ψ.biUnion (pExtensionSet G_v v hk)) : ℝ) := by
    rw [card_biUnion ((pairwiseDisjoint_pExtensionSet G_v v hk).subset (subset_univ _)),
      Nat.cast_sum]
    calc (#Ψ : ℝ) * (c_k * (n : ℝ) ^ (m - 6))
        = ∑ _ψ ∈ Ψ, c_k * (n : ℝ) ^ (m - 6) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun ψ hψ ↦ hP_Gv i ψ (mem_filter.mp hψ).2
  have hm6_eq : (n : ℝ) ^ (m - 5) = (n : ℝ) * (n : ℝ) ^ (m - 6) := by
    rw [show m - 5 = (m - 6) + 1 by dsimp [m]; omega, pow_succ']
  have hΨ_le_n5 : (#Ψ : ℝ) * c_k ≤ 24 * (m : ℝ) * ε₄ * (n : ℝ) ^ 5 := by
    have hunion_le_R : (#(Ψ.biUnion (pExtensionSet G_v v hk)) : ℝ) ≤
        24 * (m : ℝ) * (#ℳ : ℝ) * (n : ℝ) ^ (m - 5) := by exact_mod_cast hunion_le
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (n : ℝ) ^ (m - 6))
    calc (#Ψ : ℝ) * c_k * (n : ℝ) ^ (m - 6)
        = (#Ψ : ℝ) * (c_k * (n : ℝ) ^ (m - 6)) := by ring
      _ ≤ 24 * (m : ℝ) * (#ℳ : ℝ) * (n : ℝ) ^ (m - 5) := hunion_ge.trans hunion_le_R
      _ ≤ 24 * (m : ℝ) * (ε₄ * (n : ℝ) ^ 4) * ((n : ℝ) * (n : ℝ) ^ (m - 6)) := by
          rw [hm6_eq]; gcongr
      _ = (24 * (m : ℝ) * ε₄ * (n : ℝ) ^ 5) * (n : ℝ) ^ (m - 6) := by ring
  have hcard_sub : Fintype.card {u : V // u ≠ v} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v]
  have hn5_le : (n : ℝ) ^ 5 ≤ 32 * ((n - 1 : ℕ) : ℝ) ^ 5 := by
    have h1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; linarith
    calc (n : ℝ) ^ 5 ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ 5 := pow_le_pow_left₀ hn_pos.le h1 5
      _ = 32 * ((n - 1 : ℕ) : ℝ) ^ 5 := by ring
  have hε₄_mul : 32 * 24 * (m : ℝ) * ε₄ ≤ c_k * ζ₀ := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * 24 * (m : ℝ) + 1)).mp hε₄_le
    linarith [hε₄_pos]
  rw [← hΨ_card, hcard_sub]
  refine le_of_mul_le_mul_right ?_ hc_k
  calc (#Ψ : ℝ) * c_k ≤ 24 * (m : ℝ) * ε₄ * (n : ℝ) ^ 5 := hΨ_le_n5
    _ ≤ 24 * (m : ℝ) * ε₄ * (32 * ((n - 1 : ℕ) : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hn5_le (by positivity)
    _ = (32 * 24 * (m : ℝ) * ε₄) * ((n - 1 : ℕ) : ℝ) ^ 5 := by ring
    _ ≤ (c_k * ζ₀) * ((n - 1 : ℕ) : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hε₄_mul (by positivity)
    _ = (ζ₀ * ((n - 1 : ℕ) : ℝ) ^ 5) * c_k := by ring

private lemma real_choose3_lower_bound {n : ℝ} {a : ℕ} (hn : 101 ≤ n)
    (ha : (48 / 100) * n ≤ (a : ℝ)) : (1 / 1000) * n ^ 3 ≤ (a.choose 3 : ℝ) := by
  have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (a : ℝ))
  have hnat : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose a 3
    have hf3 : (3 : ℕ).factorial = 6 := by decide
    have hd : a.descFactorial 3 = a * (a - 1) * (a - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]; ring
    rw [hf3, hd] at h; omega
  have hcast : (6 : ℝ) * (a.choose 3 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
    have h1 : (6 : ℝ) * (a.choose 3 : ℝ) =
        (a : ℝ) * ((a - 1 : ℕ) : ℝ) * ((a - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 2 ≤ a)] at h1
    push_cast at h1; exact h1
  have h12 : ((47 / 100) * n) * ((46 / 100) * n) ≤ ((a : ℝ) - 1) * ((a : ℝ) - 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h123 : ((48 / 100) * n) * (((47 / 100) * n) * ((46 / 100) * n)) ≤
      (a : ℝ) * (((a : ℝ) - 1) * ((a : ℝ) - 2)) :=
    mul_le_mul ha h12 (by positivity) (by linarith)
  nlinarith [pow_pos (by linarith : 0 < n) 3]

/-- **Claim 4.13**: for every `k ≥ 1` and `ε₃ > 0`, there exist
`ε₄ > 0`, `0 < α_L ≤ 1 / 100`, and `N₀ : ℕ` such that under `N₀ ≤ n`, $C_{4k+2}^{4-}$-freeness,
`b4 n ≤ #H.edges`, `b4 n - b4 (n - 1) ≤ H.minDegree`, `IsMaxOddPartition H V₁ V₂`, and
`#(badEdges H V₁ V₂), #(missingEdges H V₁ V₂) ≤ ε₄ * n^4`, every vertex `v` satisfies
`d_{\mathcal{M}}(v) + d_{\mathcal{B}}(v) ≤ ε₃ * n^3`. -/
theorem vertex_missing_and_bad_le.{u} {k : ℕ} (hk : 1 ≤ k) {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ ε₄ : ℝ, 0 < ε₄ ∧ ∃ α_L : ℝ, 0 < α_L ∧ α_L ≤ 1 / 100 ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (H : UniformHypergraph 4 V)
        (V₁ V₂ : Finset V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
        b4 (Fintype.card V) ≤ #H.edges →
        b4 (Fintype.card V) - b4 (Fintype.card V - 1) ≤ H.minDegree →
        IsMaxOddPartition H V₁ V₂ →
        (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 →
        (#(missingEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 →
        ∀ v : V,
          ((#(missingEdges H V₁ V₂ |>.filter (v ∈ ·)) +
            #(badEdges H V₁ V₂ |>.filter (v ∈ ·)) : ℕ) : ℝ) ≤
            ε₃ * (Fintype.card V : ℝ) ^ 3 := by
  let ξ : ℝ := min (ε₃ / 4) (1 / 10 ^ 5)
  obtain ⟨δ₀, hδ₀, ζ₀, hζ₀, n_LLS, hLLS⟩ :=
    local_link_stability (ξ := ξ) (lt_min (by positivity) (by positivity))
  let α_L : ℝ := min δ₀ (1 / 100)
  have hα_pos : 0 < α_L := lt_min hδ₀ (by positivity)
  have hα_le : α_L ≤ 1 / 100 := min_le_right _ _
  obtain ⟨c_k, hc_k, n_P, hP⟩ := p_extension.{u} hk
  obtain ⟨ε₄_ps, hε₄_ps, n_ps, hps⟩ := part_size_balance_of_badEdges_le hα_pos hα_le
  obtain ⟨n_deg, hdeg⟩ := exists_b4_sub_ge_choose3 hδ₀
  let m : ℕ := 4 * k + 2
  let ε₄ : ℝ := min ε₄_ps (c_k * ζ₀ / (32 * 24 * (m : ℝ) + 1))
  let n_slack : ℕ := ⌈2 * (1 + δ₀) / δ₀⌉₊ + 2
  let N₀ : ℕ := max (max (max n_LLS n_P) (max n_ps n_deg)) (max 100 n_slack)
  refine ⟨ε₄, lt_min hε₄_ps (by positivity), α_L, hα_pos, hα_le, N₀ + 1, ?_⟩
  have hleft : ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (H : UniformHypergraph 4 V) (V₁ V₂ : Finset V),
      N₀ + 1 ≤ Fintype.card V →
      ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
      b4 (Fintype.card V) ≤ #H.edges →
      b4 (Fintype.card V) - b4 (Fintype.card V - 1) ≤ H.minDegree →
      IsMaxOddPartition H V₁ V₂ →
      (#(badEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 →
      (#(missingEdges H V₁ V₂) : ℝ) ≤ ε₄ * (Fintype.card V : ℝ) ^ 4 →
      ∀ v ∈ V₁,
        ((#(missingEdges H V₁ V₂ |>.filter (v ∈ ·)) +
          #(badEdges H V₁ V₂ |>.filter (v ∈ ·)) : ℕ) : ℝ) ≤
          ε₃ * (Fintype.card V : ℝ) ^ 3 := by
    intro V _ _ _ H V₁ V₂ hn hfree hb4 hmindeg hmax hbad hmiss v hv₁
    set n : ℕ := Fintype.card V
    have hn_base : N₀ ≤ n := Nat.le_of_succ_le hn
    have hn101 : 101 ≤ n := by
      have := (le_max_left 100 n_slack).trans ((le_max_right _ _).trans hn_base); omega
    have hn101_R : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn101
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    obtain ⟨hbal, hmin_parts⟩ := hps H V₁ V₂
      ((le_max_left n_ps n_deg).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hn_base)))
      hmax.1 hmax.2.1 hb4
      (hbad.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    have hV₁_ge : (49 / 100) * (n : ℝ) ≤ (#V₁ : ℝ) := hmin_parts.trans (min_le_left _ _)
    have hV₂_ge : (49 / 100) * (n : ℝ) ≤ (#V₂ : ℝ) := hmin_parts.trans (min_le_right _ _)
    let A : Finset V := V₁.erase v; let B : Finset V := V₂
    have hdisj' : Disjoint A B := hmax.1.mono_left (erase_subset _ _)
    have hunion' : A ∪ B = univ.erase v := erase_union_eq_univ_erase hmax.1 hmax.2.1 hv₁
    let L := vertexLinkColored H v A B hdisj' hunion'
    have hcard_sub : Fintype.card {u : V // u ≠ v} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq v]
    have hA_card : (#A : ℝ) = (#V₁ : ℝ) - 1 := by
      have : (#A : ℝ) + 1 = (#V₁ : ℝ) := by exact_mod_cast card_erase_add_one hv₁
      linarith
    have hLA : #L.partA = #A := by
      dsimp only [L]; rw [vertexLinkColored_partA, Finset.card_subtype]
      congr 1
      exact filter_true_of_mem fun x hx hxv ↦ by rw [hxv] at hx; exact notMem_erase v V₁ hx
    have hLB : #L.partB = #B := by
      dsimp only [L]; rw [vertexLinkColored_partB, Finset.card_subtype]
      congr 1
      exact filter_true_of_mem fun x hx hxv ↦ disjoint_left.mp hmax.1 hv₁ (hxv ▸ hx)
    have hL_bal :
        |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ δ₀ * (Fintype.card {u : V // u ≠ v} : ℝ) := by
      rw [hLA, hLB, hcard_sub, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hslack_le : 2 * (1 + δ₀) / δ₀ ≤ (n : ℝ) := by
        have hns := (le_max_right 100 n_slack).trans ((le_max_right _ _).trans hn_base)
        exact (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [n_slack] at hns; omega))
      have hslack_mul : 2 * (1 + δ₀) ≤ δ₀ * (n : ℝ) := by
        linarith [(div_le_iff₀ hδ₀).mp hslack_le]
      have h1 : |(#V₁ : ℝ) - (#V₂ : ℝ)| ≤ (δ₀ / 2) * (n : ℝ) :=
        hbal.trans (mul_le_mul_of_nonneg_right
          (by linarith [min_le_left δ₀ (1 / 100)]) hn_pos.le)
      have := abs_le.mp h1; rw [abs_le]; constructor <;> linarith
    have hL_edges : (1 / 2 - δ₀) * ((Fintype.card {u : V // u ≠ v}).choose 3 : ℝ) ≤
        (#L.graph.edges : ℝ) := by
      rw [hcard_sub, card_edges_vertexLinkColored_eq_degree]
      exact (hdeg n ((le_max_right n_ps n_deg).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hn_base)))).trans
        (by exact_mod_cast (hmindeg.trans (H.minDegree_le_degree v)))
    let G_v := auxLinkGraph H v A B hdisj' hunion'
    have hGv_off : ∀ e ⊆ univ.erase v, #e = 4 →
        (e ∈ G_v.edges ↔ e ∈ (oddBipartite 2 A B).edges) := fun e he_sub _ ↦ by
      simp only [G_v, auxLinkGraph, mem_union, Finset.mem_image, or_iff_left_iff_imp]
      rintro ⟨T, _, rfl⟩; exact absurd (he_sub (mem_insert_self v _)) (notMem_erase v univ)
    have hGv_link : vertexLinkColored G_v v A B hdisj' hunion' = L := by
      ext1
      · ext T; rw [mem_edges_vertexLinkColored_iff]
        simp only [G_v, auxLinkGraph, mem_union, Finset.mem_image]
        refine ⟨?_, fun hTL ↦ Or.inr ⟨T, hTL, rfl⟩⟩
        rintro (hodd | ⟨T', hT', hEq⟩)
        · exact absurd rfl (mem_erase.mp
            (hunion' ▸ (mem_oddBipartite_edges_iff.mp hodd).1 (mem_insert_self v _))).1
        · have hnot : ∀ U : Finset {u : V // u ≠ v},
              v ∉ U.map (Function.Embedding.subtype _) := fun _ hv ↦ by
            rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
          have hmap : T'.map (Function.Embedding.subtype _) =
              T.map (Function.Embedding.subtype _) := by
            simpa [erase_insert (hnot T'), erase_insert (hnot T)] using
              congrArg (fun S : Finset V ↦ S.erase v) hEq
          rwa [← (Finset.mapEmbedding (Function.Embedding.subtype _)).injective hmap]
      · simp only [L, vertexLinkColored_partA]
      · simp only [L, vertexLinkColored_partB]
    have hP_Gv : ∀ (i : Fin 4) (ψ : Fin 5 → {u : V // u ≠ v}), IsColorEmbed (configP i) L ψ →
        c_k * (Fintype.card V : ℝ) ^ (4 * k + 2 - 6) ≤ #(pExtensionSet G_v v hk ψ) :=
      fun i ψ hψ ↦ hP G_v v A B hdisj' hunion'
        ((le_max_right n_LLS n_P).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans hn_base)))
        (by linarith) (by linarith) hGv_off i ψ (by rwa [hGv_link])
    have hL_P := colorCopyCount_link_le H V₁ V₂ hmax.1 hmax.2.1 hv₁ hk hfree hc_k
      (lt_min hε₄_ps (by positivity)) hn101 hmiss (min_le_right _ _) hP_Gv
    have hn_LLS' : n_LLS ≤ Fintype.card {u : V // u ≠ v} := by
      rw [hcard_sub]
      have h1 : n_LLS ≤ n := (le_max_left n_LLS n_P).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hn_base))
      omega
    have hstab := hLLS L hn_LLS' hL_bal hL_edges hL_P
    have hnot_even : ¬ (L.graph.editDist (evenTriples L.partA L.partB) : ℝ) ≤
        ξ * (Fintype.card {u : V // u ≠ v} : ℝ) ^ 3 := by
      intro heven_le; rw [hcard_sub] at heven_le
      have hdisj_OE : Disjoint (oddTriples L.partA L.partB).edges
          (evenTriples L.partA L.partB).edges := disjoint_left.mpr fun T hO hE ↦ by
        have h1 := (mem_oddTriples_edges_iff.mp hO).2.2
        have h2 := (mem_evenTriples_edges_iff.mp hE).2.2
        rw [Nat.odd_iff] at h1; rw [Nat.even_iff] at h2; omega
      have hgv_nat : #(L.graph.edges ∩ (oddTriples L.partA L.partB).edges) ≤
          L.graph.editDist (evenTriples L.partA L.partB) := by
        rw [editDist_def]
        exact card_le_card fun T hT ↦ mem_symmDiff.mpr
          (Or.inl ⟨(mem_inter.mp hT).1, disjoint_left.mp hdisj_OE (mem_inter.mp hT).2⟩)
      have hgv_le : (#(L.graph.edges ∩ (oddTriples L.partA L.partB).edges) : ℝ) ≤
          ξ * ((n - 1 : ℕ) : ℝ) ^ 3 := (Nat.cast_le.mpr hgv_nat).trans heven_le
      have hhv_ge : (#(evenTriples L.partA L.partB).edges : ℝ) - ξ * ((n - 1 : ℕ) : ℝ) ^ 3 ≤
          (#(L.graph.edges ∩ (evenTriples L.partA L.partB).edges) : ℝ) := by
        have h1R : (#(L.graph.edges ∩ (evenTriples L.partA L.partB).edges) : ℝ) +
            (#((evenTriples L.partA L.partB).edges \ L.graph.edges) : ℝ) =
            (#(evenTriples L.partA L.partB).edges : ℝ) := by
          have := card_inter_add_card_sdiff (evenTriples L.partA L.partB).edges L.graph.edges
          rw [inter_comm] at this; exact_mod_cast this
        have hc_nat : #((evenTriples L.partA L.partB).edges \ L.graph.edges) ≤
            L.graph.editDist (evenTriples L.partA L.partB) := by
          rw [editDist_def]
          exact card_le_card fun _ hT ↦ mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hT))
        have hcR : (#((evenTriples L.partA L.partB).edges \ L.graph.edges) : ℝ) ≤
            ξ * ((n - 1 : ℕ) : ℝ) ^ 3 := (Nat.cast_le.mpr hc_nat).trans heven_le
        linarith
      have heven_large : (1 / 1000 : ℝ) * (n : ℝ) ^ 3 ≤
          (#(evenTriples L.partA L.partB).edges : ℝ) := by
        have hc_ge : (#A).choose 3 ≤ #(evenTriples L.partA L.partB).edges := by
          rw [← hLA, ← card_powersetCard]
          exact card_le_card fun T hT ↦ mem_evenTriples_edges_iff.mpr
            ⟨L.partA_union_partB ▸ subset_univ _, (mem_powersetCard.mp hT).2, by
              rw [disjoint_iff_inter_eq_empty.mp
                (L.disjoint_parts.mono_left (mem_powersetCard.mp hT).1), card_empty]
              exact Even.zero⟩
        have hA_low : (48 / 100 : ℝ) * (n : ℝ) ≤ (#A : ℝ) := by linarith
        exact (real_choose3_lower_bound hn101_R hA_low).trans (by exact_mod_cast hc_ge)
      have hopt_R : (#(L.graph.edges ∩ (evenTriples L.partA L.partB).edges) : ℝ) ≤
          (#(L.graph.edges ∩ (oddTriples L.partA L.partB).edges) : ℝ) := by
        exact_mod_cast card_link_inter_evenTriples_le_oddTriples hmax hv₁
      have hξ_le : ξ ≤ 1 / 10 ^ 5 := min_le_right _ _
      have hn1_le : ((n - 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) 3
      have hξn : ξ * ((n - 1 : ℕ) : ℝ) ^ 3 ≤ (1 / 10 ^ 5 : ℝ) * (n : ℝ) ^ 3 :=
        mul_le_mul hξ_le hn1_le (by positivity) (by positivity)
      linarith [pow_pos hn_pos 3]
    have hodd_le := (min_le_iff.mp hstab).resolve_right hnot_even
    rw [hcard_sub] at hodd_le
    rw [sum_filter_mem_bad_missing_eq_link_editDist H V₁ V₂ hmax.1 hmax.2.1 hv₁]
    have hn1_le : ((n - 1 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) 3
    have h1 := hodd_le.trans (mul_le_mul (min_le_left (ε₃ / 4) _) hn1_le (by positivity)
      (by positivity))
    nlinarith [pow_pos hn_pos 3]
  intro V _ _ _ H V₁ V₂ hn hfree hb4 hmindeg hmax hbad hmiss v
  rcases mem_union.mp (hmax.2.1 ▸ mem_univ v) with hv₁ | hv₂
  · exact hleft H V₁ V₂ hn hfree hb4 hmindeg hmax hbad hmiss v hv₁
  · have hmax_sw := hmax.symm
    have h := hleft H V₂ V₁ hn hfree hb4 hmindeg hmax_sw
      (by rwa [badEdges_comm H hmax.1.symm]) (by rwa [missingEdges_comm H hmax.1.symm]) v hv₂
    rwa [missingEdges_comm H hmax.1.symm, badEdges_comm H hmax.1.symm] at h

end Papers.arxiv_2606_22828
