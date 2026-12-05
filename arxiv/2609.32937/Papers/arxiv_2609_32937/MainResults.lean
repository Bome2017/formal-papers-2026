module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, "Sharper Zarankiewicz and
   Diagonal Bipartite Ramsey Bounds", arXiv:2609.32937, https://arxiv.org/abs/2609.32937.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32937.OneStep

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Dense Zarankiewicz Bound and Diagonal Bipartite Ramsey Bound

This module formalizes under standard Lean axioms the main dense Zarankiewicz theorem,
diagonal Kővári–Sós–Turán comparison, diagonal bipartite Ramsey bound, and explicit
intended-domain joint non-vacuity witnesses for the dense and one-step regimes.

## Main declarations

- `Papers.arxiv_2609_32937.sum_powersetCard_card_bipEdgesBetween`,
  `Papers.arxiv_2609_32937.exists_subset_card_eq_two_mul_card_bipEdgesBetween_ge`:
  combinatorial double-counting identity and averaging lemma for `M`-element balanced subgraphs.
- `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_nat`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_fin`:
  dense Zarankiewicz theorem at density at least `1 / 2` for `N ≥ 2 ^ (t + 81)`.
- `Papers.arxiv_2609_32937.two_mul_zarankiewicz_lt_sq`,
  `Papers.arxiv_2609_32937.zarankiewicz_lt_half_sq`,
  `Papers.arxiv_2609_32937.zarankiewicz_diag_kst_le`: Zarankiewicz upper bounds and the
  diagonal Kővári–Sós–Turán inequality.
- `Papers.arxiv_2609_32937.isEdgeRamsey₂_completeBipartiteGraph_two_pow`,
  `Papers.arxiv_2609_32937.bipartiteRamseyNumber_diag_le`: diagonal bipartite Ramsey bound
  `b(t, t) ≤ 2 ^ (t + 81)`.
- `Papers.arxiv_2609_32937.exists_half_density_graph_witness`,
  `Papers.arxiv_2609_32937.exists_one_step_witness`: explicit finite constructions
  witnessing joint satisfiability of the dense half-density threshold and the four one-step
  theorem hypotheses.

## Source correspondence

All references correspond to `bipartite_ramsey.tex`:

- Section 1: `zarankiewicz_diag_kst_le`.
- Section 1 & Section 6.3: `sum_powersetCard_card_bipEdgesBetween`,
  `exists_subset_card_eq_two_mul_card_bipEdgesBetween_ge`,
  `isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge`,
  `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half`,
  `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_nat`,
  `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_fin`,
  `two_mul_zarankiewicz_lt_sq`, `zarankiewicz_lt_half_sq`.
- Section 1 & Section 6.3:
  `isEdgeRamsey₂_completeBipartiteGraph_two_pow`, `bipartiteRamseyNumber_diag_le`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2609_32937

/-! ### 1. Double Counting and the Dense Zarankiewicz Theorem -/

section HalfDensityTheorem

private lemma card_powersetCard_filter_mem {α : Type*} [Fintype α] [DecidableEq α]
    {N M : ℕ} (hα : Fintype.card α = N) (hM : 1 ≤ M) (x : α) :
    #(((Finset.univ : Finset α).powersetCard M).filter (x ∈ ·)) = (N - 1).choose (M - 1) := by
  have hbij :
      #(((Finset.univ : Finset α).powersetCard M).filter (x ∈ ·)) =
        #((Finset.univ.erase x).powersetCard (M - 1)) := by
    refine (Finset.card_bij (fun T _ ↦ insert x T) ?_ ?_ ?_).symm
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hxT : x ∉ T := fun hx ↦ (Finset.mem_erase.mp (hT.1 hx)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self x T⟩
      rw [Finset.card_insert_of_notMem hxT, hT.2]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_powersetCard] at hT₁ hT₂
      have hx₁ : x ∉ T₁ := fun hx ↦ (Finset.mem_erase.mp (hT₁.1 hx)).1 rfl
      have hx₂ : x ∉ T₂ := fun hx ↦ (Finset.mem_erase.mp (hT₂.1 hx)).1 rfl
      have := congrArg (fun S ↦ S.erase x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine ⟨S.erase x, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hS.2⟩
      · intro y hy
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, Finset.mem_univ y⟩
      · rw [Finset.card_erase_of_mem hS.2, hS.1.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, hα]

/-- Double-counting identity for `bipEdgesBetween G S T` summed over all `M`-element subsets
`S ⊆ L` and `T ⊆ R` when `|L| = |R| = N` and `1 ≤ M`. -/
theorem sum_powersetCard_card_bipEdgesBetween {L R : Type*} [Fintype L] [Fintype R]
    {N M : ℕ} (hL : Fintype.card L = N) (hR : Fintype.card R = N) (hM : 1 ≤ M)
    (G : SimpleGraph (L ⊕ R)) :
    ∑ S ∈ (Finset.univ : Finset L).powersetCard M,
        ∑ T ∈ (Finset.univ : Finset R).powersetCard M, #(bipEdgesBetween G S T) =
      #(bipEdges G) * ((N - 1).choose (M - 1)) ^ 2 := by
  classical
  have hcard : ∀ (S : Finset L) (T : Finset R),
      #(bipEdgesBetween G S T) =
        ∑ p ∈ bipEdges G, if p.1 ∈ S ∧ p.2 ∈ T then 1 else 0 := by
    intro S T
    have heq : bipEdgesBetween G S T =
        (bipEdges G).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∈ T) := by
      ext p
      simp only [mem_bipEdgesBetween_iff, Finset.mem_filter, mem_bipEdges_iff]
      tauto
    rw [heq, Finset.card_filter]
  simp_rw [hcard]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset R).powersetCard M) (t := bipEdges G)]
  rw [Finset.sum_comm]
  have hterm :
      ∀ p ∈ bipEdges G,
        (∑ S ∈ (Finset.univ : Finset L).powersetCard M,
            ∑ T ∈ (Finset.univ : Finset R).powersetCard M,
              if p.1 ∈ S ∧ p.2 ∈ T then 1 else 0) =
          ((N - 1).choose (M - 1)) ^ 2 := by
    intro p _
    have hsplit :
        ∀ (S : Finset L) (T : Finset R),
          (if p.1 ∈ S ∧ p.2 ∈ T then (1 : ℕ) else 0) =
            (if p.1 ∈ S then 1 else 0) * (if p.2 ∈ T then 1 else 0) := by
      intro S T
      by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ T <;> simp [h1, h2]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.card_filter]
    rw [card_powersetCard_filter_mem hL hM p.1, card_powersetCard_filter_mem hR hM p.2, sq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

/-- Averaging lemma: if `|L| = |R| = N`, `1 ≤ M ≤ N`, and `N ^ 2 ≤ 2 * #(bipEdges G)`, then some
pair `(S, T)` of `M`-element subsets satisfies `M ^ 2 ≤ 2 * #(bipEdgesBetween G S T)`. -/
theorem exists_subset_card_eq_two_mul_card_bipEdgesBetween_ge
    {L R : Type*} [Fintype L] [Fintype R] {N M : ℕ}
    (hL : Fintype.card L = N) (hR : Fintype.card R = N) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    {G : SimpleGraph (L ⊕ R)} (he : N ^ 2 ≤ 2 * #(bipEdges G)) :
    ∃ (S : Finset L) (T : Finset R), #S = M ∧ #T = M ∧ M ^ 2 ≤ 2 * #(bipEdgesBetween G S T) := by
  classical
  let U_L : Finset (Finset L) := (Finset.univ : Finset L).powersetCard M
  let U_R : Finset (Finset R) := (Finset.univ : Finset R).powersetCard M
  have hpos_N : 0 < N := lt_of_lt_of_le hM1 hMN
  have hpos_choose : 0 < N.choose M := Nat.choose_pos hMN
  have hcard_UL : #U_L = N.choose M := by simp [U_L, hL]
  have hcard_UR : #U_R = N.choose M := by simp [U_R, hR]
  have hne_UL : U_L.Nonempty := Finset.card_pos.mp (hcard_UL.symm ▸ hpos_choose)
  have hne_UR : U_R.Nonempty := Finset.card_pos.mp (hcard_UR.symm ▸ hpos_choose)
  have hchoose_id : N * (N - 1).choose (M - 1) = M * N.choose M := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (M - 1)
    rw [Nat.sub_add_cancel hpos_N, Nat.sub_add_cancel hM1] at h
    linarith
  have hsum := sum_powersetCard_card_bipEdgesBetween hL hR hM1 G
  have hmul_sum :
      N ^ 2 * M ^ 2 * (N.choose M) ^ 2 ≤
        2 * N ^ 2 * (∑ S ∈ U_L, ∑ T ∈ U_R, #(bipEdgesBetween G S T)) := by
    change N ^ 2 * M ^ 2 * (N.choose M) ^ 2 ≤
      2 * N ^ 2 * (∑ S ∈ (Finset.univ : Finset L).powersetCard M,
        ∑ T ∈ (Finset.univ : Finset R).powersetCard M, #(bipEdgesBetween G S T))
    rw [hsum]
    calc N ^ 2 * M ^ 2 * (N.choose M) ^ 2
        = N ^ 2 * (M * N.choose M) ^ 2 := by ring
      _ = N ^ 2 * (N * (N - 1).choose (M - 1)) ^ 2 := by rw [hchoose_id]
      _ = N ^ 2 * (N ^ 2 * ((N - 1).choose (M - 1)) ^ 2) := by ring
      _ ≤ (2 * #(bipEdges G)) * (N ^ 2 * ((N - 1).choose (M - 1)) ^ 2) :=
          Nat.mul_le_mul_right _ he
      _ = 2 * N ^ 2 * (#(bipEdges G) * ((N - 1).choose (M - 1)) ^ 2) := by ring
  by_contra! hlt
  have hinner :
      ∀ S ∈ U_L, ∑ T ∈ U_R, 2 * #(bipEdgesBetween G S T) < N.choose M * M ^ 2 := by
    intro S hS
    have hScard : #S = M := (Finset.mem_powersetCard.mp hS).2
    calc ∑ T ∈ U_R, 2 * #(bipEdgesBetween G S T)
        < ∑ _T ∈ U_R, M ^ 2 :=
          Finset.sum_lt_sum (fun T hT ↦ (hlt S T hScard (Finset.mem_powersetCard.mp hT).2).le)
            (let ⟨T₀, hT₀⟩ := hne_UR
             ⟨T₀, hT₀, hlt S T₀ hScard (Finset.mem_powersetCard.mp hT₀).2⟩)
      _ = N.choose M * M ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_UR]
  have houter :
      ∑ S ∈ U_L, ∑ T ∈ U_R, 2 * #(bipEdgesBetween G S T) < (N.choose M) ^ 2 * M ^ 2 := by
    calc ∑ S ∈ U_L, ∑ T ∈ U_R, 2 * #(bipEdgesBetween G S T)
        < ∑ _S ∈ U_L, (N.choose M * M ^ 2) :=
          Finset.sum_lt_sum (fun S hS ↦ (hinner S hS).le)
            (let ⟨S₀, hS₀⟩ := hne_UL; ⟨S₀, hS₀, hinner S₀ hS₀⟩)
      _ = (N.choose M) ^ 2 * M ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, hcard_UL]
          ring
  have hN2_pos : 0 < N ^ 2 := pow_pos hpos_N 2
  have hstrict :
      2 * N ^ 2 * (∑ S ∈ U_L, ∑ T ∈ U_R, #(bipEdgesBetween G S T)) <
        N ^ 2 * M ^ 2 * (N.choose M) ^ 2 := by
    have hmul_lt := Nat.mul_lt_mul_of_pos_left houter hN2_pos
    have hlhs :
        N ^ 2 * (∑ S ∈ U_L, ∑ T ∈ U_R, 2 * #(bipEdgesBetween G S T)) =
          2 * N ^ 2 * (∑ S ∈ U_L, ∑ T ∈ U_R, #(bipEdgesBetween G S T)) := by
      simp_rw [← Finset.mul_sum]; ring
    have hrhs : N ^ 2 * ((N.choose M) ^ 2 * M ^ 2) = N ^ 2 * M ^ 2 * (N.choose M) ^ 2 := by ring
    omega
  omega

/-- Dense Zarankiewicz theorem in bipartite-edge form: if `|L| = |R| = N`, `1 ≤ t`,
`2 ^ (t + 81) ≤ N`, and `N ^ 2 ≤ 2 * #(bipEdges G)`, then `G` contains `K_{t, t}`. -/
theorem isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge
    {t N : ℕ} (ht : 1 ≤ t) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {G : SimpleGraph (L ⊕ R)} (hN : 2 ^ (t + 81) ≤ N) (he : N ^ 2 ≤ 2 * #(bipEdges G)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  classical
  set M : ℕ := 2 ^ (t + 81)
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  obtain ⟨S, T, hS, hT, hST⟩ :=
    exists_subset_card_eq_two_mul_card_bipEdgesBetween_ge hL hR hM1 hN he
  have hMeven : 2 ∣ M ^ 2 := by
    have hM2 : M = 2 * 2 ^ (t + 80) := by
      dsimp [M]; rw [show t + 81 = (t + 80) + 1 by omega, pow_succ']
    rw [hM2]
    exact ⟨2 * (2 ^ (t + 80)) ^ 2, by ring⟩
  have hM2_div : 2 * (M ^ 2 / 2) = M ^ 2 := Nat.mul_div_cancel' hMeven
  have hle_half : M ^ 2 / 2 ≤ #(bipEdgesBetween G S T) := by omega
  obtain ⟨E', hE'sub, hE'card⟩ := Finset.exists_subset_card_eq hle_half
  let J : SimpleGraph (↥S ⊕ ↥T) := Finset.bipartiteGraph E' S T
  have hE'_prod : E' ⊆ S ×ˢ T := fun p hp ↦ by
    obtain ⟨hx, hy, _⟩ := (mem_bipEdgesBetween_iff G S T p).mp (hE'sub hp)
    exact Finset.mem_product.mpr ⟨hx, hy⟩
  have hJ_edges : #(bipEdges J) = M ^ 2 / 2 := by
    rw [card_bipEdges_eq_card_edgeFinset (Finset.bipartiteGraph_le_completeBipartiteGraph E' S T),
      Finset.card_edgeFinset_bipartiteGraph hE'_prod, hE'card]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hhalf_real : ((M ^ 2 / 2 : ℕ) : ℝ) = (M : ℝ) ^ 2 / 2 := by
    have hcast : (2 : ℝ) * ((M ^ 2 / 2 : ℕ) : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast hM2_div
    linarith
  have hJ_dens : bipDensity J = 1 / 2 := by
    rw [bipDensity_def, hJ_edges, Fintype.card_coe, Fintype.card_coe, hS, hT, hhalf_real]
    field_simp
  have hJ_bound :
      (2 : ℝ) ^ 41 * (bipDensity J * (1 - bipDensity J)) ^ (-20 : ℤ) *
          (bipDensity J) ^ (-(t : ℤ)) ≤ (M : ℝ) := by
    rw [hJ_dens]
    have hw : ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-20 : ℤ) = (2 : ℝ) ^ 40 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_mul]
      norm_num
    have hpt : (1 / 2 : ℝ) ^ (-(t : ℤ)) = (2 : ℝ) ^ t := by
      rw [one_div, inv_zpow', neg_neg, zpow_natCast]
    rw [hw, hpt]
    have hMcast : (M : ℝ) = (2 : ℝ) ^ (t + 81) := by dsimp [M]; push_cast; rfl
    rw [hMcast, show t + 81 = 41 + 40 + t by omega, pow_add, pow_add]
  have hKJ : completeBipartiteGraph (Fin t) (Fin t) ⊑ J :=
    isContained_completeBipartiteGraph_of_fixed_density ht (by simpa using hS)
      (by simpa using hT) (by rw [hJ_dens]; norm_num) (by rw [hJ_dens]; norm_num) hJ_bound
  have hJG : J ⊑ G := by
    refine ⟨⟨⟨Sum.map Subtype.val Subtype.val, fun {u v} huv ↦ ?_⟩,
      Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩⟩⟩
    rcases u with x | y <;> rcases v with x' | y'
    · exact False.elim huv
    · exact ((mem_bipEdgesBetween_iff G S T (x.1, y'.1)).mp (hE'sub huv)).2.2
    · exact ((mem_bipEdgesBetween_iff G S T (x'.1, y.1)).mp (hE'sub huv)).2.2.symm
    · exact False.elim huv
  exact hKJ.trans hJG

/-- Dense Zarankiewicz theorem in natural-number edge-count form: if
`G ≤ completeBipartiteGraph L R` with `|L| = |R| = N`, `1 ≤ t`, `2 ^ (t + 81) ≤ N`, and
`N ^ 2 ≤ 2 * #G.edgeFinset`, then `G` contains `K_{t, t}`. -/
theorem isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_nat
    {t N : ℕ} (ht : 1 ≤ t) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph L R)
    (hN : 2 ^ (t + 81) ≤ N) (he : N ^ 2 ≤ 2 * #G.edgeFinset) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  rw [← card_bipEdges_eq_card_edgeFinset hG] at he
  exact isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge ht hL hR hN he

/-- Dense Zarankiewicz theorem: if `G ≤ completeBipartiteGraph L R` with `|L| = |R| = N`, `1 ≤ t`,
`2 ^ (t + 81) ≤ N`, and `N ^ 2 / 2 ≤ #G.edgeFinset`, then `G` contains `K_{t, t}`. -/
theorem isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half
    {t N : ℕ} (ht : 1 ≤ t) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph L R)
    (hN : 2 ^ (t + 81) ≤ N) (he : (N : ℝ) ^ 2 / 2 ≤ (#G.edgeFinset : ℝ)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  have he_nat : N ^ 2 ≤ 2 * #G.edgeFinset := by
    have hreal : (N : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by linarith
    exact_mod_cast hreal
  exact isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_nat ht hL hR hG hN he_nat

/-- Specialization of `isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half` to
`Fin N ⊕ Fin N`. -/
theorem isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_fin
    {t N : ℕ} (ht : 1 ≤ t) {G : SimpleGraph (Fin N ⊕ Fin N)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph (Fin N) (Fin N))
    (hN : 2 ^ (t + 81) ≤ N) (he : (N : ℝ) ^ 2 / 2 ≤ (#G.edgeFinset : ℝ)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G :=
  isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half ht
    (Fintype.card_fin N) (Fintype.card_fin N) hG hN he

end HalfDensityTheorem

/-! ### 2. Zarankiewicz and Diagonal Bipartite Ramsey Corollaries -/

section ZarankiewiczAndRamseyCorollaries

/-- For `1 ≤ t` and `2 ^ (t + 81) ≤ N`, `2 * SimpleGraph.zarankiewicz N N t t < N ^ 2`. -/
theorem two_mul_zarankiewicz_lt_sq {t N : ℕ} (ht : 1 ≤ t) (hN : 2 ^ (t + 81) ≤ N) :
    2 * SimpleGraph.zarankiewicz N N t t < N ^ 2 := by
  have hN1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (lt_of_lt_of_le Nat.one_le_two_pow hN)
  have hle : SimpleGraph.zarankiewicz N N t t ≤ (N ^ 2 - 1) / 2 := by
    rw [SimpleGraph.zarankiewicz_le_iff (Fintype.card_fin N) (Fintype.card_fin N)
      (Fintype.card_fin t) (Fintype.card_fin t)]
    intro G _ hG hfree
    by_contra hlt
    have he : N ^ 2 ≤ 2 * #G.edgeFinset := by omega
    exact hfree (isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_nat ht
      (Fintype.card_fin N) (Fintype.card_fin N) hG hN he)
  omega

/-- For `1 ≤ t` and `2 ^ (t + 81) ≤ N`, `SimpleGraph.zarankiewicz N N t t < N ^ 2 / 2`. -/
theorem zarankiewicz_lt_half_sq {t N : ℕ} (ht : 1 ≤ t) (hN : 2 ^ (t + 81) ≤ N) :
    (SimpleGraph.zarankiewicz N N t t : ℝ) < (N : ℝ) ^ 2 / 2 := by
  have hreal : 2 * (SimpleGraph.zarankiewicz N N t t : ℝ) < (N : ℝ) ^ 2 := by
    exact_mod_cast two_mul_zarankiewicz_lt_sq ht hN
  linarith

/-- Diagonal Kővári–Sós–Turán upper bound for `2 ≤ t` and `1 ≤ N`. -/
theorem zarankiewicz_diag_kst_le {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N) :
    (SimpleGraph.zarankiewicz N N t t : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (N : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) +
        ((t : ℝ) - 1) * (N : ℝ) := by
  have hkst := SimpleGraph.zarankiewicz_le N N t t (by omega) (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNpow : (N : ℝ) * (N : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) =
      (N : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [mul_assoc, hNpow] at hkst
  exact hkst

private lemma isEdgeRamsey₂_completeBipartiteGraph_of_le {t N : ℕ} (ht : 1 ≤ t)
    (hN : 2 ^ (t + 81) ≤ N) :
    (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin t) (Fin t)) := by
  rw [SimpleGraph.isEdgeRamsey₂_iff]
  intro C
  classical
  let G0 := C.labelGraph 0
  let G1 := C.labelGraph 1
  have hdisj : Disjoint (bipEdges G0) (bipEdges G1) := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    rw [mem_bipEdges_iff] at hp0 hp1
    obtain ⟨_, h0⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp hp0
    obtain ⟨_, h1⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp hp1
    exact zero_ne_one (h0.symm.trans h1)
  have hunion : bipEdges G0 ∪ bipEdges G1 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_bipEdges_iff, Finset.mem_univ, iff_true]
    have hadj : (completeBipartiteGraph (Fin N) (Fin N)).Adj (.inl p.1) (.inr p.2) := by simp
    rcases (by omega : C ⟨s(.inl p.1, .inr p.2), hadj⟩ = 0 ∨
        C ⟨s(.inl p.1, .inr p.2), hadj⟩ = 1) with h0 | h1
    · exact Or.inl ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, h0⟩)
    · exact Or.inr ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mpr ⟨hadj, h1⟩)
  have hsum : #(bipEdges G0) + #(bipEdges G1) = N ^ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  rcases (by omega : N ^ 2 ≤ 2 * #(bipEdges G0) ∨ N ^ 2 ≤ 2 * #(bipEdges G1)) with
    h0 | h1
  · exact Or.inl (isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge ht
      (Fintype.card_fin N) (Fintype.card_fin N) hN h0)
  · exact Or.inr (isContained_completeBipartiteGraph_of_two_mul_card_bipEdges_ge ht
      (Fintype.card_fin N) (Fintype.card_fin N) hN h1)

/-- Any `2`-edge-coloring of `K_{2 ^ (t + 81), 2 ^ (t + 81)}` contains a monochromatic `K_{t, t}`
for every `t ≥ 1`. -/
theorem isEdgeRamsey₂_completeBipartiteGraph_two_pow {t : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin (2 ^ (t + 81))) (Fin (2 ^ (t + 81)))).IsEdgeRamsey₂
      (completeBipartiteGraph (Fin t) (Fin t)) (completeBipartiteGraph (Fin t) (Fin t)) :=
  isEdgeRamsey₂_completeBipartiteGraph_of_le ht le_rfl

/-- Diagonal bipartite Ramsey upper bound `b(t, t) ≤ 2 ^ (t + 81)` for all `t ≥ 1`. -/
theorem bipartiteRamseyNumber_diag_le {t : ℕ} (ht : 1 ≤ t) :
    bipartiteRamseyNumber t t ≤ 2 ^ (t + 81) :=
  bipartiteRamseyNumber_le_iff.mpr (isEdgeRamsey₂_completeBipartiteGraph_two_pow ht)

end ZarankiewiczAndRamseyCorollaries

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def halfSplitGraph (N : ℕ) : SimpleGraph (Fin N ⊕ Fin N) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j => i.val < N / 2
    | .inr j, .inl i => i.val < N / 2
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

private instance instDecidableRelHalfSplitGraph (N : ℕ) : DecidableRel (halfSplitGraph N).Adj
  | .inl i, .inr _ => inferInstanceAs (Decidable (i.val < N / 2))
  | .inr _, .inl i => inferInstanceAs (Decidable (i.val < N / 2))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private lemma halfSplitGraph_le_completeBipartiteGraph (N : ℕ) :
    halfSplitGraph N ≤ completeBipartiteGraph (Fin N) (Fin N) := by
  rintro (i | j) (i' | j') h <;> simp [halfSplitGraph, completeBipartiteGraph_adj] at h ⊢

private lemma card_bipEdges_halfSplitGraph (N : ℕ) :
    #(bipEdges (halfSplitGraph N)) = (N / 2) * N := by
  classical
  have hprod :
      bipEdges (halfSplitGraph N) =
        (Finset.univ.filter fun i : Fin N ↦ i.val < N / 2) ×ˢ (Finset.univ : Finset (Fin N)) := by
    ext ⟨i, j⟩
    simp [mem_bipEdges_iff, halfSplitGraph]
  have hhalf : #(Finset.univ.filter fun i : Fin N ↦ i.val < N / 2) = N / 2 := by
    refine (Finset.card_bij
      (fun (k : Fin (N / 2)) _ ↦ (⟨k.val, lt_of_lt_of_le k.isLt (Nat.div_le_self N 2)⟩ : Fin N))
      ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact k.isLt
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hprod, Finset.card_product, hhalf, Finset.card_univ, Fintype.card_fin]

/-- Explicit half-density balanced graph witness for every `t ≥ 1` at `N = 2 ^ (t + 81)`:
the split bipartite graph `Adj (.inl i) (.inr j) ↔ i.val < N / 2` satisfies
`(#G.edgeFinset : ℝ) = (N : ℝ) ^ 2 / 2`, `bipDensity G = 1 / 2`,
`potentialThreshold t < potential t G`, and `K_{t, t} ⊑ G`. -/
theorem exists_half_density_graph_witness {t : ℕ} (ht : 1 ≤ t) :
    ∃ (G : SimpleGraph (Fin (2 ^ (t + 81)) ⊕ Fin (2 ^ (t + 81))))
      (_ : DecidableRel G.Adj),
      G ≤ completeBipartiteGraph (Fin (2 ^ (t + 81))) (Fin (2 ^ (t + 81))) ∧
        (#G.edgeFinset : ℝ) = ((2 ^ (t + 81) : ℕ) : ℝ) ^ 2 / 2 ∧
        bipDensity G = 1 / 2 ∧
        potentialThreshold t < potential t G ∧
        completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  set N : ℕ := 2 ^ (t + 81)
  let G := halfSplitGraph N
  have hG : G ≤ completeBipartiteGraph (Fin N) (Fin N) :=
    halfSplitGraph_le_completeBipartiteGraph N
  have hN_even : 2 ∣ N := by
    dsimp [N]
    rw [show t + 81 = (t + 80) + 1 by omega, pow_succ']
    exact ⟨2 ^ (t + 80), rfl⟩
  have hN_div : 2 * (N / 2) = N := Nat.mul_div_cancel' hN_even
  have hN_div_real : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    have hcast : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hN_div
    linarith
  have he_bip : (#(bipEdges G) : ℝ) = (N : ℝ) ^ 2 / 2 := by
    rw [card_bipEdges_halfSplitGraph N]
    push_cast
    rw [hN_div_real]
    ring
  have he_finset : (#G.edgeFinset : ℝ) = (N : ℝ) ^ 2 / 2 := by
    rw [← card_bipEdges_eq_card_edgeFinset hG]
    exact he_bip
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    dsimp [N]; positivity
  have hdens : bipDensity G = 1 / 2 := by
    rw [bipDensity_def, he_bip, Fintype.card_fin]
    field_simp
  have hbound :
      (2 : ℝ) ^ 41 * (bipDensity G * (1 - bipDensity G)) ^ (-20 : ℤ) *
          (bipDensity G) ^ (-(t : ℤ)) ≤ (N : ℝ) := by
    rw [hdens]
    have hw : ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (-20 : ℤ) = (2 : ℝ) ^ 40 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_mul]
      norm_num
    have hpt : (1 / 2 : ℝ) ^ (-(t : ℤ)) = (2 : ℝ) ^ t := by
      rw [one_div, inv_zpow', neg_neg, zpow_natCast]
    rw [hw, hpt]
    have hNcast : (N : ℝ) = (2 : ℝ) ^ (t + 81) := by dsimp [N]; push_cast; rfl
    rw [hNcast, show t + 81 = 41 + 40 + t by omega, pow_add, pow_add]
  have hpot : potentialThreshold t < potential t G :=
    potentialThreshold_lt_potential_of_fixed_density (Fintype.card_fin N) (Fintype.card_fin N)
      (by rw [hdens]; norm_num) (by rw [hdens]; norm_num) hbound
  have hK : completeBipartiteGraph (Fin t) (Fin t) ⊑ G :=
    isContained_completeBipartiteGraph_of_card_edgeFinset_ge_half_fin ht hG le_rfl he_finset.ge
  exact ⟨G, inferInstance, hG, he_finset, hdens, hpot, hK⟩

private def innerProd (d : ℕ) (x y : Fin d → ZMod 2) : ZMod 2 :=
  ∑ i : Fin d, x i * y i

private lemma innerProd_comm (d : ℕ) (x y : Fin d → ZMod 2) :
    innerProd d x y = innerProd d y x :=
  Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)

private lemma innerProd_zero_left (d : ℕ) (y : Fin d → ZMod 2) :
    innerProd d 0 y = 0 := by
  simp [innerProd]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_ne_one_iff (a : ZMod 2) : a ≠ 1 ↔ a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private def flipCoord {d : ℕ} (i₀ : Fin d) (y : Fin d → ZMod 2) : Fin d → ZMod 2 :=
  fun i ↦ if i = i₀ then y i + 1 else y i

private lemma flipCoord_involutive {d : ℕ} (i₀ : Fin d) (y : Fin d → ZMod 2) :
    flipCoord i₀ (flipCoord i₀ y) = y := by
  ext i
  dsimp [flipCoord]
  split_ifs with h
  · have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [add_assoc, h2, add_zero]
  · rfl

private lemma innerProd_flipCoord {d : ℕ} (i₀ : Fin d) (x y : Fin d → ZMod 2) :
    innerProd d x (flipCoord i₀ y) = innerProd d x y + x i₀ := by
  dsimp [innerProd, flipCoord]
  have hterm :
      ∀ i : Fin d, x i * (if i = i₀ then y i + 1 else y i) =
        x i * y i + (if i = i₀ then x i else 0) := by
    intro i
    split_ifs with h
    · rw [mul_add_one]
    · rw [add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma card_vec_zmod2 (d : ℕ) : Fintype.card (Fin d → ZMod 2) = 2 ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma two_mul_card_innerProd_eq_one {d : ℕ} {x : Fin d → ZMod 2} (hx : x ≠ 0) :
    2 * #(Finset.univ.filter fun y : Fin d → ZMod 2 ↦ innerProd d x y = 1) = 2 ^ d := by
  have hne : ∃ i₀ : Fin d, x i₀ ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_one : x i₀ = 1 := (zmod2_eq_zero_or_one (x i₀)).resolve_left hi₀
  have hbij :
      #(Finset.univ.filter fun y : Fin d → ZMod 2 ↦ innerProd d x y = 1) =
        #(Finset.univ.filter fun y : Fin d → ZMod 2 ↦ innerProd d x y ≠ 1) := by
    refine Finset.card_bij (fun y _ ↦ flipCoord i₀ y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [innerProd_flipCoord, hi₀_one, hy.2]
      decide
    · intro y₁ _ y₂ _ heq
      have := congrArg (flipCoord i₀) heq
      simpa only [flipCoord_involutive] using this
    · intro z hz
      rw [Finset.mem_filter] at hz
      have hz0 : innerProd d x z = 0 := (zmod2_ne_one_iff _).mp hz.2
      refine ⟨flipCoord i₀ z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        flipCoord_involutive i₀ z⟩
      rw [innerProd_flipCoord, hi₀_one, hz0]
      decide
  have hsum :
      #(Finset.univ.filter fun y : Fin d → ZMod 2 ↦ innerProd d x y = 1) +
          #(Finset.univ.filter fun y : Fin d → ZMod 2 ↦ innerProd d x y ≠ 1) = 2 ^ d := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_vec_zmod2]
  omega

private lemma two_mul_card_filter_innerProd_and {d : ℕ} {a b : Fin d → ZMod 2}
    {i₀ : Fin d} (ha : a i₀ = 0) (hb : b i₀ = 1) :
    2 * #(Finset.univ.filter fun v : Fin d → ZMod 2 ↦
        innerProd d a v = 1 ∧ innerProd d b v = 1) =
      #(Finset.univ.filter fun v : Fin d → ZMod 2 ↦ innerProd d a v = 1) := by
  let T : Finset (Fin d → ZMod 2) := Finset.univ.filter fun v ↦ innerProd d a v = 1
  have hS :
      (Finset.univ.filter fun v : Fin d → ZMod 2 ↦ innerProd d a v = 1 ∧ innerProd d b v = 1) =
        T.filter fun v ↦ innerProd d b v = 1 := by
    ext v
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbij :
      #(T.filter fun v ↦ innerProd d b v = 1) = #(T.filter fun v ↦ innerProd d b v ≠ 1) := by
    refine Finset.card_bij (fun v _ ↦ flipCoord i₀ v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_filter] at hv ⊢
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [innerProd_flipCoord, ha, add_zero]; exact hv.1.2
      · rw [innerProd_flipCoord, hb, hv.2]; decide
    · intro v₁ _ v₂ _ heq
      have := congrArg (flipCoord i₀) heq
      simpa only [flipCoord_involutive] using this
    · intro w hw
      rw [Finset.mem_filter, Finset.mem_filter] at hw
      have hw0 : innerProd d b w = 0 := (zmod2_ne_one_iff _).mp hw.2
      refine ⟨flipCoord i₀ w, ?_, flipCoord_involutive i₀ w⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [innerProd_flipCoord, ha, add_zero]; exact hw.1.2
      · rw [innerProd_flipCoord, hb, hw0]; decide
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun v ↦ innerProd d b v = 1)
  have hTeq : #T = #(Finset.univ.filter fun v : Fin d → ZMod 2 ↦ innerProd d a v = 1) := rfl
  change #(T.filter fun v ↦ innerProd d b v = 1) =
    #(T.filter fun v ↦ ¬ innerProd d b v = 1) at hbij
  rw [← hbij, ← hS, hTeq] at hsum
  omega

private lemma four_mul_card_common_innerProd_eq_one {d : ℕ} {u x : Fin d → ZMod 2}
    (hu : u ≠ 0) (hx : x ≠ 0) (hux : u ≠ x) :
    4 * #(Finset.univ.filter fun v : Fin d → ZMod 2 ↦
        innerProd d x v = 1 ∧ innerProd d u v = 1) = 2 ^ d := by
  have hdiff : ∃ i₀ : Fin d, u i₀ ≠ x i₀ := by
    by_contra! h
    exact hux (funext h)
  obtain ⟨i₀, hi₀⟩ := hdiff
  rcases zmod2_eq_zero_or_one (u i₀) with hu0 | hu1 <;>
    rcases zmod2_eq_zero_or_one (x i₀) with hx0 | hx1
  · exact False.elim (hi₀ (hu0.trans hx0.symm))
  · have h2 := two_mul_card_filter_innerProd_and hu0 hx1
    have hcomm :
        (Finset.univ.filter fun v : Fin d → ZMod 2 ↦
            innerProd d x v = 1 ∧ innerProd d u v = 1) =
          (Finset.univ.filter fun v : Fin d → ZMod 2 ↦
            innerProd d u v = 1 ∧ innerProd d x v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hcomm]
    have hT := two_mul_card_innerProd_eq_one hu
    omega
  · have h2 := two_mul_card_filter_innerProd_and hx0 hu1
    have hT := two_mul_card_innerProd_eq_one hx
    omega
  · exact False.elim (hi₀ (hu1.trans hx1.symm))

private def innerProdGraph (d : ℕ) :
    SimpleGraph ((Fin d → ZMod 2) ⊕ (Fin d → ZMod 2)) where
  Adj u v :=
    match u, v with
    | .inl x, .inr y => innerProd d x y = 1
    | .inr y, .inl x => innerProd d x y = 1
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

private lemma innerProdGraph_le_completeBipartiteGraph (d : ℕ) :
    innerProdGraph d ≤ completeBipartiteGraph (Fin d → ZMod 2) (Fin d → ZMod 2) := by
  rintro (x | y) (x' | y') h <;> simp [innerProdGraph, completeBipartiteGraph_adj] at h ⊢

private lemma card_bipEdges_innerProdGraph {d : ℕ} (hd : 1 ≤ d) :
    #(bipEdges (innerProdGraph d)) = (2 ^ d - 1) * 2 ^ (d - 1) := by
  classical
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hsum :
      2 * #(bipEdges (innerProdGraph d)) =
        ∑ x : Fin d → ZMod 2, 2 * leftDeg (innerProdGraph d) x := by
    rw [← sum_leftDeg_eq_card_bipEdges (innerProdGraph d), Finset.mul_sum]
  have hterm :
      ∀ x : Fin d → ZMod 2,
        2 * leftDeg (innerProdGraph d) x = if x = 0 then 0 else 2 ^ d := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have hdeg0 : leftDeg (innerProdGraph d) 0 = 0 := by
        rw [leftDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_rightNeighbors_iff] at hy
        change innerProd d 0 y = 1 at hy
        rw [innerProd_zero_left] at hy
        exact zero_ne_one hy
      rw [hdeg0, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
      have heq : rightNeighbors (innerProdGraph d) x =
          Finset.univ.filter fun y : Fin d → ZMod 2 ↦ innerProd d x y = 1 := by
        ext y
        simp [mem_rightNeighbors_iff, innerProdGraph]
      rw [leftDeg_def, heq]
      exact two_mul_card_innerProd_eq_one hx
  have hsum_val :
      ∑ x : Fin d → ZMod 2, (if x = (0 : Fin d → ZMod 2) then 0 else 2 ^ d) =
        (2 ^ d - 1) * 2 ^ d := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hfilt :
        (Finset.univ.filter fun x : Fin d → ZMod 2 ↦ ¬ x = 0) =
          (Finset.univ : Finset (Fin d → ZMod 2)).erase 0 := by
      ext x; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_vec_zmod2]
  have h2 : 2 * #(bipEdges (innerProdGraph d)) = 2 * ((2 ^ d - 1) * 2 ^ (d - 1)) := by
    rw [hsum]
    simp_rw [hterm]
    rw [hsum_val, hpow]
    ring
  omega

private lemma residualLinkDensity_innerProdGraph_le_half {d : ℕ} (hd : 2 ≤ d)
    {x y : Fin d → ZMod 2} (hadj : (innerProdGraph d).Adj (.inl x) (.inr y)) :
    #(residualLeft (innerProdGraph d) x y) = 2 ^ (d - 1) - 1 ∧
      #(residualRight (innerProdGraph d) x y) = 2 ^ (d - 1) - 1 ∧
      residualLinkDensity (innerProdGraph d) x y ≤ 1 / 2 := by
  classical
  set G := innerProdGraph d
  have hxy : innerProd d x y = 1 := hadj
  have hx : x ≠ 0 := by
    intro h0; subst h0; rw [innerProd_zero_left] at hxy; exact zero_ne_one hxy
  have hy : y ≠ 0 := by
    intro h0; subst h0; rw [innerProd_comm, innerProd_zero_left] at hxy; exact zero_ne_one hxy
  have hpow1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hpow2 : 2 ^ d = 4 * 2 ^ (d - 2) := by
    conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
    ring
  have hpow12 : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
  have hdegL : leftDeg G x = 2 ^ (d - 1) := by
    have heq : rightNeighbors G x =
        Finset.univ.filter fun v : Fin d → ZMod 2 ↦ innerProd d x v = 1 := by
      ext v; simp [G, mem_rightNeighbors_iff, innerProdGraph]
    rw [leftDeg_def, heq] at *
    have h2 := two_mul_card_innerProd_eq_one hx
    omega
  have hdegR : rightDeg G y = 2 ^ (d - 1) := by
    have heq : leftNeighbors G y =
        Finset.univ.filter fun u : Fin d → ZMod 2 ↦ innerProd d y u = 1 := by
      ext u; simp [G, mem_leftNeighbors_iff, innerProdGraph, innerProd_comm]
    rw [rightDeg_def, heq]
    have h2 := two_mul_card_innerProd_eq_one hy
    omega
  have hcardL : #(residualLeft G x y) = 2 ^ (d - 1) - 1 := by
    rw [card_residualLeft_of_adj hadj, hdegR]
  have hcardR : #(residualRight G x y) = 2 ^ (d - 1) - 1 := by
    rw [card_residualRight_of_adj hadj, hdegL]
  have hrow :
      ∀ u ∈ residualLeft G x y,
        #((residualRight G x y).filter fun v ↦ G.Adj (.inl u) (.inr v)) = 2 ^ (d - 2) - 1 := by
    intro u hu
    rw [mem_residualLeft_iff] at hu
    have huy : innerProd d u y = 1 := hu.2
    have hu0 : u ≠ 0 := by
      intro h0; subst h0; rw [innerProd_zero_left] at huy; exact zero_ne_one huy
    let S := Finset.univ.filter fun v : Fin d → ZMod 2 ↦
      innerProd d x v = 1 ∧ innerProd d u v = 1
    have hS4 : 4 * #S = 2 ^ d := four_mul_card_common_innerProd_eq_one hu0 hx hu.1
    have hScard : #S = 2 ^ (d - 2) := by omega
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, huy⟩
    have hfilt : ((residualRight G x y).filter fun v ↦ G.Adj (.inl u) (.inr v)) = S.erase y := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_erase, mem_residualRight_iff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, hxv⟩, huv⟩
        exact ⟨hne, hxv, huv⟩
      · rintro ⟨hne, hxv, huv⟩
        exact ⟨⟨hne, hxv⟩, huv⟩
    rw [hfilt, Finset.card_erase_of_mem hyS, hScard]
  have hcard_edges :
      #(bipEdgesBetween G (residualLeft G x y) (residualRight G x y)) =
        (2 ^ (d - 1) - 1) * (2 ^ (d - 2) - 1) := by
    rw [card_bipEdgesBetween_eq_sum_left]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hcardL]
  have h2_edges :
      2 * #(bipEdgesBetween G (residualLeft G x y) (residualRight G x y)) ≤
        #(residualLeft G x y) * #(residualRight G x y) := by
    rw [hcard_edges, hcardL, hcardR]
    have h12 : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
    have hstep : 2 * (2 ^ (d - 2) - 1) ≤ 2 ^ (d - 1) - 1 := by omega
    calc 2 * ((2 ^ (d - 1) - 1) * (2 ^ (d - 2) - 1))
        = (2 ^ (d - 1) - 1) * (2 * (2 ^ (d - 2) - 1)) := by ring
      _ ≤ (2 ^ (d - 1) - 1) * (2 ^ (d - 1) - 1) := Nat.mul_le_mul_left _ hstep
  have hdens : residualLinkDensity G x y ≤ 1 / 2 := by
    rw [residualLinkDensity_eq]
    have hden_pos : (0 : ℝ) < (#(residualLeft G x y) : ℝ) * (#(residualRight G x y) : ℝ) := by
      rw [hcardL, hcardR]
      have hpos1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
      have hge2 : 2 ≤ 2 ^ (d - 1) := by
        have : 1 ≤ 2 ^ (d - 2) := Nat.one_le_two_pow
        omega
      have hsub : 0 < 2 ^ (d - 1) - 1 := by omega
      positivity
    rw [div_le_div_iff₀ hden_pos two_pos]
    have hcast :
        2 * (#(bipEdgesBetween G (residualLeft G x y) (residualRight G x y)) : ℝ) ≤
          (#(residualLeft G x y) : ℝ) * (#(residualRight G x y) : ℝ) := by
      exact_mod_cast h2_edges
    linarith
  exact ⟨hcardL, hcardR, hdens⟩

private lemma innerProdGraph_witness_of_le {k d : ℕ} (hk2 : 2 ≤ k) (hd : d = k + 81)
    (h81_k2 : (2 : ℝ) ^ 81 ≤ 2 * ((k : ℝ) - 2))
    (hF_lt : potentialThreshold k < (2 : ℝ) ^ 40 * (200 / 101))
    (h91_lt : 202 * (k + 20) < 2 ^ 91) (h91_d : 91 < d) :
    innerProdGraph d ≤ completeBipartiteGraph (Fin d → ZMod 2) (Fin d → ZMod 2) ∧
      2 ≤ k ∧
      uncorrectedPotential k (innerProdGraph d) ≤ 2 * ((k : ℝ) - 1) ∧
      (∀ x y : Fin d → ZMod 2, (innerProdGraph d).Adj (.inl x) (.inr y) →
        uncorrectedPotential (k - 1) (residualLink (innerProdGraph d) x y) ≤
          2 * ((k : ℝ) - 2)) ∧
      potentialThreshold k < potential k (innerProdGraph d) := by
  let V := Fin d → ZMod 2
  let G := innerProdGraph d
  have hd2 : 2 ≤ d := by omega
  have hG : G ≤ completeBipartiteGraph V V := innerProdGraph_le_completeBipartiteGraph d
  have hVcard : Fintype.card V = 2 ^ d := card_vec_zmod2 d
  have hedges : #(bipEdges G) = (2 ^ d - 1) * 2 ^ (d - 1) :=
    card_bipEdges_innerProdGraph (by omega)
  have hpow1 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hN_real : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
  have hdens_eq : bipDensity G = (1 / 2 : ℝ) * (1 - 1 / (2 : ℝ) ^ d) := by
    rw [bipDensity_def, hedges, hVcard]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hsub_cast : ((2 ^ d - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d - 1 := by
      rw [Nat.cast_sub h1, hN_real, Nat.cast_one]
    have hhalf_cast : ((2 ^ (d - 1) : ℕ) : ℝ) = (2 : ℝ) ^ d / 2 := by
      have hcast : (2 : ℝ) * ((2 ^ (d - 1) : ℕ) : ℝ) = (2 : ℝ) ^ d := by
        have hnat : ((2 * 2 ^ (d - 1) : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) := congrArg Nat.cast hpow1.symm
        push_cast at hnat ⊢
        exact hnat
      linarith
    rw [Nat.cast_mul, hsub_cast, hhalf_cast, hN_real]
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp
  have hdens_le_half : bipDensity G ≤ 1 / 2 := by
    rw [hdens_eq]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ d := by positivity
    linarith
  have hdens_nonneg : 0 ≤ bipDensity G := bipDensity_nonneg G
  have hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1) := by
    rw [uncorrectedPotential_def, hVcard, harmonicMean_self (Nat.cast_nonneg _), hN_real]
    have hpow_le : (bipDensity G) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ hdens_nonneg hdens_le_half k
    have hmul : (2 : ℝ) ^ d * (bipDensity G) ^ k ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have h2pow : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ 81 := by
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [hd, pow_add, one_div, inv_pow]
      field_simp
    linarith
  have hBres : ∀ x y : V, G.Adj (.inl x) (.inr y) →
      uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2) := by
    intro x y hadj
    obtain ⟨hcardL, hcardR, hres_dens⟩ := residualLinkDensity_innerProdGraph_le_half hd2 hadj
    rw [uncorrectedPotential_def, Fintype.card_coe, Fintype.card_coe, hcardL, hcardR,
      harmonicMean_self (Nat.cast_nonneg _)]
    have hL_le : ((2 ^ (d - 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      have h1 : 2 ^ (d - 1) - 1 ≤ 2 ^ (d - 1) := Nat.sub_le _ _
      have hcast : ((2 ^ (d - 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hpow_le : (residualLinkDensity G x y) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (residualLinkDensity_nonneg G x y) hres_dens (k - 1)
    have hmul :
        ((2 ^ (d - 1) - 1 : ℕ) : ℝ) * (residualLinkDensity G x y) ^ (k - 1) ≤
          (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (k - 1) :=
      mul_le_mul hL_le hpow_le (pow_nonneg (residualLinkDensity_nonneg G x y) _) (by positivity)
    rw [residualLinkDensity_def] at hmul
    have h2pow : (2 : ℝ) ^ (d - 1) * (1 / 2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ 81 := by
      have hsub : d - 1 = 81 + (k - 1) := by omega
      have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      rw [hsub, pow_add, one_div, inv_pow]
      field_simp
    linarith
  have hP : potentialThreshold k < potential k G := by
    have h1ρ : 1 / 2 ≤ 1 - bipDensity G := by
      rw [hdens_eq]
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d := by positivity
      linarith
    have hbern : 1 - ((k : ℝ) + 20) / (2 : ℝ) ^ d ≤ (1 - 1 / (2 : ℝ) ^ d) ^ (k + 20) := by
      have ha : (-2 : ℝ) ≤ -(1 / (2 : ℝ) ^ d) := by
        have hle1 : 1 / (2 : ℝ) ^ d ≤ 1 :=
          div_le_one_of_le₀ (by norm_cast; exact Nat.one_le_two_pow) (by positivity)
        linarith
      have h := one_add_mul_le_pow ha (k + 20)
      push_cast at h
      rw [← sub_eq_add_neg] at h
      linarith [show 1 - ((k : ℝ) + 20) / (2 : ℝ) ^ d = 1 + ((k : ℝ) + 20) * -(1 / (2 : ℝ) ^ d) by
        ring]
    have hpot_ge : (2 : ℝ) ^ 41 * (1 - ((k : ℝ) + 20) / (2 : ℝ) ^ d) ≤ potential k G := by
      rw [potential_eq, hVcard, harmonicMean_self (Nat.cast_nonneg _), hN_real]
      have hpow1_ge :
          ((1 / 2 : ℝ) * (1 - 1 / (2 : ℝ) ^ d)) ^ (k + 20) * (1 / 2 : ℝ) ^ 20 ≤
            (bipDensity G) ^ (k + 20) * (1 - bipDensity G) ^ 20 := by
        refine mul_le_mul ?_ (pow_le_pow_left₀ (by norm_num) h1ρ 20) (by positivity) (by positivity)
        rw [hdens_eq]
      have hmul := mul_le_mul_of_nonneg_left hpow1_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
      have hlhs_eq :
          (2 : ℝ) ^ d * (((1 / 2 : ℝ) * (1 - 1 / (2 : ℝ) ^ d)) ^ (k + 20) * (1 / 2 : ℝ) ^ 20) =
            (2 : ℝ) ^ 41 * (1 - 1 / (2 : ℝ) ^ d) ^ (k + 20) := by
        have hd_eq : d = 41 + (k + 20) + 20 := by omega
        rw [hd_eq, pow_add, pow_add, mul_pow, one_div, inv_pow, inv_pow]
        have hne1 : (2 : ℝ) ^ (k + 20) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ 20 ≠ 0 := by positivity
        field_simp
      rw [hlhs_eq] at hmul
      have hmul_bern := mul_le_mul_of_nonneg_left hbern (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 41)
      linarith
    have hgap_nat : 202 * (k + 20) < 2 ^ d :=
      h91_lt.trans (Nat.pow_lt_pow_right (by norm_num) h91_d)
    have hgap_real : 202 * ((k : ℝ) + 20) < (2 : ℝ) ^ d := by exact_mod_cast hgap_nat
    have hdiv_lt : ((k : ℝ) + 20) / (2 : ℝ) ^ d < 1 / 202 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlower :
        (2 : ℝ) ^ 40 * (200 / 101) < (2 : ℝ) ^ 41 * (1 - ((k : ℝ) + 20) / (2 : ℝ) ^ d) := by
      have h241 : (2 : ℝ) ^ 41 = (2 : ℝ) ^ 40 * 2 := by ring
      rw [h241, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      linarith
    exact hF_lt.trans (hlower.trans_le hpot_ge)
  exact ⟨hG, hk2, hB, hBres, hP⟩

/-- Explicit intended-domain joint non-vacuity witness for the one-step density theorem:
for `k = 2 ^ 82`, the inner-product graph on `Fin (2 ^ 82 + 81) → ZMod 2` simultaneously satisfies
`2 ≤ k`, `uncorrectedPotential k G ≤ 2 * (k - 1)`,
`uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * (k - 2)` for every bipartite edge, and
`potentialThreshold k < potential k G`. -/
theorem exists_one_step_witness :
    ∃ (k : ℕ) (V : Type) (_ : Fintype V) (G : SimpleGraph (V ⊕ V)),
      k = 2 ^ 82 ∧
        G ≤ completeBipartiteGraph V V ∧
        2 ≤ k ∧
        uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1) ∧
        (∀ (x y : V), G.Adj (.inl x) (.inr y) →
          uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2)) ∧
        potentialThreshold k < potential k G := by
  have hk2 : 2 ≤ (2 ^ 82 : ℕ) := by norm_num
  have h81_k2 : (2 : ℝ) ^ 81 ≤ 2 * (((2 ^ 82 : ℕ) : ℝ) - 2) := by norm_num
  have hF_lt : potentialThreshold (2 ^ 82) < (2 : ℝ) ^ 40 * (200 / 101) := by
    have hsum_le : ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ 82), (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 97 / 144 :=
      sum_inv_sq_Icc_le (2 ^ 82)
    have hlog_cmp : (97 : ℝ) / 144 + 1 / 100 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hexp_mul : Real.exp (97 / 144) * Real.exp (1 / 100) < 2 := by
      rw [← Real.exp_add]
      calc Real.exp (97 / 144 + 1 / 100) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlog_cmp
        _ = 2 := Real.exp_log two_pos
    have hexp_ge : (101 : ℝ) / 100 ≤ Real.exp (1 / 100) := by
      linarith [Real.add_one_le_exp ((1 : ℝ) / 100)]
    have hexp_pos : 0 < Real.exp (97 / 144) := Real.exp_pos _
    have hexp_bound : Real.exp (97 / 144) < 200 / 101 := by
      have hmul : Real.exp (97 / 144) * (101 / 100) ≤ Real.exp (97 / 144) * Real.exp (1 / 100) :=
        mul_le_mul_of_nonneg_left hexp_ge hexp_pos.le
      linarith
    rw [potentialThreshold_def, potentialBase_def]
    have hle : Real.exp (∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ 82), (1 : ℝ) / ((j : ℝ) ^ 2)) ≤
        Real.exp (97 / 144) :=
      Real.exp_le_exp.mpr hsum_le
    exact mul_lt_mul_of_pos_left (hle.trans_lt hexp_bound) (by positivity)
  have h91_lt : 202 * (2 ^ 82 + 20) < 2 ^ 91 := by norm_num
  have h91_d : 91 < 2 ^ 82 + 81 := by norm_num
  exact ⟨2 ^ 82, Fin (2 ^ 82 + 81) → ZMod 2, inferInstance, innerProdGraph (2 ^ 82 + 81), rfl,
    innerProdGraph_witness_of_le hk2 rfl h81_k2 hF_lt h91_lt h91_d⟩

end NonVacuityWitnesses

end Papers.arxiv_2609_32937
