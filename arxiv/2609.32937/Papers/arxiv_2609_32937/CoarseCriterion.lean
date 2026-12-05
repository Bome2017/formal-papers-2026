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

public import Papers.arxiv_2609_32937.FullLinkInequality
public import Papers.arxiv_2609_32937.Deletion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Preliminary Density Criterion and Coarse Expectation Recurrence

This module formalizes under standard Lean axioms the warm-up coarse expectation recurrence and
the preliminary density criterion for balanced bicliques `K_{k, k}` in bipartite graphs
`J : SimpleGraph (L ⊕ R)`.

## Main declarations

- `Papers.arxiv_2609_32937.uncorrectedPotential_le_edgeExpectation_fullLink`: the Jensen /
  log-concavity bound `B_{m + 1}(J) ≤ E_edge [H(u, v) * q ^ m]` for `0 < bipDensity J`.
- `Papers.arxiv_2609_32937.uncorrectedPotential_sub_two_le_edgeExpectation_residualLink`:
  the coarse one-step expectation recurrence `B_k(J) - 2 ≤ E_edge [B_{k - 1}(J'_{xy})]` for
  `2 ≤ k` and `0 < bipDensity J`.
- `Papers.arxiv_2609_32937.exists_adj_uncorrectedPotential_residualLink_gt`: existence of an edge
  whose residual link preserves the inductive threshold `2 * ((k - 1) - 1) < B_{k - 1}(J'_{xy})`.
- `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_uncorrectedPotential_gt`:
  the preliminary density criterion `2 * (k - 1) < B_k(J) → K_{k, k} ⊑ J` for every `k ≥ 1` and
  every `J : SimpleGraph (L ⊕ R)`.
- `Papers.arxiv_2609_32937.uncorrectedPotential_eq_of_card_eq_of_bipDensity_eq_half`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_half_le_bipDensity`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_bipDensity_eq_half`:
  balanced density-`1/2` warm-up consequences.

## Source correspondence

All declarations correspond to `bipartite_ramsey.tex`:

- Section 2: coarse expectation
  recurrence and balanced density-`1/2` warm-up threshold.
- Section 4: full-link uncorrected expectation bound,
  edge-expectation recurrence, and preliminary density criterion.

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2609_32937

/-! ### 1. Positivity Helpers -/

private lemma bipDensity_pos_of_uncorrectedPotential_pos {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} (hk : 1 ≤ k) {J : SimpleGraph (L ⊕ R)} (hB : 0 < uncorrectedPotential k J) :
    0 < bipDensity J := by
  rw [bipDensity_pos_iff]
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [uncorrectedPotential_eq_zero_of_bipEdges_empty hk hne] at hB
  exact lt_irrefl 0 hB

/-! ### 2. Full-Link Expectation Bound and Coarse One-Step Recurrence -/

/-- Full-link uncorrected expectation bound: when `0 < bipDensity J`, the uncorrected potential
`uncorrectedPotential (m + 1) J` is at most the uniform edge expectation of
`harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ m`. -/
theorem uncorrectedPotential_le_edgeExpectation_fullLink
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    (hJ : 0 < bipDensity J) (m : ℕ) :
    uncorrectedPotential (m + 1) J ≤
      edgeExpectation J
        (fun x y ↦ harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ m) := by
  have hne : (bipEdges J).Nonempty := (bipDensity_pos_iff J).mp hJ
  have ⟨⟨x₀, y₀⟩, _⟩ := hne
  have hm_pos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩)
  have hn_pos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y₀⟩)
  have hH_pos : 0 < harmonicMean (Fintype.card L) (Fintype.card R) :=
    harmonicMean_pos_iff.mpr ⟨hm_pos, hn_pos⟩
  have hB_pos : 0 < uncorrectedPotential (m + 1) J := by
    rw [uncorrectedPotential_def]
    exact mul_pos hH_pos (pow_pos hJ (m + 1))
  let f : L × R → ℝ := fun p ↦
    harmonicMean (rightDeg J p.2) (leftDeg J p.1) * (fullLinkDensity J p.1 p.2) ^ m
  have hf_pos : ∀ p ∈ bipEdges J, 0 < f p := by
    intro p hp
    have hadj : J.Adj (.inl p.1) (.inr p.2) := (mem_bipEdges_iff J p).mp hp
    have hHp : 0 < harmonicMean (rightDeg J p.2) (leftDeg J p.1) :=
      harmonicMean_pos_iff.mpr
        ⟨Nat.cast_pos.mpr (rightDeg_pos_of_adj hadj),
          Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj)⟩
    exact mul_pos hHp (pow_pos (fullLinkDensity_pos_of_adj hadj) m)
  have havg :
      edgeExpectation J
          (fun x y ↦ Real.log (harmonicMean (rightDeg J y) (leftDeg J x) *
            (fullLinkDensity J x y) ^ m)) ≤
        Real.log
          (edgeExpectation J
            (fun x y ↦ harmonicMean (rightDeg J y) (leftDeg J x) *
              (fullLinkDensity J x y) ^ m)) :=
    avg_log_le_log_avg hne hf_pos
  have hlog :
      Real.log (uncorrectedPotential (m + 1) J) ≤
        edgeExpectation J
          (fun x y ↦ Real.log (harmonicMean (rightDeg J y) (leftDeg J x) *
            (fullLinkDensity J x y) ^ m)) := by
    rw [uncorrectedPotential_def]
    exact log_harmonicMean_mul_bipDensity_pow_le_edgeExpectation hJ m
  have hE_pos :
      0 < edgeExpectation J
        (fun x y ↦ harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ m) := by
    rw [edgeExpectation_def]
    exact div_pos (Finset.sum_pos hf_pos hne) (Nat.cast_pos.mpr hne.card_pos)
  exact (Real.log_le_log_iff hB_pos hE_pos).mp (hlog.trans havg)

/-- Predecessor form of `uncorrectedPotential_le_edgeExpectation_fullLink` for `1 ≤ k`. -/
theorem uncorrectedPotential_le_edgeExpectation_fullLink_sub_one
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    {k : ℕ} (hk : 1 ≤ k) (hJ : 0 < bipDensity J) :
    uncorrectedPotential k J ≤
      edgeExpectation J
        (fun x y ↦ harmonicMean (rightDeg J y) (leftDeg J x) *
          (fullLinkDensity J x y) ^ (k - 1)) := by
  have h := uncorrectedPotential_le_edgeExpectation_fullLink hJ (k - 1)
  rwa [Nat.sub_add_cancel hk] at h

/-- Coarse one-step expectation recurrence: for `2 ≤ k` and `0 < bipDensity J`, the average
uncorrected potential of the residual links `residualLink J x y` over all bipartite edges of `J`
is at least `uncorrectedPotential k J - 2`. -/
theorem uncorrectedPotential_sub_two_le_edgeExpectation_residualLink
    {L R : Type*} [Fintype L] [Fintype R] {J : SimpleGraph (L ⊕ R)}
    {k : ℕ} (hk : 2 ≤ k) (hJ : 0 < bipDensity J) :
    uncorrectedPotential k J - 2 ≤
      edgeExpectation J (fun x y ↦ uncorrectedPotential (k - 1) (residualLink J x y)) := by
  have hne : (bipEdges J).Nonempty := (bipDensity_pos_iff J).mp hJ
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ k - 1 := by omega
  have hfull := uncorrectedPotential_le_edgeExpectation_fullLink_sub_one hk1 hJ
  have hpoint :
      ∀ p ∈ bipEdges J,
        harmonicMean (rightDeg J p.2) (leftDeg J p.1) * (fullLinkDensity J p.1 p.2) ^ (k - 1) ≤
          uncorrectedPotential (k - 1) (residualLink J p.1 p.2) + 2 := by
    intro p hp
    have hdel := harmonicMean_mul_fullLinkDensity_pow_le ((mem_bipEdges_iff J p).mp hp) hm1
    exact hdel.trans (add_le_add_right (min_le_left _ _) _)
  have hmono := edgeExpectation_mono
    (W₁ := fun x y ↦ harmonicMean (rightDeg J y) (leftDeg J x) * (fullLinkDensity J x y) ^ (k - 1))
    (W₂ := fun x y ↦ uncorrectedPotential (k - 1) (residualLink J x y) + 2)
    hpoint
  rw [edgeExpectation_add, edgeExpectation_const hne] at hmono
  linarith

/-! ### 3. Preliminary Density Criterion and Density-1/2 Warm-Up -/

/-- When `2 ≤ k` and `2 * ((k : ℝ) - 1) < uncorrectedPotential k J`, there exists a cross-edge
`J.Adj (.inl x) (.inr y)` whose residual link satisfies
`2 * (((k - 1 : ℕ) : ℝ) - 1) < uncorrectedPotential (k - 1) (residualLink J x y)`. -/
theorem exists_adj_uncorrectedPotential_residualLink_gt
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)} (hB : 2 * ((k : ℝ) - 1) < uncorrectedPotential k J) :
    ∃ (x : L) (y : R), J.Adj (.inl x) (.inr y) ∧
      2 * (((k - 1 : ℕ) : ℝ) - 1) < uncorrectedPotential (k - 1) (residualLink J x y) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_pos : 0 < uncorrectedPotential k J := by linarith
  have hρ : 0 < bipDensity J := bipDensity_pos_of_uncorrectedPotential_pos (by omega) hB_pos
  have hne : (bipEdges J).Nonempty := (bipDensity_pos_iff J).mp hρ
  have hexp := uncorrectedPotential_sub_two_le_edgeExpectation_residualLink hk hρ
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlt :
      2 * (((k - 1 : ℕ) : ℝ) - 1) <
        edgeExpectation J (fun x y ↦ uncorrectedPotential (k - 1) (residualLink J x y)) := by
    rw [hcast]
    linarith
  obtain ⟨⟨x, y⟩, hmem, hgt⟩ := exists_mem_bipEdges_gt_of_lt_edgeExpectation hne hlt
  exact ⟨x, y, (mk_mem_bipEdges_iff J x y).mp hmem, hgt⟩

/-- Preliminary density criterion: for every `k ≥ 1` and every graph `J : SimpleGraph (L ⊕ R)`
(and in particular every bipartite subgraph `J ≤ completeBipartiteGraph L R`),
if `2 * ((k : ℝ) - 1) < uncorrectedPotential k J`, then
`completeBipartiteGraph (Fin k) (Fin k) ⊑ J`.

The statement requires no `J ≤ completeBipartiteGraph L R` assumption because
`uncorrectedPotential` depends only on the cross-edges between `L` and `R`, while the inductive
construction embeds the biclique parts directly into `L` and `R`. -/
theorem isContained_completeBipartiteGraph_of_uncorrectedPotential_gt
    {k : ℕ} (hk : 1 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {J : SimpleGraph (L ⊕ R)}
    (hB : 2 * ((k : ℝ) - 1) < uncorrectedPotential k J) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ J := by
  induction k generalizing L R with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hB_pos : 0 < uncorrectedPotential 1 J := by
        simpa using hB
      have hρ : 0 < bipDensity J := bipDensity_pos_of_uncorrectedPotential_pos hk hB_pos
      obtain ⟨⟨x, y⟩, hmem⟩ := (bipDensity_pos_iff J).mp hρ
      exact isContained_completeBipartiteGraph_one_one_of_adj ((mk_mem_bipEdges_iff J x y).mp hmem)
    | succ m =>
      obtain ⟨x, y, hadj, hres⟩ :=
        exists_adj_uncorrectedPotential_residualLink_gt (by omega : 2 ≤ m + 2) hB
      exact isContained_completeBipartiteGraph_succ_of_residualLink hadj
        (ih (by omega : 1 ≤ m + 1) hres)

/-- Exact evaluation of `uncorrectedPotential k J` on balanced classes `|L| = |R| = N` at
bipartite edge density `bipDensity J = 1 / 2`. -/
theorem uncorrectedPotential_eq_of_card_eq_of_bipDensity_eq_half
    {L R : Type*} [Fintype L] [Fintype R] {N k : ℕ}
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {J : SimpleGraph (L ⊕ R)} (hρ : bipDensity J = 1 / 2) :
    uncorrectedPotential k J = (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [uncorrectedPotential_def, hL, hR, harmonicMean_self (Nat.cast_nonneg N), hρ,
    one_div, inv_pow, ← zpow_natCast, ← zpow_neg]

/-- Balanced density-`≥ 1/2` specialization of the preliminary density criterion: when
`|L| = |R| = N`, `1 / 2 ≤ bipDensity J`, and `2 * ((k : ℝ) - 1) < (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ))`,
`J` contains `K_{k, k}`. -/
theorem isContained_completeBipartiteGraph_of_half_le_bipDensity
    {k N : ℕ} (hk : 1 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {J : SimpleGraph (L ⊕ R)} (hρ : 1 / 2 ≤ bipDensity J)
    (hN : 2 * ((k : ℝ) - 1) < (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ J := by
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ (bipDensity J) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by norm_num) hρ k
  have hpot : (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≤ uncorrectedPotential k J := by
    rw [uncorrectedPotential_def, hL, hR, harmonicMean_self (Nat.cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)
  exact isContained_completeBipartiteGraph_of_uncorrectedPotential_gt hk (hN.trans_le hpot)

/-- Balanced density-`1/2` warm-up consequence of the preliminary density criterion: when
`|L| = |R| = N`, `bipDensity J = 1 / 2`, and `2 * ((k : ℝ) - 1) < (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ))`,
`J` contains `K_{k, k}`. -/
theorem isContained_completeBipartiteGraph_of_bipDensity_eq_half
    {k N : ℕ} (hk : 1 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {J : SimpleGraph (L ⊕ R)} (hρ : bipDensity J = 1 / 2)
    (hN : 2 * ((k : ℝ) - 1) < (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ J :=
  isContained_completeBipartiteGraph_of_half_le_bipDensity hk hL hR hρ.ge hN

/-- Natural-number threshold form of `isContained_completeBipartiteGraph_of_half_le_bipDensity`:
when `|L| = |R| = N`, `1 / 2 ≤ bipDensity J`, and `2 * (k - 1) * 2 ^ k < N`, `J` contains
`K_{k, k}`. -/
theorem isContained_completeBipartiteGraph_of_half_le_bipDensity_nat
    {k N : ℕ} (hk : 1 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {J : SimpleGraph (L ⊕ R)} (hρ : 1 / 2 ≤ bipDensity J)
    (hN : 2 * (k - 1) * 2 ^ k < N) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ J := by
  have hN_real : 2 * ((k : ℝ) - 1) * (2 : ℝ) ^ k < (N : ℝ) := by
    have hcast : (2 * ((k - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ k < (N : ℝ) := by
      exact_mod_cast hN
    rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hN_zpow : 2 * ((k : ℝ) - 1) < (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ hpow_pos]
    exact hN_real
  exact isContained_completeBipartiteGraph_of_half_le_bipDensity hk hL hR hρ hN_zpow

end Papers.arxiv_2609_32937
