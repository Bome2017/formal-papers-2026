module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiongxin Yang, "$0/1$-Polytopes with
   Exponentially Small Edge Expansion", arXiv:2608.01870, https://arxiv.org/abs/2608.01870.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01870.CutBoundaryExact

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponentially Small Edge Expansion of `P_n`

This module formalizes the diagonal profile bound and edge-expansion theorem
(, , lines 766–813) of Section 4 of
Xiongxin Yang, *$0/1$-Polytopes with Exponentially Small Edge Expansion* (`arXiv:2608.01870`),
under standard Lean axioms:

1. **Diagonal profile sum bound**: `sum_profileCountA_diag_le` proving
   `\sum_{r=0}^n A_{r, r} \le 12^n \beta^n` where `\beta = (1 + \sqrt{6})^2 / 12 < 1`.
2. **Explicit edge-expansion bound**: `theorem_expansion_bound`
   proving `h(G(P_n)) \le 4n \beta^n / (1 - \beta^n)` for every `n \ge 1`.
3. **Asymptotic exponential decay**: `theorem_expansion` proving
   `h(G(P_n)) < 1` for all sufficiently large `n`, and `h(G(P_n)) \le \exp(-c \dim(P_n))` with
   `c = -\log \beta / 10 > 0`.

## Main declarations

- `Papers.arxiv_2608_01870.sum_profileCountA_diag_le`,
  `Papers.arxiv_2608_01870.theorem_expansion_bound`,
  `Papers.arxiv_2608_01870.theorem_expansion`.

## Source correspondence

In `main.tex` (`arXiv:2608.01870`):
- Section 4,  &  (lines 769–813):
  `sum_profileCountA_diag_le`, `theorem_expansion_bound`, `theorem_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Function
open scoped BigOperators

namespace Papers.arxiv_2608_01870

section ExpansionTheorem

/-- Diagonal profile sum bound `\sum_{r=0}^n A_{r, r} \le 12^n \beta^n`. -/
theorem sum_profileCountA_diag_le (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (profileCountA n r r : ℝ)) ≤
      (12 : ℝ) ^ n * expansionBaseBeta ^ n := by
  let f : ℕ → ℝ := fun r ↦ (n.choose r : ℝ) * (Real.sqrt 6) ^ r
  have hf_sq : ∀ r : ℕ, (profileCountA n r r : ℝ) = f r ^ 2 := fun r ↦ by
    rw [profileCountA_diag n r]
    push_cast
    dsimp [f]
    rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hsum_sq : ∑ r ∈ Finset.range (n + 1), f r ^ 2 ≤ (∑ r ∈ Finset.range (n + 1), f r) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hdiag_eq :
        ∑ r ∈ Finset.range (n + 1), f r ^ 2 =
          ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            if r = s then f r * f s else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.sum_ite_eq (Finset.range (n + 1)) r (fun s ↦ f r * f s)]
      simp [hr, sq]
    rw [hdiag_eq]
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (by positivity)
  have hbinom : ∑ r ∈ Finset.range (n + 1), f r = (1 + Real.sqrt 6) ^ n := by
    have h := add_pow (Real.sqrt 6) 1 n
    simp only [one_pow, mul_one] at h
    calc ∑ r ∈ Finset.range (n + 1), f r
        = ∑ r ∈ Finset.range (n + 1), (Real.sqrt 6) ^ r * (n.choose r : ℝ) :=
          Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      _ = (Real.sqrt 6 + 1) ^ n := h.symm
      _ = (1 + Real.sqrt 6) ^ n := by ring
  calc ∑ r ∈ Finset.range (n + 1), (profileCountA n r r : ℝ)
      = ∑ r ∈ Finset.range (n + 1), f r ^ 2 := Finset.sum_congr rfl fun r _ ↦ hf_sq r
    _ ≤ (∑ r ∈ Finset.range (n + 1), f r) ^ 2 := hsum_sq
    _ = ((1 + Real.sqrt 6) ^ n) ^ 2 := by rw [hbinom]
    _ = (12 * expansionBaseBeta) ^ n := by
        rw [← hellingerAffinityRho_sq, hellingerAffinityRho_eq, div_pow, Real.sq_sqrt (by norm_num),
          ← pow_mul, mul_comm n 2, pow_mul]
        congr 1
        ring
    _ = (12 : ℝ) ^ n * expansionBaseBeta ^ n := mul_pow _ _ _

/-- **Theorem (`thm:expansion`, explicit bound )**: for every `n \ge 1`,
`h(G(P_n)) \le 4n \beta^n / (1 - \beta^n)`. -/
theorem theorem_expansion_bound {n : ℕ} (hn : 1 ≤ n) [Fintype (vertexSet (polytopeP n))] :
    (polytopeGraph (polytopeP n)).edgeIsoperimetric ≤
      4 * (n : ℝ) * expansionBaseBeta ^ n / (1 - expansionBaseBeta ^ n) := by
  classical
  let G := polytopeGraph (polytopeP n)
  obtain ⟨hS_pos, hS_eq, hS_lt, hV_card⟩ := lemma_cut_size hn
  have hS_half : 2 * (cutSetS n).card ≤ Fintype.card (vertexSet (polytopeP n)) := by omega
  have hbdry := lemma_cut_boundary hn
  have hdiag_le := sum_profileCountA_diag_le n
  have hbeta_pos := expansionBaseBeta_pos
  have hbeta_lt := expansionBaseBeta_lt_one
  have hbeta_pow_lt : expansionBaseBeta ^ n < 1 := pow_lt_one₀ hbeta_pos.le hbeta_lt (by omega)
  have h12_pos : (0 : ℝ) < (12 : ℝ) ^ n := by positivity
  have hden_pos : (0 : ℝ) < (12 : ℝ) ^ n * (1 - expansionBaseBeta ^ n) := by
    have : 0 < 1 - expansionBaseBeta ^ n := by linarith
    positivity
  have hS_ge_real :
      (12 : ℝ) ^ n * (1 - expansionBaseBeta ^ n) ≤ ((cutSetS n).card : ℝ) := by
    have hsum_le_12 : ∑ r ∈ Finset.range (n + 1), profileCountA n r r ≤ 12 ^ n := by omega
    have hcast : ((cutSetS n).card : ℝ) =
        (12 : ℝ) ^ n - ∑ r ∈ Finset.range (n + 1), (profileCountA n r r : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hS_eq
      rw [Nat.cast_sub hsum_le_12] at h
      push_cast at h
      exact h
    linarith
  have hnum_le_real :
      ((G.edgeBoundaryFinset (cutSetS n)).card : ℝ) ≤
        4 * (n : ℝ) * (12 : ℝ) ^ n * expansionBaseBeta ^ n := by
    have hcast : ((G.edgeBoundaryFinset (cutSetS n)).card : ℝ) ≤
        4 * (n : ℝ) * ∑ r ∈ Finset.range (n + 1), (profileCountA n r r : ℝ) := by
      exact_mod_cast hbdry
    have hn_nonneg : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    nlinarith
  calc G.edgeIsoperimetric
      ≤ ((G.edgeBoundaryFinset (cutSetS n)).card : ℝ) / ((cutSetS n).card : ℝ) :=
        edgeIsoperimetric_le_div_card_edgeBoundary G hS_pos hS_half
    _ ≤ (4 * (n : ℝ) * (12 : ℝ) ^ n * expansionBaseBeta ^ n) /
          ((12 : ℝ) ^ n * (1 - expansionBaseBeta ^ n)) :=
        div_le_div₀ (by positivity) hnum_le_real hden_pos hS_ge_real
    _ = 4 * (n : ℝ) * expansionBaseBeta ^ n / (1 - expansionBaseBeta ^ n) := by
        have h12_ne : (12 : ℝ) ^ n ≠ 0 := h12_pos.ne'
        field_simp [h12_ne]

private lemma exists_nat_mul_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (C ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n : ℝ) * r ^ n ≤ ε := by
  let δ : ℝ := 1 / r - 1
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [sub_pos, one_lt_div hr0]
    exact hr1
  have hr_inv : r = (1 + δ)⁻¹ := by
    dsimp [δ]
    field_simp [hr0.ne']
    ring
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * |C| / (ε * δ ^ 2) + 2)
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnN : N₀ ≤ n := le_of_max_le_left hn
  have hbinom : ((n.choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ n := by
    have hpow := add_pow δ 1 n
    simp only [one_pow, mul_one] at hpow
    rw [add_comm 1 δ, hpow]
    have hmem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun k ↦ δ ^ k * (n.choose k : ℝ))
      (fun k _ ↦ by positivity) hmem
    linarith [mul_comm (δ ^ 2) (n.choose 2 : ℝ)]
  have hchoose2 : (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * ((n.choose 2 : ℕ) : ℝ) := by
    have hnat : n * (n - 1) = 2 * n.choose 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd).symm
    have hcast : ((n * (n - 1) : ℕ) : ℝ) = ((2 * n.choose 2 : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    exact hcast.le
  have hpow_ge : (n : ℝ) * ((n : ℝ) - 1) * δ ^ 2 ≤ 2 * (1 + δ) ^ n := by
    nlinarith [sq_nonneg δ]
  have h1d_pos : (0 : ℝ) < (1 + δ) ^ n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hrn_le : (n : ℝ) * r ^ n ≤ 2 / (((n : ℝ) - 1) * δ ^ 2) := by
    rw [hr_inv, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h1d_pos (by positivity)]
    nlinarith
  have hC_le : C ≤ |C| := le_abs_self C
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrn_nonneg : (0 : ℝ) ≤ r ^ n := by positivity
  have hbound : |C| * (2 / (((n : ℝ) - 1) * δ ^ 2)) ≤ ε := by
    have hN_real : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have hden_gt : 2 * |C| < ε * (((n : ℝ) - 1) * δ ^ 2) := by
      have h1 : 2 * |C| / (ε * δ ^ 2) < (n : ℝ) - 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  calc C * (n : ℝ) * r ^ n
      ≤ |C| * (n : ℝ) * r ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hn_nonneg) hrn_nonneg
    _ = |C| * ((n : ℝ) * r ^ n) := by ring
    _ ≤ |C| * (2 / (((n : ℝ) - 1) * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hrn_le (abs_nonneg C)
    _ ≤ ε := hbound

/-- **Theorem (`thm:expansion`)**: for `P_n \subseteq \mathbb{R}^{4n+1}`,
1. `h(G(P_n)) \le 4n \beta^n / (1 - \beta^n)` for every `n \ge 1`,
2. `h(G(P_n)) < 1` for all sufficiently large `n`, and
3. `h(G(P_n)) \le \exp(-c \dim(P_n))` for `c = -\log \beta / 10 > 0` and all sufficiently large `n`.
-/
theorem theorem_expansion :
    (∀ {n : ℕ}, 1 ≤ n →
      ∀ [Fintype (vertexSet (polytopeP n))],
        (polytopeGraph (polytopeP n)).edgeIsoperimetric ≤
          4 * (n : ℝ) * expansionBaseBeta ^ n / (1 - expansionBaseBeta ^ n)) ∧
    (∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      ∀ [Fintype (vertexSet (polytopeP n))],
        (polytopeGraph (polytopeP n)).edgeIsoperimetric < 1) ∧
    (∃ c > 0, ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      ∀ [Fintype (vertexSet (polytopeP n))],
        (polytopeGraph (polytopeP n)).edgeIsoperimetric ≤
          Real.exp (-c * (Convex.affineDim (polytopeP n) : ℝ))) := by
  have hbeta_pos := expansionBaseBeta_pos
  have hbeta_lt := expansionBaseBeta_lt_one
  refine ⟨fun hn _ ↦ theorem_expansion_bound hn, ?_, ?_⟩
  · obtain ⟨N₁, hN₁⟩ := exists_nat_mul_pow_le hbeta_pos hbeta_lt 5 (1 / 2) (by norm_num)
    refine ⟨max N₁ 1, fun {n} hn _ ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnN : N₁ ≤ n := le_of_max_le_left hn
    have h5 : (4 * (n : ℝ) + 1) * expansionBaseBeta ^ n ≤ 1 / 2 := by
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_nonneg : (0 : ℝ) ≤ expansionBaseBeta ^ n := by positivity
      calc (4 * (n : ℝ) + 1) * expansionBaseBeta ^ n
          ≤ 5 * (n : ℝ) * expansionBaseBeta ^ n := by nlinarith
        _ ≤ 1 / 2 := hN₁ n hnN
    have hbeta_pow_le : expansionBaseBeta ^ n ≤ 1 / 2 := by
      have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_nonneg : (0 : ℝ) ≤ expansionBaseBeta ^ n := by positivity
      nlinarith
    have hden_pos : (0 : ℝ) < 1 - expansionBaseBeta ^ n := by linarith
    calc (polytopeGraph (polytopeP n)).edgeIsoperimetric
        ≤ 4 * (n : ℝ) * expansionBaseBeta ^ n / (1 - expansionBaseBeta ^ n) :=
          theorem_expansion_bound hn1
      _ < 1 := by
          rw [div_lt_one hden_pos]
          linarith
  · let lam : ℝ := -Real.log expansionBaseBeta
    have hlam_pos : 0 < lam := by
      dsimp [lam]
      rw [neg_pos]
      exact Real.log_neg hbeta_pos hbeta_lt
    let c : ℝ := lam / 10
    have hc_pos : 0 < c := by positivity
    let r : ℝ := Real.exp (-(lam / 2))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    obtain ⟨N₁, hN₁⟩ := exists_nat_mul_pow_le hbeta_pos hbeta_lt 1 (1 / 2) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := exists_nat_mul_pow_le hr_pos hr_lt 8 1 (by norm_num)
    refine ⟨c, hc_pos, max (max N₁ N₂) 1, fun {n} hn _ ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnN₁ : N₁ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
    have hnN₂ : N₂ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hbeta_pow_le : expansionBaseBeta ^ n ≤ 1 / 2 := by
      have h1 := hN₁ n hnN₁
      have hpow_nonneg : (0 : ℝ) ≤ expansionBaseBeta ^ n := by positivity
      nlinarith
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - expansionBaseBeta ^ n := by linarith
    have hbeta_exp : expansionBaseBeta ^ n = Real.exp (-lam * (n : ℝ)) := by
      have hbase : expansionBaseBeta = Real.exp (-lam) := by
        dsimp [lam]
        rw [neg_neg, Real.exp_log hbeta_pos]
      rw [hbase, ← Real.exp_nat_mul]
      ring_nf
    have h8n_le : 8 * (n : ℝ) * Real.exp (-(lam / 2) * (n : ℝ)) ≤ 1 := by
      have h2 := hN₂ n hnN₂
      dsimp [r] at h2
      rw [← Real.exp_nat_mul] at h2
      simpa [mul_comm (n : ℝ) (-(lam / 2))] using h2
    have hdim_le : c * (Convex.affineDim (polytopeP n) : ℝ) ≤ (lam / 2) * (n : ℝ) := by
      rw [lemma_dimension n]
      push_cast
      dsimp [c]
      nlinarith
    calc (polytopeGraph (polytopeP n)).edgeIsoperimetric
        ≤ 4 * (n : ℝ) * expansionBaseBeta ^ n / (1 - expansionBaseBeta ^ n) :=
          theorem_expansion_bound hn1
      _ ≤ 4 * (n : ℝ) * expansionBaseBeta ^ n / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = 8 * (n : ℝ) * Real.exp (-lam * (n : ℝ)) := by
          rw [hbeta_exp]
          ring
      _ = (8 * (n : ℝ) * Real.exp (-(lam / 2) * (n : ℝ))) * Real.exp (-(lam / 2) * (n : ℝ)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ 1 * Real.exp (-(lam / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h8n_le (Real.exp_nonneg _)
      _ = Real.exp (-(lam / 2) * (n : ℝ)) := one_mul _
      _ ≤ Real.exp (-c * (Convex.affineDim (polytopeP n) : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)

end ExpansionTheorem

end Papers.arxiv_2608_01870
