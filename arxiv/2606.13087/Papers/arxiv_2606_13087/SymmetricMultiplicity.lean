module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13087.SymmetricOuterRoots
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Scalar Discounted LQ Games: Equilibrium Multiplicity and Parity Dichotomy

This module completes the non-symmetric feedback Nash equilibrium (FNE) multiplicity theory for
symmetric scalar discounted $N$-player linear-quadratic games under standard Lean axioms,
re-exporting `SymmetricPhiAnalysis`, `SymmetricRootTrichotomy`, and `SymmetricOuterRoots`:

1. **Multiplicity upper bound and exact cardinality**: `nonSymm_isFNE_card_le`,
   `nonSymm_isStableFNE_card_le`, `nonSymm_isFNE_card_eq`, and `nonSymm_isStableFNE_card_eq`.
2. **Maximal multiplicity and parity dichotomy**: `nonSymm_isFNE_card_eq_max_of_strict`,
   `nonSymm_isStableFNE_card_eq_max_of_strict`, `isStableFNE_card_eq_max_of_strict`,
   `nonSymm_isFNE_card_eq_max_iff_of_even`, `nonSymm_isStableFNE_card_eq_max_iff_of_even`,
   and `odd_N_sufficient_not_necessary_witness`.
3. **Sharp boundary analysis and source erratum counterexample**:
   `nonSymm_isFNE_card_at_boundary`, `nonSymm_isFNE_card_lt_max_at_boundary`,
   `odd_N_boundary_half_multiplicity`, and `eq_N_even_boundary_counterexample`.

## Main declarations

- `nonSymm_isFNE_card_le`, `nonSymm_isStableFNE_card_le`, `nonSymm_isFNE_card_eq`,
  `nonSymm_isStableFNE_card_eq`: general upper bound by $M$ (`paperMultiplicityFormula`) and
  exact equality away from tangent critical values and the
  $|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$ boundary.
- `nonSymm_isFNE_card_eq_max_of_strict`, `nonSymm_isStableFNE_card_eq_max_of_strict`,
  `isStableFNE_card_eq_max_of_strict`: maximal multiplicity $2^N - 2$ (and $2^N - 1$ total
  stable FNE) under the strict active-pair bound.
- `nonSymm_isFNE_card_eq_max_iff_of_even`, `nonSymm_isStableFNE_card_eq_max_iff_of_even`,
  `odd_N_sufficient_not_necessary_witness`: exact $\leftrightarrow$ equivalence for even $N$
  and strict sufficiency witness for odd $N = 3$.
- `nonSymm_isFNE_card_lt_max_at_boundary`, `odd_N_boundary_half_multiplicity`,
  `eq_N_even_boundary_counterexample`: proof that at boundary equality
  $|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$, the root at
  $-\mathrm{sign}(a)\sqrt{\sigma_0}$ collapses to the symmetric FNE ($k^2 = \sigma_0$),
  yielding strictly fewer than $2^N - 2$ non-symmetric FNE for every $N \ge 2$ (and $0$ instead
  of $2$ at $N = 2$).

## Source correspondence

Anchored to Section 4 (`\label{sec:symmetric_setting}`, Eqs. `\ref{eq:cardinality}`--
`\ref{eq:N_even}` and Theorem 4.2, unlabelled in `LQ_N_player.tex` lines 285--303) of
`LQ_N_player.tex` (`arXiv:2606.13087v1`).

## Formalization Notes

- **Non-strict maximal multiplicity bound in Eq. (`\ref{eq:N_even}`)**: Eq. (`\ref{eq:N_even}`)
  states $|a| \ge \sqrt{\sigma}(N - 1) + \sqrt{\sigma + 1/\gamma}$ as sufficient (and necessary
  for even $N$) for $2^N - 2$ hyperbolic FNE. At equality, the root at
  $-\mathrm{sign}(a)\sqrt{\sigma}$ satisfies $k^2 = \sigma$, so $k = \sigma/k$ and
  `symmBranchProfile` collapses to the symmetric FNE rather than a non-symmetric FNE. Hence for
  every $N \ge 2$, equality produces strictly fewer than $2^N - 2$ non-symmetric FNE
  (`nonSymm_isFNE_card_lt_max_at_boundary`), e.g. $0$ instead of $2$ for
  $(N, a, \gamma, \sigma_0) = (2, 1 + \sqrt{2}, 1, 1)$ (`eq_N_even_boundary_counterexample`) and
  $2^{N-1} - 1$ instead of $2^N - 2$ for odd $N \ge 3$ (`odd_N_boundary_half_multiplicity`).
  Replacing $\ge$ with strict $>$ gives the exact sufficient condition for all $N \ge 2$ and
  necessary-and-sufficient condition for even $N$.
- **Tangent and boundary multiplicity cases in Eq. (`\ref{eq:cardinality}`)**: Defining $\hat{p}$
  with non-strict $\ge 0$ in Eq. (`\ref{eq:condition_multiplicity}`) gives an upper bound in
  general (`nonSymm_isStableFNE_card_le`) and exact equality away from tangent critical values
  and the $|a| = \sqrt{\sigma}(N - 1) + \sqrt{\sigma + 1/\gamma}$ boundary
  (`nonSymm_isStableFNE_card_eq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Multiplicity upper bound, exact equality, maximal multiplicity, and parity dichotomy -/

section MultiplicityTheorems

private lemma sum_Icc_choose_eq_two_pow_sub_two {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p = 2 ^ N - 2 := by
  have hsum : ∑ p ∈ Finset.range (N + 1), Nat.choose N p = 2 ^ N := Nat.sum_range_choose N
  have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self, hrange,
    Finset.sum_insert (by simp), Nat.choose_self, Nat.choose_zero_right] at hsum
  omega

private lemma sum_upper_Icc_choose_eq_lower {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℕ) :
    ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
      Nat.choose N p * f (N - p) =
    ∑ q ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N q * f q := by
  refine Finset.sum_nbij (fun p ↦ N - p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hp_icc, hp_gt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hp_icc
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · have hp₁N : p₁ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2.trans (by omega)
    have hp₂N : p₂ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).2.trans (by omega)
    dsimp only at heq
    omega
  · obtain ⟨hq1, hq_lt⟩ := Finset.mem_Ico.mp hq
    refine ⟨N - q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
    dsimp only
    omega
  · have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (by omega)
    rw [Nat.choose_symm hpN]

private lemma filter_Icc_two_mul_lt_eq_Ico (N : ℕ) :
    (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p < N) = Finset.Ico 1 ((N + 1) / 2) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  omega

private lemma filter_Icc_two_mul_eq_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N) = {N / 2} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  omega

private lemma filter_Icc_two_mul_eq_odd {N : ℕ} (hodd : ¬ Even N) :
    (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro p _ heq
  exact hodd ⟨p, by omega⟩

private lemma split_Icc_by_two_mul (N : ℕ) (g : ℕ → ℕ) :
    ∑ p ∈ Finset.Icc 1 (N - 1), g p =
      (∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p < N), g p) +
      (∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N), g p) +
      (∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p), g p) := by
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1))
    (fun p ↦ 2 * p < N) g).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 (N - 1)).filter (fun p ↦ ¬ (2 * p < N))) (fun p ↦ 2 * p = N) g).symm
  have hf1 : ((Finset.Icc 1 (N - 1)).filter (fun p ↦ ¬ (2 * p < N))).filter (fun p ↦ 2 * p = N) =
      (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N) := by
    ext p; simp only [Finset.mem_filter, and_assoc]; refine and_congr_right fun _ ↦ ?_; omega
  have hf2 : ((Finset.Icc 1 (N - 1)).filter (fun p ↦ ¬ (2 * p < N))).filter
      (fun p ↦ ¬ (2 * p = N)) = (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p) := by
    ext p; simp only [Finset.mem_filter, and_assoc]; refine and_congr_right fun _ ↦ ?_; omega
  rw [hf1, hf2] at h2
  omega

private lemma sum_Icc_half_eq_Ico_add_mid {N : ℕ} (hN1 : 1 ≤ N) (g : ℕ → ℕ) :
    ∑ p ∈ Finset.Icc 1 (N / 2), g p =
      (∑ p ∈ Finset.Ico 1 ((N + 1) / 2), g p) + if Even N then g (N / 2) else 0 := by
  rcases Nat.even_or_odd N with heven | hodd
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
    have hm : 1 ≤ m := by omega
    have h1 : Finset.Icc 1 (2 * m / 2) = insert m (Finset.Ico 1 m) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : 2 * m / 2 = m := by omega
    have hev : Even (2 * m) := ⟨m, by ring⟩
    rw [h1, h2, h3, Finset.sum_insert (by simp)]
    simp only [hev, ↓reduceIte]
    omega
  · have hodd' : ¬ Even N := fun he ↦ by
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
      obtain ⟨k, hk⟩ := hodd
      omega
    have h1 : Finset.Icc 1 (N / 2) = Finset.Ico 1 ((N + 1) / 2) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      obtain ⟨k, rfl⟩ := hodd
      omega
    rw [h1]
    simp only [hodd', ↓reduceIte, add_zero]

private lemma outerRootCount_two_mul_lt_le {N p : ℕ} (hp2 : 2 * p < N) (a γ σ₀ : ℝ) :
    symmOuterRootCount N p a γ σ₀ ≤
      (if symmPivotVal N a γ σ₀ < 0 then 2 else 1) *
        (if 0 ≤ symmPhiCritVal N p a γ σ₀ then 1 else 0) := by
  rw [symmOuterRootCount_def]
  simp only [hp2, ↓reduceIte]
  by_cases hc1 : 0 < symmPhiCritVal N p a γ σ₀ <;>
    by_cases hc2 : 0 ≤ symmPhiCritVal N p a γ σ₀ <;>
    by_cases hp : symmPivotVal N a γ σ₀ < 0
  · simp only [hc1, hc2, hp, and_self, ↓reduceIte, mul_one, le_rfl]
  · simp only [hc1, hc2, hp, and_false, ↓reduceIte, mul_one, le_rfl]
  · exfalso; linarith
  · exfalso; linarith
  · simp only [hc1, hc2, hp, false_and, ↓reduceIte, mul_one]; norm_num
  · simp only [hc1, hc2, hp, and_false, ↓reduceIte, mul_one, le_rfl]
  · simp only [hc1, hc2, hp, false_and, ↓reduceIte, mul_zero, le_rfl]
  · simp only [hc1, hc2, hp, and_false, ↓reduceIte, mul_zero, le_rfl]

private lemma outerRootCount_two_mul_lt_eq {N p : ℕ} (hp2 : 2 * p < N) {a γ σ₀ : ℝ}
    (hc : symmPhiCritVal N p a γ σ₀ ≠ 0) (_hp : symmPivotVal N a γ σ₀ ≠ 0) :
    symmOuterRootCount N p a γ σ₀ =
      (if symmPivotVal N a γ σ₀ < 0 then 2 else 1) *
        (if 0 ≤ symmPhiCritVal N p a γ σ₀ then 1 else 0) := by
  rw [symmOuterRootCount_def]
  simp only [hp2, ↓reduceIte]
  by_cases hc1 : 0 < symmPhiCritVal N p a γ σ₀ <;>
    by_cases hc2 : 0 ≤ symmPhiCritVal N p a γ σ₀ <;>
    by_cases hp1 : symmPivotVal N a γ σ₀ < 0
  · simp only [hc1, hc2, hp1, and_self, ↓reduceIte, mul_one]
  · simp only [hc1, hc2, hp1, and_false, ↓reduceIte, mul_one]
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; exact hc (le_antisymm (not_lt.mp hc1) hc2)
  · exfalso; exact hc (le_antisymm (not_lt.mp hc1) hc2)
  · simp only [hc1, hc2, hp1, false_and, ↓reduceIte, mul_zero]
  · simp only [hc1, hc2, hp1, and_false, ↓reduceIte, mul_zero]

private lemma outerRootCount_lt_two_mul_le {N p : ℕ} (hp2 : N < 2 * p) (a γ σ₀ : ℝ) :
    symmOuterRootCount N p a γ σ₀ ≤
      (if 0 < symmPivotVal N a γ σ₀ then 1 else 0) *
        (if 0 ≤ symmPhiCritVal N (N - p) a γ σ₀ then 1 else 0) := by
  rw [symmOuterRootCount_def]
  have h1 : ¬ (2 * p < N) := by omega
  have h2 : ¬ (2 * p = N) := by omega
  simp only [h1, ↓reduceIte, h2]
  by_cases hc1 : 0 < symmPhiCritVal N (N - p) a γ σ₀ <;>
    by_cases hc2 : 0 ≤ symmPhiCritVal N (N - p) a γ σ₀ <;>
    by_cases hp : 0 < symmPivotVal N a γ σ₀
  · simp only [hc1, hc2, hp, and_self, ↓reduceIte, mul_one, le_rfl]
  · simp only [hc1, hc2, hp, and_false, ↓reduceIte, le_rfl]
  · exfalso; linarith
  · exfalso; linarith
  · simp only [hc1, hc2, hp, false_and, ↓reduceIte, mul_one, Nat.zero_le]
  · simp only [hc1, hc2, hp, and_false, ↓reduceIte, le_rfl]
  · simp only [hc1, hc2, hp, false_and, ↓reduceIte, mul_zero, le_rfl]
  · simp only [hc1, hc2, hp, and_false, ↓reduceIte, mul_zero, le_rfl]

private lemma outerRootCount_lt_two_mul_eq {N p : ℕ} (hp2 : N < 2 * p) {a γ σ₀ : ℝ}
    (hc : symmPhiCritVal N (N - p) a γ σ₀ ≠ 0) (_hp : symmPivotVal N a γ σ₀ ≠ 0) :
    symmOuterRootCount N p a γ σ₀ =
      (if 0 < symmPivotVal N a γ σ₀ then 1 else 0) *
        (if 0 ≤ symmPhiCritVal N (N - p) a γ σ₀ then 1 else 0) := by
  rw [symmOuterRootCount_def]
  have h1 : ¬ (2 * p < N) := by omega
  have h2 : ¬ (2 * p = N) := by omega
  simp only [h1, ↓reduceIte, h2]
  by_cases hc1 : 0 < symmPhiCritVal N (N - p) a γ σ₀ <;>
    by_cases hc2 : 0 ≤ symmPhiCritVal N (N - p) a γ σ₀ <;>
    by_cases hp1 : 0 < symmPivotVal N a γ σ₀
  · simp only [hc1, hc2, hp1, and_self, ↓reduceIte, mul_one]
  · simp only [hc1, hc2, hp1, and_false, ↓reduceIte]
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; exact hc (le_antisymm (not_lt.mp hc1) hc2)
  · exfalso; exact hc (le_antisymm (not_lt.mp hc1) hc2)
  · simp only [hc1, hc2, hp1, false_and, ↓reduceIte, mul_zero]
  · simp only [hc1, hc2, hp1, and_false, ↓reduceIte, mul_zero]

private lemma sum_piv_comb_le (N : ℕ) (a γ σ₀ : ℝ) (f : ℕ → ℕ) :
    (∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
      Nat.choose N p * ((if symmPivotVal N a γ σ₀ < 0 then 2 else 1) * f p)) +
    (∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
      Nat.choose N p * ((if 0 < symmPivotVal N a γ σ₀ then 1 else 0) * f p)) ≤
    2 * ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p * f p := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rcases lt_trichotomy (symmPivotVal N a γ σ₀) 0 with hpiv | hpiv | hpiv
  · simp only [hpiv, ↓reduceIte, not_lt.mpr hpiv.le, zero_mul, mul_zero, add_zero]
    rw [mul_left_comm]
  · simp only [hpiv, lt_self_iff_false, ↓reduceIte, one_mul, zero_mul, mul_zero, add_zero]
    omega
  · simp only [not_lt.mpr hpiv.le, ↓reduceIte, one_mul, hpiv]
    omega

private lemma sum_piv_comb_eq (N : ℕ) {a γ σ₀ : ℝ} (hpiv_ne : symmPivotVal N a γ σ₀ ≠ 0)
    (f : ℕ → ℕ) :
    (∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
      Nat.choose N p * ((if symmPivotVal N a γ σ₀ < 0 then 2 else 1) * f p)) +
    (∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
      Nat.choose N p * ((if 0 < symmPivotVal N a γ σ₀ then 1 else 0) * f p)) =
    2 * ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p * f p := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases lt_or_gt_of_ne hpiv_ne with hpiv | hpiv
  · simp only [hpiv, ↓reduceIte, not_lt.mpr hpiv.le, zero_mul, mul_zero, add_zero]
    rw [mul_left_comm]
  · simp only [not_lt.mpr hpiv.le, ↓reduceIte, one_mul, hpiv]
    omega

/-- General multiplicity upper bound (Theorem 3, Eq. `\ref{eq:cardinality}`): for every symmetric
$N$-player game ($N \ge 2$, $a \ne 0$), the number of non-symmetric FNE is at most
`paperMultiplicityFormula N G.a G.γ σ₀`. -/
theorem nonSymm_isFNE_card_le {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} ≤
      paperMultiplicityFormula N G.a G.γ σ₀ := by
  rw [card_nonSymm_isFNE_eq hN G hσ ha, paperMultiplicityFormula_def]
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  let f : ℕ → ℕ := fun p ↦ if 0 ≤ symmPhiCritVal N p G.a G.γ σ₀ then 1 else 0
  let A : ℕ := ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p * f p
  let B : ℕ := if Even N then Nat.choose N (N / 2) * f (N / 2) else 0
  let C : ℕ :=
    if Even N ∧ activeRootThreshold N G.a G.γ σ₀ = N / 2 then Nat.choose N (N / 2) else 0
  have hsum_f : ∑ p ∈ Finset.Icc 1 (activeRootThreshold N G.a G.γ σ₀), Nat.choose N p = A + B := by
    rw [← filter_critVal_eq_Icc_activeRootThreshold N ha G.γ_pos hσ₀, Finset.sum_filter,
      show (∑ p ∈ Finset.Icc 1 (N / 2), if 0 ≤ symmPhiCritVal N p G.a G.γ σ₀ then Nat.choose N p
          else 0) = ∑ p ∈ Finset.Icc 1 (N / 2), Nat.choose N p * f p from
        Finset.sum_congr rfl fun p _ ↦ by simp only [f]; split_ifs <;> ring]
    exact sum_Icc_half_eq_Ico_add_mid (by omega) (fun p ↦ Nat.choose N p * f p)
  have hlow_le :
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ ≤
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
        Nat.choose N p * ((if symmPivotVal N G.a G.γ σ₀ < 0 then 2 else 1) * f p) := by
    refine Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left _ ?_
    have hp2 : 2 * p < N := by obtain ⟨_, hp2⟩ := Finset.mem_Ico.mp hp; omega
    exact outerRootCount_two_mul_lt_le hp2 G.a G.γ σ₀
  have hmid_le :
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ ≤ B := by
    rcases Nat.even_or_odd N with heven | hodd
    · rw [filter_Icc_two_mul_eq_even hN heven, Finset.sum_singleton]
      simp only [B, heven, ↓reduceIte]
      refine Nat.mul_le_mul_left _ ?_
      have heq2 : 2 * (N / 2) = N := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
      rw [symmOuterRootCount_def]
      simp only [heq2, lt_irrefl, ↓reduceIte, f]
      by_cases hc1 : 0 < symmPhiCritVal N (N / 2) G.a G.γ σ₀ <;>
        by_cases hc2 : 0 ≤ symmPhiCritVal N (N / 2) G.a G.γ σ₀
      · simp only [hc1, hc2, ↓reduceIte, le_rfl]
      · exfalso; linarith
      · simp only [hc1, hc2, ↓reduceIte, Nat.zero_le]
      · simp only [hc1, hc2, ↓reduceIte, le_rfl]
    · have hodd' : ¬ Even N := fun he ↦ by
        obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he; obtain ⟨k, hk⟩ := hodd; omega
      rw [filter_Icc_two_mul_eq_odd hodd', Finset.sum_empty]
      simp [B, hodd']
  have hhigh_le :
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ ≤
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
        Nat.choose N p * ((if 0 < symmPivotVal N G.a G.γ σ₀ then 1 else 0) * f p) := by
    have h1 :
        ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
          Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ ≤
        ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
          Nat.choose N p * ((if 0 < symmPivotVal N G.a G.γ σ₀ then 1 else 0) * f (N - p)) :=
      Finset.sum_le_sum fun p hp ↦
        Nat.mul_le_mul_left _ (outerRootCount_lt_two_mul_le (Finset.mem_filter.mp hp).2 G.a G.γ σ₀)
    have h2 := sum_upper_Icc_choose_eq_lower hN
      (fun q ↦ (if 0 < symmPivotVal N G.a G.γ σ₀ then 1 else 0) * f q)
    omega
  have hBC : B = C := by
    rcases Nat.even_or_odd N with heven | hodd
    · have hm1 : 1 ≤ N / 2 := by omega
      by_cases hcrit : 0 ≤ symmPhiCritVal N (N / 2) G.a G.γ σ₀
      · have hpHat : activeRootThreshold N G.a G.γ σ₀ = N / 2 :=
          le_antisymm (activeRootThreshold_le N G.a G.γ σ₀)
            ((le_activeRootThreshold_iff hm1 ha G.γ_pos hσ₀).mpr ⟨le_rfl, hcrit⟩)
        simp [B, C, heven, f, hcrit, hpHat]
      · have hpHat : activeRootThreshold N G.a G.γ σ₀ ≠ N / 2 := fun heq ↦
          hcrit ((le_activeRootThreshold_iff hm1 ha G.γ_pos hσ₀).mp (heq ▸ le_rfl)).2
        simp [B, C, heven, f, hcrit, hpHat]
    · have hodd' : ¬ Even N := fun he ↦ by
        obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he; obtain ⟨k, hk⟩ := hodd; omega
      simp [B, C, hodd']
  have hpiv := sum_piv_comb_le N G.a G.γ σ₀ f
  dsimp only [C] at hBC
  rw [split_Icc_by_two_mul N (fun p ↦ Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀),
    filter_Icc_two_mul_lt_eq_Ico N, hsum_f, ← hBC]
  change _ ≤ 2 * (A + B) - B
  omega

/-- General multiplicity upper bound for non-symmetric stable FNE under
$(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$. -/
theorem nonSymm_isStableFNE_card_le {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} ≤
      paperMultiplicityFormula N G.a G.γ σ₀ := by
  rw [card_nonSymm_isStableFNE_eq hN G hσ ha hstab]
  let _ := nonSymmFNEFintype hN G hσ ha
  rw [← card_nonSymm_isFNE_eq hN G hσ ha]
  exact nonSymm_isFNE_card_le hN G hσ ha

/-- Exact equality with `paperMultiplicityFormula N G.a G.γ σ₀` away from tangent critical values
and the symmetric collapse boundary $|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$. -/
theorem nonSymm_isFNE_card_eq {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hcrit_ne : ∀ p ∈ Finset.Icc 1 (N / 2), symmPhiCritVal N p G.a G.γ σ₀ ≠ 0)
    (hpiv_ne : symmPivotVal N G.a G.γ σ₀ ≠ 0)
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} =
      paperMultiplicityFormula N G.a G.γ σ₀ := by
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  rw [card_nonSymm_isFNE_eq hN G hσ ha, paperMultiplicityFormula_def]
  let f : ℕ → ℕ := fun p ↦ if 0 ≤ symmPhiCritVal N p G.a G.γ σ₀ then 1 else 0
  let A : ℕ := ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p * f p
  let B : ℕ := if Even N then Nat.choose N (N / 2) * f (N / 2) else 0
  let C : ℕ :=
    if Even N ∧ activeRootThreshold N G.a G.γ σ₀ = N / 2 then Nat.choose N (N / 2) else 0
  have hsum_f : ∑ p ∈ Finset.Icc 1 (activeRootThreshold N G.a G.γ σ₀), Nat.choose N p = A + B := by
    rw [← filter_critVal_eq_Icc_activeRootThreshold N ha G.γ_pos hσ₀, Finset.sum_filter,
      show (∑ p ∈ Finset.Icc 1 (N / 2), if 0 ≤ symmPhiCritVal N p G.a G.γ σ₀ then Nat.choose N p
          else 0) = ∑ p ∈ Finset.Icc 1 (N / 2), Nat.choose N p * f p from
        Finset.sum_congr rfl fun p _ ↦ by simp only [f]; split_ifs <;> ring]
    exact sum_Icc_half_eq_Ico_add_mid (by omega) (fun p ↦ Nat.choose N p * f p)
  have hlow_eq :
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ =
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
        Nat.choose N p * ((if symmPivotVal N G.a G.γ σ₀ < 0 then 2 else 1) * f p) := by
    refine Finset.sum_congr rfl fun p hp ↦ congrArg (Nat.choose N p * ·) ?_
    obtain ⟨hp1, hp2_lt⟩ := Finset.mem_Ico.mp hp
    have hp2 : 2 * p < N := by omega
    exact outerRootCount_two_mul_lt_eq hp2
      (hcrit_ne p (Finset.mem_Icc.mpr ⟨hp1, by omega⟩)) hpiv_ne
  have hmid_eq :
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ = B := by
    rcases Nat.even_or_odd N with heven | hodd
    · rw [filter_Icc_two_mul_eq_even hN heven, Finset.sum_singleton]
      simp only [B, heven, ↓reduceIte]
      refine congrArg (Nat.choose N (N / 2) * ·) ?_
      have hne0 : symmPhiCritVal N (N / 2) G.a G.γ σ₀ ≠ 0 :=
        hcrit_ne (N / 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have heq2 : 2 * (N / 2) = N := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
      rw [symmOuterRootCount_def]
      simp only [heq2, lt_irrefl, ↓reduceIte, f]
      by_cases hc1 : 0 < symmPhiCritVal N (N / 2) G.a G.γ σ₀ <;>
        by_cases hc2 : 0 ≤ symmPhiCritVal N (N / 2) G.a G.γ σ₀
      · simp only [hc1, hc2, ↓reduceIte]
      · exfalso; linarith
      · exfalso; exact hne0 (le_antisymm (not_lt.mp hc1) hc2)
      · simp only [hc1, hc2, ↓reduceIte]
    · have hodd' : ¬ Even N := fun he ↦ by
        obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he; obtain ⟨k, hk⟩ := hodd; omega
      rw [filter_Icc_two_mul_eq_odd hodd', Finset.sum_empty]
      simp [B, hodd']
  have hhigh_eq :
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ =
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2),
        Nat.choose N p * ((if 0 < symmPivotVal N G.a G.γ σ₀ then 1 else 0) * f p) := by
    have h1 :
        ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
          Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ =
        ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
          Nat.choose N p * ((if 0 < symmPivotVal N G.a G.γ σ₀ then 1 else 0) * f (N - p)) := by
      refine Finset.sum_congr rfl fun p hp ↦ congrArg (Nat.choose N p * ·) ?_
      obtain ⟨hp_icc, hp_gt⟩ := Finset.mem_filter.mp hp
      have hpN : p ≤ N - 1 := (Finset.mem_Icc.mp hp_icc).2
      exact outerRootCount_lt_two_mul_eq hp_gt
        (hcrit_ne (N - p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hpiv_ne
    exact h1.trans (sum_upper_Icc_choose_eq_lower hN
      (fun q ↦ (if 0 < symmPivotVal N G.a G.γ σ₀ then 1 else 0) * f q))
  have hBC : B = C := by
    rcases Nat.even_or_odd N with heven | hodd
    · have hm1 : 1 ≤ N / 2 := by omega
      by_cases hcrit : 0 ≤ symmPhiCritVal N (N / 2) G.a G.γ σ₀
      · have hpHat : activeRootThreshold N G.a G.γ σ₀ = N / 2 :=
          le_antisymm (activeRootThreshold_le N G.a G.γ σ₀)
            ((le_activeRootThreshold_iff hm1 ha G.γ_pos hσ₀).mpr ⟨le_rfl, hcrit⟩)
        simp [B, C, heven, f, hcrit, hpHat]
      · have hpHat : activeRootThreshold N G.a G.γ σ₀ ≠ N / 2 := fun heq ↦
          hcrit ((le_activeRootThreshold_iff hm1 ha G.γ_pos hσ₀).mp (heq ▸ le_rfl)).2
        simp [B, C, heven, f, hcrit, hpHat]
    · have hodd' : ¬ Even N := fun he ↦ by
        obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he; obtain ⟨k, hk⟩ := hodd; omega
      simp [B, C, hodd']
  have hpiv := sum_piv_comb_eq N hpiv_ne f
  dsimp only [C] at hBC
  rw [split_Icc_by_two_mul N (fun p ↦ Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀),
    filter_Icc_two_mul_lt_eq_Ico N, hlow_eq, hmid_eq, hhigh_eq, hsum_f, ← hBC]
  change _ = 2 * (A + B) - B
  omega

/-- Exact equality with `paperMultiplicityFormula N G.a G.γ σ₀` for non-symmetric stable FNE away
from tangent critical values and the symmetric collapse boundary. -/
theorem nonSymm_isStableFNE_card_eq {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    (hcrit_ne : ∀ p ∈ Finset.Icc 1 (N / 2), symmPhiCritVal N p G.a G.γ σ₀ ≠ 0)
    (hpiv_ne : symmPivotVal N G.a G.γ σ₀ ≠ 0)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} =
      paperMultiplicityFormula N G.a G.γ σ₀ := by
  rw [card_nonSymm_isStableFNE_eq hN G hσ ha hstab]
  let _ := nonSymmFNEFintype hN G hσ ha
  rw [← card_nonSymm_isFNE_eq hN G hσ ha]
  exact nonSymm_isFNE_card_eq hN G hσ ha hcrit_ne hpiv_ne

/-- Maximal multiplicity theorem (non-symmetric FNE): for every symmetric $N$-player game
($N \ge 2$, $a \ne 0$) satisfying the strict active-pair bound
$\sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma} < |a|$, there are exactly $2^N - 2$
non-symmetric FNE. -/
theorem nonSymm_isFNE_card_eq_max_of_strict {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hbound : √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ) < |G.a|)
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} = 2 ^ N - 2 := by
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  have hpiv_pos : 0 < symmPivotVal N G.a G.γ σ₀ := (symmPivotVal_pos_iff N G.a G.γ σ₀).mpr hbound
  have hcrit_pos : ∀ p ∈ Finset.Icc 1 (N / 2), 0 < symmPhiCritVal N p G.a G.γ σ₀ := fun p hp ↦ by
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hp
    rcases eq_or_lt_of_le hpN with rfl | hp_lt
    · rcases Nat.even_or_odd N with heven | hodd
      · rwa [symmCritVal_even_mid_eq_pivot hN heven ha G.γ_pos hσ₀]
      · have hp2 : 2 * (N / 2) < N := by obtain ⟨k, rfl⟩ := hodd; omega
        exact hpiv_pos.trans (symmPivotVal_lt_critVal_of_two_mul_lt hp1 hp2 ha G.γ_pos hσ₀)
    · have hp2 : 2 * p < N := by omega
      exact hpiv_pos.trans (symmPivotVal_lt_critVal_of_two_mul_lt hp1 hp2 ha G.γ_pos hσ₀)
  rw [card_nonSymm_isFNE_eq hN G hσ ha]
  have hone : ∀ p ∈ Finset.Icc 1 (N - 1), symmOuterRootCount N p G.a G.γ σ₀ = 1 := fun p hp ↦ by
    obtain ⟨hp1, hpN⟩ := Finset.mem_Icc.mp hp
    rw [symmOuterRootCount_def]
    rcases lt_trichotomy (2 * p) N with hp2 | hp2 | hp2
    · have hc := hcrit_pos p (Finset.mem_Icc.mpr ⟨hp1, by omega⟩)
      simp only [hp2, ↓reduceIte, hc, not_lt.mpr hpiv_pos.le, and_false, hc.le]
    · have hc := hcrit_pos p (Finset.mem_Icc.mpr ⟨hp1, by omega⟩)
      simp only [hp2, lt_self_iff_false, ↓reduceIte, hc]
    · have hnot_lt : ¬ (2 * p < N) := by omega
      have hnot_eq : ¬ (2 * p = N) := by omega
      have hc := hcrit_pos (N - p) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [hnot_lt, ↓reduceIte, hnot_eq, hc, hpiv_pos, and_self]
  calc
    ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀
      = ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hone p hp, mul_one]
    _ = 2 ^ N - 2 := sum_Icc_choose_eq_two_pow_sub_two hN

/-- Maximal multiplicity theorem (non-symmetric stable FNE): under
$(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$ and
$\sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma} < |a|$, there are exactly $2^N - 2$
non-symmetric stable FNE. -/
theorem nonSymm_isStableFNE_card_eq_max_of_strict {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    (hbound : √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ) < |G.a|)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} =
      2 ^ N - 2 := by
  rw [card_nonSymm_isStableFNE_eq hN G hσ ha hstab]
  let _ := nonSymmFNEFintype hN G hσ ha
  rw [← card_nonSymm_isFNE_eq hN G hσ ha]
  exact nonSymm_isFNE_card_eq_max_of_strict hN G hσ ha hbound

/-- Total stable FNE count (1 symmetric + $2^N - 2$ non-symmetric $= 2^N - 1$) under the strict
active-pair bound and stabilizing-weight condition. -/
theorem isStableFNE_card_eq_max_of_strict {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    (hbound : √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ) < |G.a|)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar} = 2 ^ N - 1 := by
  let _ := nonSymmStableFNEFintype hN G hσ ha
  rw [card_isStableFNE_eq_one_add hN G hσ ha hstab,
    nonSymm_isStableFNE_card_eq_max_of_strict hN G hσ ha hstab hbound]
  have h2N : 4 ≤ 2 ^ N := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  omega

/-- Exact `↔` characterization for even $N \ge 2$: a symmetric $N$-player game admits $2^N - 2$
non-symmetric FNE if and only if the strict inequality
$\sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma} < |a|$ holds. -/
theorem nonSymm_isFNE_card_eq_max_iff_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (G : DiscountedLQGame N) {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} = 2 ^ N - 2 ↔
      √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ) < |G.a| := by
  refine ⟨fun hcard ↦ ?_, fun hbound ↦ nonSymm_isFNE_card_eq_max_of_strict hN G hσ ha hbound⟩
  by_contra! hle
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  have hpiv_le : symmPivotVal N G.a G.γ σ₀ ≤ 0 := by rw [symmPivotVal_def]; linarith
  have hmid_le : symmPhiCritVal N (N / 2) G.a G.γ σ₀ ≤ 0 := by
    rwa [symmCritVal_even_mid_eq_pivot hN heven ha G.γ_pos hσ₀]
  have hp_le : ∀ p ∈ Finset.Icc 1 (N - 1), symmOuterRootCount N p G.a G.γ σ₀ ≤
      if 2 * p < N then 2 else 0 := fun p _ ↦ by
    rw [symmOuterRootCount_def]
    rcases lt_trichotomy (2 * p) N with hp2 | hp2 | hp2
    · simp only [hp2, ↓reduceIte]; split_ifs <;> omega
    · have hp_eq : p = N / 2 := by omega
      simp only [hp2, lt_irrefl, ↓reduceIte]
      rw [hp_eq]
      simp only [not_lt.mpr hmid_le, ↓reduceIte, le_rfl]
    · have hnot_lt : ¬ (2 * p < N) := by omega
      have hnot_eq : ¬ (2 * p = N) := by omega
      simp only [hnot_lt, ↓reduceIte, hnot_eq, not_lt.mpr hpiv_le, and_false, le_rfl]
  rw [card_nonSymm_isFNE_eq hN G hσ ha] at hcard
  have hsum_le :
      ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ ≤
        2 * ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p := by
    have h1 :
        ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ ≤
          ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * (if 2 * p < N then 2 else 0) :=
      Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left _ (hp_le p hp)
    have h2 :
        ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * (if 2 * p < N then 2 else 0) =
          2 * ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p := by
      calc ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * (if 2 * p < N then 2 else 0)
          = ∑ p ∈ Finset.Icc 1 (N - 1), if 2 * p < N then 2 * Nat.choose N p else 0 :=
            Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        _ = ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p < N), 2 * Nat.choose N p :=
            (Finset.sum_filter _ _).symm
        _ = 2 * ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p := by
            rw [filter_Icc_two_mul_lt_eq_Ico N, ← Finset.mul_sum]
    omega
  have hfull := sum_Icc_choose_eq_two_pow_sub_two hN
  rw [split_Icc_by_two_mul N (Nat.choose N), filter_Icc_two_mul_lt_eq_Ico N,
    filter_Icc_two_mul_eq_even hN heven, Finset.sum_singleton,
    show ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p), Nat.choose N p =
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p), Nat.choose N p * 1 from by simp,
    sum_upper_Icc_choose_eq_lower hN (fun _ ↦ 1)] at hfull
  simp only [mul_one] at hfull
  have hmid_pos : 0 < Nat.choose N (N / 2) := Nat.choose_pos (Nat.div_le_self N 2)
  omega

/-- Exact `↔` characterization for even $N \ge 2$ and non-symmetric stable FNE under
$(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$. -/
theorem nonSymm_isStableFNE_card_eq_max_iff_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (G : DiscountedLQGame N) {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} =
      2 ^ N - 2 ↔ √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ) < |G.a| := by
  rw [card_nonSymm_isStableFNE_eq hN G hσ ha hstab]
  let _ := nonSymmFNEFintype hN G hσ ha
  rw [← card_nonSymm_isFNE_eq hN G hσ ha]
  exact nonSymm_isFNE_card_eq_max_iff_of_even hN heven G hσ ha

/-! ### Sharp boundary analysis, odd-$N$ parity separation, and erratum counterexamples -/

/-- Exact non-symmetric FNE count at the boundary equality
$|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$: only indices $1 \le p < N/2$
contribute, with a single outer root each, giving $\sum_{1 \le p < N/2} \binom{N}{p}$. -/
theorem nonSymm_isFNE_card_at_boundary {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hbound_eq : |G.a| = √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ))
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} =
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p := by
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  have hpiv_zero : symmPivotVal N G.a G.γ σ₀ = 0 :=
    (symmPivotVal_eq_zero_iff N G.a G.γ σ₀).mpr hbound_eq
  rw [card_nonSymm_isFNE_eq hN G hσ ha,
    split_Icc_by_two_mul N (fun p ↦ Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀),
    filter_Icc_two_mul_lt_eq_Ico N]
  have h1 :
      ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ =
        ∑ p ∈ Finset.Ico 1 ((N + 1) / 2), Nat.choose N p := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp1, hp2_lt⟩ := Finset.mem_Ico.mp hp
    have hp2 : 2 * p < N := by omega
    have hc := hpiv_zero ▸ symmPivotVal_lt_critVal_of_two_mul_lt hp1 hp2 ha G.γ_pos hσ₀
    rw [symmOuterRootCount_def]
    simp only [hp2, ↓reduceIte, hpiv_zero, lt_self_iff_false, and_false, hc.le, mul_one]
  have h2 :
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2 : 2 * p = N := (Finset.mem_filter.mp hp).2
    have heven : Even N := ⟨p, by omega⟩
    have hp_eq : p = N / 2 := by omega
    have hc : symmPhiCritVal N p G.a G.γ σ₀ = 0 := by
      rw [hp_eq, symmCritVal_even_mid_eq_pivot hN heven ha G.γ_pos hσ₀, hpiv_zero]
    rw [symmOuterRootCount_def]
    simp only [hp2, lt_self_iff_false, ↓reduceIte, hc, mul_zero]
  have h3 :
      ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p),
        Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2 : N < 2 * p := (Finset.mem_filter.mp hp).2
    have h1' : ¬ (2 * p < N) := by omega
    have h2' : ¬ (2 * p = N) := by omega
    rw [symmOuterRootCount_def]
    simp only [h1', ↓reduceIte, h2', hpiv_zero, lt_self_iff_false, and_false, mul_zero]
  rw [h1, h2, h3, add_zero, add_zero]

/-- At the boundary equality $|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$, the
number of non-symmetric FNE is strictly less than $2^N - 2$ for every $N \ge 2$ (refuting the
non-strict $\ge$ sufficiency claim in Eq. `\ref{eq:N_even}`). -/
theorem nonSymm_isFNE_card_lt_max_at_boundary {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hbound_eq : |G.a| = √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / G.γ))
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} <
      2 ^ N - 2 := by
  rw [nonSymm_isFNE_card_at_boundary hN G hσ ha hbound_eq]
  have hfull := sum_Icc_choose_eq_two_pow_sub_two hN
  rw [split_Icc_by_two_mul N (Nat.choose N), filter_Icc_two_mul_lt_eq_Ico N] at hfull
  have htail_pos :
      0 < (∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ 2 * p = N), Nat.choose N p) +
        (∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p), Nat.choose N p) := by
    rcases Nat.even_or_odd N with heven | hodd
    · rw [filter_Icc_two_mul_eq_even hN heven, Finset.sum_singleton]
      have hmid_pos : 0 < Nat.choose N (N / 2) := Nat.choose_pos (Nat.div_le_self N 2)
      omega
    · have hN3 : 3 ≤ N := by obtain ⟨k, rfl⟩ := hodd; omega
      have hupper_pos :
          0 < ∑ p ∈ (Finset.Icc 1 (N - 1)).filter (fun p ↦ N < 2 * p), Nat.choose N p :=
        Finset.sum_pos
          (fun p hp ↦ Nat.choose_pos ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans
            (by omega)))
          ⟨N - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩⟩
      omega
  omega

/-- For odd $N = 2m + 1$ ($m \ge 1$) at boundary equality
$|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$, `paperMultiplicityFormula` equals
$2^N - 2$, whereas the actual non-symmetric FNE count is $2^{2m} - 1 = (2^N - 2) / 2 < 2^N - 2$. -/
theorem odd_N_boundary_half_multiplicity {m : ℕ} (hm : 1 ≤ m) (G : DiscountedLQGame (2 * m + 1))
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hbound_eq : |G.a| = √σ₀ * (((2 * m + 1 : ℕ) : ℝ) - 1) + √(σ₀ + 1 / G.γ))
    [Fintype {kStar : Fin (2 * m + 1) → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    paperMultiplicityFormula (2 * m + 1) G.a G.γ σ₀ = 2 ^ (2 * m + 1) - 2 ∧
      Fintype.card {kStar : Fin (2 * m + 1) → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} =
        2 ^ (2 * m) - 1 := by
  have hN : 2 ≤ 2 * m + 1 := by omega
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  have hpiv_nonneg : 0 ≤ symmPivotVal (2 * m + 1) G.a G.γ σ₀ :=
    (symmPivotVal_nonneg_iff (2 * m + 1) G.a G.γ σ₀).mpr hbound_eq.ge
  have hpHat : activeRootThreshold (2 * m + 1) G.a G.γ σ₀ = (2 * m + 1) / 2 :=
    activeRootThreshold_eq_half_of_nonneg hN ha G.γ_pos hσ₀ hpiv_nonneg
  have hodd : ¬ Even (2 * m + 1) := fun ⟨k, hk⟩ ↦ by omega
  have hfull := sum_Icc_choose_eq_two_pow_sub_two hN
  rw [split_Icc_by_two_mul (2 * m + 1) (Nat.choose (2 * m + 1)), filter_Icc_two_mul_lt_eq_Ico _,
    filter_Icc_two_mul_eq_odd hodd, Finset.sum_empty,
    show ∑ p ∈ (Finset.Icc 1 (2 * m + 1 - 1)).filter (fun p ↦ 2 * m + 1 < 2 * p),
        Nat.choose (2 * m + 1) p =
      ∑ p ∈ (Finset.Icc 1 (2 * m + 1 - 1)).filter (fun p ↦ 2 * m + 1 < 2 * p),
        Nat.choose (2 * m + 1) p * 1 from by simp,
    sum_upper_Icc_choose_eq_lower hN (fun _ ↦ 1)] at hfull
  simp only [mul_one, add_zero] at hfull
  have hpow : 2 ^ (2 * m + 1) - 2 = 2 * (2 ^ (2 * m) - 1) := by
    have h1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ, mul_comm]
    have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    omega
  rw [hpow] at hfull
  have hico : ∑ p ∈ Finset.Ico 1 ((2 * m + 1 + 1) / 2), Nat.choose (2 * m + 1) p =
      2 ^ (2 * m) - 1 := by
    omega
  have hM : paperMultiplicityFormula (2 * m + 1) G.a G.γ σ₀ = 2 ^ (2 * m + 1) - 2 := by
    rw [paperMultiplicityFormula_def, hpHat]
    simp only [hodd, false_and, ↓reduceIte, Nat.sub_zero,
      sum_Icc_half_eq_Ico_add_mid (by omega : 1 ≤ 2 * m + 1) (Nat.choose (2 * m + 1)),
      add_zero, hico]
    omega
  exact ⟨hM, (nonSymm_isFNE_card_at_boundary hN G hσ ha hbound_eq).trans hico⟩

/-- Source erratum counterexample to Eq. (`\ref{eq:N_even}`): for the 2-player symmetric
game with $(a, \gamma, \sigma_0) = (1 + \sqrt{2}, 1, 1)$, the non-strict bound
$\sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma} \le |a|$ holds with equality, and
`paperMultiplicityFormula` gives $2^2 - 2 = 2$, yet the game has $0$ non-symmetric FNE and only
$1$ total stable FNE (the unique symmetric FNE). -/
theorem eq_N_even_boundary_counterexample :
    ∃ G : DiscountedLQGame 2,
      G.IsSymmetric 1 ∧
      (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 ∧
      √1 * ((2 : ℝ) - 1) + √(1 + 1 / G.γ) ≤ |G.a| ∧
      paperMultiplicityFormula 2 G.a G.γ 1 = 2 ^ 2 - 2 ∧
      ∀ kStar : Fin 2 → ℝ, G.IsFNE kStar → ¬ IsNonSymmProfile kStar := by
  let G : DiscountedLQGame 2 :=
    { a := 1 + √2
      γ := 1
      γ_pos := zero_lt_one
      γ_le_one := le_rfl
      σ := fun _ ↦ 1
      σ_pos := fun _ ↦ zero_lt_one
      r := fun _ ↦ 1
      r_pos := fun _ ↦ zero_lt_one }
  have hσ : G.IsSymmetric 1 := fun _ ↦ rfl
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 := by norm_num [G]
  have ha_pos : 0 < G.a := by positivity
  have ha_ne : G.a ≠ 0 := ha_pos.ne'
  have hbound_eq : |G.a| = √1 * ((2 : ℝ) - 1) + √(1 + 1 / G.γ) := by
    rw [abs_of_pos ha_pos]
    simp only [G, Real.sqrt_one, one_mul, one_div, inv_one]
    norm_num
  have hpiv_nonneg : 0 ≤ symmPivotVal 2 G.a G.γ 1 :=
    (symmPivotVal_nonneg_iff 2 G.a G.γ 1).mpr hbound_eq.ge
  have hpHat : activeRootThreshold 2 G.a G.γ 1 = 1 :=
    activeRootThreshold_eq_half_of_nonneg le_rfl ha_ne G.γ_pos zero_lt_one hpiv_nonneg
  have hM : paperMultiplicityFormula 2 G.a G.γ 1 = 2 ^ 2 - 2 := by
    rw [paperMultiplicityFormula_def, hpHat]
    simp only [even_two, and_self, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  refine ⟨G, hσ, hstab, hbound_eq.ge, hM, fun kStar hfne hnon ↦ ?_⟩
  let _ := nonSymmFNEFintype le_rfl G hσ ha_ne
  have hcard0 : Fintype.card {k : Fin 2 → ℝ // G.IsFNE k ∧ IsNonSymmProfile k} = 0 := by
    have h1 := nonSymm_isFNE_card_at_boundary le_rfl G hσ ha_ne hbound_eq
    have hico : Finset.Ico 1 ((2 + 1) / 2) = ∅ := by decide
    rwa [hico, Finset.sum_empty] at h1
  have hpos : 0 < Fintype.card {k : Fin 2 → ℝ // G.IsFNE k ∧ IsNonSymmProfile k} :=
    Fintype.card_pos_iff.mpr ⟨⟨kStar, hfne, hnon⟩⟩
  omega

/-- Parity dichotomy witness for odd $N = 3$: at $(a, \gamma, \sigma_0) = (17 / 5, 1, 1)$, the
active-pair bound $|a| < \sqrt{\sigma_0}(3 - 1) + \sqrt{\sigma_0 + 1/\gamma}$ fails, yet the game
still attains the maximal $2^3 - 2 = 6$ non-symmetric stable FNE ($7$ total stable FNE). -/
theorem odd_N_sufficient_not_necessary_witness :
    ∃ G : DiscountedLQGame 3,
      G.IsSymmetric 1 ∧
      G.a ≠ 0 ∧
      (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 ∧
      |G.a| < √1 * ((3 : ℝ) - 1) + √(1 + 1 / G.γ) ∧
      ∀ [Fintype {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}],
        Fintype.card {kStar : Fin 3 → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} =
          2 ^ 3 - 2 := by
  let G : DiscountedLQGame 3 :=
    { a := 17 / 5
      γ := 1
      γ_pos := zero_lt_one
      γ_le_one := le_rfl
      σ := fun _ ↦ 1
      σ_pos := fun _ ↦ zero_lt_one
      r := fun _ ↦ 1
      r_pos := fun _ ↦ zero_lt_one }
  have hσ : G.IsSymmetric 1 := fun _ ↦ rfl
  have hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < 1 := by norm_num [G]
  have ha_ne : G.a ≠ 0 := by norm_num [G]
  have hlt_bound : |G.a| < √1 * ((3 : ℝ) - 1) + √(1 + 1 / G.γ) := by
    have hsqrt2 : (7 / 5 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hga : |G.a| = 17 / 5 := abs_of_pos (by norm_num [G])
    have hrhs : √1 * ((3 : ℝ) - 1) + √(1 + 1 / G.γ) = 2 + √2 := by
      simp only [G, Real.sqrt_one, one_mul, one_div, inv_one]
      norm_num
    linarith
  refine ⟨G, hσ, ha_ne, hstab, hlt_bound, fun [Fintype _] ↦ ?_⟩
  rw [card_nonSymm_isStableFNE_eq (by norm_num : 2 ≤ 3) G hσ ha_ne hstab]
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul (N := 3) (p := 1) le_rfl (by norm_num) ha_ne G.γ_pos zero_lt_one
  have hred2 : symmPhiReduced 3 1 G.a G.γ 1 2 < 0 := by
    rw [symmPhiReduced_def, abs_of_pos (by norm_num [G] : 0 < G.a)]
    have hsqrt41 : √(41 / 16 : ℝ) < 13 / 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hrad : (2 : ℝ) ^ 2 / 4 + 1 / 2 + 1 ^ 2 / (4 * 2 ^ 2) + 1 / G.γ = 41 / 16 := by
      norm_num [G]
    have hlin : ((2 * ((3 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) - 1) * 1) / (2 * 2) +
        ((2 * ((1 : ℕ) : ℝ) - 1) * 2) / 2 = 7 / 4 := by norm_num
    have hga : G.a = 17 / 5 := rfl
    linarith
  have hcrit_pos : 0 < symmPhiCritVal 3 1 G.a G.γ 1 := by
    rw [symmPhiCritVal_eq_neg_reduced ha_ne G.γ_pos zero_lt_one htBar_pos hkBar_eq]
    have hle := symmPhiReduced_crit_le (N := 3) (p := 1) le_rfl (by norm_num) G.a
      G.γ_pos zero_lt_one htBar_pos htBar_deriv (by norm_num : (0 : ℝ) < 2)
    linarith
  have hpiv_neg : symmPivotVal 3 G.a G.γ 1 < 0 := by
    rw [symmPivotVal_def]
    linarith
  have hc1 : symmOuterRootCount 3 1 G.a G.γ 1 = 2 := by
    rw [symmOuterRootCount_def]
    simp [hcrit_pos, hpiv_neg]
  have hc2 : symmOuterRootCount 3 2 G.a G.γ 1 = 0 := by
    rw [symmOuterRootCount_def]
    have hnot_lt : ¬ (2 * 2 < 3) := by omega
    have hnot_eq : ¬ (2 * 2 = 3) := by omega
    simp [hnot_lt, hnot_eq, not_lt.mpr hpiv_neg.le]
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), hc1, hc2]
  norm_num

end MultiplicityTheorems

end Papers.arxiv_2606_13087
