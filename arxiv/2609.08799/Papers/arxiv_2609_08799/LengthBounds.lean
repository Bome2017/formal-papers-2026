module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2609_08799.SizeBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Minimizers and Operator-Length Bounds for Conjugate `(m, q)`-ary Partitions

This file formalizes the discrete minimizer characterization of Corollary 3.13(1) and the
operator-length bounds of Corollary 3.14 of Dietz, Flowers, and Lockard (2026), *A study of m-ary
partitions whose conjugates are q-ary* (`arXiv:2609.08799`), together with compiling
counterexamples for the equal-base factor `2` in distinct-base cases `m ≠ q`.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.discreteMinCenter`,
  `Papers.arxiv_2609_08799.ConjAryPartition.discrete_min_iff`,
  `Papers.arxiv_2609_08799.ConjAryPartition.closest_int_minimizes_eq_base`: exact integer
  rounding characterization of discrete minimizers for `s ↦ m^s + q^{p-s} - 1` and equal-base
  recovery (Corollary 3.13(1)).
- `Papers.arxiv_2609_08799.ConjAryPartition.length_ge_ceil_log_max`,
  `Papers.arxiv_2609_08799.ConjAryPartition.length_eq_ceil_log_max_of_size_eq_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.length_le_floor_log_kappa`,
  `Papers.arxiv_2609_08799.ConjAryPartition.length_le_floor_log_two_of_eq`: sharp upper and
  lower bounds on total operator length `p` in terms of `n` (Corollary 3.14).
- `Papers.arxiv_2609_08799.ConjAryPartition.cor_totalOps_counterexample`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor_opBounds_counterexample`: compiling
  counterexamples for `(m, q) = (2, 8)` at `n = 8, p = 3`.

## Source correspondence

- Corollary 3.13 (lines 661–670, discrete minimizer & counterexample):
  `Papers.arxiv_2609_08799.ConjAryPartition.discreteMinCenter`,
  `Papers.arxiv_2609_08799.ConjAryPartition.discrete_min_iff`,
  `Papers.arxiv_2609_08799.ConjAryPartition.closest_int_minimizes_eq_base`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor_totalOps_counterexample`.
- Corollary 3.14 (lines 674–683):
  `Papers.arxiv_2609_08799.ConjAryPartition.length_ge_ceil_log_max`,
  `Papers.arxiv_2609_08799.ConjAryPartition.length_eq_ceil_log_max_of_size_eq_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.length_le_floor_log_kappa`,
  `Papers.arxiv_2609_08799.ConjAryPartition.length_le_floor_log_two_of_eq`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor_opBounds_counterexample`.

## Formalization Notes

- Corollary 3.13(1) (lines 664): when `m ≠ q`, the discrete minimum of `m^s + q^{p-s} - 1` need
  not occur at the closest integer to `p ln q / ln(m q)`, and `n` can fall strictly below
  `2 m^{p ln q / ln(m q)} - 1`. At `(m, q) = (2, 8)` and `p = 3`, `M^3(1)_2` has `n = 8`, whereas
  the closest integer to `9/4` is `2` (`2^2 + 8^1 - 1 = 11`) and `2 · 2^{9/4} - 1 > 8`. The sharp
  real bound replaces `2` by `mqWeightKappa m q ≤ 2` (`= 2` iff `m = q`) and shifts the continuous
  minimizer center to `discreteMinCenter m q p`.
- Corollary 3.14 (lines 677): inheriting `2` from Corollary 3.13(1), the upper bound
  `p ≤ ⌊ ln((n + 1)/2) ln(mq) / (ln m ln q) ⌋` can fail when `m ≠ q`; at `(m, q) = (2, 8)` and
  `n = 8`, `p = 3` exceeds `⌊ ln(9/2) ln 16 / (ln 2 ln 8) ⌋ ≤ 2`. Replacing `2` by
  `mqWeightKappa m q` repairs the upper bound for all `m, q ≥ 2`.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section DiscreteMinimizer

private lemma log_mq_pos {m q : ℝ} (hm : 1 < m) (hq : 1 < q) : 0 < Real.log (m * q) :=
  Real.log_pos (by nlinarith)

/-- Exact center around which integer rounding characterizes the discrete minimizer of
`s ↦ m^s + q^{p-s} - 1` on `[0, p]`. Reduces to `p * log q / log (m * q)` when `m = q`. -/
noncomputable def discreteMinCenter (m q p : ℝ) : ℝ :=
  1 / 2 + (p * Real.log q + Real.log ((q - 1) / (q * (m - 1)))) / Real.log (m * q)

private lemma discrete_min_adjacent_iff {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (p s : ℕ)
    (hs : s ≤ p) :
    (∀ r ∈ Finset.Icc 0 p, m ^ s + q ^ (p - s) - 1 ≤ m ^ r + q ^ (p - r) - 1) ↔
      ((1 ≤ s → m ^ (s - 1) * (m - 1) ≤ q ^ (p - s) * (q - 1)) ∧
        (s < p → q ^ (p - s - 1) * (q - 1) ≤ m ^ s * (m - 1))) := by
  let g : ℕ → ℕ := fun r ↦ m ^ r + q ^ (p - r)
  have h1 : ∀ r, 1 ≤ g r := fun r ↦ le_trans (Nat.one_le_pow _ _ (by omega)) (Nat.le_add_right _ _)
  have hg_iff : (∀ r ∈ Finset.Icc 0 p, m ^ s + q ^ (p - s) - 1 ≤ m ^ r + q ^ (p - r) - 1) ↔
      (∀ r ∈ Finset.Icc 0 p, g s ≤ g r) := by
    refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
    · have := h r hr; have hs1 := h1 s; have hr1 := h1 r; dsimp [g] at *; omega
    · have := h r hr; have hs1 := h1 s; have hr1 := h1 r; dsimp [g] at *; omega
  have hdiff_succ : ∀ r < p, g r ≤ g (r + 1) ↔ q ^ (p - r - 1) * (q - 1) ≤ m ^ r * (m - 1) := by
    intro r hr
    dsimp [g]
    have hmr : m ^ (r + 1) = m ^ r + m ^ r * (m - 1) := by
      rw [pow_succ']; zify [show 1 ≤ m by omega]; ring
    have hpr : q ^ (p - r) = q ^ (p - r - 1) + q ^ (p - r - 1) * (q - 1) := by
      have : p - r = (p - r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
      zify [show 1 ≤ q by omega]; ring
    have hp1 : p - (r + 1) = p - r - 1 := by omega
    rw [hp1, hmr, hpr]
    omega
  have hdiff_pred : 1 ≤ s →
      (g s ≤ g (s - 1) ↔ m ^ (s - 1) * (m - 1) ≤ q ^ (p - s) * (q - 1)) := by
    intro hs1
    dsimp [g]
    have hms : m ^ s = m ^ (s - 1) + m ^ (s - 1) * (m - 1) := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
      zify [show 1 ≤ m by omega]; ring
    have hps : q ^ (p - (s - 1)) = q ^ (p - s) + q ^ (p - s) * (q - 1) := by
      have : p - (s - 1) = (p - s) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
      zify [show 1 ≤ q by omega]; ring
    rw [hms, hps]
    omega
  have hmono_right : ∀ a b, s ≤ a → a ≤ b → b ≤ p →
      (s < p → q ^ (p - s - 1) * (q - 1) ≤ m ^ s * (m - 1)) → g a ≤ g b := by
    intro a b hsa hab hbp hsp
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      by_cases heq : a = b + 1
      · rw [heq]
      · have hab' : a ≤ b := by omega
        have hstep : g b ≤ g (b + 1) := by
          rw [hdiff_succ b (by omega)]
          have hs_b : s ≤ b := by omega
          have hps : p - b - 1 ≤ p - s - 1 := by omega
          have hm_le : m ^ s ≤ m ^ b := Nat.pow_le_pow_right (by omega) hs_b
          have hq_le : q ^ (p - b - 1) ≤ q ^ (p - s - 1) := Nat.pow_le_pow_right (by omega) hps
          calc
            q ^ (p - b - 1) * (q - 1) ≤ q ^ (p - s - 1) * (q - 1) :=
              Nat.mul_le_mul_right _ hq_le
            _ ≤ m ^ s * (m - 1) := hsp (by omega)
            _ ≤ m ^ b * (m - 1) := Nat.mul_le_mul_right _ hm_le
        exact le_trans (ih hab' (by omega)) hstep
  have hmono_left : ∀ r, r ≤ s →
      (1 ≤ s → m ^ (s - 1) * (m - 1) ≤ q ^ (p - s) * (q - 1)) → g s ≤ g r := by
    intro r hrs hpred
    have hd : ∀ k, r + k ≤ s → g (r + k) ≤ g r := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : g (r + k + 1) ≤ g (r + k) := by
          have : m ^ (r + k) * (m - 1) ≤ q ^ (p - (r + k + 1)) * (q - 1) := by
            have hrk : r + k ≤ s - 1 := by omega
            have hps : p - s ≤ p - (r + k + 1) := by omega
            calc
              m ^ (r + k) * (m - 1) ≤ m ^ (s - 1) * (m - 1) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hrk)
              _ ≤ q ^ (p - s) * (q - 1) := hpred (by omega)
              _ ≤ q ^ (p - (r + k + 1)) * (q - 1) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hps)
          have hiff := hdiff_pred (by omega : 1 ≤ s)
          dsimp [g] at hiff ⊢
          have hms : m ^ (r + k + 1) = m ^ (r + k) + m ^ (r + k) * (m - 1) := by
            rw [pow_succ']; zify [show 1 ≤ m by omega]; ring
          have hps : q ^ (p - (r + k)) = q ^ (p - (r + k + 1)) +
              q ^ (p - (r + k + 1)) * (q - 1) := by
            have : p - (r + k) = (p - (r + k + 1)) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
            zify [show 1 ≤ q by omega]; ring
          rw [hms, hps]; omega
        exact le_trans hstep (ih (by omega))
    simpa [Nat.add_sub_cancel' hrs] using hd (s - r) (by omega)
  rw [hg_iff]
  constructor
  · intro h
    refine ⟨fun hs1 ↦ ?_, fun hsp ↦ ?_⟩
    · rw [← hdiff_pred hs1]; exact h (s - 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    · rw [← hdiff_succ s hsp]; exact h (s + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  · rintro ⟨hpred, hsucc⟩ r hr
    rw [Finset.mem_Icc] at hr
    rcases le_total r s with hrs | hsr
    · exact hmono_left r hrs hpred
    · exact hmono_right s r le_rfl hsr hr.2 hsucc

/-- Complete characterization of discrete minimizers for `s ↦ m ^ s + q ^ (p - s) - 1` on `[0, p]`
when `1 ≤ p`: `s` is a minimizer if and only if `|s - discreteMinCenter m q p| ≤ 1 / 2`. -/
theorem discrete_min_iff {m q p s : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hp : 1 ≤ p) (hs : s ≤ p) :
    (∀ r ∈ Finset.Icc 0 p, m ^ s + q ^ (p - s) - 1 ≤ m ^ r + q ^ (p - r) - 1) ↔
      |(s : ℝ) - discreteMinCenter m q p| ≤ 1 / 2 := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm0 : (0 : ℝ) < m := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hq1 : (0 : ℝ) < q - 1 := by linarith
  have hlogmq : 0 < Real.log ((m : ℝ) * q) := log_mq_pos hmR hqR
  have hlogq : 0 < Real.log q := Real.log_pos hqR
  have hlogm : 0 < Real.log m := Real.log_pos hmR
  have hmul : Real.log ((m : ℝ) * q) = Real.log m + Real.log q :=
    Real.log_mul hm0.ne' hq0.ne'
  set c := Real.log (((q : ℝ) - 1) / ((q : ℝ) * ((m : ℝ) - 1)))
  have hratio_pos : 0 < ((q : ℝ) - 1) / ((q : ℝ) * ((m : ℝ) - 1)) := by positivity
  have hc_eq : c = Real.log (q - 1) - Real.log q - Real.log (m - 1) := by
    rw [show c = Real.log (((q : ℝ) - 1) / ((q : ℝ) * ((m : ℝ) - 1))) from rfl,
      Real.log_div hq1.ne' (mul_pos hq0 hm1).ne', Real.log_mul hq0.ne' hm1.ne']
    ring
  have hlow_equiv : (s : ℝ) - 1 / 2 ≤ discreteMinCenter m q p ↔
      (1 ≤ s → m ^ (s - 1) * (m - 1) ≤ q ^ (p - s) * (q - 1)) := by
    dsimp only [discreteMinCenter]
    have hlin : (s : ℝ) - 1 / 2 ≤ 1 / 2 + ((p : ℝ) * Real.log q + c) / Real.log (m * q) ↔
        ((s : ℝ) - 1) * Real.log (m * q) ≤ (p : ℝ) * Real.log q + c := by
      rw [show (s : ℝ) - 1 / 2 ≤ 1 / 2 + ((p : ℝ) * Real.log q + c) / Real.log (m * q) ↔
          (s : ℝ) - 1 ≤ ((p : ℝ) * Real.log q + c) / Real.log (m * q) by
        constructor <;> intro h <;> linarith]
      exact le_div_iff₀ hlogmq
    rw [hlin]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.cast_zero, zero_sub, neg_one_mul]
      have hLHS : -(Real.log ((m : ℝ) * q)) ≤ (p : ℝ) * Real.log q + c := by
        rw [hc_eq, hmul]
        have hqm : Real.log (m - 1) ≤ Real.log m := Real.log_le_log hm1 (by linarith)
        have hpq : (0 : ℝ) ≤ ((p : ℝ) - 1) * Real.log q :=
          mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ p - 1)) hlogq.le
        have hq1_nn : (0 : ℝ) ≤ Real.log (q - 1) := Real.log_nonneg (by linarith)
        linarith
      exact iff_of_true hLHS (fun h ↦ by omega)
    · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
      have hcast_pred : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by exact_mod_cast (by omega : _)
      have hcast_ps : ((p - s : ℕ) : ℝ) = (p : ℝ) - s := by exact_mod_cast (by omega : _)
      have hineq : ((s : ℝ) - 1) * Real.log (m * q) ≤ (p : ℝ) * Real.log q + c ↔
          Real.log ((m : ℝ) ^ (s - 1) * (m - 1)) ≤ Real.log ((q : ℝ) ^ (p - s) * (q - 1)) := by
        rw [Real.log_mul (pow_pos hm0 _).ne' hm1.ne', Real.log_pow,
          Real.log_mul (pow_pos hq0 _).ne' hq1.ne', Real.log_pow, hmul, hcast_pred, hcast_ps,
          hc_eq]
        constructor <;> intro h <;> linarith
      rw [hineq, Real.log_le_log_iff (mul_pos (pow_pos hm0 _) hm1) (mul_pos (pow_pos hq0 _) hq1)]
      have hcL : ((m ^ (s - 1) * (m - 1) : ℕ) : ℝ) = (m : ℝ) ^ (s - 1) * (m - 1) := by
        push_cast [show 1 ≤ m by omega]; rfl
      have hcR : ((q ^ (p - s) * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ (p - s) * (q - 1) := by
        push_cast [show 1 ≤ q by omega]; rfl
      constructor
      · intro h _
        rw [← hcL, ← hcR] at h
        exact_mod_cast h
      · intro h
        rw [← hcL, ← hcR]
        exact_mod_cast h hs1
  have hhi_equiv : discreteMinCenter m q p ≤ (s : ℝ) + 1 / 2 ↔
      (s < p → q ^ (p - s - 1) * (q - 1) ≤ m ^ s * (m - 1)) := by
    dsimp only [discreteMinCenter]
    have hlin : 1 / 2 + ((p : ℝ) * Real.log q + c) / Real.log (m * q) ≤ (s : ℝ) + 1 / 2 ↔
        (p : ℝ) * Real.log q + c ≤ (s : ℝ) * Real.log (m * q) := by
      rw [show 1 / 2 + ((p : ℝ) * Real.log q + c) / Real.log (m * q) ≤ (s : ℝ) + 1 / 2 ↔
          ((p : ℝ) * Real.log q + c) / Real.log (m * q) ≤ (s : ℝ) by
        constructor <;> intro h <;> linarith]
      exact div_le_iff₀ hlogmq
    rw [hlin]
    by_cases hsp : s = p
    · subst hsp
      have hLHS : (s : ℝ) * Real.log q + c ≤ (s : ℝ) * Real.log (m * q) := by
        rw [hc_eq, hmul]
        have hq1_le : Real.log (q - 1) ≤ Real.log q := Real.log_le_log hq1 (by linarith)
        have hm1_nn : (0 : ℝ) ≤ Real.log (m - 1) := Real.log_nonneg (by linarith)
        have hps_nn : (0 : ℝ) ≤ (s : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg _) hlogm.le
        linarith
      exact iff_of_true hLHS (fun h ↦ by omega)
    · have hslt : s < p := lt_of_le_of_ne hs hsp
      have hcast_ps : ((p - s - 1 : ℕ) : ℝ) = (p : ℝ) - s - 1 := by
        exact_mod_cast (by omega : ((p - s - 1 : ℕ) : ℤ) = (p : ℤ) - s - 1)
      have hineq : (p : ℝ) * Real.log q + c ≤ (s : ℝ) * Real.log (m * q) ↔
          Real.log ((q : ℝ) ^ (p - s - 1) * (q - 1)) ≤ Real.log ((m : ℝ) ^ s * (m - 1)) := by
        rw [Real.log_mul (pow_pos hq0 _).ne' hq1.ne', Real.log_pow,
          Real.log_mul (pow_pos hm0 _).ne' hm1.ne', Real.log_pow, hmul, hcast_ps, hc_eq]
        constructor <;> intro h <;> linarith
      rw [hineq, Real.log_le_log_iff (mul_pos (pow_pos hq0 _) hq1) (mul_pos (pow_pos hm0 _) hm1)]
      have hcL : ((q ^ (p - s - 1) * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ (p - s - 1) * (q - 1) := by
        push_cast [show 1 ≤ q by omega]; rfl
      have hcR : ((m ^ s * (m - 1) : ℕ) : ℝ) = (m : ℝ) ^ s * (m - 1) := by
        push_cast [show 1 ≤ m by omega]; rfl
      constructor
      · intro h _
        rw [← hcL, ← hcR] at h
        exact_mod_cast h
      · intro h
        rw [← hcL, ← hcR]
        exact_mod_cast h hslt
  rw [discrete_min_adjacent_iff hm hq p s hs, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hlow := hlow_equiv.mpr h1
    have hhi := hhi_equiv.mpr h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hlow_equiv.mp (by linarith), hhi_equiv.mp (by linarith)⟩

/-- Equal-base specialization of Corollary 3.13(1): when `m = q ≥ 2`, `discreteMinCenter m m p`
equals `p * log m / log (m * m) = p / 2`, every closest integer `s ≤ p` minimizes
`r ↦ m ^ r + m ^ (p - r) - 1`, and every length-`p` partition satisfies
`2 * m ^ (p * log m / log (m * m)) - 1 ≤ μ.size`. -/
theorem closest_int_minimizes_eq_base {m p s : ℕ} (hm : 2 ≤ m) (hp : 1 ≤ p) (hs : s ≤ p)
    (hclose : |(s : ℝ) - (p : ℝ) * Real.log m / Real.log (m * m)| ≤ 1 / 2) :
    (∀ r ∈ Finset.Icc 0 p, m ^ s + m ^ (p - s) - 1 ≤ m ^ r + m ^ (p - r) - 1) ∧
      (∀ (ops : List RMOp), ops.length = p →
        2 * (m : ℝ) ^ ((p : ℝ) * Real.log m / Real.log (m * m)) - 1 ≤
          ((applyRM hm hm ops (trivial m m)).size : ℝ)) := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hlogm : 0 < Real.log m := Real.log_pos hmR
  have hmul : Real.log ((m : ℝ) * m) = 2 * Real.log m := by
    rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hcenter : discreteMinCenter m m p = (p : ℝ) * Real.log m / Real.log (m * m) := by
    dsimp only [discreteMinCenter]
    have hq0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hdiv : ((m : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) = (m : ℝ)⁻¹ := by
      field_simp [hq0, hm1]
    rw [hdiv, Real.log_inv, hmul]
    field_simp [hlogm.ne']
    ring
  refine ⟨(discrete_min_iff hm hm hp hs).mpr (hcenter ▸ hclose), fun ops hlen ↦ ?_⟩
  have hbound := size_ge_kappa_sub_one_of_length hm hm ops
  rwa [mqWeightKappa_diag hmR, hlen] at hbound

/-- Erratum counterexample for Corollary 3.13(1): when `(m, q) = (2, 8)` and `p = 3`, `M^3 (1)_2`
partitions `n = 8`, yet the unique closest integer to `3 * log 8 / log 16 = 9/4` is `s = 2` (giving
`2^2 + 8^1 - 1 = 11 > 8`), and `8 < 2 * 2 ^ (3 * log 8 / log 16) - 1`. -/
theorem cor_totalOps_counterexample :
    let ops : List RMOp := [.M, .M, .M]
    let μ := applyRM (m := 2) (q := 8) (by omega) (by omega) ops (trivial 2 8)
    let s₀ : ℝ := (ops.length : ℝ) * Real.log 8 / Real.log (2 * 8)
    ops.length = 3 ∧ μ.size = 8 ∧
      (∀ z : ℤ, z ≠ 2 → |2 - s₀| < |(z : ℝ) - s₀|) ∧
      8 < 2 ^ 2 + 8 ^ (3 - 2) - 1 ∧
      (μ.size : ℝ) < 2 * (2 : ℝ) ^ s₀ - 1 := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log (2 * 8) = 4 * Real.log 2 := by
    rw [show (2 : ℝ) * 8 = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hs₀ : (([RMOp.M, .M, .M] : List RMOp).length : ℝ) * Real.log 8 / Real.log (2 * 8) =
      (9 / 4 : ℝ) := by
    simp only [List.length_cons, List.length_nil]
    rw [h8, h16]
    field_simp [hlog2.ne']
    norm_num
  have hμ : (applyRM (m := 2) (q := 8) (by omega) (by omega) [.M, .M, .M] (trivial 2 8)).size =
      8 := by
    simpa using size_blocks_min_word (m := 2) (q := 8) (by omega) (by omega) 3 0
  have hlt : (8 : ℝ) < 2 * (2 : ℝ) ^ (9 / 4 : ℝ) - 1 := by
    have hpow4 : ((9 / 8 : ℝ) ^ 4 : ℝ) < (2 : ℝ) := by norm_num
    have hroot : (9 / 8 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_lt_rpow (by norm_num) hpow4 (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast (9 / 8 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
      simpa using h
    have h94 : (2 : ℝ) ^ (9 / 4 : ℝ) = 4 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (9 / 4 : ℝ) = (2 : ℕ) + 1 / 4 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_natCast]
      norm_num
    linarith
  refine ⟨rfl, hμ, fun z hz ↦ ?_, by decide, ?_⟩
  · rw [hs₀]
    rcases le_or_gt z 1 with hz1 | hz2
    · have hzR : (z : ℝ) ≤ 1 := by exact_mod_cast hz1
      rw [abs_of_neg (by norm_num), abs_of_neg (by linarith)]
      linarith
    · have hz3 : 3 ≤ z := by omega
      have hzR : (3 : ℝ) ≤ z := by exact_mod_cast hz3
      rw [abs_of_neg (by norm_num), abs_of_nonneg (by linarith)]
      linarith
  · rw [hμ, hs₀]; exact_mod_cast hlt

end DiscreteMinimizer

section OperatorLengthBounds

/-- Corollary 3.14 (lower bound): any `(R, M)` sequence generating `μ` satisfies
`Nat.ceil (log μ.size / log (max m q)) ≤ ops.length` (and `Int.ceil`). -/
theorem length_ge_ceil_log_max {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    Nat.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) / Real.log (max m q)) ≤
        ops.length ∧
      Int.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) / Real.log (max m q)) ≤
        (ops.length : ℤ) := by
  have hmx : (1 : ℝ) < max (m : ℝ) q := by
    have : (2 : ℝ) ≤ max (m : ℝ) q := le_trans (by exact_mod_cast hm) (le_max_left _ _)
    linarith
  have hlogmx : 0 < Real.log (max (m : ℝ) q) := Real.log_pos hmx
  have hsz_pos : (0 : ℝ) < (applyRM hm hq ops (trivial m q)).size := by
    exact_mod_cast (applyRM hm hq ops (trivial m q)).size_pos
  have hle : ((applyRM hm hq ops (trivial m q)).size : ℝ) ≤
      ((max (m : ℝ) q) ^ ops.length : ℝ) := by
    have h := size_le_max_pow_length hm hq ops
    exact_mod_cast h
  have hdiv : Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) / Real.log (max (m : ℝ) q) ≤
      ops.length := by
    rw [div_le_iff₀ hlogmx]
    calc
      Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ)
          ≤ Real.log ((max (m : ℝ) q) ^ ops.length) := Real.log_le_log hsz_pos hle
      _ = (ops.length : ℝ) * Real.log (max (m : ℝ) q) := Real.log_pow _ _
  have hnat : Nat.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) /
      Real.log (max (m : ℝ) q)) ≤ ops.length := Nat.ceil_le.mpr hdiv
  have hint : Int.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) /
      Real.log (max (m : ℝ) q)) ≤ (ops.length : ℤ) :=
    Int.ceil_le.mpr (by exact_mod_cast hdiv)
  simpa [Nat.cast_max] using And.intro hnat hint

/-- Corollary 3.14 (left-hand equality): when `n = (max m q) ^ p`, equality in the lower bound
holds for `M^p (1)_m` (when `q ≤ m`) and `R^p (1)_m` (when `m ≤ q`). -/
theorem length_eq_ceil_log_max_of_size_eq_pow {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (p : ℕ) :
    (q ≤ m → let ops := List.replicate p RMOp.M
      (applyRM hm hq ops (trivial m q)).size = (max m q) ^ p ∧
        Nat.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) / Real.log (max m q)) =
          ops.length) ∧
    (m ≤ q → let ops := List.replicate p RMOp.R
      (applyRM hm hq ops (trivial m q)).size = (max m q) ^ p ∧
        Nat.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) / Real.log (max m q)) =
          ops.length) := by
  have hstep : ∀ (ops : List RMOp), ops.length = p →
      (applyRM hm hq ops (trivial m q)).size = (max m q) ^ p →
      Nat.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) / Real.log (max m q)) =
        ops.length := by
    intro ops hlen hsz
    have hmx : (1 : ℝ) < max (m : ℝ) q := by
      have : (2 : ℝ) ≤ max (m : ℝ) q := le_trans (by exact_mod_cast hm) (le_max_left _ _)
      linarith
    have hlogmx : 0 < Real.log (max (m : ℝ) q) := Real.log_pos hmx
    have hceil_eq : Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) /
        Real.log (max (m : ℝ) q) = ops.length := by
      rw [hsz, ← hlen]
      have hcast : (((max m q) ^ ops.length : ℕ) : ℝ) = (max (m : ℝ) q) ^ ops.length := by
        push_cast; rfl
      rw [hcast, Real.log_pow, mul_div_cancel_right₀ _ hlogmx.ne']
    have hce : Nat.ceil (Real.log ((applyRM hm hq ops (trivial m q)).size : ℝ) /
        Real.log (max (m : ℝ) q)) = ops.length := by
      rw [hceil_eq, Nat.ceil_natCast]
    simpa [Nat.cast_max] using hce
  refine ⟨fun hqm ↦ ?_, fun hmq ↦ ?_⟩
  · have hsz : (applyRM hm hq (List.replicate p .M) (trivial m q)).size = (max m q) ^ p := by
      simpa [max_eq_left hqm] using size_blocks_max_word hm hq p 0
    exact ⟨hsz, hstep (List.replicate p .M) (List.length_replicate) hsz⟩
  · have hsz : (applyRM hm hq (List.replicate p .R) (trivial m q)).size = (max m q) ^ p := by
      simpa [max_eq_right hmq] using size_blocks_max_word hm hq 0 p
    exact ⟨hsz, hstep (List.replicate p .R) (List.length_replicate) hsz⟩

/-- Corollary 3.14 (repaired upper bound): for every `m, q ≥ 2` and every operator sequence `ops`,
`ops.length ≤ ⌊ ln((n + 1) / κ(m, q)) ln(mq) / (ln m ln q) ⌋`. -/
theorem length_le_floor_log_kappa {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    let n : ℝ := (applyRM hm hq ops (trivial m q)).size
    let ub : ℝ := Real.log ((n + 1) / mqWeightKappa m q) * Real.log (m * q) /
      (Real.log m * Real.log q)
    ops.length ≤ Nat.floor ub ∧ (ops.length : ℤ) ≤ Int.floor ub := by
  dsimp only
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogm : 0 < Real.log m := Real.log_pos hmR
  have hlogq : 0 < Real.log q := Real.log_pos hqR
  have hlogmq : 0 < Real.log ((m : ℝ) * q) := log_mq_pos hmR hqR
  have hkap : 0 < mqWeightKappa m q := mqWeightKappa_pos hmR hqR
  have hpow_pos : 0 < (m : ℝ) ^ ((ops.length : ℝ) * Real.log q / Real.log (m * q)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hge := size_ge_kappa_sub_one_of_length hm hq ops
  have hdiv : (m : ℝ) ^ ((ops.length : ℝ) * Real.log q / Real.log (m * q)) ≤
      (((applyRM hm hq ops (trivial m q)).size : ℝ) + 1) / mqWeightKappa m q := by
    rw [le_div_iff₀ hkap]; linarith
  have hlog_le : (ops.length : ℝ) * Real.log q / Real.log (m * q) * Real.log m ≤
      Real.log ((((applyRM hm hq ops (trivial m q)).size : ℝ) + 1) / mqWeightKappa m q) := by
    rw [← Real.log_rpow (by linarith : (0 : ℝ) < m)]
    exact Real.log_le_log hpow_pos hdiv
  have hle_ub : (ops.length : ℝ) ≤
      Real.log ((((applyRM hm hq ops (trivial m q)).size : ℝ) + 1) / mqWeightKappa m q) *
        Real.log (m * q) / (Real.log m * Real.log q) := by
    rw [le_div_iff₀ (mul_pos hlogm hlogq)]
    calc
      (ops.length : ℝ) * (Real.log m * Real.log q)
          = ((ops.length : ℝ) * Real.log q / Real.log (m * q) * Real.log m) * Real.log (m * q) := by
            field_simp [hlogmq.ne']
      _ ≤ Real.log ((((applyRM hm hq ops (trivial m q)).size : ℝ) + 1) / mqWeightKappa m q) *
          Real.log (m * q) := mul_le_mul_of_nonneg_right hlog_le hlogmq.le
  exact ⟨Nat.le_floor hle_ub, Int.le_floor.mpr hle_ub⟩

/-- Equal-base recovery of Corollary 3.14: when `m = q ≥ 2`, the repaired upper bound reduces to
`⌊ ln((n + 1)/2) ln(m^2) / (ln m)^2 ⌋`. -/
theorem length_le_floor_log_two_of_eq {m : ℕ} (hm : 2 ≤ m) (ops : List RMOp) :
    let n : ℝ := (applyRM hm hm ops (trivial m m)).size
    let ub : ℝ := Real.log ((n + 1) / 2) * Real.log (m * m) / (Real.log m * Real.log m)
    ops.length ≤ Nat.floor ub ∧ (ops.length : ℤ) ≤ Int.floor ub := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h := length_le_floor_log_kappa hm hm ops
  simpa [mqWeightKappa_diag hmR] using h

/-- Erratum counterexample for Corollary 3.14: for `(m, q) = (2, 8)` and `ops = [M, M, M]`
(`n = 8, p = 3`), the paper's stated upper bound evaluates strictly below `3` (`Int.floor < 3`),
so `p ≤ ⌊ ln((n + 1)/2) ln(mq) / (ln m ln q) ⌋` fails. -/
theorem cor_opBounds_counterexample :
    let ops : List RMOp := [.M, .M, .M]
    let μ := applyRM (m := 2) (q := 8) (by omega) (by omega) ops (trivial 2 8)
    let ub : ℝ := Real.log ((μ.size + 1 : ℝ) / 2) * Real.log (2 * 8) /
      (Real.log 2 * Real.log 8)
    μ.size = 8 ∧ ops.length = 3 ∧ Int.floor ub < (ops.length : ℤ) ∧
      Nat.floor ub < ops.length := by
  dsimp only
  have hμ : (applyRM (m := 2) (q := 8) (by omega) (by omega) [.M, .M, .M] (trivial 2 8)).size =
      8 := by
    simpa using size_blocks_min_word (m := 2) (q := 8) (by omega) (by omega) 3 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log (2 * 8) = 4 * Real.log 2 := by
    rw [show (2 : ℝ) * 8 = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hub_lt : Real.log ((((applyRM (m := 2) (q := 8) (by omega) (by omega) [.M, .M, .M]
      (trivial 2 8)).size : ℝ) + 1) / 2) * Real.log (2 * 8) / (Real.log 2 * Real.log 8) < 3 := by
    rw [hμ, h8, h16]
    have hsimp : Real.log (((8 : ℕ) + 1 : ℝ) / 2) * (4 * Real.log 2) /
        (Real.log 2 * (3 * Real.log 2)) = 4 * Real.log (9 / 2) / (3 * Real.log 2) := by
      have h92 : (((8 : ℕ) : ℝ) + 1) / 2 = 9 / 2 := by norm_num
      rw [h92]; field_simp [hlog2.ne']
    rw [hsimp, div_lt_iff₀ (by positivity)]
    have hpow : ((9 / 2 : ℝ) ^ (4 : ℕ)) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hnat : Nat.floor (Real.log ((((applyRM (m := 2) (q := 8) (by omega) (by omega)
      [.M, .M, .M] (trivial 2 8)).size : ℝ) + 1) / 2) * Real.log (2 * 8) /
      (Real.log 2 * Real.log 8)) < 3 :=
    Nat.floor_lt' (by norm_num) |>.mpr hub_lt
  have hint : Int.floor (Real.log ((((applyRM (m := 2) (q := 8) (by omega) (by omega)
      [.M, .M, .M] (trivial 2 8)).size : ℝ) + 1) / 2) * Real.log (2 * 8) /
      (Real.log 2 * Real.log 8)) < 3 :=
    Int.floor_lt.mpr (by exact_mod_cast hub_lt)
  exact ⟨hμ, rfl, hint, hnat⟩

end OperatorLengthBounds

end Papers.arxiv_2609_08799.ConjAryPartition
