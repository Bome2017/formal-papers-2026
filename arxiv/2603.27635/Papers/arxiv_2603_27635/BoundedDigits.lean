module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea Catalina Chitu, Gabriela Ileana
   Sebe, Dan Lascu, "Sharp Hausdorff Dimension Bounds for Sets with Bounded and Growing Digits
   in $N$-expansions", arXiv:2603.27635, https://arxiv.org/abs/2603.27635. Original paper
   Copyright © 2026 Andreea Catalina Chitu, Gabriela Ileana Sebe, Dan Lascu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_27635.DistributionCovering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Hausdorff Dimension Bounds for Sets with Bounded Digits in $N$-Expansions

This module formalizes Section 4.2 and Theorem 1.1 of `arXiv:2603.27635`:

- **Theorem 4.4**: lower bound for `dimH (boundedDigitsSet N M)`
  when `1 ≤ N` and `2 * N + 1 < M`, proved via the telescoping denominator sum (4.4) and
  Lemma 4.2 (`le_dimH_boundedDigitsSet_of_sum_rpow_ge`).
- **Theorem 4.5**: upper bound for `dimH (boundedDigitsSet N M)`
  when `1 ≤ N` and `N < M`, proved via Eq. (4.7) and Lemma 4.3
  (`dimH_boundedDigitsSet_le_of_sum_rpow_le`).
- **Corollary 4.6 / Theorem 1.1**: combined generalized Jarník-type
  two-sided bounds on `dimH (boundedDigitsSet N M)`.

## Main declarations

- `lower_bound_dimH_boundedDigitsSet` (Theorem 4.4)
- `upper_bound_dimH_boundedDigitsSet` (Theorem 4.5)
- `dimH_boundedDigitsSet_bounds` (Theorem 1.1 / Corollary 4.6)

## Source correspondence

- Section 4.2, Eqs. (4.4) and (4.7) (lines 621–628, 700–702):
  `telescoping_sum_nExpansionDen_inv`.
- Section 4.2, Theorem 4.4 (lines 596–681):
  `lower_bound_dimH_boundedDigitsSet`.
- Section 4.2, Theorem 4.5 (lines 684–752):
  `upper_bound_dimH_boundedDigitsSet`.
- Section 1, Theorem 1.1 (lines 93–103) and Section 4.2, Corollary 4.6
  (lines 754–757): `dimH_boundedDigitsSet_bounds`.
-/

public section

namespace Papers.arxiv_2603_27635

open scoped ENNReal

/-! ### Telescoping sum over child denominators (Eqs. (4.4) and (4.7)) -/

private lemma telescoping_sum_inv_mul_succ {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {N M : ℕ}
    (hNM : N ≤ M) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc N M,
        (1 : ℝ) / (((k : ℝ) * a + b) * (((k : ℝ) + 1) * a + b)) =
      (1 / a) * (1 / ((N : ℝ) * a + b) - 1 / (((M : ℝ) + 1) * a + b)) := by
  have hterm : ∀ k ∈ Finset.Icc N M,
      (1 : ℝ) / (((k : ℝ) * a + b) * (((k : ℝ) + 1) * a + b)) =
        (1 / a) * (1 / ((k : ℝ) * a + b) - 1 / (((k : ℝ) + 1) * a + b)) := by
    intro k hk
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := hN.trans (Finset.mem_Icc.mp hk).1
      exact_mod_cast this
    have hd1 : 0 < (k : ℝ) * a + b := by positivity
    have hd2 : 0 < ((k : ℝ) + 1) * a + b := by positivity
    field_simp [ha.ne', hd1.ne', hd2.ne']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  clear hterm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc N (N + (m + 1)) =
        insert (N + (m + 1)) (Finset.Icc N (N + m)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + (m + 1) ∉ Finset.Icc N (N + m) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih (by omega)]
    push_cast
    ring

private lemma snoc_den_eq {N n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionDen N (extendWord (Fin.snoc w k)) (n + 1) =
      k * nExpansionDen N (extendWord w) n + N * nExpansionDenAux N (extendWord w) n := by
  have hcongr_den : nExpansionDen N (extendWord (Fin.snoc w k)) n =
      nExpansionDen N (extendWord w) n :=
    nExpansionDen_congr (fun i hi ↦ by
      rw [extendWord_of_lt _ (Nat.lt_succ_of_lt hi), extendWord_of_lt _ hi]
      have hcast : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc])
  have hcongr_aux : nExpansionDenAux N (extendWord (Fin.snoc w k)) n =
      nExpansionDenAux N (extendWord w) n :=
    nExpansionDenAux_congr (fun i hi ↦ by
      have hi' : i < n := by omega
      rw [extendWord_of_lt _ (Nat.lt_succ_of_lt hi'), extendWord_of_lt _ hi']
      have hcast : (⟨i, Nat.lt_succ_of_lt hi'⟩ : Fin (n + 1)) = (⟨i, hi'⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc])
  have hlast : extendWord (Fin.snoc w k) n = k := by
    rw [extendWord_of_lt _ (Nat.lt_succ_self n)]
    have hl : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [hl, Fin.snoc_last]
  rw [nExpansionDen_succ_eq_aux, hlast, hcongr_den, hcongr_aux]

private lemma snoc_denAux_eq {N n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    nExpansionDenAux N (extendWord (Fin.snoc w k)) (n + 1) =
      nExpansionDen N (extendWord w) n := by
  rw [nExpansionDenAux_succ]
  exact nExpansionDen_congr (fun i hi ↦ by
    rw [extendWord_of_lt _ (Nat.lt_succ_of_lt hi), extendWord_of_lt _ hi]
    have hcast : (⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc])

private lemma snoc_ge_all {N n : ℕ} {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) {k : ℕ} (hk : N ≤ k) :
    ∀ i : Fin (n + 1), N ≤ (Fin.snoc w k : Fin (n + 1) → ℕ) i := by
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hk
  · simpa [Fin.snoc_castSucc] using hw j

/-- Telescoping denominator identity: for `1 ≤ N ≤ M` and any admissible word `w : Fin n → ℕ`,
letting `q = q_n(w)` and `q' = q_{n-1}(w)`,
`∑_{k=N}^M 1 / ((k q + N q') ((k + 1) q + N q'))` equals
`(1 / (N q (q + q'))) * (1 - N (q + q') / ((M + 1) q + N q'))`. -/
private lemma telescoping_sum_nExpansionDen_inv {N M n : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {w : Fin n → ℕ} (hw : ∀ i, N ≤ w i) :
    ∑ k ∈ Finset.Icc N M,
        (1 : ℝ) /
          (((k : ℝ) * (nExpansionDen N (extendWord w) n : ℝ) +
              (N : ℝ) * (nExpansionDenAux N (extendWord w) n : ℝ)) *
            (((k : ℝ) + 1) * (nExpansionDen N (extendWord w) n : ℝ) +
              (N : ℝ) * (nExpansionDenAux N (extendWord w) n : ℝ))) =
      (1 / ((N : ℝ) * (nExpansionDen N (extendWord w) n : ℝ) *
          ((nExpansionDen N (extendWord w) n : ℝ) +
            (nExpansionDenAux N (extendWord w) n : ℝ)))) *
        (1 - (N : ℝ) * ((nExpansionDen N (extendWord w) n : ℝ) +
            (nExpansionDenAux N (extendWord w) n : ℝ)) /
          (((M : ℝ) + 1) * (nExpansionDen N (extendWord w) n : ℝ) +
            (N : ℝ) * (nExpansionDenAux N (extendWord w) n : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq_nat : 0 < nExpansionDen N (extendWord w) n :=
    nExpansionDen_pos (fun i hi ↦ hN.trans (by simpa [hi] using hw ⟨i, hi⟩))
  have hq_pos : (0 : ℝ) < (nExpansionDen N (extendWord w) n : ℝ) := Nat.cast_pos.mpr hq_nat
  have hq'_nn : (0 : ℝ) ≤ (nExpansionDenAux N (extendWord w) n : ℝ) := Nat.cast_nonneg _
  have htel := telescoping_sum_inv_mul_succ hq_pos (mul_nonneg hN_pos.le hq'_nn) hNM hN
  rw [htel]
  set q : ℝ := (nExpansionDen N (extendWord w) n : ℝ)
  set q' : ℝ := (nExpansionDenAux N (extendWord w) n : ℝ)
  have hqq'_pos : 0 < q + q' := by linarith
  have hden1 : 0 < (N : ℝ) * q + (N : ℝ) * q' := by positivity
  have hden2 : 0 < ((M : ℝ) + 1) * q + (N : ℝ) * q' := by positivity
  field_simp [hN_pos.ne', hq_pos.ne', hqq'_pos.ne', hden1.ne', hden2.ne']

private lemma rpow_inv_mul_eq {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b) ^ (-s) = (a ^ (1 - s) * b ^ (1 - s)) / (a * b) := by
  have h1 : a ^ (1 - s) = a * a ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
  have h2 : b ^ (1 - s) = b * b ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_one]
  rw [Real.mul_rpow ha.le hb.le, h1, h2]
  field_simp [ha.ne', hb.ne']

/-! ### Lower Bound for Bounded Digits -/

/-- Lower bound for bounded digits: for any integers `N ≥ 1` and `M > 2 * N + 1`,
`ENNReal.ofReal (1 - 2 * (N + 1) / ((M + 1) * Real.log (N + 1))) ≤ dimH (boundedDigitsSet N M)`. -/
theorem lower_bound_dimH_boundedDigitsSet {N M : ℕ} (hN : 1 ≤ N) (hM : 2 * N + 1 < M) :
    ENNReal.ofReal (1 - 2 * ((N : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((N : ℝ) + 1))) ≤
      dimH (boundedDigitsSet N M) := by
  set s : ℝ := 1 - 2 * ((N : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((N : ℝ) + 1))
  by_cases hs0 : s ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hs0]
    exact bot_le
  push Not at hs0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1_gt : (1 : ℝ) < (N : ℝ) + 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos hN1_gt
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hs_lt_one : s < 1 := by
    have hpos : 0 < 2 * ((N : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((N : ℝ) + 1)) := by positivity
    linarith
  have h1s_pos : 0 < 1 - s := by linarith
  have hNM : N ≤ M := by omega
  refine le_dimH_boundedDigitsSet_of_sum_rpow_ge hN hNM ⟨hs0, hs_lt_one⟩ fun n w hw ↦ ?_
  have hw_ge : ∀ i, N ≤ w i := fun i ↦ (hw i).1
  have hq_nat : 0 < nExpansionDen N (extendWord w) n :=
    nExpansionDen_pos (fun i hi ↦ hN.trans (by simpa [hi] using hw_ge ⟨i, hi⟩))
  have hNq'_nat : N * nExpansionDenAux N (extendWord w) n ≤ nExpansionDen N (extendWord w) n :=
    mul_nExpansionDenAux_le_den (fun i hi ↦ by simpa [hi] using hw_ge ⟨i, hi⟩)
  set q : ℝ := (nExpansionDen N (extendWord w) n : ℝ) with hq_def
  set q' : ℝ := (nExpansionDenAux N (extendWord w) n : ℝ) with hq'_def
  have hq_pos : 0 < q := Nat.cast_pos.mpr hq_nat
  have hq'_nn : 0 ≤ q' := Nat.cast_nonneg _
  have hqq'_pos : 0 < q + q' := by linarith
  have hNq'_le_q : (N : ℝ) * q' ≤ q := by
    rw [hq_def, hq'_def]; exact_mod_cast hNq'_nat
  -- Express parent and child diameters via Proposition 3.3(i).
  have hpar : Metric.diam (fundamentalInterval N w) ^ s =
      ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s) := by
    rw [diam_fundamentalInterval hN hw_ge, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hq_pos.le hqq'_pos.le]
  have hchild : ∀ k ∈ Finset.Icc N M,
      Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s =
        ((N : ℝ) ^ (n + 1)) ^ s *
          (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) ^ (-s) := by
    intro k hk
    have hkN : N ≤ k := (Finset.mem_Icc.mp hk).1
    rw [diam_fundamentalInterval hN (snoc_ge_all hw_ge hkN)]
    have hd1 : (nExpansionDen N (extendWord (Fin.snoc w k)) (n + 1) : ℝ) =
        (k : ℝ) * q + (N : ℝ) * q' := by
      rw [hq_def, hq'_def]; exact_mod_cast snoc_den_eq (N := N) w k
    have hd2 : (nExpansionDenAux N (extendWord (Fin.snoc w k)) (n + 1) : ℝ) = q := by
      rw [hq_def]; exact_mod_cast snoc_denAux_eq (N := N) w k
    rw [hd1, hd2]
    have hsum_eq : (k : ℝ) * q + (N : ℝ) * q' + q = ((k : ℝ) + 1) * q + (N : ℝ) * q' := by ring
    rw [hsum_eq, Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [hpar, Finset.sum_congr rfl hchild, ← Finset.mul_sum]
  -- Lower bound each term using the telescoping identity (4.4).
  have hA_pos : 0 < (N : ℝ) * (q + q') := by positivity
  have hB_pos : 0 < ((N : ℝ) + 1) * q := by positivity
  have hsum_lb :
      ((N : ℝ) * (q + q')) ^ (1 - s) * (((N : ℝ) + 1) * q) ^ (1 - s) *
        (∑ k ∈ Finset.Icc N M,
          (1 : ℝ) / (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q'))) ≤
      ∑ k ∈ Finset.Icc N M,
        (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hN_pos hkN
    have h1_pos : 0 < (k : ℝ) * q + (N : ℝ) * q' := by positivity
    have h2_pos : 0 < ((k : ℝ) + 1) * q + (N : ℝ) * q' := by positivity
    rw [rpow_inv_mul_eq h1_pos h2_pos, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hge1 : (N : ℝ) * (q + q') ≤ (k : ℝ) * q + (N : ℝ) * q' := by nlinarith
    have hge2 : ((N : ℝ) + 1) * q ≤ ((k : ℝ) + 1) * q + (N : ℝ) * q' := by nlinarith
    exact mul_le_mul (Real.rpow_le_rpow hA_pos.le hge1 h1s_pos.le)
      (Real.rpow_le_rpow hB_pos.le hge2 h1s_pos.le) (by positivity) (by positivity)
  -- Substitute the telescoping identity (4.4).
  have htel :
      ∑ k ∈ Finset.Icc N M,
          (1 : ℝ) / (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) =
        (1 / ((N : ℝ) * q * (q + q'))) *
          (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q')) :=
    telescoping_sum_nExpansionDen_inv hN hNM hw_ge
  -- Simplify the prefactor to `(N + 1)^(1 - s) / (N^s * q^s * (q + q')^s)`.
  have hpref :
      ((N : ℝ) * (q + q')) ^ (1 - s) * (((N : ℝ) + 1) * q) ^ (1 - s) *
        (1 / ((N : ℝ) * q * (q + q'))) =
      ((N : ℝ) + 1) ^ (1 - s) / ((N : ℝ) ^ s * q ^ s * (q + q') ^ s) := by
    rw [Real.mul_rpow hN_pos.le hqq'_pos.le, Real.mul_rpow (by positivity) hq_pos.le]
    have hNs : (N : ℝ) ^ (1 - s) * (N : ℝ) ^ s = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    have hqs : q ^ (1 - s) * q ^ s = q := by
      rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
    have hqqs : (q + q') ^ (1 - s) * (q + q') ^ s = q + q' := by
      rw [← Real.rpow_add hqq'_pos, sub_add_cancel, Real.rpow_one]
    have hden_ne : (N : ℝ) ^ s * q ^ s * (q + q') ^ s ≠ 0 := by positivity
    have hden2_ne : (N : ℝ) * q * (q + q') ≠ 0 := by positivity
    rw [mul_one_div, div_eq_div_iff hden2_ne hden_ne]
    calc ((N : ℝ) ^ (1 - s) * (q + q') ^ (1 - s)) * (((N : ℝ) + 1) ^ (1 - s) * q ^ (1 - s)) *
            ((N : ℝ) ^ s * q ^ s * (q + q') ^ s)
        = ((N : ℝ) + 1) ^ (1 - s) * (((N : ℝ) ^ (1 - s) * (N : ℝ) ^ s) *
            (q ^ (1 - s) * q ^ s) * ((q + q') ^ (1 - s) * (q + q') ^ s)) := by ring
      _ = ((N : ℝ) + 1) ^ (1 - s) * ((N : ℝ) * q * (q + q')) := by rw [hNs, hqs, hqqs]
  -- Bound the bracketed factor using `N * q' ≤ q`.
  have hfrac_le :
      (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q') ≤ ((N : ℝ) + 1) / ((M : ℝ) + 1) := by
    have hnum_le : (N : ℝ) * (q + q') ≤ ((N : ℝ) + 1) * q := by linarith
    have hden_ge : ((M : ℝ) + 1) * q ≤ ((M : ℝ) + 1) * q + (N : ℝ) * q' := by nlinarith
    calc (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q')
        ≤ (((N : ℝ) + 1) * q) / (((M : ℝ) + 1) * q) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = ((N : ℝ) + 1) / ((M : ℝ) + 1) := mul_div_mul_right _ _ hq_pos.ne'
  -- Verify key inequality (4.5): `(N + 1)^(1 - s) * (1 - (N + 1)/(M + 1)) ≥ 1`.
  set x : ℝ := ((N : ℝ) + 1) / ((M : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hx_le_half : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ hM1_pos (by norm_num)]
    have hM_real : (2 * N + 2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * N + 2 ≤ M by omega)
    linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hkey : 1 ≤ ((N : ℝ) + 1) ^ (1 - s) * (1 - x) := by
    have h1s_eq : 1 - s = 2 * x / Real.log ((N : ℝ) + 1) := by
      dsimp [s, x]
      field_simp [hM1_pos.ne', hlog_pos.ne']
      ring
    have hrpow_eq : ((N : ℝ) + 1) ^ (1 - s) = Real.exp (2 * x) := by
      rw [Real.rpow_def_of_pos (by linarith), h1s_eq]
      congr 1
      field_simp [hlog_pos.ne']
    rw [hrpow_eq]
    have hexp_ge : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have hprod_ge : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
    exact hprod_ge.trans (mul_le_mul_of_nonneg_right hexp_ge h1mx_pos.le)
  have hbracket_ge :
      1 - x ≤ 1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q') := by
    dsimp [x]; linarith
  have hpow_succ : ((N : ℝ) ^ (n + 1)) ^ s = ((N : ℝ) ^ n) ^ s * (N : ℝ) ^ s := by
    rw [pow_succ, Real.mul_rpow (by positivity) hN_pos.le]
  calc ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s)
      = ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s) * 1 := by ring
    _ ≤ ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s) *
          (((N : ℝ) + 1) ^ (1 - s) * (1 - x)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s) *
          (((N : ℝ) + 1) ^ (1 - s) *
            (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q'))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hbracket_ge (by positivity)
    _ = ((N : ℝ) ^ (n + 1)) ^ s *
          ((((N : ℝ) + 1) ^ (1 - s) / ((N : ℝ) ^ s * q ^ s * (q + q') ^ s)) *
            (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q'))) := by
        rw [hpow_succ]
        have hNs_ne : (N : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hN_pos s).ne'
        have hqs_ne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq_pos s).ne'
        have hqqs_ne : (q + q') ^ s ≠ 0 := (Real.rpow_pos_of_pos hqq'_pos s).ne'
        field_simp [hNs_ne, hqs_ne, hqqs_ne]
    _ = ((N : ℝ) ^ (n + 1)) ^ s *
          (((N : ℝ) * (q + q')) ^ (1 - s) * (((N : ℝ) + 1) * q) ^ (1 - s) *
            (∑ k ∈ Finset.Icc N M,
              (1 : ℝ) / (((k : ℝ) * q + (N : ℝ) * q') *
                (((k : ℝ) + 1) * q + (N : ℝ) * q')))) := by
        rw [htel, ← mul_assoc, ← hpref]
        ring
    _ ≤ ((N : ℝ) ^ (n + 1)) ^ s *
          ∑ k ∈ Finset.Icc N M,
            (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) ^ (-s) :=
        mul_le_mul_of_nonneg_left hsum_lb (by positivity)

/-! ### Theorem 4.5: Upper Bound for Bounded Digits -/

/-- Theorem 4.5: for any integers `1 ≤ N < M`,
`dimH (boundedDigitsSet N M) ≤ ENNReal.ofReal (1 - N / ((M + 1) * Real.log ((M + 1)^2 / N)))`. -/
theorem upper_bound_dimH_boundedDigitsSet {N M : ℕ} (hN : 1 ≤ N) (hNM : N < M) :
    dimH (boundedDigitsSet N M) ≤
      ENNReal.ofReal
        (1 - (N : ℝ) / (((M : ℝ) + 1) * Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNM_real : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hNM
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have hratio_gt : (1 : ℝ) < ((M : ℝ) + 1) ^ 2 / (N : ℝ) := by
    rw [one_lt_div hN_pos]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hlog_pos : 0 < Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ)) := Real.log_pos hratio_gt
  set s : ℝ := 1 - (N : ℝ) / (((M : ℝ) + 1) * Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ)))
  have hs_lt_one : s < 1 := by
    have hpos : 0 < (N : ℝ) / (((M : ℝ) + 1) * Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ))) := by
      positivity
    linarith
  have h1s_pos : 0 < 1 - s := by linarith
  -- Show `0 < s`: since `M + 1 ≥ N + 2`, `(M + 1)^2 / N ≥ 8 > e`, so `log > 1`.
  have hratio_ge8 : (8 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have h1 : ((N : ℝ) + 2) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 8 * (N : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg ((N : ℝ) - 2)]
    linarith
  have hlog_gt_one : 1 < Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ)) := by
    have he_lt8 : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (he_lt8.trans_le hratio_ge8)
  have hs_pos : 0 < s := by
    have hfrac_lt : (N : ℝ) / (((M : ℝ) + 1) * Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ))) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  refine dimH_boundedDigitsSet_le_of_sum_rpow_le hN hNM.le ⟨hs_pos, hs_lt_one⟩ fun n w hw ↦ ?_
  have hw_ge : ∀ i, N ≤ w i := fun i ↦ (hw i).1
  have hq_nat : 0 < nExpansionDen N (extendWord w) n :=
    nExpansionDen_pos (fun i hi ↦ hN.trans (by simpa [hi] using hw_ge ⟨i, hi⟩))
  have hNq'_nat : N * nExpansionDenAux N (extendWord w) n ≤ nExpansionDen N (extendWord w) n :=
    mul_nExpansionDenAux_le_den (fun i hi ↦ by simpa [hi] using hw_ge ⟨i, hi⟩)
  set q : ℝ := (nExpansionDen N (extendWord w) n : ℝ) with hq_def
  set q' : ℝ := (nExpansionDenAux N (extendWord w) n : ℝ) with hq'_def
  have hq_pos : 0 < q := Nat.cast_pos.mpr hq_nat
  have hq'_nn : 0 ≤ q' := Nat.cast_nonneg _
  have hqq'_pos : 0 < q + q' := by linarith
  have hNq'_le_q : (N : ℝ) * q' ≤ q := by
    rw [hq_def, hq'_def]; exact_mod_cast hNq'_nat
  have hpar : Metric.diam (fundamentalInterval N w) ^ s =
      ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s) := by
    rw [diam_fundamentalInterval hN hw_ge, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hq_pos.le hqq'_pos.le]
  have hchild : ∀ k ∈ Finset.Icc N M,
      Metric.diam (fundamentalInterval N (Fin.snoc w k)) ^ s =
        ((N : ℝ) ^ (n + 1)) ^ s *
          (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) ^ (-s) := by
    intro k hk
    have hkN : N ≤ k := (Finset.mem_Icc.mp hk).1
    rw [diam_fundamentalInterval hN (snoc_ge_all hw_ge hkN)]
    have hd1 : (nExpansionDen N (extendWord (Fin.snoc w k)) (n + 1) : ℝ) =
        (k : ℝ) * q + (N : ℝ) * q' := by
      rw [hq_def, hq'_def]; exact_mod_cast snoc_den_eq (N := N) w k
    have hd2 : (nExpansionDenAux N (extendWord (Fin.snoc w k)) (n + 1) : ℝ) = q := by
      rw [hq_def]; exact_mod_cast snoc_denAux_eq (N := N) w k
    rw [hd1, hd2]
    have hsum_eq : (k : ℝ) * q + (N : ℝ) * q' + q = ((k : ℝ) + 1) * q + (N : ℝ) * q' := by ring
    rw [hsum_eq, Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity), div_eq_mul_inv]
  rw [hpar, Finset.sum_congr rfl hchild, ← Finset.mul_sum]
  -- Upper bound each term using `k ≤ M` and `N * q' ≤ q`.
  have hsum_ub :
      ∑ k ∈ Finset.Icc N M,
          (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) ^ (-s) ≤
        (((M : ℝ) + 1) ^ 2) ^ (1 - s) * q ^ (1 - s) * (q + q') ^ (1 - s) *
          (∑ k ∈ Finset.Icc N M,
            (1 : ℝ) / (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q'))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hN_pos hkN
    have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have h1_pos : 0 < (k : ℝ) * q + (N : ℝ) * q' := by positivity
    have h2_pos : 0 < ((k : ℝ) + 1) * q + (N : ℝ) * q' := by positivity
    rw [rpow_inv_mul_eq h1_pos h2_pos, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle1 : (k : ℝ) * q + (N : ℝ) * q' ≤ ((M : ℝ) + 1) * q := by nlinarith
    have hle2 : ((k : ℝ) + 1) * q + (N : ℝ) * q' ≤ ((M : ℝ) + 1) * (q + q') := by nlinarith
    have hprod_le :
        ((k : ℝ) * q + (N : ℝ) * q') ^ (1 - s) * (((k : ℝ) + 1) * q + (N : ℝ) * q') ^ (1 - s) ≤
          (((M : ℝ) + 1) * q) ^ (1 - s) * (((M : ℝ) + 1) * (q + q')) ^ (1 - s) :=
      mul_le_mul (Real.rpow_le_rpow h1_pos.le hle1 h1s_pos.le)
        (Real.rpow_le_rpow h2_pos.le hle2 h1s_pos.le) (by positivity) (by positivity)
    have hrhs_eq :
        (((M : ℝ) + 1) * q) ^ (1 - s) * (((M : ℝ) + 1) * (q + q')) ^ (1 - s) =
          (((M : ℝ) + 1) ^ 2) ^ (1 - s) * q ^ (1 - s) * (q + q') ^ (1 - s) := by
      rw [Real.mul_rpow hM1_pos.le hq_pos.le, Real.mul_rpow hM1_pos.le hqq'_pos.le,
        sq, Real.mul_rpow hM1_pos.le hM1_pos.le]
      ring
    rwa [hrhs_eq] at hprod_le
  -- Substitute telescoping identity (4.7).
  have htel :
      ∑ k ∈ Finset.Icc N M,
          (1 : ℝ) / (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) =
        (1 / ((N : ℝ) * q * (q + q'))) *
          (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q')) :=
    telescoping_sum_nExpansionDen_inv hN hNM.le hw_ge
  -- Lower bound `N (q + q') / ((M + 1) q + N q') ≥ N / (M + 1)`.
  have hfrac_ge :
      (N : ℝ) / ((M : ℝ) + 1) ≤ (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q') := by
    rw [div_le_div_iff₀ hM1_pos (by positivity)]
    have hdiff : (N : ℝ) * (q + q') * ((M : ℝ) + 1) - (N : ℝ) * (((M : ℝ) + 1) * q + (N : ℝ) * q') =
        (N : ℝ) * q' * (((M : ℝ) + 1) - (N : ℝ)) := by ring
    have hnn : 0 ≤ (N : ℝ) * q' * (((M : ℝ) + 1) - (N : ℝ)) := by
      have : 0 ≤ ((M : ℝ) + 1) - (N : ℝ) := by linarith
      positivity
    linarith
  -- Verify `(((M + 1)^2 / N)^(1 - s)) * (1 - N / (M + 1)) ≤ 1`.
  set y : ℝ := (N : ℝ) / ((M : ℝ) + 1)
  have hy_pos : 0 < y := by positivity
  have hy_lt1 : y < 1 := (div_lt_one hM1_pos).mpr (by linarith)
  have hkey_ub : (((M : ℝ) + 1) ^ 2 / (N : ℝ)) ^ (1 - s) * (1 - y) ≤ 1 := by
    have h1s_eq : 1 - s = y / Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ)) := by
      dsimp [s, y]
      field_simp [hM1_pos.ne', hlog_pos.ne']
      ring
    have hrpow_eq : (((M : ℝ) + 1) ^ 2 / (N : ℝ)) ^ (1 - s) = Real.exp y := by
      rw [Real.rpow_def_of_pos (by positivity), h1s_eq]
      congr 1
      field_simp [hlog_pos.ne']
    rw [hrpow_eq]
    have h1my_le : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    calc Real.exp y * (1 - y)
        ≤ Real.exp y * Real.exp (-y) := mul_le_mul_of_nonneg_left h1my_le (Real.exp_pos y).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow_succ : ((N : ℝ) ^ (n + 1)) ^ s = ((N : ℝ) ^ n) ^ s * (N : ℝ) ^ s := by
    rw [pow_succ, Real.mul_rpow (by positivity) hN_pos.le]
  have hpref_ub :
      ((N : ℝ) ^ (n + 1)) ^ s *
          ((((M : ℝ) + 1) ^ 2) ^ (1 - s) * q ^ (1 - s) * (q + q') ^ (1 - s) *
            (1 / ((N : ℝ) * q * (q + q')))) =
        (((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s)) *
          (((M : ℝ) + 1) ^ 2 / (N : ℝ)) ^ (1 - s) := by
    rw [hpow_succ, Real.div_rpow (by positivity) hN_pos.le]
    have hNs : (N : ℝ) ^ (1 - s) * (N : ℝ) ^ s = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    have hqs : q ^ (1 - s) * q ^ s = q := by
      rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]
    have hqqs : (q + q') ^ (1 - s) * (q + q') ^ s = q + q' := by
      rw [← Real.rpow_add hqq'_pos, sub_add_cancel, Real.rpow_one]
    have hNs_ne : (N : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hN_pos s).ne'
    have hN1s_ne : (N : ℝ) ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos hN_pos (1 - s)).ne'
    have hqs_ne : q ^ s ≠ 0 := (Real.rpow_pos_of_pos hq_pos s).ne'
    have hqqs_ne : (q + q') ^ s ≠ 0 := (Real.rpow_pos_of_pos hqq'_pos s).ne'
    have hden_ne : (N : ℝ) * q * (q + q') ≠ 0 := by positivity
    field_simp [hNs_ne, hN1s_ne, hqs_ne, hqqs_ne, hden_ne]
    calc (N : ℝ) ^ s * q ^ (1 - s) * (q + q') ^ (1 - s) * q ^ s * (q + q') ^ s * (N : ℝ) ^ (1 - s)
        = ((N : ℝ) ^ (1 - s) * (N : ℝ) ^ s) * (q ^ (1 - s) * q ^ s) *
            ((q + q') ^ (1 - s) * (q + q') ^ s) := by ring
      _ = (N : ℝ) * q * (q + q') := by rw [hNs, hqs, hqqs]
      _ = q * (q + q') * (N : ℝ) := by ring
  calc ((N : ℝ) ^ (n + 1)) ^ s *
          ∑ k ∈ Finset.Icc N M,
            (((k : ℝ) * q + (N : ℝ) * q') * (((k : ℝ) + 1) * q + (N : ℝ) * q')) ^ (-s)
      ≤ ((N : ℝ) ^ (n + 1)) ^ s *
          ((((M : ℝ) + 1) ^ 2) ^ (1 - s) * q ^ (1 - s) * (q + q') ^ (1 - s) *
            (∑ k ∈ Finset.Icc N M,
              (1 : ℝ) / (((k : ℝ) * q + (N : ℝ) * q') *
                (((k : ℝ) + 1) * q + (N : ℝ) * q')))) :=
        mul_le_mul_of_nonneg_left hsum_ub (by positivity)
    _ = (((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s)) *
          ((((M : ℝ) + 1) ^ 2 / (N : ℝ)) ^ (1 - s) *
            (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q'))) := by
        rw [htel]
        have hrearr :
            ((N : ℝ) ^ (n + 1)) ^ s *
              ((((M : ℝ) + 1) ^ 2) ^ (1 - s) * q ^ (1 - s) * (q + q') ^ (1 - s) *
                (1 / ((N : ℝ) * q * (q + q')) *
                  (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q')))) =
            (((N : ℝ) ^ (n + 1)) ^ s *
              ((((M : ℝ) + 1) ^ 2) ^ (1 - s) * q ^ (1 - s) * (q + q') ^ (1 - s) *
                (1 / ((N : ℝ) * q * (q + q'))))) *
              (1 - (N : ℝ) * (q + q') / (((M : ℝ) + 1) * q + (N : ℝ) * q')) := by ring
        rw [hrearr, hpref_ub, mul_assoc]
    _ ≤ (((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s)) *
          ((((M : ℝ) + 1) ^ 2 / (N : ℝ)) ^ (1 - s) * (1 - y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp [y]; linarith
    _ ≤ (((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s)) * 1 :=
        mul_le_mul_of_nonneg_left hkey_ub (by positivity)
    _ = ((N : ℝ) ^ n) ^ s / (q ^ s * (q + q') ^ s) := mul_one _

/-! ### Theorem 1.1 / Corollary 4.6: Generalized Jarník-type Bounds -/

/-- Theorem 1.1 / Corollary 4.6: for any integers `N ≥ 1` and `M > 2 * N + 1`, the Hausdorff
dimension of `boundedDigitsSet N M` satisfies
`1 - 2(N + 1)/((M + 1) log(N + 1)) ≤ dimH (boundedDigitsSet N M)` and
`dimH (boundedDigitsSet N M) ≤ 1 - N/((M + 1) log((M + 1)^2 / N))`. -/
theorem dimH_boundedDigitsSet_bounds {N M : ℕ} (hN : 1 ≤ N) (hM : 2 * N + 1 < M) :
    ENNReal.ofReal (1 - 2 * ((N : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((N : ℝ) + 1))) ≤
        dimH (boundedDigitsSet N M) ∧
      dimH (boundedDigitsSet N M) ≤
        ENNReal.ofReal
          (1 - (N : ℝ) / (((M : ℝ) + 1) * Real.log (((M : ℝ) + 1) ^ 2 / (N : ℝ)))) :=
  ⟨lower_bound_dimH_boundedDigitsSet hN hM,
   upper_bound_dimH_boundedDigitsSet hN (by omega)⟩

end Papers.arxiv_2603_27635

end
