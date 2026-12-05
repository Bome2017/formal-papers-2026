module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Papers.arxiv_2607_13600.Entry12
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence

/-!
# Generalized Even-Order Continued Fractions and Theorems 1.1--1.3

This module formalizes Section 1 (`\eqref{a1.3}`--`\eqref{a1.11}`) and Section 3 of Dipika Sarkar,
S. N. Fathima, and M. P. Thejitha, *Generalization of Ramanujan's Continued Fractions for Even
Order* (`arXiv:2607.13600`):

* A two-parameter master continued fraction `masterCF x Q` and `masterVal x Q`, derived from Entry
  12 (`Papers.arxiv_2607_13600.entry12_tendsto`) and Lemmas 2.1--2.3 without square roots.
* `\eqref{a1.3}`--`\eqref{a1.5}` and Theorems 1.1--1.3 (`\eqref{a1.6}`--`\eqref{a1.11}`): the
  generalized continued fractions $S_n(q)$, $T_n(q)$, $U_n(q)$ of even order $k$ and their
  theta-function identities for $1/S_n \mp S_n$, $1/T_n \mp T_n$, and $1/U_n \mp U_n$.

## Main declarations

* `Papers.arxiv_2607_13600.masterVal`, `masterCF`, `masterVal_eq_theta`,
  `masterCF_tendsto`, `masterVal_sub_inv`, `masterVal_add_inv`.
* `Papers.arxiv_2607_13600.evenOrderS`, `evenOrderSCF`, `evenOrderS_eq_theta`,
  `evenOrderSCF_tendsto`, `theorem_1_1_sub`, `theorem_1_1_add`.
* `Papers.arxiv_2607_13600.evenOrderT`, `evenOrderTCF`, `evenOrderT_eq_theta`,
  `evenOrderTCF_tendsto`, `theorem_1_2_sub`, `theorem_1_2_add`.
* `Papers.arxiv_2607_13600.evenOrderU`, `evenOrderUCF`, `evenOrderU_eq_theta`,
  `evenOrderUCF_tendsto`, `theorem_1_3_sub`, `theorem_1_3_add`.
* `Papers.arxiv_2607_13600.continuedFractions_nonvacuous_witness`.

## Source correspondence

* Section 1 (`\label{a1.3}`--`\label{a1.5}`): `evenOrderS`, `evenOrderSCF`, `evenOrderT`,
  `evenOrderTCF`, `evenOrderU`, `evenOrderUCF`.
* Section 1 & Section 3 (`\label{at1.1}`--`\label{at1.3}`, `\label{a1.6}`--`\label{a1.11}`):
  `theorem_1_1_sub`, `theorem_1_1_add`, `theorem_1_2_sub`, `theorem_1_2_add`,
  `theorem_1_3_sub`, `theorem_1_3_add`.

## Formalization Notes

None (note: `\eqref{a3.9}`--`\eqref{a3.10}` in the source paper's informal proof of Theorem 1.1
had a stray sign mismatch between $f(\mp q^{2i-1}, \pm q^{k/4-(2i-1)})$ when squaring
`\eqref{a3.5}`; this formalization proves Theorems 1.1--1.3 directly without square roots via
`masterVal_sub_inv` and `masterVal_add_inv`).
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

/-! ### Master `(x, Q)` generalized continued fraction and theta formulas -/

private lemma cpow_nat_mul_of_ne_zero {q : ℂ} (hq0 : q ≠ 0) (α : ℂ) (n : ℕ) :
    (q ^ α) ^ n = q ^ (α * (n : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma norm_cpow_lt_one_of_pos {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {r : ℝ}
    (hr : 0 < r) : ‖q ^ (r : ℂ)‖ < 1 := by
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hq0) hq) hr)

/-- Two-parameter master value
$x \frac{(Q / x^2, x^2 Q^3; Q^4)_\infty}{(x^2 Q, Q^3 / x^2; Q^4)_\infty}$. -/
noncomputable def masterVal (x Q : ℂ) : ℂ :=
  x * (qPochhammerInf₂ (Q / x ^ 2) (x ^ 2 * Q ^ 3) (Q ^ 4) /
    qPochhammerInf₂ (x ^ 2 * Q) (Q ^ 3 / x ^ 2) (Q ^ 4))

/-- Unfolding lemma for `masterVal`. -/
theorem masterVal_def (x Q : ℂ) :
    masterVal x Q = x * (qPochhammerInf₂ (Q / x ^ 2) (x ^ 2 * Q ^ 3) (Q ^ 4) /
      qPochhammerInf₂ (x ^ 2 * Q) (Q ^ 3 / x ^ 2) (Q ^ 4)) := by
  rfl

/-- Partial numerator/denominator tail pairs for `masterCF x Q`. -/
noncomputable def masterPair (x Q : ℂ) (j : ℕ) : GenContFract.Pair ℂ :=
  ⟨Q * (1 - x ^ 2 * Q ^ (2 * j)) * (1 - Q ^ (2 * j + 2) / x ^ 2),
    (1 - Q) * (Q ^ (2 * j + 2) + 1)⟩

/-- Partial numerator of `masterPair`. -/
@[simp] theorem masterPair_a (x Q : ℂ) (j : ℕ) :
    (masterPair x Q j).a = Q * (1 - x ^ 2 * Q ^ (2 * j)) * (1 - Q ^ (2 * j + 2) / x ^ 2) := by
  rfl

/-- Partial denominator of `masterPair`. -/
@[simp] theorem masterPair_b (x Q : ℂ) (j : ℕ) :
    (masterPair x Q j).b = (1 - Q) * (Q ^ (2 * j + 2) + 1) := by
  rfl

/-- Two-parameter master continued fraction associated with `masterVal x Q`:
`0 + x (1 - Q / x^2) / ((1 - Q) + Q (1 - x^2)(1 - Q^2 / x^2) / ((1 - Q)(Q^2 + 1) + ...))`. -/
noncomputable def masterCF (x Q : ℂ) : GenContFract ℂ :=
  ⟨0, Stream'.Seq.cons ⟨x * (1 - Q / x ^ 2), 1 - Q⟩
    ⟨fun j ↦ some (masterPair x Q j), fun h ↦ by cases h⟩⟩

/-- Head term of `masterCF`. -/
@[simp] theorem masterCF_h (x Q : ℂ) : (masterCF x Q).h = 0 := by rfl

private lemma masterPair_a_eq_entry12Pair_a {x Q : ℂ} (hx : x ≠ 0) (j : ℕ) :
    (masterPair x Q j).a = (entry12Pair x (Q / x) Q j).a := by
  rw [masterPair_a, entry12Pair_a]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [show 2 * j + 1 = (2 * j) + 1 by rfl, pow_succ, pow_succ]
  field_simp [hx, hx2]
  ring

private lemma masterPair_b_eq_entry12Pair_b {x Q : ℂ} (hx : x ≠ 0) (j : ℕ) :
    (masterPair x Q j).b = (entry12Pair x (Q / x) Q j).b := by
  rw [masterPair_b, entry12Pair_b]
  have hxe : x * (Q / x) = Q := mul_div_cancel₀ Q hx
  rw [hxe, show 2 * (j + 1) = 2 * j + 2 by omega]

private lemma masterCF_nums_eq_scale {x Q : ℂ} (hx : x ≠ 0) (n : ℕ) :
    (masterCF x Q).nums n = (x * (1 - Q / x ^ 2)) * (entry12CF x (Q / x) Q).nums n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : (masterCF x Q).nums 0 = 0 := rfl
      rw [h0, entry12_nums_zero, mul_zero]
    | 1 =>
      have hs0 : (masterCF x Q).s.get? 0 = some ⟨x * (1 - Q / x ^ 2), 1 - Q⟩ := rfl
      rw [GenContFract.first_num_eq hs0, entry12_nums_one]
      change (1 - Q) * 0 + x * (1 - Q / x ^ 2) = x * (1 - Q / x ^ 2) * 1
      ring
    | m + 2 =>
      have hsm : (masterCF x Q).s.get? (m + 1) = some (masterPair x Q m) := rfl
      have hrec := GenContFract.nums_recurrence hsm rfl rfl
      rw [hrec, entry12_nums_succ_succ, masterPair_a_eq_entry12Pair_a hx m,
        masterPair_b_eq_entry12Pair_b hx m, ih (m + 1) (by omega), ih m (by omega)]
      ring

private lemma masterCF_dens_eq {x Q : ℂ} (hx : x ≠ 0) (n : ℕ) :
    (masterCF x Q).dens n = (entry12CF x (Q / x) Q).dens n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      have h0 : (masterCF x Q).dens 0 = 1 := rfl
      rw [h0, entry12_dens_zero]
    | 1 =>
      have hs0 : (masterCF x Q).s.get? 0 = some ⟨x * (1 - Q / x ^ 2), 1 - Q⟩ := rfl
      rw [GenContFract.first_den_eq hs0, entry12_dens_one, mul_div_cancel₀ Q hx]
    | m + 2 =>
      have hsm : (masterCF x Q).s.get? (m + 1) = some (masterPair x Q m) := rfl
      have hrec := GenContFract.dens_recurrence hsm rfl rfl
      rw [hrec, entry12_dens_succ_succ, masterPair_a_eq_entry12Pair_a hx m,
        masterPair_b_eq_entry12Pair_b hx m, ih (m + 1) (by omega), ih m (by omega)]

/-- Theta-function representation of `masterVal x Q` for `‖Q‖ < 1` and `x ≠ 0`. -/
theorem masterVal_eq_theta {x Q : ℂ} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) :
    masterVal x Q =
      x * (ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3)) /
        ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2))) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hQ4 : ‖Q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  have hab1 : (-(Q / x ^ 2)) * (-(x ^ 2 * Q ^ 3)) = Q ^ 4 := by
    field_simp [hx2]
  have hab2 : (-(x ^ 2 * Q)) * (-(Q ^ 3 / x ^ 2)) = Q ^ 4 := by
    field_simp [hx2]
  have h1 : ‖(-(Q / x ^ 2)) * (-(x ^ 2 * Q ^ 3))‖ < 1 := by rw [hab1]; exact hQ4
  have h2 : ‖(-(x ^ 2 * Q)) * (-(Q ^ 3 / x ^ 2))‖ < 1 := by rw [hab2]; exact hQ4
  have hQ4_nz : qPochhammerInf (Q ^ 4) (Q ^ 4) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hQ4 hQ4
  rw [masterVal_def, ramanujanTheta_eq_qPochhammerInf h1, ramanujanTheta_eq_qPochhammerInf h2,
    qPochhammerInf₃_def, qPochhammerInf₃_def, qPochhammerInf₂_def, qPochhammerInf₂_def]
  simp only [neg_neg, hab1, hab2, mul_div_mul_right _ _ hQ4_nz]

/-- Convergence of `masterCF x Q` to `masterVal x Q` for `‖Q‖ < 1`, `x ≠ 0`, and nonzero
denominator products `(x^2 Q; Q^4)_\infty` and `(Q^3 / x^2; Q^4)_\infty`. -/
theorem masterCF_tendsto {x Q : ℂ} (hQ : ‖Q‖ < 1) (hx : x ≠ 0)
    (hden1 : qPochhammerInf (x ^ 2 * Q) (Q ^ 4) ≠ 0)
    (hden2 : qPochhammerInf (Q ^ 3 / x ^ 2) (Q ^ 4) ≠ 0) :
    Tendsto (masterCF x Q).convs atTop (nhds (masterVal x Q)) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hQ4 : ‖Q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  have hb_eq : (Q / x) ^ 2 * Q = Q ^ 3 / x ^ 2 := by field_simp [hx, hx2]
  have hb3_eq : (Q / x) ^ 2 * Q ^ 3 = Q ^ 5 / x ^ 2 := by field_simp [hx, hx2]
  have hshift : qPochhammerInf (Q / x ^ 2) (Q ^ 4) =
      (1 - Q / x ^ 2) * qPochhammerInf (Q ^ 5 / x ^ 2) (Q ^ 4) := by
    have hs := qPochhammerInf_eq_mul_shift hQ4 (Q / x ^ 2)
    have harg : (Q / x ^ 2) * Q ^ 4 = Q ^ 5 / x ^ 2 := by ring
    rwa [harg] at hs
  have he12 := entry12_tendsto_of_norm_lt_one (a := x) (b := Q / x) (q := Q) hQ
    (by rwa [mul_div_cancel₀ Q hx]) hden1 (by rwa [hb_eq])
  have hscaled := he12.const_mul (x * (1 - Q / x ^ 2))
  have hlim_eq : x * (1 - Q / x ^ 2) *
      ((qPochhammerInf (x ^ 2 * Q ^ 3) (Q ^ 4) *
          qPochhammerInf ((Q / x) ^ 2 * Q ^ 3) (Q ^ 4)) /
        (qPochhammerInf (x ^ 2 * Q) (Q ^ 4) *
          qPochhammerInf ((Q / x) ^ 2 * Q) (Q ^ 4))) = masterVal x Q := by
    rw [hb_eq, hb3_eq, masterVal_def, qPochhammerInf₂_def, qPochhammerInf₂_def]
    calc x * (1 - Q / x ^ 2) *
          ((qPochhammerInf (x ^ 2 * Q ^ 3) (Q ^ 4) * qPochhammerInf (Q ^ 5 / x ^ 2) (Q ^ 4)) /
            (qPochhammerInf (x ^ 2 * Q) (Q ^ 4) * qPochhammerInf (Q ^ 3 / x ^ 2) (Q ^ 4)))
        = x * (((1 - Q / x ^ 2) * qPochhammerInf (Q ^ 5 / x ^ 2) (Q ^ 4)) *
            qPochhammerInf (x ^ 2 * Q ^ 3) (Q ^ 4) /
            (qPochhammerInf (x ^ 2 * Q) (Q ^ 4) * qPochhammerInf (Q ^ 3 / x ^ 2) (Q ^ 4))) := by
          ring
      _ = x * (qPochhammerInf (Q / x ^ 2) (Q ^ 4) * qPochhammerInf (x ^ 2 * Q ^ 3) (Q ^ 4) /
            (qPochhammerInf (x ^ 2 * Q) (Q ^ 4) * qPochhammerInf (Q ^ 3 / x ^ 2) (Q ^ 4))) := by
          rw [← hshift]
  rw [hlim_eq] at hscaled
  refine hscaled.congr fun n ↦ ?_
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    masterCF_nums_eq_scale hx n, masterCF_dens_eq hx n]
  ring

private lemma masterVal_ab_theta {x Q : ℂ} (hQ : ‖Q‖ < 1) (hx : x ≠ 0) :
    ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2)) *
        (x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3))) =
      x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) * ramanujanPsi (Q ^ 2) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hab : ‖(-(Q / x ^ 2)) * (-(x ^ 2 * Q))‖ < 1 := by
    have heq : (-(Q / x ^ 2)) * (-(x ^ 2 * Q)) = Q ^ 2 := by field_simp [hx2]
    rw [heq, norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ two_ne_zero
  have hpsi := ramanujanTheta_mul_psi hab
  have ha2 : -(Q / x ^ 2) * (-(x ^ 2 * Q)) ^ 2 = -(x ^ 2 * Q ^ 3) := by
    field_simp [hx2]
  have hb2 : (-(Q / x ^ 2)) ^ 2 * (-(x ^ 2 * Q)) = -(Q ^ 3 / x ^ 2) := by
    field_simp [hx2]
  have hp : (-(Q / x ^ 2)) * (-(x ^ 2 * Q)) = Q ^ 2 := by
    field_simp [hx2]
  rw [ha2, hb2, hp] at hpsi
  calc ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2)) *
        (x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3)))
      = x * (ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3)) *
          ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2))) := by ring
    _ = x * (ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) * ramanujanPsi (Q ^ 2)) := by rw [hpsi]
    _ = x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) * ramanujanPsi (Q ^ 2) := by ring

/-- First master theta-function identity (`1 / G - G`) without square roots. -/
theorem masterVal_sub_inv {x Q : ℂ} (hQ : ‖Q‖ < 1) (hx : x ≠ 0)
    (hA : ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2)) ≠ 0)
    (hB : ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3)) ≠ 0) :
    1 / masterVal x Q - masterVal x Q =
      (ramanujanPhi Q * ramanujanTheta (-(x ^ 2)) (-(Q ^ 2 / x ^ 2))) /
        (x * ramanujanPsi (Q ^ 2) * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q))) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  set A := ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2))
  set B := x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3))
  have hB_nz : B ≠ 0 := mul_ne_zero hx hB
  have hval : masterVal x Q = B / A := by
    rw [masterVal_eq_theta hQ hx]
    dsimp [A, B]
    ring
  have hAB : A * B = x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) * ramanujanPsi (Q ^ 2) :=
    masterVal_ab_theta hQ hx
  have hnq : ‖(-x) * (Q / x)‖ < 1 := by
    rwa [show (-x) * (Q / x) = -Q by field_simp [hx], norm_neg]
  have hpq : ‖x * (-(Q / x))‖ < 1 := by
    rwa [show x * (-(Q / x)) = -Q by field_simp [hx], norm_neg]
  have hd1 := ramanujanTheta_even_odd_decomp (a := -x) (b := Q / x) (neg_ne_zero.mpr hx) hnq
  have hd2 := ramanujanTheta_even_odd_decomp (a := x) (b := -(Q / x)) hx hpq
  have hd1_eq : ramanujanTheta (-x) (Q / x) = A - B := by
    have he1 : (-x) ^ 3 * (Q / x) = -(x ^ 2 * Q) := by field_simp [hx]
    have he2 : (-x) * (Q / x) ^ 3 = -(Q ^ 3 / x ^ 2) := by field_simp [hx]
    have he3 : (Q / x) / (-x) = -(Q / x ^ 2) := by field_simp [hx]
    have he4 : (-x) ^ 5 * (Q / x) ^ 3 = -(x ^ 2 * Q ^ 3) := by field_simp [hx]
    rw [he1, he2, he3, he4] at hd1
    dsimp [A, B]
    linear_combination hd1
  have hd2_eq : ramanujanTheta x (-(Q / x)) = A + B := by
    have he1 : x ^ 3 * (-(Q / x)) = -(x ^ 2 * Q) := by field_simp [hx]
    have he2 : x * (-(Q / x)) ^ 3 = -(Q ^ 3 / x ^ 2) := by field_simp [hx]
    have he3 : (-(Q / x)) / x = -(Q / x ^ 2) := by field_simp [hx]
    have he4 : x ^ 5 * (-(Q / x)) ^ 3 = -(x ^ 2 * Q ^ 3) := by field_simp [hx]
    rw [he1, he2, he3, he4] at hd2
    dsimp [A, B]
    exact hd2
  have hmul_neg := ramanujanTheta_mul_neg hnq
  have hneg1 : -(-x) = x := neg_neg x
  have hsq1 : -((-x) ^ 2) = -(x ^ 2) := by ring
  have hsq2 : -((Q / x) ^ 2) = -(Q ^ 2 / x ^ 2) := by field_simp [hx]
  have harg : -((-x) * (Q / x)) = Q := by field_simp [hx]
  rw [hneg1, hsq1, hsq2, harg, hd1_eq, hd2_eq] at hmul_neg
  have hden_nz : x * ramanujanPsi (Q ^ 2) * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) ≠ 0 := by
    have hAB_nz : A * B ≠ 0 := mul_ne_zero hA hB_nz
    rw [hAB] at hAB_nz
    simpa [mul_assoc, mul_left_comm, mul_comm] using hAB_nz
  rw [hval, one_div_div, div_sub_div _ _ hB_nz hA,
    show A * A - B * B = (A - B) * (A + B) by ring, mul_comm B A, hmul_neg, hAB]
  field_simp [hden_nz]

/-- Second master theta-function identity (`1 / G + G`) without square roots. -/
theorem masterVal_add_inv {x Q : ℂ} (hQ : ‖Q‖ < 1) (hx : x ≠ 0)
    (hA : ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2)) ≠ 0)
    (hB : ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3)) ≠ 0) :
    1 / masterVal x Q + masterVal x Q =
      (ramanujanPhi (-Q) * ramanujanTheta (x ^ 2) (Q ^ 2 / x ^ 2)) /
        (x * ramanujanPsi (Q ^ 2) * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q))) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  set A := ramanujanTheta (-(x ^ 2 * Q)) (-(Q ^ 3 / x ^ 2))
  set B := x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q ^ 3))
  have hB_nz : B ≠ 0 := mul_ne_zero hx hB
  have hval : masterVal x Q = B / A := by
    rw [masterVal_eq_theta hQ hx]
    dsimp [A, B]
    ring
  have hAB : A * B = x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) * ramanujanPsi (Q ^ 2) :=
    masterVal_ab_theta hQ hx
  have hpq : ‖x * (-(Q / x))‖ < 1 := by
    rwa [show x * (-(Q / x)) = -Q by field_simp [hx], norm_neg]
  have hd2 := ramanujanTheta_even_odd_decomp (a := x) (b := -(Q / x)) hx hpq
  have hd2_eq : ramanujanTheta x (-(Q / x)) = A + B := by
    have he1 : x ^ 3 * (-(Q / x)) = -(x ^ 2 * Q) := by field_simp [hx]
    have he2 : x * (-(Q / x)) ^ 3 = -(Q ^ 3 / x ^ 2) := by field_simp [hx]
    have he3 : (-(Q / x)) / x = -(Q / x ^ 2) := by field_simp [hx]
    have he4 : x ^ 5 * (-(Q / x)) ^ 3 = -(x ^ 2 * Q ^ 3) := by field_simp [hx]
    rw [he1, he2, he3, he4] at hd2
    dsimp [A, B]
    exact hd2
  have hsq := ramanujanTheta_sq (a := x) (b := -(Q / x)) hx hpq
  have hsq_b : (-(Q / x)) ^ 2 = Q ^ 2 / x ^ 2 := by field_simp [hx]
  have hsq_p : x * (-(Q / x)) = -Q := by field_simp [hx]
  have hsq_ba : (-(Q / x)) / x = -(Q / x ^ 2) := by field_simp [hx]
  have hsq_a3b : x ^ 3 * (-(Q / x)) = -(x ^ 2 * Q) := by field_simp [hx]
  have hsq_ab2 : x ^ 2 * (Q ^ 2 / x ^ 2) = Q ^ 2 := by field_simp [hx2]
  rw [hd2_eq, hsq_b, hsq_p, hsq_ba, hsq_a3b, hsq_ab2] at hsq
  have hadd_sq : A ^ 2 + B ^ 2 =
      ramanujanTheta (x ^ 2) (Q ^ 2 / x ^ 2) * ramanujanPhi (-Q) := by
    have hAB2 : 2 * A * B =
        2 * x * ramanujanTheta (-(Q / x ^ 2)) (-(x ^ 2 * Q)) * ramanujanPsi (Q ^ 2) := by
      linear_combination 2 * hAB
    linear_combination hsq - hAB2
  have hAB_nz : A * B ≠ 0 := mul_ne_zero hA hB_nz
  rw [hval, one_div_div, div_add_div _ _ hB_nz hA, show A * A + B * B = A ^ 2 + B ^ 2 by ring,
    mul_comm B A, hadd_sq, hAB]
  ring

/-! ### Even-order continued fractions `S_n(q)`, `T_n(q)`, `U_n(q)` and Theorems 1.1--1.3 -/

private lemma norm_q_quarter_lt_one {k : ℕ} {q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) : ‖q ^ ((k : ℂ) / 4)‖ < 1 := by
  simpa [Complex.ofReal_div, Complex.ofReal_natCast] using
    norm_cpow_lt_one_of_pos hq0 hq (by positivity : 0 < (k : ℝ) / 4)

private lemma q_quarter_sq {k : ℕ} {q : ℂ} (hq0 : q ≠ 0) :
    (q ^ ((k : ℂ) / 4)) ^ 2 = q ^ ((k : ℂ) / 2) := by
  rw [cpow_nat_mul_of_ne_zero hq0]; congr 1; ring

private lemma q_quarter_cube {k : ℕ} {q : ℂ} (hq0 : q ≠ 0) :
    (q ^ ((k : ℂ) / 4)) ^ 3 = q ^ (3 * (k : ℂ) / 4) := by
  rw [cpow_nat_mul_of_ne_zero hq0]; congr 1; ring

private lemma q_quarter_four {k : ℕ} {q : ℂ} (hq0 : q ≠ 0) :
    (q ^ ((k : ℂ) / 4)) ^ 4 = q ^ k := by
  rw [cpow_nat_mul_of_ne_zero hq0,
    show ((k : ℂ) / 4) * ((4 : ℕ) : ℂ) = (k : ℂ) by push_cast; ring, Complex.cpow_natCast]

private lemma q_cpow_sq {q : ℂ} (hq0 : q ≠ 0) (α β : ℂ) (hβ : 2 * α = β) :
    (q ^ α) ^ 2 = q ^ β := by
  rw [cpow_nat_mul_of_ne_zero hq0]; congr 1; linear_combination hβ

/-- The generalized even-order continued fraction value $S(k, i, q)$ parameterized by `k : ℕ`
and `i q : ℂ`. -/
noncomputable def evenOrderS (k : ℕ) (i q : ℂ) : ℂ :=
  q ^ (2 * i - 1) *
    (qPochhammerInf₂ (q ^ ((k : ℂ) / 4 - (4 * i - 2)))
        (q ^ (3 * (k : ℂ) / 4 + (4 * i - 2))) (q ^ k) /
      qPochhammerInf₂ (q ^ ((k : ℂ) / 4 + (4 * i - 2)))
        (q ^ (3 * (k : ℂ) / 4 - (4 * i - 2))) (q ^ k))

/-- Unfolding lemma for `evenOrderS`. -/
theorem evenOrderS_def (k : ℕ) (i q : ℂ) :
    evenOrderS k i q = q ^ (2 * i - 1) *
      (qPochhammerInf₂ (q ^ ((k : ℂ) / 4 - (4 * i - 2)))
          (q ^ (3 * (k : ℂ) / 4 + (4 * i - 2))) (q ^ k) /
        qPochhammerInf₂ (q ^ ((k : ℂ) / 4 + (4 * i - 2)))
          (q ^ (3 * (k : ℂ) / 4 - (4 * i - 2))) (q ^ k)) := by
  rfl

/-- Continued fraction expansion `evenOrderSCF k i q` associated with `evenOrderS k i q`. -/
noncomputable def evenOrderSCF (k : ℕ) (i q : ℂ) : GenContFract ℂ :=
  masterCF (q ^ (2 * i - 1)) (q ^ ((k : ℂ) / 4))

/-- Unfolding lemma for `evenOrderSCF`. -/
theorem evenOrderSCF_def (k : ℕ) (i q : ℂ) :
    evenOrderSCF k i q = masterCF (q ^ (2 * i - 1)) (q ^ ((k : ℂ) / 4)) := by
  rfl

private lemma evenOrderS_eq_masterVal {k : ℕ} {i q : ℂ} (hq0 : q ≠ 0) :
    evenOrderS k i q = masterVal (q ^ (2 * i - 1)) (q ^ ((k : ℂ) / 4)) := by
  have hx2 := q_cpow_sq hq0 (2 * i - 1) (4 * i - 2) (by ring)
  rw [evenOrderS, masterVal_def, hx2, q_quarter_cube hq0, q_quarter_four hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, add_comm (4 * i - 2) (3 * (k : ℂ) / 4),
    add_comm (4 * i - 2) ((k : ℂ) / 4)]

/-- Theta-function representation of `evenOrderS k i q` for `0 < k`, `i : ℂ`, `q ≠ 0`, and
`‖q‖ < 1`. -/
theorem evenOrderS_eq_theta {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    evenOrderS k i q =
      q ^ (2 * i - 1) *
        (ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (4 * i - 2))))
            (-(q ^ (3 * (k : ℂ) / 4 + (4 * i - 2)))) /
          ramanujanTheta (-(q ^ ((k : ℂ) / 4 + (4 * i - 2))))
            (-(q ^ (3 * (k : ℂ) / 4 - (4 * i - 2))))) := by
  have hQ := norm_q_quarter_lt_one hk hq0 hq
  have hx0 : q ^ (2 * i - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 (2 * i - 1) (4 * i - 2) (by ring)
  rw [evenOrderS_eq_masterVal hq0, masterVal_eq_theta hQ hx0, hx2, q_quarter_cube hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, add_comm (4 * i - 2) (3 * (k : ℂ) / 4),
    add_comm (4 * i - 2) ((k : ℂ) / 4)]

/-- Convergence of `evenOrderSCF k i q` to `evenOrderS k i q` for `0 < k`, `i : ℂ`, `q ≠ 0`,
`‖q‖ < 1`, and nonzero denominator $q$-products `hden1`, `hden2`. -/
theorem evenOrderSCF_tendsto {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hden1 : qPochhammerInf (q ^ ((k : ℂ) / 4 + (4 * i - 2))) (q ^ k) ≠ 0)
    (hden2 : qPochhammerInf (q ^ (3 * (k : ℂ) / 4 - (4 * i - 2))) (q ^ k) ≠ 0) :
    Tendsto (evenOrderSCF k i q).convs atTop (nhds (evenOrderS k i q)) := by
  have hx0 : q ^ (2 * i - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 (2 * i - 1) (4 * i - 2) (by ring)
  rw [evenOrderSCF, evenOrderS_eq_masterVal hq0]
  refine masterCF_tendsto (norm_q_quarter_lt_one hk hq0 hq) hx0 ?_ ?_
  · rwa [hx2, ← Complex.cpow_add _ _ hq0, q_quarter_four hq0, add_comm (4 * i - 2)]
  · rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, q_quarter_four hq0]

/-- Difference identity for `evenOrderS k i q` with general `{k : ℕ}` and `{i q : ℂ}` under
`0 < k`, `q ≠ 0`, `‖q‖ < 1`, and nonvanishing theta denominators `hA`, `hB`. -/
theorem theorem_1_1_sub {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA : ramanujanTheta (-(q ^ ((k : ℂ) / 4 + (4 * i - 2))))
      (-(q ^ (3 * (k : ℂ) / 4 - (4 * i - 2)))) ≠ 0)
    (hB : ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (4 * i - 2))))
      (-(q ^ (3 * (k : ℂ) / 4 + (4 * i - 2)))) ≠ 0) :
    1 / evenOrderS k i q - evenOrderS k i q =
      (ramanujanPhi (q ^ ((k : ℂ) / 4)) *
          ramanujanTheta (-(q ^ (4 * i - 2))) (-(q ^ ((k : ℂ) / 2 - (4 * i - 2))))) /
        (q ^ (2 * i - 1) * ramanujanPsi (q ^ ((k : ℂ) / 2)) *
          ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (4 * i - 2))))
            (-(q ^ ((k : ℂ) / 4 + (4 * i - 2))))) := by
  have hx0 : q ^ (2 * i - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 (2 * i - 1) (4 * i - 2) (by ring)
  have hm := masterVal_sub_inv (norm_q_quarter_lt_one hk hq0 hq) hx0
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
      add_comm (4 * i - 2)])
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
      add_comm (4 * i - 2)])
  rw [evenOrderS_eq_masterVal hq0, hm, hx2, q_quarter_sq hq0, ← Complex.cpow_sub _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, add_comm (4 * i - 2)]

/-- Sum identity for `evenOrderS k i q` with general `{k : ℕ}` and `{i q : ℂ}` under
`0 < k`, `q ≠ 0`, `‖q‖ < 1`, and nonvanishing theta denominators `hA`, `hB`. -/
theorem theorem_1_1_add {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA : ramanujanTheta (-(q ^ ((k : ℂ) / 4 + (4 * i - 2))))
      (-(q ^ (3 * (k : ℂ) / 4 - (4 * i - 2)))) ≠ 0)
    (hB : ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (4 * i - 2))))
      (-(q ^ (3 * (k : ℂ) / 4 + (4 * i - 2)))) ≠ 0) :
    1 / evenOrderS k i q + evenOrderS k i q =
      (ramanujanPhi (-(q ^ ((k : ℂ) / 4))) *
          ramanujanTheta (q ^ (4 * i - 2)) (q ^ ((k : ℂ) / 2 - (4 * i - 2)))) /
        (q ^ (2 * i - 1) * ramanujanPsi (q ^ ((k : ℂ) / 2)) *
          ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (4 * i - 2))))
            (-(q ^ ((k : ℂ) / 4 + (4 * i - 2))))) := by
  have hx0 : q ^ (2 * i - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 (2 * i - 1) (4 * i - 2) (by ring)
  have hm := masterVal_add_inv (norm_q_quarter_lt_one hk hq0 hq) hx0
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
      add_comm (4 * i - 2)])
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
      add_comm (4 * i - 2)])
  rw [evenOrderS_eq_masterVal hq0, hm, hx2, q_quarter_sq hq0, ← Complex.cpow_sub _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, add_comm (4 * i - 2)]

/-- The generalized even-order continued fraction value $T(k, i, q)$ parameterized by `k : ℕ`
and `i q : ℂ`. -/
noncomputable def evenOrderT (k : ℕ) (i q : ℂ) : ℂ :=
  q ^ ((2 * i - 1) / 2) *
    (qPochhammerInf₂ (q ^ ((k : ℂ) / 4 - (2 * i - 1)))
        (q ^ (3 * (k : ℂ) / 4 + (2 * i - 1))) (q ^ k) /
      qPochhammerInf₂ (q ^ ((k : ℂ) / 4 + (2 * i - 1)))
        (q ^ (3 * (k : ℂ) / 4 - (2 * i - 1))) (q ^ k))

/-- Continued fraction expansion `evenOrderTCF k i q` associated with `evenOrderT k i q`. -/
noncomputable def evenOrderTCF (k : ℕ) (i q : ℂ) : GenContFract ℂ :=
  masterCF (q ^ ((2 * i - 1) / 2)) (q ^ ((k : ℂ) / 4))

private lemma evenOrderT_eq_masterVal {k : ℕ} {i q : ℂ} (hq0 : q ≠ 0) :
    evenOrderT k i q = masterVal (q ^ ((2 * i - 1) / 2)) (q ^ ((k : ℂ) / 4)) := by
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 2) (2 * i - 1) (by ring)
  rw [evenOrderT, masterVal_def, hx2, q_quarter_cube hq0, q_quarter_four hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, add_comm (2 * i - 1) (3 * (k : ℂ) / 4),
    add_comm (2 * i - 1) ((k : ℂ) / 4)]

/-- Theta-function representation of `evenOrderT k i q` for `0 < k`, `i : ℂ`, `q ≠ 0`, and
`‖q‖ < 1`. -/
theorem evenOrderT_eq_theta {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    evenOrderT k i q =
      q ^ ((2 * i - 1) / 2) *
        (ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (2 * i - 1))))
            (-(q ^ (3 * (k : ℂ) / 4 + (2 * i - 1)))) /
          ramanujanTheta (-(q ^ ((k : ℂ) / 4 + (2 * i - 1))))
            (-(q ^ (3 * (k : ℂ) / 4 - (2 * i - 1))))) := by
  have hx0 : q ^ ((2 * i - 1) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 2) (2 * i - 1) (by ring)
  rw [evenOrderT_eq_masterVal hq0, masterVal_eq_theta (norm_q_quarter_lt_one hk hq0 hq) hx0,
    hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
    add_comm (2 * i - 1) (3 * (k : ℂ) / 4), add_comm (2 * i - 1) ((k : ℂ) / 4)]

/-- Convergence of `evenOrderTCF k i q` to `evenOrderT k i q` for `0 < k`, `i : ℂ`, `q ≠ 0`,
`‖q‖ < 1`, and nonzero denominator $q$-products `hden1`, `hden2`. -/
theorem evenOrderTCF_tendsto {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hden1 : qPochhammerInf (q ^ ((k : ℂ) / 4 + (2 * i - 1))) (q ^ k) ≠ 0)
    (hden2 : qPochhammerInf (q ^ (3 * (k : ℂ) / 4 - (2 * i - 1))) (q ^ k) ≠ 0) :
    Tendsto (evenOrderTCF k i q).convs atTop (nhds (evenOrderT k i q)) := by
  have hx0 : q ^ ((2 * i - 1) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 2) (2 * i - 1) (by ring)
  rw [evenOrderTCF, evenOrderT_eq_masterVal hq0]
  refine masterCF_tendsto (norm_q_quarter_lt_one hk hq0 hq) hx0 ?_ ?_
  · rwa [hx2, ← Complex.cpow_add _ _ hq0, q_quarter_four hq0, add_comm (2 * i - 1)]
  · rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, q_quarter_four hq0]

/-- Difference identity for `evenOrderT k i q` with general `{k : ℕ}` and `{i q : ℂ}` under
`0 < k`, `q ≠ 0`, `‖q‖ < 1`, and nonvanishing theta denominators `hA`, `hB`. -/
theorem theorem_1_2_sub {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA : ramanujanTheta (-(q ^ ((k : ℂ) / 4 + (2 * i - 1))))
      (-(q ^ (3 * (k : ℂ) / 4 - (2 * i - 1)))) ≠ 0)
    (hB : ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (2 * i - 1))))
      (-(q ^ (3 * (k : ℂ) / 4 + (2 * i - 1)))) ≠ 0) :
    1 / evenOrderT k i q - evenOrderT k i q =
      (ramanujanPhi (q ^ ((k : ℂ) / 4)) *
          ramanujanTheta (-(q ^ (2 * i - 1))) (-(q ^ ((k : ℂ) / 2 - (2 * i - 1))))) /
        (q ^ ((2 * i - 1) / 2) * ramanujanPsi (q ^ ((k : ℂ) / 2)) *
          ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (2 * i - 1))))
            (-(q ^ ((k : ℂ) / 4 + (2 * i - 1))))) := by
  have hx0 : q ^ ((2 * i - 1) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 2) (2 * i - 1) (by ring)
  have hm := masterVal_sub_inv (norm_q_quarter_lt_one hk hq0 hq) hx0
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
      add_comm (2 * i - 1)])
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
      add_comm (2 * i - 1)])
  rw [evenOrderT_eq_masterVal hq0, hm, hx2, q_quarter_sq hq0, ← Complex.cpow_sub _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, add_comm (2 * i - 1)]

/-- Sum identity for `evenOrderT k i q` with general `{k : ℕ}` and `{i q : ℂ}` under
`0 < k`, `q ≠ 0`, `‖q‖ < 1`, and nonvanishing theta denominators `hA`, `hB`. -/
theorem theorem_1_2_add {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA : ramanujanTheta (-(q ^ ((k : ℂ) / 4 + (2 * i - 1))))
      (-(q ^ (3 * (k : ℂ) / 4 - (2 * i - 1)))) ≠ 0)
    (hB : ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (2 * i - 1))))
      (-(q ^ (3 * (k : ℂ) / 4 + (2 * i - 1)))) ≠ 0) :
    1 / evenOrderT k i q + evenOrderT k i q =
      (ramanujanPhi (-(q ^ ((k : ℂ) / 4))) *
          ramanujanTheta (q ^ (2 * i - 1)) (q ^ ((k : ℂ) / 2 - (2 * i - 1)))) /
        (q ^ ((2 * i - 1) / 2) * ramanujanPsi (q ^ ((k : ℂ) / 2)) *
          ramanujanTheta (-(q ^ ((k : ℂ) / 4 - (2 * i - 1))))
            (-(q ^ ((k : ℂ) / 4 + (2 * i - 1))))) := by
  have hx0 : q ^ ((2 * i - 1) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 2) (2 * i - 1) (by ring)
  have hm := masterVal_add_inv (norm_q_quarter_lt_one hk hq0 hq) hx0
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
      add_comm (2 * i - 1)])
    (by rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
      add_comm (2 * i - 1)])
  rw [evenOrderT_eq_masterVal hq0, hm, hx2, q_quarter_sq hq0, ← Complex.cpow_sub _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, add_comm (2 * i - 1)]

/-- The generalized even-order continued fraction value $U(k, i, q)$ parameterized by `k : ℕ`
and `i q : ℂ`. -/
noncomputable def evenOrderU (k : ℕ) (i q : ℂ) : ℂ :=
  q ^ ((2 * i - 1) / 4) *
    (qPochhammerInf₂ (q ^ (((k : ℂ) - (4 * i - 2)) / 4))
        (q ^ ((3 * (k : ℂ) + (4 * i - 2)) / 4)) (q ^ k) /
      qPochhammerInf₂ (q ^ (((k : ℂ) + (4 * i - 2)) / 4))
        (q ^ ((3 * (k : ℂ) - (4 * i - 2)) / 4)) (q ^ k))

/-- Continued fraction expansion `evenOrderUCF k i q` associated with `evenOrderU k i q`. -/
noncomputable def evenOrderUCF (k : ℕ) (i q : ℂ) : GenContFract ℂ :=
  masterCF (q ^ ((2 * i - 1) / 4)) (q ^ ((k : ℂ) / 4))

private lemma evenOrderU_eq_masterVal {k : ℕ} {i q : ℂ} (hq0 : q ≠ 0) :
    evenOrderU k i q = masterVal (q ^ ((2 * i - 1) / 4)) (q ^ ((k : ℂ) / 4)) := by
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 4) ((2 * i - 1) / 2) (by ring)
  rw [evenOrderU, masterVal_def, hx2, q_quarter_cube hq0, q_quarter_four hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_sub _ _ hq0,
    show (k : ℂ) / 4 - (2 * i - 1) / 2 = ((k : ℂ) - (4 * i - 2)) / 4 by ring,
    show (2 * i - 1) / 2 + 3 * (k : ℂ) / 4 = (3 * (k : ℂ) + (4 * i - 2)) / 4 by ring,
    show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring,
    show 3 * (k : ℂ) / 4 - (2 * i - 1) / 2 = (3 * (k : ℂ) - (4 * i - 2)) / 4 by ring]

/-- Theta-function representation of `evenOrderU k i q` for `0 < k`, `i : ℂ`, `q ≠ 0`, and
`‖q‖ < 1`. -/
theorem evenOrderU_eq_theta {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    evenOrderU k i q =
      q ^ ((2 * i - 1) / 4) *
        (ramanujanTheta (-(q ^ (((k : ℂ) - (4 * i - 2)) / 4)))
            (-(q ^ ((3 * (k : ℂ) + (4 * i - 2)) / 4))) /
          ramanujanTheta (-(q ^ (((k : ℂ) + (4 * i - 2)) / 4)))
            (-(q ^ ((3 * (k : ℂ) - (4 * i - 2)) / 4)))) := by
  have hx0 : q ^ ((2 * i - 1) / 4) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 4) ((2 * i - 1) / 2) (by ring)
  rw [evenOrderU_eq_masterVal hq0, masterVal_eq_theta (norm_q_quarter_lt_one hk hq0 hq) hx0,
    hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
    ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
    show (k : ℂ) / 4 - (2 * i - 1) / 2 = ((k : ℂ) - (4 * i - 2)) / 4 by ring,
    show (2 * i - 1) / 2 + 3 * (k : ℂ) / 4 = (3 * (k : ℂ) + (4 * i - 2)) / 4 by ring,
    show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring,
    show 3 * (k : ℂ) / 4 - (2 * i - 1) / 2 = (3 * (k : ℂ) - (4 * i - 2)) / 4 by ring]

/-- Convergence of `evenOrderUCF k i q` to `evenOrderU k i q` for `0 < k`, `i : ℂ`, `q ≠ 0`,
`‖q‖ < 1`, and nonzero denominator $q$-products `hden1`, `hden2`. -/
theorem evenOrderUCF_tendsto {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hden1 : qPochhammerInf (q ^ (((k : ℂ) + (4 * i - 2)) / 4)) (q ^ k) ≠ 0)
    (hden2 : qPochhammerInf (q ^ ((3 * (k : ℂ) - (4 * i - 2)) / 4)) (q ^ k) ≠ 0) :
    Tendsto (evenOrderUCF k i q).convs atTop (nhds (evenOrderU k i q)) := by
  have hx0 : q ^ ((2 * i - 1) / 4) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 4) ((2 * i - 1) / 2) (by ring)
  rw [evenOrderUCF, evenOrderU_eq_masterVal hq0]
  refine masterCF_tendsto (norm_q_quarter_lt_one hk hq0 hq) hx0 ?_ ?_
  · rwa [hx2, ← Complex.cpow_add _ _ hq0, q_quarter_four hq0,
      show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring]
  · rwa [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, q_quarter_four hq0,
      show 3 * (k : ℂ) / 4 - (2 * i - 1) / 2 = (3 * (k : ℂ) - (4 * i - 2)) / 4 by ring]

/-- Difference identity for `evenOrderU k i q` with general `{k : ℕ}` and `{i q : ℂ}` under
`0 < k`, `q ≠ 0`, `‖q‖ < 1`, and nonvanishing theta denominators `hA`, `hB`. -/
theorem theorem_1_3_sub {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA : ramanujanTheta (-(q ^ (((k : ℂ) + (4 * i - 2)) / 4)))
      (-(q ^ ((3 * (k : ℂ) - (4 * i - 2)) / 4))) ≠ 0)
    (hB : ramanujanTheta (-(q ^ (((k : ℂ) - (4 * i - 2)) / 4)))
      (-(q ^ ((3 * (k : ℂ) + (4 * i - 2)) / 4))) ≠ 0) :
    1 / evenOrderU k i q - evenOrderU k i q =
      (ramanujanPhi (q ^ ((k : ℂ) / 4)) *
          ramanujanTheta (-(q ^ ((2 * i - 1) / 2))) (-(q ^ (((k : ℂ) - (2 * i - 1)) / 2)))) /
        (q ^ ((2 * i - 1) / 4) * ramanujanPsi (q ^ ((k : ℂ) / 2)) *
          ramanujanTheta (-(q ^ (((k : ℂ) - (4 * i - 2)) / 4)))
            (-(q ^ (((k : ℂ) + (4 * i - 2)) / 4)))) := by
  have hx0 : q ^ ((2 * i - 1) / 4) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 4) ((2 * i - 1) / 2) (by ring)
  have hm := masterVal_sub_inv (norm_q_quarter_lt_one hk hq0 hq) hx0
    (by
      rw [hx2, q_quarter_cube hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
        show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring,
        show 3 * (k : ℂ) / 4 - (2 * i - 1) / 2 = (3 * (k : ℂ) - (4 * i - 2)) / 4 by ring]
      exact hA)
    (by
      rw [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
        show (k : ℂ) / 4 - (2 * i - 1) / 2 = ((k : ℂ) - (4 * i - 2)) / 4 by ring,
        show (2 * i - 1) / 2 + 3 * (k : ℂ) / 4 = (3 * (k : ℂ) + (4 * i - 2)) / 4 by ring]
      exact hB)
  rw [evenOrderU_eq_masterVal hq0, hm, hx2, q_quarter_sq hq0, ← Complex.cpow_sub _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
    show (k : ℂ) / 2 - (2 * i - 1) / 2 = ((k : ℂ) - (2 * i - 1)) / 2 by ring,
    show (k : ℂ) / 4 - (2 * i - 1) / 2 = ((k : ℂ) - (4 * i - 2)) / 4 by ring,
    show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring]

/-- Sum identity for `evenOrderU k i q` with general `{k : ℕ}` and `{i q : ℂ}` under
`0 < k`, `q ≠ 0`, `‖q‖ < 1`, and nonvanishing theta denominators `hA`, `hB`. -/
theorem theorem_1_3_add {k : ℕ} {i q : ℂ} (hk : 0 < k) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hA : ramanujanTheta (-(q ^ (((k : ℂ) + (4 * i - 2)) / 4)))
      (-(q ^ ((3 * (k : ℂ) - (4 * i - 2)) / 4))) ≠ 0)
    (hB : ramanujanTheta (-(q ^ (((k : ℂ) - (4 * i - 2)) / 4)))
      (-(q ^ ((3 * (k : ℂ) + (4 * i - 2)) / 4))) ≠ 0) :
    1 / evenOrderU k i q + evenOrderU k i q =
      (ramanujanPhi (-(q ^ ((k : ℂ) / 4))) *
          ramanujanTheta (q ^ ((2 * i - 1) / 2)) (q ^ (((k : ℂ) - (2 * i - 1)) / 2))) /
        (q ^ ((2 * i - 1) / 4) * ramanujanPsi (q ^ ((k : ℂ) / 2)) *
          ramanujanTheta (-(q ^ (((k : ℂ) - (4 * i - 2)) / 4)))
            (-(q ^ (((k : ℂ) + (4 * i - 2)) / 4)))) := by
  have hx0 : q ^ ((2 * i - 1) / 4) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hx2 := q_cpow_sq hq0 ((2 * i - 1) / 4) ((2 * i - 1) / 2) (by ring)
  have hm := masterVal_add_inv (norm_q_quarter_lt_one hk hq0 hq) hx0
    (by
      rw [hx2, q_quarter_cube hq0, ← Complex.cpow_add _ _ hq0, ← Complex.cpow_sub _ _ hq0,
        show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring,
        show 3 * (k : ℂ) / 4 - (2 * i - 1) / 2 = (3 * (k : ℂ) - (4 * i - 2)) / 4 by ring]
      exact hA)
    (by
      rw [hx2, q_quarter_cube hq0, ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
        show (k : ℂ) / 4 - (2 * i - 1) / 2 = ((k : ℂ) - (4 * i - 2)) / 4 by ring,
        show (2 * i - 1) / 2 + 3 * (k : ℂ) / 4 = (3 * (k : ℂ) + (4 * i - 2)) / 4 by ring]
      exact hB)
  rw [evenOrderU_eq_masterVal hq0, hm, hx2, q_quarter_sq hq0, ← Complex.cpow_sub _ _ hq0,
    ← Complex.cpow_sub _ _ hq0, ← Complex.cpow_add _ _ hq0,
    show (k : ℂ) / 2 - (2 * i - 1) / 2 = ((k : ℂ) - (2 * i - 1)) / 2 by ring,
    show (k : ℂ) / 4 - (2 * i - 1) / 2 = ((k : ℂ) - (4 * i - 2)) / 4 by ring,
    show (2 * i - 1) / 2 + (k : ℂ) / 4 = ((k : ℂ) + (4 * i - 2)) / 4 by ring]

/-- Non-vacuous witness instantiating `theorem_1_1_sub` at `q = 1 / 2`, `k = 76`, `i = 1`. -/
theorem continuedFractions_nonvacuous_witness :
    1 / evenOrderS 76 1 (1 / 2) - evenOrderS 76 1 (1 / 2) =
      (ramanujanPhi ((1 / 2 : ℂ) ^ ((76 : ℂ) / 4)) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ (4 * (1 : ℂ) - 2)))
            (-((1 / 2 : ℂ) ^ ((76 : ℂ) / 2 - (4 * (1 : ℂ) - 2))))) /
        ((1 / 2 : ℂ) ^ (2 * (1 : ℂ) - 1) * ramanujanPsi ((1 / 2 : ℂ) ^ ((76 : ℂ) / 2)) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ ((76 : ℂ) / 4 - (4 * (1 : ℂ) - 2))))
            (-((1 / 2 : ℂ) ^ ((76 : ℂ) / 4 + (4 * (1 : ℂ) - 2))))) := by
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq76 : ‖((1 / 2 : ℂ) ^ 76)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq76_nz : qPochhammerInf ((1 / 2 : ℂ) ^ 76) ((1 / 2 : ℂ) ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq76 hq76
  have hA_nz : ramanujanTheta (-((1 / 2 : ℂ) ^ ((76 : ℂ) / 4 + (4 * (1 : ℂ) - 2))))
      (-((1 / 2 : ℂ) ^ (3 * (76 : ℂ) / 4 - (4 * (1 : ℂ) - 2)))) ≠ 0 := by
    have heq1 : ((76 : ℂ) / 4 + (4 * (1 : ℂ) - 2)) = (21 : ℕ) := by norm_num
    have heq2 : (3 * (76 : ℂ) / 4 - (4 * (1 : ℂ) - 2)) = (55 : ℕ) := by norm_num
    rw [heq1, heq2, Complex.cpow_natCast, Complex.cpow_natCast, ramanujanTheta_eq_qPochhammerInf
      (by norm_num), qPochhammerInf₃_def]
    simp only [neg_neg, neg_mul_neg, show (1 / 2 : ℂ) ^ 21 * (1 / 2) ^ 55 = (1 / 2) ^ 76 by ring]
    exact mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq76 (by norm_num))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq76 (by norm_num))) hq76_nz
  have hB_nz : ramanujanTheta (-((1 / 2 : ℂ) ^ ((76 : ℂ) / 4 - (4 * (1 : ℂ) - 2))))
      (-((1 / 2 : ℂ) ^ (3 * (76 : ℂ) / 4 + (4 * (1 : ℂ) - 2)))) ≠ 0 := by
    have heq1 : ((76 : ℂ) / 4 - (4 * (1 : ℂ) - 2)) = (17 : ℕ) := by norm_num
    have heq2 : (3 * (76 : ℂ) / 4 + (4 * (1 : ℂ) - 2)) = (59 : ℕ) := by norm_num
    rw [heq1, heq2, Complex.cpow_natCast, Complex.cpow_natCast, ramanujanTheta_eq_qPochhammerInf
      (by norm_num), qPochhammerInf₃_def]
    simp only [neg_neg, neg_mul_neg, show (1 / 2 : ℂ) ^ 17 * (1 / 2) ^ 59 = (1 / 2) ^ 76 by ring]
    exact mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq76 (by norm_num))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq76 (by norm_num))) hq76_nz
  exact theorem_1_1_sub (k := 76) (i := 1) (by norm_num) hq0 hq hA_nz hB_nz

end Papers.arxiv_2607_13600
