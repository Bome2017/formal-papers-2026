module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.AnalyticKummer

import PaperLib.Analysis.QCalculus.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2611_12688.AsymptoticSectors
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bilateral ${}_0\psi_2$ Identities, Inversion, and Asymptotics (§10)

This module formalizes the second part of §10 of `arXiv:2611.12688v1`
("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

- Proves `qPochhammerInt_neg_eq` and `qPochhammerInt_eq_complexQPochhammer`.
- Proves `qPsi02_zero_eq_qPsi02Zero` ($b = 0$ equality with `qPsi02Zero`, using
  `qPochhammerInt 0 q n = 1` for all $n \in \mathbb{Z}$) and continuity at $b = 0$
  (`tendsto_qPsi02_zero`).
- Proves `\eqref{tempUq}` (`uKumMeromDiscrete_zero_zero` and `uKumDiscrete_zero_zero`), the
  bilateral inversion (`qPsi02Zero_eq_mul_uKumMeromDiscrete` and
  `qPsi02_zero_eq_mul_uKumDiscrete`), and the $z \to 0$ asymptotic expansion
  (`qPsi02Zero_asymptotic` and `qPsi02_zero_asymptotic`) via Theorem 7.1.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory QCalculus TauCeti
open scoped BigOperators Topology

section Helpers

private lemma q_norm_lt_one_bp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_bp {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma one_sub_qpow_succ_ne_zero_bp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun h0 ↦ by
  have hp : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hp
  exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne hp

private lemma int_choose_two_eq_bp (n : ℕ) :
    ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self (m : ℤ)
    have h1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = k := by omega
    have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (k + m) := by
      rw [mul_add 2 k, two_mul k, ← hk]; push_cast; ring
    rw [h1, h2]; omega

end Helpers

section BilateralPsi02

/-- Negative-order identity (`main.tex` L1027):
$(a; q)_{-n} = (-q / a)^n q^{\binom{n}{2}} / (q / a; q)_n$ for $a \ne 0$, $q \ne 0$,
and all $n \in \mathbb{N}$. -/
theorem qPochhammerInt_neg_eq {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    qPochhammerInt a q (-(n : ℤ)) =
      (-q / a) ^ n * q ^ (n.choose 2) / TauCeti.qPochhammer (q / a) q n := by
  cases n with
  | zero => simp [qPochhammerInt_zero]
  | succ m => exact qPochhammerInt_neg_nat ha hq (Nat.succ_ne_zero m)

private lemma qPochhammer_shift_neg_eq {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammer (a * q ^ (-(n : ℤ))) q n =
      (-a / q) ^ n * q ^ (-((n.choose 2 : ℕ) : ℤ)) * TauCeti.qPochhammer (q / a) q n := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hrev : (∏ k ∈ Finset.range n, (1 - a * q ^ (-(n : ℤ)) * q ^ k)) =
      ∏ j ∈ Finset.range n, (1 - a * q ^ (-((j + 1 : ℕ) : ℤ))) := by
    refine Finset.prod_bij (fun k _ ↦ n - 1 - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨n - 1 - j, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hexp : -(n : ℤ) + (k : ℤ) = -(((n - 1 - k + 1 : ℕ) : ℤ)) := by omega
    rw [mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq, hexp]
  rw [hrev]
  have hfac : ∀ j ∈ Finset.range n,
      (1 - a * q ^ (-((j + 1 : ℕ) : ℤ))) =
        ((-a / q) * q ^ (-(j : ℤ))) * (1 - q / a * q ^ j) := fun j _ ↦ by
    have hexp1 : -((j + 1 : ℕ) : ℤ) = -(j : ℤ) + (-1 : ℤ) := by push_cast; ring
    rw [hexp1, zpow_add₀ hq, zpow_neg_one, ← zpow_natCast q j, zpow_neg]
    field_simp [ha, hq, zpow_ne_zero j hq]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range,
    show (∏ x ∈ Finset.range n, q ^ (-(x : ℤ))) = q ^ (-((n.choose 2 : ℕ) : ℤ)) by
      have hsum : ∀ m : ℕ, (∏ x ∈ Finset.range m, q ^ (-(x : ℤ))) =
          q ^ (-((m.choose 2 : ℕ) : ℤ)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ, ihm, ← zpow_add₀ hq]
          congr 1; rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
      exact hsum n]

/-- Relation between `qPochhammerInt` and `QCalculus.complexQPochhammer` for all $n \in \mathbb{Z}$
whenever $a \ne 0$, $q \ne 0$, $\lVert q \rVert < 1$, and $(a q^n; q)_\infty \ne 0$. -/
theorem qPochhammerInt_eq_complexQPochhammer {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hq1 : ‖q‖ < 1) {n : ℤ} (hn : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    qPochhammerInt a q n = QCalculus.complexQPochhammer a q (n : ℂ) := by
  rw [QCalculus.complexQPochhammer_def, Complex.cpow_intCast]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, qPochhammerInt_natCast, zpow_natCast]
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hn
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 a m, mul_div_cancel_right₀ _ hn]
  | negSucc m =>
    rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl] at hn ⊢
    rw [qPochhammerInt_neg_eq ha hq]
    have hsh := qPochhammer_shift_neg_eq ha hq (m + 1)
    have hqp_ne : TauCeti.qPochhammer (q / a) q (m + 1) ≠ 0 := fun h0 ↦ by
      rw [TauCeti.qPochhammer_def, Finset.prod_eq_zero_iff] at h0
      obtain ⟨k, hk, hk0⟩ := h0
      have hk_lt := Finset.mem_range.mp hk
      have ha_eq : a = q ^ (k + 1) := by
        have h1 : q / a * q ^ k = 1 := (sub_eq_zero.mp hk0).symm
        rw [pow_succ']; field_simp [ha] at h1 ⊢; exact h1.symm
      have h3 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1
        (a * q ^ (-((m + 1 : ℕ) : ℤ))) (m - k)
      have hpow : a * q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (m - k) = 1 := by
        rw [ha_eq, ← zpow_natCast q (k + 1), ← zpow_natCast q (m - k), ← zpow_add₀ hq,
          ← zpow_add₀ hq]
        have hexp2 : ((k + 1 : ℕ) : ℤ) + -((m + 1 : ℕ) : ℤ) + ((m - k : ℕ) : ℤ) = 0 := by
          omega
        rw [hexp2, zpow_zero]
      rw [hpow, TauCeti.qPochhammerInf_one_left, mul_zero] at h3
      exact hn h3
    have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (a * q ^ (-((m + 1 : ℕ) : ℤ)))
      (m + 1)
    have hexp : a * q ^ (-((m + 1 : ℕ) : ℤ)) * q ^ (m + 1) = a := by
      rw [mul_assoc, ← zpow_natCast q (m + 1), ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]
    rw [hexp] at h1
    have ha_inf' : TauCeti.qPochhammerInf a q ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h1; exact hn h1
    have hinf_eq : TauCeti.qPochhammerInf a q /
        TauCeti.qPochhammerInf (a * q ^ (-((m + 1 : ℕ) : ℤ))) q =
        (TauCeti.qPochhammer (a * q ^ (-((m + 1 : ℕ) : ℤ))) q (m + 1))⁻¹ := by
      rw [h1, div_mul_eq_div_div, div_right_comm, div_self ha_inf', one_div]
    rw [hinf_eq, hsh, mul_inv, mul_inv, zpow_neg, inv_inv, zpow_natCast, div_pow, div_pow,
      neg_pow q (m + 1), neg_pow a (m + 1)]
    field_simp [ha, hq, hqp_ne]
    rw [show ((-1 : ℂ) ^ (m + 1)) ^ 2 = (-1 : ℂ) ^ (2 * (m + 1)) by ring, pow_mul,
      neg_one_sq, one_pow]

/-- Bilateral basic hypergeometric series ${}_0\psi_2(-; a, 0; q, z)$ (equal to
`qPsi02 a 0 q z` via `qPsi02_zero_eq_qPsi02Zero`, and to $\lim_{b \to 0} {}_0\psi_2(-; a, b; q, z)$
via `tendsto_qPsi02_zero`), where $(0; q)_n = 1$ for all $n \in \mathbb{Z}$. -/
noncomputable def qPsi02Zero (a q z : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n * (n - 1)) * z ^ n / qPochhammerInt a q n

/-- Defining formula for `qPsi02Zero`. -/
theorem qPsi02Zero_def (a q z : ℂ) :
    qPsi02Zero a q z = ∑' n : ℤ, q ^ (n * (n - 1)) * z ^ n / qPochhammerInt a q n := by
  unfold qPsi02Zero; rfl

/-- Exact equality `qPsi02 a 0 q z = qPsi02Zero a q z`, since `qPochhammerInt 0 q n = 1` for
all $n \in \mathbb{Z}$. -/
theorem qPsi02_zero_eq_qPsi02Zero (a q z : ℂ) :
    qPsi02 a 0 q z = qPsi02Zero a q z := by
  simp only [qPsi02_def, qPsi02Zero_def, qPochhammerInt_zero_left, mul_one]

private lemma inv_qPochhammerInt_neg_eq {b q : ℂ} (_hb : b ≠ 0) (_hq : q ≠ 0) (m : ℕ) :
    (qPochhammerInt b q (-((m + 1 : ℕ) : ℤ)))⁻¹ =
      ∏ j ∈ Finset.range (m + 1), (1 - b * q ^ (-((j + 1 : ℕ) : ℤ))) := by
  rw [show (-((m + 1 : ℕ) : ℤ)) = Int.negSucc m by omega, qPochhammerInt_negSucc, inv_inv]

private lemma qPochhammerInf_le_one_bp {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TauCeti.qPochhammerInf a r ≤ 1 := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rw [TauCeti.qPochhammerInf_def]
  have h1 : 1 - a ≤ 1 := by linarith
  have hfac_bd : ∀ k : ℕ, 0 ≤ 1 - r ^ (k + 1) * a ∧ 1 - r ^ (k + 1) * a ≤ 1 := fun k ↦ by
    have hk : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
    have hprod1 : r ^ (k + 1) * a ≤ 1 := (mul_le_of_le_one_left ha0 hk).trans ha1
    have hprod0 : 0 ≤ r ^ (k + 1) * a := by positivity
    exact ⟨by linarith, by linarith⟩
  have hprod_le : ∀ k : ℕ, (∏ j ∈ Finset.range k, (1 - r ^ (j + 1) * a)) ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.prod_range_succ]
      have hnn : 0 ≤ ∏ j ∈ Finset.range k, (1 - r ^ (j + 1) * a) :=
        Finset.prod_nonneg fun j _ ↦ (hfac_bd j).1
      exact (mul_le_of_le_one_right hnn (hfac_bd k).2).trans ihk
  have hmul : Multipliable fun k : ℕ ↦ 1 - r ^ (k + 1) * a := by
    have hm := TauCeti.multipliable_one_sub_pow_mul hr_norm a
    exact hm.congr fun k ↦ by ring
  have h2 : ∏' n : ℕ, (1 - r ^ (n + 1) * a) ≤ 1 :=
    le_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall hprod_le)
  have h2_nn : 0 ≤ ∏' n : ℕ, (1 - r ^ (n + 1) * a) :=
    tprod_nonneg fun j ↦ (hfac_bd j).1
  exact (mul_le_of_le_one_left h2_nn h1).trans h2

private lemma norm_qPochhammer_ge_inf {b q : ℂ} (hb : ‖b‖ ≤ 1 / 2) (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf (1 / 2) ‖q‖ ≤ ‖TauCeti.qPochhammer b q m‖ := by
  have hq_norm_lt : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hpos : ∀ k : ℕ, 0 < 1 - (1 / 2 : ℝ) * ‖q‖ ^ k := fun k ↦ by
    have h1 : (1 / 2 : ℝ) * ‖q‖ ^ k ≤ 1 / 2 :=
      mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg q) hq.le)
    linarith
  have hq_le : TauCeti.qPochhammerInf (1 / 2) ‖q‖ ≤ TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ m := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm_lt (1 / 2 : ℝ) m]
    have ha0 : 0 ≤ (1 / 2 : ℝ) * ‖q‖ ^ m := by positivity
    have ha1 : (1 / 2 : ℝ) * ‖q‖ ^ m ≤ 1 :=
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg q) hq.le)).trans
        (by norm_num)
    have hinf_le := qPochhammerInf_le_one_bp ha0 ha1 (norm_nonneg q) hq
    have hqp_nn : 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) ‖q‖ m := by
      rw [TauCeti.qPochhammer_def]; exact Finset.prod_nonneg fun k _ ↦ (hpos k).le
    exact mul_le_of_le_one_right hqp_nn hinf_le
  refine hq_le.trans ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  gcongr
  · exact fun k _ ↦ (hpos k).le
  · calc 1 - (1 / 2 : ℝ) * ‖q‖ ^ _ ≤ 1 - ‖b‖ * ‖q‖ ^ _ := by gcongr
      _ = ‖(1 : ℂ)‖ - ‖b * q ^ _‖ := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ ‖1 - b * q ^ _‖ := norm_sub_norm_le 1 (b * q ^ _)

private lemma summable_norm_pow_mul_qpow_quad {r q : ℝ} (hr : 0 ≤ r) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun m : ℕ ↦ r ^ m * q ^ (m * (m - 1)) := by
  have hK' : ∃ K : ℕ, r * q ^ K ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact ⟨0, by norm_num⟩
    · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hr_pos) hq1
      refine ⟨K, ?_⟩
      calc r * q ^ K ≤ r * ((1 / 2 : ℝ) / r) := by gcongr
        _ = 1 / 2 := mul_div_cancel₀ _ hr_pos.ne'
  obtain ⟨K, hK⟩ := hK'
  rw [← summable_nat_add_iff (K + 1)]
  have hgeom : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hle : K ≤ m + (K + 1) - 1 := by omega
  have hqm : q ^ ((m + (K + 1)) * (m + (K + 1) - 1)) ≤ q ^ ((m + (K + 1)) * K) :=
    pow_le_pow_of_le_one hq0.le hq1.le (Nat.mul_le_mul_left _ hle)
  calc r ^ (m + (K + 1)) * q ^ ((m + (K + 1)) * (m + (K + 1) - 1))
      ≤ r ^ (m + (K + 1)) * q ^ ((m + (K + 1)) * K) := by gcongr
    _ = (r * q ^ K) ^ (m + (K + 1)) := by rw [mul_pow, ← pow_mul, mul_comm K (m + (K + 1))]
    _ ≤ (1 / 2 : ℝ) ^ (m + (K + 1)) := by gcongr
    _ = (1 / 2 : ℝ) ^ (K + 1) * (1 / 2 : ℝ) ^ m := by rw [pow_add, mul_comm]

private lemma zpow_neg_tri_prod (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, x ^ (-((j + 1 : ℕ) : ℤ))) = x ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [Finset.prod_range_succ, ihk, ← zpow_add₀ hx]
    congr 1
    have hmul1 := Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd
    have hmul2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (k + 1)).two_dvd
    zify at hmul1 hmul2 ⊢
    linarith

private lemma qPochhammer_lower_bound_of_pole {a q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha_pole : ∀ k : ℤ, a ≠ q ^ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖TauCeti.qPochhammer a q m‖ := by
  have hinf_ne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k hk ↦ ha_pole (-(k : ℤ)) (by
      rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq]; linear_combination hk)
  have hpos_all : ∀ m : ℕ, 0 < ‖TauCeti.qPochhammer a q m‖ := fun m ↦ by
    rw [norm_pos_iff, TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro k _ hk0
    have h1 : a * q ^ k = 1 := (sub_eq_zero.mp hk0).symm
    exact ha_pole (-(k : ℤ)) (by
      rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq]; linear_combination h1)
  have hlim := (TauCeti.tendsto_qPochhammer hq1 a).norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually
    (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hinf_ne))))
  have hfin : ∃ d : ℝ, 0 < d ∧ ∀ m < N, d ≤ ‖TauCeti.qPochhammer a q m‖ := by
    clear hN
    induction N with
    | zero => exact ⟨1, one_pos, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ N ih =>
      obtain ⟨d, hd0, hdm⟩ := ih
      refine ⟨min d ‖TauCeti.qPochhammer a q N‖, lt_min hd0 (hpos_all N), fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact (min_le_left _ _).trans (hdm m hlt)
      · exact min_le_right _ _
  obtain ⟨d, hd0, hdm⟩ := hfin
  refine ⟨min d (‖TauCeti.qPochhammerInf a q‖ / 2),
    lt_min hd0 (half_pos (norm_pos_iff.mpr hinf_ne)), fun m ↦ ?_⟩
  rcases lt_or_ge m N with hlt | hge
  · exact (min_le_left _ _).trans (hdm m hlt)
  · exact (min_le_right _ _).trans (hN m hge).le

private lemma norm_qPochhammer_neg_prod_le {a q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), ‖1 - a * q ^ (-((j + 1 : ℕ) : ℤ))‖) ≤
      (1 + ‖a‖) ^ (m + 1) * ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hfac : ∀ j ∈ Finset.range (m + 1),
      ‖1 - a * q ^ (-((j + 1 : ℕ) : ℤ))‖ ≤ (1 + ‖a‖) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) :=
    fun j _ ↦ by
      have hqle1 : (1 : ℝ) ≤ ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact one_le_inv_iff₀.mpr ⟨pow_pos hq_pos _, pow_le_one₀ hq_pos.le hq1.le⟩
      calc ‖1 - a * q ^ (-((j + 1 : ℕ) : ℤ))‖
          ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (-((j + 1 : ℕ) : ℤ))‖ := norm_sub_le _ _
        _ = 1 + ‖a‖ * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by rw [norm_one, norm_mul, norm_zpow]
        _ ≤ 1 * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) + ‖a‖ * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
            rw [one_mul]; gcongr
        _ = (1 + ‖a‖) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by ring
  calc (∏ j ∈ Finset.range (m + 1), ‖1 - a * q ^ (-((j + 1 : ℕ) : ℤ))‖)
      ≤ ∏ j ∈ Finset.range (m + 1), ((1 + ‖a‖) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ))) := by
        gcongr with j hj; exact hfac j hj
    _ = (1 + ‖a‖) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (1 + ‖a‖) ^ (m + 1) * ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) := by
        rw [zpow_neg_tri_prod ‖q‖ hq_pos.ne' (m + 1)]

/-- Convergence of the bilateral series `qPsi02 a b q z` to `qPsi02Zero a q z` as $b \to 0$
($b \ne 0$). -/
theorem tendsto_qPsi02_zero {a q z : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha_pole : ∀ k : ℤ, a ≠ q ^ k) (hz : z ≠ 0) :
    Tendsto (fun b : ℂ ↦ qPsi02 a b q z) (𝓝[≠] 0) (𝓝 (qPsi02Zero a q z)) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hq_norm_lt : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  set δ : ℝ := min (1 / 2) (‖z‖ / (4 * (1 + ‖a‖)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_z : 2 * δ * (1 + ‖a‖) / ‖z‖ ≤ 1 / 2 := by
    have hle : δ ≤ ‖z‖ / (4 * (1 + ‖a‖)) := min_le_right _ _
    rw [div_le_iff₀ hz_pos]
    have h1 : δ * (4 * (1 + ‖a‖)) ≤ ‖z‖ := (le_div_iff₀ (by positivity)).mp hle
    linarith
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hδ0 hq1
  have hJ_le : ‖q‖ ^ (J + 1) ≤ δ :=
    (pow_le_pow_of_le_one hq_pos.le hq1.le (Nat.le_succ J)).trans hJ.le
  have hinf_ne : TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm_lt (by norm_num)
  have hinf_nn : 0 ≤ TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ := by
    rw [TauCeti.qPochhammerInf_def]
    refine mul_nonneg (by norm_num) (tprod_nonneg fun k ↦ ?_)
    have : ‖q‖ ^ (k + 1) * (1 / 2 : ℝ) ≤ 1 / 2 :=
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (norm_nonneg q) hq1.le)
    linarith
  have hinf_pos : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) ‖q‖ :=
    lt_of_le_of_ne hinf_nn hinf_ne.symm
  obtain ⟨δ_a, hδa0, hδa_le⟩ := qPochhammer_lower_bound_of_pole hq hq1 ha_pole
  let bound : ℤ → ℝ := fun n ↦ match n with
    | Int.ofNat m => ‖q‖ ^ (m * (m - 1)) * ‖z‖ ^ m / (δ_a * TauCeti.qPochhammerInf (1 / 2) ‖q‖)
    | Int.negSucc m => δ ^ (-(J : ℤ)) * (1 / 2 : ℝ) ^ (m + 1)
  have hbound_sum : Summable bound := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine ((summable_norm_pow_mul_qpow_quad (norm_nonneg z) hq_pos hq1).div_const
        (δ_a * TauCeti.qPochhammerInf (1 / 2) ‖q‖)).congr fun m ↦ by simp only [bound]; ring
    · rw [← summable_nat_add_iff 1]
      refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (δ ^ (-(J : ℤ)) * (1 / 2 : ℝ))).congr fun m ↦ ?_
      change δ ^ (-(J : ℤ)) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m =
        bound (Int.negSucc m)
      simp only [bound, pow_succ']; ring
  let F : ℂ → ℤ → ℂ := fun b n ↦
    q ^ (n * (n - 1)) * z ^ n / (qPochhammerInt a q n * qPochhammerInt b q n)
  let G : ℤ → ℂ := fun n ↦ q ^ (n * (n - 1)) * z ^ n / qPochhammerInt a q n
  have hF_lim : ∀ n : ℤ, Tendsto (F · n) (𝓝[≠] 0) (𝓝 (G n)) := fun n ↦ by
    cases n with
    | ofNat m =>
      have hcont : Continuous fun b : ℂ ↦ TauCeti.qPochhammer b q m := by
        simp_rw [TauCeti.qPochhammer_def]
        induction m with
        | zero => simp [continuous_const]
        | succ k ihk =>
          simp_rw [Finset.prod_range_succ]
          exact ihk.mul (continuous_const.sub (continuous_id.mul continuous_const))
      have h0 : TauCeti.qPochhammer (0 : ℂ) q m = 1 := TauCeti.qPochhammer_zero_left q m
      have hlim : Tendsto (fun b : ℂ ↦
          q ^ ((m : ℤ) * ((m : ℤ) - 1)) * z ^ (m : ℤ) /
            (TauCeti.qPochhammer a q m * TauCeti.qPochhammer b q m)) (𝓝[≠] 0)
          (𝓝 (q ^ ((m : ℤ) * ((m : ℤ) - 1)) * z ^ (m : ℤ) / (TauCeti.qPochhammer a q m * 1))) := by
        refine tendsto_const_nhds.div (tendsto_const_nhds.mul
          ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0]))) ?_
        rw [mul_one, TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
        intro k _ hk0
        have h1 : a * q ^ k = 1 := (sub_eq_zero.mp hk0).symm
        exact ha_pole (-(k : ℤ)) (by
          rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq]; linear_combination h1)
      simpa only [F, G, Int.ofNat_eq_natCast, qPochhammerInt_natCast, mul_one] using hlim
    | negSucc m =>
      have hev : ∀ᶠ b in 𝓝[≠] (0 : ℂ),
          F b (Int.negSucc m) =
            G (Int.negSucc m) *
              ∏ j ∈ Finset.range (m + 1), (1 - b * q ^ (-((j + 1 : ℕ) : ℤ))) := by
        filter_upwards [self_mem_nhdsWithin] with b hb
        dsimp only [F, G]
        rw [div_mul_eq_div_mul_one_div, one_div, Int.negSucc_eq,
          show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl,
          inv_qPochhammerInt_neg_eq hb hq m]
      have hcont : Continuous fun b : ℂ ↦
          ∏ j ∈ Finset.range (m + 1), (1 - b * q ^ (-((j + 1 : ℕ) : ℤ))) := by
        induction m + 1 with
        | zero => simp [continuous_const]
        | succ k ihk =>
          simp_rw [Finset.prod_range_succ]
          exact ihk.mul (continuous_const.sub (continuous_id.mul continuous_const))
      have hlim : Tendsto (fun b : ℂ ↦
          G (Int.negSucc m) * ∏ j ∈ Finset.range (m + 1), (1 - b * q ^ (-((j + 1 : ℕ) : ℤ))))
          (𝓝[≠] 0) (𝓝 (G (Int.negSucc m) * 1)) := by
        refine tendsto_const_nhds.mul ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans ?_)
        simp
      rw [mul_one] at hlim
      exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hF_bd : ∀ᶠ b in 𝓝[≠] (0 : ℂ), ∀ n : ℤ, ‖F b n‖ ≤ bound n := by
    have hmem : {b : ℂ | ‖b‖ ≤ δ} ∈ 𝓝 (0 : ℂ) := by
      simpa only [Metric.closedBall, dist_zero_right] using Metric.closedBall_mem_nhds (0 : ℂ) hδ0
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with b hb_le hb0
    have hb_half : ‖b‖ ≤ 1 / 2 := hb_le.trans hδ_half
    intro n
    cases n with
    | ofNat m =>
      dsimp only [F, bound]
      rw [Int.ofNat_eq_natCast, qPochhammerInt_natCast, qPochhammerInt_natCast,
        norm_div, norm_mul, norm_zpow, norm_mul, norm_zpow, zpow_natCast]
      have hqp : ‖q‖ ^ ((m : ℤ) * ((m : ℤ) - 1)) = ‖q‖ ^ (m * (m - 1)) := by
        cases m with
        | zero => simp
        | succ m =>
          rw [show ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) =
            (((m + 1) * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; simp
      rw [hqp]
      have hden_ge : δ_a * TauCeti.qPochhammerInf (1 / 2) ‖q‖ ≤
          ‖TauCeti.qPochhammer a q m‖ * ‖TauCeti.qPochhammer b q m‖ :=
        mul_le_mul (hδa_le m) (norm_qPochhammer_ge_inf hb_half hq1 m) hinf_pos.le (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hδa0 hinf_pos) hden_ge
    | negSucc m =>
      dsimp only [F, bound]
      rw [div_mul_eq_div_mul_one_div, one_div, Int.negSucc_eq,
        show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl,
        div_eq_mul_inv, inv_qPochhammerInt_neg_eq ha hq m, inv_qPochhammerInt_neg_eq hb0 hq m,
        norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_prod, norm_prod]
      have hprod_a := norm_qPochhammer_neg_prod_le (a := a) hq hq1 m
      have hprod_b : (∏ j ∈ Finset.range (m + 1), ‖1 - b * q ^ (-((j + 1 : ℕ) : ℤ))‖) ≤
          δ ^ (-(J : ℤ)) * (2 * δ) ^ (m + 1) * ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) := by
        have hfac : ∀ j ∈ Finset.range (m + 1),
            ‖1 - b * q ^ (-((j + 1 : ℕ) : ℤ))‖ ≤
              (if j < J then (δ⁻¹ * (2 * δ)) else (2 * δ)) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) :=
          fun j _ ↦ by
            split_ifs with hj
            · have hqle1 : (1 : ℝ) ≤ ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
                rw [zpow_neg, zpow_natCast]
                exact one_le_inv_iff₀.mpr ⟨pow_pos hq_pos _, pow_le_one₀ hq_pos.le hq1.le⟩
              calc ‖1 - b * q ^ (-((j + 1 : ℕ) : ℤ))‖
                  ≤ 1 + ‖b‖ * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
                    simpa [norm_mul, norm_zpow] using
                      norm_sub_le (1 : ℂ) (b * q ^ (-((j + 1 : ℕ) : ℤ)))
                _ ≤ 1 * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) + 1 * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
                    rw [one_mul]
                    exact add_le_add hqle1
                      (mul_le_of_le_one_left (by positivity) (hb_half.trans (by norm_num)))
                _ = (δ⁻¹ * (2 * δ)) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
                    field_simp [hδ0.ne']; ring
            · push Not at hj
              have hqj : ‖q‖ ^ (j + 1) ≤ δ :=
                (pow_le_pow_of_le_one hq_pos.le hq1.le (Nat.add_le_add_right hj 1)).trans hJ_le
              calc ‖1 - b * q ^ (-((j + 1 : ℕ) : ℤ))‖
                  ≤ 1 + ‖b‖ * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
                    simpa [norm_mul, norm_zpow] using
                      norm_sub_le (1 : ℂ) (b * q ^ (-((j + 1 : ℕ) : ℤ)))
                _ = (‖q‖ ^ (j + 1) + ‖b‖) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by
                    rw [add_mul, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq_pos.ne')]
                _ ≤ (2 * δ) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ)) := by gcongr; linarith
        calc (∏ j ∈ Finset.range (m + 1), ‖1 - b * q ^ (-((j + 1 : ℕ) : ℤ))‖)
            ≤ ∏ j ∈ Finset.range (m + 1),
                ((if j < J then (δ⁻¹ * (2 * δ)) else (2 * δ)) * ‖q‖ ^ (-((j + 1 : ℕ) : ℤ))) := by
              gcongr with j hj; exact hfac j hj
          _ = (∏ j ∈ Finset.range (m + 1), if j < J then (δ⁻¹ * (2 * δ)) else (2 * δ)) *
                ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) := by
              rw [Finset.prod_mul_distrib, zpow_neg_tri_prod ‖q‖ hq_pos.ne' (m + 1)]
          _ ≤ (δ ^ (-(J : ℤ)) * (2 * δ) ^ (m + 1)) *
                ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) := by
              gcongr
              have hsplit : ∀ j ∈ Finset.range (m + 1),
                  (if j < J then (δ⁻¹ * (2 * δ)) else (2 * δ)) =
                    (if j < J then δ⁻¹ else 1) * (2 * δ) := fun j _ ↦ by
                split_ifs <;> ring
              rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_range]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hinv_ge : 1 ≤ δ⁻¹ := one_le_inv_iff₀.mpr ⟨hδ0, hδ_half.trans (by norm_num)⟩
              have hsub : (∏ j ∈ Finset.range (m + 1), if j < J then δ⁻¹ else (1 : ℝ)) =
                  ∏ _j ∈ (Finset.range (m + 1)).filter (· < J), δ⁻¹ := by
                rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (m + 1)) (· < J)]
                rw [Finset.prod_congr rfl fun j hj ↦
                    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h,
                  Finset.prod_congr rfl fun j hj ↦
                    ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2,
                  Finset.prod_const_one, mul_one]
              rw [hsub, Finset.prod_const]
              simpa [zpow_neg, zpow_natCast] using pow_le_pow_right₀ hinv_ge (show
                ((Finset.range (m + 1)).filter (· < J)).card ≤ J by
                  calc ((Finset.range (m + 1)).filter (· < J)).card
                      ≤ (Finset.range J).card := Finset.card_le_card fun x hx ↦
                        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
                    _ = J := Finset.card_range J)
      have hexp_q : (-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) =
          (((m + 1) * (m + 2) : ℕ) : ℤ) := by push_cast; ring
      have hmul_even := Nat.div_mul_cancel (Nat.even_mul_succ_self (m + 1)).two_dvd
      have hpow_q : ‖q‖ ^ (((m + 1) * (m + 2) : ℕ) : ℤ) *
          ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) *
          ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) = 1 := by
        rw [← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']
        have h2 : (((m + 1) * (m + 2) : ℕ) : ℤ) =
            2 * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
          exact_mod_cast hmul_even.symm.trans (mul_comm _ 2)
        have hexp0 : (((m + 1) * (m + 2) : ℕ) : ℤ) + (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) +
            (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) = 0 := by linarith
        rw [hexp0, zpow_zero]
      calc ‖q‖ ^ (-((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1)) * ‖z‖ ^ (-((m + 1 : ℕ) : ℤ)) *
            (∏ j ∈ Finset.range (m + 1), ‖1 - a * q ^ (-((j + 1 : ℕ) : ℤ))‖) *
            (∏ j ∈ Finset.range (m + 1), ‖1 - b * q ^ (-((j + 1 : ℕ) : ℤ))‖)
          ≤ ‖q‖ ^ (((m + 1) * (m + 2) : ℕ) : ℤ) * ‖z‖ ^ (-((m + 1 : ℕ) : ℤ)) *
              ((1 + ‖a‖) ^ (m + 1) * ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ))) *
              (δ ^ (-(J : ℤ)) * (2 * δ) ^ (m + 1) *
                ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ))) := by
            rw [hexp_q]; gcongr
        _ = δ ^ (-(J : ℤ)) * (2 * δ * (1 + ‖a‖) / ‖z‖) ^ (m + 1) *
              (‖q‖ ^ (((m + 1) * (m + 2) : ℕ) : ℤ) *
                ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ)) *
                ‖q‖ ^ (-(((m + 1) * (m + 2) / 2 : ℕ) : ℤ))) := by
            simp only [zpow_neg, zpow_natCast, mul_pow, div_eq_mul_inv]; ring
        _ = δ ^ (-(J : ℤ)) * (2 * δ * (1 + ‖a‖) / ‖z‖) ^ (m + 1) := by rw [hpow_q, mul_one]
        _ ≤ δ ^ (-(J : ℤ)) * (1 / 2 : ℝ) ^ (m + 1) := by gcongr
  simpa only [qPsi02_def, qPsi02Zero_def] using
    tendsto_tsum_of_dominated_convergence hbound_sum hF_lim hF_bd

private lemma inv_qPochhammerInf_mul_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℂ} (ha0 : a ≠ 0) (ha_pole : ∀ k : ℤ, a ≠ (q : ℂ) ^ (-k)) (n : ℤ) :
    (TauCeti.qPochhammerInf (a * (q : ℂ) ^ n) (q : ℂ))⁻¹ =
      qPochhammerInt a (q : ℂ) n / TauCeti.qPochhammerInf a (q : ℂ) := by
  have hqnorm := q_norm_lt_one_bp hq0 hq1
  have hq_ne := q_ne_zero_bp hq0
  have ha_inf : TauCeti.qPochhammerInf a (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ ha_pole (k : ℤ) (by
      rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq_ne]; linear_combination hk)
  have han_inf : TauCeti.qPochhammerInf (a * (q : ℂ) ^ n) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ ha_pole (n + (k : ℤ)) (by
      rw [zpow_neg, zpow_add₀ hq_ne, zpow_natCast]
      field_simp [zpow_ne_zero n hq_ne, pow_ne_zero k hq_ne]
      linear_combination hk)
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at han_inf ⊢
    rw [qPochhammerInt_natCast, eq_div_iff ha_inf, inv_mul_eq_iff_eq_mul₀ han_inf,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm a m, mul_comm]
  | negSucc m =>
    rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ)) by push_cast; rfl] at han_inf ⊢
    have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm
      (a * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ))) (m + 1)
    have hexp : a * (q : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) * (q : ℂ) ^ (m + 1) = a := by
      rw [mul_assoc, ← zpow_natCast (q : ℂ) (m + 1), ← zpow_add₀ hq_ne, neg_add_cancel,
        zpow_zero, mul_one]
    rw [hexp] at hinf
    have hsh := qPochhammer_shift_neg_eq ha0 hq_ne (m + 1)
    have hqp_ne : TauCeti.qPochhammer ((q : ℂ) / a) (q : ℂ) (m + 1) ≠ 0 := by
      rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
      intro k _ hk0
      have h1 : (q : ℂ) / a * (q : ℂ) ^ k = 1 := (sub_eq_zero.mp hk0).symm
      apply ha_pole (-((k + 1 : ℕ) : ℤ))
      rw [neg_neg, zpow_natCast, pow_succ']; field_simp [ha0] at h1 ⊢; exact h1.symm
    rw [hsh] at hinf
    rw [eq_div_iff ha_inf, inv_mul_eq_iff_eq_mul₀ han_inf]
    have hmul : qPochhammerInt a (q : ℂ) (-((m + 1 : ℕ) : ℤ)) *
        ((-a / (q : ℂ)) ^ (m + 1) * (q : ℂ) ^ (-(((m + 1).choose 2 : ℕ) : ℤ)) *
          TauCeti.qPochhammer ((q : ℂ) / a) (q : ℂ) (m + 1)) = 1 := by
      rw [qPochhammerInt_neg_eq ha0 hq_ne, zpow_neg, zpow_natCast, div_pow, div_pow,
        neg_pow (q : ℂ) (m + 1), neg_pow a (m + 1)]
      field_simp [ha0, hq_ne, hqp_ne]
      rw [show ((-1 : ℂ) ^ (m + 1)) ^ 2 = (-1 : ℂ) ^ (2 * (m + 1)) by ring, pow_mul,
        neg_one_sq, one_pow]
    rw [hinf]
    linear_combination -TauCeti.qPochhammerInf a (q : ℂ) * hmul

private lemma qPochhammerInt_neg_int {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (ha_pole : ∀ k : ℤ, a ≠ q ^ k) (n : ℤ) :
    qPochhammerInt a q (-n) =
      (-q / a) ^ n * q ^ (n * (n - 1) / 2) / qPochhammerInt (q / a) q n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, qPochhammerInt_neg_eq ha hq, qPochhammerInt_natCast, zpow_natCast,
      ← int_choose_two_eq_bp m, zpow_natCast]
  | negSucc m =>
    rw [Int.negSucc_eq, neg_neg, show ((m : ℤ) + 1) = (((m + 1 : ℕ) : ℤ)) by push_cast; rfl,
      qPochhammerInt_natCast, show -(((m + 1 : ℕ) : ℤ)) = -((m + 1 : ℕ) : ℤ) by rfl,
      qPochhammerInt_neg_eq (div_ne_zero hq ha) hq (m + 1)]
    have hqp_ne : TauCeti.qPochhammer a q (m + 1) ≠ 0 := by
      rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
      intro k _ hk0
      have h1 : a * q ^ k = 1 := (sub_eq_zero.mp hk0).symm
      exact ha_pole (-(k : ℤ)) (by
        rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero k hq]; linear_combination h1)
    have hexp_half : -((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1) / 2 =
        (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
      have h1 : -((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) - 1) =
          (((m + 1) * (m + 2) : ℕ) : ℤ) := by
        push_cast; ring
      rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
    have hexp_diff : (m + 1) * (m + 2) / 2 = (m + 1) + (m + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have he1 : (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := by ring
      rw [he1, Nat.add_mul_div_right _ _ two_pos, add_comm]
    have hpow_q : q ^ (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) =
        q ^ (m + 1) * q ^ ((m + 1).choose 2) := by
      rw [zpow_natCast, hexp_diff, pow_add]
    rw [hexp_half, zpow_neg, zpow_natCast, show q / (q / a) = a by field_simp [ha, hq],
      show -q / (q / a) = -a by field_simp [ha, hq], hpow_q, div_pow,
      neg_pow q (m + 1), neg_pow a (m + 1)]
    field_simp [ha, hq, hqp_ne]
    rw [show ((-1 : ℂ) ^ (m + 1)) ^ 2 = (-1 : ℂ) ^ (2 * (m + 1)) by ring, pow_mul,
      neg_one_sq, one_pow]

private lemma q_div_ne_neg_qpow {q : ℝ} (hq0 : 0 < q) {w : ℂ} (hw : w ≠ 0)
    (hw_pole : ∀ m : ℤ, w ≠ -((q : ℂ) ^ m)) (k : ℤ) :
    (q : ℂ) / w ≠ -((q : ℂ) ^ k) := fun hk ↦
  hw_pole (1 - k) (by
    have hq_ne := q_ne_zero_bp hq0
    rw [zpow_sub₀ hq_ne, zpow_one]
    field_simp [hw, zpow_ne_zero k hq_ne] at hk ⊢
    linear_combination hk)

/-- `\eqref{tempUq}` (`main.tex` L1016-1023, L1036-1038): for $0 < q < 1$, $\lambda \ne 0$,
$x \ne 0$, $\lambda \ne -q^m$ ($m \in \mathbb{Z}$), and $\lambda / x \ne -q^k$ ($k \in \mathbb{Z}$),
$\mathrm{U}_{q,\lambda}^{\mathrm{merom}}(0, 0; x) =
{}_0\psi_2(-; -q/\lambda, 0; q, q^2 x / \lambda^2) / ((-\lambda; q)_\infty \theta_q(\lambda/x))$. -/
theorem uKumMeromDiscrete_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam x : ℂ}
    (hlam : lam ≠ 0) (hx : x ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (_hx_pole : ∀ k : ℤ, lam / x ≠ -((q : ℂ) ^ k)) :
    uKumMeromDiscrete q lam 0 0 x =
      qPsi02Zero (-(q : ℂ) / lam) (q : ℂ) ((q : ℂ) ^ 2 * x / lam ^ 2) /
        (TauCeti.qPochhammerInf (-lam) (q : ℂ) * qThetaFn (q : ℂ) (lam / x)) := by
  have hqnorm := q_norm_lt_one_bp hq0 hq1
  have hq_ne := q_ne_zero_bp hq0
  have ha_pole : ∀ k : ℤ, -lam ≠ (q : ℂ) ^ (-k) := fun k hk ↦
    hlam_pole (-k) (neg_eq_iff_eq_neg.mp hk)
  rw [uKumMeromDiscrete_def, qLaplaceDiscrete_def, ← (Equiv.neg ℤ).tsum_eq, qPsi02Zero_def,
    div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  change qBorelMerom (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0)
      ((q : ℂ) ^ (-n) * lam / (q : ℂ)) / qThetaFn (q : ℂ) ((q : ℂ) ^ (-n) * lam / x) = _
  have hbm : qBorelMerom (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0)
      ((q : ℂ) ^ (-n) * lam / (q : ℂ)) =
      (TauCeti.qPochhammerInf (-((q : ℂ) ^ (-n) * lam)) (q : ℂ))⁻¹ :=
    qBorelMerom_zero_zero_eq_inv_qPochhammerInf hq0 hq1 fun m hm ↦ by
      apply hlam_pole (n - (m : ℤ))
      rw [zpow_sub₀ hq_ne, zpow_natCast]
      rw [zpow_neg, zpow_neg, zpow_natCast] at hm
      field_simp [zpow_ne_zero n hq_ne, pow_ne_zero m hq_ne] at hm ⊢
      linear_combination hm
  rw [mul_comm ((q : ℂ) ^ (-n)) lam, ← neg_mul] at hbm
  rw [mul_comm ((q : ℂ) ^ (-n)) lam, hbm, inv_qPochhammerInf_mul_qpow hq0 hq1
    (neg_ne_zero.mpr hlam) ha_pole (-n)]
  have hth := qThetaFn_qpow_mul hqnorm hq_ne (-n) (div_ne_zero hlam hx)
  rw [show (q : ℂ) ^ (-n) * (lam / x) = lam * (q : ℂ) ^ (-n) / x by ring] at hth
  rw [hth]
  have hqpi := qPochhammerInt_neg_int (neg_ne_zero.mpr hlam) hq_ne
    (fun k hm ↦ hlam_pole k (neg_eq_iff_eq_neg.mp hm)) n
  rw [show -(q : ℂ) / (-lam) = (q : ℂ) / lam by ring,
    show (q : ℂ) / (-lam) = -(q : ℂ) / lam by ring] at hqpi
  rw [hqpi, neg_neg]
  have h1 : (n : ℤ) * ((n : ℤ) - 1) / 2 + (-n) * (-n - 1) / 2 = n * (n - 1) + n := by
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self n
    have hdiv1 : n * (n - 1) / 2 = c := by omega
    have hmul2 : (-n) * (-n - 1) = 2 * (c + n) := by linarith
    have hdiv2 : (-n) * (-n - 1) / 2 = c + n := by omega
    linarith
  have hpow_q : (q : ℂ) ^ (n * (n - 1) / 2) / (q : ℂ) ^ (-((-n) * (-n - 1) / 2)) =
      (q : ℂ) ^ (n * (n - 1)) * (q : ℂ) ^ n := by
    rw [div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ hq_ne, ← zpow_add₀ hq_ne]
    congr 1
  have hnum : ((q : ℂ) / lam) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) /
      ((lam / x) ^ n * (q : ℂ) ^ (-((-n) * (-n - 1) / 2))) =
      (q : ℂ) ^ (n * (n - 1)) * ((q : ℂ) ^ 2 * x / lam ^ 2) ^ n := by
    rw [show ((q : ℂ) / lam) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) /
        ((lam / x) ^ n * (q : ℂ) ^ (-((-n) * (-n - 1) / 2))) =
      (((q : ℂ) / lam) ^ n / (lam / x) ^ n) *
        ((q : ℂ) ^ (n * (n - 1) / 2) / (q : ℂ) ^ (-((-n) * (-n - 1) / 2))) by ring, hpow_q]
    rw [div_zpow, div_zpow, div_zpow, mul_zpow, ← zpow_natCast (q : ℂ) 2, ← zpow_natCast lam 2,
      ← zpow_mul, ← zpow_mul, show ((2 : ℕ) : ℤ) * n = n + n by push_cast; ring,
      zpow_add₀ hq_ne, zpow_add₀ hlam]
    field_simp [hlam, hx, hq_ne, zpow_ne_zero n hlam, zpow_ne_zero n hx, zpow_ne_zero n hq_ne]
  rw [show ((q : ℂ) / lam) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) /
      qPochhammerInt (-(q : ℂ) / lam) (q : ℂ) n /
      TauCeti.qPochhammerInf (-lam) (q : ℂ) /
      ((lam / x) ^ n * (q : ℂ) ^ (-((-n) * (-n - 1) / 2)) * qThetaFn (q : ℂ) (lam / x)) =
    (((q : ℂ) / lam) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) /
      ((lam / x) ^ n * (q : ℂ) ^ (-((-n) * (-n - 1) / 2)))) /
      qPochhammerInt (-(q : ℂ) / lam) (q : ℂ) n *
      (TauCeti.qPochhammerInf (-lam) (q : ℂ) * qThetaFn (q : ℂ) (lam / x))⁻¹ by ring, hnum]

/-- `\eqref{tempUq}` (`main.tex` L1016-1023, L1036-1038) directly for `uKumDiscrete` and
`qPsi02`: for $0 < q < 1$, $\lambda \ne 0$, $x \ne 0$, $\lambda \ne -q^m$ ($m \in \mathbb{Z}$),
and $\lambda / x \ne -q^k$ ($k \in \mathbb{Z}$), $\mathrm{U}_{q,\lambda}(0, 0; x) =
{}_0\psi_2(-; -q/\lambda, 0; q, q^2 x / \lambda^2) / ((-\lambda; q)_\infty \theta_q(\lambda/x))$. -/
theorem uKumDiscrete_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {lam x : ℂ}
    (hlam : lam ≠ 0) (hx : x ≠ 0) (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hx_pole : ∀ k : ℤ, lam / x ≠ -((q : ℂ) ^ k)) :
    uKumDiscrete q lam 0 0 x =
      qPsi02 (-(q : ℂ) / lam) 0 (q : ℂ) ((q : ℂ) ^ 2 * x / lam ^ 2) /
        (TauCeti.qPochhammerInf (-lam) (q : ℂ) * qThetaFn (q : ℂ) (lam / x)) := by
  rw [← uKumMeromDiscrete_eq_uKumDiscrete, qPsi02_zero_eq_qPsi02Zero]
  exact uKumMeromDiscrete_zero_zero hq0 hq1 hlam hx hlam_pole hx_pole

/-- Bilateral inversion (`main.tex` L1042-1047):
${}_0\psi_2(-; a, 0; q, z) = (q/a; q)_\infty \theta_q(-z/a)
\mathrm{U}_{q,-q/a}^{\mathrm{merom}}(0, 0; z / a^2)$. -/
theorem qPsi02Zero_eq_mul_uKumMeromDiscrete {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a z : ℂ}
    (ha : a ≠ 0) (hz : z ≠ 0) (ha_pole : ∀ m : ℤ, a ≠ (q : ℂ) ^ m)
    (hz_pole : ∀ k : ℤ, -z / a ≠ -((q : ℂ) ^ k)) :
    qPsi02Zero a (q : ℂ) z =
      TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) * qThetaFn (q : ℂ) (-z / a) *
        uKumMeromDiscrete q (-(q : ℂ) / a) 0 0 (z / a ^ 2) := by
  have hqnorm := q_norm_lt_one_bp hq0 hq1
  have hq_ne := q_ne_zero_bp hq0
  have hlam : -(q : ℂ) / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq_ne) ha
  have hx : z / a ^ 2 ≠ 0 := div_ne_zero hz (pow_ne_zero 2 ha)
  have hlam_pole : ∀ m : ℤ, -(q : ℂ) / a ≠ -((q : ℂ) ^ m) := fun m hm ↦
    ha_pole (1 - m) (by
      rw [zpow_sub₀ hq_ne, zpow_one]
      have h1 : a * (q : ℂ) ^ m = (q : ℂ) := by
        field_simp [ha, zpow_ne_zero m hq_ne] at hm; linear_combination hm
      field_simp [zpow_ne_zero m hq_ne]; exact h1)
  have hrew : (-(q : ℂ) / a) / (z / a ^ 2) = (q : ℂ) / (-z / a) := by
    field_simp [ha, hz]
  have hx_pole : ∀ k : ℤ, (-(q : ℂ) / a) / (z / a ^ 2) ≠ -((q : ℂ) ^ k) := by
    rw [hrew]
    exact q_div_ne_neg_qpow hq0 (div_ne_zero (neg_ne_zero.mpr hz) ha) hz_pole
  have hmain := uKumMeromDiscrete_zero_zero hq0 hq1 hlam hx hlam_pole hx_pole
  have hth_eq : qThetaFn (q : ℂ) ((-(q : ℂ) / a) / (z / a ^ 2)) = qThetaFn (q : ℂ) (-z / a) := by
    rw [hrew, qThetaFn_q_div hqnorm hq_ne (div_ne_zero (neg_ne_zero.mpr hz) ha)]
  rw [hmain, hth_eq, show -(q : ℂ) / (-(q : ℂ) / a) = a by field_simp [ha, hq_ne],
    show (q : ℂ) ^ 2 * (z / a ^ 2) / (-(q : ℂ) / a) ^ 2 = z by field_simp [ha, hq_ne],
    show -(-(q : ℂ) / a) = (q : ℂ) / a by ring]
  have hinf_ne : TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ ha_pole (1 + (k : ℤ)) (by
      rw [zpow_add₀ hq_ne, zpow_one, zpow_natCast]
      have h1 : a = (q : ℂ) * (q : ℂ) ^ k := by
        field_simp [ha] at hk; exact hk.symm
      exact h1)
  have hth_ne : qThetaFn (q : ℂ) (-z / a) ≠ 0 :=
    qThetaFn_ne_zero hqnorm (div_ne_zero (neg_ne_zero.mpr hz) ha) hz_pole
  have hth_ne' : qThetaFn (q : ℂ) (-(z / a)) ≠ 0 := by simpa only [neg_div] using hth_ne
  field_simp [hinf_ne, hth_ne, hth_ne']

/-- Bilateral inversion (`main.tex` L1042-1047) directly for `qPsi02 a 0 q z` and
`uKumDiscrete`: ${}_0\psi_2(-; a, 0; q, z) = (q/a; q)_\infty \theta_q(-z/a)
\mathrm{U}_{q,-q/a}(0, 0; z / a^2)$. -/
theorem qPsi02_zero_eq_mul_uKumDiscrete {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a z : ℂ}
    (ha : a ≠ 0) (hz : z ≠ 0) (ha_pole : ∀ m : ℤ, a ≠ (q : ℂ) ^ m)
    (hz_pole : ∀ k : ℤ, -z / a ≠ -((q : ℂ) ^ k)) :
    qPsi02 a 0 (q : ℂ) z =
      TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) * qThetaFn (q : ℂ) (-z / a) *
        uKumDiscrete q (-(q : ℂ) / a) 0 0 (z / a ^ 2) := by
  rw [qPsi02_zero_eq_qPsi02Zero, ← uKumMeromDiscrete_eq_uKumDiscrete]
  exact qPsi02Zero_eq_mul_uKumMeromDiscrete hq0 hq1 ha hz ha_pole hz_pole

/-- Asymptotic expansion as $z \to 0$ for `qPsi02Zero` (`main.tex` L1042-1047, using Theorem 7.1):
for $a \in \mathbb{C} \setminus (\{0\} \cup q^{\mathbb{Z}})$ and $z \ne 0$ in any proper sector
$|\arg(-z / a)| < \theta < \pi$ small enough,
${}_0\psi_2(-; a, 0; q, z) = (q/a; q)_\infty \theta_q(-z/a)
\left(\sum_{n=0}^{N-1} \frac{q^{-\binom{n}{2}} (-z / a^2)^n}{(q; q)_n} + O(z^N)\right)$. -/
theorem qPsi02Zero_asymptotic {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) {a : ℂ} (ha : a ≠ 0)
    (ha_pole : ∀ m : ℤ, a ≠ (q : ℂ) ^ m) (N : ℕ) :
    ∃ (R C : ℝ), 0 < R ∧ 0 < C ∧
      ∀ {z : ℂ}, z ≠ 0 → -z / a ∈ Complex.openSector θ → ‖z‖ < R →
        ‖qPsi02Zero a (q : ℂ) z -
          TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) *
            qThetaFn (q : ℂ) (-z / a) *
            ∑ n ∈ Finset.range N,
              (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-z / a ^ 2) ^ n /
                TauCeti.qPochhammer (q : ℂ) (q : ℂ) n‖ ≤
          C * ‖TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) *
            qThetaFn (q : ℂ) (-z / a)‖ * ‖z‖ ^ N := by
  have hq_ne := q_ne_zero_bp hq0
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1
    (by positivity : 0 < ‖(0 : ℂ) + 0‖ + 1) (by positivity : 0 < ‖(0 : ℂ) * 0‖ + 1)
    (norm_twoPhi0ACoeff_le 0 0) (norm_twoPhi0BCoeff_le 0 0)
  set lam : ℂ := -(q : ℂ) / a
  have hlam0 : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq_ne) ha
  have hlam_pole : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k) := fun k hk ↦ ha_pole (1 - k) (by
    rw [zpow_sub₀ hq_ne, zpow_one]
    have h1 : a * (q : ℂ) ^ k = (q : ℂ) := by
      dsimp only [lam] at hk
      field_simp [ha, zpow_ne_zero k hq_ne] at hk
      linear_combination hk
    field_simp [zpow_ne_zero k hq_ne]; exact h1)
  have hO_rem := ySolDiscrete_isBigO_remainder hq0 hq1 hlam0 hlam_pole hM.le hD hθ0 hθ
    (twoPhi0ACoeff_zero 0 0) (twoPhi0BCoeff_zero 0 0) hsum N
  let φ : ℂ → ℂ := fun z ↦ z / ((q : ℂ) * a ^ 2)
  have hφ_tend :
      Tendsto φ (𝓝[(fun z : ℂ ↦ -z / a) ⁻¹' Complex.openSector θ] 0)
        (𝓝[(fun w : ℂ ↦ w / lam) ⁻¹' Complex.openSector θ] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto φ (𝓝 0) (𝓝 0) := by
        simpa [φ] using ((continuousAt_id (x := (0 : ℂ))).div_const ((q : ℂ) * a ^ 2)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      change φ z / lam ∈ Complex.openSector θ
      have hdiv : φ z / lam = (((q ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (-z / a) := by
        dsimp only [φ, lam]
        push_cast
        field_simp [hq_ne, ha]
      rw [hdiv, Complex.ofReal_mul_mem_openSector_iff (inv_pos.mpr (sq_pos_of_pos hq0))]
      exact hz
  have hO_comp := hO_rem.comp_tendsto hφ_tend
  have hO_pow :
      (fun z : ℂ ↦ (φ z) ^ N) =O[𝓝[(fun z : ℂ ↦ -z / a) ⁻¹' Complex.openSector θ] 0]
        (fun z : ℂ ↦ z ^ N) := by
    refine Asymptotics.IsBigO.of_bound (‖((q : ℂ) * a ^ 2)⁻¹‖ ^ N) (Eventually.of_forall fun z ↦ ?_)
    dsimp only [φ]
    rw [div_eq_mul_inv, mul_pow, norm_mul, norm_pow, norm_pow, mul_comm (‖z‖ ^ N)]
  have hO := hO_comp.trans hO_pow
  obtain ⟨C₀, hC₀_ev⟩ := hO.bound
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀_ev
  obtain ⟨R, hR_pos, hR_bd⟩ := hC₀_ev
  have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set R' : ℝ := min R (q / D * (q * ‖a‖ ^ 2))
  have hR'_pos : 0 < R' := lt_min hR_pos (by positivity)
  refine ⟨R', C, hR'_pos, hC_pos, fun {z} hz0 hz_sec hz_lt ↦ ?_⟩
  have hz_lt_R : ‖z‖ < R := hz_lt.trans_le (min_le_left _ _)
  have hz_lt_rad : ‖z‖ < q / D * (q * ‖a‖ ^ 2) := hz_lt.trans_le (min_le_right _ _)
  have hz_slit : -z / a ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane hθ.le hz_sec
  have hz_pole : ∀ k : ℤ, -z / a ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    have hmem := hz_slit
    rw [hk] at hmem
    rcases hmem with hre | him
    · rw [← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre
      linarith [zpow_pos hq0 k]
    · simp [← Complex.ofReal_zpow] at him
  have hinv := qPsi02Zero_eq_mul_uKumMeromDiscrete hq0 hq1 ha hz0 ha_pole hz_pole
  have hφ_ne : φ z ≠ 0 := div_ne_zero hz0 (mul_ne_zero hq_ne (pow_ne_zero 2 ha))
  have hφ_pole : ∀ k : ℤ, lam / ((q : ℂ) * φ z) ≠ -((q : ℂ) ^ k) := by
    rw [show lam / ((q : ℂ) * φ z) = (q : ℂ) / (-z / a) by
      dsimp only [φ, lam]; field_simp [hq_ne, ha, hz0]]
    exact q_div_ne_neg_qpow hq0 (div_ne_zero (neg_ne_zero.mpr hz0) ha) hz_pole
  have hφ_rad : ‖φ z‖ < q / D := by
    have hφ_norm : ‖φ z‖ = ‖z‖ / (q * ‖a‖ ^ 2) := by
      dsimp only [φ]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, norm_pow]
    rw [hφ_norm, div_lt_iff₀ (by positivity)]
    exact hz_lt_rad
  have huk : uKumMeromDiscrete q lam 0 0 (z / a ^ 2) =
      ySolDiscrete q lam (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) (φ z) := by
    rw [show z / a ^ 2 = (q : ℂ) * φ z by dsimp only [φ]; field_simp [hq_ne, ha]]
    exact uKumMeromDiscrete_eq_ySolDiscrete hq0 hq1 hM.le hD hlam0 hlam_pole
      0 0 hsum hφ_ne hφ_pole hφ_rad
  have hrem_eq :
      remainderDiscrete q lam (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) N (φ z) =
        ySolDiscrete q lam (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) (φ z) -
          ∑ n ∈ Finset.range N, (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-z / a ^ 2) ^ n /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n := by
    rw [remainderDiscrete_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [cCoeff_twoPhi0 (one_sub_qpow_succ_ne_zero_bp hq0 hq1) 0 0 n,
      TauCeti.qPochhammer_zero_left, mul_one,
      show -(q : ℂ) * φ z = -z / a ^ 2 by dsimp only [φ]; field_simp [hq_ne, ha]]
    ring
  have hdiff_eq :
      qPsi02Zero a (q : ℂ) z -
        TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) * qThetaFn (q : ℂ) (-z / a) *
          ∑ n ∈ Finset.range N,
            (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-z / a ^ 2) ^ n /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) n =
      (TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) * qThetaFn (q : ℂ) (-z / a)) *
        remainderDiscrete q lam (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) N (φ z) := by
    rw [hinv, huk, hrem_eq]; ring
  have hrem_bd :
      ‖remainderDiscrete q lam (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) N (φ z)‖ ≤
        C * ‖z‖ ^ N := by
    have h0 := hR_bd (by simpa [dist_zero_right] using hz_lt_R) hz_sec
    rw [norm_pow] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
  rw [hdiff_eq, norm_mul]
  calc ‖TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) * qThetaFn (q : ℂ) (-z / a)‖ *
        ‖remainderDiscrete q lam (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) N (φ z)‖
      ≤ ‖TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) * qThetaFn (q : ℂ) (-z / a)‖ *
          (C * ‖z‖ ^ N) := by gcongr
    _ = C * ‖TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) *
          qThetaFn (q : ℂ) (-z / a)‖ * ‖z‖ ^ N := by ring

/-- Asymptotic expansion as $z \to 0$ directly for `qPsi02 a 0 (q : ℂ) z`
(`main.tex` L1042-1047, using Theorem 7.1): for
$a \in \mathbb{C} \setminus (\{0\} \cup q^{\mathbb{Z}})$ and $z \ne 0$ in any proper sector
$|\arg(-z / a)| < \theta < \pi$ small enough,
${}_0\psi_2(-; a, 0; q, z) = (q/a; q)_\infty \theta_q(-z/a)
\left(\sum_{n=0}^{N-1} \frac{q^{-\binom{n}{2}} (-z / a^2)^n}{(q; q)_n} + O(z^N)\right)$. -/
theorem qPsi02_zero_asymptotic {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hθ0 : 0 < θ) (hθ : θ < Real.pi) {a : ℂ} (ha : a ≠ 0)
    (ha_pole : ∀ m : ℤ, a ≠ (q : ℂ) ^ m) (N : ℕ) :
    ∃ (R C : ℝ), 0 < R ∧ 0 < C ∧
      ∀ {z : ℂ}, z ≠ 0 → -z / a ∈ Complex.openSector θ → ‖z‖ < R →
        ‖qPsi02 a 0 (q : ℂ) z -
          TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) *
            qThetaFn (q : ℂ) (-z / a) *
            ∑ n ∈ Finset.range N,
              (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (-z / a ^ 2) ^ n /
                TauCeti.qPochhammer (q : ℂ) (q : ℂ) n‖ ≤
          C * ‖TauCeti.qPochhammerInf ((q : ℂ) / a) (q : ℂ) *
            qThetaFn (q : ℂ) (-z / a)‖ * ‖z‖ ^ N := by
  simpa only [qPsi02_zero_eq_qPsi02Zero] using
    qPsi02Zero_asymptotic hq0 hq1 hθ0 hθ ha ha_pole N

end BilateralPsi02

end Papers.arxiv_2611_12688
