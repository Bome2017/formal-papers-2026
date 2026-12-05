module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2610_20135.Defs
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import PaperLib.Analysis.QCalculus.QGauss
import Papers.arxiv_2610_20135.MockThetaAnalytic
import Papers.arxiv_2610_20135.MockThetaWatsonBailey
import Papers.arxiv_2610_20135.OpenDiscEval

/-!
# Jacobi Theta and Third-Order Appell--Lerch Functional Equations

Definitions and functional equations for the bilateral Jacobi theta function `jTheta`, the
third-order Appell--Lerch sums `appellLerchA3`, `appellLerchM3`, `appellLerchE`, `appellLerchF`,
and the master invariant `appellLerchH1`, together with bridges to Ramanujan's third-order mock
theta functions $f(q)$, $\omega(q)$, and $\psi(-q)$ on the open disc $\lVert z \rVert < 1 / 32$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `jTheta`, `appellLerchA3`, `appellLerchM3`, `appellLerchE`, `appellLerchF`, `appellLerchH1`:
  bilateral theta and Appell--Lerch series (`jTheta_summable`, `appellLerchA3_summable`,
  `appellLerchE_summable`).
* `jTheta_shift`, `jTheta_inv`, `jTheta_two_dissection`, `jTheta_eq_qPochhammerInf`:
  fundamental theta identities.
* `appellLerchM3_shift`, `appellLerchE_quartic_shift`, `appellLerchF_quartic_shift`,
  `appellLerchH1_quartic_shift`: Appell--Lerch shift equations.
* `evalAt_mockThetaF_eq_appellLerchM3`, `evalAt_mockThetaOmega_eq_appellLerchM3`,
  `evalAt_mockThetaPsi_neg_eq_appellLerchM3`: mock theta function bridges.

## Source correspondence

Supporting theta and Appell--Lerch framework for Section 2 (`\label{thm:watson}`, `\eqref{W1}`,
`\eqref{W2}`) of `UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries

/-! ### Bilateral Theta and Appell--Lerch Definitions -/

/-- Bilateral Jacobi theta series $\sum_{r \in \mathbb{Z}} (-1)^r q^{r(r - 1)/2} a^r$. -/
noncomputable def jTheta (a q : ℂ) : ℂ :=
  ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * a ^ r

/-- Unapplied definitional equation for `jTheta`. -/
theorem jTheta_def (a q : ℂ) :
    jTheta a q = ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * a ^ r := by rfl

/-- Bilateral third-order Appell--Lerch sum
$A_3(x, Q) = \sum_{n \in \mathbb{Z}} (-1)^n Q^{3n(n+1)/2} / (1 - x Q^n)$. -/
noncomputable def appellLerchA3 (x Q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - x * Q ^ n)

/-- Unapplied definitional equation for `appellLerchA3`. -/
theorem appellLerchA3_def (x Q : ℂ) :
    appellLerchA3 x Q = ∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - x * Q ^ n) := by
  rfl

/-- Normalized bilateral Appell--Lerch function $M_3(x, Q) = A_3(x, Q) / (Q; Q)_\infty$. -/
noncomputable def appellLerchM3 (x Q : ℂ) : ℂ :=
  appellLerchA3 x Q / TauCeti.qPochhammerInf Q Q

/-- Unapplied definitional equation for `appellLerchM3`. -/
theorem appellLerchM3_def (x Q : ℂ) :
    appellLerchM3 x Q = appellLerchA3 x Q / TauCeti.qPochhammerInf Q Q := by rfl

/-- Even-variable Appell--Lerch sum
$E(y, Q) = (2 / (Q; Q)_\infty) \sum_{n \in \mathbb{Z}} (-1)^n Q^{3n(n+1)/2} / (1 - y Q^{2n})$. -/
noncomputable def appellLerchE (y Q : ℂ) : ℂ :=
  2 * (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - y * Q ^ (2 * n))) /
    TauCeti.qPochhammerInf Q Q

/-- Unapplied definitional equation for `appellLerchE`. -/
theorem appellLerchE_def (y Q : ℂ) :
    appellLerchE y Q =
      2 * (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - y * Q ^ (2 * n))) /
        TauCeti.qPochhammerInf Q Q := by rfl

/-- Combined Appell--Lerch function $F(y, Q) = E(y, Q) + 2 Q M_3(-Q y, Q^4)$. -/
noncomputable def appellLerchF (y Q : ℂ) : ℂ :=
  appellLerchE y Q + 2 * Q * appellLerchM3 (-Q * y) (Q ^ 4)

/-- Unapplied definitional equation for `appellLerchF`. -/
theorem appellLerchF_def (y Q : ℂ) :
    appellLerchF y Q = appellLerchE y Q + 2 * Q * appellLerchM3 (-Q * y) (Q ^ 4) := by rfl

/-- Master invariant $H_1(y, Q) = F(y, Q) j(y, Q^2) j(-Q y, Q^4)$. -/
noncomputable def appellLerchH1 (y Q : ℂ) : ℂ :=
  appellLerchF y Q * jTheta y (Q ^ 2) * jTheta (-Q * y) (Q ^ 4)

/-- Unapplied definitional equation for `appellLerchH1`. -/
theorem appellLerchH1_def (y Q : ℂ) :
    appellLerchH1 y Q = appellLerchF y Q * jTheta y (Q ^ 2) * jTheta (-Q * y) (Q ^ 4) := by rfl

/-! ### Parity, Divisibility, and Bilateral Summability Helpers -/

section Helpers

lemma two_dvd_mul_add_one (n : ℤ) : (2 : ℤ) ∣ n * (n + 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

lemma two_dvd_mul_sub_one (n : ℤ) : (2 : ℤ) ∣ n * (n - 1) := by
  rw [show n * (n - 1) = (n - 1) * ((n - 1) + 1) by ring]
  exact two_dvd_mul_add_one (n - 1)

private lemma neg_one_zpow_add_one (n : ℤ) : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
  rw [zpow_add₀ (by norm_num), zpow_one]; ring

private lemma neg_one_zpow_sub_one (n : ℤ) : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, inv_neg, inv_one]; ring

lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg]
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  exact (eq_inv_of_mul_eq_one_left hsq).symm

lemma tsum_int_add_left (c : ℤ) (f : ℤ → ℂ) :
    (∑' m : ℤ, f (m + c)) = ∑' n : ℤ, f n :=
  Equiv.tsum_eq
    { toFun := (· + c)
      invFun := (· - c)
      left_inv := fun m ↦ add_sub_cancel_right m c
      right_inv := fun n ↦ sub_add_cancel n c } f

lemma summable_int_add_left (c : ℤ) (f : ℤ → ℂ) :
    (Summable fun m : ℤ ↦ f (m + c)) ↔ Summable f :=
  Equiv.summable_iff
    { toFun := (· + c)
      invFun := (· - c)
      left_inv := fun m ↦ add_sub_cancel_right m c
      right_inv := fun n ↦ sub_add_cancel n c }

lemma tsum_int_sub_left (c : ℤ) (f : ℤ → ℂ) :
    (∑' m : ℤ, f (c - m)) = ∑' n : ℤ, f n :=
  Equiv.tsum_eq
    { toFun := (c - ·)
      invFun := (c - ·)
      left_inv := fun m ↦ sub_sub_cancel c m
      right_inv := fun n ↦ sub_sub_cancel c n } f

lemma tsum_int_neg (f : ℤ → ℂ) :
    (∑' m : ℤ, f (-m)) = ∑' n : ℤ, f n :=
  Equiv.tsum_eq
    { toFun := (-·)
      invFun := (-·)
      left_inv := neg_neg
      right_inv := neg_neg } f

lemma tsum_int_eq_nat_pair (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑' r : ℕ, (f r + f (-(r + 1 : ℕ))) := by
  let e : ℕ × Bool ≃ ℤ :=
    { toFun := fun p ↦ if p.2 then (p.1 : ℤ) else -(p.1 + 1 : ℕ)
      invFun := fun n ↦ if 0 ≤ n then (n.toNat, true) else ((-n - 1).toNat, false)
      left_inv := fun ⟨r, b⟩ ↦ by cases b <;> simp; omega
      right_inv := fun n ↦ by
        by_cases h : 0 ≤ n <;> simp [h]; omega }
  have he : Summable (f ∘ e) := e.summable_iff.mpr hf
  have hprod := he.tsum_prod
  dsimp [Function.comp] at hprod
  rw [← e.tsum_eq f, hprod]
  refine tsum_congr fun r ↦ ?_
  rw [tsum_fintype, Fintype.sum_bool]
  simp [e]

lemma tsum_int_eq_zero_add_nat_pair (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' r : ℕ, (f (r + 1 : ℕ) + f (-(r + 1 : ℕ))) := by
  have h1 : Summable fun r : ℕ ↦ f (r : ℤ) := hf.comp_injective Int.ofNat_injective
  have h2 : Summable fun r : ℕ ↦ f (-(r + 1 : ℕ)) :=
    hf.comp_injective fun a b h ↦ by omega
  have h1s : Summable fun r : ℕ ↦ f ((r + 1 : ℕ) : ℤ) :=
    hf.comp_injective fun a b h ↦ by omega
  rw [tsum_int_eq_nat_pair f hf, h1.tsum_add h2, h1.tsum_eq_zero_add, add_assoc,
    ← h1s.tsum_add h2]
  rfl

lemma summable_nat_pair_succ {f : ℤ → ℂ} (hf : Summable f) :
    Summable fun r : ℕ ↦ f (r + 1 : ℕ) + f (-(r + 1 : ℕ)) :=
  (hf.comp_injective fun _ _ h ↦ by omega).add (hf.comp_injective fun _ _ h ↦ by omega)

private lemma nat_div_four_sq_ge_mul (M k : ℕ) (hM : 1 ≤ M) (hk : 20 * M ≤ k) :
    M * k ≤ (k / 4) ^ 2 := by
  have hq : 5 * M ≤ k / 4 := by omega
  have h5 : k ≤ 5 * (k / 4) := by omega
  calc M * k ≤ M * (5 * (k / 4)) := Nat.mul_le_mul_left M h5
    _ = (5 * M) * (k / 4) := by ring
    _ ≤ (k / 4) * (k / 4) := Nat.mul_le_mul_right _ hq
    _ = (k / 4) ^ 2 := (sq _).symm

/-- Bilateral summability of `r ^ ((k.natAbs / 4) ^ 2) * C ^ k` for `0 ≤ r < 1` and `0 < C`. -/
lemma summable_pow_div_four_sq_mul_zpow {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 < C) :
    Summable fun k : ℤ ↦ r ^ ((k.natAbs / 4) ^ 2) * C ^ k := by
  let B : ℝ := max C C⁻¹
  have hnat : ∀ B0 : ℝ, 0 ≤ B0 → Summable fun k : ℕ ↦ r ^ ((k / 4) ^ 2) * B0 ^ k := by
    intro B0 hB0
    have hlim : Filter.Tendsto (fun m : ℕ ↦ r ^ m * B0) Filter.atTop (nhds 0) := by
      have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hrn).mul_const B0
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let M := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hMB : r ^ M * B0 ≤ 1 / 2 := hM₀ M (le_max_left _ _)
    rw [← summable_nat_add_iff (20 * M)]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective (20 * M)))
    have hpow : M * (k + 20 * M) ≤ ((k + 20 * M) / 4) ^ 2 :=
      nat_div_four_sq_ge_mul M (k + 20 * M) hM1 (by omega)
    calc r ^ (((k + 20 * M) / 4) ^ 2) * B0 ^ (k + 20 * M)
        ≤ r ^ (M * (k + 20 * M)) * B0 ^ (k + 20 * M) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hpow) (by positivity)
      _ = (r ^ M * B0) ^ (k + 20 * M) := by rw [pow_mul, ← mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ (k + 20 * M) := pow_le_pow_left₀ (by positivity) hMB _
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine (hnat B (by positivity)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    simp only [Int.natAbs_natCast, zpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le (le_max_left _ _) k) (by positivity)
  · refine (hnat B (by positivity)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
      (by positivity)

/-- Bound `‖Q ^ E‖` by `‖Q‖ ^ (-C)` times three quarter-square powers. -/
lemma norm_pow_div_four_le_zpow {Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    {E a b c C : ℤ}
    (hE : (a.natAbs / 4) ^ 2 + (b.natAbs / 4) ^ 2 + (c.natAbs / 4) ^ 2 ≤ E + C) :
    ‖Q ^ E‖ ≤ ‖Q‖ ^ (-C) *
      (‖Q‖ ^ ((a.natAbs / 4) ^ 2) * ‖Q‖ ^ ((b.natAbs / 4) ^ 2) *
        ‖Q‖ ^ ((c.natAbs / 4) ^ 2)) := by
  have hQp : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  rw [norm_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ hQp.ne', ← zpow_add₀ hQp.ne', ← zpow_add₀ hQp.ne']
  refine zpow_le_zpow_right_of_le_one₀ hQp hQ1.le ?_
  have h4 (m : ℕ) : ((m / 4 : ℕ) : ℤ) = (m : ℤ) / 4 := by omega
  simp only [Nat.cast_pow, h4]
  omega

/-- General bilateral summability for third-order Appell--Lerch series. -/
lemma summable_bilateral_q_denom {Q x : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) {d : ℕ} (hd : 1 ≤ d)
    (hx : ∀ n : ℤ, 1 - x * Q ^ ((d : ℤ) * n) ≠ 0) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - x * Q ^ ((d : ℤ) * n)) := by
  have hQp : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hQd1 : ‖Q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by omega)
  have hpos_den : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖1 - x * Q ^ ((d : ℤ) * n)‖ := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ‖1 - x * Q ^ ((d : ℤ) * n)‖) Filter.atTop (nhds 1) := by
      have ht : Filter.Tendsto (fun n : ℕ ↦ 1 - x * (Q ^ d) ^ n) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQd1))
      simpa [← zpow_natCast, ← zpow_mul, mul_comm (d : ℤ)] using ht.norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let S : Finset ℝ :=
      ((Finset.range N).image fun n : ℕ ↦ ‖1 - x * Q ^ ((d : ℤ) * n)‖) ∪ {1 / 2}
    refine ⟨S.min' (by simp [S]), ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h1
        exact norm_pos_iff.mpr (hx n)
      · rw [Finset.mem_singleton.mp h2]
        norm_num
    · intro n
      by_cases hn : n < N
      · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr hn)))
      · exact (Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))).trans
          (hN n (not_lt.mp hn))
  obtain ⟨c1, hc1, hden1⟩ := hpos_den
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg Q) hQ1).mul_left (1 / c1)) fun n : ℕ ↦ ?_
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
    have hexp : n ≤ 3 * (n : ℤ) * ((n : ℤ) + 1) / 2 := by
      obtain ⟨m, hm⟩ := two_dvd_mul_add_one n
      have h3 : 3 * (n : ℤ) * ((n : ℤ) + 1) = 2 * (3 * m) := by linear_combination 3 * hm
      rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
      have : 2 * (n : ℤ) ≤ 3 * (n : ℤ) * ((n : ℤ) + 1) := by nlinarith
      linarith
    have hpow : ‖Q‖ ^ (3 * (n : ℤ) * ((n : ℤ) + 1) / 2) ≤ ‖Q‖ ^ n := by
      rw [← zpow_natCast ‖Q‖ n]
      exact zpow_le_zpow_right_of_le_one₀ hQp hQ1.le hexp
    calc ‖Q‖ ^ (3 * (n : ℤ) * ((n : ℤ) + 1) / 2) / ‖1 - x * Q ^ ((d : ℤ) * n)‖
        ≤ ‖Q‖ ^ n / c1 := div_le_div₀ (by positivity) hpow hc1 (hden1 n)
      _ = 1 / c1 * ‖Q‖ ^ n := by ring
  · rw [← summable_nat_add_iff 1]
    simp only [Nat.cast_add, Nat.cast_one]
    by_cases hx0 : x = 0
    · refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg Q) hQ1) fun m ↦ ?_
      rw [hx0, zero_mul, sub_zero, div_one, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
        one_mul, norm_zpow]
      have hexp : (m : ℤ) ≤ 3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) / 2 := by
        obtain ⟨k, hk⟩ := two_dvd_mul_add_one m
        have h3 : 3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) = 2 * (3 * k) := by
          linear_combination 3 * hk
        rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
        have : 2 * (m : ℤ) ≤ 3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) := by nlinarith
        linarith
      rw [← zpow_natCast ‖Q‖ m]
      exact zpow_le_zpow_right_of_le_one₀ hQp hQ1.le hexp
    · have hneg_den :
          ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c ≤ ‖Q ^ ((d : ℤ) * ((m : ℤ) + 1)) - x‖ := by
        have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖Q ^ ((d : ℤ) * ((m : ℤ) + 1)) - x‖)
            Filter.atTop (nhds ‖x‖) := by
          have ht : Filter.Tendsto (fun m : ℕ ↦ (Q ^ d) ^ (m + 1) - x)
              Filter.atTop (nhds (0 - x)) :=
            ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQd1).comp
              (Filter.tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
          have hnorm : Filter.Tendsto (fun m : ℕ ↦ ‖(Q ^ d) ^ (m + 1) - x‖)
              Filter.atTop (nhds ‖0 - x‖) := ht.norm
          rw [zero_sub, norm_neg] at hnorm
          refine hnorm.congr fun m ↦ ?_
          congr 2
          rw [← zpow_natCast (Q ^ d), ← zpow_natCast Q, ← zpow_mul]
          push_cast; ring_nf
        have hxp : ‖x‖ / 2 < ‖x‖ := half_lt_self (norm_pos_iff.mpr hx0)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Ici_mem_nhds hxp))
        let S : Finset ℝ := ((Finset.range N).image fun m : ℕ ↦
          ‖Q ^ ((d : ℤ) * ((m : ℤ) + 1)) - x‖) ∪ {‖x‖ / 2}
        refine ⟨S.min' (by simp [S]), ?_, ?_⟩
        · rw [Finset.lt_min'_iff]
          intro y hy
          rcases Finset.mem_union.mp hy with h1 | h2
          · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1
            refine norm_pos_iff.mpr fun h ↦ hx (-((m : ℤ) + 1)) ?_
            have hinv : Q ^ ((d : ℤ) * (-((m : ℤ) + 1))) =
                (Q ^ ((d : ℤ) * ((m : ℤ) + 1)))⁻¹ := by
              rw [mul_neg, zpow_neg]
            rw [hinv, ← sub_eq_zero.mp h, mul_inv_cancel₀ (zpow_ne_zero _ hQ0), sub_self]
          · rw [Finset.mem_singleton.mp h2]
            exact half_pos (norm_pos_iff.mpr hx0)
        · intro m
          by_cases hm : m < N
          · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_range.mpr hm)))
          · exact (Finset.min'_le _ _ (Finset.mem_union_right _
              (Finset.mem_singleton_self _))).trans (hN m (not_lt.mp hm))
      obtain ⟨c2, hc2, hden2⟩ := hneg_den
      refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one (norm_nonneg Q) hQ1).mul_left (1 / c2)) fun m ↦ ?_
      have hne_q : Q ^ ((d : ℤ) * ((m : ℤ) + 1)) ≠ 0 := zpow_ne_zero _ hQ0
      have hrew : 1 - x * Q ^ ((d : ℤ) * (-((m : ℤ) + 1))) =
          (Q ^ ((d : ℤ) * ((m : ℤ) + 1)) - x) / Q ^ ((d : ℤ) * ((m : ℤ) + 1)) := by
        rw [mul_neg, zpow_neg]
        field_simp [hne_q]
      rw [hrew, div_div_eq_mul_div, norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one,
        one_zpow, one_mul, norm_zpow, norm_zpow, ← zpow_add₀ hQp.ne']
      have hexp : (m : ℤ) ≤
          3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) / 2 + (d : ℤ) * ((m : ℤ) + 1) := by
        obtain ⟨k, hk⟩ := two_dvd_mul_add_one m
        have h3 : 3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) = 2 * (3 * k) := by
          linear_combination 3 * hk
        rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hd1 : (1 : ℤ) ≤ d := Int.ofNat_le.mpr hd
        have hdm : (m : ℤ) + 1 ≤ (d : ℤ) * ((m : ℤ) + 1) :=
          le_mul_of_one_le_left (by positivity) hd1
        have h3k : 0 ≤ 3 * k := by nlinarith
        linarith
      have hpow : ‖Q‖ ^ (3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) / 2 +
          (d : ℤ) * ((m : ℤ) + 1)) ≤ ‖Q‖ ^ m := by
        rw [← zpow_natCast ‖Q‖ m]
        exact zpow_le_zpow_right_of_le_one₀ hQp hQ1.le hexp
      calc ‖Q‖ ^ (3 * (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) / 2 + (d : ℤ) * ((m : ℤ) + 1)) /
              ‖Q ^ ((d : ℤ) * ((m : ℤ) + 1)) - x‖
          ≤ ‖Q‖ ^ m / c2 := div_le_div₀ (by positivity) hpow hc2 (hden2 m)
        _ = 1 / c2 * ‖Q‖ ^ m := by ring

lemma jTheta_summable {a q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable fun r : ℤ ↦ (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * a ^ r :=
  (QCalculus.summable_norm_jacobi_triple_product hq ha).of_norm

lemma appellLerchA3_summable {x Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hx : ∀ n : ℤ, 1 - x * Q ^ n ≠ 0) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - x * Q ^ n) := by
  simpa using summable_bilateral_q_denom hQ0 hQ1 (d := 1) le_rfl (by simpa using hx)

lemma appellLerchE_summable {y Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hy : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) / (1 - y * Q ^ (2 * n)) :=
  summable_bilateral_q_denom hQ0 hQ1 (d := 2) (by norm_num) (by simpa using hy)

end Helpers

/-! ### Jacobi Theta Functional Equations and Infinite Products -/

section ThetaIdentities

/-- Jacobi triple product representation of `jTheta a q`. -/
lemma jTheta_eq_qPochhammerInf {a q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    jTheta a q =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf a q *
        TauCeti.qPochhammerInf (q / a) q := by
  rw [jTheta_def]
  exact QCalculus.tsum_jacobi_triple_product hq ha

/-- Vanishing of `jTheta 1 q` for `‖q‖ < 1`. -/
lemma jTheta_one {q : ℂ} (hq : ‖q‖ < 1) : jTheta 1 q = 0 := by
  rw [jTheta_eq_qPochhammerInf hq one_ne_zero, TauCeti.qPochhammerInf_one_left, mul_zero, zero_mul]

/-- Nonvanishing of `jTheta a q` away from the lattice `a = q ^ n`. -/
lemma jTheta_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hne : ∀ n : ℤ, a ≠ q ^ n) :
    jTheta a q ≠ 0 := by
  rw [jTheta_eq_qPochhammerInf hq ha]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  · refine TauCeti.qPochhammerInf_ne_zero hq fun k h ↦ ?_
    have hq0 : q ≠ 0 := by
      intro h0
      subst h0
      cases k with
      | zero => simp only [pow_zero, mul_one] at h; exact hne 0 (by simpa using h)
      | succ m => simp at h
    have heq : a = q ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h)
    exact hne (-(k : ℤ)) heq
  · refine TauCeti.qPochhammerInf_ne_zero hq fun k h ↦ ?_
    have heq : a = q ^ ((k : ℤ) + 1) := by
      have hmul : q * q ^ k = a := by
        have h1 : (q / a) * q ^ k = 1 := h
        field_simp [ha] at h1
        exact h1
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_succ']
      exact hmul.symm
    exact hne ((k : ℤ) + 1) heq

/-- Shift identity `jTheta (q * a) q = -a⁻¹ * jTheta a q`. -/
lemma jTheta_shift {a q : ℂ} (hq0 : q ≠ 0) (ha : a ≠ 0) :
    jTheta (q * a) q = -a⁻¹ * jTheta a q := by
  rw [jTheta_def, jTheta_def, ← tsum_mul_left, ← tsum_int_add_left (-1)]
  refine tsum_congr fun m ↦ ?_
  obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
  have h1 : (m + -1) * (m + -1 - 1) / 2 = m * (m - 1) / 2 - (m - 1) := by
    have h2 : (m + -1) * (m + -1 - 1) = 2 * (k - (m - 1)) := by linear_combination hk
    rw [hk, h2]
    omega
  rw [h1, ← sub_eq_add_neg m 1, neg_one_zpow_sub_one, zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_one,
    mul_zpow, zpow_sub₀ ha, zpow_one]
  field_simp [hq0, ha, zpow_ne_zero m hq0, zpow_ne_zero (m - 1) ha]
  rw [← zpow_one_add₀ hq0, add_sub_cancel]

/-- Double-shift identity `jTheta (q ^ 2 * a) q = (q * a ^ 2)⁻¹ * jTheta a q`. -/
lemma jTheta_shift_sq {a q : ℂ} (hq0 : q ≠ 0) (ha : a ≠ 0) :
    jTheta (q ^ 2 * a) q = (q * a ^ 2)⁻¹ * jTheta a q := by
  rw [show q ^ 2 * a = q * (q * a) by ring, jTheta_shift hq0 (mul_ne_zero hq0 ha),
    jTheta_shift hq0 ha]
  field_simp [hq0, ha]

/-- Inversion identity `jTheta (a⁻¹) q = -a⁻¹ * jTheta a q`. -/
lemma jTheta_inv {a q : ℂ} (ha : a ≠ 0) :
    jTheta (a⁻¹) q = -a⁻¹ * jTheta a q := by
  rw [jTheta_def, jTheta_def, ← tsum_mul_left, ← tsum_int_sub_left 1]
  refine tsum_congr fun r ↦ ?_
  have hexp : (1 - r) * (1 - r - 1) / 2 = r * (r - 1) / 2 := by
    have hmul : (1 - r) * (1 - r - 1) = r * (r - 1) := by ring
    rw [hmul]
  have hsign : (-1 : ℂ) ^ (1 - r) = -((-1 : ℂ) ^ r) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, neg_one_zpow_neg]; ring
  rw [hexp, hsign, inv_zpow, zpow_sub₀ ha, zpow_one]
  field_simp [ha, zpow_ne_zero r ha]

/-- Symmetry `jTheta (-q / y) (q ^ 4) = jTheta (-q ^ 3 * y) (q ^ 4)`. -/
lemma jTheta_neg_div_quartic {y q : ℂ} (hq0 : q ≠ 0) :
    jTheta (-q / y) (q ^ 4) = jTheta (-q ^ 3 * y) (q ^ 4) := by
  rw [jTheta_def, jTheta_def, ← tsum_int_neg]
  refine tsum_congr fun r ↦ ?_
  obtain ⟨m, hm⟩ := two_dvd_mul_sub_one r
  have hexp : 4 * ((-r) * (-r - 1) / 2) = 4 * (r * (r - 1) / 2) + 4 * r := by
    have h1 : (-r) * (-r - 1) = 2 * (m + r) := by linear_combination hm
    rw [hm, h1]; omega
  have hq4_lhs : (q ^ 4) ^ ((-r) * (-r - 1) / 2) = q ^ (4 * ((-r) * (-r - 1) / 2)) := by
    rw [← zpow_natCast q 4, ← zpow_mul, show ((4 : ℕ) : ℤ) = 4 by rfl]
  have hq4_rhs : (q ^ 4) ^ (r * (r - 1) / 2) = q ^ (4 * (r * (r - 1) / 2)) := by
    rw [← zpow_natCast q 4, ← zpow_mul, show ((4 : ℕ) : ℤ) = 4 by rfl]
  rw [neg_one_zpow_neg, hq4_lhs, hq4_rhs, hexp, zpow_add₀ hq0, zpow_neg]
  have h1 : ((-q / y) ^ r)⁻¹ = (-1 : ℂ) ^ r * q ^ (-r) * y ^ r := by
    rw [div_zpow, inv_div, div_eq_mul_inv, show (-q) = (-1) * q by ring, mul_zpow, mul_inv,
      ← zpow_neg, ← zpow_neg, neg_one_zpow_neg]
    ring
  have h2 : (-q ^ 3 * y) ^ r = (-1 : ℂ) ^ r * q ^ (3 * r) * y ^ r := by
    rw [show -q ^ 3 * y = (-1) * q ^ 3 * y by ring, mul_zpow, mul_zpow, ← zpow_natCast q 3,
      ← zpow_mul, show ((3 : ℕ) : ℤ) = 3 by rfl]
  rw [h1, h2]
  have hq4 : q ^ (4 * r) * q ^ (-r) = q ^ (3 * r) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  calc (-1 : ℂ) ^ r * (q ^ (4 * (r * (r - 1) / 2)) * q ^ (4 * r)) *
        ((-1 : ℂ) ^ r * q ^ (-r) * y ^ r)
      = (-1 : ℂ) ^ r * q ^ (4 * (r * (r - 1) / 2)) *
          ((-1 : ℂ) ^ r * (q ^ (4 * r) * q ^ (-r)) * y ^ r) := by ring
    _ = (-1 : ℂ) ^ r * q ^ (4 * (r * (r - 1) / 2)) *
          ((-1 : ℂ) ^ r * q ^ (3 * r) * y ^ r) := by rw [hq4]

/-- Symmetry `jTheta (-q) q = jTheta (-1) q`. -/
lemma jTheta_neg_self {q : ℂ} (hq0 : q ≠ 0) :
    jTheta (-q) q = jTheta (-1) q := by
  simpa using jTheta_shift hq0 (a := (-1 : ℂ)) (by norm_num)

/-- Two-dissection
`jTheta x q = jTheta (-q * x ^ 2) (q ^ 4) - x * jTheta (-q ^ 3 * x ^ 2) (q ^ 4)`. -/
lemma jTheta_two_dissection {x q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx : x ≠ 0) :
    jTheta x q = jTheta (-q * x ^ 2) (q ^ 4) - x * jTheta (-q ^ 3 * x ^ 2) (q ^ 4) := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hsum := jTheta_summable hq1 hx
  let e : ℤ × Bool ≃ ℤ :=
    { toFun := fun p ↦ if p.2 then 2 * p.1 + 1 else 2 * p.1
      invFun := fun n ↦ (n / 2, n % 2 = 1)
      left_inv := fun ⟨r, b⟩ ↦ by
        cases b
        · simp
        · simp; omega
      right_inv := fun n ↦ by
        by_cases h : n % 2 = 1
        · simp [h]; omega
        · simp [h]; omega }
  have he : Summable fun p : ℤ × Bool ↦
      (-1 : ℂ) ^ (e p) * q ^ (e p * (e p - 1) / 2) * x ^ (e p) := e.summable_iff.mpr hsum
  rw [jTheta_def, ← e.tsum_eq, he.tsum_prod]
  have hev : Summable fun r : ℤ ↦
      (-1 : ℂ) ^ r * (q ^ 4) ^ (r * (r - 1) / 2) * (-q * x ^ 2) ^ r :=
    jTheta_summable hq4 (mul_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hx))
  have hod : Summable fun r : ℤ ↦
      (-1 : ℂ) ^ r * (q ^ 4) ^ (r * (r - 1) / 2) * (-q ^ 3 * x ^ 2) ^ r :=
    jTheta_summable hq4 (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hq0)) (pow_ne_zero 2 hx))
  have hbool : (∑' r : ℤ, ∑' b : Bool,
      (-1 : ℂ) ^ (e (r, b)) * q ^ (e (r, b) * (e (r, b) - 1) / 2) * x ^ (e (r, b))) =
      (∑' r : ℤ, (-1 : ℂ) ^ r * (q ^ 4) ^ (r * (r - 1) / 2) * (-q * x ^ 2) ^ r) -
        x * ∑' r : ℤ, (-1 : ℂ) ^ r * (q ^ 4) ^ (r * (r - 1) / 2) * (-q ^ 3 * x ^ 2) ^ r := by
    rw [← tsum_mul_left, ← hev.tsum_sub (hod.mul_left x)]
    refine tsum_congr fun r ↦ ?_
    rw [tsum_fintype, Fintype.sum_bool]
    dsimp [e]
    obtain ⟨m, hm⟩ := two_dvd_mul_sub_one r
    have h2r_exp : (2 * r) * (2 * r - 1) / 2 = 4 * (r * (r - 1) / 2) + r := by
      have h1 : (2 * r) * (2 * r - 1) = 2 * (4 * m + r) := by linear_combination 4 * hm
      rw [hm, h1]; omega
    have h2r1_exp : (2 * r + 1) * (2 * r + 1 - 1) / 2 = 4 * (r * (r - 1) / 2) + 3 * r := by
      have h1 : (2 * r + 1) * (2 * r + 1 - 1) = 2 * (4 * m + 3 * r) := by linear_combination 4 * hm
      rw [hm, h1]; omega
    have hsign_ev : (-1 : ℂ) ^ (2 * r) = 1 := by
      rw [zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    have hsign_od : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
      rw [neg_one_zpow_add_one, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    have hsign_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← mul_zpow]; norm_num
    have hq4r : (q ^ 4) ^ (r * (r - 1) / 2) = q ^ (4 * (r * (r - 1) / 2)) := by
      rw [← zpow_natCast q 4, ← zpow_mul, show ((4 : ℕ) : ℤ) = 4 by rfl]
    have hq3r : (-q ^ 3 * x ^ 2) ^ r = (-1 : ℂ) ^ r * q ^ (3 * r) * x ^ (2 * r) := by
      rw [show -q ^ 3 * x ^ 2 = (-1) * q ^ 3 * x ^ 2 by ring, mul_zpow, mul_zpow,
        ← zpow_natCast q 3, ← zpow_mul, ← zpow_natCast x 2, ← zpow_mul,
        show ((3 : ℕ) : ℤ) = 3 by rfl, show ((2 : ℕ) : ℤ) = 2 by rfl]
    have hq1r : (-q * x ^ 2) ^ r = (-1 : ℂ) ^ r * q ^ r * x ^ (2 * r) := by
      rw [show -q * x ^ 2 = (-1) * q * x ^ 2 by ring, mul_zpow, mul_zpow,
        ← zpow_natCast x 2, ← zpow_mul, show ((2 : ℕ) : ℤ) = 2 by rfl]
    rw [h2r1_exp, h2r_exp, hsign_od, hsign_ev, zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hx,
      zpow_one, hq4r, hq3r, hq1r]
    linear_combination (q ^ (4 * (r * (r - 1) / 2)) * q ^ r * x ^ (2 * r) -
      x * (q ^ (4 * (r * (r - 1) / 2)) * q ^ (3 * r) * x ^ (2 * r))) * hsign_sq.symm
  rw [hbool, ← jTheta_def, ← jTheta_def]

/-- Product formula `jTheta (-1) q = 2 * (q^2; q^2)_∞^2 / (q; q)_∞`. -/
lemma jTheta_neg_one {q : ℂ} (hq : ‖q‖ < 1) :
    jTheta (-1) q =
      2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q := by
  rw [jTheta_eq_qPochhammerInf hq (by norm_num)]
  have hshift : TauCeti.qPochhammerInf (-1 : ℂ) q = 2 * TauCeti.qPochhammerInf (-q) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq]; ring_nf
  have hsq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q :=
    QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hinf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  rw [hshift, show q / (-1 : ℂ) = -q by ring]
  field_simp [hinf_ne]
  rw [hsq]; ring

/-- Product formula `jTheta (-q) (q ^ 4) = (q^2; q^2)_∞^2 / (q; q)_∞`. -/
lemma jTheta_neg_q_quartic {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    jTheta (-q) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  rw [jTheta_eq_qPochhammerInf hq4 (neg_ne_zero.mpr hq0)]
  have hdiv : q ^ 4 / (-q) = -q ^ 3 := by field_simp [hq0]
  have heo1 : TauCeti.qPochhammerInf (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4) := by
    simpa [← pow_mul, ← pow_succ'] using
      QCalculus.qPochhammerInf_eq_mul_even_odd (a := -q) (q := q ^ 2) hq2
  have heo2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (a := q ^ 2) (q := q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h
  have heo3 : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd (a := q) (q := q) hq1
  have hsq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    simpa [← pow_mul] using QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  rw [hdiv, mul_assoc, ← heo1]
  refine eq_div_of_mul_eq hq_ne ?_
  calc TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) * TauCeti.qPochhammerInf (-q) (q ^ 2) *
        TauCeti.qPochhammerInf q q
      = TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2)) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by rw [heo3]; ring
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
        rw [← hsq, mul_comm (TauCeti.qPochhammerInf (q ^ 4) _), ← heo2]; ring

/-- Product formula `jTheta q (q ^ 2) = (q; q)_∞^2 / (q^2; q^2)_∞`. -/
lemma jTheta_self_sq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    jTheta q (q ^ 2) =
      TauCeti.qPochhammerInf q q ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  rw [jTheta_eq_qPochhammerInf hq2 hq0, show q ^ 2 / q = q by field_simp [hq0]]
  have heo : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd (a := q) (q := q) hq1
  have h2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  refine eq_div_of_mul_eq h2_ne ?_
  rw [heo]; ring

/-- Product formula `jTheta (-q) (q ^ 2) = (q^2; q^2)_∞^5 / ((q; q)_∞^2 * (q^4; q^4)_∞^2)`. -/
lemma jTheta_neg_self_sq {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    jTheta (-q) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 /
        (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  rw [jTheta_eq_qPochhammerInf hq2 (neg_ne_zero.mpr hq0),
    show q ^ 2 / (-q) = -q by field_simp [hq0]]
  have heo1 : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simpa [sq] using QCalculus.qPochhammerInf_eq_mul_even_odd (a := q) (q := q) hq1
  have heo2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) := by
    have h := QCalculus.qPochhammerInf_eq_mul_even_odd (a := q ^ 2) (q := q ^ 2) hq2
    rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at h
  have hsq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    simpa [← pow_mul] using QCalculus.qPochhammerInf_sq_eq_mul_neg q hq2
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have hq4_ne : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  refine eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hq_ne) (pow_ne_zero 2 hq4_ne)) ?_
  calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) *
        TauCeti.qPochhammerInf (-q) (q ^ 2) *
        (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2)
      = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 *
          (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (-q) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ 4) (q ^ 4)) ^ 2 := by rw [heo1]; ring
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 := by rw [← hsq, ← heo2]; ring

end ThetaIdentities

/-! ### Appell--Lerch Functional Equations and Mock Theta Bridges -/

section AppellIdentities

private lemma tsum_pentagonal_shifted_zero {Q : ℂ} (hQ1 : ‖Q‖ < 1) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2)) = 0 := by
  have _ : Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2) := by
    refine Summable.of_norm_bounded
      (QCalculus.summable_norm_jacobi_triple_product (q := Q ^ 3) (z := (1 : ℂ))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)) one_ne_zero)
      fun m ↦ ?_
    have hexp : 3 * m * (m - 1) / 2 = ((3 : ℕ) : ℤ) * (m * (m - 1) / 2) := by
      obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
      have h3 : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
      rw [hk, h3, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      norm_num
    rw [hexp, ← zpow_natCast Q 3, ← zpow_mul, one_zpow, mul_one]
  have hneg : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2)) =
      -(∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2)) := by
    conv_lhs => rw [← tsum_int_sub_left 1]
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    have hmul : 3 * (1 - m) * (1 - m - 1) = 3 * m * (m - 1) := by ring
    have hsign : (-1 : ℂ) ^ (1 - m) = -((-1 : ℂ) ^ m) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, neg_one_zpow_neg]; ring
    rw [hmul, hsign]
    ring
  have h2 : 2 * (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma tsum_pentagonal_alt_eq {Q : ℂ} (hQ1 : ‖Q‖ < 1) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 2 * m)) =
      TauCeti.qPochhammerInf Q Q := by
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hQ1]
  conv_rhs => rw [← tsum_int_neg]
  refine tsum_congr fun m ↦ ?_
  obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
  have h1 : (-m) * (3 * (-m) - 1) / 2 = 3 * m * (m - 1) / 2 + 2 * m := by
    have ha : (-m) * (3 * (-m) - 1) = 2 * (3 * k + 2 * m) := by
      have hsub : (-m) * (3 * (-m) - 1) = 3 * (m * (m - 1)) + 4 * m := by ring
      rw [hsub, hk]; ring
    have hb : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [neg_one_zpow_neg, h1]

private lemma tsum_pentagonal_m_eq {Q : ℂ} (hQ1 : ‖Q‖ < 1) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + m)) =
      TauCeti.qPochhammerInf Q Q := by
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hQ1]
  refine tsum_congr fun m ↦ ?_
  obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
  have h1 : 3 * m * (m - 1) / 2 + m = m * (3 * m - 1) / 2 := by
    have ha : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
    have hb : m * (3 * m - 1) = 2 * (3 * k + m) := by
      have hsub : m * (3 * m - 1) = 3 * (m * (m - 1)) + 2 * m := by ring
      rw [hsub, hk]; ring
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [h1]

private lemma summable_pentagonal_shift {Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) (a b : ℤ) :
    Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + a * m + b) := by
  have hq3 : ‖Q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hj := (jTheta_summable hq3 (zpow_ne_zero a hQ0)).mul_left (Q ^ b)
  refine hj.congr fun m ↦ ?_
  obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
  have hexp : 3 * m * (m - 1) / 2 = ((3 : ℕ) : ℤ) * (m * (m - 1) / 2) := by
    have h3 : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
    rw [hk, h3, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]
    norm_num
  rw [zpow_add₀ hQ0, zpow_add₀ hQ0, hexp, ← zpow_natCast Q 3, ← zpow_mul, ← zpow_mul]
  ring

private lemma tsum_pentagonal_zero_alt {Q : ℂ} :
    (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - 3 * m)) = 0 := by
  have hneg : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - 3 * m)) =
      -(∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - 3 * m)) := by
    conv_lhs => rw [← tsum_int_sub_left 3]
    rw [← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
    have h1 : 3 * (3 - m) * (3 - m - 1) / 2 - 3 * (3 - m) =
        3 * m * (m - 1) / 2 - 3 * m := by
      have ha : 3 * (3 - m) * (3 - m - 1) = 2 * (3 * k - 6 * m + 9) := by
        have hsub : 3 * (3 - m) * (3 - m - 1) = 3 * (m * (m - 1)) - 12 * m + 18 := by ring
        rw [hsub, hk]; ring
      have hb : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    have hsign : (-1 : ℂ) ^ (3 - m) = -((-1 : ℂ) ^ m) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), show (3 : ℤ) = 2 + 1 by rfl,
        zpow_add₀ (by norm_num), zpow_two, zpow_one, neg_mul_neg, one_mul, one_mul,
        neg_one_zpow_neg]
      ring
    rw [h1, hsign]
    ring
  have h2 : 2 * (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - 3 * m)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma tsum_pentagonal_neg_m_eq {Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - m)) =
      -(Q⁻¹ * TauCeti.qPochhammerInf Q Q) := by
  rw [← tsum_int_sub_left 1, ← tsum_pentagonal_m_eq hQ1, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun r ↦ ?_
  obtain ⟨k, hk⟩ := two_dvd_mul_sub_one r
  have h1 : 3 * (1 - r) * (1 - r - 1) / 2 - (1 - r) =
      (3 * r * (r - 1) / 2 + r) - 1 := by
    have ha : 3 * (1 - r) * (1 - r - 1) = 2 * (3 * k) := by
      have hsub : 3 * (1 - r) * (1 - r - 1) = 3 * (r * (r - 1)) := by ring
      rw [hsub, hk]; ring
    have hb : 3 * r * (r - 1) = 2 * (3 * k) := by linear_combination 3 * hk
    rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
  have hsign : (-1 : ℂ) ^ (1 - r) = -((-1 : ℂ) ^ r) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, neg_one_zpow_neg]; ring
  rw [h1, hsign, zpow_sub₀ hQ0, zpow_one]
  ring

/-- Shift equation `M_3(Q x, Q) + x^3 M_3(x, Q) = -x - x^2`. -/
lemma appellLerchM3_shift {x Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hx : ∀ n : ℤ, 1 - x * Q ^ n ≠ 0) :
    appellLerchM3 (Q * x) Q + x ^ 3 * appellLerchM3 x Q = -x - x ^ 2 := by
  have hinf_ne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hQ1
  have hxQ : ∀ m : ℤ, 1 - (Q * x) * Q ^ m ≠ 0 := fun m ↦ by
    have heq : 1 - (Q * x) * Q ^ m = 1 - x * Q ^ (m + 1) := by
      rw [zpow_add₀ hQ0, zpow_one]; ring
    rw [heq]; exact hx (m + 1)
  have hsum_x := appellLerchA3_summable hQ0 hQ1 hx
  have hsum_Qx := appellLerchA3_summable hQ0 hQ1 hxQ
  have hshift : appellLerchA3 (Q * x) Q =
      ∑' m : ℤ, -((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2) / (1 - x * Q ^ m)) := by
    rw [appellLerchA3_def, ← tsum_int_add_left (-1)]
    refine tsum_congr fun m ↦ ?_
    have hmul : 3 * (m + -1) * (m + -1 + 1) = 3 * m * (m - 1) := by ring
    have hpow : (Q * x) * Q ^ (m + -1) = x * Q ^ m := by
      rw [zpow_add₀ hQ0, zpow_neg_one]; field_simp [hQ0]
    rw [hmul, hpow, ← sub_eq_add_neg, neg_one_zpow_sub_one]
    ring
  have hsum_shift : Summable fun m : ℤ ↦
      -((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2) / (1 - x * Q ^ m)) :=
    ((summable_int_add_left (-1) _).mpr hsum_Qx).congr fun m ↦ by
      have hmul : 3 * (m + -1) * (m + -1 + 1) = 3 * m * (m - 1) := by ring
      have hpow : (Q * x) * Q ^ (m + -1) = x * Q ^ m := by
        rw [zpow_add₀ hQ0, zpow_neg_one]; field_simp [hQ0]
      rw [hmul, hpow, ← sub_eq_add_neg, neg_one_zpow_sub_one]
      ring
  have hs0 := summable_pentagonal_shift hQ0 hQ1 0 0
  have hs1 := summable_pentagonal_shift hQ0 hQ1 1 0
  have hs2 := summable_pentagonal_shift hQ0 hQ1 2 0
  have hterm : ∀ m : ℤ,
      -((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2) / (1 - x * Q ^ m)) +
        x ^ 3 * ((-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2) / (1 - x * Q ^ m)) =
      -((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 0 * m + 0)) -
        x * ((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 1 * m + 0)) -
        x ^ 2 * ((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 2 * m + 0)) := by
    intro m
    obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
    have hexp : 3 * m * (m + 1) / 2 = 3 * m * (m - 1) / 2 + 3 * m := by
      have ha : 3 * m * (m + 1) = 2 * (3 * k + 3 * m) := by
        have hsub : 3 * m * (m + 1) = 3 * (m * (m - 1)) + 6 * m := by ring
        rw [hsub, hk]; ring
      have hb : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have h2 : Q ^ (2 * m) = Q ^ m * Q ^ m := by rw [← zpow_add₀ hQ0]; congr 1; ring
    have h3 : Q ^ (3 * m) = Q ^ m * Q ^ m * Q ^ m := by
      rw [← zpow_add₀ hQ0, ← zpow_add₀ hQ0]; congr 1; ring
    have hz1 : 1 - x * Q ^ m ≠ 0 := hx m
    have hzp : ∀ u v : ℤ, Q ^ (u + v) = Q ^ u * Q ^ v := fun u v ↦ zpow_add₀ hQ0 u v
    simp only [zero_mul, one_mul, add_zero]
    rw [hexp, hzp, hzp, hzp, h2, h3]
    field_simp [hz1]
    ring
  have hsum_A : appellLerchA3 (Q * x) Q + x ^ 3 * appellLerchA3 x Q =
      (-x - x ^ 2) * TauCeti.qPochhammerInf Q Q := by
    rw [hshift, appellLerchA3_def, ← tsum_mul_left, ← hsum_shift.tsum_add (hsum_x.mul_left _)]
    rw [tsum_congr hterm, (hs0.neg.sub (hs1.mul_left x)).tsum_sub (hs2.mul_left (x ^ 2)),
      (hs0.neg).tsum_sub (hs1.mul_left x), tsum_neg, tsum_mul_left, tsum_mul_left]
    simp only [zero_mul, one_mul, add_zero]
    rw [tsum_pentagonal_shifted_zero hQ1, tsum_pentagonal_m_eq hQ1,
      tsum_pentagonal_alt_eq hQ1]
    ring
  rw [appellLerchM3_def, appellLerchM3_def]
  field_simp [hinf_ne]
  rw [hsum_A]
  ring

/-- Quartic shift equation
`E(Q^4 y, Q) - Q^3 y^3 E(y, Q) = -2 y Q^2 + 2 y^2 Q^3`. -/
lemma appellLerchE_quartic_shift {y Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hy : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0) :
    appellLerchE (Q ^ 4 * y) Q - Q ^ 3 * y ^ 3 * appellLerchE y Q =
      -2 * y * Q ^ 2 + 2 * y ^ 2 * Q ^ 3 := by
  have hinf_ne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hQ1
  have hyQ : ∀ m : ℤ, 1 - (Q ^ 4 * y) * Q ^ (2 * m) ≠ 0 := fun m ↦ by
    have heq : 1 - (Q ^ 4 * y) * Q ^ (2 * m) = 1 - y * Q ^ (2 * (m + 2)) := by
      rw [show (2 : ℤ) * (m + 2) = 4 + 2 * m by ring, zpow_add₀ hQ0, zpow_ofNat]; ring
    rw [heq]; exact hy (m + 2)
  have hsum_y := appellLerchE_summable hQ0 hQ1 hy
  have hsum_Qy := appellLerchE_summable hQ0 hQ1 hyQ
  have hshift : (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) /
        (1 - (Q ^ 4 * y) * Q ^ (2 * n))) =
      ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * (m - 2) * (m - 1) / 2) / (1 - y * Q ^ (2 * m)) := by
    rw [← tsum_int_add_left (-2)]
    refine tsum_congr fun m ↦ ?_
    have hsign : (-1 : ℂ) ^ (m + -2) = (-1 : ℂ) ^ m := by
      rw [zpow_add₀ (by norm_num), show (-2 : ℤ) = -1 + -1 by rfl,
        zpow_add₀ (by norm_num), zpow_neg_one]; norm_num
    have hexp : 3 * (m + -2) * (m + -2 + 1) = 3 * (m - 2) * (m - 1) := by ring
    have hpow : (Q ^ 4 * y) * Q ^ (2 * (m + -2)) = y * Q ^ (2 * m) := by
      rw [show (2 : ℤ) * (m + -2) = 2 * m - 4 by ring, zpow_sub₀ hQ0, zpow_ofNat]
      field_simp [pow_ne_zero 4 hQ0]
    rw [hsign, hexp, hpow]
  have hsum_shift : Summable fun m : ℤ ↦
      (-1 : ℂ) ^ m * Q ^ (3 * (m - 2) * (m - 1) / 2) / (1 - y * Q ^ (2 * m)) :=
    ((summable_int_add_left (-2) _).mpr hsum_Qy).congr fun m ↦ by
      have hsign : (-1 : ℂ) ^ (m + -2) = (-1 : ℂ) ^ m := by
        rw [zpow_add₀ (by norm_num), show (-2 : ℤ) = -1 + -1 by rfl,
          zpow_add₀ (by norm_num), zpow_neg_one]; norm_num
      have hexp : 3 * (m + -2) * (m + -2 + 1) = 3 * (m - 2) * (m - 1) := by ring
      have hpow : (Q ^ 4 * y) * Q ^ (2 * (m + -2)) = y * Q ^ (2 * m) := by
        rw [show (2 : ℤ) * (m + -2) = 2 * m - 4 by ring, zpow_sub₀ hQ0, zpow_ofNat]
        field_simp [pow_ne_zero 4 hQ0]
      rw [hsign, hexp, hpow]
  have hs0 := summable_pentagonal_shift hQ0 hQ1 (-3) 3
  have hs1 := summable_pentagonal_shift hQ0 hQ1 (-1) 3
  have hs2 := summable_pentagonal_shift hQ0 hQ1 1 3
  have hterm : ∀ m : ℤ,
      (-1 : ℂ) ^ m * Q ^ (3 * (m - 2) * (m - 1) / 2) / (1 - y * Q ^ (2 * m)) -
        Q ^ 3 * y ^ 3 * ((-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2) / (1 - y * Q ^ (2 * m))) =
      (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + (-3) * m + 3) +
        y * ((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + (-1) * m + 3)) +
        y ^ 2 * ((-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 1 * m + 3)) := by
    intro m
    obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
    have h1 : 3 * (m - 2) * (m - 1) / 2 = 3 * m * (m - 1) / 2 + (-3) * m + 3 := by
      have ha : 3 * (m - 2) * (m - 1) = 2 * (3 * k - 3 * m + 3) := by
        have hsub : 3 * (m - 2) * (m - 1) = 3 * (m * (m - 1)) - 6 * m + 6 := by ring
        rw [hsub, hk]; ring
      have hb : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    have h2 : 3 * m * (m + 1) / 2 = 3 * m * (m - 1) / 2 + 3 * m := by
      have ha : 3 * m * (m + 1) = 2 * (3 * k + 3 * m) := by
        have hsub : 3 * m * (m + 1) = 3 * (m * (m - 1)) + 6 * m := by ring
        rw [hsub, hk]; ring
      have hb : 3 * m * (m - 1) = 2 * (3 * k) := by linear_combination 3 * hk
      rw [ha, hb, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have hp4 : Q ^ (4 * m) = Q ^ (2 * m) * Q ^ (2 * m) := by
      rw [← zpow_add₀ hQ0]; congr 1; ring
    have hp6 : Q ^ (6 * m) = Q ^ (2 * m) * Q ^ (2 * m) * Q ^ (2 * m) := by
      rw [← zpow_add₀ hQ0, ← zpow_add₀ hQ0]; congr 1; ring
    have hz1 : 1 - y * Q ^ (2 * m) ≠ 0 := hy m
    have ha : Q ^ ((-1 : ℤ) * m) = Q ^ ((-3 : ℤ) * m) * Q ^ (2 * m) := by
      rw [← zpow_add₀ hQ0]; congr 1; ring
    have hb : Q ^ m = Q ^ ((-3 : ℤ) * m) * Q ^ (4 * m) := by
      rw [← zpow_add₀ hQ0]; congr 1; ring
    have hc : Q ^ (3 * m) = Q ^ ((-3 : ℤ) * m) * Q ^ (6 * m) := by
      rw [← zpow_add₀ hQ0]; congr 1; ring
    have hzp : ∀ u v : ℤ, Q ^ (u + v) = Q ^ u * Q ^ v := fun u v ↦ zpow_add₀ hQ0 u v
    rw [h1, h2]
    simp only [hzp, zpow_ofNat, one_mul]
    rw [ha, hb, hc, hp4, hp6]
    field_simp [hz1]
    ring
  have hsum_E : (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) /
        (1 - (Q ^ 4 * y) * Q ^ (2 * n))) -
      Q ^ 3 * y ^ 3 * (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (3 * n * (n + 1) / 2) /
        (1 - y * Q ^ (2 * n))) =
      (-y * Q ^ 2 + y ^ 2 * Q ^ 3) * TauCeti.qPochhammerInf Q Q := by
    rw [hshift, ← tsum_mul_left, ← hsum_shift.tsum_sub (hsum_y.mul_left _),
      tsum_congr hterm, (hs0.add (hs1.mul_left y)).tsum_add (hs2.mul_left (y ^ 2)),
      hs0.tsum_add (hs1.mul_left y), tsum_mul_left, tsum_mul_left]
    have hA : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + (-3) * m + 3)) = 0 := by
      calc (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + (-3) * m + 3))
          = Q ^ 3 * ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - 3 * m) := by
            rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
            rw [zpow_add₀ hQ0, zpow_ofNat, neg_mul, ← sub_eq_add_neg]; ring
        _ = 0 := by rw [tsum_pentagonal_zero_alt, mul_zero]
    have hB : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + (-1) * m + 3)) =
        -(Q ^ 2 * TauCeti.qPochhammerInf Q Q) := by
      calc (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + (-1) * m + 3))
          = Q ^ 3 * ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 - m) := by
            rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
            rw [zpow_add₀ hQ0, zpow_ofNat, neg_one_mul, ← sub_eq_add_neg]; ring
        _ = -(Q ^ 2 * TauCeti.qPochhammerInf Q Q) := by
            rw [tsum_pentagonal_neg_m_eq hQ0 hQ1]; field_simp [hQ0]
    have hC : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 1 * m + 3)) =
        Q ^ 3 * TauCeti.qPochhammerInf Q Q := by
      calc (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + 1 * m + 3))
          = Q ^ 3 * ∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m - 1) / 2 + m) := by
            rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
            rw [zpow_add₀ hQ0, zpow_ofNat, one_mul]; ring
        _ = Q ^ 3 * TauCeti.qPochhammerInf Q Q := by rw [tsum_pentagonal_m_eq hQ1]
    rw [hA, hB, hC]
    ring
  rw [appellLerchE_def, appellLerchE_def]
  field_simp [hinf_ne]
  linear_combination hsum_E

/-- Quartic shift equation `appellLerchF (Q ^ 4 * y) Q = Q ^ 3 * y ^ 3 * appellLerchF y Q`. -/
lemma appellLerchF_quartic_shift {y Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0)
    (hyM : ∀ n : ℤ, 1 + Q * y * Q ^ (4 * n) ≠ 0) :
    appellLerchF (Q ^ 4 * y) Q = Q ^ 3 * y ^ 3 * appellLerchF y Q := by
  have hQ4_0 : Q ^ 4 ≠ 0 := pow_ne_zero 4 hQ0
  have hQ4_1 : ‖Q ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ1 (by norm_num)
  have hxM : ∀ n : ℤ, 1 - (-Q * y) * (Q ^ 4) ^ n ≠ 0 := fun n ↦ by
    rw [← zpow_natCast Q 4, ← zpow_mul, show ((4 : ℕ) : ℤ) * n = 4 * n by norm_num]
    simpa [neg_mul, sub_neg_eq_add] using hyM n
  have hM := appellLerchM3_shift (x := -Q * y) hQ4_0 hQ4_1 hxM
  have hE := appellLerchE_quartic_shift hQ0 hQ1 hyE
  rw [appellLerchF_def, appellLerchF_def]
  have harg : -Q * (Q ^ 4 * y) = Q ^ 4 * (-Q * y) := by ring
  rw [harg]
  linear_combination hE + (2 * Q) * hM

/-- Quartic invariance `appellLerchH1 (Q ^ 4 * y) Q = appellLerchH1 y Q`. -/
lemma appellLerchH1_quartic_shift {y Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1) (hy : y ≠ 0)
    (hyE : ∀ n : ℤ, 1 - y * Q ^ (2 * n) ≠ 0)
    (hyM : ∀ n : ℤ, 1 + Q * y * Q ^ (4 * n) ≠ 0) :
    appellLerchH1 (Q ^ 4 * y) Q = appellLerchH1 y Q := by
  have hQ2_0 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ0
  have hQ4_0 : Q ^ 4 ≠ 0 := pow_ne_zero 4 hQ0
  have hF := appellLerchF_quartic_shift hQ0 hQ1 hyE hyM
  have hT1 : jTheta (Q ^ 4 * y) (Q ^ 2) = (Q ^ 2 * y ^ 2)⁻¹ * jTheta y (Q ^ 2) := by
    simpa [← pow_mul] using jTheta_shift_sq hQ2_0 hy
  have hT2 : jTheta (-Q * (Q ^ 4 * y)) (Q ^ 4) =
      (-Q * y)⁻¹ * jTheta (-Q * y) (Q ^ 4) * (-1) := by
    rw [show -Q * (Q ^ 4 * y) = Q ^ 4 * (-Q * y) by ring,
      jTheta_shift hQ4_0 (mul_ne_zero (neg_ne_zero.mpr hQ0) hy)]
    ring
  rw [appellLerchH1_def, appellLerchH1_def, hF, hT1, hT2]
  field_simp [hQ0, hy]

/-- Bridge from `evalAt_mockThetaF` to `appellLerchM3`:
`f(q) = 2 - 2 M_3(-1, q)` for `q ≠ 0` with `‖q‖ < 1 / 32`. -/
lemma evalAt_mockThetaF_eq_appellLerchM3 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1 / 32) :
    (mockThetaF ℂ).evalAt q = 2 - 2 * appellLerchM3 (-1) q := by
  have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hinf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have hadd_ne : ∀ m : ℕ, 1 ≤ m → 1 + q ^ m ≠ 0 := fun m hm h ↦ by
    have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hneg_ne : ∀ n : ℤ, 1 - (-1 : ℂ) * q ^ n ≠ 0 := fun n h ↦ by
    rw [neg_one_mul, sub_neg_eq_add] at h
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn
      cases n with
      | zero => simp at h
      | succ k =>
        rw [zpow_natCast] at h
        exact hadd_ne (k + 1) (by omega) h
    · have hk : 1 ≤ (-n).toNat := by omega
      have h1 : 1 + q ^ (-n).toNat = 0 := by
        have hqn : q ^ n = (q ^ (-n).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
        rw [hqn] at h
        field_simp [pow_ne_zero _ hq0] at h
        linear_combination h
      exact hadd_ne (-n).toNat hk h1
  have hsum_A3 : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n * (n + 1) / 2) / (1 - (-1 : ℂ) * q ^ n) :=
    appellLerchA3_summable hq0 hq1 hneg_ne
  have hsum_pent : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (3 * n - 1) / 2) := by
    refine (QCalculus.summable_norm_jacobi_triple_product (q := q ^ 3) (z := q) hq3
      hq0).of_norm.congr fun n ↦ ?_
    obtain ⟨k, hk⟩ := two_dvd_mul_sub_one n
    have hexp : 3 * (n * (n - 1) / 2) + n = n * (3 * n - 1) / 2 := by
      have hb : n * (3 * n - 1) = 2 * (3 * k + n) := by
        have hsub : n * (3 * n - 1) = 3 * (n * (n - 1)) + 2 * n := by ring
        rw [hsub, hk]; ring
      rw [hk, hb, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [← zpow_natCast q 3, ← zpow_mul, show ((3 : ℕ) : ℤ) = 3 by rfl,
      mul_assoc, ← zpow_add₀ hq0, hexp]
  have hsplit_pent : TauCeti.qPochhammerInf q q =
      1 + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) * (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) +
        q ^ ((r + 1) * (3 * (r + 1) + 1) / 2)) := by
    rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq1,
      tsum_int_eq_zero_add_nat_pair _ hsum_pent]
    simp only [zpow_zero, zero_mul, Int.zero_ediv, one_mul]
    congr 1
    refine tsum_congr fun r ↦ ?_
    have he1 : ((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1) / 2 =
        (((r + 1) * (3 * (r + 1) - 1) / 2 : ℕ) : ℤ) := by
      zify [show 1 ≤ 3 * (r + 1) by omega]
    have he2 : (-((r + 1 : ℕ) : ℤ)) * (3 * (-((r + 1 : ℕ) : ℤ)) - 1) / 2 =
        (((r + 1) * (3 * (r + 1) + 1) / 2 : ℕ) : ℤ) := by
      zify [show 0 ≤ (r + 1) * (3 * (r + 1) + 1) by positivity]; ring_nf
    rw [he1, he2, neg_one_zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  have hsplit_A3 : appellLerchA3 (-1) q =
      1 / 2 + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) *
        (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) + q ^ ((r + 1) * (3 * (r + 1) + 3) / 2)) /
          (1 + q ^ (r + 1)) := by
    rw [appellLerchA3_def, tsum_int_eq_zero_add_nat_pair _ hsum_A3]
    simp only [zpow_zero, one_mul, neg_one_mul, sub_neg_eq_add]
    have h0_term : q ^ (3 * (0 : ℤ) * (0 + 1) / 2) / (1 + 1) = 1 / 2 := by norm_num
    rw [h0_term]
    congr 1
    refine tsum_congr fun r ↦ ?_
    have h1 : 3 * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) / 2 =
        (((r + 1) * (3 * (r + 1) + 3) / 2 : ℕ) : ℤ) := by zify; ring_nf
    have h2 : 3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2 =
        (((r + 1) * (3 * (r + 1) - 3) / 2 : ℕ) : ℤ) := by
      zify [show 3 ≤ 3 * (r + 1) by omega]; ring_nf
    have h3 : (r + 1) * (3 * (r + 1) - 3) / 2 + (r + 1) =
        (r + 1) * (3 * (r + 1) - 1) / 2 := by
      have hd : 2 ∣ (r + 1) * (3 * (r + 1) - 3) := by
        have hx : (r + 1) * (3 * (r + 1) - 3) = 3 * (r * (r + 1)) := by
          zify [show 3 ≤ 3 * (r + 1) by omega]; ring
        rw [hx]
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨3 * k * (2 * k + 1), by ring⟩
        · exact ⟨3 * (2 * k + 1) * (k + 1), by ring⟩
      have heq : (r + 1) * (3 * (r + 1) - 3) + 2 * (r + 1) = (r + 1) * (3 * (r + 1) - 1) := by
        zify [show 3 ≤ 3 * (r + 1) by omega, show 1 ≤ 3 * (r + 1) by omega]; ring
      omega
    have hqpow : q ^ (r + 1) ≠ 0 := pow_ne_zero _ hq0
    have h1p : 1 + q ^ (r + 1) ≠ 0 := hadd_ne (r + 1) (by omega)
    have hden2 : 1 + (q ^ (r + 1))⁻¹ = (1 + q ^ (r + 1)) / q ^ (r + 1) := by
      field_simp [hqpow]; ring
    rw [neg_one_zpow_neg, h1, h2, zpow_neg]
    simp only [zpow_natCast]
    rw [hden2]
    field_simp [hqpow, h1p]
    rw [← pow_add, add_comm (r + 1), h3, add_comm]
  have hsum_f : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) + 1) / 2) / (1 + q ^ (r + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left
      (1 / (1 - ‖q‖))) fun r ↦ ?_
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have hpow : ‖q‖ ^ ((r + 1) * (3 * (r + 1) + 1) / 2) ≤ ‖q‖ ^ r :=
      pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by
        have : 2 * r ≤ (r + 1) * (3 * (r + 1) + 1) := by nlinarith
        omega)
    have hden : 1 - ‖q‖ ≤ ‖1 + q ^ (r + 1)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-q ^ (r + 1))
      rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h1
      have hp : ‖q‖ ^ (r + 1) ≤ ‖q‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega : 1 ≤ r + 1)
      linarith
    rw [div_eq_mul_inv, mul_comm (1 / _), one_div]
    exact mul_le_mul hpow (inv_anti₀ (by linarith) hden) (by positivity) (by positivity)
  have hsum_A3_nat : Summable fun r : ℕ ↦
      (-1 : ℂ) ^ (r + 1) *
        (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) + q ^ ((r + 1) * (3 * (r + 1) + 3) / 2)) /
          (1 + q ^ (r + 1)) := by
    refine (summable_nat_pair_succ hsum_A3).congr fun r ↦ ?_
    have h1 : 3 * ((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) + 1) / 2 =
        (((r + 1) * (3 * (r + 1) + 3) / 2 : ℕ) : ℤ) := by zify; ring_nf
    have h2 : 3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2 =
        (((r + 1) * (3 * (r + 1) - 3) / 2 : ℕ) : ℤ) := by
      zify [show 3 ≤ 3 * (r + 1) by omega]; ring_nf
    have h3 : (r + 1) * (3 * (r + 1) - 3) / 2 + (r + 1) =
        (r + 1) * (3 * (r + 1) - 1) / 2 := by
      have hd : 2 ∣ (r + 1) * (3 * (r + 1) - 3) := by
        have hx : (r + 1) * (3 * (r + 1) - 3) = 3 * (r * (r + 1)) := by
          zify [show 3 ≤ 3 * (r + 1) by omega]; ring
        rw [hx]
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨3 * k * (2 * k + 1), by ring⟩
        · exact ⟨3 * (2 * k + 1) * (k + 1), by ring⟩
      have heq : (r + 1) * (3 * (r + 1) - 3) + 2 * (r + 1) = (r + 1) * (3 * (r + 1) - 1) := by
        zify [show 3 ≤ 3 * (r + 1) by omega, show 1 ≤ 3 * (r + 1) by omega]; ring
      omega
    have hqpow : q ^ (r + 1) ≠ 0 := pow_ne_zero _ hq0
    have h1p : 1 + q ^ (r + 1) ≠ 0 := hadd_ne (r + 1) (by omega)
    have hden2 : 1 + (q ^ (r + 1))⁻¹ = (1 + q ^ (r + 1)) / q ^ (r + 1) := by
      field_simp [hqpow]; ring
    rw [neg_one_zpow_neg]
    simp only [neg_one_mul, sub_neg_eq_add, h1, h2, zpow_neg, zpow_natCast]
    rw [hden2]
    field_simp [hqpow, h1p]
    rw [← pow_add, add_comm (r + 1), h3, add_comm]
  have hf := qPochhammerInf_mul_evalAt_mockThetaF hq
  have hcomb : TauCeti.qPochhammerInf q q * (mockThetaF ℂ).evalAt q +
      2 * appellLerchA3 (-1) q = 2 * TauCeti.qPochhammerInf q q := by
    rw [hf, hsplit_A3, hsplit_pent]
    have hterm_eq : (∑' r : ℕ, (2 * ((-1 : ℂ) ^ (r + 1) *
          q ^ ((r + 1) * (3 * (r + 1) + 1) / 2) / (1 + q ^ (r + 1))) +
          (-1 : ℂ) ^ (r + 1) * (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) +
            q ^ ((r + 1) * (3 * (r + 1) + 3) / 2)) / (1 + q ^ (r + 1)))) =
        ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) *
          (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) + q ^ ((r + 1) * (3 * (r + 1) + 1) / 2)) := by
      refine tsum_congr fun r ↦ ?_
      have he1 : (r + 1) * (3 * (r + 1) + 1) / 2 = (r + 1) * (3 * (r + 1) - 1) / 2 + (r + 1) := by
        have hd1 : 2 ∣ (r + 1) * (3 * (r + 1) - 1) := by
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
            zify [show 1 ≤ 3 * (k + k + 1) by omega]; ring
          · refine ⟨(k + 1) * (6 * k + 5), ?_⟩
            zify [show 1 ≤ 3 * (2 * k + 1 + 1) by omega]; ring
        have heq : (r + 1) * (3 * (r + 1) + 1) = (r + 1) * (3 * (r + 1) - 1) + 2 * (r + 1) := by
          zify [show 1 ≤ 3 * (r + 1) by omega]; ring
        omega
      have he2 : (r + 1) * (3 * (r + 1) + 3) / 2 = (r + 1) * (3 * (r + 1) + 1) / 2 + (r + 1) := by
        have heq :
            (r + 1) * (3 * (r + 1) + 3) = (r + 1) * (3 * (r + 1) + 1) + 2 * (r + 1) := by ring
        omega
      rw [he2, he1, pow_add, pow_add]
      field_simp [hadd_ne (r + 1) (by omega)]
      ring
    calc (1 + 4 * ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) *
            q ^ ((r + 1) * (3 * (r + 1) + 1) / 2) / (1 + q ^ (r + 1))) +
          2 * (1 / 2 + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) *
            (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) +
              q ^ ((r + 1) * (3 * (r + 1) + 3) / 2)) / (1 + q ^ (r + 1)))
        = 2 + 2 * ((∑' r : ℕ, 2 * ((-1 : ℂ) ^ (r + 1) *
            q ^ ((r + 1) * (3 * (r + 1) + 1) / 2) / (1 + q ^ (r + 1)))) +
            ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) *
              (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) +
                q ^ ((r + 1) * (3 * (r + 1) + 3) / 2)) / (1 + q ^ (r + 1))) := by
            rw [tsum_mul_left]; ring
      _ = 2 + 2 * ∑' r : ℕ, (2 * ((-1 : ℂ) ^ (r + 1) *
            q ^ ((r + 1) * (3 * (r + 1) + 1) / 2) / (1 + q ^ (r + 1))) +
            (-1 : ℂ) ^ (r + 1) * (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) +
              q ^ ((r + 1) * (3 * (r + 1) + 3) / 2)) / (1 + q ^ (r + 1))) := by
            rw [(hsum_f.mul_left 2).tsum_add hsum_A3_nat]
      _ = 2 * (1 + ∑' r : ℕ, (-1 : ℂ) ^ (r + 1) *
            (q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) + q ^ ((r + 1) * (3 * (r + 1) + 1) / 2))) := by
            rw [hterm_eq]; ring
  rw [appellLerchM3_def]
  field_simp [hinf_ne]
  linear_combination hcomb

/-- Bridge from `evalAt_mockThetaOmega` to `appellLerchM3`:
`ω(q) = M_3(q, q^2)` for `q ≠ 0` with `‖q‖ < 1 / 32`. -/
lemma evalAt_mockThetaOmega_eq_appellLerchM3 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1 / 32) :
    (mockThetaOmega ℂ).evalAt q = appellLerchM3 q (q ^ 2) := by
  have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2_1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hinf2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_1 hq2_1
  have hsub_ne : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0 := fun m hm h ↦ by
    have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hx_ne : ∀ n : ℤ, 1 - q * (q ^ 2) ^ n ≠ 0 := fun n h ↦ by
    have heq : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_one_add₀ hq0]; congr 1; ring
    rw [heq] at h
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn
      rw [show (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at h
      exact hsub_ne (2 * n + 1) (by omega) h
    · have hk : 1 ≤ (-2 * n - 1).toNat := by omega
      have h1 : 1 - q ^ (-2 * n - 1).toNat = 0 := by
        have hqn : q ^ (2 * n + 1) = (q ^ (-2 * n - 1).toNat)⁻¹ := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg]
          congr 1; ring
        rw [hqn] at h
        field_simp [pow_ne_zero _ hq0] at h
        linear_combination -h
      exact hsub_ne (-2 * n - 1).toNat hk h1
  have hsum_A3 := appellLerchA3_summable hq2_0 hq2_1 hx_ne
  have hsplit : appellLerchA3 q (q ^ 2) =
      ∑' r : ℕ, (-1 : ℂ) ^ r * q ^ (3 * r ^ 2 + 3 * r) * (1 + q ^ (2 * r + 1)) /
        (1 - q ^ (2 * r + 1)) := by
    rw [appellLerchA3_def, tsum_int_eq_nat_pair _ hsum_A3]
    refine tsum_congr fun r ↦ ?_
    have he1 : 2 * (3 * (r : ℤ) * ((r : ℤ) + 1) / 2) = ((3 * r ^ 2 + 3 * r : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := two_dvd_mul_add_one r
      have h1 : 3 * (r : ℤ) * ((r : ℤ) + 1) = 2 * (3 * k) := by linear_combination 3 * hk
      rw [h1, Int.mul_ediv_cancel_left _ (by norm_num)]
      have heq : 2 * (3 * k) = 3 * ((r : ℤ) * ((r : ℤ) + 1)) := by linear_combination -3 * hk
      rw [heq]; push_cast; ring
    have he2 : 2 * (3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2) =
        ((3 * r ^ 2 + 3 * r : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := two_dvd_mul_add_one r
      have h1 : 3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) = 2 * (3 * k) := by
        have hx : (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) = (r : ℤ) * ((r : ℤ) + 1) := by
          push_cast; ring
        rw [mul_assoc (3 : ℤ), hx]; linear_combination 3 * hk
      rw [h1, Int.mul_ediv_cancel_left _ (by norm_num)]
      have heq : 2 * (3 * k) = 3 * ((r : ℤ) * ((r : ℤ) + 1)) := by linear_combination -3 * hk
      rw [heq]; push_cast; ring
    have hpow1 : q * (q ^ 2) ^ (r : ℤ) = q ^ (2 * r + 1) := by
      rw [zpow_natCast, ← pow_mul, ← pow_succ']
    have hpow2 : q * (q ^ 2) ^ (-((r + 1 : ℕ) : ℤ)) = (q ^ (2 * r + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← pow_mul, show 2 * (r + 1) = 1 + (2 * r + 1) by omega, pow_add]
      field_simp [hq0, pow_ne_zero _ hq0]
    have hnum1 : (q ^ 2) ^ (3 * (r : ℤ) * ((r : ℤ) + 1) / 2) = q ^ (3 * r ^ 2 + 3 * r) := by
      rw [← zpow_natCast q 2, ← zpow_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, he1, zpow_natCast]
    have hnum2 : (q ^ 2) ^ (3 * (-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) + 1) / 2) =
        q ^ (3 * r ^ 2 + 3 * r) := by
      rw [← zpow_natCast q 2, ← zpow_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, he2, zpow_natCast]
    rw [neg_one_zpow_neg, hnum1, hnum2, hpow1, hpow2, zpow_natCast, zpow_natCast,
      pow_succ (-1 : ℂ) r]
    set w := q ^ (2 * r + 1)
    have hw0 : w ≠ 0 := pow_ne_zero _ hq0
    have hne : 1 - w ≠ 0 := hsub_ne (2 * r + 1) (by omega)
    have hden2 : 1 - w⁻¹ = -(1 - w) / w := by field_simp [hw0]; ring
    rw [hden2]
    field_simp [hne, hw0]
  rw [appellLerchM3_def, hsplit, ← qPochhammerInf_mul_evalAt_mockThetaOmega hq]
  field_simp [hinf2_ne]

/-- Bridge from `qPochhammerInf_mul_evalAt_mockThetaPsi_neg` to `appellLerchM3`:
`ψ(-q) = -q M_3(-q, q^4)` for `q ≠ 0` with `‖q‖ < 1 / 32`. -/
lemma evalAt_mockThetaPsi_neg_eq_appellLerchM3 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1 / 32) :
    (mockThetaPsi ℂ).evalAt (-q) = -q * appellLerchM3 (-q) (q ^ 4) := by
  have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hinf4_ne : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hpsi := qPochhammerInf_mul_evalAt_mockThetaPsi_neg hq0 hq
  rw [appellLerchM3_def, appellLerchA3_def]
  field_simp [hinf4_ne]
  have hrew : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 4) ^ (3 * n * (n + 1) / 2) /
      (1 - -(q * (q ^ 4) ^ n))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 4) ^ (3 * n * (n + 1) / 2) /
        (1 - -q * (q ^ 4) ^ n) := tsum_congr fun n ↦ by ring_nf
  rw [hrew]
  linear_combination hpsi

/-- Even-variable combination `M_3(x, Q) + M_3(-x, Q) = E(x^2, Q)`. -/
lemma appellLerchM3_add_neg {x Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hx : ∀ n : ℤ, 1 - x ^ 2 * Q ^ (2 * n) ≠ 0) :
    appellLerchM3 x Q + appellLerchM3 (-x) Q = appellLerchE (x ^ 2) Q := by
  have hinf_ne : TauCeti.qPochhammerInf Q Q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ1 hQ1
  have hfac : ∀ n : ℤ, (1 - x * Q ^ n) * (1 + x * Q ^ n) = 1 - x ^ 2 * Q ^ (2 * n) := fun n ↦ by
    rw [show (2 : ℤ) * n = n + n by ring, zpow_add₀ hQ0]; ring
  have hxp : ∀ n : ℤ, 1 - x * Q ^ n ≠ 0 := fun n h ↦
    hx n (by rw [← hfac n, h, zero_mul])
  have hxm : ∀ n : ℤ, 1 - (-x) * Q ^ n ≠ 0 := fun n h ↦
    hx n (by rw [← hfac n]; rw [neg_mul, sub_neg_eq_add] at h; rw [h, mul_zero])
  have hsum1 := appellLerchA3_summable hQ0 hQ1 hxp
  have hsum2 := appellLerchA3_summable hQ0 hQ1 hxm
  rw [appellLerchM3_def, appellLerchM3_def, appellLerchE_def, appellLerchA3_def,
    appellLerchA3_def, ← add_div, ← hsum1.tsum_add hsum2, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have h1 := hxp n
  have h2 := hxm n
  rw [neg_mul, sub_neg_eq_add] at h2 ⊢
  have h3 := hx n
  rw [← hfac n] at h3 ⊢
  field_simp [h1, h2]
  ring

end AppellIdentities

end Papers.arxiv_2610_20135
