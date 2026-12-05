module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22267.ThetaAddition
public import PaperLib.Analysis.QCalculus.RamanujanPsi
import PaperLib.Analysis.QCalculus.RamanujanPsi11
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Level-10 Theta Function Identities

This module formalizes Section 3 of
*On a new modular equation of degree five and Eisenstein series identities of associated levels*
(`arXiv:2604.22267`), establishing level-10 theta function identities via Ramanujan's
${}_1\psi_1$ summation formula:

1. Bilateral Lambert form of Ramanujan's ${}_1\psi_1$ summation (`b = a q`, `\eqref{1sum}`), its
   `q ↦ q^10` specialization (`\eqref{1sum2_10}`), and level-10 evaluations at `z = q^5`,
   `a ∈ {-q, -q^3}`.
2. Berndt's Lambert series expansions for `ψ(q²)²` and `φ(q)²`.
3. Lemma 3.1: `Ω₁(q) - Ω₂(q) = (ψ(q²)² - q² ψ(q^{10})²) / ψ(-q⁵)²`.
4. Repaired Harshitha et al. identity:
   `Γ₁(q) - Γ₂(q) = (φ(q)² - φ(q⁵)²) / (2 φ(-q^{10})²)`.
5. Theorem 3.1: level-10 formula for `Γ₁(q)² + Γ₂(q)²`.
6. Theorem 3.2: level-10 formula for `Ω₁(q)² + Ω₂(q)²`.
7. Repaired odd-`k` identity of Bhat et al., its `k = 5` specialization for `1 / Ω₁ - 1 / Ω₂`,
   and Theorem 3.3 for `1 / Ω₁² + 1 / Ω₂²`.

## Source correspondence

* Section 3 (`\eqref{1sum}`, `\eqref{1sum2_10}`, `\eqref{3.2a}`):
  `tsum_bilateral_lambert_eq_ramanujanF`, `tsum_bilateral_lambert_pow_ten`,
  `tsum_qpow_five_div_one_add_qpow_ten_add_one`, `tsum_qpow_five_div_one_add_qpow_ten_add_three`,
  `psi_sq_two_eq_tsum_lambert`, `phi_sq_eq_one_add_four_tsum_lambert`,
  `psi_sq_two_sub_qpow_two_mul_psi_sq_ten`, `erratum_1sum_abs_omitted_false`,
  `erratum_3_2a_printed_false`.
* Lemma 3.1: `omega1_sub_omega2`.
* Theorem 3.1 & Harshitha et al. (3.19): `gamma1_sub_gamma2`,
  `gamma1_sq_add_gamma2_sq`, `erratum_harshitha319_printed_false`.
* Theorem 3.2: `omega1_sq_add_omega2_sq`.
* Theorem 3.3 & Bhat et al.: `sum_bhat_odd`, `sum_bhat_odd_of_odd`,
  `inv_omega1_sub_inv_omega2`, `inv_omega1_sq_add_inv_omega2_sq`,
  `erratum_bhat_odd_printed_k3_false`.

## Formalization Notes

* In `\eqref{1sum}` (`L205`), the convergence condition `b/a < |z| < 1` omits `|·|` around `b/a`;
  even when `b/a ∈ ℝ` satisfies `b/a < |z| < 1`, negative `b/a ≤ -|z|` falls outside
  `|b/a| < |z| < 1` and diverges (`erratum_1sum_abs_omitted_false`).
* In `\eqref{3.2a}` (`L238`), the intermediate display prints
  `q^3 \sum_{k=0}^\infty q^{5k}/(1+q^{10k+5})` where the `r = 2` residue class gives
  `q^2 \sum_{k=0}^\infty q^{5k}/(1+q^{10k+5})` (`erratum_3_2a_printed_false`).
* In the proof of Theorem 3.1 (`\label{TD}`, `L315`), the quoted identity of Harshitha et al.
  prints `+` instead of `-` in the numerator of `Γ₁ - Γ₂`; the true identity is
  `Γ₁(q) - Γ₂(q) = (φ(q)² - φ(q⁵)²) / (2 φ(-q^{10})²)` (`erratum_harshitha319_printed_false`).
* In the proof of Theorem 3.3 (`\label{T/F}`, `L354–355`), the quoted identity of Bhat et al.
  prints `for any k ∈ ℕ` instead of odd `k` and omits `(-1)^{(k-1)/2}` on the RHS
  (`erratum_bhat_odd_printed_k3_false`).
-/

public section

namespace Papers.arxiv_2604_22267

open TauCeti

/-! ### Norm, zero-value, and bilateral series reindexing helpers -/

private lemma norm_pow_lt_one_lt {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma norm_pow_lt_norm_pow {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b : ℕ} (hab : a < b) :
    ‖q ^ b‖ < ‖q ^ a‖ := by
  rw [norm_pow, norm_pow]
  exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq hab

private lemma norm_zpow_ne_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    ‖q ^ k‖ ≠ 1 := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rw [norm_zpow]
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · have hpos : 0 < (-k).toNat := by omega
    have hcast : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have h1 : ‖q‖ ^ (-k).toNat < 1 := pow_lt_one₀ hq_pos.le hq hpos.ne'
    have h2 : 1 < ‖q‖ ^ k := by
      rw [← Int.neg_neg k, zpow_neg, ← hcast, zpow_natCast]
      exact (one_lt_inv₀ (pow_pos hq_pos _)).mpr h1
    exact h2.ne'
  · exact absurd rfl hk
  · have hpos : 0 < k.toNat := by omega
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hgt.le
    rw [← hcast, zpow_natCast]
    exact (pow_lt_one₀ hq_pos.le hq hpos.ne').ne

private lemma neg_zpow_ne_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℤ} (hk : k ≠ 0) :
    -(q ^ k) ≠ 1 := by
  intro h
  have hn := congrArg norm h
  rw [norm_neg, norm_one] at hn
  exact norm_zpow_ne_one hq0 hq hk hn

private lemma phi_zero : phi 0 = 1 := by
  rw [phi_eq_qPochhammerInf (by norm_num), neg_zero, qPochhammerInf_zero_left, div_one]

private lemma psi_zero : psi 0 = 1 := by
  rw [psi_eq_qPochhammerInf (by norm_num), zero_pow two_ne_zero,
    qPochhammerInf_zero_left, div_one]

private lemma ramanujanF_zero_zero : ramanujanF 0 0 = 1 := by
  rw [← phi_def, phi_zero]

private lemma omega1_zero : omega1 0 = 1 := by
  rw [omega1_def]
  simp [ramanujanF_zero_zero]

private lemma omega2_zero : omega2 0 = 0 := by
  rw [omega2_def]
  simp

private lemma gamma1_zero : gamma1 0 = 1 := by
  rw [gamma1_def]
  simp [ramanujanF_zero_zero]

private lemma gamma2_zero : gamma2 0 = 1 := by
  rw [gamma2_def]
  simp [ramanujanF_zero_zero]

private lemma qPochhammerInf_neg_one {r : ℂ} (hr : ‖r‖ < 1) :
    qPochhammerInf (-1) r = 2 * qPochhammerInf (-r) r := by
  rw [QSeries.qPochhammerInf_eq_tprod (-1) hr, QSeries.qPochhammerInf_eq_tprod (-r) hr,
    tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - -1 * r ^ n)
      (by simpa [mul_comm] using multipliable_one_sub_pow_mul hr (-1))]
  simp [pow_zero, mul_one, sub_neg_eq_add, one_add_one_eq_two, pow_succ', mul_comm]

private lemma qPochhammerInf_odd_mul_neg_odd_mul_neg_even {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) =
      1 := by
  have hq2 := norm_pow_lt_one_lt hq two_ne_zero
  have hne : qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [norm_neg] using hq2)
  have hdiv := QSeries.qPochhammerInf_neg_odd_eq_div hq
  have hmul : qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) =
      qPochhammerInf (-q) q := by
    rw [hdiv, div_mul_cancel₀ _ hne]
  rw [mul_assoc, hmul, mul_comm, QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq]

private lemma qPochhammerInf_cube_div_phi {t : ℂ} (ht : ‖t‖ < 1) :
    qPochhammerInf (t ^ 2) (t ^ 2) ^ 3 / phi t = psi (-t) ^ 2 := by
  have ht2 := norm_pow_lt_one_lt ht two_ne_zero
  rw [phi_eq_fSub ht, psi_neg_eq_fSub ht, ← fSub_eq_qPochhammerInf ht2]
  have h1 := fSub_ne_zero ht (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero ht (by decide : 2 ≠ 0)
  have h4 := fSub_ne_zero ht (by decide : 4 ≠ 0)
  field_simp [h1, h2, h4]

private lemma tsum_int_eq_tsum_nat_add_tsum_neg {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' k : ℕ, f k) + (∑' k : ℕ, f (-(k : ℤ) - 1)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ (k : ℤ)) (fun k ↦ -(k : ℤ) - 1)
      invFun := fun n ↦ if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
      left_inv := fun x ↦ by
        rcases x with k | k
        · simp
        · simp; omega
      right_inv := fun n ↦ by
        dsimp only
        split_ifs with hn
        · simp only [Sum.elim_inl]; omega
        · simp only [Sum.elim_inr]; omega }
  rw [← e.tsum_eq, Summable.tsum_sum]
  · refine congrArg₂ (· + ·) (tsum_congr fun k ↦ rfl) (tsum_congr fun k ↦ rfl)
  · exact hf.comp_injective fun k₁ k₂ h ↦ by simp at h; omega
  · exact hf.comp_injective fun k₁ k₂ h ↦ by simp at h; omega

private lemma tsum_int_of_even {f : ℤ → ℂ} (hf : Summable f) (heven : ∀ n : ℤ, f (-n) = f n) :
    (∑' n : ℤ, f n) = f 0 + 2 * ∑' k : ℕ, f (k + 1) := by
  have hnat : Summable fun k : ℕ ↦ f k :=
    hf.comp_injective fun a b h ↦ Nat.cast_injective h
  have hneg : (∑' k : ℕ, f (-(k : ℤ) - 1)) = ∑' k : ℕ, f (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    rw [← heven ((k : ℤ) + 1)]
    congr 1; ring
  rw [tsum_int_eq_tsum_nat_add_tsum_neg hf, hnat.tsum_eq_zero_add, Nat.cast_zero, hneg]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

private lemma tsum_int_of_neg_sub_one {f : ℤ → ℂ} (hf : Summable f)
    (hsym : ∀ n : ℤ, f (-n - 1) = f n) :
    (∑' n : ℤ, f n) = 2 * ∑' k : ℕ, f k := by
  rw [tsum_int_eq_tsum_nat_add_tsum_neg hf]
  have hneg : (∑' k : ℕ, f (-(k : ℤ) - 1)) = ∑' k : ℕ, f k :=
    tsum_congr fun k ↦ hsym k
  rw [hneg, two_mul]

private lemma tsum_int_shift_sub_of_even {f : ℤ → ℂ} (heven : ∀ n : ℤ, f (-n) = f n)
    {M r : ℕ} (hr : r ≤ M) :
    (∑' n : ℤ, f (n * (M : ℤ) + ((M - r : ℕ) : ℤ))) =
      ∑' n : ℤ, f (n * (M : ℤ) + (r : ℤ)) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n ↦ -n - 1
      invFun := fun n ↦ -n - 1
      left_inv := fun n ↦ by ring
      right_inv := fun n ↦ by ring }
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcast : ((M - r : ℕ) : ℤ) = (M : ℤ) - (r : ℤ) := Nat.cast_sub hr
  change f ((-n - 1) * (M : ℤ) + ((M - r : ℕ) : ℤ)) = f (n * (M : ℤ) + (r : ℤ))
  rw [hcast, ← heven (n * (M : ℤ) + (r : ℤ))]
  congr 1; ring

private lemma sum_Icc_one_eq_sum_range (h : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, h j) = ∑ k ∈ Finset.range m, h (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma sum_fin_odd_eq_zero_add_Icc (g : ℕ → ℂ) (m : ℕ) :
    (∑ r : Fin (2 * m + 1), g r) =
      g 0 + ∑ j ∈ Finset.Icc 1 m, (g j + g (2 * m + 1 - j)) := by
  have hadd : (∑ k ∈ Finset.range (2 * m), g (k + 1)) =
      (∑ k ∈ Finset.range m, g (k + 1)) + ∑ k ∈ Finset.range m, g (m + k + 1) := by
    rw [show 2 * m = m + m by omega, Finset.sum_range_add]
  have href : (∑ k ∈ Finset.range m, g (m + k + 1)) =
      ∑ k ∈ Finset.range m, g (2 * m + 1 - (k + 1)) := by
    rw [← Finset.sum_range_reflect (fun k ↦ g (m + k + 1)) m]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    congr 1; omega
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_succ', hadd, href, add_comm,
    ← Finset.sum_add_distrib, ← sum_Icc_one_eq_sum_range (fun j ↦ g j + g (2 * m + 1 - j)) m]

private lemma pow_zpow_eq {q : ℂ} (a : ℕ) (n : ℤ) : (q ^ a) ^ n = q ^ ((a : ℤ) * n) := by
  have ha : q ^ a = q ^ (a : ℤ) := (zpow_natCast q a).symm
  rw [ha, ← zpow_mul]

private lemma q_mul_pow_zpow_eq {q : ℂ} (hq0 : q ≠ 0) (a b : ℕ) (n : ℤ) :
    q ^ a * (q ^ b) ^ n = q ^ ((b : ℤ) * n + (a : ℤ)) := by
  rw [pow_zpow_eq b n, ← zpow_natCast q a, ← zpow_add₀ hq0, add_comm]

private lemma tsum_lambert_psi_shift {q : ℂ} (hq0 : q ≠ 0) {r : ℕ} (hr : r ≤ 4) :
    (∑' n : ℤ, q ^ (n * 5 + ((4 - r : ℕ) : ℤ)) /
        (1 + q ^ (2 * (n * 5 + ((4 - r : ℕ) : ℤ)) + 1))) =
      ∑' n : ℤ, q ^ (n * 5 + (r : ℤ)) / (1 + q ^ (2 * (n * 5 + (r : ℤ)) + 1)) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n ↦ -n - 1
      invFun := fun n ↦ -n - 1
      left_inv := fun n ↦ by ring
      right_inv := fun n ↦ by ring }
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcast : ((4 - r : ℕ) : ℤ) = 4 - (r : ℤ) := Nat.cast_sub hr
  change q ^ ((-n - 1) * 5 + ((4 - r : ℕ) : ℤ)) /
      (1 + q ^ (2 * ((-n - 1) * 5 + ((4 - r : ℕ) : ℤ)) + 1)) =
    q ^ (n * 5 + (r : ℤ)) / (1 + q ^ (2 * (n * 5 + (r : ℤ)) + 1))
  have hnum : (-n - 1) * 5 + (4 - (r : ℤ)) = -(n * 5 + (r : ℤ)) - 1 := by ring
  rw [hcast, hnum, show 2 * (-(n * 5 + (r : ℤ)) - 1) + 1 = -(2 * (n * 5 + (r : ℤ)) + 1) by ring]
  have hne : q ^ (2 * (n * 5 + (r : ℤ)) + 1) ≠ 0 := zpow_ne_zero _ hq0
  have ha : q ^ (-(n * 5 + (r : ℤ)) - 1) * q ^ (2 * (n * 5 + (r : ℤ)) + 1) =
      q ^ (n * 5 + (r : ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  have hb : (1 + q ^ (-(2 * (n * 5 + (r : ℤ)) + 1))) * q ^ (2 * (n * 5 + (r : ℤ)) + 1) =
      1 + q ^ (2 * (n * 5 + (r : ℤ)) + 1) := by
    rw [add_mul, one_mul, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, add_comm]
  rw [← mul_div_mul_right _ _ hne, ha, hb]

/-! ### Bilateral Lambert form of Ramanujan's ${}_1\psi_1$ summation (`\eqref{1sum}`) -/

/-- Bilateral Lambert specialization (`b = a q`, `\eqref{1sum}`) of Ramanujan's ${}_1\psi_1$
summation formula in terms of `ramanujanF` and `qPochhammerInf`:
for `0 < ‖q‖ < ‖z‖ < 1`, `a ≠ 0`, and `a * q ^ n ≠ 1` (`∀ n : ℤ`),
`∑' n : ℤ, z ^ n / (1 - a * q ^ n) = f(-a z, -q/(a z)) (q; q)_∞³ / (f(-z, -q/z) f(-a, -q/a))`. -/
theorem tsum_bilateral_lambert_eq_ramanujanF {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hz_lo : ‖q‖ < ‖z‖) (hz_hi : ‖z‖ < 1) (ha_ne : ∀ n : ℤ, a * q ^ n ≠ 1) :
    (∑' n : ℤ, z ^ n / (1 - a * q ^ n)) =
      ramanujanF (-a * z) (-(q / (a * z))) * qPochhammerInf q q ^ 3 /
        (ramanujanF (-z) (-(q / z)) * ramanujanF (-a) (-(q / a))) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg q) hz_lo)
  have h1 : (-a * z) * (-(q / (a * z))) = q := by field_simp [ha0, hz0]
  have h2 : (-z) * (-(q / z)) = q := by field_simp [hz0]
  have h3 : (-a) * (-(q / a)) = q := by field_simp [ha0]
  have hf1 : ramanujanF (-a * z) (-(q / (a * z))) =
      qPochhammerInf (a * z) q * qPochhammerInf (q / (a * z)) q * qPochhammerInf q q := by
    rw [ramanujanF_eq_qPochhammerInf (by rw [h1]; exact hq), h1,
      show -(-a * z) = a * z by ring, neg_neg]
  have hf2 : ramanujanF (-z) (-(q / z)) =
      qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q := by
    rw [ramanujanF_eq_qPochhammerInf (by rw [h2]; exact hq), h2, neg_neg, neg_neg]
  have hf3 : ramanujanF (-a) (-(q / a)) =
      qPochhammerInf a q * qPochhammerInf (q / a) q * qPochhammerInf q q := by
    rw [ramanujanF_eq_qPochhammerInf (by rw [h3]; exact hq), h3, neg_neg, neg_neg]
  have hqq : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have ha_ne' : ∀ n : ℤ, 1 - a * q ^ n ≠ 0 := fun n ↦ sub_ne_zero.mpr (Ne.symm (ha_ne n))
  rw [QCalculus.tsum_bilateral_lambert hq0 hz_lo hz_hi ha0 ha_ne', hf1, hf2, hf3]
  have hnum : (qPochhammerInf (a * z) q * qPochhammerInf (q / (a * z)) q *
        qPochhammerInf q q) * qPochhammerInf q q ^ 3 =
      (qPochhammerInf (a * z) q * qPochhammerInf (q / (a * z)) q *
        qPochhammerInf q q ^ 2) * qPochhammerInf q q ^ 2 := by ring
  have hden : (qPochhammerInf z q * qPochhammerInf (q / z) q * qPochhammerInf q q) *
        (qPochhammerInf a q * qPochhammerInf (q / a) q * qPochhammerInf q q) =
      (qPochhammerInf z q * qPochhammerInf (q / z) q *
        qPochhammerInf a q * qPochhammerInf (q / a) q) * qPochhammerInf q q ^ 2 := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (pow_ne_zero 2 hqq)]
  ring

/-- Level-10 bilateral Lambert summation (`\eqref{1sum2_10}`), obtained by replacing `q` with
`q ^ 10` in `tsum_bilateral_lambert_eq_ramanujanF`. -/
theorem tsum_bilateral_lambert_pow_ten {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hz_lo : ‖q ^ 10‖ < ‖z‖) (hz_hi : ‖z‖ < 1)
    (ha_ne : ∀ n : ℤ, a * q ^ (10 * n) ≠ 1) :
    (∑' n : ℤ, z ^ n / (1 - a * q ^ (10 * n))) =
      ramanujanF (-a * z) (-(q ^ 10 / (a * z))) * qPochhammerInf (q ^ 10) (q ^ 10) ^ 3 /
        (ramanujanF (-z) (-(q ^ 10 / z)) * ramanujanF (-a) (-(q ^ 10 / a))) := by
  have hq10_ne : q ^ 10 ≠ 0 := pow_ne_zero 10 hq0
  have hq10 : ‖q ^ 10‖ < 1 := norm_pow_lt_one_lt hq (by decide : 10 ≠ 0)
  have hpow : ∀ n : ℤ, (q ^ 10) ^ n = q ^ (10 * n) := fun n ↦ by
    simpa only [Nat.cast_ofNat] using pow_zpow_eq (q := q) 10 n
  have ha_ne' : ∀ n : ℤ, a * (q ^ 10) ^ n ≠ 1 := fun n ↦ by rw [hpow n]; exact ha_ne n
  have h := tsum_bilateral_lambert_eq_ramanujanF hq10_ne hq10 ha0 hz_lo hz_hi ha_ne'
  simpa only [hpow] using h

/-- Level-10 Lambert series evaluation at `z = q ^ 5`, `a = -q`:
`∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 1)) =`
`  f(q^4, q^6) (q^{10}; q^{10})_∞³ / (φ(-q^5) f(q, q^9))`. -/
theorem tsum_qpow_five_div_one_add_qpow_ten_add_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 1))) =
      ramanujanF (q ^ 4) (q ^ 6) * qPochhammerInf (q ^ 10) (q ^ 10) ^ 3 /
        (phi (-(q ^ 5)) * ramanujanF q (q ^ 9)) := by
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hlo : ‖q ^ 10‖ < ‖q ^ 5‖ := norm_pow_lt_norm_pow hq0 hq (by decide : 5 < 10)
  have ha0 : -q ≠ 0 := neg_ne_zero.mpr hq0
  have ha_ne : ∀ n : ℤ, (-q) * q ^ (10 * n) ≠ 1 := fun n ↦ by
    have hmul : (-q) * q ^ (10 * n) = -(q ^ (10 * n + 1)) := by
      rw [neg_mul, add_comm, zpow_add₀ hq0, zpow_one]
    rw [hmul]
    exact neg_zpow_ne_one hq0 hq (by omega)
  have h := tsum_bilateral_lambert_pow_ten hq0 hq ha0 hlo hq5 ha_ne
  have hlhs : (∑' n : ℤ, (q ^ 5) ^ n / (1 - (-q) * q ^ (10 * n))) =
      ∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    have hz : (q ^ 5) ^ n = q ^ (5 * n) := by
      simpa only [Nat.cast_ofNat] using pow_zpow_eq (q := q) 5 n
    have hd : 1 - (-q) * q ^ (10 * n) = 1 + q ^ (10 * n + 1) := by
      rw [neg_mul, sub_neg_eq_add, add_comm (10 * n) 1, zpow_add₀ hq0, zpow_one]
    rw [hz, hd]
  rw [hlhs] at h
  have h1 : -(-q) * q ^ 5 = q ^ 6 := by ring
  have h2 : -(q ^ 10 / (-q * q ^ 5)) = q ^ 4 := by field_simp [hq0]
  have h3 : -(q ^ 10 / q ^ 5) = -(q ^ 5) := by field_simp [hq0]
  have h4 : -(q ^ 10 / -q) = q ^ 9 := by field_simp [hq0]
  rw [h, h1, h2, ramanujanF_comm (q ^ 6) (q ^ 4), h3, ← phi_def (-(q ^ 5)), neg_neg, h4]

/-- Level-10 Lambert series evaluation at `z = q ^ 5`, `a = -q ^ 3`:
`∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 3)) =`
`  f(q^2, q^8) (q^{10}; q^{10})_∞³ / (φ(-q^5) f(q^3, q^7))`. -/
theorem tsum_qpow_five_div_one_add_qpow_ten_add_three {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 3))) =
      ramanujanF (q ^ 2) (q ^ 8) * qPochhammerInf (q ^ 10) (q ^ 10) ^ 3 /
        (phi (-(q ^ 5)) * ramanujanF (q ^ 3) (q ^ 7)) := by
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hlo : ‖q ^ 10‖ < ‖q ^ 5‖ := norm_pow_lt_norm_pow hq0 hq (by decide : 5 < 10)
  have ha0 : -(q ^ 3) ≠ 0 := neg_ne_zero.mpr hq3_ne
  have ha_ne : ∀ n : ℤ, (-(q ^ 3)) * q ^ (10 * n) ≠ 1 := fun n ↦ by
    have hmul : (-(q ^ 3)) * q ^ (10 * n) = -(q ^ (10 * n + 3)) := by
      rw [neg_mul, add_comm, zpow_add₀ hq0, ← zpow_natCast q 3]; norm_num
    rw [hmul]
    exact neg_zpow_ne_one hq0 hq (by omega)
  have h := tsum_bilateral_lambert_pow_ten hq0 hq ha0 hlo hq5 ha_ne
  have hlhs : (∑' n : ℤ, (q ^ 5) ^ n / (1 - (-(q ^ 3)) * q ^ (10 * n))) =
      ∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 3)) := by
    refine tsum_congr fun n ↦ ?_
    have hz : (q ^ 5) ^ n = q ^ (5 * n) := by
      simpa only [Nat.cast_ofNat] using pow_zpow_eq (q := q) 5 n
    have hd : 1 - (-(q ^ 3)) * q ^ (10 * n) = 1 + q ^ (10 * n + 3) := by
      rw [neg_mul, sub_neg_eq_add, add_comm (10 * n) 3, zpow_add₀ hq0, ← zpow_natCast q 3]
      norm_num
    rw [hz, hd]
  rw [hlhs] at h
  have h1 : -(-(q ^ 3)) * q ^ 5 = q ^ 8 := by ring
  have h2 : -(q ^ 10 / (-(q ^ 3) * q ^ 5)) = q ^ 2 := by field_simp [hq0]
  have h3 : -(q ^ 10 / q ^ 5) = -(q ^ 5) := by field_simp [hq0]
  have h4 : -(q ^ 10 / -(q ^ 3)) = q ^ 7 := by field_simp [hq0]
  rw [h, h1, h2, ramanujanF_comm (q ^ 8) (q ^ 2), h3, ← phi_def (-(q ^ 5)), neg_neg, h4]

/-! ### Berndt's Lambert series expansions for `ψ(q²)²` and `φ(q)²` -/

private lemma summable_lambert_psi_int {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ q ^ n / (1 + q ^ (2 * n + 1)) := by
  have hq2 := norm_pow_lt_one_lt hq two_ne_zero
  have hlo : ‖q ^ 2‖ < ‖q‖ := by simpa using norm_pow_lt_norm_pow hq0 hq (by decide : 1 < 2)
  have hp : ∀ n : ℤ, q * (q ^ 2) ^ n = q ^ (2 * n + 1) := fun n ↦ by
    simpa only [pow_one, Nat.cast_ofNat, Nat.cast_one] using q_mul_pow_zpow_eq hq0 1 2 n
  have ha_ne : ∀ n : ℤ, 1 - (-q) * (q ^ 2) ^ n ≠ 0 := fun n ↦
    sub_ne_zero.mpr (Ne.symm (by rw [neg_mul, hp n]; exact neg_zpow_ne_one hq0 hq (by omega)))
  refine (QCalculus.summable_bilateral_lambert (pow_ne_zero 2 hq0)
    hlo hq (neg_ne_zero.mpr hq0) ha_ne).congr fun n ↦ ?_
  rw [neg_mul, sub_neg_eq_add, hp n]

private lemma summable_lambert_phi_int {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ q ^ n / (1 + q ^ (2 * n)) := by
  have hlo : ‖q ^ 2‖ < ‖q‖ := by simpa using norm_pow_lt_norm_pow hq0 hq (by decide : 1 < 2)
  have hp : ∀ n : ℤ, (q ^ 2) ^ n = q ^ (2 * n) := fun n ↦ by
    simpa only [Nat.cast_ofNat] using pow_zpow_eq (q := q) 2 n
  have ha_ne : ∀ n : ℤ, 1 - (-1 : ℂ) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
    refine sub_ne_zero.mpr (Ne.symm ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · rw [neg_one_mul, hp n]
      exact neg_zpow_ne_one hq0 hq (by omega)
  refine (QCalculus.summable_bilateral_lambert (pow_ne_zero 2 hq0)
    hlo hq (by norm_num) ha_ne).congr fun n ↦ ?_
  rw [neg_one_mul, sub_neg_eq_add, hp n]

private lemma lambert_psi_sym {q : ℂ} (hq0 : q ≠ 0) (n : ℤ) :
    q ^ (-n - 1) / (1 + q ^ (2 * (-n - 1) + 1)) = q ^ n / (1 + q ^ (2 * n + 1)) := by
  have hne : q ^ (2 * n + 1) ≠ 0 := zpow_ne_zero _ hq0
  have hnum : q ^ (-n - 1) * q ^ (2 * n + 1) = q ^ n := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  have hden : (1 + q ^ (2 * (-n - 1) + 1)) * q ^ (2 * n + 1) = 1 + q ^ (2 * n + 1) := by
    rw [add_mul, one_mul, ← zpow_add₀ hq0,
      show 2 * (-n - 1) + 1 + (2 * n + 1) = (0 : ℤ) by ring, zpow_zero, add_comm]
  rw [← mul_div_mul_right _ _ hne, hnum, hden]

private lemma lambert_phi_even {q : ℂ} (hq0 : q ≠ 0) (n : ℤ) :
    q ^ (-n) / (1 + q ^ (2 * (-n))) = q ^ n / (1 + q ^ (2 * n)) := by
  have hne : q ^ (2 * n) ≠ 0 := zpow_ne_zero _ hq0
  have hnum : q ^ (-n) * q ^ (2 * n) = q ^ n := by
    rw [← zpow_add₀ hq0]; congr 1; ring
  have hden : (1 + q ^ (2 * (-n))) * q ^ (2 * n) = 1 + q ^ (2 * n) := by
    rw [add_mul, one_mul, ← zpow_add₀ hq0, show 2 * (-n) + 2 * n = (0 : ℤ) by ring,
      zpow_zero, add_comm]
  rw [← mul_div_mul_right _ _ hne, hnum, hden]

/-- Berndt's Lambert series expansion for `ψ(q²)²`:
for `‖q‖ < 1`, `ψ(q²)² = ∑' k : ℕ, q ^ k / (1 + q ^ (2 * k + 1))`. -/
theorem psi_sq_two_eq_tsum_lambert {q : ℂ} (hq : ‖q‖ < 1) :
    psi (q ^ 2) ^ 2 = ∑' k : ℕ, q ^ k / (1 + q ^ (2 * k + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_pow two_ne_zero, psi_zero, one_pow, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  · have hq2 := norm_pow_lt_one_lt hq two_ne_zero
    have hq4 := norm_pow_lt_one_lt hq (by decide : 4 ≠ 0)
    have hlo : ‖q ^ 2‖ < ‖q‖ := by simpa using norm_pow_lt_norm_pow hq0 hq (by decide : 1 < 2)
    have hp : ∀ n : ℤ, q * (q ^ 2) ^ n = q ^ (2 * n + 1) := fun n ↦ by
      simpa only [pow_one, Nat.cast_ofNat, Nat.cast_one] using q_mul_pow_zpow_eq hq0 1 2 n
    have ha_ne : ∀ n : ℤ, 1 - (-q) * (q ^ 2) ^ n ≠ 0 := fun n ↦
      sub_ne_zero.mpr (Ne.symm (by rw [neg_mul, hp n]; exact neg_zpow_ne_one hq0 hq (by omega)))
    have hlam := QCalculus.tsum_bilateral_lambert (pow_ne_zero 2 hq0)
      hlo hq (neg_ne_zero.mpr hq0) ha_ne
    have hlhs : (∑' n : ℤ, q ^ n / (1 - (-q) * (q ^ 2) ^ n)) =
        2 * ∑' k : ℕ, q ^ k / (1 + q ^ (2 * k + 1)) := by
      have hcongr : (∑' n : ℤ, q ^ n / (1 - (-q) * (q ^ 2) ^ n)) =
          ∑' n : ℤ, q ^ n / (1 + q ^ (2 * n + 1)) := by
        refine tsum_congr fun n ↦ ?_
        rw [neg_mul, sub_neg_eq_add, hp n]
      rw [hcongr, tsum_int_of_neg_sub_one (summable_lambert_psi_int hq0 hq) (lambert_psi_sym hq0)]
      refine congrArg (2 * ·) (tsum_congr fun k ↦ ?_)
      norm_cast
    have hrhs :
        qPochhammerInf (-q * q) (q ^ 2) * qPochhammerInf (q ^ 2 / (-q * q)) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
            (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (q ^ 2 / (-q)) (q ^ 2) *
              qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2 / q) (q ^ 2)) =
          2 * psi (q ^ 2) ^ 2 := by
      rw [show -q * q = -(q ^ 2) by ring,
        show q ^ 2 / -(q ^ 2) = -1 by field_simp [hq0],
        show q ^ 2 / q = q by field_simp [hq0],
        show q ^ 2 / (-q) = -q by field_simp [hq0],
        qPochhammerInf_neg_one hq2, psi_eq_qPochhammerInf hq2,
        show (q ^ 2) ^ 2 = q ^ 4 by ring]
      have hsq : qPochhammerInf (q ^ 4) (q ^ 4) =
          qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) := by
        have h := QSeries.qPochhammerInf_sq_eq_mul_neg hq2
        rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
      have heul2 : qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 4) = 1 := by
        have h := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq2
        rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
      have hprod := qPochhammerInf_odd_mul_neg_odd_mul_neg_even hq
      have hne_odd : qPochhammerInf q (q ^ 2) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
      have hne_nodd : qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [norm_neg] using hq)
      have hne_q24 : qPochhammerInf (q ^ 2) (q ^ 4) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq2
      rw [hsq, div_pow]
      field_simp [hne_odd, hne_nodd, hne_q24]
      calc qPochhammerInf (-(q ^ 2)) (q ^ 2) ^ 2 *
            qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 4) ^ 2
          = qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
              (qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 4)) ^ 2 := by ring
        _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
              (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
                qPochhammerInf (-(q ^ 2)) (q ^ 2)) ^ 2 := by
            rw [heul2, hprod]
        _ = _ := by ring
    exact mul_left_cancel₀ two_ne_zero (hlhs.symm.trans (hlam.trans hrhs)).symm

/-- Berndt's Lambert series expansion for `φ(q)²`:
for `‖q‖ < 1`, `φ(q)² = 1 + 4 * ∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))`. -/
theorem phi_sq_eq_one_add_four_tsum_lambert {q : ℂ} (hq : ‖q‖ < 1) :
    phi q ^ 2 = 1 + 4 * ∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [phi_zero, one_pow]
    simp [zero_pow (Nat.succ_ne_zero _)]
  · have hq2 := norm_pow_lt_one_lt hq two_ne_zero
    have hlo : ‖q ^ 2‖ < ‖q‖ := by simpa using norm_pow_lt_norm_pow hq0 hq (by decide : 1 < 2)
    have hq2_zpow : ∀ n : ℤ, (q ^ 2) ^ n = q ^ (2 * n) := fun n ↦ by
      simpa only [Nat.cast_ofNat] using pow_zpow_eq (q := q) 2 n
    have ha_ne : ∀ n : ℤ, 1 - (-1 : ℂ) * (q ^ 2) ^ n ≠ 0 := fun n ↦ by
      refine sub_ne_zero.mpr (Ne.symm ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · rw [neg_one_mul, hq2_zpow n]
        exact neg_zpow_ne_one hq0 hq (by omega)
    have hlam := QCalculus.tsum_bilateral_lambert (pow_ne_zero 2 hq0)
      hlo hq (by norm_num) ha_ne
    have hlhs : (∑' n : ℤ, q ^ n / (1 - (-1 : ℂ) * (q ^ 2) ^ n)) =
        (1 + 4 * ∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))) / 2 := by
      have hcongr : (∑' n : ℤ, q ^ n / (1 - (-1 : ℂ) * (q ^ 2) ^ n)) =
          ∑' n : ℤ, q ^ n / (1 + q ^ (2 * n)) := by
        refine tsum_congr fun n ↦ ?_
        rw [neg_one_mul, sub_neg_eq_add, hq2_zpow n]
      rw [hcongr, tsum_int_of_even (summable_lambert_phi_int hq0 hq) (lambert_phi_even hq0)]
      have h0 : q ^ (0 : ℤ) / (1 + q ^ (2 * (0 : ℤ))) = 1 / 2 := by norm_num
      have htail : (∑' k : ℕ, q ^ ((k : ℤ) + 1) / (1 + q ^ (2 * ((k : ℤ) + 1)))) =
          ∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) := by
        refine tsum_congr fun k ↦ ?_
        have h1 : q ^ ((k : ℤ) + 1) = q ^ (k + 1) := by norm_cast
        have h2 : q ^ (2 * ((k : ℤ) + 1)) = q ^ (2 * (k + 1)) := by
          rw [show 2 * ((k : ℤ) + 1) = ((2 * (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        rw [h1, h2]
      rw [h0, htail]
      ring
    have hrhs :
        qPochhammerInf (-1 * q) (q ^ 2) * qPochhammerInf (q ^ 2 / (-1 * q)) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
            (qPochhammerInf (-1) (q ^ 2) * qPochhammerInf (q ^ 2 / (-1)) (q ^ 2) *
              qPochhammerInf q (q ^ 2) * qPochhammerInf (q ^ 2 / q) (q ^ 2)) =
          phi q ^ 2 / 2 := by
      rw [neg_one_mul, show q ^ 2 / (-q) = -q by field_simp [hq0],
        show q ^ 2 / q = q by field_simp [hq0],
        show q ^ 2 / (-1 : ℂ) = -(q ^ 2) by ring,
        qPochhammerInf_neg_one hq2, phi_eq_tsum,
        QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq]
      have hprod := qPochhammerInf_odd_mul_neg_odd_mul_neg_even hq
      have hne_odd : qPochhammerInf q (q ^ 2) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
      have hne_neven : qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
        qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [norm_neg] using hq2)
      rw [div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hne_neven) hne_neven)
          hne_odd) hne_odd)
        two_ne_zero]
      calc qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * 2
          = 2 * qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * 1 ^ 2 := by
            ring
        _ = 2 * qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
              (qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
                qPochhammerInf (-(q ^ 2)) (q ^ 2)) ^ 2 := by rw [hprod]
        _ = (qPochhammerInf (-q) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 *
              (2 * qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (-(q ^ 2)) (q ^ 2) *
                qPochhammerInf q (q ^ 2) * qPochhammerInf q (q ^ 2)) := by
            ring
    have heq := hlhs.symm.trans (hlam.trans hrhs)
    linear_combination -2 * heq

/-! ### Lemma 3.1: difference of `Ω₁` and `Ω₂` -/

/-- Second identity of `\eqref{3.2a}` (`L239`): for `0 < ‖q‖ < 1`,
`ψ(q²)² - q² ψ(q^{10})² = ∑' n : ℤ, q^{5n}/(1+q^{10n+1}) + q ∑' n : ℤ, q^{5n}/(1+q^{10n+3})`. -/
theorem psi_sq_two_sub_qpow_two_mul_psi_sq_ten {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    psi (q ^ 2) ^ 2 - q ^ 2 * psi (q ^ 10) ^ 2 =
      (∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 1))) +
        q * (∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 3))) := by
  have hq5_ne : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have h1 : 2 * psi (q ^ 2) ^ 2 = ∑' n : ℤ, q ^ n / (1 + q ^ (2 * n + 1)) := by
    rw [psi_sq_two_eq_tsum_lambert hq,
      tsum_int_of_neg_sub_one (summable_lambert_psi_int hq0 hq) (lambert_psi_sym hq0)]
    refine congrArg (2 * ·) (tsum_congr fun k ↦ ?_)
    norm_cast
  have h2 : 2 * psi (q ^ 10) ^ 2 = ∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 5)) := by
    have hcongr : (∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 5))) =
        ∑' n : ℤ, (q ^ 5) ^ n / (1 + (q ^ 5) ^ (2 * n + 1)) := by
      refine tsum_congr fun n ↦ ?_
      have hp1 : (q ^ 5) ^ n = q ^ (5 * n) := by
        simpa only [Nat.cast_ofNat] using pow_zpow_eq (q := q) 5 n
      have hp2 : (q ^ 5) ^ (2 * n + 1) = q ^ (10 * n + 5) := by
        rw [pow_zpow_eq (q := q) 5 (2 * n + 1)]
        congr 1; push_cast; ring
      rw [hp1, hp2]
    have hpsi10 := psi_sq_two_eq_tsum_lambert hq5
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hpsi10
    rw [hcongr, tsum_int_of_neg_sub_one (summable_lambert_psi_int hq5_ne hq5)
      (lambert_psi_sym hq5_ne), hpsi10]
    refine congrArg (2 * ·) (tsum_congr fun k ↦ ?_)
    norm_cast
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum (summable_lambert_psi_int hq0 hq) 5
  rw [Fin.sum_univ_eq_sum_range (f := fun r : ℕ ↦
      ∑' n : ℤ, q ^ (n * (5 : ℕ) + (r : ℕ)) / (1 + q ^ (2 * (n * (5 : ℕ) + (r : ℕ)) + 1))),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  norm_num at hsplit
  have hsym4 : (∑' n : ℤ, q ^ (n * 5 + 4) / (1 + q ^ (2 * (n * 5 + 4) + 1))) =
      ∑' n : ℤ, q ^ (n * 5) / (1 + q ^ (2 * (n * 5) + 1)) := by
    have h := tsum_lambert_psi_shift hq0 (r := 0) (by decide)
    norm_num at h
    exact h
  have hsym3 : (∑' n : ℤ, q ^ (n * 5 + 3) / (1 + q ^ (2 * (n * 5 + 3) + 1))) =
      ∑' n : ℤ, q ^ (n * 5 + 1) / (1 + q ^ (2 * (n * 5 + 1) + 1)) := by
    have h := tsum_lambert_psi_shift hq0 (r := 1) (by decide)
    norm_num at h
    exact h
  have hr0 : (∑' n : ℤ, q ^ (n * 5) / (1 + q ^ (2 * (n * 5) + 1))) =
      ∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    ring_nf
  have hr1 : (∑' n : ℤ, q ^ (n * 5 + 1) / (1 + q ^ (2 * (n * 5 + 1) + 1))) =
      q * ∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 3)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show n * 5 + 1 = 5 * n + 1 by ring, zpow_add₀ hq0, zpow_one,
      show 2 * (5 * n + 1) + 1 = 10 * n + 3 by ring]
    ring
  have hr2 : (∑' n : ℤ, q ^ (n * 5 + 2) / (1 + q ^ (2 * (n * 5 + 2) + 1))) =
      q ^ 2 * ∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 5)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show n * 5 + 2 = 5 * n + 2 by ring, zpow_add₀ hq0, zpow_two,
      show 2 * (5 * n + 2) + 1 = 10 * n + 5 by ring]
    ring
  rw [hsym4, hsym3, hr0, hr1, hr2] at hsplit
  have hcomb : 2 * (psi (q ^ 2) ^ 2 - q ^ 2 * psi (q ^ 10) ^ 2) =
      2 * ((∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 1))) +
        q * (∑' n : ℤ, q ^ (5 * n) / (1 + q ^ (10 * n + 3)))) := by
    calc 2 * (psi (q ^ 2) ^ 2 - q ^ 2 * psi (q ^ 10) ^ 2)
        = (2 * psi (q ^ 2) ^ 2) - q ^ 2 * (2 * psi (q ^ 10) ^ 2) := by ring
      _ = _ := by rw [h1, h2, hsplit]; ring
  exact mul_left_cancel₀ two_ne_zero hcomb

/-- **Lemma 3.1**: for `‖q‖ < 1`,
`Ω₁(q) - Ω₂(q) = (ψ(q²)² - q² ψ(q^{10})²) / ψ(-q⁵)²`. -/
theorem omega1_sub_omega2 {q : ℂ} (hq : ‖q‖ < 1) :
    omega1 q - omega2 q = (psi (q ^ 2) ^ 2 - q ^ 2 * psi (q ^ 10) ^ 2) / psi (-(q ^ 5)) ^ 2 := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [omega1_zero, omega2_zero, zero_pow two_ne_zero, zero_pow (by decide : 10 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), neg_zero, psi_zero]
    norm_num
  · have hneg_ne : -q ≠ 0 := neg_ne_zero.mpr hq0
    have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
    have hdiff := psi_sq_two_sub_qpow_two_mul_psi_sq_ten hneg_ne hneg
    rw [tsum_qpow_five_div_one_add_qpow_ten_add_one hneg_ne hneg,
      tsum_qpow_five_div_one_add_qpow_ten_add_three hneg_ne hneg] at hdiff
    have hp2 : (-q) ^ 2 = q ^ 2 := by ring
    have hp3 : (-q) ^ 3 = -(q ^ 3) := by ring
    have hp4 : (-q) ^ 4 = q ^ 4 := by ring
    have hp5 : (-q) ^ 5 = -(q ^ 5) := by ring
    have hp6 : (-q) ^ 6 = q ^ 6 := by ring
    have hp7 : (-q) ^ 7 = -(q ^ 7) := by ring
    have hp8 : (-q) ^ 8 = q ^ 8 := by ring
    have hp9 : (-q) ^ 9 = -(q ^ 9) := by ring
    have hp10 : (-q) ^ 10 = q ^ 10 := by ring
    rw [hp2, hp10, hp4, hp6, hp5, neg_neg, hp9, hp8, hp3, hp7] at hdiff
    have hcube := qPochhammerInf_cube_div_phi hq5
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hcube
    have hphi5 : phi (q ^ 5) ≠ 0 := phi_ne_zero hq5
    have hpsi5 : psi (-(q ^ 5)) ≠ 0 := psi_neg_ne_zero hq5
    have hq5_eq : qPochhammerInf (q ^ 10) (q ^ 10) ^ 3 =
        psi (-(q ^ 5)) ^ 2 * phi (q ^ 5) := by
      rw [← hcube, div_mul_cancel₀ _ hphi5]
    rw [hdiff, hq5_eq, omega1_def, omega2_def]
    have hden1 : ramanujanF (-q) (-(q ^ 9)) ≠ 0 := by
      simpa using ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num)
        (by decide : 0 < 1) (by decide : 0 < 9)
    have hden2 : ramanujanF (-(q ^ 3)) (-(q ^ 7)) ≠ 0 := by
      simpa using ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num)
        (by decide : 0 < 3) (by decide : 0 < 7)
    field_simp [hphi5, hpsi5, hden1, hden2]
    ring

/-! ### Bhat et al. odd-`k` identity and `1 / Ω₁ - 1 / Ω₂` -/

private lemma phi_sq_sub_phi_pow_sq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    phi q ^ 2 - phi (q ^ k) ^ 2 =
      2 * ((∑' n : ℤ, q ^ n / (1 + q ^ (2 * n))) -
        ∑' n : ℤ, q ^ (k * n) / (1 + q ^ (2 * (k * n)))) := by
  have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hqk : ‖q ^ k‖ < 1 := norm_pow_lt_one_lt hq hk.ne'
  have h1 := phi_sq_eq_one_add_four_tsum_lambert hq
  have h2 := phi_sq_eq_one_add_four_tsum_lambert hqk
  have he1 : (∑' n : ℤ, q ^ n / (1 + q ^ (2 * n))) =
      1 / 2 + 2 * ∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) := by
    rw [tsum_int_of_even (summable_lambert_phi_int hq0 hq) (lambert_phi_even hq0)]
    have h0 : q ^ (0 : ℤ) / (1 + q ^ (2 * (0 : ℤ))) = 1 / 2 := by norm_num
    have htail : (∑' n : ℕ, q ^ ((n : ℤ) + 1) / (1 + q ^ (2 * ((n : ℤ) + 1)))) =
        ∑' n : ℕ, q ^ (n + 1) / (1 + q ^ (2 * (n + 1))) := by
      refine tsum_congr fun n ↦ ?_
      have ha : q ^ ((n : ℤ) + 1) = q ^ (n + 1) := by norm_cast
      have hb : q ^ (2 * ((n : ℤ) + 1)) = q ^ (2 * (n + 1)) := by
        rw [show 2 * ((n : ℤ) + 1) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [ha, hb]
    rw [h0, htail]
  have he2 : (∑' n : ℤ, q ^ (k * n) / (1 + q ^ (2 * (k * n)))) =
      1 / 2 + 2 * ∑' n : ℕ, (q ^ k) ^ (n + 1) / (1 + (q ^ k) ^ (2 * (n + 1))) := by
    have hcongr : (∑' n : ℤ, q ^ (k * n) / (1 + q ^ (2 * (k * n)))) =
        ∑' n : ℤ, (q ^ k) ^ n / (1 + (q ^ k) ^ (2 * n)) := by
      refine tsum_congr fun n ↦ ?_
      have ha : (q ^ k) ^ n = q ^ ((k : ℤ) * n) := pow_zpow_eq k n
      have hb : (q ^ k) ^ (2 * n) = q ^ (2 * ((k : ℤ) * n)) := by
        rw [pow_zpow_eq k (2 * n)]; congr 1; ring
      rw [ha, hb]
    rw [hcongr, tsum_int_of_even (summable_lambert_phi_int hqk_ne hqk) (lambert_phi_even hqk_ne)]
    have h0 : (q ^ k) ^ (0 : ℤ) / (1 + (q ^ k) ^ (2 * (0 : ℤ))) = 1 / 2 := by norm_num
    have htail : (∑' n : ℕ, (q ^ k) ^ ((n : ℤ) + 1) / (1 + (q ^ k) ^ (2 * ((n : ℤ) + 1)))) =
        ∑' n : ℕ, (q ^ k) ^ (n + 1) / (1 + (q ^ k) ^ (2 * (n + 1))) := by
      refine tsum_congr fun n ↦ ?_
      have ha : (q ^ k) ^ ((n : ℤ) + 1) = (q ^ k) ^ (n + 1) := by norm_cast
      have hb : (q ^ k) ^ (2 * ((n : ℤ) + 1)) = (q ^ k) ^ (2 * (n + 1)) := by
        rw [show 2 * ((n : ℤ) + 1) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [ha, hb]
    rw [h0, htail]
  linear_combination h1 - h2 - 2 * he1 + 2 * he2

private lemma tsum_lambert_odd_class {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (∑' n : ℤ, q ^ (n * ((2 * m + 1 : ℕ) : ℤ) + (j : ℤ)) /
        (1 + q ^ (2 * (n * ((2 * m + 1 : ℕ) : ℤ) + (j : ℤ))))) =
      q ^ j * ramanujanF (q ^ (2 * m + 1 - 2 * j)) (q ^ (2 * m + 1 + 2 * j)) *
        qPochhammerInf (q ^ (2 * (2 * m + 1))) (q ^ (2 * (2 * m + 1))) ^ 3 /
        (phi (-(q ^ (2 * m + 1))) *
          ramanujanF (q ^ (2 * j)) (q ^ (2 * (2 * m + 1) - 2 * j))) := by
  let k : ℕ := 2 * m + 1
  have hk_pos : 0 < k := by omega
  have h2k_ne : q ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hq0
  have h2k : ‖q ^ (2 * k)‖ < 1 := norm_pow_lt_one_lt hq (by omega)
  have hk : ‖q ^ k‖ < 1 := norm_pow_lt_one_lt hq hk_pos.ne'
  have hlo : ‖q ^ (2 * k)‖ < ‖q ^ k‖ := norm_pow_lt_norm_pow hq0 hq (by omega)
  have ha0 : -(q ^ (2 * j)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero (2 * j) hq0)
  have hq2k_zpow : ∀ n : ℤ, (q ^ (2 * k)) ^ n = q ^ ((2 * (k : ℤ)) * n) := fun n ↦ by
    rw [pow_zpow_eq (2 * k) n]
    norm_cast
  have ha_ne : ∀ n : ℤ, (-(q ^ (2 * j))) * (q ^ (2 * k)) ^ n ≠ 1 := fun n ↦ by
    rw [neg_mul, hq2k_zpow n, ← zpow_natCast q (2 * j), ← zpow_add₀ hq0]
    have hne0 : ((2 * j : ℕ) : ℤ) + 2 * (k : ℤ) * n ≠ 0 := by
      intro h
      have h1 : (2 * j : ℤ) + 2 * ((2 * (m : ℤ) + 1) * n) = 0 := by
        dsimp only [k] at h
        push_cast at h
        linear_combination h
      have hdiv : ((2 * m + 1 : ℤ) : ℤ) ∣ (j : ℤ) := by
        refine ⟨-n, ?_⟩
        linarith
      have hle : (2 * m + 1 : ℤ) ≤ (j : ℤ) := Int.le_of_dvd (by omega) hdiv
      omega
    exact neg_zpow_ne_one hq0 hq hne0
  have hlam := tsum_bilateral_lambert_eq_ramanujanF h2k_ne h2k ha0 hlo hk ha_ne
  have hlhs : (∑' n : ℤ, q ^ (n * (k : ℤ) + (j : ℤ)) /
        (1 + q ^ (2 * (n * (k : ℤ) + (j : ℤ))))) =
      q ^ j * ∑' n : ℤ, (q ^ k) ^ n / (1 - (-(q ^ (2 * j))) * (q ^ (2 * k)) ^ n) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hnum : q ^ (n * (k : ℤ) + (j : ℤ)) = q ^ j * (q ^ k) ^ n := by
      rw [add_comm, zpow_add₀ hq0, zpow_natCast, pow_zpow_eq k n, mul_comm n]
    have hden : 1 + q ^ (2 * (n * (k : ℤ) + (j : ℤ))) =
        1 - (-(q ^ (2 * j))) * (q ^ (2 * k)) ^ n := by
      rw [neg_mul, sub_neg_eq_add, hq2k_zpow n, ← zpow_natCast q (2 * j), ← zpow_add₀ hq0]
      congr 2
      push_cast; ring
    rw [hnum, hden, mul_div_assoc]
  rw [hlhs, hlam]
  have hp1 : -(-(q ^ (2 * j))) * q ^ k = q ^ (k + 2 * j) := by
    rw [neg_neg, ← pow_add, add_comm]
  have hp2 : -(q ^ (2 * k) / (-(q ^ (2 * j)) * q ^ k)) = q ^ (k - 2 * j) := by
    have hpow : q ^ (2 * k) = q ^ (k - 2 * j) * (q ^ (2 * j) * q ^ k) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [neg_mul, div_neg, neg_neg, hpow, mul_div_cancel_right₀ _
      (mul_ne_zero (pow_ne_zero (2 * j) hq0) (pow_ne_zero k hq0))]
  have hp3 : -(q ^ (2 * k) / q ^ k) = -(q ^ k) := by
    have hpow : q ^ (2 * k) = q ^ k * q ^ k := by rw [← pow_add]; congr 1; omega
    rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero k hq0)]
  have hp4 : -(q ^ (2 * k) / -(q ^ (2 * j))) = q ^ (2 * k - 2 * j) := by
    have hpow : q ^ (2 * k) = q ^ (2 * k - 2 * j) * q ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [div_neg, neg_neg, hpow, mul_div_cancel_right₀ _ (pow_ne_zero (2 * j) hq0)]
  rw [hp1, hp2, ramanujanF_comm (q ^ (k + 2 * j)) (q ^ (k - 2 * j)),
    hp3, ← phi_def (-(q ^ k)), neg_neg, hp4]
  dsimp only [k]
  ring

private lemma phi_sq_sub_phi_odd_pow_sq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    phi q ^ 2 - phi (q ^ (2 * m + 1)) ^ 2 =
      4 * ∑ j ∈ Finset.Icc 1 m,
        q ^ j * ramanujanF (q ^ (2 * m + 1 - 2 * j)) (q ^ (2 * m + 1 + 2 * j)) *
          qPochhammerInf (q ^ (2 * (2 * m + 1))) (q ^ (2 * (2 * m + 1))) ^ 3 /
          (phi (-(q ^ (2 * m + 1))) *
            ramanujanF (q ^ (2 * j)) (q ^ (2 * (2 * m + 1) - 2 * j))) := by
  let k : ℕ := 2 * m + 1
  have hk_pos : 0 < k := by omega
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum (summable_lambert_phi_int hq0 hq) k
  rw [sum_fin_odd_eq_zero_add_Icc
    (fun r ↦ ∑' n : ℤ, q ^ (n * (k : ℤ) + (r : ℤ)) / (1 + q ^ (2 * (n * (k : ℤ) + (r : ℤ)))))
    m] at hsplit
  have hr0 : (∑' n : ℤ, q ^ (n * (k : ℤ) + (0 : ℕ)) /
        (1 + q ^ (2 * (n * (k : ℤ) + (0 : ℕ))))) =
      ∑' n : ℤ, q ^ ((k : ℤ) * n) / (1 + q ^ (2 * ((k : ℤ) * n))) := by
    refine tsum_congr fun n ↦ ?_
    simp [mul_comm]
  have hsym : ∀ j ∈ Finset.Icc 1 m,
      (∑' n : ℤ, q ^ (n * (k : ℤ) + ((k - j : ℕ) : ℤ)) /
          (1 + q ^ (2 * (n * (k : ℤ) + ((k - j : ℕ) : ℤ))))) =
        ∑' n : ℤ, q ^ (n * (k : ℤ) + (j : ℤ)) /
          (1 + q ^ (2 * (n * (k : ℤ) + (j : ℤ)))) := fun j hj ↦ by
    have hj_le : j ≤ k := by have := (Finset.mem_Icc.mp hj).2; omega
    exact tsum_int_shift_sub_of_even (f := fun n ↦ q ^ n / (1 + q ^ (2 * n)))
      (lambert_phi_even hq0) hj_le
  have hdiff := phi_sq_sub_phi_pow_sq hq0 hq hk_pos
  rw [hsplit, hr0, add_sub_cancel_left] at hdiff
  have hsum_eq : (∑ j ∈ Finset.Icc 1 m,
      ((∑' n : ℤ, q ^ (n * (k : ℤ) + (j : ℤ)) / (1 + q ^ (2 * (n * (k : ℤ) + (j : ℤ))))) +
        (∑' n : ℤ, q ^ (n * (k : ℤ) + ((k - j : ℕ) : ℤ)) /
          (1 + q ^ (2 * (n * (k : ℤ) + ((k - j : ℕ) : ℤ))))))) =
      2 * ∑ j ∈ Finset.Icc 1 m,
        q ^ j * ramanujanF (q ^ (2 * m + 1 - 2 * j)) (q ^ (2 * m + 1 + 2 * j)) *
          qPochhammerInf (q ^ (2 * (2 * m + 1))) (q ^ (2 * (2 * m + 1))) ^ 3 /
          (phi (-(q ^ (2 * m + 1))) *
            ramanujanF (q ^ (2 * j)) (q ^ (2 * (2 * m + 1) - 2 * j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hsym j hj, ← two_mul, tsum_lambert_odd_class hq0 hq
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2]
  rw [hdiff, hsum_eq]
  ring

/-- **Bhat et al. odd-`k` identity** (with the required `(-1) ^ m` factor for `k = 2 * m + 1`):
for `0 < ‖q‖ < 1` and `m : ℕ`,
`∑_{j=1}^m ((-1)^{j-1} / q^{j-1}) f(-q^{2j-1}, -q^{2(2m+1)-2j+1}) /`
`  f(q^{(2m+1)-2j+1}, q^{(2m+1)+2j-1})`
`= (-1)^m (φ(-q)² - φ(-q^{2m+1})²) / (4 q^m ψ(-q^{2m+1})²)`. -/
theorem sum_bhat_odd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m,
      (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
        ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * (2 * m + 1) - 2 * j + 1))) /
        ramanujanF (q ^ ((2 * m + 1) - 2 * j + 1)) (q ^ ((2 * m + 1) + 2 * j - 1))) =
      (-1 : ℂ) ^ m * (phi (-q) ^ 2 - phi (-(q ^ (2 * m + 1))) ^ 2) /
        (4 * q ^ m * psi (-(q ^ (2 * m + 1))) ^ 2) := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hneg_ne : -q ≠ 0 := neg_ne_zero.mpr hq0
    have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
    have hk_ne : 2 * m + 1 ≠ 0 := by omega
    have hqk : ‖q ^ (2 * m + 1)‖ < 1 := norm_pow_lt_one_lt hq hk_ne
    have h := phi_sq_sub_phi_odd_pow_sq hneg_ne hneg m
    have hodd_pow : (-q) ^ (2 * m + 1) = -(q ^ (2 * m + 1)) := by
      rw [Odd.neg_pow ⟨m, rfl⟩]
    have heven_pow : (-q) ^ (2 * (2 * m + 1)) = q ^ (2 * (2 * m + 1)) := by
      rw [Even.neg_pow ⟨2 * m + 1, by ring⟩]
    rw [hodd_pow, neg_neg, heven_pow] at h
    have hcube := qPochhammerInf_cube_div_phi hqk
    rw [show (q ^ (2 * m + 1)) ^ 2 = q ^ (2 * (2 * m + 1)) by ring] at hcube
    have hphik : phi (q ^ (2 * m + 1)) ≠ 0 := phi_ne_zero hqk
    have hpsik : psi (-(q ^ (2 * m + 1))) ≠ 0 := psi_neg_ne_zero hqk
    have hqk_eq : qPochhammerInf (q ^ (2 * (2 * m + 1))) (q ^ (2 * (2 * m + 1))) ^ 3 =
        psi (-(q ^ (2 * m + 1))) ^ 2 * phi (q ^ (2 * m + 1)) := by
      rw [← hcube, div_mul_cancel₀ _ hphik]
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        (-q) ^ j * ramanujanF ((-q) ^ (2 * m + 1 - 2 * j)) ((-q) ^ (2 * m + 1 + 2 * j)) *
            qPochhammerInf (q ^ (2 * (2 * m + 1))) (q ^ (2 * (2 * m + 1))) ^ 3 /
            (phi (q ^ (2 * m + 1)) *
              ramanujanF ((-q) ^ (2 * j)) ((-q) ^ (2 * (2 * m + 1) - 2 * j))) =
          psi (-(q ^ (2 * m + 1))) ^ 2 *
            ((-1 : ℂ) ^ j * q ^ j *
              ramanujanF (-(q ^ (2 * m + 1 - 2 * j))) (-(q ^ (2 * m + 1 + 2 * j))) /
              ramanujanF (q ^ (2 * j)) (q ^ (2 * (2 * m + 1) - 2 * j))) := fun j hj ↦ by
      have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
      have ho1 : Odd (2 * m + 1 - 2 * j) := ⟨m - j, by omega⟩
      have ho2 : Odd (2 * m + 1 + 2 * j) := ⟨m + j, by ring⟩
      have he1 : Even (2 * j) := ⟨j, by ring⟩
      have he2 : Even (2 * (2 * m + 1) - 2 * j) := ⟨2 * m + 1 - j, by omega⟩
      rw [neg_pow, ho1.neg_pow, ho2.neg_pow, he1.neg_pow, he2.neg_pow, hqk_eq]
      have hden_ne : ramanujanF (q ^ (2 * j)) (q ^ (2 * (2 * m + 1) - 2 * j)) ≠ 0 := by
        have hj1 : 0 < 2 * j := by have := (Finset.mem_Icc.mp hj).1; omega
        have hj2 : 0 < 2 * (2 * m + 1) - 2 * j := by omega
        simpa using ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num) hj1 hj2
      field_simp [hphik, hden_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
    have href : (∑ j ∈ Finset.Icc 1 m,
          (-1 : ℂ) ^ j * q ^ j *
            ramanujanF (-(q ^ (2 * m + 1 - 2 * j))) (-(q ^ (2 * m + 1 + 2 * j))) /
            ramanujanF (q ^ (2 * j)) (q ^ (2 * (2 * m + 1) - 2 * j))) =
        (-1 : ℂ) ^ m * q ^ m *
          ∑ j ∈ Finset.Icc 1 m,
            (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
              ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * (2 * m + 1) - 2 * j + 1))) /
              ramanujanF (q ^ ((2 * m + 1) - 2 * j + 1)) (q ^ ((2 * m + 1) + 2 * j - 1)) := by
      rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
        ← Finset.sum_range_reflect (fun k ↦ (-1 : ℂ) ^ (k + 1) * q ^ (k + 1) *
          ramanujanF (-(q ^ (2 * m + 1 - 2 * (k + 1)))) (-(q ^ (2 * m + 1 + 2 * (k + 1)))) /
          ramanujanF (q ^ (2 * (k + 1))) (q ^ (2 * (2 * m + 1) - 2 * (k + 1)))) m,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have he1 : 2 * m + 1 - 2 * (m - 1 - k + 1) = 2 * (k + 1) - 1 := by omega
      have he2 : 2 * m + 1 + 2 * (m - 1 - k + 1) = 2 * (2 * m + 1) - 2 * (k + 1) + 1 := by omega
      have he3 : 2 * (m - 1 - k + 1) = (2 * m + 1) - 2 * (k + 1) + 1 := by omega
      have he4 : 2 * (2 * m + 1) - 2 * (m - 1 - k + 1) = (2 * m + 1) + 2 * (k + 1) - 1 := by omega
      have hqpow : q ^ (m - 1 - k + 1) = q ^ m / q ^ k := by
        have hm_eq : m = (m - 1 - k + 1) + k := by omega
        calc q ^ (m - 1 - k + 1)
            = q ^ (m - 1 - k + 1) * q ^ k / q ^ k := by
              rw [mul_div_cancel_right₀ _ (pow_ne_zero k hq0)]
          _ = q ^ m / q ^ k := by rw [← pow_add, ← hm_eq]
      have hsign : (-1 : ℂ) ^ (m - 1 - k + 1) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := by
        have hm_eq : m + k = (m - 1 - k + 1) + 2 * k := by omega
        calc (-1 : ℂ) ^ (m - 1 - k + 1)
            = (-1 : ℂ) ^ (m - 1 - k + 1) * ((-1 : ℂ) ^ 2) ^ k := by norm_num
          _ = (-1 : ℂ) ^ ((m - 1 - k + 1) + 2 * k) := by rw [← pow_mul, ← pow_add]
          _ = (-1 : ℂ) ^ (m + k) := by rw [hm_eq]
          _ = (-1 : ℂ) ^ m * (-1 : ℂ) ^ k := pow_add _ _ _
      rw [he1, he2, he4, he3, hqpow, hsign, Nat.add_sub_cancel]
      ring
    rw [href] at h
    have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
    have hden_ne : (4 : ℂ) * q ^ m * psi (-(q ^ (2 * m + 1))) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hqm) (pow_ne_zero 2 hpsik)
    have hsign_sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
    refine (eq_div_iff hden_ne).mpr ?_
    calc (∑ j ∈ Finset.Icc 1 m,
          (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
            ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * (2 * m + 1) - 2 * j + 1))) /
            ramanujanF (q ^ ((2 * m + 1) - 2 * j + 1)) (q ^ ((2 * m + 1) + 2 * j - 1))) *
          (4 * q ^ m * psi (-(q ^ (2 * m + 1))) ^ 2)
        = (-1 : ℂ) ^ m *
            (4 * (psi (-(q ^ (2 * m + 1))) ^ 2 *
              ((-1 : ℂ) ^ m * q ^ m *
                ∑ j ∈ Finset.Icc 1 m,
                  (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
                    ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * (2 * m + 1) - 2 * j + 1))) /
                    ramanujanF (q ^ ((2 * m + 1) - 2 * j + 1))
                      (q ^ ((2 * m + 1) + 2 * j - 1))))) := by
          linear_combination
            (4 * q ^ m * psi (-(q ^ (2 * m + 1))) ^ 2 *
              ∑ j ∈ Finset.Icc 1 m,
                (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
                  ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * (2 * m + 1) - 2 * j + 1))) /
                  ramanujanF (q ^ ((2 * m + 1) - 2 * j + 1)) (q ^ ((2 * m + 1) + 2 * j - 1))) *
              hsign_sq.symm
      _ = (-1 : ℂ) ^ m * (phi (-q) ^ 2 - phi (-(q ^ (2 * m + 1))) ^ 2) := by rw [← h]

/-- Odd-`k` form of Bhat et al.'s identity for any `(k : ℕ)` with `(hk : Odd k)`:
`∑_{j=1}^{(k-1)/2} ((-1)^{j-1} / q^{j-1}) f(-q^{2j-1}, -q^{2k-2j+1}) / f(q^{k-2j+1}, q^{k+2j-1})`
`= (-1)^{(k-1)/2} (φ(-q)² - φ(-q^k)²) / (4 q^{(k-1)/2} ψ(-q^k)²)`. -/
theorem sum_bhat_odd_of_odd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {k : ℕ} (hk : Odd k) :
    (∑ j ∈ Finset.Icc 1 ((k - 1) / 2),
      (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
        ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * k - 2 * j + 1))) /
        ramanujanF (q ^ (k - 2 * j + 1)) (q ^ (k + 2 * j - 1))) =
      (-1 : ℂ) ^ ((k - 1) / 2) * (phi (-q) ^ 2 - phi (-(q ^ k)) ^ 2) /
        (4 * q ^ ((k - 1) / 2) * psi (-(q ^ k)) ^ 2) := by
  obtain ⟨m, rfl⟩ := hk
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  simpa only [hm] using sum_bhat_odd hq0 hq m

/-- Specialization of Bhat et al.'s identity at `k = 5` (`m = 2`):
for `0 < ‖q‖ < 1`,
`1 / Ω₁(q) - 1 / Ω₂(q) = (φ(-q)² - φ(-q⁵)²) / (4 q² ψ(-q⁵)²)`. -/
theorem inv_omega1_sub_inv_omega2 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / omega1 q - 1 / omega2 q =
      (phi (-q) ^ 2 - phi (-(q ^ 5)) ^ 2) / (4 * q ^ 2 * psi (-(q ^ 5)) ^ 2) := by
  have h := sum_bhat_odd hq0 hq 2
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, pow_zero, pow_one, div_one,
    one_mul, neg_one_sq] at h
  rw [omega1_def, omega2_def, one_div_div, one_div_div]
  linear_combination h

/-! ### Repaired Harshitha et al. identity and Theorems 3.1, 3.2, and 3.3 -/

private lemma ramanujanF_neg_odd_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanF (-q) (-(q ^ 9)) * ramanujanF (-(q ^ 3)) (-(q ^ 7)) =
      fSub q 1 * fSub q 10 ^ 3 / (fSub q 2 * fSub q 5) := by
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hB := lemmaB_iii hneg
  rw [show (-q) ^ 9 = -(q ^ 9) by ring, show (-q) ^ 3 = -(q ^ 3) by ring,
    show (-q) ^ 7 = -(q ^ 7) by ring,
    fSub_def (-q) 5, fSub_def (-q) 20,
    show (-q) ^ 5 = -(q ^ 5) by ring, show (-q) ^ 20 = q ^ 20 by ring, neg_neg,
    ← fSub_def q 20, chi_neg_eq_fSub hq, fSub1_eq_fSub hq5,
    fSub_def (q ^ 5) 1, fSub_def (q ^ 5) 2, fSub_def (q ^ 5) 4, pow_one,
    show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 5) ^ 4 = q ^ 20 by ring,
    ← fSub_def q 5, ← fSub_def q 10, ← fSub_def q 20] at hB
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h5 := fSub_ne_zero hq (by decide : 5 ≠ 0)
  have h20 := fSub_ne_zero hq (by decide : 20 ≠ 0)
  rw [hB]
  field_simp [h2, h5, h20]

private lemma phi_sq_sub_phi_five_sq_eq_fSub {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    phi q ^ 2 - phi (q ^ 5) ^ 2 =
      4 * q * fSub q 2 ^ 2 * fSub q 5 * fSub q 20 / (fSub q 1 * fSub q 4) := by
  have hneg_ne : -q ≠ 0 := neg_ne_zero.mpr hq0
  have hneg : ‖-q‖ < 1 := by simpa [norm_neg] using hq
  have hq2 := norm_pow_lt_one_lt hq two_ne_zero
  have hq5 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hq10 := norm_pow_lt_one_lt hq (by decide : 10 ≠ 0)
  have h := inv_omega1_sub_inv_omega2 hneg_ne hneg
  rw [omega1_def, omega2_def, one_div_div, one_div_div,
    show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 6 = q ^ 6 by ring,
    show -(-q) = q by ring, show -((-q) ^ 9) = q ^ 9 by ring,
    show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 8 = q ^ 8 by ring,
    show -((-q) ^ 3) = q ^ 3 by ring, show -((-q) ^ 7) = q ^ 7 by ring,
    show -((-q) ^ 5) = q ^ 5 by ring] at h
  have hAi := lemmaA_i (by simpa [show q * q ^ 4 = q ^ 5 by ring] using hq5)
    (show q * q ^ 4 = q ^ 2 * q ^ 3 by ring)
  have hAii := lemmaA_ii (by simpa [show q * q ^ 4 = q ^ 5 by ring] using hq5)
    (show q * q ^ 4 = q ^ 2 * q ^ 3 by ring)
    (pow_ne_zero 2 hq0) (pow_ne_zero 3 hq0)
  have hsum : ramanujanF (q ^ 3) (q ^ 7) * ramanujanF (q ^ 4) (q ^ 6) +
      q * ramanujanF q (q ^ 9) * ramanujanF (q ^ 2) (q ^ 8) =
      ramanujanF q (q ^ 4) * ramanujanF (q ^ 2) (q ^ 3) := by
    have hAi' : ramanujanF q (q ^ 4) * ramanujanF (q ^ 2) (q ^ 3) +
        ramanujanF (-q) (-(q ^ 4)) * ramanujanF (-(q ^ 2)) (-(q ^ 3)) =
        2 * ramanujanF (q ^ 3) (q ^ 7) * ramanujanF (q ^ 4) (q ^ 6) := by
      simpa only [show q * q ^ 2 = q ^ 3 by ring, show q ^ 4 * q ^ 3 = q ^ 7 by ring,
        show q * q ^ 3 = q ^ 4 by ring, show q ^ 4 * q ^ 2 = q ^ 6 by ring] using hAi
    have hAii' : ramanujanF q (q ^ 4) * ramanujanF (q ^ 2) (q ^ 3) -
        ramanujanF (-q) (-(q ^ 4)) * ramanujanF (-(q ^ 2)) (-(q ^ 3)) =
        2 * q * ramanujanF (q ^ 2) (q ^ 8) * ramanujanF q (q ^ 9) := by
      have hdiv1 : q ^ 4 / q ^ 2 = q ^ 2 := by field_simp [hq0]
      have hdiv2 : q ^ 4 / q ^ 3 = q := by field_simp [hq0]
      simpa only [hdiv1, hdiv2,
        show q * (q ^ 2) ^ 2 * q ^ 3 = q ^ 8 by ring,
        show q * q ^ 2 * (q ^ 3) ^ 2 = q ^ 9 by ring] using hAii
    linear_combination -(hAi' + hAii') / 2
  have hB1 := lemmaB_i hq
  have hB2 := lemmaB_i hq2
  rw [show (q ^ 2) ^ 4 = q ^ 8 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    show (q ^ 2) ^ 3 = q ^ 6 by ring, show (q ^ 2) ^ 5 = q ^ 10 by ring,
    fSub_def (q ^ 2) 5, show (q ^ 2) ^ 5 = q ^ 10 by ring, ← fSub_def q 10] at hB2
  have hf28 : ramanujanF (q ^ 2) (q ^ 8) ≠ 0 := by
    simpa using ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num)
      (by decide : 0 < 2) (by decide : 0 < 8)
  have hf46 : ramanujanF (q ^ 4) (q ^ 6) ≠ 0 := by
    simpa using ramanujanF_pow_ne_zero hq 1 1 (by norm_num) (by norm_num)
      (by decide : 0 < 4) (by decide : 0 < 6)
  have hpsi5 : psi (q ^ 5) ≠ 0 := psi_ne_zero hq5
  have hchi1 : chi (-q) ≠ 0 := chi_neg_ne_zero hq
  have hchi2 : chi (-(q ^ 2)) ≠ 0 := chi_neg_ne_zero hq2
  have hdiff : phi q ^ 2 - phi (q ^ 5) ^ 2 =
      4 * q * psi (q ^ 5) ^ 2 *
        ((phi (-(q ^ 5)) * fSub q 5 / chi (-q)) /
          (phi (-(q ^ 10)) * fSub q 10 / chi (-(q ^ 2)))) := by
    have h1 : (phi q ^ 2 - phi (q ^ 5) ^ 2) / (4 * q ^ 2 * psi (q ^ 5) ^ 2) =
        (ramanujanF (q ^ 3) (q ^ 7) * ramanujanF (q ^ 4) (q ^ 6) +
          q * ramanujanF q (q ^ 9) * ramanujanF (q ^ 2) (q ^ 8)) /
          (q * (ramanujanF (q ^ 2) (q ^ 8) * ramanujanF (q ^ 4) (q ^ 6))) := by
      rw [← h]
      field_simp [hq0, hf28, hf46]
      ring
    rw [hsum, hB1, hB2] at h1
    have hphi10 : phi (-(q ^ 10)) ≠ 0 := phi_neg_ne_zero hq10
    have hf10 : fSub q 10 ≠ 0 := fSub_ne_zero hq (by decide : 10 ≠ 0)
    field_simp [hq0, hpsi5, hchi1, hchi2, hphi10, hf10] at h1 ⊢
    linear_combination h1
  rw [hdiff, psi_eq_fSub hq5, phi_neg_eq_fSub hq5, phi_neg_eq_fSub hq10,
    chi_neg_eq_fSub hq, chi_neg_eq_fSub hq2,
    fSub_def (q ^ 5) 1, fSub_def (q ^ 5) 2, pow_one, show (q ^ 5) ^ 2 = q ^ 10 by ring,
    ← fSub_def q 5, ← fSub_def q 10,
    fSub_def (q ^ 10) 1, fSub_def (q ^ 10) 2, pow_one, show (q ^ 10) ^ 2 = q ^ 20 by ring,
    ← fSub_def q 10, ← fSub_def q 20,
    fSub_def (q ^ 2) 1, fSub_def (q ^ 2) 2, pow_one, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    ← fSub_def q 2, ← fSub_def q 4]
  have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
  have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
  have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
  have h5 := fSub_ne_zero hq (by decide : 5 ≠ 0)
  have h10 := fSub_ne_zero hq (by decide : 10 ≠ 0)
  have h20 := fSub_ne_zero hq (by decide : 20 ≠ 0)
  field_simp [h1, h2, h4, h5, h10, h20]

/-- **Repaired Harshitha et al. identity** (sign `-` instead of `+` in the numerator):
for `‖q‖ < 1`,
`Γ₁(q) - Γ₂(q) = (φ(q)² - φ(q⁵)²) / (2 φ(-q^{10})²)`. -/
theorem gamma1_sub_gamma2 {q : ℂ} (hq : ‖q‖ < 1) :
    gamma1 q - gamma2 q = (phi q ^ 2 - phi (q ^ 5) ^ 2) / (2 * phi (-(q ^ 10)) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [gamma1_zero, gamma2_zero, zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 10 ≠ 0), neg_zero, phi_zero]
    norm_num
  · have hq2 := norm_pow_lt_one_lt hq two_ne_zero
    have hq10 := norm_pow_lt_one_lt hq (by decide : 10 ≠ 0)
    have hAii := lemmaA_ii (by simpa [show q * q ^ 9 = q ^ 10 by ring] using hq10)
      (show q * q ^ 9 = (-(q ^ 3)) * (-(q ^ 7)) by ring)
      (neg_ne_zero.mpr (pow_ne_zero 3 hq0)) (neg_ne_zero.mpr (pow_ne_zero 7 hq0))
    have hnum : ramanujanF q (q ^ 9) * ramanujanF (-(q ^ 3)) (-(q ^ 7)) -
        ramanujanF (-q) (-(q ^ 9)) * ramanujanF (q ^ 3) (q ^ 7) =
        2 * q * ramanujanF (-(q ^ 6)) (-(q ^ 14)) * ramanujanF (-(q ^ 2)) (-(q ^ 18)) := by
      have hdiv1 : q ^ 9 / -(q ^ 3) = -(q ^ 6) := by field_simp [hq0]
      have hdiv2 : q ^ 9 / -(q ^ 7) = -(q ^ 2) := by field_simp [hq0]
      simpa only [neg_neg, hdiv1, hdiv2,
        show q * (-(q ^ 3)) ^ 2 * (-(q ^ 7)) = -(q ^ 14) by ring,
        show q * (-(q ^ 3)) * (-(q ^ 7)) ^ 2 = -(q ^ 18) by ring] using hAii
    have hprod1 := ramanujanF_neg_odd_prod hq
    have hprod2 := ramanujanF_neg_odd_prod hq2
    rw [show (q ^ 2) ^ 9 = q ^ 18 by ring,
      show (q ^ 2) ^ 3 = q ^ 6 by ring, show (q ^ 2) ^ 7 = q ^ 14 by ring,
      fSub_def (q ^ 2) 1, fSub_def (q ^ 2) 10, fSub_def (q ^ 2) 2, fSub_def (q ^ 2) 5, pow_one,
      show (q ^ 2) ^ 10 = q ^ 20 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (q ^ 2) ^ 5 = q ^ 10 by ring,
      ← fSub_def q 2, ← fSub_def q 20, ← fSub_def q 4, ← fSub_def q 10] at hprod2
    have hden1 : ramanujanF (-q) (-(q ^ 9)) ≠ 0 := by
      simpa using ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num)
        (by decide : 0 < 1) (by decide : 0 < 9)
    have hden2 : ramanujanF (-(q ^ 3)) (-(q ^ 7)) ≠ 0 := by
      simpa using ramanujanF_pow_ne_zero hq (-1) (-1) (by norm_num) (by norm_num)
        (by decide : 0 < 3) (by decide : 0 < 7)
    have hlhs : gamma1 q - gamma2 q =
        (2 * q * (fSub q 2 * fSub q 20 ^ 3 / (fSub q 4 * fSub q 10))) /
          (fSub q 1 * fSub q 10 ^ 3 / (fSub q 2 * fSub q 5)) := by
      rw [gamma1_def, gamma2_def, div_sub_div _ _ hden1 hden2, hnum,
        mul_assoc (2 * q), mul_comm (ramanujanF (-(q ^ 6)) (-(q ^ 14))), hprod2, hprod1]
    rw [hlhs, phi_sq_sub_phi_five_sq_eq_fSub hq0 hq, phi_neg_eq_fSub hq10,
      fSub_def (q ^ 10) 1, fSub_def (q ^ 10) 2, pow_one, show (q ^ 10) ^ 2 = q ^ 20 by ring,
      ← fSub_def q 10, ← fSub_def q 20]
    have h1 := fSub_ne_zero hq (by decide : 1 ≠ 0)
    have h2 := fSub_ne_zero hq (by decide : 2 ≠ 0)
    have h4 := fSub_ne_zero hq (by decide : 4 ≠ 0)
    have h5 := fSub_ne_zero hq (by decide : 5 ≠ 0)
    have h10 := fSub_ne_zero hq (by decide : 10 ≠ 0)
    have h20 := fSub_ne_zero hq (by decide : 20 ≠ 0)
    field_simp [h1, h2, h4, h5, h10, h20]
    ring

/-- **Theorem 3.1**: for `‖q‖ < 1`,
`Γ₁(q)² + Γ₂(q)² = φ(q)⁴ / (4 φ(-q^{10})⁴) + φ(q⁵)⁴ / (4 φ(-q^{10})⁴)`
`  - φ(q)² φ(q⁵)² / (2 φ(-q^{10})⁴) + 2 ψ(q) ψ(-q⁵) / (ψ(-q) ψ(q⁵))`. -/
theorem gamma1_sq_add_gamma2_sq {q : ℂ} (hq : ‖q‖ < 1) :
    gamma1 q ^ 2 + gamma2 q ^ 2 =
      phi q ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) + phi (q ^ 5) ^ 4 / (4 * phi (-(q ^ 10)) ^ 4) -
        phi q ^ 2 * phi (q ^ 5) ^ 2 / (2 * phi (-(q ^ 10)) ^ 4) +
        2 * psi q * psi (-(q ^ 5)) / (psi (-q) * psi (q ^ 5)) := by
  have hq10 := norm_pow_lt_one_lt hq (by decide : 10 ≠ 0)
  have hphi10 : phi (-(q ^ 10)) ≠ 0 := phi_neg_ne_zero hq10
  have hid : gamma1 q ^ 2 + gamma2 q ^ 2 =
      (gamma1 q - gamma2 q) ^ 2 + 2 * (gamma1 q * gamma2 q) := by ring
  rw [hid, gamma1_sub_gamma2 hq, gamma1_mul_gamma2 hq]
  field_simp [hphi10]
  ring

/-- **Theorem 3.2**: for `‖q‖ < 1`,
`Ω₁(q)² + Ω₂(q)² = ψ(q²)⁴ / ψ(-q⁵)⁴ + q⁴ ψ(q^{10})⁴ / ψ(-q⁵)⁴`
`  - 2 q² ψ(q²)² ψ(q^{10})² / ψ(-q⁵)⁴ + 2 q φ(-q^{10}) ψ(-q) / (φ(-q) ψ(q⁵))`. -/
theorem omega1_sq_add_omega2_sq {q : ℂ} (hq : ‖q‖ < 1) :
    omega1 q ^ 2 + omega2 q ^ 2 =
      psi (q ^ 2) ^ 4 / psi (-(q ^ 5)) ^ 4 + q ^ 4 * psi (q ^ 10) ^ 4 / psi (-(q ^ 5)) ^ 4 -
        2 * q ^ 2 * psi (q ^ 2) ^ 2 * psi (q ^ 10) ^ 2 / psi (-(q ^ 5)) ^ 4 +
        2 * q * phi (-(q ^ 10)) * psi (-q) / (phi (-q) * psi (q ^ 5)) := by
  have hq5 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hpsi5 : psi (-(q ^ 5)) ≠ 0 := psi_neg_ne_zero hq5
  have hid : omega1 q ^ 2 + omega2 q ^ 2 =
      (omega1 q - omega2 q) ^ 2 + 2 * (omega1 q * omega2 q) := by ring
  rw [hid, omega1_sub_omega2 hq, omega1_mul_omega2 hq]
  field_simp [hpsi5]
  ring

/-- **Theorem 3.3**: for `0 < ‖q‖ < 1`,
`1 / Ω₁(q)² + 1 / Ω₂(q)² = φ(-q)⁴ / (16 q⁴ ψ(-q⁵)⁴) + φ(-q⁵)⁴ / (16 q⁴ ψ(-q⁵)⁴)`
`  - φ(-q)² φ(-q⁵)² / (8 q⁴ ψ(-q⁵)⁴) + 2 φ(-q) ψ(q⁵) / (q φ(-q^{10}) ψ(-q))`. -/
theorem inv_omega1_sq_add_inv_omega2_sq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 / omega1 q ^ 2 + 1 / omega2 q ^ 2 =
      phi (-q) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
        phi (-(q ^ 5)) ^ 4 / (16 * q ^ 4 * psi (-(q ^ 5)) ^ 4) -
        phi (-q) ^ 2 * phi (-(q ^ 5)) ^ 2 / (8 * q ^ 4 * psi (-(q ^ 5)) ^ 4) +
        2 * phi (-q) * psi (q ^ 5) / (q * phi (-(q ^ 10)) * psi (-q)) := by
  have hq5 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hq10 := norm_pow_lt_one_lt hq (by decide : 10 ≠ 0)
  have hpsi_n5 : psi (-(q ^ 5)) ≠ 0 := psi_neg_ne_zero hq5
  have hpsi5 : psi (q ^ 5) ≠ 0 := psi_ne_zero hq5
  have hpsi_n1 : psi (-q) ≠ 0 := psi_neg_ne_zero hq
  have hphi_n1 : phi (-q) ≠ 0 := phi_neg_ne_zero hq
  have hphi_n10 : phi (-(q ^ 10)) ≠ 0 := phi_neg_ne_zero hq10
  have hid : 1 / omega1 q ^ 2 + 1 / omega2 q ^ 2 =
      (1 / omega1 q - 1 / omega2 q) ^ 2 + 2 / (omega1 q * omega2 q) := by ring
  rw [hid, inv_omega1_sub_inv_omega2 hq0 hq, omega1_mul_omega2 hq]
  field_simp [hq0, hpsi_n5, hpsi5, hpsi_n1, hphi_n1, hphi_n10]
  ring

/-- Counterexample showing that the quoted odd-`k` identity of Bhat et al. without the factor
`(-1) ^ ((k - 1) / 2)` fails at `k = 3` (`m = 1`): at `q = -(1 / 4 : ℂ)`, the left-hand side is
strictly negative times the unflipped right-hand side since `φ(1/4)² > φ(1/64)²`. -/
theorem erratum_bhat_odd_printed_k3_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      (∑ j ∈ Finset.Icc 1 1,
        (-1 : ℂ) ^ (j - 1) / q ^ (j - 1) *
          ramanujanF (-(q ^ (2 * j - 1))) (-(q ^ (2 * 3 - 2 * j + 1))) /
          ramanujanF (q ^ (3 - 2 * j + 1)) (q ^ (3 + 2 * j - 1))) ≠
        (phi (-q) ^ 2 - phi (-(q ^ 3)) ^ 2) / (4 * q ^ 1 * psi (-(q ^ 3)) ^ 2) := by
  let q : ℂ := -(1 / 4 : ℂ)
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨q, hq0, hq, ?_⟩
  have hexact := sum_bhat_odd hq0 hq 1
  simp only [Nat.reduceMul, Nat.reduceAdd, pow_one, neg_one_mul] at hexact
  intro hfalse
  simp only [Nat.reduceMul, pow_one] at hfalse
  have heq : -(phi (-q) ^ 2 - phi (-(q ^ 3)) ^ 2) / (4 * q * psi (-(q ^ 3)) ^ 2) =
      (phi (-q) ^ 2 - phi (-(q ^ 3)) ^ 2) / (4 * q * psi (-(q ^ 3)) ^ 2) := by
    rw [← hexact, hfalse]
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_lt hq (by decide : 3 ≠ 0)
  have hden : 4 * q * psi (-(q ^ 3)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero 2 (psi_neg_ne_zero hq3))
  have hsq : phi (-q) ^ 2 - phi (-(q ^ 3)) ^ 2 = 0 := by
    have hmul := congrArg (· * (4 * q * psi (-(q ^ 3)) ^ 2)) heq
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
    linear_combination -hmul / 2
  have hsum1 : Summable fun n : ℕ ↦ (1 / 4 : ℝ) ^ ((n + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have hsum2 : Summable fun n : ℕ ↦ (1 / 64 : ℝ) ^ ((n + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 64 : ℝ) < 1))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have hphi_q : phi (-q) = (((1 + 2 * ∑' n : ℕ, (1 / 4 : ℝ) ^ ((n + 1) ^ 2) : ℝ) : ℝ) : ℂ) := by
    rw [phi_eq_one_add_two_tsum (by simpa [norm_neg] using hq),
      show -q = ((1 / 4 : ℝ) : ℂ) by norm_num [q]]
    have hc : (fun n : ℕ ↦ ((1 / 4 : ℝ) : ℂ) ^ ((n + 1) ^ 2)) =
        fun n : ℕ ↦ (((1 / 4 : ℝ) ^ ((n + 1) ^ 2) : ℝ) : ℂ) := funext fun n ↦ by push_cast; rfl
    rw [hc, ← Complex.ofReal_tsum]
    push_cast
    rfl
  have hphi_q3 : phi (-(q ^ 3)) =
      (((1 + 2 * ∑' n : ℕ, (1 / 64 : ℝ) ^ ((n + 1) ^ 2) : ℝ) : ℝ) : ℂ) := by
    rw [phi_eq_one_add_two_tsum (by simpa [norm_neg] using hq3),
      show -(q ^ 3) = ((1 / 64 : ℝ) : ℂ) by norm_num [q]]
    have hc : (fun n : ℕ ↦ ((1 / 64 : ℝ) : ℂ) ^ ((n + 1) ^ 2)) =
        fun n : ℕ ↦ (((1 / 64 : ℝ) ^ ((n + 1) ^ 2) : ℝ) : ℂ) := funext fun n ↦ by push_cast; rfl
    rw [hc, ← Complex.ofReal_tsum]
    push_cast
    rfl
  have hre := congrArg Complex.re hsq
  rw [hphi_q, hphi_q3, sq, sq] at hre
  simp only [Complex.sub_re, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hlt_tsum : (∑' n : ℕ, (1 / 64 : ℝ) ^ ((n + 1) ^ 2)) <
      ∑' n : ℕ, (1 / 4 : ℝ) ^ ((n + 1) ^ 2) := by
    refine Summable.tsum_lt_tsum (i := 0) (fun n ↦ ?_) (by norm_num) hsum2 hsum1
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hnn2 : 0 ≤ ∑' n : ℕ, (1 / 64 : ℝ) ^ ((n + 1) ^ 2) :=
    tsum_nonneg fun _ ↦ by positivity
  nlinarith

private lemma two_mul_quarter_zpow_ne_one (k : ℤ) : (2 : ℂ) * (1 / 4 : ℂ) ^ k ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  have hcast : ((2 : ℂ) * (1 / 4 : ℂ) ^ k).re = 2 * (1 / 4 : ℝ) ^ k := by
    have heq : (2 : ℂ) * (1 / 4 : ℂ) ^ k = (((2 * (1 / 4 : ℝ) ^ k : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  rw [hcast, Complex.one_re] at hre
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : 0 < (-k).toNat := by omega
    have hcastk : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have h1 : (1 / 4 : ℝ) ^ (-k).toNat ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpos).trans (by norm_num)
    have h2 : 4 ≤ (1 / 4 : ℝ) ^ k := by
      rw [← Int.neg_neg k, zpow_neg, ← hcastk, zpow_natCast]
      have hp : 0 < (1 / 4 : ℝ) ^ (-k).toNat := by positivity
      linarith [((by norm_num : (4 : ℝ) = (1 / 4 : ℝ)⁻¹).symm ▸ inv_anti₀ hp h1)]
    linarith
  · norm_num at hre
  · have hpos : 0 < k.toNat := by omega
    have hcastk : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
    have h1 : (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
      rw [← hcastk, zpow_natCast]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpos).trans (by norm_num)
    linarith

private lemma neg_real_mul_quarter_zpow_ne_one {c : ℝ} (hc : c < 0) (k : ℤ) :
    (c : ℂ) * (1 / 4 : ℂ) ^ k ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  have hcast : ((c : ℂ) * (1 / 4 : ℂ) ^ k).re = c * (1 / 4 : ℝ) ^ k := by
    have heq : (c : ℂ) * (1 / 4 : ℂ) ^ k = (((c * (1 / 4 : ℝ) ^ k : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.ofReal_re]
  have hp : 0 < (1 / 4 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hlt : c * (1 / 4 : ℝ) ^ k < 0 := mul_neg_of_neg_of_pos hc hp
  rw [hcast, Complex.one_re] at hre
  linarith

/-- Counterexample showing that the side condition `b / a < |z| < 1` in `\eqref{1sum}` (`L205`),
written without absolute value on `b / a`, fails to ensure convergence of the bilateral
`${}_1\psi_1` series: at `a = -1`, `b = 2`, `q = 1 / 4`, `z = 1 / 2`, we have `b / a = -2 < |z| < 1`
and all products and denominators are nonzero, yet the bilateral series is not summable. -/
theorem erratum_1sum_abs_omitted_false :
    ∃ a b q z : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (b / a).im = 0 ∧ (b / a).re < ‖z‖ ∧ ‖z‖ < 1 ∧
      qPochhammerInf z q ≠ 0 ∧ qPochhammerInf (q / a) q ≠ 0 ∧
      qPochhammerInf (b / (a * z)) q ≠ 0 ∧ qPochhammerInf b q ≠ 0 ∧
      (∀ n : ℤ, QCalculus.qPochhammerZ a q n ≠ 0) ∧
      (∀ n : ℤ, QCalculus.qPochhammerZ b q n ≠ 0) ∧
      ¬ Summable fun n : ℤ ↦
        QCalculus.qPochhammerZ a q n / QCalculus.qPochhammerZ b q n * z ^ n := by
  let a : ℂ := -1
  let b : ℂ := 2
  let q : ℂ := 1 / 4
  let z : ℂ := 1 / 2
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq : ‖q‖ < 1 := by norm_num [q]
  have ha0 : a ≠ 0 := by norm_num [a]
  have hb0 : b ≠ 0 := by norm_num [b]
  have hqa : q / a = -1 / 4 := by norm_num [q, a]
  have hbaz : b / (a * z) = (-4 : ℝ) := by norm_num [a, b, z]
  have ha_ne_z : ∀ n : ℤ, QCalculus.qPochhammerZ a q n ≠ 0 := fun n ↦ by
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, QCalculus.qPochhammerZ_natCast, TauCeti.qPochhammer_def,
        Finset.prod_ne_zero_iff]
      intro k _
      exact sub_ne_zero.mpr (ne_comm.mpr (by
        simpa [a, q] using neg_real_mul_quarter_zpow_ne_one (c := -1) (by norm_num) k))
    | negSucc m =>
      rw [QCalculus.qPochhammerZ_def]
      dsimp only
      refine inv_ne_zero ?_
      rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
      intro k _
      refine sub_ne_zero.mpr (ne_comm.mpr ?_)
      have hmul : a * q ^ (-(m + 1 : ℤ)) * q ^ k =
          ((-1 : ℝ) : ℂ) * (1 / 4 : ℂ) ^ (-(m + 1 : ℤ) + k) := by
        dsimp only [a, q]
        rw [mul_assoc, ← zpow_natCast (1 / 4 : ℂ) k, ← zpow_add₀ (by norm_num)]
        norm_num
      rw [hmul]
      exact neg_real_mul_quarter_zpow_ne_one (by norm_num) _
  have hb_ne_z : ∀ n : ℤ, QCalculus.qPochhammerZ b q n ≠ 0 := fun n ↦ by
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, QCalculus.qPochhammerZ_natCast, TauCeti.qPochhammer_def,
        Finset.prod_ne_zero_iff]
      intro k _
      exact sub_ne_zero.mpr (ne_comm.mpr (by simpa [b, q] using two_mul_quarter_zpow_ne_one k))
    | negSucc m =>
      rw [QCalculus.qPochhammerZ_def]
      dsimp only
      refine inv_ne_zero ?_
      rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
      intro k _
      refine sub_ne_zero.mpr (ne_comm.mpr ?_)
      have hmul : b * q ^ (-(m + 1 : ℤ)) * q ^ k =
          (2 : ℂ) * (1 / 4 : ℂ) ^ (-(m + 1 : ℤ) + k) := by
        dsimp only [b, q]
        rw [mul_assoc, ← zpow_natCast (1 / 4 : ℂ) k, ← zpow_add₀ (by norm_num)]
      rw [hmul]
      exact two_mul_quarter_zpow_ne_one _
  refine ⟨a, b, q, z, hq0, hq, ha0, hb0, by norm_num [a, b], by norm_num [a, b, z],
    by norm_num [z], qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [z]),
    by rw [hqa]; exact qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num),
    by
      rw [hbaz]
      exact TauCeti.qPochhammerInf_ne_zero hq fun k ↦
        neg_real_mul_quarter_zpow_ne_one (c := -4) (by norm_num) k,
    TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
      simpa [b, q] using two_mul_quarter_zpow_ne_one k,
    ha_ne_z, hb_ne_z, ?_⟩
  intro hsum
  have hneg : Summable fun m : ℕ ↦
      QCalculus.qPochhammerZ a q (-((m + 1 : ℕ) : ℤ)) /
        QCalculus.qPochhammerZ b q (-((m + 1 : ℕ) : ℤ)) * z ^ (-((m + 1 : ℕ) : ℤ)) :=
    hsum.comp_injective fun m₁ m₂ hm ↦ by omega
  have hzero := hneg.norm.tendsto_atTop_zero
  have hterm : ∀ m : ℕ,
      ‖QCalculus.qPochhammerZ a q (-((m + 1 : ℕ) : ℤ)) /
          QCalculus.qPochhammerZ b q (-((m + 1 : ℕ) : ℤ)) * z ^ (-((m + 1 : ℕ) : ℤ))‖ =
        ‖TauCeti.qPochhammer (1 / 8 : ℂ) (1 / 4) (m + 1) /
          TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)‖ * (4 : ℝ) ^ (m + 1) := fun m ↦ by
    rw [QCalculus.qPochhammerZ_neg_natCast_div hq0 ha0 hb0 (m + 1), zpow_neg, zpow_natCast]
    have hqba : q / b = (1 / 8 : ℂ) := by norm_num [q, b]
    have hqaa : q / a = (-1 / 4 : ℂ) := by norm_num [q, a]
    have hba_z : (b / a) ^ (m + 1) * (z ^ (m + 1))⁻¹ = (-4 : ℂ) ^ (m + 1) := by
      dsimp only [a, b, z]
      rw [← inv_pow, ← mul_pow]
      norm_num
    rw [hqba, hqaa, mul_assoc, hba_z, norm_mul, norm_pow]
    norm_num [q]
  have hle : ∀ m : ℕ,
      ‖TauCeti.qPochhammer (1 / 8 : ℂ) (1 / 4) (m + 1) /
          TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)‖ ≤
        ‖QCalculus.qPochhammerZ a q (-((m + 1 : ℕ) : ℤ)) /
          QCalculus.qPochhammerZ b q (-((m + 1 : ℕ) : ℤ)) * z ^ (-((m + 1 : ℕ) : ℤ))‖ := by
    intro m
    rw [hterm m]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  have hrat_zero : Filter.Tendsto (fun m : ℕ ↦
      ‖TauCeti.qPochhammer (1 / 8 : ℂ) (1 / 4) (m + 1) /
        TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ norm_nonneg _) hle
  have hnum_ne : qPochhammerInf (1 / 8 : ℂ) (1 / 4) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hden_ne : qPochhammerInf (-1 / 4 : ℂ) (1 / 4) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      ‖TauCeti.qPochhammer (1 / 8 : ℂ) (1 / 4) (m + 1) /
        TauCeti.qPochhammer (-1 / 4 : ℂ) (1 / 4) (m + 1)‖) Filter.atTop
      (nhds ‖qPochhammerInf (1 / 8 : ℂ) (1 / 4) / qPochhammerInf (-1 / 4 : ℂ) (1 / 4)‖) :=
    (((TauCeti.tendsto_qPochhammer hq (1 / 8 : ℂ)).comp
      (Filter.tendsto_add_atTop_nat 1)).div
      ((TauCeti.tendsto_qPochhammer hq (-1 / 4 : ℂ)).comp
        (Filter.tendsto_add_atTop_nat 1)) hden_ne).norm
  exact norm_ne_zero_iff.mpr (div_ne_zero hnum_ne hden_ne)
    (tendsto_nhds_unique hlim hrat_zero)

/-- Counterexample showing that printed `\eqref{3.2a}` (`L238`), which writes `q^3` instead of
`q^2` in front of `∑_{k=0}^∞ q^{5k} / (1 + q^{10k+5})`, is false at `q = 1 / 4 : ℂ`. -/
theorem erratum_3_2a_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      psi (q ^ 2) ^ 2 - q ^ 2 * psi (q ^ 10) ^ 2 ≠
        (∑' k : ℕ, q ^ k / (1 + q ^ (2 * k + 1))) -
          q ^ 3 * ∑' k : ℕ, q ^ (5 * k) / (1 + q ^ (10 * k + 5)) := by
  let q : ℂ := 1 / 4
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  refine ⟨q, hq0, hq, ?_⟩
  intro hfalse
  have h1 := psi_sq_two_eq_tsum_lambert hq
  have h2 : psi (q ^ 10) ^ 2 = ∑' k : ℕ, q ^ (5 * k) / (1 + q ^ (10 * k + 5)) := by
    have hpsi := psi_sq_two_eq_tsum_lambert hq5
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring] at hpsi
    rw [hpsi]
    refine tsum_congr fun k ↦ ?_
    rw [← pow_mul, ← pow_mul, show 5 * (2 * k + 1) = 10 * k + 5 by ring]
  rw [← h1, ← h2] at hfalse
  have hmul : (q ^ 3 - q ^ 2) * psi (q ^ 10) ^ 2 = 0 := by linear_combination hfalse
  have hqdiff : q ^ 3 - q ^ 2 ≠ 0 := by norm_num [q]
  have hpsi10 : psi (q ^ 10) ≠ 0 := psi_ne_zero (norm_pow_lt_one_lt hq (by decide : 10 ≠ 0))
  exact mul_ne_zero hqdiff (pow_ne_zero 2 hpsi10) hmul

/-- Counterexample showing that the printed equation of Harshitha et al. `(3.19)` at `L315` (with
`+` instead of `-` in the numerator `(φ(q)² + φ(q⁵)²) / (2 φ(-q^{10})²)`) is false at
`q = 1 / 4 : ℂ`. -/
theorem erratum_harshitha319_printed_false :
    ∃ q : ℂ, q ≠ 0 ∧ ‖q‖ < 1 ∧
      gamma1 q - gamma2 q ≠ (phi q ^ 2 + phi (q ^ 5) ^ 2) / (2 * phi (-(q ^ 10)) ^ 2) := by
  let q : ℂ := 1 / 4
  have hq0 : q ≠ 0 := by norm_num [q]
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_lt hq (by decide : 5 ≠ 0)
  have hq10 : ‖q ^ 10‖ < 1 := norm_pow_lt_one_lt hq (by decide : 10 ≠ 0)
  refine ⟨q, hq0, hq, ?_⟩
  intro hfalse
  have hdiv : phi (q ^ 5) ^ 2 / phi (-(q ^ 10)) ^ 2 = 0 := by
    have hdiff : (phi q ^ 2 + phi (q ^ 5) ^ 2) / (2 * phi (-(q ^ 10)) ^ 2) -
        (phi q ^ 2 - phi (q ^ 5) ^ 2) / (2 * phi (-(q ^ 10)) ^ 2) = 0 := by
      rw [← hfalse, gamma1_sub_gamma2 hq, sub_self]
    linear_combination hdiff
  exact div_ne_zero (pow_ne_zero 2 (phi_ne_zero hq5)) (pow_ne_zero 2 (phi_neg_ne_zero hq10)) hdiv

end Papers.arxiv_2604_22267
