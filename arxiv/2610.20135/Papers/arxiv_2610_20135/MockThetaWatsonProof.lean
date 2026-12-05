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

public import Papers.arxiv_2610_20135.Defs
public import Papers.arxiv_2610_20135.MockThetaWatsonConst
public import Papers.arxiv_2610_20135.MockThetaWatsonW2
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import Papers.arxiv_2610_20135.OpenDiscEval

/-!
# Analytic Proofs of Watson's Third-Order Mock Theta Identities (`\eqref{W1}`, `\eqref{W2}`)

Analytic proof of Watson's first third-order mock theta identity `\eqref{W1}` on the open disc
$\lVert z \rVert < 1 / 32$, together with re-exports of `appellLerchH1_eq_const` (from
`MockThetaWatsonConst`) and `evalAt_watson_W2` (from `MockThetaWatsonW2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `evalAt_watson_W1`: analytic proof of `\eqref{W1}` on $\lVert z \rVert < 1 / 32$.
* `evalAt_watson_W2` (re-exported): analytic proof of `\eqref{W2}` on $\lVert z \rVert < 1 / 32$.
* `appellLerchH1_eq_const` (re-exported): constancy of `appellLerchH1`.

## Source correspondence

Section 2 (`\label{thm:watson}`, `\eqref{W1}`, `\eqref{W2}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries

/-! ### Analytic Proof of Watson's First Identity (`\eqref{W1}`) -/

section WatsonW1

private lemma norm_pow_lt_disc {z : ℂ} (hz : ‖z‖ < 1 / 32) {m : ℕ} (hm : 1 ≤ m) :
    ‖z ^ m‖ < 1 / 32 := by
  rw [norm_pow]
  calc ‖z‖ ^ m ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z) (lt_trans hz (by norm_num)).le hm
    _ = ‖z‖ := pow_one _
    _ < 1 / 32 := hz

private lemma norm_pow_lt_one {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖z ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)

private lemma one_sub_zpow_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : k ≠ 0) : 1 - q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_zpow] at h1
  exact hk ((zpow_right_strictAnti₀ (norm_pos_iff.mpr hq0) hq1).injective
    (h1.trans (zpow_zero ‖q‖).symm))

private lemma one_add_zpow_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : k ≠ 0) : 1 + q ^ k ≠ 0 := by
  intro h
  have h1 : ‖q ^ k‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_zpow] at h1
  exact hk ((zpow_right_strictAnti₀ (norm_pos_iff.mpr hq0) hq1).injective
    (h1.trans (zpow_zero ‖q‖).symm))

private lemma appellLerchM3_div_self {x Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hx0 : x ≠ 0) (hx : ∀ n : ℤ, 1 - x * Q ^ n ≠ 0) :
    appellLerchM3 (Q / x) Q = appellLerchM3 x Q := by
  have hsum_x := appellLerchA3_summable hQ0 hQ1 hx
  have hsum_p : Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2) :=
    (appellLerchA3_summable hQ0 hQ1 (x := (0 : ℂ)) (by simp)).congr fun m ↦ by simp
  have hzero : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2)) = 0 := by
    have hneg : (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2)) =
        -(∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2)) := by
      conv_lhs => rw [← tsum_int_sub_left (-1)]
      rw [← tsum_neg]
      refine tsum_congr fun m ↦ ?_
      have hmul : 3 * (-1 - m) * (-1 - m + 1) = 3 * m * (m + 1) := by ring
      have hsign : (-1 : ℂ) ^ (-1 - m) = -((-1 : ℂ) ^ m) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, neg_one_zpow_neg]; norm_num
      rw [hmul, hsign]; ring
    have h2 : 2 * (∑' m : ℤ, (-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2)) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hA : appellLerchA3 (Q / x) Q = appellLerchA3 x Q := by
    rw [appellLerchA3_def, ← tsum_int_sub_left (-1)]
    have hrew : (∑' m : ℤ, (-1 : ℂ) ^ (-1 - m) * Q ^ (3 * (-1 - m) * (-1 - m + 1) / 2) /
          (1 - Q / x * Q ^ (-1 - m))) =
        ∑' m : ℤ, ((-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2) / (1 - x * Q ^ m) -
          (-1 : ℂ) ^ m * Q ^ (3 * m * (m + 1) / 2)) := by
      refine tsum_congr fun m ↦ ?_
      have hmul : 3 * (-1 - m) * (-1 - m + 1) = 3 * m * (m + 1) := by ring
      have hsign : (-1 : ℂ) ^ (-1 - m) = -((-1 : ℂ) ^ m) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one, neg_one_zpow_neg]; norm_num
      have hpow : Q / x * Q ^ (-1 - m) = (x * Q ^ m)⁻¹ := by
        rw [show (-1 - m : ℤ) = -1 + (-m) by ring, zpow_add₀ hQ0, zpow_neg_one, zpow_neg]
        field_simp [hQ0, hx0, zpow_ne_zero m hQ0]
      rw [hmul, hsign, hpow]
      have hne : 1 - x * Q ^ m ≠ 0 := hx m
      have hden : 1 - (x * Q ^ m)⁻¹ = -(1 - x * Q ^ m) / (x * Q ^ m) := by
        field_simp [hx0, zpow_ne_zero m hQ0]; ring
      rw [hden]
      field_simp [hne, hx0, zpow_ne_zero m hQ0]; ring
    rw [hrew, hsum_x.tsum_sub hsum_p, hzero, sub_zero, appellLerchA3_def]
  rw [appellLerchM3_def, appellLerchM3_def, hA]

private lemma appellLerchM3_inv {x Q : ℂ} (hQ0 : Q ≠ 0) (hQ1 : ‖Q‖ < 1)
    (hx0 : x ≠ 0) (hx : ∀ n : ℤ, 1 - x * Q ^ n ≠ 0) :
    appellLerchM3 x⁻¹ Q = -x - x ^ 2 - x ^ 3 * appellLerchM3 x Q := by
  have hQx : ∀ n : ℤ, 1 - (Q * x) * Q ^ n ≠ 0 := fun n ↦ by
    have heq : 1 - (Q * x) * Q ^ n = 1 - x * Q ^ (n + 1) := by
      rw [zpow_add₀ hQ0, zpow_one]; ring
    rw [heq]; exact hx (n + 1)
  have hdiv : Q / (Q * x) = x⁻¹ := by field_simp [hQ0, hx0]
  have h1 := appellLerchM3_div_self hQ0 hQ1 (mul_ne_zero hQ0 hx0) hQx
  rw [hdiv] at h1
  linear_combination h1 + appellLerchM3_shift hQ0 hQ1 hx

private lemma expand_comp_eq {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0)
    (h : m * n = k) (f : ℂ⟦X⟧) : expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (expand_mul m hm n hn f).symm

private lemma pentagonal_phi_dissection_ps :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 5 *
        expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) *
        expand 16 (NeZero.ne 16) (pentagonalSeries ℂ) ^ 2 =
      pentagonalSeries ℂ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 6 +
        (2 : ℕ) • ((X : ℂ⟦X⟧) * pentagonalSeries ℂ ^ 2 *
          expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 2 *
          expand 16 (NeZero.ne 16) (pentagonalSeries ℂ) ^ 4) := by
  set f1 := pentagonalSeries ℂ
  set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1
  set f8 := expand 8 (NeZero.ne 8) f1
  set f16 := expand 16 (NeZero.ne 16) f1
  set phi1 := ramanujanPhi ℂ
  set phi4 := expand 4 (NeZero.ne 4) phi1
  set psi8 := expand 8 (NeZero.ne 8) (ramanujanPsi ℂ)
  have hphi1 : phi1 * f1 ^ 2 * f4 ^ 2 = f2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
  have hphi4 : phi4 * f4 ^ 2 * f16 ^ 2 = f8 ^ 5 := by
    have h := congrArg (expand 4 (NeZero.ne 4)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_comp_eq (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl,
      expand_comp_eq (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl] at h
    exact h
  have hpsi8 : f8 * psi8 = f16 ^ 2 := by
    have h := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := ℂ))
    rw [map_mul, map_pow, expand_comp_eq (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 16) rfl] at h
    exact h
  have hdis : phi1 = phi4 + (2 : ℕ) • ((X : ℂ⟦X⟧) * psi8) := ramanujanPhi_eq_expand_four_add
  calc f2 ^ 5 * f8 * f16 ^ 2
      = (phi1 * f1 ^ 2 * f4 ^ 2) * f8 * f16 ^ 2 := by rw [hphi1]
    _ = ((phi4 + (2 : ℕ) • ((X : ℂ⟦X⟧) * psi8)) * f1 ^ 2 * f4 ^ 2) * f8 * f16 ^ 2 := by rw [hdis]
    _ = (phi4 * f4 ^ 2 * f16 ^ 2) * f1 ^ 2 * f8 +
          (2 : ℕ) • ((X : ℂ⟦X⟧) * (f8 * psi8) * f1 ^ 2 * f4 ^ 2 * f16 ^ 2) := by
        simp only [two_nsmul]; ring
    _ = f1 ^ 2 * f8 ^ 6 + (2 : ℕ) • ((X : ℂ⟦X⟧) * f1 ^ 2 * f4 ^ 2 * f16 ^ 4) := by
        rw [hphi4, hpsi8]; simp only [two_nsmul]; ring

private lemma qPochhammerInf_phi_dissection {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 5 * TauCeti.qPochhammerInf (z ^ 8) (z ^ 8) *
        TauCeti.qPochhammerInf (z ^ 16) (z ^ 16) ^ 2 =
      TauCeti.qPochhammerInf z z ^ 2 * TauCeti.qPochhammerInf (z ^ 8) (z ^ 8) ^ 6 +
        2 * z * TauCeti.qPochhammerInf z z ^ 2 * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) ^ 2 *
          TauCeti.qPochhammerInf (z ^ 16) (z ^ 16) ^ 4 := by
  have h1 : (pentagonalSeries ℂ).OnOpenDisc (1 / 32) := onOpenDisc_pentagonalSeries
  have h2 := onOpenDisc_expand h1 (NeZero.ne 2)
  have h4 := onOpenDisc_expand h1 (NeZero.ne 4)
  have h8 := onOpenDisc_expand h1 (NeZero.ne 8)
  have h16 := onOpenDisc_expand h1 (NeZero.ne 16)
  have hA : (expand 2 (NeZero.ne 2) (pentagonalSeries ℂ) ^ 5 *
      expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) *
      expand 16 (NeZero.ne 16) (pentagonalSeries ℂ) ^ 2).evalAt z =
      TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 5 * TauCeti.qPochhammerInf (z ^ 8) (z ^ 8) *
        TauCeti.qPochhammerInf (z ^ 16) (z ^ 16) ^ 2 := by
    rw [((h2.pow 5).mul h8).evalAt_mul (h16.pow 2) hz, (h2.pow 5).evalAt_mul h8 hz,
      evalAt_pow_onOpenDisc h2 5 hz, evalAt_pow_onOpenDisc h16 2 hz,
      evalAt_expand (NeZero.ne 2) z, evalAt_expand (NeZero.ne 8) z, evalAt_expand (NeZero.ne 16) z,
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega)),
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega)),
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega))]
  have hB1 := (h1.pow 2).mul (h8.pow 6)
  have hB2 := (((onOpenDisc_X.mul (h1.pow 2)).mul (h4.pow 2)).mul (h16.pow 4))
  have hB : (pentagonalSeries ℂ ^ 2 * expand 8 (NeZero.ne 8) (pentagonalSeries ℂ) ^ 6 +
      (2 : ℕ) • ((X : ℂ⟦X⟧) * pentagonalSeries ℂ ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries ℂ) ^ 2 *
        expand 16 (NeZero.ne 16) (pentagonalSeries ℂ) ^ 4)).evalAt z =
      TauCeti.qPochhammerInf z z ^ 2 * TauCeti.qPochhammerInf (z ^ 8) (z ^ 8) ^ 6 +
        2 * z * TauCeti.qPochhammerInf z z ^ 2 * TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) ^ 2 *
          TauCeti.qPochhammerInf (z ^ 16) (z ^ 16) ^ 4 := by
    rw [two_nsmul, hB1.evalAt_add (hB2.add hB2) hz, hB2.evalAt_add hB2 hz,
      (h1.pow 2).evalAt_mul (h8.pow 6) hz,
      ((onOpenDisc_X.mul (h1.pow 2)).mul (h4.pow 2)).evalAt_mul (h16.pow 4) hz,
      (onOpenDisc_X.mul (h1.pow 2)).evalAt_mul (h4.pow 2) hz,
      onOpenDisc_X.evalAt_mul (h1.pow 2) hz, evalAt_X,
      evalAt_pow_onOpenDisc h1 2 hz, evalAt_pow_onOpenDisc h4 2 hz,
      evalAt_pow_onOpenDisc h8 6 hz, evalAt_pow_onOpenDisc h16 4 hz,
      evalAt_expand (NeZero.ne 4) z, evalAt_expand (NeZero.ne 8) z, evalAt_expand (NeZero.ne 16) z,
      evalAt_pentagonalSeries hz,
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega)),
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega)),
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega))]
    ring
  have hEq := congrArg (fun f : ℂ⟦X⟧ ↦ f.evalAt z) pentagonal_phi_dissection_ps
  rw [hA, hB] at hEq
  exact hEq

/-- Analytic proof of Watson's first third-order mock theta identity (`\eqref{W1}`) on
$\lVert z \rVert < 1 / 32$. -/
theorem evalAt_watson_W1 {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaF ℂ).evalAt (z ^ 8) + 2 * (z * (mockThetaOmega ℂ).evalAt z) +
        2 * (z ^ 3 * (mockThetaOmega ℂ).evalAt (-(z ^ 4))) =
      (pentagonalSeries ℂ).evalAt (z ^ 2) * (pentagonalSeries ℂ).evalAt (z ^ 4) ^ 6 *
        ((pentagonalSeries ℂ).evalAt z ^ 2 * (pentagonalSeries ℂ).evalAt (z ^ 8) ^ 4)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : ‖(0 : ℂ)‖ < 1 / 32 := by norm_num
    have hF0 : (mockThetaF ℂ).evalAt (0 : ℂ) = 1 := by
      rw [evalAt_mockThetaF h0, tsum_eq_single 0] <;> simp
    have hP0 : (pentagonalSeries ℂ).evalAt (0 : ℂ) = 1 := by
      rw [evalAt_pentagonalSeries h0, TauCeti.qPochhammerInf_zero_left]
    simp [hF0, hP0]
  · have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
    have hz2_0 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hz4_0 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz0
    have hz8_0 : z ^ 8 ≠ 0 := pow_ne_zero 8 hz0
    have hz2_1 : ‖z ^ 2‖ < 1 := norm_pow_lt_one hz1 (by omega)
    have hz4_1 : ‖z ^ 4‖ < 1 := norm_pow_lt_one hz1 (by omega)
    have hz8_1 : ‖z ^ 8‖ < 1 := norm_pow_lt_one hz1 (by omega)
    have hz16_1 : ‖z ^ 16‖ < 1 := norm_pow_lt_one hz1 (by omega)
    have hE_pos : ∀ n : ℤ, 1 - z ^ 2 * (z ^ 2) ^ (2 * n) ≠ 0 := fun n ↦ by
      have heq : z ^ 2 * (z ^ 2) ^ (2 * n) = z ^ (4 * n + 2) := by
        rw [← zpow_natCast z 2, ← zpow_mul, ← zpow_add₀ hz0]; congr 1; ring
      rw [heq]; exact one_sub_zpow_ne_zero hz0 hz1 (by omega)
    have hM_pos : ∀ n : ℤ, 1 + z ^ 2 * z ^ 2 * (z ^ 2) ^ (4 * n) ≠ 0 := fun n ↦ by
      have heq : z ^ 2 * z ^ 2 * (z ^ 2) ^ (4 * n) = z ^ (8 * n + 4) := by
        rw [← zpow_natCast z 2, ← zpow_mul, ← zpow_add₀ hz0, ← zpow_add₀ hz0]; congr 1; ring
      rw [heq]; exact one_add_zpow_ne_zero hz0 hz1 (by omega)
    have hE_neg : ∀ n : ℤ, 1 - (z ^ 2)⁻¹ * (z ^ 2) ^ (2 * n) ≠ 0 := fun n ↦ by
      have heq : (z ^ 2)⁻¹ * (z ^ 2) ^ (2 * n) = z ^ (4 * n - 2) := by
        rw [← zpow_natCast z 2, ← zpow_neg, ← zpow_mul, ← zpow_add₀ hz0]; congr 1; ring
      rw [heq]; exact one_sub_zpow_ne_zero hz0 hz1 (by omega)
    have hM_neg : ∀ n : ℤ, 1 + z ^ 2 * (z ^ 2)⁻¹ * (z ^ 2) ^ (4 * n) ≠ 0 := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; rw [mul_inv_cancel₀ hz2_0, mul_zero, zpow_zero, mul_one]; norm_num
      · rw [mul_inv_cancel₀ hz2_0, one_mul, ← zpow_natCast z 2, ← zpow_mul]
        exact one_add_zpow_ne_zero hz0 hz1 (by omega)
    have hH1_pos := appellLerchH1_eq_const hz2_0 hz2_1 hz2_0 hE_pos hM_pos
    have hH1_neg := appellLerchH1_eq_const hz2_0 hz2_1 (inv_ne_zero hz2_0) hE_neg hM_neg
    have hxz : ∀ n : ℤ, 1 - z * (z ^ 2) ^ n ≠ 0 := fun n ↦ by
      have heq : z * (z ^ 2) ^ n = z ^ (2 * n + 1) := by
        rw [← zpow_natCast z 2, ← zpow_mul, ← zpow_one_add₀ hz0]; congr 1; ring
      rw [heq]; exact one_sub_zpow_ne_zero hz0 hz1 (by omega)
    have hxnz : ∀ n : ℤ, 1 - (-z) * (z ^ 2) ^ n ≠ 0 := fun n ↦ by
      have heq : (-z) * (z ^ 2) ^ n = -(z ^ (2 * n + 1)) := by
        rw [← zpow_natCast z 2, ← zpow_mul, neg_mul, ← zpow_one_add₀ hz0]; congr 2; ring
      rw [heq, sub_neg_eq_add]; exact one_add_zpow_ne_zero hz0 hz1 (by omega)
    have hF_pos_lhs : z * appellLerchF (z ^ 2) (z ^ 2) =
        z * (mockThetaOmega ℂ).evalAt z + z * (mockThetaOmega ℂ).evalAt (-z) +
          2 * z ^ 3 * (mockThetaOmega ℂ).evalAt (-(z ^ 4)) := by
      have hOm1 := evalAt_mockThetaOmega_eq_appellLerchM3 hz0 hz
      have hOm2 : (mockThetaOmega ℂ).evalAt (-z) = appellLerchM3 (-z) (z ^ 2) := by
        simpa using evalAt_mockThetaOmega_eq_appellLerchM3 (neg_ne_zero.mpr hz0)
          (by simpa using hz)
      have hOm3 : (mockThetaOmega ℂ).evalAt (-(z ^ 4)) = appellLerchM3 (-(z ^ 4)) (z ^ 8) := by
        have h := evalAt_mockThetaOmega_eq_appellLerchM3 (neg_ne_zero.mpr hz4_0)
          (by simpa using norm_pow_lt_disc hz (by omega))
        rwa [neg_sq, ← pow_mul] at h
      have hE1 := appellLerchM3_add_neg (x := z) (Q := z ^ 2) hz2_0 hz2_1 hE_pos
      rw [appellLerchF_def, ← hE1, show -(z ^ 2) * z ^ 2 = -(z ^ 4) by ring,
        show (z ^ 2) ^ 4 = z ^ 8 by ring, ← hOm1, ← hOm2, ← hOm3]
      ring
    have hF_neg_lhs : -(z ^ 2)⁻¹ * appellLerchF (z ^ 2)⁻¹ (z ^ 2) =
        (mockThetaF ℂ).evalAt (z ^ 8) + z * (mockThetaOmega ℂ).evalAt z -
          z * (mockThetaOmega ℂ).evalAt (-z) := by
      have hOm1 := evalAt_mockThetaOmega_eq_appellLerchM3 hz0 hz
      have hOm2 : (mockThetaOmega ℂ).evalAt (-z) = appellLerchM3 (-z) (z ^ 2) := by
        simpa using evalAt_mockThetaOmega_eq_appellLerchM3 (neg_ne_zero.mpr hz0)
          (by simpa using hz)
      have hF8 := evalAt_mockThetaF_eq_appellLerchM3 hz8_0 (norm_pow_lt_disc hz (by omega))
      have hE2 : appellLerchE (z ^ 2)⁻¹ (z ^ 2) =
          appellLerchM3 z⁻¹ (z ^ 2) + appellLerchM3 (-z⁻¹) (z ^ 2) := by
        have h := appellLerchM3_add_neg (x := z⁻¹) (Q := z ^ 2) hz2_0 hz2_1
          (by simpa only [inv_pow] using hE_neg)
        simpa only [inv_pow] using h.symm
      have hM1 := appellLerchM3_inv hz2_0 hz2_1 hz0 hxz
      have hM2 : appellLerchM3 (-z⁻¹) (z ^ 2) =
          z - z ^ 2 + z ^ 3 * appellLerchM3 (-z) (z ^ 2) := by
        have h := appellLerchM3_inv hz2_0 hz2_1 (neg_ne_zero.mpr hz0) hxnz
        rw [inv_neg] at h
        linear_combination h
      rw [appellLerchF_def, hE2, hM1, hM2, show -(z ^ 2) * (z ^ 2)⁻¹ = -1 by field_simp [hz2_0],
        show (z ^ 2) ^ 4 = z ^ 8 by ring, ← hOm1, ← hOm2, hF8]
      field_simp [hz0]; ring
    have hcomb_lhs :
        (mockThetaF ℂ).evalAt (z ^ 8) + 2 * (z * (mockThetaOmega ℂ).evalAt z) +
          2 * (z ^ 3 * (mockThetaOmega ℂ).evalAt (-(z ^ 4))) =
        z * appellLerchF (z ^ 2) (z ^ 2) + -(z ^ 2)⁻¹ * appellLerchF (z ^ 2)⁻¹ (z ^ 2) := by
      linear_combination -(hF_pos_lhs + hF_neg_lhs)
    set p1 := TauCeti.qPochhammerInf z z
    set p2 := TauCeti.qPochhammerInf (z ^ 2) (z ^ 2)
    set p4 := TauCeti.qPochhammerInf (z ^ 4) (z ^ 4)
    set p8 := TauCeti.qPochhammerInf (z ^ 8) (z ^ 8)
    set p16 := TauCeti.qPochhammerInf (z ^ 16) (z ^ 16)
    have hp1 : p1 ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1
    have hp2 : p2 ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2_1 hz2_1
    have hp4 : p4 ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz4_1 hz4_1
    have hp8 : p8 ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz8_1 hz8_1
    have hp16 : p16 ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz16_1 hz16_1
    have hT1 : jTheta (z ^ 2) (z ^ 4) = p2 ^ 2 / p4 := by
      simpa only [← pow_mul] using jTheta_self_sq hz2_0 hz2_1
    have hT2 : jTheta (-(z ^ 4)) (z ^ 8) = p8 ^ 5 / (p4 ^ 2 * p16 ^ 2) := by
      simpa only [← pow_mul] using jTheta_neg_self_sq hz4_0 hz4_1
    have hT3 : jTheta (z ^ 2)⁻¹ (z ^ 4) = -(z ^ 2)⁻¹ * (p2 ^ 2 / p4) := by
      rw [jTheta_inv hz2_0, hT1]
    have hT4 : jTheta (-1) (z ^ 8) = 2 * p16 ^ 2 / p8 := by
      simpa only [← pow_mul] using jTheta_neg_one hz8_1
    have hF_pos_rhs : z * appellLerchF (z ^ 2) (z ^ 2) =
        2 * z * p4 ^ 8 * p16 ^ 2 / (p2 ^ 4 * p8 ^ 5) := by
      rw [appellLerchH1_def, show (z ^ 2) ^ 2 = z ^ 4 by ring,
        show -(z ^ 2) * z ^ 2 = -(z ^ 4) by ring, show (z ^ 2) ^ 4 = z ^ 8 by ring,
        hT1, hT2] at hH1_pos
      change appellLerchF (z ^ 2) (z ^ 2) * (p2 ^ 2 / p4) * (p8 ^ 5 / (p4 ^ 2 * p16 ^ 2)) =
        2 * p4 ^ 5 / p2 ^ 2 at hH1_pos
      field_simp [hp2, hp4, hp8, hp16] at hH1_pos ⊢
      linear_combination hH1_pos
    have hF_neg_rhs : -(z ^ 2)⁻¹ * appellLerchF (z ^ 2)⁻¹ (z ^ 2) =
        p4 ^ 6 * p8 / (p2 ^ 4 * p16 ^ 2) := by
      rw [appellLerchH1_def, show (z ^ 2) ^ 2 = z ^ 4 by ring,
        show -(z ^ 2) * (z ^ 2)⁻¹ = -1 by field_simp [hz2_0], show (z ^ 2) ^ 4 = z ^ 8 by ring,
        hT3, hT4] at hH1_neg
      change appellLerchF (z ^ 2)⁻¹ (z ^ 2) * (-(z ^ 2)⁻¹ * (p2 ^ 2 / p4)) *
        (2 * p16 ^ 2 / p8) = 2 * p4 ^ 5 / p2 ^ 2 at hH1_neg
      field_simp [hz0, hp2, hp4, hp8, hp16] at hH1_neg ⊢
      linear_combination hH1_neg
    have hdis : p2 ^ 5 * p8 * p16 ^ 2 = p1 ^ 2 * p8 ^ 6 + 2 * z * p1 ^ 2 * p4 ^ 2 * p16 ^ 4 :=
      qPochhammerInf_phi_dissection hz
    rw [hcomb_lhs, hF_pos_rhs, hF_neg_rhs,
      evalAt_pentagonalSeries hz,
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega)),
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega)),
      evalAt_pentagonalSeries (norm_pow_lt_disc hz (by omega))]
    change 2 * z * p4 ^ 8 * p16 ^ 2 / (p2 ^ 4 * p8 ^ 5) + p4 ^ 6 * p8 / (p2 ^ 4 * p16 ^ 2) =
      p2 * p4 ^ 6 * (p1 ^ 2 * p8 ^ 4)⁻¹
    field_simp [hp1, hp2, hp4, hp8, hp16]
    linear_combination -hdis

end WatsonW1

end Papers.arxiv_2610_20135
