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
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2610_20135.OpenDiscEval

/-!
# Analytic Proof of Watson's Second Third-Order Mock Theta Identity (`\eqref{W2}`)

Analytic proof of Watson's identity
`f(z) + 4 ψ(-z) = (z; z)_∞ ^ 3 / (z ^ 2; z ^ 2)_∞ ^ 2` on $\lVert z \rVert < 1 / 32$,
deduced by taking the limit $y \to 1$ in `appellLerchH1_eq_const`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `evalAt_watson_W2`: analytic proof of `\eqref{W2}` on $\lVert z \rVert < 1 / 32$.

## Source correspondence

Section 2 (`\label{thm:watson}`, `\eqref{W2}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries

section WatsonW2

private lemma norm_pow_lt_disc_w2 {z : ℂ} (hz : ‖z‖ < 1 / 32) {m : ℕ} (hm : 1 ≤ m) :
    ‖z ^ m‖ < 1 / 32 := by
  rw [norm_pow]
  calc ‖z‖ ^ m ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z) (lt_trans hz (by norm_num)).le hm
    _ = ‖z‖ := pow_one _
    _ < 1 / 32 := hz

private lemma norm_pow_lt_one_w2 {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖z ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by omega)

private lemma one_sub_zpow_ne_zero_w2 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : k ≠ 0) : 1 - q ^ k ≠ 0 := fun h ↦ by
  have h1 : ‖q ^ k‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_zpow] at h1
  exact hk ((zpow_right_strictAnti₀ (norm_pos_iff.mpr hq0) hq1).injective
    (h1.trans (zpow_zero ‖q‖).symm))

private lemma one_add_zpow_ne_zero_w2 {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {k : ℤ} (hk : k ≠ 0) : 1 + q ^ k ≠ 0 := fun h ↦ by
  have h1 : ‖q ^ k‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [norm_zpow] at h1
  exact hk ((zpow_right_strictAnti₀ (norm_pos_iff.mpr hq0) hq1).injective
    (h1.trans (zpow_zero ‖q‖).symm))

private lemma uniform_denom_bound {w q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1 / 32)
    (hwl : 1 ≤ ‖w‖) (hwu : ‖w‖ ≤ 2) {n : ℤ} (hn : n ≠ 0) :
    (1 / 2 : ℝ) ≤ ‖1 - w * q ^ n‖ := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hqn : ‖q ^ (-n)‖ ≤ 1 / 32 := by
      rw [show -n = ((-n).toNat : ℤ) by omega, zpow_natCast]
      exact (norm_pow_lt_disc_w2 hq (by omega)).le
    have hqp : 0 < ‖q ^ (-n)‖ := norm_pos_iff.mpr (zpow_ne_zero _ hq0)
    have hinv : ‖q ^ n‖ = ‖q ^ (-n)‖⁻¹ := by
      rw [show q ^ n = (q ^ (-n))⁻¹ by rw [← zpow_neg, neg_neg], norm_inv]
    have hbig : 32 ≤ ‖w * q ^ n‖ := by
      rw [norm_mul, hinv, ← one_div]
      calc (32 : ℝ) = 1 * 32 := by ring
        _ ≤ ‖w‖ * (1 / ‖q ^ (-n)‖) :=
            mul_le_mul hwl (by rw [le_div_iff₀ hqp]; linarith) (by positivity) (by positivity)
    have htri : ‖w * q ^ n‖ ≤ ‖1 - w * q ^ n‖ + 1 := by
      calc ‖w * q ^ n‖ = ‖(1 : ℂ) - (1 - w * q ^ n)‖ := congrArg norm (by ring)
        _ ≤ ‖(1 : ℂ)‖ + ‖1 - w * q ^ n‖ := norm_sub_le _ _
        _ = ‖1 - w * q ^ n‖ + 1 := by rw [norm_one]; ring
    linarith
  · have hqn : ‖q ^ n‖ ≤ 1 / 32 := by
      rw [show n = (n.toNat : ℤ) by omega, zpow_natCast]
      exact (norm_pow_lt_disc_w2 hq (by omega)).le
    have hsm : ‖w * q ^ n‖ ≤ 1 / 16 := by rw [norm_mul]; nlinarith [norm_nonneg (q ^ n)]
    have htri : (1 : ℝ) ≤ ‖1 - w * q ^ n‖ + ‖w * q ^ n‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(1 - w * q ^ n) + w * q ^ n‖ := congrArg norm (by ring)
        _ ≤ ‖1 - w * q ^ n‖ + ‖w * q ^ n‖ := norm_add_le _ _
    linarith

private noncomputable def seqX (k : ℕ) : ℂ := 1 + Complex.ofReal (1 / ((k : ℝ) + 100))
private noncomputable def seqY (k : ℕ) : ℂ := seqX k ^ 2

private lemma seqX_tendsto : Filter.Tendsto seqX Filter.atTop (nhds (1 : ℂ)) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ Complex.ofReal (1 / ((k : ℝ) + 100))) Filter.atTop
      (nhds (0 : ℂ)) := by
    have hr : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 100)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hr
  unfold seqX
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h0

private lemma seqY_tendsto : Filter.Tendsto seqY Filter.atTop (nhds (1 : ℂ)) := by
  unfold seqY; simpa only [one_pow] using seqX_tendsto.pow 2

private lemma seqX_bounds (k : ℕ) :
    seqX k ≠ 0 ∧ seqX k ≠ 1 ∧ 1 ≤ ‖seqX k‖ ∧ ‖seqX k‖ ≤ 101 / 100 := by
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 100) := by positivity
  have hle : (1 : ℝ) / ((k : ℝ) + 100) ≤ 1 / 100 := by
    gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnorm : ‖seqX k‖ = 1 + 1 / ((k : ℝ) + 100) := by
    rw [show seqX k = Complex.ofReal (1 + 1 / ((k : ℝ) + 100)) by simp [seqX],
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨fun h ↦ by rw [h, norm_zero] at hnorm; linarith,
    fun h ↦ by rw [h, norm_one] at hnorm; linarith, by linarith, by linarith⟩

private lemma seqY_bounds (k : ℕ) :
    seqY k ≠ 0 ∧ seqY k ≠ 1 ∧ 1 ≤ ‖seqY k‖ ∧ ‖seqY k‖ ≤ 2 := by
  obtain ⟨hx0, _, _, hxu⟩ := seqX_bounds k
  have hnorm : ‖seqY k‖ = ‖seqX k‖ ^ 2 := by rw [seqY, norm_pow]
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 100) := by positivity
  have hgt : 1 < ‖seqX k‖ := by
    rw [show seqX k = Complex.ofReal (1 + 1 / ((k : ℝ) + 100)) by simp [seqX],
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  exact ⟨pow_ne_zero 2 hx0, fun h ↦ by rw [h, norm_one] at hnorm; nlinarith,
    by rw [hnorm]; nlinarith, by rw [hnorm]; nlinarith⟩

private lemma norm_zpow_sub_one_div_le {y : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hyl : 1 ≤ ‖y‖) (hyu : ‖y‖ ≤ 2) (m : ℤ) :
    ‖(y ^ m - 1) / (y - 1)‖ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ m.natAbs := by
  have hnat : ∀ n : ℕ, ‖(y ^ n - 1) / (y - 1)‖ ≤ (n : ℝ) * (2 : ℝ) ^ n := fun n ↦ by
    have hgeom : (y ^ n - 1) / (y - 1) = ∑ j ∈ Finset.range n, y ^ j := by
      field_simp [sub_ne_zero.mpr hy1]; linear_combination -(geom_sum_mul y n)
    rw [hgeom]
    calc ‖∑ j ∈ Finset.range n, y ^ j‖
        ≤ ∑ j ∈ Finset.range n, ‖y ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, (2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg y) hyu j).trans
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le)
      _ = (n : ℝ) * (2 : ℝ) ^ n := by simp
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    simpa only [zpow_natCast, Int.natAbs_natCast] using hnat m
  · let n : ℕ := (-m).toNat
    have hm_eq : m = -(n : ℤ) := by
      have : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega); omega
    have habs : m.natAbs = n := by rw [hm_eq]; simp
    rw [habs, hm_eq, zpow_neg, zpow_natCast]
    have hrew : ((y ^ n)⁻¹ - 1) / (y - 1) = -(y ^ n)⁻¹ * ((y ^ n - 1) / (y - 1)) := by
      field_simp [pow_ne_zero n hy0, sub_ne_zero.mpr hy1]; ring
    rw [hrew, norm_mul, norm_neg, norm_inv, norm_pow]
    have hinv : (‖y‖ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hyl)
    exact (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans (by rw [one_mul]; exact hnat n)

private lemma tendsto_zpow_slope_seqY (m : ℤ) :
    Filter.Tendsto (fun k : ℕ ↦ (seqY k ^ m - 1) / (seqY k - 1)) Filter.atTop (nhds (m : ℂ)) := by
  have hsum : ∀ n : ℕ, Filter.Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range n, seqY k ^ j)
      Filter.atTop (nhds (n : ℂ)) := by
    intro n; induction n with
    | zero => simp
    | succ r ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      exact ih.add (by simpa only [one_pow] using seqY_tendsto.pow r)
  have hnat : ∀ n : ℕ, Filter.Tendsto (fun k : ℕ ↦ (seqY k ^ n - 1) / (seqY k - 1))
      Filter.atTop (nhds (n : ℂ)) := fun n ↦ (hsum n).congr fun k ↦ by
    field_simp [sub_ne_zero.mpr (seqY_bounds k).2.1]; linear_combination geom_sum_mul (seqY k) n
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    simpa only [zpow_natCast, Int.cast_natCast] using hnat m
  · let n : ℕ := (-m).toNat
    have hm_eq : m = -(n : ℤ) := by
      have : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega); omega
    rw [hm_eq, Int.cast_neg, Int.cast_natCast]
    have heq : (fun k : ℕ ↦ (seqY k ^ (-(n : ℤ)) - 1) / (seqY k - 1)) =
        fun k : ℕ ↦ -(seqY k ^ n)⁻¹ * ((seqY k ^ n - 1) / (seqY k - 1)) := by
      ext k
      rw [zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero n (seqY_bounds k).1, sub_ne_zero.mpr (seqY_bounds k).2.1]; ring
    rw [heq]
    have hinv : Filter.Tendsto (fun k : ℕ ↦ -(seqY k ^ n)⁻¹) Filter.atTop (nhds (-1 : ℂ)) := by
      simpa using ((seqY_tendsto.pow n).inv₀ (by norm_num)).neg
    simpa using hinv.mul (hnat n)

private lemma summable_int_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℤ ↦ r ^ m.natAbs :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa using summable_geometric_of_lt_one hr0 hr1,
      by simpa using summable_geometric_of_lt_one hr0 hr1⟩

private lemma tendsto_bilateral_slope_seqY {c : ℤ → ℂ} {b : ℤ → ℝ} (hb : Summable b)
    (hcb : ∀ m : ℤ, (m.natAbs : ℝ) * (2 : ℝ) ^ m.natAbs * ‖c m‖ ≤ b m) :
    Filter.Tendsto (fun k : ℕ ↦ ∑' m : ℤ, c m * ((seqY k ^ m - 1) / (seqY k - 1)))
      Filter.atTop (nhds (∑' m : ℤ, (m : ℂ) * c m)) := by
  refine tendsto_tsum_of_dominated_convergence hb (fun m ↦ ?_)
    (Filter.Eventually.of_forall fun k m ↦ ?_)
  · simpa [mul_comm] using tendsto_const_nhds.mul (tendsto_zpow_slope_seqY m)
  · obtain ⟨hy0, hy1, hyl, hyu⟩ := seqY_bounds k
    rw [norm_mul, mul_comm ‖c m‖]
    exact (mul_le_mul_of_nonneg_right (norm_zpow_sub_one_div_le hy0 hy1 hyl hyu m)
      (norm_nonneg _)).trans (hcb m)

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (a := (2 : ℝ)) (n := n) (by norm_num)]

private lemma natAbs_le_tri_add_one (m : ℤ) : (m.natAbs : ℤ) ≤ m * (m - 1) / 2 + 1 := by
  obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
  rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rw [Int.natAbs_natCast]
    rcases m with _ | _ | _ | r <;> push_cast at hk ⊢ <;> nlinarith
  · have : (m.natAbs : ℤ) = -m := by omega
    rw [this]; nlinarith

private lemma natAbs_le_two_sq_sub (r : ℤ) : (r.natAbs : ℤ) ≤ 2 * r ^ 2 - r := by
  rcases le_or_gt 0 r with hr | hr
  · lift r to ℕ using hr
    rw [Int.natAbs_natCast]
    rcases r with _ | k
    · simp
    · push_cast; nlinarith
  · have : (r.natAbs : ℤ) = -r := by omega
    rw [this]; nlinarith

private lemma jTheta_neg_quartic_term {z y : ℂ} (hz0 : z ≠ 0) (r : ℤ) :
    (-1 : ℂ) ^ r * (z ^ 4) ^ (r * (r - 1) / 2) * (-z * y) ^ r = z ^ (2 * r ^ 2 - r) * y ^ r := by
  have hexp : 4 * (r * (r - 1) / 2) = 2 * r ^ 2 - 2 * r := by
    obtain ⟨k, hk⟩ := two_dvd_mul_sub_one r
    have h1 : 4 * (r * (r - 1) / 2) = 2 * (2 * k) := by
      rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]; ring
    linarith
  have hq4 : (z ^ 4) ^ (r * (r - 1) / 2) = z ^ (2 * r ^ 2 - 2 * r) := by
    rw [← zpow_natCast z 4, ← zpow_mul, show ((4 : ℕ) : ℤ) = 4 by rfl, hexp]
  have hpow : (-z * y) ^ r = (-1 : ℂ) ^ r * z ^ r * y ^ r := by
    rw [show (-z * y : ℂ) = (-1) * z * y by ring, mul_zpow, mul_zpow]
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_zpow]; norm_num
  rw [hq4, hpow]
  calc (-1 : ℂ) ^ r * z ^ (2 * r ^ 2 - 2 * r) * ((-1 : ℂ) ^ r * z ^ r * y ^ r)
      = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (z ^ (2 * r ^ 2 - 2 * r) * z ^ r) * y ^ r := by ring
    _ = z ^ (2 * r ^ 2 - r) * y ^ r := by
        rw [hsign, one_mul, ← zpow_add₀ hz0]; congr 2; ring

private lemma norm_zpow_tri_le {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (m : ℤ) :
    ‖z‖ ^ (m * (m - 1) / 2) ≤ ‖z‖⁻¹ * ‖z‖ ^ m.natAbs := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h1 : ‖z‖ ^ (m * (m - 1) / 2 + 1) ≤ ‖z‖ ^ (m.natAbs : ℤ) :=
    (zpow_right_strictAnti₀ hzp hz1).antitone (natAbs_le_tri_add_one m)
  rw [zpow_add₀ hzp.ne', zpow_one, zpow_natCast] at h1
  calc ‖z‖ ^ (m * (m - 1) / 2) = ‖z‖⁻¹ * (‖z‖ ^ (m * (m - 1) / 2) * ‖z‖) := by field_simp [hzp.ne']
    _ ≤ ‖z‖⁻¹ * ‖z‖ ^ m.natAbs := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma natAbs_mul_two_pow_le (m : ℤ) :
    (m.natAbs : ℝ) * (2 : ℝ) ^ m.natAbs ≤ (4 : ℝ) ^ m.natAbs := by
  calc (m.natAbs : ℝ) * (2 : ℝ) ^ m.natAbs
      ≤ (2 : ℝ) ^ m.natAbs * (2 : ℝ) ^ m.natAbs :=
        mul_le_mul_of_nonneg_right (nat_le_two_pow m.natAbs) (by positivity)
    _ = (4 : ℝ) ^ m.natAbs := by rw [← mul_pow]; norm_num

private lemma tsum_jTheta_deriv_at_one {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * (m : ℂ) * z ^ (m * (m - 1) / 2)) =
      -(TauCeti.qPochhammerInf z z ^ 3) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have h4z : 4 * ‖z‖ < 1 := by linarith
  let c : ℤ → ℂ := fun m ↦ (-1 : ℂ) ^ m * z ^ (m * (m - 1) / 2)
  let b : ℤ → ℝ := fun m ↦ ‖z‖⁻¹ * (4 * ‖z‖) ^ m.natAbs
  have hb : Summable b := (summable_int_pow_natAbs (by positivity) h4z).mul_left ‖z‖⁻¹
  have hcb : ∀ m : ℤ, (m.natAbs : ℝ) * (2 : ℝ) ^ m.natAbs * ‖c m‖ ≤ b m := fun m ↦ by
    have hcm : ‖c m‖ = ‖z‖ ^ (m * (m - 1) / 2) := by simp [c, norm_zpow]
    dsimp [b]; rw [hcm, mul_pow]
    calc (m.natAbs : ℝ) * (2 : ℝ) ^ m.natAbs * ‖z‖ ^ (m * (m - 1) / 2)
        ≤ (4 : ℝ) ^ m.natAbs * (‖z‖⁻¹ * ‖z‖ ^ m.natAbs) :=
          mul_le_mul (natAbs_mul_two_pow_le m) (norm_zpow_tri_le hz0 hz1 m)
            (by positivity) (by positivity)
      _ = ‖z‖⁻¹ * ((4 : ℝ) ^ m.natAbs * ‖z‖ ^ m.natAbs) := by ring
  have hL := tendsto_bilateral_slope_seqY hb hcb
  have hL_eq : (fun k : ℕ ↦ ∑' m : ℤ, c m * ((seqY k ^ m - 1) / (seqY k - 1))) =
      fun k : ℕ ↦ jTheta (seqY k) z / (seqY k - 1) := by
    ext k
    have hs1 := jTheta_summable hz1 (seqY_bounds k).1
    have hs2 := jTheta_summable hz1 one_ne_zero
    have h1 : jTheta (seqY k) z - jTheta 1 z = ∑' m : ℤ, c m * (seqY k ^ m - 1) := by
      rw [jTheta_def, jTheta_def, ← hs1.tsum_sub hs2]
      exact tsum_congr fun m ↦ by simp only [one_zpow, mul_one]; dsimp [c]; ring
    rw [jTheta_one hz1, sub_zero] at h1
    rw [h1, ← tsum_div_const]; exact tsum_congr fun m ↦ by ring
  have hR : Filter.Tendsto (fun k : ℕ ↦ jTheta (seqY k) z / (seqY k - 1)) Filter.atTop
      (nhds (-(TauCeti.qPochhammerInf z z ^ 3))) := by
    have hcont : Continuous (fun a : ℂ ↦ TauCeti.qPochhammerInf a z) :=
      (TauCeti.differentiable_qPochhammerInf_left hz1).continuous
    have heq : (fun k : ℕ ↦ jTheta (seqY k) z / (seqY k - 1)) =
        fun k : ℕ ↦ -(TauCeti.qPochhammerInf z z * TauCeti.qPochhammerInf (seqY k * z) z *
          TauCeti.qPochhammerInf (z / seqY k) z) := by
      ext k
      rw [jTheta_eq_qPochhammerInf hz1 (seqY_bounds k).1,
        TauCeti.qPochhammerInf_eq_mul_shift (a := seqY k) hz1]
      field_simp [sub_ne_zero.mpr (seqY_bounds k).2.1]; ring
    rw [heq]
    have hlim : Filter.Tendsto
        (fun k : ℕ ↦ -(TauCeti.qPochhammerInf z z * TauCeti.qPochhammerInf (seqY k * z) z *
          TauCeti.qPochhammerInf (z / seqY k) z)) Filter.atTop
        (nhds (-(TauCeti.qPochhammerInf z z * TauCeti.qPochhammerInf (1 * z) z *
          TauCeti.qPochhammerInf (z / 1) z))) :=
      ((tendsto_const_nhds.mul ((hcont.tendsto _).comp (seqY_tendsto.mul tendsto_const_nhds))).mul
        ((hcont.tendsto _).comp (tendsto_const_nhds.div seqY_tendsto one_ne_zero))).neg
    simpa only [one_mul, div_one, pow_three, mul_assoc] using hlim
  rw [hL_eq] at hL; rw [← tendsto_nhds_unique hL hR]
  exact tsum_congr fun m ↦ by dsimp [c]; ring

private lemma tsum_quartic_deriv_relation {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) :
    4 * (∑' r : ℤ, (r : ℂ) * z ^ (2 * r ^ 2 - r)) =
      TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 2 / TauCeti.qPochhammerInf z z -
        TauCeti.qPochhammerInf z z ^ 3 := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h4z : 4 * ‖z‖ < 1 := by linarith
  have hmn_le : ∀ m : ℤ, ‖(m : ℂ)‖ ≤ (4 : ℝ) ^ m.natAbs := fun m ↦ by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    exact (nat_le_two_pow m.natAbs).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m.natAbs)
  have hsum_m : Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * (m : ℂ) * z ^ (m * (m - 1) / 2) := by
    refine Summable.of_norm_bounded ((summable_int_pow_natAbs (by positivity) h4z).mul_left ‖z‖⁻¹)
      fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, mul_pow]
    calc ‖(m : ℂ)‖ * ‖z‖ ^ (m * (m - 1) / 2)
        ≤ (4 : ℝ) ^ m.natAbs * (‖z‖⁻¹ * ‖z‖ ^ m.natAbs) :=
          mul_le_mul (hmn_le m) (norm_zpow_tri_le hz0 hz1 m) (by positivity) (by positivity)
      _ = ‖z‖⁻¹ * ((4 : ℝ) ^ m.natAbs * ‖z‖ ^ m.natAbs) := by ring
  let e : ℤ × Bool ≃ ℤ :=
    { toFun := fun p ↦ if p.2 then 2 * p.1 + 1 else 2 * p.1
      invFun := fun n ↦ (n / 2, n % 2 = 1)
      left_inv := fun ⟨r, b⟩ ↦ by rcases b with _ | _ <;> simp; omega
      right_inv := fun n ↦ by by_cases h : n % 2 = 1 <;> simp [h] <;> omega }
  have he_sum : Summable fun p : ℤ × Bool ↦
      (-1 : ℂ) ^ (e p) * (e p : ℂ) * z ^ (e p * (e p - 1) / 2) := e.summable_iff.mpr hsum_m
  have hsum_r_base : Summable fun r : ℤ ↦ z ^ (2 * r ^ 2 - r) :=
    Summable.of_norm_bounded (summable_int_pow_natAbs (norm_nonneg z) hz1) fun r ↦ by
      rw [norm_zpow]
      simpa only [zpow_natCast] using
        (zpow_right_strictAnti₀ hzp hz1).antitone (natAbs_le_two_sq_sub r)
  have hsum_r_lin : Summable fun r : ℤ ↦ (r : ℂ) * z ^ (2 * r ^ 2 - r) :=
    Summable.of_norm_bounded (summable_int_pow_natAbs (by positivity) h4z) fun r ↦ by
      rw [norm_mul, norm_zpow, mul_pow]
      exact mul_le_mul (hmn_le r)
        (by simpa only [zpow_natCast] using
          (zpow_right_strictAnti₀ hzp hz1).antitone (natAbs_le_two_sq_sub r))
        (by positivity) (by positivity)
  have hsum_ev : Summable fun r : ℤ ↦ (2 * (r : ℂ)) * z ^ (2 * r ^ 2 - r) := by
    simpa [mul_assoc] using hsum_r_lin.mul_left (2 : ℂ)
  have hsum_od2 : Summable fun r : ℤ ↦ (2 * (r : ℂ) - 1) * z ^ (2 * r ^ 2 - r) :=
    ((hsum_r_lin.mul_left (2 : ℂ)).sub hsum_r_base).congr fun r ↦ by ring
  have hsum_od : Summable fun r : ℤ ↦ -(2 * (r : ℂ) + 1) * z ^ (2 * r ^ 2 + r) := by
    refine (hsum_od2.comp_injective neg_injective).congr fun r ↦ ?_
    simp only [Function.comp_def, Int.cast_neg]
    rw [show 2 * (-r) ^ 2 - (-r) = 2 * r ^ 2 + r by ring]; ring
  have hsplit : (∑' m : ℤ, (-1 : ℂ) ^ m * (m : ℂ) * z ^ (m * (m - 1) / 2)) =
      (∑' r : ℤ, (2 * (r : ℂ)) * z ^ (2 * r ^ 2 - r)) +
        ∑' r : ℤ, -(2 * (r : ℂ) + 1) * z ^ (2 * r ^ 2 + r) := by
    rw [← e.tsum_eq, he_sum.tsum_prod, ← hsum_ev.tsum_add hsum_od]
    refine tsum_congr fun r ↦ ?_
    rw [tsum_fintype, Fintype.sum_bool]; dsimp [e]
    have he1 : (2 * r) * (2 * r - 1) / 2 = 2 * r ^ 2 - r := by
      rw [show (2 * r) * (2 * r - 1) = 2 * (2 * r ^ 2 - r) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have he2 : (2 * r + 1) * (2 * r + 1 - 1) / 2 = 2 * r ^ 2 + r := by
      rw [show (2 * r + 1) * (2 * r + 1 - 1) = 2 * (2 * r ^ 2 + r) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
    have hs_ev : (-1 : ℂ) ^ (2 * r) = 1 := by
      rw [zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    have hs_od : (-1 : ℂ) ^ (2 * r + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_one, hs_ev]; norm_num
    rw [he1, he2, hs_ev, hs_od]; push_cast; ring
  have hodd_flip : (∑' r : ℤ, -(2 * (r : ℂ) + 1) * z ^ (2 * r ^ 2 + r)) =
      ∑' r : ℤ, (2 * (r : ℂ) - 1) * z ^ (2 * r ^ 2 - r) := by
    rw [← tsum_int_neg]
    refine tsum_congr fun r ↦ ?_
    rw [show 2 * (-r) ^ 2 + (-r) = 2 * r ^ 2 - r by ring]; push_cast; ring
  have hcomb : (∑' m : ℤ, (-1 : ℂ) ^ m * (m : ℂ) * z ^ (m * (m - 1) / 2)) =
      4 * (∑' r : ℤ, (r : ℂ) * z ^ (2 * r ^ 2 - r)) - ∑' r : ℤ, z ^ (2 * r ^ 2 - r) := by
    rw [hsplit, hodd_flip, ← tsum_mul_left, ← (hsum_r_lin.mul_left 4).tsum_sub hsum_r_base,
      ← hsum_ev.tsum_add hsum_od2]
    refine tsum_congr fun r ↦ ?_; ring
  have hh1 : (∑' r : ℤ, z ^ (2 * r ^ 2 - r)) =
      TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 2 / TauCeti.qPochhammerInf z z := by
    rw [← jTheta_neg_q_quartic hz0 hz1, jTheta_def]
    refine tsum_congr fun r ↦ ?_
    simpa only [mul_one, one_zpow] using (jTheta_neg_quartic_term (y := 1) hz0 r).symm
  linear_combination tsum_jTheta_deriv_at_one hz0 hz - hcomb + hh1

private lemma tsum_appellLerchA3_punctured_at_one {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) :
    (∑' n : ℤ, if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * z ^ (3 * n * (n + 1) / 2) / (1 - z ^ n)) =
      1 - TauCeti.qPochhammerInf z z := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hsum : Summable fun n : ℤ ↦
      if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * z ^ (3 * n * (n + 1) / 2) / (1 - z ^ n) := by
    have h0 := (appellLerchA3_summable hz0 hz1 (x := (0 : ℂ)) (by simp)).norm.div_const (1 / 2)
    refine Summable.of_norm_bounded h0 fun n ↦ ?_
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, norm_zero]; positivity
    · simp only [hn, ↓reduceIte, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
        one_mul, zero_mul, sub_zero, div_one]
      have hd : (1 / 2 : ℝ) ≤ ‖1 - z ^ n‖ := by
        simpa using uniform_denom_bound (w := (1 : ℂ)) hz0 hz (by simp) (by norm_num) hn
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
  rw [tsum_int_eq_zero_add_nat_pair _ hsum]
  simp only [↓reduceIte, zero_add]
  have hsum_pent : Summable fun m : ℤ ↦ (-1 : ℂ) ^ m * z ^ (m * (3 * m - 1) / 2) := by
    refine (jTheta_summable (norm_pow_lt_one_w2 hz1 (m := 3) (by decide)) hz0).congr fun m ↦ ?_
    obtain ⟨k, hk⟩ := two_dvd_mul_sub_one m
    have hexp : m * (3 * m - 1) / 2 = 3 * (m * (m - 1) / 2) + m := by
      have ha : m * (3 * m - 1) = 2 * (3 * k + m) := by
        have : m * (3 * m - 1) = 3 * (m * (m - 1)) + 2 * m := by ring
        rw [this, hk]; ring
      rw [ha, hk, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hexp, zpow_add₀ hz0, ← zpow_natCast z 3, ← zpow_mul, show ((3 : ℕ) : ℤ) = 3 by rfl]; ring
  have hpent : TauCeti.qPochhammerInf z z =
      1 + ∑' r : ℕ, ((-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
          z ^ (((r + 1 : ℕ) : ℤ) * (3 * ((r + 1 : ℕ) : ℤ) - 1) / 2) +
        (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) *
          z ^ ((-((r + 1 : ℕ) : ℤ)) * (3 * (-((r + 1 : ℕ) : ℤ)) - 1) / 2)) := by
    rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hz1,
      tsum_int_eq_zero_add_nat_pair _ hsum_pent]
    simp
  rw [hpent, sub_add_cancel_left, ← tsum_neg]
  refine tsum_congr fun r ↦ ?_
  have hr1 : ((r + 1 : ℕ) : ℤ) ≠ 0 := by omega
  have hr2 : -((r + 1 : ℕ) : ℤ) ≠ 0 := by omega
  simp only [hr1, hr2, ↓reduceIte, neg_one_zpow_neg]
  set m : ℤ := ((r + 1 : ℕ) : ℤ)
  obtain ⟨k, hk⟩ := two_dvd_mul_add_one (r : ℤ)
  have hm_pent : m * (3 * m - 1) = 2 * (3 * k + m) := by
    have : m * (3 * m - 1) = 3 * ((r : ℤ) * ((r : ℤ) + 1)) + 2 * m := by dsimp [m]; ring
    rw [this, hk]; ring
  have he1 : 3 * m * (m + 1) / 2 = m * (3 * m - 1) / 2 + 2 * m := by
    have h1 : 3 * m * (m + 1) = 2 * (3 * k + 3 * m) := by
      rw [show 3 * m * (m + 1) = 3 * ((r : ℤ) * ((r : ℤ) + 1)) + 6 * m by dsimp [m]; ring, hk]; ring
    rw [h1, hm_pent, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]; ring
  have he2 : 3 * (-m) * (-m + 1) / 2 + m = m * (3 * m - 1) / 2 := by
    have h1 : 3 * (-m) * (-m + 1) = 2 * (3 * k) := by
      rw [show 3 * (-m) * (-m + 1) = 3 * ((r : ℤ) * ((r : ℤ) + 1)) by dsimp [m]; ring, hk]; ring
    rw [h1, hm_pent, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have he3 : (-m) * (3 * (-m) - 1) / 2 = m * (3 * m - 1) / 2 + m := by
    have h1 : (-m) * (3 * (-m) - 1) = 2 * (3 * k + 2 * m) := by
      rw [show (-m) * (3 * (-m) - 1) = 3 * ((r : ℤ) * ((r : ℤ) + 1)) + 4 * m by dsimp [m]; ring,
        hk]; ring
    rw [h1, hm_pent, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]; ring
  have hzm_ne : 1 - z ^ m ≠ 0 := one_sub_zpow_ne_zero_w2 hz0 hz1 hr1
  have hz2m : z ^ (2 * m) = z ^ m * z ^ m := by rw [← zpow_add₀ hz0]; congr 1; ring
  have hinv_den : 1 - z ^ (-m) = -(1 - z ^ m) / z ^ m := by
    rw [zpow_neg]; field_simp [zpow_ne_zero m hz0]; ring
  have hpow2 : z ^ (3 * (-m) * (-m + 1) / 2) = z ^ (m * (3 * m - 1) / 2) / z ^ m := by
    rw [← zpow_sub₀ hz0, show m * (3 * m - 1) / 2 - m = 3 * (-m) * (-m + 1) / 2 by omega]
  rw [he1, he3, hpow2, hinv_den, zpow_add₀ hz0, zpow_add₀ hz0, hz2m]
  field_simp [hzm_ne, zpow_ne_zero m hz0]; ring

private lemma watson_W2_lhs_limit {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) :
    Filter.Tendsto
      (fun k : ℕ ↦ appellLerchF (seqY k) z - 2 / (TauCeti.qPochhammerInf z z * (1 - seqY k)))
      Filter.atTop
      (nhds (1 / (2 * TauCeti.qPochhammerInf z z) -
        (1 / 2) * ((mockThetaF ℂ).evalAt z + 4 * (mockThetaPsi ℂ).evalAt (-z)))) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz4_0 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz0
  have hz4_1 : ‖z ^ 4‖ < 1 := norm_pow_lt_one_w2 hz1 (by omega)
  have hp1 : TauCeti.qPochhammerInf z z ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1
  have hsum_A0 : Summable fun n : ℤ ↦ ‖z‖ ^ (3 * n * (n + 1) / 2) / (1 / 2 : ℝ) :=
    ((appellLerchA3_summable hz0 hz1 (x := (0 : ℂ)) (by simp)).norm.div_const (1 / 2)).congr
      fun n ↦ by simp
  have hsum_A4 : Summable fun n : ℤ ↦ ‖z ^ 4‖ ^ (3 * n * (n + 1) / 2) / (1 / 2 : ℝ) :=
    ((appellLerchA3_summable hz4_0 hz4_1 (x := (0 : ℂ)) (by simp)).norm.div_const (1 / 2)).congr
      fun n ↦ by simp
  have hden_pos : ∀ k : ℕ, ∀ n : ℤ, n ≠ 0 → (1 / 2 : ℝ) ≤ ‖1 - seqX k * z ^ n‖ := fun k n hn ↦
    uniform_denom_bound hz0 hz (seqX_bounds k).2.2.1 (by linarith [(seqX_bounds k).2.2.2]) hn
  have hden_neg : ∀ k : ℕ, ∀ n : ℤ, (1 / 2 : ℝ) ≤ ‖1 - (-seqX k) * z ^ n‖ := fun k n ↦ by
    by_cases hn : n = 0
    · subst hn
      have hre : seqX k = Complex.ofReal (1 + 1 / ((k : ℝ) + 100)) := by simp [seqX]
      rw [zpow_zero, mul_one, sub_neg_eq_add, hre]
      have h2 : (1 : ℂ) + Complex.ofReal (1 + 1 / ((k : ℝ) + 100)) =
          Complex.ofReal (2 + 1 / ((k : ℝ) + 100)) := by push_cast; ring
      rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 100) by positivity]
    · exact uniform_denom_bound hz0 hz (by rw [norm_neg]; exact (seqX_bounds k).2.2.1)
        (by rw [norm_neg]; linarith [(seqX_bounds k).2.2.2]) hn
  have hden_M : ∀ k : ℕ, ∀ m : ℤ, (1 / 2 : ℝ) ≤ ‖1 - (-z * seqY k) * (z ^ 4) ^ m‖ := fun k m ↦ by
    have heq : (-z * seqY k) * (z ^ 4) ^ m = (-seqY k) * z ^ (4 * m + 1) := by
      rw [← zpow_natCast z 4, ← zpow_mul, show ((4 : ℕ) : ℤ) * m = 4 * m by rfl,
        zpow_add₀ hz0, zpow_one]; ring
    rw [heq]
    exact uniform_denom_bound hz0 hz (by rw [norm_neg]; exact (seqY_bounds k).2.2.1)
      (by rw [norm_neg]; exact (seqY_bounds k).2.2.2) (by omega)
  have hlim1 : Filter.Tendsto
      (fun k : ℕ ↦ ∑' n : ℤ,
        if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ n * z ^ (3 * n * (n + 1) / 2) / (1 - seqX k * z ^ n))
      Filter.atTop (nhds (1 - TauCeti.qPochhammerInf z z)) := by
    rw [← tsum_appellLerchA3_punctured_at_one hz0 hz]
    refine tendsto_tsum_of_dominated_convergence hsum_A0 (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hden : Filter.Tendsto (fun k : ℕ ↦ 1 - seqX k * z ^ n) Filter.atTop
            (nhds (1 - z ^ n)) := by
          simpa only [one_mul] using
            (tendsto_const_nhds (x := (1 : ℂ))).sub (seqX_tendsto.mul tendsto_const_nhds)
        exact tendsto_const_nhds.div hden (one_sub_zpow_ne_zero_w2 hz0 hz1 hn)
    · by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, norm_zero]; positivity
      · simp only [hn, ↓reduceIte, norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
          one_mul]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (hden_pos k n hn)
  have hlim2 : Filter.Tendsto (fun k : ℕ ↦ appellLerchM3 (-seqX k) z) Filter.atTop
      (nhds (appellLerchM3 (-1) z)) := by
    simp only [appellLerchM3_def, appellLerchA3_def]
    refine (tendsto_tsum_of_dominated_convergence hsum_A0 (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)).div_const _
    · refine tendsto_const_nhds.div
        (tendsto_const_nhds.sub (seqX_tendsto.neg.mul tendsto_const_nhds)) ?_
      by_cases hn : n = 0
      · subst hn; norm_num
      · simpa [neg_mul, sub_neg_eq_add] using one_add_zpow_ne_zero_w2 hz0 hz1 hn
    · simp only [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (hden_neg k n)
  have hlim3 : Filter.Tendsto (fun k : ℕ ↦ appellLerchM3 (-z * seqY k) (z ^ 4)) Filter.atTop
      (nhds (appellLerchM3 (-z) (z ^ 4))) := by
    simp only [appellLerchM3_def, appellLerchA3_def]
    refine (tendsto_tsum_of_dominated_convergence hsum_A4 (fun m ↦ ?_)
      (Filter.Eventually.of_forall fun k m ↦ ?_)).div_const _
    · have hden : Filter.Tendsto (fun k : ℕ ↦ 1 - -z * seqY k * (z ^ 4) ^ m) Filter.atTop
          (nhds (1 - -z * (z ^ 4) ^ m)) := by
        simpa only [mul_one] using (tendsto_const_nhds (x := (1 : ℂ))).sub
          (((tendsto_const_nhds (x := -z)).mul seqY_tendsto).mul tendsto_const_nhds)
      refine tendsto_const_nhds.div hden ?_
      have heq : 1 - -z * (z ^ 4) ^ m = 1 + z ^ (4 * m + 1) := by
        rw [neg_mul, sub_neg_eq_add, ← zpow_natCast z 4, ← zpow_mul,
          show ((4 : ℕ) : ℤ) * m = 4 * m by rfl, ← zpow_one_add₀ hz0]; congr 2; ring
      rw [heq]; exact one_add_zpow_ne_zero_w2 hz0 hz1 (by omega)
    · simp only [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (hden_M k m)
  have hlim0 : Filter.Tendsto
      (fun k : ℕ ↦ -1 / (TauCeti.qPochhammerInf z z * (1 + seqX k)))
      Filter.atTop (nhds (-1 / (2 * TauCeti.qPochhammerInf z z))) := by
    have hden : Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammerInf z z * (1 + seqX k)) Filter.atTop
        (nhds (2 * TauCeti.qPochhammerInf z z)) := by
      simpa only [show TauCeti.qPochhammerInf z z * (1 + 1) = 2 * TauCeti.qPochhammerInf z z by
        ring] using (tendsto_const_nhds (x := TauCeti.qPochhammerInf z z)).mul
          ((tendsto_const_nhds (x := (1 : ℂ))).add seqX_tendsto)
    exact tendsto_const_nhds.div hden (mul_ne_zero (by norm_num) hp1)
  have heq : (fun k : ℕ ↦ appellLerchF (seqY k) z -
        2 / (TauCeti.qPochhammerInf z z * (1 - seqY k))) =
      fun k : ℕ ↦ -1 / (TauCeti.qPochhammerInf z z * (1 + seqX k)) +
        (∑' n : ℤ, if n = 0 then (0 : ℂ) else
            (-1 : ℂ) ^ n * z ^ (3 * n * (n + 1) / 2) / (1 - seqX k * z ^ n)) /
          TauCeti.qPochhammerInf z z +
        appellLerchM3 (-seqX k) z + 2 * z * appellLerchM3 (-z * seqY k) (z ^ 4) := by
    ext k
    have hE_ne : ∀ n : ℤ, 1 - seqX k ^ 2 * z ^ (2 * n) ≠ 0 := fun n ↦ by
      rw [← seqY]
      by_cases hn : n = 0
      · subst hn; simpa only [mul_zero, zpow_zero, mul_one] using
          sub_ne_zero.mpr (seqY_bounds k).2.1.symm
      · exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (uniform_denom_bound hz0 hz (seqY_bounds k).2.2.1 (seqY_bounds k).2.2.2 (by omega)))
    have hx_ne : ∀ n : ℤ, 1 - seqX k * z ^ n ≠ 0 := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simpa only [zpow_zero, mul_one] using sub_ne_zero.mpr (seqX_bounds k).2.1.symm
      · exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hden_pos k n hn))
    have hsplit : appellLerchA3 (seqX k) z =
        1 / (1 - seqX k) + ∑' n : ℤ, if n = 0 then (0 : ℂ) else
          (-1 : ℂ) ^ n * z ^ (3 * n * (n + 1) / 2) / (1 - seqX k * z ^ n) := by
      simpa [appellLerchA3_def] using (appellLerchA3_summable hz0 hz1 hx_ne).tsum_eq_add_tsum_ite 0
    have h1px : 1 + seqX k ≠ 0 := by
      have h := hden_neg k 0; simp only [zpow_zero, mul_one, sub_neg_eq_add] at h
      exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le h)
    have h1y : 1 - seqX k ^ 2 ≠ 0 := by rw [← seqY]; exact sub_ne_zero.mpr (seqY_bounds k).2.1.symm
    have hsub : 1 / (1 - seqX k) / TauCeti.qPochhammerInf z z -
        2 / (TauCeti.qPochhammerInf z z * (1 - seqX k ^ 2)) =
        -1 / (TauCeti.qPochhammerInf z z * (1 + seqX k)) := by
      field_simp [hp1, sub_ne_zero.mpr (seqX_bounds k).2.1.symm, h1px, h1y]; ring
    rw [appellLerchF_def, seqY, ← appellLerchM3_add_neg hz0 hz1 hE_ne, appellLerchM3_def,
      hsplit, add_div]
    linear_combination hsub
  rw [heq]
  have hval : -1 / (2 * TauCeti.qPochhammerInf z z) +
        (1 - TauCeti.qPochhammerInf z z) / TauCeti.qPochhammerInf z z +
        appellLerchM3 (-1) z + 2 * z * appellLerchM3 (-z) (z ^ 4) =
      1 / (2 * TauCeti.qPochhammerInf z z) -
        (1 / 2) * ((mockThetaF ℂ).evalAt z + 4 * (mockThetaPsi ℂ).evalAt (-z)) := by
    rw [evalAt_mockThetaF_eq_appellLerchM3 hz0 hz, evalAt_mockThetaPsi_neg_eq_appellLerchM3 hz0 hz]
    field_simp [hp1]; ring
  rw [← hval]
  exact ((hlim0.add (hlim1.div_const _)).add hlim2).add (tendsto_const_nhds.mul hlim3)

private lemma watson_W2_rhs_limit {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 32) :
    Filter.Tendsto
      (fun k : ℕ ↦ appellLerchF (seqY k) z - 2 / (TauCeti.qPochhammerInf z z * (1 - seqY k)))
      Filter.atTop
      (nhds (1 / (2 * TauCeti.qPochhammerInf z z) -
        (1 / 2) *
          (TauCeti.qPochhammerInf z z ^ 3 / TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 2))) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz2_1 : ‖z ^ 2‖ < 1 := norm_pow_lt_one_w2 hz1 (by omega)
  have hz4_1 : ‖z ^ 4‖ < 1 := norm_pow_lt_one_w2 hz1 (by omega)
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h4z : 4 * ‖z‖ < 1 := by linarith
  have hp1 : TauCeti.qPochhammerInf z z ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1
  have hp2 : TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz2_1 hz2_1
  let g : ℂ → ℂ := fun y ↦
    TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * TauCeti.qPochhammerInf (y * z ^ 2) (z ^ 2) *
      TauCeti.qPochhammerInf (z ^ 2 / y) (z ^ 2)
  let h : ℂ → ℂ := fun y ↦ jTheta (-z * y) (z ^ 4)
  have hg1 : g 1 = TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 3 := by
    dsimp [g]; rw [one_mul, div_one]; ring
  have hh1 : h 1 = TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 2 / TauCeti.qPochhammerInf z z := by
    dsimp [h]; rw [mul_one, jTheta_neg_q_quartic hz0 hz1]
  have hg_diff : DifferentiableAt ℂ g 1 := by
    have hqp := TauCeti.differentiable_qPochhammerInf_left hz2_1
    exact ((differentiableAt_const _).mul
      ((hqp _).comp 1 (differentiableAt_id.mul (differentiableAt_const _)))).mul
      ((hqp _).comp 1 ((differentiableAt_const _).div differentiableAt_id one_ne_zero))
  have hg_deriv : deriv g 1 = 0 := by
    have hcomp : HasDerivAt (fun y ↦ g y⁻¹) (deriv g 1 * (-1)) 1 := by
      have hinv : HasDerivAt (fun y : ℂ ↦ y⁻¹) (-1) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)
      have hg1d : HasDerivAt g (deriv g 1) (1⁻¹ : ℂ) := by simpa using hg_diff.hasDerivAt
      simpa only [Function.comp_def] using hg1d.comp 1 hinv
    have hev : (fun y ↦ g y⁻¹) =ᶠ[nhds 1] g := by
      filter_upwards [isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with y hy
      dsimp [g]
      rw [show y⁻¹ * z ^ 2 = z ^ 2 / y by field_simp [hy],
        show z ^ 2 / y⁻¹ = y * z ^ 2 by field_simp [hy]]; ring
    have huniq := (hcomp.congr_of_eventuallyEq hev.symm).unique hg_diff.hasDerivAt
    linear_combination -(huniq / 2)
  have hg_slope : Filter.Tendsto (fun k : ℕ ↦ (g 1 - g (seqY k)) / (1 - seqY k)) Filter.atTop
      (nhds 0) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (hg_deriv ▸ hg_diff.hasDerivAt)
    have hty : Filter.Tendsto seqY Filter.atTop (nhdsWithin 1 {1}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ seqY_tendsto
        (Filter.Eventually.of_forall fun k ↦ (seqY_bounds k).2.1)
    refine (hs.comp hty).congr fun k ↦ ?_
    simp only [Function.comp_def, slope_def_field]
    field_simp [sub_ne_zero.mpr (seqY_bounds k).2.1, sub_ne_zero.mpr (seqY_bounds k).2.1.symm]; ring
  have hh_slope : Filter.Tendsto (fun k : ℕ ↦ (h 1 - h (seqY k)) / (1 - seqY k)) Filter.atTop
      (nhds (∑' r : ℤ, (r : ℂ) * z ^ (2 * r ^ 2 - r))) := by
    let c : ℤ → ℂ := fun r ↦ z ^ (2 * r ^ 2 - r)
    let b : ℤ → ℝ := fun r ↦ (4 * ‖z‖) ^ r.natAbs
    have hb : Summable b := summable_int_pow_natAbs (by positivity) h4z
    have hcb : ∀ r : ℤ, (r.natAbs : ℝ) * (2 : ℝ) ^ r.natAbs * ‖c r‖ ≤ b r := fun r ↦ by
      have hz_le : ‖c r‖ ≤ ‖z‖ ^ r.natAbs := by
        dsimp [c]; rw [norm_zpow]
        simpa only [zpow_natCast] using
          (zpow_right_strictAnti₀ hzp hz1).antitone (natAbs_le_two_sq_sub r)
      dsimp [b]; rw [mul_pow]
      exact mul_le_mul (natAbs_mul_two_pow_le r) hz_le (norm_nonneg _) (by positivity)
    have hterm_h : ∀ y : ℂ, h y = ∑' r : ℤ, c r * y ^ r := fun y ↦ by
      dsimp [h, c]; rw [jTheta_def]
      exact tsum_congr fun r ↦ jTheta_neg_quartic_term hz0 r
    refine (tendsto_bilateral_slope_seqY hb hcb).congr fun k ↦ ?_
    have hs1 : Summable fun r : ℤ ↦ c r * seqY k ^ r :=
      (jTheta_summable hz4_1 (mul_ne_zero (neg_ne_zero.mpr hz0) (seqY_bounds k).1)).congr fun r ↦
        jTheta_neg_quartic_term hz0 r
    have hs2 : Summable fun r : ℤ ↦ c r :=
      (jTheta_summable hz4_1 (neg_ne_zero.mpr hz0)).congr fun r ↦ by
        simpa only [mul_one, one_zpow] using jTheta_neg_quartic_term (y := 1) hz0 r
    rw [hterm_h 1, hterm_h (seqY k)]
    simp only [one_zpow, mul_one]
    rw [← hs2.tsum_sub hs1, ← tsum_div_const]
    refine tsum_congr fun r ↦ ?_
    field_simp [sub_ne_zero.mpr (seqY_bounds k).2.1.symm, sub_ne_zero.mpr (seqY_bounds k).2.1]; ring
  have hgk : Filter.Tendsto (fun k ↦ g (seqY k)) Filter.atTop (nhds (g 1)) :=
    hg_diff.continuousAt.tendsto.comp seqY_tendsto
  have hhk : Filter.Tendsto (fun k ↦ h (seqY k)) Filter.atTop (nhds (h 1)) := by
    have hcont : ContinuousAt h 1 := by
      have hqp := (TauCeti.differentiable_qPochhammerInf_left hz4_1).continuous
      have hjt : ContinuousAt (fun a : ℂ ↦ jTheta a (z ^ 4)) (-z * 1) := by
        have hnz : (-z : ℂ) * 1 ≠ 0 := by simp [hz0]
        have h1 : ContinuousAt (fun a : ℂ ↦
            TauCeti.qPochhammerInf (z ^ 4) (z ^ 4) * TauCeti.qPochhammerInf a (z ^ 4) *
              TauCeti.qPochhammerInf (z ^ 4 / a) (z ^ 4)) (-z * 1) :=
          ((continuousAt_const.mul hqp.continuousAt).mul
            (hqp.continuousAt.comp (continuousAt_const.div continuousAt_id hnz)))
        exact h1.congr (by
          filter_upwards [isOpen_compl_singleton.mem_nhds hnz] with a ha
          exact (jTheta_eq_qPochhammerInf hz4_1 ha).symm)
      exact hjt.comp ((continuous_const.mul continuous_id).continuousAt (x := (1 : ℂ)))
    exact hcont.tendsto.comp seqY_tendsto
  have heq : (fun k : ℕ ↦ appellLerchF (seqY k) z -
        2 / (TauCeti.qPochhammerInf z z * (1 - seqY k))) =
      fun k : ℕ ↦
        (2 / (TauCeti.qPochhammerInf z z * g (seqY k) * h (seqY k))) *
          (g 1 * ((h 1 - h (seqY k)) / (1 - seqY k)) +
            h (seqY k) * ((g 1 - g (seqY k)) / (1 - seqY k))) := by
    ext k
    have hyE : ∀ n : ℤ, 1 - seqY k * z ^ (2 * n) ≠ 0 := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simpa only [mul_zero, zpow_zero, mul_one] using
          sub_ne_zero.mpr (seqY_bounds k).2.1.symm
      · exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (uniform_denom_bound hz0 hz (seqY_bounds k).2.2.1 (seqY_bounds k).2.2.2 (by omega)))
    have hyM : ∀ m : ℤ, 1 + z * seqY k * z ^ (4 * m) ≠ 0 := fun m ↦ by
      have heq' : 1 + z * seqY k * z ^ (4 * m) = 1 - (-seqY k) * z ^ (4 * m + 1) := by
        rw [zpow_add₀ hz0, zpow_one]; ring
      rw [heq']
      exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (uniform_denom_bound hz0 hz (by rw [norm_neg]; exact (seqY_bounds k).2.2.1)
          (by rw [norm_neg]; exact (seqY_bounds k).2.2.2) (by omega)))
    have hH1 := appellLerchH1_eq_const hz0 hz1 (seqY_bounds k).1 hyE hyM
    have hT2 : jTheta (seqY k) (z ^ 2) = (1 - seqY k) * g (seqY k) := by
      rw [jTheta_eq_qPochhammerInf hz2_1 (seqY_bounds k).1,
        TauCeti.qPochhammerInf_eq_mul_shift (a := seqY k) hz2_1]; dsimp [g]; ring
    have hg_ne : g (seqY k) ≠ 0 := fun h0 ↦
      jTheta_ne_zero hz2_1 (seqY_bounds k).1 (fun n hn ↦ by
        have := hyE (-n)
        rw [hn, ← zpow_natCast z 2, ← zpow_mul, ← zpow_add₀ hz0] at this; simp at this)
        (by rw [hT2, h0, mul_zero])
    have hh_ne : h (seqY k) ≠ 0 := jTheta_ne_zero hz4_1
      (mul_ne_zero (neg_ne_zero.mpr hz0) (seqY_bounds k).1) fun m hm ↦ by
      have := hyM (-m)
      have h1 : z * seqY k * z ^ (4 * -m) = -((-z * seqY k) * (z ^ 4) ^ (-m)) := by
        rw [← zpow_natCast z 4, ← zpow_mul, show ((4 : ℕ) : ℤ) * -m = 4 * -m by rfl]; ring
      rw [h1, hm, ← zpow_add₀ (pow_ne_zero 4 hz0)] at this; simp at this
    have h1y : 1 - seqY k ≠ 0 := sub_ne_zero.mpr (seqY_bounds k).2.1.symm
    rw [appellLerchH1_def, hT2, show jTheta (-z * seqY k) (z ^ 4) = h (seqY k) from rfl,
      show 2 * TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 5 / TauCeti.qPochhammerInf z z ^ 2 =
        2 * g 1 * h 1 / TauCeti.qPochhammerInf z z by rw [hg1, hh1]; field_simp [hp1]] at hH1
    have hF_eq : appellLerchF (seqY k) z =
        2 * g 1 * h 1 / (TauCeti.qPochhammerInf z z * (1 - seqY k) * g (seqY k) * h (seqY k)) := by
      field_simp [hp1, h1y, hg_ne, hh_ne] at hH1 ⊢; linear_combination hH1
    rw [hF_eq]; field_simp [hp1, h1y, hg_ne, hh_ne]; ring
  rw [heq]
  have hval : (2 / (TauCeti.qPochhammerInf z z * g 1 * h 1)) *
        (g 1 * (∑' r : ℤ, (r : ℂ) * z ^ (2 * r ^ 2 - r)) + h 1 * 0) =
      1 / (2 * TauCeti.qPochhammerInf z z) -
        (1 / 2) *
          (TauCeti.qPochhammerInf z z ^ 3 / TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) ^ 2) := by
    have hrel := tsum_quartic_deriv_relation hz0 hz
    rw [hg1, hh1]; field_simp [hp1, hp2] at hrel ⊢
    linear_combination TauCeti.qPochhammerInf (z ^ 2) (z ^ 2) * hrel
  rw [← hval]
  exact (tendsto_const_nhds.div ((tendsto_const_nhds.mul hgk).mul hhk)
      (mul_ne_zero (mul_ne_zero hp1 (by rw [hg1]; exact pow_ne_zero 3 hp2))
        (by rw [hh1]; exact div_ne_zero (pow_ne_zero 2 hp2) hp1))).mul
    ((tendsto_const_nhds.mul hh_slope).add (hhk.mul hg_slope))

/-- Analytic proof of Watson's second third-order mock theta identity (`\eqref{W2}`) on
$\lVert z \rVert < 1 / 32$. -/
theorem evalAt_watson_W2 {z : ℂ} (hz : ‖z‖ < 1 / 32) :
    (mockThetaF ℂ).evalAt z + 4 * (mockThetaPsi ℂ).evalAt (-z) =
      (pentagonalSeries ℂ).evalAt z ^ 3 * ((pentagonalSeries ℂ).evalAt (z ^ 2) ^ 2)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : ‖(0 : ℂ)‖ < 1 / 32 := by norm_num
    have hF0 : (mockThetaF ℂ).evalAt (0 : ℂ) = 1 := by
      rw [evalAt_mockThetaF h0, tsum_eq_single 0] <;> simp
    have hPsi0 : (mockThetaPsi ℂ).evalAt (0 : ℂ) = 0 := by
      rw [evalAt_mockThetaPsi h0, show (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
        (0 : ℂ) ^ (n ^ 2) / TauCeti.qPochhammer 0 (0 ^ 2) n) = fun _ ↦ 0 from
          funext fun n ↦ by by_cases hn : n = 0 <;> simp [hn], tsum_zero]
    simp [hF0, hPsi0, evalAt_pentagonalSeries h0]
  · have huniq := tendsto_nhds_unique (watson_W2_lhs_limit hz0 hz) (watson_W2_rhs_limit hz0 hz)
    rw [evalAt_pentagonalSeries hz, evalAt_pentagonalSeries (norm_pow_lt_disc_w2 hz (by omega)),
      ← div_eq_mul_inv]
    linear_combination -2 * huniq

end WatsonW2

end Papers.arxiv_2610_20135
