module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Differentiability

/-!
# Scalar Power Bounds, Norm Increment Normalisation, and Radial Control

Formalizes `lem:scalar-power`, `lem:norm-increment`, `lem:radial-decoupling`, and
`lem:radial-control` from `arXiv:2610.36097v1`.
-/

public section

noncomputable section

open Filter Finset Set Topology Real InnerProductSpace
open scoped BigOperators InnerProductSpace Gradient ContDiff

namespace Papers.arxiv_2610_36097

/-! ### 1. Scalar and Separable $\ell_r$ Power Bounds (`lem:scalar-power`) -/

section ScalarPower

private lemma cont_rpow_comp {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun x ↦ f x ^ p) := hf.rpow_const fun _ ↦ Or.inr hp

private lemma hd_rpow {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := by
  simpa using (hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx)

private lemma hd_rpow_div {r x : ℝ} (hr : r ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ r / r) (x ^ (r - 1)) x := by
  convert (hd_rpow hx).div_const r using 1; field_simp [hr]

private lemma hd_rpow_neg {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (-p * (-x) ^ (p - 1)) x := by
  simpa [Function.comp_def, mul_comm, mul_assoc, neg_mul] using
    (hd_rpow (p := p) (neg_ne_zero.2 hx)).comp x (hasDerivAt_id' x).neg

private lemma hd_rpow_one_sub {p x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
  convert ((hasDerivAt_id' x).const_sub 1).rpow_const (p := p) (Or.inl hx) using 1; ring

private lemma rpow_add_rpow_le_two_mul {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ α + y ^ α ≤ 2 ^ (1 - α) * (x + y) ^ α := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy | hxy
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    rcases eq_or_lt_of_le h0 with rfl | ha <;> [norm_num; simp [ha.ne']]
  · set m := (x + y) / 2; set d := (x - y) / (x + y); have hm : 0 < m := half_pos hxy
    have hd1 : -1 ≤ d := (le_div_iff₀ hxy).2 (by linarith)
    have hd2 : -1 ≤ -d := by linarith [(div_le_one hxy).2 (by linarith : x - y ≤ x + y)]
    calc x ^ α + y ^ α = m ^ α * (1 + d) ^ α + m ^ α * (1 - d) ^ α := by
          rw [← mul_rpow hm.le (by linarith), ← mul_rpow hm.le (by linarith)]
          congr 2 <;> simp only [m, d] <;> field_simp [hxy.ne'] <;> ring
      _ ≤ m ^ α * (1 + α * d) + m ^ α * (1 - α * d) := by
          gcongr; exacts [rpow_one_add_le_one_add_mul_self hd1 h0 h1, by
            simpa [sub_eq_add_neg, mul_neg] using rpow_one_add_le_one_add_mul_self hd2 h0 h1]
      _ = 2 ^ (1 - α) * (x + y) ^ α := by
          rw [div_rpow hxy.le zero_le_two, rpow_sub zero_lt_two, rpow_one]; ring

private lemma lpPowerDeriv_of_nonneg {r x : ℝ} (hr1 : 1 < r) (hx : 0 ≤ x) :
    Convex.lpPowerDeriv r x = x ^ (r - 1) := by
  rcases hx.eq_or_lt with rfl | h <;>
    [simp [(sub_pos.2 hr1).ne']; exact Convex.lpPowerDeriv_of_pos h]

private lemma lpPowerDeriv_sub_abs_le_of_nonneg {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Convex.lpPowerDeriv r a - Convex.lpPowerDeriv r b| ≤ 2 ^ (2 - r) * |a - b| ^ (r - 1) := by
  rw [lpPowerDeriv_of_nonneg hr1 ha, lpPowerDeriv_of_nonneg hr1 hb]
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm (a ^ (r - 1)), abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.2 (rpow_le_rpow hb hab (sub_nonneg.2 hr1.le))),
    abs_of_nonneg (sub_nonneg.2 hab)]
  have hadd := Real.rpow_add_le_add_rpow (sub_nonneg.2 hab) hb (sub_nonneg.2 hr1.le) (by linarith)
  rw [sub_add_cancel] at hadd
  exact (sub_le_iff_le_add.2 hadd).trans (le_mul_of_one_le_left
    (rpow_nonneg (sub_nonneg.2 hab) _) (one_le_rpow one_le_two (sub_nonneg.2 hr2)))

/-- Holder-type continuity bound for `Convex.lpPowerDeriv r` when `1 < r ≤ 2`. -/
theorem lpPowerDeriv_sub_abs_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a b : ℝ) :
    |Convex.lpPowerDeriv r a - Convex.lpPowerDeriv r b| ≤ 2 ^ (2 - r) * |a - b| ^ (r - 1) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm (Convex.lpPowerDeriv r a), abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases le_or_gt 0 b with hb | hb
  · exact lpPowerDeriv_sub_abs_le_of_nonneg hr1 hr2 (hb.trans hab) hb
  · rcases le_or_gt 0 a with ha | ha
    · rw [Convex.lpPowerDeriv_of_neg hb, sub_neg_eq_add, lpPowerDeriv_of_nonneg hr1 ha,
        abs_of_nonneg (add_nonneg (rpow_nonneg ha _) (rpow_nonneg (neg_nonneg.2 hb.le) _)),
        show a - b = a + (-b) by ring, abs_of_nonneg (by linarith)]
      simpa [show 1 - (r - 1) = 2 - r by ring] using
        rpow_add_rpow_le_two_mul (sub_nonneg.2 hr1.le) (by linarith) ha (neg_nonneg.2 hb.le)
    · rw [show Convex.lpPowerDeriv r a - Convex.lpPowerDeriv r b = -(Convex.lpPowerDeriv r (-a) -
          Convex.lpPowerDeriv r (-b)) by simp [Convex.lpPowerDeriv_neg]; ring,
        abs_neg, show a - b = -((-a) - (-b)) by ring, abs_neg]
      exact lpPowerDeriv_sub_abs_le_of_nonneg hr1 hr2 (neg_nonneg.2 ha.le) (neg_nonneg.2 hb.le)

/-- Upper power bound on `Convex.lpPowerBregman r (a + w) a` for `1 < r ≤ 2`. -/
theorem lpPowerBregman_add_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a w : ℝ) :
    Convex.lpPowerBregman r (a + w) a ≤ 2 ^ (2 - r) * |w| ^ r / r := by
  have hrpos : 0 < r := zero_lt_one.trans hr1
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [add_zero, Convex.lpPowerBregman_self, abs_zero]; positivity
  let G : ℝ → ℝ := fun s ↦ Convex.lpPower r (a + s * w) - Convex.lpPower r a -
    Convex.lpPowerDeriv r a * (s * w) - 2 ^ (2 - r) * |w| ^ r * s ^ r / r
  have hC : Continuous G := (((Convex.differentiable_lpPower hr1).continuous.comp
    (by fun_prop)).sub continuous_const |>.sub (by fun_prop)).sub
    ((continuous_const.mul (cont_rpow_comp continuous_id hrpos.le)).div_const r)
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (f := G) (f' := fun s ↦
      (Convex.lpPowerDeriv r (a + s * w) - Convex.lpPowerDeriv r a) * w -
        2 ^ (2 - r) * |w| ^ r * s ^ (r - 1)) (convex_Icc 0 1) hC.continuousOn
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hc := (Convex.hasDerivAt_lpPower hr1 (a + s * w)).comp s
        (((hasDerivAt_id' s).mul_const w).const_add a)
      have hl := ((hasDerivAt_id' s).mul_const w).const_mul (Convex.lpPowerDeriv r a)
      have hp : HasDerivAt (fun t : ℝ ↦ 2 ^ (2 - r) * |w| ^ r * t ^ r / r)
          (2 ^ (2 - r) * |w| ^ r * s ^ (r - 1)) s := by
        convert (hd_rpow_div hrpos.ne' hs.1.ne').const_mul _ using 1; ext t; ring
      convert (((hc.sub_const (Convex.lpPower r a)).fun_sub hl).fun_sub hp).hasDerivWithinAt
        using 1 <;> [ext t; skip] <;> [dsimp only [G, Function.comp_def]; ring])
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have h2 := lpPowerDeriv_sub_abs_le hr1 hr2 (a + s * w) a
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hs.1, mul_rpow hs.1.le (abs_nonneg w)] at h2
      have h3 : 2 ^ (2 - r) * (s ^ (r - 1) * |w| ^ (r - 1)) * |w| =
          2 ^ (2 - r) * |w| ^ r * s ^ (r - 1) := by
        rw [mul_assoc, mul_assoc, ← rpow_add_one (abs_pos.2 hw).ne', sub_add_cancel]; ring
      linarith [(abs_mul _ w ▸ le_abs_self (_ * w)).trans
        ((mul_le_mul_of_nonneg_right h2 (abs_nonneg w)).trans_eq h3)])
    (by simp) (by simp) zero_le_one
  linarith [show G 0 = 0 by simp [G, zero_rpow hrpos.ne'],
    show G 1 = Convex.lpPowerBregman r (a + w) a - 2 ^ (2 - r) * |w| ^ r / r by
      simp [G, Convex.lpPowerBregman_apply]]

/-- Vector power upper bound on `Convex.lpPowerSumBregman r (u + w) u` for `1 < r ≤ 2`. -/
theorem lpPowerSumBregman_add_le {ι : Type*} [Fintype ι] {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (u w : ι → ℝ) :
    Convex.lpPowerSumBregman r (u + w) u ≤ 2 ^ (2 - r) * Convex.lpVecNorm r w ^ r / r := by
  rw [Convex.lpPowerSumBregman_apply, Convex.lpVecNorm_rpow (zero_lt_one.trans hr1).ne',
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun i _ ↦
    by simpa [Pi.add_apply] using lpPowerBregman_add_le hr1 hr2 (u i) (w i)

private def unitRatioBregman (r q : ℝ) : ℝ := Convex.lpPowerBregman r (1 - q) (-q)

private lemma unitRatioBregman_of_nonpos {r q : ℝ} (hr1 : 1 < r) (hq : q ≤ 0) :
    unitRatioBregman r q = (1 - q) ^ r / r - (-q) ^ r / r - (-q) ^ (r - 1) := by
  rw [unitRatioBregman, Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply,
    abs_of_nonneg (by linarith), abs_of_nonneg (neg_nonneg.2 hq)]
  rcases hq.eq_or_lt with rfl | h <;>
    [simp [(sub_pos.2 hr1).ne', one_div]; (rw [Convex.lpPowerDeriv_of_pos (neg_pos.2 h)]; ring)]

private lemma unitRatioBregman_of_Icc {r q : ℝ} (hr1 : 1 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    unitRatioBregman r q = q ^ (r - 1) - q ^ r / r + (1 - q) ^ r / r := by
  rw [unitRatioBregman, Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply,
    abs_of_nonneg (sub_nonneg.2 hq1), abs_neg, abs_of_nonneg hq0]
  rcases hq0.eq_or_lt with rfl | h <;>
    [(simp [(sub_pos.2 hr1).ne', one_div]; ring);
      (rw [Convex.lpPowerDeriv_of_neg (neg_lt_zero.2 h), neg_neg]; ring)]

private lemma unitRatioBregman_of_one_le {r q : ℝ} (hq : 1 ≤ q) :
    unitRatioBregman r q = (q - 1) ^ r / r - q ^ r / r + q ^ (r - 1) := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  rw [unitRatioBregman, Convex.lpPowerBregman_apply, Convex.lpPower_apply, Convex.lpPower_apply,
    show |1 - q| = q - 1 by rw [abs_of_nonpos (sub_nonpos.2 hq)]; ring,
    abs_neg, abs_of_pos hqp, Convex.lpPowerDeriv_of_neg (neg_lt_zero.2 hqp), neg_neg]; ring

private lemma unitRatioBregman_mono_of_nonpos {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    MonotoneOn (unitRatioBregman r) (Set.Iic 0) := by
  have hrp := zero_lt_one.trans hr1
  refine (monotoneOn_of_hasDerivWithinAt_nonneg
    (f := fun q : ℝ ↦ (1 - q) ^ r / r - (-q) ^ r / r - (-q) ^ (r - 1))
    (f' := fun q ↦ (-((1 - q) ^ (r - 1)) + (-q) ^ (r - 1)) + (r - 1) * (-q) ^ (r - 2))
    (convex_Iic 0) (Continuous.continuousOn <|
      (((cont_rpow_comp (by fun_prop) hrp.le).div_const r).sub
        ((cont_rpow_comp (by fun_prop) hrp.le).div_const r)).sub
        (cont_rpow_comp (by fun_prop) (sub_nonneg.2 hr1.le)))
    ?_ ?_).congr (fun _ hq ↦ (unitRatioBregman_of_nonpos hr1 hq).symm)
  · intro q hq; rw [interior_Iic] at hq
    have h3 := (hd_rpow_neg (p := r - 1) hq.ne).congr_deriv
      (show -(r - 1) * (-q) ^ (r - 1 - 1) = -((r - 1) * (-q) ^ (r - 2)) by ring)
    convert (((((hd_rpow_one_sub (p := r) (by linarith [neg_pos.2 hq] : 1 - q ≠ 0)).div_const
      r).fun_sub ((hd_rpow_neg (p := r) hq.ne).div_const r))).fun_sub h3).hasDerivWithinAt using 1
    field_simp [hrp.ne']; ring
  · intro q hq; rw [interior_Iic] at hq; have ha := neg_pos.2 hq
    have hber := mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self
      (by linarith [inv_pos.2 ha] : (-1 : ℝ) ≤ (-q)⁻¹) (sub_nonneg.2 hr1.le) (by linarith))
      (rpow_nonneg ha.le (r - 1))
    rw [← mul_rpow ha.le (by positivity), mul_add, mul_one, mul_inv_cancel₀ ha.ne',
      show -q + 1 = 1 - q by ring, mul_add, mul_one, mul_left_comm, ← div_eq_mul_inv,
      ← Real.rpow_sub_one ha.ne', show r - 1 - 1 = r - 2 by ring] at hber; linarith

private lemma unitRatioBregman_anti_of_one_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) :
    AntitoneOn (unitRatioBregman r) (Set.Ici 1) := by
  have hrp := zero_lt_one.trans hr1
  refine (antitoneOn_of_hasDerivWithinAt_nonpos
    (f := fun q : ℝ ↦ (q - 1) ^ r / r - q ^ r / r + q ^ (r - 1))
    (f' := fun q ↦ (q - 1) ^ (r - 1) - q ^ (r - 1) + (r - 1) * q ^ (r - 2))
    (convex_Ici 1) (Continuous.continuousOn <|
      (((cont_rpow_comp (by fun_prop) hrp.le).div_const r).sub
        ((cont_rpow_comp (by fun_prop) hrp.le).div_const r)).add
        (cont_rpow_comp (by fun_prop) (sub_nonneg.2 hr1.le)))
    ?_ ?_).congr (fun _ hq ↦ (unitRatioBregman_of_one_le hq).symm)
  · intro q hq; rw [interior_Ici] at hq
    have h1 := (((hasDerivAt_id' q).sub_const 1).rpow_const (p := r)
      (Or.inl (sub_pos.2 hq).ne')).div_const r
    have h3 := (hd_rpow (p := r - 1) (zero_lt_one.trans hq).ne').congr_deriv
      (show (r - 1) * q ^ (r - 1 - 1) = (r - 1) * q ^ (r - 2) by ring)
    convert ((h1.fun_sub (hd_rpow_div hrp.ne' (zero_lt_one.trans hq).ne')).fun_add
      h3).hasDerivWithinAt using 1; field_simp [hrp.ne']
  · intro q hq; rw [interior_Ici] at hq; have hq1 := zero_lt_one.trans hq
    have hqinv : -1 ≤ -q⁻¹ := by rw [neg_le_neg_iff, ← one_div]; exact (div_le_one hq1).2 hq.le
    have hber := mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self hqinv
      (sub_nonneg.2 hr1.le) (by linarith)) (rpow_nonneg hq1.le (r - 1))
    rw [← mul_rpow hq1.le (by linarith), mul_add, mul_one, mul_neg, mul_inv_cancel₀ hq1.ne',
      show q + -1 = q - 1 by ring, mul_add, mul_one, mul_neg, mul_neg, mul_left_comm,
      ← div_eq_mul_inv, ← Real.rpow_sub_one hq1.ne', show r - 1 - 1 = r - 2 by ring] at hber
    linarith

private lemma unitRatioBregman_dilation_Ioo {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2)
    {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    unitRatioBregman r (q / t) ≤ 2 ^ (2 - r) * unitRatioBregman r q := by
  have hrpos := zero_lt_one.trans hr1; have hr1p := sub_pos.2 hr1; have hr2p := sub_pos.2 hr2
  let J : ℝ → ℝ := fun x ↦ x + x ^ (2 - r) * (1 - x) ^ (r - 1)
  have hJ_cont : ContinuousOn J (Set.Icc 0 (1 / 2)) := Continuous.continuousOn <|
    continuous_id.add
      ((cont_rpow_comp continuous_id hr2p.le).mul (cont_rpow_comp (by fun_prop) hr1p.le))
  have hJ_strict : StrictMonoOn J (Set.Icc 0 (1 / 2)) := strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun x ↦ 1 + (2 - r) * x ^ (1 - r) * (1 - x) ^ (r - 1) -
      x ^ (2 - r) * ((r - 1) * (1 - x) ^ (r - 2))) (convex_Icc 0 (1 / 2)) hJ_cont
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      convert ((hasDerivAt_id' x).fun_add ((hd_rpow (p := 2 - r) hx.1.ne').fun_mul
        (hd_rpow_one_sub (p := r - 1) (by linarith [hx.2])))).hasDerivWithinAt using 1
      rw [show (2 - r - 1 : ℝ) = 1 - r by ring]; ring)
    (fun x hx ↦ by
      rw [interior_Icc] at hx; have h1x : 0 < 1 - x := by linarith [hx.2]
      have hpow : x ^ (2 - r) ≤ (1 - x) ^ (2 - r) :=
        rpow_le_rpow hx.1.le (by linarith [hx.2]) hr2p.le
      have hprod := (mul_le_mul_of_nonneg_right hpow (rpow_nonneg h1x.le _)).trans_eq
        (by rw [← rpow_add h1x, show 2 - r + (r - 2) = 0 by ring, rpow_zero])
      have hterm1 : 0 ≤ (2 - r) * x ^ (1 - r) * (1 - x) ^ (r - 1) :=
        mul_nonneg (mul_nonneg hr2p.le (rpow_nonneg hx.1.le _)) (rpow_nonneg h1x.le _)
      linarith [mul_le_of_le_one_right hr1p.le hprod])
  have hJhalf : J (1 / 2) = 1 := by
    simp only [J]; rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← rpow_add (by norm_num : (0 : ℝ) < 1 / 2), show 2 - r + (r - 1) = 1 by ring, rpow_one]
    norm_num
  obtain ⟨qhat, hqhat, hJ_qhat⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hJ_cont
    (by rw [show J 0 = 0 by simp [J, hr2p.ne'], hJhalf]; exact ⟨hr1p, by linarith⟩)
  let F : ℝ → ℝ := fun x ↦ x ^ (r - 1) - x ^ r / r + (1 - x) ^ r / r
  have hF_eq : Set.EqOn (unitRatioBregman r) F (Set.Icc 0 1) :=
    fun _ hx ↦ unitRatioBregman_of_Icc hr1 hx.1 hx.2
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := Continuous.continuousOn <|
    ((cont_rpow_comp continuous_id hr1p.le).sub
      ((cont_rpow_comp continuous_id hrpos.le).div_const r)).add
      ((cont_rpow_comp (by fun_prop) hrpos.le).div_const r)
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ (r - 2) * (r - 1 - J x)) x :=
    fun x hx ↦ by
      have hx2 : x ^ (r - 2) * x ^ (2 - r) = 1 := by rw [← rpow_add hx.1]; ring_nf; simp
      have hx1 : x ^ (r - 2) * x = x ^ (r - 1) := by rw [← rpow_add_one hx.1.ne']; ring_nf
      convert (((hd_rpow (p := r - 1) hx.1.ne').fun_sub (hd_rpow_div hrpos.ne'
        hx.1.ne')).fun_add ((hd_rpow_one_sub (p := r) (sub_pos.2 hx.2).ne').div_const r)) using 1
      rw [show (r - 1 - 1 : ℝ) = r - 2 by ring]; dsimp only [J]
      rw [mul_sub, mul_add, ← mul_assoc, hx2, one_mul, hx1]; field_simp [hrpos.ne']; ring
  rcases lt_or_ge q qhat with hq_lt | hq_ge
  · have hF_mono := monotoneOn_of_hasDerivWithinAt_nonneg (f := F) (convex_Icc 0 qhat)
      (hF_cont.mono (Set.Icc_subset_Icc_right (hqhat.2.le.trans (by norm_num))))
      (fun x hx ↦ by rw [interior_Icc] at hx; exact
        (hF_deriv x ⟨hx.1, hx.2.trans (by linarith [hqhat.2])⟩).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hJ := hJ_strict.monotoneOn
          ⟨hx.1.le, hx.2.le.trans hqhat.2.le⟩ ⟨hqhat.1.le, hqhat.2.le⟩ hx.2.le
        rw [hJ_qhat] at hJ; exact mul_nonneg (rpow_nonneg hx.1.le _) (sub_nonneg.2 hJ))
    have hFq := hF_mono ⟨le_rfl, hqhat.1.le⟩ ⟨hq0.le, hq_lt.le⟩ hq0.le
    rw [show F 0 = 1 / r by simp [F, hr1p.ne', hrpos.ne'], ← hF_eq ⟨hq0.le, hq1.le⟩] at hFq
    have hqt : unitRatioBregman r (q / t) ≤ 2 ^ (2 - r) * (1 / r) := by
      simpa [unitRatioBregman, sub_eq_add_neg, add_comm, div_eq_mul_inv] using
        lpPowerBregman_add_le hr1 hr2.le (-(q / t)) 1
    exact hqt.trans (mul_le_mul_of_nonneg_left hFq (rpow_nonneg zero_le_two _))
  · have hF_anti := antitoneOn_of_hasDerivWithinAt_nonpos (f := F) (convex_Icc qhat 1)
      (hF_cont.mono (Set.Icc_subset_Icc_left hqhat.1.le))
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hF_deriv x ⟨hqhat.1.trans hx.1, hx.2⟩).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hqhat.1.trans hx.1, hx.2⟩
        refine mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hxI.1.le _) (sub_nonpos.2 ?_)
        rcases le_or_gt x (1 / 2) with hx_h | hx_h
        · simpa [hJ_qhat] using
            hJ_strict.monotoneOn ⟨hqhat.1.le, hqhat.2.le⟩ ⟨hxI.1.le, hx_h⟩ hx.1.le
        · have h1x : 0 < 1 - x := sub_pos.2 hxI.2
          have h1 := mul_le_mul_of_nonneg_right (rpow_le_rpow h1x.le (by linarith : 1 - x ≤ x)
            hr2p.le) (rpow_nonneg h1x.le (r - 1))
          rw [← rpow_add h1x, show 2 - r + (r - 1) = 1 by ring, rpow_one] at h1
          dsimp only [J]; linarith)
    have hq_qt : q ≤ q / t := (le_div_iff₀ ht0).2 (mul_le_of_le_one_right hq0.le ht1)
    refine le_trans ?_ (le_mul_of_one_le_left (Convex.lpPowerBregman_nonneg hr1 _ _)
      (one_le_rpow one_le_two hr2p.le))
    rcases le_or_gt (q / t) 1 with hqt1 | hqt1
    · have hle := hF_anti ⟨hq_ge, hq1.le⟩ ⟨hq_ge.trans hq_qt, hqt1⟩ hq_qt
      rwa [← hF_eq ⟨hqhat.1.le.trans hq_ge, hq1.le⟩,
        ← hF_eq ⟨hqhat.1.le.trans (hq_ge.trans hq_qt), hqt1⟩] at hle
    · have hle1 := hF_anti ⟨hq_ge, hq1.le⟩ ⟨hqhat.2.le.trans (by norm_num), le_rfl⟩ hq1.le
      rw [← hF_eq ⟨hqhat.1.le.trans hq_ge, hq1.le⟩, ← hF_eq ⟨by norm_num, le_rfl⟩] at hle1
      exact (unitRatioBregman_anti_of_one_le hr1 hr2.le le_rfl hqt1.le hqt1.le).trans hle1

/-- Scalar Bregman dilation inequality for `1 < r ≤ 2` and `t ∈ [0, 1]`. -/
theorem lpPowerBregman_dilation_le {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (a w : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Convex.lpPowerBregman r (a + t * w) a ≤
      2 ^ (2 - r) * t ^ r * Convex.lpPowerBregman r (a + w) a := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  rcases ht.1.eq_or_lt with rfl | htpos; · simp [zero_rpow hr0]
  rcases eq_or_ne w 0 with rfl | hw; · simp
  rcases hr2.eq_or_lt with rfl | hr2lt
  · have hd2 : ∀ x : ℝ, Convex.lpPowerDeriv 2 x = x := fun x ↦ by
      rcases lt_trichotomy x 0 with hx | rfl | hx <;>
        [rw [Convex.lpPowerDeriv_of_neg hx]; simp; rw [Convex.lpPowerDeriv_of_pos hx]] <;> norm_num
    simp [Convex.lpPowerBregman_apply, Convex.lpPower_apply, hd2, sq_abs]; ring_nf; rfl
  let q := -a / w
  have h_aw : Convex.lpPowerBregman r (a + w) a = |w| ^ r * unitRatioBregman r q := by
    rw [show a + w = w * (1 - q) by simp [q]; field_simp [hw]; ring,
      show a = w * (-q) by simp [q]; field_simp [hw]]; exact Convex.lpPowerBregman_smul hr0 w _ _
  have h_atw : Convex.lpPowerBregman r (a + t * w) a =
      t ^ r * |w| ^ r * unitRatioBregman r (q / t) := by
    rw [show a + t * w = t * w * (1 - q / t) by simp [q]; field_simp [hw, htpos.ne']; ring,
      show a = t * w * -(q / t) by simp [q]; field_simp [hw, htpos.ne'],
      Convex.lpPowerBregman_smul hr0 (t * w) _ _, abs_mul, abs_of_pos htpos,
      mul_rpow htpos.le (abs_nonneg w), mul_assoc, ← mul_assoc]; rfl
  rw [h_aw, h_atw]
  have htwo := one_le_rpow one_le_two (sub_nonneg.2 hr2)
  have hnn := Convex.lpPowerBregman_nonneg hr1 (1 - q) (-q)
  have hI : unitRatioBregman r (q / t) ≤ 2 ^ (2 - r) * unitRatioBregman r q := by
    rcases le_or_gt q 0 with hq0 | hq0
    · exact (unitRatioBregman_mono_of_nonpos hr1 hr2 (div_nonpos_of_nonpos_of_nonneg hq0 htpos.le)
        hq0 ((div_le_iff₀ htpos).2 (by nlinarith [ht.2]))).trans (le_mul_of_one_le_left hnn htwo)
    · rcases lt_or_ge q 1 with hq1 | hq1
      · exact unitRatioBregman_dilation_Ioo hr1 hr2lt hq0 hq1 htpos ht.2
      · have hqt : q ≤ q / t := (le_div_iff₀ htpos).2 (mul_le_of_le_one_right (by linarith) ht.2)
        exact (unitRatioBregman_anti_of_one_le hr1 hr2 hq1 (hq1.trans hqt) hqt).trans
          (le_mul_of_one_le_left hnn htwo)
  exact (mul_le_mul_of_nonneg_left hI
    (mul_nonneg (rpow_nonneg htpos.le r) (rpow_nonneg (abs_nonneg w) r))).trans_eq (by ring)

/-- Vector Bregman dilation inequality for `Convex.lpPowerSumBregman r` when `1 < r ≤ 2`. -/
theorem lpPowerSumBregman_dilation_le {ι : Type*} [Fintype ι] {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2)
    (u w : ι → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Convex.lpPowerSumBregman r (u + t • w) u ≤
      2 ^ (2 - r) * t ^ r * Convex.lpPowerSumBregman r (u + w) u := by
  rw [Convex.lpPowerSumBregman_apply, Convex.lpPowerSumBregman_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      lpPowerBregman_dilation_le hr1 hr2 (u i) (w i) ht

end ScalarPower

/-! ### 2. Normalisation of Norm Increments (`lem:norm-increment`) -/

section NormIncrement

/-- Every subgradient `a` of a positively homogeneous `h` at `y` satisfies `⟪a, y⟫_ℝ = h y`. -/
theorem inner_subgrad_eq_of_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    {y a : E} (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) : ⟪a, y⟫_ℝ = h y := by
  have hlo := ha 0; rw [show h 0 = 0 by simpa using h_smul 0 y, zero_sub, inner_neg_right] at hlo
  have hhi := ha ((2 : ℝ) • y)
  rw [h_smul 2 y, abs_of_pos zero_lt_two, two_smul, add_sub_cancel_right] at hhi; linarith

/-- Every subgradient `a` of a positively homogeneous `h` at `y` satisfies `⟪a, z⟫_ℝ ≤ h z`. -/
theorem inner_subgrad_le_of_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    {y a : E} (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) (z : E) : ⟪a, z⟫_ℝ ≤ h z := by
  have hz := ha z; rw [inner_sub_right, inner_subgrad_eq_of_smul h_smul ha] at hz; linarith

private lemma norm_unit_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x) {y : E} (hR : 0 < h y) :
    h ((h y)⁻¹ • y) = 1 := by rw [h_smul, abs_of_pos (inv_pos.2 hR), inv_mul_cancel₀ hR.ne']

private lemma inner_unit_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x) {y a : E} (hR : 0 < h y)
    (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) : ⟪a, (h y)⁻¹ • y⟫_ℝ = 1 := by
  rw [inner_smul_right, inner_subgrad_eq_of_smul h_smul ha, inv_mul_cancel₀ hR.ne']

private lemma rpow_div_sub_ge {q x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) : x - 1 ≤ x ^ q / q - 1 / q := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hber := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ x - 1) hq
  rw [add_sub_cancel] at hber
  calc x - 1 = (1 + q * (x - 1)) / q - 1 / q := by field_simp [hqpos.ne']; ring
    _ ≤ x ^ q / q - 1 / q := sub_le_sub_right (div_le_div_of_nonneg_right hber hqpos.le) _

/-- If `a` is a subgradient of `h` at `y` (`h y > 0`), then `a` is also a subgradient of both
`h` and `P(x) = h(x)^q / q` (`q ≥ 1`) at the normalised direction `u = (h y)⁻¹ • y`. -/
theorem norm_increment_subgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    {q : ℝ} (hq : 1 ≤ q) {y a : E} (hR : 0 < h y) (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) :
    let u := (h y)⁻¹ • y; let P : E → ℝ := fun x ↦ h x ^ q / q
    (∀ z, h z ≥ h u + ⟪a, z - u⟫_ℝ) ∧ (∀ z, P z ≥ P u + ⟪a, z - u⟫_ℝ) := by
  intro u P; have hu := norm_unit_eq_one h_smul hR; have hau := inner_unit_eq_one h_smul hR ha
  have hsub : ∀ z, h z ≥ h u + ⟪a, z - u⟫_ℝ := fun z ↦ by
    rw [hu, inner_sub_right, hau]; linarith [inner_subgrad_le_of_smul h_smul ha z]
  refine ⟨hsub, fun z ↦ ?_⟩
  have hz := hsub z; rw [hu] at hz; change h z ^ q / q ≥ h u ^ q / q + ⟪a, z - u⟫_ℝ
  rw [hu, one_rpow]; linarith [rpow_div_sub_ge hq (h_nonneg z)]

/-- Part (a) of `lem:norm-increment`: `τ = (R + s) D_h(m, u) ≤ (R + s) D_P(m, u)`. -/
theorem norm_increment_part_a {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    {q : ℝ} (hq : 1 ≤ q) {y θ a : E} (hR : 0 < h y) (hs : 0 < h θ)
    (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) :
    let R := h y; let s := h θ; let u := R⁻¹ • y; let v := (-s⁻¹) • θ
    let t := s / (R + s); let m := (1 - t) • u + t • v
    let tau := h (y - θ) - ⟪a, y - θ⟫_ℝ; let P : E → ℝ := fun x ↦ h x ^ q / q
    tau = (R + s) * (h m - ⟪a, m⟫_ℝ) ∧
      (R + s) * (h m - ⟪a, m⟫_ℝ) ≤ (R + s) * (P m - P u - ⟪a, m - u⟫_ℝ) := by
  intro R s u v t m tau P
  have hR0 : R ≠ 0 := hR.ne'; have hs0 : s ≠ 0 := hs.ne'
  have hRs : 0 < R + s := add_pos hR hs; have hRs0 : R + s ≠ 0 := hRs.ne'
  have hu : h u = 1 := norm_unit_eq_one h_smul hR
  have hau : ⟪a, u⟫_ℝ = 1 := inner_unit_eq_one h_smul hR ha
  have hm_eq : (R + s) • m = y - θ := by
    have h1t : 1 - t = R / (R + s) := by dsimp only [t]; field_simp [hRs0]; ring
    simp only [m, u, v, smul_add, smul_smul]; rw [h1t, show t = s / (R + s) from rfl,
      show (R + s) * (R / (R + s) * R⁻¹) = 1 by field_simp [hRs0, hR0],
      show (R + s) * (s / (R + s) * -s⁻¹) = -1 by field_simp [hRs0, hs0],
      one_smul, neg_one_smul, sub_eq_add_neg]
  refine ⟨by dsimp only [tau]; rw [← hm_eq, h_smul, abs_of_pos hRs, inner_smul_right]; ring,
    mul_le_mul_of_nonneg_left ?_ hRs.le⟩
  rw [inner_sub_right, hau, show P u = 1 / q by simp [P, hu]]
  linarith [rpow_div_sub_ge hq (h_nonneg m)]

/-- Part (b) of `lem:norm-increment`: `δ + τ = z_f = s D_h(v, u) = s D_P(v, u)`. -/
theorem norm_increment_part_b {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    (q : ℝ) {y θ a : E} (hR : 0 < h y) (hs : 0 < h θ) (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) :
    let R := h y; let s := h θ; let u := R⁻¹ • y; let v := (-s⁻¹) • θ
    let tau := h (y - θ) - ⟪a, y - θ⟫_ℝ; let delta := R + s - h (y - θ)
    let zf := s + ⟪a, θ⟫_ℝ; let P : E → ℝ := fun x ↦ h x ^ q / q
    delta + tau = zf ∧ zf = s * (h v - ⟪a, v⟫_ℝ) ∧
      s * (h v - ⟪a, v⟫_ℝ) = s * (P v - P u - ⟪a, v - u⟫_ℝ) := by
  intro R s u v tau delta zf P
  have hs0 : s ≠ 0 := hs.ne'; have hay : ⟪a, y⟫_ℝ = R := inner_subgrad_eq_of_smul h_smul ha
  have hu : h u = 1 := norm_unit_eq_one h_smul hR
  have hau : ⟪a, u⟫_ℝ = 1 := inner_unit_eq_one h_smul hR ha
  have hv : h v = 1 := by
    rw [show v = (-s⁻¹) • θ from rfl, h_smul, abs_neg, abs_of_pos (inv_pos.2 hs),
      inv_mul_cancel₀ hs0]
  have hav : s * ⟪a, v⟫_ℝ = -⟪a, θ⟫_ℝ := by
    rw [show v = (-s⁻¹) • θ from rfl, inner_smul_right]; field_simp [hs0]
  refine ⟨by simp only [delta, tau, zf, inner_sub_right, hay]; ring,
    by rw [hv, mul_sub, mul_one, hav]; simp only [zf]; ring,
    by simp only [P, hu, hv, one_rpow, inner_sub_right, hau]; ring_nf⟩

/-- Part (c) of `lem:norm-increment`: contraction of `D_P` along `[u, v]` transfers to
`τ ≤ C t^{γ - 1} z_f`. -/
theorem norm_increment_part_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    {q : ℝ} (hq : 1 ≤ q) {y θ a : E} (hR : 0 < h y) (hs : 0 < h θ)
    (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) {C gamma : ℝ}
    (hcontract :
      let R := h y; let s := h θ; let u := R⁻¹ • y; let v := (-s⁻¹) • θ
      let t := s / (R + s); let m := (1 - t) • u + t • v; let P : E → ℝ := fun x ↦ h x ^ q / q
      P m - P u - ⟪a, m - u⟫_ℝ ≤ C * t ^ gamma * (P v - P u - ⟪a, v - u⟫_ℝ)) :
    let R := h y; let s := h θ; let t := s / (R + s)
    let tau := h (y - θ) - ⟪a, y - θ⟫_ℝ; let zf := s + ⟪a, θ⟫_ℝ
    tau ≤ C * t ^ (gamma - 1) * zf := by
  intro R s t tau zf; have hRs : 0 < R + s := add_pos hR hs
  obtain ⟨ha1, ha2⟩ := norm_increment_part_a h_nonneg h_smul hq hR hs ha
  obtain ⟨_, hb2, hb3⟩ := norm_increment_part_b h_smul q hR hs ha
  have htau := (ha1.trans_le ha2).trans (mul_le_mul_of_nonneg_left hcontract hRs.le)
  have htpow : (R + s) * (C * t ^ gamma) = C * t ^ (gamma - 1) * s := by
    rw [show t ^ gamma = t ^ (gamma - 1) * t by
      rw [← rpow_add_one (div_pos hs hRs).ne', sub_add_cancel]]
    linear_combination (C * t ^ (gamma - 1)) * mul_div_cancel₀ s hRs.ne'
  rw [← mul_assoc, htpow, mul_assoc] at htau; exact htau.trans_eq (by rw [← hb2.trans hb3])

/-- Combined statement of `lem:norm-increment` for any nonnegative positively homogeneous
functional `h` (in particular, any real norm) on a real inner product space. -/
theorem norm_increment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    {q : ℝ} (hq : 1 ≤ q) {y θ a : E} (hR : 0 < h y) (hs : 0 < h θ)
    (ha : ∀ z, h z ≥ h y + ⟪a, z - y⟫_ℝ) :
    let R := h y; let s := h θ; let u := R⁻¹ • y; let v := (-s⁻¹) • θ
    let t := s / (R + s); let m := (1 - t) • u + t • v
    let tau := h (y - θ) - ⟪a, y - θ⟫_ℝ; let delta := R + s - h (y - θ)
    let zf := s + ⟪a, θ⟫_ℝ; let P : E → ℝ := fun x ↦ h x ^ q / q
    ((∀ z, h z ≥ h u + ⟪a, z - u⟫_ℝ) ∧ (∀ z, P z ≥ P u + ⟪a, z - u⟫_ℝ)) ∧
      (tau = (R + s) * (h m - ⟪a, m⟫_ℝ) ∧
        (R + s) * (h m - ⟪a, m⟫_ℝ) ≤ (R + s) * (P m - P u - ⟪a, m - u⟫_ℝ)) ∧
      (delta + tau = zf ∧ zf = s * (h v - ⟪a, v⟫_ℝ) ∧
        s * (h v - ⟪a, v⟫_ℝ) = s * (P v - P u - ⟪a, v - u⟫_ℝ)) ∧
      (∀ C gamma : ℝ, 0 ≤ C → 0 < gamma →
        P m - P u - ⟪a, m - u⟫_ℝ ≤ C * t ^ gamma * (P v - P u - ⟪a, v - u⟫_ℝ) →
        tau ≤ C * t ^ (gamma - 1) * zf) :=
  ⟨norm_increment_subgrad h_nonneg h_smul hq hR ha,
    norm_increment_part_a h_nonneg h_smul hq hR hs ha,
    norm_increment_part_b h_smul q hR hs ha,
    fun _ _ _ _ hc ↦ norm_increment_part_c h_nonneg h_smul hq hR hs ha hc⟩

end NormIncrement

/-! ### 3. Radial Decoupling and $C^1$ Regularity (`lem:radial-decoupling`) -/

section RadialDecoupling

private lemma nonneg_of_monotoneOn_hasDerivWithinAt {ψ : ℝ → ℝ} {ψ' r : ℝ}
    (hr : 0 ≤ r) (hmono : MonotoneOn ψ (Set.Ici 0))
    (hderiv : HasDerivWithinAt ψ ψ' (Set.Ici 0) r) : 0 ≤ ψ' := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 hderiv).mono_left
    (nhdsWithin_mono r fun x hx ↦ ⟨(hr.trans_lt (Set.mem_Ioi.1 hx)).le, ne_of_gt hx⟩)) ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : r < x)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmono hr (hr.trans hx.le) hx.le)) (sub_pos.2 hx).le

/-- Bregman composition identity (`lem:radial-decoupling`): for nonnegative `h` with supporting
hyperplane `fb` at `b` and convex nondecreasing `ψ` on `[0, ∞)` with derivative `ψ'` at `h b`,
`ψ' • fb` is a subgradient of `ψ ∘ h` at `b` and `D_{ψ ∘ h}(a, b)` decomposes cleanly. -/
theorem radial_bregman_composition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x)
    {ψ : ℝ → ℝ} (hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ) (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    {b fb : E} (hfb : ∀ z, h z ≥ h b + ⟪fb, z - b⟫_ℝ)
    {ψ' : ℝ} (hψ_deriv : HasDerivWithinAt ψ ψ' (Set.Ici 0) (h b)) :
    0 ≤ ψ' ∧ (∀ z, ψ (h z) ≥ ψ (h b) + ⟪ψ' • fb, z - b⟫_ℝ) ∧
      ∀ a, ψ (h a) - ψ (h b) - ⟪ψ' • fb, a - b⟫_ℝ =
        (ψ (h a) - ψ (h b) - ψ' * (h a - h b)) + ψ' * (h a - h b - ⟪fb, a - b⟫_ℝ) := by
  have hψ'_nn := nonneg_of_monotoneOn_hasDerivWithinAt (h_nonneg b) hψ_mono hψ_deriv
  refine ⟨hψ'_nn, fun z ↦ ?_, fun a ↦ by rw [inner_smul_left, RCLike.conj_to_real]; ring⟩
  have hψ_tan : ψ (h z) ≥ ψ (h b) + ψ' * (h z - h b) := by
    rcases lt_trichotomy (h z) (h b) with hlt | heq | hgt
    · have hs := hψ_conv.slope_le_of_hasDerivWithinAt (h_nonneg z) (h_nonneg b) hlt hψ_deriv
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hs; linarith
    · rw [heq]; linarith
    · have hs := hψ_conv.le_slope_of_hasDerivWithinAt (h_nonneg b) (h_nonneg z) hgt hψ_deriv
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hs; linarith
  have h2 := mul_le_mul_of_nonneg_left (by linarith [hfb z] : ⟪fb, z - b⟫_ℝ ≤ h z - h b) hψ'_nn
  rw [inner_smul_left, RCLike.conj_to_real]; linarith

private lemma norm_le_const_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x)
    (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    (h_add : ∀ x y, h (x + y) ≤ h x + h y) : ∃ M : ℝ, 0 < M ∧ ∀ x : E, h x ≤ M * ‖x‖ := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨1 + ∑ i, h (b i),
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ h_nonneg (b i)], fun x ↦ ?_⟩
  have hsum : ∀ s : Finset _, h (∑ i ∈ s, ⟪b i, x⟫_ℝ • b i) ≤ ∑ i ∈ s, h (⟪b i, x⟫_ℝ • b i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [show h 0 = 0 by simpa using h_smul 0 0]
    | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (h_add _ _).trans (add_le_add le_rfl ih)
  calc h x = h (∑ i, ⟪b i, x⟫_ℝ • b i) := by conv_lhs => rw [← b.sum_repr' x]
    _ ≤ ∑ i, ‖x‖ * h (b i) := (hsum Finset.univ).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [h_smul]; refine mul_le_mul_of_nonneg_right ?_ (h_nonneg _)
        simpa [Real.norm_eq_abs, b.orthonormal.norm_eq_one i] using
          norm_inner_le_norm (𝕜 := ℝ) (b i) x
    _ = (∑ i, h (b i)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ i, h (b i)) * ‖x‖ := by nlinarith [norm_nonneg x]

private lemma norm_continuous_of_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    (h_add : ∀ x y, h (x + y) ≤ h x + h y) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ x : E, h x ≤ M * ‖x‖) : Continuous h := by
  refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
  have h1 := h_add (y - x) x; rw [sub_add_cancel] at h1
  have h2 := h_add (x - y) y; rw [sub_add_cancel, show x - y = (-1 : ℝ) • (y - x) by simp,
    h_smul, abs_neg, abs_one, one_mul] at h2
  have hhy := (hbound (y - x)).trans_lt <| by
    rw [← dist_eq_norm]; exact (mul_lt_mul_of_pos_left hy hM).trans_eq (mul_div_cancel₀ ε hM.ne')
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma derivWithin_Ici_zero_eq_deriv {ψ : ℝ → ℝ} (hψ0 : derivWithin ψ (Set.Ici 0) 0 = 0) :
    deriv ψ 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ ψ 0
  · rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0), hψ0]
  · exact deriv_zero_of_not_differentiableAt hd

/-- $C^1$ regularity of radial composition (`lem:radial-decoupling`): if `h` is a norm on a
finite-dimensional real inner product space `E`, differentiable away from `0`, `f` is a
subgradient selection for `h`, and `ψ` is $C^1$ on `[0, ∞)` with `ψ'(0) = 0`, then `ψ ∘ h` is
$C^1$ on `E` with gradient `ψ'(h b) • f b` and `(∇(ψ ∘ h)) 0 = 0`. -/
theorem contDiff_comp_norm_of_deriv_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_pos : ∀ x, h x = 0 → x = 0)
    (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x) (h_add : ∀ x y, h (x + y) ≤ h x + h y)
    (h_diff : ∀ x, x ≠ 0 → DifferentiableAt ℝ h x) {f : E → E}
    (hf : ∀ b z, h z ≥ h b + ⟪f b, z - b⟫_ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) (hψ0 : derivWithin ψ (Set.Ici 0) 0 = 0) :
    ContDiff ℝ 1 (ψ ∘ h) ∧ (∀ b : E, HasGradientAt (ψ ∘ h) (deriv ψ (h b) • f b) b) ∧
      gradient (ψ ∘ h) 0 = 0 := by
  obtain ⟨M, hM, hbound⟩ := norm_le_const_mul_norm h_nonneg h_smul h_add
  have hcont := norm_continuous_of_bound h_smul h_add hM hbound
  have hf_bdd : ∀ b : E, ‖f b‖ ≤ M := fun b ↦ by
    have hle := (inner_subgrad_le_of_smul h_smul (hf b) (f b)).trans (hbound (f b))
    rw [real_inner_self_eq_norm_sq] at hle
    by_cases h0 : ‖f b‖ = 0 <;> [linarith; nlinarith [(norm_nonneg (f b)).lt_of_ne' h0]]
  have hf_sub : ∀ b : E, f b ∈ TauCeti.subdifferential (innerₗ E) (fun x ↦ (h x : EReal)) b :=
    fun b ↦ by rw [TauCeti.mem_subdifferential_coe_iff]; intro z; simp only [innerₗ_apply_apply]
               rw [real_inner_comm]; linarith [hf b z]
  have hh_grad : ∀ b ≠ 0, HasGradientAt (fun x' ↦ ((h x' : EReal)).toReal) (f b) b := fun b hb0 ↦
    TauCeti.hasGradientAt_toReal_of_mem_subdifferential (hf_sub b)
      (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (by simpa using h_diff b hb0)
  have hψ_diffOn := hψ.differentiableOn one_ne_zero
  have hψ_cont := hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hh0 : h 0 = 0 := by simpa using h_smul 0 0
  have hh_tend0 : Tendsto h (𝓝 (0 : E)) (𝓝 0) := hh0 ▸ (hcont.continuousAt (x := 0)).tendsto
  have hIoi : ∀ {b : E}, b ≠ 0 → Set.Ici (0 : ℝ) ∈ 𝓝 (h b) := fun {b} hb0 ↦ mem_nhds_iff.2
    ⟨Set.Ioi 0, Set.Ioi_subset_Ici le_rfl, isOpen_Ioi, (h_nonneg b).lt_of_ne' (mt (h_pos b) hb0)⟩
  have h_grad : ∀ b : E, HasGradientAt (ψ ∘ h) (deriv ψ (h b) • f b) b := fun b ↦ by
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [hh0, derivWithin_Ici_zero_eq_deriv hψ0, zero_smul, hasGradientAt_iff_isLittleO]
      have ho : (fun r : ℝ ↦ ψ r - ψ 0) =o[𝓝[Set.Ici 0] 0] (fun r ↦ r) := by
        have ht := (hψ_diffOn 0 le_rfl).hasDerivWithinAt; rw [hψ0] at ht; simpa using ht.isLittleO
      have hbigO : h =O[𝓝 (0 : E)] (fun y : E ↦ y) := Asymptotics.isBigO_iff.2
        ⟨M, Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg y)]; exact hbound y⟩
      simpa [Function.comp_def, hh0] using (ho.comp_tendsto
        (tendsto_nhdsWithin_iff.2 ⟨hh_tend0, Eventually.of_forall h_nonneg⟩)).trans_isBigO hbigO
    · rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact (hψ_diffOn.differentiableAt (hIoi hb0)).hasDerivAt.comp_hasFDerivAt b
        (by simpa using (hh_grad b hb0).hasFDerivAt)
  refine ⟨?_, h_grad, ?_⟩
  · rw [contDiff_one_iff_fderiv]; refine ⟨fun b ↦ (h_grad b).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ (ψ ∘ h) =
        fun b ↦ (InnerProductSpace.toDual ℝ E) (derivWithin ψ (Set.Ici 0) (h b) • f b) := by
      ext b v; rw [show derivWithin ψ (Set.Ici 0) (h b) = deriv ψ (h b) from (eq_or_ne b 0).elim
        (fun h0 ↦ by rw [h0, hh0, hψ0, derivWithin_Ici_zero_eq_deriv hψ0])
        (fun hb0 ↦ derivWithin_of_mem_nhds (hIoi hb0)), ← (h_grad b).gradient, toDual_gradient]
    rw [hfderiv]
    refine (InnerProductSpace.toDual ℝ E).continuous.comp (continuous_iff_continuousAt.2 fun b ↦ ?_)
    rcases eq_or_ne b 0 with rfl | hb0
    · have hψd : Tendsto (fun x ↦ derivWithin ψ (Set.Ici 0) (h x)) (𝓝 (0 : E)) (𝓝 0) := by
        conv_rhs => rw [← hψ0]
        exact (hψ_cont 0 le_rfl).tendsto.comp <|
          tendsto_nhdsWithin_iff.2 ⟨hh_tend0, Eventually.of_forall h_nonneg⟩
      have hnorm : Tendsto (fun x ↦ ‖derivWithin ψ (Set.Ici 0) (h x) • f x‖)
          (𝓝 (0 : E)) (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
          (by simpa using hψd.abs.mul_const M)
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _)
      simpa [ContinuousAt, hh0, hψ0] using tendsto_zero_iff_norm_tendsto_zero.2 hnorm
    · refine (((hψ_cont (h b) (h_nonneg b)).continuousAt (hIoi hb0)).comp
        hcont.continuousAt).smul (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        (TauCeti.eventually_forall_mem_subdifferential_norm_sub_le
          (Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) (hh_grad b hb0) (half_pos hε))
      exact ⟨δ, hδ, fun y hy ↦ (dist_eq_norm (f y) (f b)).symm ▸
        (hball hy (f y) (hf_sub y)).trans_lt (half_lt_self hε)⟩
  · simpa [hh0, derivWithin_Ici_zero_eq_deriv hψ0] using (h_grad 0).gradient

end RadialDecoupling

/-! ### 4. Radial Shifted-Loss Control (`lem:radial-control`) -/

section RadialControl

/-- Value of `scalarPsi β` at `0`. -/
@[simp] theorem scalarPsi_zero (β : ℝ) : scalarPsi β 0 = 0 := by simp [scalarPsi_apply]

/-- Derivative of `scalarPsi β` everywhere on `ℝ` when `β ≠ 0`. -/
theorem hasDerivAt_scalarPsi {β : ℝ} (hβ : β ≠ 0) (R : ℝ) :
    HasDerivAt (scalarPsi β) (1 - Real.exp (-R / β)) R := by
  rw [show scalarPsi β = fun x ↦ x + β * Real.exp (-x / β) - β from funext (scalarPsi_apply β)]
  have h1 : HasDerivAt (fun x : ℝ ↦ (-x) / β) (-β⁻¹) R := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' R).neg.mul_const β⁻¹
  have h2 : HasDerivAt (fun x : ℝ ↦ β * Real.exp (-x / β)) (-Real.exp (-R / β)) R := by
    convert (h1.exp).const_mul β using 1; field_simp [hβ]
  convert ((hasDerivAt_id' R).fun_add h2).sub_const β using 1

/-- `deriv (scalarPsi β) R = 1 - Real.exp (-R / β)` for `β ≠ 0`. -/
theorem deriv_scalarPsi {β : ℝ} (hβ : β ≠ 0) (R : ℝ) :
    deriv (scalarPsi β) R = 1 - Real.exp (-R / β) := (hasDerivAt_scalarPsi hβ R).deriv

/-- `scalarPsi β` is smooth on `ℝ`. -/
theorem contDiff_scalarPsi {n : ℕ∞ω} (β : ℝ) : ContDiff ℝ n (scalarPsi β) := by
  rw [show scalarPsi β = fun R ↦ R + β * Real.exp (-R / β) - β from funext (scalarPsi_apply β)]
  fun_prop

/-- `scalarPsi β` is convex on `ℝ` for `β > 0`. -/
theorem convexOn_scalarPsi {β : ℝ} (hβ : 0 < β) : ConvexOn ℝ Set.univ (scalarPsi β) := by
  have hd : deriv (scalarPsi β) = fun R ↦ 1 - Real.exp (-R / β) := funext (deriv_scalarPsi hβ.ne')
  refine convexOn_of_deriv2_nonneg convex_univ
    (contDiff_scalarPsi (n := 1) β).continuous.continuousOn
    (contDiff_scalarPsi (n := 1) β).differentiable_one.differentiableOn
    (by rw [interior_univ, hd]; exact Differentiable.differentiableOn (by fun_prop)) fun x _ ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, hd]
  have h1 : HasDerivAt (fun R : ℝ ↦ (-R) / β) (-β⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).neg.mul_const β⁻¹
  have h2 : HasDerivAt (fun R : ℝ ↦ 1 - Real.exp (-R / β)) (Real.exp (-x / β) / β) x := by
    convert h1.exp.const_sub 1 using 1; field_simp [hβ.ne']
  rw [h2.deriv]; positivity

/-- General radial control (`lem:radial-control`): for any norm `h` on `E`, `ψ` with
`0 ≤ ψ' ≤ 1` on `[0, ∞)`, and subgradient `fb` of `h` at `y`, the shifted loss `z = h θ + ⟪x, θ⟫_ℝ`
satisfies `0 ≤ z ≤ 2 h θ` and `D_{ψ ∘ h}(y - θ, y) ≤ z`. -/
theorem radial_control_general
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    (h_add : ∀ x y, h (x + y) ≤ h x + h y)
    {ψ ψ' : ℝ → ℝ} (hψ_deriv : ∀ t ≥ 0, HasDerivWithinAt ψ (ψ' t) (Set.Ici 0) t)
    (hψ_bounds : ∀ t ≥ 0, 0 ≤ ψ' t ∧ ψ' t ≤ 1)
    {y θ fb : E} (hfb : ∀ w, h w ≥ h y + ⟪fb, w - y⟫_ℝ) :
    let x := ψ' (h y) • fb; let z := h θ + ⟪x, θ⟫_ℝ
    0 ≤ z ∧ z ≤ 2 * h θ ∧ ψ (h (y - θ)) - ψ (h y) - ⟪x, -θ⟫_ℝ ≤ z := by
  intro x z; have hle := inner_subgrad_le_of_smul h_smul hfb
  have h_neg : h (-θ) = h θ := by simpa using h_smul (-1) θ
  have hneg : -h θ ≤ ⟪fb, θ⟫_ℝ := by
    have h0 := hle (-θ); rw [h_neg, inner_neg_right] at h0; linarith
  have hα := hψ_bounds (h y) (h_nonneg y)
  have hx_abs : |⟪x, θ⟫_ℝ| ≤ h θ := by
    rw [show x = ψ' (h y) • fb from rfl, inner_smul_left, RCLike.conj_to_real, abs_mul,
      abs_of_nonneg hα.1]
    nlinarith [abs_nonneg ⟪fb, θ⟫_ℝ, abs_le.2 ⟨hneg, hle θ⟩]
  have hmvt : ∀ {a b : ℝ}, 0 ≤ a → a < b → ∃ c ∈ Set.Ioo a b, ψ b - ψ a = ψ' c * (b - a) := by
    intro a b ha hab
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope ψ ψ' hab
      (fun t ht ↦ (hψ_deriv t (ha.trans ht.1)).continuousWithinAt.mono fun _ h ↦ ha.trans h.1)
      fun t ht ↦ (hψ_deriv t (ha.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt ht.1))
    exact ⟨c, hc, by rw [hs, div_mul_cancel₀ _ (sub_pos.2 hab).ne']⟩
  have hpsi_le : ψ (h (y - θ)) - ψ (h y) ≤ h θ := by
    rcases lt_trichotomy (h (y - θ)) (h y) with hlt | heq | hgt
    · obtain ⟨c, hc, hce⟩ := hmvt (h_nonneg (y - θ)) hlt
      nlinarith [(hψ_bounds c ((h_nonneg (y - θ)).trans hc.1.le)).1, h_nonneg θ, sub_pos.2 hlt]
    · rw [heq, sub_self]; exact h_nonneg θ
    · obtain ⟨c, hc, hce⟩ := hmvt (h_nonneg y) hgt
      have hrev := h_add y (-θ); rw [← sub_eq_add_neg, h_neg] at hrev
      nlinarith [(hψ_bounds c ((h_nonneg y).trans hc.1.le)).2, sub_pos.2 hgt]
  refine ⟨by linarith [(abs_le.1 hx_abs).1], by linarith [(abs_le.1 hx_abs).2], ?_⟩
  rw [inner_neg_right, sub_neg_eq_add]; dsimp only [z]; linarith

private lemma scalarBregman_le_of_lip_deriv {f f' : ℝ → ℝ} {a b L : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hL : ∀ x ∈ Set.Icc (min a b) (max a b), |f' x - f' b| ≤ L * |x - b|) :
    f a - f b - f' b * (a - b) ≤ L / 2 * (a - b) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ L / 2 * (x - b) ^ 2 - (f x - (f b + f' b * (x - b)))
  have hg_c : Continuous g := by
    have : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt; fun_prop
  have hg_d : ∀ x, HasDerivAt g (L * (x - b) - (f' x - f' b)) x := fun x ↦ by
    convert ((((hasDerivAt_id' x).sub_const b).pow 2).const_mul (L / 2)).fun_sub
      ((hf x).fun_sub ((((hasDerivAt_id' x).sub_const b).const_mul (f' b)).const_add (f b)))
      using 1; ring
  have hga : g b ≤ g a := by
    rcases le_or_gt b a with hba | hab
    · refine (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a) hg_c.continuousOn
        (fun x _ ↦ (hg_d x).hasDerivWithinAt) fun x hx ↦ ?_) ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
      rw [interior_Icc] at hx; rw [min_eq_right hba, max_eq_left hba] at hL
      linarith [(abs_le.1 (abs_of_nonneg (sub_nonneg.2 hx.1.le) ▸ hL x ⟨hx.1.le, hx.2.le⟩)).2]
    · refine (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_c.continuousOn
        (fun x _ ↦ (hg_d x).hasDerivWithinAt) fun x hx ↦ ?_) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
        hab.le
      rw [interior_Icc] at hx; rw [min_eq_left hab.le, max_eq_right hab.le] at hL
      linarith [(abs_le.1 (abs_of_nonpos (sub_nonpos.2 hx.2.le) ▸ hL x ⟨hx.1.le, hx.2.le⟩)).1]
  simp only [g, sub_self, sq, mul_zero, add_zero] at hga; linarith

/-- Exponential radial control (`lem:radial-control`): for `ψ = scalarPsi β` (`β > 0`),
`D_{ψ_β}(h(y - θ), h(y)) ≤ h(θ) * z / (2 * β)`. -/
theorem radial_control_exp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} (h_nonneg : ∀ x, 0 ≤ h x) (h_smul : ∀ (c : ℝ) (x : E), h (c • x) = |c| * h x)
    (h_add : ∀ x y, h (x + y) ≤ h x + h y)
    {β : ℝ} (hβ : 0 < β) {y θ fb : E} (hfb : ∀ w, h w ≥ h y + ⟪fb, w - y⟫_ℝ) :
    let x := deriv (scalarPsi β) (h y) • fb; let z := h θ + ⟪x, θ⟫_ℝ
    scalarBregman (scalarPsi β) (h (y - θ)) (h y) ≤ h θ * z / (2 * β) := by
  intro x z; set R := h y; set R' := h (y - θ); set s := h θ; have hs_nn := h_nonneg θ
  have h_neg : h (-θ) = s := by simpa using h_smul (-1) θ
  have hα_eq : deriv (scalarPsi β) R = 1 - Real.exp (-R / β) := deriv_scalarPsi hβ.ne' R
  have hα_nn : 0 ≤ 1 - Real.exp (-R / β) := sub_nonneg.2 <| Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (h_nonneg y)) hβ.le)
  have hsq : (R' - R) ^ 2 ≤ s ^ 2 := by
    have h1 := h_add y (-θ); rw [← sub_eq_add_neg, h_neg] at h1
    have h2 := h_add (y - θ) θ; rw [sub_add_cancel] at h2; nlinarith
  have hdiff_exp : ∀ {a b : ℝ}, a ≤ b →
      |1 - Real.exp (-b / β) - (1 - Real.exp (-a / β))| ≤ (Real.exp (-a / β) / β) * (b - a) := by
    intro a b hab
    rw [show 1 - Real.exp (-b / β) - (1 - Real.exp (-a / β)) = Real.exp (-a / β) - Real.exp (-b / β)
      by ring, abs_of_nonneg (sub_nonneg.2 <| Real.exp_le_exp.2 <|
        div_le_div_of_nonneg_right (neg_le_neg hab) hβ.le),
      show Real.exp (-b / β) = Real.exp (-a / β) * Real.exp (-(b - a) / β) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_one_sub]
    have h1 : 1 - Real.exp (-(b - a) / β) ≤ (b - a) / β := by
      linarith [Real.add_one_le_exp (-(b - a) / β), show -(b - a) / β = -((b - a) / β) by ring]
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
  have hzx : z = s + (1 - Real.exp (-R / β)) * ⟪fb, θ⟫_ℝ := by
    dsimp only [z, x]; rw [hα_eq, inner_smul_left, RCLike.conj_to_real]
  rw [scalarBregman_apply, hα_eq]
  rcases le_or_gt R R' with hRR' | hR'R
  · have hquad := scalarBregman_le_of_lip_deriv (a := R') (b := R) (L := Real.exp (-R / β) / β)
      (hasDerivAt_scalarPsi hβ.ne') fun u hu ↦ by
        rw [min_eq_right hRR', max_eq_left hRR'] at hu
        rw [abs_of_nonneg (sub_nonneg.2 hu.1)]; exact hdiff_exp hu.1
    have hle := inner_subgrad_le_of_smul h_smul hfb (-θ); rw [h_neg, inner_neg_right] at hle
    have hz_lower : Real.exp (-R / β) * s ≤ z := by rw [hzx]; nlinarith
    refine (hquad.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans ?_
    rw [show Real.exp (-R / β) / β / 2 * s ^ 2 = s * (Real.exp (-R / β) * s) / (2 * β) by ring]
    gcongr
  · have hquad := scalarBregman_le_of_lip_deriv (a := R') (b := R) (L := 1 / β)
      (hasDerivAt_scalarPsi hβ.ne') fun u hu ↦ by
        rw [min_eq_left hR'R.le, max_eq_right hR'R.le] at hu
        rw [abs_sub_comm, show u - R = -(R - u) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.2 hu.2)]
        have hexp1 : Real.exp (-u / β) ≤ 1 := Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ((h_nonneg (y - θ)).trans hu.1)) hβ.le)
        exact (hdiff_exp hu.2).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hexp1 hβ.le) (sub_nonneg.2 hu.2))
    have hstep := hfb (y - θ); have hay := inner_subgrad_eq_of_smul h_smul hfb
    rw [show y - θ - y = -θ by abel, inner_neg_right] at hstep
    have hz_lower : s ≤ z := by rw [hzx]; nlinarith [sub_pos.2 hR'R]
    refine (hquad.trans (mul_le_mul_of_nonneg_left hsq (by positivity))).trans ?_
    rw [show 1 / β / 2 * s ^ 2 = s * s / (2 * β) by ring]; gcongr

end RadialControl

end Papers.arxiv_2610_36097
