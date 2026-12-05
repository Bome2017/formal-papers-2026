module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Eigenbound
public import Papers.arxiv_2606_28454.Model
public import Papers.arxiv_2606_28454.Oscillatory

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Confocal Landscape, Optimality of Con-Focusing, and Depth of Focus

Formalization under standard Lean axioms of Section 3 (`sec:confocus`), Theorem 3
(`thm:landscape`), Theorem 4 (`thm:confocus`), Lemma 2 (`lem:dof`), Remark 2 (`rem:optics`),
Remark 5 (`rem:robust`), and Appendix D (`app:landscape`) of Marouan Mizmizi and Sanzhar
Yergaliev, *From Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field
MIMO* (`arXiv:2606.28454v1`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Harmonic Cap Integrals, Incomplete Fresnel Remainder, and Off-Ridge Bounds -/

private abbrev capInvAbs (m s : ℝ) : ℝ := if s = 0 then m else min m (1 / |s|)
private lemma continuous_capInvAbs {m : ℝ} (hm : 0 < m) : Continuous (capInvAbs m) := by
  have hfun : capInvAbs m = fun s ↦ (max m⁻¹ |s|)⁻¹ := by
    ext s; dsimp [capInvAbs]; rcases eq_or_ne s 0 with rfl | hs
    · simp [max_eq_left (inv_nonneg.mpr hm.le)]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
      rcases le_total m (1 / |s|) with h | h
      · rw [min_eq_left h, max_eq_left ((le_inv_comm₀ (abs_pos.mpr hs) hm).mpr
          (by simpa [one_div] using h)), inv_inv]
      · rw [min_eq_right h, max_eq_right ((inv_le_comm₀ hm (abs_pos.mpr hs)).mpr
          (by simpa [one_div] using h)), one_div]
  exact hfun ▸ Continuous.inv₀ (continuous_const.max continuous_abs) fun _ ↦
    (lt_of_lt_of_le (inv_pos.mpr hm) (le_max_left _ _)).ne'
private lemma capInvAbs_of_ne_zero (m : ℝ) {s : ℝ} (hs : s ≠ 0) :
    capInvAbs m s = min m (1 / |s|) := ite_eq_right_iff.mpr fun h ↦ (hs h).elim
private lemma capInvAbs_neg (m s : ℝ) : capInvAbs m (-s) = capInvAbs m s := by simp [capInvAbs]
private lemma capInvAbs_abs (m s : ℝ) : capInvAbs m |s| = capInvAbs m s := by simp [capInvAbs]
private lemma capInvAbs_le_left (m s : ℝ) : capInvAbs m s ≤ m := by
  dsimp [capInvAbs]; split_ifs; exacts [le_rfl, min_le_left _ _]
private lemma capInvAbs_anti {m x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    capInvAbs m y ≤ capInvAbs m x :=
  hx.eq_or_lt.elim (fun h ↦ h ▸ by simpa [capInvAbs] using capInvAbs_le_left m y) fun hx_pos ↦ by
    have hy : 0 < y := hx_pos.trans_le hxy
    rw [capInvAbs_of_ne_zero m hy.ne', capInvAbs_of_ne_zero m hx_pos.ne', abs_of_pos hy,
      abs_of_pos hx_pos]; exact min_le_min_left m (one_div_le_one_div_of_le hx_pos hxy)
private lemma integral_capInvAbs_zero_le {m L : ℝ} (hm : 0 < m) (hL : 0 ≤ L) :
    ∫ s in (0 : ℝ)..L, capInvAbs m s ≤ 1 + max 0 (Real.log (m * L)) := by
  have hc := continuous_capInvAbs hm
  have hbox : ∀ {b : ℝ}, 0 ≤ b → ∫ s in (0 : ℝ)..b, capInvAbs m s ≤ m * b := fun {b} hb ↦
    (intervalIntegral.integral_mono_on hb (hc.intervalIntegrable 0 b) intervalIntegrable_const
      fun _ _ ↦ capInvAbs_le_left m _).trans_eq (by simp [mul_comm])
  rcases le_or_gt (m * L) 1 with hsmall | hlarge
  · linarith [hbox hL, le_max_left 0 (Real.log (m * L))]
  · set δ := m⁻¹; have hδ : 0 < δ := inv_pos.mpr hm
    have hδL : δ < L := (inv_lt_iff_one_lt_mul₀ hm).mpr (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ L)]
    have h1 : ∫ s in (0 : ℝ)..δ, capInvAbs m s ≤ 1 := (hbox hδ.le).trans_eq (mul_inv_cancel₀ hm.ne')
    have hpos : ∀ s ∈ uIcc δ L, 0 < s := fun s hs ↦ hδ.trans_le ((uIcc_of_le hδL.le ▸ hs).1)
    have h2 : ∫ s in δ..L, capInvAbs m s = Real.log (m * L) := by
      rw [show ∫ s in δ..L, capInvAbs m s = ∫ s in δ..L, s⁻¹ from
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [capInvAbs_of_ne_zero m (hpos s hs).ne', abs_of_pos (hpos s hs), one_div,
            min_eq_right ((inv_anti₀ hδ ((uIcc_of_le hδL.le ▸ hs).1)).trans_eq (inv_inv m))],
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
          (fun s hs ↦ Real.hasDerivAt_log (hpos s hs).ne')
          ((continuousOn_inv₀.mono fun s hs ↦ (hpos s hs).ne').intervalIntegrable),
        show δ = m⁻¹ from rfl, Real.log_inv, sub_neg_eq_add, add_comm,
        ← Real.log_mul hm.ne' (hδ.trans hδL).ne']
    linarith [le_max_right 0 (Real.log (m * L))]
private lemma integral_capInvAbs_shift_le {m L c : ℝ} (hm : 0 < m) (hL : 0 ≤ L) :
    ∫ s in (c - L)..(c + L), capInvAbs m s ≤ 2 * (1 + max 0 (Real.log (m * L))) := by
  have hc := continuous_capInvAbs hm
  have hI : ∀ a b, IntervalIntegrable (capInvAbs m) volume a b := hc.intervalIntegrable
  have hev : ∀ a b : ℝ, ∫ s in a..b, capInvAbs m s = ∫ s in (-b)..(-a), capInvAbs m s := fun a b ↦
    by simpa only [neg_neg, capInvAbs_neg] using
      (intervalIntegral.integral_comp_neg (capInvAbs m) (a := -b) (b := -a)).symm
  have hsh : ∀ {a b t : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ t →
      ∫ s in (a + t)..(b + t), capInvAbs m s ≤ ∫ s in a..b, capInvAbs m s := fun {a b t} ha hab _ ↦
    (intervalIntegral.integral_comp_add_right (capInvAbs m) t (a := a) (b := b)).symm ▸
      intervalIntegral.integral_mono_on hab
        ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _) (hI _ _)
        fun s hs ↦ capInvAbs_anti (ha.trans hs.1) (by linarith)
  suffices hnn : ∀ {d : ℝ}, 0 ≤ d →
      ∫ s in (d - L)..(d + L), capInvAbs m s ≤ 2 * (1 + max 0 (Real.log (m * L))) from
    (le_total 0 c).elim hnn fun h ↦ by
      rw [hev, show -(c + L) = (-c) - L by ring, show -(c - L) = (-c) + L by ring]
      exact hnn (neg_nonneg.mpr h)
  intro d hd; rcases le_or_gt d L with hdL | hdL
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI (d - L) 0) (hI 0 (d + L)),
      ← intervalIntegral.integral_add_adjacent_intervals (hI 0 L) (hI L (d + L)),
      hev (d - L) 0, neg_zero, show -(d - L) = L - d by ring]
    have h0L := intervalIntegral.integral_add_adjacent_intervals (hI 0 (L - d)) (hI (L - d) L)
    have hdom := hsh (a := L - d) (b := L) (t := d) (by linarith) (by linarith) hd
    rw [sub_add_cancel, add_comm L d] at hdom; linarith [integral_capInvAbs_zero_le hm hL]
  · have hmono := hsh (a := 0) (b := 2 * L) (t := d - L) le_rfl (by linarith) (by linarith)
    rw [zero_add, show 2 * L + (d - L) = d + L by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hI 0 L) (hI L (2 * L))] at hmono
    have hdom2 := hsh (a := 0) (b := L) (t := L) le_rfl hL hL; rw [zero_add, ← two_mul] at hdom2
    linarith [integral_capInvAbs_zero_le hm hL]
private lemma integral_capInvAbs_affine_le {m p q : ℝ} (hm : 0 < m) (hp : 0 < p) :
    ∫ v in (-1 / 2 : ℝ)..(1 / 2), capInvAbs m (p * v + q) ≤
      (2 / p) * (1 + max 0 (Real.log (m * p / 2))) := by
  have h1 := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ capInvAbs m (s + q)) (a := -1 / 2) (b := 1 / 2) hp.ne'
  rw [smul_eq_mul, intervalIntegral.integral_comp_add_right (capInvAbs m) q,
    show p * (-1 / 2) + q = q - p / 2 by ring, show p * (1 / 2) + q = q + p / 2 by ring] at h1
  exact h1 ▸ (mul_le_mul_of_nonneg_left (integral_capInvAbs_shift_le hm (half_pos hp).le)
    (inv_nonneg.mpr hp.le)).trans_eq (by ring_nf)

private def fresnelHalfConst (A : ℝ) : ℂ :=
  ((Real.sqrt (Real.pi / |A|) / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < A then 1 else -1) : ℝ) : ℂ))
private lemma tendsto_integral_exp_quadratic_half {A : ℝ} (hA : A ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 (fresnelHalfConst A)) := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ))
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hev : ∀ R : ℝ, ∫ s in (-R)..R, f s = 2 * ∫ s in (0 : ℝ)..R, f s := fun R ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable (-R) 0) (hfc.intervalIntegrable 0 R), two_mul]
    exact congrArg (· + _)
      (by simpa [f] using (intervalIntegral.integral_comp_neg f (a := 0) (b := R)).symm)
  have hlim := (tendsto_integral_exp_quadratic_symm hA).const_mul ((2 : ℂ)⁻¹)
  rw [show (2 : ℂ)⁻¹ * ((Real.sqrt (Real.pi / |A|) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi / 4 * (if 0 < A then 1 else -1) : ℝ) : ℂ))) =
      fresnelHalfConst A by dsimp [fresnelHalfConst]; push_cast; ring] at hlim
  exact hlim.congr' (Eventually.of_forall fun R ↦ by
    dsimp only [f] at hev; rw [hev R, inv_mul_cancel_left₀ two_ne_zero])
private lemma norm_fresnelHalfConst_le {A : ℝ} :
    ‖fresnelHalfConst A‖ ≤ 9 / (10 * Real.sqrt |A|) := by
  dsimp [fresnelHalfConst]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp_I_mul_ofReal, mul_one, Real.sqrt_div Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≤ 9 / 5 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpi (Real.sqrt_nonneg _))
    zero_le_two).trans_eq (by ring)
private lemma norm_two_mul_fresnelHalfConst (A : ℝ) :
    ‖2 * fresnelHalfConst A‖ = Real.sqrt (Real.pi / |A|) := by
  rw [norm_mul, Complex.norm_ofNat, fresnelHalfConst, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp_I_mul_ofReal, mul_one]; ring
private lemma norm_integral_exp_quadratic_ray_pos_le {A r : ℝ} (hA : A ≠ 0) (hr : 0 < r) :
    ‖(∫ s in (0 : ℝ)..r, Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ))) -
        fresnelHalfConst A‖ ≤ min (3 / Real.sqrt |A|) (1 / (|A| * r)) := by
  have hAp : 0 < |A| := abs_pos.mpr hA; have hsqA : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr hAp
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ))
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have htail : ‖(∫ s in (0 : ℝ)..r, f s) - fresnelHalfConst A‖ ≤ 1 / (|A| * r) :=
    le_of_tendsto (tendsto_const_nhds.sub (tendsto_integral_exp_quadratic_half hA)).norm
      ((eventually_ge_atTop r).mono fun R hR ↦ by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (hfc.intervalIntegrable 0 r) (hfc.intervalIntegrable r R)
        rw [show (∫ s in (0 : ℝ)..r, f s) - ∫ s in (0 : ℝ)..R, f s = -∫ s in r..R, f s by
          linear_combination hsp, norm_neg]; exact norm_integral_exp_quadratic_off_zero_le hA hr hR)
  refine le_min ?_ htail; rcases le_or_gt r (1 / Real.sqrt |A|) with hsm | hlg
  · have hI : ‖∫ s in (0 : ℝ)..r, f s‖ ≤ r :=
      (intervalIntegral.norm_integral_le_integral_norm hr.le).trans_eq <| by
        rw [intervalIntegral.integral_congr fun _ _ ↦ Complex.norm_exp_I_mul_ofReal _]; simp
    exact (norm_sub_le _ _).trans ((add_le_add (hI.trans hsm) norm_fresnelHalfConst_le).trans
      ((by ring : 1 / Real.sqrt |A| + 9 / (10 * Real.sqrt |A|) = (19 / 10) / Real.sqrt |A|) ▸
        div_le_div_of_nonneg_right (by norm_num) hsqA.le))
  · exact htail.trans ((div_le_div_iff₀ (mul_pos hAp hr) hsqA).mpr
      (by nlinarith [(div_lt_iff₀ hsqA).mp hlg, Real.sq_sqrt hAp.le]))
private lemma norm_integral_exp_quadratic_ray_le {A x : ℝ} (hA : A ≠ 0) :
    ‖(∫ s in (0 : ℝ)..x, Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ))) -
        ((if 0 < x then (1 : ℂ) else if x < 0 then -1 else 0) * fresnelHalfConst A)‖ ≤
      capInvAbs (3 / Real.sqrt |A|) (|A| * x) := by
  have hAp : 0 < |A| := abs_pos.mpr hA
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ))
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx.not_gt h).elim, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      capInvAbs_of_ne_zero _ (mul_ne_zero hAp.ne' hx.ne), abs_mul, abs_of_pos hAp, abs_of_neg hx]
    have hodd : ∫ s in (0 : ℝ)..x, f s = -∫ s in (0 : ℝ)..(-x), f s :=
      neg_eq_iff_eq_neg.mp (by simpa [f, intervalIntegral.integral_symm 0 x] using
        (intervalIntegral.integral_comp_neg f (a := 0) (b := -x)).symm)
    rw [show (∫ s in (0 : ℝ)..x, f s) - -1 * fresnelHalfConst A =
        -((∫ s in (0 : ℝ)..(-x), f s) - fresnelHalfConst A) by rw [hodd]; ring, norm_neg]
    exact norm_integral_exp_quadratic_ray_pos_le hA (neg_pos.mpr hx)
  · simp [capInvAbs, le_of_lt (by positivity : 0 < 3 / Real.sqrt |A|)]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, one_mul,
      capInvAbs_of_ne_zero _ (mul_ne_zero hAp.ne' hx.ne'), abs_mul, abs_of_pos hAp, abs_of_pos hx]
    exact norm_integral_exp_quadratic_ray_pos_le hA hx
private def fresnelWindowLead (A u0 : ℝ) : ℂ :=
  if |u0| < 1 / 2 then 2 * fresnelHalfConst A else if |u0| = 1 / 2 then fresnelHalfConst A else 0
private lemma norm_incomplete_fresnel_window_le {A u0 : ℝ} (hA : A ≠ 0) :
    ‖(∫ u in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((A * (u - u0) ^ 2 : ℝ) : ℂ))) - fresnelWindowLead A u0‖ ≤
      capInvAbs (3 / Real.sqrt |A|) (A * (u0 + 1 / 2)) +
        capInvAbs (3 / Real.sqrt |A|) (A * (u0 - 1 / 2)) := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((A * s ^ 2 : ℝ) : ℂ))
  have hfc : Continuous f := by dsimp [f]; fun_prop
  rw [show (∫ u in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I * ((A * (u - u0) ^ 2 : ℝ) : ℂ))) =
      ∫ s in (-1 / 2 - u0)..(1 / 2 - u0), f s from intervalIntegral.integral_comp_sub_right f u0]
  set a := -1 / 2 - u0; set b := 1 / 2 - u0
  let sgn : ℝ → ℂ := fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0
  have hsp : ∫ s in a..b, f s = (∫ s in (0 : ℝ)..b, f s) - ∫ s in (0 : ℝ)..a, f s :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable 0 a) (hfc.intervalIntegrable a b))
  have hld : fresnelWindowLead A u0 = (sgn b - sgn a) * fresnelHalfConst A := by
    dsimp [fresnelWindowLead, sgn, a, b]; rcases lt_trichotomy |u0| (1 / 2) with hlt | heq | hgt
    · obtain ⟨_, _⟩ := abs_lt.mp hlt; split_ifs <;> first | linarith | ring
    · rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> norm_num
    · rcases abs_cases u0 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> first | linarith | ring
  have hray : ∀ x : ℝ, ‖(∫ s in (0 : ℝ)..x, f s) - sgn x * fresnelHalfConst A‖ ≤
      capInvAbs (3 / Real.sqrt |A|) (A * (-x)) := fun x ↦
    (norm_integral_exp_quadratic_ray_le hA).trans_eq <| by
      rw [← capInvAbs_abs _ (|A| * x), ← capInvAbs_abs _ (A * (-x)),
        abs_mul, abs_abs, abs_mul, abs_neg]
  rw [hsp, hld, show (∫ s in (0 : ℝ)..b, f s) - (∫ s in (0 : ℝ)..a, f s) -
      (sgn b - sgn a) * fresnelHalfConst A = ((∫ s in (0 : ℝ)..b, f s) -
      sgn b * fresnelHalfConst A) - ((∫ s in (0 : ℝ)..a, f s) - sgn a * fresnelHalfConst A) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add (hray b) (hray a)).trans_eq (by
    rw [add_comm, show -a = u0 + 1 / 2 by dsimp [a]; ring,
      show -b = u0 - 1 / 2 by dsimp [b]; ring]))

private def fresnelUStar (NF A α v : ℝ) : ℝ := -(Real.pi * NF * v + α / 2) / A
private def fresnelWinLo (NF A α : ℝ) : ℝ :=
  max (-1 / 2) (min (1 / 2) ((-α / 2 - |A| / 2) / (Real.pi * NF)))
private def fresnelWinHi (NF A α : ℝ) : ℝ :=
  max (-1 / 2) (min (1 / 2) ((-α / 2 + |A| / 2) / (Real.pi * NF)))
private def fresnelInner (NF A α v : ℝ) : ℂ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2),
    Complex.exp (Complex.I * ((A * (u - fresnelUStar NF A α v) ^ 2 : ℝ) : ℂ))
private lemma fresnelWinLo_le_hi {NF : ℝ} (hNF : 0 < NF) (A α : ℝ) :
    fresnelWinLo NF A α ≤ fresnelWinHi NF A α :=
  max_le_max_left (-1 / 2) (min_le_min_left (1 / 2)
    (div_le_div_of_nonneg_right (by linarith [abs_nonneg A]) (mul_pos Real.pi_pos hNF).le))
private lemma fieldIntegral_complete_square_A {NF A B α β : ℝ} (hA : A ≠ 0) :
    fieldIntegral NF A B α β =
      Complex.exp (Complex.I * ((-α ^ 2 / (4 * A) : ℝ) : ℂ)) *
        ∫ v in (-1 / 2 : ℝ)..(1 / 2), fresnelInner NF A α v *
          Complex.exp (Complex.I * (((omegaDet NF A B / A) * v ^ 2 +
            (β - Real.pi * NF * α / A) * v : ℝ) : ℂ)) := by
  rw [fieldIntegral_swap, fieldIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_; dsimp [fresnelInner, fresnelUStar]
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← Complex.exp_add, ← Complex.exp_add, residualPhaseWithOffset_def, residualPhase_def,
    omegaDet_def]; congr 1; push_cast; field_simp [hA]; ring
private lemma integral_fresnelWindowLead_eq {NF A α : ℝ} (hNF : 0 < NF) (hA : A ≠ 0)
    (g : ℝ → ℂ) (hg : Continuous g) :
    IntervalIntegrable (fun v ↦ fresnelWindowLead A (fresnelUStar NF A α v) * g v)
        volume (-1 / 2) (1 / 2) ∧
      ∫ v in (-1 / 2 : ℝ)..(1 / 2), fresnelWindowLead A (fresnelUStar NF A α v) * g v =
        2 * fresnelHalfConst A * ∫ v in (fresnelWinLo NF A α)..(fresnelWinHi NF A α), g v := by
  have hpi : 0 < Real.pi * NF := mul_pos Real.pi_pos hNF; have hAp : 0 < |A| := abs_pos.mpr hA
  set L₁ := (-α / 2 - |A| / 2) / (Real.pi * NF); set L₂ := (-α / 2 + |A| / 2) / (Real.pi * NF)
  set v₁ := fresnelWinLo NF A α; set v₂ := fresnelWinHi NF A α
  have huLt : ∀ v : ℝ, |fresnelUStar NF A α v| < 1 / 2 ↔ v ∈ Ioo L₁ L₂ := fun v ↦ by
    dsimp [fresnelUStar, L₁, L₂]; rw [abs_div, abs_neg, div_lt_iff₀ hAp,
      show 1 / 2 * |A| = |A| / 2 by ring, abs_lt, Set.mem_Ioo, div_lt_iff₀ hpi, lt_div_iff₀ hpi]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have huEq : ∀ v : ℝ, |fresnelUStar NF A α v| = 1 / 2 → v = L₁ ∨ v = L₂ := fun v hv ↦ by
    dsimp [fresnelUStar, L₁, L₂] at hv ⊢
    rw [abs_div, abs_neg, div_eq_iff hAp.ne', show 1 / 2 * |A| = |A| / 2 by ring] at hv
    exact (eq_or_eq_neg_of_abs_eq hv).elim (fun _ ↦ Or.inr ((eq_div_iff hpi.ne').mpr (by linarith)))
      (fun _ ↦ Or.inl ((eq_div_iff hpi.ne').mpr (by linarith)))
  let h : ℝ → ℂ := (Ioo v₁ v₂).indicator (fun v ↦ 2 * fresnelHalfConst A * g v)
  have hh : IntervalIntegrable h volume (-1 / 2) (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr <|
      (((continuous_const.mul hg).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioo
  have hae : ∀ᵐ v ∂volume, v ∈ uIoc (-1 / 2 : ℝ) (1 / 2) →
      fresnelWindowLead A (fresnelUStar NF A α v) * g v = h v :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr
      ((Set.toFinite ({L₁, L₂, v₁, v₂} : Set ℝ)).measure_zero volume)) fun v hv hmem ↦ by
      rw [uIoc_of_le (by norm_num)] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      obtain ⟨hvL₁, hvL₂, hvv₁, hvv₂⟩ := hv; dsimp [fresnelWindowLead, h]
      have hiff : |fresnelUStar NF A α v| < 1 / 2 ↔ v ∈ Ioo v₁ v₂ := by
        rw [huLt]; dsimp [v₁, v₂, fresnelWinLo, fresnelWinHi]
        exact ⟨fun hvL ↦ ⟨lt_of_le_of_ne (max_le hmem.1.le ((min_le_right _ _).trans hvL.1.le))
            (Ne.symm hvv₁), lt_of_le_of_ne (le_max_of_le_right (le_min hmem.2 hvL.2.le)) hvv₂⟩,
          fun hvv ↦ ⟨(min_lt_iff.mp (lt_of_not_ge fun hle ↦
            not_lt_of_ge (le_max_of_le_right hle : v ≤ max (-1 / 2) (min (1 / 2) L₁)) hvv.1)).elim
              (fun _ ↦ by linarith [hmem.2]) id,
            ((lt_max_iff.mp hvv.2).elim (fun _ ↦ by linarith [hmem.1]) id).trans_le
              (min_le_right _ _)⟩⟩
      by_cases hlt : |fresnelUStar NF A α v| < 1 / 2
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, Set.indicator_of_mem (hiff.mp hlt)]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim,
          ite_eq_right_iff.mpr fun heq ↦ ((huEq v heq).elim hvL₁ hvL₂).elim, zero_mul,
          Set.indicator_of_notMem (mt hiff.mpr hlt)]
  refine ⟨hh.congr_ae (((ae_restrict_iff' measurableSet_uIoc).mpr hae).mono fun _ h ↦ h.symm), ?_⟩
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    setIntegral_indicator measurableSet_Ioo,
    show Ioc (-1 / 2 : ℝ) (1 / 2) ∩ Ioo v₁ v₂ = Ioo v₁ v₂ from
      Set.inter_eq_right.mpr fun x hx ↦ ⟨(le_max_left _ _).trans_lt hx.1,
        (hx.2.trans_le (max_le (by norm_num) (min_le_left _ _))).le⟩,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (fresnelWinLo_le_hi hNF A α),
    intervalIntegral.integral_const_mul]
private lemma norm_fresnelWindow_sub_lead_le {NF A α : ℝ} (hNF : 0 < NF) (hA : A ≠ 0)
    (g : ℝ → ℂ) (hg : Continuous g) (hg1 : ∀ v : ℝ, ‖g v‖ = 1) :
    ‖(∫ v in (-1 / 2 : ℝ)..(1 / 2), fresnelInner NF A α v * g v) -
        2 * fresnelHalfConst A * ∫ v in (fresnelWinLo NF A α)..(fresnelWinHi NF A α), g v‖ ≤
      (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |A|)))) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hpi := mul_pos Real.pi_pos hNF
  have hΨg : IntervalIntegrable (fun v ↦ fresnelInner NF A α v * g v) volume (-1 / 2) (1 / 2) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by dsimp [fresnelUStar]; fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((A * (p.2 - fresnelUStar NF A α p.1) ^ 2 : ℝ) : ℂ)))
      (-1 / 2) (1 / 2)).mul hg).intervalIntegrable _ _
  obtain ⟨hld_int, hld_eq⟩ := integral_fresnelWindowLead_eq (A := A) (α := α) hNF hA g hg
  have hrem : IntervalIntegrable
      (fun v ↦ (fresnelInner NF A α v - fresnelWindowLead A (fresnelUStar NF A α v)) * g v)
      volume (-1 / 2) (1 / 2) := by simpa only [sub_mul] using hΨg.sub hld_int
  rw [← hld_eq, ← intervalIntegral.integral_sub hΨg hld_int,
    intervalIntegral.integral_congr fun v _ ↦ (sub_mul _ _ _).symm]
  set m := 3 / Real.sqrt |A|; have hm : 0 < m := by dsimp [m]; positivity
  have hcInt : ∀ q, IntervalIntegrable (fun v ↦ capInvAbs m ((Real.pi * NF) * v + q))
      volume (-1 / 2) (1 / 2) :=
    fun _ ↦ ((continuous_capInvAbs hm).comp (by fun_prop)).intervalIntegrable _ _
  exact (intervalIntegral.integral_add (hcInt (α / 2 - A / 2)) (hcInt (α / 2 + A / 2)) ▸
    (intervalIntegral.norm_integral_le_integral_norm hle).trans
      (intervalIntegral.integral_mono hle hrem.norm ((hcInt _).add (hcInt _)) fun v ↦ by
        rw [norm_mul, hg1 v, mul_one]
        have hwin := norm_incomplete_fresnel_window_le (A := A) (u0 := fresnelUStar NF A α v) hA
        rw [show A * (fresnelUStar NF A α v + 1 / 2) = -((Real.pi * NF) * v + (α / 2 - A / 2))
              by dsimp [fresnelUStar]; field_simp [hA]; ring, capInvAbs_neg,
            show A * (fresnelUStar NF A α v - 1 / 2) = -((Real.pi * NF) * v + (α / 2 + A / 2))
              by dsimp [fresnelUStar]; field_simp [hA]; ring, capInvAbs_neg] at hwin
        exact hwin)).trans <| (add_le_add (integral_capInvAbs_affine_le hm hpi)
    (integral_capInvAbs_affine_le hm hpi)).trans_eq <| by
      rw [show m * (Real.pi * NF) / 2 = 3 * Real.pi * NF / (2 * Real.sqrt |A|) by dsimp [m]; ring]
      ring

/-- Off-ridge uniform upper bound on the continuous field integral for `A ≠ 0` and
`omegaDet NF A B ≠ 0`, uniform across all transverse offsets `α, β : ℝ`. -/
theorem norm_fieldIntegral_offRidge_le_of_A_ne_zero {NF A B : ℝ} (hNF : 0 < NF) (hA : A ≠ 0)
    (hdet : omegaDet NF A B ≠ 0) (α β : ℝ) :
    ‖fieldIntegral NF A B α β‖ ≤
      4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| +
        (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |A|)))) := by
  let g : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * (((omegaDet NF A B / A) * v ^ 2 +
    (β - Real.pi * NF * α / A) * v : ℝ) : ℂ))
  have hrem := norm_fresnelWindow_sub_lead_le (α := α) hNF hA g (by dsimp [g]; fun_prop)
    fun _ ↦ Complex.norm_exp_I_mul_ofReal _
  have hlead : ‖2 * fresnelHalfConst A * ∫ v in (fresnelWinLo NF A α)..(fresnelWinHi NF A α), g v‖ ≤
      4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| := by
    rw [norm_mul, norm_two_mul_fresnelHalfConst]
    exact (mul_le_mul_of_nonneg_left (norm_integral_exp_quadratic_subinterval_le
      (b := omegaDet NF A B / A) (β := β - Real.pi * NF * α / A)
      (div_ne_zero hdet hA) (fresnelWinLo_le_hi hNF A α)) (Real.sqrt_nonneg _)).trans_eq <| by
        rw [abs_div, Real.sqrt_div (abs_nonneg _), Real.sqrt_div Real.pi_pos.le]
        field_simp [(Real.sqrt_pos.mpr (abs_pos.mpr hA)).ne',
          (Real.sqrt_pos.mpr (abs_pos.mpr hdet)).ne']
  rw [fieldIntegral_complete_square_A (B := B) (α := α) (β := β) hA, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  exact (norm_le_insert' _ _).trans (add_le_add hlead hrem)

/-- Symmetric off-ridge uniform upper bound via `fieldIntegral_swap` when `B ≠ 0`. -/
theorem norm_fieldIntegral_offRidge_le_of_B_ne_zero {NF A B : ℝ} (hNF : 0 < NF) (hB : B ≠ 0)
    (hdet : omegaDet NF A B ≠ 0) (α β : ℝ) :
    ‖fieldIntegral NF A B α β‖ ≤
      4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| +
        (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |B|)))) := by
  have hsw : omegaDet NF B A = omegaDet NF A B := by rw [omegaDet_def, omegaDet_def]; ring
  rw [fieldIntegral_swap, ← hsw]
  exact norm_fieldIntegral_offRidge_le_of_A_ne_zero hNF hB (hsw ▸ hdet) β α

private lemma norm_integral_exp_linear_unit_le (γ : ℝ) :
    ‖∫ v in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I * ((γ * v : ℝ) : ℂ))‖ ≤
      capInvAbs 1 (γ / 2) := by
  have h1 : ‖∫ v in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I * ((γ * v : ℝ) : ℂ))‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq <| by
      rw [intervalIntegral.integral_congr fun _ _ ↦ Complex.norm_exp_I_mul_ofReal _]; simp; norm_num
  rcases eq_or_ne γ 0 with rfl | hγ
  · simpa [capInvAbs] using h1
  · rw [capInvAbs_of_ne_zero 1 (div_ne_zero hγ two_ne_zero)]; refine le_min h1 ?_
    have hden : Complex.I * (γ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hγ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.exp (Complex.I * ((γ * x : ℝ) : ℂ)) / (Complex.I * (γ : ℂ)))
      (fun v _ ↦ (((by simpa using (hasDerivAt_id v).const_mul γ :
          HasDerivAt (fun x : ℝ ↦ γ * x) γ v).ofReal_comp.const_mul
          Complex.I).cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hden))
      ((by fun_prop : Continuous fun v : ℝ ↦
        Complex.exp (Complex.I * ((γ * v : ℝ) : ℂ))).intervalIntegrable (-1 / 2) (1 / 2)),
      ← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), one_div_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq <| by
      rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num) (abs_nonneg γ)
private lemma norm_fieldIntegral_of_inner_cap_le {NF A B α β C : ℝ} (hNF : 0 < NF) (hC : 0 ≤ C)
    (hinner : ∀ v : ℝ, ‖∫ u in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((A * u ^ 2 + (2 * Real.pi * NF * v + α) * u : ℝ) : ℂ))‖ ≤
      C * capInvAbs 1 ((Real.pi * NF) * v + α / 2)) :
    ‖fieldIntegral NF A B α β‖ ≤
      C * ((2 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * NF / 2)))) := by
  let f : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * ((B * v ^ 2 + β * v : ℝ) : ℂ)) *
    ∫ u in (-1 / 2 : ℝ)..(1 / 2),
      Complex.exp (Complex.I * ((A * u ^ 2 + (2 * Real.pi * NF * v + α) * u : ℝ) : ℂ))
  have hrew : fieldIntegral NF A B α β = ∫ v in (-1 / 2 : ℝ)..(1 / 2), f v := by
    rw [fieldIntegral_swap, fieldIntegral_def]; refine intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp [f]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Complex.exp_add, residualPhaseWithOffset_def, residualPhase_def]; congr 1; push_cast; ring
  have hfc : Continuous f := (by fun_prop : Continuous fun v : ℝ ↦
      Complex.exp (Complex.I * ((B * v ^ 2 + β * v : ℝ) : ℂ))).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I *
        ((A * p.2 ^ 2 + (2 * Real.pi * NF * p.1 + α) * p.2 : ℝ) : ℂ))) (-1 / 2) (1 / 2))
  have hcap := ((continuous_const (y := C)).mul ((continuous_capInvAbs zero_lt_one).comp
    (by fun_prop : Continuous fun v : ℝ ↦ (Real.pi * NF) * v + α / 2))).intervalIntegrable
      (μ := volume) (-1 / 2) (1 / 2)
  have haff := integral_capInvAbs_affine_le (m := 1) (p := Real.pi * NF) (q := α / 2)
    zero_lt_one (mul_pos Real.pi_pos hNF); rw [one_mul] at haff; rw [hrew]
  exact ((intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono (by norm_num) (hfc.norm.intervalIntegrable _ _) hcap fun v ↦
        by dsimp [f]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]; exact hinner v)).trans
    ((intervalIntegral.integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left haff hC))

/-- Uniform focusing-family offset bound (`A = B = 0`) across all linear offsets `α, β : ℝ`. -/
theorem norm_fieldIntegral_focusing_offset_le {NF : ℝ} (hNF : 0 < NF) (α β : ℝ) :
    ‖fieldIntegral NF 0 0 α β‖ ≤
      (2 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * NF / 2))) := by
  simpa only [one_mul] using norm_fieldIntegral_of_inner_cap_le (A := 0) (B := 0) (α := α) (β := β)
    hNF zero_le_one fun v ↦ by
      simpa only [zero_mul, zero_add, one_mul,
        show (Real.pi * NF) * v + α / 2 = (2 * Real.pi * NF * v + α) / 2 by ring] using
        norm_integral_exp_linear_unit_le (2 * Real.pi * NF * v + α)

/-- Off-ridge continuous gain bound when `A ≠ 0`, uniform in all transverse offsets `(α, β)`. -/
theorem continuousGain_offRidge_le_of_A_ne_zero {NF A B : ℝ} (hNF : 0 < NF) (hA : A ≠ 0)
    (hdet : omegaDet NF A B ≠ 0) (α β : ℝ) :
    continuousGain NF A B α β ≤
      (4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| +
        (4 / (Real.pi * NF)) *
          (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |A|))))) ^ 2 :=
  continuousGain_def _ _ _ _ _ ▸ pow_le_pow_left₀ (norm_nonneg _)
    (norm_fieldIntegral_offRidge_le_of_A_ne_zero hNF hA hdet α β) 2
/-- Off-ridge continuous gain bound when `B ≠ 0`, uniform in all transverse offsets `(α, β)`. -/
theorem continuousGain_offRidge_le_of_B_ne_zero {NF A B : ℝ} (hNF : 0 < NF) (hB : B ≠ 0)
    (hdet : omegaDet NF A B ≠ 0) (α β : ℝ) :
    continuousGain NF A B α β ≤
      (4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| +
        (4 / (Real.pi * NF)) *
          (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |B|))))) ^ 2 :=
  continuousGain_def _ _ _ _ _ ▸ pow_le_pow_left₀ (norm_nonneg _)
    (norm_fieldIntegral_offRidge_le_of_B_ne_zero hNF hB hdet α β) 2
/-- Focusing-family continuous gain bound (`A = B = 0`), uniform in `(α, β)`. -/
theorem continuousGain_focusing_offset_le {NF : ℝ} (hNF : 0 < NF) (α β : ℝ) :
    continuousGain NF 0 0 α β ≤
      ((2 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * NF / 2)))) ^ 2 :=
  continuousGain_def _ _ _ _ _ ▸ pow_le_pow_left₀ (norm_nonneg _)
    (norm_fieldIntegral_focusing_offset_le hNF α β) 2

/-- Complete off-ridge landscape upper bounds uniformly in `(α, β)`. -/
theorem theorem_landscape_part_c {NF : ℝ} (hNF : 0 < NF) (α β : ℝ) :
    (∀ {A B : ℝ}, A ≠ 0 → omegaDet NF A B ≠ 0 →
      continuousGain NF A B α β ≤
        (4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| +
          (4 / (Real.pi * NF)) *
            (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |A|))))) ^ 2) ∧
    (∀ {A B : ℝ}, B ≠ 0 → omegaDet NF A B ≠ 0 →
      continuousGain NF A B α β ≤
        (4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| +
          (4 / (Real.pi * NF)) *
            (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |B|))))) ^ 2) ∧
    continuousGain NF 0 0 α β ≤
      ((2 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * NF / 2)))) ^ 2 :=
  ⟨fun hA hdet ↦ continuousGain_offRidge_le_of_A_ne_zero hNF hA hdet α β,
    fun hB hdet ↦ continuousGain_offRidge_le_of_B_ne_zero hNF hB hdet α β,
    continuousGain_focusing_offset_le hNF α β⟩

/-! ### Part 2: On-Ridge Reduction and the Confocal Landscape -/

/-- On the confocal ridge `A = π NF τ`, `B = π NF / τ` (`τ ≠ 0`), the residual quadratic phase
collapses to the exact square `(π NF / τ) * (τ * u + v)^2`. -/
theorem residualPhase_ridge (NF : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (u v : ℝ) :
    residualPhase NF (Real.pi * NF * τ) (Real.pi * NF / τ) u v =
      (Real.pi * NF / τ) * (τ * u + v) ^ 2 := by rw [residualPhase_def]; field_simp [hτ]; ring

private def ridgeVirtualLink {NF τ : ℝ} (hNF : 0 < NF) (hτ : 0 < τ) : LinearApertureLink where
  txApertureLen := Real.sqrt (NF * τ); rxApertureLen := Real.sqrt (NF / τ)
  distance := 1; wavelength := 1
  txApertureLen_pos := Real.sqrt_pos.mpr (mul_pos hNF hτ)
  rxApertureLen_pos := Real.sqrt_pos.mpr (div_pos hNF hτ)
  distance_pos := one_pos; wavelength_pos := one_pos
private lemma symRatio_inv (ρ : ℝ) : symRatio ρ⁻¹ = symRatio ρ := by
  by_cases hρ : ρ = 0 <;> [ (subst hρ; simp [symRatio_def]);
    (rw [symRatio_def, symRatio_def]; field_simp [hρ]; ring) ]
private lemma steeringGain_inv (NF ρ : ℝ) : steeringGain NF ρ⁻¹ = steeringGain NF ρ := by
  simp only [steeringGain_def, steeringAmp_def, nuPlusParam_def, nuMinusParam_def, symRatio_inv]

/-- Exact on-ridge reduction to `steeringGain`: for every `NF > 0` and `τ > 0`, the continuous
gain on the confocal ridge `A = π NF τ`, `B = π NF / τ` equals `steeringGain NF (min τ τ⁻¹)`. -/
theorem continuousGain_ridge_eq_steeringGain {NF τ : ℝ} (hNF : 0 < NF) (hτ : 0 < τ) :
    continuousGain NF (Real.pi * NF * τ) (Real.pi * NF / τ) 0 0 =
      steeringGain NF (min τ τ⁻¹) := by
  let L := ridgeVirtualLink hNF hτ; have hst := continuousGain_steering_eq L
  rw [show fresnelNumber L = NF by
        rw [fresnelNumber_def]; dsimp only [L, ridgeVirtualLink]
        rw [mul_one, div_one, ← Real.sqrt_mul (mul_pos hNF hτ).le,
          show NF * τ * (NF / τ) = NF ^ 2 by field_simp [hτ.ne'], Real.sqrt_sq hNF.le],
      show txFresnelNumber L = NF * τ by
        simp [txFresnelNumber_def, L, ridgeVirtualLink, Real.sq_sqrt (mul_pos hNF hτ).le],
      show rxFresnelNumber L = NF / τ by
        simp [rxFresnelNumber_def, L, ridgeVirtualLink, Real.sq_sqrt (div_pos hNF hτ).le],
      show apertureRatio L = τ⁻¹ by
        rw [apertureRatio_def]; dsimp only [L, ridgeVirtualLink]
        rw [← Real.sqrt_div (div_pos hNF hτ).le,
          show NF / τ / (NF * τ) = (τ⁻¹) ^ 2 by field_simp [hNF.ne', hτ.ne'],
          Real.sqrt_sq (inv_pos.mpr hτ).le]] at hst
  rw [continuousGain_neg, neg_zero, show -(Real.pi * NF * τ) = -Real.pi * (NF * τ) by ring,
    show -(Real.pi * NF / τ) = -Real.pi * (NF / τ) by ring, hst]
  rcases min_choice τ τ⁻¹ with hmin | hmin <;> rw [hmin]; rw [steeringGain_inv]

/-- Negative-branch on-ridge identity: `continuousGain NF (-π NF τ) (-π NF / τ) 0 0 =
steeringGain NF (min τ τ⁻¹)` for all `NF > 0`, `τ > 0`. -/
theorem continuousGain_neg_ridge_eq_steeringGain {NF τ : ℝ} (hNF : 0 < NF) (hτ : 0 < τ) :
    continuousGain NF (-(Real.pi * NF * τ)) (-(Real.pi * NF / τ)) 0 0 =
      steeringGain NF (min τ τ⁻¹) := by
  rw [← continuousGain_ridge_eq_steeringGain hNF hτ]
  simpa using (continuousGain_neg NF (Real.pi * NF * τ) (Real.pi * NF / τ) 0 0).symm

private lemma norm_mul_steeringPhi_sub_asymp_le {ν : ℝ} (hν : 0 ≤ ν) :
    ‖(ν : ℂ) * steeringPhi ν - ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.sqrt ν : ℂ)‖ ≤
      4 / Real.pi := by
  rcases hν.eq_or_lt with rfl | hν_pos
  · simp only [ofReal_zero, steeringPhi_zero, mul_one, Real.sqrt_zero, mul_zero, sub_self,
      norm_zero]; positivity
  · rw [steeringPhi_of_ne_zero hν_pos.ne', mul_sub]
    set s := Real.sqrt (2 * ν); have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos two_pos hν_pos)
    set z := Complex.exp (-Complex.I * ((Real.pi * ν : ℝ) : ℂ))
    have h1 : (ν : ℂ) * ((Real.sqrt (2 / ν) : ℂ) * fresnelF s) = (s : ℂ) * fresnelF s := by
      rw [← mul_assoc]; congr 1; exact_mod_cast (by
        nth_rw 1 [← Real.sqrt_sq hν_pos.le]; rw [← Real.sqrt_mul (sq_nonneg ν),
          show ν ^ 2 * (2 / ν) = 2 * ν by field_simp [hν_pos.ne']] : ν * Real.sqrt (2 / ν) = s)
    have h2 : (ν : ℂ) * ((1 - z) / (Complex.I * ((Real.pi * ν : ℝ) : ℂ))) =
        (1 - z) / (Complex.I * Real.pi) := by
      rw [Complex.ofReal_mul]; field_simp [Complex.I_ne_zero,
        Complex.ofReal_ne_zero.mpr Real.pi_pos.ne', Complex.ofReal_ne_zero.mpr hν_pos.ne']
    have h3 : ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.sqrt ν : ℂ) =
        (s : ℂ) * ((1 - Complex.I) / 2) := by
      dsimp [s]; rw [Real.sqrt_mul zero_le_two ν]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne']
      linear_combination -(1 - Complex.I) * ↑√ν *
        (by exact_mod_cast Real.sq_sqrt zero_le_two : (Real.sqrt 2 : ℂ) ^ 2 = 2)
    rw [h1, h2, h3, show (s : ℂ) * fresnelF s - (1 - z) / (Complex.I * Real.pi) -
        (s : ℂ) * ((1 - Complex.I) / 2) =
        (s : ℂ) * (fresnelF s - (1 - Complex.I) / 2) - (1 - z) / (Complex.I * Real.pi) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add
      (show ‖(s : ℂ) * (fresnelF s - (1 - Complex.I) / 2)‖ ≤ 2 / Real.pi by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact (mul_le_mul_of_nonneg_left (norm_fresnelF_sub_limit_le hs) hs.le).trans_eq
          (by field_simp [hs.ne', Real.pi_pos.ne']))
      (show ‖(1 - z) / (Complex.I * Real.pi)‖ ≤ 2 / Real.pi by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) Real.pi_pos.le
        rw [norm_one, show z = Complex.exp (Complex.I * ((-(Real.pi * ν) : ℝ) : ℂ)) by
          dsimp [z]; congr 1; push_cast; ring, Complex.norm_exp_I_mul_ofReal]; norm_num)).trans_eq
      (by ring))
private lemma sqrt_nuPlusParam_sub_sqrt_nuMinusParam {NF ρ : ℝ} (hNF : 0 ≤ NF) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    Real.sqrt (nuPlusParam NF ρ) - Real.sqrt (nuMinusParam NF ρ) = Real.sqrt (ρ * NF) := by
  have hp : nuPlusParam NF ρ = NF * (1 + ρ) ^ 2 / (4 * ρ) := by
    rw [nuPlusParam_def, symRatio_def]; field_simp [hρ0.ne']; ring
  have hm : nuMinusParam NF ρ = NF * (1 - ρ) ^ 2 / (4 * ρ) := by
    rw [nuMinusParam_def, symRatio_def]; field_simp [hρ0.ne']; ring
  rw [hp, hm, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_mul hNF,
    Real.sqrt_mul hNF, Real.sqrt_sq (by linarith), Real.sqrt_sq (sub_nonneg.mpr hρ1),
    Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    Real.sqrt_mul hρ0.le, ← sub_div,
    show Real.sqrt NF * (1 + ρ) - Real.sqrt NF * (1 - ρ) =
      2 * Real.sqrt NF * (Real.sqrt ρ * Real.sqrt ρ) by rw [Real.mul_self_sqrt hρ0.le]; ring]
  field_simp [(Real.sqrt_pos.mpr hρ0).ne']
private lemma norm_asymp_lead_div {x NF : ℝ} (hNF : 0 < NF) :
    ‖((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.sqrt x : ℂ) / (NF : ℂ)‖ =
      Real.sqrt x / NF := by
  have hc : ‖(1 - Complex.I) / (Real.sqrt 2 : ℂ)‖ = 1 := by
    have hsq : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
    rw [norm_div, show ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 by
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)], Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_self (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [norm_div, norm_mul, hc, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg x), Complex.norm_real, Real.norm_of_nonneg hNF.le]

private lemma abs_norm_steeringAmp_sub_sqrt_le {NF ρ : ℝ} (hNF : 0 < NF) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    |‖steeringAmp NF ρ‖ - Real.sqrt (ρ / NF)| ≤ 8 / (Real.pi * NF) := by
  rw [steeringAmp_of_ne_zero hNF.ne']; set c : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
  set np := nuPlusParam NF ρ; set nm := nuMinusParam NF ρ
  let Lead : ℂ := c * ((Real.sqrt (ρ * NF) : ℝ) : ℂ) / (NF : ℂ)
  have hLead : ‖Lead‖ = Real.sqrt (ρ / NF) := by
    rw [norm_asymp_lead_div hNF, Real.sqrt_mul hρ0.le, Real.sqrt_div hρ0.le]
    nth_rw 2 [← Real.mul_self_sqrt hNF.le]; field_simp [(Real.sqrt_pos.mpr hNF).ne']
  rw [← hLead]; refine (abs_norm_sub_norm_le _ Lead).trans ?_
  rw [show ((np : ℂ) * steeringPhi np - (nm : ℂ) * steeringPhi nm) / (NF : ℂ) - Lead =
      (((np : ℂ) * steeringPhi np - c * (Real.sqrt np : ℂ)) -
        ((nm : ℂ) * steeringPhi nm - c * (Real.sqrt nm : ℂ))) / (NF : ℂ) by
      dsimp [Lead]; rw [← sqrt_nuPlusParam_sub_sqrt_nuMinusParam hNF.le hρ0 hρ1]; push_cast; ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hNF.le]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (norm_mul_steeringPhi_sub_asymp_le (nuPlusParam_nonneg hNF.le hρ0))
    (norm_mul_steeringPhi_sub_asymp_le (nuMinusParam_nonneg hNF.le hρ0)))) hNF.le).trans_eq
    (by ring)

/-- Sharper `4 / (π * NF)` amplitude bound at equal apertures `ρ = 1`. -/
theorem abs_norm_steeringPhi_sub_inv_sqrt_le {NF : ℝ} (hNF : 0 < NF) :
    |‖steeringPhi NF‖ - 1 / Real.sqrt NF| ≤ 4 / (Real.pi * NF) := by
  set c : ℂ := (1 - Complex.I) / (Real.sqrt 2 : ℂ)
  let Lead : ℂ := c * (Real.sqrt NF : ℂ) / (NF : ℂ)
  have hLead : ‖Lead‖ = 1 / Real.sqrt NF := by
    rw [norm_asymp_lead_div hNF]
    nth_rw 2 [← Real.mul_self_sqrt hNF.le]; field_simp [(Real.sqrt_pos.mpr hNF).ne']
  rw [← hLead]; refine (abs_norm_sub_norm_le _ Lead).trans ?_
  rw [show steeringPhi NF - Lead = ((NF : ℂ) * steeringPhi NF - c * (Real.sqrt NF : ℂ)) / (NF : ℂ)
      by dsimp [Lead]; field_simp [Complex.ofReal_ne_zero.mpr hNF.ne'],
    norm_div, Complex.norm_real, Real.norm_of_nonneg hNF.le]
  exact (div_le_div_of_nonneg_right (norm_mul_steeringPhi_sub_asymp_le hNF.le) hNF.le).trans_eq
    (by ring)
private lemma abs_mul_sq_sub_le {NF a r ε : ℝ} (hNF : 0 < NF) (ha : 0 ≤ a) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha_le : NF * a ^ 2 ≤ 1) (herr : |a - Real.sqrt (r / NF)| ≤ ε / NF) :
    |NF * a ^ 2 - r| ≤ 2 * ε / Real.sqrt NF := by
  have hsNF : 0 < Real.sqrt NF := Real.sqrt_pos.mpr hNF; set x := Real.sqrt NF * a
  have hx2 : x ^ 2 = NF * a ^ 2 := by dsimp [x]; rw [mul_pow, Real.sq_sqrt hNF.le]
  have hx_sub : |x - Real.sqrt r| ≤ ε / Real.sqrt NF := by
    rw [show x - Real.sqrt r = Real.sqrt NF * (a - Real.sqrt (r / NF)) by
        dsimp [x]; rw [mul_sub, Real.sqrt_div hr0, mul_div_cancel₀ _ hsNF.ne'],
      abs_mul, abs_of_pos hsNF]
    exact (mul_le_mul_of_nonneg_left herr hsNF.le).trans_eq <| by
      nth_rw 2 [← Real.mul_self_sqrt hNF.le]; field_simp [hsNF.ne']
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by nlinarith
  have hr1' : Real.sqrt r ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hr1
  rw [← hx2, ← Real.sq_sqrt hr0, show x ^ 2 - Real.sqrt r ^ 2 =
      (x - Real.sqrt r) * (x + Real.sqrt r) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hx0 (Real.sqrt_nonneg _))]
  exact (mul_le_mul hx_sub (by linarith : x + Real.sqrt r ≤ 2) (add_nonneg hx0 (Real.sqrt_nonneg _))
    ((abs_nonneg _).trans hx_sub)).trans_eq (by ring)

/-- Quantitative on-ridge asymptotic: for all `NF ≥ 1` and `τ > 0`,
`|NF * continuousGain NF (π NF τ) (π NF / τ) 0 0 - min τ τ⁻¹| ≤ 12 / √NF`. -/
theorem abs_mul_continuousGain_ridge_sub_min_le {NF τ : ℝ} (hNF : 1 ≤ NF) (hτ : 0 < τ) :
    |NF * continuousGain NF (Real.pi * NF * τ) (Real.pi * NF / τ) 0 0 - min τ τ⁻¹| ≤
      12 / Real.sqrt NF := by
  have hNF_pos : 0 < NF := zero_lt_one.trans_le hNF
  set ρ := min τ τ⁻¹; have hρ_pos : 0 < ρ := lt_min hτ (inv_pos.mpr hτ)
  have hρ_le1 : ρ ≤ 1 := (le_total τ 1).elim (fun h ↦ (min_le_left _ _).trans h)
    fun h ↦ (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  rw [continuousGain_ridge_eq_steeringGain hNF_pos hτ, steeringGain_def]
  have hle1 : NF * ‖steeringAmp NF ρ‖ ^ 2 ≤ 1 := by
    rw [← steeringGain_def, ← continuousGain_ridge_eq_steeringGain hNF_pos hτ]
    exact (mul_le_mul_of_nonneg_left (continuousGain_le_inv_fresnelNumber hNF_pos _ _ _ _)
      hNF_pos.le).trans_eq (mul_inv_cancel₀ hNF_pos.ne')
  exact (abs_mul_sq_sub_le hNF_pos (norm_nonneg _) hρ_pos.le hρ_le1 hle1
    ((abs_norm_steeringAmp_sub_sqrt_le hNF_pos hρ_pos hρ_le1).trans_eq
      (by ring : 8 / (Real.pi * NF) = (8 / Real.pi) / NF))).trans
    (div_le_div_of_nonneg_right (by
      rw [show 2 * (8 / Real.pi) = 16 / Real.pi by ring, div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]) (Real.sqrt_nonneg _))

/-- Along the confocal ridge `A = π NF τ`, `B = π NF / τ` (`τ > 0`), `NF * G → min(τ, 1 / τ)`
as `NF → ∞`, and the asymptotic constant satisfies `min(τ, 1 / τ) ≤ 1` with equality iff
`τ = 1` (the equal-subtense con-focusing pair). -/
theorem theorem_landscape_part_b {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun NF : ℝ ↦ NF * continuousGain NF (Real.pi * NF * τ) (Real.pi * NF / τ) 0 0)
      atTop (𝓝 (min τ τ⁻¹)) ∧
    min τ τ⁻¹ ≤ 1 ∧ (min τ τ⁻¹ = 1 ↔ τ = 1) := by
  refine ⟨?_, (le_total τ 1).elim (fun h ↦ (min_le_left _ _).trans h)
      fun h ↦ (min_le_right _ _).trans (inv_le_one_of_one_le₀ h),
    ⟨fun hmin ↦ by
      linarith [hmin ▸ min_le_left τ τ⁻¹, (one_le_inv₀ hτ).mp (hmin ▸ min_le_right τ τ⁻¹)],
      fun h ↦ by subst h; simp⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (1 : ℝ)).mono fun NF hNF ↦
      Real.norm_eq_abs _ ▸ abs_mul_continuousGain_ridge_sub_min_le hNF hτ)
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)

/-- Far-field steering and joint focusing at the link midpoint `D / 2` achieve identical
continuous gain for every link `L`. -/
theorem theorem_landscape_part_d (L : LinearApertureLink) :
    continuousGain (fresnelNumber L) (-Real.pi * txFresnelNumber L)
        (-Real.pi * rxFresnelNumber L) 0 0 =
      continuousGain (fresnelNumber L) (curvatureA L (L.distance / 2))
        (curvatureB L (L.distance / 2)) 0 0 :=
  continuousGain_steering_eq_midpoint L

private lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ (4 : ℝ) / Real.sqrt (Real.sqrt x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
  refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
    div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg x)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)
  have hssx : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsx
  rw [show Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) by
    rw [Real.log_sqrt hsx.le, Real.log_sqrt (zero_le_one.trans hx)]; ring]
  nth_rw 2 [← Real.mul_self_sqrt hsx.le]
  exact (div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos hssx] :
      4 * Real.log (Real.sqrt (Real.sqrt x)) ≤ 4 * Real.sqrt (Real.sqrt x))
    (by positivity)).trans_eq (by field_simp [hssx.ne'])
private lemma tendsto_offRidge_term_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun NF : ℝ ↦ Real.sqrt NF * ((4 / (Real.pi * NF)) *
      (1 + max 0 (Real.log (c * Real.sqrt NF))))) atTop (𝓝 0) := by
  have hsum : Tendsto (fun NF : ℝ ↦ 4 / (Real.pi * Real.sqrt NF) +
      4 * Real.log c / (Real.pi * Real.sqrt NF) + (2 / Real.pi) * (Real.log NF / Real.sqrt NF))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.const_mul_atTop Real.pi_pos)).add (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.const_mul_atTop Real.pi_pos))).add
      (tendsto_log_div_sqrt_atTop.const_mul (2 / Real.pi))
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun _ (_ : 0 < _) ↦ by positivity) ?_ hsum
  filter_upwards [eventually_ge_atTop (max 1 (c⁻¹ ^ 2))] with NF hNF
  have hNF_pos : 0 < NF := zero_lt_one.trans_le ((le_max_left _ _).trans hNF)
  have hsNF : 0 < Real.sqrt NF := Real.sqrt_pos.mpr hNF_pos
  have hcNF : 1 ≤ c * Real.sqrt NF := (mul_inv_cancel₀ hc.ne').symm.trans_le <|
    mul_le_mul_of_nonneg_left ((Real.sqrt_sq (inv_nonneg.mpr hc.le)) ▸
      Real.sqrt_le_sqrt ((le_max_right _ _).trans hNF)) hc.le
  rw [max_eq_right (Real.log_nonneg hcNF), Real.log_mul hc.ne' hsNF.ne', Real.log_sqrt hNF_pos.le]
  refine le_of_eq ?_; nth_rw 2 [← Real.mul_self_sqrt hNF_pos.le]
  field_simp [hsNF.ne', Real.pi_pos.ne']; ring
private lemma tendsto_offRidge_one_branch {a0 δ : ℝ} (ha0 : 0 < a0) (hδ : 0 < δ) (G : ℝ → ℝ)
    (hG : ∀ {NF : ℝ}, 0 < NF → 0 ≤ G NF ∧ G NF ≤
      (4 * Real.sqrt Real.pi / Real.sqrt (Real.pi ^ 2 * NF ^ 2 * δ) +
        (4 / (Real.pi * NF)) *
          (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt (a0 * NF)))))) ^ 2) :
    Tendsto (fun NF : ℝ ↦ NF * G NF) atTop (𝓝 0) := by
  set cA := 3 * Real.pi / (2 * Real.sqrt a0); have hcA : 0 < cA := by dsimp [cA]; positivity
  have hl : Tendsto (fun NF : ℝ ↦ 4 / (Real.sqrt (Real.pi * δ) * Real.sqrt NF)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity))
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun NF (hNF : 0 < NF) ↦
      mul_nonneg hNF.le (hG hNF).1) ?_
    (by simpa [zero_pow two_ne_zero] using (hl.add (tendsto_offRidge_term_zero hcA)).pow 2)
  filter_upwards [eventually_gt_atTop 0] with NF (hNF : 0 < NF)
  refine (mul_le_mul_of_nonneg_left (hG hNF).2 hNF.le).trans_eq ?_
  have h1 : Real.sqrt NF * (4 * Real.sqrt Real.pi / Real.sqrt (Real.pi ^ 2 * NF ^ 2 * δ)) =
      4 / (Real.sqrt (Real.pi * δ) * Real.sqrt NF) := by
    rw [show Real.pi ^ 2 * NF ^ 2 * δ = (Real.pi * NF) ^ 2 * δ by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_mul Real.pi_pos.le, mul_div_assoc',
      div_eq_div_iff (by positivity) (by positivity),
      show Real.sqrt NF * (4 * Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt δ * Real.sqrt NF)
        = 4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt NF * Real.sqrt NF) *
          Real.sqrt δ by ring, Real.mul_self_sqrt Real.pi_pos.le, Real.mul_self_sqrt hNF.le]; ring
  have h2 : 3 * Real.pi * NF / (2 * Real.sqrt (a0 * NF)) = cA * Real.sqrt NF := by
    rw [Real.sqrt_mul ha0.le]; dsimp [cA]; apply (div_eq_iff (by positivity)).mpr
    nth_rw 1 [← Real.mul_self_sqrt hNF.le]; field_simp [(Real.sqrt_pos.mpr ha0).ne']
  nth_rw 1 [← Real.sq_sqrt hNF.le]; rw [← mul_pow, mul_add, h1, h2]

/-- Confocal landscape characterization for fixed focal fractions `ft = r_t / D ≠ 0` and
`fr = r_r / D ≠ 0` at aperture ratio `ρ > 0`:
(1) off the confocal locus (`ft + fr ≠ 1`), `NF * G → 0` as `NF → ∞` uniformly for arbitrary
offset trajectories `(α(NF), β(NF))`;
(2) on the confocal locus (`ft + fr = 1`), `G = Θ(NF⁻¹)` at zero offset, and consequently
`G = Θ(NF⁻¹)` holds if and only if `ft + fr = 1` (equivalently `A(NF) * B(NF) = π² NF²`). -/
theorem theorem_landscape_part_a {ft fr ρ : ℝ} (hft : ft ≠ 0) (hfr : fr ≠ 0) (hρ : 0 < ρ) :
    let curA : ℝ → ℝ := fun NF ↦ Real.pi * (NF / ρ) * (ft⁻¹ - 1)
    let curB : ℝ → ℝ := fun NF ↦ Real.pi * (NF * ρ) * (fr⁻¹ - 1)
    (ft + fr ≠ 1 → ∀ α β : ℝ → ℝ,
      Tendsto (fun NF : ℝ ↦ NF * continuousGain NF (curA NF) (curB NF) (α NF) (β NF))
        atTop (𝓝 0)) ∧
    ((∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ NF : ℝ in atTop,
        c₁ / NF ≤ continuousGain NF (curA NF) (curB NF) 0 0 ∧
          continuousGain NF (curA NF) (curB NF) 0 0 ≤ c₂ / NF) ↔
      ft + fr = 1) ∧
    ((∀ NF : ℝ, 0 < NF → curA NF * curB NF = Real.pi ^ 2 * NF ^ 2) ↔ ft + fr = 1) := by
  intro curA curB
  have hprod_iff : (ft⁻¹ - 1) * (fr⁻¹ - 1) = 1 ↔ ft + fr = 1 := by
    field_simp [hft, hfr]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hAB : ∀ NF, curA NF * curB NF = Real.pi ^ 2 * NF ^ 2 * ((ft⁻¹ - 1) * (fr⁻¹ - 1)) :=
    fun NF ↦ by dsimp only [curA, curB]; field_simp [hρ.ne']
  have hoff : ft + fr ≠ 1 → ∀ α β : ℝ → ℝ,
      Tendsto (fun NF : ℝ ↦ NF * continuousGain NF (curA NF) (curB NF) (α NF) (β NF))
        atTop (𝓝 0) := by
    intro hne α β; set δ := |(ft⁻¹ - 1) * (fr⁻¹ - 1) - 1|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (mt hprod_iff.mp hne))
    have hdet_eq : ∀ {NF : ℝ}, 0 < NF →
        |omegaDet NF (curA NF) (curB NF)| = Real.pi ^ 2 * NF ^ 2 * δ := fun {NF} hNF ↦ by
      rw [omegaDet_def, hAB NF, show Real.pi ^ 2 * NF ^ 2 * ((ft⁻¹ - 1) * (fr⁻¹ - 1)) -
          Real.pi ^ 2 * NF ^ 2 = (Real.pi ^ 2 * NF ^ 2) * ((ft⁻¹ - 1) * (fr⁻¹ - 1) - 1) by ring,
        abs_mul, abs_of_pos (by positivity)]
    by_cases hqa : ft⁻¹ - 1 = 0
    · by_cases hqb : fr⁻¹ - 1 = 0
      · refine squeeze_zero' ((eventually_gt_atTop 0).mono fun NF (hNF : 0 < NF) ↦
            mul_nonneg hNF.le (continuousGain_nonneg _ _ _ _ _)) ?_
          (by simpa [zero_pow two_ne_zero] using (tendsto_offRidge_term_zero Real.pi_pos).pow 2)
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with NF hNF
        have hNF_pos : 0 < NF := zero_lt_one.trans_le hNF
        have hge2 : 1 ≤ Real.pi * Real.sqrt NF := by
          nlinarith [Real.pi_gt_three, Real.sqrt_one ▸ Real.sqrt_le_sqrt hNF]
        have hlog_le : Real.log (Real.pi * NF / 2) ≤ 2 * Real.log (Real.pi * Real.sqrt NF) := by
          rw [show (2 : ℝ) * Real.log (Real.pi * Real.sqrt NF) =
              Real.log ((Real.pi * Real.sqrt NF) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
            mul_pow, Real.sq_sqrt hNF_pos.le]
          exact Real.log_le_log (by positivity)
            (by nlinarith [Real.pi_gt_three, mul_pos Real.pi_pos hNF_pos])
        have hlin : (2 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * NF / 2))) ≤
            (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * Real.sqrt NF))) := by
          rw [max_eq_right (Real.log_nonneg (by nlinarith [Real.pi_gt_three])),
            max_eq_right (Real.log_nonneg hge2)]
          exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg hge2] :
            1 + Real.log (Real.pi * NF / 2) ≤ 2 * (1 + Real.log (Real.pi * Real.sqrt NF)))
            (by positivity)).trans_eq (by ring)
        rw [show curA NF = 0 by dsimp [curA]; rw [hqa, mul_zero],
          show curB NF = 0 by dsimp [curB]; rw [hqb, mul_zero], mul_pow, Real.sq_sqrt hNF_pos.le]
        exact mul_le_mul_of_nonneg_left ((continuousGain_focusing_offset_le hNF_pos _ _).trans
          (pow_le_pow_left₀ (by positivity) hlin 2)) hNF_pos.le
      · refine tendsto_offRidge_one_branch (mul_pos (mul_pos Real.pi_pos hρ) (abs_pos.mpr hqb))
          hδ_pos _ fun {NF} hNF ↦ ⟨continuousGain_nonneg _ _ _ _ _, ?_⟩
        have hB : |curB NF| = Real.pi * ρ * |fr⁻¹ - 1| * NF := by
          dsimp [curB]; rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi * (NF * ρ))]; ring
        have := continuousGain_offRidge_le_of_B_ne_zero hNF
          (abs_pos.mp (by rw [hB]; positivity)) (abs_pos.mp (by rw [hdet_eq hNF]; positivity))
          (α NF) (β NF)
        rwa [hdet_eq hNF, hB] at this
    · refine tendsto_offRidge_one_branch (mul_pos (div_pos Real.pi_pos hρ) (abs_pos.mpr hqa))
        hδ_pos _ fun {NF} hNF ↦ ⟨continuousGain_nonneg _ _ _ _ _, ?_⟩
      have hA : |curA NF| = Real.pi / ρ * |ft⁻¹ - 1| * NF := by
        dsimp [curA]; rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi * (NF / ρ))]; ring
      have := continuousGain_offRidge_le_of_A_ne_zero hNF
        (abs_pos.mp (by rw [hA]; positivity)) (abs_pos.mp (by rw [hdet_eq hNF]; positivity))
        (α NF) (β NF)
      rwa [hdet_eq hNF, hA] at this
  refine ⟨hoff, ⟨?_, ?_⟩,
    ⟨fun h ↦ hprod_iff.mp (mul_left_cancel₀ (by positivity : Real.pi ^ 2 * (1 : ℝ) ^ 2 ≠ 0)
        (by linarith [h 1 one_pos, hAB 1])),
      fun hsum NF _ ↦ by rw [hAB NF, hprod_iff.mpr hsum, mul_one]⟩⟩
  · rintro ⟨c₁, hc₁, _, _, hev⟩; by_contra hne
    obtain ⟨NF, ⟨hNF_pos, hlo, _⟩, hup⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev |>.and
      ((hoff hne (fun _ ↦ 0) (fun _ ↦ 0)).eventually (gt_mem_nhds hc₁))).exists
    have := mul_le_mul_of_nonneg_left hlo hNF_pos.le
    rw [mul_div_cancel₀ _ hNF_pos.ne'] at this; linarith
  · intro hsum; have hprod := hprod_iff.mpr hsum
    have hqa_ne : ft⁻¹ - 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; norm_num at hprod
    set τ0 := (ft⁻¹ - 1) / ρ; set τ := |τ0|
    have hτ_pos : 0 < τ := abs_pos.mpr (div_ne_zero hqa_ne hρ.ne')
    set κ := min τ τ⁻¹; have hκ_pos : 0 < κ := lt_min hτ_pos (inv_pos.mpr hτ_pos)
    have hlim : Tendsto (fun NF ↦ NF * continuousGain NF (curA NF) (curB NF) 0 0) atTop (𝓝 κ) :=
      (theorem_landscape_part_b hτ_pos).1.congr' ((eventually_gt_atTop 0).mono fun NF _ ↦ by
        dsimp only; congr 1
        rw [show curA NF = Real.pi * NF * τ0 by dsimp [curA, τ0]; field_simp [hρ.ne'],
          show curB NF = Real.pi * NF / τ0 by
            dsimp [curB, τ0]; rw [eq_inv_of_mul_eq_one_right hprod]; field_simp [hρ.ne', hqa_ne]]
        rcases le_or_gt 0 τ0 with hpos | hneg
        · rw [show τ = τ0 from abs_of_nonneg hpos]
        · rw [show τ = -τ0 from abs_of_neg hneg, mul_neg, div_neg]
          simpa using (continuousGain_neg NF (Real.pi * NF * τ0) (Real.pi * NF / τ0) 0 0).symm)
    refine ⟨κ / 2, half_pos hκ_pos, 1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (Ioo_mem_nhds (half_lt_self hκ_pos) (lt_add_one κ))] with NF hNF hmem
    exact ⟨(div_le_iff₀ hNF).mpr (by linarith [hmem.1]),
      by simpa [one_div] using continuousGain_le_inv_fresnelNumber hNF (curA NF) (curB NF) 0 0⟩

/-! ### Part 3: Con-Focusing Gain and Optimality of the Con-Focusing Law -/

/-- Continuous-aperture con-focusing power gain `G_cf(NF) = G(NF, π NF, π NF, 0, 0)` at the
internal similitude center `A = B = π NF`. -/
def confocusingGain (NF : ℝ) : ℝ := continuousGain NF (Real.pi * NF) (Real.pi * NF) 0 0
theorem confocusingGain_def (NF : ℝ) :
    confocusingGain NF = continuousGain NF (Real.pi * NF) (Real.pi * NF) 0 0 := rfl
theorem confocusingGain_nonneg (NF : ℝ) : 0 ≤ confocusingGain NF := continuousGain_nonneg NF _ _ 0 0
theorem confocusingGain_le_one (NF : ℝ) : confocusingGain NF ≤ 1 := continuousGain_le_one NF _ _ 0 0
@[simp] theorem confocusingGain_zero : confocusingGain 0 = 1 := by
  simpa [confocusingGain_def] using continuousGain_focusing_eq 0
theorem confocusingGain_le_inv {NF : ℝ} (hNF : 0 < NF) : confocusingGain NF ≤ NF⁻¹ :=
  continuousGain_le_inv_fresnelNumber hNF _ _ 0 0

/-- Exact reduction of `confocusingGain` to `steeringGain NF 1` (`= ‖steeringPhi NF‖ ^ 2`). -/
theorem confocusingGain_eq_steeringGain_one {NF : ℝ} (hNF : 0 ≤ NF) :
    confocusingGain NF = steeringGain NF 1 :=
  hNF.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hNF_pos ↦ by
    simpa [confocusingGain_def] using continuousGain_ridge_eq_steeringGain hNF_pos one_pos
theorem confocusingGain_eq_norm_steeringPhi_sq {NF : ℝ} (hNF : 0 ≤ NF) :
    confocusingGain NF = ‖steeringPhi NF‖ ^ 2 := by
  rw [confocusingGain_eq_steeringGain_one hNF, steeringGain_def, steeringAmp_one]

/-- The internal con-focusing focal depths `(confocalTxDist L, confocalRxDist L)` realize
`confocusingGain (fresnelNumber L)` on every link `L`. -/
theorem confocusingGain_confocal (L : LinearApertureLink) :
    continuousGain (fresnelNumber L) (curvatureA L (confocalTxDist L))
        (curvatureB L (confocalRxDist L)) 0 0 =
      confocusingGain (fresnelNumber L) := by
  rw [curvatureA_confocal, curvatureB_confocal, confocusingGain_def]

/-- Sharp `O(NF⁻¹/²)` asymptotic bound for `confocusingGain`: for every `NF ≥ 1`,
`|NF * confocusingGain NF - 1| ≤ 8 / (π * √NF)`. -/
theorem theorem_confocus_part_i_sharp {NF : ℝ} (hNF : 1 ≤ NF) :
    |NF * confocusingGain NF - 1| ≤ 8 / (Real.pi * Real.sqrt NF) := by
  have hNF_pos : 0 < NF := zero_lt_one.trans_le hNF
  rw [confocusingGain_eq_norm_steeringPhi_sq hNF_pos.le]
  have hle1 : NF * ‖steeringPhi NF‖ ^ 2 ≤ 1 := by
    rw [← confocusingGain_eq_norm_steeringPhi_sq hNF_pos.le]
    exact (mul_le_mul_of_nonneg_left (confocusingGain_le_inv hNF_pos) hNF_pos.le).trans_eq
      (mul_inv_cancel₀ hNF_pos.ne')
  exact (abs_mul_sq_sub_le hNF_pos (norm_nonneg _) zero_le_one le_rfl hle1 <| by
    simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one,
      show 4 / (Real.pi * NF) = (4 / Real.pi) / NF by ring] using
      abs_norm_steeringPhi_sub_inv_sqrt_le hNF_pos).trans_eq (by ring)

/-- Limit `NF * confocusingGain NF → 1` as `NF → ∞`. -/
theorem tendsto_mul_confocusingGain_atTop :
    Tendsto (fun NF : ℝ ↦ NF * confocusingGain NF) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (1 : ℝ)).mono fun NF hNF ↦
      Real.norm_eq_abs _ ▸ theorem_confocus_part_i_sharp hNF)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop Real.pi_pos))

/-- Con-focusing deep-near-field asymptotic `G_cf = NF⁻¹ * (1 + O(NF⁻¹/² * log NF))`. -/
theorem theorem_confocus_part_i :
    ∃ C > 0, ∀ {NF : ℝ}, 2 ≤ NF →
      |NF * confocusingGain NF - 1| ≤ C * Real.log NF / Real.sqrt NF := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨8 / (Real.pi * Real.log 2), by positivity, fun {NF} hNF ↦ ?_⟩
  have hsNF : 0 < Real.sqrt NF := Real.sqrt_pos.mpr (by linarith)
  exact ((theorem_confocus_part_i_sharp (by linarith)).trans_eq
    (by field_simp [Real.pi_pos.ne', hlog2.ne', hsNF.ne'])).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hNF)
      (by positivity)) hsNF.le)

/-- Continuous-aperture rank-one optimality of con-focusing: every unit-norm continuous rank-one
beamforming pair `(wt, wr)` obeys `G ≤ eigenboundCont NF = NF⁻¹ * (1 + O(√NF * exp(-π NF)))`,
and `confocusingGain NF / eigenboundCont NF → 1` as `NF → ∞`. -/
theorem theorem_confocus_part_ii :
    (∀ (NF : ℝ) {wt wr : Lp ℂ 2 apertureMeasure}, ‖wt‖ ≤ 1 → ‖wr‖ ≤ 1 →
      continuousRankOneGain NF wt wr ≤ eigenboundCont NF) ∧
    (∀ (L : LinearApertureLink) {wt wr : Lp ℂ 2 apertureMeasure}, ‖wt‖ ≤ 1 → ‖wr‖ ≤ 1 →
      ‖inner ℂ wr (fresnelChannelOp L wt)‖ ^ 2 ≤ eigenboundCont (fresnelNumber L)) ∧
    (∃ C > 0, ∀ {NF : ℝ}, 2 / Real.pi ≤ NF →
      |NF * eigenboundCont NF - 1| ≤ C * Real.sqrt NF * Real.exp (-Real.pi * NF)) ∧
    Tendsto (fun NF : ℝ ↦ confocusingGain NF / eigenboundCont NF) atTop (𝓝 1) := by
  refine ⟨fun NF {wt wr} ↦ continuousRankOneGain_le_eigenboundCont NF,
    fun L {wt wr} ↦ fresnelRankOneGain_le_eigenboundCont L, eigenboundCont_asymptotic, ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := eigenboundCont_asymptotic
  have heig_lim : Tendsto (fun NF : ℝ ↦ NF * eigenboundCont NF) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlin : Tendsto (fun NF : ℝ ↦ C * (Real.pi * NF) * Real.exp (-Real.pi * NF)) atTop (𝓝 0) :=
      by simpa [Function.comp_def, pow_one, mul_assoc, neg_mul] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (2 / Real.pi)).mono fun NF hNF ↦ Real.norm_eq_abs _ ▸ hC hNF)
      (squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlin)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with NF hNF
    have hsq : Real.sqrt NF ≤ NF := by
      nlinarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt hNF, Real.mul_self_sqrt (zero_le_one.trans hNF)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_gt_three]) hC_pos.le) (Real.exp_pos _).le
  exact (div_one (1 : ℝ) ▸ tendsto_mul_confocusingGain_atTop.div heig_lim one_ne_zero).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun NF (hNF : 0 < NF) ↦ by dsimp; field_simp [hNF.ne'])
private lemma tendsto_sq_mul_focusingGain_atTop :
    Tendsto (fun NF : ℝ ↦ NF ^ 2 * focusingGain NF) atTop (𝓝 1) := by
  have hlim : Tendsto (fun NF : ℝ ↦ (8 : ℝ) / (Real.pi ^ 2 * NF)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (sq_pos_of_pos Real.pi_pos))
  have hamp : Tendsto (fun NF : ℝ ↦ NF * focusingAmp NF) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with NF (hNF : 0 < NF)
    rw [Real.norm_eq_abs, focusingAmp_of_ne_zero hNF.ne',
      show NF * (2 / (Real.pi * NF) * Real.sineIntegral (Real.pi * NF / 2)) - 1 =
        (2 / Real.pi) * (Real.sineIntegral (Real.pi * NF / 2) - Real.pi / 2) by
        field_simp [Real.pi_pos.ne', hNF.ne'], abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sineIntegral_sub_pi_div_two_le
      (half_pos (mul_pos Real.pi_pos hNF))) (by positivity)).trans_eq
      (by field_simp [Real.pi_pos.ne', hNF.ne']; ring)
  simpa [focusingGain_def, mul_pow] using hamp.pow 2

/-- Deep-near-field gain ratios against con-focusing: for fixed `0 < ρ ≤ 1`,
`steeringGain NF ρ / confocusingGain NF → ρ` and
`NF * (focusingGain NF / confocusingGain NF) → 1` as `NF → ∞`. -/
theorem theorem_confocus_part_iii {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Tendsto (fun NF : ℝ ↦ steeringGain NF ρ / confocusingGain NF) atTop (𝓝 ρ) ∧
    Tendsto (fun NF : ℝ ↦ NF * (focusingGain NF / confocusingGain NF)) atTop (𝓝 1) := by
  have hmin : min ρ⁻¹ (ρ⁻¹)⁻¹ = ρ := by
    rw [inv_inv]; exact min_eq_right (hρ1.trans ((one_le_inv₀ hρ0).mpr hρ1))
  have hst : Tendsto (fun NF : ℝ ↦ NF * steeringGain NF ρ) atTop (𝓝 ρ) :=
    (hmin ▸ (theorem_landscape_part_b (inv_pos.mpr hρ0)).1).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun NF (hNF : 0 < NF) ↦ by
        dsimp only; rw [continuousGain_ridge_eq_steeringGain hNF (inv_pos.mpr hρ0), hmin])
  exact ⟨(div_one ρ ▸ hst.div tendsto_mul_confocusingGain_atTop one_ne_zero).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun NF (hNF : 0 < NF) ↦ by dsimp; field_simp [hNF.ne']),
    (div_one (1 : ℝ) ▸ tendsto_sq_mul_focusingGain_atTop.div
      tendsto_mul_confocusingGain_atTop one_ne_zero).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun NF (hNF : 0 < NF) ↦ by dsimp; field_simp [hNF.ne'])⟩

/-- Conjugate (external) con-focusing pair: `A = B = -π NF` attains `confocusingGain NF`;
when `apertureRatio L ≠ 1`, `(extConfocalTxDist L, extConfocalRxDist L)` realizes `A = B = -π NF`;
and when `L.rxApertureLen = L.txApertureLen` (`ρ = 1`), it coincides with plain steering. -/
theorem theorem_confocus_part_iv :
    (∀ NF : ℝ, continuousGain NF (-Real.pi * NF) (-Real.pi * NF) 0 0 = confocusingGain NF) ∧
    (∀ L : LinearApertureLink, apertureRatio L ≠ 1 →
      continuousGain (fresnelNumber L) (curvatureA L (extConfocalTxDist L))
          (curvatureB L (extConfocalRxDist L)) 0 0 =
        confocusingGain (fresnelNumber L)) ∧
    (∀ L : LinearApertureLink, L.rxApertureLen = L.txApertureLen →
      -Real.pi * txFresnelNumber L = -Real.pi * fresnelNumber L ∧
      -Real.pi * rxFresnelNumber L = -Real.pi * fresnelNumber L ∧
      continuousGain (fresnelNumber L) (-Real.pi * txFresnelNumber L)
          (-Real.pi * rxFresnelNumber L) 0 0 =
        confocusingGain (fresnelNumber L)) := by
  refine ⟨continuousGain_extConfocal_eq_confocal, fun L hρ ↦ by
      rw [curvatureA_extConfocal L hρ, curvatureB_extConfocal L hρ]
      exact continuousGain_extConfocal_eq_confocal _, fun L heq ↦ ?_⟩
  have hρ1 : apertureRatio L = 1 := by rw [apertureRatio_def, heq, div_self L.txApertureLen_ne_zero]
  have hNt : txFresnelNumber L = fresnelNumber L := by simp [txFresnelNumber_eq_div_ratio, hρ1]
  have hNr : rxFresnelNumber L = fresnelNumber L := by simp [rxFresnelNumber_eq_mul_ratio, hρ1]
  exact ⟨by rw [hNt], by rw [hNr], by rw [hNt, hNr]; exact continuousGain_extConfocal_eq_confocal _⟩

/-! ### Part 4: Geometric-Optics Footprint and Detuned Curvatures -/

/-- Geometric-optics beam footprint width `W = L_t |D / r_t - 1|` produced at range `D` by a
transmit aperture of length `L_t` focused at signed depth `r_t`. -/
def beamFootprintWidth (L : LinearApertureLink) (rt : ℝ) : ℝ :=
  L.txApertureLen * |L.distance / rt - 1|

theorem beamFootprintWidth_def (L : LinearApertureLink) (rt : ℝ) :
    beamFootprintWidth L rt = L.txApertureLen * |L.distance / rt - 1| := rfl
theorem beamFootprintWidth_nonneg (L : LinearApertureLink) (rt : ℝ) :
    0 ≤ beamFootprintWidth L rt := mul_nonneg L.txApertureLen_nonneg (abs_nonneg _)
/-- The beam footprint matches `L.rxApertureLen` (`W = L_r`) at nonzero focal depth `r_t` if and
only if `r_t` is the internal or external similitude center (`confocalTxDist L` or
`extConfocalTxDist L` when `ρ ≠ 1`). -/
theorem beamFootprintWidth_eq_rxApertureLen_iff (L : LinearApertureLink) {rt : ℝ}
    (hrt : rt ≠ 0) :
    beamFootprintWidth L rt = L.rxApertureLen ↔
      rt = confocalTxDist L ∨ (apertureRatio L ≠ 1 ∧ rt = extConfocalTxDist L) := by
  rw [beamFootprintWidth_def, mul_comm, ← eq_div_iff L.txApertureLen_ne_zero, ← apertureRatio_def,
    abs_eq (apertureRatio_pos L).le]
  refine or_congr ?_ ?_
  · rw [sub_eq_iff_eq_add, div_eq_iff hrt, confocalTxDist_def,
      eq_div_iff (add_pos one_pos (apertureRatio_pos L)).ne', add_comm (apertureRatio L) 1,
      mul_comm rt, eq_comm]
  · rw [sub_eq_iff_eq_add, div_eq_iff hrt, extConfocalTxDist_def]
    refine ⟨fun h ↦ ?_, fun ⟨hne1, hrt_eq⟩ ↦ by
      rw [hrt_eq, show -apertureRatio L + 1 = 1 - apertureRatio L by ring,
        mul_div_cancel₀ _ (sub_ne_zero.mpr hne1.symm)]⟩
    have hne1 : apertureRatio L ≠ 1 := fun h1 ↦ by
      rw [h1] at h; norm_num at h; exact L.distance_ne_zero h
    exact ⟨hne1, by rw [eq_div_iff (sub_ne_zero.mpr hne1.symm), h]; ring⟩
theorem tendsto_beamFootprintWidth_atTop (L : LinearApertureLink) :
    Tendsto (beamFootprintWidth L) atTop (𝓝 L.txApertureLen) := by
  have h1 : Tendsto (fun rt : ℝ ↦ |L.distance / rt - 1|) atTop (𝓝 |(0 : ℝ) - 1|) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds).abs
  change Tendsto (fun rt : ℝ ↦ L.txApertureLen * |L.distance / rt - 1|) atTop (𝓝 L.txApertureLen)
  simpa only [zero_sub, abs_neg, abs_one, mul_one] using h1.const_mul L.txApertureLen
/-- Detuned TX quadratic curvature when the external con-focusing pair is built at estimated
range `D_hat = (1 + ε) D` (`1 + ε ≠ 0`, `ρ ≠ 1`). -/
theorem curvatureA_detuned_extConfocal (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1)
    {ε : ℝ} (hε : 1 + ε ≠ 0) :
    curvatureA L (extConfocalTxDist L * (1 + ε)) =
      (-Real.pi * fresnelNumber L - Real.pi * txFresnelNumber L * ε) / (1 + ε) := by
  have h1ρ : 1 - apertureRatio L ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [curvatureA_def, extConfocalTxDist_def, txFresnelNumber_eq_div_ratio]
  field_simp [L.distance_ne_zero, apertureRatio_ne_zero L, h1ρ, hε]; ring
/-- Detuned RX quadratic curvature when the external con-focusing pair is built at estimated
range `D_hat = (1 + ε) D` (`1 + ε ≠ 0`, `ρ ≠ 1`). -/
theorem curvatureB_detuned_extConfocal (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1)
    {ε : ℝ} (hε : 1 + ε ≠ 0) :
    curvatureB L (extConfocalRxDist L * (1 + ε)) =
      (-Real.pi * fresnelNumber L - Real.pi * rxFresnelNumber L * ε) / (1 + ε) := by
  have h1ρ : 1 - apertureRatio L ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [curvatureB_def, extConfocalRxDist_def, rxFresnelNumber_eq_mul_ratio]
  field_simp [L.distance_ne_zero, apertureRatio_ne_zero L, h1ρ, hε]; ring
/-- Detuned ridge discriminant for the external con-focusing pair at `D_hat = (1 + ε) D`. -/
theorem omegaDet_detuned_extConfocal (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1)
    {ε : ℝ} (hε : 1 + ε ≠ 0) :
    omegaDet (fresnelNumber L) (curvatureA L (extConfocalTxDist L * (1 + ε)))
        (curvatureB L (extConfocalRxDist L * (1 + ε))) =
      (4 * Real.pi ^ 2 * fresnelNumber L * nuMinus L * ε) / (1 + ε) ^ 2 := by
  rw [curvatureA_detuned_extConfocal L hρ hε, curvatureB_detuned_extConfocal L hρ hε, omegaDet_def]
  have hsum : txFresnelNumber L + rxFresnelNumber L - 2 * fresnelNumber L = 4 * nuMinus L := by
    rw [txFresnelNumber_def, rxFresnelNumber_def, fresnelNumber_def, nuMinus_def]
    field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring
  rw [div_mul_div_comm, ← sq, show Real.pi ^ 2 * fresnelNumber L ^ 2 =
    Real.pi ^ 2 * fresnelNumber L ^ 2 * (1 + ε) ^ 2 / (1 + ε) ^ 2 by field_simp [hε], ← sub_div]
  congr 1; linear_combination Real.pi ^ 2 * ε ^ 2 * (fresnelNumber_sq_eq_tx_mul_rx L).symm +
    Real.pi ^ 2 * fresnelNumber L * ε * hsum
/-- Under positive range overestimate `ε ≥ 0` (equivalently shrinking true range `D ≤ D_hat`),
both detuned curvatures of the external con-focusing point remain strictly negative (never
crossing the focusing valley `A = B = 0`). -/
theorem curvature_detuned_extConfocal_neg (L : LinearApertureLink) (hρ : apertureRatio L ≠ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    curvatureA L (extConfocalTxDist L * (1 + ε)) < 0 ∧
      curvatureB L (extConfocalRxDist L * (1 + ε)) < 0 := by
  have h1ε : 0 < 1 + ε := by linarith
  rw [curvatureA_detuned_extConfocal L hρ h1ε.ne', curvatureB_detuned_extConfocal L hρ h1ε.ne']
  have hNF : 0 < Real.pi * fresnelNumber L := mul_pos Real.pi_pos (fresnelNumber_pos L)
  have htx : 0 ≤ Real.pi * txFresnelNumber L * ε :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (txFresnelNumber_nonneg L)) hε
  have hrx : 0 ≤ Real.pi * rxFresnelNumber L * ε :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (rxFresnelNumber_nonneg L)) hε
  exact ⟨div_neg_of_neg_of_pos (by linarith) h1ε, div_neg_of_neg_of_pos (by linarith) h1ε⟩

/-! ### Part 5: Depth of Focus Under Range Detuning -/

/-- Continuous-aperture gain of the internal con-focusing pair built at estimated range
`D_hat = (1 + ε) D`. -/
def detunedConfocalGain (L : LinearApertureLink) (ε : ℝ) : ℝ :=
  continuousGain (fresnelNumber L) (curvatureA L (confocalTxDist L * (1 + ε)))
    (curvatureB L (confocalRxDist L * (1 + ε))) 0 0
theorem detunedConfocalGain_def (L : LinearApertureLink) (ε : ℝ) :
    detunedConfocalGain L ε =
      continuousGain (fresnelNumber L) (curvatureA L (confocalTxDist L * (1 + ε)))
        (curvatureB L (confocalRxDist L * (1 + ε))) 0 0 := rfl
@[simp] theorem detunedConfocalGain_zero (L : LinearApertureLink) :
    detunedConfocalGain L 0 = confocusingGain (fresnelNumber L) := by
  simp [detunedConfocalGain_def, confocusingGain_confocal]
/-- Exact detuned TX quadratic curvature for the internal con-focusing pair (`1 + ε ≠ 0`). -/
theorem curvatureA_detuned_confocal (L : LinearApertureLink) {ε : ℝ} (hε : 1 + ε ≠ 0) :
    curvatureA L (confocalTxDist L * (1 + ε)) =
      (Real.pi * fresnelNumber L - Real.pi * txFresnelNumber L * ε) / (1 + ε) := by
  rw [curvatureA_def, confocalTxDist_def, txFresnelNumber_eq_div_ratio]
  field_simp [L.distance_ne_zero, apertureRatio_ne_zero L,
    (add_pos one_pos (apertureRatio_pos L)).ne', hε]; ring
/-- Exact detuned RX quadratic curvature for the internal con-focusing pair (`1 + ε ≠ 0`). -/
theorem curvatureB_detuned_confocal (L : LinearApertureLink) {ε : ℝ} (hε : 1 + ε ≠ 0) :
    curvatureB L (confocalRxDist L * (1 + ε)) =
      (Real.pi * fresnelNumber L - Real.pi * rxFresnelNumber L * ε) / (1 + ε) := by
  rw [curvatureB_def, confocalRxDist_def, rxFresnelNumber_eq_mul_ratio]
  field_simp [L.distance_ne_zero, apertureRatio_ne_zero L,
    (add_pos one_pos (apertureRatio_pos L)).ne', hε]; ring

private lemma tx_add_rx_add_two_NF (L : LinearApertureLink) :
    txFresnelNumber L + rxFresnelNumber L + 2 * fresnelNumber L = 4 * nuPlus L := by
  rw [txFresnelNumber_def, rxFresnelNumber_def, fresnelNumber_def, nuPlus_def]
  field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring

/-- Exact detuned ridge discriminant `AB - π² NF² = -(4 π² NF ν_+ ε) / (1 + ε)²`. -/
theorem omegaDet_detuned_confocal (L : LinearApertureLink) {ε : ℝ} (hε : 1 + ε ≠ 0) :
    omegaDet (fresnelNumber L) (curvatureA L (confocalTxDist L * (1 + ε)))
        (curvatureB L (confocalRxDist L * (1 + ε))) =
      -(4 * Real.pi ^ 2 * fresnelNumber L * nuPlus L * ε) / (1 + ε) ^ 2 := by
  rw [curvatureA_detuned_confocal L hε, curvatureB_detuned_confocal L hε, omegaDet_def,
    div_mul_div_comm, ← sq, show Real.pi ^ 2 * fresnelNumber L ^ 2 =
      Real.pi ^ 2 * fresnelNumber L ^ 2 * (1 + ε) ^ 2 / (1 + ε) ^ 2 by field_simp [hε], ← sub_div]
  congr 1; linear_combination Real.pi ^ 2 * ε ^ 2 * (fresnelNumber_sq_eq_tx_mul_rx L).symm -
    Real.pi ^ 2 * fresnelNumber L * ε * tx_add_rx_add_two_NF L

private lemma norm_integral_exp_small_quad_le {A γ : ℝ} (hA : |A| ≤ 1) :
    ‖∫ u in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((A * u ^ 2 + γ * u : ℝ) : ℂ))‖ ≤
      2 * capInvAbs 1 (γ / 2) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  rcases lt_or_ge |γ| 2 with hγ_small | hγ_large
  · have h1 : ‖∫ u in (-1 / 2 : ℝ)..(1 / 2),
        Complex.exp (Complex.I * ((A * u ^ 2 + γ * u : ℝ) : ℂ))‖ ≤ 1 :=
      (intervalIntegral.norm_integral_le_integral_norm hle).trans_eq <| by
        rw [intervalIntegral.integral_congr fun _ _ ↦ Complex.norm_exp_I_mul_ofReal _]; simp; ring
    have hcap : 1 ≤ capInvAbs 1 (γ / 2) :=
      (by simp [capInvAbs] : (1 : ℝ) = capInvAbs 1 1).trans_le <|
        (capInvAbs_abs 1 (γ / 2)) ▸ capInvAbs_anti (abs_nonneg _)
          (by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)
    linarith
  · have hγ_pos : 0 < |γ| := by linarith
    rw [capInvAbs_of_ne_zero 1 (div_ne_zero (abs_pos.mp hγ_pos) two_ne_zero), abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2), one_div_div,
      min_eq_right ((div_le_one hγ_pos).mpr hγ_large)]
    let g : ℝ → ℝ := fun u ↦ A * u ^ 2 + γ * u; let g' : ℝ → ℝ := fun u ↦ 2 * A * u + γ
    have hg' : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), |γ| / 2 ≤ |g' u| := fun u hu ↦ by
      have h2Au : |2 * A * u| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        nlinarith [abs_nonneg A, abs_nonneg u, abs_le.mpr ⟨by linarith [hu.1], hu.2⟩]
      linarith [show |γ| ≤ |g' u| + |2 * A * u| by
        simpa [g', sub_eq_add_neg] using abs_add_le (2 * A * u + γ) (-(2 * A * u))]
    exact (MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp (g := g) (g' := g')
      hle (fun u _ ↦ (by simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_pow 2 u).const_mul A : HasDerivAt (fun x : ℝ ↦ A * x ^ 2) (2 * A * u) u).add
        (by simpa using (hasDerivAt_id u).const_mul γ)) (by dsimp [g']; fun_prop)
      ((le_total 0 A).elim (fun _ ↦ Or.inl fun _ _ _ _ _ ↦ by dsimp [g']; nlinarith)
        (fun _ ↦ Or.inr fun _ _ _ _ _ ↦ by dsimp [g']; nlinarith))
      fun u hu h0 ↦ by have := hg' u hu; rw [h0, abs_zero] at this; linarith).trans
      (mul_le_mul_of_nonneg_left (max_le
        ((inv_anti₀ (by positivity) (hg' (-1 / 2) ⟨le_rfl, hle⟩)).trans_eq (inv_div |γ| 2))
        ((inv_anti₀ (by positivity) (hg' (1 / 2) ⟨hle, le_rfl⟩)).trans_eq (inv_div |γ| 2)))
        zero_le_two)
private lemma norm_fieldIntegral_small_A_le {NF A B : ℝ} (hNF : 0 < NF) (hA : |A| ≤ 1) (α β : ℝ) :
    ‖fieldIntegral NF A B α β‖ ≤
      (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (Real.pi * NF / 2))) :=
  (norm_fieldIntegral_of_inner_cap_le (A := A) (B := B) (α := α) (β := β) hNF zero_le_two fun v ↦
    by simpa only [show (Real.pi * NF) * v + α / 2 = (2 * Real.pi * NF * v + α) / 2 by ring] using
      norm_integral_exp_small_quad_le hA).trans_eq (by ring)
private lemma sqrt3_le {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 8) :
    Real.sqrt (Real.sqrt (Real.sqrt a)) ≤ b :=
  Real.sqrt_le_iff.mpr ⟨hb, Real.sqrt_le_iff.mpr ⟨sq_nonneg _,
    Real.sqrt_le_iff.mpr ⟨by positivity, h.trans_eq (by ring)⟩⟩⟩
private lemma log_three_pi_div_two_mul_le_sqrt {NF : ℝ} (hNF : 1679616 ≤ NF) :
    (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (3 * Real.pi * NF / 2))) ≤
      1 / (10 * Real.sqrt NF) := by
  have hNF_pos : 0 < NF := by linarith
  set r := Real.sqrt (Real.sqrt (Real.sqrt NF)); have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr6 : 6 ≤ r := Real.le_sqrt_of_sq_le <| (by norm_num : (6 : ℝ) ^ 2 ≤ 36).trans <|
    Real.le_sqrt_of_sq_le <| (by norm_num : (36 : ℝ) ^ 2 ≤ 1296).trans <|
      Real.le_sqrt_of_sq_le (by linarith)
  have hr4 : r ^ 4 = Real.sqrt NF := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hr8 : r ^ 8 = NF := by rw [show r ^ 8 = (r ^ 4) ^ 2 by ring, hr4, Real.sq_sqrt hNF_pos.le]
  set u := Real.sqrt (Real.sqrt (Real.sqrt (3 * Real.pi * NF / 2)))
  have hu_le : u ≤ (4 / 3) * r :=
    sqrt3_le (by positivity) (by rw [mul_pow, hr8]; nlinarith [Real.pi_lt_four])
  have hmax : 1 + max 0 (Real.log (3 * Real.pi * NF / 2)) ≤ (32 / 3) * r := by
    rw [max_eq_right (Real.log_nonneg (by nlinarith [Real.pi_gt_three])),
      show Real.log (3 * Real.pi * NF / 2) = 8 * Real.log u by
        dsimp [u]; rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
          Real.log_sqrt (by positivity)]; ring]
    linarith [Real.log_le_sub_one_of_pos (by dsimp [u]; positivity : 0 < u)]
  refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans <|
    (le_of_eq (by rw [← hr8]; field_simp [Real.pi_pos.ne', hr_pos.ne']; ring :
      (4 / (Real.pi * NF)) * ((32 / 3) * r) = 128 / (3 * Real.pi * r ^ 7))).trans ?_
  rw [← hr4, div_le_div_iff₀ (by positivity) (by positivity)]
  have hr3 : (216 : ℝ) ≤ r ^ 3 := by
    have : 36 ≤ r ^ 2 := by nlinarith
    nlinarith
  nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right
    (by nlinarith [Real.pi_gt_three] : 1280 ≤ 3 * Real.pi * r ^ 3) (by positivity : 0 ≤ r ^ 4),
    show 3 * Real.pi * r ^ 3 * r ^ 4 = 3 * Real.pi * r ^ 7 by ring]
private lemma rem_bound_of_ge_one {NF A : ℝ} (hNF : 1679616 ≤ NF) (hA : 1 ≤ |A|) :
    (4 / (Real.pi * NF)) * (1 + max 0 (Real.log (3 * Real.pi * NF / (2 * Real.sqrt |A|)))) ≤
      1 / (10 * Real.sqrt NF) :=
  (mul_le_mul_of_nonneg_left (add_le_add_right (max_le_max_left 0 (Real.log_le_log
    (by positivity) (div_le_div_of_nonneg_left (by positivity) two_pos
      (by linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt hA])))) 1)
    (by positivity)).trans (log_three_pi_div_two_mul_le_sqrt hNF)

/-- Outer 3-dB-loss threshold of Lemma 2 (repaired): for every link `L` with
`1679616 ≤ fresnelNumber L` and any relative range error `ε > -1` satisfying
`16 / (π ν_+) ≤ |ε| / (1 + ε)²`, the detuned con-focusing gain falls more than 3 dB below
`confocusingGain (fresnelNumber L)`. -/
theorem lemma_dof_outer_repaired (L : LinearApertureLink)
    (hNF : 1679616 ≤ fresnelNumber L) {ε : ℝ} (hε1 : -1 < ε)
    (houter : 16 / (Real.pi * nuPlus L) ≤ |ε| / (1 + ε) ^ 2) :
    detunedConfocalGain L ε ≤ (1 / 2) * confocusingGain (fresnelNumber L) := by
  set NF := fresnelNumber L; have hNF_pos : 0 < NF := by linarith
  have hsNF : 0 < Real.sqrt NF := Real.sqrt_pos.mpr hNF_pos; have h1ε : 0 < 1 + ε := by linarith
  set A := curvatureA L (confocalTxDist L * (1 + ε))
  set B := curvatureB L (confocalRxDist L * (1 + ε))
  have hdet_ge : 64 * Real.pi * NF ≤ |omegaDet NF A B| := by
    rw [show |omegaDet NF A B| = 4 * Real.pi ^ 2 * NF * nuPlus L * (|ε| / (1 + ε) ^ 2) by
      dsimp [A, B, NF]; rw [omegaDet_detuned_confocal L h1ε.ne', abs_div, abs_neg, abs_mul,
        abs_of_pos (by have := nuPlus_pos L; positivity : 0 < 4 * Real.pi ^ 2 * NF * nuPlus L),
        abs_of_pos (sq_pos_of_pos h1ε), mul_div_assoc]]
    exact (by field_simp [Real.pi_pos.ne', (nuPlus_pos L).ne']; ring :
      64 * Real.pi * NF = (4 * Real.pi ^ 2 * NF * nuPlus L) * (16 / (Real.pi * nuPlus L))) ▸
      mul_le_mul_of_nonneg_left houter (by have := nuPlus_pos L; positivity)
  have hdet_pos : 0 < |omegaDet NF A B| := lt_of_lt_of_le (by positivity) hdet_ge
  have hI : ‖fieldIntegral NF A B 0 0‖ ≤ 3 / (5 * Real.sqrt NF) := by
    rcases le_or_gt |A| 1 with hAsmall | hAlarge
    · exact ((norm_fieldIntegral_small_A_le (B := B) hNF_pos hAsmall 0 0).trans <|
        (mul_le_mul_of_nonneg_left (add_le_add_right (max_le_max_left 0
          (Real.log_le_log (by positivity) (by nlinarith [Real.pi_pos]))) 1) (by positivity)).trans
          (log_three_pi_div_two_mul_le_sqrt hNF)).trans
        ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
    · have hsq_ge : 8 * (Real.sqrt Real.pi * Real.sqrt NF) ≤ Real.sqrt |omegaDet NF A B| :=
        Real.le_sqrt_of_sq_le (by
          rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hNF_pos.le]; linarith)
      have hlead : 4 * Real.sqrt Real.pi / Real.sqrt |omegaDet NF A B| ≤ 1 / (2 * Real.sqrt NF) :=
        (div_le_div_iff₀ (Real.sqrt_pos.mpr hdet_pos) (by positivity)).mpr
          (by nlinarith [Real.sqrt_pos.mpr Real.pi_pos])
      exact (norm_fieldIntegral_offRidge_le_of_A_ne_zero (B := B) hNF_pos (abs_pos.mp (by linarith))
        (abs_pos.mp hdet_pos) 0 0).trans <|
        (add_le_add hlead (rem_bound_of_ge_one hNF hAlarge.le)).trans_eq
          (by field_simp [hsNF.ne']; ring)
  have hgain_up : detunedConfocalGain L ε ≤ 9 / (25 * NF) :=
    (detunedConfocalGain_def L ε ▸ continuousGain_def NF A B 0 0 ▸
      pow_le_pow_left₀ (norm_nonneg _) hI 2).trans_eq <| by
        rw [div_pow, mul_pow, Real.sq_sqrt hNF_pos.le]; ring
  have hcf : (21 / 25) / NF ≤ confocusingGain NF := (div_le_iff₀ hNF_pos).mpr <| by
    have herr : 8 / (Real.pi * Real.sqrt NF) ≤ 4 / 25 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        (by nlinarith [Real.pi_gt_three, Real.le_sqrt_of_sq_le (by linarith : (20 : ℝ) ^ 2 ≤ NF)])
    linarith [(abs_le.mp (theorem_confocus_part_i_sharp (by linarith : 1 ≤ NF))).1]
  exact hgain_up.trans <| (by
    rw [show (1 / 2 : ℝ) * ((21 / 25) / NF) = 21 / (50 * NF) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]; linarith :
    9 / (25 * NF) ≤ (1 / 2) * ((21 / 25) / NF)).trans (mul_le_mul_of_nonneg_left hcf (by norm_num))

/-- Inner 3-dB persistence threshold of Lemma 2: for every link `L` with
`1679616 ≤ fresnelNumber L`, whenever `|ε| ≤ (1 / 200) / nuPlus L`, the detuned con-focusing gain
stays within 3 dB of `confocusingGain (fresnelNumber L)`. -/
theorem lemma_dof_inner (L : LinearApertureLink)
    (hNF : 1679616 ≤ fresnelNumber L) {ε : ℝ} (hinner : |ε| ≤ (1 / 200) / nuPlus L) :
    (1 / 2) * confocusingGain (fresnelNumber L) ≤ detunedConfocalGain L ε := by
  set NF := fresnelNumber L; have hNF_pos : 0 < NF := by linarith
  have hsNF : 0 < Real.sqrt NF := Real.sqrt_pos.mpr hNF_pos; have hnu_pos := nuPlus_pos L
  have hpiNF := mul_pos Real.pi_pos hNF_pos
  have hnuε : nuPlus L * |ε| ≤ 1 / 200 := (le_div_iff₀' hnu_pos).mp hinner
  have h1ε_lo : 1 / 2 ≤ 1 + ε := by
    have : |ε| ≤ 1 / 2 := hinner.trans ((div_le_iff₀ hnu_pos).mpr
      (by linarith [nuPlus_sub_nuMinus_eq_fresnelNumber L, nuMinus_nonneg L]))
    linarith [(abs_le.mp this).1]
  set A := curvatureA L (confocalTxDist L * (1 + ε))
  set B := curvatureB L (confocalRxDist L * (1 + ε))
  have hA_sub : |A - Real.pi * NF| ≤ 1 / 6 := by
    rw [show A - Real.pi * NF = -(Real.pi * (txFresnelNumber L + NF) * ε) / (1 + ε) by
        dsimp [A]; rw [curvatureA_detuned_confocal L (by linarith)]
        field_simp [show 1 + ε ≠ 0 by linarith]; ring,
      abs_div, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg Real.pi_pos.le
        (by linarith [txFresnelNumber_nonneg L])), abs_of_pos (by linarith : 0 < 1 + ε),
      div_le_iff₀ (by linarith : 0 < 1 + ε)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [rxFresnelNumber_nonneg L, tx_add_rx_add_two_NF L] :
        txFresnelNumber L + NF ≤ 4 * nuPlus L) Real.pi_pos.le) (abs_nonneg ε)
    nlinarith [Real.pi_lt_four, Real.pi_pos,
      show Real.pi * (4 * nuPlus L) * |ε| = 4 * Real.pi * (nuPlus L * |ε|) by ring]
  obtain ⟨hA_lo, hA_hi⟩ := abs_le.mp hA_sub; have hA_pos : 0 < A := by nlinarith [Real.pi_gt_three]
  set bEff := omegaDet NF A B / A
  have hbEff_abs : |bEff| ≤ 3 / 5 := by
    dsimp [bEff, A, B, NF]; rw [omegaDet_detuned_confocal L (by linarith), abs_div, abs_div,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi ^ 2 * NF * nuPlus L),
      abs_of_pos (sq_pos_of_pos (by linarith : 0 < 1 + ε)), abs_of_pos hA_pos, div_div,
      div_le_iff₀ (mul_pos (sq_pos_of_pos (by linarith : 0 < 1 + ε)) hA_pos)]
    have hnum : 4 * Real.pi ^ 2 * NF * nuPlus L * |ε| ≤ (1 / 50) * Real.pi ^ 2 * NF := by
      rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hnuε (by positivity)).trans_eq (by ring)
    nlinarith [Real.pi_gt_three, Real.pi_lt_four,
      mul_le_mul_of_nonneg_right (by nlinarith : (1 / 4 : ℝ) ≤ (1 + ε) ^ 2) hA_pos.le]
  let g : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * (((omegaDet NF A B / A) * v ^ 2 +
    (0 - Real.pi * NF * 0 / A) * v : ℝ) : ℂ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  set v₁ := fresnelWinLo NF A 0; set v₂ := fresnelWinHi NF A 0
  have hv₂_ge : 49 / 100 ≤ v₂ := le_max_of_le_right (le_min (by norm_num) (by
    rw [abs_of_pos hA_pos, le_div_iff₀ hpiNF]; nlinarith [Real.pi_gt_three]))
  have hv₁_le : v₁ ≤ -49 / 100 := max_le (by norm_num) ((min_le_right _ _).trans (by
    rw [abs_of_pos hA_pos, div_le_iff₀ hpiNF]; nlinarith [Real.pi_gt_three]))
  have hgv_norm : 9 / 10 ≤ ‖∫ v in v₁..v₂, g v‖ := by
    have hre_ge : ∀ v ∈ Icc v₁ v₂, 98 / 100 ≤ (g v).re := fun v hv ↦ by
      have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr
        ⟨(by norm_num : -(1 / 2 : ℝ) ≤ -1 / 2).trans
            ((le_max_left (-1 / 2) _ : (-1 / 2 : ℝ) ≤ v₁).trans hv.1),
          hv.2.trans (max_le (by norm_num) (min_le_left _ _))⟩
      have harg : |bEff * v ^ 2| ≤ 1 / 5 := by rw [abs_mul, abs_pow]; nlinarith [abs_nonneg v]
      rw [show (g v).re = Real.cos (bEff * v ^ 2) by
        dsimp [g, bEff]; rw [show omegaDet NF A B / A * v ^ 2 + (0 - Real.pi * NF * 0 / A) * v =
          omegaDet NF A B / A * v ^ 2 by ring, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := bEff * v ^ 2), sq_abs (bEff * v ^ 2),
        abs_nonneg (bEff * v ^ 2)]
    exact ((by linarith : (9 / 10 : ℝ) ≤ (98 / 100) * (v₂ - v₁)).trans <|
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] :
          (98 / 100) * (v₂ - v₁) = ∫ _v in v₁..v₂, (98 / 100 : ℝ)) ▸
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((Complex.continuous_re.comp hg_cont).intervalIntegrable v₁ v₂) hre_ge).trans
      ((Complex.reCLM.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable (μ := volume) v₁ v₂)).symm ▸ Complex.re_le_norm _)
  set LeadTerm : ℂ := 2 * fresnelHalfConst A * ∫ v in v₁..v₂, g v
  have hlead_norm : 17 / 20 ≤ Real.sqrt NF * ‖LeadTerm‖ := by
    dsimp [LeadTerm]; rw [norm_mul, norm_two_mul_fresnelHalfConst, abs_of_pos hA_pos,
      Real.sqrt_div Real.pi_pos.le]
    have hsqA_le : Real.sqrt A ≤ (101 / 100) * (Real.sqrt Real.pi * Real.sqrt NF) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hNF_pos.le]
        nlinarith [Real.pi_gt_three]⟩
    have hfac : (19 / 20 : ℝ) ≤ Real.sqrt NF * (Real.sqrt Real.pi / Real.sqrt A) := by
      rw [← mul_div_assoc, le_div_iff₀ (Real.sqrt_pos.mpr hA_pos)]
      nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
    exact ((by norm_num : (17 / 20 : ℝ) ≤ (19 / 20) * (9 / 10)).trans
      (mul_le_mul hfac hgv_norm (by norm_num) (by positivity))).trans_eq (by ring)
  have hI_lo : 3 / 4 ≤ Real.sqrt NF * ‖fieldIntegral NF A B 0 0‖ := by
    rw [fieldIntegral_complete_square_A (B := B) (α := 0) (β := 0) hA_pos.ne', norm_mul,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    have hsub := norm_sub_norm_le LeadTerm
      (LeadTerm - ∫ v in (-1 / 2 : ℝ)..(1 / 2), fresnelInner NF A 0 v * g v)
    rw [sub_sub_cancel, norm_sub_rev] at hsub
    have hrem := (norm_fresnelWindow_sub_lead_le (α := 0) hNF_pos hA_pos.ne' g hg_cont
      fun _ ↦ Complex.norm_exp_I_mul_ofReal _).trans
      (rem_bound_of_ge_one hNF (by rw [abs_of_pos hA_pos]; nlinarith [Real.pi_gt_three]))
    have hrm : Real.sqrt NF * ‖(∫ v in (-1 / 2 : ℝ)..(1 / 2), fresnelInner NF A 0 v * g v) -
        LeadTerm‖ ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_left hrem hsNF.le).trans_eq (by field_simp [hsNF.ne'])
    nlinarith
  have hgain_lo : 9 / (16 * NF) ≤ detunedConfocalGain L ε := by
    rw [detunedConfocalGain_def, continuousGain_def, div_le_iff₀ (by positivity : 0 < 16 * NF)]
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hI_lo 2
    rw [mul_pow, Real.sq_sqrt hNF_pos.le] at hsq; linarith
  exact (mul_le_mul_of_nonneg_left (confocusingGain_le_inv hNF_pos) (by norm_num)).trans
    ((by rw [inv_eq_one_div, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity)
      (by positivity)]; linarith : (1 / 2 : ℝ) * NF⁻¹ ≤ 9 / (16 * NF)).trans hgain_lo)

/-- Equivalent absolute ranging-error formulation of Lemma 2: for `ΔD = ε * L.distance` and any
`c ≥ 0`, `|ε| ≤ c / nuPlus L` if and only if
`|ΔD| ≤ 4 * c * L.wavelength * (L.distance / (L.txApertureLen + L.rxApertureLen)) ^ 2`. -/
theorem lemma_dof_absolute_form (L : LinearApertureLink) (ε : ℝ) :
    let ΔD : ℝ := ε * L.distance
    let dofUnit : ℝ := 4 * L.wavelength *
      (L.distance / (L.txApertureLen + L.rxApertureLen)) ^ 2
    ∀ {c : ℝ}, 0 ≤ c →
      ((|ε| ≤ c / nuPlus L ↔ |ΔD| ≤ c * dofUnit) ∧
       (c / nuPlus L ≤ |ε| ↔ c * dofUnit ≤ |ΔD|)) := by
  intro ΔD dofUnit c _
  have hid : L.distance / nuPlus L = dofUnit := by
    dsimp [dofUnit]; rw [nuPlus_def]
    field_simp [L.distance_ne_zero, L.wavelength_ne_zero,
      (add_pos L.txApertureLen_pos L.rxApertureLen_pos).ne']
  rw [show |ΔD| = |ε| * L.distance by dsimp [ΔD]; rw [abs_mul, abs_of_pos L.distance_pos], ← hid,
    show c * (L.distance / nuPlus L) = (c / nuPlus L) * L.distance by ring,
    mul_le_mul_iff_left₀ L.distance_pos, mul_le_mul_iff_left₀ L.distance_pos]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Non-degenerate 30 GHz benchmark verification for Theorems 3–4 and Remark 2. -/
theorem benchmarkLink30GHz_landscape_witness :
    continuousGain (fresnelNumber benchmarkLink30GHz)
        (curvatureA benchmarkLink30GHz (confocalTxDist benchmarkLink30GHz))
        (curvatureB benchmarkLink30GHz (confocalRxDist benchmarkLink30GHz)) 0 0 =
      confocusingGain (fresnelNumber benchmarkLink30GHz) ∧
    beamFootprintWidth benchmarkLink30GHz (confocalTxDist benchmarkLink30GHz) =
      benchmarkLink30GHz.rxApertureLen ∧
    beamFootprintWidth benchmarkLink30GHz (extConfocalTxDist benchmarkLink30GHz) =
      benchmarkLink30GHz.rxApertureLen ∧
    |fresnelNumber benchmarkLink30GHz * confocusingGain (fresnelNumber benchmarkLink30GHz) - 1| ≤
      8 / (Real.pi * Real.sqrt (fresnelNumber benchmarkLink30GHz)) :=
  ⟨confocusingGain_confocal benchmarkLink30GHz,
    (beamFootprintWidth_eq_rxApertureLen_iff benchmarkLink30GHz
      (by rw [benchmarkLink30GHz_confocalTxDist]; norm_num)).mpr (Or.inl rfl),
    (beamFootprintWidth_eq_rxApertureLen_iff benchmarkLink30GHz
      (by rw [benchmarkLink30GHz_extConfocalTxDist]; norm_num)).mpr
      (Or.inr ⟨by rw [benchmarkLink30GHz_apertureRatio]; norm_num, rfl⟩),
    theorem_confocus_part_i_sharp (by rw [benchmarkLink30GHz_fresnelNumber]; norm_num)⟩

end Papers.arxiv_2606_28454

end
