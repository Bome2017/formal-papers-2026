module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.JostSolution
public import Papers.arxiv_2609_27178.EuclideanDet
public import Papers.arxiv_2609_27178.LargeEpsShallow
public import Papers.arxiv_2609_27178.OneLoopBenchmarks
public import Papers.arxiv_2609_27178.OneLoopVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-`ε` Asymptotics of the One-Loop Quantum Mass Shift

Uniform `O(ε⁻⁴)` asymptotic expansion `F(ε) = F_PT - C_∞ / ε² + O(ε⁻⁴)` with
`C_∞ = 1 / (10 √3)` (`eq:large-energy-asymptotic`) under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2609.27178v1`): Section 5.4.5
  (`\label{subsec:large-energy}`, Eqs. `\label{eq:Cinf-trace}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open Real (exp log sqrt)
open scoped ContDiff Topology

/-! ### 0. Internal Calculus, Hyperbolic, Exponential, and Taylor Helpers -/

private lemma c2_props {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) : Differentiable ℝ y ∧
    Differentiable ℝ (deriv y) ∧ Continuous (deriv y) ∧
      ∀ x, HasDerivAt y (deriv y x) x ∧ HasDerivAt (deriv y) (deriv (deriv y) x) x := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hy
  obtain ⟨hd, _, hc1⟩ := hy; obtain ⟨hd', _⟩ := contDiff_one_iff_deriv.mp hc1
  exact ⟨hd, hd', hc1.continuous, fun x ↦ ⟨(hd x).hasDerivAt, (hd' x).hasDerivAt⟩⟩

private lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ exp (-c * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hc)).congr fun _ ↦ by dsimp; ring)

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 :=
  abs_le.mpr ⟨(Real.neg_one_lt_tanh u).le, (Real.tanh_lt_one u).le⟩

private lemma one_sub_tanh_sq_pos (u : ℝ) : 0 < 1 - Real.tanh u ^ 2 := by
  have h := ptWell_pos (2 * u); rw [ptWell_apply, show 2 * u / 2 = u by ring] at h; linarith

private lemma tanh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.tanh u :=
  Real.tanh_eq_sinh_div_cosh u ▸ div_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.cosh_pos u).le

private lemma hasDerivAt_tanh_half (X : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.tanh (y / 2)) ((1 - Real.tanh (X / 2) ^ 2) / 2) X := by
  have hd := (Real.hasDerivAt_sinh (X / 2)).div (Real.hasDerivAt_cosh (X / 2))
    (Real.cosh_pos _).ne'
  rw [show Real.sinh / Real.cosh = Real.tanh from
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at hd
  refine (hd.comp X ((hasDerivAt_id' X).div_const 2)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos (X / 2)).ne']

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfn : Real.tanh = fun x ↦ (1 - exp (-2 * x)) / (1 + exp (-2 * x)) := funext fun x ↦ by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, show exp (-2 * x) = (exp x ^ 2)⁻¹
      by rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg,
        show (2 : ℝ) * x = ((2 : ℕ) : ℝ) * x by norm_num, Real.exp_nat_mul], Real.exp_neg]
    field_simp [Real.exp_ne_zero x, (by positivity : (exp x + (exp x)⁻¹) / 2 ≠ 0),
      (by positivity : 1 + (exp x ^ 2)⁻¹ ≠ 0)]
  have hex : Tendsto (fun x : ℝ ↦ exp (-2 * x)) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul zero_lt_two).congr fun _ ↦ by simp only [neg_mul]
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hex).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hex) (by norm_num)
  simp only [sub_zero, add_zero, div_one] at h; rw [hfn]; exact h.congr fun _ ↦ rfl

private lemma one_sub_tanh_half_sq_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.tanh (t / 2) ^ 2 ≤ 4 * exp (-t) := by
  have h := ptWell_le_exp t; rw [ptWell_apply, abs_of_nonneg ht] at h; linarith

private lemma abs_largeEpsW1_le_exp {t : ℝ} (ht : 0 ≤ t) : |largeEpsW1 t| ≤ 18 * exp (-t) := by
  linarith [abs_largeEpsW1_le t, one_sub_tanh_half_sq_le_exp ht]

private lemma intOn_Ici_of_contOn_le {f g : ℝ → ℝ} {X : ℝ} (hf : ContinuousOn f (Ici X))
    (hg : IntegrableOn g (Ici X)) (hle : ∀ t ≥ X, |f t| ≤ g t) : IntegrableOn f (Ici X) :=
  hg.mono' (hf.aestronglyMeasurable measurableSet_Ici) <|
    (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hle t ht

private lemma integrableOn_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) (X : ℝ) :
    IntegrableOn (fun t : ℝ ↦ exp (-c * t)) (Ici X) ∧
      ∫ t in Ici X, exp (-c * t) = exp (-c * X) / c :=
  ⟨(integrableOn_exp_mul_Ioi (by linarith) X).congr_set_ae Ioi_ae_eq_Ici.symm,
    by rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith) X]; ring⟩

private lemma abs_integral_Ici_le_exp {f : ℝ → ℝ} {c C X : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Ici X)) (hle : ∀ t ≥ X, |f t| ≤ C * exp (-c * t)) :
    IntegrableOn f (Ici X) ∧ |∫ t in Ici X, f t| ≤ C * exp (-c * X) / c := by
  have he := integrableOn_exp_neg_mul_Ici hc X
  have hi := intOn_Ici_of_contOn_le hf (he.1.const_mul C) hle
  refine ⟨hi, abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs (he.1.const_mul C)
    ((ae_restrict_mem measurableSet_Ici).mono hle)).trans_eq ?_)⟩
  rw [integral_const_mul, he.2]; ring

private lemma one_lt_euclidFreq {zeta : ℝ} (hzeta : zeta ≠ 0) : 1 < euclidFreq zeta := by
  rw [euclidFreq_apply, Real.lt_sqrt (by norm_num), one_pow]; linarith [sq_pos_of_ne_zero hzeta]

private lemma zeta_le_euclidFreq {zeta : ℝ} : zeta ≤ euclidFreq zeta := by
  rw [euclidFreq_apply]; exact Real.le_sqrt_of_sq_le (by linarith)

private lemma abs_sub_le_of_deriv_Icc {f f' : ℝ → ℝ} {a b K : ℝ}
    (hd : ∀ t ∈ Icc (min a b) (max a b), HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (min a b) (max a b), |f' t| ≤ K) : |f b - f a| ≤ K * |b - a| := by
  simpa [Real.norm_eq_abs] using
    (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t ht ↦ by simpa using hb t ht)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

private lemma abs_le_mul_sq_of_deriv_zero {f f' : ℝ → ℝ} {x C : ℝ} (hC : 0 ≤ C) (hf0 : f 0 = 0)
    (hd : ∀ t, |t| ≤ |x| → HasDerivAt f (f' t) t ∧ |f' t| ≤ C * |t|) : |f x| ≤ C * x ^ 2 := by
  have hm : ∀ t ∈ Icc (min 0 x) (max 0 x), |t| ≤ |x| := fun t ht ↦ abs_le.mpr
    ⟨(le_min (by linarith [abs_nonneg x]) (neg_abs_le x)).trans ht.1,
     ht.2.trans (max_le (abs_nonneg x) (le_abs_self x))⟩
  have h := abs_sub_le_of_deriv_Icc (fun t ht ↦ (hd t (hm t ht)).1)
    (fun t ht ↦ (hd t (hm t ht)).2.trans (mul_le_mul_of_nonneg_left (hm t ht) hC))
  rwa [hf0, sub_zero, sub_zero, mul_assoc, ← sq, sq_abs] at h

private lemma tendsto_tanh_half_atTop :
    Tendsto (fun X : ℝ ↦ Real.tanh (X / 2)) atTop (𝓝 1) :=
  tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)

/-! ### 3. Uniform Large-`ε` Expansion `F_det(ε) = F_PT - C_∞ / ε² + O(ε⁻⁴)` -/

private lemma integral_Ici_largeEpsW1 : ∫ X in Ici (0 : ℝ), largeEpsW1 X = -2 := by
  have ht := tendsto_tanh_half_atTop
  have hlim : Tendsto (fun X ↦ -(3 / 2 : ℝ) * (7 / 3 * Real.tanh (X / 2) ^ 3 - Real.tanh (X / 2)))
      atTop (𝓝 (-2)) := by
    convert (((ht.pow 3).const_mul (7 / 3 : ℝ)).sub ht).const_mul (-(3 / 2 : ℝ)) using 2; norm_num
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦ by
      have h := hasDerivAt_tanh_half X
      refine (((h.pow 3).const_mul (7 / 3 : ℝ)).sub h).const_mul (-(3 / 2 : ℝ)) |>.congr_deriv ?_
      rw [largeEpsW1_apply]; ring)
    ((integrableOn_largeEpsW1_mul_sech_pow 0).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi)
    hlim]; simp

private lemma abs_localizedWell_sub_ptWell_add_exp {eps : ℝ} (heps : 1 ≤ eps) {t : ℝ}
    (ht : 0 ≤ t) :
    |localizedWell eps t - (ptWell t - eps⁻¹ ^ 2 * largeEpsW1 t)| ≤ 60 * eps⁻¹ ^ 4 * exp (-t) := by
  have h1 : (1 - Real.tanh (t / 2) ^ 2) ^ 2 ≤ 4 * exp (-t) := by
    have hs0 : 0 ≤ 1 - Real.tanh (t / 2) ^ 2 := (one_sub_tanh_sq_pos (t / 2)).le
    have hs1 : 1 - Real.tanh (t / 2) ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.tanh (t / 2))]
    have hsq : (1 - Real.tanh (t / 2) ^ 2) ^ 2 ≤ 1 - Real.tanh (t / 2) ^ 2 := by
      rw [sq]; exact mul_le_of_le_one_left hs0 hs1
    exact hsq.trans (one_sub_tanh_half_sq_le_exp ht)
  exact ((abs_localizedWell_sub_ptWell_add_le heps t).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by ring)

private lemma abs_wellBornIntegral_sub_le {eps : ℝ} (heps : 1 ≤ eps) :
    |wellBornIntegral eps - 6 - 4 * eps⁻¹ ^ 2| ≤ 120 * eps⁻¹ ^ 4 := by
  set d := eps⁻¹ ^ 2; have heps0 : eps ≠ 0 := by linarith
  have hi_w : IntegrableOn largeEpsW1 (Ici 0) :=
    ((integrableOn_largeEpsW1_mul_sech_pow 0).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm
  have hc : ContinuousOn (fun X ↦ localizedWell eps X - (ptWell X - d * largeEpsW1 X))
      (Ici 0) := ((contDiff_localizedWell eps).continuous.sub
    (contDiff_ptWell.continuous.sub (continuous_const.mul contDiff_largeEpsW1.continuous))
    ).continuousOn
  have hI0 := (abs_integral_Ici_le_exp (c := 1) (C := 60 * d ^ 2) one_pos hc fun X hX ↦ by
    rw [neg_one_mul]; exact (abs_localizedWell_sub_ptWell_add_exp heps hX).trans_eq
      (by dsimp [d]; ring)).2
  simp only [mul_zero, Real.exp_zero, mul_one, div_one] at hI0
  have hi_sub : IntegrableOn (fun X ↦ ptWell X - d * largeEpsW1 X) (Ici 0) :=
    integrableOn_ptWell_Ici.sub (hi_w.const_mul d)
  rw [integral_sub (integrableOn_localizedWell heps0) hi_sub,
    integral_sub integrableOn_ptWell_Ici (hi_w.const_mul d), integral_const_mul,
    integral_Ici_eq_integral_Ioi (f := ptWell), integral_Ioi_ptWell, integral_Ici_largeEpsW1]
    at hI0
  rw [wellBornIntegral_eq_two_mul_Ici heps0, show 2 * (∫ X in Ici (0 : ℝ), localizedWell eps X) -
      6 - 4 * d = 2 * ((∫ X in Ici (0 : ℝ), localizedWell eps X) - (3 - d * -2)) by ring,
    abs_mul, abs_two, show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring]; linarith

private lemma abs_localizedWell_sub_ptWell_exp {eps : ℝ} (heps : 1 ≤ eps) {t : ℝ} (ht : 0 ≤ t) :
    |localizedWell eps t - ptWell t| ≤ 80 * eps⁻¹ ^ 2 * exp (-t) :=
  ((abs_localizedWell_sub_ptWell_le heps t).trans
    (mul_le_mul_of_nonneg_left (one_sub_tanh_half_sq_le_exp ht) (by positivity))).trans_eq
    (by ring)

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |exp x - 1| ≤ 2 * |x| := by
  have hxm := abs_le.mp hx
  rcases le_or_gt 0 x with hx0 | hx0
  · have h1x : 0 < 1 - x := by linarith
    have hexp : exp x ≤ (1 - x)⁻¹ := inv_inv (exp x) ▸ inv_anti₀ h1x
      (by linarith [Real.add_one_le_exp (-x), Real.exp_neg x] : 1 - x ≤ (exp x)⁻¹)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0)), abs_of_nonneg hx0]
    have : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
    have : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1x]; nlinarith
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0.le)), abs_of_neg hx0]
    linarith [Real.add_one_le_exp x]

private lemma abs_exp_sub_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  rw [show exp x - (1 + x) = exp x - 1 - x by ring]
  exact abs_le_mul_sq_of_deriv_zero (f := fun t : ℝ ↦ exp t - 1 - t) (f' := fun t ↦ exp t - 1)
    (by norm_num) (by simp) fun t ht ↦
      ⟨((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t),
        abs_exp_sub_one_le (ht.trans hx)⟩

private lemma abs_log_one_add_sub_two_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |log (1 + x) - x| ≤ 2 * x ^ 2 :=
  abs_le_mul_sq_of_deriv_zero (f := fun t : ℝ ↦ log (1 + t) - t) (f' := fun t ↦ -t / (1 + t))
    (by norm_num) (by simp) fun t ht ↦ by
      have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp (ht.trans hx)).1]
      refine ⟨((((hasDerivAt_id' t).const_add 1).log (by linarith)).sub (hasDerivAt_id' t)
        ).congr_deriv (by field_simp [(by linarith : 1 + t ≠ 0)]; ring), ?_⟩
      rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + t)]
      exact (div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) h1t).trans_eq (by ring)

private lemma abs_log_one_sub_taylor {x0 x1 m : ℝ} (hm : 0 < m) (hx0 : m ≤ 1 - x0)
    (hx1 : m ≤ 1 - x1) :
    |(log (1 - x1) + x1) - (log (1 - x0) + x0) - (-(x0 / (1 - x0))) * (x1 - x0)| ≤
      (1 / m ^ 2) * (x1 - x0) ^ 2 := by
  have h1x0 : 0 < 1 - x0 := lt_of_lt_of_le hm hx0
  let g : ℝ → ℝ := fun t ↦ log (1 - t) + t + (x0 / (1 - x0)) * t
  have hmem : ∀ t ∈ Icc (min x0 x1) (max x0 x1), m ≤ 1 - t ∧ |t - x0| ≤ |x1 - x0| := fun t ht ↦
    ⟨by linarith [ht.2, max_le (by linarith : x0 ≤ 1 - m) (by linarith : x1 ≤ 1 - m)], by
      rcases le_total x0 x1 with h | h <;> simp only [min_eq_left, min_eq_right, max_eq_right,
        max_eq_left, h] at ht <;> rw [abs_le] <;> constructor <;>
        linarith [ht.1, ht.2, le_abs_self (x1 - x0), neg_abs_le (x1 - x0)]⟩
  rw [show (log (1 - x1) + x1) - (log (1 - x0) + x0) - (-(x0 / (1 - x0))) * (x1 - x0) =
    g x1 - g x0 by dsimp [g]; ring]
  exact (abs_sub_le_of_deriv_Icc (K := |x1 - x0| / m ^ 2)
    (f := g) (f' := fun t ↦ -(t - x0) / ((1 - t) * (1 - x0)))
    (fun t ht ↦ by
      have h1t : 0 < 1 - t := lt_of_lt_of_le hm (hmem t ht).1
      refine ((((hasDerivAt_id' t).const_sub 1 |>.log h1t.ne').add (hasDerivAt_id' t)).add
        ((hasDerivAt_id' t).const_mul (x0 / (1 - x0)))).congr_deriv ?_
      field_simp [h1t.ne', h1x0.ne']; ring)
    (fun t ht ↦ by
      rw [abs_div, abs_neg, abs_of_pos (mul_pos (lt_of_lt_of_le hm (hmem t ht).1) h1x0)]
      exact div_le_div₀ (abs_nonneg _) (hmem t ht).2 (pow_pos hm 2)
        (by nlinarith [(hmem t ht).1]))).trans_eq (by rw [div_mul_eq_mul_div, ← sq, sq_abs]; ring)

private lemma jostDetSol_le_exp {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    jostDetSol eps zeta X ≤ exp (-euclidFreq zeta * X) := by
  set s := euclidFreq zeta; have hs0 := euclidFreq_pos zeta
  have hvol := volterra_jostDetSol heps zeta hX
  have hnn : 0 ≤ ∫ t in Ici X, (1 - exp (-2 * s * (t - X))) / (2 * s) *
      localizedWell eps t * (exp (s * t) * jostDetSol eps zeta t) :=
    setIntegral_nonneg measurableSet_Ici fun t (ht : X ≤ t) ↦ mul_nonneg (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity))
      (localizedWell_nonneg eps t))
      (mul_nonneg (Real.exp_pos _).le (jostDetSol_pos heps zeta t).le)
  have hZ : exp (s * X) * jostDetSol eps zeta X ≤ 1 := by dsimp [s] at hnn ⊢; linarith
  simpa [← mul_assoc, ← Real.exp_add] using mul_le_mul_of_nonneg_left hZ (Real.exp_pos (-s * X)).le

private lemma tendsto_jost_ratio_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (fun t ↦ jostDetSol eps zeta t / ptJostDecayExpr (euclidFreq zeta) t) atTop (𝓝 1) := by
  simpa only [div_one] using ((tendsto_exp_mul_jostDetSol heps zeta).div
    (tendsto_exp_mul_ptJostDecayExpr (euclidFreq_pos zeta)) one_ne_zero).congr
    fun t ↦ by dsimp; rw [mul_div_mul_left _ _ (Real.exp_ne_zero _)]

private lemma tendsto_jostDetSol_and_pt_atTop {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Tendsto (jostDetSol eps zeta) atTop (𝓝 0) ∧
      Tendsto (deriv (jostDetSol eps zeta)) atTop (𝓝 0) ∧
      Tendsto (ptJostDecayExpr (euclidFreq zeta)) atTop (𝓝 0) ∧
      Tendsto (deriv (ptJostDecayExpr (euclidFreq zeta))) atTop (𝓝 0) := by
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  have hex := tendsto_exp_neg_mul (euclidFreq_pos zeta)
  have h3 : Tendsto (ptJostDecayExpr s) atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall fun t ↦ (ptJostDecayExpr_pos hs1 t).le)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (ptJostDecayExpr_bounds hs1 ht).2)
    (by simpa [s] using hex)
  have h4 := h3.mul ((tendsto_ptRiccatiR_atTop zeta).sub_const s); rw [zero_mul] at h4
  refine ⟨by simpa [← mul_assoc, ← Real.exp_add] using
      hex.mul (tendsto_exp_mul_jostDetSol heps zeta),
    by simpa [← mul_assoc, ← Real.exp_add] using
      hex.mul (tendsto_exp_mul_deriv_jostDetSol heps zeta),
    h3, h4.congr fun t ↦ by dsimp [s]; rw [ptRiccatiR_apply, add_sub_cancel_right,
      mul_div_cancel₀ _ (ptJostDecayExpr_pos hs1 t).ne']⟩

private noncomputable def jostWronskian (eps zeta X : ℝ) : ℝ :=
  deriv (jostDetSol eps zeta) X * ptJostDecayExpr (euclidFreq zeta) X -
    jostDetSol eps zeta X * deriv (ptJostDecayExpr (euclidFreq zeta)) X

private lemma jostWronskian_props {eps : ℝ} (heps : 1 ≤ eps) (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    IntegrableOn (fun t ↦ (localizedWell eps t - ptWell t) * jostDetSol eps zeta t *
        ptJostDecayExpr (euclidFreq zeta) t) (Ici X) ∧
      jostWronskian eps zeta X = ∫ t in Ici X, (localizedWell eps t - ptWell t) *
        jostDetSol eps zeta t * ptJostDecayExpr (euclidFreq zeta) t ∧
      |jostWronskian eps zeta X| ≤
        40 / euclidFreq zeta * eps⁻¹ ^ 2 * exp (-(2 * euclidFreq zeta + 1) * X) := by
  have heps0 : eps ≠ 0 := by linarith
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  let J1 := jostDetSol eps zeta; let J2 := ptJostDecayExpr s
  let g : ℝ → ℝ := fun t ↦ (localizedWell eps t - ptWell t) * J1 t * J2 t
  obtain ⟨_, _, _, hd1⟩ := c2_props (contDiff_jostDetSol heps0 zeta)
  obtain ⟨_, _, _, hd2⟩ := c2_props ((contDiff_ptJostDecayExpr s).of_le (by simp))
  have hW_d : ∀ t, HasDerivAt (jostWronskian eps zeta) (-g t) t := fun t ↦ by
    have hdd1 := (hd1 t).2; rw [deriv_deriv_jostDetSol heps0 zeta t] at hdd1
    have hdd2 := (hd2 t).2; rw [deriv_deriv_ptJostDecayExpr s t] at hdd2
    exact ((hdd1.mul (hd2 t).1).sub ((hd1 t).1.mul hdd2)).congr_deriv (by dsimp [g, J1, J2]; ring)
  obtain ⟨h1, h1', h2, h2'⟩ := tendsto_jostDetSol_and_pt_atTop heps0 zeta
  have hW_lim : Tendsto (jostWronskian eps zeta) atTop (𝓝 0) := by
    change Tendsto (fun t ↦ deriv (jostDetSol eps zeta) t * J2 t - J1 t * deriv J2 t) atTop (𝓝 0)
    simpa only [mul_zero, sub_zero] using (h1'.mul h2).sub (h1.mul h2')
  have hg_int := abs_integral_Ici_le_exp (f := g) (c := 2 * s + 1) (C := 80 * eps⁻¹ ^ 2)
    (by positivity) ((((contDiff_localizedWell eps).continuous.sub
      contDiff_ptWell.continuous).mul (contDiff_jostDetSol heps0 zeta).continuous).mul
      (contDiff_ptJostDecayExpr s).continuous).continuousOn fun t ht ↦ by
      have ht0 := hX.trans ht
      rw [abs_mul, abs_mul, abs_of_pos (jostDetSol_pos heps0 zeta t),
        abs_of_pos (ptJostDecayExpr_pos hs1 t)]
      exact (mul_le_mul (mul_le_mul (abs_localizedWell_sub_ptWell_exp heps ht0)
        (jostDetSol_le_exp heps0 zeta ht0) (jostDetSol_pos heps0 zeta t).le (by positivity))
        (ptJostDecayExpr_bounds hs1 ht0).2 (ptJostDecayExpr_pos hs1 t).le
        (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ (hW_d t).neg.congr_deriv (neg_neg (g t))) (hg_int.1.mono_set Ioi_subset_Ici_self)
    hW_lim.neg
  have hW_eq : jostWronskian eps zeta X = ∫ t in Ici X, g t := by
    rw [← integral_Ici_eq_integral_Ioi] at hftc; dsimp only [Pi.neg_apply] at hftc; linarith
  have h80 : 80 / (2 * s + 1) ≤ 40 / s := (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith : 2 * s ≤ 2 * s + 1)).trans_eq (by ring)
  exact ⟨hg_int.1, hW_eq, hW_eq ▸ hg_int.2.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h80 (sq_nonneg _)) (Real.exp_pos _).le).trans_eq' (by ring))⟩

private lemma inv_sq_le_of_le {a eps : ℝ} (ha : 0 < a) (h : a ≤ eps) : eps⁻¹ ^ 2 ≤ 1 / a ^ 2 := by
  rw [inv_pow, one_div]; exact inv_anti₀ (sq_pos_of_pos ha) (by nlinarith)

private lemma abs_jost_ratio_sub_one_le {eps : ℝ} (heps : 1 ≤ eps) (zeta : ℝ) {X : ℝ}
    (hX : 0 ≤ X) :
    |jostDetSol eps zeta X / ptJostDecayExpr (euclidFreq zeta) X - 1| ≤
      640 / euclidFreq zeta * eps⁻¹ ^ 2 * exp (-X) := by
  have heps0 : eps ≠ 0 := by linarith
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  let J1 := jostDetSol eps zeta; let J2 := ptJostDecayExpr s
  obtain ⟨_, _, hc1', hd1⟩ := c2_props (contDiff_jostDetSol heps0 zeta)
  obtain ⟨_, _, hc2', hd2⟩ := c2_props ((contDiff_ptJostDecayExpr s).of_le (by simp))
  have hQ_cont : Continuous (fun t ↦ jostWronskian eps zeta t / J2 t ^ 2) :=
    ((hc1'.mul (contDiff_ptJostDecayExpr s).continuous).sub
      ((contDiff_jostDetSol heps0 zeta).continuous.mul hc2')).div
      ((contDiff_ptJostDecayExpr s).continuous.pow 2)
      fun t ↦ pow_ne_zero 2 (ptJostDecayExpr_pos hs1 t).ne'
  have hq_int := abs_integral_Ici_le_exp (c := 1) (C := 640 / s * eps⁻¹ ^ 2) one_pos
    hQ_cont.continuousOn fun t ht ↦ by
      have ht0 := hX.trans ht
      have hJ2 : (1 / 16 : ℝ) * exp (-2 * s * t) ≤ J2 t ^ 2 := by
        have hp := pow_le_pow_left₀ (by positivity) (ptJostDecayExpr_bounds hs1 ht0).1 2
        rwa [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-s * t) = -2 * s * t by ring,
          show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at hp
      dsimp only [J2, s] at hJ2 ⊢; rw [abs_div, abs_sq]
      exact (div_le_div₀ (by positivity) (jostWronskian_props heps zeta ht0).2.2 (by positivity)
        hJ2).trans_eq (by
          rw [div_eq_mul_inv, mul_inv, show -(2 * euclidFreq zeta + 1) * t =
            -2 * euclidFreq zeta * t + -1 * t by ring, Real.exp_add]
          linear_combination (640 / euclidFreq zeta * eps⁻¹ ^ 2 * exp (-1 * t)) *
            mul_inv_cancel₀ (Real.exp_ne_zero (-2 * euclidFreq zeta * t)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ (hd1 t).1.div (hd2 t).1 (ptJostDecayExpr_pos hs1 t).ne')
    (hq_int.1.mono_set Ioi_subset_Ici_self) (tendsto_jost_ratio_atTop heps0 zeta)
  change (∫ x in Ioi X, jostWronskian eps zeta x / J2 x ^ 2) = 1 - J1 X / J2 X at hftc
  rw [show J1 X / J2 X - 1 = -(∫ t in Ioi X, jostWronskian eps zeta t / J2 t ^ 2) by linarith,
    abs_neg, ← integral_Ici_eq_integral_Ioi]; simpa [neg_one_mul] using hq_int.2

private lemma jostDetSol_two_sided_bounds {eps : ℝ} (heps : 36 ≤ eps) (zeta : ℝ) {X : ℝ}
    (hX : 0 ≤ X) :
    (1 / 8 : ℝ) * exp (-euclidFreq zeta * X) ≤ jostDetSol eps zeta X ∧
      jostDetSol eps zeta X ≤ exp (-euclidFreq zeta * X) := by
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  have hbd : 640 / s * eps⁻¹ ^ 2 * exp (-X) ≤ 1 / 2 := by
    have hd : eps⁻¹ ^ 2 ≤ 1 / 1296 := (inv_sq_le_of_le (by norm_num) heps).trans_eq (by norm_num)
    nlinarith [mul_le_mul (mul_le_mul (div_le_self (by norm_num : (0 : ℝ) ≤ 640) hs1) hd
      (by positivity) (by positivity)) (Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0))
      (Real.exp_pos _).le (by norm_num)]
  have hlo : (1 / 2 : ℝ) * ptJostDecayExpr s X ≤ jostDetSol eps zeta X :=
    (le_div_iff₀ (ptJostDecayExpr_pos hs1 X)).mp
      (by linarith [(abs_le.mp ((abs_jost_ratio_sub_one_le (by linarith) zeta hX).trans hbd)).1])
  exact ⟨by linarith [(ptJostDecayExpr_bounds hs1 hX).1], jostDetSol_le_exp (by linarith) zeta hX⟩

private noncomputable def deltaR (eps zeta X : ℝ) : ℝ := riccatiR eps zeta X - ptRiccatiR zeta X

private lemma continuous_riccatiR {eps : ℝ} (heps : eps ≠ 0) (zeta : ℝ) :
    Continuous (riccatiR eps zeta) := by
  rw [show riccatiR eps zeta = fun X ↦
      deriv (jostDetSol eps zeta) X / jostDetSol eps zeta X + euclidFreq zeta from
    funext (riccatiR_apply eps zeta)]
  exact ((c2_props (contDiff_jostDetSol heps zeta)).2.2.1.div
    (contDiff_jostDetSol heps zeta).continuous fun X ↦ (jostDetSol_pos heps zeta X).ne').add
    continuous_const

private lemma deltaR_eq_jostWronskian {eps : ℝ} (heps : 1 ≤ eps) (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    deltaR eps zeta X = jostWronskian eps zeta X /
        (jostDetSol eps zeta X * ptJostDecayExpr (euclidFreq zeta) X) ∧
      deltaR eps zeta X = ∫ t in Ici X, (localizedWell eps t - ptWell t) *
        (jostDetSol eps zeta t / jostDetSol eps zeta X) *
        (ptJostDecayExpr (euclidFreq zeta) t / ptJostDecayExpr (euclidFreq zeta) X) := by
  have heps0 : eps ≠ 0 := by linarith
  set s := euclidFreq zeta
  have h1 : jostDetSol eps zeta X ≠ 0 := (jostDetSol_pos heps0 zeta X).ne'
  have h2 : ptJostDecayExpr s X ≠ 0 := (ptJostDecayExpr_pos (one_le_euclidFreq zeta) X).ne'
  have hwr : deltaR eps zeta X =
      jostWronskian eps zeta X / (jostDetSol eps zeta X * ptJostDecayExpr s X) := by
    rw [deltaR, riccatiR_apply, ptRiccatiR_apply, jostWronskian]; dsimp only [s] at h2 ⊢
    field_simp [h1, h2]; ring
  refine ⟨hwr, ?_⟩
  rw [hwr, (jostWronskian_props heps zeta hX).2.1, div_eq_mul_inv, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [s]; field_simp [h1, h2])

private lemma abs_deltaR_le {eps : ℝ} (heps : 36 ≤ eps) (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    |deltaR eps zeta X| ≤ 1280 / euclidFreq zeta * eps⁻¹ ^ 2 * exp (-X) := by
  have heps1 : 1 ≤ eps := by linarith
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  rw [(deltaR_eq_jostWronskian heps1 zeta hX).1, abs_div,
    abs_of_pos (mul_pos (jostDetSol_pos (by linarith) zeta X) (ptJostDecayExpr_pos hs1 X))]
  have hden : (1 / 32 : ℝ) * exp (-2 * s * X) ≤ jostDetSol eps zeta X * ptJostDecayExpr s X :=
    (mul_le_mul (jostDetSol_two_sided_bounds heps zeta hX).1 (ptJostDecayExpr_bounds hs1 hX).1
      (by positivity) (jostDetSol_pos (by linarith) zeta X).le).trans_eq'
      (by rw [mul_mul_mul_comm, ← Real.exp_add]; dsimp [s]; ring_nf)
  refine (div_le_div₀ (by positivity) (jostWronskian_props heps1 zeta hX).2.2 (by positivity)
    hden).trans_eq ?_
  rw [div_eq_mul_inv, mul_inv, show -(2 * s + 1) * X = -2 * s * X + -X by ring, Real.exp_add]
  dsimp only [s]; linear_combination (1280 / euclidFreq zeta * eps⁻¹ ^ 2 * exp (-X)) *
    mul_inv_cancel₀ (Real.exp_ne_zero (-2 * euclidFreq zeta * X))

private lemma abs_deltaR_sub_ptR1_le {eps : ℝ} (heps : 36 ≤ eps) (zeta : ℝ) {X : ℝ}
    (hX : 0 ≤ X) :
    |deltaR eps zeta X - eps⁻¹ ^ 2 * ptR1 zeta X| ≤
      370080 / euclidFreq zeta * eps⁻¹ ^ 4 * exp (-X) := by
  have heps1 : 1 ≤ eps := by linarith
  have heps0 : eps ≠ 0 := by linarith
  set d := eps⁻¹ ^ 2; set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  let J1 := jostDetSol eps zeta; let J2 := ptJostDecayExpr s; let q : ℝ → ℝ := fun r ↦ J1 r / J2 r
  have hJ1X : 0 < J1 X := jostDetSol_pos heps0 zeta X
  have hJ2X : 0 < J2 X := ptJostDecayExpr_pos hs1 X
  have hq_bd : ∀ {r}, 0 ≤ r → |q r - 1| ≤ 640 * d ∧ 1 / 2 ≤ q r ∧ q r ≤ 3 / 2 := fun {r} hr ↦ by
    have hd_le : d ≤ 1 / 1296 := (inv_sq_le_of_le (by norm_num) heps).trans_eq (by norm_num)
    have h0 : |q r - 1| ≤ 640 * d := (abs_jost_ratio_sub_one_le heps1 zeta hr).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hs1) (sq_nonneg _))
        (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (by positivity)).trans_eq
        (by dsimp [d]; ring)
    exact ⟨h0, by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩
  have hi_d : IntegrableOn (fun t ↦ (localizedWell eps t - ptWell t) *
      (J1 t / J1 X) * (J2 t / J2 X)) (Ici X) :=
    IntegrableOn.congr_fun ((jostWronskian_props heps1 zeta hX).1.div_const (J1 X * J2 X))
      (fun t _ ↦ by dsimp [J1, J2, s]; field_simp [hJ1X.ne', hJ2X.ne']) measurableSet_Ici
  have hi_r1 := ((integrableOn_ptJost_sq_largeEpsW1 zeta hX).div_const (J2 X ^ 2)).const_mul (-d)
  have hpt : d * ptR1 zeta X = ∫ t in Ici X, (-d) * (J2 t ^ 2 * largeEpsW1 t / J2 X ^ 2) := by
    rw [integral_const_mul, integral_div, ptR1_apply]; dsimp only [J2, s]; ring
  rw [(deltaR_eq_jostWronskian heps1 zeta hX).2, hpt, ← integral_sub hi_d hi_r1]
  have hc_sub : Continuous (fun t ↦ (localizedWell eps t - ptWell t) * (J1 t / J1 X) *
      (J2 t / J2 X) - (-d) * (J2 t ^ 2 * largeEpsW1 t / J2 X ^ 2)) :=
    ((((contDiff_localizedWell eps).continuous.sub contDiff_ptWell.continuous).mul
      ((contDiff_jostDetSol heps0 zeta).continuous.div_const _)).mul
      ((contDiff_ptJostDecayExpr s).continuous.div_const _)).sub (continuous_const.mul
        ((((contDiff_ptJostDecayExpr s).continuous.pow 2).mul
          contDiff_largeEpsW1.continuous).div_const _))
  have hbd := (abs_integral_Ici_le_exp (c := 2 * s + 1) (C := 740160 * d ^ 2 * exp (2 * s * X))
    (by positivity) hc_sub.continuousOn fun t ht ↦ by
      have ht0 := hX.trans ht; obtain ⟨hqt, _, hqt_hi⟩ := hq_bd ht0
      obtain ⟨hqX, hqX_lo, _⟩ := hq_bd hX
      have hq_rat : |q t / q X| ≤ 3 := by
        rw [abs_of_pos (div_pos (by linarith [(hq_bd ht0).2.1]) (by linarith))]
        exact (div_le_div₀ (by norm_num) hqt_hi (by norm_num) hqX_lo).trans_eq (by norm_num)
      have hq_diff : |q t / q X - 1| ≤ 2560 * d := by
        have hnum : |q t - q X| ≤ 1280 * d := by
          rw [show q t - q X = (q t - 1) - (q X - 1) by ring]
          exact (abs_sub _ _).trans (by linarith)
        rw [div_sub_one (by linarith : q X ≠ 0), abs_div, abs_of_pos (by linarith : 0 < q X)]
        exact (div_le_div₀ (by positivity) hnum (by norm_num) hqX_lo).trans_eq (by ring)
      have hq_id : q t / q X * (J2 t / J2 X) ^ 2 = (J1 t / J1 X) * (J2 t / J2 X) := by
        dsimp only [q]; rw [div_div_div_eq, div_pow]
        field_simp [hJ1X.ne', hJ2X.ne', (jostDetSol_pos heps0 zeta t).ne',
          (ptJostDecayExpr_pos hs1 t).ne']
      have hrat2 : (J2 t / J2 X) ^ 2 ≤ 16 * exp (-2 * s * (t - X)) := by
        have hp := pow_le_pow_left₀ (div_nonneg (ptJostDecayExpr_pos hs1 t).le hJ2X.le)
          (ptJostDecayExpr_ratio_le hs1 hX ht) 2
        rwa [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-s * (t - X)) =
          -2 * s * (t - X) by ring, show (4 : ℝ) ^ 2 = 16 by norm_num] at hp
      have h1 : |(localizedWell eps t - (ptWell t - d * largeEpsW1 t)) * (q t / q X)| ≤
          180 * d ^ 2 * exp (-t) := by
        rw [abs_mul]; exact (mul_le_mul (abs_localizedWell_sub_ptWell_add_exp heps1 ht0) hq_rat
          (abs_nonneg _) (by positivity)).trans_eq (by dsimp [d]; ring)
      have h2 : |(-d * largeEpsW1 t) * (q t / q X - 1)| ≤ 46080 * d ^ 2 * exp (-t) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ d)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_largeEpsW1_le_exp ht0) (by positivity))
          hq_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hcore : |(localizedWell eps t - (ptWell t - d * largeEpsW1 t)) * (q t / q X) +
          (-d * largeEpsW1 t) * (q t / q X - 1)| ≤ 46260 * d ^ 2 * exp (-t) :=
        (abs_add_le _ _).trans (by linarith)
      rw [show (localizedWell eps t - ptWell t) * (J1 t / J1 X) * (J2 t / J2 X) -
          (-d) * (J2 t ^ 2 * largeEpsW1 t / J2 X ^ 2) =
          ((localizedWell eps t - (ptWell t - d * largeEpsW1 t)) * (q t / q X) +
            (-d * largeEpsW1 t) * (q t / q X - 1)) * (J2 t / J2 X) ^ 2 by
          rw [mul_assoc (localizedWell eps t - ptWell t), ← hq_id]; ring, abs_mul, abs_sq]
      exact (mul_le_mul hcore hrat2 (sq_nonneg _) (by positivity)).trans_eq (by
        rw [mul_mul_mul_comm, ← Real.exp_add, show -t + -2 * s * (t - X) =
          2 * s * X + -(2 * s + 1) * t by ring, Real.exp_add]; ring)).2
  refine hbd.trans ?_
  rw [show 740160 * d ^ 2 * exp (2 * s * X) * exp (-(2 * s + 1) * X) / (2 * s + 1) =
      (740160 / (2 * s + 1)) * d ^ 2 * (exp (2 * s * X) * exp (-(2 * s + 1) * X)) by ring,
    ← Real.exp_add, show 2 * s * X + -(2 * s + 1) * X = -X by ring]
  have h740 : 740160 / (2 * s + 1) ≤ 370080 / s := (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (by linarith : 2 * s ≤ 2 * s + 1)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h740 (by dsimp [d]; positivity))
    (Real.exp_pos _).le).trans_eq (by dsimp [d, s]; ring)

private lemma abs_riccati_diff_le {eps zeta m : ℝ} (heps : 36 ≤ eps) (hzeta : zeta ≠ 0)
    (hm : 0 < m) (hm0 : m ≤ 1 - ptRiccatiR zeta 0 / euclidFreq zeta)
    (hm1 : m ≤ 1 - riccatiR eps zeta 0 / euclidFreq zeta) :
    |oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta -
        eps⁻¹ ^ 2 * firstOrderDetIntegrand zeta| ≤
      (1638400 / m ^ 2 + 2960640 / m + 3779840) * (eps⁻¹ ^ 4 / euclidFreq zeta ^ 3) := by
  have heps0 : eps ≠ 0 := by linarith
  set d := eps⁻¹ ^ 2; set s := euclidFreq zeta; have hs1 : 1 ≤ s := one_le_euclidFreq zeta
  set r0 := ptRiccatiR zeta; set r1 := riccatiR eps zeta
  have hcont_dR : ContinuousOn (deltaR eps zeta) (Ici 0) :=
    ((continuous_riccatiR heps0 zeta).sub (continuous_ptRiccatiR zeta)).continuousOn
  have hDR2 := abs_integral_Ici_le_exp (f := fun X ↦ deltaR eps zeta X ^ 2) (c := 2)
    (C := (1280 / s * d) ^ 2) two_pos (hcont_dR.pow 2) fun X hX ↦ by
      rw [abs_sq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_deltaR_le heps zeta hX) 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; congr 1; dsimp [s, d]; ring_nf)
  have hR0 := abs_integral_Ici_le_exp
    (f := fun X ↦ r0 X * (deltaR eps zeta X - d * ptR1 zeta X)) (c := 2)
    (C := 8 / s * (370080 / s * d ^ 2)) two_pos
    ((continuous_ptRiccatiR zeta).continuousOn.mul
      (hcont_dR.sub ((continuousOn_ptR1 zeta).const_mul d))) fun X hX ↦ by
      rw [abs_mul, abs_of_pos (ptRiccatiR_pos zeta X)]
      exact (mul_le_mul (ptRiccatiR_le hX) (abs_deltaR_sub_ptR1_le heps zeta hX) (abs_nonneg _)
        (by positivity)).trans_eq (by
          rw [show 8 / euclidFreq zeta * exp (-X) * (370080 / euclidFreq zeta * eps⁻¹ ^ 4 *
              exp (-X)) = 8 / s * (370080 / s * d ^ 2) * (exp (-X) * exp (-X)) by
              dsimp [s, d]; ring, ← Real.exp_add]; congr 2; ring)
  simp only [mul_zero, Real.exp_zero, mul_one, integral_Ici_eq_integral_Ioi] at hDR2 hR0
  have hint_sq : (∫ X in Ioi (0 : ℝ), r1 X ^ 2) - (∫ X in Ioi (0 : ℝ), r0 X ^ 2) =
      2 * (∫ X in Ioi (0 : ℝ), r0 X * (deltaR eps zeta X - d * ptR1 zeta X)) +
      2 * d * (∫ X in Ioi (0 : ℝ), r0 X * ptR1 zeta X) +
      ∫ X in Ioi (0 : ℝ), deltaR eps zeta X ^ 2 := by
    have hi_rem : IntegrableOn (fun X ↦ r0 X * (deltaR eps zeta X - d * ptR1 zeta X)) (Ioi 0) :=
      hR0.1.mono_set Ioi_subset_Ici_self
    have hi_r1 : IntegrableOn (fun X ↦ 2 * (r0 X * (deltaR eps zeta X - d * ptR1 zeta X)))
        (Ioi 0) := hi_rem.const_mul 2
    have hi_pt : IntegrableOn (fun X ↦ 2 * d * (r0 X * ptR1 zeta X)) (Ioi 0) :=
      (integrableOn_ptRiccatiR_mul_ptR1 zeta).const_mul (2 * d)
    have hi2 : IntegrableOn (fun X ↦ 2 * (r0 X * (deltaR eps zeta X - d * ptR1 zeta X)) +
        2 * d * (r0 X * ptR1 zeta X)) (Ioi 0) := hi_r1.add hi_pt
    rw [← integral_sub (integrableOn_riccatiR_sq heps0 zeta) (integrableOn_ptRiccatiR_sq zeta),
      show (fun X ↦ r1 X ^ 2 - r0 X ^ 2) = fun X ↦ (2 * (r0 X * (deltaR eps zeta X -
          d * ptR1 zeta X)) + 2 * d * (r0 X * ptR1 zeta X)) + deltaR eps zeta X ^ 2 by
        ext X; dsimp [deltaR, r0, r1]; ring,
      integral_add hi2 (hDR2.1.mono_set Ioi_subset_Ici_self), integral_add hi_r1 hi_pt,
      integral_const_mul, integral_const_mul]
  have hsr : s - r0 0 ≠ 0 := by
    have := ptRiccatiR_zero_div_lt_one hzeta; rw [div_lt_one (by positivity)] at this; linarith
  have hcoeff : r0 0 / (s * (s - r0 0)) * ptR1 zeta 0 =
      (r0 0 / s / (1 - r0 0 / s)) * (ptR1 zeta 0 / s) := by
    field_simp [(by positivity : s ≠ 0), hsr]
  have hdiff_eq : oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta -
      d * firstOrderDetIntegrand zeta =
      (((log (1 - r1 0 / s) + r1 0 / s) - (log (1 - r0 0 / s) + r0 0 / s) -
          (-(r0 0 / s / (1 - r0 0 / s))) * (deltaR eps zeta 0 / s)) +
        (-(r0 0 / s / (1 - r0 0 / s))) * ((deltaR eps zeta 0 - d * ptR1 zeta 0) / s) -
        ((2 / s) * ∫ X in Ioi (0 : ℝ), r0 X * (deltaR eps zeta X - d * ptR1 zeta X))) -
        ((1 / s) * ∫ X in Ioi (0 : ℝ), deltaR eps zeta X ^ 2) := by
    rw [oneLoopDetIntegrand_eq_riccati heps0 hzeta, ptDetIntegrand_eq_riccati hzeta,
      ← pt_riccati_ibp_identity hzeta]
    dsimp only [r0, r1, deltaR] at hint_sq hcoeff ⊢
    linear_combination -(1 / s) * hint_sq + d * hcoeff
  have hd0 := abs_deltaR_le heps zeta le_rfl; have hd1 := abs_deltaR_sub_ptR1_le heps zeta le_rfl
  simp only [neg_zero, Real.exp_zero, mul_one] at hd0 hd1
  have hs34 : d ^ 2 / s ^ 4 ≤ d ^ 2 / s ^ 3 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) ((mul_one (s ^ 3)).symm.le.trans
      ((mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq (by ring)))
  have htA : |(log (1 - r1 0 / s) + r1 0 / s) - (log (1 - r0 0 / s) + r0 0 / s) -
      (-(r0 0 / s / (1 - r0 0 / s))) * (deltaR eps zeta 0 / s)| ≤
      (1638400 / m ^ 2) * (d ^ 2 / s ^ 3) := by
    have htay := abs_log_one_sub_taylor hm hm0 hm1
    rw [show r1 0 / s - r0 0 / s = deltaR eps zeta 0 / s by dsimp [deltaR, r0, r1]; ring] at htay
    have hsq : (deltaR eps zeta 0 / s) ^ 2 ≤ (1280 / s ^ 2 * d) ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos (by positivity : 0 < s)]
      exact pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hd0
        (by positivity)).trans_eq (by dsimp [s, d]; ring)) 2
    exact htay.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left hs34 (by positivity)).trans_eq' (by ring))
  have htB : |(-(r0 0 / s / (1 - r0 0 / s))) * ((deltaR eps zeta 0 - d * ptR1 zeta 0) / s)| ≤
      (2960640 / m) * (d ^ 2 / s ^ 3) := by
    have h0 : |-(r0 0 / s / (1 - r0 0 / s))| ≤ (8 / s ^ 2) / m := by
      rw [abs_neg, abs_of_pos (div_pos (div_pos (ptRiccatiR_pos zeta 0) (by positivity))
        (lt_of_lt_of_le hm hm0))]
      exact div_le_div₀ (by positivity) ((div_le_div_of_nonneg_right (ptRiccatiR_le le_rfl)
        (by positivity)).trans_eq (by simp [s]; ring)) hm hm0
    have h1 : |(deltaR eps zeta 0 - d * ptR1 zeta 0) / s| ≤ 370080 / s ^ 2 * d ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < s)]
      exact (div_le_div_of_nonneg_right hd1 (by positivity)).trans_eq (by dsimp [s, d]; ring)
    exact (abs_mul _ _).trans_le ((mul_le_mul h0 h1 (abs_nonneg _) (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left hs34 (by positivity)).trans_eq' (by ring))
  have htC : |(2 / s) * ∫ X in Ioi (0 : ℝ), r0 X * (deltaR eps zeta X - d * ptR1 zeta X)| ≤
      2960640 * (d ^ 2 / s ^ 3) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / s)]
    exact (mul_le_mul_of_nonneg_left hR0.2 (by positivity)).trans_eq (by ring)
  have htD : |(1 / s) * ∫ X in Ioi (0 : ℝ), deltaR eps zeta X ^ 2| ≤ 819200 * (d ^ 2 / s ^ 3) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / s)]
    exact (mul_le_mul_of_nonneg_left hDR2.2 (by positivity)).trans_eq (by ring)
  rw [hdiff_eq]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add htA htB)) htC)) htD).trans_eq (by dsimp [d, s]; ring))

private lemma abs_highFreq_det_diff_le {eps zeta : ℝ} (heps : 36 ≤ eps) (hzeta : 80 ≤ zeta) :
    |oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta -
        eps⁻¹ ^ 2 * firstOrderDetIntegrand zeta| ≤ 16254720 * (eps⁻¹ ^ 4 / zeta ^ 2) := by
  set s := euclidFreq zeta; have hzs : zeta ≤ s := zeta_le_euclidFreq
  have hs80 : 80 ≤ s := hzeta.trans hzs
  have hr0 : ptRiccatiR zeta 0 / s ≤ 1 / 800 := by
    have h0 := div_le_div_of_nonneg_right (ptRiccatiR_le (zeta := zeta) le_rfl)
      (by linarith : 0 ≤ s)
    simp only [neg_zero, Real.exp_zero, mul_one] at h0
    exact (h0.trans_eq (by rw [div_div, sq])).trans ((div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by nlinarith : (6400 : ℝ) ≤ s ^ 2)).trans_eq (by norm_num))
  have hm1 : (1 / 2 : ℝ) ≤ 1 - riccatiR eps zeta 0 / s := by
    have hd0 := abs_deltaR_le heps zeta le_rfl; simp only [neg_zero, Real.exp_zero, mul_one] at hd0
    have hd_bd : |deltaR eps zeta 0| ≤ 1 := hd0.trans (by
      have h1 : 1280 / s ≤ 16 := div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
      have h2 : eps⁻¹ ^ 2 ≤ 1 / 1296 := (inv_sq_le_of_le (by norm_num) heps).trans_eq (by norm_num)
      nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)])
    dsimp [deltaR] at hd_bd
    have hsub := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hd_bd).2] :
      riccatiR eps zeta 0 ≤ ptRiccatiR zeta 0 + 1) (by linarith : 0 ≤ s)
    have h1s : 1 / s ≤ 1 / 80 := one_div_le_one_div_of_le (by norm_num) hs80
    linarith [show (ptRiccatiR zeta 0 + 1) / s = ptRiccatiR zeta 0 / s + 1 / s by ring]
  exact (abs_riccati_diff_le heps (by linarith) (m := 1 / 2) (by norm_num)
    (by linarith) hm1).trans (mul_le_mul (by norm_num) (div_le_div_of_nonneg_left (by positivity)
      (by positivity) ((pow_le_pow_left₀ (by linarith) hzs 2).trans (by nlinarith)))
      (by positivity) (by norm_num))

private lemma abs_riccati_diff_eventually_le {zeta : ℝ} (hzeta : zeta ≠ 0) :
    ∃ C > (0 : ℝ), ∃ eps0 ≥ (36 : ℝ), ∀ eps ≥ eps0,
      |oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta -
        eps⁻¹ ^ 2 * firstOrderDetIntegrand zeta| ≤ C * eps⁻¹ ^ 4 := by
  set s := euclidFreq zeta; have hs0 : 0 < s := euclidFreq_pos zeta
  set m := (1 - ptRiccatiR zeta 0 / s) / 2
  have hm : 0 < m := by have := ptRiccatiR_zero_div_lt_one hzeta; dsimp only [m, s]; linarith
  have hm0 : m ≤ 1 - ptRiccatiR zeta 0 / s := by dsimp only [m, s] at *; linarith
  refine ⟨(1638400 / m ^ 2 + 2960640 / m + 3779840) / s ^ 3 + 1, by positivity,
    max 36 (sqrt (1280 / (s ^ 2 * m))), le_max_left _ _, fun eps heps ↦ ?_⟩
  have heps36 : 36 ≤ eps := (le_max_left _ _).trans heps
  have hsq : 1280 / (s ^ 2 * m) ≤ eps ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans heps) 2)
  have hd0 := abs_deltaR_le heps36 zeta le_rfl; simp only [neg_zero, Real.exp_zero, mul_one] at hd0
  have hdiff_s : deltaR eps zeta 0 / s ≤ m := by
    refine ((le_abs_self _).trans (by rw [abs_div, abs_of_pos hs0])).trans
      ((div_le_div_of_nonneg_right hd0 hs0.le).trans ?_)
    rw [show 1280 / s * eps⁻¹ ^ 2 / s = 1280 / (s ^ 2 * eps ^ 2) by rw [inv_pow]; ring,
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsq
    nlinarith [mul_nonneg (by positivity : 0 ≤ eps ^ 2) hm.le]
  have hm1 : m ≤ 1 - riccatiR eps zeta 0 / s := by
    have hsum : riccatiR eps zeta 0 / s = ptRiccatiR zeta 0 / s + deltaR eps zeta 0 / s := by
      dsimp [deltaR]; ring
    dsimp only [m, s] at *; linarith [hdiff_s, hsum]
  exact (abs_riccati_diff_le heps36 hzeta hm hm0 hm1).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)).trans_eq' (by ring))

private lemma ptZeroMode_eq_one_sub_tanh_sq (X : ℝ) :
    ptZeroMode X = 1 - Real.tanh (X / 2) ^ 2 := by
  rw [ptZeroMode_apply, show 1 / Real.cosh (X / 2) ^ 2 = 2 / 3 * (3 / (2 * Real.cosh (X / 2) ^ 2))
    by ring, ← ptWell_eq_div_cosh, ptWell_apply]; ring

private lemma ptZeroMode_bounds :
    (∀ X, 0 < ptZeroMode X ∧ ptZeroMode X ≤ 1) ∧
      (∀ {X : ℝ}, 0 ≤ X → exp (-X) ≤ ptZeroMode X ∧ ptZeroMode X ≤ 4 * exp (-X)) := by
  refine ⟨fun X ↦ ⟨by rw [ptZeroMode_apply]; positivity, by
    rw [ptZeroMode_eq_one_sub_tanh_sq]; linarith [sq_nonneg (Real.tanh (X / 2))]⟩,
    fun {X} hX ↦ ⟨?_, ptZeroMode_eq_one_sub_tanh_sq X ▸ one_sub_tanh_half_sq_le_exp hX⟩⟩
  have hc : Real.cosh (X / 2) ≤ exp (X / 2) := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -(X / 2) ≤ X / 2)]
  rw [ptZeroMode_apply, Real.exp_neg, one_div]
  exact inv_anti₀ (pow_pos (Real.cosh_pos _) 2) ((pow_le_pow_left₀ (Real.cosh_pos _).le hc 2
    ).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring))

private lemma hasDerivAt_ptZeroMode (X : ℝ) :
    HasDerivAt ptZeroMode (-Real.tanh (X / 2) * ptZeroMode X) X := by
  rw [show ptZeroMode = fun y ↦ 1 - Real.tanh (y / 2) ^ 2 from
    funext ptZeroMode_eq_one_sub_tanh_sq]
  refine ((hasDerivAt_tanh_half X).pow 2).const_sub 1 |>.congr_deriv ?_; dsimp only; ring

private lemma integrableOn_ptJost_mul_ptZeroMode (zeta : ℝ) :
    IntegrableOn (fun X ↦ ptJostDecayExpr (euclidFreq zeta) X * ptZeroMode X) (Ici 0) :=
  (abs_integral_Ici_le_exp (f := fun X ↦ ptJostDecayExpr (euclidFreq zeta) X * ptZeroMode X)
    (c := 1) (C := 1) one_pos ((contDiff_ptJostDecayExpr _).continuous.continuousOn.mul
      contDiff_ptZeroMode.continuous.continuousOn) fun X hX ↦ by
    have hs1 := one_le_euclidFreq zeta; have hg := ptZeroMode_bounds.1 X
    rw [abs_mul, abs_of_pos (ptJostDecayExpr_pos hs1 X), abs_of_pos hg.1, neg_one_mul, one_mul]
    exact (mul_le_mul (ptJost_le_exp hs1 hX) hg.2 hg.1.le (Real.exp_pos _).le).trans_eq
      (mul_one _)).1

private lemma neg_deriv_ptJostDecayExpr_zero_eq (zeta : ℝ) :
    -deriv (ptJostDecayExpr (euclidFreq zeta)) 0 =
      zeta ^ 2 * ∫ X in Ici (0 : ℝ), ptJostDecayExpr (euclidFreq zeta) X * ptZeroMode X := by
  set s := euclidFreq zeta; let J := ptJostDecayExpr s; let g := ptZeroMode
  obtain ⟨_, _, _, hdJ⟩ := c2_props ((contDiff_ptJostDecayExpr s).of_le (by simp))
  obtain ⟨_, _, _, hdg⟩ := c2_props (contDiff_ptZeroMode.of_le (by simp))
  let W : ℝ → ℝ := fun X ↦ deriv J X * g X - J X * deriv g X
  have hW_d : ∀ X, HasDerivAt W (zeta ^ 2 * (J X * g X)) X := fun X ↦ by
    have hddJ := (hdJ X).2; rw [deriv_deriv_ptJostDecayExpr s X] at hddJ
    have hddg := (hdg X).2
    rw [show deriv (deriv g) X = (1 - ptWell X) * g X by
      have h0 := ptOp_ptZeroMode X; rw [ptOp_apply, ptPotential_apply] at h0; linarith] at hddg
    refine ((hddJ.mul (hdg X).1).sub ((hdJ X).1.mul hddg)).congr_deriv ?_
    have hsq : s ^ 2 = 1 + zeta ^ 2 := euclidFreq_sq zeta
    dsimp [J, g]; linear_combination (ptJostDecayExpr s X * ptZeroMode X) * hsq
  have hW0 : W 0 = deriv J 0 := by
    dsimp [W, g]; rw [ptZeroMode_zero, (hasDerivAt_ptZeroMode 0).deriv]; simp [Real.tanh_zero]
  obtain ⟨_, _, hJ_lim, hJ'_lim⟩ := tendsto_jostDetSol_and_pt_atTop one_ne_zero zeta
  have hW_bd : ∀ X, ‖W X‖ ≤ |deriv J X| + |J X| := fun X ↦ by
    have hg1 := ptZeroMode_bounds.1 X
    have hdg1 : |deriv g X| ≤ 1 := by
      rw [(hasDerivAt_ptZeroMode X).deriv, abs_mul, abs_neg, abs_of_pos hg1.1]
      nlinarith [abs_tanh_le_one (X / 2), hg1.2]
    dsimp only [W]; rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hg1.1]
    exact add_le_add ((mul_le_mul_of_nonneg_left hg1.2 (abs_nonneg _)).trans_eq (mul_one _))
      ((mul_le_mul_of_nonneg_left hdg1 (abs_nonneg _)).trans_eq (mul_one _))
  have hW_lim : Tendsto W atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hW_bd)
    (by simpa [J, s] using hJ'_lim.abs.add hJ_lim.abs)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦ hW_d X)
    (((integrableOn_ptJost_mul_ptZeroMode zeta).mono_set Ioi_subset_Ici_self).const_mul
      (zeta ^ 2)) hW_lim
  rw [integral_const_mul, ← integral_Ici_eq_integral_Ioi, hW0] at hftc
  dsimp only [J, g, s] at hftc; linarith

private noncomputable def ptZeroMode1 (X : ℝ) : ℝ := 3 / 2 * ptZeroMode X * (1 - ptZeroMode X)

private lemma dimlessZeroMode_expansion {eps : ℝ} (heps : 2 ≤ eps) (X : ℝ) :
    dimlessZeroMode eps X ≤ 2 * ptZeroMode X ∧
      |dimlessZeroMode eps X - (ptZeroMode X + eps⁻¹ ^ 2 * ptZeroMode1 X)| ≤
        3 * eps⁻¹ ^ 4 * ptZeroMode X := by
  have heps0 : eps ≠ 0 := by linarith
  set u := ptZeroMode X; set d := eps⁻¹ ^ 2; set c := Real.cosh (X / 2)
  have hc0 : 0 < c := Real.cosh_pos _
  have hu_bd : 0 < u ∧ u ≤ 1 := ptZeroMode_bounds.1 X
  have hd_bd : 0 ≤ d ∧ d ≤ 1 / 4 :=
    ⟨sq_nonneg _, (inv_sq_le_of_le (by norm_num) heps).trans_eq (by norm_num)⟩
  set z := d * (1 - u) / (1 + d * u)
  have hden0 : 0 < 1 + d * u := by nlinarith [hd_bd.1, hu_bd.1]
  have hz_bd : 0 ≤ z ∧ z ≤ d := ⟨div_nonneg (mul_nonneg hd_bd.1 (by linarith)) hden0.le,
    div_le_of_le_mul₀ hden0.le hd_bd.1
      (mul_le_mul_of_nonneg_left (by nlinarith [hd_bd.1, hu_bd.1]) hd_bd.1)⟩
  have hz1 : 0 ≤ 1 + z := by linarith [hz_bd.1]
  have hdim_eq : dimlessZeroMode eps X = u * ((1 + z) * sqrt (1 + z)) := by
    have hrat : (1 + eps ^ 2) / (1 + eps ^ 2 * c ^ 2) = (1 + z) / c ^ 2 := by
      have hu_c : u = 1 / c ^ 2 := ptZeroMode_apply X
      dsimp only [z, d]; rw [hu_c]; field_simp [heps0, hc0.ne']; ring
    rw [dimlessZeroMode_apply]
    change (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * c / (1 + eps ^ 2 * c ^ 2) ^ ((3 : ℝ) / 2) = _
    rw [show (1 + eps ^ 2) ^ ((3 : ℝ) / 2) * c / (1 + eps ^ 2 * c ^ 2) ^ ((3 : ℝ) / 2) =
        ((1 + eps ^ 2) / (1 + eps ^ 2 * c ^ 2)) ^ ((3 : ℝ) / 2) * c by
      rw [Real.div_rpow (by positivity) (by positivity)]; ring, hrat,
      Real.div_rpow hz1 (by positivity),
      show (c ^ 2) ^ ((3 : ℝ) / 2) = c ^ 3 by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc0.le,
          show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one, ← Real.sqrt_eq_rpow, show u = 1 / c ^ 2 from ptZeroMode_apply X]
    field_simp [hc0.ne']
  have hup : (1 + z) * sqrt (1 + z) ≤ 2 := by
    have hsq : ((1 + z) * sqrt (1 + z)) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz1]; nlinarith [hz_bd.1, hz_bd.2, hd_bd.2]
    nlinarith [Real.sqrt_nonneg (1 + z), hz_bd.1]
  have hrem : |(1 + z) * sqrt (1 + z) - (1 + 3 / 2 * z)| ≤ z ^ 2 :=
    (abs_le_mul_sq_of_deriv_zero (f := fun t : ℝ ↦ (1 + t) * sqrt (1 + t) - (1 + 3 / 2 * t))
      (f' := fun t ↦ 3 / 2 * (sqrt (1 + t) - 1)) one_pos.le (by simp) fun t ht ↦ by
        have ht14 : |t| ≤ 1 / 4 := ht.trans (by rw [abs_of_nonneg hz_bd.1]; linarith)
        have h1t : 3 / 4 ≤ 1 + t := by linarith [(abs_le.mp ht14).1]
        have hsqt : 1 / 2 ≤ sqrt (1 + t) := Real.le_sqrt_of_sq_le (by linarith)
        have hs0 : 0 < sqrt (1 + t) := by linarith
        have hd1 := (hasDerivAt_id' t).const_add 1
        have hmul : |3 / 2 * (sqrt (1 + t) - 1)| * (sqrt (1 + t) + 1) = 3 / 2 * |t| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_assoc,
            ← abs_of_pos (by linarith : 0 < sqrt (1 + t) + 1), ← abs_mul,
            show (sqrt (1 + t) - 1) * (sqrt (1 + t) + 1) = sqrt (1 + t) ^ 2 - 1 by ring,
            Real.sq_sqrt (by linarith), add_sub_cancel_left]
        refine ⟨((hd1.mul (hd1.sqrt (by linarith))).sub (((hasDerivAt_id' t).const_mul
          (3 / 2 : ℝ)).const_add 1)).congr_deriv ?_,
          by nlinarith [abs_nonneg (3 / 2 * (sqrt (1 + t) - 1))]⟩
        field_simp [hs0.ne']; linarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + t)]).trans_eq
      (one_mul _)
  have hz_diff : |3 / 2 * z - 3 / 2 * (d * (1 - u))| ≤ 3 / 2 * d ^ 2 := by
    have hu1m : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 :=
      ⟨by nlinarith [hu_bd.1, hu_bd.2], by nlinarith [hu_bd.1, hu_bd.2]⟩
    rw [show 3 / 2 * z - 3 / 2 * (d * (1 - u)) = -(3 / 2 * d ^ 2 * u * (1 - u) / (1 + d * u))
        by dsimp only [z]; field_simp [hden0.ne']; ring, abs_neg, abs_div, abs_of_pos hden0,
      abs_of_nonneg (by rw [mul_assoc]; exact mul_nonneg (by positivity) hu1m.1)]
    refine div_le_of_le_mul₀ hden0.le (by positivity) ?_
    calc 3 / 2 * d ^ 2 * u * (1 - u) = 3 / 2 * d ^ 2 * (u * (1 - u)) := by ring
      _ ≤ 3 / 2 * d ^ 2 * 1 := mul_le_mul_of_nonneg_left hu1m.2 (by positivity)
      _ ≤ 3 / 2 * d ^ 2 * (1 + d * u) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hd_bd.1 hu_bd.1.le]) (by positivity)
  have htot : |(1 + z) * sqrt (1 + z) - (1 + 3 / 2 * d * (1 - u))| ≤ 3 * d ^ 2 := by
    have hz2 : z ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hz_bd.1 hz_bd.2 2
    rw [show (1 + z) * sqrt (1 + z) - (1 + 3 / 2 * d * (1 - u)) =
      ((1 + z) * sqrt (1 + z) - (1 + 3 / 2 * z)) + (3 / 2 * z - 3 / 2 * (d * (1 - u))) by ring]
    exact (abs_add_le _ _).trans (by linarith [hrem, hz_diff, hz2, sq_nonneg d])
  refine ⟨hdim_eq ▸ (mul_le_mul_of_nonneg_left hup hu_bd.1.le).trans_eq (mul_comm _ 2), ?_⟩
  rw [hdim_eq, show u * ((1 + z) * sqrt (1 + z)) - (u + d * ptZeroMode1 X) =
      u * ((1 + z) * sqrt (1 + z) - (1 + 3 / 2 * d * (1 - u))) by dsimp [ptZeroMode1, u]; ring,
    abs_mul, abs_of_pos hu_bd.1, show 3 * eps⁻¹ ^ 4 * u = u * (3 * d ^ 2) by dsimp [d]; ring]
  exact mul_le_mul_of_nonneg_left htot hu_bd.1.le

private lemma integral_ptR1_props (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    IntegrableOn (ptR1 zeta) (Ici X) ∧ |∫ t in Ici X, ptR1 zeta t| ≤ 144 * exp (-X) := by
  have h := abs_integral_Ici_le_exp (c := 1) (C := 144 / euclidFreq zeta) one_pos
    ((continuousOn_ptR1 zeta).mono (Ici_subset_Ici.mpr hX))
    fun t ht ↦ by rw [neg_one_mul]; exact abs_ptR1_le (hX.trans ht)
  simp only [neg_one_mul, div_one] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by norm_num) (one_le_euclidFreq zeta)) (Real.exp_pos _).le)⟩

private lemma abs_jost_ratio_taylor_le {eps : ℝ} (heps : 52 ≤ eps) (zeta : ℝ) {X : ℝ}
    (hX : 0 ≤ X) :
    |log (jostDetSol eps zeta X / ptJostDecayExpr (euclidFreq zeta) X) +
        eps⁻¹ ^ 2 * ∫ t in Ici X, ptR1 zeta t| ≤
      370080 / euclidFreq zeta * eps⁻¹ ^ 4 * exp (-X) ∧
      |jostDetSol eps zeta X / ptJostDecayExpr (euclidFreq zeta) X -
          (1 - eps⁻¹ ^ 2 * ∫ t in Ici X, ptR1 zeta t)| ≤
        3646880 / euclidFreq zeta * eps⁻¹ ^ 4 * exp (-X) := by
  have heps36 : 36 ≤ eps := by linarith
  have heps0 : eps ≠ 0 := by linarith
  set d := eps⁻¹ ^ 2; set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  let J1 := jostDetSol eps zeta; let J2 := ptJostDecayExpr s
  have hI_dR := abs_integral_Ici_le_exp (f := fun t ↦ deltaR eps zeta t) (c := 1)
    (C := 1280 / s * d) one_pos ((continuous_riccatiR heps0 zeta).continuousOn.sub
      (continuous_ptRiccatiR zeta).continuousOn)
    fun t ht ↦ by rw [neg_one_mul]; exact abs_deltaR_le heps36 zeta (hX.trans ht)
  have hlog_eq : log (J1 X / J2 X) = -∫ t in Ici X, deltaR eps zeta t := by
    obtain ⟨_, _, _, hd1⟩ := c2_props (contDiff_jostDetSol heps0 zeta)
    obtain ⟨_, _, _, hd2⟩ := c2_props ((contDiff_ptJostDecayExpr s).of_le (by simp))
    have hlim : Tendsto (fun t ↦ log (J1 t / J2 t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_jost_ratio_atTop heps0 zeta)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ by
        have hd := (((hd1 t).1.log (jostDetSol_pos heps0 zeta t).ne').sub
          ((hd2 t).1.log (ptJostDecayExpr_pos hs1 t).ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ Real.log_div (jostDetSol_pos heps0 zeta r).ne'
            (ptJostDecayExpr_pos hs1 r).ne')
        refine hd.congr_deriv ?_; dsimp only [deltaR, J1, J2, s]
        rw [riccatiR_apply, ptRiccatiR_apply]; ring) (hI_dR.1.mono_set Ioi_subset_Ici_self) hlim
    rw [← integral_Ici_eq_integral_Ioi] at hftc; linarith
  have hI_sub := abs_integral_Ici_le_exp (f := fun t ↦ deltaR eps zeta t - d * ptR1 zeta t)
    (c := 1) (C := 370080 / s * d ^ 2) one_pos
    (((continuous_riccatiR heps0 zeta).continuousOn.sub (continuous_ptRiccatiR zeta).continuousOn
      ).sub (((continuousOn_ptR1 zeta).mono (Ici_subset_Ici.mpr hX)).const_mul d)) fun t ht ↦ by
      rw [neg_one_mul]
      exact (abs_deltaR_sub_ptR1_le heps36 zeta (hX.trans ht)).trans_eq (by dsimp [d, s]; ring)
  have hlog_sub' : |log (J1 X / J2 X) + eps⁻¹ ^ 2 * ∫ t in Ici X, ptR1 zeta t| ≤
      370080 / s * eps⁻¹ ^ 4 * exp (-X) := by
    rw [show eps⁻¹ ^ 2 = d from rfl, show eps⁻¹ ^ 4 = d ^ 2 by dsimp [d]; ring, hlog_eq,
      ← integral_const_mul, show -(∫ t in Ici X, deltaR eps zeta t) +
        ∫ t in Ici X, d * ptR1 zeta t = -(∫ t in Ici X, (deltaR eps zeta t - d * ptR1 zeta t))
        by rw [integral_sub hI_dR.1 ((integral_ptR1_props zeta hX).1.const_mul d)]; ring, abs_neg]
    simpa [neg_one_mul, div_one] using hI_sub.2
  refine ⟨hlog_sub', ?_⟩
  have hlog_bd : |log (J1 X / J2 X)| ≤ 1280 / s * d * exp (-X) := by
    rw [hlog_eq, abs_neg]; simpa [neg_one_mul, div_one] using hI_dR.2
  have hhalf : |log (J1 X / J2 X)| ≤ 1 / 2 := hlog_bd.trans <| by
    have h12 : 1280 / s * d ≤ 1280 * (1 / 2704) := mul_le_mul (div_le_self (by norm_num) hs1)
      ((inv_sq_le_of_le (by norm_num) heps).trans_eq (by norm_num)) (by positivity) (by norm_num)
    nlinarith [mul_le_mul h12 (Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0))
      (Real.exp_pos _).le (by positivity)]
  have hexp := abs_exp_sub_one_add_le hhalf
  rw [Real.exp_log (div_pos (jostDetSol_pos heps0 zeta X) (ptJostDecayExpr_pos hs1 X))] at hexp
  have hsq' : 2 * log (J1 X / J2 X) ^ 2 ≤ 3276800 / s * eps⁻¹ ^ 4 * exp (-X) := by
    have hsq0 : log (J1 X / J2 X) ^ 2 ≤ (1280 / s * d * exp (-X)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlog_bd 2
    have hex2 : exp (-X) ^ 2 ≤ exp (-X) := by
      nlinarith [Real.exp_pos (-X), Real.exp_le_one_iff.mpr (show -X ≤ 0 by linarith)]
    have hs2 : 1 / s ^ 2 ≤ 1 / s := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc 2 * log (J1 X / J2 X) ^ 2 ≤ 2 * (1280 / s * d * exp (-X)) ^ 2 := by linarith
      _ = 3276800 * (1 / s ^ 2) * d ^ 2 * exp (-X) ^ 2 := by ring
      _ ≤ 3276800 * (1 / s) * d ^ 2 * exp (-X) := by gcongr
      _ = 3276800 / s * eps⁻¹ ^ 4 * exp (-X) := by dsimp [d]; ring
  rw [show J1 X / J2 X - (1 - eps⁻¹ ^ 2 * ∫ t in Ici X, ptR1 zeta t) =
    (J1 X / J2 X - (1 + log (J1 X / J2 X))) +
      (log (J1 X / J2 X) + eps⁻¹ ^ 2 * ∫ t in Ici X, ptR1 zeta t) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hexp.trans hsq') hlog_sub').trans_eq (by ring))

private noncomputable def ptK (zeta : ℝ) : ℝ :=
  ∫ X in Ici (0 : ℝ), ptJostDecayExpr (euclidFreq zeta) X * ptZeroMode X

private noncomputable def epsK (eps zeta : ℝ) : ℝ :=
  ∫ X in Ici (0 : ℝ), jostDetSol eps zeta X * dimlessZeroMode eps X

private noncomputable def ptK1 (zeta : ℝ) : ℝ :=
  ∫ X in Ici (0 : ℝ), ptJostDecayExpr (euclidFreq zeta) X *
    (ptZeroMode1 X - ptZeroMode X * ∫ t in Ici X, ptR1 zeta t)

private lemma continuousOn_integral_ptR1 (zeta : ℝ) :
    ContinuousOn (fun X ↦ ∫ t in Ici X, ptR1 zeta t) (Ici 0) := by
  have hs1 := one_le_euclidFreq zeta
  have hdiff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |(∫ t in Ici a, ptR1 zeta t) - ∫ t in Ici b, ptR1 zeta t| ≤ 144 * (b - a) := by
    intro a b ha hab
    have hint := (integral_ptR1_props zeta ha).1
    have hsplit : ∫ t in Ioi a, ptR1 zeta t =
        (∫ t in Ioc a b, ptR1 zeta t) + ∫ t in Ioi b, ptR1 zeta t := by
      rw [← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc a b) (h2 : _ ∈ Ioi b) ↦
          not_lt_of_ge h1.2 h2) measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
        (hint.mono_set (Ioi_subset_Ici hab)), Ioc_union_Ioi_eq_Ioi hab]
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, hsplit, add_sub_cancel_right]
    have hm := setIntegral_mono_on
      (hint.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).abs
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) : IntegrableOn (fun _ : ℝ ↦ (144 : ℝ))
        (Ioc a b)) measurableSet_Ioc fun t ht ↦
      (abs_ptR1_le (ha.trans ht.1.le)).trans <| (mul_le_mul (div_le_self (by norm_num) hs1)
        (Real.exp_le_one_iff.mpr (by linarith [ha.trans ht.1.le])) (Real.exp_pos _).le
        (by norm_num)).trans_eq (mul_one _)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul] at hm
    exact abs_integral_le_integral_abs.trans (hm.trans_eq (by ring))
  refine Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε / 145, by positivity, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with h | h
  · rw [abs_sub_comm]; exact (hdiff hx h).trans_lt (by nlinarith [le_abs_self (y - x)])
  · rw [abs_sub_comm] at hxy; exact (hdiff hy h).trans_lt (by nlinarith [le_abs_self (x - y)])

private lemma ptK_bounds {zeta : ℝ} (hzeta : zeta ∈ Ioc (0 : ℝ) 80) :
    (1 / 328 : ℝ) ≤ ptK zeta ∧ ptK zeta ≤ 1 := by
  set s := euclidFreq zeta; have hs1 : 1 ≤ s := one_le_euclidFreq zeta
  have hs_hi : s ≤ 81 := by
    rw [show s = sqrt (1 + zeta ^ 2) from euclidFreq_apply zeta]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hzeta.1, hzeta.2]⟩
  have hlo_i := integrableOn_exp_neg_mul_Ici (c := s + 1) (by positivity) 0
  have hhi_i := integrableOn_exp_neg_mul_Ici (c := 1) one_pos 0
  have hK_i := integrableOn_ptJost_mul_ptZeroMode zeta
  have hlo : (1 / 4 : ℝ) / (s + 1) ≤ ptK zeta := by
    have hm := setIntegral_mono_on (hlo_i.1.const_mul (1 / 4 : ℝ)) hK_i measurableSet_Ici
      fun X (hX : 0 ≤ X) ↦ by
        rw [show (1 / 4 : ℝ) * exp (-(s + 1) * X) = ((1 / 4 : ℝ) * exp (-s * X)) * exp (-X) by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
        exact mul_le_mul (ptJostDecayExpr_bounds hs1 hX).1 (ptZeroMode_bounds.2 hX).1
          (Real.exp_pos _).le (ptJostDecayExpr_pos hs1 X).le
    rw [integral_const_mul, hlo_i.2] at hm
    exact hm.trans_eq' (by simp only [mul_zero, Real.exp_zero]; ring)
  have hhi : ptK zeta ≤ 1 := by
    have hm := setIntegral_mono_on hK_i hhi_i.1 measurableSet_Ici fun X (hX : 0 ≤ X) ↦ by
      rw [neg_one_mul]; exact (mul_le_mul (ptJost_le_exp hs1 hX) (ptZeroMode_bounds.1 X).2
        (ptZeroMode_bounds.1 X).1.le (Real.exp_pos _).le).trans_eq (mul_one _)
    rw [hhi_i.2] at hm; simp only [mul_zero, Real.exp_zero, div_one] at hm; exact hm
  have hlo' : (1 / 328 : ℝ) ≤ (1 / 4 : ℝ) / (s + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  exact ⟨hlo'.trans hlo, hhi⟩

private lemma ptK1_integrand_props (zeta : ℝ) :
    ContinuousOn (fun X ↦ ptJostDecayExpr (euclidFreq zeta) X *
        (ptZeroMode1 X - ptZeroMode X * ∫ t in Ici X, ptR1 zeta t)) (Ici 0) ∧
      ∀ X ≥ (0 : ℝ), |ptJostDecayExpr (euclidFreq zeta) X *
        (ptZeroMode1 X - ptZeroMode X * ∫ t in Ici X, ptR1 zeta t)| ≤ 150 * exp (-2 * X) := by
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  refine ⟨(contDiff_ptJostDecayExpr s).continuous.continuousOn.mul
    ((((contDiff_ptZeroMode.continuous.continuousOn.const_mul (3 / 2 : ℝ)).mul
      (continuousOn_const.sub contDiff_ptZeroMode.continuous.continuousOn))).sub
      (contDiff_ptZeroMode.continuous.continuousOn.mul (continuousOn_integral_ptR1 zeta))),
    fun X hX ↦ ?_⟩
  have hg := ptZeroMode_bounds.1 X; have hgX := ptZeroMode_bounds.2 hX
  have hg1 : |ptZeroMode1 X| ≤ 6 * exp (-X) := by
    rw [ptZeroMode1, abs_of_nonneg (by nlinarith [hg.1, hg.2])]; nlinarith [hg.1, hg.2, hgX.2]
  have hI_prod : |ptZeroMode X * ∫ t in Ici X, ptR1 zeta t| ≤ 144 * exp (-X) := by
    rw [abs_mul, abs_of_pos hg.1]
    exact (mul_le_mul hg.2 (integral_ptR1_props zeta hX).2 (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [abs_mul, abs_of_pos (ptJostDecayExpr_pos hs1 X)]
  exact (mul_le_mul (ptJost_le_exp hs1 hX) ((abs_sub _ _).trans (add_le_add hg1 hI_prod))
    (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
      rw [show exp (-X) * (6 * exp (-X) + 144 * exp (-X)) = 150 * (exp (-X) * exp (-X)) by ring,
        ← Real.exp_add]; congr 2; ring)

private lemma abs_ptK1_le (zeta : ℝ) : |ptK1 zeta| ≤ 75 := by
  have hp := ptK1_integrand_props zeta
  simpa [ptK1] using (abs_integral_Ici_le_exp (c := 2) (C := 150) two_pos hp.1 hp.2).2.trans_eq
    (by simp only [mul_zero, Real.exp_zero]; norm_num)

private lemma abs_epsK_sub_le {eps : ℝ} (heps : 52 ≤ eps) (zeta : ℝ) :
    |epsK eps zeta - (ptK zeta + eps⁻¹ ^ 2 * ptK1 zeta)| ≤ 3647750 * eps⁻¹ ^ 4 := by
  have heps2 : 2 ≤ eps := by linarith
  have heps0 : eps ≠ 0 := by linarith
  set d := eps⁻¹ ^ 2; set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  let J1 := jostDetSol eps zeta; let J2 := ptJostDecayExpr s
  let g := ptZeroMode; let ge := dimlessZeroMode eps; let g1 := ptZeroMode1
  let I1 : ℝ → ℝ := fun X ↦ ∫ t in Ici X, ptR1 zeta t
  have hi_eps : IntegrableOn (fun X ↦ J1 X * ge X) (Ici 0) :=
    (abs_integral_Ici_le_exp (c := 2) (C := 8) two_pos
      ((contDiff_jostDetSol heps0 zeta).continuous.continuousOn.mul
        (contDiff_dimlessZeroMode eps).continuous.continuousOn) fun X hX ↦ by
        dsimp only [Pi.mul_apply]
        rw [abs_mul, abs_of_pos (jostDetSol_pos heps0 zeta X),
          abs_of_pos (dimlessZeroMode_pos eps X)]
        have h1 : J1 X ≤ exp (-X) := (jostDetSol_le_exp heps0 zeta hX).trans
          (Real.exp_le_exp.mpr (by nlinarith [hs1, hX]))
        have h2 : ge X ≤ 8 * exp (-X) := (dimlessZeroMode_expansion heps2 X).1.trans
          (by linarith [(ptZeroMode_bounds.2 hX).2])
        exact (mul_le_mul h1 h2 (dimlessZeroMode_pos eps X).le (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)).1
  have hi_pt : IntegrableOn (fun X ↦ J2 X * g X) (Ici 0) := integrableOn_ptJost_mul_ptZeroMode zeta
  have hK1p := ptK1_integrand_props zeta
  have hi_pt1 : IntegrableOn (fun X ↦ J2 X * (g1 X - g X * I1 X)) (Ici 0) :=
    (abs_integral_Ici_le_exp (c := 2) (C := 150) two_pos hK1p.1 hK1p.2).1
  have hsub : epsK eps zeta - (ptK zeta + d * ptK1 zeta) =
      ∫ X in Ici (0 : ℝ), (J1 X * ge X - (J2 X * g X + d * (J2 X * (g1 X - g X * I1 X)))) := by
    have hi_rhs : IntegrableOn (fun X ↦ J2 X * g X + d * (J2 X * (g1 X - g X * I1 X))) (Ici 0) :=
      hi_pt.add (hi_pt1.const_mul d)
    change (∫ X in Ici (0 : ℝ), J1 X * ge X) - ((∫ X in Ici (0 : ℝ), J2 X * g X) +
        d * ∫ X in Ici (0 : ℝ), J2 X * (g1 X - g X * I1 X)) = _
    rw [← integral_const_mul, ← integral_add hi_pt (hi_pt1.const_mul d),
      ← integral_sub hi_eps hi_rhs]
  have hc_sub : ContinuousOn
      (fun X ↦ J1 X * ge X - (J2 X * g X + d * (J2 X * (g1 X - g X * I1 X)))) (Ici 0) :=
    ((contDiff_jostDetSol heps0 zeta).continuous.continuousOn.mul
      (contDiff_dimlessZeroMode eps).continuous.continuousOn).sub
      (((contDiff_ptJostDecayExpr s).continuous.continuousOn.mul
        contDiff_ptZeroMode.continuous.continuousOn).add (continuousOn_const.mul hK1p.1))
  have hbd := (abs_integral_Ici_le_exp (c := 2) (C := 7295500 * d ^ 2) two_pos hc_sub
    fun X hX ↦ by
      have hg := ptZeroMode_bounds.1 X; have hgX := ptZeroMode_bounds.2 hX
      have hexp_ge := dimlessZeroMode_expansion heps2 X
      have hrat' : |J1 X / J2 X - (1 - d * I1 X)| ≤ 3646880 * d ^ 2 * exp (-X) :=
        (abs_jost_ratio_taylor_le heps zeta hX).2.trans <| mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hs1) (by positivity)).trans_eq
            (by dsimp [d]; ring)) (Real.exp_pos _).le
      have hge_diff : |ge X - g X| ≤ 3 * d * g X := by
        have hd1 : d ≤ 1 / 4 := (inv_sq_le_of_le (by norm_num) heps2).trans_eq (by norm_num)
        have hg1 : |g1 X| ≤ 3 / 2 * g X := by
          rw [show g1 X = 3 / 2 * g X * (1 - g X) from rfl,
            abs_of_nonneg (by nlinarith [hg.1, hg.2])]; nlinarith [hg.1, hg.2]
        rw [show ge X - g X = (ge X - (g X + d * g1 X)) + d * g1 X by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ d)]
        nlinarith [hexp_ge.2, mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ d),
          show d ^ 2 ≤ 1 / 4 * d by nlinarith [show (0 : ℝ) ≤ d by positivity], hg.1]
      have hge2 : ge X ≤ 2 := hexp_ge.1.trans (by linarith [hg.2])
      have hT1 : |(J1 X / J2 X - (1 - d * I1 X)) * ge X| ≤ 7293760 * d ^ 2 * exp (-X) := by
        rw [abs_mul, abs_of_pos (dimlessZeroMode_pos eps X)]
        exact (mul_le_mul hrat' hge2 (dimlessZeroMode_pos eps X).le
          (by positivity)).trans_eq (by ring)
      have hT2 : |ge X - (g X + d * g1 X) - d * I1 X * (ge X - g X)| ≤
          1740 * d ^ 2 * exp (-X) := by
        have hI1 : |I1 X| ≤ 144 := (integral_ptR1_props zeta hX).2.trans
          (by linarith [Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0)])
        have hC : |d * I1 X * (ge X - g X)| ≤ 432 * d ^ 2 * g X := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ d)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left hI1 (by positivity)) hge_diff (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
        refine (abs_sub _ _).trans (by
          dsimp only [ge, g, g1, d] at *; nlinarith [hexp_ge.2, hC, hgX.2, sq_nonneg (eps⁻¹ ^ 2)])
      have hcore : |(J1 X / J2 X - (1 - d * I1 X)) * ge X +
          (ge X - (g X + d * g1 X) - d * I1 X * (ge X - g X))| ≤ 7295500 * d ^ 2 * exp (-X) :=
        (abs_add_le _ _).trans (by linarith)
      have hJ2_ne : J2 X ≠ 0 := (ptJostDecayExpr_pos hs1 X).ne'
      rw [show J1 X * ge X - (J2 X * g X + d * (J2 X * (g1 X - g X * I1 X))) =
          J2 X * ((J1 X / J2 X - (1 - d * I1 X)) * ge X +
            (ge X - (g X + d * g1 X) - d * I1 X * (ge X - g X))) by field_simp [hJ2_ne]; ring,
        abs_mul, abs_of_pos (ptJostDecayExpr_pos hs1 X)]
      exact (mul_le_mul (ptJost_le_exp hs1 hX) hcore (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [show exp (-X) * (7295500 * d ^ 2 * exp (-X)) =
          7295500 * d ^ 2 * (exp (-X) * exp (-X)) by ring, ← Real.exp_add]; congr 2; ring)).2
  rw [hsub]; refine hbd.trans_eq ?_; dsimp only [d]; simp only [mul_zero, Real.exp_zero]; ring

private noncomputable def lowFreqLead (zeta : ℝ) : ℝ :=
  -(∫ t in Ici (0 : ℝ), ptR1 zeta t) + ptK1 zeta / ptK zeta + 2 / euclidFreq zeta

private lemma abs_lowFreq_det_diff_le {eps zeta : ℝ} (heps : 1000 ≤ eps)
    (hzeta : zeta ∈ Ioc (0 : ℝ) 80) :
    |oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta - eps⁻¹ ^ 2 * lowFreqLead zeta| ≤
      2600000000 * eps⁻¹ ^ 4 := by
  have heps52 : 52 ≤ eps := by linarith
  have heps0 : eps ≠ 0 := by linarith
  have hz0 : zeta ≠ 0 := hzeta.1.ne'
  set d := eps⁻¹ ^ 2; set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  have hd_bd : d ≤ 1 / 1000000 := (inv_sq_le_of_le (by norm_num) heps).trans_eq (by norm_num)
  obtain ⟨hK_lo, _⟩ := ptK_bounds hzeta; have hK_pos : 0 < ptK zeta := by linarith
  set x := epsK eps zeta / ptK zeta - 1
  have hx_sub : |x - d * (ptK1 zeta / ptK zeta)| ≤ 1196462000 * d ^ 2 := by
    rw [show x - d * (ptK1 zeta / ptK zeta) = (epsK eps zeta - (ptK zeta + d * ptK1 zeta)) /
        ptK zeta by dsimp [x]; field_simp [hK_pos.ne']; ring, abs_div, abs_of_pos hK_pos]
    exact (div_le_div₀ (by positivity) (abs_epsK_sub_le heps52 zeta) (by norm_num) hK_lo).trans_eq
      (by dsimp [d]; ring)
  have hx_bd : |x| ≤ 25800 * d := by
    have hK1_div : |d * (ptK1 zeta / ptK zeta)| ≤ 24600 * d := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ d), abs_div, abs_of_pos hK_pos]
      exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (abs_ptK1_le zeta)
        (by norm_num) hK_lo) (by positivity)).trans_eq (by ring)
    have hx_d2 : 1196462000 * d ^ 2 ≤ 1200 * d := by
      nlinarith [hd_bd, show (0 : ℝ) ≤ d by positivity]
    rw [show x = (x - d * (ptK1 zeta / ptK zeta)) + d * (ptK1 zeta / ptK zeta) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hxhalf : |x| ≤ 1 / 2 := hx_bd.trans (by nlinarith)
  have hKrat : epsK eps zeta / ptK zeta = 1 + x := by dsimp [x]; ring
  have hepsK_pos : 0 < epsK eps zeta :=
    (div_pos_iff_of_pos_right hK_pos).mp (hKrat ▸ by linarith [(abs_le.mp hxhalf).1])
  have hlogK : |log (epsK eps zeta / ptK zeta) - d * (ptK1 zeta / ptK zeta)| ≤
      2527742000 * d ^ 2 := by
    rw [hKrat, show log (1 + x) - d * (ptK1 zeta / ptK zeta) =
        (log (1 + x) - x) + (x - d * (ptK1 zeta / ptK zeta)) by ring]
    have hx2 : x ^ 2 ≤ (25800 * d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_bd 2
    exact (abs_add_le _ _).trans (by nlinarith [abs_log_one_add_sub_two_sq hxhalf])
  have hlogJ' : |log (jostDetSol eps zeta 0 / ptJostDecayExpr s 0) +
      d * ∫ t in Ici (0 : ℝ), ptR1 zeta t| ≤ 370080 * d ^ 2 := by
    have hlogJ := (abs_jost_ratio_taylor_le heps52 zeta le_rfl).1
    simp only [neg_zero, Real.exp_zero, mul_one] at hlogJ
    exact hlogJ.trans ((mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hs1)
      (by positivity)).trans_eq (by dsimp [d]; ring))
  have hborn :
      |(wellBornIntegral eps - ptBornIntegral) / (2 * s) - d * (2 / s)| ≤ 60 * d ^ 2 := by
    rw [ptBornIntegral_eq, show (wellBornIntegral eps - 6) / (2 * s) - d * (2 / s) =
        (wellBornIntegral eps - 6 - 4 * d) / (2 * s) by field_simp [(by positivity : s ≠ 0)]; ring,
      abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
    exact (div_le_div₀ (by positivity) (abs_wellBornIntegral_sub_le (by linarith)) zero_lt_two
      (by linarith : (2 : ℝ) ≤ 2 * s)).trans_eq (by dsimp [d]; ring)
  have hdet_eq : oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta =
      log (jostDetSol eps zeta 0 / ptJostDecayExpr s 0) + log (epsK eps zeta / ptK zeta) +
        (wellBornIntegral eps - ptBornIntegral) / (2 * s) := by
    have hD1 : halfLineDet eps zeta = (zeta ^ 2 / s) * jostDetSol eps zeta 0 * epsK eps zeta := by
      rw [halfLineDet_apply, neg_deriv_jostDetSol_zero_eq heps0 zeta]; dsimp [epsK, s]; ring
    have hD2 : ptHalfLineDet zeta = (zeta ^ 2 / s) * ptJostDecayExpr s 0 * ptK zeta := by
      rw [ptHalfLineDet_eq_jost, neg_deriv_ptJostDecayExpr_zero_eq zeta]; dsimp [ptK, s]; ring
    have hrat : halfLineDet eps zeta / ptHalfLineDet zeta =
        (jostDetSol eps zeta 0 / ptJostDecayExpr s 0) * (epsK eps zeta / ptK zeta) := by
      rw [hD1, hD2]; field_simp [hz0, (by positivity : s ≠ 0), (ptJostDecayExpr_pos hs1 0).ne',
        hK_pos.ne']
    rw [oneLoopDetIntegrand_apply, ptDetIntegrand_apply,
      show log (halfLineDet eps zeta) + wellBornIntegral eps / (2 * s) -
          (log (ptHalfLineDet zeta) + ptBornIntegral / (2 * s)) =
        log (halfLineDet eps zeta / ptHalfLineDet zeta) + (wellBornIntegral eps - ptBornIntegral) /
          (2 * s) by
        rw [Real.log_div (halfLineDet_pos heps0 hz0).ne' (ptHalfLineDet_pos hz0).ne']; ring,
      hrat, Real.log_mul (div_pos (jostDetSol_pos heps0 zeta 0) (ptJostDecayExpr_pos hs1 0)).ne'
        (div_pos hepsK_pos hK_pos).ne']
  rw [hdet_eq, show (log (jostDetSol eps zeta 0 / ptJostDecayExpr s 0) +
        log (epsK eps zeta / ptK zeta) + (wellBornIntegral eps - ptBornIntegral) / (2 * s)) -
      d * lowFreqLead zeta =
    (log (jostDetSol eps zeta 0 / ptJostDecayExpr s 0) + d * ∫ t in Ici (0 : ℝ), ptR1 zeta t) +
      (log (epsK eps zeta / ptK zeta) - d * (ptK1 zeta / ptK zeta)) +
      ((wellBornIntegral eps - ptBornIntegral) / (2 * s) - d * (2 / s)) by
    dsimp [lowFreqLead, s]; ring]
  have hd4 : d ^ 2 = eps⁻¹ ^ 4 := by dsimp only [d]; ring
  rw [hd4] at hlogJ' hlogK hborn
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hlogJ' hlogK) hborn).trans
      (by linarith [show (0 : ℝ) ≤ eps⁻¹ ^ 4 by positivity]))

private lemma lowFreqLead_eq_firstOrderDetIntegrand {zeta : ℝ} (hzeta : zeta ∈ Ioc (0 : ℝ) 80) :
    lowFreqLead zeta = firstOrderDetIntegrand zeta := by
  obtain ⟨C1, _, eps1, _, hbd1⟩ := abs_riccati_diff_eventually_le hzeta.1.ne'
  have hle : ∀ eps ≥ max 1000 eps1,
      |lowFreqLead zeta - firstOrderDetIntegrand zeta| ≤ (2600000000 + C1) * eps⁻¹ ^ 2 := by
    intro eps heps
    have hd : 0 < eps⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr
      (by linarith [(le_max_left 1000 eps1).trans heps]))
    have h1 := abs_lowFreq_det_diff_le ((le_max_left 1000 eps1).trans heps) hzeta
    have h2 := hbd1 eps ((le_max_right 1000 eps1).trans heps)
    have hmul : eps⁻¹ ^ 2 * |lowFreqLead zeta - firstOrderDetIntegrand zeta| ≤
        (2600000000 + C1) * eps⁻¹ ^ 4 := by
      rw [← abs_of_pos hd, ← abs_mul, show eps⁻¹ ^ 2 * (lowFreqLead zeta -
          firstOrderDetIntegrand zeta) =
        (oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta -
          eps⁻¹ ^ 2 * firstOrderDetIntegrand zeta) -
        (oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta - eps⁻¹ ^ 2 * lowFreqLead zeta) by
          ring]
      exact (abs_sub _ _).trans (by linarith)
    exact le_of_mul_le_mul_left (hmul.trans_eq (by ring)) hd
  have h0 : |lowFreqLead zeta - firstOrderDetIntegrand zeta| ≤ 0 :=
    ge_of_tendsto (by simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (2600000000 + C1) :
        Tendsto (fun eps : ℝ ↦ (2600000000 + C1) * eps⁻¹ ^ 2) atTop (𝓝 0))
      ((eventually_ge_atTop (max 1000 eps1)).mono fun eps heps ↦ hle eps heps)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))

/-- Uniform large-`ε` asymptotic expansion `F_det(ε) = F_PT - C_∞ / ε² + O(ε⁻⁴)`
(`eq:large-energy-asymptotic`). -/
theorem exists_oneLoopDetF_large_eps_asymptotics :
    ∃ C > (0 : ℝ), ∃ eps0 ≥ (3 : ℝ), ∀ eps ≥ eps0,
      |oneLoopDetF eps - (ptOneLoopF - largeEpsCInf / eps ^ 2)| ≤ C / eps ^ 4 := by
  refine ⟨53000000000, by norm_num, 1000, by norm_num, fun eps heps ↦ ?_⟩
  have heps36 : 36 ≤ eps := by linarith
  have heps0 : eps ≠ 0 := by linarith
  set d := eps⁻¹ ^ 2
  let f : ℝ → ℝ := fun zeta ↦
    oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta - d * firstOrderDetIntegrand zeta
  have hi12 : IntegrableOn (fun zeta ↦ oneLoopDetIntegrand eps zeta - ptDetIntegrand zeta)
      (Ioi 0) := (integrableOn_oneLoopDetIntegrand heps0).sub integrableOn_ptDetIntegrand
  have hi_f : IntegrableOn f (Ioi 0) := hi12.sub (integrableOn_firstOrderDetIntegrand.const_mul d)
  have hF_eq : oneLoopDetF eps - (ptOneLoopF - largeEpsCInf / eps ^ 2) =
      1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), f zeta := by
    have h0 : oneLoopDetF eps - (ptOneLoopF - largeEpsCInf / eps ^ 2) = 1 / (2 * Real.pi) *
        ((∫ z in Ioi (0 : ℝ), oneLoopDetIntegrand eps z) - (∫ z in Ioi (0 : ℝ), ptDetIntegrand z) -
          d * ∫ z in Ioi (0 : ℝ), firstOrderDetIntegrand z) := by
      rw [oneLoopDetF_def, ptOneLoopF_def, largeEpsCInf_def, firstOrderOneLoopShift_def]
      dsimp [d]; ring
    rw [h0, ← integral_sub (integrableOn_oneLoopDetIntegrand heps0) integrableOn_ptDetIntegrand,
      ← integral_const_mul, ← integral_sub hi12 (integrableOn_firstOrderDetIntegrand.const_mul d)]
  have hi_inv2 : IntegrableOn (fun z : ℝ ↦ (z ^ 2)⁻¹) (Ioi 80) ∧
      ∫ z in Ioi (80 : ℝ), (z ^ 2)⁻¹ = 1 / 80 := by
    have hd : ∀ z ∈ Ici (80 : ℝ), HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((z ^ 2)⁻¹) z := fun z hz ↦
      (hasDerivAt_inv (by linarith [mem_Ici.mp hz] : z ≠ 0)).neg.congr_deriv (by ring)
    have hlim : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun z _ ↦ inv_nonneg.mpr (sq_nonneg z)) hlim
    exact ⟨hi, by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim]; ring⟩
  have hI_lo : ∫ zeta in Ioc (0 : ℝ) 80, |f zeta| ≤ 208000000000 * d ^ 2 := by
    have hm := setIntegral_mono_on (hi_f.mono_set Ioc_subset_Ioi_self).abs
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
        IntegrableOn (fun _ : ℝ ↦ (2600000000 * d ^ 2 : ℝ)) (Ioc 0 80)) measurableSet_Ioc
      (fun z hz ↦ by
        dsimp only [f]; rw [← lowFreqLead_eq_firstOrderDetIntegrand hz]
        exact (abs_lowFreq_det_diff_le heps hz).trans_eq (by dsimp [d]; ring))
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul] at hm; linarith
  have hI_hi : ∫ zeta in Ioi (80 : ℝ), |f zeta| ≤ 203184 * d ^ 2 := by
    have hm := setIntegral_mono_on (hi_f.mono_set (Ioi_subset_Ioi (by norm_num))).abs
      (hi_inv2.1.const_mul (16254720 * d ^ 2)) measurableSet_Ioi fun z (hz : 80 < z) ↦
      (abs_highFreq_det_diff_le heps36 hz.le).trans_eq (by dsimp [d]; ring)
    rw [integral_const_mul, hi_inv2.2] at hm; exact hm.trans_eq (by ring)
  have hI_tot : |∫ zeta in Ioi (0 : ℝ), f zeta| ≤ 208000203184 * d ^ 2 := by
    have hsplit := setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc (0 : ℝ) 80) (h2 : _ ∈ Ioi (80 : ℝ)) ↦
        not_lt_of_ge h1.2 h2) measurableSet_Ioi (hi_f.mono_set Ioc_subset_Ioi_self).abs
      (hi_f.mono_set (Ioi_subset_Ioi (by norm_num))).abs
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 80)] at hsplit
    exact abs_integral_le_integral_abs.trans (by linarith [hsplit])
  rw [hF_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  have hpi : 1 / (2 * Real.pi) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.two_le_pi])
  calc (1 / (2 * Real.pi)) * |∫ zeta in Ioi (0 : ℝ), f zeta|
      ≤ (1 / 4 : ℝ) * (208000203184 * d ^ 2) :=
        mul_le_mul hpi hI_tot (abs_nonneg _) (by positivity)
    _ ≤ 53000000000 / eps ^ 4 := by
        rw [show (1 / 4 : ℝ) * (208000203184 * d ^ 2) = 52000050796 / eps ^ 4 by
          dsimp [d]; rw [inv_pow]; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Papers.arxiv_2609_27178
