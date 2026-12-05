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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Order Large-`ε` Variation and Pöschl–Teller Riccati Identity

Exact first-order perturbation coefficient `C_∞ = 1 / (10 √3)` (`eq:Cinf-trace`,
`eq:Cinf-numerical`) and Pöschl–Teller Riccati / Green-function integration-by-parts identity
for the large-`ε` one-loop mass shift under standard Lean axioms.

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

/-! ### 1. First-Order Perturbation Coefficient `C_∞ = 1 / (10 √3)` -/

/-- First-order large-`ε` Euclidean determinant integrand `-6 / (5 s (4 s² - 1))`
(`s = √(1 + ζ²)`). -/
noncomputable def firstOrderDetIntegrand (zeta : ℝ) : ℝ :=
  let s := euclidFreq zeta; -(6 : ℝ) / (5 * s * (4 * s ^ 2 - 1))

/-- Function-level unfolding of `firstOrderDetIntegrand`. -/
theorem firstOrderDetIntegrand_def : firstOrderDetIntegrand = fun zeta ↦
    -(6 : ℝ) / (5 * euclidFreq zeta * (4 * euclidFreq zeta ^ 2 - 1)) := by rfl

/-- Pointwise evaluation of `firstOrderDetIntegrand`. -/
theorem firstOrderDetIntegrand_apply (zeta : ℝ) : firstOrderDetIntegrand zeta =
    -(6 : ℝ) / (5 * euclidFreq zeta * (4 * euclidFreq zeta ^ 2 - 1)) := by rfl

/-- Strict negativity `firstOrderDetIntegrand zeta < 0` on `ℝ`. -/
theorem firstOrderDetIntegrand_neg (zeta : ℝ) : firstOrderDetIntegrand zeta < 0 := by
  rw [firstOrderDetIntegrand_apply]; have := one_le_euclidFreq zeta
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by positivity) (by nlinarith))

/-- First-order one-loop energy shift `δF^(1)` (`eq:Cinf-trace`). -/
noncomputable def firstOrderOneLoopShift : ℝ :=
  1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), firstOrderDetIntegrand zeta

/-- Function-level unfolding of `firstOrderOneLoopShift`. -/
theorem firstOrderOneLoopShift_def : firstOrderOneLoopShift =
    1 / (2 * Real.pi) * ∫ zeta in Ioi (0 : ℝ), firstOrderDetIntegrand zeta := by rfl

/-- Asymptotic coefficient `C_∞ = -δF^(1)` in `F(ε) = F_PT - C_∞ / ε² + O(ε⁻⁴)`
(`eq:large-energy-asymptotic`). -/
noncomputable def largeEpsCInf : ℝ := -firstOrderOneLoopShift

/-- Function-level unfolding of `largeEpsCInf`. -/
theorem largeEpsCInf_def : largeEpsCInf = -firstOrderOneLoopShift := by rfl

private noncomputable def firstOrderAntideriv (zeta : ℝ) : ℝ :=
  -(6 / (5 * sqrt 3)) * Real.arctan (zeta / (sqrt 3 * euclidFreq zeta))

private lemma hasDerivAt_firstOrderAntideriv (zeta : ℝ) :
    HasDerivAt firstOrderAntideriv (firstOrderDetIntegrand zeta) zeta := by
  set s := euclidFreq zeta; have hs := euclidFreq_pos zeta
  have hsq : s ^ 2 = 1 + zeta ^ 2 := euclidFreq_sq zeta
  have h3 : sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hds : HasDerivAt euclidFreq (zeta / s) zeta := by
    rw [euclidFreq_def]
    refine (((hasDerivAt_pow 2 zeta).const_add 1).sqrt (by positivity)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [← euclidFreq_apply]; dsimp only [s]; field_simp [hs.ne']
  have hdiv : HasDerivAt (fun t ↦ t / euclidFreq t) (1 / s ^ 3) zeta := by
    refine ((hasDerivAt_id' zeta).div hds hs.ne').congr_deriv ?_
    change (1 * s - zeta * (zeta / s)) / s ^ 2 = 1 / s ^ 3
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp [hs_ne]; linear_combination hsq
  have harg : HasDerivAt (fun t ↦ t / (sqrt 3 * euclidFreq t)) (1 / (sqrt 3 * s ^ 3)) zeta := by
    have hmul := (hdiv.const_mul (sqrt 3)⁻¹).congr_deriv (show (sqrt 3)⁻¹ * (1 / s ^ 3) =
      1 / (sqrt 3 * s ^ 3) by ring)
    exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
  refine (((Real.hasDerivAt_arctan (zeta / (sqrt 3 * s))).comp zeta harg).const_mul
    (-(6 / (5 * sqrt 3)))).congr_deriv ?_
  have h4s : 4 * s ^ 2 - 1 ≠ 0 := by have := one_le_euclidFreq zeta; nlinarith
  rw [firstOrderDetIntegrand_apply,
    show 1 + (zeta / (sqrt 3 * s)) ^ 2 = (4 * s ^ 2 - 1) / (3 * s ^ 2)
      by rw [div_pow, mul_pow, h3, one_add_div (by positivity), div_eq_div_iff (by positivity)
        (by positivity)]; linear_combination -3 * s ^ 2 * hsq, one_div_div]
  change -(6 / (5 * sqrt 3)) * (3 * s ^ 2 / (4 * s ^ 2 - 1) * (1 / (sqrt 3 * s ^ 3))) =
    -6 / (5 * s * (4 * s ^ 2 - 1))
  field_simp [(by positivity : sqrt 3 ≠ 0), hs.ne', h4s]; rw [h3]

private lemma tendsto_firstOrderAntideriv_atTop :
    Tendsto firstOrderAntideriv atTop (𝓝 (-(Real.pi / (5 * sqrt 3)))) := by
  have hdiv_s : Tendsto (fun z : ℝ ↦ z / euclidFreq z) atTop (𝓝 1) :=
    (by simpa [one_div] using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const 1
      ).sqrt.inv₀ (by norm_num) : Tendsto (fun z : ℝ ↦ 1 / sqrt (z⁻¹ ^ 2 + 1)) atTop (𝓝 1)).congr'
      <| (eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
        dsimp only; rw [euclidFreq_apply, show 1 + z ^ 2 = z ^ 2 * (z⁻¹ ^ 2 + 1) by
          field_simp [hz.ne'], Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
        field_simp [hz.ne']
  have harg_lim : Tendsto (fun z : ℝ ↦ z / (sqrt 3 * euclidFreq z)) atTop (𝓝 (sqrt 3)⁻¹) := by
    have h0 := hdiv_s.const_mul (sqrt 3)⁻¹
    rw [mul_one] at h0
    exact h0.congr fun z ↦ by ring
  have harc := (Real.continuous_arctan.continuousAt.tendsto.comp harg_lim).const_mul
    (-(6 / (5 * sqrt 3)))
  rwa [Real.arctan_inv_sqrt_three,
    show -(6 / (5 * sqrt 3)) * (Real.pi / 6) = -(Real.pi / (5 * sqrt 3)) by ring] at harc

/-- Integrability of `firstOrderDetIntegrand` on `(0, ∞)`. -/
theorem integrableOn_firstOrderDetIntegrand :
    IntegrableOn firstOrderDetIntegrand (Ioi (0 : ℝ)) :=
  (integrableOn_Ioi_deriv_of_nonneg' (fun z _ ↦ (hasDerivAt_firstOrderAntideriv z).neg)
    (fun z _ ↦ neg_nonneg.mpr (firstOrderDetIntegrand_neg z).le)
    tendsto_firstOrderAntideriv_atTop.neg).neg.congr_fun (fun _ _ ↦ by dsimp; ring)
    measurableSet_Ioi

/-- Exact closed form `δF^(1) = -1 / (10 √3)` (`eq:Cinf-trace`). -/
theorem firstOrderOneLoopShift_eq : firstOrderOneLoopShift = -(1 / (10 * sqrt 3)) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ ↦ hasDerivAt_firstOrderAntideriv z)
    integrableOn_firstOrderDetIntegrand tendsto_firstOrderAntideriv_atTop
  rw [show firstOrderAntideriv 0 = 0 by simp [firstOrderAntideriv], sub_zero] at hftc
  rw [firstOrderOneLoopShift_def, hftc]
  field_simp [Real.pi_ne_zero, (by positivity : sqrt 3 ≠ 0)]; ring

/-- Exact closed form `C_∞ = 1 / (10 √3)` (`eq:large-energy-asymptotic`). -/
theorem largeEpsCInf_eq : largeEpsCInf = 1 / (10 * sqrt 3) := by
  rw [largeEpsCInf_def, firstOrderOneLoopShift_eq]; ring

/-- Strict positivity `0 < C_∞`. -/
theorem largeEpsCInf_pos : 0 < largeEpsCInf := by rw [largeEpsCInf_eq]; positivity

/-- Rigorous numerical bracket `0.05773 < C_∞ < 0.05774` matching `0.0577352`
(`eq:Cinf-numerical`). -/
theorem largeEpsCInf_bounds : (0.05773 : ℝ) < largeEpsCInf ∧ largeEpsCInf < (0.05774 : ℝ) := by
  rw [largeEpsCInf_eq]
  have hlo : (1.73205 : ℝ) < sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : sqrt 3 < (1.73206 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨(by norm_num : (0.05773 : ℝ) < 1 / (10 * 1.73206)).trans
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)),
    (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 10 * 1.73205) (by linarith)).trans
      (by norm_num)⟩

/-! ### 2. Exact Pöschl–Teller Riccati / Green-Function IBP Identity -/

private lemma ptPoly_pos {s : ℝ} (hs : 1 ≤ s) (X : ℝ) :
    0 < 3 * Real.tanh (X / 2) ^ 2 + 6 * s * Real.tanh (X / 2) + 4 * s ^ 2 - 1 := by
  have := Real.neg_one_lt_tanh (X / 2)
  rw [show 3 * Real.tanh (X / 2) ^ 2 + 6 * s * Real.tanh (X / 2) + 4 * s ^ 2 - 1 =
    3 * (Real.tanh (X / 2) + s) ^ 2 + (s ^ 2 - 1) by ring]
  nlinarith [sq_nonneg (Real.tanh (X / 2) + s)]

/-- Global strict positivity `0 < ptJostDecayExpr s X` for all `s ≥ 1` and `X : ℝ`. -/
theorem ptJostDecayExpr_pos {s : ℝ} (hs : 1 ≤ s) (X : ℝ) : 0 < ptJostDecayExpr s X := by
  rw [ptJostDecayExpr_apply]
  exact div_pos (mul_pos (Real.exp_pos _) (ptPoly_pos hs X)) (by positivity)

/-- Uniform two-sided exponential envelope `(1/4) e^{-sX} ≤ ptJostDecayExpr s X ≤ e^{-sX}` for
all `s ≥ 1` and `X ≥ 0`. -/
theorem ptJostDecayExpr_bounds {s X : ℝ} (hs : 1 ≤ s) (hX : 0 ≤ X) :
    (1 / 4 : ℝ) * exp (-s * X) ≤ ptJostDecayExpr s X ∧ ptJostDecayExpr s X ≤ exp (-s * X) := by
  rw [ptJostDecayExpr_apply]; set t := Real.tanh (X / 2)
  have ht0 := tanh_nonneg_of_nonneg (by linarith : 0 ≤ X / 2)
  have ht1 : t ≤ 1 := (abs_le.mp (abs_tanh_le_one (X / 2))).2
  have hden : 0 < (2 * s + 1) * (2 * s + 2) := by positivity
  have hlo : (1 / 4 : ℝ) * ((2 * s + 1) * (2 * s + 2)) ≤
      3 * t ^ 2 + 6 * s * t + 4 * s ^ 2 - 1 := by
    nlinarith [sq_nonneg t, mul_nonneg (by linarith : 0 ≤ s) ht0]
  rw [le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨(mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le).trans_eq' (by ring),
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (Real.exp_pos _).le⟩

/-- Upper exponential bound `ptJostDecayExpr s X ≤ exp (-X)` for `1 ≤ s`, `0 ≤ X`. -/
theorem ptJost_le_exp {s X : ℝ} (hs : 1 ≤ s) (hX : 0 ≤ X) :
    ptJostDecayExpr s X ≤ exp (-X) :=
  (ptJostDecayExpr_bounds hs hX).2.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- Uniform ratio bound `ptJostDecayExpr s t / ptJostDecayExpr s X ≤ 4 e^{-s(t - X)}` for all
`1 ≤ s` and `0 ≤ X ≤ t`. -/
theorem ptJostDecayExpr_ratio_le {s X t : ℝ} (hs : 1 ≤ s) (hX : 0 ≤ X) (hXt : X ≤ t) :
    ptJostDecayExpr s t / ptJostDecayExpr s X ≤ 4 * exp (-s * (t - X)) :=
  (div_le_div₀ (Real.exp_pos _).le (ptJostDecayExpr_bounds hs (hX.trans hXt)).2
    (by positivity) (ptJostDecayExpr_bounds hs hX).1).trans_eq (by
      rw [show exp (-s * t) / (1 / 4 * exp (-s * X)) = 4 * (exp (-s * t) / exp (-s * X)) by ring,
        ← Real.exp_sub]; congr 2; ring)

private lemma ptJost_ratio_sq_le {s X t : ℝ} (hs : 1 ≤ s) (hX : 0 ≤ X) (hXt : X ≤ t) :
    (ptJostDecayExpr s t / ptJostDecayExpr s X) ^ 2 ≤ 16 * exp (-2 * s * (t - X)) := by
  have hp := pow_le_pow_left₀ (div_nonneg (ptJostDecayExpr_pos hs t).le
    (ptJostDecayExpr_pos hs X).le) (ptJostDecayExpr_ratio_le hs hX hXt) 2
  rwa [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-s * (t - X)) =
    -2 * s * (t - X) by ring, show (4 : ℝ) ^ 2 = 16 by norm_num] at hp

private lemma hasDerivAt_ptJostDecayExpr_local (s X : ℝ) :
    HasDerivAt (ptJostDecayExpr s) (exp (-s * X) *
      (-s * (3 * Real.tanh (X / 2) ^ 2 + 6 * s * Real.tanh (X / 2) + 4 * s ^ 2 - 1) +
        3 * (Real.tanh (X / 2) + s) * (1 - Real.tanh (X / 2) ^ 2)) /
      ((2 * s + 1) * (2 * s + 2))) X := by
  rw [ptJostDecayExpr_def]; have ht := hasDerivAt_tanh_half X
  have he : HasDerivAt (fun y : ℝ ↦ exp (-s * y)) (-s * exp (-s * X)) X := by
    simpa [mul_comm] using ((hasDerivAt_id' X).const_mul (-s)).exp
  have hP : HasDerivAt (fun y : ℝ ↦
      3 * Real.tanh (y / 2) ^ 2 + 6 * s * Real.tanh (y / 2) + 4 * s ^ 2 - 1)
      (3 * (Real.tanh (X / 2) + s) * (1 - Real.tanh (X / 2) ^ 2)) X := by
    convert ((((ht.pow 2).const_mul 3).add (ht.const_mul (6 * s))).add_const
      (4 * s ^ 2)).sub_const 1 using 1; ring
  convert (he.mul hP).div_const ((2 * s + 1) * (2 * s + 2)) using 1; ring

/-- Pöschl–Teller Riccati variable `r_PT(X) = J_PT'(X) / J_PT(X) + s`. -/
noncomputable def ptRiccatiR (zeta X : ℝ) : ℝ :=
  deriv (ptJostDecayExpr (euclidFreq zeta)) X / ptJostDecayExpr (euclidFreq zeta) X +
    euclidFreq zeta

/-- Function-level unfolding of `ptRiccatiR`. -/
theorem ptRiccatiR_def (zeta : ℝ) : ptRiccatiR zeta = fun X ↦
    deriv (ptJostDecayExpr (euclidFreq zeta)) X / ptJostDecayExpr (euclidFreq zeta) X +
      euclidFreq zeta := by rfl

/-- Pointwise evaluation of `ptRiccatiR`. -/
theorem ptRiccatiR_apply (zeta X : ℝ) : ptRiccatiR zeta X =
    deriv (ptJostDecayExpr (euclidFreq zeta)) X / ptJostDecayExpr (euclidFreq zeta) X +
      euclidFreq zeta := by rfl

/-- Explicit rational formula for `ptRiccatiR`. -/
theorem ptRiccatiR_eq (zeta X : ℝ) :
    let s := euclidFreq zeta; let t := Real.tanh (X / 2);
    ptRiccatiR zeta X =
      3 * (1 - t ^ 2) * (t + s) / (3 * t ^ 2 + 6 * s * t + 4 * s ^ 2 - 1) := by
  intro s t; set P := 3 * t ^ 2 + 6 * s * t + 4 * s ^ 2 - 1
  have hs0 := euclidFreq_pos zeta; have hP : P ≠ 0 := (ptPoly_pos (one_le_euclidFreq zeta) X).ne'
  rw [ptRiccatiR_apply, (hasDerivAt_ptJostDecayExpr_local s X).deriv, ptJostDecayExpr_apply]
  change (exp (-s * X) * (-s * P + 3 * (t + s) * (1 - t ^ 2)) / ((2 * s + 1) * (2 * s + 2))) /
      (exp (-s * X) * P / ((2 * s + 1) * (2 * s + 2))) + s = 3 * (1 - t ^ 2) * (t + s) / P
  rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (Real.exp_ne_zero _),
    div_add' _ _ _ hP]; congr 1; ring

/-- Strict positivity `0 < ptRiccatiR zeta X` on `ℝ`. -/
theorem ptRiccatiR_pos (zeta X : ℝ) : 0 < ptRiccatiR zeta X := by
  rw [ptRiccatiR_eq]
  have hts : 0 < Real.tanh (X / 2) + euclidFreq zeta := by
    linarith [Real.neg_one_lt_tanh (X / 2), one_le_euclidFreq zeta]
  exact div_pos (mul_pos (mul_pos (by norm_num) (one_sub_tanh_sq_pos (X / 2))) hts)
    (ptPoly_pos (one_le_euclidFreq zeta) X)

/-- Exponential decay bound `ptRiccatiR zeta X ≤ 8 / euclidFreq zeta * exp (-X)` for `X ≥ 0`. -/
theorem ptRiccatiR_le {zeta X : ℝ} (hX : 0 ≤ X) :
    ptRiccatiR zeta X ≤ 8 / euclidFreq zeta * exp (-X) := by
  rw [ptRiccatiR_eq]; set s := euclidFreq zeta; have hs := one_le_euclidFreq zeta
  have ht0 := tanh_nonneg_of_nonneg (by linarith : 0 ≤ X / 2)
  have ht1 : Real.tanh (X / 2) ≤ 1 := (abs_le.mp (abs_tanh_le_one (X / 2))).2
  have hnum : 3 * (1 - Real.tanh (X / 2) ^ 2) * (Real.tanh (X / 2) + s) ≤
      3 * (4 * exp (-X)) * (2 * s) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (one_sub_tanh_half_sq_le_exp hX) (by norm_num))
      (by linarith) (by linarith) (by positivity)
  have hden : 3 * s ^ 2 ≤
      3 * Real.tanh (X / 2) ^ 2 + 6 * s * Real.tanh (X / 2) + 4 * s ^ 2 - 1 := by
    nlinarith [sq_nonneg (Real.tanh (X / 2)), mul_nonneg (by linarith : 0 ≤ s) ht0]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
    (by field_simp [(by linarith : 0 < s).ne']; ring)

/-- Riccati positivity condition `ptRiccatiR zeta 0 / euclidFreq zeta < 1` for `zeta ≠ 0`. -/
theorem ptRiccatiR_zero_div_lt_one {zeta : ℝ} (hzeta : zeta ≠ 0) :
    ptRiccatiR zeta 0 / euclidFreq zeta < 1 := by
  rw [ptRiccatiR_eq]
  simp only [zero_div, Real.tanh_zero, sq, mul_zero, zero_add, sub_zero, add_zero]
  have hs := one_lt_euclidFreq hzeta; rw [div_div, div_lt_one (by nlinarith)]; nlinarith

/-- Pöschl–Teller Riccati ODE `r_PT'(X) = 2 s r_PT(X) - r_PT(X)² - ptWell X`. -/
theorem hasDerivAt_ptRiccatiR (zeta X : ℝ) :
    HasDerivAt (ptRiccatiR zeta)
      (2 * euclidFreq zeta * ptRiccatiR zeta X - ptRiccatiR zeta X ^ 2 - ptWell X) X := by
  set s := euclidFreq zeta
  obtain ⟨_, _, _, hd⟩ := c2_props ((contDiff_ptJostDecayExpr s).of_le (by simp))
  have hJ_ne : ptJostDecayExpr s X ≠ 0 := (ptJostDecayExpr_pos (one_le_euclidFreq zeta) X).ne'
  rw [ptRiccatiR_def]; refine (((hd X).2.fun_div (hd X).1 hJ_ne).add_const s).congr_deriv ?_
  rw [deriv_deriv_ptJostDecayExpr s X]; dsimp only [s]
  have hinv : ptJostDecayExpr (euclidFreq zeta) X ^ 2 *
      (ptJostDecayExpr (euclidFreq zeta) X)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hJ_ne, one_pow]
  field_simp [hJ_ne]; linear_combination (euclidFreq zeta ^ 2 - ptWell X) * hinv

/-- Asymptotic boundary condition `ptRiccatiR zeta X → 0` as `X → +∞`. -/
theorem tendsto_ptRiccatiR_atTop (zeta : ℝ) : Tendsto (ptRiccatiR zeta) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun X ↦ (ptRiccatiR_pos zeta X).le)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun X hX ↦ ptRiccatiR_le hX) ?_
  simpa [neg_one_mul] using (tendsto_exp_neg_mul one_pos).const_mul (8 / euclidFreq zeta)

/-- First-order Pöschl–Teller Riccati perturbation `ptR1(ζ, X)` on `[0, ∞)`. -/
noncomputable def ptR1 (zeta X : ℝ) : ℝ :=
  -(1 / ptJostDecayExpr (euclidFreq zeta) X ^ 2) *
    ∫ t in Ici X, ptJostDecayExpr (euclidFreq zeta) t ^ 2 * largeEpsW1 t

/-- Function-level unfolding of `ptR1`. -/
theorem ptR1_def (zeta : ℝ) : ptR1 zeta = fun X ↦
    -(1 / ptJostDecayExpr (euclidFreq zeta) X ^ 2) *
      ∫ t in Ici X, ptJostDecayExpr (euclidFreq zeta) t ^ 2 * largeEpsW1 t := by rfl

/-- Pointwise evaluation of `ptR1`. -/
theorem ptR1_apply (zeta X : ℝ) : ptR1 zeta X =
    -(1 / ptJostDecayExpr (euclidFreq zeta) X ^ 2) *
      ∫ t in Ici X, ptJostDecayExpr (euclidFreq zeta) t ^ 2 * largeEpsW1 t := by rfl

/-- Integrability of `ptJostDecayExpr s ^ 2 * largeEpsW1` on `[X, ∞)`. -/
theorem integrableOn_ptJost_sq_largeEpsW1 (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    IntegrableOn (fun t ↦ ptJostDecayExpr (euclidFreq zeta) t ^ 2 * largeEpsW1 t) (Ici X) := by
  set s := euclidFreq zeta; have hs := one_le_euclidFreq zeta
  refine intOn_Ici_of_contOn_le (((contDiff_ptJostDecayExpr s).continuous.pow 2).mul
      contDiff_largeEpsW1.continuous).continuousOn
    ((integrableOn_exp_neg_mul_Ici (by positivity : 0 < 2 * s + 1) X).1.const_mul 18)
    fun t ht ↦ ?_
  have hJ2 : ptJostDecayExpr s t ^ 2 ≤ exp (-2 * s * t) := by
    have hp := pow_le_pow_left₀ (ptJostDecayExpr_pos hs t).le
      (ptJostDecayExpr_bounds hs (hX.trans ht)).2 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-s * t) = -2 * s * t by ring] at hp
  rw [abs_mul, abs_of_pos (sq_pos_of_pos (ptJostDecayExpr_pos hs t))]
  exact (mul_le_mul hJ2 (abs_largeEpsW1_le_exp (hX.trans ht)) (abs_nonneg _)
    (Real.exp_pos _).le).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

/-- Exponential decay bound `|ptR1 zeta X| ≤ 144 / euclidFreq zeta * exp (-X)` for `X ≥ 0`. -/
theorem abs_ptR1_le {zeta X : ℝ} (hX : 0 ≤ X) :
    |ptR1 zeta X| ≤ 144 / euclidFreq zeta * exp (-X) := by
  set s := euclidFreq zeta; have hs := one_le_euclidFreq zeta
  have hJpos := ptJostDecayExpr_pos hs X
  rw [ptR1_apply, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hJpos)),
    show 1 / ptJostDecayExpr s X ^ 2 * |∫ t in Ici X, ptJostDecayExpr s t ^ 2 * largeEpsW1 t| =
      |∫ t in Ici X, (ptJostDecayExpr s t / ptJostDecayExpr s X) ^ 2 * largeEpsW1 t| by
      rw [← abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hJpos)), ← abs_mul, ← integral_const_mul]
      exact congrArg (|·|) (integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp; ring))]
  have hc : ContinuousOn (fun t ↦ (ptJostDecayExpr s t / ptJostDecayExpr s X) ^ 2 *
      largeEpsW1 t) (Ici X) := ((((contDiff_ptJostDecayExpr s).continuous.div_const _).pow 2).mul
    contDiff_largeEpsW1.continuous).continuousOn
  have hbd := (abs_integral_Ici_le_exp (c := 2 * s + 1) (C := 288 * exp (2 * s * X))
    (by positivity) hc fun t ht ↦ by
      rw [abs_mul, abs_sq]
      exact (mul_le_mul (ptJost_ratio_sq_le hs hX ht) (abs_largeEpsW1_le_exp (hX.trans ht))
        (abs_nonneg _) (by positivity)).trans_eq (by
          rw [mul_mul_mul_comm, ← Real.exp_add, show -2 * s * (t - X) + -t =
            2 * s * X + -(2 * s + 1) * t by ring, Real.exp_add]; ring)).2
  refine hbd.trans ?_
  rw [show 288 * exp (2 * s * X) * exp (-(2 * s + 1) * X) / (2 * s + 1) =
    288 / (2 * s + 1) * (exp (2 * s * X) * exp (-(2 * s + 1) * X)) by ring, ← Real.exp_add,
    show 2 * s * X + -(2 * s + 1) * X = -X by ring]
  exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by linarith)).mpr
    (by linarith)) (Real.exp_pos _).le

private lemma hasDerivAt_ptJost_sq_mul_ptR1 (zeta : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    HasDerivAt (fun x ↦ ptJostDecayExpr (euclidFreq zeta) x ^ 2 * ptR1 zeta x)
      (ptJostDecayExpr (euclidFreq zeta) X ^ 2 * largeEpsW1 X) X := by
  set s := euclidFreq zeta; have hs := one_le_euclidFreq zeta
  let f : ℝ → ℝ := fun t ↦ ptJostDecayExpr s t ^ 2 * largeEpsW1 t
  have hf_cont : Continuous f :=
    ((contDiff_ptJostDecayExpr s).continuous.pow 2).mul contDiff_largeEpsW1.continuous
  have hi1 : IntegrableOn f (Ici (-1)) := (Icc_union_Ici_eq_Ici (by norm_num : (-1 : ℝ) ≤ 0)) ▸
    hf_cont.continuousOn.integrableOn_Icc.union (integrableOn_ptJost_sq_largeEpsW1 zeta le_rfl)
  refine (((hf_cont.integral_hasStrictDerivAt (-1) X).hasDerivAt).sub_const
    (∫ t in Ici (-1 : ℝ), f t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < X)] with x (hx : -1 < x)
  have hsub : (∫ t in Ioc (-1 : ℝ) x, f t) + ∫ t in Ioi x, f t = ∫ t in Ioi (-1 : ℝ), f t := by
    rw [← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc (-1 : ℝ) x) (h2 : _ ∈ Ioi x) ↦
        not_lt_of_ge h1.2 h2) measurableSet_Ioi
      (hi1.mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self))
      (hi1.mono_set (Ioi_subset_Ici hx.le)), Ioc_union_Ioi_eq_Ioi hx.le]
  rw [intervalIntegral.integral_of_le hx.le, ptR1_apply, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi]
  have hne : ptJostDecayExpr s x ^ 2 ≠ 0 := (sq_pos_of_pos (ptJostDecayExpr_pos hs x)).ne'
  dsimp only [f, s] at hsub hne ⊢
  rw [neg_mul, mul_neg, ← mul_assoc, mul_one_div_cancel hne, one_mul]; linarith

/-- Continuity of `ptR1 zeta` on `[0, ∞)`. -/
theorem continuousOn_ptR1 (zeta : ℝ) : ContinuousOn (ptR1 zeta) (Ici 0) := by
  have hc : ContinuousOn (fun x ↦ ptJostDecayExpr (euclidFreq zeta) x ^ 2 * ptR1 zeta x)
      (Ici 0) := fun X hX ↦ (hasDerivAt_ptJost_sq_mul_ptR1 zeta hX).continuousAt.continuousWithinAt
  exact (hc.div ((contDiff_ptJostDecayExpr (euclidFreq zeta)).continuous.pow 2).continuousOn
    fun X _ ↦ pow_ne_zero 2 (ptJostDecayExpr_pos (one_le_euclidFreq zeta) X).ne').congr
    fun X _ ↦ by dsimp; rw [mul_div_cancel_left₀ _
      (pow_ne_zero 2 (ptJostDecayExpr_pos (one_le_euclidFreq zeta) X).ne')]

/-- Global continuity of `ptRiccatiR zeta`. -/
theorem continuous_ptRiccatiR (zeta : ℝ) : Continuous (ptRiccatiR zeta) := by
  rw [ptRiccatiR_def]
  exact ((c2_props ((contDiff_ptJostDecayExpr _).of_le (by simp))).2.2.1.div
    (contDiff_ptJostDecayExpr _).continuous
    fun X ↦ (ptJostDecayExpr_pos (one_le_euclidFreq zeta) X).ne').add continuous_const

/-- Integrability of `ptRiccatiR zeta * ptR1 zeta` on `(0, ∞)`. -/
theorem integrableOn_ptRiccatiR_mul_ptR1 (zeta : ℝ) :
    IntegrableOn (fun X ↦ ptRiccatiR zeta X * ptR1 zeta X) (Ioi 0) := by
  set s := euclidFreq zeta; have hs0 := euclidFreq_pos zeta
  refine (abs_integral_Ici_le_exp (f := fun X ↦ ptRiccatiR zeta X * ptR1 zeta X) (c := 2)
    (C := (8 / s) * (144 / s)) two_pos
    ((continuous_ptRiccatiR zeta).continuousOn.mul (continuousOn_ptR1 zeta)) fun X hX ↦ by
      rw [abs_mul, abs_of_pos (ptRiccatiR_pos zeta X)]
      exact (mul_le_mul (ptRiccatiR_le hX) (abs_ptR1_le hX) (abs_nonneg _)
        (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring)
    ).1.mono_set Ioi_subset_Ici_self

/-- Integrability of `largeEpsW1 X * sech^{2k}(X / 2)` on `(0, ∞)`. -/
theorem integrableOn_largeEpsW1_mul_sech_pow (k : ℕ) :
    IntegrableOn (fun X ↦ largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) ^ k) (Ioi 0) := by
  have hc : Continuous (fun X : ℝ ↦ 1 - Real.tanh (X / 2) ^ 2) := by
    rw [show (fun X : ℝ ↦ 1 - Real.tanh (X / 2) ^ 2) = fun X ↦ 2 / 3 * ptWell X by
      ext X; rw [ptWell_apply]; ring]
    exact continuous_const.mul contDiff_ptWell.continuous
  refine (intOn_Ici_of_contOn_le (contDiff_largeEpsW1.continuous.mul (hc.pow k)).continuousOn
    ((integrableOn_exp_neg_mul_Ici one_pos 0).1.const_mul 18) fun t ht ↦ ?_).mono_set
    Ioi_subset_Ici_self
  have hpow : (1 - Real.tanh (t / 2) ^ 2) ^ k ≤ 1 :=
    pow_le_one₀ (one_sub_tanh_sq_pos (t / 2)).le (by linarith [sq_nonneg (Real.tanh (t / 2))])
  change |largeEpsW1 t * (1 - Real.tanh (t / 2) ^ 2) ^ k| ≤ 18 * exp (-1 * t)
  rw [abs_mul, abs_pow, abs_of_pos (one_sub_tanh_sq_pos (t / 2)), neg_one_mul]
  exact (mul_le_mul (abs_largeEpsW1_le_exp ht) hpow
    (pow_nonneg (one_sub_tanh_sq_pos (t / 2)).le k) (by positivity)).trans_eq (mul_one _)

private lemma tendsto_tanh_half_atTop :
    Tendsto (fun X : ℝ ↦ Real.tanh (X / 2)) atTop (𝓝 1) :=
  tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const two_pos)

private lemma integral_Ioi_largeEpsW1_mul_sech_sq :
    ∫ X in Ioi (0 : ℝ), largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) = -2 / 5 := by
  have ht := tendsto_tanh_half_atTop
  have hlim : Tendsto (fun X ↦ -(3 / 2 : ℝ) * (-(7 / 5 : ℝ) * Real.tanh (X / 2) ^ 5 +
      8 / 3 * Real.tanh (X / 2) ^ 3 - Real.tanh (X / 2))) atTop (𝓝 (-2 / 5)) := by
    convert ((((ht.pow 5).const_mul (-(7 / 5 : ℝ))).add ((ht.pow 3).const_mul (8 / 3))).sub
      ht).const_mul (-(3 / 2 : ℝ)) using 2; norm_num
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦ by
      have h := hasDerivAt_tanh_half X
      refine ((((h.pow 5).const_mul (-(7 / 5 : ℝ))).add ((h.pow 3).const_mul (8 / 3))).sub
        h).const_mul (-(3 / 2 : ℝ)) |>.congr_deriv ?_; rw [largeEpsW1_apply]; ring)
    ((integrableOn_largeEpsW1_mul_sech_pow 1).congr_fun
      (fun _ _ ↦ by dsimp; rw [pow_one]) measurableSet_Ioi) hlim]; simp

private lemma integral_Ioi_largeEpsW1_mul_sech_four :
    ∫ X in Ioi (0 : ℝ), largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) ^ 2 = 0 := by
  have ht := tendsto_tanh_half_atTop
  have hlim : Tendsto (fun X ↦ (3 / 2 : ℝ) * Real.tanh (X / 2) *
      (1 - Real.tanh (X / 2) ^ 2) ^ 3) atTop (𝓝 0) := by
    convert (ht.const_mul (3 / 2 : ℝ)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.pow 2)).pow 3) using 2; norm_num
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun X _ ↦ by
      have h := hasDerivAt_tanh_half X
      refine ((h.const_mul (3 / 2 : ℝ)).mul (((h.pow 2).const_sub 1).pow 3)).congr_deriv ?_
      dsimp only [Pi.pow_apply]; rw [largeEpsW1_apply]; ring)
    (integrableOn_largeEpsW1_mul_sech_pow 2) hlim]; simp

/-- Exact Pöschl–Teller Green-function / Riccati integration-by-parts identity connecting
`ptRiccatiR`, `ptR1`, and `firstOrderDetIntegrand` for every `ζ ≠ 0`. -/
theorem pt_riccati_ibp_identity {zeta : ℝ} (hzeta : zeta ≠ 0) :
    -(ptRiccatiR zeta 0 / (euclidFreq zeta * (euclidFreq zeta - ptRiccatiR zeta 0))) *
        ptR1 zeta 0 -
      (2 / euclidFreq zeta) * ∫ X in Ioi (0 : ℝ), ptRiccatiR zeta X * ptR1 zeta X =
      firstOrderDetIntegrand zeta := by
  set s := euclidFreq zeta; have hs1 := one_lt_euclidFreq hzeta; have hs0 : 0 < s := by linarith
  set D := ptHalfLineDet zeta; have hD_pos : 0 < D := ptHalfLineDet_pos hzeta
  let f : ℝ → ℝ := fun X ↦ ptJostDecayExpr s (-X); let g : ℝ → ℝ := fun X ↦ ptJostDecayExpr s X
  let H : ℝ → ℝ := fun X ↦ (f X * g X - D) / (2 * D * g X ^ 2)
  let Q : ℝ → ℝ := fun X ↦ g X ^ 2 * ptR1 zeta X
  obtain ⟨_, _, _, hdJ⟩ := c2_props ((contDiff_ptJostDecayExpr s).of_le (by simp))
  have hwronsk : ∀ X,
      -deriv (ptJostDecayExpr s) (-X) * g X - f X * deriv (ptJostDecayExpr s) X = 2 * s * D :=
    fun X ↦ by
      dsimp only [f, g, D]; rw [ptHalfLineDet_apply, ptJostDecayExpr_apply, ptJostDecayExpr_apply,
        (hasDerivAt_ptJostDecayExpr_local s (-X)).deriv,
        (hasDerivAt_ptJostDecayExpr_local s X).deriv, neg_div, Real.tanh_neg,
        show -s * -X = s * X by ring, show -s * X = -(s * X) by ring, Real.exp_neg]
      dsimp only [s]; field_simp [Real.exp_ne_zero (euclidFreq zeta * X),
        (by positivity : (2 * euclidFreq zeta + 1) * (2 * euclidFreq zeta + 2) ≠ 0),
        (by positivity : (euclidFreq zeta + 1) * (2 * euclidFreq zeta + 1) ≠ 0)]; ring
  have hH_d : ∀ X, HasDerivAt H (ptRiccatiR zeta X / g X ^ 2) X := fun X ↦ by
    have hg_ne : g X ≠ 0 := (ptJostDecayExpr_pos hs1.le X).ne'
    have hden_ne : 2 * D * g X ^ 2 ≠ 0 := by positivity
    have hf_d : HasDerivAt f (-deriv (ptJostDecayExpr s) (-X)) X :=
      ((hdJ (-X)).1.comp X (hasDerivAt_neg X)).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun x ↦ 2 * D * g x ^ 2)
        (4 * D * g X * deriv (ptJostDecayExpr s) X) X := by
      convert ((hdJ X).1.pow 2).const_mul (2 * D) using 1; ring
    refine (((hf_d.mul (hdJ X).1).sub_const D).div hden_d hden_ne).congr_deriv ?_
    have hw := hwronsk X; rw [ptRiccatiR_apply]
    change ((-deriv (ptJostDecayExpr s) (-X) * g X + f X * deriv (ptJostDecayExpr s) X) *
        (2 * D * g X ^ 2) - (f X * g X - D) * (4 * D * g X * deriv (ptJostDecayExpr s) X)) /
        (2 * D * g X ^ 2) ^ 2 = (deriv (ptJostDecayExpr s) X / g X + s) / g X ^ 2
    dsimp only [s] at *; field_simp [hg_ne, hden_ne]; linear_combination 2 * g X * hw
  have hker_eq : ∀ X, (f X * g X - D) / (2 * D) =
      (12 * (s ^ 2 - 1) * (1 - Real.tanh (X / 2) ^ 2) + 9 * (1 - Real.tanh (X / 2) ^ 2) ^ 2) /
        (8 * (4 * s ^ 2 - 1) * (s ^ 2 - 1)) := fun X ↦ by
    dsimp only [f, g, D]; rw [ptHalfLineDet_apply, ptJostDecayExpr_apply, ptJostDecayExpr_apply,
      neg_div, Real.tanh_neg, show -s * -X = s * X by ring, show -s * X = -(s * X) by ring,
      Real.exp_neg, show 2 * s + 2 = 2 * (s + 1) by ring,
      show 4 * s ^ 2 - 1 = (2 * s - 1) * (2 * s + 1) by ring,
      show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    dsimp only [s]; field_simp [Real.exp_ne_zero (euclidFreq zeta * X),
      (by linarith : 2 * euclidFreq zeta - 1 ≠ 0), (by linarith : euclidFreq zeta - 1 ≠ 0),
      (by positivity : euclidFreq zeta + 1 ≠ 0), (by positivity : 2 * euclidFreq zeta + 1 ≠ 0)]
    ring
  have heq_HQ : ∀ X, H X * Q X = (f X * g X - D) / (2 * D) * ptR1 zeta X := fun X ↦ by
    have hg_ne : g X ≠ 0 := (ptJostDecayExpr_pos hs1.le X).ne'
    dsimp only [H, Q, g, s] at hg_ne ⊢; field_simp [hg_ne, hD_pos.ne']
  set c1 := 12 * (s ^ 2 - 1) / (8 * (4 * s ^ 2 - 1) * (s ^ 2 - 1))
  set c2 := 9 / (8 * (4 * s ^ 2 - 1) * (s ^ 2 - 1))
  have hprod_d : ∀ X ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ H x * Q x)
      (ptRiccatiR zeta X * ptR1 zeta X + (c1 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2)) +
        c2 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) ^ 2))) X := fun X hX ↦
    ((hH_d X).mul (hasDerivAt_ptJost_sq_mul_ptR1 zeta hX)).congr_deriv (by
      have hg_ne : g X ≠ 0 := (ptJostDecayExpr_pos hs1.le X).ne'
      have hsp : (f X * g X - D) / (2 * D) * largeEpsW1 X =
          c1 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2)) +
            c2 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) ^ 2) := by
        rw [hker_eq X]; dsimp [c1, c2]; ring
      dsimp only [H, Q, g, s] at hg_ne hsp ⊢; rw [← hsp]; field_simp [hg_ne, hD_pos.ne'])
  have hlim : Tendsto (fun X ↦ H X * Q X) atTop (𝓝 0) := by
    have hu : Tendsto (fun X : ℝ ↦ 1 - Real.tanh (X / 2) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_tanh_half_atTop.pow 2)
    have h0 := ((hu.const_mul (12 * (s ^ 2 - 1))).add ((hu.pow 2).const_mul 9)).div_const
      (8 * (4 * s ^ 2 - 1) * (s ^ 2 - 1))
    simp only [mul_zero, zero_add, zero_pow two_ne_zero, zero_div] at h0
    simpa [heq_HQ] using (h0.congr fun X ↦ (hker_eq X).symm).mul
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun X hX ↦ by simpa using abs_ptR1_le hX)
        (by simpa [neg_one_mul] using
          (tendsto_exp_neg_mul one_pos).const_mul (144 / euclidFreq zeta))))
  have hi_u1 : IntegrableOn (fun X ↦ largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2)) (Ioi 0) :=
    (integrableOn_largeEpsW1_mul_sech_pow 1).congr_fun
      (fun _ _ ↦ by dsimp; rw [pow_one]) measurableSet_Ioi
  have hi_c1 : IntegrableOn (fun X ↦ c1 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2))) (Ioi 0) :=
    hi_u1.const_mul c1
  have hi_c2 :
      IntegrableOn (fun X ↦ c2 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) ^ 2)) (Ioi 0) :=
    (integrableOn_largeEpsW1_mul_sech_pow 2).const_mul c2
  have hi_sum : IntegrableOn (fun X ↦ c1 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2)) +
      c2 * (largeEpsW1 X * (1 - Real.tanh (X / 2) ^ 2) ^ 2)) (Ioi 0) := hi_c1.add hi_c2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hprod_d
    ((integrableOn_ptRiccatiR_mul_ptR1 zeta).add hi_sum) hlim
  rw [integral_add (integrableOn_ptRiccatiR_mul_ptR1 zeta) hi_sum, integral_add hi_c1 hi_c2,
    integral_const_mul, integral_const_mul, integral_Ioi_largeEpsW1_mul_sech_sq,
    integral_Ioi_largeEpsW1_mul_sech_four] at hftc
  have h4s : 4 * s ^ 2 - 1 ≠ 0 := by nlinarith
  have hs_sub : s - ptRiccatiR zeta 0 ≠ 0 := by
    have := ptRiccatiR_zero_div_lt_one hzeta; rw [div_lt_one hs0] at this; linarith
  have hH0Q0 : H 0 * Q 0 = ptRiccatiR zeta 0 / (2 * (s - ptRiccatiR zeta 0)) * ptR1 zeta 0 := by
    have hr0 : ptRiccatiR zeta 0 = 3 * s / (4 * s ^ 2 - 1) := by
      rw [ptRiccatiR_eq]; dsimp only [s]; simp [Real.tanh_zero]
    have hD_eq : D = g 0 ^ 2 * (1 - ptRiccatiR zeta 0 / s) := by
      rw [show g 0 = (2 * s - 1) / (2 * s + 2) from ptJostDecay_zero hs0, hr0]; dsimp only [D]
      rw [ptHalfLineDet_apply, show (3 * s / (4 * s ^ 2 - 1)) / s = 3 / (4 * s ^ 2 - 1) by
          rw [div_div, mul_div_mul_right _ _ hs0.ne'], one_sub_div h4s, div_pow, div_mul_div_comm,
        div_eq_div_iff (by positivity) (mul_ne_zero (pow_ne_zero 2 (by positivity)) h4s)]; ring
    have hg0 : g 0 ≠ 0 := (ptJostDecayExpr_pos hs1.le 0).ne'
    rw [heq_HQ 0, show f 0 = g 0 by dsimp [f, g]; simp, hD_eq, ← sq]
    field_simp [hg0, hs0.ne', hs_sub]; ring
  have hc1_eq : c1 * (-2 / 5) = -(3 / (5 * (4 * s ^ 2 - 1))) := by
    dsimp [c1]; field_simp [(by nlinarith : s ^ 2 - 1 ≠ 0), h4s]; ring
  rw [hH0Q0, hc1_eq, mul_zero, add_zero] at hftc
  rw [show ∫ X in Ioi (0 : ℝ), ptRiccatiR zeta X * ptR1 zeta X = 3 / (5 * (4 * s ^ 2 - 1)) -
      ptRiccatiR zeta 0 / (2 * (s - ptRiccatiR zeta 0)) * ptR1 zeta 0 by linarith,
    firstOrderDetIntegrand_apply]
  dsimp only [s] at hs0 h4s hs_sub ⊢; field_simp [hs0.ne', h4s, hs_sub]; ring

/-- Half-line Born integral `∫_{Ioi 0} ptWell = 3`. -/
theorem integral_Ioi_ptWell : ∫ X in Ioi (0 : ℝ), ptWell X = 3 := by
  simpa [Real.tanh_zero] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun X _ ↦ ((hasDerivAt_tanh_half X).const_mul 3).congr_deriv (by rw [ptWell_apply]; ring))
    (integrableOn_ptWell_Ici.mono_set Ioi_subset_Ici_self)
    (by simpa using tendsto_tanh_half_atTop.const_mul 3)

/-- Exact value `ptBornIntegral = 6`. -/
theorem ptBornIntegral_eq : ptBornIntegral = 6 := by
  have hIoi := integrableOn_ptWell_Ici.mono_set Ioi_subset_Ici_self
  have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi
  simp only [neg_preimage, neg_Ioi, neg_zero] at hneg
  have hint : Integrable ptWell := integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸
    ((hneg.congr_fun (fun x _ ↦ ptWell_neg x) measurableSet_Iio).congr_set_ae
      Iio_ae_eq_Iic.symm).union hIoi)
  rw [← integral_ptWell, integral_of_hasDerivAt_of_tendsto
    (fun X ↦ ((hasDerivAt_tanh_half X).const_mul 3).congr_deriv (by rw [ptWell_apply]; ring)) hint
    (by simpa [Real.tanh_neg, neg_div] using ((tendsto_tanh_atTop.comp
      (tendsto_neg_atBot_atTop.atTop_div_const two_pos)).neg.const_mul 3))
    (by simpa using tendsto_tanh_half_atTop.const_mul 3)]; norm_num

private lemma ptRiccati_G_props (zeta : ℝ) :
    let s := euclidFreq zeta;
    let G : ℝ → ℝ := fun X ↦ 2 * s * log (ptJostDecayExpr s X * exp (s * X)) - ptRiccatiR zeta X;
    (∀ X ∈ Ici (0 : ℝ), HasDerivAt G (ptRiccatiR zeta X ^ 2 + ptWell X) X) ∧
      Tendsto G atTop (𝓝 0) := by
  set s := euclidFreq zeta; have hs1 := one_le_euclidFreq zeta
  refine ⟨fun X _ ↦ ?_, by
    have hq : Tendsto (fun X ↦ ptJostDecayExpr s X * exp (s * X)) atTop (𝓝 1) :=
      (tendsto_exp_mul_ptJostDecayExpr (euclidFreq_pos zeta)).congr fun X ↦ by dsimp [s]; ring
    simpa using ((((Real.continuousAt_log one_ne_zero).tendsto.comp hq).const_mul
      (2 * s)).sub (tendsto_ptRiccatiR_atTop zeta))⟩
  have hJ_pos := ptJostDecayExpr_pos hs1 X
  have hje : ptJostDecayExpr s X * exp (s * X) ≠ 0 := (mul_pos hJ_pos (Real.exp_pos _)).ne'
  have hprod_d : HasDerivAt (fun x ↦ ptJostDecayExpr s x * exp (s * x))
      ((ptJostDecayExpr s X * exp (s * X)) * ptRiccatiR zeta X) X := by
    refine (((contDiff_ptJostDecayExpr s).differentiable (by simp) X).hasDerivAt.mul
      (by simpa [mul_comm] using ((hasDerivAt_id' X).const_mul s).exp)).congr_deriv ?_
    rw [ptRiccatiR_apply]; dsimp only [s]; field_simp [hJ_pos.ne']
  refine (((hprod_d.log hje).const_mul (2 * s)).sub (hasDerivAt_ptRiccatiR zeta X)).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hje]; dsimp only [s]; ring

/-- Integrability of `ptRiccatiR zeta X ^ 2` on `(0, ∞)`. -/
theorem integrableOn_ptRiccatiR_sq (zeta : ℝ) :
    IntegrableOn (fun X ↦ ptRiccatiR zeta X ^ 2) (Ioi (0 : ℝ)) := by
  obtain ⟨hG_deriv, hG_lim⟩ := ptRiccati_G_props zeta
  exact ((integrableOn_Ioi_deriv_of_nonneg' hG_deriv (fun X _ ↦ add_nonneg (sq_nonneg _)
    (ptWell_pos X).le) hG_lim).sub (integrableOn_ptWell_Ici.mono_set Ioi_subset_Ici_self)
    ).congr_fun (fun X _ ↦ by dsimp; ring) measurableSet_Ioi

/-- Exact Riccati representation of the Born-subtracted Pöschl–Teller integrand:
`ptDetIntegrand ζ = (log(1 - r_PT(0)/s) + r_PT(0)/s) - (1/s) ∫_0^∞ r_PT(X)² dX`. -/
theorem ptDetIntegrand_eq_riccati {zeta : ℝ} (hzeta : zeta ≠ 0) :
    ptDetIntegrand zeta =
      (log (1 - ptRiccatiR zeta 0 / euclidFreq zeta) + ptRiccatiR zeta 0 / euclidFreq zeta) -
        (1 / euclidFreq zeta) * ∫ X in Ioi (0 : ℝ), ptRiccatiR zeta X ^ 2 := by
  set s := euclidFreq zeta; have hs0 := euclidFreq_pos zeta
  obtain ⟨hG_deriv, hG_lim⟩ := ptRiccati_G_props zeta
  have hi_r := integrableOn_ptRiccatiR_sq zeta
  have hi_u : IntegrableOn ptWell (Ioi 0) := integrableOn_ptWell_Ici.mono_set Ioi_subset_Ici_self
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv (hi_r.add hi_u) hG_lim
  rw [integral_add hi_r hi_u, integral_Ioi_ptWell] at hftc
  simp only [mul_zero, Real.exp_zero, mul_one] at hftc
  have h2log : 2 * log (ptJostDecayExpr s 0) =
      ptRiccatiR zeta 0 / s - (1 / s) * (∫ X in Ioi (0 : ℝ), ptRiccatiR zeta X ^ 2) - 3 / s := by
    rw [show 2 * log (ptJostDecayExpr s 0) = (2 * s * log (ptJostDecayExpr s 0)) / s by
      dsimp only [s]; field_simp [hs0.ne'], show 2 * s * log (ptJostDecayExpr s 0) =
      ptRiccatiR zeta 0 - ((∫ X in Ioi (0 : ℝ), ptRiccatiR zeta X ^ 2) + 3) by linarith]; ring
  have hJ0_pos := ptJostDecayExpr_pos (one_le_euclidFreq zeta) 0
  have h1m_pos : 0 < 1 - ptRiccatiR zeta 0 / s := by linarith [ptRiccatiR_zero_div_lt_one hzeta]
  have hD_eq : ptHalfLineDet zeta = ptJostDecayExpr s 0 ^ 2 * (1 - ptRiccatiR zeta 0 / s) := by
    rw [ptHalfLineDet_eq_jost zeta, ptRiccatiR_apply]; dsimp only [s] at *
    field_simp [hs0.ne', hJ0_pos.ne']; ring
  rw [ptDetIntegrand_apply, hD_eq, Real.log_mul (pow_ne_zero 2 hJ0_pos.ne') h1m_pos.ne',
    Real.log_pow, Nat.cast_ofNat, h2log, ptBornIntegral_eq]; dsimp only [s]; ring

end Papers.arxiv_2609_27178
