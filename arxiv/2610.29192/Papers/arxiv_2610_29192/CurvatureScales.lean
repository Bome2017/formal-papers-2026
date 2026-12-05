module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness",
   arXiv:2610.29192 (arXiv:2610.29192v1), https://arxiv.org/abs/2610.29192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2610_29192.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Properties and Admissibility of Curvature Scales (`arXiv:2610.29192v1`)

Differential Grönwall inequality for absolutely continuous functions (Lemma B.1), gradient
self-bounding and zero-scale dichotomy for the loss-dependent curvature scale `M_H` (Lemmas B.7
and B.8), and admissibility of the constant, gradient-dependent, and loss-dependent curvature
scales (Proposition 2.4(i)–(iii)) from Dimitris Oikonomou and Nicolas Loizou, *Curvature-Scaled
Sharpness-Aware Minimization: Convergence Beyond Smoothness* (`arXiv:2610.29192v1`,
`main.tex`). All declarations are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Differential Grönwall inequality: `lem_gronwall`.
- Loss-scale self-bounding & zero-scale dichotomy: `norm_gradient_sq_le_of_isH0H1Objective`,
  `sqrt_mul_norm_gradient_le_lossCurvatureScale`, `lem_selfbound`, `lem_zeroscale`.
- Admissibility of concrete curvature scales: `prop_admissible_smooth`,
  `prop_admissible_gradScale`, `prop_admissible_lossScale`,
  `lossCurvatureScale_pos_of_nonconstant`,
  `isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant`.

## Source correspondence

-  (`main.tex` L583–594): `lem_gronwall`.
- ,  (`main.tex` L796–855):
  `norm_gradient_sq_le_of_isH0H1Objective`, `sqrt_mul_norm_gradient_le_lossCurvatureScale`,
  `lem_selfbound`.
-  (`main.tex` L857–878): `lem_zeroscale`.
-  items (i)–(iii) (`main.tex` L237–250, L1051–1081):
  `prop_admissible_smooth`, `prop_admissible_gradScale`, `prop_admissible_lossScale`,
  `lossCurvatureScale_pos_of_nonconstant`,
  `isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_29192

/-! ### Differential Grönwall inequality on `[0, 1]` -/

section Gronwall

/-- Differential Grönwall inequality: if `g : ℝ → ℝ` is absolutely continuous on `[0, 1]` and
satisfies `deriv g s ≤ c * g s` for almost every `s ∈ [0, 1]`, then `g s ≤ g 0 * exp (c * s)`
for every `s ∈ [0, 1]`. -/
theorem lem_gronwall {c : ℝ} {g : ℝ → ℝ}
    (hg_ac : AbsolutelyContinuousOnInterval g 0 1)
    (hg_deriv : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Icc 0 1 → deriv g s ≤ c * g s)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    g s ≤ g 0 * Real.exp (c * s) := by
  let e : ℝ → ℝ := fun u ↦ Real.exp (-c * u)
  let h : ℝ → ℝ := e * g
  have he_ac : AbsolutelyContinuousOnInterval e 0 1 :=
    (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hh_sub : AbsolutelyContinuousOnInterval h 0 s :=
    (he_ac.mul hg_ac).mono (by
      rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2)
  have hftc : ∫ u in (0 : ℝ)..s, deriv h u = h s - h 0 :=
    hh_sub.integral_deriv_eq_sub_of_finiteDimensional
  have hae_nonpos : ∀ᵐ u ∂volume, u ∈ Ioc 0 s → deriv h u ≤ 0 := by
    filter_upwards [hg_ac.ae_differentiableAt, hg_deriv] with u hdiff hle hu
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hs.2⟩
    have hu_uIcc : u ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
    have hde : HasDerivAt e (-c * e u) u := by
      simpa [e, mul_comm] using ((hasDerivAt_id u).const_mul (-c)).exp
    have hdh := hde.mul (hdiff hu_uIcc).hasDerivAt
    rw [hdh.deriv, show (-c * e u) * g u + e u * deriv g u =
      e u * (deriv g u - c * g u) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hle hu01))
  have hint_nonpos : ∫ u in (0 : ℝ)..s, deriv h u ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs.1]
    exact setIntegral_nonpos_ae measurableSet_Ioc hae_nonpos
  have hexp_le : Real.exp (-c * s) * g s ≤ g 0 := by
    have hle_zero : h s ≤ h 0 := by linarith [hftc, hint_nonpos]
    simpa [h, e] using hle_zero
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (c * s)).le
  have hcancel : Real.exp (-c * s) * g s * Real.exp (c * s) = g s := by
    calc Real.exp (-c * s) * g s * Real.exp (c * s)
        = (Real.exp (-c * s) * Real.exp (c * s)) * g s := by ring
      _ = Real.exp (-c * s + c * s) * g s := by rw [← Real.exp_add]
      _ = g s := by simp
  linarith

end Gronwall

/-! ### Directional calculus helpers on Hilbert spaces -/

section CalculusHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_line {f : H → ℝ} (hf : ContDiff ℝ 2 f) (x v : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪gradient f (x + t • v), v⟫_ℝ t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hdf : DifferentiableAt ℝ f (x + t • v) := (hf.differentiable (by norm_num)) (x + t • v)
  have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [Function.comp_def, ← inner_gradient_left] at hcomp

private lemma hasDerivAt_gradient_line {f : H → ℝ} (hf : ContDiff ℝ 2 f) (x v : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gradient f (x + s • v)) (fderiv ℝ (gradient f) (x + t • v) v) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hdg : DifferentiableAt ℝ (gradient f) (x + t • v) :=
    ((hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero) (x + t • v)
  exact hdg.hasFDerivAt.comp_hasDerivAt t hγ

private lemma hasDerivAt_inner_gradient_line {f : H → ℝ} (hf : ContDiff ℝ 2 f) (x v w : H)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪gradient f (x + s • v), w⟫_ℝ)
      ⟪fderiv ℝ (gradient f) (x + t • v) v, w⟫_ℝ t := by
  let L : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H w
  have hL : ∀ z : H, L z = ⟪z, w⟫_ℝ := fun z ↦ real_inner_comm z w
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gradient_line hf x v t)
  simpa only [Function.comp_def, hL] using hcomp

private lemma hasDerivAt_sub_line {f : H → ℝ} (hf : ContDiff ℝ 2 f) (x u : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x - s • u)) (-⟪gradient f (x - t • u), u⟫_ℝ) t := by
  have heq : (fun s : ℝ ↦ f (x - s • u)) = fun s : ℝ ↦ f (x + s • (-u)) := by
    ext s; simp [sub_eq_add_neg]
  have h := hasDerivAt_line hf x (-u) t
  rwa [← heq, show x + t • (-u) = x - t • u by simp [sub_eq_add_neg], inner_neg_right] at h

private lemma hasDerivAt_neg_inner_gradient_sub_line {f : H → ℝ} (hf : ContDiff ℝ 2 f) (x u : H)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -⟪gradient f (x - s • u), u⟫_ℝ)
      ⟪fderiv ℝ (gradient f) (x - t • u) u, u⟫_ℝ t := by
  have heq : (fun s : ℝ ↦ -⟪gradient f (x - s • u), u⟫_ℝ) =
      fun s : ℝ ↦ ⟪gradient f (x + s • (-u)), -u⟫_ℝ := by
    ext s; simp [sub_eq_add_neg]
  have h := hasDerivAt_inner_gradient_line hf x (-u) (-u) t
  rwa [← heq, show x + t • (-u) = x - t • u by simp [sub_eq_add_neg], map_neg, inner_neg_neg] at h

end CalculusHelpers

/-! ### Self-bounding and zero-scale dichotomy for `lossCurvatureScale` -/

section LossScaleProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_gradient_sq_le_of_H1_eq_zero {H₀ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ 0 f) {x : H} (hg : gradient f x ≠ 0) :
    ‖gradient f x‖ ^ 2 ≤ 2 * H₀ * (f x - infVal f) := by
  set G := ‖gradient f x‖
  have hG : 0 < G := norm_pos_iff.mpr hg
  set u : H := G⁻¹ • gradient f x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG), inv_mul_cancel₀ hG.ne']
  have hu_inner : ⟪gradient f x, u⟫_ℝ = G := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    change G⁻¹ * G ^ 2 = G; field_simp [hG.ne']
  let φ : ℝ → ℝ := fun s ↦ f (x - s • u)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-⟪gradient f (x - s • u), u⟫_ℝ) s :=
    hasDerivAt_sub_line hf.contDiff x u
  have hderiv_φ : deriv φ = fun s ↦ -⟪gradient f (x - s • u), u⟫_ℝ :=
    funext fun s ↦ (hφ_deriv s).deriv
  have hφ_deriv2 : ∀ s : ℝ,
      HasDerivAt (deriv φ) ⟪fderiv ℝ (gradient f) (x - s • u) u, u⟫_ℝ s :=
    hderiv_φ ▸ hasDerivAt_neg_inner_gradient_sub_line hf.contDiff x u
  have hφ''_le : ∀ s : ℝ, deriv (deriv φ) s ≤ H₀ := fun s ↦ by
    rw [(hφ_deriv2 s).deriv]
    calc ⟪fderiv ℝ (gradient f) (x - s • u) u, u⟫_ℝ
        ≤ ‖fderiv ℝ (gradient f) (x - s • u) u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient f) (x - s • u)‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg u)
      _ = ‖fderiv ℝ (gradient f) (x - s • u)‖ := by rw [hu_norm]; ring
      _ ≤ lossCurvatureScale H₀ 0 f (x - s • u) := hf.norm_fderiv_gradient_le _
      _ = H₀ := by simp [lossCurvatureScale_apply]
  let Q' : ℝ → ℝ := fun s ↦ deriv φ s + G - H₀ * s
  have hQ'_deriv : ∀ s : ℝ, HasDerivAt Q' (deriv (deriv φ) s - H₀) s := fun s ↦ by
    have hd1 := ((hφ_deriv2 s).deriv ▸ hφ_deriv2 s).add_const G
    have hd2 : HasDerivAt (fun t ↦ H₀ * t) H₀ s := by simpa using (hasDerivAt_id s).const_mul H₀
    exact hd1.sub hd2
  have hQ'_anti : AntitoneOn Q' (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hQ'_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hQ'_deriv s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
        rw [(hQ'_deriv s).deriv]; linarith [hφ''_le s]
  have hQ'_nonpos : ∀ s : ℝ, 0 ≤ s → Q' s ≤ 0 := fun s hs ↦ by
    have h0 : Q' 0 = 0 := by
      simp only [Q', hderiv_φ, zero_smul, sub_zero, mul_zero, hu_inner]; ring
    exact h0 ▸ hQ'_anti (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
  let Q : ℝ → ℝ := fun s ↦ φ s - (f x - G * s + H₀ / 2 * s ^ 2)
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q (Q' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun t ↦ f x - G * t) (-G) s := by
      simpa using ((hasDerivAt_id s).const_mul G).const_sub (f x)
    have hsq : HasDerivAt (fun t : ℝ ↦ H₀ / 2 * t ^ 2) (H₀ * s) s := by
      have hp : HasDerivAt (fun t : ℝ ↦ t * t) (1 * s + s * 1) s :=
        (hasDerivAt_id s).mul (hasDerivAt_id s)
      have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa only [sq] using hp.congr_deriv (by ring)
      exact (hp2.const_mul (H₀ / 2)).congr_deriv (by ring)
    exact (((hφ_deriv s).deriv ▸ hφ_deriv s).sub (hlin.add hsq)).congr_deriv (by simp [Q']; ring)
  have hQ_anti : AntitoneOn Q (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hQ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hQ_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hQ_deriv s).deriv]; exact hQ'_nonpos s (interior_subset hs)
  have hφ_upper : ∀ t : ℝ, 0 ≤ t → infVal f ≤ f x - G * t + H₀ / 2 * t ^ 2 := fun t ht ↦ by
    have hQt : Q t ≤ Q 0 := hQ_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    dsimp only [Q, φ] at hQt
    have hle : φ t ≤ f x - G * t + H₀ / 2 * t ^ 2 := by
      simp only [zero_smul, sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at hQt
      dsimp only [φ]; linarith
    exact (infVal_le hf.bddBelow (x - t • u)).trans hle
  rcases eq_or_lt_of_le hf.H₀_nonneg with rfl | hH₀_pos
  · have ht_pos : 0 < (f x - infVal f + 1) / G :=
      div_pos (by linarith [sub_infVal_nonneg hf.bddBelow x]) hG
    have h := hφ_upper ((f x - infVal f + 1) / G) ht_pos.le
    rw [zero_div, zero_mul, add_zero, mul_div_cancel₀ _ hG.ne'] at h; linarith
  · have ht_pos : 0 < G / H₀ := div_pos hG hH₀_pos
    have h := hφ_upper (G / H₀) ht_pos.le
    have hsimp : f x - G * (G / H₀) + H₀ / 2 * (G / H₀) ^ 2 = f x - G ^ 2 / (2 * H₀) := by
      field_simp [hH₀_pos.ne']; ring
    rw [hsimp] at h
    have hdiv : G ^ 2 / (2 * H₀) ≤ f x - infVal f := by linarith
    exact ((div_le_iff₀ (by positivity : 0 < 2 * H₀)).mp hdiv).trans_eq (by ring)

private lemma wronskian_comparison {H₀ H₁ : ℝ} {f : H → ℝ} (hf : IsH0H1Objective H₀ H₁ f)
    (hH₁ : 0 < H₁) {x u : H} (hu_norm : ‖u‖ = 1) (hu_inner : ⟪gradient f x, u⟫_ℝ = ‖gradient f x‖)
    {t : ℝ} (ht : 0 ≤ t) :
    f (x - t • u) - infVal f + H₀ / H₁ ≤
      (f x - infVal f + H₀ / H₁) * Real.cosh (Real.sqrt H₁ * t) -
        (‖gradient f x‖ / Real.sqrt H₁) * Real.sinh (Real.sqrt H₁ * t) := by
  set ω := Real.sqrt H₁
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hH₁
  have hω_sq : ω ^ 2 = H₁ := Real.sq_sqrt hH₁.le
  set G := ‖gradient f x‖
  let ψ : ℝ → ℝ := fun s ↦ f (x - s • u) - infVal f + H₀ / H₁
  have hψ0 : ψ 0 = f x - infVal f + H₀ / H₁ := by simp [ψ]
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (-⟪gradient f (x - s • u), u⟫_ℝ) s := fun s ↦
    ((hasDerivAt_sub_line hf.contDiff x u s).sub_const (infVal f)).add_const (H₀ / H₁)
  have hderiv_ψ : deriv ψ = fun s ↦ -⟪gradient f (x - s • u), u⟫_ℝ :=
    funext fun s ↦ (hψ_deriv s).deriv
  have hψ_deriv2 : ∀ s : ℝ,
      HasDerivAt (deriv ψ) ⟪fderiv ℝ (gradient f) (x - s • u) u, u⟫_ℝ s :=
    hderiv_ψ ▸ hasDerivAt_neg_inner_gradient_sub_line hf.contDiff x u
  have hψ''_le : ∀ s : ℝ, deriv (deriv ψ) s ≤ H₁ * ψ s := fun s ↦ by
    rw [(hψ_deriv2 s).deriv]
    calc ⟪fderiv ℝ (gradient f) (x - s • u) u, u⟫_ℝ
        ≤ ‖fderiv ℝ (gradient f) (x - s • u) u‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ (gradient f) (x - s • u)‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ u) (norm_nonneg u)
      _ = ‖fderiv ℝ (gradient f) (x - s • u)‖ := by rw [hu_norm]; ring
      _ ≤ lossCurvatureScale H₀ H₁ f (x - s • u) := hf.norm_fderiv_gradient_le _
      _ = H₁ * ψ s := by rw [lossCurvatureScale_apply]; dsimp [ψ]; field_simp [hH₁.ne']; ring
  let q : ℝ → ℝ := fun s ↦ ψ 0 * Real.cosh (ω * s) - (G / ω) * Real.sinh (ω * s)
  let q' : ℝ → ℝ := fun s ↦ ψ 0 * ω * Real.sinh (ω * s) - G * Real.cosh (ω * s)
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (q' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ ω * r) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hc := (Real.hasDerivAt_cosh (ω * s)).comp s hlin
    rw [Function.comp_def] at hc
    have hs_d := (Real.hasDerivAt_sinh (ω * s)).comp s hlin
    rw [Function.comp_def] at hs_d
    refine ((hc.const_mul (ψ 0)).sub (hs_d.const_mul (G / ω))).congr_deriv ?_
    dsimp [q']; field_simp [hω_pos.ne']
  have hq'_deriv : ∀ s : ℝ, HasDerivAt q' (H₁ * q s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ ω * r) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hs_d := (Real.hasDerivAt_sinh (ω * s)).comp s hlin
    rw [Function.comp_def] at hs_d
    have hc := (Real.hasDerivAt_cosh (ω * s)).comp s hlin
    rw [Function.comp_def] at hc
    refine ((hs_d.const_mul (ψ 0 * ω)).sub (hc.const_mul G)).congr_deriv ?_
    dsimp [q]; rw [← hω_sq]; field_simp [hω_pos.ne']
  let F : ℝ → ℝ := fun s ↦
    (Real.sinh (ω * (t - s)) / ω) * (deriv ψ s - q' s) +
      Real.cosh (ω * (t - s)) * (ψ s - q s)
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F ((Real.sinh (ω * (t - s)) / ω) * (deriv (deriv ψ) s - H₁ * ψ s)) s :=
    fun s ↦ by
    have harg : HasDerivAt (fun r ↦ ω * (t - r)) (-ω) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul ω
    have hsinh0 := (Real.hasDerivAt_sinh (ω * (t - s))).comp s harg
    rw [Function.comp_def] at hsinh0
    have hsinh : HasDerivAt (fun r ↦ Real.sinh (ω * (t - r)) / ω)
        (-Real.cosh (ω * (t - s))) s :=
      (hsinh0.div_const ω).congr_deriv (by field_simp [hω_pos.ne'])
    have hcosh := (Real.hasDerivAt_cosh (ω * (t - s))).comp s harg
    rw [Function.comp_def] at hcosh
    have hd1 : HasDerivAt (fun r ↦ deriv ψ r - q' r)
        (deriv (deriv ψ) s - H₁ * q s) s :=
      ((hψ_deriv2 s).deriv ▸ hψ_deriv2 s).sub (hq'_deriv s)
    have hd0 : HasDerivAt (fun r ↦ ψ r - q r) (deriv ψ s - q' s) s :=
      ((hψ_deriv s).deriv ▸ hψ_deriv s).sub (hq_deriv s)
    refine ((hsinh.mul hd1).add (hcosh.mul hd0)).congr_deriv ?_
    rw [← hω_sq]; field_simp [hω_pos.ne']; ring
  have hF_anti : AntitoneOn F (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hF_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hF_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        have hs_icc : s ∈ Icc 0 t := interior_subset hs
        rw [(hF_deriv s).deriv]
        have hsinh_nonneg : 0 ≤ Real.sinh (ω * (t - s)) / ω :=
          div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hω_pos.le (sub_nonneg.mpr hs_icc.2)))
            hω_pos.le
        exact mul_nonpos_of_nonneg_of_nonpos hsinh_nonneg (sub_nonpos.mpr (hψ''_le s))
  have hFt_le : F t ≤ F 0 := hF_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hF0 : F 0 = 0 := by
    have hψ'0 : deriv ψ 0 = -G := by simp only [hderiv_ψ, zero_smul, sub_zero, hu_inner]
    have hq'0 : q' 0 = -G := by simp [q']
    have hq0 : q 0 = ψ 0 := by simp [q]
    simp [F, hψ'0, hq'0, hq0]
  have hFt : F t = ψ t - q t := by simp [F]
  have hle : ψ t ≤ q t := by linarith
  simpa only [ψ, q, hψ0] using hle

/-- Under $(H_0, H_1)$-smoothness,
`‖gradient f x‖ ^ 2 ≤ 2 * H₀ * (f x - infVal f) + H₁ * (f x - infVal f) ^ 2` for every `x : H`. -/
theorem norm_gradient_sq_le_of_isH0H1Objective {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (x : H) :
    ‖gradient f x‖ ^ 2 ≤ 2 * H₀ * (f x - infVal f) + H₁ * (f x - infVal f) ^ 2 := by
  set Δ := f x - infVal f
  have hΔ : 0 ≤ Δ := sub_infVal_nonneg hf.bddBelow x
  rcases eq_or_ne (gradient f x) 0 with hg0 | hg
  · rw [hg0, norm_zero]; nlinarith [hf.H₀_nonneg, hf.H₁_nonneg]
  rcases eq_or_lt_of_le hf.H₁_nonneg with rfl | hH₁
  · simpa using norm_gradient_sq_le_of_H1_eq_zero hf hg
  set G := ‖gradient f x‖
  have hG : 0 < G := norm_pos_iff.mpr hg
  set u : H := G⁻¹ • gradient f x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hG), inv_mul_cancel₀ hG.ne']
  have hu_inner : ⟪gradient f x, u⟫_ℝ = G := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    change G⁻¹ * G ^ 2 = G; field_simp [hG.ne']
  set ω := Real.sqrt H₁
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hH₁
  have hω_sq : ω ^ 2 = H₁ := Real.sq_sqrt hH₁.le
  set ψ₀ := Δ + H₀ / H₁
  have hψ₀_nonneg : 0 ≤ ψ₀ := add_nonneg hΔ (div_nonneg hf.H₀_nonneg hH₁.le)
  set A := ψ₀ - G / ω
  set B := ψ₀ + G / ω
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos hψ₀_nonneg (div_pos hG hω_pos)
  have hq_lower : ∀ t : ℝ, 0 ≤ t →
      2 * (H₀ / H₁) ≤ A * Real.exp (ω * t) + B * Real.exp (-ω * t) := fun t ht ↦ by
    have hcmp := wronskian_comparison hf hH₁ hu_norm hu_inner ht
    have hψt_ge : H₀ / H₁ ≤ f (x - t • u) - infVal f + H₀ / H₁ := by
      linarith [sub_infVal_nonneg hf.bddBelow (x - t • u)]
    have h2 : 2 * (H₀ / H₁) ≤ 2 * (ψ₀ * Real.cosh (ω * t) - (G / ω) * Real.sinh (ω * t)) :=
      by linarith [hψt_ge, hcmp]
    have hexp : 2 * (ψ₀ * Real.cosh (ω * t) - (G / ω) * Real.sinh (ω * t)) =
        A * Real.exp (ω * t) + B * Real.exp (-ω * t) := by
      rw [Real.cosh_eq, Real.sinh_eq, show -(ω * t) = -ω * t by ring]; dsimp [A, B]; ring
    rwa [hexp] at h2
  have hA_nonneg : 0 ≤ A := by
    by_contra! hA_neg
    have hnegA : 0 < -A := neg_pos.mpr hA_neg
    set t := (B + 1) / ((-A) * ω)
    have ht_pos : 0 < t := div_pos (by linarith) (mul_pos hnegA hω_pos)
    have hωt : ω * t = (B + 1) / (-A) := by dsimp [t]; field_simp [hω_pos.ne', hnegA.ne']
    have hexp_ge : 1 + ω * t ≤ Real.exp (ω * t) := by linarith [Real.add_one_le_exp (ω * t)]
    have hterm1 : A * Real.exp (ω * t) ≤ A - (B + 1) := by
      calc A * Real.exp (ω * t) ≤ A * (1 + ω * t) :=
            mul_le_mul_of_nonpos_left hexp_ge hA_neg.le
        _ = A + A * ((B + 1) / (-A)) := by rw [hωt]; ring
        _ = A - (B + 1) := by field_simp [hA_neg.ne]; ring
    have hexp_neg_le : Real.exp (-ω * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hterm2 : B * Real.exp (-ω * t) ≤ B := by nlinarith [hB_pos]
    have hlow := hq_lower t ht_pos.le
    have hH_nonneg : 0 ≤ H₀ / H₁ := div_nonneg hf.H₀_nonneg hH₁.le
    linarith
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hH₀_zero : H₀ = 0 := by
      by_contra hH₀_ne
      have hH₀_pos : 0 < H₀ := lt_of_le_of_ne hf.H₀_nonneg (Ne.symm hH₀_ne)
      set c := 2 * (H₀ / H₁)
      have hc_pos : 0 < c := mul_pos two_pos (div_pos hH₀_pos hH₁)
      set t := (B + 1) / (c * ω)
      have ht_pos : 0 < t := div_pos (by linarith) (mul_pos hc_pos hω_pos)
      have hlow := hq_lower t ht_pos.le
      rw [← hA0, zero_mul, zero_add] at hlow
      have hmul := mul_le_mul_of_nonneg_right hlow (Real.exp_pos (ω * t)).le
      have hcancel : B * Real.exp (-ω * t) * Real.exp (ω * t) = B := by
        calc B * Real.exp (-ω * t) * Real.exp (ω * t)
            = B * (Real.exp (-ω * t) * Real.exp (ω * t)) := by ring
          _ = B * Real.exp (-ω * t + ω * t) := by rw [← Real.exp_add]
          _ = B := by simp
      rw [hcancel] at hmul
      have hexp_ge : 1 + ω * t ≤ Real.exp (ω * t) := by linarith [Real.add_one_le_exp (ω * t)]
      have hc_ge : c + (B + 1) ≤ c * Real.exp (ω * t) := by
        calc c + (B + 1) = c * (1 + (B + 1) / c) := by field_simp [hc_pos.ne']
          _ = c * (1 + ω * t) := by congr 2; dsimp [t]; field_simp [hc_pos.ne', hω_pos.ne']
          _ ≤ c * Real.exp (ω * t) := mul_le_mul_of_nonneg_left hexp_ge hc_pos.le
      linarith
    have hG_eq : G = ω * Δ := by
      have hA_def : ψ₀ - G / ω = 0 := hA0.symm
      have hψ₀_eq : ψ₀ = Δ := by simp [ψ₀, hH₀_zero]
      rw [hψ₀_eq] at hA_def
      have : G / ω = Δ := (sub_eq_zero.mp hA_def).symm
      calc G = G / ω * ω := (div_mul_cancel₀ G hω_pos.ne').symm
        _ = ω * Δ := by rw [this, mul_comm]
    rw [hH₀_zero, mul_zero, zero_mul, zero_add, hG_eq, mul_pow, hω_sq]
  · have hAB : A ≤ B := by dsimp [A, B]; linarith [div_pos hG hω_pos]
    have hdiv_ge_one : 1 ≤ B / A := (one_le_div hA_pos).mpr hAB
    set r := Real.sqrt (B / A)
    have hr_ge_one : 1 ≤ r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv_ge_one
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge_one
    have hr_sq : r ^ 2 = B / A := Real.sq_sqrt (zero_le_one.trans hdiv_ge_one)
    set tStar := Real.log r / ω
    have htStar : 0 ≤ tStar := div_nonneg (Real.log_nonneg hr_ge_one) hω_pos.le
    have hωt : ω * tStar = Real.log r := mul_div_cancel₀ _ hω_pos.ne'
    have hexp_pos : Real.exp (ω * tStar) = r := by rw [hωt, Real.exp_log hr_pos]
    have hexp_neg : Real.exp (-ω * tStar) = r⁻¹ := by
      rw [show -ω * tStar = -(ω * tStar) by ring, Real.exp_neg, hexp_pos]
    have hlow := hq_lower tStar htStar
    rw [hexp_pos, hexp_neg] at hlow
    have hB_eq : B = A * r ^ 2 := by rw [hr_sq, mul_div_cancel₀ _ hA_pos.ne']
    have hrhs : A * r + B * r⁻¹ = 2 * (A * r) := by rw [hB_eq]; field_simp [hr_pos.ne']; ring
    rw [hrhs] at hlow
    have hle_Ar : H₀ / H₁ ≤ A * r := by linarith
    have hsq_le : (H₀ / H₁) ^ 2 ≤ (A * r) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hf.H₀_nonneg hH₁.le) hle_Ar 2
    have hAr_sq : (A * r) ^ 2 = ψ₀ ^ 2 - G ^ 2 / H₁ := by
      calc (A * r) ^ 2 = A ^ 2 * (B / A) := by rw [mul_pow, hr_sq]
        _ = A * B := by field_simp [hA_pos.ne']
        _ = ψ₀ ^ 2 - (G / ω) ^ 2 := by dsimp [A, B]; ring
        _ = ψ₀ ^ 2 - G ^ 2 / H₁ := by rw [div_pow, hω_sq]
    rw [hAr_sq] at hsq_le
    have hdiv_le : G ^ 2 / H₁ ≤ 2 * (H₀ / H₁) * Δ + Δ ^ 2 := by dsimp [ψ₀] at hsq_le; linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hH₁.le
    have hsimp_l : H₁ * (G ^ 2 / H₁) = G ^ 2 := mul_div_cancel₀ _ hH₁.ne'
    have hsimp_r : H₁ * (2 * (H₀ / H₁) * Δ + Δ ^ 2) = 2 * H₀ * Δ + H₁ * Δ ^ 2 := by
      field_simp [hH₁.ne']
    linarith

/-- Under $(H_0, H_1)$-smoothness,
`Real.sqrt H₁ * ‖gradient f x‖ ≤ lossCurvatureScale H₀ H₁ f x` for every `x : H`. -/
theorem sqrt_mul_norm_gradient_le_lossCurvatureScale {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (x : H) :
    Real.sqrt H₁ * ‖gradient f x‖ ≤ lossCurvatureScale H₀ H₁ f x := by
  have h1 := norm_gradient_sq_le_of_isH0H1Objective hf x
  have hsq : (Real.sqrt H₁ * ‖gradient f x‖) ^ 2 ≤ (lossCurvatureScale H₀ H₁ f x) ^ 2 := by
    calc (Real.sqrt H₁ * ‖gradient f x‖) ^ 2
        = H₁ * ‖gradient f x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hf.H₁_nonneg]
      _ ≤ H₁ * (2 * H₀ * (f x - infVal f) + H₁ * (f x - infVal f) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hf.H₁_nonneg
      _ ≤ (lossCurvatureScale H₀ H₁ f x) ^ 2 := by
          rw [lossCurvatureScale_apply]; nlinarith [sq_nonneg H₀]
  have hM_nonneg := lossCurvatureScale_nonneg hf.H₀_nonneg hf.H₁_nonneg hf.bddBelow x
  have hL_nonneg : 0 ≤ Real.sqrt H₁ * ‖gradient f x‖ :=
    mul_nonneg (Real.sqrt_nonneg H₁) (norm_nonneg _)
  nlinarith

/-- Bundled gradient self-bounding inequalities for the loss-dependent curvature scale
`lossCurvatureScale H₀ H₁ f` under $(H_0, H_1)$-smoothness. -/
theorem lem_selfbound {H₀ H₁ : ℝ} {f : H → ℝ} (hf : IsH0H1Objective H₀ H₁ f) (x : H) :
    ‖gradient f x‖ ^ 2 ≤ 2 * H₀ * (f x - infVal f) + H₁ * (f x - infVal f) ^ 2 ∧
      Real.sqrt H₁ * ‖gradient f x‖ ≤ lossCurvatureScale H₀ H₁ f x :=
  ⟨norm_gradient_sq_le_of_isH0H1Objective hf x, sqrt_mul_norm_gradient_le_lossCurvatureScale hf x⟩

private lemma lossCurvatureScale_le_mul_exp {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (x y : H) :
    lossCurvatureScale H₀ H₁ f y ≤
      lossCurvatureScale H₀ H₁ f x * Real.exp (Real.sqrt H₁ * ‖y - x‖) := by
  let γ : ℝ → H := fun s ↦ x + s • (y - x)
  let g : ℝ → ℝ := fun s ↦ lossCurvatureScale H₀ H₁ f (γ s)
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_c1 : ContDiff ℝ 1 g := by
    have heq : g = fun s ↦ H₀ + H₁ * (f (γ s) - infVal f) :=
      funext fun s ↦ lossCurvatureScale_apply H₀ H₁ f (γ s)
    rw [heq]
    exact contDiff_const.add
      (contDiff_const.mul (((hf.contDiff.comp hγ_c2).of_le one_le_two).sub contDiff_const))
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    hg_c1.contDiffOn.absolutelyContinuousOnInterval
  set c := Real.sqrt H₁ * ‖y - x‖
  have hg_deriv : ∀ s : ℝ, deriv g s ≤ c * g s := fun s ↦ by
    have hd : HasDerivAt g (H₁ * ⟪gradient f (γ s), y - x⟫_ℝ) s := by
      have heq : g = fun t ↦ H₀ + H₁ * (f (γ t) - infVal f) :=
        funext fun t ↦ lossCurvatureScale_apply H₀ H₁ f (γ t)
      rw [heq]
      simpa using (((hasDerivAt_line hf.contDiff x (y - x) s).sub_const
        (infVal f)).const_mul H₁).const_add H₀
    rw [hd.deriv]
    calc H₁ * ⟪gradient f (γ s), y - x⟫_ℝ
        ≤ H₁ * (‖gradient f (γ s)‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hf.H₁_nonneg
      _ = (Real.sqrt H₁) ^ 2 * (‖gradient f (γ s)‖ * ‖y - x‖) := by
          rw [Real.sq_sqrt hf.H₁_nonneg]
      _ = c * (Real.sqrt H₁ * ‖gradient f (γ s)‖) := by dsimp [c]; ring
      _ ≤ c * g s :=
          mul_le_mul_of_nonneg_left (sqrt_mul_norm_gradient_le_lossCurvatureScale hf (γ s))
            (mul_nonneg (Real.sqrt_nonneg H₁) (norm_nonneg _))
  have hgron := lem_gronwall hg_ac (Eventually.of_forall fun s _ ↦ hg_deriv s)
    ⟨zero_le_one, le_rfl⟩
  have hg1 : g 1 = lossCurvatureScale H₀ H₁ f y := by simp [g, γ]
  have hg0 : g 0 = lossCurvatureScale H₀ H₁ f x := by simp [g, γ]
  simpa [hg1, hg0, c] using hgron

/-- Under $(H_0, H_1)$-smoothness, if `lossCurvatureScale H₀ H₁ f` vanishes at a single point
`x₀`, then `lossCurvatureScale H₀ H₁ f` vanishes identically and `f` is constant. -/
theorem lem_zeroscale {H₀ H₁ : ℝ} {f : H → ℝ} (hf : IsH0H1Objective H₀ H₁ f) {x₀ : H}
    (hx₀ : lossCurvatureScale H₀ H₁ f x₀ = 0) :
    (∀ x : H, lossCurvatureScale H₀ H₁ f x = 0) ∧ ∀ x y : H, f x = f y := by
  have hx₀' := hx₀
  rw [lossCurvatureScale_apply] at hx₀'
  have hterm_nonneg : 0 ≤ H₁ * (f x₀ - infVal f) :=
    mul_nonneg hf.H₁_nonneg (sub_infVal_nonneg hf.bddBelow x₀)
  have hH₀ : H₀ = 0 := by linarith [hf.H₀_nonneg]
  rcases eq_or_lt_of_le hf.H₁_nonneg with hH₁ | hH₁_pos
  · refine ⟨fun x ↦ by simp [lossCurvatureScale_apply, hH₀, ← hH₁], fun x y ↦ ?_⟩
    have hgrad_zero : ∀ z : H, gradient f z = 0 := fun z ↦ by
      have hsq := norm_gradient_sq_le_of_isH0H1Objective hf z
      rw [hH₀, ← hH₁] at hsq
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gradient f z)])
    let φ : ℝ → ℝ := fun s ↦ f (x + s • (y - x))
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
      simpa [hgrad_zero] using hasDerivAt_line hf.contDiff x (y - x) s
    have hanti : AntitoneOn φ (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
        fun s _ ↦ by rw [(hφ_deriv s).deriv]
    have hmono : MonotoneOn φ (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
        fun s _ ↦ by rw [(hφ_deriv s).deriv]
    have heq : φ 0 = φ 1 := le_antisymm
      (hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
      (hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)
    simpa [φ] using heq
  · have hscale_zero : ∀ x : H, lossCurvatureScale H₀ H₁ f x = 0 := fun x ↦ by
      have hle := lossCurvatureScale_le_mul_exp hf x₀ x
      rw [hx₀, zero_mul] at hle
      exact le_antisymm hle (lossCurvatureScale_nonneg hf.H₀_nonneg hf.H₁_nonneg hf.bddBelow x)
    have hf_eq : ∀ x : H, f x = infVal f := fun x ↦ by
      have hx := hscale_zero x
      rw [lossCurvatureScale_apply, hH₀, zero_add] at hx
      exact (mul_eq_zero.mp hx).resolve_left hH₁_pos.ne' |> sub_eq_zero.mp
    exact ⟨hscale_zero, fun x y ↦ by rw [hf_eq x, hf_eq y]⟩

end LossScaleProperties

/-! ### Admissibility of concrete curvature scales -/

section AdmissibleScales

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under classical $L$-smoothness, the constant scale `fun _ ↦ L` is `0`-admissible for `f`. -/
theorem prop_admissible_smooth {L : ℝ} {f : H → ℝ} (hf : IsSmoothObjective L f) :
    IsAdmissibleCurvatureScale 0 f (fun _ ↦ L) := by
  rw [isAdmissibleCurvatureScale_iff]
  exact ⟨le_rfl, hf.contDiff, fun _ ↦ hf.pos, hf.norm_fderiv_gradient_le,
    fun _ _ ↦ by simp, fun _ ↦ by simpa using hf.pos.le⟩

private lemma gradCurvatureScale_le_mul_exp {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) (x y : H) :
    gradCurvatureScale L₀ L₁ f y ≤
      gradCurvatureScale L₀ L₁ f x * Real.exp (L₁ * ‖y - x‖) := by
  let γ : ℝ → H := fun s ↦ x + s • (y - x)
  let G : ℝ → H := fun s ↦ gradient f (γ s)
  let G' : ℝ → H := fun s ↦ fderiv ℝ (gradient f) (γ s) (y - x)
  let g : ℝ → ℝ := fun s ↦ gradCurvatureScale L₀ L₁ f (γ s)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (G' s) s :=
    hasDerivAt_gradient_line hf.contDiff x (y - x)
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.contDiff.gradient_right (m := 1) (by norm_num)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hG'_cont : Continuous G' :=
    ((hgrad_c1.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hG'_cont.continuousOn
  set B := max C 0
  have hB_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖G' s‖ ≤ B := fun s hs ↦
    (hC s hs).trans (le_max_left C 0)
  have hG_lip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ‖G s₁ - G s₂‖ ≤ B * ‖s₁ - s₂‖ := fun s₁ hs₁ s₂ hs₂ ↦
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hG_deriv s).hasDerivWithinAt) hB_bound (convex_Icc 0 1) hs₂ hs₁
  have hg_lip : LipschitzOnWith (Real.toNNReal (L₁ * B)) g (uIcc 0 1) := by
    refine LipschitzOnWith.of_dist_le' fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs₁ hs₂
    rw [dist_eq_norm, dist_eq_norm, show g s₁ - g s₂ = L₁ * (‖G s₁‖ - ‖G s₂‖) by
      simp only [g, G, gradCurvatureScale_apply]; ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hf.L₁_nonneg]
    calc L₁ * |‖G s₁‖ - ‖G s₂‖|
        ≤ L₁ * ‖G s₁ - G s₂‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hf.L₁_nonneg
      _ ≤ L₁ * (B * ‖s₁ - s₂‖) := mul_le_mul_of_nonneg_left (hG_lip s₁ hs₁ s₂ hs₂) hf.L₁_nonneg
      _ = (L₁ * B) * ‖s₁ - s₂‖ := by ring
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 := hg_lip.absolutelyContinuousOnInterval
  set c := L₁ * ‖y - x‖
  have hg_deriv : ∀ᵐ s ∂volume, s ∈ Icc 0 1 → deriv g s ≤ c * g s := by
    filter_upwards [hg_ac.ae_differentiableAt] with s hdiff _
    have hs_uIcc : s ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
    have hdg : DifferentiableAt ℝ g s := hdiff hs_uIcc
    have ht1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (s + h) - g s)) (𝓝[>] 0) (𝓝 (deriv g s)) := by
      simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hdg.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)
    have ht2 : Tendsto (fun h : ℝ ↦ L₁ * ‖h⁻¹ • (G (s + h) - G s)‖)
        (𝓝[>] 0) (𝓝 (L₁ * ‖G' s‖)) :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp (hG_deriv s)).mono_left
        (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)).norm.const_mul L₁
    have hpw : ∀ᶠ h : ℝ in 𝓝[>] 0,
        h⁻¹ * (g (s + h) - g s) ≤ L₁ * ‖h⁻¹ • (G (s + h) - G s)‖ := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hsub : g (s + h) - g s = L₁ * (‖G (s + h)‖ - ‖G s‖) := by
        simp only [g, G, gradCurvatureScale_apply]; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
      calc h⁻¹ * (L₁ * (‖G (s + h)‖ - ‖G s‖))
          = (L₁ * h⁻¹) * (‖G (s + h)‖ - ‖G s‖) := by ring
        _ ≤ (L₁ * h⁻¹) * ‖G (s + h) - G s‖ :=
            mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _)
              (mul_nonneg hf.L₁_nonneg (inv_pos.mpr hh).le)
        _ = L₁ * (h⁻¹ * ‖G (s + h) - G s‖) := by ring
    have hderiv_le : deriv g s ≤ L₁ * ‖G' s‖ := le_of_tendsto_of_tendsto ht1 ht2 hpw
    have hG'_le : ‖G' s‖ ≤ g s * ‖y - x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hf.norm_fderiv_gradient_le (γ s)) (norm_nonneg _))
    calc deriv g s ≤ L₁ * ‖G' s‖ := hderiv_le
      _ ≤ L₁ * (g s * ‖y - x‖) := mul_le_mul_of_nonneg_left hG'_le hf.L₁_nonneg
      _ = c * g s := by dsimp [c]; ring
  have hgron := lem_gronwall hg_ac hg_deriv ⟨zero_le_one, le_rfl⟩
  have hg1 : g 1 = gradCurvatureScale L₀ L₁ f y := by simp [g, γ]
  have hg0 : g 0 = gradCurvatureScale L₀ L₁ f x := by simp [g, γ]
  simpa [hg1, hg0, c] using hgron

/-- Under $(L_0, L_1)$-smoothness, the gradient-dependent scale `gradCurvatureScale L₀ L₁ f` is
`L₁`-admissible for `f`. -/
theorem prop_admissible_gradScale {L₀ L₁ : ℝ} {f : H → ℝ} (hf : IsL0L1Objective L₀ L₁ f) :
    IsAdmissibleCurvatureScale L₁ f (gradCurvatureScale L₀ L₁ f) := by
  rw [isAdmissibleCurvatureScale_iff]
  refine ⟨hf.L₁_nonneg, hf.contDiff, gradCurvatureScale_pos hf.L₀_pos hf.L₁_nonneg f,
    hf.norm_fderiv_gradient_le, gradCurvatureScale_le_mul_exp hf, fun x ↦ ?_⟩
  rw [gradCurvatureScale_apply]; linarith [hf.L₀_pos]

/-- Under $(H_0, H_1)$-smoothness, either `lossCurvatureScale H₀ H₁ f` vanishes everywhere and `f`
is constant, or `lossCurvatureScale H₀ H₁ f` is strictly positive everywhere and
`Real.sqrt H₁`-admissible for `f`. -/
theorem prop_admissible_lossScale {H₀ H₁ : ℝ} {f : H → ℝ} (hf : IsH0H1Objective H₀ H₁ f) :
    ((∀ x : H, lossCurvatureScale H₀ H₁ f x = 0) ∧ ∀ x y : H, f x = f y) ∨
      ((∀ x : H, 0 < lossCurvatureScale H₀ H₁ f x) ∧
        IsAdmissibleCurvatureScale (Real.sqrt H₁) f (lossCurvatureScale H₀ H₁ f)) := by
  by_cases hzero : ∃ x₀ : H, lossCurvatureScale H₀ H₁ f x₀ = 0
  · rcases hzero with ⟨x₀, hx₀⟩
    exact Or.inl (lem_zeroscale hf hx₀)
  · push Not at hzero
    have hpos : ∀ x : H, 0 < lossCurvatureScale H₀ H₁ f x := fun x ↦
      lt_of_le_of_ne
        (lossCurvatureScale_nonneg hf.H₀_nonneg hf.H₁_nonneg hf.bddBelow x) (hzero x).symm
    refine Or.inr ⟨hpos, ?_⟩
    rw [isAdmissibleCurvatureScale_iff]
    exact ⟨Real.sqrt_nonneg H₁, hf.contDiff, hpos, hf.norm_fderiv_gradient_le,
      lossCurvatureScale_le_mul_exp hf, sqrt_mul_norm_gradient_le_lossCurvatureScale hf⟩

/-- For any nonconstant $(H_0, H_1)$-smooth objective `f`, `lossCurvatureScale H₀ H₁ f` is
strictly positive everywhere. -/
theorem lossCurvatureScale_pos_of_nonconstant {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) (x : H) :
    0 < lossCurvatureScale H₀ H₁ f x := by
  rcases prop_admissible_lossScale hf with ⟨_, hconst⟩ | ⟨hpos, _⟩
  · rcases hnc with ⟨u, v, huv⟩; exact absurd (hconst u v) huv
  · exact hpos x

/-- For any nonconstant $(H_0, H_1)$-smooth objective `f`, `lossCurvatureScale H₀ H₁ f` is
`Real.sqrt H₁`-admissible for `f`. -/
theorem isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) :
    IsAdmissibleCurvatureScale (Real.sqrt H₁) f (lossCurvatureScale H₀ H₁ f) := by
  rcases prop_admissible_lossScale hf with ⟨_, hconst⟩ | ⟨_, hadm⟩
  · rcases hnc with ⟨u, v, huv⟩; exact absurd (hconst u v) huv
  · exact hadm

end AdmissibleScales

end Papers.arxiv_2610_29192
