module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rakesh K Jha, Akhil U Nair, Prasant
   Samantray, Sashideep Gutti, "Generation and purification of excited spacetimes using
   Schwarzian derivative", arXiv:2607.26693 (v1), https://arxiv.org/abs/2607.26693. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26693.MinkowskiDescendants

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rindler-Vacuum Descendant Spacetimes (Section VI)

This module formalizes all six excited descendant spacetimes obtained by applying constant
negative Schwarzian maps inside the right Rindler wedge `R₁`:

* `RR1RM` (`Fig_7`, `Eqs. (5.1.0.48)–(5.1.0.54)`): half-sided Rindler-Rindler with right movers
  excited.
* `RR1LM` (`Fig_8`, `Eqs. (5.1.0.55)–(5.1.0.61)`): half-sided Rindler-Rindler with left movers
  excited.
* `RRR1` (`Fig_9`, `Eqs. (5.1.0.62)–(5.1.0.67)`): right Rindler-Rindler spacetime.
* `LRR1` (`Fig_10`, `Eqs. (5.1.0.68)–(5.1.0.74)`): left Rindler-Rindler causal diamond, together
  with causal disconnection from `RRR1`.
* `RR1FM` (`Fig_11`, `Eqs. (5.1.0.75)–(5.1.0.79)`): future Rindler-Milne universe.
* `RR1PM` (`Fig_12`, `Eqs. (5.1.0.80)–(5.1.0.84)`): past Rindler-Milne universe.
-/

public section

open Bundle Filter Manifold Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_26693

/-! ### 1. Composed 1D Null Maps Inside the Right Rindler Wedge -/

private lemma hasDerivAt_negExp {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ -a⁻¹ * Real.exp (-a * y)) (Real.exp (-a * x)) x := by
  refine ((((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (-a⁻¹)).congr_deriv ?_
  field_simp [ha]

private lemma hasDerivAt_posExp {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ a⁻¹ * Real.exp (a * y)) (Real.exp (a * x)) x := by
  refine ((((hasDerivAt_id' x).const_mul a).exp).const_mul a⁻¹).congr_deriv ?_
  field_simp [ha]

/-- Composed right-null map `u₂ ↦ -a⁻¹ exp (exp (-a u₂))` (`u₁ = -a⁻¹ exp (-a u₂) < 0`)
onto `(-∞, -a⁻¹)`. -/
def negNegRindlerNullMap (a : ℝ) (ha : 0 < a) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIio (-a⁻¹) :=
  diffeomorphOpensComp (negExpNullMap a ha) (fun y ↦ -a⁻¹ * Real.exp (-a * y))
    (fun z ↦ -a⁻¹ * Real.log (-a * z))
    (fun y hy ↦ by
      rw [mem_openIntervalIio] at hy ⊢
      have hpos : 0 < -a * y := mul_pos_of_neg_of_neg (neg_lt_zero.mpr ha) hy
      have hexp : 1 < Real.exp (-a * y) := Real.one_lt_exp_iff.mpr hpos
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
      simpa using mul_lt_mul_of_neg_left hexp (neg_lt_zero.mpr ha_inv))
    (fun z hz ↦ by
      rw [mem_openIntervalIio] at hz ⊢
      have hgt : 1 < -a * z := by
        have h1 : a * z < a * (-a⁻¹) := mul_lt_mul_of_pos_left hz ha
        rw [mul_neg, mul_inv_cancel₀ ha.ne'] at h1
        linarith
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr ha)) (Real.log_pos hgt))
    (fun y _ ↦ by
      rw [show -a * (-a⁻¹ * Real.exp (-a * y)) = Real.exp (-a * y) by field_simp [ha.ne'],
        Real.log_exp]
      field_simp [ha.ne'])
    (fun z hz ↦ by
      rw [mem_openIntervalIio] at hz
      have hpos : 0 < -a * z := by
        have h1 : a * z < a * (-a⁻¹) := mul_lt_mul_of_pos_left hz ha
        rw [mul_neg, mul_inv_cancel₀ ha.ne'] at h1
        linarith
      rw [show -a * (-a⁻¹ * Real.log (-a * z)) = Real.log (-a * z) by field_simp [ha.ne'],
        Real.exp_log hpos]
      field_simp [ha.ne'])
    (fun _ _ ↦ by fun_prop)
    (fun z hz ↦ by
      rw [mem_openIntervalIio] at hz
      have hne : -a * z ≠ 0 := by
        have h1 : a * z < a * (-a⁻¹) := mul_lt_mul_of_pos_left hz ha
        rw [mul_neg, mul_inv_cancel₀ ha.ne'] at h1
        linarith
      fun_prop (disch := exact hne))

theorem negNegRindlerNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ negNegRindlerNullMap a ha =
      fun x ↦ -a⁻¹ * Real.exp (-a * (-a⁻¹ * Real.exp (-a * x))) := by
  ext x
  change (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_negExpNullMap_apply]

@[simp] theorem coe_negNegRindlerNullMap_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (negNegRindlerNullMap a ha x : ℝ) = -a⁻¹ * Real.exp (Real.exp (-a * x)) := by
  change (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_negExpNullMap_apply]
  congr 2; field_simp [ha.ne']

theorem deriv_coe_negNegRindlerNullMap (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (negNegRindlerNullMap a ha s : ℝ)) x =
      Real.exp (Real.exp (-a * x) - a * x) := by
  change deriv (fun s ↦ (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ s : ℝ)) x = _
  rw [deriv_coe_diffeomorphOpensComp, (hasDerivAt_negExp ha.ne' _).deriv, deriv_coe_negExpNullMap,
    coe_negExpNullMap_apply,
    show -a * (-a⁻¹ * Real.exp (-a * x)) = Real.exp (-a * x) by field_simp [ha.ne'],
    ← Real.exp_add]
  congr 1; ring

/-- Composed right-null map `u₂ ↦ -a⁻¹ exp (-exp (a u₂))` (`u₁ = a⁻¹ exp (a u₂) > 0`)
onto `(-a⁻¹, 0)`. -/
def negPosRindlerNullMap (a : ℝ) (ha : 0 < a) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoo (-a⁻¹) 0 :=
  diffeomorphOpensComp (posExpNullMap a ha) (fun y ↦ -a⁻¹ * Real.exp (-a * y))
    (fun z ↦ -a⁻¹ * Real.log (-a * z))
    (fun y hy ↦ by
      rw [mem_openIntervalIoi] at hy
      rw [mem_openIntervalIoo]
      have hpos : 0 < Real.exp (-a * y) := Real.exp_pos _
      have hlt : Real.exp (-a * y) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
      exact ⟨by simpa using mul_lt_mul_of_neg_left hlt (neg_lt_zero.mpr ha_inv),
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha_inv) hpos⟩)
    (fun z hz ↦ by
      rw [mem_openIntervalIoo] at hz
      rw [mem_openIntervalIoi]
      have hlt : -a * z < 1 := by
        have h1 : a * (-a⁻¹) < a * z := mul_lt_mul_of_pos_left hz.1 ha
        rw [mul_neg, mul_inv_cancel₀ ha.ne'] at h1
        linarith
      have hpos : 0 < -a * z := by nlinarith
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr ha)) (Real.log_neg hpos hlt))
    (fun y _ ↦ by
      rw [show -a * (-a⁻¹ * Real.exp (-a * y)) = Real.exp (-a * y) by field_simp [ha.ne'],
        Real.log_exp]
      field_simp [ha.ne'])
    (fun z hz ↦ by
      rw [mem_openIntervalIoo] at hz
      have hpos : 0 < -a * z := by nlinarith
      rw [show -a * (-a⁻¹ * Real.log (-a * z)) = Real.log (-a * z) by field_simp [ha.ne'],
        Real.exp_log hpos]
      field_simp [ha.ne'])
    (fun _ _ ↦ by fun_prop)
    (fun z hz ↦ by
      rw [mem_openIntervalIoo] at hz
      have hne : -a * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha.ne') hz.2.ne
      fun_prop (disch := exact hne))

theorem negPosRindlerNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ negPosRindlerNullMap a ha =
      fun x ↦ -a⁻¹ * Real.exp (-a * (a⁻¹ * Real.exp (a * x))) := by
  ext x
  change (diffeomorphOpensComp (posExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_posExpNullMap_apply]

@[simp] theorem coe_negPosRindlerNullMap_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (negPosRindlerNullMap a ha x : ℝ) = -a⁻¹ * Real.exp (-Real.exp (a * x)) := by
  change (diffeomorphOpensComp (posExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_posExpNullMap_apply]
  congr 2; field_simp [ha.ne']

theorem deriv_coe_negPosRindlerNullMap (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (negPosRindlerNullMap a ha s : ℝ)) x =
      Real.exp (-Real.exp (a * x) + a * x) := by
  change deriv (fun s ↦ (diffeomorphOpensComp (posExpNullMap a ha) _ _ _ _ _ _ _ _ s : ℝ)) x = _
  rw [deriv_coe_diffeomorphOpensComp, (hasDerivAt_negExp ha.ne' _).deriv, deriv_coe_posExpNullMap,
    coe_posExpNullMap_apply,
    show -a * (a⁻¹ * Real.exp (a * x)) = -Real.exp (a * x) by field_simp [ha.ne'],
    ← Real.exp_add]

/-- Composed left-null map `v₂ ↦ a⁻¹ exp (exp (a v₂))` (`v₁ = a⁻¹ exp (a v₂) > 0`)
onto `(a⁻¹, ∞)`. -/
def posPosRindlerNullMap (a : ℝ) (ha : 0 < a) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoi a⁻¹ :=
  diffeomorphOpensComp (posExpNullMap a ha) (fun y ↦ a⁻¹ * Real.exp (a * y))
    (fun z ↦ a⁻¹ * Real.log (a * z))
    (fun y hy ↦ by
      rw [mem_openIntervalIoi] at hy ⊢
      have hexp : 1 < Real.exp (a * y) := Real.one_lt_exp_iff.mpr (mul_pos ha hy)
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
      simpa using mul_lt_mul_of_pos_left hexp ha_inv)
    (fun z hz ↦ by
      rw [mem_openIntervalIoi] at hz ⊢
      have hgt : 1 < a * z := by
        have h1 : a * a⁻¹ < a * z := mul_lt_mul_of_pos_left hz ha
        rwa [mul_inv_cancel₀ ha.ne'] at h1
      exact mul_pos (inv_pos.mpr ha) (Real.log_pos hgt))
    (fun y _ ↦ by
      rw [show a * (a⁻¹ * Real.exp (a * y)) = Real.exp (a * y) by field_simp [ha.ne'],
        Real.log_exp]
      field_simp [ha.ne'])
    (fun z hz ↦ by
      rw [mem_openIntervalIoi] at hz
      have hpos : 0 < a * z := mul_pos ha ((inv_pos.mpr ha).trans hz)
      rw [show a * (a⁻¹ * Real.log (a * z)) = Real.log (a * z) by field_simp [ha.ne'],
        Real.exp_log hpos]
      field_simp [ha.ne'])
    (fun _ _ ↦ by fun_prop)
    (fun z hz ↦ by
      rw [mem_openIntervalIoi] at hz
      have hne : a * z ≠ 0 := (mul_pos ha ((inv_pos.mpr ha).trans hz)).ne'
      fun_prop (disch := exact hne))

theorem posPosRindlerNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ posPosRindlerNullMap a ha =
      fun x ↦ a⁻¹ * Real.exp (a * (a⁻¹ * Real.exp (a * x))) := by
  ext x
  change (diffeomorphOpensComp (posExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_posExpNullMap_apply]

@[simp] theorem coe_posPosRindlerNullMap_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (posPosRindlerNullMap a ha x : ℝ) = a⁻¹ * Real.exp (Real.exp (a * x)) := by
  change (diffeomorphOpensComp (posExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_posExpNullMap_apply,
    show a * (a⁻¹ * Real.exp (a * x)) = Real.exp (a * x) by field_simp [ha.ne']]

theorem deriv_coe_posPosRindlerNullMap (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (posPosRindlerNullMap a ha s : ℝ)) x =
      Real.exp (Real.exp (a * x) + a * x) := by
  change deriv (fun s ↦ (diffeomorphOpensComp (posExpNullMap a ha) _ _ _ _ _ _ _ _ s : ℝ)) x = _
  rw [deriv_coe_diffeomorphOpensComp, (hasDerivAt_posExp ha.ne' _).deriv, deriv_coe_posExpNullMap,
    coe_posExpNullMap_apply,
    show a * (a⁻¹ * Real.exp (a * x)) = Real.exp (a * x) by field_simp [ha.ne'],
    ← Real.exp_add]

/-- Composed left-null map `v₂ ↦ a⁻¹ exp (-exp (-a v₂))` (`v₁ = -a⁻¹ exp (-a v₂) < 0`)
onto `(0, a⁻¹)`. -/
def posNegRindlerNullMap (a : ℝ) (ha : 0 < a) :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ openIntervalIoo 0 a⁻¹ :=
  diffeomorphOpensComp (negExpNullMap a ha) (fun y ↦ a⁻¹ * Real.exp (a * y))
    (fun z ↦ a⁻¹ * Real.log (a * z))
    (fun y hy ↦ by
      rw [mem_openIntervalIio] at hy
      rw [mem_openIntervalIoo]
      have hpos : 0 < Real.exp (a * y) := Real.exp_pos _
      have hlt : Real.exp (a * y) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha hy)
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
      exact ⟨mul_pos ha_inv hpos, by simpa using mul_lt_mul_of_pos_left hlt ha_inv⟩)
    (fun z hz ↦ by
      rw [mem_openIntervalIoo] at hz
      rw [mem_openIntervalIio]
      have hlt : a * z < 1 := by
        have h1 : a * z < a * a⁻¹ := mul_lt_mul_of_pos_left hz.2 ha
        rwa [mul_inv_cancel₀ ha.ne'] at h1
      have hpos : 0 < a * z := mul_pos ha hz.1
      exact mul_neg_of_pos_of_neg (inv_pos.mpr ha) (Real.log_neg hpos hlt))
    (fun y _ ↦ by
      rw [show a * (a⁻¹ * Real.exp (a * y)) = Real.exp (a * y) by field_simp [ha.ne'],
        Real.log_exp]
      field_simp [ha.ne'])
    (fun z hz ↦ by
      rw [mem_openIntervalIoo] at hz
      have hpos : 0 < a * z := mul_pos ha hz.1
      rw [show a * (a⁻¹ * Real.log (a * z)) = Real.log (a * z) by field_simp [ha.ne'],
        Real.exp_log hpos]
      field_simp [ha.ne'])
    (fun _ _ ↦ by fun_prop)
    (fun z hz ↦ by
      rw [mem_openIntervalIoo] at hz
      have hne : a * z ≠ 0 := (mul_pos ha hz.1).ne'
      fun_prop (disch := exact hne))

theorem posNegRindlerNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ posNegRindlerNullMap a ha =
      fun x ↦ a⁻¹ * Real.exp (a * (-a⁻¹ * Real.exp (-a * x))) := by
  ext x
  change (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_negExpNullMap_apply]

@[simp] theorem coe_posNegRindlerNullMap_apply (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (posNegRindlerNullMap a ha x : ℝ) = a⁻¹ * Real.exp (-Real.exp (-a * x)) := by
  change (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_negExpNullMap_apply,
    show a * (-a⁻¹ * Real.exp (-a * x)) = -Real.exp (-a * x) by field_simp [ha.ne']]

theorem deriv_coe_posNegRindlerNullMap (a : ℝ) (ha : 0 < a) (x : ℝ) :
    deriv (fun s ↦ (posNegRindlerNullMap a ha s : ℝ)) x =
      Real.exp (-Real.exp (-a * x) - a * x) := by
  change deriv (fun s ↦ (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ s : ℝ)) x = _
  rw [deriv_coe_diffeomorphOpensComp, (hasDerivAt_posExp ha.ne' _).deriv, deriv_coe_negExpNullMap,
    coe_negExpNullMap_apply,
    show a * (-a⁻¹ * Real.exp (-a * x)) = -Real.exp (-a * x) by field_simp [ha.ne'],
    ← Real.exp_add]
  congr 1; ring

private lemma rindler_cocycle_negExp (a ℏ u₂ : ℝ) (ha : 0 < a) :
    stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) := by
  refine ⟨(schwarzian_and_stress_negExpNullMap a ℏ ha u₂).2, ?_⟩
  let u₁ : ℝ → ℝ := fun s ↦ (negExpNullMap a ha s : ℝ)
  have hu₁_c3 : ContDiffAt ℝ 3 u₁ u₂ := by
    have hfun : u₁ = fun s ↦ -a⁻¹ * Real.exp (-a * s) := by ext s; simp [u₁]
    rw [hfun]; fun_prop
  have hU_c3 : ContDiffAt ℝ 3 u₁ (u₁ u₂) := by
    have hfun : u₁ = fun s ↦ -a⁻¹ * Real.exp (-a * s) := by ext s; simp [u₁]
    rw [hfun]; fun_prop
  have hU' : deriv u₁ (u₁ u₂) ≠ 0 := by
    rw [deriv_coe_negExpNullMap]; exact Real.exp_ne_zero _
  rw [show (fun s ↦ (negExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) = u₁ ∘ u₁ from rfl,
    stressTensorTransform_comp_chain (fun _ ↦ 0) u₁ u₁ hu₁_c3 hU_c3 hU']
  have hflux : stressTensorTransform (fun _ ↦ 0) u₁ (centralCharge ℏ) (u₁ u₂) =
      ℏ * a ^ 2 / (48 * Real.pi) := (schwarzian_and_stress_negExpNullMap a ℏ ha (u₁ u₂)).2
  rw [stressTensorTransform_apply (stressTensorTransform (fun _ ↦ 0) u₁ (centralCharge ℏ)), hflux]
  have hS : Dynamics.schwarzian u₁ u₂ = -(a ^ 2) / 2 :=
    (schwarzian_and_stress_negExpNullMap a ℏ ha u₂).1
  rw [centralCharge_apply, hS]; ring

private lemma rindler_cocycle_posExp (a ℏ v₂ : ℝ) (ha : 0 < a) :
    stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) := by
  refine ⟨(schwarzian_and_stress_posExpNullMap a ℏ ha v₂).2, ?_⟩
  let v₁ : ℝ → ℝ := fun s ↦ (posExpNullMap a ha s : ℝ)
  have hv₁_c3 : ContDiffAt ℝ 3 v₁ v₂ := by
    have hfun : v₁ = fun s ↦ a⁻¹ * Real.exp (a * s) := by ext s; simp [v₁]
    rw [hfun]; fun_prop
  have hV_c3 : ContDiffAt ℝ 3 v₁ (v₁ v₂) := by
    have hfun : v₁ = fun s ↦ a⁻¹ * Real.exp (a * s) := by ext s; simp [v₁]
    rw [hfun]; fun_prop
  have hV' : deriv v₁ (v₁ v₂) ≠ 0 := by
    rw [deriv_coe_posExpNullMap]; exact Real.exp_ne_zero _
  rw [show (fun s ↦ (posExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) = v₁ ∘ v₁ from rfl,
    stressTensorTransform_comp_chain (fun _ ↦ 0) v₁ v₁ hv₁_c3 hV_c3 hV']
  have hflux : stressTensorTransform (fun _ ↦ 0) v₁ (centralCharge ℏ) (v₁ v₂) =
      ℏ * a ^ 2 / (48 * Real.pi) := (schwarzian_and_stress_posExpNullMap a ℏ ha (v₁ v₂)).2
  rw [stressTensorTransform_apply (stressTensorTransform (fun _ ↦ 0) v₁ (centralCharge ℏ)), hflux]
  have hS : Dynamics.schwarzian v₁ v₂ = -(a ^ 2) / 2 :=
    (schwarzian_and_stress_posExpNullMap a ℏ ha v₂).1
  rw [centralCharge_apply, hS]; ring

private lemma rindler_cocycle_negCompPos (a ℏ u₂ : ℝ) (ha : 0 < a) :
    stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ) u₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) := by
  refine ⟨(schwarzian_and_stress_posExpNullMap a ℏ ha u₂).2, ?_⟩
  let U : ℝ → ℝ := fun s ↦ (negExpNullMap a ha s : ℝ)
  let u₁ : ℝ → ℝ := fun s ↦ (posExpNullMap a ha s : ℝ)
  have hu₁_c3 : ContDiffAt ℝ 3 u₁ u₂ := by
    have hfun : u₁ = fun s ↦ a⁻¹ * Real.exp (a * s) := by ext s; simp [u₁]
    rw [hfun]; fun_prop
  have hU_c3 : ContDiffAt ℝ 3 U (u₁ u₂) := by
    have hfun : U = fun s ↦ -a⁻¹ * Real.exp (-a * s) := by ext s; simp [U]
    rw [hfun]; fun_prop
  have hU' : deriv U (u₁ u₂) ≠ 0 := by
    rw [deriv_coe_negExpNullMap]; exact Real.exp_ne_zero _
  rw [show (fun s ↦ (negExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) = U ∘ u₁ from rfl,
    stressTensorTransform_comp_chain (fun _ ↦ 0) U u₁ hu₁_c3 hU_c3 hU']
  have hflux : stressTensorTransform (fun _ ↦ 0) U (centralCharge ℏ) (u₁ u₂) =
      ℏ * a ^ 2 / (48 * Real.pi) := (schwarzian_and_stress_negExpNullMap a ℏ ha (u₁ u₂)).2
  rw [stressTensorTransform_apply (stressTensorTransform (fun _ ↦ 0) U (centralCharge ℏ)), hflux]
  have hS : Dynamics.schwarzian u₁ u₂ = -(a ^ 2) / 2 :=
    (schwarzian_and_stress_posExpNullMap a ℏ ha u₂).1
  rw [centralCharge_apply, hS]; ring

private lemma rindler_cocycle_posCompNeg (a ℏ v₂ : ℝ) (ha : 0 < a) :
    stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ) v₂ =
        ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) := by
  refine ⟨(schwarzian_and_stress_negExpNullMap a ℏ ha v₂).2, ?_⟩
  let V : ℝ → ℝ := fun s ↦ (posExpNullMap a ha s : ℝ)
  let v₁ : ℝ → ℝ := fun s ↦ (negExpNullMap a ha s : ℝ)
  have hv₁_c3 : ContDiffAt ℝ 3 v₁ v₂ := by
    have hfun : v₁ = fun s ↦ -a⁻¹ * Real.exp (-a * s) := by ext s; simp [v₁]
    rw [hfun]; fun_prop
  have hV_c3 : ContDiffAt ℝ 3 V (v₁ v₂) := by
    have hfun : V = fun s ↦ a⁻¹ * Real.exp (a * s) := by ext s; simp [V]
    rw [hfun]; fun_prop
  have hV' : deriv V (v₁ v₂) ≠ 0 := by
    rw [deriv_coe_posExpNullMap]; exact Real.exp_ne_zero _
  rw [show (fun s ↦ (posExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) = V ∘ v₁ from rfl,
    stressTensorTransform_comp_chain (fun _ ↦ 0) V v₁ hv₁_c3 hV_c3 hV']
  have hflux : stressTensorTransform (fun _ ↦ 0) V (centralCharge ℏ) (v₁ v₂) =
      ℏ * a ^ 2 / (48 * Real.pi) := (schwarzian_and_stress_posExpNullMap a ℏ ha (v₁ v₂)).2
  rw [stressTensorTransform_apply (stressTensorTransform (fun _ ↦ 0) V (centralCharge ℏ)), hflux]
  have hS : Dynamics.schwarzian v₁ v₂ = -(a ^ 2) / 2 :=
    (schwarzian_and_stress_negExpNullMap a ℏ ha v₂).1
  rw [centralCharge_apply, hS]; ring

/-! ### 2. Half-Sided Rindler-Rindler: Right Movers
(`RR1RM`, `Fig_7`, `Eqs. (5.1.0.48)–(5.1.0.54)`) -/

/-- Open Minkowski wedge `T_M - X_M < -a⁻¹ ∧ T_M + X_M > 0` of `RR1RM` (`Fig_7`). -/
@[expose] def rr1rmWedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio (-a⁻¹)) (openIntervalIoi 0)

theorem rr1rmWedge_def (a : ℝ) :
    rr1rmWedge a = minkowskiWedgeOpens (openIntervalIio (-a⁻¹)) (openIntervalIoi 0) := by rfl

@[simp] theorem mem_rr1rmWedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ rr1rmWedge a ↔ p.2 - p.1 < -a⁻¹ ∧ 0 < p.2 + p.1 := by
  rw [rr1rmWedge_def, mem_minkowskiWedgeOpens]; simp

theorem rr1rmWedge_subset_rightRindlerWedge {a : ℝ} (ha : 0 < a) :
    (rr1rmWedge a : Set (ℝ × ℝ)) ⊆ (rightRindlerWedge : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_rr1rmWedge_iff] at hp
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff]
  exact ⟨hp.1.trans (neg_lt_zero.mpr (inv_pos.mpr ha)), hp.2⟩

/-- Null diffeomorphism `(u₂, v₂) ↦ (X_M, T_M)` onto `rr1rmWedge a`. -/
def rr1rmDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1rmWedge a :=
  conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha) (posExpNullMap a ha)

theorem rr1rmDiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    rr1rmDiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha) (posExpNullMap a ha) := by rfl

@[simp] theorem coe_rr1rmDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rr1rmDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (a * p.2) - (-a⁻¹ * Real.exp (Real.exp (-a * p.1)))) / 2,
       (a⁻¹ * Real.exp (a * p.2) + (-a⁻¹ * Real.exp (Real.exp (-a * p.1)))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha)
    (posExpNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negNegRindlerNullMap_apply,
    coe_posExpNullMap_apply]

/-- Coordinate diffeomorphism `(t₂, x₂) ↦ (X_M, T_M)` onto `rr1rmWedge a`. -/
def rr1rmDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1rmWedge a :=
  conformalWedgeDiffeomorphTX (negNegRindlerNullMap a ha) (posExpNullMap a ha)

theorem rr1rmDiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    rr1rmDiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negNegRindlerNullMap a ha) (posExpNullMap a ha) := by rfl

/-- `RR1RM` metrics `ds² = -e^{a(v₂ - u₂) + e^{-a u₂}} du₂ dv₂` and
`ds² = e^{2 a x₂ + e^{-a(t₂ - x₂)}} (-dt₂² + dx₂²)` (`Eqs. (5.1.0.48)–(5.1.0.49)`). -/
theorem rr1rm_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (a * (p.2 - p.1) + Real.exp (-a * p.1)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negNegRindlerNullMap a ha) (posExpNullMap a ha) p w₁ w₂ =
        Real.exp (2 * a * p.2 + Real.exp (-a * (p.1 - p.2))) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negNegRindlerNullMap, deriv_coe_posExpNullMap,
      ← Real.exp_add, show Real.exp (-a * p.1) - a * p.1 + a * p.2 =
        a * (p.2 - p.1) + Real.exp (-a * p.1) by ring]
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negNegRindlerNullMap, deriv_coe_posExpNullMap,
      ← Real.exp_add, show Real.exp (-a * (p.1 - p.2)) - a * (p.1 - p.2) + a * (p.1 + p.2) =
        2 * a * p.2 + Real.exp (-a * (p.1 - p.2)) by ring]

/-- `RR1RM` is Lorentzian `(1, 1)`, causal, with Rindler-vacuum fluxes `T_{u₂u₂} = ℏ a²/(48π)` and
`T_{v₂v₂} = 0` (`Eqs. (5.1.0.53)–(5.1.0.54)`) and Minkowski-vacuum cocycle transform. -/
theorem rr1rm_spacetime_and_stress (a ℏ u₂ v₂ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negNegRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negNegRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negNegRindlerNullMap a ha) (posExpNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ)) (centralCharge ℏ)
        v₂ = 0 ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (rindler_cocycle_negExp a ℏ u₂ ha).1, (schwarzian_and_stress_idUniv ℏ v₂).2,
   (rindler_cocycle_negExp a ℏ u₂ ha).2⟩

/-! ### 3. Half-Sided Rindler-Rindler: Left Movers
(`RR1LM`, `Fig_8`, `Eqs. (5.1.0.55)–(5.1.0.61)`) -/

/-- Open Minkowski wedge `T_M - X_M < 0 ∧ T_M + X_M > a⁻¹` of `RR1LM` (`Fig_8`). -/
@[expose] def rr1lmWedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIoi a⁻¹)

theorem rr1lmWedge_def (a : ℝ) :
    rr1lmWedge a = minkowskiWedgeOpens (openIntervalIio 0) (openIntervalIoi a⁻¹) := by rfl

@[simp] theorem mem_rr1lmWedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ rr1lmWedge a ↔ p.2 - p.1 < 0 ∧ a⁻¹ < p.2 + p.1 := by
  rw [rr1lmWedge_def, mem_minkowskiWedgeOpens]; simp

theorem rr1lmWedge_subset_rightRindlerWedge {a : ℝ} (ha : 0 < a) :
    (rr1lmWedge a : Set (ℝ × ℝ)) ⊆ (rightRindlerWedge : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_rr1lmWedge_iff] at hp
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff]
  exact ⟨hp.1, (inv_pos.mpr ha).trans hp.2⟩

/-- Null diffeomorphism `(u₂, v₂) ↦ (X_M, T_M)` onto `rr1lmWedge a`. -/
def rr1lmDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1lmWedge a :=
  conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posPosRindlerNullMap a ha)

theorem rr1lmDiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    rr1lmDiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negExpNullMap a ha) (posPosRindlerNullMap a ha) := by rfl

@[simp] theorem coe_rr1lmDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rr1lmDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (Real.exp (a * p.2)) - (-a⁻¹ * Real.exp (-a * p.1))) / 2,
       (a⁻¹ * Real.exp (Real.exp (a * p.2)) + (-a⁻¹ * Real.exp (-a * p.1))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negExpNullMap a ha)
    (posPosRindlerNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negExpNullMap_apply,
    coe_posPosRindlerNullMap_apply]

/-- Coordinate diffeomorphism `(t₂, x₂) ↦ (X_M, T_M)` onto `rr1lmWedge a`. -/
def rr1lmDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1lmWedge a :=
  conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posPosRindlerNullMap a ha)

theorem rr1lmDiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    rr1lmDiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negExpNullMap a ha) (posPosRindlerNullMap a ha) := by rfl

/-- `RR1LM` metrics `ds² = -e^{e^{a v₂} - a(u₂ - v₂)} du₂ dv₂` and
`ds² = e^{e^{a(t₂ + x₂)} + 2 a x₂} (-dt₂² + dx₂²)` (`Eqs. (5.1.0.55)–(5.1.0.56)`). -/
theorem rr1lm_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negExpNullMap a ha) (posPosRindlerNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * Real.exp (Real.exp (a * p.2) - a * (p.1 - p.2)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negExpNullMap a ha) (posPosRindlerNullMap a ha) p w₁ w₂ =
        Real.exp (Real.exp (a * (p.1 + p.2)) + 2 * a * p.2) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negExpNullMap, deriv_coe_posPosRindlerNullMap,
      ← Real.exp_add, show -a * p.1 + (Real.exp (a * p.2) + a * p.2) =
        Real.exp (a * p.2) - a * (p.1 - p.2) by ring]
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negExpNullMap, deriv_coe_posPosRindlerNullMap,
      ← Real.exp_add, show -a * (p.1 - p.2) + (Real.exp (a * (p.1 + p.2)) + a * (p.1 + p.2)) =
        Real.exp (a * (p.1 + p.2)) + 2 * a * p.2 by ring]

/-- `RR1LM` is Lorentzian `(1, 1)`, causal, with Rindler-vacuum fluxes `T_{v₂v₂} = ℏ a²/(48π)` and
`T_{u₂u₂} = 0` (`Eqs. (5.1.0.60)–(5.1.0.61)`) and Minkowski-vacuum cocycle transform. -/
theorem rr1lm_spacetime_and_stress (a ℏ u₂ v₂ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negExpNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negExpNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negExpNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negExpNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (idUnivDiffeomorph s : ℝ)) (centralCharge ℏ)
        u₂ = 0 ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (schwarzian_and_stress_idUniv ℏ u₂).2, (rindler_cocycle_posExp a ℏ v₂ ha).1,
   (rindler_cocycle_posExp a ℏ v₂ ha).2⟩

/-! ### 4. Right Rindler-Rindler Spacetime (`RRR1`, `Fig_9`, `Eqs. (5.1.0.62)–(5.1.0.67)`) -/

/-- Open Minkowski wedge `T_M - X_M < -a⁻¹ ∧ T_M + X_M > a⁻¹` (`|T_M| < X_M - a⁻¹`) of
`RRR1` (`Fig_9`). -/
@[expose] def rrr1Wedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio (-a⁻¹)) (openIntervalIoi a⁻¹)

theorem rrr1Wedge_def (a : ℝ) :
    rrr1Wedge a = minkowskiWedgeOpens (openIntervalIio (-a⁻¹)) (openIntervalIoi a⁻¹) := by rfl

@[simp] theorem mem_rrr1Wedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ rrr1Wedge a ↔ p.2 - p.1 < -a⁻¹ ∧ a⁻¹ < p.2 + p.1 := by
  rw [rrr1Wedge_def, mem_minkowskiWedgeOpens]; simp

theorem mem_rrr1Wedge_abs_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ rrr1Wedge a ↔ |p.2| < p.1 - a⁻¹ := by
  rw [mem_rrr1Wedge_iff, abs_lt]
  constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

theorem rrr1Wedge_subset_rightRindlerWedge {a : ℝ} (ha : 0 < a) :
    (rrr1Wedge a : Set (ℝ × ℝ)) ⊆ (rightRindlerWedge : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_rrr1Wedge_iff] at hp
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff]
  exact ⟨hp.1.trans (neg_lt_zero.mpr (inv_pos.mpr ha)), (inv_pos.mpr ha).trans hp.2⟩

/-- Null diffeomorphism `(u₂, v₂) ↦ (X_M, T_M)` onto `rrr1Wedge a`. -/
def rrr1DiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rrr1Wedge a :=
  conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha)

theorem rrr1DiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    rrr1DiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha) := by rfl

@[simp] theorem coe_rrr1DiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rrr1DiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (Real.exp (a * p.2)) - (-a⁻¹ * Real.exp (Real.exp (-a * p.1)))) / 2,
       (a⁻¹ * Real.exp (Real.exp (a * p.2)) + (-a⁻¹ * Real.exp (Real.exp (-a * p.1)))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha)
    (posPosRindlerNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negNegRindlerNullMap_apply,
    coe_posPosRindlerNullMap_apply]

/-- Coordinate diffeomorphism `(t₂, x₂) ↦ (X_M, T_M)` onto `rrr1Wedge a`. -/
def rrr1DiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rrr1Wedge a :=
  conformalWedgeDiffeomorphTX (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha)

theorem rrr1DiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    rrr1DiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha) := by rfl

/-- `RRR1` metrics `ds² = -e^{e^{a v₂} + e^{-a u₂}} e^{-a u₂} e^{a v₂} du₂ dv₂` and
`ds² = -e^{2 a x₂ + e^{a(t₂ + x₂)} + e^{-a(t₂ - x₂)}} (dt₂² - dx₂²)`
(`Eqs. (5.1.0.64)–(5.1.0.65)`). -/
theorem rrr1_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * (Real.exp (Real.exp (a * p.2) + Real.exp (-a * p.1)) *
            Real.exp (-a * p.1) * Real.exp (a * p.2)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha) p w₁ w₂ =
        Real.exp (2 * a * p.2 + Real.exp (a * (p.1 + p.2)) + Real.exp (-a * (p.1 - p.2))) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negNegRindlerNullMap,
      deriv_coe_posPosRindlerNullMap, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negNegRindlerNullMap,
      deriv_coe_posPosRindlerNullMap, ← Real.exp_add]
    congr 2; ring_nf

/-- `RRR1` is Lorentzian `(1, 1)`, causal, with Rindler-vacuum fluxes `T_{u₂u₂} = T_{v₂v₂} =
ℏ a²/(48π)` and Unruh temperature `T = a / (2π)` (`Eqs. (5.1.0.66)–(5.1.0.67)`). -/
theorem rrr1_spacetime_and_stress (a ℏ u₂ v₂ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negNegRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   unruhTemperature_apply a, (rindler_cocycle_negExp a ℏ u₂ ha).1,
   (rindler_cocycle_posExp a ℏ v₂ ha).1, (rindler_cocycle_negExp a ℏ u₂ ha).2,
   (rindler_cocycle_posExp a ℏ v₂ ha).2⟩

/-! ### 5. Left Rindler-Rindler Diamond (`LRR1`, `Fig_10`, `Eqs. (5.1.0.68)–(5.1.0.74)`) -/

/-- Open Minkowski causal diamond `-a⁻¹ < T_M - X_M < 0 ∧ 0 < T_M + X_M < a⁻¹` of `LRR1`
(`Fig_10`). -/
@[expose] def lrr1Wedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIoo (-a⁻¹) 0) (openIntervalIoo 0 a⁻¹)

theorem lrr1Wedge_def (a : ℝ) :
    lrr1Wedge a = minkowskiWedgeOpens (openIntervalIoo (-a⁻¹) 0) (openIntervalIoo 0 a⁻¹) := by rfl

@[simp] theorem mem_lrr1Wedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ lrr1Wedge a ↔ (-a⁻¹ < p.2 - p.1 ∧ p.2 - p.1 < 0) ∧ (0 < p.2 + p.1 ∧ p.2 + p.1 < a⁻¹) := by
  rw [lrr1Wedge_def, mem_minkowskiWedgeOpens]; simp

theorem lrr1Wedge_subset_rightRindlerWedge (a : ℝ) :
    (lrr1Wedge a : Set (ℝ × ℝ)) ⊆ (rightRindlerWedge : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_lrr1Wedge_iff] at hp
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff]
  exact ⟨hp.1.2, hp.2.1⟩

/-- Null diffeomorphism `(u₂, v₂) ↦ (X_M, T_M)` onto `lrr1Wedge a`. -/
def lrr1DiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ lrr1Wedge a :=
  conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)

theorem lrr1DiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    lrr1DiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha) := by rfl

@[simp] theorem coe_lrr1DiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (lrr1DiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (-Real.exp (-a * p.2)) - (-a⁻¹ * Real.exp (-Real.exp (a * p.1)))) / 2,
       (a⁻¹ * Real.exp (-Real.exp (-a * p.2)) + (-a⁻¹ * Real.exp (-Real.exp (a * p.1)))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha)
    (posNegRindlerNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negPosRindlerNullMap_apply,
    coe_posNegRindlerNullMap_apply]

/-- Coordinate diffeomorphism `(t₂, x₂) ↦ (X_M, T_M)` onto `lrr1Wedge a`. -/
def lrr1DiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ lrr1Wedge a :=
  conformalWedgeDiffeomorphTX (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)

theorem lrr1DiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    lrr1DiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha) := by rfl

/-- `LRR1` diamond metrics `ds² = -e^{-(e^{-a v₂} + e^{a u₂})} e^{a u₂} e^{-a v₂} du₂ dv₂` and
`ds² = -e^{-2 a x₂ - e^{a(t₂ - x₂)} - e^{-a(t₂ + x₂)}} (dt₂² - dx₂²)`
(`Eqs. (5.1.0.70)–(5.1.0.71)`, `(6.1.0.18)`). -/
theorem lrr1_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * (Real.exp (-(Real.exp (-a * p.2) + Real.exp (a * p.1))) *
            Real.exp (a * p.1) * Real.exp (-a * p.2)) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ =
        Real.exp (-2 * a * p.2 - Real.exp (a * (p.1 - p.2)) - Real.exp (-a * (p.1 + p.2))) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negPosRindlerNullMap,
      deriv_coe_posNegRindlerNullMap, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negPosRindlerNullMap,
      deriv_coe_posNegRindlerNullMap, ← Real.exp_add]
    congr 2; ring_nf

/-- `LRR1` is Lorentzian `(1, 1)`, causal, with Rindler-vacuum fluxes `T_{u₂u₂} = T_{v₂v₂} =
ℏ a²/(48π)` and Unruh temperature `T = a / (2π)` (`Eqs. (5.1.0.72)–(5.1.0.74)`). -/
theorem lrr1_spacetime_and_stress (a ℏ u₂ v₂ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negPosRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      unruhTemperature a = a / (2 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   unruhTemperature_apply a, (rindler_cocycle_negCompPos a ℏ u₂ ha).1,
   (rindler_cocycle_posCompNeg a ℏ v₂ ha).1, (rindler_cocycle_negCompPos a ℏ u₂ ha).2,
   (rindler_cocycle_posCompNeg a ℏ v₂ ha).2⟩

/-- `rrr1Wedge a` and `lrr1Wedge a` are disjoint inside Minkowski space. -/
theorem disjoint_rrr1Wedge_lrr1Wedge (a : ℝ) :
    Disjoint (rrr1Wedge a : Set (ℝ × ℝ)) (lrr1Wedge a : Set (ℝ × ℝ)) := by
  rw [Set.disjoint_left]; intro p hpR hpL
  rw [SetLike.mem_coe, mem_rrr1Wedge_iff] at hpR
  rw [SetLike.mem_coe, mem_lrr1Wedge_iff] at hpL
  linarith

/-- Causal disconnection between `rrr1Wedge a` and the diamond `lrr1Wedge a` (`Sec. VI.4`). -/
theorem causal_disconnection_rrr1_lrr1 (a : ℝ) :
    ∀ p ∈ rrr1Wedge a, ∀ q ∈ lrr1Wedge a,
      ¬ TauCeti.Manifold.CausalLe TauCeti.Manifold.minkowskiTimeOrientation2 p q ∧
        ¬ TauCeti.Manifold.CausalLe TauCeti.Manifold.minkowskiTimeOrientation2 q p := by
  intro p hp q hq
  rw [mem_rrr1Wedge_iff] at hp; rw [mem_lrr1Wedge_iff] at hq
  exact ⟨fun hpq ↦ by linarith [(causalLe_minkowskiTimeOrientation2_mono hpq).2],
    fun hqp ↦ by linarith [(causalLe_minkowskiTimeOrientation2_mono hqp).1]⟩

/-! ### 6. Future Rindler-Milne Universe (`RR1FM`, `Fig_11`, `Eqs. (5.1.0.75)–(5.1.0.79)`) -/

/-- Open Minkowski wedge `-a⁻¹ < T_M - X_M < 0 ∧ T_M + X_M > a⁻¹` of `RR1FM` (`Fig_11`). -/
@[expose] def rr1fmWedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIoo (-a⁻¹) 0) (openIntervalIoi a⁻¹)

theorem rr1fmWedge_def (a : ℝ) :
    rr1fmWedge a = minkowskiWedgeOpens (openIntervalIoo (-a⁻¹) 0) (openIntervalIoi a⁻¹) := by rfl

@[simp] theorem mem_rr1fmWedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ rr1fmWedge a ↔ (-a⁻¹ < p.2 - p.1 ∧ p.2 - p.1 < 0) ∧ a⁻¹ < p.2 + p.1 := by
  rw [rr1fmWedge_def, mem_minkowskiWedgeOpens]; simp

theorem rr1fmWedge_subset_rightRindlerWedge {a : ℝ} (ha : 0 < a) :
    (rr1fmWedge a : Set (ℝ × ℝ)) ⊆ (rightRindlerWedge : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_rr1fmWedge_iff] at hp
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff]
  exact ⟨hp.1.2, (inv_pos.mpr ha).trans hp.2⟩

/-- Null diffeomorphism `(u₂, v₂) ↦ (X_M, T_M)` onto `rr1fmWedge a`. -/
def rr1fmDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1fmWedge a :=
  conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha)

theorem rr1fmDiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    rr1fmDiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha) := by rfl

@[simp] theorem coe_rr1fmDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rr1fmDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (Real.exp (a * p.2)) - (-a⁻¹ * Real.exp (-Real.exp (a * p.1)))) / 2,
       (a⁻¹ * Real.exp (Real.exp (a * p.2)) + (-a⁻¹ * Real.exp (-Real.exp (a * p.1)))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negPosRindlerNullMap a ha)
    (posPosRindlerNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negPosRindlerNullMap_apply,
    coe_posPosRindlerNullMap_apply]

/-- Coordinate diffeomorphism `(t₂, x₂) ↦ (X_M, T_M)` onto `rr1fmWedge a`. -/
def rr1fmDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1fmWedge a :=
  conformalWedgeDiffeomorphTX (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha)

theorem rr1fmDiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    rr1fmDiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha) := by rfl

/-- `RR1FM` metrics `ds² = -e^{e^{a v₂} - e^{a u₂}} e^{a(u₂ + v₂)} du₂ dv₂` and
`ds² = e^{e^{a(t₂ + x₂)} - e^{a(t₂ - x₂)}} e^{2 a t₂} (-dt₂² + dx₂²)`
(`Eqs. (5.1.0.75)–(5.1.0.76)`). -/
theorem rr1fm_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * (Real.exp (Real.exp (a * p.2) - Real.exp (a * p.1)) *
            Real.exp (a * (p.1 + p.2))) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha) p w₁ w₂ =
        Real.exp (Real.exp (a * (p.1 + p.2)) - Real.exp (a * (p.1 - p.2))) *
            Real.exp (2 * a * p.1) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negPosRindlerNullMap,
      deriv_coe_posPosRindlerNullMap, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negPosRindlerNullMap,
      deriv_coe_posPosRindlerNullMap, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf

/-- `RR1FM` is Lorentzian `(1, 1)`, causal, with Rindler-vacuum fluxes
`T_{u₂u₂} = T_{v₂v₂} = ℏ a²/(48π)` (`Eq. (5.1.0.79)`) and Minkowski-vacuum cocycles. -/
theorem rr1fm_spacetime_and_stress (a ℏ u₂ v₂ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negPosRindlerNullMap a ha) (posPosRindlerNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (posExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (posExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (posExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (rindler_cocycle_negCompPos a ℏ u₂ ha).1, (rindler_cocycle_posExp a ℏ v₂ ha).1,
   (rindler_cocycle_negCompPos a ℏ u₂ ha).2, (rindler_cocycle_posExp a ℏ v₂ ha).2⟩

/-! ### 7. Past Rindler-Milne Universe (`RR1PM`, `Fig_12`, `Eqs. (5.1.0.80)–(5.1.0.84)`) -/

/-- Open Minkowski wedge `T_M - X_M < -a⁻¹ ∧ 0 < T_M + X_M < a⁻¹` of `RR1PM` (`Fig_12`). -/
@[expose] def rr1pmWedge (a : ℝ) : Opens (ℝ × ℝ) :=
  minkowskiWedgeOpens (openIntervalIio (-a⁻¹)) (openIntervalIoo 0 a⁻¹)

theorem rr1pmWedge_def (a : ℝ) :
    rr1pmWedge a = minkowskiWedgeOpens (openIntervalIio (-a⁻¹)) (openIntervalIoo 0 a⁻¹) := by rfl

@[simp] theorem mem_rr1pmWedge_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ rr1pmWedge a ↔ p.2 - p.1 < -a⁻¹ ∧ (0 < p.2 + p.1 ∧ p.2 + p.1 < a⁻¹) := by
  rw [rr1pmWedge_def, mem_minkowskiWedgeOpens]; simp

theorem rr1pmWedge_subset_rightRindlerWedge {a : ℝ} (ha : 0 < a) :
    (rr1pmWedge a : Set (ℝ × ℝ)) ⊆ (rightRindlerWedge : Set (ℝ × ℝ)) := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_rr1pmWedge_iff] at hp
  rw [SetLike.mem_coe, mem_rightRindlerWedge_iff]
  exact ⟨hp.1.trans (neg_lt_zero.mpr (inv_pos.mpr ha)), hp.2.1⟩

/-- Null diffeomorphism `(u₂, v₂) ↦ (X_M, T_M)` onto `rr1pmWedge a`. -/
def rr1pmDiffeomorphUV (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1pmWedge a :=
  conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)

theorem rr1pmDiffeomorphUV_def (a : ℝ) (ha : 0 < a) :
    rr1pmDiffeomorphUV a ha =
      conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha) := by rfl

@[simp] theorem coe_rr1pmDiffeomorphUV_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ) :
    (rr1pmDiffeomorphUV a ha p : ℝ × ℝ) =
      ((a⁻¹ * Real.exp (-Real.exp (-a * p.2)) -
          (-a⁻¹ * Real.exp (Real.exp (-a * p.1)))) / 2,
       (a⁻¹ * Real.exp (-Real.exp (-a * p.2)) +
          (-a⁻¹ * Real.exp (Real.exp (-a * p.1)))) / 2) := by
  change (conformalWedgeDiffeomorphUV (negNegRindlerNullMap a ha)
    (posNegRindlerNullMap a ha) p : ℝ × ℝ) = _
  rw [coe_conformalWedgeDiffeomorphUV_apply, coe_negNegRindlerNullMap_apply,
    coe_posNegRindlerNullMap_apply]

/-- Coordinate diffeomorphism `(t₂, x₂) ↦ (X_M, T_M)` onto `rr1pmWedge a`. -/
def rr1pmDiffeomorphTX (a : ℝ) (ha : 0 < a) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ rr1pmWedge a :=
  conformalWedgeDiffeomorphTX (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)

theorem rr1pmDiffeomorphTX_def (a : ℝ) (ha : 0 < a) :
    rr1pmDiffeomorphTX a ha =
      conformalWedgeDiffeomorphTX (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha) := by rfl

/-- `RR1PM` metrics `ds² = -e^{e^{-a u₂} - e^{-a v₂}} e^{-a(u₂ + v₂)} du₂ dv₂` (repairing
the swapped outer exponent of `Eq. (5.1.0.80)`) and
`ds² = e^{e^{-a(t₂ - x₂)} - e^{-a(t₂ + x₂)}} e^{-2 a t₂} (-dt₂² + dx₂²)` (`Eq. (5.1.0.81)`). -/
theorem rr1pm_metrics_apply (a : ℝ) (ha : 0 < a) (p : ℝ × ℝ)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ =
        -(1 / 2 : ℝ) * (Real.exp (Real.exp (-a * p.1) - Real.exp (-a * p.2)) *
            Real.exp (-a * (p.1 + p.2))) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      conformalWedgeMetricTX (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ =
        Real.exp (Real.exp (-a * (p.1 - p.2)) - Real.exp (-a * (p.1 + p.2))) *
            Real.exp (-2 * a * p.1) *
          ((w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).2 - (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).1) := by
  refine ⟨?_, ?_⟩
  · rw [conformalWedgeMetricUV_apply, deriv_coe_negNegRindlerNullMap,
      deriv_coe_posNegRindlerNullMap, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf
  · rw [conformalWedgeMetricTX_apply, deriv_coe_negNegRindlerNullMap,
      deriv_coe_posNegRindlerNullMap, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring_nf

/-- Counterexample refuting the swapped exponent `e^{-a v₂} - e^{-a u₂}` in `Eq. (5.1.0.80)`
for the `RR1PM` null metric when `a > 0`. -/
theorem not_rr1pm_metricUV_eq_source_5_1_0_80 {a : ℝ} (ha : 0 < a) :
    let p : ℝ × ℝ := (0, 1)
    let w₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (1, 0)
    let w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (0, 1)
    conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha) p w₁ w₂ ≠
        -(1 / 2 : ℝ) * (Real.exp (Real.exp (-a * p.2) - Real.exp (-a * p.1)) *
            Real.exp (-a * (p.1 + p.2))) *
          ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) ∧
      ¬ (∀ (q : ℝ × ℝ) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q),
          conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)
              q v₁ v₂ =
            -(1 / 2 : ℝ) * (Real.exp (Real.exp (-a * q.2) - Real.exp (-a * q.1)) *
                Real.exp (-a * (q.1 + q.2))) *
              ((v₁ : ℝ × ℝ).1 * (v₂ : ℝ × ℝ).2 + (v₁ : ℝ × ℝ).2 * (v₂ : ℝ × ℝ).1)) := by
  intro p w₁ w₂
  have hne : conformalWedgeMetricUV (negNegRindlerNullMap a ha)
      (posNegRindlerNullMap a ha) p w₁ w₂ ≠
      -(1 / 2 : ℝ) * (Real.exp (Real.exp (-a * p.2) - Real.exp (-a * p.1)) *
          Real.exp (-a * (p.1 + p.2))) *
        ((w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1) := by
    rw [(rr1pm_metrics_apply a ha p w₁ w₂).1]
    intro heq
    have hmul : (w₁ : ℝ × ℝ).1 * (w₂ : ℝ × ℝ).2 + (w₁ : ℝ × ℝ).2 * (w₂ : ℝ × ℝ).1 = 1 := by
      change (1 : ℝ) * 1 + 0 * 0 = 1; norm_num
    rw [hmul, mul_one, mul_one] at heq
    dsimp only [p] at heq
    rw [mul_one] at heq
    have hc : -(1 / 2 : ℝ) * Real.exp (-a * (0 + 1)) ≠ 0 := by positivity
    have heq' : Real.exp (Real.exp (-a * 0) - Real.exp (-a)) *
        (-(1 / 2 : ℝ) * Real.exp (-a * (0 + 1))) =
        Real.exp (Real.exp (-a) - Real.exp (-a * 0)) *
          (-(1 / 2 : ℝ) * Real.exp (-a * (0 + 1))) := by
      calc
        Real.exp (Real.exp (-a * 0) - Real.exp (-a)) *
            (-(1 / 2 : ℝ) * Real.exp (-a * (0 + 1)))
          = -(1 / 2 : ℝ) * (Real.exp (Real.exp (-a * 0) - Real.exp (-a)) *
              Real.exp (-a * (0 + 1))) := by ring
        _ = -(1 / 2 : ℝ) * (Real.exp (Real.exp (-a) - Real.exp (-a * 0)) *
              Real.exp (-a * (0 + 1))) := heq
        _ = Real.exp (Real.exp (-a) - Real.exp (-a * 0)) *
            (-(1 / 2 : ℝ) * Real.exp (-a * (0 + 1))) := by ring
    have hexp : Real.exp (Real.exp (-a * 0) - Real.exp (-a)) =
        Real.exp (Real.exp (-a) - Real.exp (-a * 0)) := mul_right_cancel₀ hc heq'
    have hdiff := Real.exp_injective hexp
    have h1 : Real.exp (-a * 0) = 1 := by simp
    rw [h1] at hdiff
    have hexpa : Real.exp (-a) = 1 := by linarith
    have ha0 : -a = 0 := Real.exp_injective (by simpa using hexpa)
    linarith
  exact ⟨hne, fun hall ↦ hne (hall p w₁ w₂)⟩

/-- `RR1PM` is Lorentzian `(1, 1)`, causal, with Rindler-vacuum fluxes
`T_{u₂u₂} = T_{v₂v₂} = ℏ a²/(48π)` (`Eq. (5.1.0.84)`) and Minkowski-vacuum cocycles. -/
theorem rr1pm_spacetime_and_stress (a ℏ u₂ v₂ : ℝ) (ha : 0 < a) :
    TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationUV (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsLorentzianMetric 1
        (conformalWedgeMetricTX (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      TauCeti.Manifold.IsCausalSpacetime
        (conformalWedgeTimeOrientationTX (negNegRindlerNullMap a ha) (posNegRindlerNullMap a ha)) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        u₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0) (fun s ↦ (negExpNullMap a ha s : ℝ)) (centralCharge ℏ)
        v₂ = ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (negExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) u₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) u₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) ∧
      stressTensorTransform (fun _ ↦ 0)
          (fun s ↦ (posExpNullMap a ha (negExpNullMap a ha s : ℝ) : ℝ)) (centralCharge ℏ) v₂ =
        (deriv (fun s ↦ (negExpNullMap a ha s : ℝ)) v₂) ^ 2 * (ℏ * a ^ 2 / (48 * Real.pi)) +
          ℏ * a ^ 2 / (48 * Real.pi) :=
  ⟨isLorentzianMetric_conformalWedgeMetricUV _ _, isCausalSpacetime_conformalWedgeUV _ _,
   isLorentzianMetric_conformalWedgeMetricTX _ _, isCausalSpacetime_conformalWedgeTX _ _,
   (rindler_cocycle_negExp a ℏ u₂ ha).1, (rindler_cocycle_posCompNeg a ℏ v₂ ha).1,
   (rindler_cocycle_negExp a ℏ u₂ ha).2, (rindler_cocycle_posCompNeg a ℏ v₂ ha).2⟩

end Papers.arxiv_2607_26693

end
