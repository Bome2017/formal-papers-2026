module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space", arXiv:2605.29037,
   https://arxiv.org/abs/2605.29037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29037.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Analytical Helpers, Raw Metric, and Concrete Spherical/Hyperbolic Curves

Provides bilinear and derivative calculus helpers for `r41Inner`, `e31Inner`, `embedE31`, and
`e31Cross`, the general (pre-unit-speed) induced metric formulas, and concrete smooth unit-speed
curves on `S^2_1(1)` and `H^2(-1)` (`constCurvSphereCurve`, `geodesicSphereCurve`,
`geodesicHypCurve`, `horocycleHypCurve`).
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

/-! ### 1. Inner-Product Bilinearity & Smoothness Helpers -/

section Helpers

theorem r41Inner_zero_left (v : Fin 4 → ℝ) : r41Inner 0 v = 0 := by
  rw [r41Inner_def]; exact PseudoEuclidean.signedInner_zero_left r41Sign v
theorem r41Inner_zero_right (u : Fin 4 → ℝ) : r41Inner u 0 = 0 := by
  rw [r41Inner_def]; exact PseudoEuclidean.signedInner_zero_right r41Sign u
theorem r41Inner_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    r41Inner (u₁ + u₂) v = r41Inner u₁ v + r41Inner u₂ v := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_add_left r41Sign u₁ u₂ v
theorem r41Inner_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    r41Inner u (v₁ + v₂) = r41Inner u v₁ + r41Inner u v₂ := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_add_right r41Sign u v₁ v₂
theorem r41Inner_sub_left (u₁ u₂ v : Fin 4 → ℝ) :
    r41Inner (u₁ - u₂) v = r41Inner u₁ v - r41Inner u₂ v := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_sub_left r41Sign u₁ u₂ v
theorem r41Inner_sub_right (u v₁ v₂ : Fin 4 → ℝ) :
    r41Inner u (v₁ - v₂) = r41Inner u v₁ - r41Inner u v₂ := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_sub_right r41Sign u v₁ v₂
theorem r41Inner_neg_left (u v : Fin 4 → ℝ) : r41Inner (-u) v = -r41Inner u v := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_neg_left r41Sign u v
theorem r41Inner_neg_right (u v : Fin 4 → ℝ) : r41Inner u (-v) = -r41Inner u v := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_neg_right r41Sign u v
theorem r41Inner_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    r41Inner (c • u) v = c * r41Inner u v := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_smul_left r41Sign c u v
theorem r41Inner_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    r41Inner u (c • v) = c * r41Inner u v := by
  simp only [r41Inner_def]; exact PseudoEuclidean.signedInner_smul_right r41Sign c u v

theorem e31Inner_zero_left (v : Fin 3 → ℝ) : e31Inner 0 v = 0 := by
  rw [e31Inner_def]; exact PseudoEuclidean.signedInner_zero_left e31Sign v
theorem e31Inner_zero_right (u : Fin 3 → ℝ) : e31Inner u 0 = 0 := by
  rw [e31Inner_def]; exact PseudoEuclidean.signedInner_zero_right e31Sign u
theorem e31Inner_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    e31Inner (u₁ + u₂) v = e31Inner u₁ v + e31Inner u₂ v := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_add_left e31Sign u₁ u₂ v
theorem e31Inner_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    e31Inner u (v₁ + v₂) = e31Inner u v₁ + e31Inner u v₂ := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_add_right e31Sign u v₁ v₂
theorem e31Inner_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    e31Inner (u₁ - u₂) v = e31Inner u₁ v - e31Inner u₂ v := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_sub_left e31Sign u₁ u₂ v
theorem e31Inner_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    e31Inner u (v₁ - v₂) = e31Inner u v₁ - e31Inner u v₂ := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_sub_right e31Sign u v₁ v₂
theorem e31Inner_neg_left (u v : Fin 3 → ℝ) : e31Inner (-u) v = -e31Inner u v := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_neg_left e31Sign u v
theorem e31Inner_neg_right (u v : Fin 3 → ℝ) : e31Inner u (-v) = -e31Inner u v := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_neg_right e31Sign u v
theorem e31Inner_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    e31Inner (c • u) v = c * e31Inner u v := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_smul_left e31Sign c u v
theorem e31Inner_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    e31Inner u (c • v) = c * e31Inner u v := by
  simp only [e31Inner_def]; exact PseudoEuclidean.signedInner_smul_right e31Sign c u v

theorem hasDerivAt_embedE31 {c : ℝ → Fin 3 → ℝ} {c' : Fin 3 → ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ embedE31 (c s)) (embedE31 c') t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  cases i using Fin.cases with
  | zero => simp only [embedE31_zero_coord]; exact hasDerivAt_const t 0
  | succ j => simp only [embedE31_succ_coord]; exact hasDerivAt_pi.mp hc j

theorem hasDerivAt_e31Cross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ e31Cross (u s) (v s)) (e31Cross u' (v t) + e31Cross (u t) v') t := by
  have hu' := hasDerivAt_pi.mp hu
  have hv' := hasDerivAt_pi.mp hv
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s ↦ e31Cross (u s) (v s) 0) ((e31Cross u' (v t) + e31Cross (u t) v') 0) t
    simp only [e31Cross_zero, Pi.add_apply]
    exact (((hu' 1).fun_mul (hv' 2)).fun_sub ((hu' 2).fun_mul (hv' 1))).congr_deriv (by ring)
  · change HasDerivAt (fun s ↦ e31Cross (u s) (v s) 1) ((e31Cross u' (v t) + e31Cross (u t) v') 1) t
    simp only [e31Cross_one, Pi.add_apply]
    exact (((hu' 2).fun_mul (hv' 0)).fun_sub ((hu' 0).fun_mul (hv' 2))).congr_deriv (by ring)
  · change HasDerivAt (fun s ↦ e31Cross (u s) (v s) 2) ((e31Cross u' (v t) + e31Cross (u t) v') 2) t
    simp only [e31Cross_two, Pi.add_apply]
    exact ((((hu' 0).fun_mul (hv' 1)).fun_sub ((hu' 1).fun_mul (hv' 0))).fun_neg).congr_deriv
      (by ring)

theorem contDiffOn_deriv_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {φ : ℝ → E} (hφ : ContDiffOn ℝ ⊤ φ I) :
    ContDiffOn ℝ ⊤ (deriv φ) I := by
  have hf : ContDiffOn ℝ ⊤ (fderiv ℝ φ) I := hφ.fderiv_of_isOpen hI (by simp)
  change ContDiffOn ℝ ⊤ (fun x ↦ fderiv ℝ φ x (1 : ℝ)) I
  exact hf.clm_apply (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)) I)

theorem differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) {φ : ℝ → E} (hφ : ContDiffOn ℝ ⊤ φ I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ φ t :=
  (hφ.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)

theorem hasDerivAt_const_smul_add {f g : ℝ → ℝ} {v₀ w₀ : Fin 4 → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    HasDerivAt (fun s ↦ f s • v₀ + g s • w₀) (deriv f u • v₀ + deriv g u • w₀) u :=
  (hf.hasDerivAt.smul_const v₀).add (hg.hasDerivAt.smul_const w₀)

end Helpers

/-! ### 2. Raw Metric Formula (Prior to Unit-Speed Specialization) -/

section RawMetric

/-- Raw metric coefficients `E = ε_l f'² + g'²`, `F = 0`, `G = -ε_l f²` for
`z(u, v) = f(u) l(v) + g(u) e₁` along a unit-speed spherical curve `l`. -/
theorem raw_meridian_metric {f g : ℝ → ℝ} {l : ℝ → Fin 3 → ℝ} {u v εl : ℝ}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) (hl : DifferentiableAt ℝ l v)
    (hl_norm : e31Inner (l v) (l v) = εl)
    (hl_orth : e31Inner (l v) (deriv l v) = 0)
    (hl'_norm : e31Inner (deriv l v) (deriv l v) = -εl) :
    let z : ℝ → ℝ → Fin 4 → ℝ := fun s t ↦ f s • embedE31 (l t) + g s • stdE1
    r41Inner (partialU z u v) (partialU z u v) = εl * deriv f u ^ 2 + deriv g u ^ 2 ∧
      r41Inner (partialU z u v) (partialV z u v) = 0 ∧
      r41Inner (partialV z u v) (partialV z u v) = -εl * f u ^ 2 := by
  intro z
  have hzu : partialU z u v = deriv f u • embedE31 (l v) + deriv g u • stdE1 := by
    rw [partialU_def]
    exact (hasDerivAt_const_smul_add hf hg).deriv
  have hzv : partialV z u v = f u • embedE31 (deriv l v) := by
    rw [partialV_def]
    exact (((hasDerivAt_embedE31 hl.hasDerivAt).const_smul (f u)).add_const (g u • stdE1)).deriv
  rw [hzu, hzv]
  refine ⟨?_, ?_, ?_⟩
  · rw [r41Inner_add_left, r41Inner_add_right, r41Inner_add_right,
      r41Inner_smul_left, r41Inner_smul_right, r41Inner_smul_left, r41Inner_smul_right,
      r41Inner_smul_left, r41Inner_smul_right, r41Inner_smul_left, r41Inner_smul_right,
      r41Inner_embedE31, r41Inner_embedE31_stdE1, r41Inner_stdE1_embedE31,
      r41Inner_stdE1_self, hl_norm]
    ring
  · rw [r41Inner_add_left, r41Inner_smul_left, r41Inner_smul_right,
      r41Inner_smul_left, r41Inner_smul_right, r41Inner_embedE31, r41Inner_stdE1_embedE31,
      hl_orth]
    ring
  · rw [r41Inner_smul_left, r41Inner_smul_right, r41Inner_embedE31, hl'_norm]
    ring

end RawMetric

/-! ### 3. Concrete Curves on `S^2_1(1)` and `H^2(-1)` -/

section ConcreteCurves

/-- Smooth unit-speed timelike curve on `deSitter2` with constant curvature `κ ≡ c`. -/
noncomputable def constCurvSphereCurve (c v : ℝ) : Fin 3 → ℝ :=
  let ω := Real.sqrt (1 + c ^ 2)
  ![ω⁻¹ * Real.cosh (ω * v), c * ω⁻¹, ω⁻¹ * Real.sinh (ω * v)]

@[simp] theorem constCurvSphereCurve_zero (c v : ℝ) :
    constCurvSphereCurve c v 0 = (Real.sqrt (1 + c ^ 2))⁻¹ *
      Real.cosh (Real.sqrt (1 + c ^ 2) * v) := by
  rfl

@[simp] theorem constCurvSphereCurve_one (c v : ℝ) :
    constCurvSphereCurve c v 1 = c * (Real.sqrt (1 + c ^ 2))⁻¹ := by
  rfl

@[simp] theorem constCurvSphereCurve_two (c v : ℝ) :
    constCurvSphereCurve c v 2 = (Real.sqrt (1 + c ^ 2))⁻¹ *
      Real.sinh (Real.sqrt (1 + c ^ 2) * v) := by
  rfl

/-- Geodesic curve `constCurvSphereCurve 0 v = ![cosh v, 0, sinh v]` (`κ ≡ 0`) on `deSitter2`. -/
noncomputable def geodesicSphereCurve (v : ℝ) : Fin 3 → ℝ := constCurvSphereCurve 0 v

theorem geodesicSphereCurve_eq (v : ℝ) :
    geodesicSphereCurve v = ![Real.cosh v, 0, Real.sinh v] := by
  simp [geodesicSphereCurve, constCurvSphereCurve]

theorem contDiff_constCurvSphereCurve (c : ℝ) : ContDiff ℝ ⊤ (constCurvSphereCurve c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const
  · exact contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))

theorem constCurvSphereCurve_mem_deSitter2 (c v : ℝ) :
    constCurvSphereCurve c v ∈ deSitter2 := by
  have hω : 0 < 1 + c ^ 2 := by positivity
  have hsq : Real.sqrt (1 + c ^ 2) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hω.le
  rw [mem_deSitter2_iff, e31Inner_apply]
  simp only [constCurvSphereCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hch := Real.cosh_sq_sub_sinh_sq (Real.sqrt (1 + c ^ 2) * v)
  have hne : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  calc
    (Real.sqrt (1 + c ^ 2))⁻¹ * Real.cosh (Real.sqrt (1 + c ^ 2) * v) *
        ((Real.sqrt (1 + c ^ 2))⁻¹ * Real.cosh (Real.sqrt (1 + c ^ 2) * v)) +
      c * (Real.sqrt (1 + c ^ 2))⁻¹ * (c * (Real.sqrt (1 + c ^ 2))⁻¹) -
      (Real.sqrt (1 + c ^ 2))⁻¹ * Real.sinh (Real.sqrt (1 + c ^ 2) * v) *
        ((Real.sqrt (1 + c ^ 2))⁻¹ * Real.sinh (Real.sqrt (1 + c ^ 2) * v))
      = (Real.sqrt (1 + c ^ 2) ^ 2)⁻¹ *
          ((Real.cosh (Real.sqrt (1 + c ^ 2) * v) ^ 2 -
            Real.sinh (Real.sqrt (1 + c ^ 2) * v) ^ 2) + c ^ 2) := by ring
    _ = (1 + c ^ 2)⁻¹ * (1 + c ^ 2) := by rw [hsq, hch]
    _ = 1 := inv_mul_cancel₀ hω.ne'

theorem hasDerivAt_constCurvSphereCurve (c v : ℝ) :
    HasDerivAt (constCurvSphereCurve c)
      ![Real.sinh (Real.sqrt (1 + c ^ 2) * v), 0, Real.cosh (Real.sqrt (1 + c ^ 2) * v)] v := by
  let ω := Real.sqrt (1 + c ^ 2)
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hωmul : ω⁻¹ * ω = 1 := inv_mul_cancel₀ hωpos.ne'
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · have hd := ((Real.hasDerivAt_cosh (ω * v)).comp v
      ((hasDerivAt_id v).const_mul ω)).const_mul ω⁻¹
    exact hd.congr_deriv (by
      change ω⁻¹ * (Real.sinh (ω * v) * (ω * 1)) = Real.sinh (ω * v)
      rw [mul_one, mul_left_comm, inv_mul_cancel₀ hωpos.ne', mul_one])
  · exact hasDerivAt_const v (c * ω⁻¹)
  · have hd := ((Real.hasDerivAt_sinh (ω * v)).comp v
      ((hasDerivAt_id v).const_mul ω)).const_mul ω⁻¹
    exact hd.congr_deriv (by
      change ω⁻¹ * (Real.cosh (ω * v) * (ω * 1)) = Real.cosh (ω * v)
      rw [mul_one, mul_left_comm, inv_mul_cancel₀ hωpos.ne', mul_one])

theorem deriv_constCurvSphereCurve (c v : ℝ) :
    deriv (constCurvSphereCurve c) v =
      ![Real.sinh (Real.sqrt (1 + c ^ 2) * v), 0, Real.cosh (Real.sqrt (1 + c ^ 2) * v)] :=
  (hasDerivAt_constCurvSphereCurve c v).deriv

theorem unitTimelike_constCurvSphereCurve (c v : ℝ) :
    e31Inner (deriv (constCurvSphereCurve c) v) (deriv (constCurvSphereCurve c) v) = -1 := by
  rw [deriv_constCurvSphereCurve, e31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
  linear_combination -Real.cosh_sq_sub_sinh_sq (Real.sqrt (1 + c ^ 2) * v)

/-- Geodesic spacelike curve `l(v) = ![sinh v, 0, cosh v]` (`κ ≡ 0`) on `hyperbolic2`. -/
noncomputable def geodesicHypCurve (v : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh v, 0, Real.cosh v]

theorem geodesicHypCurve_def (v : ℝ) :
    geodesicHypCurve v = ![Real.sinh v, 0, Real.cosh v] := by rfl
@[simp] theorem geodesicHypCurve_zero (v : ℝ) : geodesicHypCurve v 0 = Real.sinh v := by rfl
@[simp] theorem geodesicHypCurve_one (v : ℝ) : geodesicHypCurve v 1 = 0 := by rfl
@[simp] theorem geodesicHypCurve_two (v : ℝ) : geodesicHypCurve v 2 = Real.cosh v := by rfl

theorem contDiff_geodesicHypCurve : ContDiff ℝ ⊤ geodesicHypCurve := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Real.contDiff_sinh
  · exact contDiff_const
  · exact Real.contDiff_cosh

theorem geodesicHypCurve_mem_hyperbolic2 (v : ℝ) :
    geodesicHypCurve v ∈ hyperbolic2 := by
  rw [mem_hyperbolic2_iff, e31Inner_apply]
  simp only [geodesicHypCurve_zero, geodesicHypCurve_one, geodesicHypCurve_two,
    mul_zero, add_zero]
  exact ⟨by linear_combination -Real.cosh_sq_sub_sinh_sq v, Real.cosh_pos v⟩

theorem deriv_geodesicHypCurve (v : ℝ) :
    deriv geodesicHypCurve v = ![Real.cosh v, 0, Real.sinh v] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact Real.hasDerivAt_sinh v
  · exact hasDerivAt_const v 0
  · exact Real.hasDerivAt_cosh v

theorem unitSpacelike_geodesicHypCurve (v : ℝ) :
    e31Inner (deriv geodesicHypCurve v) (deriv geodesicHypCurve v) = 1 := by
  rw [deriv_geodesicHypCurve, e31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
  linear_combination Real.cosh_sq_sub_sinh_sq v

/-- Horocycle spacelike curve `l(v) = ![v, v² / 2, 1 + v² / 2]` (`κ ≡ 1`) on `hyperbolic2`. -/
noncomputable def horocycleHypCurve (v : ℝ) : Fin 3 → ℝ :=
  ![v, v ^ 2 / 2, 1 + v ^ 2 / 2]

theorem horocycleHypCurve_def (v : ℝ) :
    horocycleHypCurve v = ![v, v ^ 2 / 2, 1 + v ^ 2 / 2] := by rfl
@[simp] theorem horocycleHypCurve_zero (v : ℝ) : horocycleHypCurve v 0 = v := by rfl
@[simp] theorem horocycleHypCurve_one (v : ℝ) : horocycleHypCurve v 1 = v ^ 2 / 2 := by rfl
@[simp] theorem horocycleHypCurve_two (v : ℝ) : horocycleHypCurve v 2 = 1 + v ^ 2 / 2 := by rfl

theorem contDiff_horocycleHypCurve : ContDiff ℝ ⊤ horocycleHypCurve := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_id
  · exact (contDiff_id.pow 2).div_const 2
  · exact contDiff_const.add ((contDiff_id.pow 2).div_const 2)

theorem horocycleHypCurve_mem_hyperbolic2 (v : ℝ) :
    horocycleHypCurve v ∈ hyperbolic2 := by
  rw [mem_hyperbolic2_iff, e31Inner_apply]
  simp only [horocycleHypCurve_zero, horocycleHypCurve_one, horocycleHypCurve_two]
  exact ⟨by ring, by positivity⟩

theorem deriv_horocycleHypCurve (v : ℝ) :
    deriv horocycleHypCurve v = ![1, v, v] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_id v
  · exact ((hasDerivAt_pow 2 v).div_const (2 : ℝ)).congr_deriv (by norm_num)
  · exact (((hasDerivAt_pow 2 v).div_const (2 : ℝ)).const_add (1 : ℝ)).congr_deriv
      (by norm_num)

theorem unitSpacelike_horocycleHypCurve (v : ℝ) :
    e31Inner (deriv horocycleHypCurve v) (deriv horocycleHypCurve v) = 1 := by
  rw [deriv_horocycleHypCurve, e31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end ConcreteCurves

end Papers.arxiv_2605_29037
