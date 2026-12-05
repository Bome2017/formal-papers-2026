module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Liu, Kaushik Bhattacharya, "Local
   growth laws determine global shape of molluscan shells", arXiv:2604.21988 (v1),
   https://arxiv.org/abs/2604.21988. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21988.DarbouxSurface

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Counterexamples for Source Discrepancies

This module constructs concrete, regular differential-geometric and analytic counterexamples
demonstrating three typographical/algebraic discrepancies in Huan Liu and Kaushik Bhattacharya,
*Local growth laws determine global shape of molluscan shells* (`arXiv:2604.21988v1`):

1. **Reciprocal basis formula (`shell.tex:701–702`, eq. 16)**:
   `obliquePlaneParam` (`σ(t, x) = (t + x, x, 0)`, coordinate angle `θ = π / 4`) shows that
   the swapped expression `-(v sin θ)⁻¹ ê₁^⊥` is orthogonal to `e₁` (`⟪e₁, ·⟫ = 0 ≠ 1`), whereas
   the true dual vector `e¹ = -(v sin θ)⁻¹ ê₂^⊥` satisfies `⟪e₁, e¹⟫ = 1`.
2. **Christoffel symbols `Γ¹₂₂` and `Γ²₂₂` (`shell.tex:738`, eq. 21)**:
   `polarAnnulusParam` (`σ(t, x) = ((1 + t) cos x, (1 + t) sin x, 0)` at `(0, 0)`, where
   `v = 1`, `u = 1`, `u_x = 0`, `θ = π / 2`, `κ_{g2} = 1`) yields `Γ¹₂₂ = -1` and `Γ²₂₂ = 0`,
   whereas eq. (21) evaluates to `0` and `-1`.
3. **Global boundedness of the coupling tensor `M₁` (`shell.tex:865–870`, eqs. 43–44)**:
   `counterW2` and `counterDW1` are smooth `2π`-periodic fields vanishing at `t = 0` with
   `w₂_{,t}(t, ·) ≠ 0` for `t ∈ (0, 1)`, yet at `x = 0` one has `w₂_{,t}(t, 0) = 0` while
   `δw₁_{,t}(t, 0) ≠ 0`, obstructing any matrix `M₁` with `δw₁_{,t} = M₁ w₂_{,t}` at `(t, 0)`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open InnerProductGeometry Matrix ParametricSurface Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2604_21988

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Counterexample for eq. (16) (reciprocal tangent basis) -/

section Erratum1

/-- Affine oblique coordinate chart `σ(t, x) = (t + x, x, 0)` on the horizontal plane,
having coordinate angle `θ = π / 4`. -/
def obliquePlaneParam (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![p 0 + p 1, p 1, 0]

theorem obliquePlaneParam_def (p : ℝ²) :
    obliquePlaneParam p = WithLp.toLp 2 ![p 0 + p 1, p 1, 0] := by
  unfold obliquePlaneParam; rfl

private lemma fderiv_obliquePlaneParam (q : ℝ²) :
    fderiv ℝ obliquePlaneParam q =
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (0 : Fin 3) 1)) +
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (1 : Fin 3) 1)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : obliquePlaneParam = fun p ↦
      (P0 p + P1 p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext p; ext k; fin_cases k <;> simp [obliquePlaneParam_def, P0, P1]
  have h0 := (P0.hasFDerivAt (x := q)).fun_add (P1.hasFDerivAt (x := q))
  have h0' := h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [hfun, (h0'.fun_add h1).fderiv]

private lemma paramTangent_obliquePlaneParam (q : ℝ²) (i : Fin 2) :
    paramTangent obliquePlaneParam q i =
      if i = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [paramTangent_def, fderiv_obliquePlaneParam]
  fin_cases i <;> ext k <;> simp

private lemma normalCross_obliquePlaneParam_zero :
    normalCross obliquePlaneParam 0 = EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [normalCross_def, paramTangent_obliquePlaneParam, paramTangent_obliquePlaneParam]
  ext k; fin_cases k <;> simp [cross_apply]

/-- The oblique chart `obliquePlaneParam` is regular at `0` with coordinate angle `θ = π / 4`. -/
theorem coordAngle_obliquePlaneParam_zero :
    coordAngle obliquePlaneParam 0 = Real.pi / 4 := by
  have hv : growthSpeed obliquePlaneParam 0 = 1 := by
    simp [growthSpeed_def, paramTangent_obliquePlaneParam]
  have hu : lateralSpeed obliquePlaneParam 0 = √2 := by
    have hsq : lateralSpeed obliquePlaneParam 0 ^ 2 = 2 := by
      rw [lateralSpeed_def, paramTangent_obliquePlaneParam]
      simp only [one_ne_zero, ↓reduceIte, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, EuclideanSpace.inner_single_left, Fin.isValue]
      norm_num
    have hsqrt := congrArg Real.sqrt hsq
    rwa [lateralSpeed_def, Real.sqrt_sq (norm_nonneg _), ← lateralSpeed_def] at hsqrt
  have hdot :
      ⟪unitE1 obliquePlaneParam 0, unitE2 obliquePlaneParam 0⟫ = Real.cos (Real.pi / 4) := by
    rw [unitE1_def, unitE2_def, hv, hu, paramTangent_obliquePlaneParam,
      paramTangent_obliquePlaneParam, Real.cos_pi_div_four]
    simp only [inv_one, Fin.isValue, ↓reduceIte, one_smul, one_ne_zero, smul_add,
      inner_add_right, EuclideanSpace.inner_single_left, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, map_one, one_mul, zero_ne_one, mul_one, mul_zero, add_zero]
    rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero]
    linarith [Real.mul_self_sqrt zero_le_two]
  rw [coordAngle_def, hdot, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Counterexample to eq. (16) (`shell.tex:701–702`): on `obliquePlaneParam` at `0`, the paper's
swapped expression `-(v sin θ)⁻¹ ê₁^⊥` has inner product `0` (not `1`) with `e₁`, whereas the
true reciprocal vector `e¹ = -(v sin θ)⁻¹ ê₂^⊥` satisfies `⟪e₁, e¹⟫ = 1`. -/
theorem erratum1_reciprocal_basis_counterexample :
    normalCross obliquePlaneParam 0 ≠ 0 ∧
    ⟪paramTangent obliquePlaneParam 0 0,
      -(1 / (growthSpeed obliquePlaneParam 0 *
        Real.sin (coordAngle obliquePlaneParam 0))) •
        unitE1Perp obliquePlaneParam 0⟫ = 0 ∧
    ⟪paramTangent obliquePlaneParam 0 0,
      reciprocalTangent obliquePlaneParam 0 0⟫ = 1 ∧
    reciprocalTangent obliquePlaneParam 0 0 =
      -(1 / (growthSpeed obliquePlaneParam 0 *
        Real.sin (coordAngle obliquePlaneParam 0))) •
        unitE2Perp obliquePlaneParam 0 := by
  have hnc : normalCross obliquePlaneParam 0 ≠ 0 := by
    rw [normalCross_obliquePlaneParam_zero]
    intro h
    have h2 := congrFun (congrArg ofLp h) 2
    simp at h2
  refine ⟨hnc, ?_, ?_, reciprocalTangent_zero_eq hnc⟩
  · rw [paramTangent_zero_eq_smul hnc, real_inner_smul_left, real_inner_smul_right,
      (isRightHandedFrame3_darboux1 hnc).inner_t_n]
    ring
  · simpa using inner_paramTangent_reciprocalTangent hnc 0 0

end Erratum1

/-! ### 2. Counterexample for eq. (21) (Christoffel symbols `Γ¹₂₂` and `Γ²₂₂`) -/

section Erratum2

/-- Polar annulus chart `σ(t, x) = ((1 + t) cos x, (1 + t) sin x, 0)` around `(0, 0)`, where
`v = 1`, `u = 1`, `u_x = 0`, `θ = π / 2`, and `κ_{g2} = 1`. -/
def polarAnnulusParam (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![(1 + p 0) * Real.cos (p 1), (1 + p 0) * Real.sin (p 1), 0]

theorem polarAnnulusParam_def (p : ℝ²) :
    polarAnnulusParam p =
      WithLp.toLp 2 ![(1 + p 0) * Real.cos (p 1), (1 + p 0) * Real.sin (p 1), 0] := by
  unfold polarAnnulusParam; rfl

private lemma polarAnnulusParam_eq_sum :
    polarAnnulusParam = fun p ↦
      ((1 + PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p) *
        Real.cos (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p)) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      ((1 + PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p) *
        Real.sin (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  funext p; ext k; fin_cases k <;> simp [polarAnnulusParam_def]

private lemma contDiff_polarAnnulusParam : ContDiff ℝ (2 : ℕ) polarAnnulusParam := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [polarAnnulusParam_eq_sum]
  exact (((contDiff_const.add P0.contDiff).mul
      (Real.contDiff_cos.comp P1.contDiff)).smul contDiff_const).add
    (((contDiff_const.add P0.contDiff).mul
      (Real.contDiff_sin.comp P1.contDiff)).smul contDiff_const)

private lemma fderiv_polarAnnulusParam (q : ℝ²) :
    fderiv ℝ polarAnnulusParam q =
      ((Real.cos (q 1) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 -
          ((1 + q 0) * Real.sin (q 1)) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (0 : Fin 3) 1)) +
      ((Real.sin (q 1) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
          ((1 + q 0) * Real.cos (q 1)) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (1 : Fin 3) 1)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hr : HasFDerivAt (fun p ↦ 1 + P0 p) P0 q := by
    simpa using (hasFDerivAt_const (1 : ℝ) q).fun_add P0.hasFDerivAt
  have hcos : HasFDerivAt (fun p ↦ Real.cos (P1 p)) (-Real.sin (q 1) • P1) q :=
    (Real.hasDerivAt_cos (P1 q)).comp_hasFDerivAt q P1.hasFDerivAt
  have hsin : HasFDerivAt (fun p ↦ Real.sin (P1 p)) (Real.cos (q 1) • P1) q :=
    (Real.hasDerivAt_sin (P1 q)).comp_hasFDerivAt q P1.hasFDerivAt
  have hc0 : HasFDerivAt (fun p ↦ (1 + P0 p) * Real.cos (P1 p))
      (Real.cos (q 1) • P0 - ((1 + q 0) * Real.sin (q 1)) • P1) q := by
    convert hr.mul hcos using 1
    ext v; simp [P0, P1]; ring
  have hc1 : HasFDerivAt (fun p ↦ (1 + P0 p) * Real.sin (P1 p))
      (Real.sin (q 1) • P0 + ((1 + q 0) * Real.cos (q 1)) • P1) q := by
    convert hr.mul hsin using 1
    ext v; simp [P0, P1]; ring
  rw [polarAnnulusParam_eq_sum,
    ((hc0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
      (hc1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fderiv]

private lemma paramTangent_polarAnnulusParam (q : ℝ²) (i : Fin 2) :
    paramTangent polarAnnulusParam q i =
      if i = 0 then
        Real.cos (q 1) • EuclideanSpace.single (0 : Fin 3) 1 +
          Real.sin (q 1) • EuclideanSpace.single (1 : Fin 3) 1
      else
        (-(1 + q 0) * Real.sin (q 1)) • EuclideanSpace.single (0 : Fin 3) 1 +
          ((1 + q 0) * Real.cos (q 1)) • EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [paramTangent_def, fderiv_polarAnnulusParam]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [sub_eq_add_neg]
  ring

private lemma normalCross_polarAnnulusParam_zero :
    normalCross polarAnnulusParam 0 = EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [normalCross_def, paramTangent_polarAnnulusParam, paramTangent_polarAnnulusParam]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma lateralSpeed_polarAnnulusParam_sliceX (y : ℝ) :
    lateralSpeed polarAnnulusParam (toLp 2 ![0, y]) = 1 := by
  have hsq : lateralSpeed polarAnnulusParam (toLp 2 ![0, y]) ^ 2 = 1 := by
    rw [lateralSpeed_def, paramTangent_polarAnnulusParam]
    simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      neg_mul, one_mul, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply, Fin.isValue, zero_ne_one, map_one, mul_one, mul_zero, zero_add]
    linarith [Real.sin_sq_add_cos_sq y]
  nlinarith [norm_nonneg (paramTangent polarAnnulusParam (toLp 2 ![0, y]) 1),
    lateralSpeed_def polarAnnulusParam (toLp 2 ![0, y])]

private lemma geodesicCurv2_polarAnnulusParam_zero :
    geodesicCurv2 polarAnnulusParam 0 = 1 := by
  have hu0 : lateralSpeed polarAnnulusParam 0 = 1 := by
    simpa [show (toLp 2 ![0, 0] : ℝ²) = 0 by ext i; fin_cases i <;> simp] using
      lateralSpeed_polarAnnulusParam_sliceX 0
  have he2_slice : (fun y ↦ unitE2 polarAnnulusParam (toLp 2 ![0, y])) =
      fun y ↦ (-Real.sin y) • EuclideanSpace.single (0 : Fin 3) 1 +
        (Real.cos y) • EuclideanSpace.single (1 : Fin 3) 1 := by
    funext y
    rw [unitE2_def, lateralSpeed_polarAnnulusParam_sliceX y, paramTangent_polarAnnulusParam]
    simp
  have hd : HasDerivAt (fun y ↦ unitE2 polarAnnulusParam (toLp 2 ![0, y]))
      (-EuclideanSpace.single (0 : Fin 3) 1) 0 := by
    rw [he2_slice]
    have h0 := ((Real.hasDerivAt_sin 0).neg).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h1 := (Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    convert h0.add h1 using 1
    simp
  have hperp : unitE2Perp polarAnnulusParam 0 = -EuclideanSpace.single (0 : Fin 3) 1 := by
    rw [unitE2Perp_def, unitNormal_def, normalCross_polarAnnulusParam_zero, unitE2_def, hu0,
      paramTangent_polarAnnulusParam]
    ext k; fin_cases k <;> simp [cross_apply]
  rw [geodesicCurv2_def, PiLp.zero_apply, PiLp.zero_apply, hu0, hd.deriv, hperp]
  simp

/-- Counterexample to eq. (21) (`shell.tex:738`): on `polarAnnulusParam` at `0`, the true
Christoffel symbols are `Γ¹₂₂ = -1` and `Γ²₂₂ = 0`, whereas eq. (21) evaluates to `0` and `-1`. -/
theorem erratum2_christoffel_second_22_counterexample :
    normalCross polarAnnulusParam 0 ≠ 0 ∧
    christoffelSecond polarAnnulusParam 0 0 1 1 = -1 ∧
    -(deriv (fun y ↦ lateralSpeed polarAnnulusParam (toLp 2 ![0, y])) 0) /
      (growthSpeed polarAnnulusParam 0 ^ 2 *
        Real.sin (coordAngle polarAnnulusParam 0)) = 0 ∧
    christoffelSecond polarAnnulusParam 0 1 1 1 = 0 ∧
    (deriv (fun y ↦ lateralSpeed polarAnnulusParam (toLp 2 ![0, y])) 0 /
      (lateralSpeed polarAnnulusParam 0 * growthSpeed polarAnnulusParam 0)) *
      (Real.cos (coordAngle polarAnnulusParam 0) /
        Real.sin (coordAngle polarAnnulusParam 0)) -
      lateralSpeed polarAnnulusParam 0 * geodesicCurv2 polarAnnulusParam 0 = -1 := by
  have hnc : normalCross polarAnnulusParam 0 ≠ 0 := by
    rw [normalCross_polarAnnulusParam_zero]
    intro h
    have h2 := congrFun (congrArg ofLp h) 2
    simp at h2
  have hv : growthSpeed polarAnnulusParam 0 = 1 := by
    simp [growthSpeed_def, paramTangent_polarAnnulusParam]
  have hu : lateralSpeed polarAnnulusParam 0 = 1 := by
    simpa [show (toLp 2 ![0, 0] : ℝ²) = 0 by ext i; fin_cases i <;> simp] using
      lateralSpeed_polarAnnulusParam_sliceX 0
  have hux : deriv (fun y ↦ lateralSpeed polarAnnulusParam (toLp 2 ![0, y])) 0 = 0 := by
    have hfun : (fun y ↦ lateralSpeed polarAnnulusParam (toLp 2 ![0, y])) = fun _ ↦ 1 :=
      funext lateralSpeed_polarAnnulusParam_sliceX
    rw [hfun, deriv_const]
  have hθ : coordAngle polarAnnulusParam 0 = Real.pi / 2 := by
    rw [coordAngle_def, unitE1_def, unitE2_def, hv, hu, paramTangent_polarAnnulusParam,
      paramTangent_polarAnnulusParam]
    simp [EuclideanSpace.inner_single_left]
  have hkg2 := geodesicCurv2_polarAnnulusParam_zero
  have hγ011 := christoffelSecond_zero_one_one contDiff_polarAnnulusParam.contDiffAt hnc
  have hγ111 := christoffelSecond_one_one_one contDiff_polarAnnulusParam.contDiffAt hnc
  refine ⟨hnc, ?_, ?_, ?_, ?_⟩
  · rw [hγ011, hv, hu, hθ, hkg2]; norm_num
  · rw [hv, hux, hθ]; norm_num
  · rw [hγ111, PiLp.zero_apply, PiLp.zero_apply, hu, hux, hθ, hkg2]; norm_num
  · rw [hv, hu, hux, hθ, hkg2]; norm_num

end Erratum2

/-! ### 3. Counterexample for eqs. (43)–(44) (global boundedness of coupling tensor `M₁`) -/

section Erratum3

/-- Smooth `2π`-periodic vector field `w₂(t, x) = ((1 / 2) t² sin x, 0, 0)` vanishing at
`t = 0`. -/
def counterW2 (t x : ℝ) : ℝ³ :=
  ((1 / 2 : ℝ) * t ^ 2 * Real.sin x) • WithLp.toLp 2 ![1, 0, 0]

theorem counterW2_def (t x : ℝ) :
    counterW2 t x = ((1 / 2 : ℝ) * t ^ 2 * Real.sin x) • WithLp.toLp 2 ![1, 0, 0] := by
  unfold counterW2; rfl

/-- Smooth `2π`-periodic vector field `δw₁(t, x) = (0, (1 / 2) t² cos x, 0)` vanishing at
`t = 0`. -/
def counterDW1 (t x : ℝ) : ℝ³ :=
  ((1 / 2 : ℝ) * t ^ 2 * Real.cos x) • WithLp.toLp 2 ![0, 1, 0]

theorem counterDW1_def (t x : ℝ) :
    counterDW1 t x = ((1 / 2 : ℝ) * t ^ 2 * Real.cos x) • WithLp.toLp 2 ![0, 1, 0] := by
  unfold counterDW1; rfl

private lemma deriv_counterW2_fst (t x : ℝ) :
    deriv (fun s ↦ counterW2 s x) t = (t * Real.sin x) • WithLp.toLp 2 ![1, 0, 0] := by
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * Real.sin x) (t * Real.sin x) t := by
    convert (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (Real.sin x)) using 1
    ring
  exact (hsq.smul_const (WithLp.toLp 2 ![(1 : ℝ), 0, 0])).deriv

private lemma deriv_counterDW1_fst (t x : ℝ) :
    deriv (fun s ↦ counterDW1 s x) t = (t * Real.cos x) • WithLp.toLp 2 ![0, 1, 0] := by
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * Real.cos x) (t * Real.cos x) t := by
    convert (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (Real.cos x)) using 1
    ring
  exact (hsq.smul_const (WithLp.toLp 2 ![(0 : ℝ), 1, 0])).deriv

/-- Counterexample to global boundedness of the coupling tensor `M₁` in eqs. (43)–(44)
(`shell.tex:865–870`): `counterW2` and `counterDW1` are smooth `2π`-periodic fields vanishing at
`t = 0` with `w₂_{,t}(t, ·) ≠ 0` for `t ∈ (0, 1)`, yet at `x = 0` we have `w₂_{,t}(t, 0) = 0`
while `δw₁_{,t}(t, 0) ≠ 0`, so no matrix `M₁` satisfies `δw₁_{,t}(t, 0) = M₁ w₂_{,t}(t, 0)`. -/
theorem erratum3_coupling_tensor_blowup_counterexample :
    (∀ x : ℝ, counterW2 0 x = 0 ∧ counterDW1 0 x = 0) ∧
    (∀ t x : ℝ, counterW2 t (x + 2 * Real.pi) = counterW2 t x ∧
      counterDW1 t (x + 2 * Real.pi) = counterDW1 t x) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s ↦ counterW2 s (Real.pi / 2)) t ≠ 0 ∧
      deriv (fun s ↦ counterW2 s 0) t = 0 ∧
      deriv (fun s ↦ counterDW1 s 0) t ≠ 0 ∧
      ¬ ∃ M₁ : Matrix (Fin 3) (Fin 3) ℝ,
        WithLp.ofLp (deriv (fun s ↦ counterDW1 s 0) t) =
          M₁ *ᵥ WithLp.ofLp (deriv (fun s ↦ counterW2 s 0) t)) := by
  refine ⟨fun x ↦ ?_, fun t x ↦ ?_, fun t ht ↦ ?_⟩
  · simp [counterW2_def, counterDW1_def]
  · simp [counterW2_def, counterDW1_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have ht0 : t ≠ 0 := ht.1.ne'
    have hw2_pi2 : deriv (fun s ↦ counterW2 s (Real.pi / 2)) t ≠ 0 := by
      rw [deriv_counterW2_fst, Real.sin_pi_div_two, mul_one]
      intro h
      have h0 := congrFun (congrArg ofLp h) 0
      simp [ht0] at h0
    have hw2_zero : deriv (fun s ↦ counterW2 s 0) t = 0 := by
      simp [deriv_counterW2_fst]
    have hdw1_zero : deriv (fun s ↦ counterDW1 s 0) t ≠ 0 := by
      rw [deriv_counterDW1_fst, Real.cos_zero, mul_one]
      intro h
      have h1 := congrFun (congrArg ofLp h) 1
      simp [ht0] at h1
    refine ⟨hw2_pi2, hw2_zero, hdw1_zero, ?_⟩
    rintro ⟨M₁, hM⟩
    apply hdw1_zero
    apply WithLp.ofLp_injective
    rw [hM, hw2_zero, ofLp_zero, Matrix.mulVec_zero]

end Erratum3

end Papers.arxiv_2604_21988
