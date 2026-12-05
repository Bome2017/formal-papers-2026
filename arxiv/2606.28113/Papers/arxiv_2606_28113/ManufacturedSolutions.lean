module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie,
   "Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
   Simulations", arXiv:2606.28113 (v1), https://arxiv.org/abs/2606.28113.
   Original paper copyright (c) 2026 Yingxi Miao and Changjian Xie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_28113.Model

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5.1 Exact Manufactured Solutions and Forcing Calculus (`arXiv:2606.28113` §5.1, Fig. 5)

Formalization of the Section 5.1 exact 1D and 3D manufactured magnetization solutions, the
quartic boundary-vanishing bump polynomial `x^2 (1 - x)^2`, homogeneous Neumann boundary
conditions, forced LLG satisfaction, closed-form time derivatives and spatial Laplacians, and the
Figure 5 zero-time profile and nonzero forcing from Yingxi Miao and
Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method for Micromagnetics
Simulations* (`arXiv:2606.28113v1`).

## Main declarations

- **Bump polynomial & manufactured solutions**:
  `Papers.arxiv_2606_28113.bumpPoly`, `Papers.arxiv_2606_28113.exactSol1D`,
  `Papers.arxiv_2606_28113.exactSol3D`, `Papers.arxiv_2606_28113.manufacturedForcing`,
  `Papers.arxiv_2606_28113.vec3Norm_exactSol1D`,
  `Papers.arxiv_2606_28113.vec3Norm_exactSol3D`,
  `Papers.arxiv_2606_28113.isForcedLLGSolution_exactSol1D`,
  `Papers.arxiv_2606_28113.isForcedLLGSolution_exactSol3D`,
  `Papers.arxiv_2606_28113.manufacturedForcing_eq_paper`.
- **Smoothness & derivative identities**:
  `Papers.arxiv_2606_28113.contDiff_bumpPoly`, `Papers.arxiv_2606_28113.bumpPoly_deriv`,
  `Papers.arxiv_2606_28113.bumpPoly_deriv_zero`,
  `Papers.arxiv_2606_28113.bumpPoly_deriv_one`,
  `Papers.arxiv_2606_28113.bumpPoly_second_deriv`,
  `Papers.arxiv_2606_28113.contDiff_exactSol1D`,
  `Papers.arxiv_2606_28113.contDiff_exactSol3D`,
  `Papers.arxiv_2606_28113.deriv_exactSol1D_time`,
  `Papers.arxiv_2606_28113.deriv_exactSol3D_time`,
  `Papers.arxiv_2606_28113.exactSol1D_at_zero`,
  `Papers.arxiv_2606_28113.exactSol3D_at_zero`,
  `Papers.arxiv_2606_28113.spatialGradNormSq_angleField`,
  `Papers.arxiv_2606_28113.spatialLaplacian_exactSol1D`,
  `Papers.arxiv_2606_28113.spatialLaplacian_exactSol3D`,
  `Papers.arxiv_2606_28113.manufacturedForcing_exactSol1D_at_zero`,
  `Papers.arxiv_2606_28113.manufacturedForcing_exactSol3D_at_zero`.

## Source correspondence

Corresponds to `draft1_simulation_v1.tex`:
- Section 5.1 (, `lines 817–839`): 1D/3D exact manufactured solutions,
  bump polynomial `x²(1-x)²`, homogeneous Neumann boundary compliance, closed-form time
  derivatives and spatial Laplacians, and the forcing identity `\boldsymbol{f}_e = \partial_t
  \boldsymbol{m}_e + \boldsymbol{m}_e \times \Delta \boldsymbol{m}_e + \alpha \boldsymbol{m}_e
  \times (\boldsymbol{m}_e \times \Delta \boldsymbol{m}_e)`.
- Figure 5 (, caption `line 792`): zero-time profile `[0, 0, 1]ᵀ` with nonzero
  forcing term.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28113

/-! ### 1. Exact 1D and 3D manufactured solutions and forced LLG verification -/

section ExactSolutions

private noncomputable def euclCoordCLM {d : ℕ} (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d ↦ ℝ) j

/-- Smooth quartic boundary-vanishing bump polynomial `x^2 (1 - x)^2`. -/
def bumpPoly (x : ℝ) : ℝ := x ^ 2 * (1 - x) ^ 2

theorem bumpPoly_def (x : ℝ) : bumpPoly x = x ^ 2 * (1 - x) ^ 2 := rfl

private lemma hasDerivAt_bumpPoly (x : ℝ) :
    HasDerivAt bumpPoly (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) x := by
  have hprod := ((hasDerivAt_id x).pow 2).mul
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2)
  convert hprod using 1
  · ext y; simp [bumpPoly]
  · simp; ring

/-- Exact 1D manufactured magnetization solution
`![cos (x²(1-x)²) sin t, sin (x²(1-x)²) sin t, cos t]`. -/
noncomputable def exactSol1D (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  ![Real.cos (bumpPoly (x 0)) * Real.sin t, Real.sin (bumpPoly (x 0)) * Real.sin t, Real.cos t]

theorem exactSol1D_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    exactSol1D t x = ![Real.cos (bumpPoly (x 0)) * Real.sin t,
      Real.sin (bumpPoly (x 0)) * Real.sin t, Real.cos t] := rfl

/-- Exact 3D manufactured magnetization solution `![cos (XYZ) sin t, sin (XYZ) sin t, cos t]`
with `X = x₀²(1-x₀)²`, `Y = x₁²(1-x₁)²`, `Z = x₂²(1-x₂)²`. -/
noncomputable def exactSol3D (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![Real.cos (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.sin t,
    Real.sin (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.sin t, Real.cos t]

theorem exactSol3D_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    exactSol3D t x =
      ![Real.cos (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.sin t,
        Real.sin (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.sin t, Real.cos t] :=
  rfl

/-- Manufactured forcing term `f_e = ∂_t m_e - llgRhs α m_e (Δ m_e)` for a trajectory `m`. -/
noncomputable def manufacturedForcing {d : ℕ} (α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin 3 → ℝ :=
  deriv (fun s ↦ m s x) t - llgRhs α (m t x) (spatialLaplacian (m t) x)

theorem manufacturedForcing_def {d : ℕ} (α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    manufacturedForcing α m t x =
      deriv (fun s ↦ m s x) t - llgRhs α (m t x) (spatialLaplacian (m t) x) := rfl

/-- Unit-sphere norm preservation for `exactSol1D`. -/
theorem vec3Norm_exactSol1D (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    vec3Norm (exactSol1D t x) = 1 := by
  rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
  simp only [exactSol1D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.cos_sq_add_sin_sq (bumpPoly (x 0))
  have h2 := Real.cos_sq_add_sin_sq t
  nlinarith [sq_nonneg (Real.sin t)]

/-- Unit-sphere norm preservation for `exactSol3D`. -/
theorem vec3Norm_exactSol3D (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    vec3Norm (exactSol3D t x) = 1 := by
  rw [vec3Norm_eq_one_iff, vec3NormSq_eq_sum]
  simp only [exactSol3D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.cos_sq_add_sin_sq (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2))
  have h2 := Real.cos_sq_add_sin_sq t
  nlinarith [sq_nonneg (Real.sin t)]

private lemma hasFDerivAt_bump_coord {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ bumpPoly (euclCoordCLM j y))
      ((2 * x j * (1 - x j) ^ 2 - 2 * x j ^ 2 * (1 - x j)) • euclCoordCLM j) x :=
  (hasDerivAt_bumpPoly (euclCoordCLM j x)).comp_hasFDerivAt x (euclCoordCLM j).hasFDerivAt

private lemma hasFDerivAt_unit_angle_sol {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    {φ' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : HasFDerivAt φ φ' x) (t : ℝ) :
    HasFDerivAt
      (fun y ↦ ![Real.cos (φ y) * Real.sin t, Real.sin (φ y) * Real.sin t, Real.cos t])
      (ContinuousLinearMap.pi ![
        (Real.sin t * (-Real.sin (φ x))) • φ',
        (Real.sin t * Real.cos (φ x)) • φ',
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)]) x := by
  rw [hasFDerivAt_pi]; intro j; fin_cases j <;> dsimp
  · have hc := ((Real.hasDerivAt_cos (φ x)).comp_hasFDerivAt x hφ).mul_const (Real.sin t)
    rwa [smul_smul] at hc
  · have hs := ((Real.hasDerivAt_sin (φ x)).comp_hasFDerivAt x hφ).mul_const (Real.sin t)
    rwa [smul_smul] at hs
  · exact hasFDerivAt_const (Real.cos t) x

private lemma differentiableAt_angle_time (θ t : ℝ) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ ![Real.cos θ * Real.sin s, Real.sin θ * Real.sin s, Real.cos s]) t := by
  rw [differentiableAt_pi]; intro j; fin_cases j
  · exact (differentiableAt_const _).mul Real.differentiableAt_sin
  · exact (differentiableAt_const _).mul Real.differentiableAt_sin
  · exact Real.differentiableAt_cos

/-- `exactSol1D` satisfies homogeneous Neumann boundary conditions on `[0, 1]` and the forced
LLG equation with `manufacturedForcing`, and is non-constant in both space and time. -/
theorem isForcedLLGSolution_exactSol1D (α : ℝ) :
    (∀ t : ℝ, HasUnitCubeNeumannBC (exactSol1D t)) ∧
      IsForcedLLGSolution (unitCube 1) (Set.Icc 0 1) α
        (fun t ↦ effectiveField 1 0 0 0 (exactSol1D t))
        (manufacturedForcing α exactSol1D) exactSol1D ∧
      exactSol1D 0 0 ≠ exactSol1D (Real.pi / 2) 0 ∧
      exactSol1D (Real.pi / 2) 0 ≠ exactSol1D (Real.pi / 2) (EuclideanSpace.single 0 (1 / 2)) := by
  rw [isForcedLLGSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    rw [hasUnitCubeNeumannBC_iff]
    intro x _ i hi
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hfd := hasFDerivAt_unit_angle_sol (fun y ↦ bumpPoly (euclCoordCLM 0 y))
      (hasFDerivAt_bump_coord 0 x) t
    rw [show exactSol1D t = fun y ↦ ![Real.cos (bumpPoly (euclCoordCLM 0 y)) * Real.sin t,
      Real.sin (bumpPoly (euclCoordCLM 0 y)) * Real.sin t, Real.cos t] from rfl]
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    rcases hi with hx | hx <;> ext j <;> fin_cases j <;> simp [hx, euclCoordCLM]
  · intro t _ x _
    have heff : effectiveField 1 0 0 0 (exactSol1D t) x = spatialLaplacian (exactSol1D t) x := by
      simp [effectiveField_def]
    rw [heff, manufacturedForcing_def, add_sub_cancel]
    exact (differentiableAt_angle_time (bumpPoly (x 0)) t).hasDerivAt
  · intro h; have h2 := congr_fun h 2; simp [exactSol1D] at h2
  · intro h; have h1 := congr_fun h 1
    simp only [exactSol1D, PiLp.zero_apply, Real.sin_pi_div_two, mul_one, PiLp.single_apply,
      ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, bumpPoly] at h1
    norm_num at h1
    have hpos : 0 < Real.sin (1 / 16 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith

/-- `exactSol3D` satisfies homogeneous Neumann boundary conditions on `[0, 1]^3` and the forced
LLG equation with `manufacturedForcing`, and is non-constant in both space and time. -/
theorem isForcedLLGSolution_exactSol3D (α : ℝ) :
    (∀ t : ℝ, HasUnitCubeNeumannBC (exactSol3D t)) ∧
      IsForcedLLGSolution (unitCube 3) (Set.Icc 0 1) α
        (fun t ↦ effectiveField 1 0 0 0 (exactSol3D t))
        (manufacturedForcing α exactSol3D) exactSol3D ∧
      exactSol3D 0 0 ≠ exactSol3D (Real.pi / 2) 0 ∧
      exactSol3D (Real.pi / 2) 0 ≠
        exactSol3D (Real.pi / 2) (WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) := by
  rw [isForcedLLGSolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    rw [hasUnitCubeNeumannBC_iff]
    intro x _ i hi
    let φ (j : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) := bumpPoly (euclCoordCLM j y)
    let d (j : Fin 3) :=
      (2 * x j * (1 - x j) ^ 2 - 2 * x j ^ 2 * (1 - x j)) • euclCoordCLM (d := 3) j
    have hφ : HasFDerivAt (fun y ↦ φ 0 y * φ 1 y * φ 2 y)
        ((φ 0 x * φ 1 x) • d 2 + φ 2 x • (φ 0 x • d 1 + φ 1 x • d 0)) x :=
      ((hasFDerivAt_bump_coord 0 x).mul (hasFDerivAt_bump_coord 1 x)).mul
        (hasFDerivAt_bump_coord 2 x)
    have hfd := hasFDerivAt_unit_angle_sol (fun y ↦ φ 0 y * φ 1 y * φ 2 y) hφ t
    rw [show exactSol3D t = fun y ↦ ![Real.cos (φ 0 y * φ 1 y * φ 2 y) * Real.sin t,
      Real.sin (φ 0 y * φ 1 y * φ 2 y) * Real.sin t, Real.cos t] from rfl]
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    have hvanish : ((φ 0 x * φ 1 x) • d 2 + φ 2 x • (φ 0 x • d 1 + φ 1 x • d 0))
        (EuclideanSpace.single i 1) = 0 := by
      fin_cases i <;>
        (dsimp at hi ⊢; simp only [d, euclCoordCLM, add_apply, smul_apply, smul_eq_mul,
          PiLp.proj_apply, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
          mul_one, zero_add]; rcases hi with hx | hx <;> simp [hx])
    ext j; fin_cases j <;> dsimp
    · rw [smul_apply, hvanish, smul_zero]
    · rw [smul_apply, hvanish, smul_zero]
    · simp
  · intro t _ x _
    have heff : effectiveField 1 0 0 0 (exactSol3D t) x = spatialLaplacian (exactSol3D t) x := by
      simp [effectiveField_def]
    rw [heff, manufacturedForcing_def, add_sub_cancel]
    exact (differentiableAt_angle_time
      (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) t).hasDerivAt
  · intro h; have h2 := congr_fun h 2; simp [exactSol3D] at h2
  · intro h; have h1 := congr_fun h 1
    simp only [exactSol3D, PiLp.zero_apply, Real.sin_pi_div_two, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, bumpPoly] at h1
    norm_num at h1
    have hpos : 0 < Real.sin (1 / 4096 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith

end ExactSolutions

/-! ### 2. Manufactured forcing identity and bump polynomial derivatives -/

section ForcingAndBump

/-- Expanded form of the manufactured forcing term:
`f_e = ∂_t m + m × Δm + α m × (m × Δm)`. -/
theorem manufacturedForcing_eq_paper {d : ℕ} (α : ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    manufacturedForcing α m t x =
      deriv (fun s ↦ m s x) t + (m t x ⨯₃ spatialLaplacian (m t) x) +
        α • (m t x ⨯₃ (m t x ⨯₃ spatialLaplacian (m t) x)) := by
  rw [manufacturedForcing_def, llgRhs_def]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The quartic boundary-vanishing bump polynomial `bumpPoly x = x² (1 - x)²` is `C^∞`. -/
theorem contDiff_bumpPoly : ContDiff ℝ ⊤ bumpPoly := by
  have hfun : bumpPoly = fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2 := funext bumpPoly_def
  rw [hfun]
  exact (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

/-- First derivative of `bumpPoly`: `2 x (1 - x)² - 2 x² (1 - x)`. -/
theorem bumpPoly_deriv (x : ℝ) :
    deriv bumpPoly x = 2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x) :=
  (hasDerivAt_bumpPoly x).deriv

/-- `deriv bumpPoly` vanishes at the left endpoint `x = 0`. -/
@[simp]
theorem bumpPoly_deriv_zero : deriv bumpPoly 0 = 0 := by
  rw [bumpPoly_deriv]; ring

/-- `deriv bumpPoly` vanishes at the right endpoint `x = 1`. -/
@[simp]
theorem bumpPoly_deriv_one : deriv bumpPoly 1 = 0 := by
  rw [bumpPoly_deriv]; ring

/-- Second derivative of `bumpPoly`: `iteratedDeriv 2 bumpPoly x = 2 - 12 x + 12 x²`. -/
theorem bumpPoly_second_deriv (x : ℝ) :
    iteratedDeriv 2 bumpPoly x = 2 - 12 * x + 12 * x ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv bumpPoly = fun y : ℝ ↦ 2 * y - 6 * y ^ 2 + 4 * y ^ 3 := by
    ext y; rw [bumpPoly_deriv]; ring
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * y - 6 * y ^ 2 + 4 * y ^ 3)
      (2 - 12 * x + 12 * x ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h2 : HasDerivAt (fun y : ℝ ↦ 6 * y ^ 2) (6 * (2 * x)) x := by
      have hp := ((hasDerivAt_id x).pow 2).const_mul 6
      simpa using hp
    have h3 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (4 * (3 * x ^ 2)) x := by
      have hp := ((hasDerivAt_id x).pow 3).const_mul 4
      simpa using hp
    convert (h1.sub h2).add h3 using 1
    ring
  rw [hfun, hd.deriv]

private lemma differentiable_deriv_bumpPoly : Differentiable ℝ (deriv bumpPoly) := by
  have hfun : deriv bumpPoly = fun y : ℝ ↦ 2 * y - 6 * y ^ 2 + 4 * y ^ 3 := by
    ext y; rw [bumpPoly_deriv]; ring
  rw [hfun]
  exact ((differentiable_id.const_mul 2).sub
    ((differentiable_id.pow 2).const_mul 6)).add
    ((differentiable_id.pow 3).const_mul 4)

end ForcingAndBump

/-! ### 3. Smoothness, time derivatives, and closed-form Laplacians of manufactured solutions -/

section ManufacturedCalculus

private lemma contDiff_angleTimeField {d : ℕ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ContDiff ℝ ⊤ θ) :
    ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ![Real.cos (θ p.2) * Real.sin p.1, Real.sin (θ p.2) * Real.sin p.1, Real.cos p.1]) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (Real.contDiff_cos.comp (hθ.comp contDiff_snd)).mul
      (Real.contDiff_sin.comp contDiff_fst)
  · exact (Real.contDiff_sin.comp (hθ.comp contDiff_snd)).mul
      (Real.contDiff_sin.comp contDiff_fst)
  · exact Real.contDiff_cos.comp contDiff_fst

/-- Joint `(t, x)` `C^∞` smoothness of the 1D exact manufactured solution `exactSol1D`. -/
theorem contDiff_exactSol1D : ContDiff ℝ ⊤ (Function.uncurry exactSol1D) := by
  have hfun : Function.uncurry exactSol1D = fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ![Real.cos (bumpPoly (p.2 0)) * Real.sin p.1,
        Real.sin (bumpPoly (p.2 0)) * Real.sin p.1,
        Real.cos p.1] := by
    ext p i; exact congr_fun (exactSol1D_def p.1 p.2) i
  rw [hfun]
  exact contDiff_angleTimeField (contDiff_bumpPoly.comp (euclCoordCLM (d := 1) 0).contDiff)

/-- Joint `(t, x)` `C^∞` smoothness of the 3D exact manufactured solution `exactSol3D`. -/
theorem contDiff_exactSol3D : ContDiff ℝ ⊤ (Function.uncurry exactSol3D) := by
  have hfun : Function.uncurry exactSol3D = fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ![Real.cos (bumpPoly (p.2 0) * bumpPoly (p.2 1) * bumpPoly (p.2 2)) * Real.sin p.1,
        Real.sin (bumpPoly (p.2 0) * bumpPoly (p.2 1) * bumpPoly (p.2 2)) * Real.sin p.1,
        Real.cos p.1] := by
    ext p i; exact congr_fun (exactSol3D_def p.1 p.2) i
  rw [hfun]
  have hθ : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) :=
    ((contDiff_bumpPoly.comp (euclCoordCLM (d := 3) 0).contDiff).mul
      (contDiff_bumpPoly.comp (euclCoordCLM (d := 3) 1).contDiff)).mul
      (contDiff_bumpPoly.comp (euclCoordCLM (d := 3) 2).contDiff)
  exact contDiff_angleTimeField hθ

private lemma deriv_angle_time (θ t : ℝ) :
    deriv (fun s : ℝ ↦ ![Real.cos θ * Real.sin s, Real.sin θ * Real.sin s, Real.cos s]) t =
      ![Real.cos θ * Real.cos t, Real.sin θ * Real.cos t, -Real.sin t] := by
  have hd : HasDerivAt
      (fun s : ℝ ↦ ![Real.cos θ * Real.sin s, Real.sin θ * Real.sin s, Real.cos s])
      ![Real.cos θ * Real.cos t, Real.sin θ * Real.cos t, -Real.sin t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin t).const_mul (Real.cos θ)
    · exact (Real.hasDerivAt_sin t).const_mul (Real.sin θ)
    · exact Real.hasDerivAt_cos t
  exact hd.deriv

/-- Explicit time derivative of `exactSol1D`:
`∂_t m_e = ![cos(φ) cos(t), sin(φ) cos(t), -sin(t)]`. -/
theorem deriv_exactSol1D_time (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    deriv (fun s ↦ exactSol1D s x) t =
      ![Real.cos (bumpPoly (x 0)) * Real.cos t,
        Real.sin (bumpPoly (x 0)) * Real.cos t,
        -Real.sin t] := by
  have hfun : (fun s ↦ exactSol1D s x) =
      fun s ↦ ![Real.cos (bumpPoly (x 0)) * Real.sin s,
        Real.sin (bumpPoly (x 0)) * Real.sin s, Real.cos s] :=
    funext fun s ↦ exactSol1D_def s x
  rw [hfun, deriv_angle_time]

/-- Explicit time derivative of `exactSol3D`:
`∂_t m_e = ![cos(XYZ) cos(t), sin(XYZ) cos(t), -sin(t)]`. -/
theorem deriv_exactSol3D_time (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun s ↦ exactSol3D s x) t =
      ![Real.cos (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.cos t,
        Real.sin (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.cos t,
        -Real.sin t] := by
  have hfun : (fun s ↦ exactSol3D s x) =
      fun s ↦ ![Real.cos (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.sin s,
        Real.sin (bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)) * Real.sin s, Real.cos s] :=
    funext fun s ↦ exactSol3D_def s x
  rw [hfun, deriv_angle_time]

/-- Zero-time profile of `exactSol1D` (`t = 0`): `m_e(0, x) = ![0, 0, 1]`. -/
@[simp]
theorem exactSol1D_at_zero (x : EuclideanSpace ℝ (Fin 1)) :
    exactSol1D 0 x = ![0, 0, 1] := by
  rw [exactSol1D_def]
  simp

/-- Zero-time profile of `exactSol3D` (`t = 0`): `m_e(0, x) = ![0, 0, 1]`. -/
@[simp]
theorem exactSol3D_at_zero (x : EuclideanSpace ℝ (Fin 3)) :
    exactSol3D 0 x = ![0, 0, 1] := by
  rw [exactSol3D_def]
  simp

private lemma fderiv_angle_field_single {d : ℕ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : Differentiable ℝ θ) (a b : ℝ) (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun z ↦ ![Real.cos (θ z) * a, Real.sin (θ z) * a, b]) y
        (EuclideanSpace.single i 1) =
      ![-Real.sin (θ y) * fderiv ℝ θ y (EuclideanSpace.single i 1) * a,
        Real.cos (θ y) * fderiv ℝ θ y (EuclideanSpace.single i 1) * a,
        0] := by
  have hfd : HasFDerivAt (fun z ↦ ![Real.cos (θ z) * a, Real.sin (θ z) * a, b])
      (ContinuousLinearMap.pi ![
        (a * (-Real.sin (θ y))) • fderiv ℝ θ y,
        (a * Real.cos (θ y)) • fderiv ℝ θ y,
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)]) y := by
    rw [hasFDerivAt_pi]
    intro j
    fin_cases j <;> dsimp
    · have hc := ((Real.hasDerivAt_cos (θ y)).comp_hasFDerivAt y (hθ y).hasFDerivAt).mul_const a
      rwa [smul_smul] at hc
    · have hs := ((Real.hasDerivAt_sin (θ y)).comp_hasFDerivAt y (hθ y).hasFDerivAt).mul_const a
      rwa [smul_smul] at hs
    · exact hasFDerivAt_const b y
  rw [hfd.fderiv]
  ext j
  fin_cases j <;> simp [mul_comm, mul_assoc]

/-- Squared spatial gradient norm of an angle-parameterized sphere field
`z ↦ ![cos(θ z) * a, sin(θ z) * a, b]`. -/
theorem spatialGradNormSq_angleField {d : ℕ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : Differentiable ℝ θ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradNormSq (fun z ↦ ![Real.cos (θ z) * a, Real.sin (θ z) * a, b]) x =
      a ^ 2 * ∑ i : Fin d, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 := by
  rw [spatialGradNormSq_def]
  simp_rw [fderiv_angle_field_single hθ a b x, vec3NormSq_eq_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hterm : ∀ i : Fin d,
      (-Real.sin (θ x) * fderiv ℝ θ x (EuclideanSpace.single i 1) * a) ^ 2 +
        (Real.cos (θ x) * fderiv ℝ θ x (EuclideanSpace.single i 1) * a) ^ 2 + (0 : ℝ) ^ 2 =
      a ^ 2 * (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 := fun i ↦ by
    have htrig := Real.sin_sq_add_cos_sq (θ x)
    calc (-Real.sin (θ x) * fderiv ℝ θ x (EuclideanSpace.single i 1) * a) ^ 2 +
          (Real.cos (θ x) * fderiv ℝ θ x (EuclideanSpace.single i 1) * a) ^ 2 + (0 : ℝ) ^ 2
        = (Real.sin (θ x) ^ 2 + Real.cos (θ x) ^ 2) *
            (a ^ 2 * (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2) := by ring
      _ = a ^ 2 * (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 := by rw [htrig, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma spatialLaplacian_angle_field {d : ℕ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ContDiff ℝ 2 θ) (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let D1 := fun i : Fin d ↦ fderiv ℝ θ x (EuclideanSpace.single i 1)
    let D2 := fun i : Fin d ↦
      fderiv ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
    spatialLaplacian (fun z ↦ ![Real.cos (θ z) * a, Real.sin (θ z) * a, b]) x =
      ![(-(∑ i : Fin d, (D1 i) ^ 2) * Real.cos (θ x) -
            (∑ i : Fin d, D2 i) * Real.sin (θ x)) * a,
        (-(∑ i : Fin d, (D1 i) ^ 2) * Real.sin (θ x) +
            (∑ i : Fin d, D2 i) * Real.cos (θ x)) * a,
        0] := by
  intro D1 D2
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hfderiv_cont : ContDiff ℝ 1 (fderiv ℝ θ) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ θ) Set.univ :=
      (contDiffOn_univ.mpr hθ).fderiv_of_isOpen isOpen_univ (by norm_num)
    exact contDiffOn_univ.mp h1
  have hD1_diff : ∀ i : Fin d,
      Differentiable ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single i 1)) := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
      hfderiv_cont).differentiable (by norm_num)
  rw [spatialLaplacian_def]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ ![Real.cos (θ z) * a, Real.sin (θ z) * a, b]) y
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
        ![(-(D1 i) ^ 2 * Real.cos (θ x) - D2 i * Real.sin (θ x)) * a,
          (-(D1 i) ^ 2 * Real.sin (θ x) + D2 i * Real.cos (θ x)) * a,
          0] := fun i ↦ by
    have hfn : (fun y ↦ fderiv ℝ (fun z ↦ ![Real.cos (θ z) * a, Real.sin (θ z) * a, b]) y
        (EuclideanSpace.single i 1)) =
        fun y ↦ ![-Real.sin (θ y) * fderiv ℝ θ y (EuclideanSpace.single i 1) * a,
          Real.cos (θ y) * fderiv ℝ θ y (EuclideanSpace.single i 1) * a,
          0] :=
      funext fun y ↦ fderiv_angle_field_single hθ_diff a b y i
    rw [hfn]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ θ y (EuclideanSpace.single i 1)
    have hsin : HasFDerivAt (fun y ↦ -Real.sin (θ y))
        (-((Real.cos (θ x)) • fderiv ℝ θ x)) x :=
      ((Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x (hθ_diff x).hasFDerivAt).neg
    have hcos : HasFDerivAt (fun y ↦ Real.cos (θ y))
        ((-Real.sin (θ x)) • fderiv ℝ θ x) x :=
      (Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x (hθ_diff x).hasFDerivAt
    have hg : HasFDerivAt g (fderiv ℝ g x) x := (hD1_diff i x).hasFDerivAt
    have hfd : HasFDerivAt
        (fun y ↦ ![-Real.sin (θ y) * g y * a, Real.cos (θ y) * g y * a, 0])
        (ContinuousLinearMap.pi ![
          a • ((-Real.sin (θ x)) • fderiv ℝ g x +
            g x • (-((Real.cos (θ x)) • fderiv ℝ θ x))),
          a • ((Real.cos (θ x)) • fderiv ℝ g x +
            g x • ((-Real.sin (θ x)) • fderiv ℝ θ x)),
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)]) x := by
      rw [hasFDerivAt_pi]
      intro j
      fin_cases j <;> dsimp
      · exact (hsin.mul hg).mul_const a
      · exact (hcos.mul hg).mul_const a
      · exact hasFDerivAt_const (0 : ℝ) x
    rw [hfd.fderiv]
    ext j
    fin_cases j
    · change a * (-Real.sin (θ x) * D2 i + D1 i * -(Real.cos (θ x) * D1 i)) =
        (-(D1 i) ^ 2 * Real.cos (θ x) - D2 i * Real.sin (θ x)) * a
      ring
    · change a * (Real.cos (θ x) * D2 i + D1 i * (-Real.sin (θ x) * D1 i)) =
        (-(D1 i) ^ 2 * Real.sin (θ x) + D2 i * Real.cos (θ x)) * a
      ring
    · rfl
  simp_rw [hterm]
  ext j
  fin_cases j <;> simp only [Finset.sum_apply]
  · change (∑ c : Fin d, (-D1 c ^ 2 * Real.cos (θ x) - D2 c * Real.sin (θ x)) * a) =
      ((-∑ i, D1 i ^ 2) * Real.cos (θ x) - (∑ i, D2 i) * Real.sin (θ x)) * a
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_neg_distrib]
  · change (∑ c : Fin d, (-D1 c ^ 2 * Real.sin (θ x) + D2 c * Real.cos (θ x)) * a) =
      ((-∑ i, D1 i ^ 2) * Real.sin (θ x) + (∑ i, D2 i) * Real.cos (θ x)) * a
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_neg_distrib]
  · change (∑ _ : Fin d, (0 : ℝ)) = 0
    simp

private lemma fderiv_comp_euclCoord_single {d : ℕ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ f (y j)) x (EuclideanSpace.single i 1) =
      if j = i then deriv f (x j) else 0 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ f (euclCoordCLM j y))
      (deriv f (x j) • euclCoordCLM j) x :=
    (hf (x j)).hasDerivAt.comp_hasFDerivAt x (euclCoordCLM j).hasFDerivAt
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ f (y j)) =
      fun y ↦ f (euclCoordCLM j y) from rfl, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul, euclCoordCLM, PiLp.proj_apply, PiLp.single_apply]
  split_ifs <;> simp

private lemma fderiv_prod3_single {f0 f1 f2 : ℝ → ℝ}
    (hf0 : Differentiable ℝ f0) (hf1 : Differentiable ℝ f1) (hf2 : Differentiable ℝ f2)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f0 (y 0) * f1 (y 1) * f2 (y 2)) x
        (EuclideanSpace.single i 1) =
      match i with
      | 0 => deriv f0 (x 0) * f1 (x 1) * f2 (x 2)
      | 1 => f0 (x 0) * deriv f1 (x 1) * f2 (x 2)
      | 2 => f0 (x 0) * f1 (x 1) * deriv f2 (x 2) := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f0 (euclCoordCLM 0 y))
      (deriv f0 (x 0) • euclCoordCLM 0) x :=
    (hf0 (x 0)).hasDerivAt.comp_hasFDerivAt x (euclCoordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f1 (euclCoordCLM 1 y))
      (deriv f1 (x 1) • euclCoordCLM 1) x :=
    (hf1 (x 1)).hasDerivAt.comp_hasFDerivAt x (euclCoordCLM 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f2 (euclCoordCLM 2 y))
      (deriv f2 (x 2) • euclCoordCLM 2) x :=
    (hf2 (x 2)).hasDerivAt.comp_hasFDerivAt x (euclCoordCLM 2).hasFDerivAt
  have hmul := (h0.mul h1).mul h2
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ f0 (y 0) * f1 (y 1) * f2 (y 2)) _ x at hmul
  rw [hmul.fderiv]
  fin_cases i <;>
    simp [euclCoordCLM, PiLp.proj_apply, mul_comm, mul_assoc]

/-- Explicit closed-form spatial Laplacian of the 1D manufactured solution `exactSol1D`:
`Δ m_e = ![(-φ'² cos φ - φ'' sin φ) sin t, (-φ'² sin φ + φ'' cos φ) sin t, 0]`,
where `φ = bumpPoly (x 0)`. -/
theorem spatialLaplacian_exactSol1D (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    spatialLaplacian (exactSol1D t) x =
      ![(-(deriv bumpPoly (x 0)) ^ 2 * Real.cos (bumpPoly (x 0)) -
            iteratedDeriv 2 bumpPoly (x 0) * Real.sin (bumpPoly (x 0))) * Real.sin t,
        (-(deriv bumpPoly (x 0)) ^ 2 * Real.sin (bumpPoly (x 0)) +
            iteratedDeriv 2 bumpPoly (x 0) * Real.cos (bumpPoly (x 0))) * Real.sin t,
        0] := by
  let θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ bumpPoly (y 0)
  have hθ : ContDiff ℝ 2 θ :=
    (contDiff_bumpPoly.of_le (by norm_num)).comp (euclCoordCLM (d := 1) 0).contDiff
  have hbump_diff : Differentiable ℝ bumpPoly := contDiff_bumpPoly.differentiable (by norm_num)
  have hsol : exactSol1D t = fun z ↦
      ![Real.cos (θ z) * Real.sin t, Real.sin (θ z) * Real.sin t, Real.cos t] :=
    funext fun z ↦ exactSol1D_def t z
  rw [hsol]
  have hlap := spatialLaplacian_angle_field hθ (Real.sin t) (Real.cos t) x
  have hD1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ θ y (EuclideanSpace.single 0 1) = deriv bumpPoly (y 0) := fun y ↦ by
    simpa using fderiv_comp_euclCoord_single hbump_diff 0 y 0
  have hD2 : fderiv ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 0 1) = iteratedDeriv 2 bumpPoly (x 0) := by
    simp_rw [hD1]
    rw [fderiv_comp_euclCoord_single differentiable_deriv_bumpPoly 0 x 0]
    simp [iteratedDeriv_succ]
  simpa [Fin.sum_univ_one, hD1 x, hD2] using hlap

/-- Explicit closed-form spatial Laplacian of the 3D manufactured solution `exactSol3D`:
`Δ m_e = ![(-|∇Φ|² cos Φ - ΔΦ sin Φ) sin t, (-|∇Φ|² sin Φ + ΔΦ cos Φ) sin t, 0]`,
where `Φ = X Y Z` and `ΔΦ = X'' Y Z + X Y'' Z + X Y Z''`. -/
theorem spatialLaplacian_exactSol3D (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let X := bumpPoly (x 0)
    let Y := bumpPoly (x 1)
    let Z := bumpPoly (x 2)
    let X' := deriv bumpPoly (x 0)
    let Y' := deriv bumpPoly (x 1)
    let Z' := deriv bumpPoly (x 2)
    let X'' := iteratedDeriv 2 bumpPoly (x 0)
    let Y'' := iteratedDeriv 2 bumpPoly (x 1)
    let Z'' := iteratedDeriv 2 bumpPoly (x 2)
    let Φ := X * Y * Z
    let gradSq := (X' * Y * Z) ^ 2 + (X * Y' * Z) ^ 2 + (X * Y * Z') ^ 2
    let lapΦ := X'' * Y * Z + X * Y'' * Z + X * Y * Z''
    spatialLaplacian (exactSol3D t) x =
      ![(-gradSq * Real.cos Φ - lapΦ * Real.sin Φ) * Real.sin t,
        (-gradSq * Real.sin Φ + lapΦ * Real.cos Φ) * Real.sin t,
        0] := by
  intro X Y Z X' Y' Z' X'' Y'' Z'' Φ gradSq lapΦ
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ bumpPoly (y 0) * bumpPoly (y 1) * bumpPoly (y 2)
  have hb : ContDiff ℝ 2 bumpPoly := contDiff_bumpPoly.of_le (by norm_num)
  have hθ : ContDiff ℝ 2 θ :=
    ((hb.comp (euclCoordCLM (d := 3) 0).contDiff).mul
      (hb.comp (euclCoordCLM (d := 3) 1).contDiff)).mul
      (hb.comp (euclCoordCLM (d := 3) 2).contDiff)
  have hbump_diff : Differentiable ℝ bumpPoly := contDiff_bumpPoly.differentiable (by norm_num)
  have hsol : exactSol3D t = fun z ↦
      ![Real.cos (θ z) * Real.sin t, Real.sin (θ z) * Real.sin t, Real.cos t] :=
    funext fun z ↦ exactSol3D_def t z
  rw [hsol]
  have hlap := spatialLaplacian_angle_field hθ (Real.sin t) (Real.cos t) x
  have hD1_0 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ θ y (EuclideanSpace.single 0 1) =
        deriv bumpPoly (y 0) * bumpPoly (y 1) * bumpPoly (y 2) := fun y ↦
    fderiv_prod3_single hbump_diff hbump_diff hbump_diff y 0
  have hD1_1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ θ y (EuclideanSpace.single 1 1) =
        bumpPoly (y 0) * deriv bumpPoly (y 1) * bumpPoly (y 2) := fun y ↦
    fderiv_prod3_single hbump_diff hbump_diff hbump_diff y 1
  have hD1_2 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ θ y (EuclideanSpace.single 2 1) =
        bumpPoly (y 0) * bumpPoly (y 1) * deriv bumpPoly (y 2) := fun y ↦
    fderiv_prod3_single hbump_diff hbump_diff hbump_diff y 2
  have hD2_0 : fderiv ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 0 1) = X'' * Y * Z := by
    simp_rw [hD1_0]
    simpa [X'', Y, Z, iteratedDeriv_succ] using
      fderiv_prod3_single differentiable_deriv_bumpPoly hbump_diff hbump_diff x 0
  have hD2_1 : fderiv ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single 1 1)) x
      (EuclideanSpace.single 1 1) = X * Y'' * Z := by
    simp_rw [hD1_1]
    simpa [X, Y'', Z, iteratedDeriv_succ] using
      fderiv_prod3_single hbump_diff differentiable_deriv_bumpPoly hbump_diff x 1
  have hD2_2 : fderiv ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single 2 1)) x
      (EuclideanSpace.single 2 1) = X * Y * Z'' := by
    simp_rw [hD1_2]
    simpa [X, Y, Z'', iteratedDeriv_succ] using
      fderiv_prod3_single hbump_diff hbump_diff differentiable_deriv_bumpPoly x 2
  have hsum1 : (∑ i : Fin 3, (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2) = gradSq := by
    rw [Fin.sum_univ_three, hD1_0 x, hD1_1 x, hD1_2 x]
  have hsum2 : (∑ i : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ θ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) = lapΦ := by
    rw [Fin.sum_univ_three, hD2_0, hD2_1, hD2_2]
  simpa only [θ, hsum1, hsum2, Φ] using hlap

private lemma angle_vec_ne_zero (θ : ℝ) : ![Real.cos θ, Real.sin θ, 0] ≠ 0 := by
  intro h0
  have c0 := congr_fun h0 0
  have c1 := congr_fun h0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at c0 c1
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 0 := by rw [c0, c1]; norm_num
  linarith [Real.cos_sq_add_sin_sq θ]

/-- At `t = 0`, the manufactured forcing for `exactSol1D` equals
`![cos(bumpPoly (x 0)), sin(bumpPoly (x 0)), 0]` and is strictly nonzero. -/
theorem manufacturedForcing_exactSol1D_at_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    manufacturedForcing α exactSol1D 0 x =
      ![Real.cos (bumpPoly (x 0)), Real.sin (bumpPoly (x 0)), 0] ∧
      manufacturedForcing α exactSol1D 0 x ≠ 0 := by
  have hforce : manufacturedForcing α exactSol1D 0 x =
      ![Real.cos (bumpPoly (x 0)), Real.sin (bumpPoly (x 0)), 0] := by
    rw [manufacturedForcing_eq_paper, deriv_exactSol1D_time, spatialLaplacian_exactSol1D]
    ext i
    fin_cases i <;> simp [exactSol1D_at_zero, cross_apply]
  refine ⟨hforce, ?_⟩
  rw [hforce]
  exact angle_vec_ne_zero _

/-- At `t = 0`, the manufactured forcing for `exactSol3D` equals
`![cos(XYZ), sin(XYZ), 0]` and is strictly nonzero. -/
theorem manufacturedForcing_exactSol3D_at_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    let Φ := bumpPoly (x 0) * bumpPoly (x 1) * bumpPoly (x 2)
    manufacturedForcing α exactSol3D 0 x = ![Real.cos Φ, Real.sin Φ, 0] ∧
      manufacturedForcing α exactSol3D 0 x ≠ 0 := by
  intro Φ
  have hforce : manufacturedForcing α exactSol3D 0 x = ![Real.cos Φ, Real.sin Φ, 0] := by
    rw [manufacturedForcing_eq_paper, deriv_exactSol3D_time, spatialLaplacian_exactSol3D]
    ext i
    fin_cases i <;> simp [exactSol3D_at_zero, cross_apply, Φ]
  refine ⟨hforce, ?_⟩
  rw [hforce]
  exact angle_vec_ne_zero _

end ManufacturedCalculus

end Papers.arxiv_2606_28113
