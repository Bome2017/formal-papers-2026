module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, Yingxi Miao, Haocheng Yang,
   "An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation",
   arXiv:2602.10689 (v1), https://arxiv.org/abs/2602.10689. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2602_10689.ContinuousLLG
public import Papers.arxiv_2602_10689.DiscreteSchemes

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Analytical Manufactured Solutions, Initial Conditions, and Discrete Error Norms

Formalization in Lean 4 (under standard Lean axioms) of the 1D and 3D manufactured exact
solutions, homogeneous Neumann boundary verification, manufactured forcing-term repair, benchmark
initial conditions, and discrete $L^\infty$, $L^2$, $H^1$, and unit-norm defect functionals from
Section 4 of Changjian Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure
Preserving Method for The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`,
https://arxiv.org/abs/2602.10689).

## Main declarations

All declarations live in `Papers.«arxiv-2602.10689»`:

- **Spherical parameterization and 1D/3D exact manufactured solutions**:
  `sphericalVec`, `dotProduct_self_sphericalVec`, `exactSol1D`, `dotProduct_self_exactSol1D`,
  `contDiff_exactSol1D`, `deriv_exactSol1D_space_zero`, `deriv_exactSol1D_space_one`,
  `profilePoly1D`, `deriv_profilePoly1D_zero`, `deriv_profilePoly1D_one`, `exactSol3D`,
  `dotProduct_self_exactSol3D`, `contDiff_exactSol3D`, `deriv_exactSol3D_x_zero`,
  `deriv_exactSol3D_x_one`, `deriv_exactSol3D_y_zero`, `deriv_exactSol3D_y_one`,
  `deriv_exactSol3D_z_zero`, `deriv_exactSol3D_z_one`.
- **Manufactured forcing term and Section 4.1 sign/operator repair**:
  `printedManufacturedForcing`, `exactManufacturedForcing`,
  `llgVectorField_exactManufacturedForcing`, `printedManufacturedForcing_counterexample`.
- **Section 4.2 and 4.3 unit-norm initial conditions**:
  `init1D_zero`, `init1D_small`, `init3D_cosX`, `init3D_cosX_sinXt`,
  `init3D_cosCosX_sinPiXt`, `init3D_polyX`, `init3D_tanX`, `init3D_linearXYZ`,
  `init3D_cosXY`, `init3D_polyXYZ`, `init3D_cosXYZ` (each with `dotProduct_self_init* = 1`).
- **Discrete grid error norms and unit-norm defect preservation**:
  `gridLInfNorm`, `gridL2Norm1D`, `gridL2Norm3D`, `gridH1SemiNormSq1D`, `gridH1Norm1D`,
  `unitNormDefectLInf`, `unitNormDefectLInf_eq_zero_of_dotProduct_self_eq_one`,
  `unitNormDefectLInf_fullLLGIterate_eq_zero`.

## Source correspondence

- `draft1_simulation_v1.tex` (`arXiv:2602.10689v1`), Section 4
  ("Numerical experiments", lines 684–1137):
  - 1D and 3D exact manufactured solutions and homogeneous Neumann boundary verification
    (Subsection 4.1, lines 689–701): `exactSol1D`, `exactSol3D`, `deriv_exactSol1D_space_zero`,
    `deriv_exactSol1D_space_one`, `deriv_exactSol3D_*`.
  - Manufactured forcing term (line 701): `printedManufacturedForcing`,
    `exactManufacturedForcing`, `llgVectorField_exactManufacturedForcing`.
  - Discrete grid norms `‖m_h - m_e‖_∞`, `‖m_h - m_e‖_2`, `‖m_h - m_e‖_{H^1}`, and unit-norm
    defect `‖‖m_h‖_2 - 1‖_∞` (Tables 1–9, lines 441, 488, 506, 524, 583, 600, 712, 751, 789,
    822, 841): `gridLInfNorm`, `gridL2Norm1D`, `gridL2Norm3D`, `gridH1Norm1D`,
    `unitNormDefectLInf`.
  - 1D and 3D benchmark initial conditions (Subsections 4.2 and 4.3, lines 808–882, 895–1136):
    `init1D_zero`, `init1D_small`, `init3D_*`.

## Formalization notes

- In `arXiv:2602.10689v1`, Section 4.1 (line 701), the manufactured forcing term is stated as
  `f_e = ∂_t m_e + m_e × Δ m_e + α m_e × (m_e × Δ m_e)`. Because `f` enters `\label{eq-5}` (line
  186) inside `-m × (Δm + f) - α m × (m × (Δm + f))`, substituting `f_e` leaves `-m_e × f_e -
  α m_e × (m_e × f_e)` instead of the residual `r = ∂_t m_e + m_e × Δ m_e + α m_e × (m_e × Δ m_e)`.
  `printedManufacturedForcing_counterexample` exhibits an explicit witness at `(t, x) = (0, 1/2)`
  where `f_e` fails `\label{eq-5}`, while `llgVectorField_exactManufacturedForcing` proves that
  `f_true = (1 + α²)⁻¹ (α r + m_e × r)` satisfies `\label{eq-5}` identically for all `α : ℝ`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_10689

open scoped Matrix

/-! ### 1. Spherical-Angle Parameterization and 1D/3D Exact Manufactured Solutions -/

/-- Unit-sphere parameterization `(cos θ sin φ, sin θ sin φ, cos φ)` in `Fin 3 → ℝ`. -/
noncomputable def sphericalVec (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.sin φ, Real.sin θ * Real.sin φ, Real.cos φ]

theorem sphericalVec_def (θ φ : ℝ) :
    sphericalVec θ φ = ![Real.cos θ * Real.sin φ, Real.sin θ * Real.sin φ, Real.cos φ] :=
  rfl

/-- Every vector `sphericalVec θ φ` has Euclidean squared norm `1` for all `θ, φ : ℝ`. -/
@[simp]
theorem dotProduct_self_sphericalVec (θ φ : ℝ) :
    sphericalVec θ φ ⬝ᵥ sphericalVec θ φ = 1 := by
  simp only [sphericalVec_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc
    Real.cos θ * Real.sin φ * (Real.cos θ * Real.sin φ) +
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) +
        Real.cos φ * Real.cos φ
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
    _ = 1 * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq φ

/-- Smoothness (`C^∞`) of `sphericalVec` in `(θ, φ)`. -/
theorem contDiff_sphericalVec : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ sphericalVec p.1 p.2) := by
  rw [contDiff_pi]
  intro k
  fin_cases k <;>
    simp only [sphericalVec_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_snd

/-- 1D exact manufactured magnetization `m_e(t, x) = (cos(cos(π x)) sin t, sin(cos(π x)) sin t,
cos t)` from Section 4.1 (line 693). -/
noncomputable def exactSol1D (t x : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x)) t

theorem exactSol1D_def (t x : ℝ) :
    exactSol1D t x = sphericalVec (Real.cos (Real.pi * x)) t :=
  rfl

/-- Pointwise unit Euclidean norm `m_e(t, x) · m_e(t, x) = 1` for `exactSol1D`. -/
@[simp]
theorem dotProduct_self_exactSol1D (t x : ℝ) :
    exactSol1D t x ⬝ᵥ exactSol1D t x = 1 :=
  dotProduct_self_sphericalVec _ _

/-- Smoothness (`C^∞`) of `exactSol1D` in `(t, x)`. -/
theorem contDiff_exactSol1D : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ exactSol1D p.1 p.2) :=
  contDiff_sphericalVec.comp
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).prodMk contDiff_fst)

/-- Explicit time derivative of `exactSol1D` at `(t, x)`. -/
theorem hasDerivAt_exactSol1D_time (t x : ℝ) :
    HasDerivAt (fun s ↦ exactSol1D s x)
      ![Real.cos (Real.cos (Real.pi * x)) * Real.cos t,
        Real.sin (Real.cos (Real.pi * x)) * Real.cos t,
        -Real.sin t] t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k <;>
    simp only [exactSol1D_def, sphericalVec_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (Real.hasDerivAt_sin t).const_mul _
  · exact (Real.hasDerivAt_sin t).const_mul _
  · exact Real.hasDerivAt_cos t

/-- Explicit spatial derivative of `exactSol1D` at `(t, x)`. -/
theorem hasDerivAt_exactSol1D_space (t x : ℝ) :
    HasDerivAt (fun y ↦ exactSol1D t y)
      ![-Real.sin (Real.cos (Real.pi * x)) * (-Real.pi * Real.sin (Real.pi * x)) * Real.sin t,
        Real.cos (Real.cos (Real.pi * x)) * (-Real.pi * Real.sin (Real.pi * x)) * Real.sin t,
        0] x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
      (-Real.sin (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
  rw [hasDerivAt_pi]
  intro k
  fin_cases k <;>
    simp only [exactSol1D_def, sphericalVec_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · refine (((Real.hasDerivAt_cos (Real.cos (Real.pi * x))).comp x hcos).mul_const
      (Real.sin t)).congr_deriv ?_
    ring
  · refine (((Real.hasDerivAt_sin (Real.cos (Real.pi * x))).comp x hcos).mul_const
      (Real.sin t)).congr_deriv ?_
    ring
  · exact hasDerivAt_const x (Real.cos t)

/-- Homogeneous Neumann boundary condition `∂_x m_e(t, 0) = 0` for `exactSol1D`. -/
theorem deriv_exactSol1D_space_zero (t : ℝ) :
    deriv (fun x ↦ exactSol1D t x) 0 = 0 := by
  rw [(hasDerivAt_exactSol1D_space t 0).deriv]
  ext k
  fin_cases k <;> simp

/-- Homogeneous Neumann boundary condition `∂_x m_e(t, 1) = 0` for `exactSol1D`. -/
theorem deriv_exactSol1D_space_one (t : ℝ) :
    deriv (fun x ↦ exactSol1D t x) 1 = 0 := by
  rw [(hasDerivAt_exactSol1D_space t 1).deriv]
  ext k
  fin_cases k <;> simp

/-- Boundary-adapted 1D quartic profile `X(x) = x² (1 - x)²` from Section 4.1 (line 699). -/
def profilePoly1D (x : ℝ) : ℝ :=
  x ^ 2 * (1 - x) ^ 2

theorem profilePoly1D_def (x : ℝ) : profilePoly1D x = x ^ 2 * (1 - x) ^ 2 :=
  rfl

theorem contDiff_profilePoly1D : ContDiff ℝ ⊤ profilePoly1D :=
  (contDiff_id.pow 2).mul ((contDiff_const.sub contDiff_id).pow 2)

theorem hasDerivAt_profilePoly1D (x : ℝ) :
    HasDerivAt profilePoly1D (2 * x * (1 - x) ^ 2 - 2 * x ^ 2 * (1 - x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) ^ (2 - 1) * (-1)) x :=
    (hasDerivAt_pow 2 (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  exact (h1.mul h2).congr_deriv (by ring)

theorem deriv_profilePoly1D_zero : deriv profilePoly1D 0 = 0 := by
  rw [(hasDerivAt_profilePoly1D 0).deriv]
  ring

theorem deriv_profilePoly1D_one : deriv profilePoly1D 1 = 0 := by
  rw [(hasDerivAt_profilePoly1D 1).deriv]
  ring

/-- 3D exact manufactured magnetization `m_e(t, x, y, z) = (cos(X Y Z) sin t, sin(X Y Z) sin t,
cos t)` from Section 4.1 (line 697). -/
noncomputable def exactSol3D (t x y z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (profilePoly1D x * profilePoly1D y * profilePoly1D z) t

theorem exactSol3D_def (t x y z : ℝ) :
    exactSol3D t x y z = sphericalVec (profilePoly1D x * profilePoly1D y * profilePoly1D z) t :=
  rfl

/-- Pointwise unit Euclidean norm `m_e(t, x, y, z) · m_e(t, x, y, z) = 1` for `exactSol3D`. -/
@[simp]
theorem dotProduct_self_exactSol3D (t x y z : ℝ) :
    exactSol3D t x y z ⬝ᵥ exactSol3D t x y z = 1 :=
  dotProduct_self_sphericalVec _ _

/-- Smoothness (`C^∞`) of `exactSol3D` in `(t, x, y, z)`. -/
theorem contDiff_exactSol3D :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × ℝ ↦ exactSol3D p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hx : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × ℝ ↦ profilePoly1D p.2.1) :=
    contDiff_profilePoly1D.comp (contDiff_fst.comp contDiff_snd)
  have hy : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × ℝ ↦ profilePoly1D p.2.2.1) :=
    contDiff_profilePoly1D.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hz : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × ℝ ↦ profilePoly1D p.2.2.2) :=
    contDiff_profilePoly1D.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact contDiff_sphericalVec.comp (((hx.mul hy).mul hz).prodMk contDiff_fst)

private theorem deriv_sphericalVec_comp_profile {c : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {x₀ : ℝ} (hx₀ : deriv f x₀ = 0) (t : ℝ) :
    deriv (fun s ↦ sphericalVec (c * f s) t) x₀ = 0 := by
  have hd : HasDerivAt (fun s ↦ sphericalVec (c * f s) t) 0 x₀ := by
    have hcf : HasDerivAt (fun s ↦ c * f s) 0 x₀ := by
      simpa [hx₀] using (hf x₀).hasDerivAt.const_mul c
    rw [hasDerivAt_pi]
    intro k
    fin_cases k <;>
      simp only [sphericalVec_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    · simpa using ((Real.hasDerivAt_cos (c * f x₀)).comp x₀ hcf).mul_const (Real.sin t)
    · simpa using ((Real.hasDerivAt_sin (c * f x₀)).comp x₀ hcf).mul_const (Real.sin t)
    · exact hasDerivAt_const x₀ (Real.cos t)
  exact hd.deriv

/-- Homogeneous Neumann boundary condition `∂_x m_e(t, 0, y, z) = 0` for `exactSol3D`. -/
theorem deriv_exactSol3D_x_zero (t y z : ℝ) :
    deriv (fun x ↦ exactSol3D t x y z) 0 = 0 := by
  have hfun : (fun x ↦ exactSol3D t x y z) =
      fun x ↦ sphericalVec (profilePoly1D y * profilePoly1D z * profilePoly1D x) t := by
    ext x; simp only [exactSol3D_def]; ring_nf
  rw [hfun]
  exact deriv_sphericalVec_comp_profile (contDiff_profilePoly1D.differentiable (by norm_num))
    deriv_profilePoly1D_zero t

/-- Homogeneous Neumann boundary condition `∂_x m_e(t, 1, y, z) = 0` for `exactSol3D`. -/
theorem deriv_exactSol3D_x_one (t y z : ℝ) :
    deriv (fun x ↦ exactSol3D t x y z) 1 = 0 := by
  have hfun : (fun x ↦ exactSol3D t x y z) =
      fun x ↦ sphericalVec (profilePoly1D y * profilePoly1D z * profilePoly1D x) t := by
    ext x; simp only [exactSol3D_def]; ring_nf
  rw [hfun]
  exact deriv_sphericalVec_comp_profile (contDiff_profilePoly1D.differentiable (by norm_num))
    deriv_profilePoly1D_one t

/-- Homogeneous Neumann boundary condition `∂_y m_e(t, x, 0, z) = 0` for `exactSol3D`. -/
theorem deriv_exactSol3D_y_zero (t x z : ℝ) :
    deriv (fun y ↦ exactSol3D t x y z) 0 = 0 := by
  have hfun : (fun y ↦ exactSol3D t x y z) =
      fun y ↦ sphericalVec (profilePoly1D x * profilePoly1D z * profilePoly1D y) t := by
    ext y; simp only [exactSol3D_def]; ring_nf
  rw [hfun]
  exact deriv_sphericalVec_comp_profile (contDiff_profilePoly1D.differentiable (by norm_num))
    deriv_profilePoly1D_zero t

/-- Homogeneous Neumann boundary condition `∂_y m_e(t, x, 1, z) = 0` for `exactSol3D`. -/
theorem deriv_exactSol3D_y_one (t x z : ℝ) :
    deriv (fun y ↦ exactSol3D t x y z) 1 = 0 := by
  have hfun : (fun y ↦ exactSol3D t x y z) =
      fun y ↦ sphericalVec (profilePoly1D x * profilePoly1D z * profilePoly1D y) t := by
    ext y; simp only [exactSol3D_def]; ring_nf
  rw [hfun]
  exact deriv_sphericalVec_comp_profile (contDiff_profilePoly1D.differentiable (by norm_num))
    deriv_profilePoly1D_one t

/-- Homogeneous Neumann boundary condition `∂_z m_e(t, x, y, 0) = 0` for `exactSol3D`. -/
theorem deriv_exactSol3D_z_zero (t x y : ℝ) :
    deriv (fun z ↦ exactSol3D t x y z) 0 = 0 :=
  deriv_sphericalVec_comp_profile (contDiff_profilePoly1D.differentiable (by norm_num))
    deriv_profilePoly1D_zero t

/-- Homogeneous Neumann boundary condition `∂_z m_e(t, x, y, 1) = 0` for `exactSol3D`. -/
theorem deriv_exactSol3D_z_one (t x y : ℝ) :
    deriv (fun z ↦ exactSol3D t x y z) 1 = 0 :=
  deriv_sphericalVec_comp_profile (contDiff_profilePoly1D.differentiable (by norm_num))
    deriv_profilePoly1D_one t

/-! ### 2. Manufactured Forcing Term and Section 4.1 Line 701 Repair -/

/-- The residual vector `r = ∂_t m_e + m_e × Δ m_e + α m_e × (m_e × Δ m_e)` printed as `f_e` in
Section 4.1 (line 701). -/
def printedManufacturedForcing (α : ℝ) (m_t lap m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  m_t + m ⨯₃ lap + α • (m ⨯₃ (m ⨯₃ lap))

theorem printedManufacturedForcing_def (α : ℝ) (m_t lap m : Fin 3 → ℝ) :
    printedManufacturedForcing α m_t lap m = m_t + m ⨯₃ lap + α • (m ⨯₃ (m ⨯₃ lap)) :=
  rfl

/-- Exact manufactured forcing term `f_true = (1 + α²)⁻¹ (α r + m × r)` (where `r =
printedManufacturedForcing α m_t lap m`) solving `llgVectorField α 1 lap f_true m = m_t`
(`ε = 1` in `\label{eq-5}`). -/
noncomputable def exactManufacturedForcing (α : ℝ) (m_t lap m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := printedManufacturedForcing α m_t lap m
  (1 / (1 + α ^ 2)) • (α • r + m ⨯₃ r)

theorem exactManufacturedForcing_def (α : ℝ) (m_t lap m : Fin 3 → ℝ) :
    exactManufacturedForcing α m_t lap m =
      let r := printedManufacturedForcing α m_t lap m
      (1 / (1 + α ^ 2)) • (α • r + m ⨯₃ r) :=
  rfl

/-- **Manufactured forcing inversion theorem**: for every `α : ℝ`, every unit vector `m`
(`m · m = 1`), and every `lap, m_t` with `m · m_t = 0`, `exactManufacturedForcing α m_t lap m`
satisfies the forced LLG equation `llgVectorField α 1 lap f_true m = m_t`. -/
theorem llgVectorField_exactManufacturedForcing (α : ℝ) {m_t lap m : Fin 3 → ℝ}
    (hm : m ⬝ᵥ m = 1) (hm_t : m ⬝ᵥ m_t = 0) :
    llgVectorField α 1 lap (exactManufacturedForcing α m_t lap m) m = m_t := by
  have hden : 1 + α ^ 2 ≠ 0 := by positivity
  let r := printedManufacturedForcing α m_t lap m
  let f := exactManufacturedForcing α m_t lap m
  have hmr : m ⬝ᵥ r = 0 := by
    simp [r, printedManufacturedForcing_def, dotProduct_add, dotProduct_smul, hm_t, dot_self_cross]
  have h1 : m ⨯₃ (m ⨯₃ r) = -r := by
    rw [cross_cross_eq_smul_sub_smul', hm, hmr, one_smul, zero_smul, zero_sub]
  have h2 : m ⨯₃ (m ⨯₃ (m ⨯₃ r)) = -(m ⨯₃ r) := by
    rw [h1, LinearMap.map_neg]
  have hf_eq : -m ⨯₃ f - α • (m ⨯₃ (m ⨯₃ f)) = r := by
    have hexpand : -m ⨯₃ f - α • (m ⨯₃ (m ⨯₃ f)) =
        (1 / (1 + α ^ 2)) • (-α • (m ⨯₃ r) - m ⨯₃ (m ⨯₃ r) -
          α • (α • (m ⨯₃ (m ⨯₃ r)) + m ⨯₃ (m ⨯₃ (m ⨯₃ r)))) := by
      simp only [f, exactManufacturedForcing_def, LinearMap.map_neg₂, LinearMap.map_smul,
        LinearMap.map_add]
      ext k; simp; ring
    rw [hexpand, h2, h1]
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  have hsplit : llgVectorField α 1 lap f m =
      (-m ⨯₃ lap - α • (m ⨯₃ (m ⨯₃ lap))) + (-m ⨯₃ f - α • (m ⨯₃ (m ⨯₃ f))) := by
    simp only [llgVectorField_def, one_smul, LinearMap.map_neg₂, LinearMap.map_add]
    ext k; simp; ring
  rw [hsplit, hf_eq]
  simp only [r, printedManufacturedForcing_def, LinearMap.map_neg₂]
  ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]; ring

/-- Concrete witness at `(t, x) = (0, 1 / 2)` with `α = 0` and `lap = 0` (`m = ![0, 0, 1]`,
`m_t = ![1, 0, 0]`) showing that `printedManufacturedForcing` does not satisfy `\label{eq-5}`,
whereas `exactManufacturedForcing` recovers `m_t` identically. -/
theorem printedManufacturedForcing_counterexample :
    let m : Fin 3 → ℝ := ![0, 0, 1]
    let m_t : Fin 3 → ℝ := ![1, 0, 0]
    m ⬝ᵥ m = 1 ∧ m ⬝ᵥ m_t = 0 ∧
      llgVectorField 0 1 0 (printedManufacturedForcing 0 m_t 0 m) m ≠ m_t ∧
      llgVectorField 0 1 0 (exactManufacturedForcing 0 m_t 0 m) m = m_t := by
  dsimp only
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_three],
    by norm_num [dotProduct, Fin.sum_univ_three], ?_,
    llgVectorField_exactManufacturedForcing 0 (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three])⟩
  intro h
  have h1 := congrFun h 1
  norm_num [llgVectorField_def, printedManufacturedForcing_def, cross_apply,
    Fin.sum_univ_three] at h1

/-! ### 3. Section 4.2 and 4.3 Benchmark Initial Conditions -/

/-- 1D initial condition `(cos(cos(π x)) sin 0, sin(cos(π x)) sin 0, cos 0)` (line 859). -/
noncomputable def init1D_zero (x : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x)) 0

/-- 1D initial condition `(cos(cos(π x)) sin(0.01), sin(cos(π x)) sin(0.01), cos(0.01))`
(lines 810, 860). -/
noncomputable def init1D_small (x : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x)) (1 / 100)

/-- 3D initial condition `(cos(cos(π x)) sin(0.01), sin(cos(π x)) sin(0.01), cos(0.01))`
(line 867). -/
noncomputable def init3D_cosX (x _y _z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x)) (1 / 100)

/-- 3D initial condition `(cos(cos(π x)) sin(x + t), sin(cos(π x)) sin(x + t), cos(x + t))`
(line 868). -/
noncomputable def init3D_cosX_sinXt (t x _y _z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x)) (x + t)

/-- 3D initial condition `(cos(cos(cos(π x))) sin(π x + t), sin(cos(cos(π x))) sin(π x + t),
cos(π x + t))` (line 869). -/
noncomputable def init3D_cosCosX_sinPiXt (t x _y _z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.cos (Real.pi * x))) (Real.pi * x + t)

/-- 3D initial condition `(cos(X) sin(0.01), sin(X) sin(0.01), cos(0.01))` (line 870). -/
noncomputable def init3D_polyX (x _y _z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (profilePoly1D x) (1 / 100)

/-- 3D initial condition `(cos(tan(π x)) sin(0.01), sin(tan(π x)) sin(0.01), cos(0.01))`
(line 876). -/
noncomputable def init3D_tanX (x _y _z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.tan (Real.pi * x)) (1 / 100)

/-- 3D initial condition `(cos(2(x + y + z)) sin(0.01), sin(2(x + y + z)) sin(0.01), cos(0.01))`
(line 877). -/
noncomputable def init3D_linearXYZ (x y z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (2 * (x + y + z)) (1 / 100)

/-- 3D initial condition `(cos(cos(π x) cos(π y)) sin(0.01), sin(cos(π x) cos(π y)) sin(0.01),
cos(0.01))` (line 878). -/
noncomputable def init3D_cosXY (x y _z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) (1 / 100)

/-- 3D initial condition `(cos(X Y Z) sin(0.01), sin(X Y Z) sin(0.01), cos(0.01))`
(lines 813, 879). -/
noncomputable def init3D_polyXYZ (x y z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (profilePoly1D x * profilePoly1D y * profilePoly1D z) (1 / 100)

/-- 3D initial condition `(cos(cos(π x) cos(π y) cos(π z)) sin(0.01), sin(cos(π x) cos(π y)
cos(π z)) sin(0.01), cos(0.01))` (line 880). -/
noncomputable def init3D_cosXYZ (x y z : ℝ) : Fin 3 → ℝ :=
  sphericalVec (Real.cos (Real.pi * x) * Real.cos (Real.pi * y) * Real.cos (Real.pi * z)) (1 / 100)

theorem dotProduct_self_init1D_zero (x : ℝ) :
    init1D_zero x ⬝ᵥ init1D_zero x = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init1D_small (x : ℝ) :
    init1D_small x ⬝ᵥ init1D_small x = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_cosX (x y z : ℝ) :
    init3D_cosX x y z ⬝ᵥ init3D_cosX x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_cosX_sinXt (t x y z : ℝ) :
    init3D_cosX_sinXt t x y z ⬝ᵥ init3D_cosX_sinXt t x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_cosCosX_sinPiXt (t x y z : ℝ) :
    init3D_cosCosX_sinPiXt t x y z ⬝ᵥ init3D_cosCosX_sinPiXt t x y z = 1 :=
  dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_polyX (x y z : ℝ) :
    init3D_polyX x y z ⬝ᵥ init3D_polyX x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_tanX (x y z : ℝ) :
    init3D_tanX x y z ⬝ᵥ init3D_tanX x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_linearXYZ (x y z : ℝ) :
    init3D_linearXYZ x y z ⬝ᵥ init3D_linearXYZ x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_cosXY (x y z : ℝ) :
    init3D_cosXY x y z ⬝ᵥ init3D_cosXY x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_polyXYZ (x y z : ℝ) :
    init3D_polyXYZ x y z ⬝ᵥ init3D_polyXYZ x y z = 1 := dotProduct_self_sphericalVec _ _

theorem dotProduct_self_init3D_cosXYZ (x y z : ℝ) :
    init3D_cosXYZ x y z ⬝ᵥ init3D_cosXYZ x y z = 1 := dotProduct_self_sphericalVec _ _

/-! ### 4. Discrete Grid Error Norms and Unit-Norm Defect Preservation (Tables 1–9) -/

section DiscreteNorms

/-- Discrete $L^\infty$ grid norm `max_{x ∈ V} ‖u x‖₂` on a nonempty finite grid `V`. -/
noncomputable def gridLInfNorm {V : Type*} [Fintype V] [Nonempty V] (u : GridField V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ Real.sqrt (u x ⬝ᵥ u x)

theorem gridLInfNorm_nonneg {V : Type*} [Fintype V] [Nonempty V] (u : GridField V) :
    0 ≤ gridLInfNorm u := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  exact le_trans (Real.sqrt_nonneg _)
    (Finset.le_sup' (f := fun x ↦ Real.sqrt (u x ⬝ᵥ u x)) (Finset.mem_univ x₀))

/-- Discrete 1D $L^2$ grid norm `(h ∑_{i=0}^{N-1} ‖u_i‖₂²)^{1/2}` with mesh size `h`. -/
noncomputable def gridL2Norm1D {N : ℕ} (h : ℝ) (u : GridField (Fin N)) : ℝ :=
  Real.sqrt (h * gridNormSq u)

theorem gridL2Norm1D_nonneg {N : ℕ} (h : ℝ) (u : GridField (Fin N)) :
    0 ≤ gridL2Norm1D h u :=
  Real.sqrt_nonneg _

/-- Discrete 3D $L^2$ grid norm `(hx hy hz ∑_{i,j,k} ‖u_{i,j,k}‖₂²)^{1/2}`. -/
noncomputable def gridL2Norm3D {Nx Ny Nz : ℕ} (hx hy hz : ℝ)
    (u : GridField (Fin Nx × Fin Ny × Fin Nz)) : ℝ :=
  Real.sqrt (hx * hy * hz * gridNormSq u)

theorem gridL2Norm3D_nonneg {Nx Ny Nz : ℕ} (hx hy hz : ℝ)
    (u : GridField (Fin Nx × Fin Ny × Fin Nz)) :
    0 ≤ gridL2Norm3D hx hy hz u :=
  Real.sqrt_nonneg _

/-- Squared discrete 1D $H^1$ seminorm `h ∑_{i=0}^{N-2} ‖(u_{i+1} - u_i) / h‖₂²`. -/
def gridH1SemiNormSq1D {N : ℕ} (h : ℝ) (u : GridField (Fin N)) : ℝ :=
  h * ∑ i : Fin (N - 1),
    ((1 / h) • (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩)) ⬝ᵥ
      ((1 / h) • (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩))

/-- Discrete 1D $H^1$ norm `(‖u‖_{L^2,h}² + |u|_{H^1,h}²)^{1/2}` (Tables 1–3, 5–7). -/
noncomputable def gridH1Norm1D {N : ℕ} (h : ℝ) (u : GridField (Fin N)) : ℝ :=
  Real.sqrt (h * gridNormSq u + gridH1SemiNormSq1D h u)

theorem gridH1Norm1D_nonneg {N : ℕ} (h : ℝ) (u : GridField (Fin N)) :
    0 ≤ gridH1Norm1D h u :=
  Real.sqrt_nonneg _

/-- Maximum pointwise unit-norm defect `max_{x ∈ V} |‖m x‖₂ - 1|` (Tables 4, 8, and 9). -/
noncomputable def unitNormDefectLInf {V : Type*} [Fintype V] [Nonempty V] (m : GridField V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ |Real.sqrt (m x ⬝ᵥ m x) - 1|

theorem unitNormDefectLInf_nonneg {V : Type*} [Fintype V] [Nonempty V] (m : GridField V) :
    0 ≤ unitNormDefectLInf m := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun x ↦ |Real.sqrt (m x ⬝ᵥ m x) - 1|) (Finset.mem_univ x₀))

/-- If every nodal vector `m x` satisfies `m x · m x = 1`, then `unitNormDefectLInf m = 0`. -/
theorem unitNormDefectLInf_eq_zero_of_dotProduct_self_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {m : GridField V} (hm : ∀ x : V, m x ⬝ᵥ m x = 1) :
    unitNormDefectLInf m = 0 := by
  apply le_antisymm _ (unitNormDefectLInf_nonneg m)
  rw [unitNormDefectLInf, Finset.sup'_le_iff]
  intro x _
  simp [hm x]

/-- **Multi-step zero unit-norm defect for the full LLG method**: starting from any nodal
unit-length initial grid field `m₀` (in particular any discretization of `init1D_*` or `init3D_*`),
`unitNormDefectLInf` remains identically `0` after arbitrary many steps `n : ℕ` and for any time
step `dt : ℝ`. -/
theorem unitNormDefectLInf_fullLLGIterate_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (L : Matrix V V ℝ) (src : GridField V → GridField V) (α ε dt : ℝ) (n : ℕ)
    {m₀ : GridField V} (hm₀ : ∀ x : V, m₀ x ⬝ᵥ m₀ x = 1) :
    unitNormDefectLInf (fullLLGIterate L src α ε dt n m₀) = 0 :=
  unitNormDefectLInf_eq_zero_of_dotProduct_self_eq_one fun x ↦
    (dotProduct_self_fullLLGIterate L src α ε dt n m₀ x).trans (hm₀ x)

end DiscreteNorms

end Papers.arxiv_2602_10689
end
