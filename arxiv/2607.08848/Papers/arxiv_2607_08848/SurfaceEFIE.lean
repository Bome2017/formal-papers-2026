module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Geometry.TangentialCalculus.Operators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multipatch Surface EFIE, Curvilinear Piola Mapping, and Calderón Preconditioning

Formalization of the continuous and Galerkin-discretized Electric Field Integral Equation (EFIE),
curvilinear quadrilateral surface patches and the surface Piola mapping, parametric geometry
independence of the mixed Calderón Gram matrix, weakly singular Helmholtz potential matrices,
multiplicative Calderón preconditioning, and the relative worst-case scattered-field error from
Sections II, III.D–III.F, and IV of Hofmann, Eibert, Andriulli, and Adrian (`arXiv:2607.08848v1`).

## Main declarations

* **Helmholtz Green's function and Calderón wavenumbers**:
  `Papers.arxiv_2607_08848.helmholtzWavenumber`,
  `Papers.arxiv_2607_08848.pureImagCalderonWavenumber`,
  `Papers.arxiv_2607_08848.highFreqCalderonWavenumber`,
  `Papers.arxiv_2607_08848.euclidDist3`,
  `Papers.arxiv_2607_08848.helmholtzGreen3D`,
  `Papers.arxiv_2607_08848.norm_helmholtzGreen3D_pureImagCalderonWavenumber_of_ne`.
* **Curvilinear quadrilateral patches and surface Piola calculus**:
  `Papers.arxiv_2607_08848.CurvilinearPatch`,
  `Papers.arxiv_2607_08848.unitParamSquare`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.IsRegular`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.IsCoerciveChart`,
  `Papers.arxiv_2607_08848.flatPlatePatch`,
  `Papers.arxiv_2607_08848.curvedParaboloidPatch`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.piolaMap`,
  `Papers.arxiv_2607_08848.paramSkewPair`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.dotProduct_cross_unitNormal_piolaMap_mul_areaDensity`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.patchGramEntry`,
  `Papers.arxiv_2607_08848.paramGramEntry`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.patchGramEntry_eq_paramGramEntry`,
  `Papers.arxiv_2607_08848.paramDiv`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.surfaceDiv`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.dotProduct_piolaMap_conormalU`,
  `Papers.arxiv_2607_08848.CurvilinearPatch.dotProduct_piolaMap_conormalV`.
* **Multipatch Galerkin EFIE matrices and multiplicative Calderón preconditioner**:
  `Papers.arxiv_2607_08848.integrableOn_helmholtzGreen3D_self`,
  `Papers.arxiv_2607_08848.vectorPotentialMatrix`,
  `Papers.arxiv_2607_08848.scalarPotentialChargeForm`,
  `Papers.arxiv_2607_08848.scalarPotentialMatrix`,
  `Papers.arxiv_2607_08848.scalarPotentialMatrix_eq_surfaceDiv_form`,
  `Papers.arxiv_2607_08848.scalarPotentialMatrix_mulVec_eq_zero_of_solenoidal`,
  `Papers.arxiv_2607_08848.scalarPotentialMatrix_mul_eq_zero_of_solenoidal`,
  `Papers.arxiv_2607_08848.efieMatrix`,
  `Papers.arxiv_2607_08848.efieRhsVector`,
  `Papers.arxiv_2607_08848.mixedGramMatrix`,
  `Papers.arxiv_2607_08848.mixedGramMatrix_eq_param`,
  `Papers.arxiv_2607_08848.dualScalarPotentialMatrix`,
  `Papers.arxiv_2607_08848.dualEfieMatrix`,
  `Papers.arxiv_2607_08848.calderonPrecondOp`,
  `Papers.arxiv_2607_08848.calderonPrecondMatrix`,
  `Papers.arxiv_2607_08848.calderonPrecondMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2607_08848.calderonPrecondMatrix_efieMatrix_of_vanishing`.
* **Relative worst-case scattered field error**:
  `Papers.arxiv_2607_08848.maxFieldMag`,
  `Papers.arxiv_2607_08848.relWorstCaseFieldError`,
  `Papers.arxiv_2607_08848.relWorstCaseFieldError_eq_zero_iff`,
  `Papers.arxiv_2607_08848.relWorstCaseFieldError_triangle`,
  `Papers.arxiv_2607_08848.relWorstCaseFieldError_smul`.

## Source correspondence

* `main.tex`, Section II, Section III,
  and Section IV.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2607_08848

/-! ### Free-Space 3D Helmholtz Green's Function and Calderón Wavenumbers -/

section HelmholtzGreen

/-- Free-space wavenumber $k = \omega \sqrt{\mu \varepsilon}$. -/
noncomputable def helmholtzWavenumber (ω μ ε : ℝ) : ℝ := ω * Real.sqrt (μ * ε)
theorem helmholtzWavenumber_def (ω μ ε : ℝ) :
    helmholtzWavenumber ω μ ε = ω * Real.sqrt (μ * ε) := rfl
/-- Positivity of `helmholtzWavenumber ω μ ε` for positive $\omega, \mu, \varepsilon$. -/
theorem helmholtzWavenumber_pos {ω μ ε : ℝ} (hω : 0 < ω) (hμ : 0 < μ) (hε : 0 < ε) :
    0 < helmholtzWavenumber ω μ ε := mul_pos hω (Real.sqrt_pos.mpr (mul_pos hμ hε))

/-- Pure-imaginary Calderón wavenumber $\tilde k = -\mathrm{j} k$ avoiding interior resonances. -/
noncomputable def pureImagCalderonWavenumber (k : ℂ) : ℂ := -Complex.I * k
theorem pureImagCalderonWavenumber_def (k : ℂ) : pureImagCalderonWavenumber k = -Complex.I * k :=
  rfl
@[simp, grind =] theorem pureImagCalderonWavenumber_ofReal_im (k : ℝ) :
    (pureImagCalderonWavenumber (k : ℂ)).im = -k := by simp [pureImagCalderonWavenumber_def]

/-- High-frequency curvature-regularized Calderón wavenumber
$\tilde k = k - \mathrm{j}\,\frac{2}{5}\,k^{1/3} (H^2)^{1/3}$ for signed mean curvature $H$. -/
noncomputable def highFreqCalderonWavenumber (k H : ℝ) : ℂ :=
  (k : ℂ) - Complex.I * (((2 / 5 : ℝ) * k ^ (1 / 3 : ℝ) * (H ^ 2) ^ (1 / 3 : ℝ) : ℝ) : ℂ)
theorem highFreqCalderonWavenumber_def (k H : ℝ) : highFreqCalderonWavenumber k H =
    (k : ℂ) - Complex.I * (((2 / 5 : ℝ) * k ^ (1 / 3 : ℝ) * (H ^ 2) ^ (1 / 3 : ℝ) : ℝ) : ℂ) := rfl
@[simp, grind =] theorem highFreqCalderonWavenumber_neg_curvature (k H : ℝ) :
    highFreqCalderonWavenumber k (-H) = highFreqCalderonWavenumber k H := by
  simp [highFreqCalderonWavenumber_def]
/-- For $H \ge 0$, `(H ^ 2) ^ (1 / 3)` coincides with `H ^ (2 / 3)` in
`highFreqCalderonWavenumber k H`. -/
theorem highFreqCalderonWavenumber_eq_of_nonneg (k : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    highFreqCalderonWavenumber k H =
      (k : ℂ) - Complex.I * (((2 / 5 : ℝ) * k ^ (1 / 3 : ℝ) * H ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
  rw [highFreqCalderonWavenumber_def, ← Real.rpow_natCast H 2, ← Real.rpow_mul hH]; norm_num
@[simp, grind =] theorem highFreqCalderonWavenumber_re (k H : ℝ) :
    (highFreqCalderonWavenumber k H).re = k := by simp [highFreqCalderonWavenumber_def]
@[simp, grind =] theorem highFreqCalderonWavenumber_im (k H : ℝ) :
    (highFreqCalderonWavenumber k H).im =
      -((2 / 5 : ℝ) * k ^ (1 / 3 : ℝ) * (H ^ 2) ^ (1 / 3 : ℝ)) := by
  simp [highFreqCalderonWavenumber_def]
/-- For $k > 0$ and $H \ne 0$, `highFreqCalderonWavenumber k H` has negative imaginary part. -/
theorem highFreqCalderonWavenumber_im_neg {k H : ℝ} (hk : 0 < k) (hH : H ≠ 0) :
    (highFreqCalderonWavenumber k H).im < 0 := by
  rw [highFreqCalderonWavenumber_im]
  exact neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hk _))
    (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hH) _))

/-- Euclidean distance $|\mathbf{r} - \mathbf{r}'|$ in $\mathbb{R}^3$. -/
noncomputable def euclidDist3 (r r' : Fin 3 → ℝ) : ℝ := Real.sqrt (dotProduct (r - r') (r - r'))
theorem euclidDist3_def (r r' : Fin 3 → ℝ) :
    euclidDist3 r r' = Real.sqrt (dotProduct (r - r') (r - r')) := rfl
private lemma dotProduct_self_nonneg3 (v : Fin 3 → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
private lemma continuous_euclidDist3 :
    Continuous fun rr' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ euclidDist3 rr'.1 rr'.2 := by
  have h : (fun rr' : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ euclidDist3 rr'.1 rr'.2) = fun rr' ↦
      Real.sqrt ((rr'.1 0 - rr'.2 0) ^ 2 + (rr'.1 1 - rr'.2 1) ^ 2 + (rr'.1 2 - rr'.2 2) ^ 2) := by
    funext rr'; simp [euclidDist3_def, dotProduct, Fin.sum_univ_three, sq]
  rw [h]; fun_prop
/-- Symmetry of `euclidDist3`. -/
theorem euclidDist3_symm (r r' : Fin 3 → ℝ) : euclidDist3 r r' = euclidDist3 r' r := by
  rw [euclidDist3_def, euclidDist3_def, ← neg_sub r r', neg_dotProduct, dotProduct_neg, neg_neg]
/-- Nonnegativity of `euclidDist3`. -/
theorem euclidDist3_nonneg (r r' : Fin 3 → ℝ) : 0 ≤ euclidDist3 r r' := Real.sqrt_nonneg _
@[simp, grind =] theorem euclidDist3_self (r : Fin 3 → ℝ) : euclidDist3 r r = 0 := by
  rw [euclidDist3_def, sub_self, dotProduct_zero, Real.sqrt_zero]
@[simp, grind =] theorem euclidDist3_eq_zero_iff (r r' : Fin 3 → ℝ) :
    euclidDist3 r r' = 0 ↔ r = r' := by
  rw [euclidDist3_def, Real.sqrt_eq_zero (dotProduct_self_nonneg3 (r - r')),
    dotProduct_self_eq_zero, sub_eq_zero]
/-- `euclidDist3 r r'` is strictly positive if and only if `r ≠ r'`. -/
theorem euclidDist3_pos_iff (r r' : Fin 3 → ℝ) : 0 < euclidDist3 r r' ↔ r ≠ r' := by
  rw [lt_iff_le_and_ne, and_iff_right (euclidDist3_nonneg r r'), ne_comm, Ne,
    euclidDist3_eq_zero_iff]

/-- Free-space scalar 3D Helmholtz Green's function $G_k(\mathbf{r}, \mathbf{r}')$. -/
noncomputable def helmholtzGreen3D (k : ℂ) (r r' : Fin 3 → ℝ) : ℂ :=
  if r = r' then 0
  else Complex.exp (-Complex.I * k * (euclidDist3 r r' : ℂ)) /
    ((4 * Real.pi * euclidDist3 r r' : ℝ) : ℂ)
theorem helmholtzGreen3D_def (k : ℂ) (r r' : Fin 3 → ℝ) : helmholtzGreen3D k r r' =
    if r = r' then 0 else Complex.exp (-Complex.I * k * (euclidDist3 r r' : ℂ)) /
      ((4 * Real.pi * euclidDist3 r r' : ℝ) : ℂ) := rfl
@[simp, grind =] theorem helmholtzGreen3D_self (k : ℂ) (r : Fin 3 → ℝ) :
    helmholtzGreen3D k r r = 0 := by simp [helmholtzGreen3D_def]
/-- Off-diagonal evaluation of `helmholtzGreen3D k r r'` for `r ≠ r'`. -/
theorem helmholtzGreen3D_of_ne (k : ℂ) {r r' : Fin 3 → ℝ} (hne : r ≠ r') :
    helmholtzGreen3D k r r' = Complex.exp (-Complex.I * k * (euclidDist3 r r' : ℂ)) /
      ((4 * Real.pi * euclidDist3 r r' : ℝ) : ℂ) := by simp [helmholtzGreen3D_def, hne]
/-- Symmetry of `helmholtzGreen3D`. -/
theorem helmholtzGreen3D_symm (k : ℂ) (r r' : Fin 3 → ℝ) :
    helmholtzGreen3D k r r' = helmholtzGreen3D k r' r := by
  by_cases h : r = r' <;>
    [exact h ▸ rfl; rw [helmholtzGreen3D_of_ne k h, helmholtzGreen3D_of_ne k (Ne.symm h),
      euclidDist3_symm]]
/-- For distinct points `r ≠ r'`, `helmholtzGreen3D k r r'` is nonzero. -/
theorem helmholtzGreen3D_ne_zero_of_ne (k : ℂ) {r r' : Fin 3 → ℝ} (hne : r ≠ r') :
    helmholtzGreen3D k r r' ≠ 0 := by
  rw [helmholtzGreen3D_of_ne k hne]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) ((euclidDist3_pos_iff r r').mpr hne)).ne')
/-- Static Laplace limit ($k = 0$) of `helmholtzGreen3D` for `r ≠ r'`. -/
theorem helmholtzGreen3D_zero_of_ne {r r' : Fin 3 → ℝ} (hne : r ≠ r') :
    helmholtzGreen3D 0 r r' = 1 / ((4 * Real.pi * euclidDist3 r r' : ℝ) : ℂ) := by
  rw [helmholtzGreen3D_of_ne 0 hne]; simp
/-- Off-diagonal magnitude formula for `helmholtzGreen3D k r r'` at any `k : ℂ`. -/
theorem norm_helmholtzGreen3D_of_ne (k : ℂ) {r r' : Fin 3 → ℝ} (hne : r ≠ r') :
    ‖helmholtzGreen3D k r r'‖ =
      Real.exp (k.im * euclidDist3 r r') / (4 * Real.pi * euclidDist3 r r') := by
  rw [helmholtzGreen3D_of_ne k hne, norm_div, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) ((euclidDist3_pos_iff r r').mpr hne)).le]
  congr 2; simp [mul_comm]
/-- Pure-imaginary Calderón decay at $\tilde k = -\mathrm{j}\kappa$ for `r ≠ r'`. -/
theorem norm_helmholtzGreen3D_pureImagCalderonWavenumber_of_ne (κ : ℝ) {r r' : Fin 3 → ℝ}
    (hne : r ≠ r') :
    ‖helmholtzGreen3D (pureImagCalderonWavenumber (κ : ℂ)) r r'‖ =
      Real.exp (-κ * euclidDist3 r r') / (4 * Real.pi * euclidDist3 r r') := by
  rw [norm_helmholtzGreen3D_of_ne _ hne, pureImagCalderonWavenumber_ofReal_im]

end HelmholtzGreen

/-! ### Curvilinear Quadrilateral Surface Patches and Surface Piola Mapping -/

section CurvilinearPatchAndPiola

/-- Parametric unit square $[0, 1]^2 \subset \mathbb{R}^2$ represented as `Fin 2 → ℝ`. -/
def unitParamSquare : Set (Fin 2 → ℝ) := {uv | uv 0 ∈ Set.Icc 0 1 ∧ uv 1 ∈ Set.Icc 0 1}
theorem unitParamSquare_def :
    unitParamSquare = {uv | uv 0 ∈ Set.Icc 0 1 ∧ uv 1 ∈ Set.Icc 0 1} := rfl
@[simp, grind =] theorem mem_unitParamSquare_iff (uv : Fin 2 → ℝ) :
    uv ∈ unitParamSquare ↔ uv 0 ∈ Set.Icc 0 1 ∧ uv 1 ∈ Set.Icc 0 1 := Iff.rfl

/-- A curvilinear quadrilateral surface patch parameterized by $\mathbf{s}_a : \mathbb{R}^2 \to
\mathbb{R}^3$. -/
@[ext] structure CurvilinearPatch where
  /-- Parametric chart $\mathbf{s}_a(u, v) \in \mathbb{R}^3$. -/
  chart : (Fin 2 → ℝ) → (Fin 3 → ℝ)

namespace CurvilinearPatch

/-- Parametric $3 \times 2$ Jacobian matrix $\mathbf{J}(u, v) = D\mathbf{s}_a(u, v)$. -/
noncomputable def jacobian (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  TangentialCalculus.paramJacobian P.chart uv
theorem jacobian_def (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.jacobian uv = TangentialCalculus.paramJacobian P.chart uv := rfl
/-- First covariant tangent vector $\partial_u \mathbf{s}_a(u, v)$ (column `0` of `P.jacobian`). -/
noncomputable def tangentU (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ P.jacobian uv i 0
theorem tangentU_def (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.tangentU uv = fun i ↦ P.jacobian uv i 0 := rfl
@[simp, grind =] theorem tangentU_apply (P : CurvilinearPatch) (uv : Fin 2 → ℝ) (i : Fin 3) :
    P.tangentU uv i = P.jacobian uv i 0 := rfl
/-- Second covariant tangent vector $\partial_v \mathbf{s}_a(u, v)$ (column `1` of `P.jacobian`). -/
noncomputable def tangentV (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ P.jacobian uv i 1
theorem tangentV_def (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.tangentV uv = fun i ↦ P.jacobian uv i 1 := rfl
@[simp, grind =] theorem tangentV_apply (P : CurvilinearPatch) (uv : Fin 2 → ℝ) (i : Fin 3) :
    P.tangentV uv i = P.jacobian uv i 1 := rfl
/-- Unnormalized surface normal vector $\partial_u \mathbf{s}_a \times \partial_v \mathbf{s}_a$. -/
noncomputable def normalVec (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : Fin 3 → ℝ :=
  crossProduct (P.tangentU uv) (P.tangentV uv)
theorem normalVec_def (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.normalVec uv = crossProduct (P.tangentU uv) (P.tangentV uv) := rfl

/-- Surface area density $D(u, v) = \|\partial_u \mathbf{s}_a \times \partial_v \mathbf{s}_a\|$. -/
noncomputable def areaDensity (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (dotProduct (P.normalVec uv) (P.normalVec uv))
theorem areaDensity_def (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.areaDensity uv = Real.sqrt (dotProduct (P.normalVec uv) (P.normalVec uv)) := rfl
/-- Nonnegativity of `P.areaDensity uv`. -/
theorem areaDensity_nonneg (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : 0 ≤ P.areaDensity uv :=
  Real.sqrt_nonneg _
/-- Squared area density equals `normalVec ⬝ᵥ normalVec`. -/
theorem sq_areaDensity (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.areaDensity uv ^ 2 = dotProduct (P.normalVec uv) (P.normalVec uv) :=
  Real.sq_sqrt (dotProduct_self_nonneg3 (P.normalVec uv))
/-- Lagrange identity bridging `P.areaDensity` to `(TangentialCalculus.metricTensor J).det`. -/
theorem sq_areaDensity_eq_det_metricTensor (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.areaDensity uv ^ 2 = (TangentialCalculus.metricTensor (P.jacobian uv)).det := by
  rw [sq_areaDensity, normalVec_def, tangentU_def, tangentV_def,
    ← TangentialCalculus.det_metricTensor_eq_dotProduct_crossProduct]
@[simp, grind =] theorem areaDensity_eq_zero_iff (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.areaDensity uv = 0 ↔ P.normalVec uv = 0 := by
  rw [areaDensity_def, Real.sqrt_eq_zero (dotProduct_self_nonneg3 (P.normalVec uv)),
    dotProduct_self_eq_zero]
@[simp, grind =] theorem areaDensity_pos_iff (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    0 < P.areaDensity uv ↔ P.normalVec uv ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (P.areaDensity_nonneg uv), ne_comm, Ne,
    areaDensity_eq_zero_iff]

/-- Surface unit normal $\mathbf{n}(u, v)$ via `TangentialCalculus.explicitUnitNormal`. -/
noncomputable def unitNormal (P : CurvilinearPatch) (uv : Fin 2 → ℝ) : Fin 3 → ℝ :=
  TangentialCalculus.explicitUnitNormal (P.jacobian uv)
theorem unitNormal_def (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.unitNormal uv = TangentialCalculus.explicitUnitNormal (P.jacobian uv) := rfl
/-- Explicit scaling formula `P.unitNormal uv = (P.areaDensity uv)⁻¹ • P.normalVec uv`. -/
theorem unitNormal_eq_inv_areaDensity_smul_normalVec (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.unitNormal uv = (P.areaDensity uv)⁻¹ • P.normalVec uv := by
  rw [unitNormal_def, TangentialCalculus.explicitUnitNormal_def, areaDensity_def, normalVec_def,
    tangentU_def, tangentV_def]
/-- Whenever `P.normalVec uv ≠ 0`, `P.unitNormal uv` satisfies `TangentialCalculus.IsUnitNormal`. -/
theorem isUnitNormal_unitNormal (P : CurvilinearPatch) {uv : Fin 2 → ℝ}
    (hreg : P.normalVec uv ≠ 0) : TangentialCalculus.IsUnitNormal (P.unitNormal uv) :=
  TangentialCalculus.isUnitNormal_explicitUnitNormal hreg

/-- Regularity of a curvilinear patch on `[0, 1]²`. -/
def IsRegular (P : CurvilinearPatch) : Prop :=
  DifferentiableOn ℝ P.chart unitParamSquare ∧ ∀ uv ∈ unitParamSquare, P.normalVec uv ≠ 0
theorem isRegular_def (P : CurvilinearPatch) : P.IsRegular ↔
    DifferentiableOn ℝ P.chart unitParamSquare ∧ ∀ uv ∈ unitParamSquare, P.normalVec uv ≠ 0 :=
  Iff.rfl
@[simp, grind =] theorem isRegular_iff (P : CurvilinearPatch) : P.IsRegular ↔
    DifferentiableOn ℝ P.chart unitParamSquare ∧ ∀ uv ∈ unitParamSquare, P.normalVec uv ≠ 0 :=
  Iff.rfl
/-- Lower-Lipschitz chart coercivity on `unitParamSquare` ensuring weak singularity integrability.
-/
def IsCoerciveChart (P : CurvilinearPatch) : Prop :=
  ∃ c > 0, ∀ uv ∈ unitParamSquare, ∀ uv' ∈ unitParamSquare,
    c * max |uv 0 - uv' 0| |uv 1 - uv' 1| ≤ euclidDist3 (P.chart uv) (P.chart uv')
theorem isCoerciveChart_def (P : CurvilinearPatch) : P.IsCoerciveChart ↔
    ∃ c > 0, ∀ uv ∈ unitParamSquare, ∀ uv' ∈ unitParamSquare,
      c * max |uv 0 - uv' 0| |uv 1 - uv' 1| ≤ euclidDist3 (P.chart uv) (P.chart uv') := Iff.rfl

/-- Expansion of `P.jacobian uv *ᵥ w` in `(P.tangentU, P.tangentV)`. -/
theorem jacobian_mulVec_eq (P : CurvilinearPatch) (uv : Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    P.jacobian uv *ᵥ w = w 0 • P.tangentU uv + w 1 • P.tangentV uv := by
  ext i; simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
/-- **Surface Piola mapping** $\mathbf{f}(\mathbf{r}) = D(u, v)^{-1} \mathbf{J}(u, v)
\hat{\mathbf{f}}(u, v)$ (`\eqref{fnMap}`). -/
noncomputable def piolaMap (P : CurvilinearPatch) (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (uv : Fin 2 → ℝ) : Fin 3 → ℝ := (P.areaDensity uv)⁻¹ • (P.jacobian uv *ᵥ fhat uv)
theorem piolaMap_def (P : CurvilinearPatch) (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) :
    P.piolaMap fhat uv = (P.areaDensity uv)⁻¹ • (P.jacobian uv *ᵥ fhat uv) := rfl
/-- At a regular point, `P.areaDensity uv • P.piolaMap fhat uv = P.jacobian uv *ᵥ fhat uv`. -/
theorem areaDensity_smul_piolaMap (P : CurvilinearPatch) (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    {uv : Fin 2 → ℝ} (hreg : P.normalVec uv ≠ 0) :
    P.areaDensity uv • P.piolaMap fhat uv = P.jacobian uv *ᵥ fhat uv := by
  rw [piolaMap_def, smul_smul, mul_inv_cancel₀ ((P.areaDensity_pos_iff uv).mpr hreg).ne', one_smul]
/-- Additivity of the surface Piola mapping. -/
theorem piolaMap_add (P : CurvilinearPatch) (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (uv : Fin 2 → ℝ) : P.piolaMap (fhat + ghat) uv = P.piolaMap fhat uv + P.piolaMap ghat uv := by
  rw [piolaMap_def, Pi.add_apply, mulVec_add, smul_add, ← piolaMap_def, ← piolaMap_def]
/-- Scalar homogeneity of the surface Piola mapping. -/
theorem piolaMap_smul (P : CurvilinearPatch) (c : ℝ) (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (uv : Fin 2 → ℝ) : P.piolaMap (c • fhat) uv = c • P.piolaMap fhat uv := by
  rw [piolaMap_def, Pi.smul_apply, mulVec_smul, smul_comm, ← piolaMap_def]
@[simp, grind =] theorem piolaMap_zero (P : CurvilinearPatch) (uv : Fin 2 → ℝ) :
    P.piolaMap 0 uv = 0 := by rw [piolaMap_def, Pi.zero_apply, mulVec_zero, smul_zero]
@[simp, grind =] theorem dotProduct_unitNormal_piolaMap (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) :
    dotProduct (P.unitNormal uv) (P.piolaMap fhat uv) = 0 := by
  rw [piolaMap_def, jacobian_mulVec_eq, dotProduct_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_comm (P.unitNormal uv) (P.tangentU uv),
    dotProduct_comm (P.unitNormal uv) (P.tangentV uv), unitNormal_def, tangentU_def, tangentV_def,
    TangentialCalculus.dotProduct_col0_explicitUnitNormal,
    TangentialCalculus.dotProduct_col1_explicitUnitNormal]; simp
/-- Every Piola-mapped vector satisfies `TangentialCalculus.IsTangentialVec`. -/
theorem isTangentialVec_piolaMap (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) :
    TangentialCalculus.IsTangentialVec (P.unitNormal uv) (P.piolaMap fhat uv) :=
  P.dotProduct_unitNormal_piolaMap fhat uv

end CurvilinearPatch

/-! #### Two Genuine Instantiated Surface Patches: Flat Plate and Curved Paraboloid -/

private def coordCLM (k : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k
private lemma fderiv_mul_coord (c : ℝ) (k a : Fin 2) (uv : Fin 2 → ℝ) :
    fderiv ℝ (fun s : Fin 2 → ℝ ↦ c * s k) uv (Pi.single a 1) = if a = k then c else 0 := by
  have hd : HasFDerivAt (fun s : Fin 2 → ℝ ↦ c * s k) (c • coordCLM k) uv :=
    (coordCLM k).hasFDerivAt.const_mul c
  rw [hd.fderiv]; simp [coordCLM, Pi.single_apply, eq_comm]
private lemma mul_max_abs_le_sqrt_sq {c lx ly du dv dz : ℝ} (hc : 0 ≤ c) (hlx : c ≤ lx)
    (hly : c ≤ ly) :
    c * max |du| |dv| ≤ Real.sqrt ((lx * du) ^ 2 + (ly * dv) ^ 2 + dz ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases le_total |dv| |du| with h | h
  · rw [max_eq_left h]
    have h1 : (c * |du|) ^ 2 ≤ (lx * du) ^ 2 := (pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hlx (abs_nonneg _)) 2).trans_eq (by rw [mul_pow, sq_abs, mul_pow])
    linarith [sq_nonneg (ly * dv), sq_nonneg dz]
  · rw [max_eq_right h]
    have h1 : (c * |dv|) ^ 2 ≤ (ly * dv) ^ 2 := (pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hly (abs_nonneg _)) 2).trans_eq (by rw [mul_pow, sq_abs, mul_pow])
    linarith [sq_nonneg (lx * du), sq_nonneg dz]

/-- Flat rectangular plate patch $\mathbf{s}(u, v) = (l_x u, l_y v, 0)$ of edge lengths $l_x, l_y$.
-/
def flatPlatePatch (lx ly : ℝ) : CurvilinearPatch where chart := fun uv ↦ ![lx * uv 0, ly * uv 1, 0]
theorem flatPlatePatch_chart (lx ly : ℝ) (uv : Fin 2 → ℝ) :
    (flatPlatePatch lx ly).chart uv = ![lx * uv 0, ly * uv 1, 0] := rfl
private lemma flatPlatePatch_jacobian_apply (lx ly : ℝ) (uv : Fin 2 → ℝ) (i : Fin 3) (a : Fin 2) :
    (flatPlatePatch lx ly).jacobian uv i a =
      match i with | 0 => if a = 0 then lx else 0 | 1 => if a = 1 then ly else 0 | 2 => 0 := by
  rw [CurvilinearPatch.jacobian_def, TangentialCalculus.paramJacobian_apply]
  fin_cases i <;> [exact fderiv_mul_coord lx 0 a uv; exact fderiv_mul_coord ly 1 a uv;
    simp [flatPlatePatch_chart]]
@[simp, grind =] theorem flatPlatePatch_tangentU (lx ly : ℝ) (uv : Fin 2 → ℝ) :
    (flatPlatePatch lx ly).tangentU uv = ![lx, 0, 0] := by
  ext i; fin_cases i <;> simp [CurvilinearPatch.tangentU_apply, flatPlatePatch_jacobian_apply]
@[simp, grind =] theorem flatPlatePatch_tangentV (lx ly : ℝ) (uv : Fin 2 → ℝ) :
    (flatPlatePatch lx ly).tangentV uv = ![0, ly, 0] := by
  ext i; fin_cases i <;> simp [CurvilinearPatch.tangentV_apply, flatPlatePatch_jacobian_apply]
@[simp, grind =] theorem flatPlatePatch_normalVec (lx ly : ℝ) (uv : Fin 2 → ℝ) :
    (flatPlatePatch lx ly).normalVec uv = ![0, 0, lx * ly] := by
  rw [CurvilinearPatch.normalVec_def, flatPlatePatch_tangentU, flatPlatePatch_tangentV, cross_apply]
  ext i; fin_cases i <;> simp
/-- For $l_x > 0$ and $l_y > 0$, `flatPlatePatch lx ly` has constant area density $l_x l_y$. -/
theorem flatPlatePatch_areaDensity {lx ly : ℝ} (hlx : 0 < lx) (hly : 0 < ly) (uv : Fin 2 → ℝ) :
    (flatPlatePatch lx ly).areaDensity uv = lx * ly := by
  rw [CurvilinearPatch.areaDensity_def, flatPlatePatch_normalVec]
  have hdot : dotProduct (![0, 0, lx * ly] : Fin 3 → ℝ) ![0, 0, lx * ly] = (lx * ly) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hdot, Real.sqrt_sq (mul_pos hlx hly).le]
/-- For $l_x > 0$ and $l_y > 0$, `flatPlatePatch lx ly` has constant unit normal `![0, 0, 1]`. -/
theorem flatPlatePatch_unitNormal {lx ly : ℝ} (hlx : 0 < lx) (hly : 0 < ly) (uv : Fin 2 → ℝ) :
    (flatPlatePatch lx ly).unitNormal uv = ![0, 0, 1] := by
  rw [CurvilinearPatch.unitNormal_eq_inv_areaDensity_smul_normalVec,
    flatPlatePatch_areaDensity hlx hly, flatPlatePatch_normalVec]
  ext i; fin_cases i <;> [simp; simp; exact inv_mul_cancel₀ (mul_pos hlx hly).ne']
/-- `flatPlatePatch lx ly` satisfies `IsRegular` whenever $l_x > 0$ and $l_y > 0$. -/
theorem isRegular_flatPlatePatch {lx ly : ℝ} (hlx : 0 < lx) (hly : 0 < ly) :
    (flatPlatePatch lx ly).IsRegular := by
  refine ⟨Differentiable.differentiableOn (differentiable_pi.mpr fun i ↦ ?_), fun uv _ h0 ↦
    (mul_pos hlx hly).ne' (by simpa [flatPlatePatch_normalVec] using congrFun h0 2)⟩
  fin_cases i <;> [exact (coordCLM 0).differentiable.const_mul lx;
    exact (coordCLM 1).differentiable.const_mul ly; exact differentiable_const 0]
/-- `flatPlatePatch lx ly` satisfies `IsCoerciveChart` whenever $l_x > 0$ and $l_y > 0$. -/
theorem isCoerciveChart_flatPlatePatch {lx ly : ℝ} (hlx : 0 < lx) (hly : 0 < ly) :
    (flatPlatePatch lx ly).IsCoerciveChart := by
  refine ⟨min lx ly, lt_min hlx hly, fun uv _ uv' _ ↦ ?_⟩
  rw [euclidDist3_def, flatPlatePatch_chart, flatPlatePatch_chart]
  have hdot : dotProduct ((![lx * uv 0, ly * uv 1, 0] : Fin 3 → ℝ) - ![lx * uv' 0, ly * uv' 1, 0])
      ((![lx * uv 0, ly * uv 1, 0] : Fin 3 → ℝ) - ![lx * uv' 0, ly * uv' 1, 0]) =
      (lx * (uv 0 - uv' 0)) ^ 2 + (ly * (uv 1 - uv' 1)) ^ 2 + 0 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot]; exact mul_max_abs_le_sqrt_sq (lt_min hlx hly).le (min_le_left _ _) (min_le_right _ _)

/-- Genuinely curved non-flat paraboloid patch $\mathbf{s}(u, v) = (u, v, \frac{1}{2}(u^2 + v^2))$.
-/
noncomputable def curvedParaboloidPatch : CurvilinearPatch where
  chart := fun uv ↦ ![uv 0, uv 1, (uv 0 ^ 2 + uv 1 ^ 2) / 2]
theorem curvedParaboloidPatch_chart (uv : Fin 2 → ℝ) :
    curvedParaboloidPatch.chart uv = ![uv 0, uv 1, (uv 0 ^ 2 + uv 1 ^ 2) / 2] := rfl
private lemma hasFDerivAt_paraboloidZ (uv : Fin 2 → ℝ) :
    HasFDerivAt (fun s : Fin 2 → ℝ ↦ (s 0 ^ 2 + s 1 ^ 2) / 2)
      (uv 0 • coordCLM 0 + uv 1 • coordCLM 1) uv := by
  have h0 := (coordCLM 0).hasFDerivAt (x := uv); have h1 := (coordCLM 1).hasFDerivAt (x := uv)
  convert ((h0.mul h0).fun_add (h1.mul h1)).const_mul (1 / 2 : ℝ) using 1
  · funext s; simp [coordCLM]; ring
  · ext w; simp [coordCLM]; ring
private lemma curvedParaboloidPatch_jacobian_apply (uv : Fin 2 → ℝ) (i : Fin 3) (a : Fin 2) :
    curvedParaboloidPatch.jacobian uv i a = match i with
      | 0 => if a = 0 then 1 else 0 | 1 => if a = 1 then 1 else 0
      | 2 => if a = 0 then uv 0 else uv 1 := by
  rw [CurvilinearPatch.jacobian_def, TangentialCalculus.paramJacobian_apply]
  fin_cases i
  · simpa [curvedParaboloidPatch_chart, one_mul] using (fderiv_mul_coord 1 0 a uv)
  · simpa [curvedParaboloidPatch_chart, one_mul] using (fderiv_mul_coord 1 1 a uv)
  · change fderiv ℝ (fun s : Fin 2 → ℝ ↦ (s 0 ^ 2 + s 1 ^ 2) / 2) uv (Pi.single a 1) = _
    rw [(hasFDerivAt_paraboloidZ uv).fderiv]; fin_cases a <;> simp [coordCLM]
@[simp, grind =] theorem curvedParaboloidPatch_tangentU (uv : Fin 2 → ℝ) :
    curvedParaboloidPatch.tangentU uv = ![1, 0, uv 0] := by
  ext i; fin_cases i <;>
    simp [CurvilinearPatch.tangentU_apply, curvedParaboloidPatch_jacobian_apply]
@[simp, grind =] theorem curvedParaboloidPatch_tangentV (uv : Fin 2 → ℝ) :
    curvedParaboloidPatch.tangentV uv = ![0, 1, uv 1] := by
  ext i; fin_cases i <;>
    simp [CurvilinearPatch.tangentV_apply, curvedParaboloidPatch_jacobian_apply]
@[simp, grind =] theorem curvedParaboloidPatch_normalVec (uv : Fin 2 → ℝ) :
    curvedParaboloidPatch.normalVec uv = ![-uv 0, -uv 1, 1] := by
  rw [CurvilinearPatch.normalVec_def, curvedParaboloidPatch_tangentU,
    curvedParaboloidPatch_tangentV, cross_apply]; ext i; fin_cases i <;> simp
/-- `curvedParaboloidPatch.normalVec uv` is everywhere nonzero on $\mathbb{R}^2$. -/
theorem curvedParaboloidPatch_normalVec_ne_zero (uv : Fin 2 → ℝ) :
    curvedParaboloidPatch.normalVec uv ≠ 0 := fun h0 ↦ by
  have h2 := congrFun h0 2; rw [curvedParaboloidPatch_normalVec] at h2; norm_num at h2
/-- Area density of `curvedParaboloidPatch`: $D(u, v) = \sqrt{1 + u^2 + v^2}$. -/
@[simp, grind =] theorem curvedParaboloidPatch_areaDensity (uv : Fin 2 → ℝ) :
    curvedParaboloidPatch.areaDensity uv = Real.sqrt (1 + uv 0 ^ 2 + uv 1 ^ 2) := by
  rw [CurvilinearPatch.areaDensity_def, curvedParaboloidPatch_normalVec]
  congr 1; simp [dotProduct, Fin.sum_univ_three]; ring
/-- Non-flatness witness: `curvedParaboloidPatch` has nonconstant unit normal. -/
theorem curvedParaboloidPatch_unitNormal_nonconst :
    curvedParaboloidPatch.unitNormal ![0, 0] ≠ curvedParaboloidPatch.unitNormal ![1, 0] := by
  intro heq; have h0 := congrFun heq 0
  rw [CurvilinearPatch.unitNormal_eq_inv_areaDensity_smul_normalVec,
    CurvilinearPatch.unitNormal_eq_inv_areaDensity_smul_normalVec,
    curvedParaboloidPatch_areaDensity, curvedParaboloidPatch_areaDensity,
    curvedParaboloidPatch_normalVec, curvedParaboloidPatch_normalVec] at h0
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, neg_zero, mul_zero] at h0
  exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') (by norm_num) h0.symm
/-- `curvedParaboloidPatch` is globally differentiable and satisfies `IsRegular`. -/
theorem isRegular_curvedParaboloidPatch : curvedParaboloidPatch.IsRegular := by
  refine ⟨Differentiable.differentiableOn (differentiable_pi.mpr fun i ↦ ?_),
    fun uv _ ↦ curvedParaboloidPatch_normalVec_ne_zero uv⟩
  fin_cases i <;> [exact (coordCLM 0).differentiable; exact (coordCLM 1).differentiable;
    exact fun uv ↦ (hasFDerivAt_paraboloidZ uv).differentiableAt]
/-- `curvedParaboloidPatch` satisfies `IsCoerciveChart` with constant `c = 1`. -/
theorem isCoerciveChart_curvedParaboloidPatch : curvedParaboloidPatch.IsCoerciveChart := by
  refine ⟨1, one_pos, fun uv _ uv' _ ↦ ?_⟩
  rw [euclidDist3_def, curvedParaboloidPatch_chart, curvedParaboloidPatch_chart]
  have hdot : dotProduct
      ((![uv 0, uv 1, (uv 0 ^ 2 + uv 1 ^ 2) / 2] : Fin 3 → ℝ) -
        ![uv' 0, uv' 1, (uv' 0 ^ 2 + uv' 1 ^ 2) / 2])
      ((![uv 0, uv 1, (uv 0 ^ 2 + uv 1 ^ 2) / 2] : Fin 3 → ℝ) -
        ![uv' 0, uv' 1, (uv' 0 ^ 2 + uv' 1 ^ 2) / 2]) =
      (1 * (uv 0 - uv' 0)) ^ 2 + (1 * (uv 1 - uv' 1)) ^ 2 +
        ((uv 0 ^ 2 + uv 1 ^ 2) / 2 - (uv' 0 ^ 2 + uv' 1 ^ 2) / 2) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot]; exact mul_max_abs_le_sqrt_sq zero_le_one le_rfl le_rfl

/-! #### Pointwise & Integral Geometry-Independence of Mixed Gram Matrix (`\eqref{Gparam}`) -/

/-- Parametric skew-symmetric pairing $v_0 w_1 - v_1 w_0$ on $\mathbb{R}^2$. -/
def paramSkewPair (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0
theorem paramSkewPair_def (v w : Fin 2 → ℝ) : paramSkewPair v w = v 0 * w 1 - v 1 * w 0 := rfl
/-- Cross-product representation of `paramSkewPair` with respect to `![0, 0, 1]`. -/
theorem paramSkewPair_eq_dotProduct_cross (v w : Fin 2 → ℝ) :
    paramSkewPair v w = dotProduct (crossProduct ![0, 0, 1] ![v 0, v 1, 0]) ![w 0, w 1, 0] := by
  simp [paramSkewPair_def, cross_apply, dotProduct, Fin.sum_univ_three]; ring
private lemma dotProduct_cross_linComb (tu tv : Fin 3 → ℝ) (a b : Fin 2 → ℝ) :
    dotProduct (crossProduct (crossProduct tu tv) (a 0 • tu + a 1 • tv)) (b 0 • tu + b 1 • tv) =
      paramSkewPair a b * dotProduct (crossProduct tu tv) (crossProduct tu tv) := by
  simp [paramSkewPair_def, cross_apply, dotProduct, Fin.sum_univ_three]; ring
private lemma dotProduct_linComb_conormalU (tu tv : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    dotProduct (a 0 • tu + a 1 • tv) (crossProduct tv (crossProduct tu tv)) =
      a 0 * dotProduct (crossProduct tu tv) (crossProduct tu tv) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
private lemma dotProduct_linComb_conormalV (tu tv : Fin 3 → ℝ) (a : Fin 2 → ℝ) :
    dotProduct (a 0 • tu + a 1 • tv) (crossProduct (crossProduct tu tv) tu) =
      a 1 * dotProduct (crossProduct tu tv) (crossProduct tu tv) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- **Pointwise skew-pairing geometry independence** (`\eqref{Gparam}` integrand). -/
theorem CurvilinearPatch.dotProduct_cross_unitNormal_piolaMap_mul_areaDensity
    (P : CurvilinearPatch) (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {uv : Fin 2 → ℝ}
    (hreg : P.normalVec uv ≠ 0) :
    dotProduct (crossProduct (P.unitNormal uv) (P.piolaMap fhat uv)) (P.piolaMap ghat uv) *
        P.areaDensity uv = paramSkewPair (fhat uv) (ghat uv) := by
  have hD_ne : P.areaDensity uv ≠ 0 := ((P.areaDensity_pos_iff uv).mpr hreg).ne'
  rw [P.unitNormal_eq_inv_areaDensity_smul_normalVec, P.piolaMap_def, P.piolaMap_def,
    LinearMap.map_smul₂, map_smul, smul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, P.jacobian_mulVec_eq uv (fhat uv), P.jacobian_mulVec_eq uv (ghat uv),
    P.normalVec_def, dotProduct_cross_linComb, ← P.normalVec_def, ← P.sq_areaDensity]
  field_simp [hD_ne]

/-- Physical single-patch mixed Calderón Gram entry. -/
noncomputable def CurvilinearPatch.patchGramEntry (P : CurvilinearPatch)
    (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
    dotProduct (crossProduct (P.unitNormal ![u, v]) (P.piolaMap fhat ![u, v]))
      (P.piolaMap ghat ![u, v]) * P.areaDensity ![u, v]
theorem CurvilinearPatch.patchGramEntry_def (P : CurvilinearPatch)
    (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    P.patchGramEntry fhat ghat = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      dotProduct (crossProduct (P.unitNormal ![u, v]) (P.piolaMap fhat ![u, v]))
        (P.piolaMap ghat ![u, v]) * P.areaDensity ![u, v] := rfl
/-- Purely parametric mixed Calderón Gram entry (`\eqref{Gparam}`). -/
noncomputable def paramGramEntry (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, paramSkewPair (fhat ![u, v]) (ghat ![u, v])
theorem paramGramEntry_def (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : paramGramEntry fhat ghat =
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, paramSkewPair (fhat ![u, v]) (ghat ![u, v]) := rfl
/-- **Integral geometry independence of the mixed Calderón Gram entry (`\eqref{Gparam}`)**. -/
theorem CurvilinearPatch.patchGramEntry_eq_paramGramEntry (P : CurvilinearPatch)
    (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hreg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, P.normalVec ![u, v] ≠ 0) :
    P.patchGramEntry fhat ghat = paramGramEntry fhat ghat := by
  rw [CurvilinearPatch.patchGramEntry_def, paramGramEntry_def]
  refine intervalIntegral.integral_congr fun u hu ↦ intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu hv
  exact P.dotProduct_cross_unitNormal_piolaMap_mul_areaDensity fhat ghat (hreg u hu v hv)
/-- Regular-patch specialization of `patchGramEntry_eq_paramGramEntry`. -/
theorem CurvilinearPatch.IsRegular.patchGramEntry_eq_paramGramEntry {P : CurvilinearPatch}
    (hP : P.IsRegular) (fhat ghat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    P.patchGramEntry fhat ghat = paramGramEntry fhat ghat :=
  P.patchGramEntry_eq_paramGramEntry fhat ghat fun u hu v hv ↦ hP.2 ![u, v] ⟨hu, hv⟩

/-! #### Covariant–Contravariant Gradient Pairing, Piola Divergence & Edge Conormal Flux -/

/-- Parametric divergence $\partial_u \hat f_0(u, v) + \partial_v \hat f_1(u, v)$. -/
noncomputable def paramDiv (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) : ℝ :=
  deriv (fun u ↦ fhat ![u, uv 1] 0) (uv 0) + deriv (fun v ↦ fhat ![uv 0, v] 1) (uv 1)
theorem paramDiv_def (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) : paramDiv fhat uv =
    deriv (fun u ↦ fhat ![u, uv 1] 0) (uv 0) + deriv (fun v ↦ fhat ![uv 0, v] 1) (uv 1) := rfl
/-- Surface divergence $\nabla_\Gamma \cdot \mathbf{f} = D(u, v)^{-1}
\widehat{\mathrm{div}}\,\hat{\mathbf{f}}(u, v)$ of a Piola-mapped vector field. -/
noncomputable def CurvilinearPatch.surfaceDiv (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) : ℝ :=
  (P.areaDensity uv)⁻¹ * paramDiv fhat uv
theorem CurvilinearPatch.surfaceDiv_def (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (uv : Fin 2 → ℝ) :
    P.surfaceDiv fhat uv = (P.areaDensity uv)⁻¹ * paramDiv fhat uv := rfl
/-- Piola surface-divergence density cancellation: `D * surfaceDiv = paramDiv`. -/
theorem CurvilinearPatch.areaDensity_mul_surfaceDiv (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {uv : Fin 2 → ℝ} (hreg : P.normalVec uv ≠ 0) :
    P.areaDensity uv * P.surfaceDiv fhat uv = paramDiv fhat uv := by
  rw [CurvilinearPatch.surfaceDiv_def, ← mul_assoc,
    mul_inv_cancel₀ ((P.areaDensity_pos_iff uv).mpr hreg).ne', one_mul]

/-- **Covariant–contravariant gradient pairing**: at a regular differentiable chart point `uv` and
differentiable $\varphi$,
`D * (piolaMap fhat ⬝ᵥ scalarTangentialGrad φ) = fhat ⬝ᵥ paramGrad (φ ∘ chart)`. -/
theorem CurvilinearPatch.areaDensity_mul_dotProduct_piolaMap_scalarTangentialGrad
    (P : CurvilinearPatch) (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {φ : (Fin 3 → ℝ) → ℝ}
    {uv : Fin 2 → ℝ} (hchart : DifferentiableAt ℝ P.chart uv) (hreg : P.normalVec uv ≠ 0)
    (hφ : DifferentiableAt ℝ φ (P.chart uv)) :
    P.areaDensity uv * dotProduct (P.piolaMap fhat uv)
      (TangentialCalculus.scalarTangentialGrad (P.unitNormal uv) φ (P.chart uv)) =
      dotProduct (fhat uv) (TangentialCalculus.paramGrad (φ ∘ P.chart) uv) := by
  have hexpl :=
    TangentialCalculus.explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad_explicitUnitNormal
      hφ hchart hreg
  rw [← smul_eq_mul, ← smul_dotProduct, P.areaDensity_smul_piolaMap fhat hreg, P.unitNormal_def,
    P.jacobian_def, ← hexpl, TangentialCalculus.explicitScalarTangentialGrad_def]
  set J := TangentialCalculus.paramJacobian P.chart uv; set G := TangentialCalculus.metricTensor J
  set g := TangentialCalculus.paramGrad (φ ∘ P.chart) uv
  have hGunit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp
    (TangentialCalculus.isUnit_metricTensor_of_cross_ne_zero hreg)
  have hJT : dotProduct (J *ᵥ fhat uv) (J *ᵥ (G⁻¹ *ᵥ g)) =
      dotProduct (fhat uv) (Jᵀ *ᵥ (J *ᵥ (G⁻¹ *ᵥ g))) := by
    calc dotProduct (J *ᵥ fhat uv) (J *ᵥ (G⁻¹ *ᵥ g))
        = dotProduct (fhat uv ᵥ* Jᵀ) (J *ᵥ (G⁻¹ *ᵥ g)) := by
          rw [← mulVec_transpose, transpose_transpose]
      _ = dotProduct (fhat uv) (Jᵀ *ᵥ (J *ᵥ (G⁻¹ *ᵥ g))) := (dotProduct_mulVec (fhat uv) Jᵀ _).symm
  rw [hJT, mulVec_mulVec, ← TangentialCalculus.metricTensor_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv G hGunit, one_mulVec]

/-- **First edge conormal flux cancellation**: pairing `P.piolaMap fhat uv` with
`P.tangentV uv × P.unitNormal uv` extracts `fhat uv 0`. -/
theorem CurvilinearPatch.dotProduct_piolaMap_conormalU (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {uv : Fin 2 → ℝ} (hreg : P.normalVec uv ≠ 0) :
    dotProduct (P.piolaMap fhat uv) (crossProduct (P.tangentV uv) (P.unitNormal uv)) =
      fhat uv 0 := by
  have hD : P.areaDensity uv ≠ 0 := ((P.areaDensity_pos_iff uv).mpr hreg).ne'
  rw [P.piolaMap_def, P.unitNormal_eq_inv_areaDensity_smul_normalVec, map_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, P.jacobian_mulVec_eq, P.normalVec_def,
    dotProduct_linComb_conormalU, ← P.normalVec_def, ← P.sq_areaDensity]; field_simp [hD]

/-- **Second edge conormal flux cancellation**: pairing `P.piolaMap fhat uv` with
`P.unitNormal uv × P.tangentU uv` extracts `fhat uv 1`. -/
theorem CurvilinearPatch.dotProduct_piolaMap_conormalV (P : CurvilinearPatch)
    (fhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {uv : Fin 2 → ℝ} (hreg : P.normalVec uv ≠ 0) :
    dotProduct (P.piolaMap fhat uv) (crossProduct (P.unitNormal uv) (P.tangentU uv)) =
      fhat uv 1 := by
  have hD : P.areaDensity uv ≠ 0 := ((P.areaDensity_pos_iff uv).mpr hreg).ne'
  rw [P.piolaMap_def, P.unitNormal_eq_inv_areaDensity_smul_normalVec, LinearMap.map_smul₂,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, P.jacobian_mulVec_eq,
    P.normalVec_def, dotProduct_linComb_conormalV, ← P.normalVec_def, ← P.sq_areaDensity]
  field_simp [hD]

end CurvilinearPatchAndPiola

/-! ### Multipatch Galerkin EFIE Matrices and Multiplicative Calderón Preconditioner -/

section MultipatchEFIE

/-- Product-space unit square $[0, 1] \times [0, 1] \subset \mathbb{R} \times \mathbb{R}$. -/
def unitSquare2D : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
theorem unitSquare2D_def : unitSquare2D = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl
/-- Canonical conversion of `(u, v) : ℝ × ℝ` to `![u, v] : Fin 2 → ℝ`. -/
def ofPair (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]
theorem ofPair_def (p : ℝ × ℝ) : ofPair p = ![p.1, p.2] := rfl
@[simp, grind =] theorem ofPair_zero (p : ℝ × ℝ) : ofPair p 0 = p.1 := rfl
@[simp, grind =] theorem ofPair_one (p : ℝ × ℝ) : ofPair p 1 = p.2 := rfl
/-- Membership of `ofPair p` in `unitParamSquare` is equivalent to `p ∈ unitSquare2D`. -/
@[grind =] theorem ofPair_mem_unitParamSquare_iff (p : ℝ × ℝ) :
    ofPair p ∈ unitParamSquare ↔ p ∈ unitSquare2D := Iff.rfl
private lemma continuous_ofPair : Continuous ofPair :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
private lemma volume_restrict_prod_unitSquare2D :
    (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict (unitSquare2D ×ˢ unitSquare2D) =
      (volume.restrict unitSquare2D).prod (volume.restrict unitSquare2D) := by
  rw [show (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) =
    (volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)) from rfl, Measure.prod_restrict]

/-! #### Genuine 2D Weak-Singularity Bochner Integrability of `helmholtzGreen3D` -/

private noncomputable def domKernel₁ (p q : ℝ × ℝ) : ℝ :=
  if |p.2 - q.2| ≤ |p.1 - q.1| then |p.1 - q.1|⁻¹ else 0
private lemma measurable_domKernel₁ :
    Measurable fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ domKernel₁ pq.1 pq.2 :=
  Measurable.ite (measurableSet_le (continuous_fst.snd.sub continuous_snd.snd).abs.measurable
    (continuous_fst.fst.sub continuous_snd.fst).abs.measurable)
    (continuous_fst.fst.sub continuous_snd.fst).abs.measurable.inv measurable_const
private lemma domKernel₁_nonneg (p q : ℝ × ℝ) : 0 ≤ domKernel₁ p q := by
  dsimp [domKernel₁]; split_ifs <;> positivity

private lemma integrable_domKernel₁_inner (p : ℝ × ℝ) :
    let μ1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Integrable (fun q : ℝ × ℝ ↦ domKernel₁ p q) (μ1.prod μ1) ∧
      (∫ q : ℝ × ℝ, ‖domKernel₁ p q‖ ∂(μ1.prod μ1)) ≤ 2 := by
  intro μ1
  have hmeas_q : Measurable fun q : ℝ × ℝ ↦ domKernel₁ p q :=
    measurable_domKernel₁.comp (measurable_const.prodMk measurable_id)
  have hslice : ∀ u' : ℝ, Integrable (fun v' : ℝ ↦ domKernel₁ p (u', v')) μ1 ∧
      (∫ v' : ℝ, ‖domKernel₁ p (u', v')‖ ∂μ1) ≤ 2 := fun u' ↦ by
    set r := |p.1 - u'|
    let ind : ℝ → ℝ := (Set.Icc (p.2 - r) (p.2 + r)).indicator fun _ ↦ r⁻¹
    have hind_int : Integrable ind volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    have hle : ∀ v' : ℝ, ‖domKernel₁ p (u', v')‖ ≤ ind v' := fun v' ↦ by
      rw [Real.norm_of_nonneg (domKernel₁_nonneg p (u', v'))]
      dsimp [domKernel₁, ind]; split_ifs with hv
      · rw [abs_sub_comm, abs_sub_le_iff] at hv
        rw [Set.indicator_of_mem (⟨by linarith [hv.2], by linarith [hv.1]⟩ :
          v' ∈ Set.Icc (p.2 - r) (p.2 + r))]
      · exact Set.indicator_nonneg (fun _ _ ↦ by positivity) v'
    have hint_v : Integrable (fun v' : ℝ ↦ domKernel₁ p (u', v')) μ1 :=
      (hind_int.mono_measure Measure.restrict_le_self).mono'
        (hmeas_q.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall hle)
    refine ⟨hint_v, (integral_mono hint_v.norm (hind_int.mono_measure Measure.restrict_le_self)
      hle).trans ((integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun v' ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) v')
      hind_int).trans ?_)⟩
    rw [integral_indicator_const r⁻¹ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith [abs_nonneg (p.1 - u')]), smul_eq_mul,
      show p.2 + r - (p.2 - r) = 2 * r by ring]
    by_cases hr : r = 0 <;> [simp [hr]; exact (mul_inv_cancel_right₀ hr 2).le]
  have hint_u : Integrable (fun u' : ℝ ↦ ∫ v' : ℝ, ‖domKernel₁ p (u', v')‖ ∂μ1) μ1 :=
    Integrable.of_bound hmeas_q.aestronglyMeasurable.norm.integral_prod_right' 2
      (Filter.Eventually.of_forall fun u' ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact (hslice u').2)
  have hint_prod := (integrable_prod_iff hmeas_q.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun u' ↦ (hslice u').1, hint_u⟩
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod _ hint_prod.norm]
  refine (integral_mono hint_u (integrable_const 2) fun u' ↦ (hslice u').2).trans_eq ?_
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- Two-dimensional weak-singularity integrability of $(\max(|u - u'|, |v - v'|))^{-1}$ over
$[0, 1]^2 \times [0, 1]^2$. -/
theorem integrableOn_inv_sup_dist : IntegrableOn
    (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (max |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2|)⁻¹)
    (unitSquare2D ×ˢ unitSquare2D) := by
  let μ1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1); let μ2 : Measure (ℝ × ℝ) := μ1.prod μ1
  have hμ2 : (volume : Measure (ℝ × ℝ)).restrict unitSquare2D = μ2 := by
    rw [unitSquare2D_def, show (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl, ← Measure.prod_restrict]
  rw [IntegrableOn, volume_restrict_prod_unitSquare2D, hμ2]
  have h1 : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ domKernel₁ pq.1 pq.2) (μ2.prod μ2) :=
    (integrable_prod_iff measurable_domKernel₁.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun p ↦ (integrable_domKernel₁_inner p).1,
        Integrable.of_bound measurable_domKernel₁.aestronglyMeasurable.norm.integral_prod_right' 2
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            exact (integrable_domKernel₁_inner p).2)⟩
  let dom₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun pq ↦ domKernel₁ pq.1.swap pq.2.swap
  have hm2 : Measurable dom₂ := measurable_domKernel₁.comp
    ((continuous_fst.snd.prodMk continuous_fst.fst).measurable.prodMk
      (continuous_snd.snd.prodMk continuous_snd.fst).measurable)
  have h2 : Integrable dom₂ (μ2.prod μ2) := (integrable_prod_iff hm2.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun p ↦
      integrable_swap_iff.mpr (integrable_domKernel₁_inner p.swap).1,
      Integrable.of_bound hm2.aestronglyMeasurable.norm.integral_prod_right' 2
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            integral_prod_swap (fun q : ℝ × ℝ ↦ ‖domKernel₁ p.swap q‖)]
          exact (integrable_domKernel₁_inner p.swap).2)⟩
  refine (h1.add h2).mono' (((continuous_fst.fst.sub continuous_snd.fst).abs.max
    (continuous_fst.snd.sub continuous_snd.snd).abs).measurable.inv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun pq ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_max_of_le_left (abs_nonneg _))), Pi.add_apply]
  rcases le_total |pq.1.2 - pq.2.2| |pq.1.1 - pq.2.1| with hle | hle
  · rw [max_eq_left hle]; have hnn := domKernel₁_nonneg pq.1.swap pq.2.swap
    have heq : domKernel₁ pq.1 pq.2 = |pq.1.1 - pq.2.1|⁻¹ := by simp [domKernel₁, hle]
    change |pq.1.1 - pq.2.1|⁻¹ ≤ domKernel₁ pq.1 pq.2 + domKernel₁ pq.1.swap pq.2.swap; linarith
  · rw [max_eq_right hle]; have hnn := domKernel₁_nonneg pq.1 pq.2
    have heq : domKernel₁ pq.1.swap pq.2.swap = |pq.1.2 - pq.2.2|⁻¹ := by simp [domKernel₁, hle]
    change |pq.1.2 - pq.2.2|⁻¹ ≤ domKernel₁ pq.1 pq.2 + domKernel₁ pq.1.swap pq.2.swap; linarith

private lemma continuousOn_chartPair {P Q : CurvilinearPatch}
    (hP : ContinuousOn P.chart unitParamSquare) (hQ : ContinuousOn Q.chart unitParamSquare) :
    ContinuousOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (P.chart (ofPair pq.1), Q.chart (ofPair pq.2)))
      (unitSquare2D ×ˢ unitSquare2D) :=
  (hP.comp (continuous_ofPair.comp continuous_fst).continuousOn fun pq
    (hpq : pq ∈ unitSquare2D ×ˢ unitSquare2D) ↦ (ofPair_mem_unitParamSquare_iff pq.1).mpr
    hpq.1).prodMk (hQ.comp (continuous_ofPair.comp continuous_snd).continuousOn fun pq
    (hpq : pq ∈ unitSquare2D ×ˢ unitSquare2D) ↦ (ofPair_mem_unitParamSquare_iff pq.2).mpr hpq.2)

private lemma aestronglyMeasurable_helmholtzGreen3D_pair (k : ℂ) {P Q : CurvilinearPatch}
    (hP : ContinuousOn P.chart unitParamSquare) (hQ : ContinuousOn Q.chart unitParamSquare) :
    AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      helmholtzGreen3D k (P.chart (ofPair pq.1)) (Q.chart (ofPair pq.2)))
      (volume.restrict (unitSquare2D ×ˢ unitSquare2D)) := by
  let S := unitSquare2D ×ˢ unitSquare2D
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  let F := fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (P.chart (ofPair pq.1), Q.chart (ofPair pq.2))
  have hF : ContinuousOn F S := continuousOn_chartPair hP hQ
  obtain ⟨W, hW_open, hW_eq⟩ :=
    continuousOn_iff'.mp hF {rr' | rr'.1 ≠ rr'.2} (isOpen_ne_fun continuous_fst continuous_snd)
  let N := F ⁻¹' {rr' | rr'.1 ≠ rr'.2} ∩ S
  have hN_meas : MeasurableSet N := by
    rw [show N = W ∩ S from hW_eq]; exact hW_open.measurableSet.inter hS_meas
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun pq ↦
    Complex.exp (-Complex.I * k * (euclidDist3 (F pq).1 (F pq).2 : ℂ)) /
      ((4 * Real.pi * euclidDist3 (F pq).1 (F pq).2 : ℝ) : ℂ)
  have hdistN : ContinuousOn (fun pq ↦ euclidDist3 (F pq).1 (F pq).2) N :=
    continuous_euclidDist3.comp_continuousOn (hF.mono Set.inter_subset_right)
  have hg_cont : ContinuousOn g N :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hdistN))).div
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hdistN)) fun pq hpq ↦
        Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos)
          ((euclidDist3_pos_iff _ _).mpr hpq.1)).ne'
  refine (((aestronglyMeasurable_indicator_iff hN_meas).mpr
    (hg_cont.aestronglyMeasurable hN_meas)).mono_measure Measure.restrict_le_self).congr
    ((ae_restrict_mem hS_meas).mono fun pq hpq ↦ ?_)
  dsimp only; by_cases hne : P.chart (ofPair pq.1) = Q.chart (ofPair pq.2)
  · have hnot : pq ∉ N := fun h ↦ h.1 hne; rw [Set.indicator_of_notMem hnot]; simp [hne]
  · have hmem : pq ∈ N := ⟨hne, hpq⟩; rw [Set.indicator_of_mem hmem, helmholtzGreen3D_of_ne k hne]

/-- **Self-patch weak-singularity integrability of `helmholtzGreen3D`**: on any continuous coercive
patch `P`, `helmholtzGreen3D k` is Bochner integrable over `unitSquare2D ×ˢ unitSquare2D`. -/
theorem integrableOn_helmholtzGreen3D_self (k : ℂ) {P : CurvilinearPatch}
    (hcont : ContinuousOn P.chart unitParamSquare) (hcoer : P.IsCoerciveChart) :
    IntegrableOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      helmholtzGreen3D k (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2)))
      (unitSquare2D ×ˢ unitSquare2D) := by
  rcases hcoer with ⟨c, hc, hlip⟩; let S := unitSquare2D ×ˢ unitSquare2D
  have hS_comp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn
    (continuous_euclidDist3.comp_continuousOn (continuousOn_chartPair hcont hcont))
  let C : ℝ := Real.exp (|k.im| * max M 0) / (4 * Real.pi * c)
  refine (integrableOn_inv_sup_dist.const_mul C).mono'
    (aestronglyMeasurable_helmholtzGreen3D_pair k hcont hcont)
    ((ae_restrict_mem hS_meas).mono fun pq hpq ↦ ?_)
  by_cases heq : pq.1 = pq.2
  · rcases pq with ⟨⟨u, v⟩, ⟨u', v'⟩⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
  · have hsup_pos : 0 < max |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2| := by
      by_contra hle; push Not at hle
      exact heq (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left _ _).trans hle)))
        (sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hle))))
    have hdist_ge := hlip (ofPair pq.1) hpq.1 (ofPair pq.2) hpq.2
    have hdist_pos : 0 < euclidDist3 (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2)) :=
      (mul_pos hc hsup_pos).trans_le hdist_ge
    rw [norm_helmholtzGreen3D_of_ne k ((euclidDist3_pos_iff _ _).mp hdist_pos)]
    have hm : ‖euclidDist3 (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2))‖ ≤ M := hM pq hpq
    rw [Real.norm_of_nonneg hdist_pos.le] at hm
    have hexp_le : Real.exp (k.im * euclidDist3 (P.chart (ofPair pq.1)) (P.chart (ofPair pq.2))) ≤
        Real.exp (|k.im| * max M 0) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self k.im) hdist_pos.le).trans
        (mul_le_mul_of_nonneg_left (hm.trans (le_max_left M 0)) (abs_nonneg k.im)))
    have h4pi : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    refine (div_le_div₀ (Real.exp_pos _).le hexp_le (mul_pos h4pi (mul_pos hc hsup_pos))
      (mul_le_mul_of_nonneg_left hdist_ge h4pi.le)).trans_eq (by dsimp [C]; ring)

/-! #### Complex Bilinear Vector Pairing & Multipatch Galerkin EFIE Matrices -/

/-- Symmetric complex bilinear dot product $\mathbf{a} \cdot \mathbf{b} = \sum_{i=0}^2 a_i b_i$. -/
def complexDot3 (a b : Fin 3 → ℂ) : ℂ := ∑ i : Fin 3, a i * b i
theorem complexDot3_def (a b : Fin 3 → ℂ) : complexDot3 a b = ∑ i : Fin 3, a i * b i := rfl
/-- Real-to-complex embedding of geometric surface vectors `Fin 3 → ℝ` into `Fin 3 → ℂ`. -/
def realVecToComplex (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i ↦ (v i : ℂ)
theorem realVecToComplex_def (v : Fin 3 → ℝ) : realVecToComplex v = fun i ↦ (v i : ℂ) := rfl
@[simp, grind =] theorem realVecToComplex_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    realVecToComplex v i = (v i : ℂ) := rfl
@[simp, grind =] theorem complexDot3_realVecToComplex (u v : Fin 3 → ℝ) :
    complexDot3 (realVecToComplex u) (realVecToComplex v) = ((dotProduct u v : ℝ) : ℂ) := by
  simp [complexDot3_def, dotProduct]

/-- Multipatch Galerkin **vector potential matrix** (`\eqref{singular}`). -/
noncomputable def vectorPotentialMatrix (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Matrix ι ι ℂ :=
  Matrix.of fun m n ↦ ∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D,
    helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
      ((dotProduct ((patches a).piolaMap (fhat m a) (ofPair p))
          ((patches b).piolaMap (fhat n b) (ofPair q)) *
        (patches b).areaDensity (ofPair q) * (patches a).areaDensity (ofPair p) : ℝ) : ℂ)
theorem vectorPotentialMatrix_def (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    vectorPotentialMatrix k patches fhat =
      Matrix.of fun m n ↦ ∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D,
        helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
          ((dotProduct ((patches a).piolaMap (fhat m a) (ofPair p))
              ((patches b).piolaMap (fhat n b) (ofPair q)) *
            (patches b).areaDensity (ofPair q) * (patches a).areaDensity (ofPair p) : ℝ) : ℂ) := rfl
@[simp, grind =] theorem vectorPotentialMatrix_apply (k : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m n : ι) :
    vectorPotentialMatrix k patches fhat m n =
      ∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D,
        helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
          ((dotProduct ((patches a).piolaMap (fhat m a) (ofPair p))
              ((patches b).piolaMap (fhat n b) (ofPair q)) *
            (patches b).areaDensity (ofPair q) * (patches a).areaDensity (ofPair p) : ℝ) : ℂ) := rfl

/-- Multipatch scalar-potential bilinear form on parametric charge densities. -/
noncomputable def scalarPotentialChargeForm (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    (q₁ q₂ : Fin nA → (Fin 2 → ℝ) → ℂ) : ℂ :=
  -∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D,
    helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
      (q₁ a (ofPair p) * q₂ b (ofPair q))
theorem scalarPotentialChargeForm_def (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    (q₁ q₂ : Fin nA → (Fin 2 → ℝ) → ℂ) : scalarPotentialChargeForm k patches q₁ q₂ =
    -∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D,
      helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
        (q₁ a (ofPair p) * q₂ b (ofPair q)) := rfl
@[simp, grind =] theorem scalarPotentialChargeForm_zero_left (k : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) (q₂ : Fin nA → (Fin 2 → ℝ) → ℂ) :
    scalarPotentialChargeForm k patches 0 q₂ = 0 := by simp [scalarPotentialChargeForm_def]
@[simp, grind =] theorem scalarPotentialChargeForm_zero_right (k : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch) (q₁ : Fin nA → (Fin 2 → ℝ) → ℂ) :
    scalarPotentialChargeForm k patches q₁ 0 = 0 := by simp [scalarPotentialChargeForm_def]

/-- Multipatch Galerkin **scalar potential matrix** (`\eqref{hsingular}`) via `paramDiv`. -/
noncomputable def scalarPotentialMatrix (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Matrix ι ι ℂ :=
  Matrix.of fun m n ↦ scalarPotentialChargeForm k patches
    (fun a uv ↦ (paramDiv (fhat m a) uv : ℂ)) (fun b uv ↦ (paramDiv (fhat n b) uv : ℂ))
theorem scalarPotentialMatrix_def (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    scalarPotentialMatrix k patches fhat = Matrix.of fun m n ↦ scalarPotentialChargeForm k patches
      (fun a uv ↦ (paramDiv (fhat m a) uv : ℂ)) (fun b uv ↦ (paramDiv (fhat n b) uv : ℂ)) := rfl
@[simp, grind =] theorem scalarPotentialMatrix_apply (k : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m n : ι) :
    scalarPotentialMatrix k patches fhat m n = scalarPotentialChargeForm k patches
      (fun a uv ↦ (paramDiv (fhat m a) uv : ℂ)) (fun b uv ↦ (paramDiv (fhat n b) uv : ℂ)) := rfl

/-- On regular patches, `scalarPotentialMatrix` coincides with the physical surface-divergence
integral (`\eqref{hsingular}`) weighted by `surfaceDiv * areaDensity`. -/
theorem scalarPotentialMatrix_eq_surfaceDiv_form (k : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch)
    (hreg : ∀ a : Fin nA, ∀ uv ∈ unitParamSquare, (patches a).normalVec uv ≠ 0)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m n : ι) :
    scalarPotentialMatrix k patches fhat m n =
      -∑ a : Fin nA, ∑ b : Fin nA, ∫ p in unitSquare2D, ∫ q in unitSquare2D,
        helmholtzGreen3D k ((patches a).chart (ofPair p)) ((patches b).chart (ofPair q)) *
          ((((patches a).surfaceDiv (fhat m a) (ofPair p) * (patches a).areaDensity (ofPair p)) *
            ((patches b).surfaceDiv (fhat n b) (ofPair q) *
              (patches b).areaDensity (ofPair q)) : ℝ) : ℂ) := by
  have hS : MeasurableSet unitSquare2D := measurableSet_Icc.prod measurableSet_Icc
  rw [scalarPotentialMatrix_apply, scalarPotentialChargeForm_def]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    setIntegral_congr_fun hS fun p hp ↦ setIntegral_congr_fun hS fun q hq ↦ ?_
  rw [mul_comm ((patches a).surfaceDiv _ _),
    (patches a).areaDensity_mul_surfaceDiv _ (hreg a (ofPair p) hp),
    mul_comm ((patches b).surfaceDiv _ _),
    (patches b).areaDensity_mul_surfaceDiv _ (hreg b (ofPair q) hq), Complex.ofReal_mul]

private lemma integrableOn_scalarKernel_prod {k : ℂ} {P Q : CurvilinearPatch}
    (hK : IntegrableOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      helmholtzGreen3D k (P.chart (ofPair pq.1)) (Q.chart (ofPair pq.2)))
      (unitSquare2D ×ˢ unitSquare2D))
    {dm dn : (Fin 2 → ℝ) → ℝ}
    (hdm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ dm (ofPair p)) (volume.restrict unitSquare2D))
    (hdn : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ dn (ofPair q)) (volume.restrict unitSquare2D))
    {Bm Bn : ℝ} (hBm : ∀ p ∈ unitSquare2D, |dm (ofPair p)| ≤ Bm)
    (hBn : ∀ q ∈ unitSquare2D, |dn (ofPair q)| ≤ Bn) :
    IntegrableOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      helmholtzGreen3D k (P.chart (ofPair pq.1)) (Q.chart (ofPair pq.2)) *
        ((dm (ofPair pq.1) : ℂ) * (dn (ofPair pq.2) : ℂ))) (unitSquare2D ×ˢ unitSquare2D) := by
  have hS_meas : MeasurableSet (unitSquare2D ×ˢ unitSquare2D) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  have hdm_pq : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (dm (ofPair pq.1) : ℂ))
      (volume.restrict (unitSquare2D ×ˢ unitSquare2D)) := by
    rw [volume_restrict_prod_unitSquare2D]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hdm.comp_fst
  have hdn_pq : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ (dn (ofPair pq.2) : ℂ))
      (volume.restrict (unitSquare2D ×ˢ unitSquare2D)) := by
    rw [volume_restrict_prod_unitSquare2D]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hdn.comp_snd
  refine (hK.norm.const_mul (max Bm 0 * max Bn 0)).mono'
    (hK.aestronglyMeasurable.mul (hdm_pq.mul hdn_pq))
    ((ae_restrict_mem hS_meas).mono fun pq hpq ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ((hBm pq.1 hpq.1).trans (le_max_left Bm 0))
    ((hBn pq.2 hpq.2).trans (le_max_left Bn 0)) (abs_nonneg _) (le_max_right Bm 0)) (norm_nonneg _)

section ScalarPotentialKernel

variable (k : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
variable {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
variable (hK : ∀ a b : Fin nA, IntegrableOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
  helmholtzGreen3D k ((patches a).chart (ofPair pq.1)) ((patches b).chart (ofPair pq.2)))
  (unitSquare2D ×ˢ unitSquare2D))
variable (hdiv_meas : ∀ (n : ι) (a : Fin nA),
  AEStronglyMeasurable (fun p : ℝ × ℝ ↦ paramDiv (fhat n a) (ofPair p))
    (volume.restrict unitSquare2D))
variable (hdiv_bdd : ∀ (n : ι) (a : Fin nA), ∃ B : ℝ, ∀ p ∈ unitSquare2D,
  |paramDiv (fhat n a) (ofPair p)| ≤ B)
include hK hdiv_meas hdiv_bdd

/-- Complex symmetry $(\mathbf{T}_{\Phi, k})^\mathrm{T} = \mathbf{T}_{\Phi, k}$ of
`scalarPotentialMatrix`. -/
theorem transpose_scalarPotentialMatrix :
    (scalarPotentialMatrix k patches fhat)ᵀ = scalarPotentialMatrix k patches fhat := by
  ext m n; rw [Matrix.transpose_apply, scalarPotentialMatrix_apply, scalarPotentialMatrix_apply,
    scalarPotentialChargeForm_def, scalarPotentialChargeForm_def]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  obtain ⟨Bn, hBn⟩ := hdiv_bdd n b; obtain ⟨Bm, hBm⟩ := hdiv_bdd m a
  have hint : Integrable (Function.uncurry fun p q : ℝ × ℝ ↦
      helmholtzGreen3D k ((patches b).chart (ofPair p)) ((patches a).chart (ofPair q)) *
        ((paramDiv (fhat n b) (ofPair p) : ℂ) * (paramDiv (fhat m a) (ofPair q) : ℂ)))
      ((volume.restrict unitSquare2D).prod (volume.restrict unitSquare2D)) := by
    rw [← volume_restrict_prod_unitSquare2D]
    exact integrableOn_scalarKernel_prod (hK b a) (hdiv_meas n b) (hdiv_meas m a) hBn hBm
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ ↦
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ ?_
  rw [helmholtzGreen3D_symm, mul_comm (paramDiv (fhat n b) (ofPair p) : ℂ)]

/-- **Solenoidal kernel annihilation (right vector form)**: $\mathbf{T}_{\Phi, k} \mathbf{c} =
\mathbf{0}$ whenever the linear combination of parametric divergences vanishes on `unitSquare2D`. -/
theorem scalarPotentialMatrix_mulVec_eq_zero_of_solenoidal [Fintype ι] {c : ι → ℂ}
    (hsol : ∀ (b : Fin nA), ∀ q ∈ unitSquare2D,
      ∑ n : ι, c n * (paramDiv (fhat n b) (ofPair q) : ℂ) = 0) :
    scalarPotentialMatrix k patches fhat *ᵥ c = 0 := by
  ext m; rw [Pi.zero_apply, mulVec, dotProduct]
  simp_rw [scalarPotentialMatrix_apply, scalarPotentialChargeForm_def, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := ι))]; rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  obtain ⟨Bm, hBm⟩ := hdiv_bdd m a
  let term := fun (n : ι) (pq : (ℝ × ℝ) × (ℝ × ℝ)) ↦
    helmholtzGreen3D k ((patches a).chart (ofPair pq.1)) ((patches b).chart (ofPair pq.2)) *
      ((paramDiv (fhat m a) (ofPair pq.1) : ℂ) * (paramDiv (fhat n b) (ofPair pq.2) : ℂ))
  have hint0 : ∀ n : ι, IntegrableOn (term n) (unitSquare2D ×ˢ unitSquare2D) := fun n ↦ by
    obtain ⟨Bn, hBn⟩ := hdiv_bdd n b
    exact integrableOn_scalarKernel_prod (hK a b) (hdiv_meas m a) (hdiv_meas n b) hBm hBn
  have hterm : ∀ n : ι, (∫ p in unitSquare2D, ∫ q in unitSquare2D, term n (p, q)) * c n =
      ∫ pq in unitSquare2D ×ˢ unitSquare2D, c n * term n pq := fun n ↦ by
    have hprod := setIntegral_prod (term n)
      (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ))) (hint0 n)
    rw [← hprod, mul_comm, ← integral_const_mul]; rfl
  simp_rw [show ∀ n p q, helmholtzGreen3D k ((patches a).chart (ofPair p))
      ((patches b).chart (ofPair q)) *
        ((paramDiv (fhat m a) (ofPair p) : ℂ) * (paramDiv (fhat n b) (ofPair q) : ℂ)) =
      term n (p, q) from fun _ _ _ ↦ rfl, hterm]
  rw [← integral_finsetSum Finset.univ fun n _ ↦ (hint0 n).const_mul (c n)]
  have hS_meas : MeasurableSet (unitSquare2D ×ˢ unitSquare2D) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)
  rw [setIntegral_congr_fun hS_meas (g := fun _ ↦ (0 : ℂ)) fun pq hpq ↦ ?_, integral_zero]
  have hpull : (∑ n : ι, c n * term n pq) =
      helmholtzGreen3D k ((patches a).chart (ofPair pq.1)) ((patches b).chart (ofPair pq.2)) *
        (paramDiv (fhat m a) (ofPair pq.1) : ℂ) *
        ∑ n : ι, c n * (paramDiv (fhat n b) (ofPair pq.2) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [term]; ring
  rw [hpull, hsol b pq.2 hpq.2, mul_zero]

/-- **Solenoidal kernel annihilation (left vector form)**: $\mathbf{c}^\mathrm{T}
\mathbf{T}_{\Phi, k} = \mathbf{0}$. -/
theorem vecMul_scalarPotentialMatrix_eq_zero_of_solenoidal [Fintype ι] {c : ι → ℂ}
    (hsol : ∀ (b : Fin nA), ∀ q ∈ unitSquare2D,
      ∑ n : ι, c n * (paramDiv (fhat n b) (ofPair q) : ℂ) = 0) :
    c ᵥ* scalarPotentialMatrix k patches fhat = 0 := by
  rw [← mulVec_transpose, transpose_scalarPotentialMatrix k patches fhat hK hdiv_meas hdiv_bdd]
  exact scalarPotentialMatrix_mulVec_eq_zero_of_solenoidal k patches fhat hK hdiv_meas hdiv_bdd hsol

/-- **Loop/harmonic subspace matrix annihilation**: $\mathbf{T}_{\Phi, k} \mathbf{L} = \mathbf{0}$
and $\mathbf{L}^\mathrm{T} \mathbf{T}_{\Phi, k} = \mathbf{0}$. -/
theorem scalarPotentialMatrix_mul_eq_zero_of_solenoidal {κ : Type*} [Fintype ι] {L : Matrix ι κ ℂ}
    (hsol : ∀ (j : κ) (b : Fin nA), ∀ q ∈ unitSquare2D,
      ∑ n : ι, L n j * (paramDiv (fhat n b) (ofPair q) : ℂ) = 0) :
    scalarPotentialMatrix k patches fhat * L = 0 ∧
      Lᵀ * scalarPotentialMatrix k patches fhat = 0 := by
  have hcol : ∀ j : κ, scalarPotentialMatrix k patches fhat *ᵥ (fun n ↦ L n j) = 0 := fun j ↦
    scalarPotentialMatrix_mulVec_eq_zero_of_solenoidal k patches fhat hK hdiv_meas hdiv_bdd (hsol j)
  refine ⟨Matrix.ext fun m j ↦ congrFun (hcol j) m, ?_⟩
  rw [← transpose_eq_zero, transpose_mul, transpose_transpose,
    transpose_scalarPotentialMatrix k patches fhat hK hdiv_meas hdiv_bdd]
  exact Matrix.ext fun m j ↦ congrFun (hcol j) m

end ScalarPotentialKernel

/-- Nonzero polynomial solenoidal bubble mode on $[0, 1]^2$. -/
def loopBubbleMode (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![uv 0 * (1 - uv 0) * (1 - 2 * uv 1), -(1 - 2 * uv 0) * (uv 1 * (1 - uv 1))]
theorem loopBubbleMode_def (uv : Fin 2 → ℝ) : loopBubbleMode uv =
    ![uv 0 * (1 - uv 0) * (1 - 2 * uv 1), -(1 - 2 * uv 0) * (uv 1 * (1 - uv 1))] := rfl
@[simp, grind =] theorem paramDiv_loopBubbleMode (uv : Fin 2 → ℝ) :
    paramDiv loopBubbleMode uv = 0 := by
  rw [paramDiv_def]
  have hd0 : HasDerivAt (fun u : ℝ ↦ u * (1 - u) * (1 - 2 * uv 1))
      ((1 * (1 - uv 0) + uv 0 * (0 - 1)) * (1 - 2 * uv 1)) (uv 0) :=
    ((hasDerivAt_id (uv 0)).fun_mul
      ((hasDerivAt_const (uv 0) (1 : ℝ)).fun_sub (hasDerivAt_id (uv 0)))).mul_const (1 - 2 * uv 1)
  have hd1 : HasDerivAt (fun v : ℝ ↦ -(1 - 2 * uv 0) * (v * (1 - v)))
      (-(1 - 2 * uv 0) * (1 * (1 - uv 1) + uv 1 * (0 - 1))) (uv 1) :=
    ((hasDerivAt_id (uv 1)).fun_mul
      ((hasDerivAt_const (uv 1) (1 : ℝ)).fun_sub (hasDerivAt_id (uv 1)))).const_mul
      (-(1 - 2 * uv 0))
  change deriv (fun u : ℝ ↦ u * (1 - u) * (1 - 2 * uv 1)) (uv 0) +
      deriv (fun v : ℝ ↦ -(1 - 2 * uv 0) * (v * (1 - v))) (uv 1) = 0
  rw [hd0.deriv, hd1.deriv]; ring

/-- Non-vacuity witness on `curvedParaboloidPatch`: `loopBubbleMode` pushes forward to a nonzero
tangential field while `scalarPotentialMatrix` annihilates it for every `k : ℂ`. -/
theorem scalarPotentialMatrix_curvedParaboloidPatch_loopBubbleMode (k : ℂ) :
    curvedParaboloidPatch.piolaMap loopBubbleMode ![1 / 2, 0] ≠ 0 ∧
      scalarPotentialMatrix k ![curvedParaboloidPatch] (fun (_ : Unit) _ ↦ loopBubbleMode) = 0 := by
  refine ⟨fun h0 ↦ ?_, Matrix.ext fun ⟨⟩ ⟨⟩ ↦ by
    simp [scalarPotentialMatrix_apply, scalarPotentialChargeForm_def]⟩
  have hc := curvedParaboloidPatch.dotProduct_piolaMap_conormalU loopBubbleMode
    (curvedParaboloidPatch_normalVec_ne_zero ![1 / 2, 0])
  rw [h0, zero_dotProduct, loopBubbleMode_def] at hc; norm_num at hc

/-- Combined Galerkin **EFIE impedance matrix**
$\mathbf{T}_k = \mathrm{j} k \mathbf{T}_{\mathrm{A}, k} + \mathrm{j} k^{-1} \mathbf{T}_{\Phi, k}$
(`\eqref{efieLSE}`). -/
noncomputable def efieMatrix (k : ℂ) {ι : Type*} (TA TP : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Complex.I * k) • TA + (Complex.I * k⁻¹) • TP
theorem efieMatrix_def (k : ℂ) {ι : Type*} (TA TP : Matrix ι ι ℂ) :
    efieMatrix k TA TP = (Complex.I * k) • TA + (Complex.I * k⁻¹) • TP := rfl
@[simp, grind =] theorem efieMatrix_apply (k : ℂ) {ι : Type*} (TA TP : Matrix ι ι ℂ) (m n : ι) :
    efieMatrix k TA TP m n = Complex.I * k * TA m n + Complex.I * k⁻¹ * TP m n := rfl

/-- Multipatch **EFIE excitation RHS vector** (`\eqref{efieLSE}`). -/
noncomputable def efieRhsVector {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (eEx : (Fin 3 → ℝ) → (Fin 3 → ℂ)) : ι → ℂ :=
  fun m ↦ ∑ a : Fin nA, ∫ p in unitSquare2D,
    complexDot3 (realVecToComplex ((patches a).piolaMap (fhat m a) (ofPair p)))
      (eEx ((patches a).chart (ofPair p))) * ((patches a).areaDensity (ofPair p) : ℂ)
theorem efieRhsVector_def {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (eEx : (Fin 3 → ℝ) → (Fin 3 → ℂ)) : efieRhsVector patches fhat eEx =
    fun m ↦ ∑ a : Fin nA, ∫ p in unitSquare2D,
      complexDot3 (realVecToComplex ((patches a).piolaMap (fhat m a) (ofPair p)))
        (eEx ((patches a).chart (ofPair p))) * ((patches a).areaDensity (ofPair p) : ℂ) := rfl

/-- Multipatch **mixed Calderón Gram matrix** $\mathbf{G}$ (`\eqref{gramDef}`). -/
noncomputable def mixedGramMatrix {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Matrix ι ι ℂ :=
  Matrix.of fun m n ↦
    ((∑ a : Fin nA, (patches a).patchGramEntry (fhat m a) (ftildeHat n a) : ℝ) : ℂ)
theorem mixedGramMatrix_def {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    mixedGramMatrix patches fhat ftildeHat = Matrix.of fun m n ↦
      ((∑ a : Fin nA, (patches a).patchGramEntry (fhat m a) (ftildeHat n a) : ℝ) : ℂ) := rfl
@[simp, grind =] theorem mixedGramMatrix_apply {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (fhat ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m n : ι) :
    mixedGramMatrix patches fhat ftildeHat m n =
      ((∑ a : Fin nA, (patches a).patchGramEntry (fhat m a) (ftildeHat n a) : ℝ) : ℂ) := rfl
/-- **Multipatch geometry independence of `mixedGramMatrix` (`\eqref{Gparam}`)**. -/
theorem mixedGramMatrix_eq_param {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    (hreg : ∀ a : Fin nA, (patches a).IsRegular)
    {ι : Type*} (fhat ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    mixedGramMatrix patches fhat ftildeHat =
      Matrix.of fun m n ↦ ((∑ a : Fin nA, paramGramEntry (fhat m a) (ftildeHat n a) : ℝ) : ℂ) := by
  ext m n; rw [mixedGramMatrix_apply, Matrix.of_apply]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ (hreg a).patchGramEntry_eq_paramGramEntry _ _

/-- Dually discretized **scalar potential matrix** $\widetilde{\mathbf{T}}_{\Phi, \tilde k}$. -/
noncomputable def dualScalarPotentialMatrix (ktilde : ℂ) {nA : ℕ}
    (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Matrix ι ι ℂ :=
  scalarPotentialMatrix ktilde patches ftildeHat
theorem dualScalarPotentialMatrix_def (ktilde : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    dualScalarPotentialMatrix ktilde patches ftildeHat =
      scalarPotentialMatrix ktilde patches ftildeHat := rfl
/-- Dually discretized **EFIE matrix** $\widetilde{\mathbf{T}}_{\tilde k}$. -/
noncomputable def dualEfieMatrix (ktilde : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Matrix ι ι ℂ :=
  efieMatrix ktilde (vectorPotentialMatrix ktilde patches ftildeHat)
    (dualScalarPotentialMatrix ktilde patches ftildeHat)
theorem dualEfieMatrix_def (ktilde : ℂ) {nA : ℕ} (patches : Fin nA → CurvilinearPatch)
    {ι : Type*} (ftildeHat : ι → Fin nA → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    dualEfieMatrix ktilde patches ftildeHat =
      efieMatrix ktilde (vectorPotentialMatrix ktilde patches ftildeHat)
        (dualScalarPotentialMatrix ktilde patches ftildeHat) := rfl

/-- Left **Calderón preconditioner factor** $\mathbf{G}^{-\mathrm{T}}
\widetilde{\mathbf{T}}_{\tilde k} \mathbf{G}^{-1}$ (`\eqref{GTGTcalderon}`). -/
noncomputable def calderonPrecondOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G Ttilde : Matrix ι ι ℂ) : Matrix ι ι ℂ := (G⁻¹)ᵀ * Ttilde * G⁻¹
theorem calderonPrecondOp_def {ι : Type*} [Fintype ι] [DecidableEq ι] (G Ttilde : Matrix ι ι ℂ) :
    calderonPrecondOp G Ttilde = (G⁻¹)ᵀ * Ttilde * G⁻¹ := rfl
/-- Multiplicatively **Calderón-preconditioned EFIE system matrix**
$\mathbf{G}^{-\mathrm{T}} \widetilde{\mathbf{T}}_{\tilde k} \mathbf{G}^{-1} \mathbf{T}_k$
(`\eqref{GTGTcalderon}`). -/
noncomputable def calderonPrecondMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G Ttilde Tk : Matrix ι ι ℂ) : Matrix ι ι ℂ := (G⁻¹)ᵀ * Ttilde * G⁻¹ * Tk
theorem calderonPrecondMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G Ttilde Tk : Matrix ι ι ℂ) : calderonPrecondMatrix G Ttilde Tk = (G⁻¹)ᵀ * Ttilde * G⁻¹ * Tk :=
  rfl

/-- **Solution equivalence of the multiplicatively Calderón-preconditioned EFIE
(`\eqref{GTGTcalderon}`)** when `IsUnit G.det` and `IsUnit Ttilde.det`. -/
theorem calderonPrecondMatrix_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G Ttilde Tk : Matrix ι ι ℂ} (hG : IsUnit G.det) (hTtilde : IsUnit Ttilde.det)
    (j rhs : ι → ℂ) :
    calderonPrecondMatrix G Ttilde Tk *ᵥ j = calderonPrecondOp G Ttilde *ᵥ rhs ↔
      Tk *ᵥ j = rhs := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [calderonPrecondMatrix_def, ← calderonPrecondOp_def, ← mulVec_mulVec, h]⟩
  have h1 : Gᵀ * (G⁻¹)ᵀ = 1 := by rw [← transpose_mul, Matrix.nonsing_inv_mul G hG, transpose_one]
  have hstep1 := congrArg (Gᵀ *ᵥ ·) h
  simp only [calderonPrecondMatrix_def, calderonPrecondOp_def, mulVec_mulVec,
    ← Matrix.mul_assoc, h1, Matrix.one_mul] at hstep1
  have hstep2 := congrArg (Ttilde⁻¹ *ᵥ ·) hstep1
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Ttilde hTtilde,
    Matrix.one_mul] at hstep2
  have hstep3 := congrArg (G *ᵥ ·) hstep2
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG,
    Matrix.one_mul, one_mulVec] using hstep3

/-- **Cancellation of the $O(k^{-1} \tilde k^{-1})$ low-frequency singular product under
`\eqref{vanCond}`** (`TtildeP * G⁻¹ * TP = 0`). -/
theorem calderonPrecondMatrix_efieMatrix_of_vanishing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k ktilde : ℂ) (G TA TP TtildeA TtildeP : Matrix ι ι ℂ) (hvan : TtildeP * G⁻¹ * TP = 0) :
    calderonPrecondMatrix G (efieMatrix ktilde TtildeA TtildeP) (efieMatrix k TA TP) =
      -(ktilde * k) • ((G⁻¹)ᵀ * TtildeA * G⁻¹ * TA) -
        (ktilde * k⁻¹) • ((G⁻¹)ᵀ * TtildeA * G⁻¹ * TP) -
        (ktilde⁻¹ * k) • ((G⁻¹)ᵀ * TtildeP * G⁻¹ * TA) := by
  have hzero : (G⁻¹)ᵀ * TtildeP * G⁻¹ * TP = 0 := by
    calc (G⁻¹)ᵀ * TtildeP * G⁻¹ * TP = (G⁻¹)ᵀ * (TtildeP * G⁻¹ * TP) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hvan, Matrix.mul_zero]
  rw [calderonPrecondMatrix_def, efieMatrix_def, efieMatrix_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hzero,
    smul_zero, add_zero]
  ext m n; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

end MultipatchEFIE

/-! ### Relative Worst-Case Scattered Field Error (`\eqref{errorDef}`) -/

section RelativeWorstCaseError

variable {Grid E : Type*} [Fintype Grid] [Nonempty Grid] [NormedAddCommGroup E]

/-- Maximum field magnitude $\max_{g \in \mathrm{Grid}} \|e(g)\|$ over a nonempty finite grid. -/
noncomputable def maxFieldMag (e : Grid → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun g ↦ ‖e g‖
theorem maxFieldMag_def (e : Grid → E) :
    maxFieldMag e = Finset.univ.sup' Finset.univ_nonempty fun g ↦ ‖e g‖ := rfl
/-- Pointwise upper bound `‖e g‖ ≤ maxFieldMag e`. -/
theorem norm_le_maxFieldMag (e : Grid → E) (g : Grid) : ‖e g‖ ≤ maxFieldMag e :=
  Finset.le_sup' (fun x ↦ ‖e x‖) (Finset.mem_univ g)
/-- Nonnegativity of `maxFieldMag e`. -/
theorem maxFieldMag_nonneg (e : Grid → E) : 0 ≤ maxFieldMag e :=
  (norm_nonneg (e (Classical.arbitrary Grid))).trans (norm_le_maxFieldMag e _)
@[simp, grind =] theorem maxFieldMag_zero : maxFieldMag (0 : Grid → E) = 0 :=
  le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) (maxFieldMag_nonneg 0)
@[simp, grind =] theorem maxFieldMag_eq_zero_iff (e : Grid → E) : maxFieldMag e = 0 ↔ e = 0 :=
  ⟨fun h0 ↦ funext fun g ↦ norm_eq_zero.mp
    (le_antisymm ((norm_le_maxFieldMag e g).trans h0.le) (norm_nonneg _)),
    fun h0 ↦ h0 ▸ maxFieldMag_zero⟩
/-- `maxFieldMag e` is strictly positive if and only if `e` is nonzero at some grid point. -/
theorem maxFieldMag_pos_iff (e : Grid → E) : 0 < maxFieldMag e ↔ ∃ g : Grid, e g ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (maxFieldMag_nonneg e), ne_comm, Ne,
    maxFieldMag_eq_zero_iff, funext_iff, not_forall]; rfl

/-- Relative worst-case scattered-field error (`\eqref{errorDef}`). -/
noncomputable def relWorstCaseFieldError (e eHat : Grid → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun g ↦ ‖e g - eHat g‖ / maxFieldMag e
theorem relWorstCaseFieldError_def (e eHat : Grid → E) : relWorstCaseFieldError e eHat =
    Finset.univ.sup' Finset.univ_nonempty fun g ↦ ‖e g - eHat g‖ / maxFieldMag e := rfl
/-- Ratio representation `relWorstCaseFieldError e eHat = maxFieldMag (e - eHat) / maxFieldMag e`.
-/
theorem relWorstCaseFieldError_eq_div (e eHat : Grid → E) :
    relWorstCaseFieldError e eHat = maxFieldMag (e - eHat) / maxFieldMag e := by
  rw [relWorstCaseFieldError_def]
  refine le_antisymm (Finset.sup'_le _ _ fun g _ ↦
    div_le_div_of_nonneg_right (norm_le_maxFieldMag (e - eHat) g) (maxFieldMag_nonneg e)) ?_
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun x ↦ ‖(e - eHat) x‖
  rw [maxFieldMag_def, hg, Pi.sub_apply]
  exact Finset.le_sup' (fun x ↦ ‖e x - eHat x‖ / maxFieldMag e) (Finset.mem_univ g)
/-- Nonnegativity of `relWorstCaseFieldError`. -/
theorem relWorstCaseFieldError_nonneg (e eHat : Grid → E) : 0 ≤ relWorstCaseFieldError e eHat := by
  rw [relWorstCaseFieldError_eq_div]
  exact div_nonneg (maxFieldMag_nonneg (e - eHat)) (maxFieldMag_nonneg e)
@[simp, grind =] theorem relWorstCaseFieldError_self (e : Grid → E) :
    relWorstCaseFieldError e e = 0 := by
  rw [relWorstCaseFieldError_eq_div, sub_self, maxFieldMag_zero, zero_div]
/-- For nonvanishing `e`, `relWorstCaseFieldError e eHat = 0 ↔ e = eHat`. -/
theorem relWorstCaseFieldError_eq_zero_iff {e : Grid → E} (he : ∃ g : Grid, e g ≠ 0)
    (eHat : Grid → E) : relWorstCaseFieldError e eHat = 0 ↔ e = eHat := by
  have hpos : 0 < maxFieldMag e := (maxFieldMag_pos_iff e).mpr he
  rw [relWorstCaseFieldError_eq_div, div_eq_zero_iff, or_iff_left hpos.ne',
    maxFieldMag_eq_zero_iff, sub_eq_zero]
/-- Triangle inequality for `relWorstCaseFieldError` across an intermediate field `eMid`. -/
theorem relWorstCaseFieldError_triangle (e eMid eHat : Grid → E) :
    relWorstCaseFieldError e eHat ≤
      relWorstCaseFieldError e eMid + maxFieldMag (eMid - eHat) / maxFieldMag e := by
  rw [relWorstCaseFieldError_eq_div, relWorstCaseFieldError_eq_div, ← add_div]
  refine div_le_div_of_nonneg_right (Finset.sup'_le _ _ fun g _ ↦ ?_) (maxFieldMag_nonneg e)
  calc ‖(e - eHat) g‖ = ‖(e g - eMid g) + (eMid g - eHat g)‖ := by simp
    _ ≤ ‖e g - eMid g‖ + ‖eMid g - eHat g‖ := norm_add_le _ _
    _ ≤ maxFieldMag (e - eMid) + maxFieldMag (eMid - eHat) :=
        add_le_add (norm_le_maxFieldMag (e - eMid) g) (norm_le_maxFieldMag (eMid - eHat) g)
/-- Nonzero complex scalar invariance of `relWorstCaseFieldError`. -/
theorem relWorstCaseFieldError_smul [NormedSpace ℂ E] {c : ℂ} (hc : c ≠ 0) (e eHat : Grid → E) :
    relWorstCaseFieldError (c • e) (c • eHat) = relWorstCaseFieldError e eHat := by
  have hmag : ∀ u : Grid → E, maxFieldMag (c • u) = ‖c‖ * maxFieldMag u := fun u ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun g _ ↦ ?_) ?_
    · rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_maxFieldMag u g) (norm_nonneg c)
    · obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun x ↦ ‖u x‖
      rw [maxFieldMag_def, hg, ← norm_smul, ← Pi.smul_apply]; exact norm_le_maxFieldMag (c • u) g
  rw [relWorstCaseFieldError_eq_div, relWorstCaseFieldError_eq_div, ← smul_sub, hmag, hmag,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

end RelativeWorstCaseError

end Papers.arxiv_2607_08848
