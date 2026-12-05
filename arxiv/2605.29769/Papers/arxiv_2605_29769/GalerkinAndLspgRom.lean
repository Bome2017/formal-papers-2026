module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihong Feng, Ali Hassan, Shuwen Sun,
   "Surrogate modeling for convection-dominated parametric problems based on error learning",
   arXiv:2605.29769, https://arxiv.org/abs/2605.29769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Papers.arxiv_2605_29769.FomAndPodGreedy

/-!
# Galerkin-ROM, EIM Hyper-Reduction, LSPG-ROM, and Nonlinear Manifold Augmentation

Formalization of Sections 2.2, 2.3, and 2.4 of Lihong Feng, Ali Hassan, and Shuwen Sun,
*Surrogate modeling for convection-dominated parametric problems based on error learning*
(`arXiv:2605.29769`; compiled text of
`hybrid-nonintrusive-ROMs.tex`).

## Main declarations

- **Galerkin-ROM & EIM hyper-reduction**: `ParametricOde.galerkinOde`,
  `ParametricOde.galerkinOde_residual_eq`,
  `ParametricOde.galerkin_orthogonality_of_isContinuousSolution`,
  `eimCoeff`, `mulVec_eimCoeff_eq_deimProj`,
  `eimCoeff_mulVec_of_isUnit`, `eimCoeff_deimSelectionMatrix_eq`,
  `eimCoeff_deimSelectionMatrix_eq_submatrix`,
  `eimCoeff_deimSelectionMatrix_congr`, `ParametricOde.eimGalerkinOde`,
  `ParametricOde.eimGalerkinOde_f_eq_deimProj`,
  `ParametricOde.eimGalerkinOde_f_eq_galerkinOde_f_of_mem_range`,
  `ParametricOde.eimGalerkinOde_residual_eq_galerkinOde_residual_of_mem_range`,
  `l2GridNorm_transpose_mulVec_le_of_isQOrthonormal`,
  `l2GridNorm_galerkinOde_residual_sub_eimGalerkinOde_residual_le_of_isUnit`,
  `l2GridNorm_galerkinOde_residual_sub_eimGalerkinOde_residual_le`,
  `galerkin_eim_burgers_witness`.
- **LSPG-ROM, Fréchet optimality, Newton/EIM, & counterexample**:
  `ParametricOde.lspgResidual`, `lspgTestMatrix`,
  `lspgStationaryCond`, `lspgStationaryCond_eq_transpose_mulVec`,
  `lspgStationaryCond_eq_zero_iff`,
  `isMinOn_l2GridNorm_iff_isMinOn_half_sq`, `hasFDerivAt_lspgHalfSqObj`,
  `lspgStationaryCond_eq_zero_of_isLocalMin`,
  `lspgStationaryCond_eq_zero_of_isMinOn`,
  `isMinOn_l2GridNorm_affine_iff_lspgStationaryCond`,
  `isMinOn_l2GridNorm_lspgResidual_linear_iff`, `lspgNewtonResidual`,
  `lspgGaussNewtonStep`, `lspgNewtonResidual_gaussNewtonStep_eq_zero`,
  `isMinOn_l2GridNorm_linearized_iff`, `lspgGaussNewtonStep_eq_self_iff`,
  `eimLspgResidual`, `eimLspgResidual_eq_deimProj`,
  `eimLspgResidual_deimSelectionMatrix_eq`,
  `eimLspgResidual_eq_self_of_mem_range`, `eimLspgTestMatrix`,
  `eimLspgTestMatrix_eq_deimProj_mul`,
  `eimLspgTestMatrix_deimSelectionMatrix_eq`,
  `eimLspgTestMatrix_eq_self_of_mem_range`, `eimLspgStationaryCond`,
  `eimLspgStationaryCond_compressed`,
  `eimLspgStationaryCond_eq_lspgStationaryCond`,
  `lspg_nonlinear_stationary_not_min_witness`.
- **Nonlinear manifold augmentation & linear-subspace barrier**:
  `nonlinearManifoldApprox`,
  `nonlinearManifoldApprox_eq_concatCols_mulVec`,
  `l2GridNorm_sub_qOrthProj_concatCols_le_nonlinearManifoldApprox`,
  `l2GridNorm_sub_qOrthProj_add_le_nonlinearManifoldApprox`,
  `pos_l2GridNorm_sub_nonlinearManifoldApprox_of_ne`,
  `nonlinearManifoldApprox_barrier_witness`.

## Source correspondence

- `hybrid-nonintrusive-ROMs.tex`:
  - Section 2.2 (`\label{eq:rom}`, `\label{eq:rom_EI}`, L154–176):
    `ParametricOde.galerkinOde`, `ParametricOde.galerkinOde_residual_eq`,
    `ParametricOde.galerkin_orthogonality_of_isContinuousSolution`, `eimCoeff`,
    `eimCoeff_deimSelectionMatrix_eq`, `ParametricOde.eimGalerkinOde`,
    `ParametricOde.eimGalerkinOde_f_eq_deimProj`,
    `l2GridNorm_galerkinOde_residual_sub_eimGalerkinOde_residual_le`,
    `galerkin_eim_burgers_witness`.
  - Section 2.3 (`\label{eq:resi}`, `\label{eq:resi1}`, `\label{eq:LSPG-ROM}`, L178–224):
    `ParametricOde.lspgResidual`, `lspgTestMatrix`, `lspgStationaryCond`,
    `isMinOn_l2GridNorm_iff_isMinOn_half_sq`, `hasFDerivAt_lspgHalfSqObj`,
    `lspgStationaryCond_eq_zero_of_isLocalMin`, `lspgStationaryCond_eq_zero_of_isMinOn`,
    `isMinOn_l2GridNorm_affine_iff_lspgStationaryCond`,
    `isMinOn_l2GridNorm_lspgResidual_linear_iff`, `lspgNewtonResidual`, `lspgGaussNewtonStep`,
    `eimLspgResidual`, `eimLspgTestMatrix`, `eimLspgStationaryCond`,
    `lspg_nonlinear_stationary_not_min_witness`.
  - Section 2.4 (`\label{sec:NManifold}`, L226–234):
    `nonlinearManifoldApprox`, `nonlinearManifoldApprox_eq_concatCols_mulVec`,
    `l2GridNorm_sub_qOrthProj_concatCols_le_nonlinearManifoldApprox`,
    `l2GridNorm_sub_qOrthProj_add_le_nonlinearManifoldApprox`,
    `pos_l2GridNorm_sub_nonlinearManifoldApprox_of_ne`, `nonlinearManifoldApprox_barrier_witness`.

## Formalization notes

One statement discrepancy in `hybrid-nonintrusive-ROMs.tex`
(Section 2.3, L204–211) is isolated and proved explicitly:

- **LSPG minimization vs. stationarity equivalence (`\label{eq:LSPG-ROM}`, L204–211)**:
  L204 writes `z(t_i, μ) = min_{z̃ ∈ ℝ^{r̃}} ‖r^i(Ṽ z̃(t_i, μ))‖₂` (abbreviating `\arg\min` as
  `\min`), and L207–211 states that solving this minimization problem is equivalent to solving the
  first-order stationarity equation `W(z)^T r^i(Ṽ z) = 0` (`\label{eq:LSPG-ROM}`). While
  every differentiable minimizer satisfies `W(z)^T r^i(Ṽ z) = 0`
  (`lspgStationaryCond_eq_zero_of_isMinOn`), and exact equivalence holds for affine residuals such
  as linear time-dependent FOMs (`isMinOn_l2GridNorm_affine_iff_lspgStationaryCond`), the converse
  fails for nonlinear FOMs: `lspg_nonlinear_stationary_not_min_witness` constructs a concrete
  two-dimensional nonlinear `ParametricOde` where `z = 0` satisfies the LSPG stationarity equation
  with exact Jacobian `J = 0` and residual norm `2`, yet `z = ![1]` achieves residual norm `1 < 2`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_29769

/-! ### 1. Galerkin-ROM and EIM/DEIM Hyper-Reduction (Section 2.2) -/

section GalerkinRom

variable {P : Type*} {n rTilde m : ℕ}

/-- Galerkin projection of a parametric ODE `M` onto the reduced column space of
`Vtilde : Matrix (Fin n) (Fin rTilde) ℝ`:
$\tilde{V}^{\mathsf{T}} E(\mu) \tilde{V} \dot{z} =
\tilde{V}^{\mathsf{T}} A(\mu) \tilde{V} z + \tilde{V}^{\mathsf{T}} f(\tilde{V} z, \mu) +
\tilde{V}^{\mathsf{T}} B(t, \mu)$. -/
def ParametricOde.galerkinOde (M : ParametricOde P n) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    ParametricOde P rTilde where
  E := fun μ ↦ Vtildeᵀ * M.E μ * Vtilde
  A := fun μ ↦ Vtildeᵀ * M.A μ * Vtilde
  f := fun z μ ↦ Vtildeᵀ *ᵥ M.f (Vtilde *ᵥ z) μ
  B := fun t μ ↦ Vtildeᵀ *ᵥ M.B t μ

/-- Definitional expansion of `ParametricOde.galerkinOde`. -/
theorem ParametricOde.galerkinOde_def (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    M.galerkinOde Vtilde =
      { E := fun μ ↦ Vtildeᵀ * M.E μ * Vtilde, A := fun μ ↦ Vtildeᵀ * M.A μ * Vtilde,
        f := fun z μ ↦ Vtildeᵀ *ᵥ M.f (Vtilde *ᵥ z) μ, B := fun t μ ↦ Vtildeᵀ *ᵥ M.B t μ } := rfl

@[simp, grind =] theorem ParametricOde.galerkinOde_E (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (μ : P) :
    (M.galerkinOde Vtilde).E μ = Vtildeᵀ * M.E μ * Vtilde := rfl
@[simp, grind =] theorem ParametricOde.galerkinOde_A (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (μ : P) :
    (M.galerkinOde Vtilde).A μ = Vtildeᵀ * M.A μ * Vtilde := rfl
@[simp, grind =] theorem ParametricOde.galerkinOde_f (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (z : Fin rTilde → ℝ) (μ : P) :
    (M.galerkinOde Vtilde).f z μ = Vtildeᵀ *ᵥ M.f (Vtilde *ᵥ z) μ := rfl
@[simp, grind =] theorem ParametricOde.galerkinOde_B (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (t : ℝ) (μ : P) :
    (M.galerkinOde Vtilde).B t μ = Vtildeᵀ *ᵥ M.B t μ := rfl

/-- Exact Galerkin residual projection identity: the reduced residual of `M.galerkinOde Vtilde`
equals `Vtildeᵀ *ᵥ` applied to the full-order residual evaluated along `t ↦ Vtilde *ᵥ z t`. -/
theorem ParametricOde.galerkinOde_residual_eq (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (μ : P) (z : ℝ → Fin rTilde → ℝ)
    (t : ℝ) (dz : Fin rTilde → ℝ) :
    (M.galerkinOde Vtilde).residual μ z t dz =
      Vtildeᵀ *ᵥ M.residual μ (fun s ↦ Vtilde *ᵥ z s) t (Vtilde *ᵥ dz) := by
  rw [ParametricOde.residual_def, ParametricOde.residual_def]
  simp only [ParametricOde.galerkinOde_E, ParametricOde.galerkinOde_A,
    ParametricOde.galerkinOde_f, ParametricOde.galerkinOde_B, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma hasDerivAt_mulVec_of_hasDerivAt (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ)
    {z : ℝ → Fin rTilde → ℝ} {dz : Fin rTilde → ℝ} {t : ℝ} (hdz : HasDerivAt z dz t) :
    HasDerivAt (fun s ↦ Vtilde *ᵥ z s) (Vtilde *ᵥ dz) t := by
  simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
    (Dynamics.mulVecCLM Vtilde).hasFDerivAt.comp_hasDerivAt t hdz

/-- **Galerkin orthogonality**: for any continuous solution `z` of `M.galerkinOde Vtilde` on
`[0, T]` with derivative `dz` at `t ∈ [0, T]`, the lifted trajectory `s ↦ Vtilde *ᵥ z s` is
differentiable at `t` with derivative `Vtilde *ᵥ dz`, and its full-order residual is orthogonal
to the columns of `Vtilde`. -/
theorem ParametricOde.galerkin_orthogonality_of_isContinuousSolution {M : ParametricOde P n}
    {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ} {T : ℝ} {z₀ : P → Fin rTilde → ℝ} {μ : P}
    {z : ℝ → Fin rTilde → ℝ} (hsol : (M.galerkinOde Vtilde).IsContinuousSolution T z₀ μ z)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {dz : Fin rTilde → ℝ} (hdz : HasDerivAt z dz t) :
    HasDerivAt (fun s ↦ Vtilde *ᵥ z s) (Vtilde *ᵥ dz) t ∧
      Vtildeᵀ *ᵥ M.residual μ (fun s ↦ Vtilde *ᵥ z s) t (Vtilde *ᵥ dz) = 0 := by
  refine ⟨hasDerivAt_mulVec_of_hasDerivAt Vtilde hdz, ?_⟩
  rw [← M.galerkinOde_residual_eq Vtilde μ z t dz]
  exact ParametricOde.residual_eq_zero_of_isContinuousSolution hsol ht hdz

/-- Empirical interpolation (EIM/DEIM) coefficient vector
$\beta(v) = (P^{\mathsf{T}} U_{\mathrm{EI}})^{-1} P^{\mathsf{T}} v$. -/
noncomputable def eimCoeff (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  (Pmatᵀ * Uei)⁻¹ *ᵥ (Pmatᵀ *ᵥ v)

/-- Definitional expansion of `eimCoeff`. -/
theorem eimCoeff_def (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    eimCoeff Uei Pmat v = (Pmatᵀ * Uei)⁻¹ *ᵥ (Pmatᵀ *ᵥ v) := rfl

@[simp, grind =] theorem eimCoeff_apply (Uei Pmat : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (j : Fin m) :
    eimCoeff Uei Pmat v j = ((Pmatᵀ * Uei)⁻¹ *ᵥ (Pmatᵀ *ᵥ v)) j := rfl

/-- Applying `Uei` to `eimCoeff Uei Pmat v` yields the oblique DEIM projection
`Matrix.deimProj Uei Pmat *ᵥ v`. -/
theorem mulVec_eimCoeff_eq_deimProj (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    Uei *ᵥ eimCoeff Uei Pmat v = Matrix.deimProj Uei Pmat *ᵥ v := by
  rw [eimCoeff_def, Matrix.deimProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- When `Pmatᵀ * Uei` is invertible, `eimCoeff Uei Pmat` recovers exact coordinates on
`range(Uei)`. -/
theorem eimCoeff_mulVec_of_isUnit {Uei Pmat : Matrix (Fin n) (Fin m) ℝ}
    (hInv : IsUnit (Pmatᵀ * Uei)) (c : Fin m → ℝ) : eimCoeff Uei Pmat (Uei *ᵥ c) = c := by
  rw [eimCoeff_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-- Sparse evaluation of `eimCoeff` with a canonical selection matrix
`Matrix.deimSelectionMatrix p`: only the `m` sampled entries `fun j ↦ v (p j)` are accessed. -/
theorem eimCoeff_deimSelectionMatrix_eq (Uei : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → Fin n) (v : Fin n → ℝ) :
    eimCoeff Uei (Matrix.deimSelectionMatrix p) v =
      ((Matrix.deimSelectionMatrix p)ᵀ * Uei)⁻¹ *ᵥ (fun j ↦ v (p j)) := by
  rw [eimCoeff_def, Matrix.transpose_deimSelectionMatrix_mulVec]; rfl

/-- Sparse row-selected matrix form of `eimCoeff` with `Matrix.deimSelectionMatrix p`. -/
theorem eimCoeff_deimSelectionMatrix_eq_submatrix (Uei : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → Fin n) (v : Fin n → ℝ) :
    eimCoeff Uei (Matrix.deimSelectionMatrix p) v =
      (Uei.submatrix p id)⁻¹ *ᵥ (fun j ↦ v (p j)) := by
  rw [eimCoeff_deimSelectionMatrix_eq, Matrix.transpose_deimSelectionMatrix_mul]

/-- Congruence of `eimCoeff Uei (Matrix.deimSelectionMatrix p)` under agreement on the `m`
selected indices `p j`. -/
theorem eimCoeff_deimSelectionMatrix_congr (Uei : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin m → Fin n) {v₁ v₂ : Fin n → ℝ} (h : ∀ j : Fin m, v₁ (p j) = v₂ (p j)) :
    eimCoeff Uei (Matrix.deimSelectionMatrix p) v₁ =
      eimCoeff Uei (Matrix.deimSelectionMatrix p) v₂ := by
  rw [eimCoeff_deimSelectionMatrix_eq, eimCoeff_deimSelectionMatrix_eq, funext h]

/-- EIM/DEIM hyper-reduced Galerkin-ROM (`\label{eq:rom_EI}`), replacing the nonlinear evaluation
`Vtildeᵀ *ᵥ M.f (Vtilde *ᵥ z) μ` by `(Vtildeᵀ * Uei) *ᵥ eimCoeff Uei Pmat (M.f (Vtilde *ᵥ z) μ)`.
-/
noncomputable def ParametricOde.eimGalerkinOde (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) :
    ParametricOde P rTilde where
  E := fun μ ↦ Vtildeᵀ * M.E μ * Vtilde
  A := fun μ ↦ Vtildeᵀ * M.A μ * Vtilde
  f := fun z μ ↦ (Vtildeᵀ * Uei) *ᵥ eimCoeff Uei Pmat (M.f (Vtilde *ᵥ z) μ)
  B := fun t μ ↦ Vtildeᵀ *ᵥ M.B t μ

/-- Definitional expansion of `ParametricOde.eimGalerkinOde`. -/
theorem ParametricOde.eimGalerkinOde_def (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) :
    M.eimGalerkinOde Vtilde Uei Pmat =
      { E := fun μ ↦ Vtildeᵀ * M.E μ * Vtilde, A := fun μ ↦ Vtildeᵀ * M.A μ * Vtilde,
        f := fun z μ ↦ (Vtildeᵀ * Uei) *ᵥ eimCoeff Uei Pmat (M.f (Vtilde *ᵥ z) μ),
        B := fun t μ ↦ Vtildeᵀ *ᵥ M.B t μ } := rfl

@[simp, grind =] theorem ParametricOde.eimGalerkinOde_E (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) (μ : P) :
    (M.eimGalerkinOde Vtilde Uei Pmat).E μ = Vtildeᵀ * M.E μ * Vtilde := rfl
@[simp, grind =] theorem ParametricOde.eimGalerkinOde_A (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ) (μ : P) :
    (M.eimGalerkinOde Vtilde Uei Pmat).A μ = Vtildeᵀ * M.A μ * Vtilde := rfl
@[simp, grind =] theorem ParametricOde.eimGalerkinOde_f (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ)
    (z : Fin rTilde → ℝ) (μ : P) :
    (M.eimGalerkinOde Vtilde Uei Pmat).f z μ =
      (Vtildeᵀ * Uei) *ᵥ eimCoeff Uei Pmat (M.f (Vtilde *ᵥ z) μ) := rfl
@[simp, grind =] theorem ParametricOde.eimGalerkinOde_B (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ)
    (t : ℝ) (μ : P) : (M.eimGalerkinOde Vtilde Uei Pmat).B t μ = Vtildeᵀ *ᵥ M.B t μ := rfl

/-- Exact projector representation of the EIM-reduced Galerkin nonlinear term:
`(M.eimGalerkinOde Vtilde Uei Pmat).f z μ =`
`Vtildeᵀ *ᵥ (deimProj Uei Pmat *ᵥ M.f (Vtilde *ᵥ z) μ)`. -/
theorem ParametricOde.eimGalerkinOde_f_eq_deimProj (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (Uei Pmat : Matrix (Fin n) (Fin m) ℝ)
    (z : Fin rTilde → ℝ) (μ : P) :
    (M.eimGalerkinOde Vtilde Uei Pmat).f z μ =
      Vtildeᵀ *ᵥ (Matrix.deimProj Uei Pmat *ᵥ M.f (Vtilde *ᵥ z) μ) := by
  rw [ParametricOde.eimGalerkinOde_f, ← Matrix.mulVec_mulVec, mulVec_eimCoeff_eq_deimProj]

/-- Exact nonlinear-term recovery when `M.f (Vtilde *ᵥ z) μ` lies in `range(Uei)` and
`IsUnit (Pmatᵀ * Uei)`. -/
theorem ParametricOde.eimGalerkinOde_f_eq_galerkinOde_f_of_mem_range (M : ParametricOde P n)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) {Uei Pmat : Matrix (Fin n) (Fin m) ℝ}
    (hInv : IsUnit (Pmatᵀ * Uei)) (z : Fin rTilde → ℝ) (μ : P) {c : Fin m → ℝ}
    (hmem : M.f (Vtilde *ᵥ z) μ = Uei *ᵥ c) :
    (M.eimGalerkinOde Vtilde Uei Pmat).f z μ = (M.galerkinOde Vtilde).f z μ := by
  rw [M.eimGalerkinOde_f_eq_deimProj, hmem, Matrix.deimProj_mulVec_of_mem_range hInv c,
    ← hmem, ParametricOde.galerkinOde_f]

/-- Exact reduced-residual recovery when `M.f (Vtilde *ᵥ z t) μ` lies in `range(Uei)` and
`IsUnit (Pmatᵀ * Uei)`. -/
theorem ParametricOde.eimGalerkinOde_residual_eq_galerkinOde_residual_of_mem_range
    (M : ParametricOde P n) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ)
    {Uei Pmat : Matrix (Fin n) (Fin m) ℝ} (hInv : IsUnit (Pmatᵀ * Uei)) (μ : P)
    (z : ℝ → Fin rTilde → ℝ) (t : ℝ) (dz : Fin rTilde → ℝ) {c : Fin m → ℝ}
    (hmem : M.f (Vtilde *ᵥ z t) μ = Uei *ᵥ c) :
    (M.eimGalerkinOde Vtilde Uei Pmat).residual μ z t dz =
      (M.galerkinOde Vtilde).residual μ z t dz := by
  rw [ParametricOde.residual_def, ParametricOde.residual_def,
    M.eimGalerkinOde_f_eq_galerkinOde_f_of_mem_range Vtilde hInv (z t) μ hmem]; rfl

private lemma l2GridNorm_eq_qNorm_one {k : ℕ} (v : Fin k → ℝ) :
    NumericalAnalysis.l2GridNorm v = Matrix.qNorm (1 : Matrix (Fin k) (Fin k) ℝ) v := by
  rw [← residualErrorEstimator_def, residualErrorEstimator_eq_qNorm]

/-- Left multiplication by `Vtildeᵀ` is a Euclidean `ℓ²`-contraction whenever `Vtilde` has
orthonormal columns (`Matrix.IsQOrthonormal 1 Vtilde`). -/
theorem l2GridNorm_transpose_mulVec_le_of_isQOrthonormal {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) Vtilde) (w : Fin n → ℝ) :
    NumericalAnalysis.l2GridNorm (Vtildeᵀ *ᵥ w) ≤ NumericalAnalysis.l2GridNorm w := by
  rw [l2GridNorm_eq_qNorm_one, l2GridNorm_eq_qNorm_one, Matrix.qNorm_def, Matrix.qNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hsq : Matrix.qNormSq (1 : Matrix (Fin rTilde) (Fin rTilde) ℝ) (Vtildeᵀ *ᵥ w) =
      Matrix.qNormSq (1 : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) Vtilde *ᵥ w) := by
    rw [Matrix.qNormSq_one, ← hV.qNormSq_mulVec (Vtildeᵀ *ᵥ w), Matrix.qOrthProj_def,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  have hpyth := hV.qNormSq_pythagorean Matrix.isSymm_one w 0
  rw [Matrix.mulVec_zero, sub_zero, sub_zero] at hpyth
  linarith [Matrix.qNormSq_nonneg Matrix.PosSemidef.one
    (w - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) Vtilde *ᵥ w)]

/-- DEIM residual discrepancy bound for an arbitrary injective index map `p` with invertible
interpolation matrix `(deimSelectionMatrix p)ᵀ * Uei`. -/
theorem l2GridNorm_galerkinOde_residual_sub_eimGalerkinOde_residual_le_of_isUnit [NeZero m]
    (M : ParametricOde P n) {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) Vtilde)
    {Uei : Matrix (Fin n) (Fin m) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) Uei)
    {p : Fin m → Fin n} (hp : Function.Injective p)
    (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * Uei))
    (μ : P) (z : ℝ → Fin rTilde → ℝ) (t : ℝ) (dz : Fin rTilde → ℝ) :
    NumericalAnalysis.l2GridNorm
        ((M.galerkinOde Vtilde).residual μ z t dz -
          (M.eimGalerkinOde Vtilde Uei (Matrix.deimSelectionMatrix p)).residual μ z t dz) ≤
      Matrix.qOpNorm (1 : Matrix (Fin m) (Fin m) ℝ) ((Matrix.deimSelectionMatrix p)ᵀ * Uei)⁻¹ *
        NumericalAnalysis.l2GridNorm
          ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) Uei) *ᵥ M.f (Vtilde *ᵥ z t) μ) := by
  let Pmat := Matrix.deimSelectionMatrix p
  have hdiff :
      (M.galerkinOde Vtilde).residual μ z t dz -
          (M.eimGalerkinOde Vtilde Uei Pmat).residual μ z t dz =
        -(Vtildeᵀ *ᵥ
          (M.f (Vtilde *ᵥ z t) μ - Matrix.deimProj Uei Pmat *ᵥ M.f (Vtilde *ᵥ z t) μ)) := by
    rw [ParametricOde.residual_def, ParametricOde.residual_def,
      M.eimGalerkinOde_f_eq_deimProj Vtilde Uei Pmat (z t) μ]
    simp only [ParametricOde.galerkinOde_E, ParametricOde.galerkinOde_A,
      ParametricOde.galerkinOde_f, ParametricOde.galerkinOde_B,
      ParametricOde.eimGalerkinOde_E, ParametricOde.eimGalerkinOde_A,
      ParametricOde.eimGalerkinOde_B, Matrix.mulVec_sub]
    abel
  rw [hdiff, NumericalAnalysis.l2GridNorm_neg]
  refine (l2GridNorm_transpose_mulVec_le_of_isQOrthonormal hV _).trans ?_
  rw [l2GridNorm_eq_qNorm_one, l2GridNorm_eq_qNorm_one]
  exact Matrix.qNorm_sub_deimProj_one_le hU hp hInv (M.f (Vtilde *ᵥ z t) μ)

/-- **DEIM residual discrepancy bound for greedy DEIM indices (`\label{eq:rom_EI}`)**:
under column-orthonormal `Vtilde` and `Uei`, the Euclidean residual discrepancy between the exact
Galerkin-ROM and its DEIM hyper-reduced counterpart is bounded by
`‖(E_pᵀ U_EI)⁻¹‖₂ · ‖(I - U_EI U_EIᵀ) f(Ṽ z(t), μ)‖₂`, where `p = Matrix.deimIndices Uei`. -/
theorem l2GridNorm_galerkinOde_residual_sub_eimGalerkinOde_residual_le [NeZero n] [NeZero m]
    (M : ParametricOde P n) {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) Vtilde)
    {Uei : Matrix (Fin n) (Fin m) ℝ}
    (hU : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) Uei)
    (μ : P) (z : ℝ → Fin rTilde → ℝ) (t : ℝ) (dz : Fin rTilde → ℝ) :
    let Pmat := Matrix.deimSelectionMatrix (Matrix.deimIndices Uei)
    NumericalAnalysis.l2GridNorm
        ((M.galerkinOde Vtilde).residual μ z t dz -
          (M.eimGalerkinOde Vtilde Uei Pmat).residual μ z t dz) ≤
      Matrix.qOpNorm (1 : Matrix (Fin m) (Fin m) ℝ) (Pmatᵀ * Uei)⁻¹ *
        NumericalAnalysis.l2GridNorm
          ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) Uei) *ᵥ M.f (Vtilde *ᵥ z t) μ) := by
  have hp : Function.Injective (Matrix.deimIndices Uei) :=
    Matrix.deimIndices_injective (Matrix.mulVec_injective_iff.mp hU.mulVec_injective)
  have hInv : IsUnit ((Matrix.deimSelectionMatrix (Matrix.deimIndices Uei))ᵀ * Uei) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hU
  exact l2GridNorm_galerkinOde_residual_sub_eimGalerkinOde_residual_le_of_isUnit M hV hU hp hInv
    μ z t dz

/-- Concrete Galerkin-ROM and EIM/DEIM witness on `burgersPeriodicOde 4 2`: with nontrivial
column-orthonormal `Vtilde` and `Uei`, greedy DEIM yields invertible `(E_pᵀ U_EI)` and both
reduced nonlinear operators `(M.galerkinOde Vtilde).f z μ` and
`(M.eimGalerkinOde Vtilde Uei Pmat).f z μ` evaluate explicitly to nonzero reduced vectors. -/
theorem galerkin_eim_burgers_witness :
    let M : ParametricOde ℝ 4 := burgersPeriodicOde 4 2
    let Vtilde : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (1 / 2 : ℝ) else if i.1 < 2 then 1 / 2 else -1 / 2
    let Uei : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if j = 0 then ![1 / 5, 2 / 5, 2 / 5, 4 / 5] i else ![2 / 5, -1 / 5, 4 / 5, -2 / 5] i
    let Pmat : Matrix (Fin 4) (Fin 2) ℝ := Matrix.deimSelectionMatrix (Matrix.deimIndices Uei)
    let z : Fin 2 → ℝ := ![1, 1]
    Matrix.IsQOrthonormal (1 : Matrix (Fin 4) (Fin 4) ℝ) Vtilde ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 4) (Fin 4) ℝ) Uei ∧
      IsUnit (Pmatᵀ * Uei) ∧
      (M.galerkinOde Vtilde).f z 1 = ![0, -1] ∧
      (M.galerkinOde Vtilde).f z 1 ≠ 0 ∧
      (M.eimGalerkinOde Vtilde Uei Pmat).f z 1 = ![3 / 4, -1 / 4] ∧
      (M.eimGalerkinOde Vtilde Uei Pmat).f z 1 ≠ 0 := by
  dsimp only
  let M : ParametricOde ℝ 4 := burgersPeriodicOde 4 2
  let Vtilde : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (1 / 2 : ℝ) else if i.1 < 2 then 1 / 2 else -1 / 2
  let Uei : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if j = 0 then ![1 / 5, 2 / 5, 2 / 5, 4 / 5] i else ![2 / 5, -1 / 5, 4 / 5, -2 / 5] i
  let Pmat : Matrix (Fin 4) (Fin 2) ℝ := Matrix.deimSelectionMatrix (Matrix.deimIndices Uei)
  let z : Fin 2 → ℝ := ![1, 1]
  have hV : Matrix.IsQOrthonormal (1 : Matrix (Fin 4) (Fin 4) ℝ) Vtilde := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Vtilde, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hU : Matrix.IsQOrthonormal (1 : Matrix (Fin 4) (Fin 4) ℝ) Uei := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Uei, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hInv : IsUnit (Pmatᵀ * Uei) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hU
  have hp0 : Matrix.deimIndices Uei 0 = 3 := by
    let r0 := Matrix.deimResidual (Matrix.deimPrefixMatrix Uei 0 (Nat.zero_le 2))
      (Matrix.deimIndicesPrefix Uei 0 (Nat.zero_le 2)) (fun i ↦ Uei i 0)
    have hp0_eq : Matrix.deimIndices Uei 0 = Matrix.deimArgmax r0 := by
      have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
      have hl : (0 : Fin 1) = Fin.last 0 := rfl
      rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ Uei 1 le_rfl,
        Matrix.deimGreedyStep_def, h0, Fin.snoc_castSucc,
        Matrix.deimIndicesPrefix_succ Uei 0 (by omega), Matrix.deimGreedyStep_def,
        hl, Fin.snoc_last]; rfl
    have hres : ∀ i : Fin 4, r0 i = Uei i 0 := fun i ↦ by simp [r0, Matrix.deimResidual_def]
    have hmax := Matrix.le_abs_deimArgmax r0 3
    rw [← hp0_eq, hres 3, hres (Matrix.deimIndices Uei 0)] at hmax
    match h : Matrix.deimIndices Uei 0 with
    | 0 | 1 | 2 => rw [h] at hmax; simp [Uei] at hmax; norm_num at hmax
    | 3 => rfl
  have hp1 : Matrix.deimIndices Uei 1 = 2 := by
    let p1 := Matrix.deimIndicesPrefix Uei 1 (by omega)
    let U1 := Matrix.deimPrefixMatrix Uei 1 (by omega)
    have hp1_val : p1 0 = 3 := by
      have h0 : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
      have h1 : Matrix.deimIndices Uei 0 = p1 0 := by
        rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ Uei 1 le_rfl,
          Matrix.deimGreedyStep_def, h0, Fin.snoc_castSucc]
      exact h1.symm.trans hp0
    have hE1U1 : (Matrix.deimSelectionMatrix p1)ᵀ * U1 = Matrix.of fun _ _ ↦ (4 / 5 : ℝ) := by
      ext a b; fin_cases a; fin_cases b
      simp [U1, Matrix.transpose_deimSelectionMatrix_mul, hp1_val, Uei]
    have hE1U1_inv : ((Matrix.deimSelectionMatrix p1)ᵀ * U1)⁻¹ =
        Matrix.of fun _ _ ↦ (5 / 4 : ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hE1U1]; ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
    let r1 := Matrix.deimResidual U1 p1 (fun i ↦ Uei i 1)
    have hr1_eq : r1 = ![1 / 2, 0, 1, 0] := by
      ext i; dsimp only [r1]; rw [Matrix.deimResidual_def, hE1U1_inv]
      fin_cases i <;> simp [U1, Uei, Matrix.deimPrefixMatrix_apply,
        Matrix.transpose_deimSelectionMatrix_mulVec, hp1_val, Matrix.mulVec, dotProduct,
        Matrix.mul_apply] <;> norm_num
    have hp1_eq : Matrix.deimIndices Uei 1 = Matrix.deimArgmax r1 := by
      have hl : (1 : Fin 2) = Fin.last 1 := rfl
      rw [Matrix.deimIndices_def, Matrix.deimIndicesPrefix_succ Uei 1 le_rfl,
        Matrix.deimGreedyStep_def, hl, Fin.snoc_last]; rfl
    have hmax := Matrix.le_abs_deimArgmax r1 2
    rw [← hp1_eq, hr1_eq] at hmax
    match h : Matrix.deimIndices Uei 1 with
    | 0 | 1 | 3 => rw [h] at hmax; norm_num at hmax
    | 2 => rfl
  have hp : Matrix.deimIndices Uei = ![3, 2] := by ext j; fin_cases j <;> simp [hp0, hp1]
  have hPmat : Pmat = Matrix.deimSelectionMatrix ![3, 2] := by dsimp only [Pmat]; rw [hp]
  have hVz : Vtilde *ᵥ z = ![1, 1, 0, 0] := by
    ext i; fin_cases i <;>
      simp [Vtilde, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hf : M.f (Vtilde *ᵥ z) 1 = ![-1, 0, 1, 0] := by
    rw [hVz]; ext k; fin_cases k <;> simp [M, burgersPeriodicOde_f] <;> norm_num
  have hgal : (M.galerkinOde Vtilde).f z 1 = ![0, -1] := by
    rw [ParametricOde.galerkinOde_f, hf]
    ext k; fin_cases k <;> simp [Vtilde, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num
  have hPinv : (Pmatᵀ * Uei)⁻¹ =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 1 / 2)
        else (if j = 0 then -1 / 2 else 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hPmat, Matrix.transpose_deimSelectionMatrix_mul]
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [Uei] <;> norm_num
  have hec : eimCoeff Uei Pmat (M.f (Vtilde *ᵥ z) 1) = ![1 / 2, 1] := by
    rw [eimCoeff_def, hf, hPinv, hPmat, Matrix.transpose_deimSelectionMatrix_mulVec]
    ext j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases j <;> simp
  have heim : (M.eimGalerkinOde Vtilde Uei Pmat).f z 1 = ![3 / 4, -1 / 4] := by
    rw [ParametricOde.eimGalerkinOde_f, hec, ← Matrix.mulVec_mulVec]
    have hUec : Uei *ᵥ ![1 / 2, 1] = ![1 / 2, 0, 1, 0] := by
      ext i; fin_cases i <;>
        simp [Uei, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hUec]
    ext j; fin_cases j <;>
      simp [Vtilde, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  refine ⟨hV, hU, hInv, hgal, ?_, heim, ?_⟩
  · intro h0; have h1 := congrFun h0 1; rw [hgal] at h1; norm_num at h1
  · intro h0; have h0' := congrFun h0 0; rw [heim] at h0'; norm_num at h0'

end GalerkinRom

/-! ### 2. Least-Squares Petrov-Galerkin ROM (Section 2.3) -/

section LspgRom

variable {P : Type*} {n rTilde mr mJ : ℕ}

/-- Backward-Euler LSPG residual vector (`\label{eq:resi1}`) evaluated at lifted reduced states
`Vtilde *ᵥ zPrev` and `Vtilde *ᵥ zCurr`. -/
noncomputable def ParametricOde.lspgResidual (M : ParametricOde P n) (dt : ℝ) (μ : P)
    (tCurr : ℝ) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ)
    (zPrev zCurr : Fin rTilde → ℝ) : Fin n → ℝ :=
  M.backwardEulerResidual dt μ tCurr (Vtilde *ᵥ zPrev) (Vtilde *ᵥ zCurr)

/-- Definitional expansion of `ParametricOde.lspgResidual`. -/
theorem ParametricOde.lspgResidual_def (M : ParametricOde P n) (dt : ℝ) (μ : P) (tCurr : ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (zPrev zCurr : Fin rTilde → ℝ) :
    M.lspgResidual dt μ tCurr Vtilde zPrev zCurr =
      M.backwardEulerResidual dt μ tCurr (Vtilde *ᵥ zPrev) (Vtilde *ᵥ zCurr) := rfl

@[simp, grind =] theorem ParametricOde.lspgResidual_apply (M : ParametricOde P n) (dt : ℝ)
    (μ : P) (tCurr : ℝ) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (zPrev zCurr : Fin rTilde → ℝ)
    (i : Fin n) :
    M.lspgResidual dt μ tCurr Vtilde zPrev zCurr i =
      (1 / dt) * (M.E μ *ᵥ (Vtilde *ᵥ zCurr)) i - (1 / dt) * (M.E μ *ᵥ (Vtilde *ᵥ zPrev)) i -
        (M.A μ *ᵥ (Vtilde *ᵥ zCurr)) i - M.f (Vtilde *ᵥ zCurr) μ i - M.B tCurr μ i := by
  rw [ParametricOde.lspgResidual_def, ParametricOde.backwardEulerResidual_apply]

/-- LSPG Petrov-Galerkin left test matrix $W = J \tilde{V}$. -/
def lspgTestMatrix (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) : Matrix (Fin n) (Fin rTilde) ℝ := J * Vtilde

/-- Definitional expansion of `lspgTestMatrix`. -/
theorem lspgTestMatrix_def (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) : lspgTestMatrix J Vtilde = J * Vtilde := rfl

@[simp, grind =] theorem lspgTestMatrix_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (i : Fin n) (k : Fin rTilde) :
    lspgTestMatrix J Vtilde i k = (J * Vtilde) i k := rfl

/-- First-order LSPG-ROM stationarity vector (`\label{eq:LSPG-ROM}`)
$W^{\mathsf{T}} r = (J \tilde{V})^{\mathsf{T}} r$. -/
def lspgStationaryCond (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) : Fin rTilde → ℝ :=
  (lspgTestMatrix J Vtilde)ᵀ *ᵥ r

/-- Definitional expansion of `lspgStationaryCond`. -/
theorem lspgStationaryCond_def (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    lspgStationaryCond r J Vtilde = (lspgTestMatrix J Vtilde)ᵀ *ᵥ r := rfl

@[simp, grind =] theorem lspgStationaryCond_apply (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (k : Fin rTilde) :
    lspgStationaryCond r J Vtilde k = ((J * Vtilde)ᵀ *ᵥ r) k := rfl

/-- Factorization of `lspgStationaryCond` via transpose: `Vtildeᵀ *ᵥ (Jᵀ *ᵥ r)`. -/
theorem lspgStationaryCond_eq_transpose_mulVec (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    lspgStationaryCond r J Vtilde = Vtildeᵀ *ᵥ (Jᵀ *ᵥ r) := by
  rw [lspgStationaryCond_def, lspgTestMatrix_def, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Characterization of the LSPG stationarity equation `Wᵀ r = 0`. -/
theorem lspgStationaryCond_eq_zero_iff (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    lspgStationaryCond r J Vtilde = 0 ↔ Vtildeᵀ *ᵥ (Jᵀ *ᵥ r) = 0 := by
  rw [lspgStationaryCond_eq_transpose_mulVec]

/-- Minimizing the Euclidean residual norm `l2GridNorm (r (Vtilde *ᵥ w))` over `S` is equivalent to
minimizing the half-squared objective `(1 / 2) * ∑ i, (r (Vtilde *ᵥ w) i) ^ 2` over `S`. -/
theorem isMinOn_l2GridNorm_iff_isMinOn_half_sq (r : (Fin n → ℝ) → (Fin n → ℝ))
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (S : Set (Fin rTilde → ℝ)) (z : Fin rTilde → ℝ) :
    IsMinOn (fun w ↦ NumericalAnalysis.l2GridNorm (r (Vtilde *ᵥ w))) S z ↔
      IsMinOn (fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2) S z := by
  refine forall₂_congr fun w _ ↦ ?_
  change NumericalAnalysis.l2GridNorm (r (Vtilde *ᵥ z)) ≤
      NumericalAnalysis.l2GridNorm (r (Vtilde *ᵥ w)) ↔
    (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ z) i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2
  rw [NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def,
    Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor <;> intro h <;> linarith

/-- Exact Fréchet derivative of the LSPG half-squared objective
$w \mapsto \frac{1}{2} \sum_i r_i(\tilde{V} w)^2$: if `r` has Jacobian `J` at `Vtilde *ᵥ z`,
its Fréchet derivative is `dotProductCLM (lspgStationaryCond (r (Vtilde *ᵥ z)) J Vtilde)`. -/
theorem hasFDerivAt_lspgHalfSqObj {r : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : Matrix (Fin n) (Fin n) ℝ} (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (z : Fin rTilde → ℝ)
    (hr : HasFDerivAt r (Dynamics.mulVecCLM J) (Vtilde *ᵥ z)) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2)
      (Dynamics.dotProductCLM (lspgStationaryCond (r (Vtilde *ᵥ z)) J Vtilde)) z := by
  have hV : HasFDerivAt (fun w ↦ Vtilde *ᵥ w) (Dynamics.mulVecCLM Vtilde) z :=
    (Dynamics.mulVecCLM Vtilde).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (Dynamics.mulVecCLM_apply Vtilde w).symm)
  have hcomp : HasFDerivAt (fun w ↦ r (Vtilde *ᵥ w))
      ((Dynamics.mulVecCLM J).comp (Dynamics.mulVecCLM Vtilde)) z := hr.comp z hV
  have hquad : HasFDerivAt
      (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y))
      (Dynamics.dotProductCLM ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ r (Vtilde *ᵥ z)))
      (r (Vtilde *ᵥ z)) :=
    Dynamics.hasFDerivAt_quadraticForm Matrix.transpose_one (r (Vtilde *ᵥ z))
  have hfun : (fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2) =
      fun w ↦ (1 / 2 : ℝ) *
        (r (Vtilde *ᵥ w) ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ r (Vtilde *ᵥ w)) := by
    ext w; simp only [Matrix.one_mulVec, dotProduct, sq]
  rw [hfun]
  refine (hquad.comp z hcomp).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, Dynamics.dotProductCLM_apply,
    Dynamics.mulVecCLM_apply, Matrix.one_mulVec, lspgStationaryCond_def, lspgTestMatrix_def,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- First-order necessary condition at any local minimizer of `w ↦ l2GridNorm (r (Vtilde *ᵥ w))`:
if `r` is Fréchet differentiable at `Vtilde *ᵥ z` with Jacobian `J`, then
`lspgStationaryCond (r (Vtilde *ᵥ z)) J Vtilde = 0`. -/
theorem lspgStationaryCond_eq_zero_of_isLocalMin {r : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : Matrix (Fin n) (Fin n) ℝ} {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ} {z : Fin rTilde → ℝ}
    (hmin : IsLocalMin (fun w ↦ NumericalAnalysis.l2GridNorm (r (Vtilde *ᵥ w))) z)
    (hr : HasFDerivAt r (Dynamics.mulVecCLM J) (Vtilde *ᵥ z)) :
    lspgStationaryCond (r (Vtilde *ᵥ z)) J Vtilde = 0 := by
  have hmin_sq : IsLocalMin (fun w ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2) z := by
    refine hmin.mono fun w hw ↦ ?_
    dsimp only at hw ⊢
    rw [NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def,
      Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hw
    linarith
  have hf0 : Dynamics.dotProductCLM (lspgStationaryCond (r (Vtilde *ᵥ z)) J Vtilde) = 0 :=
    hmin_sq.hasFDerivAt_eq_zero (hasFDerivAt_lspgHalfSqObj Vtilde z hr)
  ext k; have hk := DFunLike.congr_fun hf0 (Pi.single k (1 : ℝ))
  simpa only [Dynamics.dotProductCLM_apply, zero_apply, dotProduct_single, mul_one,
    Pi.zero_apply] using hk

/-- First-order necessary condition at any global minimizer of `w ↦ l2GridNorm (r (Vtilde *ᵥ w))`
with Jacobian `J`. -/
theorem lspgStationaryCond_eq_zero_of_isMinOn {r : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : Matrix (Fin n) (Fin n) ℝ} {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ} {z : Fin rTilde → ℝ}
    (hmin : IsMinOn (fun w ↦ NumericalAnalysis.l2GridNorm (r (Vtilde *ᵥ w))) Set.univ z)
    (hr : HasFDerivAt r (Dynamics.mulVecCLM J) (Vtilde *ᵥ z)) :
    lspgStationaryCond (r (Vtilde *ᵥ z)) J Vtilde = 0 :=
  lspgStationaryCond_eq_zero_of_isLocalMin (hmin.isLocalMin Filter.univ_mem) hr

/-- Exact equivalence between global residual minimization and LSPG stationarity for affine
residuals `r u = C *ᵥ u - b`. -/
theorem isMinOn_l2GridNorm_affine_iff_lspgStationaryCond {r : (Fin n → ℝ) → (Fin n → ℝ)}
    (C : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (hr : ∀ u, r u = C *ᵥ u - b)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (z : Fin rTilde → ℝ) :
    IsMinOn (fun w ↦ NumericalAnalysis.l2GridNorm (r (Vtilde *ᵥ w))) Set.univ z ↔
      lspgStationaryCond (r (Vtilde *ᵥ z)) C Vtilde = 0 := by
  constructor
  · intro hmin
    have hfun : r = fun u ↦ Dynamics.mulVecCLM C u - b := by ext u i; simp [hr u]
    have hderiv : HasFDerivAt r (Dynamics.mulVecCLM C) (Vtilde *ᵥ z) := by
      rw [hfun]; exact (Dynamics.mulVecCLM C).hasFDerivAt.sub_const b
    exact lspgStationaryCond_eq_zero_of_isMinOn hmin hderiv
  · intro hstat
    rw [isMinOn_l2GridNorm_iff_isMinOn_half_sq]
    intro w _
    have hdiff : r (Vtilde *ᵥ w) = r (Vtilde *ᵥ z) + (C * Vtilde) *ᵥ (w - z) := by
      rw [hr, hr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
    have horth : dotProduct (r (Vtilde *ᵥ z)) ((C * Vtilde) *ᵥ (w - z)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change dotProduct (lspgStationaryCond (r (Vtilde *ᵥ z)) C Vtilde) (w - z) = 0
      rw [hstat, zero_dotProduct]
    have hdot : ∀ v : Fin n → ℝ, ∑ i : Fin n, (v i) ^ 2 = dotProduct v v := fun v ↦
      Finset.sum_congr rfl fun i _ ↦ sq (v i)
    have hsq : ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2 =
        (∑ i : Fin n, (r (Vtilde *ᵥ z) i) ^ 2) +
          ∑ i : Fin n, (((C * Vtilde) *ᵥ (w - z)) i) ^ 2 := by
      rw [hdot, hdot, hdot, hdiff, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_comm ((C * Vtilde) *ᵥ (w - z)) (r (Vtilde *ᵥ z)), horth]
      ring
    have hnonneg : 0 ≤ ∑ i : Fin n, (((C * Vtilde) *ᵥ (w - z)) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ z) i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, (r (Vtilde *ᵥ w) i) ^ 2
    rw [hsq]; linarith [hnonneg]

/-- Specialization of LSPG minimization-stationarity equivalence to linear time-dependent FOMs
(`∀ u, M.f u μ = 0`). -/
theorem isMinOn_l2GridNorm_lspgResidual_linear_iff (M : ParametricOde P n) (dt : ℝ) (μ : P)
    (tCurr : ℝ) (hf : ∀ u, M.f u μ = 0) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ)
    (zPrev z : Fin rTilde → ℝ) :
    IsMinOn (fun w ↦ NumericalAnalysis.l2GridNorm (M.lspgResidual dt μ tCurr Vtilde zPrev w))
        Set.univ z ↔
      lspgStationaryCond (M.lspgResidual dt μ tCurr Vtilde zPrev z)
        ((1 / dt) • M.E μ - M.A μ) Vtilde = 0 := by
  let rLin : (Fin n → ℝ) → (Fin n → ℝ) := M.backwardEulerResidual dt μ tCurr (Vtilde *ᵥ zPrev)
  let C : Matrix (Fin n) (Fin n) ℝ := (1 / dt) • M.E μ - M.A μ
  let b : Fin n → ℝ := (1 / dt) • (M.E μ *ᵥ (Vtilde *ᵥ zPrev)) + M.B tCurr μ
  have hr : ∀ u, rLin u = C *ᵥ u - b := fun u ↦ by
    ext i
    simp only [rLin, C, b, ParametricOde.backwardEulerResidual_apply, hf u, Pi.zero_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  simpa only [ParametricOde.lspgResidual_def] using
    isMinOn_l2GridNorm_affine_iff_lspgStationaryCond C b hr Vtilde z

/-- Linearized LSPG Newton / Gauss-Newton normal-equations residual (L218–223):
$W^{\mathsf{T}} (r + W \delta)$ where $W = J \tilde{V}$. -/
def lspgNewtonResidual (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (δ : Fin rTilde → ℝ) : Fin rTilde → ℝ :=
  (lspgTestMatrix J Vtilde)ᵀ *ᵥ (r + lspgTestMatrix J Vtilde *ᵥ δ)

/-- Definitional expansion of `lspgNewtonResidual`. -/
theorem lspgNewtonResidual_def (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (δ : Fin rTilde → ℝ) :
    lspgNewtonResidual r J Vtilde δ =
      (lspgTestMatrix J Vtilde)ᵀ *ᵥ (r + lspgTestMatrix J Vtilde *ᵥ δ) := rfl

@[simp, grind =] theorem lspgNewtonResidual_apply (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (δ : Fin rTilde → ℝ) (k : Fin rTilde) :
    lspgNewtonResidual r J Vtilde δ k = ((J * Vtilde)ᵀ *ᵥ (r + (J * Vtilde) *ᵥ δ)) k := rfl

/-- One Gauss-Newton step for LSPG-ROM (L218–223):
$z^{j+1} = z^j - (W^{\mathsf{T}} W)^{-1} W^{\mathsf{T}} r$. -/
noncomputable def lspgGaussNewtonStep (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (z : Fin rTilde → ℝ) : Fin rTilde → ℝ :=
  z - ((lspgTestMatrix J Vtilde)ᵀ * lspgTestMatrix J Vtilde)⁻¹ *ᵥ lspgStationaryCond r J Vtilde

/-- Definitional expansion of `lspgGaussNewtonStep`. -/
theorem lspgGaussNewtonStep_def (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (z : Fin rTilde → ℝ) :
    lspgGaussNewtonStep r J Vtilde z = z -
      ((lspgTestMatrix J Vtilde)ᵀ * lspgTestMatrix J Vtilde)⁻¹ *ᵥ
        lspgStationaryCond r J Vtilde := rfl

@[simp, grind =] theorem lspgGaussNewtonStep_apply (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (z : Fin rTilde → ℝ) (k : Fin rTilde) :
    lspgGaussNewtonStep r J Vtilde z k =
      (z - ((J * Vtilde)ᵀ * (J * Vtilde))⁻¹ *ᵥ ((J * Vtilde)ᵀ *ᵥ r)) k := rfl

/-- When `Wᵀ * W` is invertible (`W = J * Vtilde`), the Gauss-Newton increment
`lspgGaussNewtonStep r J Vtilde z - z` annihilates `lspgNewtonResidual r J Vtilde`. -/
theorem lspgNewtonResidual_gaussNewtonStep_eq_zero {r : Fin n → ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ}
    (hInv : IsUnit ((lspgTestMatrix J Vtilde)ᵀ * lspgTestMatrix J Vtilde))
    (z : Fin rTilde → ℝ) :
    lspgNewtonResidual r J Vtilde (lspgGaussNewtonStep r J Vtilde z - z) = 0 := by
  let W := lspgTestMatrix J Vtilde
  have hstep : lspgGaussNewtonStep r J Vtilde z - z =
      -((Wᵀ * W)⁻¹ *ᵥ lspgStationaryCond r J Vtilde) := by rw [lspgGaussNewtonStep_def]; abel
  calc lspgNewtonResidual r J Vtilde (lspgGaussNewtonStep r J Vtilde z - z)
      = Wᵀ *ᵥ r + Wᵀ *ᵥ (W *ᵥ -((Wᵀ * W)⁻¹ *ᵥ lspgStationaryCond r J Vtilde)) := by
        rw [lspgNewtonResidual_def, hstep, Matrix.mulVec_add]
    _ = Wᵀ *ᵥ r - (Wᵀ * W) *ᵥ ((Wᵀ * W)⁻¹ *ᵥ (Wᵀ *ᵥ r)) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← lspgStationaryCond_def,
          sub_eq_add_neg]
    _ = 0 := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
          Matrix.one_mulVec, sub_self]

/-- The linearized residual minimization problem `min_δ ‖r + J (Vtilde *ᵥ δ)‖₂` is equivalent
to solving `lspgNewtonResidual r J Vtilde δ = 0`. -/
theorem isMinOn_l2GridNorm_linearized_iff (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (δ : Fin rTilde → ℝ) :
    IsMinOn (fun d ↦ NumericalAnalysis.l2GridNorm (r + J *ᵥ (Vtilde *ᵥ d))) Set.univ δ ↔
      lspgNewtonResidual r J Vtilde δ = 0 := by
  let rAff : (Fin n → ℝ) → (Fin n → ℝ) := fun u ↦ J *ᵥ u - (-r)
  have hr : ∀ u, rAff u = J *ᵥ u - (-r) := fun _ ↦ rfl
  have hfn : (fun d ↦ NumericalAnalysis.l2GridNorm (r + J *ᵥ (Vtilde *ᵥ d))) =
      fun d ↦ NumericalAnalysis.l2GridNorm (rAff (Vtilde *ᵥ d)) := by
    ext d; simp only [rAff, sub_neg_eq_add, add_comm]
  rw [hfn, isMinOn_l2GridNorm_affine_iff_lspgStationaryCond J (-r) hr Vtilde δ]
  have heq : lspgStationaryCond (rAff (Vtilde *ᵥ δ)) J Vtilde =
      lspgNewtonResidual r J Vtilde δ := by
    rw [lspgStationaryCond_def, lspgNewtonResidual_def, lspgTestMatrix_def]
    simp only [rAff, sub_neg_eq_add, Matrix.mulVec_mulVec, add_comm]
  rw [heq]

/-- Fixed-point characterization: when `Wᵀ * W` is invertible, `z` is a fixed point of
`lspgGaussNewtonStep` if and only if `lspgStationaryCond r J Vtilde = 0`. -/
theorem lspgGaussNewtonStep_eq_self_iff {r : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ}
    (hInv : IsUnit ((lspgTestMatrix J Vtilde)ᵀ * lspgTestMatrix J Vtilde)) (z : Fin rTilde → ℝ) :
    lspgGaussNewtonStep r J Vtilde z = z ↔ lspgStationaryCond r J Vtilde = 0 := by
  rw [lspgGaussNewtonStep_def, sub_eq_self]
  constructor
  · intro h
    have hmul := congrArg (((lspgTestMatrix J Vtilde)ᵀ * lspgTestMatrix J Vtilde) *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  · intro h; rw [h, Matrix.mulVec_zero]

/-- EIM hyper-reduced LSPG residual `Ur *ᵥ eimCoeff Ur Pr r` (L224). -/
noncomputable def eimLspgResidual (Ur Pr : Matrix (Fin n) (Fin mr) ℝ) (r : Fin n → ℝ) :
    Fin n → ℝ := Ur *ᵥ eimCoeff Ur Pr r

/-- Definitional expansion of `eimLspgResidual`. -/
theorem eimLspgResidual_def (Ur Pr : Matrix (Fin n) (Fin mr) ℝ) (r : Fin n → ℝ) :
    eimLspgResidual Ur Pr r = Ur *ᵥ eimCoeff Ur Pr r := rfl
@[simp, grind =] theorem eimLspgResidual_apply (Ur Pr : Matrix (Fin n) (Fin mr) ℝ)
    (r : Fin n → ℝ) (i : Fin n) : eimLspgResidual Ur Pr r i = (Ur *ᵥ eimCoeff Ur Pr r) i := rfl

/-- Projector representation of `eimLspgResidual`: `Matrix.deimProj Ur Pr *ᵥ r`. -/
theorem eimLspgResidual_eq_deimProj (Ur Pr : Matrix (Fin n) (Fin mr) ℝ) (r : Fin n → ℝ) :
    eimLspgResidual Ur Pr r = Matrix.deimProj Ur Pr *ᵥ r := by
  rw [eimLspgResidual_def, mulVec_eimCoeff_eq_deimProj]

/-- Sparse evaluation of `eimLspgResidual` with selection matrix `Matrix.deimSelectionMatrix pr`. -/
theorem eimLspgResidual_deimSelectionMatrix_eq (Ur : Matrix (Fin n) (Fin mr) ℝ)
    (pr : Fin mr → Fin n) (r : Fin n → ℝ) :
    eimLspgResidual Ur (Matrix.deimSelectionMatrix pr) r =
      Ur *ᵥ ((Ur.submatrix pr id)⁻¹ *ᵥ (fun j ↦ r (pr j))) := by
  rw [eimLspgResidual_def, eimCoeff_deimSelectionMatrix_eq_submatrix]

/-- Exact recovery of `eimLspgResidual` when `r = Ur *ᵥ cr` and `IsUnit (Prᵀ * Ur)`. -/
theorem eimLspgResidual_eq_self_of_mem_range {Ur Pr : Matrix (Fin n) (Fin mr) ℝ}
    (hInv : IsUnit (Prᵀ * Ur)) {r : Fin n → ℝ} {cr : Fin mr → ℝ} (hr : r = Ur *ᵥ cr) :
    eimLspgResidual Ur Pr r = r := by
  rw [eimLspgResidual_eq_deimProj, hr, Matrix.deimProj_mulVec_of_mem_range hInv cr]

/-- EIM hyper-reduced LSPG left test matrix `UJ * ((PJᵀ * UJ)⁻¹ * (PJᵀ * (J * Vtilde)))` (L224). -/
noncomputable def eimLspgTestMatrix (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    Matrix (Fin n) (Fin rTilde) ℝ :=
  UJ * ((PJᵀ * UJ)⁻¹ * (PJᵀ * lspgTestMatrix J Vtilde))

/-- Definitional expansion of `eimLspgTestMatrix`. -/
theorem eimLspgTestMatrix_def (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    eimLspgTestMatrix UJ PJ J Vtilde = UJ * ((PJᵀ * UJ)⁻¹ * (PJᵀ * lspgTestMatrix J Vtilde)) := rfl
@[simp, grind =] theorem eimLspgTestMatrix_apply (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (i : Fin n)
    (k : Fin rTilde) :
    eimLspgTestMatrix UJ PJ J Vtilde i k = (UJ * ((PJᵀ * UJ)⁻¹ * (PJᵀ * (J * Vtilde)))) i k := rfl

/-- Projector factorization
`eimLspgTestMatrix UJ PJ J Vtilde = deimProj UJ PJ * lspgTestMatrix J Vtilde`. -/
theorem eimLspgTestMatrix_eq_deimProj_mul (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ)
    (J : Matrix (Fin n) (Fin n) ℝ) (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    eimLspgTestMatrix UJ PJ J Vtilde = Matrix.deimProj UJ PJ * lspgTestMatrix J Vtilde := by
  rw [eimLspgTestMatrix_def, Matrix.deimProj_def, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Sparse row-selected evaluation of `eimLspgTestMatrix` with `Matrix.deimSelectionMatrix pJ`:
only the `mJ` rows of `J * Vtilde` indexed by `pJ` are accessed. -/
theorem eimLspgTestMatrix_deimSelectionMatrix_eq (UJ : Matrix (Fin n) (Fin mJ) ℝ)
    (pJ : Fin mJ → Fin n) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    eimLspgTestMatrix UJ (Matrix.deimSelectionMatrix pJ) J Vtilde =
      UJ * ((UJ.submatrix pJ id)⁻¹ * ((J * Vtilde).submatrix pJ id)) := by
  rw [eimLspgTestMatrix_def, lspgTestMatrix_def, Matrix.transpose_deimSelectionMatrix_mul,
    Matrix.transpose_deimSelectionMatrix_mul]

/-- Exact recovery of `eimLspgTestMatrix` when the columns of `J * Vtilde` lie in `range(UJ)`
(`lspgTestMatrix J Vtilde = UJ * CJ`) and `IsUnit (PJᵀ * UJ)`. -/
theorem eimLspgTestMatrix_eq_self_of_mem_range {UJ PJ : Matrix (Fin n) (Fin mJ) ℝ}
    (hInv : IsUnit (PJᵀ * UJ)) {J : Matrix (Fin n) (Fin n) ℝ}
    {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ} {CJ : Matrix (Fin mJ) (Fin rTilde) ℝ}
    (hJ : lspgTestMatrix J Vtilde = UJ * CJ) :
    eimLspgTestMatrix UJ PJ J Vtilde = lspgTestMatrix J Vtilde := by
  rw [eimLspgTestMatrix_eq_deimProj_mul, hJ, ← Matrix.mul_assoc, Matrix.deimProj_mul_left hInv]

/-- EIM hyper-reduced LSPG stationarity vector
`(eimLspgTestMatrix UJ PJ J Vtilde)ᵀ *ᵥ eimLspgResidual Ur Pr r` (L224). -/
noncomputable def eimLspgStationaryCond (Ur Pr : Matrix (Fin n) (Fin mr) ℝ)
    (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ) (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) : Fin rTilde → ℝ :=
  (eimLspgTestMatrix UJ PJ J Vtilde)ᵀ *ᵥ eimLspgResidual Ur Pr r

/-- Definitional expansion of `eimLspgStationaryCond`. -/
theorem eimLspgStationaryCond_def (Ur Pr : Matrix (Fin n) (Fin mr) ℝ)
    (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ) (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    eimLspgStationaryCond Ur Pr UJ PJ r J Vtilde =
      (eimLspgTestMatrix UJ PJ J Vtilde)ᵀ *ᵥ eimLspgResidual Ur Pr r := rfl
@[simp, grind =] theorem eimLspgStationaryCond_apply (Ur Pr : Matrix (Fin n) (Fin mr) ℝ)
    (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ) (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) (k : Fin rTilde) :
    eimLspgStationaryCond Ur Pr UJ PJ r J Vtilde k =
      ((eimLspgTestMatrix UJ PJ J Vtilde)ᵀ *ᵥ eimLspgResidual Ur Pr r) k := rfl

/-- Offline-online compressed form of `eimLspgStationaryCond`: the `n`-dimensional inner product
reduces via the precomputable `mJ × mr` cross-Gramian `UJᵀ * Ur` to sampled evaluations
`PJᵀ * lspgTestMatrix J Vtilde` and `eimCoeff Ur Pr r`. -/
theorem eimLspgStationaryCond_compressed (Ur Pr : Matrix (Fin n) (Fin mr) ℝ)
    (UJ PJ : Matrix (Fin n) (Fin mJ) ℝ) (r : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (Vtilde : Matrix (Fin n) (Fin rTilde) ℝ) :
    eimLspgStationaryCond Ur Pr UJ PJ r J Vtilde =
      (PJᵀ * lspgTestMatrix J Vtilde)ᵀ *ᵥ
        (((PJᵀ * UJ)⁻¹)ᵀ *ᵥ ((UJᵀ * Ur) *ᵥ eimCoeff Ur Pr r)) := by
  rw [eimLspgStationaryCond_def, eimLspgTestMatrix_def, eimLspgResidual_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Exact agreement between `eimLspgStationaryCond` and `lspgStationaryCond` when both the residual
`r` and the test matrix columns `J * Vtilde` lie in their respective EIM subspaces with invertible
interpolation matrices. -/
theorem eimLspgStationaryCond_eq_lspgStationaryCond {Ur Pr : Matrix (Fin n) (Fin mr) ℝ}
    {UJ PJ : Matrix (Fin n) (Fin mJ) ℝ} (hInvR : IsUnit (Prᵀ * Ur)) (hInvJ : IsUnit (PJᵀ * UJ))
    {r : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ} {Vtilde : Matrix (Fin n) (Fin rTilde) ℝ}
    {cr : Fin mr → ℝ} {CJ : Matrix (Fin mJ) (Fin rTilde) ℝ}
    (hr : r = Ur *ᵥ cr) (hJ : lspgTestMatrix J Vtilde = UJ * CJ) :
    eimLspgStationaryCond Ur Pr UJ PJ r J Vtilde = lspgStationaryCond r J Vtilde := by
  rw [eimLspgStationaryCond_def, eimLspgResidual_eq_self_of_mem_range hInvR hr,
    eimLspgTestMatrix_eq_self_of_mem_range hInvJ hJ, lspgStationaryCond_def]

/-- **Counterexample to nonlinear LSPG stationarity-minimization equivalence (`\label{eq:LSPG-ROM}`,
L204–211)**: on a concrete two-dimensional nonlinear `ParametricOde` (`E = I`, `A = I`,
`f(u) = [u₀², 0]`, `B = [-2, 0]`) with orthonormal column `Ṽ = [1, 0]ᵀ`, `z = 0` is an exact
stationary point of the LSPG equation (`J(0) = 0`, `W(0)ᵀ r(0) = 0`) with residual norm `2`, yet
`z = ![1]` achieves strictly smaller residual norm `1 < 2`, so `z = 0` is not a minimizer. -/
theorem lspg_nonlinear_stationary_not_min_witness :
    let M : ParametricOde ℝ 2 :=
      { E := fun _ ↦ 1, A := fun _ ↦ 1, f := fun u _ ↦ ![u 0 ^ 2, 0], B := fun _ _ ↦ ![-2, 0] }
    let Vtilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let J0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Vtilde ∧
      HasFDerivAt (fun u ↦ M.backwardEulerResidual 1 0 1 0 u)
        (Dynamics.mulVecCLM J0) (Vtilde *ᵥ 0) ∧
      lspgStationaryCond (M.lspgResidual 1 0 1 Vtilde 0 0) J0 Vtilde = 0 ∧
      NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 ![1]) = 1 ∧
      NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 0) = 2 ∧
      ¬ IsMinOn (fun w ↦ NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 w))
        Set.univ 0 := by
  dsimp only
  let M : ParametricOde ℝ 2 :=
    { E := fun _ ↦ 1, A := fun _ ↦ 1, f := fun u _ ↦ ![u 0 ^ 2, 0], B := fun _ _ ↦ ![-2, 0] }
  let Vtilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let J0 : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hV : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Vtilde := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b; fin_cases a; fin_cases b; simp [Vtilde, Matrix.mul_apply]
  have hres_formula : ∀ u : Fin 2 → ℝ, M.backwardEulerResidual 1 0 1 0 u = ![2 - u 0 ^ 2, 0] := by
    intro u; ext i; fin_cases i <;>
      simp [M, ParametricOde.backwardEulerResidual_apply, Matrix.one_mulVec]; ring
  have hderiv : HasFDerivAt (fun u ↦ M.backwardEulerResidual 1 0 1 0 u)
      (Dynamics.mulVecCLM J0) (Vtilde *ᵥ 0) := by
    have hV0 : Vtilde *ᵥ (0 : Fin 1 → ℝ) = 0 := Matrix.mulVec_zero Vtilde
    have hJ0 : Dynamics.mulVecCLM J0 =
        ContinuousLinearMap.pi fun _ : Fin 2 ↦ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
      ext x i; simp [J0]
    rw [hV0, hJ0]
    have hfun : (fun u : Fin 2 → ℝ ↦ M.backwardEulerResidual 1 0 1 0 u) =
        fun u ↦ ![2 - u 0 ^ 2, 0] := funext hres_formula
    rw [hfun]
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have hp0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
          (0 : Fin 2 → ℝ) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      have hsq : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0 ^ 2)
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) := by
        simpa [pow_two] using hp0.fun_mul hp0
      simpa using (hasFDerivAt_const (2 : ℝ) (0 : Fin 2 → ℝ)).fun_sub hsq
    · exact hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)
  have hstat : lspgStationaryCond (M.lspgResidual 1 0 1 Vtilde 0 0) J0 Vtilde = 0 := by
    ext k; simp [J0]
  have hV0_mul : Vtilde *ᵥ (0 : Fin 1 → ℝ) = 0 := Matrix.mulVec_zero Vtilde
  have hnorm1 : NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 ![1]) = 1 := by
    have hV1 : (Vtilde *ᵥ ![1]) 0 = 1 := by simp [Vtilde, Matrix.mulVec, dotProduct]
    rw [ParametricOde.lspgResidual_def, hV0_mul, hres_formula, hV1,
      NumericalAnalysis.l2GridNorm_def, Fin.sum_univ_two]
    norm_num
  have hnorm0 : NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 0) = 2 := by
    rw [ParametricOde.lspgResidual_def, hV0_mul, hres_formula,
      NumericalAnalysis.l2GridNorm_def, Fin.sum_univ_two]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hV, hderiv, hstat, hnorm1, hnorm0, fun hmin ↦ ?_⟩
  have hle := hmin (Set.mem_univ (![1] : Fin 1 → ℝ))
  change NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 0) ≤
    NumericalAnalysis.l2GridNorm (M.lspgResidual 1 0 1 Vtilde 0 ![1]) at hle
  rw [hnorm0, hnorm1] at hle
  linarith

end LspgRom

/-! ### 3. Nonlinear Manifold Augmentation and Linear-Subspace Barrier (Section 2.4) -/

section NonlinearManifold

variable {n r r₂ : ℕ}

/-- Nonlinear-manifold-augmented approximation (`\label{sec:NManifold}`)
$\bar{\mathbf{u}} = V_1 z_1 + V_2 g(z_1)$. -/
def nonlinearManifoldApprox (V₁ : Matrix (Fin n) (Fin r) ℝ) (V₂ : Matrix (Fin n) (Fin r₂) ℝ)
    (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ) : Fin n → ℝ :=
  V₁ *ᵥ z₁ + V₂ *ᵥ g z₁

/-- Definitional expansion of `nonlinearManifoldApprox`. -/
theorem nonlinearManifoldApprox_def (V₁ : Matrix (Fin n) (Fin r) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ) :
    nonlinearManifoldApprox V₁ V₂ g z₁ = V₁ *ᵥ z₁ + V₂ *ᵥ g z₁ := rfl

@[simp, grind =] theorem nonlinearManifoldApprox_apply (V₁ : Matrix (Fin n) (Fin r) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ)
    (i : Fin n) :
    nonlinearManifoldApprox V₁ V₂ g z₁ i = (V₁ *ᵥ z₁) i + (V₂ *ᵥ g z₁) i := rfl

/-- Exact linear-subspace embedding: every nonlinear-manifold approximation
`V₁ *ᵥ z₁ + V₂ *ᵥ g z₁` lies in the augmented linear subspace spanned by `concatCols V₁ V₂`,
with coordinate vector `Fin.addCases z₁ (g z₁)`. -/
theorem nonlinearManifoldApprox_eq_concatCols_mulVec (V₁ : Matrix (Fin n) (Fin r) ℝ)
    (V₂ : Matrix (Fin n) (Fin r₂) ℝ) (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ) :
    nonlinearManifoldApprox V₁ V₂ g z₁ = concatCols V₁ V₂ *ᵥ Fin.addCases z₁ (g z₁) := by
  ext i
  rw [nonlinearManifoldApprox_apply]; simp_rw [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_add]
  simp only [concatCols_apply_castAdd, concatCols_apply_natAdd, Fin.addCases_left,
    Fin.addCases_right]

/-- **Linear-subspace-limited-accuracy barrier (`\label{sec:NManifold}`)**: when
`concatCols V₁ V₂` has orthonormal columns, the orthogonal projection error onto `concatCols V₁ V₂`
lower-bounds the Euclidean error of every nonlinear-manifold approximation `V₁ z₁ + V₂ g(z₁)`. -/
theorem l2GridNorm_sub_qOrthProj_concatCols_le_nonlinearManifoldApprox
    {V₁ : Matrix (Fin n) (Fin r) ℝ} {V₂ : Matrix (Fin n) (Fin r₂) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂))
    (u : Fin n → ℝ) (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ) :
    NumericalAnalysis.l2GridNorm
        (u - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂) *ᵥ u) ≤
      NumericalAnalysis.l2GridNorm (u - nonlinearManifoldApprox V₁ V₂ g z₁) := by
  rw [nonlinearManifoldApprox_eq_concatCols_mulVec, l2GridNorm_eq_qNorm_one,
    l2GridNorm_eq_qNorm_one]
  exact hV.qNorm_sub_qOrthProj_le Matrix.PosSemidef.one u (Fin.addCases z₁ (g z₁))

/-- Additive-projector form of the linear-subspace-limited-accuracy barrier when `V₁` and `V₂` are
mutually orthogonal column-orthonormal bases. -/
theorem l2GridNorm_sub_qOrthProj_add_le_nonlinearManifoldApprox
    {V₁ : Matrix (Fin n) (Fin r) ℝ} {V₂ : Matrix (Fin n) (Fin r₂) ℝ}
    (h₁ : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V₁)
    (h₂ : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) V₂)
    (horth : V₁ᵀ * V₂ = 0) (u : Fin n → ℝ) (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ) :
    NumericalAnalysis.l2GridNorm
        (u - (Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V₁ +
          Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) V₂) *ᵥ u) ≤
      NumericalAnalysis.l2GridNorm (u - nonlinearManifoldApprox V₁ V₂ g z₁) := by
  obtain ⟨hV, hproj⟩ := isQOrthonormal_concatCols h₁ h₂ horth
  rw [← hproj]
  exact l2GridNorm_sub_qOrthProj_concatCols_le_nonlinearManifoldApprox hV u g z₁

/-- Strictly positive accuracy floor: if `u` has nonzero orthogonal complement outside
`concatCols V₁ V₂`, then every nonlinear-manifold approximation `V₁ z₁ + V₂ g(z₁)` stays strictly
bounded away from `u` by `‖(I - Π_{V₁, V₂}) u‖₂ > 0`. -/
theorem pos_l2GridNorm_sub_nonlinearManifoldApprox_of_ne
    {V₁ : Matrix (Fin n) (Fin r) ℝ} {V₂ : Matrix (Fin n) (Fin r₂) ℝ}
    (hV : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂))
    {u : Fin n → ℝ}
    (hperp : (1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂)) *ᵥ u ≠ 0) :
    0 < NumericalAnalysis.l2GridNorm
        ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂)) *ᵥ u) ∧
      ∀ (g : (Fin r → ℝ) → (Fin r₂ → ℝ)) (z₁ : Fin r → ℝ),
        NumericalAnalysis.l2GridNorm
            ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂)) *ᵥ u) ≤
          NumericalAnalysis.l2GridNorm (u - nonlinearManifoldApprox V₁ V₂ g z₁) ∧
          nonlinearManifoldApprox V₁ V₂ g z₁ ≠ u := by
  have hsub : (1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂)) *ᵥ u =
      u - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂) *ᵥ u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hpos : 0 < NumericalAnalysis.l2GridNorm
      ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂)) *ᵥ u) :=
    (NumericalAnalysis.l2GridNorm_pos_iff _).mpr hperp
  refine ⟨hpos, fun g z₁ ↦ ?_⟩
  have hle : NumericalAnalysis.l2GridNorm
      ((1 - Matrix.qOrthProj (1 : Matrix (Fin n) (Fin n) ℝ) (concatCols V₁ V₂)) *ᵥ u) ≤
      NumericalAnalysis.l2GridNorm (u - nonlinearManifoldApprox V₁ V₂ g z₁) := by
    rw [hsub]; exact l2GridNorm_sub_qOrthProj_concatCols_le_nonlinearManifoldApprox hV u g z₁
  refine ⟨hle, fun heq ↦ ?_⟩
  rw [heq, sub_self, NumericalAnalysis.l2GridNorm_zero] at hle; linarith

/-- Non-vacuity witness for the nonlinear-manifold accuracy barrier on `Fin 3`: for nontrivial
orthogonal unit columns `V₁ = [3/5, 4/5, 0]ᵀ`, `V₂ = [-4/5, 3/5, 0]ᵀ` and target
`u = ![1, 2, 3]`, no choice of `(g, z₁)` can achieve Euclidean error below `3`. -/
theorem nonlinearManifoldApprox_barrier_witness :
    let V₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![3 / 5, 4 / 5, 0] i
    let V₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![-4 / 5, 3 / 5, 0] i
    let u : Fin 3 → ℝ := ![1, 2, 3]
    Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) V₁ ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) V₂ ∧
      V₁ᵀ * V₂ = 0 ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) (concatCols V₁ V₂) ∧
      NumericalAnalysis.l2GridNorm
        ((1 - Matrix.qOrthProj (1 : Matrix (Fin 3) (Fin 3) ℝ) (concatCols V₁ V₂)) *ᵥ u) = 3 ∧
      ∀ (g : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (z₁ : Fin 1 → ℝ),
        3 ≤ NumericalAnalysis.l2GridNorm (u - nonlinearManifoldApprox V₁ V₂ g z₁) ∧
          nonlinearManifoldApprox V₁ V₂ g z₁ ≠ u := by
  dsimp only
  let V₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![3 / 5, 4 / 5, 0] i
  let V₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![-4 / 5, 3 / 5, 0] i
  let u : Fin 3 → ℝ := ![1, 2, 3]
  have h₁ : Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) V₁ := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b; fin_cases a; fin_cases b
    simp [V₁, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have h₂ : Matrix.IsQOrthonormal (1 : Matrix (Fin 3) (Fin 3) ℝ) V₂ := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    ext a b; fin_cases a; fin_cases b
    simp [V₂, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  have horth : V₁ᵀ * V₂ = 0 := by
    ext a b; fin_cases a; fin_cases b
    simp [V₁, V₂, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]; norm_num
  obtain ⟨hV, hproj⟩ := isQOrthonormal_concatCols h₁ h₂ horth
  have hperp_vec : (1 - Matrix.qOrthProj (1 : Matrix (Fin 3) (Fin 3) ℝ) (concatCols V₁ V₂)) *ᵥ
      u = ![0, 0, 3] := by
    rw [hproj, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec]
    ext i; fin_cases i <;>
      simp [Matrix.qOrthProj_def, V₁, V₂, u, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three, Function.swap] <;> norm_num
  have hperp_norm : NumericalAnalysis.l2GridNorm
      ((1 - Matrix.qOrthProj (1 : Matrix (Fin 3) (Fin 3) ℝ) (concatCols V₁ V₂)) *ᵥ u) = 3 := by
    rw [hperp_vec, NumericalAnalysis.l2GridNorm_def, Fin.sum_univ_three]; norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hperp_ne :
      (1 - Matrix.qOrthProj (1 : Matrix (Fin 3) (Fin 3) ℝ) (concatCols V₁ V₂)) *ᵥ u ≠ 0 := by
    intro h0; have h2 := congrFun h0 2; rw [hperp_vec] at h2; norm_num at h2
  have hbar := (pos_l2GridNorm_sub_nonlinearManifoldApprox_of_ne hV hperp_ne).2
  simp_rw [hperp_norm] at hbar; exact ⟨h₁, h₂, horth, hV, hperp_norm, hbar⟩

end NonlinearManifold

end Papers.arxiv_2605_29769
