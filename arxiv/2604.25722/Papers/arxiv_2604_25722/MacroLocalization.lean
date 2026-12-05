module

/- Source paper attribution (adapted work):
P. N. Vabishchevich, "Computational homogenization of unsteady flows in a periodic porous medium",
arXiv:2604.25722 (v1, 2026-04-28), https://arxiv.org/abs/2604.25722v1.
Copyright © 2026 P. N. Vabishchevich. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2604_25722.Permeability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Macroscale Memory Localization and A Priori Energy Estimate

Formalizes §3.2 of P. N. Vabishchevich (*"Computational homogenization of unsteady flows in a
periodic porous medium"*, `arXiv:2604.25722v1`): the constant-force macroscale flux, the nonlocal
and localized macroscale filtration systems on `SobolevH1 Ω`, their exact equivalence via
exponential-memory auxiliary variables, the continuous-time a priori energy estimate, uniqueness up
to a spatially constant shift, and an intended-domain non-vacuity witness on `unitPeriodCell 2`.

## Main declarations

- **Constant-force unsteady macro flux**: `constantForceMacroFlux`, `constantForceMacroFlux_def`,
  `constantForceMacroFlux_eq_sub`, `constantForceMacroFlux_eq_sub_sum`,
  `continuous_constantForceMacroFlux`, `cellConstantForceMacroFlux`,
  `cellConstantForceMacroFlux_def`, `cellConstantForceMacroFlux_eq_sub_tensor`,
  `continuous_cellConstantForceMacroFlux`, `cellConstantForceMacroFlux_eq_residual_add_integral`,
  `cellConstantForceMacroFlux_eq_add_intervalIntegral`.
- **Nonlocal and localized formulations**: `macroTruncMemoryTerm`, `macroTruncMemoryTerm_def`,
  `macroTruncMemoryTerm_zero`, `IsWeakNonlocalMacroSolution`, `isWeakNonlocalMacroSolution_iff`,
  `IsWeakLocalizedMacroSolution`, `isWeakLocalizedMacroSolution_iff`,
  `classicalNonlocalMacroFlux`, `classicalNonlocalMacroFlux_def`, `classicalNonlocalMacroFlux_zero`,
  `IsClassicalNonlocalMacroFlux`, `isClassicalNonlocalMacroFlux_iff`,
  `classicalLocalizedMacroFlux`, `classicalLocalizedMacroFlux_def`,
  `IsClassicalLocalizedMacroFlux`, `isClassicalLocalizedMacroFlux_iff`,
  `classicalLocalizedMacroFlux_eq_nonlocal_of_gradient_eq`.
- **Auxiliary memory variables & equivalence**: `macroMemoryAux`, `macroMemoryAux_def`,
  `macroMemoryAux_zero`, `hasDerivAt_macroMemoryAux`, `deriv_macroMemoryAux_add_smul_sub`,
  `gradient_macroMemoryAux`, `sum_sobolevGradForm_macroMemoryAux_eq`,
  `isWeakLocalizedMacroSolution_of_nonlocal`, `localized_aux_eq_macroMemoryAux`,
  `isWeakNonlocalMacroSolution_of_localized`, `weakNonlocalMacro_iff_localized`.
- **A priori energy estimate & uniqueness**: `localizedMacro_aux_elim`,
  `localizedMacro_pointwise_energy_le`, `macroLocalization_apriori_estimate`,
  `macroLocalization_apriori_estimate_of_cell`, `sobolevGradForm_self_eq_zero_of_zero_forcing`,
  `gradient_eq_zero_of_zero_forcing`, `gradient_eq_of_isWeakLocalizedMacroSolution`.
- **Non-vacuity witness**: `exists_nontrivial_macroLocalization_solution`.

## Source correspondence

- `arXiv:2604.25722v1` (`filtrMem.tex`), §3.2: `\label{3.14}`–`\label{3.16}`
  (`constantForceMacroFlux`, `macroTruncMemoryTerm`, `IsWeakNonlocalMacroSolution`,
  `IsClassicalNonlocalMacroFlux`), `\label{3.17}`–`\label{3.21}` (`macroMemoryAux`,
  `IsWeakLocalizedMacroSolution`, `IsClassicalLocalizedMacroFlux`,
  `weakNonlocalMacro_iff_localized`), and Theorem 1 (`\label{t-1}`, `\label{3.22}`–`\label{3.27}`:
  `localizedMacro_aux_elim`, `localizedMacro_pointwise_energy_le`,
  `macroLocalization_apriori_estimate`, `macroLocalization_apriori_estimate_of_cell`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2604_25722

open Filter InnerProductSpace Matrix MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Constant-Force Unsteady Macro Flux -/

section ConstantForceFlux
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec
local notation "Cell" => PeriodicPorousCell d

private lemma domainL2MatrixCLM_sum {ι : Type*} (Ω : Dom) (s : Finset ι) (K : ι → Mat) :
    domainL2MatrixCLM Ω (∑ k ∈ s, K k) = ∑ k ∈ s, domainL2MatrixCLM Ω (K k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [domainL2MatrixCLM_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, domainL2MatrixCLM_add, ih]

private lemma sobolevGradForm_sum_matrix {ι : Type*} (Ω : Dom) (s : Finset ι) (K : ι → Mat)
    (u v : H1 Ω) :
    sobolevGradForm Ω (∑ k ∈ s, K k) u v = ∑ k ∈ s, sobolevGradForm Ω (K k) u v := by
  simp only [sobolevGradForm_eq_inner, domainL2MatrixCLM_sum, sum_apply, sum_inner]

private lemma continuousOn_sobolevGradForm (Ω : Dom) (K : Mat) {u v : ℝ → H1 Ω} {s : Set ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ sobolevGradForm Ω K (u t) (v t)) s := by
  simp_rw [sobolevGradForm_eq_inner, ← TauCeti.W1p.gradientL_apply]
  exact ContinuousOn.inner (𝕜 := ℝ)
    ((domainL2MatrixCLM Ω K).continuous.comp_continuousOn
      (TauCeti.W1p.gradientL.continuous.comp_continuousOn hu))
    (TauCeti.W1p.gradientL.continuous.comp_continuousOn hv)

/-- Unsteady macroscale flux $\bm g(t) = (\bar{K} - \Phi^m(t)) \bm f$ in $L^2(\Omega;\mathbb{R}^d)$
for a time-independent body force $\bm f$. -/
def constantForceMacroFlux (Ω : Dom) (Kbar : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ)
    (f : L2V Ω) (t : ℝ) : L2V Ω :=
  domainL2MatrixCLM Ω (Kbar - Matrix.expUnsteadyForcingTensor a lam m t) f
theorem constantForceMacroFlux_def (Ω : Dom) (Kbar : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ)
    (m : ℕ) (f : L2V Ω) (t : ℝ) : constantForceMacroFlux Ω Kbar a lam m f t =
      domainL2MatrixCLM Ω (Kbar - Matrix.expUnsteadyForcingTensor a lam m t) f := rfl
/-- Decomposition $\bm g(t) = \bar{K}\bm f - \Phi^m(t)\bm f$ in $L^2(\Omega;\mathbb{R}^d)$. -/
theorem constantForceMacroFlux_eq_sub (Ω : Dom) (Kbar : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ)
    (m : ℕ) (f : L2V Ω) (t : ℝ) : constantForceMacroFlux Ω Kbar a lam m f t =
      domainL2MatrixCLM Ω Kbar f -
        domainL2MatrixCLM Ω (Matrix.expUnsteadyForcingTensor a lam m t) f := by
  rw [constantForceMacroFlux_def, domainL2MatrixCLM_sub, sub_apply]
/-- Modal-sum expansion of the constant-force macroscale flux in $L^2(\Omega;\mathbb{R}^d)$. -/
theorem constantForceMacroFlux_eq_sub_sum (Ω : Dom) (Kbar : Mat) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) (f : L2V Ω) (t : ℝ) : constantForceMacroFlux Ω Kbar a lam m f t =
      domainL2MatrixCLM Ω Kbar f - ∑ k ∈ Finset.range m,
        (Real.exp (-lam k * t) / lam k) • domainL2MatrixCLM Ω (modalOuterMatrix a k) f := by
  rw [constantForceMacroFlux_eq_sub, Matrix.expUnsteadyForcingTensor_def, domainL2MatrixCLM_sum,
    sum_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [domainL2MatrixCLM_smul, smul_apply, ← modalOuterMatrix_def]
/-- Continuity in time of the constant-force macroscale flux $t \mapsto \bm g(t)$. -/
theorem continuous_constantForceMacroFlux (Ω : Dom) (Kbar : Mat) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) (f : L2V Ω) : Continuous (constantForceMacroFlux Ω Kbar a lam m f) := by
  rw [show constantForceMacroFlux Ω Kbar a lam m f = fun t ↦ domainL2MatrixCLM Ω Kbar f -
      ∑ k ∈ Finset.range m,
        (Real.exp (-lam k * t) / lam k) • domainL2MatrixCLM Ω (modalOuterMatrix a k) f from
      funext (constantForceMacroFlux_eq_sub_sum Ω Kbar a lam m f)]
  refine continuous_const.sub (continuous_finsetSum _ fun k _ ↦ ?_)
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const (lam k)).smul
    continuous_const

/-- Cell-homogenized specialization of `constantForceMacroFlux` via `cellSteadyPermeability`. -/
def cellConstantForceMacroFlux (Ω : Dom) (cell : Cell) (hcell : cell.IsWellFormed)
    (φ : ℕ → CellL2 cell) (lam : ℕ → ℝ) (m : ℕ) (f : L2V Ω) (t : ℝ) : L2V Ω :=
  constantForceMacroFlux Ω (cellSteadyPermeability cell hcell φ lam)
    (cellModalCoeff cell hcell φ) lam m f t
theorem cellConstantForceMacroFlux_def (Ω : Dom) (cell : Cell) (hcell : cell.IsWellFormed)
    (φ : ℕ → CellL2 cell) (lam : ℕ → ℝ) (m : ℕ) (f : L2V Ω) (t : ℝ) :
    cellConstantForceMacroFlux Ω cell hcell φ lam m f t =
      constantForceMacroFlux Ω (cellSteadyPermeability cell hcell φ lam)
        (cellModalCoeff cell hcell φ) lam m f t := rfl
/-- Tensor-difference representation of `cellConstantForceMacroFlux`. -/
theorem cellConstantForceMacroFlux_eq_sub_tensor (Ω : Dom) (cell : Cell)
    (hcell : cell.IsWellFormed) (φ : ℕ → CellL2 cell) (lam : ℕ → ℝ) (m : ℕ) (f : L2V Ω)
    (t : ℝ) : cellConstantForceMacroFlux Ω cell hcell φ lam m f t = domainL2MatrixCLM Ω
      (cellSteadyPermeability cell hcell φ lam -
        cellUnsteadyForcingTensor cell hcell φ lam m t) f := by
  rw [cellConstantForceMacroFlux_def, constantForceMacroFlux_def, cellUnsteadyForcingTensor_def]
/-- Continuity in time of the cell-homogenized constant-force macroscale flux. -/
theorem continuous_cellConstantForceMacroFlux (Ω : Dom) (cell : Cell) (hcell : cell.IsWellFormed)
    (φ : ℕ → CellL2 cell) (lam : ℕ → ℝ) (m : ℕ) (f : L2V Ω) :
    Continuous (cellConstantForceMacroFlux Ω cell hcell φ lam m f) :=
  continuous_constantForceMacroFlux Ω _ _ lam m f
/-- Exact identity expressing `cellConstantForceMacroFlux` through $\widetilde{K}^m$ plus the
integrated truncated memory kernel $\int_0^t K^m(t - s)\,ds$. -/
theorem cellConstantForceMacroFlux_eq_residual_add_integral (Ω : Dom) {cell : Cell}
    (hcell : cell.IsWellFormed) {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ}
    (hlam₀ : 0 < lam 0) (hmono : Monotone lam) (m : ℕ) (f : L2V Ω) (t : ℝ) :
    cellConstantForceMacroFlux Ω cell hcell φ lam m f t = domainL2MatrixCLM Ω
      (cellResidualPermeability cell hcell φ lam m + Matrix.of fun i j ↦
        ∫ s in (0 : ℝ)..t, cellTruncPermeability cell hcell φ lam m (t - s) i j) f := by
  rw [cellConstantForceMacroFlux_eq_sub_tensor,
    cellResidualPermeability_add_intervalIntegral_trunc_eq hcell hφ hlam₀ hmono m t]
/-- Bochner interval-integral form of `cellConstantForceMacroFlux_eq_residual_add_integral`. -/
theorem cellConstantForceMacroFlux_eq_add_intervalIntegral (Ω : Dom) {cell : Cell}
    (hcell : cell.IsWellFormed) {φ : ℕ → CellL2 cell} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ}
    (hlam₀ : 0 < lam 0) (hmono : Monotone lam) (m : ℕ) (f : L2V Ω) (t : ℝ) :
    cellConstantForceMacroFlux Ω cell hcell φ lam m f t =
      domainL2MatrixCLM Ω (cellResidualPermeability cell hcell φ lam m) f +
        ∫ s in (0 : ℝ)..t,
          domainL2MatrixCLM Ω (cellTruncPermeability cell hcell φ lam m (t - s)) f := by
  rw [cellConstantForceMacroFlux_eq_residual_add_integral Ω hcell hφ hlam₀ hmono m f t,
    domainL2MatrixCLM_add, add_apply]
  congr 1
  have hexp_cont : ∀ k, Continuous fun s : ℝ ↦ Real.exp (-lam k * (t - s)) := fun k ↦
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hmat : (Matrix.of fun i j ↦
      ∫ s in (0 : ℝ)..t, cellTruncPermeability cell hcell φ lam m (t - s) i j) =
      ∑ k ∈ Finset.range m, (∫ s in (0 : ℝ)..t, Real.exp (-lam k * (t - s))) •
        modalOuterMatrix (cellModalCoeff cell hcell φ) k := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, modalOuterMatrix_apply,
      smul_eq_mul, cellTruncPermeability_apply]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      ((hexp_cont k).const_mul _).intervalIntegrable 0 t]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul, mul_comm]
  have hint_k : ∀ k ∈ Finset.range m, IntervalIntegrable (fun s : ℝ ↦
      Real.exp (-lam k * (t - s)) •
        domainL2MatrixCLM Ω (modalOuterMatrix (cellModalCoeff cell hcell φ) k) f) volume 0 t :=
    fun k _ ↦ ((hexp_cont k).smul continuous_const).intervalIntegrable 0 t
  rw [hmat, domainL2MatrixCLM_sum, sum_apply,
    show (∑ k ∈ Finset.range m, domainL2MatrixCLM Ω
        ((∫ s in (0 : ℝ)..t, Real.exp (-lam k * (t - s))) •
          modalOuterMatrix (cellModalCoeff cell hcell φ) k) f) =
      ∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..t, Real.exp (-lam k * (t - s)) •
        domainL2MatrixCLM Ω (modalOuterMatrix (cellModalCoeff cell hcell φ) k) f from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [domainL2MatrixCLM_smul, smul_apply, intervalIntegral.integral_smul_const],
    ← intervalIntegral.integral_finsetSum hint_k]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [cellTruncPermeability_def, Matrix.expTruncKernel_def, domainL2MatrixCLM_sum, sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [domainL2MatrixCLM_smul, smul_apply, ← modalOuterMatrix_def]
end ConstantForceFlux

/-! ### 2. Nonlocal and Localized Macroscale Formulations -/

section MacroFormulations
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec

/-- Truncated Volterra memory pairing $\int_0^t (K^m(t - s) \nabla p(s), \nabla z)\,ds$. -/
def macroTruncMemoryTerm (Ω : Dom) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ)
    (p : ℝ → H1 Ω) (t : ℝ) (z : H1 Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, sobolevGradForm Ω (Matrix.expTruncKernel a lam m (t - s)) (p s) z
theorem macroTruncMemoryTerm_def (Ω : Dom) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ)
    (p : ℝ → H1 Ω) (t : ℝ) (z : H1 Ω) : macroTruncMemoryTerm Ω a lam m p t z =
      ∫ s in (0 : ℝ)..t, sobolevGradForm Ω (Matrix.expTruncKernel a lam m (t - s)) (p s) z := rfl
@[simp, grind =] theorem macroTruncMemoryTerm_zero (Ω : Dom) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ)
    (m : ℕ) (p : ℝ → H1 Ω) (z : H1 Ω) : macroTruncMemoryTerm Ω a lam m p 0 z = 0 := by
  simp only [macroTruncMemoryTerm_def, intervalIntegral.integral_same]

/-- Weak nonlocal truncated macroscale pressure problem with natural Neumann boundary condition
on time set $I \subseteq \mathbb{R}$. -/
def IsWeakNonlocalMacroSolution (Ω : Dom) (Ktilde : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ)
    (m : ℕ) (g : ℝ → L2V Ω) (I : Set ℝ) (p : ℝ → H1 Ω) : Prop :=
  ∀ t ∈ I, ∀ z : H1 Ω,
    sobolevGradForm Ω Ktilde (p t) z + macroTruncMemoryTerm Ω a lam m p t z =
      sobolevForcingPairing Ω (g t) z
@[grind =] theorem isWeakNonlocalMacroSolution_iff {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {I : Set ℝ} {p : ℝ → H1 Ω} :
    IsWeakNonlocalMacroSolution Ω Ktilde a lam m g I p ↔
      ∀ t ∈ I, ∀ z : H1 Ω,
        sobolevGradForm Ω Ktilde (p t) z + macroTruncMemoryTerm Ω a lam m p t z =
          sobolevForcingPairing Ω (g t) z := Iff.rfl

/-- Weak localized $m$-mode macroscale system on $I \subseteq \mathbb{R}$ with natural Neumann
boundary condition, exact $H^1(\Omega)$-valued auxiliary ODEs, and zero initial conditions. -/
def IsWeakLocalizedMacroSolution (Ω : Dom) (Ktilde : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ)
    (m : ℕ) (g : ℝ → L2V Ω) (I : Set ℝ) (p : ℝ → H1 Ω) (c : ℕ → ℝ → H1 Ω) : Prop :=
  (∀ t ∈ I, ∀ z : H1 Ω,
    sobolevGradForm Ω Ktilde (p t) z +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (c k t) z =
      sobolevForcingPairing Ω (g t) z) ∧
  (∀ k ∈ Finset.range m, ∀ t ∈ I, HasDerivAt (c k) (p t - lam k • c k t) t) ∧
  (∀ k ∈ Finset.range m, c k 0 = 0)
@[grind =] theorem isWeakLocalizedMacroSolution_iff {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {I : Set ℝ} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} :
    IsWeakLocalizedMacroSolution Ω Ktilde a lam m g I p c ↔
      (∀ t ∈ I, ∀ z : H1 Ω,
        sobolevGradForm Ω Ktilde (p t) z +
          ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (c k t) z =
          sobolevForcingPairing Ω (g t) z) ∧
      (∀ k ∈ Finset.range m, ∀ t ∈ I, HasDerivAt (c k) (p t - lam k • c k t) t) ∧
      (∀ k ∈ Finset.range m, c k 0 = 0) := Iff.rfl

/-- Classical pointwise nonlocal total flux
$\widetilde{K}^m \nabla p(x, t) + \int_0^t K^m(t - s) \nabla p(x, s)\,ds$. -/
def classicalNonlocalMacroFlux (Ktilde : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ)
    (p : ℝ → Euc → ℝ) (t : ℝ) (x : Euc) : Euc :=
  eucMatrixCLM Ktilde (∇ (p t) x) +
    ∫ s in (0 : ℝ)..t, eucMatrixCLM (Matrix.expTruncKernel a lam m (t - s)) (∇ (p s) x)
theorem classicalNonlocalMacroFlux_def (Ktilde : Mat) (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ)
    (p : ℝ → Euc → ℝ) (t : ℝ) (x : Euc) : classicalNonlocalMacroFlux Ktilde a lam m p t x =
      eucMatrixCLM Ktilde (∇ (p t) x) +
        ∫ s in (0 : ℝ)..t, eucMatrixCLM (Matrix.expTruncKernel a lam m (t - s)) (∇ (p s) x) := rfl
@[simp, grind =] theorem classicalNonlocalMacroFlux_zero (Ktilde : Mat) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) (p : ℝ → Euc → ℝ) (x : Euc) :
    classicalNonlocalMacroFlux Ktilde a lam m p 0 x = eucMatrixCLM Ktilde (∇ (p 0) x) := by
  simp only [classicalNonlocalMacroFlux_def, intervalIntegral.integral_same, add_zero]

/-- Classical pointwise nonlocal macroscale PDE and Neumann flux boundary condition on $\Omega$
with outward normal field $\nu$. -/
def IsClassicalNonlocalMacroFlux (Omega : Set Euc) (Ktilde : Mat) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) (g : ℝ → Euc → Euc) (ν : Euc → Euc) (p : ℝ → Euc → ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ Omega,
    (∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ (p s) x) ∧
    IntervalIntegrable
      (fun s ↦ eucMatrixCLM (Matrix.expTruncKernel a lam m (t - s)) (∇ (p s) x)) volume 0 t ∧
    DifferentiableAt ℝ (classicalNonlocalMacroFlux Ktilde a lam m p t) x ∧
    DifferentiableAt ℝ (g t) x ∧
    -pointwiseDiv (classicalNonlocalMacroFlux Ktilde a lam m p t) x = -pointwiseDiv (g t) x) ∧
  (∀ t > 0, ∀ x ∈ frontier Omega,
    (∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ (p s) x) ∧
    IntervalIntegrable
      (fun s ↦ eucMatrixCLM (Matrix.expTruncKernel a lam m (t - s)) (∇ (p s) x)) volume 0 t ∧
    ⟪classicalNonlocalMacroFlux Ktilde a lam m p t x, ν x⟫_ℝ = ⟪g t x, ν x⟫_ℝ)
@[grind =] theorem isClassicalNonlocalMacroFlux_iff {Omega : Set Euc} {Ktilde : Mat}
    {a : ℕ → Fin d → ℝ} {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → Euc → Euc} {ν : Euc → Euc}
    {p : ℝ → Euc → ℝ} : IsClassicalNonlocalMacroFlux Omega Ktilde a lam m g ν p ↔
      (∀ t > 0, ∀ x ∈ Omega,
        (∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ (p s) x) ∧
        IntervalIntegrable
          (fun s ↦ eucMatrixCLM (Matrix.expTruncKernel a lam m (t - s)) (∇ (p s) x)) volume 0 t ∧
        DifferentiableAt ℝ (classicalNonlocalMacroFlux Ktilde a lam m p t) x ∧
        DifferentiableAt ℝ (g t) x ∧
        -pointwiseDiv (classicalNonlocalMacroFlux Ktilde a lam m p t) x = -pointwiseDiv (g t) x) ∧
      (∀ t > 0, ∀ x ∈ frontier Omega,
        (∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ (p s) x) ∧
        IntervalIntegrable
          (fun s ↦ eucMatrixCLM (Matrix.expTruncKernel a lam m (t - s)) (∇ (p s) x)) volume 0 t ∧
        ⟪classicalNonlocalMacroFlux Ktilde a lam m p t x, ν x⟫_ℝ = ⟪g t x, ν x⟫_ℝ) := Iff.rfl

/-- Classical pointwise localized total flux
$\widetilde{K}^m \nabla p(x, t) + \sum_{k=0}^{m-1} D^k \nabla c_k(x, t)$. -/
def classicalLocalizedMacroFlux (Ktilde : Mat) (a : ℕ → Fin d → ℝ) (m : ℕ) (p : ℝ → Euc → ℝ)
    (c : ℕ → ℝ → Euc → ℝ) (t : ℝ) (x : Euc) : Euc :=
  eucMatrixCLM Ktilde (∇ (p t) x) +
    ∑ k ∈ Finset.range m, eucMatrixCLM (modalOuterMatrix a k) (∇ (c k t) x)
theorem classicalLocalizedMacroFlux_def (Ktilde : Mat) (a : ℕ → Fin d → ℝ) (m : ℕ)
    (p : ℝ → Euc → ℝ) (c : ℕ → ℝ → Euc → ℝ) (t : ℝ) (x : Euc) :
    classicalLocalizedMacroFlux Ktilde a m p c t x =
      eucMatrixCLM Ktilde (∇ (p t) x) +
        ∑ k ∈ Finset.range m, eucMatrixCLM (modalOuterMatrix a k) (∇ (c k t) x) := rfl

/-- Classical pointwise localized macroscale PDE, Neumann flux boundary condition, auxiliary ODEs,
and zero initial conditions on $\Omega$ with outward normal field $\nu$. -/
def IsClassicalLocalizedMacroFlux (Omega : Set Euc) (Ktilde : Mat) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) (g : ℝ → Euc → Euc) (ν : Euc → Euc) (p : ℝ → Euc → ℝ)
    (c : ℕ → ℝ → Euc → ℝ) : Prop :=
  (∀ t > 0, ∀ x ∈ Omega,
    DifferentiableAt ℝ (p t) x ∧
    (∀ k ∈ Finset.range m, DifferentiableAt ℝ (c k t) x) ∧
    DifferentiableAt ℝ (classicalLocalizedMacroFlux Ktilde a m p c t) x ∧
    DifferentiableAt ℝ (g t) x ∧
    -pointwiseDiv (classicalLocalizedMacroFlux Ktilde a m p c t) x = -pointwiseDiv (g t) x) ∧
  (∀ t > 0, ∀ x ∈ frontier Omega,
    DifferentiableAt ℝ (p t) x ∧
    (∀ k ∈ Finset.range m, DifferentiableAt ℝ (c k t) x) ∧
    ⟪classicalLocalizedMacroFlux Ktilde a m p c t x, ν x⟫_ℝ = ⟪g t x, ν x⟫_ℝ) ∧
  (∀ k ∈ Finset.range m, ∀ t > 0, ∀ x ∈ Omega,
    HasDerivAt (fun s ↦ c k s x) (p t x - lam k * c k t x) t) ∧
  (∀ k ∈ Finset.range m, ∀ x ∈ Omega, c k 0 x = 0)
@[grind =] theorem isClassicalLocalizedMacroFlux_iff {Omega : Set Euc} {Ktilde : Mat}
    {a : ℕ → Fin d → ℝ} {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → Euc → Euc} {ν : Euc → Euc}
    {p : ℝ → Euc → ℝ} {c : ℕ → ℝ → Euc → ℝ} :
    IsClassicalLocalizedMacroFlux Omega Ktilde a lam m g ν p c ↔
      (∀ t > 0, ∀ x ∈ Omega,
        DifferentiableAt ℝ (p t) x ∧
        (∀ k ∈ Finset.range m, DifferentiableAt ℝ (c k t) x) ∧
        DifferentiableAt ℝ (classicalLocalizedMacroFlux Ktilde a m p c t) x ∧
        DifferentiableAt ℝ (g t) x ∧
        -pointwiseDiv (classicalLocalizedMacroFlux Ktilde a m p c t) x = -pointwiseDiv (g t) x) ∧
      (∀ t > 0, ∀ x ∈ frontier Omega,
        DifferentiableAt ℝ (p t) x ∧
        (∀ k ∈ Finset.range m, DifferentiableAt ℝ (c k t) x) ∧
        ⟪classicalLocalizedMacroFlux Ktilde a m p c t x, ν x⟫_ℝ = ⟪g t x, ν x⟫_ℝ) ∧
      (∀ k ∈ Finset.range m, ∀ t > 0, ∀ x ∈ Omega,
        HasDerivAt (fun s ↦ c k s x) (p t x - lam k * c k t x) t) ∧
      (∀ k ∈ Finset.range m, ∀ x ∈ Omega, c k 0 x = 0) := Iff.rfl

/-- Pointwise flux coincidence between localized and nonlocal macroscale fluxes when each
auxiliary gradient equals the exponential memory functional of $\nabla p(\cdot, x)$. -/
theorem classicalLocalizedMacroFlux_eq_nonlocal_of_gradient_eq (Ktilde : Mat) (a : ℕ → Fin d → ℝ)
    (lam : ℕ → ℝ) (m : ℕ) {p : ℝ → Euc → ℝ} {c : ℕ → ℝ → Euc → ℝ} {t : ℝ} {x : Euc}
    (hp : ContinuousOn (fun s ↦ ∇ (p s) x) (Set.uIcc 0 t))
    (hc : ∀ k ∈ Finset.range m,
      ∇ (c k t) x = NumericalAnalysis.expMemoryAux (lam k) (fun s ↦ ∇ (p s) x) t) :
    classicalLocalizedMacroFlux Ktilde a m p c t x =
      classicalNonlocalMacroFlux Ktilde a lam m p t x := by
  rw [classicalLocalizedMacroFlux_def, classicalNonlocalMacroFlux_def]; congr 1
  have hsum := NumericalAnalysis.sum_map_expMemoryAux_eq_intervalIntegral_of_continuousOn m lam
    (fun k ↦ eucMatrixCLM (modalOuterMatrix a k)) hp
  rw [Finset.sum_congr rfl fun k hk ↦ congr_arg (eucMatrixCLM (modalOuterMatrix a k)) (hc k hk),
    hsum]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Matrix.expTruncKernel_def, eucMatrixCLM_def, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, smul_apply, ← eucMatrixCLM_def, ← modalOuterMatrix_def]
end MacroFormulations

/-! ### 3. Auxiliary Memory Variables and Nonlocal–Local Equivalence -/

section LocalizationEquivalence
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec

/-- Localized $H^1(\Omega)$-valued auxiliary memory variable
$c_k(t) = \int_0^t e^{-\lambda_k (t - s)} p(s)\,ds$. -/
def macroMemoryAux {Ω : Dom} (lam : ℕ → ℝ) (p : ℝ → H1 Ω) (k : ℕ) (t : ℝ) : H1 Ω :=
  NumericalAnalysis.expMemoryAux (lam k) p t
theorem macroMemoryAux_def {Ω : Dom} (lam : ℕ → ℝ) (p : ℝ → H1 Ω) (k : ℕ) (t : ℝ) :
    macroMemoryAux lam p k t = NumericalAnalysis.expMemoryAux (lam k) p t := rfl
@[simp, grind =] theorem macroMemoryAux_zero {Ω : Dom} (lam : ℕ → ℝ) (p : ℝ → H1 Ω) (k : ℕ) :
    macroMemoryAux lam p k 0 = 0 := by
  rw [macroMemoryAux_def, NumericalAnalysis.expMemoryAux_zero]
/-- Exact $H^1(\Omega)$-valued time derivative $c_k'(t) = p(t) - \lambda_k c_k(t)$ for
globally continuous $p$. -/
theorem hasDerivAt_macroMemoryAux {Ω : Dom} (lam : ℕ → ℝ) {p : ℝ → H1 Ω} (hp : Continuous p)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (macroMemoryAux lam p k) (p t - lam k • macroMemoryAux lam p k t) t :=
  NumericalAnalysis.hasDerivAt_expMemoryAux_of_continuous (lam k) hp t
/-- Residual form $c_k'(t) + \lambda_k c_k(t) - p(t) = 0$ of the localized auxiliary ODE. -/
theorem deriv_macroMemoryAux_add_smul_sub {Ω : Dom} (lam : ℕ → ℝ) {p : ℝ → H1 Ω}
    (hp : Continuous p) (k : ℕ) (t : ℝ) :
    deriv (macroMemoryAux lam p k) t + lam k • macroMemoryAux lam p k t - p t = 0 :=
  NumericalAnalysis.deriv_expMemoryAux_add_smul_sub (lam k) hp t
/-- Commutation of the Sobolev weak gradient with `macroMemoryAux`. -/
theorem gradient_macroMemoryAux {Ω : Dom} (lam : ℕ → ℝ) {p : ℝ → H1 Ω} {k : ℕ} {t : ℝ}
    (hp : ContinuousOn p (Set.uIcc 0 t)) :
    TauCeti.W1p.gradient (macroMemoryAux lam p k t) =
      NumericalAnalysis.expMemoryAux (lam k) (TauCeti.W1p.gradient ∘ p) t := by
  rw [macroMemoryAux_def, ← TauCeti.W1p.gradientL_apply,
    NumericalAnalysis.map_expMemoryAux TauCeti.W1p.gradientL (lam k) hp]
  exact NumericalAnalysis.expMemoryAux_congr (lam k) fun s _ ↦ TauCeti.W1p.gradientL_apply (p s)

/-- Exact collapse of the localized modal bilinear sum into `macroTruncMemoryTerm`. -/
theorem sum_sobolevGradForm_macroMemoryAux_eq {Ω : Dom} (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ)
    (m : ℕ) {p : ℝ → H1 Ω} {t : ℝ} (hp : ContinuousOn p (Set.uIcc 0 t)) (z : H1 Ω) :
    ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (macroMemoryAux lam p k t) z =
      macroTruncMemoryTerm Ω a lam m p t z := by
  let D : ℕ → H1 Ω →L[ℝ] ℝ := fun k ↦
    (innerSL ℝ (TauCeti.W1p.gradient z)).comp
      ((domainL2MatrixCLM Ω (modalOuterMatrix a k)).comp TauCeti.W1p.gradientL)
  have hD : ∀ k (u : H1 Ω), D k u = sobolevGradForm Ω (modalOuterMatrix a k) u z := fun k u ↦ by
    rw [sobolevGradForm_eq_inner, real_inner_comm]
    simp only [D, ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p.gradientL_apply]
  have hsum := NumericalAnalysis.sum_map_expMemoryAux_eq_intervalIntegral_of_continuousOn m lam D hp
  rw [macroTruncMemoryTerm_def]
  calc ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (macroMemoryAux lam p k t) z
      = ∑ k ∈ Finset.range m, D k (NumericalAnalysis.expMemoryAux (lam k) p t) :=
        Finset.sum_congr rfl fun k _ ↦ (hD k _).symm
    _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range m, Real.exp (-lam k * (t - s)) • D k (p s) := hsum
    _ = ∫ s in (0 : ℝ)..t, sobolevGradForm Ω (Matrix.expTruncKernel a lam m (t - s)) (p s) z := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [Matrix.expTruncKernel_def, sobolevGradForm_sum_matrix]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [sobolevGradForm_smul, ← modalOuterMatrix_def, hD k (p s), smul_eq_mul]

/-- Forward localization: every continuous weak nonlocal solution induces a weak localized
solution via `macroMemoryAux`. -/
theorem isWeakLocalizedMacroSolution_of_nonlocal {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {I : Set ℝ} {p : ℝ → H1 Ω} (hp : Continuous p)
    (hsol : IsWeakNonlocalMacroSolution Ω Ktilde a lam m g I p) :
    IsWeakLocalizedMacroSolution Ω Ktilde a lam m g I p (macroMemoryAux lam p) :=
  ⟨fun t ht z ↦ by
    rw [sum_sobolevGradForm_macroMemoryAux_eq a lam m hp.continuousOn z]; exact hsol t ht z,
    fun k _ t _ ↦ hasDerivAt_macroMemoryAux lam hp k t, fun k _ ↦ macroMemoryAux_zero lam p k⟩

/-- Duhamel uniqueness of auxiliary variables: on $[0, T]$, every weak localized solution
satisfies $c_k(t) = \mathrm{macroMemoryAux}\;\lambda\;p\;k\;t$. -/
theorem localized_aux_eq_macroMemoryAux {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {T : ℝ}
    (hp : ContinuousOn p (Set.Icc 0 T))
    (hsol : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p c) :
    ∀ k ∈ Finset.range m, ∀ t ∈ Set.Icc 0 T, c k t = macroMemoryAux lam p k t := by
  intro k hk t ht
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  rw [macroMemoryAux_def]
  exact NumericalAnalysis.eq_expMemoryAux_of_hasDerivAt (hp.mono hsub) (hsol.2.2 k hk)
    fun s hs ↦ hsol.2.1 k hk s (hsub hs)

/-- Backward localization: on $[0, T]$, the pressure component $p$ of any weak localized solution
with $p$ continuous on $[0, T]$ solves the weak nonlocal macroscale problem. -/
theorem isWeakNonlocalMacroSolution_of_localized {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {T : ℝ}
    (hp : ContinuousOn p (Set.Icc 0 T))
    (hsol : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p c) :
    IsWeakNonlocalMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p := by
  have haux := localized_aux_eq_macroMemoryAux hp hsol
  intro t ht z
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  rw [← sum_sobolevGradForm_macroMemoryAux_eq a lam m (hp.mono hsub) z,
    Finset.sum_congr rfl fun k hk ↦ by rw [← haux k hk t ht]]
  exact hsol.1 t ht z

/-- Exact nonlocal–local equivalence on $[0, T]$ for globally continuous $p$. -/
theorem weakNonlocalMacro_iff_localized {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {T : ℝ} (hp : Continuous p) :
    IsWeakNonlocalMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p ↔
      ∃ c : ℕ → ℝ → H1 Ω,
        IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p c :=
  ⟨fun h ↦ ⟨macroMemoryAux lam p, isWeakLocalizedMacroSolution_of_nonlocal hp h⟩,
    fun ⟨_, h⟩ ↦ isWeakNonlocalMacroSolution_of_localized hp.continuousOn h⟩
end LocalizationEquivalence

/-! ### 4. A Priori Energy Estimate and Uniqueness up to Constant Gradient -/

section EnergyEstimateAndUniqueness
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Dom" => Opens (EuclideanSpace ℝ (Fin d))
local notation "H1" => SobolevH1
local notation "L2V" => DomainL2Vec
local notation "Cell" => PeriodicPorousCell d

/-- Auxiliary elimination $c_k = \lambda_k^{-1}(p - c_k')$ and bilinear form identity
$(D^k \nabla c_k, \nabla z) = (\widetilde{D}^k \nabla (p - c_k'), \nabla z)$. -/
theorem localizedMacro_aux_elim {Ω : Dom} (a : ℕ → Fin d → ℝ) {lam : ℕ → ℝ} {k : ℕ}
    (hlam : lam k ≠ 0) {pt ck cDeriv : H1 Ω} (hode : cDeriv = pt - lam k • ck) :
    ck = (1 / lam k) • (pt - cDeriv) ∧
      ∀ z : H1 Ω, sobolevGradForm Ω (modalOuterMatrix a k) ck z =
        sobolevGradForm Ω (scaledModalOuterMatrix a lam k) (pt - cDeriv) z := by
  have hsub : pt - cDeriv = lam k • ck := by rw [hode, sub_sub_cancel]
  refine ⟨by rw [hsub, smul_smul, one_div_mul_cancel hlam, one_smul], fun z ↦ ?_⟩
  rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a hlam, sobolevGradForm_smul,
    hsub, sobolevGradForm_smul_left]

/-- Pointwise differential energy dissipation inequality for the localized macroscale system:
$(\widetilde{K}^m \nabla p(t), \nabla p(t)) + \frac{1}{2}\frac{d}{dt}\sum_{k=0}^{m-1}
(D^k \nabla c_k(t), \nabla c_k(t)) \le (\bm g(t), \nabla p(t))$. -/
theorem localizedMacro_pointwise_energy_le {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {t : ℝ}
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k)
    (hprimal : sobolevGradForm Ω Ktilde (p t) (p t) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (c k t) (p t) =
      sobolevForcingPairing Ω (g t) (p t))
    (hode : ∀ k ∈ Finset.range m, HasDerivAt (c k) (p t - lam k • c k t) t) :
    sobolevGradForm Ω Ktilde (p t) (p t) +
      (1 / 2 : ℝ) * deriv (fun s ↦ ∑ k ∈ Finset.range m,
        sobolevGradForm Ω (modalOuterMatrix a k) (c k s) (c k s)) t ≤
      sobolevForcingPairing Ω (g t) (p t) := by
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (c k s) (c k s))
      (∑ k ∈ Finset.range m,
        2 * sobolevGradForm Ω (modalOuterMatrix a k) (c k t) (p t - lam k • c k t)) t :=
    HasDerivAt.fun_sum fun k hk ↦
      hasDerivAt_sobolevGradForm_self Ω (isSymm_modalOuterMatrix a k) (hode k hk)
  have hdiss := NumericalAnalysis.memory_pointwise_dissipation_le
    (sobolevGradBilin Ω Ktilde) (fun k ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
    (fun k ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k)) m
    (fun k hk x ↦ sobolevGradForm_self_nonneg Ω (posSemidef_scaledModalOuterMatrix a (hlam k hk).le)
      x)
    hprimal (fun k hk z ↦ (localizedMacro_aux_elim a (hlam k hk).ne' rfl).2 z)
  simp only [sobolevGradBilin_apply] at hdiss
  rw [hsum_deriv.deriv, ← Finset.mul_sum]; linarith

/-- Continuous-time a priori energy estimate on $[0, T]$ for the localized $m$-mode macroscale
system with positive-definite residual permeability $\widetilde{K}^m > 0$. -/
theorem macroLocalization_apriori_estimate {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {T : ℝ}
    (hKtilde : Ktilde.PosDef) (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hT : 0 ≤ T)
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hsol : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p c) :
    (∫ t in (0 : ℝ)..T, sobolevGradForm Ω Ktilde (p t) (p t)) +
      ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (c k T) (c k T) ≤
      ∫ t in (0 : ℝ)..T, domainL2QuadForm Ω Ktilde⁻¹ (g t) := by
  have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hc_cont : ∀ k ∈ Finset.range m, ContinuousOn (c k) (Set.Icc 0 T) := fun k hk t ht ↦
    (hsol.2.1 k hk t ht).continuousAt.continuousWithinAt
  exact NumericalAnalysis.intervalIntegral_memory_energy_le_of_ode
    (sobolevGradBilin Ω Ktilde) (fun k ↦ sobolevGradBilin Ω (modalOuterMatrix a k))
    (fun k ↦ sobolevGradBilin Ω (scaledModalOuterMatrix a lam k)) lam m hT
    (fun k hk ↦ by
      rw [modalOuterMatrix_eq_smul_scaledModalOuterMatrix a (hlam k hk).ne', sobolevGradBilin_smul])
    (fun k hk x ↦ sobolevGradForm_self_nonneg Ω (posSemidef_scaledModalOuterMatrix a (hlam k hk).le)
      x)
    (fun t ht ↦ hsol.1 t ht (p t))
    (fun k _ t _ z ↦ by
      simp only [sobolevGradBilin_apply, sobolevGradForm_sub_left, sobolevGradForm_smul_left]; ring)
    (fun t _ ↦ sobolevForcingPairing_le_half_add_inv hKtilde (g t) (p t))
    (fun k hk ↦ by rw [sobolevGradBilin_apply, hsol.2.2 k hk, sobolevGradForm_zero_right])
    (fun k hk t ht ↦
      hasDerivAt_sobolevGradForm_self Ω (isSymm_modalOuterMatrix a k) (hsol.2.1 k hk t ht))
    (huIcc.symm ▸ continuousOn_sobolevGradForm Ω Ktilde hp_cont hp_cont).intervalIntegrable
    (fun k hk ↦ (huIcc.symm ▸ continuousOn_sobolevGradForm Ω (modalOuterMatrix a k) (hc_cont k hk)
      (hp_cont.sub ((hc_cont k hk).const_smul (lam k)))).intervalIntegrable)
    (huIcc.symm ▸
      (continuous_domainL2QuadForm Ω Ktilde⁻¹).comp_continuousOn hg_cont).intervalIntegrable

/-- Cell-homogenization instantiation of `macroLocalization_apriori_estimate` directly on
`cellResidualPermeability` and `cellModalCoeff`. -/
theorem macroLocalization_apriori_estimate_of_cell {Ω : Dom} {cell : Cell}
    (hcell : cell.IsWellFormed) {φ : ℕ → CellL2 cell} {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) {m : ℕ}
    (hKtilde : (cellResidualPermeability cell hcell φ lam m).PosDef)
    {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {T : ℝ} (hT : 0 ≤ T)
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hsol : IsWeakLocalizedMacroSolution Ω (cellResidualPermeability cell hcell φ lam m)
      (cellModalCoeff cell hcell φ) lam m g (Set.Icc 0 T) p c) :
    (∫ t in (0 : ℝ)..T,
        sobolevGradForm Ω (cellResidualPermeability cell hcell φ lam m) (p t) (p t)) +
      ∑ k ∈ Finset.range m,
        sobolevGradForm Ω (modalOuterMatrix (cellModalCoeff cell hcell φ) k) (c k T) (c k T) ≤
      ∫ t in (0 : ℝ)..T,
        domainL2QuadForm Ω (cellResidualPermeability cell hcell φ lam m)⁻¹ (g t) :=
  macroLocalization_apriori_estimate hKtilde
    (fun k _ ↦ hlam₀.trans_le (hmono (Nat.zero_le k))) hT hp_cont hg_cont hsol

/-- Homogeneous-forcing vanishing of the residual energy form on $[0, T]$. -/
theorem sobolevGradForm_self_eq_zero_of_zero_forcing {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {T : ℝ}
    (hKtilde : Ktilde.PosDef) (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hT : 0 ≤ T)
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hg_zero : ∀ t ∈ Set.Icc 0 T, g t = 0)
    (hsol : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p c) :
    ∀ t ∈ Set.Icc 0 T, sobolevGradForm Ω Ktilde (p t) (p t) = 0 := by
  rcases hT.eq_or_lt with rfl | hTpos
  · intro t ht; obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have h0 := hsol.1 0 ht (p 0)
    have hsum0 : ∑ k ∈ Finset.range m, sobolevGradForm Ω (modalOuterMatrix a k) (c k 0) (p 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hsol.2.2 k hk, sobolevGradForm_zero_left]
    rw [hsum0, add_zero, hg_zero 0 ht, sobolevForcingPairing_eq_inner, inner_zero_left] at h0
    exact h0
  · have hg_cont : ContinuousOn g (Set.Icc 0 T) := continuousOn_const.congr fun t ht ↦ hg_zero t ht
    have hest := macroLocalization_apriori_estimate hKtilde hlam hTpos.le hp_cont hg_cont hsol
    have hG0 : ∫ t in (0 : ℝ)..T, domainL2QuadForm Ω Ktilde⁻¹ (g t) = 0 :=
      (intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hTpos.le] at ht
        rw [hg_zero t ht, domainL2QuadForm_eq_inner, inner_zero_right]).trans
        intervalIntegral.integral_zero
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m,
        sobolevGradForm Ω (modalOuterMatrix a k) (c k T) (c k T) :=
      Finset.sum_nonneg fun k _ ↦ sobolevGradForm_self_nonneg Ω (posSemidef_modalOuterMatrix a k) _
    have hint_le : (∫ t in (0 : ℝ)..T, sobolevGradForm Ω Ktilde (p t) (p t)) ≤ 0 := by linarith
    intro t ht; by_contra hne
    have hnn : ∀ s, 0 ≤ sobolevGradForm Ω Ktilde (p s) (p s) := fun s ↦
      sobolevGradForm_self_nonneg Ω hKtilde.posSemidef (p s)
    exact absurd (intervalIntegral.integral_pos hTpos
      (continuousOn_sobolevGradForm Ω Ktilde hp_cont hp_cont) (fun s _ ↦ hnn s)
      ⟨t, ht, lt_of_le_of_ne (hnn t) (Ne.symm hne)⟩) (not_lt.mpr hint_le)

private lemma gradient_eq_zero_of_sobolevGradForm_self_eq_zero {Ω : Dom} {Ktilde : Mat}
    (hKtilde : Ktilde.PosDef) {u : H1 Ω} (hu : sobolevGradForm Ω Ktilde u u = 0) :
    TauCeti.W1p.gradient u = 0 := by
  let v : L2V Ω := TauCeti.W1p.gradient u
  have hint : Integrable (fun x ↦ ⟪WithLp.toLp 2 (Ktilde *ᵥ (v x).ofLp), v x⟫_ℝ)
      (volume.restrict (Ω : Set Euc)) :=
    (L2.integrable_inner (𝕜 := ℝ) (domainL2MatrixCLM Ω Ktilde v) v).congr
      (by filter_upwards [coeFn_domainL2MatrixCLM Ω Ktilde v] with x hx; rw [hx])
  have hnn : 0 ≤ᵐ[volume.restrict (Ω : Set Euc)]
      fun x ↦ ⟪WithLp.toLp 2 (Ktilde *ᵥ (v x).ofLp), v x⟫_ℝ :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa only [Pi.zero_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        hKtilde.posSemidef.dotProduct_mulVec_nonneg (v x).ofLp
  rw [sobolevGradForm_apply] at hu
  apply Lp.ext
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hu,
    Lp.coeFn_zero Euc 2 (volume.restrict (Ω : Set Euc))] with x hx hzero
  rw [hzero]; by_contra hvne
  have hpos : 0 < ⟪WithLp.toLp 2 (Ktilde *ᵥ (v x).ofLp), v x⟫_ℝ := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      hKtilde.dotProduct_mulVec_pos fun h ↦ hvne (WithLp.ofLp_injective 2 h)
  exact hpos.ne' hx

/-- Homogeneous-forcing vanishing of the weak pressure gradient on $[0, T]$. -/
theorem gradient_eq_zero_of_zero_forcing {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p : ℝ → H1 Ω} {c : ℕ → ℝ → H1 Ω} {T : ℝ}
    (hKtilde : Ktilde.PosDef) (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hT : 0 ≤ T)
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hg_zero : ∀ t ∈ Set.Icc 0 T, g t = 0)
    (hsol : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p c) :
    ∀ t ∈ Set.Icc 0 T, TauCeti.W1p.gradient (p t) = 0 := fun t ht ↦
  gradient_eq_zero_of_sobolevGradForm_self_eq_zero hKtilde
    (sobolevGradForm_self_eq_zero_of_zero_forcing hKtilde hlam hT hp_cont hg_zero hsol t ht)

/-- Uniqueness up to spatially constant shifts: two continuous weak localized solutions for the
same forcing $\bm g$ have identical weak gradients $\nabla p_1(t) = \nabla p_2(t)$ on $[0, T]$. -/
theorem gradient_eq_of_isWeakLocalizedMacroSolution {Ω : Dom} {Ktilde : Mat} {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m : ℕ} {g : ℝ → L2V Ω} {p₁ p₂ : ℝ → H1 Ω} {c₁ c₂ : ℕ → ℝ → H1 Ω} {T : ℝ}
    (hKtilde : Ktilde.PosDef) (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hT : 0 ≤ T)
    (hp₁ : ContinuousOn p₁ (Set.Icc 0 T)) (hp₂ : ContinuousOn p₂ (Set.Icc 0 T))
    (hsol₁ : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p₁ c₁)
    (hsol₂ : IsWeakLocalizedMacroSolution Ω Ktilde a lam m g (Set.Icc 0 T) p₂ c₂) :
    ∀ t ∈ Set.Icc 0 T, TauCeti.W1p.gradient (p₁ t) = TauCeti.W1p.gradient (p₂ t) := by
  have hdiff : IsWeakLocalizedMacroSolution Ω Ktilde a lam m 0 (Set.Icc 0 T)
      (fun t ↦ p₁ t - p₂ t) (fun k t ↦ c₁ k t - c₂ k t) :=
    ⟨fun t ht z ↦ by
      have h1 := hsol₁.1 t ht z; have h2 := hsol₂.1 t ht z
      simp only [sobolevGradForm_sub_left, Finset.sum_sub_distrib, Pi.zero_apply,
        sobolevForcingPairing_eq_inner, inner_zero_left]; linarith,
     fun k hk t ht ↦ by
       convert (hsol₁.2.1 k hk t ht).sub (hsol₂.2.1 k hk t ht) using 1; rw [smul_sub]; module,
     fun k hk ↦ by simp [hsol₁.2.2 k hk, hsol₂.2.2 k hk]⟩
  intro t ht
  have hz := gradient_eq_zero_of_zero_forcing hKtilde hlam hT (hp₁.sub hp₂) (fun _ _ ↦ rfl) hdiff
    t ht
  rw [Pi.sub_apply, TauCeti.W1p.gradient_sub] at hz
  exact sub_eq_zero.mp hz
end EnergyEstimateAndUniqueness

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma isBounded_unitPeriodCell_two :
    Bornology.IsBounded (unitPeriodCell 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2, ‖y i‖ ^ 2 ≤ 4 := by
    rw [Fin.sum_univ_two]
    have h0 : ‖y 0‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos (hy 0).1]; exact (hy 0).2.le
    have h1 : ‖y 1‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos (hy 1).1]; exact (hy 1).2.le
    nlinarith [norm_nonneg (y 0), norm_nonneg (y 1)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

private lemma sobolevGradForm_witness_unit {u₀ : SobolevH1 (unitPeriodCell 2)}
    (hgrad : TauCeti.W1p.gradient u₀ =ᵐ[volume.restrict (unitPeriodCell 2 : Set _)]
      fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hKe : K *ᵥ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp =
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) :
    sobolevGradForm (unitPeriodCell 2) K u₀ u₀ = 1 := by
  rw [sobolevGradForm_apply]
  have hcongr : (fun x ↦ ⟪WithLp.toLp 2 (K *ᵥ (TauCeti.W1p.gradient u₀ x).ofLp),
      TauCeti.W1p.gradient u₀ x⟫_ℝ) =ᵐ[volume.restrict (unitPeriodCell 2 : Set _)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hgrad] with x hx
    rw [hx, hKe, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one, one_pow]
  rw [integral_congr_ae hcongr, setIntegral_const, Measure.real, volume_unitPeriodCell 2]; simp

/-- Concrete nontrivial time-dependent solution on $H^1((0, 1)^2)$ jointly inhabiting every
hypothesis of `weakNonlocalMacro_iff_localized` and `macroLocalization_apriori_estimate`. -/
theorem exists_nontrivial_macroLocalization_solution :
    ∃ (Ktilde : Matrix (Fin 2) (Fin 2) ℝ) (a : ℕ → Fin 2 → ℝ) (lam : ℕ → ℝ)
      (g : ℝ → DomainL2Vec (unitPeriodCell 2)) (p : ℝ → SobolevH1 (unitPeriodCell 2))
      (c : ℕ → ℝ → SobolevH1 (unitPeriodCell 2)),
      Ktilde.PosDef ∧ (∀ k ∈ Finset.range 1, 0 < lam k) ∧ Continuous p ∧ Continuous g ∧
      IsWeakLocalizedMacroSolution (unitPeriodCell 2) Ktilde a lam 1 g (Set.Icc 0 1) p c ∧
      IsWeakNonlocalMacroSolution (unitPeriodCell 2) Ktilde a lam 1 g (Set.Icc 0 1) p ∧
      p 1 ≠ 0 ∧ c 0 1 ≠ 0 ∧ g 1 ≠ 0 ∧
      0 < ∫ t in (0 : ℝ)..1, sobolevGradForm (unitPeriodCell 2) Ktilde (p t) (p t) := by
  let Ω := unitPeriodCell 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  obtain ⟨u₀, _, hgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 2) isBounded_unitPeriodCell_two (innerSL ℝ e₀)
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (innerSL ℝ e₀) = e₀ :=
    ext_inner_right ℝ fun w ↦ by
      rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  rw [hdual] at hgrad
  let Ktilde : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let p : ℝ → SobolevH1 Ω := fun t ↦ t • u₀
  let c : ℕ → ℝ → SobolevH1 Ω := macroMemoryAux lam p
  let g : ℝ → DomainL2Vec Ω := fun t ↦
    domainL2MatrixCLM Ω Ktilde (TauCeti.W1p.gradient (p t)) +
      ∑ k ∈ Finset.range 1,
        domainL2MatrixCLM Ω (modalOuterMatrix a k) (TauCeti.W1p.gradient (c k t))
  have hp_cont : Continuous p := continuous_id.smul continuous_const
  have hc_deriv : ∀ k t, HasDerivAt (c k) (p t - lam k • c k t) t := fun k t ↦
    hasDerivAt_macroMemoryAux lam hp_cont k t
  have hg_eq : g = fun t ↦
      domainL2MatrixCLM Ω Ktilde (TauCeti.W1p.gradientL (p t)) +
        ∑ k ∈ Finset.range 1,
          domainL2MatrixCLM Ω (modalOuterMatrix a k) (TauCeti.W1p.gradientL (c k t)) :=
    funext fun t ↦ by simp only [g, TauCeti.W1p.gradientL_apply]
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact ((domainL2MatrixCLM Ω Ktilde).continuous.comp
      (TauCeti.W1p.gradientL.continuous.comp hp_cont)).add
      (continuous_finsetSum _ fun k _ ↦ (domainL2MatrixCLM Ω (modalOuterMatrix a k)).continuous.comp
        (TauCeti.W1p.gradientL.continuous.comp
          (continuous_iff_continuousAt.mpr fun t ↦ (hc_deriv k t).continuousAt)))
  have hloc : IsWeakLocalizedMacroSolution Ω Ktilde a lam 1 g (Set.Icc 0 1) p c :=
    ⟨fun t _ z ↦ by
      simp only [sobolevGradForm_eq_inner, sobolevForcingPairing_eq_inner, g, inner_add_left,
        sum_inner],
     fun k _ t _ ↦ hc_deriv k t, fun k _ ↦ macroMemoryAux_zero lam p k⟩
  have hK1 : sobolevGradForm Ω Ktilde u₀ u₀ = 1 :=
    sobolevGradForm_witness_unit hgrad (Matrix.one_mulVec e₀.ofLp)
  have hD0 : sobolevGradForm Ω (modalOuterMatrix a 0) u₀ u₀ = 1 :=
    sobolevGradForm_witness_unit hgrad <| by
      ext i; rw [modalOuterMatrix_def, Matrix.mulVec_rankOneOuter]
      fin_cases i <;> simp [a, dotProduct]
  have hcu_pos : 0 < sobolevGradForm Ω (modalOuterMatrix a 0) (c 0 1) u₀ := by
    have hsum := sum_sobolevGradForm_macroMemoryAux_eq (Ω := Ω) a lam 1 hp_cont.continuousOn
      (t := 1) u₀
    simp only [Finset.range_one, Finset.sum_singleton] at hsum
    rw [show c 0 1 = macroMemoryAux lam p 0 1 from rfl, hsum, macroTruncMemoryTerm_def]
    have hcongr : ∫ s in (0 : ℝ)..1,
        sobolevGradForm Ω (Matrix.expTruncKernel a lam 1 (1 - s)) (p s) u₀ =
        ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s)) * s :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [Matrix.expTruncKernel_def, Finset.range_one, Finset.sum_singleton,
          sobolevGradForm_smul, ← modalOuterMatrix_def a 0]
        change Real.exp (-lam 0 * (1 - s)) *
          sobolevGradForm Ω (modalOuterMatrix a 0) (s • u₀) u₀ = _
        rw [sobolevGradForm_smul_left, hD0]
        simp only [lam, Nat.cast_zero, zero_add, neg_one_mul, mul_one]
    rw [hcongr]
    exact intervalIntegral.integral_pos zero_lt_one
      (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
        continuous_id).continuousOn)
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le hs.1.le) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hp1_ne : p 1 ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun u ↦ sobolevGradForm Ω Ktilde u u₀) h0
    rw [sobolevGradForm_zero_left] at h
    change sobolevGradForm Ω Ktilde ((1 : ℝ) • u₀) u₀ = 0 at h
    rw [one_smul, hK1] at h; norm_num at h
  have hc1_ne : c 0 1 ≠ 0 := fun h0 ↦ by
    rw [h0, sobolevGradForm_zero_left] at hcu_pos; exact lt_irrefl 0 hcu_pos
  have hg1_ne : g 1 ≠ 0 := fun h0 ↦ by
    have hpair := hloc.1 1 ⟨zero_le_one, le_rfl⟩ u₀
    simp only [Finset.range_one, Finset.sum_singleton, p, one_smul, hK1, h0,
      sobolevForcingPairing_eq_inner, inner_zero_left] at hpair
    linarith
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, sobolevGradForm Ω Ktilde (p t) (p t) := by
    have heq : ∀ t : ℝ, sobolevGradForm Ω Ktilde (p t) (p t) = t ^ 2 := fun t ↦ by
      change sobolevGradForm Ω Ktilde (t • u₀) (t • u₀) = t ^ 2
      rw [sobolevGradForm_smul_left, sobolevGradForm_symm Ω Matrix.isSymm_one,
        sobolevGradForm_smul_left, hK1]; ring
    simp_rw [heq]
    exact intervalIntegral.integral_pos zero_lt_one (continuous_pow 2).continuousOn
      (fun t _ ↦ sq_nonneg t) ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
  have hKpd : Ktilde.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one, fun x hx ↦ by
      simp only [Ktilde, Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
      by_contra h
      have hx0 : x 0 = 0 := by nlinarith
      have hx1 : x 1 = 0 := by nlinarith
      exact hx (funext fun i ↦ by fin_cases i <;> simpa)⟩
  exact ⟨Ktilde, a, lam, g, p, c, hKpd, fun _ _ ↦ by positivity, hp_cont, hg_cont,
    hloc, (weakNonlocalMacro_iff_localized hp_cont).mpr ⟨c, hloc⟩, hp1_ne, hc1_ne, hg1_ne, hint_pos⟩
end NonVacuityWitness

end Papers.arxiv_2604_25722
