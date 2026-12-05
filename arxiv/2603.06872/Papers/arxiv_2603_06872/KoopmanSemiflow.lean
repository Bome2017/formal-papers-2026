module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Koopman Semiflows, Transport Operators, Characteristics, and Spectral Expansion

Formalization of the global ODE flow, Koopman transport operator, open eigenfunctions, method of
characteristics (including initial-hypersurface backward recovery), and spectral-expansion integral
of Hamzi, Owhadi, and Vaidya (`arXiv:2603.06872v1`) under standard Lean axioms:
1. **Global ODE flows, transport operator, and Koopman generator**: `globalFlow` via
   `ODE.globalSolution`, semiflow and two-sided group laws, first-order transport differential
   operator `transportOp`, orbit chain rule, and `IsKoopmanGenEigenfunction` PDE equivalence.
2. **Open Koopman eigenfunctions**: `IsOpenKoopmanEigenfunction`, two-way ODE-PDE bridge on open
   subsets with finite exit-time windows, and non-invariant open-domain witnesses.
3. **Method of characteristics and hypersurface recovery**: forward and backward exponential
   evolution along characteristic curves, equivalence with `IsKoopmanGenEigenfunction`, and
   backward hitting-time recovery $\varphi(x) = e^{\lambda T(x)} g(s_{-T(x)}(x))$ from initial
   hypersurface data together with its group-flow converse.
4. **Repaired spectral expansion**: integrability and Laplace-resolvent evaluation
   $\int_0^\infty e^{-\lambda t} \varphi(s_{-t}(x))\,dt = \frac{1}{2\lambda}\varphi(x)$ for
   $\mathrm{Re}\,\lambda > 0$, exact equality criterion with
   $\frac{1}{2\,\mathrm{Re}\,\lambda}$, and a concrete nonreal-eigenvalue counterexample.

## Main declarations

- `Papers.arxiv_2603_06872.globalFlow`, `Papers.arxiv_2603_06872.isSemiflow_globalFlow`,
  `Papers.arxiv_2603_06872.transportOp`, `Papers.arxiv_2603_06872.transportOp_eq_zero_iff`,
  `Papers.arxiv_2603_06872.isKoopmanGenEigenfunction_globalFlow_iff`,
  `Papers.arxiv_2603_06872.isKoopmanGenEigenfunction_globalFlow_iff_transportOp_eq_zero`.
- `Papers.arxiv_2603_06872.IsOpenKoopmanEigenfunction`,
  `Papers.arxiv_2603_06872.isOpenKoopmanEigenfunction_iff_pde`,
  `Papers.arxiv_2603_06872.isOpenKoopmanEigenfunction_globalFlow_iff_pde`,
  `Papers.arxiv_2603_06872.isOpenKoopmanEigenfunction_exp_Ioo`,
  `Papers.arxiv_2603_06872.not_isOpenKoopmanEigenfunction_exp_Ioo_zero`.
- `Papers.arxiv_2603_06872.characteristics_solution`,
  `Papers.arxiv_2603_06872.characteristics_solution_real`,
  `Papers.arxiv_2603_06872.globalFlow_characteristics_solution`,
  `Papers.arxiv_2603_06872.isKoopmanGenEigenfunction_globalFlow_iff_forall_eq_complexExp`,
  `Papers.arxiv_2603_06872.characteristics_hypersurface_recovery`,
  `Papers.arxiv_2603_06872.characteristics_hypersurface_recovery_real`,
  `Papers.arxiv_2603_06872.characteristics_hypersurface_converse`,
  `Papers.arxiv_2603_06872.characteristics_hypersurface_converse_real`.
- `Papers.arxiv_2603_06872.integrableOn_spectralExpansion`,
  `Papers.arxiv_2603_06872.integral_spectralExpansion`,
  `Papers.arxiv_2603_06872.integral_spectralExpansion_of_pde`,
  `Papers.arxiv_2603_06872.spectralExpansion_eq_re_iff`,
  `Papers.arxiv_2603_06872.spectralExpansion_counterexample_nonreal`.

## Source correspondence

Corresponds to `main_koopman.tex` (`arXiv:2603.06872v1`):
- Section 2.2 (`\label{eq:pde-original}`, line 336; `\label{eq:operatorL}`, line 359) and
  Appendix B.1 (`\label{sect:B}`, lines 2072-2113):
  `globalFlow`, `isSemiflow_globalFlow`, `globalFlow_neg_apply`, `transportOp`,
  `transportOp_eq_zero_iff`, `hasDerivAt_comp_globalFlow_zero`,
  `hasKoopmanGenerator_globalFlow_iff`, `isKoopmanGenEigenfunction_globalFlow_iff`,
  `isKoopmanGenEigenfunction_globalFlow_iff_transportOp_eq_zero`.
- Appendix B.1 (`\label{definition_openeigenfunction}`, lines 2139-2148):
  `IsOpenKoopmanEigenfunction`, `isOpenKoopmanEigenfunction_def`, `isOpenKoopmanEigenfunction_iff`,
  `isOpenKoopmanEigenfunction_iff_pde`, `isOpenKoopmanEigenfunction_globalFlow_iff_pde`,
  `isOpenKoopmanEigenfunction_exp_Ioo`, `not_isOpenKoopmanEigenfunction_exp_Ioo_zero`.
- Section 2.2 (line 375), Section 3.1 (line 432), and Appendix C
  (`\label{thm:CharacteristicsSolution}`, lines 2338-2358): `characteristics_solution`,
  `characteristics_solution_real`, `globalFlow_characteristics_solution`,
  `isKoopmanGenEigenfunction_globalFlow_iff_forall_eq_complexExp`,
  `characteristics_hypersurface_recovery`, `characteristics_hypersurface_recovery_real`,
  `characteristics_hypersurface_converse`, `characteristics_hypersurface_converse_real`.
- Section 3.2 (`\label{thm:SpectralExpansion}`, lines 681-707): `integrableOn_spectralExpansion`,
  `integral_spectralExpansion`, `integral_spectralExpansion_of_pde`, `spectralExpansion_eq_re_iff`,
  `spectralExpansion_counterexample_nonreal`.

## Formalization Notes

- In `\label{thm:SpectralExpansion}` (`arXiv:2603.06872v1`, lines 681-707), the preprint states
  $K\phi = \frac{1}{2\,\mathrm{Re}\,\lambda}\phi$ by replacing $e^{-2\lambda t}$ with
  $e^{-2\,\mathrm{Re}\,\lambda\,t}$ on line 704. For $\mathrm{Re}\,\lambda > 0$, the exact integral
  is $\frac{1}{2\lambda}\phi(x)$ (`integral_spectralExpansion`), which differs from
  $\frac{1}{2\,\mathrm{Re}\,\lambda}\phi(x)$ whenever $\mathrm{Im}\,\lambda \ne 0$ and
  $\phi(x) \ne 0$ (`spectralExpansion_eq_re_iff`, `spectralExpansion_counterexample_nonreal`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06872

open Dynamics.Semigroup Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 1. Global ODE flows, transport operator, and infinitesimal Koopman generator -/

section GlobalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Two-sided global flow `globalFlow v hv t x := ODE.globalSolution v hv x t` generated by a
globally Lipschitz vector field `v` on a real Banach space `E`. -/
noncomputable def globalFlow (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) : E :=
  ODE.globalSolution v hv x t
lemma globalFlow_def (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    globalFlow v hv t x = ODE.globalSolution v hv x t := rfl
@[simp, grind =]
lemma globalFlow_apply (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    globalFlow v hv t x = ODE.globalSolution v hv x t := rfl
/-- At time `t = 0`, `globalFlow` acts as the identity on `E`. -/
lemma globalFlow_zero (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    globalFlow v hv 0 x = x := ODE.globalSolution_zero v hv x
/-- Full two-sided additive group cocycle law for `globalFlow`:
`globalFlow v hv (s + t) x = globalFlow v hv s (globalFlow v hv t x)`. -/
theorem globalFlow_add (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (s t : ℝ) (x : E) :
    globalFlow v hv (s + t) x = globalFlow v hv s (globalFlow v hv t x) := by
  rw [globalFlow_apply, add_comm, ODE.globalSolution_add, ← globalFlow_apply, ← globalFlow_apply]
/-- Left time-reversal inverse law: `globalFlow v hv (-t) (globalFlow v hv t x) = x`. -/
theorem globalFlow_neg_apply (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    globalFlow v hv (-t) (globalFlow v hv t x) = x := by
  rw [← globalFlow_add, neg_add_cancel, globalFlow_zero]
/-- Right time-reversal inverse law: `globalFlow v hv t (globalFlow v hv (-t) x) = x`. -/
theorem globalFlow_apply_neg (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    globalFlow v hv t (globalFlow v hv (-t) x) = x := by
  rw [← globalFlow_add, add_neg_cancel, globalFlow_zero]
/-- For each initial state `x`, the trajectory `t ↦ globalFlow v hv t x` is continuous. -/
theorem continuous_globalFlow_apply (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    Continuous (fun t : ℝ ↦ globalFlow v hv t x) := ODE.continuous_globalSolution_apply v hv x
/-- For each initial state `x`, `t ↦ globalFlow v hv t x` solves the autonomous ODE
`γ' t = v (γ t)` at every `t : ℝ`. -/
theorem hasDerivAt_globalFlow (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ globalFlow v hv r x) (v (globalFlow v hv t x)) t :=
  ODE.hasDerivAt_globalSolution v hv x t
/-- The global ODE flow of a globally Lipschitz vector field is a one-parameter semiflow. -/
theorem isSemiflow_globalFlow (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) :
    IsSemiflow (globalFlow v hv) :=
  isSemiflow_iff.mpr ⟨globalFlow_zero v hv, fun _ _ _ _ x ↦ globalFlow_add v hv _ _ x⟩
end GlobalFlow

section TransportOp
/-- First-order Koopman transport differential operator
`(L φ)(x) = Dφ(x)(v(x)) - lam * φ(x)` associated with a vector field `v : E → E` and spectral
parameter `lam : 𝕜`. -/
noncomputable def transportOp {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]
    (v : E → E) (lam : 𝕜) (φ : E → 𝕜) (x : E) : 𝕜 :=
  fderiv ℝ φ x (v x) - lam * φ x
lemma transportOp_def {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]
    (v : E → E) (lam : 𝕜) (φ : E → 𝕜) (x : E) :
    transportOp v lam φ x = fderiv ℝ φ x (v x) - lam * φ x := rfl
@[simp, grind =]
lemma transportOp_apply {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]
    (v : E → E) (lam : 𝕜) (φ : E → 𝕜) (x : E) :
    transportOp v lam φ x = fderiv ℝ φ x (v x) - lam * φ x := rfl
/-- Pointwise vanishing of `transportOp v lam φ` at `x` is equivalent to the Koopman eigenvalue
PDE `fderiv ℝ φ x (v x) = lam * φ x`. -/
theorem transportOp_eq_zero_iff {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]
    {v : E → E} {lam : 𝕜} {φ : E → 𝕜} {x : E} :
    transportOp v lam φ x = 0 ↔ fderiv ℝ φ x (v x) = lam * φ x :=
  sub_eq_zero
end TransportOp

section GeneratorBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Chain rule along a global ODE trajectory at time `t : ℝ`. -/
theorem hasDerivAt_comp_globalFlow {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → F} {Dφtx : E →L[ℝ] F}
    {t : ℝ} {x : E} (hφ : HasFDerivAt φ Dφtx (globalFlow v hv t x)) :
    HasDerivAt (fun r : ℝ ↦ φ (globalFlow v hv r x)) (Dφtx (v (globalFlow v hv t x))) t :=
  hφ.comp_hasDerivAt t (hasDerivAt_globalFlow v hv x t)

/-- Chain rule along a global ODE trajectory at initial time `t = 0`. -/
theorem hasDerivAt_comp_globalFlow_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → F} {Dφx : E →L[ℝ] F}
    {x : E} (hφ : HasFDerivAt φ Dφx x) :
    HasDerivAt (fun t : ℝ ↦ φ (globalFlow v hv t x)) (Dφx (v x)) 0 := by
  have h0 : HasFDerivAt φ Dφx (globalFlow v hv 0 x) := by simpa only [globalFlow_zero] using hφ
  simpa only [globalFlow_zero] using hasDerivAt_comp_globalFlow hv h0

/-- Continuous observables have continuous forward Koopman orbits along `globalFlow`. -/
theorem hasContinuousKoopmanOrbit_globalFlow {F : Type*} [TopologicalSpace F]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → F} (hφ : Continuous φ) :
    HasContinuousKoopmanOrbit (globalFlow v hv) φ :=
  hasContinuousKoopmanOrbit_iff.mpr fun x ↦
    (hφ.comp (continuous_globalFlow_apply v hv x)).continuousOn

/-- Generator PDE identification for explicit Fréchet derivatives along `globalFlow`. -/
theorem hasKoopmanGenerator_globalFlow_iff_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ L : E → F}
    {Dφ : E → E →L[ℝ] F} (hφ : ∀ x : E, HasFDerivAt φ (Dφ x) x) :
    HasKoopmanGenerator (globalFlow v hv) φ L ↔ ∀ x : E, Dφ x (v x) = L x := by
  rw [hasKoopmanGenerator_iff]
  refine ⟨fun hgen x ↦ ?_, fun hpde x ↦ ?_⟩
  · have hd := (hasDerivAt_comp_globalFlow_zero hv (hφ x)).hasDerivWithinAt (s := Ici (0 : ℝ))
    exact (hd.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      ((hgen x).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  · rw [← hpde x]; exact (hasDerivAt_comp_globalFlow_zero hv (hφ x)).hasDerivWithinAt

/-- Generator PDE identification for a Fréchet-differentiable observable along `globalFlow`. -/
theorem hasKoopmanGenerator_globalFlow_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ L : E → F} (hφ : Differentiable ℝ φ) :
    HasKoopmanGenerator (globalFlow v hv) φ L ↔ ∀ x : E, fderiv ℝ φ x (v x) = L x :=
  hasKoopmanGenerator_globalFlow_iff_of_hasFDerivAt hv fun x ↦ (hφ x).hasFDerivAt

/-- **Koopman generator eigenfunction PDE equivalence** (explicit Fréchet derivatives): for
`φ : E → 𝕜` (`[RCLike 𝕜]`), `IsKoopmanGenEigenfunction (globalFlow v hv) φ lam` holds iff
`∀ x, Dφ x (v x) = lam * φ x`. -/
theorem isKoopmanGenEigenfunction_globalFlow_iff_of_hasFDerivAt {𝕜 : Type*} [RCLike 𝕜]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → 𝕜} {Dφ : E → E →L[ℝ] 𝕜}
    (hφ : ∀ x : E, HasFDerivAt φ (Dφ x) x) (lam : 𝕜) :
    IsKoopmanGenEigenfunction (globalFlow v hv) φ lam ↔ ∀ x : E, Dφ x (v x) = lam * φ x := by
  rw [isKoopmanGenEigenfunction_iff, hasKoopmanGenerator_globalFlow_iff_of_hasFDerivAt hv hφ]; rfl

/-- **Koopman generator eigenfunction PDE equivalence** for differentiable observables:
`IsKoopmanGenEigenfunction (globalFlow v hv) φ lam ↔ ∀ x, fderiv ℝ φ x (v x) = lam * φ x`. -/
theorem isKoopmanGenEigenfunction_globalFlow_iff {𝕜 : Type*} [RCLike 𝕜]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → 𝕜} (hφ : Differentiable ℝ φ)
    (lam : 𝕜) :
    IsKoopmanGenEigenfunction (globalFlow v hv) φ lam ↔ ∀ x : E, fderiv ℝ φ x (v x) = lam * φ x :=
  isKoopmanGenEigenfunction_globalFlow_iff_of_hasFDerivAt hv (fun x ↦ (hφ x).hasFDerivAt) lam

/-- Specialization of `isKoopmanGenEigenfunction_globalFlow_iff` to `C¹` observables. -/
theorem isKoopmanGenEigenfunction_globalFlow_iff_contDiff {𝕜 : Type*} [RCLike 𝕜]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → 𝕜} (hφ : ContDiff ℝ 1 φ)
    (lam : 𝕜) :
    IsKoopmanGenEigenfunction (globalFlow v hv) φ lam ↔ ∀ x : E, fderiv ℝ φ x (v x) = lam * φ x :=
  isKoopmanGenEigenfunction_globalFlow_iff hv (hφ.differentiable one_ne_zero) lam

/-- Characterization of `IsKoopmanGenEigenfunction (globalFlow v hv) φ lam` as global vanishing of
the first-order transport operator `transportOp v lam φ`. -/
theorem isKoopmanGenEigenfunction_globalFlow_iff_transportOp_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → 𝕜} (hφ : Differentiable ℝ φ)
    (lam : 𝕜) :
    IsKoopmanGenEigenfunction (globalFlow v hv) φ lam ↔ ∀ x : E, transportOp v lam φ x = 0 := by
  simp only [isKoopmanGenEigenfunction_globalFlow_iff hv hφ lam, transportOp_eq_zero_iff]

end GeneratorBridge

/-! ### 2. Open Koopman eigenfunctions -/

section OpenEigenfunctions

/-- An observable `ψ : E → ℂ` is an **open Koopman eigenfunction** of `Φ : ℝ → E → E` on `C`
with exit-time window `(τMinus x, τPlus x)` and eigenvalue `lam : ℂ` if for every `x ∈ C`,
`τMinus x < 0 < τPlus x`, and for all `τ ∈ (τMinus x, τPlus x)`, `Φ τ x ∈ C` and
`ψ (Φ τ x) = Complex.exp (lam * τ) * ψ x`. -/
def IsOpenKoopmanEigenfunction {E : Type*} (Φ : ℝ → E → E) (C : Set E)
    (τMinus τPlus : E → ℝ) (ψ : E → ℂ) (lam : ℂ) : Prop :=
  ∀ x ∈ C, τMinus x < 0 ∧ 0 < τPlus x ∧
    ∀ τ ∈ Set.Ioo (τMinus x) (τPlus x), Φ τ x ∈ C ∧ ψ (Φ τ x) = Complex.exp (lam * τ) * ψ x

lemma isOpenKoopmanEigenfunction_def {E : Type*} (Φ : ℝ → E → E) (C : Set E)
    (τMinus τPlus : E → ℝ) (ψ : E → ℂ) (lam : ℂ) :
    IsOpenKoopmanEigenfunction Φ C τMinus τPlus ψ lam =
      (∀ x ∈ C, τMinus x < 0 ∧ 0 < τPlus x ∧
        ∀ τ ∈ Set.Ioo (τMinus x) (τPlus x),
          Φ τ x ∈ C ∧ ψ (Φ τ x) = Complex.exp (lam * τ) * ψ x) := rfl

@[simp, grind =]
lemma isOpenKoopmanEigenfunction_iff {E : Type*} {Φ : ℝ → E → E} {C : Set E}
    {τMinus τPlus : E → ℝ} {ψ : E → ℂ} {lam : ℂ} :
    IsOpenKoopmanEigenfunction Φ C τMinus τPlus ψ lam ↔
      ∀ x ∈ C, τMinus x < 0 ∧ 0 < τPlus x ∧
        ∀ τ ∈ Set.Ioo (τMinus x) (τPlus x),
          Φ τ x ∈ C ∧ ψ (Φ τ x) = Complex.exp (lam * τ) * ψ x := Iff.rfl

private lemma hasDerivAt_complex_exp_mul (lam : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (lam * r)) (lam * Complex.exp (lam * t)) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (lam * z)) (Complex.exp (lam * t) * lam)
      (t : ℂ) := by
    convert! (Complex.hasDerivAt_exp (lam * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul lam) using 1
    simp
  simpa only [mul_comm (Complex.exp (lam * (t : ℂ))) lam] using h1.comp_ofReal

/-- **ODE-PDE bridge for open Koopman eigenfunctions.** On open `C`, when `Φ` solves `v` on
`(τMinus x, τPlus x)` with `Φ 0 x = x` and stays in `C`, and `ψ` is differentiable on `C`,
`IsOpenKoopmanEigenfunction Φ C τMinus τPlus ψ lam` holds iff
`∀ x ∈ C, fderiv ℝ ψ x (v x) = lam * ψ x`. -/
theorem isOpenKoopmanEigenfunction_iff_pde {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Φ : ℝ → E → E} {C : Set E} {τMinus τPlus : E → ℝ} {ψ : E → ℂ} {lam : ℂ}
    (hC : IsOpen C) (hτ : ∀ x ∈ C, τMinus x < 0 ∧ 0 < τPlus x)
    (hΦ_in : ∀ x ∈ C, ∀ τ ∈ Set.Ioo (τMinus x) (τPlus x), Φ τ x ∈ C)
    (hΦ0 : ∀ x ∈ C, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ C, ∀ τ ∈ Set.Ioo (τMinus x) (τPlus x),
      HasDerivAt (fun t : ℝ ↦ Φ t x) (v (Φ τ x)) τ)
    (hψ : DifferentiableOn ℝ ψ C) :
    IsOpenKoopmanEigenfunction Φ C τMinus τPlus ψ lam ↔
      ∀ x ∈ C, fderiv ℝ ψ x (v x) = lam * ψ x := by
  constructor
  · intro hopen x hx
    have h0I : (0 : ℝ) ∈ Set.Ioo (τMinus x) (τPlus x) := hτ x hx
    have hev : (fun τ : ℝ ↦ Complex.exp (lam * τ) * ψ x) =ᶠ[𝓝 (0 : ℝ)]
        fun τ : ℝ ↦ ψ (Φ τ x) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0I] with τ hτ_mem
      exact ((hopen x hx).2.2 τ hτ_mem).2.symm
    have hL : HasDerivAt (fun τ : ℝ ↦ ψ (Φ τ x)) (fderiv ℝ ψ x (v x)) 0 := by
      have hψx : HasFDerivAt ψ (fderiv ℝ ψ x) (Φ 0 x) := by
        rw [hΦ0 x hx]; exact (hψ.differentiableAt (hC.mem_nhds hx)).hasFDerivAt
      exact hψx.comp_hasDerivAt 0 (by simpa only [hΦ0 x hx] using hΦ_ode x hx 0 h0I)
    have hR : HasDerivAt (fun τ : ℝ ↦ Complex.exp (lam * τ) * ψ x) (lam * ψ x) 0 := by
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
        (hasDerivAt_complex_exp_mul lam 0).mul_const (ψ x)
    exact (hL.congr_of_eventuallyEq hev).deriv.symm.trans hR.deriv
  · intro hpde x hx
    refine ⟨(hτ x hx).1, (hτ x hx).2, fun τ hτ_mem ↦ ⟨hΦ_in x hx τ hτ_mem, ?_⟩⟩
    let g : ℝ → ℂ := fun r ↦ Complex.exp (-lam * r) * ψ (Φ r x)
    have hg_deriv : ∀ r ∈ Set.Ioo (τMinus x) (τPlus x), HasDerivAt g 0 r := fun r hr ↦ by
      have hrC : Φ r x ∈ C := hΦ_in x hx r hr
      have hcomp : HasDerivAt (fun t : ℝ ↦ ψ (Φ t x)) (lam * ψ (Φ r x)) r := by
        simpa only [hpde (Φ r x) hrC, Function.comp_def] using
          ((hψ.differentiableAt (hC.mem_nhds hrC)).hasFDerivAt).comp_hasDerivAt r
            (hΦ_ode x hx r hr)
      convert! (hasDerivAt_complex_exp_mul (-lam) r).mul hcomp using 1; ring
    have hconst : g τ = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hg_deriv r hr).deriv) hτ_mem (hτ x hx)
    have hmul_eq : Complex.exp (-lam * τ) * ψ (Φ τ x) = ψ x :=
      hconst.trans (by simp [g, hΦ0 x hx])
    calc ψ (Φ τ x) = Complex.exp (lam * τ) * (Complex.exp (-lam * τ) * ψ (Φ τ x)) := by
          rw [← mul_assoc, ← Complex.exp_add]; simp [neg_mul]
      _ = Complex.exp (lam * τ) * ψ x := by rw [hmul_eq]

/-- Specialization of `isOpenKoopmanEigenfunction_iff_pde` to `globalFlow v hv`. -/
theorem isOpenKoopmanEigenfunction_globalFlow_iff_pde {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {C : Set E} {τMinus τPlus : E → ℝ} {ψ : E → ℂ} {lam : ℂ}
    (hC : IsOpen C) (hτ : ∀ x ∈ C, τMinus x < 0 ∧ 0 < τPlus x)
    (hΦ_in : ∀ x ∈ C, ∀ τ ∈ Set.Ioo (τMinus x) (τPlus x), globalFlow v hv τ x ∈ C)
    (hψ : DifferentiableOn ℝ ψ C) :
    IsOpenKoopmanEigenfunction (globalFlow v hv) C τMinus τPlus ψ lam ↔
      ∀ x ∈ C, fderiv ℝ ψ x (v x) = lam * ψ x :=
  isOpenKoopmanEigenfunction_iff_pde hC hτ hΦ_in
    (fun x _ ↦ globalFlow_zero v hv x) (fun x _ τ _ ↦ hasDerivAt_globalFlow v hv x τ) hψ

/-- Concrete non-invariant open Koopman eigenfunction witness on `C = (1, 2)` for
`Φ t x = exp t * x`, `ψ x = x`, and `lam = 1`. -/
theorem isOpenKoopmanEigenfunction_exp_Ioo :
    IsOpenKoopmanEigenfunction (fun t x : ℝ ↦ Real.exp t * x) (Set.Ioo (1 : ℝ) 2)
      (fun x ↦ -Real.log x) (fun x ↦ Real.log (2 / x)) (fun x : ℝ ↦ (x : ℂ)) 1 := by
  intro x ⟨hx1, hx2⟩
  have hx0 : 0 < x := zero_lt_one.trans hx1
  refine ⟨neg_lt_zero.mpr (Real.log_pos hx1), Real.log_pos ((one_lt_div hx0).mpr hx2), ?_⟩
  intro τ ⟨hτ1, hτ2⟩
  have h1τ : 1 < Real.exp τ * x := by
    have hlt : x⁻¹ < Real.exp τ := by
      simpa only [← Real.log_inv, Real.exp_log (inv_pos.mpr hx0)] using Real.exp_lt_exp.mpr hτ1
    simpa only [inv_mul_cancel₀ hx0.ne'] using mul_lt_mul_of_pos_right hlt hx0
  have hτ2' : Real.exp τ * x < 2 := by
    have hlt : Real.exp τ < 2 / x := by
      simpa only [Real.exp_log (div_pos two_pos hx0)] using Real.exp_lt_exp.mpr hτ2
    simpa only [div_mul_cancel₀ _ hx0.ne'] using mul_lt_mul_of_pos_right hlt hx0
  refine ⟨⟨h1τ, hτ2'⟩, ?_⟩
  push_cast; rw [one_mul, ← Complex.ofReal_exp, mul_comm]

/-- Negative witness: `ψ x = x` is not an open Koopman eigenfunction of `Φ t x = exp t * x` on
`(1, 2)` with eigenvalue `0`. -/
theorem not_isOpenKoopmanEigenfunction_exp_Ioo_zero :
    ¬ IsOpenKoopmanEigenfunction (fun t x : ℝ ↦ Real.exp t * x) (Set.Ioo (1 : ℝ) 2)
      (fun x ↦ -Real.log x) (fun x ↦ Real.log (2 / x)) (fun x : ℝ ↦ (x : ℂ)) 0 := by
  intro hopen
  have hx : (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hev : (fun τ : ℝ ↦ Complex.exp ((0 : ℂ) * τ) * ((3 / 2 : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      fun τ : ℝ ↦ ((Real.exp τ * (3 / 2 : ℝ) : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨(hopen _ hx).1, (hopen _ hx).2.1⟩] with τ hτ_mem
    exact ((hopen _ hx).2.2 τ hτ_mem).2.symm
  have hL : HasDerivAt (fun τ : ℝ ↦ ((Real.exp τ * (3 / 2 : ℝ) : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ) 0 := by
    have hreal : HasDerivAt (fun τ : ℝ ↦ Real.exp τ * (3 / 2 : ℝ)) (3 / 2 : ℝ) 0 := by
      simpa only [Real.exp_zero, one_mul] using (Real.hasDerivAt_exp 0).mul_const (3 / 2 : ℝ)
    simpa using hreal.ofReal_comp
  have hR : HasDerivAt (fun τ : ℝ ↦ Complex.exp ((0 : ℂ) * τ) * ((3 / 2 : ℝ) : ℂ)) 0 0 := by
    simpa only [zero_mul, Complex.exp_zero, one_mul] using
      hasDerivAt_const (0 : ℝ) ((3 / 2 : ℝ) : ℂ)
  have heq := (hL.congr_of_eventuallyEq hev).deriv.symm.trans hR.deriv
  norm_num at heq

end OpenEigenfunctions

/-! ### 3. Method of characteristics and initial-hypersurface recovery -/

section Characteristics

private lemma hasDerivAt_eq_exp_smul_of_hasDerivAt_mul {𝕜 : Type*} [RCLike 𝕜]
    {g : ℝ → 𝕜} {lam : 𝕜} (hg : ∀ t : ℝ, HasDerivAt g (lam * g t) t) (t : ℝ) :
    g t = NormedSpace.exp (t • lam) * g 0 ∧ g 0 = NormedSpace.exp ((-t) • lam) * g t := by
  let h : ℝ → 𝕜 := fun r ↦ NormedSpace.exp (r • (-lam)) * g r
  have hh_deriv : ∀ r : ℝ, HasDerivAt h 0 r := fun r ↦ by
    convert! (hasDerivAt_exp_smul_const (-lam) r).mul (hg r) using 1; ring
  have hh_const : h t = h 0 := is_const_of_deriv_eq_zero
    (fun r ↦ (hh_deriv r).differentiableAt) (fun r ↦ (hh_deriv r).deriv) t 0
  have hinv : g 0 = NormedSpace.exp ((-t) • lam) * g t := by
    simpa only [h, smul_neg, neg_smul, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul] using
      hh_const.symm
  have hexp_mul : NormedSpace.exp (t • lam) * NormedSpace.exp ((-t) • lam) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.all _ _)]; simp
  refine ⟨?_, hinv⟩
  calc g t = (NormedSpace.exp (t • lam) * NormedSpace.exp ((-t) • lam)) * g t := by
        rw [hexp_mul, one_mul]
    _ = NormedSpace.exp (t • lam) * (NormedSpace.exp ((-t) • lam) * g t) := mul_assoc _ _ _
    _ = NormedSpace.exp (t • lam) * g 0 := by rw [← hinv]

/-- **Method of characteristics solution (complex, explicit Fréchet derivative).** Along any
characteristic trajectory `t ↦ s t x` solving `v` with `s 0 x = x`, a solution of the Koopman
PDE satisfies `φ (s t x) = exp (lam * t) * φ x` and `φ x = exp (-lam * t) * φ (s t x)`. -/
theorem characteristics_solution_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → E → E} {v : E → E} {φ : E → ℂ} {Dφ : E → E →L[ℝ] ℂ} {lam : ℂ} {x : E}
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (v (s t x)) t)
    (hφ : ∀ t : ℝ, HasFDerivAt φ (Dφ (s t x)) (s t x))
    (hpde : ∀ t : ℝ, Dφ (s t x) (v (s t x)) = lam * φ (s t x)) (t : ℝ) :
    φ (s t x) = Complex.exp (lam * t) * φ x ∧ φ x = Complex.exp (-lam * t) * φ (s t x) := by
  have hg : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ φ (s u x)) (lam * φ (s r x)) r := fun r ↦ by
    convert! (hφ r).comp_hasDerivAt r (hs_ode r) using 1; exact (hpde r).symm
  simpa only [hs0, Complex.exp_eq_exp_ℂ, Complex.real_smul, mul_comm _ lam,
    Complex.ofReal_neg, mul_neg, neg_mul] using hasDerivAt_eq_exp_smul_of_hasDerivAt_mul hg t

/-- **Method of characteristics solution (complex).** If `φ : E → ℂ` is differentiable at `s t x`
for all `t : ℝ` and solves `fderiv ℝ φ (s t x) (v (s t x)) = lam * φ (s t x)`, then
`φ (s t x) = exp (lam * t) * φ x` and `φ x = exp (-lam * t) * φ (s t x)`. -/
theorem characteristics_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → E → E} {v : E → E} {φ : E → ℂ} {lam : ℂ} {x : E}
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (v (s t x)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t x))
    (hpde : ∀ t : ℝ, fderiv ℝ φ (s t x) (v (s t x)) = lam * φ (s t x)) (t : ℝ) :
    φ (s t x) = Complex.exp (lam * t) * φ x ∧ φ x = Complex.exp (-lam * t) * φ (s t x) :=
  characteristics_solution_of_hasFDerivAt hs0 hs_ode (fun r ↦ (hφ r).hasFDerivAt) hpde t

/-- **Method of characteristics solution (real, explicit Fréchet derivative).** Along any
characteristic trajectory `t ↦ s t x` solving `v` with `s 0 x = x`, a real-valued solution of the
Koopman PDE satisfies `φ (s t x) = Real.exp (lam * t) * φ x` and
`φ x = Real.exp (-lam * t) * φ (s t x)`. -/
theorem characteristics_solution_real_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℝ → E → E} {v : E → E} {φ : E → ℝ} {Dφ : E → E →L[ℝ] ℝ}
    {lam : ℝ} {x : E}
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (v (s t x)) t)
    (hφ : ∀ t : ℝ, HasFDerivAt φ (Dφ (s t x)) (s t x))
    (hpde : ∀ t : ℝ, Dφ (s t x) (v (s t x)) = lam * φ (s t x)) (t : ℝ) :
    φ (s t x) = Real.exp (lam * t) * φ x ∧ φ x = Real.exp (-lam * t) * φ (s t x) := by
  have hg : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ φ (s u x)) (lam * φ (s r x)) r := fun r ↦ by
    convert! (hφ r).comp_hasDerivAt r (hs_ode r) using 1; exact (hpde r).symm
  simpa only [hs0, Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm _ lam, mul_neg, neg_mul] using
    hasDerivAt_eq_exp_smul_of_hasDerivAt_mul hg t

/-- **Method of characteristics solution (real).** If `φ : E → ℝ` is differentiable at `s t x`
for all `t : ℝ` and solves `fderiv ℝ φ (s t x) (v (s t x)) = lam * φ (s t x)`, then
`φ (s t x) = Real.exp (lam * t) * φ x` and `φ x = Real.exp (-lam * t) * φ (s t x)`. -/
theorem characteristics_solution_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ → E → E} {v : E → E} {φ : E → ℝ} {lam : ℝ} {x : E}
    (hs0 : s 0 x = x) (hs_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ s r x) (v (s t x)) t)
    (hφ : ∀ t : ℝ, DifferentiableAt ℝ φ (s t x))
    (hpde : ∀ t : ℝ, fderiv ℝ φ (s t x) (v (s t x)) = lam * φ (s t x)) (t : ℝ) :
    φ (s t x) = Real.exp (lam * t) * φ x ∧ φ x = Real.exp (-lam * t) * φ (s t x) :=
  characteristics_solution_real_of_hasFDerivAt hs0 hs_ode (fun r ↦ (hφ r).hasFDerivAt) hpde t

/-- Specialization of `characteristics_solution` to `globalFlow v hv`. -/
theorem globalFlow_characteristics_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → ℂ} {lam : ℂ}
    (hφ : Differentiable ℝ φ) (hpde : ∀ y : E, fderiv ℝ φ y (v y) = lam * φ y) (t : ℝ) (x : E) :
    φ (globalFlow v hv t x) = Complex.exp (lam * t) * φ x ∧
      φ x = Complex.exp (-lam * t) * φ (globalFlow v hv t x) :=
  characteristics_solution (globalFlow_zero v hv x) (hasDerivAt_globalFlow v hv x)
    (fun r ↦ hφ (globalFlow v hv r x)) (fun r ↦ hpde (globalFlow v hv r x)) t

/-- Real-valued specialization of `characteristics_solution_real` to `globalFlow v hv`. -/
theorem globalFlow_characteristics_solution_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {φ : E → ℝ} {lam : ℝ} (hφ : Differentiable ℝ φ)
    (hpde : ∀ y : E, fderiv ℝ φ y (v y) = lam * φ y) (t : ℝ) (x : E) :
    φ (globalFlow v hv t x) = Real.exp (lam * t) * φ x ∧
      φ x = Real.exp (-lam * t) * φ (globalFlow v hv t x) :=
  characteristics_solution_real (globalFlow_zero v hv x) (hasDerivAt_globalFlow v hv x)
    (fun r ↦ hφ (globalFlow v hv r x)) (fun r ↦ hpde (globalFlow v hv r x)) t

/-- **Full Koopman eigenfunction equivalence along global ODE flows.** For differentiable
`φ : E → ℂ`, `IsKoopmanGenEigenfunction (globalFlow v hv) φ lam` holds iff
`koopmanOp (globalFlow v hv) t φ x = exp (lam * t) * φ x` for all `t : ℝ` and `x : E`. -/
theorem isKoopmanGenEigenfunction_globalFlow_iff_forall_eq_complexExp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {φ : E → ℂ} (hφ : Differentiable ℝ φ) (lam : ℂ) :
    IsKoopmanGenEigenfunction (globalFlow v hv) φ lam ↔
      ∀ t : ℝ, ∀ x : E, koopmanOp (globalFlow v hv) t φ x = Complex.exp (lam * t) * φ x := by
  rw [isKoopmanGenEigenfunction_globalFlow_iff hv hφ]
  refine ⟨fun hpde t x ↦ (globalFlow_characteristics_solution hv hφ hpde t x).1, fun h x ↦ ?_⟩
  have hL := hasDerivAt_comp_globalFlow_zero hv (hφ x).hasFDerivAt
  have hR : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * t) * φ x) (lam * φ x) 0 := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
      (hasDerivAt_complex_exp_mul lam 0).mul_const (φ x)
  rw [show (fun t : ℝ ↦ φ (globalFlow v hv t x)) = fun t : ℝ ↦ Complex.exp (lam * t) * φ x from
    funext fun t ↦ h t x] at hL
  exact hL.deriv.symm.trans hR.deriv

/-- **Initial-hypersurface backward-characteristic recovery (complex).** If `φ : E → ℂ` evolves
exponentially along `s` via `φ (s t x) = exp (lam * t) * φ x`, agrees with boundary data
`g : E → ℂ` on an initial hypersurface `S`, and `T x` is the backward hitting time satisfying
`s (-T x) x ∈ S`, then `φ x = exp (lam * T x) * g (s (-T x) x)`. -/
theorem characteristics_hypersurface_recovery {E : Type*} {s : ℝ → E → E} {S : Set E}
    {φ g : E → ℂ} {T : E → ℝ} {lam : ℂ} {x : E}
    (hchar : ∀ t : ℝ, φ (s t x) = Complex.exp (lam * t) * φ x)
    (hg : ∀ z ∈ S, φ z = g z) (hT : s (-T x) x ∈ S) :
    φ x = Complex.exp (lam * T x) * g (s (-T x) x) := by
  have hhit : g (s (-T x) x) = Complex.exp (lam * (-T x : ℝ)) * φ x := by
    rw [← hg _ hT, hchar (-T x)]
  calc φ x = Complex.exp (lam * T x + lam * (-T x : ℝ)) * φ x := by
        simp [Complex.ofReal_neg, mul_neg]
    _ = Complex.exp (lam * T x) * (Complex.exp (lam * (-T x : ℝ)) * φ x) := by
        rw [Complex.exp_add, mul_assoc]
    _ = Complex.exp (lam * T x) * g (s (-T x) x) := by rw [← hhit]

/-- **Initial-hypersurface backward-characteristic recovery (real).** If `φ : E → ℝ` evolves
exponentially along `s` via `φ (s t x) = Real.exp (lam * t) * φ x`, agrees with boundary data
`g : E → ℝ` on `S`, and `s (-T x) x ∈ S`, then
`φ x = Real.exp (lam * T x) * g (s (-T x) x)`. -/
theorem characteristics_hypersurface_recovery_real {E : Type*} {s : ℝ → E → E} {S : Set E}
    {φ g : E → ℝ} {T : E → ℝ} {lam : ℝ} {x : E}
    (hchar : ∀ t : ℝ, φ (s t x) = Real.exp (lam * t) * φ x)
    (hg : ∀ z ∈ S, φ z = g z) (hT : s (-T x) x ∈ S) :
    φ x = Real.exp (lam * T x) * g (s (-T x) x) := by
  have hhit : g (s (-T x) x) = Real.exp (lam * (-T x)) * φ x := by
    rw [← hg _ hT, hchar (-T x)]
  calc φ x = Real.exp (lam * T x + lam * (-T x)) * φ x := by simp [mul_neg]
    _ = Real.exp (lam * T x) * (Real.exp (lam * (-T x)) * φ x) := by rw [Real.exp_add, mul_assoc]
    _ = Real.exp (lam * T x) * g (s (-T x) x) := by rw [← hhit]

/-- **Converse of backward-characteristic hypersurface recovery (complex).** If `s` obeys the
group flow law `s (u + v) y = s u (s v y)` and the hitting time shifts equivariantly along `s` via
`T (s r x) = T x + r` with `s (-T x) x ∈ S`, then the transported observable
`φ y := exp (lam * T y) * g (s (-T y) y)` lands in `S` at `-T (s r x)` from `s r x` and
satisfies the Koopman eigenfunction evolution `φ (s r x) = exp (lam * r) * φ x`. -/
theorem characteristics_hypersurface_converse {E : Type*} {s : ℝ → E → E} {S : Set E}
    (g : E → ℂ) {T : E → ℝ} (lam : ℂ) {x : E} {r : ℝ}
    (hs_add : ∀ u v : ℝ, ∀ y : E, s (u + v) y = s u (s v y))
    (hT_mem : s (-T x) x ∈ S) (hT_shift : T (s r x) = T x + r) :
    let φ : E → ℂ := fun y ↦ Complex.exp (lam * T y) * g (s (-T y) y)
    s (-T (s r x)) (s r x) ∈ S ∧ φ (s r x) = Complex.exp (lam * r) * φ x := by
  intro φ
  have hbase : s (-T (s r x)) (s r x) = s (-T x) x := by
    rw [hT_shift, ← hs_add (-(T x + r)) r x, show -(T x + r) + r = -T x by ring]
  refine ⟨hbase.symm ▸ hT_mem, ?_⟩
  dsimp only [φ]
  rw [hbase, hT_shift, Complex.ofReal_add, mul_add, add_comm (lam * (T x : ℂ)), Complex.exp_add,
    mul_assoc]

/-- **Converse of backward-characteristic hypersurface recovery (real).** Under the group flow law
`s (u + v) y = s u (s v y)` and hitting-time equivariance `T (s r x) = T x + r` with
`s (-T x) x ∈ S`, `φ y := Real.exp (lam * T y) * g (s (-T y) y)` satisfies
`s (-T (s r x)) (s r x) ∈ S` and `φ (s r x) = Real.exp (lam * r) * φ x`. -/
theorem characteristics_hypersurface_converse_real {E : Type*} {s : ℝ → E → E} {S : Set E}
    (g : E → ℝ) {T : E → ℝ} (lam : ℝ) {x : E} {r : ℝ}
    (hs_add : ∀ u v : ℝ, ∀ y : E, s (u + v) y = s u (s v y))
    (hT_mem : s (-T x) x ∈ S) (hT_shift : T (s r x) = T x + r) :
    let φ : E → ℝ := fun y ↦ Real.exp (lam * T y) * g (s (-T y) y)
    s (-T (s r x)) (s r x) ∈ S ∧ φ (s r x) = Real.exp (lam * r) * φ x := by
  intro φ
  have hbase : s (-T (s r x)) (s r x) = s (-T x) x := by
    rw [hT_shift, ← hs_add (-(T x + r)) r x, show -(T x + r) + r = -T x by ring]
  refine ⟨hbase.symm ▸ hT_mem, ?_⟩
  dsimp only [φ]
  rw [hbase, hT_shift, mul_add, add_comm (lam * T x), Real.exp_add, mul_assoc]

end Characteristics

/-! ### 4. Repaired spectral expansion -/

section SpectralExpansion

private lemma integrableOn_complex_exp_mul_Ioi {c : ℂ} (hc : c.re < 0) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (c * t)) (Ioi (0 : ℝ)) := by
  have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-(-c.re) * t)) (Ioi (0 : ℝ)) :=
    exp_neg_integrableOn_Ioi (0 : ℝ) (neg_pos.mpr hc)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (c * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  refine hreal.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    neg_neg]

private lemma integral_complex_exp_mul_Ioi {c : ℂ} (hc : c.re < 0) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (c * t) = -(1 / c) := by
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  let f : ℝ → ℂ := fun t ↦ Complex.exp (c * t) / c
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (Complex.exp (c * t)) t := fun t _ ↦ by
    simpa only [f, mul_div_cancel_left₀ _ hc_ne] using (hasDerivAt_complex_exp_mul c t).div_const c
  have htend : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ Real.exp (c.re * t) / ‖c‖) atTop (𝓝 (0 / ‖c‖)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)).div_const ‖c‖
    rw [zero_div] at hnorm
    refine hnorm.congr fun t ↦ ?_
    rw [norm_div, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  simpa only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_sub, one_div, neg_div]
    using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_complex_exp_mul_Ioi hc) htend

/-- **Integrability for the backward-characteristic Laplace transform**: if `0 < lam.re` and
`φ (s (-t) x) = exp (-lam * t) * φ x` for all `t ≥ 0`, then
`t ↦ exp (-lam * t) * φ (s (-t) x)` is integrable on `(0, ∞)`. -/
theorem integrableOn_spectralExpansion {E : Type*} {s : ℝ → E → E} {φ : E → ℂ} {lam : ℂ}
    (hlam : 0 < lam.re) (x : E)
    (hφ : ∀ t : ℝ, 0 ≤ t → φ (s (-t) x) = Complex.exp (-lam * t) * φ x) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-lam * t) * φ (s (-t) x)) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(2 * lam) * t) * φ x) (Ioi (0 : ℝ)) :=
    (integrableOn_complex_exp_mul_Ioi (show (-(2 * lam)).re < 0 by simp [hlam])).mul_const (φ x)
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only; rw [hφ t (le_of_lt ht), ← mul_assoc, ← Complex.exp_add,
    show -lam * (t : ℂ) + -lam * (t : ℂ) = -(2 * lam) * (t : ℂ) by ring]

/-- **Repaired spectral expansion evaluation**: if `0 < lam.re` and
`φ (s (-t) x) = exp (-lam * t) * φ x` for all `t ≥ 0`, then
`∫ t in Ioi 0, exp (-lam * t) * φ (s (-t) x) = (1 / (2 * lam)) * φ x`. -/
theorem integral_spectralExpansion {E : Type*} {s : ℝ → E → E} {φ : E → ℂ} {lam : ℂ}
    (hlam : 0 < lam.re) (x : E)
    (hφ : ∀ t : ℝ, 0 ≤ t → φ (s (-t) x) = Complex.exp (-lam * t) * φ x) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * φ (s (-t) x) = (1 / (2 * lam)) * φ x := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ Complex.exp (-lam * t) * φ (s (-t) x))
      (fun t : ℝ ↦ Complex.exp (-(2 * lam) * t) * φ x) (Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only; rw [hφ t (le_of_lt ht), ← mul_assoc, ← Complex.exp_add,
      show -lam * (t : ℂ) + -lam * (t : ℂ) = -(2 * lam) * (t : ℂ) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
    integral_complex_exp_mul_Ioi (show (-(2 * lam)).re < 0 by simp [hlam]),
    show -(1 / -(2 * lam)) = 1 / (2 * lam) by ring]

/-- Spectral expansion along `globalFlow v hv` directly from the Koopman PDE hypothesis. -/
theorem integral_spectralExpansion_of_pde {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {φ : E → ℂ} {lam : ℂ}
    (hlam : 0 < lam.re) (hφ : Differentiable ℝ φ)
    (hpde : ∀ y : E, fderiv ℝ φ y (v y) = lam * φ y) (x : E) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * φ (globalFlow v hv (-t) x) =
      (1 / (2 * lam)) * φ x :=
  integral_spectralExpansion hlam x fun t _ ↦ by
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using
      (globalFlow_characteristics_solution hv hφ hpde (-t) x).1

/-- Exact condition under which `(1 / (2 * lam)) * c` coincides with `(1 / (2 * lam.re)) * c`:
for `c ≠ 0`, equality holds iff `lam.im = 0`. -/
theorem spectralExpansion_eq_re_iff {lam c : ℂ} (hc : c ≠ 0) :
    (1 / (2 * lam)) * c = (1 / (2 * (lam.re : ℂ))) * c ↔ lam.im = 0 := by
  rw [mul_left_inj' hc, one_div, one_div, inv_inj]
  refine ⟨fun h ↦ by simpa using congrArg Complex.im (mul_left_cancel₀ two_ne_zero h),
    fun him ↦ ?_⟩
  congr 1; exact Complex.ext rfl (by simp [him])

/-- **Nonreal-eigenvalue witness for the spectral expansion integral**: for `v z = (1 + i) z` on
`ℂ` and `φ = id` with `lam = 1 + i` (`lam.re = 1 > 0`), the backward-characteristic Laplace
integral at `1` equals `(1 / (2 * (1 + i))) * 1` and differs from `(1 / (2 * lam.re)) * 1`. -/
theorem spectralExpansion_counterexample_nonreal :
    let lam : ℂ := 1 + Complex.I
    let v : ℂ → ℂ := fun z ↦ lam * z
    let hv : LipschitzWith ‖lam‖₊ v :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        simp only [v, dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]; exact le_rfl
    0 < lam.re ∧ IsKoopmanGenEigenfunction (globalFlow v hv) id lam ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-lam * t) * id (globalFlow v hv (-t) (1 : ℂ)) ≠
        (1 / (2 * (lam.re : ℂ))) * id (1 : ℂ) := by
  intro lam v hv
  have hre : 0 < lam.re := by simp [lam]
  have hpde : ∀ z : ℂ, fderiv ℝ (id : ℂ → ℂ) z (v z) = lam * id z := fun z ↦ by simp [v]
  refine ⟨hre, (isKoopmanGenEigenfunction_globalFlow_iff hv differentiable_id lam).mpr hpde, ?_⟩
  rw [integral_spectralExpansion_of_pde hv hre differentiable_id hpde (1 : ℂ)]
  exact ((spectralExpansion_eq_re_iff one_ne_zero).not).mpr (by simp [lam])

end SpectralExpansion

end Papers.arxiv_2603_06872
