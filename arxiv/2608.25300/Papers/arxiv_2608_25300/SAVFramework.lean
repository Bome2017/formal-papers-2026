module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Continuous Gradient-Flow Formulation and Classical SAV-CN Framework

Hilbert-space formalization of the continuous dissipative gradient-flow structure, the continuous
scalar auxiliary variable (SAV) reformulation and trajectory equivalence, and the classical
second-order Crank–Nicolson SAV (`SAV-CN`) time-stepping scheme with unconditional discrete
modified energy dissipation.

Given a real inner product space $H$, a symmetric nonnegative continuous linear energy operator
$\mathcal{L} : H \to_L H$, a nonpositive mobility operator $\mathcal{G} : H \to_L H$, and a
nonlinear energy functional $E_1 : H \to \mathbb{R}$ with variational derivative
$\mathcal{U} : H \to H$, the free energy $E(\phi) = \frac{1}{2}\langle \phi, \mathcal{L}\phi\rangle
+ E_1(\phi)$ and chemical potential $\mu = \mathcal{L}\phi + \mathcal{U}(\phi)$ govern the
gradient flow $\partial_t \phi = \mathcal{G}\mu$ satisfying
$\frac{\mathrm{d}}{\mathrm{d}t} E(\phi(t)) = \langle \mu, \mathcal{G}\mu\rangle \le 0$.

When $E_1(\phi) + C_0 > 0$, introducing $r = \sqrt{E_1(\phi) + C_0}$ and
$b(\phi) = (E_1(\phi) + C_0)^{-1/2} \mathcal{U}(\phi)$ rewrites the chemical potential as
$\mu = \mathcal{L}\phi + r\,b(\phi)$ together with the scalar ODE
$\frac{\mathrm{d}r}{\mathrm{d}t} = \frac{1}{2}\langle b(\phi), \partial_t \phi\rangle$, which
preserves $r(t) = \sqrt{E_1(\phi(t)) + C_0}$ and is equivalent to the original gradient flow on any
convex time interval. Discretizing in time via Crank–Nicolson midpoints yields the linear SAV-CN
step satisfying the unconditional discrete modified energy law
$\widetilde{E}(\phi^{n+1}, r^{n+1}) - \widetilde{E}(\phi^n, r^n)
= \Delta t\,\langle \mu^{n+1/2}, \mathcal{G}\mu^{n+1/2}\rangle \le 0$.

## Main declarations

- **Continuous gradient-flow formulation**:
  `IsGradientFlowOperators`, `isGradientFlowOperators_neg_id`,
  `isGradientFlowOperators_neg_adjoint_comp`, `freeEnergy`,
  `chemicalPotential`, `hasDerivWithinAt_half_inner_symm`,
  `hasDerivAt_half_inner_symm`,
  `hasDerivWithinAt_freeEnergy_of_gradientFlow`,
  `hasDerivAt_freeEnergy_of_gradientFlow`,
  `freeEnergy_dissipation_nonpos`,
  `antitoneOn_freeEnergy_of_gradientFlow`,
  `antitone_freeEnergy_of_gradientFlow`.
- **Continuous SAV reformulation and trajectory equivalence**:
  `savScalar`, `savDirection`,
  `savScalar_sq`, `chemicalPotential_eq_add_savScalar_smul`,
  `hasDerivWithinAt_savScalar`, `hasDerivAt_savScalar`,
  `eq_savScalar_of_hasDerivWithinAt`,
  `eq_savScalar_of_hasDerivAt`,
  `continuousSAV_iff_gradientFlow_within`,
  `continuousSAV_iff_gradientFlow`.
- **Classical SAV-CN scheme and discrete modified energy dissipation**:
  `cnMidpoint`, `cnMidpoint_eq_thetaWeight_zero`,
  `cnExtrapolate`, `IsClassicalSAVCNStep`,
  `isClassicalSAVCNStep_iff_cleared`, `savModifiedEnergy`,
  `savModifiedEnergy_savScalar_eq_freeEnergy`,
  `inner_sub_map_cnMidpoint_symm`,
  `savModifiedEnergy_sub_eq`, `savModifiedEnergy_le`,
  `IsClassicalSAVCNStep.unique`.
- **Concrete 2D double-well SAV-CN benchmark witness**:
  `doubleWellEnergy2D`, `doubleWellGrad2D`,
  `hasDerivAt_doubleWellEnergy2D`,
  `exists_strict_savModifiedEnergy_decrease_fin2`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 1.1 (`\label{eq:intro-gradient-flow}`, lines 179–186) and Section 2.1
    (`\label{sec:sav-framework}`, Eqs. (2.1)–(2.3), lines 227–249):
    `IsGradientFlowOperators`, `isGradientFlowOperators_neg_id`,
    `isGradientFlowOperators_neg_adjoint_comp`, `freeEnergy`, `chemicalPotential`,
    `hasDerivAt_half_inner_symm`, `hasDerivAt_freeEnergy_of_gradientFlow`,
    `freeEnergy_dissipation_nonpos`, `antitoneOn_freeEnergy_of_gradientFlow`.
  - Section 2.2 (Eqs. (2.4)–(2.5), lines 250–264):
    `savScalar`, `savDirection`, `chemicalPotential_eq_add_savScalar_smul`,
    `hasDerivWithinAt_savScalar`, `hasDerivAt_savScalar`, `eq_savScalar_of_hasDerivWithinAt`,
    `eq_savScalar_of_hasDerivAt`, `continuousSAV_iff_gradientFlow_within`,
    `continuousSAV_iff_gradientFlow`.
  - Section 2.2 (Eqs. (2.6)–(2.11), lines 265–298):
    `cnMidpoint`, `cnMidpoint_eq_thetaWeight_zero`, `cnExtrapolate`, `IsClassicalSAVCNStep`,
    `isClassicalSAVCNStep_iff_cleared`, `savModifiedEnergy`,
    `savModifiedEnergy_savScalar_eq_freeEnergy`, `savModifiedEnergy_sub_eq`,
    `savModifiedEnergy_le`, `IsClassicalSAVCNStep.unique`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2608_25300

open NumericalAnalysis

/-! ### Continuous Gradient-Flow Formulation -/

section GradientFlowOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Structural operator assumptions for an unforced gradient flow on a real inner product space `H`:
`L` is symmetric and nonnegative (`0 ≤ ⟪u, L u⟫_ℝ`), while the mobility operator `G` is
nonpositive (`⟪v, G v⟫_ℝ ≤ 0`). -/
def IsGradientFlowOperators (L G : H →L[ℝ] H) : Prop :=
  LinearMap.IsSymmetric L.toLinearMap ∧
    (∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ) ∧
    (∀ v : H, ⟪v, G v⟫_ℝ ≤ 0)

lemma isGradientFlowOperators_def (L G : H →L[ℝ] H) :
    IsGradientFlowOperators L G =
      (LinearMap.IsSymmetric L.toLinearMap ∧
        (∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ) ∧
        (∀ v : H, ⟪v, G v⟫_ℝ ≤ 0)) := rfl

@[simp, grind =]
lemma isGradientFlowOperators_iff (L G : H →L[ℝ] H) :
    IsGradientFlowOperators L G ↔
      LinearMap.IsSymmetric L.toLinearMap ∧
        (∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ) ∧
        (∀ v : H, ⟪v, G v⟫_ℝ ≤ 0) := Iff.rfl

/-- Symmetry of the linear energy operator extracted from `IsGradientFlowOperators`. -/
theorem IsGradientFlowOperators.isSymmetric {L G : H →L[ℝ] H}
    (hLG : IsGradientFlowOperators L G) : LinearMap.IsSymmetric L.toLinearMap :=
  hLG.1

/-- Nonnegativity of the quadratic form `⟪u, L u⟫_ℝ` extracted from `IsGradientFlowOperators`. -/
theorem IsGradientFlowOperators.inner_nonneg {L G : H →L[ℝ] H}
    (hLG : IsGradientFlowOperators L G) (u : H) : 0 ≤ ⟪u, L u⟫_ℝ :=
  hLG.2.1 u

/-- Dissipativity (`⟪v, G v⟫_ℝ ≤ 0`) of the mobility operator extracted from
`IsGradientFlowOperators`. -/
theorem IsGradientFlowOperators.inner_mobility_nonpos {L G : H →L[ℝ] H}
    (hLG : IsGradientFlowOperators L G) (v : H) : ⟪v, G v⟫_ℝ ≤ 0 :=
  hLG.2.2 v

/-- Nonconserved $L^2$ gradient-flow mobility `G = -ContinuousLinearMap.id ℝ H` satisfies
`IsGradientFlowOperators` whenever `L` is symmetric and nonnegative. -/
theorem isGradientFlowOperators_neg_id {L : H →L[ℝ] H}
    (hL_symm : LinearMap.IsSymmetric L.toLinearMap) (hL_nonneg : ∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ) :
    IsGradientFlowOperators L (-ContinuousLinearMap.id ℝ H) := by
  refine ⟨hL_symm, hL_nonneg, fun v ↦ ?_⟩
  simp only [neg_apply, ContinuousLinearMap.id_apply, inner_neg_right,
    real_inner_self_eq_norm_sq, Left.neg_nonpos_iff]
  exact sq_nonneg ‖v‖

/-- Free-energy functional `(1 / 2) * ⟪φ, L φ⟫_ℝ + E₁ φ` decomposing the total free energy into a
quadratic part governed by `L` and a nonlinear contribution `E₁`. -/
noncomputable def freeEnergy (L : H →L[ℝ] H) (E₁ : H → ℝ) (φ : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪φ, L φ⟫_ℝ + E₁ φ

lemma freeEnergy_def (L : H →L[ℝ] H) (E₁ : H → ℝ) (φ : H) :
    freeEnergy L E₁ φ = (1 / 2 : ℝ) * ⟪φ, L φ⟫_ℝ + E₁ φ := rfl

@[simp, grind =] lemma freeEnergy_zero_left (E₁ : H → ℝ) (φ : H) :
    freeEnergy (0 : H →L[ℝ] H) E₁ φ = E₁ φ := by simp [freeEnergy_def]
@[simp, grind =] lemma freeEnergy_zero_right (L : H →L[ℝ] H) (φ : H) :
    freeEnergy L 0 φ = (1 / 2 : ℝ) * ⟪φ, L φ⟫_ℝ := by simp [freeEnergy_def]
@[simp, grind =] lemma freeEnergy_zero_state (L : H →L[ℝ] H) (E₁ : H → ℝ) :
    freeEnergy L E₁ 0 = E₁ 0 := by simp [freeEnergy_def]

/-- When `L` has a nonnegative quadratic form and `0 < E₁ φ + C₀`, the total free energy is
strictly bounded below by `-C₀`. -/
theorem neg_lt_freeEnergy {L : H →L[ℝ] H} (hL_nonneg : ∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ)
    {E₁ : H → ℝ} {C₀ : ℝ} {φ : H} (hpos : 0 < E₁ φ + C₀) :
    -C₀ < freeEnergy L E₁ φ := by
  rw [freeEnergy_def]; linarith [hL_nonneg φ]

/-- Chemical potential `L φ + U φ` associated with the linear operator `L` and nonlinear
variational derivative `U`. -/
def chemicalPotential (L : H →L[ℝ] H) (U : H → H) (φ : H) : H :=
  L φ + U φ

lemma chemicalPotential_def (L : H →L[ℝ] H) (U : H → H) (φ : H) :
    chemicalPotential L U φ = L φ + U φ := rfl
@[simp, grind =] lemma chemicalPotential_zero_left (U : H → H) (φ : H) :
    chemicalPotential (0 : H →L[ℝ] H) U φ = U φ := by simp [chemicalPotential_def]
@[simp, grind =] lemma chemicalPotential_zero_right (L : H →L[ℝ] H) (φ : H) :
    chemicalPotential L 0 φ = L φ := by simp [chemicalPotential_def]
@[simp, grind =] lemma chemicalPotential_zero_state (L : H →L[ℝ] H) (U : H → H) :
    chemicalPotential L U 0 = U 0 := by simp [chemicalPotential_def]

/-- Within-set time-derivative chain rule for the quadratic energy `(1 / 2) * ⟪φ τ, L (φ τ)⟫_ℝ`
under symmetry of `L`. -/
theorem hasDerivWithinAt_half_inner_symm {L : H →L[ℝ] H}
    (hL : LinearMap.IsSymmetric L.toLinearMap) {φ : ℝ → H} {φ' : H} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' s t) :
    HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * ⟪φ τ, L (φ τ)⟫_ℝ) ⟪L (φ t), φ'⟫_ℝ s t := by
  have hLφ : HasDerivWithinAt (fun τ ↦ L (φ τ)) (L φ') s t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hφ
  have hquad := (hφ.inner ℝ hLφ).const_mul (1 / 2 : ℝ)
  have hsymm : (1 / 2 : ℝ) * (⟪φ t, L φ'⟫_ℝ + ⟪φ', L (φ t)⟫_ℝ) = ⟪L (φ t), φ'⟫_ℝ := by
    have h1 : ⟪L (φ t), φ'⟫_ℝ = ⟪φ t, L φ'⟫_ℝ := hL (φ t) φ'
    have h2 : ⟪φ', L (φ t)⟫_ℝ = ⟪L (φ t), φ'⟫_ℝ := real_inner_comm (L (φ t)) φ'
    linarith
  rwa [hsymm] at hquad

/-- Time-derivative chain rule for the quadratic energy `(1 / 2) * ⟪φ τ, L (φ τ)⟫_ℝ` under
symmetry of `L`. -/
theorem hasDerivAt_half_inner_symm {L : H →L[ℝ] H}
    (hL : LinearMap.IsSymmetric L.toLinearMap) {φ : ℝ → H} {φ' : H} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ⟪φ τ, L (φ τ)⟫_ℝ) ⟪L (φ t), φ'⟫_ℝ t := by
  rw [← hasDerivWithinAt_univ] at hφ ⊢
  exact hasDerivWithinAt_half_inner_symm hL hφ

/-- Within-set time derivative of `freeEnergy L E₁ ∘ φ` along a gradient-flow curve satisfying
`HasDerivWithinAt φ (G (chemicalPotential L U (φ t))) s t`. -/
theorem hasDerivWithinAt_freeEnergy_of_gradientFlow {L G : H →L[ℝ] H}
    (hL : LinearMap.IsSymmetric L.toLinearMap) {E₁ : H → ℝ} {U : H → H}
    {φ : ℝ → H} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ (G (chemicalPotential L U (φ t))) s t)
    (hE₁ : HasDerivWithinAt (E₁ ∘ φ) ⟪U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ s t) :
    HasDerivWithinAt (freeEnergy L E₁ ∘ φ)
      ⟪chemicalPotential L U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ s t := by
  have hquad := hasDerivWithinAt_half_inner_symm hL hφ
  have hsum := hquad.add hE₁
  rw [← inner_add_left, ← chemicalPotential_def] at hsum
  exact hsum

/-- Time derivative of `freeEnergy L E₁ ∘ φ` along a gradient-flow curve satisfying
`HasDerivAt φ (G (chemicalPotential L U (φ t))) t`. -/
theorem hasDerivAt_freeEnergy_of_gradientFlow {L G : H →L[ℝ] H}
    (hL : LinearMap.IsSymmetric L.toLinearMap) {E₁ : H → ℝ} {U : H → H}
    {φ : ℝ → H} {t : ℝ}
    (hφ : HasDerivAt φ (G (chemicalPotential L U (φ t))) t)
    (hE₁ : HasDerivAt (E₁ ∘ φ) ⟪U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ t) :
    HasDerivAt (freeEnergy L E₁ ∘ φ)
      ⟪chemicalPotential L U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ t := by
  rw [← hasDerivWithinAt_univ] at hφ hE₁ ⊢
  exact hasDerivWithinAt_freeEnergy_of_gradientFlow hL hφ hE₁

/-- Instantaneous continuous energy-dissipation inequality: under `IsGradientFlowOperators L G`,
the time derivative of `freeEnergy L E₁ ∘ φ` along a gradient-flow trajectory is nonpositive. -/
theorem freeEnergy_dissipation_nonpos {L G : H →L[ℝ] H}
    (hLG : IsGradientFlowOperators L G) {E₁ : H → ℝ} {U : H → H}
    {φ : ℝ → H} {t : ℝ}
    (hφ : HasDerivAt φ (G (chemicalPotential L U (φ t))) t)
    (hE₁ : HasDerivAt (E₁ ∘ φ) ⟪U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ t) :
    deriv (freeEnergy L E₁ ∘ φ) t ≤ 0 := by
  rw [(hasDerivAt_freeEnergy_of_gradientFlow hLG.isSymmetric hφ hE₁).deriv]
  exact hLG.inner_mobility_nonpos (chemicalPotential L U (φ t))

/-- Monotonic non-increase (`AntitoneOn`) of the total free energy along a gradient-flow trajectory
on any convex time set `s : Set ℝ`. -/
theorem antitoneOn_freeEnergy_of_gradientFlow {L G : H →L[ℝ] H}
    (hLG : IsGradientFlowOperators L G) {E₁ : H → ℝ} {U : H → H}
    {φ : ℝ → H} {s : Set ℝ} (hs : Convex ℝ s)
    (hφ : ∀ t ∈ s, HasDerivWithinAt φ (G (chemicalPotential L U (φ t))) s t)
    (hE₁ : ∀ t ∈ s, HasDerivWithinAt (E₁ ∘ φ)
      ⟪U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ s t) :
    AntitoneOn (freeEnergy L E₁ ∘ φ) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (freeEnergy L E₁ ∘ φ)
      ⟪chemicalPotential L U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ s t :=
    fun t ht ↦ hasDerivWithinAt_freeEnergy_of_gradientFlow hLG.isSymmetric (hφ t ht) (hE₁ t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t _ ↦ hLG.inner_mobility_nonpos (chemicalPotential L U (φ t)))

/-- Global monotonic non-increase (`Antitone`) of the total free energy along a gradient-flow
trajectory defined on all of `ℝ`. -/
theorem antitone_freeEnergy_of_gradientFlow {L G : H →L[ℝ] H}
    (hLG : IsGradientFlowOperators L G) {E₁ : H → ℝ} {U : H → H} {φ : ℝ → H}
    (hφ : ∀ t : ℝ, HasDerivAt φ (G (chemicalPotential L U (φ t))) t)
    (hE₁ : ∀ t : ℝ, HasDerivAt (E₁ ∘ φ)
      ⟪U (φ t), G (chemicalPotential L U (φ t))⟫_ℝ t) :
    Antitone (freeEnergy L E₁ ∘ φ) := by
  rw [← antitoneOn_univ]
  exact antitoneOn_freeEnergy_of_gradientFlow hLG convex_univ
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (fun t _ ↦ (hE₁ t).hasDerivWithinAt)

end GradientFlowOperators

section ConservedMobility
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Negative-Gram mobility `G = -(ContinuousLinearMap.adjoint B).comp B` (modeling conserved
diffusive mobilities such as $-\nabla^* \nabla$) satisfies `IsGradientFlowOperators` whenever `L` is
symmetric and nonnegative. -/
theorem isGradientFlowOperators_neg_adjoint_comp {L : H →L[ℝ] H}
    (hL_symm : LinearMap.IsSymmetric L.toLinearMap) (hL_nonneg : ∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ)
    (B : H →L[ℝ] K) :
    IsGradientFlowOperators L (-(ContinuousLinearMap.adjoint B).comp B) := by
  refine ⟨hL_symm, hL_nonneg, fun v ↦ ?_⟩
  rw [neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, Left.neg_nonpos_iff]
  exact sq_nonneg ‖B v‖

end ConservedMobility

/-! ### Continuous SAV Reformulation and Trajectory Equivalence -/

section SAVScalarBasic
variable {H : Type*}

/-- Scalar auxiliary variable `Real.sqrt (E₁ φ + C₀)` associated with a nonlinear energy functional
`E₁` and shift constant `C₀`. -/
noncomputable def savScalar (E₁ : H → ℝ) (C₀ : ℝ) (φ : H) : ℝ :=
  Real.sqrt (E₁ φ + C₀)

lemma savScalar_def (E₁ : H → ℝ) (C₀ : ℝ) (φ : H) :
    savScalar E₁ C₀ φ = Real.sqrt (E₁ φ + C₀) := rfl

@[simp]
lemma savScalar_nonneg (E₁ : H → ℝ) (C₀ : ℝ) (φ : H) :
    0 ≤ savScalar E₁ C₀ φ :=
  Real.sqrt_nonneg (E₁ φ + C₀)

@[simp, grind =]
lemma savScalar_pos_iff (E₁ : H → ℝ) (C₀ : ℝ) (φ : H) :
    0 < savScalar E₁ C₀ φ ↔ 0 < E₁ φ + C₀ :=
  Real.sqrt_pos

/-- Strict positivity of `savScalar E₁ C₀ φ` under the SAV shift condition `0 < E₁ φ + C₀`. -/
theorem savScalar_pos {E₁ : H → ℝ} {C₀ : ℝ} {φ : H} (hpos : 0 < E₁ φ + C₀) :
    0 < savScalar E₁ C₀ φ :=
  Real.sqrt_pos.2 hpos

lemma savScalar_ne_zero {E₁ : H → ℝ} {C₀ : ℝ} {φ : H} (hpos : 0 < E₁ φ + C₀) :
    savScalar E₁ C₀ φ ≠ 0 :=
  (savScalar_pos hpos).ne'

/-- Exact quadratic recovery `(savScalar E₁ C₀ φ) ^ 2 = E₁ φ + C₀` whenever `0 ≤ E₁ φ + C₀`. -/
theorem savScalar_sq {E₁ : H → ℝ} {C₀ : ℝ} {φ : H} (hnn : 0 ≤ E₁ φ + C₀) :
    savScalar E₁ C₀ φ ^ 2 = E₁ φ + C₀ :=
  Real.sq_sqrt hnn

end SAVScalarBasic

section SAVDirectionModule
variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- Normalized SAV nonlinear direction `(Real.sqrt (E₁ φ + C₀))⁻¹ • U φ`. -/
noncomputable def savDirection (E₁ : H → ℝ) (U : H → H) (C₀ : ℝ) (φ : H) : H :=
  (Real.sqrt (E₁ φ + C₀))⁻¹ • U φ

lemma savDirection_def (E₁ : H → ℝ) (U : H → H) (C₀ : ℝ) (φ : H) :
    savDirection E₁ U C₀ φ = (Real.sqrt (E₁ φ + C₀))⁻¹ • U φ := rfl

lemma savDirection_eq_inv_savScalar_smul (E₁ : H → ℝ) (U : H → H) (C₀ : ℝ) (φ : H) :
    savDirection E₁ U C₀ φ = (savScalar E₁ C₀ φ)⁻¹ • U φ := rfl

@[simp, grind =]
lemma savDirection_zero_right (E₁ : H → ℝ) (C₀ : ℝ) (φ : H) :
    savDirection E₁ (0 : H → H) C₀ φ = 0 := by
  simp [savDirection_def]

/-- Scaling `savDirection E₁ U C₀ φ` by `savScalar E₁ C₀ φ` recovers `U φ` whenever
`0 < E₁ φ + C₀`. -/
theorem savScalar_smul_savDirection {E₁ : H → ℝ} (U : H → H) {C₀ : ℝ} {φ : H}
    (hpos : 0 < E₁ φ + C₀) :
    savScalar E₁ C₀ φ • savDirection E₁ U C₀ φ = U φ := by
  rw [savDirection_eq_inv_savScalar_smul, smul_smul, mul_inv_cancel₀ (savScalar_ne_zero hpos),
    one_smul]

end SAVDirectionModule

section SAVContinuousEquivalence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous SAV chemical-potential identity: under `0 < E₁ φ + C₀`,
`L φ + savScalar E₁ C₀ φ • savDirection E₁ U C₀ φ` equals `chemicalPotential L U φ`. -/
theorem chemicalPotential_eq_add_savScalar_smul (L : H →L[ℝ] H) {E₁ : H → ℝ} (U : H → H)
    {C₀ : ℝ} {φ : H} (hpos : 0 < E₁ φ + C₀) :
    L φ + savScalar E₁ C₀ φ • savDirection E₁ U C₀ φ = chemicalPotential L U φ := by
  rw [savScalar_smul_savDirection U hpos, chemicalPotential_def]

/-- Within-set chain rule for the scalar auxiliary variable along a curve `φ : ℝ → H`:
when `0 < E₁ (φ t) + C₀` and `E₁ ∘ φ` has within-set derivative `⟪U (φ t), φ'⟫_ℝ`,
`savScalar E₁ C₀ ∘ φ` has within-set derivative `(1 / 2) * ⟪savDirection E₁ U C₀ (φ t), φ'⟫_ℝ`. -/
theorem hasDerivWithinAt_savScalar {E₁ : H → ℝ} {U : H → H} {C₀ : ℝ}
    {φ : ℝ → H} {φ' : H} {s : Set ℝ} {t : ℝ}
    (hpos : 0 < E₁ (φ t) + C₀)
    (hE₁ : HasDerivWithinAt (E₁ ∘ φ) ⟪U (φ t), φ'⟫_ℝ s t) :
    HasDerivWithinAt (savScalar E₁ C₀ ∘ φ)
      ((1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ'⟫_ℝ) s t := by
  have hsqrt : HasDerivWithinAt (fun τ ↦ Real.sqrt ((E₁ ∘ φ) τ + C₀))
      (⟪U (φ t), φ'⟫_ℝ / (2 * Real.sqrt ((E₁ ∘ φ) t + C₀))) s t :=
    (hE₁.add_const C₀).sqrt hpos.ne'
  have hval : ⟪U (φ t), φ'⟫_ℝ / (2 * Real.sqrt ((E₁ ∘ φ) t + C₀)) =
      (1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ'⟫_ℝ := by
    rw [savDirection_def, real_inner_smul_left]
    simp only [Function.comp_apply]
    ring
  rw [hval] at hsqrt
  exact hsqrt

/-- Time-derivative chain rule for `savScalar E₁ C₀ ∘ φ` along a curve `φ : ℝ → H` when
`0 < E₁ (φ t) + C₀`. -/
theorem hasDerivAt_savScalar {E₁ : H → ℝ} {U : H → H} {C₀ : ℝ}
    {φ : ℝ → H} {φ' : H} {t : ℝ}
    (hpos : 0 < E₁ (φ t) + C₀)
    (hE₁ : HasDerivAt (E₁ ∘ φ) ⟪U (φ t), φ'⟫_ℝ t) :
    HasDerivAt (savScalar E₁ C₀ ∘ φ)
      ((1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ'⟫_ℝ) t := by
  rw [← hasDerivWithinAt_univ] at hE₁ ⊢
  exact hasDerivWithinAt_savScalar hpos hE₁

private lemma isConst_of_hasDerivWithinAt_zero {g : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hg : ∀ t ∈ s, HasDerivWithinAt g 0 s t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g t = g t₀ := by
  have hcont : ContinuousOn g s := fun τ hτ ↦ (hg τ hτ).continuousWithinAt
  have hint : ∀ τ ∈ interior s, HasDerivWithinAt g 0 (interior s) τ :=
    fun τ hτ ↦ (hg τ (interior_subset hτ)).mono interior_subset
  have hmono : MonotoneOn g s :=
    monotoneOn_of_hasDerivWithinAt_nonneg hs hcont hint (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn g s :=
    antitoneOn_of_hasDerivWithinAt_nonpos hs hcont hint (fun _ _ ↦ le_rfl)
  rcases le_total t₀ t with hle | hge
  · exact le_antisymm (hanti ht₀ ht hle) (hmono ht₀ ht hle)
  · exact le_antisymm (hmono ht ht₀ hge) (hanti ht ht₀ hge)

/-- Continuous SAV invariance on a convex time set `s`: any scalar trajectory `r : ℝ → ℝ` solving
the SAV scalar ODE `r'(t) = (1 / 2) * ⟪savDirection E₁ U C₀ (φ t), φ' t⟫_ℝ` on `s` with consistent
initial value `r t₀ = savScalar E₁ C₀ (φ t₀)` coincides identically with `savScalar E₁ C₀ (φ t)`
for all `t ∈ s`. -/
theorem eq_savScalar_of_hasDerivWithinAt {E₁ : H → ℝ} {U : H → H} {C₀ : ℝ}
    {φ φ' : ℝ → H} {r : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (hpos : ∀ t ∈ s, 0 < E₁ (φ t) + C₀)
    (hE₁ : ∀ t ∈ s, HasDerivWithinAt (E₁ ∘ φ) ⟪U (φ t), φ' t⟫_ℝ s t)
    (hr : ∀ t ∈ s, HasDerivWithinAt r
      ((1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ' t⟫_ℝ) s t)
    (hr₀ : r t₀ = savScalar E₁ C₀ (φ t₀)) :
    ∀ t ∈ s, r t = savScalar E₁ C₀ (φ t) := by
  intro t ht
  have hdiff : ∀ τ ∈ s, HasDerivWithinAt (fun u ↦ r u - savScalar E₁ C₀ (φ u)) 0 s τ := by
    intro τ hτ
    have hsav := hasDerivWithinAt_savScalar (hpos τ hτ) (hE₁ τ hτ)
    have hsub := (hr τ hτ).fun_sub hsav
    rwa [sub_self] at hsub
  have heq := isConst_of_hasDerivWithinAt_zero hs hdiff ht₀ ht
  linarith

/-- Global continuous SAV invariance on `ℝ`: any scalar trajectory `r : ℝ → ℝ` solving the SAV
scalar ODE everywhere on `ℝ` with `r t₀ = savScalar E₁ C₀ (φ t₀)` satisfies
`r t = savScalar E₁ C₀ (φ t)` for all `t : ℝ`. -/
theorem eq_savScalar_of_hasDerivAt {E₁ : H → ℝ} {U : H → H} {C₀ : ℝ}
    {φ φ' : ℝ → H} {r : ℝ → ℝ} {t₀ : ℝ}
    (hpos : ∀ t : ℝ, 0 < E₁ (φ t) + C₀)
    (hE₁ : ∀ t : ℝ, HasDerivAt (E₁ ∘ φ) ⟪U (φ t), φ' t⟫_ℝ t)
    (hr : ∀ t : ℝ, HasDerivAt r ((1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ' t⟫_ℝ) t)
    (hr₀ : r t₀ = savScalar E₁ C₀ (φ t₀)) :
    ∀ t : ℝ, r t = savScalar E₁ C₀ (φ t) := by
  intro t
  exact eq_savScalar_of_hasDerivWithinAt convex_univ (Set.mem_univ t₀)
    (fun τ _ ↦ hpos τ) (fun τ _ ↦ (hE₁ τ).hasDerivWithinAt)
    (fun τ _ ↦ (hr τ).hasDerivWithinAt) hr₀ t (Set.mem_univ t)

/-- Exact trajectory equivalence between the continuous SAV system and the original gradient flow
on any convex time set `s : Set ℝ` under consistent initialization `r t₀ = savScalar E₁ C₀ (φ t₀)`
and positivity `0 < E₁ (φ t) + C₀`. -/
theorem continuousSAV_iff_gradientFlow_within (L G : H →L[ℝ] H) {E₁ : H → ℝ} (U : H → H)
    {C₀ : ℝ} {φ φ' : ℝ → H} {r : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : Convex ℝ s) (ht₀ : t₀ ∈ s)
    (hpos : ∀ t ∈ s, 0 < E₁ (φ t) + C₀)
    (hE₁ : ∀ t ∈ s, HasDerivWithinAt (E₁ ∘ φ) ⟪U (φ t), φ' t⟫_ℝ s t)
    (hr₀ : r t₀ = savScalar E₁ C₀ (φ t₀)) :
    (∀ t ∈ s,
      HasDerivWithinAt φ (φ' t) s t ∧
      φ' t = G (L (φ t) + r t • savDirection E₁ U C₀ (φ t)) ∧
      HasDerivWithinAt r ((1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ' t⟫_ℝ) s t) ↔
    (∀ t ∈ s,
      HasDerivWithinAt φ (φ' t) s t ∧
      φ' t = G (chemicalPotential L U (φ t)) ∧
      r t = savScalar E₁ C₀ (φ t)) := by
  constructor
  · intro hsav
    have hr_eq : ∀ t ∈ s, r t = savScalar E₁ C₀ (φ t) :=
      eq_savScalar_of_hasDerivWithinAt hs ht₀ hpos hE₁ (fun t ht ↦ (hsav t ht).2.2) hr₀
    intro t ht
    obtain ⟨hφ_t, hμ_t, _⟩ := hsav t ht
    refine ⟨hφ_t, ?_, hr_eq t ht⟩
    rw [hμ_t, hr_eq t ht, chemicalPotential_eq_add_savScalar_smul L U (hpos t ht)]
  · intro hgf t ht
    obtain ⟨hφ_t, hμ_t, hr_t⟩ := hgf t ht
    refine ⟨hφ_t, ?_, ?_⟩
    · rw [hr_t, chemicalPotential_eq_add_savScalar_smul L U (hpos t ht), hμ_t]
    · have hsav_deriv := hasDerivWithinAt_savScalar (hpos t ht) (hE₁ t ht)
      exact hsav_deriv.congr (fun τ hτ ↦ (hgf τ hτ).2.2) hr_t

/-- Global trajectory equivalence on `ℝ` between the continuous SAV system and the original
gradient flow under consistent initialization `r t₀ = savScalar E₁ C₀ (φ t₀)`. -/
theorem continuousSAV_iff_gradientFlow (L G : H →L[ℝ] H) {E₁ : H → ℝ} (U : H → H)
    {C₀ : ℝ} {φ φ' : ℝ → H} {r : ℝ → ℝ} {t₀ : ℝ}
    (hpos : ∀ t : ℝ, 0 < E₁ (φ t) + C₀)
    (hE₁ : ∀ t : ℝ, HasDerivAt (E₁ ∘ φ) ⟪U (φ t), φ' t⟫_ℝ t)
    (hr₀ : r t₀ = savScalar E₁ C₀ (φ t₀)) :
    (∀ t : ℝ,
      HasDerivAt φ (φ' t) t ∧
      φ' t = G (L (φ t) + r t • savDirection E₁ U C₀ (φ t)) ∧
      HasDerivAt r ((1 / 2 : ℝ) * ⟪savDirection E₁ U C₀ (φ t), φ' t⟫_ℝ) t) ↔
    (∀ t : ℝ,
      HasDerivAt φ (φ' t) t ∧
      φ' t = G (chemicalPotential L U (φ t)) ∧
      r t = savScalar E₁ C₀ (φ t)) := by
  have hiff := continuousSAV_iff_gradientFlow_within L G U convex_univ (Set.mem_univ t₀)
    (fun t _ ↦ hpos t) (fun t _ ↦ (hE₁ t).hasDerivWithinAt) hr₀
  simpa only [Set.mem_univ, forall_true_left, hasDerivWithinAt_univ] using hiff

end SAVContinuousEquivalence

/-! ### Crank–Nicolson Midpoint, Extrapolation, and Classical SAV-CN Scheme -/

section CNMidpoint
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Crank–Nicolson midpoint average `(1 / 2) • (u + v)` of two states `u, v : E`. -/
noncomputable def cnMidpoint (u v : E) : E :=
  (1 / 2 : ℝ) • (u + v)

lemma cnMidpoint_def (u v : E) :
    cnMidpoint u v = (1 / 2 : ℝ) • (u + v) := rfl

/-- `cnMidpoint u v` coincides with the $\theta$-method average `thetaWeight 0 u v` at `θ = 0`. -/
theorem cnMidpoint_eq_thetaWeight_zero (u v : E) :
    cnMidpoint u v = thetaWeight 0 u v :=
  (thetaWeight_zero u v).symm

@[simp, grind =] lemma cnMidpoint_self (u : E) : cnMidpoint u u = u := by
  rw [cnMidpoint_eq_thetaWeight_zero, thetaWeight_self]
@[simp, grind =] lemma cnMidpoint_zero_left (v : E) : cnMidpoint 0 v = (1 / 2 : ℝ) • v := by
  rw [cnMidpoint_def, zero_add]
@[simp, grind =] lemma cnMidpoint_zero_right (u : E) : cnMidpoint u 0 = (1 / 2 : ℝ) • u := by
  rw [cnMidpoint_def, add_zero]
lemma cnMidpoint_comm (u v : E) : cnMidpoint u v = cnMidpoint v u := by
  rw [cnMidpoint_def, cnMidpoint_def, add_comm]
lemma cnMidpoint_add (u₁ u₂ v₁ v₂ : E) :
    cnMidpoint (u₁ + u₂) (v₁ + v₂) = cnMidpoint u₁ v₁ + cnMidpoint u₂ v₂ := by
  rw [cnMidpoint_eq_thetaWeight_zero, cnMidpoint_eq_thetaWeight_zero,
    cnMidpoint_eq_thetaWeight_zero, thetaWeight_add]
lemma cnMidpoint_smul (c : ℝ) (u v : E) :
    cnMidpoint (c • u) (c • v) = c • cnMidpoint u v := by
  rw [cnMidpoint_eq_thetaWeight_zero, cnMidpoint_eq_thetaWeight_zero, thetaWeight_smul]

/-- Any `ℝ`-linear map commutes with `cnMidpoint`. -/
lemma map_cnMidpoint {E' F : Type*} [AddCommMonoid E'] [Module ℝ E']
    [FunLike F E E'] [LinearMapClass F ℝ E E'] (f : F) (u v : E) :
    f (cnMidpoint u v) = cnMidpoint (f u) (f v) := by
  rw [cnMidpoint_eq_thetaWeight_zero, cnMidpoint_eq_thetaWeight_zero, map_thetaWeight]

end CNMidpoint

section CNExtrapolate
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Second-order explicit Adams–Bashforth midpoint extrapolation `(3 / 2) • uCurr - (1 / 2) • uPrev`
from two consecutive states `uPrev, uCurr : E`. -/
noncomputable def cnExtrapolate (uPrev uCurr : E) : E :=
  (3 / 2 : ℝ) • uCurr - (1 / 2 : ℝ) • uPrev

lemma cnExtrapolate_def (uPrev uCurr : E) :
    cnExtrapolate uPrev uCurr = (3 / 2 : ℝ) • uCurr - (1 / 2 : ℝ) • uPrev := rfl
@[simp, grind =] lemma cnExtrapolate_self (u : E) : cnExtrapolate u u = u := by
  rw [cnExtrapolate_def, ← sub_smul]; norm_num
@[simp, grind =] lemma cnExtrapolate_zero_left (uCurr : E) :
    cnExtrapolate 0 uCurr = (3 / 2 : ℝ) • uCurr := by simp [cnExtrapolate_def]
@[simp, grind =] lemma cnExtrapolate_zero_right (uPrev : E) :
    cnExtrapolate uPrev 0 = -((1 / 2 : ℝ) • uPrev) := by simp [cnExtrapolate_def]

/-- Increment decomposition `cnExtrapolate uPrev uCurr = uCurr + (1 / 2) • (uCurr - uPrev)`. -/
theorem cnExtrapolate_eq_add_half_sub (uPrev uCurr : E) :
    cnExtrapolate uPrev uCurr = uCurr + (1 / 2 : ℝ) • (uCurr - uPrev) := by
  have h32 : (3 / 2 : ℝ) • uCurr = (1 : ℝ) • uCurr + (1 / 2 : ℝ) • uCurr := by
    rw [← add_smul]
    norm_num
  rw [one_smul] at h32
  rw [cnExtrapolate_def, h32, add_sub_assoc, ← smul_sub]

end CNExtrapolate

section ClassicalSAVCN
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single time-step relation of the classical Crank–Nicolson SAV (`SAV-CN`) scheme advancing
`(φ₀, r₀)` to `(φ₁, μHalf, r₁)` with time step `dt` and explicit nonlinear direction `b : H`. -/
def IsClassicalSAVCNStep (L G : H →L[ℝ] H) (dt : ℝ) (b φ₀ : H) (r₀ : ℝ)
    (φ₁ μHalf : H) (r₁ : ℝ) : Prop :=
  dt⁻¹ • (φ₁ - φ₀) = G μHalf ∧
    μHalf = L (cnMidpoint φ₀ φ₁) + cnMidpoint r₀ r₁ • b ∧
    dt⁻¹ * (r₁ - r₀) = (1 / 2 : ℝ) * ⟪b, dt⁻¹ • (φ₁ - φ₀)⟫_ℝ

lemma isClassicalSAVCNStep_def (L G : H →L[ℝ] H) (dt : ℝ) (b φ₀ : H) (r₀ : ℝ)
    (φ₁ μHalf : H) (r₁ : ℝ) :
    IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁ =
      (dt⁻¹ • (φ₁ - φ₀) = G μHalf ∧
        μHalf = L (cnMidpoint φ₀ φ₁) + cnMidpoint r₀ r₁ • b ∧
        dt⁻¹ * (r₁ - r₀) = (1 / 2 : ℝ) * ⟪b, dt⁻¹ • (φ₁ - φ₀)⟫_ℝ) := rfl

@[simp, grind =]
lemma isClassicalSAVCNStep_iff (L G : H →L[ℝ] H) (dt : ℝ) (b φ₀ : H) (r₀ : ℝ)
    (φ₁ μHalf : H) (r₁ : ℝ) :
    IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁ ↔
      dt⁻¹ • (φ₁ - φ₀) = G μHalf ∧
        μHalf = L (cnMidpoint φ₀ φ₁) + cnMidpoint r₀ r₁ • b ∧
        dt⁻¹ * (r₁ - r₀) = (1 / 2 : ℝ) * ⟪b, dt⁻¹ • (φ₁ - φ₀)⟫_ℝ := Iff.rfl

/-- Cleared-denominator characterization of `IsClassicalSAVCNStep` for any nonzero time step
`dt ≠ 0`. -/
theorem isClassicalSAVCNStep_iff_cleared {L G : H →L[ℝ] H} {dt : ℝ} (hdt : dt ≠ 0)
    (b φ₀ : H) (r₀ : ℝ) (φ₁ μHalf : H) (r₁ : ℝ) :
    IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁ ↔
      φ₁ - φ₀ = dt • G μHalf ∧
        μHalf = L (cnMidpoint φ₀ φ₁) + cnMidpoint r₀ r₁ • b ∧
        r₁ - r₀ = (1 / 2 : ℝ) * ⟪b, φ₁ - φ₀⟫_ℝ := by
  rw [isClassicalSAVCNStep_iff, real_inner_smul_right]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · constructor
    · intro h
      calc φ₁ - φ₀ = (dt * dt⁻¹) • (φ₁ - φ₀) := by rw [mul_inv_cancel₀ hdt, one_smul]
        _ = dt • (dt⁻¹ • (φ₁ - φ₀)) := mul_smul dt dt⁻¹ (φ₁ - φ₀)
        _ = dt • G μHalf := by rw [h]
    · intro h
      rw [h, smul_smul, inv_mul_cancel₀ hdt, one_smul]
  · have hinv : dt⁻¹ ≠ 0 := inv_ne_zero hdt
    constructor
    · intro h
      apply mul_left_cancel₀ hinv
      linarith
    · intro h
      rw [h]
      ring

/-- Discrete modified SAV energy `(1 / 2) * ⟪φ, L φ⟫_ℝ + r ^ 2 - C₀` associated with a state `φ`
and scalar auxiliary variable `r`. -/
noncomputable def savModifiedEnergy (L : H →L[ℝ] H) (C₀ : ℝ) (φ : H) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪φ, L φ⟫_ℝ + r ^ 2 - C₀

lemma savModifiedEnergy_def (L : H →L[ℝ] H) (C₀ : ℝ) (φ : H) (r : ℝ) :
    savModifiedEnergy L C₀ φ r = (1 / 2 : ℝ) * ⟪φ, L φ⟫_ℝ + r ^ 2 - C₀ := rfl

@[simp, grind =] lemma savModifiedEnergy_zero_left (C₀ : ℝ) (φ : H) (r : ℝ) :
    savModifiedEnergy (0 : H →L[ℝ] H) C₀ φ r = r ^ 2 - C₀ := by simp [savModifiedEnergy_def]
@[simp, grind =] lemma savModifiedEnergy_zero_state (L : H →L[ℝ] H) (C₀ r : ℝ) :
    savModifiedEnergy L C₀ 0 r = r ^ 2 - C₀ := by simp [savModifiedEnergy_def]

/-- Consistency of the discrete modified SAV energy with the exact free energy: when
`0 ≤ E₁ φ + C₀`, evaluating `savModifiedEnergy` at `r = savScalar E₁ C₀ φ` recovers
`freeEnergy L E₁ φ`. -/
theorem savModifiedEnergy_savScalar_eq_freeEnergy (L : H →L[ℝ] H) {E₁ : H → ℝ} {C₀ : ℝ}
    {φ : H} (hnn : 0 ≤ E₁ φ + C₀) :
    savModifiedEnergy L C₀ φ (savScalar E₁ C₀ φ) = freeEnergy L E₁ φ := by
  rw [savModifiedEnergy_def, savScalar_sq hnn, freeEnergy_def]
  ring

/-- Uniform lower bound `-C₀ ≤ savModifiedEnergy L C₀ φ r` whenever `L` has a nonnegative quadratic
form. -/
theorem neg_le_savModifiedEnergy {L : H →L[ℝ] H} (hL_nonneg : ∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ)
    (C₀ : ℝ) (φ : H) (r : ℝ) :
    -C₀ ≤ savModifiedEnergy L C₀ φ r := by
  rw [savModifiedEnergy_def]
  nlinarith [hL_nonneg φ, sq_nonneg r]

/-- Exact Crank–Nicolson quadratic difference identity for a symmetric continuous linear operator
`L`: `⟪φ₁ - φ₀, L (cnMidpoint φ₀ φ₁)⟫_ℝ = (1 / 2) * (⟪φ₁, L φ₁⟫_ℝ - ⟪φ₀, L φ₀⟫_ℝ)`. -/
theorem inner_sub_map_cnMidpoint_symm {L : H →L[ℝ] H}
    (hL : LinearMap.IsSymmetric L.toLinearMap) (φ₀ φ₁ : H) :
    ⟪φ₁ - φ₀, L (cnMidpoint φ₀ φ₁)⟫_ℝ = (1 / 2 : ℝ) * (⟪φ₁, L φ₁⟫_ℝ - ⟪φ₀, L φ₀⟫_ℝ) := by
  rw [cnMidpoint_def, map_smul, map_add, real_inner_smul_right, inner_add_right,
    inner_sub_left, inner_sub_left]
  have hcross : ⟪φ₁, L φ₀⟫_ℝ = ⟪φ₀, L φ₁⟫_ℝ := by
    rw [real_inner_comm (L φ₀) φ₁]
    exact hL φ₀ φ₁
  linarith

/-- Exact discrete SAV-CN energy law: for any `dt ≠ 0` and symmetric `L`, every solution of
`IsClassicalSAVCNStep` satisfies
`savModifiedEnergy L C₀ φ₁ r₁ - savModifiedEnergy L C₀ φ₀ r₀ = dt * ⟪μHalf, G μHalf⟫_ℝ`. -/
theorem savModifiedEnergy_sub_eq {L G : H →L[ℝ] H} {dt : ℝ} (hdt : dt ≠ 0)
    (hL : LinearMap.IsSymmetric L.toLinearMap) (C₀ : ℝ) {b φ₀ : H} {r₀ : ℝ}
    {φ₁ μHalf : H} {r₁ : ℝ}
    (hstep : IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁) :
    savModifiedEnergy L C₀ φ₁ r₁ - savModifiedEnergy L C₀ φ₀ r₀ = dt * ⟪μHalf, G μHalf⟫_ℝ := by
  obtain ⟨hφ, hμ, hr⟩ := (isClassicalSAVCNStep_iff_cleared hdt b φ₀ r₀ φ₁ μHalf r₁).1 hstep
  have hlhs : ⟪φ₁ - φ₀, μHalf⟫_ℝ = dt * ⟪μHalf, G μHalf⟫_ℝ := by
    rw [hφ, real_inner_smul_left, real_inner_comm (G μHalf) μHalf]
  have hrhs : ⟪φ₁ - φ₀, μHalf⟫_ℝ =
      savModifiedEnergy L C₀ φ₁ r₁ - savModifiedEnergy L C₀ φ₀ r₀ := by
    rw [hμ, inner_add_right, inner_sub_map_cnMidpoint_symm hL, real_inner_smul_right,
      real_inner_comm b (φ₁ - φ₀)]
    have hscalar : cnMidpoint r₀ r₁ * ⟪b, φ₁ - φ₀⟫_ℝ = r₁ ^ 2 - r₀ ^ 2 := by
      have hb : ⟪b, φ₁ - φ₀⟫_ℝ = 2 * (r₁ - r₀) := by linarith
      rw [hb, cnMidpoint_def, smul_eq_mul]
      ring
    rw [hscalar, savModifiedEnergy_def, savModifiedEnergy_def]
    ring
  linarith

/-- Unconditional discrete modified energy stability of the classical SAV-CN scheme: for every
`0 < dt` and operator pair satisfying `IsGradientFlowOperators L G`, the modified SAV energy does
not increase across any step. -/
theorem savModifiedEnergy_le {L G : H →L[ℝ] H} (hLG : IsGradientFlowOperators L G)
    {dt : ℝ} (hdt : 0 < dt) (C₀ : ℝ) {b φ₀ : H} {r₀ : ℝ} {φ₁ μHalf : H} {r₁ : ℝ}
    (hstep : IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁) :
    savModifiedEnergy L C₀ φ₁ r₁ ≤ savModifiedEnergy L C₀ φ₀ r₀ := by
  have hdiff := savModifiedEnergy_sub_eq hdt.ne' hLG.isSymmetric C₀ hstep
  have hdiss : dt * ⟪μHalf, G μHalf⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdt.le (hLG.inner_mobility_nonpos μHalf)
  linarith

private lemma apply_eq_zero_of_inner_eq_zero_symm_nonneg {L : H →L[ℝ] H}
    (hL_symm : LinearMap.IsSymmetric L.toLinearMap) (hL_nonneg : ∀ u : H, 0 ≤ ⟪u, L u⟫_ℝ)
    {u : H} (hu : ⟪u, L u⟫_ℝ = 0) : L u = 0 := by
  set a : ℝ := ‖L u‖ ^ 2
  set c : ℝ := ⟪L u, L (L u)⟫_ℝ
  have hc : 0 ≤ c := hL_nonneg (L u)
  have hc1 : 0 < c + 1 := by linarith
  let t : ℝ := -a / (c + 1)
  have hquad : 0 ≤ ⟪u + t • L u, L (u + t • L u)⟫_ℝ := hL_nonneg (u + t • L u)
  have hexp : ⟪u + t • L u, L (u + t • L u)⟫_ℝ = 2 * t * a + t ^ 2 * c := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have hsym : ⟪u, L (L u)⟫_ℝ = a := by
      have h1 : ⟪L u, L u⟫_ℝ = ⟪u, L (L u)⟫_ℝ := hL_symm u (L u)
      rw [← h1, real_inner_self_eq_norm_sq]
    have hself : ⟪L u, L u⟫_ℝ = a := real_inner_self_eq_norm_sq (L u)
    rw [hu, hsym, hself]
    ring
  rw [hexp] at hquad
  have hcomb : (c + 1) ^ 2 * (2 * t * a + t ^ 2 * c) = -(a ^ 2 * (c + 2)) := by
    dsimp only [t]
    field_simp [hc1.ne']
    ring
  have hnonneg : 0 ≤ -(a ^ 2 * (c + 2)) := by
    rw [← hcomb]
    exact mul_nonneg (sq_nonneg (c + 1)) hquad
  have hc2 : 0 < c + 2 := by linarith
  have ha2 : a ^ 2 ≤ 0 := by nlinarith
  have ha0 : a = 0 := sq_eq_zero_iff.1 (le_antisymm ha2 (sq_nonneg a))
  have hnorm0 : ‖L u‖ = 0 := sq_eq_zero_iff.1 ha0
  exact norm_eq_zero.1 hnorm0

/-- Uniqueness of the classical SAV-CN step on any real inner product space: under
`IsGradientFlowOperators L G` and `0 < dt`, at most one triple `(φ₁, μHalf, r₁)` can satisfy
`IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁`. -/
theorem IsClassicalSAVCNStep.unique {L G : H →L[ℝ] H} (hLG : IsGradientFlowOperators L G)
    {dt : ℝ} (hdt : 0 < dt) {b φ₀ : H} {r₀ : ℝ}
    {φ₁ μHalf : H} {r₁ : ℝ} {φ₁' μHalf' : H} {r₁' : ℝ}
    (h₁ : IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁ μHalf r₁)
    (h₂ : IsClassicalSAVCNStep L G dt b φ₀ r₀ φ₁' μHalf' r₁') :
    φ₁ = φ₁' ∧ μHalf = μHalf' ∧ r₁ = r₁' := by
  obtain ⟨hφ₁, hμ₁, hr₁⟩ := (isClassicalSAVCNStep_iff_cleared hdt.ne' b φ₀ r₀ φ₁ μHalf r₁).1 h₁
  obtain ⟨hφ₂, hμ₂, hr₂⟩ :=
    (isClassicalSAVCNStep_iff_cleared hdt.ne' b φ₀ r₀ φ₁' μHalf' r₁').1 h₂
  set δφ : H := φ₁ - φ₁'
  set δμ : H := μHalf - μHalf'
  set δr : ℝ := r₁ - r₁'
  have hδφ : δφ = dt • G δμ := by
    have hsub : (φ₁ - φ₀) - (φ₁' - φ₀) = dt • G μHalf - dt • G μHalf' := by
      rw [hφ₁, hφ₂]
    simpa only [δφ, δμ, sub_sub_sub_cancel_right, ← smul_sub, ← map_sub] using hsub
  have hδr : δr = (1 / 2 : ℝ) * ⟪b, δφ⟫_ℝ := by
    have hsub : (r₁ - r₀) - (r₁' - r₀) =
        (1 / 2 : ℝ) * ⟪b, φ₁ - φ₀⟫_ℝ - (1 / 2 : ℝ) * ⟪b, φ₁' - φ₀⟫_ℝ := by
      rw [hr₁, hr₂]
    rw [sub_sub_sub_cancel_right, ← mul_sub, ← inner_sub_right,
      sub_sub_sub_cancel_right] at hsub
    exact hsub
  have hδμ : δμ = (1 / 2 : ℝ) • L δφ + ((1 / 2 : ℝ) * δr) • b := by
    rw [ show δμ = μHalf - μHalf' from rfl, hμ₁, hμ₂, cnMidpoint_def, cnMidpoint_def,
      cnMidpoint_def, cnMidpoint_def, map_smul, map_smul, map_add, map_add, smul_eq_mul,
      smul_eq_mul]
    have hLdiff : (1 / 2 : ℝ) • (L φ₀ + L φ₁) - (1 / 2 : ℝ) • (L φ₀ + L φ₁') =
        (1 / 2 : ℝ) • L δφ := by
      rw [← smul_sub, add_sub_add_left_eq_sub, ← map_sub]
    have hbdiff : ((1 / 2 : ℝ) * (r₀ + r₁)) • b - ((1 / 2 : ℝ) * (r₀ + r₁')) • b =
        ((1 / 2 : ℝ) * δr) • b := by
      rw [← sub_smul]
      congr 1
      dsimp only [δr]
      ring
    rw [add_sub_add_comm, hLdiff, hbdiff]
  have hle : ⟪δφ, δμ⟫_ℝ ≤ 0 := by
    rw [hδφ, real_inner_smul_left, real_inner_comm δμ (G δμ)]
    exact mul_nonpos_of_nonneg_of_nonpos hdt.le (hLG.inner_mobility_nonpos δμ)
  have hge_eq : ⟪δφ, δμ⟫_ℝ = (1 / 2 : ℝ) * ⟪δφ, L δφ⟫_ℝ + δr ^ 2 := by
    rw [hδμ, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm b δφ]
    have hb : ⟪b, δφ⟫_ℝ = 2 * δr := by linarith
    rw [hb]
    ring
  have hL_nn : 0 ≤ ⟪δφ, L δφ⟫_ℝ := hLG.inner_nonneg δφ
  have hsq_nn : 0 ≤ δr ^ 2 := sq_nonneg δr
  have hL_zero : ⟪δφ, L δφ⟫_ℝ = 0 := by linarith
  have hδr_zero : δr = 0 := sq_eq_zero_iff.1 (by linarith)
  have hLδφ_zero : L δφ = 0 :=
    apply_eq_zero_of_inner_eq_zero_symm_nonneg hLG.isSymmetric hLG.inner_nonneg hL_zero
  have hδμ_zero : δμ = 0 := by
    rw [hδμ, hLδφ_zero, hδr_zero]
    simp
  have hδφ_zero : δφ = 0 := by
    rw [hδφ, hδμ_zero, map_zero, smul_zero]
  exact ⟨sub_eq_zero.1 hδφ_zero, sub_eq_zero.1 hδμ_zero, sub_eq_zero.1 hδr_zero⟩

end ClassicalSAVCN

/-! ### Non-Vacuity Benchmark Witness on `EuclideanSpace ℝ (Fin 2)` -/

section BenchmarkFin2

/-- Two-mode Ginzburg–Landau double-well nonlinear energy
`(1 / 4) * (((φ 0) ^ 2 - 1) ^ 2 + ((φ 1) ^ 2 - 1) ^ 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleWellEnergy2D (φ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * (((φ.ofLp 0) ^ 2 - 1) ^ 2 + ((φ.ofLp 1) ^ 2 - 1) ^ 2)

lemma doubleWellEnergy2D_def (φ : EuclideanSpace ℝ (Fin 2)) :
    doubleWellEnergy2D φ =
      (1 / 4 : ℝ) * (((φ.ofLp 0) ^ 2 - 1) ^ 2 + ((φ.ofLp 1) ^ 2 - 1) ^ 2) := rfl

lemma doubleWellEnergy2D_nonneg (φ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ doubleWellEnergy2D φ := by
  rw [doubleWellEnergy2D_def]
  positivity

/-- Variational derivative `![((φ 0) ^ 2 - 1) * φ 0, ((φ 1) ^ 2 - 1) * φ 1]` of
`doubleWellEnergy2D` with respect to the Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
def doubleWellGrad2D (φ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((φ.ofLp 0) ^ 2 - 1) * φ.ofLp 0, ((φ.ofLp 1) ^ 2 - 1) * φ.ofLp 1]

lemma doubleWellGrad2D_def (φ : EuclideanSpace ℝ (Fin 2)) :
    doubleWellGrad2D φ =
      WithLp.toLp 2 ![((φ.ofLp 0) ^ 2 - 1) * φ.ofLp 0, ((φ.ofLp 1) ^ 2 - 1) * φ.ofLp 1] := rfl

/-- Exact chain-rule verification that `doubleWellGrad2D` is the $L^2$ variational derivative of
`doubleWellEnergy2D` along any differentiable curve in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_doubleWellEnergy2D {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {γ' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (doubleWellEnergy2D ∘ γ) ⟪doubleWellGrad2D (γ t), γ'⟫_ℝ t := by
  have h0 : HasDerivAt (fun τ ↦ (γ τ).ofLp 0) (γ'.ofLp 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hγ
  have h1 : HasDerivAt (fun τ ↦ (γ τ).ofLp 1) (γ'.ofLp 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hγ
  have hw0 : HasDerivAt (fun τ ↦ (((γ τ).ofLp 0) ^ 2 - 1) ^ 2)
      (2 * (((γ t).ofLp 0) ^ 2 - 1) ^ (2 - 1) * (2 * ((γ t).ofLp 0) ^ (2 - 1) * γ'.ofLp 0)) t :=
    ((h0.pow 2).sub_const 1).pow 2
  have hw1 : HasDerivAt (fun τ ↦ (((γ τ).ofLp 1) ^ 2 - 1) ^ 2)
      (2 * (((γ t).ofLp 1) ^ 2 - 1) ^ (2 - 1) * (2 * ((γ t).ofLp 1) ^ (2 - 1) * γ'.ofLp 1)) t :=
    ((h1.pow 2).sub_const 1).pow 2
  have hcomb := (hw0.add hw1).const_mul (1 / 4 : ℝ)
  have dinner : (1 / 4 : ℝ) *
      (2 * (((γ t).ofLp 0) ^ 2 - 1) ^ (2 - 1) * (2 * ((γ t).ofLp 0) ^ (2 - 1) * γ'.ofLp 0) +
        2 * (((γ t).ofLp 1) ^ 2 - 1) ^ (2 - 1) * (2 * ((γ t).ofLp 1) ^ (2 - 1) * γ'.ofLp 1)) =
      ⟪doubleWellGrad2D (γ t), γ'⟫_ℝ := by
    rw [doubleWellGrad2D_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  rw [dinner] at hcomb
  exact hcomb

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with an anisotropic strictly
positive-definite operator `L`, nonconserved mobility `G = -ContinuousLinearMap.id ℝ _`,
double-well energy `doubleWellEnergy2D` with shift `C₀ = 2`, positive step size `dt = 1`, and an
explicit SAV-CN step across which `savModifiedEnergy` strictly decreases. -/
theorem exists_strict_savModifiedEnergy_decrease_fin2 :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (C₀ dt : ℝ)
      (φ₀ φ₁ μHalf : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ),
      IsGradientFlowOperators L (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → 0 < ⟪u, L u⟫_ℝ) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2), 0 < doubleWellEnergy2D φ + C₀) ∧
      0 < dt ∧
      r₀ = savScalar doubleWellEnergy2D C₀ φ₀ ∧
      IsClassicalSAVCNStep L (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) dt
        (savDirection doubleWellEnergy2D doubleWellGrad2D C₀ (cnExtrapolate φ₀ φ₀))
        φ₀ r₀ φ₁ μHalf r₁ ∧
      savModifiedEnergy L C₀ φ₀ r₀ = freeEnergy L doubleWellEnergy2D φ₀ ∧
      savModifiedEnergy L C₀ φ₁ r₁ < savModifiedEnergy L C₀ φ₀ r₀ := by
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + P₁
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let C₀ : ℝ := 2
  let dt : ℝ := 1
  let φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let r₀ : ℝ := savScalar doubleWellEnergy2D C₀ φ₀
  let φ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![86 / 131, -4 / 131]
  let μHalf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![176 / 131, 397 / 131]
  let r₁ : ℝ := -1173 / 262
  have hL_inner : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, L v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + 2 * (u.ofLp 1 * v.ofLp 1) := by
    intro u v
    change ⟪u, v + v.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hL_symm : LinearMap.IsSymmetric L.toLinearMap := by
    intro u v
    change ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ
    rw [real_inner_comm v (L u), hL_inner v u, hL_inner u v]
    ring
  have hL_pos : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → 0 < ⟪u, L u⟫_ℝ := by
    intro u hu
    rw [hL_inner u u]
    have hne : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hu
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    rcases hne with h0 | h1
    · have hsq0 : 0 < (u.ofLp 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (u.ofLp 1)]
    · have hsq1 : 0 < (u.ofLp 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (u.ofLp 0)]
  have hL_nonneg : ∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪u, L u⟫_ℝ := by
    intro u
    rw [hL_inner u u]
    nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  have hLG : IsGradientFlowOperators L G := isGradientFlowOperators_neg_id hL_symm hL_nonneg
  have hE_pos : ∀ φ : EuclideanSpace ℝ (Fin 2), 0 < doubleWellEnergy2D φ + C₀ := by
    intro φ
    linarith [doubleWellEnergy2D_nonneg φ]
  have hr₀_val : r₀ = 9 / 2 := by
    have harg : doubleWellEnergy2D φ₀ + C₀ = (9 / 2 : ℝ) ^ 2 := by
      simp only [doubleWellEnergy2D_def, φ₀, C₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [show r₀ = savScalar doubleWellEnergy2D C₀ φ₀ from rfl, savScalar_def, harg,
      Real.sqrt_sq (by norm_num)]
  have hb_val : savDirection doubleWellEnergy2D doubleWellGrad2D C₀ (cnExtrapolate φ₀ φ₀) =
      WithLp.toLp 2 ![4 / 3, 16 / 3] := by
    rw [cnExtrapolate_self, savDirection_eq_inv_savScalar_smul,
      show savScalar doubleWellEnergy2D C₀ φ₀ = r₀ from rfl, hr₀_val, doubleWellGrad2D_def]
    ext i
    fin_cases i <;>
      simp [φ₀] <;>
      norm_num
  have hstep : IsClassicalSAVCNStep L G dt
      (savDirection doubleWellEnergy2D doubleWellGrad2D C₀ (cnExtrapolate φ₀ φ₀))
      φ₀ r₀ φ₁ μHalf r₁ := by
    rw [isClassicalSAVCNStep_iff_cleared (by norm_num : dt ≠ 0), hb_val, hr₀_val]
    refine ⟨?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [dt, G, φ₀, φ₁, μHalf] <;>
        norm_num
    · ext i
      fin_cases i <;>
        simp [L, P₁, cnMidpoint_def, EuclideanSpace.single, φ₀, φ₁, μHalf, r₁] <;>
        norm_num
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [φ₀, φ₁, r₁, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      norm_num
  have hcons : savModifiedEnergy L C₀ φ₀ r₀ = freeEnergy L doubleWellEnergy2D φ₀ :=
    savModifiedEnergy_savScalar_eq_freeEnergy L (hE_pos φ₀).le
  have hstrict : savModifiedEnergy L C₀ φ₁ r₁ < savModifiedEnergy L C₀ φ₀ r₀ := by
    have hdiff := savModifiedEnergy_sub_eq (by norm_num : dt ≠ 0) hL_symm C₀ hstep
    have hdiss : dt * ⟪μHalf, G μHalf⟫_ℝ < 0 := by
      simp only [dt, G, one_mul, neg_apply, ContinuousLinearMap.id_apply,
        inner_neg_right, real_inner_self_eq_norm_sq, Right.neg_neg_iff]
      have hμ_ne : μHalf ≠ 0 := by
        intro h0
        have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
        simp [μHalf] at h00
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hμ_ne)
    linarith
  exact ⟨L, C₀, dt, φ₀, φ₁, μHalf, r₀, r₁, hLG, hL_pos, hE_pos, by norm_num, rfl, hstep, hcons,
    hstrict⟩

end BenchmarkFin2

end Papers.arxiv_2608_25300
