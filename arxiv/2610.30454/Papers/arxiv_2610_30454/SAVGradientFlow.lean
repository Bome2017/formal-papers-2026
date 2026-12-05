module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Convergence
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting

/-!
# SAV Reformulation and Stabilized Variable-Step $\mathrm{BDF}2$ Discretization of Gradient Flows

Continuous Hilbert-space gradient flows, Scalar Auxiliary Variable (SAV) reformulation, and the
stabilized variable-step two-step backward differentiation formula (SSAV--$\mathrm{vBDF}2$)
discretization, constructive Sherman--Morrison solvability, and discrete mass conservation from
Sections 1 and 2.1--2.3 of Suki Shergill and JF Williams,
*"Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows"*
(`arXiv:2610.30454v1`):

* **Continuous gradient-flow structure** (`linearEnergy`, `totalEnergy`, `chemPotential`,
  `IsGradientFlowTrajectory`): Fréchet differentiability of the quadratic linear energy
  $\frac{1}{2}\langle u, \mathcal{L} u\rangle$ and total free energy
  $E(u) = \frac{1}{2}\langle u, \mathcal{L} u\rangle + E_{\mathrm{nl}}(u)$, exact energy
  dissipation rate $\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) = \langle \mu(t), \mathcal{M}\mu(t)
  \rangle \le 0$ (including $-\|\nabla \mu\|^2$ representation), energy monotonicity on compact
  intervals, and exact conservation of linear invariants annihilated by a symmetric mobility
  operator $\mathcal{M}$.
* **SAV reformulation** (`savAuxVar`, `savChemPotential`, `savEnergy`, `IsSAVTrajectory`):
  exact energy and chemical-potential consistency when $w = \sqrt{E_{\mathrm{nl}}(u) + C}$, chain
  rule for $\frac{\mathrm{d}}{\mathrm{d}t}\sqrt{E_{\mathrm{nl}}(u(t)) + C}$, unconditional SAV
  energy dissipation $\frac{\mathrm{d}}{\mathrm{d}t} E_{\mathrm{SAV}}(u(t), w(t)) =
  \langle \mathcal{M}\tilde{\mu}, \tilde{\mu}\rangle \le 0$, and lifting of smooth gradient-flow
  trajectories to exact SAV trajectories.
* **Stabilized SAV--$\mathrm{vBDF}2$ scheme & linear solvability** (`ssavRatio`,
  `ssavChemPotential`, `IsSSAVvBDF2Step`, `IsSSAVBDF1Step`, `ssavLinearOp`, `ssavSmallStepBound`,
  `ssavShermanMorrisonSolve`, `ssavvBDF2Step`): Sherman--Morrison scalar elimination decoupling
  $(u^{n+1}, w^{n+1})$ into two linear solves of $\alpha_0(\rho) I - \Delta t\, \mathcal{M}
  (\mathcal{L} + S I)$, unique solvability in both the general small-step Neumann regime
  (`existsUnique_isSSAVvBDF2Step_of_small_dt`) and the unconditional arbitrary-step dissipative
  and commuting-operator regimes (`existsUnique_isSSAVvBDF2Step_of_dissipative`,
  `existsUnique_isSSAVvBDF2Step_of_commuting`), and exact discrete mass conservation
  (`ssavvBDF2_mass_conservation`, `ssavBDF1_mass_conservation`).

## Main declarations

- `Papers.arxiv_2610_30454.linearEnergy`, `Papers.arxiv_2610_30454.totalEnergy`,
  `Papers.arxiv_2610_30454.chemPotential`,
  `Papers.arxiv_2610_30454.IsGradientFlowTrajectory`,
  `Papers.arxiv_2610_30454.hasFDerivAt_linearEnergy`,
  `Papers.arxiv_2610_30454.hasFDerivAt_totalEnergy`,
  `Papers.arxiv_2610_30454.hasDerivAt_totalEnergy_along_flow`,
  `Papers.arxiv_2610_30454.hasDerivAt_totalEnergy_eq_neg_norm_sq`,
  `Papers.arxiv_2610_30454.antitoneOn_totalEnergy_along_flow`,
  `Papers.arxiv_2610_30454.hasDerivAt_mass_zero_along_flow`,
  `Papers.arxiv_2610_30454.mass_eq_along_flow`.
- `Papers.arxiv_2610_30454.savAuxVar`, `Papers.arxiv_2610_30454.savChemPotential`,
  `Papers.arxiv_2610_30454.savEnergy`,
  `Papers.arxiv_2610_30454.IsSAVTrajectory`, `Papers.arxiv_2610_30454.savEnergy_eq_totalEnergy`,
  `Papers.arxiv_2610_30454.savChemPotential_eq_chemPotential`,
  `Papers.arxiv_2610_30454.hasDerivAt_savAuxVar_comp`,
  `Papers.arxiv_2610_30454.hasDerivAt_savEnergy_along_sav`,
  `Papers.arxiv_2610_30454.antitoneOn_savEnergy_along_sav`,
  `Papers.arxiv_2610_30454.isSAVTrajectory_of_isGradientFlowTrajectory`.
- `Papers.arxiv_2610_30454.ssavRatio`, `Papers.arxiv_2610_30454.ssavChemPotential`,
  `Papers.arxiv_2610_30454.IsSSAVvBDF2Step`,
  `Papers.arxiv_2610_30454.IsSSAVBDF1Step`, `Papers.arxiv_2610_30454.ssavLinearOp`,
  `Papers.arxiv_2610_30454.ssavSmallStepBound`,
  `Papers.arxiv_2610_30454.ssavShermanMorrisonSolve`, `Papers.arxiv_2610_30454.ssavvBDF2Step`,
  `Papers.arxiv_2610_30454.isSSAVvBDF2Step_iff_eq_shermanMorrison`,
  `Papers.arxiv_2610_30454.existsUnique_isSSAVvBDF2Step_of_small_dt`,
  `Papers.arxiv_2610_30454.isInvertible_ssavLinearOp_of_nonneg`,
  `Papers.arxiv_2610_30454.existsUnique_isSSAVvBDF2Step_of_dissipative`,
  `Papers.arxiv_2610_30454.existsUnique_isSSAVvBDF2Step_of_commuting`,
  `Papers.arxiv_2610_30454.ssavvBDF2_mass_conservation`,
  `Papers.arxiv_2610_30454.ssavBDF1_mass_conservation`.

## Source correspondence

From `main.tex` (`arXiv:2610.30454v1`):

- Section 1 (`\label{eq:gradient_flow}`, lines 72--110) and Section 2.1 (lines 180--225):
  `linearEnergy`, `totalEnergy`, `chemPotential`, `IsGradientFlowTrajectory`,
  `hasFDerivAt_linearEnergy`, `hasFDerivAt_totalEnergy`, `hasDerivAt_totalEnergy_along_flow`,
  `hasDerivAt_totalEnergy_eq_neg_norm_sq`, `antitoneOn_totalEnergy_along_flow`,
  `hasDerivAt_mass_zero_along_flow`, `mass_eq_along_flow`.
- Section 2.2 (`\label{eq:sav_r}`, lines 226--260):
  `savAuxVar`, `savChemPotential`, `savEnergy`, `IsSAVTrajectory`, `savEnergy_eq_totalEnergy`,
  `savChemPotential_eq_chemPotential`, `hasDerivAt_savAuxVar_comp`,
  `hasDerivAt_savEnergy_along_sav`, `antitoneOn_savEnergy_along_sav`,
  `isSAVTrajectory_of_isGradientFlowTrajectory`.
- Section 2.3 (`\label{eq:vBDF2}`, lines 261--318):
  `ssavRatio`, `ssavChemPotential`, `IsSSAVvBDF2Step`, `IsSSAVBDF1Step`, `ssavLinearOp`,
  `ssavSmallStepBound`, `ssavShermanMorrisonSolve`, `ssavvBDF2Step`,
  `isSSAVvBDF2Step_iff_eq_shermanMorrison`, `existsUnique_isSSAVvBDF2Step_of_small_dt`,
  `isInvertible_ssavLinearOp_of_nonneg`, `existsUnique_isSSAVvBDF2Step_of_dissipative`,
  `existsUnique_isSSAVvBDF2Step_of_commuting`, `ssavvBDF2_mass_conservation`,
  `ssavBDF1_mass_conservation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30454

open NumericalAnalysis

/-! ### Section 2.1: Continuous Hilbert-Space Gradient Flows -/

section ChemPotential

variable {H : Type*} [AddCommGroup H]

/-- Variational chemical potential $\mu(u) = \mathcal{L} u + G(u)$ combining a linear operator
with a nonlinear variational gradient `G`. -/
def chemPotential [TopologicalSpace H] [Module ℝ H]
    (L : H →L[ℝ] H) (G : H → H) (u : H) : H :=
  L u + G u

end ChemPotential

section ContinuousGradientFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic linear free-energy component $E_{\mathrm{l}}(u) = \frac{1}{2}\langle u, \mathcal{L} u
\rangle$ associated with a bounded linear operator `L : H →L[ℝ] H`. -/
noncomputable def linearEnergy (L : H →L[ℝ] H) (u : H) : ℝ :=
  (1 / 2) * inner ℝ u (L u)

/-- Total free energy $E(u) = \frac{1}{2}\langle u, \mathcal{L} u\rangle + E_{\mathrm{nl}}(u)$
splitting into quadratic linear part `linearEnergy L` and nonlinear functional `Enl`. -/
noncomputable def totalEnergy (L : H →L[ℝ] H) (Enl : H → ℝ) (u : H) : ℝ :=
  linearEnergy L u + Enl u

/-- Continuous gradient-flow trajectory predicate on a time set `I ⊆ ℝ`: at every `t ∈ I`, `u` has
time derivative `M (chemPotential L G (u t))`. -/
def IsGradientFlowTrajectory (M L : H →L[ℝ] H) (G : H → H) (u : ℝ → H) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt u (M (chemPotential L G (u t))) t

lemma linearEnergy_def (L : H →L[ℝ] H) (u : H) :
    linearEnergy L u = (1 / 2) * inner ℝ u (L u) := rfl

lemma totalEnergy_def (L : H →L[ℝ] H) (Enl : H → ℝ) (u : H) :
    totalEnergy L Enl u = linearEnergy L u + Enl u := rfl

lemma chemPotential_def (L : H →L[ℝ] H) (G : H → H) (u : H) :
    chemPotential L G u = L u + G u := rfl

lemma isGradientFlowTrajectory_def (M L : H →L[ℝ] H) (G : H → H) (u : ℝ → H) (I : Set ℝ) :
    IsGradientFlowTrajectory M L G u I ↔
      ∀ t ∈ I, HasDerivAt u (M (chemPotential L G (u t))) t := Iff.rfl

@[simp, grind =] lemma linearEnergy_zero (L : H →L[ℝ] H) :
    linearEnergy L (0 : H) = 0 := by
  simp [linearEnergy]

@[simp, grind =] lemma linearEnergy_zero_op (u : H) :
    linearEnergy (0 : H →L[ℝ] H) u = 0 := by
  simp [linearEnergy]

@[simp, grind =] lemma linearEnergy_neg (L : H →L[ℝ] H) (u : H) :
    linearEnergy L (-u) = linearEnergy L u := by
  simp [linearEnergy]

@[simp, grind =] lemma totalEnergy_zero_nl (L : H →L[ℝ] H) (u : H) :
    totalEnergy L (fun _ ↦ 0) u = linearEnergy L u := by
  simp [totalEnergy]

@[simp, grind =] lemma chemPotential_zero_grad (L : H →L[ℝ] H) (u : H) :
    chemPotential L (fun _ ↦ 0) u = L u := by
  simp [chemPotential]

@[simp, grind =] lemma chemPotential_zero_op (G : H → H) (u : H) :
    chemPotential (0 : H →L[ℝ] H) G u = G u := by
  simp [chemPotential]

/-- Fréchet derivative of `linearEnergy L` at `u` when `L` is symmetric: the derivative is
represented in the Riesz pairing by `L u`, i.e., `innerSL ℝ (L u)`. -/
theorem hasFDerivAt_linearEnergy {L : H →L[ℝ] H} (hL : L.IsSymmetric) (u : H) :
    HasFDerivAt (linearEnergy L) (innerSL ℝ (L u)) u := by
  have hid : HasFDerivAt (fun x : H ↦ x) (ContinuousLinearMap.id ℝ H) u := hasFDerivAt_id u
  have hinner : HasFDerivAt (fun x : H ↦ inner ℝ x (L x))
      ((fderivInnerCLM ℝ (u, L u)).comp ((ContinuousLinearMap.id ℝ H).prod L)) u :=
    hid.inner ℝ L.hasFDerivAt
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply]
  have hsym : inner ℝ u (L h) = inner ℝ (L u) h := (hL.apply_clm u h).symm
  have hcomm : inner ℝ h (L u) = inner ℝ (L u) h := real_inner_comm (L u) h
  linarith

/-- Fréchet derivative of `totalEnergy L Enl` at `u` when `L` is symmetric and `Enl` has Riesz
gradient `G u` at `u`: the derivative is `innerSL ℝ (chemPotential L G u)`. -/
theorem hasFDerivAt_totalEnergy {L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {u : H}
    (hL : L.IsSymmetric) (hEnl : HasFDerivAt Enl (innerSL ℝ (G u)) u) :
    HasFDerivAt (totalEnergy L Enl) (innerSL ℝ (chemPotential L G u)) u := by
  refine ((hasFDerivAt_linearEnergy hL u).add hEnl).congr_fderiv ?_
  ext h
  simp [chemPotential]

/-- Chain rule for `totalEnergy L Enl` along any differentiable curve `u : ℝ → H`. -/
theorem hasDerivAt_totalEnergy_comp {L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u : ℝ → H} {u' : H} {t : ℝ} (hL : L.IsSymmetric)
    (hEnl : HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (totalEnergy L Enl ∘ u) (inner ℝ (chemPotential L G (u t)) u') t := by
  simpa using (hasFDerivAt_totalEnergy hL hEnl).comp_hasDerivAt t hu

/-- Instantaneous energy dissipation identity along a gradient-flow step:
$\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) = \langle \mu(t), \mathcal{M}\mu(t)\rangle$. -/
theorem hasDerivAt_totalEnergy_along_flow {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u : ℝ → H} {t : ℝ} (hL : L.IsSymmetric)
    (hEnl : HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t))
    (hu : HasDerivAt u (M (chemPotential L G (u t))) t) :
    HasDerivAt (totalEnergy L Enl ∘ u)
      (inner ℝ (chemPotential L G (u t)) (M (chemPotential L G (u t)))) t :=
  hasDerivAt_totalEnergy_comp hL hEnl hu

/-- Abstract $H^{-1}$ / Laplacian dissipation identity: when $\langle v, \mathcal{M} v\rangle =
-\|\nabla v\|^2$ for a linear gradient operator `gradOp : H →L[ℝ] F` (modeling $\mathcal{M} =
\Delta$ under periodic or homogeneous Neumann boundary conditions),
$\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) = -\|\nabla \mu(t)\|^2$. -/
theorem hasDerivAt_totalEnergy_eq_neg_norm_sq {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {M L : H →L[ℝ] H} {gradOp : H →L[ℝ] F} {Enl : H → ℝ} {G : H → H}
    {u : ℝ → H} {t : ℝ} (hL : L.IsSymmetric)
    (hM_grad : ∀ v : H, inner ℝ v (M v) = -‖gradOp v‖ ^ 2)
    (hEnl : HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t))
    (hu : HasDerivAt u (M (chemPotential L G (u t))) t) :
    HasDerivAt (totalEnergy L Enl ∘ u) (-‖gradOp (chemPotential L G (u t))‖ ^ 2) t := by
  rw [← hM_grad (chemPotential L G (u t))]
  exact hasDerivAt_totalEnergy_along_flow hL hEnl hu

/-- Non-positivity of the instantaneous free-energy derivative along a gradient flow with
non-positive mobility `∀ v, inner ℝ v (M v) ≤ 0`. -/
theorem deriv_totalEnergy_nonpos_along_flow {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u : ℝ → H} {t : ℝ} (hL : L.IsSymmetric) (hM : ∀ v : H, inner ℝ v (M v) ≤ 0)
    (hEnl : HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t))
    (hu : HasDerivAt u (M (chemPotential L G (u t))) t) :
    deriv (totalEnergy L Enl ∘ u) t ≤ 0 := by
  rw [(hasDerivAt_totalEnergy_along_flow hL hEnl hu).deriv]
  exact hM (chemPotential L G (u t))

/-- Monotone free-energy decay (`AntitoneOn`) of `totalEnergy L Enl ∘ u` on `[a, b]` along any
continuous gradient-flow trajectory when `M` is non-positive. -/
theorem antitoneOn_totalEnergy_along_flow {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {u : ℝ → H} {a b : ℝ} (hL : L.IsSymmetric) (hM : ∀ v : H, inner ℝ v (M v) ≤ 0)
    (hflow : IsGradientFlowTrajectory M L G u (Set.Icc a b))
    (hEnl : ∀ t ∈ Set.Icc a b, HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t)) :
    AntitoneOn (totalEnergy L Enl ∘ u) (Set.Icc a b) := by
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivAt (totalEnergy L Enl ∘ u)
        (inner ℝ (chemPotential L G (u t)) (M (chemPotential L G (u t)))) t :=
    fun t ht ↦ hasDerivAt_totalEnergy_along_flow hL (hEnl t ht) (hflow t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ ↦ hM _)

/-- Instantaneous conservation of any linear functional $\langle m_0, u(t)\rangle$ when `M` is
symmetric and annihilates `m₀` (`M m₀ = 0`, e.g., $m_0 = 1$ for $M = \Delta$). -/
theorem hasDerivAt_mass_zero_along_flow {M L : H →L[ℝ] H} {G : H → H} {u : ℝ → H}
    {m₀ : H} {t : ℝ} (hMsym : M.IsSymmetric) (hm₀ : M m₀ = 0)
    (hu : HasDerivAt u (M (chemPotential L G (u t))) t) :
    HasDerivAt (fun s ↦ inner ℝ m₀ (u s)) 0 t := by
  have hd := (hasDerivAt_const t m₀).inner ℝ hu
  have hzero : inner ℝ m₀ (M (chemPotential L G (u t))) + inner ℝ (0 : H) (u t) = 0 := by
    rw [← hMsym.apply_clm m₀ (chemPotential L G (u t)), hm₀, inner_zero_left, inner_zero_left,
      add_zero]
  exact hd.congr_deriv hzero

/-- Exact mass conservation across `[a, b]` along a gradient-flow trajectory when `M` is symmetric
and `M m₀ = 0`. -/
theorem mass_eq_along_flow {M L : H →L[ℝ] H} {G : H → H} {u : ℝ → H} {m₀ : H} {a b : ℝ}
    (hMsym : M.IsSymmetric) (hm₀ : M m₀ = 0)
    (hflow : IsGradientFlowTrajectory M L G u (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    inner ℝ m₀ (u s) = inner ℝ m₀ (u t) := by
  let φ : ℝ → ℝ := fun τ ↦ inner ℝ m₀ (u τ)
  have hd : ∀ τ ∈ Set.Icc a b, HasDerivAt φ 0 τ :=
    fun τ hτ ↦ hasDerivAt_mass_zero_along_flow hMsym hm₀ (hflow τ hτ)
  have hanti : AntitoneOn φ (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hd τ (interior_subset hτ)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn φ (Set.Icc a b) := by
    have hanti_neg : AntitoneOn (-φ) (Set.Icc a b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun τ hτ ↦ (hd τ hτ).neg.continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hd τ (interior_subset hτ)).neg.hasDerivWithinAt.congr_deriv neg_zero)
        (fun _ _ ↦ le_rfl)
    intro x hx y hy hxy
    have h := hanti_neg hx hy hxy
    simp only [Pi.neg_apply, neg_le_neg_iff] at h
    exact h
  rcases le_total s t with hst | hts
  · exact le_antisymm (hmono hs ht hst) (hanti hs ht hst)
  · exact le_antisymm (hanti ht hs hts) (hmono ht hs hts)

end ContinuousGradientFlow

/-! ### Section 2.2: Scalar Auxiliary Variable (SAV) Reformulation -/

section SAVScalarAux

variable {H : Type*}

/-- Scalar auxiliary variable $w(u) = \sqrt{E_{\mathrm{nl}}(u) + C}$ shifted by a constant $C$ so
that $E_{\mathrm{nl}}(u) + C > 0$ on the solution trajectory. -/
noncomputable def savAuxVar (Enl : H → ℝ) (C : ℝ) (u : H) : ℝ :=
  Real.sqrt (Enl u + C)

lemma savAuxVar_def (Enl : H → ℝ) (C : ℝ) (u : H) :
    savAuxVar Enl C u = Real.sqrt (Enl u + C) := rfl

lemma savAuxVar_nonneg (Enl : H → ℝ) (C : ℝ) (u : H) :
    0 ≤ savAuxVar Enl C u :=
  Real.sqrt_nonneg _

lemma savAuxVar_pos {Enl : H → ℝ} {C : ℝ} {u : H} (hpos : 0 < Enl u + C) :
    0 < savAuxVar Enl C u :=
  Real.sqrt_pos.mpr hpos

@[simp, grind =] lemma sq_savAuxVar {Enl : H → ℝ} {C : ℝ} {u : H} (hnn : 0 ≤ Enl u + C) :
    (savAuxVar Enl C u) ^ 2 = Enl u + C :=
  Real.sq_sqrt hnn

/-- Scalar ratio $q = \frac{w}{\sqrt{E_{\mathrm{nl}}(\bar{u}) + C}}$ multiplying the explicit
nonlinear gradient in SAV and SSAV schemes. -/
noncomputable def ssavRatio (Enl : H → ℝ) (C : ℝ) (uBar : H) (wNext : ℝ) : ℝ :=
  wNext / savAuxVar Enl C uBar

lemma ssavRatio_def (Enl : H → ℝ) (C : ℝ) (uBar : H) (wNext : ℝ) :
    ssavRatio Enl C uBar wNext = wNext / savAuxVar Enl C uBar := rfl

@[simp, grind =] lemma ssavRatio_zero (Enl : H → ℝ) (C : ℝ) (uBar : H) :
    ssavRatio Enl C uBar 0 = 0 := by
  simp [ssavRatio]

@[simp, grind =] lemma ssavRatio_self {Enl : H → ℝ} {C : ℝ} {u : H} (hpos : 0 < Enl u + C) :
    ssavRatio Enl C u (savAuxVar Enl C u) = 1 :=
  div_self (savAuxVar_pos hpos).ne'

end SAVScalarAux

section SAVReformulation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- SAV modified chemical potential
$\tilde{\mu}(u, w) = \mathcal{L} u + \frac{w}{\sqrt{E_{\mathrm{nl}}(u) + C}} G(u)$. -/
noncomputable def savChemPotential (L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C : ℝ)
    (u : H) (w : ℝ) : H :=
  L u + (w / savAuxVar Enl C u) • G u

/-- Quadratic SAV modified energy
$E_{\mathrm{SAV}}(u, w) = \frac{1}{2}\langle u, \mathcal{L} u\rangle + w^2 - C$. -/
noncomputable def savEnergy (L : H →L[ℝ] H) (C : ℝ) (u : H) (w : ℝ) : ℝ :=
  linearEnergy L u + w ^ 2 - C

/-- Continuous SAV trajectory predicate on `I ⊆ ℝ`: `0 < Enl (u t) + C`,
`u' = M (savChemPotential L Enl G C (u t) (w t))`, and
`w' = (1 / (2 * savAuxVar Enl C (u t))) * inner ℝ (G (u t)) (M (savChemPotential ...))`. -/
def IsSAVTrajectory (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C : ℝ)
    (u : ℝ → H) (w : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, 0 < Enl (u t) + C ∧
    HasDerivAt u (M (savChemPotential L Enl G C (u t) (w t))) t ∧
    HasDerivAt w
      ((1 / (2 * savAuxVar Enl C (u t))) *
        inner ℝ (G (u t)) (M (savChemPotential L Enl G C (u t) (w t)))) t

lemma savChemPotential_def (L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C : ℝ) (u : H) (w : ℝ) :
    savChemPotential L Enl G C u w = L u + (w / savAuxVar Enl C u) • G u := rfl

lemma savEnergy_def (L : H →L[ℝ] H) (C : ℝ) (u : H) (w : ℝ) :
    savEnergy L C u w = linearEnergy L u + w ^ 2 - C := rfl

@[simp, grind =] lemma savChemPotential_zero_w (L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H)
    (C : ℝ) (u : H) :
    savChemPotential L Enl G C u 0 = L u := by
  simp [savChemPotential]

/-- Exact energy consistency: when `0 ≤ Enl u + C` and `w = savAuxVar Enl C u`, the quadratic SAV
energy equals the physical total energy `totalEnergy L Enl u`. -/
theorem savEnergy_eq_totalEnergy (L : H →L[ℝ] H) {Enl : H → ℝ} {C : ℝ} {u : H}
    (hnn : 0 ≤ Enl u + C) :
    savEnergy L C u (savAuxVar Enl C u) = totalEnergy L Enl u := by
  rw [savEnergy_def, sq_savAuxVar hnn, totalEnergy_def]
  ring

/-- Exact chemical-potential consistency: when `0 < Enl u + C` and `w = savAuxVar Enl C u`,
`savChemPotential` coincides with `chemPotential L G u`. -/
theorem savChemPotential_eq_chemPotential (L : H →L[ℝ] H) {Enl : H → ℝ} (G : H → H)
    {C : ℝ} {u : H} (hpos : 0 < Enl u + C) :
    savChemPotential L Enl G C u (savAuxVar Enl C u) = chemPotential L G u := by
  rw [savChemPotential_def, div_self (savAuxVar_pos hpos).ne', one_smul, chemPotential_def]

/-- Chain rule for the scalar auxiliary variable $w(t) = \sqrt{E_{\mathrm{nl}}(u(t)) + C}$ along any
differentiable trajectory `u : ℝ → H` with `0 < Enl (u t) + C`. -/
theorem hasDerivAt_savAuxVar_comp {Enl : H → ℝ} {G : H → H} {C : ℝ} {u : ℝ → H} {u' : H} {t : ℝ}
    (hpos : 0 < Enl (u t) + C)
    (hEnl : HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t))
    (hu : HasDerivAt u u' t) :
    HasDerivAt (savAuxVar Enl C ∘ u)
      ((1 / (2 * savAuxVar Enl C (u t))) * inner ℝ (G (u t)) u') t := by
  have hinner : HasDerivAt (fun s ↦ Enl (u s) + C) (inner ℝ (G (u t)) u') t := by
    have h1 : HasDerivAt (Enl ∘ u) (inner ℝ (G (u t)) u') t := by
      simpa using hEnl.comp_hasDerivAt t hu
    exact h1.add_const C
  exact (hinner.sqrt hpos.ne').congr_deriv (by rw [savAuxVar_def]; ring)

/-- Exact continuous SAV energy dissipation law: along any solution of the SAV system with symmetric
`L`, $\frac{\mathrm{d}}{\mathrm{d}t} E_{\mathrm{SAV}}(u(t), w(t)) = \langle \mathcal{M}\tilde{\mu},
\tilde{\mu}\rangle$. -/
theorem hasDerivAt_savEnergy_along_sav {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {C : ℝ}
    {u : ℝ → H} {w : ℝ → ℝ} {t : ℝ} (hL : L.IsSymmetric)
    (hpos : 0 < Enl (u t) + C)
    (hu : HasDerivAt u (M (savChemPotential L Enl G C (u t) (w t))) t)
    (hw : HasDerivAt w
      ((1 / (2 * savAuxVar Enl C (u t))) *
        inner ℝ (G (u t)) (M (savChemPotential L Enl G C (u t) (w t)))) t) :
    HasDerivAt (fun s ↦ savEnergy L C (u s) (w s))
      (inner ℝ (M (savChemPotential L Enl G C (u t) (w t)))
        (savChemPotential L Enl G C (u t) (w t))) t := by
  let μ := savChemPotential L Enl G C (u t) (w t)
  have hlin : HasDerivAt (linearEnergy L ∘ u) (inner ℝ (L (u t)) (M μ)) t := by
    simpa [μ] using (hasFDerivAt_linearEnergy hL (u t)).comp_hasDerivAt t hu
  have hw_sq : HasDerivAt (fun s ↦ (w s) ^ 2)
      (2 * w t * ((1 / (2 * savAuxVar Enl C (u t))) * inner ℝ (G (u t)) (M μ))) t := by
    have hmul := hw.mul hw
    refine (show HasDerivAt (fun s ↦ w s * w s) _ t from hmul).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv ?_
    dsimp only [μ]
    ring
  have hsum : HasDerivAt (fun s ↦ savEnergy L C (u s) (w s))
      (inner ℝ (L (u t)) (M μ) +
        2 * w t * ((1 / (2 * savAuxVar Enl C (u t))) * inner ℝ (G (u t)) (M μ))) t := by
    exact (hlin.add hw_sq).sub_const C
  refine hsum.congr_deriv ?_
  have haux_ne : savAuxVar Enl C (u t) ≠ 0 := (savAuxVar_pos hpos).ne'
  have hscalar :
      2 * w t * ((1 / (2 * savAuxVar Enl C (u t))) * inner ℝ (G (u t)) (M μ)) =
        (w t / savAuxVar Enl C (u t)) * inner ℝ (G (u t)) (M μ) := by
    field_simp [haux_ne]
  rw [hscalar]
  change inner ℝ (L (u t)) (M μ) + (w t / savAuxVar Enl C (u t)) * inner ℝ (G (u t)) (M μ) =
    inner ℝ (M μ) μ
  rw [real_inner_comm μ (M μ)]
  dsimp only [μ, savChemPotential]
  rw [inner_add_left, inner_smul_left]
  simp

/-- Monotone decay (`AntitoneOn`) of the SAV energy `savEnergy L C (u t) (w t)` across `[a, b]`
along any SAV trajectory when `L` is symmetric and `M` is non-positive. -/
theorem antitoneOn_savEnergy_along_sav {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {C : ℝ}
    {u : ℝ → H} {w : ℝ → ℝ} {a b : ℝ} (hL : L.IsSymmetric)
    (hM : ∀ v : H, inner ℝ v (M v) ≤ 0)
    (hsav : IsSAVTrajectory M L Enl G C u w (Set.Icc a b)) :
    AntitoneOn (fun s ↦ savEnergy L C (u s) (w s)) (Set.Icc a b) := by
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ savEnergy L C (u s) (w s))
        (inner ℝ (M (savChemPotential L Enl G C (u t) (w t)))
          (savChemPotential L Enl G C (u t) (w t))) t := fun t ht ↦ by
    obtain ⟨hpos, hu, hw⟩ := hsav t ht
    exact hasDerivAt_savEnergy_along_sav hL hpos hu hw
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ ↦ by rw [real_inner_comm]; exact hM _)

/-- Exact equivalence lifting any gradient-flow trajectory `u` with `0 < Enl (u t) + C` to a
solution `(u, savAuxVar Enl C ∘ u)` of the continuous SAV system. -/
theorem isSAVTrajectory_of_isGradientFlowTrajectory {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {C : ℝ} {u : ℝ → H} {I : Set ℝ}
    (hflow : IsGradientFlowTrajectory M L G u I)
    (hpos : ∀ t ∈ I, 0 < Enl (u t) + C)
    (hEnl : ∀ t ∈ I, HasFDerivAt Enl (innerSL ℝ (G (u t))) (u t)) :
    IsSAVTrajectory M L Enl G C u (savAuxVar Enl C ∘ u) I := by
  intro t ht
  have hp := hpos t ht
  have hμ : savChemPotential L Enl G C (u t) (savAuxVar Enl C (u t)) =
      chemPotential L G (u t) :=
    savChemPotential_eq_chemPotential L G hp
  have hu : HasDerivAt u (M (savChemPotential L Enl G C (u t) (savAuxVar Enl C (u t)))) t := by
    rw [hμ]
    exact hflow t ht
  exact ⟨hp, hu, hasDerivAt_savAuxVar_comp hp (hEnl t ht) hu⟩

end SAVReformulation

/-! ### Section 2.3: SSAV--vBDF2 Discretization, Linear Solvability, and Mass Conservation -/

section SSAVSchemeDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Stabilized SAV (SSAV) discrete chemical potential
$\tilde{\mu}^{n+1} = \mathcal{L} u^{n+1} + q^{n+1} G(\bar{u}^{n+1}) + S (u^{n+1} - \bar{u}^{n+1})$
with stabilization parameter `S` and scalar ratio `ssavRatio Enl C uBar wNext`. -/
noncomputable def ssavChemPotential [TopologicalSpace H]
    (L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C S : ℝ)
    (uNext uBar : H) (wNext : ℝ) : H :=
  L uNext + ssavRatio Enl C uBar wNext • G uBar + S • (uNext - uBar)

lemma ssavChemPotential_def [TopologicalSpace H]
    (L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C S : ℝ)
    (uNext uBar : H) (wNext : ℝ) :
    ssavChemPotential L Enl G C S uNext uBar wNext =
      L uNext + ssavRatio Enl C uBar wNext • G uBar + S • (uNext - uBar) := rfl

end SSAVSchemeDefs

section SSAVScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled stabilized SAV variable-step $\mathrm{BDF}2$ step relation producing `(uNext, wNext)`
from `(uCurr, uPrev, wCurr, wPrev)` with step size `dt` and step ratio `ρ`, using the linear
extrapolation `uBar = vBDF2Extrap ρ uCurr uPrev`. -/
def IsSSAVvBDF2Step (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C S dt ρ : ℝ)
    (uCurr uPrev : H) (wCurr wPrev : ℝ) (uNext : H) (wNext : ℝ) : Prop :=
  let uBar := vBDF2Extrap ρ uCurr uPrev
  vBDF2Diff dt ρ uNext uCurr uPrev =
      M (ssavChemPotential L Enl G C S uNext uBar wNext) ∧
    vBDF2Diff dt ρ wNext wCurr wPrev =
      (1 / (2 * savAuxVar Enl C uBar)) *
        inner ℝ (G uBar) (vBDF2Diff dt ρ uNext uCurr uPrev)

/-- First-order backward-Euler (BDF1) starter step for SSAV at initial step size `dt`, producing
`(uNext, wNext)` from `(uCurr, wCurr)` via `uBar = uCurr`. -/
def IsSSAVBDF1Step (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C S dt : ℝ)
    (uCurr : H) (wCurr : ℝ) (uNext : H) (wNext : ℝ) : Prop :=
  dt⁻¹ • (uNext - uCurr) =
      M (ssavChemPotential L Enl G C S uNext uCurr wNext) ∧
    dt⁻¹ * (wNext - wCurr) =
      (1 / (2 * savAuxVar Enl C uCurr)) *
        inner ℝ (G uCurr) (dt⁻¹ • (uNext - uCurr))

lemma isSSAVvBDF2Step_def (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H) (C S dt ρ : ℝ)
    (uCurr uPrev : H) (wCurr wPrev : ℝ) (uNext : H) (wNext : ℝ) :
    IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev uNext wNext ↔
      let uBar := vBDF2Extrap ρ uCurr uPrev
      vBDF2Diff dt ρ uNext uCurr uPrev =
          M (ssavChemPotential L Enl G C S uNext uBar wNext) ∧
        vBDF2Diff dt ρ wNext wCurr wPrev =
          (1 / (2 * savAuxVar Enl C uBar)) *
            inner ℝ (G uBar) (vBDF2Diff dt ρ uNext uCurr uPrev) := Iff.rfl

/-- Equivalence between the BDF1 starter step `IsSSAVBDF1Step` and the variable-step
$\mathrm{BDF}2$ step `IsSSAVvBDF2Step` specialized at step ratio `ρ = 0`. -/
theorem isSSAVBDF1Step_iff_zero_ratio (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H)
    (C S dt : ℝ) (uCurr uPrev : H) (wCurr wPrev : ℝ) (uNext : H) (wNext : ℝ) :
    IsSSAVBDF1Step M L Enl G C S dt uCurr wCurr uNext wNext ↔
      IsSSAVvBDF2Step M L Enl G C S dt 0 uCurr uPrev wCurr wPrev uNext wNext := by
  simp [IsSSAVBDF1Step, IsSSAVvBDF2Step]

/-- Constant-coefficient linear operator
$\mathcal{A}_{\Delta t, \rho} = \alpha_0(\rho) I - \Delta t\, \mathcal{M}(\mathcal{L} + S I)$
inverted twice per SSAV--$\mathrm{vBDF}2$ time step. -/
noncomputable def ssavLinearOp (M L : H →L[ℝ] H) (S dt ρ : ℝ) : H →L[ℝ] H :=
  vBDF2Coeff0 ρ • ContinuousLinearMap.id ℝ H -
    dt • M.comp (L + S • ContinuousLinearMap.id ℝ H)

lemma ssavLinearOp_def (M L : H →L[ℝ] H) (S dt ρ : ℝ) :
    ssavLinearOp M L S dt ρ =
      vBDF2Coeff0 ρ • ContinuousLinearMap.id ℝ H -
        dt • M.comp (L + S • ContinuousLinearMap.id ℝ H) := rfl

lemma ssavLinearOp_apply (M L : H →L[ℝ] H) (S dt ρ : ℝ) (u : H) :
    ssavLinearOp M L S dt ρ u = vBDF2Coeff0 ρ • u - dt • M (L u + S • u) := by
  simp [ssavLinearOp]

@[simp, grind =] lemma ssavLinearOp_zero_dt (M L : H →L[ℝ] H) (S ρ : ℝ) :
    ssavLinearOp M L S 0 ρ = vBDF2Coeff0 ρ • ContinuousLinearMap.id ℝ H := by
  simp [ssavLinearOp]

/-- Explicit small-step threshold guaranteeing Neumann invertibility of `ssavLinearOp` and positive
Sherman--Morrison scalar denominator without any spectral sign assumptions on `M` or `L`. -/
noncomputable def ssavSmallStepBound (M L : H →L[ℝ] H) (S c₀ M_G : ℝ) : ℝ :=
  1 / (2 * (‖M.comp (L + S • ContinuousLinearMap.id ℝ H)‖ + ‖M‖ * M_G ^ 2 / c₀ + 1))

lemma ssavSmallStepBound_def (M L : H →L[ℝ] H) (S c₀ M_G : ℝ) :
    ssavSmallStepBound M L S c₀ M_G =
      1 / (2 * (‖M.comp (L + S • ContinuousLinearMap.id ℝ H)‖ + ‖M‖ * M_G ^ 2 / c₀ + 1)) := rfl

/-- Strict positivity of `ssavSmallStepBound` whenever `0 < c₀`. -/
theorem ssavSmallStepBound_pos (M L : H →L[ℝ] H) (S : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) (M_G : ℝ) :
    0 < ssavSmallStepBound M L S c₀ M_G := by
  rw [ssavSmallStepBound_def]
  have h1 : 0 ≤ ‖M.comp (L + S • ContinuousLinearMap.id ℝ H)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖M‖ * M_G ^ 2 / c₀ := by positivity
  positivity

/-- Constructive Sherman--Morrison decoupled linear solver for one SSAV--$\mathrm{vBDF}2$ step:
solves `A u_rhs = f_u` and `A v_G = dt • M (G uBar)` via `A.inverse`, eliminates `wNext` by a
scalar linear equation, and forms `uNext = u_rhs + qNext • v_G`. -/
noncomputable def ssavShermanMorrisonSolve (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H)
    (C S dt ρ : ℝ) (uCurr uPrev : H) (wCurr wPrev : ℝ) : H × ℝ :=
  let uBar := vBDF2Extrap ρ uCurr uPrev
  let rBar := savAuxVar Enl C uBar
  let gBar := G uBar
  let A := ssavLinearOp M L S dt ρ
  let rhsU := -(vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) - (dt * S) • M uBar
  let rhsW := -(vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev)
  let u0 := A.inverse rhsU
  let vG := A.inverse (dt • M gBar)
  let d0 := vBDF2Coeff0 ρ
  let γ0 := inner ℝ gBar (d0 • u0 + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev)
  let γ1 := inner ℝ gBar vG
  let wNext := (rhsW + γ0 / (2 * rBar)) / (d0 * (1 - γ1 / (2 * rBar ^ 2)))
  let uNext := u0 + (wNext / rBar) • vG
  (uNext, wNext)

/-- Totalized step map producing `(uNext, wNext)` via `ssavShermanMorrisonSolve` whenever that pair
satisfies `IsSSAVvBDF2Step`, and returning `(uCurr, wCurr)` as a fallback outside the well-posed
regime. -/
noncomputable def ssavvBDF2Step (M L : H →L[ℝ] H) (Enl : H → ℝ) (G : H → H)
    (C S dt ρ : ℝ) (uCurr uPrev : H) (wCurr wPrev : ℝ) : H × ℝ :=
  let cand := ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev
  @ite _ (IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev cand.1 cand.2)
    (Classical.propDecidable _) cand (uCurr, wCurr)

/-- Core Sherman--Morrison equivalence: whenever `0 < dt`, `0 ≤ ρ`, `0 < Enl uBar + C`, the linear
operator `A = ssavLinearOp M L S dt ρ` is invertible, and the scalar rank-one factor satisfies
`1 - inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) / (2 * savAuxVar Enl C uBar ^ 2) ≠ 0`, a pair
`(uNext, wNext)` satisfies `IsSSAVvBDF2Step` if and only if it equals `ssavShermanMorrisonSolve`. -/
theorem isSSAVvBDF2Step_iff_eq_shermanMorrison
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {C S dt ρ : ℝ}
    {uCurr uPrev : H} {wCurr wPrev : ℝ}
    (hdt : 0 < dt) (hρ : 0 ≤ ρ)
    (hpos : 0 < Enl (vBDF2Extrap ρ uCurr uPrev) + C)
    (hA : (ssavLinearOp M L S dt ρ).IsInvertible)
    (hSM :
      let uBar := vBDF2Extrap ρ uCurr uPrev
      1 - inner ℝ (G uBar) ((ssavLinearOp M L S dt ρ).inverse (dt • M (G uBar))) /
        (2 * (savAuxVar Enl C uBar) ^ 2) ≠ 0)
    (uNext : H) (wNext : ℝ) :
    IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev uNext wNext ↔
      (uNext, wNext) = ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev := by
  let uBar := vBDF2Extrap ρ uCurr uPrev
  let rBar := savAuxVar Enl C uBar
  let gBar := G uBar
  let A := ssavLinearOp M L S dt ρ
  let rhsU := -(vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) - (dt * S) • M uBar
  let rhsW := -(vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev)
  let u0 := A.inverse rhsU
  let vG := A.inverse (dt • M gBar)
  let d0 := vBDF2Coeff0 ρ
  let γ0 := inner ℝ gBar (d0 • u0 + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev)
  let γ1 := inner ℝ gBar vG
  have hr_pos : 0 < rBar := savAuxVar_pos hpos
  have hr_ne : rBar ≠ 0 := hr_pos.ne'
  have hd0_pos : 0 < d0 := vBDF2Coeff0_pos hρ
  have hd0_ne : d0 ≠ 0 := hd0_pos.ne'
  have hSM' : 1 - γ1 / (2 * rBar ^ 2) ≠ 0 := hSM
  have hden_ne : d0 * (1 - γ1 / (2 * rBar ^ 2)) ≠ 0 := mul_ne_zero hd0_ne hSM'
  -- Express the u-equation as A uNext = rhsU + (wNext / rBar) • (dt • M gBar)
  have hu_iff :
      vBDF2Diff dt ρ uNext uCurr uPrev = M (ssavChemPotential L Enl G C S uNext uBar wNext) ↔
        uNext = u0 + (wNext / rBar) • vG := by
    have hscale :
        vBDF2Diff dt ρ uNext uCurr uPrev = M (ssavChemPotential L Enl G C S uNext uBar wNext) ↔
          d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
            dt • M (ssavChemPotential L Enl G C S uNext uBar wNext) := by
      constructor
      · intro h
        simpa [d0] using
          (smul_vBDF2Diff_of_ne_zero hdt.ne' ρ uNext uCurr uPrev).symm.trans (congrArg (dt • ·) h)
      · intro h
        rw [vBDF2Diff_def, show vBDF2Coeff0 ρ = d0 from rfl, h, smul_smul,
          inv_mul_cancel₀ hdt.ne', one_smul]
    have hA_eq :
        d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
            dt • M (ssavChemPotential L Enl G C S uNext uBar wNext) ↔
          A uNext = rhsU + (wNext / rBar) • (dt • M gBar) := by
      have hM_expand :
          dt • M (ssavChemPotential L Enl G C S uNext uBar wNext) =
            dt • M (L uNext + S • uNext) + (wNext / rBar) • (dt • M gBar) - (dt * S) • M uBar := by
        rw [ssavChemPotential_def, ssavRatio_def]
        simp only [map_add, map_sub, map_smul]
        module
      rw [hM_expand]
      change d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev = _ ↔
        ssavLinearOp M L S dt ρ uNext = rhsU + (wNext / rBar) • (dt • M gBar)
      rw [ssavLinearOp_apply]
      dsimp only [d0, rhsU]
      constructor <;> intro h
      · calc
          vBDF2Coeff0 ρ • uNext - dt • M (L uNext + S • uNext)
            = (vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) -
                dt • M (L uNext + S • uNext) -
                (vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := by module
          _ = -(vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) - (dt * S) • M uBar +
                (wNext / rBar) • (dt • M gBar) := by rw [h]; module
      · calc
          vBDF2Coeff0 ρ • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev
            = (vBDF2Coeff0 ρ • uNext - dt • M (L uNext + S • uNext)) +
                dt • M (L uNext + S • uNext) +
                (vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := by module
          _ = dt • M (L uNext + S • uNext) + (wNext / rBar) • (dt • M gBar) -
                (dt * S) • M uBar := by rw [h]; module
    rw [hscale, hA_eq]
    have hinv_rhs : A (u0 + (wNext / rBar) • vG) = rhsU + (wNext / rBar) • (dt • M gBar) := by
      dsimp only [u0, vG]
      rw [map_add, map_smul, hA.self_apply_inverse, hA.self_apply_inverse]
    constructor
    · intro hAu
      exact hA.injective (hAu.trans hinv_rhs.symm)
    · rintro rfl
      exact hinv_rhs
  -- Now analyze the scalar w-equation given uNext = u0 + (wNext / rBar) • vG
  constructor
  · rintro ⟨hu, hw⟩
    have hu_sol : uNext = u0 + (wNext / rBar) • vG := hu_iff.mp hu
    have hw_scale : d0 * wNext - rhsW =
        (1 / (2 * rBar)) * inner ℝ gBar (d0 • uNext + vBDF2Coeff1 ρ • uCurr +
          vBDF2Coeff2 ρ • uPrev) := by
      have h1 : dt * vBDF2Diff dt ρ wNext wCurr wPrev = d0 * wNext - rhsW := by
        have hs := smul_vBDF2Diff_of_ne_zero (E := ℝ) hdt.ne' ρ wNext wCurr wPrev
        simp only [smul_eq_mul] at hs
        rw [hs]
        dsimp only [d0, rhsW]
        ring
      have h2 : dt • vBDF2Diff dt ρ uNext uCurr uPrev =
          d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev :=
        smul_vBDF2Diff_of_ne_zero hdt.ne' ρ uNext uCurr uPrev
      calc
        d0 * wNext - rhsW = dt * vBDF2Diff dt ρ wNext wCurr wPrev := h1.symm
        _ = dt * ((1 / (2 * rBar)) * inner ℝ gBar (vBDF2Diff dt ρ uNext uCurr uPrev)) := by
            rw [hw]
        _ = (1 / (2 * rBar)) * inner ℝ gBar (dt • vBDF2Diff dt ρ uNext uCurr uPrev) := by
            rw [inner_smul_right]; ring
        _ = (1 / (2 * rBar)) *
              inner ℝ gBar (d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := by
            rw [h2]
    have hinner_decomp :
        inner ℝ gBar (d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) =
          γ0 + (d0 * wNext / rBar) * γ1 := by
      have hvec : d0 • uNext + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
          (d0 • u0 + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) +
            (d0 * wNext / rBar) • vG := by
        rw [hu_sol, mul_div_assoc]
        module
      rw [hvec, inner_add_right, inner_smul_right]
    rw [hinner_decomp] at hw_scale
    have hw_lin : wNext * (d0 * (1 - γ1 / (2 * rBar ^ 2))) = rhsW + γ0 / (2 * rBar) := by
      have halg :
          (1 / (2 * rBar)) * (γ0 + (d0 * wNext / rBar) * γ1) =
            γ0 / (2 * rBar) + wNext * d0 * (γ1 / (2 * rBar ^ 2)) := by
        field_simp [hr_ne]
      linarith
    have hw_sol : wNext = (rhsW + γ0 / (2 * rBar)) / (d0 * (1 - γ1 / (2 * rBar ^ 2))) :=
      (eq_div_iff hden_ne).mpr hw_lin
    rw [Prod.mk.injEq]
    refine ⟨?_, hw_sol⟩
    rw [hu_sol, hw_sol]
    rfl
  · intro hpair
    rw [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    let wSol := (rhsW + γ0 / (2 * rBar)) / (d0 * (1 - γ1 / (2 * rBar ^ 2)))
    let uSol := u0 + (wSol / rBar) • vG
    have hu_ok : vBDF2Diff dt ρ uSol uCurr uPrev =
        M (ssavChemPotential L Enl G C S uSol uBar wSol) :=
      hu_iff.mpr rfl
    refine ⟨hu_ok, ?_⟩
    have hw_lin : wSol * (d0 * (1 - γ1 / (2 * rBar ^ 2))) = rhsW + γ0 / (2 * rBar) :=
      div_mul_cancel₀ _ hden_ne
    have hinner_decomp :
        inner ℝ gBar (d0 • uSol + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) =
          γ0 + (d0 * wSol / rBar) * γ1 := by
      have hvec : d0 • uSol + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
          (d0 • u0 + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) +
            (d0 * wSol / rBar) • vG := by
        dsimp only [uSol]
        rw [mul_div_assoc]
        module
      rw [hvec, inner_add_right, inner_smul_right]
    have hw_scale : d0 * wSol - rhsW =
        (1 / (2 * rBar)) *
          inner ℝ gBar (d0 • uSol + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) := by
      rw [hinner_decomp]
      have halg :
          (1 / (2 * rBar)) * (γ0 + (d0 * wSol / rBar) * γ1) =
            γ0 / (2 * rBar) + wSol * d0 * (γ1 / (2 * rBar ^ 2)) := by
        field_simp [hr_ne]
      linarith
    have h2 : d0 • uSol + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
        dt • vBDF2Diff dt ρ uSol uCurr uPrev :=
      (smul_vBDF2Diff_of_ne_zero hdt.ne' ρ uSol uCurr uPrev).symm
    rw [vBDF2Diff_def]
    simp only [smul_eq_mul]
    have lhs_eq : d0 * wSol + vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev = d0 * wSol - rhsW := by
      dsimp only [rhsW]; ring
    change dt⁻¹ * (d0 * wSol + vBDF2Coeff1 ρ * wCurr + vBDF2Coeff2 ρ * wPrev) =
      (1 / (2 * rBar)) * inner ℝ gBar (vBDF2Diff dt ρ uSol uCurr uPrev)
    rw [lhs_eq, hw_scale, h2, inner_smul_right]
    field_simp [hdt.ne', hr_ne]

/-- **Regime (a): General Small-`dt` Constructive Solvability** on any real Hilbert space without
spectral sign assumptions on `M` or `L`: whenever `0 ≤ ρ`, `0 < c₀ ≤ Enl uBar + C`,
`‖G uBar‖ ≤ M_G`, and `0 < dt ≤ ssavSmallStepBound M L S c₀ M_G`, the SSAV--$\mathrm{vBDF}2$ step
has a unique solution, given explicitly by `ssavShermanMorrisonSolve` (and `ssavvBDF2Step`). -/
theorem existsUnique_isSSAVvBDF2Step_of_small_dt [CompleteSpace H]
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {C S dt ρ c₀ M_G : ℝ}
    {uCurr uPrev : H} {wCurr wPrev : ℝ}
    (hdt_pos : 0 < dt) (hρ : 0 ≤ ρ) (hc₀_pos : 0 < c₀)
    (hEnl_lb : c₀ ≤ Enl (vBDF2Extrap ρ uCurr uPrev) + C)
    (hG_bound : ‖G (vBDF2Extrap ρ uCurr uPrev)‖ ≤ M_G)
    (hdt_le : dt ≤ ssavSmallStepBound M L S c₀ M_G) :
    (∃! p : H × ℝ, IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev p.1 p.2) ∧
      ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev =
        ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev ∧
      IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev
        (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev).1
        (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev).2 := by
  let uBar := vBDF2Extrap ρ uCurr uPrev
  let K := M.comp (L + S • ContinuousLinearMap.id ℝ H)
  have hM_G_nn : 0 ≤ M_G := (norm_nonneg _).trans hG_bound
  have hd0_ge1 : 1 ≤ vBDF2Coeff0 ρ := one_le_vBDF2Coeff0 hρ
  have hd0_pos : 0 < vBDF2Coeff0 ρ := vBDF2Coeff0_pos hρ
  have hden_bound : 0 < ‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1 := by positivity
  have hdt_prod : dt * (‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1) ≤ 1 / 2 := by
    rw [ssavSmallStepBound_def] at hdt_le
    calc
      dt * (‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1)
        ≤ (1 / (2 * (‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1))) * (‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1) :=
          mul_le_mul_of_nonneg_right hdt_le hden_bound.le
      _ = 1 / 2 := by field_simp [hden_bound.ne']
  -- Bound ‖(dt / d0) • K‖ ≤ 1/2 < 1 and invert 1 - B via Neumann series
  let B : H →L[ℝ] H := (dt / vBDF2Coeff0 ρ) • K
  have hB_half : ‖B‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hdt_pos hd0_pos)]
    have hdiv_le : dt / vBDF2Coeff0 ρ ≤ dt :=
      div_le_self hdt_pos.le hd0_ge1
    calc
      (dt / vBDF2Coeff0 ρ) * ‖K‖ ≤ dt * ‖K‖ :=
        mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg K)
      _ ≤ dt * (‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1) := by
        have hk_le : ‖K‖ ≤ ‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1 := by
          have hm : 0 ≤ ‖M‖ * M_G ^ 2 / c₀ := by positivity
          linarith
        exact mul_le_mul_of_nonneg_left hk_le hdt_pos.le
      _ ≤ 1 / 2 := hdt_prod
  have hB_lt1 : ‖B‖ < 1 := hB_half.trans_lt (by norm_num)
  let U1 : (H →L[ℝ] H)ˣ := Units.oneSub B hB_lt1
  let inv1 : H →L[ℝ] H := ↑U1⁻¹
  have hinv1_norm : ‖inv1‖ ≤ 2 := by
    change ‖∑' n : ℕ, B ^ n‖ ≤ 2
    have h1_le : ‖(1 : H →L[ℝ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hpow_le : ∀ n : ℕ, ‖B ^ n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
      induction n with
      | zero => simpa using h1_le
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (norm_mul_le (B ^ n) B).trans (mul_le_mul ih hB_half (norm_nonneg B) (by positivity))
    calc
      ‖∑' n : ℕ, B ^ n‖ ≤ ∑' n : ℕ, ‖B ^ n‖ :=
        norm_tsum_le_tsum_norm
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) hpow_le)
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        Summable.tsum_le_tsum hpow_le
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) hpow_le)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  -- Scale by vBDF2Coeff0 ρ to obtain explicit inverse of A = ssavLinearOp M L S dt ρ
  let A := ssavLinearOp M L S dt ρ
  let Ainv : H →L[ℝ] H := (vBDF2Coeff0 ρ)⁻¹ • inv1
  have hA_eq_smul : A = vBDF2Coeff0 ρ • (1 - B) := by
    ext x
    change ssavLinearOp M L S dt ρ x = vBDF2Coeff0 ρ • (x - (dt / vBDF2Coeff0 ρ) • K x)
    rw [ssavLinearOp_apply, smul_sub, smul_smul, mul_div_cancel₀ _ hd0_pos.ne']
    rfl
  have hcomp1 : A.comp Ainv = ContinuousLinearMap.id ℝ H := by
    change A * Ainv = 1
    rw [hA_eq_smul]
    change (vBDF2Coeff0 ρ • (U1 : H →L[ℝ] H)) * ((vBDF2Coeff0 ρ)⁻¹ • (↑U1⁻¹ : H →L[ℝ] H)) = 1
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hd0_pos.ne', one_smul, Units.mul_inv]
  have hcomp2 : Ainv.comp A = ContinuousLinearMap.id ℝ H := by
    change Ainv * A = 1
    rw [hA_eq_smul]
    change ((vBDF2Coeff0 ρ)⁻¹ • (↑U1⁻¹ : H →L[ℝ] H)) * (vBDF2Coeff0 ρ • (U1 : H →L[ℝ] H)) = 1
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hd0_pos.ne', one_smul, Units.inv_mul]
  have hA_inv : A.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hcomp1 hcomp2
  have hAinv_eq : A.inverse = Ainv := ContinuousLinearMap.inverse_eq hcomp1 hcomp2
  have hAinv_norm : ‖A.inverse‖ ≤ 2 := by
    rw [hAinv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd0_pos)]
    have hinv_le1 : (vBDF2Coeff0 ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd0_ge1
    calc
      (vBDF2Coeff0 ρ)⁻¹ * ‖inv1‖ ≤ 1 * 2 :=
        mul_le_mul hinv_le1 hinv1_norm (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hpos_uBar : 0 < Enl uBar + C := hc₀_pos.trans_le hEnl_lb
  have hr_sq : (savAuxVar Enl C uBar) ^ 2 = Enl uBar + C := sq_savAuxVar hpos_uBar.le
  have hSM_bound :
      |inner ℝ (G uBar) (A.inverse (dt • M (G uBar)))| /
        (2 * (savAuxVar Enl C uBar) ^ 2) ≤ 1 / 2 := by
    have hnum_le :
        |inner ℝ (G uBar) (A.inverse (dt • M (G uBar)))| ≤ 2 * dt * ‖M‖ * M_G ^ 2 := by
      calc
        |inner ℝ (G uBar) (A.inverse (dt • M (G uBar)))|
          ≤ ‖G uBar‖ * ‖A.inverse (dt • M (G uBar))‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖G uBar‖ * (‖A.inverse‖ * ‖dt • M (G uBar)‖) :=
            mul_le_mul_of_nonneg_left (A.inverse.le_opNorm _) (norm_nonneg _)
        _ ≤ M_G * (2 * (dt * (‖M‖ * M_G))) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt_pos]
            have hM_le : ‖M (G uBar)‖ ≤ ‖M‖ * M_G :=
              (M.le_opNorm (G uBar)).trans (mul_le_mul_of_nonneg_left hG_bound (norm_nonneg M))
            gcongr
        _ = 2 * dt * ‖M‖ * M_G ^ 2 := by ring
    have hden_ge : 2 * c₀ ≤ 2 * (savAuxVar Enl C uBar) ^ 2 := by linarith [hr_sq]
    calc
      |inner ℝ (G uBar) (A.inverse (dt • M (G uBar)))| / (2 * (savAuxVar Enl C uBar) ^ 2)
        ≤ (2 * dt * ‖M‖ * M_G ^ 2) / (2 * (savAuxVar Enl C uBar) ^ 2) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (2 * dt * ‖M‖ * M_G ^ 2) / (2 * c₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = dt * (‖M‖ * M_G ^ 2 / c₀) := by field_simp [hc₀_pos.ne']
      _ ≤ dt * (‖K‖ + ‖M‖ * M_G ^ 2 / c₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg K]) hdt_pos.le
      _ ≤ 1 / 2 := hdt_prod
  have hSM_ne :
      1 - inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) /
        (2 * (savAuxVar Enl C uBar) ^ 2) ≠ 0 := by
    have hle :
        inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) / (2 * (savAuxVar Enl C uBar) ^ 2) ≤
          1 / 2 := by
      have habs := le_abs_self (inner ℝ (G uBar) (A.inverse (dt • M (G uBar))))
      have hdiv := div_le_div_of_nonneg_right habs
        (by positivity : 0 ≤ 2 * (savAuxVar Enl C uBar) ^ 2)
      exact hdiv.trans hSM_bound
    linarith
  let sol := ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev
  have hequiv := fun uN wN ↦
    isSSAVvBDF2Step_iff_eq_shermanMorrison (wCurr := wCurr) (wPrev := wPrev)
      hdt_pos hρ hpos_uBar hA_inv hSM_ne uN wN
  have hsol_sat : IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev sol.1 sol.2 :=
    (hequiv sol.1 sol.2).mpr rfl
  have hstep_eq : ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev = sol := by
    simp only [ssavvBDF2Step, sol, hsol_sat, ↓reduceIte]
  refine ⟨⟨sol, hsol_sat, fun p hp ↦ (hequiv p.1 p.2).mp hp⟩, hstep_eq, ?_⟩
  rw [hstep_eq]
  exact hsol_sat

/-- Lax--Milgram / coercivity invertibility of `ssavLinearOp M L S dt ρ` for ALL `dt ≥ 0, ρ ≥ 0`
whenever `-M.comp (L + S • id)` is non-negative (`0 ≤ inner ℝ x (-M (L x + S • x))`). -/
theorem isInvertible_ssavLinearOp_of_nonneg [CompleteSpace H]
    {M L : H →L[ℝ] H} {S dt ρ : ℝ} (hdt : 0 ≤ dt) (hρ : 0 ≤ ρ)
    (hpos_op : ∀ x : H, 0 ≤ inner ℝ x (-M (L x + S • x))) :
    (ssavLinearOp M L S dt ρ).IsInvertible := by
  let A := ssavLinearOp M L S dt ρ
  have hd0_pos : 0 < vBDF2Coeff0 ρ := vBDF2Coeff0_pos hρ
  have hcoercive : ∀ x : H, ‖x‖ ^ 2 * vBDF2Coeff0 ρ ≤ ‖inner ℝ (A x) x‖ := fun x ↦ by
    have hinner : vBDF2Coeff0 ρ * ‖x‖ ^ 2 ≤ inner ℝ (A x) x := by
      rw [real_inner_comm]
      change vBDF2Coeff0 ρ * ‖x‖ ^ 2 ≤ inner ℝ x (ssavLinearOp M L S dt ρ x)
      rw [ssavLinearOp_apply, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hterm : 0 ≤ dt * inner ℝ x (-M (L x + S • x)) := mul_nonneg hdt (hpos_op x)
      rw [inner_neg_right] at hterm
      linarith
    calc
      ‖x‖ ^ 2 * vBDF2Coeff0 ρ = vBDF2Coeff0 ρ * ‖x‖ ^ 2 := mul_comm _ _
      _ ≤ inner ℝ (A x) x := hinner
      _ ≤ |inner ℝ (A x) x| := le_abs_self _
      _ = ‖inner ℝ (A x) x‖ := (Real.norm_eq_abs _).symm
  have hunit : IsUnit A :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A
      (c := ⟨vBDF2Coeff0 ρ, hd0_pos.le⟩) (by exact_mod_cast hd0_pos) hcoercive
  obtain ⟨u, hu⟩ := hunit
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ H u, ?_⟩
  ext x
  exact ContinuousLinearMap.ext_iff.mp hu x

/-- **Regime (b): Unconditional Arbitrary-`dt > 0` Dissipative Solvability** on a Hilbert space:
when `-M.comp (L + S • id)` is non-negative (`∀ x, 0 ≤ inner ℝ x (-M (L x + S • x))`), the
resolvent action on `M` is non-positive (`∀ b, inner ℝ b (A.inverse (M b)) ≤ 0`), and
`0 < Enl uBar + C`, the SSAV--$\mathrm{vBDF}2$ step is uniquely solvable for ALL `dt > 0` and ALL
`ρ ≥ 0`! -/
theorem existsUnique_isSSAVvBDF2Step_of_dissipative [CompleteSpace H]
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {C S dt ρ : ℝ}
    {uCurr uPrev : H} {wCurr wPrev : ℝ}
    (hdt : 0 < dt) (hρ : 0 ≤ ρ)
    (hpos_uBar : 0 < Enl (vBDF2Extrap ρ uCurr uPrev) + C)
    (hpos_op : ∀ x : H, 0 ≤ inner ℝ x (-M (L x + S • x)))
    (hdiss : ∀ b : H, inner ℝ b ((ssavLinearOp M L S dt ρ).inverse (M b)) ≤ 0) :
    (∃! p : H × ℝ, IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev p.1 p.2) ∧
      ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev =
        ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev ∧
      IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev
        (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev).1
        (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev).2 := by
  let uBar := vBDF2Extrap ρ uCurr uPrev
  let A := ssavLinearOp M L S dt ρ
  have hA_inv : A.IsInvertible := isInvertible_ssavLinearOp_of_nonneg hdt.le hρ hpos_op
  have hγ1_nonpos : inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) ≤ 0 := by
    rw [map_smul, inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hdt.le (hdiss (G uBar))
  have hSM_ge1 :
      1 ≤ 1 - inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) /
        (2 * (savAuxVar Enl C uBar) ^ 2) := by
    have hdiv_nonpos :
        inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) / (2 * (savAuxVar Enl C uBar) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hγ1_nonpos (by positivity)
    linarith
  have hSM_ne :
      1 - inner ℝ (G uBar) (A.inverse (dt • M (G uBar))) /
        (2 * (savAuxVar Enl C uBar) ^ 2) ≠ 0 := by linarith
  let sol := ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev
  have hequiv := fun uN wN ↦
    isSSAVvBDF2Step_iff_eq_shermanMorrison (wCurr := wCurr) (wPrev := wPrev)
      hdt hρ hpos_uBar hA_inv hSM_ne uN wN
  have hsol_sat : IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev sol.1 sol.2 :=
    (hequiv sol.1 sol.2).mpr rfl
  have hstep_eq : ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev = sol := by
    simp only [ssavvBDF2Step, sol, hsol_sat, ↓reduceIte]
  refine ⟨⟨sol, hsol_sat, fun p hp ↦ (hequiv p.1 p.2).mp hp⟩, hstep_eq, ?_⟩
  rw [hstep_eq]
  exact hsol_sat

/-- Elementary real-Hilbert-space operator positivity lemma: if `P, Q : H →L[ℝ] H` are symmetric
non-negative (`∀ x, 0 ≤ inner ℝ x (P x)` and `∀ x, 0 ≤ inner ℝ x (Q x)`) and commute (`P.comp Q =
Q.comp P`) on a complete real Hilbert space, then `P.comp Q` is symmetric non-negative. -/
private lemma nonneg_comp_of_commute [CompleteSpace H] {P Q : H →L[ℝ] H}
    (hPsym : P.IsSymmetric) (hPpos : ∀ x : H, 0 ≤ inner ℝ x (P x))
    (hQsym : Q.IsSymmetric) (hQpos : ∀ x : H, 0 ≤ inner ℝ x (Q x))
    (hcomm : P.comp Q = Q.comp P) :
    (P.comp Q).IsSymmetric ∧ ∀ x : H, 0 ≤ inner ℝ x ((P.comp Q) x) := by
  have hPQsym : (P.comp Q).IsSymmetric := fun x y ↦ by
    change inner ℝ (P (Q x)) y = inner ℝ x (P (Q y))
    rw [hPsym.apply_clm (Q x) y, hQsym.apply_clm x (P y)]
    change inner ℝ x ((Q.comp P) y) = inner ℝ x ((P.comp Q) y)
    rw [hcomm]
  refine ⟨hPQsym, fun x ↦ ?_⟩
  by_contra hneg
  push Not at hneg
  have hQx_nn : 0 ≤ inner ℝ x (Q x) := hQpos x
  let δ : ℝ := -inner ℝ x ((P.comp Q) x)
  have hδ_pos : 0 < δ := neg_pos.mpr hneg
  let ε : ℝ := δ / (2 * (inner ℝ x (Q x) + 1))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  let Pε : H →L[ℝ] H := P + ε • ContinuousLinearMap.id ℝ H
  let c_scale : ℝ := ‖P‖ + ε
  have hc_scale_pos : 0 < c_scale := by positivity
  let r : ℝ := 1 - ε / c_scale
  have hr_nn : 0 ≤ r := by
    dsimp only [r, c_scale]
    rw [sub_nonneg, div_le_one hc_scale_pos]
    linarith [norm_nonneg P]
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    linarith [div_pos hε_pos hc_scale_pos]
  let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - c_scale⁻¹ • Pε
  have hA_sym : A.IsSymmetric := fun u v ↦ by
    change inner ℝ (u - c_scale⁻¹ • (P u + ε • u)) v =
      inner ℝ u (v - c_scale⁻¹ • (P v + ε • v))
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, RCLike.conj_to_real]
    rw [hPsym.apply_clm u v]
  have hA_quad : ∀ z : H, |inner ℝ z (A z)| ≤ r * ‖z‖ ^ 2 := fun z ↦ by
    have hz_expand : inner ℝ z (A z) =
        ‖z‖ ^ 2 - c_scale⁻¹ * (inner ℝ z (P z) + ε * ‖z‖ ^ 2) := by
      change inner ℝ z (z - c_scale⁻¹ • (P z + ε • z)) = _
      rw [inner_sub_right, inner_smul_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hPz_le : inner ℝ z (P z) ≤ ‖P‖ * ‖z‖ ^ 2 := by
      calc
        inner ℝ z (P z) ≤ ‖z‖ * ‖P z‖ := real_inner_le_norm z (P z)
        _ ≤ ‖z‖ * (‖P‖ * ‖z‖) := mul_le_mul_of_nonneg_left (P.le_opNorm z) (norm_nonneg z)
        _ = ‖P‖ * ‖z‖ ^ 2 := by ring
    have hlow : 0 ≤ inner ℝ z (A z) := by
      rw [hz_expand, sub_nonneg]
      calc
        c_scale⁻¹ * (inner ℝ z (P z) + ε * ‖z‖ ^ 2)
          ≤ c_scale⁻¹ * ((‖P‖ + ε) * ‖z‖ ^ 2) := by
            gcongr; linarith
        _ = ‖z‖ ^ 2 := by dsimp only [c_scale]; field_simp [hc_scale_pos.ne']
    have hhigh : inner ℝ z (A z) ≤ r * ‖z‖ ^ 2 := by
      rw [hz_expand]
      have hPz_nn : 0 ≤ inner ℝ z (P z) := hPpos z
      have h1 : c_scale⁻¹ * (ε * ‖z‖ ^ 2) ≤ c_scale⁻¹ * (inner ℝ z (P z) + ε * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc_scale_pos.le)
      dsimp only [r]
      calc
        ‖z‖ ^ 2 - c_scale⁻¹ * (inner ℝ z (P z) + ε * ‖z‖ ^ 2)
          ≤ ‖z‖ ^ 2 - c_scale⁻¹ * (ε * ‖z‖ ^ 2) := by linarith
        _ = (1 - ε / c_scale) * ‖z‖ ^ 2 := by ring
    rw [abs_of_nonneg hlow]
    exact hhigh
  -- Polarization + parallelogram law gives ‖A‖ ≤ r
  have hA_norm : ‖A‖ ≤ r := by
    refine A.opNorm_le_bound hr_nn fun z ↦ ?_
    by_cases hz : ‖z‖ = 0
    · rw [norm_eq_zero.mp hz, map_zero, norm_zero, mul_zero]
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    by_cases hAz : ‖A z‖ = 0
    · rw [hAz]; positivity
    have hAz_pos : 0 < ‖A z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAz)
    let u := (‖A z‖)⁻¹ • A z
    let v := (‖z‖)⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAz_pos), inv_mul_cancel₀ hAz]
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ hz]
    have hpol : 4 * inner ℝ u (A v) =
        inner ℝ (u + v) (A (u + v)) - inner ℝ (u - v) (A (u - v)) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      have hsym_uv : inner ℝ v (A u) = inner ℝ u (A v) := by
        rw [real_inner_comm (A u) v, hA_sym.apply_clm u v]
      linarith
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      have hp := parallelogram_law_with_norm ℝ u v
      rw [hu_norm, hv_norm] at hp
      linarith
    have h4 : 4 * inner ℝ u (A v) ≤ 4 * r := by
      calc
        4 * inner ℝ u (A v)
          ≤ |inner ℝ (u + v) (A (u + v))| + |inner ℝ (u - v) (A (u - v))| := by
            linarith [le_abs_self (inner ℝ (u + v) (A (u + v))),
              neg_le_abs (inner ℝ (u - v) (A (u - v))), hpol]
        _ ≤ r * ‖u + v‖ ^ 2 + r * ‖u - v‖ ^ 2 := add_le_add (hA_quad (u + v)) (hA_quad (u - v))
        _ = r * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
        _ = 4 * r := by rw [hpar]; ring
    have huv_val : inner ℝ u (A v) = ‖A z‖ / ‖z‖ := by
      dsimp only [u, v]
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      field_simp [hAz, hz]
    rw [huv_val] at h4
    exact (div_le_iff₀ hz_pos).mp (by linarith)
  have hA_comm : A.comp Q = Q.comp A := by
    ext y
    change Q y - c_scale⁻¹ • (P (Q y) + ε • Q y) = Q (y - c_scale⁻¹ • (P y + ε • y))
    simp only [map_sub, map_smul, map_add]
    have hPQy : P (Q y) = Q (P y) := ContinuousLinearMap.ext_iff.mp hcomm y
    rw [hPQy]
  let S_set : Set (H →L[ℝ] H) :=
    {U | ‖U‖ ≤ r ∧ U.IsSymmetric ∧ U.comp Q = Q.comp U}
  have hS_closed : IsClosed S_set := by
    have hc1 : IsClosed {U : H →L[ℝ] H | ‖U‖ ≤ r} := isClosed_le continuous_norm continuous_const
    have hc2 : IsClosed {U : H →L[ℝ] H | U.IsSymmetric} := by
      have heq : {U : H →L[ℝ] H | U.IsSymmetric} =
          ⋂ (a : H) (b : H), {U : H →L[ℝ] H | inner ℝ (U a) b = inner ℝ a (U b)} := by
        ext U; simp [LinearMap.IsSymmetric]
      rw [heq]
      refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq ?_ ?_
      · exact Continuous.inner (ContinuousLinearMap.apply ℝ H a).continuous continuous_const
      · exact Continuous.inner continuous_const (ContinuousLinearMap.apply ℝ H b).continuous
    have hc3 : IsClosed {U : H →L[ℝ] H | U.comp Q = Q.comp U} :=
      isClosed_eq ((ContinuousLinearMap.compL ℝ H H H).flip Q).continuous
        (ContinuousLinearMap.compL ℝ H H H Q).continuous
    exact hc1.inter (hc2.inter hc3)
  let Φ : (H →L[ℝ] H) → (H →L[ℝ] H) := fun U ↦ (1 / 2 : ℝ) • (A + U.comp U)
  have hΦ_maps : Set.MapsTo Φ S_set S_set := by
    rintro U ⟨hUr, hUsym, hUcomm⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Φ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hUU : ‖U.comp U‖ ≤ r ^ 2 :=
        (U.opNorm_comp_le U).trans (by nlinarith [norm_nonneg U])
      have hsum : ‖A + U.comp U‖ ≤ r + r ^ 2 := (norm_add_le _ _).trans (add_le_add hA_norm hUU)
      nlinarith
    · intro a b
      change inner ℝ ((1 / 2 : ℝ) • (A a + U (U a))) b =
        inner ℝ a ((1 / 2 : ℝ) • (A b + U (U b)))
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left, inner_add_right,
        hA_sym.apply_clm a b, hUsym.apply_clm (U a) b, hUsym.apply_clm a (U b)]
    · ext y
      change (1 / 2 : ℝ) • (A (Q y) + U (U (Q y))) = Q ((1 / 2 : ℝ) • (A y + U (U y)))
      simp only [map_smul, map_add]
      have hAy : A (Q y) = Q (A y) := ContinuousLinearMap.ext_iff.mp hA_comm y
      have hUy1 : U (Q y) = Q (U y) := ContinuousLinearMap.ext_iff.mp hUcomm y
      have hUy2 : U (Q (U y)) = Q (U (U y)) := ContinuousLinearMap.ext_iff.mp hUcomm (U y)
      rw [hAy, hUy1, hUy2]
  have : CompleteSpace S_set := hS_closed.completeSpace_coe
  let rNN : NNReal := ⟨r, hr_nn⟩
  have hΦ_contr : ContractingWith rNN (hΦ_maps.restrict Φ S_set S_set) := by
    refine ⟨hr_lt1, LipschitzWith.of_dist_le_mul fun ⟨U, hU⟩ ⟨V, hV⟩ ↦ ?_⟩
    have hd_eq : dist (hΦ_maps.restrict Φ S_set S_set ⟨U, hU⟩)
        (hΦ_maps.restrict Φ S_set S_set ⟨V, hV⟩) = ‖Φ U - Φ V‖ :=
      (Subtype.dist_eq _ _).trans (dist_eq_norm (Φ U) (Φ V))
    have hd_uv : dist (⟨U, hU⟩ : S_set) ⟨V, hV⟩ = ‖U - V‖ :=
      (Subtype.dist_eq _ _).trans (dist_eq_norm U V)
    rw [hd_eq, hd_uv]
    change ‖Φ U - Φ V‖ ≤ r * ‖U - V‖
    have hdiff : Φ U - Φ V = (1 / 2 : ℝ) • (U.comp (U - V) + (U - V).comp V) := by
      ext z
      change (1 / 2 : ℝ) • (A z + U (U z)) - (1 / 2 : ℝ) • (A z + V (V z)) =
        (1 / 2 : ℝ) • (U ((U - V) z) + (U - V) (V z))
      have hUVz : (U - V) z = U z - V z := rfl
      have hUVVz : (U - V) (V z) = U (V z) - V (V z) := rfl
      rw [hUVz, hUVVz, map_sub]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h1 : ‖U.comp (U - V)‖ ≤ r * ‖U - V‖ :=
      (U.opNorm_comp_le (U - V)).trans (mul_le_mul_of_nonneg_right hU.1 (norm_nonneg _))
    have h2 : ‖(U - V).comp V‖ ≤ ‖U - V‖ * r :=
      ((U - V).opNorm_comp_le V).trans (mul_le_mul_of_nonneg_left hV.1 (norm_nonneg _))
    linarith [norm_add_le (U.comp (U - V)) ((U - V).comp V)]
  have h0_mem : (0 : H →L[ℝ] H) ∈ S_set :=
    ⟨by simp [hr_nn], LinearMap.IsSymmetric.zero, by ext; simp⟩
  obtain ⟨⟨U, hU_mem⟩, hfp, -, -⟩ :=
    hΦ_contr.exists_fixedPoint ⟨0, h0_mem⟩ (edist_ne_top _ _)
  have hU_eq : Φ U = U := congrArg Subtype.val hfp
  let R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - U
  have hR_sq : R.comp R = c_scale⁻¹ • Pε := by
    ext z
    have hUz : (1 / 2 : ℝ) • (A z + U (U z)) = U z := ContinuousLinearMap.ext_iff.mp hU_eq z
    have h2Uz : (2 : ℝ) • U z = (z - c_scale⁻¹ • Pε z) + U (U z) := by
      have h := congrArg ((2 : ℝ) • ·) hUz.symm
      rw [smul_smul] at h
      norm_num at h
      exact h
    change (z - U z) - U (z - U z) = c_scale⁻¹ • Pε z
    have hlin : (z - U z) - U (z - U z) = z - (2 : ℝ) • U z + U (U z) := by
      rw [map_sub]; module
    rw [hlin, h2Uz]
    module
  have hR_sym : R.IsSymmetric := LinearMap.IsSymmetric.id.sub hU_mem.2.1
  have hR_comm : R.comp Q = Q.comp R := by
    ext z
    change Q z - U (Q z) = Q (z - U z)
    have hUQz : U (Q z) = Q (U z) := ContinuousLinearMap.ext_iff.mp hU_mem.2.2 z
    rw [map_sub, hUQz]
  have hPεQ_nn : 0 ≤ inner ℝ x ((Pε.comp Q) x) := by
    have h1 : c_scale⁻¹ * inner ℝ x ((Pε.comp Q) x) = inner ℝ (R x) (Q (R x)) := by
      calc
        c_scale⁻¹ * inner ℝ x ((Pε.comp Q) x)
          = inner ℝ x ((c_scale⁻¹ • Pε) (Q x)) := by
              change c_scale⁻¹ * inner ℝ x (Pε (Q x)) = inner ℝ x (c_scale⁻¹ • Pε (Q x))
              rw [inner_smul_right]
        _ = inner ℝ x ((R.comp R) (Q x)) := by rw [hR_sq]
        _ = inner ℝ (R x) (R (Q x)) := by
              change inner ℝ x (R (R (Q x))) = _
              rw [← hR_sym.apply_clm x (R (Q x)), real_inner_comm]
        _ = inner ℝ (R x) (Q (R x)) := by
              have hRQx : R (Q x) = Q (R x) := ContinuousLinearMap.ext_iff.mp hR_comm x
              rw [hRQx]
    have hQRx : 0 ≤ inner ℝ (R x) (Q (R x)) := hQpos (R x)
    nlinarith [inv_pos.mpr hc_scale_pos]
  have hexpand : inner ℝ x ((Pε.comp Q) x) =
      inner ℝ x ((P.comp Q) x) + ε * inner ℝ x (Q x) := by
    change inner ℝ x (P (Q x) + ε • Q x) = _
    rw [inner_add_right, inner_smul_right]
    rfl
  have hεQ_le : ε * inner ℝ x (Q x) ≤ δ / 2 := by
    dsimp only [ε]
    calc
      (δ / (2 * (inner ℝ x (Q x) + 1))) * inner ℝ x (Q x)
        ≤ (δ / (2 * (inner ℝ x (Q x) + 1))) * (inner ℝ x (Q x) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
      _ = δ / 2 := by field_simp [show inner ℝ x (Q x) + 1 ≠ 0 by positivity]
  linarith

/-- **Automatic Commuting-Operator Unconditional Solvability**: when `M` is symmetric non-positive,
`L + S • id` is symmetric non-negative, `M.comp L = L.comp M`, and `0 < Enl uBar + C`, both operator
hypotheses of `existsUnique_isSSAVvBDF2Step_of_dissipative` hold automatically, yielding unique
SSAV--$\mathrm{vBDF}2$ solvability for ALL `dt > 0` and ALL `ρ ≥ 0`! -/
theorem existsUnique_isSSAVvBDF2Step_of_commuting [CompleteSpace H]
    {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H} {C S dt ρ : ℝ}
    {uCurr uPrev : H} {wCurr wPrev : ℝ}
    (hdt : 0 < dt) (hρ : 0 ≤ ρ)
    (hpos_uBar : 0 < Enl (vBDF2Extrap ρ uCurr uPrev) + C)
    (hMsym : M.IsSymmetric) (hMnonpos : ∀ x : H, inner ℝ x (M x) ≤ 0)
    (hLSsym : (L + S • ContinuousLinearMap.id ℝ H).IsSymmetric)
    (hLSnonneg : ∀ x : H, 0 ≤ inner ℝ x ((L + S • ContinuousLinearMap.id ℝ H) x))
    (hcomm : M.comp L = L.comp M) :
    (∃! p : H × ℝ, IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev p.1 p.2) ∧
      ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev =
        ssavShermanMorrisonSolve M L Enl G C S dt ρ uCurr uPrev wCurr wPrev ∧
      IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev
        (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev).1
        (ssavvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev).2 := by
  let P := -M
  let Q := L + S • ContinuousLinearMap.id ℝ H
  have hPsym : P.IsSymmetric := fun a b ↦ by
    change inner ℝ (-M a) b = inner ℝ a (-M b)
    rw [inner_neg_left, inner_neg_right, hMsym.apply_clm a b]
  have hPpos : ∀ x : H, 0 ≤ inner ℝ x (P x) := fun x ↦ by
    change 0 ≤ inner ℝ x (-M x)
    rw [inner_neg_right]
    linarith [hMnonpos x]
  have hPQcomm : P.comp Q = Q.comp P := by
    ext x
    change -M (L x + S • x) = L (-M x) + S • (-M x)
    simp only [map_add, map_neg, map_smul]
    have hMLx : M (L x) = L (M x) := ContinuousLinearMap.ext_iff.mp hcomm x
    rw [hMLx]
    module
  obtain ⟨hPQsym, hPQpos⟩ := nonneg_comp_of_commute hPsym hPpos hLSsym hLSnonneg hPQcomm
  have hpos_op : ∀ x : H, 0 ≤ inner ℝ x (-M (L x + S • x)) := fun x ↦ hPQpos x
  let A := ssavLinearOp M L S dt ρ
  have hA_inv : A.IsInvertible := isInvertible_ssavLinearOp_of_nonneg hdt.le hρ hpos_op
  have hAsym : A.IsSymmetric := fun a b ↦ by
    change inner ℝ (ssavLinearOp M L S dt ρ a) b = inner ℝ a (ssavLinearOp M L S dt ρ b)
    rw [ssavLinearOp_apply, ssavLinearOp_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      RCLike.conj_to_real]
    have hPQab : inner ℝ (M (L a + S • a)) b = inner ℝ a (M (L b + S • b)) := by
      have h := hPQsym.apply_clm a b
      change inner ℝ (-M (L a + S • a)) b = inner ℝ a (-M (L b + S • b)) at h
      rw [inner_neg_left, inner_neg_right] at h
      linarith
    rw [hPQab]
  have hAinv_sym : A.inverse.IsSymmetric := fun x y ↦ by
    change inner ℝ (A.inverse x) y = inner ℝ x (A.inverse y)
    have hx := (hA_inv.self_apply_inverse x).symm
    have hy := (hA_inv.self_apply_inverse y).symm
    conv_lhs => rw [hy]
    conv_rhs => rw [hx]
    rw [← hAsym.apply_clm (A.inverse x) (A.inverse y)]
  have hAinv_pos : ∀ x : H, 0 ≤ inner ℝ x (A.inverse x) := fun x ↦ by
    let y := A.inverse x
    have hx : x = A y := (hA_inv.self_apply_inverse x).symm
    have hAy : inner ℝ x (A.inverse x) = inner ℝ y (A y) := by
      change inner ℝ x y = inner ℝ y (A y)
      rw [hx, real_inner_comm]
    rw [hAy, ssavLinearOp_apply]
    have h1 : inner ℝ y (vBDF2Coeff0 ρ • y - dt • M (L y + S • y)) =
        vBDF2Coeff0 ρ * ‖y‖ ^ 2 + dt * inner ℝ y (-M (L y + S • y)) := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        inner_neg_right]
      ring
    rw [h1]
    exact add_nonneg (mul_nonneg (vBDF2Coeff0_pos hρ).le (sq_nonneg _))
      (mul_nonneg hdt.le (hpos_op y))
  have hAP_comm : A.comp P = P.comp A := by
    ext x
    change ssavLinearOp M L S dt ρ (-M x) = -M (ssavLinearOp M L S dt ρ x)
    rw [ssavLinearOp_apply, ssavLinearOp_apply]
    simp only [map_neg, map_sub, map_smul, map_add]
    have hMLMx : M (L (M x)) = M (M (L x)) := by
      have hLM : L (M x) = M (L x) := (ContinuousLinearMap.ext_iff.mp hcomm x).symm
      rw [hLM]
    rw [hMLMx]
    module
  have hAinvP_comm : A.inverse.comp P = P.comp A.inverse := by
    ext x
    apply hA_inv.injective
    simp only [ContinuousLinearMap.comp_apply, hA_inv.self_apply_inverse]
    calc
      P x = P (A (A.inverse x)) := by rw [hA_inv.self_apply_inverse]
      _ = A (P (A.inverse x)) := (ContinuousLinearMap.ext_iff.mp hAP_comm (A.inverse x)).symm
  obtain ⟨-, hAinvP_pos⟩ := nonneg_comp_of_commute hAinv_sym hAinv_pos hPsym hPpos hAinvP_comm
  have hdiss : ∀ b : H, inner ℝ b (A.inverse (M b)) ≤ 0 := fun b ↦ by
    have h := hAinvP_pos b
    change 0 ≤ inner ℝ b (A.inverse (-M b)) at h
    rw [map_neg, inner_neg_right] at h
    linarith
  exact existsUnique_isSSAVvBDF2Step_of_dissipative hdt hρ hpos_uBar hpos_op hdiss

/-- **Exact Discrete Mass Conservation** for SSAV--$\mathrm{vBDF}2$: if `M` is symmetric and
annihilates `m₀` (`M m₀ = 0`), then for any `dt ≠ 0` and `0 ≤ ρ`, `inner ℝ m₀ uCurr = mass` and
`inner ℝ m₀ uPrev = mass` imply `inner ℝ m₀ uNext = mass` along any `IsSSAVvBDF2Step`. -/
theorem ssavvBDF2_mass_conservation {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {C S dt ρ mass : ℝ} {m₀ uCurr uPrev uNext : H} {wCurr wPrev wNext : ℝ}
    (hMsym : M.IsSymmetric) (hm₀ : M m₀ = 0) (hdt : dt ≠ 0) (hρ : 0 ≤ ρ)
    (hstep : IsSSAVvBDF2Step M L Enl G C S dt ρ uCurr uPrev wCurr wPrev uNext wNext)
    (hCurr : inner ℝ m₀ uCurr = mass) (hPrev : inner ℝ m₀ uPrev = mass) :
    inner ℝ m₀ uNext = mass := by
  have hu := hstep.1
  have hsmul := (smul_vBDF2Diff_of_ne_zero hdt ρ uNext uCurr uPrev).symm.trans
    (congrArg (dt • ·) hu)
  have hinner := congrArg (inner ℝ m₀) hsmul
  simp only [inner_add_right, inner_smul_right] at hinner
  rw [← hMsym.apply_clm m₀ _, hm₀, inner_zero_left, mul_zero, hCurr, hPrev] at hinner
  have hsum := vBDF2Coeff_sum_eq_zero (show 1 + ρ ≠ 0 by linarith)
  have hc0_ne : vBDF2Coeff0 ρ ≠ 0 := (vBDF2Coeff0_pos hρ).ne'
  have hlin : vBDF2Coeff0 ρ * (inner ℝ m₀ uNext - mass) = 0 := by
    calc
      vBDF2Coeff0 ρ * (inner ℝ m₀ uNext - mass)
        = (vBDF2Coeff0 ρ * inner ℝ m₀ uNext + vBDF2Coeff1 ρ * mass + vBDF2Coeff2 ρ * mass) -
            (vBDF2Coeff0 ρ + vBDF2Coeff1 ρ + vBDF2Coeff2 ρ) * mass := by ring
      _ = 0 - 0 * mass := by rw [hinner, hsum]
      _ = 0 := by ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hc0_ne)

/-- Exact discrete mass conservation for the BDF1 starter step `IsSSAVBDF1Step`. -/
theorem ssavBDF1_mass_conservation {M L : H →L[ℝ] H} {Enl : H → ℝ} {G : H → H}
    {C S dt mass : ℝ} {m₀ uCurr uNext : H} {wCurr wNext : ℝ}
    (hMsym : M.IsSymmetric) (hm₀ : M m₀ = 0) (hdt : dt ≠ 0)
    (hstep : IsSSAVBDF1Step M L Enl G C S dt uCurr wCurr uNext wNext)
    (hCurr : inner ℝ m₀ uCurr = mass) :
    inner ℝ m₀ uNext = mass :=
  ssavvBDF2_mass_conservation hMsym hm₀ hdt le_rfl
    ((isSSAVBDF1Step_iff_zero_ratio M L Enl G C S dt uCurr uCurr wCurr wCurr uNext wNext).mp hstep)
    hCurr hCurr

end SSAVScheme

end Papers.arxiv_2610_30454
