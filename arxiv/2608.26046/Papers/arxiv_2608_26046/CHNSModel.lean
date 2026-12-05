module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.TemamForm
public import Papers.arxiv_2608_26046.DiscreteOperators
public import Papers.arxiv_2608_26046.GaussGreenIBP

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuous CHNS Equations, Energy Dissipation Law, and Semi-Discrete IMEX Algorithm

Formalizes the matched-density Cahn--Hilliard--Navier--Stokes (CHNS) system,
Ginzburg--Landau free energy, continuous mass conservation and energy
dissipation law, and the second-order linear IMEX scheme (`\label{Algo-CHNS}`,
`\eqref{CHNS1}`--`\eqref{CHNS5}`) in both classical and weak Sobolev formulations from
`arXiv:2608.26046` (`CHNS_final.tex`, Section `\label{model}`).

## Main declarations

- **Free-energy potentials & functionals**: `bulkDoubleWell`, `bulkChemicalDeriv`,
  `auxChemFactor`, `ginzburgLandauEnergy`, `totalPhysicalEnergy`, `hasDerivAt_bulkDoubleWell`,
  `bulkChemicalDeriv_eq_mul_auxChemFactor`, `hasDerivAt_auxChemFactor_comp`.
- **Continuous CHNS system & dissipation**: `IsClassicalCHNS`,
  `IsClassicalCHNS.integral_phase_timeDeriv_eq_zero`,
  `IsClassicalCHNS.hasDerivAt_integral_phase_eq_zero`, `IsClassicalCHNS.energy_dissipation_law`.
- **Semi-discrete IMEX scheme**: `IsChnsSchemeStepClassical`,
  `IsChnsSchemeClassical`, `IsChnsSchemeStepWeak`, `IsChnsSchemeWeak`.
- **Discrete energy functionals**: `classicalSpatialEnergy`,
  `classicalInitialPairEnergyG`, `weakSpatialEnergy`, `weakInitialPairEnergyG`.

## Source correspondence

- `CHNS_final.tex` (Section `\label{model}`):
  - Free energy: `bulkDoubleWell`, `bulkChemicalDeriv`, `auxChemFactor`,
    `ginzburgLandauEnergy`, `totalPhysicalEnergy`.
  - Governing CHNS system & energy law:
    `IsClassicalCHNS`, `IsClassicalCHNS.integral_phase_timeDeriv_eq_zero`,
    `IsClassicalCHNS.hasDerivAt_integral_phase_eq_zero`, `IsClassicalCHNS.energy_dissipation_law`.
  - Three-level linear IMEX algorithm (`\label{Algo-CHNS}`, `\eqref{CHNS1}`--`\eqref{CHNS5}`):
    `IsChnsSchemeStepClassical`, `IsChnsSchemeClassical`, `IsChnsSchemeStepWeak`,
    `IsChnsSchemeWeak`, and discrete energy/dissipation functionals.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace Laplacian MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Ginzburg--Landau Free Energy and Double-Well Potential -/

section FreeEnergy

/-- Double-well bulk free-energy density $F(\phi) = \frac{1}{4\eta^2}(\phi^2 - 1)^2$. -/
def bulkDoubleWell (η φ : ℝ) : ℝ :=
  (1 / (4 * η ^ 2)) * (φ ^ 2 - 1) ^ 2

/-- Definitional unfolding of `bulkDoubleWell`. -/
theorem bulkDoubleWell_def (η φ : ℝ) :
    bulkDoubleWell η φ = (1 / (4 * η ^ 2)) * (φ ^ 2 - 1) ^ 2 := by rfl

/-- Nonnegativity of the double-well bulk free-energy density `bulkDoubleWell η φ`. -/
theorem bulkDoubleWell_nonneg (η φ : ℝ) : 0 ≤ bulkDoubleWell η φ := by
  rw [bulkDoubleWell_def]; positivity

/-- The double-well bulk energy vanishes at pure phases $\phi = \pm 1$ whenever $\eta \ne 0$. -/
@[simp, grind =]
theorem bulkDoubleWell_one (η : ℝ) : bulkDoubleWell η 1 = 0 := by
  simp [bulkDoubleWell_def]

@[simp, grind =]
theorem bulkDoubleWell_neg_one (η : ℝ) : bulkDoubleWell η (-1) = 0 := by
  simp [bulkDoubleWell_def]

/-- Derivative $f(\phi) = F'(\phi) = \frac{1}{\eta^2}\phi(\phi^2 - 1)$ of the double-well bulk
potential. -/
def bulkChemicalDeriv (η φ : ℝ) : ℝ :=
  (1 / η ^ 2) * φ * (φ ^ 2 - 1)

/-- Definitional unfolding of `bulkChemicalDeriv`. -/
theorem bulkChemicalDeriv_def (η φ : ℝ) :
    bulkChemicalDeriv η φ = (1 / η ^ 2) * φ * (φ ^ 2 - 1) := by rfl

/-- Auxiliary chemical-potential factor $q(\phi) = \frac{1}{\eta^2}(\phi^2 - 1)$ satisfying
$f(\phi) = \phi\, q(\phi)$. -/
def auxChemFactor (η φ : ℝ) : ℝ :=
  (1 / η ^ 2) * (φ ^ 2 - 1)

/-- Definitional unfolding of `auxChemFactor`. -/
theorem auxChemFactor_def (η φ : ℝ) :
    auxChemFactor η φ = (1 / η ^ 2) * (φ ^ 2 - 1) := by rfl

/-- Factorization $f(\phi) = \phi\, q(\phi)$ relating `bulkChemicalDeriv` and `auxChemFactor`. -/
theorem bulkChemicalDeriv_eq_mul_auxChemFactor (η φ : ℝ) :
    bulkChemicalDeriv η φ = φ * auxChemFactor η φ := by
  rw [bulkChemicalDeriv_def, auxChemFactor_def]; ring

/-- Exact scalar derivative `HasDerivAt (bulkDoubleWell η) (bulkChemicalDeriv η φ) φ`. -/
theorem hasDerivAt_bulkDoubleWell (η φ : ℝ) :
    HasDerivAt (bulkDoubleWell η) (bulkChemicalDeriv η φ) φ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * φ) φ := by
    simpa using ((hasDerivAt_pow 2 φ).sub_const (1 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2)
      (2 * (φ ^ 2 - 1) ^ 1 * (2 * φ)) φ := h1.pow 2
  have h3 := h2.const_mul (1 / (4 * η ^ 2))
  convert h3 using 1
  · ext s; rfl
  · rw [bulkChemicalDeriv_def]; ring

/-- Chain-rule identity for the auxiliary variable $q = \frac{1}{\eta^2}(\phi^2 - 1)$: if
`HasDerivAt φ φ' t`, then
`HasDerivAt (fun s ↦ auxChemFactor η (φ s)) ((2 / η ^ 2) * φ t * φ') t`. -/
theorem hasDerivAt_auxChemFactor_comp {φ : ℝ → ℝ} {φ' t : ℝ} (η : ℝ)
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ auxChemFactor η (φ s)) ((2 / η ^ 2) * φ t * φ') t := by
  have h1 : HasDerivAt (fun s ↦ (φ s) ^ 2 - 1) (2 * φ t * φ') t := by
    simpa using ((hφ.pow 2).sub_const (1 : ℝ))
  convert h1.const_mul (1 / η ^ 2) using 1
  · ext s; rfl
  · ring

/-- Ginzburg--Landau free energy
$W(\phi, \nabla\phi) = \int_\Omega \lambda \left(\frac{1}{2}|\nabla\phi|^2 + F(\phi)\right)\,dx$
on a measurable set $\Omega \subseteq \mathbb{R}^d$. -/
def ginzburgLandauEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam η : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, lam * ((1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2 + bulkDoubleWell η (φ x))

/-- Definitional unfolding of `ginzburgLandauEnergy`. -/
theorem ginzburgLandauEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam η : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ginzburgLandauEnergy Ω lam η φ =
      ∫ x in Ω, lam * ((1 / 2 : ℝ) * ‖∇ φ x‖ ^ 2 + bulkDoubleWell η (φ x)) := by rfl

/-- Total physical CHNS energy
$E_{\mathrm{phys}}(u, \phi) = W(\phi, \nabla\phi) + \int_\Omega \frac{1}{2}|u|^2\,dx$. -/
def totalPhysicalEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam η : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ginzburgLandauEnergy Ω lam η φ + ∫ x in Ω, (1 / 2 : ℝ) * ‖u x‖ ^ 2

/-- Definitional unfolding of `totalPhysicalEnergy`. -/
theorem totalPhysicalEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam η : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalPhysicalEnergy Ω lam η u φ =
      ginzburgLandauEnergy Ω lam η φ + ∫ x in Ω, (1 / 2 : ℝ) * ‖u x‖ ^ 2 := by rfl

/-- Nonnegativity of `ginzburgLandauEnergy` when $\lambda \ge 0$. -/
theorem ginzburgLandauEnergy_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ ginzburgLandauEnergy Ω lam η φ := by
  rw [ginzburgLandauEnergy_def]
  refine integral_nonneg fun x ↦
    mul_nonneg hlam (add_nonneg (by positivity) (bulkDoubleWell_nonneg η _))

/-- Nonnegativity of `totalPhysicalEnergy` when $\lambda \ge 0$. -/
theorem totalPhysicalEnergy_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ totalPhysicalEnergy Ω lam η u φ := by
  rw [totalPhysicalEnergy_def]
  exact add_nonneg (ginzburgLandauEnergy_nonneg Ω hlam η φ)
    (integral_nonneg fun _ ↦ by positivity)

end FreeEnergy

/-! ### 2. Continuous CHNS System and Energy Dissipation Law -/

section ContinuousCHNS

variable {d : ℕ}

/-- Classical smooth solution predicate on an open time interval $I \subseteq \mathbb{R}$ and
bounded Gauss--Green domain $\Omega \subseteq \mathbb{R}^d$ for the matched-density CHNS system:
- $\phi_t + \nabla\cdot(\phi u) = M \Delta\mu$,
- $\mu = \lambda(-\Delta\phi + f(\phi))$,
- $u_t + (u\cdot\nabla)u + \nabla p - \nu\Delta u = -\phi\nabla\mu$,
- $\nabla\cdot u = 0$,
- boundary conditions $u|_{\partial\Omega} = 0$, $\partial_n\phi|_{\partial\Omega} = 0$,
  $\partial_n\mu|_{\partial\Omega} = 0$,
where $\phi_t(x, t) = \partial_t\phi(x, t)$ and $u_t(x, t) = \partial_t u(x, t)$ are genuine time
derivatives (`deriv`) of jointly smooth space-time fields. -/
def IsClassicalCHNS
    (Ω U : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (I : Set ℝ) (M lam η ν : ℝ)
    (φ μ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ closure Ω ⊆ U ∧
    IsGaussGreenBoundaryDomain Ω D ∧
    IsOpen I ∧
    ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (μ t) U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 1 (p t) U) ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U) ∧
    (∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) ∧
    (∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ φ s x) t + fderivDivergence (fun y ↦ φ t y • u t y) x = M * Δ (μ t) x) ∧
    (∀ t ∈ I, ∀ x ∈ Ω, μ t x = lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x))) ∧
    (∀ t ∈ I, ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (u t) (u t) x +
        ∇ (p t) x - ν • Δ (u t) x = -(φ t x • ∇ (μ t) x)) ∧
    (∀ t ∈ I, ∀ x ∈ Ω, fderivDivergence (u t) x = 0) ∧
    (∀ t ∈ I, ∀ y ∈ frontier Ω, u t y = 0) ∧
    (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (φ t) y, D.outwardNormal y⟫_ℝ = 0) ∧
    (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (μ t) y, D.outwardNormal y⟫_ℝ = 0)

/-- Definitional unfolding of `IsClassicalCHNS`. -/
theorem IsClassicalCHNS_def
    (Ω U : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (I : Set ℝ) (M lam η ν : ℝ)
    (φ μ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsClassicalCHNS Ω U D I M lam η ν φ μ p u ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ closure Ω ⊆ U ∧
        IsGaussGreenBoundaryDomain Ω D ∧
        IsOpen I ∧
        ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (μ t) U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 1 (p t) U) ∧
        ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ U) ∧
        (∀ t ∈ I, ContDiffOn ℝ 2 (u t) U) ∧
        (∀ t ∈ I, ∀ x ∈ Ω,
          deriv (fun s ↦ φ s x) t + fderivDivergence (fun y ↦ φ t y • u t y) x =
            M * Δ (μ t) x) ∧
        (∀ t ∈ I, ∀ x ∈ Ω, μ t x = lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x))) ∧
        (∀ t ∈ I, ∀ x ∈ Ω,
          deriv (fun s ↦ u s x) t + TauCeti.PDE.directionalConvection (u t) (u t) x +
            ∇ (p t) x - ν • Δ (u t) x = -(φ t x • ∇ (μ t) x)) ∧
        (∀ t ∈ I, ∀ x ∈ Ω, fderivDivergence (u t) x = 0) ∧
        (∀ t ∈ I, ∀ y ∈ frontier Ω, u t y = 0) ∧
        (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (φ t) y, D.outwardNormal y⟫_ℝ = 0) ∧
        (∀ t ∈ I, ∀ y ∈ frontier Ω, ⟪∇ (μ t) y, D.outwardNormal y⟫_ℝ = 0) := by rfl

private lemma contDiffOn_slice_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} {m : WithTop ℕ∞}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ m (Function.uncurry f) (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ m (f t) U :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ ⟨ht, hx⟩

private lemma contDiffOn_timeDeriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ∞}
    (hI : IsOpen I) {f : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ (n + 1 : ℕ∞) (Function.uncurry f) (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ n (fun y ↦ deriv (fun s ↦ f s y) t) U := by
  have hf' : ContDiffOn ℝ n
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun r ↦ f r p.2) p.1) (I ×ˢ U) :=
    hf.fderiv_left hI (n := n)
  have h1 : ContDiffOn ℝ n (fun y ↦ fderiv ℝ (fun r ↦ f r y) t (1 : ℝ)) U :=
    (hf'.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ ⟨ht, hy⟩).clm_apply
      contDiffOn_const
  refine h1.congr fun y _ ↦ ?_
  rw [fderiv_eq_smul_deriv, one_smul]

private lemma hasDerivAt_setIntegral_of_contDiffOn
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hI : IsOpen I) (hcl : closure Ω ⊆ U)
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ U)) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in Ω, F s x) (∫ x in Ω, deriv (fun r ↦ F r x) t) t := by
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (hI.mem_nhds ht)
    hΩ_bdd.isCompact_closure hΩ_bdd.measure_lt_top.ne subset_closure
    (hF.mono (prod_mono_right hcl))
  have hcont_fd : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun r ↦ F r x) t) U :=
    ((hF.fderiv_left hI (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  have hint_fd : Integrable (fun x ↦ fderiv ℝ (fun r ↦ F r x) t) (volume.restrict Ω) :=
    ((hcont_fd.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hd := hfd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint_fd (1 : ℝ)] at hd
  refine hd.congr_deriv ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [fderiv_eq_smul_deriv, one_smul]

/-- **Continuous phase mass conservation**: for any classical CHNS solution, the spatial integral
of the phase time-derivative $\int_\Omega \partial_t \phi(x, t)\,dx = 0$ at every $t \in I$. -/
theorem IsClassicalCHNS.integral_phase_timeDeriv_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {I : Set ℝ} {M lam η ν : ℝ}
    {φ μ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalCHNS Ω U D I M lam η ν φ μ p u) {t : ℝ} (ht : t ∈ I) :
    ∫ x in Ω, deriv (fun s ↦ φ s x) t = 0 := by
  rcases h with ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hI, hφ_st, hμ, _, _, hu,
    heq1, _, _, _, hu_bdy, _, hμ_bdy⟩
  have hφ : ContDiffOn ℝ 2 (φ t) U := contDiffOn_slice_of_contDiffOn hφ_st ht
  have hφt : ContDiffOn ℝ 1 (fun y ↦ deriv (fun s ↦ φ s y) t) U :=
    contDiffOn_timeDeriv_of_contDiffOn hI (n := 1) hφ_st ht
  have hdiv0 : ∫ x in Ω, fderivDivergence (fun y ↦ φ t y • u t y) x = 0 := by
    rw [integral_fderivDivergence_eq_boundary_of_contDiffOn hΩ_open hΩ_bdd hU hcl hD
      (F := fun y ↦ φ t y • u t y)
      ((hφ.of_le (by norm_num)).smul ((hu t ht).of_le (by norm_num)))]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hu_bdy t ht y hy]
  have hlap0 : ∫ x in Ω, Δ (μ t) x = 0 := by
    have h1 := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
      (ψ := fun _ ↦ (1 : ℝ)) contDiffOn_const (hμ t ht) (hμ_bdy t ht)
    simpa [gradient_const] using h1
  have hpt :
      ∫ x in Ω, (deriv (fun s ↦ φ s x) t + fderivDivergence (fun y ↦ φ t y • u t y) x) =
      ∫ x in Ω, M * Δ (μ t) x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ heq1 t ht x hx
  have hint_φt : IntegrableOn (fun y ↦ deriv (fun s ↦ φ s y) t) Ω volume :=
    ((hφt.continuousOn.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
      subset_closure
  have hint_div : IntegrableOn (fderivDivergence (fun y ↦ φ t y • u t y)) Ω volume :=
    integrableOn_fderivDivergence_of_contDiffOn hΩ_bdd hU hcl
      ((hφ.of_le (by norm_num)).smul ((hu t ht).of_le (by norm_num)))
  rw [integral_add hint_φt hint_div, integral_const_mul, hdiv0, hlap0, mul_zero, add_zero] at hpt
  exact hpt

/-- **Continuous phase mass conservation (time-derivative form)**: for any classical CHNS solution,
the total phase mass $t \mapsto \int_\Omega \phi(x, t)\,dx$ has zero time derivative at every
$t \in I$: `HasDerivAt (fun s ↦ ∫ x in Ω, φ s x) 0 t`. -/
theorem IsClassicalCHNS.hasDerivAt_integral_phase_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {I : Set ℝ} {M lam η ν : ℝ}
    {φ μ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalCHNS Ω U D I M lam η ν φ μ p u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ x in Ω, φ s x) 0 t := by
  have h0 := h.integral_phase_timeDeriv_eq_zero ht
  rcases h with ⟨_, hΩ_bdd, _, hcl, _, hI, hφ_st, _⟩
  exact (hasDerivAt_setIntegral_of_contDiffOn hΩ_bdd hI hcl
    (hφ_st.of_le (by norm_num)) ht).congr_deriv h0

private lemma deriv_gradient_eq_gradient_deriv
    {U : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ} (hI : IsOpen I) (hU : IsOpen U)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    deriv (fun r ↦ ∇ (φ r) x) t = ∇ (fun y ↦ deriv (fun r ↦ φ r y) t) x := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Function.uncurry φ
  have hΦ_at : ContDiffAt ℝ 2 Φ (t, x) := hφ.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hx⟩)
  have hΦ'_at : DifferentiableAt ℝ (fderiv ℝ Φ) (t, x) :=
    (hΦ_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_st : ContDiffOn ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (φ q.1) q.2) (I ×ˢ U) := by
    have hfd := hφ.fderiv_right hU (n := 1)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.contDiffOn.comp
      hfd (mapsTo_univ _ _)
  have hgrad_diff_t : DifferentiableAt ℝ (fun r ↦ ∇ (φ r) x) t := by
    have h1 : ContDiffAt ℝ 1 (fun r ↦ ∇ (φ r) x) t :=
      (hgrad_st.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hx⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    exact h1.differentiableAt one_ne_zero
  have h_time_slice : ∀ z ∈ U, deriv (fun r ↦ φ r z) t = fderiv ℝ Φ (t, z) (1, 0) := by
    intro z hz
    have hΦ_tz : DifferentiableAt ℝ Φ (t, z) :=
      (hφ.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hz⟩)).differentiableAt two_ne_zero
    have hcomp : HasDerivAt (fun r ↦ φ r z) (fderiv ℝ Φ (t, z) ((1 : ℝ), (0 : _))) t := by
      have hline : HasDerivAt (fun r : ℝ ↦ (r, z)) ((1 : ℝ), (0 : _)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      exact hΦ_tz.hasFDerivAt.comp_hasDerivAt t hline
    exact hcomp.deriv
  refine ext_inner_right ℝ fun y ↦ ?_
  have h1 : ⟪deriv (fun r ↦ ∇ (φ r) x) t, y⟫_ℝ =
      fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) (0, y) := by
    have h_inner : HasDerivAt (fun r ↦ ⟪∇ (φ r) x, y⟫_ℝ)
        ⟪deriv (fun r ↦ ∇ (φ r) x) t, y⟫_ℝ t :=
      (hgrad_diff_t.hasDerivAt.inner ℝ (hasDerivAt_const t y)).congr_deriv (by simp)
    have h_line : HasDerivAt (fun r ↦ fderiv ℝ Φ (r, x) ((0 : ℝ), y))
        (fderiv ℝ (fderiv ℝ Φ) (t, x) (1, 0) ((0 : ℝ), y)) t := by
      have hline : HasDerivAt (fun r : ℝ ↦ (r, x)) ((1 : ℝ), (0 : _)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hcomp := HasFDerivAt.comp_hasDerivAt t hΦ'_at.hasFDerivAt hline
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), y)).hasFDerivAt.comp_hasDerivAt t hcomp
    have hev : (fun r ↦ ⟪∇ (φ r) x, y⟫_ℝ) =ᶠ[nhds t]
        fun r ↦ fderiv ℝ Φ (r, x) ((0 : ℝ), y) := by
      filter_upwards [hI.mem_nhds ht] with r hr
      have hΦ_rx : DifferentiableAt ℝ Φ (r, x) :=
        (hφ.contDiffAt ((hI.prod hU).mem_nhds ⟨hr, hx⟩)).differentiableAt two_ne_zero
      have hsp : HasFDerivAt (φ r)
          ((fderiv ℝ Φ (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ _)) x :=
        hΦ_rx.hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))
      rw [inner_gradient_left, hsp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply]
    exact (h_inner.congr_of_eventuallyEq hev.symm).unique h_line
  have h2 : ⟪∇ (fun z ↦ deriv (fun r ↦ φ r z) t) x, y⟫_ℝ =
      fderiv ℝ (fderiv ℝ Φ) (t, x) (0, y) (1, 0) := by
    have h_slice_fd : HasFDerivAt (fun z ↦ fderiv ℝ Φ (t, z) ((1 : ℝ), (0 : _)))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : _))).comp
          ((fderiv ℝ (fderiv ℝ Φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _))) x := by
      have hcomp := hΦ'_at.hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : _))).hasFDerivAt.comp x hcomp
    have hev : (fun z ↦ deriv (fun r ↦ φ r z) t) =ᶠ[nhds x]
        fun z ↦ fderiv ℝ Φ (t, z) ((1 : ℝ), (0 : _)) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact h_time_slice z hz
    have h_deriv_fd := h_slice_fd.congr_of_eventuallyEq hev
    rw [inner_gradient_left, h_deriv_fd.fderiv]
    simp
  rw [h1, h2, (hΦ_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, y)]

private lemma continuousOn_laplacian_of_contDiffOn {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (Δ f) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hsum : ContinuousOn (fun x ↦ ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
        (EuclideanSpace.basisFun (Fin d) ℝ i)) U := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hi : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) U :=
      h1.clm_apply contDiffOn_const
    have hdi : ContinuousOn
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i))) U :=
      (hi.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
        (fderivWithin_of_isOpen hU hx).symm
    exact hdi.clm_apply continuousOn_const
  exact hsum.congr fun x hx ↦ by
    dsimp only
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      (((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero)

private lemma continuousOn_fderivDivergence_of_contDiffOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (fderivDivergence F) U := by
  rw [fderivDivergence_def]
  refine continuousOn_finsetSum _ fun j _ ↦ ?_
  have hFj : ContDiffOn ℝ 1 (fun y ↦ F y j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
  have hd : ContinuousOn (fderiv ℝ (fun y ↦ F y j)) U :=
    (hFj.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  exact hd.clm_apply continuousOn_const

/-- **Continuous CHNS energy dissipation law**: at every $t \in I$, the
total physical energy satisfies
$$\frac{d}{dt} E_{\mathrm{phys}}(u(t), \phi(t)) =
-\int_\Omega \left(M|\nabla\mu|^2 + \nu|\nabla u|^2\right)\,dx.$$ -/
theorem IsClassicalCHNS.energy_dissipation_law
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {I : Set ℝ} {M lam η ν : ℝ}
    {φ μ p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalCHNS Ω U D I M lam η ν φ μ p u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ totalPhysicalEnergy Ω lam η (u s) (φ s))
      (-(M * ∫ x in Ω, ‖∇ (μ t) x‖ ^ 2) - ν * vecGradL2NormSq Ω (u t)) t := by
  rcases h with ⟨hΩ_open, hΩ_bdd, hU, hcl, hD, hI, hφ_st, hμ, hp, hu_st, hu,
    heq1, heq2, heq3, hu_div, hu_bdy, hφ_bdy, hμ_bdy⟩
  let φ_t : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ deriv (fun s ↦ φ s y) t
  let u_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ deriv (fun s ↦ u s y) t
  have hφ : ContDiffOn ℝ 2 (φ t) U := contDiffOn_slice_of_contDiffOn hφ_st ht
  have hφt : ContDiffOn ℝ 1 φ_t U := contDiffOn_timeDeriv_of_contDiffOn hI (n := 1) hφ_st ht
  have hut : ContDiffOn ℝ 0 u_t U := contDiffOn_timeDeriv_of_contDiffOn hI (n := 0) hu_st ht
  -- Part A: Differentiate `ginzburgLandauEnergy Ω lam η (φ s)` under the integral at `t`
  have hgrad_st : ContDiffOn ℝ 1
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∇ (φ q.1) q.2) (I ×ˢ U) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.contDiffOn.comp
      (hφ_st.fderiv_right hU (n := 1)) (mapsTo_univ _ _)
  have hF_gl_cd : ContDiffOn ℝ 1
      (Function.uncurry fun s x ↦
        lam * ((1 / 2 : ℝ) * ‖∇ (φ s) x‖ ^ 2 + bulkDoubleWell η (φ s x)))
      (I ×ˢ U) := by
    have hnorm : ContDiffOn ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖∇ (φ q.1) q.2‖ ^ 2) (I ×ˢ U) := by
      have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖∇ (φ q.1) q.2‖ ^ 2) =
          fun q ↦ (1 / 2 : ℝ) * ⟪∇ (φ q.1) q.2, ∇ (φ q.1) q.2⟫_ℝ := by
        ext q; rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact contDiffOn_const.mul (hgrad_st.inner ℝ hgrad_st)
    have hwell : ContDiffOn ℝ 1
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ bulkDoubleWell η (φ q.1 q.2)) (I ×ˢ U) := by
      have hφ1 : ContDiffOn ℝ 1 (Function.uncurry φ) (I ×ˢ U) := hφ_st.of_le (by norm_num)
      exact contDiffOn_const.mul (((hφ1.pow 2).sub contDiffOn_const).pow 2)
    exact contDiffOn_const.mul (hnorm.add hwell)
  have hderiv_gl_raw := hasDerivAt_setIntegral_of_contDiffOn hΩ_bdd hI hcl hF_gl_cd ht
  have hderiv_gl : HasDerivAt (fun s ↦ ginzburgLandauEnergy Ω lam η (φ s))
      (∫ x in Ω, lam * (⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ + bulkChemicalDeriv η (φ t x) * φ_t x)) t := by
    refine hderiv_gl_raw.congr_deriv ?_
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hxU : x ∈ U := hcl (subset_closure hx)
    have hg_d : HasDerivAt (fun r ↦ ∇ (φ r) x) (∇ φ_t x) t := by
      have hg_diff : DifferentiableAt ℝ (fun r ↦ ∇ (φ r) x) t :=
        ((hgrad_st.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hxU⟩)).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
      simpa only [deriv_gradient_eq_gradient_deriv hI hU hφ_st ht hxU] using hg_diff.hasDerivAt
    have hφ_d : HasDerivAt (fun r ↦ φ r x) (φ_t x) t :=
      (((hφ_st.of_le (by norm_num)).contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hxU⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero |>.hasDerivAt
    have h_norm_d : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖∇ (φ r) x‖ ^ 2)
        ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ t := by
      have hi := (hg_d.inner ℝ hg_d).const_mul (1 / 2 : ℝ)
      convert hi using 1
      · ext r; rw [real_inner_self_eq_norm_sq]
      · rw [real_inner_comm (∇ φ_t x)]; ring
    have h_well_d : HasDerivAt (fun r ↦ bulkDoubleWell η (φ r x))
        (bulkChemicalDeriv η (φ t x) * φ_t x) t := by
      simpa only [Function.comp_def] using (hasDerivAt_bulkDoubleWell η (φ t x)).comp t hφ_d
    exact ((h_norm_d.add h_well_d).const_mul lam).deriv
  -- Part B: Differentiate kinetic energy `∫ x in Ω, (1 / 2 : ℝ) * ‖u s x‖ ^ 2` at `t`
  have hF_kin_cd : ContDiffOn ℝ 1
      (Function.uncurry fun s x ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2) (I ×ˢ U) := by
    have heq : (Function.uncurry fun s x ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2) =
        fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪u q.1 q.2, u q.1 q.2⟫_ℝ := by
      ext q; dsimp [Function.uncurry]; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiffOn_const.mul (hu_st.inner ℝ hu_st)
  have hderiv_kin_raw := hasDerivAt_setIntegral_of_contDiffOn hΩ_bdd hI hcl hF_kin_cd ht
  have hderiv_kin : HasDerivAt (fun s ↦ ∫ x in Ω, (1 / 2 : ℝ) * ‖u s x‖ ^ 2)
      (∫ x in Ω, ⟪u_t x, u t x⟫_ℝ) t := by
    refine hderiv_kin_raw.congr_deriv ?_
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    have hxU : x ∈ U := hcl (subset_closure hx)
    have hu_d : HasDerivAt (fun r ↦ u r x) (u_t x) t :=
      ((hu_st.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hxU⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero |>.hasDerivAt
    have hi := (hu_d.inner ℝ hu_d).const_mul (1 / 2 : ℝ)
    have hi' : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖u r x‖ ^ 2) ⟪u_t x, u t x⟫_ℝ t := by
      convert hi using 1
      · ext r; rw [real_inner_self_eq_norm_sq]
      · rw [real_inner_comm (u_t x)]; ring
    exact hi'.deriv
  -- Part C: Combine the two HasDerivAt identities and evaluate the spatial PDE IBP
  have hderiv_tot := hderiv_gl.add hderiv_kin
  have hcomp_kc : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hint_of {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g U) :
      IntegrableOn g Ω volume :=
    ((hg.mono hcl).integrableOn_compact hcomp_kc).mono_set subset_closure
  have hgradφ_c : ContinuousOn (∇ (φ t)) U := fun _ hx ↦
    (((hφ.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) le_rfl).continuousAt)
      |>.continuousWithinAt
  have hgradφt_c : ContinuousOn (∇ φ_t) U := fun _ hx ↦
    (((hφt.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 0) le_rfl).continuousAt)
      |>.continuousWithinAt
  have hgradμ_c : ContinuousOn (∇ (μ t)) U := fun _ hx ↦
    (((hμ t ht).contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) le_rfl).continuousAt
      |>.continuousWithinAt
  have hgradp_c : ContinuousOn (∇ (p t)) U := fun _ hx ↦
    (((hp t ht).contDiffAt (hU.mem_nhds hx)).gradient_right (m := 0) le_rfl).continuousAt
      |>.continuousWithinAt
  have hlapφ_c : ContinuousOn (Δ (φ t)) U := continuousOn_laplacian_of_contDiffOn hU hφ
  have hlapμ_c : ContinuousOn (Δ (μ t)) U := continuousOn_laplacian_of_contDiffOn hU (hμ t ht)
  have hlapu_c : ContinuousOn (Δ (u t)) U := continuousOn_laplacian_of_contDiffOn hU (hu t ht)
  have hconv_c : ContinuousOn (TauCeti.PDE.directionalConvection (u t) (u t)) U := by
    intro x hx
    have hfd : ContinuousOn (fderiv ℝ (u t)) U :=
      ((hu t ht).continuousOn_fderivWithin hU.uniqueDiffOn (by norm_num)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm
    exact (hfd x hx).clm_apply ((hu t ht).continuousOn x hx)
  -- Step 1: test equation 1 with μ
  have h1_int : ∫ x in Ω, (φ_t x + fderivDivergence (fun y ↦ φ t y • u t y) x) * μ t x =
      ∫ x in Ω, (M * Δ (μ t) x) * μ t x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [heq1 t ht x hx]
  have h1_adv := integral_fderivDivergence_smul_mul_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
    (hφ.of_le (by norm_num)) ((hμ t ht).of_le (by norm_num))
    ((hu t ht).of_le (by norm_num)) (hu_bdy t ht)
  have h1_lap := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
    ((hμ t ht).of_le (by norm_num)) (hμ t ht) (hμ_bdy t ht)
  have h1_lhs : ∫ x in Ω, (φ_t x + fderivDivergence (fun y ↦ φ t y • u t y) x) * μ t x =
      (∫ x in Ω, φ_t x * μ t x) - ∫ x in Ω, φ t x * ⟪u t x, ∇ (μ t) x⟫_ℝ := by
    have hdiv_c : ContinuousOn (fderivDivergence (fun y ↦ φ t y • u t y)) U :=
      continuousOn_fderivDivergence_of_contDiffOn hU
        ((hφ.of_le (by norm_num)).smul ((hu t ht).of_le (by norm_num)))
    have hadd_f : (∫ x in Ω, (φ_t x + fderivDivergence (fun y ↦ φ t y • u t y) x) * μ t x) =
        (∫ x in Ω, φ_t x * μ t x) +
          ∫ x in Ω, fderivDivergence (fun y ↦ φ t y • u t y) x * μ t x := by
      have hpt : (∫ x in Ω, (φ_t x + fderivDivergence (fun y ↦ φ t y • u t y) x) * μ t x) =
          ∫ x in Ω, (φ_t x * μ t x + fderivDivergence (fun y ↦ φ t y • u t y) x * μ t x) :=
        setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ add_mul _ _ _
      rw [hpt]
      exact integral_add
        (hint_of (hφt.continuousOn.mul (hμ t ht).continuousOn))
        (hint_of (hdiv_c.mul (hμ t ht).continuousOn))
    rw [hadd_f, h1_adv]
    ring
  have h1_rhs : ∫ x in Ω, (M * Δ (μ t) x) * μ t x = -M * ∫ x in Ω, ‖∇ (μ t) x‖ ^ 2 := by
    have hmul : (fun x ↦ (M * Δ (μ t) x) * μ t x) = fun x ↦ M * (μ t x * Δ (μ t) x) := by
      ext x; ring
    rw [hmul, integral_const_mul, h1_lap]
    have hsq : ∫ x in Ω, ⟪∇ (μ t) x, ∇ (μ t) x⟫_ℝ = ∫ x in Ω, ‖∇ (μ t) x‖ ^ 2 :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _
    rw [hsq]; ring
  -- Step 2: test equation 2 with φ_t
  have h2_int : ∫ x in Ω, μ t x * φ_t x =
      ∫ x in Ω, lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x)) * φ_t x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [heq2 t ht x hx]
  have h2_lap := integral_mul_laplacian_eq_neg_inner_grad hΩ_open hΩ_bdd hU hcl hD
    hφt hφ (hφ_bdy t ht)
  have h2_rhs : ∫ x in Ω, lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x)) * φ_t x =
      ∫ x in Ω, lam * (⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ + bulkChemicalDeriv η (φ t x) * φ_t x) := by
    have hdecomp : (∫ x in Ω, lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x)) * φ_t x) =
        ∫ x in Ω, ((-lam) * (φ_t x * Δ (φ t) x) +
          lam * (bulkChemicalDeriv η (φ t x) * φ_t x)) :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by ring
    have hdecomp2 : (∫ x in Ω, lam * (⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ +
          bulkChemicalDeriv η (φ t x) * φ_t x)) =
        ∫ x in Ω, (lam * ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ +
          lam * (bulkChemicalDeriv η (φ t x) * φ_t x)) :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by ring
    have hfb : ContinuousOn (fun x ↦ bulkChemicalDeriv η (φ t x)) U :=
      (continuousOn_const.mul hφ.continuousOn).mul
        (((hφ.continuousOn.pow 2).sub continuousOn_const))
    have h_lhs_add :
        (∫ x in Ω, ((-lam) * (φ_t x * Δ (φ t) x) +
          lam * (bulkChemicalDeriv η (φ t x) * φ_t x))) =
        (∫ x in Ω, (-lam) * (φ_t x * Δ (φ t) x)) +
          ∫ x in Ω, lam * (bulkChemicalDeriv η (φ t x) * φ_t x) :=
      integral_add
        (hint_of (continuousOn_const.mul (hφt.continuousOn.mul hlapφ_c)))
        (hint_of (continuousOn_const.mul (hfb.mul hφt.continuousOn)))
    have h_rhs_add :
        (∫ x in Ω, (lam * ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ +
          lam * (bulkChemicalDeriv η (φ t x) * φ_t x))) =
        (∫ x in Ω, lam * ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ) +
          ∫ x in Ω, lam * (bulkChemicalDeriv η (φ t x) * φ_t x) :=
      integral_add
        (hint_of (continuousOn_const.mul (hgradφ_c.inner hgradφt_c)))
        (hint_of (continuousOn_const.mul (hfb.mul hφt.continuousOn)))
    calc (∫ x in Ω, lam * (-Δ (φ t) x + bulkChemicalDeriv η (φ t x)) * φ_t x)
        = (∫ x in Ω, (-lam) * (φ_t x * Δ (φ t) x)) +
            ∫ x in Ω, lam * (bulkChemicalDeriv η (φ t x) * φ_t x) := hdecomp.trans h_lhs_add
      _ = (-lam) * (-∫ x in Ω, ⟪∇ φ_t x, ∇ (φ t) x⟫_ℝ) +
            ∫ x in Ω, lam * (bulkChemicalDeriv η (φ t x) * φ_t x) := by
          rw [integral_const_mul, h2_lap]
      _ = lam * (∫ x in Ω, ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ) +
            ∫ x in Ω, lam * (bulkChemicalDeriv η (φ t x) * φ_t x) := by
          have hcomm : ∫ x in Ω, ⟪∇ φ_t x, ∇ (φ t) x⟫_ℝ =
              ∫ x in Ω, ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ :=
            setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ real_inner_comm _ _
          rw [hcomm]; ring
      _ = (∫ x in Ω, lam * ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ) +
            ∫ x in Ω, lam * (bulkChemicalDeriv η (φ t x) * φ_t x) := by
          rw [integral_const_mul (μ := volume.restrict Ω) lam
            (fun x ↦ ⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ)]
      _ = ∫ x in Ω, lam * (⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ + bulkChemicalDeriv η (φ t x) * φ_t x) :=
          (hdecomp2.trans h_rhs_add).symm
  -- Step 3: test equation 3 with u
  have h3_int : ∫ x in Ω,
      ⟪u_t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x - ν • Δ (u t) x,
        u t x⟫_ℝ =
      ∫ x in Ω, ⟪-(φ t x • ∇ (μ t) x), u t x⟫_ℝ :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [heq3 t ht x hx]
  have h3_conv := integral_inner_directionalConvection_self_eq_zero hΩ_open hΩ_bdd hU hcl hD
    ((hu t ht).of_le (by norm_num)) ((hu t ht).of_le (by norm_num)) (hu_div t ht) (hu_bdy t ht)
  have h3_pres := integral_inner_grad_eq_zero_of_divFree_dirichlet hΩ_open hΩ_bdd hU hcl hD
    (hp t ht) ((hu t ht).of_le (by norm_num)) (hu_div t ht) (hu_bdy t ht)
  have h3_visc := integral_inner_vecLaplacian_self_eq_neg_vecGradL2NormSq hΩ_open hΩ_bdd hU hcl hD
    (hu t ht) (hu_bdy t ht)
  have h3_lhs : ∫ x in Ω,
      ⟪u_t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x - ν • Δ (u t) x,
        u t x⟫_ℝ =
      (∫ x in Ω, ⟪u_t x, u t x⟫_ℝ) + ν * vecGradL2NormSq Ω (u t) := by
    have hpt_exp : (∫ x in Ω,
        ⟪u_t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x - ν • Δ (u t) x,
          u t x⟫_ℝ) =
        ∫ x in Ω, (((⟪u_t x, u t x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection (u t) (u t) x, u t x⟫_ℝ) +
          ⟪∇ (p t) x, u t x⟫_ℝ) - ν * ⟪Δ (u t) x, u t x⟫_ℝ) :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by
        simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
    have hi1 := hint_of (hut.continuousOn.inner (hu t ht).continuousOn)
    have hi2 := hint_of (hconv_c.inner (hu t ht).continuousOn)
    have hi3 := hint_of (hgradp_c.inner (hu t ht).continuousOn)
    have hi4 : IntegrableOn (fun x ↦ ν * ⟪Δ (u t) x, u t x⟫_ℝ) Ω volume :=
      hint_of ((continuousOn_const (c := ν)).mul (hlapu_c.inner (hu t ht).continuousOn))
    rw [hpt_exp,
      integral_sub
        (f := fun x ↦ ⟪u_t x, u t x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection (u t) (u t) x, u t x⟫_ℝ + ⟪∇ (p t) x, u t x⟫_ℝ)
        (g := fun x ↦ ν * ⟪Δ (u t) x, u t x⟫_ℝ) ((hi1.add hi2).add hi3) hi4,
      integral_add
        (f := fun x ↦ ⟪u_t x, u t x⟫_ℝ +
          ⟪TauCeti.PDE.directionalConvection (u t) (u t) x, u t x⟫_ℝ)
        (g := fun x ↦ ⟪∇ (p t) x, u t x⟫_ℝ) (hi1.add hi2) hi3,
      integral_add
        (f := fun x ↦ ⟪u_t x, u t x⟫_ℝ)
        (g := fun x ↦ ⟪TauCeti.PDE.directionalConvection (u t) (u t) x, u t x⟫_ℝ) hi1 hi2,
      integral_const_mul, h3_conv, h3_pres, h3_visc]
    ring
  have h3_rhs : ∫ x in Ω, ⟪-(φ t x • ∇ (μ t) x), u t x⟫_ℝ =
      -(∫ x in Ω, φ t x * ⟪u t x, ∇ (μ t) x⟫_ℝ) := by
    have hpt_r : (fun x ↦ ⟪-(φ t x • ∇ (μ t) x), u t x⟫_ℝ) =
        fun x ↦ -(φ t x * ⟪u t x, ∇ (μ t) x⟫_ℝ) := by
      ext x; rw [inner_neg_left, inner_smul_left, conj_trivial, real_inner_comm]
    rw [hpt_r, integral_neg]
  have hφt_comm : ∫ x in Ω, φ_t x * μ t x = ∫ x in Ω, μ t x * φ_t x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ mul_comm _ _
  have hsum_val :
      (∫ x in Ω, lam * (⟪∇ (φ t) x, ∇ φ_t x⟫_ℝ + bulkChemicalDeriv η (φ t x) * φ_t x)) +
        ∫ x in Ω, ⟪u_t x, u t x⟫_ℝ =
      -(M * ∫ x in Ω, ‖∇ (μ t) x‖ ^ 2) - ν * vecGradL2NormSq Ω (u t) := by
    linarith [h1_int, h1_lhs, h1_rhs, h2_int, h2_rhs, h3_int, h3_lhs, h3_rhs, hφt_comm]
  exact hderiv_tot.congr_deriv hsum_val

end ContinuousCHNS

/-! ### 3. Semi-Discrete IMEX Scheme and Discrete Energy Functionals -/

section SemiDiscreteScheme

/-- Single step `n ≥ 1` of the classical semi-discrete three-level IMEX CHNS scheme
(`\label{Algo-CHNS}`, `\eqref{CHNS1}`--`\eqref{CHNS5}`):
- `\eqref{CHNS1}`: $\frac{1}{\Delta t}\mathrm{bdfDiff}_\theta(\phi)_n +
  \nabla\cdot(\mathcal{H}_{n+\theta}(\phi)\mathcal{J}_{n+\theta}^\epsilon(u)) -
  M\Delta\mathcal{H}_{n+\theta}(\mu) = 0$,
- `\eqref{CHNS2}`: $\mathcal{H}_{n+\theta}(\mu) =
  \lambda(-\Delta\mathcal{J}_{n+\theta}^\epsilon(\phi) +
  \mathcal{H}_{n+\theta}(\phi)\mathcal{J}_{n+\theta}^\epsilon(q))$,
- `\eqref{CHNS2a}`: $\frac{1}{\Delta t}\mathrm{bdfDiff}_\theta(q)_n =
  \frac{2}{\eta^2}\mathcal{H}_{n+\theta}(\phi)\frac{1}{\Delta t}\mathrm{bdfDiff}_\theta(\phi)_n$,
- `\eqref{CHNS3}`: $\frac{1}{\Delta t}\mathrm{bdfDiff}_\theta(u)_n +
  (\mathcal{H}_{n+\theta}(u)\cdot\nabla)\mathcal{J}_{n+\theta}^\epsilon(u) -
  \nu\Delta\mathcal{J}_{n+\theta}^\epsilon(u) + \nabla\mathcal{J}_{n+\theta}^\epsilon(p) +
  \mathcal{H}_{n+\theta}(\phi)\nabla\mathcal{H}_{n+\theta}(\mu) = 0$,
- `\eqref{CHNS4}`--`\eqref{CHNS5}`: $\nabla\cdot u^{n+1} = 0$, $u^{n+1}|_{\partial\Omega} = 0$,
  $\nabla\phi^{n+1}\cdot n|_{\partial\Omega} = 0$, $\nabla\mu^n\cdot n|_{\partial\Omega} = 0$. -/
def IsChnsSchemeStepClassical {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (Δt θ ν ε M lam η : ℝ)
    (φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : Prop :=
  (∀ x ∈ Ω,
    (1 / Δt) * bdfDiffSeq θ φ n x +
      fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x -
      M * Δ (extrapOpSeq θ μ n) x = 0) ∧
  (∀ x ∈ Ω,
    extrapOpSeq θ μ n x =
      lam * (-Δ (interpOpSeq θ ν ε φ n) x +
        extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x)) ∧
  (∀ x ∈ Ω,
    (1 / Δt) * bdfDiffSeq θ q n x =
      (2 / η ^ 2) * extrapOpSeq θ φ n x * ((1 / Δt) * bdfDiffSeq θ φ n x)) ∧
  (∀ x ∈ Ω,
    (1 / Δt) • bdfDiffSeq θ u n x +
      TauCeti.PDE.directionalConvection (extrapOpSeq θ u n) (interpOpSeq θ ν ε u n) x -
      ν • Δ (interpOpSeq θ ν ε u n) x + ∇ (interpOpSeq θ ν ε p n) x +
      extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x = 0) ∧
  (∀ x ∈ Ω, fderivDivergence (u (n + 1)) x = 0) ∧
  (∀ y ∈ frontier Ω, u (n + 1) y = 0) ∧
  (∀ y ∈ frontier Ω, ⟪∇ (φ (n + 1)) y, D.outwardNormal y⟫_ℝ = 0) ∧
  (∀ y ∈ frontier Ω, ⟪∇ (μ n) y, D.outwardNormal y⟫_ℝ = 0)

/-- Definitional unfolding of `IsChnsSchemeStepClassical`. -/
theorem IsChnsSchemeStepClassical_def {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (Δt θ ν ε M lam η : ℝ)
    (φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (n : ℕ) :
    IsChnsSchemeStepClassical Ω D Δt θ ν ε M lam η φ q μ p u n ↔
      (∀ x ∈ Ω,
        (1 / Δt) * bdfDiffSeq θ φ n x +
          fderivDivergence (fun y ↦ extrapOpSeq θ φ n y • interpOpSeq θ ν ε u n y) x -
          M * Δ (extrapOpSeq θ μ n) x = 0) ∧
      (∀ x ∈ Ω,
        extrapOpSeq θ μ n x =
          lam * (-Δ (interpOpSeq θ ν ε φ n) x +
            extrapOpSeq θ φ n x * interpOpSeq θ ν ε q n x)) ∧
      (∀ x ∈ Ω,
        (1 / Δt) * bdfDiffSeq θ q n x =
          (2 / η ^ 2) * extrapOpSeq θ φ n x * ((1 / Δt) * bdfDiffSeq θ φ n x)) ∧
      (∀ x ∈ Ω,
        (1 / Δt) • bdfDiffSeq θ u n x +
          TauCeti.PDE.directionalConvection (extrapOpSeq θ u n) (interpOpSeq θ ν ε u n) x -
          ν • Δ (interpOpSeq θ ν ε u n) x + ∇ (interpOpSeq θ ν ε p n) x +
          extrapOpSeq θ φ n x • ∇ (extrapOpSeq θ μ n) x = 0) ∧
      (∀ x ∈ Ω, fderivDivergence (u (n + 1)) x = 0) ∧
      (∀ y ∈ frontier Ω, u (n + 1) y = 0) ∧
      (∀ y ∈ frontier Ω, ⟪∇ (φ (n + 1)) y, D.outwardNormal y⟫_ℝ = 0) ∧
      (∀ y ∈ frontier Ω, ⟪∇ (μ n) y, D.outwardNormal y⟫_ℝ = 0) := by rfl

/-- Full multi-step classical trajectory predicate for Algorithm `\label{Algo-CHNS}` on a
bounded Gauss--Green domain $\Omega \subseteq \mathbb{R}^d$, requiring `C²` regularity of
$(\phi^k, \mu^k, u^k)$, `C¹` regularity of $(q^k, p^k)$, initial admissibility at levels
$k = 0, 1$, and `IsChnsSchemeStepClassical` at every step $1 \le n < N$. -/
def IsChnsSchemeClassical {d : ℕ}
    (Ω U : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (Δt θ ν ε M lam η : ℝ)
    (φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (N : ℕ) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ closure Ω ⊆ U ∧
    IsGaussGreenBoundaryDomain Ω D ∧
    (∀ k ≤ N, ContDiffOn ℝ 2 (φ k) U) ∧
    (∀ k ≤ N, ContDiffOn ℝ 1 (q k) U) ∧
    (∀ k ≤ N, ContDiffOn ℝ 2 (μ k) U) ∧
    (∀ k ≤ N, ContDiffOn ℝ 1 (p k) U) ∧
    (∀ k ≤ N, ContDiffOn ℝ 2 (u k) U) ∧
    (∀ k ≤ 1, ∀ x ∈ Ω, fderivDivergence (u k) x = 0) ∧
    (∀ k ≤ 1, ∀ y ∈ frontier Ω, u k y = 0) ∧
    (∀ k ≤ 1, ∀ y ∈ frontier Ω, ⟪∇ (φ k) y, D.outwardNormal y⟫_ℝ = 0) ∧
    (∀ y ∈ frontier Ω, ⟪∇ (μ 0) y, D.outwardNormal y⟫_ℝ = 0) ∧
    (∀ n ∈ Finset.Ico 1 N, IsChnsSchemeStepClassical Ω D Δt θ ν ε M lam η φ q μ p u n)

/-- Definitional unfolding of `IsChnsSchemeClassical`. -/
theorem IsChnsSchemeClassical_def {d : ℕ}
    (Ω U : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
    (Δt θ ν ε M lam η : ℝ)
    (φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (N : ℕ) :
    IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsOpen U ∧ closure Ω ⊆ U ∧
        IsGaussGreenBoundaryDomain Ω D ∧
        (∀ k ≤ N, ContDiffOn ℝ 2 (φ k) U) ∧
        (∀ k ≤ N, ContDiffOn ℝ 1 (q k) U) ∧
        (∀ k ≤ N, ContDiffOn ℝ 2 (μ k) U) ∧
        (∀ k ≤ N, ContDiffOn ℝ 1 (p k) U) ∧
        (∀ k ≤ N, ContDiffOn ℝ 2 (u k) U) ∧
        (∀ k ≤ 1, ∀ x ∈ Ω, fderivDivergence (u k) x = 0) ∧
        (∀ k ≤ 1, ∀ y ∈ frontier Ω, u k y = 0) ∧
        (∀ k ≤ 1, ∀ y ∈ frontier Ω, ⟪∇ (φ k) y, D.outwardNormal y⟫_ℝ = 0) ∧
        (∀ y ∈ frontier Ω, ⟪∇ (μ 0) y, D.outwardNormal y⟫_ℝ = 0) ∧
        (∀ n ∈ Finset.Ico 1 N, IsChnsSchemeStepClassical Ω D Δt θ ν ε M lam η φ q μ p u n) := by
  rfl

/-- Single step `n ≥ 1` of the weak Sobolev variational formulation of Algorithm `\label{Algo-CHNS}`
on a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($1 \le d \le 3$), with
$\phi^k, \mu^k \in W^{1,2}(\Omega)$, $q^k \in L^2(\Omega)$, and
$u^k \in V(\Omega) = \mathrm{solenoidalH10Submodule}\,\Omega$ (eliminating the pressure test
space in the divergence-free subspace). -/
def IsChnsSchemeStepWeak {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Δt θ ν ε M lam η : ℝ)
    (φ μ : ℕ → W1p volume Ω 2)
    (q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω)
    (n : ℕ) : Prop :=
  let uVec : ℕ → TauCeti.PDE.SobolevH10Vec Ω := fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)
  (∀ ψ : W1p volume Ω 2,
    ⟪(1 / Δt) • W1p.value (bdfDiffSeq θ φ n), W1p.value ψ⟫_ℝ -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (extrapOpSeq θ φ n) x *
          ⟪TauCeti.PDE.velocityValFun (interpOpSeq θ ν ε uVec n) x,
            W1p.gradient ψ x⟫_ℝ) +
      M * ⟪W1p.gradient (extrapOpSeq θ μ n), W1p.gradient ψ⟫_ℝ = 0) ∧
  (∀ χ : W1p volume Ω 2,
    ⟪W1p.value (extrapOpSeq θ μ n), W1p.value χ⟫_ℝ =
      lam * (⟪W1p.gradient (interpOpSeq θ ν ε φ n), W1p.gradient χ⟫_ℝ +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value (extrapOpSeq θ φ n) x *
            ((interpOpSeq θ ν ε q n :
              Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
              EuclideanSpace ℝ (Fin d) → ℝ) x *
            W1p.value χ x)) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    ((1 / Δt) • bdfDiffSeq θ q n : EuclideanSpace ℝ (Fin d) → ℝ) x =
      (2 / η ^ 2) * W1p.value (extrapOpSeq θ φ n) x *
        ((1 / Δt) * W1p.value (bdfDiffSeq θ φ n) x)) ∧
  (∀ v : TauCeti.PDE.solenoidalH10Submodule Ω,
    TauCeti.PDE.velocityL2Form Ω ((1 / Δt) • bdfDiffSeq θ uVec n)
        (v : TauCeti.PDE.SobolevH10Vec Ω) +
      TauCeti.PDE.temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3
        (extrapOpSeq θ uVec n) (interpOpSeq θ ν ε uVec n)
        (v : TauCeti.PDE.SobolevH10Vec Ω) +
      ν * TauCeti.PDE.velocityGradForm Ω (interpOpSeq θ ν ε uVec n)
        (v : TauCeti.PDE.SobolevH10Vec Ω) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪W1p.value (extrapOpSeq θ φ n) x • W1p.gradient (extrapOpSeq θ μ n) x,
          TauCeti.PDE.velocityValFun (v : TauCeti.PDE.SobolevH10Vec Ω) x⟫_ℝ) = 0)

/-- Definitional unfolding of `IsChnsSchemeStepWeak`. -/
theorem IsChnsSchemeStepWeak_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Δt θ ν ε M lam η : ℝ)
    (φ μ : ℕ → W1p volume Ω 2)
    (q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω)
    (n : ℕ) :
    IsChnsSchemeStepWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u n ↔
      (∀ ψ : W1p volume Ω 2,
        ⟪(1 / Δt) • W1p.value (bdfDiffSeq θ φ n), W1p.value ψ⟫_ℝ -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            W1p.value (extrapOpSeq θ φ n) x *
              ⟪TauCeti.PDE.velocityValFun
                (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n) x,
                W1p.gradient ψ x⟫_ℝ) +
          M * ⟪W1p.gradient (extrapOpSeq θ μ n), W1p.gradient ψ⟫_ℝ = 0) ∧
      (∀ χ : W1p volume Ω 2,
        ⟪W1p.value (extrapOpSeq θ μ n), W1p.value χ⟫_ℝ =
          lam * (⟪W1p.gradient (interpOpSeq θ ν ε φ n), W1p.gradient χ⟫_ℝ +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              W1p.value (extrapOpSeq θ φ n) x *
                ((interpOpSeq θ ν ε q n :
                  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
                  EuclideanSpace ℝ (Fin d) → ℝ) x *
                W1p.value χ x)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((1 / Δt) • bdfDiffSeq θ q n : EuclideanSpace ℝ (Fin d) → ℝ) x =
          (2 / η ^ 2) * W1p.value (extrapOpSeq θ φ n) x *
            ((1 / Δt) * W1p.value (bdfDiffSeq θ φ n) x)) ∧
      (∀ v : TauCeti.PDE.solenoidalH10Submodule Ω,
        TauCeti.PDE.velocityL2Form Ω
            ((1 / Δt) • bdfDiffSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
            (v : TauCeti.PDE.SobolevH10Vec Ω) +
          TauCeti.PDE.temamTrilinearForm (isBoundedLipschitzDomain_iff.mp hΩ).1 hd1 hd3
            (extrapOpSeq θ (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
            (v : TauCeti.PDE.SobolevH10Vec Ω) +
          ν * TauCeti.PDE.velocityGradForm Ω
            (interpOpSeq θ ν ε (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec Ω)) n)
            (v : TauCeti.PDE.SobolevH10Vec Ω) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ⟪W1p.value (extrapOpSeq θ φ n) x • W1p.gradient (extrapOpSeq θ μ n) x,
              TauCeti.PDE.velocityValFun (v : TauCeti.PDE.SobolevH10Vec Ω) x⟫_ℝ) = 0) := by
  rfl

/-- Full multi-step weak Sobolev trajectory predicate for Algorithm `\label{Algo-CHNS}` on a
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($1 \le d \le 3$) for steps
$1 \le n < N$. -/
def IsChnsSchemeWeak {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Δt θ ν ε M lam η : ℝ)
    (φ μ : ℕ → W1p volume Ω 2)
    (q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω)
    (N : ℕ) : Prop :=
  ∀ n ∈ Finset.Ico 1 N, IsChnsSchemeStepWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u n

/-- Definitional unfolding of `IsChnsSchemeWeak`. -/
theorem IsChnsSchemeWeak_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Δt θ ν ε M lam η : ℝ)
    (φ μ : ℕ → W1p volume Ω 2)
    (q : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule Ω)
    (N : ℕ) :
    IsChnsSchemeWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u N ↔
      ∀ n ∈ Finset.Ico 1 N, IsChnsSchemeStepWeak hd1 hd3 hΩ Δt θ ν ε M lam η φ μ q u n := by
  rfl

/-! ### 4. Discrete Energy and Dissipation Functionals -/

/-- Classical discrete spatial energy at time level $k$:
$E_k = \lambda \|\nabla\phi_k\|_{L^2(\Omega)}^2 + \frac{\lambda\eta^2}{2}\|q_k\|_{L^2(\Omega)}^2 +
\|u_k\|_{L^2(\Omega)}^2$. -/
def classicalSpatialEnergy {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam η : ℝ) (φ q : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * (∫ x in Ω, ‖∇ φ x‖ ^ 2) +
    (lam * η ^ 2 / 2) * (∫ x in Ω, (q x) ^ 2) +
    (∫ x in Ω, ‖u x‖ ^ 2)

/-- Definitional unfolding of `classicalSpatialEnergy`. -/
theorem classicalSpatialEnergy_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam η : ℝ) (φ q : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    classicalSpatialEnergy Ω lam η φ q u =
      lam * (∫ x in Ω, ‖∇ φ x‖ ^ 2) +
        (lam * η ^ 2 / 2) * (∫ x in Ω, (q x) ^ 2) +
        (∫ x in Ω, ‖u x‖ ^ 2) := by rfl

/-- Classical initial two-step $G$-energy functional at $(n = 1, 0)$:
$G_1 = \lambda \int_\Omega \|[\nabla\phi_1, \nabla\phi_0]\|_G^2 +
\frac{\lambda\eta^2}{2}\int_\Omega \|[q_1, q_0]\|_G^2 +
\int_\Omega \|[u_1, u_0]\|_G^2$. -/
def classicalInitialPairEnergyG {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ ν ε lam η : ℝ) (φ₀ φ₁ q₀ q₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ φ₁ x, ∇ φ₀ x]) +
    (lam * η ^ 2 / 2) * (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q₁ x, q₀ x]) +
    (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u₁ x, u₀ x])

/-- Definitional unfolding of `classicalInitialPairEnergyG`. -/
theorem classicalInitialPairEnergyG_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ ν ε lam η : ℝ) (φ₀ φ₁ q₀ q₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ u₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    classicalInitialPairEnergyG Ω θ ν ε lam η φ₀ φ₁ q₀ q₁ u₀ u₁ =
      lam * (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ φ₁ x, ∇ φ₀ x]) +
        (lam * η ^ 2 / 2) * (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q₁ x, q₀ x]) +
        (∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u₁ x, u₀ x]) := by rfl

/-- Weak Sobolev discrete spatial energy at time level $k$:
$E_k = \lambda \|\nabla\phi_k\|_{L^2}^2 + \frac{\lambda\eta^2}{2}\|q_k\|_{L^2}^2 +
\|u_k\|_{L^2}^2$. -/
def weakSpatialEnergy {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (lam η : ℝ) (φ : W1p volume Ω 2)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.PDE.solenoidalH10Submodule Ω) : ℝ :=
  lam * ‖W1p.gradient φ‖ ^ 2 + (lam * η ^ 2 / 2) * ‖q‖ ^ 2 +
    ‖TauCeti.PDE.sobolevH10VecValueL (u : TauCeti.PDE.SobolevH10Vec Ω)‖ ^ 2

/-- Definitional unfolding of `weakSpatialEnergy`. -/
theorem weakSpatialEnergy_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (lam η : ℝ) (φ : W1p volume Ω 2)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : TauCeti.PDE.solenoidalH10Submodule Ω) :
    weakSpatialEnergy lam η φ q u =
      lam * ‖W1p.gradient φ‖ ^ 2 + (lam * η ^ 2 / 2) * ‖q‖ ^ 2 +
        ‖TauCeti.PDE.sobolevH10VecValueL (u : TauCeti.PDE.SobolevH10Vec Ω)‖ ^ 2 := by rfl

/-- Weak Sobolev initial two-step $G$-energy functional at $(n = 1, 0)$ in Hilbert norms. -/
def weakInitialPairEnergyG {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε lam η : ℝ) (φ₀ φ₁ : W1p volume Ω 2)
    (q₀ q₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) : ℝ :=
  lam * LinearMultistep.gNormSq (matG2 θ ν ε) ![W1p.gradient φ₁, W1p.gradient φ₀] +
    (lam * η ^ 2 / 2) * LinearMultistep.gNormSq (matG2 θ ν ε) ![q₁, q₀] +
    LinearMultistep.gNormSq (matG2 θ ν ε)
      ![TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω),
        TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)]

/-- Definitional unfolding of `weakInitialPairEnergyG`. -/
theorem weakInitialPairEnergyG_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (θ ν ε lam η : ℝ) (φ₀ φ₁ : W1p volume Ω 2)
    (q₀ q₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ u₁ : TauCeti.PDE.solenoidalH10Submodule Ω) :
    weakInitialPairEnergyG θ ν ε lam η φ₀ φ₁ q₀ q₁ u₀ u₁ =
      lam * LinearMultistep.gNormSq (matG2 θ ν ε) ![W1p.gradient φ₁, W1p.gradient φ₀] +
        (lam * η ^ 2 / 2) * LinearMultistep.gNormSq (matG2 θ ν ε) ![q₁, q₀] +
        LinearMultistep.gNormSq (matG2 θ ν ε)
          ![TauCeti.PDE.sobolevH10VecValueL (u₁ : TauCeti.PDE.SobolevH10Vec Ω),
            TauCeti.PDE.sobolevH10VecValueL (u₀ : TauCeti.PDE.SobolevH10Vec Ω)] := by rfl

end SemiDiscreteScheme

end Papers.arxiv_2608_26046

end
