module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.DissipationDifferentiability
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Stokes Energy Variational Principle, Incompressible Flow, and Sea-Ice Drag

Formalization of Sections 2.2 and 2.4 (`L225-260`, `L332-373`) of arXiv:2610.07236v1 under
standard Lean axioms:
- Stokes energy functional $\mathcal{F}(\mathbf{u}) := \mathcal{J}(\mathbf{u}) -
  \int_\Omega p(\nabla\cdot\mathbf{u})\,\mathrm{d}x - \Phi(\mathbf{u})$ (`eq:condition_on_F`),
  its first variation (`eq:first_variation_energy`), and equivalence of
  $\langle \mathcal{F}'(\mathbf{u}), \mathbf{v} \rangle = 0$ with the weak Stokes equation
  (`eq:weak_form_stokes`).
- Incompressible dissipation potential $\mathcal{J}_{\mathrm{inc}}$ (`subsubsec:incompressible`)
  and Fréchet differentiability of the cubic ocean/atmospheric sea-ice drag potential $\Phi$ on
  $L^3(\Omega; \mathbb{R}^2)$ (`subsubsec:seaice`, `eq:drag_forces`,
  `eq:sea_ice_force_potential`), plus the concentration advection equation (`eq:advection_A`).

## Main declarations

- `Papers.arxiv_2610_07236.pressureDivCLM`, `stokesEnergy`, `hasFDerivAt_stokesEnergy`,
  `stokesEnergy_first_variation_eq`, `stokesEnergy_critical_iff_weak_stokes`,
  `stokesEnergy_critical_iff_weak_stokes_of_viscosity_rel`: Stokes variational principle
  (`eq:condition_on_F`, `eq:first_variation_energy`, `eq:weak_form_stokes`).
- `Papers.arxiv_2610_07236.incompressibleDissipationPotential`: incompressible dissipation
  potential (`subsubsec:incompressible`).
- `Papers.arxiv_2610_07236.oceanDragVec`, `atmosDragVec`, `seaIceForcePotential`,
  `hasFDerivAt_seaIceForcePotential`, `concentration_advection_iff_mass_conservation`:
  depth-integrated sea-ice drag potential, Fréchet derivative, and concentration advection
  (`eq:drag_forces`, `eq:sea_ice_force_potential`, `eq:advection_A`).

## Source correspondence

- `main.tex` (`arXiv:2610.07236v1`):
  `eq:condition_on_F` (`L230-232`), `eq:weak_form_stokes` (`L236-238`),
  `eq:first_variation_energy` (`L242-247`), `eq:relationship_j_viscosity_2` (`L251-253`),
  `subsubsec:incompressible` (`L336-345`), and `subsubsec:seaice` (`eq:drag_forces`,
  `eq:sea_ice_force_potential`, `eq:advection_A`, `L346-373`).

## Formalization notes

- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Elasticity Filter Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius Topology

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "μΩ" => fun Ω : Opens R2 ↦ volume.restrict (Ω : Set R2)
local notation "H1V" => fun Ω : Opens R2 ↦ TauCeti.PDE.SobolevH1Vec Ω

private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s • b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const b)).congr_deriv (by simp)

/-! ### 1. Stokes Energy Functional, First Variation, and Weak Stokes Equation -/

/-- Continuous linear pressure-divergence pairing
$u \mapsto \int_\Omega p (\nabla\cdot u)\,\mathrm{d}x$. -/
def pressureDivCLM {Ω : Opens R2} (p : Lp ℝ 2 (μΩ Ω)) : H1V Ω →L[ℝ] ℝ :=
  (innerSL ℝ p).comp (TauCeti.PDE.sobolevDivL (Ω := Ω))

theorem pressureDivCLM_def {Ω : Opens R2} (p : Lp ℝ 2 (μΩ Ω)) :
    pressureDivCLM p = (innerSL ℝ p).comp (TauCeti.PDE.sobolevDivL (Ω := Ω)) := by rfl

@[simp, grind =]
theorem pressureDivCLM_apply {Ω : Opens R2} (p : Lp ℝ 2 (μΩ Ω)) (u : H1V Ω) :
    pressureDivCLM p u = ∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL u x := by
  rw [pressureDivCLM_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

theorem hasFDerivAt_pressureDiv {Ω : Opens R2} (p : Lp ℝ 2 (μΩ Ω)) (u : H1V Ω) :
    HasFDerivAt (fun w : H1V Ω ↦ ∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL w x)
      (pressureDivCLM p) u := by
  rw [show (fun w : H1V Ω ↦ ∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL w x) =
    pressureDivCLM p from funext fun w ↦ (pressureDivCLM_apply p w).symm]
  exact (pressureDivCLM p).hasFDerivAt

/-- Energy functional $\mathcal{F}(\mathbf{u}) := \mathcal{J}(\mathbf{u}) -
\int_\Omega p(\nabla\cdot\mathbf{u})\,\mathrm{d}x - \Phi(\mathbf{u})$ (`eq:condition_on_F`). -/
def stokesEnergy (Ω : Opens R2) (j : ℝ × ℝ → ℝ) (p : Lp ℝ 2 (μΩ Ω)) (Φ : H1V Ω → ℝ)
    (u : H1V Ω) : ℝ :=
  dissipationPotential Ω j u - (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL u x) - Φ u

theorem stokesEnergy_def (Ω : Opens R2) (j : ℝ × ℝ → ℝ) (p : Lp ℝ 2 (μΩ Ω)) (Φ : H1V Ω → ℝ)
    (u : H1V Ω) : stokesEnergy Ω j p Φ u = dissipationPotential Ω j u -
      (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL u x) - Φ u := by rfl

/-- First variation of `stokesEnergy` (`eq:first_variation_energy`). -/
theorem hasFDerivAt_stokesEnergy {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤) {j : ℝ × ℝ → ℝ}
    (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (p : Lp ℝ 2 (μΩ Ω)) {Φ : H1V Ω → ℝ}
    {Φ' : H1V Ω →L[ℝ] ℝ} {u : H1V Ω} (hΦ : HasFDerivAt Φ Φ' u) : HasFDerivAt
      (stokesEnergy Ω j p Φ)
      (dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u - pressureDivCLM p - Φ') u := by
  rw [show stokesEnergy Ω j p Φ = fun w ↦ dissipationPotential Ω j w -
      (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL w x) - Φ w from
    funext (stokesEnergy_def Ω j p Φ)]
  exact ((hasFDerivAt_dissipationPotential hfin hj hβ0 hC hgrowth u).sub
    (hasFDerivAt_pressureDiv p u)).sub hΦ

private lemma stokesEnergyDeriv_apply {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ,
      |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧ |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|))
    (p : Lp ℝ 2 (μΩ Ω)) (Φ' : H1V Ω →L[ℝ] ℝ) (u v : H1V Ω) :
    (dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u - pressureDivCLM p - Φ') v =
      (∫ x in (Ω : Set R2), ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ) -
        (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL v x) - Φ' v := by
  simp only [sub_apply, dissipationPotentialDeriv_apply, pressureDivCLM_apply]

theorem stokesEnergy_first_variation_eq {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j) (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ, |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧
      |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|)) (p : Lp ℝ 2 (μΩ Ω)) (Φ' : H1V Ω →L[ℝ] ℝ)
    (u v : H1V Ω) : (dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u - pressureDivCLM p - Φ') v =
      (∫ x in (Ω : Set R2), (partialAlpha j (alphaField u x, betaField u x) * alphaField v x +
        (partialBeta j (alphaField u x, betaField u x) / (2 * betaField u x)) *
          ⟪deviatoric (strainMatAt u x), deviatoric (strainMatAt v x)⟫_ℝ)) -
      (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL v x) - Φ' v := by
  rw [stokesEnergyDeriv_apply]; congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [potentialStress_inner_right, alphaField_def, betaField_def, alphaField_def])

private lemma integral_potentialStress_sub_pressure {Ω : Opens R2}
    (hfin : volume (Ω : Set R2) < ⊤) {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j)
    (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ,
      |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧ |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (u v : TauCeti.PDE.SobolevH1Vec Ω) :
    (∫ x in (Ω : Set R2), ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ) -
      (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL v x) =
      ∫ x in (Ω : Set R2), (⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ -
        p x * TauCeti.PDE.sobolevDivL v x) := by
  have hint_p : Integrable (fun x ↦ p x * TauCeti.PDE.sobolevDivL v x)
      (volume.restrict (Ω : Set R2)) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) p (TauCeti.PDE.sobolevDivL v)
  exact (integral_sub (integrable_inner_potentialStress hfin hj hβ0 hC hgrowth u v) hint_p).symm

/-- Equivalence between $\langle \mathcal{F}'(\mathbf{u}), \mathbf{v}\rangle = 0$ on $V$ and the
weak Stokes equation (`eq:weak_form_stokes`). -/
theorem stokesEnergy_critical_iff_weak_stokes {Ω : Opens R2} (hfin : volume (Ω : Set R2) < ⊤)
    {j : ℝ × ℝ → ℝ} (hj : ContDiff ℝ 1 j) (hα0 : ∀ β : ℝ, partialAlpha j (0, β) = 0)
    (hβ0 : ∀ α : ℝ, partialBeta j (α, 0) = 0) {C : ℝ} (hC : 0 ≤ C) (hgrowth : ∀ p : ℝ × ℝ,
      |partialAlpha j p| ≤ C * (1 + |p.1| + |p.2|) ∧ |partialBeta j p| ≤ C * (1 + |p.1| + |p.2|))
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (Φ' : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    (∀ v ∈ V,
        (dissipationPotentialDeriv hfin hj hβ0 hC hgrowth u - pressureDivCLM p - Φ') v = 0) ↔
      ∀ v ∈ V, (∫ x in (Ω : Set R2), ((-(p x) + potentialBulkViscosity j
          (alphaField u x, betaField u x) * TauCeti.PDE.sobolevDivL u x) *
          TauCeti.PDE.sobolevDivL v x + 2 * potentialShearViscosity j
          (alphaField u x, betaField u x) *
          ⟪deviatoric (strainMatAt u x), deviatoric (strainMatAt v x)⟫_ℝ)) - Φ' v = 0 := by
  refine forall₂_congr fun v _ ↦ ?_
  rw [stokesEnergyDeriv_apply]
  refine iff_of_eq (congrArg (fun r ↦ r - Φ' v = 0)
    ((integral_potentialStress_sub_pressure hfin hj hβ0 hC hgrowth p u v).trans ?_))
  refine integral_congr_ae ?_
  filter_upwards [alphaField_ae_eq_sobolevDivL u, alphaField_ae_eq_sobolevDivL v] with x hαu hαv
  have hmul : potentialBulkViscosity j (alphaInv (strainMatAt u x), betaInv (strainMatAt u x)) *
      TauCeti.PDE.sobolevDivL u x = partialAlpha j (alphaInv (strainMatAt u x),
        betaInv (strainMatAt u x)) := by
    rw [← hαu, alphaField_def]
    exact potentialBulkViscosity_mul_alpha j fun h0 ↦ by
      dsimp only at h0
      rw [h0]
      exact hα0 _
  have hsh : 2 * potentialShearViscosity j (alphaInv (strainMatAt u x),
      betaInv (strainMatAt u x)) = partialBeta j (alphaInv (strainMatAt u x),
      betaInv (strainMatAt u x)) / (2 * betaInv (strainMatAt u x)) := by
    rw [potentialShearViscosity_def]; ring
  have h1 : ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ =
      partialAlpha j (alphaInv (strainMatAt u x), betaInv (strainMatAt u x)) *
        TauCeti.PDE.sobolevDivL v x +
      2 * potentialShearViscosity j (alphaField u x, betaField u x) *
        ⟪deviatoric (strainMatAt u x), deviatoric (strainMatAt v x)⟫_ℝ := by
    rw [potentialStress_inner_right, ← alphaField_def v x, ← hαv, alphaField_def u x,
      betaField_def u x, hsh]
  have h2 : (-(p x) + potentialBulkViscosity j (alphaField u x, betaField u x) *
        TauCeti.PDE.sobolevDivL u x) =
      -(p x) + partialAlpha j (alphaInv (strainMatAt u x), betaInv (strainMatAt u x)) := by
    rw [alphaField_def u x, betaField_def u x, hmul]
  rw [h1, h2]; ring

private lemma potentialStress_sub_pressure_pointwise_of_rel {j ζ η : ℝ × ℝ → ℝ}
    (hrel : ∀ α β : ℝ, 0 ≤ β →
      partialAlpha j (α, β) = ζ (α, β) * α ∧ partialBeta j (α, β) = 4 * η (α, β) * β)
    (A B : M2) (p_val div_u div_v : ℝ)
    (hαu : alphaInv A = div_u) (hαv : alphaInv B = div_v) :
    ⟪potentialStress j A, B⟫_ℝ - p_val * div_v =
      (-p_val + ζ (alphaInv A, betaInv A) * div_u) * div_v +
        2 * η (alphaInv A, betaInv A) * ⟪deviatoric A, deviatoric B⟫_ℝ := by
  have hr := hrel (alphaInv A) (betaInv A) (betaInv_nonneg A)
  have hdev : (partialBeta j (alphaInv A, betaInv A) / (2 * betaInv A)) *
      ⟪deviatoric A, deviatoric B⟫_ℝ =
      2 * η (alphaInv A, betaInv A) * ⟪deviatoric A, deviatoric B⟫_ℝ := by
    by_cases hβ : betaInv A = 0
    · rw [betaInv_eq_zero_iff.mp hβ, inner_zero_left, mul_zero, mul_zero]
    · rw [hr.2]
      have hdiv : 4 * η (alphaInv A, betaInv A) * betaInv A / (2 * betaInv A) =
          2 * η (alphaInv A, betaInv A) := by
        rw [show 4 * η (alphaInv A, betaInv A) * betaInv A =
            2 * η (alphaInv A, betaInv A) * (2 * betaInv A) by ring]
        exact mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hβ)
      rw [hdiv]
  rw [potentialStress_inner_right, hr.1, hdev, hαu, hαv]
  ring

/-- Weak Stokes equivalence for any bulk/shear viscosities $(\zeta, \eta)$ satisfying
`eq:relationship_j_viscosity_2` ($\partial_\alpha j = \zeta\alpha$ and
$\partial_\beta j = 4\eta\beta$). -/
theorem stokesEnergy_critical_iff_weak_stokes_of_viscosity_rel {Ω : Opens R2}
    {j ζ η : ℝ × ℝ → ℝ}
    (hrel : ∀ α β : ℝ, 0 ≤ β →
      partialAlpha j (α, β) = ζ (α, β) * α ∧ partialBeta j (α, β) = 4 * η (α, β) * β)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set R2))) (D Φ' : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] ℝ)
    (V : Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω)) (u : TauCeti.PDE.SobolevH1Vec Ω)
    (hD : ∀ v : TauCeti.PDE.SobolevH1Vec Ω,
      D v = ∫ x in (Ω : Set R2), ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ)
    (hint : ∀ v : TauCeti.PDE.SobolevH1Vec Ω,
      Integrable (fun x ↦ ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ)
        (volume.restrict (Ω : Set R2))) :
    (∀ v ∈ V, (D - pressureDivCLM p - Φ') v = 0) ↔
      ∀ v ∈ V, (∫ x in (Ω : Set R2), ((-(p x) + ζ
          (alphaField u x, betaField u x) * TauCeti.PDE.sobolevDivL u x) *
          TauCeti.PDE.sobolevDivL v x + 2 * η
          (alphaField u x, betaField u x) *
          ⟪deviatoric (strainMatAt u x), deviatoric (strainMatAt v x)⟫_ℝ)) - Φ' v = 0 := by
  refine forall₂_congr fun v _ ↦ ?_
  have hDv : (D - pressureDivCLM p - Φ') v =
      (∫ x in (Ω : Set R2), ⟪potentialStress j (strainMatAt u x), strainMatAt v x⟫_ℝ) -
        (∫ x in (Ω : Set R2), p x * TauCeti.PDE.sobolevDivL v x) - Φ' v := by
    simp only [sub_apply, hD, pressureDivCLM_apply]
  rw [hDv]
  have hint_p : Integrable (fun x ↦ p x * TauCeti.PDE.sobolevDivL v x)
      (volume.restrict (Ω : Set R2)) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) p (TauCeti.PDE.sobolevDivL v)
  refine iff_of_eq (congrArg (fun r ↦ r - Φ' v = 0)
    ((integral_sub (hint v) hint_p).symm.trans ?_))
  refine integral_congr_ae ?_
  filter_upwards [alphaField_ae_eq_sobolevDivL u, alphaField_ae_eq_sobolevDivL v] with x hαu hαv
  rw [alphaField_def, betaField_def]
  exact potentialStress_sub_pressure_pointwise_of_rel hrel (strainMatAt u x) (strainMatAt v x)
    (p x) (TauCeti.PDE.sobolevDivL u x) (TauCeti.PDE.sobolevDivL v x)
    (alphaField_def u x ▸ hαu) (alphaField_def v x ▸ hαv)

/-! ### 2. Specialized Fluid Models: Incompressible Flows and Sea-Ice Drag Potential -/

/-- Incompressible dissipation potential $\mathcal{J}_{\mathrm{inc}}(\mathbf{u}) :=
\int_\Omega j(\beta(\mathbf{u}))\,\mathrm{d}x$ (`subsubsec:incompressible`). -/
def incompressibleDissipationPotential (Ω : Opens R2) (jInc : ℝ → ℝ)
    (u : TauCeti.PDE.SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set R2), jInc (betaField u x)

theorem incompressibleDissipationPotential_def (Ω : Opens R2) (jInc : ℝ → ℝ)
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    incompressibleDissipationPotential Ω jInc u =
      ∫ x in (Ω : Set R2), jInc (betaField u x) := by rfl

@[simp]
theorem dissipationPotential_snd_eq_incompressible (Ω : Opens R2) (jInc : ℝ → ℝ)
    (u : TauCeti.PDE.SobolevH1Vec Ω) : dissipationPotential Ω (fun p ↦ jInc p.2) u =
      incompressibleDissipationPotential Ω jInc u := by
  rw [dissipationPotential_def, incompressibleDissipationPotential_def]

theorem dissipationPotential_eq_incompressible_of_div_eq_zero {Ω : Opens R2} (j : ℝ × ℝ → ℝ)
    {u : TauCeti.PDE.SobolevH1Vec Ω} (hdiv : TauCeti.PDE.sobolevDivL u = 0) :
    dissipationPotential Ω j u = incompressibleDissipationPotential Ω (fun β ↦ j (0, β)) u := by
  rw [dissipationPotential_def, incompressibleDissipationPotential_def]
  refine integral_congr_ae ?_
  filter_upwards [alphaField_ae_eq_sobolevDivL u,
    hdiv ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set R2))] with x hα h0
  rw [hα, h0, Pi.zero_apply]

/-- Ocean drag vector $\boldsymbol{\tau}_o(\mathbf{u}) := \rho_o C_o |\mathbf{u}_o - \mathbf{u}|
(\mathbf{u}_o - \mathbf{u})$ (`eq:drag_forces`). -/
def oceanDragVec (ρ_o C_o : ℝ) (u_o u : R2) : R2 := (ρ_o * C_o * ‖u_o - u‖) • (u_o - u)

theorem oceanDragVec_def (ρ_o C_o : ℝ) (u_o u : R2) :
    oceanDragVec ρ_o C_o u_o u = (ρ_o * C_o * ‖u_o - u‖) • (u_o - u) := by rfl

/-- Atmospheric drag vector $\boldsymbol{\tau}_a := \rho_a C_a |\mathbf{u}_a|\mathbf{u}_a$
(`eq:drag_forces`). -/
def atmosDragVec (ρ_a C_a : ℝ) (u_a : R2) : R2 := (ρ_a * C_a * ‖u_a‖) • u_a

theorem atmosDragVec_def (ρ_a C_a : ℝ) (u_a : R2) :
    atmosDragVec ρ_a C_a u_a = (ρ_a * C_a * ‖u_a‖) • u_a := by rfl

theorem hasFDerivAt_seaIceLocalPotential (ρ_o C_o ρ_a C_a : ℝ) (u_o u_a u : R2) :
    HasFDerivAt (fun w : R2 ↦ -(1 / 3 : ℝ) * ρ_o * C_o * ‖u_o - w‖ ^ (3 : ℕ) +
        ρ_a * C_a * ‖u_a‖ * ⟪u_a, w⟫_ℝ)
      (innerSL ℝ (oceanDragVec ρ_o C_o u_o u + atmosDragVec ρ_a C_a u_a)) u := by
  have hcomp : HasFDerivAt (fun w : R2 ↦ ‖u_o - w‖ ^ (3 : ℕ))
      ((((3 : ℝ) * ‖u_o - u‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ (u_o - u)).comp
        (-ContinuousLinearMap.id ℝ R2)) u := by
    rw [show (fun w : R2 ↦ ‖u_o - w‖ ^ (3 : ℕ)) =
        (fun z : R2 ↦ ‖z‖ ^ (3 : ℝ)) ∘ (fun w ↦ u_o - w) by ext w; simp]
    exact (hasFDerivAt_norm_rpow (u_o - u) (by norm_num)).comp u
      (((hasFDerivAt_const u_o u).sub (hasFDerivAt_id u)).congr_fderiv (by simp))
  refine ((hcomp.const_mul (-(1 / 3 : ℝ) * ρ_o * C_o)).add
    ((innerSL ℝ u_a).hasFDerivAt.const_mul (ρ_a * C_a * ‖u_a‖))).congr_fderiv ?_
  ext v; change (-(1 / 3 : ℝ) * ρ_o * C_o) * (((3 : ℝ) * ‖u_o - u‖ ^ ((3 : ℝ) - 2)) *
    ⟪u_o - u, -v⟫_ℝ) + (ρ_a * C_a * ‖u_a‖) * ⟪u_a, v⟫_ℝ =
      ⟪oceanDragVec ρ_o C_o u_o u + atmosDragVec ρ_a C_a u_a, v⟫_ℝ
  rw [inner_neg_right, inner_add_left, oceanDragVec_def, atmosDragVec_def, real_inner_smul_left,
    real_inner_smul_left, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]; ring

scoped instance instFactOneLeThreeENNReal : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- $L^3(\Omega; \mathbb{R}^2)$ space for the cubic sea-ice drag potential. -/
abbrev SeaIceLp3 (Ω : Opens R2) := Lp R2 3 (volume.restrict (Ω : Set R2))

/-- Integral sea-ice ocean and atmospheric drag potential (`eq:sea_ice_force_potential`):
$$\Phi(\mathbf{u}) := -\frac{1}{3}\int_\Omega \rho_o C_o |\mathbf{u}_o - \mathbf{u}|^3\,\mathrm{d}x
+ \int_\Omega \rho_a C_a |\mathbf{u}_a|(\mathbf{u}_a \cdot \mathbf{u})\,\mathrm{d}x.$$ -/
def seaIceForcePotential (Ω : Opens R2) (ρ_o C_o ρ_a C_a : ℝ) (u_o u_a u : SeaIceLp3 Ω) : ℝ :=
  -(1 / 3 : ℝ) * (∫ x in (Ω : Set R2), ρ_o * C_o * ‖u_o x - u x‖ ^ (3 : ℕ)) +
    ∫ x in (Ω : Set R2), ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, u x⟫_ℝ

theorem seaIceForcePotential_def (Ω : Opens R2) (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u : SeaIceLp3 Ω) : seaIceForcePotential Ω ρ_o C_o ρ_a C_a u_o u_a u =
      -(1 / 3 : ℝ) * (∫ x in (Ω : Set R2), ρ_o * C_o * ‖u_o x - u x‖ ^ (3 : ℕ)) +
        ∫ x in (Ω : Set R2), ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, u x⟫_ℝ := by rfl

private lemma cubic_remainder_le (w h : R2) :
    |(1 / 3 : ℝ) * ‖w - h‖ ^ (3 : ℕ) - (1 / 3 : ℝ) * ‖w‖ ^ (3 : ℕ) + ‖w‖ * ⟪w, h⟫_ℝ| ≤
      (2 * ‖w‖ + ‖h‖) * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 / 3 : ℝ) * ‖w - t • h‖ ^ (3 : ℕ) + t * (‖w‖ * ⟪w, h⟫_ℝ)
  have hg (t : ℝ) : HasDerivAt g (⟪‖w‖ • w - ‖w - t • h‖ • (w - t • h), h⟫_ℝ) t := by
    have hin : HasDerivAt (fun s : ℝ ↦ w - s • h) (-h) t :=
      (hasDerivAt_seg w (-h) t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        ext i; change w i - s * h i = w i + s * (-h i); ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * ‖w - s • h‖ ^ (3 : ℕ))
        (-‖w - t • h‖ * ⟪w - t • h, h⟫_ℝ) t := by
      rw [show (fun s : ℝ ↦ (1 / 3 : ℝ) * ‖w - s • h‖ ^ (3 : ℕ)) =
          (fun z : R2 ↦ (1 / 3 : ℝ) * ‖z‖ ^ (3 : ℝ)) ∘ (fun s ↦ w - s • h) by ext s; simp]
      refine (((hasFDerivAt_norm_rpow (w - t • h) (by norm_num)).const_mul
        (1 / 3 : ℝ)).comp_hasDerivAt t hin).congr_deriv ?_
      change (1 / 3 : ℝ) * (((3 : ℝ) * ‖w - t • h‖ ^ ((3 : ℝ) - 2)) * ⟪w - t • h, -h⟫_ℝ) = _
      rw [inner_neg_right, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]; ring
    refine (h1.add ((hasDerivAt_id t).mul_const (‖w‖ * ⟪w, h⟫_ℝ))).congr_deriv ?_
    change -‖w - t • h‖ * ⟪w - t • h, h⟫_ℝ + 1 * (‖w‖ * ⟪w, h⟫_ℝ) = _
    simp only [inner_sub_left, real_inner_smul_left]; ring
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ (2 * ‖w‖ + ‖h‖) * ‖h‖ ^ 2 := fun t ht ↦ by
    rw [(hg t).deriv, Real.norm_eq_abs]; let a := w - t • h
    have haw : ‖a - w‖ = t * ‖h‖ := by
      rw [show a - w = -(t • h) by ext i; change (w i - t * h i) - w i = -(t * h i); ring,
        norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    have ha : ‖a‖ ≤ ‖w‖ + ‖h‖ := (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg h])
    have hvec : ‖‖w‖ • w - ‖a‖ • a‖ ≤ (‖w‖ + ‖a‖) * ‖a - w‖ := by
      rw [show ‖w‖ • w - ‖a‖ • a = ‖w‖ • (w - a) + (‖w‖ - ‖a‖) • a by
        ext i; change ‖w‖ * w i - ‖a‖ * a i = ‖w‖ * (w i - a i) + (‖w‖ - ‖a‖) * a i; ring]
      calc ‖‖w‖ • (w - a) + (‖w‖ - ‖a‖) • a‖
          ≤ ‖w‖ * ‖a - w‖ + |‖w‖ - ‖a‖| * ‖a‖ := (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs,
              norm_sub_rev])
        _ ≤ (‖w‖ + ‖a‖) * ‖a - w‖ := by
            have := abs_norm_sub_norm_le a w; rw [abs_sub_comm] at this; nlinarith [norm_nonneg a]
    calc |⟪‖w‖ • w - ‖a‖ • a, h⟫_ℝ| ≤ ((‖w‖ + ‖a‖) * ‖a - w‖) * ‖h‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hvec (norm_nonneg h))
      _ = ((‖w‖ + ‖a‖) * t) * ‖h‖ ^ 2 := by rw [haw]; ring
      _ ≤ (2 * ‖w‖ + ‖h‖) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right
          (by nlinarith [ht.1, ht.2, norm_nonneg w, norm_nonneg a]) (sq_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg t).differentiableAt) hbd
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg10 : g 1 - g 0 = (1 / 3 : ℝ) * ‖w - h‖ ^ (3 : ℕ) - (1 / 3 : ℝ) * ‖w‖ ^ (3 : ℕ) +
      ‖w‖ * ⟪w, h⟫_ℝ := by
    dsimp only [g]; simp only [one_smul, zero_smul, sub_zero, zero_mul, add_zero]; ring
  rwa [hg10, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt

private lemma memLp_norm_sq_lp3 {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp R2 3 μ) :
    MemLp (fun x ↦ ‖g x‖ ^ 2) (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
  simpa only [show (3 : ℝ≥0∞) / 2 = ENNReal.ofReal (3 / 2 : ℝ) by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num, ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp g).norm_rpow_div (2 : ℝ≥0∞)

private lemma integrable_norm_mul_norm_sq_lp3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp R2 3 μ) : Integrable (fun x ↦ ‖f x‖ * ‖g x‖ ^ 2) μ := by
  have h32 : (ENNReal.ofReal 3).HolderTriple (ENNReal.ofReal (3 / 2 : ℝ)) 1 := ⟨by
    rw [show ENNReal.ofReal 3 = 3 by norm_num, show ENNReal.ofReal (3 / 2 : ℝ) = 3 / 2 by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num,
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_one, ← one_div,
      ← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  exact (by simpa only [show ENNReal.ofReal 3 = 3 by norm_num] using (Lp.memLp f).norm :
    MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 3) μ).integrable_mul (memLp_norm_sq_lp3 g)

private lemma integral_norm_mul_norm_sq_le_lp3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp R2 3 μ) : ∫ x, ‖f x‖ * ‖g x‖ ^ 2 ∂μ ≤ ‖f‖ * ‖g‖ ^ 2 := by
  have hhc : Real.HolderConjugate 3 (3 / 2) := by rw [Real.holderConjugate_iff]; constructor <;>
    norm_num
  have hf : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 3) μ := by
    simpa only [show ENNReal.ofReal 3 = 3 by norm_num] using (Lp.memLp f).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hhc (Filter.Eventually.of_forall fun _ ↦
    norm_nonneg _) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hf (memLp_norm_sq_lp3 g)
  have hf3 : ∫ x, ‖f x‖ ^ (3 : ℝ) ∂μ = ‖f‖ ^ (3 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using
      Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) ENNReal.ofNat_ne_top f
  have hg3 : ∫ x, (‖g x‖ ^ 2) ^ (3 / 2 : ℝ) ∂μ = ‖g‖ ^ (3 : ℝ) := by
    rw [show (fun x ↦ (‖g x‖ ^ 2) ^ (3 / 2 : ℝ)) = fun x ↦ ‖g x‖ ^ (3 : ℝ) from funext fun x ↦ by
      rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num]
    simpa only [ENNReal.toReal_ofNat] using
      Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) ENNReal.ofNat_ne_top g
  rwa [hf3, hg3, ← Real.rpow_mul (norm_nonneg f), ← Real.rpow_mul (norm_nonneg g),
    show (3 : ℝ) * (1 / 3) = 1 by norm_num, show (3 : ℝ) * (1 / (3 / 2)) = 2 by norm_num,
    Real.rpow_one, Real.rpow_two] at h

private lemma integrable_lp3_cube {Ω : Opens R2} (g : SeaIceLp3 Ω) :
    Integrable (fun x ↦ ‖g x‖ ^ (3 : ℕ)) (volume.restrict (Ω : Set R2)) ∧
      ∫ x in (Ω : Set R2), ‖g x‖ ^ (3 : ℕ) = ‖g‖ ^ (3 : ℕ) := by
  have h1 := (Lp.memLp g).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have h2 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) ENNReal.ofNat_ne_top g
  rw [ENNReal.toReal_ofNat] at h1 h2
  exact ⟨by simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h1,
    by simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h2⟩

private lemma drag_inner_ae_bound {Ω : Opens R2} (ρ_o C_o ρ_a C_a : ℝ) (u_o u_a u v : SeaIceLp3 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      |⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), v x⟫_ℝ| ≤
      |ρ_o * C_o| * (‖v x‖ * ‖(u_o - u : SeaIceLp3 Ω) x‖ ^ 2) +
      |ρ_a * C_a| * (‖v x‖ * ‖u_a x‖ ^ 2) := by
  filter_upwards [Lp.coeFn_sub u_o u] with x hwx
  rw [inner_add_left]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [oceanDragVec_def, real_inner_smul_left, abs_mul, abs_mul, abs_norm,
      show u_o x - u x = (u_o - u : SeaIceLp3 Ω) x from hwx.symm]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq (by
      ring)
  · rw [atmosDragVec_def, real_inner_smul_left, abs_mul, abs_mul, abs_norm]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq (by
      ring)

private lemma integrable_drag_inner {Ω : Opens R2} (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u v : SeaIceLp3 Ω) : Integrable (fun x ↦
      ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), v x⟫_ℝ)
      (volume.restrict (Ω : Set R2)) :=
  (((integrable_norm_mul_norm_sq_lp3 v (u_o - u)).const_mul |ρ_o * C_o|).add
    ((integrable_norm_mul_norm_sq_lp3 v u_a).const_mul |ρ_a * C_a|)).mono'
    ((continuous_inner (𝕜 := ℝ) (E := R2)).comp_aestronglyMeasurable
      (((((Lp.aestronglyMeasurable u_o).sub (Lp.aestronglyMeasurable u)).norm.const_mul
        (ρ_o * C_o)).smul ((Lp.aestronglyMeasurable u_o).sub (Lp.aestronglyMeasurable u))).add
        (((Lp.aestronglyMeasurable u_a).norm.const_mul (ρ_a * C_a)).smul
          (Lp.aestronglyMeasurable u_a)) |>.prodMk (Lp.aestronglyMeasurable v)))
    ((drag_inner_ae_bound ρ_o C_o ρ_a C_a u_o u_a u v).mono fun _ hx ↦ by
      simpa only [Pi.add_apply, Real.norm_eq_abs] using hx)

/-- Fréchet derivative operator of `seaIceForcePotential` on $L^3(\Omega; \mathbb{R}^2)$. -/
def seaIceForcePotentialDeriv (Ω : Opens R2) (ρ_o C_o ρ_a C_a : ℝ) (u_o u_a u : SeaIceLp3 Ω) :
    SeaIceLp3 Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x in (Ω : Set R2), ⟪oceanDragVec ρ_o C_o (u_o x) (u x) +
        atmosDragVec ρ_a C_a (u_a x), v x⟫_ℝ
      map_add' := fun v₁ v₂ ↦ by
        have hc : (fun x ↦ ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x),
            (v₁ + v₂ : SeaIceLp3 Ω) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set R2)] fun x ↦
            ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), v₁ x⟫_ℝ +
              ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), v₂ x⟫_ℝ := by
          filter_upwards [Lp.coeFn_add v₁ v₂] with x hx; rw [hx, Pi.add_apply, inner_add_right]
        rw [integral_congr_ae hc, integral_add (integrable_drag_inner ρ_o C_o ρ_a C_a u_o u_a u v₁)
          (integrable_drag_inner ρ_o C_o ρ_a C_a u_o u_a u v₂)]
      map_smul' := fun c v ↦ by
        have hc : (fun x ↦ ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x),
            (c • v : SeaIceLp3 Ω) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set R2)] fun x ↦
            c * ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), v x⟫_ℝ := by
          filter_upwards [Lp.coeFn_smul c v] with x hx
          rw [hx, Pi.smul_apply, real_inner_smul_right]
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae hc, integral_const_mul] }
    (|ρ_o * C_o| * ‖u_o - u‖ ^ 2 + |ρ_a * C_a| * ‖u_a‖ ^ 2)
    fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
      let g1 := fun x ↦ |ρ_o * C_o| * (‖v x‖ * ‖(u_o - u : SeaIceLp3 Ω) x‖ ^ 2)
      let g2 := fun x ↦ |ρ_a * C_a| * (‖v x‖ * ‖u_a x‖ ^ 2)
      have hd1 : Integrable g1 (volume.restrict (Ω : Set R2)) :=
        (integrable_norm_mul_norm_sq_lp3 v (u_o - u)).const_mul |ρ_o * C_o|
      have hd2 : Integrable g2 (volume.restrict (Ω : Set R2)) :=
        (integrable_norm_mul_norm_sq_lp3 v u_a).const_mul |ρ_a * C_a|
      have hadd := integral_add hd1 hd2
      change ∫ x in (Ω : Set R2), (g1 x + g2 x) =
        (∫ x in (Ω : Set R2), g1 x) + (∫ x in (Ω : Set R2), g2 x) at hadd
      have h1 : |∫ x in (Ω : Set R2), ⟪oceanDragVec ρ_o C_o (u_o x) (u x) +
            atmosDragVec ρ_a C_a (u_a x), v x⟫_ℝ| ≤
          (∫ x in (Ω : Set R2), g1 x) + (∫ x in (Ω : Set R2), g2 x) :=
        (abs_integral_le_integral_abs.trans (integral_mono_ae
          (integrable_drag_inner ρ_o C_o ρ_a C_a u_o u_a u v).norm (hd1.add hd2)
          (drag_inner_ae_bound ρ_o C_o ρ_a C_a u_o u_a u v))).trans_eq hadd
      have h1' : (∫ x in (Ω : Set R2), g1 x) + (∫ x in (Ω : Set R2), g2 x) =
          |ρ_o * C_o| * (∫ x in (Ω : Set R2), ‖v x‖ * ‖(u_o - u : SeaIceLp3 Ω) x‖ ^ 2) +
            |ρ_a * C_a| * (∫ x in (Ω : Set R2), ‖v x‖ * ‖u_a x‖ ^ 2) := by
        simp only [g1, g2, integral_const_mul]
      rw [h1'] at h1
      have ha := integral_norm_mul_norm_sq_le_lp3 v (u_o - u)
      have hb := integral_norm_mul_norm_sq_le_lp3 v u_a
      nlinarith [abs_nonneg (ρ_o * C_o), abs_nonneg (ρ_a * C_a)]

@[simp, grind =]
theorem seaIceForcePotentialDeriv_apply (Ω : Opens R2) (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u v : SeaIceLp3 Ω) : seaIceForcePotentialDeriv Ω ρ_o C_o ρ_a C_a u_o u_a u v =
      ∫ x in (Ω : Set R2),
        ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), v x⟫_ℝ := by rfl

/-- Fréchet derivative of `seaIceForcePotential` on $L^3(\Omega; \mathbb{R}^2)$, recovering
ocean and atmospheric drag (`eq:drag_forces`, `eq:sea_ice_force_potential`). -/
theorem hasFDerivAt_seaIceForcePotential (Ω : Opens R2) (ρ_o C_o ρ_a C_a : ℝ)
    (u_o u_a u : SeaIceLp3 Ω) : HasFDerivAt (seaIceForcePotential Ω ρ_o C_o ρ_a C_a u_o u_a)
      (seaIceForcePotentialDeriv Ω ρ_o C_o ρ_a C_a u_o u_a u) u := by
  let w : SeaIceLp3 Ω := u_o - u
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let M : ℝ := |ρ_o * C_o| * (2 * ‖w‖ + 1) + 1; have hM_pos : 0 < M := by dsimp [M]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : SeaIceLp3 Ω) (lt_min zero_lt_one (div_pos hε hM_pos))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hint_cube (z : SeaIceLp3 Ω) :
      Integrable (fun x ↦ ρ_o * C_o * ‖u_o x - z x‖ ^ (3 : ℕ)) (volume.restrict (Ω : Set R2)) :=
    ((integrable_lp3_cube (u_o - z)).1.const_mul (ρ_o * C_o)).congr
      ((Lp.coeFn_sub u_o z).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
  have hint_atm (z : SeaIceLp3 Ω) :
      Integrable (fun x ↦ ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, z x⟫_ℝ) (volume.restrict (Ω : Set R2)) :=
    ((integrable_norm_mul_norm_sq_lp3 z u_a).const_mul |ρ_a * C_a|).mono'
      (((Lp.aestronglyMeasurable u_a).norm.const_mul (ρ_a * C_a)).mul
        ((continuous_inner (𝕜 := ℝ) (E := R2)).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable u_a).prodMk (Lp.aestronglyMeasurable z))))
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_norm]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)).trans_eq
          (by ring))
  let remFn : R2 → ℝ := fun x ↦ -(ρ_o * C_o) *
    ((1 / 3 : ℝ) * ‖w x - h x‖ ^ (3 : ℕ) - (1 / 3 : ℝ) * ‖w x‖ ^ (3 : ℕ) + ‖w x‖ * ⟪w x, h x⟫_ℝ)
  let f1 := fun x ↦ -(1 / 3 : ℝ) * (ρ_o * C_o * ‖u_o x - (u + h : SeaIceLp3 Ω) x‖ ^ (3 : ℕ)) +
    ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, (u + h : SeaIceLp3 Ω) x⟫_ℝ
  let f2 := fun x ↦ -(1 / 3 : ℝ) * (ρ_o * C_o * ‖u_o x - u x‖ ^ (3 : ℕ)) +
    ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, u x⟫_ℝ
  let f3 := fun x ↦ ⟪oceanDragVec ρ_o C_o (u_o x) (u x) + atmosDragVec ρ_a C_a (u_a x), h x⟫_ℝ
  have h1 : Integrable f1 (volume.restrict (Ω : Set R2)) :=
    ((hint_cube (u + h)).const_mul (-(1 / 3 : ℝ))).add (hint_atm (u + h))
  have h2 : Integrable f2 (volume.restrict (Ω : Set R2)) :=
    ((hint_cube u).const_mul (-(1 / 3 : ℝ))).add (hint_atm u)
  have hdrag := integrable_drag_inner ρ_o C_o ρ_a C_a u_o u_a u h
  have hcongr : (fun x ↦ f1 x - f2 x - f3 x) =ᵐ[volume.restrict (Ω : Set R2)] remFn := by
    filter_upwards [Lp.coeFn_add u h, Lp.coeFn_sub u_o u] with x huh hwx
    have hwx' : u_o x - u x = w x := hwx.symm
    have huh' : u_o x - (u + h : SeaIceLp3 Ω) x = w x - h x := by
      rw [huh, Pi.add_apply, ← hwx']; abel
    dsimp only [f1, f2, f3, remFn]; rw [huh', inner_add_left, oceanDragVec_def, atmosDragVec_def,
      real_inner_smul_left, real_inner_smul_left, hwx', huh, Pi.add_apply, inner_add_right]; ring
  have hdiff : seaIceForcePotential Ω ρ_o C_o ρ_a C_a u_o u_a (u + h) -
      seaIceForcePotential Ω ρ_o C_o ρ_a C_a u_o u_a u -
      seaIceForcePotentialDeriv Ω ρ_o C_o ρ_a C_a u_o u_a u h =
      ∫ x in (Ω : Set R2), remFn x := by
    rw [seaIceForcePotential_def, seaIceForcePotential_def, seaIceForcePotentialDeriv_apply]
    have hs1 : (-(1 / 3 : ℝ) * (∫ x in (Ω : Set R2),
          ρ_o * C_o * ‖u_o x - (u + h : SeaIceLp3 Ω) x‖ ^ (3 : ℕ)) +
          ∫ x in (Ω : Set R2), ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, (u + h : SeaIceLp3 Ω) x⟫_ℝ) =
        ∫ x in (Ω : Set R2), f1 x := by
      rw [← integral_const_mul,
        ← integral_add ((hint_cube (u + h)).const_mul _) (hint_atm (u + h))]
    have hs2 : (-(1 / 3 : ℝ) * (∫ x in (Ω : Set R2), ρ_o * C_o * ‖u_o x - u x‖ ^ (3 : ℕ)) +
          ∫ x in (Ω : Set R2), ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, u x⟫_ℝ) =
        ∫ x in (Ω : Set R2), f2 x := by
      rw [← integral_const_mul, ← integral_add ((hint_cube u).const_mul _) (hint_atm u)]
    change (-(1 / 3 : ℝ) * (∫ x in (Ω : Set R2),
          ρ_o * C_o * ‖u_o x - (u + h : SeaIceLp3 Ω) x‖ ^ (3 : ℕ)) +
          ∫ x in (Ω : Set R2), ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, (u + h : SeaIceLp3 Ω) x⟫_ℝ) -
        (-(1 / 3 : ℝ) * (∫ x in (Ω : Set R2), ρ_o * C_o * ‖u_o x - u x‖ ^ (3 : ℕ)) +
          ∫ x in (Ω : Set R2), ρ_a * C_a * ‖u_a x‖ * ⟪u_a x, u x⟫_ℝ) -
        ∫ x in (Ω : Set R2), f3 x = _
    rw [hs1, hs2]
    have hsub1 := (integral_sub h1 h2).symm
    have hsub2 := (integral_sub (h1.sub h2) hdrag).symm
    change (∫ x in (Ω : Set R2), f1 x) - (∫ x in (Ω : Set R2), f2 x) =
      ∫ x in (Ω : Set R2), (f1 x - f2 x) at hsub1
    change (∫ x in (Ω : Set R2), (f1 x - f2 x)) - (∫ x in (Ω : Set R2), f3 x) =
      ∫ x in (Ω : Set R2), (f1 x - f2 x - f3 x) at hsub2
    rw [hsub1, hsub2]; exact integral_congr_ae hcongr
  let g1 := fun x ↦ 2 * |ρ_o * C_o| * (‖w x‖ * ‖h x‖ ^ 2)
  let g2 := fun x ↦ |ρ_o * C_o| * ‖h x‖ ^ (3 : ℕ)
  have hd1 : Integrable g1 (volume.restrict (Ω : Set R2)) :=
    (integrable_norm_mul_norm_sq_lp3 w h).const_mul (2 * |ρ_o * C_o|)
  have hd2 : Integrable g2 (volume.restrict (Ω : Set R2)) :=
    (integrable_lp3_cube h).1.const_mul |ρ_o * C_o|
  have hadd := integral_add hd1 hd2
  change ∫ x in (Ω : Set R2), (g1 x + g2 x) =
    (∫ x in (Ω : Set R2), g1 x) + (∫ x in (Ω : Set R2), g2 x) at hadd
  have hle : |∫ x in (Ω : Set R2), remFn x| ≤
      (∫ x in (Ω : Set R2), g1 x) + (∫ x in (Ω : Set R2), g2 x) :=
    (abs_integral_le_integral_abs.trans (integral_mono (((h1.sub h2).sub hdrag).congr
      hcongr).norm (hd1.add hd2) fun x ↦ by
        dsimp only [remFn, g1, g2, Pi.add_apply]; rw [abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left (cubic_remainder_le (w x) (h x)) (abs_nonneg _)).trans_eq
          (by ring))).trans_eq hadd
  have hle' : (∫ x in (Ω : Set R2), g1 x) + (∫ x in (Ω : Set R2), g2 x) =
      2 * |ρ_o * C_o| * (∫ x in (Ω : Set R2), ‖w x‖ * ‖h x‖ ^ 2) +
        |ρ_o * C_o| * (∫ x in (Ω : Set R2), ‖h x‖ ^ (3 : ℕ)) := by
    simp only [g1, g2, integral_const_mul]
  rw [hle', (integrable_lp3_cube h).2] at hle
  have hh1 : ‖h‖ ^ (3 : ℕ) ≤ ‖h‖ ^ 2 := by
    nlinarith [hh.le.trans (min_le_left _ _), sq_nonneg ‖h‖,
      show ‖h‖ ^ (3 : ℕ) = ‖h‖ * ‖h‖ ^ 2 by ring]
  have hhM : M * ‖h‖ ≤ ε := (mul_le_mul_of_nonneg_left (hh.le.trans (min_le_right _ _))
    hM_pos.le).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  have hM2 : M * ‖h‖ ^ 2 ≤ ε * ‖h‖ := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hhM (norm_nonneg h)
  dsimp only [M] at hM2
  rw [hdiff, Real.norm_eq_abs]; exact hle.trans (by
    nlinarith [integral_norm_mul_norm_sq_le_lp3 w h, abs_nonneg (ρ_o * C_o), sq_nonneg ‖h‖, hh1,
      hM2])

/-- Concentration advection equation (`eq:advection_A`): substituting $\rho(t, x) = \rho_i A(t, x)$
with constant nonzero ice density $\rho_i \ne 0$ into conservation of mass
$\partial_t \rho + \nabla \cdot (\rho \mathbf{u}) = 0$ (`eq:conservation_mass`) is equivalent to
$\partial_t A + \nabla \cdot (A \mathbf{u}) = 0$. -/
theorem concentration_advection_iff_mass_conservation {ρ_i : ℝ} (hρ : ρ_i ≠ 0)
    {A : ℝ → R2 → ℝ} {u : ℝ → R2 → R2} {t : ℝ} {x : R2}
    (hA_t : DifferentiableAt ℝ (fun s ↦ A s x) t)
    (hAu_x : DifferentiableAt ℝ (fun y ↦ A t y • u t y) x) :
    deriv (fun s ↦ ρ_i * A s x) t +
        EuclideanSpace.divergence (fun y ↦ (ρ_i * A t y) • u t y) x = 0 ↔
      deriv (fun s ↦ A s x) t + EuclideanSpace.divergence (fun y ↦ A t y • u t y) x = 0 := by
  have hdt : deriv (fun s ↦ ρ_i * A s x) t = ρ_i * deriv (fun s ↦ A s x) t :=
    deriv_const_mul ρ_i hA_t
  have hdiv : EuclideanSpace.divergence (fun y ↦ (ρ_i * A t y) • u t y) x =
      ρ_i * EuclideanSpace.divergence (fun y ↦ A t y • u t y) x := by
    simp only [EuclideanSpace.divergence_def, EuclideanSpace.coordPartialDeriv_def, Finset.mul_sum]
    have hf : fderiv ℝ (fun y ↦ (ρ_i * A t y) • u t y) x =
        ρ_i • fderiv ℝ (fun y ↦ A t y • u t y) x := by
      have hfun : (fun y ↦ (ρ_i * A t y) • u t y) = ρ_i • fun y ↦ A t y • u t y :=
        funext fun y ↦ mul_smul ρ_i (A t y) (u t y)
      rw [hfun]
      exact (hAu_x.hasFDerivAt.const_smul ρ_i).fderiv
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf, smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [hdt, hdiv, ← mul_add, mul_eq_zero, or_iff_right hρ]

end Papers.arxiv_2610_07236
