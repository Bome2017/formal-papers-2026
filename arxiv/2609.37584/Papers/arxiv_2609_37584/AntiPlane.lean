module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Anti-Plane Shear Reduction and Localized Plastic Increments

Formalization of Section 3 (`\label{sec:localized_plastic}`) of Heiner Olbermann and
Hidde Schönberger, *Formation of shear bands through discrete localized plastic increments*,
arXiv:2609.37584v1 (2026-09-29), reducing quasistatic linearized elasto-plasticity with
constrained plastic increments to two-dimensional scalar anti-plane (mode-III) shear on an
open domain $\Omega \subset \mathbb{R}^2$.

1. **Dirichlet Boundary Subspaces and Plasticity Space**: defines `AntiPlaneShear.DirichletSubspace`
   (closed subspace of $W^{1,2}(\Omega)$ containing $W^{1,2}_0(\Omega)$ with Poincaré coercivity)
   with canonical constructors `DirichletSubspace.mixedLipschitz` and
   `DirichletSubspace.pureDirichlet`, together with `AntiPlaneShear.AntiPlanePlasticity`.
2. **Energy, Dissipation, and Localized Increments**: defines `antiPlaneEnergy`,
   `antiPlaneDissipation`, `omegaDelta` ($\Omega_\delta$), `ballPlasticIncrement`, and
   `antiPlaneIncrements` ($\mathcal{I}_{\gamma_0,\delta}$), proving `ball_subset_of_mem_omegaDelta`.
3. **Variational Displacement, Stress, and Superposition**: solves the equilibrium equation via
   Lax--Milgram (`antiPlaneDisplacement`), defines `antiPlaneStress` and `displacementUpdate`
   (`\label{eq:displacementupdate}`), and proves superposition (`\label{eq:newdisplacementstress}`).
4. **Reduced Energy, Energy Change, and Permissible Sets**: defines `antiPlaneJ0`,
   `antiPlaneReducedEnergy`, `antiPlaneEnergyChange`, `antiPlaneArgmin`, `antiPlaneBcal`, and
   `antiPlaneAcal` (`\label{eq:12}`, `\label{eq:Acal}`).
5. **Weyl Harmonicity and Mean-Value Formulas**: proves weak harmonicity of `displacementUpdate`
   on $B_\delta(y)$, constructs `HarmonicOnNhd` representatives `harmonicUpdateGrad` and
   `harmonicStressAt`, and derives `\label{eq:quadraticcorr}` and `\label{eq:changestz}` via
   `InnerProductSpace.HarmonicOnNhd.setIntegral_ball_eq`.
6. **Non-Degenerate Witness**: constructs `pureDirichlet` and `mixedLipschitz` witnesses on
   $\Omega = B_4(0) \subset \mathbb{R}^2$ at $y = 0$, $\delta = 1$, showing strictly negative
   energy change for uniform shear boundary data.

## Main declarations

* `AntiPlaneShear.DirichletSubspace`, `AntiPlaneShear.DirichletSubspace.mixedLipschitz`,
  `AntiPlaneShear.DirichletSubspace.pureDirichlet`, `AntiPlaneShear.AntiPlanePlasticity`.
* `AntiPlaneShear.antiPlaneEnergy`, `AntiPlaneShear.antiPlaneDissipation`,
  `AntiPlaneShear.omegaDelta`, `AntiPlaneShear.ballPlasticIncrement`,
  `AntiPlaneShear.antiPlaneIncrements`, `AntiPlaneShear.ball_subset_of_mem_omegaDelta`.
* `AntiPlaneShear.antiPlaneDisplacement`, `AntiPlaneShear.antiPlaneStress`,
  `AntiPlaneShear.displacementUpdate`,
  `AntiPlaneShear.antiPlaneDisplacement_add_ballPlasticIncrement`,
  `AntiPlaneShear.antiPlaneStress_add_ballPlasticIncrement`.
* `AntiPlaneShear.antiPlaneJ0`, `AntiPlaneShear.antiPlaneReducedEnergy`,
  `AntiPlaneShear.antiPlaneEnergyChange`, `AntiPlaneShear.antiPlaneArgmin`,
  `AntiPlaneShear.antiPlaneBcal`, `AntiPlaneShear.antiPlaneAcal`.
* `AntiPlaneShear.harmonicUpdateGrad`, `AntiPlaneShear.harmonicStressAt`,
  `AntiPlaneShear.antiPlaneJ0_ballPlasticIncrement_eq`,
  `AntiPlaneShear.antiPlaneEnergyChange_ballPlasticIncrement_eq`.
* `AntiPlaneShear.antiPlane_witness_ball4`.

## Source correspondence

Corresponds to `OlbermannSchonberger26.tex`, Section 3 (`\label{sec:localized_plastic}`,
arXiv:2609.37584v1, 2026-09-29):
* `\label{eq:increments}`: `omegaDelta`, `ballPlasticIncrement`, `antiPlaneIncrements`.
* `\label{eq:changestz}`: `harmonicStressAt`, `antiPlaneEnergyChange_ballPlasticIncrement_eq`.
* `\label{eq:12}`: `antiPlaneBcal`, `mem_antiPlaneBcal_zero`, `mem_antiPlaneBcal_succ_iff`.
* `\label{eq:Acal}`: `antiPlaneAcal`, `mem_antiPlaneAcal_zero`, `mem_antiPlaneAcal_succ_iff`.
* `\label{eq:displacementupdate}`: `displacementUpdate`, `eq_displacementUpdate_iff`,
  `existsUnique_displacementUpdate`.
* `\label{eq:newdisplacementstress}`: `antiPlaneDisplacement_add_ballPlasticIncrement`,
  `antiPlaneStress_add_ballPlasticIncrement`.
* `\label{eq:quadraticcorr}`: `harmonicUpdateGrad`, `antiPlaneJ0_ballPlasticIncrement_eq`.

## Formalization notes

None.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_2609_37584.AntiPlaneShear

open TauCeti TauCeti.PDE

/-! ### 1. Dirichlet Subspaces and Plasticity Space -/

section SubspaceAndPlasticity

/-- Closed subspace of `W^{1,2}(Ω)` encoding homogeneous Dirichlet conditions on `Γ ⊆ ∂Ω`,
containing `W^{1,2}_0(Ω)` and satisfying a Poincaré coercivity bound. -/
@[ext]
structure DirichletSubspace (Ω : Opens (EuclideanSpace ℝ (Fin 2))) where
  /-- The underlying closed linear subspace of `W^{1,2}(Ω)`. -/
  sub : Submodule ℝ (W1p volume Ω 2)
  /-- Norm-closedness of `sub` in `W^{1,2}(Ω)`. -/
  isClosed : IsClosed (sub : Set (W1p volume Ω 2))
  /-- Inclusion `W^{1,2}_0(Ω) ≤ sub`. -/
  w1p0_le : (w1p0Submodule volume Ω 2).toSubmodule ≤ sub
  /-- Poincaré coercivity `∃ C > 0, ∀ v ∈ sub, C * ‖v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2`. -/
  poincare : ∃ C : ℝ, 0 < C ∧ ∀ v ∈ sub, C * ‖v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2

/-- Closedness of the underlying set of a `DirichletSubspace`. -/
instance instIsClosedDirichletSubspace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (D : DirichletSubspace Ω) : IsClosed (D.sub : Set (W1p volume Ω 2)) :=
  D.isClosed

/-- Completeness of `D.sub` as a closed subspace of `W^{1,2}(Ω)`. -/
instance instCompleteSpaceDirichletSubspace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (D : DirichletSubspace Ω) : CompleteSpace D.sub :=
  D.isClosed.completeSpace_coe

/-- Canonical mixed-Dirichlet `DirichletSubspace` on a connected bounded Lipschitz domain
`Ω ⊂ ℝ²` with Dirichlet boundary part `Γ` of positive surface measure. -/
def DirichletSubspace.mixedLipschitz {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))) Γ) :
    DirichletSubspace Ω where
  sub := scalarMixedDirichletSubmodule zero_lt_two hΩ Γ
  isClosed := isClosed_scalarMixedDirichletSubmodule zero_lt_two hΩ Γ
  w1p0_le := w1p0Submodule_le_scalarMixedDirichletSubmodule zero_lt_two hΩ Γ
  poincare := exists_poincare_scalarMixedDirichlet zero_lt_two hΩ hconn.isPreconnected hΓ

/-- Canonical pure-Dirichlet `DirichletSubspace` `W^{1,2}_0(Ω)` on any bounded open domain
`Ω ⊂ ℝ²`. -/
def DirichletSubspace.pureDirichlet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    DirichletSubspace Ω where
  sub := (w1p0Submodule volume Ω 2).toSubmodule
  isClosed := (w1p0Submodule volume Ω 2).isClosed
  w1p0_le := le_rfl
  poincare := by
    obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
    let R : ℝ := max R₀ 1
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball 0 R :=
      hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
    refine ⟨((2 * R) ^ 2 + 1)⁻¹, by positivity, fun v hv ↦ ?_⟩
    have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub hv
    have hsq_val : ‖W1p.value v‖ ^ 2 ≤ (2 * R) ^ 2 * ‖W1p.gradient v‖ ^ 2 := by
      nlinarith [norm_nonneg (W1p.value v), norm_nonneg (W1p.gradient v)]
    have hnorm_sq : ‖v‖ ^ 2 ≤ ((2 * R) ^ 2 + 1) * ‖W1p.gradient v‖ ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith
    rw [inv_mul_le_iff₀ (by positivity)]; linarith

/-- Anti-plane plasticity space `L²(Ω; ℝ²)` for an open set `Ω ⊆ ℝ²`. -/
abbrev AntiPlanePlasticity (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :=
  Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))

end SubspaceAndPlasticity

/-! ### 2. Energy, Dissipation, and Localized Plastic Increments -/

section EnergyDissipationIncrements

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Dimensionally reduced anti-plane elastic energy `ℰ(u, p)` with bulk modulus `μ` and
Dirichlet boundary condition `u - g ∈ D.sub`, equal to `⊤` when `u - g ∉ D.sub`. -/
@[expose] def antiPlaneEnergy (D : DirichletSubspace Ω) (μ : ℝ) (g u : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) : EReal := by
  classical
  exact if u - g ∈ D.sub then ((μ / 2 * ‖W1p.gradient u - p‖ ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `antiPlaneEnergy`. -/
theorem antiPlaneEnergy_def (D : DirichletSubspace Ω) (μ : ℝ) (g u : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) :
    antiPlaneEnergy D μ g u p =
      @ite EReal (u - g ∈ D.sub) (Classical.propDecidable _)
        ((μ / 2 * ‖W1p.gradient u - p‖ ^ 2 : ℝ) : EReal) ⊤ := rfl

/-- Evaluation of `antiPlaneEnergy` when `u - g ∈ D.sub`. -/
theorem antiPlaneEnergy_of_sub_mem {D : DirichletSubspace Ω} (μ : ℝ) {g u : W1p volume Ω 2}
    (hu : u - g ∈ D.sub) (p : AntiPlanePlasticity Ω) :
    antiPlaneEnergy D μ g u p = ((μ / 2 * ‖W1p.gradient u - p‖ ^ 2 : ℝ) : EReal) := by
  classical
  rw [antiPlaneEnergy_def]
  simp [hu]

/-- Evaluation of `antiPlaneEnergy` when `u - g ∉ D.sub`. -/
theorem antiPlaneEnergy_of_sub_notMem {D : DirichletSubspace Ω} (μ : ℝ) {g u : W1p volume Ω 2}
    (hu : u - g ∉ D.sub) (p : AntiPlanePlasticity Ω) :
    antiPlaneEnergy D μ g u p = ⊤ := by
  classical
  rw [antiPlaneEnergy_def]
  simp [hu]

/-- Nonnegativity of `antiPlaneEnergy` for `μ ≥ 0`. -/
theorem antiPlaneEnergy_nonneg {D : DirichletSubspace Ω} {μ : ℝ} (hμ : 0 ≤ μ)
    (g u : W1p volume Ω 2) (p : AntiPlanePlasticity Ω) :
    0 ≤ antiPlaneEnergy D μ g u p := by
  by_cases hu : u - g ∈ D.sub
  · rw [antiPlaneEnergy_of_sub_mem μ hu]; exact EReal.coe_nonneg.mpr (by positivity)
  · rw [antiPlaneEnergy_of_sub_notMem μ hu]; exact le_top

/-- Anti-plane dissipation potential `𝒟(q) = σ_c ∫_Ω |q| dx` with yield strength `σ_c`. -/
@[expose] def antiPlaneDissipation (σ_c : ℝ) (q : AntiPlanePlasticity Ω) : ℝ :=
  σ_c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖q x‖

/-- Definitional unfolding of `antiPlaneDissipation`. -/
theorem antiPlaneDissipation_def (σ_c : ℝ) (q : AntiPlanePlasticity Ω) :
    antiPlaneDissipation σ_c q =
      σ_c * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖q x‖ := rfl

/-- Dissipation vanishes at the zero increment. -/
@[simp, grind =]
theorem antiPlaneDissipation_zero (σ_c : ℝ) :
    antiPlaneDissipation σ_c (0 : AntiPlanePlasticity Ω) = 0 := by
  rw [antiPlaneDissipation_def]
  have hzero : (0 : AntiPlanePlasticity Ω) =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ 0 :=
    Lp.coeFn_zero _ 2 _
  have h0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖(0 : AntiPlanePlasticity Ω) x‖) =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ 0 :=
    hzero.mono fun x hx ↦ by dsimp only; rw [hx, norm_zero]
  rw [integral_congr_ae h0, integral_zero, mul_zero]

/-- On any bounded open set `Ω`, every `q ∈ AntiPlanePlasticity Ω` has integrable norm on `Ω`. -/
theorem integrable_norm_of_isBounded
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (q : AntiPlanePlasticity Ω) :
    Integrable (fun x ↦ ‖q x‖) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hfin : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top.ne
  simpa only [Measure.restrict_univ] using
    (integrableOn_Lp_of_measure_ne_top q one_le_two hfin).norm

/-- Positive homogeneity of `antiPlaneDissipation` for nonnegative scalars. -/
theorem antiPlaneDissipation_smul (σ_c : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (q : AntiPlanePlasticity Ω) :
    antiPlaneDissipation σ_c (c • q) = c * antiPlaneDissipation σ_c q := by
  rw [antiPlaneDissipation_def, antiPlaneDissipation_def]
  have hae : (fun x ↦ ‖(c • q) x‖) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ c * ‖q x‖ := by
    filter_upwards [Lp.coeFn_smul c q] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
  rw [integral_congr_ae hae, integral_const_mul]; ring

/-- Interior region `Ω_δ := {x ∈ Ω | δ ≤ dist(x, ∂Ω)}` of points at distance at least `δ` from
the boundary `∂Ω`. -/
@[expose] def omegaDelta (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
    δ ≤ Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))}

/-- Definitional unfolding of `omegaDelta`. -/
theorem omegaDelta_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) :
    omegaDelta Ω δ = {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) |
      δ ≤ Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))} := rfl

/-- Membership characterization for `omegaDelta`. -/
@[simp, grind =]
theorem mem_omegaDelta_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ omegaDelta Ω δ ↔ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      δ ≤ Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- `omegaDelta Ω δ` is contained in `Ω`. -/
theorem omegaDelta_subset (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) :
    omegaDelta Ω δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun _ hx ↦ hx.1

/-- If `y ∈ omegaDelta Ω δ`, then the open ball `ball y δ` lies inside `Ω`. -/
theorem ball_subset_of_mem_omegaDelta {δ : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ omegaDelta Ω δ) :
    ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz
  by_contra hzΩ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y + t • (z - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ (Ω : Set (EuclideanSpace ℝ (Fin 2)))}
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hzΩ⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, h1⟩ fun t ht ↦ ht.1.1, csInf_le hS_bdd h1⟩
  have ht₀_S : t₀ ∈ S :=
    (isClosed_Icc.inter (Ω.isOpen.isClosed_compl.preimage hγ_cont)).csInf_mem ⟨1, h1⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases lt_or_ge 0 t₀ with hlt | hle
    · exact hlt
    · exfalso
      have ht₀0 : t₀ = 0 := le_antisymm hle ht₀_mem.1
      rw [ht₀0] at ht₀_S
      exact ht₀_S.2 (by simpa [γ] using hy.1)
  have hγ_cl : γ t₀ ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ε, _, hεU⟩ := Metric.nhds_basis_ball.mem_iff.mp
      ((hγ_cont.continuousAt (x := t₀)).preimage_mem_nhds hU)
    let t' : ℝ := max 0 (t₀ - ε / 2)
    have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith)
    have ht'_Ω : γ t' ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      by_contra hnot
      exact ht'_lt.not_ge (csInf_le hS_bdd ⟨⟨le_max_left _ _, ht'_lt.le.trans ht₀_mem.2⟩, hnot⟩)
    have ht'_dist : dist t' t₀ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (t₀ - ε / 2)]
    exact ⟨γ t', hεU ht'_dist, ht'_Ω⟩
  have hγ_fr : γ t₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨hγ_cl, by rw [Ω.isOpen.interior_eq]; exact ht₀_S.2⟩
  have hdist : dist y (γ t₀) < δ := by
    rw [dist_eq_norm, show y - γ t₀ = -(t₀ • (z - y)) by simp [γ], norm_neg,
      norm_smul, Real.norm_of_nonneg ht₀_mem.1, ← dist_eq_norm z y]
    calc t₀ * dist z y ≤ 1 * dist z y := mul_le_mul_of_nonneg_right ht₀_mem.2 dist_nonneg
      _ < δ := by simpa using mem_ball.mp hz
  linarith [Metric.infDist_le_dist_of_mem (x := y) hγ_fr, hy.2]

private lemma restrict_measure_ball_ne_top (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (ball y δ) ≠ ⊤ :=
  ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne

/-- Localized plastic increment `γ₀ 1_{B_δ(y)} ν` in `AntiPlanePlasticity Ω = L²(Ω; ℝ²)`. -/
@[expose] def ballPlasticIncrement {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) : AntiPlanePlasticity Ω :=
  indicatorConstLp 2 (s := ball y δ) measurableSet_ball
    (((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne) (γ₀ • ν)

/-- Definitional unfolding of `ballPlasticIncrement`. -/
theorem ballPlasticIncrement_def (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    (ballPlasticIncrement y ν γ₀ δ : AntiPlanePlasticity Ω) =
      indicatorConstLp 2 (s := ball y δ) measurableSet_ball
        (((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne) (γ₀ • ν) := rfl

/-- Almost-everywhere representative of `ballPlasticIncrement`. -/
theorem ballPlasticIncrement_coeFn (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    ⇑(ballPlasticIncrement y ν γ₀ δ : AntiPlanePlasticity Ω) =ᵐ[volume.restrict (Ω : Set _)]
      (ball y δ).indicator (fun _ ↦ γ₀ • ν) := by
  rw [ballPlasticIncrement_def]
  exact indicatorConstLp_coeFn

/-- Scalar homogeneity `ballPlasticIncrement y ν γ₀ δ = γ₀ • ballPlasticIncrement y ν 1 δ`. -/
theorem ballPlasticIncrement_smul (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    (ballPlasticIncrement y ν γ₀ δ : AntiPlanePlasticity Ω) =
      γ₀ • ballPlasticIncrement y ν 1 δ := by
  ext1
  filter_upwards [ballPlasticIncrement_coeFn (Ω := Ω) y ν γ₀ δ,
    Lp.coeFn_smul γ₀ (ballPlasticIncrement (Ω := Ω) y ν 1 δ),
    ballPlasticIncrement_coeFn (Ω := Ω) y ν 1 δ] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3]
  by_cases hx : x ∈ ball y δ <;> simp [hx]

/-- `L²(Ω)` inner product against `ballPlasticIncrement y ν γ₀ δ` when `ball y δ ⊆ Ω`. -/
theorem inner_ballPlasticIncrement_eq {y ν : EuclideanSpace ℝ (Fin 2)} {γ₀ δ : ℝ}
    (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (f : AntiPlanePlasticity Ω) :
    ⟪f, ballPlasticIncrement y ν γ₀ δ⟫_ℝ = γ₀ * ∫ x in ball y δ, ⟪f x, ν⟫_ℝ := by
  rw [real_inner_comm, ballPlasticIncrement_def,
    L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ f measurableSet_ball (γ₀ • ν)
      (restrict_measure_ball_ne_top Ω y δ),
    Measure.restrict_restrict_of_subset hball]
  simp_rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm ν, integral_const_mul]

/-- Nonvanishing of `ballPlasticIncrement y ν γ₀ δ` when `δ > 0`, `ball y δ ⊆ Ω`, `γ₀ ≠ 0`,
and `ν ≠ 0`. -/
theorem ballPlasticIncrement_ne_zero {y ν : EuclideanSpace ℝ (Fin 2)} {γ₀ δ : ℝ}
    (hδ : 0 < δ) (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hγ₀ : γ₀ ≠ 0) (hν : ν ≠ 0) :
    (ballPlasticIncrement y ν γ₀ δ : AntiPlanePlasticity Ω) ≠ 0 := by
  intro hzero
  have hnorm : ‖(ballPlasticIncrement y ν γ₀ δ : AntiPlanePlasticity Ω)‖ = 0 := by
    rw [hzero, norm_zero]
  have heq : ‖(ballPlasticIncrement y ν γ₀ δ : AntiPlanePlasticity Ω)‖ =
      ‖γ₀ • ν‖ * (volume.restrict (Ω : Set _)).real (ball y δ) ^ (1 / (2 : ℝ)) := by
    rw [ballPlasticIncrement_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
  have hmeas : (volume.restrict (Ω : Set _)).real (ball y δ) = volume.real (ball y δ) := by
    rw [measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr hball]
  have hpos_vol : 0 < volume.real (ball y δ) :=
    ENNReal.toReal_pos (measure_ball_pos volume y hδ).ne' measure_ball_lt_top.ne
  have hpos_smul : 0 < ‖γ₀ • ν‖ := norm_pos_iff.mpr (smul_ne_zero hγ₀ hν)
  rw [heq, hmeas] at hnorm
  have hpos : 0 < ‖γ₀ • ν‖ * volume.real (ball y δ) ^ (1 / (2 : ℝ)) := by positivity
  linarith

/-- Dissipation of `ballPlasticIncrement y ν γ₀ δ` for `γ₀ ≥ 0`, `ν ∈ S¹`, and `ball y δ ⊆ Ω`. -/
theorem antiPlaneDissipation_ballPlasticIncrement (σ_c : ℝ)
    {y ν : EuclideanSpace ℝ (Fin 2)} {γ₀ δ : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hν : ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    antiPlaneDissipation σ_c (ballPlasticIncrement (Ω := Ω) y ν γ₀ δ) =
      σ_c * γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal := by
  have hν_norm : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
  rw [antiPlaneDissipation_def]
  have hae : (fun x ↦ ‖(ballPlasticIncrement (Ω := Ω) y ν γ₀ δ) x‖)
      =ᵐ[volume.restrict (Ω : Set _)] (ball y δ).indicator (fun _ ↦ γ₀) := by
    filter_upwards [ballPlasticIncrement_coeFn (Ω := Ω) y ν γ₀ δ] with x hx
    rw [hx]
    by_cases hxb : x ∈ ball y δ <;> simp [hxb, norm_smul, Real.norm_of_nonneg hγ₀, hν_norm]
  rw [integral_congr_ae hae, integral_indicator measurableSet_ball,
    Measure.restrict_restrict_of_subset hball, setIntegral_const, smul_eq_mul, Measure.real_def,
    Measure.addHaar_ball_center volume y δ]
  ring

/-- Set of admissible localized plastic increments
`ℐ_{γ₀, δ} := {0} ∪ { γ₀ 1_{B_δ(y)} ν | ν ∈ S¹, y ∈ δ Λ ∩ Ω_δ }`. -/
@[expose] def antiPlaneIncrements (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Λ : Set (EuclideanSpace ℝ (Fin 2))) (γ₀ δ : ℝ) : Set (AntiPlanePlasticity Ω) :=
  {0} ∪ {q : AntiPlanePlasticity Ω | ∃ ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ, q = ballPlasticIncrement y ν γ₀ δ}

/-- Definitional unfolding of `antiPlaneIncrements`. -/
theorem antiPlaneIncrements_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Λ : Set (EuclideanSpace ℝ (Fin 2))) (γ₀ δ : ℝ) :
    antiPlaneIncrements Ω Λ γ₀ δ =
      {0} ∪ {q : AntiPlanePlasticity Ω | ∃ ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ, q = ballPlasticIncrement y ν γ₀ δ} := rfl

/-- Membership characterization for `antiPlaneIncrements`. -/
@[simp, grind =]
theorem mem_antiPlaneIncrements_iff {Λ : Set (EuclideanSpace ℝ (Fin 2))} {γ₀ δ : ℝ}
    {q : AntiPlanePlasticity Ω} :
    q ∈ antiPlaneIncrements Ω Λ γ₀ δ ↔
      q = 0 ∨ ∃ ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ, q = ballPlasticIncrement y ν γ₀ δ := Iff.rfl

/-- Zero always belongs to `antiPlaneIncrements`. -/
theorem zero_mem_antiPlaneIncrements (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Λ : Set (EuclideanSpace ℝ (Fin 2))) (γ₀ δ : ℝ) :
    (0 : AntiPlanePlasticity Ω) ∈ antiPlaneIncrements Ω Λ γ₀ δ :=
  Or.inl rfl

/-- A localized plastic increment with `ν ∈ S¹` and `y ∈ δ Λ ∩ Ω_δ` lies in `ℐ_{γ₀, δ}`. -/
theorem ballPlasticIncrement_mem_antiPlaneIncrements {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    {γ₀ δ : ℝ} {y ν : EuclideanSpace ℝ (Fin 2)}
    (hν : ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hy : y ∈ (δ • Λ) ∩ omegaDelta Ω δ) :
    ballPlasticIncrement (Ω := Ω) y ν γ₀ δ ∈ antiPlaneIncrements Ω Λ γ₀ δ :=
  Or.inr ⟨ν, hν, y, hy, rfl⟩

end EnergyDissipationIncrements

/-! ### 3. Lax--Milgram Displacement, Stress, and Superposition -/

section DisplacementAndStress

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

private def dirichletBilinForm (D : DirichletSubspace Ω) : D.sub →L[ℝ] D.sub →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (W1p.gradientL.comp D.sub.subtypeL)
    (W1p.gradientL.comp D.sub.subtypeL)

private lemma dirichletBilinForm_apply (D : DirichletSubspace Ω) (u v : D.sub) :
    dirichletBilinForm D u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  simp [dirichletBilinForm]

private lemma isCoercive_dirichletBilinForm (D : DirichletSubspace Ω) :
    IsCoercive (dirichletBilinForm D) := by
  obtain ⟨C, hC, hpoinc⟩ := D.poincare
  refine ⟨C, hC, fun v ↦ ?_⟩
  rw [dirichletBilinForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← sq, ← Submodule.norm_coe v]
  exact hpoinc v v.2

private lemma existsUnique_displacement_sub (D : DirichletSubspace Ω) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) :
    ∃! u₀ : D.sub, ∀ v : D.sub,
      ⟪W1p.gradient (u₀ : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        ⟪p - W1p.gradient g, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  let ℓ : StrongDual ℝ D.sub :=
    (innerSL ℝ (p - W1p.gradient g)).comp (W1p.gradientL.comp D.sub.subtypeL)
  have hℓ : ∀ v : D.sub, ℓ v = ⟪p - W1p.gradient g, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ :=
    fun v ↦ by simp [ℓ, ← inner_sub_left]
  simpa only [dirichletBilinForm_apply, hℓ] using
    (isCoercive_dirichletBilinForm D).existsUnique_forall_eq ℓ

/-- Unique equilibrium displacement `u(p) ∈ W^{1,2}(Ω)` minimizing `ℰ(·, p)` subject to
`u - g ∈ D.sub`, constructed via Lax--Milgram. -/
def antiPlaneDisplacement (D : DirichletSubspace Ω) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) : W1p volume Ω 2 :=
  g + ((existsUnique_displacement_sub D g p).choose : W1p volume Ω 2)

/-- `antiPlaneDisplacement D g p` satisfies `u - g ∈ D.sub`. -/
theorem antiPlaneDisplacement_sub_mem (D : DirichletSubspace Ω) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) :
    antiPlaneDisplacement D g p - g ∈ D.sub := by
  rw [antiPlaneDisplacement, add_sub_cancel_left]
  exact Submodule.coe_mem _

/-- Weak Euler--Lagrange equation for `antiPlaneDisplacement D g p`:
`⟪∇u(p) - p, ∇v⟫_{L²(Ω)} = 0` for every `v ∈ D.sub`. -/
theorem antiPlaneDisplacement_weak (D : DirichletSubspace Ω) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) (v : W1p volume Ω 2) (hv : v ∈ D.sub) :
    ⟪W1p.gradient (antiPlaneDisplacement D g p) - p, W1p.gradient v⟫_ℝ = 0 := by
  let u₀ : D.sub := (existsUnique_displacement_sub D g p).choose
  have hweak : ⟪W1p.gradient (u₀ : W1p volume Ω 2), W1p.gradient v⟫_ℝ =
      ⟪p - W1p.gradient g, W1p.gradient v⟫_ℝ :=
    (existsUnique_displacement_sub D g p).choose_spec.1 ⟨v, hv⟩
  have hdisp : antiPlaneDisplacement D g p = g + (u₀ : W1p volume Ω 2) := rfl
  rw [hdisp, ← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply,
    inner_sub_left, inner_add_left, hweak, inner_sub_left]
  ring

/-- Uniqueness characterization of `antiPlaneDisplacement D g p`. -/
theorem eq_antiPlaneDisplacement_iff {D : DirichletSubspace Ω} {g u : W1p volume Ω 2}
    {p : AntiPlanePlasticity Ω} :
    u = antiPlaneDisplacement D g p ↔
      u - g ∈ D.sub ∧ ∀ v ∈ D.sub, ⟪W1p.gradient u - p, W1p.gradient v⟫_ℝ = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨antiPlaneDisplacement_sub_mem D g p,
    antiPlaneDisplacement_weak D g p⟩, fun ⟨hug, hweak⟩ ↦ ?_⟩
  let u₁ := antiPlaneDisplacement D g p
  let v : W1p volume Ω 2 := u - u₁
  have hv_mem : v ∈ D.sub := by
    have heq : v = (u - g) - (u₁ - g) := by dsimp only [v]; abel
    rw [heq]; exact D.sub.sub_mem hug (antiPlaneDisplacement_sub_mem D g p)
  have hgrad : W1p.gradient v = (W1p.gradient u - p) - (W1p.gradient u₁ - p) := by
    simp only [v, W1p.gradient_sub]; abel
  have hdiff : ‖W1p.gradient v‖ ^ 2 = 0 := by
    calc ‖W1p.gradient v‖ ^ 2 = ⟪W1p.gradient v, W1p.gradient v⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪(W1p.gradient u - p) - (W1p.gradient u₁ - p), W1p.gradient v⟫_ℝ := by rw [hgrad]
      _ = ⟪W1p.gradient u - p, W1p.gradient v⟫_ℝ - ⟪W1p.gradient u₁ - p, W1p.gradient v⟫_ℝ :=
          inner_sub_left _ _ _
      _ = 0 := by rw [hweak v hv_mem, antiPlaneDisplacement_weak D g p v hv_mem, sub_self]
  obtain ⟨C, hC, hpoinc⟩ := D.poincare
  have hv_sq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hdiff ▸ hpoinc v hv_mem) hC
  have hv_norm : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
  exact sub_eq_zero.mp (norm_eq_zero.mp hv_norm)

/-- Existence and uniqueness of the weak equilibrium displacement via Lax--Milgram. -/
theorem existsUnique_antiPlaneDisplacement (D : DirichletSubspace Ω) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) :
    ∃! u : W1p volume Ω 2,
      u - g ∈ D.sub ∧ ∀ v ∈ D.sub, ⟪W1p.gradient u - p, W1p.gradient v⟫_ℝ = 0 :=
  ⟨antiPlaneDisplacement D g p,
    ⟨antiPlaneDisplacement_sub_mem D g p, antiPlaneDisplacement_weak D g p⟩,
    fun _ hu ↦ eq_antiPlaneDisplacement_iff.mpr hu⟩

/-- Variational minimization: for `μ ≥ 0`, `antiPlaneDisplacement D g p` minimizes
`antiPlaneEnergy D μ g · p` over `W^{1,2}(Ω)`. -/
theorem antiPlaneDisplacement_isMin {D : DirichletSubspace Ω} {μ : ℝ} (hμ : 0 ≤ μ)
    (g u : W1p volume Ω 2) (p : AntiPlanePlasticity Ω) :
    antiPlaneEnergy D μ g (antiPlaneDisplacement D g p) p ≤ antiPlaneEnergy D μ g u p := by
  rw [antiPlaneEnergy_of_sub_mem μ (antiPlaneDisplacement_sub_mem D g p)]
  by_cases hu : u - g ∈ D.sub
  · rw [antiPlaneEnergy_of_sub_mem μ hu, EReal.coe_le_coe_iff]
    let v : W1p volume Ω 2 := u - antiPlaneDisplacement D g p
    have hv : v ∈ D.sub := by
      have heq : v = (u - g) - (antiPlaneDisplacement D g p - g) := by dsimp only [v]; abel
      rw [heq]; exact D.sub.sub_mem hu (antiPlaneDisplacement_sub_mem D g p)
    have hsplit : W1p.gradient u - p =
        (W1p.gradient (antiPlaneDisplacement D g p) - p) + W1p.gradient v := by
      simp only [v, W1p.gradient_sub]; abel
    rw [hsplit, norm_add_sq_real, antiPlaneDisplacement_weak D g p v hv, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  · rw [antiPlaneEnergy_of_sub_notMem μ hu]; exact le_top

/-- Anti-plane stress `σ(p) := μ (∇u(p) - p) ∈ L²(Ω; ℝ²)`. -/
@[expose] def antiPlaneStress (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) : AntiPlanePlasticity Ω :=
  μ • (W1p.gradient (antiPlaneDisplacement D g p) - p)

/-- Definitional unfolding of `antiPlaneStress`. -/
theorem antiPlaneStress_def (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) :
    antiPlaneStress D μ g p = μ • (W1p.gradient (antiPlaneDisplacement D g p) - p) := rfl

/-- Divergence-free weak equation for `antiPlaneStress D μ g p` against test vectors in `D.sub`. -/
theorem inner_antiPlaneStress_gradient_eq_zero (D : DirichletSubspace Ω) (μ : ℝ)
    (g : W1p volume Ω 2) (p : AntiPlanePlasticity Ω) {v : W1p volume Ω 2} (hv : v ∈ D.sub) :
    ⟪antiPlaneStress D μ g p, W1p.gradient v⟫_ℝ = 0 := by
  rw [antiPlaneStress_def, inner_smul_left, RCLike.conj_to_real,
    antiPlaneDisplacement_weak D g p v hv, mul_zero]

/-- Displacement update `w_{ν,y} ∈ D.sub` minimizing the elastic energy for the unit localized
plastic increment `1_{B_δ(y)} ν`. -/
@[expose] def displacementUpdate (D : DirichletSubspace Ω) (y ν : EuclideanSpace ℝ (Fin 2))
    (δ : ℝ) : W1p volume Ω 2 :=
  antiPlaneDisplacement D 0 (ballPlasticIncrement y ν 1 δ)

/-- Definitional unfolding of `displacementUpdate`. -/
theorem displacementUpdate_def (D : DirichletSubspace Ω) (y ν : EuclideanSpace ℝ (Fin 2))
    (δ : ℝ) :
    displacementUpdate D y ν δ =
      antiPlaneDisplacement D 0 (ballPlasticIncrement y ν 1 δ) := rfl

/-- `displacementUpdate D y ν δ` satisfies `w_{ν,y} ∈ D.sub`. -/
theorem displacementUpdate_mem (D : DirichletSubspace Ω) (y ν : EuclideanSpace ℝ (Fin 2))
    (δ : ℝ) :
    displacementUpdate D y ν δ ∈ D.sub := by
  simpa only [displacementUpdate_def, sub_zero] using
    antiPlaneDisplacement_sub_mem D 0 (ballPlasticIncrement y ν 1 δ)

/-- Weak Euler--Lagrange equation for `displacementUpdate`:
`⟪∇w_{ν,y} - 1_{B_δ(y)} ν, ∇v⟫_{L²(Ω)} = 0` for all `v ∈ D.sub`. -/
theorem displacementUpdate_weak (D : DirichletSubspace Ω) (y ν : EuclideanSpace ℝ (Fin 2))
    (δ : ℝ) (v : W1p volume Ω 2) (hv : v ∈ D.sub) :
    ⟪W1p.gradient (displacementUpdate D y ν δ) - ballPlasticIncrement y ν 1 δ,
      W1p.gradient v⟫_ℝ = 0 :=
  antiPlaneDisplacement_weak D 0 (ballPlasticIncrement y ν 1 δ) v hv

/-- Uniqueness characterization of `displacementUpdate` from its weak Euler--Lagrange equation.
-/
theorem eq_displacementUpdate_iff {D : DirichletSubspace Ω} {y ν : EuclideanSpace ℝ (Fin 2)}
    {δ : ℝ} {w : W1p volume Ω 2} :
    w = displacementUpdate D y ν δ ↔
      w ∈ D.sub ∧
        ∀ v ∈ D.sub, ⟪W1p.gradient w - ballPlasticIncrement y ν 1 δ, W1p.gradient v⟫_ℝ = 0 := by
  simpa only [displacementUpdate_def, sub_zero] using
    (eq_antiPlaneDisplacement_iff (D := D) (g := 0) (u := w)
      (p := ballPlasticIncrement y ν 1 δ))

/-- Existence and uniqueness of the weak displacement update for `1_{B_δ(y)} ν`. -/
theorem existsUnique_displacementUpdate (D : DirichletSubspace Ω)
    (y ν : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    ∃! w : W1p volume Ω 2, w ∈ D.sub ∧
      ∀ v ∈ D.sub, ⟪W1p.gradient w - ballPlasticIncrement y ν 1 δ, W1p.gradient v⟫_ℝ = 0 :=
  ⟨displacementUpdate D y ν δ,
    ⟨displacementUpdate_mem D y ν δ, displacementUpdate_weak D y ν δ⟩,
    fun _ hw ↦ eq_displacementUpdate_iff.mpr hw⟩

/-- Superposition for general plastic increments: `u(p + q) = u(p) + u₀(q)`. -/
theorem antiPlaneDisplacement_add (D : DirichletSubspace Ω) (g : W1p volume Ω 2)
    (p q : AntiPlanePlasticity Ω) :
    antiPlaneDisplacement D g (p + q) =
      antiPlaneDisplacement D g p + antiPlaneDisplacement D 0 q := by
  symm; rw [eq_antiPlaneDisplacement_iff]; refine ⟨?_, fun v hv ↦ ?_⟩
  · have heq : antiPlaneDisplacement D g p + antiPlaneDisplacement D 0 q - g =
        (antiPlaneDisplacement D g p - g) + (antiPlaneDisplacement D 0 q - 0) := by abel
    rw [heq]; exact D.sub.add_mem (antiPlaneDisplacement_sub_mem D g p)
      (antiPlaneDisplacement_sub_mem D 0 q)
  · rw [W1p.gradient_add, show W1p.gradient (antiPlaneDisplacement D g p) +
        W1p.gradient (antiPlaneDisplacement D 0 q) - (p + q) =
      (W1p.gradient (antiPlaneDisplacement D g p) - p) +
        (W1p.gradient (antiPlaneDisplacement D 0 q) - q) by abel,
      inner_add_left, antiPlaneDisplacement_weak D g p v hv,
      antiPlaneDisplacement_weak D 0 q v hv, add_zero]

/-- Homogeneity of zero-boundary displacement response: `u₀(c • q) = c • u₀(q)`. -/
theorem antiPlaneDisplacement_zero_smul (D : DirichletSubspace Ω) (c : ℝ)
    (q : AntiPlanePlasticity Ω) :
    antiPlaneDisplacement D 0 (c • q) = c • antiPlaneDisplacement D 0 q := by
  symm; rw [eq_antiPlaneDisplacement_iff]; refine ⟨?_, fun v hv ↦ ?_⟩
  · have hmem : antiPlaneDisplacement D 0 q ∈ D.sub := by
      simpa only [sub_zero] using antiPlaneDisplacement_sub_mem D 0 q
    rw [sub_zero]; exact D.sub.smul_mem c hmem
  · have hgrad : W1p.gradient (c • antiPlaneDisplacement D 0 q) =
        c • W1p.gradient (antiPlaneDisplacement D 0 q) := by
      simp only [← W1p.gradientL_apply, map_smul]
    rw [hgrad, ← smul_sub, inner_smul_left, RCLike.conj_to_real,
      antiPlaneDisplacement_weak D 0 q v hv, mul_zero]

/-- Superposition identity for the equilibrium displacement under a localized ball increment:
`u(p + q_{ν,y}) = u(p) + γ₀ w_{ν,y}`. -/
theorem antiPlaneDisplacement_add_ballPlasticIncrement (D : DirichletSubspace Ω)
    (g : W1p volume Ω 2) (p : AntiPlanePlasticity Ω)
    (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    antiPlaneDisplacement D g (p + ballPlasticIncrement y ν γ₀ δ) =
      antiPlaneDisplacement D g p + γ₀ • displacementUpdate D y ν δ := by
  rw [antiPlaneDisplacement_add, ballPlasticIncrement_smul,
    antiPlaneDisplacement_zero_smul, displacementUpdate_def]

/-- Superposition identity for the equilibrium stress under a localized ball increment:
`σ(p + q_{ν,y}) = σ(p) + γ₀ μ (∇w_{ν,y} - 1_{B_δ(y)} ν)`. -/
theorem antiPlaneStress_add_ballPlasticIncrement (D : DirichletSubspace Ω) (μ : ℝ)
    (g : W1p volume Ω 2) (p : AntiPlanePlasticity Ω)
    (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ) :
    antiPlaneStress D μ g (p + ballPlasticIncrement y ν γ₀ δ) =
      antiPlaneStress D μ g p +
        (γ₀ * μ) • (W1p.gradient (displacementUpdate D y ν δ) - ballPlasticIncrement y ν 1 δ) := by
  rw [antiPlaneStress_def, antiPlaneStress_def,
    antiPlaneDisplacement_add_ballPlasticIncrement, W1p.gradient_add,
    show W1p.gradient (γ₀ • displacementUpdate D y ν δ) =
      γ₀ • W1p.gradient (displacementUpdate D y ν δ) by
        simp only [← W1p.gradientL_apply, map_smul],
    ballPlasticIncrement_smul,
    show W1p.gradient (antiPlaneDisplacement D g p) +
        γ₀ • W1p.gradient (displacementUpdate D y ν δ) -
        (p + γ₀ • ballPlasticIncrement y ν 1 δ) =
      (W1p.gradient (antiPlaneDisplacement D g p) - p) +
        γ₀ • (W1p.gradient (displacementUpdate D y ν δ) - ballPlasticIncrement y ν 1 δ) by
        simp only [smul_sub]; abel,
    smul_add, smul_smul, mul_comm μ γ₀]

end DisplacementAndStress

/-! ### 4. Reduced Energy `J₀`, Energy Change `ℱ_p`, and Permissible Sets `ℬ_k`, `𝒜_k` -/

section EnergyChangeAndSets

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Reduced elastic energy `𝒥₀(q) = min_{w ∈ D.sub} (μ / 2) ‖∇w - q‖²`. -/
@[expose] def antiPlaneJ0 (D : DirichletSubspace Ω) (μ : ℝ) (q : AntiPlanePlasticity Ω) : ℝ :=
  (μ / 2) * ‖W1p.gradient (antiPlaneDisplacement D 0 q) - q‖ ^ 2

/-- Definitional unfolding of `antiPlaneJ0`. -/
theorem antiPlaneJ0_def (D : DirichletSubspace Ω) (μ : ℝ) (q : AntiPlanePlasticity Ω) :
    antiPlaneJ0 D μ q = (μ / 2) * ‖W1p.gradient (antiPlaneDisplacement D 0 q) - q‖ ^ 2 := rfl

/-- Nonnegativity of `antiPlaneJ0 D μ q` for `μ ≥ 0`. -/
theorem antiPlaneJ0_nonneg {D : DirichletSubspace Ω} {μ : ℝ} (hμ : 0 ≤ μ)
    (q : AntiPlanePlasticity Ω) : 0 ≤ antiPlaneJ0 D μ q := by
  rw [antiPlaneJ0_def]; positivity

/-- Minimization property of `antiPlaneJ0` over `D.sub`. -/
theorem antiPlaneJ0_le_of_mem {D : DirichletSubspace Ω} {μ : ℝ} (hμ : 0 ≤ μ)
    (q : AntiPlanePlasticity Ω) {w : W1p volume Ω 2} (hw : w ∈ D.sub) :
    antiPlaneJ0 D μ q ≤ (μ / 2) * ‖W1p.gradient w - q‖ ^ 2 := by
  have hmin := antiPlaneDisplacement_isMin (D := D) hμ 0 w q
  rw [antiPlaneEnergy_of_sub_mem μ (antiPlaneDisplacement_sub_mem D 0 q),
    antiPlaneEnergy_of_sub_mem μ (by simpa only [sub_zero] using hw),
    EReal.coe_le_coe_iff] at hmin
  exact hmin

/-- Quadratic scaling `𝒥₀(c • q) = c² 𝒥₀(q)`. -/
theorem antiPlaneJ0_smul (D : DirichletSubspace Ω) (μ c : ℝ) (q : AntiPlanePlasticity Ω) :
    antiPlaneJ0 D μ (c • q) = c ^ 2 * antiPlaneJ0 D μ q := by
  rw [antiPlaneJ0_def, antiPlaneJ0_def, antiPlaneDisplacement_zero_smul,
    show W1p.gradient (c • antiPlaneDisplacement D 0 q) =
      c • W1p.gradient (antiPlaneDisplacement D 0 q) by
        simp only [← W1p.gradientL_apply, map_smul],
    ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Reduced elastic energy `𝒥(p) := ℰ(u(p), p) = (μ / 2) ‖∇u(p) - p‖²`. -/
@[expose] def antiPlaneReducedEnergy (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) : ℝ :=
  (μ / 2) * ‖W1p.gradient (antiPlaneDisplacement D g p) - p‖ ^ 2

/-- Definitional unfolding of `antiPlaneReducedEnergy`. -/
theorem antiPlaneReducedEnergy_def (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) :
    antiPlaneReducedEnergy D μ g p =
      (μ / 2) * ‖W1p.gradient (antiPlaneDisplacement D g p) - p‖ ^ 2 := rfl

/-- `antiPlaneEnergy` at `antiPlaneDisplacement D g p` equals `antiPlaneReducedEnergy`. -/
theorem antiPlaneEnergy_antiPlaneDisplacement (D : DirichletSubspace Ω) (μ : ℝ)
    (g : W1p volume Ω 2) (p : AntiPlanePlasticity Ω) :
    antiPlaneEnergy D μ g (antiPlaneDisplacement D g p) p =
      (antiPlaneReducedEnergy D μ g p : EReal) :=
  antiPlaneEnergy_of_sub_mem μ (antiPlaneDisplacement_sub_mem D g p) p

/-- Elastic energy increment identity `𝒥(p + q) - 𝒥(p) = -⟪σ(p), q⟫_{L²(Ω)} + 𝒥₀(q)`. -/
theorem antiPlaneReducedEnergy_sub_eq (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p q : AntiPlanePlasticity Ω) :
    antiPlaneReducedEnergy D μ g (p + q) - antiPlaneReducedEnergy D μ g p =
      -⟪antiPlaneStress D μ g p, q⟫_ℝ + antiPlaneJ0 D μ q := by
  let u := antiPlaneDisplacement D g p
  let w := antiPlaneDisplacement D 0 q
  have hw_mem : w ∈ D.sub := by
    simpa only [w, sub_zero] using antiPlaneDisplacement_sub_mem D 0 q
  have hsplit : W1p.gradient (antiPlaneDisplacement D g (p + q)) - (p + q) =
      (W1p.gradient u - p) + (W1p.gradient w - q) := by
    rw [antiPlaneDisplacement_add, W1p.gradient_add]; abel
  rw [antiPlaneReducedEnergy_def, antiPlaneReducedEnergy_def, hsplit, norm_add_sq_real,
    antiPlaneStress_def, antiPlaneJ0_def, inner_smul_left, RCLike.conj_to_real]
  have hperp : ⟪W1p.gradient u - p, W1p.gradient w - q⟫_ℝ = -⟪W1p.gradient u - p, q⟫_ℝ := by
    rw [inner_sub_right, antiPlaneDisplacement_weak D g p w hw_mem, zero_sub]
  rw [hperp]; ring

/-- Constrained energy-change functional `ℱ_p(q) := 𝒥(p + q) - 𝒥(p) + 𝒟_ℐ(q)`, taking value `⊤`
for `q ∉ ℐ`. -/
@[expose] def antiPlaneEnergyChange (D : DirichletSubspace Ω) (μ σ_c : ℝ) (g : W1p volume Ω 2)
    (I : Set (AntiPlanePlasticity Ω)) (p q : AntiPlanePlasticity Ω) : EReal := by
  classical
  exact if q ∈ I then
    ((antiPlaneReducedEnergy D μ g (p + q) - antiPlaneReducedEnergy D μ g p +
      antiPlaneDissipation σ_c q : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `antiPlaneEnergyChange`. -/
theorem antiPlaneEnergyChange_def (D : DirichletSubspace Ω) (μ σ_c : ℝ) (g : W1p volume Ω 2)
    (I : Set (AntiPlanePlasticity Ω)) (p q : AntiPlanePlasticity Ω) :
    antiPlaneEnergyChange D μ σ_c g I p q =
      @ite EReal (q ∈ I) (Classical.propDecidable _)
        ((antiPlaneReducedEnergy D μ g (p + q) - antiPlaneReducedEnergy D μ g p +
          antiPlaneDissipation σ_c q : ℝ) : EReal) ⊤ := rfl

/-- Evaluation of `antiPlaneEnergyChange` on an admissible increment `q ∈ I`. -/
theorem antiPlaneEnergyChange_of_mem {D : DirichletSubspace Ω} (μ σ_c : ℝ) (g : W1p volume Ω 2)
    {I : Set (AntiPlanePlasticity Ω)} {p q : AntiPlanePlasticity Ω} (hq : q ∈ I) :
    antiPlaneEnergyChange D μ σ_c g I p q =
      ((antiPlaneReducedEnergy D μ g (p + q) - antiPlaneReducedEnergy D μ g p +
        antiPlaneDissipation σ_c q : ℝ) : EReal) := by
  classical
  rw [antiPlaneEnergyChange_def]
  simp [hq]

/-- Evaluation of `antiPlaneEnergyChange` on an inadmissible increment `q ∉ I`. -/
theorem antiPlaneEnergyChange_of_notMem {D : DirichletSubspace Ω} (μ σ_c : ℝ)
    (g : W1p volume Ω 2) {I : Set (AntiPlanePlasticity Ω)} {p q : AntiPlanePlasticity Ω}
    (hq : q ∉ I) :
    antiPlaneEnergyChange D μ σ_c g I p q = ⊤ := by
  classical
  rw [antiPlaneEnergyChange_def]
  simp [hq]

/-- When `0 ∈ I`, the energy change at the zero increment vanishes: `ℱ_p(0) = 0`. -/
@[simp]
theorem antiPlaneEnergyChange_zero {D : DirichletSubspace Ω} (μ σ_c : ℝ) (g : W1p volume Ω 2)
    {I : Set (AntiPlanePlasticity Ω)} (h0 : (0 : AntiPlanePlasticity Ω) ∈ I)
    (p : AntiPlanePlasticity Ω) :
    antiPlaneEnergyChange D μ σ_c g I p 0 = 0 := by
  rw [antiPlaneEnergyChange_of_mem μ σ_c g h0, add_zero, sub_self,
    antiPlaneDissipation_zero, zero_add, EReal.coe_zero]

/-- Stress-pairing representation of `antiPlaneEnergyChange` on admissible increments `q ∈ I`. -/
theorem antiPlaneEnergyChange_eq_inner_add_J0 {D : DirichletSubspace Ω} (μ σ_c : ℝ)
    (g : W1p volume Ω 2) {I : Set (AntiPlanePlasticity Ω)} {p q : AntiPlanePlasticity Ω}
    (hq : q ∈ I) :
    antiPlaneEnergyChange D μ σ_c g I p q =
      ((-⟪antiPlaneStress D μ g p, q⟫_ℝ + antiPlaneJ0 D μ q +
        antiPlaneDissipation σ_c q : ℝ) : EReal) := by
  rw [antiPlaneEnergyChange_of_mem μ σ_c g hq, antiPlaneReducedEnergy_sub_eq]

/-- Set of proper minimizers `argmin F` of an `EReal`-valued functional `F`. -/
@[expose] def antiPlaneArgmin (F : AntiPlanePlasticity Ω → EReal) :
    Set (AntiPlanePlasticity Ω) :=
  {q | F q ≠ ⊤ ∧ ∀ q', F q ≤ F q'}

/-- Definitional unfolding of `antiPlaneArgmin`. -/
theorem antiPlaneArgmin_def (F : AntiPlanePlasticity Ω → EReal) :
    antiPlaneArgmin F = {q | F q ≠ ⊤ ∧ ∀ q', F q ≤ F q'} := rfl

/-- Membership characterization for `antiPlaneArgmin`. -/
@[simp, grind =]
theorem mem_antiPlaneArgmin_iff {F : AntiPlanePlasticity Ω → EReal}
    {q : AntiPlanePlasticity Ω} :
    q ∈ antiPlaneArgmin F ↔ F q ≠ ⊤ ∧ ∀ q', F q ≤ F q' := Iff.rfl

/-- When `0 ∈ I`, `q ∈ argmin ℱ_p` is equivalent to `∀ q', ℱ_p(q) ≤ ℱ_p(q')`. -/
theorem mem_antiPlaneArgmin_energyChange_iff {D : DirichletSubspace Ω} (μ σ_c : ℝ)
    (g : W1p volume Ω 2) {I : Set (AntiPlanePlasticity Ω)}
    (h0 : (0 : AntiPlanePlasticity Ω) ∈ I) (p q : AntiPlanePlasticity Ω) :
    q ∈ antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p) ↔
      ∀ q', antiPlaneEnergyChange D μ σ_c g I p q ≤ antiPlaneEnergyChange D μ σ_c g I p q' := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hle : antiPlaneEnergyChange D μ σ_c g I p q ≤ 0 := by
    simpa only [antiPlaneEnergyChange_zero μ σ_c g h0 p] using h 0
  exact ne_top_of_le_ne_top EReal.zero_ne_top hle

/-- Permissible cascade states `ℬ_k(p)` reachable from `p` in `k` nontrivial minimizing steps.
-/
@[expose] def antiPlaneBcal (D : DirichletSubspace Ω) (μ σ_c : ℝ) (g : W1p volume Ω 2)
    (I : Set (AntiPlanePlasticity Ω)) (p : AntiPlanePlasticity Ω) :
    ℕ → Set (AntiPlanePlasticity Ω)
  | 0 => {p}
  | k + 1 =>
    ⋃ p' ∈ antiPlaneBcal D μ σ_c g I p k,
      {r | ∃ q ∈ antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p'), r = p' + q ∧ r ≠ p'}

/-- Base step `antiPlaneBcal ... p 0 = {p}`. -/
@[simp]
theorem antiPlaneBcal_zero (D : DirichletSubspace Ω) (μ σ_c : ℝ) (g : W1p volume Ω 2)
    (I : Set (AntiPlanePlasticity Ω)) (p : AntiPlanePlasticity Ω) :
    antiPlaneBcal D μ σ_c g I p 0 = {p} := rfl

/-- Membership in `ℬ₀(p)`. -/
theorem mem_antiPlaneBcal_zero {D : DirichletSubspace Ω} {μ σ_c : ℝ} {g : W1p volume Ω 2}
    {I : Set (AntiPlanePlasticity Ω)} {p r : AntiPlanePlasticity Ω} :
    r ∈ antiPlaneBcal D μ σ_c g I p 0 ↔ r = p := Iff.rfl

/-- Inductive step characterizing membership in `antiPlaneBcal ... p (k + 1)`. -/
theorem mem_antiPlaneBcal_succ_iff {D : DirichletSubspace Ω} {μ σ_c : ℝ}
    {g : W1p volume Ω 2} {I : Set (AntiPlanePlasticity Ω)} {p r : AntiPlanePlasticity Ω}
    {k : ℕ} :
    r ∈ antiPlaneBcal D μ σ_c g I p (k + 1) ↔
      ∃ p' ∈ antiPlaneBcal D μ σ_c g I p k,
        ∃ q ∈ antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p'),
          q ≠ 0 ∧ r = p' + q := by
  simp only [antiPlaneBcal, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨p', hp', q, hq, rfl, hne⟩
    exact ⟨p', hp', q, hq, fun hq0 ↦ hne (by rw [hq0, add_zero]), rfl⟩
  · rintro ⟨p', hp', q, hq, hq0, rfl⟩
    exact ⟨p', hp', q, hq, rfl, fun h ↦ hq0 (add_eq_left.mp h)⟩

/-- Permissible cascade states `𝒜_k(p)` reachable from `p` in at most `k` minimizing steps. -/
@[expose] def antiPlaneAcal (D : DirichletSubspace Ω) (μ σ_c : ℝ) (g : W1p volume Ω 2)
    (I : Set (AntiPlanePlasticity Ω)) (p : AntiPlanePlasticity Ω) :
    ℕ → Set (AntiPlanePlasticity Ω)
  | 0 => {p}
  | k + 1 =>
    antiPlaneBcal D μ σ_c g I p (k + 1) ∪
      ⋃ p' ∈ antiPlaneAcal D μ σ_c g I p k,
        {r | (∃ q ∈ antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p'), r = p' + q) ∧ r = p'}

/-- Base step `antiPlaneAcal ... p 0 = {p}`. -/
@[simp]
theorem antiPlaneAcal_zero (D : DirichletSubspace Ω) (μ σ_c : ℝ) (g : W1p volume Ω 2)
    (I : Set (AntiPlanePlasticity Ω)) (p : AntiPlanePlasticity Ω) :
    antiPlaneAcal D μ σ_c g I p 0 = {p} := rfl

/-- Membership in `𝒜₀(p)`. -/
theorem mem_antiPlaneAcal_zero {D : DirichletSubspace Ω} {μ σ_c : ℝ} {g : W1p volume Ω 2}
    {I : Set (AntiPlanePlasticity Ω)} {p r : AntiPlanePlasticity Ω} :
    r ∈ antiPlaneAcal D μ σ_c g I p 0 ↔ r = p := Iff.rfl

/-- Inductive step characterizing membership in `antiPlaneAcal ... p (k + 1)`. -/
theorem mem_antiPlaneAcal_succ_iff {D : DirichletSubspace Ω} {μ σ_c : ℝ}
    {g : W1p volume Ω 2} {I : Set (AntiPlanePlasticity Ω)} {p r : AntiPlanePlasticity Ω}
    {k : ℕ} :
    r ∈ antiPlaneAcal D μ σ_c g I p (k + 1) ↔
      r ∈ antiPlaneBcal D μ σ_c g I p (k + 1) ∨
        (r ∈ antiPlaneAcal D μ σ_c g I p k ∧
          (0 : AntiPlanePlasticity Ω) ∈ antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I r)) := by
  simp only [antiPlaneAcal, mem_union, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro (hb | ⟨p', hp', ⟨q, hq, hr⟩, rfl⟩)
    · exact Or.inl hb
    · refine Or.inr ⟨hp', ?_⟩
      have hq0 : q = 0 := add_eq_left.mp hr.symm
      rwa [← hq0]
  · rintro (hb | ⟨hr, h0⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨r, hr, ⟨0, h0, (add_zero r).symm⟩, rfl⟩

/-- Inclusion `ℬ_k(p) ⊆ 𝒜_k(p)` for all `k : ℕ`. -/
theorem antiPlaneBcal_subset_antiPlaneAcal (D : DirichletSubspace Ω) (μ σ_c : ℝ)
    (g : W1p volume Ω 2) (I : Set (AntiPlanePlasticity Ω)) (p : AntiPlanePlasticity Ω)
    (k : ℕ) :
    antiPlaneBcal D μ σ_c g I p k ⊆ antiPlaneAcal D μ σ_c g I p k := by
  cases k with
  | zero => exact Subset.rfl
  | succ k => exact subset_union_left

end EnergyChangeAndSets

/-! ### 5. Weyl Harmonicity, Quadratic Correction (`eq:quadraticcorr`), and `eq:changestz` -/

section WeylAndMeanValue

variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}

/-- Integral of `⟪ν, ∇φ⟫` over `ball y δ` vanishes for every test function `φ ∈ 𝓓(ball y δ, ℝ)`. -/
theorem setIntegral_inner_gradient_testFunction_eq_zero (y ν : EuclideanSpace ℝ (Fin 2))
    (δ : ℝ) (φ : 𝓓(⟨ball y δ, isOpen_ball⟩, ℝ)) :
    ∫ x in ball y δ, ⟪ν, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball y δ, isOpen_ball⟩
  have hid := (hasWeakLineDerivOn_const (μ := volume) (Ω := B) (v := ν)
    (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hzero_rhs : -∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • (0 : ℝ) = 0 := by simp
  rw [hzero_rhs] at hid
  have hline : (fun x ↦ ⟪ν, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) =
      fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ν • (1 : ℝ) := by
    funext x
    rw [smul_eq_mul, mul_one, real_inner_comm,
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [hline, ← integral_indicator measurableSet_ball]
  have hind : (ball y δ).indicator
      (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ν • (1 : ℝ)) =
      fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ν • (1 : ℝ) := by
    funext x
    by_cases hx : x ∈ ball y δ
    · simp [hx]
    · rw [indicator_of_notMem hx]
      have hnt : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        fderiv_of_notMem_tsupport ℝ hnt, zero_apply, smul_eq_mul, zero_mul]
  rw [hind, hid]

private lemma monoCLM_coe_eq_of_ball_subset {y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (φ : 𝓓(⟨ball y δ, isOpen_ball⟩, ℝ)) :
    ((TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin 2) → ℝ) = φ := by
  rw [TestFunction.monoCLM_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨le_top, hball⟩ h

private lemma exists_harmonicOnNhd_ae_eq_gradient_on_ball {y : EuclideanSpace ℝ (Fin 2)}
    {δ : ℝ} (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {u : W1p volume Ω 2}
    (hweak : ∀ φ : 𝓓(⟨ball y δ, isOpen_ball⟩, ℝ),
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2
        (TestFunction.monoCLM ℝ φ))⟫_ℝ = 0) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      HarmonicOnNhd H (ball y δ) ∧
        (W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          =ᵐ[volume.restrict (ball y δ)] H := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball y δ, isOpen_ball⟩
  let uB : W1p volume B 2 := W1p.restrictL hball u
  have hEF : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (fun _ ↦ 1) 0 0 uB (W1p.ofTestFunctionₗ volume B 2 φ) = 0 := by
    intro φ
    rw [energyFormH1_one_zero_zero_eq_inner]
    let Φ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
    have hΦ_coe : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ := monoCLM_coe_eq_of_ball_subset hball φ
    have h1 : ⟪W1p.gradient uB, W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ)⟫_ℝ =
        ∫ x in B, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hball u,
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ] with x hx1 hx2
      rw [W1p.gradient_ofTestFunctionₗ, hx2, hx1, real_inner_comm]
    have h2 : ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 Φ)⟫_ℝ =
        ∫ x in Ω, ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 Φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, hΦ_coe, real_inner_comm]
    have h3 := φ.setIntegral_inner_gradient_eq_integral_inner_gradient (W1p.gradient u)
      φ.tsupport_subset (μ := volume)
    have h4 := φ.setIntegral_inner_gradient_eq_integral_inner_gradient (W1p.gradient u)
      (φ.tsupport_subset.trans hball) (μ := volume)
    rw [h1, h3, ← h4, ← h2]
    exact hweak φ
  obtain ⟨h, hh, huB_ae⟩ := exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero hEF
  obtain ⟨H, hH, hgradB⟩ := TauCeti.PDE.W1p.exists_harmonicOnNhd_ae_eq_gradient
    (hh.weaklyHarmonicOn.congr_ae huB_ae.symm)
  exact ⟨H, hH, (W1p.gradient_restrictL_ae hball u).symm.trans hgradB⟩

/-- Weak harmonicity of `displacementUpdate D y ν δ` on `ball y δ` when `ball y δ ⊆ Ω`. -/
theorem displacementUpdate_weak_ball (D : DirichletSubspace Ω)
    {y ν : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (φ : 𝓓(⟨ball y δ, isOpen_ball⟩, ℝ)) :
    ⟪W1p.gradient (displacementUpdate D y ν δ),
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ φ))⟫_ℝ = 0 := by
  let Φ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  let v : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 Φ
  have hweak := displacementUpdate_weak D y ν δ v
    (D.w1p0_le (W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ))
  rw [inner_sub_left, sub_eq_zero] at hweak
  rw [hweak, real_inner_comm, inner_ballPlasticIncrement_eq hball (W1p.gradient v), one_mul]
  have hΦ_coe : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ := monoCLM_coe_eq_of_ball_subset hball φ
  have hae : (fun x ↦ ⟪W1p.gradient v x, ν⟫_ℝ) =ᵐ[volume.restrict (ball y δ)]
      fun x ↦ ⟪ν, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    have hres := ae_restrict_of_ae_restrict_of_subset hball
      (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 Φ)
    filter_upwards [hres] with x hx
    dsimp only [v]
    rw [W1p.gradient_ofTestFunctionₗ, hx, hΦ_coe, real_inner_comm]
  rw [integral_congr_ae hae]
  exact setIntegral_inner_gradient_testFunction_eq_zero y ν δ φ

/-- Existence of a `HarmonicOnNhd` representative for `W1p.gradient (displacementUpdate D y ν δ)`
on `ball y δ` when `y ∈ omegaDelta Ω δ`. -/
theorem exists_harmonicOnNhd_ae_eq_gradient_displacementUpdate (D : DirichletSubspace Ω)
    (y ν : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hy : y ∈ omegaDelta Ω δ) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      HarmonicOnNhd H (ball y δ) ∧
        (W1p.gradient (displacementUpdate D y ν δ) :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          =ᵐ[volume.restrict (ball y δ)] H :=
  exists_harmonicOnNhd_ae_eq_gradient_on_ball (ball_subset_of_mem_omegaDelta hy)
    (displacementUpdate_weak_ball D (ball_subset_of_mem_omegaDelta hy))

/-- Smooth harmonic representative of `∇w_{ν,y}` on `ball y δ` for `y ∈ omegaDelta Ω δ`. -/
def harmonicUpdateGrad (D : DirichletSubspace Ω) (y ν : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (hy : y ∈ omegaDelta Ω δ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  (exists_harmonicOnNhd_ae_eq_gradient_displacementUpdate D y ν δ hy).choose

/-- `harmonicUpdateGrad D y ν δ hy` is harmonic on `ball y δ`. -/
theorem harmonicUpdateGrad_harmonicOnNhd (D : DirichletSubspace Ω)
    (y ν : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hy : y ∈ omegaDelta Ω δ) :
    HarmonicOnNhd (harmonicUpdateGrad D y ν δ hy) (ball y δ) :=
  (exists_harmonicOnNhd_ae_eq_gradient_displacementUpdate D y ν δ hy).choose_spec.1

/-- `W1p.gradient (displacementUpdate D y ν δ)` agrees a.e. on `ball y δ` with
`harmonicUpdateGrad D y ν δ hy`. -/
theorem harmonicUpdateGrad_ae_eq (D : DirichletSubspace Ω)
    (y ν : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hy : y ∈ omegaDelta Ω δ) :
    (W1p.gradient (displacementUpdate D y ν δ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (ball y δ)] harmonicUpdateGrad D y ν δ hy :=
  (exists_harmonicOnNhd_ae_eq_gradient_displacementUpdate D y ν δ hy).choose_spec.2

private lemma setIntegral_ball_eq_of_harmonicOnNhd_ball
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (hu : HarmonicOnNhd u (ball y δ)) (hi : IntegrableOn u (ball y δ) volume) :
    ∫ x in ball y δ, u x =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal • u y := by
  let r : ℕ → ℝ := fun n ↦ δ * (1 - 1 / ((n : ℝ) + 2))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact mul_pos hδ (sub_pos.mpr ((div_lt_one (by positivity)).mpr h2))
  have hr_lt : ∀ n : ℕ, r n < δ := fun n ↦ by
    have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hr_mono : Monotone r := fun m n hmn ↦ by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hmn') 1
  have hUnion : (⋃ n : ℕ, ball y (r n)) = ball y δ := by
    refine Subset.antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr_lt n).le) fun x hx ↦ ?_
    rw [mem_ball] at hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx) hδ)
    refine mem_iUnion.mpr ⟨N, mem_ball.mpr ?_⟩
    have hle : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hlt : 1 / ((N : ℝ) + 2) < (δ - dist x y) / δ := lt_of_le_of_lt hle hN
    have hmul := (lt_div_iff₀ hδ).mp hlt
    nlinarith
  have hmean : ∀ n : ℕ, ∫ x in ball y (r n), u x = volume.real (ball y (r n)) • u y := fun n ↦
    (hu.mono (closedBall_subset_ball (hr_lt n))).setIntegral_ball_eq
  have hlhs : Tendsto (fun n : ℕ ↦ ∫ x in ball y (r n), u x) atTop
      (𝓝 (∫ x in ball y δ, u x)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(ball y δ).indicator u x‖)
      (fun n ↦ ((hi.mono_set (ball_subset_ball (hr_lt n).le)).integrable_indicator
        measurableSet_ball).aestronglyMeasurable)
      (hi.integrable_indicator measurableSet_ball).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hxn : x ∈ ball y (r n)
      · simp [hxn, ball_subset_ball (hr_lt n).le hxn]
      · simp [hxn, norm_nonneg]
    · by_cases hxδ : x ∈ ball y δ
      · obtain ⟨N, hN⟩ := mem_iUnion.mp (hUnion.symm ▸ hxδ)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        simp [ball_subset_ball (hr_mono hn) hN, hxδ]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        have hxn : x ∉ ball y (r n) := fun h ↦ hxδ (ball_subset_ball (hr_lt n).le h)
        simp [hxn, hxδ]
  have hmeas_tend : Tendsto (fun n : ℕ ↦ volume (ball y (r n))) atTop (𝓝 (volume (ball y δ))) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦ ball_subset_ball (hr_mono hmn)
  have hrhs : Tendsto (fun n : ℕ ↦ volume.real (ball y (r n)) • u y) atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal • u y)) := by
    rw [← Measure.addHaar_ball_center volume y δ]
    exact ((ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp hmeas_tend).smul_const (u y)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hmean n).symm)

/-- Quadratic self-energy formula for a localized ball increment:
`𝒥₀(1_{B_δ(y)} ν) = (μ / 2) |B_δ(0)| (1 - ⟪ν, ∇w_{ν,y}(y)⟫)` for `δ > 0`, `ν ∈ S¹`, and
`y ∈ Ω_δ`. -/
theorem antiPlaneJ0_ballPlasticIncrement_eq (D : DirichletSubspace Ω) (μ : ℝ)
    {y ν : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (hν : ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hy : y ∈ omegaDelta Ω δ) :
    antiPlaneJ0 D μ (ballPlasticIncrement y ν 1 δ) =
      (μ / 2) * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal *
        (1 - ⟪ν, harmonicUpdateGrad D y ν δ hy y⟫_ℝ) := by
  have hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := ball_subset_of_mem_omegaDelta hy
  let w := displacementUpdate D y ν δ
  let q₁ := (ballPlasticIncrement y ν 1 δ : AntiPlanePlasticity Ω)
  let H := harmonicUpdateGrad D y ν δ hy
  have hν_inner : ⟪ν, ν⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hν, one_pow]
  have hnorm_sq : ‖W1p.gradient w - q₁‖ ^ 2 = -⟪q₁, W1p.gradient w - q₁⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right,
      displacementUpdate_weak D y ν δ w (displacementUpdate_mem D y ν δ),
      zero_sub, real_inner_comm]
  have hpair : ⟪q₁, W1p.gradient w - q₁⟫_ℝ = ∫ x in ball y δ, ⟪ν, H x - ν⟫_ℝ := by
    rw [real_inner_comm, inner_ballPlasticIncrement_eq hball, one_mul]
    refine integral_congr_ae ?_
    have hq_ae := ae_restrict_of_ae_restrict_of_subset hball
      (ballPlasticIncrement_coeFn (Ω := Ω) y ν 1 δ)
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset hball (Lp.coeFn_sub (W1p.gradient w) q₁)
    filter_upwards [hsub_ae, harmonicUpdateGrad_ae_eq D y ν δ hy, hq_ae,
      ae_restrict_mem measurableSet_ball] with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3, indicator_of_mem hx, one_smul, real_inner_comm]
  have hH_int : IntegrableOn H (ball y δ) volume := by
    have hne : (volume.restrict (Ω : Set _)) (ball y δ) ≠ ⊤ := restrict_measure_ball_ne_top Ω y δ
    have hgrad_int : IntegrableOn (W1p.gradient w) (ball y δ) volume := by
      have hi := integrableOn_Lp_of_measure_ne_top (W1p.gradient w) one_le_two hne
      rwa [IntegrableOn, Measure.restrict_restrict_of_subset hball] at hi
    exact hgrad_int.congr_fun_ae (harmonicUpdateGrad_ae_eq D y ν δ hy)
  have hmean := setIntegral_ball_eq_of_harmonicOnNhd_ball hδ
    (harmonicUpdateGrad_harmonicOnNhd D y ν δ hy) hH_int
  have hint_sub : ∫ x in ball y δ, ⟪ν, H x - ν⟫_ℝ =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal * (⟪ν, H y⟫_ℝ - 1) := by
    have h1 : IntegrableOn (fun x ↦ ⟪ν, H x⟫_ℝ) (ball y δ) volume :=
      (innerSL ℝ ν).integrableOn_comp hH_int
    have h2 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (ball y δ) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have heq : (fun x ↦ ⟪ν, H x - ν⟫_ℝ) = fun x ↦ ⟪ν, H x⟫_ℝ - 1 := by
      funext x; rw [inner_sub_right, hν_inner]
    have hcomm : ∫ x in ball y δ, ⟪ν, H x⟫_ℝ = ⟪ν, ∫ x in ball y δ, H x⟫_ℝ :=
      (innerSL ℝ ν).integral_comp_comm hH_int
    rw [heq, integral_sub h1 h2, hcomm, hmean, inner_smul_right, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def, Measure.addHaar_ball_center volume y δ]
    ring
  rw [antiPlaneJ0_def, ← displacementUpdate_def, hnorm_sq, hpair, hint_sub]
  ring

private lemma antiPlaneDisplacement_weak_ball (D : DirichletSubspace Ω)
    (g : W1p volume Ω 2) {p : AntiPlanePlasticity Ω}
    {y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p =ᵐ[volume.restrict (ball y δ)] 0)
    (φ : 𝓓(⟨ball y δ, isOpen_ball⟩, ℝ)) :
    ⟪W1p.gradient (antiPlaneDisplacement D g p),
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ φ))⟫_ℝ = 0 := by
  let Φ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  let v : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 Φ
  have hweak := antiPlaneDisplacement_weak D g p v
    (D.w1p0_le (W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ))
  rw [inner_sub_left, sub_eq_zero] at hweak
  have hΦ_coe : (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = φ := monoCLM_coe_eq_of_ball_subset hball φ
  have hp_int : ⟪p, W1p.gradient v⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪p x, W1p.gradient v x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ ⟪p x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 Φ] with x hx
      dsimp only [v]; rw [W1p.gradient_ofTestFunctionₗ, hx, hΦ_coe]
    rw [integral_congr_ae hae,
      φ.setIntegral_inner_gradient_eq_integral_inner_gradient (p : _ → _)
        (φ.tsupport_subset.trans hball),
      ← φ.setIntegral_inner_gradient_eq_integral_inner_gradient (p : _ → _) φ.tsupport_subset]
    have h0 : (fun x ↦ ⟪p x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (ball y δ)] fun _ ↦ 0 := by
      filter_upwards [hp] with x hx1
      rw [hx1, Pi.zero_apply, inner_zero_left]
    change ∫ x in ball y δ, ⟪p x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0
    rw [integral_congr_ae h0, integral_zero]
  exact hweak.trans hp_int

/-- Existence of a `HarmonicOnNhd` representative for `antiPlaneStress D μ g p` on `ball y δ`
when `y ∈ omegaDelta Ω δ` and `p = 0` a.e. on `ball y δ`. -/
theorem exists_harmonicOnNhd_ae_eq_antiPlaneStress (D : DirichletSubspace Ω) (μ : ℝ)
    (g : W1p volume Ω 2) (p : AntiPlanePlasticity Ω)
    (y : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) (hy : y ∈ omegaDelta Ω δ)
    (hp : p =ᵐ[volume.restrict (ball y δ)] 0) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      HarmonicOnNhd H (ball y δ) ∧
        (antiPlaneStress D μ g p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          =ᵐ[volume.restrict (ball y δ)] H := by
  have hball := ball_subset_of_mem_omegaDelta hy
  obtain ⟨Hu, hHu, hgrad_ae⟩ := exists_harmonicOnNhd_ae_eq_gradient_on_ball hball
    (antiPlaneDisplacement_weak_ball D g hball hp)
  refine ⟨fun x ↦ μ • Hu x, hHu.const_smul, ?_⟩
  have hsub := ae_restrict_of_ae_restrict_of_subset hball
    (Lp.coeFn_sub (W1p.gradient (antiPlaneDisplacement D g p)) p)
  have hsmul := ae_restrict_of_ae_restrict_of_subset hball
    (Lp.coeFn_smul μ (W1p.gradient (antiPlaneDisplacement D g p) - p))
  filter_upwards [hsmul, hsub, hgrad_ae, hp] with x h1 h2 h3 h4
  rw [antiPlaneStress_def, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, Pi.zero_apply, sub_zero]

/-- Harmonic representative of `σ(p)` on `ball y δ` when `y ∈ omegaDelta Ω δ` and
`p = 0` a.e. on `ball y δ`. -/
def harmonicStressAt (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) (y : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (hy : y ∈ omegaDelta Ω δ) (hp : p =ᵐ[volume.restrict (ball y δ)] 0) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  (exists_harmonicOnNhd_ae_eq_antiPlaneStress D μ g p y δ hy hp).choose

/-- `harmonicStressAt D μ g p y δ hy hp` is harmonic on `ball y δ`. -/
theorem harmonicStressAt_harmonicOnNhd (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) (y : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (hy : y ∈ omegaDelta Ω δ) (hp : p =ᵐ[volume.restrict (ball y δ)] 0) :
    HarmonicOnNhd (harmonicStressAt D μ g p y δ hy hp) (ball y δ) :=
  (exists_harmonicOnNhd_ae_eq_antiPlaneStress D μ g p y δ hy hp).choose_spec.1

/-- `antiPlaneStress D μ g p` agrees a.e. on `ball y δ` with
`harmonicStressAt D μ g p y δ hy hp`. -/
theorem harmonicStressAt_ae_eq (D : DirichletSubspace Ω) (μ : ℝ) (g : W1p volume Ω 2)
    (p : AntiPlanePlasticity Ω) (y : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (hy : y ∈ omegaDelta Ω δ) (hp : p =ᵐ[volume.restrict (ball y δ)] 0) :
    (antiPlaneStress D μ g p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (ball y δ)] harmonicStressAt D μ g p y δ hy hp :=
  (exists_harmonicOnNhd_ae_eq_antiPlaneStress D μ g p y δ hy hp).choose_spec.2

/-- Mean-value energy-change formula: when `0 ≤ γ₀`, `0 < δ`, `y ∈ Ω_δ`, `ν ∈ S¹`, `p = 0` a.e.
on `B_δ(y)`, and `q_{ν,y} ∈ I`,
`ℱ_p(q_{ν,y}) = -γ₀ |B_δ(0)| (σ(p)(y) · ν - σ_c) + γ₀² 𝒥₀(1_{B_δ(y)} ν)`. -/
theorem antiPlaneEnergyChange_ballPlasticIncrement_eq (D : DirichletSubspace Ω)
    (μ σ_c : ℝ) (g : W1p volume Ω 2) (I : Set (AntiPlanePlasticity Ω))
    (p : AntiPlanePlasticity Ω) (y ν : EuclideanSpace ℝ (Fin 2)) (γ₀ δ : ℝ)
    (hγ₀ : 0 ≤ γ₀) (hδ : 0 < δ) (hy : y ∈ omegaDelta Ω δ)
    (hν : ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hp : p =ᵐ[volume.restrict (ball y δ)] 0)
    (hqI : ballPlasticIncrement (Ω := Ω) y ν γ₀ δ ∈ I) :
    antiPlaneEnergyChange D μ σ_c g I p (ballPlasticIncrement y ν γ₀ δ) =
      (-γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal *
        (⟪harmonicStressAt D μ g p y δ hy hp y, ν⟫_ℝ - σ_c) +
        γ₀ ^ 2 * antiPlaneJ0 D μ (ballPlasticIncrement y ν 1 δ) : ℝ) := by
  have hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := ball_subset_of_mem_omegaDelta hy
  let Hσ := harmonicStressAt D μ g p y δ hy hp
  have hHσ_int : IntegrableOn Hσ (ball y δ) volume := by
    have hne : (volume.restrict (Ω : Set _)) (ball y δ) ≠ ⊤ := restrict_measure_ball_ne_top Ω y δ
    have hσ_int : IntegrableOn (antiPlaneStress D μ g p) (ball y δ) volume := by
      have hi := integrableOn_Lp_of_measure_ne_top (antiPlaneStress D μ g p) one_le_two hne
      rwa [IntegrableOn, Measure.restrict_restrict_of_subset hball] at hi
    exact hσ_int.congr_fun_ae (harmonicStressAt_ae_eq D μ g p y δ hy hp)
  have hmean := setIntegral_ball_eq_of_harmonicOnNhd_ball hδ
    (harmonicStressAt_harmonicOnNhd D μ g p y δ hy hp) hHσ_int
  have hpair : ⟪antiPlaneStress D μ g p, ballPlasticIncrement y ν γ₀ δ⟫_ℝ =
      γ₀ * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal * ⟪Hσ y, ν⟫_ℝ := by
    rw [inner_ballPlasticIncrement_eq hball]
    have hae : (fun x ↦ ⟪(antiPlaneStress D μ g p) x, ν⟫_ℝ) =ᵐ[volume.restrict (ball y δ)]
        fun x ↦ ⟪Hσ x, ν⟫_ℝ :=
      (harmonicStressAt_ae_eq D μ g p y δ hy hp).mono fun x hx ↦ by dsimp only [Hσ]; rw [hx]
    have hcomm : ∫ x in ball y δ, ⟪Hσ x, ν⟫_ℝ = ⟪∫ x in ball y δ, Hσ x, ν⟫_ℝ := by
      have hlin := (innerSL ℝ ν).integral_comp_comm hHσ_int
      simpa only [innerSL_apply_apply, real_inner_comm ν] using hlin
    rw [integral_congr_ae hae, hcomm, hmean, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [antiPlaneEnergyChange_eq_inner_add_J0 μ σ_c g hqI, hpair,
    antiPlaneDissipation_ballPlasticIncrement σ_c hγ₀ hν hball,
    ballPlasticIncrement_smul, antiPlaneJ0_smul]
  congr 1; ring

end WeylAndMeanValue

/-! ### 6. Concrete Non-Degenerate Witness on `Ω = ball 0 4` -/

section Witness

private lemma mem_omegaDelta_ball4_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      omegaDelta ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 4, isOpen_ball⟩ 1 := by
  refine ⟨mem_ball_self (by norm_num), ?_⟩
  change 1 ≤ Metric.infDist 0 (frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 4))
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)]
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin 2)) 4).Nonempty :=
    ⟨EuclideanSpace.single 0 4, by simp [PiLp.norm_single]⟩
  rw [Metric.le_infDist hne]
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  rw [dist_zero_left, hz]
  norm_num

/-- Non-degenerate witness on `Ω = B_4(0) ⊂ ℝ²` (`y = 0`, `δ = 1`): constructs both
`DirichletSubspace.pureDirichlet` and `DirichletSubspace.mixedLipschitz` on `B_4(0)`, verifies
`0 ∈ Ω_1`, `q₁ := 1_{B_1(0)} e₂ ∈ ℐ_{1,1} \ {0}`, the quadratic self-energy identity for
`mixedLipschitz`, and for `pureDirichlet` with uniform shear `g(x) = x₂` (`μ = 2`, `σ_c = 1/4`)
proves `ℱ_0(q₁) < 0` and `0 ∉ argmin ℱ_0`. -/
theorem antiPlane_witness_ball4 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 4, isOpen_ball⟩
    let ν : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let δ : ℝ := 1
    let D_dir : DirichletSubspace Ω := DirichletSubspace.pureDirichlet isBounded_ball
    let hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one
        (by norm_num) 0).isBoundedLipschitzDomain
    let hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      ⟨⟨0, mem_ball_self (by norm_num)⟩, (convex_ball 0 4).isPreconnected⟩
    let D_mix : DirichletSubspace Ω :=
      DirichletSubspace.mixedLipschitz hLip hconn
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip
          ⟨0, mem_ball_self (by norm_num)⟩)
    let I : Set (AntiPlanePlasticity Ω) := antiPlaneIncrements Ω Set.univ 1 δ
    let q₁ : AntiPlanePlasticity Ω := ballPlasticIncrement y ν 1 δ
    y ∈ omegaDelta Ω δ ∧ q₁ ∈ I ∧ q₁ ≠ 0 ∧
      (∃ hy : y ∈ omegaDelta Ω δ,
        antiPlaneJ0 D_mix 2 q₁ =
          (2 / 2) * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal *
            (1 - ⟪ν, harmonicUpdateGrad D_mix y ν δ hy y⟫_ℝ)) ∧
      (∃ g : W1p volume Ω 2,
        antiPlaneEnergyChange D_dir 2 (1 / 4) g I 0 q₁ < 0 ∧
          (0 : AntiPlanePlasticity Ω) ∉
            antiPlaneArgmin (antiPlaneEnergyChange D_dir 2 (1 / 4) g I 0)) := by
  intro Ω ν y δ D_dir hLip hconn D_mix I q₁
  have hy : y ∈ omegaDelta Ω δ := mem_omegaDelta_ball4_zero
  have hν : ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [ν, PiLp.norm_single]
  have hball : ball y δ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := ball_subset_of_mem_omegaDelta hy
  have hqI : q₁ ∈ I :=
    ballPlasticIncrement_mem_antiPlaneIncrements hν ⟨⟨y, mem_univ y, by simp [y]⟩, hy⟩
  have hν_ne : ν ≠ 0 := fun h0 ↦ by
    have hnorm0 := congrArg norm h0
    simp [mem_sphere_zero_iff_norm.mp hν] at hnorm0
  have hq_ne : q₁ ≠ 0 := ballPlasticIncrement_ne_zero one_pos hball one_ne_zero hν_ne
  have hmix := antiPlaneJ0_ballPlasticIncrement_eq D_mix 2 one_pos hν hy
  obtain ⟨g, _, hg_grad⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 2) isBounded_ball (innerSL ℝ ν)
  have hg_grad' : (W1p.gradient g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ ν := by
    filter_upwards [hg_grad] with x hx
    rw [hx]
    exact ext_inner_right ℝ fun w ↦ by simp
  have hu0 : antiPlaneDisplacement D_dir g 0 = g := by
    symm; rw [eq_antiPlaneDisplacement_iff]
    refine ⟨by rw [sub_self]; exact D_dir.sub.zero_mem, fun v hv ↦ ?_⟩
    rw [sub_zero, L2.inner_def]
    have hae : (fun x ↦ ⟪W1p.gradient g x, W1p.gradient v x⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ⟪W1p.gradient v x, ν⟫_ℝ :=
      hg_grad'.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_comm]
    rw [integral_congr_ae hae]
    exact W1p0.setIntegral_inner_gradient_eq_zero isBounded_ball ⟨v, hv⟩ ν
  have hp0 : (0 : AntiPlanePlasticity Ω) =ᵐ[volume.restrict (ball y δ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hball (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 _)
  let Hσ := harmonicStressAt D_dir 2 g 0 y δ hy hp0
  have hHσ_ae : Hσ =ᵐ[volume.restrict (ball y δ)] fun _ ↦ (2 : ℝ) • ν := by
    have hσ_ae : (antiPlaneStress D_dir 2 g 0 :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (ball y δ)] fun _ ↦ (2 : ℝ) • ν := by
      have hsmul := ae_restrict_of_ae_restrict_of_subset hball
        (Lp.coeFn_smul (2 : ℝ) (W1p.gradient g - 0))
      have hg_res := ae_restrict_of_ae_restrict_of_subset hball hg_grad'
      filter_upwards [hsmul, hg_res] with x hx1 hx2
      rw [antiPlaneStress_def, hu0, hx1, Pi.smul_apply, sub_zero, hx2]
    exact (harmonicStressAt_ae_eq D_dir 2 g 0 y δ hy hp0).symm.trans hσ_ae
  have hHσ_int : IntegrableOn Hσ (ball y δ) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).congr_fun_ae hHσ_ae.symm
  have hmean := setIntegral_ball_eq_of_harmonicOnNhd_ball one_pos
    (harmonicStressAt_harmonicOnNhd D_dir 2 g 0 y δ hy hp0) hHσ_int
  have hconst_int : ∫ x in ball y δ, Hσ x =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal • ((2 : ℝ) • ν) := by
    rw [integral_congr_ae hHσ_ae, setIntegral_const, Measure.real_def,
      Measure.addHaar_ball_center volume y δ]
  have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hHσ_y : Hσ y = (2 : ℝ) • ν :=
    smul_right_injective _ hvol_pos.ne' (hmean.symm.trans hconst_int)
  have hinner_σ : ⟪Hσ y, ν⟫_ℝ = 2 := by
    rw [hHσ_y, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp hν, one_pow, mul_one]
  have hJ0_bound : antiPlaneJ0 D_dir 2 q₁ ≤
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal := by
    have hle := antiPlaneJ0_le_of_mem (D := D_dir) (μ := 2) (by norm_num) q₁ D_dir.sub.zero_mem
    have hgrad0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := by
      rw [← W1p.gradientL_apply, map_zero]
    have hnorm_q1 : ‖q₁‖ ^ 2 = (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal := by
      have hq_norm : ‖q₁‖ = ‖(1 : ℝ) • ν‖ *
          (volume.restrict (Ω : Set _)).real (ball y δ) ^ (1 / (2 : ℝ)) := by
        dsimp only [q₁]
        rw [ballPlasticIncrement_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.toReal_ofNat]
      have hmeas : (volume.restrict (Ω : Set _)).real (ball y δ) =
          (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal := by
        rw [measureReal_def, Measure.restrict_apply measurableSet_ball,
          inter_eq_left.mpr hball, Measure.addHaar_ball_center volume y δ]
      rw [hq_norm, one_smul, mem_sphere_zero_iff_norm.mp hν, one_mul, hmeas,
        ← Real.rpow_natCast, ← Real.rpow_mul hvol_pos.le]
      norm_num
    rw [hgrad0, zero_sub, norm_neg, hnorm_q1] at hle
    simpa using hle
  have hF_eq := antiPlaneEnergyChange_ballPlasticIncrement_eq D_dir 2 (1 / 4) g I 0 y ν 1 δ
    zero_le_one one_pos hy hν hp0 hqI
  have hreal_lt : -1 * (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)).toReal *
      (⟪Hσ y, ν⟫_ℝ - (1 / 4 : ℝ)) + 1 ^ 2 * antiPlaneJ0 D_dir 2 q₁ < 0 := by
    rw [hinner_σ]; linarith
  have hF_lt : antiPlaneEnergyChange D_dir 2 (1 / 4) g I 0 q₁ < 0 := by
    rw [hF_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact hreal_lt
  have h0_not_min : (0 : AntiPlanePlasticity Ω) ∉
      antiPlaneArgmin (antiPlaneEnergyChange D_dir 2 (1 / 4) g I 0) := by
    intro h0_min
    have hle := h0_min.2 q₁
    rw [antiPlaneEnergyChange_zero 2 (1 / 4) g (zero_mem_antiPlaneIncrements Ω Set.univ 1 δ) 0]
      at hle
    exact (not_le_of_gt hF_lt) hle
  exact ⟨hy, hqI, hq_ne, ⟨hy, hmix⟩, ⟨g, hF_lt, h0_not_min⟩⟩

end Witness

end Papers.arxiv_2609_37584.AntiPlaneShear
