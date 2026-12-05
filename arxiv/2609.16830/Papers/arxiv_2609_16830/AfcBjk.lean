module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarthak Sourav Dash, Abhinav Jha,
   "Bilinearity Preserving Algebraic Flux Correction", arXiv:2609.16830,
   https://arxiv.org/abs/2609.16830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AlgebraicStabilization
public import PaperLib.NumericalAnalysis.FiniteElement.DiscreteMaxPrinciple
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2609_16830.Defs
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous CDR Formulation, Galerkin System, and BJK Algebraic Flux Correction

Formalization of Sections 1.1 and 2 (`L627-878`) of *Bilinearity Preserving Algebraic Flux
Correction* (`arXiv:2609.16830`):

1. **Continuous convection-diffusion-reaction (CDR) weak problem (§1.1)**:
   `cdrEnergyForm`, coercivity on `W^{1,2}_0(Ω)` for bounded `Ω ⊆ B(z, R)` with `ε > 0`, `σ ≥ 0`,
   and bounded divergence-free (weakly skew-symmetric) drift `b` without any smallness bound on
   `‖b‖`, yielding existence and uniqueness `existsUnique_cdr_weakSolution` via Lax--Milgram.
2. **Discrete Galerkin linear system (§2.1)**:
   Unique solvability for general coercive Galerkin systems and Dirichlet-partitioned systems via
   `Matrix.isUnit_galerkinStiffness` and `FiniteElement.existsUnique_galerkin_solution_of_isUnit`.
3. **BJK artificial diffusion and flux limiters (§2.2)**:
   `bjkModMatrix`, `bjkDiffusion`, `bjkFlux`, `bjkPPlus`/`bjkPMinus`, `bjkQPlus`/`bjkQMinus`,
   `bjkRPlus`/`bjkRMinus`, `bjkTildeAlpha`, `bjkAlpha`, `bjkStabCoeff`, algebraic diffusion
   properties, and the bridge `bjkStabCoeff_eq_algebraicStabCoeff` to
   `FiniteElement.algebraicStabCoeff`.
4. **Matrix-based DMP, linearity preservation, BJK17 geometric bound, and BLP (§2.3)**:
   `SatisfiesStrictDMP`, `SatisfiesNonstrictDMP`, `bjk_satisfiesNonstrictDMP`,
   `bjk_satisfiesStrictDMP`, `bjk_linearity_preserving`, `bjk17_geom_lp_bound`,
   `bjk_bilinearity_preserving`, and `l852_local_only_counterexample`.

## Source correspondence

* `Bilinearity_Preserving.tex` (`arXiv:2609.16830`,
  2026-09-15), Sections 1.1 and 2 (L627–878):
  * Eq. `(MainEq)` / `(WeakEq)` (L631–650): `cdrEnergyForm`, `isCoercive_cdrEnergyFormH1L0`,
    `existsUnique_cdr_weakSolution`.
  * Eq. `(eq:Lin_Sys)` (L668–695): `existsUnique_galerkin_linearSystem`,
    `existsUnique_dirichlet_galerkin_system`.
  * Eq. `(eq:AFC_Sys)`–`(eq:AFCMat)` (L696–816): `bjkModMatrix`, `bjkDiffusion`, `bjkQ`,
    `bjkFlux`, `bjkPPlus`, `bjkPMinus`, `bjkQPlus`, `bjkQMinus`, `bjkRPlus`, `bjkRMinus`,
    `bjkTildeAlpha`, `bjkAlpha`, `bjkStabCoeff`, `bjkStabCoeff_eq_algebraicStabCoeff`,
    `IsAfcSolution`.
  * `def:strict`, `def:nonstrict`, `Thm:DMP_BJK` (L721–751, L829–835): `SatisfiesStrictDMP`,
    `SatisfiesNonstrictDMP`, `bjk_satisfiesNonstrictDMP`, `bjk_satisfiesStrictDMP`.
  * `Thm:LP`, BJK17 Thm. 6.1, `Cor:BLP`, L852 prose (L840–876): `bjk_linearity_preserving`,
    `bjk17_geom_lp_bound`, `bjk_bilinearity_preserving`, `l852_local_only_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16830

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix

/-! ### 1. Continuous CDR Weak Formulation and Coercivity Without Smallness on `‖b‖` -/

section ContinuousCDR

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-- The weak bilinear energy form of the constant-diffusion, constant-reaction CDR problem
`-ε Δ u + b · ∇ u + σ u = f` on `H¹(Ω)`:
`a(u, v) = ∫_Ω (ε ∇ u · ∇ v + (b · ∇ u) v + σ u v)`. -/
def cdrEnergyForm (ε : ℝ) (b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ : ℝ) (u v : TauCeti.W1p volume Ω 2) : ℝ :=
  TauCeti.PDE.energyFormH1
    (fun _ ↦ ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) b (fun _ ↦ σ) u v

/-- Definitional unfolding of `cdrEnergyForm`. -/
theorem cdrEnergyForm_def (ε : ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    cdrEnergyForm ε b σ u v =
      TauCeti.PDE.energyFormH1
        (fun _ ↦ ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) b (fun _ ↦ σ) u v := by
  rfl

/-- Essential boundedness (`MemLp ⊤`) of the pointwise CDR energy integrand from `0 ≤ ε`,
measurability, and boundedness of `b` on `Ω`. -/
theorem memLp_cdrEnergyIntegrand {ε σ β : ℝ} (hε : 0 ≤ ε)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ω : Set _)))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ β) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      (ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (b x) σ)
      ⊤ (volume.restrict (Ω : Set _)) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds hε
    aestronglyMeasurable_const hb_meas aestronglyMeasurable_const
    (fun x _ η ξ ↦ ?_) hb_bound (fun _ _ ↦ le_rfl)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg hε]
  have hcs : |η ⬝ᵥ ξ| ≤ ‖η‖ * ‖ξ‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      abs_real_inner_le_norm η ξ
  calc ε * |η ⬝ᵥ ξ| ≤ ε * (‖η‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left hcs hε
    _ = ε * ‖η‖ * ‖ξ‖ := by ring

/-- Pointwise diagonal expansion of the CDR energy integrand. -/
private theorem cdrEnergyIntegrand_self (ε : ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1))) (σ : ℝ)
    (w : TauCeti.W1p volume Ω 2) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    TauCeti.PDE.energyIntegrand (ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) b σ
        (TauCeti.PDE.jetField w x) (TauCeti.PDE.jetField w x) =
      ε * ‖TauCeti.W1p.gradient w x‖ ^ 2 +
        ⟪b, TauCeti.W1p.gradient w x⟫_ℝ * TauCeti.W1p.value w x +
        σ * TauCeti.W1p.value w x ^ 2 := by
  rw [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_smul_apply, TauCeti.PDE.matrixBilinearForm_apply,
    Matrix.one_mulVec, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]
  have hnorm : TauCeti.W1p.gradient w x ⬝ᵥ TauCeti.W1p.gradient w x =
      ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct, sq]
  rw [hnorm]
  ring

private theorem cdrEnergyForm_self_eq {ε σ β : ℝ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ω : Set _)))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ β)
    (w : TauCeti.W1p volume Ω 2) :
    cdrEnergyForm ε b σ w w =
      ε * ‖TauCeti.W1p.gradient w‖ ^ 2 +
        (∫ x in (Ω : Set _), ⟪b x, TauCeti.W1p.gradient w x⟫_ℝ * TauCeti.W1p.value w x) +
        σ * ‖TauCeti.W1p.value w‖ ^ 2 := by
  have hgrad_int : Integrable (fun x ↦ ε * ‖TauCeti.W1p.gradient w x‖ ^ 2)
      (volume.restrict (Ω : Set _)) :=
    ((MeasureTheory.Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq).const_mul ε
  have hval_int : Integrable (fun x ↦ σ * TauCeti.W1p.value w x ^ 2)
      (volume.restrict (Ω : Set _)) :=
    ((MeasureTheory.Lp.memLp (TauCeti.W1p.value w)).integrable_sq).const_mul σ
  have hdrift_coeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (b x) 0)
      ⊤ (volume.restrict (Ω : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := β) (gamma := 0)
      le_rfl aestronglyMeasurable_const hb_meas aestronglyMeasurable_const
      (fun _ _ η ξ ↦ by
        simp only [Matrix.zero_mulVec, dotProduct_zero, abs_zero]
        positivity)
      hb_bound (fun _ _ ↦ by simp)
  have hdrift_int : Integrable (fun x ↦ ⟪b x, TauCeti.W1p.gradient w x⟫_ℝ *
      TauCeti.W1p.value w x) (volume.restrict (Ω : Set _)) := by
    refine (TauCeti.PDE.integrable_energyIntegrand_jetField hdrift_coeff w w).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply]
  rw [cdrEnergyForm_def, TauCeti.PDE.energyFormH1_def]
  have hcongr : ∫ x in (Ω : Set _),
      TauCeti.PDE.energyIntegrand (ε • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (b x) σ
        (TauCeti.PDE.jetField w x) (TauCeti.PDE.jetField w x) =
      ∫ x in (Ω : Set _),
        (ε * ‖TauCeti.W1p.gradient w x‖ ^ 2 +
          ⟪b x, TauCeti.W1p.gradient w x⟫_ℝ * TauCeti.W1p.value w x) +
          σ * TauCeti.W1p.value w x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ cdrEnergyIntegrand_self ε (b x) σ w x)
  have hsum_int : Integrable (fun x ↦ ε * ‖TauCeti.W1p.gradient w x‖ ^ 2 +
      ⟪b x, TauCeti.W1p.gradient w x⟫_ℝ * TauCeti.W1p.value w x) (volume.restrict (Ω : Set _)) :=
    hgrad_int.add hdrift_int
  rw [hcongr, integral_add hsum_int hval_int, integral_add hgrad_int hdrift_int,
    integral_const_mul, integral_const_mul,
    TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w,
    TauCeti.W1p.integral_value_sq_eq_norm_value_sq w]

/-- **Dirichlet energy lower bound for CDR with skew-symmetric drift**:
assuming `0 ≤ σ`, bounded measurable `b`, and the weak divergence-free skew-symmetry
identity `∫_Ω ⟪b, ∇ w⟫ w = 0` for all `w ∈ W^{1,2}_0(Ω)`, we have
`ε ‖∇ w‖²_{L²} ≤ a(w, w)` with no smallness restriction on `‖b‖`. -/
theorem cdrEnergyForm_self_ge_mul_norm_gradient_sq {ε σ β : ℝ} (hσ : 0 ≤ σ)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ω : Set _)))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ β)
    (hskew : ∀ w : TauCeti.W1p0 volume Ω 2,
      ∫ x in (Ω : Set _), ⟪b x, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x = 0)
    (w : TauCeti.W1p0 volume Ω 2) :
    ε * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      cdrEnergyForm ε b σ (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
  have heq := cdrEnergyForm_self_eq (ε := ε) (σ := σ) hb_meas hb_bound
    (w : TauCeti.W1p volume Ω 2)
  have h0 := hskew w
  have hσ_nn : 0 ≤ σ * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    mul_nonneg hσ (sq_nonneg _)
  linarith

/-- **Full `H¹₀(Ω)` coercivity bound for CDR** on any ball-contained domain `Ω ⊆ B(z, R)`,
requiring NO smallness condition on `‖b‖`. -/
theorem cdrEnergyForm_coercive_bound {ε σ β : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ω : Set _)))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ β)
    (hskew : ∀ w : TauCeti.W1p0 volume Ω 2,
      ∫ x in (Ω : Set _), ⟪b x, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (w : TauCeti.W1p0 volume Ω 2) :
    ε / ((2 * R) ^ 2 + 1) * ‖w‖ ^ 2 ≤
      cdrEnergyForm ε b σ (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
  let w' : TauCeti.W1p volume Ω 2 := (w : TauCeti.W1p volume Ω 2)
  have hpoinc : ‖TauCeti.W1p.value w'‖ ≤ 2 * R * ‖TauCeti.W1p.gradient w'‖ :=
    TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball w.2
  have hsq : ‖TauCeti.W1p.value w'‖ ^ 2 ≤ (2 * R) ^ 2 * ‖TauCeti.W1p.gradient w'‖ ^ 2 := by
    have hmul := mul_self_le_mul_self (norm_nonneg _) hpoinc
    nlinarith [hmul]
  have hnorm : ‖w‖ ^ 2 = ‖TauCeti.W1p.value w'‖ ^ 2 + ‖TauCeti.W1p.gradient w'‖ ^ 2 := by
    change ‖w'‖ ^ 2 = _
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w'
  have hden : 0 < (2 * R) ^ 2 + 1 := by positivity
  have hstep : ε / ((2 * R) ^ 2 + 1) * ‖w‖ ^ 2 ≤ ε * ‖TauCeti.W1p.gradient w'‖ ^ 2 := by
    rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [mul_nonneg hε (sub_nonneg.mpr hsq)]
  exact hstep.trans (cdrEnergyForm_self_ge_mul_norm_gradient_sq hσ hb_meas hb_bound hskew w)

/-- Bundled `IsCoercive` instance for the CDR energy form on `W^{1,2}_0(Ω)` without any
smallness assumption on `‖b‖`. -/
theorem isCoercive_cdrEnergyFormH1L0 {ε σ β : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ω : Set _)))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ β)
    (hskew : ∀ w : TauCeti.W1p0 volume Ω 2,
      ∫ x in (Ω : Set _), ⟪b x, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (c := fun _ ↦ σ)
      (memLp_cdrEnergyIntegrand hε.le hb_meas hb_bound)) :=
  TauCeti.PDE.isCoercive_energyFormH1L0 (memLp_cdrEnergyIntegrand hε.le hb_meas hb_bound)
    (div_pos hε (by positivity))
    (fun w ↦ cdrEnergyForm_coercive_bound hε.le hσ hb_meas hb_bound hskew hball w)

/-- **Existence and uniqueness of the weak CDR solution** (`Eq. (MainEq)` / `(WeakEq)`):
for any `f ∈ L²(Ω)` and boundary extension `uDExt ∈ H¹(Ω)`, there exists a unique `u ∈ H¹(Ω)`
with `u - uDExt ∈ H¹₀(Ω)` satisfying `a(u, v) = ∫_Ω f v` for all `v ∈ H¹₀(Ω)`. -/
theorem existsUnique_cdr_weakSolution {ε σ β : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ)
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb_meas : AEStronglyMeasurable b (volume.restrict (Ω : Set _)))
    (hb_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ β)
    (hskew : ∀ w : TauCeti.W1p0 volume Ω 2,
      ∫ x in (Ω : Set _), ⟪b x, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x = 0)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Ω : Set _)))
    (uDExt : TauCeti.W1p volume Ω 2) :
    ∃! u : TauCeti.W1p volume Ω 2, u - uDExt ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
      ∀ v : TauCeti.W1p0 volume Ω 2,
        cdrEnergyForm ε b σ u (v : TauCeti.W1p volume Ω 2) =
          ∫ x in (Ω : Set _), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  have hcoer := isCoercive_cdrEnergyFormH1L0 hε hσ hb_meas hb_bound hskew hball
  simpa only [cdrEnergyForm_def, TauCeti.PDE.dirichletForcing_apply_eq_setIntegral] using
    TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq
      (memLp_cdrEnergyIntegrand hε.le hb_meas hb_bound) hcoer uDExt
      (TauCeti.PDE.dirichletForcing f)

end ContinuousCDR

/-! ### 2. Discrete Galerkin Linear System (`eq:Lin_Sys`) -/

section GalerkinSystem

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Unique solvability of the discrete Galerkin system `Matrix.galerkinStiffness a Φ *ᵥ y = g`
whenever the basis `Φ` is linearly independent and `a` is coercive on `span(Φ)`. -/
theorem existsUnique_galerkin_linearSystem {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : ι → V}
    (hli : LinearIndependent ℝ Φ) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    (L : V →ₗ[ℝ] ℝ) :
    ∃! y : ι → ℝ, Matrix.galerkinStiffness a Φ *ᵥ y = fun i ↦ L (Φ i) := by
  classical
  have hunit : IsUnit (Matrix.galerkinStiffness a Φ) :=
    Matrix.isUnit_galerkinStiffness hli hα hcoer
  obtain ⟨y, hy, hyuniq⟩ := FiniteElement.existsUnique_galerkin_solution_of_isUnit hunit L
  refine ⟨y, (FiniteElement.galerkin_weak_iff_mulVec_eq a L Φ y).mp hy, fun z hz ↦ ?_⟩
  exact hyuniq z ((FiniteElement.galerkin_weak_iff_mulVec_eq a L Φ z).mpr hz)

/-- Unique solvability of the Dirichlet-partitioned discrete Galerkin system (`L668-695`):
given interior nodes `interior`, nodal basis `Φ` linearly independent on `interior`, and `a`
coercive on `span {Φ i | i ∈ interior}`, there is a unique nodal vector `u : ι → ℝ` solving
`∑ j, a (Φ j) (Φ i) * u j = L (Φ i)` on `interior` and `u i = uB i` on `interiorᶜ`. -/
theorem existsUnique_dirichlet_galerkin_system (interior : Finset ι)
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : ι → V}
    (hli : LinearIndependent ℝ (fun i : {i : ι // i ∈ interior} ↦ Φ i.1))
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range (fun i : {i : ι // i ∈ interior} ↦ Φ i.1)),
      α * ‖w‖ ^ 2 ≤ a w w)
    (L : V →ₗ[ℝ] ℝ) (uB : ι → ℝ) :
    ∃! u : ι → ℝ,
      (∀ i ∈ interior, ∑ j : ι, Matrix.galerkinStiffness a Φ i j * u j = L (Φ i)) ∧
        (∀ i ∉ interior, u i = uB i) := by
  classical
  let Φint : {i : ι // i ∈ interior} → V := fun i ↦ Φ i.1
  let L' : V →ₗ[ℝ] ℝ := L - ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ interior),
    uB j • a (Φ j)
  have hunit : IsUnit (Matrix.galerkinStiffness a Φint) :=
    Matrix.isUnit_galerkinStiffness hli hα hcoer
  obtain ⟨yInt, hyInt, hyIntUniq⟩ :=
    FiniteElement.existsUnique_galerkin_solution_of_isUnit hunit L'
  have hmul : Matrix.galerkinStiffness a Φint *ᵥ yInt = fun i ↦ L' (Φint i) :=
    (FiniteElement.galerkin_weak_iff_mulVec_eq a L' Φint yInt).mp hyInt
  let uSol : ι → ℝ := fun i ↦ if hi : i ∈ interior then yInt ⟨i, hi⟩ else uB i
  have hsplit : ∀ (u : ι → ℝ), (∀ i ∉ interior, u i = uB i) →
      ∀ (i : ι) (hi : i ∈ interior),
        (∑ j : ι, Matrix.galerkinStiffness a Φ i j * u j = L (Φ i)) ↔
        (∑ j : {j : ι // j ∈ interior},
          Matrix.galerkinStiffness a Φint ⟨i, hi⟩ j * u j.1 =
            L' (Φint ⟨i, hi⟩)) := by
    intro u huB i hi
    have hsum_split : ∑ j : ι, Matrix.galerkinStiffness a Φ i j * u j =
        (∑ j ∈ interior, Matrix.galerkinStiffness a Φ i j * u j) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ interior),
          Matrix.galerkinStiffness a Φ i j * u j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ interior)
        (fun j ↦ Matrix.galerkinStiffness a Φ i j * u j)]
      congr 1
      refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have hint_eq : ∑ j ∈ interior, Matrix.galerkinStiffness a Φ i j * u j =
        ∑ j : {j : ι // j ∈ interior},
          Matrix.galerkinStiffness a Φint ⟨i, hi⟩ j * u j.1 := by
      rw [← Finset.sum_coe_sort interior (fun j ↦ Matrix.galerkinStiffness a Φ i j * u j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.galerkinStiffness_apply, Φint]
    have hbd_eq : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ interior),
        Matrix.galerkinStiffness a Φ i j * u j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ interior),
          uB j * a (Φ j) (Φ i) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : j ∉ interior := (Finset.mem_filter.mp hj).2
      rw [huB j hj_not, Matrix.galerkinStiffness_apply]
      ring
    have hL'_eq : L' (Φint ⟨i, hi⟩) =
        L (Φ i) - ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ interior), uB j * a (Φ j) (Φ i) := by
      simp [L', Φint, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsum_split, hint_eq, hbd_eq, hL'_eq]
    constructor <;> intro h <;> linarith
  refine ⟨uSol, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun u ⟨huInt, huB⟩ ↦ ?_⟩
  · rw [hsplit uSol (fun j hj ↦ by simp [uSol, hj]) i hi]
    have hi_eq := congrFun hmul ⟨i, hi⟩
    simpa [Matrix.mulVec, dotProduct, uSol] using hi_eq
  · simp [uSol, hi]
  · ext i
    by_cases hi : i ∈ interior
    · have hyu : (fun j : {j : ι // j ∈ interior} ↦ u j.1) = yInt := by
        refine hyIntUniq _ ((FiniteElement.galerkin_weak_iff_mulVec_eq a L' Φint _).mpr ?_)
        funext j
        have hj := (hsplit u huB j.1 j.2).mp (huInt j.1 j.2)
        simpa [Matrix.mulVec, dotProduct] using hj
      have := congrFun hyu ⟨i, hi⟩
      simpa [uSol, hi] using this
    · simp [uSol, hi, huB i hi]

end GalerkinSystem

/-! ### 3. BJK Artificial Diffusion and Limiter Construction (`eq:BJKInit`–`eq:AFCMat`) -/

section BJKLimiter

section ModMatrix

variable {ι : Type*} [DecidableEq ι]

/-- Modified stiffness matrix `A'` for the BJK limiter (`L764`): sets `A' j i = 0` whenever
`i ∈ interior`, `j ∉ interior`, and `A i j < 0`. -/
def bjkModMatrix (A : Matrix ι ι ℝ) (interior : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun r c ↦ if c ∈ interior ∧ r ∉ interior ∧ A c r < 0 then 0 else A r c

/-- Definitional unfolding of `bjkModMatrix`. -/
theorem bjkModMatrix_def (A : Matrix ι ι ℝ) (interior : Finset ι) :
    bjkModMatrix A interior =
      Matrix.of fun r c ↦ if c ∈ interior ∧ r ∉ interior ∧ A c r < 0 then 0 else A r c := by
  rfl

@[simp, grind =]
theorem bjkModMatrix_apply (A : Matrix ι ι ℝ) (interior : Finset ι) (r c : ι) :
    bjkModMatrix A interior r c =
      if c ∈ interior ∧ r ∉ interior ∧ A c r < 0 then 0 else A r c := by
  rfl

theorem bjkModMatrix_of_mem_left {A : Matrix ι ι ℝ} {interior : Finset ι} {r c : ι}
    (hr : r ∈ interior) :
    bjkModMatrix A interior r c = A r c := by
  simp [hr]

theorem bjkModMatrix_of_notMem_right {A : Matrix ι ι ℝ} {interior : Finset ι} {r c : ι}
    (hc : c ∉ interior) :
    bjkModMatrix A interior r c = A r c := by
  simp [hc]

end ModMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- BJK artificial diffusion matrix `d_{ij}` (`L759`):
`d_{ij} = -max {A'_{ij}, 0, A'_{ji}}` for `i ≠ j`, and `d_{ii} = -∑_{k ≠ i} d_{ik}`. -/
def bjkDiffusion (A : Matrix ι ι ℝ) (interior : Finset ι) (i j : ι) : ℝ :=
  if i = j then
    -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i),
      (-max (bjkModMatrix A interior i k) (max 0 (bjkModMatrix A interior k i)))
  else
    -max (bjkModMatrix A interior i j) (max 0 (bjkModMatrix A interior j i))

/-- Definitional unfolding of `bjkDiffusion`. -/
theorem bjkDiffusion_def (A : Matrix ι ι ℝ) (interior : Finset ι) (i j : ι) :
    bjkDiffusion A interior i j =
      if i = j then
        -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i),
          (-max (bjkModMatrix A interior i k) (max 0 (bjkModMatrix A interior k i)))
      else
        -max (bjkModMatrix A interior i j) (max 0 (bjkModMatrix A interior j i)) := by rfl

private theorem bjkDiffusion_eq_algebraicStabCoeff (A : Matrix ι ι ℝ) (interior : Finset ι)
    (i j : ι) :
    bjkDiffusion A interior i j =
      FiniteElement.algebraicStabCoeff (bjkModMatrix A interior) 0 i j := by
  rw [bjkDiffusion_def, FiniteElement.algebraicStabCoeff_def]
  simp

theorem bjkDiffusion_of_ne (A : Matrix ι ι ℝ) (interior : Finset ι) {i j : ι} (hij : i ≠ j) :
    bjkDiffusion A interior i j =
      -max (bjkModMatrix A interior i j) (max 0 (bjkModMatrix A interior j i)) := by
  rw [bjkDiffusion_eq_algebraicStabCoeff, FiniteElement.algebraicStabCoeff_of_ne _ _ hij]
  simp

theorem bjkDiffusion_diag (A : Matrix ι ι ℝ) (interior : Finset ι) (i : ι) :
    bjkDiffusion A interior i i =
      -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i), bjkDiffusion A interior i k := by
  simp only [bjkDiffusion_eq_algebraicStabCoeff]
  exact FiniteElement.algebraicStabCoeff_diag _ _ i

theorem bjkDiffusion_symm (A : Matrix ι ι ℝ) (interior : Finset ι) (i j : ι) :
    bjkDiffusion A interior i j = bjkDiffusion A interior j i := by
  simp only [bjkDiffusion_eq_algebraicStabCoeff]
  exact FiniteElement.algebraicStabCoeff_symm _ _ i j

theorem bjkDiffusion_nonpos_of_ne (A : Matrix ι ι ℝ) (interior : Finset ι)
    {i j : ι} (hij : i ≠ j) :
    bjkDiffusion A interior i j ≤ 0 := by
  rw [bjkDiffusion_eq_algebraicStabCoeff]
  exact FiniteElement.algebraicStabCoeff_nonpos_of_ne _ _ hij

theorem bjkDiffusion_le_neg_modMatrix_of_ne (A : Matrix ι ι ℝ) (interior : Finset ι)
    {i j : ι} (hij : i ≠ j) :
    bjkDiffusion A interior i j ≤ -bjkModMatrix A interior i j := by
  rw [bjkDiffusion_of_ne A interior hij]
  exact neg_le_neg (le_max_left _ _)

theorem sum_bjkDiffusion_right (A : Matrix ι ι ℝ) (interior : Finset ι) (i : ι) :
    ∑ j : ι, bjkDiffusion A interior i j = 0 := by
  simp only [bjkDiffusion_eq_algebraicStabCoeff]
  exact FiniteElement.sum_algebraicStabCoeff_right _ _ i

theorem sum_bjkDiffusion_left (A : Matrix ι ι ℝ) (interior : Finset ι) (j : ι) :
    ∑ i : ι, bjkDiffusion A interior i j = 0 := by
  simp only [bjkDiffusion_eq_algebraicStabCoeff]
  exact FiniteElement.sum_algebraicStabCoeff_left _ _ j

/-- Stencil diffusion sum `q_i = ∑_{j ∈ S_i} d_{ij}` (`eq:minmax`). -/
def bjkQ (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ S i, bjkDiffusion A interior i j

/-- Definitional unfolding of `bjkQ`. -/
theorem bjkQ_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι) (i : ι) :
    bjkQ A interior S i = ∑ j ∈ S i, bjkDiffusion A interior i j := by rfl

theorem bjkQ_nonpos (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    {i : ι} (hi : i ∉ S i) :
    bjkQ A interior S i ≤ 0 := by
  rw [bjkQ_def]
  exact Finset.sum_nonpos fun j hj ↦ bjkDiffusion_nonpos_of_ne A interior fun h ↦ hi (h ▸ hj)

/-- Antidiffusive flux `f_{ij} = d_{ij} (u_j - u_i)` (`L781`). -/
def bjkFlux (A : Matrix ι ι ℝ) (interior : Finset ι) (u : ι → ℝ) (i j : ι) : ℝ :=
  bjkDiffusion A interior i j * (u j - u i)

/-- Definitional unfolding of `bjkFlux`. -/
theorem bjkFlux_def (A : Matrix ι ι ℝ) (interior : Finset ι) (u : ι → ℝ) (i j : ι) :
    bjkFlux A interior u i j = bjkDiffusion A interior i j * (u j - u i) := by rfl

theorem bjkFlux_skew (A : Matrix ι ι ℝ) (interior : Finset ι) (u : ι → ℝ) (i j : ι) :
    bjkFlux A interior u i j = -bjkFlux A interior u j i := by
  rw [bjkFlux_def, bjkFlux_def, bjkDiffusion_symm]; ring

/-- Positive flux bound `P_i^+ = ∑_{j ∈ S_i} f_{ij}^+` (`eq:BJKInit`). -/
def bjkPPlus (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ S i, max 0 (bjkFlux A interior u i j)

/-- Definitional unfolding of `bjkPPlus`. -/
theorem bjkPPlus_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) :
    bjkPPlus A interior S u i = ∑ j ∈ S i, max 0 (bjkFlux A interior u i j) := by rfl

/-- Negative flux bound `P_i^- = ∑_{j ∈ S_i} f_{ij}^-` (`eq:BJKInit`). -/
def bjkPMinus (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ S i, min 0 (bjkFlux A interior u i j)

/-- Definitional unfolding of `bjkPMinus`. -/
theorem bjkPMinus_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) :
    bjkPMinus A interior S u i = ∑ j ∈ S i, min 0 (bjkFlux A interior u i j) := by rfl

/-- Positive admissible extremum bound `Q_i^+ = q_i (u_i - u_i^{max})` (`eq:BJKInit`). -/
def bjkQPlus (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) : ℝ :=
  bjkQ A interior S i * (u i - closedPatchMax (S i) i u)

/-- Definitional unfolding of `bjkQPlus`. -/
theorem bjkQPlus_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) :
    bjkQPlus A interior S u i = bjkQ A interior S i * (u i - closedPatchMax (S i) i u) := by rfl

/-- Negative admissible extremum bound `Q_i^- = q_i (u_i - u_i^{min})` (`eq:BJKInit`). -/
def bjkQMinus (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) : ℝ :=
  bjkQ A interior S i * (u i - closedPatchMin (S i) i u)

/-- Definitional unfolding of `bjkQMinus`. -/
theorem bjkQMinus_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) :
    bjkQMinus A interior S u i = bjkQ A interior S i * (u i - closedPatchMin (S i) i u) := by rfl

theorem bjkPPlus_nonneg (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) : 0 ≤ bjkPPlus A interior S u i := by
  rw [bjkPPlus_def]; exact Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

theorem bjkPMinus_nonpos (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (u : ι → ℝ) (i : ι) : bjkPMinus A interior S u i ≤ 0 := by
  rw [bjkPMinus_def]; exact Finset.sum_nonpos fun _ _ ↦ min_le_left 0 _

theorem bjkQPlus_nonneg (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    (u : ι → ℝ) {i : ι} (hi : i ∉ S i) : 0 ≤ bjkQPlus A interior S u i := by
  rw [bjkQPlus_def]
  exact mul_nonneg_of_nonpos_of_nonpos (bjkQ_nonpos A interior hi)
    (sub_nonpos.mpr (self_le_closedPatchMax (S i) i u))

theorem bjkQMinus_nonpos (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    (u : ι → ℝ) {i : ι} (hi : i ∉ S i) : bjkQMinus A interior S u i ≤ 0 := by
  rw [bjkQMinus_def]
  exact mul_nonpos_of_nonpos_of_nonneg (bjkQ_nonpos A interior hi)
    (sub_nonneg.mpr (closedPatchMin_le_self (S i) i u))

/-- Positive limiter ratio `R_i^+` (`eq:Rpm`, `eq:Def_1`): returns `1` when `i ∉ interior` or
`P_i^+ = 0`, otherwise `min 1 (μ_i Q_i^+ / P_i^+)`. -/
def bjkRPlus (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ interior ∧ bjkPPlus A interior S u i ≠ 0 then
    min 1 (μ i * bjkQPlus A interior S u i / bjkPPlus A interior S u i)
  else 1

/-- Definitional unfolding of `bjkRPlus`. -/
theorem bjkRPlus_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) :
    bjkRPlus A interior S μ u i =
      if i ∈ interior ∧ bjkPPlus A interior S u i ≠ 0 then
        min 1 (μ i * bjkQPlus A interior S u i / bjkPPlus A interior S u i)
      else 1 := by rfl

/-- Negative limiter ratio `R_i^-` (`eq:Rpm`, `eq:Def_1`): returns `1` when `i ∉ interior` or
`P_i^- = 0`, otherwise `min 1 (μ_i Q_i^- / P_i^-)`. -/
def bjkRMinus (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ interior ∧ bjkPMinus A interior S u i ≠ 0 then
    min 1 (μ i * bjkQMinus A interior S u i / bjkPMinus A interior S u i)
  else 1

/-- Definitional unfolding of `bjkRMinus`. -/
theorem bjkRMinus_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) :
    bjkRMinus A interior S μ u i =
      if i ∈ interior ∧ bjkPMinus A interior S u i ≠ 0 then
        min 1 (μ i * bjkQMinus A interior S u i / bjkPMinus A interior S u i)
      else 1 := by rfl

theorem bjkRPlus_le_one (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) : bjkRPlus A interior S μ u i ≤ 1 := by
  rw [bjkRPlus_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

theorem bjkRMinus_le_one (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) : bjkRMinus A interior S μ u i ≤ 1 := by
  rw [bjkRMinus_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

theorem bjkRPlus_nonneg (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    {μ : ι → ℝ} (u : ι → ℝ) {i : ι} (hi : i ∉ S i) (hμ : i ∈ interior → 0 ≤ μ i) :
    0 ≤ bjkRPlus A interior S μ u i := by
  rw [bjkRPlus_def]
  split_ifs with h
  · exact le_min zero_le_one (div_nonneg (mul_nonneg (hμ h.1) (bjkQPlus_nonneg A interior u hi))
      (bjkPPlus_nonneg A interior S u i))
  · exact zero_le_one

theorem bjkRMinus_nonneg (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    {μ : ι → ℝ} (u : ι → ℝ) {i : ι} (hi : i ∉ S i) (hμ : i ∈ interior → 0 ≤ μ i) :
    0 ≤ bjkRMinus A interior S μ u i := by
  rw [bjkRMinus_def]
  split_ifs with h
  · exact le_min zero_le_one (div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hμ h.1)
      (bjkQMinus_nonpos A interior u hi)) (bjkPMinus_nonpos A interior S u i))
  · exact zero_le_one

/-- Pre-symmetrized BJK flux limiter `\widetilde{\alpha}_{ij}` (`L791-795`). -/
def bjkTildeAlpha (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) : ℝ :=
  if 0 < bjkFlux A interior u i j then bjkRPlus A interior S μ u i
  else if bjkFlux A interior u i j < 0 then bjkRMinus A interior S μ u i
  else 1

/-- Definitional unfolding of `bjkTildeAlpha`. -/
theorem bjkTildeAlpha_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) :
    bjkTildeAlpha A interior S μ u i j =
      if 0 < bjkFlux A interior u i j then bjkRPlus A interior S μ u i
      else if bjkFlux A interior u i j < 0 then bjkRMinus A interior S μ u i
      else 1 := by rfl

theorem bjkTildeAlpha_le_one (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) : bjkTildeAlpha A interior S μ u i j ≤ 1 := by
  rw [bjkTildeAlpha_def]
  split_ifs <;>
    [exact bjkRPlus_le_one A interior S μ u i;
     exact bjkRMinus_le_one A interior S μ u i; exact le_rfl]

theorem bjkTildeAlpha_nonneg (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    {μ : ι → ℝ} (u : ι → ℝ) {i : ι} (hi : i ∉ S i) (hμ : i ∈ interior → 0 ≤ μ i) (j : ι) :
    0 ≤ bjkTildeAlpha A interior S μ u i j := by
  rw [bjkTildeAlpha_def]
  split_ifs <;>
    [exact bjkRPlus_nonneg A interior u hi hμ;
     exact bjkRMinus_nonneg A interior u hi hμ; exact zero_le_one]

/-- Symmetrized BJK flux limiter
`\alpha_{ij} = \min(\widetilde{\alpha}_{ij}, \widetilde{\alpha}_{ji})` (`eq:Def_6`). -/
def bjkAlpha (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) : ℝ :=
  min (bjkTildeAlpha A interior S μ u i j) (bjkTildeAlpha A interior S μ u j i)

/-- Definitional unfolding of `bjkAlpha`. -/
theorem bjkAlpha_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) :
    bjkAlpha A interior S μ u i j =
      min (bjkTildeAlpha A interior S μ u i j) (bjkTildeAlpha A interior S μ u j i) := by rfl

theorem bjkAlpha_symm (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) :
    bjkAlpha A interior S μ u i j = bjkAlpha A interior S μ u j i := by
  rw [bjkAlpha_def, bjkAlpha_def, min_comm]

theorem bjkAlpha_le_one (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) : bjkAlpha A interior S μ u i j ≤ 1 :=
  (min_le_left _ _).trans (bjkTildeAlpha_le_one A interior S μ u i j)

theorem bjkAlpha_nonneg (A : Matrix ι ι ℝ) (interior : Finset ι) {S : ι → Finset ι}
    {μ : ι → ℝ} (u : ι → ℝ) (hS : ∀ k, k ∉ S k) (hμ : ∀ k ∈ interior, 0 ≤ μ k) (i j : ι) :
    0 ≤ bjkAlpha A interior S μ u i j :=
  le_min (bjkTildeAlpha_nonneg A interior u (hS i) (hμ i) j)
    (bjkTildeAlpha_nonneg A interior u (hS j) (hμ j) i)

/-- BJK artificial diffusion matrix entry `b_{ij}(u)` (`eq:AFCMat`):
`b_{ij}(u) = (1 - \alpha_{ij}(u)) d_{ij}` for `i ≠ j` and `b_{ii}(u) = -∑_{k ≠ i} b_{ik}(u)`. -/
def bjkStabCoeff (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) : ℝ :=
  if i = j then
    -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i),
      (1 - bjkAlpha A interior S μ u i k) * bjkDiffusion A interior i k
  else
    (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j

/-- Definitional unfolding of `bjkStabCoeff`. -/
theorem bjkStabCoeff_def (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) :
    bjkStabCoeff A interior S μ u i j =
      if i = j then
        -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i),
          (1 - bjkAlpha A interior S μ u i k) * bjkDiffusion A interior i k
      else
        (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j := by rfl

theorem bjkStabCoeff_of_ne (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    bjkStabCoeff A interior S μ u i j =
      (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j := by
  simp [bjkStabCoeff_def, hij]

theorem bjkStabCoeff_diag (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) :
    bjkStabCoeff A interior S μ u i i =
      -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i), bjkStabCoeff A interior S μ u i k := by
  simp only [bjkStabCoeff_def, ↓reduceIte, neg_inj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := (Finset.mem_filter.mp hk).2
  simp [Ne.symm hki]

/-- **Bridge to `FiniteElement.algebraicStabCoeff`**: the BJK artificial diffusion matrix equals
`FiniteElement.algebraicStabCoeff` applied to `bjkModMatrix A interior` and
`Matrix.of (bjkAlpha A interior S μ u)`. -/
theorem bjkStabCoeff_eq_algebraicStabCoeff (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ u : ι → ℝ) (i j : ι) :
    bjkStabCoeff A interior S μ u i j =
      FiniteElement.algebraicStabCoeff (bjkModMatrix A interior)
        (Matrix.of (bjkAlpha A interior S μ u)) i j := by
  have hoff : ∀ p q : ι, p ≠ q →
      (1 - bjkAlpha A interior S μ u p q) * bjkDiffusion A interior p q =
        FiniteElement.algebraicStabCoeff (bjkModMatrix A interior)
          (Matrix.of (bjkAlpha A interior S μ u)) p q := by
    intro p q hpq
    rw [bjkDiffusion_of_ne A interior hpq, FiniteElement.algebraicStabCoeff_of_ne _ _ hpq]
    have hnn : 0 ≤ 1 - bjkAlpha A interior S μ u p q :=
      sub_nonneg.mpr (bjkAlpha_le_one A interior S μ u p q)
    simp only [Matrix.of_apply, bjkAlpha_symm A interior S μ u q p]
    rw [mul_neg, neg_inj, mul_max_of_nonneg _ _ hnn, mul_max_of_nonneg _ _ hnn, mul_zero]
  by_cases hij : i = j
  · subst hij
    rw [bjkStabCoeff_diag, FiniteElement.algebraicStabCoeff_diag, neg_inj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := (Finset.mem_filter.mp hk).2
    rw [bjkStabCoeff_of_ne A interior S μ u hki.symm, hoff i k hki.symm]
  · rw [bjkStabCoeff_of_ne A interior S μ u hij, hoff i j hij]

theorem bjkStabCoeff_symm (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i j : ι) :
    bjkStabCoeff A interior S μ u i j = bjkStabCoeff A interior S μ u j i := by
  simp only [bjkStabCoeff_eq_algebraicStabCoeff]
  exact FiniteElement.algebraicStabCoeff_symm _ _ i j

theorem bjkStabCoeff_nonpos_of_ne (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    bjkStabCoeff A interior S μ u i j ≤ 0 := by
  rw [bjkStabCoeff_eq_algebraicStabCoeff]
  exact FiniteElement.algebraicStabCoeff_nonpos_of_ne _ _ hij

theorem sum_bjkStabCoeff_right (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (i : ι) :
    ∑ j : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  simp only [bjkStabCoeff_eq_algebraicStabCoeff]
  exact FiniteElement.sum_algebraicStabCoeff_right _ _ i

theorem sum_bjkStabCoeff_left (A : Matrix ι ι ℝ) (interior : Finset ι) (S : ι → Finset ι)
    (μ u : ι → ℝ) (j : ι) :
    ∑ i : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  simp only [bjkStabCoeff_eq_algebraicStabCoeff]
  exact FiniteElement.sum_algebraicStabCoeff_left _ _ j

section AfcSystem

omit [DecidableEq ι] in
/-- Nonlinear algebraic flux correction system (`eq:AFC_Sys`, L697–703). -/
def IsAfcSolution (interior : Finset ι) (A : Matrix ι ι ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (g uB u : ι → ℝ) : Prop :=
  (∀ i ∈ interior, ∑ j : ι, (A i j + B u i j) * u j = g i) ∧
    (∀ i ∉ interior, u i = uB i)

omit [DecidableEq ι] in
/-- Definitional unfolding of `IsAfcSolution`. -/
theorem isAfcSolution_def (interior : Finset ι) (A : Matrix ι ι ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (g uB u : ι → ℝ) :
    IsAfcSolution interior A B g uB u ↔
      (∀ i ∈ interior, ∑ j : ι, (A i j + B u i j) * u j = g i) ∧
        (∀ i ∉ interior, u i = uB i) := by rfl

/-- Equivalence between `IsAfcSolution` for `bjkStabCoeff` and the flux-difference formulation
`∑ j, A_{ij} u_j + ∑ j, (1 - α_{ij}(u)) d_{ij} (u_j - u_i) = g_i` (`L807-809`). -/
theorem isAfcSolution_bjk_iff_flux (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ g uB u : ι → ℝ) :
    IsAfcSolution interior A (fun v ↦ Matrix.of (bjkStabCoeff A interior S μ v)) g uB u ↔
      (∀ i ∈ interior,
        ∑ j : ι, A i j * u j +
          ∑ j : ι, (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j *
            (u j - u i) = g i) ∧
        (∀ i ∉ interior, u i = uB i) := by
  rw [isAfcSolution_def]
  refine and_congr_left' (forall₂_congr fun i _ ↦ ?_)
  have hsum_b : ∑ j : ι, bjkStabCoeff A interior S μ u i j * u j =
      ∑ j : ι, (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j *
        (u j - u i) := by
    calc ∑ j : ι, bjkStabCoeff A interior S μ u i j * u j
        = ∑ j : ι, (bjkStabCoeff A interior S μ u i j * (u j - u i) +
            bjkStabCoeff A interior S μ u i j * u i) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : ι, bjkStabCoeff A interior S μ u i j * (u j - u i) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_bjkStabCoeff_right,
            zero_mul, add_zero]
      _ = ∑ j : ι, (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j *
            (u j - u i) :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hij : i = j
            · subst hij; simp
            · rw [bjkStabCoeff_of_ne A interior S μ u hij]
  have hsplit : ∑ j : ι,
      (A i j + (Matrix.of (bjkStabCoeff A interior S μ u)) i j) * u j =
      ∑ j : ι, A i j * u j + ∑ j : ι, bjkStabCoeff A interior S μ u i j * u j := by
    simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [hsplit, hsum_b]

end AfcSystem

end BJKLimiter

/-! ### 4. Matrix-Based Discrete Maximum Principles (`def:strict`–`Thm:DMP_BJK`) -/

section DiscreteMaxPrinciple

section DmpDefs

variable {ι : Type*}

/-- Matrix-based DMP property for **strict extrema** (`def:strict`, L721–735): whenever `u_i` is
strictly larger (or strictly smaller) than `u_j` for all `j ∈ S_i`, we have
`A_{ij} + B(u)_{ij} ≤ 0` for all `j ∈ S_i`. -/
def SatisfiesStrictDMP (interior : Finset ι) (S : ι → Finset ι) (A : Matrix ι ι ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ u : ι → ℝ, ∀ i ∈ interior,
    ((∀ j ∈ S i, u j < u i) ∨ (∀ j ∈ S i, u i < u j)) →
      ∀ j ∈ S i, A i j + B u i j ≤ 0

/-- Definitional unfolding of `SatisfiesStrictDMP`. -/
theorem satisfiesStrictDMP_def (interior : Finset ι) (S : ι → Finset ι) (A : Matrix ι ι ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) :
    SatisfiesStrictDMP interior S A B ↔
      ∀ u : ι → ℝ, ∀ i ∈ interior,
        ((∀ j ∈ S i, u j < u i) ∨ (∀ j ∈ S i, u i < u j)) →
          ∀ j ∈ S i, A i j + B u i j ≤ 0 := by rfl

/-- Matrix-based DMP property for **nonstrict extrema** (`def:nonstrict`, L737–751): whenever
`u_i` is a nonstrict extremum on `S_i`, we have `A_{ij} + B(u)_{ij} ≤ 0` for all `j ∈ S_i`
with `u_j ≠ u_i`. -/
def SatisfiesNonstrictDMP (interior : Finset ι) (S : ι → Finset ι) (A : Matrix ι ι ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ u : ι → ℝ, ∀ i ∈ interior,
    ((∀ j ∈ S i, u j ≤ u i) ∨ (∀ j ∈ S i, u i ≤ u j)) →
      ∀ j ∈ S i, u j ≠ u i → A i j + B u i j ≤ 0

/-- Definitional unfolding of `SatisfiesNonstrictDMP`. -/
theorem satisfiesNonstrictDMP_def (interior : Finset ι) (S : ι → Finset ι) (A : Matrix ι ι ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) :
    SatisfiesNonstrictDMP interior S A B ↔
      ∀ u : ι → ℝ, ∀ i ∈ interior,
        ((∀ j ∈ S i, u j ≤ u i) ∨ (∀ j ∈ S i, u i ≤ u j)) →
          ∀ j ∈ S i, u j ≠ u i → A i j + B u i j ≤ 0 := by rfl

/-- The nonstrict DMP property implies the strict DMP property. -/
theorem SatisfiesNonstrictDMP.satisfiesStrictDMP {interior : Finset ι} {S : ι → Finset ι}
    {A : Matrix ι ι ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ}
    (h : SatisfiesNonstrictDMP interior S A B) :
    SatisfiesStrictDMP interior S A B := by
  intro u i hi hstr j hj
  rcases hstr with hmax | hmin
  · exact h u i hi (Or.inl fun k hk ↦ (hmax k hk).le) j hj (hmax j hj).ne
  · exact h u i hi (Or.inr fun k hk ↦ (hmin k hk).le) j hj (hmin j hj).ne'

end DmpDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **DMP for nonstrict extrema (`Thm:DMP_BJK`, L829–835)**: the BJK stabilization matrix
satisfies `SatisfiesNonstrictDMP` whenever `∀ i ∈ interior, i ∉ S i`. -/
theorem bjk_satisfiesNonstrictDMP (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ : ι → ℝ) (hS : ∀ i ∈ interior, i ∉ S i) :
    SatisfiesNonstrictDMP interior S A
      (fun u ↦ Matrix.of (bjkStabCoeff A interior S μ u)) := by
  intro u i hi hext j hj hne
  have hij : i ≠ j := fun heq ↦ hS i hi (heq ▸ hj)
  simp only [Matrix.of_apply, bjkStabCoeff_of_ne A interior S μ u hij]
  by_cases hA : A i j ≤ 0
  · have hstab : (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (bjkAlpha_le_one A interior S μ u i j))
        (bjkDiffusion_nonpos_of_ne A interior hij)
    linarith
  · push Not at hA
    have hd : bjkDiffusion A interior i j ≤ -A i j := by
      have hmod := bjkDiffusion_le_neg_modMatrix_of_ne A interior hij
      rwa [bjkModMatrix_of_mem_left hi] at hmod
    have hd_neg : bjkDiffusion A interior i j < 0 := lt_of_le_of_lt hd (neg_lt_zero.mpr hA)
    have htilde_le : bjkTildeAlpha A interior S μ u i j ≤ 0 := by
      rcases hext with hmax | hmin
      · have hf_pos : 0 < bjkFlux A interior u i j := by
          rw [bjkFlux_def]
          exact mul_pos_of_neg_of_neg hd_neg (sub_neg.mpr (lt_of_le_of_ne (hmax j hj) hne))
        have hP_pos : 0 < bjkPPlus A interior S u i := by
          rw [bjkPPlus_def]
          have hmem := Finset.single_le_sum (f := fun k ↦ max 0 (bjkFlux A interior u i k))
            (fun k _ ↦ le_max_left 0 _) hj
          linarith [le_max_right (0 : ℝ) (bjkFlux A interior u i j)]
        have hmax_eq : closedPatchMax (S i) i u = u i :=
          le_antisymm ((closedPatchMax_le_iff _ _).mpr ⟨le_rfl, hmax⟩)
            (self_le_closedPatchMax _ _ _)
        rw [bjkTildeAlpha_def]; split_ifs
        rw [bjkRPlus_def]; split_ifs with hr
        · simp [bjkQPlus_def, hmax_eq]
        · exact absurd ⟨hi, hP_pos.ne'⟩ hr
      · have hf_neg : bjkFlux A interior u i j < 0 := by
          rw [bjkFlux_def]
          exact mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr (lt_of_le_of_ne (hmin j hj) hne.symm))
        have hP_neg : bjkPMinus A interior S u i < 0 := by
          rw [bjkPMinus_def]
          have hmem := Finset.single_le_sum (f := fun k ↦ -min 0 (bjkFlux A interior u i k))
            (fun k _ ↦ neg_nonneg.mpr (min_le_left 0 _)) hj
          rw [Finset.sum_neg_distrib] at hmem
          linarith [min_le_right (0 : ℝ) (bjkFlux A interior u i j)]
        have hmin_eq : closedPatchMin (S i) i u = u i :=
          le_antisymm (closedPatchMin_le_self _ _ _)
            ((le_closedPatchMin_iff _ _).mpr ⟨le_rfl, hmin⟩)
        rw [bjkTildeAlpha_def]; split_ifs
        · linarith
        · rw [bjkRMinus_def]; split_ifs with hr
          · simp [bjkQMinus_def, hmin_eq]
          · exact absurd ⟨hi, hP_neg.ne⟩ hr
    have halpha_le : bjkAlpha A interior S μ u i j ≤ 0 :=
      (min_le_left _ _).trans htilde_le
    have h1_ge : 1 ≤ 1 - bjkAlpha A interior S μ u i j := by linarith
    have hmul_le : (1 - bjkAlpha A interior S μ u i j) * bjkDiffusion A interior i j ≤
        1 * bjkDiffusion A interior i j :=
      mul_le_mul_of_nonpos_right h1_ge hd_neg.le
    linarith

/-- **DMP for strict extrema (`Thm:DMP_BJK`, L829–835)**: the BJK stabilization matrix
satisfies `SatisfiesStrictDMP` whenever `∀ i ∈ interior, i ∉ S i`. -/
theorem bjk_satisfiesStrictDMP (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ : ι → ℝ) (hS : ∀ i ∈ interior, i ∉ S i) :
    SatisfiesStrictDMP interior S A
      (fun u ↦ Matrix.of (bjkStabCoeff A interior S μ u)) :=
  (bjk_satisfiesNonstrictDMP A interior S μ hS).satisfiesStrictDMP

end DiscreteMaxPrinciple

/-! ### 5. Linearity Preservation, BJK17 Geometric Bound, BLP, and L852 Erratum -/

section LinearityAndBilinearityPreservation

section MuBounds

variable {ι : Type*} [DecidableEq ι]

/-- `P₁` parameter bound (`eq:condition`, L843) on patch `i`:
`p(x_i) - p_i^{min} ≤ μ_i (p_i^{max} - p(x_i))` for all `p ∈ P_1(ℝ^d)`. -/
def SatisfiesP1MuBound (d : ℕ) (S : Finset ι) (i : ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (μ : ℝ) : Prop :=
  ∀ p ∈ p1Space d,
    p (x i) - closedPatchMin S i (fun j ↦ p (x j)) ≤
      μ * (closedPatchMax S i (fun j ↦ p (x j)) - p (x i))

/-- Definitional unfolding of `SatisfiesP1MuBound`. -/
theorem satisfiesP1MuBound_def (d : ℕ) (S : Finset ι) (i : ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    SatisfiesP1MuBound d S i x μ ↔
      ∀ p ∈ p1Space d,
        p (x i) - closedPatchMin S i (fun j ↦ p (x j)) ≤
          μ * (closedPatchMax S i (fun j ↦ p (x j)) - p (x i)) := by rfl

/-- Reverse `P₁` parameter bound obtained by testing `-p ∈ P_1(ℝ^d)`. -/
theorem SatisfiesP1MuBound.upper_le_mul_lower {d : ℕ} {S : Finset ι} {i : ι}
    {x : ι → EuclideanSpace ℝ (Fin d)} {μ : ℝ} (h : SatisfiesP1MuBound d S i x μ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ p1Space d) :
    closedPatchMax S i (fun j ↦ p (x j)) - p (x i) ≤
      μ * (p (x i) - closedPatchMin S i (fun j ↦ p (x j))) := by
  have hneg := h (-p) (Submodule.neg_mem _ hp)
  simp only [Pi.neg_apply, closedPatchMin_neg, closedPatchMax_neg] at hneg
  linarith

/-- Reverse `Q₁(ℝ²)` parameter bound obtained by testing `-p ∈ Q_1(ℝ²)`. -/
theorem SatisfiesBilinearMuBound.upper_le_mul_lower {S : Finset ι} (hS : S.Nonempty)
    (i : ι) {x : ι → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx : x i = x₀) {μ : ℝ} (h : SatisfiesBilinearMuBound S hS x x₀ μ)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ q1Space2D) :
    closedPatchMax S i (fun j ↦ p (x j)) - p (x i) ≤
      μ * (p (x i) - closedPatchMin S i (fun j ↦ p (x j))) := by
  have hclosed := (satisfiesBilinearMuBound_iff_closedPatch hS i hx μ).mp h
  have hneg := hclosed (-p) (Submodule.neg_mem _ hp)
  simp only [Pi.neg_apply, closedPatchMin_neg, closedPatchMax_neg] at hneg
  rw [← hx] at hneg
  linarith

/-- `Q₁(ℝ³)` trilinear parameter bound on patch `i`. -/
def SatisfiesTrilinearMuBound (S : Finset ι) (i : ι)
    (x : ι → EuclideanSpace ℝ (Fin 3)) (μ : ℝ) : Prop :=
  ∀ p ∈ q1Space3D,
    p (x i) - closedPatchMin S i (fun j ↦ p (x j)) ≤
      μ * (closedPatchMax S i (fun j ↦ p (x j)) - p (x i))

/-- Definitional unfolding of `SatisfiesTrilinearMuBound`. -/
theorem satisfiesTrilinearMuBound_def (S : Finset ι) (i : ι)
    (x : ι → EuclideanSpace ℝ (Fin 3)) (μ : ℝ) :
    SatisfiesTrilinearMuBound S i x μ ↔
      ∀ p ∈ q1Space3D,
        p (x i) - closedPatchMin S i (fun j ↦ p (x j)) ≤
          μ * (closedPatchMax S i (fun j ↦ p (x j)) - p (x i)) := by rfl

/-- Reverse `Q₁(ℝ³)` parameter bound obtained by testing `-p ∈ Q_1(ℝ³)`. -/
theorem SatisfiesTrilinearMuBound.upper_le_mul_lower {S : Finset ι} {i : ι}
    {x : ι → EuclideanSpace ℝ (Fin 3)} {μ : ℝ} (h : SatisfiesTrilinearMuBound S i x μ)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : p ∈ q1Space3D) :
    closedPatchMax S i (fun j ↦ p (x j)) - p (x i) ≤
      μ * (p (x i) - closedPatchMin S i (fun j ↦ p (x j))) := by
  have hneg := h (-p) (Submodule.neg_mem _ hp)
  simp only [Pi.neg_apply, closedPatchMin_neg, closedPatchMax_neg] at hneg
  linarith

end MuBounds

section LimiterInactive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Core patch lemma (BJK25 Lemma 10.9)**: if `i ∉ S i` and `u` satisfies both two-sided
patch extremum bounds with constant `μ_i`, then `R_i^+ = 1`, `R_i^- = 1`, and
`\widetilde{\alpha}_{ij}(u) = 1` for every `j`. -/
theorem bjkTildeAlpha_eq_one_of_patch_bounds (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ u : ι → ℝ) {i : ι} (hi : i ∉ S i)
    (h1 : u i - closedPatchMin (S i) i u ≤ μ i * (closedPatchMax (S i) i u - u i))
    (h2 : closedPatchMax (S i) i u - u i ≤ μ i * (u i - closedPatchMin (S i) i u)) :
    bjkRPlus A interior S μ u i = 1 ∧
      bjkRMinus A interior S μ u i = 1 ∧
      ∀ j, bjkTildeAlpha A interior S μ u i j = 1 := by
  have hPPlus_le : bjkPPlus A interior S u i ≤ μ i * bjkQPlus A interior S u i := by
    have hterm : ∀ j ∈ S i,
        max 0 (bjkFlux A interior u i j) ≤
          (-bjkDiffusion A interior i j) * (u i - closedPatchMin (S i) i u) := by
      intro j hj
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      have hd : bjkDiffusion A interior i j ≤ 0 := bjkDiffusion_nonpos_of_ne A interior hij
      have hmin : closedPatchMin (S i) i u ≤ u j := closedPatchMin_le_of_mem i u hj
      have hf : bjkFlux A interior u i j ≤
          (-bjkDiffusion A interior i j) * (u i - closedPatchMin (S i) i u) := by
        rw [bjkFlux_def]; nlinarith [hd, hmin]
      exact max_le (mul_nonneg (neg_nonneg.mpr hd)
        (sub_nonneg.mpr (closedPatchMin_le_self (S i) i u))) hf
    have hsum : bjkPPlus A interior S u i ≤
        (-bjkQ A interior S i) * (u i - closedPatchMin (S i) i u) := by
      rw [bjkPPlus_def, bjkQ_def, ← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hmul := mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr (bjkQ_nonpos A interior hi))
    have hQ : (-bjkQ A interior S i) * (μ i * (closedPatchMax (S i) i u - u i)) =
        μ i * bjkQPlus A interior S u i := by rw [bjkQPlus_def]; ring
    linarith [hsum, hmul, hQ]
  have hPMinus_ge : μ i * bjkQMinus A interior S u i ≤ bjkPMinus A interior S u i := by
    have hterm : ∀ j ∈ S i,
        bjkDiffusion A interior i j * (closedPatchMax (S i) i u - u i) ≤
          min 0 (bjkFlux A interior u i j) := by
      intro j hj
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      have hd : bjkDiffusion A interior i j ≤ 0 := bjkDiffusion_nonpos_of_ne A interior hij
      have hmax : u j ≤ closedPatchMax (S i) i u := le_closedPatchMax_of_mem i u hj
      have hf : bjkDiffusion A interior i j * (closedPatchMax (S i) i u - u i) ≤
          bjkFlux A interior u i j := by
        rw [bjkFlux_def]; nlinarith [hd, hmax]
      exact le_min (mul_nonpos_of_nonpos_of_nonneg hd
        (sub_nonneg.mpr (self_le_closedPatchMax (S i) i u))) hf
    have hsum : bjkQ A interior S i * (closedPatchMax (S i) i u - u i) ≤
        bjkPMinus A interior S u i := by
      rw [bjkPMinus_def, bjkQ_def, Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hmul := mul_le_mul_of_nonpos_left h2 (bjkQ_nonpos A interior hi)
    have hQ : bjkQ A interior S i * (μ i * (u i - closedPatchMin (S i) i u)) =
        μ i * bjkQMinus A interior S u i := by rw [bjkQMinus_def]; ring
    linarith [hsum, hmul, hQ]
  have hRPlus : bjkRPlus A interior S μ u i = 1 := by
    rw [bjkRPlus_def]
    split_ifs with h
    · exact min_eq_left ((one_le_div (lt_of_le_of_ne (bjkPPlus_nonneg _ _ _ _ _) h.2.symm)).mpr
        hPPlus_le)
    · rfl
  have hRMinus : bjkRMinus A interior S μ u i = 1 := by
    rw [bjkRMinus_def]
    split_ifs with h
    · exact min_eq_left ((one_le_div_of_neg
        (lt_of_le_of_ne (bjkPMinus_nonpos _ _ _ _ _) h.2)).mpr hPMinus_ge)
    · rfl
  refine ⟨hRPlus, hRMinus, fun j ↦ ?_⟩
  rw [bjkTildeAlpha_def, hRPlus, hRMinus]
  split_ifs <;> rfl

/-- Patch-local `bjkTildeAlpha = 1` when `u` agrees with `f` on `insert i (S i)`. -/
private theorem bjkTildeAlpha_eq_one_of_eqOn_patch (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ u : ι → ℝ) {i : ι} (hi : i ∉ S i) (f : ι → ℝ)
    (h1 : f i - closedPatchMin (S i) i f ≤ μ i * (closedPatchMax (S i) i f - f i))
    (h2 : closedPatchMax (S i) i f - f i ≤ μ i * (f i - closedPatchMin (S i) i f))
    (heq : ∀ k ∈ insert i (S i), u k = f k) :
    ∀ j, bjkTildeAlpha A interior S μ u i j = 1 := by
  have hmin : closedPatchMin (S i) i u = closedPatchMin (S i) i f := by
    rw [closedPatchMin_def, closedPatchMin_def]
    exact Finset.inf'_congr (Finset.insert_nonempty i (S i)) rfl fun k hk ↦ heq k hk
  have hmax : closedPatchMax (S i) i u = closedPatchMax (S i) i f := by
    rw [closedPatchMax_def, closedPatchMax_def]
    exact Finset.sup'_congr (Finset.insert_nonempty i (S i)) rfl fun k hk ↦ heq k hk
  have hui : u i = f i := heq i (Finset.mem_insert_self i (S i))
  have h1' : u i - closedPatchMin (S i) i u ≤ μ i * (closedPatchMax (S i) i u - u i) := by
    rw [hui, hmin, hmax]; exact h1
  have h2' : closedPatchMax (S i) i u - u i ≤ μ i * (u i - closedPatchMin (S i) i u) := by
    rw [hui, hmin, hmax]; exact h2
  exact (bjkTildeAlpha_eq_one_of_patch_bounds A interior S μ u hi h1' h2').2.2

private theorem bjkStabCoeff_eq_zero_of_forall_tilde_one (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (μ u : ι → ℝ)
    (htilde : ∀ k m : ι, bjkTildeAlpha A interior S μ u k m = 1) :
    ∀ i j : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  have halpha : ∀ k m : ι, bjkAlpha A interior S μ u k m = 1 := fun k m ↦ by
    rw [bjkAlpha_def, htilde k m, htilde m k, min_self]
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [bjkStabCoeff_diag, neg_eq_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [bjkStabCoeff_of_ne A interior S μ u (Finset.mem_filter.mp hk).2.symm,
        halpha, sub_self, zero_mul]
  · rw [bjkStabCoeff_of_ne A interior S μ u hij, halpha i j, sub_self, zero_mul]

/-- **Linearity preservation (`Thm:LP`, L840–847)**: if every interior node `i` satisfies
`i ∉ S i` and `SatisfiesP1MuBound d (S i) i x (μ i)`, and `u` coincides with an affine function
`p ∈ p1Space d` at the nodes, then `bjkStabCoeff A interior S μ u i j = 0` everywhere. -/
theorem bjk_linearity_preserving (d : ℕ) (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (μ u : ι → ℝ)
    (hS : ∀ i ∈ interior, i ∉ S i)
    (hmu : ∀ i ∈ interior, SatisfiesP1MuBound d (S i) i x (μ i))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ p1Space d) (hu : ∀ k, u k = p (x k)) :
    ∀ i j : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  refine bjkStabCoeff_eq_zero_of_forall_tilde_one A interior S μ u fun k m ↦ ?_
  by_cases hk : k ∈ interior
  · exact bjkTildeAlpha_eq_one_of_eqOn_patch A interior S μ u (hS k hk) (fun r ↦ p (x r))
      (hmu k hk p hp) ((hmu k hk).upper_le_mul_lower hp) (fun r _ ↦ hu r) m
  · rw [bjkTildeAlpha_def, bjkRPlus_def, bjkRMinus_def]
    simp [hk]

/-- **Patch-local linearity preservation**: if `u` agrees with `p_i ∘ x` on `insert i (S i)` and
with `p_j ∘ x` on `insert j (S j)` for every `j ∈ S i ∩ interior` (and both patches satisfy
`SatisfiesP1MuBound`), then `bjkStabCoeff A interior S μ u i j = 0` for all `j ∈ S i`. -/
theorem bjk_linearity_preserving_local (d : ℕ) (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (μ u : ι → ℝ) {i : ι}
    (hi : i ∉ S i) (hmu_i : SatisfiesP1MuBound d (S i) i x (μ i))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ p1Space d)
    (hu_i : ∀ k ∈ insert i (S i), u k = p (x k))
    (hnb : ∀ j ∈ S i, j ∈ interior →
      j ∉ S j ∧ SatisfiesP1MuBound d (S j) j x (μ j) ∧
        ∃ pj ∈ p1Space d, ∀ k ∈ insert j (S j), u k = pj (x k)) :
    ∀ j ∈ S i, bjkStabCoeff A interior S μ u i j = 0 := by
  intro j hj
  have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
  have hti : bjkTildeAlpha A interior S μ u i j = 1 :=
    bjkTildeAlpha_eq_one_of_eqOn_patch A interior S μ u hi (fun r ↦ p (x r))
      (hmu_i p hp) (hmu_i.upper_le_mul_lower hp) hu_i j
  have htj : bjkTildeAlpha A interior S μ u j i = 1 := by
    by_cases hji : j ∈ interior
    · obtain ⟨hjS, hmu_j, pj, hpj, hu_j⟩ := hnb j hj hji
      exact bjkTildeAlpha_eq_one_of_eqOn_patch A interior S μ u hjS (fun r ↦ pj (x r))
        (hmu_j pj hpj) (hmu_j.upper_le_mul_lower hpj) hu_j i
    · rw [bjkTildeAlpha_def, bjkRPlus_def, bjkRMinus_def]
      simp [hji]
  rw [bjkStabCoeff_of_ne A interior S μ u hij, bjkAlpha_def, hti, htj, min_self, sub_self,
    zero_mul]

omit [Fintype ι] in
/-- **BJK17 Geometric Bound for Linearity Preservation (BJK17 Theorem 6.1, L854–860)**:
if `S` is nonempty, `x i ∈ interior (convexHull ℝ ((fun j ↦ x j) '' S))`,
`r := Metric.infDist (x i) (frontier (convexHull ℝ ((fun j ↦ x j) '' S))) > 0`, and
`μ_i ≥ (S.sup' hS fun j ↦ ‖x i - x j‖) / r`, then `SatisfiesP1MuBound d S i x (μ_i)` holds. -/
theorem bjk17_geom_lp_bound {d : ℕ} {S : Finset ι} (hS : S.Nonempty) (i : ι)
    (x : ι → EuclideanSpace ℝ (Fin d))
    (h_int : x i ∈ _root_.interior (convexHull ℝ ((fun j ↦ x j) '' (S : Set ι))))
    (hr : 0 < Metric.infDist (x i) (frontier (convexHull ℝ ((fun j ↦ x j) '' (S : Set ι)))))
    {μi : ℝ}
    (hμ : (S.sup' hS fun j ↦ ‖x i - x j‖) /
      Metric.infDist (x i) (frontier (convexHull ℝ ((fun j ↦ x j) '' (S : Set ι)))) ≤ μi) :
    SatisfiesP1MuBound d S i x μi := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ ((fun j ↦ x j) '' (S : Set ι))
  let r : ℝ := Metric.infDist (x i) (frontier K)
  let Rmax : ℝ := S.sup' hS fun j ↦ ‖x i - x j‖
  have hcomp : IsCompact K := (S.finite_toSet.image (fun j ↦ x j)).isCompact_convexHull (𝕜 := ℝ)
  have hclosed : IsClosed K := hcomp.isClosed
  have hball_sub : Metric.ball (x i) r ⊆ K := by
    intro y hy
    by_contra hyK
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x i + t • y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let U₁ : Set ℝ := γ ⁻¹' (_root_.interior K)
    let U₂ : Set ℝ := γ ⁻¹' Kᶜ
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_iff.mpr fun _ ⟨ht₁, ht₂⟩ ↦
      ht₂ (interior_subset ht₁)
    have hnot_cov : ¬ Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
      intro hcov
      rcases (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).subset_or_subset
          (isOpen_interior.preimage hγ_cont) (hclosed.isOpen_compl.preimage hγ_cont)
          hdisj hcov with hsub₁ | hsub₂
      · have h1 : γ 1 = y := by simp [γ]
        exact hyK (interior_subset (h1 ▸ hsub₁ ⟨zero_le_one, le_rfl⟩))
      · have h0 : γ 0 ∉ K := hsub₂ ⟨le_rfl, zero_le_one⟩
        exact h0 (interior_subset (by simpa [γ] using h_int))
    obtain ⟨t, htI, htU⟩ := Set.not_subset.mp hnot_cov
    have ht_memK : γ t ∈ K := by_contra fun hnotK ↦ htU (Or.inr hnotK)
    have ht_front : γ t ∈ frontier K := ⟨subset_closure ht_memK, fun hInt ↦ htU (Or.inl hInt)⟩
    have hdist : dist (x i) (γ t) < r := by
      have hdiff : γ t - x i = t • (y - x i) := by
        dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, ← norm_neg, neg_sub, hdiff, norm_smul, Real.norm_of_nonneg htI.1]
      have hy_dist : ‖y - x i‖ < r := by rwa [← dist_eq_norm, ← Metric.mem_ball]
      calc t * ‖y - x i‖ ≤ 1 * ‖y - x i‖ := mul_le_mul_of_nonneg_right htI.2 (norm_nonneg _)
        _ < r := by simpa using hy_dist
    linarith [Metric.infDist_le_dist_of_mem (x := x i) ht_front]
  have hclosedBall_sub : Metric.closedBall (x i) r ⊆ K := by
    rw [← _root_.closure_ball (x i) hr.ne']
    exact closure_minimal hball_sub hclosed
  have hRmax_nn : 0 ≤ Rmax := by
    obtain ⟨j₀, hj₀⟩ := hS
    exact (norm_nonneg (x i - x j₀)).trans (Finset.le_sup' (fun j ↦ ‖x i - x j‖) hj₀)
  have hmu_nn : 0 ≤ μi := (div_nonneg hRmax_nn hr.le).trans hμ
  intro p hp
  obtain ⟨a, g, hpeq⟩ := mem_p1Space_iff.mp hp
  by_cases hg : g = 0
  · have hconst : ∀ z, p z = a := fun z ↦ by simp [hpeq z, hg]
    simp only [hconst, closedPatchMin_def, closedPatchMax_def, Finset.inf'_const,
      Finset.sup'_const, sub_self, mul_zero, le_refl]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let y : EuclideanSpace ℝ (Fin d) := x i + (r / ‖g‖) • g
    have hy_mem : y ∈ K := hclosedBall_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : y - x i = (r / ‖g‖) • g := by simp [y]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hg_pos.le),
        div_mul_cancel₀ _ hg_pos.ne']
    have hconv_le : ∀ z ∈ K, p z ≤ closedPatchMax S i (fun j ↦ p (x j)) := by
      let M := closedPatchMax S i (fun j ↦ p (x j))
      let H : Set (EuclideanSpace ℝ (Fin d)) := {z | p z ≤ M}
      have hH_conv : Convex ℝ H := fun z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12 ↦ by
        change p (t₁ • z₁ + t₂ • z₂) ≤ M
        have hlin : p (t₁ • z₁ + t₂ • z₂) = t₁ * p z₁ + t₂ * p z₂ := by
          rw [hpeq, hpeq z₁, hpeq z₂, inner_add_right, inner_smul_right, inner_smul_right]
          have : a = t₁ * a + t₂ * a := by rw [← add_mul, ht12, one_mul]
          linarith
        have hM : t₁ * M + t₂ * M = M := by rw [← add_mul, ht12, one_mul]
        rw [hlin]
        linarith [mul_le_mul_of_nonneg_left hz₁ ht₁, mul_le_mul_of_nonneg_left hz₂ ht₂]
      exact fun z hz ↦ convexHull_min
        (by rintro _ ⟨j, hj, rfl⟩; exact le_closedPatchMax_of_mem i (fun k ↦ p (x k)) hj)
        hH_conv hz
    have hpy : p y = p (x i) + r * ‖g‖ := by
      rw [hpeq y, hpeq (x i)]
      dsimp [y]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_eq_mul_div, mul_div_assoc, sq, mul_div_cancel_right₀ _ hg_pos.ne']
      ring
    have hupper : r * ‖g‖ ≤ closedPatchMax S i (fun j ↦ p (x j)) - p (x i) := by
      linarith [hconv_le y hy_mem, hpy]
    have hlower : p (x i) - closedPatchMin S i (fun j ↦ p (x j)) ≤ ‖g‖ * Rmax := by
      rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, le_closedPatchMin_iff]
      refine ⟨by linarith [mul_nonneg (norm_nonneg g) hRmax_nn], fun j hj ↦ ?_⟩
      have hdiff : p (x i) - p (x j) = ⟪g, x i - x j⟫_ℝ := by
        rw [hpeq (x i), hpeq (x j), inner_sub_right]; ring
      have hcs : ⟪g, x i - x j⟫_ℝ ≤ ‖g‖ * ‖x i - x j‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm g (x i - x j))
      have hmul := mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k ↦ ‖x i - x k‖) hj) (norm_nonneg g)
      linarith
    have hcomb : ‖g‖ * Rmax ≤ μi * (r * ‖g‖) := by
      have hr0 : r ≠ 0 := hr.ne'
      calc ‖g‖ * Rmax = (Rmax / r) * (r * ‖g‖) := by field_simp
        _ ≤ μi * (r * ‖g‖) := mul_le_mul_of_nonneg_right hμ (mul_nonneg hr.le hg_pos.le)
    exact hlower.trans (hcomb.trans (mul_le_mul_of_nonneg_left hupper hmu_nn))

/-- Linearity preservation deduced directly from the BJK17 geometric condition (`L854-860`). -/
theorem bjk_linearity_preserving_of_geom_bound {d : ℕ} (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (μ u : ι → ℝ)
    (hS : ∀ i ∈ interior, i ∉ S i)
    (hgeom : ∀ i ∈ interior, ∃ hSi : (S i).Nonempty,
      x i ∈ _root_.interior (convexHull ℝ ((fun j ↦ x j) '' (S i : Set ι))) ∧
      0 < Metric.infDist (x i) (frontier (convexHull ℝ ((fun j ↦ x j) '' (S i : Set ι)))) ∧
      ((S i).sup' hSi fun j ↦ ‖x i - x j‖) /
        Metric.infDist (x i) (frontier (convexHull ℝ ((fun j ↦ x j) '' (S i : Set ι)))) ≤ μ i)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ p1Space d) (hu : ∀ k, u k = p (x k)) :
    ∀ i j : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  refine bjk_linearity_preserving d A interior S x μ u hS (fun i hi ↦ ?_) hp hu
  obtain ⟨hSi, hint, hr, hμ⟩ := hgeom i hi
  exact bjk17_geom_lp_bound hSi i x hint hr hμ

/-- **Bilinearity preservation in 2D (`Cor:BLP`, L867–876)**: if every interior node `i` satisfies
`i ∉ S i` and `SatisfiesBilinearMuBound (S i) hSi x (x i) (μ i)`, and `u` agrees with a
bilinear polynomial `p ∈ q1Space2D`, then `bjkStabCoeff A interior S μ u i j = 0` everywhere. -/
theorem bjk_bilinearity_preserving (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (x : ι → EuclideanSpace ℝ (Fin 2)) (μ u : ι → ℝ)
    (hS : ∀ i ∈ interior, i ∉ S i)
    (hmu : ∀ i ∈ interior, ∃ hSi : (S i).Nonempty,
      SatisfiesBilinearMuBound (S i) hSi x (x i) (μ i))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ q1Space2D) (hu : ∀ k, u k = p (x k)) :
    ∀ i j : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  refine bjkStabCoeff_eq_zero_of_forall_tilde_one A interior S μ u fun k m ↦ ?_
  by_cases hk : k ∈ interior
  · obtain ⟨hSk, hmuk⟩ := hmu k hk
    have h1 : p (x k) - closedPatchMin (S k) k (fun r ↦ p (x r)) ≤
        μ k * (closedPatchMax (S k) k (fun r ↦ p (x r)) - p (x k)) :=
      (satisfiesBilinearMuBound_iff_closedPatch hSk k rfl (μ k)).mp hmuk p hp
    exact bjkTildeAlpha_eq_one_of_eqOn_patch A interior S μ u (hS k hk) (fun r ↦ p (x r))
      h1 (hmuk.upper_le_mul_lower hSk k rfl hp) (fun r _ ↦ hu r) m
  · rw [bjkTildeAlpha_def, bjkRPlus_def, bjkRMinus_def]
    simp [hk]

/-- **Trilinearity preservation in 3D** (`q1Space3D` analogue of `Cor:BLP`). -/
theorem bjk_trilinearity_preserving (A : Matrix ι ι ℝ) (interior : Finset ι)
    (S : ι → Finset ι) (x : ι → EuclideanSpace ℝ (Fin 3)) (μ u : ι → ℝ)
    (hS : ∀ i ∈ interior, i ∉ S i)
    (hmu : ∀ i ∈ interior, SatisfiesTrilinearMuBound (S i) i x (μ i))
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hp : p ∈ q1Space3D) (hu : ∀ k, u k = p (x k)) :
    ∀ i j : ι, bjkStabCoeff A interior S μ u i j = 0 := by
  refine bjkStabCoeff_eq_zero_of_forall_tilde_one A interior S μ u fun k m ↦ ?_
  by_cases hk : k ∈ interior
  · exact bjkTildeAlpha_eq_one_of_eqOn_patch A interior S μ u (hS k hk) (fun r ↦ p (x r))
      (hmu k hk p hp) ((hmu k hk).upper_le_mul_lower hp) (fun r _ ↦ hu r) m
  · rw [bjkTildeAlpha_def, bjkRPlus_def, bjkRMinus_def]
    simp [hk]

end LimiterInactive

section L852Erratum

/-- **Erratum counterexample to local-only L852 prose**:
On a 4-node 1D mesh (`Fin 4`, `interior = {1, 2}`, stencils `S 1 = {0, 2}`, `S 2 = {1, 3}`,
coordinates `x_k = k`, `μ_i = 1`), with symmetric positive-entry matrix `A` (`A_{1,2} = 1`) and
nodal vector `u = ![0, 1, 2, 0]`:
- `μ_i = 1` satisfies `SatisfiesP1MuBound 1 (S i) i x (μ_i)` at every interior node `i ∈ {1, 2}`;
- `u` agrees with an affine function `p ∈ p1Space 1` on the closed patch `{0, 1, 2}` around
  node `1`, so `bjkTildeAlpha A interior S μ u 1 j = 1` for all `j`;
- yet because `u` is NOT affine on the neighboring interior patch `{1, 2, 3}` around node `2`,
  symmetrization forces `bjkAlpha A interior S μ u 1 2 = 0` and
  `bjkStabCoeff A interior S μ u 1 2 = -1 < 0` (`≠ 0`). -/
theorem l852_local_only_counterexample :
    ∃ (interior : Finset (Fin 4)) (S : Fin 4 → Finset (Fin 4))
      (x : Fin 4 → EuclideanSpace ℝ (Fin 1)) (A : Matrix (Fin 4) (Fin 4) ℝ)
      (μ u : Fin 4 → ℝ),
      (∀ i ∈ interior, i ∉ S i ∧ 0 < μ i ∧ SatisfiesP1MuBound 1 (S i) i x (μ i)) ∧
      (1 : Fin 4) ∈ interior ∧ (2 : Fin 4) ∈ S 1 ∧ (2 : Fin 4) ∈ interior ∧
      A 1 2 = 1 ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 ≤ ∑ j, A i j) ∧
      (∃ p ∈ p1Space 1, ∀ k ∈ insert (1 : Fin 4) (S 1), u k = p (x k)) ∧
      (∀ j : Fin 4, bjkTildeAlpha A interior S μ u 1 j = 1) ∧
      bjkStabCoeff A interior S μ u 1 2 < 0 := by
  let interior : Finset (Fin 4) := {1, 2}
  let S : Fin 4 → Finset (Fin 4) := ![{1}, {0, 2}, {1, 3}, {2}]
  let x : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun k ↦ WithLp.toLp 2 ![((k : ℕ) : ℝ)]
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![2, 1, 0, 0], ![1, 2, 1, 0], ![0, 1, 2, 1], ![0, 0, 1, 2]]
  let μ : Fin 4 → ℝ := fun _ ↦ 1
  let u : Fin 4 → ℝ := ![0, 1, 2, 0]
  have hx0 : ∀ k : Fin 4, x k 0 = (k : ℕ) := fun _ ↦ rfl
  have hS1_eq : S 1 = {0, 2} := rfl
  have hS2_eq : S 2 = {1, 3} := rfl
  have hmu_mid : ∀ (i a b : Fin 4), S i = {a, b} →
      ((a : ℕ) : ℝ) + 1 = i.1 → ((i : ℕ) : ℝ) + 1 = b.1 →
      SatisfiesP1MuBound 1 (S i) i x (μ i) := by
    intro i a b hSi ha hb p hp
    obtain ⟨c, g, hpeq⟩ := mem_p1Space_iff.mp hp
    have hval : ∀ k : Fin 4, p (x k) = c + g 0 * (k : ℕ) := fun k ↦ by
      rw [hpeq (x k), PiLp.inner_apply, Fin.sum_univ_one]
      simp [RCLike.inner_apply, hx0 k, mul_comm]
    have hva : p (x a) = p (x i) - g 0 := by rw [hval a, hval i, ← ha]; ring
    have hvb : p (x b) = p (x i) + g 0 := by rw [hval b, hval i, ← hb]; ring
    have hMa : p (x a) ≤ closedPatchMax (S i) i (fun j ↦ p (x j)) :=
      le_closedPatchMax_of_mem i (fun j ↦ p (x j)) (by simp [hSi])
    have hMb : p (x b) ≤ closedPatchMax (S i) i (fun j ↦ p (x j)) :=
      le_closedPatchMax_of_mem i (fun j ↦ p (x j)) (by simp [hSi])
    have hmin_ge : p (x i) - |g 0| ≤ closedPatchMin (S i) i (fun j ↦ p (x j)) := by
      rw [le_closedPatchMin_iff]
      refine ⟨by linarith [abs_nonneg (g 0)], fun k hk ↦ ?_⟩
      simp only [hSi, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> linarith [hva, hvb, le_abs_self (g 0), neg_abs_le (g 0)]
    have hmax_ge : p (x i) + |g 0| ≤ closedPatchMax (S i) i (fun j ↦ p (x j)) := by
      rcases le_total 0 (g 0) with hg | hg
      · rw [abs_of_nonneg hg]; linarith [hvb, hMb]
      · rw [abs_of_nonpos hg]; linarith [hva, hMa]
    simpa [μ] using show p (x i) - closedPatchMin (S i) i (fun j ↦ p (x j)) ≤
      1 * (closedPatchMax (S i) i (fun j ↦ p (x j)) - p (x i)) by linarith
  have hmu1 : SatisfiesP1MuBound 1 (S 1) 1 x (μ 1) :=
    hmu_mid 1 0 2 hS1_eq (by norm_num) (by norm_num)
  have hmu2 : SatisfiesP1MuBound 1 (S 2) 2 x (μ 2) :=
    hmu_mid 2 1 3 hS2_eq (by norm_num) (by norm_num)
  have hp_mem : p1Poly 1 0 (WithLp.toLp 2 ![1]) ∈ p1Space 1 :=
    p1Poly_mem_p1Space 1 0 (WithLp.toLp 2 ![1])
  have hu_patch1 : ∀ k ∈ insert (1 : Fin 4) (S 1),
      u k = p1Poly 1 0 (WithLp.toLp 2 ![1]) (x k) := by
    intro k hk
    rw [p1Poly_apply, zero_add, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [hS1_eq, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [u, hx0]
  have htilde1 : ∀ j : Fin 4, bjkTildeAlpha A interior S μ u 1 j = 1 :=
    bjkTildeAlpha_eq_one_of_eqOn_patch A interior S μ u (by decide)
      (fun r ↦ p1Poly 1 0 (WithLp.toLp 2 ![1]) (x r))
      (hmu1 _ hp_mem) (hmu1.upper_le_mul_lower hp_mem) hu_patch1
  have hmod_eq : bjkModMatrix A interior = A := by
    ext r c
    rw [bjkModMatrix_apply]
    split_ifs with h
    · exfalso; fin_cases c <;> fin_cases r <;> simp [A] at h <;> linarith [h.2.2]
    · rfl
  have hd12 : bjkDiffusion A interior 1 2 = -1 := by
    rw [bjkDiffusion_of_ne A interior (by decide), hmod_eq]; norm_num [A]
  have hd21 : bjkDiffusion A interior 2 1 = -1 := by rw [bjkDiffusion_symm, hd12]
  have hd23 : bjkDiffusion A interior 2 3 = -1 := by
    rw [bjkDiffusion_of_ne A interior (by decide), hmod_eq]; norm_num [A]
  have hf21 : bjkFlux A interior u 2 1 = 1 := by rw [bjkFlux_def, hd21]; norm_num [u]
  have hf23 : bjkFlux A interior u 2 3 = 2 := by rw [bjkFlux_def, hd23]; norm_num [u]
  have hP2 : bjkPPlus A interior S u 2 = 3 := by
    rw [bjkPPlus_def, hS2_eq, Finset.sum_pair (by decide), hf21, hf23]; norm_num
  have hmax2 : closedPatchMax (S 2) 2 u = 2 := by
    refine le_antisymm ((closedPatchMax_le_iff _ _).mpr ⟨by norm_num [u], fun j hj ↦ ?_⟩)
      (by simpa [u] using self_le_closedPatchMax (S 2) 2 u)
    simp only [hS2_eq, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [u]
  have hQ2 : bjkQPlus A interior S u 2 = 0 := by rw [bjkQPlus_def]; norm_num [u, hmax2]
  have htilde21 : bjkTildeAlpha A interior S μ u 2 1 = 0 := by
    rw [bjkTildeAlpha_def]; split_ifs
    · rw [bjkRPlus_def]; split_ifs with hr
      · rw [hQ2, mul_zero, zero_div]; norm_num
      · exact absurd ⟨by decide, by linarith [hP2]⟩ hr
    · linarith [hf21]
    · linarith [hf21]
  have hstab12 : bjkStabCoeff A interior S μ u 1 2 = -1 := by
    rw [bjkStabCoeff_of_ne A interior S μ u (by decide), bjkAlpha_def, htilde1 2, htilde21, hd12]
    norm_num
  refine ⟨interior, S, x, A, μ, u, ?_, by decide, by decide, by decide, ?_, ?_, ?_,
    ⟨_, hp_mem, hu_patch1⟩, htilde1, by linarith [hstab12]⟩
  · intro i hi
    rcases (by simpa [interior] using hi : i = 1 ∨ i = 2) with rfl | rfl
    · exact ⟨by decide, by norm_num [μ], hmu1⟩
    · exact ⟨by decide, by norm_num [μ], hmu2⟩
  · simp [A]
  · intro i; fin_cases i <;> simp [A]
  · intro i; fin_cases i <;> simp [A, Fin.sum_univ_four] <;> norm_num

end L852Erratum

end LinearityAndBilinearityPreservation

end Papers.arxiv_2609_16830

end
