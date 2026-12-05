module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2608_25991.Defs
public import Papers.arxiv_2608_25991.FlowAndSelfSimilarity
public import Papers.arxiv_2608_25991.VariationalFoundation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Mixed-Hardening J2 Tensorial Plasticity and Non-Associated Extension

Formalization of Section 3.5 of Huilong Ren (`arXiv:2608.25991v1`)
under standard Lean axioms: mixed-hardening $J_2$ constitutive forces and gradients, compactness
and support function of the deviatoric unit ball, Prandtl--Reuss normal uniqueness and gradient
normality, continuum first variation, KKT complementarity, isotropic active consistency, and the
volumetric non-associated extension.

## Main declarations

- `Papers.arxiv_2608_25991.j2Backstress`,
  `Papers.arxiv_2608_25991.j2RelativeForce`,
  `Papers.arxiv_2608_25991.j2IsotropicResistance`,
  `Papers.arxiv_2608_25991.j2FullRelativeForce`,
  `Papers.arxiv_2608_25991.hasGradientAt_j2MixedEnergyDensity_strain`,
  `Papers.arxiv_2608_25991.hasGradientAt_j2MixedEnergyDensity_plastic`,
  `Papers.arxiv_2608_25991.hasDerivAt_j2MixedEnergyDensity_variation`: $J_2$ mixed-hardening
  constitutive forces and directional energy variations.
- `Papers.arxiv_2608_25991.isCompact_vonMisesUnitSet`,
  `Papers.arxiv_2608_25991.plasticSupportFun_vonMisesUnitSet`,
  `Papers.arxiv_2608_25991.eq_vonMisesNormal_of_mem_vonMisesUnitSet`,
  `Papers.arxiv_2608_25991.hasGradientAt_vonMisesStress`,
  `Papers.arxiv_2608_25991.hasGradientAt_plasticSupportFun_vonMisesUnitSet`: deviatoric unit
  ball compactness, support function, Prandtl--Reuss direction uniqueness, and normality.
- `Papers.arxiv_2608_25991.hasDerivAt_j2MixedFunctional_along_normal`,
  `Papers.arxiv_2608_25991.j2_isotropic_kkt_active_iff`,
  `Papers.arxiv_2608_25991.j2_isotropic_kkt_unloading_iff`,
  `Papers.arxiv_2608_25991.j2NonAssocGenerator`,
  `Papers.arxiv_2608_25991.j2NonAssocTangent`,
  `Papers.arxiv_2608_25991.j2NonAssocYield`,
  `Papers.arxiv_2608_25991.j2NonAssoc_nonparallel`,
  `Papers.arxiv_2608_25991.j2_mixed_and_nonassoc_witness_fin_three`: continuum first variation,
  isotropic KKT branching, volumetric non-associated extension, and `Fin 3` witness.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, §3.5, lines 1359--1590):
  `\label{sec:ss_example}` through `\label{eq:ss_constitutive_pair}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open MeasureTheory Matrix Elasticity

section FrobSum
open scoped Matrix.Norms.Frobenius InnerProductSpace
private lemma quadraticTensorEnergy_eq_sum {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (X : Matrix ι ι ℝ) :
    quadraticTensorEnergy C X =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, X i j * ∑ k : ι, ∑ l : ι, C i j k l * X k l := by
  rw [quadraticTensorEnergy_apply, frobenius_real_inner_eq_sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [applyMatrix_apply]
private lemma frob_inner_self_eq_sum {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) :
    ⟪X, X⟫_ℝ = ∑ i : ι, ∑ j : ι, X i j * X i j := frobenius_real_inner_eq_sum_mul X X
end FrobSum

section PiDiff
open scoped Topology
private noncomputable def matToPiCLM (ι : Type*) : Matrix ι ι ℝ →L[ℝ] (ι × ι → ℝ) where
  toFun A p := A p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun p ↦
    (continuous_apply p.2).comp (continuous_apply (ι := ι) (A := fun _ ↦ ι → ℝ) p.1)
private lemma differentiableAt_comp_matToPi {ι : Type*}
    {g : (ι × ι → ℝ) → ℝ} {A : Matrix ι ι ℝ} (hg : DifferentiableAt ℝ g (matToPiCLM ι A)) :
    DifferentiableAt ℝ (fun X ↦ g (matToPiCLM ι X)) A := by
  obtain ⟨g', hg'⟩ := hg
  refine ⟨g' ∘L matToPiCLM ι, hasFDerivAt_iff_isLittleOTVS.mpr ?_⟩
  have h1 := hg'.isLittleOTVS.comp_tendsto (matToPiCLM ι).continuous.continuousAt
  have h2 : (fun x' ↦ matToPiCLM ι (x' - A)) =O[ℝ; 𝓝 A] fun x' ↦ x' - A :=
    (matToPiCLM ι).isBigOTVS_comp
  refine (h1.trans_isBigOTVS h2).congr_left fun x' ↦ ?_
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub]
private lemma differentiableAt_quadraticTensorEnergy_pi {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (A : Matrix ι ι ℝ) :
    DifferentiableAt ℝ (quadraticTensorEnergy C) A := by
  let g : (ι × ι → ℝ) → ℝ := fun v ↦
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, v (i, j) * ∑ k : ι, ∑ l : ι, C i j k l * v (k, l)
  rw [show quadraticTensorEnergy C = fun X ↦ g (matToPiCLM ι X) from
    funext (quadraticTensorEnergy_eq_sum C)]
  refine differentiableAt_comp_matToPi (DifferentiableAt.const_mul ?_ _)
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (i, j)).differentiableAt.mul
      (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (k, l)).differentiableAt.const_mul _)
private lemma differentiableAt_j2KinematicSum_pi {ι : Type*} [Fintype ι]
    (Ck : ℝ) (A : Matrix ι ι ℝ) :
    DifferentiableAt ℝ (fun X : Matrix ι ι ℝ ↦
      (1 / 3 : ℝ) * Ck * ∑ i : ι, ∑ j : ι, X i j * X i j) A := by
  let g : (ι × ι → ℝ) → ℝ := fun v ↦ (1 / 3 : ℝ) * Ck * ∑ i : ι, ∑ j : ι, v (i, j) * v (i, j)
  change DifferentiableAt ℝ (fun X ↦ g (matToPiCLM ι X)) A
  refine differentiableAt_comp_matToPi (DifferentiableAt.const_mul ?_ _)
  exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (i, j)).differentiableAt.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (i, j)).differentiableAt
private lemma hasDerivAt_affine_pi {ι : Type*} (A B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ A + t • B) B 0 := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  refine (((0 : ℝ →L[ℝ] Matrix ι ι ℝ).hasFDerivAt (x := (0 : ℝ))).isLittleOTVS).congr_left
    fun t' ↦ ?_
  simp
end PiDiff

open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

private lemma inner_smul_left_frob {ι : Type*} [Fintype ι] (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
private lemma inner_smul_right_frob {ι : Type*} [Fintype ι] (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, inner_smul_left_frob, real_inner_comm]
private lemma norm_smul_frob {ι : Type*} [Fintype ι] (a : ℝ) (A : Matrix ι ι ℝ) :
    ‖a • A‖ = |a| * ‖A‖ := by
  have hsq : ‖a • A‖ ^ 2 = (|a| * ‖A‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_left_frob, inner_smul_right_frob,
      real_inner_self_eq_norm_sq, mul_pow, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hsq
private lemma inner_deviatoric_eq_of_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) {N : Matrix ι ι ℝ} (hN : N.trace = 0) :
    ⟪deviatoric A, N⟫_ℝ = ⟪A, N⟫_ℝ := by
  have hdev := deviatoric_eq_self_iff.mpr hN
  conv_lhs => rw [← hdev]; rw [← frobenius_inner_deviatoric_right, hdev]
private lemma hasDerivAt_affine_real (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
private lemma hasDerivAt_quad_zero_real (K : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 * K) 0 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const K
private lemma isLittleO_quad_frob {ι : Type*} [Fintype ι] (q : Matrix ι ι ℝ → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hq : ∀ H, |q H| ≤ K * ‖H‖ ^ 2) (ξ : Matrix ι ι ℝ) :
    (fun x' ↦ q (x' - ξ)) =o[𝓝 ξ] fun x' ↦ x' - ξ := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds ξ (div_pos hc (add_pos_of_nonneg_of_pos hK zero_lt_one))]
    with x' hx'
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  have h1 : ‖q (x' - ξ)‖ ≤ (K * ‖x' - ξ‖) * ‖x' - ξ‖ := by
    simpa only [Real.norm_eq_abs, sq, mul_assoc] using hq (x' - ξ)
  have h2 : K * ‖x' - ξ‖ ≤ c := by
    nlinarith [(lt_div_iff₀ (add_pos_of_nonneg_of_pos hK zero_lt_one)).mp hx',
      norm_nonneg (x' - ξ)]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
private lemma tensor_quad_bound {ι : Type*} [Fintype ι] (C : FourthOrderTensor ι)
    (H : Matrix ι ι ℝ) :
    |⟪H, applyMatrix C H⟫_ℝ| ≤ (∑ i, ∑ j, ∑ k, ∑ l, |C i j k l|) * ‖H‖ ^ 2 := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [applyMatrix_apply, Finset.mul_sum, Finset.sum_mul, sq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have h1 : |H i j| ≤ ‖H‖ := by simpa [Real.norm_eq_abs] using norm_apply_le_frobenius_norm H i j
  have h2 : |H k l| ≤ ‖H‖ := by simpa [Real.norm_eq_abs] using norm_apply_le_frobenius_norm H k l
  calc |H i j| * (|C i j k l| * |H k l|) ≤ ‖H‖ * (|C i j k l| * ‖H‖) := by gcongr
    _ = |C i j k l| * (‖H‖ * ‖H‖) := by ring
private lemma hasGradientAt_congr_grad {ι : Type*} [Fintype ι] {f : Matrix ι ι ℝ → ℝ}
    {g₁ g₂ x : Matrix ι ι ℝ} (h : HasGradientAt f g₁ x) (heq : g₁ = g₂) :
    HasGradientAt f g₂ x := heq ▸ h
private lemma hasGradientAt_add_frob {ι : Type*} [Fintype ι]
    {f₁ f₂ : Matrix ι ι ℝ → ℝ} {g₁ g₂ x : Matrix ι ι ℝ}
    (hf₁ : HasGradientAt f₁ g₁ x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_isLittleO] at hf₁ hf₂ ⊢
  convert hf₁.add hf₂ using 1; ext y; simp only [inner_add_left]; ring
private lemma hasGradientAt_sub_const_frob {ι : Type*} [Fintype ι]
    {f : Matrix ι ι ℝ → ℝ} {g x : Matrix ι ι ℝ} (c : ℝ) (hf : HasGradientAt f g x) :
    HasGradientAt (fun y ↦ f y - c) g x := by
  rw [hasGradientAt_iff_isLittleO] at hf ⊢; simpa only [sub_sub_sub_cancel_right] using hf
private lemma hasDerivAt_comp_line_frob {ι : Type*} [Fintype ι]
    {f : Matrix ι ι ℝ → ℝ} {g x v : Matrix ι ι ℝ} (hf : HasGradientAt f g x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪g, v⟫_ℝ 0 := by
  have hcomp : ((fun x' ↦ f x' - f x - ⟪g, x' - x⟫_ℝ) ∘ fun t ↦ x + t • v) =o[𝓝 (0 : ℝ)]
      fun t ↦ t - 0 := by
    refine ((hasGradientAt_iff_isLittleO.mp hf).comp_tendsto ?_).trans_isBigO ?_
    · rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by positivity : 0 < ‖v‖ + 1))]
        with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul_frob]
      nlinarith [(lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht, norm_nonneg v]
    · refine Asymptotics.IsBigO.of_bound ‖v‖ (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_def]
      rw [add_sub_cancel_left, norm_smul_frob, sub_zero, Real.norm_eq_abs, mul_comm]
  rw [hasDerivAt_iff_isLittleO]
  refine hcomp.congr_left fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [add_sub_cancel_left, inner_smul_right_frob, sub_zero, smul_eq_mul, zero_smul, add_zero]

/-! ### 1. Functional and Constitutive Forces -/

section ConstitutiveForces

/-- Prager kinematic backstress $\beta = \frac{2}{3} C_k \varepsilon^p$. -/
noncomputable def j2Backstress {ι : Type*} (Ck : ℝ) (εp : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((2 / 3 : ℝ) * Ck) • εp
theorem j2Backstress_def {ι : Type*} (Ck : ℝ) :
    (j2Backstress Ck : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun εp ↦ ((2 / 3 : ℝ) * Ck) • εp := by rfl
@[simp, grind =] theorem j2Backstress_apply {ι : Type*} (Ck : ℝ) (εp : Matrix ι ι ℝ) :
    j2Backstress Ck εp = ((2 / 3 : ℝ) * Ck) • εp := by rfl
/-- Trace of the Prager kinematic backstress $\beta = \frac{2}{3} C_k \varepsilon^p$. -/
theorem trace_j2Backstress {ι : Type*} [Fintype ι] (Ck : ℝ) (εp : Matrix ι ι ℝ) :
    (j2Backstress Ck εp).trace = ((2 / 3 : ℝ) * Ck) * εp.trace := by
  rw [j2Backstress_apply, trace_smul, smul_eq_mul]

/-- Relative deviatoric driving stress $\xi = \mathrm{dev}\,\sigma - \frac{2}{3} C_k \varepsilon^p$.
-/
noncomputable def j2RelativeForce {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ εp : Matrix ι ι ℝ) (Ck : ℝ) : Matrix ι ι ℝ := deviatoric σ - j2Backstress Ck εp
theorem j2RelativeForce_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (j2RelativeForce : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ → Matrix ι ι ℝ) =
      fun σ εp Ck ↦ deviatoric σ - j2Backstress Ck εp := by rfl
@[simp, grind =] theorem j2RelativeForce_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ εp : Matrix ι ι ℝ) (Ck : ℝ) :
    j2RelativeForce σ εp Ck = deviatoric σ - j2Backstress Ck εp := by rfl
/-- When $\mathrm{tr}\,\varepsilon^p = 0$, the relative deviatoric force $\xi$ is trace-free. -/
theorem trace_j2RelativeForce {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : Matrix ι ι ℝ) {εp : Matrix ι ι ℝ} (Ck : ℝ) (hεp : εp.trace = 0) :
    (j2RelativeForce σ εp Ck).trace = 0 := by
  rw [j2RelativeForce_apply, trace_sub, trace_deviatoric, trace_j2Backstress, hεp, mul_zero,
    sub_zero]

/-- Linear isotropic hardening resistance $R = \sigma_y + H_i p$. -/
def j2IsotropicResistance (σy Hi p : ℝ) : ℝ := σy + Hi * p
theorem j2IsotropicResistance_def : j2IsotropicResistance = fun σy Hi p ↦ σy + Hi * p := by rfl
@[simp, grind =] theorem j2IsotropicResistance_apply (σy Hi p : ℝ) :
    j2IsotropicResistance σy Hi p = σy + Hi * p := by rfl

/-- Full (non-deviatoric) relative force $\eta = \sigma - \frac{2}{3} C_k \varepsilon^p$. -/
noncomputable def j2FullRelativeForce {ι : Type*} (σ εp : Matrix ι ι ℝ) (Ck : ℝ) :
    Matrix ι ι ℝ := σ - j2Backstress Ck εp
theorem j2FullRelativeForce_def {ι : Type*} :
    (j2FullRelativeForce : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ → Matrix ι ι ℝ) =
      fun σ εp Ck ↦ σ - j2Backstress Ck εp := by rfl
@[simp, grind =] theorem j2FullRelativeForce_apply {ι : Type*} (σ εp : Matrix ι ι ℝ) (Ck : ℝ) :
    j2FullRelativeForce σ εp Ck = σ - j2Backstress Ck εp := by rfl
/-- When $\mathrm{tr}\,\varepsilon^p = 0$, $\mathrm{dev}(\sigma - \beta) = \mathrm{dev}\,\sigma -
\beta$ and $\mathrm{tr}(\sigma - \beta) = \mathrm{tr}\,\sigma$. -/
theorem deviatoric_and_trace_j2FullRelativeForce {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (σ : Matrix ι ι ℝ) {εp : Matrix ι ι ℝ} (Ck : ℝ) (hεp : εp.trace = 0) :
    deviatoric (j2FullRelativeForce σ εp Ck) = j2RelativeForce σ εp Ck ∧
      (j2FullRelativeForce σ εp Ck).trace = σ.trace := by
  have hβtr : (j2Backstress Ck εp).trace = 0 := by rw [trace_j2Backstress, hεp, mul_zero]
  exact ⟨by rw [j2FullRelativeForce_apply, deviatoric_sub, deviatoric_eq_self_iff.mpr hβtr,
    j2RelativeForce_apply], by rw [j2FullRelativeForce_apply, trace_sub, hβtr, sub_zero]⟩

/-- Frobenius gradient of the Prager kinematic storage term
$A \mapsto \frac{1}{3} C_k \langle A, A \rangle_{\mathrm{F}}$. -/
theorem hasGradientAt_j2KinematicEnergy {ι : Type*} [Fintype ι] (Ck : ℝ) (εp : Matrix ι ι ℝ) :
    HasGradientAt (fun A : Matrix ι ι ℝ ↦ (1 / 3 : ℝ) * Ck * ⟪A, A⟫_ℝ)
      (j2Backstress Ck εp) εp := by
  rw [hasGradientAt_iff_isLittleO]
  have hrem : (fun x' : Matrix ι ι ℝ ↦ (1 / 3 : ℝ) * Ck * ⟪x', x'⟫_ℝ -
      (1 / 3 : ℝ) * Ck * ⟪εp, εp⟫_ℝ - ⟪j2Backstress Ck εp, x' - εp⟫_ℝ) =
      fun x' ↦ (1 / 3 : ℝ) * Ck * ‖x' - εp‖ ^ 2 := by
    ext x'
    have hkin : ⟪x', x'⟫_ℝ = ‖x' - εp‖ ^ 2 + 2 * ⟪εp, x' - εp⟫_ℝ + ⟪εp, εp⟫_ℝ := by
      conv_lhs => rw [← sub_add_cancel x' εp]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (x' - εp) εp,
        ← real_inner_self_eq_norm_sq]; ring
    rw [hkin, j2Backstress_apply, inner_smul_left_frob]; ring
  rw [hrem]
  exact isLittleO_quad_frob (fun H ↦ (1 / 3 : ℝ) * Ck * ‖H‖ ^ 2) |(1 / 3 : ℝ) * Ck|
    (abs_nonneg _) (fun H ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖H‖)]) εp

/-- Derivative of the linear isotropic hardening energy term
$r \mapsto \sigma_y r + \frac{1}{2} H_i r^2$. -/
theorem hasDerivAt_j2IsotropicEnergy (σy Hi p : ℝ) :
    HasDerivAt (fun r : ℝ ↦ σy * r + (1 / 2 : ℝ) * Hi * r ^ 2)
      (j2IsotropicResistance σy Hi p) p := by
  rw [j2IsotropicResistance_apply]
  simpa only [linearIsoResistanceDensity_def] using hasDerivAt_linearIsoResistanceDensity σy Hi p

private lemma j2Mixed_quad_rem {ι : Type*} [Fintype ι] {C : FourthOrderTensor ι}
    (hC : HasMajorSymm C) (Ck σy Hi : ℝ) (ε εp p x' y' r' : _) :
    j2MixedEnergyDensity C Ck σy Hi x' y' r' - j2MixedEnergyDensity C Ck σy Hi ε εp p -
        (⟪applyMatrix C (ε - εp), x' - ε⟫_ℝ - ⟪applyMatrix C (ε - εp), y' - εp⟫_ℝ +
          ⟪j2Backstress Ck εp, y' - εp⟫_ℝ + j2IsotropicResistance σy Hi p * (r' - p)) =
      (1 / 2 : ℝ) * ⟪(x' - ε) - (y' - εp), applyMatrix C ((x' - ε) - (y' - εp))⟫_ℝ +
        (1 / 3 : ℝ) * Ck * ‖y' - εp‖ ^ 2 + (1 / 2 : ℝ) * Hi * (r' - p) ^ 2 := by
  have hx_el : ⟪x' - y', applyMatrix C (x' - y')⟫_ℝ =
      ⟪(x' - ε) - (y' - εp), applyMatrix C ((x' - ε) - (y' - εp))⟫_ℝ +
        2 * ⟪applyMatrix C (ε - εp), (x' - ε) - (y' - εp)⟫_ℝ +
        ⟪ε - εp, applyMatrix C (ε - εp)⟫_ℝ := by
    rw [show x' - y' = ((x' - ε) - (y' - εp)) + (ε - εp) by abel, applyMatrix_add_right,
      inner_add_left, inner_add_right, inner_add_right,
      frobenius_inner_applyMatrix_of_hasMajorSymm hC (ε - εp) ((x' - ε) - (y' - εp)),
      real_inner_comm (applyMatrix C (ε - εp)) ((x' - ε) - (y' - εp))]; ring
  have hy_kin : ⟪y', y'⟫_ℝ = ‖y' - εp‖ ^ 2 + 2 * ⟪εp, y' - εp⟫_ℝ + ⟪εp, εp⟫_ℝ := by
    conv_lhs => rw [← sub_add_cancel y' εp]
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (y' - εp) εp,
      ← real_inner_self_eq_norm_sq]; ring
  simp only [j2MixedEnergyDensity_apply, j2Backstress_apply, j2IsotropicResistance_apply,
    hx_el, hy_kin, inner_sub_right, inner_smul_left_frob]; ring

/-- Partial Frobenius gradient of `j2MixedEnergyDensity` wrt total strain $\varepsilon$. -/
theorem hasGradientAt_j2MixedEnergyDensity_strain {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (Ck σy Hi : ℝ) (ε εp : Matrix ι ι ℝ) (p : ℝ) :
    HasGradientAt (fun A ↦ j2MixedEnergyDensity C Ck σy Hi A εp p) (applyMatrix C (ε - εp)) ε := by
  rw [hasGradientAt_iff_isLittleO]
  rw [show (fun x' ↦ j2MixedEnergyDensity C Ck σy Hi x' εp p -
      j2MixedEnergyDensity C Ck σy Hi ε εp p - ⟪applyMatrix C (ε - εp), x' - ε⟫_ℝ) =
      fun x' ↦ (1 / 2 : ℝ) * ⟪x' - ε, applyMatrix C (x' - ε)⟫_ℝ from funext fun x' ↦ by
    have h := j2Mixed_quad_rem hC Ck σy Hi ε εp p x' εp p
    simp only [sub_self, sub_zero, inner_zero_right, mul_zero, add_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h; exact h]
  exact isLittleO_quad_frob (fun H ↦ (1 / 2 : ℝ) * ⟪H, applyMatrix C H⟫_ℝ)
    ((1 / 2 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l, |C i j k l|) (by positivity)
    (fun H ↦ by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith [tensor_quad_bound C H]) ε

/-- Partial Frobenius gradient of `j2MixedEnergyDensity` wrt plastic strain $\varepsilon^p$. -/
theorem hasGradientAt_j2MixedEnergyDensity_plastic {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (Ck σy Hi : ℝ) (ε εp : Matrix ι ι ℝ) (p : ℝ) :
    HasGradientAt (fun A ↦ j2MixedEnergyDensity C Ck σy Hi ε A p)
      (-applyMatrix C (ε - εp) + j2Backstress Ck εp) εp := by
  rw [hasGradientAt_iff_isLittleO]
  rw [show (fun y' ↦ j2MixedEnergyDensity C Ck σy Hi ε y' p -
      j2MixedEnergyDensity C Ck σy Hi ε εp p -
        ⟪-applyMatrix C (ε - εp) + j2Backstress Ck εp, y' - εp⟫_ℝ) =
      fun y' ↦ (1 / 2 : ℝ) * ⟪-(y' - εp), applyMatrix C (-(y' - εp))⟫_ℝ +
        (1 / 3 : ℝ) * Ck * ‖y' - εp‖ ^ 2 from funext fun y' ↦ by
    have h := j2Mixed_quad_rem hC Ck σy Hi ε εp p ε y' p
    rw [inner_add_left, inner_neg_left]
    simp only [sub_self, inner_zero_right, zero_sub, mul_zero, add_zero] at h ⊢; linarith]
  refine isLittleO_quad_frob
    (fun H ↦ (1 / 2 : ℝ) * ⟪-H, applyMatrix C (-H)⟫_ℝ + (1 / 3 : ℝ) * Ck * ‖H‖ ^ 2)
    ((1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l, |C i j k l|) + |(1 / 3 : ℝ) * Ck|)
    (by positivity) (fun H ↦ ?_) εp
  have ht := tensor_quad_bound C (-H); rw [norm_neg] at ht
  calc |(1 / 2 : ℝ) * ⟪-H, applyMatrix C (-H)⟫_ℝ + (1 / 3 : ℝ) * Ck * ‖H‖ ^ 2|
      ≤ (1 / 2 : ℝ) * |⟪-H, applyMatrix C (-H)⟫_ℝ| + |(1 / 3 : ℝ) * Ck| * ‖H‖ ^ 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
          abs_of_nonneg (sq_nonneg ‖H‖)]
    _ ≤ _ := by linarith

/-- Partial derivative of `j2MixedEnergyDensity` wrt accumulated plastic activity $p$. -/
theorem hasDerivAt_j2MixedEnergyDensity_activity {ι : Type*} [Fintype ι]
    (C : FourthOrderTensor ι) (Ck σy Hi : ℝ) (ε εp : Matrix ι ι ℝ) (p : ℝ) :
    HasDerivAt (fun r ↦ j2MixedEnergyDensity C Ck σy Hi ε εp r)
      (j2IsotropicResistance σy Hi p) p := by
  rw [show (fun r : ℝ ↦ j2MixedEnergyDensity C Ck σy Hi ε εp r) =
      fun r ↦ (1 / 2 : ℝ) * ⟪ε - εp, applyMatrix C (ε - εp)⟫_ℝ +
        (1 / 3 : ℝ) * Ck * ⟪εp, εp⟫_ℝ + (σy * r + (1 / 2 : ℝ) * Hi * r ^ 2) from
    funext fun r ↦ by simp only [j2MixedEnergyDensity_apply]; ring]
  exact (hasDerivAt_j2IsotropicEnergy σy Hi p).const_add _

/-- Combined directional first variation of `j2MixedEnergyDensity` wrt
$(\varepsilon, \varepsilon^p, p)$ along $(\delta\varepsilon, \delta\varepsilon^p, \delta p)$. -/
theorem hasDerivAt_j2MixedEnergyDensity_variation {ι : Type*} [Fintype ι]
    {C : FourthOrderTensor ι} (hC : HasMajorSymm C) (Ck σy Hi : ℝ)
    (ε εp δε δεp : Matrix ι ι ℝ) (p δp : ℝ) :
    let σ := applyMatrix C (ε - εp)
    let β := j2Backstress Ck εp
    let R := j2IsotropicResistance σy Hi p
    HasDerivAt
      (fun s : ℝ ↦ j2MixedEnergyDensity C Ck σy Hi (ε + s • δε) (εp + s • δεp) (p + s * δp))
      (⟪σ, δε⟫_ℝ - ⟪σ, δεp⟫_ℝ + ⟪β, δεp⟫_ℝ + R * δp) 0 := by
  intro σ β R
  simp_rw [fun s : ℝ ↦ show j2MixedEnergyDensity C Ck σy Hi (ε + s • δε) (εp + s • δεp)
      (p + s * δp) = j2MixedEnergyDensity C Ck σy Hi ε εp p +
      s * (⟪σ, δε⟫_ℝ - ⟪σ, δεp⟫_ℝ + ⟪β, δεp⟫_ℝ + R * δp) +
      s ^ 2 * ((1 / 2 : ℝ) * ⟪δε - δεp, applyMatrix C (δε - δεp)⟫_ℝ +
        (1 / 3 : ℝ) * Ck * ⟪δεp, δεp⟫_ℝ + (1 / 2 : ℝ) * Hi * δp ^ 2) from by
    have h := j2Mixed_quad_rem hC Ck σy Hi ε εp p (ε + s • δε) (εp + s • δεp) (p + s * δp)
    simp only [add_sub_cancel_left] at h
    rw [inner_smul_right_frob, inner_smul_right_frob, inner_smul_right_frob, ← smul_sub,
      applyMatrix_smul_right, inner_smul_left_frob, inner_smul_right_frob, norm_smul_frob,
      mul_pow, sq_abs, ← real_inner_self_eq_norm_sq] at h; linarith]
  simpa only [add_zero] using (hasDerivAt_affine_real _ _).fun_add (hasDerivAt_quad_zero_real _)

end ConstitutiveForces

/-! ### 2. $J_2$ Unit Set, Support Function, and Prandtl--Reuss Normal -/

section VonMisesSupport

/-- The zero tensor belongs to `vonMisesUnitSet ι`. -/
theorem zero_mem_vonMisesUnitSet (ι : Type*) [Fintype ι] :
    (0 : Matrix ι ι ℝ) ∈ vonMisesUnitSet ι := by rw [mem_vonMisesUnitSet_iff]; simp

/-- Frobenius-norm characterization of `vonMisesUnitSet ι`: $\mathrm{tr}\,N = 0$ and
$\|N\|_{\mathrm{F}} \le \sqrt{3 / 2}$. -/
theorem mem_vonMisesUnitSet_iff_norm_le {ι : Type*} [Fintype ι] {N : Matrix ι ι ℝ} :
    N ∈ vonMisesUnitSet ι ↔ N.trace = 0 ∧ ‖N‖ ≤ Real.sqrt (3 / 2) := by
  rw [mem_vonMisesUnitSet_iff, real_inner_self_eq_norm_sq]
  refine and_congr_right fun _ ↦ ?_; rw [Real.sqrt_le_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ (sq_le_sq₀ (norm_nonneg N) (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt (by norm_num)]; linarith),
    fun hnorm ↦ ⟨by norm_num, ?_⟩⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg N) hnorm 2
  rw [Real.sq_sqrt (by norm_num)] at hsq; linarith

private lemma vonMisesUnitSet_eq_inter_closedBall (ι : Type*) [Fintype ι] :
    vonMisesUnitSet ι = {N : Matrix ι ι ℝ | N.trace = 0} ∩
      Metric.closedBall (0 : Matrix ι ι ℝ) (Real.sqrt (3 / 2)) := by
  ext N; rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  exact mem_vonMisesUnitSet_iff_norm_le

/-- Convexity of `vonMisesUnitSet ι`. -/
theorem convex_vonMisesUnitSet (ι : Type*) [Fintype ι] : Convex ℝ (vonMisesUnitSet ι) := by
  rw [vonMisesUnitSet_eq_inter_closedBall]
  refine Convex.inter ?_ (convex_closedBall 0 (Real.sqrt (3 / 2)))
  intro x hx y hy a b _ _ _
  simp only [Set.mem_ofPred_eq, trace_add, trace_smul, smul_eq_mul] at hx hy ⊢
  rw [hx, hy, mul_zero, mul_zero, add_zero]

/-- Boundedness of `vonMisesUnitSet ι` in the Frobenius norm. -/
theorem isBounded_vonMisesUnitSet (ι : Type*) [Fintype ι] :
    Bornology.IsBounded (vonMisesUnitSet ι) := by
  rw [vonMisesUnitSet_eq_inter_closedBall]
  exact Metric.isBounded_closedBall.subset Set.inter_subset_right

/-- Closedness of `vonMisesUnitSet ι` in the Frobenius topology. -/
theorem isClosed_vonMisesUnitSet (ι : Type*) [Fintype ι] : IsClosed (vonMisesUnitSet ι) := by
  rw [vonMisesUnitSet_eq_inter_closedBall]
  have htr : Continuous (fun N : Matrix ι ι ℝ ↦ N.trace) := by
    refine continuous_iff_continuousAt.mpr fun N₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    have hd : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
    refine ⟨ε / ((Fintype.card ι : ℝ) + 1), div_pos hε hd, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, ← Matrix.trace_sub, Matrix.trace]
    calc |∑ i : ι, (N - N₀) i i| ≤ ∑ i : ι, |(N - N₀) i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ‖N - N₀‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using norm_apply_le_frobenius_norm (N - N₀) i i
      _ = (Fintype.card ι : ℝ) * dist N N₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dist_eq_norm]
      _ < ε := by
          have h1 : (Fintype.card ι : ℝ) * dist N N₀ <
              ((Fintype.card ι : ℝ) + 1) * (ε / ((Fintype.card ι : ℝ) + 1)) := by
            nlinarith [dist_nonneg (x := N) (y := N₀)]
          rwa [mul_div_cancel₀ _ hd.ne'] at h1
  exact (isClosed_eq htr continuous_const).inter Metric.isClosed_closedBall

/-- Compactness of `vonMisesUnitSet ι` in the finite-dimensional Frobenius matrix space. -/
theorem isCompact_vonMisesUnitSet (ι : Type*) [Fintype ι] : IsCompact (vonMisesUnitSet ι) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_vonMisesUnitSet ι) (isBounded_vonMisesUnitSet ι)

/-- Trace of the Prandtl--Reuss direction `vonMisesNormal ξ`. -/
theorem trace_vonMisesNormal {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) :
    (vonMisesNormal ξ).trace = ((3 / 2 : ℝ) / vonMisesStress ξ) * ξ.trace := by
  rw [vonMisesNormal_apply, trace_smul, smul_eq_mul]

/-- Symmetry preservation for `vonMisesNormal ξ`. -/
theorem isSymm_vonMisesNormal {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ} (hξ : ξ.IsSymm) :
    (vonMisesNormal ξ).IsSymm := by rw [vonMisesNormal_apply]; exact hξ.smul _

/-- Exact Frobenius pairing $\langle \xi, N(\xi) \rangle_{\mathrm{F}} = q(\xi)$. -/
theorem inner_self_vonMisesNormal {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) :
    ⟪ξ, vonMisesNormal ξ⟫_ℝ = vonMisesStress ξ := by
  rw [vonMisesNormal_apply, inner_smul_right_frob]
  have hnn : 0 ≤ (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ := mul_nonneg (by norm_num) real_inner_self_nonneg
  by_cases hq : vonMisesStress ξ = 0
  · have hsq : (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ = 0 := by
      rwa [vonMisesStress_apply, Real.sqrt_eq_zero hnn] at hq
    have hxx : ⟪ξ, ξ⟫_ℝ = 0 := by linarith
    rw [hq, hxx, mul_zero]
  · have hsq : vonMisesStress ξ ^ 2 = (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ := by
      rw [vonMisesStress_apply, Real.sq_sqrt hnn]
    field_simp [hq]; linarith

/-- Normalization $\langle N(\xi), N(\xi) \rangle_{\mathrm{F}} = 3 / 2$ whenever $q(\xi) > 0$. -/
theorem inner_vonMisesNormal_self {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ}
    (hq : 0 < vonMisesStress ξ) : ⟪vonMisesNormal ξ, vonMisesNormal ξ⟫_ℝ = 3 / 2 := by
  rw [vonMisesNormal_apply, inner_smul_left_frob, inner_smul_right_frob]
  have hnn : 0 ≤ (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ := mul_nonneg (by norm_num) real_inner_self_nonneg
  have hsq : vonMisesStress ξ ^ 2 = (3 / 2 : ℝ) * ⟪ξ, ξ⟫_ℝ := by
    rw [vonMisesStress_apply, Real.sq_sqrt hnn]
  field_simp [hq.ne']; nlinarith

/-- For $\mathrm{tr}\,\xi = 0$ and $q(\xi) > 0$, `vonMisesNormal ξ` lies in `vonMisesUnitSet ι`. -/
theorem vonMisesNormal_mem_vonMisesUnitSet {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ}
    (hξ : ξ.trace = 0) (hq : 0 < vonMisesStress ξ) : vonMisesNormal ξ ∈ vonMisesUnitSet ι := by
  rw [mem_vonMisesUnitSet_iff, trace_vonMisesNormal, hξ, mul_zero, inner_vonMisesNormal_self hq]
  norm_num

/-- On trace-free tensors, the support function of `vonMisesUnitSet ι` equals `vonMisesStress`. -/
theorem plasticSupportFun_vonMisesUnitSet_of_trace_zero {ι : Type*} [Fintype ι]
    {ξ : Matrix ι ι ℝ} (hξ : ξ.trace = 0) :
    plasticSupportFun (vonMisesUnitSet ι) ξ = vonMisesStress ξ := by
  rw [plasticSupportFun_apply]
  have hne : (vonMisesUnitSet ι).Nonempty := ⟨0, zero_mem_vonMisesUnitSet ι⟩
  have hcomp : IsCompact (vonMisesUnitSet ι) := isCompact_vonMisesUnitSet ι
  have hcont : ContinuousOn (fun N : Matrix ι ι ℝ ↦ ⟪ξ, N⟫_ℝ) (vonMisesUnitSet ι) :=
    (continuous_const.inner continuous_id).continuousOn
  have hle : Optimization.supEnvelope (vonMisesUnitSet ι) (fun N y ↦ ⟪y, N⟫_ℝ) ξ ≤
      vonMisesStress ξ := by
    refine (Optimization.supEnvelope_le_iff hne hcomp hcont).mpr fun N hN ↦ ?_
    have hq : ‖ξ‖ * Real.sqrt (3 / 2) = vonMisesStress ξ := by
      rw [vonMisesStress_apply, real_inner_self_eq_norm_sq, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg ξ), mul_comm]
    calc ⟪ξ, N⟫_ℝ ≤ ‖ξ‖ * ‖N‖ := real_inner_le_norm ξ N
      _ ≤ ‖ξ‖ * Real.sqrt (3 / 2) :=
          mul_le_mul_of_nonneg_left (mem_vonMisesUnitSet_iff_norm_le.mp hN).2 (norm_nonneg ξ)
      _ = vonMisesStress ξ := hq
  refine le_antisymm hle ?_
  by_cases hq0 : vonMisesStress ξ = 0
  · rw [hq0]
    simpa only [inner_zero_right] using
      Optimization.le_supEnvelope hcomp (Φ := fun N y ↦ ⟪y, N⟫_ℝ) (x := ξ) hcont
        (zero_mem_vonMisesUnitSet ι)
  · have hqpos : 0 < vonMisesStress ξ :=
      lt_of_le_of_ne (by rw [vonMisesStress_apply]; exact Real.sqrt_nonneg _) (Ne.symm hq0)
    simpa only [inner_self_vonMisesNormal ξ] using
      Optimization.le_supEnvelope hcomp (Φ := fun N y ↦ ⟪y, N⟫_ℝ) (x := ξ) hcont
        (vonMisesNormal_mem_vonMisesUnitSet hξ hqpos)

/-- Support function of `vonMisesUnitSet ι` on an arbitrary matrix $\xi$:
$G(\xi) = q(\mathrm{dev}\,\xi)$. -/
theorem plasticSupportFun_vonMisesUnitSet {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ξ : Matrix ι ι ℝ) :
    plasticSupportFun (vonMisesUnitSet ι) ξ = vonMisesStress (deviatoric ξ) := by
  have himg : (fun N : Matrix ι ι ℝ ↦ ⟪ξ, N⟫_ℝ) '' vonMisesUnitSet ι =
      (fun N : Matrix ι ι ℝ ↦ ⟪deviatoric ξ, N⟫_ℝ) '' vonMisesUnitSet ι := by
    ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨N, hN, h⟩ ↦ ⟨N, hN, (inner_deviatoric_eq_of_trace_zero ξ
        (mem_vonMisesUnitSet_iff.mp hN).1).trans h⟩,
      fun ⟨N, hN, h⟩ ↦ ⟨N, hN, (inner_deviatoric_eq_of_trace_zero ξ
        (mem_vonMisesUnitSet_iff.mp hN).1).symm.trans h⟩⟩
  rw [plasticSupportFun_apply, Optimization.supEnvelope_def, himg,
    ← Optimization.supEnvelope_def (vonMisesUnitSet ι) (fun N y ↦ ⟪y, N⟫_ℝ) (deviatoric ξ),
    ← plasticSupportFun_apply]
  exact plasticSupportFun_vonMisesUnitSet_of_trace_zero (trace_deviatoric ξ)

/-- Uniqueness of the Prandtl--Reuss maximizer in `vonMisesUnitSet ι` when $q(\xi) > 0$. -/
theorem eq_vonMisesNormal_of_mem_vonMisesUnitSet {ι : Type*} [Fintype ι]
    {ξ M : Matrix ι ι ℝ} (hq : 0 < vonMisesStress ξ)
    (hM : M ∈ vonMisesUnitSet ι) (hmax : ⟪ξ, M⟫_ℝ = vonMisesStress ξ) :
    M = vonMisesNormal ξ := by
  set N := vonMisesNormal ξ
  have hMN : ⟪M, N⟫_ℝ = 3 / 2 := by
    change ⟪M, vonMisesNormal ξ⟫_ℝ = 3 / 2
    rw [vonMisesNormal_apply, inner_smul_right_frob, real_inner_comm ξ M, hmax,
      div_mul_cancel₀ _ hq.ne']
  have hNM : ⟪N, M⟫_ℝ = 3 / 2 := by rw [real_inner_comm M N, hMN]
  have hMnorm : ⟪M, M⟫_ℝ ≤ 3 / 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg M) (mem_vonMisesUnitSet_iff_norm_le.mp hM).2 2
    rwa [Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq] at hsq
  have hdiff : ‖M - N‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hMN, hNM, inner_vonMisesNormal_self hq]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (M - N)]) (norm_nonneg (M - N))))

/-- Exact singleton characterization of `plasticActiveDirections (vonMisesUnitSet ι) ξ` when
$\mathrm{tr}\,\xi = 0$ and $q(\xi) > 0$. -/
theorem plasticActiveDirections_vonMisesUnitSet {ι : Type*} [Fintype ι]
    {ξ : Matrix ι ι ℝ} (hξ : ξ.trace = 0) (hq : 0 < vonMisesStress ξ) :
    plasticActiveDirections (vonMisesUnitSet ι) ξ = {vonMisesNormal ξ} := by
  ext M
  rw [mem_plasticActiveDirections_iff, plasticSupportFun_vonMisesUnitSet_of_trace_zero hξ,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hM, hmax⟩ ↦ eq_vonMisesNormal_of_mem_vonMisesUnitSet hq hM hmax,
    by rintro rfl; exact ⟨vonMisesNormal_mem_vonMisesUnitSet hξ hq, inner_self_vonMisesNormal ξ⟩⟩

private lemma hasGradientAt_sqrt_three_halves_proj {ι : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ → Matrix ι ι ℝ) (hL_add : ∀ A B, L (A + B) = L A + L B)
    (hL_symm : ∀ A B, ⟪L A, B⟫_ℝ = ⟪A, L B⟫_ℝ) (hL_idem : ∀ A, L (L A) = L A)
    {ξ : Matrix ι ι ℝ} (hq : 0 < vonMisesStress (L ξ)) :
    HasGradientAt (fun y ↦ vonMisesStress (L y)) (vonMisesNormal (L ξ)) ξ := by
  have hq_sq : (3 / 2 : ℝ) * ⟪L ξ, L ξ⟫_ℝ ≠ 0 := fun hz ↦ by
    rw [vonMisesStress_apply, hz, Real.sqrt_zero] at hq; exact hq.false
  have hquad : HasGradientAt (fun y : Matrix ι ι ℝ ↦ (3 / 2 : ℝ) * ⟪L y, L y⟫_ℝ)
      ((3 : ℝ) • L ξ) ξ := by
    rw [hasGradientAt_iff_isLittleO]
    rw [show (fun x' : Matrix ι ι ℝ ↦ (3 / 2 : ℝ) * ⟪L x', L x'⟫_ℝ -
        (3 / 2 : ℝ) * ⟪L ξ, L ξ⟫_ℝ - ⟪(3 : ℝ) • L ξ, x' - ξ⟫_ℝ) =
        fun x' ↦ (3 / 2 : ℝ) * ‖L (x' - ξ)‖ ^ 2 from funext fun x' ↦ by
      have hll : ⟪L x', L x'⟫_ℝ = ‖L (x' - ξ)‖ ^ 2 + 2 * ⟪L ξ, x' - ξ⟫_ℝ + ⟪L ξ, L ξ⟫_ℝ := by
        rw [show L x' = L (x' - ξ) + L ξ by rw [← hL_add, sub_add_cancel], inner_add_left,
          inner_add_right, inner_add_right, real_inner_comm (L (x' - ξ)) (L ξ),
          hL_symm (x' - ξ) (L ξ), hL_idem, real_inner_comm (L ξ) (x' - ξ),
          ← real_inner_self_eq_norm_sq]; ring
      rw [hll, inner_smul_left_frob]; ring]
    refine isLittleO_quad_frob (fun H ↦ (3 / 2 : ℝ) * ‖L H‖ ^ 2) (3 / 2) (by norm_num)
      (fun H ↦ ?_) ξ
    have hle : ‖L H‖ ^ 2 ≤ ‖H‖ ^ 2 := by
      have hcs : ‖L H‖ ^ 2 ≤ ‖H‖ * ‖L H‖ := by
        rw [← real_inner_self_eq_norm_sq, hL_symm H (L H), hL_idem]
        exact real_inner_le_norm H (L H)
      by_cases hz : ‖L H‖ = 0
      · simp [hz]
      · have hpos : 0 < ‖L H‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        have h1 : ‖L H‖ ≤ ‖H‖ := by nlinarith
        nlinarith [norm_nonneg H]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have hcomp := (Real.hasDerivAt_sqrt hq_sq).comp_hasGradientAt
    (g := fun y : Matrix ι ι ℝ ↦ (3 / 2 : ℝ) * ⟪L y, L y⟫_ℝ) hquad
  have hfun : Real.sqrt ∘ (fun y : Matrix ι ι ℝ ↦ (3 / 2 : ℝ) * ⟪L y, L y⟫_ℝ) =
      fun y ↦ vonMisesStress (L y) := funext fun y ↦ by simp [vonMisesStress_apply]
  rw [hfun, ← vonMisesStress_apply] at hcomp
  rw [hasGradientAt_iff_isLittleO] at hcomp ⊢
  refine hcomp.congr_left fun x' ↦ ?_
  congr 1
  rw [inner_smul_left, RCLike.conj_to_real, inner_smul_left_frob, vonMisesNormal_apply,
    inner_smul_left_frob]
  ring

/-- Frobenius gradient of `vonMisesStress` at any $\xi$ with $q(\xi) > 0$:
$\nabla q(\xi) = N(\xi)$. -/
theorem hasGradientAt_vonMisesStress {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ}
    (hq : 0 < vonMisesStress ξ) : HasGradientAt vonMisesStress (vonMisesNormal ξ) ξ :=
  hasGradientAt_sqrt_three_halves_proj id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) hq

/-- Associated normality of the mixed-hardening $J_2$ yield force:
$\nabla_\xi F(\xi, p) = \nabla_\xi q(\xi) = N(\xi)$. -/
theorem hasGradientAt_j2YieldForce {ι : Type*} [Fintype ι] (σy Hi p : ℝ) {ξ : Matrix ι ι ℝ}
    (hq : 0 < vonMisesStress ξ) :
    HasGradientAt (fun y ↦ j2YieldForce y σy Hi p) (vonMisesNormal ξ) ξ := by
  rw [show (fun y : Matrix ι ι ℝ ↦ j2YieldForce y σy Hi p) =
      fun y ↦ vonMisesStress y - (σy + Hi * p) from
    funext fun y ↦ by simp only [j2YieldForce_apply]; ring]
  exact hasGradientAt_sub_const_frob (σy + Hi * p) (hasGradientAt_vonMisesStress hq)

/-- Frobenius gradient of $\xi \mapsto q(\mathrm{dev}\,\xi)$ at any $\xi$ with
$q(\mathrm{dev}\,\xi) > 0$. -/
theorem hasGradientAt_vonMisesStress_deviatoric {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ξ : Matrix ι ι ℝ} (hq : 0 < vonMisesStress (deviatoric ξ)) :
    HasGradientAt (fun y ↦ vonMisesStress (deviatoric y)) (vonMisesNormal (deviatoric ξ)) ξ :=
  hasGradientAt_sqrt_three_halves_proj deviatoric deviatoric_add
    (fun A B ↦ calc
      ⟪deviatoric A, B⟫_ℝ = ⟪B, deviatoric A⟫_ℝ := real_inner_comm _ _
      _ = ⟪deviatoric B, deviatoric A⟫_ℝ := frobenius_inner_deviatoric_right B A
      _ = ⟪deviatoric A, deviatoric B⟫_ℝ := real_inner_comm _ _
      _ = ⟪A, deviatoric B⟫_ℝ := (frobenius_inner_deviatoric_right A B).symm)
    deviatoric_deviatoric hq

/-- Gradient of the $J_2$ support function on the regular locus $q(\mathrm{dev}\,\xi) > 0$:
$\nabla_\xi G(\xi) = N(\mathrm{dev}\,\xi)$. -/
theorem hasGradientAt_plasticSupportFun_vonMisesUnitSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {ξ : Matrix ι ι ℝ} (hq : 0 < vonMisesStress (deviatoric ξ)) :
    HasGradientAt (plasticSupportFun (vonMisesUnitSet ι)) (vonMisesNormal (deviatoric ξ)) ξ :=
  (funext (plasticSupportFun_vonMisesUnitSet (ι := ι))).symm ▸
    hasGradientAt_vonMisesStress_deviatoric hq

end VonMisesSupport

/-! ### 3. First Variation, KKT Complementarity, Rate Evolution, and Active Consistency -/

section FirstVariationAndConsistency

/-- For any trace-free $N$, $\langle \sigma, N \rangle - \langle \beta, N \rangle =
\langle \mathrm{dev}\,\sigma - \beta, N \rangle$. -/
theorem inner_sub_eq_inner_deviatoric_sub {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ β : Matrix ι ι ℝ) {N : Matrix ι ι ℝ} (hN : N.trace = 0) :
    ⟪σ, N⟫_ℝ - ⟪β, N⟫_ℝ = ⟪deviatoric σ - β, N⟫_ℝ := by
  rw [inner_sub_left, inner_deviatoric_eq_of_trace_zero σ hN]

/-- Directional reduction to the $J_2$ yield force $F(\xi, p) = q(\xi) - \sigma_y - H_i p$. -/
theorem j2_reduced_force_eq_j2YieldForce {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ β : Matrix ι ι ℝ) (σy Hi p : ℝ) (hξ : (deviatoric σ - β).trace = 0) :
    let ξ := deviatoric σ - β
    let N := vonMisesNormal ξ
    (⟪σ, N⟫_ℝ - ⟪β, N⟫_ℝ) - (σy + Hi * p) = j2YieldForce ξ σy Hi p := by
  intro ξ N
  have hNtr : N.trace = 0 := by rw [trace_vonMisesNormal, hξ, mul_zero]
  rw [inner_sub_eq_inner_deviatoric_sub σ β hNtr, inner_self_vonMisesNormal, j2YieldForce_apply]
  ring

/-- Pointwise first-variation integrand reduction along $\delta\varepsilon^p = \delta p\,N(\xi)$. -/
theorem j2_first_variation_integrand_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ β δε : Matrix ι ι ℝ) (σy Hi p δp : ℝ) (hξ : (deviatoric σ - β).trace = 0) :
    let ξ := deviatoric σ - β
    let N := vonMisesNormal ξ
    ⟪σ, δε⟫_ℝ - ⟪σ, δp • N⟫_ℝ + ⟪β, δp • N⟫_ℝ + (σy + Hi * p) * δp =
      ⟪σ, δε⟫_ℝ - j2YieldForce ξ σy Hi p * δp := by
  intro ξ N
  have hf := j2_reduced_force_eq_j2YieldForce σ β σy Hi p hξ; dsimp only at hf
  rw [inner_smul_right_frob, inner_smul_right_frob, ← hf]; ring

/-- Specialization of `singleMechFunctional` to the mixed-hardening $J_2$ energy density. -/
theorem singleMechFunctional_j2Mixed_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d)) (Ck σy Hi : ℝ)
    (ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (εp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    singleMechFunctional Ω (quadraticTensorEnergy C) (fun A ↦ (1 / 3 : ℝ) * Ck * ⟪A, A⟫_ℝ)
        (linearIsoResistanceDensity σy Hi) ℓ u εp p =
      (∫ x in Ω, j2MixedEnergyDensity C Ck σy Hi (continuumStrainField u x) (εp x) (p x)) -
        ℓ u := by
  rw [singleMechFunctional_apply]; congr 2; ext x
  simp only [quadraticTensorEnergy_apply, linearIsoResistanceDensity_apply,
    j2MixedEnergyDensity_apply]; ring

/-- Continuum Gâteaux first variation of the mixed-hardening $J_2$ functional along the
Prandtl--Reuss plastic variation $\delta\varepsilon^p = \delta p\,N(\xi)$. -/
theorem hasDerivAt_j2MixedFunctional_along_normal {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {C : FourthOrderTensor (Fin d)} (hC : HasMajorSymm C) {Ck σy Hi : ℝ}
    {u δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {εp δεp : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {p δp : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℓ : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
    {r : ℝ} (hr : 0 < r) {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) (hδu : ∀ x ∈ Ω, DifferentiableAt ℝ δu x)
    (hεp_tr : ∀ x ∈ Ω, (εp x).trace = 0)
    (hpath : ∀ x ∈ Ω, δεp x = δp x • vonMisesNormal
      (j2RelativeForce (applyMatrix C (continuumStrainField u x - εp x)) (εp x) Ck))
    (hF_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ j2MixedEnergyDensity C Ck σy Hi
        (continuumStrainField (u + s • δu) x) (εp x + s • δεp x) (p x + s * δp x))
      (volume.restrict Ω))
    (hF_int : IntegrableOn
      (fun x ↦ j2MixedEnergyDensity C Ck σy Hi (continuumStrainField u x) (εp x) (p x)) Ω volume)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ ⟪applyMatrix C (continuumStrainField u x - εp x),
          continuumStrainField δu x - δεp x⟫_ℝ +
        ⟪j2Backstress Ck (εp x), δεp x⟫_ℝ + j2IsotropicResistance σy Hi (p x) * δp x)
      (volume.restrict Ω))
    (h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ s ∈ Metric.ball (0 : ℝ) r,
      ‖⟪applyMatrix C (continuumStrainField u x + s • continuumStrainField δu x -
            (εp x + s • δεp x)),
          continuumStrainField δu x - δεp x⟫_ℝ +
        ⟪j2Backstress Ck (εp x + s • δεp x), δεp x⟫_ℝ +
        j2IsotropicResistance σy Hi (p x + s * δp x) * δp x‖ ≤ bound x)
    (h_bound_int : IntegrableOn bound Ω volume)
    (hσ_int : IntegrableOn (fun x ↦ ⟪applyMatrix C (continuumStrainField u x - εp x),
      continuumStrainField δu x⟫_ℝ) Ω volume)
    (hξ_int : IntegrableOn (fun x ↦ -⟪applyMatrix C (continuumStrainField u x - εp x) -
      j2Backstress Ck (εp x), δεp x⟫_ℝ + j2IsotropicResistance σy Hi (p x) * δp x) Ω volume) :
    let σ := fun x ↦ applyMatrix C (continuumStrainField u x - εp x)
    let ξ := fun x ↦ j2RelativeForce (σ x) (εp x) Ck
    HasDerivAt
      (fun s : ℝ ↦ (∫ x in Ω, j2MixedEnergyDensity C Ck σy Hi
          (continuumStrainField (u + s • δu) x) (εp x + s • δεp x) (p x + s * δp x)) -
        ℓ (u + s • δu))
      (continuumEquilibriumVar Ω σ ℓ δu -
        ∫ x in Ω, j2YieldForce (ξ x) σy Hi (p x) * δp x) 0 := by
  intro σ ξ
  let φ : Matrix (Fin d) (Fin d) ℝ → ℝ := quadraticTensorEnergy C
  let ψp : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A ↦ (1 / 3 : ℝ) * Ck * ⟪A, A⟫_ℝ
  let W : ℝ → ℝ := linearIsoResistanceDensity σy Hi
  have hφ_grad : ∀ A, gradient φ A = applyMatrix C A :=
    fun A ↦ (hasGradientAt_quadraticTensorEnergy hC A).gradient
  have hψp_grad : ∀ A, gradient ψp A = j2Backstress Ck A :=
    fun A ↦ (hasGradientAt_j2KinematicEnergy Ck A).gradient
  have hW_deriv : ∀ t, deriv W t = j2IsotropicResistance σy Hi t := fun t ↦ by
    simpa only [W, linearIsoResistanceDensity_def] using
      (hasDerivAt_j2IsotropicEnergy σy Hi t).deriv
  have hψp_diff : ∀ A, DifferentiableAt ℝ ψp A := fun A ↦ by
    rw [show ψp = fun X ↦ (1 / 3 : ℝ) * Ck * ∑ i : Fin d, ∑ j : Fin d, X i j * X i j from
      funext fun X ↦ by simp only [ψp, frob_inner_self_eq_sum]]
    exact differentiableAt_j2KinematicSum_pi Ck A
  have hsm := hasDerivAt_singleMechFunctional hΩ hr
    (φ := φ) (ψp := ψp) (W := W) (u := u) (δu := δu) (εp := εp) (δεp := δεp) (lam := p)
    (δlam := δp) (ℓ := ℓ) hu hδu (fun _ _ _ _ ↦ differentiableAt_quadraticTensorEnergy_pi C _)
    (fun _ _ _ _ ↦ hψp_diff _)
    (fun _ _ _ _ ↦ (hasDerivAt_linearIsoResistanceDensity σy Hi _).differentiableAt)
    (hF_meas.mono fun s hs ↦ hs.congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [φ, ψp, W, j2MixedEnergyDensity_apply, quadraticTensorEnergy_apply,
        linearIsoResistanceDensity_apply]; ring))
    (hF_int.congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [φ, ψp, W, j2MixedEnergyDensity_apply, quadraticTensorEnergy_apply,
        linearIsoResistanceDensity_apply]; ring))
    (by simpa only [hφ_grad, hψp_grad, hW_deriv] using hF'_meas)
    (by simpa only [hφ_grad, hψp_grad, hW_deriv] using h_bound)
    h_bound_int (by simpa only [hφ_grad] using hσ_int)
    (by simpa only [hφ_grad, hψp_grad, hW_deriv] using hξ_int)
  simp only [hφ_grad, hψp_grad, hW_deriv] at hsm
  have hint_eq : (∫ x in Ω, -⟪σ x - j2Backstress Ck (εp x), δεp x⟫_ℝ +
      j2IsotropicResistance σy Hi (p x) * δp x) =
      -∫ x in Ω, j2YieldForce (ξ x) σy Hi (p x) * δp x := by
    rw [← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [hpath x hx, inner_sub_left, inner_smul_right_frob, inner_smul_right_frob]
    have hred := j2_reduced_force_eq_j2YieldForce (σ x) (j2Backstress Ck (εp x)) σy Hi (p x)
      (trace_j2RelativeForce (σ x) Ck (hεp_tr x hx))
    simp only [ξ, σ, j2RelativeForce_apply] at hred ⊢
    rw [j2IsotropicResistance_apply]
    have hmul := congrArg (· * δp x) hred
    linarith
  rw [hint_eq, ← sub_eq_add_neg] at hsm
  rw [show (fun s : ℝ ↦ singleMechFunctional Ω φ ψp W ℓ (u + s • δu) (εp + s • δεp)
      (fun x ↦ p x + s * δp x)) =
      fun s : ℝ ↦ (∫ x in Ω, j2MixedEnergyDensity C Ck σy Hi
        (continuumStrainField (u + s • δu) x) (εp x + s • δεp x) (p x + s * δp x)) -
        ℓ (u + s • δu) from
    funext fun s ↦ singleMechFunctional_j2Mixed_eq Ω C Ck σy Hi ℓ (u + s • δu) (εp + s • δεp) _]
    at hsm
  exact hsm

/-- Variational inequality equivalence of the pointwise $J_2$ KKT complementarity system. -/
theorem j2_kkt_iff_variational {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) (σy Hi p δp : ℝ) :
    let F := j2YieldForce ξ σy Hi p
    (F ≤ 0 ∧ 0 ≤ δp ∧ F * δp = 0) ↔ (0 ≤ δp ∧ ∀ η : ℝ, 0 ≤ η → 0 ≤ (-F) * (η - δp)) := by
  intro F
  have h := isScalarKKT_iff_variational (F := F) (δlam := δp) (δεp := δp) (M := 1) (by ring)
  rw [isScalarKKT_iff] at h; simpa using h

/-- Equivalence between `IsDirectionalKKT` on `Unit` and the scalar $J_2$ KKT relations. -/
theorem j2_kkt_iff_directionalKKT {ι : Type*} [Fintype ι] (ξ : Matrix ι ι ℝ) (σy Hi p δp : ℝ) :
    IsDirectionalKKT (fun _ : Unit ↦ j2YieldForce ξ σy Hi p) (fun _ ↦ δp) ↔
      (j2YieldForce ξ σy Hi p ≤ 0 ∧ 0 ≤ δp ∧ j2YieldForce ξ σy Hi p * δp = 0) := by
  rw [isDirectionalKKT_iff]; simp

/-- Elastic unloading branch: $F < 0$ forces $\delta p = 0$ and zero plastic increments. -/
theorem j2_elastic_of_yield_neg {ι : Type*} [Fintype ι] {ξ N : Matrix ι ι ℝ}
    {σy Hi p δp Ck : ℝ} (hlt : j2YieldForce ξ σy Hi p < 0)
    (hKKT : j2YieldForce ξ σy Hi p ≤ 0 ∧ 0 ≤ δp ∧ j2YieldForce ξ σy Hi p * δp = 0) :
    δp = 0 ∧ δp • N = 0 ∧ j2Backstress Ck (δp • N) = 0 ∧ Hi * δp = 0 := by
  have hδ : δp = 0 := (mul_eq_zero.mp hKKT.2.2).resolve_left hlt.ne
  refine ⟨hδ, ?_, ?_, ?_⟩ <;> simp [hδ]

/-- Active plastic loading branch: $\delta p > 0$ forces $F = 0$. -/
theorem j2_active_of_rate_pos {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ} {σy Hi p δp : ℝ}
    (hpos : 0 < δp) (hKKT : j2YieldForce ξ σy Hi p ≤ 0 ∧ 0 ≤ δp ∧ j2YieldForce ξ σy Hi p * δp = 0) :
    j2YieldForce ξ σy Hi p = 0 := (mul_eq_zero.mp hKKT.2.2).resolve_right hpos.ne'

/-- Affine increment and derivative of Prager backstress along
$\delta\varepsilon^p = \delta p\,N$. -/
theorem hasDerivAt_j2Backstress_along_tangent {ι : Type*} (Ck : ℝ) (εp N : Matrix ι ι ℝ) (δp : ℝ) :
    HasDerivAt (fun t : ℝ ↦ j2Backstress Ck (εp + t • (δp • N)))
      (((2 / 3 : ℝ) * Ck * δp) • N) 0 := by
  rw [show (fun t : ℝ ↦ j2Backstress Ck (εp + t • (δp • N))) =
      fun t : ℝ ↦ j2Backstress Ck εp + t • (((2 / 3 : ℝ) * Ck * δp) • N) from by
    funext t; ext i j
    simp only [j2Backstress_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
  exact hasDerivAt_affine_pi _ _

/-- Derivative of linear isotropic resistance along $p + t\,\delta p$. -/
theorem hasDerivAt_j2IsotropicResistance_along_tangent (σy Hi p δp : ℝ) :
    HasDerivAt (fun t : ℝ ↦ j2IsotropicResistance σy Hi (p + t * δp)) (Hi * δp) 0 := by
  rw [show (fun t : ℝ ↦ j2IsotropicResistance σy Hi (p + t * δp)) =
      fun t : ℝ ↦ j2IsotropicResistance σy Hi p + t * (Hi * δp) from
    funext fun t ↦ by simp only [j2IsotropicResistance_apply]; ring]
  exact hasDerivAt_affine_real _ _

/-- Consistency rate formula along $(\xi + t\,\delta\xi, p + t\,\delta p)$ when $q(\xi) > 0$. -/
theorem hasDerivAt_j2YieldForce_along_rate {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ}
    (σy Hi p : ℝ) (δξ : Matrix ι ι ℝ) (δp : ℝ) (hq : 0 < vonMisesStress ξ) :
    HasDerivAt (fun t : ℝ ↦ j2YieldForce (ξ + t • δξ) σy Hi (p + t * δp))
      (⟪vonMisesNormal ξ, δξ⟫_ℝ - Hi * δp) 0 := by
  have hq_deriv := hasDerivAt_comp_line_frob (v := δξ) (hasGradientAt_vonMisesStress hq)
  have hR_deriv : HasDerivAt (fun t : ℝ ↦ σy + Hi * (p + t * δp)) (Hi * δp) 0 := by
    rw [show (fun t : ℝ ↦ σy + Hi * (p + t * δp)) = fun t ↦ (σy + Hi * p) + t * (Hi * δp) from
      funext fun t ↦ by ring]
    exact hasDerivAt_affine_real _ _
  rw [show (fun t : ℝ ↦ j2YieldForce (ξ + t • δξ) σy Hi (p + t * δp)) =
      fun t ↦ vonMisesStress (ξ + t • δξ) - (σy + Hi * (p + t * δp)) from
    funext fun t ↦ by simp only [j2YieldForce_apply]; ring]
  exact hq_deriv.fun_sub hR_deriv

/-- Consistency rate equivalence
$\delta F = 0 \iff \langle N, \delta\xi \rangle - H_i \delta p = 0$. -/
theorem j2_consistency_rate_iff {ι : Type*} [Fintype ι] {ξ : Matrix ι ι ℝ}
    (σy Hi p : ℝ) (δξ : Matrix ι ι ℝ) (δp : ℝ) (hq : 0 < vonMisesStress ξ) :
    deriv (fun t : ℝ ↦ j2YieldForce (ξ + t • δξ) σy Hi (p + t * δp)) 0 = 0 ↔
      ⟪vonMisesNormal ξ, δξ⟫_ℝ - Hi * δp = 0 := by
  rw [(hasDerivAt_j2YieldForce_along_rate σy Hi p δξ δp hq).deriv]

/-- For isotropic elasticity $\mathbb{C} = \mathcal{L}(\kappa, G_s)$ and symmetric $A$,
$\mathrm{dev}(\mathbb{C} : A) = 2 G_s\,\mathrm{dev}\,A$. -/
theorem deviatoric_applyMatrix_isotropicElasticity {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (κ Gs : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    deviatoric (applyMatrix (isotropicElasticity κ Gs) A) = (2 * Gs) • deviatoric A := by
  rw [isotropicElasticity_apply_symm_eq κ Gs hA, deviatoric_add, deviatoric_smul, deviatoric_one,
    smul_zero, zero_add, deviatoric_smul, deviatoric_deviatoric]

/-- Relative-force variation under isotropic elasticity along
$\delta\varepsilon^p = \delta p\,N$. -/
theorem j2_isotropic_relativeForce_rate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ Gs Ck δp : ℝ) {δε N : Matrix ι ι ℝ}
    (hδε : δε.IsSymm) (hNsymm : N.IsSymm) (hNtr : N.trace = 0) :
    deviatoric (applyMatrix (isotropicElasticity κ Gs) (δε - δp • N)) - j2Backstress Ck (δp • N) =
      (2 * Gs) • deviatoric δε - (2 * Gs + (2 / 3 : ℝ) * Ck) • (δp • N) := by
  rw [deviatoric_applyMatrix_isotropicElasticity κ Gs (hδε.sub (hNsymm.smul δp)),
    deviatoric_sub, deviatoric_smul, deviatoric_eq_self_iff.mpr hNtr, smul_sub,
    j2Backstress_apply, sub_sub, add_smul]

private lemma j2_isotropic_consistency_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Gs Ck Hi δp : ℝ) {δε N : Matrix ι ι ℝ} (hNnorm : ⟪N, N⟫_ℝ = 3 / 2) :
    ⟪N, (2 * Gs) • deviatoric δε - (2 * Gs + (2 / 3 : ℝ) * Ck) • (δp • N)⟫_ℝ - Hi * δp =
      ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ - (3 * Gs + Ck + Hi) * δp := by
  rw [inner_sub_right, inner_smul_right_frob, inner_smul_right_frob, inner_smul_right_frob,
    hNnorm]; ring

private lemma j2_isotropic_deltaF_eq {κ Gs Ck Hi δp : ℝ} {δε ξ : Matrix (Fin 3) (Fin 3) ℝ}
    (hξ_tr : ξ.trace = 0) (hξ_symm : ξ.IsSymm) (hq : 0 < vonMisesStress ξ) (hδε : δε.IsSymm) :
    let N := vonMisesNormal ξ
    let δξ := deviatoric (applyMatrix (isotropicElasticity κ Gs) (δε - δp • N)) -
      j2Backstress Ck (δp • N)
    ⟪N, δξ⟫_ℝ - Hi * δp = ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ - (3 * Gs + Ck + Hi) * δp := by
  intro N δξ
  have hNtr : N.trace = 0 := by rw [trace_vonMisesNormal, hξ_tr, mul_zero]
  rw [show δξ = (2 * Gs) • deviatoric δε - (2 * Gs + (2 / 3 : ℝ) * Ck) • (δp • N) from
      j2_isotropic_relativeForce_rate κ Gs Ck δp hδε (isSymm_vonMisesNormal hξ_symm) hNtr,
    j2_isotropic_consistency_expand Gs Ck Hi δp (inner_vonMisesNormal_self hq)]

/-- Closed-form plastic multiplier equivalence under isotropic elasticity when
$\langle N, N \rangle = 3/2$ and $3 G_s + C_k + H_i \ne 0$. -/
theorem j2_consistency_multiplier_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Gs Ck Hi δp : ℝ} {δε N : Matrix ι ι ℝ}
    (hNnorm : ⟪N, N⟫_ℝ = 3 / 2) (hden : 3 * Gs + Ck + Hi ≠ 0) :
    let δξ := (2 * Gs) • deviatoric δε - (2 * Gs + (2 / 3 : ℝ) * Ck) • (δp • N)
    ⟪N, δξ⟫_ℝ - Hi * δp = 0 ↔ δp = ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ / (3 * Gs + Ck + Hi) := by
  intro δξ; rw [j2_isotropic_consistency_expand Gs Ck Hi δp hNnorm, sub_eq_zero]
  exact ⟨fun h ↦ (eq_div_iff hden).mpr (by linarith), fun h ↦ by rw [h, mul_div_cancel₀ _ hden]⟩

/-- Active loading KKT branch on `Fin 3` for isotropic elasticity. -/
theorem j2_isotropic_kkt_active_iff {κ Gs Ck Hi δp : ℝ} {δε ξ : Matrix (Fin 3) (Fin 3) ℝ}
    (hξ_tr : ξ.trace = 0) (hξ_symm : ξ.IsSymm) (hq : 0 < vonMisesStress ξ)
    (hδε : δε.IsSymm) (hden : 0 < 3 * Gs + Ck + Hi)
    (hload : 0 < ⟪vonMisesNormal ξ, (2 * Gs) • deviatoric δε⟫_ℝ) :
    let N := vonMisesNormal ξ
    let δξ := deviatoric (applyMatrix (isotropicElasticity κ Gs) (δε - δp • N)) -
      j2Backstress Ck (δp • N)
    let δF := ⟪N, δξ⟫_ℝ - Hi * δp
    (δF ≤ 0 ∧ 0 ≤ δp ∧ δF * δp = 0) ↔
      δp = ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ / (3 * Gs + Ck + Hi) := by
  intro N δξ δF
  rw [show δF = ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ - (3 * Gs + Ck + Hi) * δp from
    j2_isotropic_deltaF_eq hξ_tr hξ_symm hq hδε]
  refine ⟨fun ⟨hle, _, hcomp⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp hcomp with hz | rfl
    · rw [eq_div_iff hden.ne']; linarith
    · linarith
  · have hδF0 : ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ - (3 * Gs + Ck + Hi) * δp = 0 := by
      rw [h, mul_div_cancel₀ _ hden.ne', sub_self]
    exact ⟨hδF0.le, h ▸ (div_pos hload hden).le, by rw [hδF0, zero_mul]⟩

/-- Neutral / unloading KKT branch on `Fin 3` for isotropic elasticity. -/
theorem j2_isotropic_kkt_unloading_iff {κ Gs Ck Hi δp : ℝ} {δε ξ : Matrix (Fin 3) (Fin 3) ℝ}
    (hξ_tr : ξ.trace = 0) (hξ_symm : ξ.IsSymm) (hq : 0 < vonMisesStress ξ)
    (hδε : δε.IsSymm) (hden : 0 < 3 * Gs + Ck + Hi)
    (hunload : ⟪vonMisesNormal ξ, (2 * Gs) • deviatoric δε⟫_ℝ ≤ 0) :
    let N := vonMisesNormal ξ
    let δξ := deviatoric (applyMatrix (isotropicElasticity κ Gs) (δε - δp • N)) -
      j2Backstress Ck (δp • N)
    let δF := ⟪N, δξ⟫_ℝ - Hi * δp
    (δF ≤ 0 ∧ 0 ≤ δp ∧ δF * δp = 0) ↔ δp = 0 := by
  intro N δξ δF
  rw [show δF = ⟪N, (2 * Gs) • deviatoric δε⟫_ℝ - (3 * Gs + Ck + Hi) * δp from
    j2_isotropic_deltaF_eq hξ_tr hξ_symm hq hδε]
  refine ⟨fun ⟨_, hnonneg, hcomp⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by linarith, le_rfl, mul_zero _⟩⟩
  by_contra hne
  have hpos : 0 < δp := lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hz := (mul_eq_zero.mp hcomp).resolve_right hpos.ne'
  nlinarith [mul_pos hden hpos]

end FirstVariationAndConsistency

/-! ### 4. Non-Associated Volumetric Extension -/

section NonAssociatedExtension

/-- Non-associated tangent generator
$G_B(\eta) = q(\mathrm{dev}\,\eta) + \frac{a}{2 \sigma_*} (\mathrm{tr}\,\eta)^2$. -/
noncomputable def j2NonAssocGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a σStar : ℝ) (η : Matrix ι ι ℝ) : ℝ :=
  vonMisesStress (deviatoric η) + (a / (2 * σStar)) * η.trace ^ 2
theorem j2NonAssocGenerator_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a σStar : ℝ) :
    (j2NonAssocGenerator a σStar : Matrix ι ι ℝ → ℝ) =
      fun η ↦ vonMisesStress (deviatoric η) + (a / (2 * σStar)) * η.trace ^ 2 := by rfl
@[simp, grind =] theorem j2NonAssocGenerator_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a σStar : ℝ) (η : Matrix ι ι ℝ) :
    j2NonAssocGenerator a σStar η =
      vonMisesStress (deviatoric η) + (a / (2 * σStar)) * η.trace ^ 2 := by rfl

/-- Non-associated plastic flow direction
$G_{B,\eta}(\eta) = N(\mathrm{dev}\,\eta) + \frac{a}{\sigma_*} (\mathrm{tr}\,\eta) I$. -/
noncomputable def j2NonAssocTangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a σStar : ℝ) (η : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  vonMisesNormal (deviatoric η) + ((a / σStar) * η.trace) • (1 : Matrix ι ι ℝ)
theorem j2NonAssocTangent_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a σStar : ℝ) :
    (j2NonAssocTangent a σStar : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun η ↦ vonMisesNormal (deviatoric η) + ((a / σStar) * η.trace) • (1 : Matrix ι ι ℝ) := by rfl
@[simp, grind =] theorem j2NonAssocTangent_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a σStar : ℝ) (η : Matrix ι ι ℝ) :
    j2NonAssocTangent a σStar η =
      vonMisesNormal (deviatoric η) + ((a / σStar) * η.trace) • (1 : Matrix ι ι ℝ) := by rfl

/-- Resulting non-associated yield function
$F_B(\eta, p) = q(\mathrm{dev}\,\eta) + \frac{a}{\sigma_*}(\mathrm{tr}\,\eta)^2 - \sigma_y -
H_i p$. -/
noncomputable def j2NonAssocYield {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a σStar σy Hi p : ℝ) (η : Matrix ι ι ℝ) : ℝ :=
  vonMisesStress (deviatoric η) + (a / σStar) * η.trace ^ 2 - σy - Hi * p
theorem j2NonAssocYield_def {ι : Type*} [Fintype ι] [DecidableEq ι] (a σStar σy Hi p : ℝ) :
    (j2NonAssocYield a σStar σy Hi p : Matrix ι ι ℝ → ℝ) =
      fun η ↦ vonMisesStress (deviatoric η) + (a / σStar) * η.trace ^ 2 - σy - Hi * p := by rfl
@[simp, grind =] theorem j2NonAssocYield_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a σStar σy Hi p : ℝ) (η : Matrix ι ι ℝ) :
    j2NonAssocYield a σStar σy Hi p η =
      vonMisesStress (deviatoric η) + (a / σStar) * η.trace ^ 2 - σy - Hi * p := by rfl

private lemma inner_one_right_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪A, (1 : Matrix ι ι ℝ)⟫_ℝ = A.trace := by
  rw [real_inner_comm, frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.trace, Matrix.diag_apply]

private lemma hasGradientAt_const_mul_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (η : Matrix ι ι ℝ) :
    HasGradientAt (fun y : Matrix ι ι ℝ ↦ c * y.trace ^ 2)
      ((2 * c * η.trace) • (1 : Matrix ι ι ℝ)) η := by
  rw [hasGradientAt_iff_isLittleO]
  rw [show (fun x' : Matrix ι ι ℝ ↦
      c * x'.trace ^ 2 - c * η.trace ^ 2 - ⟪(2 * c * η.trace) • (1 : Matrix ι ι ℝ), x' - η⟫_ℝ) =
      fun x' ↦ c * (x' - η).trace ^ 2 from funext fun x' ↦ by
    rw [inner_smul_left_frob, real_inner_comm (x' - η) 1, inner_one_right_eq_trace, trace_sub]
    ring]
  refine isLittleO_quad_frob (fun H ↦ c * H.trace ^ 2) (|c| * (Fintype.card ι : ℝ) ^ 2)
    (by positivity) (fun H ↦ ?_) η
  have htr : |H.trace| ≤ (Fintype.card ι : ℝ) * ‖H‖ := by
    rw [Matrix.trace]
    calc |∑ i : ι, H i i| ≤ ∑ i : ι, |H i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ‖H‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using norm_apply_le_frobenius_norm H i i
      _ = (Fintype.card ι : ℝ) * ‖H‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : H.trace ^ 2 ≤ ((Fintype.card ι : ℝ) * ‖H‖) ^ 2 := by
    nlinarith [abs_nonneg H.trace, sq_abs H.trace]
  rw [abs_mul, abs_of_nonneg (sq_nonneg H.trace)]
  exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg c)).trans_eq (by ring)

/-- Frobenius gradient of the non-associated tangent generator $G_B$ wherever
$q(\mathrm{dev}\,\eta) > 0$. -/
theorem hasGradientAt_j2NonAssocGenerator {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a σStar : ℝ) {η : Matrix ι ι ℝ} (hq : 0 < vonMisesStress (deviatoric η)) :
    HasGradientAt (j2NonAssocGenerator a σStar) (j2NonAssocTangent a σStar η) η := by
  rw [j2NonAssocGenerator_def a σStar, j2NonAssocTangent_apply]
  refine hasGradientAt_congr_grad
    (hasGradientAt_add_frob (hasGradientAt_vonMisesStress_deviatoric hq)
      (hasGradientAt_const_mul_trace_sq (a / (2 * σStar)) η)) ?_
  congr 2; ring

/-- Pairing $\eta$ with $G_{B,\eta}(\eta)$ yields
$F_B = q(\mathrm{dev}\,\eta) + \frac{a}{\sigma_*}(\mathrm{tr}\,\eta)^2 - \sigma_y - H_i p$. -/
theorem reducedForce_j2NonAssocTangent {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a σStar σy Hi p : ℝ) (η : Matrix ι ι ℝ) :
    reducedForce η (j2NonAssocTangent a σStar η) (σy + Hi * p) =
      j2NonAssocYield a σStar σy Hi p η := by
  have hNtr : (vonMisesNormal (deviatoric η)).trace = 0 := by
    rw [trace_vonMisesNormal, trace_deviatoric, mul_zero]
  have h1 : ⟪η, vonMisesNormal (deviatoric η)⟫_ℝ = vonMisesStress (deviatoric η) := by
    rw [← inner_deviatoric_eq_of_trace_zero η hNtr, inner_self_vonMisesNormal]
  rw [reducedForce_apply, j2NonAssocTangent_apply, inner_add_right, inner_smul_right_frob,
    inner_one_right_eq_trace, h1, j2NonAssocYield_apply]; ring

/-- Frobenius gradient of the non-associated yield function $F_B$ wherever
$q(\mathrm{dev}\,\eta) > 0$. -/
theorem hasGradientAt_j2NonAssocYield {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a σStar σy Hi p : ℝ) {η : Matrix ι ι ℝ} (hq : 0 < vonMisesStress (deviatoric η)) :
    HasGradientAt (j2NonAssocYield a σStar σy Hi p)
      (vonMisesNormal (deviatoric η) + ((2 * a / σStar) * η.trace) • (1 : Matrix ι ι ℝ)) η := by
  rw [show (j2NonAssocYield a σStar σy Hi p : Matrix ι ι ℝ → ℝ) =
      fun y ↦ (vonMisesStress (deviatoric y) + (a / σStar) * y.trace ^ 2) - (σy + Hi * p) from
    funext fun y ↦ by simp only [j2NonAssocYield_apply]; ring]
  refine hasGradientAt_congr_grad (hasGradientAt_sub_const_frob (σy + Hi * p)
    (hasGradientAt_add_frob (hasGradientAt_vonMisesStress_deviatoric hq)
      (hasGradientAt_const_mul_trace_sq (a / σStar) η))) ?_
  congr 2; ring

/-- Non-parallelism (non-associated flow): when $a > 0$, $\sigma_* > 0$, $\mathrm{tr}\,\eta \ne 0$,
and $q(\mathrm{dev}\,\eta) > 0$, $G_{B,\eta}(\eta)$ is not a scalar multiple of
$\nabla_\eta F_B$. -/
theorem j2NonAssoc_nonparallel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {a σStar σy Hi p : ℝ} {η : Matrix ι ι ℝ} (ha : 0 < a) (hσ : 0 < σStar)
    (htr : η.trace ≠ 0) (hq : 0 < vonMisesStress (deviatoric η)) :
    ∀ c : ℝ,
      j2NonAssocTangent a σStar η ≠
        c • (vonMisesNormal (deviatoric η) + ((2 * a / σStar) * η.trace) • (1 : Matrix ι ι ℝ)) ∧
      j2NonAssocTangent a σStar η ≠ c • gradient (j2NonAssocYield a σStar σy Hi p) η := by
  set N := vonMisesNormal (deviatoric η)
  set gradF := N + ((2 * a / σStar) * η.trace) • (1 : Matrix ι ι ℝ)
  have hgrad_eq : gradient (j2NonAssocYield a σStar σy Hi p) η = gradF :=
    (hasGradientAt_j2NonAssocYield a σStar σy Hi p hq).gradient
  intro c
  have hnot : j2NonAssocTangent a σStar η ≠ c • gradF := by
    intro heq
    have hNtr : N.trace = 0 := by rw [trace_vonMisesNormal, trace_deviatoric, mul_zero]
    have hN1 : ⟪N, (1 : Matrix ι ι ℝ)⟫_ℝ = 0 := by rw [inner_one_right_eq_trace, hNtr]
    have hinner := congrArg (fun M : Matrix ι ι ℝ ↦ ⟪N, M⟫_ℝ) heq
    rw [j2NonAssocTangent_apply, inner_add_right, inner_smul_right_frob, hN1, mul_zero, add_zero,
      inner_smul_right_frob] at hinner
    dsimp only [gradF] at hinner
    rw [inner_add_right, inner_smul_right_frob, hN1, mul_zero, add_zero,
      inner_vonMisesNormal_self hq] at hinner
    have hc : c = 1 := by linarith
    have htrace := congrArg Matrix.trace heq
    simp only [gradF, j2NonAssocTangent_apply, trace_smul, trace_add, smul_eq_mul, hNtr,
      trace_vonMisesNormal, trace_deviatoric, mul_zero, trace_one, zero_add, hc, one_mul]
      at htrace
    have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcoeff := mul_right_cancel₀ hd_pos.ne' htrace
    exact mul_ne_zero (div_pos ha hσ).ne' htr (by rw [mul_div_assoc] at hcoeff; linarith)
  exact ⟨hnot, hgrad_eq ▸ hnot⟩

/-- On purely deviatoric tensors ($\mathrm{tr}\,\xi = 0$), the volumetric trace terms vanish and the
non-associated definitions collapse to the associated von Mises specialization. -/
theorem j2NonAssoc_vanishes_on_deviatoric {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a σStar σy Hi p : ℝ) {ξ : Matrix ι ι ℝ} (hξ : ξ.trace = 0) :
    j2NonAssocGenerator a σStar ξ = vonMisesStress ξ ∧
      j2NonAssocTangent a σStar ξ = vonMisesNormal ξ ∧
      j2NonAssocYield a σStar σy Hi p ξ = j2YieldForce ξ σy Hi p := by
  simp only [j2NonAssocGenerator_apply, j2NonAssocTangent_apply, j2NonAssocYield_apply,
    j2YieldForce_apply, deviatoric_eq_self_iff.mpr hξ, hξ]
  exact ⟨by ring, by simp, by ring⟩

/-- Non-vacuity `Fin 3` witness exhibiting both associated $J_2$ active-loading consistency and
non-parallel volumetric non-associated flow on a concrete uniaxial stress state. -/
theorem j2_mixed_and_nonassoc_witness_fin_three :
    ∃ (η δε : Matrix (Fin 3) (Fin 3) ℝ),
      0 < vonMisesStress (deviatoric η) ∧ η.trace ≠ 0 ∧
      (∀ c : ℝ, j2NonAssocTangent 1 1 η ≠ c • gradient (j2NonAssocYield 1 1 1 0 0) η) ∧
      ∃ δp : ℝ, 0 < δp ∧
        let N := vonMisesNormal (deviatoric η)
        let δξ := deviatoric (applyMatrix (isotropicElasticity 2 1) (δε - δp • N)) -
          j2Backstress 3 (δp • N)
        ⟪N, δξ⟫_ℝ - 1 * δp = 0 := by
  let η : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 0, 0]
  have hηtr : η.trace = 2 := by simp [η, Matrix.trace, Matrix.diagonal, Fin.sum_univ_three]
  have hdev_eq : deviatoric η = Matrix.diagonal ![(4 / 3 : ℝ), -(2 / 3), -(2 / 3)] := by
    ext i j; rw [deviatoric_apply, hηtr]
    fin_cases i <;> fin_cases j <;> simp [η, Matrix.diagonal] <;> norm_num
  have hq : vonMisesStress (deviatoric η) = 2 := by
    rw [vonMisesStress_apply, hdev_eq, frobenius_real_inner_eq_sum_mul]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3,
        (Matrix.diagonal ![(4 / 3 : ℝ), -(2 / 3), -(2 / 3)]) i j *
          (Matrix.diagonal ![(4 / 3 : ℝ), -(2 / 3), -(2 / 3)]) i j = 8 / 3 := by
      simp [Fin.sum_univ_three, Matrix.diagonal]; norm_num
    rw [hsum, show (3 / 2 : ℝ) * (8 / 3) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq_pos : 0 < vonMisesStress (deviatoric η) := by rw [hq]; norm_num
  have htr_ne : η.trace ≠ 0 := by rw [hηtr]; norm_num
  let N := vonMisesNormal (deviatoric η)
  let δε : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, 0]
  have hδε_symm : δε.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [δε]
  have hNtr : N.trace = 0 := by
    change (vonMisesNormal (deviatoric η)).trace = 0
    rw [trace_vonMisesNormal, trace_deviatoric, mul_zero]
  have hNsymm : N.IsSymm := isSymm_vonMisesNormal (isSymm_deviatoric (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [η]))
  have hN_eq : N = Matrix.diagonal ![(1 : ℝ), -(1 / 2), -(1 / 2)] := by
    ext i j; change vonMisesNormal (deviatoric η) i j = _
    rw [vonMisesNormal_apply, hq, hdev_eq, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  have hload : 0 < ⟪N, (2 * (1 : ℝ)) • deviatoric δε⟫_ℝ := by
    have hdev_δε : deviatoric δε = Matrix.diagonal ![(2 / 3 : ℝ), -(1 / 3), -(1 / 3)] := by
      ext i j; rw [deviatoric_apply]
      have htrδε : δε.trace = 1 := by simp [δε, Matrix.trace, Matrix.diagonal, Fin.sum_univ_three]
      rw [htrδε]; fin_cases i <;> fin_cases j <;> simp [δε, Matrix.diagonal]; norm_num
    rw [inner_smul_right_frob, frobenius_real_inner_eq_sum_mul, hN_eq, hdev_δε]
    simp [Fin.sum_univ_three, Matrix.diagonal]; norm_num
  let δp : ℝ := ⟪N, (2 * (1 : ℝ)) • deviatoric δε⟫_ℝ / (3 * 1 + 3 + 1)
  refine ⟨η, δε, hq_pos, htr_ne, fun c ↦
    (j2NonAssoc_nonparallel (σy := 1) (Hi := 0) (p := 0) one_pos one_pos htr_ne hq_pos c).2,
    δp, div_pos hload (by norm_num), ?_⟩
  dsimp only; rw [j2_isotropic_relativeForce_rate 2 1 3 δp hδε_symm hNsymm hNtr]
  exact (j2_consistency_multiplier_iff (inner_vonMisesNormal_self hq_pos) (by norm_num)).mpr rfl

end NonAssociatedExtension

end Papers.arxiv_2608_25991
