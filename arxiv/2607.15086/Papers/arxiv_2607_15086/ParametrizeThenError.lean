module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2607_15086/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_15086.DiscretizeThenError
public import Papers.arxiv_2607_15086.NonlinearLeastSquares

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Error Analysis for Parametrize-Then-Discretize $\zeta$-Methods

Residual-based parametrize-then-discretize $\zeta$-method global error analysis from Eddy de Leon
and Caroline Lasser, *Residual-Based Time Discretization on Nonlinear Approximation Manifolds:
Analysis and Gaussian Applications* (`arXiv:2607.15086v1`), Section 4.2, under standard Lean
axioms:
* **Constants & Taylor bounds**: `BddAboveParamMixedDeriv`, `IsCompact.bddAboveParamMixedDeriv`,
  `paramMixedDerivConst`, `paramConditioningConst`, `norm_iteratedFDeriv_apply_const_le`,
  `norm_image_sub_le_paramMixedDerivConst`, `optDiscrParamError`, `globalStepError_succ_optDiscr`,
  `norm_optDiscrParamError_le`.
* **Step & global bounds**: `exists_optDiscr_step_univ`, `norm_step_sub_le_optDiscr`,
  `norm_globalStepError_le_optDiscr`, `norm_sub_le_optDiscr`, `norm_sub_le_optDiscr_univ`,
  `norm_sub_le_optDiscr_of_two_le`.
* **Errata & $L^2(\mathbb{R})$ realizations**: (1) `(Lip)` requires $\lambda(1-\zeta)h \le 1-1/C$
  for $1 < C < 2$, holding as stated for $C \ge 2$ (`norm_sub_le_optDiscr_of_two_le`). (2)
  Bounding $\lVert \dot\theta_k \rVert_p$ via `\label{lem:least}` requires
  $h(1-\zeta)\lambda\gamma_1 < \sigma_0$; without it, even for $C = 2$, $\lambda(1-\zeta)h < 1/C$,
  and $\sigma_0 - h(1-\zeta)\lambda\gamma_1 \ne 0$, the bound fails
  (`exists_optDiscr_stepSize_counterexample`). (3) Over $\mathbb{C}^p$, globally $C^2$ maps with
  bounded first partials on `Set.univ` are affine
  (`iteratedFDeriv_two_eq_zero_of_contDiff_complex_bddAbove`); convex-$\Theta$ nonlinear Gaussian
  realization: `exists_lp_gaussian_optDiscr_error_bound`. -/

public section
namespace Papers.arxiv_2607_15086
open Complex MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

section ParamConstantsAndBounds
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H] {p : ℕ}
/-- Boundedness predicate for `n`-th mixed partial derivatives of `u` over `Θ`. -/
def BddAboveParamMixedDeriv (n : ℕ) (Θ : Set (EuclideanSpace 𝕜 (Fin p)))
    (u : EuclideanSpace 𝕜 (Fin p) → H) : Prop :=
  BddAbove {r : ℝ | ∃ (θ : EuclideanSpace 𝕜 (Fin p)) (_ : θ ∈ Θ) (α : Fin n → Fin p),
    r = ‖iteratedFDeriv 𝕜 n u θ (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖}
lemma bddAboveParamMixedDeriv_def (n : ℕ) (Θ : Set (EuclideanSpace 𝕜 (Fin p)))
    (u : EuclideanSpace 𝕜 (Fin p) → H) : BddAboveParamMixedDeriv n Θ u =
      BddAbove {r : ℝ | ∃ (θ : EuclideanSpace 𝕜 (Fin p)) (_ : θ ∈ Θ) (α : Fin n → Fin p),
        r = ‖iteratedFDeriv 𝕜 n u θ (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖} := by rfl
@[simp, grind =] lemma bddAboveParamMixedDeriv_iff (n : ℕ) (Θ : Set (EuclideanSpace 𝕜 (Fin p)))
    (u : EuclideanSpace 𝕜 (Fin p) → H) : BddAboveParamMixedDeriv n Θ u ↔
      BddAbove {r : ℝ | ∃ (θ : EuclideanSpace 𝕜 (Fin p)) (_ : θ ∈ Θ) (α : Fin n → Fin p),
        r = ‖iteratedFDeriv 𝕜 n u θ (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖} := Iff.rfl
/-- Scaled `n`-th mixed partial-derivative supremum constant `γ_n` of `u` over `Θ`. -/
noncomputable def paramMixedDerivConst (n : ℕ) (Θ : Set (EuclideanSpace 𝕜 (Fin p)))
    (u : EuclideanSpace 𝕜 (Fin p) → H) : ℝ := ((n.factorial : ℝ)⁻¹ * (Real.sqrt (p : ℝ)) ^ n) *
      sSup {r : ℝ | ∃ (θ : EuclideanSpace 𝕜 (Fin p)) (_ : θ ∈ Θ) (α : Fin n → Fin p),
        r = ‖iteratedFDeriv 𝕜 n u θ (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖}
lemma paramMixedDerivConst_def (n : ℕ) (Θ : Set (EuclideanSpace 𝕜 (Fin p)))
    (u : EuclideanSpace 𝕜 (Fin p) → H) : paramMixedDerivConst n Θ u =
      ((n.factorial : ℝ)⁻¹ * (Real.sqrt (p : ℝ)) ^ n) *
        sSup {r : ℝ | ∃ (θ : EuclideanSpace 𝕜 (Fin p)) (_ : θ ∈ Θ) (α : Fin n → Fin p),
          r = ‖iteratedFDeriv 𝕜 n u θ (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖} := by rfl
lemma paramMixedDerivConst_nonneg (n : ℕ) (Θ : Set (EuclideanSpace 𝕜 (Fin p)))
    (u : EuclideanSpace 𝕜 (Fin p) → H) : 0 ≤ paramMixedDerivConst n Θ u :=
  mul_nonneg (by positivity) (Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _)
variable {Θ : Set (EuclideanSpace 𝕜 (Fin p))} {u : EuclideanSpace 𝕜 (Fin p) → H}
/-- On a compact set `Θ`, any `C^n` map `u` has bounded `n`-th mixed partial derivatives. -/
theorem IsCompact.bddAboveParamMixedDeriv {n : ℕ} (hΘ : IsCompact Θ) (hu : ContDiff 𝕜 n u) :
    BddAboveParamMixedDeriv n Θ u := by
  obtain ⟨M, hM⟩ := (hΘ.image (hu.continuous_iteratedFDeriv' (m := n)).norm).bddAbove
  refine (bddAboveParamMixedDeriv_iff n Θ u).mpr ⟨M, fun _ ⟨θ, hθ, α, hr⟩ ↦ hr ▸ ?_⟩
  have hle := (iteratedFDeriv 𝕜 n u θ).le_opNorm (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))
  rw [Finset.prod_eq_one fun j _ ↦ by simp [EuclideanSpace.orthonormal_single.1 (α j)],
    mul_one] at hle; exact hle.trans (hM ⟨θ, hθ, rfl⟩)
private lemma paramMixedDerivConst_le_of_forall {n : ℕ} {θ₀ : EuclideanSpace 𝕜 (Fin p)}
    (hθ₀ : θ₀ ∈ Θ) (α₀ : Fin n → Fin p) {M : ℝ} (hM : ∀ θ ∈ Θ, ∀ α : Fin n → Fin p,
      ‖iteratedFDeriv 𝕜 n u θ (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖ ≤ M) :
    paramMixedDerivConst n Θ u ≤ ((n.factorial : ℝ)⁻¹ * (Real.sqrt (p : ℝ)) ^ n) * M :=
  mul_le_mul_of_nonneg_left (csSup_le ⟨_, ⟨θ₀, hθ₀, α₀, rfl⟩⟩ fun _ ⟨θ, hθ, α, hr⟩ ↦
    hr ▸ hM θ hθ α) (by positivity)
private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace 𝕜 (Fin p)) :
    v = ∑ i : Fin p, v i • EuclideanSpace.single i (1 : 𝕜) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]
private lemma norm_euclideanSingle (i : Fin p) (c : 𝕜) : ‖EuclideanSpace.single i c‖ = ‖c‖ := by
  rw [show EuclideanSpace.single i c = c • EuclideanSpace.single i (1 : 𝕜) by
    ext j; simp [EuclideanSpace.single]]
  rw [norm_smul, EuclideanSpace.orthonormal_single.1 i, mul_one]
private lemma norm_coord_le (ϑ : EuclideanSpace 𝕜 (Fin p)) (i : Fin p) : ‖ϑ i‖ ≤ ‖ϑ‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (EuclideanSpace.norm_sq_eq ϑ ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ϑ j‖) (Finset.mem_univ i))
private lemma sum_norm_le_sqrt_mul_norm (v : EuclideanSpace 𝕜 (Fin p)) :
    (∑ i : Fin p, ‖v i‖) ≤ Real.sqrt (p : ℝ) * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin p ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← EuclideanSpace.norm_sq_eq] at hcs
  rw [show (p : ℝ) * ‖v‖ ^ 2 = (Real.sqrt (p : ℝ) * ‖v‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]] at hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)) (by positivity)).mp hcs
/-- Homogeneous `n`-th directional derivative bound along `v` via `paramMixedDerivConst`. -/
theorem norm_iteratedFDeriv_apply_const_le (n : ℕ) {θ : EuclideanSpace 𝕜 (Fin p)} (hθ : θ ∈ Θ)
    (hbdd : BddAboveParamMixedDeriv n Θ u) (v : EuclideanSpace 𝕜 (Fin p)) :
    ‖iteratedFDeriv 𝕜 n u θ (fun _ ↦ v)‖ ≤ (n.factorial : ℝ) * paramMixedDerivConst n Θ u *
      ‖v‖ ^ n := by
  let S : Set ℝ := {r : ℝ | ∃ (θ' : EuclideanSpace 𝕜 (Fin p)) (_ : θ' ∈ Θ) (α : Fin n → Fin p),
    r = ‖iteratedFDeriv 𝕜 n u θ' (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜))‖}
  let L := iteratedFDeriv 𝕜 n u θ; have hexpand : L (fun _ ↦ v) = ∑ α : Fin n → Fin p,
      (∏ j : Fin n, v (α j)) • L (fun j ↦ EuclideanSpace.single (α j) (1 : 𝕜)) := by
    conv_lhs => rw [show (fun _ : Fin n ↦ v) = fun _ ↦ ∑ i, v i • EuclideanSpace.single i (1 : 𝕜)
      from funext fun _ ↦ euclideanSpace_eq_sum_single v]
    rw [L.map_sum]; exact Finset.sum_congr rfl fun α _ ↦ L.map_smul_univ _ _
  have hsum_prod : (∑ α : Fin n → Fin p, ∏ j : Fin n, ‖v (α j)‖) = (∑ i : Fin p, ‖v i‖) ^ n := by
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin n) (i : Fin p) ↦ ‖v i‖)).symm
  have hpow : (∑ i : Fin p, ‖v i‖) ^ n ≤ (Real.sqrt (p : ℝ)) ^ n * ‖v‖ ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (sum_norm_le_sqrt_mul_norm v) n
  have hS0 : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc ‖L (fun _ ↦ v)‖ ≤ ∑ α : Fin n → Fin p, (∏ j : Fin n, ‖v (α j)‖) * sSup S :=
        (hexpand ▸ norm_sum_le _ _).trans <| Finset.sum_le_sum fun α _ ↦ by
          rw [norm_smul, norm_prod]; exact mul_le_mul_of_nonneg_left (le_csSup
            ((bddAboveParamMixedDeriv_iff n Θ u).mp hbdd) ⟨θ, hθ, α, rfl⟩) (by positivity)
    _ = (∑ i : Fin p, ‖v i‖) ^ n * sSup S := by rw [← Finset.sum_mul, hsum_prod]
    _ ≤ ((Real.sqrt (p : ℝ)) ^ n * ‖v‖ ^ n) * sSup S := mul_le_mul_of_nonneg_right hpow hS0
    _ = (n.factorial : ℝ) * paramMixedDerivConst n Θ u * ‖v‖ ^ n := by
        rw [paramMixedDerivConst_def]; change _ = (n.factorial : ℝ) * (((n.factorial : ℝ)⁻¹ *
          (Real.sqrt (p : ℝ)) ^ n) * sSup S) * ‖v‖ ^ n; field_simp [hfac_ne]
/-- First-order directional derivative bound `‖fderiv 𝕜 u θ v‖ ≤ γ₁ * ‖v‖` for `θ ∈ Θ`. -/
theorem norm_fderiv_apply_le_paramMixedDerivConst {θ : EuclideanSpace 𝕜 (Fin p)} (hθ : θ ∈ Θ)
    (hbdd : BddAboveParamMixedDeriv 1 Θ u) (v : EuclideanSpace 𝕜 (Fin p)) :
    ‖fderiv 𝕜 u θ v‖ ≤ paramMixedDerivConst 1 Θ u * ‖v‖ := by
  simpa [iteratedFDeriv_one_apply] using norm_iteratedFDeriv_apply_const_le 1 hθ hbdd v
lemma norm_fderiv_le_paramMixedDerivConst {θ : EuclideanSpace 𝕜 (Fin p)} (hθ : θ ∈ Θ)
    (hbdd : BddAboveParamMixedDeriv 1 Θ u) : ‖fderiv 𝕜 u θ‖ ≤ paramMixedDerivConst 1 Θ u :=
  (fderiv 𝕜 u θ).opNorm_le_bound (paramMixedDerivConst_nonneg 1 Θ u)
    (norm_fderiv_apply_le_paramMixedDerivConst hθ hbdd)
/-- Mean-value Lipschitz estimate `‖u θ₂ - u θ₁‖ ≤ γ₁ * ‖θ₂ - θ₁‖` on convex `Θ`. -/
theorem norm_image_sub_le_paramMixedDerivConst (hΘ : Convex ℝ Θ)
    (hu : ∀ θ ∈ Θ, DifferentiableAt 𝕜 u θ) (hbdd : BddAboveParamMixedDeriv 1 Θ u)
    {θ₁ θ₂ : EuclideanSpace 𝕜 (Fin p)} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖u θ₂ - u θ₁‖ ≤ paramMixedDerivConst 1 Θ u * ‖θ₂ - θ₁‖ :=
  hΘ.norm_image_sub_le_of_norm_fderiv_le
    hu (fun _ hθ ↦ norm_fderiv_le_paramMixedDerivConst hθ hbdd) hθ₁ hθ₂
end ParamConstantsAndBounds
/-- Parametric tangent-space conditioning error constant. -/
noncomputable def paramConditioningConst (s : ℕ) (m σ₀ h ζ lam γ₁ γ_succ : ℝ) : ℝ :=
  2 * γ_succ * (2 * m / (σ₀ - h * (1 - ζ) * lam * γ₁)) ^ (s + 1)
lemma paramConditioningConst_def (s : ℕ) (m σ₀ h ζ lam γ₁ γ_succ : ℝ) :
    paramConditioningConst s m σ₀ h ζ lam γ₁ γ_succ =
      2 * γ_succ * (2 * m / (σ₀ - h * (1 - ζ) * lam * γ₁)) ^ (s + 1) := by rfl
@[simp, grind =] lemma paramConditioningConst_one (m σ₀ h ζ lam γ₁ γ₂ : ℝ) :
    paramConditioningConst 1 m σ₀ h ζ lam γ₁ γ₂ =
      2 * γ₂ * (2 * m / (σ₀ - h * (1 - ζ) * lam * γ₁)) ^ 2 := by rfl
@[simp, grind =] lemma paramConditioningConst_two (m σ₀ h ζ lam γ₁ γ₃ : ℝ) :
    paramConditioningConst 2 m σ₀ h ζ lam γ₁ γ₃ =
      2 * γ₃ * (2 * m / (σ₀ - h * (1 - ζ) * lam * γ₁)) ^ 3 := by rfl
lemma paramConditioningConst_nonneg (s : ℕ) {m σ₀ h ζ lam γ₁ γ_succ : ℝ} (hγ : 0 ≤ γ_succ)
    (hm : 0 ≤ m) (hstep : h * (1 - ζ) * lam * γ₁ < σ₀) :
    0 ≤ paramConditioningConst s m σ₀ h ζ lam γ₁ γ_succ := by
  rw [paramConditioningConst_def]; have := sub_pos.mpr hstep; positivity
section LinearizationAndTaylor
variable {𝕜 P H : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
/-- Tangent-space linearization error of the parametrize-then-discretize `ζ`-method. -/
noncomputable def optDiscrParamError (u : P → H) (ζ : ℝ) (θ_k θ_next : P) : H :=
  ((ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ_next) (θ_next - θ_k) -
    (u θ_next - u θ_k)
lemma optDiscrParamError_def (u : P → H) (ζ : ℝ) (θ_k θ_next : P) :
    optDiscrParamError (𝕜 := 𝕜) u ζ θ_k θ_next = ((ζ : 𝕜) • fderiv 𝕜 u θ_k +
      ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ_next) (θ_next - θ_k) - (u θ_next - u θ_k) := by rfl
@[simp, grind =] lemma optDiscrParamError_one (u : P → H) (θ_k θ_next : P) :
    optDiscrParamError (𝕜 := 𝕜) u 1 θ_k θ_next =
      fderiv 𝕜 u θ_k (θ_next - θ_k) - (u θ_next - u θ_k) := by simp [optDiscrParamError_def]
@[simp, grind =] lemma optDiscrParamError_zero (u : P → H) (θ_k θ_next : P) :
    optDiscrParamError (𝕜 := 𝕜) u 0 θ_k θ_next =
      fderiv 𝕜 u θ_next (θ_next - θ_k) - (u θ_next - u θ_k) := by simp [optDiscrParamError_def]
@[simp, grind =] lemma optDiscrParamError_self (u : P → H) (ζ : ℝ) (θ : P) :
    optDiscrParamError (𝕜 := 𝕜) u ζ θ θ = 0 := by simp [optDiscrParamError_def]
variable [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
/-- Exact decomposition `optDiscrResidual = discrOptResidual + optDiscrParamError`. -/
theorem optDiscrResidual_eq_discrOptResidual_add_paramError (u : P → H) (f : ℝ → H → H)
    (ζ h t_k : ℝ) (θ_k θ_next : P) : optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ_next =
      discrOptResidual u f ζ h t_k θ_k θ_next + optDiscrParamError (𝕜 := 𝕜) u ζ θ_k θ_next := by
  rw [optDiscrResidual_def, discrOptResidual_def, optDiscrParamError_def]
  simp only [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]; abel
/-- Exact single-step global error recursion for the parametrize-then-discretize `ζ`-method. -/
theorem globalStepError_succ_optDiscr (f : ℝ → H → H) (ψ : ℝ → H) (u : P → H) (ζ h : ℝ)
    (θ : ℕ → P) (k : ℕ) : globalStepError ψ u h θ (k + 1) = globalStepError ψ u h θ k +
      (ζ * h) • (f (timeGrid h k) (ψ (timeGrid h k)) - f (timeGrid h k) (u (θ k))) +
      ((1 - ζ) * h) • (f (timeGrid h (k + 1)) (ψ (timeGrid h (k + 1))) -
        f (timeGrid h (k + 1)) (u (θ (k + 1)))) + zetaLocalError f ψ ζ h (timeGrid h k) -
      optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h k) (θ k) (θ (k + 1)) +
      optDiscrParamError (𝕜 := 𝕜) u ζ (θ k) (θ (k + 1)) := by
  rw [globalStepError_succ_discrOpt f ψ u ζ h θ k,
    optDiscrResidual_eq_discrOptResidual_add_paramError (𝕜 := 𝕜)]; abel
private lemma hasDerivAt_iteratedFDeriv_line {p n m : ℕ} {u : EuclideanSpace 𝕜 (Fin p) → H}
    (hu : ContDiff 𝕜 n u) (hm : m < n) (θ_k δ : EuclideanSpace 𝕜 (Fin p)) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ iteratedFDeriv 𝕜 m u (θ_k + t • δ) (fun _ ↦ δ))
      (iteratedFDeriv 𝕜 (m + 1) u (θ_k + τ • δ) (fun _ ↦ δ)) τ := by
  have hline : HasDerivAt (fun t : ℝ ↦ θ_k + t • δ) δ τ := by
    simpa [one_smul] using ((hasDerivAt_id τ).smul_const δ).const_add θ_k
  have hfderiv := ((hu.differentiable_iteratedFDeriv (by exact_mod_cast hm))
    (θ_k + τ • δ)).hasFDerivAt; rw [fderiv_iteratedFDeriv, Function.comp_apply] at hfderiv
  let ev := ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin m ↦ EuclideanSpace 𝕜 (Fin p)) H
    (fun _ ↦ δ); simpa [Function.comp_def, ev, continuousMultilinearCurryLeftEquiv_apply,
    show Fin.cons δ (fun _ : Fin m ↦ δ) = fun _ : Fin (m + 1) ↦ δ from funext fun j ↦
      Fin.cases rfl (fun _ ↦ rfl) j] using (ev.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ
        ((hfderiv.restrictScalars ℝ).comp_hasDerivAt τ hline)
private lemma iteratedDeriv_line_eq {p : ℕ} {u : EuclideanSpace 𝕜 (Fin p) → H}
    (θ_k δ : EuclideanSpace 𝕜 (Fin p)) : ∀ {n m : ℕ}, ContDiff 𝕜 n u → m ≤ n → ∀ τ : ℝ,
      iteratedDeriv m (fun t : ℝ ↦ u (θ_k + t • δ)) τ =
        iteratedFDeriv 𝕜 m u (θ_k + τ • δ) (fun _ ↦ δ)
  | _, 0, _, _, _ => by simp
  | _, m + 1, hu, hm, τ => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_line_eq θ_k δ hu (Nat.le_of_succ_le hm))]
    exact (hasDerivAt_iteratedFDeriv_line hu hm θ_k δ τ).deriv
/-- Second- and third-order Taylor remainder bound for `optDiscrParamError` on convex `Θ`. -/
theorem norm_optDiscrParamError_le [CompleteSpace H] {p s : ℕ}
    {Θ : Set (EuclideanSpace 𝕜 (Fin p))} (hΘ : Convex ℝ Θ) {u : EuclideanSpace 𝕜 (Fin p) → H}
    {ζ : ℝ} {θ_k θ_next : EuclideanSpace 𝕜 (Fin p)} (hθ_k : θ_k ∈ Θ) (hθ_next : θ_next ∈ Θ)
    (hζ : ζ ∈ Icc 0 1) (hs : s ∈ ({1, 2} : Set ℕ)) (hmid : s = 2 → ζ = 1 / 2)
    (hu : ContDiff 𝕜 (s + 1 : ℕ) u) (hbdd : BddAboveParamMixedDeriv (s + 1) Θ u) :
    ‖optDiscrParamError (𝕜 := 𝕜) u ζ θ_k θ_next‖ ≤
      2 * paramMixedDerivConst (s + 1) Θ u * ‖θ_next - θ_k‖ ^ (s + 1) := by
  let δ := θ_next - θ_k; let g : ℝ → H := fun τ ↦ u (θ_k + τ • δ)
  have hg_smooth : ContDiff ℝ (s + 1 : ℕ) g :=
    (hu.restrict_scalars ℝ).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hmem_seg : ∀ τ ∈ Icc (0 : ℝ) 1, θ_k + τ • δ ∈ Θ := fun τ hτ ↦ by
    simpa only [δ, sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, add_sub_assoc] using
      hΘ hθ_k hθ_next (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hg_deriv (τ : ℝ) : HasDerivAt g (fderiv 𝕜 u (θ_k + τ • δ) δ) τ := by
    simpa [g, iteratedFDeriv_one_apply] using
      hasDerivAt_iteratedFDeriv_line hu (Nat.zero_lt_succ s) θ_k δ τ
  have hf_ode : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((fun s _ ↦ deriv g s) t (g t)) (Icc 0 1) t :=
    fun t _ ↦ (hg_deriv t).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hsup_le : sSup ((fun t ↦ ‖iteratedDeriv (s + 1) g t‖) '' Icc 0 1) ≤
      ((s + 1).factorial : ℝ) * paramMixedDerivConst (s + 1) Θ u * ‖δ‖ ^ (s + 1) :=
    csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨τ, hτ, hr⟩ ↦ hr ▸ by
      dsimp only [g]; rw [iteratedDeriv_line_eq θ_k δ hu le_rfl τ]
      exact norm_iteratedFDeriv_apply_const_le (s + 1) (hmem_seg τ hτ) hbdd δ
  rw [show optDiscrParamError (𝕜 := 𝕜) u ζ θ_k θ_next =
      -zetaLocalError (fun t _ ↦ deriv g t) g ζ 1 ((0 : ℕ) * 1) by
    rw [Nat.cast_zero, zero_mul, zetaLocalError_def, zero_add, one_smul, optDiscrParamError_def,
      (hg_deriv 0).deriv, (hg_deriv 1).deriv]
    simp only [g, zero_smul, add_zero, one_smul, add_sub_cancel, add_apply, smul_apply,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), δ]; abel, norm_neg]; rcases hs with rfl | hs2
  · have hloc := norm_zetaLocalError_le_firstOrder_of_contDiff (f := fun t _ ↦ deriv g t)
      (ψ := g) (ζ := ζ) zero_lt_one zero_lt_one hg_smooth hf_ode (k := 0) (by norm_num)
    have habs : |1 / 2 - ζ| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    have hfac2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    refine hloc.trans ((?_) : _ ≤ 2 * paramMixedDerivConst 2 Θ u * ‖δ‖ ^ 2)
    rw [one_pow, mul_one, hfac2] at *; exact (mul_le_mul (by linarith) hsup_le
      (Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · obtain rfl : s = 2 := mem_singleton_iff.mp hs2; rw [hmid rfl]
    have hloc := norm_zetaLocalError_midpoint_le_thirdOrder_of_contDiff (f := fun t _ ↦ deriv g t)
      (ψ := g) zero_lt_one zero_lt_one hg_smooth hf_ode (k := 0) (by norm_num)
    have hγ3_0 := mul_nonneg (paramMixedDerivConst_nonneg 3 Θ u) (by positivity : 0 ≤ ‖δ‖ ^ 3)
    have hfac3 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3] at hsup_le; dsimp only [Nat.reduceAdd, δ] at hsup_le hγ3_0 ⊢
    rw [one_pow, mul_one] at hloc; linarith
end LinearizationAndTaylor
section StepAndGlobalBounds
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {p : ℕ}
  {Θ : Set (EuclideanSpace 𝕜 (Fin p))} {u : EuclideanSpace 𝕜 (Fin p) → H} {f : ℝ → H → H}
  {ζ h t_k lam m σ₀ : ℝ} {θ_k θ_next : EuclideanSpace 𝕜 (Fin p)}
private lemma lam_nonneg_of_optDiscr_hyps (hp : 0 < p) (hθ_k : θ_k ∈ Θ)
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hsv : ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, σ₀ ≤
      (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hstep : h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u < σ₀) : 0 ≤ lam := by
  by_cases hne : ∃ x : H, x ≠ 0
  · obtain ⟨x, hx⟩ := hne; have hl := hLip 0 x 0; rw [sub_zero] at hl
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hl) (norm_pos_iff.mpr hx)
  · push Not at hne; have hle0 := paramMixedDerivConst_le_of_forall (u := u) (n := 1) hθ_k
      (fun _ ↦ ⟨0, hp⟩) (M := 0) fun θ _ _ ↦ by rw [hne (iteratedFDeriv 𝕜 1 u θ _), norm_zero]
    rw [mul_zero] at hle0; rw [le_antisymm hle0 (paramMixedDerivConst_nonneg 1 Θ u), mul_zero]
      at hstep; let T_op := (ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ_k
    have hcoer := (le_singularValue_last_iff hp hstep.le T_op).mp (hsv θ_k hθ_k θ_k hθ_k)
      (EuclideanSpace.single ⟨0, hp⟩ (1 : 𝕜))
    rw [norm_euclideanSingle, norm_one, mul_one, hne (T_op _), norm_zero] at hcoer
    exact absurd hstep (not_lt_of_ge hcoer)
private lemma norm_comp_param_sub_le (hΘ : Convex ℝ Θ) {t : ℝ} (hlam : 0 ≤ lam)
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hu : ContDiff 𝕜 1 u)
    (hbdd : BddAboveParamMixedDeriv 1 Θ u) {θ₁ θ₂ : EuclideanSpace 𝕜 (Fin p)} (hθ₁ : θ₁ ∈ Θ)
    (hθ₂ : θ₂ ∈ Θ) : ‖f t (u θ₁) - f t (u θ₂)‖ ≤ lam * paramMixedDerivConst 1 Θ u * ‖θ₁ - θ₂‖ :=
  (hLip t (u θ₁) (u θ₂)).trans <| (mul_le_mul_of_nonneg_left
    (norm_image_sub_le_paramMixedDerivConst hΘ (fun θ _ ↦ hu.differentiable one_ne_zero θ)
      hbdd hθ₂ hθ₁) hlam).trans_eq (mul_assoc _ _ _).symm
variable [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
/-- Existence of a global residual-minimizing step `θ_next ∈ Set.univ` under
`h * (1 - ζ) * lam * γ₁ < σ₀`. -/
theorem exists_optDiscr_step_univ (hp : 0 < p) (θ_k : EuclideanSpace 𝕜 (Fin p)) (hζ : ζ ∈ Icc 0 1)
    (hh : 0 ≤ h) (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hsv : ∀ ϑ₁ ϑ₂, σ₀ ≤
      (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hu : ContDiff 𝕜 1 u) (hbdd : BddAboveParamMixedDeriv 1 univ u)
    (hstep : h * (1 - ζ) * lam * paramMixedDerivConst 1 univ u < σ₀) :
    ∃ θ_next, IsResidualMinStep (optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k) univ θ_next := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · exact ⟨θ_k, isResidualMinStep_of_eq_zero (mem_univ θ_k) (by simp [optDiscrResidual_def])⟩
  · have hlam0 := lam_nonneg_of_optDiscr_hyps hp (mem_univ θ_k) hLip (fun ϑ₁ _ ϑ₂ _ ↦ hsv ϑ₁ ϑ₂)
      hstep
    have hζ1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ.2; have hγ1 := paramMixedDerivConst_nonneg 1 univ u
    let L_val : ℝ := (1 - ζ) * lam * paramMixedDerivConst 1 univ u
    let A := fun η ↦ (ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u (θ_k + η)
    let b := fun η ↦ (ζ : 𝕜) • f t_k (u θ_k) + ((1 - ζ : ℝ) : 𝕜) • f (t_k + h) (u (θ_k + η))
    have hA_cont : Continuous A := continuous_const.add (((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add continuous_id)).const_smul ((1 - ζ : ℝ) : 𝕜))
    have hb_lip : LipschitzWith ⟨L_val, by positivity⟩ b :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm]; change ‖b x - b y‖ ≤ L_val * ‖x - y‖
        have hfb := norm_comp_param_sub_le convex_univ (t := t_k + h) hlam0 hLip hu hbdd
          (mem_univ (θ_k + x)) (mem_univ (θ_k + y))
        rw [show (θ_k + x) - (θ_k + y) = x - y by abel] at hfb
        rw [show b x - b y = (1 - ζ) • (f (t_k + h) (u (θ_k + x)) - f (t_k + h) (u (θ_k + y))) by
          dsimp only [b]; simp only [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          rw [add_sub_add_left_eq_sub, ← smul_sub]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ1]
        linarith [mul_le_mul_of_nonneg_left hfb hζ1, show (1 - ζ) * (lam *
          paramMixedDerivConst 1 univ u * ‖x - y‖) = L_val * ‖x - y‖ by dsimp [L_val]; ring]
    obtain ⟨η_min, hη_min⟩ := exists_isMinOn_nonlinearLeastSquares_of_mul_lt hp hA_cont hb_lip
      (fun η ↦ hsv θ_k (θ_k + h • η)) hh_pos.le
      (by change L_val * h < σ₀; dsimp only [L_val]; linarith)
    have hres_scale (η) : ‖optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k (θ_k + h • η)‖ =
        h * ‖A (h • η) η - b (h • η)‖ := by
      rw [optDiscrResidual_def, add_sub_cancel_left]; change ‖A (h • η) (h • η) - (h : 𝕜) • _‖ = _
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) h η, map_smul, ← smul_sub,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
    refine ⟨θ_k + h • η_min, (isResidualMinStep_iff _ _ _).mpr ⟨mem_univ _, fun ϑ _ ↦ ?_⟩⟩
    rw [show ϑ = θ_k + h • (h⁻¹ • (ϑ - θ_k)) by
      rw [smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul, add_sub_cancel],
      hres_scale η_min, hres_scale (h⁻¹ • (ϑ - θ_k))]
    exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hη_min _ (mem_univ _)) hh_pos.le
/-- Step-update norm bound `‖θ_next - θ_k‖ ≤ (2 * m / (σ₀ - h * (1 - ζ) * lam * γ₁)) * h`. -/
theorem norm_step_sub_le_optDiscr (hp : 0 < p) (hΘ : Convex ℝ Θ) (hθ_k : θ_k ∈ Θ)
    (hmin : IsResidualMinStep (optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k) Θ θ_next)
    (hζ : ζ ∈ Icc 0 1) (hh : 0 ≤ h) (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖)
    (hbound_f : ∀ t, ∀ ϑ ∈ Θ, ‖f t (u ϑ)‖ ≤ m) (hsv : ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, σ₀ ≤
      (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hu : ContDiff 𝕜 1 u) (hbdd : BddAboveParamMixedDeriv 1 Θ u)
    (hstep : h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u < σ₀) :
    ‖θ_next - θ_k‖ ≤ (2 * m / (σ₀ - h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u)) * h := by
  let δ := θ_next - θ_k; let γ₁ := paramMixedDerivConst 1 Θ u
  have hθ_next := hmin.mem; have hlam0 := lam_nonneg_of_optDiscr_hyps hp hθ_k hLip hsv hstep
  have hζ1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ.2; have hγ1_0 := paramMixedDerivConst_nonneg 1 Θ u
  let T_op := (ζ : 𝕜) • fderiv 𝕜 u θ_k + ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u θ_next
  have hcoer : σ₀ * ‖δ‖ ≤ ‖T_op δ‖ := (le_singularValue_last_iff hp
    ((by positivity : 0 ≤ h * (1 - ζ) * lam * γ₁).trans hstep.le) T_op).mp
      (hsv θ_k hθ_k θ_next hθ_next) δ
  let b_curr : H := ζ • f t_k (u θ_k) + (1 - ζ) • f (t_k + h) (u θ_k)
  let b_next : H := ζ • f t_k (u θ_k) + (1 - ζ) • f (t_k + h) (u θ_next)
  have hb_curr_le : ‖b_curr‖ ≤ m := by
    have h1 := norm_add_le (ζ • f t_k (u θ_k)) ((1 - ζ) • f (t_k + h) (u θ_k))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hζ.1,
      abs_of_nonneg hζ1] at h1; linarith [mul_le_mul_of_nonneg_left (hbound_f t_k θ_k hθ_k) hζ.1,
      mul_le_mul_of_nonneg_left (hbound_f (t_k + h) θ_k hθ_k) hζ1]
  have hr_next_le : ‖optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ_next‖ ≤ h * m :=
    (hmin.norm_le hθ_k).trans <| by
      rw [show optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ_k = -(h • b_curr) by
        rw [optDiscrResidual_def, sub_self, map_zero, zero_sub]
        simp only [← RCLike.real_smul_eq_coe_smul (K := 𝕜), b_curr],
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left hb_curr_le hh
  have hb_next_le : ‖b_next‖ ≤ m + (1 - ζ) * lam * γ₁ * ‖δ‖ := by
    have hfb := norm_comp_param_sub_le hΘ (t := t_k + h) hlam0 hLip hu hbdd hθ_next hθ_k
    have hinc := norm_add_le b_curr (b_next - b_curr); rw [add_sub_cancel] at hinc
    rw [show b_next - b_curr = (1 - ζ) • (f (t_k + h) (u θ_next) - f (t_k + h) (u θ_k)) by
      dsimp only [b_next, b_curr]; rw [add_sub_add_left_eq_sub, ← smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hζ1] at hinc
    linarith [mul_le_mul_of_nonneg_left hfb hζ1]
  have htri : ‖T_op δ‖ ≤ ‖optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ_next‖ + h * ‖b_next‖ := by
    have heq : T_op δ = optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ_next + h • b_next := by
      rw [optDiscrResidual_def]; simp only [← RCLike.real_smul_eq_coe_smul (K := 𝕜), T_op, δ,
        b_next]; abel
    simpa [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh] using
      norm_add_le (optDiscrResidual (𝕜 := 𝕜) u f ζ h t_k θ_k θ_next) (h • b_next)
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀' (sub_pos.mpr hstep)).mpr
    (by linarith [mul_le_mul_of_nonneg_left hb_next_le hh])
section GlobalErrorTheorems
variable [CompleteSpace H] {s : ℕ} {ψ : ℝ → H} {T C : ℝ} {θ : ℕ → EuclideanSpace 𝕜 (Fin p)}
/-- Global error bound for the parametrize-then-discretize `ζ`-method on convex `Θ`. -/
theorem norm_globalStepError_le_optDiscr {N k : ℕ} (hp : 0 < p) (hT : 0 < T) (hh : 0 < h)
    (hlam : 0 < lam) (hm : 0 < m) (hC : 1 < C) (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Icc 0 1)
    (hmid : s = 2 → ζ = 1 / 2) (hstep_lip : lam * (1 - ζ) * h ≤ 1 - 1 / C)
    (hstep_coer : h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u < σ₀) (hΘ : Convex ℝ Θ)
    (hθ0 : θ 0 ∈ Θ) (hmin : ∀ j < N, IsResidualMinStep
      (optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j)) Θ (θ (j + 1)))
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hbound_f : ∀ t, ∀ ϑ ∈ Θ, ‖f t (u ϑ)‖ ≤ m)
    (hsv : ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, σ₀ ≤ (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ +
      ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hu : ContDiff 𝕜 (s + 1 : ℕ) u) (hbdd1 : BddAboveParamMixedDeriv 1 Θ u)
    (hbdds : BddAboveParamMixedDeriv (s + 1) Θ u) (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 T) t) (hN : (N : ℝ) * h ≤ T)
    (hk : k ≤ N) : ‖globalStepError ψ u h θ k‖ ≤ Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
      (Real.exp (C * lam * T) / lam) * (maxResidualNorm
        (fun j ϑ ↦ optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j) ϑ) θ N / h +
          (zetaTimeConst s ζ T ψ + paramConditioningConst s m σ₀ h ζ lam
            (paramMixedDerivConst 1 Θ u) (paramMixedDerivConst (s + 1) Θ u)) * h ^ s) := by
  have hθ_mem : ∀ j ≤ N, θ j ∈ Θ := fun j hj ↦ by
    induction j with | zero => exact hθ0 | succ j _ => exact (hmin j (Nat.lt_of_succ_le hj)).mem
  have hs_pos : 1 ≤ s := by rcases hs with rfl | h2; exacts [le_rfl, (by simp_all : 1 ≤ s)]
  have hu1 : ContDiff 𝕜 1 u := hu.of_le (by exact_mod_cast Nat.le_succ_of_le hs_pos)
  let rOpt := fun j ϑ ↦ optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j) ϑ
  let rDiscr := fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ
  let cs' := paramConditioningConst s m σ₀ h ζ lam (paramMixedDerivConst 1 Θ u)
    (paramMixedDerivConst (s + 1) Θ u)
  have hcs'0 := paramConditioningConst_nonneg s (paramMixedDerivConst_nonneg (s + 1) Θ u) hm.le
    hstep_coer
  have hmax_discr : maxResidualNorm rDiscr θ N ≤ maxResidualNorm rOpt θ N + cs' * h ^ (s + 1) :=
    (maxResidualNorm_le_iff (add_nonneg (maxResidualNorm_nonneg rOpt θ N)
      (mul_nonneg hcs'0 (by positivity)))).mpr fun j hj ↦ by
      have hj_mem := hθ_mem j (le_of_lt hj); have hj1_mem := hθ_mem (j + 1) (Nat.succ_le_of_lt hj)
      have hp_bound : ‖optDiscrParamError (𝕜 := 𝕜) u ζ (θ j) (θ (j + 1))‖ ≤ cs' * h ^ (s + 1) :=
        (norm_optDiscrParamError_le hΘ hj_mem hj1_mem hζ hs hmid hu hbdds).trans <|
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
            (norm_step_sub_le_optDiscr hp hΘ hj_mem (hmin j hj) hζ hh.le hLip hbound_f hsv hu1
              hbdd1 hstep_coer) (s + 1)) (mul_nonneg zero_le_two
                (paramMixedDerivConst_nonneg (s + 1) Θ u))).trans_eq
            (by dsimp only [cs']; rw [paramConditioningConst_def, mul_pow]; ring)
      exact (show rDiscr j (θ (j + 1)) = rOpt j (θ (j + 1)) - optDiscrParamError (𝕜 := 𝕜) u ζ
          (θ j) (θ (j + 1)) by dsimp only [rDiscr, rOpt]; rw [
            optDiscrResidual_eq_discrOptResidual_add_paramError (𝕜 := 𝕜), add_sub_cancel_right]) ▸
        (norm_sub_le _ _).trans (add_le_add (norm_le_maxResidualNorm rOpt θ hj) hp_bound)
  refine (norm_globalStepError_le_discrOpt_lip (u := u) (θ := θ) hT hh hlam hC hs hζ hmid
    hstep_lip hLip hψ hf hN hk).trans ((by gcongr : _ ≤ Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
      (Real.exp (C * lam * T) / lam) * ((maxResidualNorm rOpt θ N + cs' * h ^ (s + 1)) / h +
        zetaTimeConst s ζ T ψ * h ^ s)).trans_eq
    (by have hh_ne : h ≠ 0 := hh.ne'; rw [pow_succ]; field_simp; ring))
/-- Direct formulation of `norm_globalStepError_le_optDiscr` over `Nat.floor (T / h)` steps. -/
theorem norm_sub_le_optDiscr {k : ℕ} (hp : 0 < p) (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam)
    (hm : 0 < m) (hC : 1 < C) (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Icc 0 1)
    (hmid : s = 2 → ζ = 1 / 2) (hstep_lip : lam * (1 - ζ) * h ≤ 1 - 1 / C)
    (hstep_coer : h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u < σ₀) (hΘ : Convex ℝ Θ)
    (hθ0 : θ 0 ∈ Θ) (hmin : ∀ j < Nat.floor (T / h), IsResidualMinStep
      (optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j)) Θ (θ (j + 1)))
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hbound_f : ∀ t, ∀ ϑ ∈ Θ, ‖f t (u ϑ)‖ ≤ m)
    (hsv : ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, σ₀ ≤ (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ +
      ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hu : ContDiff 𝕜 (s + 1 : ℕ) u) (hbdd1 : BddAboveParamMixedDeriv 1 Θ u)
    (hbdds : BddAboveParamMixedDeriv (s + 1) Θ u) (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) : ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ + (Real.exp (C * lam * T) / lam) *
        (maxResidualNorm (fun j ϑ ↦ optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j) ϑ)
          θ (Nat.floor (T / h)) / h + (zetaTimeConst s ζ T ψ + paramConditioningConst s m σ₀ h ζ
            lam (paramMixedDerivConst 1 Θ u) (paramMixedDerivConst (s + 1) Θ u)) * h ^ s) :=
  (globalStepError_apply ψ u h θ k) ▸
    norm_globalStepError_le_optDiscr hp hT hh hlam hm hC hs hζ hmid hstep_lip hstep_coer hΘ
      hθ0 hmin hLip hbound_f hsv hu hbdd1 hbdds hψ hf
      ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hT.le hh.le)))
      (Nat.le_of_succ_le
        ((Nat.le_floor_iff (div_nonneg hT.le hh.le)).mpr ((le_div_iff₀ hh).mpr hk)))
/-- Global parameter-space (`Θ = Set.univ`) specialization of `norm_sub_le_optDiscr`. -/
theorem norm_sub_le_optDiscr_univ {k : ℕ} (hp : 0 < p) (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam)
    (hm : 0 < m) (hC : 1 < C) (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Icc 0 1)
    (hmid : s = 2 → ζ = 1 / 2) (hstep_lip : lam * (1 - ζ) * h ≤ 1 - 1 / C)
    (hstep_coer : h * (1 - ζ) * lam * paramMixedDerivConst 1 univ u < σ₀)
    (hmin : ∀ j < Nat.floor (T / h), IsResidualMinStep
      (optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j)) univ (θ (j + 1)))
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hbound_f : ∀ t x, ‖f t x‖ ≤ m)
    (hsv : ∀ ϑ₁ ϑ₂, σ₀ ≤ (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ +
      ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hu : ContDiff 𝕜 (s + 1 : ℕ) u) (hbdd1 : BddAboveParamMixedDeriv 1 univ u)
    (hbdds : BddAboveParamMixedDeriv (s + 1) univ u) (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) : ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ + (Real.exp (C * lam * T) / lam) *
        (maxResidualNorm (fun j ϑ ↦ optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j) ϑ)
          θ (Nat.floor (T / h)) / h + (zetaTimeConst s ζ T ψ + paramConditioningConst s m σ₀ h ζ
            lam (paramMixedDerivConst 1 univ u) (paramMixedDerivConst (s + 1) univ u)) * h ^ s) :=
  norm_sub_le_optDiscr hp hT hh hlam hm hC hs hζ hmid hstep_lip hstep_coer convex_univ
    (mem_univ _) hmin hLip (fun t ϑ _ ↦ hbound_f t (u ϑ)) (fun ϑ₁ _ ϑ₂ _ ↦ hsv ϑ₁ ϑ₂) hu hbdd1
    hbdds hψ hf hk
/-- Global error bound of `norm_sub_le_optDiscr` under `2 ≤ C` and `lam * (1 - ζ) * h < 1 / C`. -/
theorem norm_sub_le_optDiscr_of_two_le {k : ℕ} (hp : 0 < p) (hT : 0 < T) (hh : 0 < h)
    (hlam : 0 < lam) (hm : 0 < m) (hC : 2 ≤ C) (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Icc 0 1)
    (hmid : s = 2 → ζ = 1 / 2) (hstep_lip : lam * (1 - ζ) * h < 1 / C)
    (hstep_coer : h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u < σ₀) (hΘ : Convex ℝ Θ)
    (hθ0 : θ 0 ∈ Θ) (hmin : ∀ j < Nat.floor (T / h), IsResidualMinStep
      (optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j)) Θ (θ (j + 1)))
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hbound_f : ∀ t, ∀ ϑ ∈ Θ, ‖f t (u ϑ)‖ ≤ m)
    (hsv : ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, σ₀ ≤ (((ζ : 𝕜) • fderiv 𝕜 u ϑ₁ +
      ((1 - ζ : ℝ) : 𝕜) • fderiv 𝕜 u ϑ₂).singularValue (p - 1) : ℝ))
    (hu : ContDiff 𝕜 (s + 1 : ℕ) u) (hbdd1 : BddAboveParamMixedDeriv 1 Θ u)
    (hbdds : BddAboveParamMixedDeriv (s + 1) Θ u) (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) : ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ + (Real.exp (C * lam * T) / lam) *
        (maxResidualNorm (fun j ϑ ↦ optDiscrResidual (𝕜 := 𝕜) u f ζ h (timeGrid h j) (θ j) ϑ)
          θ (Nat.floor (T / h)) / h + (zetaTimeConst s ζ T ψ + paramConditioningConst s m σ₀ h ζ
            lam (paramMixedDerivConst 1 Θ u) (paramMixedDerivConst (s + 1) Θ u)) * h ^ s) :=
  norm_sub_le_optDiscr hp hT hh hlam hm (by linarith) hs hζ hmid
    (by have := one_div_le_one_div_of_le zero_lt_two hC; linarith) hstep_coer hΘ hθ0 hmin hLip
    hbound_f hsv hu hbdd1 hbdds hψ hf hk
end GlobalErrorTheorems
end StepAndGlobalBounds
section LiouvilleAndLpRealizations
/-- **Banach-space Liouville affine rigidity**: every globally `C^2` map on
`EuclideanSpace ℂ (Fin p)` with bounded first partials on `Set.univ` has `iteratedFDeriv = 0`. -/
theorem iteratedFDeriv_two_eq_zero_of_contDiff_complex_bddAbove {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {p : ℕ} {u : EuclideanSpace ℂ (Fin p) → H}
    (hu : ContDiff ℂ 2 u) (hbdd : BddAboveParamMixedDeriv 1 univ u)
    (θ : EuclideanSpace ℂ (Fin p)) : iteratedFDeriv ℂ 2 u θ = 0 := by
  obtain ⟨M, hM⟩ := (bddAboveParamMixedDeriv_iff 1 univ u).mp hbdd
  have hdiff1 := hu.differentiable_iteratedFDeriv (by norm_num : (1 : WithTop ℕ∞) < (2 : ℕ))
  have hcoord (i : Fin p) (z) :
      fderiv ℂ u z (EuclideanSpace.single i 1) = fderiv ℂ u 0 (EuclideanSpace.single i 1) := by
    let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin 1 ↦ EuclideanSpace ℂ (Fin p)) H
      (fun _ ↦ EuclideanSpace.single i (1 : ℂ))
    simpa [ev, iteratedFDeriv_one_apply] using (ev.differentiable.comp
      hdiff1).apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
        ⟨M, fun _ ⟨w, hw⟩ ↦ hw ▸ hM ⟨w, mem_univ w, fun _ ↦ i, rfl⟩⟩) z 0
  have hfderiv_const : fderiv ℂ u = fun _ ↦ fderiv ℂ u 0 := by
    ext z v; rw [euclideanSpace_eq_sum_single v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, hcoord i z]
  ext m; rw [iteratedFDeriv_two_apply, hfderiv_const, fderiv_const_apply]; rfl
/-- Under `ContDiff ℂ 2 u` and `BddAboveParamMixedDeriv 1 Set.univ u`, `γ₂ = 0` on `Set.univ`. -/
theorem paramMixedDerivConst_two_univ_eq_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℕ} {u : EuclideanSpace ℂ (Fin p) → H} (hu : ContDiff ℂ 2 u)
    (hbdd : BddAboveParamMixedDeriv 1 univ u) : paramMixedDerivConst 2 univ u = 0 := by
  by_cases hp : p = 0; · subst hp; simp [paramMixedDerivConst_def]
  · have hle0 := paramMixedDerivConst_le_of_forall (u := u) (n := 2) (mem_univ 0)
      (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hp⟩) (M := 0) fun θ _ _ ↦ by
        rw [iteratedFDeriv_two_eq_zero_of_contDiff_complex_bddAbove hu hbdd θ]; simp
    rw [mul_zero] at hle0; exact le_antisymm hle0 (paramMixedDerivConst_nonneg 2 univ u)
private lemma projIcc_smul_lipschitz_and_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e : H} (he : ‖e‖ = 1) {m : ℝ} (hm : 0 ≤ m) :
    let hle : -m ≤ m := by linarith
    (∀ x y : H, ‖(projIcc (-m) m hle (RCLike.re ⟪e, x⟫_ℂ) : ℝ) • e -
      (projIcc (-m) m hle (RCLike.re ⟪e, y⟫_ℂ) : ℝ) • e‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x : H, ‖(projIcc (-m) m hle (RCLike.re ⟪e, x⟫_ℂ) : ℝ) • e‖ ≤ m) := by
  intro hle; refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [one_mul, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    refine (abs_projIcc_sub_projIcc hle).trans ?_; rw [← map_sub, ← inner_sub_right]
    simpa [he] using (RCLike.abs_re_le_norm (K := ℂ) ⟪e, x - y⟫_ℂ).trans (norm_inner_le_norm _ _)
  · rw [norm_smul, he, mul_one, Real.norm_eq_abs]; exact abs_le.mpr (projIcc (-m) m hle _).2
private lemma exists_minStep_of_isCompact {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {Θ : Set P} (hΘ : IsCompact Θ) (hne : Θ.Nonempty)
    {u : P → H} (hu : ContDiff ℂ 1 u) {f : ℝ → H → H} (ζ h t_k : ℝ)
    (hf : Continuous (f (t_k + h))) (ϑ_cur : P) :
    ∃ ϑ_next, IsResidualMinStep (optDiscrResidual (𝕜 := ℂ) u f ζ h t_k ϑ_cur) Θ ϑ_next := by
  have hc1 := (continuous_const (y := (ζ : ℂ) • fderiv ℂ u ϑ_cur).add
    ((hu.continuous_fderiv one_ne_zero).const_smul ((1 - ζ : ℝ) : ℂ))).clm_apply
      (continuous_id.sub (continuous_const (y := ϑ_cur)))
  have hc2 := (continuous_const (y := (ζ : ℂ) • f t_k (u ϑ_cur)).add
    ((hf.comp hu.continuous).const_smul ((1 - ζ : ℝ) : ℂ))).const_smul (h : ℂ)
  have hcont : Continuous (fun ϑ ↦ ‖optDiscrResidual (𝕜 := ℂ) u f ζ h t_k ϑ_cur ϑ‖) := by
    convert (hc1.sub hc2).norm using 2; simp [optDiscrResidual_def]
  obtain ⟨ϑ_next, hmem, hmin⟩ := hΘ.exists_isMinOn hne hcont.continuousOn
  exact ⟨ϑ_next, (isResidualMinStep_def _ _ _).mpr ⟨hmem, hmin⟩⟩
private lemma exp_scale_ball_props {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (ha : 0 ≤ a) {g₀ : H} (hg₀ : ‖g₀‖ = 1) :
    let Θ : Set (EuclideanSpace ℂ (Fin 1)) := Metric.closedBall 0 (1 / 4)
    let u : EuclideanSpace ℂ (Fin 1) → H := fun ϑ ↦ ((a : ℂ) * Complex.exp (ϑ 0)) • g₀
    (∀ n : ℕ, ContDiff ℂ n u) ∧ BddAboveParamMixedDeriv 1 Θ u ∧ BddAboveParamMixedDeriv 3 Θ u ∧
    (a ≤ paramMixedDerivConst 1 Θ u ∧ paramMixedDerivConst 1 Θ u ≤ 2 * a) ∧
    a / 2 ≤ paramMixedDerivConst 2 Θ u ∧ a / 6 ≤ paramMixedDerivConst 3 Θ u ∧
    (∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, a / 2 ≤ ((((1 / 2 : ℝ) : ℂ) • fderiv ℂ u ϑ₁ +
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • fderiv ℂ u ϑ₂).singularValue (1 - 1) : ℝ)) := by
  intro Θ u; let φ : ℂ → ℂ := fun z ↦ (a : ℂ) * Complex.exp z
  let L : ℂ →L[ℂ] H := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g₀
  let π : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hφ_cd (n : ℕ) : ContDiff ℂ n φ := contDiff_const.mul Complex.contDiff_exp
  have hu_cd (n : ℕ) : ContDiff ℂ n u := (L.contDiff (n := (n : WithTop ℕ∞))).comp
    ((hφ_cd n).comp (π.contDiff (n := (n : WithTop ℕ∞))))
  have hφ_d : ∀ n : ℕ, iteratedDeriv n φ = φ := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [iteratedDeriv_succ, ih]; exact funext fun z ↦
        ((Complex.hasDerivAt_exp z).const_mul _).deriv
  have hu_df (n : ℕ) (ϑ : EuclideanSpace ℂ (Fin 1)) (m : Fin n → EuclideanSpace ℂ (Fin 1)) :
      iteratedFDeriv ℂ n u ϑ m = ((a : ℂ) * Complex.exp (ϑ 0) * ∏ j, m j 0) • g₀ := by
    have hcomp_cd : ContDiff ℂ n (φ ∘ π) := (hφ_cd n).comp (π.contDiff (n := (n : WithTop ℕ∞)))
    have hL := congrArg (fun M ↦ M m) (L.iteratedFDeriv_comp_left
      (f := φ ∘ π) (x := ϑ) hcomp_cd.contDiffAt le_rfl)
    change iteratedFDeriv ℂ n (L ∘ (φ ∘ π)) ϑ m = _; rw [hL]
    change L (iteratedFDeriv ℂ n (φ ∘ π) ϑ m) = _
    rw [π.iteratedFDeriv_comp_right (hφ_cd n) ϑ le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      show (fun j ↦ π (m j)) = fun j ↦ (m j 0) • (1 : ℂ) from funext fun j ↦ by simp [π],
      (iteratedFDeriv ℂ n φ (π ϑ)).map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv, hφ_d n]
    simp [L, π, φ, mul_comm]
  have hfderiv_u (ϑ v) : fderiv ℂ u ϑ v = ((a : ℂ) * Complex.exp (ϑ 0) * v 0) • g₀ := by
    simpa [iteratedFDeriv_one_apply] using hu_df 1 ϑ (fun _ ↦ v)
  have hbdd (n) : BddAboveParamMixedDeriv n Θ u :=
    IsCompact.bddAboveParamMixedDeriv (isCompact_closedBall 0 (1 / 4)) (hu_cd n)
  have h0_mem : (0 : EuclideanSpace ℂ (Fin 1)) ∈ Θ := Metric.mem_closedBall_self (by norm_num)
  have hexp_q : Real.exp (1 / 4) ≤ 2 := (pow_le_pow_iff_left₀ (Real.exp_nonneg _) zero_le_two
    (by decide : 4 ≠ 0)).mp (by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9])
  have hγ_lo (n : ℕ) : ((n.factorial : ℝ)⁻¹ * 1) * a ≤ paramMixedDerivConst n Θ u := by
    have hn0 : ‖iteratedFDeriv ℂ n u 0 (fun _ ↦ EuclideanSpace.single 0 (1 : ℂ))‖ = a := by
      rw [hu_df n 0]; simp [EuclideanSpace.single, norm_smul, hg₀, abs_of_nonneg ha]
    simpa [paramMixedDerivConst_def, hn0] using mul_le_mul_of_nonneg_left
      (le_csSup ((bddAboveParamMixedDeriv_iff n Θ u).mp (hbdd n)) ⟨0, h0_mem, fun _ ↦ 0, rfl⟩)
      (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹ * (Real.sqrt (1 : ℝ)) ^ n)
  have hγ1_hi : paramMixedDerivConst 1 Θ u ≤ 2 * a := by
    simpa using paramMixedDerivConst_le_of_forall (u := u) h0_mem (fun _ : Fin 1 ↦ 0) (M := 2 * a)
      fun ϑ hϑ α ↦ by
        rw [iteratedFDeriv_one_apply, hfderiv_u, show α 0 = 0 from Subsingleton.elim _ _]
        simp only [EuclideanSpace.single, Fin.isValue, mul_one, norm_smul, hg₀, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, Complex.norm_exp,
          PiLp.single_apply, ↓reduceIte]
        nlinarith [(Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
          ((norm_coord_le ϑ 0).trans (by simpa [Θ] using hϑ)))).trans hexp_q]
  have hsv : ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, a / 2 ≤ ((((1 / 2 : ℝ) : ℂ) • fderiv ℂ u ϑ₁ +
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • fderiv ℂ u ϑ₂).singularValue (1 - 1) : ℝ) := by
    have hsub (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : ‖Complex.exp z - 1‖ ≤ 1 / 2 := by
      have hmv := (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_deriv_le
        (f := Complex.exp) (C := 2) (fun _ _ ↦ Complex.differentiableAt_exp) (fun w hw ↦ by
          rw [Complex.deriv_exp, Complex.norm_exp]; exact (Real.exp_le_exp.mpr
            ((Complex.re_le_norm w).trans (by simpa using hw))).trans hexp_q)
        (Metric.mem_closedBall_self (by norm_num)) (by simpa using hz)
      rw [Complex.exp_zero, sub_zero] at hmv; linarith
    intro ϑ₁ hϑ₁ ϑ₂ hϑ₂; rw [le_singularValue_last_iff zero_lt_one (by positivity)]; intro v
    have hz1 := hsub _ ((norm_coord_le ϑ₁ 0).trans (by simpa [Θ] using hϑ₁))
    have hz2 := hsub _ ((norm_coord_le ϑ₂ 0).trans (by simpa [Θ] using hϑ₂))
    let c : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.exp (ϑ₁ 0) +
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (ϑ₂ 0)
    have htri1 := (show 1 - c = (-1 / 2 : ℂ) * (Complex.exp (ϑ₁ 0) - 1) +
      (-1 / 2 : ℂ) * (Complex.exp (ϑ₂ 0) - 1) by dsimp only [c]; push_cast; ring) ▸ norm_add_le
        ((-1 / 2 : ℂ) * (Complex.exp (ϑ₁ 0) - 1)) ((-1 / 2 : ℂ) * (Complex.exp (ϑ₂ 0) - 1))
    rw [norm_mul, norm_mul, show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri1
    have htri2 := norm_sub_norm_le (1 : ℂ) (1 - c); rw [sub_sub_cancel, norm_one] at htri2
    rw [show (((1 / 2 : ℝ) : ℂ) • fderiv ℂ u ϑ₁ +
        ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • fderiv ℂ u ϑ₂) v = ((a : ℂ) * c * v 0) • g₀ by
      rw [add_apply, smul_apply, smul_apply, hfderiv_u, hfderiv_u, smul_smul, smul_smul,
        ← add_smul]; congr 1; dsimp only [c]; ring, norm_smul, hg₀, mul_one, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, show ‖v‖ = ‖v 0‖ from
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [EuclideanSpace.norm_sq_eq]; simp)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  exact ⟨hu_cd, hbdd 1, hbdd 3, ⟨by simpa [Nat.factorial] using hγ_lo 1, hγ1_hi⟩,
    by have := hγ_lo 2; norm_num [Nat.factorial] at this; linarith,
    by have := hγ_lo 3; norm_num [Nat.factorial] at this; linarith, hsv⟩
/-- Counterexample on `MeasureTheory.Lp ℂ 2 volume` showing that without `h * (1 - ζ) * lam * γ₁ <
σ₀`, even for `2 ≤ C` and `σ₀ - h * (1 - ζ) * lam * γ₁ ≠ 0`, the global error bound fails. -/
theorem exists_optDiscr_stepSize_counterexample :
    ∃ (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (Θ : Set (EuclideanSpace ℂ (Fin 1)))
      (u : EuclideanSpace ℂ (Fin 1) → Lp ℂ 2 (volume : Measure ℝ))
      (θ : ℕ → EuclideanSpace ℂ (Fin 1)) (ζ T h lam m σ₀ C : ℝ) (k : ℕ),
      0 < T ∧ 0 < h ∧ 0 < lam ∧ 0 < m ∧ 0 < σ₀ ∧ 2 ≤ C ∧ ζ = 1 / 2 ∧ lam * (1 - ζ) * h < 1 / C ∧
      1 / C < 1 ∧ σ₀ - h * (1 - ζ) * lam * paramMixedDerivConst 1 Θ u ≠ 0 ∧ Convex ℝ Θ ∧ θ 0 ∈ Θ ∧
      (∀ j < Nat.floor (T / h), IsResidualMinStep
        (optDiscrResidual (𝕜 := ℂ) u f ζ h (timeGrid h j) (θ j)) Θ (θ (j + 1))) ∧
      (∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) ∧ (∀ t x, ‖f t x‖ ≤ m) ∧
      (∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, σ₀ ≤ (((ζ : ℂ) • fderiv ℂ u ϑ₁ +
        ((1 - ζ : ℝ) : ℂ) • fderiv ℂ u ϑ₂).singularValue (1 - 1) : ℝ)) ∧
      ContDiff ℂ 3 u ∧ BddAboveParamMixedDeriv 1 Θ u ∧ BddAboveParamMixedDeriv 3 Θ u ∧
      ContDiffOn ℝ 3 ψ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 T) t) ∧
      ((k + 1 : ℕ) : ℝ) * h ≤ T ∧ Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) * (maxResidualNorm
          (fun j ϑ ↦ optDiscrResidual (𝕜 := ℂ) u f ζ h (timeGrid h j) (θ j) ϑ)
            θ (Nat.floor (T / h)) / h + (zetaTimeConst 2 ζ T ψ + paramConditioningConst 2 m σ₀ h ζ
              lam (paramMixedDerivConst 1 Θ u) (paramMixedDerivConst 3 Θ u)) * h ^ 2) <
        ‖ψ (timeGrid h k) - u (θ k)‖ := by
  obtain ⟨g₀, e₁, hg₀, he₁, horth⟩ : ∃ g₀ e₁ : Lp ℂ 2 (volume : Measure ℝ), ‖g₀‖ = 1 ∧ ‖e₁‖ = 1 ∧
      ⟪e₁, g₀⟫_ℂ = 0 := ⟨TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 1,
    TauCeti.norm_hermiteFunctionLp 0, TauCeti.norm_hermiteFunctionLp 1,
    by simp [TauCeti.inner_hermiteFunctionLp]⟩
  obtain ⟨hu_cd, hbdd1, hbdd3, hγ1_b, _, hγ3_ge, hsv60⟩ :=
    exp_scale_ball_props (a := 60) (by norm_num) hg₀
  let Θ : Set (EuclideanSpace ℂ (Fin 1)) := Metric.closedBall 0 (1 / 4)
  let u := fun ϑ : EuclideanSpace ℂ (Fin 1) ↦ ((60 : ℝ) * Complex.exp (ϑ 0)) • g₀
  let f := fun (_ : ℝ) x ↦ (projIcc (-70 : ℝ) 70 (by norm_num) (RCLike.re ⟪e₁, x⟫_ℂ) : ℝ) • e₁
  let ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun _ ↦ 0; let θ : ℕ → EuclideanSpace ℂ (Fin 1) := 0
  obtain ⟨hf_lip, hf_bdd⟩ := projIcc_smul_lipschitz_and_bound he₁ (by norm_num : (0 : ℝ) ≤ 70)
  have hθ0_mem : θ 0 ∈ Θ := Metric.mem_closedBall_self (by norm_num)
  have hres_zero (j) : optDiscrResidual (𝕜 := ℂ) u f (1 / 2) (1 / 4) (timeGrid (1 / 4) j)
      (θ j) (θ (j + 1)) = 0 := by
    have hf_θ (t) : f t (u 0) = 0 := by dsimp only [f, u]; rw [inner_smul_right, horth, mul_zero,
      map_zero, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]; simp
    change optDiscrResidual (𝕜 := ℂ) u f (1 / 2) (1 / 4) (timeGrid (1 / 4) j) 0 0 = 0
    simp [optDiscrResidual_def, hf_θ]
  have hρ_zero : maxResidualNorm (fun j ϑ ↦ optDiscrResidual (𝕜 := ℂ) u f (1 / 2) (1 / 4)
      (timeGrid (1 / 4) j) (θ j) ϑ) θ (Nat.floor ((1 / 2 : ℝ) / (1 / 4))) = 0 :=
    le_antisymm ((maxResidualNorm_le_iff le_rfl).mpr fun j _ ↦ by rw [hres_zero j, norm_zero])
      (maxResidualNorm_nonneg _ _ _); have hc2_zero : zetaTimeConst 2 (1 / 2) (1 / 2) ψ = 0 := by
    rw [zetaTimeConst_two, midpointThirdOrderConst_eq_of_contDiff (by norm_num) contDiff_const]
    simp [(nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)).image_const]
  let den : ℝ := 1 - (1 / 4) * (1 - 1 / 2) * 1 * paramMixedDerivConst 1 Θ u
  have hden_b : -14 ≤ den ∧ den ≤ -13 / 2 :=
    ⟨by dsimp only [den]; linarith [hγ1_b.2], by dsimp only [den]; linarith [hγ1_b.1]⟩
  refine ⟨f, ψ, Θ, u, θ, 1 / 2, 1 / 2, 1 / 4, 1, 70, 1, 2, 1, by norm_num, by norm_num,
    zero_lt_one, by norm_num, zero_lt_one, le_rfl, rfl, by norm_num, by norm_num,
    by linarith [hden_b.2], convex_closedBall 0 (1 / 4), hθ0_mem,
    fun j _ ↦ isResidualMinStep_of_eq_zero hθ0_mem (hres_zero j), fun _ x y ↦ hf_lip x y,
    fun _ x ↦ hf_bdd x, fun ϑ₁ h1 ϑ₂ h2 ↦ (by norm_num : (1 : ℝ) ≤ 60 / 2).trans
      (hsv60 ϑ₁ h1 ϑ₂ h2), hu_cd 3, hbdd1, hbdd3, contDiffOn_const, ?_, by norm_num, ?_⟩
  · intro t _; rw [show f t (ψ t) = 0 by dsimp only [f, ψ]; rw [inner_zero_right, map_zero,
      projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]; simp]
    exact hasDerivWithinAt_const t (Icc 0 (1 / 2)) 0
  · rw [hρ_zero, hc2_zero, zero_div, zero_add, show ‖ψ 0 - u (θ 0)‖ = 60 by
      dsimp only [ψ, u, θ]; simp [norm_smul, hg₀]]; have hquot_le : 2 * 70 / den ≤ -10 := by
      rw [show 2 * 70 / den = -(140 / (-den)) by rw [div_neg, neg_neg]; norm_num,
        neg_le_neg_iff, le_div_iff₀ (by linarith [hden_b.2] : 0 < -den)]; linarith [hden_b.1]
    have hcs'_le : paramConditioningConst 2 70 1 (1 / 4) (1 / 2) 1 (paramMixedDerivConst 1 Θ u)
        (paramMixedDerivConst 3 Θ u) ≤ -20000 := by
      have hcube_le : (2 * 70 / den) ^ 3 ≤ -1000 :=
        (by decide : Odd 3).pow_le_pow.mpr hquot_le |>.trans (by norm_num)
      rw [paramConditioningConst_two]; change 2 * _ * (2 * 70 / den) ^ 3 ≤ -20000
      nlinarith [hγ3_ge, hcube_le]
    rw [show (2 : ℝ) * 1 * (1 / 2) = 1 by norm_num]; nlinarith [Real.add_one_le_exp (1 : ℝ),
      Real.exp_one_lt_d9, hcs'_le, norm_nonneg (ψ (timeGrid (1 / 4) 1) - u (θ 1))]
/-- Nonlinear holomorphic Gaussian wave-packet realization on `MeasureTheory.Lp ℂ 2 volume` with
`0 < paramMixedDerivConst 2 Θ u` and `ψ 0 ≠ u (θ 0)` satisfying the midpoint global error
bound. -/
theorem exists_lp_gaussian_optDiscr_error_bound :
    ∃ (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (Θ : Set (EuclideanSpace ℂ (Fin 1)))
      (u : EuclideanSpace ℂ (Fin 1) → Lp ℂ 2 (volume : Measure ℝ))
      (θ : ℕ → EuclideanSpace ℂ (Fin 1)),
      ψ 0 ≠ 0 ∧ ψ 0 ≠ u (θ 0) ∧ Convex ℝ Θ ∧ θ 0 ∈ Θ ∧ ContDiff ℂ 3 u ∧
      0 < paramMixedDerivConst 2 Θ u ∧ BddAboveParamMixedDeriv 1 Θ u ∧
      BddAboveParamMixedDeriv 3 Θ u ∧ (∀ t x y, ‖f t x - f t y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ t x, ‖f t x‖ ≤ 2) ∧ (∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, (1 / 2 : ℝ) ≤
        ((((1 / 2 : ℝ) : ℂ) • fderiv ℂ u ϑ₁ +
          ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • fderiv ℂ u ϑ₂).singularValue (1 - 1) : ℝ)) ∧
      (1 / 8 : ℝ) * (1 - 1 / 2) * 1 * paramMixedDerivConst 1 Θ u < 1 / 2 ∧ ContDiff ℝ 3 ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 1) t) ∧
      (∀ j, IsResidualMinStep (optDiscrResidual (𝕜 := ℂ) u f (1 / 2) (1 / 8)
        (timeGrid (1 / 8) j) (θ j)) Θ (θ (j + 1))) ∧
      (∀ k ≤ 8, ‖globalStepError ψ u (1 / 8) θ k‖ ≤ Real.exp (2 * 1 * 1) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (2 * 1 * 1) / 1) * (maxResidualNorm (fun j ϑ ↦ optDiscrResidual (𝕜 := ℂ) u f
          (1 / 2) (1 / 8) (timeGrid (1 / 8) j) (θ j) ϑ) θ 8 / (1 / 8) +
            (zetaTimeConst 2 (1 / 2) 1 ψ + paramConditioningConst 2 2 (1 / 2) (1 / 8) (1 / 2) 1
              (paramMixedDerivConst 1 Θ u) (paramMixedDerivConst 3 Θ u)) * (1 / 8) ^ 2)) := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Lp ℂ 2 (volume : Measure ℝ), ‖g₀‖ = 1 :=
    ⟨TauCeti.hermiteFunctionLp ℂ 0, TauCeti.norm_hermiteFunctionLp 0⟩
  obtain ⟨hu_cd, hbdd1, hbdd3, ⟨_, hγ1_le⟩, hγ2_ge, _, hsv1⟩ :=
    exp_scale_ball_props (a := 1) zero_le_one hg₀
  let Θ : Set (EuclideanSpace ℂ (Fin 1)) := Metric.closedBall 0 (1 / 4)
  let u := fun ϑ : EuclideanSpace ℂ (Fin 1) ↦ ((1 : ℝ) * Complex.exp (ϑ 0)) • g₀
  let f := fun (_ : ℝ) x ↦ -((projIcc (-2 : ℝ) 2 (by norm_num) (RCLike.re ⟪g₀, x⟫_ℂ) : ℝ) • g₀)
  let ψ := fun t : ℝ ↦ Real.exp (-t) • g₀
  obtain ⟨hf0_lip, hf0_bdd⟩ := projIcc_smul_lipschitz_and_bound hg₀ (by norm_num : (0 : ℝ) ≤ 2)
  have hf_lip (t x y) : ‖f t x - f t y‖ ≤ 1 * ‖x - y‖ := by
    dsimp only [f]; rw [neg_sub_neg, norm_sub_rev]; exact hf0_lip x y
  have hf_bdd (t x) : ‖f t x‖ ≤ 2 := by dsimp only [f]; rw [norm_neg]; exact hf0_bdd x
  have hψ_smooth : ContDiff ℝ 3 ψ := ((contDiff_id.neg).exp).smul contDiff_const
  have hf_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Icc 0 1) t := fun t ht ↦ by
    have hexp_mem : Real.exp (-t) ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [Real.exp_pos (-t)],
      (Real.exp_le_one_iff.mpr (by linarith [ht.1])).trans (by norm_num)⟩
    have hre : RCLike.re ⟪g₀, Real.exp (-t) • g₀⟫_ℂ = Real.exp (-t) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        inner_self_eq_norm_sq_to_K, hg₀]; simp [-Complex.ofReal_exp]
    rw [show f t (ψ t) = (Real.exp (-t) * -1) • g₀ by
      dsimp only [f, ψ]; rw [hre, projIcc_of_mem _ hexp_mem, mul_neg_one, neg_smul]]
    exact (((hasDerivAt_id t).neg.exp).smul_const g₀).hasDerivWithinAt
  let θ₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 ((-1 / 8 : ℝ) : ℂ)
  have hθ₀_mem : θ₀ ∈ Θ := by simp [Θ, θ₀]; norm_num
  have hexists_min (j : ℕ) (ϑ_cur : EuclideanSpace ℂ (Fin 1)) : ∃ ϑ_next, IsResidualMinStep
      (optDiscrResidual (𝕜 := ℂ) u f (1 / 2) (1 / 8) (timeGrid (1 / 8) j) ϑ_cur) Θ ϑ_next :=
    exists_minStep_of_isCompact (isCompact_closedBall 0 (1 / 4)) ⟨θ₀, hθ₀_mem⟩ (hu_cd 1)
      (1 / 2) (1 / 8) (timeGrid (1 / 8) j) ((LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        simpa [dist_eq_norm] using hf_lip (timeGrid (1 / 8) j + 1 / 8) x y).continuous) ϑ_cur
  let θ : ℕ → EuclideanSpace ℂ (Fin 1) := Nat.rec θ₀ fun j ϑ ↦ Classical.choose (hexists_min j ϑ)
  have hθ_min (j) : IsResidualMinStep (optDiscrResidual (𝕜 := ℂ) u f (1 / 2) (1 / 8)
      (timeGrid (1 / 8) j) (θ j)) Θ (θ (j + 1)) := Classical.choose_spec (hexists_min j _)
  have hψ0_ne : ψ 0 ≠ 0 := fun h0 ↦ by have := congrArg norm h0; simp [ψ, hg₀] at this
  have hinit_ne : ψ 0 ≠ u (θ 0) := fun heq ↦ by
    have hn := congrArg norm heq; dsimp only [ψ, u] at hn
    rw [show (θ 0) 0 = ((-1 / 8 : ℝ) : ℂ) by change θ₀ 0 = _; simp [θ₀, EuclideanSpace.single]]
      at hn; simp only [neg_zero, Real.exp_zero, one_smul, Complex.ofReal_one, one_mul, norm_smul,
        hg₀, mul_one, Complex.norm_exp, Complex.ofReal_re] at hn
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 8 : ℝ) < 0)]
  have hcoer : (1 / 8 : ℝ) * (1 - 1 / 2) * 1 * paramMixedDerivConst 1 Θ u < 1 / 2 := by linarith
  refine ⟨f, ψ, Θ, u, θ, hψ0_ne, hinit_ne, convex_closedBall 0 (1 / 4), hθ₀_mem, hu_cd 3,
    by linarith, hbdd1, hbdd3, hf_lip, hf_bdd, hsv1, hcoer, hψ_smooth, hf_ode, hθ_min, fun k hk ↦
      norm_globalStepError_le_optDiscr zero_lt_one zero_lt_one (by norm_num) zero_lt_one
        zero_lt_two one_lt_two (by simp) ⟨by norm_num, by norm_num⟩ (fun _ ↦ rfl) (by norm_num)
        hcoer (convex_closedBall 0 (1 / 4)) hθ₀_mem (fun j _ ↦ hθ_min j) hf_lip
        (fun t ϑ _ ↦ hf_bdd t (u ϑ)) hsv1 (hu_cd 3) hbdd1 hbdd3 hψ_smooth.contDiffOn hf_ode
        (by norm_num) hk⟩
end LiouvilleAndLpRealizations
end Papers.arxiv_2607_15086
