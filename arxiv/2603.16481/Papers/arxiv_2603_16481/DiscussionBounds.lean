module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amon Lahr, Anna Scampicchio, Johannes
   Köhler, Melanie N. Zeilinger, "Optimal uncertainty bounds for multivariate kernel regression
   under bounded noise: A Gaussian process-based dual function", arXiv:2603.16481 (v3),
   https://arxiv.org/abs/2603.16481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16481.MainResults

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.Optimization.Convex.FenchelRockafellar

/-!
# Section IV Specializations and Literature Comparisons

This module formalizes the theoretical comparisons and special cases of Section IV
(`\label{sec:discussion}`, `main.tex:541–710`) of Lahr et al. (2026), *Optimal uncertainty
bounds for multivariate kernel regression under bounded noise: A Gaussian process-based dual
function* (`arXiv:2603.16481v3`), under standard Lean axioms:

- **Hashimoto et al. (2022) and Yang et al. (2024) closed-form scalar bounds**
  (`\label{eq:suboptimal_bound_scalar}`, eq. (10), `main.tex:612–629`): simplifications of
  `β_σ` and `β_σ²` for uniform point-wise bounded noise and `σ = \bar{σ} 1_N` with
  `\bar{σ}² = \bar{\Gamma}_w²` and `\bar{σ}² = N \bar{\Gamma}_w²`, together with the explicit
  scalar error bounds.
- **Scharnhorst et al. (2023) dual formulation** (`\label{eq:dual_scharnhorst}`, eq. (9),
  `main.tex:565–570`): RKHS quadratic expansion, scalar-output (`n_f = 1`, `h = e₀`) matrix
  equivalence (`scharnhorstDualObj_scalar_one`, `scharnhorstDualObj_eq_matrix_form`), joint
  convexity, weak duality, and strong duality of the non-smooth `ℓ₁`-penalized dual objective
  under uniform point-wise bounded noise.
- **Reed et al. (2025) error-splitting closed-form bound** (`\label{eq:bound_reed}`, eq. (11),
  `main.tex:646–654`): existence of the constrained box minimizer (`exists_min_reedBetaMax`) and
  decomposition into worst-case noiseless interpolation error `β^f_{\max} √Σ_σ(x_{N+1})` plus
  `ℓ₁` noise propagation `\bar{\Gamma}_w ‖\hat{K}_σ⁻¹ K^f_{1:N,N+1}‖₁`.
-/

public section

open InnerProductSpace Matrix Set Filter
open scoped ComplexOrder Topology

namespace Papers.arxiv_2603_16481

/-! ### Hashimoto (2022) and Yang (2024) Closed-Form Scalar Bounds (`main.tex:603–636`) -/

section HashimotoAndYang

variable {X : Type*} {N : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin 1))]

/-- Point-wise uniform noise precision matrices `P^w_j = e_j e_jᵀ` for `j ∈ Fin N`
(Special case 1 of Assumption 1, `main.tex:278–284`). -/
@[expose] def pointwiseNoiseMats (N : ℕ) : Fin N → Matrix (Fin N) (Fin N) ℝ :=
  fun j ↦ Matrix.single j j (1 : ℝ)

/-- Simplification of `β_σ` for uniform point-wise bounded noise (`Γ_{w,j} = \bar{\Gamma}_w`)
and isotropic `σ = \bar{σ} 1_N` (`\label{eq:suboptimal_bound_scalar}`, eq. (10),
`main.tex:612–629`). -/
theorem dualBeta_pointwise_uniform (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    (Γ_w_bar Γ_f σ_bar : ℝ) :
    dualBeta H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f (fun _ ↦ σ_bar) =
      Real.sqrt (Γ_f ^ 2 + (N : ℝ) * Γ_w_bar ^ 2 * σ_bar⁻¹ ^ 2 -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar))⁻¹ *ᵥ y)) := by
  rw [dualBeta_def]
  simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, inv_pow, mul_assoc]

/-- Simplification of `β_σ²` for uniform point-wise bounded noise (`Γ_{w,j} = \bar{\Gamma}_w`)
and isotropic `σ = \bar{σ} 1_N` (`\label{eq:suboptimal_bound_scalar}`, eq. (10),
`main.tex:612–629`). -/
theorem dualBeta_sq_pointwise_uniform {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin 1)} {y : Fin N → ℝ}
    {Γ_w_bar Γ_f σ_bar : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (hσ_bar : 0 < σ_bar) :
    (dualBeta H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f (fun _ ↦ σ_bar)) ^ 2 =
      Γ_f ^ 2 + (N : ℝ) * Γ_w_bar ^ 2 * σ_bar⁻¹ ^ 2 -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar))⁻¹ *ᵥ y) := by
  rw [dualBeta_pointwise_uniform]
  have hnonneg :
      0 ≤ Γ_f ^ 2 + (N : ℝ) * Γ_w_bar ^ 2 * σ_bar⁻¹ ^ 2 -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar))⁻¹ *ᵥ y) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [sq_nonneg Γ_f]
    · let x0 : X := x ⟨0, hN⟩
      obtain ⟨_, Φ, _, hPhi⟩ :=
        exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x0))
      have hpos := dualBeta_sq_pos H x c y hw hf hdata (fun _ ↦ hσ_bar) hPhi
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_eq_mul_inv] at hpos
      have heq : (N : ℝ) * (Γ_w_bar ^ 2 * (σ_bar ^ 2)⁻¹) = (N : ℝ) * Γ_w_bar ^ 2 * σ_bar⁻¹ ^ 2 := by
        rw [inv_pow]
        ring
      linarith
  exact Real.sq_sqrt hnonneg

/-- **Scalar suboptimal bound** (`\label{eq:suboptimal_bound_scalar}`, eq. (10),
`main.tex:612–629`):
For scalar output `n_f = 1`, `|f_tr(x_{N+1}) - f^μ_σ(x_{N+1})| ≤ β_σ √(Σ^f_σ(x_{N+1}))`. -/
theorem scalar_suboptimal_bound {n_con : ℕ} {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin 1)} {y : Fin N → ℝ}
    {P_w : Fin n_con → Matrix (Fin N) (Fin N) ℝ} {Γ_w : Fin n_con → ℝ} {Γ_f : ℝ}
    {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump P_w Γ_w w) (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (x_test : X)
    {σ : Fin n_con → ℝ} (hσ : PosNoiseParams σ) :
    |(f_tr x_test - gpPosteriorMean H x c y P_w σ x_test).ofLp 0| ≤
      dualBeta H x c y P_w Γ_w Γ_f σ *
        Real.sqrt (gpPosteriorCov H x c P_w σ x_test 0 0) := by
  let h1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hb := ellipsoidal_bound_dual H hw hf hdata h1 x_test hσ
  have hinner : ⟪h1, f_tr x_test - gpPosteriorMean H x c y P_w σ x_test⟫_ℝ =
      (f_tr x_test - gpPosteriorMean H x c y P_w σ x_test).ofLp 0 := by
    simp [h1, PiLp.inner_apply, EuclideanSpace.single]
  have hquad : h1.ofLp ⬝ᵥ (gpPosteriorCov H x c P_w σ x_test *ᵥ h1.ofLp) =
      gpPosteriorCov H x c P_w σ x_test 0 0 := by
    simp [h1, dotProduct, mulVec, EuclideanSpace.single]
  rwa [hinner, hquad] at hb

/-- **Hashimoto et al. (2022), Lemma 2 scaling factor** (`\label{eq:suboptimal_bound_scalar}`,
eq. (10), `main.tex:612–629`): Setting `\bar{σ} = \bar{\Gamma}_w > 0` yields
`β_σ = \sqrt{Γ_f² + N - ‖y‖_{\hat{K}_σ⁻¹}²}`. -/
theorem dualBeta_hashimoto (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    {Γ_w_bar : ℝ} (hΓw : 0 < Γ_w_bar) (Γ_f : ℝ) :
    dualBeta H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f (fun _ ↦ Γ_w_bar) =
      Real.sqrt (Γ_f ^ 2 + (N : ℝ) -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar))⁻¹ *ᵥ y)) := by
  rw [dualBeta_pointwise_uniform]
  have hne : Γ_w_bar ≠ 0 := ne_of_gt hΓw
  have hterm : (N : ℝ) * Γ_w_bar ^ 2 * Γ_w_bar⁻¹ ^ 2 = (N : ℝ) := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  rw [hterm]

/-- **Hashimoto et al. (2022), Lemma 2 squared scaling factor**
(`\label{eq:suboptimal_bound_scalar}`, eq. (10), `main.tex:612–629`): Setting
`\bar{σ} = \bar{\Gamma}_w > 0` yields `β_σ² = Γ_f² + N - ‖y‖_{\hat{K}_σ⁻¹}²`. -/
theorem dualBeta_sq_hashimoto {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin 1)} {y : Fin N → ℝ}
    {Γ_w_bar Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (hΓw : 0 < Γ_w_bar) :
    (dualBeta H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f (fun _ ↦ Γ_w_bar)) ^ 2 =
      Γ_f ^ 2 + (N : ℝ) -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar))⁻¹ *ᵥ y) := by
  rw [dualBeta_sq_pointwise_uniform H hw hf hdata hΓw]
  have hne : Γ_w_bar ≠ 0 := ne_of_gt hΓw
  have hterm : (N : ℝ) * Γ_w_bar ^ 2 * Γ_w_bar⁻¹ ^ 2 = (N : ℝ) := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
  rw [hterm]

/-- **Hashimoto et al. (2022), Lemma 2 scalar bound** (`\label{eq:suboptimal_bound_scalar}`,
eq. (10), `main.tex:612–629`): For uniform point-wise bounded noise with
`\bar{σ} = \bar{\Gamma}_w > 0`,
`|f_tr(x_{N+1}) - f^μ_σ(x_{N+1})| ≤ √(Γ_f² + N - ‖y‖_{\hat{K}_σ⁻¹}²) √(Σ^f_σ(x_{N+1}))`. -/
theorem hashimoto_bound {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin 1)} {y : Fin N → ℝ}
    {Γ_w_bar Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (hΓw : 0 < Γ_w_bar) (x_test : X) :
    |(f_tr x_test -
        gpPosteriorMean H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) x_test).ofLp 0| ≤
      Real.sqrt (Γ_f ^ 2 + (N : ℝ) -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar))⁻¹ *ᵥ y)) *
        Real.sqrt (gpPosteriorCov H x c (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) x_test 0 0) := by
  simpa [dualBeta_hashimoto H x c y hΓw Γ_f] using
    scalar_suboptimal_bound H hw hf hdata x_test (fun _ ↦ hΓw)

/-- **Yang et al. (2024), Lemma 2 scaling factor** (`\label{eq:suboptimal_bound_scalar}`,
eq. (10), `main.tex:612–629`): For `N ≥ 1`, setting `\bar{σ} = √N \bar{\Gamma}_w`
(`\bar{σ}² = N \bar{\Gamma}_w²`) yields `β_σ = \sqrt{Γ_f² + 1 - ‖y‖_{\hat{K}_σ⁻¹}²}`. -/
theorem dualBeta_yang (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    (hN : 0 < N) {Γ_w_bar : ℝ} (hΓw : 0 < Γ_w_bar) (Γ_f : ℝ) :
    let σ_bar := Real.sqrt (N : ℝ) * Γ_w_bar
    dualBeta H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f (fun _ ↦ σ_bar) =
      Real.sqrt (Γ_f ^ 2 + 1 -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar))⁻¹ *ᵥ y)) := by
  intro σ_bar
  rw [dualBeta_pointwise_uniform]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq : σ_bar ^ 2 = (N : ℝ) * Γ_w_bar ^ 2 := by
    dsimp only [σ_bar]
    rw [mul_pow, Real.sq_sqrt hN_pos.le]
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hΓ_ne : Γ_w_bar ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΓw)
  have hterm : (N : ℝ) * Γ_w_bar ^ 2 * σ_bar⁻¹ ^ 2 = 1 := by
    rw [inv_pow, hsq, mul_inv_cancel₀ (mul_ne_zero hN_ne hΓ_ne)]
  rw [hterm]

/-- **Yang et al. (2024), Lemma 2 squared scaling factor** (`\label{eq:suboptimal_bound_scalar}`,
eq. (10), `main.tex:612–629`): For `N ≥ 1`, setting `\bar{σ} = √N \bar{\Gamma}_w`
(`\bar{σ}² = N \bar{\Gamma}_w²`) yields `β_σ² = Γ_f² + 1 - ‖y‖_{\hat{K}_σ⁻¹}²`. -/
theorem dualBeta_sq_yang {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin 1)} {y : Fin N → ℝ}
    (hN : 0 < N) {Γ_w_bar Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (hΓw : 0 < Γ_w_bar) :
    let σ_bar := Real.sqrt (N : ℝ) * Γ_w_bar
    (dualBeta H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f (fun _ ↦ σ_bar)) ^ 2 =
      Γ_f ^ 2 + 1 -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar))⁻¹ *ᵥ y) := by
  intro σ_bar
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hσ_pos : 0 < σ_bar := mul_pos (Real.sqrt_pos.mpr hN_pos) hΓw
  rw [dualBeta_sq_pointwise_uniform H hw hf hdata hσ_pos]
  have hsq : σ_bar ^ 2 = (N : ℝ) * Γ_w_bar ^ 2 := by
    dsimp only [σ_bar]
    rw [mul_pow, Real.sq_sqrt hN_pos.le]
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hΓ_ne : Γ_w_bar ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΓw)
  have hterm : (N : ℝ) * Γ_w_bar ^ 2 * σ_bar⁻¹ ^ 2 = 1 := by
    rw [inv_pow, hsq, mul_inv_cancel₀ (mul_ne_zero hN_ne hΓ_ne)]
  rw [hterm]

/-- **Yang et al. (2024), Lemma 2 scalar bound** (`\label{eq:suboptimal_bound_scalar}`,
eq. (10), `main.tex:612–629`): For `N ≥ 1` and uniform point-wise bounded noise with
`\bar{σ} = √N \bar{\Gamma}_w`,
`|f_tr(x_{N+1}) - f^μ_σ(x_{N+1})| ≤ √(Γ_f² + 1 - ‖y‖_{\hat{K}_σ⁻¹}²) √(Σ^f_σ(x_{N+1}))`. -/
theorem yang_bound {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin 1)} {y : Fin N → ℝ}
    (hN : 0 < N) {Γ_w_bar Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w) (hΓw : 0 < Γ_w_bar) (x_test : X) :
    let σ_bar := Real.sqrt (N : ℝ) * Γ_w_bar
    |(f_tr x_test -
        gpPosteriorMean H x c y (pointwiseNoiseMats N) (fun _ ↦ σ_bar) x_test).ofLp 0| ≤
      Real.sqrt (Γ_f ^ 2 + 1 -
        y ⬝ᵥ ((gramMat H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar))⁻¹ *ᵥ y)) *
        Real.sqrt (gpPosteriorCov H x c (pointwiseNoiseMats N) (fun _ ↦ σ_bar) x_test 0 0) := by
  intro σ_bar
  have hσ_pos : 0 < σ_bar := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)) hΓw
  have hb := scalar_suboptimal_bound H hw hf hdata x_test (fun _ ↦ hσ_pos)
  rwa [dualBeta_yang H x c y hN hΓw Γ_f] at hb

end HashimotoAndYang

/-! ### Scharnhorst et al. (2023) Non-Smooth Dual Formulation (`main.tex:554–573`) -/

section ScharnhorstDual

variable {X : Type*} {N n_f : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin n_f))]

/-- Dual objective of Scharnhorst et al. (2023) (`\label{eq:dual_scharnhorst}`, eq. (9),
`main.tex:565–570`) under uniform point-wise bounded noise `|w_i| ≤ \bar{\Gamma}_w`, written
using the RKHS residual norm `‖ker(x_{N+1}, h) - ∑_{i=1}^N ν_i ker(x_i, c_i)‖_H²`. -/
@[expose] noncomputable def scharnhorstDualObj (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (Γ_w_bar Γ_f : ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (ν : Fin N → ℝ) (lam : ℝ) : ℝ :=
  y ⬝ᵥ ν + Γ_w_bar * (∑ i : Fin N, |ν i|) + lam * Γ_f ^ 2 +
    ‖RKHS.kerFun H x_test h - ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)‖ ^ 2 /
      (4 * lam)

/-- Definitional unfolding of `scharnhorstDualObj`. -/
theorem scharnhorstDualObj_def (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    (Γ_w_bar Γ_f : ℝ) (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    (ν : Fin N → ℝ) (lam : ℝ) :
    scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test ν lam =
      y ⬝ᵥ ν + Γ_w_bar * (∑ i : Fin N, |ν i|) + lam * Γ_f ^ 2 +
        ‖RKHS.kerFun H x_test h - ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)‖ ^ 2 /
          (4 * lam) :=
  rfl

/-- Expansion of the RKHS quadratic term in `scharnhorstDualObj` into the kernel quadratic
form `hᵀ k(x_{N+1}, x_{N+1}) h + (Cν)ᵀ K^f_{1:N,1:N} (Cν) - 2 hᵀ K^f_{N+1,1:N} Cν`
(`\label{eq:dual_scharnhorst}`, eq. (9), `main.tex:565–570`). -/
theorem scharnhorstDualObj_rkhsNorm_sq (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (h : EuclideanSpace ℝ (Fin n_f))
    (x_test : X) (ν : Fin N → ℝ) :
    ‖RKHS.kerFun H x_test h - ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)‖ ^ 2 =
      ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ +
        (∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ⟪c i, RKHS.kernel H (x i) (x j) (c j)⟫_ℝ) -
        2 * ∑ i : Fin N, ν i * ⟪h, RKHS.kernel H x_test (x i) (c i)⟫_ℝ := by
  let g_test : H := RKHS.kerFun H x_test h
  let g_sum : H := ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)
  have hsub_sq : ‖g_test - g_sum‖ ^ 2 =
      ⟪g_test, g_test⟫_ℝ - 2 * ⟪g_test, g_sum⟫_ℝ + ⟪g_sum, g_sum⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm g_sum g_test]
    ring
  have h1 : ⟪g_test, g_test⟫_ℝ = ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ := by
    dsimp only [g_test]
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
  have h2 : ⟪g_test, g_sum⟫_ℝ =
      ∑ i : Fin N, ν i * ⟪h, RKHS.kernel H x_test (x i) (c i)⟫_ℝ := by
    dsimp only [g_test, g_sum]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, RKHS.kerFun_inner, RKHS.kerFun_apply]
  have h3 : ⟪g_sum, g_sum⟫_ℝ =
      ∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ⟪c i, RKHS.kernel H (x i) (x j) (c j)⟫_ℝ := by
    dsimp only [g_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_smul_right, RKHS.kerFun_inner, RKHS.kerFun_apply]
    ring
  rw [hsub_sq, h1, h2, h3]
  ring

/-- Scalar-output (`n_f = 1`) matrix form of the RKHS residual norm squared in
`scharnhorstDualObj` (`\label{eq:dual_scharnhorst}`, eq. (9), `main.tex:565–570`): with unit
direction `h₁ = EuclideanSpace.single 0 1`, the RKHS residual norm squared equals
`K^f_{N+1,N+1} + (C ν)ᵀ K^f_{1:N,1:N} (C ν) - 2 (K^f_{N+1,1:N} C ν)_{(0,0)}`. -/
theorem scharnhorstDualObj_scalar_one
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin 1))]
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin 1)) (x_test : X) (ν : Fin N → ℝ) :
    ‖RKHS.kerFun H x_test (EuclideanSpace.single 0 (1 : ℝ)) -
        ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)‖ ^ 2 =
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, 0) (0, 0) +
        (measBlockMat c *ᵥ ν) ⬝ᵥ (kernelBlockMat H x x *ᵥ (measBlockMat c *ᵥ ν)) -
        2 * ((kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x *ᵥ (measBlockMat c *ᵥ ν)) (0, 0)) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hv_eq : ∀ v : EuclideanSpace ℝ (Fin 1), v = v.ofLp 0 • e0 := by
    intro v
    ext a
    fin_cases a
    simp [e0, EuclideanSpace.single]
  rw [scharnhorstDualObj_rkhsNorm_sq]
  have h1 : ⟪e0, RKHS.kernel H x_test x_test e0⟫_ℝ =
      kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, 0) (0, 0) := by
    simp [e0, kernelBlockMat_apply]
  have h2 :
      (∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ⟪c i, RKHS.kernel H (x i) (x j) (c j)⟫_ℝ) =
        (measBlockMat c *ᵥ ν) ⬝ᵥ (kernelBlockMat H x x *ᵥ (measBlockMat c *ᵥ ν)) := by
    let v : Fin N × Fin 1 → ℝ := measBlockMat c *ᵥ ν
    change _ = v ⬝ᵥ (kernelBlockMat H x x *ᵥ v)
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, kernelBlockMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hv_eq (c i), hv_eq (c j)]
    rw [real_inner_smul_left, map_smul, inner_smul_right]
    simp only [v, measBlockMat_mulVec, e0]
    ring
  have h3 :
      (∑ i : Fin N, ν i * ⟪e0, RKHS.kernel H x_test (x i) (c i)⟫_ℝ) =
        (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x *ᵥ (measBlockMat c *ᵥ ν)) (0, 0) := by
    let v : Fin N × Fin 1 → ℝ := measBlockMat c *ᵥ ν
    change _ = (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x *ᵥ v) (0, 0)
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, kernelBlockMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hv_eq (c i)]
    rw [map_smul, inner_smul_right]
    simp only [v, measBlockMat_mulVec, e0]
    ring
  change ⟪e0, RKHS.kernel H x_test x_test e0⟫_ℝ +
      (∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ⟪c i, RKHS.kernel H (x i) (x j) (c j)⟫_ℝ) -
      2 * (∑ i : Fin N, ν i * ⟪e0, RKHS.kernel H x_test (x i) (c i)⟫_ℝ) = _
  rw [h1, h2, h3]

/-- Scalar-output (`n_f = 1`) matrix expression for `scharnhorstDualObj` matching the printed
dual objective (`\label{eq:dual_scharnhorst}`, eq. (9), `main.tex:565–570`):
`yᵀ ν + \bar{\Gamma}_w ‖ν‖₁ + λ Γ_f² + (1 / (4 λ)) (K^f_{N+1,N+1} + ‖C ν‖_{K^f_{1:N,1:N}}² -
2 K^f_{N+1,1:N} C ν)`. -/
theorem scharnhorstDualObj_eq_matrix_form
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin 1))]
    (x : Fin N → X) (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    (Γ_w_bar Γ_f : ℝ) (x_test : X) (ν : Fin N → ℝ) (lam : ℝ) :
    scharnhorstDualObj H x c y Γ_w_bar Γ_f (EuclideanSpace.single 0 (1 : ℝ)) x_test ν lam =
      y ⬝ᵥ ν + Γ_w_bar * (∑ i : Fin N, |ν i|) + lam * Γ_f ^ 2 +
        (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) (fun _ : Fin 1 ↦ x_test) (0, 0) (0, 0) +
          (measBlockMat c *ᵥ ν) ⬝ᵥ (kernelBlockMat H x x *ᵥ (measBlockMat c *ᵥ ν)) -
          2 * ((kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x *ᵥ (measBlockMat c *ᵥ ν)) (0, 0))) /
          (4 * lam) := by
  rw [scharnhorstDualObj_def, scharnhorstDualObj_scalar_one]

/-- Weak duality upper bound for Scharnhorst et al.'s dual objective
(`\label{eq:dual_scharnhorst}`, eq. (9), `main.tex:565–570`):
every feasible `(f, w)` for uniform point-wise bounded noise satisfies
`⟪h, f x_test⟫_ℝ ≤ scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test ν lam` for all
`ν ∈ ℝ^N` and `lam > 0`. -/
theorem eval_le_scharnhorstDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {Γ_w_bar Γ_f : ℝ} (hΓw : 0 < Γ_w_bar)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {p : H × (Fin N → ℝ)}
    (hp : p ∈ infDimFeasibleSet H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f)
    (ν : Fin N → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ⟪h, p.1 x_test⟫_ℝ ≤ scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test ν lam := by
  rcases p with ⟨f, w⟩
  rw [mem_infDimFeasibleSet_iff] at hp
  rcases hp with ⟨hdata, hnoise, hnorm⟩
  let g : H := RKHS.kerFun H x_test h - ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)
  have hinner_g : ⟪g, f⟫_ℝ = ⟪h, f x_test⟫_ℝ - ∑ i : Fin N, ν i * ⟪c i, f (x i)⟫_ℝ := by
    dsimp only [g]
    rw [inner_sub_left, sum_inner, RKHS.kerFun_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, RKHS.kerFun_inner]
  have hquad_f : ⟪g, f⟫_ℝ - lam * ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 / (4 * lam) := by
    have hsq : 0 ≤ ‖g - (2 * lam) • f‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg lam, sq_nonneg ‖f‖]
  have hnoise_abs : ∀ i : Fin N, |w i| ≤ Γ_w_bar := by
    intro i
    have hi := hnoise i
    have hquad : w ⬝ᵥ (pointwiseNoiseMats N i *ᵥ w) = (w i) ^ 2 := by
      simp only [pointwiseNoiseMats, dotProduct, mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi_m; exact absurd (Finset.mem_univ i) hi_m
      · intro a _ hai; simp [Ne.symm hai]
      · intro hi_m; exact absurd (Finset.mem_univ i) hi_m
    rw [hquad] at hi
    have habs_sq : |w i| ^ 2 ≤ Γ_w_bar ^ 2 := by simpa [sq_abs] using hi
    nlinarith [abs_nonneg (w i), hΓw]
  have hnu_w : -(∑ i : Fin N, ν i * w i) ≤ Γ_w_bar * ∑ i : Fin N, |ν i| := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -(ν i * w i) ≤ |ν i * w i| := neg_le_abs _
      _ = |ν i| * |w i| := abs_mul _ _
      _ ≤ |ν i| * Γ_w_bar := mul_le_mul_of_nonneg_left (hnoise_abs i) (abs_nonneg _)
      _ = Γ_w_bar * |ν i| := mul_comm _ _
  have hdata_sum : ∑ i : Fin N, ν i * (y i - (⟪c i, f (x i)⟫_ℝ + w i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdata i, sub_self, mul_zero]
  rw [scharnhorstDualObj_def]
  change ⟪h, f x_test⟫_ℝ ≤ y ⬝ᵥ ν + Γ_w_bar * (∑ i : Fin N, |ν i|) + lam * Γ_f ^ 2 +
    ‖g‖ ^ 2 / (4 * lam)
  have hy_dot : y ⬝ᵥ ν = ∑ i : Fin N, ν i * y i := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hlam_f : 0 ≤ lam * (Γ_f ^ 2 - ‖f‖ ^ 2) :=
    mul_nonneg hlam.le (sub_nonneg.mpr hnorm)
  have hsum_eq :
      (∑ i : Fin N, ν i * ⟪c i, f (x i)⟫_ℝ) =
        (∑ i : Fin N, ν i * y i) - (∑ i : Fin N, ν i * w i) -
          ∑ i : Fin N, ν i * (y i - (⟪c i, f (x i)⟫_ℝ + w i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdecomp : ⟪h, f x_test⟫_ℝ =
      (⟪g, f⟫_ℝ - lam * ‖f‖ ^ 2) + lam * ‖f‖ ^ 2 +
        (∑ i : Fin N, ν i * y i) - (∑ i : Fin N, ν i * w i) -
        ∑ i : Fin N, ν i * (y i - (⟪c i, f (x i)⟫_ℝ + w i)) := by
    rw [hinner_g, hsum_eq]
    ring
  rw [hdecomp, hdata_sum, hy_dot]
  linarith

/-- **Joint convexity of Scharnhorst et al.'s dual objective** (`\label{eq:dual_scharnhorst}`,
eq. (9), `main.tex:565–572`): For `\bar{\Gamma}_w ≥ 0`, the map
`(ν, λ) ↦ scharnhorstDualObj ... ν λ` is jointly convex on `ℝ^N × (0, ∞)`. -/
theorem convexOn_scharnhorstDualObj (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin n_f)) (y : Fin N → ℝ)
    {Γ_w_bar : ℝ} (hΓw : 0 ≤ Γ_w_bar) (Γ_f : ℝ)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun p : (Fin N → ℝ) × ℝ ↦ scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test p.1 p.2) := by
  refine ⟨convex_univ.prod (convex_Ioi (0 : ℝ)), ?_⟩
  rintro ⟨ν₁, l₁⟩ ⟨_, hl₁⟩ ⟨ν₂, l₂⟩ ⟨_, hl₂⟩ a b ha hb hab
  have hl₁_pos : (0 : ℝ) < l₁ := hl₁
  have hl₂_pos : (0 : ℝ) < l₂ := hl₂
  have hcomb_pos : 0 < a * l₁ + b * l₂ := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  let u : H := RKHS.kerFun H x_test h - ∑ i : Fin N, ν₁ i • RKHS.kerFun H (x i) (c i)
  let v : H := RKHS.kerFun H x_test h - ∑ i : Fin N, ν₂ i • RKHS.kerFun H (x i) (c i)
  have hres_comb :
      RKHS.kerFun H x_test h -
        ∑ i : Fin N, (a • ν₁ + b • ν₂) i • RKHS.kerFun H (x i) (c i) =
      a • u + b • v := by
    dsimp only [u, v]
    have hker : a • RKHS.kerFun H x_test h + b • RKHS.kerFun H x_test h =
        RKHS.kerFun H x_test h := by
      rw [← add_smul, hab, one_smul]
    have hsum : ∑ i : Fin N, (a • ν₁ + b • ν₂) i • RKHS.kerFun H (x i) (c i) =
        a • (∑ i : Fin N, ν₁ i • RKHS.kerFun H (x i) (c i)) +
          b • (∑ i : Fin N, ν₂ i • RKHS.kerFun H (x i) (c i)) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
    rw [smul_sub, smul_sub, hsum]
    rw [show a • RKHS.kerFun H x_test h -
        a • ∑ i : Fin N, ν₁ i • RKHS.kerFun H (x i) (c i) +
        (b • RKHS.kerFun H x_test h -
          b • ∑ i : Fin N, ν₂ i • RKHS.kerFun H (x i) (c i)) =
        (a • RKHS.kerFun H x_test h + b • RKHS.kerFun H x_test h) -
        (a • ∑ i : Fin N, ν₁ i • RKHS.kerFun H (x i) (c i) +
          b • ∑ i : Fin N, ν₂ i • RKHS.kerFun H (x i) (c i)) by abel, hker]
  have hpersp :
      ‖a • u + b • v‖ ^ 2 / (4 * (a * l₁ + b * l₂)) ≤
        a * (‖u‖ ^ 2 / (4 * l₁)) + b * (‖v‖ ^ 2 / (4 * l₂)) := by
    have hident :
        a * (‖u‖ ^ 2 / (4 * l₁)) + b * (‖v‖ ^ 2 / (4 * l₂)) -
          ‖a • u + b • v‖ ^ 2 / (4 * (a * l₁ + b * l₂)) =
        a * b * ‖l₂ • u - l₁ • v‖ ^ 2 / (4 * l₁ * l₂ * (a * l₁ + b * l₂)) := by
      have h1 : ‖a • u + b • v‖ ^ 2 =
          a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
        ring
      have h2 : ‖l₂ • u - l₁ • v‖ ^ 2 =
          l₂ ^ 2 * ‖u‖ ^ 2 - 2 * l₁ * l₂ * ⟪u, v⟫_ℝ + l₁ ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
        ring
      rw [h1, h2]
      have h4l1 : (4 * l₁) ≠ 0 := by positivity
      have h4l2 : (4 * l₂) ≠ 0 := by positivity
      have h4c : (4 * (a * l₁ + b * l₂)) ≠ 0 := by positivity
      have hden : (4 * l₁ * l₂ * (a * l₁ + b * l₂)) ≠ 0 := by positivity
      field_simp [h4l1, h4l2, h4c, hden]
      ring
    have hrhs_nn : 0 ≤ a * b * ‖l₂ • u - l₁ • v‖ ^ 2 / (4 * l₁ * l₂ * (a * l₁ + b * l₂)) := by
      positivity
    linarith
  have hl1_le :
      Γ_w_bar * (∑ i : Fin N, |(a • ν₁ + b • ν₂) i|) ≤
        a * (Γ_w_bar * ∑ i : Fin N, |ν₁ i|) + b * (Γ_w_bar * ∑ i : Fin N, |ν₂ i|) := by
    have hsum_le :
        (∑ i : Fin N, |(a • ν₁ + b • ν₂) i|) ≤
          a * (∑ i : Fin N, |ν₁ i|) + b * (∑ i : Fin N, |ν₂ i|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * ν₁ i + b * ν₂ i|
          ≤ |a * ν₁ i| + |b * ν₂ i| := abs_add_le _ _
        _ = a * |ν₁ i| + b * |ν₂ i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hΓw
    linarith
  have hy_lin : y ⬝ᵥ (a • ν₁ + b • ν₂) = a * (y ⬝ᵥ ν₁) + b * (y ⬝ᵥ ν₂) := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, scharnhorstDualObj_def]
  rw [hres_comb, hy_lin]
  change a * (y ⬝ᵥ ν₁) + b * (y ⬝ᵥ ν₂) +
      Γ_w_bar * (∑ i : Fin N, |(a • ν₁ + b • ν₂) i|) +
      (a * l₁ + b * l₂) * Γ_f ^ 2 +
      ‖a • u + b • v‖ ^ 2 / (4 * (a * l₁ + b * l₂)) ≤
    a * (y ⬝ᵥ ν₁ + Γ_w_bar * (∑ i : Fin N, |ν₁ i|) + l₁ * Γ_f ^ 2 + ‖u‖ ^ 2 / (4 * l₁)) +
    b * (y ⬝ᵥ ν₂ + Γ_w_bar * (∑ i : Fin N, |ν₂ i|) + l₂ * Γ_f ^ 2 + ‖v‖ ^ 2 / (4 * l₂))
  linarith

private lemma scharnhorst_feature_norm_sq {r : ℕ}
    {x : Fin N → X} {c : Fin N → EuclideanSpace ℝ (Fin n_f)}
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X)
    {Φ : Matrix (Fin (N + 1) × Fin n_f) (Fin r) ℝ}
    (hPhi : IsFeatureFactorization
      (kernelBlockMat H (Fin.snoc x x_test) (Fin.snoc x x_test)) Φ)
    (ν : Fin N → ℝ) :
    let g_θ : Fin r → ℝ :=
      (testFeatureMat Φ)ᵀ *ᵥ h.ofLp - ((trainFeatureMat Φ)ᵀ * measBlockMat c) *ᵥ ν
    g_θ ⬝ᵥ g_θ =
      ‖RKHS.kerFun H x_test h - ∑ i : Fin N, ν i • RKHS.kerFun H (x i) (c i)‖ ^ 2 := by
  intro g_θ
  let z : Fin (N + 1) → X := Fin.snoc x x_test
  let u_test : Fin r → ℝ := (testFeatureMat Φ)ᵀ *ᵥ h.ofLp
  let u_train : Fin r → ℝ := ((trainFeatureMat Φ)ᵀ * measBlockMat c) *ᵥ ν
  have hker_eval : ∀ (z₁ z₂ : X) (v₁ v₂ : EuclideanSpace ℝ (Fin n_f)),
      ⟪v₁, RKHS.kernel H z₁ z₂ v₂⟫_ℝ =
        ∑ a : Fin n_f, ∑ b : Fin n_f,
          v₁.ofLp a * v₂.ofLp b *
            ⟪EuclideanSpace.single a (1 : ℝ),
              RKHS.kernel H z₁ z₂ (EuclideanSpace.single b (1 : ℝ))⟫_ℝ := by
    intro z₁ z₂ v₁ v₂
    have hv₁ : v₁ = ∑ a : Fin n_f, v₁.ofLp a • EuclideanSpace.single a (1 : ℝ) := by
      ext a
      simp [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    have hv₂ : v₂ = ∑ b : Fin n_f, v₂.ofLp b • EuclideanSpace.single b (1 : ℝ) := by
      ext b
      simp [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    conv_lhs => rw [hv₁, hv₂]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, inner_smul_right]
    ring
  have hPhi_entry : ∀ (p q : Fin (N + 1)) (a b : Fin n_f),
      (∑ k : Fin r, Φ (p, a) k * Φ (q, b) k) =
        ⟪EuclideanSpace.single a (1 : ℝ),
          RKHS.kernel H (z p) (z q) (EuclideanSpace.single b (1 : ℝ))⟫_ℝ := by
    intro p q a b
    have hmul := congr_fun (congr_fun hPhi.1 (p, a)) (q, b)
    simpa only [Matrix.mul_apply, transpose_apply, kernelBlockMat_apply] using hmul.symm
  have ht1 : u_test ⬝ᵥ u_test = ⟪h, RKHS.kernel H x_test x_test h⟫_ℝ := by
    rw [hker_eval]
    simp only [u_test, dotProduct, mulVec, transpose_apply, testFeatureMat_apply]
    calc ∑ k : Fin r,
          (∑ a : Fin n_f, Φ (Fin.last N, a) k * h.ofLp a) *
            (∑ b : Fin n_f, Φ (Fin.last N, b) k * h.ofLp b)
        = ∑ k : Fin r, ∑ a : Fin n_f, ∑ b : Fin n_f,
            h.ofLp a * h.ofLp b * (Φ (Fin.last N, a) k * Φ (Fin.last N, b) k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ a : Fin n_f, ∑ b : Fin n_f,
            h.ofLp a * h.ofLp b * ∑ k : Fin r, Φ (Fin.last N, a) k * Φ (Fin.last N, b) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ a : Fin n_f, ∑ b : Fin n_f,
            h.ofLp a * h.ofLp b *
              ⟪EuclideanSpace.single a (1 : ℝ),
                RKHS.kernel H x_test x_test (EuclideanSpace.single b (1 : ℝ))⟫_ℝ := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hPhi_entry (Fin.last N) (Fin.last N) a b]
          simp [z]
  have ht2 : u_test ⬝ᵥ u_train =
      ∑ i : Fin N, ν i * ⟪h, RKHS.kernel H x_test (x i) (c i)⟫_ℝ := by
    have htrain_coord : ∀ k : Fin r,
        u_train k = ∑ i : Fin N, ∑ b : Fin n_f, ν i * (c i).ofLp b * Φ (i.castSucc, b) k := by
      intro k
      dsimp only [u_train]
      rw [← Matrix.mulVec_mulVec]
      simp only [mulVec, dotProduct, transpose_apply, trainFeatureMat_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change Φ (i.castSucc, b) k * (measBlockMat c *ᵥ ν) (i, b) = _
      rw [measBlockMat_mulVec]
      ring
    simp only [dotProduct, htrain_coord]
    calc ∑ k : Fin r,
          u_test k * ∑ i : Fin N, ∑ b : Fin n_f, ν i * (c i).ofLp b * Φ (i.castSucc, b) k
        = ∑ k : Fin r, ∑ a : Fin n_f, ∑ i : Fin N, ∑ b : Fin n_f,
            ν i * (h.ofLp a * (c i).ofLp b * (Φ (Fin.last N, a) k * Φ (i.castSucc, b) k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [u_test, mulVec, dotProduct, transpose_apply, testFeatureMat_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ i : Fin N, ν i * ∑ a : Fin n_f, ∑ b : Fin n_f,
            h.ofLp a * (c i).ofLp b *
              ∑ k : Fin r, Φ (Fin.last N, a) k * Φ (i.castSucc, b) k := by
          rw [Finset.sum_comm]
          trans ∑ a : Fin n_f, ∑ i : Fin N, ∑ b : Fin n_f, ∑ k : Fin r,
              ν i * (h.ofLp a * (c i).ofLp b * (Φ (Fin.last N, a) k * Φ (i.castSucc, b) k))
          · refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i : Fin N, ν i * ⟪h, RKHS.kernel H x_test (x i) (c i)⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [hker_eval]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hPhi_entry (Fin.last N) i.castSucc a b]
          simp [z]
  have ht3 : u_train ⬝ᵥ u_train =
      ∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ⟪c i, RKHS.kernel H (x i) (x j) (c j)⟫_ℝ := by
    have htrain_coord : ∀ k : Fin r,
        u_train k = ∑ i : Fin N, ∑ a : Fin n_f, ν i * (c i).ofLp a * Φ (i.castSucc, a) k := by
      intro k
      dsimp only [u_train]
      rw [← Matrix.mulVec_mulVec]
      simp only [mulVec, dotProduct, transpose_apply, trainFeatureMat_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      change Φ (i.castSucc, a) k * (measBlockMat c *ᵥ ν) (i, a) = _
      rw [measBlockMat_mulVec]
      ring
    simp only [dotProduct, htrain_coord]
    calc ∑ k : Fin r,
          (∑ i : Fin N, ∑ a : Fin n_f, ν i * (c i).ofLp a * Φ (i.castSucc, a) k) *
            (∑ j : Fin N, ∑ b : Fin n_f, ν j * (c j).ofLp b * Φ (j.castSucc, b) k)
        = ∑ k : Fin r, ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin n_f, ∑ b : Fin n_f,
            ν i * ν j * ((c i).ofLp a * (c j).ofLp b *
              (Φ (i.castSucc, a) k * Φ (j.castSucc, b) k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ∑ a : Fin n_f, ∑ b : Fin n_f,
            (c i).ofLp a * (c j).ofLp b *
              ∑ k : Fin r, Φ (i.castSucc, a) k * Φ (j.castSucc, b) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i : Fin N, ∑ j : Fin N, ν i * ν j * ⟪c i, RKHS.kernel H (x i) (x j) (c j)⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [hker_eval]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hPhi_entry i.castSucc j.castSucc a b]
          simp [z]
  have hexp : g_θ ⬝ᵥ g_θ = u_test ⬝ᵥ u_test + u_train ⬝ᵥ u_train - 2 * (u_test ⬝ᵥ u_train) := by
    change (u_test - u_train) ⬝ᵥ (u_test - u_train) = _
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm u_train u_test]
    ring
  rw [hexp, ht1, ht2, ht3, scharnhorstDualObj_rkhsNorm_sq]

/-- **Strong duality for Scharnhorst et al.'s dual formulation** (`\label{eq:dual_scharnhorst}`,
eq. (9), `main.tex:565–570`): Under Assumptions 1 and 2 with uniform point-wise bounded noise
`|w_i| < \bar{\Gamma}_w`, the worst-case RKHS bound equals the infimum of `scharnhorstDualObj`
over `ν ∈ ℝ^N` and `λ > 0`. -/
theorem infDimWorstCaseBound_eq_sInf_scharnhorstDualObj {x : Fin N → X}
    {c : Fin N → EuclideanSpace ℝ (Fin n_f)} {y : Fin N → ℝ}
    {Γ_w_bar Γ_f : ℝ} (hΓw : 0 < Γ_w_bar) {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x c y f_tr w)
    (h : EuclideanSpace ℝ (Fin n_f)) (x_test : X) :
    infDimWorstCaseBound H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f h x_test =
      sInf { d : ℝ | ∃ (ν : Fin N → ℝ) (lam : ℝ), 0 < lam ∧
        d = scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test ν lam } := by
  let S : Set ℝ := { d : ℝ | ∃ (ν : Fin N → ℝ) (lam : ℝ), 0 < lam ∧
    d = scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test ν lam }
  have hS_ne : S.Nonempty :=
    ⟨scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test 0 1, 0, 1, zero_lt_one, rfl⟩
  have hp_tr :
      (f_tr, w) ∈ infDimFeasibleSet H x c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f := by
    rw [mem_infDimFeasibleSet_iff]
    exact ⟨fun i ↦ (hdata i).symm, fun j ↦ (hw.2.2.2 j).le,
      (pow_lt_pow_left₀ hf.2 (norm_nonneg _) (by norm_num)).le⟩
  have hS_bdd : BddBelow S := by
    refine ⟨⟪h, f_tr x_test⟫_ℝ, ?_⟩
    rintro d ⟨ν, lam, hlam, rfl⟩
    exact eval_le_scharnhorstDualObj H hΓw h x_test hp_tr ν hlam
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro d ⟨ν, lam, hlam, rfl⟩
    rw [infDimWorstCaseBound_def]
    refine csSup_le (Set.Nonempty.image _ ⟨(f_tr, w), hp_tr⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact eval_le_scharnhorstDualObj H hΓw h x_test hp ν hlam
  · obtain ⟨r, Φ, _, hPhi⟩ :=
      exists_isFeatureFactorization (kernelBlockMat_posSemidef H (Fin.snoc x x_test))
    rw [← finDimWorstCaseBound_eq_infDimWorstCaseBound H x c y (pointwiseNoiseMats N)
      (fun _ ↦ Γ_w_bar) Γ_f h x_test hPhi]
    obtain ⟨θ_tr, hθ_tr_norm, hθ_tr_res⟩ :=
      exists_interpolating_feature_vec H x_test hf hdata hPhi
    have hw_abs_lt : ∀ i : Fin N, |w i| < Γ_w_bar := by
      intro i
      have hpt := (boundedNoiseAssump_pointwise_iff (fun _ ↦ Γ_w_bar) w).mp hw
      have hsq : |w i| ^ 2 < Γ_w_bar ^ 2 := by simpa [sq_abs] using hpt.2 i
      nlinarith [abs_nonneg (w i), hΓw]
    let res : (Fin r → ℝ) → Fin N → ℝ :=
      fun θ ↦ y - (measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)
    let ι := Option (Fin N ⊕ Fin N)
    let f₀ : (Fin r → ℝ) → ℝ := fun θ ↦ -(h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ))
    let g : ι → (Fin r → ℝ) → ℝ := fun idx θ ↦ match idx with
      | none => θ ⬝ᵥ θ - Γ_f ^ 2
      | some (Sum.inl i) => res θ i - Γ_w_bar
      | some (Sum.inr i) => -(res θ i) - Γ_w_bar
    have hquad_pt : ∀ (v : Fin N → ℝ) (i : Fin N),
        v ⬝ᵥ (pointwiseNoiseMats N i *ᵥ v) = (v i) ^ 2 := by
      intro v i
      simp only [pointwiseNoiseMats, dotProduct, mulVec, Matrix.single_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi_m; exact absurd (Finset.mem_univ i) hi_m
      · intro a _ hai; simp [Ne.symm hai]
      · intro hi_m; exact absurd (Finset.mem_univ i) hi_m
    have hfeas_eq :
        TauCeti.ineqFeasibleSet Set.univ g =
          finDimFeasibleSet c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ := by
      ext θ
      rw [TauCeti.mem_ineqFeasibleSet_iff, mem_finDimFeasibleSet_iff]
      simp only [Set.mem_univ, true_and]
      constructor
      · intro hθ
        refine ⟨by simpa [g] using hθ none, fun i ↦ ?_⟩
        rw [hquad_pt]
        have h1 : res θ i - Γ_w_bar ≤ 0 := hθ (some (Sum.inl i))
        have h2 : -(res θ i) - Γ_w_bar ≤ 0 := hθ (some (Sum.inr i))
        have habs : |res θ i| ≤ Γ_w_bar := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (res θ i), abs_nonneg (res θ i)]
      · rintro ⟨hnorm, hnoise⟩ idx
        rcases idx with _ | (i | i)
        · simpa [g] using hnorm
        · have hi := hnoise i
          rw [hquad_pt] at hi
          have habs : |res θ i| ≤ Γ_w_bar := by
            nlinarith [sq_abs (res θ i), abs_nonneg (res θ i), hΓw]
          have hle := (abs_le.mp habs).2
          simpa [g] using sub_nonpos.mpr hle
        · have hi := hnoise i
          rw [hquad_pt] at hi
          have habs : |res θ i| ≤ Γ_w_bar := by
            nlinarith [sq_abs (res θ i), abs_nonneg (res θ i), hΓw]
          have hle := (abs_le.mp habs).1
          change -(res θ i) - Γ_w_bar ≤ 0
          linarith
    have hfeas_tr :
        θ_tr ∈ finDimFeasibleSet c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ := by
      rw [mem_finDimFeasibleSet_iff]
      refine ⟨hθ_tr_norm.le, fun i ↦ ?_⟩
      change (res θ_tr) ⬝ᵥ (pointwiseNoiseMats N i *ᵥ res θ_tr) ≤ Γ_w_bar ^ 2
      dsimp only [res]
      rw [hθ_tr_res]
      exact (hw.2.2.2 i).le
    have hcomp :
        IsCompact (finDimFeasibleSet c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ) := by
      rw [Metric.isCompact_iff_isClosed_bounded]
      refine ⟨?_, ?_⟩
      · rw [← hfeas_eq, TauCeti.ineqFeasibleSet_def]
        have heq : {θ : Fin r → ℝ | θ ∈ Set.univ ∧ ∀ idx : ι, g idx θ ≤ 0} =
            ⋂ idx : ι, {θ : Fin r → ℝ | g idx θ ≤ 0} := by
          ext θ
          simp
        rw [heq]
        refine isClosed_iInter fun idx ↦ isClosed_le ?_ continuous_const
        rcases idx with _ | (i | i)
        · change Continuous fun θ : Fin r → ℝ ↦ θ ⬝ᵥ θ - Γ_f ^ 2
          fun_prop
        · change Continuous fun θ : Fin r → ℝ ↦ res θ i - Γ_w_bar
          fun_prop
        · change Continuous fun θ : Fin r → ℝ ↦ -(res θ i) - Γ_w_bar
          fun_prop
      · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin r → ℝ)]
        refine ⟨|Γ_f| + 1, fun θ hθ ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
        intro k
        have hk_sq : ‖θ k‖ ^ 2 ≤ θ ⬝ᵥ θ := by
          rw [Real.norm_eq_abs, sq_abs, dotProduct]
          simpa only [sq] using
            Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (θ i)) (Finset.mem_univ k)
        have hle : ‖θ k‖ ^ 2 ≤ (|Γ_f| + 1) ^ 2 := by
          nlinarith [sq_abs Γ_f, abs_nonneg Γ_f, hθ.1]
        nlinarith [norm_nonneg (θ k), abs_nonneg Γ_f]
    have hcont_obj : Continuous (fun θ : Fin r → ℝ ↦ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ)) := by
      fun_prop
    obtain ⟨θ_star, hθ_star_mem, hθ_star_max⟩ :=
      hcomp.exists_isMaxOn ⟨θ_tr, hfeas_tr⟩ hcont_obj.continuousOn
    have hval_star : finDimWorstCaseBound c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ h =
        h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) := by
      rw [finDimWorstCaseBound_def]
      refine le_antisymm ?_ (le_csSup (hcomp.image hcont_obj).bddAbove
        ⟨θ_star, hθ_star_mem, rfl⟩)
      refine csSup_le (Set.Nonempty.image _ ⟨θ_tr, hfeas_tr⟩) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact hθ_star_max hθ
    have hf₀_conv : ConvexOn ℝ Set.univ f₀ := by
      refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ ?_⟩
      simp only [f₀, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    have hg_conv : ∀ idx : ι, ConvexOn ℝ Set.univ (g idx) := by
      intro idx
      rcases idx with _ | (i | i)
      · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
        change (a • u + b • v) ⬝ᵥ (a • u + b • v) - Γ_f ^ 2 ≤
          a * (u ⬝ᵥ u - Γ_f ^ 2) + b * (v ⬝ᵥ v - Γ_f ^ 2)
        have hdiff_nn : 0 ≤ (u - v) ⬝ᵥ (u - v) :=
          Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
        have hident : (a • u + b • v) ⬝ᵥ (a • u + b • v) =
            a ^ 2 * (u ⬝ᵥ u) + 2 * a * b * (u ⬝ᵥ v) + b ^ 2 * (v ⬝ᵥ v) := by
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, dotProduct_comm v u]
          ring
        have hdiff_eq : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
          simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
          ring
        have hcomb_nn : 0 ≤ a * b * (u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v) := by
          rw [← hdiff_eq]
          exact mul_nonneg (mul_nonneg ha hb) hdiff_nn
        have hΓ : Γ_f ^ 2 = a * Γ_f ^ 2 + b * Γ_f ^ 2 := by rw [← add_mul, hab, one_mul]
        have ha_eq : a - a ^ 2 = a * b := by nlinarith
        have hb_eq : b - b ^ 2 = a * b := by nlinarith
        have hkey :
            (a • u + b • v) ⬝ᵥ (a • u + b • v) - Γ_f ^ 2 +
              a * b * (u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v) =
            a * (u ⬝ᵥ u - Γ_f ^ 2) + b * (v ⬝ᵥ v - Γ_f ^ 2) := by
          linear_combination hident - (u ⬝ᵥ u) * ha_eq - (v ⬝ᵥ v) * hb_eq - hΓ
        linarith
      · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
        have hy : y i = a * y i + b * y i := by rw [← add_mul, hab, one_mul]
        have hΓ : Γ_w_bar = a * Γ_w_bar + b * Γ_w_bar := by rw [← add_mul, hab, one_mul]
        simp only [g, res, Pi.sub_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        linarith
      · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
        have hy : y i = a * y i + b * y i := by rw [← add_mul, hab, one_mul]
        have hΓ : Γ_w_bar = a * Γ_w_bar + b * Γ_w_bar := by rw [← add_mul, hab, one_mul]
        simp only [g, res, Pi.sub_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        linarith
    have hsl : TauCeti.HasSlaterCondition Set.univ g := by
      rw [TauCeti.hasSlaterCondition_iff]
      refine ⟨θ_tr, Set.mem_univ θ_tr, fun idx ↦ ?_⟩
      rcases idx with _ | (i | i)
      · simpa [g] using hθ_tr_norm
      · change res θ_tr i - Γ_w_bar < 0
        dsimp only [res]
        rw [hθ_tr_res]
        linarith [(abs_lt.mp (hw_abs_lt i)).2]
      · change -(res θ_tr i) - Γ_w_bar < 0
        dsimp only [res]
        rw [hθ_tr_res]
        linarith [(abs_lt.mp (hw_abs_lt i)).1]
    have hfeas_star : θ_star ∈ TauCeti.ineqFeasibleSet Set.univ g := by
      rwa [hfeas_eq]
    have hmin_star : IsMinOn f₀ (TauCeti.ineqFeasibleSet Set.univ g) θ_star := by
      rw [isMinOn_iff, hfeas_eq]
      intro θ hθ
      have hle : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) ≤ h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ_star) :=
        hθ_star_max hθ
      exact neg_le_neg hle
    obtain ⟨μ, hμ_sad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
      convex_univ hf₀_conv hg_conv hsl hfeas_star hmin_star
    obtain ⟨_, hμ_nn, hμ_compl, hμ_min⟩ :=
      TauCeti.isLagrangianSaddleOn_iff_feasible_compl.mp hμ_sad
    let μ0 : ℝ := μ none
    let ν : Fin N → ℝ := fun i ↦ μ (some (Sum.inr i)) - μ (some (Sum.inl i))
    have hμ0_nn : 0 ≤ μ0 := hμ_nn none
    have hsum_option : ∀ θ : Fin r → ℝ,
        ∑ idx : ι, μ idx * g idx θ =
          μ0 * (θ ⬝ᵥ θ - Γ_f ^ 2) - (∑ i : Fin N, ν i * res θ i) -
            Γ_w_bar * ∑ i : Fin N, (μ (some (Sum.inl i)) + μ (some (Sum.inr i))) := by
      intro θ
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      simp only [g, μ0, ν]
      rw [Finset.mul_sum]
      have hsub_eq :
          (∑ i : Fin N, μ (some (Sum.inl i)) * (res θ i - Γ_w_bar) +
            ∑ i : Fin N, μ (some (Sum.inr i)) * (-res θ i - Γ_w_bar)) =
          -(∑ i : Fin N, (μ (some (Sum.inr i)) - μ (some (Sum.inl i))) * res θ i) -
            ∑ i : Fin N, Γ_w_bar * (μ (some (Sum.inl i)) + μ (some (Sum.inr i))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hlag_star : TauCeti.ineqLagrangian f₀ g θ_star μ =
        -(finDimWorstCaseBound c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ h) := by
      rw [TauCeti.ineqLagrangian_def, hval_star]
      have hz : ∑ idx : ι, μ idx * g idx θ_star = 0 :=
        Finset.sum_eq_zero fun idx _ ↦ hμ_compl idx
      rw [hz, add_zero]
    let g_θ : Fin r → ℝ :=
      (testFeatureMat Φ)ᵀ *ᵥ h.ofLp - ((trainFeatureMat Φ)ᵀ * measBlockMat c) *ᵥ ν
    have hlin_θ : ∀ θ : Fin r → ℝ,
        h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) -
          ∑ i : Fin N, ν i * ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) i =
        g_θ ⬝ᵥ θ := by
      intro θ
      have h1 : h.ofLp ⬝ᵥ (testFeatureMat Φ *ᵥ θ) = ((testFeatureMat Φ)ᵀ *ᵥ h.ofLp) ⬝ᵥ θ := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have h2 : ∑ i : Fin N, ν i * ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) i =
          (((trainFeatureMat Φ)ᵀ * measBlockMat c) *ᵥ ν) ⬝ᵥ θ := by
        change ν ⬝ᵥ ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ)) = _
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      dsimp only [g_θ]
      rw [sub_dotProduct, h1, h2]
    have habs_le_sum : ∑ i : Fin N, |ν i| ≤
        ∑ i : Fin N, (μ (some (Sum.inl i)) + μ (some (Sum.inr i))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [ν]
      have h1 := hμ_nn (some (Sum.inl i))
      have h2 := hμ_nn (some (Sum.inr i))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbound_eps : ∀ ε : ℝ, 0 < ε →
        sInf S ≤
          finDimWorstCaseBound c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ h +
            ε * Γ_f ^ 2 := by
      intro ε hε
      let lam : ℝ := μ0 + ε
      have hlam_pos : 0 < lam := by linarith
      let θ_opt : Fin r → ℝ := (1 / (2 * lam)) • g_θ
      have hmin_opt := hμ_min θ_opt (Set.mem_univ θ_opt)
      rw [hlag_star, TauCeti.ineqLagrangian_def, hsum_option θ_opt] at hmin_opt
      have hnu_res : ∑ i : Fin N, ν i * res θ_opt i =
          y ⬝ᵥ ν -
            ∑ i : Fin N, ν i * ((measBlockMat c)ᵀ *ᵥ (trainFeatureMat Φ *ᵥ θ_opt)) i := by
        simp only [res, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hquad_opt : g_θ ⬝ᵥ θ_opt - lam * (θ_opt ⬝ᵥ θ_opt) = g_θ ⬝ᵥ g_θ / (4 * lam) := by
        dsimp only [θ_opt]
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        field_simp [hlam_ne]
        ring
      have hθ_nn : 0 ≤ θ_opt ⬝ᵥ θ_opt := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
      have hnorm_eq := scharnhorst_feature_norm_sq (c := c) H h x_test hPhi ν
      have hdual_le :
          scharnhorstDualObj H x c y Γ_w_bar Γ_f h x_test ν lam ≤
            finDimWorstCaseBound c y (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) Γ_f Φ h +
              ε * Γ_f ^ 2 := by
        rw [scharnhorstDualObj_def, ← hnorm_eq]
        have h1 : g_θ ⬝ᵥ g_θ / (4 * lam) = g_θ ⬝ᵥ θ_opt - lam * (θ_opt ⬝ᵥ θ_opt) :=
          hquad_opt.symm
        rw [h1, ← hlin_θ θ_opt]
        have hl1_mul := mul_le_mul_of_nonneg_left habs_le_sum hΓw.le
        have heps_nn : 0 ≤ ε * (θ_opt ⬝ᵥ θ_opt) := mul_nonneg hε.le hθ_nn
        simp only [f₀] at hmin_opt
        rw [hnu_res] at hmin_opt
        dsimp only [lam]
        linarith
      exact (csInf_le hS_bdd ⟨ν, lam, hlam_pos, rfl⟩).trans hdual_le
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hΓf_sq_pos : 0 < Γ_f ^ 2 := sq_pos_of_pos hf.1
    have hε_pos : 0 < δ / Γ_f ^ 2 := div_pos hδ hΓf_sq_pos
    have hstep := hbound_eps (δ / Γ_f ^ 2) hε_pos
    rwa [div_mul_cancel₀ δ (ne_of_gt hΓf_sq_pos)] at hstep

end ScharnhorstDual

/-! ### Reed et al. (2025) Error-Splitting Closed-Form Bound (`main.tex:638–671`) -/

section ReedBound

variable {X : Type*} {N : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin 1))]

/-- Scaling factor `\beta^f_{\max} = \sqrt{\Gamma_f^2 - \inf_{|w_i| \le \bar{\Gamma}_w}
\|y - w\|_{\hat{K}_\sigma^{-1}}^2}` from Reed et al. (2025) (`\label{eq:bound_reed}`, eq. (11),
`main.tex:646–654`). -/
@[expose] noncomputable def reedBetaMax (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    (P_w : Fin N → Matrix (Fin N) (Fin N) ℝ) (Γ_w_bar Γ_f : ℝ)
    (σ : Fin N → ℝ) : ℝ :=
  Real.sqrt (Γ_f ^ 2 - sInf { val : ℝ | ∃ w' : Fin N → ℝ, (∀ i, |w' i| ≤ Γ_w_bar) ∧
    val = (y - w') ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w')) })

/-- Definitional unfolding of `reedBetaMax`. -/
theorem reedBetaMax_def (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    (P_w : Fin N → Matrix (Fin N) (Fin N) ℝ) (Γ_w_bar Γ_f : ℝ)
    (σ : Fin N → ℝ) :
    reedBetaMax H x c y P_w Γ_w_bar Γ_f σ =
      Real.sqrt (Γ_f ^ 2 - sInf { val : ℝ | ∃ w' : Fin N → ℝ, (∀ i, |w' i| ≤ Γ_w_bar) ∧
        val = (y - w') ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w')) }) :=
  rfl

/-- Existence and attainment of the constrained quadratic minimum in `reedBetaMax`
(`\label{eq:bound_reed}`, eq. (11), `main.tex:646–654`): when `0 ≤ \bar{\Gamma}_w` and the
Gram matrix `\hat{K}_σ` is positive definite, the `sInf` over the compact box
`{w' | ∀ i, |w'_i| ≤ \bar{\Gamma}_w}` is attained by a feasible minimizer `w_min` with
nonnegative weighted norm squared. -/
theorem exists_min_reedBetaMax (x : Fin N → X)
    (c : Fin N → EuclideanSpace ℝ (Fin 1)) (y : Fin N → ℝ)
    (P_w : Fin N → Matrix (Fin N) (Fin N) ℝ) {Γ_w_bar : ℝ} (hΓw : 0 ≤ Γ_w_bar)
    (Γ_f : ℝ) (σ : Fin N → ℝ)
    (hG : (gramMat H x c P_w σ).PosDef) :
    ∃ w_min : Fin N → ℝ, (∀ i, |w_min i| ≤ Γ_w_bar) ∧
      0 ≤ (y - w_min) ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w_min)) ∧
      (∀ w' : Fin N → ℝ, (∀ i, |w' i| ≤ Γ_w_bar) →
        (y - w_min) ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w_min)) ≤
          (y - w') ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w'))) ∧
      sInf { val : ℝ | ∃ w' : Fin N → ℝ, (∀ i, |w' i| ≤ Γ_w_bar) ∧
        val = (y - w') ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w')) } =
        (y - w_min) ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w_min)) ∧
      reedBetaMax H x c y P_w Γ_w_bar Γ_f σ =
        Real.sqrt (Γ_f ^ 2 -
          (y - w_min) ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w_min))) := by
  let B : Set (Fin N → ℝ) := { w' : Fin N → ℝ | ∀ i, |w' i| ≤ Γ_w_bar }
  let φ : (Fin N → ℝ) → ℝ := fun w' ↦ (y - w') ⬝ᵥ ((gramMat H x c P_w σ)⁻¹ *ᵥ (y - w'))
  have hB_eq : B = Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-Γ_w_bar) Γ_w_bar := by
    ext w'
    simp only [B, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hB_comp : IsCompact B := by
    rw [hB_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hB_ne : B.Nonempty := ⟨0, fun _ ↦ by simpa using hΓw⟩
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    fun_prop
  obtain ⟨w_min, hw_min_mem, hw_min_isMin⟩ :=
    hB_comp.exists_isMinOn hB_ne hφ_cont.continuousOn
  have hnn : 0 ≤ φ w_min := by
    simpa [φ] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (y - w_min)
  have hsInf_eq :
      sInf { val : ℝ | ∃ w' : Fin N → ℝ, (∀ i, |w' i| ≤ Γ_w_bar) ∧ val = φ w' } = φ w_min := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨φ w_min, ?_⟩ ⟨w_min, hw_min_mem, rfl⟩
      rintro val ⟨w', hw', rfl⟩
      exact hw_min_isMin hw'
    · refine le_csInf ⟨φ w_min, w_min, hw_min_mem, rfl⟩ ?_
      rintro val ⟨w', hw', rfl⟩
      exact hw_min_isMin hw'
  refine ⟨w_min, hw_min_mem, hnn, fun w' hw' ↦ hw_min_isMin hw', hsInf_eq, ?_⟩
  rw [reedBetaMax_def, hsInf_eq]

/-- **Reed et al. (2025), Theorem 2 error-splitting bound** (`\label{eq:bound_reed}`, eq. (11),
`main.tex:646–654`): Separating the prediction error into the noiseless-target GP error plus
`ℓ₁` noise propagation yields
`|f_tr(x_{N+1}) - f^μ_σ(x_{N+1})| ≤ \beta^f_{\max} \sqrt{\Sigma_\sigma(x_{N+1})} +
  \bar{\Gamma}_w \|\hat{K}_\sigma^{-1} K^f_{1:N,N+1}\|_1`. -/
theorem reed_error_splitting_bound {x : Fin N → X} {y : Fin N → ℝ}
    {Γ_w_bar Γ_f : ℝ} {f_tr : H} {w : Fin N → ℝ}
    (hw : BoundedNoiseAssump (pointwiseNoiseMats N) (fun _ ↦ Γ_w_bar) w)
    (hf : RKHSNormAssump H Γ_f f_tr)
    (hdata : DataConsistent H x (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) y f_tr w)
    (x_test : X) {σ : Fin N → ℝ} (hσ : PosNoiseParams σ) :
    let c1 : Fin N → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let K_hat_inv := (gramMat H x c1 (pointwiseNoiseMats N) σ)⁻¹
    let k_xt : Fin N → ℝ :=
      fun j ↦ kernelBlockMat H x (fun _ : Fin 1 ↦ x_test) (j, 0) (0, 0)
    |(f_tr x_test - gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0| ≤
      reedBetaMax H x c1 y (pointwiseNoiseMats N) Γ_w_bar Γ_f σ *
        Real.sqrt (gpPosteriorCov H x c1 (pointwiseNoiseMats N) σ x_test 0 0) +
      Γ_w_bar * ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| := by
  intro c1 K_hat_inv k_xt
  let y_clean : Fin N → ℝ := fun i ↦ (f_tr (x i)).ofLp 0
  have hy_clean_eq : y_clean = y - w := by
    ext i
    have hdi := hdata i
    have hc : ⟪c1 i, f_tr (x i)⟫_ℝ = (f_tr (x i)).ofLp 0 := by
      simp [c1, PiLp.inner_apply, EuclideanSpace.single]
    rw [hc] at hdi
    simp only [y_clean, Pi.sub_apply]
    linarith
  have hdata_clean : DataConsistent H x c1 y_clean f_tr (0 : Fin N → ℝ) := by
    intro i
    have hc : ⟪c1 i, f_tr (x i)⟫_ℝ = (f_tr (x i)).ofLp 0 := by
      simp [c1, PiLp.inner_apply, EuclideanSpace.single]
    simp [y_clean, hc]
  have hclean_noiseless :
      |(f_tr x_test - gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0| ≤
        Real.sqrt (Γ_f ^ 2 - y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean)) *
          Real.sqrt (gpPosteriorCov H x c1 (pointwiseNoiseMats N) σ x_test 0 0) := by
    let seq : ℕ → ℝ := fun n ↦
      dualBeta H x c1 y_clean (pointwiseNoiseMats N) (fun _ ↦ 1 / ((n : ℝ) + 1)) Γ_f σ *
        Real.sqrt (gpPosteriorCov H x c1 (pointwiseNoiseMats N) σ x_test 0 0)
    have hseq_ge : ∀ n : ℕ,
        |(f_tr x_test - gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0| ≤
          seq n := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hnoise_ε : BoundedNoiseAssump (pointwiseNoiseMats N)
          (fun _ ↦ 1 / ((n : ℝ) + 1)) (0 : Fin N → ℝ) := by
        unfold pointwiseNoiseMats
        rw [boundedNoiseAssump_pointwise_iff]
        exact ⟨fun _ ↦ hε, fun _ ↦ by
          simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          positivity⟩
      exact scalar_suboptimal_bound H hnoise_ε hf hdata_clean x_test hσ
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have harg_tendsto : Tendsto (fun n : ℕ ↦
        Γ_f ^ 2 + ∑ _j : Fin N, (1 / ((n : ℝ) + 1)) ^ 2 / (σ _j) ^ 2 -
          y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean)) atTop
        (𝓝 (Γ_f ^ 2 - y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean))) := by
      have hsum_t : Tendsto (fun n : ℕ ↦
          ∑ j : Fin N, (1 / ((n : ℝ) + 1)) ^ 2 / (σ j) ^ 2) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ ∑ j : Fin N, (1 / ((n : ℝ) + 1)) ^ 2 / (σ j) ^ 2) =
            fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 * ∑ j : Fin N, ((σ j) ^ 2)⁻¹ := by
          ext n
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        rw [heq]
        have hterm : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 *
            ∑ j : Fin N, ((σ j) ^ 2)⁻¹)
            atTop (𝓝 ((0 : ℝ) ^ 2 * ∑ j : Fin N, ((σ j) ^ 2)⁻¹)) :=
          (hinv_tendsto.pow 2).mul tendsto_const_nhds
        simpa using hterm
      have hsub_t := (tendsto_const_nhds (x := Γ_f ^ 2)).add hsum_t
      have hsub_t' := hsub_t.sub (tendsto_const_nhds (x := y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean)))
      simpa using hsub_t'
    have hseq_tendsto : Tendsto seq atTop
        (𝓝 (Real.sqrt (Γ_f ^ 2 - y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean)) *
          Real.sqrt (gpPosteriorCov H x c1 (pointwiseNoiseMats N) σ x_test 0 0))) := by
      dsimp only [seq, dualBeta_def]
      exact (Real.continuous_sqrt.continuousAt.tendsto.comp harg_tendsto).mul tendsto_const_nhds
    exact ge_of_tendsto' hseq_tendsto hseq_ge
  have hmean_split :
      (gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0 -
        (gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0 =
      ∑ i : Fin N, (K_hat_inv *ᵥ k_xt) i * w i := by
    have hK_sym : K_hat_invᵀ = K_hat_inv := by
      have hh := (gramMat_posDef H x c1 hw.2.1 hw.2.2.1 hσ).inv.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    have hrow_eq : ∀ j : Fin N,
        (kernelBlockMat H (fun _ : Fin 1 ↦ x_test) x * measBlockMat c1) (0, 0) j = k_xt j := by
      intro j
      simp only [Matrix.mul_apply, measBlockMat_apply, c1, EuclideanSpace.single,
        PiLp.ofLp_single, Pi.single_apply,
        Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one, k_xt]
        rw [← kernelBlockMat_transpose H x (fun _ : Fin 1 ↦ x_test), transpose_apply]
      · intro i _ hij
        simp [hij]
      · intro hj_m; exact absurd (Finset.mem_univ j) hj_m
    have hdiff_y : ∀ j : Fin N, y j - y_clean j = w j := by
      intro j
      have hfj := congr_fun hy_clean_eq j
      simp only [Pi.sub_apply] at hfj
      linarith
    simp only [gpPosteriorMean_def, WithLp.ofLp_toLp, mulVec, dotProduct]
    simp only [Matrix.mul_apply, hrow_eq]
    have hcol_sym : ∀ j : Fin N,
        (∑ l : Fin N, K_hat_inv j l * k_xt l) =
          (∑ l : Fin N, k_xt l * K_hat_inv l j) := by
      intro j
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hij := congr_fun (congr_fun hK_sym l) j
      simp only [transpose_apply] at hij
      rw [hij, mul_comm]
    calc ∑ j : Fin N, (∑ i : Fin N, k_xt i * K_hat_inv i j) * y j -
          ∑ j : Fin N, (∑ i : Fin N, k_xt i * K_hat_inv i j) * y_clean j
        = ∑ j : Fin N, (∑ i : Fin N, K_hat_inv j i * k_xt i) * (y j - y_clean j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hcol_sym j, ← mul_sub]
      _ = ∑ j : Fin N, (∑ i : Fin N, K_hat_inv j i * k_xt i) * w j := by
          simp_rw [hdiff_y]
  have hw_abs : ∀ i : Fin N, |w i| ≤ Γ_w_bar := by
    intro i
    have hpt := (boundedNoiseAssump_pointwise_iff (fun _ ↦ Γ_w_bar) w).mp hw
    have habs_sq : |w i| ^ 2 ≤ Γ_w_bar ^ 2 := by simpa [sq_abs] using (hpt.2 i).le
    nlinarith [abs_nonneg (w i), hpt.1 i]
  have hnoise_term :
      |∑ i : Fin N, (K_hat_inv *ᵥ k_xt) i * w i| ≤
        Γ_w_bar * ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| := by
    calc |∑ i : Fin N, (K_hat_inv *ᵥ k_xt) i * w i|
        ≤ ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i * w i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| * |w i| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| * Γ_w_bar :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw_abs i) (abs_nonneg _)
      _ = Γ_w_bar * ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hbeta_le :
      Real.sqrt (Γ_f ^ 2 - y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean)) ≤
        reedBetaMax H x c1 y (pointwiseNoiseMats N) Γ_w_bar Γ_f σ := by
    rw [reedBetaMax]
    refine Real.sqrt_le_sqrt ?_
    let S_w := { val : ℝ | ∃ w' : Fin N → ℝ, (∀ i, |w' i| ≤ Γ_w_bar) ∧
      val = (y - w') ⬝ᵥ (K_hat_inv *ᵥ (y - w')) }
    have hS_bdd : BddBelow S_w := by
      refine ⟨0, ?_⟩
      rintro val ⟨w', _, rfl⟩
      simpa using (gramMat_posDef H x c1 hw.2.1 hw.2.2.1 hσ).inv.posSemidef.dotProduct_mulVec_nonneg
        (y - w')
    have hmem_w : y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean) ∈ S_w :=
      ⟨w, hw_abs, by rw [hy_clean_eq]⟩
    have hinf_le : sInf S_w ≤ y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean) :=
      csInf_le hS_bdd hmem_w
    linarith
  have htri :
      |(f_tr x_test - gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0| ≤
        |(f_tr x_test - gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0| +
          |(gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0 -
            (gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0| := by
    have hsplit :
        (f_tr x_test - gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0 =
          (f_tr x_test - gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0 -
            ((gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0 -
              (gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0) := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
      ring
    rw [hsplit]
    exact abs_sub _ _
  calc |(f_tr x_test - gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0|
      ≤ |(f_tr x_test - gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0| +
          |(gpPosteriorMean H x c1 y (pointwiseNoiseMats N) σ x_test).ofLp 0 -
            (gpPosteriorMean H x c1 y_clean (pointwiseNoiseMats N) σ x_test).ofLp 0| := htri
    _ ≤ Real.sqrt (Γ_f ^ 2 - y_clean ⬝ᵥ (K_hat_inv *ᵥ y_clean)) *
          Real.sqrt (gpPosteriorCov H x c1 (pointwiseNoiseMats N) σ x_test 0 0) +
        Γ_w_bar * ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| := by
          rw [hmean_split]
          exact add_le_add hclean_noiseless hnoise_term
    _ ≤ reedBetaMax H x c1 y (pointwiseNoiseMats N) Γ_w_bar Γ_f σ *
          Real.sqrt (gpPosteriorCov H x c1 (pointwiseNoiseMats N) σ x_test 0 0) +
        Γ_w_bar * ∑ i : Fin N, |(K_hat_inv *ᵥ k_xt) i| := by
          gcongr

end ReedBound

end Papers.arxiv_2603_16481
