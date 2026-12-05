module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Smerlak, "Optimal Trading Filters
   and the Value of Predictive Signals", arXiv:2610.24558 (v1),
   https://arxiv.org/abs/2610.24558v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Stationary Quadratic Trading and Wiener-Hopf Adapted Optimization

This module formalizes Section II and Appendix A.1
of Matteo Smerlak, *Optimal Trading Filters and the Value of Predictive Signals*
(`arXiv:2610.24558v1`).

## Main declarations

- `frictionSymbol`: Fourier symbol `\hat{f}(\omega) = \lambda + (\beta^2 + \omega^2)\hat{g}(\omega)`
  of the quadratic trading friction operator.
- `QuadraticTradingSpace`: real Hilbert space of square-integrable stationary observables with
  closed adapted subspace `\mathcal{M}`, dense friction domain `\mathcal{A}`, and causal spectral
  factorization `\mathsf{F}_+ : \mathcal{A} \simeq_{\mathbb{R}} \mathcal{M}`.
- `completion_of_squares`, `prediction_objective_eq`, `objective_le_optimalValue`,
  `objective_eq_optimalValue_iff`, `sSup_objective_eq`, `weak_normal_eq`,
  `gross_gain_eq_twice_optimalValue`, and `anticipative_gap_eq`: exact Wiener-Hopf solution,
  uniqueness, normal equation, gross-gain identity, and anticipative gap.
- `twoDimCausalTradingSpace`: explicit non-degenerate instantiation with strict causality gap.
- `kernel_forecast_reflection`: past/future convolution symmetry for conditional forecasts.
- `causalRegularizerR` and `causalRegularizerQ`: causal spectral regularizers and uniform bounds.

## Source correspondence

- `\label{eq:frictionsymbol}`: `frictionSymbol`.
- `\label{eq:problem}`: `QuadraticTradingSpace.sSup_objective_eq`.
- `\label{eq:compressedproblem}`, `\label{eq:compressedinverse}`:
  `QuadraticTradingSpace.optimalResponse`, `QuadraticTradingSpace.FPlus_optimalResponse`.
- `\label{eq:solution}`,
  `\label{prop:formaloptimization}`: `QuadraticTradingSpace.completion_of_squares`,
  `QuadraticTradingSpace.prediction_objective_eq`,
  `QuadraticTradingSpace.objective_le_optimalValue`,
  `QuadraticTradingSpace.objective_eq_optimalValue_iff`,
  `QuadraticTradingSpace.gross_gain_eq_twice_optimalValue`,
  `QuadraticTradingSpace.anticipative_gap_eq`.
- `\label{eq:conditionalforecast}`: `kernel_forecast_reflection`.
- `\label{app:outerfactor}` regularizers `\hat{R}_\varepsilon`, `\hat{Q}_\varepsilon`:
  `causalRegularizerR`, `causalRegularizerQ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24558

open scoped InnerProductSpace
open Filter MeasureTheory Topology

/-! ### 1. Quadratic Friction Symbol -/

/-- Fourier symbol `\hat{f}(\omega) = \lambda + (\beta^2 + \omega^2)\hat{g}(\omega)` of the
stationary quadratic friction operator combining inventory penalty `\lambda`, exposure bleeding
rate `\beta`, and transient price-impact spectrum `\hat{g}(\omega)`. -/
@[expose] def frictionSymbol (l β : ℝ) (gHat : ℝ → ℝ) (ω : ℝ) : ℝ :=
  l + (β ^ 2 + ω ^ 2) * gHat ω

/-- Definitional unfolding lemma for `frictionSymbol`. -/
theorem frictionSymbol_def (l β : ℝ) (gHat : ℝ → ℝ) (ω : ℝ) :
    frictionSymbol l β gHat ω = l + (β ^ 2 + ω ^ 2) * gHat ω := rfl

/-- Non-negativity of the friction symbol when `\lambda \ge 0` and `\hat{g}(\omega) \ge 0`. -/
theorem frictionSymbol_nonneg {l β ω : ℝ} {gHat : ℝ → ℝ} (hl : 0 ≤ l) (hg : 0 ≤ gHat ω) :
    0 ≤ frictionSymbol l β gHat ω := by
  unfold frictionSymbol
  positivity

/-- Strict positivity of the friction symbol when `\lambda > 0` and `\hat{g}(\omega) \ge 0`. -/
theorem frictionSymbol_pos_of_pos {l β ω : ℝ} {gHat : ℝ → ℝ} (hl : 0 < l) (hg : 0 ≤ gHat ω) :
    0 < frictionSymbol l β gHat ω := by
  unfold frictionSymbol
  have h1 : 0 ≤ (β ^ 2 + ω ^ 2) * gHat ω := by positivity
  linarith

/-- Lower bound `\lambda \le \hat{f}(\omega)` when `\hat{g}(\omega) \ge 0`. -/
theorem frictionSymbol_ge_left {l β ω : ℝ} {gHat : ℝ → ℝ} (hg : 0 ≤ gHat ω) :
    l ≤ frictionSymbol l β gHat ω := by
  unfold frictionSymbol
  have h1 : 0 ≤ (β ^ 2 + ω ^ 2) * gHat ω := by positivity
  linarith

/-- Evenness of `frictionSymbol` when the impact spectrum `\hat{g}` is even. -/
theorem frictionSymbol_even {l β : ℝ} {gHat : ℝ → ℝ} (hg : Function.Even gHat) :
    Function.Even (frictionSymbol l β gHat) := by
  intro ω
  simp only [frictionSymbol, neg_sq, hg ω]

/-! ### 2. Hilbert-Space Wiener-Hopf Formulation and Adapted Optimization -/

/-- Real Hilbert space `H` of square-integrable stationary observables equipped with a closed
adapted subspace `\mathcal{M}`, a dense admissible friction domain `\mathcal{A} \le \mathcal{M}`,
and a causal spectral factor `\mathsf{F}_+ : \mathcal{A} \simeq_{\mathbb{R}} \mathcal{M}` whose
inverse extends to a bounded linear operator `\mathsf{F}_+^{-1}` on `H`. -/
@[ext]
structure QuadraticTradingSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  /-- Closed subspace `\mathcal{M}` of adapted square-integrable observables. -/
  adapted : Submodule ℝ H
  /-- Existence of the orthogonal projection `\mathsf{P}` onto `\mathcal{M}`. -/
  hasProj : adapted.HasOrthogonalProjection
  /-- Admissible strategy domain `\mathcal{A} \subseteq \mathcal{M}` of finite-friction
  positions. -/
  domain : Submodule ℝ H
  /-- Every admissible strategy is adapted (`\mathcal{A} \le \mathcal{M}`). -/
  domain_le_adapted : domain ≤ adapted
  /-- Density of the finite-friction domain `\mathcal{A}` in `\mathcal{M}`. -/
  dense_domain : Submodule.topologicalClosure domain = adapted
  /-- Causal spectral factor `\mathsf{F}_+ : \mathcal{A} \simeq_{\mathbb{R}} \mathcal{M}`. -/
  FPlus : domain ≃ₗ[ℝ] adapted
  /-- Bounded inverse causal operator `\mathsf{F}_+^{-1}` on `H`. -/
  FPlusInv : H →L[ℝ] H
  /-- Restriction of `\mathsf{F}_+^{-1}` to `\mathcal{M}` agrees with `\mathsf{F}_+^{-1}`. -/
  FPlusInv_adapted : ∀ y : adapted, FPlusInv (y : H) = (FPlus.symm y : H)

section TradingSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

scoped instance instHasOrthogonalProjectionAdapted (S : QuadraticTradingSpace H) :
    S.adapted.HasOrthogonalProjection :=
  S.hasProj

/-- Orthogonal projection `\mathsf{P} : H \toL[\mathbb{R}] H` onto the adapted subspace. -/
noncomputable def QuadraticTradingSpace.proj (S : QuadraticTradingSpace H) : H →L[ℝ] H :=
  S.adapted.subtypeL ∘L S.adapted.orthogonalProjectionOnto

/-- Anticausal inverse operator `\mathsf{F}_-^{-1} = (\mathsf{F}_+^{-1})^*`. -/
noncomputable def QuadraticTradingSpace.FMinusInv (S : QuadraticTradingSpace H) : H →L[ℝ] H :=
  S.FPlusInv.adjoint

/-- Friction inner product `\langle x, y \rangle_F = \langle \mathsf{F}_+ x, \mathsf{F}_+ y \rangle`
on the admissible domain `\mathcal{A}`. -/
def QuadraticTradingSpace.frictionInner (S : QuadraticTradingSpace H) (x y : S.domain) : ℝ :=
  ⟪(S.FPlus x : H), (S.FPlus y : H)⟫_ℝ

/-- Squared friction norm `\|x\|_F^2 = \frac{1}{2}\|\mathsf{F}_+ x\|_2^2`. -/
noncomputable def QuadraticTradingSpace.frictionNormSq (S : QuadraticTradingSpace H)
    (x : S.domain) : ℝ :=
  (1 / 2 : ℝ) * ‖(S.FPlus x : H)‖ ^ 2

/-- Quadratic trading objective `J(\pi; \alpha) = \langle \alpha, \pi \rangle - \|\pi\|_F^2`. -/
noncomputable def QuadraticTradingSpace.objective (S : QuadraticTradingSpace H) (α : H)
    (x : S.domain) : ℝ :=
  ⟪α, (x : H)⟫_ℝ - S.frictionNormSq x

/-- Wiener-Hopf optimal-response policy
`\pi^\star = \mathsf{F}_+^{-1}\mathsf{P}\mathsf{F}_-^{-1}\alpha`. -/
noncomputable def QuadraticTradingSpace.optimalResponse (S : QuadraticTradingSpace H) (α : H) :
    S.domain :=
  S.FPlus.symm (S.adapted.orthogonalProjectionOnto (S.FMinusInv α))

/-- Anticipative value `v_{\mathrm{ant}}(\alpha) = \frac{1}{2}\|\mathsf{F}_-^{-1}\alpha\|_2^2`. -/
noncomputable def QuadraticTradingSpace.anticipativeValue (S : QuadraticTradingSpace H) (α : H) :
    ℝ :=
  (1 / 2 : ℝ) * ‖S.FMinusInv α‖ ^ 2

/-- Optimal adapted value
`v^\star(\alpha) = \frac{1}{2}\|\mathsf{P}\mathsf{F}_-^{-1}\alpha\|_2^2`. -/
noncomputable def QuadraticTradingSpace.optimalValue (S : QuadraticTradingSpace H) (α : H) : ℝ :=
  (1 / 2 : ℝ) * ‖(S.adapted.orthogonalProjectionOnto (S.FMinusInv α) : H)‖ ^ 2

@[simp]
theorem QuadraticTradingSpace.FPlus_optimalResponse (S : QuadraticTradingSpace H) (α : H) :
    S.FPlus (S.optimalResponse α) = S.adapted.orthogonalProjectionOnto (S.FMinusInv α) := by
  unfold QuadraticTradingSpace.optimalResponse
  simp

/-- Non-negativity of the squared friction norm. -/
theorem QuadraticTradingSpace.frictionNormSq_nonneg (S : QuadraticTradingSpace H) (x : S.domain) :
    0 ≤ S.frictionNormSq x := by
  unfold QuadraticTradingSpace.frictionNormSq
  positivity

/-- Non-negativity of the optimal adapted value. -/
theorem QuadraticTradingSpace.optimalValue_nonneg (S : QuadraticTradingSpace H) (α : H) :
    0 ≤ S.optimalValue α := by
  unfold QuadraticTradingSpace.optimalValue
  positivity

/-- Prediction-error form of the quadratic objective:
`J(\pi; \alpha) =
  v_{\mathrm{ant}}(\alpha) - \frac{1}{2}\|\mathsf{F}_+\pi - \mathsf{F}_-^{-1}\alpha\|_2^2`. -/
theorem QuadraticTradingSpace.prediction_objective_eq (S : QuadraticTradingSpace H) (α : H)
    (x : S.domain) :
    S.objective α x =
      S.anticipativeValue α - (1 / 2 : ℝ) * ‖(S.FPlus x : H) - S.FMinusInv α‖ ^ 2 := by
  set y : S.adapted := S.FPlus x
  set ξ : H := S.FMinusInv α
  have hx_eq : (x : H) = S.FPlusInv (y : H) := by
    rw [S.FPlusInv_adapted y, S.FPlus.symm_apply_apply]
  have hinner_α : ⟪α, (x : H)⟫_ℝ = ⟪ξ, (y : H)⟫_ℝ := by
    rw [hx_eq]
    exact (ContinuousLinearMap.adjoint_inner_left S.FPlusInv (y : H) α).symm
  have hnorm_sub : ‖(y : H) - ξ‖ ^ 2 = ‖(y : H)‖ ^ 2 - 2 * ⟪ξ, (y : H)⟫_ℝ + ‖ξ‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (y : H) ξ]
  unfold QuadraticTradingSpace.objective QuadraticTradingSpace.frictionNormSq
    QuadraticTradingSpace.anticipativeValue
  change ⟪α, (x : H)⟫_ℝ - (1 / 2 : ℝ) * ‖(y : H)‖ ^ 2 =
    (1 / 2 : ℝ) * ‖ξ‖ ^ 2 - (1 / 2 : ℝ) * ‖(y : H) - ξ‖ ^ 2
  rw [hinner_α, hnorm_sub]
  ring

/-- Exact completion of squares for the adapted quadratic trading objective:
`J(\pi; \alpha) =
  v^\star(\alpha) - \frac{1}{2}\|\mathsf{F}_+\pi - \mathsf{P}\mathsf{F}_-^{-1}\alpha\|_2^2`. -/
theorem QuadraticTradingSpace.completion_of_squares (S : QuadraticTradingSpace H) (α : H)
    (x : S.domain) :
    S.objective α x =
      S.optimalValue α -
        (1 / 2 : ℝ) *
          ‖(S.FPlus x : H) - (S.adapted.orthogonalProjectionOnto (S.FMinusInv α) : H)‖ ^ 2 := by
  set y : S.adapted := S.FPlus x
  set ξ : H := S.FMinusInv α
  set p : S.adapted := S.adapted.orthogonalProjectionOnto ξ
  have hx_eq : (x : H) = S.FPlusInv (y : H) := by
    rw [S.FPlusInv_adapted y, S.FPlus.symm_apply_apply]
  have hinner_α : ⟪α, (x : H)⟫_ℝ = ⟪ξ, (y : H)⟫_ℝ := by
    rw [hx_eq]
    exact (ContinuousLinearMap.adjoint_inner_left S.FPlusInv (y : H) α).symm
  have hortho : ξ - (p : H) ∈ S.adaptedᗮ :=
    S.adapted.sub_starProjection_mem_orthogonal ξ
  have hxy_proj : ⟪ξ, (y : H)⟫_ℝ = ⟪(p : H), (y : H)⟫_ℝ := by
    have h0 : ⟪ξ - (p : H), (y : H)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal y.property hortho
    rw [inner_sub_left] at h0
    linarith
  have hsq : 2 * ⟪(p : H), (y : H)⟫_ℝ - ‖(y : H)‖ ^ 2 =
      ‖(p : H)‖ ^ 2 - ‖(y : H) - (p : H)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (y : H) (p : H)]
    ring
  unfold QuadraticTradingSpace.objective QuadraticTradingSpace.frictionNormSq
    QuadraticTradingSpace.optimalValue
  change ⟪α, (x : H)⟫_ℝ - (1 / 2 : ℝ) * ‖(y : H)‖ ^ 2 =
    (1 / 2 : ℝ) * ‖(p : H)‖ ^ 2 - (1 / 2 : ℝ) * ‖(y : H) - (p : H)‖ ^ 2
  rw [hinner_α, hxy_proj]
  linarith

/-- Upper bound `J(\pi; \alpha) \le v^\star(\alpha)` for every admissible strategy
`\pi \in \mathcal{A}`. -/
theorem QuadraticTradingSpace.objective_le_optimalValue (S : QuadraticTradingSpace H) (α : H)
    (x : S.domain) :
    S.objective α x ≤ S.optimalValue α := by
  rw [S.completion_of_squares]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) *
      ‖(S.FPlus x : H) - (S.adapted.orthogonalProjectionOnto (S.FMinusInv α) : H)‖ ^ 2 := by
    positivity
  linarith

/-- Uniqueness of the Wiener-Hopf optimizer: `J(\pi; \alpha) = v^\star(\alpha)` if and only if
`\pi = \mathsf{F}_+^{-1}\mathsf{P}\mathsf{F}_-^{-1}\alpha`. -/
theorem QuadraticTradingSpace.objective_eq_optimalValue_iff (S : QuadraticTradingSpace H) (α : H)
    (x : S.domain) :
    S.objective α x = S.optimalValue α ↔ x = S.optimalResponse α := by
  rw [S.completion_of_squares]
  constructor
  · intro h
    have hnorm0 :
        ‖(S.FPlus x : H) - (S.adapted.orthogonalProjectionOnto (S.FMinusInv α) : H)‖ = 0 := by
      have hsq0 :
          ‖(S.FPlus x : H) - (S.adapted.orthogonalProjectionOnto (S.FMinusInv α) : H)‖ ^ 2 = 0 := by
        linarith
      exact sq_eq_zero_iff.mp hsq0
    have hsub0 :
        (S.FPlus x : H) - (S.adapted.orthogonalProjectionOnto (S.FMinusInv α) : H) = 0 :=
      norm_eq_zero.mp hnorm0
    have heq_sub : S.FPlus x = S.adapted.orthogonalProjectionOnto (S.FMinusInv α) :=
      Subtype.ext (sub_eq_zero.mp hsub0)
    unfold QuadraticTradingSpace.optimalResponse
    rw [← heq_sub, S.FPlus.symm_apply_apply]
  · rintro rfl
    simp

/-- Supremum characterization `\sup_{\pi \in \mathcal{A}} J(\pi; \alpha) = v^\star(\alpha)`. -/
theorem QuadraticTradingSpace.sSup_objective_eq (S : QuadraticTradingSpace H) (α : H) :
    sSup (Set.range (S.objective α)) = S.optimalValue α := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact S.objective_le_optimalValue α x
  · rw [← (S.objective_eq_optimalValue_iff α (S.optimalResponse α)).mpr rfl]
    refine le_csSup ⟨S.optimalValue α, ?_⟩ ⟨S.optimalResponse α, rfl⟩
    rintro _ ⟨x, rfl⟩
    exact S.objective_le_optimalValue α x

/-- The optimal adapted value equals the squared friction norm `\|\pi^\star\|_F^2`. -/
theorem QuadraticTradingSpace.optimalValue_eq_frictionNormSq (S : QuadraticTradingSpace H)
    (α : H) :
    S.optimalValue α = S.frictionNormSq (S.optimalResponse α) := by
  unfold QuadraticTradingSpace.optimalValue QuadraticTradingSpace.frictionNormSq
  simp

/-- Weak normal equation
`\langle \mathsf{F}_+\pi^\star, \mathsf{F}_+ h \rangle = \langle \alpha, h \rangle`
for all `h \in \mathcal{A}`. -/
theorem QuadraticTradingSpace.weak_normal_eq (S : QuadraticTradingSpace H) (α : H) (h : S.domain) :
    S.frictionInner (S.optimalResponse α) h = ⟪α, (h : H)⟫_ℝ := by
  set ξ : H := S.FMinusInv α
  set p : S.adapted := S.adapted.orthogonalProjectionOnto ξ
  set y : S.adapted := S.FPlus h
  have hh_eq : (h : H) = S.FPlusInv (y : H) := by
    rw [S.FPlusInv_adapted y, S.FPlus.symm_apply_apply]
  have hinner_α : ⟪α, (h : H)⟫_ℝ = ⟪ξ, (y : H)⟫_ℝ := by
    rw [hh_eq]
    exact (ContinuousLinearMap.adjoint_inner_left S.FPlusInv (y : H) α).symm
  have hortho : ξ - (p : H) ∈ S.adaptedᗮ :=
    S.adapted.sub_starProjection_mem_orthogonal ξ
  have hp_y : ⟪(p : H), (y : H)⟫_ℝ = ⟪ξ, (y : H)⟫_ℝ := by
    have h0 : ⟪ξ - (p : H), (y : H)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal y.property hortho
    rw [inner_sub_left] at h0
    linarith
  unfold QuadraticTradingSpace.frictionInner
  simp only [QuadraticTradingSpace.FPlus_optimalResponse]
  exact hp_y.trans hinner_α.symm

/-- Gross signal gain equals twice the optimal net value:
`\langle \alpha, \pi^\star \rangle = 2 v^\star(\alpha)`. -/
theorem QuadraticTradingSpace.gross_gain_eq_twice_optimalValue (S : QuadraticTradingSpace H)
    (α : H) :
    ⟪α, (S.optimalResponse α : H)⟫_ℝ = 2 * S.optimalValue α := by
  have hnorm := S.weak_normal_eq α (S.optimalResponse α)
  unfold QuadraticTradingSpace.frictionInner at hnorm
  rw [real_inner_self_eq_norm_sq] at hnorm
  rw [S.optimalValue_eq_frictionNormSq]
  unfold QuadraticTradingSpace.frictionNormSq
  linarith

/-- Causality gap between the anticipative benchmark and the optimal adapted policy:
`v_{\mathrm{ant}}(\alpha) - v^\star(\alpha) =
  \frac{1}{2}\|(I - \mathsf{P})\mathsf{F}_-^{-1}\alpha\|_2^2`. -/
theorem QuadraticTradingSpace.anticipative_gap_eq (S : QuadraticTradingSpace H) (α : H) :
    S.anticipativeValue α - S.optimalValue α =
      (1 / 2 : ℝ) * ‖S.FMinusInv α - S.proj (S.FMinusInv α)‖ ^ 2 := by
  set ξ : H := S.FMinusInv α
  set p : S.adapted := S.adapted.orthogonalProjectionOnto ξ
  have hortho : ξ - (p : H) ∈ S.adaptedᗮ :=
    S.adapted.sub_starProjection_mem_orthogonal ξ
  have hpyth : ‖ξ‖ ^ 2 = ‖(p : H)‖ ^ 2 + ‖ξ - (p : H)‖ ^ 2 := by
    have hinner0 : ⟪(p : H), ξ - (p : H)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal p.property hortho
    have hsum : (p : H) + (ξ - (p : H)) = ξ := add_sub_cancel _ _
    have hnorm := norm_add_sq_real (p : H) (ξ - (p : H))
    rw [hsum, hinner0] at hnorm
    linarith
  have hproj : S.proj ξ = (p : H) := rfl
  unfold QuadraticTradingSpace.anticipativeValue QuadraticTradingSpace.optimalValue
  change (1 / 2 : ℝ) * ‖ξ‖ ^ 2 - (1 / 2 : ℝ) * ‖(p : H)‖ ^ 2 =
    (1 / 2 : ℝ) * ‖ξ - S.proj ξ‖ ^ 2
  rw [hproj]
  linarith

end TradingSpace

/-! ### 3. Non-Degenerate Two-Dimensional Causal Instantiation -/

section NonVacuity

/-- Two-dimensional Euclidean Hilbert space `\mathbb{R}^2` used to instantiate
`QuadraticTradingSpace` with a non-trivial future-innovations complement. -/
abbrev H2 := EuclideanSpace ℝ (Fin 2)

/-- First standard basis vector `e_0 \in \mathbb{R}^2` spanning the adapted subspace. -/
noncomputable def e0 : H2 := EuclideanSpace.single 0 1

/-- Second standard basis vector `e_1 \in \mathbb{R}^2` spanning the future-innovations
complement. -/
noncomputable def e1 : H2 := EuclideanSpace.single 1 1

/-- One-dimensional adapted subspace `\mathcal{M} = \mathbb{R} e_0 \subset \mathbb{R}^2`. -/
noncomputable def adaptedSubspace2 : Submodule ℝ H2 :=
  Submodule.span ℝ ({e0} : Set H2)

private noncomputable def causalFactor2 : adaptedSubspace2 ≃ₗ[ℝ] adaptedSubspace2 where
  toFun x := (1 / 2 : ℝ) • x
  map_add' x y := smul_add _ x y
  map_smul' c x := (smul_comm c (1 / 2 : ℝ) x).symm
  invFun y := (2 : ℝ) • y
  left_inv x := by
    ext i
    simp [smul_smul]
  right_inv y := by
    ext i
    simp [smul_smul]

private noncomputable def causalInvLin2 : H2 →ₗ[ℝ] H2 where
  toFun x :=
    (2 * x.ofLp 0 + x.ofLp 1) • e0 + (3 * x.ofLp 1) • e1
  map_add' x y := by
    ext i
    fin_cases i <;> simp [e0, e1] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [e0, e1] <;> ring

private noncomputable def causalInv2 : H2 →L[ℝ] H2 :=
  causalInvLin2.toContinuousLinearMap

private lemma causalInv2_apply_e0 : causalInv2 e0 = (2 : ℝ) • e0 := by
  ext i
  fin_cases i <;> simp [causalInv2, causalInvLin2, e0, e1]

/-- Explicit two-dimensional Hilbert-space instantiation of `QuadraticTradingSpace` with a 1D
adapted subspace `\mathbb{R} e_0`, a 1D future-innovations subspace `\mathbb{R} e_1`, and a
non-diagonal upper-triangular causal operator `\mathsf{F}_+^{-1}` yielding a strictly positive
causality gap `v_{\mathrm{ant}}(e_0) - v^\star(e_0) = 1/2`. -/
noncomputable def twoDimCausalTradingSpace : QuadraticTradingSpace H2 where
  adapted := adaptedSubspace2
  hasProj := inferInstance
  domain := adaptedSubspace2
  domain_le_adapted := le_rfl
  dense_domain := (adaptedSubspace2.isClosed_of_finiteDimensional).submodule_topologicalClosure_eq
  FPlus := causalFactor2
  FPlusInv := causalInv2
  FPlusInv_adapted y := by
    rcases Submodule.mem_span_singleton.mp y.property with ⟨c, hc⟩
    have hy : y = c • ⟨e0, Submodule.subset_span (Set.mem_singleton e0)⟩ := by
      ext i
      simpa using congr_fun (congr_arg WithLp.ofLp hc.symm) i
    rw [hy]
    change causalInv2 (c • e0) = (2 : ℝ) • (c • e0)
    rw [map_smul, causalInv2_apply_e0, smul_comm]

/-- On `twoDimCausalTradingSpace` with signal `\alpha = e_0`, the anticausal inverse
`\mathsf{F}_-^{-1} e_0 = 2 e_0 + e_1` carries a nonzero future component. -/
theorem twoDimCausalTradingSpace_FMinusInv_e0 :
    twoDimCausalTradingSpace.FMinusInv e0 = (2 : ℝ) • e0 + e1 := by
  apply ext_inner_right ℝ
  intro v
  have hadj : ⟪twoDimCausalTradingSpace.FMinusInv e0, v⟫_ℝ = ⟪e0, causalInv2 v⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left causalInv2 v e0
  rw [hadj]
  change ⟪e0, (2 * v.ofLp 0 + v.ofLp 1) • e0 + (3 * v.ofLp 1) • e1⟫_ℝ = ⟪(2 : ℝ) • e0 + e1, v⟫_ℝ
  simp [e0, e1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]

/-- Exact optimal adapted value `v^\star(e_0) = 2`, anticipative value
`v_{\mathrm{ant}}(e_0) = 5/2`, and strict causality gap
`v_{\mathrm{ant}}(e_0) - v^\star(e_0) = 1/2` on `twoDimCausalTradingSpace`. -/
theorem twoDimCausalTradingSpace_values_e0 :
    twoDimCausalTradingSpace.optimalValue e0 = 2 ∧
      twoDimCausalTradingSpace.anticipativeValue e0 = 5 / 2 ∧
      twoDimCausalTradingSpace.anticipativeValue e0 -
        twoDimCausalTradingSpace.optimalValue e0 = 1 / 2 := by
  have he0_mem : e0 ∈ adaptedSubspace2 := Submodule.subset_span (Set.mem_singleton e0)
  have he1_ortho : e1 ∈ adaptedSubspace2ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    simp [e0, e1, inner_smul_left, EuclideanSpace.inner_single_left]
  have hortho_diff : ((2 : ℝ) • e0 + e1) - (2 : ℝ) • e0 ∈ adaptedSubspace2ᗮ := by
    simpa using he1_ortho
  have hproj :
      (adaptedSubspace2.orthogonalProjectionOnto (twoDimCausalTradingSpace.FMinusInv e0) : H2) =
        (2 : ℝ) • e0 := by
    rw [twoDimCausalTradingSpace_FMinusInv_e0]
    exact adaptedSubspace2.eq_starProjection_of_mem_orthogonal
      (adaptedSubspace2.smul_mem 2 he0_mem) hortho_diff
  have hnorm_e0 : ‖e0‖ = 1 := by simp [e0]
  have hnorm_e1 : ‖e1‖ = 1 := by simp [e1]
  have hnorm_2e0 : ‖(2 : ℝ) • e0‖ ^ 2 = 4 := by
    rw [norm_smul, Real.norm_ofNat, hnorm_e0]
    norm_num
  have hnorm_2e0_e1 : ‖(2 : ℝ) • e0 + e1‖ ^ 2 = 5 := by
    have hinner01 : ⟪(2 : ℝ) • e0, e1⟫_ℝ = 0 := by
      simp [e0, e1, inner_smul_left, EuclideanSpace.inner_single_left]
    rw [norm_add_sq_real, hnorm_2e0, hnorm_e1, hinner01]
    norm_num
  have hv_opt : twoDimCausalTradingSpace.optimalValue e0 = 2 := by
    unfold QuadraticTradingSpace.optimalValue
    change (1 / 2 : ℝ) *
      ‖(adaptedSubspace2.orthogonalProjectionOnto
        (twoDimCausalTradingSpace.FMinusInv e0) : H2)‖ ^ 2 = 2
    rw [hproj, hnorm_2e0]
    norm_num
  have hv_ant : twoDimCausalTradingSpace.anticipativeValue e0 = 5 / 2 := by
    unfold QuadraticTradingSpace.anticipativeValue
    rw [twoDimCausalTradingSpace_FMinusInv_e0, hnorm_2e0_e1]
    norm_num
  exact ⟨hv_opt, hv_ant, by linarith⟩

end NonVacuity

/-! ### 4. Kernel Forecast Reflection and Causal Regularizers -/

/-- Past-to-future kernel change of variables:
`\int_{-\infty}^0 h_+(-r)\,\mathbb{E}[\alpha_{t-r}\mid\mathcal{F}_t]\,dr =
  \int_0^\infty h_+(s)\,\mathbb{E}[\alpha_{t+s}\mid\mathcal{F}_t]\,ds`. -/
theorem kernel_forecast_reflection (hPlus condAlpha : ℝ → ℝ) (t : ℝ) :
    (∫ r in Set.Iic (0 : ℝ), hPlus (-r) * condAlpha (t - r)) =
      ∫ s in Set.Ici (0 : ℝ), hPlus s * condAlpha (t + s) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have h := integral_comp_neg_Iic (0 : ℝ) (fun s : ℝ ↦ hPlus s * condAlpha (t + s))
  simpa [neg_zero, sub_eq_add_neg] using h

/-- Causal rational regularizer `\hat{R}_\varepsilon(\omega) = (1 - i\varepsilon\omega)^{-1}`
from Appendix A.1. -/
noncomputable def causalRegularizerR (ε ω : ℝ) : ℂ :=
  (1 - (ε : ℂ) * (ω : ℂ) * Complex.I)⁻¹

/-- Modulus bound `\|\hat{R}_\varepsilon(\omega)\| \le 1` for all
`\varepsilon, \omega \in \mathbb{R}`. -/
theorem norm_causalRegularizerR_le_one (ε ω : ℝ) :
    ‖causalRegularizerR ε ω‖ ≤ 1 := by
  unfold causalRegularizerR
  rw [norm_inv]
  have hsq : 1 ≤ ‖(1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith [sq_nonneg (ε * ω)]
  have h1 : 1 ≤ ‖(1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I‖ := by
    nlinarith [norm_nonneg ((1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I)]
  exact inv_le_one_of_one_le₀ h1

/-- Pointwise convergence `\hat{R}_\varepsilon(\omega) \to 1` as `\varepsilon \to 0`. -/
theorem tendsto_causalRegularizerR (ω : ℝ) :
    Tendsto (fun ε : ℝ ↦ causalRegularizerR ε ω) (𝓝 0) (𝓝 1) := by
  unfold causalRegularizerR
  have hcont : Continuous (fun ε : ℝ ↦ (1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I) := by
    fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦ (1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I) (𝓝 0) (𝓝 1) := by
    simpa using hcont.tendsto 0
  simpa using hlim.inv₀ one_ne_zero

/-- Zero-frequency-annihilating causal regularizer
`\hat{Q}_\varepsilon(\omega) = \frac{-i\omega}{(\varepsilon - i\omega)(1 - i\varepsilon\omega)}`
used in Appendix A.1 when `\hat{f}(0) = \infty`. -/
noncomputable def causalRegularizerQ (ε ω : ℝ) : ℂ :=
  (-(ω : ℂ) * Complex.I) /
    (((ε : ℂ) - (ω : ℂ) * Complex.I) * (1 - (ε : ℂ) * (ω : ℂ) * Complex.I))

@[simp]
theorem causalRegularizerQ_zero (ε : ℝ) : causalRegularizerQ ε 0 = 0 := by
  simp [causalRegularizerQ]

/-- Modulus bound `\|\hat{Q}_\varepsilon(\omega)\| \le 1` for all
`\varepsilon, \omega \in \mathbb{R}`. -/
theorem norm_causalRegularizerQ_le_one (ε ω : ℝ) :
    ‖causalRegularizerQ ε ω‖ ≤ 1 := by
  unfold causalRegularizerQ
  rw [norm_div]
  have hnum : ‖-(ω : ℂ) * Complex.I‖ = |ω| := by
    simp
  have hden1_sq : |ω| ^ 2 ≤ ‖(ε : ℂ) - (ω : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, sq_abs]
    nlinarith [sq_nonneg ε]
  have hden1 : |ω| ≤ ‖(ε : ℂ) - (ω : ℂ) * Complex.I‖ := by
    nlinarith [abs_nonneg ω, norm_nonneg ((ε : ℂ) - (ω : ℂ) * Complex.I)]
  have hden2 : 1 ≤ ‖(1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I‖ := by
    have hR := norm_causalRegularizerR_le_one ε ω
    unfold causalRegularizerR at hR
    rw [norm_inv] at hR
    have hpos : 0 < ‖(1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I‖ := by
      rw [norm_pos_iff]
      intro h0
      have hre := congr_arg Complex.re h0
      simp at hre
    exact (inv_le_one_iff₀.mp hR).resolve_left (not_le.mpr hpos)
  rw [hnum, norm_mul]
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc |ω| = |ω| * 1 := (mul_one _).symm
    _ ≤ ‖(ε : ℂ) - (ω : ℂ) * Complex.I‖ * ‖(1 : ℂ) - (ε : ℂ) * (ω : ℂ) * Complex.I‖ :=
      mul_le_mul hden1 hden2 zero_le_one (norm_nonneg _)

/-- Pointwise convergence `\hat{Q}_\varepsilon(\omega) \to 1` as `\varepsilon \to 0` for
`\omega \ne 0`. -/
theorem tendsto_causalRegularizerQ {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun ε : ℝ ↦ causalRegularizerQ ε ω) (𝓝 0) (𝓝 1) := by
  unfold causalRegularizerQ
  have hden_cont : Continuous (fun ε : ℝ ↦
      ((ε : ℂ) - (ω : ℂ) * Complex.I) * (1 - (ε : ℂ) * (ω : ℂ) * Complex.I)) := by
    fun_prop
  have hden_lim : Tendsto (fun ε : ℝ ↦
      ((ε : ℂ) - (ω : ℂ) * Complex.I) * (1 - (ε : ℂ) * (ω : ℂ) * Complex.I))
      (𝓝 0) (𝓝 (-(ω : ℂ) * Complex.I)) := by
    simpa using hden_cont.tendsto 0
  have hne : -(ω : ℂ) * Complex.I ≠ 0 := by
    simp [hω, Complex.I_ne_zero]
  have h1 : Tendsto (fun ε : ℝ ↦ (-(ω : ℂ) * Complex.I) /
      (((ε : ℂ) - (ω : ℂ) * Complex.I) * (1 - (ε : ℂ) * (ω : ℂ) * Complex.I)))
      (𝓝 0) (𝓝 ((-(ω : ℂ) * Complex.I) / (-(ω : ℂ) * Complex.I))) :=
    tendsto_const_nhds.div hden_lim hne
  rwa [div_self hne] at h1

end Papers.arxiv_2610_24558

end
