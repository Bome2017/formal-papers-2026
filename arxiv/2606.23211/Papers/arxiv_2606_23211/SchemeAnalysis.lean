module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SplittingSchemes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2606_23211.JuryAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Jury Polynomials, Exponential Reductions, and `IE-S` Instability Coefficients

Unified compact Jury forms `\eqref{eq:J12compact}`, rational quadratic numerators `P_{σ_i}^S(μ)`
for `IE-S`, generalized exponential polynomials `F_i^S(x)` (`\eqref{eq:exponential}`) for `EX-S`,
convex-quadratic positive-mode instability criteria, and explicit `(B_{σ_i}^S, C_{σ_i}^S,
Δ_{σ_i}^S)` formulas for all five reaction classes (`arXiv:2606.23211`, Sections
`\ref{sec:jury_families}` and `\ref{subsec:IE_S_instability}`).

## Main declarations

* `jurySign`, `jurySign_def`, `juryCompact`, `juryCompact_def`,
  `juryCompact_eq_juryOne_of_neg_one`, `juryCompact_eq_juryTwo_of_pos_one`,
  `juryCompact_jurySign_one`, `juryCompact_jurySign_two`.
* `iePolyA`, `iePolyB`, `iePolyC`, `ieJuryPoly`, `iePolyDelta` (with `_def` lemmas),
  `iePolyC_neg_one_eq_juryOne`, `iePolyC_pos_one_eq_juryTwo`,
  `prop_negative_jury_some_mu_IE_compact`, `juryOne_ie_eq_ieJuryPoly_div`,
  `juryTwo_ie_eq_ieJuryPoly_div`.
* `exGenPoly`, `exGenPoly_def`, `prop_negative_jury_some_mu_EX_exp`,
  `prop_negative_jury_some_mu_EX_genPoly`, `exp_mode_mem_Ioo_iff`, `exp_mode_surjOn_Ioo`,
  `exGenPoly_nat_eq_poly`.
* `exists_pos_quad_lt_zero_iff`, `quad_lt_zero_Ioo_roots`,
  `exists_pos_jury_lt_zero_ie_iff`, `exists_pos_jury_lt_zero_ie_of_stable_iff`,
  `hasDiscreteTuringInstability_ie_iff`.
* `iePolyB_ee_neg`, `iePolyC_ee_neg`, `iePolyDelta_ee_neg`, `iePolyB_ee_pos`, `iePolyC_ee_pos`,
  `iePolyDelta_ee_pos`, and corresponding closed forms for `ase`/`ape`, `se`/`pe`, `evse`/`evpe`,
  and `evase`/`evape`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{sec:jury_families}` (`\label{prop:negative_jury_some_mu}`, `\eqref{eq:J12compact}`,
  `\eqref{eq:exponential}`) and `\label{subsec:IE_S_instability}`.

## Formalization Notes

None (under the standard nondegeneracy assumptions `1 - h_t g_v ≠ 0` for `ASE/APE` and
`1 - h_t f_u ≠ 0` for `SE/PE`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix

/-! ### 1. Unified Compact Jury Form (`\eqref{eq:J12compact}`) -/

/-- Index sign `σᵢ = 2i - 3` mapping `1 ↦ -1` and `2 ↦ +1`. -/
def jurySign (i : ℕ) : ℝ := 2 * (i : ℝ) - 3

/-- Definitional unfolding of `jurySign`. -/
theorem jurySign_def (i : ℕ) : jurySign i = 2 * (i : ℝ) - 3 := rfl

@[simp, grind =] theorem jurySign_one : jurySign 1 = -1 := by rw [jurySign_def]; norm_num
@[simp, grind =] theorem jurySign_two : jurySign 2 = 1 := by rw [jurySign_def]; norm_num

/-- Unified compact form `\eqref{eq:J12compact}` of the first two Jury quantities `J_i^{D-S}(μ)`. -/
def juryCompact (d : DiffusionScheme) (s : ReactionScheme)
    (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : ℝ :=
  let bᵤ := diffFactor d h_t Dᵤ μ
  let bᵥ := diffFactor d h_t Dᵥ μ
  let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  (1 + σ * bᵤ * A 0 0) * (1 + σ * bᵥ * A 1 1) - bᵤ * bᵥ * A 0 1 * A 1 0

/-- Definitional unfolding of `juryCompact`. -/
theorem juryCompact_def (d : DiffusionScheme) (s : ReactionScheme)
    (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact d s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      (1 + σ * diffFactor d h_t Dᵤ μ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 0) *
        (1 + σ * diffFactor d h_t Dᵥ μ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 1) -
        diffFactor d h_t Dᵤ μ * diffFactor d h_t Dᵥ μ *
          reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 1 * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 0 := rfl

private lemma juryCompact_eq_formula (d : DiffusionScheme) (s : ReactionScheme)
    {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact d s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      1 + σ * (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).trace +
        (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ).det := by
  rw [juryCompact_def, Matrix.trace_fin_two, Matrix.det_fin_two, modalAmpMatrix_apply,
    modalAmpMatrix_apply, modalAmpMatrix_apply, modalAmpMatrix_apply]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rcases hσ with rfl | rfl <;> ring

/-- At `σ = -1`, `juryCompact` equals `juryOne (modalAmpMatrix ...)`. -/
@[simp, grind =] theorem juryCompact_eq_juryOne_of_neg_one (d : DiffusionScheme)
    (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact d s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      juryOne (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  rw [juryCompact_eq_formula d s (Or.inl rfl), juryOne_def]; ring

/-- At `σ = 1`, `juryCompact` equals `juryTwo (modalAmpMatrix ...)`. -/
@[simp, grind =] theorem juryCompact_eq_juryTwo_of_pos_one (d : DiffusionScheme)
    (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact d s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      juryTwo (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  rw [juryCompact_eq_formula d s (Or.inr rfl), juryTwo_def]; ring

/-- With `i = 1` (`σ₁ = -1`), `juryCompact` equals `juryOne`. -/
theorem juryCompact_jurySign_one (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact d s (jurySign 1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      juryOne (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  rw [jurySign_one, juryCompact_eq_juryOne_of_neg_one]

/-- With `i = 2` (`σ₂ = +1`), `juryCompact` equals `juryTwo`. -/
theorem juryCompact_jurySign_two (d : DiffusionScheme) (s : ReactionScheme)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact d s (jurySign 2) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      juryTwo (modalAmpMatrix d s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) := by
  rw [jurySign_two, juryCompact_eq_juryTwo_of_pos_one]

/-! ### 2. Quadratic Numerator Polynomials for `IE-S` (`prop:negative_jury_some_mu`) -/

/-- Leading quadratic coefficient `A = (h_t Dᵤ)(h_t Dᵥ) = h_t^2 Dᵤ Dᵥ` of `P_σ^S`. -/
def iePolyA (h_t Dᵤ Dᵥ : ℝ) : ℝ := h_t ^ 2 * Dᵤ * Dᵥ

/-- Definitional unfolding of `iePolyA`. -/
theorem iePolyA_def (h_t Dᵤ Dᵥ : ℝ) : iePolyA h_t Dᵤ Dᵥ = h_t ^ 2 * Dᵤ * Dᵥ := rfl

/-- Linear coefficient `B_σ^S = (h_t Dᵥ)(1 + σ a₁₁^S) + (h_t Dᵤ)(1 + σ a₂₂^S)` of `P_σ^S`. -/
def iePolyB (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  (h_t * Dᵥ) * (1 + σ * A 0 0) + (h_t * Dᵤ) * (1 + σ * A 1 1)

/-- Definitional unfolding of `iePolyB`. -/
theorem iePolyB_def (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t * Dᵥ * (1 + σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 0) +
        h_t * Dᵤ * (1 + σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 1) := rfl

/-- Constant coefficient `C_σ^S = (1 + σ a₁₁^S)(1 + σ a₂₂^S) - a₁₂^S a₂₁^S` of `P_σ^S`. -/
def iePolyC (s : ReactionScheme) (σ h_t fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  (1 + σ * A 0 0) * (1 + σ * A 1 1) - A 0 1 * A 1 0

/-- Definitional unfolding of `iePolyC`. -/
theorem iePolyC_def (s : ReactionScheme) (σ h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ =
      (1 + σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 0) *
        (1 + σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 1) -
        reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 1 * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 0 := rfl

/-- Quadratic polynomial `P_σ^S(μ) = A μ^2 + B_σ^S μ + C_σ^S` governing `J^{IE-S}`. -/
def ieJuryPoly (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) : ℝ :=
  iePolyA h_t Dᵤ Dᵥ * μ ^ 2 + iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ * μ +
    iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ

/-- Definitional unfolding of `ieJuryPoly`. -/
theorem ieJuryPoly_def (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    ieJuryPoly s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      iePolyA h_t Dᵤ Dᵥ * μ ^ 2 + iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ * μ +
        iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ := rfl

/-- Discriminant `Δ_σ^S = (B_σ^S)^2 - 4 A C_σ^S` of `P_σ^S`. -/
def iePolyDelta (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ^ 2 - 4 * iePolyA h_t Dᵤ Dᵥ * iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ

/-- Definitional unfolding of `iePolyDelta`. -/
theorem iePolyDelta_def (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyDelta s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ ^ 2 -
        4 * iePolyA h_t Dᵤ Dᵥ * iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ := rfl

@[simp, grind =] theorem ieJuryPoly_zero (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    ieJuryPoly s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ 0 = iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ := by
  rw [ieJuryPoly_def]; ring

/-- At `σ = -1`, `C_{-1}^S` equals the homogeneous first Jury quantity `J₁(A^S)`. -/
@[simp, grind =] theorem iePolyC_neg_one_eq_juryOne (s : ReactionScheme) (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ = juryOne (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) := by
  rw [iePolyC_def, juryOne_def, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

/-- At `σ = +1`, `C_{+1}^S` equals the homogeneous second Jury quantity `J₂(A^S)`. -/
@[simp, grind =] theorem iePolyC_pos_one_eq_juryTwo (s : ReactionScheme) (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ = juryTwo (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) := by
  rw [iePolyC_def, juryTwo_def, Matrix.trace_fin_two, Matrix.det_fin_two]; ring

/-- For `IE-S`, `juryCompact .ie s σ ... μ = P_σ^S(μ) / ((1 + h_t Dᵤ μ)(1 + h_t Dᵥ μ))`
away from the denominator zeros. -/
theorem prop_negative_jury_some_mu_IE_compact (s : ReactionScheme) (σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ)
    (hu : 1 + h_t * Dᵤ * μ ≠ 0) (hv : 1 + h_t * Dᵥ * μ ≠ 0) :
    juryCompact .ie s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      ieJuryPoly s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ / ((1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ)) := by
  rw [juryCompact_def, ieJuryPoly_def, iePolyA_def, iePolyB_def, iePolyC_def,
    diffFactor_ie, diffFactor_ie, eq_div_iff (mul_ne_zero hu hv)]
  set u := 1 / (1 + h_t * Dᵤ * μ)
  set v := 1 / (1 + h_t * Dᵥ * μ)
  set A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  have hbu : u * (1 + h_t * Dᵤ * μ) = 1 := div_mul_cancel₀ 1 hu
  have hbv : v * (1 + h_t * Dᵥ * μ) = 1 := div_mul_cancel₀ 1 hv
  have hid : ((1 + σ * u * A 0 0) * (1 + σ * v * A 1 1) - u * v * A 0 1 * A 1 0) *
      ((1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ)) =
      ((1 + h_t * Dᵤ * μ) + σ * (u * (1 + h_t * Dᵤ * μ)) * A 0 0) *
        ((1 + h_t * Dᵥ * μ) + σ * (v * (1 + h_t * Dᵥ * μ)) * A 1 1) -
        (u * (1 + h_t * Dᵤ * μ)) * (v * (1 + h_t * Dᵥ * μ)) * A 0 1 * A 1 0 := by
    ring
  rw [hid, hbu, hbv]; ring

/-- Rational representation of `J₁(G_{h_t}^{IE-S}(μ))` (`prop:negative_jury_some_mu`). -/
theorem juryOne_ie_eq_ieJuryPoly_div (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ)
    (hu : 1 + h_t * Dᵤ * μ ≠ 0) (hv : 1 + h_t * Dᵥ * μ ≠ 0) :
    juryOne (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =
      ieJuryPoly s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ / ((1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ)) := by
  rw [← juryCompact_eq_juryOne_of_neg_one]
  exact prop_negative_jury_some_mu_IE_compact s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu hv

/-- Rational representation of `J₂(G_{h_t}^{IE-S}(μ))` (`prop:negative_jury_some_mu`). -/
theorem juryTwo_ie_eq_ieJuryPoly_div (s : ReactionScheme) (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ)
    (hu : 1 + h_t * Dᵤ * μ ≠ 0) (hv : 1 + h_t * Dᵥ * μ ≠ 0) :
    juryTwo (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =
      ieJuryPoly s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ / ((1 + h_t * Dᵤ * μ) * (1 + h_t * Dᵥ * μ)) := by
  rw [← juryCompact_eq_juryTwo_of_pos_one]
  exact prop_negative_jury_some_mu_IE_compact s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu hv

/-! ### 3. Exponential Generalized Polynomial Reduction for `EX-S` (`\eqref{eq:exponential}`) -/

/-- Generalized polynomial `F_i^S(x) = 1 + σ a₁₁^S x + σ a₂₂^S x^r + det(A^S) x^{1+r}`
for `EX-S` (`\eqref{eq:exponential}`). -/
def exGenPoly (s : ReactionScheme) (σ h_t fᵤ fᵥ gᵤ gᵥ r x : ℝ) : ℝ :=
  let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  1 + σ * A 0 0 * x + σ * A 1 1 * x ^ r + A.det * x ^ (1 + r)

/-- Definitional unfolding of `exGenPoly`. -/
theorem exGenPoly_def (s : ReactionScheme) (σ h_t fᵤ fᵥ gᵤ gᵥ r x : ℝ) :
    exGenPoly s σ h_t fᵤ fᵥ gᵤ gᵥ r x =
      1 + σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 0 * x +
        σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 1 * x ^ r +
        (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det * x ^ (1 + r) := rfl

@[simp, grind =] theorem exGenPoly_one (s : ReactionScheme) (σ h_t fᵤ fᵥ gᵤ gᵥ r : ℝ) :
    exGenPoly s σ h_t fᵤ fᵥ gᵤ gᵥ r 1 =
      1 + σ * (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).trace +
        (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det := by
  rw [exGenPoly_def, Matrix.trace_fin_two, Real.one_rpow, Real.one_rpow]; ring

/-- Exponential expansion of `juryCompact .ex` for `σ ∈ {-1, 1}` (`prop:negative_jury_some_mu`). -/
theorem prop_negative_jury_some_mu_EX_exp (s : ReactionScheme) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    let A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
    juryCompact .ex s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      1 + σ * A 0 0 * Real.exp (-h_t * Dᵤ * μ) + σ * A 1 1 * Real.exp (-h_t * Dᵥ * μ) +
        A.det * Real.exp (-h_t * (Dᵤ + Dᵥ) * μ) := by
  dsimp only
  rw [juryCompact_def, diffFactor_ex, diffFactor_ex, Matrix.det_fin_two]
  have hexp : Real.exp (-h_t * Dᵤ * μ) * Real.exp (-h_t * Dᵥ * μ) =
      Real.exp (-h_t * (Dᵤ + Dᵥ) * μ) := by
    rw [← Real.exp_add]; congr 1; ring
  set A := reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ
  calc (1 + σ * Real.exp (-h_t * Dᵤ * μ) * A 0 0) * (1 + σ * Real.exp (-h_t * Dᵥ * μ) * A 1 1) -
        Real.exp (-h_t * Dᵤ * μ) * Real.exp (-h_t * Dᵥ * μ) * A 0 1 * A 1 0
      = 1 + σ * A 0 0 * Real.exp (-h_t * Dᵤ * μ) + σ * A 1 1 * Real.exp (-h_t * Dᵥ * μ) +
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) *
            (Real.exp (-h_t * Dᵤ * μ) * Real.exp (-h_t * Dᵥ * μ)) := by
        rcases hσ with rfl | rfl <;> ring
    _ = 1 + σ * A 0 0 * Real.exp (-h_t * Dᵤ * μ) + σ * A 1 1 * Real.exp (-h_t * Dᵥ * μ) +
          (A 0 0 * A 1 1 - A 0 1 * A 1 0) * Real.exp (-h_t * (Dᵤ + Dᵥ) * μ) := by
        rw [hexp]

/-- Generalized-polynomial representation `J_i^{EX-S}(μ) = F_i^S(exp(-h_t Dᵤ μ))` with
`r = Dᵥ / Dᵤ` (`\eqref{eq:exponential}`). -/
theorem prop_negative_jury_some_mu_EX_genPoly (s : ReactionScheme) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {Dᵤ : ℝ} (hDu : Dᵤ ≠ 0) (h_t Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryCompact .ex s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ =
      exGenPoly s σ h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ)) := by
  rw [prop_negative_jury_some_mu_EX_exp s hσ, exGenPoly_def]
  have hxpos : 0 < Real.exp (-h_t * Dᵤ * μ) := Real.exp_pos _
  have hr : (Real.exp (-h_t * Dᵤ * μ)) ^ (Dᵥ / Dᵤ) = Real.exp (-h_t * Dᵥ * μ) := by
    rw [Real.rpow_def_of_pos hxpos, Real.log_exp]
    congr 1; field_simp [hDu]
  have h1r : (Real.exp (-h_t * Dᵤ * μ)) ^ (1 + Dᵥ / Dᵤ) =
      Real.exp (-h_t * (Dᵤ + Dᵥ) * μ) := by
    rw [Real.rpow_def_of_pos hxpos, Real.log_exp]
    congr 1; field_simp [hDu]
  rw [hr, h1r]

/-- `J₁(G^{EX-S}(μ)) = F₁^S(exp(-h_t Dᵤ μ))` for `Dᵤ ≠ 0`. -/
theorem juryOne_ex_eq_exGenPoly (s : ReactionScheme) {Dᵤ : ℝ} (hDu : Dᵤ ≠ 0)
    (h_t Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryOne (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =
      exGenPoly s (-1) h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ)) := by
  rw [← juryCompact_eq_juryOne_of_neg_one]
  exact prop_negative_jury_some_mu_EX_genPoly s (Or.inl rfl) hDu h_t Dᵥ fᵤ fᵥ gᵤ gᵥ μ

/-- `J₂(G^{EX-S}(μ)) = F₂^S(exp(-h_t Dᵤ μ))` for `Dᵤ ≠ 0`. -/
theorem juryTwo_ex_eq_exGenPoly (s : ReactionScheme) {Dᵤ : ℝ} (hDu : Dᵤ ≠ 0)
    (h_t Dᵥ fᵤ fᵥ gᵤ gᵥ μ : ℝ) :
    juryTwo (modalAmpMatrix .ex s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ) =
      exGenPoly s 1 h_t fᵤ fᵥ gᵤ gᵥ (Dᵥ / Dᵤ) (Real.exp (-h_t * Dᵤ * μ)) := by
  rw [← juryCompact_eq_juryTwo_of_pos_one]
  exact prop_negative_jury_some_mu_EX_genPoly s (Or.inr rfl) hDu h_t Dᵥ fᵤ fᵥ gᵤ gᵥ μ

/-- For `h_t > 0` and `Dᵤ > 0`, `μ > 0` iff `x = exp(-h_t Dᵤ μ) ∈ (0, 1)`. -/
theorem exp_mode_mem_Ioo_iff {h_t Dᵤ μ : ℝ} (hh : 0 < h_t) (hDu : 0 < Dᵤ) :
    0 < μ ↔ Real.exp (-h_t * Dᵤ * μ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hprod : 0 < h_t * Dᵤ := mul_pos hh hDu
  refine ⟨fun hμ ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
  have hneg : -h_t * Dᵤ * μ < 0 := Real.exp_lt_one_iff.mp hlt
  have hmul : 0 < (h_t * Dᵤ) * μ := by linarith
  exact (mul_pos_iff_of_pos_left hprod).mp hmul

/-- Surjectivity of `μ ↦ exp(-h_t Dᵤ μ)` from `(0, ∞)` onto `(0, 1)`. -/
theorem exp_mode_surjOn_Ioo {h_t Dᵤ x : ℝ} (hh : 0 < h_t) (hDu : 0 < Dᵤ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ > 0, Real.exp (-h_t * Dᵤ * μ) = x := by
  have hprod : 0 < h_t * Dᵤ := mul_pos hh hDu
  refine ⟨-Real.log x / (h_t * Dᵤ), div_pos (neg_pos.mpr (Real.log_neg hx.1 hx.2)) hprod, ?_⟩
  have heq : -h_t * Dᵤ * (-Real.log x / (h_t * Dᵤ)) = Real.log x := by
    field_simp [hprod.ne']
  rw [heq, Real.exp_log hx.1]

/-- When the diffusion contrast `r = k` is a natural number, `exGenPoly` reduces to a standard
polynomial of degree at most `1 + k`. -/
theorem exGenPoly_nat_eq_poly (s : ReactionScheme) (σ h_t fᵤ fᵥ gᵤ gᵥ : ℝ) (k : ℕ) (x : ℝ) :
    exGenPoly s σ h_t fᵤ fᵥ gᵤ gᵥ (k : ℝ) x =
      1 + σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 0 0 * x +
        σ * reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ 1 1 * x ^ k +
        (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det * x ^ (1 + k) := by
  rw [exGenPoly_def, Real.rpow_natCast]
  have h1k : x ^ ((1 : ℝ) + (k : ℝ)) = x ^ (1 + k) := by
    rw [show (1 : ℝ) + (k : ℝ) = ((1 + k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [h1k]

/-! ### 4. Mode-Independent Quadratic Criterion for `IE-S` (`subsec:IE_S_instability`) -/

/-- A convex quadratic `A μ^2 + B μ + C` (`A > 0`) takes a strictly negative value at some `μ > 0`
iff `C < 0` or `(B < 0 ∧ B^2 - 4 A C > 0)`. -/
theorem exists_pos_quad_lt_zero_iff {A B C : ℝ} (hA : 0 < A) :
    (∃ μ > 0, A * μ ^ 2 + B * μ + C < 0) ↔ C < 0 ∨ (B < 0 ∧ 0 < B ^ 2 - 4 * A * C) := by
  constructor
  · rintro ⟨μ, hμ, hq⟩
    by_cases hC : C < 0
    · exact Or.inl hC
    · right
      have hC0 : 0 ≤ C := not_lt.mp hC
      have hB : B < 0 := by nlinarith [sq_pos_of_pos hμ]
      refine ⟨hB, ?_⟩
      have hdisc : (2 * A * μ + B) ^ 2 = 4 * A * (A * μ ^ 2 + B * μ + C) + (B ^ 2 - 4 * A * C) := by
        ring
      nlinarith [sq_nonneg (2 * A * μ + B), mul_neg_of_pos_of_neg (by positivity : 0 < 4 * A) hq]
  · rintro (hC | ⟨hB, hΔ⟩)
    · have hquad : Continuous (fun μ : ℝ ↦ A * μ ^ 2 + B * μ + C) := by fun_prop
      have hlim : Filter.Tendsto (fun μ : ℝ ↦ A * μ ^ 2 + B * μ + C) (nhds 0) (nhds C) := by
        simpa using hquad.tendsto 0
      obtain ⟨δ, hδpos, hδ⟩ :=
        Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlim (-C / 2) (by linarith))
      refine ⟨δ / 2, by linarith, ?_⟩
      have hdist : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
      have hbd := hδ hdist
      rw [Real.dist_eq] at hbd
      linarith [(abs_lt.mp hbd).2]
    · refine ⟨-B / (2 * A), div_pos (by linarith) (by positivity), ?_⟩
      have hid : A * (-B / (2 * A)) ^ 2 + B * (-B / (2 * A)) + C =
          -(B ^ 2 - 4 * A * C) / (4 * A) := by
        field_simp [hA.ne']; ring
      rw [hid]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Root-interval characterization when `C > 0`, `B < 0`, and `Δ = B^2 - 4 A C > 0`:
the positive region where `A μ^2 + B μ + C < 0` is `(μ₋, μ₊)`. -/
theorem quad_lt_zero_Ioo_roots {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (hB : B < 0)
    (hΔ : 0 < B ^ 2 - 4 * A * C) (μ : ℝ) :
    (0 < μ ∧ A * μ ^ 2 + B * μ + C < 0) ↔
      μ ∈ Set.Ioo ((-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A))
        ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) := by
  set S := Real.sqrt (B ^ 2 - 4 * A * C)
  have hSsq : S ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hΔ.le
  have hS_lt : S < -B := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ -B), neg_sq]
    exact Real.sqrt_lt_sqrt hΔ.le (by nlinarith)
  have hr1_pos : 0 < (-B - S) / (2 * A) := div_pos (by linarith) (by positivity)
  have hfac : 4 * A * (A * μ ^ 2 + B * μ + C) = (2 * A * μ + B + S) * (2 * A * μ + B - S) := by
    linear_combination hSsq
  have hmem : μ ∈ Set.Ioo ((-B - S) / (2 * A)) ((-B + S) / (2 * A)) ↔
      0 < 2 * A * μ + B + S ∧ 2 * A * μ + B - S < 0 := by
    rw [Set.mem_Ioo, div_lt_iff₀ (by positivity : 0 < 2 * A),
      lt_div_iff₀ (by positivity : 0 < 2 * A)]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hmem]
  constructor
  · rintro ⟨_, hq⟩
    have hmul : (2 * A * μ + B + S) * (2 * A * μ + B - S) < 0 := by
      have : 4 * A * (A * μ ^ 2 + B * μ + C) < 0 := mul_neg_of_pos_of_neg (by positivity) hq
      linarith
    have hneg_or := mul_neg_iff.mp hmul
    rcases hneg_or with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact ⟨hp, hn⟩
    · exfalso; linarith [Real.sqrt_nonneg (B ^ 2 - 4 * A * C)]
  · rintro ⟨hp, hn⟩
    refine ⟨hr1_pos.trans ((div_lt_iff₀ (by positivity : 0 < 2 * A)).mpr (by linarith)), ?_⟩
    have hmul : (2 * A * μ + B + S) * (2 * A * μ + B - S) < 0 := mul_neg_of_pos_of_neg hp hn
    nlinarith

/-- Positive-mode violation equivalence for `juryCompact .ie`. -/
theorem exists_pos_jury_lt_zero_ie_iff (s : ReactionScheme) {h_t Dᵤ Dᵥ : ℝ}
    (hh : 0 < h_t) (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (σ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    (∃ μ > 0, juryCompact .ie s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) ↔
      iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ < 0 ∨
        (iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧ 0 < iePolyDelta s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) := by
  have hiff : ∀ μ > 0, juryCompact .ie s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 ↔
      ieJuryPoly s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 := by
    intro μ hμ
    have hu : 0 < 1 + h_t * Dᵤ * μ := by positivity
    have hv : 0 < 1 + h_t * Dᵥ * μ := by positivity
    rw [prop_negative_jury_some_mu_IE_compact s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ hu.ne' hv.ne',
      div_neg_iff]
    constructor
    · rintro (⟨_, hn⟩ | ⟨hn, _⟩)
      · exfalso; nlinarith [mul_pos hu hv]
      · exact hn
    · intro hn
      exact Or.inr ⟨hn, mul_pos hu hv⟩
  have hex : (∃ μ > 0, juryCompact .ie s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) ↔
      ∃ μ > 0, ieJuryPoly s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0 :=
    exists_congr fun μ ↦ and_congr_right fun hμ ↦ hiff μ hμ
  rw [hex]
  simp only [ieJuryPoly_def]
  have hA : 0 < iePolyA h_t Dᵤ Dᵥ := by rw [iePolyA_def]; positivity
  rw [exists_pos_quad_lt_zero_iff hA, ← iePolyDelta_def]

/-- Under homogeneous stability (`C_σ^S > 0`), `J_i^{IE-S}` becomes negative for some `μ > 0`
iff `B_σ^S < 0` and `Δ_σ^S > 0`. -/
theorem exists_pos_jury_lt_zero_ie_of_stable_iff (s : ReactionScheme) {h_t Dᵤ Dᵥ : ℝ}
    (hh : 0 < h_t) (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (σ fᵤ fᵥ gᵤ gᵥ : ℝ)
    (hC : 0 < iePolyC s σ h_t fᵤ fᵥ gᵤ gᵥ) :
    (∃ μ > 0, juryCompact .ie s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ μ < 0) ↔
      iePolyB s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧ 0 < iePolyDelta s σ h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ := by
  rw [exists_pos_jury_lt_zero_ie_iff s hh hDu hDv]
  exact or_iff_right (not_lt.mpr hC.le)

/-- Mode-independent algebraic characterization `\eqref{eq:IE_alg_criterion_72}` of
`HasDiscreteTuringInstability` for any `IE-S` scheme. -/
theorem hasDiscreteTuringInstability_ie_iff (s : ReactionScheme) {h_t Dᵤ Dᵥ : ℝ}
    (hh : 0 < h_t) (hDu : 0 < Dᵤ) (hDv : 0 < Dᵥ) (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    HasDiscreteTuringInstability (modalAmpMatrix .ie s h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) ↔
      IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) ∧
        ((iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
            0 < iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ) ∨
          (iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ < 0 ∧
            0 < iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ)) := by
  rw [hasDiscreteTuringInstability_iff_jury, modalAmpMatrix_zero_eq_reactionJacobian,
    isStableOnMode_iff_jury]
  constructor
  · rintro ⟨h0, μ, hμ, hbad⟩
    refine ⟨h0, ?_⟩
    rcases hbad with hj1 | hj2 | hj3
    · left
      have hC1 : 0 < iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ := by
        rw [iePolyC_neg_one_eq_juryOne]; exact h0.1
      rw [← exists_pos_jury_lt_zero_ie_of_stable_iff s hh hDu hDv (-1) fᵤ fᵥ gᵤ gᵥ hC1]
      exact ⟨μ, hμ, by rwa [juryCompact_eq_juryOne_of_neg_one]⟩
    · right
      have hC2 : 0 < iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ := by
        rw [iePolyC_pos_one_eq_juryTwo]; exact h0.2.1
      rw [← exists_pos_jury_lt_zero_ie_of_stable_iff s hh hDu hDv 1 fᵤ fᵥ gᵤ gᵥ hC2]
      exact ⟨μ, hμ, by rwa [juryCompact_eq_juryTwo_of_pos_one]⟩
    · exfalso
      have hpos3 := prop_J3_monotonicity .ie s hh.le hDu.le hDv.le hμ.le h0.2.2
      linarith
  · rintro ⟨h0, (h1 | h2)⟩
    · have hC1 : 0 < iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ := by
        rw [iePolyC_neg_one_eq_juryOne]; exact h0.1
      obtain ⟨μ, hμ, hj⟩ :=
        (exists_pos_jury_lt_zero_ie_of_stable_iff s hh hDu hDv (-1) fᵤ fᵥ gᵤ gᵥ hC1).mpr h1
      rw [juryCompact_eq_juryOne_of_neg_one] at hj
      exact ⟨h0, μ, hμ, Or.inl hj⟩
    · have hC2 : 0 < iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ := by
        rw [iePolyC_pos_one_eq_juryTwo]; exact h0.2.1
      obtain ⟨μ, hμ, hj⟩ :=
        (exists_pos_jury_lt_zero_ie_of_stable_iff s hh hDu hDv 1 fᵤ fᵥ gᵤ gᵥ hC2).mpr h2
      rw [juryCompact_eq_juryTwo_of_pos_one] at hj
      exact ⟨h0, μ, hμ, Or.inr (Or.inl hj)⟩

/-! ### 5. Explicit `B`, `C`, `Δ` Formulas for All Five Reaction Classes -/

section ExplicitCoefficients

/-- Explicit `B_{-1}^{EE} = -h_t^2 (Dᵤ gᵥ + Dᵥ fᵤ)`. -/
theorem iePolyB_ee_neg (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB .ee (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ = -h_t ^ 2 * (Dᵤ * gᵥ + Dᵥ * fᵤ) := by
  rw [iePolyB_def]; simp; ring

/-- Explicit `C_{-1}^{EE} = h_t^2 (fᵤ gᵥ - fᵥ gᵤ)`. -/
theorem iePolyC_ee_neg (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC .ee (-1) h_t fᵤ fᵥ gᵤ gᵥ = h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rw [iePolyC_def]; simp; ring

/-- Explicit `Δ_{-1}^{EE} = h_t^4 ((Dᵤ gᵥ + Dᵥ fᵤ)^2 - 4 Dᵤ Dᵥ δ*)`. -/
theorem iePolyDelta_ee_neg (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    iePolyDelta .ee (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ = h_t ^ 4 * (m ^ 2 - 4 * Dᵤ * Dᵥ * δ) := by
  rw [iePolyDelta_def, iePolyB_ee_neg, iePolyC_ee_neg, iePolyA_def]; ring

/-- Explicit `B_{+1}^{EE} = h_t (h_t (Dᵤ gᵥ + Dᵥ fᵤ) + 2 (Dᵤ + Dᵥ))`. -/
theorem iePolyB_ee_pos (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB .ee 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ = h_t * (h_t * (Dᵤ * gᵥ + Dᵥ * fᵤ) + 2 * (Dᵤ + Dᵥ)) := by
  rw [iePolyB_def]; simp; ring

/-- Explicit `C_{+1}^{EE} = h_t^2 δ* + 2 h_t τ* + 4`. -/
theorem iePolyC_ee_pos (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC .ee 1 h_t fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) + 2 * h_t * (fᵤ + gᵥ) + 4 := by
  rw [iePolyC_def]; simp; ring

/-- Explicit `Δ_{+1}^{EE}` formula. -/
theorem iePolyDelta_ee_pos (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let τ := fᵤ + gᵥ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    iePolyDelta .ee 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 * (h_t ^ 2 * (m ^ 2 - 4 * Dᵤ * Dᵥ * δ) +
        4 * h_t * ((Dᵤ + Dᵥ) * m - 2 * Dᵤ * Dᵥ * τ) + 4 * (Dᵤ - Dᵥ) ^ 2) := by
  rw [iePolyDelta_def, iePolyB_ee_pos, iePolyC_ee_pos, iePolyA_def]; ring

/-- Explicit `B_{-1}^{ASE}` (and `APE`) formula. -/
theorem iePolyB_ase_neg (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 / (1 - h_t * gᵥ) * (h_t * Dᵥ * (fᵤ * gᵥ - fᵥ * gᵤ) - (Dᵤ * gᵥ + Dᵥ * fᵤ)) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; field_simp [hsg]; ring

/-- Explicit `C_{-1}^{ASE}` (and `APE`) formula. -/
theorem iePolyC_ase_neg (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ = h_t ^ 2 / (1 - h_t * gᵥ) * (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; field_simp [hsg]; ring

/-- Explicit `Δ_{-1}^{ASE}` (and `APE`) formula. -/
theorem iePolyDelta_ase_neg (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 4 / (1 - h_t * gᵥ) ^ 2 *
        (m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵥ * δ * (Dᵤ * gᵥ - Dᵥ * fᵤ) +
          h_t ^ 2 * Dᵥ ^ 2 * δ ^ 2) := by
  rw [iePolyDelta_def, iePolyB_ase_neg s hs hsg, iePolyC_ase_neg s hs hsg, iePolyA_def]
  field_simp [hsg]; ring

/-- Explicit `B_{+1}^{ASE}` (and `APE`) formula with `ℓ = Dᵥ (fᵤ - 2 gᵥ) - Dᵤ gᵥ`. -/
theorem iePolyB_ase_pos (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    let ell := Dᵥ * (fᵤ - 2 * gᵥ) - Dᵤ * gᵥ
    iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t / (1 - h_t * gᵥ) * (-h_t ^ 2 * Dᵥ * δ + h_t * ell + 2 * (Dᵤ + Dᵥ)) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; field_simp [hsg]; ring

/-- Explicit `C_{+1}^{ASE}` (and `APE`) formula. -/
theorem iePolyC_ase_pos (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ =
      (-h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) + 2 * h_t * (fᵤ - gᵥ) + 4) / (1 - h_t * gᵥ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; field_simp [hsg]; ring

/-- Explicit `Δ_{+1}^{ASE}` (and `APE`) formula. -/
theorem iePolyDelta_ase_pos (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsg : 1 - h_t * gᵥ ≠ 0) :
    let s_g := 1 - h_t * gᵥ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    let ell := Dᵥ * (fᵤ - 2 * gᵥ) - Dᵤ * gᵥ
    iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 / s_g ^ 2 *
        ((-h_t ^ 2 * Dᵥ * δ + h_t * ell + 2 * (Dᵤ + Dᵥ)) ^ 2 -
          4 * Dᵤ * Dᵥ * s_g * (-h_t ^ 2 * δ + 2 * h_t * (fᵤ - gᵥ) + 4)) := by
  rw [iePolyDelta_def, iePolyB_ase_pos s hs hsg, iePolyC_ase_pos s hs hsg, iePolyA_def]
  field_simp [hsg]

/-- Explicit `B_{-1}^{SE}` (and `PE`) formula. -/
theorem iePolyB_se_neg (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 / (1 - h_t * fᵤ) * (h_t * Dᵤ * (fᵤ * gᵥ - fᵥ * gᵤ) - (Dᵤ * gᵥ + Dᵥ * fᵤ)) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; field_simp [hsf]; ring

/-- Explicit `C_{-1}^{SE}` (and `PE`) formula. -/
theorem iePolyC_se_neg (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ = h_t ^ 2 / (1 - h_t * fᵤ) * (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; field_simp [hsf]; ring

/-- Explicit `Δ_{-1}^{SE}` (and `PE`) formula. -/
theorem iePolyDelta_se_neg (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 4 / (1 - h_t * fᵤ) ^ 2 *
        (m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵤ * δ * (Dᵥ * fᵤ - Dᵤ * gᵥ) +
          h_t ^ 2 * Dᵤ ^ 2 * δ ^ 2) := by
  rw [iePolyDelta_def, iePolyB_se_neg s hs hsf, iePolyC_se_neg s hs hsf, iePolyA_def]
  field_simp [hsf]; ring

/-- Explicit `B_{+1}^{SE}` (and `PE`) formula with `ℓ_f = Dᵤ gᵥ - (2 Dᵤ + Dᵥ) fᵤ`. -/
theorem iePolyB_se_pos (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    let ell_f := Dᵤ * gᵥ - (2 * Dᵤ + Dᵥ) * fᵤ
    iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t / (1 - h_t * fᵤ) * (-h_t ^ 2 * Dᵤ * δ + h_t * ell_f + 2 * (Dᵤ + Dᵥ)) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; field_simp [hsf]; ring

/-- Explicit `C_{+1}^{SE}` (and `PE`) formula. -/
theorem iePolyC_se_pos (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ =
      (-h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) + 2 * h_t * (gᵥ - fᵤ) + 4) / (1 - h_t * fᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; field_simp [hsf]; ring

/-- Explicit `Δ_{+1}^{SE}` (and `PE`) formula. -/
theorem iePolyDelta_se_pos (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ} (hsf : 1 - h_t * fᵤ ≠ 0) :
    let s_f := 1 - h_t * fᵤ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    let ell_f := Dᵤ * gᵥ - (2 * Dᵤ + Dᵥ) * fᵤ
    iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 / s_f ^ 2 *
        ((-h_t ^ 2 * Dᵤ * δ + h_t * ell_f + 2 * (Dᵤ + Dᵥ)) ^ 2 -
          4 * Dᵤ * Dᵥ * s_f * (-h_t ^ 2 * δ + 2 * h_t * (gᵥ - fᵤ) + 4)) := by
  rw [iePolyDelta_def, iePolyB_se_pos s hs hsf, iePolyC_se_pos s hs hsf, iePolyA_def]
  field_simp [hsf]

/-- Explicit `B_{-1}^{EVSE}` (and `EVPE`) formula. -/
theorem iePolyB_evse_neg (s : ReactionScheme) (hs : s = .evse ∨ s = .evpe)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      -h_t ^ 2 * ((Dᵤ * gᵥ + Dᵥ * fᵤ) + h_t * Dᵤ * fᵥ * gᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; ring

/-- Explicit `C_{-1}^{EVSE}` (and `EVPE`) formula. -/
theorem iePolyC_evse_neg (s : ReactionScheme) (hs : s = .evse ∨ s = .evpe)
    (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ = h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; ring

/-- Explicit `Δ_{-1}^{EVSE}` (and `EVPE`) formula. -/
theorem iePolyDelta_evse_neg (s : ReactionScheme) (hs : s = .evse ∨ s = .evpe)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 4 * (m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵤ * m * fᵥ * gᵤ +
        h_t ^ 2 * Dᵤ ^ 2 * (fᵥ * gᵤ) ^ 2) := by
  rw [iePolyDelta_def, iePolyB_evse_neg s hs, iePolyC_evse_neg s hs, iePolyA_def]; ring

/-- Explicit `B_{+1}^{EVSE}` (and `EVPE`) formula. -/
theorem iePolyB_evse_pos (s : ReactionScheme) (hs : s = .evse ∨ s = .evpe)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t * (h_t ^ 2 * Dᵤ * fᵥ * gᵤ + h_t * (Dᵤ * gᵥ + Dᵥ * fᵤ) + 2 * (Dᵤ + Dᵥ)) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; ring

/-- Explicit `C_{+1}^{EVSE}` (and `EVPE`) formula. -/
theorem iePolyC_evse_pos (s : ReactionScheme) (hs : s = .evse ∨ s = .evpe)
    (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 * (fᵤ * gᵥ + fᵥ * gᵤ) + 2 * h_t * (fᵤ + gᵥ) + 4 := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; ring

/-- Explicit `Δ_{+1}^{EVSE}` (and `EVPE`) formula. -/
theorem iePolyDelta_evse_pos (s : ReactionScheme) (hs : s = .evse ∨ s = .evpe)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let τ := fᵤ + gᵥ
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 * (4 * (Dᵤ - Dᵥ) ^ 2 + 4 * h_t * ((Dᵤ + Dᵥ) * m - 2 * Dᵤ * Dᵥ * τ) +
        h_t ^ 2 * (m ^ 2 + 4 * Dᵤ * (Dᵤ + Dᵥ) * fᵥ * gᵤ - 4 * Dᵤ * Dᵥ * (fᵤ * gᵥ + fᵥ * gᵤ)) +
        2 * h_t ^ 3 * Dᵤ * m * fᵥ * gᵤ + h_t ^ 4 * Dᵤ ^ 2 * (fᵥ * gᵤ) ^ 2) := by
  rw [iePolyDelta_def, iePolyB_evse_pos s hs, iePolyC_evse_pos s hs, iePolyA_def]; ring

/-- Explicit `B_{-1}^{EVASE}` (and `EVAPE`) formula. -/
theorem iePolyB_evase_neg (s : ReactionScheme) (hs : s = .evase ∨ s = .evape)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      -h_t ^ 2 * ((Dᵤ * gᵥ + Dᵥ * fᵤ) + h_t * Dᵥ * fᵥ * gᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; ring

/-- Explicit `C_{-1}^{EVASE}` (and `EVAPE`) formula. -/
theorem iePolyC_evase_neg (s : ReactionScheme) (hs : s = .evase ∨ s = .evape)
    (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s (-1) h_t fᵤ fᵥ gᵤ gᵥ = h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; ring

/-- Explicit `Δ_{-1}^{EVASE}` (and `EVAPE`) formula. -/
theorem iePolyDelta_evase_neg (s : ReactionScheme) (hs : s = .evase ∨ s = .evape)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    let δ := fᵤ * gᵥ - fᵥ * gᵤ
    iePolyDelta s (-1) h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 4 * (m ^ 2 - 4 * Dᵤ * Dᵥ * δ + 2 * h_t * Dᵥ * m * fᵥ * gᵤ +
        h_t ^ 2 * Dᵥ ^ 2 * (fᵥ * gᵤ) ^ 2) := by
  rw [iePolyDelta_def, iePolyB_evase_neg s hs, iePolyC_evase_neg s hs, iePolyA_def]; ring

/-- Explicit `B_{+1}^{EVASE}` (and `EVAPE`) formula. -/
theorem iePolyB_evase_pos (s : ReactionScheme) (hs : s = .evase ∨ s = .evape)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyB s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t * (h_t ^ 2 * Dᵥ * fᵥ * gᵤ + h_t * (Dᵤ * gᵥ + Dᵥ * fᵤ) + 2 * (Dᵤ + Dᵥ)) := by
  rcases hs with rfl | rfl <;> · rw [iePolyB_def]; simp; ring

/-- Explicit `C_{+1}^{EVASE}` (and `EVAPE`) formula. -/
theorem iePolyC_evase_pos (s : ReactionScheme) (hs : s = .evase ∨ s = .evape)
    (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    iePolyC s 1 h_t fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 * (fᵤ * gᵥ + fᵥ * gᵤ) + 2 * h_t * (fᵤ + gᵥ) + 4 := by
  rcases hs with rfl | rfl <;> · rw [iePolyC_def]; simp; ring

/-- Explicit `Δ_{+1}^{EVASE}` (and `EVAPE`) formula. -/
theorem iePolyDelta_evase_pos (s : ReactionScheme) (hs : s = .evase ∨ s = .evape)
    (h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ : ℝ) :
    let τ := fᵤ + gᵥ
    let m := Dᵤ * gᵥ + Dᵥ * fᵤ
    iePolyDelta s 1 h_t Dᵤ Dᵥ fᵤ fᵥ gᵤ gᵥ =
      h_t ^ 2 * (4 * (Dᵤ - Dᵥ) ^ 2 + 4 * h_t * ((Dᵤ + Dᵥ) * m - 2 * Dᵤ * Dᵥ * τ) +
        h_t ^ 2 * (m ^ 2 + 4 * Dᵥ * (Dᵤ + Dᵥ) * fᵥ * gᵤ - 4 * Dᵤ * Dᵥ * (fᵤ * gᵥ + fᵥ * gᵤ)) +
        2 * h_t ^ 3 * Dᵥ * m * fᵥ * gᵤ + h_t ^ 4 * Dᵥ ^ 2 * (fᵥ * gᵤ) ^ 2) := by
  rw [iePolyDelta_def, iePolyB_evase_pos s hs, iePolyC_evase_pos s hs, iePolyA_def]; ring

end ExplicitCoefficients

end Papers.arxiv_2606_23211
