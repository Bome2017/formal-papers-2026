module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00545.ScoreMatching

/-!
# Conditional Unbalanced Score Matching Constant-Difference and Equal-Gradient Theory

Formalizes the constant-difference identity, conditional variance reduction inequality, Fréchet
derivative and Hilbert-space gradient equality, minimizer equivalence, balanced flow-matching
specialization, and end-to-end marginalization bridges connecting `usmLoss` and `cusmLoss` from
`arXiv:2605.00545v1` (Sections 3.1, 4.3, and Appendix A.3) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.usmCusmDiff`,
  `Papers.arxiv_2605_00545.usmLoss_eq_cusmLoss_add_const`,
  `Papers.arxiv_2605_00545.usmCusmDiff_nonpos`,
  `Papers.arxiv_2605_00545.usmLoss_le_cusmLoss`,
  `Papers.arxiv_2605_00545.fmLoss_eq_cfmLoss_add_const`: explicit parameter-independent constant
  gap $\mathcal{L}_{\mathrm{USM}}(\theta) = \mathcal{L}_{\mathrm{CUSM}}(\theta) + C$ ($C \le 0$),
  conditional upper bound, and balanced flow-matching specialization.
- `Papers.arxiv_2605_00545.fderiv_usmLoss_eq_fderiv_cusmLoss`,
  `Papers.arxiv_2605_00545.hasFDerivAt_usmLoss_iff_hasFDerivAt_cusmLoss`,
  `Papers.arxiv_2605_00545.gradient_usmLoss_eq_gradient_cusmLoss`,
  `Papers.arxiv_2605_00545.isMinOn_usmLoss_iff_isMinOn_cusmLoss`,
  `Papers.arxiv_2605_00545.isMinFilter_usmLoss_iff_isMinFilter_cusmLoss`,
  `Papers.arxiv_2605_00545.forall_le_usmLoss_iff_forall_le_cusmLoss`: equality of Fréchet
  derivatives, Hilbert-space gradients $\nabla_{\theta}\mathcal{L}_{\mathrm{USM}}(\theta) =
  \nabla_{\theta}\mathcal{L}_{\mathrm{CUSM}}(\theta)$, and constrained/local/global minimizers.
- `Papers.arxiv_2605_00545.usmLoss_eq_cusmLoss_add_const_of_marginalization`,
  `Papers.arxiv_2605_00545.usmLoss_eq_cusmLoss_add_const_of_marginalization_of_finite`:
  end-to-end bridges starting directly from conditional paths `(condDensity m ρTilde, uCond, gCond)`
  under parametric domination or on finite conditioning spaces.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 3.1 lines 258–261 (`\mathcal{L}_{\mathrm{FM}}` vs `\mathcal{L}_{\mathrm{CFM}}`):
  `fmLoss_eq_cfmLoss_add_const`.
- Section 4.3 Theorem 4.3 `\label{thm:equal gradient}` (lines 475–481) and Appendix A.3
  `\label{pf:equal gradient}` (lines 882–936): `usmCusmDiff`, `integrable_marginal_target_sq`,
  `integral_usmPointwiseLoss_eq_add_diff`, `usmLoss_eq_cusmLoss_add_const`,
  `usmCusmDiff_nonpos`, `usmLoss_le_cusmLoss`, `fderiv_usmLoss_eq_fderiv_cusmLoss`,
  `hasFDerivAt_usmLoss_iff_hasFDerivAt_cusmLoss`, `gradient_usmLoss_eq_gradient_cusmLoss`,
  `isMinOn_usmLoss_iff_isMinOn_cusmLoss`, `isMinFilter_usmLoss_iff_isMinFilter_cusmLoss`,
  `forall_le_usmLoss_iff_forall_le_cusmLoss`, `usmLoss_eq_cusmLoss_add_const_of_marginalization`,
  `usmLoss_eq_cusmLoss_add_const_of_marginalization_of_finite`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

section EqualGradient

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Parameter-independent constant gap
$C = \int_0^1 \int_{\mathbb{R}^d} (\|\bm{u}^{\circ}_t(\bm{x})\|^2 + g_t(\bm{x})^2 +
\lambda(t)^2 \|\bm{s}_t(\bm{x})\|^2)\,\rho_t(\bm{x})\,\mathrm{d}\bm{x}\,\mathrm{d}t -
\int_0^1 \int m_t(\bm{z}) \int_{\mathbb{R}^d} (\|\bm{u}^{\circ}_t(\bm{x}\mid \bm{z})\|^2 +
g_t(\bm{x}\mid \bm{z})^2 + \lambda(t)^2 \|\bm{s}_t(\bm{x}\mid \bm{z})\|^2)\,
\tilde{\rho}_t(\bm{x}\mid \bm{z})\,\mathrm{d}\bm{x}\,q(\mathrm{d}\bm{z})\,\mathrm{d}t$
between `usmLoss` and `cusmLoss`. -/
def usmCusmDiff (q : Measure Z) (lam : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀Cond sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in Icc (0 : ℝ) 1, ∫ x, (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) -
  (∫ t in Icc (0 : ℝ) 1, ∫ z, m t z *
    (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
      (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * ρTilde t z x) ∂q)

/-- Definitional unfolding of `usmCusmDiff`. -/
theorem usmCusmDiff_def (q : Measure Z) (lam : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀Cond sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ) :
    usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond =
      (∫ t in Icc (0 : ℝ) 1, ∫ x,
        (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) -
      (∫ t in Icc (0 : ℝ) 1, ∫ z, m t z *
        (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
          (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * ρTilde t z x) ∂q) := by rfl

private def usmTargetSq (lam : ℝ)
    (uTarget : EuclideanSpace ℝ (Fin d)) (gTarget : ℝ) (sTarget : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖uTarget‖ ^ 2 + gTarget ^ 2 + lam ^ 2 * ‖sTarget‖ ^ 2

private lemma integral_condDensity_factor (q : Measure Z) (m : ℝ → Z → ℝ)
    (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Z → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    (∫ z, (∫ x, f z x * condDensity m ρTilde t z x) ∂q) =
      ∫ z, m t z * (∫ x, f z x * ρTilde t z x) ∂q := by
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [condDensity_def]; ring)

section Pointwise

variable {q : Measure Z} {lam : ℝ → ℝ}
  {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {u₀ s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {m : ℝ → Z → ℝ} {ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
  {u₀Cond sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma pointwise_usm_eq_integral_cond {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (v : EuclideanSpace ℝ (Fin d)) (gVal : ℝ) (sVal : EuclideanSpace ℝ (Fin d))
    (hρ : ρ t x = marginalDensity q (condDensity m ρTilde) t x) (hρ_ne : ρ t x ≠ 0)
    (hu₀ : u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (htarg_q : Integrable (fun z ↦ usmTargetSq (lam t)
      (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) q) :
    usmPointwiseLoss (lam t) v gVal sVal (u₀ t x) (g t x) (s t x) * ρ t x =
      (∫ z, usmPointwiseLoss (lam t) v gVal sVal
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x ∂q) +
      (usmTargetSq (lam t) (u₀ t x) (g t x) (s t x) * ρ t x -
        ∫ z, usmTargetSq (lam t) (u₀Cond t z x) (gCond t z x) (sCond t z x) *
          condDensity m ρTilde t z x ∂q) := by
  set ρCond := condDensity m ρTilde
  have hmarg_ne : marginalDensity q ρCond t x ≠ 0 := hρ ▸ hρ_ne
  set C₀ : ℝ := ‖v‖ ^ 2 + gVal ^ 2 + (lam t) ^ 2 * ‖sVal‖ ^ 2
  have h0_int : Integrable (fun z ↦ C₀ * ρCond t z x) q := hρ_q.const_mul C₀
  have hu_in : Integrable (fun z ↦ 2 * ⟪v, ρCond t z x • u₀Cond t z x⟫_ℝ) q :=
    ((innerSL ℝ v).integrable_comp hu_q).const_mul 2
  have hg_in : Integrable (fun z ↦ 2 * gVal * (gCond t z x * ρCond t z x)) q :=
    hg_q.const_mul (2 * gVal)
  have hs_in : Integrable (fun z ↦ 2 * (lam t) ^ 2 * ⟪sVal, ρCond t z x • sCond t z x⟫_ℝ) q :=
    ((innerSL ℝ sVal).integrable_comp hs_q).const_mul (2 * (lam t) ^ 2)
  have hexpand : (fun z ↦ usmPointwiseLoss (lam t) v gVal sVal
      (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρCond t z x) =
      fun z ↦ (((C₀ * ρCond t z x - 2 * ⟪v, ρCond t z x • u₀Cond t z x⟫_ℝ) -
        2 * gVal * (gCond t z x * ρCond t z x)) -
        2 * (lam t) ^ 2 * ⟪sVal, ρCond t z x • sCond t z x⟫_ℝ) +
        usmTargetSq (lam t) (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρCond t z x := by
    funext z; rw [usmPointwiseLoss_eq_norm_sq_sub_two_inner_add, inner_smul_right, inner_smul_right]
    dsimp only [C₀, usmTargetSq]; ring
  have h_c0 : (∫ z, C₀ * ρCond t z x ∂q) = C₀ * ρ t x := by
    rw [integral_const_mul, ← marginalDensity_def, ← hρ]
  have h_u : (∫ z, 2 * ⟪v, ρCond t z x • u₀Cond t z x⟫_ℝ ∂q) = 2 * ⟪v, u₀ t x⟫_ℝ * ρ t x := by
    rw [integral_const_mul]
    have hcomm := (innerSL ℝ v).integral_comp_comm hu_q
    dsimp only [innerSL_apply_apply] at hcomm
    rw [hcomm, ← smul_marginalDrift_eq_integral hmarg_ne, ← hρ, ← hu₀, inner_smul_right]; ring
  have h_g : (∫ z, 2 * gVal * (gCond t z x * ρCond t z x) ∂q) = 2 * (gVal * g t x) * ρ t x := by
    rw [integral_const_mul, ← marginalGrowth_mul_eq_integral hmarg_ne, ← hρ, ← hg]; ring
  have h_s : (∫ z, 2 * (lam t) ^ 2 * ⟪sVal, ρCond t z x • sCond t z x⟫_ℝ ∂q) =
      2 * (lam t) ^ 2 * ⟪sVal, s t x⟫_ℝ * ρ t x := by
    rw [integral_const_mul]
    have hcomm := (innerSL ℝ sVal).integral_comp_comm hs_q
    dsimp only [innerSL_apply_apply] at hcomm
    rw [hcomm, ← smul_marginalDrift_eq_integral hmarg_ne, ← hρ, ← hs, inner_smul_right]; ring
  have h0u : Integrable (fun z ↦ C₀ * ρCond t z x - 2 * ⟪v, ρCond t z x • u₀Cond t z x⟫_ℝ) q :=
    h0_int.sub hu_in
  have h0ug : Integrable (fun z ↦ (C₀ * ρCond t z x - 2 * ⟪v, ρCond t z x • u₀Cond t z x⟫_ℝ) -
      2 * gVal * (gCond t z x * ρCond t z x)) q := h0u.sub hg_in
  have h0ugs : Integrable (fun z ↦ ((C₀ * ρCond t z x - 2 * ⟪v, ρCond t z x • u₀Cond t z x⟫_ℝ) -
      2 * gVal * (gCond t z x * ρCond t z x)) -
      2 * (lam t) ^ 2 * ⟪sVal, ρCond t z x • sCond t z x⟫_ℝ) q := h0ug.sub hs_in
  rw [hexpand, integral_add h0ugs htarg_q, integral_sub h0ug hs_in,
    integral_sub h0u hg_in, integral_sub h0_int hu_in,
    h_c0, h_u, h_g, h_s, usmPointwiseLoss_eq_norm_sq_sub_two_inner_add]
  dsimp only [C₀, usmTargetSq]; ring

/-- Pointwise Jensen bound on the marginal target second moment against a nonnegative conditional
measure density `condDensity m ρTilde`. -/
theorem marginalTargetSq_le_integral_cond {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ_nn : ∀ᵐ z ∂q, 0 ≤ condDensity m ρTilde t z x)
    (hρ : ρ t x = marginalDensity q (condDensity m ρTilde) t x) (hρ_ne : ρ t x ≠ 0)
    (hu₀ : u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (htarg_q : Integrable (fun z ↦ (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
      (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * condDensity m ρTilde t z x) q) :
    (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x ≤
      ∫ z, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x ∂q := by
  have hid := pointwise_usm_eq_integral_cond (u₀ t x) (g t x) (s t x) hρ hρ_ne hu₀ hg hs
    hρ_q hu_q hg_q hs_q htarg_q
  rw [usmPointwiseLoss_self, zero_mul] at hid
  have hnonneg : 0 ≤ ∫ z, usmPointwiseLoss (lam t) (u₀ t x) (g t x) (s t x)
      (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x ∂q := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hρ_nn] with z hz
    exact mul_nonneg (usmPointwiseLoss_nonneg _ _ _ _ _ _ _) hz
  dsimp only [usmTargetSq] at hid
  linarith

end Pointwise

section GlobalIdentities

variable {q : Measure Z} [SFinite q] {Θ : Type*} {lam : ℝ → ℝ}
  {vΘ sΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {u₀ s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {m : ℝ → Z → ℝ} {ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
  {u₀Cond sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Jensen domination of the marginal target second moment: when `condDensity m ρTilde` is
nonnegative and the conditional target second moment is integrable on `q.prod volume`, the
marginal target second moment is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_marginal_target_sq {t : ℝ}
    (hρ_nn : ∀ x, ∀ᵐ z ∂q, 0 ≤ condDensity m ρTilde t z x)
    (hρ : ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ x, 0 < ρ t x)
    (hu₀ : ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ x, Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hmeas : AEStronglyMeasurable
      (fun x ↦ (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ : Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume)) :
    Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume := by
  refine hcond_targ.integral_prod_right.mono' hmeas ?_
  filter_upwards [hcond_targ.prod_left_ae] with x htx
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hρ_pos x).le)]
  exact marginalTargetSq_le_integral_cond (hρ_nn x) (hρ x) (hρ_pos x).ne' (hu₀ x) (hg x) (hs x)
    (hρ_q x) (hu_q x) (hg_q x) (hs_q x) htx

/-- Spatial constant-difference identity at fixed time `t`: integrating `usmPointwiseLoss` against
`ρ t` equals the conditional expectation against `condDensity m ρTilde` plus the target
second-moment difference. -/
theorem integral_usmPointwiseLoss_eq_add_diff {t : ℝ} {θ : Θ}
    (hρ : ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ x, 0 < ρ t x)
    (hu₀ : ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ x, Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_loss : Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_targ : Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume) :
    (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀ t x) (g t x) (s t x) * ρ t x) =
      (∫ z, m t z * (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) +
      ((∫ x, (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) -
        (∫ z, m t z * (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
          (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * ρTilde t z x) ∂q)) := by
  have hae : (fun x ↦ usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀ t x) (g t x) (s t x) * ρ t x) =ᵐ[volume]
      fun x ↦ (∫ z, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
          (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x ∂q) +
        ((‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x -
          ∫ z, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
            condDensity m ρTilde t z x ∂q) := by
    filter_upwards [hcond_targ.prod_left_ae] with x htx
    exact pointwise_usm_eq_integral_cond (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
      (hρ x) (hρ_pos x).ne' (hu₀ x) (hg x) (hs x) (hρ_q x) (hu_q x) (hg_q x) (hs_q x) htx
  have hcl_x : Integrable (fun x ↦ ∫ z, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
      (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x ∂q) volume :=
    hcond_loss.integral_prod_right
  have hct_x : Integrable (fun x ↦ ∫ z,
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x ∂q) volume :=
    hcond_targ.integral_prod_right
  have hdiff_x : Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x -
        ∫ z, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
          condDensity m ρTilde t z x ∂q) volume :=
    hmarg_targ.sub hct_x
  rw [integral_congr_ae hae, integral_add hcl_x hdiff_x,
    integral_sub hmarg_targ hct_x,
    ← MeasureTheory.integral_integral_swap hcond_loss,
    ← MeasureTheory.integral_integral_swap hcond_targ,
    integral_condDensity_factor, integral_condDensity_factor]

/-- **Unbalanced Score Matching Constant-Difference Identity**: when $\rho_t(\bm{x}) > 0$ on
$[0, 1] \times \mathbb{R}^d$ and $(\rho, \bm{u}^{\circ}, g, \bm{s})$ satisfies the posterior
marginalization relations with respect to $q$ and `condDensity m ρTilde`, the marginal objective
`usmLoss` equals the conditional objective `cusmLoss` plus the parameter-independent constant
`usmCusmDiff`. -/
theorem usmLoss_eq_cusmLoss_add_const (θ : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ =
      cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ +
      usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond := by
  rw [usmLoss_def, cusmLoss_def, usmCusmDiff_def]
  have hcongr : EqOn
      (fun t ↦ ∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀ t x) (g t x) (s t x) * ρ t x)
      (fun t ↦ (∫ z, m t z * (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
          (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) +
        ((∫ x, (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) -
          (∫ z, m t z * (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
            (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * ρTilde t z x) ∂q)))
      (Icc (0 : ℝ) 1) := fun t ht ↦
    integral_usmPointwiseLoss_eq_add_diff (hρ t ht) (hρ_pos t ht) (hu₀ t ht) (hg t ht) (hs t ht)
      (hρ_q t ht) (hu_q t ht) (hg_q t ht) (hs_q t ht)
      (hcond_loss t ht) (hcond_targ t ht) (hmarg_targ t ht)
  have hdiff_t : IntegrableOn (fun t ↦
      (∫ x, (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) -
      (∫ z, m t z * (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
        (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * ρTilde t z x) ∂q)) (Icc (0 : ℝ) 1) volume :=
    hmarg_targ_t.sub hcond_targ_t
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    integral_add hcond_loss_t hdiff_t, integral_sub hmarg_targ_t hcond_targ_t]

/-- The parameter-independent constant gap `usmCusmDiff` is nonpositive whenever the conditional
measure density `condDensity m ρTilde` is nonnegative, reflecting conditional variance reduction
(evaluating at the exact marginal fields yields `0 = usmLoss ≤ cusmLoss`). -/
theorem usmCusmDiff_nonpos
    (hρ_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∀ᵐ z ∂q, 0 ≤ condDensity m ρTilde t z x)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume) :
    usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond ≤ 0 := by
  rw [usmCusmDiff_def, sub_nonpos]
  refine setIntegral_mono_on hmarg_targ_t hcond_targ_t measurableSet_Icc fun t ht ↦ ?_
  have hle_x : (fun x ↦ (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      ≤ᵐ[volume]
      fun x ↦ ∫ z, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x ∂q := by
    filter_upwards [(hcond_targ t ht).prod_left_ae] with x htx
    exact marginalTargetSq_le_integral_cond (hρ_nn t ht x) (hρ t ht x) (hρ_pos t ht x).ne'
      (hu₀ t ht x) (hg t ht x) (hs t ht x) (hρ_q t ht x) (hu_q t ht x) (hg_q t ht x)
      (hs_q t ht x) htx
  calc
    (∫ x, (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      ≤ ∫ x, ∫ z, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
          condDensity m ρTilde t z x ∂q :=
        integral_mono_ae (hmarg_targ t ht) (hcond_targ t ht).integral_prod_right hle_x
    _ = ∫ z, (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
          condDensity m ρTilde t z x) ∂q :=
        (MeasureTheory.integral_integral_swap (hcond_targ t ht)).symm
    _ = ∫ z, m t z * (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 +
          (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) * ρTilde t z x) ∂q :=
        integral_condDensity_factor q m ρTilde _ t

/-- Conditional objective upper-bounds marginal objective (`usmLoss ≤ cusmLoss`) when the
conditional measure density is nonnegative. -/
theorem usmLoss_le_cusmLoss (θ : Θ)
    (hρ_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∀ᵐ z ∂q, 0 ≤ condDensity m ρTilde t z x)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ ≤
      cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ := by
  rw [usmLoss_eq_cusmLoss_add_const θ hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
    hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t hcond_loss hcond_loss_t]
  linarith [usmCusmDiff_nonpos hρ_nn hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
    hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t]

/-- **Balanced Deterministic Flow-Matching Constant-Difference Identity**: in the balanced
deterministic regime (`lam = 0`, `m = 1`, `g = 0`), `fmLoss` equals `cfmLoss` plus the velocity
second-moment difference. -/
theorem fmLoss_eq_cfmLoss_add_const {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (θ : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ρ t x = marginalDensity q (condDensity (fun _ _ ↦ 1) ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      u t x = marginalDrift q (condDensity (fun _ _ ↦ 1) ρTilde) uCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ ρTilde t z x • uCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (Function.uncurry fun z x ↦ ‖uCond t z x‖ ^ 2 * ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦ ‖u t x‖ ^ 2 * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, (∫ x, ‖uCond t z x‖ ^ 2 * ρTilde t z x) ∂q)
      (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x, ‖u t x‖ ^ 2 * ρ t x) (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      ‖vΘ θ t x - uCond t z x‖ ^ 2 * ρTilde t z x) (q.prod volume))
    (hcond_loss_t : IntegrableOn (fun t ↦ ∫ z,
      (∫ x, ‖vΘ θ t x - uCond t z x‖ ^ 2 * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    fmLoss vΘ ρ u θ = cfmLoss q vΘ ρTilde uCond θ +
      usmCusmDiff q (fun _ ↦ 0) ρ u (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 1) ρTilde uCond (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  rw [← usmLoss_balanced_deterministic vΘ (fun _ _ _ ↦ 0) ρ u (fun _ _ ↦ 0) θ,
    ← cusmLoss_balanced_deterministic q vΘ (fun _ _ _ ↦ 0) ρTilde uCond (fun _ _ _ ↦ 0) θ]
  refine usmLoss_eq_cusmLoss_add_const θ hρ hρ_pos hu
    (fun _ _ _ ↦ by simp [marginalGrowth_def])
    (fun _ _ _ ↦ by simp [marginalDrift_def])
    (fun t ht x ↦ by simpa [condDensity_def] using hρ_q t ht x)
    (fun t ht x ↦ by simpa [condDensity_def] using hu_q t ht x)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun t ht ↦ by simpa [condDensity_def] using hcond_targ t ht)
    (fun t ht ↦ by simpa using hmarg_targ t ht)
    (by simpa using hcond_targ_t)
    (by simpa using hmarg_targ_t)
    (fun t ht ↦ by simpa [usmPointwiseLoss_def, condDensity_def] using hcond_loss t ht)
    (by simpa [usmPointwiseLoss_def] using hcond_loss_t)

/-- **Equal Fréchet Derivatives of USM and CUSM**: on any real normed parameter space `Θ`, the
Fréchet derivative of `usmLoss` equals the Fréchet derivative of `cusmLoss` at `θ₀` (holding
unconditionally even at non-differentiable points via `fderiv_add_const`). -/
theorem fderiv_usmLoss_eq_fderiv_cusmLoss [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (θ₀ : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : ∀ θ, IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    fderiv ℝ (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) θ₀ =
      fderiv ℝ (fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ) θ₀ := by
  have hfun : (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) =
      fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ +
        usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond :=
    funext fun θ ↦ usmLoss_eq_cusmLoss_add_const θ hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
      hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t (hcond_loss θ) (hcond_loss_t θ)
  rw [hfun, fderiv_add_const]

/-- Equivalence of `HasFDerivAt` between `usmLoss` and `cusmLoss` at `θ₀`. -/
theorem hasFDerivAt_usmLoss_iff_hasFDerivAt_cusmLoss [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (L : Θ →L[ℝ] ℝ) (θ₀ : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : ∀ θ, IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    HasFDerivAt (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) L θ₀ ↔
      HasFDerivAt (fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ) L θ₀ := by
  set C := usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond
  have hfun : (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) =
      fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ + C :=
    funext fun θ ↦ usmLoss_eq_cusmLoss_add_const θ hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
      hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t (hcond_loss θ) (hcond_loss_t θ)
  rw [hfun]
  exact ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-C), fun h ↦ h.add_const C⟩

/-- **Equal Parameter Gradients of USM and CUSM**: on any real Hilbert parameter space `Θ`,
$\nabla_{\bm{\theta}}\mathcal{L}_{\mathrm{USM}}(\bm{\theta}_0) =
\nabla_{\bm{\theta}}\mathcal{L}_{\mathrm{CUSM}}(\bm{\theta}_0)$. -/
theorem gradient_usmLoss_eq_gradient_cusmLoss
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (θ₀ : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : ∀ θ, IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    gradient (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) θ₀ =
      gradient (fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ) θ₀ := by
  simp only [gradient, fderiv_usmLoss_eq_fderiv_cusmLoss θ₀ hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
    hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t hcond_loss hcond_loss_t]

/-- Equivalence of constrained minimizers (`IsMinOn`) on any parameter subset `S ⊆ Θ` between
`usmLoss` and `cusmLoss`. -/
theorem isMinOn_usmLoss_iff_isMinOn_cusmLoss (S : Set Θ) (θStar : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : ∀ θ, IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    IsMinOn (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) S θStar ↔
      IsMinOn (fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ) S θStar := by
  have heq : ∀ θ, usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ =
      cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ +
        usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond := fun θ ↦
    usmLoss_eq_cusmLoss_add_const θ hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
      hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t (hcond_loss θ) (hcond_loss_t θ)
  simp only [isMinOn_iff, heq, add_le_add_iff_right]

/-- Equivalence of filter-local minimizers (`IsMinFilter`) along any filter `l : Filter Θ` between
`usmLoss` and `cusmLoss`. -/
theorem isMinFilter_usmLoss_iff_isMinFilter_cusmLoss (l : Filter Θ) (θStar : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : ∀ θ, IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    IsMinFilter (fun θ ↦ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) l θStar ↔
      IsMinFilter (fun θ ↦ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ) l θStar := by
  have heq : ∀ θ, usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ =
      cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ +
        usmCusmDiff q lam ρ u₀ s g m ρTilde u₀Cond sCond gCond := fun θ ↦
    usmLoss_eq_cusmLoss_add_const θ hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
      hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t (hcond_loss θ) (hcond_loss_t θ)
  simp only [IsMinFilter, heq, add_le_add_iff_right]

/-- Equivalence of global minimizers over all `θ : Θ` between `usmLoss` and `cusmLoss`. -/
theorem forall_le_usmLoss_iff_forall_le_cusmLoss (θStar : Θ)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ρ t x = marginalDensity q (condDensity m ρTilde) t x)
    (hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ρ t x)
    (hu₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, u₀ t x = marginalDrift q (condDensity m ρTilde) u₀Cond t x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, g t x = marginalGrowth q (condDensity m ρTilde) gCond t x)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, s t x = marginalDrift q (condDensity m ρTilde) sCond t x)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • u₀Cond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • sCond t z x) q)
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖u₀Cond t z x‖ ^ 2 + (gCond t z x) ^ 2 + (lam t) ^ 2 * ‖sCond t z x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖u₀ t x‖ ^ 2 + (g t x) ^ 2 + (lam t) ^ 2 * ‖s t x‖ ^ 2) * ρ t x)
      (Icc (0 : ℝ) 1) volume)
    (hcond_loss : ∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) (q.prod volume))
    (hcond_loss_t : ∀ θ, IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume) :
    (∀ θ, usmLoss lam vΘ gΘ sΘ ρ u₀ g s θStar ≤ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ) ↔
      (∀ θ, cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θStar ≤
        cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ) := by
  simpa only [isMinOn_univ_iff] using isMinOn_usmLoss_iff_isMinOn_cusmLoss Set.univ θStar
    hρ hρ_pos hu₀ hg hs hρ_q hu_q hg_q hs_q
    hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t hcond_loss hcond_loss_t

/-- **End-to-End Marginalization + Equal-Gradient Bridge (Parametric Domination)**:
starting directly from conditional paths `(condDensity m ρTilde, uCond, gCond)` under spatial
parametric-integral domination, `usmLoss` targeting the true marginal `probFlowDrift`,
`marginalGrowth`, and `scoreFunc` equals `cusmLoss` targeting the conditional `probFlowDrift`,
`gCond`, and `scoreFunc` plus `usmCusmDiff`. -/
theorem usmLoss_eq_cusmLoss_add_const_of_marginalization {ν : ℝ}
    {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ux : ℝ → EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    {Bx : ℝ → EuclideanSpace ℝ (Fin d) → Z → ℝ} (θ : Θ)
    (hUx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Ux t x ∈ 𝓝 x)
    (hρ_meas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun z ↦ condDensity m ρTilde t z y) q)
    (hρ_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (fun z ↦ condDensity m ρTilde t z x) q)
    (hdρ_meas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      AEStronglyMeasurable (fun z ↦ fderiv ℝ (fun y ↦ condDensity m ρTilde t z y) x) q)
    (hdρ_diff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ∀ᵐ z ∂q, ∀ y ∈ Ux t x, DifferentiableAt ℝ (fun w ↦ condDensity m ρTilde t z w) y)
    (hdρ_bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      ∀ᵐ z ∂q, ∀ y ∈ Ux t x, ‖fderiv ℝ (fun w ↦ condDensity m ρTilde t z w) y‖ ≤ Bx t x z)
    (hBx_int : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Integrable (Bx t x) q)
    (hJ_int : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x • uCond t z x) q)
    (hg_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ gCond t z x * condDensity m ρTilde t z x) q)
    (hρ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ∀ᵐ z ∂q, condDensity m ρTilde t z x ≠ 0)
    (hmarg_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < marginalDensity q (condDensity m ρTilde) t x)
    (hcond_loss : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x)
        (gCond t z x) (scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x‖ ^ 2 +
        (gCond t z x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
          (marginalDrift q (condDensity m ρTilde) uCond) t x‖ ^ 2 +
        (marginalGrowth q (condDensity m ρTilde) gCond t x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (marginalDensity q (condDensity m ρTilde)) t x‖ ^ 2) *
        marginalDensity q (condDensity m ρTilde) t x) volume)
    (hcond_loss_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x)
        (gCond t z x) (scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x‖ ^ 2 +
        (gCond t z x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
          (marginalDrift q (condDensity m ρTilde) uCond) t x‖ ^ 2 +
        (marginalGrowth q (condDensity m ρTilde) gCond t x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (marginalDensity q (condDensity m ρTilde)) t x‖ ^ 2) *
        marginalDensity q (condDensity m ρTilde) t x) (Icc (0 : ℝ) 1) volume) :
    usmLoss lam vΘ gΘ sΘ (marginalDensity q (condDensity m ρTilde))
      (probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
        (marginalDrift q (condDensity m ρTilde) uCond))
      (marginalGrowth q (condDensity m ρTilde) gCond)
      (scoreFunc (marginalDensity q (condDensity m ρTilde))) θ =
      cusmLoss q lam vΘ gΘ sΘ m ρTilde
        (fun t z x ↦ probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x)
        gCond
        (fun t z x ↦ scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) θ +
      usmCusmDiff q lam (marginalDensity q (condDensity m ρTilde))
        (probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
          (marginalDrift q (condDensity m ρTilde) uCond))
        (scoreFunc (marginalDensity q (condDensity m ρTilde)))
        (marginalGrowth q (condDensity m ρTilde) gCond)
        m ρTilde
        (fun t z x ↦ probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x)
        (fun t z x ↦ scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x)
        gCond := by
  have hs_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x •
        scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) q := by
    intro t ht x
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
    have hdf : Integrable (fun z ↦ fderiv ℝ (fun y ↦ condDensity m ρTilde t z y) x) q := by
      refine (hBx_int t ht x).mono' (hdρ_meas t ht x) ?_
      filter_upwards [hdρ_bound t ht x] with z hz using hz x (mem_of_mem_nhds (hUx t ht x))
    refine (L.integrable_comp hdf).congr ?_
    filter_upwards [hdρ_diff t ht x, hρ_ne t ht x] with z hz hzne
    exact (smul_scoreFunc_eq_gradient (ρ := fun τ y ↦ condDensity m ρTilde τ z y)
      (hz x (mem_of_mem_nhds (hUx t ht x))) hzne).symm
  have hu_q : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Integrable (fun z ↦ condDensity m ρTilde t z x •
        probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x) q := by
    intro t ht x
    have heq : (fun z ↦ condDensity m ρTilde t z x •
        probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x) =
        fun z ↦ condDensity m ρTilde t z x • uCond t z x -
          (ν ^ 2 / 2) • (condDensity m ρTilde t z x •
            scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) := by
      funext z; rw [probFlowDrift_def, smul_sub, smul_comm (condDensity m ρTilde t z x)]
    rw [heq]; exact (hJ_int t ht x).sub ((hs_q t ht x).smul (ν ^ 2 / 2))
  refine usmLoss_eq_cusmLoss_add_const θ (fun _ _ _ ↦ rfl) hmarg_pos
    (fun t ht x ↦ ?_) (fun _ _ _ ↦ rfl) (fun t ht x ↦ ?_)
    hρ_q hu_q hg_q hs_q hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t
    hcond_loss hcond_loss_t
  · exact probFlowDrift_marginalDensity (hUx t ht x) (hρ_meas t ht x) (hρ_q t ht x)
      (hdρ_meas t ht x) (hdρ_diff t ht x) (hdρ_bound t ht x) (hBx_int t ht x) (hJ_int t ht x)
      (hρ_ne t ht x) (hmarg_pos t ht x).ne'
  · rw [marginalDrift_eq_integral_div]
    exact scoreFunc_marginalDensity (hUx t ht x) (hρ_meas t ht x) (hρ_q t ht x)
      (hdρ_meas t ht x) (hdρ_diff t ht x) (hdρ_bound t ht x) (hBx_int t ht x)
      (hρ_ne t ht x) (hmarg_pos t ht x).ne'

end GlobalIdentities

section FiniteBridge

variable {Θ : Type*} {ν : ℝ} {lam : ℝ → ℝ}
  {vΘ sΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {m : ℝ → Z → ℝ} {ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
  {uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}

/-- **End-to-End Marginalization + Equal-Gradient Bridge (Finite Conditioning Space)**:
for a finite discrete conditioning space `Z`, pointwise differentiability and nonvanishing of
`condDensity m ρTilde` directly establish `usmLoss = cusmLoss + usmCusmDiff` on the true marginal
probability-flow drift, growth rate, and score with no uniform domination bounds. -/
theorem usmLoss_eq_cusmLoss_add_const_of_marginalization_of_finite
    [Finite Z] [MeasurableSingletonClass Z] (q : Measure Z) [IsFiniteMeasure q] (θ : Θ)
    (hdρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z x, DifferentiableAt ℝ (fun y ↦ condDensity m ρTilde t z y) x)
    (hρ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z x, condDensity m ρTilde t z x ≠ 0)
    (hmarg_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < marginalDensity q (condDensity m ρTilde) t x)
    (hcond_loss : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x)
        (gCond t z x) (scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hcond_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (Function.uncurry fun z x ↦
      (‖probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x‖ ^ 2 +
        (gCond t z x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x‖ ^ 2) *
        condDensity m ρTilde t z x) (q.prod volume))
    (hmarg_targ : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x ↦
      (‖probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
          (marginalDrift q (condDensity m ρTilde) uCond) t x‖ ^ 2 +
        (marginalGrowth q (condDensity m ρTilde) gCond t x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (marginalDensity q (condDensity m ρTilde)) t x‖ ^ 2) *
        marginalDensity q (condDensity m ρTilde) t x) volume)
    (hcond_loss_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y) (fun τ y ↦ uCond τ z y) t x)
        (gCond t z x) (scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hcond_targ_t : IntegrableOn (fun t ↦ ∫ z, m t z *
      (∫ x, (‖probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x‖ ^ 2 +
        (gCond t z x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x‖ ^ 2) *
        ρTilde t z x) ∂q) (Icc (0 : ℝ) 1) volume)
    (hmarg_targ_t : IntegrableOn (fun t ↦ ∫ x,
      (‖probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
          (marginalDrift q (condDensity m ρTilde) uCond) t x‖ ^ 2 +
        (marginalGrowth q (condDensity m ρTilde) gCond t x) ^ 2 +
        (lam t) ^ 2 * ‖scoreFunc (marginalDensity q (condDensity m ρTilde)) t x‖ ^ 2) *
        marginalDensity q (condDensity m ρTilde) t x) (Icc (0 : ℝ) 1) volume) :
    usmLoss lam vΘ gΘ sΘ (marginalDensity q (condDensity m ρTilde))
      (probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
        (marginalDrift q (condDensity m ρTilde) uCond))
      (marginalGrowth q (condDensity m ρTilde) gCond)
      (scoreFunc (marginalDensity q (condDensity m ρTilde))) θ =
      cusmLoss q lam vΘ gΘ sΘ m ρTilde
        (fun t z x ↦ probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x)
        gCond
        (fun t z x ↦ scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x) θ +
      usmCusmDiff q lam (marginalDensity q (condDensity m ρTilde))
        (probFlowDrift ν (marginalDensity q (condDensity m ρTilde))
          (marginalDrift q (condDensity m ρTilde) uCond))
        (scoreFunc (marginalDensity q (condDensity m ρTilde)))
        (marginalGrowth q (condDensity m ρTilde) gCond)
        m ρTilde
        (fun t z x ↦ probFlowDrift ν (fun τ y ↦ condDensity m ρTilde τ z y)
          (fun τ y ↦ uCond τ z y) t x)
        (fun t z x ↦ scoreFunc (fun τ y ↦ condDensity m ρTilde τ z y) t x)
        gCond := by
  refine usmLoss_eq_cusmLoss_add_const θ (fun _ _ _ ↦ rfl) hmarg_pos
    (fun t ht x ↦ ?_) (fun _ _ _ ↦ rfl) (fun t ht x ↦ ?_)
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    (fun _ _ _ ↦ Integrable.of_finite) (fun _ _ _ ↦ Integrable.of_finite)
    hcond_targ hmarg_targ hcond_targ_t hmarg_targ_t
    hcond_loss hcond_loss_t
  · exact probFlowDrift_marginalDensity_of_finite q (fun z ↦ hdρ t ht z x)
      (fun z ↦ hρ_ne t ht z x) (hmarg_pos t ht x).ne'
  · rw [marginalDrift_eq_integral_div]
    exact scoreFunc_marginalDensity_of_finite q (fun z ↦ hdρ t ht z x)
      (fun z ↦ hρ_ne t ht z x) (hmarg_pos t ht x).ne'

end FiniteBridge

end EqualGradient

end Papers.arxiv_2605_00545
