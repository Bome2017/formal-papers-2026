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

public import Papers.arxiv_2605_00545.Marginalization

/-!
# Unbalanced Score Matching Objectives and Special-Case Reductions

Formalizes the marginal and conditional unbalanced score matching objectives, their inner-product
and score-weight expansions, and their deterministic and balanced flow/score matching reductions
from `arXiv:2605.00545v1` (Sections 3.1, 4.1, 4.3, and Appendix B.1) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.usmPointwiseLoss`,
  `Papers.arxiv_2605_00545.usmPointwiseLoss_eq_norm_sq_sub_two_inner_add`,
  `Papers.arxiv_2605_00545.mul_sq_norm_sub_eq_norm_smul_sub`: pointwise squared regression error
  across probability-flow drift, growth rate, and score, together with its inner-product expansion
  and scalar score-weight absorption.
- `Papers.arxiv_2605_00545.usmLoss`, `Papers.arxiv_2605_00545.cusmLoss`,
  `Papers.arxiv_2605_00545.isProbabilityMeasure_volume_restrict_Icc_zero_one`,
  `Papers.arxiv_2605_00545.cusmLoss_eq_integral_condDensity`: marginal and conditional unbalanced
  score matching losses and their uniform-time expectation and `condDensity` representations.
- `Papers.arxiv_2605_00545.ufmLoss`, `Papers.arxiv_2605_00545.cufmLoss`,
  `Papers.arxiv_2605_00545.csmLoss`, `Papers.arxiv_2605_00545.fmLoss`,
  `Papers.arxiv_2605_00545.cfmLoss`: deterministic unbalanced flow matching, balanced conditional
  score matching, and balanced flow matching special-case reductions.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Section 3.1 lines 255–261 (`\mathcal{L}_{\mathrm{FM}}`, `\mathcal{L}_{\mathrm{CFM}}`):
  `fmLoss`, `cfmLoss`, `usmLoss_balanced_deterministic`, `cusmLoss_balanced_deterministic`.
- Section 4.1 Eq. `\label{eq:USM}` (lines 389–398) and Appendix B.1 `\label{supp:score weight}`
  (lines 1025–1034): `usmPointwiseLoss`, `usmLoss`, `mul_sq_norm_sub_eq_norm_smul_sub`.
- Section 4.3 Eq. `\label{eq:CUSM}` and line 472 (lines 460–473): `cusmLoss`,
  `cusmLoss_eq_expectation_uniform`, `cusmLoss_eq_integral_condDensity`, `ufmLoss`, `cufmLoss`,
  `usmLoss_zero_lam`, `cusmLoss_zero_lam`, `csmLoss`, `cusmLoss_one_mass_zero_growth`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

section ObjectivesAndReductions

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {Θ : Type*}

/-- Pointwise squared regression loss
$\|\bm{v} - \bm{u}_{\mathrm{target}}\|^2 + (g - g_{\mathrm{target}})^2 +
\lambda^2 \|\bm{s} - \bm{s}_{\mathrm{target}}\|^2$ combining velocity, growth-rate, and weighted
score errors. -/
def usmPointwiseLoss (lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) (g : ℝ)
    (s uTarget : EuclideanSpace ℝ (Fin d)) (gTarget : ℝ)
    (sTarget : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v - uTarget‖ ^ 2 + (g - gTarget) ^ 2 + lam ^ 2 * ‖s - sTarget‖ ^ 2

/-- Definitional unfolding of `usmPointwiseLoss`. -/
theorem usmPointwiseLoss_def (lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) (g : ℝ)
    (s uTarget : EuclideanSpace ℝ (Fin d)) (gTarget : ℝ)
    (sTarget : EuclideanSpace ℝ (Fin d)) :
    usmPointwiseLoss lam v g s uTarget gTarget sTarget =
      ‖v - uTarget‖ ^ 2 + (g - gTarget) ^ 2 + lam ^ 2 * ‖s - sTarget‖ ^ 2 := by rfl

/-- Pointwise nonnegativity of `usmPointwiseLoss`. -/
theorem usmPointwiseLoss_nonneg (lam : ℝ) (v : EuclideanSpace ℝ (Fin d)) (g : ℝ)
    (s uTarget : EuclideanSpace ℝ (Fin d)) (gTarget : ℝ)
    (sTarget : EuclideanSpace ℝ (Fin d)) :
    0 ≤ usmPointwiseLoss lam v g s uTarget gTarget sTarget := by
  rw [usmPointwiseLoss_def]; positivity

/-- `usmPointwiseLoss` vanishes when the predicted triple matches the target triple. -/
@[simp]
theorem usmPointwiseLoss_self (lam : ℝ)
    (uTarget : EuclideanSpace ℝ (Fin d)) (gTarget : ℝ) (sTarget : EuclideanSpace ℝ (Fin d)) :
    usmPointwiseLoss lam uTarget gTarget sTarget uTarget gTarget sTarget = 0 := by
  simp [usmPointwiseLoss_def]

/-- Exact vanishing characterization of `usmPointwiseLoss` for arbitrary score weight `lam`. -/
theorem usmPointwiseLoss_eq_zero_iff {lam : ℝ} {v : EuclideanSpace ℝ (Fin d)} {g : ℝ}
    {s uTarget : EuclideanSpace ℝ (Fin d)} {gTarget : ℝ} {sTarget : EuclideanSpace ℝ (Fin d)} :
    usmPointwiseLoss lam v g s uTarget gTarget sTarget = 0 ↔
      v = uTarget ∧ g = gTarget ∧ (lam = 0 ∨ s = sTarget) := by
  rw [usmPointwiseLoss_def]
  have h1 : 0 ≤ ‖v - uTarget‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (g - gTarget) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ lam ^ 2 * ‖s - sTarget‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), ?_⟩
    rcases mul_eq_zero.mp (by linarith : lam ^ 2 * ‖s - sTarget‖ ^ 2 = 0) with hlam | hsn
    · exact Or.inl (sq_eq_zero_iff.mp hlam)
    · exact Or.inr (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsn)))
  · rintro ⟨rfl, rfl, hlam | rfl⟩
    · simp [hlam]
    · simp

/-- When `lam ≠ 0`, `usmPointwiseLoss` vanishes if and only if all three components agree with
their targets. -/
theorem usmPointwiseLoss_eq_zero_iff_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {v : EuclideanSpace ℝ (Fin d)} {g : ℝ} {s uTarget : EuclideanSpace ℝ (Fin d)}
    {gTarget : ℝ} {sTarget : EuclideanSpace ℝ (Fin d)} :
    usmPointwiseLoss lam v g s uTarget gTarget sTarget = 0 ↔
      v = uTarget ∧ g = gTarget ∧ s = sTarget := by
  rw [usmPointwiseLoss_eq_zero_iff]; simp [hlam]

/-- Inner-product expansion separating target-linear cross terms from target second moments:
$\|\bm{v} - \bm{u}\|^2 + (g - g_{\mathrm{t}})^2 + \lambda^2 \|\bm{s} - \bm{s}_{\mathrm{t}}\|^2 =
(\|\bm{v}\|^2 - 2\langle \bm{v}, \bm{u}\rangle + g^2 - 2 g g_{\mathrm{t}} +
\lambda^2 (\|\bm{s}\|^2 - 2\langle \bm{s}, \bm{s}_{\mathrm{t}}\rangle)) +
(\|\bm{u}\|^2 + g_{\mathrm{t}}^2 + \lambda^2 \|\bm{s}_{\mathrm{t}}\|^2)$. -/
theorem usmPointwiseLoss_eq_norm_sq_sub_two_inner_add (lam : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (g : ℝ) (s uTarget : EuclideanSpace ℝ (Fin d)) (gTarget : ℝ)
    (sTarget : EuclideanSpace ℝ (Fin d)) :
    usmPointwiseLoss lam v g s uTarget gTarget sTarget =
      (‖v‖ ^ 2 - 2 * ⟪v, uTarget⟫_ℝ + g ^ 2 - 2 * (g * gTarget) +
        lam ^ 2 * (‖s‖ ^ 2 - 2 * ⟪s, sTarget⟫_ℝ)) +
      (‖uTarget‖ ^ 2 + gTarget ^ 2 + lam ^ 2 * ‖sTarget‖ ^ 2) := by
  rw [usmPointwiseLoss_def, norm_sub_sq_real v uTarget, norm_sub_sq_real s sTarget]; ring

/-- Absorbing the scalar weight `lam` into the Euclidean norm of the score residual:
$\lambda^2 \|\bm{s} - \bm{s}_{\mathrm{target}}\|^2 =
\|\lambda \bm{s} - \lambda \bm{s}_{\mathrm{target}}\|^2$. -/
theorem mul_sq_norm_sub_eq_norm_smul_sub (lam : ℝ) (s sTarget : EuclideanSpace ℝ (Fin d)) :
    lam ^ 2 * ‖s - sTarget‖ ^ 2 = ‖lam • s - lam • sTarget‖ ^ 2 := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Lebesgue measure restricted to the unit time interval `[0, 1]` is a probability measure
($\mathcal{U}[0, 1]$). -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- Marginal unbalanced score matching (USM) objective
$\mathcal{L}_{\mathrm{USM}}(\theta) = \int_0^1 \int_{\mathbb{R}^d}
(\|\bm{v}_\theta(t, \bm{x}) - \bm{u}^{\circ}_t(\bm{x})\|^2 +
(g_\theta(t, \bm{x}) - g_t(\bm{x}))^2 +
\lambda(t)^2 \|\bm{s}_\theta(t, \bm{x}) - \bm{s}_t(\bm{x})\|^2)\,\rho_t(\bm{x})\,
\mathrm{d}\bm{x}\,\mathrm{d}t$. -/
def usmLoss (lam : ℝ → ℝ)
    (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (sΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ x,
    usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x) (u₀ t x) (g t x) (s t x) * ρ t x

/-- Conditional unbalanced score matching (CUSM) objective
$\mathcal{L}_{\mathrm{CUSM}}(\theta) = \mathbb{E}_{t \sim \mathcal{U}[0,1], \bm{z} \sim q,
\bm{x} \sim \tilde{\rho}_t(\cdot \mid \bm{z})}[m_t(\bm{z})\,\ell_t(\theta, \bm{z}, \bm{x})]$. -/
def cusmLoss (q : Measure Z) (lam : ℝ → ℝ)
    (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (sΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀Cond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ z, m t z *
    (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
      (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q

/-- Deterministic marginal unbalanced flow matching (UFM) objective without score regression. -/
def ufmLoss (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ x, (‖vΘ θ t x - u₀ t x‖ ^ 2 + (gΘ θ t x - g t x) ^ 2) * ρ t x

/-- Deterministic conditional unbalanced flow matching (CUFM) objective without score regression. -/
def cufmLoss (q : Measure Z)
    (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀Cond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ z, m t z *
    (∫ x, (‖vΘ θ t x - u₀Cond t z x‖ ^ 2 + (gΘ θ t x - gCond t z x) ^ 2) * ρTilde t z x) ∂q

/-- Balanced conditional score matching (CSM) objective with unit mass and zero growth. -/
def csmLoss (q : Measure Z) (lam : ℝ → ℝ)
    (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀Cond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ z,
    (∫ x, (‖vΘ θ t x - u₀Cond t z x‖ ^ 2 +
      (lam t) ^ 2 * ‖sΘ θ t x - sCond t z x‖ ^ 2) * ρTilde t z x) ∂q

/-- Balanced deterministic marginal flow matching objective
$\mathcal{L}_{\mathrm{FM}}(\theta) = \int_0^1 \int_{\mathbb{R}^d}
\|\bm{v}_\theta(t, \bm{x}) - \bm{u}_t(\bm{x})\|^2\,\rho_t(\bm{x})\,
\mathrm{d}\bm{x}\,\mathrm{d}t$. -/
def fmLoss (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ x, ‖vΘ θ t x - u t x‖ ^ 2 * ρ t x

/-- Balanced deterministic conditional flow matching objective
$\mathcal{L}_{\mathrm{CFM}}(\theta) = \int_0^1 \int \int_{\mathbb{R}^d}
\|\bm{v}_\theta(t, \bm{x}) - \bm{u}_t(\bm{x}\mid \bm{z})\|^2\,\tilde{\rho}_t(\bm{x}\mid \bm{z})\,
\mathrm{d}\bm{x}\,q(\mathrm{d}\bm{z})\,\mathrm{d}t$. -/
def cfmLoss (q : Measure Z)
    (vΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (uCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ z, (∫ x, ‖vΘ θ t x - uCond t z x‖ ^ 2 * ρTilde t z x) ∂q

section ObjectiveLemmas

variable (q : Measure Z) (lam : ℝ → ℝ)
  (vΘ sΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gΘ : Θ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (u u₀ s : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : ℝ → Z → ℝ) (ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)
  (uCond u₀Cond sCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gCond : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Definitional unfolding of `usmLoss`. -/
theorem usmLoss_def (θ : Θ) :
    usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ =
      ∫ t in Icc (0 : ℝ) 1, ∫ x,
        usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
          (u₀ t x) (g t x) (s t x) * ρ t x := by
  rfl

/-- Representation of `usmLoss` as an expectation with respect to the uniform probability measure
`volume.restrict (Icc (0 : ℝ) 1)` on `[0, 1]`. -/
theorem usmLoss_eq_expectation_uniform (θ : Θ) :
    usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ =
      ∫ t, (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
        (u₀ t x) (g t x) (s t x) * ρ t x) ∂(volume.restrict (Icc (0 : ℝ) 1)) := by rfl

/-- Nonnegativity of `usmLoss` when the marginal density `ρ t x` is nonnegative on `[0, 1]`. -/
theorem usmLoss_nonneg {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ ρ t x) (θ : Θ) :
    0 ≤ usmLoss lam vΘ gΘ sΘ ρ u₀ g s θ := by
  rw [usmLoss_def]
  exact setIntegral_nonneg measurableSet_Icc fun t ht ↦ integral_nonneg fun x ↦
    mul_nonneg (usmPointwiseLoss_nonneg _ _ _ _ _ _ _) (hρ t ht x)

/-- Definitional unfolding of `cusmLoss`. -/
theorem cusmLoss_def (θ : Θ) :
    cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ =
      ∫ t in Icc (0 : ℝ) 1, ∫ z, m t z *
        (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
          (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q := by rfl

/-- Uniform-time expectation form of `cusmLoss` against `volume.restrict (Icc (0 : ℝ) 1)`. -/
theorem cusmLoss_eq_expectation_uniform (θ : Θ) :
    cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ =
      ∫ t, (∫ z, m t z *
        (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
          (u₀Cond t z x) (gCond t z x) (sCond t z x) * ρTilde t z x) ∂q)
        ∂(volume.restrict (Icc (0 : ℝ) 1)) := by rfl

/-- Equivalence of `cusmLoss` with integrating against the unnormalized conditional measure density
`condDensity m ρTilde t z x = m t z * ρTilde t z x`. -/
theorem cusmLoss_eq_integral_condDensity (θ : Θ) :
    cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ =
      ∫ t in Icc (0 : ℝ) 1, ∫ z,
        (∫ x, usmPointwiseLoss (lam t) (vΘ θ t x) (gΘ θ t x) (sΘ θ t x)
          (u₀Cond t z x) (gCond t z x) (sCond t z x) * condDensity m ρTilde t z x) ∂q := by
  rw [cusmLoss_def]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [condDensity_def]; ring)

/-- Nonnegativity of `cusmLoss` when the conditional mass `m` and probability density `ρTilde` are
nonnegativity-preserving on `[0, 1]`. -/
theorem cusmLoss_nonneg {m : ℝ → Z → ℝ} {ρTilde : ℝ → Z → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂q, 0 ≤ m t z)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂q, ∀ x, 0 ≤ ρTilde t z x) (θ : Θ) :
    0 ≤ cusmLoss q lam vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ := by
  rw [cusmLoss_def]
  refine setIntegral_nonneg measurableSet_Icc fun t ht ↦ integral_nonneg_of_ae ?_
  filter_upwards [hm t ht, hρ t ht] with z hmz hρz
  exact mul_nonneg hmz
    (integral_nonneg fun x ↦ mul_nonneg (usmPointwiseLoss_nonneg _ _ _ _ _ _ _) (hρz x))

/-- Definitional unfolding of `ufmLoss`. -/
theorem ufmLoss_def (θ : Θ) :
    ufmLoss vΘ gΘ ρ u₀ g θ =
      ∫ t in Icc (0 : ℝ) 1,
        ∫ x, (‖vΘ θ t x - u₀ t x‖ ^ 2 + (gΘ θ t x - g t x) ^ 2) * ρ t x := by rfl

/-- Definitional unfolding of `cufmLoss`. -/
theorem cufmLoss_def (θ : Θ) :
    cufmLoss q vΘ gΘ m ρTilde u₀Cond gCond θ =
      ∫ t in Icc (0 : ℝ) 1, ∫ z, m t z *
        (∫ x, (‖vΘ θ t x - u₀Cond t z x‖ ^ 2 + (gΘ θ t x - gCond t z x) ^ 2) *
          ρTilde t z x) ∂q := by rfl

/-- Setting the score weight `lam = 0` reduces `usmLoss` to deterministic `ufmLoss`. -/
@[simp]
theorem usmLoss_zero_lam (θ : Θ) :
    usmLoss (fun _ ↦ 0) vΘ gΘ sΘ ρ u₀ g s θ = ufmLoss vΘ gΘ ρ u₀ g θ := by
  simp [usmLoss_def, ufmLoss_def, usmPointwiseLoss_def]

/-- Setting the score weight `lam = 0` reduces `cusmLoss` to deterministic `cufmLoss`. -/
@[simp]
theorem cusmLoss_zero_lam (θ : Θ) :
    cusmLoss q (fun _ ↦ 0) vΘ gΘ sΘ m ρTilde u₀Cond gCond sCond θ =
      cufmLoss q vΘ gΘ m ρTilde u₀Cond gCond θ := by
  simp [cusmLoss_def, cufmLoss_def, usmPointwiseLoss_def]

/-- Definitional unfolding of `csmLoss`. -/
theorem csmLoss_def (θ : Θ) :
    csmLoss q lam vΘ sΘ ρTilde u₀Cond sCond θ =
      ∫ t in Icc (0 : ℝ) 1, ∫ z,
        (∫ x, (‖vΘ θ t x - u₀Cond t z x‖ ^ 2 +
          (lam t) ^ 2 * ‖sΘ θ t x - sCond t z x‖ ^ 2) * ρTilde t z x) ∂q := by rfl

/-- In the balanced regime ($m_t(\bm{z}) \equiv 1$, $g_t(\bm{x}\mid \bm{z}) \equiv 0$,
$g_\theta \equiv 0$), `cusmLoss` reduces to standard conditional score matching `csmLoss`. -/
@[simp]
theorem cusmLoss_one_mass_zero_growth (θ : Θ) :
    cusmLoss q lam vΘ (fun _ _ _ ↦ 0) sΘ (fun _ _ ↦ 1) ρTilde u₀Cond (fun _ _ _ ↦ 0) sCond θ =
      csmLoss q lam vΘ sΘ ρTilde u₀Cond sCond θ := by
  simp [cusmLoss_def, csmLoss_def, usmPointwiseLoss_def]

/-- Definitional unfolding of `fmLoss`. -/
theorem fmLoss_def (θ : Θ) :
    fmLoss vΘ ρ u θ = ∫ t in Icc (0 : ℝ) 1, ∫ x, ‖vΘ θ t x - u t x‖ ^ 2 * ρ t x := by rfl

/-- Definitional unfolding of `cfmLoss`. -/
theorem cfmLoss_def (θ : Θ) :
    cfmLoss q vΘ ρTilde uCond θ =
      ∫ t in Icc (0 : ℝ) 1, ∫ z, (∫ x, ‖vΘ θ t x - uCond t z x‖ ^ 2 * ρTilde t z x) ∂q := by rfl

/-- Zero-growth reduction from `ufmLoss` to `fmLoss`. -/
@[simp]
theorem ufmLoss_zero_growth (θ : Θ) :
    ufmLoss vΘ (fun _ _ _ ↦ 0) ρ u (fun _ _ ↦ 0) θ = fmLoss vΘ ρ u θ := by
  simp [ufmLoss_def, fmLoss_def]

/-- Balanced deterministic reduction from `usmLoss` (`lam = 0`, `gΘ = 0`, `g = 0`) to `fmLoss`. -/
theorem usmLoss_balanced_deterministic (θ : Θ) :
    usmLoss (fun _ ↦ 0) vΘ (fun _ _ _ ↦ 0) sΘ ρ u (fun _ _ ↦ 0) s θ = fmLoss vΘ ρ u θ := by
  rw [usmLoss_zero_lam, ufmLoss_zero_growth]

/-- Unit-mass zero-growth reduction from `cufmLoss` to `cfmLoss`. -/
@[simp]
theorem cufmLoss_one_mass_zero_growth (θ : Θ) :
    cufmLoss q vΘ (fun _ _ _ ↦ 0) (fun _ _ ↦ 1) ρTilde uCond (fun _ _ _ ↦ 0) θ =
      cfmLoss q vΘ ρTilde uCond θ := by
  simp [cufmLoss_def, cfmLoss_def]

/-- Deterministic (`lam = 0`) reduction from `csmLoss` to `cfmLoss`. -/
@[simp]
theorem csmLoss_zero_lam (θ : Θ) :
    csmLoss q (fun _ ↦ 0) vΘ sΘ ρTilde uCond sCond θ = cfmLoss q vΘ ρTilde uCond θ := by
  simp [csmLoss_def, cfmLoss_def]

/-- Balanced deterministic reduction from `cusmLoss` (`lam = 0`, `m = 1`, `gΘ = 0`, `gCond = 0`)
to `cfmLoss`. -/
theorem cusmLoss_balanced_deterministic (θ : Θ) :
    cusmLoss q (fun _ ↦ 0) vΘ (fun _ _ _ ↦ 0) sΘ (fun _ _ ↦ 1) ρTilde uCond
        (fun _ _ _ ↦ 0) sCond θ =
      cfmLoss q vΘ ρTilde uCond θ := by
  rw [cusmLoss_zero_lam, cufmLoss_one_mass_zero_growth]

end ObjectiveLemmas

end ObjectivesAndReductions

end Papers.arxiv_2605_00545
