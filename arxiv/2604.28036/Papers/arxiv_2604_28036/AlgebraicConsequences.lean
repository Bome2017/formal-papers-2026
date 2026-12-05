module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Dymetman, "Exponential families from a
   single KL identity", arXiv:2604.28036 (v1), https://arxiv.org/abs/2604.28036v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Topology
public import Papers.arxiv_2604_28036.Identity

/-!
# Algebraic Consequences of the Exponential Family KL Identity

This module formalizes Section 3 of Marc Dymetman's paper, deriving the
variational, projection, convexity, and Legendre duality theorems of exponential families from the
KL difference identity and Gibbs' inequality ($\mathrm{KL}(p \,\|\, q) \ge 0$ with equality iff
$p = q$), in both general measurable-space form and discrete `PMF` form.

## Main declarations

- Subsection 3.1: `discrete_toReal_klDiv_expFamily`, `discrete_generalized_three_point_identity`.
- Subsection 3.2: `pythagorean_identity`, `klDiv_expFamilyMeasure_eq_add_of_inner_eq_zero`,
  `reverse_i_projection_le`, `toReal_reverse_i_projection_le`, `reverse_i_projection_eq_iff`,
  `toReal_reverse_i_projection_eq_iff`, `discrete_pythagorean_identity`,
  `discrete_reverse_i_projection_le`, `discrete_reverse_i_projection_eq_iff`.
- Subsection 3.3: `expFamilyMeasure_mem_momentSlice`, `i_projection_le`,
  `toReal_i_projection_le`, `i_projection_eq_iff`, `discrete_i_projection_le`,
  `discrete_i_projection_eq_iff`, `projection_duality_of_mem_momentSlice`.
- Subsection 3.4: `elbo_decomposition`, `elbo_le_logPartitionFn`, `elbo_eq_logPartitionFn_iff`,
  `isGreatest_elbo`, `isGreatest_elbo_of_mem_interior`.
- Subsection 3.5: `inv_mem_naturalParamSpace_of_bddAbove`, `kl_regularized_reward_le`,
  `kl_regularized_reward_eq_iff`, `isGreatest_kl_regularized_reward`.
- Subsection 3.6: `logPartitionFn_subgradient`, `convexOn_logPartitionFn_of_integrable`,
  `convexOn_interior_logPartitionFn`, `logPartitionFn_strict_subgradient_of_injective`,
  `strictConvexOn_logPartitionFn_of_injective`.
- Subsection 3.7: `fenchel_young_logPartitionFn`, `isGreatest_logPartitionDual`,
  `logPartitionDual_eq_toReal_klDiv`, `logPartitionDual_nonneg`,
  `logPartitionFn_add_logPartitionDual_eq_inner`.

## Source correspondence

- `exponential_families_identity.tex` (`arXiv:2604.28036v1`,
  Section 3 `\label{sec:algebraic}`, lines 188–494): Subsections 3.1–3.7 (`\label{eq:specialized}`,
  Figure `\ref{fig:projections}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_28036

/-! ### Subsection 3.1: Discrete Generalized Three-Point Identity -/

section DiscreteThreePoint

variable {Y : Type*} [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {d : ℕ}

/-- Discrete specialized within-family KL identity:
$\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2}) = A(\lambda_2) - A(\lambda_1) +
\langle \mu_{\lambda_1}, \lambda_1 - \lambda_2 \rangle$. -/
theorem discrete_toReal_klDiv_expFamily {a : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)} (hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ)
    (hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ)
    (hμ₁ : Integrable φ (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure) :
    (discreteKLDiv (discreteExpFamilyPMF a φ lam₁ hlam₁)
        (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal =
      logPartitionFn a.toMeasure φ lam₂ - logPartitionFn a.toMeasure φ lam₁ +
        inner ℝ (discreteMomentVec φ (discreteExpFamilyPMF a φ lam₁ hlam₁)) (lam₁ - lam₂) := by
  rw [discreteKLDiv_def, ← momentVec_toMeasure hμ₁]
  rw [toMeasure_discreteExpFamilyPMF] at hμ₁ ⊢
  rw [toMeasure_discreteExpFamilyPMF, ← expFamilyMoment_def]
  exact toReal_klDiv_expFamilyMeasure hlam₁ hlam₂ hμ₁

/-- Discrete generalized three-point identity for an arbitrary reference distribution $q$. -/
theorem discrete_generalized_three_point_identity {a q : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)} (hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ)
    (hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ)
    (hμ₁ : Integrable φ (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure)
    (hq : Integrable φ q.toMeasure)
    (hfin : discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≠ ⊤ ∨
      discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂) ≠ ⊤) :
    (discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal =
      (discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁)).toReal +
        (discreteKLDiv (discreteExpFamilyPMF a φ lam₁ hlam₁)
          (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal +
        inner ℝ (discreteMomentVec φ q -
          discreteMomentVec φ (discreteExpFamilyPMF a φ lam₁ hlam₁)) (lam₁ - lam₂) := by
  rw [discreteKLDiv_def, discreteKLDiv_def] at hfin
  rw [discreteKLDiv_def, discreteKLDiv_def, discreteKLDiv_def,
    ← momentVec_toMeasure hq, ← momentVec_toMeasure hμ₁]
  rw [toMeasure_discreteExpFamilyPMF] at hfin hμ₁ ⊢
  rw [toMeasure_discreteExpFamilyPMF] at hfin ⊢
  rw [← expFamilyMoment_def]
  exact generalized_three_point_identity hlam₁ hlam₂ hμ₁ hq hfin

end DiscreteThreePoint

/-! ### Subsection 3.2: Pythagorean Theorem and Reverse I-Projection -/

section Pythagoras

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- **Pythagorean theorem** (real-valued form): when
$\langle \mu_q - \mu_{\lambda_1}, \lambda_1 - \lambda_2 \rangle = 0$,
$\mathrm{KL}(q \,\|\, p_{\lambda_2}) = \mathrm{KL}(q \,\|\, p_{\lambda_1}) +
\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2})$. -/
theorem pythagorean_identity [NeZero a] {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ ∨
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤)
    (horth : inner ℝ (momentVec φ q - expFamilyMoment a φ lam₁) (lam₁ - lam₂) = 0) :
    (InformationTheory.klDiv q (expFamilyMeasure a φ lam₂)).toReal =
      (InformationTheory.klDiv q (expFamilyMeasure a φ lam₁)).toReal +
        (InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
          (expFamilyMeasure a φ lam₂)).toReal := by
  rw [generalized_three_point_identity hlam₁ hlam₂ hμ₁ hq hfin, horth, add_zero]

/-- **Pythagorean theorem** ($\mathbb{R}_{\ge 0}^\infty$ form). -/
theorem klDiv_expFamilyMeasure_eq_add_of_inner_eq_zero [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ ∨
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤)
    (horth : inner ℝ (momentVec φ q - expFamilyMoment a φ lam₁) (lam₁ - lam₂) = 0) :
    InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) =
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) +
        InformationTheory.klDiv (expFamilyMeasure a φ lam₁) (expFamilyMeasure a φ lam₂) := by
  have hfin₁ : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ :=
    hfin.elim id (klDiv_expFamilyMeasure_ne_top_iff hlam₁ hlam₂ hq).mpr
  have hfin₂ : InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤ :=
    (klDiv_expFamilyMeasure_ne_top_iff hlam₁ hlam₂ hq).mp hfin₁
  have hfin₁₂ := klDiv_expFamilyMeasure_ne_top hlam₁ hlam₂ hμ₁
  rw [← ENNReal.ofReal_toReal hfin₂, ← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₁₂,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    pythagorean_identity hlam₁ hlam₂ hμ₁ hq hfin horth]

/-- **Reverse I-projection optimality** ($\mathbb{R}_{\ge 0}^\infty$ form): if
$\mu_{\lambda_1} = \mu_q$, then $p_{\lambda_1}$ minimizes $\mathrm{KL}(q \,\|\, p_{\lambda_2})$
over all $\lambda_2 \in \Lambda$. -/
theorem reverse_i_projection_le [NeZero a] {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤)
    (hmom : expFamilyMoment a φ lam₁ = momentVec φ q) :
    InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≤
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) := by
  have horth : inner ℝ (momentVec φ q - expFamilyMoment a φ lam₁) (lam₁ - lam₂) = 0 := by
    rw [hmom, sub_self, inner_zero_left]
  rw [klDiv_expFamilyMeasure_eq_add_of_inner_eq_zero hlam₁ hlam₂ hμ₁ hq (Or.inl hfin) horth]
  exact le_self_add

/-- **Reverse I-projection optimality** (real-valued form). -/
theorem toReal_reverse_i_projection_le [NeZero a] {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤)
    (hmom : expFamilyMoment a φ lam₁ = momentVec φ q) :
    (InformationTheory.klDiv q (expFamilyMeasure a φ lam₁)).toReal ≤
      (InformationTheory.klDiv q (expFamilyMeasure a φ lam₂)).toReal := by
  have horth : inner ℝ (momentVec φ q - expFamilyMoment a φ lam₁) (lam₁ - lam₂) = 0 := by
    rw [hmom, sub_self, inner_zero_left]
  rw [pythagorean_identity hlam₁ hlam₂ hμ₁ hq (Or.inl hfin) horth]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- Real-valued uniqueness characterization for the reverse I-projection. -/
theorem toReal_reverse_i_projection_eq_iff [NeZero a] {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤)
    (hmom : expFamilyMoment a φ lam₁ = momentVec φ q) :
    (InformationTheory.klDiv q (expFamilyMeasure a φ lam₂)).toReal =
        (InformationTheory.klDiv q (expFamilyMeasure a φ lam₁)).toReal ↔
      expFamilyMeasure a φ lam₂ = expFamilyMeasure a φ lam₁ := by
  have horth : inner ℝ (momentVec φ q - expFamilyMoment a φ lam₁) (lam₁ - lam₂) = 0 := by
    rw [hmom, sub_self, inner_zero_left]
  have hp₁ : IsProbabilityMeasure (expFamilyMeasure a φ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam₁
  have hp₂ : IsProbabilityMeasure (expFamilyMeasure a φ lam₂) :=
    isProbabilityMeasure_expFamilyMeasure hlam₂
  have hfin₁₂ := klDiv_expFamilyMeasure_ne_top hlam₁ hlam₂ hμ₁
  rw [pythagorean_identity hlam₁ hlam₂ hμ₁ hq (Or.inl hfin) horth,
    add_eq_left, ENNReal.toReal_eq_zero_iff, or_iff_left hfin₁₂,
    InformationTheory.klDiv_eq_zero_iff, eq_comm]

/-- **Uniqueness of the reverse I-projection**: when $\mu_{\lambda_1} = \mu_q$, equality
$\mathrm{KL}(q \,\|\, p_{\lambda_2}) = \mathrm{KL}(q \,\|\, p_{\lambda_1})$ holds if and only if
$p_{\lambda_2} = p_{\lambda_1}$. -/
theorem reverse_i_projection_eq_iff [NeZero a] {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤)
    (hmom : expFamilyMoment a φ lam₁ = momentVec φ q) :
    InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) =
        InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ↔
      expFamilyMeasure a φ lam₂ = expFamilyMeasure a φ lam₁ :=
  ⟨fun h ↦ (toReal_reverse_i_projection_eq_iff hlam₁ hlam₂ hμ₁ hq hfin hmom).mp
      (congrArg ENNReal.toReal h),
    fun h ↦ h ▸ rfl⟩

end Pythagoras

section DiscretePythagoras

variable {Y : Type*} [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {d : ℕ}

/-- Discrete Pythagorean theorem for probability mass functions. -/
theorem discrete_pythagorean_identity {a q : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)} (hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ)
    (hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ)
    (hμ₁ : Integrable φ (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure)
    (hq : Integrable φ q.toMeasure)
    (hfin : discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≠ ⊤ ∨
      discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂) ≠ ⊤)
    (horth : inner ℝ (discreteMomentVec φ q -
      discreteMomentVec φ (discreteExpFamilyPMF a φ lam₁ hlam₁)) (lam₁ - lam₂) = 0) :
    (discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal =
      (discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁)).toReal +
        (discreteKLDiv (discreteExpFamilyPMF a φ lam₁ hlam₁)
          (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal := by
  rw [discrete_generalized_three_point_identity hlam₁ hlam₂ hμ₁ hq hfin, horth, add_zero]

/-- Discrete reverse I-projection inequality. -/
theorem discrete_reverse_i_projection_le {a q : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)} (hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ)
    (hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ)
    (hμ₁ : Integrable φ (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure)
    (hq : Integrable φ q.toMeasure)
    (hfin : discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≠ ⊤)
    (hmom : discreteMomentVec φ (discreteExpFamilyPMF a φ lam₁ hlam₁) = discreteMomentVec φ q) :
    discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≤
      discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂) := by
  simp only [discreteKLDiv_def, toMeasure_discreteExpFamilyPMF] at hfin ⊢
  rw [← momentVec_toMeasure hμ₁, ← momentVec_toMeasure hq, toMeasure_discreteExpFamilyPMF,
    ← expFamilyMoment_def] at hmom
  rw [toMeasure_discreteExpFamilyPMF] at hμ₁
  exact reverse_i_projection_le hlam₁ hlam₂ hμ₁ hq hfin hmom

/-- Discrete reverse I-projection uniqueness characterization. -/
theorem discrete_reverse_i_projection_eq_iff {a q : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)} (hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ)
    (hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ)
    (hμ₁ : Integrable φ (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure)
    (hq : Integrable φ q.toMeasure)
    (hfin : discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≠ ⊤)
    (hmom : discreteMomentVec φ (discreteExpFamilyPMF a φ lam₁ hlam₁) = discreteMomentVec φ q) :
    discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂) =
        discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ↔
      discreteExpFamilyPMF a φ lam₂ hlam₂ = discreteExpFamilyPMF a φ lam₁ hlam₁ := by
  simp only [discreteKLDiv_def, toMeasure_discreteExpFamilyPMF] at hfin ⊢
  rw [← PMF.toMeasure_inj, toMeasure_discreteExpFamilyPMF, toMeasure_discreteExpFamilyPMF]
  rw [← momentVec_toMeasure hμ₁, ← momentVec_toMeasure hq, toMeasure_discreteExpFamilyPMF,
    ← expFamilyMoment_def] at hmom
  rw [toMeasure_discreteExpFamilyPMF] at hμ₁
  exact reverse_i_projection_eq_iff hlam₁ hlam₂ hμ₁ hq hfin hmom

end DiscretePythagoras

/-! ### Subsection 3.3: I-Projection onto Moment Slices -/

section MaxEnt

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- When $\mu_\lambda = \mu$, $p_\lambda$ belongs to the moment slice $\mathcal{M}_\mu$. -/
theorem expFamilyMeasure_mem_momentSlice [NeZero a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) (hμ : Integrable φ (expFamilyMeasure a φ lam))
    {μ : EuclideanSpace ℝ (Fin d)} (hmom : expFamilyMoment a φ lam = μ) :
    expFamilyMeasure a φ lam ∈ momentSlice φ μ :=
  ⟨isProbabilityMeasure_expFamilyMeasure hlam, hμ, hmom⟩

private theorem toReal_klDiv_base_eq_add_of_mem_momentSlice [IsProbabilityMeasure a]
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    (hμ : Integrable φ (expFamilyMeasure a φ lam))
    {μ : EuclideanSpace ℝ (Fin d)} (hmom : expFamilyMoment a φ lam = μ)
    {q : Measure Y} (hq_mem : q ∈ momentSlice φ μ) (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    (InformationTheory.klDiv q a).toReal =
      (InformationTheory.klDiv q (expFamilyMeasure a φ lam)).toReal +
        (InformationTheory.klDiv (expFamilyMeasure a φ lam) a).toReal := by
  obtain ⟨_, hq_int, hq_mom⟩ := mem_momentSlice_iff.mp hq_mem
  have hfin₀ : InformationTheory.klDiv q (expFamilyMeasure a φ 0) ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using hfin
  have h3 := generalized_three_point_identity hlam (zero_mem_naturalParamSpace a φ) hμ hq_int
    (Or.inr hfin₀)
  simp only [expFamilyMeasure_zero, hq_mom, hmom, sub_self, inner_zero_left, add_zero] at h3
  exact h3

/-- **I-projection onto a moment slice** ($\mathbb{R}_{\ge 0}^\infty$ form): if
$\lambda \in \Lambda$ satisfies $\mu_\lambda = \mu$, then $p_\lambda$ minimizes
$\mathrm{KL}(q \,\|\, a)$ over all $q \in \mathcal{M}_\mu$. -/
theorem i_projection_le [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) (hμ : Integrable φ (expFamilyMeasure a φ lam))
    {μ : EuclideanSpace ℝ (Fin d)} (hmom : expFamilyMoment a φ lam = μ)
    {q : Measure Y} (hq_mem : q ∈ momentSlice φ μ) :
    InformationTheory.klDiv (expFamilyMeasure a φ lam) a ≤ InformationTheory.klDiv q a := by
  by_cases hfin : InformationTheory.klDiv q a = ⊤
  · simp [hfin]
  · have hfin_p : InformationTheory.klDiv (expFamilyMeasure a φ lam) a ≠ ⊤ := by
      simpa [expFamilyMeasure_zero] using
        klDiv_expFamilyMeasure_ne_top hlam (zero_mem_naturalParamSpace a φ) hμ
    rw [← ENNReal.ofReal_toReal hfin_p, ← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [toReal_klDiv_base_eq_add_of_mem_momentSlice hlam hμ hmom hq_mem hfin]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **I-projection onto a moment slice** (real-valued form). -/
theorem toReal_i_projection_le [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) (hμ : Integrable φ (expFamilyMeasure a φ lam))
    {μ : EuclideanSpace ℝ (Fin d)} (hmom : expFamilyMoment a φ lam = μ)
    {q : Measure Y} (hq_mem : q ∈ momentSlice φ μ) (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    (InformationTheory.klDiv (expFamilyMeasure a φ lam) a).toReal ≤
      (InformationTheory.klDiv q a).toReal := by
  rw [toReal_klDiv_base_eq_add_of_mem_momentSlice hlam hμ hmom hq_mem hfin]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **Uniqueness of the I-projection onto $\mathcal{M}_\mu$**: for $q \in \mathcal{M}_\mu$,
equality $\mathrm{KL}(q \,\|\, a) = \mathrm{KL}(p_\lambda \,\|\, a)$ holds if and only if
$q = p_\lambda$. -/
theorem i_projection_eq_iff [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) (hμ : Integrable φ (expFamilyMeasure a φ lam))
    {μ : EuclideanSpace ℝ (Fin d)} (hmom : expFamilyMoment a φ lam = μ)
    {q : Measure Y} (hq_mem : q ∈ momentSlice φ μ) :
    InformationTheory.klDiv q a = InformationTheory.klDiv (expFamilyMeasure a φ lam) a ↔
      q = expFamilyMeasure a φ lam := by
  refine ⟨fun heq ↦ ?_, fun hq ↦ hq ▸ rfl⟩
  have hfin_p : InformationTheory.klDiv (expFamilyMeasure a φ lam) a ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using
      klDiv_expFamilyMeasure_ne_top hlam (zero_mem_naturalParamSpace a φ) hμ
  have hfin_q : InformationTheory.klDiv q a ≠ ⊤ := heq ▸ hfin_p
  obtain ⟨_, hq_int, _⟩ := mem_momentSlice_iff.mp hq_mem
  have hp_prob : IsProbabilityMeasure (expFamilyMeasure a φ lam) :=
    isProbabilityMeasure_expFamilyMeasure hlam
  have hfin₀ : InformationTheory.klDiv q (expFamilyMeasure a φ 0) ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using hfin_q
  have hfin_qp : InformationTheory.klDiv q (expFamilyMeasure a φ lam) ≠ ⊤ :=
    (klDiv_expFamilyMeasure_ne_top_iff hlam (zero_mem_naturalParamSpace a φ) hq_int).mpr hfin₀
  have hsum := toReal_klDiv_base_eq_add_of_mem_momentSlice hlam hμ hmom hq_mem hfin_q
  rw [heq] at hsum
  have hzero : (InformationTheory.klDiv q (expFamilyMeasure a φ lam)).toReal = 0 := by linarith
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left hfin_qp, InformationTheory.klDiv_eq_zero_iff] at hzero
  exact hzero

/-- Projection duality (Figure `\ref{fig:projections}`): $p_\lambda \in \mathcal{M}_\mu$ is
simultaneously the I-projection of $a$ onto $\mathcal{M}_\mu$ and the reverse I-projection of
$q \in \mathcal{M}_\mu$ onto the exponential family. -/
theorem projection_duality_of_mem_momentSlice [IsProbabilityMeasure a]
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    (hμ : Integrable φ (expFamilyMeasure a φ lam))
    {μ : EuclideanSpace ℝ (Fin d)} (hmom : expFamilyMoment a φ lam = μ)
    {q : Measure Y} (hq_mem : q ∈ momentSlice φ μ) :
    expFamilyMeasure a φ lam ∈ momentSlice φ μ ∧
      InformationTheory.klDiv (expFamilyMeasure a φ lam) a ≤ InformationTheory.klDiv q a ∧
      (InformationTheory.klDiv q a ≠ ⊤ →
        ∀ lam' ∈ naturalParamSpace a φ,
          InformationTheory.klDiv q (expFamilyMeasure a φ lam) ≤
            InformationTheory.klDiv q (expFamilyMeasure a φ lam')) := by
  refine ⟨expFamilyMeasure_mem_momentSlice hlam hμ hmom,
    i_projection_le hlam hμ hmom hq_mem, fun hfin lam' hlam' ↦ ?_⟩
  obtain ⟨_, hq_int, hq_mom⟩ := mem_momentSlice_iff.mp hq_mem
  have hfin₀ : InformationTheory.klDiv q (expFamilyMeasure a φ 0) ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using hfin
  have hfin_qp : InformationTheory.klDiv q (expFamilyMeasure a φ lam) ≠ ⊤ :=
    (klDiv_expFamilyMeasure_ne_top_iff hlam (zero_mem_naturalParamSpace a φ) hq_int).mpr hfin₀
  exact reverse_i_projection_le hlam hlam' hμ hq_int hfin_qp (hmom.trans hq_mom.symm)

end MaxEnt

section DiscreteMaxEnt

variable {Y : Type*} [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {d : ℕ}

/-- Discrete I-projection inequality onto the discrete moment slice. -/
theorem discrete_i_projection_le {a : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a.toMeasure φ)
    (hμ : Integrable φ (discreteExpFamilyPMF a φ lam hlam).toMeasure)
    {μ : EuclideanSpace ℝ (Fin d)}
    (hmom : discreteMomentVec φ (discreteExpFamilyPMF a φ lam hlam) = μ)
    {q : PMF Y} (hq_mem : q ∈ discreteMomentSlice φ μ) :
    discreteKLDiv (discreteExpFamilyPMF a φ lam hlam) a ≤ discreteKLDiv q a := by
  simp only [discreteKLDiv_def, toMeasure_discreteExpFamilyPMF]
  rw [← momentVec_toMeasure hμ, toMeasure_discreteExpFamilyPMF, ← expFamilyMoment_def] at hmom
  rw [toMeasure_discreteExpFamilyPMF] at hμ
  obtain ⟨hq_int, hq_mom⟩ := mem_discreteMomentSlice_iff.mp hq_mem
  rw [← momentVec_toMeasure hq_int] at hq_mom
  exact i_projection_le hlam hμ hmom ⟨inferInstance, hq_int, hq_mom⟩

/-- Discrete I-projection uniqueness characterization. -/
theorem discrete_i_projection_eq_iff {a : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a.toMeasure φ)
    (hμ : Integrable φ (discreteExpFamilyPMF a φ lam hlam).toMeasure)
    {μ : EuclideanSpace ℝ (Fin d)}
    (hmom : discreteMomentVec φ (discreteExpFamilyPMF a φ lam hlam) = μ)
    {q : PMF Y} (hq_mem : q ∈ discreteMomentSlice φ μ) :
    discreteKLDiv q a = discreteKLDiv (discreteExpFamilyPMF a φ lam hlam) a ↔
      q = discreteExpFamilyPMF a φ lam hlam := by
  simp only [discreteKLDiv_def, toMeasure_discreteExpFamilyPMF]
  rw [← PMF.toMeasure_inj, toMeasure_discreteExpFamilyPMF]
  rw [← momentVec_toMeasure hμ, toMeasure_discreteExpFamilyPMF, ← expFamilyMoment_def] at hmom
  rw [toMeasure_discreteExpFamilyPMF] at hμ
  obtain ⟨hq_int, hq_mom⟩ := mem_discreteMomentSlice_iff.mp hq_mem
  rw [← momentVec_toMeasure hq_int] at hq_mom
  exact i_projection_eq_iff hlam hμ hmom ⟨inferInstance, hq_int, hq_mom⟩

end DiscreteMaxEnt

/-! ### Subsection 3.4: Gibbs Variational Principle (ELBO) -/

section ELBO

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- **ELBO decomposition**:
$A(\lambda) = \mathrm{ELBO}(q, \lambda) + \mathrm{KL}(q \,\|\, p_\lambda)$. -/
theorem elbo_decomposition [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) {q : Measure Y} [IsProbabilityMeasure q]
    (hq : Integrable φ q) (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    logPartitionFn a φ lam =
      elbo a φ q lam + (InformationTheory.klDiv q (expFamilyMeasure a φ lam)).toReal := by
  have h := toReal_klDiv_expFamilyMeasure_eq_add_sub hlam hq hfin
  rw [real_inner_comm] at h
  rw [elbo_def]
  linarith

/-- **Evidence lower bound**: $\mathrm{ELBO}(q, \lambda) \le A(\lambda)$. -/
theorem elbo_le_logPartitionFn [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) {q : Measure Y} [IsProbabilityMeasure q]
    (hq : Integrable φ q) (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    elbo a φ q lam ≤ logPartitionFn a φ lam := by
  rw [elbo_decomposition hlam hq hfin]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- **ELBO tightness characterization**: $\mathrm{ELBO}(q, \lambda) = A(\lambda)$ iff
$q = p_\lambda$. -/
theorem elbo_eq_logPartitionFn_iff [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) {q : Measure Y} [IsProbabilityMeasure q]
    (hq : Integrable φ q) (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    elbo a φ q lam = logPartitionFn a φ lam ↔ q = expFamilyMeasure a φ lam := by
  have hp : IsProbabilityMeasure (expFamilyMeasure a φ lam) :=
    isProbabilityMeasure_expFamilyMeasure hlam
  have hfin₀ : InformationTheory.klDiv q (expFamilyMeasure a φ 0) ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using hfin
  have hfin_qp : InformationTheory.klDiv q (expFamilyMeasure a φ lam) ≠ ⊤ :=
    (klDiv_expFamilyMeasure_ne_top_iff hlam (zero_mem_naturalParamSpace a φ) hq).mpr hfin₀
  rw [elbo_decomposition hlam hq hfin]
  have h0 : elbo a φ q lam = elbo a φ q lam +
      (InformationTheory.klDiv q (expFamilyMeasure a φ lam)).toReal ↔
      (InformationTheory.klDiv q (expFamilyMeasure a φ lam)).toReal = 0 := by
    constructor <;> intro h <;> linarith
  rw [h0, ENNReal.toReal_eq_zero_iff, or_iff_left hfin_qp, InformationTheory.klDiv_eq_zero_iff]

/-- **Gibbs variational principle**: when $\mu_\lambda$ exists, $A(\lambda)$ is the maximum of
$\mathrm{ELBO}(q, \lambda)$ over probability distributions $q$ with integrable $\phi$ and
$\mathrm{KL}(q \,\|\, a) < \infty$. -/
theorem isGreatest_elbo [IsProbabilityMeasure a] {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ) (hμ : Integrable φ (expFamilyMeasure a φ lam)) :
    IsGreatest
      ((fun q : Measure Y ↦ elbo a φ q lam) ''
        {q | IsProbabilityMeasure q ∧ Integrable φ q ∧ InformationTheory.klDiv q a ≠ ⊤})
      (logPartitionFn a φ lam) := by
  have hp : IsProbabilityMeasure (expFamilyMeasure a φ lam) :=
    isProbabilityMeasure_expFamilyMeasure hlam
  have hfin_p : InformationTheory.klDiv (expFamilyMeasure a φ lam) a ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using
      klDiv_expFamilyMeasure_ne_top hlam (zero_mem_naturalParamSpace a φ) hμ
  refine ⟨⟨expFamilyMeasure a φ lam, ⟨hp, hμ, hfin_p⟩,
    (elbo_eq_logPartitionFn_iff hlam hμ hfin_p).mpr rfl⟩, ?_⟩
  rintro _ ⟨q, ⟨_, hq_int, hfin_q⟩, rfl⟩
  exact elbo_le_logPartitionFn hlam hq_int hfin_q

/-- Unconditional Gibbs variational principle for $\lambda \in \mathrm{int}(\Lambda)$. -/
theorem isGreatest_elbo_of_mem_interior [IsProbabilityMeasure a]
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    IsGreatest
      ((fun q : Measure Y ↦ elbo a φ q lam) ''
        {q | IsProbabilityMeasure q ∧ Integrable φ q ∧ InformationTheory.klDiv q a ≠ ⊤})
      (logPartitionFn a φ lam) :=
  isGreatest_elbo (interior_subset hlam) (integrable_expFamilyMeasure_of_mem_interior hlam)

end ELBO

/-! ### Subsection 3.5: KL-Regularized Reward Maximization -/

section KLControl

variable {Y : Type*} [MeasurableSpace Y]

/-- When a measurable reward function $r : Y \to \mathbb{R}$ is bounded above on a finite measure
space and $\beta > 0$, $\beta^{-1}$ lies in the $1$-dimensional natural parameter space. -/
theorem inv_mem_naturalParamSpace_of_bddAbove {a : Measure Y} [IsFiniteMeasure a]
    {r : Y → ℝ} (hr : AEStronglyMeasurable r a) (hbdd : BddAbove (Set.range r))
    {β : ℝ} (hβ : 0 < β) :
    EuclideanSpace.single (0 : Fin 1) β⁻¹ ∈
      naturalParamSpace a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)) := by
  rw [mem_naturalParamSpace_iff]
  obtain ⟨M, hM⟩ := hbdd
  refine (integrable_const (Real.exp (β⁻¹ * M))).mono'
    ((hr.aemeasurable.const_mul β⁻¹).exp.aestronglyMeasurable.congr (ae_of_all _ fun y ↦ ?_))
    (ae_of_all _ fun y ↦ ?_)
  · simp [EuclideanSpace.inner_single_left]
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, ↓reduceIte,
      RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (hM ⟨y, rfl⟩) (inv_nonneg.mpr hβ.le)

private lemma integrable_single_zero {q : Measure Y} {r : Y → ℝ} (hq : Integrable r q) :
    Integrable (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)) q := by
  have heq : (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)) =
      fun y ↦ r y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext y i; fin_cases i; simp
  rw [heq]; exact hq.smul_const _

private lemma mul_elbo_reward_eq {a : Measure Y} (r : Y → ℝ) {β : ℝ} (hβ : 0 < β)
    {q : Measure Y} (hq : Integrable r q) :
    β * elbo a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)) q
        (EuclideanSpace.single (0 : Fin 1) β⁻¹) =
      (∫ y, r y ∂q) - β * (InformationTheory.klDiv q a).toReal := by
  rw [elbo_def, inner_momentVec (integrable_single_zero hq)]
  have hint_eq : (∫ y, inner ℝ (EuclideanSpace.single (0 : Fin 1) β⁻¹)
      (EuclideanSpace.single (0 : Fin 1) (r y)) ∂q) = β⁻¹ * ∫ y, r y ∂q := by
    have hfun : (fun y ↦ inner ℝ (EuclideanSpace.single (0 : Fin 1) β⁻¹)
        (EuclideanSpace.single (0 : Fin 1) (r y))) = fun y ↦ β⁻¹ * r y := by
      ext y; simp [EuclideanSpace.inner_single_left]
    rw [hfun, integral_const_mul]
  rw [hint_eq, mul_sub, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]

/-- **KL-regularized reward upper bound**: for $\beta > 0$ and $1/\beta \in \Lambda$,
$\mathbb{E}_q[r] - \beta\,\mathrm{KL}(q \,\|\, a) \le \beta A(1/\beta)$. -/
theorem kl_regularized_reward_le {a : Measure Y} [IsProbabilityMeasure a]
    {r : Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hlam : EuclideanSpace.single (0 : Fin 1) β⁻¹ ∈
      naturalParamSpace a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable r q)
    (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    (∫ y, r y ∂q) - β * (InformationTheory.klDiv q a).toReal ≤
      β * logPartitionFn a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y))
        (EuclideanSpace.single (0 : Fin 1) β⁻¹) := by
  rw [← mul_elbo_reward_eq r hβ hq]
  exact mul_le_mul_of_nonneg_left
    (elbo_le_logPartitionFn hlam (integrable_single_zero hq) hfin) hβ.le

/-- **Unique optimizer of KL-regularized reward maximization**: equality holds if and only if
$q = p_{1/\beta}$. -/
theorem kl_regularized_reward_eq_iff {a : Measure Y} [IsProbabilityMeasure a]
    {r : Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hlam : EuclideanSpace.single (0 : Fin 1) β⁻¹ ∈
      naturalParamSpace a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable r q)
    (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    ((∫ y, r y ∂q) - β * (InformationTheory.klDiv q a).toReal =
        β * logPartitionFn a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y))
          (EuclideanSpace.single (0 : Fin 1) β⁻¹)) ↔
      q = expFamilyMeasure a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y))
        (EuclideanSpace.single (0 : Fin 1) β⁻¹) := by
  rw [← mul_elbo_reward_eq r hβ hq, mul_eq_mul_left_iff, or_iff_left hβ.ne']
  exact elbo_eq_logPartitionFn_iff hlam (integrable_single_zero hq) hfin

/-- Variational maximum statement for KL-regularized reward maximization. -/
theorem isGreatest_kl_regularized_reward {a : Measure Y} [IsProbabilityMeasure a]
    {r : Y → ℝ} {β : ℝ} (hβ : 0 < β)
    (hlam : EuclideanSpace.single (0 : Fin 1) β⁻¹ ∈
      naturalParamSpace a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)))
    (hr_opt : Integrable r (expFamilyMeasure a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y))
      (EuclideanSpace.single (0 : Fin 1) β⁻¹))) :
    IsGreatest
      ((fun q : Measure Y ↦ (∫ y, r y ∂q) - β * (InformationTheory.klDiv q a).toReal) ''
        {q | IsProbabilityMeasure q ∧ Integrable r q ∧ InformationTheory.klDiv q a ≠ ⊤})
      (β * logPartitionFn a (fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y))
        (EuclideanSpace.single (0 : Fin 1) β⁻¹)) := by
  let φ₁ : Y → EuclideanSpace ℝ (Fin 1) := fun y ↦ EuclideanSpace.single (0 : Fin 1) (r y)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) β⁻¹
  have hp : IsProbabilityMeasure (expFamilyMeasure a φ₁ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam
  have hfin_p : InformationTheory.klDiv (expFamilyMeasure a φ₁ lam₁) a ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using
      klDiv_expFamilyMeasure_ne_top hlam (zero_mem_naturalParamSpace a φ₁)
        (integrable_single_zero hr_opt)
  refine ⟨⟨expFamilyMeasure a φ₁ lam₁, ⟨hp, hr_opt, hfin_p⟩,
    (kl_regularized_reward_eq_iff hβ hlam hr_opt hfin_p).mpr rfl⟩, ?_⟩
  rintro _ ⟨q, ⟨_, hq_int, hfin_q⟩, rfl⟩
  exact kl_regularized_reward_le hβ hlam hq_int hfin_q

end KLControl

/-! ### Subsection 3.6: Convexity of $A$ and the Supporting Hyperplane Property -/

section Convexity

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- **Supporting hyperplane inequality** for the log-partition function:
$A(\lambda_2) \ge A(\lambda_1) + \langle \mu_{\lambda_1}, \lambda_2 - \lambda_1 \rangle$. -/
theorem logPartitionFn_subgradient [NeZero a] {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁)) :
    logPartitionFn a φ lam₁ + inner ℝ (expFamilyMoment a φ lam₁) (lam₂ - lam₁) ≤
      logPartitionFn a φ lam₂ := by
  have hid := toReal_klDiv_expFamilyMeasure hlam₁ hlam₂ hμ₁
  have hnonneg : 0 ≤ (InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
      (expFamilyMeasure a φ lam₂)).toReal := ENNReal.toReal_nonneg
  have hneg : inner ℝ (expFamilyMoment a φ lam₁) (lam₁ - lam₂) =
      -inner ℝ (expFamilyMoment a φ lam₁) (lam₂ - lam₁) := by rw [← inner_neg_right, neg_sub]
  linarith

private lemma convex_combo_inner_zero (μ lam₁ lam₂ : EuclideanSpace ℝ (Fin d))
    {u v : ℝ} (huv : u + v = 1) :
    let lam := u • lam₁ + v • lam₂
    u * inner ℝ μ (lam₁ - lam) + v * inner ℝ μ (lam₂ - lam) = 0 := by
  intro lam
  have h1 : (u + v) • lam = lam := by rw [huv, one_smul]
  have hcombo : u • (lam₁ - lam) + v • (lam₂ - lam) = 0 := by
    calc u • (lam₁ - lam) + v • (lam₂ - lam)
        = (u • lam₁ + v • lam₂) - (u + v) • lam := by module
      _ = 0 := by rw [h1]; simp [lam]
  calc u * inner ℝ μ (lam₁ - lam) + v * inner ℝ μ (lam₂ - lam)
      = inner ℝ μ (u • (lam₁ - lam) + v • (lam₂ - lam)) := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
    _ = 0 := by rw [hcombo, inner_zero_right]

private theorem convexOn_logPartitionFn_on [NeZero a] {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Convex ℝ S) (hsub : S ⊆ naturalParamSpace a φ)
    (hint : ∀ lam ∈ S, Integrable φ (expFamilyMeasure a φ lam)) :
    ConvexOn ℝ S (logPartitionFn a φ) := by
  refine ⟨hS, fun lam₁ h₁ lam₂ h₂ u v hu hv huv ↦ ?_⟩
  let lam := u • lam₁ + v • lam₂
  have hlam_S : lam ∈ S := hS h₁ h₂ hu hv huv
  have hμ : Integrable φ (expFamilyMeasure a φ lam) := hint lam hlam_S
  have hm₁ := mul_le_mul_of_nonneg_left (logPartitionFn_subgradient (hsub hlam_S) (hsub h₁) hμ) hu
  have hm₂ := mul_le_mul_of_nonneg_left (logPartitionFn_subgradient (hsub hlam_S) (hsub h₂) hμ) hv
  have hlin := convex_combo_inner_zero (expFamilyMoment a φ lam) lam₁ lam₂ huv
  have hscale : (u + v) * logPartitionFn a φ lam = logPartitionFn a φ lam := by rw [huv, one_mul]
  simp only [smul_eq_mul]; linarith

/-- **Convexity of $A$ on $\Lambda$**: whenever $\mu_\lambda$ exists for every
$\lambda \in \Lambda$, the log-partition function $A$ is convex on $\Lambda$. -/
theorem convexOn_logPartitionFn_of_integrable [NeZero a]
    (hint : ∀ lam ∈ naturalParamSpace a φ, Integrable φ (expFamilyMeasure a φ lam)) :
    ConvexOn ℝ (naturalParamSpace a φ) (logPartitionFn a φ) :=
  convexOn_logPartitionFn_on (convex_naturalParamSpace a φ) Subset.rfl hint

/-- **Unconditional convexity of $A$ on $\mathrm{int}(\Lambda)$**. -/
theorem convexOn_interior_logPartitionFn [NeZero a] :
    ConvexOn ℝ (interior (naturalParamSpace a φ)) (logPartitionFn a φ) :=
  convexOn_logPartitionFn_on (convex_naturalParamSpace a φ).interior interior_subset
    fun _ h ↦ integrable_expFamilyMeasure_of_mem_interior h

/-- **Strict supporting hyperplane inequality** under injective parametrization. -/
theorem logPartitionFn_strict_subgradient_of_injective [NeZero a]
    (hinj : Set.InjOn (expFamilyMeasure a φ) (naturalParamSpace a φ))
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁)) (hne : lam₁ ≠ lam₂) :
    logPartitionFn a φ lam₁ + inner ℝ (expFamilyMoment a φ lam₁) (lam₂ - lam₁) <
      logPartitionFn a φ lam₂ := by
  have hid := toReal_klDiv_expFamilyMeasure hlam₁ hlam₂ hμ₁
  have hp₁ : IsProbabilityMeasure (expFamilyMeasure a φ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam₁
  have hp₂ : IsProbabilityMeasure (expFamilyMeasure a φ lam₂) :=
    isProbabilityMeasure_expFamilyMeasure hlam₂
  have hfin₁₂ := klDiv_expFamilyMeasure_ne_top hlam₁ hlam₂ hμ₁
  have hpos : 0 < (InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
      (expFamilyMeasure a φ lam₂)).toReal := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun hzero ↦ hne ?_
    rw [eq_comm, ENNReal.toReal_eq_zero_iff, or_iff_left hfin₁₂,
      InformationTheory.klDiv_eq_zero_iff] at hzero
    exact hinj hlam₁ hlam₂ hzero
  have hneg : inner ℝ (expFamilyMoment a φ lam₁) (lam₁ - lam₂) =
      -inner ℝ (expFamilyMoment a φ lam₁) (lam₂ - lam₁) := by rw [← inner_neg_right, neg_sub]
  linarith

private lemma convex_combo_ne_left {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)} (hne : lam₁ ≠ lam₂)
    {u v : ℝ} (hv : v ≠ 0) (huv : u + v = 1) : u • lam₁ + v • lam₂ ≠ lam₁ := by
  intro heq
  have h1 : lam₁ = (u + v) • lam₁ := by rw [huv, one_smul]
  have hdiff : (u • lam₁ + v • lam₂) - lam₁ = v • (lam₂ - lam₁) := by
    calc (u • lam₁ + v • lam₂) - lam₁ = (u • lam₁ + v • lam₂) - (u + v) • lam₁ := by rw [← h1]
      _ = v • (lam₂ - lam₁) := by module
  rw [heq, sub_self, eq_comm, smul_eq_zero, or_iff_right hv, sub_eq_zero] at hdiff
  exact hne hdiff.symm

/-- **Strict convexity of $A$ on $\Lambda$** under injective parametrization
(Remark `\ref{rem:strict}`). -/
theorem strictConvexOn_logPartitionFn_of_injective [NeZero a]
    (hinj : Set.InjOn (expFamilyMeasure a φ) (naturalParamSpace a φ))
    (hint : ∀ lam ∈ naturalParamSpace a φ, Integrable φ (expFamilyMeasure a φ lam)) :
    StrictConvexOn ℝ (naturalParamSpace a φ) (logPartitionFn a φ) := by
  refine ⟨convex_naturalParamSpace a φ, fun lam₁ h₁ lam₂ h₂ hne u v hu hv huv ↦ ?_⟩
  let lam := u • lam₁ + v • lam₂
  have hlam : lam ∈ naturalParamSpace a φ := convex_naturalParamSpace a φ h₁ h₂ hu.le hv.le huv
  have hμ : Integrable φ (expFamilyMeasure a φ lam) := hint lam hlam
  have hm₁ := mul_lt_mul_of_pos_left (logPartitionFn_strict_subgradient_of_injective hinj hlam h₁ hμ
    (convex_combo_ne_left hne hv.ne' huv)) hu
  have hm₂ := mul_lt_mul_of_pos_left (logPartitionFn_strict_subgradient_of_injective hinj hlam h₂ hμ
    (by simpa [lam, add_comm (u • lam₁)] using
      convex_combo_ne_left hne.symm hu.ne' (add_comm u v ▸ huv))) hv
  have hlin := convex_combo_inner_zero (expFamilyMoment a φ lam) lam₁ lam₂ huv
  have hscale : (u + v) * logPartitionFn a φ lam = logPartitionFn a φ lam := by rw [huv, one_mul]
  simp only [smul_eq_mul]; linarith

end Convexity

/-! ### Subsection 3.7: The Dual Function $A^*$ and Legendre Duality -/

section LegendreDuality

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

/-- **Legendre--Fenchel (Fenchel--Young) inequality**:
$\langle \lambda, \mu \rangle \le A(\lambda) + A^*(\mu)$ for all $\lambda \in \Lambda$ whenever the
dual objective is bounded above. -/
theorem fenchel_young_logPartitionFn {lam μ : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ naturalParamSpace a φ)
    (hbdd : BddAbove ((fun lam' ↦ inner ℝ lam' μ - logPartitionFn a φ lam') ''
      naturalParamSpace a φ)) :
    inner ℝ lam μ ≤ logPartitionFn a φ lam + logPartitionDual a φ μ := by
  have hle : inner ℝ lam μ - logPartitionFn a φ lam ≤ logPartitionDual a φ μ :=
    le_csSup hbdd ⟨lam, hlam, rfl⟩
  linarith

/-- **Identification of the Legendre dual $A^*(\mu)$**: if $\lambda \in \Lambda$ satisfies
$\mu_\lambda = \mu$, then the supremum in $A^*(\mu)$ is attained at $\lambda$ and equals
$\mathrm{KL}(p_\lambda \,\|\, a)$. -/
theorem isGreatest_logPartitionDual [IsProbabilityMeasure a]
    {lam μ : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    (hμ : Integrable φ (expFamilyMeasure a φ lam)) (hmom : expFamilyMoment a φ lam = μ) :
    IsGreatest
      ((fun lam' ↦ inner ℝ lam' μ - logPartitionFn a φ lam') '' naturalParamSpace a φ)
      (InformationTheory.klDiv (expFamilyMeasure a φ lam) a).toReal := by
  have hat_lam : inner ℝ lam μ - logPartitionFn a φ lam =
      (InformationTheory.klDiv (expFamilyMeasure a φ lam) a).toReal := by
    have h := toReal_klDiv_expFamilyMeasure hlam (zero_mem_naturalParamSpace a φ) hμ
    simp only [expFamilyMeasure_zero, logPartitionFn_zero, sub_zero, zero_sub, hmom] at h
    rw [real_inner_comm] at h
    linarith
  refine ⟨⟨lam, hlam, hat_lam⟩, ?_⟩
  rintro _ ⟨lam', hlam', rfl⟩
  dsimp only
  rw [← hat_lam, real_inner_comm μ lam', real_inner_comm μ lam]
  have hsub := logPartitionFn_subgradient hlam hlam' hμ
  rw [hmom, inner_sub_right] at hsub
  linarith

/-- Closed-form KL formula $A^*(\mu) = \mathrm{KL}(p_\lambda \,\|\, a)$ at a moment-matching
parameter $\lambda \in \Lambda$. -/
theorem logPartitionDual_eq_toReal_klDiv [IsProbabilityMeasure a]
    {lam μ : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    (hμ : Integrable φ (expFamilyMeasure a φ lam)) (hmom : expFamilyMoment a φ lam = μ) :
    logPartitionDual a φ μ =
      (InformationTheory.klDiv (expFamilyMeasure a φ lam) a).toReal :=
  (isGreatest_logPartitionDual hlam hμ hmom).csSup_eq

/-- Nonnegativity $A^*(\mu) \ge 0$ when $\mu = \mu_\lambda$ for some $\lambda \in \Lambda$. -/
theorem logPartitionDual_nonneg [IsProbabilityMeasure a]
    {lam μ : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    (hμ : Integrable φ (expFamilyMeasure a φ lam)) (hmom : expFamilyMoment a φ lam = μ) :
    0 ≤ logPartitionDual a φ μ := by
  rw [logPartitionDual_eq_toReal_klDiv hlam hμ hmom]
  exact ENNReal.toReal_nonneg

/-- **Legendre--Fenchel equality** at a matching pair $(\lambda, \mu)$ with $\mu_\lambda = \mu$:
$A(\lambda) + A^*(\mu) = \langle \lambda, \mu \rangle$. -/
theorem logPartitionFn_add_logPartitionDual_eq_inner [IsProbabilityMeasure a]
    {lam μ : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    (hμ : Integrable φ (expFamilyMeasure a φ lam)) (hmom : expFamilyMoment a φ lam = μ) :
    logPartitionFn a φ lam + logPartitionDual a φ μ = inner ℝ lam μ := by
  have hid := toReal_klDiv_expFamilyMeasure hlam (zero_mem_naturalParamSpace a φ) hμ
  simp only [expFamilyMeasure_zero, logPartitionFn_zero, sub_zero, zero_sub, hmom] at hid
  rw [logPartitionDual_eq_toReal_klDiv hlam hμ hmom, hid, real_inner_comm]
  ring

end LegendreDuality

end Papers.arxiv_2604_28036
