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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2604_28036.Defs

/-!
# The KL Difference Identity, Generalized Three-Point Identity, and Categorical Example

This module establishes the fundamental Kullback--Leibler difference identity for natural
exponential families on general measurable spaces and finite or countable spaces, together with
the exponential moment integrability property on the interior of the natural parameter space, the
specialized within-family KL formula, the generalized three-point identity for arbitrary reference
distributions, and the categorical/softmax specialization.

## Main declarations

- `Papers.arxiv_2604_28036.klDiv_expFamilyMeasure_ne_top_iff`: equivalence of finiteness of
  $\mathrm{KL}(q \,\|\, p_{\lambda_1})$ and $\mathrm{KL}(q \,\|\, p_{\lambda_2})$ when $\mu_q$
  exists.
- `Papers.arxiv_2604_28036.toReal_klDiv_expFamilyMeasure_sub`: the general KL difference identity
  $\mathrm{KL}(q \,\|\, p_{\lambda_2}) - \mathrm{KL}(q \,\|\, p_{\lambda_1}) = A(\lambda_2) -
  A(\lambda_1) + \langle \mu_q, \lambda_1 - \lambda_2 \rangle$.
- `Papers.arxiv_2604_28036.discrete_klDiv_expFamily_sub_of_countable`,
  `Papers.arxiv_2604_28036.discrete_klDiv_expFamily_sub_of_finite`: discrete countable and
  unconditional finite forms of the KL difference identity.
- `Papers.arxiv_2604_28036.integrable_expFamilyMeasure_of_mem_interior`: integrability of the
  sufficient statistic $\phi$ under $p_\lambda$ for $\lambda \in \mathrm{int}(\Lambda)$.
- `Papers.arxiv_2604_28036.toReal_klDiv_expFamilyMeasure`: specialized identity
  $\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2}) = A(\lambda_2) - A(\lambda_1) +
  \langle \mu_{\lambda_1}, \lambda_1 - \lambda_2 \rangle$.
- `Papers.arxiv_2604_28036.generalized_three_point_identity`: generalized three-point identity
  for an arbitrary distribution $q$.
- `Papers.arxiv_2604_28036.categorical_logPartitionFn`,
  `Papers.arxiv_2604_28036.categorical_expFamilyPMF`,
  `Papers.arxiv_2604_28036.categorical_kl_identity`,
  `Papers.arxiv_2604_28036.categorical_kl_eq_logSumExp_sub_sub_entropy`,
  `Papers.arxiv_2604_28036.categorical_max_entropy_le`,
  `Papers.arxiv_2604_28036.categorical_max_entropy_eq_iff`: categorical/softmax and
  maximum-entropy RL specialization.

## Source correspondence

- `exponential_families_identity.tex` (`arXiv:2604.28036v1`):
  - Section 2:
    `discrete_klDiv_expFamily_sub_of_countable`, `discrete_klDiv_expFamily_sub_of_finite`.
  - Section 2: `categorical_logPartitionFn`,
    `categorical_expFamilyPMF`, `categorical_momentVec`, `categorical_kl_identity`,
    `categorical_kl_eq_logSumExp_sub_sub_entropy`, `categorical_kl_uniform_eq`,
    `categorical_max_entropy_le`, `categorical_max_entropy_eq_iff`.
  - Subsection 2.1 (Extension to general measurable spaces):
    `klDiv_expFamilyMeasure_ne_top_iff`, `toReal_klDiv_expFamilyMeasure_sub`,
    `integrable_expFamilyMeasure_of_mem_interior`.
  - Section 3:
    `klDiv_expFamilyMeasure_ne_top`, `toReal_klDiv_expFamilyMeasure`,
    `generalized_three_point_identity`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_28036

section GeneralIdentity

variable {Y : Type*} [MeasurableSpace Y] {d : ℕ}
variable {a : Measure Y} {φ : Y → EuclideanSpace ℝ (Fin d)}

private lemma integrable_exp_sub_expFamilyMeasure
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ) :
    Integrable (fun y ↦ Real.exp (inner ℝ (lam₂ - lam₁) (φ y)))
      (expFamilyMeasure a φ lam₁) := by
  rw [expFamilyMeasure_def, integrable_tilted_iff (mem_naturalParamSpace_iff.mp hlam₁)]
  refine (mem_naturalParamSpace_iff.mp hlam₂).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← Real.exp_add]
  congr 1
  simp [inner_sub_left]

private lemma integral_exp_sub_expFamilyMeasure
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin d)) :
    (∫ y, Real.exp (inner ℝ (lam₂ - lam₁) (φ y)) ∂(expFamilyMeasure a φ lam₁)) =
      partitionFn a φ lam₂ / partitionFn a φ lam₁ := by
  rw [expFamilyMeasure_def, integral_tilted, ← partitionFn_def]
  have heq : (fun y ↦ (Real.exp (inner ℝ lam₁ (φ y)) / partitionFn a φ lam₁) •
      Real.exp (inner ℝ (lam₂ - lam₁) (φ y))) =
      fun y ↦ (partitionFn a φ lam₁)⁻¹ * Real.exp (inner ℝ lam₂ (φ y)) := by
    ext y
    rw [smul_eq_mul, div_eq_inv_mul, mul_assoc, ← Real.exp_add]
    congr 2
    simp [inner_sub_left]
  rw [heq, integral_const_mul, ← partitionFn_def, div_eq_inv_mul]

private lemma klDiv_expFamilyMeasure_imp_ne_top [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤) :
    InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤ := by
  rw [InformationTheory.klDiv_ne_top_iff] at hfin ⊢
  obtain ⟨hac₁, hllr₁⟩ := hfin
  refine ⟨hac₁.trans (expFamilyMeasure_absolutelyContinuous lam₁ hlam₂), ?_⟩
  rw [← expFamilyMeasure_tilted_sub hlam₁ lam₂]
  have hf_q : Integrable (fun y ↦ inner ℝ (lam₂ - lam₁) (φ y)) q :=
    (innerSL ℝ (lam₂ - lam₁)).integrable_comp hq
  have hexp_p₁ : Integrable (fun y ↦ Real.exp (inner ℝ (lam₂ - lam₁) (φ y)))
      (expFamilyMeasure a φ lam₁) :=
    integrable_exp_sub_expFamilyMeasure hlam₁ hlam₂
  let : IsProbabilityMeasure (expFamilyMeasure a φ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam₁
  exact integrable_llr_tilted_right hac₁ hf_q hllr₁ hexp_p₁

/-- Under the existence of $\mu_q$, finiteness of $\mathrm{KL}(q \,\|\, p_{\lambda_1})$ is
equivalent to finiteness of $\mathrm{KL}(q \,\|\, p_{\lambda_2})$ for any
$\lambda_1, \lambda_2 \in \Lambda$. -/
theorem klDiv_expFamilyMeasure_ne_top_iff [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q) :
    InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ ↔
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤ :=
  ⟨klDiv_expFamilyMeasure_imp_ne_top hlam₁ hlam₂ hq,
    klDiv_expFamilyMeasure_imp_ne_top hlam₂ hlam₁ hq⟩

/-- **KL difference identity** (general measurable space version): for $\lambda_1, \lambda_2 \in
\Lambda$ and a probability distribution $q$ with integrable sufficient statistic $\phi$, if at
least one of $\mathrm{KL}(q \,\|\, p_{\lambda_1})$ or $\mathrm{KL}(q \,\|\, p_{\lambda_2})$ is
finite, then both are finite and
$\mathrm{KL}(q \,\|\, p_{\lambda_2}) - \mathrm{KL}(q \,\|\, p_{\lambda_1}) = A(\lambda_2) -
A(\lambda_1) + \langle \mu_q, \lambda_1 - \lambda_2 \rangle$. -/
theorem toReal_klDiv_expFamilyMeasure_sub [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ ∨
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤) :
    (InformationTheory.klDiv q (expFamilyMeasure a φ lam₂)).toReal -
        (InformationTheory.klDiv q (expFamilyMeasure a φ lam₁)).toReal =
      logPartitionFn a φ lam₂ - logPartitionFn a φ lam₁ +
        inner ℝ (momentVec φ q) (lam₁ - lam₂) := by
  have hfin₁ : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ :=
    hfin.elim id (klDiv_expFamilyMeasure_ne_top_iff hlam₁ hlam₂ hq).mpr
  have hfin₂ : InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤ :=
    (klDiv_expFamilyMeasure_ne_top_iff hlam₁ hlam₂ hq).mp hfin₁
  obtain ⟨hac₁, hllr₁⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin₁
  obtain ⟨hac₂, hllr₂⟩ := InformationTheory.klDiv_ne_top_iff.mp hfin₂
  let : IsProbabilityMeasure (expFamilyMeasure a φ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam₁
  let : IsProbabilityMeasure (expFamilyMeasure a φ lam₂) :=
    isProbabilityMeasure_expFamilyMeasure hlam₂
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac₂ (by simp),
    InformationTheory.toReal_klDiv_of_measure_eq hac₁ (by simp)]
  have hf_q : Integrable (fun y ↦ inner ℝ (lam₂ - lam₁) (φ y)) q :=
    (innerSL ℝ (lam₂ - lam₁)).integrable_comp hq
  have hexp_p₁ : Integrable (fun y ↦ Real.exp (inner ℝ (lam₂ - lam₁) (φ y)))
      (expFamilyMeasure a φ lam₁) :=
    integrable_exp_sub_expFamilyMeasure hlam₁ hlam₂
  have hstep : ∫ y, llr q (expFamilyMeasure a φ lam₂) y ∂q =
      ∫ y, llr q (expFamilyMeasure a φ lam₁) y ∂q -
        ∫ y, inner ℝ (lam₂ - lam₁) (φ y) ∂q +
        Real.log (∫ y, Real.exp (inner ℝ (lam₂ - lam₁) (φ y))
          ∂(expFamilyMeasure a φ lam₁)) := by
    rw [← expFamilyMeasure_tilted_sub hlam₁ lam₂]
    exact integral_llr_tilted_right hac₁ hf_q hexp_p₁ hllr₁
  have hcomm : inner ℝ (lam₂ - lam₁) (momentVec φ q) =
      -inner ℝ (momentVec φ q) (lam₁ - lam₂) := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [hstep, integral_exp_sub_expFamilyMeasure lam₁ lam₂,
    Real.log_div (partitionFn_pos hlam₂).ne' (partitionFn_pos hlam₁).ne',
    ← logPartitionFn_def, ← logPartitionFn_def, ← inner_momentVec hq (lam₂ - lam₁), hcomm]
  ring

/-- Specialization of the KL difference identity at $\lambda_1 = 0$: if $\mathrm{KL}(q \,\|\, a)$
is finite and $\mu_q$ exists, then $\mathrm{KL}(q \,\|\, p_\lambda)$ is finite and
$\mathrm{KL}(q \,\|\, p_\lambda) = \mathrm{KL}(q \,\|\, a) + A(\lambda) -
\langle \mu_q, \lambda \rangle$. -/
theorem toReal_klDiv_expFamilyMeasure_eq_add_sub [IsProbabilityMeasure a]
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ naturalParamSpace a φ)
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q a ≠ ⊤) :
    (InformationTheory.klDiv q (expFamilyMeasure a φ lam)).toReal =
      (InformationTheory.klDiv q a).toReal + logPartitionFn a φ lam -
        inner ℝ (momentVec φ q) lam := by
  have hfin₀ : InformationTheory.klDiv q (expFamilyMeasure a φ 0) ≠ ⊤ := by
    simpa [expFamilyMeasure_zero] using hfin
  have hid := toReal_klDiv_expFamilyMeasure_sub (zero_mem_naturalParamSpace a φ) hlam hq
    (Or.inl hfin₀)
  simp only [expFamilyMeasure_zero, logPartitionFn_zero, sub_zero, zero_sub,
    inner_neg_right] at hid
  linarith

/-- **Specialized KL identity** within the exponential family: for $\lambda_1, \lambda_2 \in
\Lambda$ such that $\mu_{\lambda_1}$ exists, $\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2})$
is finite and equals $A(\lambda_2) - A(\lambda_1) + \langle \mu_{\lambda_1}, \lambda_1 -
\lambda_2 \rangle$. -/
theorem klDiv_expFamilyMeasure_ne_top [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁)) :
    InformationTheory.klDiv (expFamilyMeasure a φ lam₁) (expFamilyMeasure a φ lam₂) ≠ ⊤ := by
  let : IsProbabilityMeasure (expFamilyMeasure a φ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam₁
  refine (klDiv_expFamilyMeasure_ne_top_iff hlam₁ hlam₂ hμ₁).mp ?_
  simp

/-- Real-valued formula for the within-family KL divergence
$\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2})$. -/
theorem toReal_klDiv_expFamilyMeasure [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁)) :
    (InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
        (expFamilyMeasure a φ lam₂)).toReal =
      logPartitionFn a φ lam₂ - logPartitionFn a φ lam₁ +
        inner ℝ (expFamilyMoment a φ lam₁) (lam₁ - lam₂) := by
  let : IsProbabilityMeasure (expFamilyMeasure a φ lam₁) :=
    isProbabilityMeasure_expFamilyMeasure hlam₁
  have hfin₁ : InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
      (expFamilyMeasure a φ lam₁) ≠ ⊤ := by
    simp
  have hid := toReal_klDiv_expFamilyMeasure_sub hlam₁ hlam₂ hμ₁ (Or.inl hfin₁)
  simp only [InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero] at hid
  simpa only [expFamilyMoment_def] using hid

/-- **Generalized three-point identity**: for $\lambda_1, \lambda_2 \in \Lambda$ with
$\mu_{\lambda_1}$ existing and any distribution $q$ with $\mu_q$ existing and at least one of
$\mathrm{KL}(q \,\|\, p_{\lambda_1})$, $\mathrm{KL}(q \,\|\, p_{\lambda_2})$ finite,
$\mathrm{KL}(q \,\|\, p_{\lambda_2}) = \mathrm{KL}(q \,\|\, p_{\lambda_1}) +
\mathrm{KL}(p_{\lambda_1} \,\|\, p_{\lambda_2}) + \langle \mu_q - \mu_{\lambda_1},
\lambda_1 - \lambda_2 \rangle$. -/
theorem generalized_three_point_identity [NeZero a]
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a φ) (hlam₂ : lam₂ ∈ naturalParamSpace a φ)
    (hμ₁ : Integrable φ (expFamilyMeasure a φ lam₁))
    {q : Measure Y} [IsProbabilityMeasure q] (hq : Integrable φ q)
    (hfin : InformationTheory.klDiv q (expFamilyMeasure a φ lam₁) ≠ ⊤ ∨
      InformationTheory.klDiv q (expFamilyMeasure a φ lam₂) ≠ ⊤) :
    (InformationTheory.klDiv q (expFamilyMeasure a φ lam₂)).toReal =
      (InformationTheory.klDiv q (expFamilyMeasure a φ lam₁)).toReal +
        (InformationTheory.klDiv (expFamilyMeasure a φ lam₁)
          (expFamilyMeasure a φ lam₂)).toReal +
        inner ℝ (momentVec φ q - expFamilyMoment a φ lam₁) (lam₁ - lam₂) := by
  have h1 := toReal_klDiv_expFamilyMeasure_sub hlam₁ hlam₂ hq hfin
  have h2 := toReal_klDiv_expFamilyMeasure hlam₁ hlam₂ hμ₁
  rw [inner_sub_left]
  linarith

/-- Exponential moment integrability on $\mathrm{int}(\Lambda)$: for every
$\lambda \in \mathrm{interior}(\Lambda)$, the sufficient statistic $\phi$ is integrable under
$p_\lambda$. -/
theorem integrable_expFamilyMeasure_of_mem_interior
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ interior (naturalParamSpace a φ)) :
    Integrable φ (expFamilyMeasure a φ lam) := by
  have hlam_mem : lam ∈ naturalParamSpace a φ := interior_subset hlam
  rw [expFamilyMeasure_def, integrable_tilted_iff (mem_naturalParamSpace_iff.mp hlam_mem),
    integrable_iff_forall_coord]
  intro j
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hplus : Tendsto (fun t : ℝ ↦ lam + t • ej) (𝓝 0) (𝓝 lam) := by
    simpa using (tendsto_const_nhds (x := lam) (f := 𝓝 (0 : ℝ))).add
      ((tendsto_id (α := ℝ)).smul_const ej)
  have hminus : Tendsto (fun t : ℝ ↦ lam - t • ej) (𝓝 0) (𝓝 lam) := by
    simpa using (tendsto_const_nhds (x := lam) (f := 𝓝 (0 : ℝ))).sub
      ((tendsto_id (α := ℝ)).smul_const ej)
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      lam + t • ej ∈ naturalParamSpace a φ ∧ lam - t • ej ∈ naturalParamSpace a φ :=
    (Filter.Tendsto.eventually hplus (mem_interior_iff_mem_nhds.mp hlam)).and
      (Filter.Tendsto.eventually hminus (mem_interior_iff_mem_nhds.mp hlam))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  obtain ⟨hlam_plus, hlam_minus⟩ := hδ_ball ht_dist
  rw [mem_naturalParamSpace_iff] at hlam_plus hlam_minus
  have hdom : Integrable (fun y ↦ t⁻¹ * (Real.exp (inner ℝ (lam + t • ej) (φ y)) +
      Real.exp (inner ℝ (lam - t • ej) (φ y)))) a :=
    (hlam_plus.add hlam_minus).const_mul t⁻¹
  have haesm : AEStronglyMeasurable (fun y ↦ Real.exp (inner ℝ lam (φ y)) • φ y j) a := by
    have hcoord_meas : AEMeasurable (fun y ↦ φ y j) a := by
      by_cases hj : t = 0
      · exact absurd hj ht_pos.ne'
      · have hdiff : AEMeasurable (fun y ↦ inner ℝ (lam + t • ej) (φ y) -
            inner ℝ lam (φ y)) a :=
          AEMeasurable.sub
            (by simpa [Real.log_exp] using hlam_plus.aemeasurable.log)
            (by simpa [Real.log_exp] using (mem_naturalParamSpace_iff.mp hlam_mem).aemeasurable.log)
        have heq_coord : (fun y ↦ φ y j) = fun y ↦ t⁻¹ * (inner ℝ (lam + t • ej) (φ y) -
            inner ℝ lam (φ y)) := by
          ext y
          simp [ej, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
            inv_mul_cancel_left₀ ht_pos.ne']
        rw [heq_coord]
        exact hdiff.const_mul t⁻¹
    exact ((mem_naturalParamSpace_iff.mp hlam_mem).aemeasurable.smul
      hcoord_meas).aestronglyMeasurable
  refine hdom.mono' haesm (ae_of_all _ fun y ↦ ?_)
  simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have habs_le : |φ y j| ≤ t⁻¹ * (Real.exp (t * φ y j) + Real.exp (-(t * φ y j))) := by
    have h1 : t * φ y j ≤ Real.exp (t * φ y j) := le_trans (by linarith) (Real.add_one_le_exp _)
    have h2 : -(t * φ y j) ≤ Real.exp (-(t * φ y j)) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have habs : t * |φ y j| ≤ Real.exp (t * φ y j) + Real.exp (-(t * φ y j)) := by
      conv_lhs => rw [← abs_of_pos ht_pos]
      rw [← abs_mul]
      exact abs_le.mpr ⟨by linarith [Real.exp_pos (t * φ y j)],
        by linarith [Real.exp_pos (-(t * φ y j))]⟩
    calc |φ y j| = t⁻¹ * (t * |φ y j|) := by rw [inv_mul_cancel_left₀ ht_pos.ne']
      _ ≤ t⁻¹ * (Real.exp (t * φ y j) + Real.exp (-(t * φ y j))) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr ht_pos.le)
  have hexp_ident : Real.exp (inner ℝ lam (φ y)) *
      (Real.exp (t * φ y j) + Real.exp (-(t * φ y j))) =
      Real.exp (inner ℝ (lam + t • ej) (φ y)) + Real.exp (inner ℝ (lam - t • ej) (φ y)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    · simp [ej, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
    · simp [ej, sub_eq_add_neg, inner_add_left, inner_neg_left, inner_smul_left,
        EuclideanSpace.inner_single_left]
  calc Real.exp (inner ℝ lam (φ y)) * |φ y j|
    _ ≤ Real.exp (inner ℝ lam (φ y)) *
          (t⁻¹ * (Real.exp (t * φ y j) + Real.exp (-(t * φ y j)))) :=
        mul_le_mul_of_nonneg_left habs_le (Real.exp_nonneg _)
    _ = t⁻¹ * (Real.exp (inner ℝ lam (φ y)) *
          (Real.exp (t * φ y j) + Real.exp (-(t * φ y j)))) := by ring
    _ = t⁻¹ * (Real.exp (inner ℝ (lam + t • ej) (φ y)) +
          Real.exp (inner ℝ (lam - t • ej) (φ y))) := by rw [hexp_ident]

end GeneralIdentity

section DiscreteIdentity

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] {d : ℕ}

/-- **KL difference identity** (countably infinite discrete case): for a strictly positive base
distribution $a$, $\lambda_1, \lambda_2 \in \Lambda$, and a distribution $q$ with integrable
$\phi$, if at least one of $\mathrm{KL}(q \,\|\, p_{\lambda_1})$ or
$\mathrm{KL}(q \,\|\, p_{\lambda_2})$ is finite, both are finite and
$\mathrm{KL}(q \,\|\, p_{\lambda_2}) - \mathrm{KL}(q \,\|\, p_{\lambda_1}) = A(\lambda_2) -
A(\lambda_1) + \langle \mu_q, \lambda_1 - \lambda_2 \rangle$. -/
theorem discrete_klDiv_expFamily_sub_of_countable [Countable Y]
    {a q : PMF Y} {φ : Y → EuclideanSpace ℝ (Fin d)}
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin d)}
    (hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ)
    (hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ)
    (hq : Integrable φ q.toMeasure)
    (hfin : discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≠ ⊤ ∨
      discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂) ≠ ⊤) :
    (discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal -
        (discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁)).toReal =
      logPartitionFn a.toMeasure φ lam₂ - logPartitionFn a.toMeasure φ lam₁ +
        inner ℝ (discreteMomentVec φ q) (lam₁ - lam₂) := by
  rw [discreteKLDiv_def, discreteKLDiv_def, toMeasure_discreteExpFamilyPMF,
    toMeasure_discreteExpFamilyPMF] at hfin ⊢
  rw [← momentVec_toMeasure hq]
  exact toReal_klDiv_expFamilyMeasure_sub hlam₁ hlam₂ hq hfin

/-- **KL difference identity** (unconditional finite case): when $Y$ is finite and $a(y) > 0$
for all $y \in Y$, the KL difference identity holds unconditionally for every distribution $q$
and all $\lambda_1, \lambda_2 \in \mathbb{R}^d$. -/
theorem discrete_klDiv_expFamily_sub_of_finite [Finite Y]
    {a q : PMF Y} (ha : ∀ y, 0 < a y) (φ : Y → EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin d)) :
    let hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure φ := by
      rw [naturalParamSpace_eq_univ_of_finite]; exact Set.mem_univ _
    let hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure φ := by
      rw [naturalParamSpace_eq_univ_of_finite]; exact Set.mem_univ _
    (discreteKLDiv q (discreteExpFamilyPMF a φ lam₂ hlam₂)).toReal -
        (discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁)).toReal =
      logPartitionFn a.toMeasure φ lam₂ - logPartitionFn a.toMeasure φ lam₁ +
        inner ℝ (discreteMomentVec φ q) (lam₁ - lam₂) := by
  intro hlam₁ hlam₂
  have hfin₁ : discreteKLDiv q (discreteExpFamilyPMF a φ lam₁ hlam₁) ≠ ⊤ := by
    rw [discreteKLDiv_def, InformationTheory.klDiv_ne_top_iff]
    refine ⟨?_, Integrable.of_finite⟩
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
    have hq_zero : q.toMeasure s = 0 := by
      rw [q.toMeasure_apply hs, tsum_eq_zero_iff]
      intro y
      by_cases hy : y ∈ s
      · exfalso
        have hp_pos : 0 < discreteExpFamilyPMF a φ lam₁ hlam₁ y :=
          discreteExpFamilyPMF_pos ha φ lam₁ hlam₁ y
        have hle : (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure {y} ≤
            (discreteExpFamilyPMF a φ lam₁ hlam₁).toMeasure s :=
          measure_mono (Set.singleton_subset_iff.mpr hy)
        rw [hzero, nonpos_iff_eq_zero,
          PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y)] at hle
        exact hp_pos.ne' hle
      · simp [hy]
    exact hq_zero
  exact discrete_klDiv_expFamily_sub_of_countable hlam₁ hlam₂ Integrable.of_finite (Or.inl hfin₁)

end DiscreteIdentity

section CategoricalExample

variable {k : ℕ} [NeZero k]

/-- Standard basis sufficient statistic $\phi(y) = e_y \in \mathbb{R}^k$ for the categorical
distribution on $\mathrm{Fin}\ k$. -/
@[expose] noncomputable def categoricalStat (y : Fin k) : EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.single y (1 : ℝ)

omit [NeZero k] in
/-- Unfolding lemma for `categoricalStat`. -/
lemma categoricalStat_def (y : Fin k) :
    categoricalStat y = EuclideanSpace.single y (1 : ℝ) :=
  rfl

/-- Uniform categorical base distribution $a(y) = 1/k$ on $\mathrm{Fin}\ k$. -/
@[expose] noncomputable def categoricalBasePMF : PMF (Fin k) :=
  PMF.ofFintype (fun _ : Fin k ↦ ((k : ℝ≥0∞)⁻¹)) (by
    simp [Finset.card_univ, Fintype.card_fin, ENNReal.mul_inv_cancel, NeZero.ne k])

@[simp]
lemma categoricalBasePMF_apply (y : Fin k) :
    (categoricalBasePMF : PMF (Fin k)) y = ((k : ℝ≥0∞)⁻¹) :=
  PMF.ofFintype_apply _ y

private lemma toReal_rnDeriv_toMeasure {Y : Type*} [Countable Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {q p : PMF Y} (hac : q.toMeasure ≪ p.toMeasure)
    {y : Y} (hpy : 0 < p y) :
    (q.toMeasure.rnDeriv p.toMeasure y).toReal = (q y).toReal / (p y).toReal := by
  have hwd : (p.toMeasure.withDensity (q.toMeasure.rnDeriv p.toMeasure)) {y} = q.toMeasure {y} := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hac]
  rw [withDensity_apply _ (measurableSet_singleton y),
    lintegral_singleton, PMF.toMeasure_apply_singleton q y (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton p y (measurableSet_singleton y)] at hwd
  have hpy_ne_top : p y ≠ ⊤ := PMF.apply_ne_top p y
  have hrn_ne_top : q.toMeasure.rnDeriv p.toMeasure y ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_mul hpy.ne'] at hwd
    exact PMF.apply_ne_top q y hwd.symm
  have htoReal := congrArg ENNReal.toReal hwd
  rw [ENNReal.toReal_mul] at htoReal
  have hpy_pos : 0 < (p y).toReal := ENNReal.toReal_pos hpy.ne' hpy_ne_top
  exact eq_div_of_mul_eq hpy_pos.ne' htoReal

/-- For the uniform base distribution $a(y) = 1/k$ and standard basis statistic $\phi(y) = e_y$,
the log-partition function is $A(\lambda) = \mathrm{LSE}(\lambda) - \log k$. -/
theorem categorical_logPartitionFn (lam : EuclideanSpace ℝ (Fin k)) :
    logPartitionFn (categoricalBasePMF (k := k)).toMeasure categoricalStat lam =
      Finset.univ.logSumExp (fun y ↦ lam y) - Real.log k := by
  rw [logPartitionFn_def, partitionFn_toMeasure, discretePartitionFn_def, tsum_fintype,
    Finset.logSumExp_def]
  have hsum : ∑ y : Fin k, ((categoricalBasePMF (k := k)) y).toReal *
      Real.exp (inner ℝ lam (categoricalStat y)) =
      (∑ y : Fin k, Real.exp (lam y)) / (k : ℝ) := by
    simp only [categoricalStat_def, categoricalBasePMF_apply,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum, inv_mul_eq_div]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hnum_pos : 0 < ∑ y : Fin k, Real.exp (lam y) :=
    Finset.sum_pos (fun y _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [hsum, Real.log_div hnum_pos.ne' hk_pos.ne']

/-- For the categorical exponential family, $p_\lambda(y) = \mathrm{softmax}(\lambda)_y$. -/
theorem categorical_expFamilyPMF (lam : EuclideanSpace ℝ (Fin k))
    (hlam : lam ∈ naturalParamSpace (categoricalBasePMF (k := k)).toMeasure categoricalStat)
    (y : Fin k) :
    (discreteExpFamilyPMF (categoricalBasePMF (k := k)) categoricalStat lam hlam y).toReal =
      Finset.univ.softmax (fun j ↦ lam j) y := by
  rw [discreteExpFamilyPMF_apply, discretePartitionFn_def, tsum_fintype, Finset.softmax_def]
  simp only [categoricalStat_def, categoricalBasePMF_apply,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  have hk_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne k))
  rw [mul_div_mul_left _ _ hk_ne]

omit [NeZero k] in
/-- For any categorical distribution $q$ on $\mathrm{Fin}\ k$, the moment vector under
$\phi(y) = e_y$ equals the probability vector $(q(y))_{y \in \mathrm{Fin}\ k}$. -/
theorem categorical_momentVec (q : PMF (Fin k)) (y : Fin k) :
    discreteMomentVec categoricalStat q y = (q y).toReal := by
  rw [discreteMomentVec_def, tsum_fintype]
  simp [categoricalStat_def, Pi.single_apply]

/-- Categorical specialization of the KL difference identity:
$\mathrm{KL}(q \,\|\, p_{\lambda_2}) - \mathrm{KL}(q \,\|\, p_{\lambda_1}) =
\mathrm{LSE}(\lambda_2) - \mathrm{LSE}(\lambda_1) + \sum_{y=1}^k q_y (\lambda_{1,y} -
\lambda_{2,y})$. -/
theorem categorical_kl_identity (q : PMF (Fin k)) (lam₁ lam₂ : EuclideanSpace ℝ (Fin k)) :
    let a := categoricalBasePMF (k := k)
    let hlam₁ : lam₁ ∈ naturalParamSpace a.toMeasure categoricalStat := by
      rw [naturalParamSpace_eq_univ_of_finite]; exact Set.mem_univ _
    let hlam₂ : lam₂ ∈ naturalParamSpace a.toMeasure categoricalStat := by
      rw [naturalParamSpace_eq_univ_of_finite]; exact Set.mem_univ _
    (discreteKLDiv q (discreteExpFamilyPMF a categoricalStat lam₂ hlam₂)).toReal -
        (discreteKLDiv q (discreteExpFamilyPMF a categoricalStat lam₁ hlam₁)).toReal =
      Finset.univ.logSumExp (fun y ↦ lam₂ y) - Finset.univ.logSumExp (fun y ↦ lam₁ y) +
        ∑ y : Fin k, (q y).toReal * (lam₁ y - lam₂ y) := by
  intro a hlam₁ hlam₂
  have ha : ∀ y : Fin k, 0 < a y := by
    intro y
    simp [a]
  have hid := discrete_klDiv_expFamily_sub_of_finite ha categoricalStat lam₁ lam₂ (q := q)
  rw [hid, categorical_logPartitionFn lam₂, categorical_logPartitionFn lam₁]
  have hinner : inner ℝ (discreteMomentVec categoricalStat q) (lam₁ - lam₂) =
      ∑ y : Fin k, (q y).toReal * (lam₁ y - lam₂ y) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, categorical_momentVec q y]
    ring
  rw [hinner]
  ring

/-- Direct Shannon-entropy representation of categorical KL divergence:
$\mathrm{KL}(q \,\|\, p_\lambda) = \mathrm{LSE}(\lambda) - \sum_y q_y \lambda_y - H(q)$. -/
theorem categorical_kl_eq_logSumExp_sub_sub_entropy (q : PMF (Fin k))
    (lam : EuclideanSpace ℝ (Fin k)) :
    let a := categoricalBasePMF (k := k)
    let hlam : lam ∈ naturalParamSpace a.toMeasure categoricalStat := by
      rw [naturalParamSpace_eq_univ_of_finite]; exact Set.mem_univ _
    (discreteKLDiv q (discreteExpFamilyPMF a categoricalStat lam hlam)).toReal =
      Finset.univ.logSumExp (fun y ↦ lam y) - ∑ y : Fin k, (q y).toReal * lam y -
        shannonEntropy q := by
  intro a hlam
  let p := discreteExpFamilyPMF a categoricalStat lam hlam
  have hp_pos_enn : ∀ y : Fin k, 0 < p y := by
    intro y
    refine discreteExpFamilyPMF_pos (fun z ↦ ?_) categoricalStat lam hlam y
    simp [a]
  have hp_pos : ∀ y : Fin k, 0 < (p y).toReal := fun y ↦
    ENNReal.toReal_pos (hp_pos_enn y).ne' (PMF.apply_ne_top p y)
  have hac : q.toMeasure ≪ p.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff]
    intro y
    by_cases hy : y ∈ s
    · exfalso
      have hle : p.toMeasure {y} ≤ p.toMeasure s :=
        measure_mono (Set.singleton_subset_iff.mpr hy)
      rw [hzero, nonpos_iff_eq_zero,
        PMF.toMeasure_apply_singleton p y (measurableSet_singleton y)] at hle
      exact (hp_pos_enn y).ne' hle
    · simp [hy]
  rw [discreteKLDiv_def,
    InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    integral_countable Integrable.of_finite, shannonEntropy_def]
  have hsum : (∑' y : Fin k, q.toMeasure.real {y} • llr q.toMeasure p.toMeasure y) =
      ∑ y : Fin k, (q y).toReal * Real.log ((q y).toReal / (p y).toReal) := by
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton q y (measurableSet_singleton y),
      smul_eq_mul, llr_def]
    dsimp only
    rw [toReal_rnDeriv_toMeasure hac (hp_pos_enn y)]
  rw [hsum]
  have hterm : ∑ y : Fin k, (q y).toReal * Real.log ((q y).toReal / (p y).toReal) =
      ∑ y : Fin k, (q y).toReal * Real.log (q y).toReal -
        ∑ y : Fin k, (q y).toReal * (lam y - Finset.univ.logSumExp (fun j ↦ lam j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hqy : q y = 0
    · simp [hqy]
    · have hqy_pos : 0 < (q y).toReal :=
        ENNReal.toReal_pos hqy (PMF.apply_ne_top q y)
      rw [Real.log_div hqy_pos.ne' (hp_pos y).ne']
      have hpy_val : (p y).toReal = Finset.univ.softmax (fun j ↦ lam j) y :=
        categorical_expFamilyPMF lam hlam y
      rw [hpy_val, Finset.softmax_def,
        Real.log_div (Real.exp_pos _).ne'
          (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
        Real.log_exp, ← Finset.logSumExp_def]
      ring
  rw [hterm]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hq_sum : ∑ y : Fin k, (q y).toReal = 1 := by
    have h1 := congrArg ENNReal.toReal q.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top q y),
      ENNReal.toReal_one] at h1
    exact h1
  rw [hq_sum, one_mul]
  ring

/-- Relation between KL divergence from the uniform distribution on $\mathrm{Fin}\ k$ and
Shannon entropy: $\mathrm{KL}(q \,\|\, a) = \log k - H(q)$. -/
theorem categorical_kl_uniform_eq (q : PMF (Fin k)) :
    (discreteKLDiv q (categoricalBasePMF (k := k))).toReal = Real.log k - shannonEntropy q := by
  let a := categoricalBasePMF (k := k)
  let h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ naturalParamSpace a.toMeasure categoricalStat := by
    rw [naturalParamSpace_eq_univ_of_finite]; exact Set.mem_univ _
  have hp0 : discreteExpFamilyPMF a categoricalStat 0 h0 = a := by
    rw [← PMF.toMeasure_inj, toMeasure_discreteExpFamilyPMF, expFamilyMeasure_zero]
  have h := categorical_kl_eq_logSumExp_sub_sub_entropy q 0
  dsimp only at h
  rw [hp0] at h
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h
  rw [h, Finset.logSumExp_const Finset.univ_nonempty (0 : ℝ), zero_add, Finset.card_univ,
    Fintype.card_fin]

/-- Maximum-entropy / KL-regularized reward upper bound for categorical policies:
$\mathbb{E}_q[r] - \beta \mathrm{KL}(q \,\|\, a) = \mathbb{E}_q[r] + \beta H(q) - \beta \log k
\le \beta \mathrm{LSE}(r / \beta) - \beta \log k$ for $\beta > 0$. -/
theorem categorical_max_entropy_le (q : PMF (Fin k)) (r : Fin k → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∑ y : Fin k, (q y).toReal * r y) -
        β * (discreteKLDiv q (categoricalBasePMF (k := k))).toReal ≤
      β * Finset.univ.logSumExp (fun y ↦ r y / β) - β * Real.log k := by
  rw [categorical_kl_uniform_eq]
  have hq_simplex : (Finset.univ : Finset (Fin k)).IsSimplexWeightOn (fun y ↦ (q y).toReal) := by
    refine ⟨fun y _ ↦ ENNReal.toReal_nonneg, ?_⟩
    have h1 := congrArg ENNReal.toReal q.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top q y),
      ENNReal.toReal_one] at h1
    exact h1
  have hlse := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hq_simplex (fun y ↦ r y / β)
  rw [shannonEntropy_def]
  have hmul := mul_le_mul_of_nonneg_left hlse hβ.le
  have hsum_eq : ∑ y : Fin k, β * ((q y).toReal * (r y / β)) =
      ∑ y : Fin k, (q y).toReal * r y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp
  simp only [mul_sub, Finset.mul_sum, hsum_eq] at hmul
  rw [← Finset.mul_sum] at hmul
  linarith

/-- Equality characterization for categorical maximum-entropy / KL-regularized reward
maximization: equality holds if and only if $q(y) = \mathrm{softmax}(r / \beta)_y$. -/
theorem categorical_max_entropy_eq_iff (q : PMF (Fin k)) (r : Fin k → ℝ) {β : ℝ} (hβ : 0 < β) :
    ((∑ y : Fin k, (q y).toReal * r y) -
        β * (discreteKLDiv q (categoricalBasePMF (k := k))).toReal =
      β * Finset.univ.logSumExp (fun y ↦ r y / β) - β * Real.log k) ↔
      ∀ y : Fin k, (q y).toReal = Finset.univ.softmax (fun j ↦ r j / β) y := by
  rw [categorical_kl_uniform_eq, shannonEntropy_def]
  have hq_simplex : (Finset.univ : Finset (Fin k)).IsSimplexWeightOn (fun y ↦ (q y).toReal) := by
    refine ⟨fun y _ ↦ ENNReal.toReal_nonneg, ?_⟩
    have h1 := congrArg ENNReal.toReal q.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top q y),
      ENNReal.toReal_one] at h1
    exact h1
  have hsum_eq : ∑ y : Fin k, β * ((q y).toReal * (r y / β)) =
      ∑ y : Fin k, (q y).toReal * r y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp
  have hscaled : (∑ y : Fin k, (q y).toReal * r y) -
      β * (Real.log k - -(∑ y : Fin k, (q y).toReal * Real.log (q y).toReal)) -
      (β * Finset.univ.logSumExp (fun y ↦ r y / β) - β * Real.log k) =
      β * ((∑ y : Fin k, (q y).toReal * (r y / β) -
        ∑ y : Fin k, (q y).toReal * Real.log (q y).toReal) -
        Finset.univ.logSumExp (fun y ↦ r y / β)) := by
    simp only [mul_sub, mul_neg, Finset.mul_sum, hsum_eq]
    ring
  rw [← sub_eq_zero, hscaled, mul_eq_zero, or_iff_right hβ.ne', sub_eq_zero]
  simpa using Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hq_simplex (fun y ↦ r y / β)

end CategoricalExample

end Papers.arxiv_2604_28036
