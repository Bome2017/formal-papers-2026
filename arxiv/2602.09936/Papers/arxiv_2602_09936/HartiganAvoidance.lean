module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09936.Algorithms
public import Papers.arxiv_2602_09936.ChiBoundsAndDistances
public import Papers.arxiv_2602_09936.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Hartigan's Algorithm: Distance Laws and Avoidance of Incorrect Fixed Points

Formalizes the probabilistic analysis of Hartigan's 1-swap $k$-means algorithm under the
two-component isotropic Gaussian mixture model (`arXiv:2602.09936v1`, Section 3.3 and Appendix D):

- Exact scaled $\chi^2_d$ laws for Hartigan weighted squared distances to the current and
  alternative clusters (`\label{cor:distance_diffcluster}`,
  `\label{cor:distance_currentcluster}`), and the noise-cancellation expectation identity
  (`\label{eq:hartigan_diff_nosigma}`).
- Pointwise single-sample stagnation bound (`\label{thm:single_parition:single_sample_fixed}`) and
  fixed-point bound for a given partition (`\label{cor:single_parition:not_fixed}`).
- Uniform exponential fixed-point bound over all nonempty incorrect partitions for $n \ge 4$
  (`\label{cor:single_parition:not_fixed:bound}`) and union bound over all incorrect partitions
  (`\label{cor:all_partitions:not_fixed:bound:main}`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `hartiganEtaAlt`, `hartiganEtaCur`: Hartigan weighted distance scale parameters.
- `hasLaw_hartiganWeightedDistSq_other`, `hasLaw_hartiganWeightedDistSq_self`: scaled $\chi^2_d$
  distributional laws for $\Delta_H^2(x_i, C_{\overline{j}})$ and $\Delta_H^2(x_i, C_j)$.
- `integral_hartiganWeightedDistSq_self`, `integral_hartiganWeightedDistSq_other`,
  `integral_hartiganWeightedDistSq_sub_eq`: expectations and cancellation of $\sigma^2$.
- `hartiganRho`, `card_gt_one_and_purity_lt_one_of_le`, `hartigan_single_sample_prob_le`,
  `hartigan_fixedPoint_prob_le_of_purity`: single-sample and per-partition stagnation bounds.
- `hartiganUniformRho`, `hartigan_fixedPoint_prob_le_of_not_correct`,
  `hartigan_exists_incorrect_fixedPoint_prob_le`: uniform and union-bound fixed-point avoidance.

## Source correspondence (`main.tex`)

- `\label{cor:distance_diffcluster}`, `\label{eq:etaC2}`:
  `hartiganEtaAlt`, `hasLaw_hartiganWeightedDistSq_other`.
- `\label{cor:distance_currentcluster}`, `\label{eq:etaC1}`:
  `hartiganEtaCur`, `hasLaw_hartiganWeightedDistSq_self`.
- Observation `\label{eq:hartigan_diff_nosigma}`:
  `integral_hartiganWeightedDistSq_self`, `integral_hartiganWeightedDistSq_other`,
  `integral_hartiganWeightedDistSq_sub_eq`.
- `\label{thm:single_parition:single_sample_fixed}`,
  `\label{eq:single_parition:single_sample_fixed:rho}`:
  `hartiganRho`, `hartigan_single_sample_prob_le`.
- `\label{cor:single_parition:not_fixed}`: `hartigan_fixedPoint_prob_le_of_purity`.
- `\label{cor:single_parition:not_fixed:bound}`,
  `\label{eq:single_parition:not_fixed:bound:rhob}`:
  `hartiganUniformRho`, `hartigan_fixedPoint_prob_le_of_not_correct`.
- `\label{cor:all_partitions:not_fixed:bound:main}`:
  `hartigan_exists_incorrect_fixedPoint_prob_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2602_09936

/-! ### Hartigan Weighted Distance Scale Parameters and Laws -/

/-- Scale parameter $\eta_{C_{\overline{j}}} = 2 \tau^2 \frac{\overline{c}}{\overline{c} + 1}
(1 - R_{\overline{j}}^\ell)^2 + \sigma^2$ for $\Delta_H^2(x_i, C_{\overline{j}})$
(`\label{eq:etaC2}`). -/
def hartiganEtaAlt (τ σ : ℝ) (cBar RlBar : ℝ) : ℝ :=
  2 * τ ^ 2 * (cBar / (cBar + 1)) * (1 - RlBar) ^ 2 + σ ^ 2

/-- Unfolding lemma for `hartiganEtaAlt`. -/
lemma hartiganEtaAlt_def (τ σ : ℝ) (cBar RlBar : ℝ) :
    hartiganEtaAlt τ σ cBar RlBar =
      2 * τ ^ 2 * (cBar / (cBar + 1)) * (1 - RlBar) ^ 2 + σ ^ 2 := by rfl

/-- Scale parameter $\eta_{C_j} = 2 \tau^2 \frac{c}{c - 1} (1 - R_j^\ell)^2 + \sigma^2$
for $\Delta_H^2(x_i, C_j)$ (`\label{eq:etaC1}`). -/
def hartiganEtaCur (τ σ : ℝ) (c Rlj : ℝ) : ℝ :=
  2 * τ ^ 2 * (c / (c - 1)) * (1 - Rlj) ^ 2 + σ ^ 2

/-- Unfolding lemma for `hartiganEtaCur`. -/
lemma hartiganEtaCur_def (τ σ : ℝ) (c Rlj : ℝ) :
    hartiganEtaCur τ σ c Rlj =
      2 * τ ^ 2 * (c / (c - 1)) * (1 - Rlj) ^ 2 + σ ^ 2 := by rfl

lemma hartiganEtaAlt_nonneg {τ σ cBar RlBar : ℝ} (hcBar : 0 ≤ cBar) :
    0 ≤ hartiganEtaAlt τ σ cBar RlBar := by
  rw [hartiganEtaAlt_def]; positivity

lemma hartiganEtaCur_nonneg {τ σ c Rlj : ℝ} (hc : 1 < c) :
    0 ≤ hartiganEtaCur τ σ c Rlj := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hc0 : 0 ≤ c := by linarith
  rw [hartiganEtaCur_def]; positivity

private lemma scale_alphaAlt_eq_hartiganEtaAlt {τ σ cBar RlBar : ℝ} (hcBar : 0 < cBar) :
    (cBar / (cBar + 1)) * alphaAlt τ σ cBar RlBar = hartiganEtaAlt τ σ cBar RlBar := by
  have hc1 : cBar + 1 ≠ 0 := by linarith
  rw [alphaAlt_def, hartiganEtaAlt_def]
  field_simp [hcBar.ne', hc1]

private lemma scale_alphaCur_eq_hartiganEtaCur {τ σ c Rlj : ℝ} (hc : 1 < c) :
    (c / (c - 1)) * alphaCur τ σ c Rlj = hartiganEtaCur τ σ c Rlj := by
  have hc0 : c ≠ 0 := by linarith
  have hc1 : c - 1 ≠ 0 := by linarith
  rw [alphaCur_def, hartiganEtaCur_def]
  field_simp [hc0, hc1]

/-- Scaled $\chi^2_d$ law of Hartigan's weighted squared distance to the alternative cluster
(`\label{cor:distance_diffcluster}`, `\label{eq:dist:diff_cluster}`). -/
theorem hasLaw_hartiganWeightedDistSq_other {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) :
    HasLaw
      (fun ω ↦ hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
        (otherLabel (z i)))
      ((chiSquaredMeasure d).map
        (hartiganEtaAlt τ σ (cluster z (otherLabel (z i))).card
          (clusterPurity z zStar (otherLabel (z i)) (zStar i)) * ·)) P := by
  let cBar : ℝ := (cluster z (otherLabel (z i))).card
  let RlBar : ℝ := clusterPurity z zStar (otherLabel (z i)) (zStar i)
  have hcBar_pos : 0 < cBar := Nat.cast_pos.mpr (hz.card_pos (otherLabel (z i)))
  have hY := hasLaw_norm_sq_sub_clusterCentroid_alt h hz i
  have hcomp := (hasLaw_map (X := fun y : ℝ ↦ (cBar / (cBar + 1)) * y)
    (measurable_const_mul _).aemeasurable).fun_comp hY
  have hfun : (fun ω ↦ (cBar / (cBar + 1)) *
      ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2) =
      fun ω ↦ hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
        (otherLabel (z i)) := by
    funext ω
    dsimp only [cBar]
    exact (hartiganWeightedDistSq_other (fun k ↦ gmmSample μStar ξ zStar k ω) z i).symm
  have hcomp_fn : ((fun y : ℝ ↦ (cBar / (cBar + 1)) * y) ∘
      (alphaAlt τ σ cBar RlBar * ·)) = (hartiganEtaAlt τ σ cBar RlBar * ·) := by
    funext x
    simp only [Function.comp_apply]
    rw [← mul_assoc, scale_alphaAlt_eq_hartiganEtaAlt hcBar_pos]
  have hmap : ((chiSquaredMeasure d).map (alphaAlt τ σ cBar RlBar * ·)).map
      (fun y : ℝ ↦ (cBar / (cBar + 1)) * y) =
      (chiSquaredMeasure d).map (hartiganEtaAlt τ σ cBar RlBar * ·) := by
    rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _), hcomp_fn]
  rwa [hfun, hmap] at hcomp

/-- Scaled $\chi^2_d$ law of Hartigan's weighted squared distance to the current cluster
(`\label{cor:distance_currentcluster}`, `\label{eq:dist:current_cluster}`). -/
theorem hasLaw_hartiganWeightedDistSq_self {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hcard : 1 < (cluster z (z i)).card) :
    HasLaw
      (fun ω ↦ hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i))
      ((chiSquaredMeasure d).map
        (hartiganEtaCur τ σ (cluster z (z i)).card
          (clusterPurity z zStar (z i) (zStar i)) * ·)) P := by
  let c : ℝ := (cluster z (z i)).card
  let Rlj : ℝ := clusterPurity z zStar (z i) (zStar i)
  have hc : 1 < c := by dsimp only [c]; exact_mod_cast hcard
  have hY := hasLaw_norm_sq_sub_clusterCentroid_cur h hz i
  have hcomp := (hasLaw_map (X := fun y : ℝ ↦ (c / (c - 1)) * y)
    (measurable_const_mul _).aemeasurable).fun_comp hY
  have hfun : (fun ω ↦ (c / (c - 1)) *
      ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2) =
      fun ω ↦ hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) := by
    funext ω
    dsimp only [c]
    exact (hartiganWeightedDistSq_self (fun k ↦ gmmSample μStar ξ zStar k ω) z i).symm
  have hcomp_fn : ((fun y : ℝ ↦ (c / (c - 1)) * y) ∘ (alphaCur τ σ c Rlj * ·)) =
      (hartiganEtaCur τ σ c Rlj * ·) := by
    funext x
    simp only [Function.comp_apply]
    rw [← mul_assoc, scale_alphaCur_eq_hartiganEtaCur hc]
  have hmap : ((chiSquaredMeasure d).map (alphaCur τ σ c Rlj * ·)).map
      (fun y : ℝ ↦ (c / (c - 1)) * y) =
      (chiSquaredMeasure d).map (hartiganEtaCur τ σ c Rlj * ·) := by
    rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _), hcomp_fn]
  rwa [hfun, hmap] at hcomp

/-! ### Expectations and Cancellation of Noise Variance -/

private lemma integrable_id_chiSquaredMeasure (d : ℕ) :
    Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, chiSquaredMeasure_zero]
    exact integrable_dirac (by norm_num)
  · have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 := (integrable_rpow_chiSquaredMeasure_iff hdR 1).mpr (by linarith)
    simpa only [Real.rpow_one] using h1

private lemma integrable_of_hasLaw_scale_chiSquared {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {η : ℝ} {Y : Ω → ℝ}
    (hY : HasLaw Y ((chiSquaredMeasure d).map (η * ·)) P) :
    Integrable Y P := by
  have hint_mul : Integrable (fun x : ℝ ↦ η * x) (chiSquaredMeasure d) :=
    (integrable_id_chiSquaredMeasure d).const_mul η
  have hint_map : Integrable id ((chiSquaredMeasure d).map (η * ·)) :=
    (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr hint_mul
  rw [← hY.map_eq] at hint_map
  exact (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mp hint_map

private lemma integral_of_hasLaw_scale_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {η : ℝ} {Y : Ω → ℝ} (hY : HasLaw Y ((chiSquaredMeasure d).map (η * ·)) P) :
    ∫ ω, Y ω ∂P = (d : ℝ) * η := by
  calc ∫ ω, Y ω ∂P
      = ∫ x, x ∂(P.map Y) := (integral_map hY.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x, x ∂((chiSquaredMeasure d).map (η * ·)) := by rw [hY.map_eq]
    _ = ∫ x, η * x ∂(chiSquaredMeasure d) :=
        integral_map (by fun_prop) aestronglyMeasurable_id
    _ = η * ∫ x, x ∂(chiSquaredMeasure d) := integral_const_mul η _
    _ = η * (d : ℝ) := by rw [integral_id_chiSquaredMeasure (Nat.cast_nonneg d)]
    _ = (d : ℝ) * η := mul_comm η (d : ℝ)

/-- Expectation of Hartigan's weighted squared distance to the alternative cluster
(Observation `\label{eq:hartigan_diff_nosigma}`). -/
theorem integral_hartiganWeightedDistSq_other {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) :
    ∫ ω, hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (otherLabel (z i)) ∂P =
      (d : ℝ) * hartiganEtaAlt τ σ (cluster z (otherLabel (z i))).card
        (clusterPurity z zStar (otherLabel (z i)) (zStar i)) :=
  integral_of_hasLaw_scale_chiSquared (hasLaw_hartiganWeightedDistSq_other h hz i)

/-- Expectation of Hartigan's weighted squared distance to the current cluster
(Observation `\label{eq:hartigan_diff_nosigma}`). -/
theorem integral_hartiganWeightedDistSq_self {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hcard : 1 < (cluster z (z i)).card) :
    ∫ ω, hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) ∂P =
      (d : ℝ) * hartiganEtaCur τ σ (cluster z (z i)).card
        (clusterPurity z zStar (z i) (zStar i)) :=
  integral_of_hasLaw_scale_chiSquared (hasLaw_hartiganWeightedDistSq_self h hz i hcard)

/-- **Noise-level cancellation observation** (`\label{eq:hartigan_diff_nosigma}`): the expected
difference between Hartigan's weighted squared distances to the current and alternative clusters
is independent of the noise standard deviation $\sigma$. -/
theorem integral_hartiganWeightedDistSq_sub_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hcard : 1 < (cluster z (z i)).card) :
    ∫ ω, (hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) -
        hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (otherLabel (z i))) ∂P =
      2 * τ ^ 2 * (d : ℝ) *
        ((((cluster z (z i)).card : ℝ) / ((cluster z (z i)).card - 1)) *
            (1 - clusterPurity z zStar (z i) (zStar i)) ^ 2 -
          (((cluster z (otherLabel (z i))).card : ℝ) /
              ((cluster z (otherLabel (z i))).card + 1)) *
            (1 - clusterPurity z zStar (otherLabel (z i)) (zStar i)) ^ 2) := by
  have hint1 := integrable_of_hasLaw_scale_chiSquared
    (hasLaw_hartiganWeightedDistSq_self h hz i hcard)
  have hint2 := integrable_of_hasLaw_scale_chiSquared
    (hasLaw_hartiganWeightedDistSq_other h hz i)
  rw [integral_sub hint1 hint2, integral_hartiganWeightedDistSq_self h hz i hcard,
    integral_hartiganWeightedDistSq_other h hz i, hartiganEtaCur_def, hartiganEtaAlt_def]
  ring

/-! ### Single-Sample and Per-Partition Stagnation Bounds -/

/-- Decay base $\rho$ in `\label{thm:single_parition:single_sample_fixed}`
(`\label{eq:single_parition:single_sample_fixed:rho}`). -/
def hartiganRho (τ σ : ℝ) (c cBar : ℕ) (Rlj RljBar : ℝ) : ℝ :=
  1 - ((τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 -
          ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2)) /
      (τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 +
          ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2) + σ ^ 2)) ^ 2

/-- Unfolding lemma for `hartiganRho`. -/
lemma hartiganRho_def (τ σ : ℝ) (c cBar : ℕ) (Rlj RljBar : ℝ) :
    hartiganRho τ σ c cBar Rlj RljBar =
      1 - ((τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 -
              ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2)) /
          (τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 +
              ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2) + σ ^ 2)) ^ 2 := by
  rfl

/-- Under nonempty bipartitions `z` and `zStar`, if sample `i`'s current cluster purity does not
exceed the alternative cluster's purity (`R_j^\ell \le R_{\overline{j}}^\ell \le 1`), then
necessarily `R_j^\ell < 1` and `1 < |C_j|`. -/
lemma card_gt_one_and_purity_lt_one_of_le {n : ℕ} {z zStar : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) (hzStar : IsNonemptyBipartition zStar) {i : Fin n}
    (hRle : clusterPurity z zStar (z i) (zStar i) ≤
      clusterPurity z zStar (otherLabel (z i)) (zStar i))
    (hRbar : clusterPurity z zStar (otherLabel (z i)) (zStar i) ≤ 1) :
    clusterPurity z zStar (z i) (zStar i) < 1 ∧ 1 < (cluster z (z i)).card := by
  have hRlt : clusterPurity z zStar (z i) (zStar i) < 1 := by
    by_contra hnot
    push Not at hnot
    have hR1 : clusterPurity z zStar (z i) (zStar i) = 1 :=
      le_antisymm (clusterPurity_le_one z zStar (z i) (zStar i)) hnot
    have hRbar1 : clusterPurity z zStar (otherLabel (z i)) (zStar i) = 1 :=
      le_antisymm hRbar (hR1 ▸ hRle)
    have hdisj : Disjoint (cluster z (z i) ∩ cluster zStar (zStar i))
        (cluster z (otherLabel (z i)) ∩ cluster zStar (zStar i)) :=
      (cluster_disjoint_other z (z i)).mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion : (cluster z (z i) ∩ cluster zStar (zStar i)) ∪
        (cluster z (otherLabel (z i)) ∩ cluster zStar (zStar i)) = cluster zStar (zStar i) := by
      rw [← Finset.union_inter_distrib_right, cluster_union_other, Finset.univ_inter]
    have hcard_l : (cluster z (z i) ∩ cluster zStar (zStar i)).card +
        (cluster z (otherLabel (z i)) ∩ cluster zStar (zStar i)).card =
        (cluster zStar (zStar i)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hm1 := clusterPurity_mul_card (hz.nonempty (z i)) zStar (zStar i)
    have hm2 := clusterPurity_mul_card (hz.nonempty (otherLabel (z i))) zStar (zStar i)
    rw [hR1, one_mul] at hm1
    rw [hRbar1, one_mul] at hm2
    have h1 : (cluster z (z i) ∩ cluster zStar (zStar i)).card = (cluster z (z i)).card := by
      exact_mod_cast hm1.symm
    have h2 : (cluster z (otherLabel (z i)) ∩ cluster zStar (zStar i)).card =
        (cluster z (otherLabel (z i))).card := by
      exact_mod_cast hm2.symm
    have htot := card_cluster_add_other z (z i)
    have htotStar := card_cluster_add_other zStar (zStar i)
    have hposOther := hzStar.card_pos (otherLabel (zStar i))
    omega
  have hcard : 1 < (cluster z (z i)).card := by
    have hpos := hz.card_pos (z i)
    by_contra hle
    have heq1 : (cluster z (z i)).card = 1 := by omega
    have hge := inv_card_le_clusterPurity_of_mem (z := z) (zStar := zStar) (i := i) rfl rfl
    rw [heq1] at hge
    norm_num at hge
    linarith
  exact ⟨hRlt, hcard⟩

/-- Algebraic identification `hartiganRho = chiBoundRho hartiganEtaCur hartiganEtaAlt`. -/
lemma hartiganRho_eq_chiBoundRho (τ σ : ℝ) (c cBar : ℕ) (Rlj RljBar : ℝ) :
    hartiganRho τ σ c cBar Rlj RljBar =
      chiBoundRho (hartiganEtaCur τ σ c Rlj) (hartiganEtaAlt τ σ cBar RljBar) := by
  rw [hartiganRho_def, chiBoundRho_def, hartiganEtaCur_def, hartiganEtaAlt_def]
  congr 2
  have hnum : (2 * τ ^ 2 * ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 + σ ^ 2) -
        (2 * τ ^ 2 * ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 + σ ^ 2) =
      2 * (τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 -
        ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2)) := by ring
  have hden : (2 * τ ^ 2 * ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 + σ ^ 2) +
        (2 * τ ^ 2 * ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 + σ ^ 2) =
      2 * (τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 +
        ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2) + σ ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma hartiganEtaAlt_lt_hartiganEtaCur {τ σ : ℝ} {c cBar : ℕ} {Rlj RljBar : ℝ}
    (hτ : 0 < τ) (hc : 1 < c) (hRle : Rlj ≤ RljBar) (hRbar : RljBar ≤ 1) (hRlt : Rlj < 1) :
    hartiganEtaAlt τ σ cBar RljBar < hartiganEtaCur τ σ c Rlj := by
  have hcR : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hw_cur : 1 < (c : ℝ) / ((c : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hw_alt : (cBar : ℝ) / ((cBar : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h1m_pos : 0 < 1 - Rlj := sub_pos.mpr hRlt
  have h1m_sq_pos : 0 < (1 - Rlj) ^ 2 := sq_pos_of_pos h1m_pos
  have h1m_le : (1 - RljBar) ^ 2 ≤ (1 - Rlj) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hterm1 : ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 ≤ (1 - Rlj) ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hw_alt).trans h1m_le
  have hterm2 : (1 - Rlj) ^ 2 < ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 :=
    lt_mul_of_one_lt_left h1m_sq_pos hw_cur
  have hstrict : ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 <
      ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 :=
    hterm1.trans_lt hterm2
  rw [hartiganEtaAlt_def, hartiganEtaCur_def]
  have h2τ : 0 < 2 * τ ^ 2 := by positivity
  nlinarith

/-- Nonnegativity of `hartiganRho` when `1 < c`. -/
lemma hartiganRho_nonneg {τ σ : ℝ} {c cBar : ℕ} {Rlj RljBar : ℝ} (hc : 1 < c) :
    0 ≤ hartiganRho τ σ c cBar Rlj RljBar := by
  rw [hartiganRho_eq_chiBoundRho]
  exact chiBoundRho_nonneg (hartiganEtaCur_nonneg (by exact_mod_cast hc))
    (hartiganEtaAlt_nonneg (Nat.cast_nonneg cBar))

/-- Strict upper bound `hartiganRho < 1` under `0 < τ`, `1 < c`, and
`R_j^\ell \le R_{\overline{j}}^\ell \le 1` with `R_j^\ell < 1`. -/
lemma hartiganRho_lt_one {τ σ : ℝ} {c cBar : ℕ} {Rlj RljBar : ℝ}
    (hτ : 0 < τ) (hc : 1 < c) (hRle : Rlj ≤ RljBar) (hRbar : RljBar ≤ 1) (hRlt : Rlj < 1) :
    hartiganRho τ σ c cBar Rlj RljBar < 1 := by
  rw [hartiganRho_eq_chiBoundRho, chiBoundRho_def]
  have hlt := hartiganEtaAlt_lt_hartiganEtaCur (σ := σ) (cBar := cBar) hτ hc hRle hRbar hRlt
  have hb₂ : 0 ≤ hartiganEtaAlt τ σ cBar RljBar := hartiganEtaAlt_nonneg (Nat.cast_nonneg cBar)
  have hnum : 0 < hartiganEtaCur τ σ c Rlj - hartiganEtaAlt τ σ cBar RljBar := sub_pos.mpr hlt
  have hden : 0 < hartiganEtaCur τ σ c Rlj + hartiganEtaAlt τ σ cBar RljBar := by linarith
  linarith [sq_pos_of_pos (div_pos hnum hden)]

/-- Single-sample Hartigan stagnation bound (`\label{thm:single_parition:single_sample_fixed}`,
`\label{eq:prob_hartigan_distcurr_smaller}`): if sample `i`'s current cluster has purity
`R_j^\ell \le R_{\overline{j}}^\ell \le 1` (with `0 < R_j^\ell` automatic since
`i ∈ C_j \cap S^\star_\ell`), then the probability that `i` fails to prefer the alternative cluster
under Hartigan's weighted distance is at most `hartiganRho ^ (d / 4)`. -/
theorem hartigan_single_sample_prob_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hRle : clusterPurity z zStar (z i) (zStar i) ≤
      clusterPurity z zStar (otherLabel (z i)) (zStar i))
    (hRbar : clusterPurity z zStar (otherLabel (z i)) (zStar i) ≤ 1) :
    P.real {ω | hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) ≤
        hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (otherLabel (z i))} ≤
      (hartiganRho τ σ (cluster z (z i)).card (cluster z (otherLabel (z i))).card
        (clusterPurity z zStar (z i) (zStar i))
        (clusterPurity z zStar (otherLabel (z i)) (zStar i))) ^ ((d : ℝ) / 4) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨hRlt, hcard⟩ := card_gt_one_and_purity_lt_one_of_le hz h.nonempty_zStar hRle hRbar
  set b₁ : ℝ := hartiganEtaCur τ σ (cluster z (z i)).card (clusterPurity z zStar (z i) (zStar i))
  set b₂ : ℝ := hartiganEtaAlt τ σ (cluster z (otherLabel (z i))).card
    (clusterPurity z zStar (otherLabel (z i)) (zStar i))
  have hb₂_nonneg : 0 ≤ b₂ := hartiganEtaAlt_nonneg (Nat.cast_nonneg _)
  have hlt : b₂ < b₁ := hartiganEtaAlt_lt_hartiganEtaCur h.tau_pos hcard hRle hRbar hRlt
  have hY₁ := hasLaw_hartiganWeightedDistSq_self h hz i hcard
  have hY₂ := hasLaw_hartiganWeightedDistSq_other h hz i
  rcases hb₂_nonneg.eq_or_lt' with hb₂_zero | hb₂_pos
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
      exact measureReal_le_one
    · have _ : IsProbabilityMeasure (chiSquaredMeasure (d : ℝ)) :=
        isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
      have hmap0 : (chiSquaredMeasure d).map (b₂ * ·) = Measure.dirac 0 := by
        rw [hb₂_zero]; simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
      have hY₂_ae : (fun ω ↦ hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
          (otherLabel (z i))) =ᵐ[P] fun _ ↦ 0 :=
        (hmap0 ▸ hY₂).ae_eq_of_dirac
      have hb₁_pos : 0 < b₁ := hb₂_zero ▸ hlt
      have hY₁_pos : ∀ᵐ ω ∂P,
          0 < hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) := by
        rw [ae_iff]
        have hset : {ω | ¬ (0 < hartiganWeightedDistSq
            (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i))} =
            (fun ω ↦ hartiganWeightedDistSq
              (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i)) ⁻¹' Set.Iic 0 := by
          ext ω; simp [not_lt]
        rw [hset, ← Measure.map_apply_of_aemeasurable hY₁.aemeasurable measurableSet_Iic,
          hY₁.map_eq, Measure.map_apply (measurable_const_mul _) measurableSet_Iic]
        have hpre : (b₁ * ·) ⁻¹' Set.Iic (0 : ℝ) = {x : ℝ | ¬ (0 < x)} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, not_lt]
          exact ⟨fun hx ↦ by nlinarith, fun hx ↦ by nlinarith⟩
        rw [hpre]
        exact ae_iff.mp (ae_pos_chiSquaredMeasure (Nat.cast_pos.mpr hd))
      have hset_not : {ω | hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
            (z i) ≤ hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
            (otherLabel (z i))} =
          {ω | ¬ (hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
              (otherLabel (z i)) <
            hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i))} := by
        ext ω; simp only [Set.mem_ofPred_eq, not_lt]
      have hnull : P {ω | hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) ≤
          hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
            (otherLabel (z i))} = 0 := by
        rw [hset_not, ← ae_iff]
        filter_upwards [hY₁_pos, hY₂_ae] with ω h1 h2
        rw [h2]; exact h1
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact Real.rpow_nonneg (hartiganRho_nonneg hcard) _
  · have htail := chiSquared_diff_tail_bound hb₂_pos hlt 0 hY₁ hY₂
    have hset : {ω | hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) ≤
        hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (otherLabel (z i))} =
        {ω | hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) -
          hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i
            (otherLabel (z i)) ≤ 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, sub_nonpos]
    rw [hset, hartiganRho_eq_chiBoundRho]
    simpa only [zero_mul, zero_div, Real.exp_zero, one_mul] using htail

/-- Per-partition Hartigan fixed-point bound (`\label{cor:single_parition:not_fixed}`,
`\label{eq:single_parition:not_fixed:bound}`): under `R_j^\ell \le R_{\overline{j}}^\ell \le 1`
(with `0 < R_j^\ell` automatic from `i ∈ C_j \cap S^\star_\ell`), the probability that `z` is a
Hartigan fixed point is at most `hartiganRho ^ (d / 4)`. -/
theorem hartigan_fixedPoint_prob_le_of_purity {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hRle : clusterPurity z zStar (z i) (zStar i) ≤
      clusterPurity z zStar (otherLabel (z i)) (zStar i))
    (hRbar : clusterPurity z zStar (otherLabel (z i)) (zStar i) ≤ 1) :
    P.real {ω | IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (hartiganRho τ σ (cluster z (z i)).card (cluster z (otherLabel (z i))).card
        (clusterPurity z zStar (z i) (zStar i))
        (clusterPurity z zStar (otherLabel (z i)) (zStar i))) ^ ((d : ℝ) / 4) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  obtain ⟨_, hcard⟩ := card_gt_one_and_purity_lt_one_of_le hz h.nonempty_zStar hRle hRbar
  have hsub : {ω | IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ⊆
      {ω | hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (z i) ≤
        hartiganWeightedDistSq (fun k ↦ gmmSample μStar ξ zStar k ω) z i (otherLabel (z i))} := by
    intro ω hfp
    rw [Set.mem_ofPred_eq, isHartiganFixedPoint_iff] at hfp
    exact hfp i hcard
  exact (measureReal_mono hsub).trans (hartigan_single_sample_prob_le h hz i hRle hRbar)

/-! ### Uniform Fixed-Point Bound and Union Bound over Incorrect Partitions -/

/-- Uniform Hartigan decay base
$\rho_h = 1 - \bigl(4 \tau^2 (R^\star)^2 n^{-1} / (3 \tau^2 + \sigma^2)\bigr)^2$
(`\label{eq:single_parition:not_fixed:bound:rhob}`). -/
def hartiganUniformRho (τ σ : ℝ) (Rstar : ℝ) (n : ℕ) : ℝ :=
  1 - (4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2)) ^ 2

/-- Unfolding lemma for `hartiganUniformRho`. -/
lemma hartiganUniformRho_def (τ σ : ℝ) (Rstar : ℝ) (n : ℕ) :
    hartiganUniformRho τ σ Rstar n =
      1 - (4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2)) ^ 2 := by rfl

/-- Nonnegativity of `hartiganUniformRho` for `4 ≤ n` and `0 ≤ Rstar ≤ 1 / 2`. -/
lemma hartiganUniformRho_nonneg {τ σ Rstar : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (hRnonneg : 0 ≤ Rstar) (hRhalf : Rstar ≤ 1 / 2) :
    0 ≤ hartiganUniformRho τ σ Rstar n := by
  rw [hartiganUniformRho_def]
  rcases eq_or_lt_of_le (show 0 ≤ 3 * τ ^ 2 + σ ^ 2 by positivity) with hden0 | hden_pos
  · rw [← hden0, div_zero]; norm_num
  · have hq_nonneg : 0 ≤ 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) := by positivity
    have hRsq : 4 * Rstar ^ 2 ≤ 1 := by nlinarith
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv : (n : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by linarith)]; linarith
    have hnum_le : 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ ≤ 3 * τ ^ 2 + σ ^ 2 := by
      have h1 : 4 * τ ^ 2 * Rstar ^ 2 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
      have h2 : 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ ≤ 4 * τ ^ 2 * Rstar ^ 2 :=
        mul_le_of_le_one_right (by positivity) hinv
      nlinarith [sq_nonneg τ, sq_nonneg σ]
    have hq_le : 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) ≤ 1 :=
      (div_le_one hden_pos).mpr hnum_le
    nlinarith

/-- Strict upper bound `hartiganUniformRho < 1` for `4 ≤ n`, `0 < τ`, and `0 < Rstar`. -/
lemma hartiganUniformRho_lt_one {τ σ Rstar : ℝ} {n : ℕ}
    (hn : 4 ≤ n) (hτ : 0 < τ) (hRpos : 0 < Rstar) :
    hartiganUniformRho τ σ Rstar n < 1 := by
  rw [hartiganUniformRho_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq_pos : 0 < 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) := by positivity
  linarith [sq_pos_of_pos hq_pos]

private lemma hartiganRho_le_hartiganUniformRho {τ σ Rlj Rl RljBar Rstar : ℝ} {c cBar n : ℕ}
    (hτ : 0 < τ) (hc : 1 < c) (hsum : c + cBar = n)
    (hRpos : 0 < Rlj) (hRleR : Rlj ≤ Rl) (hRleRbar : Rl ≤ RljBar) (hRbar : RljBar ≤ 1)
    (hRstar_nonneg : 0 ≤ Rstar) (hRstar_le : Rstar ≤ 1 - Rl) :
    hartiganRho τ σ c cBar Rlj RljBar ≤ hartiganUniformRho τ σ Rstar n := by
  have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  have hcBar1_pos : (0 : ℝ) < (cBar : ℝ) + 1 := by positivity
  have hsumR : (c : ℝ) + (cBar : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) cBar]
  set N : ℝ := τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 -
    ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2)
  set D : ℝ := τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 +
    ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2) + σ ^ 2
  have hD_le : D ≤ 3 * τ ^ 2 + σ ^ 2 := by
    have hw_cur : (c : ℝ) / ((c : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hc1_pos]; linarith
    have hw_alt : (cBar : ℝ) / ((cBar : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hcBar1_pos]; linarith
    have hsq1 : (1 - Rlj) ^ 2 ≤ 1 := by nlinarith
    have hsq2 : (1 - RljBar) ^ 2 ≤ 1 := by nlinarith
    have hterm1 : ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 ≤ 2 := by
      have : ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 ≤ ((c : ℝ) / ((c : ℝ) - 1)) * 1 :=
        mul_le_mul_of_nonneg_left hsq1 (by positivity)
      linarith
    have hterm2 : ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 ≤ 1 := by
      have : ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 ≤
          ((cBar : ℝ) / ((cBar : ℝ) + 1)) * 1 :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
      linarith
    dsimp only [D]
    nlinarith [sq_nonneg τ]
  have hN_ge : 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ ≤ N := by
    have hsq_cur : (1 - Rl) ^ 2 ≤ (1 - Rlj) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hsq_alt : (1 - RljBar) ^ 2 ≤ (1 - Rl) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hdiff_ge :
        ((c : ℝ) / ((c : ℝ) - 1) - (cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - Rl) ^ 2 ≤
          ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 -
            ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 := by
      have h1 : ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rl) ^ 2 ≤
          ((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_cur (by positivity)
      have h2 : ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2 ≤
          ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - Rl) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_alt (by positivity)
      linarith
    have hfrac_eq : (c : ℝ) / ((c : ℝ) - 1) - (cBar : ℝ) / ((cBar : ℝ) + 1) =
        (n : ℝ) / (((c : ℝ) - 1) * ((cBar : ℝ) + 1)) := by
      field_simp [hc1_pos.ne', hcBar1_pos.ne']
      linarith
    have hprod_le : 4 * (((c : ℝ) - 1) * ((cBar : ℝ) + 1)) ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (((c : ℝ) - 1) - ((cBar : ℝ) + 1))]
    have hfrac_ge : 4 * (n : ℝ)⁻¹ ≤ (n : ℝ) / (((c : ℝ) - 1) * ((cBar : ℝ) + 1)) := by
      rw [show 4 * (n : ℝ)⁻¹ = 4 / (n : ℝ) by ring,
        div_le_div_iff₀ hn_pos (mul_pos hc1_pos hcBar1_pos)]
      nlinarith
    have hRstar_sq : Rstar ^ 2 ≤ (1 - Rl) ^ 2 :=
      sq_le_sq' (by linarith) hRstar_le
    have hstep1 : 4 * (n : ℝ)⁻¹ * Rstar ^ 2 ≤
        ((c : ℝ) / ((c : ℝ) - 1) - (cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - Rl) ^ 2 := by
      rw [hfrac_eq]
      exact mul_le_mul hfrac_ge hRstar_sq (sq_nonneg Rstar) (by positivity)
    dsimp only [N]
    calc 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹
        = τ ^ 2 * (4 * (n : ℝ)⁻¹ * Rstar ^ 2) := by ring
      _ ≤ τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1) - (cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - Rl) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 (sq_nonneg τ)
      _ ≤ τ ^ 2 * (((c : ℝ) / ((c : ℝ) - 1)) * (1 - Rlj) ^ 2 -
            ((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg τ)
  have hD_nonneg : 0 ≤ D := by dsimp only [D]; positivity
  have hratio_le : 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) ≤ N / D := by
    rcases hD_nonneg.eq_or_lt' with hD0 | hD_pos
    · have hN_le_D : N ≤ D := by
        dsimp only [N, D]
        have hnonneg : 0 ≤ τ ^ 2 * (((cBar : ℝ) / ((cBar : ℝ) + 1)) * (1 - RljBar) ^ 2) := by
          positivity
        linarith [sq_nonneg σ]
      have hnum0 : 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ = 0 :=
        le_antisymm (hN_ge.trans (hN_le_D.trans_eq hD0)) (by positivity)
      rw [hD0, div_zero, hnum0, zero_div]
    · exact div_le_div₀ (by linarith [show 0 ≤ 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ by positivity])
        hN_ge hD_pos hD_le
  have hq_nonneg : 0 ≤ 4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2) := by positivity
  have hsq_le : (4 * τ ^ 2 * Rstar ^ 2 * (n : ℝ)⁻¹ / (3 * τ ^ 2 + σ ^ 2)) ^ 2 ≤ (N / D) ^ 2 :=
    sq_le_sq' (by linarith) hratio_le
  rw [hartiganRho_def, hartiganUniformRho_def]
  linarith

/-- Uniform per-partition Hartigan fixed-point bound
(`\label{cor:single_parition:not_fixed:bound}`): for $n \ge 4$, any nonempty incorrect bipartition
`z` is a fixed point of Hartigan's algorithm with probability at most
`hartiganUniformRho ^ (d / 4)`. -/
theorem hartigan_fixedPoint_prob_le_of_not_correct {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    (hn : 4 ≤ n) {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z)
    (hnc : ¬ IsCorrectBipartition z zStar) :
    P.real {ω | IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (hartiganUniformRho τ σ (minClassProportion zStar) n) ^ ((d : ℝ) / 4) := by
  obtain ⟨j, l, i, hj, hl, hRpos, _, hRleR, hRleRbar, hRbar⟩ :=
    exists_mixed_sample_of_not_correct hz h.nonempty_zStar hnc
  subst hj; subst hl
  have hRle : clusterPurity z zStar (z i) (zStar i) ≤
      clusterPurity z zStar (otherLabel (z i)) (zStar i) :=
    hRleR.trans hRleRbar
  obtain ⟨_, hcard⟩ := card_gt_one_and_purity_lt_one_of_le hz h.nonempty_zStar hRle hRbar
  have hpt := hartigan_fixedPoint_prob_le_of_purity h hz i hRle hRbar
  have hRstar_nonneg : 0 ≤ minClassProportion zStar :=
    (minClassProportion_pos h.nonempty_zStar).le
  have hRstar_le : minClassProportion zStar ≤ 1 - classProportion zStar (zStar i) := by
    rw [one_sub_classProportion (by omega : 0 < n) zStar (zStar i)]
    exact minClassProportion_le zStar (otherLabel (zStar i))
  have hrho_le : hartiganRho τ σ (cluster z (z i)).card (cluster z (otherLabel (z i))).card
        (clusterPurity z zStar (z i) (zStar i))
        (clusterPurity z zStar (otherLabel (z i)) (zStar i)) ≤
      hartiganUniformRho τ σ (minClassProportion zStar) n :=
    hartiganRho_le_hartiganUniformRho h.tau_pos hcard (card_cluster_add_other z (z i))
      hRpos hRleR hRleRbar hRbar hRstar_nonneg hRstar_le
  exact hpt.trans (Real.rpow_le_rpow (hartiganRho_nonneg hcard) hrho_le (by positivity))

/-- Main Hartigan fixed-point avoidance bound (`\label{cor:all_partitions:not_fixed:bound:main}`):
for $n \ge 4$, the probability that there exists any nonempty incorrect bipartition that is a
Hartigan fixed point is at most `2 ^ n * hartiganUniformRho ^ (d / 4)`. -/
theorem hartigan_exists_incorrect_fixedPoint_prob_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) (hn : 4 ≤ n) :
    P.real {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z zStar ∧
        IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (2 ^ n : ℝ) * (hartiganUniformRho τ σ (minClassProportion zStar) n) ^ ((d : ℝ) / 4) := by
  classical
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let Q : Finset (Fin n → Fin 2) :=
    Finset.univ.filter (fun z ↦ IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z zStar)
  let E : (Fin n → Fin 2) → Set Ω :=
    fun z ↦ {ω | IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)}
  have hset : {ω | ∃ z : Fin n → Fin 2, IsNonemptyBipartition z ∧ ¬ IsCorrectBipartition z zStar ∧
      IsHartiganFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} = ⋃ z ∈ Q, E z := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, E, Q, and_assoc]
  have hunion : P (⋃ z ∈ Q, E z) ≤ ∑ z ∈ Q, P (E z) := measure_biUnion_finset_le Q E
  have hsum_top : (∑ z ∈ Q, P (E z)) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
  have hreal_le : P.real (⋃ z ∈ Q, E z) ≤ ∑ z ∈ Q, P.real (E z) := by
    rw [measureReal_def]
    calc (P (⋃ z ∈ Q, E z)).toReal
        ≤ (∑ z ∈ Q, P (E z)).toReal := ENNReal.toReal_mono hsum_top hunion
      _ = ∑ z ∈ Q, (P (E z)).toReal := ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _
      _ = ∑ z ∈ Q, P.real (E z) := rfl
  set B : ℝ := (hartiganUniformRho τ σ (minClassProportion zStar) n) ^ ((d : ℝ) / 4)
  have hB_nonneg : 0 ≤ B :=
    Real.rpow_nonneg (hartiganUniformRho_nonneg hn (minClassProportion_pos h.nonempty_zStar).le
      (minClassProportion_le_half (by omega) zStar)) _
  have hterm : ∑ z ∈ Q, P.real (E z) ≤ ∑ _z ∈ Q, B :=
    Finset.sum_le_sum fun z hzQ ↦ by
      have hz' := (Finset.mem_filter.mp hzQ).2
      exact hartigan_fixedPoint_prob_le_of_not_correct h hn hz'.1 hz'.2
  have hcard : (Q.card : ℝ) ≤ (2 ^ n : ℝ) := by
    have hnat : Q.card ≤ 2 ^ n := by
      calc Q.card ≤ Fintype.card (Fin n → Fin 2) := Finset.card_le_univ Q
        _ = 2 ^ n := by simp [Fintype.card_fin]
    exact_mod_cast hnat
  rw [hset]
  calc P.real (⋃ z ∈ Q, E z)
      ≤ ∑ z ∈ Q, P.real (E z) := hreal_le
    _ ≤ ∑ _z ∈ Q, B := hterm
    _ = (Q.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ n : ℝ) * B := mul_le_mul_of_nonneg_right hcard hB_nonneg

end Papers.arxiv_2602_09936

end
