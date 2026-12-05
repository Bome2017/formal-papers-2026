module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_32727.PerturbationFk

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import PaperLib.MeasureTheory.Constructions.MeasurableSelection

/-!
# Coupled `f_k`-Divergence Envelope Theorem and Fixed-Policy Perturbation Bounds

This module formalizes the coupled `f_k`-divergence envelope regularity conditions, measurable
maximizer selection, integral envelope formula, first-order optimality condition, derivative
span bound, and SA- and S-rectangular fixed-policy Bellman perturbation bounds from Appendix C
(`appendices/PerturbationBounds.tex`, lines 380–803) of `arXiv:2609.32727v1` under standard Lean
axioms:

- **Lemma 15 (`lem_s_rec_fk_envelope_conditions`)**: compactness and maximizer nonemptiness,
  interval absolute continuity, interior differentiability and explicit derivative formula, and
  uniform derivative boundedness over `fkCompactBox × (0, 1)`.
- **Measurable selection and Lemma 16 (`exists_measurable_fkMaximizers`,
  `lem_s_rec_fk_envelope_theorem`)**: existence of an everywhere measurable compact-box maximizer
  selection via the Kuratowski–Ryll-Nardzewski selection theorem and integral envelope identity
  `G(1) = G(0) + ∫ r in 0..1, f_t(θ^*(r), r)`.
- **Lemma 17 (`lem_s_rec_fk_first_order_condition`)**: coordinatewise first-order optimality
  identity at any compact-box maximizer with positive `k^*`-moment.
- **Lemma 18 (`lem_s_rec_fk_perturbation_derivative_bound_z`,
  `lem_s_rec_fk_perturbation_derivative_bound`)**: sharp `2 η`-scaled span bounds on the envelope
  derivative at any compact-box maximizer.
- **Corollaries 4 and 5 (`cor_sa_rec_fk_perturbation`, `cor_s_rec_fk_perturbation`)**: fixed-policy
  SA- and S-rectangular `f_k`-divergence Bellman perturbation bounds on the good relative-error
  event.

## Main declarations

- `Papers.arxiv_2609_32727.lem_s_rec_fk_envelope_conditions`
- `Papers.arxiv_2609_32727.exists_measurable_fkMaximizers`,
  `Papers.arxiv_2609_32727.intervalIntegrable_deriv_fkInterpObj_sel`,
  `Papers.arxiv_2609_32727.lem_s_rec_fk_envelope_theorem`
- `Papers.arxiv_2609_32727.lem_s_rec_fk_first_order_condition`
- `Papers.arxiv_2609_32727.lem_s_rec_fk_perturbation_derivative_bound_z`,
  `Papers.arxiv_2609_32727.lem_s_rec_fk_perturbation_derivative_bound`
- `Papers.arxiv_2609_32727.cor_sa_rec_fk_perturbation`,
  `Papers.arxiv_2609_32727.cor_s_rec_fk_perturbation`

## Source correspondence

- `appendices/PerturbationBounds.tex` (`arXiv:2609.32727v1`, lines 380–803):
  - `\label{lem:s-rec-fk-envelope-conditions}`: `lem_s_rec_fk_envelope_conditions`.
  - `\label{lem:s-rec-fk-envelope-theorem}`: `exists_measurable_fkMaximizers`,
    `intervalIntegrable_deriv_fkInterpObj_sel`, `lem_s_rec_fk_envelope_theorem`.
  - `\label{lem:s-rec-fk-first-order-condition}`: `lem_s_rec_fk_first_order_condition`.
  - `\label{lem:s-rec-fk-perturbation-derivative-bound}`:
    `lem_s_rec_fk_perturbation_derivative_bound_z`,
    `lem_s_rec_fk_perturbation_derivative_bound`.
  - `\label{cor:sa-rec-fk-perturbation}`: `cor_sa_rec_fk_perturbation`.
  - `\label{cor:s-rec-fk-perturbation}`: `cor_s_rec_fk_perturbation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_32727

private lemma continuous_sum_finset_env {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### 1. Envelope Regularity Conditions and Uniform Lipschitz Control -/

section EnvelopeConditions

variable {S A : Type*}

private lemma fkInterpMoment_eq_affine [Fintype S] [Fintype A]
    (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) (k : ℝ) (θ : A → ℝ) (t : ℝ) :
    fkInterpMoment p p_hat φ z k θ t =
      t * fkInterpMoment p p_hat φ z k θ 1 + (1 - t) * fkInterpMoment p p_hat φ z k θ 0 := by
  rw [fkInterpMoment_def, fkInterpMoment_def, fkInterpMoment_def,
    interpDist_one, interpDist_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [expect_def, expect_def, expect_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [interpDist_apply]; ring

private lemma prob_eq_zero_iff_of_rel [Fintype S] {p p_hat : A → S → ℝ}
    (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a)) {η : ℝ} (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    (a : A) (x : S) :
    p a x = 0 ↔ p_hat a x = 0 := by
  constructor
  · intro hp0
    let s : ℝ := min (1 / 2) (1 / (4 * η + 2))
    have hden_pos : 0 < 4 * η + 2 := by linarith
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos one_pos hden_pos)
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h2ηs_lt1 : 2 * η * s < 1 := by
      have hmul : 2 * η * s ≤ 2 * η * (1 / (4 * η + 2)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      exact hmul.trans_lt (by rw [mul_one_div, div_lt_one hden_pos]; linarith)
    have hbound := h_rel s ⟨hs_pos, hs_lt1⟩ a x
    rw [interpDist_apply, hp0, sub_zero, mul_zero, add_zero,
      abs_of_nonneg ((hp_hat a).nonneg x)] at hbound
    nlinarith [(hp_hat a).nonneg x]
  · intro hph0
    have hbound := h_lb (3 / 4) ⟨by norm_num, by norm_num⟩ a x
    rw [interpDist_apply, hph0, mul_zero, zero_add] at hbound
    linarith [(hp a).nonneg x]

private lemma fkInterpMoment_zero_eq_zero_iff_one [Fintype S] [Fintype A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) (k : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    (θ : A → ℝ) :
    fkInterpMoment p p_hat φ z k θ 0 = 0 ↔ fkInterpMoment p p_hat φ z k θ 1 = 0 := by
  have hsum_iff : ∀ q : A → S → ℝ, (∀ a, IsProbDist (q a)) →
      ((∑ a : A, expect (q a) (fun x ↦ max (θ a - φ a * z a x) 0 ^ fkConjExp k)) = 0 ↔
        ∀ a x, q a x = 0 ∨ max (θ a - φ a * z a x) 0 ^ fkConjExp k = 0) := fun q hq ↦ by
    simp_rw [expect_def]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg ((hq a).nonneg x) (Real.rpow_nonneg (le_max_right _ _) _)]
    refine ⟨fun h a x ↦ mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg ((hq a).nonneg y) (Real.rpow_nonneg (le_max_right _ _) _)).mp
        (h a (Finset.mem_univ a)) x (Finset.mem_univ x)), fun h a _ ↦ ?_⟩
    exact Finset.sum_eq_zero fun x _ ↦ (h a x).elim (fun h0 ↦ by rw [h0, zero_mul])
      (fun h0 ↦ by rw [h0, mul_zero])
  rw [fkInterpMoment_def, fkInterpMoment_def, interpDist_zero, interpDist_one,
    hsum_iff p hp, hsum_iff p_hat hp_hat]
  refine forall_congr' fun a ↦ forall_congr' fun x ↦ ?_
  rw [prob_eq_zero_iff_of_rel hp hp_hat hη h_lb h_rel a x]

private lemma abs_fkInterpMoment_sub_le [Fintype S] [Fintype A]
    {p p_hat : A → S → ℝ} {η : ℝ}
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    (φ : A → ℝ) (z : A → S → ℝ) (k : ℝ) (θ : A → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |fkInterpMoment p p_hat φ z k θ 1 - fkInterpMoment p p_hat φ z k θ 0| ≤
      2 * η * fkInterpMoment p p_hat φ z k θ t := by
  let S_cl : Set ℝ := {s : ℝ |
    |fkInterpMoment p p_hat φ z k θ 1 - fkInterpMoment p p_hat φ z k θ 0| ≤
      2 * η * (s * fkInterpMoment p p_hat φ z k θ 1 + (1 - s) * fkInterpMoment p p_hat φ z k θ 0)}
  have hcl : IsClosed S_cl := isClosed_le continuous_const
    (continuous_const.mul ((continuous_id.mul continuous_const).add
      ((continuous_const.sub continuous_id).mul continuous_const)))
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ S_cl := fun s hs ↦ by
    change |fkInterpMoment p p_hat φ z k θ 1 - fkInterpMoment p p_hat φ z k θ 0| ≤ _
    rw [← fkInterpMoment_eq_affine p p_hat φ z k θ s]
    have hdiff : fkInterpMoment p p_hat φ z k θ 1 - fkInterpMoment p p_hat φ z k θ 0 =
        ∑ a : A, ∑ x : S, (p_hat a x - p a x) * max (θ a - φ a * z a x) 0 ^ fkConjExp k := by
      rw [fkInterpMoment_def, fkInterpMoment_def, interpDist_one, interpDist_zero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [expect_def, expect_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ (sub_mul _ _ _).symm
    rw [hdiff]
    calc
      |∑ a : A, ∑ x : S, (p_hat a x - p a x) * max (θ a - φ a * z a x) 0 ^ fkConjExp k|
        ≤ ∑ a : A, ∑ x : S, |p_hat a x - p a x| * max (θ a - φ a * z a x) 0 ^ fkConjExp k := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      _ ≤ ∑ a : A, ∑ x : S,
            (2 * η * interpDist p p_hat s a x) * max (θ a - φ a * z a x) 0 ^ fkConjExp k :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_right (h_rel s hs a x) (Real.rpow_nonneg (le_max_right _ _) _)
      _ = 2 * η * fkInterpMoment p p_hat φ z k θ s := by
          rw [fkInterpMoment_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [expect_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hcl_sub := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioo (zero_ne_one' ℝ)] at hcl_sub
  rw [fkInterpMoment_eq_affine p p_hat φ z k θ t]
  exact hcl_sub ht

private def fkEnvelopeBound [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ)
    (k δ η : ℝ) : ℝ :=
  let L := fkSupportMin p p_hat φ z
  let M := fkSupportMax p p_hat φ z
  let R := (∑ b : A, (M b - L b)) / (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k))
  (2 * η * fkDualCoeff A k δ / fkConjExp k) *
    (∑ a : A, (M a - L a + R) ^ fkConjExp k) ^ (1 / fkConjExp k)

private lemma fkEnvelopeBound_nonneg [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (φ : A → ℝ) (z : A → S → ℝ)
    {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η) :
    0 ≤ fkEnvelopeBound p p_hat φ z k δ η := by
  dsimp only [fkEnvelopeBound]
  have hc : 0 < fkDualCoeff A k δ := fkDualCoeff_pos hk hδ
  have hks : 0 < fkConjExp k := fkConjExp_pos hk
  have hgap : 0 < fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k) :=
    sub_pos.mpr (card_rpow_lt_fkDualCoeff hk hδ)
  have hR : 0 ≤ (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
      (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k)) :=
    div_nonneg (Finset.sum_nonneg fun b _ ↦ sub_nonneg.mpr (fkSupportMin_le_fkSupportMax hp φ z b))
      hgap.le
  refine mul_nonneg (div_nonneg (by positivity) hks.le) (Real.rpow_nonneg ?_ _)
  exact Finset.sum_nonneg fun a _ ↦
    Real.rpow_nonneg (by linarith [fkSupportMin_le_fkSupportMax (p_hat := p_hat) hp φ z a]) _

private lemma fkInterpMoment_le_box_bound [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    {θ : A → ℝ} (hθ : θ ∈ fkCompactBox p p_hat φ z k δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fkInterpMoment p p_hat φ z k θ t ≤
      ∑ a : A, (fkSupportMax p p_hat φ z a - fkSupportMin p p_hat φ z a +
        (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
          (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k))) ^ fkConjExp k := by
  have hks : 0 < fkConjExp k := fkConjExp_pos hk
  have hgap : 0 < fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k) :=
    sub_pos.mpr (card_rpow_lt_fkDualCoeff hk hδ)
  have hR : 0 ≤ (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
      (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k)) :=
    div_nonneg (Finset.sum_nonneg fun b _ ↦ sub_nonneg.mpr (fkSupportMin_le_fkSupportMax hp φ z b))
      hgap.le
  rw [fkCompactBox_def] at hθ
  rw [fkInterpMoment_def]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hprob := isProbDist_interpDist hp hp_hat ht a
  have hθa := (hθ a (Set.mem_univ a)).2
  have hLM := fkSupportMin_le_fkSupportMax (p_hat := p_hat) hp φ z a
  let cap_a := fkSupportMax p p_hat φ z a - fkSupportMin p p_hat φ z a +
    (∑ b : A, (fkSupportMax p p_hat φ z b - fkSupportMin p p_hat φ z b)) /
      (fkDualCoeff A k δ - (Fintype.card A : ℝ) ^ (1 / k))
  have hcap_nn : 0 ≤ cap_a := by dsimp only [cap_a]; linarith
  rw [← expect_const hprob (cap_a ^ fkConjExp k), expect_def, expect_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hprob.nonneg x) with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · have hLx := fkSupportMin_le_of_mem (φ := φ) (z := z)
      (mem_fkUnionSupport_of_interpDist_pos hp hp_hat hpos)
    have hmax_le : max (θ a - φ a * z a x) 0 ≤ cap_a :=
      max_le (by dsimp only [cap_a]; linarith) hcap_nn
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right _ _) hmax_le hks.le) hpos.le

private def fkInterpObjDeriv [Fintype S] [Fintype A] (p p_hat : A → S → ℝ) (φ : A → ℝ)
    (z : A → S → ℝ) (k δ : ℝ) (θ : A → ℝ) (t : ℝ) : ℝ :=
  if fkInterpMoment p p_hat φ z k θ 0 = 0 ∧ fkInterpMoment p p_hat φ z k θ 1 = 0 then 0
  else -(fkDualCoeff A k δ / fkConjExp k) *
    (t * fkInterpMoment p p_hat φ z k θ 1 +
      (1 - t) * fkInterpMoment p p_hat φ z k θ 0) ^ (1 / fkConjExp k - 1) *
    (fkInterpMoment p p_hat φ z k θ 1 - fkInterpMoment p p_hat φ z k θ 0)

private lemma hasDerivAt_fkInterpObj_and_bound [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    {θ : A → ℝ} (hθ : θ ∈ fkCompactBox p p_hat φ z k δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fkInterpObj p p_hat φ z k δ θ)
        (fkInterpObjDeriv p p_hat φ z k δ θ t) t ∧
      |fkInterpObjDeriv p p_hat φ z k δ θ t| ≤ fkEnvelopeBound p p_hat φ z k δ η := by
  have hks : 0 < fkConjExp k := fkConjExp_pos hk
  have hc : 0 < fkDualCoeff A k δ := fkDualCoeff_pos hk hδ
  set B0 := fkInterpMoment p p_hat φ z k θ 0
  set B1 := fkInterpMoment p p_hat φ z k θ 1
  have hB0_nn : 0 ≤ B0 := fkInterpMoment_nonneg hp hp_hat φ z k θ ⟨le_rfl, zero_le_one⟩
  have hB1_nn : 0 ≤ B1 := fkInterpMoment_nonneg hp hp_hat φ z k θ ⟨zero_le_one, le_rfl⟩
  have hiff := fkInterpMoment_zero_eq_zero_iff_one hp hp_hat φ z k hη h_lb h_rel θ
  dsimp only [fkInterpObjDeriv]
  by_cases hzero : B0 = 0 ∧ B1 = 0
  · rw [ite_eq_left hzero]
    dsimp only [B0, B1] at hzero
    have hconst : fkInterpObj p p_hat φ z k δ θ = fun _ ↦ ∑ a : A, θ a := by
      ext s
      rw [fkInterpObj_def, fkInterpMoment_eq_affine, hzero.1, hzero.2, mul_zero, mul_zero,
        add_zero, Real.zero_rpow (one_div_ne_zero hks.ne'), mul_zero, sub_zero]
    rw [hconst, abs_zero]
    exact ⟨hasDerivAt_const t (∑ a : A, θ a), fkEnvelopeBound_nonneg hp φ z hk hδ hη⟩
  · rw [ite_eq_right hzero]
    have hB0_pos : 0 < B0 := lt_of_le_of_ne hB0_nn fun h0 ↦ hzero ⟨h0.symm, hiff.mp h0.symm⟩
    have hB1_pos : 0 < B1 := lt_of_le_of_ne hB1_nn fun h1 ↦ hzero ⟨hiff.mpr h1.symm, h1.symm⟩
    have hBt_pos : 0 < t * B1 + (1 - t) * B0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [hB0_pos]
      · exact add_pos_of_pos_of_nonneg (mul_pos ht0 hB1_pos)
          (mul_nonneg (sub_nonneg.mpr ht.2) hB0_pos.le)
    have haff_d : HasDerivAt (fun s : ℝ ↦ fkInterpMoment p p_hat φ z k θ s) (B1 - B0) t := by
      rw [show (fun s : ℝ ↦ fkInterpMoment p p_hat φ z k θ s) =
          fun s : ℝ ↦ s * (B1 - B0) + B0 by
        ext s; rw [fkInterpMoment_eq_affine]; dsimp only [B0, B1]; ring]
      have hd := ((hasDerivAt_id' t).mul_const (B1 - B0)).add_const B0
      rwa [one_mul] at hd
    have hBt_ne : fkInterpMoment p p_hat φ z k θ t ≠ 0 := by
      rw [fkInterpMoment_eq_affine]; exact hBt_pos.ne'
    have hrpow_d := haff_d.rpow_const (p := 1 / fkConjExp k) (Or.inl hBt_ne)
    have hobj_d : HasDerivAt (fkInterpObj p p_hat φ z k δ θ)
        (-(fkDualCoeff A k δ / fkConjExp k) *
          (t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k - 1) * (B1 - B0)) t := by
      rw [show fkInterpObj p p_hat φ z k δ θ = fun s : ℝ ↦ (∑ a : A, θ a) - fkDualCoeff A k δ *
          fkInterpMoment p p_hat φ z k θ s ^ (1 / fkConjExp k) from
          funext (fkInterpObj_def p p_hat φ z k δ θ)]
      convert (hasDerivAt_const t (∑ a : A, θ a)).sub
        (hrpow_d.const_mul (fkDualCoeff A k δ)) using 1
      rw [fkInterpMoment_eq_affine]; field_simp [hks.ne']; ring
    refine ⟨hobj_d, ?_⟩
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hc hks),
      abs_of_pos (Real.rpow_pos_of_pos hBt_pos _)]
    have hdiff_le := abs_fkInterpMoment_sub_le h_rel φ z k θ ht
    have hBt_eq : fkInterpMoment p p_hat φ z k θ t = t * B1 + (1 - t) * B0 :=
      fkInterpMoment_eq_affine p p_hat φ z k θ t
    rw [hBt_eq] at hdiff_le
    have hstep1 : (fkDualCoeff A k δ / fkConjExp k) *
        (t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k - 1) * |B1 - B0| ≤
        (2 * η * fkDualCoeff A k δ / fkConjExp k) *
          (t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k) := by
      calc
        (fkDualCoeff A k δ / fkConjExp k) *
            (t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k - 1) * |B1 - B0|
          ≤ (fkDualCoeff A k δ / fkConjExp k) *
              (t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k - 1) *
              (2 * η * (t * B1 + (1 - t) * B0)) :=
            mul_le_mul_of_nonneg_left hdiff_le
              (mul_nonneg (div_pos hc hks).le (Real.rpow_pos_of_pos hBt_pos _).le)
        _ = (2 * η * fkDualCoeff A k δ / fkConjExp k) *
              ((t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k - 1) *
                (t * B1 + (1 - t) * B0)) := by ring
        _ = (2 * η * fkDualCoeff A k δ / fkConjExp k) *
              (t * B1 + (1 - t) * B0) ^ (1 / fkConjExp k) := by
            rw [← Real.rpow_add_one hBt_pos.ne', sub_add_cancel]
    have hbox := fkInterpMoment_le_box_bound hp hp_hat φ z hk hδ hθ ht
    rw [hBt_eq] at hbox
    exact hstep1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hBt_pos.le hbox (by positivity))
      (div_nonneg (by positivity) hks.le))

private lemma lipschitzOnWith_fkInterpObj [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    {θ : A → ℝ} (hθ : θ ∈ fkCompactBox p p_hat φ z k δ) :
    LipschitzOnWith
      (⟨fkEnvelopeBound p p_hat φ z k δ η, fkEnvelopeBound_nonneg hp φ z hk hδ hη⟩ : ℝ≥0)
      (fkInterpObj p p_hat φ z k δ θ) (Set.uIcc 0 1) := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc 0 1)
    (f' := fkInterpObjDeriv p p_hat φ z k δ θ) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [huIcc] at ht
    exact (hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel hθ
      ht).1.hasDerivWithinAt
  · rw [huIcc] at ht
    exact NNReal.coe_le_coe.mp (by
      rw [coe_nnNorm, Real.norm_eq_abs]
      exact (hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel hθ ht).2)

/-- Envelope regularity for the coupled `f_k`-dual objective: the uniform optimizer box is compact
with nonempty maximizer sets across `[0, 1]`, each `t ↦ fkInterpObj p p_hat φ z k δ θ t` on the
compact box is absolutely continuous on `[0, 1]` and differentiable on `(0, 1)` with explicit
derivative modulus, and the derivative is uniformly bounded over `fkCompactBox × (0, 1)`. -/
theorem lem_s_rec_fk_envelope_conditions [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {φ : A → ℝ} (_hφ : IsProbDist φ) (z : A → S → ℝ)
    {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x) :
    (IsCompact (fkCompactBox p p_hat φ z k δ) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (fkMaximizers p p_hat φ z k δ t).Nonempty) ∧
    (∀ θ ∈ fkCompactBox p p_hat φ z k δ,
      AbsolutelyContinuousOnInterval (fkInterpObj p p_hat φ z k δ θ) 0 1 ∧
      DifferentiableOn ℝ (fkInterpObj p p_hat φ z k δ θ) (Set.Ioo 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (fkInterpObj p p_hat φ z k δ θ) t| =
          if fkInterpMoment p p_hat φ z k θ 0 = 0 ∧ fkInterpMoment p p_hat φ z k θ 1 = 0 then 0
          else (fkDualCoeff A k δ / fkConjExp k) *
            (t * fkInterpMoment p p_hat φ z k θ 1 +
              (1 - t) * fkInterpMoment p p_hat φ z k θ 0) ^ (1 / fkConjExp k - 1) *
            |fkInterpMoment p p_hat φ z k θ 1 - fkInterpMoment p p_hat φ z k θ 0|) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ fkCompactBox p p_hat φ z k δ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (fkInterpObj p p_hat φ z k δ θ) t| ≤ B) := by
  have hks : 0 < fkConjExp k := fkConjExp_pos hk
  have hc : 0 < fkDualCoeff A k δ := fkDualCoeff_pos hk hδ
  refine ⟨⟨isCompact_fkCompactBox p p_hat φ z k δ, fun t ht ↦
    (exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ ht).1⟩, fun θ hθ ↦ ?_, ?_⟩
  · refine ⟨(lipschitzOnWith_fkInterpObj hp hp_hat φ z hk hδ hη h_lb h_rel
      hθ).absolutelyContinuousOnInterval, fun t ht ↦
        (hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel hθ
          ⟨ht.1.le, ht.2.le⟩).1.differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
    rw [(hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel hθ
      ⟨ht.1.le, ht.2.le⟩).1.deriv]
    dsimp only [fkInterpObjDeriv]
    by_cases hzero :
        fkInterpMoment p p_hat φ z k θ 0 = 0 ∧ fkInterpMoment p p_hat φ z k θ 1 = 0
    · rw [ite_eq_left hzero, ite_eq_left hzero, abs_zero]
    · rw [ite_eq_right hzero, ite_eq_right hzero]
      have hiff := fkInterpMoment_zero_eq_zero_iff_one hp hp_hat φ z k hη h_lb h_rel θ
      have hB0_pos : 0 < fkInterpMoment p p_hat φ z k θ 0 :=
        lt_of_le_of_ne (fkInterpMoment_nonneg hp hp_hat φ z k θ ⟨le_rfl, zero_le_one⟩)
          fun h0 ↦ hzero ⟨h0.symm, hiff.mp h0.symm⟩
      have hB1_pos : 0 < fkInterpMoment p p_hat φ z k θ 1 :=
        lt_of_le_of_ne (fkInterpMoment_nonneg hp hp_hat φ z k θ ⟨zero_le_one, le_rfl⟩)
          fun h1 ↦ hzero ⟨hiff.mpr h1.symm, h1.symm⟩
      have hBt_pos : 0 < t * fkInterpMoment p p_hat φ z k θ 1 +
          (1 - t) * fkInterpMoment p p_hat φ z k θ 0 :=
        add_pos (mul_pos ht.1 hB1_pos) (mul_pos (sub_pos.mpr ht.2) hB0_pos)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hc hks),
        abs_of_pos (Real.rpow_pos_of_pos hBt_pos _)]
  · refine ⟨fkEnvelopeBound p p_hat φ z k δ η, fkEnvelopeBound_nonneg hp φ z hk hδ hη,
      fun θ hθ t ht ↦ ?_⟩
    obtain ⟨hd, hb⟩ := hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel hθ
      ⟨ht.1.le, ht.2.le⟩
    rwa [hd.deriv]

end EnvelopeConditions

/-! ### 2. Measurable Maximizer Selection and Envelope Theorem -/

section EnvelopeTheorem

variable {S A : Type*}

private lemma isClosed_fkMaximizers [Fintype S] [Fintype A]
    (p p_hat : A → S → ℝ) (φ : A → ℝ) (z : A → S → ℝ) {k : ℝ} (hk : 1 < k) (δ t : ℝ) :
    IsClosed (fkMaximizers p p_hat φ z k δ t) := by
  have hf_cont : Continuous (fun θ : A → ℝ ↦ fkInterpObj p p_hat φ z k δ θ t) :=
    (continuous_fkInterpObj_joint p p_hat φ z hk δ).comp (continuous_id.prodMk continuous_const)
  have heq : fkMaximizers p p_hat φ z k δ t =
      fkCompactBox p p_hat φ z k δ ∩
        ⋂ θ' ∈ fkCompactBox p p_hat φ z k δ,
          {θ : A → ℝ | fkInterpObj p p_hat φ z k δ θ' t ≤ fkInterpObj p p_hat φ z k δ θ t} := by
    ext θ; simp [mem_fkMaximizers_iff]
  rw [heq]
  exact (isCompact_fkCompactBox p p_hat φ z k δ).isClosed.inter
    (isClosed_biInter fun _ _ ↦ isClosed_le continuous_const hf_cont)

private lemma mem_fkMaximizers_iff_fkInterpVal_le [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {θ : A → ℝ} :
    θ ∈ fkMaximizers p p_hat φ z k δ t ↔
      θ ∈ fkCompactBox p p_hat φ z k δ ∧
        fkInterpVal p p_hat φ z k δ t ≤ fkInterpObj p p_hat φ z k δ θ t := by
  refine ⟨fun hθ ↦ ⟨(mem_fkMaximizers_iff.mp hθ).1,
    (fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ ht hθ).symm.le⟩,
    fun ⟨hθ_box, hle⟩ ↦ mem_fkMaximizers_iff.mpr ⟨hθ_box, fun θ' hθ' ↦ ?_⟩⟩
  obtain ⟨⟨θ₀, hθ₀⟩, _⟩ := exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ ht
  exact ((mem_fkMaximizers_iff.mp hθ₀).2 θ' hθ').trans
    ((fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ ht hθ₀).le.trans hle)

private lemma continuous_fkInterpVal_clamp [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) :
    Continuous (fun t : ℝ ↦ fkInterpVal p p_hat φ z k δ (min (max t 0) 1)) := by
  let τ : ℝ → ℝ := fun t ↦ min (max t 0) 1
  have hτ_cont : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  have hτ_mem : ∀ t : ℝ, τ t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have heq : (fun t : ℝ ↦ fkInterpVal p p_hat φ z k δ (τ t)) =
      fun t : ℝ ↦ sSup ((fun θ ↦ fkInterpObj p p_hat φ z k δ θ (τ t)) ''
        fkCompactBox p p_hat φ z k δ) := by
    ext t
    obtain ⟨⟨θ_star, hθ_star⟩, _⟩ :=
      exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ (hτ_mem t)
    have hθ_pair := mem_fkMaximizers_iff.mp hθ_star
    rw [← fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ (hτ_mem t) hθ_star]
    apply le_antisymm
    · exact le_csSup ⟨fkInterpObj p p_hat φ z k δ θ_star (τ t), by
        rintro _ ⟨θ', hθ', rfl⟩; exact hθ_pair.2 θ' hθ'⟩ ⟨θ_star, hθ_pair.1, rfl⟩
    · refine csSup_le ⟨_, θ_star, hθ_pair.1, rfl⟩ ?_
      rintro _ ⟨θ', hθ', rfl⟩
      exact hθ_pair.2 θ' hθ'
  rw [heq]
  have hf_cont : Continuous (Function.uncurry
      (fun (t : ℝ) (θ : A → ℝ) ↦ fkInterpObj p p_hat φ z k δ θ (τ t))) :=
    (continuous_fkInterpObj_joint p p_hat φ z hk δ).comp
      (continuous_snd.prodMk (hτ_cont.comp continuous_fst))
  exact (isCompact_fkCompactBox p p_hat φ z k δ).continuous_sSup hf_cont

/-- Existence of a Borel-measurable compact-box maximizer selection `θ_sel : ℝ → A → ℝ` satisfying
`θ_sel t ∈ fkMaximizers p p_hat φ z k δ t` for every `t ∈ [0, 1]`. -/
theorem exists_measurable_fkMaximizers [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) :
    ∃ θ_sel : ℝ → A → ℝ, Measurable θ_sel ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, θ_sel t ∈ fkMaximizers p p_hat φ z k δ t := by
  let τ : ℝ → ℝ := fun t ↦ min (max t 0) 1
  have hτ_cont : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  have hτ_mem : ∀ t : ℝ, τ t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  let Φ : ℝ → Set (A → ℝ) := fun t ↦ fkMaximizers p p_hat φ z k δ (τ t)
  have h_ne : ∀ t : ℝ, (Φ t).Nonempty := fun t ↦
    (exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ (hτ_mem t)).1
  have h_closed : ∀ t : ℝ, IsClosed (Φ t) := fun t ↦
    isClosed_fkMaximizers p p_hat φ z hk δ (τ t)
  have h_pre_closed : ∀ C : Set (A → ℝ), IsClosed C →
      IsClosed (SetValuedMap.preimage Φ C) := fun C hC ↦ by
    let Box := fkCompactBox p p_hat φ z k δ
    have : CompactSpace Box :=
      isCompact_iff_compactSpace.mp (isCompact_fkCompactBox p p_hat φ z k δ)
    let Z : Set (Box × ℝ) := {q | (q.1 : A → ℝ) ∈ C ∧
      fkInterpVal p p_hat φ z k δ (τ q.2) ≤ fkInterpObj p p_hat φ z k δ (q.1 : A → ℝ) (τ q.2)}
    have hZ_closed : IsClosed Z :=
      (hC.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le ((continuous_fkInterpVal_clamp hp hp_hat φ z hk hδ).comp continuous_snd)
          ((continuous_fkInterpObj_joint p p_hat φ z hk δ).comp
            ((continuous_subtype_val.comp continuous_fst).prodMk (hτ_cont.comp continuous_snd))))
    have hproj_eq : Prod.snd '' Z = SetValuedMap.preimage Φ C := by
      ext t
      simp only [Set.mem_image, Prod.exists, Subtype.exists, Z, SetValuedMap.mem_preimage_iff,
        Set.Nonempty, Set.mem_inter_iff, Φ,
        mem_fkMaximizers_iff_fkInterpVal_le hp hp_hat φ z hk hδ (hτ_mem t)]
      exact ⟨fun ⟨θ, hbox, s, ⟨hCθ, hval⟩, hs_eq⟩ ↦ ⟨θ, ⟨hbox, hs_eq ▸ hval⟩, hCθ⟩,
        fun ⟨θ, ⟨hbox, hval⟩, hCθ⟩ ↦ ⟨θ, hbox, t, ⟨hCθ, hval⟩, rfl⟩⟩
    rw [← hproj_eq]
    exact isClosedMap_snd_of_compactSpace Z hZ_closed
  have h_effros : MeasureTheory.IsEffrosMeasurable Φ := by
    intro U hU
    by_cases hUc : Uᶜ.Nonempty
    · let C : ℕ → Set (A → ℝ) := fun n ↦ {y : A → ℝ | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist y Uᶜ}
      have hU_eq : U = ⋃ n : ℕ, C n := by
        ext y
        simp only [Set.mem_iUnion, C, Set.mem_ofPred_eq]
        have hy_open : y ∈ U ↔ 0 < Metric.infDist y Uᶜ := by
          have hcl_compl : closure Uᶜ = Uᶜ := (isClosed_compl_iff.mpr hU).closure_eq
          rw [← Metric.infDist_pos_iff_notMem_closure hUc, hcl_compl, notMem_compl_iff]
        rw [hy_open]
        refine ⟨fun hpos ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (Metric.infDist y Uᶜ)⁻¹
        have hn1 : (Metric.infDist y Uᶜ)⁻¹ < (n : ℝ) + 1 := by linarith
        exact ⟨n, (inv_le_comm₀ hpos (by positivity)).mp hn1.le⟩
      rw [hU_eq, SetValuedMap.preimage_iUnion]
      exact MeasurableSet.iUnion fun n ↦
        (h_pre_closed (C n)
          (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))).measurableSet
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
      rw [hUc, SetValuedMap.preimage_univ, SetValuedMap.dom_eq_univ_of_nonempty h_ne]
      exact MeasurableSet.univ
  obtain ⟨θ_sel, hθ_meas, hθ_mem⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable h_ne h_closed h_effros
  refine ⟨θ_sel, hθ_meas, fun t ht ↦ ?_⟩
  have hτ_eq : τ t = t := by dsimp only [τ]; rw [max_eq_left ht.1, min_eq_left ht.2]
  simpa [Φ, hτ_eq] using hθ_mem t

/-- Interval integrability on `[0, 1]` of the partial time derivative
`r ↦ deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r` along any measurable compact-box maximizer
selection `θ_sel`. -/
lemma intervalIntegrable_deriv_fkInterpObj_sel [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    {θ_sel : ℝ → A → ℝ} (hθ_meas : Measurable θ_sel)
    (hθ_sel : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ_sel t ∈ fkMaximizers p p_hat φ z k δ t) :
    IntervalIntegrable (fun r ↦ deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r) volume 0 1 := by
  have hB_meas : ∀ s : ℝ, Measurable (fun r : ℝ ↦ fkInterpMoment p p_hat φ z k (θ_sel r) s) :=
    fun s ↦ by
      have hcont : Continuous (fun θ : A → ℝ ↦ fkInterpMoment p p_hat φ z k θ s) := by
        simp_rw [fkInterpMoment_def, expect_def]
        exact continuous_sum_finset_env Finset.univ fun a _ ↦
          continuous_sum_finset_env Finset.univ fun x _ ↦
            continuous_const.mul ((((continuous_apply a).sub continuous_const).max
              continuous_const).rpow_const fun _ ↦ Or.inr (fkConjExp_pos hk).le)
      exact hcont.measurable.comp hθ_meas
  have hset_meas : MeasurableSet {r : ℝ |
      fkInterpMoment p p_hat φ z k (θ_sel r) 0 = 0 ∧
        fkInterpMoment p p_hat φ z k (θ_sel r) 1 = 0} :=
    (hB_meas 0 (measurableSet_singleton 0)).inter (hB_meas 1 (measurableSet_singleton 0))
  have hbranch_meas : Measurable (fun r : ℝ ↦
      -(fkDualCoeff A k δ / fkConjExp k) *
        (r * fkInterpMoment p p_hat φ z k (θ_sel r) 1 +
          (1 - r) * fkInterpMoment p p_hat φ z k (θ_sel r) 0) ^ (1 / fkConjExp k - 1) *
        (fkInterpMoment p p_hat φ z k (θ_sel r) 1 -
          fkInterpMoment p p_hat φ z k (θ_sel r) 0)) :=
    (measurable_const.mul (((measurable_id.mul (hB_meas 1)).add
      ((measurable_const.sub measurable_id).mul (hB_meas 0))).pow_const _)).mul
      ((hB_meas 1).sub (hB_meas 0))
  have hform_meas : Measurable (fun r : ℝ ↦ fkInterpObjDeriv p p_hat φ z k δ (θ_sel r) r) :=
    Measurable.ite hset_meas measurable_const hbranch_meas
  have hform_int : IntervalIntegrable (fun r : ℝ ↦
      fkInterpObjDeriv p p_hat φ z k δ (θ_sel r) r) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
      hform_meas.aestronglyMeasurable (fkEnvelopeBound p p_hat φ z k δ η) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs]
    exact (hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel
      (mem_fkMaximizers_iff.mp (hθ_sel r ⟨hr.1.le, hr.2⟩)).1 ⟨hr.1.le, hr.2⟩).2
  refine hform_int.congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one]
  have hne1 : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with r hr _
  exact (hasDerivAt_fkInterpObj_and_bound hp hp_hat φ z hk hδ hη h_lb h_rel
    (mem_fkMaximizers_iff.mp (hθ_sel r ⟨hr.1.le, hr.2⟩)).1 ⟨hr.1.le, hr.2⟩).1.deriv.symm

/-- Integral envelope theorem for the coupled `f_k`-dual value function: along any measurable
maximizer selection `θ_sel t ∈ fkMaximizers p p_hat φ z k δ t`, the dual value satisfies
`G(1) = G(0) + ∫ r in 0..1, deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r`. -/
theorem lem_s_rec_fk_envelope_theorem [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {φ : A → ℝ} (hφ : IsProbDist φ) (z : A → S → ℝ)
    {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    {θ_sel : ℝ → A → ℝ} (hθ_meas : Measurable θ_sel)
    (hθ_sel : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ_sel t ∈ fkMaximizers p p_hat φ z k δ t) :
    fkInterpVal p p_hat φ z k δ 1 =
      fkInterpVal p p_hat φ z k δ 0 +
        ∫ r in (0 : ℝ)..1, deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r := by
  have hint_sel := intervalIntegrable_deriv_fkInterpObj_sel hp hp_hat φ z hk hδ hη h_lb h_rel
    hθ_meas hθ_sel
  have hcond := (lem_s_rec_fk_envelope_conditions hp hp_hat hφ z hk hδ hη h_lb h_rel).2.1
  let G := fkInterpVal p p_hat φ z k δ
  let B_nn : ℝ≥0 := ⟨fkEnvelopeBound p p_hat φ z k δ η, fkEnvelopeBound_nonneg hp φ z hk hδ hη⟩
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hG_lip : LipschitzOnWith B_nn G (Set.uIcc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t₁ ht₁ t₂ ht₂
    rw [huIcc] at ht₁ ht₂
    have hbound : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
        G s₁ - G s₂ ≤ (B_nn : ℝ) * dist s₁ s₂ := fun s₁ hs₁ s₂ hs₂ ↦ by
      have hθ₁ := mem_fkMaximizers_iff.mp (hθ_sel s₁ hs₁)
      have hθ₂ := mem_fkMaximizers_iff.mp (hθ_sel s₂ hs₂)
      have hG₁ := fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ hs₁
        (hθ_sel s₁ hs₁)
      have hG₂ := fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ hs₂
        (hθ_sel s₂ hs₂)
      have hle₂ : fkInterpObj p p_hat φ z k δ (θ_sel s₁) s₂ ≤ G s₂ := by
        dsimp only [G]; rw [← hG₂]; exact hθ₂.2 (θ_sel s₁) hθ₁.1
      have hs₁_u : s₁ ∈ Set.uIcc (0 : ℝ) 1 := by rwa [huIcc]
      have hs₂_u : s₂ ∈ Set.uIcc (0 : ℝ) 1 := by rwa [huIcc]
      have hlip₁ := (lipschitzOnWith_iff_dist_le_mul.mp
        (lipschitzOnWith_fkInterpObj hp hp_hat φ z hk hδ hη h_lb h_rel hθ₁.1)) s₁ hs₁_u s₂ hs₂_u
      rw [Real.dist_eq] at hlip₁
      calc
        G s₁ - G s₂ ≤ fkInterpObj p p_hat φ z k δ (θ_sel s₁) s₁ -
            fkInterpObj p p_hat φ z k δ (θ_sel s₁) s₂ := by dsimp only [G] at hle₂ ⊢; linarith
        _ ≤ |fkInterpObj p p_hat φ z k δ (θ_sel s₁) s₁ -
            fkInterpObj p p_hat φ z k δ (θ_sel s₁) s₂| := le_abs_self _
        _ ≤ (B_nn : ℝ) * dist s₁ s₂ := hlip₁
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, hbound t₁ ht₁ t₂ ht₂⟩
    have h21 := hbound t₂ ht₂ t₁ ht₁
    rw [dist_comm] at h21
    linarith
  have hG_ac : AbsolutelyContinuousOnInterval G 0 1 := hG_lip.absolutelyContinuousOnInterval
  have hftc := hG_ac.integral_deriv_eq_sub
  have hint_G : IntervalIntegrable (deriv G) volume 0 1 := hG_ac.intervalIntegrable_deriv
  have hae_diff := hG_ac.ae_differentiableAt
  have hne1 : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := by rw [ae_iff]; simp
  have hsub_zero : (∫ r in (0 : ℝ)..1, deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r) -
      ∫ r in (0 : ℝ)..1, deriv G r = 0 := by
    rw [← intervalIntegral.integral_sub hint_sel hint_G]
    have hae0 : ∀ᵐ r : ℝ ∂volume, r ∈ Set.uIoc (0 : ℝ) 1 →
        (deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r - deriv G r) = (0 : ℝ) := by
      filter_upwards [hae_diff, hne1] with r hr_diff hr1 hr_mem
      rw [Set.uIoc_of_le zero_le_one] at hr_mem
      have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr1⟩
      have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr_ioo.1.le, hr_ioo.2.le⟩
      have hr_uicc : r ∈ Set.uIcc (0 : ℝ) 1 := by rwa [huIcc]
      have hG_diff : DifferentiableAt ℝ G r := hr_diff hr_uicc
      have hf_diff : DifferentiableAt ℝ (fkInterpObj p p_hat φ z k δ (θ_sel r)) r :=
        ((hcond (θ_sel r) (mem_fkMaximizers_iff.mp (hθ_sel r hr_icc)).1).2.1 r hr_ioo
          ).differentiableAt (Ioo_mem_nhds hr_ioo.1 hr_ioo.2)
      let d : ℝ → ℝ := fkInterpObj p p_hat φ z k δ (θ_sel r) - G
      have hd_max : IsLocalMax d r := by
        filter_upwards [Icc_mem_nhds hr_ioo.1 hr_ioo.2] with s hs
        have hGs := fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ hs
          (hθ_sel s hs)
        have hGr := fkInterpObj_eq_fkInterpVal_of_mem_fkMaximizers hp hp_hat φ z hk hδ hr_icc
          (hθ_sel r hr_icc)
        have hle : fkInterpObj p p_hat φ z k δ (θ_sel r) s ≤ G s := by
          dsimp only [G]; rw [← hGs]
          exact (mem_fkMaximizers_iff.mp (hθ_sel s hs)).2 (θ_sel r)
            (mem_fkMaximizers_iff.mp (hθ_sel r hr_icc)).1
        change fkInterpObj p p_hat φ z k δ (θ_sel r) s - G s ≤
          fkInterpObj p p_hat φ z k δ (θ_sel r) r - G r
        dsimp only [G] at hle ⊢
        linarith
      have hd_deriv : deriv d r =
          deriv (fkInterpObj p p_hat φ z k δ (θ_sel r)) r - deriv G r :=
        (hf_diff.hasDerivAt.sub hG_diff.hasDerivAt).deriv
      have hd0 : deriv d r = 0 := hd_max.deriv_eq_zero
      linarith
    simpa using intervalIntegral.integral_congr_ae hae0
  dsimp only [G] at hftc hsub_zero
  linarith

end EnvelopeTheorem

/-! ### 3. Coordinatewise First-Order Optimality and Derivative Span Bounds -/

section FirstOrderAndDerivativeBound

variable {S A : Type*}

private lemma hasDerivAt_max_zero_rpow_env {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max x 0 ^ p) (p * max r 0 ^ (p - 1)) r := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hev : (fun x : ℝ ↦ max x 0 ^ p) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr_neg] with x (hx : x < 0)
      rw [max_eq_right hx.le, Real.zero_rpow (by linarith)]
    rw [max_eq_right hr_neg.le, Real.zero_rpow (by linarith), mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have htend0 : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hcont.tendsto 0
    refine (squeeze_zero_norm (fun t : ℝ ↦ ?_) htend0).mono_left nhdsWithin_le_nhds
    simp only [smul_eq_mul, zero_add, max_self, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht_np | ht_pos
    · rw [max_eq_right ht_np, Real.zero_rpow (by linarith), mul_zero, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg t) _
    · rw [max_eq_left ht_pos.le, abs_of_pos (mul_pos (inv_pos.mpr ht_pos)
        (Real.rpow_pos_of_pos ht_pos p)), abs_of_pos ht_pos,
        Real.rpow_sub_one ht_pos.ne', div_eq_inv_mul]
  · have hev : (fun x : ℝ ↦ max x 0 ^ p) =ᶠ[𝓝 r] fun x ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hr_pos] with x (hx : 0 < x)
      rw [max_eq_left hx.le]
    rw [max_eq_left hr_pos.le]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr_pos.ne')).congr_of_eventuallyEq hev

/-- Coordinatewise first-order optimality condition for any compact-box maximizer `θ_star` of the
interpolated `f_k`-dual objective at `t ∈ [0, 1]` whenever `fkInterpMoment ... θ_star t > 0`. -/
theorem lem_s_rec_fk_first_order_condition [Fintype S] [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    (φ : A → ℝ) (z : A → S → ℝ) {k δ t : ℝ} (hk : 1 < k) (hδ : 0 < δ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {θ_star : A → ℝ}
    (hθ_star : θ_star ∈ fkMaximizers p p_hat φ z k δ t)
    (hB_pos : 0 < fkInterpMoment p p_hat φ z k θ_star t) (a : A) :
    1 = fkDualCoeff A k δ *
        fkInterpMoment p p_hat φ z k θ_star t ^ (1 / fkConjExp k - 1) *
        expect (interpDist p p_hat t a)
          (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (fkConjExp k - 1)) := by
  classical
  have hks_gt1 : 1 < fkConjExp k := fkConjExp_gt_one hk
  have hks_pos : 0 < fkConjExp k := fkConjExp_pos hk
  have hglobal := (exists_fkMaximizers_and_global_le hp hp_hat φ z hk hδ ht).2 θ_star hθ_star
  let g_a : ℝ → ℝ := fun u ↦
    fkInterpObj p p_hat φ z k δ (Function.update θ_star a (θ_star a + u)) t
  have hg_max : IsLocalMax g_a 0 := Filter.Eventually.of_forall fun u ↦ by
    simpa [g_a] using hglobal (Function.update θ_star a (θ_star a + u))
  have hlin_d : HasDerivAt
      (fun u : ℝ ↦ ∑ b : A, Function.update θ_star a (θ_star a + u) b) 1 0 := by
    have heq : (fun u : ℝ ↦ ∑ b : A, Function.update θ_star a (θ_star a + u) b) =
        fun u ↦ (∑ b ∈ Finset.univ.erase a, θ_star b) + (θ_star a + u) := by
      ext u
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), Function.update_self,
        Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.ne_of_mem_erase hb) _ _,
        add_comm]
    rw [heq]
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (θ_star a)).const_add
      (∑ b ∈ Finset.univ.erase a, θ_star b)
  have hBa_d : HasDerivAt
      (fun u : ℝ ↦ fkInterpMoment p p_hat φ z k (Function.update θ_star a (θ_star a + u)) t)
      (fkConjExp k * expect (interpDist p p_hat t a)
        (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (fkConjExp k - 1))) 0 := by
    have heq : (fun u : ℝ ↦
        fkInterpMoment p p_hat φ z k (Function.update θ_star a (θ_star a + u)) t) =
        fun u ↦ (∑ b ∈ Finset.univ.erase a, expect (interpDist p p_hat t b)
          (fun x ↦ max (θ_star b - φ b * z b x) 0 ^ fkConjExp k)) +
          expect (interpDist p p_hat t a)
            (fun x ↦ max (θ_star a + u - φ a * z a x) 0 ^ fkConjExp k) := by
      ext u
      rw [fkInterpMoment_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        Function.update_self]
      have her : ∑ b ∈ Finset.univ.erase a, expect (interpDist p p_hat t b)
          (fun x ↦ max (Function.update θ_star a (θ_star a + u) b - φ b * z b x) 0
            ^ fkConjExp k) =
          ∑ b ∈ Finset.univ.erase a, expect (interpDist p p_hat t b)
            (fun x ↦ max (θ_star b - φ b * z b x) 0 ^ fkConjExp k) :=
        Finset.sum_congr rfl fun b hb ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
      rw [her, add_comm]
    rw [heq, expect_def, Finset.mul_sum]
    have hsum_d : HasDerivAt
        (fun u : ℝ ↦ ∑ x : S,
          interpDist p p_hat t a x * max (θ_star a + u - φ a * z a x) 0 ^ fkConjExp k)
        (∑ x : S, fkConjExp k *
          (interpDist p p_hat t a x *
            max (θ_star a - φ a * z a x) 0 ^ (fkConjExp k - 1))) 0 := by
      have hterm_d : ∀ x ∈ (Finset.univ : Finset S),
          HasDerivAt
            (fun u : ℝ ↦
              interpDist p p_hat t a x * max (θ_star a + u - φ a * z a x) 0 ^ fkConjExp k)
            (fkConjExp k *
              (interpDist p p_hat t a x *
                max (θ_star a - φ a * z a x) 0 ^ (fkConjExp k - 1))) 0 := fun x _ ↦ by
        have hsh : HasDerivAt (fun u : ℝ ↦ (θ_star a - φ a * z a x) + u) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (θ_star a - φ a * z a x)
        have hcp :=
          (hasDerivAt_max_zero_rpow_env hks_gt1 ((θ_star a - φ a * z a x) + 0)).comp 0 hsh
        have hfn : ((fun w : ℝ ↦ max w 0 ^ fkConjExp k) ∘
            fun u : ℝ ↦ (θ_star a - φ a * z a x) + u) =
            fun u : ℝ ↦ max (θ_star a + u - φ a * z a x) 0 ^ fkConjExp k := by
          ext u; simp [sub_eq_add_neg, add_assoc, add_comm u]
        rw [hfn, add_zero, mul_one] at hcp
        convert hcp.const_mul (interpDist p p_hat t a x) using 1
        ring
      have hfn_sum : (fun u : ℝ ↦ ∑ x : S,
          interpDist p p_hat t a x * max (θ_star a + u - φ a * z a x) 0 ^ fkConjExp k) =
          ∑ x : S, fun u : ℝ ↦
            interpDist p p_hat t a x * max (θ_star a + u - φ a * z a x) 0 ^ fkConjExp k := by
        ext u; simp [Finset.sum_apply]
      rw [hfn_sum]
      exact HasDerivAt.sum hterm_d
    simpa [expect_def, Finset.mul_sum] using hsum_d.const_add
      (∑ b ∈ Finset.univ.erase a, expect (interpDist p p_hat t b)
        (fun x ↦ max (θ_star b - φ b * z b x) 0 ^ fkConjExp k))
  have hB0_eq : fkInterpMoment p p_hat φ z k (Function.update θ_star a (θ_star a + 0)) t =
      fkInterpMoment p p_hat φ z k θ_star t := by simp
  have hB0_ne : fkInterpMoment p p_hat φ z k (Function.update θ_star a (θ_star a + 0)) t ≠ 0 := by
    rw [hB0_eq]; exact hB_pos.ne'
  have hrpow_d := hBa_d.rpow_const (p := 1 / fkConjExp k) (Or.inl hB0_ne)
  have hderiv_g : HasDerivAt g_a
      (1 - fkDualCoeff A k δ *
        fkInterpMoment p p_hat φ z k θ_star t ^ (1 / fkConjExp k - 1) *
        expect (interpDist p p_hat t a)
          (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (fkConjExp k - 1))) 0 := by
    have hg_eq : g_a = fun u : ℝ ↦
        (∑ b : A, Function.update θ_star a (θ_star a + u) b) -
          fkDualCoeff A k δ * fkInterpMoment p p_hat φ z k
            (Function.update θ_star a (θ_star a + u)) t ^ (1 / fkConjExp k) :=
      funext fun u ↦ fkInterpObj_def p p_hat φ z k δ _ t
    rw [hg_eq]
    convert hlin_d.sub (hrpow_d.const_mul (fkDualCoeff A k δ)) using 1
    rw [hB0_eq]; field_simp [hks_pos.ne']
  linarith [hg_max.hasDerivAt_eq_zero hderiv_g]

private lemma rpow_sub_rpow_le_mul_sub {p u v : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (huv : u ≤ v) :
    v ^ p - u ^ p ≤ p * v ^ (p - 1) * (v - u) := by
  rcases eq_or_lt_of_le (hu.trans huv) with hv0 | hv_pos
  · have hu0 : u = 0 := le_antisymm (huv.trans hv0.symm.le) hu
    simp [← hv0, hu0]
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hgen := fkGen_nonneg hp (div_nonneg hu hv_pos.le)
    rw [fkGen_def, div_nonneg_iff] at hgen
    have hnum : 0 ≤ (u / v) ^ p - p * (u / v) + p - 1 :=
      (hgen.resolve_right fun h ↦ not_lt_of_ge h.2 (mul_pos hp0 hp1)).1
    have h1 : 1 - (u / v) ^ p ≤ p * (1 - u / v) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hv_pos p).le
    have hlhs : v ^ p * (1 - (u / v) ^ p) = v ^ p - u ^ p := by
      rw [mul_sub, mul_one, Real.div_rpow hu hv_pos.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hv_pos p).ne']
    have hrhs : v ^ p * (p * (1 - u / v)) = p * v ^ (p - 1) * (v - u) := by
      have hvp : v ^ p = v ^ (p - 1) * v := by
        rw [← Real.rpow_add_one hv_pos.ne', sub_add_cancel]
      calc
        v ^ p * (p * (1 - u / v)) = p * v ^ (p - 1) * (v * (1 - u / v)) := by rw [hvp]; ring
        _ = p * v ^ (p - 1) * (v - u) := by
            congr 1; rw [mul_sub, mul_one, mul_div_cancel₀ _ hv_pos.ne']
    linarith

/-- Sharp perturbation derivative bound for general action-indexed payoff vectors `z : A → S → ℝ`:
at any interior `t ∈ (0, 1)` and compact-box maximizer `θ_star ∈ fkMaximizers p p_hat φ z k δ t`,
the time derivative of `fkInterpObj` is bounded by `2 η ∑_a φ(a) Span(z_a)` and hence by
`2 η max_a Span(z_a)`. -/
theorem lem_s_rec_fk_perturbation_derivative_bound_z [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {φ : A → ℝ} (hφ : IsProbDist φ) (z : A → S → ℝ)
    {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {θ_star : A → ℝ}
    (hθ_star : θ_star ∈ fkMaximizers p p_hat φ z k δ t) :
    |deriv (fkInterpObj p p_hat φ z k δ θ_star) t| ≤
        2 * η * ∑ a : A, φ a * spanNorm (z a) ∧
      2 * η * (∑ a : A, φ a * spanNorm (z a)) ≤
        2 * η * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ spanNorm (z a)) := by
  have hsum_le_sup : 2 * η * (∑ a : A, φ a * spanNorm (z a)) ≤
      2 * η * Finset.univ.sup' Finset.univ_nonempty (fun a ↦ spanNorm (z a)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ∑ a : A, φ a * spanNorm (z a)
        ≤ ∑ a : A, φ a * Finset.univ.sup' Finset.univ_nonempty (fun b ↦ spanNorm (z b)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b ↦ spanNorm (z b)) (Finset.mem_univ a)) (hφ.nonneg a)
      _ = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ spanNorm (z b)) := by
          rw [← Finset.sum_mul, hφ.sum_eq_one, one_mul]
  refine ⟨?_, hsum_le_sup⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hBt_nn := fkInterpMoment_nonneg hp hp_hat φ z k θ_star ht_icc
  have hderiv_form := ((lem_s_rec_fk_envelope_conditions hp hp_hat hφ z hk hδ hη h_lb
    h_rel).2.1 θ_star (mem_fkMaximizers_iff.mp hθ_star).1).2.2 t ht
  rcases eq_or_lt_of_le hBt_nn with hBt0 | hBt_pos
  · have hB0_nn := fkInterpMoment_nonneg hp hp_hat φ z k θ_star ⟨le_rfl, zero_le_one⟩
    have hB1_nn := fkInterpMoment_nonneg hp hp_hat φ z k θ_star ⟨zero_le_one, le_rfl⟩
    have haff := fkInterpMoment_eq_affine p p_hat φ z k θ_star t
    rw [← hBt0] at haff
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hzero : fkInterpMoment p p_hat φ z k θ_star 0 = 0 ∧
        fkInterpMoment p p_hat φ z k θ_star 1 = 0 :=
      ⟨by nlinarith, by nlinarith⟩
    rw [hderiv_form, ite_eq_left hzero]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hφ.nonneg a) (spanNorm_nonneg (z a)))
  · have hnot_zero : ¬ (fkInterpMoment p p_hat φ z k θ_star 0 = 0 ∧
        fkInterpMoment p p_hat φ z k θ_star 1 = 0) := by
      rintro ⟨h0, h1⟩
      have haff := fkInterpMoment_eq_affine p p_hat φ z k θ_star t
      rw [h0, h1, mul_zero, mul_zero, add_zero] at haff
      exact hBt_pos.ne' haff
    rw [hderiv_form, ite_eq_right hnot_zero, ← fkInterpMoment_eq_affine]
    let ks := fkConjExp k
    let c := fkDualCoeff A k δ
    let M := fkSupportMax p p_hat φ z
    have hks_gt1 : 1 < ks := fkConjExp_gt_one hk
    have hks_pos : 0 < ks := fkConjExp_pos hk
    have hc_pos : 0 < c := fkDualCoeff_pos hk hδ
    have hdiff_center : fkInterpMoment p p_hat φ z k θ_star 1 -
        fkInterpMoment p p_hat φ z k θ_star 0 =
        ∑ a : A, ∑ x : S, (p_hat a x - p a x) *
          (max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks) := by
      rw [fkInterpMoment_def, fkInterpMoment_def, interpDist_one, interpDist_zero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconst0 : (∑ x : S, (p_hat a x - p a x) * (max (θ_star a - M a) 0 ^ ks)) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, (hp_hat a).sum_eq_one, (hp a).sum_eq_one,
          sub_self, zero_mul]
      rw [expect_def, expect_def, ← Finset.sum_sub_distrib]
      calc
        ∑ x : S, (p_hat a x * max (θ_star a - φ a * z a x) 0 ^ ks -
            p a x * max (θ_star a - φ a * z a x) 0 ^ ks)
          = (∑ x : S, (p_hat a x - p a x) * max (θ_star a - φ a * z a x) 0 ^ ks) -
              ∑ x : S, (p_hat a x - p a x) * (max (θ_star a - M a) 0 ^ ks) := by
              rw [hconst0, sub_zero]
              exact Finset.sum_congr rfl fun x _ ↦ (sub_mul _ _ _).symm
        _ = ∑ x : S, (p_hat a x - p a x) *
              (max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ (mul_sub _ _ _).symm
    have hpt_term : ∀ a : A, ∀ x : S,
        interpDist p p_hat t a x *
          |max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks| ≤
        interpDist p p_hat t a x *
          (ks * max (θ_star a - φ a * z a x) 0 ^ (ks - 1) * (φ a * spanNorm (z a))) := by
      intro a x
      have hprob := isProbDist_interpDist hp hp_hat ht_icc a
      rcases eq_or_lt_of_le (hprob.nonneg x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · have hx := mem_fkUnionSupport_of_interpDist_pos hp hp_hat hpos
        have hzM := le_fkSupportMax_of_mem (φ := φ) (z := z) hx
        obtain ⟨x_max, _, hx_max_eq⟩ := exists_mem_eq_fkSupportMax (p_hat := p_hat) hp φ z a
        have hu_nn : 0 ≤ max (θ_star a - M a) 0 := le_max_right _ _
        have huv : max (θ_star a - M a) 0 ≤ max (θ_star a - φ a * z a x) 0 :=
          max_le_max_right 0 (by dsimp only [M]; linarith)
        have hrpow_le : max (θ_star a - M a) 0 ^ ks ≤ max (θ_star a - φ a * z a x) 0 ^ ks :=
          Real.rpow_le_rpow hu_nn huv hks_pos.le
        have hgap_u : max (θ_star a - φ a * z a x) 0 - max (θ_star a - M a) 0 ≤
            φ a * spanNorm (z a) := by
          have hmax_sub : max (θ_star a - φ a * z a x) 0 - max (θ_star a - M a) 0 ≤
              M a - φ a * z a x := by
            rcases le_or_gt (θ_star a - φ a * z a x) 0 with hnp | hgt
            · rw [max_eq_right hnp, max_eq_right (by dsimp only [M]; linarith), sub_zero]
              dsimp only [M]; linarith
            · rw [max_eq_left hgt.le]; linarith [le_max_left (θ_star a - M a) 0]
          have hM_sub : M a - φ a * z a x ≤ φ a * spanNorm (z a) := by
            dsimp only [M]; rw [← hx_max_eq, ← mul_sub]
            exact mul_le_mul_of_nonneg_left (sub_le_spanNorm (z a) x_max x) (hφ.nonneg a)
          exact hmax_sub.trans hM_sub
        have hmvt := rpow_sub_rpow_le_mul_sub hks_gt1 hu_nn huv
        have hbound_x : |max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks| ≤
            ks * max (θ_star a - φ a * z a x) 0 ^ (ks - 1) * (φ a * spanNorm (z a)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hrpow_le)]
          exact hmvt.trans (mul_le_mul_of_nonneg_left hgap_u
            (mul_nonneg hks_pos.le (Real.rpow_nonneg (le_max_right _ _) _)))
        exact mul_le_mul_of_nonneg_left hbound_x hpos.le
    have hdiff_bound : |fkInterpMoment p p_hat φ z k θ_star 1 -
        fkInterpMoment p p_hat φ z k θ_star 0| ≤
        2 * η * ks * ∑ a : A,
          expect (interpDist p p_hat t a)
            (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (ks - 1)) * (φ a * spanNorm (z a)) := by
      rw [hdiff_center]
      calc
        |∑ a : A, ∑ x : S, (p_hat a x - p a x) *
            (max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks)|
          ≤ ∑ a : A, ∑ x : S, |p_hat a x - p a x| *
              |max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
            rw [abs_mul]
        _ ≤ ∑ a : A, ∑ x : S, (2 * η * interpDist p p_hat t a x) *
              |max (θ_star a - φ a * z a x) 0 ^ ks - max (θ_star a - M a) 0 ^ ks| :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_right (h_rel t ht a x) (abs_nonneg _)
        _ ≤ ∑ a : A, ∑ x : S, 2 * η * (interpDist p p_hat t a x *
              (ks * max (θ_star a - φ a * z a x) 0 ^ (ks - 1) * (φ a * spanNorm (z a)))) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun x _ ↦ by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (hpt_term a x) (by positivity)
        _ = 2 * η * ks * ∑ a : A,
              expect (interpDist p p_hat t a)
                (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (ks - 1)) * (φ a * spanNorm (z a)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [expect_def, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hfoc : ∀ a : A, c * fkInterpMoment p p_hat φ z k θ_star t ^ (1 / ks - 1) *
        expect (interpDist p p_hat t a)
          (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (ks - 1)) = 1 :=
      fun a ↦ (lem_s_rec_fk_first_order_condition hp hp_hat φ z hk hδ ht_icc hθ_star hBt_pos a).symm
    calc
      (c / ks) * fkInterpMoment p p_hat φ z k θ_star t ^ (1 / ks - 1) *
          |fkInterpMoment p p_hat φ z k θ_star 1 - fkInterpMoment p p_hat φ z k θ_star 0|
        ≤ (c / ks) * fkInterpMoment p p_hat φ z k θ_star t ^ (1 / ks - 1) *
            (2 * η * ks * ∑ a : A,
              expect (interpDist p p_hat t a)
                (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (ks - 1)) * (φ a * spanNorm (z a))) :=
          mul_le_mul_of_nonneg_left hdiff_bound
            (mul_nonneg (div_pos hc_pos hks_pos).le (Real.rpow_pos_of_pos hBt_pos _).le)
      _ = 2 * η * ∑ a : A,
            (c * fkInterpMoment p p_hat φ z k θ_star t ^ (1 / ks - 1) *
              expect (interpDist p p_hat t a)
                (fun x ↦ max (θ_star a - φ a * z a x) 0 ^ (ks - 1))) * (φ a * spanNorm (z a)) := by
          have hc_ks : (c / ks) * fkInterpMoment p p_hat φ z k θ_star t ^ (1 / ks - 1) *
              (2 * η * ks) =
              2 * η * (c * fkInterpMoment p p_hat φ z k θ_star t ^ (1 / ks - 1)) := by
            field_simp [hks_pos.ne']
          rw [← mul_assoc, hc_ks, mul_assoc, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = 2 * η * ∑ a : A, φ a * spanNorm (z a) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hfoc a, one_mul]

/-- Perturbation derivative bound specialized to the discounted Bellman stage payoff
`z := stagePayoff r γ v s`: at any interior `t ∈ (0, 1)` and compact-box maximizer `θ_star`,
`|deriv (fkInterpObj ...) t| ≤ 2 η max_a Span(z_{s,a}) ≤ 2 η (1 + Span(v))`. -/
theorem lem_s_rec_fk_perturbation_derivative_bound [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A]
    {p p_hat : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (hp_hat : ∀ a, IsProbDist (p_hat a))
    {φ : A → ℝ} (hφ : IsProbDist φ) {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (v : S → ℝ) (s : S)
    {k δ η : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hη : 0 ≤ η)
    (h_lb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x, (1 / 2 : ℝ) * p a x ≤ interpDist p p_hat t a x)
    (h_rel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |p_hat a x - p a x| ≤ 2 * η * interpDist p p_hat t a x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {θ_star : A → ℝ}
    (hθ_star : θ_star ∈ fkMaximizers p p_hat φ (stagePayoff r γ v s) k δ t) :
    |deriv (fkInterpObj p p_hat φ (stagePayoff r γ v s) k δ θ_star) t| ≤
        2 * η * Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ spanNorm (stagePayoff r γ v s a)) ∧
      2 * η * Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ spanNorm (stagePayoff r γ v s a)) ≤
        2 * η * (1 + spanNorm v) := by
  obtain ⟨h1, h2⟩ := lem_s_rec_fk_perturbation_derivative_bound_z hp hp_hat hφ
    (stagePayoff r γ v s) hk hδ hη h_lb h_rel ht hθ_star
  refine ⟨h1.trans h2, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ spanNorm_stagePayoff_le hr hγ₀ hγ₁ v s a

end FirstOrderAndDerivativeBound

/-! ### 4. SA- and S-Rectangular `f_k`-Divergence Bellman Perturbation Bounds -/

section PerturbationCorollaries

variable {S A : Type*}

private lemma fkGen_eq_zero_iff {k t : ℝ} (hk : 1 < k) (ht : 0 ≤ t) :
    fkGen k t = 0 ↔ t = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by rw [h1, fkGen_one]⟩
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  rw [fkGen_def, div_eq_zero_iff] at h0
  have hnum : t ^ k - k * t + k - 1 = 0 := h0.resolve_right (mul_pos hk0 hk1).ne'
  have hd_pos : ∀ {u : ℝ}, 0 < u →
      HasDerivAt (fun x : ℝ ↦ x ^ k - k * x + k - 1) (k * u ^ (k - 1) - k) u := fun {u} hu ↦ by
    have h1 := Real.hasDerivAt_rpow_const (x := u) (p := k) (Or.inl hu.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ k * x) k u := by simpa using (hasDerivAt_id u).const_mul k
    exact ((h1.sub h2).add_const k).sub_const 1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Real.zero_rpow hk0.ne', mul_zero, sub_zero, zero_add] at hnum; linarith
  · rcases lt_trichotomy t 1 with ht_lt1 | h_eq | ht_gt1
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun x : ℝ ↦ x ^ k - k * x + k - 1) (fun u : ℝ ↦ k * u ^ (k - 1) - k) ht_lt1
        (fun u hu ↦ (hd_pos (lt_of_lt_of_le ht_pos hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hd_pos (ht_pos.trans hu.1))
      have hc_rpow : c ^ (k - 1) < 1 := Real.rpow_lt_one (ht_pos.trans hc_mem.1).le hc_mem.2 hk1
      have hval1 : (1 : ℝ) ^ k - k * 1 + k - 1 = 0 := by rw [Real.one_rpow]; ring
      rw [hval1, hnum, sub_self, zero_div] at hc_eq
      nlinarith
    · exact h_eq
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun x : ℝ ↦ x ^ k - k * x + k - 1) (fun u : ℝ ↦ k * u ^ (k - 1) - k) ht_gt1
        (fun u hu ↦ (hd_pos (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hd_pos (zero_lt_one.trans hu.1))
      have hc_rpow : 1 < c ^ (k - 1) := Real.one_lt_rpow hc_mem.1 hk1
      have hval1 : (1 : ℝ) ^ k - k * 1 + k - 1 = 0 := by rw [Real.one_rpow]; ring
      rw [hnum, hval1, sub_self, zero_div] at hc_eq
      nlinarith

private lemma eq_of_fkDivDist_nonpos [Fintype S] {k : ℝ} (hk : 1 < k) {q p : S → ℝ}
    (hq : IsProbDist q) (hp : IsProbDist p) (hac : AbsCont q p) (hdiv : fkDivDist k q p ≤ 0) :
    q = p := by
  classical
  rw [fkDivDist_eq_sum_filter] at hdiv
  have hnn : ∀ x ∈ Finset.univ.filter (fun x : S ↦ 0 < p x),
      0 ≤ p x * fkGen k (q x / p x) := fun x hx ↦ by
    have hpx : 0 < p x := (Finset.mem_filter.mp hx).2
    exact mul_nonneg hpx.le (fkGen_nonneg hk (div_nonneg (hq.nonneg x) hpx.le))
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hdiv (Finset.sum_nonneg hnn))
  ext x
  rcases eq_or_lt_of_le (hp.nonneg x) with hp0 | hpx
  · rw [← hp0, absCont_iff.mp hac x hp0.symm]
  · have hterm := hall0 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩)
    have hgen0 : fkGen k (q x / p x) = 0 := (mul_eq_zero.mp hterm).resolve_left hpx.ne'
    exact (div_eq_one_iff_eq hpx.ne').mp
      ((fkGen_eq_zero_iff hk (div_nonneg (hq.nonneg x) hpx.le)).mp hgen0)

private lemma fkSASet_zero_eq_singleton [Fintype S] {k : ℝ} (hk : 1 < k)
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (s : S) :
    fkSASet k P 0 s = {P s} := by
  ext q_s
  rw [mem_fkSASet_iff, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ funext fun a ↦ ?_, ?_⟩
  · obtain ⟨hqa, haca, hdiva⟩ := mem_fkLocalSet_iff.mp (hq a)
    exact eq_of_fkDivDist_nonpos hk hqa (isTransitionKernel_iff.mp hP s a) haca hdiva
  · rintro rfl
    exact fun a ↦ center_mem_fkLocalSet k (isTransitionKernel_iff.mp hP s a) le_rfl

private lemma fkSSet_zero_eq_singleton [Fintype S] [Fintype A] {k : ℝ} (hk : 1 < k)
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (s : S) :
    fkSSet k P 0 s = {P s} := by
  ext q_s
  rw [mem_fkSSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hq, hsum⟩ ↦ funext fun a ↦ ?_, ?_⟩
  · rw [mul_zero] at hsum
    have hdiv_nn : ∀ b : A, 0 ≤ fkDivDist k (q_s b) (P s b) := fun b ↦ by
      classical
      rw [fkDivDist_eq_sum_filter]
      refine Finset.sum_nonneg fun x hx ↦ ?_
      have hpx : 0 < P s b x := (Finset.mem_filter.mp hx).2
      exact mul_nonneg hpx.le (fkGen_nonneg hk (div_nonneg ((hq b).1.nonneg x) hpx.le))
    have ha_le : fkDivDist k (q_s a) (P s a) ≤ 0 :=
      (Finset.single_le_sum (fun b _ ↦ hdiv_nn b) (Finset.mem_univ a)).trans hsum
    exact eq_of_fkDivDist_nonpos hk (hq a).1 (isTransitionKernel_iff.mp hP s a) (hq a).2 ha_le
  · rintro rfl
    exact ⟨fun a ↦ ⟨isTransitionKernel_iff.mp hP s a, absCont_refl _⟩,
      by simp only [fkDivDist_self, Finset.sum_const_zero, mul_zero, le_rfl]⟩

private lemma nonneg_eta_of_mem_goodEvent [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} {η : ℝ}
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (s : S) :
    0 ≤ η := by
  obtain ⟨a₀⟩ := (isStationaryPolicy_iff.mp hπ s).nonempty
  obtain ⟨s'₀, hs'₀⟩ := (isTransitionKernel_iff.mp hP s a₀).exists_pos
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ((mem_goodEvent_iff.mp hω) s a₀ s'₀)) hs'₀

private lemma goodEvent_interpDist_bounds [Fintype S]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P) {n : ℕ} {η : ℝ} (hη : η ≤ 1 / 2)
    {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η) (s : S) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      (1 / 2 : ℝ) * P s a x ≤ interpDist (P s) (empiricalKernel ω s) t a x) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      |empiricalKernel ω s a x - P s a x| ≤
        2 * η * interpDist (P s) (empiricalKernel ω s) t a x) := by
  have hlb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a x,
      (1 / 2 : ℝ) * P s a x ≤ interpDist (P s) (empiricalKernel ω s) t a x := fun t ht a x ↦ by
    have hrel := (mem_goodEvent_iff.mp hω) s a x
    have hlow : -(η * P s a x) ≤ empiricalKernel ω s a x - P s a x := neg_le_of_abs_le hrel
    have hηp_nn : 0 ≤ η * P s a x := (abs_nonneg _).trans hrel
    have hp_nn : 0 ≤ P s a x := (isTransitionKernel_iff.mp hP s a).nonneg x
    rw [interpDist_apply]; nlinarith [ht.1, ht.2]
  refine ⟨hlb, fun t ht a x ↦ ?_⟩
  have hrel := (mem_goodEvent_iff.mp hω) s a x
  rcases le_or_gt η 0 with hη_np | hη_pos
  · have hp_nn : 0 ≤ P s a x := (isTransitionKernel_iff.mp hP s a).nonneg x
    have hηp_np : η * P s a x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hη_np hp_nn
    have h0 : |empiricalKernel ω s a x - P s a x| = 0 :=
      le_antisymm (hrel.trans hηp_np) (abs_nonneg _)
    have heq_p : empiricalKernel ω s a x = P s a x := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hηp0 : η * P s a x = 0 := le_antisymm hηp_np ((abs_nonneg _).trans hrel)
    rw [h0, interpDist_apply, heq_p]
    nlinarith
  · calc
      |empiricalKernel ω s a x - P s a x| ≤ η * P s a x := hrel
      _ = 2 * η * ((1 / 2 : ℝ) * P s a x) := by ring
      _ ≤ 2 * η * interpDist (P s) (empiricalKernel ω s) t a x :=
          mul_le_mul_of_nonneg_left (hlb t ht a x) (by positivity)

private lemma center_perturbation_bound [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |(∑ a : A, π s a * expect (empiricalKernel ω s a) (stagePayoff r γ v s a)) -
      ∑ a : A, π s a * expect (P s a) (stagePayoff r γ v s a)| ≤
      2 * η * (1 + spanNorm v) := by
  have hη₀ : 0 ≤ η := nonneg_eta_of_mem_goodEvent hP hω hπ s
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
  have h1span_nn : 0 ≤ 1 + spanNorm v := by linarith [spanNorm_nonneg v]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ a : A, (π s a * expect (empiricalKernel ω s a) (stagePayoff r γ v s a) -
        π s a * expect (P s a) (stagePayoff r γ v s a))|
      ≤ ∑ a : A, π s a * |expect (empiricalKernel ω s a) (stagePayoff r γ v s a) -
          expect (P s a) (stagePayoff r γ v s a)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hπs.nonneg a)]
    _ ≤ ∑ a : A, π s a * ((η / 2) * (1 + spanNorm v)) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπs.nonneg a)
        have htv := lem_tv_span (isTransitionKernel_iff.mp hP_hat s a)
          (isTransitionKernel_iff.mp hP s a) (stagePayoff r γ v s a)
        exact htv.trans (mul_le_mul (finTvDist_empiricalKernel_le_of_mem_goodEvent hP hω s a)
          (spanNorm_stagePayoff_le hr hγ₀ hγ₁ v s a) (spanNorm_nonneg _) (by positivity))
    _ = (η / 2) * (1 + spanNorm v) := by rw [← Finset.sum_mul, hπs.sum_eq_one, one_mul]
    _ ≤ 2 * η * (1 + spanNorm v) := by nlinarith

/-- Fixed-policy SA-rectangular `f_k`-divergence Bellman perturbation bound on the good event
`goodEvent P n η` with `η ≤ 1 / 2`. -/
theorem cor_sa_rec_fk_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {k : ℝ} (hk : 1 < k) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : η ≤ 1 / 2) {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (fkSASet k (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (fkSASet k P δ) r γ π v s| ≤ 2 * η * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [sPolicyBellmanOp_apply, sPolicyBellmanOp_apply,
      fkSASet_zero_eq_singleton hk hP_hat s, fkSASet_zero_eq_singleton hk hP s,
      Set.image_singleton, Set.image_singleton, csInf_singleton, csInf_singleton]
    exact center_perturbation_bound hP hr hn hω hγ₀ hγ₁ hπ v s
  · have hη₀ : 0 ≤ η := nonneg_eta_of_mem_goodEvent hP hω hπ s
    have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
    obtain ⟨hlb_all, hrel_all⟩ := goodEvent_interpDist_bounds hP hη hω s
    rw [lem_sa_rec_fk_dual hk hδ_pos hP_hat r γ hπ v s,
      lem_sa_rec_fk_dual hk hδ_pos hP r γ hπ v s, ← Finset.sum_sub_distrib]
    have ha_bound : ∀ a : A,
        |sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
            expect (empiricalKernel ω s a)
              (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
              (1 / (k / (k - 1)))) '' Set.univ) -
          sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
            expect (P s a)
              (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
              (1 / (k / (k - 1)))) '' Set.univ)| ≤
          2 * η * (1 + spanNorm v) := fun a ↦ by
      let p_u : Unit → S → ℝ := fun _ ↦ P s a
      let p_hat_u : Unit → S → ℝ := fun _ ↦ empiricalKernel ω s a
      let φ_u : Unit → ℝ := fun _ ↦ 1
      let r_u : S → Unit → S → ℝ := fun s₁ _ s₂ ↦ r s₁ a s₂
      have hp_u : ∀ u : Unit, IsProbDist (p_u u) := fun _ ↦ isTransitionKernel_iff.mp hP s a
      have hp_hat_u : ∀ u : Unit, IsProbDist (p_hat_u u) :=
        fun _ ↦ isTransitionKernel_iff.mp hP_hat s a
      have hφ_u : IsProbDist φ_u := isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [φ_u]⟩
      have hr_u : IsRewardBounded r_u := fun s₁ _ s₂ ↦ isRewardBounded_iff.mp hr s₁ a s₂
      have hlb_u : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (u : Unit) (x : S),
          (1 / 2 : ℝ) * p_u u x ≤ interpDist p_u p_hat_u t u x := fun t ht _ x ↦ by
        simpa only [interpDist_apply, p_u, p_hat_u] using hlb_all t ht a x
      have hrel_u : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ (u : Unit) (x : S),
          |p_hat_u u x - p_u u x| ≤ 2 * η * interpDist p_u p_hat_u t u x := fun t ht _ x ↦ by
        simpa only [interpDist_apply, p_u, p_hat_u] using hrel_all t ht a x
      have hval_eq : ∀ (t : ℝ) (q : S → ℝ),
          interpDist p_u p_hat_u t = (fun _ : Unit ↦ q) →
          fkInterpVal p_u p_hat_u φ_u (stagePayoff r_u γ v s) k δ t =
            sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
              expect q (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
                (1 / (k / (k - 1)))) '' Set.univ) := fun t q hq ↦ by
        rw [fkInterpVal_def]
        congr 1; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
        constructor
        · rintro ⟨θ, rfl⟩
          refine ⟨θ (), ?_⟩
          rw [fkInterpObj_def, fkDualCoeff_def, fkInterpMoment_def, fkConjExp_def, hq]
          simp [φ_u, r_u, stagePayoff_apply]
        · rintro ⟨θ_val, rfl⟩
          refine ⟨fun _ ↦ θ_val, ?_⟩
          rw [fkInterpObj_def, fkDualCoeff_def, fkInterpMoment_def, fkConjExp_def, hq]
          simp [φ_u, r_u, stagePayoff_apply]
      rw [← hval_eq 1 (empiricalKernel ω s a) (interpDist_one p_u p_hat_u),
        ← hval_eq 0 (P s a) (interpDist_zero p_u p_hat_u)]
      obtain ⟨θ_sel, hθ_meas, hθ_sel⟩ :=
        exists_measurable_fkMaximizers hp_u hp_hat_u φ_u (stagePayoff r_u γ v s) hk hδ_pos
      have henv := lem_s_rec_fk_envelope_theorem hp_u hp_hat_u hφ_u (stagePayoff r_u γ v s)
        hk hδ_pos hη₀ hlb_u hrel_u hθ_meas hθ_sel
      have hsub : fkInterpVal p_u p_hat_u φ_u (stagePayoff r_u γ v s) k δ 1 -
          fkInterpVal p_u p_hat_u φ_u (stagePayoff r_u γ v s) k δ 0 =
          ∫ t in (0 : ℝ)..1,
            deriv (fkInterpObj p_u p_hat_u φ_u (stagePayoff r_u γ v s) k δ (θ_sel t)) t := by
        linarith
      rw [hsub, ← Real.norm_eq_abs]
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (a := (0 : ℝ)) (b := 1) (C := 2 * η * (1 + spanNorm v))
        (f := fun t ↦ deriv (fkInterpObj p_u p_hat_u φ_u (stagePayoff r_u γ v s) k δ (θ_sel t)) t)
        (hne1.mono fun t ht1 ht_mem ↦ by
          rw [Set.uIoc_of_le zero_le_one] at ht_mem
          have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩
          rw [Real.norm_eq_abs]
          obtain ⟨hb1, hb2⟩ := lem_s_rec_fk_perturbation_derivative_bound hp_u hp_hat_u hφ_u hr_u
            hγ₀ hγ₁ v s hk hδ_pos hη₀ hlb_u hrel_u ht_ioo (hθ_sel t ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
          exact hb1.trans hb2)
      simpa using hnorm_int
    calc
      |∑ a : A, (π s a * sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
            expect (empiricalKernel ω s a)
              (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
              (1 / (k / (k - 1)))) '' Set.univ) -
          π s a * sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
            expect (P s a)
              (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
              (1 / (k / (k - 1)))) '' Set.univ))|
        ≤ ∑ a : A, π s a *
            |sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
                expect (empiricalKernel ω s a)
                  (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
                  (1 / (k / (k - 1)))) '' Set.univ) -
              sSup ((fun θ : ℝ ↦ θ - (1 + k * (k - 1) * δ) ^ (1 / k) *
                expect (P s a)
                  (fun x ↦ max (θ - stagePayoff r γ v s a x) 0 ^ (k / (k - 1))) ^
                  (1 / (k / (k - 1)))) '' Set.univ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hπs.nonneg a)]
      _ ≤ ∑ a : A, π s a * (2 * η * (1 + spanNorm v)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ha_bound a) (hπs.nonneg a)
      _ = 2 * η * (1 + spanNorm v) := by rw [← Finset.sum_mul, hπs.sum_eq_one, one_mul]

/-- Fixed-policy S-rectangular `f_k`-divergence Bellman perturbation bound on the good event
`goodEvent P n η` with `η ≤ 1 / 2`. -/
theorem cor_s_rec_fk_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {k : ℝ} (hk : 1 < k) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : η ≤ 1 / 2) {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (fkSSet k (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (fkSSet k P δ) r γ π v s| ≤ 2 * η * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [sPolicyBellmanOp_apply, sPolicyBellmanOp_apply,
      fkSSet_zero_eq_singleton hk hP_hat s, fkSSet_zero_eq_singleton hk hP s,
      Set.image_singleton, Set.image_singleton, csInf_singleton, csInf_singleton]
    exact center_perturbation_bound hP hr hn hω hγ₀ hγ₁ hπ v s
  · have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
    have hA : Nonempty A := hπs.nonempty
    have hη₀ : 0 ≤ η := nonneg_eta_of_mem_goodEvent hP hω hπ s
    obtain ⟨hlb_all, hrel_all⟩ := goodEvent_interpDist_bounds hP hη hω s
    have hp_s : ∀ a : A, IsProbDist (P s a) := fun a ↦ isTransitionKernel_iff.mp hP s a
    have hp_hat_s : ∀ a : A, IsProbDist (empiricalKernel ω s a) :=
      fun a ↦ isTransitionKernel_iff.mp hP_hat s a
    have hval0 : fkInterpVal (P s) (empiricalKernel ω s) (π s) (stagePayoff r γ v s) k δ 0 =
        sPolicyBellmanOp (fkSSet k P δ) r γ π v s := by
      rw [lem_s_rec_fk_dual hk hδ_pos hP r γ hπ v s, fkInterpVal_def]
      congr 1; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
      refine exists_congr fun θ ↦ ?_
      rw [fkInterpObj_def, fkDualCoeff_def, fkInterpMoment_def, fkConjExp_def, interpDist_zero]
    have hval1 : fkInterpVal (P s) (empiricalKernel ω s) (π s) (stagePayoff r γ v s) k δ 1 =
        sPolicyBellmanOp (fkSSet k (empiricalKernel ω) δ) r γ π v s := by
      rw [lem_s_rec_fk_dual hk hδ_pos hP_hat r γ hπ v s, fkInterpVal_def]
      congr 1; ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
      refine exists_congr fun θ ↦ ?_
      rw [fkInterpObj_def, fkDualCoeff_def, fkInterpMoment_def, fkConjExp_def, interpDist_one]
    rw [← hval1, ← hval0]
    obtain ⟨θ_sel, hθ_meas, hθ_sel⟩ := exists_measurable_fkMaximizers hp_s hp_hat_s (π s)
      (stagePayoff r γ v s) hk hδ_pos
    have henv := lem_s_rec_fk_envelope_theorem hp_s hp_hat_s hπs (stagePayoff r γ v s)
      hk hδ_pos hη₀ hlb_all hrel_all hθ_meas hθ_sel
    have hsub : fkInterpVal (P s) (empiricalKernel ω s) (π s) (stagePayoff r γ v s) k δ 1 -
        fkInterpVal (P s) (empiricalKernel ω s) (π s) (stagePayoff r γ v s) k δ 0 =
        ∫ t in (0 : ℝ)..1, deriv (fkInterpObj (P s) (empiricalKernel ω s) (π s)
          (stagePayoff r γ v s) k δ (θ_sel t)) t := by
      linarith
    rw [hsub, ← Real.norm_eq_abs]
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := (0 : ℝ)) (b := 1) (C := 2 * η * (1 + spanNorm v))
      (f := fun t ↦ deriv (fkInterpObj (P s) (empiricalKernel ω s) (π s)
        (stagePayoff r γ v s) k δ (θ_sel t)) t)
      (hne1.mono fun t ht1 ht_mem ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht_mem
        have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩
        rw [Real.norm_eq_abs]
        obtain ⟨hb1, hb2⟩ := lem_s_rec_fk_perturbation_derivative_bound hp_s hp_hat_s hπs hr
          hγ₀ hγ₁ v s hk hδ_pos hη₀ hlb_all hrel_all ht_ioo (hθ_sel t ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
        exact hb1.trans hb2)
    simpa using hnorm_int

end PerturbationCorollaries

end Papers.arxiv_2609_32727
