module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2609_38668.CbdAndTail

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Partial-Exposure, Multi-Stream, Fragment-Suppression, and Divergence Models

This module formalizes the finite-probability partial-exposure models, multi-stream and padded
direct-prefix laws, coupled independent-key fragment suppression, distinct-key visitation,
candidate-message no-witness bounds, and conditional post-change non-divergence from Andrea
Rondelli, *"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of
Module-Lattice Keys"* (`arXiv:2609.38668v1`). Uniform trajectories use `(uniformPMF _).toMeasure`,
proved equal to the canonical product probability measure `Measure.pi`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2609.38668»`.

* `exposedFrac`, `exposedFracUnit`, `uniformPMF_finFun_toMeasure_eq_pi`:
  exposed fraction `|K| / T`, unit-interval coercion, and equality with `Measure.pi`.
* `directPrefixLen`, `prob_directPrefixLen_ge`, `prob_directPrefixLen_eq`,
  `prob_directPrefixLen_eq_full`, `expectation_directPrefixLen_sum`,
  `expectation_directPrefixLen_closed`, `directPrefixLen_eq_of_exposed_eq_univ`:
  capped geometric prefix length, exact law, expectations, and full-exposure case.
* `maxPrefixLen`, `prob_maxPrefixLen_ge`, `expectation_maxPrefixLen`, `framedRecovered`,
  `maxFramedRecovered`, `prob_framedRecovered_ge`, `expectation_framedRecovered_closed`,
  `prob_maxFramedRecovered_ge`, `expectation_maxFramedRecovered`, `prob_max_union_bound`,
  `expectation_maxPrefixLen_log_bound`, `two_stream_binary_framed_mean`:
  multi-stream maxima, leading random block padding, union and log bounds, and `427 / 1024`.
* `baselineCount`, `directPrefixLen_le_baselineCount`, `prob_baselineCount_eq`,
  `baselineCount_hasLaw_binomial`, `expectation_baselineCount`, `prob_baselineCount_eq_full`,
  `fragment_suppression_ratio`, `default_fragment_suppression`:
  coupled independent-key baseline, `ProbabilityTheory.binomial` law, suppression ratio, and
  default `T = 16, |K| = 8, L = 64` specialization.
* `distinctKeysVisited`, `distinctKeysVisited_le`, `expectation_distinctKeysVisited`:
  distinct keys visited in `L` independent uniform steps and its exact expectation.
* `prob_pair_noWitness_single`, `prob_pair_noMembershipWitness_single`, `prob_noWitness_seq`,
  `prob_noMembershipWitness_seq`, `ideal_candidate_guess_prob`, `candidate_guess_lower_bound`,
  `candidate_guess_lower_bound_coupled`, `prob_postChange_noDivergence`,
  `avg_postChange_noDivergence_eq_sum`, `conditional_no_divergence_prob`,
  `avg_postChange_noDivergence_closed`, `conditional_no_divergence_prob_one`:
  candidate-message no-witness/guessing bounds and conditional post-change non-divergence.

## Source correspondence

* Section 9 (`\label{sec:exposure}`), Def. 9.1 (`\label{def:prefix}`), Thm. 9.2
  (`\label{thm:prefix}`, `\eqref{eq:prefixlaw}`–`\eqref{eq:prefixmean}`): `exposedFrac`,
  `directPrefixLen`, `prob_directPrefixLen_*`, `expectation_directPrefixLen_*`.
* Section 9.1 (`\eqref{eq:multistream}`–`\eqref{eq:padmax}`, lines 875, 881) & Sec. 13.1
  (line 1132): `maxPrefixLen`, `framedRecovered`, `maxFramedRecovered`, `prob_max*`,
  `expectation_max*`, `prob_framed*`, `expectation_framed*`, `two_stream_binary_framed_mean`.
* Section 9.3 (`\eqref{eq:q0}`, line 930, `\eqref{eq:guess}`): `prob_pair_no*`,
  `prob_no*Witness_seq`, `ideal_candidate_guess_prob`, `candidate_guess_lower_bound*`.
* Section 10.1 (`\eqref{eq:divergence}`): `prob_postChange_noDivergence`,
  `avg_postChange_noDivergence_*`, `conditional_no_divergence_*`.
* Appendix C.1, Prop. C.1 (`\label{prop:fragment}`, `\eqref{eq:fragmean}`–`\eqref{eq:gfrag}`,
  line 1339) & Appendix C.2 (`\eqref{eq:distinct}`): `baselineCount`,
  `directPrefixLen_le_baselineCount`, `prob_baselineCount_*`, `baselineCount_hasLaw_binomial`,
  `expectation_baselineCount`, `fragment_suppression_ratio`, `default_fragment_suppression`,
  `distinctKeysVisited`, `distinctKeysVisited_le`, `expectation_distinctKeysVisited`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_38668

section UniformAndExposed

/-- Exposed key fraction `|K| / T` for an exposed subset `K` of `Fin T`. -/
def exposedFrac (T : ℕ) (K : Finset (Fin T)) : ℝ := (K.card : ℝ) / (T : ℝ)
/-- Unfolding formula for `exposedFrac`. -/
theorem exposedFrac_def (T : ℕ) (K : Finset (Fin T)) :
    exposedFrac T K = (K.card : ℝ) / (T : ℝ) := by unfold exposedFrac; rfl
/-- The exposed fraction is nonnegative. -/
theorem exposedFrac_nonneg (T : ℕ) (K : Finset (Fin T)) : 0 ≤ exposedFrac T K := by
  rw [exposedFrac_def]; positivity
/-- The exposed fraction is at most `1`. -/
theorem exposedFrac_le_one (T : ℕ) (K : Finset (Fin T)) : exposedFrac T K ≤ 1 := by
  rw [exposedFrac_def]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · exact (div_le_one (by positivity)).2 (by exact_mod_cast K.card_le_univ.trans_eq (by simp))
/-- The empty exposed set has exposed fraction `0`. -/
@[simp] theorem exposedFrac_empty (T : ℕ) : exposedFrac T (∅ : Finset (Fin T)) = 0 := by
  simp [exposedFrac_def]
/-- The full key set has exposed fraction `1` whenever `T ≠ 0`. -/
@[simp] theorem exposedFrac_univ (T : ℕ) [NeZero T] :
    exposedFrac T (Finset.univ : Finset (Fin T)) = 1 := by
  rw [exposedFrac_def, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.2 (NeZero.ne T))
/-- For `T ≠ 0`, `exposedFrac T K < 1` iff `K.card < T`. -/
theorem exposedFrac_lt_one_iff {T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    exposedFrac T K < 1 ↔ K.card < T := by
  rw [exposedFrac_def, div_lt_one (Nat.cast_pos.2 (NeZero.pos T)), Nat.cast_lt]
/-- For `T ≠ 0`, `0 < exposedFrac T K` iff `0 < K.card`. -/
theorem exposedFrac_pos_iff {T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    0 < exposedFrac T K ↔ 0 < K.card := by
  rw [exposedFrac_def, div_pos_iff_of_pos_right (Nat.cast_pos.2 (NeZero.pos T)), Nat.cast_pos]

/-- The exposed fraction packaged as an element of the unit interval `[0, 1]`. -/
def exposedFracUnit (T : ℕ) (K : Finset (Fin T)) : I :=
  ⟨exposedFrac T K, exposedFrac_nonneg T K, exposedFrac_le_one T K⟩
/-- Unfolding formula for `exposedFracUnit`. -/
theorem exposedFracUnit_def (T : ℕ) (K : Finset (Fin T)) :
    exposedFracUnit T K = ⟨exposedFrac T K, exposedFrac_nonneg T K, exposedFrac_le_one T K⟩ := by
  unfold exposedFracUnit; rfl
/-- Real coercion of `exposedFracUnit`. -/
@[simp] theorem coe_exposedFracUnit (T : ℕ) (K : Finset (Fin T)) :
    (exposedFracUnit T K : ℝ) = exposedFrac T K := by rw [exposedFracUnit_def]

private lemma uniformPMF_fun_toMeasure_eq_pi (ι α : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    (uniformPMF (ι → α)).toMeasure = Measure.pi (fun _ : ι ↦ (uniformPMF α).toMeasure) := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), uniformPMF_apply,
    Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), uniformPMF_apply,
    Fintype.card_fun, Finset.prod_const, Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

/-- The uniform probability measure on `Fin L → Fin T` equals the `L`-fold product measure
`Measure.pi` of uniform probability measures on `Fin T`. -/
theorem uniformPMF_finFun_toMeasure_eq_pi (L T : ℕ) [NeZero T] :
    (uniformPMF (Fin L → Fin T)).toMeasure =
      Measure.pi (fun _ : Fin L ↦ (uniformPMF (Fin T)).toMeasure) :=
  uniformPMF_fun_toMeasure_eq_pi (Fin L) (Fin T)

/-- The uniform probability measure on `Fin W → Fin L → Fin T` equals the `W`-fold product measure
`Measure.pi` of uniform trajectory measures on `Fin L → Fin T`. -/
theorem uniformPMF_streams_toMeasure_eq_pi (W L T : ℕ) [NeZero T] :
    (uniformPMF (Fin W → Fin L → Fin T)).toMeasure =
      Measure.pi (fun _ : Fin W ↦ (uniformPMF (Fin L → Fin T)).toMeasure) :=
  uniformPMF_fun_toMeasure_eq_pi (Fin W) (Fin L → Fin T)

/-- The uniform probability measure on a finite discrete product `α × β` equals the product
measure of the uniform probability measures on `α` and `β`. -/
theorem uniformPMF_prod_toMeasure_eq_prod (α β : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype β] [Nonempty β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] :
    (uniformPMF (α × β)).toMeasure =
      (uniformPMF α).toMeasure.prod (uniformPMF β).toMeasure := by
  refine Measure.ext_of_singleton fun p ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), uniformPMF_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    uniformPMF_apply, uniformPMF_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma uniformPMF_measureReal_setOf {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : α → Prop) [DecidablePred P] :
    ((uniformPMF α).toMeasure).real {x | P x} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype]
  have hsum : (∑ x : α, ({x' : α | P x'}.indicator (uniformPMF α) x)) =
      ∑ _x ∈ Finset.univ.filter P, (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx, uniformPMF_apply]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma uniformPMF_prob_forall_mem {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : ι → Finset α) :
    ((uniformPMF (ι → α)).toMeasure).real {t | ∀ i, t i ∈ S i} =
      ∏ i : ι, ((S i).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [uniformPMF_measureReal_setOf,
    show Finset.univ.filter (fun t : ι → α ↦ ∀ i, t i ∈ S i) = Fintype.piFinset S
      by ext t; simp [Fintype.mem_piFinset],
    Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod, Nat.cast_pow,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

private lemma uniformPMF_prob_compl {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Set α) :
    ((uniformPMF α).toMeasure).real sᶜ = 1 - ((uniformPMF α).toMeasure).real s :=
  probReal_compl_eq_one_sub MeasurableSet.of_discrete

private lemma compl_exposedFrac_div {T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((Kᶜ : Finset (Fin T)).card : ℝ) / (T : ℝ) = 1 - exposedFrac T K := by
  rw [Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub (K.card_le_univ.trans_eq (Fintype.card_fin T)), sub_div,
    div_self (Nat.cast_ne_zero.2 (NeZero.ne T)), exposedFrac_def]

private lemma card_fin_filter_lt {L m : ℕ} (hm : m ≤ L) :
    (Finset.univ.filter fun i : Fin L ↦ i.val < m).card = m :=
  (Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.1 hi).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩, by simp [k.isLt], Fin.ext rfl⟩)).trans
    (Fintype.card_fin m)

private lemma integral_nat_eq_sum_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {M : ℕ} (X : Ω → ℕ) (hX : Measurable X) (hbd : ∀ ω, X ω ≤ M) :
    ∫ ω, (X ω : ℝ) ∂μ = ∑ j ∈ Finset.Icc 1 M, μ.real {ω | j ≤ X ω} := by
  have hmeas : ∀ j : ℕ, MeasurableSet {ω | j ≤ X ω} :=
    fun j ↦ hX (MeasurableSet.of_discrete (s := {n : ℕ | j ≤ n}))
  have hpt : ∀ ω, (X ω : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, Set.indicator {ω' | j ≤ X ω'} (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    have hfilt : (Finset.Icc 1 M).filter (fun j ↦ j ≤ X ω) = Finset.Icc 1 (X ω) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hbd ω; omega
    have hcard : ((Finset.Icc 1 M).filter (fun j ↦ j ≤ X ω)).card = X ω := by
      rw [hfilt, Nat.card_Icc]; omega
    rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ≤ X ω <;> simp [hj]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas j)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator_const (1 : ℝ) (hmeas j), smul_eq_mul, mul_one]

private lemma sum_Icc_pow_eq (p : ℝ) (hp : p ≠ 1) (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, p ^ j = p * (1 - p ^ L) / (1 - p) := by
  have hmap : Finset.Icc 1 L = (Finset.range L).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩
  rw [hmap, Finset.sum_map]
  simp_rw [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum, geom_sum_eq hp]
  have h1 : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm
  have h2 : p - 1 ≠ 0 := sub_ne_zero.2 hp
  field_simp; ring

end UniformAndExposed

section DirectPrefix

/-- Length `N` of the longest initial prefix of `i : Fin L` along which every preceding selector
`t j` (`j ≤ i`) lies in the exposed key set `K`. -/
def directPrefixLen {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, j ≤ i → t j ∈ K).card
/-- Unfolding formula for `directPrefixLen`. -/
theorem directPrefixLen_def {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) :
    directPrefixLen K t =
      (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, j ≤ i → t j ∈ K).card := by
  unfold directPrefixLen; rfl
/-- The directly recovered prefix length is capped at `L`. -/
theorem directPrefixLen_le {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) :
    directPrefixLen K t ≤ L := by
  rw [directPrefixLen_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
/-- With an empty exposed set, `directPrefixLen` is `0`. -/
@[simp] theorem directPrefixLen_empty {L T : ℕ} (t : Fin L → Fin T) :
    directPrefixLen (∅ : Finset (Fin T)) t = 0 := by
  rw [directPrefixLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ h ↦ Finset.notMem_empty (t i) (h i le_rfl)

/-- For `j ≤ L`, at least `j` blocks are directly recovered iff the first `j` selectors lie in
`K`. -/
theorem le_directPrefixLen_iff {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T)
    {j : ℕ} (hj : j ≤ L) :
    j ≤ directPrefixLen K t ↔ ∀ i : Fin L, i.val < j → t i ∈ K := by
  constructor
  · intro hle; by_contra hnot; push Not at hnot
    rcases hnot with ⟨i₀, hi₀j, hi₀K⟩
    have hsub : (Finset.univ.filter fun i : Fin L ↦ ∀ k : Fin L, k ≤ i → t k ∈ K) ⊆
        Finset.univ.filter fun i : Fin L ↦ i.val < i₀.val := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge; exact hi₀K (hi i₀ (Fin.le_def.2 (Nat.le_of_not_lt hge)))
    have hbd : directPrefixLen K t ≤ i₀.val := by
      rw [directPrefixLen_def]
      exact (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt (Nat.le_of_lt i₀.isLt))
    omega
  · intro hall
    have hsub : (Finset.univ.filter fun i : Fin L ↦ i.val < j) ⊆
        Finset.univ.filter fun i : Fin L ↦ ∀ k : Fin L, k ≤ i → t k ∈ K := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun k hki ↦ hall k (lt_of_le_of_lt (Fin.le_def.1 hki) hi)
    rw [directPrefixLen_def]
    exact (card_fin_filter_lt hj).symm.trans_le (Finset.card_le_card hsub)

/-- For `j < L`, exactly `j` blocks are directly recovered iff the first `j` selectors lie in `K`
and selector `j` lies outside `K`. -/
theorem directPrefixLen_eq_iff {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T)
    {j : ℕ} (hj : j < L) :
    directPrefixLen K t = j ↔ (∀ i : Fin L, i.val < j → t i ∈ K) ∧ t ⟨j, hj⟩ ∉ K := by
  have hiff : directPrefixLen K t = j ↔ j ≤ directPrefixLen K t ∧ ¬ j + 1 ≤ directPrefixLen K t :=
    by omega
  rw [hiff, le_directPrefixLen_iff K t (Nat.le_of_lt hj), le_directPrefixLen_iff K t hj]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hmem ↦ h2 fun i hi ↦ ?_⟩,
    fun ⟨h1, hnot⟩ ↦ ⟨h1, fun hall ↦ hnot (hall ⟨j, hj⟩ (Nat.lt_succ_self j))⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
  · exact h1 i hlt
  · rw [show i = ⟨j, hj⟩ from Fin.ext heq]; exact hmem

/-- Full direct recovery (`directPrefixLen K t = L`) holds iff every selector lies in `K`. -/
theorem directPrefixLen_eq_full_iff {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) :
    directPrefixLen K t = L ↔ ∀ i : Fin L, t i ∈ K := by
  rw [show directPrefixLen K t = L ↔ L ≤ directPrefixLen K t
    from ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (directPrefixLen_le K t) h⟩,
    le_directPrefixLen_iff K t le_rfl]
  exact ⟨fun h i ↦ h i i.isLt, fun h i _ ↦ h i⟩

/-- When all `T` keys are exposed (`K.card = T`), `directPrefixLen K t = L` for every `t`. -/
theorem directPrefixLen_eq_of_exposed_eq_univ {L T : ℕ} (K : Finset (Fin T))
    (hK : K.card = T) (t : Fin L → Fin T) : directPrefixLen K t = L := by
  rw [directPrefixLen_eq_full_iff, Finset.eq_univ_of_card K (by simp [hK])]
  exact fun _ ↦ Finset.mem_univ _

/-- Tail probability `Pr(N ≥ j) = p ^ j` for `j ≤ L` in the direct-prefix model. -/
theorem prob_directPrefixLen_ge {L T : ℕ} [NeZero T] (K : Finset (Fin T))
    {j : ℕ} (hj : j ≤ L) :
    ((uniformPMF (Fin L → Fin T)).toMeasure).real {t | j ≤ directPrefixLen K t} =
      exposedFrac T K ^ j := by
  classical
  have hset : {t : Fin L → Fin T | j ≤ directPrefixLen K t} =
      {t | ∀ i : Fin L, t i ∈ if i.val < j then K else Finset.univ} := by
    ext t; simp only [Set.mem_ofPred_eq, le_directPrefixLen_iff K t hj]
    exact ⟨fun h i ↦ by split_ifs with hi; exacts [h i hi, Finset.mem_univ _],
      fun h i hi ↦ by simpa [hi] using h i⟩
  rw [hset, uniformPMF_prob_forall_mem, Fintype.card_fin]
  have hprod : (∏ i : Fin L, (((if i.val < j then K else Finset.univ).card : ℝ) / (T : ℝ))) =
      ∏ i : Fin L, if i.val < j then exposedFrac T K else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [exposedFrac_def, NeZero.ne T]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    card_fin_filter_lt hj]

/-- Point probability `Pr(N = j) = p ^ j * (1 - p)` for `j < L` in the direct-prefix model. -/
theorem prob_directPrefixLen_eq {L T : ℕ} [NeZero T] (K : Finset (Fin T))
    {j : ℕ} (hj : j < L) :
    ((uniformPMF (Fin L → Fin T)).toMeasure).real {t | directPrefixLen K t = j} =
      exposedFrac T K ^ j * (1 - exposedFrac T K) := by
  have hdiff : {t : Fin L → Fin T | directPrefixLen K t = j} =
      {t | j ≤ directPrefixLen K t} \ {t | j + 1 ≤ directPrefixLen K t} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
  rw [hdiff, measureReal_sdiff (fun _ ht ↦ Nat.le_of_succ_le ht) MeasurableSet.of_discrete,
    prob_directPrefixLen_ge K (Nat.le_of_lt hj), prob_directPrefixLen_ge K hj, pow_succ]
  ring

/-- Full-recovery probability `Pr(N = L) = p ^ L` in the direct-prefix model. -/
theorem prob_directPrefixLen_eq_full {L T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF (Fin L → Fin T)).toMeasure).real {t | directPrefixLen K t = L} =
      exposedFrac T K ^ L := by
  have hset : {t : Fin L → Fin T | directPrefixLen K t = L} = {t | L ≤ directPrefixLen K t} := by
    ext t; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (directPrefixLen_le K t) h⟩
  rw [hset, prob_directPrefixLen_ge K le_rfl]

/-- Tail-sum expectation `𝔼[N] = ∑_{j=1}^L p ^ j` in the direct-prefix model. -/
theorem expectation_directPrefixLen_sum {L T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ∫ t, (directPrefixLen K t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure =
      ∑ j ∈ Finset.Icc 1 L, exposedFrac T K ^ j := by
  rw [integral_nat_eq_sum_tail _ _ Measurable.of_discrete (directPrefixLen_le K)]
  exact Finset.sum_congr rfl fun j hj ↦ prob_directPrefixLen_ge K (Finset.mem_Icc.1 hj).2

/-- Closed-form expectation `𝔼[N] = p * (1 - p ^ L) / (1 - p)` when `K.card < T`. -/
theorem expectation_directPrefixLen_closed {L T : ℕ} [NeZero T] (K : Finset (Fin T))
    (hK : K.card < T) :
    ∫ t, (directPrefixLen K t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure =
      exposedFrac T K * (1 - exposedFrac T K ^ L) / (1 - exposedFrac T K) := by
  rw [expectation_directPrefixLen_sum,
    sum_Icc_pow_eq _ (ne_of_lt ((exposedFrac_lt_one_iff K).2 hK))]

/-- When all `T` keys are exposed (`K.card = T`), the expected direct prefix length is `L`. -/
theorem expectation_directPrefixLen_of_exposed_eq_univ {L T : ℕ} [NeZero T]
    (K : Finset (Fin T)) (hK : K.card = T) :
    ∫ t, (directPrefixLen K t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure = (L : ℝ) := by
  simp [directPrefixLen_eq_of_exposed_eq_univ K hK]

end DirectPrefix

section MultipleStreamsAndPadding

/-- Maximum directly recovered prefix length across `W` streams. -/
def maxPrefixLen {W L T : ℕ} (K : Finset (Fin T)) (ts : Fin W → Fin L → Fin T) : ℕ :=
  Finset.univ.sup fun a ↦ directPrefixLen K (ts a)
/-- Unfolding formula for `maxPrefixLen`. -/
theorem maxPrefixLen_def {W L T : ℕ} (K : Finset (Fin T)) (ts : Fin W → Fin L → Fin T) :
    maxPrefixLen K ts = Finset.univ.sup fun a ↦ directPrefixLen K (ts a) := by
  unfold maxPrefixLen; rfl
/-- The maximum prefix length across `W` streams is at most `L`. -/
theorem maxPrefixLen_le {W L T : ℕ} (K : Finset (Fin T)) (ts : Fin W → Fin L → Fin T) :
    maxPrefixLen K ts ≤ L := by
  rw [maxPrefixLen_def]; exact Finset.sup_le fun a _ ↦ directPrefixLen_le K (ts a)

private lemma prob_sup_ge_of_uniform {W : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ((uniformPMF (Fin W → α)).toMeasure).real {ts | j ≤ Finset.univ.sup fun a ↦ f (ts a)} =
      1 - (1 - ((uniformPMF α).toMeasure).real {t | j ≤ f t}) ^ W := by
  classical
  have hj0 : 0 < j := hj
  have hcompl : {ts : Fin W → α | j ≤ Finset.univ.sup fun a ↦ f (ts a)} =
      {ts | ∀ a : Fin W, ts a ∈ Finset.univ.filter fun t : α ↦ f t < j}ᶜ := by
    ext ts
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← not_lt, Finset.sup_lt_iff hj0]; simp
  rw [hcompl, uniformPMF_prob_compl, uniformPMF_prob_forall_mem, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← uniformPMF_measureReal_setOf (fun t : α ↦ f t < j),
    show {t : α | f t < j} = {t : α | j ≤ f t}ᶜ by ext t; simp [not_le], uniformPMF_prob_compl]

/-- Multi-stream tail probability `Pr(max_a N_a ≥ j) = 1 - (1 - p ^ j) ^ W` for `1 ≤ j ≤ L`. -/
theorem prob_maxPrefixLen_ge {W L T : ℕ} [NeZero T] (K : Finset (Fin T))
    {j : ℕ} (hj1 : 1 ≤ j) (hjL : j ≤ L) :
    ((uniformPMF (Fin W → Fin L → Fin T)).toMeasure).real {ts | j ≤ maxPrefixLen K ts} =
      1 - (1 - exposedFrac T K ^ j) ^ W := by
  simp_rw [maxPrefixLen_def]
  rw [prob_sup_ge_of_uniform (directPrefixLen K) hj1, prob_directPrefixLen_ge K hjL]

/-- Multi-stream expected maximum prefix `𝔼[max_a N_a] = ∑_{j=1}^L (1 - (1 - p ^ j) ^ W)`. -/
theorem expectation_maxPrefixLen {W L T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ∫ ts, (maxPrefixLen K ts : ℝ) ∂(uniformPMF (Fin W → Fin L → Fin T)).toMeasure =
      ∑ j ∈ Finset.Icc 1 L, (1 - (1 - exposedFrac T K ^ j) ^ W) := by
  rw [integral_nat_eq_sum_tail _ _ Measurable.of_discrete (maxPrefixLen_le K)]
  exact Finset.sum_congr rfl fun j hj ↦
    prob_maxPrefixLen_ge K (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2

/-- Number `R` of framed-message blocks directly recovered after `ν` leading random blocks out of
`ν + ℓ` total blocks. -/
def framedRecovered {ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T)) (t : Fin (ν + ℓ) → Fin T) : ℕ :=
  directPrefixLen K t - ν
/-- Unfolding formula for `framedRecovered`. -/
theorem framedRecovered_def {ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T)) (t : Fin (ν + ℓ) → Fin T) :
    framedRecovered ν K t = directPrefixLen K t - ν := by unfold framedRecovered; rfl
/-- The number of directly recovered framed blocks is at most `ℓ`. -/
theorem framedRecovered_le {ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T)) (t : Fin (ν + ℓ) → Fin T) :
    framedRecovered ν K t ≤ ℓ := by
  rw [framedRecovered_def]; have := directPrefixLen_le K t; omega
/-- With no exposed keys (`K = ∅`), no framed blocks are recovered. -/
@[simp] theorem framedRecovered_empty {ℓ T : ℕ} (ν : ℕ) (t : Fin (ν + ℓ) → Fin T) :
    framedRecovered ν (∅ : Finset (Fin T)) t = 0 := by simp [framedRecovered_def]
/-- With all keys exposed (`K.card = T`), all `ℓ` framed blocks are recovered. -/
theorem framedRecovered_eq_of_exposed_eq_univ {ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T))
    (hK : K.card = T) (t : Fin (ν + ℓ) → Fin T) : framedRecovered ν K t = ℓ := by
  rw [framedRecovered_def, directPrefixLen_eq_of_exposed_eq_univ K hK t, Nat.add_sub_cancel_left]

/-- Maximum number of directly recovered framed blocks across `W` streams with `ν` leading random
blocks. -/
def maxFramedRecovered {W ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T))
    (ts : Fin W → Fin (ν + ℓ) → Fin T) : ℕ :=
  Finset.univ.sup fun a ↦ framedRecovered ν K (ts a)
/-- Unfolding formula for `maxFramedRecovered`. -/
theorem maxFramedRecovered_def {W ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T))
    (ts : Fin W → Fin (ν + ℓ) → Fin T) :
    maxFramedRecovered ν K ts = Finset.univ.sup fun a ↦ framedRecovered ν K (ts a) := by
  unfold maxFramedRecovered; rfl
/-- The multi-stream maximum framed recovery is at most `ℓ`. -/
theorem maxFramedRecovered_le {W ℓ T : ℕ} (ν : ℕ) (K : Finset (Fin T))
    (ts : Fin W → Fin (ν + ℓ) → Fin T) : maxFramedRecovered ν K ts ≤ ℓ := by
  rw [maxFramedRecovered_def]; exact Finset.sup_le fun a _ ↦ framedRecovered_le ν K (ts a)

/-- Single-stream padded tail probability `Pr(R ≥ j) = p ^ (ν + j)` for `1 ≤ j ≤ ℓ`. -/
theorem prob_framedRecovered_ge {ν ℓ T : ℕ} [NeZero T] (K : Finset (Fin T))
    {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    ((uniformPMF (Fin (ν + ℓ) → Fin T)).toMeasure).real {t | j ≤ framedRecovered ν K t} =
      exposedFrac T K ^ (ν + j) := by
  rw [show {t : Fin (ν + ℓ) → Fin T | j ≤ framedRecovered ν K t} =
      {t | ν + j ≤ directPrefixLen K t}
    by ext t; simp only [Set.mem_ofPred_eq, framedRecovered_def]; omega,
    prob_directPrefixLen_ge K (Nat.add_le_add_left hjℓ ν)]

/-- Closed-form single-stream padded expectation `𝔼[R] = p ^ ν * (p * (1 - p ^ ℓ) / (1 - p))`
for `K.card < T`. -/
theorem expectation_framedRecovered_closed {ν ℓ T : ℕ} [NeZero T] (K : Finset (Fin T))
    (hK : K.card < T) :
    ∫ t, (framedRecovered ν K t : ℝ) ∂(uniformPMF (Fin (ν + ℓ) → Fin T)).toMeasure =
      exposedFrac T K ^ ν *
        (exposedFrac T K * (1 - exposedFrac T K ^ ℓ) / (1 - exposedFrac T K)) := by
  rw [integral_nat_eq_sum_tail _ _ Measurable.of_discrete (framedRecovered_le ν K)]
  have hsum : (∑ j ∈ Finset.Icc 1 ℓ, ((uniformPMF (Fin (ν + ℓ) → Fin T)).toMeasure).real
        {t | j ≤ framedRecovered ν K t}) =
      exposedFrac T K ^ ν * ∑ j ∈ Finset.Icc 1 ℓ, exposedFrac T K ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [prob_framedRecovered_ge K (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2, pow_add]
  rw [hsum, sum_Icc_pow_eq _ (ne_of_lt ((exposedFrac_lt_one_iff K).2 hK))]

/-- When all keys are exposed (`K.card = T`), expected single-stream framed recovery is `ℓ`. -/
theorem expectation_framedRecovered_of_exposed_eq_univ {ν ℓ T : ℕ} [NeZero T]
    (K : Finset (Fin T)) (hK : K.card = T) :
    ∫ t, (framedRecovered ν K t : ℝ) ∂(uniformPMF (Fin (ν + ℓ) → Fin T)).toMeasure = (ℓ : ℝ) := by
  simp [framedRecovered_eq_of_exposed_eq_univ ν K hK]

/-- Multi-stream padded tail probability `Pr(max_a R_a ≥ j) = 1 - (1 - p ^ (ν + j)) ^ W` for
`1 ≤ j ≤ ℓ`. -/
theorem prob_maxFramedRecovered_ge {W ν ℓ T : ℕ} [NeZero T] (K : Finset (Fin T))
    {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) :
    ((uniformPMF (Fin W → Fin (ν + ℓ) → Fin T)).toMeasure).real
        {ts | j ≤ maxFramedRecovered ν K ts} =
      1 - (1 - exposedFrac T K ^ (ν + j)) ^ W := by
  simp_rw [maxFramedRecovered_def]
  rw [prob_sup_ge_of_uniform (framedRecovered ν K) hj1, prob_framedRecovered_ge K hj1 hjℓ]

/-- Multi-stream padded expected maximum recovery
`𝔼[max_a R_a] = ∑_{j=1}^ℓ (1 - (1 - p ^ (ν + j)) ^ W)`. -/
theorem expectation_maxFramedRecovered {W ν ℓ T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ∫ ts, (maxFramedRecovered ν K ts : ℝ)
        ∂(uniformPMF (Fin W → Fin (ν + ℓ) → Fin T)).toMeasure =
      ∑ j ∈ Finset.Icc 1 ℓ, (1 - (1 - exposedFrac T K ^ (ν + j)) ^ W) := by
  rw [integral_nat_eq_sum_tail _ _ Measurable.of_discrete (maxFramedRecovered_le ν K)]
  exact Finset.sum_congr rfl fun j hj ↦
    prob_maxFramedRecovered_ge K (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2

/-- Union bound without cross-stream independence: on any probability space `(Ω, μ)`, if `1 ≤ j`
and each `R a` satisfies `Pr(R_a ≥ j) ≤ q`, then `Pr(max_a R_a ≥ j) ≤ min 1 (W * q)`. -/
theorem prob_max_union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W j : ℕ} (hj : 1 ≤ j) (R : Fin W → Ω → ℕ) {q : ℝ}
    (hq : ∀ a : Fin W, μ.real {ω | j ≤ R a ω} ≤ q) :
    μ.real {ω | j ≤ Finset.univ.sup fun a ↦ R a ω} ≤ min 1 ((W : ℝ) * q) := by
  refine le_min measureReal_le_one ?_
  have hj0 : 0 < j := hj
  rw [show {ω | j ≤ Finset.univ.sup fun a ↦ R a ω} =
      ⋃ a ∈ (Finset.univ : Finset (Fin W)), {ω | j ≤ R a ω}
    by ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
       rw [← not_lt, Finset.sup_lt_iff hj0]; simp]
  exact (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun a _ ↦ hq a).trans_eq (by simp))

/-- Budget corollary of the union bound: if `1 ≤ j`, each stream satisfies `Pr(R_a ≥ j) ≤ q`,
and `W * q ≤ α`, then `Pr(max_a R_a ≥ j) ≤ α`. -/
theorem prob_max_union_bound_le_alpha {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {W j : ℕ} (hj : 1 ≤ j) (R : Fin W → Ω → ℕ) {q α : ℝ}
    (hq : ∀ a : Fin W, μ.real {ω | j ≤ R a ω} ≤ q) (hα : (W : ℝ) * q ≤ α) :
    μ.real {ω | j ≤ Finset.univ.sup fun a ↦ R a ω} ≤ α :=
  (prob_max_union_bound μ hj R hq).trans ((min_le_right _ _).trans hα)

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (W : ℕ) :
    1 - (1 - x) ^ W ≤ (W : ℝ) * x := by
  induction W with
  | zero => simp
  | succ n ih =>
    have hpow := pow_nonneg (sub_nonneg.2 hx1) n
    have hle := pow_le_one₀ (sub_nonneg.2 hx1) (by linarith) (n := n)
    have hstep : (1 - x) ^ (n + 1) = (1 - x) ^ n - x * (1 - x) ^ n := by rw [pow_succ]; ring
    push_cast; nlinarith

/-- Logarithmic upper bound on the expected maximum prefix across `W ≥ 1` independent streams:
for `0 < K.card < T` and `a = ⌈log W / log (1 / p)⌉`,
`𝔼[max_a N_a] ≤ min L (a + p / (1 - p))`. -/
theorem expectation_maxPrefixLen_log_bound {W L T : ℕ} [NeZero T] (K : Finset (Fin T))
    (hK0 : 0 < K.card) (hKT : K.card < T) (hW : 1 ≤ W) :
    ∫ ts, (maxPrefixLen K ts : ℝ) ∂(uniformPMF (Fin W → Fin L → Fin T)).toMeasure ≤
      min (L : ℝ)
        ((Nat.ceil (Real.log (W : ℝ) / Real.log (1 / exposedFrac T K)) : ℝ) +
          exposedFrac T K / (1 - exposedFrac T K)) := by
  set p := exposedFrac T K
  set a := Nat.ceil (Real.log (W : ℝ) / Real.log (1 / p))
  have hp0 : 0 < p := (exposedFrac_pos_iff K).2 hK0
  have hp1 : p < 1 := (exposedFrac_lt_one_iff K).2 hKT
  have hterm_le : ∀ j, 1 - (1 - p ^ j) ^ W ≤ 1 := fun j ↦ by
    have := pow_nonneg (sub_nonneg.2 (pow_le_one₀ hp0.le hp1.le (n := j))) W; linarith
  rw [expectation_maxPrefixLen]
  refine le_min ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq (by simp)) ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 L) (· ≤ a)]
  have hhead : ∑ j ∈ (Finset.Icc 1 L).filter (· ≤ a), (1 - (1 - p ^ j) ^ W) ≤ (a : ℝ) := by
    have hcard : ((Finset.Icc 1 L).filter (· ≤ a)).card ≤ (Finset.Icc 1 a).card :=
      Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    calc _ ≤ (((Finset.Icc 1 L).filter (· ≤ a)).card : ℝ) :=
          (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq (by simp)
      _ ≤ ((Finset.Icc 1 a).card : ℝ) := Nat.cast_le.2 hcard
      _ = (a : ℝ) := by simp
  have hWpa : (W : ℝ) * p ^ a ≤ 1 := by
    have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have hlog_le : Real.log (W : ℝ) ≤ (a : ℝ) * Real.log (1 / p) :=
      (div_le_iff₀ (Real.log_pos ((one_lt_div hp0).2 hp1))).1 (Nat.le_ceil _)
    have hlog_prod : Real.log ((W : ℝ) * p ^ a) ≤ 0 := by
      rw [Real.log_mul hWpos.ne' (pow_pos hp0 a).ne', Real.log_pow]
      rw [one_div, Real.log_inv] at hlog_le; linarith
    exact (Real.exp_log (mul_pos hWpos (pow_pos hp0 a))).symm.trans_le
      ((Real.exp_le_exp.2 hlog_prod).trans_eq Real.exp_zero)
  have htail_set : (Finset.Icc 1 L).filter (fun j ↦ ¬ j ≤ a) =
      (Finset.Icc 1 (L - a)).map ⟨(a + ·), add_right_injective a⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨j - a, by omega, by omega⟩, fun ⟨k, hk, hkj⟩ ↦ by omega⟩
  have htail : ∑ j ∈ (Finset.Icc 1 L).filter (fun j ↦ ¬ j ≤ a), (1 - (1 - p ^ j) ^ W) ≤
      p / (1 - p) :=
    calc _ ≤ ∑ j ∈ (Finset.Icc 1 L).filter (fun j ↦ ¬ j ≤ a), (W : ℝ) * p ^ j :=
          Finset.sum_le_sum fun j _ ↦
            one_sub_pow_le_mul (pow_nonneg hp0.le j) (pow_le_one₀ hp0.le hp1.le) W
      _ = ∑ k ∈ Finset.Icc 1 (L - a), (W : ℝ) * p ^ (a + k) := by
          rw [htail_set, Finset.sum_map]; rfl
      _ ≤ ∑ k ∈ Finset.Icc 1 (L - a), p ^ k :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [pow_add, ← mul_assoc]; exact mul_le_of_le_one_left (pow_nonneg hp0.le _) hWpa
      _ = p * (1 - p ^ (L - a)) / (1 - p) := sum_Icc_pow_eq p hp1.ne (L - a)
      _ ≤ p / (1 - p) := div_le_div_of_nonneg_right
          (by have := pow_nonneg hp0.le (L - a); nlinarith) (sub_pos.2 hp1).le
  exact add_le_add hhead htail

/-- Exact rational verification on two independent binary streams (`T = 2`, `K = {0}`, `W = 2`,
`ν = 2`, `ℓ = 3`): `𝔼[max_a R_a] = 427 / 1024`. -/
theorem two_stream_binary_framed_mean :
    ∫ ts, (maxFramedRecovered 2 ({0} : Finset (Fin 2)) ts : ℝ)
        ∂(uniformPMF (Fin 2 → Fin (2 + 3) → Fin 2)).toMeasure = 427 / 1024 := by
  rw [expectation_maxFramedRecovered, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, exposedFrac_def,
    Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]
  norm_num

end MultipleStreamsAndPadding

section BaselineAndFragmentSuppression

/-- Number `B` of blocks whose selector lies in `K`, modeling the coupled independent
key-labelled baseline with no prefix-dependent mask. -/
def baselineCount {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ t i ∈ K).card
/-- Unfolding formula for `baselineCount`. -/
theorem baselineCount_def {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) :
    baselineCount K t = (Finset.univ.filter fun i : Fin L ↦ t i ∈ K).card := by
  unfold baselineCount; rfl
/-- The baseline count is at most `L`. -/
theorem baselineCount_le {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) :
    baselineCount K t ≤ L := by
  rw [baselineCount_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Pointwise dominance `N ≤ B` between the coupled direct-prefix and baseline counts. -/
theorem directPrefixLen_le_baselineCount {L T : ℕ} (K : Finset (Fin T)) (t : Fin L → Fin T) :
    directPrefixLen K t ≤ baselineCount K t := by
  rw [directPrefixLen_def, baselineCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi i le_rfl

/-- Exact binomial point probability `Pr(B = m) = choose L m * p ^ m * (1 - p) ^ (L - m)`. -/
theorem prob_baselineCount_eq {L T : ℕ} [NeZero T] (K : Finset (Fin T)) (m : ℕ) :
    ((uniformPMF (Fin L → Fin T)).toMeasure).real {t | baselineCount K t = m} =
      (Nat.choose L m : ℝ) * exposedFrac T K ^ m * (1 - exposedFrac T K) ^ (L - m) := by
  classical
  let fiber : Finset (Fin L) → Set (Fin L → Fin T) :=
    fun A ↦ {t | Finset.univ.filter (fun i : Fin L ↦ t i ∈ K) = A}
  have hunion : {t : Fin L → Fin T | baselineCount K t = m} =
      ⋃ A ∈ (Finset.univ.powersetCard m : Finset (Finset (Fin L))), fiber A := by
    ext t; simp [baselineCount_def, fiber]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ.powersetCard m : Finset (Finset (Fin L))) : Set (Finset (Fin L))) fiber :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ hA hB ↦ hne (hA.symm.trans hB)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hfiber : ∀ A ∈ (Finset.univ.powersetCard m : Finset (Finset (Fin L))),
      ((uniformPMF (Fin L → Fin T)).toMeasure).real (fiber A) =
        exposedFrac T K ^ m * (1 - exposedFrac T K) ^ (L - m) := by
    intro A hA
    have hAc : A.card = m := (Finset.mem_powersetCard.1 hA).2
    have hfeq : fiber A = {t : Fin L → Fin T | ∀ i : Fin L, t i ∈ if i ∈ A then K else Kᶜ} := by
      ext t; simp only [fiber, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine forall_congr' fun i ↦ ?_
      by_cases hi : i ∈ A <;> simp [hi, Finset.mem_compl]
    rw [hfeq, uniformPMF_prob_forall_mem, Fintype.card_fin]
    have hterm : ∀ i : Fin L, (((if i ∈ A then K else Kᶜ).card : ℝ) / (T : ℝ)) =
        if i ∈ A then exposedFrac T K else 1 - exposedFrac T K :=
      fun i ↦ by split_ifs <;> simp [exposedFrac_def, compl_exposedFrac_div]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
    rw [show (Finset.univ.filter fun i : Fin L ↦ i ∈ A).card = m
        by simpa [Finset.filter_mem_eq_inter] using hAc,
      show (Finset.univ.filter fun i : Fin L ↦ i ∉ A) = Aᶜ
        by ext i; simp [Finset.mem_compl],
      Finset.card_compl, Fintype.card_fin, hAc]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The coupled baseline count `baselineCount K` has the canonical binomial law
`ProbabilityTheory.binomial L (exposedFracUnit T K)`. -/
theorem baselineCount_hasLaw_binomial {L T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    HasLaw (baselineCount K) (ProbabilityTheory.binomial L (exposedFracUnit T K))
      (uniformPMF (Fin L → Fin T)).toMeasure where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := Measure.ext_of_measureReal_singleton fun m ↦ by
    rw [map_measureReal_apply Measurable.of_discrete (MeasurableSet.singleton m),
      ProbabilityTheory.binomial_real_singleton, coe_exposedFracUnit]
    exact prob_baselineCount_eq K m

/-- Agreement between the baseline count point probabilities and `ProbabilityTheory.binomial`. -/
theorem prob_baselineCount_eq_binomial {L T : ℕ} [NeZero T] (K : Finset (Fin T)) (m : ℕ) :
    ((uniformPMF (Fin L → Fin T)).toMeasure).real {t | baselineCount K t = m} =
      (ProbabilityTheory.binomial L (exposedFracUnit T K)).real {m} := by
  rw [ProbabilityTheory.binomial_real_singleton, coe_exposedFracUnit, prob_baselineCount_eq]

/-- Expected number of blocks recovered by the coupled independent baseline is `𝔼[B] = L * p`. -/
theorem expectation_baselineCount {L T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ∫ t, (baselineCount K t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure =
      (L : ℝ) * exposedFrac T K := by
  have hlaw : HasLaw ((Nat.cast : ℕ → ℝ) ∘ baselineCount K)
      ((ProbabilityTheory.binomial L (exposedFracUnit T K)).map (Nat.cast : ℕ → ℝ))
      (uniformPMF (Fin L → Fin T)).toMeasure :=
    ⟨Measurable.of_discrete.aemeasurable, by
      rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        (baselineCount_hasLaw_binomial K).map_eq]⟩
  have hint := ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  rw [coe_exposedFracUnit, mul_comm] at hint; exact hint

/-- Full-recovery probability of the coupled independent baseline is `Pr(B = L) = p ^ L`. -/
theorem prob_baselineCount_eq_full {L T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF (Fin L → Fin T)).toMeasure).real {t | baselineCount K t = L} =
      exposedFrac T K ^ L := by
  rw [prob_baselineCount_eq, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
    mul_one]

/-- Fragment-suppression ratio `G_frag = 𝔼[B] / 𝔼[N] = L * (1 - p) / (1 - p ^ L)` for
`0 < K.card < T` and `1 ≤ L`. -/
theorem fragment_suppression_ratio {L T : ℕ} [NeZero T] (K : Finset (Fin T))
    (hK0 : 0 < K.card) (hKT : K.card < T) (hL : 1 ≤ L) :
    (∫ t, (baselineCount K t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure) /
        (∫ t, (directPrefixLen K t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure) =
      (L : ℝ) * (1 - exposedFrac T K) / (1 - exposedFrac T K ^ L) := by
  rw [expectation_baselineCount, expectation_directPrefixLen_closed K hKT]
  have hp0 : 0 < exposedFrac T K := (exposedFrac_pos_iff K).2 hK0
  have hp1 : exposedFrac T K < 1 := (exposedFrac_lt_one_iff K).2 hKT
  have h1p : 1 - exposedFrac T K ≠ 0 := sub_ne_zero.2 hp1.ne'
  have h1pL : 1 - exposedFrac T K ^ L ≠ 0 :=
    sub_ne_zero.2 (ne_of_gt (pow_lt_one₀ hp0.le hp1 (by omega)))
  field_simp

/-- Default-parameter specialization at `T = 16`, `|K| = 8`, `L = 64`: `𝔼[B] = 32`,
`𝔼[N] = 1 - (1 / 2) ^ 64`, `𝔼[B] / 𝔼[N] = 32 / (1 - (1 / 2) ^ 64)`, and
`Pr(B = 64) = Pr(N = 64) = (1 / 2) ^ 64`. -/
theorem default_fragment_suppression (K : Finset (Fin 16)) (hK : K.card = 8) :
    let μ := (uniformPMF (Fin 64 → Fin 16)).toMeasure
    (∫ t, (baselineCount K t : ℝ) ∂μ = 32) ∧
      (∫ t, (directPrefixLen K t : ℝ) ∂μ = 1 - (1 / 2 : ℝ) ^ 64) ∧
      ((∫ t, (baselineCount K t : ℝ) ∂μ) / (∫ t, (directPrefixLen K t : ℝ) ∂μ) =
        32 / (1 - (1 / 2 : ℝ) ^ 64)) ∧
      (μ.real {t | baselineCount K t = 64} = (1 / 2 : ℝ) ^ 64) ∧
      (μ.real {t | directPrefixLen K t = 64} = (1 / 2 : ℝ) ^ 64) := by
  have hp : exposedFrac 16 K = 1 / 2 := by rw [exposedFrac_def, hK]; norm_num
  have hKT : K.card < 16 := by omega
  have hK0 : 0 < K.card := by omega
  dsimp only
  refine ⟨by rw [expectation_baselineCount, hp]; norm_num,
    by rw [expectation_directPrefixLen_closed K hKT, hp]; ring,
    by rw [fragment_suppression_ratio K hK0 hKT (by omega), hp]; ring,
    by rw [prob_baselineCount_eq_full, hp],
    by rw [prob_directPrefixLen_eq_full, hp]⟩

end BaselineAndFragmentSuppression

section DistinctKeysVisited

/-- Number `D_L` of distinct key indices visited by a length-`L` selector trajectory `t`. -/
def distinctKeysVisited {L T : ℕ} (t : Fin L → Fin T) : ℕ := (Finset.univ.image t).card
/-- Unfolding formula for `distinctKeysVisited`. -/
theorem distinctKeysVisited_def {L T : ℕ} (t : Fin L → Fin T) :
    distinctKeysVisited t = (Finset.univ.image t).card := by unfold distinctKeysVisited; rfl
/-- The number of distinct keys visited is at most the family size `T`. -/
theorem distinctKeysVisited_le {L T : ℕ} (t : Fin L → Fin T) : distinctKeysVisited t ≤ T := by
  rw [distinctKeysVisited_def]
  exact (Finset.univ.image t).card_le_univ.trans_eq (Fintype.card_fin T)

/-- Expected number of distinct keys visited in `L` independent uniform selections:
`𝔼[D_L] = T * (1 - (1 - 1 / T) ^ L)`. -/
theorem expectation_distinctKeysVisited (L T : ℕ) [NeZero T] :
    ∫ t, (distinctKeysVisited t : ℝ) ∂(uniformPMF (Fin L → Fin T)).toMeasure =
      (T : ℝ) * (1 - (1 - 1 / (T : ℝ)) ^ L) := by
  have hmeas : ∀ k : Fin T, MeasurableSet {t' : Fin L → Fin T | k ∈ Finset.univ.image t'} :=
    fun _ ↦ .of_discrete
  have hpt : ∀ t : Fin L → Fin T, (distinctKeysVisited t : ℝ) =
      ∑ k : Fin T, Set.indicator {t' : Fin L → Fin T | k ∈ Finset.univ.image t'}
        (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
    rw [distinctKeysVisited_def, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.univ_inter (Finset.univ.image t), ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k ∈ Finset.univ.image t <;>
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hk, ite_true, ite_false, Nat.cast_one]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas k)]
  have hvisit : ∀ k : Fin T,
      ∫ t, Set.indicator {t' : Fin L → Fin T | k ∈ Finset.univ.image t'} (fun _ ↦ (1 : ℝ)) t
          ∂(uniformPMF (Fin L → Fin T)).toMeasure = 1 - (1 - 1 / (T : ℝ)) ^ L := fun k ↦ by
    rw [integral_indicator_const (1 : ℝ) (hmeas k), smul_eq_mul, mul_one,
      show {t : Fin L → Fin T | k ∈ Finset.univ.image t} =
        {t | ∀ i : Fin L, t i ∈ ({k}ᶜ : Finset (Fin T))}ᶜ by ext t; simp [eq_comm],
      uniformPMF_prob_compl, uniformPMF_prob_forall_mem, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne T)), Nat.cast_one,
      sub_div, div_self (Nat.cast_ne_zero.2 (NeZero.ne T))]
  simp_rw [hvisit]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end DistinctKeysVisited

section CandidateMessageAndDivergence

/-- Single-position probability that neither of two independent uniform candidate selectors is
exposed: `q_0 = (1 - p) ^ 2`. -/
theorem prob_pair_noWitness_single {T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF (Fin T × Fin T)).toMeasure).real {p | p.1 ∉ K ∧ p.2 ∉ K} =
      (1 - exposedFrac T K) ^ 2 := by
  rw [uniformPMF_prod_toMeasure_eq_prod,
    show {p : Fin T × Fin T | p.1 ∉ K ∧ p.2 ∉ K} = {x : Fin T | x ∉ K} ×ˢ {x : Fin T | x ∉ K}
      from rfl,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq,
    uniformPMF_measureReal_setOf, Fintype.card_fin,
    show Finset.univ.filter (fun x : Fin T ↦ x ∉ K) = Kᶜ by ext x; simp [Finset.mem_compl],
    compl_exposedFrac_div]

/-- Single-position probability of no membership witness (the two selectors coincide or both lie
outside `K`): `q_0^mem = p / T + (1 - p) ^ 2`. -/
theorem prob_pair_noMembershipWitness_single {T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF (Fin T × Fin T)).toMeasure).real {p | p.1 = p.2 ∨ (p.1 ∉ K ∧ p.2 ∉ K)} =
      exposedFrac T K / (T : ℝ) + (1 - exposedFrac T K) ^ 2 := by
  have hunion : {p : Fin T × Fin T | p.1 = p.2 ∨ (p.1 ∉ K ∧ p.2 ∉ K)} =
      {p | p.1 = p.2 ∧ p.1 ∈ K} ∪ {p | p.1 ∉ K ∧ p.2 ∉ K} := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases hab : a = b
    · subst hab; by_cases ha : a ∈ K <;> simp [ha]
    · simp [hab]
  have hdisj : Disjoint {p : Fin T × Fin T | p.1 = p.2 ∧ p.1 ∈ K}
      {p : Fin T × Fin T | p.1 ∉ K ∧ p.2 ∉ K} :=
    Set.disjoint_left.2 fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ h2 h1
  rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete, prob_pair_noWitness_single]
  congr 1
  rw [uniformPMF_measureReal_setOf, Fintype.card_prod, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun p : Fin T × Fin T ↦ p.1 = p.2 ∧ p.1 ∈ K).card = K.card :=
    Finset.card_bij (fun p _ ↦ p.1) (fun _ hp ↦ (Finset.mem_filter.1 hp).2.2)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
        have := (Finset.mem_filter.1 h₁).2.1; have := (Finset.mem_filter.1 h₂).2.1
        ext <;> simp_all)
      (fun k hk ↦ ⟨(k, k), by simp [hk], rfl⟩)
  rw [hcard, Nat.cast_mul, exposedFrac_def, div_div]

private lemma prob_pairSeq_forall {m T : ℕ} [NeZero T] (P : Fin T × Fin T → Prop) :
    ((uniformPMF ((Fin m → Fin T) × (Fin m → Fin T))).toMeasure).real
        {p | ∀ i : Fin m, P (p.1 i, p.2 i)} =
      (((uniformPMF (Fin T × Fin T)).toMeasure).real {q | P q}) ^ m := by
  classical
  let e : ((Fin m → Fin T) × (Fin m → Fin T)) ≃ (Fin m → Fin T × Fin T) :=
    ⟨fun p i ↦ (p.1 i, p.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [uniformPMF_measureReal_setOf]
  have hcard : (Finset.univ.filter fun p : (Fin m → Fin T) × (Fin m → Fin T) ↦
        ∀ i : Fin m, P (p.1 i, p.2 i)).card =
      (Finset.univ.filter fun f : Fin m → Fin T × Fin T ↦ ∀ i : Fin m, P (f i)).card :=
    Finset.card_bij (fun p _ ↦ e p)
      (fun _ hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun f hf ↦ ⟨e.symm f, by simpa [e] using hf, e.apply_symm_apply f⟩)
  rw [hcard, Fintype.card_congr e,
    ← uniformPMF_measureReal_setOf (fun f : Fin m → Fin T × Fin T ↦ ∀ i, P (f i)),
    show {f : Fin m → Fin T × Fin T | ∀ i, P (f i)} = {f | ∀ i, f i ∈ Finset.univ.filter P}
      by ext f; simp,
    uniformPMF_prob_forall_mem, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← uniformPMF_measureReal_setOf P]

/-- Probability of no witness across `m` independent post-divergence positions:
`Pr(∀ i, t₁ i ∉ K ∧ t₂ i ∉ K) = ((1 - p) ^ 2) ^ m`. -/
theorem prob_noWitness_seq {m T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF ((Fin m → Fin T) × (Fin m → Fin T))).toMeasure).real
        {p | ∀ i : Fin m, p.1 i ∉ K ∧ p.2 i ∉ K} = ((1 - exposedFrac T K) ^ 2) ^ m := by
  rw [prob_pairSeq_forall (fun q : Fin T × Fin T ↦ q.1 ∉ K ∧ q.2 ∉ K),
    prob_pair_noWitness_single]

/-- Probability of no membership witness across `m` independent post-divergence positions:
`Pr(∀ i, t₁ i = t₂ i ∨ (t₁ i ∉ K ∧ t₂ i ∉ K)) = (p / T + (1 - p) ^ 2) ^ m`. -/
theorem prob_noMembershipWitness_seq {m T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF ((Fin m → Fin T) × (Fin m → Fin T))).toMeasure).real
        {p | ∀ i : Fin m, p.1 i = p.2 i ∨ (p.1 i ∉ K ∧ p.2 i ∉ K)} =
      (exposedFrac T K / (T : ℝ) + (1 - exposedFrac T K) ^ 2) ^ m := by
  rw [prob_pairSeq_forall (fun q : Fin T × Fin T ↦ q.1 = q.2 ∨ (q.1 ∉ K ∧ q.2 ∉ K)),
    prob_pair_noMembershipWitness_single]

/-- Ideal candidate-message guessing success probability with perfect tests and an independent
fair coin flip when no witness occurs: `1 - (1 / 2) * ((1 - p) ^ 2) ^ m`. -/
theorem ideal_candidate_guess_prob {m T : ℕ} [NeZero T] (K : Finset (Fin T)) :
    ((uniformPMF (((Fin m → Fin T) × (Fin m → Fin T)) × Bool)).toMeasure).real
        {ω | (∃ i : Fin m, ω.1.1 i ∈ K ∨ ω.1.2 i ∈ K) ∨ ω.2 = true} =
      1 - (1 / 2 : ℝ) * ((1 - exposedFrac T K) ^ 2) ^ m := by
  have hcompl :
      {ω : ((Fin m → Fin T) × (Fin m → Fin T)) × Bool |
          (∃ i : Fin m, ω.1.1 i ∈ K ∨ ω.1.2 i ∈ K) ∨ ω.2 = true} =
        ({p : (Fin m → Fin T) × (Fin m → Fin T) | ∀ i : Fin m, p.1 i ∉ K ∧ p.2 i ∉ K} ×ˢ
          ({false} : Set Bool))ᶜ := by
    ext ⟨p, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_singleton_iff]
    cases b <;> simp [or_iff_not_imp_left]
  rw [hcompl, uniformPMF_prob_compl, uniformPMF_prod_toMeasure_eq_prod, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    prob_noWitness_seq]
  have hbool : ((uniformPMF Bool).toMeasure).real {false} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      uniformPMF_apply, Fintype.card_bool]; norm_num
  rw [hbool]; ring

/-- Perturbed candidate-message guessing lower bound: if an ideal success event has probability
`1 - (1 / 2) * q₀ ^ m`, test errors occur with probability at most `φ_test`, and
`succIdeal \ testErr ⊆ succ`, then `Pr(succ) ≥ 1 - (1 / 2) * q₀ ^ m - φ_test`. -/
theorem candidate_guess_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {succIdeal testErr succ : Set Ω} {q₀ φ_test : ℝ} {m : ℕ}
    (hIdeal : μ.real succIdeal = 1 - (1 / 2 : ℝ) * q₀ ^ m)
    (hErr : μ.real testErr ≤ φ_test) (hSub : succIdeal \ testErr ⊆ succ) :
    1 - (1 / 2 : ℝ) * q₀ ^ m - φ_test ≤ μ.real succ := by
  classical
  have hcov : succIdeal ⊆ succ ∪ testErr := fun ω hω ↦
    if he : ω ∈ testErr then Or.inr he else Or.inl (hSub ⟨hω, he⟩)
  have hle : μ.real succIdeal ≤ μ.real succ + μ.real testErr :=
    (measureReal_mono hcov).trans (measureReal_union_le succ testErr)
  linarith

/-- Coupled candidate-message guessing lower bound combining the explicit independent-selector
coin-flip model with an error event of probability at most `φ_test`. -/
theorem candidate_guess_lower_bound_coupled {m T : ℕ} [NeZero T] (K : Finset (Fin T))
    {testErr succ : Set (((Fin m → Fin T) × (Fin m → Fin T)) × Bool)} {φ_test : ℝ}
    (hErr : ((uniformPMF _).toMeasure).real testErr ≤ φ_test)
    (hSub : {ω | (∃ i : Fin m, ω.1.1 i ∈ K ∨ ω.1.2 i ∈ K) ∨ ω.2 = true} \ testErr ⊆ succ) :
    1 - (1 / 2 : ℝ) * ((1 - exposedFrac T K) ^ 2) ^ m - φ_test ≤
      ((uniformPMF (((Fin m → Fin T) × (Fin m → Fin T)) × Bool)).toMeasure).real succ :=
  candidate_guess_lower_bound _ (ideal_candidate_guess_prob K) hErr hSub

/-- Probability that two independent uniform post-change selector sequences of length `m` match
at every position is `T⁻¹ ^ m`. -/
theorem prob_postChange_noDivergence (m T : ℕ) [NeZero T] :
    ((uniformPMF ((Fin m → Fin T) × (Fin m → Fin T))).toMeasure).real
        {p | ∀ i : Fin m, p.1 i = p.2 i} = ((T : ℝ)⁻¹) ^ m := by
  rw [prob_pairSeq_forall (fun q : Fin T × Fin T ↦ q.1 = q.2), uniformPMF_measureReal_setOf,
    Fintype.card_prod, Fintype.card_fin]
  have hcard : (Finset.univ.filter fun q : Fin T × Fin T ↦ q.1 = q.2).card = T :=
    (Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq ↦ by
        have := (Finset.mem_filter.1 h₁).2; have := (Finset.mem_filter.1 h₂).2
        ext <;> simp_all)
      (fun k _ ↦ ⟨(k, k), by simp, rfl⟩)).trans (Fintype.card_fin T)
  rw [hcard, Nat.cast_mul, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.2 (NeZero.ne T)),
    one_div]

/-- Averaging the conditional post-change non-divergence probability over a uniformly chosen
changed block position `j : Fin L` gives `(1 / L) * ∑_{m=0}^{L-1} T⁻¹ ^ m`. -/
theorem avg_postChange_noDivergence_eq_sum (L T : ℕ) [NeZero L] [NeZero T] :
    ∫ j : Fin L,
        ((uniformPMF ((Fin (L - 1 - j.val) → Fin T) ×
          (Fin (L - 1 - j.val) → Fin T))).toMeasure).real
          {p | ∀ i : Fin (L - 1 - j.val), p.1 i = p.2 i}
        ∂(uniformPMF (Fin L)).toMeasure =
      (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ((T : ℝ)⁻¹) ^ m := by
  simp_rw [prob_postChange_noDivergence]
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul, toReal_uniformPMF_apply, Fintype.card_fin, ← Finset.mul_sum]
  congr 1
  have hrev : (∑ j : Fin L, ((T : ℝ)⁻¹) ^ (L - 1 - j.val)) = ∑ j : Fin L, ((T : ℝ)⁻¹) ^ j.val :=
    Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
  rw [hrev, Fin.sum_univ_eq_sum_range (fun m ↦ ((T : ℝ)⁻¹) ^ m) L]

/-- Closed-form conditional probability of no selected-index divergence for `1 ≤ L` and `1 < T`:
`(1 / L) * ∑_{m=0}^{L-1} T⁻¹ ^ m = (1 - T⁻¹ ^ L) / (L * (1 - T⁻¹))`. -/
theorem conditional_no_divergence_prob {L T : ℕ} (hL : 1 ≤ L) (hT : 1 < T) :
    (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ((T : ℝ)⁻¹) ^ m =
      (1 - ((T : ℝ)⁻¹) ^ L) / ((L : ℝ) * (1 - (T : ℝ)⁻¹)) := by
  set r : ℝ := (T : ℝ)⁻¹
  have hTpos : (1 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hTpos
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : 1 - r ≠ 0 := sub_ne_zero.2 hr_lt.ne'
  have h2 : r - 1 ≠ 0 := sub_ne_zero.2 hr_lt.ne
  rw [geom_sum_eq hr_lt.ne]
  field_simp; ring

/-- End-to-end closed form for the uniformly averaged post-change non-divergence probability when
`1 ≤ L` and `1 < T`. -/
theorem avg_postChange_noDivergence_closed {L T : ℕ} [NeZero L] [NeZero T] (hT : 1 < T) :
    ∫ j : Fin L,
        ((uniformPMF ((Fin (L - 1 - j.val) → Fin T) ×
          (Fin (L - 1 - j.val) → Fin T))).toMeasure).real
          {p | ∀ i : Fin (L - 1 - j.val), p.1 i = p.2 i}
        ∂(uniformPMF (Fin L)).toMeasure =
      (1 - ((T : ℝ)⁻¹) ^ L) / ((L : ℝ) * (1 - (T : ℝ)⁻¹)) :=
  (avg_postChange_noDivergence_eq_sum L T).trans
    (conditional_no_divergence_prob (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) hT)

/-- When `T = 1` and `1 ≤ L`, the conditional non-divergence probability is `1`. -/
theorem conditional_no_divergence_prob_one {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ)⁻¹ * ∑ m ∈ Finset.range L, ((1 : ℝ)⁻¹) ^ m = 1 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [inv_mul_cancel₀ hLne]

/-- At the default parameters `L = 64` and `T = 16`, the conditional non-divergence probability
equals `(1 / 60) * (1 - 16⁻¹ ^ 64)`. -/
theorem conditional_no_divergence_default :
    (64 : ℝ)⁻¹ * ∑ m ∈ Finset.range 64, ((16 : ℝ)⁻¹) ^ m =
      (1 / 60 : ℝ) * (1 - ((16 : ℝ)⁻¹) ^ 64) := by
  have h := conditional_no_divergence_prob (L := 64) (T := 16) (by omega) (by omega)
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [h]; ring

end CandidateMessageAndDivergence

end Papers.arxiv_2609_38668

end
