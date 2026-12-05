module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2610_29564.ExpectedDegree

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Weak Hubs, Clique Property, and Neighborhood Asymptotics

This module formalizes the binomial law and concentration of the weak-hub set
$\mathcal{W}_\delta$, the high-probability nonempty clique property of $\mathcal{W}_\delta$, and
the asymptotic probabilities of vertex isolation and membership in the closed weak-hub
neighborhood $\widebar{\mathcal{W}}_\delta$ for $\mathbb{G}_n(\alpha, \varepsilon)$ in the
infinite-mean regime $\alpha \in (0, 1)$ under scaling $\varepsilon_n^\alpha = \lambda / n$ (and
more generally $n \varepsilon_n^\alpha \to \lambda$), under standard Lean axioms.

## Main declarations

- **Weak-hub measurability, binomial law, and concentration**:
  `Papers.arxiv_2610_29564.measurableSet_closedWeakHubs_mem`,
  `Papers.arxiv_2610_29564.measurable_card_weakHubs`,
  `Papers.arxiv_2610_29564.measurable_card_closedWeakHubs`,
  `Papers.arxiv_2610_29564.measurableSet_weakHubs_nonempty_isClique`,
  `Papers.arxiv_2610_29564.hasLaw_card_weakHubs`,
  `Papers.arxiv_2610_29564.tendsto_card_weakHubs_le_zero`.
- **Weak-hub nonempty clique property**:
  `Papers.arxiv_2610_29564.tendsto_weakHubs_nonempty_isClique_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_weakHubs_nonempty_isClique`.
- **Isolated-vertex and closed weak-hub neighborhood asymptotics**:
  `Papers.arxiv_2610_29564.tendsto_vertexZero_eq_zero_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_vertexZero_eq_zero`,
  `Papers.arxiv_2610_29564.tendsto_zero_mem_closedWeakHubs_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_zero_mem_closedWeakHubs`,
  `Papers.arxiv_2610_29564.tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs_of_tendsto`,
  `Papers.arxiv_2610_29564.tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 3.1 (`\label{sec:coredelta_prop}`, lines 1154–1231):
  - Lemma 3.4 (`\label{coredeltaexists}`, lines 1154–1171): `hasLaw_card_weakHubs`,
    `tendsto_card_weakHubs_le_zero`, `tendsto_weakHubs_nonempty_isClique_of_tendsto`,
    `tendsto_weakHubs_nonempty_isClique`.
  - Lemma 3.5 (`\label{isolatedornot}`, eq. `\eqref{bla}`, eq. `\eqref{isolatoono2}`,
    lines 1173–1231): `tendsto_vertexZero_eq_zero_of_tendsto`, `tendsto_vertexZero_eq_zero`,
    `tendsto_zero_mem_closedWeakHubs_of_tendsto`, `tendsto_zero_mem_closedWeakHubs`,
    `tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs_of_tendsto`,
    `tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory Measure ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Finset ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. General measurability, filter, and weak-hub binomial helpers -/

private lemma measurableSet_weakHubs_mem (n : ℕ) (α δ : ℝ) (i : Fin n) :
    MeasurableSet {ω : SampleSpace n | i ∈ weakHubs n α δ ω} := by
  have hEq : {ω : SampleSpace n | i ∈ weakHubs n α δ ω} =
      {ω : SampleSpace n | (n : ℝ) ^ ((1 - δ) / α) < ω.1 i} := by
    ext ω; simp [mem_weakHubs_iff]
  rw [hEq]
  exact measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)

private lemma measurableSet_adj_sample (n : ℕ) (i j : Fin n) :
    MeasurableSet {ω : SampleSpace n | ω.2.Adj i j} :=
  (Set.toFinite {G : SimpleGraph (Fin n) | G.Adj i j}).measurableSet.preimage measurable_snd

/-- Measurability of the event $\{i \in \widebar{\mathcal{W}}_\delta\}$ on `SampleSpace n`. -/
theorem measurableSet_closedWeakHubs_mem (n : ℕ) (α δ : ℝ) (i : Fin n) :
    MeasurableSet {ω : SampleSpace n | i ∈ closedWeakHubs n α δ ω} := by
  have hEq : {ω : SampleSpace n | i ∈ closedWeakHubs n α δ ω} =
      {ω | i ∈ weakHubs n α δ ω} ∪
        ⋃ j : Fin n, ({ω | j ∈ weakHubs n α δ ω} ∩ {ω | ω.2.Adj i j}) := by
    ext ω; simp [mem_closedWeakHubs_iff]
  rw [hEq]
  exact (measurableSet_weakHubs_mem n α δ i).union (MeasurableSet.iUnion fun j ↦
    (measurableSet_weakHubs_mem n α δ j).inter (measurableSet_adj_sample n i j))

/-- Measurability of the weak-hub count $|\mathcal{W}_\delta|$ on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_card_weakHubs (n : ℕ) (α δ : ℝ) :
    Measurable (fun ω : SampleSpace n ↦ (weakHubs n α δ ω).card) := by
  classical
  have hEq : (fun ω : SampleSpace n ↦ (weakHubs n α δ ω).card) =
      fun ω ↦ ∑ i : Fin n,
        ({ω' : SampleSpace n | i ∈ weakHubs n α δ ω'}).indicator (fun _ ↦ (1 : ℕ)) ω := by
    ext ω
    have hf : Finset.univ.filter (fun i : Fin n ↦ i ∈ weakHubs n α δ ω) = weakHubs n α δ ω := by
      ext i; simp
    rw [Finset.card_eq_sum_ones, ← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i ∈ weakHubs n α δ ω
    · have hmem : ω ∈ {ω' : SampleSpace n | i ∈ weakHubs n α δ ω'} := h
      rw [ite_eq_left h, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ {ω' : SampleSpace n | i ∈ weakHubs n α δ ω'} := h
      rw [ite_eq_right h, Set.indicator_of_notMem hnot]
  rw [hEq]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_const (a := (1 : ℕ))).indicator (measurableSet_weakHubs_mem n α δ i)

/-- Measurability of $|\widebar{\mathcal{W}}_\delta|$ on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_card_closedWeakHubs (n : ℕ) (α δ : ℝ) :
    Measurable (fun ω : SampleSpace n ↦ (closedWeakHubs n α δ ω).card) := by
  classical
  have hEq : (fun ω : SampleSpace n ↦ (closedWeakHubs n α δ ω).card) =
      fun ω ↦ ∑ i : Fin n,
        ({ω' : SampleSpace n | i ∈ closedWeakHubs n α δ ω'}).indicator (fun _ ↦ (1 : ℕ)) ω := by
    ext ω
    have hf : Finset.univ.filter (fun i : Fin n ↦ i ∈ closedWeakHubs n α δ ω) =
        closedWeakHubs n α δ ω := by
      ext i; simp
    rw [Finset.card_eq_sum_ones, ← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i ∈ closedWeakHubs n α δ ω
    · have hmem : ω ∈ {ω' : SampleSpace n | i ∈ closedWeakHubs n α δ ω'} := h
      rw [ite_eq_left h, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ {ω' : SampleSpace n | i ∈ closedWeakHubs n α δ ω'} := h
      rw [ite_eq_right h, Set.indicator_of_notMem hnot]
  rw [hEq]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_const (a := (1 : ℕ))).indicator (measurableSet_closedWeakHubs_mem n α δ i)

private lemma measurableSet_weakHubs_nonempty (n : ℕ) (α δ : ℝ) :
    MeasurableSet {ω : SampleSpace n | (weakHubs n α δ ω).Nonempty} := by
  rw [show {ω : SampleSpace n | (weakHubs n α δ ω).Nonempty} =
      ⋃ i : Fin n, {ω | i ∈ weakHubs n α δ ω} by ext ω; simp [Finset.Nonempty]]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_weakHubs_mem n α δ i

private lemma measurableSet_weakHubs_isClique (n : ℕ) (α δ : ℝ) :
    MeasurableSet {ω : SampleSpace n |
      Set.Pairwise (weakHubs n α δ ω : Set (Fin n)) ω.2.Adj} := by
  have hEq : {ω : SampleSpace n |
        Set.Pairwise (weakHubs n α δ ω : Set (Fin n)) ω.2.Adj} =
      ⋂ i : Fin n, ⋂ j : Fin n,
        ({ω | i ∈ weakHubs n α δ ω}ᶜ ∪ {ω | j ∈ weakHubs n α δ ω}ᶜ ∪
          if i = j then Set.univ else {ω | ω.2.Adj i j}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.Pairwise, Finset.mem_coe,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro h i j
      by_cases hi : i ∈ weakHubs n α δ ω
      · by_cases hj : j ∈ weakHubs n α δ ω
        · by_cases hij : i = j
          · simp [hij]
          · right; simp [hij, h hi hj hij]
        · left; right; exact hj
      · left; left; exact hi
    · intro h i hi j hj hij
      rcases h i j with ((hni | hnj) | hadj)
      · exact (hni hi).elim
      · exact (hnj hj).elim
      · simpa [hij] using hadj
  rw [hEq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  refine ((measurableSet_weakHubs_mem n α δ i).compl.union
    (measurableSet_weakHubs_mem n α δ j).compl).union ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact measurableSet_adj_sample n i j

/-- Measurability of the event that $\mathcal{W}_\delta$ is a nonempty clique in $\omega.2$. -/
theorem measurableSet_weakHubs_nonempty_isClique (n : ℕ) (α δ : ℝ) :
    MeasurableSet {ω : SampleSpace n |
      (weakHubs n α δ ω).Nonempty ∧ ω.2.IsClique (weakHubs n α δ ω : Set (Fin n))} := by
  have hEq : {ω : SampleSpace n |
      (weakHubs n α δ ω).Nonempty ∧ ω.2.IsClique (weakHubs n α δ ω : Set (Fin n))} =
      {ω | (weakHubs n α δ ω).Nonempty} ∩
        {ω | Set.Pairwise (weakHubs n α δ ω : Set (Fin n)) ω.2.Adj} := rfl
  rw [hEq]
  exact (measurableSet_weakHubs_nonempty n α δ).inter (measurableSet_weakHubs_isClique n α δ)

private lemma tendsto_natCast_mul_of_eventually_eq_div {f : ℕ → ℝ} {lam : ℝ}
    (hf : ∀ᶠ n in atTop, f n = lam / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * f n) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hf] with n hn heq
  rw [heq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

private lemma tendsto_rpow_sub_one_exp_zero {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (δ - 1)) ^ n) atTop (𝓝 0) := by
  have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) ^ δ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hδ₀).comp tendsto_natCast_atTop_atTop)
  have hlim_exp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le : (n : ℝ) ^ (δ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_one (sub_nonpos.mpr hδ₁)
    exact pow_nonneg (sub_nonneg.mpr hpow_le) n
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow_le : (n : ℝ) ^ (δ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_one (sub_nonpos.mpr hδ₁)
    have hpow_nn : 0 ≤ 1 - (n : ℝ) ^ (δ - 1) := sub_nonneg.mpr hpow_le
    have hle_exp : 1 - (n : ℝ) ^ (δ - 1) ≤ Real.exp (-((n : ℝ) ^ (δ - 1))) :=
      Real.one_sub_le_exp_neg _
    have hpow_exp : (1 - (n : ℝ) ^ (δ - 1)) ^ n ≤ (Real.exp (-((n : ℝ) ^ (δ - 1)))) ^ n :=
      pow_le_pow_left₀ hpow_nn hle_exp n
    rw [← Real.exp_nat_mul] at hpow_exp
    refine hpow_exp.trans_eq ?_
    congr 1
    have hmul : (n : ℝ) * (n : ℝ) ^ (δ - 1) = (n : ℝ) ^ δ := by
      calc (n : ℝ) * (n : ℝ) ^ (δ - 1)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (δ - 1) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (δ - 1)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ δ := by ring_nf
    linarith [hmul]

/-- For $n \ge 1$, $\alpha > 0$, and $\delta \le 1$, the weak-hub count $|\mathcal{W}_\delta|$ has
exact binomial distribution $\mathrm{Bin}(n, n^{\delta - 1})$ under `modelLaw n α ε`. -/
theorem hasLaw_card_weakHubs {n : ℕ} (hn : 1 ≤ n) {α δ ε : ℝ} (hα : 0 < α)
    (hδ₁ : δ ≤ 1) :
    HasLaw (fun ω : SampleSpace n ↦ (weakHubs n α δ ω).card)
      Bin(n, ⟨(n : ℝ) ^ (δ - 1),
        Real.rpow_nonneg (Nat.cast_nonneg n) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (sub_nonpos.mpr hδ₁)⟩)
      (modelLaw n α ε) := by
  let p : unitInterval := ⟨(n : ℝ) ^ (δ - 1),
    Real.rpow_nonneg (Nat.cast_nonneg n) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (sub_nonpos.mpr hδ₁)⟩
  let thr : ℝ := (n : ℝ) ^ ((1 - δ) / α)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
  have hthr : 1 ≤ thr := Real.one_le_rpow hn_one (div_nonneg (sub_nonneg.mpr hδ₁) hα.le)
  let X : Fin n → (Fin n → ℝ) → ℕ := fun i w ↦ (Ioi thr).indicator (fun _ ↦ 1) (w i)
  have hm_set : ∀ i : Fin n, MeasurableSet {w : Fin n → ℝ | thr < w i} :=
    fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  have hindW : iIndepFun X (weightLaw n α) :=
    (iIndepFun_eval_weightLaw n α).comp _ (fun _ ↦ (measurable_const (a := (1 : ℕ))).indicator
      measurableSet_Ioi)
  have hberW : ∀ i : Fin n, HasLaw (X i) Ber((1 : ℕ), 0, p) (weightLaw n α) := fun i ↦ by
    have hmX : Measurable (X i) := (measurable_const (a := (1 : ℕ))).indicator (hm_set i)
    refine ⟨hmX.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [map_measureReal_apply hmX (measurableSet_singleton k)]
    have hprob : (weightLaw n α).real {w : Fin n → ℝ | thr < w i} = (p : ℝ) := by
      rw [show {w : Fin n → ℝ | thr < w i} = (fun w : Fin n → ℝ ↦ w i) ⁻¹' Ioi thr from rfl,
        ← map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi,
        (hasLaw_eval_weightLaw n α i).map_eq, paretoLaw_real_Ioi hα hthr]
      change ((n : ℝ) ^ ((1 - δ) / α)) ^ (-α) = (n : ℝ) ^ (δ - 1)
      rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hα.ne']; ring
    match k with
    | 0 =>
      rw [show X i ⁻¹' ({0} : Set ℕ) = ({w : Fin n → ℝ | thr < w i})ᶜ by
          ext w; by_cases h : thr < w i <;> simp [X, h],
        measureReal_compl (hm_set i), probReal_univ, hprob,
        bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
          (by simp) (by simp)]
    | 1 =>
      rw [show X i ⁻¹' ({1} : Set ℕ) = {w : Fin n → ℝ | thr < w i} by
          ext w; by_cases h : thr < w i <;> simp [X, h],
        hprob, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
          (by simp) (by simp)]
    | k + 2 =>
      rw [show X i ⁻¹' ({k + 2} : Set ℕ) = ∅ by ext w; by_cases h : thr < w i <;> simp [X, h],
        measureReal_empty,
        bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
          (by simp) (by simp)]
  have hsumW : HasLaw (fun w : Fin n → ℝ ↦ ∑ i : Fin n, X i w) Bin(n, p) (weightLaw n α) := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindW hberW
  rw [show (fun ω : SampleSpace n ↦ (weakHubs n α δ ω).card) =
      (fun w : Fin n → ℝ ↦ ∑ i : Fin n, X i w) ∘ Prod.fst by
    classical
    ext ω
    have hcard : (weakHubs n α δ ω).card =
        (Finset.univ.filter fun i : Fin n ↦ (n : ℝ) ^ ((1 - δ) / α) < ω.1 i).card :=
      congrArg Finset.card (by ext i; simp [mem_weakHubs_iff])
    simp only [Function.comp_apply, hcard, Finset.card_filter, X, thr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (n : ℝ) ^ ((1 - δ) / α) < ω.1 i <;> simp [h]]
  exact hsumW.comp ⟨measurable_fst.aemeasurable, map_fst_modelLaw n α ε⟩

private lemma measureReal_card_weakHubs_le {n : ℕ} (hn : 1 ≤ n) {α δ ε : ℝ} (hα : 0 < α)
    (hδ₁ : δ < 1) {m : ℕ} (hm : (m : ℝ) < (n : ℝ) ^ δ) :
    (modelLaw n α ε).real {ω | (weakHubs n α δ ω).card ≤ m} ≤
      (n : ℝ) ^ δ / ((n : ℝ) ^ δ - (m : ℝ)) ^ 2 := by
  let p : unitInterval := ⟨(n : ℝ) ^ (δ - 1),
    Real.rpow_nonneg (Nat.cast_nonneg n) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (sub_nonpos.mpr hδ₁.le)⟩
  have hlaw := hasLaw_card_weakHubs hn (ε := ε) hα hδ₁.le
  have hcast : HasLaw (fun ω : SampleSpace n ↦ ((weakHubs n α δ ω).card : ℝ))
      Bin(ℝ, n, p) (modelLaw n α ε) :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).comp hlaw
  have hmem : MemLp (fun ω : SampleSpace n ↦ ((weakHubs n α δ ω).card : ℝ)) 2 (modelLaw n α ε) :=
    hcast.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_map_cast_binomial _))
  set c : ℝ := (n : ℝ) ^ δ - (m : ℝ)
  have hc_pos : 0 < c := sub_pos.mpr hm
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hc_pos
  have hmean : ∫ ω, ((weakHubs n α δ ω).card : ℝ) ∂modelLaw n α ε = (n : ℝ) ^ δ := by
    rw [integral_of_hasLaw_binomial hcast]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    change (n : ℝ) ^ (δ - 1) * (n : ℝ) = (n : ℝ) ^ δ
    conv_rhs => rw [← sub_add_cancel δ 1, Real.rpow_add hn_pos, Real.rpow_one]
  have hvar : Var[fun ω : SampleSpace n ↦ ((weakHubs n α δ ω).card : ℝ); modelLaw n α ε] ≤
      (n : ℝ) ^ δ := by
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hcast]
    have hmul_eq : (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) =
        ((p : ℝ) * (n : ℝ)) * (1 - (p : ℝ)) := by ring
    have hpn : (p : ℝ) * (n : ℝ) = (n : ℝ) ^ δ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      change (n : ℝ) ^ (δ - 1) * (n : ℝ) = (n : ℝ) ^ δ
      conv_rhs => rw [← sub_add_cancel δ 1, Real.rpow_add hn_pos, Real.rpow_one]
    rw [hmul_eq, hpn]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) δ) (sub_le_self 1 p.2.1)
  rw [hmean] at hcheb
  have hsub : {ω : SampleSpace n | (weakHubs n α δ ω).card ≤ m} ⊆
      {ω : SampleSpace n | c ≤ |((weakHubs n α δ ω).card : ℝ) - (n : ℝ) ^ δ|} := fun ω hω ↦ by
    have hm_le : ((weakHubs n α δ ω).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hω
    exact (show c ≤ (n : ℝ) ^ δ - ((weakHubs n α δ ω).card : ℝ) by linarith).trans
      (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
  have hle1 : (modelLaw n α ε).real {ω | (weakHubs n α δ ω).card ≤ m} ≤
      (modelLaw n α ε).real {ω | c ≤ |((weakHubs n α δ ω).card : ℝ) - (n : ℝ) ^ δ|} :=
    measureReal_mono hsub
  have hle2 : (modelLaw n α ε).real {ω | c ≤ |((weakHubs n α δ ω).card : ℝ) - (n : ℝ) ^ δ|} ≤
      Var[fun ω : SampleSpace n ↦ ((weakHubs n α δ ω).card : ℝ); modelLaw n α ε] / c ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c)))
  exact hle1.trans (hle2.trans (div_le_div_of_nonneg_right hvar (sq_nonneg c)))

/-- For $\alpha > 0$, $\delta \in (0, 1)$, any sequence $\varepsilon : \mathbb{N} \to \mathbb{R}$,
and any fixed $m \in \mathbb{N}$, $\mathbb{P}(|\mathcal{W}_\delta| \le m) \to 0$ as
$n \to \infty$. -/
theorem tendsto_card_weakHubs_le_zero {α δ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (ε : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω | (weakHubs n α δ ω).card ≤ m})
      atTop (𝓝 0) := by
  have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ₀).comp tendsto_natCast_atTop_atTop
  have hsub_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ - (m : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(m : ℝ)) hpow_top
  have hbound : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ / ((n : ℝ) ^ δ - (m : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ δ - (m : ℝ))⁻¹ * (1 - (m : ℝ) * ((n : ℝ) ^ δ)⁻¹)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ δ - (m : ℝ))⁻¹) atTop (𝓝 0) :=
        hsub_top.inv_tendsto_atTop
      have h2 : Tendsto (fun n : ℕ ↦ (1 - (m : ℝ) * ((n : ℝ) ^ δ)⁻¹)⁻¹) atTop (𝓝 1) := by
        have hsub : Tendsto (fun n : ℕ ↦ 1 - (m : ℝ) * ((n : ℝ) ^ δ)⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hpow_top.inv_tendsto_atTop.const_mul (m : ℝ))
        have h1ne : (1 : ℝ) ≠ 0 := one_ne_zero
        simpa using hsub.inv₀ h1ne
      simpa using h1.mul h2
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      hpow_top.eventually_gt_atTop ((m : ℝ) + 1)] with n hn hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) δ
    have hsub_ne : (n : ℝ) ^ δ - (m : ℝ) ≠ 0 := by linarith
    field_simp [hn_pos.ne', hsub_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hpow_top.eventually_gt_atTop (m : ℝ)] with n hn hgt
  exact measureReal_card_weakHubs_le hn hα hδ₁ hgt

/-! ### 2. Weak hubs form a nonempty clique w.h.p. -/

/-- For $\alpha > 0$, $\delta \in (0, 1/2)$, $\lambda > 0$, and $n \varepsilon_n^\alpha \to \lambda$
with $\varepsilon_n > 0$ eventually, the weak-hub set `weakHubs n α δ` is a nonempty clique in
$\mathbb{G}_n(\alpha, \varepsilon_n)$ with probability tending to $1$. -/
theorem tendsto_weakHubs_nonempty_isClique_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω |
      (weakHubs n α δ ω).Nonempty ∧
        ω.2.IsClique (weakHubs n α δ ω : Set (Fin n))})
      atTop (𝓝 1) := by
  have h1m2δ : 0 < 1 - 2 * δ := by linarith
  have hprod_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) * (n : ℝ) ^ (1 - 2 * δ))
      atTop atTop :=
    Tendsto.pos_mul_atTop hlam hε_lim ((tendsto_rpow_atTop h1m2δ).comp tendsto_natCast_atTop_atTop)
  have hzero_empty : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (δ - 1)) ^ n) atTop (𝓝 0) :=
    tendsto_rpow_sub_one_exp_zero hδ₀ (by linarith)
  have hlim_one : Tendsto (fun n : ℕ ↦ 1 - (1 - (n : ℝ) ^ (δ - 1)) ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hzero_empty
  refine hlim_one.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hε_pos,
    hprod_top.eventually_ge_atTop (1 : ℝ)] with n hn hpos hge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_ae_clique : ∀ᵐ ω ∂modelLaw n α (ε n),
      ω.2.IsClique (weakHubs n α δ ω : Set (Fin n)) := by
    rw [ae_iff]
    have hm_cl : MeasurableSet {ω : SampleSpace n |
        ¬ Set.Pairwise (weakHubs n α δ ω : Set (Fin n)) ω.2.Adj} :=
      (measurableSet_weakHubs_isClique n α δ).compl
    change modelLaw n α (ε n) {ω : SampleSpace n |
        ¬ Set.Pairwise (weakHubs n α δ ω : Set (Fin n)) ω.2.Adj} = 0
    rw [modelLaw_def, Measure.compProd_apply hm_cl]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm_cl)).mpr ?_
    refine ae_of_all _ fun w ↦ ?_
    change graphKernel n (ε n) w
      (Prod.mk w ⁻¹' {ω : SampleSpace n |
        ¬ Set.Pairwise (weakHubs n α δ ω : Set (Fin n)) ω.2.Adj}) = 0
    rw [graphKernel_apply, measure_eq_zero_iff_ae_notMem]
    have h_ae : ∀ᵐ G ∂SimpleGraph.inhomogeneousRandomMeasure (Fin n)
        (sym2EdgeProb (edgeProbUnit (ε n)) (edgeProbUnit_symm (ε n)) w),
        Set.Pairwise (weakHubs n α δ (w, G) : Set (Fin n)) G.Adj := by
      rw [SimpleGraph.ae_iff_inhomogeneousRandomMeasure]
      intro G hG_pos i hi j hj hij
      by_contra hnot_adj
      have hlt1 := (SimpleGraph.inhomogeneousWeight_pos_iff.mp hG_pos).2 s(i, j)
        (Sym2.mk_isDiag_iff.not.mpr hij) hnot_adj
      rw [sym2EdgeProb_mk] at hlt1
      have hwi_pos : 0 < w i := (Real.rpow_pos_of_pos hn_pos _).trans (mem_weakHubs_iff.mp hi)
      have hwj_pos : 0 < w j := (Real.rpow_pos_of_pos hn_pos _).trans (mem_weakHubs_iff.mp hj)
      have hpow_prod : 1 ≤ ((ε n) * w i * w j) ^ α := by
        have h1 : (n : ℝ) ^ ((1 - δ) / α) < w i := mem_weakHubs_iff.mp hi
        have h2 : (n : ℝ) ^ ((1 - δ) / α) < w j := mem_weakHubs_iff.mp hj
        have hmul : (n : ℝ) ^ (2 * (1 - δ) / α) < w i * w j := by
          have hp : (n : ℝ) ^ ((1 - δ) / α) * (n : ℝ) ^ ((1 - δ) / α) =
              (n : ℝ) ^ (2 * (1 - δ) / α) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          rw [← hp]
          exact mul_lt_mul'' h1 h2 (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)
        have hpow_w : (n : ℝ) ^ (2 * (1 - δ)) ≤ (w i * w j) ^ α := by
          rw [show (n : ℝ) ^ (2 * (1 - δ)) = ((n : ℝ) ^ (2 * (1 - δ) / α)) ^ α by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hα₀.ne']]
          exact Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hmul.le hα₀.le
        rw [mul_assoc, Real.mul_rpow hpos.le (mul_pos hwi_pos hwj_pos).le]
        have hge_n : ((n : ℝ) * (ε n) ^ α) * (n : ℝ) ^ (1 - 2 * δ) ≤
            (ε n) ^ α * (n : ℝ) ^ (2 * (1 - δ)) := by
          have hr : (n : ℝ) * (n : ℝ) ^ (1 - 2 * δ) = (n : ℝ) ^ (2 * (1 - δ)) := by
            calc (n : ℝ) * (n : ℝ) ^ (1 - 2 * δ)
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - 2 * δ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 + (1 - 2 * δ)) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ (2 * (1 - δ)) := by ring_nf
          rw [mul_right_comm, hr, mul_comm]
        exact hge1.trans (hge_n.trans (mul_le_mul_of_nonneg_left hpow_w
          (Real.rpow_nonneg hpos.le _)))
      have h1_le : 1 ≤ ε n * w i * w j := by
        by_contra hlt
        have hpow_lt : ((ε n) * w i * w j) ^ α < 1 :=
          Real.rpow_lt_one (by positivity) (not_le.mp hlt) hα₀
        linarith
      rw [coe_edgeProbUnit_of_nonneg hpos.le hwi_pos.le hwj_pos.le, min_eq_right h1_le] at hlt1
      exact lt_irrefl 1 hlt1
    filter_upwards [h_ae] with G hG hmem
    exact hmem hG
  have hcongr : {ω : SampleSpace n |
      (weakHubs n α δ ω).Nonempty ∧
        ω.2.IsClique (weakHubs n α δ ω : Set (Fin n))} =ᵐ[modelLaw n α (ε n)]
      {ω : SampleSpace n | (weakHubs n α δ ω).Nonempty} := by
    filter_upwards [h_ae_clique] with ω hω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  have hcompl : ({ω : SampleSpace n | (weakHubs n α δ ω).Nonempty})ᶜ =
      {ω : SampleSpace n | (weakHubs n α δ ω).card = 0} := by
    ext ω; simp [Finset.card_eq_zero]
  rw [measureReal_congr hcongr,
    show {ω : SampleSpace n | (weakHubs n α δ ω).Nonempty} =
      ({ω : SampleSpace n | (weakHubs n α δ ω).card = 0})ᶜ by rw [← hcompl, compl_compl],
    measureReal_compl (by rw [← hcompl]; exact (measurableSet_weakHubs_nonempty n α δ).compl),
    probReal_univ, modelLaw_real_card_weakHubs_eq_zero hn hα₀ (by linarith)]

/-- Under exact scaling $\varepsilon_n^\alpha = \lambda / n$ eventually with $\alpha > 0$,
$\lambda > 0$, and $\delta \in (0, 1/2)$, $\mathbb{P}(\mathcal{W}_\delta
\text{ is a nonempty clique}) \to 1$ as $n \to \infty$. -/
theorem tendsto_weakHubs_nonempty_isClique {α δ lam : ℝ}
    (hα₀ : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_eq : ∀ᶠ n in atTop, (ε n) ^ α = lam / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω |
      (weakHubs n α δ ω).Nonempty ∧
        ω.2.IsClique (weakHubs n α δ ω : Set (Fin n))})
      atTop (𝓝 1) :=
  tendsto_weakHubs_nonempty_isClique_of_tendsto hα₀ hδ₀ hδ₁ hlam hε_pos
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

/-! ### 3. Isolated vertices and closed weak-hub neighborhood asymptotics -/

/-- For $\alpha \in (0, 1)$, $\lambda > 0$, and $n \varepsilon_n^\alpha \to \lambda$ with
$\varepsilon_n > 0$ eventually, $\mathbb{P}(D_n(0) = 0) \to \xi_\lambda$. -/
theorem tendsto_vertexZero_eq_zero_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω | vertexZero n ω = 0})
      atTop (𝓝 (xiConst α lam)) := by
  have hdist :=
    tendstoInDistribution_degree_mixedPoisson_lt_one_of_tendsto hα₀ hα₁ hlam hε_pos hε_lim
  have hsing := (ProbabilityTheory.tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
    (fun n ↦ (measurable_vertexZero n).aemeasurable) aemeasurable_id).mp hdist 0
  have hpre : ∀ n : ℕ, vertexZero n ⁻¹' ({0} : Set ℕ) = {ω | vertexZero n ω = 0} :=
    fun _ ↦ rfl
  simp only [hpre, Set.preimage_id_eq, id_eq,
    TauCeti.Probability.mixedPoissonMeasure_real_singleton] at hsing
  have hxi : (∫ x : ℝ≥0, Real.exp (-(x : ℝ)) * (x : ℝ) ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ)
      ∂degreeMixingLaw α lam) = xiConst α lam := by
    rw [degreeMixingLaw_def, integral_map (measurable_degreeMixingMap α lam).aemeasurable
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ Real.exp (-(x : ℝ)) * (x : ℝ) ^ 0 /
        ((Nat.factorial 0 : ℕ) : ℝ)).aestronglyMeasurable, xiConst_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_one_le_paretoLaw α] with w hw
    have hw_pos : 0 < w := zero_lt_one.trans_le hw
    have hnn : 0 ≤ (lam / (1 - α)) * w ^ α :=
      mul_nonneg (div_pos hlam (sub_pos.mpr hα₁)).le (Real.rpow_nonneg hw_pos.le α)
    simp only [degreeMixingMap_def, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [ite_eq_left (⟨hα₀, hα₁⟩ : 0 < α ∧ α < 1), Real.coe_toNNReal _ hnn]
    congr 1; ring
  exact hxi ▸ hsing

/-- Under exact scaling $\varepsilon_n^\alpha = \lambda / n$ eventually with $\alpha \in (0, 1)$
and $\lambda > 0$, $\mathbb{P}(D_n(0) = 0) \to \xi_\lambda$. -/
theorem tendsto_vertexZero_eq_zero {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_eq : ∀ᶠ n in atTop, (ε n) ^ α = lam / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (modelLaw n α (ε n)).real {ω | vertexZero n ω = 0})
      atTop (𝓝 (xiConst α lam)) :=
  tendsto_vertexZero_eq_zero_of_tendsto hα₀ hα₁ hlam hε_pos
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

private lemma cond_not_mem_closedWeakHubs_zero_eq {n : ℕ} (hn : 1 ≤ n)
    (α δ ε : ℝ) (w : Fin n → ℝ) :
    (graphKernel n ε w).real
        (Prod.mk w ⁻¹' {ω : SampleSpace n |
          ¬ (∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω)}) =
      if w ⟨0, hn⟩ ≤ (n : ℝ) ^ ((1 - δ) / α) then
        ∏ j : {j : Fin n // j ≠ ⟨0, hn⟩},
          if (n : ℝ) ^ ((1 - δ) / α) < w j.1 then
            1 - (edgeProbUnit ε (w ⟨0, hn⟩) (w j.1) : ℝ)
          else 1
      else 0 := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  set thr : ℝ := (n : ℝ) ^ ((1 - δ) / α)
  by_cases hw₀ : w i₀ ≤ thr
  · rw [ite_eq_left hw₀]
    let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j ≠ i₀ ∧ thr < w j)
    let B : Finset (Sym2 (Fin n)) := J.image (fun j ↦ s(i₀, j))
    have hinj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, (s(i₀, j₁) : Sym2 (Fin n)) = s(i₀, j₂) → j₁ = j₂ := by
      intro j₁ hj₁ j₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, hji⟩
      · rfl
      · exact ((Finset.mem_filter.mp hj₁).2.1 hji).elim
    have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_filter.mp hj).2.1.symm
    have hset : Prod.mk w ⁻¹' {ω : SampleSpace n |
          ¬ (∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω)} =
        {G : SimpleGraph (Fin n) |
          (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∈ G.edgeSet) ∧ ∀ e ∈ B, e ∉ G.edgeSet} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_closedWeakHubs_iff, mem_weakHubs_iff,
        not_exists, not_or, Finset.notMem_empty, false_imp_iff, implies_true, true_and,
        B, J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h e he heG
        obtain ⟨j, ⟨hne, hwj⟩, rfl⟩ := he
        exact (h hn).2 j ⟨hwj, by simpa using heG⟩
      · intro h _
        refine ⟨not_lt.mpr hw₀, fun j hcon ↦ ?_⟩
        exact h s(i₀, j) ⟨j, ⟨hcon.2.ne', hcon.1⟩, rfl⟩ (by simpa using hcon.2)
    rw [hset, graphKernel_apply, measureReal_def,
      SimpleGraph.inhomogeneousRandomMeasure_cylinder _ (by simp) hB_nd
        (Finset.disjoint_empty_left B),
      Finset.prod_empty, one_mul,
      ENNReal.toReal_ofReal
        (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (sym2EdgeProb _ _ w e).2.2),
      Finset.prod_image hinj]
    simp only [sym2EdgeProb_mk]
    let Jsub : Finset {j : Fin n // j ≠ i₀} := Finset.univ.filter (fun j ↦ thr < w j.1)
    have hbij : (∏ j ∈ J, (1 - (edgeProbUnit ε (w i₀) (w j) : ℝ))) =
        ∏ j ∈ Jsub, (1 - (edgeProbUnit ε (w i₀) (w j.1) : ℝ)) :=
      Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2.1⟩)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2,
          (Finset.mem_filter.mp hj).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.prod_filter]
  · rw [ite_eq_right hw₀]
    have hgt : thr < w i₀ := not_le.mp hw₀
    have hset : Prod.mk w ⁻¹' {ω : SampleSpace n |
          ¬ (∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω)} = ∅ := by
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_closedWeakHubs_iff, mem_weakHubs_iff,
        not_exists, not_or, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨hn, fun h ↦ h.1 hgt⟩
    rw [hset, measureReal_empty]

private lemma prob_not_zero_mem_closedWeakHubs {n : ℕ} (hn : 1 ≤ n) (α δ ε : ℝ) :
    (modelLaw n α ε).real {ω : SampleSpace n |
        ¬ (∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω)} =
      ∫ w₀ in Iic ((n : ℝ) ^ ((1 - δ) / α)),
        (1 - ∫ y in Ioi ((n : ℝ) ^ ((1 - δ) / α)), (edgeProbUnit ε w₀ y : ℝ) ∂paretoLaw α) ^
          (n - 1) ∂paretoLaw α := by
  let i₀ : Fin n := ⟨0, hn⟩
  set thr : ℝ := (n : ℝ) ^ ((1 - δ) / α)
  have hm_set : MeasurableSet {ω : SampleSpace n |
      ¬ (∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω)} := by
    have hEq : {ω : SampleSpace n |
        ¬ (∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω)} =
        ({ω : SampleSpace n | i₀ ∈ closedWeakHubs n α δ ω})ᶜ := by
      ext ω; simp [i₀, hn]
    rw [hEq]
    exact (measurableSet_closedWeakHubs_mem n α δ i₀).compl
  rw [measureReal_modelLaw_eq_integral n α ε hm_set]
  simp_rw [cond_not_mem_closedWeakHubs_zero_eq hn α δ ε]
  let pPred : Fin n → Prop := fun j ↦ j = i₀
  let eSub := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) pPred).symm
  have hmp := (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ paretoLaw α) pPred).symm
  let Fw : (Fin n → ℝ) → ℝ := fun w ↦
    if w i₀ ≤ thr then
      ∏ j : {j : Fin n // j ≠ i₀},
        if thr < w j.1 then 1 - (edgeProbUnit ε (w i₀) (w j.1) : ℝ) else 1
    else 0
  have hint_Fw : Integrable Fw (weightLaw n α) := by
    have hm_Fw : Measurable Fw := by
      refine Measurable.ite (measurableSet_le (measurable_pi_apply i₀) measurable_const) ?_
        measurable_const
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      refine Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j.1)) ?_
        measurable_const
      have hpair : Measurable (fun w : Fin n → ℝ ↦ (w i₀, w j.1)) :=
        (measurable_pi_apply i₀).prodMk (measurable_pi_apply j.1)
      have hep : Measurable (fun w : Fin n → ℝ ↦ (edgeProbUnit ε (w i₀) (w j.1) : ℝ)) :=
        measurable_subtype_coe.comp ((measurable_uncurry_edgeProbUnit ε).comp hpair)
      exact measurable_const.sub hep
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm_Fw.aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    dsimp only [Fw]
    split_ifs
    · have h0 : ∀ j : {j : Fin n // j ≠ i₀}, 0 ≤
          if thr < w j.1 then 1 - (edgeProbUnit ε (w i₀) (w j.1) : ℝ) else 1 := fun j ↦ by
        split_ifs
        · exact sub_nonneg.mpr (edgeProbUnit ε (w i₀) (w j.1)).2.2
        · exact zero_le_one
      have h1 : ∀ j : {j : Fin n // j ≠ i₀},
          (if thr < w j.1 then 1 - (edgeProbUnit ε (w i₀) (w j.1) : ℝ) else 1) ≤ 1 := fun j ↦ by
        split_ifs
        · exact sub_le_self 1 (edgeProbUnit ε (w i₀) (w j.1)).2.1
        · exact le_rfl
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ h0 j)]
      exact Finset.prod_le_one₀ (fun j _ ↦ h0 j) (fun j _ ↦ h1 j)
    · simp
  have hint_fub := integral_prod (Fw ∘ eSub)
    ((hmp.integrable_comp_emb eSub.measurableEmbedding).mpr hint_Fw)
  dsimp only [Function.comp_def] at hint_fub
  change ∫ w, Fw w ∂weightLaw n α = _
  rw [weightLaw_def, ← hmp.integral_comp', hint_fub]
  let huniq : Unique (Subtype pPred) :=
    { default := ⟨i₀, rfl⟩, uniq := fun ⟨j, hj⟩ ↦ Subtype.ext hj }
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm
      (paretoLaw α)
      (@Measure.pi (Subtype pPred) _ (Subtype.fintype pPred) _ fun _ ↦ paretoLaw α) := by
    convert (measurePreserving_funUnique (paretoLaw α) (Subtype pPred)).symm
  have hint_u := hmp1.integral_comp' (fun u : Subtype pPred → ℝ ↦
    ∫ y : {j : Fin n // ¬ pPred j} → ℝ, Fw (eSub (u, y))
      ∂Measure.pi (fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α))
  rw [← hint_u]
  have hinner : ∀ x : ℝ,
      (∫ y : {j : Fin n // ¬ pPred j} → ℝ,
        Fw (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y))
        ∂Measure.pi (fun _ : {j : Fin n // ¬ pPred j} ↦ paretoLaw α)) =
        (Iic thr).indicator (fun w₀ ↦
          (1 - ∫ y in Ioi thr, (edgeProbUnit ε w₀ y : ℝ) ∂paretoLaw α) ^ (n - 1)) x := by
    intro x
    have heval₀ : ∀ y : {j : Fin n // ¬ pPred j} → ℝ,
        eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) i₀ = x := fun y ↦ by
      simp [eSub, pPred, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique]
    have heval₁ : ∀ (j : {j : Fin n // ¬ pPred j}) (y : {j : Fin n // ¬ pPred j} → ℝ),
        eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) j.1 = y j := fun j y ↦ by
      simp [eSub, pPred, MeasurableEquiv.piEquivPiSubtypeProd, j.2]
    by_cases hx : x ≤ thr
    · rw [Set.indicator_of_mem hx]
      have hFun : (fun y : {j : Fin n // ¬ pPred j} → ℝ ↦
          Fw (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y))) =
          fun y ↦ ∏ j : {j : Fin n // ¬ pPred j},
            (1 - (Ioi thr).indicator (fun z ↦ (edgeProbUnit ε x z : ℝ)) (y j)) := by
        ext y
        dsimp only [Fw]
        rw [heval₀ y, ite_eq_left hx]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj1 : eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) j.1 = y j :=
          heval₁ j y
        have h0x : eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) i₀ = x :=
          heval₀ y
        change (if thr < eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) j.1 then
            1 - (edgeProbUnit ε
              (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) i₀)
              (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y) j.1) : ℝ)
          else 1) = 1 - (Ioi thr).indicator (fun z ↦ (edgeProbUnit ε x z : ℝ)) (y j)
        rw [h0x, hj1]
        by_cases hj : thr < y j <;> simp [hj]
      rw [hFun, integral_fintype_prod_eq_pow
        (f := fun z ↦ 1 - (Ioi thr).indicator (fun z' ↦ (edgeProbUnit ε x z' : ℝ)) z)]
      have hcard_sub : Fintype.card {j : Fin n // ¬ pPred j} = n - 1 := by
        have hcomp := Fintype.card_subtype_compl pPred
        have h1 : @Fintype.card {x // pPred x} (Fintype.subtypeEq i₀) = 1 :=
          @Fintype.card_unique _ huniq (Fintype.subtypeEq i₀)
        rw [Fintype.card_fin] at hcomp
        rw [hcomp, h1]
      rw [hcard_sub]
      congr 1
      have hint_ind : Integrable
          ((Ioi thr).indicator (fun z ↦ (edgeProbUnit ε x z : ℝ))) (paretoLaw α) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun z ↦ ?_)
        · exact ((measurable_subtype_coe.comp ((measurable_uncurry_edgeProbUnit ε).comp
            ((measurable_const (a := x)).prodMk measurable_id))).indicator
              measurableSet_Ioi).aestronglyMeasurable
        · by_cases hz : thr < z
          · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (edgeProbUnit ε x z).2.1]
            exact (edgeProbUnit ε x z).2.2
          · simp [hz]
      rw [integral_sub (integrable_const 1) hint_ind, integral_const, probReal_univ, one_smul,
        integral_indicator measurableSet_Ioi]
    · rw [Set.indicator_of_notMem hx]
      have hFun : (fun y : {j : Fin n // ¬ pPred j} → ℝ ↦
          Fw (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y))) = fun _ ↦ 0 := by
        ext y; dsimp only [Fw]; rw [heval₀ y, ite_eq_right hx]
      rw [hFun, integral_zero]
  have hcomp_eq : (fun x : ℝ ↦ ∫ (y : {j // ¬ pPred j} → ℝ),
      Fw (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y))
      ∂Measure.pi fun _ ↦ paretoLaw α) =
      (Iic thr).indicator (fun w₀ ↦
        (1 - ∫ y in Ioi thr, (edgeProbUnit ε w₀ y : ℝ) ∂paretoLaw α) ^ (n - 1)) :=
    funext hinner
  change ∫ x, (fun x : ℝ ↦ ∫ (y : {j // ¬ pPred j} → ℝ),
      Fw (eSub ((MeasurableEquiv.funUnique (Subtype pPred) ℝ).symm x, y))
      ∂Measure.pi fun _ ↦ paretoLaw α) x ∂paretoLaw α = _
  rw [hcomp_eq, integral_indicator measurableSet_Iic]

private lemma setIntegral_Ioi_edgeProbUnit_tail_eq {α ε w₀ a : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hε : 0 < ε) (hw₀ : 0 < w₀) (ha1 : 1 ≤ a) (ha_lt : a < 1 / (ε * w₀)) :
    (∫ y in Ioi a, (edgeProbUnit ε w₀ y : ℝ) ∂paretoLaw α) =
      (1 / (1 - α)) * (ε * w₀) ^ α - (α / (1 - α)) * (ε * w₀) * a ^ (1 - α) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have hew_pos : 0 < ε * w₀ := mul_pos hε hw₀
  set b : ℝ := 1 / (ε * w₀)
  have hb_pos : 0 < b := one_div_pos.mpr hew_pos
  have h1mα : (1 - α : ℝ) ≠ 0 := (sub_pos.mpr hα₁).ne'
  have h_eq_res : (∫ y in Ioi a, (edgeProbUnit ε w₀ y : ℝ) ∂paretoLaw α) =
      ∫ y in Ioi a, (α * y ^ (-(α + 1))) * (edgeProbUnit ε w₀ y : ℝ) := by
    rw [← integral_indicator measurableSet_Ioi,
      integral_paretoLaw_eq_setIntegral_Ioi hα₀,
      ← integral_indicator measurableSet_Ioi]
    have hsub1 : Ioi a ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi ha1
    have hind : (Ioi a).indicator (fun y ↦ (α * y ^ (-(α + 1))) * (edgeProbUnit ε w₀ y : ℝ)) =
        (Ioi (1 : ℝ)).indicator
          (fun y ↦ (α * y ^ (-(α + 1))) •
            ((Ioi a).indicator (fun z ↦ (edgeProbUnit ε w₀ z : ℝ)) y)) := by
      ext y
      by_cases hy_a : y ∈ Ioi a
      · have hy_1 : y ∈ Ioi (1 : ℝ) := hsub1 hy_a
        simp only [Set.indicator_of_mem hy_a, Set.indicator_of_mem hy_1, smul_eq_mul]
      · by_cases hy_1 : y ∈ Ioi (1 : ℝ)
        · simp only [Set.indicator_of_notMem hy_a, Set.indicator_of_mem hy_1, smul_zero]
        · simp only [Set.indicator_of_notMem hy_a, Set.indicator_of_notMem hy_1]
    rw [← integral_indicator measurableSet_Ioi, ← hind]
  rw [h_eq_res]
  have hsplit : Ioi a = Ioc a b ∪ Ioi b := by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hy ↦ (le_or_gt y b).imp (fun h ↦ ⟨hy, h⟩) id,
      fun hy ↦ hy.elim (fun h ↦ h.1) (lt_trans ha_lt ·)⟩
  have hIoc_fn : ∀ y ∈ Icc a b,
      α * y ^ (-(α + 1)) * (edgeProbUnit ε w₀ y : ℝ) = (α * (ε * w₀)) * y ^ (-α) := fun y hy ↦ by
    have hy_pos : 0 < y := ha_pos.trans_le hy.1
    have hle1 : ε * w₀ * y ≤ 1 :=
      (mul_le_mul_of_nonneg_left hy.2 hew_pos.le).trans_eq (mul_div_cancel₀ 1 hew_pos.ne')
    rw [coe_edgeProbUnit_of_nonneg hε.le hw₀.le hy_pos.le, min_eq_left hle1]
    have hpow : y ^ (-(α + 1)) * y = y ^ (-α) := by
      calc y ^ (-(α + 1)) * y
          = y ^ (-(α + 1)) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y ^ (-(α + 1) + 1) := (Real.rpow_add hy_pos _ _).symm
        _ = y ^ (-α) := by ring_nf
    calc α * y ^ (-(α + 1)) * (ε * w₀ * y)
        = (α * (ε * w₀)) * (y ^ (-(α + 1)) * y) := by ring
      _ = (α * (ε * w₀)) * y ^ (-α) := by rw [hpow]
  have hIoi_fn : EqOn (fun y ↦ α * y ^ (-(α + 1)) * (edgeProbUnit ε w₀ y : ℝ))
      (fun y ↦ α * y ^ (-(α + 1))) (Ioi b) := fun y hy ↦ by
    have hy_pos : 0 < y := hb_pos.trans hy
    have hge1 : 1 ≤ ε * w₀ * y := by
      rw [← mul_div_cancel₀ 1 hew_pos.ne']; exact mul_le_mul_of_nonneg_left hy.le hew_pos.le
    dsimp only
    rw [coe_edgeProbUnit_of_nonneg hε.le hw₀.le hy_pos.le, min_eq_right hge1, mul_one]
  have h_Ioc : IntegrableOn (fun y ↦ α * y ^ (-(α + 1)) * (edgeProbUnit ε w₀ y : ℝ))
      (Ioc a b) := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (α * (ε * w₀)) * y ^ (-α)) (Icc a b) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ha_pos.trans_le hy.1).ne')
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun y hy ↦ (hIoc_fn y (Ioc_subset_Icc_self hy)).symm) measurableSet_Ioc
  have h_Ioi : IntegrableOn (fun y ↦ α * y ^ (-(α + 1)) * (edgeProbUnit ε w₀ y : ℝ)) (Ioi b) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (a := -(α + 1)) (by linarith) hb_pos).const_mul α)
      hIoi_fn.symm measurableSet_Ioi
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_Ioc h_Ioi,
    ← intervalIntegral.integral_of_le ha_lt.le,
    intervalIntegral.integral_congr (fun y hy ↦ hIoc_fn y (by rwa [uIcc_of_le ha_lt.le] at hy)),
    intervalIntegral.integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hIoi_fn,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hb_pos,
    show -(α + 1) + 1 = -α by ring]
  have hnot0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le ha_lt.le]; exact fun h ↦ (ha_pos.trans_le h.1).ne' rfl
  rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩), show (-α + 1 : ℝ) = 1 - α by ring]
  have hb_tail : α * (-b ^ (-α) / -α) = (ε * w₀) ^ α := by
    have hpow : b ^ (-α) = (ε * w₀) ^ α := by
      simp only [b, one_div, Real.inv_rpow hew_pos.le, ← Real.rpow_neg hew_pos.le, neg_neg]
    rw [hpow]; field_simp [hα₀.ne']
  have hb_pow : b ^ (1 - α) = (ε * w₀) ^ (α - 1) := by
    simp only [b, one_div, Real.inv_rpow hew_pos.le, ← Real.rpow_neg hew_pos.le, neg_sub]
  have hew_mul : (ε * w₀) * (ε * w₀) ^ (α - 1) = (ε * w₀) ^ α := by
    calc (ε * w₀) * (ε * w₀) ^ (α - 1)
        = (ε * w₀) ^ (1 : ℝ) * (ε * w₀) ^ (α - 1) := by rw [Real.rpow_one]
      _ = (ε * w₀) ^ (1 + (α - 1)) := (Real.rpow_add hew_pos _ _).symm
      _ = (ε * w₀) ^ α := by ring_nf
  rw [hb_tail, hb_pow]
  calc α * (ε * w₀) * (((ε * w₀) ^ (α - 1) - a ^ (1 - α)) / (1 - α)) + (ε * w₀) ^ α
      = (α / (1 - α)) * ((ε * w₀) * (ε * w₀) ^ (α - 1)) -
          (α / (1 - α)) * (ε * w₀) * a ^ (1 - α) + (ε * w₀) ^ α := by ring
    _ = (α / (1 - α)) * (ε * w₀) ^ α - (α / (1 - α)) * (ε * w₀) * a ^ (1 - α) + (ε * w₀) ^ α := by
        rw [hew_mul]
    _ = (1 / (1 - α)) * (ε * w₀) ^ α - (α / (1 - α)) * (ε * w₀) * a ^ (1 - α) := by
        field_simp [h1mα]; ring

private lemma setIntegral_Ioi_edgeProbUnit_tail_asymp {α δ lam w₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam)
    (hw₀ : 1 ≤ w₀) {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * ∫ y in Ioi ((n : ℝ) ^ ((1 - δ) / α)),
          (edgeProbUnit (ε n) w₀ y : ℝ) ∂paretoLaw α)
      atTop (𝓝 ((lam / (1 - α)) * w₀ ^ α)) := by
  have hw₀_pos : 0 < w₀ := zero_lt_one.trans_le hw₀
  have h1mα : 0 < 1 - α := sub_pos.mpr hα₁
  have hpow_eps_top : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * (ε n) ^ α)⁻¹ * (n : ℝ) ^ δ) atTop atTop :=
    Tendsto.pos_mul_atTop (inv_pos.mpr hlam) (hε_lim.inv₀ hlam.ne')
      ((tendsto_rpow_atTop hδ₀).comp tendsto_natCast_atTop_atTop)
  have hsmall_term : Tendsto (fun n : ℕ ↦
      (α / (1 - α)) *
        (((n : ℝ) * (ε n) ^ α) ^ (1 / α) * (n : ℝ) ^ (-(1 - α) * δ / α) * w₀))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) ^ (1 / α)) atTop
        (𝓝 (lam ^ (1 / α))) :=
      (Real.continuousAt_rpow_const lam (1 / α) (Or.inl hlam.ne')).tendsto.comp hε_lim
    have hneg : 0 < (1 - α) * δ / α :=
      div_pos (mul_pos h1mα hδ₀) hα₀
    have hrpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 - α) * δ / α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
    have hrpow0' : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - α) * δ / α)) atTop (𝓝 0) :=
      hrpow0.congr fun n ↦ by congr 1; ring
    simpa using ((hbase.mul hrpow0').mul_const w₀).const_mul (α / (1 - α))
  have hmain_lim : Tendsto (fun n : ℕ ↦
      ((1 / (1 - α)) * w₀ ^ α) * ((n : ℝ) * (ε n) ^ α) -
        (α / (1 - α)) *
          (((n : ℝ) * (ε n) ^ α) ^ (1 / α) * (n : ℝ) ^ (-(1 - α) * δ / α) * w₀))
      atTop (𝓝 ((lam / (1 - α)) * w₀ ^ α)) := by
    have h1 := hε_lim.const_mul ((1 / (1 - α)) * w₀ ^ α)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.sub hsmall_term
  refine hmain_lim.congr' ?_
  have hrpow_w : ∀ᶠ n : ℕ in atTop, w₀ ^ α < ((n : ℝ) * (ε n) ^ α)⁻¹ * (n : ℝ) ^ δ :=
    hpow_eps_top.eventually_gt_atTop (w₀ ^ α)
  filter_upwards [eventually_ge_atTop 2, hε_pos, hrpow_w] with n hn hpos hw_lt
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
  set a : ℝ := (n : ℝ) ^ ((1 - δ) / α)
  have ha1 : 1 ≤ a := Real.one_le_rpow hn_one (div_nonneg (by linarith) hα₀.le)
  have ha_lt : a < 1 / (ε n * w₀) := by
    have hpow_lt : ((ε n * w₀) * a) ^ α < 1 := by
      have ha_pow : a ^ α = (n : ℝ) ^ (1 - δ) := by
        dsimp only [a]; rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hα₀.ne']
      rw [mul_assoc, Real.mul_rpow hpos.le (mul_pos hw₀_pos (zero_lt_one.trans_le ha1)).le,
        Real.mul_rpow hw₀_pos.le (zero_lt_one.trans_le ha1).le, ha_pow]
      have hdiv : (n : ℝ) ^ (1 - δ) = (n : ℝ) / (n : ℝ) ^ δ := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
      have hne_lhs : ((n : ℝ) * (ε n) ^ α) * w₀ ^ α < (n : ℝ) ^ δ := by
        have hpos_mul : 0 < (n : ℝ) * (ε n) ^ α := mul_pos hn_pos (Real.rpow_pos_of_pos hpos α)
        calc ((n : ℝ) * (ε n) ^ α) * w₀ ^ α
            < ((n : ℝ) * (ε n) ^ α) * (((n : ℝ) * (ε n) ^ α)⁻¹ * (n : ℝ) ^ δ) :=
              mul_lt_mul_of_pos_left hw_lt hpos_mul
          _ = (n : ℝ) ^ δ := by rw [← mul_assoc, mul_inv_cancel₀ hpos_mul.ne', one_mul]
      rw [hdiv]
      calc (ε n) ^ α * (w₀ ^ α * ((n : ℝ) / (n : ℝ) ^ δ))
          = ((n : ℝ) * (ε n) ^ α) * w₀ ^ α / (n : ℝ) ^ δ := by ring
        _ < (n : ℝ) ^ δ / (n : ℝ) ^ δ :=
            div_lt_div_of_pos_right hne_lhs (Real.rpow_pos_of_pos hn_pos δ)
        _ = 1 := div_self (Real.rpow_pos_of_pos hn_pos δ).ne'
    have hprod_lt1 : ε n * w₀ * a < 1 := by
      by_contra hge1
      have h1_le : 1 ≤ ((ε n * w₀) * a) ^ α :=
        Real.one_le_rpow (not_lt.mp hge1) hα₀.le
      linarith
    exact (lt_div_iff₀' (mul_pos hpos hw₀_pos)).mpr hprod_lt1
  rw [setIntegral_Ioi_edgeProbUnit_tail_eq hα₀ hα₁ hpos hw₀_pos ha1 ha_lt]
  have h1 : (n : ℝ) * ((1 / (1 - α)) * (ε n * w₀) ^ α) =
      ((1 / (1 - α)) * w₀ ^ α) * ((n : ℝ) * (ε n) ^ α) := by
    rw [Real.mul_rpow hpos.le hw₀_pos.le]; ring
  have h2 : (n : ℝ) * ((α / (1 - α)) * (ε n * w₀) * a ^ (1 - α)) =
      (α / (1 - α)) *
        (((n : ℝ) * (ε n) ^ α) ^ (1 / α) * (n : ℝ) ^ (-(1 - α) * δ / α) * w₀) := by
    have heps : ε n = ((n : ℝ) * (ε n) ^ α) ^ (1 / α) * (n : ℝ) ^ (-1 / α) := by
      rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg hpos.le α),
        ← Real.rpow_mul hpos.le, mul_one_div_cancel hα₀.ne', Real.rpow_one]
      have hmuln : (n : ℝ) ^ (1 / α) * (n : ℝ) ^ (-1 / α) = 1 := by
        rw [← Real.rpow_add hn_pos]; have h0 : 1 / α + -1 / α = 0 := by ring
        rw [h0, Real.rpow_zero]
      calc ε n = ε n * ((n : ℝ) ^ (1 / α) * (n : ℝ) ^ (-1 / α)) := by rw [hmuln, mul_one]
        _ = (n : ℝ) ^ (1 / α) * ε n * (n : ℝ) ^ (-1 / α) := by ring
    have ha_pow : a ^ (1 - α) = (n : ℝ) ^ ((1 - δ) * (1 - α) / α) := by
      dsimp only [a]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hn_comb : (n : ℝ) * (n : ℝ) ^ (-1 / α) * (n : ℝ) ^ ((1 - δ) * (1 - α) / α) =
        (n : ℝ) ^ (-(1 - α) * δ / α) := by
      calc (n : ℝ) * (n : ℝ) ^ (-1 / α) * (n : ℝ) ^ ((1 - δ) * (1 - α) / α)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-1 / α) * (n : ℝ) ^ ((1 - δ) * (1 - α) / α) := by
              rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -1 / α) * (n : ℝ) ^ ((1 - δ) * (1 - α) / α) := by
              rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ ((1 + -1 / α) + (1 - δ) * (1 - α) / α) := by
              rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (-(1 - α) * δ / α) := by
              congr 1; field_simp [hα₀.ne']; ring
    calc (n : ℝ) * ((α / (1 - α)) * (ε n * w₀) * a ^ (1 - α))
        = (n : ℝ) * ((α / (1 - α)) *
            ((((n : ℝ) * (ε n) ^ α) ^ (1 / α) * (n : ℝ) ^ (-1 / α)) * w₀) *
            (n : ℝ) ^ ((1 - δ) * (1 - α) / α)) := by rw [← heps, ← ha_pow]
      _ = (α / (1 - α)) * (((n : ℝ) * (ε n) ^ α) ^ (1 / α) *
            ((n : ℝ) * (n : ℝ) ^ (-1 / α) * (n : ℝ) ^ ((1 - δ) * (1 - α) / α)) * w₀) := by ring
      _ = _ := by rw [hn_comb]
  rw [mul_sub, h1, h2]

private lemma tendsto_one_sub_pow_sub_one_exp {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 - g n) ^ (n - 1)) atTop (𝓝 (Real.exp (-L))) := by
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-g n)) atTop (𝓝 (-L)) := by
    simpa [mul_neg] using hg.neg
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto hneg
  have hg0 : Tendsto (fun n : ℕ ↦ -g n) atTop (𝓝 0) :=
    (hneg.div_atTop tendsto_natCast_atTop_atTop).congr'
      (eventually_ne_atTop 0 |>.mono fun n hn ↦ mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn))
  have hbase : Tendsto (fun n : ℕ ↦ 1 + -g n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hg0
  have hdiv : Tendsto (fun n : ℕ ↦ (1 + -g n) ^ n / (1 + -g n)) atTop (𝓝 (Real.exp (-L))) := by
    have h : Tendsto (fun n : ℕ ↦ (1 + -g n) ^ n / (1 + -g n)) atTop (𝓝 (Real.exp (-L) / 1)) :=
      hpow.div hbase one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hbase.eventually_ne one_ne_zero] with n hn hne
  have hpow_eq : (1 + -g n) ^ n = (1 + -g n) ^ (n - 1) * (1 + -g n) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow_eq, mul_div_cancel_right₀ _ hne, sub_eq_add_neg]

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$, and
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$\mathbb{P}(0 \in \widebar{\mathcal{W}}_\delta) \to 1 - \xi_\lambda$. -/
theorem tendsto_zero_mem_closedWeakHubs_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω | ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω})
      atTop (𝓝 (1 - xiConst α lam)) := by
  have hthr_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - δ) / α)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos (by linarith) hα₀)).comp tendsto_natCast_atTop_atTop
  let F : ℕ → ℝ → ℝ := fun n w₀ ↦
    (Iic ((n : ℝ) ^ ((1 - δ) / α))).indicator
      (fun x ↦ (1 - ∫ y in Ioi ((n : ℝ) ^ ((1 - δ) / α)),
        (edgeProbUnit (ε n) x y : ℝ) ∂paretoLaw α) ^ (n - 1)) w₀
  have hF_lim : Tendsto (fun n : ℕ ↦ ∫ w₀, F n w₀ ∂paretoLaw α) atTop (𝓝 (xiConst α lam)) := by
    rw [xiConst_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
      ?_ ?_
    · intro n
      set thr : ℝ := (n : ℝ) ^ ((1 - δ) / α)
      have hm_int : Measurable (fun x : ℝ ↦
          ∫ y in Ioi thr, (edgeProbUnit (ε n) x y : ℝ) ∂paretoLaw α) := by
        have hm_ind : Measurable (Function.uncurry fun x y : ℝ ↦
            if thr < y then (edgeProbUnit (ε n) x y : ℝ) else 0) :=
          Measurable.ite (measurableSet_lt measurable_const measurable_snd)
            (measurable_subtype_coe.comp (measurable_uncurry_edgeProbUnit (ε n)))
            measurable_const
        have hEq : (fun x : ℝ ↦ ∫ y in Ioi thr, (edgeProbUnit (ε n) x y : ℝ) ∂paretoLaw α) =
            fun x ↦ ∫ y, (if thr < y then (edgeProbUnit (ε n) x y : ℝ) else 0) ∂paretoLaw α := by
          ext x
          rw [← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hy : thr < y <;> simp [hy]
        rw [hEq]
        exact hm_ind.stronglyMeasurable.integral_prod_right'.measurable
      exact (((measurable_const.sub hm_int).pow_const (n - 1)).indicator
        measurableSet_Iic).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun w₀ ↦ ?_
      dsimp only [F]
      by_cases hw₀ : w₀ ≤ (n : ℝ) ^ ((1 - δ) / α)
      · rw [Set.indicator_of_mem hw₀]
        set q := ∫ y in Ioi ((n : ℝ) ^ ((1 - δ) / α)),
          (edgeProbUnit (ε n) w₀ y : ℝ) ∂paretoLaw α
        have hq0 : 0 ≤ q := setIntegral_nonneg measurableSet_Ioi fun y _ ↦
          (edgeProbUnit (ε n) w₀ y).2.1
        have hint_ep : IntegrableOn (fun y ↦ (edgeProbUnit (ε n) w₀ y : ℝ))
            (Ioi ((n : ℝ) ^ ((1 - δ) / α))) (paretoLaw α) := by
          refine IntegrableOn.mono_set ?_ (subset_univ _)
          refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun y ↦ ?_)
          · exact (measurable_subtype_coe.comp ((measurable_uncurry_edgeProbUnit (ε n)).comp
              ((measurable_const (a := w₀)).prodMk measurable_id))).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (edgeProbUnit (ε n) w₀ y).2.1]
            exact (edgeProbUnit (ε n) w₀ y).2.2
        have hq1 : q ≤ 1 := by
          calc q ≤ ∫ _ in Ioi ((n : ℝ) ^ ((1 - δ) / α)), (1 : ℝ) ∂paretoLaw α :=
                setIntegral_mono_on hint_ep (integrable_const (1 : ℝ)).integrableOn
                  measurableSet_Ioi fun y _ ↦ (edgeProbUnit (ε n) w₀ y).2.2
            _ = (paretoLaw α).real (Ioi ((n : ℝ) ^ ((1 - δ) / α))) := by
                rw [setIntegral_const, smul_eq_mul, mul_one]
            _ ≤ 1 := measureReal_le_one
        have h1mq0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
        have h1mq1 : 1 - q ≤ 1 := sub_le_self 1 hq0
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg h1mq0]
        exact pow_le_one₀ h1mq0 h1mq1
      · rw [Set.indicator_of_notMem hw₀, norm_zero]; exact zero_le_one
    · filter_upwards [ae_one_le_paretoLaw α] with w₀ hw₀
      have htail := setIntegral_Ioi_edgeProbUnit_tail_asymp hα₀ hα₁ hδ₀ hδ₁ hlam hw₀ hε_pos hε_lim
      have hexp := tendsto_one_sub_pow_sub_one_exp htail
      have hlim_eq : Real.exp (-((lam / (1 - α)) * w₀ ^ α)) =
          Real.exp (-(lam / (1 - α)) * w₀ ^ α) := by ring_nf
      rw [hlim_eq] at hexp
      refine hexp.congr' ?_
      filter_upwards [hthr_top.eventually_ge_atTop w₀] with n hn_ge
      have hmem : w₀ ∈ Iic ((n : ℝ) ^ ((1 - δ) / α)) := hn_ge
      exact (Set.indicator_of_mem hmem (fun x : ℝ ↦
        (1 - ∫ y in Ioi ((n : ℝ) ^ ((1 - δ) / α)),
          (edgeProbUnit (ε n) x y : ℝ) ∂paretoLaw α) ^ (n - 1))).symm
  have hcompl_lim : Tendsto (fun n : ℕ ↦ 1 - ∫ w₀, F n w₀ ∂paretoLaw α) atTop
      (𝓝 (1 - xiConst α lam)) := tendsto_const_nhds.sub hF_lim
  refine hcompl_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let i₀ : Fin n := ⟨0, hn⟩
  have hm_ev : MeasurableSet
      {ω : SampleSpace n | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := by
    rw [show {ω : SampleSpace n | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} =
        {ω : SampleSpace n | i₀ ∈ closedWeakHubs n α δ ω} by ext ω; simp [i₀, hn]]
    exact measurableSet_closedWeakHubs_mem n α δ i₀
  have hcompl_eq :
      1 - (modelLaw n α (ε n)).real
          {ω | ¬ ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} =
        (modelLaw n α (ε n)).real
          {ω | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := by
    have hcomp := measureReal_compl (μ := modelLaw n α (ε n)) hm_ev
    rw [probReal_univ] at hcomp
    have hc_set :
        ({ω : SampleSpace n |
          ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω})ᶜ =
          {ω | ¬ ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := rfl
    rw [hc_set] at hcomp
    linarith
  rw [← hcompl_eq, prob_not_zero_mem_closedWeakHubs hn α δ (ε n),
    ← integral_indicator measurableSet_Iic]

/-- Under exact scaling $\varepsilon_n^\alpha = \lambda / n$ eventually with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, and $\lambda > 0$,
$\mathbb{P}(0 \in \widebar{\mathcal{W}}_\delta) \to 1 - \xi_\lambda$. -/
theorem tendsto_zero_mem_closedWeakHubs {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_eq : ∀ᶠ n in atTop, (ε n) ^ α = lam / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω | ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω})
      atTop (𝓝 (1 - xiConst α lam)) :=
  tendsto_zero_mem_closedWeakHubs_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam hε_pos
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

/-- For $\alpha \in (0, 1)$, $\delta \in (0, 1/2)$, $\lambda > 0$, and
$n \varepsilon_n^\alpha \to \lambda$ with $\varepsilon_n > 0$ eventually,
$\mathbb{P}(D_n(0) = 0 \text{ or } 0 \in \widebar{\mathcal{W}}_\delta) \to 1$. -/
theorem tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs_of_tendsto {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω | vertexZero n ω = 0 ∨
            ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω})
      atTop (𝓝 1) := by
  have h1 := tendsto_vertexZero_eq_zero_of_tendsto hα₀ hα₁ hlam hε_pos hε_lim
  have h2 := tendsto_zero_mem_closedWeakHubs_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam hε_pos hε_lim
  have h_inter0 : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real
        ({ω | vertexZero n ω = 0} ∩
          {ω | ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω}))
      atTop (𝓝 0) := by
    have hpow_0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (δ - 1)) atTop (𝓝 0) := by
      have hneg : 0 < 1 - δ := by linarith
      have h := (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
      refine h.congr fun n ↦ ?_
      simp [neg_sub]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let i₀ : Fin n := ⟨0, hn⟩
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_one
    have hthr : 1 ≤ (n : ℝ) ^ ((1 - δ) / α) :=
      Real.one_le_rpow hn_one (div_nonneg (by linarith) hα₀.le)
    have hsub : {ω : SampleSpace n | vertexZero n ω = 0} ∩
          {ω | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} ⊆
        Prod.fst ⁻¹' {w : Fin n → ℝ | (n : ℝ) ^ ((1 - δ) / α) < w i₀} := fun ω ⟨hA, hB⟩ ↦ by
      obtain ⟨_, hi₀⟩ := hB
      have hdeg0 : degreeRV n i₀ ω = 0 := (vertexZero_eq_of_pos hn ω).symm.trans hA
      rcases mem_closedWeakHubs_iff.mp hi₀ with hweak | ⟨j, _, hadj⟩
      · exact mem_weakHubs_iff.mp hweak
      · have hmem : j ∈ ω.2.neighborSet i₀ := hadj
        rw [degreeRV_def, Set.ncard_eq_zero (Set.toFinite _)] at hdeg0
        rw [hdeg0] at hmem
        exact hmem.elim
    have hm1 := measureReal_mono (μ := modelLaw n α (ε n)) hsub
    have h_prob : (modelLaw n α (ε n)).real
        (Prod.fst ⁻¹' {w : Fin n → ℝ | (n : ℝ) ^ ((1 - δ) / α) < w i₀}) =
        (n : ℝ) ^ (δ - 1) := by
      rw [← map_measureReal_apply measurable_fst
          (measurableSet_lt measurable_const (measurable_pi_apply i₀)),
        map_fst_modelLaw,
        show {w : Fin n → ℝ | (n : ℝ) ^ ((1 - δ) / α) < w i₀} =
          (fun w : Fin n → ℝ ↦ w i₀) ⁻¹' Ioi ((n : ℝ) ^ ((1 - δ) / α)) from rfl,
        ← map_measureReal_apply (measurable_pi_apply i₀) measurableSet_Ioi,
        (hasLaw_eval_weightLaw n α i₀).map_eq, paretoLaw_real_Ioi hα₀ hthr,
        ← Real.rpow_mul hn_pos.le]
      congr 1; field_simp [hα₀.ne']; ring
    exact hm1.trans_eq h_prob
  have hsum : Tendsto (fun n : ℕ ↦
      (modelLaw n α (ε n)).real {ω | vertexZero n ω = 0} +
        (modelLaw n α (ε n)).real
          {ω | ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω} -
        (modelLaw n α (ε n)).real
          ({ω | vertexZero n ω = 0} ∩
            {ω | ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω}))
      atTop (𝓝 1) := by
    simpa [add_sub_cancel, sub_zero] using (h1.add h2).sub h_inter0
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let i₀ : Fin n := ⟨0, hn⟩
  set B : Set (SampleSpace n) :=
    {ω | ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω}
  have hmB : MeasurableSet B := by
    rw [show B = {ω : SampleSpace n | i₀ ∈ closedWeakHubs n α δ ω} by ext ω; simp [B, i₀, hn]]
    exact measurableSet_closedWeakHubs_mem n α δ i₀
  have hinc := measureReal_union_add_inter (μ := modelLaw n α (ε n)) hmB
    (s := {ω | vertexZero n ω = 0})
  have hunion : {ω : SampleSpace n | vertexZero n ω = 0} ∪ B =
      {ω | vertexZero n ω = 0 ∨
        ∃ hn' : 1 ≤ n, (⟨0, hn'⟩ : Fin n) ∈ closedWeakHubs n α δ ω} := rfl
  rw [← hunion]; linarith

/-- Under exact scaling $\varepsilon_n^\alpha = \lambda / n$ eventually with $\alpha \in (0, 1)$,
$\delta \in (0, 1/2)$, and $\lambda > 0$,
$\mathbb{P}(D_n(0) = 0 \text{ or } 0 \in \widebar{\mathcal{W}}_\delta) \to 1$. -/
theorem tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs {α δ lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_eq : ∀ᶠ n in atTop, (ε n) ^ α = lam / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (modelLaw n α (ε n)).real
          {ω | vertexZero n ω = 0 ∨
            ∃ hn : 1 ≤ n, (⟨0, hn⟩ : Fin n) ∈ closedWeakHubs n α δ ω})
      atTop (𝓝 1) :=
  tendsto_vertexZero_eq_zero_or_mem_closedWeakHubs_of_tendsto hα₀ hα₁ hδ₀ hδ₁ hlam hε_pos
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

end Papers.arxiv_2610_29564
