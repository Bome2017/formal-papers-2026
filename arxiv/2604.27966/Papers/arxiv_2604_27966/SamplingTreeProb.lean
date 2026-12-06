module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27966.Defs
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Split
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Foundations for Sampling Trees (`arXiv:2604.27966`, Sections 2–4)

This module formalizes:
- Cantelli's one-sided Chebyshev inequality and Bernoulli subset-cardinality concentration on
  finite `PMF` product spaces (`Cslib.Probability.PMF.pi`);
- A compiling counterexample (`counterexample_lemma5_literal`) to the literal median-based claim
  in Lemma 11 (`lem:parent-to-child-well-separated-pair`, `main.tex:925-970`) with threshold
  `p^d * L` and `p = (2L)^(-1/h)`;
- The exact random sampling-tree coin space `TreeCoinIdx`, `samplingTreePMF`, `nodeRemovedSet`,
  `toDetSamplingTree`, and `queryLeafPath`;
- **Lemma 6** (`lem:tree-property`, `main.tex:691-698`): marginal survival probability `p^d` and
  pairwise independence of distinct elements at any node of depth `d`;
- **Lemma 13** (`lem:parent-to-child`, `main.tex:1110-1155`): exact leaf-reaching probability
  `(1 - (1 - p^|F|)^α)^h` and joint path-retention probability
  `(1 - (1 - p^|F|)^α)^h * (1 - p^h)^|P|`.

## Main definitions

* `Papers.arxiv_2604_27966.bernoulliCoinPMF`: single `Bernoulli(p)` coin flip on `Bool`.
* `Papers.arxiv_2604_27966.bernoulliPMF`: i.i.d. `Bernoulli(p)` product PMF on `U → Bool`.
* `Papers.arxiv_2604_27966.TreeCoinIdx`: coin index type for an `α`-ary height-`h` tree on `U`.
* `Papers.arxiv_2604_27966.samplingTreePMF`: product PMF of independent `Bernoulli(p)` tree coins.
* `Papers.arxiv_2604_27966.nodeRemovedSet`: removed-element set `A_x` at tree node `x`.
* `Papers.arxiv_2604_27966.toDetSamplingTree`: realization of a coin draw as a `DetSamplingTree`.
* `Papers.arxiv_2604_27966.queryLeafPath`: leaf path selected by Algorithm 1 on a coin draw.

## Main results

* `Papers.arxiv_2604_27966.pmf_cantelli`: Cantelli one-sided Chebyshev inequality on a PMF.
* `Papers.arxiv_2604_27966.prob_bernoulli_card_le_mean_add_sqrt`: `Pr[Bin(N, p) ≤ μ + √μ] ≥ 1/2`.
* `Papers.arxiv_2604_27966.counterexample_lemma5_literal`: disproof of literal Lemma 11 (`L = 6`).
* `Papers.arxiv_2604_27966.lemma_tree_property_prob` & `lemma_tree_property_indep`: Lemma 6.
* `Papers.arxiv_2604_27966.lemma_parent_to_child_reaches_leaf` & `lemma_parent_to_child_joint`:
  Lemma 13.
-/

public section

namespace Papers.arxiv_2604_27966

open scoped NNReal ENNReal
open Cslib.Probability

/-! ### Finite-PMF Probability & Cantelli Concentration -/

/-- The outer measure of `Set.univ` under any `PMF` equals `1` in `ℝ`. -/
private theorem pmf_toOuterMeasure_univ_toReal {Ω : Type*} (ν : PMF Ω) :
    (ν.toOuterMeasure Set.univ).toReal = 1 := by
  rw [PMF.toOuterMeasure_apply, Set.indicator_univ, ν.tsum_coe, ENNReal.toReal_one]

/-- The real probabilities of a PMF on a finite type sum to `1`. -/
theorem pmf_sum_toReal_eq_one {Ω : Type*} [Fintype Ω] (ν : PMF Ω) :
    ∑ ω : Ω, (ν ω).toReal = 1 := by
  have h1 := pmf_toOuterMeasure_univ_toReal ν
  rw [PMF.toOuterMeasure_apply_toReal] at h1
  simpa using h1

/-- Finite disjoint union additivity for `toOuterMeasure.toReal` on a finite type. -/
theorem pmf_toOuterMeasure_toReal_biUnion {Ω ι : Type*} [Finite Ω] (ν : PMF Ω)
    (s : Finset ι) (E : ι → Set Ω)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    (ν.toOuterMeasure (⋃ i ∈ s, E i)).toReal = ∑ i ∈ s, (ν.toOuterMeasure (E i)).toReal := by
  classical
  have := Fintype.ofFinite Ω
  simp only [PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ ↦ ?_)
  by_cases hmem : ω ∈ ⋃ i ∈ s, E i
  · rw [ite_eq_left hmem, mul_one]
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i₀, hi₀, hωi₀⟩ := hmem
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left hωi₀, mul_one]
    · intro j hj hne
      have hnot : ω ∉ E j := fun hωj ↦
        Set.disjoint_left.mp (hdisj i₀ hi₀ j hj hne.symm) hωi₀ hωj
      rw [ite_eq_right hnot, mul_zero]
    · intro hnot; exact absurd hi₀ hnot
  · rw [ite_eq_right hmem, mul_zero]
    symm
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    have hnot : ω ∉ E i := fun hωi ↦ hmem (Set.mem_biUnion hi hωi)
    rw [ite_eq_right hnot, mul_zero]

/-- **Cantelli's one-sided Chebyshev inequality** on a finite probability space:
for any `X : Ω → ℝ` with mean `μ`, variance `v`, and `t > 0`,
`Pr[X ≤ μ + t] ≥ t^2 / (v + t^2)`. -/
theorem pmf_cantelli {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    let μ := ∑ ω : Ω, (ν ω).toReal * X ω
    let v := ∑ ω : Ω, (ν ω).toReal * (X ω - μ) ^ 2
    t ^ 2 / (v + t ^ 2) ≤ (ν.toOuterMeasure {ω | X ω ≤ μ + t}).toReal := by
  classical
  intro μ v
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum1 : ∑ ω : Ω, (ν ω).toReal = 1 := pmf_sum_toReal_eq_one ν
  have hmean0 : ∑ ω : Ω, (ν ω).toReal * (X ω - μ) = 0 := by
    have h1 : ∑ ω : Ω, (ν ω).toReal * (X ω - μ) =
        (∑ ω : Ω, (ν ω).toReal * X ω) - μ * (∑ ω : Ω, (ν ω).toReal) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun ω _ ↦ mul_comm ((ν ω).toReal) μ
    rw [h1, hsum1, mul_one, sub_self]
  let a : ℝ := v / t
  have ha_nonneg : 0 ≤ a := div_nonneg hv_nonneg (le_of_lt ht)
  have hta_pos : 0 < t + a := by linarith
  have htail_le : (t + a) ^ 2 * (ν.toOuterMeasure {ω | μ + t < X ω}).toReal ≤ v + a ^ 2 := by
    rw [PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    have hpt : ∀ ω : Ω,
        (t + a) ^ 2 * ((ν ω).toReal * if ω ∈ {ω | μ + t < X ω} then (1 : ℝ) else 0) ≤
          (ν ω).toReal * (X ω - μ + a) ^ 2 := by
      intro ω
      by_cases hgt : μ + t < X ω
      · simp only [Set.mem_ofPred_eq, ite_eq_left hgt, mul_one]
        have hlt : t + a ≤ X ω - μ + a := by linarith
        have hsq : (t + a) ^ 2 ≤ (X ω - μ + a) ^ 2 := by nlinarith
        nlinarith [ENNReal.toReal_nonneg (a := ν ω)]
      · simp only [Set.mem_ofPred_eq, ite_eq_right hgt, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    calc ∑ ω : Ω, (t + a) ^ 2 * ((ν ω).toReal * if ω ∈ {ω | μ + t < X ω} then (1 : ℝ) else 0)
        ≤ ∑ ω : Ω, (ν ω).toReal * (X ω - μ + a) ^ 2 := Finset.sum_le_sum (fun ω _ ↦ hpt ω)
      _ = ∑ ω : Ω, ((ν ω).toReal * (X ω - μ) ^ 2 +
            2 * a * ((ν ω).toReal * (X ω - μ)) + a ^ 2 * (ν ω).toReal) := by
          refine Finset.sum_congr rfl fun ω _ ↦ by ring
      _ = v + 2 * a * (∑ ω : Ω, (ν ω).toReal * (X ω - μ)) +
            a ^ 2 * (∑ ω : Ω, (ν ω).toReal) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ = v + a ^ 2 := by rw [hmean0, hsum1]; ring
  have hden_pos : 0 < v + t ^ 2 := by positivity
  have htail_bound : (ν.toOuterMeasure {ω | μ + t < X ω}).toReal ≤ v / (v + t ^ 2) := by
    have h1 : (t + a) ^ 2 = (v + t ^ 2) ^ 2 / t ^ 2 := by
      simp only [a]; field_simp; ring
    have h2 : v + a ^ 2 = v * (v + t ^ 2) / t ^ 2 := by
      simp only [a]; field_simp; ring
    rw [h1, h2] at htail_le
    have h3 : (v + t ^ 2) * (ν.toOuterMeasure {ω | μ + t < X ω}).toReal ≤ v := by
      have hmul : (v + t ^ 2) / t ^ 2 *
            ((v + t ^ 2) * (ν.toOuterMeasure {ω | μ + t < X ω}).toReal) ≤
          (v + t ^ 2) / t ^ 2 * v := by
        have hl : (v + t ^ 2) / t ^ 2 *
              ((v + t ^ 2) * (ν.toOuterMeasure {ω | μ + t < X ω}).toReal) =
            (v + t ^ 2) ^ 2 / t ^ 2 * (ν.toOuterMeasure {ω | μ + t < X ω}).toReal := by ring
        have hr : (v + t ^ 2) / t ^ 2 * v = v * (v + t ^ 2) / t ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity)
    rw [le_div_iff₀ hden_pos]
    linarith
  have hcompl : {ω : Ω | μ + t < X ω} = {ω : Ω | X ω ≤ μ + t}ᶜ := by
    ext ω; simp [not_le]
  have hadd := PMF.toOuterMeasure_toReal_add_compl ν {ω : Ω | X ω ≤ μ + t}
  rw [← hcompl] at hadd
  have hsub : t ^ 2 / (v + t ^ 2) = 1 - v / (v + t ^ 2) := by field_simp; ring
  linarith

/-- Bernoulli's inequality `1 - n * x ≤ (1 - x) ^ n` for `0 ≤ x ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have h1mx : 0 ≤ 1 - x := by linarith
    calc 1 - ((n + 1 : ℕ) : ℝ) * x
        = (1 - (n : ℝ) * x) * (1 - x) - (n : ℝ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (n : ℝ) * x) * (1 - x) := by nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih h1mx
      _ = (1 - x) ^ (n + 1) := by rw [pow_succ]

/-! ### I.I.D. Bernoulli Product Measure on `U → Bool` -/

/-- Single `Bernoulli(p)` coin flip on `Bool` (`true` with mass `p`, `false` with mass `1 - p`). -/
@[expose] noncomputable def bernoulliCoinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b (p : ℝ≥0∞) (1 - (p : ℝ≥0∞))) (by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    exact add_tsub_cancel_of_le (by exact_mod_cast hp))

/-- Independent `Bernoulli(p)` product PMF on `U → Bool`. -/
@[expose] noncomputable def bernoulliPMF (U : Type*) [Fintype U] (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (U → Bool) :=
  PMF.pi (fun _ : U ↦ bernoulliCoinPMF p hp)

theorem bernoulliCoinPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliCoinPMF p hp true).toReal = (p : ℝ) := by
  simp [bernoulliCoinPMF]

theorem bernoulliCoinPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliCoinPMF p hp false).toReal = 1 - (p : ℝ) := by
  simp only [bernoulliCoinPMF, PMF.ofFintype_apply, Bool.cond_false]
  rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top]
  simp

private theorem bernoulli_sum_pair_indep {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) {u v : U} (huv : u ≠ v) (f g : Bool → ℝ) :
    ∑ ω : U → Bool, (bernoulliPMF U p hp ω).toReal * (f (ω u) * g (ω v)) =
      (∑ b : Bool, (bernoulliCoinPMF p hp b).toReal * f b) *
        (∑ b : Bool, (bernoulliCoinPMF p hp b).toReal * g b) := by
  let emb : Bool → U := fun b ↦ cond b u v
  have hinj : Function.Injective emb := by
    intro a b hab
    cases a <;> cases b <;> simp [emb, huv, huv.symm] at hab ⊢
  have hmap : (bernoulliPMF U p hp).map (fun ω b ↦ ω (emb b)) =
      PMF.pi (fun _ : Bool ↦ bernoulliCoinPMF p hp) := by
    simpa [bernoulliPMF] using
      PMF.pi_map_comp_injective (fun _ : U ↦ bernoulliCoinPMF p hp) hinj
  have hsum := PMF.sum_map_mul (bernoulliPMF U p hp) (fun ω b ↦ ω (emb b))
    (fun t ↦ f (t true) * g (t false))
  rw [hmap] at hsum
  have hlhs : ∑ ω : U → Bool, (bernoulliPMF U p hp ω).toReal * (f (ω u) * g (ω v)) =
      ∑ t : Bool → Bool, ((PMF.pi (fun _ : Bool ↦ bernoulliCoinPMF p hp)) t).toReal *
        (f (t true) * g (t false)) := by
    simpa [emb] using hsum.symm
  rw [hlhs]
  have hpi : ∀ t : Bool → Bool,
      ((PMF.pi (fun _ : Bool ↦ bernoulliCoinPMF p hp)) t).toReal =
        (bernoulliCoinPMF p hp (t true)).toReal * (bernoulliCoinPMF p hp (t false)).toReal := by
    intro t
    rw [PMF.pi_apply, Fintype.prod_bool, ENNReal.toReal_mul]
  simp_rw [hpi]
  let e : (Bool × Bool) ≃ (Bool → Bool) :=
    { toFun := fun ab b ↦ cond b ab.1 ab.2
      invFun := fun t ↦ (t true, t false)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun t ↦ by funext b; cases b <;> rfl }
  rw [← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, Bool.cond_true, Bool.cond_false, Fintype.sum_prod_type,
    Fintype.sum_bool]
  ring

/-- Expected number of retained elements of `S` under `bernoulliPMF U p hp` is `|S| * p`. -/
theorem bernoulli_card_expect {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ ω : U → Bool, (bernoulliPMF U p hp ω).toReal *
        ((S.filter (fun u ↦ ω u = true)).card : ℝ) =
      (S.card : ℝ) * (p : ℝ) := by
  have hcard : ∀ ω : U → Bool,
      ((S.filter (fun u ↦ ω u = true)).card : ℝ) =
        ∑ u ∈ S, if ω u = true then (1 : ℝ) else 0 := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ u ∈ S,
      ∑ ω : U → Bool, (bernoulliPMF U p hp ω).toReal * (if ω u = true then (1 : ℝ) else 0) =
        (p : ℝ) := by
    intro u _
    have h1 := PMF.sum_pi_mul_eval (fun _ : U ↦ bernoulliCoinPMF p hp) u
      (fun b ↦ if b = true then (1 : ℝ) else 0)
    rw [bernoulliPMF, h1, Fintype.sum_bool]
    simp [bernoulliCoinPMF_true_toReal]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- Variance of the number of retained elements of `S` under `bernoulliPMF U p hp` is
`|S| * p * (1 - p)`. -/
theorem bernoulli_card_var {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ ω : U → Bool, (bernoulliPMF U p hp ω).toReal *
        (((S.filter (fun u ↦ ω u = true)).card : ℝ) - (S.card : ℝ) * (p : ℝ)) ^ 2 =
      (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let z : Bool → ℝ := fun b ↦ (if b = true then (1 : ℝ) else 0) - (p : ℝ)
  have hz_mean : ∑ b : Bool, (bernoulliCoinPMF p hp b).toReal * z b = 0 := by
    rw [Fintype.sum_bool]
    simp only [z, ↓reduceIte, Bool.false_eq_true, bernoulliCoinPMF_true_toReal,
      bernoulliCoinPMF_false_toReal]
    ring
  have hz_sq : ∑ b : Bool, (bernoulliCoinPMF p hp b).toReal * (z b * z b) =
      (p : ℝ) * (1 - (p : ℝ)) := by
    rw [Fintype.sum_bool]
    simp only [z, ↓reduceIte, Bool.false_eq_true, bernoulliCoinPMF_true_toReal,
      bernoulliCoinPMF_false_toReal]
    ring
  have hdiff : ∀ ω : U → Bool,
      ((S.filter (fun u ↦ ω u = true)).card : ℝ) - (S.card : ℝ) * (p : ℝ) =
        ∑ u ∈ S, z (ω u) := by
    intro ω
    rw [Finset.card_filter, Nat.cast_sum]
    have hconst : (S.card : ℝ) * (p : ℝ) = ∑ _u ∈ S, (p : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [z]; split_ifs <;> simp
  have hsq : ∀ ω : U → Bool,
      (((S.filter (fun u ↦ ω u = true)).card : ℝ) - (S.card : ℝ) * (p : ℝ)) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, z (ω u) * z (ω v) := by
    intro ω
    rw [hdiff ω, sq, Finset.sum_mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter : ∀ u ∈ S,
      ∑ ω : U → Bool, ∑ v ∈ S, (bernoulliPMF U p hp ω).toReal * (z (ω u) * z (ω v)) =
        (p : ℝ) * (1 - (p : ℝ)) := by
    intro u hu
    rw [Finset.sum_comm, Finset.sum_eq_single u]
    · have h1 := PMF.sum_pi_mul_eval (fun _ : U ↦ bernoulliCoinPMF p hp) u (fun b ↦ z b * z b)
      rw [bernoulliPMF, h1]
      exact hz_sq
    · intro v _ huv
      rw [bernoulli_sum_pair_indep p hp huv.symm z z, hz_mean, mul_zero]
    · intro hnot; exact absurd hu hnot
  rw [Finset.sum_congr rfl houter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Exact probability that all elements of `F` are retained (`ω u = true`) under
`bernoulliPMF U p hp`. -/
theorem prob_bernoulli_all_true {U : Type*} [Fintype U]
    (F : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    ((bernoulliPMF U p hp).toOuterMeasure {ω | ∀ u ∈ F, ω u = true}).toReal =
      (p : ℝ) ^ F.card := by
  classical
  have hev : {ω : U → Bool | ∀ u ∈ F, ω u = true} =
      {ω : U → Bool | ∀ u : U, ω u ∈ if u ∈ F then ({true} : Set Bool) else Set.univ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h u; split_ifs with hu
      · exact h u hu
      · trivial
    · intro h u hu
      have := h u
      rwa [ite_eq_left hu] at this
  rw [hev, bernoulliPMF, PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod]
  have hprod : ∀ u : U,
      ((bernoulliCoinPMF p hp).toOuterMeasure
        (if u ∈ F then ({true} : Set Bool) else Set.univ)).toReal =
        if u ∈ F then (p : ℝ) else 1 := by
    intro u
    split_ifs with hu
    · rw [PMF.toOuterMeasure_apply_singleton, bernoulliCoinPMF_true_toReal]
    · exact pmf_toOuterMeasure_univ_toReal _
  simp_rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun u ↦ u ∈ F) = F := by ext u; simp
  rw [hfilt]

/-- Exact probability that no element of `S` is retained (`ω u = false`) under
`bernoulliPMF U p hp`. -/
theorem prob_bernoulli_all_false {U : Type*} [Fintype U]
    (S : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    ((bernoulliPMF U p hp).toOuterMeasure {ω | ∀ u ∈ S, ω u = false}).toReal =
      (1 - (p : ℝ)) ^ S.card := by
  classical
  have hev : {ω : U → Bool | ∀ u ∈ S, ω u = false} =
      {ω : U → Bool | ∀ u : U, ω u ∈ if u ∈ S then ({false} : Set Bool) else Set.univ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h u; split_ifs with hu
      · exact h u hu
      · trivial
    · intro h u hu
      have := h u
      rwa [ite_eq_left hu] at this
  rw [hev, bernoulliPMF, PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod]
  have hprod : ∀ u : U,
      ((bernoulliCoinPMF p hp).toOuterMeasure
        (if u ∈ S then ({false} : Set Bool) else Set.univ)).toReal =
        if u ∈ S then 1 - (p : ℝ) else 1 := by
    intro u
    split_ifs with hu
    · rw [PMF.toOuterMeasure_apply_singleton, bernoulliCoinPMF_false_toReal]
    · exact pmf_toOuterMeasure_univ_toReal _
  simp_rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : Finset.univ.filter (fun u ↦ u ∈ S) = S := by ext u; simp
  rw [hfilt]

/-- Under `bernoulliPMF U p hp`, the event `|S.filter ω| = 0` has probability at least
`1 - |S| * p`. -/
theorem prob_bernoulli_card_eq_zero_ge {U : Type*} [Fintype U]
    (S : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    1 - (S.card : ℝ) * (p : ℝ) ≤
      ((bernoulliPMF U p hp).toOuterMeasure
        {ω | (S.filter (fun u ↦ ω u = true)).card = 0}).toReal := by
  have heq : {ω : U → Bool | (S.filter (fun u ↦ ω u = true)).card = 0} =
      {ω : U → Bool | ∀ u ∈ S, ω u = false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Bool.not_eq_true]
  rw [heq, prob_bernoulli_all_false]
  exact one_sub_mul_le_one_sub_pow p.coe_nonneg (by exact_mod_cast hp) S.card

/-- **One-sided Bernoulli median bound via Cantelli**:
for every `S : Finset U` and `p ∈ [0, 1]` with `μ = |S| * p`,
`Pr[|S.filter ω| ≤ μ + √μ] ≥ 1 / 2`. -/
theorem prob_bernoulli_card_le_mean_add_sqrt {U : Type*} [Fintype U]
    (S : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    (1 / 2 : ℝ) ≤
      ((bernoulliPMF U p hp).toOuterMeasure
        {ω | ((S.filter (fun u ↦ ω u = true)).card : ℝ) ≤
          (S.card : ℝ) * (p : ℝ) + Real.sqrt ((S.card : ℝ) * (p : ℝ))}).toReal := by
  classical
  set μ : ℝ := (S.card : ℝ) * (p : ℝ)
  have hμ_nonneg : 0 ≤ μ := by positivity
  by_cases hμ0 : μ = 0
  · have hzero : (1 : ℝ) ≤ ((bernoulliPMF U p hp).toOuterMeasure
        {ω | (S.filter (fun u ↦ ω u = true)).card = 0}).toReal := by
      have h := prob_bernoulli_card_eq_zero_ge S p hp
      linarith
    have hsub : {ω : U → Bool | (S.filter (fun u ↦ ω u = true)).card = 0} ⊆
        {ω | ((S.filter (fun u ↦ ω u = true)).card : ℝ) ≤ μ + Real.sqrt μ} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω, Nat.cast_zero, hμ0, Real.sqrt_zero, add_zero]
    have hmono := PMF.toOuterMeasure_toReal_mono (bernoulliPMF U p hp) hsub
    linarith
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
    have ht_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
    have hcant := pmf_cantelli (bernoulliPMF U p hp)
      (fun ω ↦ ((S.filter (fun u ↦ ω u = true)).card : ℝ)) ht_pos
    dsimp only at hcant
    rw [bernoulli_card_expect S p hp, bernoulli_card_var S p hp,
      Real.sq_sqrt hμ_nonneg] at hcant
    refine le_trans ?_ hcant
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    have hden_pos : 0 < μ * (1 - (p : ℝ)) + μ := by nlinarith
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    nlinarith

/-- Independence of `∀ u ∈ F, ω u = true` from any event depending only on a set `S` disjoint
from `F`. -/
theorem prob_bernoulli_inter_disjoint {U : Type*} [Fintype U]
    (F S : Finset U) (hdisj : Disjoint F S) (p : ℝ≥0) (hp : p ≤ 1)
    {E : Set (U → Bool)} (hE : DependsOn (· ∈ E) (S : Set U)) :
    ((bernoulliPMF U p hp).toOuterMeasure ({ω | ∀ u ∈ F, ω u = true} ∩ E)).toReal =
      (p : ℝ) ^ F.card * ((bernoulliPMF U p hp).toOuterMeasure E).toReal := by
  have hF_dep : DependsOn (· ∈ {ω : U → Bool | ∀ u ∈ F, ω u = true}) (F : Set U) := by
    intro ω₁ ω₂ hEq
    exact propext ⟨fun h u hu ↦ by rw [← hEq u hu]; exact h u hu,
                   fun h u hu ↦ by rw [hEq u hu]; exact h u hu⟩
  have hset_disj : Disjoint (F : Set U) (S : Set U) := Finset.disjoint_coe.mpr hdisj
  rw [bernoulliPMF, PMF.toOuterMeasure_pi_inter_eq_mul _ hset_disj hF_dep hE, ENNReal.toReal_mul]
  rw [← bernoulliPMF, prob_bernoulli_all_true]

/-! ### Disproof of Literal Lemma 11 (`main.tex:925-970`) -/

private theorem prob_bernoulli_card_le_one {U : Type*} [Fintype U]
    (S : Finset U) (p : ℝ≥0) (hp : p ≤ 1) :
    ((bernoulliPMF U p hp).toOuterMeasure
        {ω | (S.filter (fun u ↦ ω u = true)).card ≤ 1}).toReal =
      (1 - (p : ℝ)) ^ S.card + (S.card : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ^ (S.card - 1) := by
  classical
  let E0 : Set (U → Bool) := {ω | ∀ u ∈ S, ω u = false}
  let E1 : U → Set (U → Bool) := fun u ↦ {ω | ω u = true ∧ ∀ v ∈ S.erase u, ω v = false}
  let E1Union : Set (U → Bool) := ⋃ u ∈ S, E1 u
  have hsplit : {ω : U → Bool | (S.filter (fun u ↦ ω u = true)).card ≤ 1} =
      E0 ∪ E1Union := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E0, E1Union, Set.mem_iUnion, E1]
    constructor
    · intro hle
      by_cases h0 : (S.filter (fun u ↦ ω u = true)).card = 0
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        intro u hu; exact Bool.eq_false_iff.mpr (h0 hu)
      · right
        have h1 : (S.filter (fun u ↦ ω u = true)).card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hu_mem : u ∈ S.filter (fun v ↦ ω v = true) := by rw [hu]; simp
        obtain ⟨huS, hωu⟩ := Finset.mem_filter.mp hu_mem
        refine ⟨u, huS, hωu, fun v hv ↦ ?_⟩
        obtain ⟨hvu, hvS⟩ := Finset.mem_erase.mp hv
        by_contra hnot
        have hωv : ω v = true := Bool.eq_true_of_not_eq_false hnot
        have hv_mem : v ∈ S.filter (fun w ↦ ω w = true) := Finset.mem_filter.mpr ⟨hvS, hωv⟩
        rw [hu, Finset.mem_singleton] at hv_mem
        exact hvu hv_mem
    · rintro (h0 | ⟨u, huS, hωu, hrest⟩)
      · have hemp : S.filter (fun u ↦ ω u = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u hu; rw [h0 u hu]; decide
        rw [hemp]; simp
      · have hsub : S.filter (fun v ↦ ω v = true) ⊆ {u} := by
          intro v hv
          obtain ⟨hvS, hωv⟩ := Finset.mem_filter.mp hv
          by_contra hne
          rw [Finset.mem_singleton] at hne
          have := hrest v (Finset.mem_erase.mpr ⟨hne, hvS⟩)
          rw [hωv] at this; cases this
        exact (Finset.card_le_card hsub).trans (by simp)
  have hdisj01 : Disjoint E0 E1Union := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    simp only [E1Union, Set.mem_iUnion, E1] at h1
    obtain ⟨u, huS, hωu, _⟩ := h1
    have := h0 u huS
    rw [hωu] at this; cases this
  have hdisj1 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (E1 u) (E1 v) := by
    intro u _ v hv huv
    rw [Set.disjoint_left]
    intro ω hu hvv
    have := hu.2 v (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
    rw [hvv.1] at this; cases this
  have hbi : ((bernoulliPMF U p hp).toOuterMeasure (E0 ∪ E1Union)).toReal =
      ((bernoulliPMF U p hp).toOuterMeasure E0).toReal +
        ((bernoulliPMF U p hp).toOuterMeasure E1Union).toReal := by
    have hpair : E0 ∪ E1Union =
        ⋃ b ∈ ({true, false} : Finset Bool), if b then E0 else E1Union := by
      ext ω; simp [or_comm]
    have hd : ∀ a ∈ ({true, false} : Finset Bool), ∀ b ∈ ({true, false} : Finset Bool),
        a ≠ b → Disjoint (if a then E0 else E1Union) (if b then E0 else E1Union) := by
      intro a _ b _ hab
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hdisj01.symm
      · exact hdisj01
      · exact absurd rfl hab
    have hreal := pmf_toOuterMeasure_toReal_biUnion (bernoulliPMF U p hp) {true, false}
      (fun b ↦ if b then E0 else E1Union) hd
    rw [← hpair] at hreal
    simpa [Finset.sum_insert] using hreal
  rw [hsplit, hbi, prob_bernoulli_all_false]
  congr 1
  rw [pmf_toOuterMeasure_toReal_biUnion (bernoulliPMF U p hp) S E1 hdisj1]
  have hterm : ∀ u ∈ S,
      ((bernoulliPMF U p hp).toOuterMeasure (E1 u)).toReal =
        (p : ℝ) * (1 - (p : ℝ)) ^ (S.card - 1) := by
    intro u hu
    have he1 : E1 u = {ω | ∀ x ∈ ({u} : Finset U), ω x = true} ∩
        {ω | ∀ v ∈ S.erase u, ω v = false} := by
      ext ω; simp [E1]
    have hdep : DependsOn (· ∈ {ω : U → Bool | ∀ v ∈ S.erase u, ω v = false})
        ((S.erase u : Finset U) : Set U) := by
      intro ω₁ ω₂ hEq
      exact propext ⟨fun h v hv ↦ by rw [← hEq v hv]; exact h v hv,
                     fun h v hv ↦ by rw [hEq v hv]; exact h v hv⟩
    rw [he1, prob_bernoulli_inter_disjoint {u} (S.erase u) (by simp) p hp hdep,
      prob_bernoulli_all_false, Finset.card_singleton, pow_one, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Counterexample to literal `lem:parent-to-child-well-separated-pair`** (`main.tex:925-970`):
With `L = 6`, `h = 2`, parent depth `d = 0` (child depth `d + 1 = 1`), `f = 1`,
`p = (2 * L : ℝ) ^ (-(1 : ℝ) / h) = 1 / √12 < 1 / 2`,
on `U = Fin 7` with `P = univ.erase 6` (`|P| = 6 ≤ p^0 * L`) and `F = {6}` (`|F| = 1`,
`Disjoint P F`), the literal threshold `|P ∩ A_y| ≤ p^1 * L` satisfies
`ℙ₂ < (1 / 2) * (1 - ℙ₁)` and `ℙ₃ > (1 / 2) * (1 - ℙ₁)`.
See `DeterministicRPC.lean` (`lemma_parent_to_child_well_separated_repaired`) for the sharp repair
with shifted threshold `T_d = (√(p^d L) + 1)^2` (`d < h`), `T_h = 0`, and `p = (25 L)^(-1/h)`. -/
theorem counterexample_lemma5_literal :
    let L : ℕ := 6
    let h : ℕ := 2
    let pReal : ℝ := (2 * (L : ℝ)) ^ (-(1 : ℝ) / (h : ℝ))
    let p : ℝ≥0 := ⟨pReal, Real.rpow_nonneg (by positivity) _⟩
    ∃ (hp : p ≤ 1),
      (p : ℝ) < 1 / 2 ∧
      let P : Finset (Fin 7) := Finset.univ.erase ⟨6, by omega⟩
      let F : Finset (Fin 7) := {⟨6, by omega⟩}
      Disjoint P F ∧
      (P.card : ℝ) ≤ (p : ℝ) ^ 0 * (L : ℝ) ∧
      let P1 := ((bernoulliPMF (Fin 7) p hp).toOuterMeasure
        {ω | ¬ ∀ u ∈ F, ω u = true}).toReal
      let P2 := ((bernoulliPMF (Fin 7) p hp).toOuterMeasure
        {ω | (∀ u ∈ F, ω u = true) ∧
          ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)}).toReal
      let P3 := ((bernoulliPMF (Fin 7) p hp).toOuterMeasure
        {ω | (∀ u ∈ F, ω u = true) ∧
          ¬ ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)}).toReal
      P2 < (1 / 2 : ℝ) * (1 - P1) ∧ (1 / 2 : ℝ) * (1 - P1) < P3 := by
  intro L h pReal p
  have hp_eq : (p : ℝ) = (Real.sqrt 12)⁻¹ := by
    change ((2 * (6 : ℝ)) ^ (-(1 : ℝ) / (2 : ℝ))) = (Real.sqrt 12)⁻¹
    rw [show (2 * (6 : ℝ)) = 12 by norm_num, neg_div, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
  have hp_gt : (2 / 7 : ℝ) < (p : ℝ) := by
    rw [hp_eq]
    have hsq : Real.sqrt 12 < 7 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hp_lt : (p : ℝ) < 29 / 100 := by
    rw [hp_eq]
    have hsq : (100 / 29 : ℝ) < Real.sqrt 12 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have hp_le1 : p ≤ 1 := by
    change (p : ℝ) ≤ 1; linarith
  refine ⟨hp_le1, by linarith, ?_⟩
  intro P F
  have hdisj : Disjoint P F := by simp [P, F]
  have hPcard : P.card = 6 := by simp [P]
  have hFcard : F.card = 1 := by simp [F]
  refine ⟨hdisj, by rw [hPcard]; norm_num [L], ?_⟩
  intro P1 P2 P3
  have hP1 : 1 - P1 = (p : ℝ) := by
    have hc := PMF.toOuterMeasure_toReal_add_compl (bernoulliPMF (Fin 7) p hp_le1)
      {ω : Fin 7 → Bool | ∀ u ∈ F, ω u = true}
    have hcompl : {ω : Fin 7 → Bool | ∀ u ∈ F, ω u = true}ᶜ =
        {ω : Fin 7 → Bool | ¬ ∀ u ∈ F, ω u = true} := rfl
    rw [hcompl] at hc
    have ht := prob_bernoulli_all_true F p hp_le1
    rw [hFcard, pow_one] at ht
    linarith
  have hpL_lt2 : (p : ℝ) ^ 1 * (L : ℝ) < 2 := by
    rw [pow_one]; change (p : ℝ) * 6 < 2; linarith
  have hpL_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ) := by
    rw [pow_one]; change 1 ≤ (p : ℝ) * 6; linarith
  have hev_eq : {ω : Fin 7 → Bool | ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤
        (p : ℝ) ^ 1 * (L : ℝ)} =
      {ω : Fin 7 → Bool | (P.filter (fun u ↦ ω u = true)).card ≤ 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hle
      by_contra hgt
      have h2 : (2 : ℝ) ≤ ((P.filter (fun u ↦ ω u = true)).card : ℝ) := by
        exact_mod_cast (show 2 ≤ (P.filter (fun u ↦ ω u = true)).card by omega)
      linarith
    · intro hle
      have h1 : ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
  have hdep : DependsOn (· ∈ {ω : Fin 7 → Bool | (P.filter (fun u ↦ ω u = true)).card ≤ 1})
      (P : Set (Fin 7)) := by
    intro ω₁ ω₂ hEq
    have hf : P.filter (fun u ↦ ω₁ u = true) = P.filter (fun u ↦ ω₂ u = true) :=
      Finset.filter_congr (fun u hu ↦ by rw [hEq u hu])
    exact propext (by simp [hf])
  have hP2_eq : P2 = (p : ℝ) *
      ((1 - (p : ℝ)) ^ 6 + 6 * (p : ℝ) * (1 - (p : ℝ)) ^ 5) := by
    have hint : {ω : Fin 7 → Bool | (∀ u ∈ F, ω u = true) ∧
          ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)} =
        {ω | ∀ u ∈ F, ω u = true} ∩ {ω | (P.filter (fun u ↦ ω u = true)).card ≤ 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [← Set.mem_ofPred_eq (p := fun ω : Fin 7 → Bool ↦
        ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)), hev_eq]
      rfl
    change ((bernoulliPMF (Fin 7) p hp_le1).toOuterMeasure _).toReal = _
    rw [hint, prob_bernoulli_inter_disjoint F P hdisj.symm p hp_le1 hdep,
      prob_bernoulli_card_le_one P p hp_le1, hFcard, hPcard, pow_one]
    norm_num
  have hsum_le : (1 - (p : ℝ)) ^ 6 + 6 * (p : ℝ) * (1 - (p : ℝ)) ^ 5 < 1 / 2 := by
    have hfac : (1 - (p : ℝ)) ^ 6 + 6 * (p : ℝ) * (1 - (p : ℝ)) ^ 5 =
        (1 - (p : ℝ)) ^ 5 * (1 + 5 * (p : ℝ)) := by ring
    rw [hfac]
    have h1mp_lt : 1 - (p : ℝ) < 5 / 7 := by linarith
    have h1mp_pos : 0 < 1 - (p : ℝ) := by linarith
    have hpow5 : (1 - (p : ℝ)) ^ 5 < (5 / 7 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ h1mp_lt (le_of_lt h1mp_pos) (by norm_num)
    have hlin : 1 + 5 * (p : ℝ) < 245 / 100 := by linarith
    have hmul : (1 - (p : ℝ)) ^ 5 * (1 + 5 * (p : ℝ)) < (5 / 7 : ℝ) ^ 5 * (245 / 100) :=
      mul_lt_mul'' hpow5 hlin (by positivity) (by positivity)
    linarith [show (5 / 7 : ℝ) ^ 5 * (245 / 100) < 1 / 2 by norm_num]
  have hP2_lt : P2 < (1 / 2 : ℝ) * (1 - P1) := by
    rw [hP2_eq, hP1]
    nlinarith [show (0 : ℝ) < (p : ℝ) by linarith]
  have hP23 : P2 + P3 = 1 - P1 := by
    let A : Set (Fin 7 → Bool) := {ω | (∀ u ∈ F, ω u = true) ∧
      ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)}
    let B : Set (Fin 7 → Bool) := {ω | (∀ u ∈ F, ω u = true) ∧
      ¬ ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)}
    have hun : {ω : Fin 7 → Bool | ∀ u ∈ F, ω u = true} =
        ⋃ b ∈ ({true, false} : Finset Bool), if b then A else B := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_insert,
        Finset.mem_singleton, A, B]
      constructor
      · intro hF
        by_cases hle : ((P.filter (fun u ↦ ω u = true)).card : ℝ) ≤ (p : ℝ) ^ 1 * (L : ℝ)
        · exact ⟨true, Or.inl rfl,
            by simpa only [↓reduceIte, Set.mem_ofPred_eq] using And.intro hF hle⟩
        · exact ⟨false, Or.inr rfl,
            by simpa only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] using
              And.intro hF hle⟩
      · rintro ⟨b, rfl | rfl, hb⟩
        · simp only [↓reduceIte, Set.mem_ofPred_eq] at hb; exact hb.1
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hb; exact hb.1
    have hd : ∀ a ∈ ({true, false} : Finset Bool), ∀ b ∈ ({true, false} : Finset Bool),
        a ≠ b → Disjoint (if a then A else B) (if b then A else B) := by
      intro a _ b _ hab
      have hAB : Disjoint A B := Set.disjoint_left.mpr fun ω hA hB ↦ hB.2 hA.2
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hAB.symm
      · exact hAB
      · exact absurd rfl hab
    have hreal := pmf_toOuterMeasure_toReal_biUnion (bernoulliPMF (Fin 7) p hp_le1) {true, false}
      (fun b ↦ if b then A else B) hd
    rw [← hun, prob_bernoulli_all_true, hFcard, pow_one] at hreal
    simp only [Finset.sum_insert (show true ∉ ({false} : Finset Bool) by decide),
      Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true] at hreal
    linarith [hP1]
  exact ⟨hP2_lt, by linarith⟩

/-! ### Random Sampling Tree Coin Space (`main.tex:674-719`) -/

/-- Address of a node at depth `d` in a rooted complete `α`-ary tree. -/
abbrev TreeNode (α d : ℕ) : Type := Fin d → Fin α

/-- Index of an independent coin flip in a random `α`-ary sampling tree of height `h` over ground
set `U`: one independent `Bernoulli(p)` coin per `(non-root node, element u ∈ U)`. -/
abbrev TreeCoinIdx (α h : ℕ) (U : Type*) : Type _ :=
  (Σ d : Fin h, TreeNode α (d.val + 1)) × U

/-- The joint distribution of all independent `Bernoulli(p)` coin flips in a random sampling tree
of branching factor `α`, height `h`, and ground set `U`. -/
@[expose] noncomputable def samplingTreePMF (α h : ℕ) (U : Type*) [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) : PMF (TreeCoinIdx α h U → Bool) :=
  PMF.pi (fun _ : TreeCoinIdx α h U ↦ bernoulliCoinPMF p hp)

/-- Events depending on disjoint subsets of tree coins are independent under `samplingTreePMF`. -/
theorem samplingTreePMF_inter_eq_mul {α h : ℕ} {U : Type*} [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) {S T : Set (TreeCoinIdx α h U)} {E F : Set (TreeCoinIdx α h U → Bool)}
    (hdisj : Disjoint S T) (hE : DependsOn (· ∈ E) S) (hF : DependsOn (· ∈ F) T) :
    ((samplingTreePMF α h U p hp).toOuterMeasure (E ∩ F)).toReal =
      ((samplingTreePMF α h U p hp).toOuterMeasure E).toReal *
        ((samplingTreePMF α h U p hp).toOuterMeasure F).toReal := by
  rw [samplingTreePMF, PMF.toOuterMeasure_pi_inter_eq_mul _ hdisj hE hF, ENNReal.toReal_mul]

/-- The coin index at depth `k < d` along a root-to-node path `path : Fin d → Fin α` for `u`. -/
@[expose] def pathCoinIdx {α h d : ℕ} {U : Type*} (hd : d ≤ h) (path : TreeNode α d)
    (k : Fin d) (u : U) : TreeCoinIdx α h U :=
  (⟨⟨k.val, lt_of_lt_of_le k.isLt hd⟩,
    fun i : Fin (k.val + 1) ↦ path ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩⟩, u)

/-- The removed-element set `A_x ⊆ U` stored at node `path` of depth `d ≤ h` under coin draw `ω`:
an element `u` survives to depth `d` iff every ancestor coin along `path` is `true`. -/
@[expose] def nodeRemovedSet {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) {d : ℕ} (hd : d ≤ h) (path : TreeNode α d) : Finset U :=
  Finset.univ.filter fun u ↦ ∀ k : Fin d, ω (pathCoinIdx hd path k u) = true

theorem mem_nodeRemovedSet {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) {d : ℕ} (hd : d ≤ h) (path : TreeNode α d) (u : U) :
    u ∈ nodeRemovedSet ω hd path ↔ ∀ k : Fin d, ω (pathCoinIdx hd path k u) = true := by
  simp [nodeRemovedSet]

theorem nodeRemovedSet_zero {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) (path : TreeNode α 0) :
    nodeRemovedSet ω (Nat.zero_le h) path = Finset.univ := by
  ext u; simp [nodeRemovedSet]

private theorem pathCoinIdx_snoc_castSucc {α h d : ℕ} {U : Type*}
    (hd : d + 1 ≤ h) (path : TreeNode α d) (j : Fin α) (k : Fin d) (u : U) :
    pathCoinIdx hd (Fin.snoc path j) k.castSucc u =
      pathCoinIdx (Nat.le_of_succ_le hd) path k u := by
  simp only [pathCoinIdx]
  refine Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) rfl
  funext i
  dsimp only
  have hi : i.val < d := by
    have h1 := i.isLt; have h2 := k.isLt; have h3 : k.castSucc.val = k.val := rfl
    dsimp only at h1; omega
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin α) j path ⟨i.val, hi⟩

private theorem pathCoinIdx_snoc_last {α h d : ℕ} {U : Type*}
    (hd : d + 1 ≤ h) (path : TreeNode α d) (j : Fin α) (u : U) :
    pathCoinIdx hd (Fin.snoc path j) (Fin.last d) u =
      (⟨⟨d, hd⟩, Fin.snoc path j⟩, u) := by
  refine Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) rfl
  funext i
  rfl

theorem mem_nodeRemovedSet_snoc {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) {d : ℕ} (hd : d + 1 ≤ h) (path : TreeNode α d)
    (j : Fin α) (u : U) :
    u ∈ nodeRemovedSet ω hd (Fin.snoc path j) ↔
      u ∈ nodeRemovedSet ω (Nat.le_of_succ_le hd) path ∧
        ω (⟨⟨d, hd⟩, Fin.snoc path j⟩, u) = true := by
  simp only [mem_nodeRemovedSet, Fin.forall_fin_succ', pathCoinIdx_snoc_castSucc,
    pathCoinIdx_snoc_last]

/-- Realize a coin draw `ω` as a deterministic `α`-ary subtree of remaining height `rem` rooted at
`(d, path)`. -/
@[expose] def toDetSamplingTreeAux {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) :
    ∀ (rem d : ℕ), d + rem = h → TreeNode α d → DetSamplingTree U α rem
  | 0, d, hdh, path => .leaf (nodeRemovedSet ω (by omega) path)
  | rem + 1, d, hdh, path =>
    .node (nodeRemovedSet ω (by omega) path) fun j ↦
      toDetSamplingTreeAux ω rem (d + 1) (by omega) (Fin.snoc path j)

/-- Realize a coin draw `ω : TreeCoinIdx α h U → Bool` as a `DetSamplingTree U α h`. -/
@[expose] def toDetSamplingTree {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) : DetSamplingTree U α h :=
  toDetSamplingTreeAux ω h 0 (zero_add h) Fin.elim0

@[simp] theorem rootSet_toDetSamplingTreeAux {α h : ℕ} {U : Type*} [Fintype U]
    (ω : TreeCoinIdx α h U → Bool) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (path : TreeNode α d),
      (toDetSamplingTreeAux ω rem d hdh path).rootSet = nodeRemovedSet ω (by omega) path
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

/-- Auxiliary path-finder tracking the exact leaf address `Fin h → Fin α` reached by Algorithm 1
when descending from `(d, path)` assuming `F ⊆ nodeRemovedSet ω _ path`. -/
@[expose] def queryLeafPathAux {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : Finset U) (ω : TreeCoinIdx α h U → Bool) :
    ∀ (rem d : ℕ), d + rem = h → TreeNode α d → Option (TreeNode α h)
  | 0, d, hdh, path =>
    if F ⊆ nodeRemovedSet ω (by omega) path then
      some (fun i ↦ path ⟨i.val, by omega⟩)
    else none
  | rem + 1, d, hdh, path =>
    if F ⊆ nodeRemovedSet ω (by omega) path then
      match (List.finRange α).find?
          (fun j ↦ decide (F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j))) with
      | some j => queryLeafPathAux F ω rem (d + 1) (by omega) (Fin.snoc path j)
      | none => none
    else none

/-- The leaf address `Fin h → Fin α` reached by Algorithm 1 on `toDetSamplingTree ω` for fault
set `F`, or `none` if Algorithm 1 terminates at an internal node. -/
@[expose] def queryLeafPath {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : Finset U) (ω : TreeCoinIdx α h U → Bool) : Option (TreeNode α h) :=
  queryLeafPathAux F ω h 0 (zero_add h) Fin.elim0

private theorem queryTree_toDetSamplingTreeAux_eq {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : Finset U) (ω : TreeCoinIdx α h U → Bool) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (path : TreeNode α d),
      (toDetSamplingTreeAux ω rem d hdh path).queryTree F =
        (queryLeafPathAux F ω rem d hdh path).map (nodeRemovedSet ω le_rfl)
  | 0, d, hdh, path => by
    have heq : d = h := by omega
    subst heq
    simp only [toDetSamplingTreeAux, DetSamplingTree.queryTree_leaf, queryLeafPathAux]
    split_ifs with hsub
    · rfl
    · rfl
  | rem + 1, d, hdh, path => by
    simp only [toDetSamplingTreeAux, DetSamplingTree.queryTree_node, queryLeafPathAux,
      rootSet_toDetSamplingTreeAux]
    split_ifs with hsub
    · cases hfind : (List.finRange α).find?
          (fun j ↦ decide (F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j))) with
      | none => rfl
      | some j =>
        exact queryTree_toDetSamplingTreeAux_eq F ω rem (d + 1) (by omega) (Fin.snoc path j)
    · rfl

/-- Algorithm 1 on `toDetSamplingTree ω` outputs `some (nodeRemovedSet ω le_rfl leaf)` iff
`queryLeafPath F ω = some leaf`. -/
theorem queryTree_toDetSamplingTree_eq {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : Finset U) (ω : TreeCoinIdx α h U → Bool) :
    (toDetSamplingTree ω).queryTree F =
      (queryLeafPath F ω).map (nodeRemovedSet ω le_rfl) :=
  queryTree_toDetSamplingTreeAux_eq F ω h 0 (zero_add h) Fin.elim0

private theorem queryLeafPathAux_dependsOn {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : Finset U) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (path : TreeNode α d),
      DependsOn (fun ω ↦ queryLeafPathAux F ω rem d hdh path)
        {c : TreeCoinIdx α h U | c.2 ∈ F}
  | 0, d, hdh, path => by
    intro ω₁ ω₂ hEq
    simp only [queryLeafPathAux]
    have hiff : F ⊆ nodeRemovedSet ω₁ (by omega) path ↔
        F ⊆ nodeRemovedSet ω₂ (by omega) path := by
      simp only [Finset.subset_iff, mem_nodeRemovedSet]
      refine forall₂_congr fun u hu ↦ forall_congr' fun k ↦ ?_
      rw [hEq (pathCoinIdx (by omega) path k u) hu]
    simp [hiff]
  | rem + 1, d, hdh, path => by
    intro ω₁ ω₂ hEq
    simp only [queryLeafPathAux]
    have hiff0 : F ⊆ nodeRemovedSet ω₁ (by omega) path ↔
        F ⊆ nodeRemovedSet ω₂ (by omega) path := by
      simp only [Finset.subset_iff, mem_nodeRemovedSet]
      refine forall₂_congr fun u hu ↦ forall_congr' fun k ↦ ?_
      rw [hEq (pathCoinIdx (by omega) path k u) hu]
    have hiff1 : ∀ j : Fin α,
        F ⊆ nodeRemovedSet ω₁ (by omega) (Fin.snoc path j) ↔
          F ⊆ nodeRemovedSet ω₂ (by omega) (Fin.snoc path j) := fun j ↦ by
      simp only [Finset.subset_iff, mem_nodeRemovedSet]
      refine forall₂_congr fun u hu ↦ forall_congr' fun k ↦ ?_
      rw [hEq (pathCoinIdx (by omega) (Fin.snoc path j) k u) hu]
    have hfind : (List.finRange α).find?
          (fun j ↦ decide (F ⊆ nodeRemovedSet ω₁ (by omega) (Fin.snoc path j))) =
        (List.finRange α).find?
          (fun j ↦ decide (F ⊆ nodeRemovedSet ω₂ (by omega) (Fin.snoc path j))) := by
      congr 1; ext j; simp [hiff1 j]
    by_cases h1 : F ⊆ nodeRemovedSet ω₁ (by omega) path
    · have h2 : F ⊆ nodeRemovedSet ω₂ (by omega) path := hiff0.mp h1
      rw [ite_eq_left h1, ite_eq_left h2, hfind]
      cases (List.finRange α).find?
          (fun j ↦ decide (F ⊆ nodeRemovedSet ω₂ (by omega) (Fin.snoc path j))) with
      | none => rfl
      | some j =>
        exact queryLeafPathAux_dependsOn F rem (d + 1) (by omega) (Fin.snoc path j) hEq
    · have h2 : ¬ F ⊆ nodeRemovedSet ω₂ (by omega) path := fun h ↦ h1 (hiff0.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]

/-- The leaf path selected by Algorithm 1 depends only on the coins indexed by elements of `F`. -/
theorem queryLeafPath_dependsOn {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (F : Finset U) :
    DependsOn (queryLeafPath (α := α) (h := h) F) {c : TreeCoinIdx α h U | c.2 ∈ F} :=
  queryLeafPathAux_dependsOn F h 0 (zero_add h) Fin.elim0

/-! ### Lemma 6 (`lem:tree-property`, `main.tex:691-698`) -/

/-- **Lemma 6, Part 1** (`lem:tree-property`, `main.tex:691-698`):
for every node `path` at depth `d ≤ h` and every element `u : U`,
`Pr[u ∈ A_path] = p ^ d`. -/
theorem lemma_tree_property_prob {α h : ℕ} {U : Type*} [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) {d : ℕ} (hd : d ≤ h) (path : TreeNode α d) (u : U) :
    ((samplingTreePMF α h U p hp).toOuterMeasure
      {ω | u ∈ nodeRemovedSet ω hd path}).toReal = (p : ℝ) ^ d := by
  have hinj : Function.Injective (fun k : Fin d ↦ pathCoinIdx hd path k u) := by
    intro k₁ k₂ heq
    have h1 := congrArg (fun c : TreeCoinIdx α h U ↦ c.1.1.val) heq
    exact Fin.ext h1
  have hmap : (samplingTreePMF α h U p hp).map
        (fun ω (k : Fin d) ↦ ω (pathCoinIdx hd path k u)) =
      PMF.pi (fun _ : Fin d ↦ bernoulliCoinPMF p hp) := by
    simpa [samplingTreePMF] using
      PMF.pi_map_comp_injective (fun _ : TreeCoinIdx α h U ↦ bernoulliCoinPMF p hp) hinj
  have hpre : {ω : TreeCoinIdx α h U → Bool | u ∈ nodeRemovedSet ω hd path} =
      (fun ω (k : Fin d) ↦ ω (pathCoinIdx hd path k u)) ⁻¹'
        {v : Fin d → Bool | ∀ k : Fin d, v k ∈ ({true} : Set Bool)} := by
    ext ω; simp [mem_nodeRemovedSet]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap, PMF.toOuterMeasure_pi_forall,
    ENNReal.toReal_prod]
  simp [bernoulliCoinPMF_true_toReal]

/-- **Lemma 6, Part 2** (`lem:tree-property`, `main.tex:691-698`):
for any two distinct elements `u₁ ≠ u₂` and any node `path` at depth `d ≤ h`,
the events `u₁ ∈ A_path` and `u₂ ∈ A_path` are independent (joint probability `p^d * p^d`). -/
theorem lemma_tree_property_indep {α h : ℕ} {U : Type*} [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) {d : ℕ} (hd : d ≤ h) (path : TreeNode α d)
    {u₁ u₂ : U} (hne : u₁ ≠ u₂) :
    ((samplingTreePMF α h U p hp).toOuterMeasure
      ({ω | u₁ ∈ nodeRemovedSet ω hd path} ∩ {ω | u₂ ∈ nodeRemovedSet ω hd path})).toReal =
      (p : ℝ) ^ d * (p : ℝ) ^ d := by
  have hdep1 : DependsOn (· ∈ {ω : TreeCoinIdx α h U → Bool | u₁ ∈ nodeRemovedSet ω hd path})
      {c : TreeCoinIdx α h U | c.2 = u₁} := by
    intro ω₁ ω₂ hEq
    exact propext (by
      simp only [Set.mem_ofPred_eq, mem_nodeRemovedSet]
      refine forall_congr' fun k ↦ ?_
      rw [hEq (pathCoinIdx hd path k u₁) rfl])
  have hdep2 : DependsOn (· ∈ {ω : TreeCoinIdx α h U → Bool | u₂ ∈ nodeRemovedSet ω hd path})
      {c : TreeCoinIdx α h U | c.2 = u₂} := by
    intro ω₁ ω₂ hEq
    exact propext (by
      simp only [Set.mem_ofPred_eq, mem_nodeRemovedSet]
      refine forall_congr' fun k ↦ ?_
      rw [hEq (pathCoinIdx hd path k u₂) rfl])
  have hdisj : Disjoint {c : TreeCoinIdx α h U | c.2 = u₁}
      {c : TreeCoinIdx α h U | c.2 = u₂} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [samplingTreePMF, PMF.toOuterMeasure_pi_inter_eq_mul _ hdisj hdep1 hdep2,
    ENNReal.toReal_mul, ← samplingTreePMF,
    lemma_tree_property_prob p hp hd path u₁, lemma_tree_property_prob p hp hd path u₂]

/-- Exact probability that a fixed node `path` of depth `d ≤ h` avoids every element of `P`:
`Pr[Disjoint P A_path] = (1 - p ^ d) ^ |P|`. -/
theorem prob_disjoint_nodeRemovedSet {α h : ℕ} {U : Type*} [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) {d : ℕ} (hd : d ≤ h) (path : TreeNode α d) (P : Finset U) :
    ((samplingTreePMF α h U p hp).toOuterMeasure
      {ω | Disjoint P (nodeRemovedSet ω hd path)}).toReal =
      (1 - (p : ℝ) ^ d) ^ P.card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have huniv : {ω : TreeCoinIdx α h U → Bool | Disjoint ∅ (nodeRemovedSet ω hd path)} =
        Set.univ := by ext ω; simp
    rw [huniv, pmf_toOuterMeasure_univ_toReal]; simp
  | insert u S hu ih =>
    have hinter : {ω : TreeCoinIdx α h U → Bool |
          Disjoint (insert u S) (nodeRemovedSet ω hd path)} =
        {ω | u ∉ nodeRemovedSet ω hd path} ∩ {ω | Disjoint S (nodeRemovedSet ω hd path)} := by
      ext ω; simp [Finset.disjoint_insert_left]
    have hdep1 : DependsOn (· ∈ {ω : TreeCoinIdx α h U → Bool | u ∉ nodeRemovedSet ω hd path})
        {c : TreeCoinIdx α h U | c.2 = u} := by
      intro ω₁ ω₂ hEq
      exact propext (by
        simp only [Set.mem_ofPred_eq, mem_nodeRemovedSet]
        refine not_congr (forall_congr' fun k ↦ ?_)
        rw [hEq (pathCoinIdx hd path k u) rfl])
    have hdep2 : DependsOn (· ∈ {ω : TreeCoinIdx α h U → Bool |
          Disjoint S (nodeRemovedSet ω hd path)})
        {c : TreeCoinIdx α h U | c.2 ∈ S} := by
      intro ω₁ ω₂ hEq
      exact propext (by
        simp only [Set.mem_ofPred_eq, Finset.disjoint_left, mem_nodeRemovedSet]
        refine forall₂_congr fun v hv ↦ not_congr (forall_congr' fun k ↦ ?_)
        rw [hEq (pathCoinIdx hd path k v) hv])
    have hdisj : Disjoint {c : TreeCoinIdx α h U | c.2 = u} {c : TreeCoinIdx α h U | c.2 ∈ S} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hu (h1 ▸ h2)
    rw [hinter, samplingTreePMF, PMF.toOuterMeasure_pi_inter_eq_mul _ hdisj hdep1 hdep2,
      ENNReal.toReal_mul, ← samplingTreePMF, ih, Finset.card_insert_of_notMem hu, pow_succ']
    congr 1
    have hadd := PMF.toOuterMeasure_toReal_add_compl (samplingTreePMF α h U p hp)
      {ω | u ∈ nodeRemovedSet ω hd path}
    have hcompl : {ω : TreeCoinIdx α h U → Bool | u ∈ nodeRemovedSet ω hd path}ᶜ =
        {ω | u ∉ nodeRemovedSet ω hd path} := rfl
    rw [hcompl, lemma_tree_property_prob p hp hd path u] at hadd
    linarith

/-! ### Lemma 13 (`lem:parent-to-child`, `main.tex:1110-1155`) -/

/-- Relative reachability predicate for the subtree rooted at `(d, path)` using only strictly
descendant coins (at depths `≥ d`): equivalent to `queryLeafPathAux` succeeding once
`F ⊆ nodeRemovedSet ω _ path` holds. -/
private def relReaches {α h : ℕ} {U : Type*}
    (F : Finset U) (ω : TreeCoinIdx α h U → Bool) :
    ∀ (rem d : ℕ), d + rem = h → TreeNode α d → Prop
  | 0, _, _, _ => True
  | rem + 1, d, hdh, path =>
    ∃ j : Fin α,
      (∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true) ∧
      (∀ j' : Fin α, j' < j → ¬ ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j'⟩, u) = true) ∧
      relReaches F ω rem (d + 1) (by omega) (Fin.snoc path j)

private theorem relReaches_iff_queryLeafPathAux_isSome {α h : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (F : Finset U) (ω : TreeCoinIdx α h U → Bool) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (path : TreeNode α d),
      F ⊆ nodeRemovedSet ω (by omega) path →
      (relReaches F ω rem d hdh path ↔ (queryLeafPathAux F ω rem d hdh path).isSome)
  | 0, d, hdh, path, hsub => by
    simp [relReaches, queryLeafPathAux, hsub]
  | rem + 1, d, hdh, path, hsub => by
    simp only [queryLeafPathAux, ite_eq_left hsub]
    have hchild_iff : ∀ j : Fin α,
        F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j) ↔
          ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true := fun j ↦ by
      simp only [Finset.subset_iff, mem_nodeRemovedSet_snoc]
      exact ⟨fun h u hu ↦ (h hu).2, fun h u hu ↦ ⟨hsub hu, h u hu⟩⟩
    cases hfind : (List.finRange α).find?
        (fun j ↦ decide (F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j))) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      rintro ⟨j, hj, _, _⟩
      have hnot := List.find?_eq_none.mp hfind j (List.mem_finRange j)
      exact hnot (decide_eq_true ((hchild_iff j).mpr hj))
    | some j₀ =>
      have hj₀_dec : decide (F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j₀)) = true :=
        List.find?_some (p := fun j ↦ decide (F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j)))
          hfind
      have hj₀_sat : F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j₀) :=
        of_decide_eq_true hj₀_dec
      have hj₀_min : ∀ j' : Fin α, j' < j₀ →
          ¬ F ⊆ nodeRemovedSet ω (by omega) (Fin.snoc path j') := by
        intro j' hj' hsat
        have hlt := List.find?_eq_some_iff_getElem.mp hfind
        obtain ⟨_, i, hi, hget, hbefore⟩ := hlt
        have hi_eq : i = j₀.val := by
          simpa using congrArg Fin.val hget
        have hfalse := hbefore j'.val (by omega)
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta, Bool.not_eq_true',
          decide_eq_false_iff_not] at hfalse
        exact hfalse hsat
      rw [← relReaches_iff_queryLeafPathAux_isSome F ω rem (d + 1) (by omega)
        (Fin.snoc path j₀) hj₀_sat]
      constructor
      · rintro ⟨j, hj, hmin, hrec⟩
        have hjeq : j = j₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hj₀_min j hlt ((hchild_iff j).mpr hj)
          · exact hmin j₀ hgt ((hchild_iff j₀).mp hj₀_sat)
        subst hjeq; exact hrec
      · intro hrec
        exact ⟨j₀, (hchild_iff j₀).mp hj₀_sat,
          fun j' hj' hc ↦ hj₀_min j' hj' ((hchild_iff j').mpr hc), hrec⟩

private theorem relReaches_dependsOn {α h : ℕ} {U : Type*} (F : Finset U) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (path : TreeNode α d),
      DependsOn (fun ω ↦ relReaches F ω rem d hdh path)
        {c : TreeCoinIdx α h U | d ≤ c.1.1.val}
  | 0, _, _, _ => fun _ _ _ ↦ rfl
  | rem + 1, d, hdh, path => by
    intro ω₁ ω₂ hEq
    simp only [relReaches]
    refine propext (exists_congr fun j ↦ ?_)
    have hstep : ∀ (k : Fin α) (u : U),
        ω₁ (⟨⟨d, by omega⟩, Fin.snoc path k⟩, u) =
          ω₂ (⟨⟨d, by omega⟩, Fin.snoc path k⟩, u) := fun k u ↦
      hEq (⟨⟨d, by omega⟩, Fin.snoc path k⟩, u) (show d ≤ d from le_rfl)
    have hrec : relReaches F ω₁ rem (d + 1) (by omega) (Fin.snoc path j) ↔
        relReaches F ω₂ rem (d + 1) (by omega) (Fin.snoc path j) :=
      iff_of_eq (relReaches_dependsOn F rem (d + 1) (by omega) (Fin.snoc path j)
        (fun c hc ↦ hEq c (Nat.le_of_succ_le hc)))
    simp only [hstep, hrec]

private theorem prob_relReaches {α h : ℕ} {U : Type*} [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) (F : Finset U) :
    ∀ (rem d : ℕ) (hdh : d + rem = h) (path : TreeNode α d),
      ((samplingTreePMF α h U p hp).toOuterMeasure
        {ω | relReaches F ω rem d hdh path}).toReal =
        (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ rem
  | 0, _, _, _ => by
    have huniv : {ω : TreeCoinIdx α h U → Bool | True} = Set.univ := rfl
    simp only [relReaches, pow_zero]
    rw [huniv, pmf_toOuterMeasure_univ_toReal]
  | rem + 1, d, hdh, path => by
    let firstChild (j : Fin α) : Set (TreeCoinIdx α h U → Bool) :=
      {ω | (∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true) ∧
           (∀ j' : Fin α, j' < j →
             ¬ ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j'⟩, u) = true)}
    let tailEv (j : Fin α) : Set (TreeCoinIdx α h U → Bool) :=
      {ω | relReaches F ω rem (d + 1) (by omega) (Fin.snoc path j)}
    have hunion : {ω : TreeCoinIdx α h U → Bool | relReaches F ω (rem + 1) d hdh path} =
        ⋃ j ∈ (Finset.univ : Finset (Fin α)), (firstChild j ∩ tailEv j) := by
      ext ω
      simp only [Set.mem_ofPred_eq, relReaches, Set.mem_iUnion, exists_prop, Finset.mem_univ,
        true_and, Set.mem_inter_iff, firstChild, tailEv, and_assoc]
    have hdisj_first : ∀ j₁ ∈ (Finset.univ : Finset (Fin α)),
        ∀ j₂ ∈ (Finset.univ : Finset (Fin α)), j₁ ≠ j₂ →
        Disjoint (firstChild j₁) (firstChild j₂) := by
      intro j₁ _ j₂ _ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2.2 j₁ hlt h1.1
      · exact h1.2 j₂ hgt h2.1
    have hdisj_pair : ∀ j₁ ∈ (Finset.univ : Finset (Fin α)),
        ∀ j₂ ∈ (Finset.univ : Finset (Fin α)), j₁ ≠ j₂ →
        Disjoint (firstChild j₁ ∩ tailEv j₁) (firstChild j₂ ∩ tailEv j₂) :=
      fun j₁ h1 j₂ h2 hne ↦ (hdisj_first j₁ h1 j₂ h2 hne).mono
        Set.inter_subset_left Set.inter_subset_left
    rw [hunion, pmf_toOuterMeasure_toReal_biUnion _ _ _ hdisj_pair]
    have hterm : ∀ j : Fin α,
        ((samplingTreePMF α h U p hp).toOuterMeasure (firstChild j ∩ tailEv j)).toReal =
          ((samplingTreePMF α h U p hp).toOuterMeasure (firstChild j)).toReal *
            (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ rem := by
      intro j
      have hdep1 : DependsOn (· ∈ firstChild j) {c : TreeCoinIdx α h U | c.1.1.val = d} := by
        intro ω₁ ω₂ hEq
        have hstep : ∀ (k : Fin α) (u : U),
            ω₁ (⟨⟨d, by omega⟩, Fin.snoc path k⟩, u) =
              ω₂ (⟨⟨d, by omega⟩, Fin.snoc path k⟩, u) :=
          fun k u ↦ hEq (⟨⟨d, by omega⟩, Fin.snoc path k⟩, u) rfl
        exact propext (by simp only [Set.mem_ofPred_eq, firstChild, hstep])
      have hdep2 : DependsOn (· ∈ tailEv j) {c : TreeCoinIdx α h U | d + 1 ≤ c.1.1.val} :=
        relReaches_dependsOn F rem (d + 1) (by omega) (Fin.snoc path j)
      have hcoord_disj : Disjoint {c : TreeCoinIdx α h U | c.1.1.val = d}
          {c : TreeCoinIdx α h U | d + 1 ≤ c.1.1.val} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
      rw [samplingTreePMF, PMF.toOuterMeasure_pi_inter_eq_mul _ hcoord_disj hdep1 hdep2,
        ENNReal.toReal_mul, ← samplingTreePMF,
        prob_relReaches p hp F rem (d + 1) (by omega) (Fin.snoc path j)]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← pmf_toOuterMeasure_toReal_biUnion _ _ _ hdisj_first, pow_succ']
    congr 1
    have hex_eq : (⋃ j ∈ (Finset.univ : Finset (Fin α)), firstChild j) =
        {ω : TreeCoinIdx α h U → Bool |
          ∃ j : Fin α, ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true} := by
      ext ω
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        firstChild]
      constructor
      · rintro ⟨j, hj, _⟩; exact ⟨j, hj⟩
      · intro hex
        classical
        let S : Finset (Fin α) := Finset.univ.filter
          (fun j ↦ ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true)
        have hSne : S.Nonempty := by
          obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        let j₀ := S.min' hSne
        have hj₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        refine ⟨j₀, hj₀, fun j' hj' hc ↦ ?_⟩
        exact not_le.mpr hj' (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
    rw [hex_eq]
    have hadd := PMF.toOuterMeasure_toReal_add_compl (samplingTreePMF α h U p hp)
      {ω : TreeCoinIdx α h U → Bool |
        ∃ j : Fin α, ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true}
    have hcompl_eq : {ω : TreeCoinIdx α h U → Bool |
          ∃ j : Fin α, ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true}ᶜ =
        {ω : TreeCoinIdx α h U → Bool |
          ∀ j : Fin α, ¬ ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true} := by
      ext ω; simp
    have hcompl_prob : ((samplingTreePMF α h U p hp).toOuterMeasure
        {ω | ∀ j : Fin α, ¬ ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true}).toReal =
        (1 - (p : ℝ) ^ F.card) ^ α := by
      let emb : Fin α × U → TreeCoinIdx α h U :=
        fun ju ↦ (⟨⟨d, by omega⟩, Fin.snoc path ju.1⟩, ju.2)
      have hinj : Function.Injective emb := by
        intro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ heq
        have hu : u₁ = u₂ := congrArg Prod.snd heq
        have hnode : (Fin.snoc (α := fun _ ↦ Fin α) path j₁ : TreeNode α (d + 1)) =
            Fin.snoc path j₂ := by
          have h1 := congrArg Prod.fst heq
          exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        have hj : j₁ = j₂ := by
          have := congrFun hnode (Fin.last d)
          simpa using this
        exact Prod.ext hj hu
      have hmap : (samplingTreePMF α h U p hp).map (fun ω ju ↦ ω (emb ju)) =
          PMF.pi (fun _ : Fin α × U ↦ bernoulliCoinPMF p hp) := by
        simpa [samplingTreePMF] using
          PMF.pi_map_comp_injective (fun _ : TreeCoinIdx α h U ↦ bernoulliCoinPMF p hp) hinj
      have hcurry : (PMF.pi (fun _ : Fin α × U ↦ bernoulliCoinPMF p hp)).map
            (fun f j u ↦ f (j, u)) =
          PMF.pi (fun _ : Fin α ↦ bernoulliPMF U p hp) := by
        classical
        ext g
        rw [PMF.map_apply, PMF.pi_apply]
        have huniq : ∀ f : Fin α × U → Bool,
            g = (fun j u ↦ f (j, u)) ↔ f = Function.uncurry g := by
          intro f
          constructor
          · intro h; ext ⟨j, u⟩; exact (congrFun (congrFun h j) u).symm
          · intro h; subst h; rfl
        simp_rw [huniq]
        rw [tsum_ite_eq, PMF.pi_apply, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [bernoulliPMF, PMF.pi_apply]; rfl
      let proj : (TreeCoinIdx α h U → Bool) → (Fin α → U → Bool) :=
        fun ω j u ↦ ω (emb (j, u))
      have hproj_map : (samplingTreePMF α h U p hp).map proj =
          PMF.pi (fun _ : Fin α ↦ bernoulliPMF U p hp) := by
        change (samplingTreePMF α h U p hp).map ((fun f j u ↦ f (j, u)) ∘
          (fun ω ju ↦ ω (emb ju))) = _
        rw [← PMF.map_comp, hmap, hcurry]
      have hpre : {ω : TreeCoinIdx α h U → Bool |
            ∀ j : Fin α, ¬ ∀ u ∈ F, ω (⟨⟨d, by omega⟩, Fin.snoc path j⟩, u) = true} =
          proj ⁻¹' {g : Fin α → U → Bool |
            ∀ j : Fin α, g j ∈ {v : U → Bool | ¬ ∀ u ∈ F, v u = true}} := by
        ext ω; rfl
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hproj_map, PMF.toOuterMeasure_pi_forall,
        ENNReal.toReal_prod]
      have h1 : ((bernoulliPMF U p hp).toOuterMeasure
          {v : U → Bool | ¬ ∀ u ∈ F, v u = true}).toReal = 1 - (p : ℝ) ^ F.card := by
        have hadd' := PMF.toOuterMeasure_toReal_add_compl (bernoulliPMF U p hp)
          {v : U → Bool | ∀ u ∈ F, v u = true}
        have hc' : {v : U → Bool | ∀ u ∈ F, v u = true}ᶜ =
            {v : U → Bool | ¬ ∀ u ∈ F, v u = true} := rfl
        rw [hc', prob_bernoulli_all_true] at hadd'
        linarith
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    rw [hcompl_eq, hcompl_prob] at hadd
    linarith

/-- **Lemma 13, exact leaf-reaching probability** (`lem:parent-to-child`, `main.tex:1110-1155`):
Algorithm 1 reaches a leaf on input `F` with exact probability `(1 - (1 - p^|F|)^α)^h`. -/
theorem lemma_parent_to_child_reaches_leaf_eq {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (F : Finset U) :
    ((samplingTreePMF α h U p hp).toOuterMeasure
      {ω | (queryLeafPath (α := α) (h := h) F ω).isSome}).toReal =
      (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h := by
  have heq : {ω : TreeCoinIdx α h U → Bool | (queryLeafPath F ω).isSome} =
      {ω | relReaches F ω h 0 (zero_add h) Fin.elim0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, queryLeafPath]
    exact (relReaches_iff_queryLeafPathAux_isSome F ω h 0 (zero_add h) Fin.elim0 (by
      rw [nodeRemovedSet_zero]; exact Finset.subset_univ _)).symm
  rw [heq, prob_relReaches]

/-- **Lemma 13, Part 1** (`lem:parent-to-child`, `main.tex:1110-1155`):
for any fault set `F` with `|F| ≤ f`, Algorithm 1 reaches a leaf with probability at least
`(1 - (1 - p^f)^α)^h`. -/
theorem lemma_parent_to_child_reaches_leaf {α h f : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (F : Finset U) (hF : F.card ≤ f) :
    (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤
      ((samplingTreePMF α h U p hp).toOuterMeasure
        {ω | ((toDetSamplingTree (α := α) (h := h) ω).queryTree F).isSome}).toReal := by
  have heq : {ω : TreeCoinIdx α h U → Bool | ((toDetSamplingTree ω).queryTree F).isSome} =
      {ω | (queryLeafPath F ω).isSome} := by
    ext ω; simp [queryTree_toDetSamplingTree_eq]
  rw [heq, lemma_parent_to_child_reaches_leaf_eq]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hpf : (p : ℝ) ^ f ≤ (p : ℝ) ^ F.card := pow_le_pow_of_le_one hp0 hp1 hF
  have h1 : 0 ≤ 1 - (p : ℝ) ^ F.card := by
    have : (p : ℝ) ^ F.card ≤ 1 := pow_le_one₀ hp0 hp1
    linarith
  have h2 : 1 - (p : ℝ) ^ F.card ≤ 1 - (p : ℝ) ^ f := by linarith
  have h3 : (1 - (p : ℝ) ^ F.card) ^ α ≤ (1 - (p : ℝ) ^ f) ^ α :=
    pow_le_pow_left₀ h1 h2 α
  have h4 : 0 ≤ 1 - (1 - (p : ℝ) ^ f) ^ α := by
    have hpf0 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith
    have hpf1 : 1 - (p : ℝ) ^ f ≤ 1 := by nlinarith [pow_nonneg hp0 f]
    have : (1 - (p : ℝ) ^ f) ^ α ≤ 1 := pow_le_one₀ hpf0 hpf1
    linarith
  exact pow_le_pow_left₀ h4 (by linarith) h

/-- **Lemma 13, exact joint success probability** (`lem:parent-to-child`, `main.tex:1110-1155`):
for any disjoint `P, F : Finset U`, the probability that Algorithm 1 reaches a leaf `A` with
`Disjoint P A` is exactly `(1 - (1 - p^|F|)^α)^h * (1 - p^h)^|P|`. -/
theorem lemma_parent_to_child_joint_eq {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (P F : Finset U) (hdisj : Disjoint P F) :
    ((samplingTreePMF α h U p hp).toOuterMeasure
      {ω | ∃ A, (toDetSamplingTree (α := α) (h := h) ω).queryTree F = some A ∧
        Disjoint P A}).toReal =
      (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ P.card := by
  let E_F (leaf : TreeNode α h) : Set (TreeCoinIdx α h U → Bool) :=
    {ω | queryLeafPath F ω = some leaf}
  let E_P (leaf : TreeNode α h) : Set (TreeCoinIdx α h U → Bool) :=
    {ω | Disjoint P (nodeRemovedSet ω le_rfl leaf)}
  have hunion : {ω : TreeCoinIdx α h U → Bool |
        ∃ A, (toDetSamplingTree ω).queryTree F = some A ∧ Disjoint P A} =
      ⋃ leaf ∈ (Finset.univ : Finset (TreeNode α h)), (E_F leaf ∩ E_P leaf) := by
    ext ω
    simp only [Set.mem_ofPred_eq, queryTree_toDetSamplingTree_eq, Option.map_eq_some_iff,
      Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, Set.mem_inter_iff, E_F, E_P]
    constructor
    · rintro ⟨A, ⟨leaf, hleaf, rfl⟩, hdp⟩; exact ⟨leaf, hleaf, hdp⟩
    · rintro ⟨leaf, hleaf, hdp⟩; exact ⟨nodeRemovedSet ω le_rfl leaf, ⟨leaf, hleaf, rfl⟩, hdp⟩
  have hdisj_F : ∀ l₁ ∈ (Finset.univ : Finset (TreeNode α h)),
      ∀ l₂ ∈ (Finset.univ : Finset (TreeNode α h)), l₁ ≠ l₂ →
      Disjoint (E_F l₁) (E_F l₂) := by
    intro l₁ _ l₂ _ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq, E_F] at h1 h2
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hdisj_pair : ∀ l₁ ∈ (Finset.univ : Finset (TreeNode α h)),
      ∀ l₂ ∈ (Finset.univ : Finset (TreeNode α h)), l₁ ≠ l₂ →
      Disjoint (E_F l₁ ∩ E_P l₁) (E_F l₂ ∩ E_P l₂) :=
    fun l₁ h1 l₂ h2 hne ↦ (hdisj_F l₁ h1 l₂ h2 hne).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [hunion, pmf_toOuterMeasure_toReal_biUnion _ _ _ hdisj_pair]
  have hterm : ∀ leaf : TreeNode α h,
      ((samplingTreePMF α h U p hp).toOuterMeasure (E_F leaf ∩ E_P leaf)).toReal =
        ((samplingTreePMF α h U p hp).toOuterMeasure (E_F leaf)).toReal *
          (1 - (p : ℝ) ^ h) ^ P.card := by
    intro leaf
    have hdepF : DependsOn (· ∈ E_F leaf) {c : TreeCoinIdx α h U | c.2 ∈ F} := by
      intro ω₁ ω₂ hEq
      exact propext (by simp only [Set.mem_ofPred_eq, E_F, queryLeafPath_dependsOn F hEq])
    have hdepP : DependsOn (· ∈ E_P leaf) {c : TreeCoinIdx α h U | c.2 ∈ P} := by
      intro ω₁ ω₂ hEq
      exact propext (by
        simp only [Set.mem_ofPred_eq, E_P, Finset.disjoint_left, mem_nodeRemovedSet]
        refine forall₂_congr fun u hu ↦ not_congr (forall_congr' fun k ↦ ?_)
        rw [hEq (pathCoinIdx le_rfl leaf k u) hu])
    have hcoord_disj : Disjoint {c : TreeCoinIdx α h U | c.2 ∈ F}
        {c : TreeCoinIdx α h U | c.2 ∈ P} :=
      Set.disjoint_left.mpr fun c hcF hcP ↦ Finset.disjoint_right.mp hdisj hcF hcP
    rw [samplingTreePMF, PMF.toOuterMeasure_pi_inter_eq_mul _ hcoord_disj hdepF hdepP,
      ENNReal.toReal_mul, ← samplingTreePMF, prob_disjoint_nodeRemovedSet p hp le_rfl leaf P]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← pmf_toOuterMeasure_toReal_biUnion _ _ _ hdisj_F]
  have hisSome : (⋃ leaf ∈ (Finset.univ : Finset (TreeNode α h)), E_F leaf) =
      {ω | (queryLeafPath F ω).isSome} := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E_F,
      Option.isSome_iff_exists]
  rw [hisSome, lemma_parent_to_child_reaches_leaf_eq]

/-- **Lemma 13** (`lem:parent-to-child`, `main.tex:1110-1155`):
for any disjoint `P, F : Finset U` with `|F| ≤ f` and `|P| ≤ L`, a single random sampling tree
covers `(P, F)` with probability at least `(1 - (1 - p^f)^α)^h * (1 - p^h)^L`. -/
theorem lemma_parent_to_child_joint {α h f L : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (P F : Finset U) (hdisj : Disjoint P F)
    (hF : F.card ≤ f) (hP : P.card ≤ L) :
    (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L ≤
      ((samplingTreePMF α h U p hp).toOuterMeasure
        {ω | ∃ A, (toDetSamplingTree (α := α) (h := h) ω).queryTree F = some A ∧
          Disjoint P A}).toReal := by
  rw [lemma_parent_to_child_joint_eq p hp P F hdisj]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have h1 : (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤ (1 - (1 - (p : ℝ) ^ F.card) ^ α) ^ h := by
    have hreach := lemma_parent_to_child_reaches_leaf (α := α) (h := h) p hp F hF
    have heq : {ω : TreeCoinIdx α h U → Bool | ((toDetSamplingTree ω).queryTree F).isSome} =
        {ω | (queryLeafPath F ω).isSome} := by
      ext ω; simp [queryTree_toDetSamplingTree_eq]
    rwa [heq, lemma_parent_to_child_reaches_leaf_eq] at hreach
  have h2 : (1 - (p : ℝ) ^ h) ^ L ≤ (1 - (p : ℝ) ^ h) ^ P.card := by
    have hph0 : 0 ≤ 1 - (p : ℝ) ^ h := by
      have : (p : ℝ) ^ h ≤ 1 := pow_le_one₀ hp0 hp1
      linarith
    have hph1 : 1 - (p : ℝ) ^ h ≤ 1 := by nlinarith [pow_nonneg hp0 h]
    exact pow_le_pow_of_le_one hph0 hph1 hP
  have h1_nonneg : 0 ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h := by
    have hpf0 : 0 ≤ 1 - (p : ℝ) ^ f := by
      have : (p : ℝ) ^ f ≤ 1 := pow_le_one₀ hp0 hp1
      linarith
    have hpf1 : 1 - (p : ℝ) ^ f ≤ 1 := by nlinarith [pow_nonneg hp0 f]
    have : (1 - (p : ℝ) ^ f) ^ α ≤ 1 := pow_le_one₀ hpf0 hpf1
    exact pow_nonneg (by linarith) h
  have h2_nonneg : 0 ≤ (1 - (p : ℝ) ^ h) ^ L := by
    have : (p : ℝ) ^ h ≤ 1 := pow_le_one₀ hp0 hp1
    exact pow_nonneg (by linarith) L
  exact mul_le_mul h1 h2 h2_nonneg (h1_nonneg.trans h1)

attribute [nolint defsWithUnderscore]
  bernoulliCoinPMF bernoulliPMF TreeNode TreeCoinIdx samplingTreePMF
  pathCoinIdx nodeRemovedSet toDetSamplingTreeAux toDetSamplingTree
  queryLeafPathAux queryLeafPath

end Papers.arxiv_2604_27966
