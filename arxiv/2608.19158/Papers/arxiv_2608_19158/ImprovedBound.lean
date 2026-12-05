module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.HittingSpread
public import Papers.arxiv_2608_19158.QuantumQuery

import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Improved `2^{-O(d^2)}` Regularity Bound with `N`-Dependence

This module formalizes Section 5 (`rsquared.tex`) of *"Quantum Speedups Require Structure or Depth"*
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- the quadratic product distribution `quadSetDist` (`D^{(□, r)}_x`, `rsquared.tex:244-255`),
- `combine_dist_exp` (`claim:combine-dist-exp`),
- `combine_dist_hit` (`prop:combine-dist-hit`),
- `most_inputs_good` (`lem:most-inputs-good`),
- `bound_var` (`lem:bound-var`),
- `rsquared_bound` (`thm:rsquared-bound`).

## Main definitions

* `Papers.arxiv_2608_19158.pmfUnion`: independent union of two subset distributions.
* `Papers.arxiv_2608_19158.quadDist`: quadratic-multiplicity product distribution over `k`
  subset distributions.
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.quadSetDist`: `D^{(□, k)}_x` for rounds
  `0, ..., k - 1`.
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.hitBadRound`: `Bad^{(r)}`.
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.spreadGoodUpTo`: `Good^{(≤ k)}`.

## Main results

* `Papers.arxiv_2608_19158.combine_dist_exp` (`claim:combine-dist-exp`).
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.combine_dist_hit` (`prop:combine-dist-hit`).
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.most_inputs_good` (`lem:most-inputs-good`).
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.bound_var` (`lem:bound-var`).
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.rsquared_bound` (`thm:rsquared-bound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_19158

/-! ### Independent Subset Unions & Quadratic Product Distributions -/

/-- Independent union `S₁ ∪ S₂` of two subset distributions `D₁, D₂` on `Fin N`. -/
noncomputable def pmfUnion {N : ℕ}
    (D₁ D₂ : PMF (Finset (Fin N))) : PMF (Finset (Fin N)) :=
  D₁.bind fun S₁ ↦ D₂.map fun S₂ ↦ S₁ ∪ S₂

/-- `k`-fold independent union of copies of a subset distribution `D`. -/
noncomputable def pmfUnionPow {N : ℕ}
    (D : PMF (Finset (Fin N))) : ℕ → PMF (Finset (Fin N))
  | 0 => PMF.pure ∅
  | k + 1 => pmfUnion D (pmfUnionPow D k)

/-- Independent union of a list of subset distributions. -/
noncomputable def pmfUnionList {N : ℕ} :
    List (PMF (Finset (Fin N))) → PMF (Finset (Fin N))
  | [] => PMF.pure ∅
  | D :: Ds => pmfUnion D (pmfUnionList Ds)

/-- Quadratic product distribution `∏_{j=0}^{k-1} (D j)^{(k - j)^2}` (`rsquared.tex:249`). -/
noncomputable def quadDist {N k : ℕ}
    (D : Fin k → PMF (Finset (Fin N))) : PMF (Finset (Fin N)) :=
  pmfUnionList (List.ofFn fun j : Fin k ↦ pmfUnionPow (D j) ((k - j.val) ^ 2))

private lemma one_sub_hitProb_eq_sum {N : ℕ} (D : PMF (Finset (Fin N)))
    (T : Finset (Fin N)) :
    1 - hitProb D T =
      ∑ S : Finset (Fin N), if (S ∩ T).Nonempty then 0 else (D S).toReal := by
  have hsum := pmf_sum_toReal_eq_one D
  rw [hitProb_eq_sum, ← hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> ring

private lemma pmfUnion_apply_toReal {N : ℕ}
    (D₁ D₂ : PMF (Finset (Fin N))) (S : Finset (Fin N)) :
    (pmfUnion D₁ D₂ S).toReal =
      ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
        if S₁ ∪ S₂ = S then (D₁ S₁).toReal * (D₂ S₂).toReal else 0 := by
  unfold pmfUnion
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun S₁ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top D₁ S₁)
      (PMF.apply_ne_top _ S)]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [ENNReal.toReal_mul, Cslib.Probability.PMF.map_apply_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
  by_cases h : S₁ ∪ S₂ = S
  · simp [h]
  · simp [h, Ne.symm h]

lemma one_sub_hitProb_pmfUnion {N : ℕ}
    (D₁ D₂ : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    1 - hitProb (pmfUnion D₁ D₂) T = (1 - hitProb D₁ T) * (1 - hitProb D₂ T) := by
  rw [one_sub_hitProb_eq_sum, one_sub_hitProb_eq_sum, one_sub_hitProb_eq_sum,
    Finset.sum_mul_sum]
  have h1 : ∀ S : Finset (Fin N),
      (if (S ∩ T).Nonempty then (0 : ℝ) else (pmfUnion D₁ D₂ S).toReal) =
      ∑ S₁ : Finset (Fin N), ∑ S₂ : Finset (Fin N),
        if S₁ ∪ S₂ = S ∧ ¬ (S ∩ T).Nonempty then (D₁ S₁).toReal * (D₂ S₂).toReal else 0 := by
    intro S
    rw [pmfUnion_apply_toReal]
    split_ifs with hST
    · simp [hST]
    · refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
      simp [hST]
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext S₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦ ?_
  rw [Finset.sum_eq_single (S₁ ∪ S₂)]
  · have hiff : ((S₁ ∪ S₂) ∩ T).Nonempty ↔ (S₁ ∩ T).Nonempty ∨ (S₂ ∩ T).Nonempty := by
      rw [Finset.union_inter_distrib_right, Finset.union_nonempty]
    by_cases h1T : (S₁ ∩ T).Nonempty <;> by_cases h2T : (S₂ ∩ T).Nonempty <;>
      simp [hiff, h1T, h2T]
  · intro S _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma hitProb_pmfUnion_le {N : ℕ}
    (D₁ D₂ : PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    hitProb (pmfUnion D₁ D₂) T ≤ hitProb D₁ T + hitProb D₂ T := by
  have h := one_sub_hitProb_pmfUnion D₁ D₂ T
  have h1 : 0 ≤ hitProb D₁ T := hitProb_nonneg D₁ T
  have h2 : 0 ≤ hitProb D₂ T := hitProb_nonneg D₂ T
  nlinarith

lemma mem_support_pmfUnion {N : ℕ}
    {D₁ D₂ : PMF (Finset (Fin N))} {S : Finset (Fin N)}
    (hS : S ∈ (pmfUnion D₁ D₂).support) :
    ∃ S₁ ∈ D₁.support, ∃ S₂ ∈ D₂.support, S = S₁ ∪ S₂ := by
  unfold pmfUnion at hS
  rw [PMF.mem_support_bind_iff] at hS
  obtain ⟨S₁, hS₁, hmap⟩ := hS
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨S₂, hS₂, hEq⟩ := hmap
  exact ⟨S₁, hS₁, S₂, hS₂, hEq.symm⟩

lemma one_sub_hitProb_pmfUnionPow {N : ℕ}
    (D : PMF (Finset (Fin N))) (k : ℕ) (T : Finset (Fin N)) :
    1 - hitProb (pmfUnionPow D k) T = (1 - hitProb D T) ^ k := by
  induction k with
  | zero =>
    have h0 : hitProb (PMF.pure (∅ : Finset (Fin N))) T = 0 := by
      rw [hitProb_eq_sum]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · simp [PMF.pure_apply, hS]
    simp [pmfUnionPow, h0]
  | succ k ih =>
    rw [pmfUnionPow, one_sub_hitProb_pmfUnion, ih, pow_succ']

lemma hitProb_pmfUnionPow_le {N : ℕ}
    (D : PMF (Finset (Fin N))) (k : ℕ) (T : Finset (Fin N)) :
    hitProb (pmfUnionPow D k) T ≤ (k : ℝ) * hitProb D T := by
  induction k with
  | zero =>
    have h0 : hitProb (PMF.pure (∅ : Finset (Fin N))) T = 0 := by
      rw [hitProb_eq_sum]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · simp [PMF.pure_apply, hS]
    simp [pmfUnionPow, h0]
  | succ k ih =>
    rw [pmfUnionPow, Nat.cast_succ, add_mul, one_mul]
    linarith [hitProb_pmfUnion_le D (pmfUnionPow D k) T]

lemma support_card_pmfUnionPow {N : ℕ}
    {D : PMF (Finset (Fin N))} {t : ℕ}
    (hD : ∀ S ∈ D.support, S.card ≤ t) (k : ℕ) :
    ∀ S ∈ (pmfUnionPow D k).support, S.card ≤ k * t := by
  induction k with
  | zero =>
    intro S hS
    simp only [pmfUnionPow, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS; simp
  | succ k ih =>
    intro S hS
    obtain ⟨S₁, hS₁, S₂, hS₂, rfl⟩ := mem_support_pmfUnion hS
    calc (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ t + k * t := Nat.add_le_add (hD S₁ hS₁) (ih S₂ hS₂)
      _ = (k + 1) * t := by ring

lemma one_sub_hitProb_pmfUnionList {N : ℕ}
    (Ds : List (PMF (Finset (Fin N)))) (T : Finset (Fin N)) :
    1 - hitProb (pmfUnionList Ds) T = (Ds.map fun D ↦ 1 - hitProb D T).prod := by
  induction Ds with
  | nil =>
    have h0 : hitProb (PMF.pure (∅ : Finset (Fin N))) T = 0 := by
      rw [hitProb_eq_sum]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · simp [PMF.pure_apply, hS]
    simp [pmfUnionList, h0]
  | cons D Ds ih =>
    simp only [pmfUnionList, List.map_cons, List.prod_cons, one_sub_hitProb_pmfUnion, ih]

lemma hitProb_pmfUnionList_le {N : ℕ}
    (Ds : List (PMF (Finset (Fin N)))) (T : Finset (Fin N)) :
    hitProb (pmfUnionList Ds) T ≤ (Ds.map fun D ↦ hitProb D T).sum := by
  induction Ds with
  | nil =>
    have h0 : hitProb (PMF.pure (∅ : Finset (Fin N))) T = 0 := by
      rw [hitProb_eq_sum]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases hS : S = ∅
      · subst hS; simp
      · simp [PMF.pure_apply, hS]
    simp [pmfUnionList, h0]
  | cons D Ds ih =>
    simp only [pmfUnionList, List.map_cons, List.sum_cons]
    linarith [hitProb_pmfUnion_le D (pmfUnionList Ds) T]

lemma support_card_pmfUnionList {N : ℕ}
    (Ds : List (PMF (Finset (Fin N)))) (bounds : List ℕ)
    (hlen : Ds.length = bounds.length)
    (hbounds : ∀ (i : ℕ) (h1 : i < Ds.length) (h2 : i < bounds.length),
      ∀ S ∈ (Ds[i]'h1).support, S.card ≤ bounds[i]'h2) :
    ∀ S ∈ (pmfUnionList Ds).support, S.card ≤ bounds.sum := by
  induction Ds generalizing bounds with
  | nil =>
    cases bounds with
    | nil =>
      intro S hS
      simp only [pmfUnionList, PMF.support_pure, Set.mem_singleton_iff] at hS
      subst hS; simp
    | cons _ _ => simp at hlen
  | cons D Ds ih =>
    cases bounds with
    | nil => simp at hlen
    | cons b bs =>
      intro S hS
      obtain ⟨S₁, hS₁, S₂, hS₂, rfl⟩ := mem_support_pmfUnion hS
      have h1 : S₁.card ≤ b := hbounds 0 (by simp) (by simp) S₁ hS₁
      have h2 : S₂.card ≤ bs.sum :=
        ih bs (by simpa using hlen)
          (fun i hi1 hi2 ↦ hbounds (i + 1) (by simpa using hi1) (by simpa using hi2)) S₂ hS₂
      calc (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ b + bs.sum := Nat.add_le_add h1 h2
        _ = (b :: bs).sum := rfl

lemma one_sub_hitProb_quadDist {N k : ℕ}
    (D : Fin k → PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    1 - hitProb (quadDist D) T =
      ∏ j : Fin k, (1 - hitProb (D j) T) ^ ((k - j.val) ^ 2) := by
  unfold quadDist
  rw [one_sub_hitProb_pmfUnionList, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact one_sub_hitProb_pmfUnionPow (D j) ((k - j.val) ^ 2) T

lemma hitProb_quadDist_le {N k : ℕ}
    (D : Fin k → PMF (Finset (Fin N))) (T : Finset (Fin N)) :
    hitProb (quadDist D) T ≤
      ∑ j : Fin k, ((k - j.val : ℝ) ^ 2) * hitProb (D j) T := by
  unfold quadDist
  refine (hitProb_pmfUnionList_le _ T).trans ?_
  rw [List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := hitProb_pmfUnionPow_le (D j) ((k - j.val) ^ 2) T
  have hcast : (((k - j.val) ^ 2 : ℕ) : ℝ) = ((k - (j.val : ℝ)) ^ 2) := by
    rw [Nat.cast_pow, Nat.cast_sub j.isLt.le]
  simpa only [Function.comp_apply, hcast] using h

lemma support_card_quadDist {N k t : ℕ}
    (D : Fin k → PMF (Finset (Fin N)))
    (hD : ∀ j, ∀ S ∈ (D j).support, S.card ≤ t) :
    ∀ S ∈ (quadDist D).support, S.card ≤ k ^ 3 * t := by
  unfold quadDist
  let bounds := List.ofFn fun j : Fin k ↦ (k - j.val) ^ 2 * t
  intro S hS
  have hle : S.card ≤ bounds.sum := by
    refine support_card_pmfUnionList _ bounds (by simp [bounds]) ?_ S hS
    intro i hi1 hi2
    simp only [List.length_ofFn] at hi1 hi2
    simp only [List.getElem_ofFn, bounds]
    exact support_card_pmfUnionPow (hD ⟨i, hi1⟩) ((k - i) ^ 2)
  have hsum : bounds.sum ≤ k ^ 3 * t := by
    rw [show bounds.sum = ∑ j : Fin k, (k - j.val) ^ 2 * t by simp [bounds, List.sum_ofFn]]
    calc ∑ j : Fin k, (k - j.val) ^ 2 * t
        ≤ ∑ _j : Fin k, k ^ 2 * t := by
          refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right t ?_
          exact Nat.pow_le_pow_left (Nat.sub_le k j.val) 2
      _ = k * (k ^ 2 * t) := by simp
      _ = k ^ 3 * t := by ring
  exact hle.trans hsum

/-- **Quadratic product distance lower bound** (`claim:combine-dist-exp`,
`rsquared.tex:244-255`):
`dist_{D^{(□, k)}}(x, y) ≥ (1/3) · min(1, (∑_{j=0}^{k-1} √(dist_{D_j}(x, y)))^2)`. -/
theorem combine_dist_exp {N k : ℕ}
    (D : Fin k → PMF (Finset (Fin N))) (x y : Fin N → Bool) :
    (1 / 3 : ℝ) * min 1 ((∑ j : Fin k, Real.sqrt (distD (D j) x y)) ^ 2) ≤
      distD (quadDist D) x y := by
  let p : Fin k → ℝ := fun j ↦ distD (D j) x y
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ distD_nonneg (D j) x y
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ distD_le_one (D j) x y
  -- Express `∏ j, (1 - p j)^((k - j)^2)` as a product over the sigma index type.
  let ι := Σ j : Fin k, Fin ((k - j.val) ^ 2)
  have hprod_eq : ∏ q : ι, (1 - p q.1) =
      ∏ j : Fin k, (1 - p j) ^ ((k - j.val) ^ 2) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  have hsum_eq : ∑ q : ι, p q.1 = ∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) * p j := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.cast_sub j.isLt.le]
  have hind := one_sub_prod_one_sub_ge (Finset.univ : Finset ι) (fun q ↦ p q.1)
    (fun q _ ↦ hp0 q.1) (fun q _ ↦ hp1 q.1)
  rw [hprod_eq, hsum_eq] at hind
  have hdist_eq : distD (quadDist D) x y = 1 - ∏ j : Fin k, (1 - p j) ^ ((k - j.val) ^ 2) := by
    have h := one_sub_hitProb_quadDist D (hammingDiff x y)
    simp only [p, distD_eq_hitProb]
    linarith
  have hquad := quadratic_weighted_sum_ge p hp0
  have hpi_le : (6 / Real.pi ^ 2 : ℝ) ≤ 1 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_one (by positivity)]
    nlinarith
  have hmin1 : (6 / Real.pi ^ 2) * min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2) ≤
      min 1 (∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) * p j) := by
    rw [le_min_iff]
    constructor
    · calc (6 / Real.pi ^ 2) * min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2)
          ≤ (6 / Real.pi ^ 2) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 := by linarith
    · calc (6 / Real.pi ^ 2) * min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2)
          ≤ (6 / Real.pi ^ 2) * (∑ j : Fin k, Real.sqrt (p j)) ^ 2 :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ ∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) * p j := hquad
  have h1e : 0 ≤ 1 - Real.exp (-1) := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hconst := one_sub_exp_neg_one_mul_six_div_pi_sq_ge
  have hmin0 : 0 ≤ min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2) :=
    le_min zero_le_one (sq_nonneg _)
  calc (1 / 3 : ℝ) * min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2)
      ≤ ((1 - Real.exp (-1)) * (6 / Real.pi ^ 2)) *
          min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2) :=
        mul_le_mul_of_nonneg_right hconst hmin0
    _ = (1 - Real.exp (-1)) *
          ((6 / Real.pi ^ 2) * min 1 ((∑ j : Fin k, Real.sqrt (p j)) ^ 2)) := by ring
    _ ≤ (1 - Real.exp (-1)) * min 1 (∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) * p j) :=
        mul_le_mul_of_nonneg_left hmin1 h1e
    _ ≤ 1 - ∏ j : Fin k, (1 - p j) ^ ((k - j.val) ^ 2) := hind
    _ = distD (quadDist D) x y := hdist_eq.symm

namespace ParallelQuantumAlg

variable {N t d : ℕ} {W : Type*} [Fintype W]

/-- Quadratic product distribution `D_x^{(□, k)}` over the first `k` rounds `0, ..., k - 1`
of `A` (`rsquared.tex:249`). -/
noncomputable def quadSetDist (A : ParallelQuantumAlg N t d W) (x : Fin N → Bool)
    (k : ℕ) (hk : k ≤ d) : PMF (Finset (Fin N)) :=
  quadDist fun j : Fin k ↦ A.roundSetDist x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- `Bad^{(r)}`: inputs `x` whose round-`r` query distribution is `(m r, γ r)`-hit
(`rsquared.tex:101`). -/
def hitBadRound (A : ParallelQuantumAlg N t d W) (m : Fin d → ℕ) (γ : Fin d → ℝ)
    (r : Fin d) (x : Fin N → Bool) : Prop :=
  IsHit (A.roundSetDist x r) (m r) (γ r)

/-- `Good^{(≤ k)}`: inputs `x` whose query distributions in all rounds `r < k` are
`(m r, γ r)`-spread (`rsquared.tex:101`). -/
def spreadGoodUpTo (A : ParallelQuantumAlg N t d W) (m : Fin d → ℕ) (γ : Fin d → ℝ)
    (k : ℕ) (x : Fin N → Bool) : Prop :=
  ∀ r : Fin d, r.val < k → IsSpread (A.roundSetDist x r) (m r) (γ r)

/-- **Spreadness of quadratic product distributions** (`prop:combine-dist-hit`,
`rsquared.tex:258-264`):
if `x ∈ Good^{(≤ k)}` (with `1 ≤ k ≤ d`), `m` is antitone on `< k`, and
`∑_{j < k} (k - j)^2 · γ_j ≤ γ_tot`, then `D_x^{(□, k)}` is `(m_{k-1}, γ_tot)`-spread. -/
theorem combine_dist_hit (A : ParallelQuantumAlg N t d W)
    (m : Fin d → ℕ) (γ : Fin d → ℝ) (k : ℕ) (hk0 : 0 < k) (hkd : k ≤ d)
    (hm_anti : ∀ j : Fin k, m ⟨k - 1, by omega⟩ ≤ m ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩)
    {γ_tot : ℝ}
    (hγ : ∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) * γ ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩ ≤ γ_tot)
    {x : Fin N → Bool} (hx : A.spreadGoodUpTo m γ k x) :
    IsSpread (A.quadSetDist x k hkd) (m ⟨k - 1, by omega⟩) γ_tot := by
  rw [isSpread_iff]
  intro T hTcard
  have hterm : ∀ j : Fin k,
      hitProb (A.roundSetDist x ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩) T <
        γ ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩ := fun j ↦
    isSpread_iff.mp (hx ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩ j.isLt) T (hTcard.trans (hm_anti j))
  have hstrict : ∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) *
        hitProb (A.roundSetDist x ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩) T <
      ∑ j : Fin k, ((k - (j.val : ℝ)) ^ 2) * γ ⟨j.val, lt_of_lt_of_le j.isLt hkd⟩ := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩) fun j _ ↦ ?_
    have hpos : (0 : ℝ) < ((k - (j.val : ℝ)) ^ 2) := by
      have : (j.val : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.isLt
      positivity
    exact mul_lt_mul_of_pos_left (hterm j) hpos
  exact (hitProb_quadDist_le _ T).trans_lt (hstrict.trans_le hγ)

/-! ### Regularity Implies Few Bad Inputs (`lem:most-inputs-good`) -/

/-- **Regularity implies few bad inputs** (`lem:most-inputs-good`, `rsquared.tex:104-115`):
for any round `r` with `1 ≤ r.val`, if `A` is `η`-regular with `η · m_r ≤ γ_r / 4` and
`∑_{j < r} (r - j)^2 · γ_j ≤ γ_r / 384`, then
`Pr[Bad^{(r)} ∩ Good^{(≤ r)}] ≤ 2 · C(N, min(N, m_r)) · exp(-(γ_r · m_{r-1}) / (1536 t r^3))`. -/
theorem most_inputs_good (A : ParallelQuantumAlg N t d W) (ht : 0 < t)
    (m : Fin d → ℕ) (γ : Fin d → ℝ) (r : Fin d) (hr : 1 ≤ r.val)
    (hm_anti : ∀ j : Fin r.val, m ⟨r.val - 1, by omega⟩ ≤ m ⟨j.val, lt_trans j.isLt r.isLt⟩)
    {η : ℝ} (hreg : A.IsRegular η)
    (hγ_pos : 0 < γ r)
    (hηm : η * (m r : ℝ) ≤ γ r / 4)
    (hγ_sum : ∑ j : Fin r.val, ((r.val - (j.val : ℝ)) ^ 2) *
      γ ⟨j.val, lt_trans j.isLt r.isLt⟩ ≤ γ r / 384) :
    unifProbPred (fun x ↦ A.hitBadRound m γ r x ∧ A.spreadGoodUpTo m γ r.val x) ≤
      (N.choose (min N (m r)) : ℝ) *
        (2 * Real.exp (-(γ r * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
          (1536 * (t : ℝ) * (r.val : ℝ) ^ 3))) := by
  classical
  -- Step 1: Every `(m r, γ r)`-hit distribution is hit by some `T` of size `min N (m r)`.
  have hcover : unifProbPred (fun x ↦ A.hitBadRound m γ r x ∧ A.spreadGoodUpTo m γ r.val x) ≤
      ∑ T ∈ Finset.powersetCard (min N (m r)) (Finset.univ : Finset (Fin N)),
        unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
          A.spreadGoodUpTo m γ r.val x) := by
    have hsub : unifProbPred (fun x ↦ A.hitBadRound m γ r x ∧ A.spreadGoodUpTo m γ r.val x) ≤
        unifProbPred (fun x ↦ ∃ T ∈ Finset.powersetCard (min N (m r)) Finset.univ,
          γ r ≤ hitProb (A.roundSetDist x r) T ∧ A.spreadGoodUpTo m γ r.val x) := by
      refine unifProbPred_mono fun x ⟨hbad, hgood⟩ ↦ ?_
      rcases le_total (m r) N with hmN | hNm
      · rw [min_eq_right hmN]
        obtain ⟨T, hTcard, hThit⟩ := (isHit_iff_card_eq hmN).mp hbad
        exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, hThit, hgood⟩
      · rw [min_eq_left hNm]
        obtain ⟨T, _, hThit⟩ := isHit_iff.mp hbad
        refine ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, Finset.card_fin N⟩,
          hThit.trans (hitProb_mono _ (Finset.subset_univ T)), hgood⟩
    exact hsub.trans (unifProbPred_exists_le _ _)
  -- Step 2: Bound each fixed `T` of size `min N (m r)`.
  have hperT : ∀ T ∈ Finset.powersetCard (min N (m r)) (Finset.univ : Finset (Fin N)),
      unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
        A.spreadGoodUpTo m γ r.val x) ≤
        2 * Real.exp (-(γ r * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
          (1536 * (t : ℝ) * (r.val : ℝ) ^ 3)) := by
    intro T hT
    have hTcard : T.card = min N (m r) := (Finset.mem_powersetCard.mp hT).2
    by_cases hγ1 : 1 < γ r
    · have hemp : unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
          A.spreadGoodUpTo m γ r.val x) = 0 := by
        rw [unifProbPred_eq_unifProb]
        have h0 : Finset.univ.filter (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
            A.spreadGoodUpTo m γ r.val x) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hge, _⟩
          linarith [hitProb_le_one (A.roundSetDist x r) T]
        rw [h0, unifProb_empty]
      rw [hemp]; positivity
    · push Not at hγ1
      -- Define `A_T = {y : hitProb (D_y^{(r)}) T ≤ γ_r / 2}` and prove `Pr[A_T] ≥ 1/2`.
      let AT : Finset (Fin N → Bool) :=
        Finset.univ.filter fun y ↦ hitProb (A.roundSetDist y r) T ≤ γ r / 2
      have hAT : (1 / 2 : ℝ) ≤ unifProb AT := by
        have hexp_le : 𝔼 y : Fin N → Bool, hitProb (A.roundSetDist y r) T ≤ γ r / 4 := by
          by_cases hT0 : T = ∅
          · subst hT0
            simp only [hitProb_empty, Finset.expect_const_zero]
            linarith
          · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
            obtain ⟨i₀, _⟩ := hTne
            have hη0 : 0 ≤ η := by
              have hpos : 0 ≤ 𝔼 y : Fin N → Bool, A.totalIndexWeight y i₀ :=
                Finset.expect_nonneg fun y _ ↦ A.totalIndexWeight_nonneg y i₀
              exact hpos.trans (hreg.le i₀)
            have h1 : ∀ y, hitProb (A.roundSetDist y r) T ≤
                ∑ i ∈ T, A.roundIndexWeight y r i := fun y ↦ by
              calc hitProb (A.roundSetDist y r) T
                  ≤ ∑ i ∈ T, hitProb (A.roundSetDist y r) {i} := hitProb_le_sum_singleton _ T
                _ = ∑ i ∈ T, marginalWeight (A.roundSetDist y r) i :=
                    Finset.sum_congr rfl fun i _ ↦ (marginalWeight_eq_hitProb_singleton _ i).symm
                _ = ∑ i ∈ T, A.roundIndexWeight y r i :=
                    Finset.sum_congr rfl fun i _ ↦ (A.roundIndexWeight_eq_marginalWeight y r i).symm
            calc 𝔼 y : Fin N → Bool, hitProb (A.roundSetDist y r) T
                ≤ 𝔼 y : Fin N → Bool, ∑ i ∈ T, A.roundIndexWeight y r i :=
                  Finset.expect_le_expect fun y _ ↦ h1 y
              _ = ∑ i ∈ T, 𝔼 y : Fin N → Bool, A.roundIndexWeight y r i :=
                  Finset.expect_sum_comm _ _ _
              _ ≤ ∑ i ∈ T, 𝔼 y : Fin N → Bool, A.totalIndexWeight y i :=
                  Finset.sum_le_sum fun i _ ↦ Finset.expect_le_expect fun y _ ↦
                    A.roundIndexWeight_le_totalIndexWeight y r i
              _ ≤ ∑ _i ∈ T, η := Finset.sum_le_sum fun i _ ↦ hreg.le i
              _ = (T.card : ℝ) * η := by simp
              _ ≤ (m r : ℝ) * η := by
                  have hle : (T.card : ℝ) ≤ (m r : ℝ) := by
                    rw [hTcard]; exact_mod_cast min_le_right N (m r)
                  exact mul_le_mul_of_nonneg_right hle hη0
              _ ≤ γ r / 4 := by linarith
        have hcomp : unifProb (Finset.univ \ AT) ≤ 1 / 2 := by
          have hmarkov : (γ r / 2) * unifProb (Finset.univ \ AT) ≤
              𝔼 y : Fin N → Bool, hitProb (A.roundSetDist y r) T := by
            rw [unifProb_eq_card_div, Finset.expect_eq_sum_div_card, mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc (γ r / 2) * ((Finset.univ \ AT).card : ℝ)
                = ∑ _y ∈ Finset.univ \ AT, (γ r / 2) := by simp [mul_comm]
              _ ≤ ∑ y ∈ Finset.univ \ AT, hitProb (A.roundSetDist y r) T := by
                  refine Finset.sum_le_sum fun y hy ↦ ?_
                  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, AT, Finset.mem_filter,
                    not_le] at hy
                  exact hy.le
              _ ≤ ∑ y : Fin N → Bool, hitProb (A.roundSetDist y r) T :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun y _ _ ↦ hitProb_nonneg _ _
          have hle : (γ r / 2) * unifProb (Finset.univ \ AT) ≤ γ r / 4 := hmarkov.trans hexp_le
          nlinarith
        have hpart : unifProb AT + unifProb (Finset.univ \ AT) = 1 := by
          rw [unifProb_eq_card_div, unifProb_eq_card_div, ← add_div, ← Nat.cast_add, add_comm,
            Finset.card_sdiff_add_card_eq_card (Finset.subset_univ AT), Finset.card_univ]
          exact div_self (by positivity)
        linarith
      -- Next: show `x ∈ Bad_T → distDSet (quadSetDist A x r.val) x AT ≥ γ_r / 192`.
      have hdist_AT : ∀ x, γ r ≤ hitProb (A.roundSetDist x r) T →
          γ r / 192 ≤ distDSet (A.quadSetDist x r.val r.isLt.le) x AT := by
        intro x hx
        have hAT_ne : AT.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, unifProb_empty] at hAT
          norm_num at hAT
        rw [le_distDSet_iff _ _ hAT_ne]
        intro y hy
        have hy_le : hitProb (A.roundSetDist y r) T ≤ γ r / 2 := (Finset.mem_filter.mp hy).2
        have htest_eq : ∀ z, (∑ S : Finset (Fin N),
            if decide ((S ∩ T).Nonempty) then A.roundSetWeight z r S else 0) =
            hitProb (A.roundSetDist z r) T := fun z ↦ by
          rw [hitProb_eq_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          simp [A.roundSetDist_toReal z r S]
        have hprog := (A.quantum_model_progress_test x y r (fun S ↦ decide ((S ∩ T).Nonempty))
          hγ_pos.le (by rw [htest_eq x]; exact hx) (by rw [htest_eq y]; exact hy_le)).1
        have hsq : γ r / 64 ≤
            (∑ j : Fin r.val,
              Real.sqrt (distD (A.roundSetDist x ⟨j.val, lt_trans j.isLt r.isLt⟩) x y)) ^ 2 := by
          have h1 : ((1 / 8 : ℝ) * Real.sqrt (γ r)) ^ 2 ≤
              (∑ j : Fin r.val,
                Real.sqrt (distD (A.roundSetDist x ⟨j.val, lt_trans j.isLt r.isLt⟩) x y)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (γ r)]
          have h2 : ((1 / 8 : ℝ) * Real.sqrt (γ r)) ^ 2 = γ r / 64 := by
            rw [mul_pow, Real.sq_sqrt hγ_pos.le]; ring
          linarith
        have hcomb := combine_dist_exp
          (fun j : Fin r.val ↦ A.roundSetDist x ⟨j.val, lt_trans j.isLt r.isLt⟩) x y
        have hmin : γ r / 64 ≤ min 1
            ((∑ j : Fin r.val,
              Real.sqrt (distD (A.roundSetDist x ⟨j.val, lt_trans j.isLt r.isLt⟩) x y)) ^ 2) :=
          le_min (by linarith) hsq
        calc γ r / 192 = (1 / 3 : ℝ) * (γ r / 64) := by ring
          _ ≤ (1 / 3 : ℝ) * min 1
                ((∑ j : Fin r.val,
                  Real.sqrt (distD (A.roundSetDist x ⟨j.val, lt_trans j.isLt r.isLt⟩) x y)) ^ 2) :=
              mul_le_mul_of_nonneg_left hmin (by positivity)
          _ ≤ distD (A.quadSetDist x r.val r.isLt.le) x y := hcomb
      -- Apply `dist_to_hit` (`lem:dist-to-hit`).
      have htr3_pos : (0 : ℝ) < (r.val : ℝ) ^ 3 * (t : ℝ) := by
        have hrpos : (0 : ℝ) < (r.val : ℝ) := Nat.cast_pos.mpr hr
        have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
        positivity
      have hsupp : ∀ x, ∀ S ∈ (A.quadSetDist x r.val r.isLt.le).support,
          (S.card : ℝ) ≤ (r.val : ℝ) ^ 3 * (t : ℝ) := fun x S hS ↦ by
        have hcard := support_card_quadDist
          (fun j : Fin r.val ↦ A.roundSetDist x ⟨j.val, lt_trans j.isLt r.isLt⟩)
          (fun j S' hS' ↦ A.roundSetDist_support_card_le_nat x _ S' hS') S hS
        exact_mod_cast hcard
      have hdth := dist_to_hit AT (fun x ↦ A.quadSetDist x r.val r.isLt.le)
        htr3_pos hsupp (m ⟨r.val - 1, by omega⟩)
        (by positivity : (0 : ℝ) < γ r / 384) (by linarith : γ r / 384 < γ r / 192)
      have hsub : unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
            A.spreadGoodUpTo m γ r.val x) ≤
          unifProbPred (fun x ↦ γ r / 192 ≤ distDSet (A.quadSetDist x r.val r.isLt.le) x AT ∧
            IsSpread (A.quadSetDist x r.val r.isLt.le) (m ⟨r.val - 1, by omega⟩) (γ r / 384)) :=
        unifProbPred_mono fun x ⟨hx, hgood⟩ ↦
          ⟨hdist_AT x hx, A.combine_dist_hit m γ r.val hr r.isLt.le hm_anti hγ_sum hgood⟩
      have hprod : (1 / 2 : ℝ) * unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
            A.spreadGoodUpTo m γ r.val x) ≤
          Real.exp (-((γ r / 192 - γ r / 384) ^ 2 * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
            (4 * (γ r / 384) * ((r.val : ℝ) ^ 3 * (t : ℝ)))) := by
        calc (1 / 2 : ℝ) * unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
                A.spreadGoodUpTo m γ r.val x)
            ≤ unifProb AT * unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
                A.spreadGoodUpTo m γ r.val x) :=
              mul_le_mul_of_nonneg_right hAT (unifProbPred_nonneg _)
          _ ≤ unifProb AT * unifProbPred (fun x ↦
                γ r / 192 ≤ distDSet (A.quadSetDist x r.val r.isLt.le) x AT ∧
                IsSpread (A.quadSetDist x r.val r.isLt.le) (m ⟨r.val - 1, by omega⟩) (γ r / 384)) :=
              mul_le_mul_of_nonneg_left hsub (unifProb_nonneg AT)
          _ ≤ Real.exp (-((γ r / 192 - γ r / 384) ^ 2 * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
                (4 * (γ r / 384) * ((r.val : ℝ) ^ 3 * (t : ℝ)))) := hdth
      have hexp_eq : -((γ r / 192 - γ r / 384) ^ 2 * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
            (4 * (γ r / 384) * ((r.val : ℝ) ^ 3 * (t : ℝ))) =
          -(γ r * (m ⟨r.val - 1, by omega⟩ : ℝ)) / (1536 * (t : ℝ) * (r.val : ℝ) ^ 3) := by
        have hrne : (r.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have htne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hγ_pos.ne', hrne, htne]
        ring
      rw [hexp_eq] at hprod
      linarith
  calc unifProbPred (fun x ↦ A.hitBadRound m γ r x ∧ A.spreadGoodUpTo m γ r.val x)
      ≤ ∑ T ∈ Finset.powersetCard (min N (m r)) (Finset.univ : Finset (Fin N)),
          unifProbPred (fun x ↦ γ r ≤ hitProb (A.roundSetDist x r) T ∧
            A.spreadGoodUpTo m γ r.val x) := hcover
    _ ≤ ∑ _T ∈ Finset.powersetCard (min N (m r)) (Finset.univ : Finset (Fin N)),
          (2 * Real.exp (-(γ r * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
            (1536 * (t : ℝ) * (r.val : ℝ) ^ 3))) := Finset.sum_le_sum hperT
    _ = (N.choose (min N (m r)) : ℝ) *
          (2 * Real.exp (-(γ r * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
            (1536 * (t : ℝ) * (r.val : ℝ) ^ 3))) := by
        simp [Finset.card_powersetCard]

/-- Exact `C(N, m_r)` form of `lem:most-inputs-good` when `m r ≤ N`. -/
theorem most_inputs_good_of_le (A : ParallelQuantumAlg N t d W) (ht : 0 < t)
    (m : Fin d → ℕ) (γ : Fin d → ℝ) (r : Fin d) (hr : 1 ≤ r.val) (hmN : m r ≤ N)
    (hm_anti : ∀ j : Fin r.val, m ⟨r.val - 1, by omega⟩ ≤ m ⟨j.val, lt_trans j.isLt r.isLt⟩)
    {η : ℝ} (hreg : A.IsRegular η)
    (hγ_pos : 0 < γ r)
    (hηm : η * (m r : ℝ) ≤ γ r / 4)
    (hγ_sum : ∑ j : Fin r.val, ((r.val - (j.val : ℝ)) ^ 2) *
      γ ⟨j.val, lt_trans j.isLt r.isLt⟩ ≤ γ r / 384) :
    unifProbPred (fun x ↦ A.hitBadRound m γ r x ∧ A.spreadGoodUpTo m γ r.val x) ≤
      (N.choose (m r) : ℝ) *
        (2 * Real.exp (-(γ r * (m ⟨r.val - 1, by omega⟩ : ℝ)) /
          (1536 * (t : ℝ) * (r.val : ℝ) ^ 3))) := by
  have h := A.most_inputs_good ht m γ r hr hm_anti hreg hγ_pos hηm hγ_sum
  rwa [min_eq_right hmN] at h

/-! ### Good Inputs Are Biased (`lem:bound-var`) -/

/-- **Good inputs are biased** (`lem:bound-var`, `rsquared.tex:119-130`):
if `∑_{r=0}^{d-1} (d - r)^2 · γ_r ≤ 1 / 600` and `m` is antitone on `< d`, then
`Pr[Acc] · Pr[Rej ∩ Good^{(≤ d)}] ≤ exp(-m_{d-1} / (2400 t d^3))`. -/
theorem bound_var (A : ParallelQuantumAlg N t d W) (hd : 0 < d) (ht : 0 < t)
    (m : Fin d → ℕ) (γ : Fin d → ℝ)
    (hm_anti : ∀ j : Fin d, m ⟨d - 1, by omega⟩ ≤ m j)
    (hγ_sum : ∑ j : Fin d, ((d - (j.val : ℝ)) ^ 2) * γ j ≤ 1 / 600) :
    unifProb (accSet A.acceptProb) *
        unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.spreadGoodUpTo m γ d x) ≤
      Real.exp (-((m ⟨d - 1, by omega⟩ : ℝ)) / (2400 * (t : ℝ) * (d : ℝ) ^ 3)) := by
  have hdist_acc : ∀ x ∈ rejSet A.acceptProb, (accSet A.acceptProb).Nonempty →
      (1 / 300 : ℝ) ≤ distDSet (A.quadSetDist x d le_rfl) x (accSet A.acceptProb) := by
    intro x hx hne
    rw [le_distDSet_iff _ _ hne]
    intro y hy
    have hx_le : A.acceptProb x ≤ 1 / 3 := mem_rejSet.mp hx
    have hy_ge : 2 / 3 ≤ A.acceptProb y := mem_accSet.mp hy
    have hsqrt_gap : (1 / 5 : ℝ) ≤
        Real.sqrt (A.acceptProb y) - Real.sqrt (A.acceptProb x) := by
      have h1 : Real.sqrt (2 / 3 : ℝ) ≤ Real.sqrt (A.acceptProb y) := Real.sqrt_le_sqrt hy_ge
      have h2 : Real.sqrt (A.acceptProb x) ≤ Real.sqrt (1 / 3 : ℝ) := Real.sqrt_le_sqrt hx_le
      have hnum : (1 / 5 : ℝ) + Real.sqrt (1 / 3 : ℝ) ≤ Real.sqrt (2 / 3 : ℝ) := by
        have hsq : ((1 / 5 : ℝ) + Real.sqrt (1 / 3 : ℝ)) ^ 2 ≤ 2 / 3 := by
          have hrt : Real.sqrt (1 / 3 : ℝ) ≤ 11 / 15 := by
            have : (1 / 3 : ℝ) ≤ (11 / 15 : ℝ) ^ 2 := by norm_num
            exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
          have hsq3 : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
          nlinarith
        exact (Real.le_sqrt (by positivity) (by norm_num)).mpr hsq
      linarith
    have hdist := (A.quantum_model_distinguish x y).1
    have hsum_ge : (1 / 10 : ℝ) ≤
        ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y) := by
      have hsum0 : 0 ≤ ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have hsq : (1 / 5 : ℝ) ^ 2 ≤
          (2 * ∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2 := by
        have h1 : (1 / 5 : ℝ) ^ 2 ≤
            (Real.sqrt (A.acceptProb x) - Real.sqrt (A.acceptProb y)) ^ 2 := by
          nlinarith
        exact h1.trans hdist
      nlinarith
    have hsq_ge : (1 / 100 : ℝ) ≤
        (∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2 := by
      nlinarith
    have hcomb := combine_dist_exp (fun r : Fin d ↦ A.roundSetDist x r) x y
    have hmin : (1 / 100 : ℝ) ≤
        min 1 ((∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2) :=
      le_min (by norm_num) hsq_ge
    calc (1 / 300 : ℝ) = (1 / 3 : ℝ) * (1 / 100 : ℝ) := by norm_num
      _ ≤ (1 / 3 : ℝ) * min 1
            ((∑ r : Fin d, Real.sqrt (distD (A.roundSetDist x r) x y)) ^ 2) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
      _ ≤ distD (A.quadSetDist x d le_rfl) x y := hcomb
  by_cases hne : (accSet A.acceptProb).Nonempty
  · have htd3_pos : (0 : ℝ) < (d : ℝ) ^ 3 * (t : ℝ) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      positivity
    have hsupp : ∀ x, ∀ S ∈ (A.quadSetDist x d le_rfl).support,
        (S.card : ℝ) ≤ (d : ℝ) ^ 3 * (t : ℝ) := fun x S hS ↦ by
      have hcard := support_card_quadDist (fun r : Fin d ↦ A.roundSetDist x r)
        (fun r S' hS' ↦ A.roundSetDist_support_card_le_nat x r S' hS') S hS
      exact_mod_cast hcard
    have hdth := dist_to_hit (accSet A.acceptProb) (fun x ↦ A.quadSetDist x d le_rfl)
      htd3_pos hsupp (m ⟨d - 1, by omega⟩)
      (by norm_num : (0 : ℝ) < 1 / 600) (by norm_num : (1 / 600 : ℝ) < 1 / 300)
    have hsub : unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.spreadGoodUpTo m γ d x) ≤
        unifProbPred (fun x ↦ (1 / 300 : ℝ) ≤
          distDSet (A.quadSetDist x d le_rfl) x (accSet A.acceptProb) ∧
          IsSpread (A.quadSetDist x d le_rfl) (m ⟨d - 1, by omega⟩) (1 / 600)) :=
      unifProbPred_mono fun x ⟨hrej, hgood⟩ ↦
        ⟨hdist_acc x hrej hne, A.combine_dist_hit m γ d hd le_rfl hm_anti hγ_sum hgood⟩
    have hexp : -(((1 / 300 : ℝ) - 1 / 600) ^ 2 * (m ⟨d - 1, by omega⟩ : ℝ)) /
          (4 * (1 / 600 : ℝ) * ((d : ℝ) ^ 3 * (t : ℝ))) =
        -((m ⟨d - 1, by omega⟩ : ℝ)) / (2400 * (t : ℝ) * (d : ℝ) ^ 3) := by
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hdne, htne]
      ring
    calc unifProb (accSet A.acceptProb) *
            unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.spreadGoodUpTo m γ d x)
        ≤ unifProb (accSet A.acceptProb) *
            unifProbPred (fun x ↦ (1 / 300 : ℝ) ≤
              distDSet (A.quadSetDist x d le_rfl) x (accSet A.acceptProb) ∧
              IsSpread (A.quadSetDist x d le_rfl) (m ⟨d - 1, by omega⟩) (1 / 600)) :=
          mul_le_mul_of_nonneg_left hsub (unifProb_nonneg _)
      _ ≤ Real.exp (-(((1 / 300 : ℝ) - 1 / 600) ^ 2 * (m ⟨d - 1, by omega⟩ : ℝ)) /
            (4 * (1 / 600 : ℝ) * ((d : ℝ) ^ 3 * (t : ℝ)))) := hdth
      _ = Real.exp (-((m ⟨d - 1, by omega⟩ : ℝ)) / (2400 * (t : ℝ) * (d : ℝ) ^ 3)) := by
          rw [hexp]
  · have h0 : unifProb (accSet A.acceptProb) = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, unifProb_empty]
    rw [h0, zero_mul]
    exact (Real.exp_pos _).le

/-! ### Putting Things Together (`thm:rsquared-bound`) -/

private lemma nat_sq_le_four_mul_two_pow (k : ℕ) : (k : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hlin : 2 * (k : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ k := by
      clear ih
      induction k with
      | zero => norm_num
      | succ j ihj =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        rw [Nat.cast_succ, pow_succ]
        linarith
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    nlinarith

private lemma sum_sq_div_8192_pow_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 / (8192 : ℝ) ^ k ≤ 1 / 600 := by
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (k : ℝ) ^ 2 / (8192 : ℝ) ^ k ≤ 4 * ((1 / 4096 : ℝ) ^ k) := fun k _ ↦ by
    have h1 := nat_sq_le_four_mul_two_pow k
    have h2 : (2 : ℝ) ^ k / (8192 : ℝ) ^ k = (1 / 4096 : ℝ) ^ k := by
      rw [← div_pow]; norm_num
    calc (k : ℝ) ^ 2 / (8192 : ℝ) ^ k
        ≤ (4 * (2 : ℝ) ^ k) / (8192 : ℝ) ^ k :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 4 * ((2 : ℝ) ^ k / (8192 : ℝ) ^ k) := by ring
      _ = 4 * (1 / 4096 : ℝ) ^ k := by rw [h2]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 4096 : ℝ) ^ k ≤ 4096 / 4095 := fun m ↦ by
    rw [geom_sum_eq (by norm_num : (1 / 4096 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 4096 : ℝ) ^ m := by positivity
    have hrew : ((1 / 4096 : ℝ) ^ m - 1) / (1 / 4096 - 1) =
        (1 - (1 / 4096 : ℝ) ^ m) * (4096 / 4095) := by ring
    rw [hrew]
    nlinarith
  calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 / (8192 : ℝ) ^ k
      ≤ ∑ k ∈ Finset.Icc 1 n, 4 * (1 / 4096 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ = 4 * ∑ k ∈ Finset.Icc 1 n, (1 / 4096 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ = 4 * ((1 / 4096 : ℝ) * ∑ k ∈ Finset.range n, (1 / 4096 : ℝ) ^ k) := by
        congr 1
        rw [Finset.mul_sum]
        have hbij : ∑ k ∈ Finset.Icc 1 n, (1 / 4096 : ℝ) ^ k =
            ∑ k ∈ Finset.range n, (1 / 4096 : ℝ) ^ (k + 1) := by
          refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
            dsimp only at hab
            omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
          · intro k hk
            rw [Finset.mem_Icc] at hk
            have : k - 1 + 1 = k := by omega
            simp [this]
        rw [hbij]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    _ ≤ 4 * ((1 / 4096 : ℝ) * (4096 / 4095)) := by
        have := hgeom n
        nlinarith
    _ ≤ 1 / 600 := by norm_num

private lemma nat_le_two_pow (d : ℕ) : (d : ℝ) ≤ (2 : ℝ) ^ d := by
  exact_mod_cast (Nat.lt_two_pow_self (n := d)).le

private lemma six_mul_nat_le_eight_pow {d : ℕ} (hd : 1 ≤ d) :
    6 * (d : ℝ) ≤ (2 : ℝ) ^ (3 * d) := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hih := ih hk1
      have hpow : (2 : ℝ) ^ (3 * (k + 1)) = 8 * (2 : ℝ) ^ (3 * k) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]; ring
      rw [hpow, Nat.cast_succ]
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith

private lemma choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)

private lemma rsquared_param_bound {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    {L_N L_δ L_0 : ℝ} (hLN1 : 1 ≤ L_N) (hLδ1 : 1 ≤ L_δ) (hL01 : 1 ≤ L_0)
    (hLδ_le : L_δ ≤ 6 * (d : ℝ) * L_0) :
    let M₀ : ℕ := Nat.ceil (2400 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ)
    let F : ℕ := Nat.ceil (3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d)
    4 * ((M₀ : ℝ) * (F : ℝ) ^ (d - 1)) * (8192 : ℝ) ^ d ≤
      (2 : ℝ) ^ (33 * d ^ 2) * ((t : ℝ) * L_N) ^ d * L_0 := by
  intro M₀ F
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hM0_le : (M₀ : ℝ) ≤ 2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ := by
    have h1 : (M₀ : ℝ) < 2400 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_δ := by
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
      have htd : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le ht1 hd3
      exact one_le_mul_of_one_le_of_one_le htd hLδ1
    linarith
  have hF_le : (F : ℝ) ≤ 3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d := by
    have h1 : (F : ℝ) < 3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d := by
      have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
      have h8 : (1 : ℝ) ≤ (8192 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have htd : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le ht1 hd3
      have htdL : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_N :=
        one_le_mul_of_one_le_of_one_le htd hLN1
      exact one_le_mul_of_one_le_of_one_le htdL h8
    linarith
  have hF_pow : (F : ℝ) ^ (d - 1) ≤
      (3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) ^ (d - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg F) hF_le (d - 1)
  have h1 : 4 * ((M₀ : ℝ) * (F : ℝ) ^ (d - 1)) * (8192 : ℝ) ^ d ≤
      4 * (2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ) *
        (3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) ^ (d - 1) * (8192 : ℝ) ^ d := by
    have hmul1 : (M₀ : ℝ) * (F : ℝ) ^ (d - 1) ≤
        (2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ) *
          (3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) ^ (d - 1) :=
      mul_le_mul hM0_le hF_pow (by positivity) (by positivity)
    have hmul2 : 4 * ((M₀ : ℝ) * (F : ℝ) ^ (d - 1)) ≤
        4 * (2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ) *
          (3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) ^ (d - 1) := by
      have := mul_le_mul_of_nonneg_left hmul1 (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    exact mul_le_mul_of_nonneg_right hmul2 (by positivity)
  have h2401 : (2401 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have h3073 : (3073 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have h8192 : (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
  have h6d : 6 * (d : ℝ) ≤ (2 : ℝ) ^ (3 * d) := six_mul_nat_le_eight_pow hd
  have hd_pow : (d : ℝ) ^ (3 * d) ≤ (2 : ℝ) ^ (3 * d ^ 2) := by
    calc (d : ℝ) ^ (3 * d) ≤ ((2 : ℝ) ^ d) ^ (3 * d) :=
          pow_le_pow_left₀ hd_pos.le (nat_le_two_pow d) (3 * d)
      _ = (2 : ℝ) ^ (3 * d ^ 2) := by rw [← pow_mul]; congr 1; ring
  have h_pow_combine :
      ((t : ℝ) * (d : ℝ) ^ 3) * ((t : ℝ) * (d : ℝ) ^ 3 * L_N) ^ (d - 1) ≤
        ((t : ℝ) * L_N) ^ d * (d : ℝ) ^ (3 * d) := by
    rw [mul_pow, mul_pow]
    have htd_eq : (t : ℝ) * (t : ℝ) ^ (d - 1) = (t : ℝ) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hd3_eq : (d : ℝ) ^ 3 * ((d : ℝ) ^ 3) ^ (d - 1) = (d : ℝ) ^ (3 * d) := by
      rw [← pow_succ', Nat.sub_add_cancel hd, ← pow_mul]
    have hLN_le : L_N ^ (d - 1) ≤ L_N ^ d := pow_le_pow_right₀ hLN1 (Nat.sub_le d 1)
    have hrew : ((t : ℝ) * (d : ℝ) ^ 3) *
        ((t : ℝ) ^ (d - 1) * ((d : ℝ) ^ 3) ^ (d - 1) * L_N ^ (d - 1)) =
        (t : ℝ) ^ d * L_N ^ (d - 1) * (d : ℝ) ^ (3 * d) := by
      calc ((t : ℝ) * (d : ℝ) ^ 3) *
              ((t : ℝ) ^ (d - 1) * ((d : ℝ) ^ 3) ^ (d - 1) * L_N ^ (d - 1))
          = ((t : ℝ) * (t : ℝ) ^ (d - 1)) * L_N ^ (d - 1) *
              ((d : ℝ) ^ 3 * ((d : ℝ) ^ 3) ^ (d - 1)) := by ring
        _ = (t : ℝ) ^ d * L_N ^ (d - 1) * (d : ℝ) ^ (3 * d) := by rw [htd_eq, hd3_eq]
    rw [hrew, mul_pow]
    have hmul : (t : ℝ) ^ d * L_N ^ (d - 1) ≤ (t : ℝ) ^ d * L_N ^ d :=
      mul_le_mul_of_nonneg_left hLN_le (by positivity)
    exact mul_le_mul_of_nonneg_right hmul (by positivity)
  have hstep2 : 4 * (2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ) *
        (3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) ^ (d - 1) * (8192 : ℝ) ^ d ≤
      (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d) *
        (((t : ℝ) * L_N) ^ d * (d : ℝ) ^ (3 * d)) * L_0 := by
    have hexp_split :
        (3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) ^ (d - 1) =
        (3073 : ℝ) ^ (d - 1) * ((t : ℝ) * (d : ℝ) ^ 3 * L_N) ^ (d - 1) *
          ((8192 : ℝ) ^ d) ^ (d - 1) := by
      rw [mul_pow, show (3073 : ℝ) * (t : ℝ) * (d : ℝ) ^ 3 * L_N =
          3073 * ((t : ℝ) * (d : ℝ) ^ 3 * L_N) by ring, mul_pow]
    rw [hexp_split]
    have hA : 4 * (2401 : ℝ) * (3073 : ℝ) ^ (d - 1) * ((8192 : ℝ) ^ d) ^ (d - 1) *
        (8192 : ℝ) ^ d * (6 * (d : ℝ)) ≤
        (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d) := by
      have h3073p : (3073 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (12 * (d - 1)) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h3073 (d - 1)
      have h8p1 : ((8192 : ℝ) ^ d) ^ (d - 1) = (2 : ℝ) ^ (13 * d * (d - 1)) := by
        rw [h8192, ← pow_mul, ← pow_mul, mul_assoc]
      have h8p2 : (8192 : ℝ) ^ d = (2 : ℝ) ^ (13 * d) := by
        rw [h8192, ← pow_mul]
      rw [h8p1, h8p2]
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      have hpow_add : (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d) =
          (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ (12 * (d - 1)) *
          (2 : ℝ) ^ (13 * d * (d - 1)) * (2 : ℝ) ^ (13 * d) * (2 : ℝ) ^ (3 * d) := by
        simp only [pow_add]
      rw [hpow_add, ← h4eq]
      gcongr
    calc 4 * (2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ) *
          ((3073 : ℝ) ^ (d - 1) * ((t : ℝ) * (d : ℝ) ^ 3 * L_N) ^ (d - 1) *
            ((8192 : ℝ) ^ d) ^ (d - 1)) * (8192 : ℝ) ^ d
        ≤ 4 * (2401 * (t : ℝ) * (d : ℝ) ^ 3 * (6 * (d : ℝ) * L_0)) *
          ((3073 : ℝ) ^ (d - 1) * ((t : ℝ) * (d : ℝ) ^ 3 * L_N) ^ (d - 1) *
            ((8192 : ℝ) ^ d) ^ (d - 1)) * (8192 : ℝ) ^ d := by
          gcongr
      _ = (4 * (2401 : ℝ) * (3073 : ℝ) ^ (d - 1) * ((8192 : ℝ) ^ d) ^ (d - 1) *
            (8192 : ℝ) ^ d * (6 * (d : ℝ))) *
          (((t : ℝ) * (d : ℝ) ^ 3) * ((t : ℝ) * (d : ℝ) ^ 3 * L_N) ^ (d - 1)) * L_0 := by
          ring
      _ ≤ (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d) *
          (((t : ℝ) * L_N) ^ d * (d : ℝ) ^ (3 * d)) * L_0 := by
          gcongr
  have hexp_nat : 2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d + 3 * d ^ 2 ≤
      33 * d ^ 2 := by
    have h1 : 12 * (d - 1) + 12 = 12 * d := by omega
    have h2 : 13 * d * (d - 1) + 13 * d = 13 * d ^ 2 := by
      cases d with
      | zero => omega
      | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
    have h3 : 2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d + 3 * d ^ 2 =
        16 * d ^ 2 + 15 * d + 2 := by linarith
    have h4 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
    have h5 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
    omega
  have hpow_le :
      (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d + 3 * d ^ 2) ≤
        (2 : ℝ) ^ (33 * d ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp_nat
  calc 4 * ((M₀ : ℝ) * (F : ℝ) ^ (d - 1)) * (8192 : ℝ) ^ d
      ≤ (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d) *
          (((t : ℝ) * L_N) ^ d * (d : ℝ) ^ (3 * d)) * L_0 := h1.trans hstep2
    _ ≤ (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d) *
          (((t : ℝ) * L_N) ^ d * (2 : ℝ) ^ (3 * d ^ 2)) * L_0 := by
        gcongr
    _ = (2 : ℝ) ^ (2 + 12 + 12 * (d - 1) + 13 * d * (d - 1) + 13 * d + 3 * d + 3 * d ^ 2) *
          ((t : ℝ) * L_N) ^ d * L_0 := by
        rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ (33 * d ^ 2) * ((t : ℝ) * L_N) ^ d * L_0 := by
        gcongr

/-- **Improved `2^{-O(d^2)}` bound with `N`-dependence** (`thm:rsquared-bound`,
`rsquared.tex:7-12`):
if a `t`-parallel `d`-round quantum query algorithm `A` (`d, t ≥ 1`) is `η`-regular with
`η ≤ 2^{-33 d^2} · (t · max(1, ln N))^{-d} · (max(1, ln(1/δ)))^{-1}`,
then `min(Pr[Acc_f], Pr[Rej_f]) ≤ δ`. -/
theorem rsquared_bound (A : ParallelQuantumAlg N t d W)
    (hd : 0 < d) (ht : 0 < t) {δ : ℝ} (hδ0 : 0 < δ)
    {η : ℝ}
    (hη : η ≤ (2 : ℝ) ^ (-(33 * (d : ℤ) ^ 2)) *
      ((t : ℝ) * max 1 (Real.log (N : ℝ))) ^ (-(d : ℤ)) *
      (max 1 (Real.log (1 / δ)))⁻¹)
    (hreg : A.IsRegular η) :
    min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb)) ≤ δ := by
  by_cases hN0 : N = 0
  · subst hN0
    let x0 : Fin 0 → Bool := Fin.elim0
    by_cases hacc : x0 ∈ accSet A.acceptProb
    · have hrej : rejSet A.acceptProb = ∅ := by
        ext y
        have hy : y = x0 := Subsingleton.elim y x0
        subst hy
        simp only [Finset.notMem_empty, iff_false]
        intro hmem
        have h1 := mem_accSet.mp hacc
        have h2 := mem_rejSet.mp hmem
        linarith
      rw [hrej, unifProb_empty]
      exact (min_le_right _ _).trans hδ0.le
    · have hacc_empty : accSet A.acceptProb = ∅ := by
        ext y
        have hy : y = x0 := Subsingleton.elim y x0
        subst hy
        simpa using hacc
      rw [hacc_empty, unifProb_empty]
      exact (min_le_left _ _).trans hδ0.le
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    set L_N := max 1 (Real.log (N : ℝ))
    set L_δ := max 1 (Real.log (4 * (d : ℝ) / δ ^ 2))
    set L_0 := max 1 (Real.log (1 / δ))
    have hLN1 : 1 ≤ L_N := le_max_left _ _
    have hLδ1 : 1 ≤ L_δ := le_max_left _ _
    have hL01 : 1 ≤ L_0 := le_max_left _ _
    -- Parameters `γ r = 8192^{-(d - r)}` and `m r = M₀ * F^{d - 1 - r}`.
    let γ : Fin d → ℝ := fun r ↦ (8192 : ℝ) ^ (-(d - r.val : ℤ))
    let M₀ : ℕ := Nat.ceil (2400 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ)
    let F : ℕ := Nat.ceil (3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d)
    let m : Fin d → ℕ := fun r ↦ M₀ * F ^ (d - 1 - r.val)
    have hγ_pos : ∀ r : Fin d, 0 < γ r := fun r ↦ zpow_pos (by norm_num) _
    have hM0_ge : 2400 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ ≤ (M₀ : ℝ) := Nat.le_ceil _
    have hM0_le : (M₀ : ℝ) ≤ 2401 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ := by
      have h1 : (M₀ : ℝ) < 2400 * (t : ℝ) * (d : ℝ) ^ 3 * L_δ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_δ := by
        have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
        have htd : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le ht1 hd3
        exact one_le_mul_of_one_le_of_one_le htd hLδ1
      linarith
    have hF_ge : 3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d ≤ (F : ℝ) := Nat.le_ceil _
    have hF_le : (F : ℝ) ≤ 3073 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d := by
      have h1 : (F : ℝ) < 3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d := by
        have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
        have h8 : (1 : ℝ) ≤ (8192 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have htd : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le ht1 hd3
        have htdL : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_N :=
          one_le_mul_of_one_le_of_one_le htd hLN1
        exact one_le_mul_of_one_le_of_one_le htdL h8
      linarith
    have hF_pos : 1 ≤ F := by
      have : (1 : ℝ) < (F : ℝ) := by
        have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
        have h8 : (1 : ℝ) ≤ (8192 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have htd : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le ht1 hd3
        have htdL : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_N :=
          one_le_mul_of_one_le_of_one_le htd hLN1
        have hprod1 : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d :=
          one_le_mul_of_one_le_of_one_le htdL h8
        linarith [hF_ge]
      exact_mod_cast this.le
    have hm_anti : ∀ j k : Fin d, j.val ≤ k.val → m k ≤ m j := fun j k hjk ↦
      Nat.mul_le_mul_left M₀ (Nat.pow_le_pow_right hF_pos (by omega))
    -- Verify `L_δ ≤ 6 * d * L_0`.
    have hLδ_le : L_δ ≤ 6 * (d : ℝ) * L_0 := by
      refine max_le (by nlinarith) ?_
      have hsplit : Real.log (4 * (d : ℝ) / δ ^ 2) =
          Real.log (4 * (d : ℝ)) + 2 * Real.log (1 / δ) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
          Real.log_div one_ne_zero hδ0.ne', Real.log_one]
        ring
      have hlog4d : Real.log (4 * (d : ℝ)) ≤ 4 * (d : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
      have hlogδ : Real.log (1 / δ) ≤ L_0 := le_max_right _ _
      rw [hsplit]
      nlinarith
    -- Verify `η * m r ≤ γ r / 4` for all `r : Fin d` (via `r = 0`).
    have hη_bound : η ≤ γ ⟨0, hd⟩ / (4 * (m ⟨0, hd⟩ : ℝ)) := by
      have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := by positivity
      have hF_pos_r : (0 : ℝ) < (F : ℝ) := by positivity
      have hm0_pos : (0 : ℝ) < (m ⟨0, hd⟩ : ℝ) := by
        simp only [m, Nat.cast_mul, Nat.cast_pow]; positivity
      have hprod_le : 4 * (m ⟨0, hd⟩ : ℝ) / γ ⟨0, hd⟩ ≤
          (2 : ℝ) ^ (33 * d ^ 2) * ((t : ℝ) * L_N) ^ d * L_0 := by
        have hγ0 : γ ⟨0, hd⟩ = ((8192 : ℝ) ^ d)⁻¹ := by
          simp [γ, zpow_neg, zpow_natCast]
        rw [hγ0, div_inv_eq_mul]
        have hm0_eq : (m ⟨0, hd⟩ : ℝ) = (M₀ : ℝ) * (F : ℝ) ^ (d - 1) := by
          simp [m]
        rw [hm0_eq]
        exact rsquared_param_bound hd ht hLN1 hLδ1 hL01 hLδ_le
      have hrhs_eq : (2 : ℝ) ^ (-(33 * (d : ℤ) ^ 2)) * ((t : ℝ) * L_N) ^ (-(d : ℤ)) * L_0⁻¹ =
          ((2 : ℝ) ^ (33 * d ^ 2) * ((t : ℝ) * L_N) ^ d * L_0)⁻¹ := by
        rw [zpow_neg, zpow_neg, mul_inv, mul_inv, zpow_natCast]
        congr 2
      have hinv : ((2 : ℝ) ^ (33 * d ^ 2) * ((t : ℝ) * L_N) ^ d * L_0)⁻¹ ≤
          γ ⟨0, hd⟩ / (4 * (m ⟨0, hd⟩ : ℝ)) := by
        rw [← inv_div]
        exact inv_anti₀ (by positivity) hprod_le
      exact hη.trans (hrhs_eq.le.trans hinv)
    have hηm : ∀ r : Fin d, η * (m r : ℝ) ≤ γ r / 4 := fun r ↦ by
      have hm_le : (m r : ℝ) ≤ (m ⟨0, hd⟩ : ℝ) := by
        exact_mod_cast hm_anti ⟨0, hd⟩ r (Nat.zero_le _)
      have hγ_le : γ ⟨0, hd⟩ ≤ γ r := by
        apply zpow_le_zpow_right₀ (by norm_num)
        dsimp only
        omega
      have hη0 : 0 ≤ η := by
        have hpos : 0 ≤ 𝔼 y : Fin N → Bool, A.totalIndexWeight y ⟨0, hNpos⟩ :=
          Finset.expect_nonneg fun y _ ↦ A.totalIndexWeight_nonneg y ⟨0, hNpos⟩
        exact hpos.trans (hreg.le ⟨0, hNpos⟩)
      have hm0_pos : (0 : ℝ) < (m ⟨0, hd⟩ : ℝ) := by
        simp only [m, Nat.cast_mul, Nat.cast_pow]; positivity
      have h1 : η * (m ⟨0, hd⟩ : ℝ) ≤ γ ⟨0, hd⟩ / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m ⟨0, hd⟩ : ℝ))).mp hη_bound
        linarith
      calc η * (m r : ℝ) ≤ η * (m ⟨0, hd⟩ : ℝ) := mul_le_mul_of_nonneg_left hm_le hη0
        _ ≤ γ ⟨0, hd⟩ / 4 := h1
        _ ≤ γ r / 4 := by linarith
    -- Round 0 has no bad inputs.
    have hgood1 : ∀ x : Fin N → Bool, A.spreadGoodUpTo m γ 1 x := by
      intro x r hr
      have hr0 : r = ⟨0, hd⟩ := Fin.ext (by dsimp only; omega)
      subst hr0
      rw [isSpread_iff]
      intro T hTcard
      have hconst : hitProb (A.roundSetDist x ⟨0, hd⟩) T ≤
          ∑ i ∈ T, 𝔼 y, A.roundIndexWeight y ⟨0, hd⟩ i := by
        have h1 : hitProb (A.roundSetDist x ⟨0, hd⟩) T ≤
            ∑ i ∈ T, A.roundIndexWeight x ⟨0, hd⟩ i := by
          calc hitProb (A.roundSetDist x ⟨0, hd⟩) T
              ≤ ∑ i ∈ T, hitProb (A.roundSetDist x ⟨0, hd⟩) {i} := hitProb_le_sum_singleton _ T
            _ = ∑ i ∈ T, marginalWeight (A.roundSetDist x ⟨0, hd⟩) i :=
                Finset.sum_congr rfl fun i _ ↦ (marginalWeight_eq_hitProb_singleton _ i).symm
            _ = ∑ i ∈ T, A.roundIndexWeight x ⟨0, hd⟩ i :=
                Finset.sum_congr rfl fun i _ ↦ (A.roundIndexWeight_eq_marginalWeight x ⟨0,
                  hd⟩ i).symm
        refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hEq : ∀ y, A.roundIndexWeight y ⟨0, hd⟩ i = A.roundIndexWeight x ⟨0, hd⟩ i :=
          fun y ↦ A.quantum_model_initial_index hd i y x
        simp [hEq]
      have hη0 : 0 ≤ η := by
        have hpos : 0 ≤ 𝔼 y : Fin N → Bool, A.totalIndexWeight y ⟨0, hNpos⟩ :=
          Finset.expect_nonneg fun y _ ↦ A.totalIndexWeight_nonneg y ⟨0, hNpos⟩
        exact hpos.trans (hreg.le ⟨0, hNpos⟩)
      have hle : hitProb (A.roundSetDist x ⟨0, hd⟩) T ≤ η * (m ⟨0, hd⟩ : ℝ) := by
        calc hitProb (A.roundSetDist x ⟨0, hd⟩) T
            ≤ ∑ i ∈ T, 𝔼 y, A.roundIndexWeight y ⟨0, hd⟩ i := hconst
          _ ≤ ∑ i ∈ T, 𝔼 y, A.totalIndexWeight y i :=
              Finset.sum_le_sum fun i _ ↦ Finset.expect_le_expect fun y _ ↦
                A.roundIndexWeight_le_totalIndexWeight y ⟨0, hd⟩ i
          _ ≤ ∑ _i ∈ T, η := Finset.sum_le_sum fun i _ ↦ hreg.le i
          _ = (T.card : ℝ) * η := by simp
          _ ≤ (m ⟨0, hd⟩ : ℝ) * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) hη0
          _ = η * (m ⟨0, hd⟩ : ℝ) := mul_comm _ _
      linarith [hηm ⟨0, hd⟩, hγ_pos ⟨0, hd⟩]
    -- Telescope `¬ Good^{(≤ d)}` into slices `Bad^{(r)} ∩ Good^{(≤ r)}`.
    let sliceProb : ℕ → ℝ := fun j ↦
      if hj : j < d then
        unifProbPred (fun x ↦ A.hitBadRound m γ ⟨j, hj⟩ x ∧ A.spreadGoodUpTo m γ j x)
      else 0
    have htele : ∀ k, 1 ≤ k → k ≤ d →
        unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ k x) ≤
          ∑ j ∈ Finset.Ico 1 k, sliceProb j := by
      intro k hk hkd
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have h0 : unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ 1 x) = 0 := by
            classical
            rw [unifProbPred_eq_unifProb]
            have hemp : Finset.univ.filter (fun x ↦ ¬ A.spreadGoodUpTo m γ 1 x) = ∅ := by
              ext x; simp [hgood1 x]
            rw [hemp, unifProb_empty]
          simp [h0]
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          rw [Finset.sum_Ico_succ_top hk1]
          have hsplit : unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ (k + 1) x) ≤
              unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ k x) + sliceProb k := by
            have hklt : k < d := by omega
            simp only [sliceProb, hklt, ↓reduceDIte]
            refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
            by_cases hg : A.spreadGoodUpTo m γ k x
            · right
              refine ⟨?_, hg⟩
              by_contra hsp
              apply hx
              intro r' hr'
              by_cases hlt : r'.val < k
              · exact hg r' hlt
              · have heq : r' = ⟨k, hklt⟩ := Fin.ext (by dsimp only; omega)
                subst heq
                exact not_isHit_iff_isSpread.mp hsp
            · exact Or.inl hg
          linarith [ih hk1 (Nat.le_of_succ_le hkd)]
    -- Bound each slice `j ∈ {1, ..., d - 1}` by `δ^2 / (2 d)`.
    have hslice : ∀ j ∈ Finset.Ico 1 d, sliceProb j ≤ δ ^ 2 / (2 * (d : ℝ)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjd : j < d := (Finset.mem_Ico.mp hj).2
      simp only [sliceProb, hjd, ↓reduceDIte]
      let r : Fin d := ⟨j, hjd⟩
      have hγ_sum_r : ∑ i : Fin j, ((j - (i.val : ℝ)) ^ 2) * γ ⟨i.val, lt_trans i.isLt hjd⟩ ≤
          γ r / 384 := by
        have hrew : ∑ i : Fin j, ((j - (i.val : ℝ)) ^ 2) * γ ⟨i.val, lt_trans i.isLt hjd⟩ =
            γ r * ∑ k ∈ Finset.Icc 1 j, (k : ℝ) ^ 2 / (8192 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun i : Fin j ↦ j - i.val) ?_ ?_ ?_ ?_
          · intro i _; rw [Finset.mem_Icc]; exact ⟨by omega, Nat.sub_le j i.val⟩
          · intro a _ b _ hab; ext; dsimp only at hab; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨⟨j - k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
          · intro i _
            rw [Nat.cast_sub i.isLt.le]
            have hpow : γ ⟨i.val, lt_trans i.isLt hjd⟩ =
                γ r / (8192 : ℝ) ^ (j - i.val) := by
              simp only [γ, r]
              rw [← zpow_natCast, ← zpow_sub₀ (by norm_num : (8192 : ℝ) ≠ 0)]
              congr 1
              omega
            rw [hpow]; ring
        rw [hrew]
        have hsum := sum_sq_div_8192_pow_le j
        have hγr0 : 0 ≤ γ r := (hγ_pos r).le
        nlinarith
      have hmig := A.most_inputs_good ht m γ r hj1
        (fun i ↦ hm_anti ⟨i.val, lt_trans i.isLt hjd⟩ ⟨j - 1, by omega⟩
          (by have hi : i.val < j := i.isLt; dsimp only; omega))
        hreg (hγ_pos r) (hηm r) hγ_sum_r
      have hchoose : (N.choose (min N (m r)) : ℝ) ≤ (N : ℝ) ^ (m r) := by
        have h1 : N.choose (min N (m r)) ≤ N ^ (min N (m r)) := choose_le_pow_nat _ _
        have h2 : N ^ (min N (m r)) ≤ N ^ (m r) := Nat.pow_le_pow_right hNpos (min_le_right _ _)
        exact_mod_cast h1.trans h2
      have hNpow : (N : ℝ) ^ (m r) ≤ Real.exp ((m r : ℝ) * L_N) := by
        have hN_eq : (N : ℝ) ^ (m r) = Real.exp ((m r : ℝ) * Real.log (N : ℝ)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        rw [hN_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
      have hm_rec : m ⟨j - 1, by omega⟩ = F * m r := by
        simp only [m, r]
        have heq : d - 1 - (j - 1) = (d - 1 - j) + 1 := by omega
        rw [heq, pow_succ']
        ring
      have hexp_arg : (m r : ℝ) * L_N + L_δ ≤
          (γ r * (m ⟨j - 1, by omega⟩ : ℝ)) / (1536 * (t : ℝ) * (j : ℝ) ^ 3) := by
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hj3 : (j : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ hjpos.le (Nat.cast_le.mpr hjd.le) 3
        have hm_ge_Lδ : L_δ ≤ (m r : ℝ) := by
          have h1 : (M₀ : ℝ) ≤ (m r : ℝ) := by
            have : M₀ ≤ m r := Nat.le_mul_of_pos_right M₀ (Nat.pow_pos hF_pos)
            exact_mod_cast this
          have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
          have htd : (1 : ℝ) ≤ (t : ℝ) * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le ht1 hd3
          nlinarith [hM0_ge, htd, hLδ1]
        have hγF : 3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N ≤ γ r * (F : ℝ) := by
          have hγ_ge : ((8192 : ℝ) ^ d)⁻¹ ≤ γ r := by
            have h1 : ((8192 : ℝ) ^ d)⁻¹ = (8192 : ℝ) ^ (-(d : ℤ)) := by
              rw [zpow_neg, zpow_natCast]
            rw [h1]
            apply zpow_le_zpow_right₀ (by norm_num)
            omega
          calc 3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N
              = ((8192 : ℝ) ^ d)⁻¹ * (3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N * (8192 : ℝ) ^ d) := by
                field_simp
            _ ≤ γ r * (F : ℝ) := mul_le_mul hγ_ge hF_ge (by positivity) (hγ_pos r).le
        rw [le_div_iff₀ (by positivity), hm_rec, Nat.cast_mul F (m r)]
        have hLHS : ((m r : ℝ) * L_N + L_δ) * (1536 * (t : ℝ) * (j : ℝ) ^ 3) ≤
            (2 * (m r : ℝ) * L_N) * (1536 * (t : ℝ) * (d : ℝ) ^ 3) := by
          have hsum_le : (m r : ℝ) * L_N + L_δ ≤ 2 * (m r : ℝ) * L_N := by nlinarith
          exact mul_le_mul hsum_le (by nlinarith) (by positivity) (by positivity)
        have hRHS : (2 * (m r : ℝ) * L_N) * (1536 * (t : ℝ) * (d : ℝ) ^ 3) =
            (3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N) * (m r : ℝ) := by ring
        calc ((m r : ℝ) * L_N + L_δ) * (1536 * (t : ℝ) * (j : ℝ) ^ 3)
            ≤ (3072 * (t : ℝ) * (d : ℝ) ^ 3 * L_N) * (m r : ℝ) := hLHS.trans_eq hRHS
          _ ≤ (γ r * (F : ℝ)) * (m r : ℝ) :=
              mul_le_mul_of_nonneg_right hγF (Nat.cast_nonneg _)
          _ = γ r * ((F : ℝ) * (m r : ℝ)) := by ring
      calc unifProbPred (fun x ↦ A.hitBadRound m γ r x ∧ A.spreadGoodUpTo m γ j x)
          ≤ (N.choose (min N (m r)) : ℝ) *
              (2 * Real.exp (-(γ r * (m ⟨j - 1, by omega⟩ : ℝ)) /
                (1536 * (t : ℝ) * (j : ℝ) ^ 3))) := hmig
        _ ≤ Real.exp ((m r : ℝ) * L_N) *
              (2 * Real.exp (-(γ r * (m ⟨j - 1, by omega⟩ : ℝ)) /
                (1536 * (t : ℝ) * (j : ℝ) ^ 3))) :=
            mul_le_mul_of_nonneg_right (hchoose.trans hNpow) (by positivity)
        _ = 2 * Real.exp ((m r : ℝ) * L_N -
              (γ r * (m ⟨j - 1, by omega⟩ : ℝ)) / (1536 * (t : ℝ) * (j : ℝ) ^ 3)) := by
            rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ 2 * Real.exp (-L_δ) := by
            gcongr; linarith
        _ ≤ 2 * Real.exp (-Real.log (4 * (d : ℝ) / δ ^ 2)) := by
            gcongr; exact le_max_right _ _
        _ = δ ^ 2 / (2 * (d : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
            field_simp [hd_pos.ne']
            ring
    have hbad_le : unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ d x) ≤ δ ^ 2 / 2 := by
      calc unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ d x)
          ≤ ∑ j ∈ Finset.Ico 1 d, sliceProb j := htele d hd le_rfl
        _ ≤ ∑ _j ∈ Finset.Ico 1 d, (δ ^ 2 / (2 * (d : ℝ))) :=
            Finset.sum_le_sum fun j hj ↦ hslice j hj
        _ = ((d - 1 : ℕ) : ℝ) * (δ ^ 2 / (2 * (d : ℝ))) := by simp
        _ ≤ (d : ℝ) * (δ ^ 2 / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)
        _ = δ ^ 2 / 2 := by field_simp [hd_pos.ne']
    -- Apply `lem:bound-var` to `Good^{(≤ d)}`.
    have hγ_sum_d : ∑ j : Fin d, ((d - (j.val : ℝ)) ^ 2) * γ j ≤ 1 / 600 := by
      have hrew : ∑ j : Fin d, ((d - (j.val : ℝ)) ^ 2) * γ j =
          ∑ k ∈ Finset.Icc 1 d, (k : ℝ) ^ 2 / (8192 : ℝ) ^ k := by
        refine Finset.sum_nbij (fun j : Fin d ↦ d - j.val) ?_ ?_ ?_ ?_
        · intro j _; rw [Finset.mem_Icc]; exact ⟨by omega, Nat.sub_le d j.val⟩
        · intro a _ b _ hab; ext; dsimp only at hab; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨⟨d - k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
        · intro j _
          dsimp only [γ]
          rw [Nat.cast_sub j.isLt.le, zpow_neg, div_eq_mul_inv]
          congr 2
          rw [← Int.ofNat_sub j.isLt.le, zpow_natCast]
      rw [hrew]
      exact sum_sq_div_8192_pow_le d
    have hgood := A.bound_var hd ht m γ
      (fun j ↦ hm_anti j ⟨d - 1, by omega⟩ (by dsimp only; omega)) hγ_sum_d
    have hgood_le : Real.exp (-((m ⟨d - 1, by omega⟩ : ℝ)) / (2400 * (t : ℝ) * (d : ℝ) ^ 3)) ≤
        δ ^ 2 / 2 := by
      have hm_d : m ⟨d - 1, by omega⟩ = M₀ := by simp [m]
      rw [hm_d]
      have harg : L_δ ≤ (M₀ : ℝ) / (2400 * (t : ℝ) * (d : ℝ) ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hM0_ge]
      calc Real.exp (-((M₀ : ℝ)) / (2400 * (t : ℝ) * (d : ℝ) ^ 3))
          ≤ Real.exp (-L_δ) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div]; linarith
        _ ≤ Real.exp (-Real.log (4 * (d : ℝ) / δ ^ 2)) := by
            gcongr; exact le_max_right _ _
        _ = δ ^ 2 / (4 * (d : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        _ ≤ δ ^ 2 / 2 := by
            have : (2 : ℝ) ≤ 4 * (d : ℝ) := by linarith
            exact div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num) this
    -- Combine `hgood` and `hbad_le` to conclude `Pr[Acc] * Pr[Rej] ≤ δ^2`, hence `min ≤ δ`.
    have hrej_split : unifProb (rejSet A.acceptProb) ≤
        unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.spreadGoodUpTo m γ d x) +
          unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ d x) := by
      have h1 : unifProb (rejSet A.acceptProb) =
          unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb) := by
        classical
        rw [unifProbPred_eq_unifProb]
        congr 1; ext x; simp
      rw [h1]
      refine (unifProbPred_mono fun x hx ↦ ?_).trans (unifProbPred_or_le _ _)
      by_cases hg : A.spreadGoodUpTo m γ d x
      · exact Or.inl ⟨hx, hg⟩
      · exact Or.inr hg
    have hacc0 : 0 ≤ unifProb (accSet A.acceptProb) := unifProb_nonneg _
    have hacc1 : unifProb (accSet A.acceptProb) ≤ 1 := unifProb_le_one _
    have hrej0 : 0 ≤ unifProb (rejSet A.acceptProb) := unifProb_nonneg _
    have hprod : unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb) ≤ δ ^ 2 := by
      calc unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb)
          ≤ unifProb (accSet A.acceptProb) *
              (unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.spreadGoodUpTo m γ d x) +
                unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ d x)) :=
            mul_le_mul_of_nonneg_left hrej_split hacc0
        _ = unifProb (accSet A.acceptProb) *
              unifProbPred (fun x ↦ x ∈ rejSet A.acceptProb ∧ A.spreadGoodUpTo m γ d x) +
              unifProb (accSet A.acceptProb) *
                unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ d x) := by ring
        _ ≤ Real.exp (-((m ⟨d - 1, by omega⟩ : ℝ)) / (2400 * (t : ℝ) * (d : ℝ) ^ 3)) +
              1 * unifProbPred (fun x ↦ ¬ A.spreadGoodUpTo m γ d x) := by
            gcongr
            exact unifProbPred_nonneg _
        _ ≤ δ ^ 2 / 2 + δ ^ 2 / 2 := by linarith
        _ = δ ^ 2 := by ring
    set mn := min (unifProb (accSet A.acceptProb)) (unifProb (rejSet A.acceptProb))
    have hmn0 : 0 ≤ mn := le_min hacc0 hrej0
    have hmn_sq : mn ^ 2 ≤ δ ^ 2 := by
      have h1 : mn ≤ unifProb (accSet A.acceptProb) := min_le_left _ _
      have h2 : mn ≤ unifProb (rejSet A.acceptProb) := min_le_right _ _
      calc mn ^ 2 = mn * mn := sq mn
        _ ≤ unifProb (accSet A.acceptProb) * unifProb (rejSet A.acceptProb) :=
            mul_le_mul h1 h2 hmn0 hacc0
        _ ≤ δ ^ 2 := hprod
    nlinarith only [hmn0, hδ0, hmn_sq]

end ParallelQuantumAlg

end Papers.arxiv_2608_19158
