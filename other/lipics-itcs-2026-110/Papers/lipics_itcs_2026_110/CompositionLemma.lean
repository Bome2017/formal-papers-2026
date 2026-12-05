module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.lipics_itcs_2026_110.Problems

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_110.InfoTheory
import Papers.lipics_itcs_2026_110.PointerChasingStageOne

/-!
# Permutation Composition Lemma (Section 5, Lemma 15)

This module formalizes the balanced two-coloring composition lemma for high-entropy distributions
over permutations `Equiv.Perm (Fin n)`:
1. `uniformBalancedColoring`: the uniform distribution over balanced Boolean colorings on `Fin n`
   (`Even n`), coinciding with `vertexParity ∘ π` for uniformly random `π : Equiv.Perm (Fin n)`.
2. `lemma15_perm_single`: single-distribution composition bound via smoothed Lipschitz cutoffs
   and McDiarmid's inequality (`mcdiarmid_uniform_bool`).
3. `lemma15_perm_simultaneous`: simultaneous composition bound holding for ALL high-min-entropy
   distributions `D` supported in `J j` across `r' ≤ n` permutation distributions `F j`
   simultaneously, eliminating the adaptive-`D` circularity in the two-round `bPC(n, 7)` proof.
4. `lemma15_general_function_mixture_lower_bound`: shows why injectivity is essential by proving
   that an `ε/2`-mixture of constant functions with uniform functions has high entropy yet suffers
   bias `1/2` with probability `≥ ε/2` for every coloring and subset `J`.
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section BalancedColorings

/-- The finset of balanced two-colorings `χ : Fin n → Bool` having exact `true`-weight `n / 2`. -/
def balancedColorings (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun χ => (Finset.univ.filter fun y : Fin n => χ y = true).card = n / 2

lemma vertexParity_true_card {n : ℕ} (heven : Even n) :
    (Finset.univ.filter fun y : Fin n => vertexParity y = true).card = n / 2 := by
  classical
  rcases heven with ⟨m, rfl⟩
  have heq : (Finset.univ.filter fun y : Fin (m + m) => vertexParity y = true) =
      Finset.image (fun j : Fin m => ⟨2 * j.1, by omega⟩) Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, vertexParity_eq,
      decide_eq_true_eq]
    constructor
    · intro hy
      refine ⟨⟨y.1 / 2, by omega⟩, Fin.ext ?_⟩
      dsimp only
      omega
    · rintro ⟨j, rfl⟩
      simp only
      omega
  rw [heq, Finset.card_image_of_injective]
  · simp; omega
  · intro a b hab
    ext
    have := congrArg Fin.val hab
    dsimp only at this
    omega

lemma mem_balancedColorings_vertexParity_comp {n : ℕ} (heven : Even n)
    (π : Equiv.Perm (Fin n)) : (fun y => vertexParity (π y)) ∈ balancedColorings n := by
  simp only [balancedColorings, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (Finset.univ.filter fun y : Fin n => vertexParity (π y) = true) =
      Finset.image π.symm (Finset.univ.filter fun y : Fin n => vertexParity y = true) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨π y, h, π.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  rw [heq, Finset.card_image_of_injective _ π.symm.injective, vertexParity_true_card heven]

lemma balancedColorings_nonempty {n : ℕ} (heven : Even n) : (balancedColorings n).Nonempty :=
  ⟨fun y => vertexParity (Equiv.refl (Fin n) y),
    mem_balancedColorings_vertexParity_comp heven (Equiv.refl (Fin n))⟩

/-- Uniform distribution on balanced two-colorings `balancedColorings n`. -/
noncomputable def uniformBalancedColoring (n : ℕ) (heven : Even n) : PMF (Fin n → Bool) :=
  PMF.uniformOfFinset (balancedColorings n) (balancedColorings_nonempty heven)

lemma card_balancedColorings {n : ℕ} (_heven : Even n) :
    (balancedColorings n).card = Nat.choose n (n / 2) := by
  classical
  let e : {χ : Fin n → Bool // χ ∈ balancedColorings n} ≃
      {s : Finset (Fin n) // s.card = n / 2} :=
    { toFun := fun ⟨χ, hχ⟩ => ⟨Finset.univ.filter fun y => χ y = true,
        by simpa [balancedColorings] using hχ⟩
      invFun := fun ⟨s, hs⟩ => ⟨fun y => decide (y ∈ s), by
        simp only [balancedColorings, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        convert hs using 2
        ext y; simp⟩
      left_inv := fun ⟨χ, _⟩ => by
        ext y; cases h : χ y <;> simp [h]
      right_inv := fun ⟨s, _⟩ => by
        ext y; simp }
  have hc1 : Fintype.card {χ : Fin n → Bool // χ ∈ balancedColorings n} =
      (balancedColorings n).card := Fintype.card_coe (balancedColorings n)
  have hc2 : Fintype.card {s : Finset (Fin n) // s.card = n / 2} = Nat.choose n (n / 2) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  rw [← hc1, Fintype.card_congr e, hc2]

lemma balancedColorings_prob_ge {n : ℕ} (heven : Even n) :
    (1 : ℝ) / ((n : ℝ) + 1) ≤
      ((PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
        (balancedColorings n : Set (Fin n → Bool))).toReal := by
  classical
  have hsum : ∑ j ∈ Finset.range (n + 1), Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hle_mid : ∑ j ∈ Finset.range (n + 1), Nat.choose n j ≤
      ∑ _j ∈ Finset.range (n + 1), Nat.choose n (n / 2) :=
    Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle_mid
  have hle_real : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (Nat.choose n (n / 2) : ℝ) := by
    exact_mod_cast hle_mid
  have hcard_pos : (0 : ℝ) < Nat.choose n (n / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hprob_eq : ((PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
      (balancedColorings n : Set (Fin n → Bool))).toReal =
      (Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, SetLike.mem_coe]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_balancedColorings heven,
      nsmul_eq_mul, div_eq_mul_inv]
    simp
  rw [hprob_eq, div_le_div_iff₀ (by positivity) hpow_pos]
  linarith

lemma uniformBalancedColoring_toOuterMeasure_le {n : ℕ} (heven : Even n)
    (E : Set (Fin n → Bool)) :
    ((uniformBalancedColoring n heven).toOuterMeasure E).toReal ≤
      ((n : ℝ) + 1) * ((PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure E).toReal := by
  classical
  have hcard_bal : (balancedColorings n).card = Nat.choose n (n / 2) :=
    card_balancedColorings heven
  have hcard_pos : (0 : ℝ) < (balancedColorings n).card := by
    rw [hcard_bal]; exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbal_eq : ((uniformBalancedColoring n heven).toOuterMeasure E).toReal =
      (((balancedColorings n).filter (· ∈ E)).card : ℝ) / ((balancedColorings n).card : ℝ) := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have hsum : (∑ χ : Fin n → Bool, (uniformBalancedColoring n heven χ).toReal *
          if χ ∈ E then (1 : ℝ) else 0) =
        ∑ _χ ∈ (balancedColorings n).filter (· ∈ E), ((balancedColorings n).card : ℝ)⁻¹ := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ (balancedColorings n))]
      · refine Finset.sum_congr rfl fun χ hB => ?_
        by_cases hE : χ ∈ E <;>
          simp [uniformBalancedColoring, hE, hB, uniformOfFinset_apply]
      · intro χ _ hnotB
        simp [uniformBalancedColoring, hnotB, uniformOfFinset_apply]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
  have hiid_eq : ((PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure E).toReal =
      ((Finset.univ.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ n := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    simp [mul_comm]
  have hsub_card : (((balancedColorings n).filter (· ∈ E)).card : ℝ) ≤
      ((Finset.univ.filter (· ∈ E)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun χ hχ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢; exact hχ.2)
  have hbal_mass := balancedColorings_prob_ge heven
  have hchoose_ge : (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ ((balancedColorings n).card : ℝ) := by
    rw [hcard_bal]
    have hm := hbal_mass
    rw [toOuterMeasure_toReal_eq_sum_ite] at hm
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, SetLike.mem_coe] at hm
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcard_bal, nsmul_eq_mul] at hm
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn1]
    have hm' : 1 / ((n : ℝ) + 1) ≤ (Nat.choose n (n / 2) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      simpa using hm
    calc (2 : ℝ) ^ n = ((1 / ((n : ℝ) + 1)) * (2 : ℝ) ^ n) * ((n : ℝ) + 1) := by
          field_simp [hn1.ne']
      _ ≤ (((Nat.choose n (n / 2) : ℝ) * ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n) * ((n : ℝ) + 1) := by
          gcongr
      _ = (Nat.choose n (n / 2) : ℝ) * ((n : ℝ) + 1) := by
          field_simp [h2n_pos.ne']
  rw [hbal_eq, hiid_eq]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (((balancedColorings n).filter (· ∈ E)).card : ℝ) / ((balancedColorings n).card : ℝ)
      ≤ ((Finset.univ.filter (· ∈ E)).card : ℝ) / ((2 : ℝ) ^ n / ((n : ℝ) + 1)) := by
        exact div_le_div₀ (by positivity) hsub_card (by positivity) hchoose_ge
    _ = ((n : ℝ) + 1) * (((Finset.univ.filter (· ∈ E)).card : ℝ) / (2 : ℝ) ^ n) := by
        field_simp [hn1_pos.ne', h2n_pos.ne']

lemma uniform_perm_map_vertexParity_eq {n : ℕ} (heven : Even n) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π y => vertexParity (π y)) =
      uniformBalancedColoring n heven := by
  classical
  let U := PMF.uniformOfFintype (Equiv.Perm (Fin n))
  let M := U.map fun π y => vertexParity (π y)
  have hmem_bal : ∀ χ ∈ M.support, χ ∈ balancedColorings n := by
    intro χ hχ
    rw [PMF.mem_support_map_iff] at hχ
    rcases hχ with ⟨π, _, rfl⟩
    exact mem_balancedColorings_vertexParity_comp heven π
  have hconst : ∀ χ₁ ∈ balancedColorings n, ∀ χ₂ ∈ balancedColorings n, M χ₁ = M χ₂ := by
    intro χ₁ h1 χ₂ h2
    let S₁ := Finset.univ.filter fun y : Fin n => χ₁ y = true
    let S₂ := Finset.univ.filter fun y : Fin n => χ₂ y = true
    have hc₁ : S₁.card = n / 2 := by simpa [balancedColorings, S₁] using h1
    have hc₂ : S₂.card = n / 2 := by simpa [balancedColorings, S₂] using h2
    have hcomp₁ : (Finset.univ \ S₁).card = n - n / 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hc₁]
    have hcomp₂ : (Finset.univ \ S₂).card = n - n / 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hc₂]
    let eT : {y : Fin n // y ∈ S₂} ≃ {y : Fin n // y ∈ S₁} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_coe, hc₁, hc₂])
    let eF : {y : Fin n // y ∉ S₂} ≃ {y : Fin n // y ∉ S₁} :=
      Fintype.equivOfCardEq (by
        have h1' : Fintype.card {y : Fin n // y ∉ S₁} = (Finset.univ \ S₁).card := by
          rw [Fintype.card_subtype]
          congr 1; ext y; simp
        have h2' : Fintype.card {y : Fin n // y ∉ S₂} = (Finset.univ \ S₂).card := by
          rw [Fintype.card_subtype]
          congr 1; ext y; simp
        rw [h1', h2', hcomp₁, hcomp₂])
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ S₂)).symm.trans ((Equiv.sumCongr eT eF).trans (Equiv.sumCompl (· ∈ S₁)))
    have hσ_eq : ∀ y : Fin n, χ₁ (σ y) = χ₂ y := by
      intro y
      by_cases hy : y ∈ S₂
      · have hσy : σ y = (eT ⟨y, hy⟩).1 := by simp [σ, hy]
        have hy1 : σ y ∈ S₁ := by rw [hσy]; exact (eT ⟨y, hy⟩).2
        have hc1 : χ₁ (σ y) = true := (Finset.mem_filter.mp hy1).2
        have hc2 : χ₂ y = true := (Finset.mem_filter.mp hy).2
        rw [hc1, hc2]
      · have hσy : σ y = (eF ⟨y, hy⟩).1 := by simp [σ, hy]
        have hy1 : σ y ∉ S₁ := by rw [hσy]; exact (eF ⟨y, hy⟩).2
        have hc1 : χ₁ (σ y) = false := Bool.eq_false_iff.mpr fun ht => hy1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        have hc2 : χ₂ y = false := Bool.eq_false_iff.mpr fun ht => hy
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        rw [hc1, hc2]
    have hconst_rev : M χ₂ = M χ₁ := calc
      M χ₂ = ∑ π : Equiv.Perm (Fin n), if χ₂ = (fun y => vertexParity (π y)) then U π else 0 := by
          simp only [M, PMF.map_apply, tsum_fintype]
          convert rfl
      _ = ∑ π : Equiv.Perm (Fin n),
            if χ₁ = (fun y => vertexParity ((π * σ⁻¹) y)) then U π else 0 := by
          refine Finset.sum_congr rfl fun π _ => ?_
          have hiff : χ₂ = (fun y => vertexParity (π y)) ↔
              χ₁ = (fun y => vertexParity ((π * σ⁻¹) y)) := by
            constructor
            · intro h; subst h; funext x; simpa using hσ_eq (σ⁻¹ x)
            · intro h; funext y
              have hy := congrFun h (σ y)
              simpa [hσ_eq y] using hy
          by_cases h : χ₂ = (fun y => vertexParity (π y))
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      _ = ((U.map (· * σ⁻¹)).map fun π y => vertexParity (π y)) χ₁ := by
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun π _ => ?_
          dsimp only [Function.comp_def]
          split_ifs <;> rfl
      _ = M χ₁ := by
          have hU_inv : U.map (· * σ⁻¹) = U := by
            ext π; rw [PMF.map_apply, tsum_eq_single (π * σ)]
            · simp [U, PMF.uniformOfFintype_apply]
            · intro π' hπ'; refine ite_eq_right fun hEq => absurd ?_ hπ'
              rw [hEq, mul_assoc, inv_mul_cancel, mul_one]
          rw [hU_inv]
    exact hconst_rev.symm
  let χ₀ : Fin n → Bool := fun y => vertexParity y
  have hχ₀ : χ₀ ∈ balancedColorings n :=
    mem_balancedColorings_vertexParity_comp heven (Equiv.refl (Fin n))
  have hbal_card_ne : ((balancedColorings n).card : ℝ≥0∞) ≠ 0 := by
    rw [card_balancedColorings heven]
    exact_mod_cast (Nat.choose_pos (Nat.div_le_self n 2)).ne'
  have hbal_card_top : ((balancedColorings n).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hval0 : M χ₀ = ((balancedColorings n).card : ℝ≥0∞)⁻¹ := by
    have hsum : ∑ χ ∈ balancedColorings n, M χ = 1 := by
      have hsum_all : ∑ χ : Fin n → Bool, M χ = 1 :=
        (tsum_fintype (M : (Fin n → Bool) → ℝ≥0∞)).symm.trans M.tsum_coe
      rw [← hsum_all, ← Finset.sum_subset (Finset.subset_univ (balancedColorings n))]
      intro χ _ hnot
      by_contra hne
      exact hnot (hmem_bal χ ((PMF.mem_support_iff M χ).mpr hne))
    have hmul : ((balancedColorings n).card : ℝ≥0∞) * M χ₀ = 1 := by
      calc ((balancedColorings n).card : ℝ≥0∞) * M χ₀
          = ∑ _χ ∈ balancedColorings n, M χ₀ := by simp
        _ = ∑ χ ∈ balancedColorings n, M χ :=
            Finset.sum_congr rfl fun χ hχ => (hconst χ hχ χ₀ hχ₀).symm
        _ = 1 := hsum
    calc M χ₀
        = (((balancedColorings n).card : ℝ≥0∞) * M χ₀) * ((balancedColorings n).card : ℝ≥0∞)⁻¹ := by
          rw [mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel hbal_card_ne hbal_card_top, one_mul]
      _ = ((balancedColorings n).card : ℝ≥0∞)⁻¹ := by rw [hmul, one_mul]
  ext χ
  rw [uniformBalancedColoring, uniformOfFinset_apply]
  by_cases hχ : χ ∈ balancedColorings n
  · rw [ite_eq_left hχ, hconst χ hχ χ₀ hχ₀, hval0]
  · rw [ite_eq_right hχ]
    by_contra hne
    exact hχ (hmem_bal χ ((PMF.mem_support_iff M χ).mpr hne))

end BalancedColorings

section CompositionCore

/-- Discrepancy of a coloring `χ : Fin n → Bool` composed with a permutation `π` under a weight
distribution `D : PMF (Fin n)`: `∑ i, D(i) * [χ(π(i)) = true] - 1 / 2`. -/
noncomputable def permColorDiscrepancy {n : ℕ} (χ : Fin n → Bool) (D : PMF (Fin n))
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, (D i).toReal * (if χ (π i) = true then (1 : ℝ) else 0) - 1 / 2

lemma permColorDiscrepancy_eq_centered {n : ℕ} (χ : Fin n → Bool) (D : PMF (Fin n))
    (π : Equiv.Perm (Fin n)) :
    permColorDiscrepancy χ D π =
      ∑ i : Fin n, (D i).toReal * ((if χ (π i) = true then (1 : ℝ) else 0) - 1 / 2) := by
  simp_rw [permColorDiscrepancy, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal,
    one_mul]

/-- Heavy output values for coordinate `i` under distribution `F : PMF (Perm (Fin n))`. -/
def heavyImages {n : ℕ} (F : PMF (Equiv.Perm (Fin n))) (θ : ℝ) (i : Fin n) : Set (Fin n) :=
  {y : Fin n | θ < ((F.map (· i)) y).toReal}

/-- Second moment over `π ~ F` of the light-coordinate centered sum. -/
noncomputable def lightColorVar {n : ℕ} (F : PMF (Equiv.Perm (Fin n))) (D : PMF (Fin n))
    (θ : ℝ) (χ : Fin n → Bool) : ℝ :=
  ∑ π : Equiv.Perm (Fin n), (F π).toReal *
    (∑ i : Fin n, @ite ℝ (π i ∉ heavyImages F θ i) (Classical.propDecidable _)
      ((D i).toReal * ((if χ (π i) = true then (1 : ℝ) else 0) - 1 / 2)) 0) ^ 2

/-- Centered `{-1/2, +1/2}` encoding of a Boolean value (`+1/2` for `true`, `-1/2` for `false`). -/
@[expose] noncomputable def centeredBit (b : Bool) : ℝ :=
  (if b = true then (1 : ℝ) else 0) - 1 / 2

lemma abs_centeredBit (b : Bool) : |centeredBit b| = 1 / 2 := by
  cases b <;> norm_num [centeredBit]

lemma sq_centeredBit (b : Bool) : centeredBit b ^ 2 = 1 / 4 := by
  cases b <;> norm_num [centeredBit]

lemma abs_sub_centeredBit (b b' : Bool) : |centeredBit b - centeredBit b'| ≤ 1 := by
  cases b <;> cases b' <;> norm_num [centeredBit]

lemma uniform_bool_cov_zero {n : ℕ} {y₁ y₂ : Fin n} (hy : y₁ ≠ y₂) :
    ∑ χ : Fin n → Bool, ((PMF.uniformOfFintype (Fin n → Bool)) χ).toReal *
      centeredBit (χ y₁) * centeredBit (χ y₂) = 0 := by
  let flip : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun χ => Function.update χ y₁ (!(χ y₁))
      invFun := fun χ => Function.update χ y₁ (!(χ y₁))
      left_inv := fun χ => by
        ext z
        by_cases hz : z = y₁
        · subst hz; simp
        · simp [Function.update, hz]
      right_inv := fun χ => by
        ext z
        by_cases hz : z = y₁
        · subst hz; simp
        · simp [Function.update, hz] }
  let S := ∑ χ : Fin n → Bool, ((PMF.uniformOfFintype (Fin n → Bool)) χ).toReal *
    centeredBit (χ y₁) * centeredBit (χ y₂)
  have hflip : S = -S := by
    calc S = ∑ χ : Fin n → Bool, ((PMF.uniformOfFintype (Fin n → Bool)) (flip χ)).toReal *
          centeredBit (flip χ y₁) * centeredBit (flip χ y₂) := (Equiv.sum_comp flip _).symm
      _ = -∑ χ : Fin n → Bool, ((PMF.uniformOfFintype (Fin n → Bool)) χ).toReal *
          centeredBit (χ y₁) * centeredBit (χ y₂) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun χ _ => ?_
          have h1 : centeredBit (flip χ y₁) = -centeredBit (χ y₁) := by
            simp only [flip, Equiv.coe_fn_mk, Function.update_self]
            cases χ y₁ <;> norm_num [centeredBit]
          have h2 : flip χ y₂ = χ y₂ := by
            simp only [flip, Equiv.coe_fn_mk, Function.update_of_ne hy.symm]
          have hU : (PMF.uniformOfFintype (Fin n → Bool)) (flip χ) =
              (PMF.uniformOfFintype (Fin n → Bool)) χ := by
            simp [PMF.uniformOfFintype_apply]
          rw [hU, h1, h2]
          ring
  have hS0 : S = 0 := by linarith
  exact hS0

lemma lightColorVar_expectation_le {n : ℕ} (F : PMF (Equiv.Perm (Fin n))) (D : PMF (Fin n))
    (θ : ℝ) :
    ∑ χ : Fin n → Bool, ((PMF.uniformOfFintype (Fin n → Bool)) χ).toReal *
      lightColorVar F D θ χ ≤ (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 := by
  classical
  let U := PMF.uniformOfFintype (Fin n → Bool)
  have hswap : ∑ χ : Fin n → Bool, (U χ).toReal * lightColorVar F D θ χ =
      ∑ π : Equiv.Perm (Fin n), (F π).toReal * ∑ χ : Fin n → Bool, (U χ).toReal *
        (∑ i : Fin n, if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (χ (π i)) else 0) ^ 2 := by
    simp_rw [lightColorVar, centeredBit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    refine Finset.sum_congr rfl fun χ _ => by ring
  rw [hswap]
  have heach : ∀ π : Equiv.Perm (Fin n),
      ∑ χ : Fin n → Bool, (U χ).toReal *
        (∑ i : Fin n, if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (χ (π i)) else 0) ^ 2 ≤
        (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 := by
    intro π
    let a : Fin n → ℝ := fun i => if π i ∉ heavyImages F θ i then (D i).toReal else 0
    have hexpand : ∀ χ : Fin n → Bool,
        (∑ i : Fin n, if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (χ (π i)) else 0) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (a i * a j) * (centeredBit (χ (π i)) * centeredBit (χ (π j))) := by
      intro χ
      rw [sq]
      have hite : ∀ i : Fin n, (if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (χ (π i)) else 0) = a i * centeredBit (χ (π i)) := by
        intro i; dsimp only [a]; split_ifs <;> ring
      simp_rw [hite, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc ∑ χ : Fin n → Bool, (U χ).toReal *
          (∑ i : Fin n, if π i ∉ heavyImages F θ i then
            (D i).toReal * centeredBit (χ (π i)) else 0) ^ 2
        = ∑ χ : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
            (U χ).toReal * ((a i * a j) * (centeredBit (χ (π i)) * centeredBit (χ (π j)))) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [hexpand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ χ : Fin n → Bool, ∑ j : Fin n,
            (U χ).toReal * ((a i * a j) * (centeredBit (χ (π i)) * centeredBit (χ (π j)))) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * ∑ χ : Fin n → Bool,
            (U χ).toReal * centeredBit (χ (π i)) * centeredBit (χ (π j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => by ring
      _ = ∑ i : Fin n, (a i ^ 2) * (1 / 4 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · have hsq : ∑ χ : Fin n → Bool,
                (U χ).toReal * centeredBit (χ (π i)) * centeredBit (χ (π i)) = 1 / 4 := by
              have hc : ∀ χ : Fin n → Bool,
                  (U χ).toReal * centeredBit (χ (π i)) * centeredBit (χ (π i)) =
                    (U χ).toReal * (1 / 4 : ℝ) := by
                intro χ
                have h := sq_centeredBit (χ (π i))
                rw [sq] at h
                calc (U χ).toReal * centeredBit (χ (π i)) * centeredBit (χ (π i))
                    = (U χ).toReal * (centeredBit (χ (π i)) * centeredBit (χ (π i))) := by ring
                  _ = (U χ).toReal * (1 / 4 : ℝ) := by rw [h]
              simp_rw [hc, ← Finset.sum_mul, sum_toReal, one_mul]
            rw [hsq, sq]
          · intro j _ hj
            have hcov := uniform_bool_cov_zero (π.injective.ne hj.symm)
            rw [hcov, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ i : Fin n, (D i).toReal ^ 2 * (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have ha_le : a i ^ 2 ≤ (D i).toReal ^ 2 := by
            dsimp only [a]
            by_cases hi : π i ∉ heavyImages F θ i
            · rw [ite_eq_left hi]
            · rw [ite_eq_right hi, zero_pow two_ne_zero]; positivity
          linarith only [ha_le]
      _ = (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc ∑ π : Equiv.Perm (Fin n), (F π).toReal * ∑ χ : Fin n → Bool, (U χ).toReal *
        (∑ i : Fin n, if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (χ (π i)) else 0) ^ 2
      ≤ ∑ π : Equiv.Perm (Fin n), (F π).toReal * ((1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (heach π) ENNReal.toReal_nonneg
    _ = (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- Coordinatewise Lipschitz bound for `lightColorVar` at color output `y₀`. -/
noncomputable def lightCoordLip {n : ℕ} (F : PMF (Equiv.Perm (Fin n))) (D : PMF (Fin n))
    (θ : ℝ) (y₀ : Fin n) : ℝ :=
  ∑ i : Fin n, @ite ℝ (y₀ ∉ heavyImages F θ i) (Classical.propDecidable _)
    ((D i).toReal * ((F.map (· i)) y₀).toReal) 0

lemma lightColorVar_bounded_diff {n : ℕ} (F : PMF (Equiv.Perm (Fin n))) (D : PMF (Fin n))
    (θ : ℝ) (χ : Fin n → Bool) (y₀ : Fin n) (b b' : Bool) :
    |lightColorVar F D θ (Function.update χ y₀ b) -
      lightColorVar F D θ (Function.update χ y₀ b')| ≤ lightCoordLip F D θ y₀ := by
  classical
  let A (π : Equiv.Perm (Fin n)) := ∑ i : Fin n, if π i ∉ heavyImages F θ i then
    (D i).toReal * centeredBit (Function.update χ y₀ b (π i)) else 0
  let B (π : Equiv.Perm (Fin n)) := ∑ i : Fin n, if π i ∉ heavyImages F θ i then
    (D i).toReal * centeredBit (Function.update χ y₀ b' (π i)) else 0
  have hA_bd : ∀ π, |A π| ≤ 1 / 2 := by
    intro π
    calc |A π| ≤ ∑ i : Fin n, |if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (Function.update χ y₀ b (π i)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (D i).toReal * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hc : π i ∉ heavyImages F θ i
          · rw [ite_eq_left hc, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_centeredBit]
          · rw [ite_eq_right hc, abs_zero]; positivity
      _ = 1 / 2 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hB_bd : ∀ π, |B π| ≤ 1 / 2 := by
    intro π
    calc |B π| ≤ ∑ i : Fin n, |if π i ∉ heavyImages F θ i then
          (D i).toReal * centeredBit (Function.update χ y₀ b' (π i)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (D i).toReal * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hc : π i ∉ heavyImages F θ i
          · rw [ite_eq_left hc, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_centeredBit]
          · rw [ite_eq_right hc, abs_zero]; positivity
      _ = 1 / 2 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hdiff_π : ∀ π, |A π ^ 2 - B π ^ 2| ≤
      ∑ i : Fin n, if π i = y₀ ∧ y₀ ∉ heavyImages F θ i then (D i).toReal else 0 := by
    intro π
    have hsq_eq : A π ^ 2 - B π ^ 2 = (A π - B π) * (A π + B π) := by ring
    rw [hsq_eq, abs_mul]
    have hsum_bd : |A π + B π| ≤ 1 := by
      calc |A π + B π| ≤ |A π| + |B π| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (hA_bd π) (hB_bd π)
        _ = 1 := by norm_num
    have hdiff_ab : |A π - B π| ≤
        ∑ i : Fin n, if π i = y₀ ∧ y₀ ∉ heavyImages F θ i then (D i).toReal else 0 := by
      have hterm : A π - B π = ∑ i : Fin n, if π i ∉ heavyImages F θ i then
          (D i).toReal * (centeredBit (Function.update χ y₀ b (π i)) -
            centeredBit (Function.update χ y₀ b' (π i))) else 0 := by
        dsimp only [A, B]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hterm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      by_cases hp : π i = y₀
      · by_cases hh : y₀ ∉ heavyImages F θ i
        · have hh' : π i ∉ heavyImages F θ i := hp ▸ hh
          rw [ite_eq_left hh', ite_eq_left ⟨hp, hh⟩, abs_mul,
            abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_sub_centeredBit _ _)
        · have hh' : ¬ (π i ∉ heavyImages F θ i) := fun h => hh (hp ▸ h)
          rw [ite_eq_right hh',
            ite_eq_right (fun (h : π i = y₀ ∧ y₀ ∉ heavyImages F θ i) => hh h.2), abs_zero]
      · have hne : π i ≠ y₀ := hp
        rw [ite_eq_right (fun (h : π i = y₀ ∧ y₀ ∉ heavyImages F θ i) => hne h.1)]
        by_cases hh : π i ∉ heavyImages F θ i
        · rw [ite_eq_left hh, Function.update_of_ne hne, Function.update_of_ne hne, sub_self,
            mul_zero, abs_zero]
        · rw [ite_eq_right hh, abs_zero]
    calc |A π - B π| * |A π + B π|
        ≤ |A π - B π| * 1 := mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
      _ = |A π - B π| := mul_one _
      _ ≤ _ := hdiff_ab
  calc |lightColorVar F D θ (Function.update χ y₀ b) -
        lightColorVar F D θ (Function.update χ y₀ b')|
      = |∑ π : Equiv.Perm (Fin n), (F π).toReal * (A π ^ 2 - B π ^ 2)| := by
        simp only [lightColorVar, centeredBit, A, B, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun π _ => by ring
    _ ≤ ∑ π : Equiv.Perm (Fin n), (F π).toReal * |A π ^ 2 - B π ^ 2| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ π : Equiv.Perm (Fin n), (F π).toReal *
          ∑ i : Fin n, if π i = y₀ ∧ y₀ ∉ heavyImages F θ i then (D i).toReal else 0 :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hdiff_π π) ENNReal.toReal_nonneg
    _ = ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n),
          if π i = y₀ ∧ y₀ ∉ heavyImages F θ i then (F π).toReal * (D i).toReal else 0 := by
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
    _ = lightCoordLip F D θ y₀ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hh : y₀ ∉ heavyImages F θ i
        · rw [ite_eq_left hh]
          have heval : ((F.map (· i)) y₀).toReal =
              ∑ π : Equiv.Perm (Fin n), if π i = y₀ then (F π).toReal else 0 := by
            rw [PMF.map_apply, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
            refine Finset.sum_congr rfl fun π _ => ?_
            by_cases h : π i = y₀
            · simp [h]
            · simp [h, Ne.symm h]
          rw [heval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          by_cases h : π i = y₀ <;> simp [hh, h, mul_comm]
        · rw [ite_eq_right hh]
          exact Finset.sum_eq_zero fun π _ => by simp [hh]

lemma sum_sq_lightCoordLip_le {n : ℕ} (F : PMF (Equiv.Perm (Fin n))) (D : PMF (Fin n))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ y₀ : Fin n, (lightCoordLip F D θ y₀) ^ 2 ≤ θ := by
  classical
  have hc_nonneg : ∀ y₀, 0 ≤ lightCoordLip F D θ y₀ := fun y₀ =>
    Finset.sum_nonneg fun i _ => by
      by_cases hh : y₀ ∉ heavyImages F θ i
      · rw [ite_eq_left hh]; exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      · rw [ite_eq_right hh]
  have hc_le : ∀ y₀, lightCoordLip F D θ y₀ ≤ θ := fun y₀ => calc
    lightCoordLip F D θ y₀ ≤ ∑ i : Fin n, (D i).toReal * θ := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hh : y₀ ∉ heavyImages F θ i
      · rw [ite_eq_left hh]
        rw [heavyImages, Set.mem_ofPred_eq, not_lt] at hh
        exact mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg
      · rw [ite_eq_right hh]
        exact mul_nonneg ENNReal.toReal_nonneg hθ
    _ = θ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hsum_c : ∑ y₀ : Fin n, lightCoordLip F D θ y₀ ≤ 1 := calc
    ∑ y₀ : Fin n, lightCoordLip F D θ y₀
        ≤ ∑ y₀ : Fin n, ∑ i : Fin n, (D i).toReal * ((F.map (· i)) y₀).toReal :=
          Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun i _ => by
            by_cases hh : y₀ ∉ heavyImages F θ i
            · rw [ite_eq_left hh]
            · rw [ite_eq_right hh]; exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = ∑ i : Fin n, (D i).toReal * ∑ y₀ : Fin n, ((F.map (· i)) y₀).toReal := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    _ = 1 := by
          have : ∀ i : Fin n, ∑ y₀ : Fin n, ((F.map (· i)) y₀).toReal = 1 := fun i => sum_toReal _
          simp_rw [this, mul_one, sum_toReal]
  calc ∑ y₀ : Fin n, (lightCoordLip F D θ y₀) ^ 2
      ≤ ∑ y₀ : Fin n, θ * lightCoordLip F D θ y₀ := by
        refine Finset.sum_le_sum fun y₀ _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hc_le y₀) (hc_nonneg y₀)
    _ = θ * ∑ y₀ : Fin n, lightCoordLip F D θ y₀ := by rw [← Finset.mul_sum]
    _ ≤ θ * 1 := mul_le_mul_of_nonneg_left hsum_c hθ
    _ = θ := mul_one θ

lemma lightColorVar_mcdiarmid {n : ℕ} (heven : Even n) (F : PMF (Equiv.Perm (Fin n)))
    (D : PMF (Fin n)) {θ tM : ℝ} (hθ : 0 < θ) (htM : 0 < tM) :
    ((uniformBalancedColoring n heven).toOuterMeasure
      {χ | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + tM ≤
        lightColorVar F D θ χ}).toReal ≤
      ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) := by
  classical
  let U := PMF.uniformOfFintype (Fin n → Bool)
  let c : ℕ → ℝ := fun k => if hk : k < n then lightCoordLip F D θ ⟨k, hk⟩ else 0
  have hdiff : ∀ (χ : Fin n → Bool) (k : Fin n) (a a' : Bool),
      |lightColorVar F D θ (Function.update χ k a) -
        lightColorVar F D θ (Function.update χ k a')| ≤ c k.1 := by
    intro χ k a a'
    simpa [c, k.isLt] using lightColorVar_bounded_diff F D θ χ k a a'
  have hmc := mcdiarmid_uniform_bool n (lightColorVar F D θ) c hdiff htM.le
  have hexp_le := lightColorVar_expectation_le F D θ
  have hsub : {χ : Fin n → Bool | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + tM ≤
        lightColorVar F D θ χ} ⊆
      {χ : Fin n → Bool | (∑ y, (U y).toReal * lightColorVar F D θ y) + tM ≤
        lightColorVar F D θ χ} := by
    intro χ hχ
    simp only [Set.mem_ofPred_eq] at hχ ⊢
    linarith
  have hsum_c2 : ∑ k ∈ Finset.range n, c k ^ 2 = ∑ y₀ : Fin n, (lightCoordLip F D θ y₀) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun y₀ _ => by simp [c, y₀.isLt]
  have hbal := uniformBalancedColoring_toOuterMeasure_le heven
    {χ | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + tM ≤ lightColorVar F D θ χ}
  by_cases hsum0 : ∑ k ∈ Finset.range n, c k ^ 2 = 0
  · have hc0 : ∀ k : Fin n, c k.1 = 0 := by
      intro k
      have hk_le : c k.1 ^ 2 ≤ ∑ j ∈ Finset.range n, c j ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr k.isLt)
      have : c k.1 ^ 2 = 0 := le_antisymm (hk_le.trans_eq hsum0) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hconst_var : ∀ χ χ' : Fin n → Bool, lightColorVar F D θ χ = lightColorVar F D θ χ' := by
      intro χ χ'
      have hstep : ∀ (m : ℕ) (hm : m ≤ n) (χ₁ χ₂ : Fin n → Bool),
          (∀ j : Fin n, m ≤ j.1 → χ₁ j = χ₂ j) →
          lightColorVar F D θ χ₁ = lightColorVar F D θ χ₂ := by
        intro m
        induction m with
        | zero =>
            intro _ χ₁ χ₂ heq
            have hfun : χ₁ = χ₂ := funext fun j => heq j (Nat.zero_le _)
            rw [hfun]
        | succ m ih =>
            intro hm χ₁ χ₂ heq
            let idx : Fin n := ⟨m, hm⟩
            let χ₁' := Function.update χ₁ idx (χ₂ idx)
            have hd : |lightColorVar F D θ (Function.update χ₁ idx (χ₁ idx)) -
                lightColorVar F D θ (Function.update χ₁ idx (χ₂ idx))| ≤ c idx.1 :=
              hdiff χ₁ idx (χ₁ idx) (χ₂ idx)
            rw [Function.update_eq_self, hc0 idx] at hd
            have heq1 : lightColorVar F D θ χ₁ = lightColorVar F D θ χ₁' :=
              sub_eq_zero.mp (abs_nonpos_iff.mp hd)
            have heq2 : lightColorVar F D θ χ₁' = lightColorVar F D θ χ₂ := by
              refine ih (by omega) χ₁' χ₂ fun j hj => ?_
              by_cases hj' : j = idx
              · subst hj'; simp [χ₁']
              · have : m + 1 ≤ j.1 := Nat.lt_of_le_of_ne hj (fun h => hj' (Fin.ext h.symm))
                simp [χ₁', Function.update_of_ne hj', heq j this]
            exact heq1.trans heq2
      exact hstep n (le_refl n) χ χ' fun j hj => absurd j.isLt (not_lt.mpr hj)
    have hempty : {χ : Fin n → Bool | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + tM ≤
        lightColorVar F D θ χ} = ∅ := by
      ext χ
      simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_le]
      have hmean_eq : ∑ y : Fin n → Bool, (U y).toReal * lightColorVar F D θ y =
          lightColorVar F D θ χ := by
        calc ∑ y : Fin n → Bool, (U y).toReal * lightColorVar F D θ y
            = ∑ y : Fin n → Bool, (U y).toReal * lightColorVar F D θ χ :=
              Finset.sum_congr rfl fun y _ => by rw [hconst_var y χ]
          _ = lightColorVar F D θ χ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
      linarith
    rw [hempty, toOuterMeasure_toReal_eq_sum_ite]
    simp only [Set.mem_empty_iff_false, ite_false, mul_zero, Finset.sum_const_zero]
    positivity
  · have hsum_pos : 0 < ∑ k ∈ Finset.range n, c k ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hsum0)
    have hsum_le : ∑ k ∈ Finset.range n, c k ^ 2 ≤ θ := by
      rw [hsum_c2]; exact sum_sq_lightCoordLip_le F D hθ.le
    have hexp_mono : Real.exp (-2 * tM ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) ≤
        Real.exp (-2 * tM ^ 2 / θ) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos_num : 0 ≤ 2 * tM ^ 2 := by positivity
      have hdiv_anti : (2 * tM ^ 2) / θ ≤ (2 * tM ^ 2) / ∑ k ∈ Finset.range n, c k ^ 2 :=
        div_le_div_of_nonneg_left hpos_num hsum_pos hsum_le
      rw [show -2 * tM ^ 2 / θ = -(2 * tM ^ 2 / θ) by ring,
        show -2 * tM ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2 =
          -(2 * tM ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) by ring]
      linarith
    calc ((uniformBalancedColoring n heven).toOuterMeasure
          {χ | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + tM ≤ lightColorVar F D θ χ}).toReal
        ≤ ((n : ℝ) + 1) * (U.toOuterMeasure
            {χ | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + tM ≤
              lightColorVar F D θ χ}).toReal :=
          hbal
      _ ≤ ((n : ℝ) + 1) * (U.toOuterMeasure
            {χ | (∑ y, (U y).toReal * lightColorVar F D θ y) + tM ≤
              lightColorVar F D θ χ}).toReal :=
          mul_le_mul_of_nonneg_left (toOuterMeasure_toReal_mono U hsub) (by positivity)
      _ ≤ ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) :=
          mul_le_mul_of_nonneg_left hmc (by positivity)
      _ ≤ ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) :=
          mul_le_mul_of_nonneg_left hexp_mono (by positivity)

theorem permColorDiscrepancy_expectation_le {n : ℕ} (F : PMF (Equiv.Perm (Fin n)))
    (D : PMF (Fin n)) (J : Finset (Fin n)) (hsupp : D.support ⊆ (J : Set (Fin n)))
    {θ δH : ℝ} (hheavy : ∀ i ∈ J, ((F.map (· i)).toOuterMeasure (heavyImages F θ i)).toReal ≤ δH)
    (χ : Fin n → Bool) :
    ∑ π : Equiv.Perm (Fin n), (F π).toReal * |permColorDiscrepancy χ D π| ≤
      δH / 2 + Real.sqrt (lightColorVar F D θ χ) := by
  classical
  let Hpart (π : Equiv.Perm (Fin n)) : ℝ := ∑ i : Fin n,
    if π i ∈ heavyImages F θ i then (D i).toReal * centeredBit (χ (π i)) else 0
  let Lpart (π : Equiv.Perm (Fin n)) : ℝ := ∑ i : Fin n,
    if π i ∉ heavyImages F θ i then (D i).toReal * centeredBit (χ (π i)) else 0
  have hsplit : ∀ π, permColorDiscrepancy χ D π = Hpart π + Lpart π := by
    intro π
    rw [permColorDiscrepancy_eq_centered]
    dsimp only [Hpart, Lpart]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      by_cases h : π i ∈ heavyImages F θ i <;> simp [h, centeredBit]
  have hH_exp : ∑ π : Equiv.Perm (Fin n), (F π).toReal * |Hpart π| ≤ δH / 2 := by
    have hH_bd : ∀ π, |Hpart π| ≤ ∑ i : Fin n,
        if π i ∈ heavyImages F θ i then (D i).toReal * (1 / 2 : ℝ) else 0 := by
      intro π
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      by_cases hi : π i ∈ heavyImages F θ i
      · rw [ite_eq_left hi, ite_eq_left hi, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_centeredBit]
      · rw [ite_eq_right hi, ite_eq_right hi, abs_zero]
    calc ∑ π : Equiv.Perm (Fin n), (F π).toReal * |Hpart π|
        ≤ ∑ π : Equiv.Perm (Fin n), (F π).toReal * ∑ i : Fin n,
            if π i ∈ heavyImages F θ i then (D i).toReal * (1 / 2 : ℝ) else 0 :=
          Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hH_bd π) ENNReal.toReal_nonneg
      _ = ∑ i : Fin n, (D i).toReal * (1 / 2 : ℝ) *
            ((F.map (· i)).toOuterMeasure (heavyImages F θ i)).toReal := by
          simp_rw [Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have heval : ((F.map (· i)).toOuterMeasure (heavyImages F θ i)).toReal =
              ∑ π : Equiv.Perm (Fin n),
                if π i ∈ heavyImages F θ i then (F π).toReal else 0 := by
            rw [toOuterMeasure_toReal_eq_sum_ite, sum_map_mul F (· i)
              (fun y => if y ∈ heavyImages F θ i then (1 : ℝ) else 0)]
            simp [mul_ite, mul_one, mul_zero]
          rw [heval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ i : Fin n, (D i).toReal * (1 / 2 : ℝ) * δH := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ D.support
          · have hiJ : i ∈ J := hsupp hi
            exact mul_le_mul_of_nonneg_left (hheavy i hiJ) (by positivity)
          · have hz : (D i).toReal = 0 := by
              rw [(D.apply_eq_zero_iff i).mpr hi, ENNReal.toReal_zero]
            simp [hz]
      _ = δH / 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, sum_toReal, one_mul]
          ring
  have hL_exp : ∑ π : Equiv.Perm (Fin n), (F π).toReal * |Lpart π| ≤
      Real.sqrt (lightColorVar F D θ χ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun π => Real.sqrt (F π).toReal) (fun π => Real.sqrt (F π).toReal * |Lpart π|)
    have h1 : ∑ π : Equiv.Perm (Fin n),
        Real.sqrt (F π).toReal * (Real.sqrt (F π).toReal * |Lpart π|) =
        ∑ π : Equiv.Perm (Fin n), (F π).toReal * |Lpart π| := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have h2 : ∑ π : Equiv.Perm (Fin n), (Real.sqrt (F π).toReal) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, sum_toReal]
    have h3 : ∑ π : Equiv.Perm (Fin n), (Real.sqrt (F π).toReal * |Lpart π|) ^ 2 =
        lightColorVar F D θ χ := by
      simp_rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : π i ∉ heavyImages F θ i <;> simp [h, centeredBit]
    rw [h1, h2, h3, one_mul] at hcs
    have hnn : 0 ≤ ∑ π : Equiv.Perm (Fin n), (F π).toReal * |Lpart π| :=
      Finset.sum_nonneg fun π _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    calc ∑ π : Equiv.Perm (Fin n), (F π).toReal * |Lpart π|
        = Real.sqrt ((∑ π : Equiv.Perm (Fin n), (F π).toReal * |Lpart π|) ^ 2) :=
          (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (lightColorVar F D θ χ) := Real.sqrt_le_sqrt hcs
  calc ∑ π : Equiv.Perm (Fin n), (F π).toReal * |permColorDiscrepancy χ D π|
      ≤ ∑ π : Equiv.Perm (Fin n), (F π).toReal * (|Hpart π| + |Lpart π|) := by
        refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [hsplit π]; exact abs_add_le _ _
    _ = (∑ π : Equiv.Perm (Fin n), (F π).toReal * |Hpart π|) +
          (∑ π : Equiv.Perm (Fin n), (F π).toReal * |Lpart π|) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ δH / 2 + Real.sqrt (lightColorVar F D θ χ) := add_le_add hH_exp hL_exp

end CompositionCore

section Lemma15Statements

private lemma high_ent_good_coords {n : ℕ} (hn : 2 ≤ n) (F : PMF (Equiv.Perm (Fin n)))
    {ε : ℝ} (hε : 0 < ε)
    (hF : (1 - ε) * (n : ℝ) * Real.logb 2 n ≤ entropy F) :
    let J := Finset.univ.filter fun i : Fin n =>
      (1 - Real.sqrt ε) * Real.logb 2 n ≤ entropy (F.map (· i))
    (1 - Real.sqrt ε) * (n : ℝ) ≤ (J.card : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hsub := entropy_le_sum_entropy_map_eval (P := F.map (fun π (i : Fin n) => π i))
  have hinj : Function.Injective (fun (π : Equiv.Perm (Fin n)) (i : Fin n) => π i) :=
    fun _ _ h => Equiv.ext (congrFun h)
  rw [entropy_map_of_injective _ hinj] at hsub
  have hev : Real.logb 2 n - ε * Real.logb 2 n ≤
      ∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal * entropy (F.map (· i)) := by
    have hunif : ∀ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal = (n : ℝ)⁻¹ := fun i => by
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin]
    simp_rw [hunif, ← Finset.mul_sum]
    rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]
    have hF' : (Real.logb 2 n - ε * Real.logb 2 n) * (n : ℝ) ≤ entropy F :=
      hF.trans_eq' (by ring)
    refine hF'.trans (hsub.trans_eq ?_)
    refine Finset.sum_congr rfl fun i _ => by simp [PMF.map_comp, Function.comp_def]
  let g : Fin n → ℝ := fun i => entropy (F.map (· i))
  have hM : ∀ i ∈ (PMF.uniformOfFintype (Fin n)).support, g i ≤ Real.logb 2 n := fun i _ =>
    (entropy_le_log_card _).trans_eq (by rw [Fintype.card_fin])
  have hc_pos : 0 < Real.sqrt ε * Real.logb 2 n := mul_pos (Real.sqrt_pos.mpr hε) hlog_pos
  have hmarkov := pmf_markov_above_ge (PMF.uniformOfFintype (Fin n)) g
    (M := Real.logb 2 n) (δ := ε * Real.logb 2 n) (c := Real.sqrt ε * Real.logb 2 n)
    hM hc_pos hev
  have hdiv : (ε * Real.logb 2 n) / (Real.sqrt ε * Real.logb 2 n) = Real.sqrt ε := by
    have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hlog_ne : Real.logb 2 n ≠ 0 := hlog_pos.ne'
    calc (ε * Real.logb 2 n) / (Real.sqrt ε * Real.logb 2 n)
        = (Real.sqrt ε * Real.sqrt ε * Real.logb 2 n) / (Real.sqrt ε * Real.logb 2 n) := by
          rw [Real.mul_self_sqrt hε.le]
      _ = Real.sqrt ε := by field_simp [hsne, hlog_ne]
  have hset : {i : Fin n | Real.logb 2 n - Real.sqrt ε * Real.logb 2 n ≤ g i} =
      {i : Fin n | (1 - Real.sqrt ε) * Real.logb 2 n ≤ entropy (F.map (· i))} := by
    ext i; simp only [Set.mem_ofPred_eq, g]; constructor <;> intro h <;> linarith
  rw [hdiv, hset] at hmarkov
  rw [toOuterMeasure_toReal_eq_sum_ite] at hmarkov
  have hsum_eq : (∑ i : Fin n, ((PMF.uniformOfFintype (Fin n)) i).toReal *
        if i ∈ {i | (1 - Real.sqrt ε) * Real.logb 2 n ≤ entropy (F.map (· i))} then (1 : ℝ)
        else 0) =
      ((Finset.univ.filter fun i : Fin n =>
        (1 - Real.sqrt ε) * Real.logb 2 n ≤ entropy (F.map (· i))).card : ℝ) / (n : ℝ) := by
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fin,
      ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter]
    simp [div_eq_mul_inv]
  rw [hsum_eq, le_div_iff₀ hn_pos] at hmarkov
  exact hmarkov

/-- **Lemma 15** (Single-distribution Composition Lemma): for any distribution `F` on `Perm (Fin n)`
with `H[F] ≥ (1 - ε) n log₂ n`, there exists `J ⊆ Fin n` of size `≥ (1 - √ε) n` such that for any
`D` supported in `J` with `H_∞[D] ≥ k`, a random balanced two-coloring `χ` ensures small discrepancy
expectation (and hence small Markov tail) except with exponentially small probability. -/
theorem lemma15_perm_single {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (F : PMF (Equiv.Perm (Fin n))) {ε : ℝ} (hε : 0 < ε) (hε_small : ε ≤ 1 / 16)
    (hF : (1 - ε) * (n : ℝ) * Real.logb 2 n ≤ entropy F) :
    ∃ J : Finset (Fin n), (1 - Real.sqrt ε) * (n : ℝ) ≤ (J.card : ℝ) ∧
      ∀ (D : PMF (Fin n)) (k : ℕ) (t : ℝ),
        D.support ⊆ (J : Set (Fin n)) →
        (k : ℝ) ≤ minEntropy D →
        0 < t →
        let δH : ℝ := ε ^ (1 / 4 : ℝ)
        let θ : ℝ := (2 : ℝ) ^ ((Real.sqrt ε * Real.logb 2 n + 1) / δH) / (n : ℝ)
        ((uniformBalancedColoring n heven).toOuterMeasure
          {χ | (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) + t ^ 2 ≤
            lightColorVar F D θ χ}).toReal ≤
          ((n : ℝ) + 1) * Real.exp (-2 * t ^ 4 / θ) ∧
        ∀ χ : Fin n → Bool,
          lightColorVar F D θ χ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) + t ^ 2 →
          ∀ η : ℝ, 0 < η →
            (F.toOuterMeasure {π | η ≤ |permColorDiscrepancy χ D π|}).toReal ≤
              (δH / 2 + Real.sqrt ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) + t ^ 2)) / η := by
  classical
  let J := Finset.univ.filter fun i : Fin n =>
    (1 - Real.sqrt ε) * Real.logb 2 n ≤ entropy (F.map (· i))
  refine ⟨J, high_ent_good_coords hn F hε hF, fun D k t hsupp hk ht => ?_⟩
  dsimp only
  set δH : ℝ := ε ^ (1 / 4 : ℝ)
  set θ : ℝ := (2 : ℝ) ^ ((Real.sqrt ε * Real.logb 2 n + 1) / δH) / (n : ℝ)
  have hδH_pos : 0 < δH := Real.rpow_pos_of_pos hε _
  have hδH_lt : δH < 1 := by
    have hlt1 : ε < 1 := by linarith
    exact Real.rpow_lt_one hε.le hlt1 (by norm_num)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ_pos : 0 < θ := by positivity
  have hD_sq : ∑ i : Fin n, (D i).toReal ^ 2 ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    have hpt := (le_minEntropy_iff D).mp hk
    calc ∑ i : Fin n, (D i).toReal ^ 2
        ≤ ∑ i : Fin n, (D i).toReal * (2 : ℝ) ^ (-(k : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hpt i) ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (-(k : ℝ)) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  constructor
  · have hmc := lightColorVar_mcdiarmid heven F D hθ_pos (sq_pos_of_pos ht)
    have hsub : {χ : Fin n → Bool | (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) + t ^ 2 ≤
          lightColorVar F D θ χ} ⊆
        {χ : Fin n → Bool | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + t ^ 2 ≤
          lightColorVar F D θ χ} := by
      intro χ hχ
      simp only [Set.mem_ofPred_eq] at hχ ⊢
      linarith
    calc ((uniformBalancedColoring n heven).toOuterMeasure
          {χ | (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) + t ^ 2 ≤ lightColorVar F D θ χ}).toReal
        ≤ ((uniformBalancedColoring n heven).toOuterMeasure
            {χ | (1 / 4 : ℝ) * ∑ i : Fin n, (D i).toReal ^ 2 + t ^ 2 ≤
              lightColorVar F D θ χ}).toReal :=
          toOuterMeasure_toReal_mono (uniformBalancedColoring n heven) hsub
      _ ≤ ((n : ℝ) + 1) * Real.exp (-2 * (t ^ 2) ^ 2 / θ) := hmc
      _ = ((n : ℝ) + 1) * Real.exp (-2 * t ^ 4 / θ) := by congr 2; ring
  · intro χ hvar η hη
    have hlog_nn : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 ≤ n))
    have hheavy : ∀ i ∈ J, ((F.map (· i)).toOuterMeasure (heavyImages F θ i)).toReal ≤ δH := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hH_i : Real.logb 2 (Fintype.card (Fin n)) - Real.sqrt ε * Real.logb 2 n ≤
          entropy (F.map (· i)) := by
        rw [Fintype.card_fin]; linarith [hi.2]
      have hh := heavy_mass_le_of_entropy_ge (F.map (· i)) (A := Real.sqrt ε * Real.logb 2 n)
        (δ := δH) (mul_nonneg (Real.sqrt_nonneg _) hlog_nn) hδH_pos hδH_lt hH_i
      simpa only [Fintype.card_fin, heavyImages] using hh
    have hexp := permColorDiscrepancy_expectation_le F D J hsupp hheavy χ
    have hexp2 : ∑ π : Equiv.Perm (Fin n), (F π).toReal * |permColorDiscrepancy χ D π| ≤
        δH / 2 + Real.sqrt ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) + t ^ 2) :=
      hexp.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hvar))
    have hmk := pmf_markov_le F (fun π => |permColorDiscrepancy χ D π|)
      (fun _ _ => abs_nonneg _) hη hexp2
    exact hmk

private lemma log_le_rpow_div (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    Real.log n ≤ a⁻¹ * (n : ℝ) ^ a := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log ((n : ℝ) ^ a) ≤ (n : ℝ) ^ a - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos a)
  rw [Real.log_rpow hn_pos] at h1
  have h2 : a * Real.log n ≤ (n : ℝ) ^ a := by linarith
  calc Real.log n = a⁻¹ * (a * Real.log n) := by field_simp [ha.ne']
    _ ≤ a⁻¹ * (n : ℝ) ^ a := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ha.le)

/-- **Simultaneous Lemma 15**: holds simultaneously for all `j : Fin r'` (`r' ≤ n`) and all
distributions `D` supported in `J j` with high min-entropy, eliminating adaptive-`D` circularity
in the two-round `bPC(n, 7)` proof. -/
theorem lemma15_perm_simultaneous :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (heven : Even n) (r' : ℕ), r' ≤ n →
      ∀ F : Fin r' → PMF (Equiv.Perm (Fin n)),
      (∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 116) * (n : ℝ) * Real.logb 2 n ≤ entropy (F j)) →
      ∃ J : Fin r' → Finset (Fin n),
        (∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 58) * (n : ℝ) ≤ ((J j).card : ℝ)) ∧
        (1 - 1 / (n : ℝ) ≤
          ((uniformBalancedColoring n heven).toOuterMeasure
            {χ : Fin n → Bool |
              ∀ (j : Fin r') (D : PMF (Fin n)),
                D.support ⊆ (J j : Set (Fin n)) →
                (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤ minEntropy D →
                ∑ π : Equiv.Perm (Fin n), ((F j) π).toReal *
                  |permColorDiscrepancy χ D π| ≤ 1 / 100}).toReal) := by
  classical
  let C₁ : ℝ := 2 ^ 17 + 3 * 2 ^ 17 + Real.log 2
  let M₂₉ : ℝ := (2 : ℝ) ^ (29 : ℕ)
  let C₂ : ℝ := (2 * (1 / (2 : ℝ) ^ 16) ^ 2) / (2 : ℝ) ^ M₂₉
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (((C₁ + 1) / C₂) ^ ((2 : ℝ) ^ (17 : ℕ)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 : ℝ) ^ ((2 : ℝ) ^ (15 : ℕ) + 24))
  refine ⟨max N₁ (max N₂ 16), fun n hn heven r' hr' F hF => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnN2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let ε : ℝ := 1 / (2 : ℝ) ^ 116
  have hε : 0 < ε := by positivity
  have hsqrt_ε : Real.sqrt ε = 1 / (2 : ℝ) ^ 58 := by
    rw [show ε = (1 / (2 : ℝ) ^ 58) ^ 2 by norm_num [ε], Real.sqrt_sq (by positivity)]
  let J : Fin r' → Finset (Fin n) := fun j =>
    Finset.univ.filter fun i : Fin n =>
      (1 - 1 / (2 : ℝ) ^ 58) * Real.logb 2 n ≤ entropy ((F j).map (· i))
  have hJ_card : ∀ j : Fin r', (1 - 1 / (2 : ℝ) ^ 58) * (n : ℝ) ≤ ((J j).card : ℝ) := by
    intro j
    have hc := high_ent_good_coords (by omega) (F j) hε (hF j)
    simpa [J, hsqrt_ε] using hc
  let k : ℕ := Nat.floor ((1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 3 : ℝ))
  let K : ℕ := 2 ^ k
  have hn_pow2 : (2 : ℝ) ^ ((2 : ℝ) ^ (15 : ℕ) + 24) < (n : ℝ) :=
    lt_of_lt_of_le hN₂ (by exact_mod_cast hnN2)
  have hlog2_ge : (2 ^ 15 + 24 : ℝ) ≤ Real.logb 2 n := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn_pow2.le
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    norm_num at hlog ⊢
    exact hlog
  have hk_real_ge : (16 : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 3 : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ Real.logb 2 n by linarith]
  have hk_ge : 16 ≤ k := Nat.le_floor hk_real_ge
  have hk_le_expr : (k : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 3 : ℝ) :=
    Nat.floor_le (by linarith)
  have hK_pos : 0 < K := pow_pos (by norm_num) k
  have hK_ge : 2 ^ 16 ≤ K := Nat.pow_le_pow_right (by norm_num) hk_ge
  have hK_real_le : (K : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 15) := by
    have hk_le' : (k : ℝ) ≤ (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n := by linarith
    calc (K : ℝ) = (2 : ℝ) ^ (k : ℝ) := by exact_mod_cast (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ ((1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le'
      _ = (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 15) := by
          rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos]
  let δH : ℝ := 1 / (2 : ℝ) ^ 29
  let θ : ℝ := (2 : ℝ) ^ (((1 / (2 : ℝ) ^ 58) * Real.logb 2 n + 1) / δH) / (n : ℝ)
  have hθ_eq : θ = (2 : ℝ) ^ M₂₉ * (n : ℝ) ^ (1 / (2 : ℝ) ^ 29 - 1) := by
    dsimp only [θ, δH, M₂₉]
    have h1 : ((1 / (2 : ℝ) ^ 58) * Real.logb 2 n + 1) / (1 / (2 : ℝ) ^ 29 : ℝ) =
        (2 : ℝ) ^ (29 : ℕ) + Real.logb 2 n * (1 / (2 : ℝ) ^ 29) := by
      ring
    rw [h1, Real.rpow_add two_pos, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) hn_pos, mul_div_assoc,
      Real.rpow_sub hn_pos, Real.rpow_one]
  have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
  let tM : ℝ := 1 / (2 : ℝ) ^ 16
  have htM_pos : 0 < tM := by positivity
  let goodPair (j : Fin r') (S : Finset (Fin n)) (χ : Fin n → Bool) : Prop :=
    ∀ hS : S.Nonempty,
      lightColorVar (F j) (PMF.uniformOfFinset S hS) θ χ < (1 / 4 : ℝ) * (K : ℝ)⁻¹ + tM
  let badPair (j : Fin r') (S : Finset (Fin n)) : Set (Fin n → Bool) :=
    {χ | ¬ goodPair j S χ}
  let badAll : Set (Fin n → Bool) :=
    {χ | ∃ j : Fin r', ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S}
  have hpair_prob : ∀ (j : Fin r') (S : Finset (Fin n)) (hS : S ∈ (J j).powersetCard K),
      ((uniformBalancedColoring n heven).toOuterMeasure (badPair j S)).toReal ≤
        ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) := by
    intro j S hS
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hS.2]; exact hK_pos)
    have hmc := lightColorVar_mcdiarmid heven (F j) (PMF.uniformOfFinset S hSne) hθ_pos htM_pos
    have hsq_unif : ∑ i : Fin n, ((PMF.uniformOfFinset S hSne) i).toReal ^ 2 = (K : ℝ)⁻¹ := by
      have hcard_pos : (0 : ℝ) < S.card := by rw [hS.2]; exact_mod_cast hK_pos
      calc ∑ i : Fin n, ((PMF.uniformOfFinset S hSne) i).toReal ^ 2
          = ∑ i : Fin n, if i ∈ S then (S.card : ℝ)⁻¹ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S <;> simp [PMF.uniformOfFinset_apply, hi]
        _ = ∑ _i ∈ S, (S.card : ℝ)⁻¹ ^ 2 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = (S.card : ℝ) * (S.card : ℝ)⁻¹ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (S.card : ℝ)⁻¹ := by field_simp [hcard_pos.ne']
        _ = (K : ℝ)⁻¹ := by rw [hS.2]
    refine le_trans (toOuterMeasure_toReal_mono (uniformBalancedColoring n heven) ?_) hmc
    intro χ hχ
    simp only [badPair, goodPair, Set.mem_ofPred_eq, not_forall, not_lt] at hχ ⊢
    rcases hχ with ⟨_, hle⟩
    rwa [hsq_unif]
  have hunion : ((uniformBalancedColoring n heven).toOuterMeasure badAll).toReal ≤
      ∑ j : Fin r', ∑ S ∈ (J j).powersetCard K,
        ((uniformBalancedColoring n heven).toOuterMeasure (badPair j S)).toReal := by
    let Ubal := uniformBalancedColoring n heven
    have h1 : (Ubal.toOuterMeasure badAll).toReal ≤
        ∑ j : Fin r', (Ubal.toOuterMeasure
          {χ | ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S}).toReal := by
      dsimp only [badAll]
      simp_rw [toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun χ _ => ?_
      by_cases hex : ∃ j : Fin r', ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S
      · rcases hex with ⟨j₀, S₀, hS₀, hb₀⟩
        have hpos : (∃ j : Fin r', ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S) :=
          ⟨j₀, S₀, hS₀, hb₀⟩
        rw [ite_eq_left hpos, mul_one]
        have hf_nn : ∀ j : Fin r', 0 ≤ (Ubal χ).toReal *
            if ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S then (1 : ℝ) else 0 :=
          fun j => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
        calc (Ubal χ).toReal
            = (Ubal χ).toReal *
                if ∃ S ∈ (J j₀).powersetCard K, χ ∈ badPair j₀ S then (1 : ℝ) else 0 := by
              rw [ite_eq_left ⟨S₀, hS₀, hb₀⟩, mul_one]
          _ ≤ ∑ j : Fin r', (Ubal χ).toReal *
                if ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S then (1 : ℝ) else 0 :=
              Finset.single_le_sum (fun j _ => hf_nn j) (Finset.mem_univ j₀)
      · rw [ite_eq_right hex, mul_zero]
        exact Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg (by
          split_ifs <;> positivity)
    refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
    simp_rw [toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun χ _ => ?_
    by_cases hex : ∃ S ∈ (J j).powersetCard K, χ ∈ badPair j S
    · rcases hex with ⟨S₀, hS₀, hb₀⟩
      rw [ite_eq_left ⟨S₀, hS₀, hb₀⟩, mul_one]
      have hf_nn : ∀ S ∈ (J j).powersetCard K, 0 ≤ (Ubal χ).toReal *
          if χ ∈ badPair j S then (1 : ℝ) else 0 :=
        fun S _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      calc (Ubal χ).toReal
          = (Ubal χ).toReal * if χ ∈ badPair j S₀ then (1 : ℝ) else 0 := by
            rw [ite_eq_left hb₀, mul_one]
        _ ≤ ∑ S ∈ (J j).powersetCard K, (Ubal χ).toReal *
              if χ ∈ badPair j S then (1 : ℝ) else 0 :=
            Finset.single_le_sum hf_nn hS₀
    · rw [ite_eq_right hex, mul_zero]
      exact Finset.sum_nonneg fun S _ => mul_nonneg ENNReal.toReal_nonneg (by
        split_ifs <;> positivity)
  have hchoose_le : ∀ j : Fin r', ((J j).powersetCard K).card ≤ n ^ K := by
    intro j
    rw [Finset.card_powersetCard]
    have hmono : (J j).card.choose K ≤ n.choose K :=
      Nat.choose_le_choose K (by simpa [Fintype.card_fin] using Finset.card_le_univ (J j))
    refine hmono.trans ?_
    exact (Nat.choose_le_descFactorial n K).trans (Nat.descFactorial_le_pow n K)
  have hbad_prob : ((uniformBalancedColoring n heven).toOuterMeasure badAll).toReal ≤
      1 / (n : ℝ) := by
    have hcount_le : (∑ j : Fin r', ∑ _S ∈ (J j).powersetCard K,
          ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ)) ≤
        (n : ℝ) * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) := by
      calc ∑ j : Fin r', ∑ _S ∈ (J j).powersetCard K,
            ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ)
          = ∑ j : Fin r', (((J j).powersetCard K).card : ℝ) *
              (((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ)) := by
            refine Finset.sum_congr rfl fun j _ => by simp
        _ ≤ ∑ _j : Fin r', (n : ℝ) ^ K * (((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ)) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hchoose_le j
        _ = (r' : ℝ) * ((n : ℝ) ^ K * (((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ))) := by
            simp
        _ ≤ (n : ℝ) * ((n : ℝ) ^ K * (((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ))) := by
            gcongr
        _ = (n : ℝ) * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) := by ring
    have hprod_le : (n : ℝ) ^ 2 * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) ≤ 1 := by
      have hpos1 : 0 < (n : ℝ) ^ 2 * (n : ℝ) ^ K * ((n : ℝ) + 1) := by positivity
      have hexp_pos : 0 < Real.exp (-2 * tM ^ 2 / θ) := Real.exp_pos _
      rw [← le_div_iff₀ hexp_pos, one_div, ← Real.exp_neg, ← Real.log_le_iff_le_exp hpos1]
      have hlog_eq : Real.log ((n : ℝ) ^ 2 * (n : ℝ) ^ K * ((n : ℝ) + 1)) =
          2 * Real.log n + (K : ℝ) * Real.log n + Real.log ((n : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog_2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
        Real.log_mul (by positivity) hn_pos.ne'
      have hlog_bd := log_le_rpow_div n (by omega) (a := 1 / (2 : ℝ) ^ 17) (by positivity)
      have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) :=
        Real.one_le_rpow hn1 (by norm_num)
      have hlog_bd1 : Real.log n ≤ 2 ^ 17 * (n : ℝ) ^ (1 / (2 : ℝ) ^ 17 : ℝ) := by
        simpa [one_div] using hlog_bd
      have hlog_bd2 : Real.log n ≤ 2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
        calc Real.log n ≤ 2 ^ 17 * (n : ℝ) ^ (1 / (2 : ℝ) ^ 17 : ℝ) := hlog_bd1
          _ ≤ 2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
              gcongr; norm_num
      have hK_log : (K : ℝ) * Real.log n ≤
          2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
        calc (K : ℝ) * Real.log n
            ≤ (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 15 : ℝ) *
                (2 ^ 17 * (n : ℝ) ^ (1 / (2 : ℝ) ^ 17 : ℝ)) := by
              exact mul_le_mul hK_real_le hlog_bd1 (Real.log_nonneg hn1) (by positivity)
          _ = 2 ^ 17 * ((n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 15 : ℝ) *
                (n : ℝ) ^ (1 / (2 : ℝ) ^ 17 : ℝ)) := by ring
          _ = 2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 15 + 1 / (2 : ℝ) ^ 17 : ℝ) := by
              rw [← Real.rpow_add hn_pos]
          _ ≤ 2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
              gcongr; norm_num
      have hlhs_le : 2 * Real.log n + (K : ℝ) * Real.log n + Real.log ((n : ℝ) + 1) ≤
          C₁ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
        have h1 : Real.log 2 ≤ Real.log 2 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith only [this, hn_rpow_ge1]
        have hC1 : C₁ = 2 ^ 17 + 3 * 2 ^ 17 + Real.log 2 := rfl
        calc 2 * Real.log n + (K : ℝ) * Real.log n + Real.log ((n : ℝ) + 1)
            ≤ 2 * (2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ)) +
                (2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ)) +
                (Real.log 2 + 2 ^ 17 * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ)) := by
              linarith only [hlog_n1, hlog_2n, hlog_bd2, hK_log]
          _ ≤ (2 ^ 17 + 3 * 2 ^ 17 + Real.log 2) * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
              linarith only [h1]
          _ = C₁ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by rw [hC1]
      have hrhs_eq : -(-2 * tM ^ 2 / θ) = C₂ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 29 : ℝ) := by
        rw [show -(-2 * tM ^ 2 / θ) = (2 * tM ^ 2) * θ⁻¹ by ring, hθ_eq, mul_inv]
        have hr1 : ((n : ℝ) ^ (1 / (2 : ℝ) ^ 29 - 1 : ℝ))⁻¹ =
            (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 29 : ℝ) := by
          rw [← Real.rpow_neg hn_pos.le]; congr 1; ring
        rw [hr1]
        dsimp only [C₂, tM]
        ring
      have hgap : (C₁ + 1) / C₂ ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ 16 - 1 / (2 : ℝ) ^ 29 : ℝ) := by
        have hgt : ((C₁ + 1) / C₂) ^ ((2 : ℝ) ^ (17 : ℕ)) < (n : ℝ) :=
          lt_of_lt_of_le hN₁ (by exact_mod_cast hnN1)
        have hpow_le : (C₁ + 1) / C₂ ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ 17 : ℝ) := by
          have hpos_base : 0 ≤ (C₁ + 1) / C₂ := by positivity
          calc (C₁ + 1) / C₂
              = (((C₁ + 1) / C₂) ^ ((2 : ℝ) ^ (17 : ℕ))) ^ (1 / (2 : ℝ) ^ 17 : ℝ) := by
                rw [← Real.rpow_mul hpos_base]
                norm_num
            _ ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ 17 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hgt.le (by positivity)
        refine hpow_le.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
      have hC2_pos : 0 < C₂ := by positivity
      have hsplit_exp : C₁ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) ≤
          C₂ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 29 : ℝ) := by
        have hmul : C₁ + 1 ≤ C₂ * (n : ℝ) ^ (1 / (2 : ℝ) ^ 16 - 1 / (2 : ℝ) ^ 29 : ℝ) :=
          (div_le_iff₀' hC2_pos).mp hgap
        calc C₁ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ)
            ≤ (C₁ + 1) * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
              gcongr; linarith only
          _ ≤ (C₂ * (n : ℝ) ^ (1 / (2 : ℝ) ^ 16 - 1 / (2 : ℝ) ^ 29 : ℝ)) *
                (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ) := by
              gcongr
          _ = C₂ * ((n : ℝ) ^ (1 / (2 : ℝ) ^ 16 - 1 / (2 : ℝ) ^ 29 : ℝ) *
                (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 16 : ℝ)) := by ring
          _ = C₂ * (n : ℝ) ^ (1 - 1 / (2 : ℝ) ^ 29 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; congr 2; ring
      rw [hlog_eq, hrhs_eq]
      linarith only [hlhs_le, hsplit_exp]
    have hdiv_n : (n : ℝ) * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) ≤
        1 / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc ((n : ℝ) * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ)) * (n : ℝ)
          = (n : ℝ) ^ 2 * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) := by ring
        _ ≤ 1 := hprod_le
    calc ((uniformBalancedColoring n heven).toOuterMeasure badAll).toReal
        ≤ ∑ j : Fin r', ∑ S ∈ (J j).powersetCard K,
            ((uniformBalancedColoring n heven).toOuterMeasure (badPair j S)).toReal := hunion
      _ ≤ ∑ j : Fin r', ∑ _S ∈ (J j).powersetCard K,
            ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun S hS => hpair_prob j S hS
      _ ≤ (n : ℝ) * (n : ℝ) ^ K * ((n : ℝ) + 1) * Real.exp (-2 * tM ^ 2 / θ) := hcount_le
      _ ≤ 1 / (n : ℝ) := hdiv_n
  refine ⟨J, hJ_card, ?_⟩
  have hcompl := toOuterMeasure_toReal_add_compl (uniformBalancedColoring n heven) badAll
  have hsub_compl : badAllᶜ ⊆
      {χ : Fin n → Bool |
        ∀ (j : Fin r') (D : PMF (Fin n)),
          D.support ⊆ (J j : Set (Fin n)) →
          (1 - 1 / (2 : ℝ) ^ 15) * Real.logb 2 n - (2 ^ 15 + 2 : ℝ) ≤ minEntropy D →
          ∑ π : Equiv.Perm (Fin n), ((F j) π).toReal * |permColorDiscrepancy χ D π| ≤ 1 / 100} := by
    intro χ hχ
    simp only [Set.mem_compl_iff, badAll, Set.mem_ofPred_eq, not_exists, not_and] at hχ ⊢
    intro j D hD_supp hD_min
    have hk_min : (k : ℝ) ≤ minEntropy D := le_trans hk_le_expr (by linarith only [hD_min])
    obtain ⟨mix, hD_eq⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy D hk_min
    have hmix_sub : ∀ S ∈ mix.support, S.1 ∈ (J j).powersetCard K := by
      intro S hS
      rw [Finset.mem_powersetCard]
      refine ⟨fun a ha => ?_, S.2⟩
      have hD_pos : 0 < (D a).toReal := by
        rw [hD_eq, bind_apply_toReal]
        have hterm_pos : 0 < (mix S).toReal *
            ((PMF.uniformOfFinset S.1 (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k
              two_ne_zero)))) a).toReal := by
          have hm : 0 < (mix S).toReal := ENNReal.toReal_pos ((PMF.mem_support_iff mix S).mp hS)
            (PMF.apply_ne_top mix S)
          have hu : ((PMF.uniformOfFinset S.1 (Finset.card_ne_zero.mp (S.2.trans_ne
              (pow_ne_zero k two_ne_zero)))) a).toReal = (S.1.card : ℝ)⁻¹ := by
            simp [PMF.uniformOfFinset_apply, ha]
          have hcard_pos : (0 : ℝ) < S.1.card := by rw [S.2]; exact_mod_cast hK_pos
          rw [hu]
          exact mul_pos hm (inv_pos.mpr hcard_pos)
        let term : {S : Finset (Fin n) // S.card = K} → ℝ := fun T =>
          (mix T).toReal * ((PMF.uniformOfFinset T.1 (Finset.card_ne_zero.mp
            (T.2.trans_ne (pow_ne_zero k two_ne_zero)))) a).toReal
        exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := term)
          (fun T _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ S))
      have ha_supp : a ∈ D.support := by
        rw [PMF.mem_support_iff]
        intro h0
        rw [h0, ENNReal.toReal_zero] at hD_pos
        exact lt_irrefl 0 hD_pos
      exact hD_supp ha_supp
    have hheavy : ∀ i ∈ J j, (((F j).map (· i)).toOuterMeasure (heavyImages (F j) θ i)).toReal ≤
        δH := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hH_i : Real.logb 2 (Fintype.card (Fin n)) - (1 / (2 : ℝ) ^ 58) * Real.logb 2 n ≤
          entropy ((F j).map (· i)) := by
        rw [Fintype.card_fin]; exact (hi.2).trans_eq' (by ring)
      have hδ_pos : 0 < δH := by positivity
      have hδ_lt : δH < 1 := by norm_num [δH]
      have hh := heavy_mass_le_of_entropy_ge ((F j).map (· i))
        (A := (1 / (2 : ℝ) ^ 58) * Real.logb 2 n) (δ := δH) (by positivity) hδ_pos hδ_lt hH_i
      simpa only [Fintype.card_fin, heavyImages] using hh
    have hS_bound : ∀ S ∈ mix.support,
        ∑ π : Equiv.Perm (Fin n), ((F j) π).toReal *
          |permColorDiscrepancy χ (PMF.uniformOfFinset S.1
            (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) π| ≤
          1 / 100 := by
      intro S hS
      have hnot_bad := hχ j S.1 (hmix_sub S hS)
      simp only [badPair, goodPair, Set.mem_ofPred_eq, not_not] at hnot_bad
      have hSne : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; exact hK_pos)
      have hvar := hnot_bad hSne
      have hJS : (PMF.uniformOfFinset S.1 hSne).support ⊆ (J j : Set (Fin n)) := by
        intro a ha
        rw [PMF.mem_support_iff] at ha
        have haS : a ∈ S.1 := by
          by_contra hna
          apply ha
          simp [PMF.uniformOfFinset_apply, hna]
        exact (Finset.mem_powersetCard.mp (hmix_sub S hS)).1 haS
      have hexp := permColorDiscrepancy_expectation_le (F j) (PMF.uniformOfFinset S.1 hSne)
        (J j) hJS hheavy χ
      have hnum : δH / 2 + Real.sqrt ((1 / 4 : ℝ) * (K : ℝ)⁻¹ + tM) ≤ 1 / 100 := by
        have hK_inv : (K : ℝ)⁻¹ ≤ 1 / (2 : ℝ) ^ 16 := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by exact_mod_cast hK_ge)
        have hsq : (1 / 4 : ℝ) * (K : ℝ)⁻¹ + tM ≤ (1 / 128 : ℝ) ^ 2 := by
          have htM_eq : tM = 1 / (2 : ℝ) ^ 16 := rfl
          linarith only [hK_inv, htM_eq]
        have hsqrt_le : Real.sqrt ((1 / 4 : ℝ) * (K : ℝ)⁻¹ + tM) ≤ 1 / 128 := by
          calc Real.sqrt ((1 / 4 : ℝ) * (K : ℝ)⁻¹ + tM)
              ≤ Real.sqrt ((1 / 128 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 / 128 := Real.sqrt_sq (by norm_num)
        have hδH_eq : δH = 1 / (2 : ℝ) ^ 29 := rfl
        linarith only [hsqrt_le, hδH_eq]
      exact hexp.trans (le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt hvar.le)) hnum)
    have hD_decomp : ∀ π : Equiv.Perm (Fin n),
        permColorDiscrepancy χ D π = ∑ S : {S : Finset (Fin n) // S.card = K},
          (mix S).toReal * permColorDiscrepancy χ (PMF.uniformOfFinset S.1
            (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) π := by
      intro π
      simp_rw [permColorDiscrepancy_eq_centered, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hDi : (D i).toReal = ∑ S : {S : Finset (Fin n) // S.card = K},
          (mix S).toReal * ((PMF.uniformOfFinset S.1
            (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) i).toReal := by
        rw [hD_eq, bind_apply_toReal]
      rw [hDi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => by ring
    calc ∑ π : Equiv.Perm (Fin n), ((F j) π).toReal * |permColorDiscrepancy χ D π|
        ≤ ∑ π : Equiv.Perm (Fin n), ((F j) π).toReal *
            ∑ S : {S : Finset (Fin n) // S.card = K},
              (mix S).toReal * |permColorDiscrepancy χ (PMF.uniformOfFinset S.1
                (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) π| := by
          refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [hD_decomp π]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∑ S : {S : Finset (Fin n) // S.card = K}, (mix S).toReal *
            ∑ π : Equiv.Perm (Fin n), ((F j) π).toReal *
              |permColorDiscrepancy χ (PMF.uniformOfFinset S.1
                (Finset.card_ne_zero.mp (S.2.trans_ne (pow_ne_zero k two_ne_zero)))) π| := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun π _ => by ring
      _ ≤ ∑ S : {S : Finset (Fin n) // S.card = K}, (mix S).toReal * (1 / 100 : ℝ) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : S ∈ mix.support
          · exact mul_le_mul_of_nonneg_left (hS_bound S hS) ENNReal.toReal_nonneg
          · have hz : (mix S).toReal = 0 := by
              rw [(mix.apply_eq_zero_iff S).mpr hS, ENNReal.toReal_zero]
            simp [hz]
      _ = 1 / 100 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hmono := toOuterMeasure_toReal_mono (uniformBalancedColoring n heven) hsub_compl
  linarith only [hcompl, hbad_prob, hmono]

end Lemma15Statements

end Papers.lipics_itcs_2026_110
