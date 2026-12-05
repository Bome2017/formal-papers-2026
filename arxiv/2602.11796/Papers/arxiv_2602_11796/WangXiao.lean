module

public import Papers.arxiv_2602_11796.ExactSize

import PaperLib.Combinatorics.SetFamily.MaximalIntersecting
import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Wang–Xiao Permutation Diversity Bound
Formalizes the Wang–Xiao upper bound `permDiversity ℱ ≤ (n - 2)! - (n - 3)!` for every
intersecting family `ℱ ⊆ S_n` once `2 ^ 110 ≤ n`, via Kupavskii's spread approximation,
maximal intersecting bases, the `2`-uniform star-or-triangle dichotomy, and a derangement
reduction on `(n - 2)`-coordinates (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset
open PaperLib

/-! ### 1. Numeric, Factorial, and Derangement Estimates -/

section NumericHelpers

/-- For `4 ≤ m`, the derangement count `numDerangements m` satisfies `m! ≤ 3 * d_m`. -/
theorem factorial_le_three_mul_numDerangements {m : ℕ} (hm : 4 ≤ m) :
    m.factorial ≤ 3 * numDerangements m := by
  have happrox := abs_numDerangements_sub_div_exp_le m
  have hlow : (m.factorial : ℝ) / Real.exp 1 - (numDerangements m : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
    (abs_sub_le_iff.mp happrox).2
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfact_ge : (24 : ℝ) ≤ (m.factorial : ℝ) := by
    exact_mod_cast (show 24 = Nat.factorial 4 by decide) ▸ Nat.factorial_le hm
  have hdiv1 : (m.factorial : ℝ) / (272 / 100) ≤ (m.factorial : ℝ) / Real.exp 1 :=
    div_le_div_of_nonneg_left (by positivity) hexp_pos hexp_lt.le
  have hdiv2 : 1 / ((m : ℝ) + 1) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hreal : (m.factorial : ℝ) ≤ 3 * (numDerangements m : ℝ) := by linarith
  exact_mod_cast hreal

private lemma factorial_sub_two_sub_sub_three {n : ℕ} (hn : 4 ≤ n) :
    (n - 2).factorial - (n - 3).factorial = (n - 3) * (n - 3).factorial := by
  rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ, Nat.add_one_mul,
    Nat.add_sub_cancel]

private lemma factorial_eq_mul_sub_three {n : ℕ} (hn : 3 ≤ n) :
    n.factorial = n * (n - 1) * (n - 2) * (n - 3).factorial := by
  have h1 : n - 3 + 1 = n - 2 := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  have h3 : n - 1 + 1 = n := by omega
  calc n.factorial
      = (n - 1 + 1).factorial := by rw [h3]
    _ = n * (n - 1).factorial := by rw [Nat.factorial_succ, h3]
    _ = n * ((n - 2 + 1).factorial) := by rw [h2]
    _ = n * ((n - 1) * (n - 2).factorial) := by rw [Nat.factorial_succ, h2]
    _ = n * ((n - 1) * ((n - 3 + 1).factorial)) := by rw [h1]
    _ = n * (n - 1) * (n - 2) * (n - 3).factorial := by
        rw [Nat.factorial_succ, h1]; ring

private lemma spread_params_bound {n : ℕ} (hn : 2 ^ 110 ≤ n) :
    let R : ℝ := (n : ℝ) / Real.exp 1
    let r : ℝ := (2 : ℝ) ^ 12 * Real.logb 2 (2 * (n : ℝ)) + 10
    2 * (3 : ℝ) ≤ r ∧ r < R ∧ (r / R) ^ (3 + 1) * (n.factorial : ℝ) ≤ ((n - 3).factorial : ℝ) := by
  intro R r
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow 110 2 (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ 2 * (n : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 3 ≤ 2 ^ 110 by norm_num).trans hn
        linarith)
    rwa [Real.le_log_iff_exp_le (by positivity)]
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := by linarith
  have hlogb_nn : 0 ≤ Real.logb 2 (2 * (n : ℝ)) := by
    rw [Real.logb]; exact div_nonneg hlog_nn (Real.log_pos one_lt_two).le
  have hr_q : 2 * (3 : ℝ) ≤ r := by dsimp [r]; linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr_le : r ≤ 2 ^ 13 * Real.log (2 * (n : ℝ)) + 10 := by
    dsimp [r]
    have hlogb_le : Real.logb 2 (2 * (n : ℝ)) ≤ 2 * Real.log (2 * (n : ℝ)) := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      nlinarith
    linarith
  have her_le : Real.exp 1 * r ≤ 2 ^ 15 * Real.log (2 * (n : ℝ)) := by
    have hr1 : r ≤ 8193 * Real.log (2 * (n : ℝ)) := by
      have : (10 : ℝ) ≤ 1 * Real.log (2 * (n : ℝ)) := by
        have hbig : Real.exp 10 ≤ 2 * (n : ℝ) := by
          have hexp10 : Real.exp 10 = (Real.exp 1) ^ 10 := by simp [← Real.exp_nat_mul]
          have hpow : (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 :=
            pow_le_pow_left₀ hexp_pos.le hexp_lt3.le 10
          have hn_big : (3 : ℝ) ^ 10 ≤ 2 * (n : ℝ) := by
            have : 3 ^ 10 ≤ 2 ^ 110 := by norm_num
            exact_mod_cast this.trans (hn.trans (Nat.le_mul_of_pos_left n (by norm_num)))
          linarith
        have h10 : 10 ≤ Real.log (2 * (n : ℝ)) :=
          (Real.le_log_iff_exp_le (by positivity)).mpr hbig
        linarith
      linarith
    have hr_nn : 0 ≤ r := by linarith
    calc Real.exp 1 * r ≤ 3 * (8193 * Real.log (2 * (n : ℝ))) :=
          mul_le_mul hexp_lt3.le hr1 hr_nn (by norm_num)
      _ ≤ 2 ^ 15 * Real.log (2 * (n : ℝ)) := by nlinarith
  have hlog_pow2 :
      (Real.log (2 * (n : ℝ)) / 6) ^ 2 / 2 ≤ Real.exp (Real.log (2 * (n : ℝ)) / 6) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := Real.log (2 * (n : ℝ)) / 6) (by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog_pow12 : (Real.log (2 * (n : ℝ))) ^ 12 ≤ 6 ^ 12 * 2 ^ 7 * (n : ℝ) := by
    have hpow6 := pow_le_pow_left₀ (by positivity) hlog_pow2 6
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
      Real.exp_log (by positivity)] at hpow6
    have heq : ((Real.log (2 * (n : ℝ)) / 6) ^ 2 / 2) ^ 6 =
        (Real.log (2 * (n : ℝ))) ^ 12 / (6 ^ 12 * 2 ^ 6) := by ring
    rw [heq, div_le_iff₀ (by positivity)] at hpow6
    linarith
  have her12 : (Real.exp 1 * r) ^ 12 ≤ (n : ℝ) ^ 3 := by
    have hpow12 := pow_le_pow_left₀ (by positivity) her_le 12
    have h612 : (6 : ℝ) ^ 12 * 2 ^ 7 ≤ 2 ^ 39 := by norm_num
    have hn2 : (2 : ℝ) ^ 219 ≤ (n : ℝ) ^ 2 := by
      have hnat : 2 ^ 219 ≤ n ^ 2 := by
        calc 2 ^ 219 ≤ 2 ^ 220 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          _ = (2 ^ 110) ^ 2 := by ring
          _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
      exact_mod_cast hnat
    calc (Real.exp 1 * r) ^ 12
        ≤ (2 ^ 15 * Real.log (2 * (n : ℝ))) ^ 12 := hpow12
      _ = 2 ^ 180 * (Real.log (2 * (n : ℝ))) ^ 12 := by ring
      _ ≤ 2 ^ 180 * (6 ^ 12 * 2 ^ 7 * (n : ℝ)) := by gcongr
      _ ≤ 2 ^ 180 * (2 ^ 39 * (n : ℝ)) := by gcongr
      _ = 2 ^ 219 * (n : ℝ) := by ring
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  have her4 : (Real.exp 1 * r) ^ 4 ≤ (n : ℝ) := by
    by_contra! hlt
    have hlt3 := pow_lt_pow_left₀ hlt hn_pos.le (by norm_num : 3 ≠ 0)
    have heq : ((Real.exp 1 * r) ^ 4) ^ 3 = (Real.exp 1 * r) ^ 12 := by ring
    linarith
  have her_gt1 : 1 < Real.exp 1 * r := by
    have hexp2 : 2 < Real.exp 1 := Real.exp_one_gt_two
    nlinarith
  have her_lt_pow4 : Real.exp 1 * r < (Real.exp 1 * r) ^ 4 := by
    have h1 : Real.exp 1 * r < (Real.exp 1 * r) ^ 2 := by nlinarith
    have h2 : (Real.exp 1 * r) ^ 2 < (Real.exp 1 * r) ^ 4 := by nlinarith
    linarith
  have hrR : r < R := by
    dsimp [R]
    rw [lt_div_iff₀ hexp_pos, mul_comm]
    linarith
  refine ⟨hr_q, hrR, ?_⟩
  have hdiv_eq : (r / R) ^ 4 = (Real.exp 1 * r) ^ 4 / (n : ℝ) ^ 4 := by
    dsimp [R]; rw [div_div_eq_mul_div, div_pow, mul_comm r (Real.exp 1)]
  have hfact_eq : (n.factorial : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) := by
    have hn3 : 3 ≤ n := le_trans (by norm_num : 3 ≤ 2 ^ 110) hn
    have hnat := congrArg (Nat.cast (R := ℝ)) (factorial_eq_mul_sub_three hn3)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hnat
    exact hnat
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 3 ≤ 2 ^ 110 by norm_num).trans hn
  have hpoly_le : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    have : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    have : (n : ℝ) - 2 ≤ (n : ℝ) := by linarith
    calc (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
        ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 := by ring
  rw [show (3 + 1 : ℕ) = 4 by rfl, hdiv_eq, hfact_eq]
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := by linarith
  have hn2_nn : 0 ≤ (n : ℝ) - 2 := by linarith
  calc ((Real.exp 1 * r) ^ 4 / (n : ℝ) ^ 4) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3).factorial : ℝ))
      ≤ ((n : ℝ) / (n : ℝ) ^ 4) * ((n : ℝ) ^ 3 * ((n - 3).factorial : ℝ)) := by gcongr
    _ = ((n - 3).factorial : ℝ) := by field_simp

end NumericHelpers

/-! ### 2. Partial Permutations, Stars in `perfectMatchingGraphs`, and Derangements -/

section MatchingStars

private lemma isPartialPerm_subset {n : ℕ} {S T : Finset (Fin n × Fin n)}
    (hsub : S ⊆ T) (hT : IsPartialPerm n T) : IsPartialPerm n S := by
  rw [isPartialPerm_iff] at hT ⊢
  exact ⟨fun p hp q hq ↦ hT.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hT.2 p (hsub hp) q (hsub hq)⟩

private lemma starAt_perfectMatchingGraphs_eq (n : ℕ) (S : Finset (Fin n × Fin n)) :
    (BooleanFunction.perfectMatchingGraphs n).starAt S =
      (permWith n S).image (BooleanFunction.permGraph n) := by
  ext A
  simp only [Finset.mem_starAt, BooleanFunction.mem_perfectMatchingGraphs_iff, Finset.mem_image,
    mem_permWith]
  constructor
  · rintro ⟨⟨σ, hσ⟩, hSA⟩; subst hσ; exact ⟨σ, hSA, rfl⟩
  · rintro ⟨σ, hSA, hσ⟩; subst hσ; exact ⟨⟨σ, rfl⟩, hSA⟩

/-- Every star in `BooleanFunction.perfectMatchingGraphs n` at `S` has size `(n - #S)!` when `S`
is a partial permutation. -/
theorem card_starAt_perfectMatchingGraphs_eq_of_isPartialPerm {n : ℕ}
    {S : Finset (Fin n × Fin n)} (hS : IsPartialPerm n S) :
    #((BooleanFunction.perfectMatchingGraphs n).starAt S) = (n - #S).factorial := by
  rw [starAt_perfectMatchingGraphs_eq,
    Finset.card_image_of_injective _ (BooleanFunction.permGraph_injective n),
    card_permWith_eq_factorial hS]

/-- A star in `BooleanFunction.perfectMatchingGraphs n` at `S` is empty if `S` is not a partial
permutation. -/
theorem starAt_perfectMatchingGraphs_eq_empty_of_not_isPartialPerm {n : ℕ}
    {S : Finset (Fin n × Fin n)} (hS : ¬ IsPartialPerm n S) :
    (BooleanFunction.perfectMatchingGraphs n).starAt S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rw [starAt_perfectMatchingGraphs_eq, Finset.mem_image] at hA
  obtain ⟨σ, hσ, rfl⟩ := hA
  exact hS (isPartialPerm_subset (mem_permWith.mp hσ) (isPartialPerm_permGraph n σ))

/-- Every star in `BooleanFunction.perfectMatchingGraphs n` at `S` has size at most `(n - #S)!`. -/
theorem card_starAt_perfectMatchingGraphs_le (n : ℕ) (S : Finset (Fin n × Fin n)) :
    #((BooleanFunction.perfectMatchingGraphs n).starAt S) ≤ (n - #S).factorial := by
  by_cases hS : IsPartialPerm n S
  · exact (card_starAt_perfectMatchingGraphs_eq_of_isPartialPerm hS).le
  · rw [starAt_perfectMatchingGraphs_eq_empty_of_not_isPartialPerm hS, Finset.card_empty]
    exact Nat.zero_le _

/-- If `𝒢 ⊆ perfectMatchingGraphs n` is intersecting and contains `F₀` avoiding both `u` and `v`
where `{u, v}` is a partial permutation of size `2`, then `𝒢 ∩ starAt {u, v}` misses at least
`numDerangements (n - 2)` elements of `starAt {u, v}`. -/
theorem card_inter_starAt_pair_le_of_disjoint_witness {n : ℕ}
    {𝒢 : Finset (Finset (Fin n × Fin n))}
    (h𝒢_sub : 𝒢 ⊆ BooleanFunction.perfectMatchingGraphs n)
    (h𝒢_int : (𝒢 : Set (Finset (Fin n × Fin n))).Intersecting)
    {u v : Fin n × Fin n} (huv_ne : u ≠ v) (huv_pp : IsPartialPerm n {u, v})
    {F₀ : Finset (Fin n × Fin n)} (hF₀ : F₀ ∈ 𝒢) (huF₀ : u ∉ F₀) (hvF₀ : v ∉ F₀) :
    #(𝒢 ∩ (BooleanFunction.perfectMatchingGraphs n).starAt {u, v}) ≤
      (n - 2).factorial - numDerangements (n - 2) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp (h𝒢_sub hF₀)
  have hu1 : u.1 ≠ v.1 := fun h ↦
    huv_ne (Prod.ext h ((isPartialPerm_iff.mp huv_pp).1 u (by simp) v (by simp) h))
  have hu2 : u.2 ≠ v.2 := fun h ↦
    huv_ne (Prod.ext ((isPartialPerm_iff.mp huv_pp).2 u (by simp) v (by simp) h) h)
  let D₁ : Finset (Fin n) := {u.1, v.1}
  let D₂ : Finset (Fin n) := {u.2, v.2}
  let I := {i : Fin n // i ∉ D₁}
  let J := {j : Fin n // j ∉ D₂}
  have hcardI : Fintype.card I = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hu1]
  have hcardJ : Fintype.card J = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hu2]
  let eI : I ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hcardI
  let eJ : J ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hcardJ
  let lift : Equiv.Perm (Fin (n - 2)) → Equiv.Perm (Fin n) := fun π ↦
    { toFun := fun i ↦
        if hi1 : i = u.1 then u.2
        else if hi2 : i = v.1 then v.2
        else (eJ.symm (π (eI ⟨i, by simp [D₁, hi1, hi2]⟩))).1
      invFun := fun j ↦
        if hj1 : j = u.2 then u.1
        else if hj2 : j = v.2 then v.1
        else (eI.symm (π⁻¹ (eJ ⟨j, by simp [D₂, hj1, hj2]⟩))).1
      left_inv := fun i ↦ by
        by_cases hi1 : i = u.1
        · subst hi1; simp
        · by_cases hi2 : i = v.1
          · subst hi2; simp [hu1.symm, hu2.symm]
          · let y := eJ.symm (π (eI ⟨i, by simp [D₁, hi1, hi2]⟩))
            have hmem := y.2
            simp only [D₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            dsimp only [y] at hmem
            simp only [hi1, hi2, ↓reduceDIte]
            rw [dite_eq_right hmem.1, dite_eq_right hmem.2]
            change (eI.symm (π⁻¹ (eJ y))).1 = i
            simp [y]
      right_inv := fun j ↦ by
        by_cases hj1 : j = u.2
        · subst hj1; simp
        · by_cases hj2 : j = v.2
          · subst hj2; simp [hu1.symm, hu2.symm]
          · let x := eI.symm (π⁻¹ (eJ ⟨j, by simp [D₂, hj1, hj2]⟩))
            have hmem := x.2
            simp only [D₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
            dsimp only [x] at hmem
            simp only [hj1, hj2, ↓reduceDIte]
            rw [dite_eq_right hmem.1, dite_eq_right hmem.2]
            change (eJ.symm (π (eI x))).1 = j
            simp [x] }
  have hlift_inj : Function.Injective lift := fun π₁ π₂ hEq ↦ Equiv.Perm.ext fun k ↦ by
    have hmem := (eI.symm k).2
    simp only [D₁, Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have hfun := Equiv.Perm.congr_fun hEq (eI.symm k).1
    simp only [lift, Equiv.coe_fn_mk, hmem.1, hmem.2, ↓reduceDIte] at hfun
    simpa using eJ.symm.injective (Subtype.ext hfun)
  have hlift_mem : ∀ π, BooleanFunction.permGraph n (lift π) ∈
      (BooleanFunction.perfectMatchingGraphs n).starAt {u, v} := fun π ↦ by
    refine Finset.mem_starAt.mpr
      ⟨BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨lift π, rfl⟩, ?_⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      BooleanFunction.mem_permGraph_iff]
    exact ⟨by simp [lift], by simp [lift, hu1.symm]⟩
  let T : Finset (Fin (n - 2) × Fin (n - 2)) :=
    Finset.univ.filter fun p ↦ (eJ.symm p.2).1 = σ₀ (eI.symm p.1).1
  have hT_pp : IsPartialPerm (n - 2) T := by
    rw [isPartialPerm_iff]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
    · exact eJ.symm.injective (Subtype.ext (hp.trans ((congrArg (fun x ↦ σ₀ (eI.symm x).1)
        hpq).trans hq.symm)))
    · exact eI.symm.injective (Subtype.ext (σ₀.injective (hp.symm.trans ((congrArg
        (fun y ↦ (eJ.symm y).1) hpq).trans hq))))
  obtain ⟨τ₀, hτ₀⟩ := permWith_nonempty_of_isPartialPerm hT_pp
  let derFin : Finset (Equiv.Perm (Fin (n - 2))) :=
    Finset.univ.filter (· ∈ derangements (Fin (n - 2)))
  have hder_card : #derFin = numDerangements (n - 2) := by
    rw [← card_derangements_fin_eq_numDerangements]
    exact (Fintype.card_of_subtype derFin fun δ ↦ by simp [derFin]).symm
  let 𝒟 := ((BooleanFunction.perfectMatchingGraphs n).starAt {u, v}).filter (Disjoint · F₀)
  have hder_le : numDerangements (n - 2) ≤ #𝒟 := by
    rw [← hder_card]
    refine Finset.card_le_card_of_injOn
      (fun δ ↦ BooleanFunction.permGraph n (lift (τ₀ * δ))) (fun δ hδ ↦ ?_)
      (fun δ₁ _ δ₂ _ hEq ↦ mul_left_cancel
        (hlift_inj (BooleanFunction.permGraph_injective n hEq)))
    simp only [Finset.mem_coe, derFin, Finset.mem_filter, Finset.mem_univ, true_and] at hδ
    have hδ_ne : ∀ x : Fin (n - 2), δ x ≠ x := fun x hx ↦ by
      have hfx : x ∈ Function.fixedPoints δ := hx
      rw [mem_derangements_iff_fixedPoints_eq_empty.mp hδ] at hfx
      exact hfx
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hlift_mem (τ₀ * δ), ?_⟩)
    rw [← hσ₀, Finset.disjoint_left]
    intro p hp1 hp2
    rw [BooleanFunction.mem_permGraph_iff] at hp1 hp2
    by_cases hi1 : p.1 = u.1
    · have hp_eq : p = u := Prod.ext hi1 (by
        have := hp1; simp only [lift, Equiv.coe_fn_mk, hi1, ↓reduceDIte] at this; exact this.symm)
      exact huF₀ (hσ₀ ▸ hp_eq ▸ BooleanFunction.mem_permGraph_iff.mpr hp2)
    · by_cases hi2 : p.1 = v.1
      · have hp_eq : p = v := Prod.ext hi2 (by
          have := hp1
          simp only [lift, Equiv.coe_fn_mk, hi2, hu1.symm, ↓reduceDIte] at this
          exact this.symm)
        exact hvF₀ (hσ₀ ▸ hp_eq ▸ BooleanFunction.mem_permGraph_iff.mpr hp2)
      · let i : I := ⟨p.1, by simp [D₁, hi1, hi2]⟩
        let a : Fin (n - 2) := eI i
        let b : Fin (n - 2) := (τ₀ * δ) a
        have hlift_eq : lift (τ₀ * δ) p.1 = (eJ.symm b).1 := by
          simp [lift, hi1, hi2, a, b, i]
        have heq_s : (eJ.symm b).1 = σ₀ (eI.symm a).1 := by
          have : (eI.symm a).1 = p.1 := by simp [a, i]
          rw [this, ← hlift_eq, hp1, hp2]
        have hab_mem : (a, b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_s⟩
        have hτb : τ₀ a = b := mem_permWith_iff_forall.mp hτ₀ (a, b) hab_mem
        exact hδ_ne a (τ₀.injective (hτb.symm : τ₀ (δ a) = τ₀ a))
  have hdisj_G_D : Disjoint (𝒢 ∩ (BooleanFunction.perfectMatchingGraphs n).starAt {u, v}) 𝒟 := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    exact h𝒢_int (Finset.mem_inter.mp hA1).1 hF₀ (Finset.mem_filter.mp hA2).2
  have hstar_card : #((BooleanFunction.perfectMatchingGraphs n).starAt {u, v}) =
      (n - 2).factorial := by
    rw [card_starAt_perfectMatchingGraphs_eq_of_isPartialPerm huv_pp, Finset.card_pair huv_ne]
  have hunion_le : #(𝒢 ∩ (BooleanFunction.perfectMatchingGraphs n).starAt {u, v}) + #𝒟 ≤
      #((BooleanFunction.perfectMatchingGraphs n).starAt {u, v}) := by
    rw [← Finset.card_union_of_disjoint hdisj_G_D]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      (Finset.filter_subset _ _))
  omega

end MatchingStars

/-! ### 3. Case Analysis and Main Wang–Xiao Diversity Theorem -/

section WangXiaoProof

private lemma triangle_of_not_isStarFamily {α : Type*} [DecidableEq α] [Nonempty α]
    {ℬ₂ : Finset (Finset α)} (hsz : (ℬ₂ : Set (Finset α)).Sized 2)
    (hint : (ℬ₂ : Set (Finset α)).Intersecting)
    (hnstar : ¬ (ℬ₂ : Set (Finset α)).IsStarFamily) (hle3 : #ℬ₂ ≤ 3) :
    ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ℬ₂ = {{a, b}, {b, c}, {a, c}} := by
  have hne : ℬ₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hnstar
    exact hnstar ⟨Classical.arbitrary α, fun F hF ↦ by simp at hF⟩
  obtain ⟨E, hE⟩ := hne
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hsz hE)
  have hexB : ∃ B ∈ ℬ₂, a ∉ B := by
    by_contra h; push Not at h; exact hnstar ⟨a, fun F hF ↦ h F hF⟩
  have hexC : ∃ C ∈ ℬ₂, b ∉ C := by
    by_contra h; push Not at h; exact hnstar ⟨b, fun F hF ↦ h F hF⟩
  obtain ⟨B, hB, haB⟩ := hexB
  obtain ⟨C, hC, hbC⟩ := hexC
  have hbB : b ∈ B := by
    obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp (hint hE hB)
    rcases Finset.mem_insert.mp hx.1 with rfl | hxb
    · exact absurd hx.2 haB
    · exact Finset.mem_singleton.mp hxb ▸ hx.2
  obtain ⟨c, hbc, hBeq⟩ : ∃ c ≠ b, B = {b, c} := by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hsz hB)
    rcases Finset.mem_insert.mp hbB with rfl | hbv
    · exact ⟨v, huv.symm, rfl⟩
    · rw [Finset.mem_singleton.mp hbv]; exact ⟨u, huv, Finset.pair_comm u v⟩
  subst hBeq
  have haC : a ∈ C := by
    obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp (hint hE hC)
    rcases Finset.mem_insert.mp hx.1 with rfl | hxb
    · exact hx.2
    · exact absurd (Finset.mem_singleton.mp hxb ▸ hx.2) hbC
  have hcC : c ∈ C := by
    obtain ⟨x, hx⟩ := Finset.not_disjoint_iff.mp (hint hB hC)
    rcases Finset.mem_insert.mp hx.1 with rfl | hxc
    · exact absurd hx.2 hbC
    · exact Finset.mem_singleton.mp hxc ▸ hx.2
  have hac : a ≠ c := fun hEq ↦ haB (by simp [hEq])
  have hCeq : C = {a, c} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset haC (Finset.singleton_subset_iff.mpr hcC))
    (by rw [hsz hC, Finset.card_pair hac])).symm
  subst hCeq
  have hsub : ({{a, b}, {b, c}, {a, c}} : Finset (Finset α)) ⊆ ℬ₂ := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  have hne1 : ({a, b} : Finset α) ≠ {b, c} := fun h ↦ by
    have : a ∈ ({b, c} : Finset α) := h ▸ by simp
    simp [hab, hac] at this
  have hne2 : ({a, b} : Finset α) ≠ {a, c} := fun h ↦ by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc.symm] at this
  have hne3 : ({b, c} : Finset α) ≠ {a, c} := fun h ↦ by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc.symm] at this
  have hcard3 : #({{a, b}, {b, c}, {a, c}} : Finset (Finset α)) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  exact ⟨a, b, c, hab, hbc.symm, hac, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

private lemma diversity_le_of_missing_pair_not_pp {n : ℕ}
    {𝒢 ℱ' ℬ₂ ℬ₃ : Finset (Finset (Fin n × Fin n))}
    (hcov : ∀ A ∈ 𝒢 \ ℱ', ∃ B ∈ ℬ₂ ∪ ℬ₃, B ⊆ A)
    (hB3_bound : #(ℬ₃.biUnion ((BooleanFunction.perfectMatchingGraphs n).starAt ·)) ≤
      64 * (n - 3).factorial)
    (hF'_bound : #ℱ' ≤ (n - 3).factorial)
    (h𝒢_sub : 𝒢 ⊆ BooleanFunction.perfectMatchingGraphs n)
    (h65 : 65 * (n - 3).factorial ≤ (n - 2).factorial - (n - 3).factorial)
    (w u v : Fin n × Fin n) (hB2_cov : ∀ B ∈ ℬ₂, w ∈ B ∨ B = {u, v})
    (hnot_pp : ¬ IsPartialPerm n {u, v}) :
    𝒢.diversity ≤ (n - 2).factorial - (n - 3).factorial := by
  have hemp : (BooleanFunction.perfectMatchingGraphs n).starAt {u, v} = ∅ :=
    starAt_perfectMatchingGraphs_eq_empty_of_not_isPartialPerm hnot_pp
  have hsub : 𝒢.filter (w ∉ ·) ⊆
      ℬ₃.biUnion ((BooleanFunction.perfectMatchingGraphs n).starAt ·) ∪ ℱ' := by
    intro A hA
    obtain ⟨hA𝒢, hwA⟩ := Finset.mem_filter.mp hA
    by_cases hAF' : A ∈ ℱ'
    · exact Finset.mem_union_right _ hAF'
    · obtain ⟨B, hB, hBA⟩ := hcov A (Finset.mem_sdiff.mpr ⟨hA𝒢, hAF'⟩)
      rcases Finset.mem_union.mp hB with hB2 | hB3
      · rcases hB2_cov B hB2 with hwB | rfl
        · exact absurd (hBA hwB) hwA
        · have hmem : A ∈ (BooleanFunction.perfectMatchingGraphs n).starAt {u, v} :=
            Finset.mem_starAt.mpr ⟨h𝒢_sub hA𝒢, hBA⟩
          rw [hemp] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨B, hB3, Finset.mem_starAt.mpr ⟨h𝒢_sub hA𝒢, hBA⟩⟩)
  have hcard := (Finset.diversity_le_card_filter_notMem 𝒢 w).trans
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  omega

private lemma diversity_le_of_missing_pair_witness {n : ℕ} (hn : 200 ≤ n)
    {𝒢 ℱ' ℬ₂ ℬ₃ : Finset (Finset (Fin n × Fin n))}
    (hcov : ∀ A ∈ 𝒢 \ ℱ', ∃ B ∈ ℬ₂ ∪ ℬ₃, B ⊆ A)
    (hB3_bound : #(ℬ₃.biUnion ((BooleanFunction.perfectMatchingGraphs n).starAt ·)) ≤
      64 * (n - 3).factorial)
    (hF'_bound : #ℱ' ≤ (n - 3).factorial)
    (h𝒢_sub : 𝒢 ⊆ BooleanFunction.perfectMatchingGraphs n)
    (h𝒢_int : (𝒢 : Set (Finset (Fin n × Fin n))).Intersecting)
    (w u v : Fin n × Fin n) (huv_ne : u ≠ v) (huv_pp : IsPartialPerm n {u, v})
    (hB2_cov : ∀ B ∈ ℬ₂, w ∈ B ∨ B = {u, v})
    {F₀ : Finset (Fin n × Fin n)} (hF₀ : F₀ ∈ 𝒢) (huF₀ : u ∉ F₀) (hvF₀ : v ∉ F₀) :
    𝒢.diversity ≤ (n - 2).factorial - (n - 3).factorial := by
  have hsub : 𝒢.filter (w ∉ ·) ⊆
      (𝒢 ∩ (BooleanFunction.perfectMatchingGraphs n).starAt {u, v}) ∪
        ℬ₃.biUnion ((BooleanFunction.perfectMatchingGraphs n).starAt ·) ∪ ℱ' := by
    intro A hA
    obtain ⟨hA𝒢, hwA⟩ := Finset.mem_filter.mp hA
    by_cases hAF' : A ∈ ℱ'
    · exact Finset.mem_union_right _ hAF'
    · refine Finset.mem_union_left _ ?_
      obtain ⟨B, hB, hBA⟩ := hcov A (Finset.mem_sdiff.mpr ⟨hA𝒢, hAF'⟩)
      rcases Finset.mem_union.mp hB with hB2 | hB3
      · rcases hB2_cov B hB2 with hwB | rfl
        · exact absurd (hBA hwB) hwA
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hA𝒢, Finset.mem_starAt.mpr ⟨h𝒢_sub hA𝒢, hBA⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨B, hB3, Finset.mem_starAt.mpr ⟨h𝒢_sub hA𝒢, hBA⟩⟩)
  have hcard := (Finset.diversity_le_card_filter_notMem 𝒢 w).trans
    ((Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
  have hstar := card_inter_starAt_pair_le_of_disjoint_witness h𝒢_sub h𝒢_int huv_ne huv_pp hF₀
    huF₀ hvF₀
  have hder := factorial_le_three_mul_numDerangements (show 4 ≤ n - 2 by omega)
  have h198 : 198 * (n - 3).factorial ≤ (n - 2).factorial := by
    rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hsub_eq : (n - 2).factorial - (n - 3).factorial = (n - 3) * (n - 3).factorial :=
    factorial_sub_two_sub_sub_three (by omega)
  have h3d : 3 * numDerangements (n - 2) ≥ (n - 2).factorial := hder
  have hnd_le : numDerangements (n - 2) ≤ (n - 2).factorial := by
    rw [← card_derangements_fin_eq_numDerangements]
    calc Fintype.card (derangements (Fin (n - 2)))
        ≤ Fintype.card (Equiv.Perm (Fin (n - 2))) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = (n - 2).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  omega

/-- **Wang–Xiao diversity bound:** for `2 ^ 110 ≤ n`, every intersecting family
`ℱ ⊆ Equiv.Perm (Fin n)` satisfies `permDiversity ℱ ≤ (n - 2)! - (n - 3)!`. -/
theorem wang_xiao_diversity_le {n : ℕ} (hn : 2 ^ 110 ≤ n)
    {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ : Equiv.Perm.IsIntersectingSet (ℱ : Set (Equiv.Perm (Fin n)))) :
    permDiversity ℱ ≤ (n - 2).factorial - (n - 3).factorial := by
  classical
  let 𝒜 := BooleanFunction.perfectMatchingGraphs n
  let 𝒢 := ℱ.image (BooleanFunction.permGraph n)
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow 110 2 (by norm_num)) hn
  have hn200 : 200 ≤ n := le_trans (by norm_num : 200 ≤ 2 ^ 110) hn
  have hdiv_eq : permDiversity ℱ = 𝒢.diversity := permDiversity_eq_diversity_image ℱ
  rw [hdiv_eq]
  have h𝒢_sub : 𝒢 ⊆ 𝒜 := fun A hA ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hA
    exact BooleanFunction.mem_perfectMatchingGraphs_iff.mpr ⟨σ, rfl⟩
  have h𝒢_int : (𝒢 : Set (Finset (Fin n × Fin n))).Intersecting := by
    intro A hA B hB
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    exact intersecting_iff_not_disjoint_permGraph.mp
      ((Equiv.Perm.isIntersectingSet_iff.mp hℱ) σ hσ π hπ)
  have h𝒢_int₁ : (𝒢 : Set (Finset (Fin n × Fin n))).IsTIntersecting 1 := fun A hA B hB ↦
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (h𝒢_int hA hB))
  have h𝒜_le : ∀ A ∈ 𝒜, #A ≤ n := fun A hA ↦ by
    obtain ⟨σ, rfl⟩ := BooleanFunction.mem_perfectMatchingGraphs_iff.mp hA
    exact (BooleanFunction.card_permGraph n σ).le
  let R : ℝ := (n : ℝ) / Real.exp 1
  let r : ℝ := (2 : ℝ) ^ 12 * Real.logb 2 (2 * (n : ℝ)) + 10
  have hR_pos : 0 < R := div_pos (by exact_mod_cast hn1) (Real.exp_pos 1)
  have h𝒜_sp : 𝒜.IsRSpread R := by
    rw [Finset.isRSpread_iff_isSpreadFamily hR_pos]
    simpa [R, inv_div] using BooleanFunction.isSpreadFamily_perfectMatchingGraphs hn1
  obtain ⟨hr_q, hrR, hrem_bound⟩ := spread_params_bound hn
  have hr_log : (2 : ℝ) ^ 12 * Real.logb 2 (2 * (n : ℝ)) < r := by dsimp [r]; linarith
  obtain ⟨𝒮, ℱ', h𝒮_int₁, h𝒮_sz, _, hcov_𝒮, hℱ'_real⟩ :=
    Finset.kupavskii_spread_approximation hn1 h𝒜_le h𝒜_sp h𝒢_sub h𝒢_int₁ hr_log hr_q hrR
  have hℱ'_bound : #ℱ' ≤ (n - 3).factorial := by
    rw [BooleanFunction.card_perfectMatchingGraphs n] at hℱ'_real
    exact_mod_cast hℱ'_real.trans hrem_bound
  have h𝒮_int : (𝒮 : Set (Finset (Fin n × Fin n))).Intersecting := fun A hA B hB ↦
    Finset.not_disjoint_iff_nonempty_inter.mpr (Finset.card_pos.mp (h𝒮_int₁ hA hB))
  obtain ⟨ℬ, hℬ_max, hℬ_cov, hℬ_sub⟩ := Finset.exists_isMaximalIntersecting_basis h𝒮_int
  have hℬ_sz : ∀ B ∈ ℬ, #B ≤ 3 := fun B hB ↦ by
    obtain ⟨S, hS, hBS⟩ := hℬ_sub B hB
    exact (Finset.card_le_card hBS).trans (h𝒮_sz S hS)
  have hℬ_empty : ∅ ∉ ℬ := fun h0 ↦
    hℬ_max.intersecting h0 h0 (Finset.disjoint_empty_left ∅)
  have hcov_ℬ : ∀ A ∈ 𝒢 \ ℱ', ∃ B ∈ ℬ, B ⊆ A := fun A hA ↦ by
    obtain ⟨-, S, hS, hSA⟩ := Finset.mem_starUnion.mp (hcov_𝒮 hA)
    obtain ⟨B, hB, hBS⟩ := hℬ_cov S hS
    exact ⟨B, hB, hBS.trans hSA⟩
  have h65 : 65 * (n - 3).factorial ≤ (n - 2).factorial - (n - 3).factorial := by
    rw [factorial_sub_two_sub_sub_three (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases h1 : ∃ B ∈ ℬ, #B = 1
  · obtain ⟨B, hB, hB1⟩ := h1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hB1
    have hsub : 𝒢.filter (x ∉ ·) ⊆ ℱ' := fun A hA ↦ by
      obtain ⟨hA𝒢, hxA⟩ := Finset.mem_filter.mp hA
      by_contra hnot
      obtain ⟨B', hB', hB'A⟩ := hcov_ℬ A (Finset.mem_sdiff.mpr ⟨hA𝒢, hnot⟩)
      have hxB' : x ∈ B' := by
        obtain ⟨y, hy⟩ := Finset.not_disjoint_iff.mp (hℬ_max.intersecting hB hB')
        exact (Finset.mem_singleton.mp hy.1) ▸ hy.2
      exact hxA (hB'A hxB')
    have hcard := (Finset.diversity_le_card_filter_notMem 𝒢 x).trans (Finset.card_le_card hsub)
    omega
  · push Not at h1
    let ℬ₂ := ℬ.filter (fun B ↦ #B = 2)
    let ℬ₃ := ℬ.filter (fun B ↦ #B = 3)
    have hℬ_part : ℬ = ℬ₂ ∪ ℬ₃ := by
      ext B
      simp only [ℬ₂, ℬ₃, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hB ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hne0 : #B ≠ 0 := fun h0 ↦ hℬ_empty (Finset.card_eq_zero.mp h0 ▸ hB)
      have hle3 := hℬ_sz B hB
      have hne1 := h1 B hB
      by_cases h2 : #B = 2
      · exact Or.inl ⟨hB, h2⟩
      · exact Or.inr ⟨hB, by omega⟩
    have hcov_23 : ∀ A ∈ 𝒢 \ ℱ', ∃ B ∈ ℬ₂ ∪ ℬ₃, B ⊆ A := fun A hA ↦ by
      simpa only [← hℬ_part] using hcov_ℬ A hA
    have hℬ₃_card : #ℬ₃ ≤ 64 := by
      have hpow := Finset.card_filter_eq_le_pow_of_isMaximalIntersecting (m := 3) (d := 3) (r := 4)
        hℬ_max hℬ_sz (by norm_num : (3 : ℝ) < 4) (Finset.Subset.refl ℬ₃)
      exact_mod_cast hpow.trans_eq (by norm_num : (4 : ℝ) ^ 3 = 64)
    have hℬ₃_bound : #(ℬ₃.biUnion (𝒜.starAt ·)) ≤ 64 * (n - 3).factorial := by
      calc #(ℬ₃.biUnion (𝒜.starAt ·))
          ≤ ∑ B ∈ ℬ₃, #(𝒜.starAt B) := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ ℬ₃, (n - 3).factorial := Finset.sum_le_sum fun B hB ↦ by
            simpa [(Finset.mem_filter.mp hB).2] using card_starAt_perfectMatchingGraphs_le n B
        _ = #ℬ₃ * (n - 3).factorial := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 64 * (n - 3).factorial := Nat.mul_le_mul_right _ hℬ₃_card
    have hℬ₂_sz : (ℬ₂ : Set (Finset (Fin n × Fin n))).Sized 2 :=
      fun B hB ↦ (Finset.mem_filter.mp hB).2
    have hℬ₂_int : (ℬ₂ : Set (Finset (Fin n × Fin n))).Intersecting :=
      hℬ_max.intersecting.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hstar_case : (ℬ₂ : Set (Finset (Fin n × Fin n))).IsStarFamily →
        𝒢.diversity ≤ (n - 2).factorial - (n - 3).factorial := by
      intro hstar
      obtain ⟨x, hx⟩ := Set.isStarFamily_iff.mp hstar
      have hsub : 𝒢.filter (x ∉ ·) ⊆ ℬ₃.biUnion (𝒜.starAt ·) ∪ ℱ' := fun A hA ↦ by
        obtain ⟨hA𝒢, hxA⟩ := Finset.mem_filter.mp hA
        by_cases hAF' : A ∈ ℱ'
        · exact Finset.mem_union_right _ hAF'
        · obtain ⟨B, hB, hBA⟩ := hcov_23 A (Finset.mem_sdiff.mpr ⟨hA𝒢, hAF'⟩)
          rcases Finset.mem_union.mp hB with hB2 | hB3
          · exact absurd (hBA (hx hB2)) hxA
          · exact Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨B, hB3, Finset.mem_starAt.mpr ⟨h𝒢_sub hA𝒢, hBA⟩⟩)
      have hcard := (Finset.diversity_le_card_filter_notMem 𝒢 x).trans
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      omega
    rcases Finset.isStarFamily_or_card_le_three_of_sized_two_intersecting hℬ₂_sz hℬ₂_int with
      hstar | hle3
    · exact hstar_case hstar
    · by_cases hstar : (ℬ₂ : Set (Finset (Fin n × Fin n))).IsStarFamily
      · exact hstar_case hstar
      · have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
        obtain ⟨a, b, c, hab, hbc, hac, hℬ₂_eq⟩ :=
          triangle_of_not_isStarFamily hℬ₂_sz hℬ₂_int hstar hle3
        have hcov_a : ∀ B ∈ ℬ₂, a ∈ B ∨ B = {b, c} := fun B hB ↦ by
          rw [hℬ₂_eq] at hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl <;> simp
        have hcov_b : ∀ B ∈ ℬ₂, b ∈ B ∨ B = {a, c} := fun B hB ↦ by
          rw [hℬ₂_eq] at hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl <;> simp
        have hcov_c : ∀ B ∈ ℬ₂, c ∈ B ∨ B = {a, b} := fun B hB ↦ by
          rw [hℬ₂_eq] at hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl <;> simp
        by_cases hpp_bc : IsPartialPerm n {b, c}
        · by_cases hpp_ac : IsPartialPerm n {a, c}
          · by_cases hpp_ab : IsPartialPerm n {a, b}
            · by_cases hex : ∃ F₀ ∈ 𝒢, (b ∉ F₀ ∧ c ∉ F₀) ∨ (a ∉ F₀ ∧ c ∉ F₀) ∨
                  (a ∉ F₀ ∧ b ∉ F₀)
              · obtain ⟨F₀, hF₀, hmiss⟩ := hex
                rcases hmiss with ⟨hb0, hc0⟩ | ⟨ha0, hc0⟩ | ⟨ha0, hb0⟩
                · exact diversity_le_of_missing_pair_witness hn200 hcov_23 hℬ₃_bound hℱ'_bound
                    h𝒢_sub h𝒢_int a b c hbc hpp_bc hcov_a hF₀ hb0 hc0
                · exact diversity_le_of_missing_pair_witness hn200 hcov_23 hℬ₃_bound hℱ'_bound
                    h𝒢_sub h𝒢_int b a c hac hpp_ac hcov_b hF₀ ha0 hc0
                · exact diversity_le_of_missing_pair_witness hn200 hcov_23 hℬ₃_bound hℱ'_bound
                    h𝒢_sub h𝒢_int c a b hab hpp_ab hcov_c hF₀ ha0 hb0
              · have hpp_abc : IsPartialPerm n {a, b, c} := by
                  rw [isPartialPerm_iff]
                  have hab' := isPartialPerm_iff.mp hpp_ab
                  have hac' := isPartialPerm_iff.mp hpp_ac
                  have hbc' := isPartialPerm_iff.mp hpp_bc
                  refine ⟨fun p hp q hq h1 ↦ ?_, fun p hp q hq h2 ↦ ?_⟩
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                    · rfl
                    · exact hab'.1 _ (by simp) _ (by simp) h1
                    · exact hac'.1 _ (by simp) _ (by simp) h1
                    · exact hab'.1 _ (by simp) _ (by simp) h1
                    · rfl
                    · exact hbc'.1 _ (by simp) _ (by simp) h1
                    · exact hac'.1 _ (by simp) _ (by simp) h1
                    · exact hbc'.1 _ (by simp) _ (by simp) h1
                    · rfl
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                    · rfl
                    · exact hab'.2 _ (by simp) _ (by simp) h2
                    · exact hac'.2 _ (by simp) _ (by simp) h2
                    · exact hab'.2 _ (by simp) _ (by simp) h2
                    · rfl
                    · exact hbc'.2 _ (by simp) _ (by simp) h2
                    · exact hac'.2 _ (by simp) _ (by simp) h2
                    · exact hbc'.2 _ (by simp) _ (by simp) h2
                    · rfl
                have hsub : 𝒢.filter (a ∉ ·) ⊆ 𝒜.starAt {b, c} \ 𝒜.starAt {a, b, c} := by
                  intro F hF
                  obtain ⟨hF𝒢, haF⟩ := Finset.mem_filter.mp hF
                  have hbF : b ∈ F := by
                    by_contra hb; exact hex ⟨F, hF𝒢, Or.inr (Or.inr ⟨haF, hb⟩)⟩
                  have hcF : c ∈ F := by
                    by_contra hc; exact hex ⟨F, hF𝒢, Or.inr (Or.inl ⟨haF, hc⟩)⟩
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_starAt.mpr ⟨h𝒢_sub hF𝒢,
                    Finset.insert_subset hbF (Finset.singleton_subset_iff.mpr hcF)⟩,
                    fun h ↦ haF ((Finset.mem_starAt.mp h).2 (Finset.mem_insert_self a _))⟩
                have hstar_anti : 𝒜.starAt {a, b, c} ⊆ 𝒜.starAt {b, c} :=
                  Finset.starAt_anti 𝒜 (Finset.subset_insert a {b, c})
                have hcard_bc : #(𝒜.starAt {b, c}) = (n - 2).factorial := by
                  rw [card_starAt_perfectMatchingGraphs_eq_of_isPartialPerm hpp_bc,
                    Finset.card_pair hbc]
                have hcard_abc : #(𝒜.starAt {a, b, c}) = (n - 3).factorial := by
                  rw [card_starAt_perfectMatchingGraphs_eq_of_isPartialPerm hpp_abc,
                    Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
                calc 𝒢.diversity
                    ≤ #(𝒢.filter (a ∉ ·)) := Finset.diversity_le_card_filter_notMem 𝒢 a
                  _ ≤ #(𝒜.starAt {b, c} \ 𝒜.starAt {a, b, c}) := Finset.card_le_card hsub
                  _ = (n - 2).factorial - (n - 3).factorial := by
                      rw [Finset.card_sdiff_of_subset hstar_anti, hcard_bc, hcard_abc]
            · exact diversity_le_of_missing_pair_not_pp hcov_23 hℬ₃_bound hℱ'_bound h𝒢_sub h65
                c a b hcov_c hpp_ab
          · exact diversity_le_of_missing_pair_not_pp hcov_23 hℬ₃_bound hℱ'_bound h𝒢_sub h65
              b a c hcov_b hpp_ac
        · exact diversity_le_of_missing_pair_not_pp hcov_23 hℬ₃_bound hℱ'_bound h𝒢_sub h65
            a b c hcov_a hpp_bc

end WangXiaoProof

end Papers.arxiv_2602_11796
