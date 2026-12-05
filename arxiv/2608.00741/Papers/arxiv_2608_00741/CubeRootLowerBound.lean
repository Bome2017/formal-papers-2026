module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.UniformityCubeRootLowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cube-Root Quantum Lower Bound for Quantum Sampling Access

This module proves `sampling_access_cube_root_lower_bound`: any quantum sampling-access tester
for $\gamma$-similar means (`2 ≤ m`, `1 ≤ n`, `0 < γ < 1`, `ε ≤ (1 - γ) / 4`,
`m^2 + (n + 1) ≤ Fintype.card G`) makes at least `(1 / 100) * m^(1/3)` oracle queries
(the $\Omega(m^{1/3})$ term of Theorem 4.4 of `arXiv:2608.00741`).
-/

public section

namespace Papers.arxiv_2608_00741

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators

/-! ### Helper Lemmas for Quantum Sampling Access Lower Bounds -/

private lemma ket_inner_ket_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    inner ℂ (ket a) (ket b) = if a = b then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single b]
  · by_cases h : a = b <;> simp [ket_apply, h, eq_comm]
  · intro i _ hi; simp [ket_apply, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any collection `𝒟_x` placing `PMF.pure 0` on `k₀` coordinates and `PMF.pure (Fin.last n)` on
`k₁` coordinates has average `ℓ₁` distance at least `(2 * min k₀ k₁ / m) * (1 - γ)` from every
collection with `γ`-similar means. -/
private theorem isFarFromSimilarMeans_of_pure_extremes {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {γ ε : ℝ} (x : Fin m → Bool)
    (hbal : ε < (2 * (min (Finset.univ.filter fun i : Fin m ↦ x i = false).card
      (Finset.univ.filter fun i : Fin m ↦ x i = true).card : ℝ) / (m : ℝ)) * (1 - γ)) :
    IsFarFromSimilarMeans γ ε fun i ↦ if x i then PMF.pure (Fin.last n) else PMF.pure 0 := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl1_zero : ∀ D' : PMF (Fin (n + 1)),
      2 * (distMean D' / (n : ℝ)) ≤ l1Dist (PMF.pure 0) D' := fun D' ↦ by
    have hmean : distMean D' ≤ (n : ℝ) * (1 - (D' 0).toReal) := by
      rw [distMean_eq]
      have h1 : ∑ j : Fin (n + 1), (j.1 : ℝ) * (D' j).toReal =
          ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (j.1 : ℝ) * (D' j).toReal := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
        simp
      have h2 : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (D' j).toReal = 1 - (D' 0).toReal := by
        have htot := Cslib.Probability.PMF.sum_toReal D'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))] at htot
        linarith
      rw [h1, ← h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)) ENNReal.toReal_nonneg
    have hl1 : l1Dist (PMF.pure 0) D' = 2 * (1 - (D' 0).toReal) := by
      rw [l1Dist_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hle1 : (D' 0).toReal ≤ 1 := by
        have := Finset.single_le_sum (f := fun j ↦ (D' j).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (0 : Fin (n + 1)))
        rwa [Cslib.Probability.PMF.sum_toReal] at this
      have h0 : |((PMF.pure (0 : Fin (n + 1))) 0).toReal - (D' 0).toReal| = 1 - (D' 0).toReal := by
        simp [PMF.pure_apply, abs_of_nonneg (sub_nonneg.mpr hle1)]
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
            |((PMF.pure (0 : Fin (n + 1))) j).toReal - (D' j).toReal| = 1 - (D' 0).toReal := by
        have htot := Cslib.Probability.PMF.sum_toReal D'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))] at htot
        have heq : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
              |((PMF.pure (0 : Fin (n + 1))) j).toReal - (D' j).toReal| =
            ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (D' j).toReal := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
          simp [PMF.pure_apply, hne, abs_of_nonneg ENNReal.toReal_nonneg]
        linarith
      linarith
    rw [hl1]
    have hdiv : distMean D' / (n : ℝ) ≤ 1 - (D' 0).toReal := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  have hl1_last : ∀ D' : PMF (Fin (n + 1)),
      2 * (1 - distMean D' / (n : ℝ)) ≤ l1Dist (PMF.pure (Fin.last n)) D' := fun D' ↦ by
    have hrev := hl1_zero (revDist D')
    rw [distMean_revDist] at hrev
    have hl1_eq : l1Dist (PMF.pure (Fin.last n)) D' = l1Dist (PMF.pure 0) (revDist D') := by
      rw [← l1Dist_revDist]
      congr 1
      ext j
      rw [revDist_apply, PMF.pure_apply, PMF.pure_apply]
      have hiff : j.rev = Fin.last n ↔ j = 0 := by
        constructor
        · intro h; have := congrArg Fin.rev h; simpa using this
        · rintro rfl; simp
      by_cases hj : j = 0 <;> simp [hiff, hj]
    rw [hl1_eq]
    have heq : 1 - distMean D' / (n : ℝ) = ((n : ℝ) - distMean D') / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  rw [isFarFromSimilarMeans_iff]
  intro 𝒟' hsim
  rcases hasSimilarMeans_iff.mp hsim with ⟨a, b, _, hlen, hmem⟩
  let S₀ := Finset.univ.filter fun i : Fin m ↦ x i = false
  let S₁ := Finset.univ.filter fun i : Fin m ↦ x i = true
  have hS₀_sum : (S₀.card : ℝ) * (2 * max 0 (a / (n : ℝ))) ≤
      ∑ i ∈ S₀, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hxi : x i = false := (Finset.mem_filter.mp hi).2
    simp only [hxi, Bool.false_eq_true, ite_false]
    have h1 := hl1_zero (𝒟' i)
    have h2 : a / (n : ℝ) ≤ distMean (𝒟' i) / (n : ℝ) :=
      div_le_div_of_nonneg_right (hmem i).1 hn_pos.le
    rcases le_total 0 (a / (n : ℝ)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, mul_zero]; exact l1Dist_nonneg _ _
  have hS₁_sum : (S₁.card : ℝ) * (2 * max 0 (1 - b / (n : ℝ))) ≤
      ∑ i ∈ S₁, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hxi : x i = true := (Finset.mem_filter.mp hi).2
    simp only [hxi, ite_true]
    have h1 := hl1_last (𝒟' i)
    have h2 : distMean (𝒟' i) / (n : ℝ) ≤ b / (n : ℝ) :=
      div_le_div_of_nonneg_right (hmem i).2 hn_pos.le
    rcases le_total 0 (1 - b / (n : ℝ)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, mul_zero]; exact l1Dist_nonneg _ _
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i h0 h1
    have := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
    exact Bool.false_ne_true this
  have htot_sum : (S₀.card : ℝ) * (2 * max 0 (a / (n : ℝ))) +
      (S₁.card : ℝ) * (2 * max 0 (1 - b / (n : ℝ))) ≤
      ∑ i : Fin m, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i) := by
    calc (S₀.card : ℝ) * (2 * max 0 (a / (n : ℝ))) +
          (S₁.card : ℝ) * (2 * max 0 (1 - b / (n : ℝ)))
        ≤ (∑ i ∈ S₀, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i)) +
          (∑ i ∈ S₁, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i)) := by
            linarith
      _ = ∑ i ∈ S₀ ∪ S₁, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i) :=
            (Finset.sum_union hdisj).symm
      _ ≤ ∑ i : Fin m, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ l1Dist_nonneg _ _
  have hmin0 : ((min S₀.card S₁.card : ℕ) : ℝ) ≤ (S₀.card : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
  have hmin1 : ((min S₀.card S₁.card : ℕ) : ℝ) ≤ (S₁.card : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  have hgap : 1 - γ ≤ max 0 (a / (n : ℝ)) + max 0 (1 - b / (n : ℝ)) := by
    have hba : (b - a) / (n : ℝ) ≤ γ := by rw [div_le_iff₀ hn_pos]; linarith
    have hsum : a / (n : ℝ) + (1 - b / (n : ℝ)) = 1 - (b - a) / (n : ℝ) := by ring
    linarith [le_max_right (0 : ℝ) (a / (n : ℝ)), le_max_right (0 : ℝ) (1 - b / (n : ℝ))]
  have hlow : 2 * ((min S₀.card S₁.card : ℕ) : ℝ) * (1 - γ) ≤
      ∑ i : Fin m, l1Dist (if x i then PMF.pure (Fin.last n) else PMF.pure 0) (𝒟' i) := by
    have h1 : ((min S₀.card S₁.card : ℕ) : ℝ) * (2 * max 0 (a / (n : ℝ))) ≤
        (S₀.card : ℝ) * (2 * max 0 (a / (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hmin0 (mul_nonneg (by norm_num) (le_max_left _ _))
    have h2 : ((min S₀.card S₁.card : ℕ) : ℝ) * (2 * max 0 (1 - b / (n : ℝ))) ≤
        (S₁.card : ℝ) * (2 * max 0 (1 - b / (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hmin1 (mul_nonneg (by norm_num) (le_max_left _ _))
    have h3 : 2 * ((min S₀.card S₁.card : ℕ) : ℝ) * (1 - γ) ≤
        ((min S₀.card S₁.card : ℕ) : ℝ) *
          (2 * max 0 (a / (n : ℝ)) + 2 * max 0 (1 - b / (n : ℝ))) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (min S₀.card S₁.card)]
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  have hrw : (1 / (m : ℝ)) * (2 * ((min S₀.card S₁.card : ℕ) : ℝ) * (1 - γ)) =
      (2 * ((min S₀.card S₁.card : ℕ) : ℝ) / (m : ℝ)) * (1 - γ) := by ring
  have hcast : ((min S₀.card S₁.card : ℕ) : ℝ) = min (S₀.card : ℝ) (S₁.card : ℝ) :=
    Nat.cast_min _ _
  rw [hrw, hcast] at hdiv
  linarith

/-- Helper constructing a valid `IsQuantumSamplingAccess` oracle for any collection `𝒟` given an
embedding `embG : Fin (n + 1) ↪ G`. -/
private theorem exists_quantumSamplingAccess_of_emb {m n : ℕ} [NeZero m]
    {G : Type*} [Fintype G] [DecidableEq G] (embG : Fin (n + 1) ↪ G)
    (i₀ : Fin m) (g₀ : G) (𝒟 : Fin m → PMF (Fin (n + 1))) :
    ∃ O_B : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G),
      IsQuantumSamplingAccess 𝒟 i₀ g₀ O_B := by
  let ψ : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
    ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
      ∑ j : Fin (n + 1), ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (ket (embG j)))
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hψ : ‖ψ‖ = 1 := by
    have hcoord : ∀ (i : Fin m) (j : Fin (n + 1)) (g : G),
        ψ.ofLp (i, j, g) =
          if g = embG j then ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (𝒟 i j).toReal : ℝ) : ℂ) else 0 := fun i j g ↦ by
      simp only [ψ, ofLp_sum, ofLp_smul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · by_cases hg : g = embG j <;> simp [prodState_apply, ket_apply, hg]
        · intro k _ hk; simp [prodState_apply, ket_apply, hk.symm]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · intro i' _ hi'
        rw [Finset.sum_eq_zero, mul_zero]
        intro k _; simp [prodState_apply, ket_apply, hi'.symm]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      calc ∑ i : Fin m, ∑ p : Fin (n + 1) × G, ‖ψ.ofLp (i, p)‖ ^ 2
          = ∑ i : Fin m, (1 / (m : ℝ)) * ∑ j : Fin (n + 1), (𝒟 i j).toReal := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single (embG j)]
            · simp [hcoord, mul_pow, Real.sq_sqrt hm.le,
                Real.sq_sqrt ENNReal.toReal_nonneg]
            · intro g _ hg; simp [hcoord, hg]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
        _ = 1 := by
            simp_rw [Cslib.Probability.PMF.sum_toReal, mul_one, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm.ne']
    nlinarith [norm_nonneg ψ]
  obtain ⟨O_B, hO⟩ := exists_unitary_map_unit (ket (i₀, (0 : Fin (n + 1)), g₀)) ψ (norm_ket _) hψ
  refine ⟨O_B, isQuantumSamplingAccess_iff.mpr ⟨fun _ j ↦ ket (embG j), fun _ j ↦ norm_ket _, ?_,
    hO⟩⟩
  intro _ j l hjl
  rw [ket_inner_ket_eq]
  simp [embG.injective.ne hjl]

private lemma samp_small_m_lower_bound {m n : ℕ} [NeZero m] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hsmall : m < 80) {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (embG : Fin (n + 1) ↪ G) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε1 : ε ≤ (1 - γ) / 4)
    (i₀ : Fin m) (g₀ : G) (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc) :
    (1 / 100 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) ≤ (C.queries : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq1 : 1 ≤ C.queries := by
    by_contra h0
    have hq0 : C.queries = 0 := by omega
    let 𝒟_yes : Fin m → PMF (Fin (n + 1)) := fun _ ↦
      convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) (1 / 2) (by norm_num) (by norm_num)
    have hsim : HasSimilarMeans γ 𝒟_yes := by
      refine hasSimilarMeans_iff.mpr ⟨(n : ℝ) / 2, (n : ℝ) / 2, le_rfl,
        by simp only [sub_self]; positivity, fun _ ↦ ?_⟩
      simp [𝒟_yes, distMean_convexCombPMF, distMean_pure]; ring
    let x_bal : Fin m → Bool := fun i ↦ decide (m / 2 ≤ i.1)
    have hfar : IsFarFromSimilarMeans γ ε
        (fun i ↦ if x_bal i then PMF.pure (Fin.last n) else PMF.pure 0) := by
      refine isFarFromSimilarMeans_of_pure_extremes (by omega) hn x_bal ?_
      have hS0 : (Finset.univ.filter fun i : Fin m ↦ x_bal i = false).card = m / 2 := by
        conv_rhs => rw [← Fintype.card_fin (m / 2)]
        symm
        refine Finset.card_bij (fun k _ ↦ (⟨k.1, by omega⟩ : Fin m))
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x_bal]⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin m ↦ x.1) h))
          (fun i hi ↦ by
            have hlt : i.1 < m / 2 := by simpa [x_bal] using (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hS1 : (Finset.univ.filter fun i : Fin m ↦ x_bal i = true).card = m - m / 2 := by
        have hunion : (Finset.univ.filter fun i : Fin m ↦ x_bal i = false) ∪
            (Finset.univ.filter fun i : Fin m ↦ x_bal i = true) = Finset.univ := by
          ext i; cases x_bal i <;> simp
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ x_bal i = false)
            (Finset.univ.filter fun i : Fin m ↦ x_bal i = true) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
        have htot := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin, hS0] at htot
        omega
      rw [hS0, hS1]
      have hmin : min ((m / 2 : ℕ) : ℝ) ((m - m / 2 : ℕ) : ℝ) = ((m / 2 : ℕ) : ℝ) :=
        min_eq_left (by exact_mod_cast (by omega : m / 2 ≤ m - m / 2))
      rw [hmin]
      have h3 : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * (m / 2))
      have hrat : (2 / 3 : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]; linarith
      nlinarith
    obtain ⟨O_yes, hO_yes⟩ := exists_quantumSamplingAccess_of_emb embG i₀ g₀ 𝒟_yes
    obtain ⟨O_no, hO_no⟩ := exists_quantumSamplingAccess_of_emb embG i₀ g₀
      (fun i ↦ if x_bal i then PMF.pure (Fin.last n) else PMF.pure 0)
    have h1 := (isQuantumSamplingTester_iff.mp htest).1 𝒟_yes O_yes hO_yes hsim
    have h2 := (isQuantumSamplingTester_iff.mp htest).2 _ O_no hO_no hfar
    have hsame : C.acceptProb acc O_yes = C.acceptProb acc O_no := by
      simp only [QuantumOracleCircuit.acceptProb_eq_sum, QuantumOracleCircuit.run_eq]
      rw [C.runPrefix_congr O_yes hq0 le_rfl (Nat.zero_le _),
        C.runPrefix_congr O_no hq0 le_rfl (Nat.zero_le _),
        QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
    linarith
  have hm13 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ 100 := by
    have hm_le : (m : ℝ) ≤ (100 : ℝ) ^ 3 := by
      have : (m : ℝ) < 80 := by exact_mod_cast hsmall
      linarith
    have h1 := Real.rpow_le_rpow hm_pos.le hm_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (100 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have hq1R : (1 : ℝ) ≤ (C.queries : ℝ) := by exact_mod_cast hq1
  linarith

/-! ### Shared Fiber-State Linear Algebra for the `m ≥ 80` Cube-Root Reduction -/

private def sampEM (m : ℕ) [NeZero m] : ZMod m ≃ Fin m where
  toFun a := ⟨a.val, ZMod.val_lt a⟩
  invFun i := (i.1 : ZMod m)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)

private def sampIota {m n L : ℕ} [NeZero m] (hn : 1 ≤ n) {G : Type*}
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) :
    ((ZMod m × Bool) × Fin L) ↪ (Fin m × Fin (n + 1) × G) where
  toFun := fun ⟨⟨a, c⟩, z⟩ ↦ (sampEM m a, if c then Fin.last n else 0, ι_G (Sum.inl z))
  inj' := fun ⟨⟨a₁, c₁⟩, z₁⟩ ⟨⟨a₂, c₂⟩, z₂⟩ hEq ↦ by
    have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rcases Prod.mk.inj hEq with ⟨ha, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hc, hz⟩
    have hc' : c₁ = c₂ := by
      cases c₁ <;> cases c₂ <;> simp [h0_ne_last, h0_ne_last.symm] at hc ⊢
    exact Prod.ext (Prod.ext ((sampEM m).injective ha) hc') (Sum.inl.inj (ι_G.injective hz))

private lemma sampIota_apply {m n L : ℕ} [NeZero m] (hn : 1 ≤ n) {G : Type*}
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) (a : ZMod m) (c : Bool) (z : Fin L) :
    sampIota (m := m) hn ι_G ((a, c), z) =
      (sampEM m a, if c then Fin.last n else 0, ι_G (Sum.inl z)) := rfl

private noncomputable def fiberKet {n L : ℕ} {G : Type*} [DecidableEq G]
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) (S : Finset (Fin L)) (j : Fin (n + 1)) :
    EuclideanSpace ℂ G :=
  if S.card = 0 then ket (ι_G (Sum.inr j))
  else ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) • ∑ z ∈ S, ket (ι_G (Sum.inl z))

private lemma fiberKet_norm {n L : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) (S : Finset (Fin L)) (j : Fin (n + 1)) :
    ‖fiberKet ι_G S j‖ = 1 := by
  classical
  dsimp only [fiberKet]
  split_ifs with h0
  · exact norm_ket _
  · have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hcoord : ∀ g : G, (((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) •
          ∑ z ∈ S, ket (ι_G (Sum.inl z))).ofLp g =
        if ∃ z ∈ S, ι_G (Sum.inl z) = g then ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) else 0 :=
      fun g ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, ofLp_sum]
        by_cases hex : ∃ z ∈ S, ι_G (Sum.inl z) = g
        · rcases hex with ⟨z, hzS, rfl⟩
          have hex' : ∃ z' ∈ S, ι_G (Sum.inl z') = ι_G (Sum.inl z) := ⟨z, hzS, rfl⟩
          simp only [eq_true hex', ite_true]
          rw [Finset.sum_eq_single z]
          · simp [ket_apply]
          · intro z' _ hz'; simp [ket_apply, ι_G.injective.ne (Sum.inl_injective.ne hz'.symm)]
          · intro hno; exact absurd hzS hno
        · simp only [eq_false hex, ite_false]
          rw [Finset.sum_eq_zero, mul_zero]
          intro z hzS; have hne : g ≠ ι_G (Sum.inl z) := fun h ↦ hex ⟨z, hzS, h.symm⟩
          simp [ket_apply, hne]
    have hsq : ‖((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) •
          ∑ z ∈ S, ket (ι_G (Sum.inl z))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ g : G, ‖(((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) •
            ∑ z ∈ S, ket (ι_G (Sum.inl z))).ofLp g‖ ^ 2 =
          if ∃ z ∈ S, ι_G (Sum.inl z) = g then 1 / (S.card : ℝ) else 0 := fun g ↦ by
        rw [hcoord g]; by_cases h : ∃ z ∈ S, ι_G (Sum.inl z) = g <;>
          simp [h, Real.sq_sqrt hSpos.le]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun g : G ↦ ∃ z ∈ S, ι_G (Sum.inl z) = g).card =
          S.card := by
        symm
        refine Finset.card_bij (fun z _ ↦ ι_G (Sum.inl z))
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Sum.inl.inj (ι_G.injective h))
          (fun g hg ↦ by
            rcases (Finset.mem_filter.mp hg).2 with ⟨z, hz, rfl⟩
            exact ⟨z, hz, rfl⟩)
      rw [hcard]; field_simp [hSpos.ne']
    nlinarith [norm_nonneg (((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) •
      ∑ z ∈ S, ket (ι_G (Sum.inl z)))]

private lemma fiberKet_orth {n L : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) {S₁ S₂ : Finset (Fin L)} {j₁ j₂ : Fin (n + 1)}
    (hdisj : Disjoint S₁ S₂) (hjne : j₁ ≠ j₂) :
    inner ℂ (fiberKet ι_G S₁ j₁) (fiberKet ι_G S₂ j₂) = 0 := by
  dsimp only [fiberKet]
  split_ifs with h1 h2
  · rw [ket_inner_ket_eq]; simp [ι_G.injective.ne (Sum.inr_injective.ne hjne)]
  · rw [inner_smul_right, inner_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ ↦ ?_)
    rw [ket_inner_ket_eq]
    have hne : ι_G (Sum.inr j₁) ≠ ι_G (Sum.inl z) := fun h ↦ Sum.inr_ne_inl (ι_G.injective h)
    simp [hne]
  · rw [inner_smul_left, sum_inner]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ ↦ ?_)
    rw [ket_inner_ket_eq]
    have hne : ι_G (Sum.inl z) ≠ ι_G (Sum.inr j₂) := fun h ↦ Sum.inl_ne_inr (ι_G.injective h)
    simp [hne]
  · rw [inner_smul_left, inner_smul_right, sum_inner]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z₁ hz₁ ↦ ?_))
    rw [inner_sum]
    refine Finset.sum_eq_zero fun z₂ hz₂ ↦ ?_
    have hne : z₁ ≠ z₂ := fun h ↦ Finset.disjoint_left.mp hdisj hz₁ (h ▸ hz₂)
    rw [ket_inner_ket_eq]; simp [ι_G.injective.ne (Sum.inl_injective.ne hne)]

private lemma sampling_state_coord {m n : ℕ} {G : Type*}
    (c : Fin m → Fin (n + 1) → ℝ) (φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G)
    (i : Fin m) (j : Fin (n + 1)) (g : G) :
    (∑ i' : Fin m, ∑ j' : Fin (n + 1),
      ((c i' j' : ℝ) : ℂ) • prodState (ket i') (prodState (ket j') (φ i' j'))).ofLp (i, j, g) =
      ((c i j : ℝ) : ℂ) * (φ i j).ofLp g := by
  rw [ofLp_sum, Finset.sum_eq_single i]
  · rw [ofLp_sum, Finset.sum_eq_single j]
    · simp [prodState_apply, ket_apply]
    · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  · intro i' _ hi'
    rw [ofLp_sum]
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [prodState_apply, ket_apply, hi'.symm]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

private lemma sampling_state_norm_one {m n : ℕ} [NeZero m] {G : Type*} [Fintype G]
    (𝒟 : Fin m → PMF (Fin (n + 1))) (φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G)
    (hφ : ∀ i j, ‖φ i j‖ = 1) :
    ‖∑ i : Fin m, ∑ j : Fin (n + 1),
      ((Real.sqrt ((𝒟 i j).toReal / (m : ℝ)) : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (φ i j))‖ = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  set ψ := ∑ i : Fin m, ∑ j : Fin (n + 1),
    ((Real.sqrt ((𝒟 i j).toReal / (m : ℝ)) : ℝ) : ℂ) •
      prodState (ket i) (prodState (ket j) (φ i j))
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    calc ∑ i : Fin m, ∑ p : Fin (n + 1) × G, ‖ψ.ofLp (i, p)‖ ^ 2
        = ∑ i : Fin m, ∑ j : Fin (n + 1), ((𝒟 i j).toReal / (m : ℝ)) *
            ∑ g' : G, ‖(φ i j).ofLp g'‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g' _ ↦ ?_
          rw [sampling_state_coord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hm_pos.le)]
      _ = ∑ i : Fin m, (1 / (m : ℝ)) * ∑ j : Fin (n + 1), (𝒟 i j).toReal := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 := congrArg (· ^ 2) (hφ i j)
          rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
          rw [h1, mul_one]; ring
      _ = 1 := by
          simp_rw [Cslib.Probability.PMF.sum_toReal, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  nlinarith [norm_nonneg ψ]

private lemma sampling_state_inner_and_dist {m n : ℕ} {G : Type*} [Fintype G]
    (c₁ c₂ : Fin m → Fin (n + 1) → ℝ) (φ : Fin m → Fin (n + 1) → EuclideanSpace ℂ G)
    (hφ : ∀ i j, ‖φ i j‖ = 1) :
    let ψ₁ := ∑ i : Fin m, ∑ j : Fin (n + 1),
      ((c₁ i j : ℝ) : ℂ) • prodState (ket i) (prodState (ket j) (φ i j))
    let ψ₂ := ∑ i : Fin m, ∑ j : Fin (n + 1),
      ((c₂ i j : ℝ) : ℂ) • prodState (ket i) (prodState (ket j) (φ i j))
    inner ℂ ψ₁ ψ₂ = ((∑ i : Fin m, ∑ j : Fin (n + 1), c₁ i j * c₂ i j : ℝ) : ℂ) ∧
    ‖ψ₁ - ψ₂‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin (n + 1), (c₁ i j - c₂ i j) ^ 2 := by
  intro ψ₁ ψ₂
  constructor
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ g' : G, (φ i j).ofLp g' * star ((φ i j).ofLp g') = (1 : ℂ) := by
      have hnorm := congrArg (· ^ 2) (hφ i j)
      rw [EuclideanSpace.norm_sq_eq, one_pow] at hnorm
      have hterm : ∀ g' : G, (φ i j).ofLp g' * star ((φ i j).ofLp g') =
          ((‖(φ i j).ofLp g'‖ ^ 2 : ℝ) : ℂ) := fun g' ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
    calc ∑ g' : G, ψ₂.ofLp (i, j, g') * star (ψ₁.ofLp (i, j, g'))
        = ((c₁ i j : ℝ) : ℂ) * ((c₂ i j : ℝ) : ℂ) *
            ∑ g' : G, (φ i j).ofLp g' * star ((φ i j).ofLp g') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g' _ ↦ by
            rw [sampling_state_coord, sampling_state_coord]; simp; ring
      _ = ((c₁ i j : ℝ) : ℂ) * ((c₂ i j : ℝ) : ℂ) := by rw [h1, mul_one]
  · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := congrArg (· ^ 2) (hφ i j)
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
    calc ∑ g' : G, ‖(ψ₁ - ψ₂).ofLp (i, j, g')‖ ^ 2
        = (c₁ i j - c₂ i j) ^ 2 * ∑ g' : G, ‖(φ i j).ofLp g'‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g' _ ↦ ?_
          rw [PiLp.sub_apply, sampling_state_coord, sampling_state_coord, ← sub_mul,
            ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = (c₁ i j - c₂ i j) ^ 2 := by rw [h1, mul_one]

private lemma samp_exists_Vpre {m n L : ℕ} [NeZero m] (hn : 1 ≤ n) (hL : 1 ≤ L)
    {G : Type*} [Fintype G] [DecidableEq G] (ι_G : Fin L ⊕ Fin (n + 1) ↪ G)
    (i₀ : Fin m) (g₀ : G) :
    ∃ V_pre : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G),
      ∀ (g : Fin L → ZMod m) (b : Fin L → Bool),
        (V_pre.trans (extOracle (sampIota (m := m) hn ι_G) (addOracle g b)))
            (ket (i₀, (0 : Fin (n + 1)), g₀)) =
          ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) •
            ∑ z : Fin L, ket (sampEM m (g z), if b z then Fin.last n else 0, ι_G (Sum.inl z)) := by
  classical
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let ψ₀ : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
    ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) •
      ∑ z : Fin L, ket (sampEM m 0, (0 : Fin (n + 1)), ι_G (Sum.inl z))
  have hψ₀_norm : ‖ψ₀‖ = 1 := by
    have hcoord : ∀ i j g, ψ₀.ofLp (i, j, g) =
        if i = sampEM m 0 ∧ j = 0 ∧ ∃ z : Fin L, ι_G (Sum.inl z) = g then
          ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) else 0 := fun i j g ↦ by
      simp only [ψ₀, PiLp.smul_apply, smul_eq_mul, ofLp_sum]
      by_cases h1 : i = sampEM m 0 ∧ j = 0
      · rcases h1 with ⟨rfl, rfl⟩
        by_cases h2 : ∃ z : Fin L, ι_G (Sum.inl z) = g
        · rcases h2 with ⟨z, rfl⟩
          have hcond : ∃ z' : Fin L, ι_G (Sum.inl z') = ι_G (Sum.inl z) := ⟨z, rfl⟩
          simp only [true_and, eq_true hcond, ite_true]
          rw [Finset.sum_eq_single z]
          · simp [ket_apply]
          · intro z' _ hz'
            simp [ket_apply, ι_G.injective.ne (Sum.inl_injective.ne hz'.symm)]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · simp only [true_and, eq_false h2, ite_false]
          rw [Finset.sum_eq_zero, mul_zero]
          intro z _; have hne : g ≠ ι_G (Sum.inl z) := fun h ↦ h2 ⟨z, h.symm⟩
          simp [ket_apply, hne]
      · have hno : ¬ (i = sampEM m 0 ∧ j = 0 ∧ ∃ z : Fin L, ι_G (Sum.inl z) = g) :=
          fun h ↦ h1 ⟨h.1, h.2.1⟩
        simp only [eq_false hno, ite_false]
        rw [Finset.sum_eq_zero, mul_zero]
        intro z _; simp only [ket_apply, Prod.mk.injEq]
        have : ¬ (i = sampEM m 0 ∧ j = 0 ∧ g = ι_G (Sum.inl z)) := fun h ↦ h1 ⟨h.1, h.2.1⟩
        simp [this]
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single (sampEM m 0)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (n + 1))]
        · have hterm : ∀ g : G, ‖ψ₀.ofLp (sampEM m 0, 0, g)‖ ^ 2 =
              if ∃ z : Fin L, ι_G (Sum.inl z) = g then 1 / (L : ℝ) else 0 := fun g ↦ by
            rw [hcoord]
            by_cases h : ∃ z : Fin L, ι_G (Sum.inl z) = g
            · simp [h, Real.sq_sqrt hL_posR.le]
            · simp [h]
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard :
              (Finset.univ.filter fun g : G ↦ ∃ z : Fin L, ι_G (Sum.inl z) = g).card = L := by
            conv_rhs => rw [← Fintype.card_fin L]
            symm
            refine Finset.card_bij (fun z _ ↦ ι_G (Sum.inl z))
              (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, rfl⟩⟩)
              (fun _ _ _ _ h ↦ Sum.inl.inj (ι_G.injective h))
              (fun g hg ↦ by
                rcases (Finset.mem_filter.mp hg).2 with ⟨z, rfl⟩
                exact ⟨z, Finset.mem_univ _, rfl⟩)
          rw [hcard]; field_simp [hL_posR.ne']
        · intro j _ hj; exact Finset.sum_eq_zero fun g _ ↦ by simp [hcoord, hj]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      · intro i _ hi
        exact Finset.sum_eq_zero fun ⟨j, g⟩ _ ↦ by simp [hcoord, hi]
      · intro hm'; exact absurd (Finset.mem_univ _) hm'
    nlinarith [norm_nonneg ψ₀]
  obtain ⟨V_pre, hV_pre⟩ :=
    exists_unitary_map_unit (ket (i₀, (0 : Fin (n + 1)), g₀)) ψ₀ (norm_ket _) hψ₀_norm
  refine ⟨V_pre, fun g b ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hV_pre, ψ₀, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simpa only [sampIota_apply, zero_add, Bool.false_xor, Bool.false_eq_true, ite_false] using
    extOracle_addOracle_ket (sampIota (m := m) hn ι_G) g b 0 false z

private def sampCntY {m L : ℕ} (g : Fin L → ZMod m) (b : Fin L → Bool)
    (x : ZMod m × Bool) : ℕ :=
  (Finset.univ.filter fun z : Fin L ↦ (g z, b z) = x).card

private def sampCntN {m L : ℕ} (g : Fin L → ZMod m) (a : ZMod m) : ℕ :=
  (Finset.univ.filter fun z : Fin L ↦ g z = a).card

private lemma samp_YES_pt_ge {m n L : ℕ} [NeZero m] (hn : 1 ≤ n) (hL : 1 ≤ L)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) {γ ε : ℝ} (hγ0 : 0 < γ)
    (i₀ : Fin m) (g₀ : G) (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc)
    (U : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G))
    (g : Fin L → ZMod m) (b : Fin L → Bool)
    (hU : U (ket (i₀, (0 : Fin (n + 1)), g₀)) =
      ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) •
        ∑ z : Fin L, ket (sampEM m (g z), if b z then Fin.last n else 0, ι_G (Sum.inl z))) :
    (2 / 3 : ℝ) - (C.queries : ℝ) *
      Real.sqrt (2 * (m : ℝ) *
        ∑ x : ZMod m × Bool, ((sampCntY g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) ≤
    C.acceptProb acc U := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let 𝒟_yes : Fin m → PMF (Fin (n + 1)) := fun _ ↦
    convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) (1 / 2) (by norm_num) (by norm_num)
  have h𝒟_yes_sim : HasSimilarMeans γ 𝒟_yes := by
    refine hasSimilarMeans_iff.mpr ⟨(n : ℝ) / 2, (n : ℝ) / 2, le_rfl,
      by simp only [sub_self]; positivity, fun _ ↦ ?_⟩
    simp [𝒟_yes, distMean_convexCombPMF, distMean_pure]; ring
  have h𝒟_yes_apply : ∀ (i : Fin m) (j : Fin (n + 1)), (𝒟_yes i j).toReal =
      if j = 0 ∨ j = Fin.last n then 1 / 2 else 0 := fun i j ↦ by
    dsimp only [𝒟_yes]; rw [convexCombPMF_toReal]
    by_cases h0 : j = 0
    · subst h0; simp [PMF.pure_apply, h0_ne_last]; ring
    · by_cases hl : j = Fin.last n
      · subst hl; simp [PMF.pure_apply, h0_ne_last.symm]
      · simp [PMF.pure_apply, h0, hl]
  let S_fib (i : Fin m) (j : Fin (n + 1)) : Finset (Fin L) :=
    if j = 0 then Finset.univ.filter fun z : Fin L ↦ g z = (sampEM m).symm i ∧ b z = false
    else if j = Fin.last n then
      Finset.univ.filter fun z : Fin L ↦ g z = (sampEM m).symm i ∧ b z = true
    else ∅
  let φ_yes (i : Fin m) (j : Fin (n + 1)) : EuclideanSpace ℂ G := fiberKet ι_G (S_fib i j) j
  have hφ_norm : ∀ i j, ‖φ_yes i j‖ = 1 := fun i j ↦ fiberKet_norm ι_G _ _
  have hφ_orth : ∀ i j l, j ≠ l → inner ℂ (φ_yes i j) (φ_yes i l) = 0 := fun i j l hjl ↦ by
    refine fiberKet_orth ι_G ?_ hjl
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hn0 : n ≠ 0 := by omega
    by_cases hj0 : j = 0 <;> by_cases hl0 : l = 0
    · exact hjl (hj0.trans hl0.symm)
    · by_cases hln : l = Fin.last n
      · simp only [S_fib, eq_true hj0, eq_false hl0, eq_true hln, ite_true, ite_false,
          Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        exact Bool.false_ne_true (hz1.2.symm.trans hz2.2)
      · simp [S_fib, hl0, hln] at hz2
    · by_cases hjn : j = Fin.last n
      · simp only [S_fib, eq_false hj0, eq_true hjn, eq_true hl0, ite_true, ite_false,
          Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        exact Bool.false_ne_true (hz2.2.symm.trans hz1.2)
      · simp [S_fib, hj0, hjn] at hz1
    · by_cases hjn : j = Fin.last n <;> by_cases hln : l = Fin.last n <;>
        simp [S_fib, hj0, hl0, hjn, hln, hn0] at hz1 hz2
      exact hjl (hjn.trans hln.symm)
  let ψ_yes : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
    ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
      ∑ j : Fin (n + 1), ((Real.sqrt (𝒟_yes i j).toReal : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (φ_yes i j))
  have hU_in_φ : U (ket (i₀, (0 : Fin (n + 1)), g₀)) =
      ∑ i : Fin m, ∑ j : Fin (n + 1),
        ((Real.sqrt ((S_fib i j).card / (L : ℝ)) : ℝ) : ℂ) •
          prodState (ket i) (prodState (ket j) (φ_yes i j)) := by
    ext ⟨i, j, g'⟩
    rw [hU, PiLp.smul_apply, smul_eq_mul, ofLp_sum, sampling_state_coord]
    dsimp only [φ_yes, fiberKet]
    split_ifs with h0
    · rw [h0, Nat.cast_zero, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      rw [Finset.sum_eq_zero, mul_zero]
      intro z _
      have hne : ¬ (i = sampEM m (g z) ∧ j = (if b z then Fin.last n else 0)) := by
        rintro ⟨hi, hj⟩
        have hmem : z ∈ S_fib i j := by
          have hgz : g z = (sampEM m).symm i := by rw [hi, (sampEM m).symm_apply_apply]
          cases hbz : b z <;> simp only [hbz, Bool.false_eq_true, ite_false, ite_true] at hj
          · subst hj; simp [S_fib, hgz, hbz]
          · subst hj; simp [S_fib, h0_ne_last.symm, hgz, hbz]
        have hpos : 0 < (S_fib i j).card := Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      simp only [ket_apply, Prod.mk.injEq]
      have : ¬ (i = sampEM m (g z) ∧ j = (if b z then Fin.last n else 0) ∧
          g' = ι_G (Sum.inl z)) := fun h ↦ hne ⟨h.1, h.2.1⟩
      simp [this]
    · simp only [PiLp.smul_apply, smul_eq_mul, ofLp_sum]
      have hcoeff : ((Real.sqrt (((S_fib i j).card : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
          ((1 / Real.sqrt ((S_fib i j).card : ℝ) : ℝ) : ℂ) =
          ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) := by
        have hSpos : (0 : ℝ) < (S_fib i j).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [← Complex.ofReal_mul, Real.sqrt_div (Nat.cast_nonneg _)]
        congr 1
        have hs : Real.sqrt ((S_fib i j).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
        rw [div_mul_div_comm, mul_one, mul_comm (Real.sqrt (L : ℝ)), div_mul_eq_div_div,
          div_self hs]
      rw [← mul_assoc, hcoeff]
      congr 1
      have hflt : Finset.univ.filter (fun z : Fin L ↦ z ∈ S_fib i j) = S_fib i j := by
        ext z; simp
      conv_rhs => rw [← hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hiff : (i = sampEM m (g z) ∧ j = if b z then Fin.last n else 0) ↔ z ∈ S_fib i j := by
        constructor
        · rintro ⟨hi, hj⟩
          have hgz : g z = (sampEM m).symm i := by rw [hi, (sampEM m).symm_apply_apply]
          cases hbz : b z <;> simp only [hbz, Bool.false_eq_true, ite_false, ite_true] at hj
          · subst hj; simp [S_fib, hgz, hbz]
          · subst hj; simp [S_fib, h0_ne_last.symm, hgz, hbz]
        · intro hz
          dsimp only [S_fib] at hz
          split_ifs at hz with hj0 hjl
          · rcases (Finset.mem_filter.mp hz).2 with ⟨hgz, hbz⟩
            subst hj0; simp [hgz, hbz]
          · rcases (Finset.mem_filter.mp hz).2 with ⟨hgz, hbz⟩
            subst hjl; simp [hgz, hbz]
          · simp at hz
      by_cases h : z ∈ S_fib i j
      · have h' := hiff.mpr h
        simp only [eq_true h, ite_true]
        simp only [ket_apply, Prod.mk.injEq, h'.1, h'.2, true_and]
      · have h' : ¬ (i = sampEM m (g z) ∧ j = if b z then Fin.last n else 0) :=
          fun hc ↦ h (hiff.mp hc)
        have h'' : ¬ (i = sampEM m (g z) ∧ j = (if b z then Fin.last n else 0) ∧
            g' = ι_G (Sum.inl z)) := fun hc ↦ h' ⟨hc.1, hc.2.1⟩
        simp [ket_apply, h, h'']
  have hψ_yes_eq : ψ_yes = ∑ i : Fin m, ∑ j : Fin (n + 1),
      ((Real.sqrt ((𝒟_yes i j).toReal / (m : ℝ)) : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (φ_yes i j)) := by
    dsimp only [ψ_yes]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_mul, Real.sqrt_div ENNReal.toReal_nonneg]
    congr 2; ring
  have hψ_yes_norm : ‖ψ_yes‖ = 1 := by
    rw [hψ_yes_eq]; exact sampling_state_norm_one 𝒟_yes φ_yes hφ_norm
  have ⟨hinner, hexact⟩ := sampling_state_inner_and_dist
    (fun i j ↦ Real.sqrt ((S_fib i j).card / (L : ℝ)))
    (fun i j ↦ Real.sqrt ((𝒟_yes i j).toReal / (m : ℝ))) φ_yes hφ_norm
  rw [← hU_in_φ, ← hψ_yes_eq] at hinner hexact
  have hreal : (inner ℂ (U (ket (i₀, (0 : Fin (n + 1)), g₀))) ψ_yes).im = 0 := by
    rw [hinner]; simp
  have hnn : 0 ≤ (inner ℂ (U (ket (i₀, (0 : Fin (n + 1)), g₀))) ψ_yes).re := by
    rw [hinner, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨W', hW'_init, hW'_diff⟩ :=
    exists_unitary_map_close C acc (i₀, (0 : Fin (n + 1)), g₀) U hψ_yes_norm hreal hnn
  have hW'_acc : (2 / 3 : ℝ) ≤ C.acceptProb acc W' :=
    (isQuantumSamplingTester_iff.mp htest).1 𝒟_yes W'
      (isQuantumSamplingAccess_iff.mpr ⟨φ_yes, hφ_norm, hφ_orth, hW'_init⟩) h𝒟_yes_sim
  have hdist_sq : ‖U (ket (i₀, (0 : Fin (n + 1)), g₀)) - ψ_yes‖ ^ 2 ≤
      2 * (m : ℝ) *
        ∑ x : ZMod m × Bool, ((sampCntY g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 := by
    rw [hexact, Fintype.sum_prod_type, Finset.mul_sum]
    have hreind : ∑ a : ZMod m, 2 * (m : ℝ) * ∑ c : Bool,
          ((sampCntY g b (a, c) : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 =
        ∑ i : Fin m, 2 * (m : ℝ) * ∑ c : Bool,
          ((sampCntY g b ((sampEM m).symm i, c) : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 :=
      Fintype.sum_equiv (sampEM m) _ _ fun a ↦ by simp
    rw [hreind]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : ∑ j : Fin (n + 1),
          (Real.sqrt ((S_fib i j).card / (L : ℝ)) -
            Real.sqrt ((𝒟_yes i j).toReal / (m : ℝ))) ^ 2 =
        (Real.sqrt ((sampCntY g b ((sampEM m).symm i, false) : ℝ) / (L : ℝ)) -
          Real.sqrt (1 / (2 * (m : ℝ)))) ^ 2 +
        (Real.sqrt ((sampCntY g b ((sampEM m).symm i, true) : ℝ) / (L : ℝ)) -
          Real.sqrt (1 / (2 * (m : ℝ)))) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0_ne_last.symm,
          Finset.mem_univ (Fin.last n)⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n),
          (Real.sqrt ((S_fib i j).card / (L : ℝ)) -
            Real.sqrt ((𝒟_yes i j).toReal / (m : ℝ))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [S_fib, h𝒟_yes_apply, hj0, hj1]
      have h0_eq : (S_fib i 0).card = sampCntY g b ((sampEM m).symm i, false) := by
        simp only [S_fib, ite_true, sampCntY]; congr 1
      have hl_eq : (S_fib i (Fin.last n)).card = sampCntY g b ((sampEM m).symm i, true) := by
        simp only [S_fib, h0_ne_last.symm, ite_false, ite_true, sampCntY]; congr 1
      rw [hrest, add_zero, h0_eq, hl_eq, h𝒟_yes_apply i, h𝒟_yes_apply i]
      simp only [true_or, or_true, ite_true]
      have hhalf : (1 / 2 : ℝ) / (m : ℝ) = 1 / (2 * (m : ℝ)) := by ring
      rw [hhalf]
    rw [hsub, Fintype.sum_bool, mul_add]
    have hF := sq_sqrt_sub_le (a := (sampCntY g b ((sampEM m).symm i, false) : ℝ) / (L : ℝ))
      (b := 1 / (2 * (m : ℝ))) (by positivity) (by positivity)
    have hT := sq_sqrt_sub_le (a := (sampCntY g b ((sampEM m).symm i, true) : ℝ) / (L : ℝ))
      (b := 1 / (2 * (m : ℝ))) (by positivity) (by positivity)
    have hrw1 : ((sampCntY g b ((sampEM m).symm i, false) : ℝ) / (L : ℝ) -
          1 / (2 * (m : ℝ))) ^ 2 / (1 / (2 * (m : ℝ))) =
        2 * (m : ℝ) * ((sampCntY g b ((sampEM m).symm i, false) : ℝ) / (L : ℝ) -
          1 / (2 * (m : ℝ))) ^ 2 := by
      field_simp [hm_pos.ne']
    have hrw2 : ((sampCntY g b ((sampEM m).symm i, true) : ℝ) / (L : ℝ) -
          1 / (2 * (m : ℝ))) ^ 2 / (1 / (2 * (m : ℝ))) =
        2 * (m : ℝ) * ((sampCntY g b ((sampEM m).symm i, true) : ℝ) / (L : ℝ) -
          1 / (2 * (m : ℝ))) ^ 2 := by
      field_simp [hm_pos.ne']
    linarith only [hF, hT, hrw1, hrw2]
  have hnorm_le : ‖U (ket (i₀, (0 : Fin (n + 1)), g₀)) - ψ_yes‖ ≤
      Real.sqrt (2 * (m : ℝ) *
        ∑ x : ZMod m × Bool, ((sampCntY g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hdist_sq
  have habs := abs_le.mp hW'_diff
  have hq_mul : (C.queries : ℝ) * ‖U (ket (i₀, (0 : Fin (n + 1)), g₀)) - ψ_yes‖ ≤
      (C.queries : ℝ) * Real.sqrt (2 * (m : ℝ) *
        ∑ x : ZMod m × Bool, ((sampCntY g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
  linarith only [habs.1, hW'_acc, hq_mul]

private lemma samp_YES_avg_ge {m L : ℕ} [NeZero m] (hL_eq : L = m ^ 2) (T : ℕ)
    (f : (Fin L → ZMod m) → (Fin L → Bool) → ℝ)
    (hf : ∀ g b,
      (2 / 3 : ℝ) - (T : ℝ) *
        Real.sqrt (2 * (m : ℝ) *
          ∑ x : ZMod m × Bool, ((sampCntY g b x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2) ≤
      f g b) :
    (2 / 3 : ℝ) - (T : ℝ) * Real.sqrt (2 / (m : ℝ)) ≤
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, f g b := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hL_pos : 1 ≤ L := by subst hL_eq; exact Nat.one_le_pow 2 m (NeZero.pos m)
  let err (p : (Fin L → ZMod m) × (Fin L → Bool)) : ℝ :=
    Real.sqrt (2 * (m : ℝ) *
      ∑ x : ZMod m × Bool, ((sampCntY p.1 p.2 x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2)
  have hcard_p : (Fintype.card ((Fin L → ZMod m) × (Fin L → Bool)) : ℝ) =
      (m : ℝ) ^ L * (2 : ℝ) ^ L := by
    simp [Fintype.card_prod, ZMod.card]
  have herr_sq : (1 / ((Finset.univ : Finset ((Fin L → ZMod m) × (Fin L → Bool))).card : ℝ)) *
      ∑ p : (Fin L → ZMod m) × (Fin L → Bool), (err p) ^ 2 ≤ 2 / (m : ℝ) := by
    rw [Finset.card_univ, hcard_p]
    have hsq_eq : ∀ p, (err p) ^ 2 = 2 * (m : ℝ) *
        ∑ x : ZMod m × Bool, ((sampCntY p.1 p.2 x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 :=
      fun p ↦ Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hsq_eq, ← Finset.mul_sum]
    have hemp := avg_empirical_sq_err (α := ZMod m × Bool) (L := L) hL_pos
    have hcard_x : (Fintype.card (ZMod m × Bool) : ℝ) = 2 * (m : ℝ) := by
      simp [Fintype.card_prod, ZMod.card]; ring
    rw [hcard_x] at hemp
    let ePair : ((Fin L → ZMod m) × (Fin L → Bool)) ≃ (Fin L → ZMod m × Bool) :=
      { toFun := fun ⟨g, b⟩ z ↦ (g z, b z)
        invFun := fun f ↦ (fun z ↦ (f z).1, fun z ↦ (f z).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hbij : ∑ p : (Fin L → ZMod m) × (Fin L → Bool),
          ∑ x : ZMod m × Bool, ((sampCntY p.1 p.2 x : ℝ) / (L : ℝ) - 1 / (2 * (m : ℝ))) ^ 2 =
        ∑ f : Fin L → ZMod m × Bool,
          ∑ x : ZMod m × Bool,
            (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
              1 / (2 * (m : ℝ))) ^ 2 :=
      Fintype.sum_equiv ePair _ _ fun _ ↦ rfl
    rw [hbij, show (m : ℝ) ^ L * (2 : ℝ) ^ L = (2 * (m : ℝ)) ^ L by rw [mul_pow, mul_comm]]
    calc (1 / (2 * (m : ℝ)) ^ L) * (2 * (m : ℝ) * ∑ f : Fin L → ZMod m × Bool,
            ∑ x : ZMod m × Bool,
              (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
                1 / (2 * (m : ℝ))) ^ 2)
        = 2 * (m : ℝ) * ((1 / (2 * (m : ℝ)) ^ L) * ∑ f : Fin L → ZMod m × Bool,
            ∑ x : ZMod m × Bool,
              (((Finset.univ.filter fun z : Fin L ↦ f z = x).card : ℝ) / (L : ℝ) -
                1 / (2 * (m : ℝ))) ^ 2) := by ring
      _ ≤ 2 * (m : ℝ) * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left hemp (by positivity)
      _ = 2 / (m : ℝ) := by rw [hL_eq]; push_cast; field_simp [hm_pos.ne']
  have herr_avg := avg_le_sqrt_of_avg_sq_le
    (Finset.univ_nonempty : (Finset.univ : Finset ((Fin L → ZMod m) × (Fin L → Bool))).Nonempty)
    (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ)) (fun p _ ↦ Real.sqrt_nonneg _) herr_sq
  rw [Finset.card_univ, hcard_p] at herr_avg
  have hsum_ge : ∑ p : (Fin L → ZMod m) × (Fin L → Bool), ((2 / 3 : ℝ) - (T : ℝ) * err p) ≤
      ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, f g b := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun b _ ↦ hf g b
  have havg_ge := mul_le_mul_of_nonneg_left hsum_ge
    (show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L) by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p,
    ← Finset.mul_sum, mul_sub] at havg_ge
  have h23 : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * (((m : ℝ) ^ L * (2 : ℝ) ^ L) * (2 / 3 : ℝ)) =
      2 / 3 := by
    have hne : (m : ℝ) ^ L * (2 : ℝ) ^ L ≠ 0 := by positivity
    field_simp [hne]
  have hmul : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ((T : ℝ) * ∑ p, err p) =
      (T : ℝ) * ((1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ p, err p) := by ring
  rw [h23, hmul] at havg_ge
  have hT_le : (T : ℝ) * ((1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) * ∑ p, err p) ≤
      (T : ℝ) * Real.sqrt (2 / (m : ℝ)) :=
    mul_le_mul_of_nonneg_left herr_avg (Nat.cast_nonneg _)
  linarith only [havg_ge, hT_le]

private lemma samp_NO_pt_le {m n L : ℕ} [NeZero m] (hn : 1 ≤ n) (hL : 1 ≤ L)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (ι_G : Fin L ⊕ Fin (n + 1) ↪ G) {γ ε : ℝ} (hγ1 : γ < 1) (hε1 : ε ≤ (1 - γ) / 4)
    (i₀ : Fin m) (g₀ : G) (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc)
    (U : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G))
    (g : Fin L → ZMod m) (x : ZMod m → Bool)
    (hU : U (ket (i₀, (0 : Fin (n + 1)), g₀)) =
      ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) •
        ∑ z : Fin L, ket (sampEM m (g z), if x (g z) then Fin.last n else 0, ι_G (Sum.inl z)))
    (hlo : (m : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ))
    (hhi : ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ≤ 3 * (m : ℝ) / 4) :
    C.acceptProb acc U ≤
      (1 / 3 : ℝ) + (C.queries : ℝ) *
        Real.sqrt ((m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let 𝒟_x : Fin m → PMF (Fin (n + 1)) := fun i ↦
    if x ((sampEM m).symm i) then PMF.pure (Fin.last n) else PMF.pure 0
  have hfar : IsFarFromSimilarMeans γ ε 𝒟_x := by
    refine isFarFromSimilarMeans_of_pure_extremes (NeZero.pos m) hn
      (fun i ↦ x ((sampEM m).symm i)) ?_
    have hcardT : (Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = true).card =
        (Finset.univ.filter fun a : ZMod m ↦ x a = true).card :=
      Finset.card_bij (fun i _ ↦ (sampEM m).symm i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ (sampEM m).symm.injective h)
        (fun a ha ↦ ⟨sampEM m a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp ha).2⟩, (sampEM m).symm_apply_apply a⟩)
    have hcardF : (Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = false).card =
        m - (Finset.univ.filter fun a : ZMod m ↦ x a = true).card := by
      have hunion : (Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = true) ∪
          (Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = false) = Finset.univ := by
        ext i; cases x ((sampEM m).symm i) <;> simp
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = true)
          (Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = false) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hcardT] at htot
      omega
    have hmin_ge : (m : ℝ) / 4 ≤ min
        ((Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = false).card : ℝ)
        ((Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = true).card : ℝ) := by
      rw [hcardT, hcardF]
      have hle_m : (Finset.univ.filter fun a : ZMod m ↦ x a = true).card ≤ m := by
        calc _ ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      rw [Nat.cast_sub hle_m]
      exact le_min (by linarith) hlo
    have hrat : (1 / 2 : ℝ) ≤ 2 * min
        ((Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = false).card : ℝ)
        ((Finset.univ.filter fun i : Fin m ↦ x ((sampEM m).symm i) = true).card : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith
    nlinarith
  let S_fib (i : Fin m) (j : Fin (n + 1)) : Finset (Fin L) :=
    if j = (if x ((sampEM m).symm i) then Fin.last n else 0) then
      Finset.univ.filter fun z : Fin L ↦ g z = (sampEM m).symm i
    else ∅
  let φ_no (i : Fin m) (j : Fin (n + 1)) : EuclideanSpace ℂ G := fiberKet ι_G (S_fib i j) j
  have hφ_norm : ∀ i j, ‖φ_no i j‖ = 1 := fun i j ↦ fiberKet_norm ι_G _ _
  have hφ_orth : ∀ i j l, j ≠ l → inner ℂ (φ_no i j) (φ_no i l) = 0 := fun i j l hjl ↦ by
    refine fiberKet_orth ι_G ?_ hjl
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    by_cases h1 : j = (if x ((sampEM m).symm i) then Fin.last n else 0) <;>
      by_cases h2 : l = (if x ((sampEM m).symm i) then Fin.last n else 0) <;>
      simp [S_fib, h1, h2] at hz1 hz2
    exact hjl (h1.trans h2.symm)
  let ψ_no : EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
    ∑ i : Fin m, ((1 / Real.sqrt (m : ℝ) : ℝ) : ℂ) •
      ∑ j : Fin (n + 1), ((Real.sqrt (𝒟_x i j).toReal : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (φ_no i j))
  have hU_in_φ : U (ket (i₀, (0 : Fin (n + 1)), g₀)) =
      ∑ i : Fin m, ∑ j : Fin (n + 1),
        ((Real.sqrt ((S_fib i j).card / (L : ℝ)) : ℝ) : ℂ) •
          prodState (ket i) (prodState (ket j) (φ_no i j)) := by
    ext ⟨i, j, g'⟩
    rw [hU, PiLp.smul_apply, smul_eq_mul, ofLp_sum, sampling_state_coord]
    dsimp only [φ_no, fiberKet]
    split_ifs with h0
    · rw [h0, Nat.cast_zero, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      rw [Finset.sum_eq_zero, mul_zero]
      intro z _
      have hne : ¬ (i = sampEM m (g z) ∧ j = (if x (g z) then Fin.last n else 0)) := by
        rintro ⟨hi, hj⟩
        have hgz : g z = (sampEM m).symm i := by rw [hi, (sampEM m).symm_apply_apply]
        have hmem : z ∈ S_fib i j := by simp [S_fib, hj, hgz]
        have hpos : 0 < (S_fib i j).card := Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      simp only [ket_apply, Prod.mk.injEq]
      have : ¬ (i = sampEM m (g z) ∧ j = (if x (g z) then Fin.last n else 0) ∧
          g' = ι_G (Sum.inl z)) := fun h ↦ hne ⟨h.1, h.2.1⟩
      simp [this]
    · simp only [PiLp.smul_apply, smul_eq_mul, ofLp_sum]
      have hcoeff : ((Real.sqrt (((S_fib i j).card : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
          ((1 / Real.sqrt ((S_fib i j).card : ℝ) : ℝ) : ℂ) =
          ((1 / Real.sqrt (L : ℝ) : ℝ) : ℂ) := by
        have hSpos : (0 : ℝ) < (S_fib i j).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [← Complex.ofReal_mul, Real.sqrt_div (Nat.cast_nonneg _)]
        congr 1
        have hs : Real.sqrt ((S_fib i j).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
        rw [div_mul_div_comm, mul_one, mul_comm (Real.sqrt (L : ℝ)), div_mul_eq_div_div,
          div_self hs]
      rw [← mul_assoc, hcoeff]
      congr 1
      have hflt : Finset.univ.filter (fun z : Fin L ↦ z ∈ S_fib i j) = S_fib i j := by
        ext z; simp
      conv_rhs => rw [← hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hiff : (i = sampEM m (g z) ∧ j = if x (g z) then Fin.last n else 0) ↔ z ∈ S_fib i j := by
        constructor
        · rintro ⟨hi, hj⟩
          have hgz : g z = (sampEM m).symm i := by rw [hi, (sampEM m).symm_apply_apply]
          simp [S_fib, hj, hgz]
        · intro hz
          by_cases hj : j = (if x ((sampEM m).symm i) then Fin.last n else 0)
          · simp only [S_fib, eq_true hj, ite_true, Finset.mem_filter, Finset.mem_univ,
              true_and] at hz
            simp [hj, hz]
          · simp [S_fib, hj] at hz
      by_cases h : z ∈ S_fib i j
      · have h' := hiff.mpr h
        simp only [eq_true h, ite_true]
        simp only [ket_apply, Prod.mk.injEq, h'.1, h'.2, true_and]
      · have h' : ¬ (i = sampEM m (g z) ∧ j = if x (g z) then Fin.last n else 0) :=
          fun hc ↦ h (hiff.mp hc)
        have h'' : ¬ (i = sampEM m (g z) ∧ j = (if x (g z) then Fin.last n else 0) ∧
            g' = ι_G (Sum.inl z)) := fun hc ↦ h' ⟨hc.1, hc.2.1⟩
        simp [ket_apply, h, h'']
  have hψ_no_eq : ψ_no = ∑ i : Fin m, ∑ j : Fin (n + 1),
      ((Real.sqrt ((𝒟_x i j).toReal / (m : ℝ)) : ℝ) : ℂ) •
        prodState (ket i) (prodState (ket j) (φ_no i j)) := by
    dsimp only [ψ_no]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_mul, Real.sqrt_div ENNReal.toReal_nonneg]
    congr 2; ring
  have hψ_no_norm : ‖ψ_no‖ = 1 := by
    rw [hψ_no_eq]; exact sampling_state_norm_one 𝒟_x φ_no hφ_norm
  have ⟨hinner, hexact⟩ := sampling_state_inner_and_dist
    (fun i j ↦ Real.sqrt ((S_fib i j).card / (L : ℝ)))
    (fun i j ↦ Real.sqrt ((𝒟_x i j).toReal / (m : ℝ))) φ_no hφ_norm
  rw [← hU_in_φ, ← hψ_no_eq] at hinner hexact
  have hreal : (inner ℂ (U (ket (i₀, (0 : Fin (n + 1)), g₀))) ψ_no).im = 0 := by
    rw [hinner]; simp
  have hnn : 0 ≤ (inner ℂ (U (ket (i₀, (0 : Fin (n + 1)), g₀))) ψ_no).re := by
    rw [hinner, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨W', hW'_init, hW'_diff⟩ :=
    exists_unitary_map_close C acc (i₀, (0 : Fin (n + 1)), g₀) U hψ_no_norm hreal hnn
  have hW'_acc : C.acceptProb acc W' ≤ 1 / 3 :=
    (isQuantumSamplingTester_iff.mp htest).2 𝒟_x W'
      (isQuantumSamplingAccess_iff.mpr ⟨φ_no, hφ_norm, hφ_orth, hW'_init⟩) hfar
  have hdist_sq : ‖U (ket (i₀, (0 : Fin (n + 1)), g₀)) - ψ_no‖ ^ 2 ≤
      (m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2 := by
    rw [hexact, Finset.mul_sum]
    have hreind : ∑ a : ZMod m, (m : ℝ) * ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2 =
        ∑ i : Fin m, (m : ℝ) *
          ((sampCntN g ((sampEM m).symm i) : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2 :=
      Fintype.sum_equiv (sampEM m) _ _ fun a ↦ by simp
    rw [hreind]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set j₀ : Fin (n + 1) := if x ((sampEM m).symm i) then Fin.last n else 0
    rw [Finset.sum_eq_single j₀]
    · have hD1 : (𝒟_x i j₀).toReal = 1 := by
        dsimp only [𝒟_x, j₀]; cases x ((sampEM m).symm i) <;> simp [PMF.pure_apply]
      have hS1 : (S_fib i j₀).card = sampCntN g ((sampEM m).symm i) := by
        simp [S_fib, j₀, sampCntN]
      rw [hD1, hS1]
      have hle := sq_sqrt_sub_le (a := (sampCntN g ((sampEM m).symm i) : ℝ) / (L : ℝ))
        (b := 1 / (m : ℝ)) (by positivity) (by positivity)
      have hrw : ((sampCntN g ((sampEM m).symm i) : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2 /
            (1 / (m : ℝ)) =
          (m : ℝ) * ((sampCntN g ((sampEM m).symm i) : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2 := by
        field_simp [hm_pos.ne']
      linarith only [hle, hrw]
    · intro j _ hne
      have hD0 : (𝒟_x i j).toReal = 0 := by
        dsimp only [𝒟_x, j₀] at hne ⊢
        cases hxi : x ((sampEM m).symm i) <;> simp [hxi] at hne ⊢ <;> simp [hne]
      simp [S_fib, j₀, hne, hD0]
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hnorm_le : ‖U (ket (i₀, (0 : Fin (n + 1)), g₀)) - ψ_no‖ ≤
      Real.sqrt ((m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hdist_sq
  have habs := abs_le.mp hW'_diff
  have hq_mul : (C.queries : ℝ) * ‖U (ket (i₀, (0 : Fin (n + 1)), g₀)) - ψ_no‖ ≤
      (C.queries : ℝ) *
        Real.sqrt ((m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
  linarith only [habs.2, hW'_acc, hq_mul]

private lemma samp_NO_avg_le {m L : ℕ} [NeZero m] (hm_big : 80 ≤ m) (hL_eq : L = m ^ 2) (T : ℕ)
    (f : (Fin L → ZMod m) → (ZMod m → Bool) → ℝ)
    (hf1 : ∀ g x, f g x ≤ 1)
    (hf_good : ∀ g x,
      (m : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) →
      ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ≤ 3 * (m : ℝ) / 4 →
      f g x ≤ (1 / 3 : ℝ) + (T : ℝ) *
        Real.sqrt ((m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2)) :
    (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
      ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool, f g x ≤
      (8 / 15 : ℝ) + (T : ℝ) * Real.sqrt (1 / (m : ℝ)) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hL_pos : 1 ≤ L := by subst hL_eq; exact Nat.one_le_pow 2 m (NeZero.pos m)
  let errN (g : Fin L → ZMod m) : ℝ :=
    Real.sqrt ((m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2)
  have hcard_g : (Fintype.card (Fin L → ZMod m) : ℝ) = (m : ℝ) ^ L := by simp [ZMod.card]
  have herr_sq : (1 / ((Finset.univ : Finset (Fin L → ZMod m)).card : ℝ)) *
      ∑ g : Fin L → ZMod m, (errN g) ^ 2 ≤ 1 / (m : ℝ) := by
    rw [Finset.card_univ, hcard_g]
    have hsq_eq : ∀ g, (errN g) ^ 2 =
        (m : ℝ) * ∑ a : ZMod m, ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2 :=
      fun g ↦ Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp_rw [hsq_eq, ← Finset.mul_sum]
    have hemp := avg_empirical_sq_err (α := ZMod m) (L := L) hL_pos
    rw [ZMod.card] at hemp
    calc (1 / (m : ℝ) ^ L) * ((m : ℝ) * ∑ g : Fin L → ZMod m, ∑ a : ZMod m,
            ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2)
        = (m : ℝ) * ((1 / (m : ℝ) ^ L) * ∑ g : Fin L → ZMod m, ∑ a : ZMod m,
            ((sampCntN g a : ℝ) / (L : ℝ) - 1 / (m : ℝ)) ^ 2) := by ring
      _ ≤ (m : ℝ) * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left hemp hm_pos.le
      _ = 1 / (m : ℝ) := by rw [hL_eq]; push_cast; field_simp [hm_pos.ne']
  have herr_avg := avg_le_sqrt_of_avg_sq_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin L → ZMod m)).Nonempty)
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)) (fun g _ ↦ Real.sqrt_nonneg _) herr_sq
  rw [Finset.card_univ, hcard_g] at herr_avg
  let Bad := Finset.univ.filter fun x : ZMod m → Bool ↦
    ¬ ((m : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ∧
      ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ≤ 3 * (m : ℝ) / 4)
  have hpt : ∀ (g : Fin L → ZMod m) (x : ZMod m → Bool),
      f g x ≤ (1 / 3 : ℝ) + (T : ℝ) * errN g + (if x ∈ Bad then 1 else 0) := fun g x ↦ by
    by_cases hx : x ∈ Bad
    · simp only [eq_true hx, ite_true]
      have h1 := hf1 g x
      have h2 : 0 ≤ (T : ℝ) * errN g := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      linarith
    · simp only [eq_false hx, ite_false, add_zero]
      have hgood : (m : ℝ) / 4 ≤ ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ∧
          ((Finset.univ.filter fun a : ZMod m ↦ x a = true).card : ℝ) ≤ 3 * (m : ℝ) / 4 := by
        by_contra hc; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      exact hf_good g x hgood.1 hgood.2
  have hsum_le : ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool, f g x ≤
      ((m : ℝ) ^ L * (2 : ℝ) ^ m) * (1 / 3 : ℝ) +
      (2 : ℝ) ^ m * ((T : ℝ) * ∑ g : Fin L → ZMod m, errN g) +
      (m : ℝ) ^ L * (Bad.card : ℝ) := by
    calc ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool, f g x
        ≤ ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
            ((1 / 3 : ℝ) + (T : ℝ) * errN g + (if x ∈ Bad then 1 else 0)) :=
          Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun x _ ↦ hpt g x
      _ = ((m : ℝ) ^ L * (2 : ℝ) ^ m) * (1 / 3 : ℝ) +
          (2 : ℝ) ^ m * ((T : ℝ) * ∑ g : Fin L → ZMod m, errN g) +
          (m : ℝ) ^ L * (Bad.card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
          push_cast; ring
  have havg := mul_le_mul_of_nonneg_left hsum_le
    (show (0 : ℝ) ≤ 1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m) by positivity)
  have hmL_ne : (m : ℝ) ^ L ≠ 0 := by positivity
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hrew : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
        (((m : ℝ) ^ L * (2 : ℝ) ^ m) * (1 / 3 : ℝ) +
          (2 : ℝ) ^ m * ((T : ℝ) * ∑ g : Fin L → ZMod m, errN g) +
          (m : ℝ) ^ L * (Bad.card : ℝ)) =
      (1 / 3 : ℝ) + (T : ℝ) * ((1 / (m : ℝ) ^ L) * ∑ g : Fin L → ZMod m, errN g) +
        (Bad.card : ℝ) / (2 : ℝ) ^ m := by
    field_simp [hmL_ne, h2m_ne]
  rw [hrew] at havg
  have hbad_le : (Bad.card : ℝ) / (2 : ℝ) ^ m ≤ 1 / 5 := by
    have h1 := card_unbalanced_bool_fn_le (m := m)
    have h2 : 8 / (m : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      have : (80 : ℝ) ≤ m := by exact_mod_cast hm_big
      linarith
    exact h1.trans h2
  have hT_le : (T : ℝ) * ((1 / (m : ℝ) ^ L) * ∑ g : Fin L → ZMod m, errN g) ≤
      (T : ℝ) * Real.sqrt (1 / (m : ℝ)) :=
    mul_le_mul_of_nonneg_left herr_avg (Nat.cast_nonneg _)
  linarith only [havg, hbad_le, hT_le]

private lemma samp_cube_root_gap_lower_bound {m T : ℕ} (hm : 2 ≤ m)
    (hgap : (2 / 15 : ℝ) - (T : ℝ) * (Real.sqrt (2 / (m : ℝ)) + Real.sqrt (1 / (m : ℝ))) ≤
      16 * (T : ℝ) * Real.sqrt ((T : ℝ) / (m : ℝ))) :
    (1 / 100 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_contra hlt
  push Not at hlt
  have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hm13_le_sqrt : (m : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hterm1 : (T : ℝ) * (Real.sqrt (2 / (m : ℝ)) + Real.sqrt (1 / (m : ℝ))) ≤ 3 / 100 := by
    have hsum : Real.sqrt (2 / (m : ℝ)) + Real.sqrt (1 / (m : ℝ)) ≤ 3 / Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
      have h3 : (Real.sqrt 2 + 1) / Real.sqrt (m : ℝ) ≤ 3 / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith [add_div (Real.sqrt 2) 1 (Real.sqrt (m : ℝ))]
    have hTdiv : (T : ℝ) / Real.sqrt (m : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
      linarith [mul_le_mul_of_nonneg_left hm13_le_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    calc (T : ℝ) * (Real.sqrt (2 / (m : ℝ)) + Real.sqrt (1 / (m : ℝ)))
        ≤ (T : ℝ) * (3 / Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hsum hT_nn
      _ = 3 * ((T : ℝ) / Real.sqrt (m : ℝ)) := by ring
      _ ≤ 3 / 100 := by linarith
  have hT3_le : (T : ℝ) ^ 3 ≤ (m : ℝ) / 100 ^ 3 := by
    have hpow := pow_le_pow_left₀ hT_nn hlt.le 3
    have hrhs : ((1 / 100 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (m : ℝ) / 100 ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hm_pos.le]
      norm_num; ring
    linarith
  have hterm2_sq : (16 * (T : ℝ) * Real.sqrt ((T : ℝ) / (m : ℝ))) ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hrew : (16 : ℝ) ^ 2 * (T : ℝ) ^ 2 * ((T : ℝ) / (m : ℝ)) =
        256 * ((T : ℝ) ^ 3 / (m : ℝ)) := by ring
    rw [hrew]
    have hdiv : (T : ℝ) ^ 3 / (m : ℝ) ≤ 1 / 100 ^ 3 := by
      rw [div_le_iff₀ hm_pos]
      have : (1 / 100 ^ 3 : ℝ) * (m : ℝ) = (m : ℝ) / 100 ^ 3 := by ring
      linarith
    linarith
  have hterm2 : 16 * (T : ℝ) * Real.sqrt ((T : ℝ) / (m : ℝ)) ≤ 1 / 50 := by
    have hsq := Real.sqrt_le_sqrt hterm2_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hsq
    exact hsq
  linarith

/-! ### Main Theorem: `Ω(m^{1/3})` Lower Bound for Quantum Sampling Access -/

/-- **Cube-root lower bound for quantum sampling-access similar-means testing** (the
$\Omega(m^{1/3})$ term of Theorem 4.4 of `arXiv:2608.00741`): any quantum sampling-access tester
for `γ`-similar means (`2 ≤ m`, `1 ≤ n`, `0 < γ < 1`, `ε ≤ (1 - γ) / 4`,
`m^2 + (n + 1) ≤ |G|`) uses at least `(1 / 100) * m^(1/3)` oracle queries. -/
theorem sampling_access_cube_root_lower_bound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W]
    (hG : m ^ 2 + (n + 1) ≤ Fintype.card G) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε1 : ε ≤ (1 - γ) / 4)
    (i₀ : Fin m) (g₀ : G) (C : QuantumOracleCircuit (Fin m × Fin (n + 1) × G) W)
    (acc : Finset ((Fin m × Fin (n + 1) × G) × OracleMode × W))
    (htest : IsQuantumSamplingTester γ ε i₀ g₀ C acc) :
    (1 / 100 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) ≤ (C.queries : ℝ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  set L : ℕ := m ^ 2 with hL_def
  have hL_pos : 1 ≤ L := Nat.one_le_pow 2 m (by omega)
  have hcard_sum : Fintype.card (Fin L ⊕ Fin (n + 1)) ≤ Fintype.card G := by
    simpa [Fintype.card_sum, L] using hG
  let ι_G : Fin L ⊕ Fin (n + 1) ↪ G :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard_sum)
  let embG : Fin (n + 1) ↪ G := ⟨fun j ↦ ι_G (Sum.inr j), fun _ _ h ↦ Sum.inr.inj (ι_G.injective h)⟩
  by_cases hsmall : m < 80
  · exact samp_small_m_lower_bound hm hn hsmall embG hγ0 hγ1 hε1 i₀ g₀ C acc htest
  have hm_big : 80 ≤ m := by omega
  obtain ⟨V_pre, hU_init⟩ := samp_exists_Vpre (m := m) hn hL_pos ι_G i₀ g₀
  let U_of (g : Fin L → ZMod m) (b : Fin L → Bool) :
      EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin m × Fin (n + 1) × G) :=
    V_pre.trans (extOracle (sampIota (m := m) hn ι_G) (addOracle g b))
  have hYES_avg : (2 / 3 : ℝ) - (C.queries : ℝ) * Real.sqrt (2 / (m : ℝ)) ≤
      (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
        ∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (U_of g b) :=
    samp_YES_avg_ge hL_def C.queries (fun g b ↦ C.acceptProb acc (U_of g b)) fun g b ↦
      samp_YES_pt_ge hn hL_pos ι_G hγ0 i₀ g₀ C acc htest (U_of g b) g b (hU_init g b)
  have hacc_le_one : ∀ (g : Fin L → ZMod m) (x : ZMod m → Bool),
      C.acceptProb acc (U_of g (fun z ↦ x (g z))) ≤ 1 := fun g x ↦ by
    rw [QuantumOracleCircuit.acceptProb_eq_sum]
    calc ∑ p ∈ acc, ‖(C.run (U_of g (fun z ↦ x (g z)))).ofLp p‖ ^ 2
        ≤ ∑ p : (Fin m × Fin (n + 1) × G) × OracleMode × W,
            ‖(C.run (U_of g (fun z ↦ x (g z)))).ofLp p‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 1 := by rw [← EuclideanSpace.norm_sq_eq, C.norm_run, one_pow]
  have hNO_avg : (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
      ∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
        C.acceptProb acc (U_of g (fun z ↦ x (g z))) ≤
      (8 / 15 : ℝ) + (C.queries : ℝ) * Real.sqrt (1 / (m : ℝ)) :=
    samp_NO_avg_le hm_big hL_def C.queries (fun g x ↦ C.acceptProb acc (U_of g (fun z ↦ x (g z))))
      hacc_le_one fun g x hlo hhi ↦
        samp_NO_pt_le hn hL_pos ι_G hγ1 hε1 i₀ g₀ C acc htest (U_of g (fun z ↦ x (g z))) g x
          (hU_init g (fun z ↦ x (g z))) hlo hhi
  obtain ⟨W_sim, hF_sim, C_sim, acc_sim, hq_sim, hacc_sim⟩ :=
    simAddOracleCircuit (((0 : ZMod m), false), (⟨0, by omega⟩ : Fin L))
      (sampIota (m := m) hn ι_G) V_pre C acc
  let _ : Fintype W_sim := hF_sim
  have hind := compressed_oracle_indistinguishability C_sim acc_sim
  simp_rw [hacc_sim, hq_sim] at hind
  have hgap : (2 / 15 : ℝ) -
      (C.queries : ℝ) * (Real.sqrt (2 / (m : ℝ)) + Real.sqrt (1 / (m : ℝ))) ≤
      16 * (C.queries : ℝ) * Real.sqrt ((C.queries : ℝ) / (m : ℝ)) := by
    have h1 : (2 / 15 : ℝ) -
        (C.queries : ℝ) * (Real.sqrt (2 / (m : ℝ)) + Real.sqrt (1 / (m : ℝ))) ≤
        (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ L)) *
          (∑ g : Fin L → ZMod m, ∑ b : Fin L → Bool, C.acceptProb acc (U_of g b)) -
        (1 / ((m : ℝ) ^ L * (2 : ℝ) ^ m)) *
          (∑ g : Fin L → ZMod m, ∑ x : ZMod m → Bool,
            C.acceptProb acc (U_of g (fun z ↦ x (g z)))) := by linarith only [hYES_avg, hNO_avg]
    exact h1.trans ((le_abs_self _).trans hind)
  exact samp_cube_root_gap_lower_bound hm hgap

end Papers.arxiv_2608_00741
