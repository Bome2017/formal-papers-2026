module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debattam Das, Krishnendu Gongopadhyay,
   Khushi Mishra, "Combinatorial Structure of Inert and Ambiguous Classes in Modular Group",
   arXiv:2602.19176 (v1), https://arxiv.org/abs/2602.19176. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2602_19176.AmbiguousStructure
public import Papers.arxiv_2602_19176.HyperbolicRoots

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Asymptotics of Ambiguous and Primitive Ambiguous Conjugacy Classes

Cumulative length-stratified cardinality bridges for `𝒜_{≤2t}` and `𝒜^{np}_{≤2t}`, two-sided
exponential growth `|𝒜_{≤2t}| ≃ 2^{t/2}` (Lemma 3.3(2)), upper bounds on non-primitive ambiguous
classes `|𝒜^{np}_{2t}|` and `|𝒜^{np}_{≤2t}|` (Lemma 3.4), asymptotic dominance of primitive
ambiguous classes `|𝒜^p_{2t}| ~ |𝒜_{2t}|` and `|𝒜^p_{≤2t}| ~ |𝒜_{≤2t}|` (Lemma 3.5), and
Theorem 1.2 for `arXiv:2602.19176v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19176.ambiguousClassesLe_eq_biUnion`,
  `Papers.arxiv_2602_19176.card_ambiguousClassesLe`,
  `Papers.arxiv_2602_19176.nonPrimAmbiguousClassesLe_eq_biUnion`,
  `Papers.arxiv_2602_19176.card_nonPrimAmbiguousClassesLe`,
  `Papers.arxiv_2602_19176.card_prim_add_nonPrimAmbiguousClassesExact`,
  `Papers.arxiv_2602_19176.card_prim_add_nonPrimAmbiguousClassesLe`: finite disjoint-union
  cardinality bridges for `𝒜_{≤2t}`, `𝒜^{np}_{≤2t}`, and primitive/non-primitive decompositions.
* `Papers.arxiv_2602_19176.lemma_3_3_2_ambiguous_theta`: Lemma 3.3(2),
  `|𝒜_{≤2t}| ≃ 2^{t/2}`.
* `Papers.arxiv_2602_19176.lemma_3_4_1`, `Papers.arxiv_2602_19176.lemma_3_4_2`: Lemma 3.4,
  `|𝒜^{np}_{2t}| ≤ (t / 2) * 2^{(t + 2) / 4}` and
  `|𝒜^{np}_{≤2t}| ≤ (t^2 / 2) * 2^{(t + 2) / 4}`.
* `Papers.arxiv_2602_19176.lemma_3_5_1`, `Papers.arxiv_2602_19176.lemma_3_5_2`: Lemma 3.5,
  `|𝒜^p_{2t}| ~ |𝒜_{2t}|` and `|𝒜^p_{≤2t}| ~ |𝒜_{≤2t}|`.
* `Papers.arxiv_2602_19176.thm_1_2_1_ambiguous_main`,
  `Papers.arxiv_2602_19176.thm_1_2_2_ambiguous_main`: Theorem 1.2.

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`):
  - Lemma 3.3(2) (lines 977, 998–1034): `lemma_3_3_2_ambiguous_theta`.
  - Lemma 3.4 (lines 1048–1069): `lemma_3_4_1`, `lemma_3_4_2`.
  - Lemma 3.5 (lines 1070–1097): `lemma_3_5_1`, `lemma_3_5_2`.
  - Theorem 1.2 (lines 189–200, 1099–1118): `thm_1_2_1_ambiguous_main`,
    `thm_1_2_2_ambiguous_main`.
-/

public section

namespace Papers.arxiv_2602_19176

open Filter Topology
open scoped MatrixGroups

/-! ### Finite disjoint-union cardinality bridges -/

private lemma natCard_eq_toFinset_card {α : Type*} {s : Set α} (hs : s.Finite) :
    Nat.card s = hs.toFinset.card := by
  classical
  have : Fintype s := hs.fintype
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1
  ext x
  simp

/-- `ambiguousClassesLe (2 * t)` is the finite disjoint union of `ambiguousClassesExact (2 * n)`
over `n ∈ Finset.Icc 1 t`. -/
theorem ambiguousClassesLe_eq_biUnion (t : ℕ) :
    ambiguousClassesLe (2 * t) =
      ⋃ n ∈ Finset.Icc 1 t, ambiguousClassesExact (2 * n) := by
  ext c
  simp only [mem_ambiguousClassesLe_iff, Set.mem_iUnion, Finset.mem_Icc,
    mem_ambiguousClassesExact_iff]
  constructor
  · rintro ⟨hc, hle⟩
    obtain ⟨h4, m, hm⟩ := four_le_and_even_conjWordLength_of_mem_ambiguousClasses hc
    exact ⟨m, ⟨by omega, by omega⟩, hc, by omega⟩
  · rintro ⟨n, ⟨_, hnt⟩, hc, hlen⟩
    exact ⟨hc, by omega⟩

/-- Cumulative cardinality bridge: `Nat.card (ambiguousClassesLe (2 * t))` equals the sum of
`Nat.card (ambiguousClassesExact (2 * n))` over `n ∈ Finset.Icc 1 t`. -/
theorem card_ambiguousClassesLe (t : ℕ) :
    Nat.card (ambiguousClassesLe (2 * t)) =
      ∑ n ∈ Finset.Icc 1 t, Nat.card (ambiguousClassesExact (2 * n)) := by
  classical
  rw [natCard_eq_toFinset_card (finite_ambiguousClassesLe (2 * t))]
  have hfin : (finite_ambiguousClassesLe (2 * t)).toFinset =
      (Finset.Icc 1 t).biUnion fun n ↦ (finite_ambiguousClassesExact (2 * n)).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, ambiguousClassesLe_eq_biUnion,
      Set.mem_iUnion, exists_prop]
  rw [hfin, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (natCard_eq_toFinset_card (finite_ambiguousClassesExact (2 * n))).symm
  · intro m _ n _ hmn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hm hn
    rw [Set.Finite.mem_toFinset, mem_ambiguousClassesExact_iff] at hm hn
    omega

/-- `nonPrimAmbiguousClassesLe (2 * t)` is the finite disjoint union of
`nonPrimAmbiguousClassesExact (2 * n)` over `n ∈ Finset.Icc 1 t`. -/
theorem nonPrimAmbiguousClassesLe_eq_biUnion (t : ℕ) :
    nonPrimAmbiguousClassesLe (2 * t) =
      ⋃ n ∈ Finset.Icc 1 t, nonPrimAmbiguousClassesExact (2 * n) := by
  ext c
  simp only [mem_nonPrimAmbiguousClassesLe_iff, mem_ambiguousClassesLe_iff, Set.mem_iUnion,
    Finset.mem_Icc, mem_nonPrimAmbiguousClassesExact_iff, mem_ambiguousClassesExact_iff]
  constructor
  · rintro ⟨⟨hc, hle⟩, hnp⟩
    obtain ⟨h4, m, hm⟩ := four_le_and_even_conjWordLength_of_mem_ambiguousClasses hc
    exact ⟨m, ⟨by omega, by omega⟩, ⟨hc, by omega⟩, hnp⟩
  · rintro ⟨n, ⟨_, hnt⟩, ⟨hc, hlen⟩, hnp⟩
    exact ⟨⟨hc, by omega⟩, hnp⟩

/-- Cumulative non-primitive cardinality bridge:
`Nat.card (nonPrimAmbiguousClassesLe (2 * t))` equals the sum of
`Nat.card (nonPrimAmbiguousClassesExact (2 * n))` over `n ∈ Finset.Icc 1 t`. -/
theorem card_nonPrimAmbiguousClassesLe (t : ℕ) :
    Nat.card (nonPrimAmbiguousClassesLe (2 * t)) =
      ∑ n ∈ Finset.Icc 1 t, Nat.card (nonPrimAmbiguousClassesExact (2 * n)) := by
  classical
  rw [natCard_eq_toFinset_card (finite_nonPrimAmbiguousClassesLe (2 * t))]
  have hfin : (finite_nonPrimAmbiguousClassesLe (2 * t)).toFinset =
      (Finset.Icc 1 t).biUnion
        fun n ↦ (finite_nonPrimAmbiguousClassesExact (2 * n)).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, nonPrimAmbiguousClassesLe_eq_biUnion,
      Set.mem_iUnion, exists_prop]
  rw [hfin, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (natCard_eq_toFinset_card (finite_nonPrimAmbiguousClassesExact (2 * n))).symm
  · intro m _ n _ hmn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hm hn
    rw [Set.Finite.mem_toFinset, mem_nonPrimAmbiguousClassesExact_iff,
      mem_ambiguousClassesExact_iff] at hm hn
    omega

/-- Exact-length primitive/non-primitive cardinality split:
`|𝒜^p_k| + |𝒜^{np}_k| = |𝒜_k|`. -/
theorem card_prim_add_nonPrimAmbiguousClassesExact (k : ℕ) :
    Nat.card (primAmbiguousClassesExact k) + Nat.card (nonPrimAmbiguousClassesExact k) =
      Nat.card (ambiguousClassesExact k) := by
  classical
  rw [natCard_eq_toFinset_card (finite_primAmbiguousClassesExact k),
    natCard_eq_toFinset_card (finite_nonPrimAmbiguousClassesExact k),
    natCard_eq_toFinset_card (finite_ambiguousClassesExact k)]
  have hunion : (finite_ambiguousClassesExact k).toFinset =
      (finite_primAmbiguousClassesExact k).toFinset ∪
        (finite_nonPrimAmbiguousClassesExact k).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, ambiguousClassesExact_eq_union,
      Set.mem_union]
  have hdisj : Disjoint (finite_primAmbiguousClassesExact k).toFinset
      (finite_nonPrimAmbiguousClassesExact k).toFinset := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp (disjoint_prim_nonPrimAmbiguousClassesExact k) h1 h2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Cumulative primitive/non-primitive cardinality split:
`|𝒜^p_{≤k}| + |𝒜^{np}_{≤k}| = |𝒜_{≤k}|`. -/
theorem card_prim_add_nonPrimAmbiguousClassesLe (k : ℕ) :
    Nat.card (primAmbiguousClassesLe k) + Nat.card (nonPrimAmbiguousClassesLe k) =
      Nat.card (ambiguousClassesLe k) := by
  classical
  rw [natCard_eq_toFinset_card (finite_primAmbiguousClassesLe k),
    natCard_eq_toFinset_card (finite_nonPrimAmbiguousClassesLe k),
    natCard_eq_toFinset_card (finite_ambiguousClassesLe k)]
  have hunion : (finite_ambiguousClassesLe k).toFinset =
      (finite_primAmbiguousClassesLe k).toFinset ∪
        (finite_nonPrimAmbiguousClassesLe k).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, ambiguousClassesLe_eq_union,
      Set.mem_union]
  have hdisj : Disjoint (finite_primAmbiguousClassesLe k).toFinset
      (finite_nonPrimAmbiguousClassesLe k).toFinset := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp (disjoint_prim_nonPrimAmbiguousClassesLe k) h1 h2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-! ### Growth bounds for `|𝒜_{2t}|` and `|𝒜_{≤2t}|` (Lemma 3.3(2)) -/

private lemma sqrt_two_pow (n : ℕ) : (Real.sqrt 2) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private lemma sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  have h : (2 : ℝ) ≤ (3 / 2) ^ 2 := by norm_num
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, h⟩

private lemma card_ambiguousClassesExact_le_three_halves_mul (n : ℕ) :
    (Nat.card (ambiguousClassesExact (2 * n)) : ℝ) ≤ (3 / 2 : ℝ) * (Real.sqrt 2) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Nat.card (ambiguousClassesExact (2 * 0)) = 0 := by
      rw [mul_zero, ambiguousClassesExact_zero]
      exact Nat.card_of_isEmpty
    rw [h0]
    norm_num
  · rw [lemma_3_3_1_card_ambiguousClassesExact hn]
    split_ifs with heven
    · obtain ⟨m, hm⟩ := heven
      have hm1 : 1 ≤ m := by omega
      have hdiv : n / 2 = m := by omega
      rw [hdiv]
      have hle_nat : 3 * 2 ^ (m - 1) - 2 ≤ 3 * 2 ^ (m - 1) := Nat.sub_le _ _
      have hcast : ((3 * 2 ^ (m - 1) - 2 : ℕ) : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ (m - 1) := by
        exact_mod_cast hle_nat
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      have hsq : (Real.sqrt 2) ^ n = (2 : ℝ) ^ m := by
        rw [show n = 2 * m by omega, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq, hpow]
      linarith
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      obtain ⟨m, rfl⟩ := hodd
      have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hdiv]
      have hle_nat : 2 ^ (m + 1) - 2 ≤ 2 ^ (m + 1) := Nat.sub_le _ _
      have hcast : ((2 ^ (m + 1) - 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast hle_nat
      have hsq : (Real.sqrt 2) ^ (2 * m + 1) = (2 : ℝ) ^ m * Real.sqrt 2 := by
        rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hmul : (2 : ℝ) ^ (m + 1) = Real.sqrt 2 * (Real.sqrt 2) ^ (2 * m + 1) := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 :=
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        rw [hsq, pow_succ]
        calc (2 : ℝ) ^ m * 2 = (2 : ℝ) ^ m * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2]
          _ = Real.sqrt 2 * ((2 : ℝ) ^ m * Real.sqrt 2) := by ring
      calc ((2 ^ (m + 1) - 2 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (m + 1) := hcast
        _ = Real.sqrt 2 * (Real.sqrt 2) ^ (2 * m + 1) := hmul
        _ ≤ (3 / 2 : ℝ) * (Real.sqrt 2) ^ (2 * m + 1) := by
          gcongr
          exact sqrt_two_le_three_halves

private lemma card_ambiguousClassesExact_ge_half_add_one {t : ℕ} (ht : 4 ≤ t) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2) + 1 ≤
      (Nat.card (ambiguousClassesExact (2 * t)) : ℝ) := by
  rw [← sqrt_two_pow, lemma_3_3_1_card_ambiguousClassesExact (by omega)]
  split_ifs with heven
  · obtain ⟨m, hm⟩ := heven
    have hm2 : 2 ≤ m := by omega
    have hdiv : t / 2 = m := by omega
    rw [hdiv]
    have h2m_ge : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hpow_nat : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [mul_comm, ← pow_succ, show m - 1 + 1 = m by omega]
    have hsub_ge : 2 ≤ 3 * 2 ^ (m - 1) := by omega
    have hcast : ((3 * 2 ^ (m - 1) - 2 : ℕ) : ℝ) = (3 : ℝ) * (2 : ℝ) ^ (m - 1) - 2 := by
      rw [Nat.cast_sub hsub_ge]
      push_cast
      rfl
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by exact_mod_cast hpow_nat.symm
    have hsq : (Real.sqrt 2) ^ t = (2 : ℝ) ^ m := by
      rw [show t = 2 * m by omega, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2m_real : (4 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_ge
    rw [hcast, hsq]
    linarith
  · have hodd : Odd t := Nat.not_even_iff_odd.mp heven
    obtain ⟨m, rfl⟩ := hodd
    have hm2 : 2 ≤ m := by omega
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    have h2m_ge : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    have hsub_ge : 2 ≤ 2 ^ (m + 1) := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      omega
    have hcast : ((2 ^ (m + 1) - 2 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m - 2 := by
      rw [Nat.cast_sub hsub_ge]
      push_cast
      rw [pow_succ]
      ring
    have hsq : (Real.sqrt 2) ^ (2 * m + 1) = (2 : ℝ) ^ m * Real.sqrt 2 := by
      rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2m_real : (4 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_ge
    have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := sqrt_two_le_three_halves
    rw [hcast, hsq]
    nlinarith

private lemma card_ambiguousClassesLe_le_six_mul (t : ℕ) :
    (Nat.card (ambiguousClassesLe (2 * t)) : ℝ) ≤ 6 * (2 : ℝ) ^ ((t : ℝ) / 2) := by
  rw [card_ambiguousClassesLe, Nat.cast_sum, ← sqrt_two_pow]
  calc ∑ n ∈ Finset.Icc 1 t, (Nat.card (ambiguousClassesExact (2 * n)) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 t, (3 / 2 : ℝ) * (Real.sqrt 2) ^ n :=
        Finset.sum_le_sum fun n _ ↦ card_ambiguousClassesExact_le_three_halves_mul n
    _ = (3 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 t, (Real.sqrt 2) ^ n := by
        rw [← Finset.mul_sum]
    _ ≤ (3 / 2 : ℝ) * ∑ n ∈ Finset.range (t + 1), (Real.sqrt 2) ^ n := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦ by positivity
        intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_range]
        omega
    _ ≤ 6 * (Real.sqrt 2) ^ t := by
        have hsqrt_gt : 1 < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]
          norm_num
        have hne : Real.sqrt 2 ≠ 1 := ne_of_gt hsqrt_gt
        rw [geom_sum_eq hne]
        have hsub_pos : 0 < Real.sqrt 2 - 1 := by linarith
        have hinv : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hdiv_eq : ((Real.sqrt 2) ^ (t + 1) - 1) / (Real.sqrt 2 - 1) =
            ((Real.sqrt 2) ^ (t + 1) - 1) * (Real.sqrt 2 + 1) := by
          rw [div_eq_iff (ne_of_gt hsub_pos)]
          symm
          calc ((Real.sqrt 2) ^ (t + 1) - 1) * (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)
              = ((Real.sqrt 2) ^ (t + 1) - 1) * ((Real.sqrt 2 - 1) * (Real.sqrt 2 + 1)) := by ring
            _ = (Real.sqrt 2) ^ (t + 1) - 1 := by rw [hinv, mul_one]
        rw [hdiv_eq]
        have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := sqrt_two_le_three_halves
        have hpow_nonneg : 0 ≤ (Real.sqrt 2) ^ t := by positivity
        have hstep : ((Real.sqrt 2) ^ (t + 1) - 1) * (Real.sqrt 2 + 1) ≤
            4 * (Real.sqrt 2) ^ t := by
          rw [pow_succ]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        linarith

/-- Lemma 3.3(2) (`\label{3.3}`): `|𝒜_{≤ 2t}| ≃ 2^{t/2}`. -/
theorem lemma_3_3_2_ambiguous_theta :
    AsymptoticTheta
      (fun t ↦ (Nat.card (ambiguousClassesLe (2 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ ((t : ℝ) / 2)) := by
  rw [asymptoticTheta_iff]
  refine ⟨1 / 2, by norm_num, 6, by norm_num, 1, by norm_num, 1, by norm_num, 4, fun t ht ↦ ?_⟩
  constructor
  · have hle_card : Nat.card (ambiguousClassesExact (2 * t)) ≤
        Nat.card (ambiguousClassesLe (2 * t)) := by
      rw [card_ambiguousClassesLe]
      exact Finset.single_le_sum (f := fun n ↦ Nat.card (ambiguousClassesExact (2 * n)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hle_real : (Nat.card (ambiguousClassesExact (2 * t)) : ℝ) ≤
        (Nat.card (ambiguousClassesLe (2 * t)) : ℝ) := by exact_mod_cast hle_card
    exact (card_ambiguousClassesExact_ge_half_add_one ht).trans hle_real
  · linarith [card_ambiguousClassesLe_le_six_mul t]

/-! ### Non-primitive ambiguous class bounds (Lemma 3.4) -/

private lemma card_ambiguousClassesExact_le_rpow_of_le_div_three {t s : ℕ} (ht : 6 ≤ t)
    (hs : s ≤ t / 3) :
    (Nat.card (ambiguousClassesExact (2 * s)) : ℝ) ≤ (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
  have hs_real : (s : ℝ) ≤ (t : ℝ) / 3 := by
    have h3 : 3 * s ≤ t := by omega
    have h3r : (3 : ℝ) * (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast h3
    linarith
  have ht_real : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  calc (Nat.card (ambiguousClassesExact (2 * s)) : ℝ)
      ≤ (3 / 2 : ℝ) * (Real.sqrt 2) ^ s := card_ambiguousClassesExact_le_three_halves_mul s
    _ ≤ (2 : ℝ) * (2 : ℝ) ^ ((s : ℝ) / 2) := by
        rw [sqrt_two_pow]
        gcongr
        norm_num
    _ = (2 : ℝ) ^ (1 + (s : ℝ) / 2) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    _ ≤ (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        linarith

private lemma properDivisor_le_div_three_of_ne_half {t s : ℕ} (hs : s ∈ t.properDivisors)
    (hne : s ≠ t / 2) : s ≤ t / 3 := by
  rw [Nat.mem_properDivisors] at hs
  obtain ⟨⟨q, hq⟩, hlt⟩ := hs
  have hq3 : 3 ≤ q := by
    by_contra h
    have hq_le : q ≤ 2 := by omega
    interval_cases q
    · simp at hq; omega
    · simp at hq; omega
    · exact hne (by omega)
  have h3s : 3 * s ≤ t := by nlinarith
  omega

/-- Lemma 3.4(1) (`\label{3.4}`): for all `1 ≤ t`,
`|𝒜^{np}_{2t}| ≤ (t / 2) * 2^{(t + 2) / 4}`. -/
theorem lemma_3_4_1 {t : ℕ} (ht : 1 ≤ t) :
    (Nat.card (nonPrimAmbiguousClassesExact (2 * t)) : ℝ) ≤
      (t : ℝ) / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
  have hbase : (Nat.card (nonPrimAmbiguousClassesExact (2 * t)) : ℝ) ≤
      ∑ s ∈ t.properDivisors, (Nat.card (ambiguousClassesExact (2 * s)) : ℝ) := by
    rw [card_nonPrimAmbiguousClassesExact ht, Nat.cast_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hle : Nat.card (primAmbiguousClassesExact (2 * s)) ≤
        Nat.card (ambiguousClassesExact (2 * s)) := by
      have hsplit := card_prim_add_nonPrimAmbiguousClassesExact (2 * s)
      omega
    exact_mod_cast hle
  refine hbase.trans ?_
  have hrpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
    apply Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  by_cases ht6 : t ≤ 6
  · interval_cases t
    · have hpd : (1 : ℕ).properDivisors = ∅ := by decide
      rw [hpd, Finset.sum_empty]
      positivity
    · have hpd : (2 : ℕ).properDivisors = {1} := by decide
      have h1 : Nat.card (ambiguousClassesExact (2 * 1)) = 0 := by simp
      rw [hpd, Finset.sum_singleton, h1, Nat.cast_zero]
      positivity
    · have hpd : (3 : ℕ).properDivisors = {1} := by decide
      have h1 : Nat.card (ambiguousClassesExact (2 * 1)) = 0 := by simp
      rw [hpd, Finset.sum_singleton, h1, Nat.cast_zero]
      positivity
    · have hpd : (4 : ℕ).properDivisors = {1, 2} := by decide
      rw [hpd, Finset.sum_pair (by decide)]
      have h1 : Nat.card (ambiguousClassesExact (2 * 1)) = 0 := by simp
      have h2 : Nat.card (ambiguousClassesExact (2 * 2)) = 1 := by
        simpa using card_ambiguousClassesExact_even (by decide) (by decide : Even 2)
      rw [h1, h2]
      push_cast
      linarith
    · have hpd : (5 : ℕ).properDivisors = {1} := by decide
      have h1 : Nat.card (ambiguousClassesExact (2 * 1)) = 0 := by simp
      rw [hpd, Finset.sum_singleton, h1, Nat.cast_zero]
      positivity
    · have hpd : (6 : ℕ).properDivisors = {1, 2, 3} := by decide
      rw [hpd, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      have h1 : Nat.card (ambiguousClassesExact (2 * 1)) = 0 := by simp
      have h2 : Nat.card (ambiguousClassesExact (2 * 2)) = 1 := by
        simpa using card_ambiguousClassesExact_even (by decide) (by decide : Even 2)
      have h3 : Nat.card (ambiguousClassesExact (2 * 3)) = 2 := by
        simpa using card_ambiguousClassesExact_odd (by decide : Odd 3)
      rw [h1, h2, h3]
      push_cast
      linarith
  · have ht7 : 7 ≤ t := by omega
    by_cases heven : Even t
    · have hhalf_mem : t / 2 ∈ t.properDivisors := by
        rw [Nat.mem_properDivisors]
        obtain ⟨k, rfl⟩ := heven
        exact ⟨⟨2, by omega⟩, by omega⟩
      rw [← Finset.add_sum_erase _ _ hhalf_mem]
      have hhalf_bound :
          (Nat.card (ambiguousClassesExact (2 * (t / 2))) : ℝ) ≤
            (3 / 2 : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
        calc (Nat.card (ambiguousClassesExact (2 * (t / 2))) : ℝ)
            ≤ (3 / 2 : ℝ) * (Real.sqrt 2) ^ (t / 2) :=
              card_ambiguousClassesExact_le_three_halves_mul (t / 2)
          _ = (3 / 2 : ℝ) * (2 : ℝ) ^ (((t / 2 : ℕ) : ℝ) / 2) := by rw [sqrt_two_pow]
          _ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              have h2 : 2 * (t / 2) ≤ t := Nat.mul_div_le t 2
              have h2r : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2
              linarith
      have hrest_sub : t.properDivisors.erase (t / 2) ⊆ Finset.Icc 1 (t / 3) := by
        intro s hs
        rw [Finset.mem_erase] at hs
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_properDivisors hs.2,
          properDivisor_le_div_three_of_ne_half hs.2 hs.1⟩
      have hrest_card : (t.properDivisors.erase (t / 2)).card ≤ t / 3 := by
        calc (t.properDivisors.erase (t / 2)).card
            ≤ (Finset.Icc 1 (t / 3)).card := Finset.card_le_card hrest_sub
          _ = t / 3 := by simp
      have hrest_sum :
          ∑ s ∈ t.properDivisors.erase (t / 2),
              (Nat.card (ambiguousClassesExact (2 * s)) : ℝ) ≤
            ((t / 3 : ℕ) : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
        calc ∑ s ∈ t.properDivisors.erase (t / 2),
                (Nat.card (ambiguousClassesExact (2 * s)) : ℝ)
            ≤ ∑ _s ∈ t.properDivisors.erase (t / 2), (2 : ℝ) ^ (((t : ℝ) + 2) / 4) :=
              Finset.sum_le_sum fun s hs ↦
                card_ambiguousClassesExact_le_rpow_of_le_div_three (by omega)
                  (Finset.mem_Icc.mp (hrest_sub hs)).2
          _ = ((t.properDivisors.erase (t / 2)).card : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((t / 3 : ℕ) : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
              gcongr
      have hcoeff : (3 / 2 : ℝ) + ((t / 3 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
        have ht8 : 8 ≤ t := by
          obtain ⟨k, rfl⟩ := heven
          omega
        have hnat : 3 + 2 * (t / 3) ≤ t := by omega
        have hreal : (3 : ℝ) + 2 * ((t / 3 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnat
        linarith
      calc (Nat.card (ambiguousClassesExact (2 * (t / 2))) : ℝ) +
              ∑ s ∈ t.properDivisors.erase (t / 2),
                (Nat.card (ambiguousClassesExact (2 * s)) : ℝ)
          ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) +
              ((t / 3 : ℕ) : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) :=
            add_le_add hhalf_bound hrest_sum
        _ = ((3 / 2 : ℝ) + ((t / 3 : ℕ) : ℝ)) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by ring
        _ ≤ (t : ℝ) / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
            gcongr
    · have hsub : t.properDivisors ⊆ Finset.Icc 1 (t / 3) := by
        intro s hs
        rw [Finset.mem_Icc]
        refine ⟨Nat.pos_of_mem_properDivisors hs, properDivisor_le_div_three_of_ne_half hs ?_⟩
        intro hEq
        have hdvd := (Nat.mem_properDivisors.mp hs).1
        rw [hEq] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hodd : Odd t := Nat.not_even_iff_odd.mp heven
        obtain ⟨m, rfl⟩ := hodd
        have hhalf : (2 * m + 1) / 2 = m := by omega
        rw [hhalf] at hq
        have hm3 : 3 ≤ m := by omega
        rcases le_or_gt q 2 with hq2 | hq3
        · nlinarith
        · nlinarith
      have hcard : t.properDivisors.card ≤ t / 3 := by
        calc t.properDivisors.card
            ≤ (Finset.Icc 1 (t / 3)).card := Finset.card_le_card hsub
          _ = t / 3 := by simp
      calc ∑ s ∈ t.properDivisors, (Nat.card (ambiguousClassesExact (2 * s)) : ℝ)
          ≤ ∑ _s ∈ t.properDivisors, (2 : ℝ) ^ (((t : ℝ) + 2) / 4) :=
            Finset.sum_le_sum fun s hs ↦
              card_ambiguousClassesExact_le_rpow_of_le_div_three (by omega)
                (Finset.mem_Icc.mp (hsub hs)).2
        _ = (t.properDivisors.card : ℝ) * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (t : ℝ) / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
            gcongr
            have h2 : 2 * t.properDivisors.card ≤ t := by omega
            have h2r : (2 : ℝ) * (t.properDivisors.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2
            linarith

/-- Lemma 3.4(2) (`\label{3.4}`): for all `t : ℕ`,
`|𝒜^{np}_{≤ 2t}| ≤ (t^2 / 2) * 2^{(t + 2) / 4}`. -/
theorem lemma_3_4_2 (t : ℕ) :
    (Nat.card (nonPrimAmbiguousClassesLe (2 * t)) : ℝ) ≤
      (t : ℝ) ^ 2 / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
  rw [card_nonPrimAmbiguousClassesLe, Nat.cast_sum]
  calc ∑ n ∈ Finset.Icc 1 t, (Nat.card (nonPrimAmbiguousClassesExact (2 * n)) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 t, (n : ℝ) / 2 * (2 : ℝ) ^ (((n : ℝ) + 2) / 4) :=
        Finset.sum_le_sum fun n hn ↦ lemma_3_4_1 (Finset.mem_Icc.mp hn).1
    _ ≤ ∑ _n ∈ Finset.Icc 1 t, (t : ℝ) / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnt : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        linarith
    _ = ((Finset.Icc 1 t).card : ℝ) * ((t : ℝ) / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (t : ℝ) ^ 2 / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4) := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel]
        ring

/-! ### Asymptotic equivalence of primitive and all ambiguous classes (Lemma 3.5 & Theorem 1.2) -/

private lemma tendsto_pow_mul_rpow_div_rpow (k : ℕ) :
    Tendsto
      (fun t : ℕ ↦ ((t : ℝ) ^ k / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4)) /
        ((1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2)))
      atTop (𝓝 0) := by
  have hr : 1 < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ (1 / 2 : ℝ) *
      ((t : ℝ) ^ k / ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul ((2 : ℝ) ^ (1 / 2 : ℝ))
  refine hlim.congr fun t ↦ ?_
  have hpow_eq : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ t = (2 : ℝ) ^ ((t : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hrpow_div :
      (2 : ℝ) ^ (((t : ℝ) + 2) / 4) / (2 : ℝ) ^ ((t : ℝ) / 2) =
        (2 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ t := by
    rw [hpow_eq, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc (2 : ℝ) ^ (1 / 2 : ℝ) * ((t : ℝ) ^ k / ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ t)
      = (t : ℝ) ^ k * ((2 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ t) := by ring
    _ = (t : ℝ) ^ k * ((2 : ℝ) ^ (((t : ℝ) + 2) / 4) / (2 : ℝ) ^ ((t : ℝ) / 2)) := by
        rw [hrpow_div]
    _ = ((t : ℝ) ^ k / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4)) /
          ((1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2)) := by ring

private lemma asymptoticSim_of_split_bounds {p np a : ℕ → ℕ} {k : ℕ}
    (hsplit : ∀ t : ℕ, p t + np t = a t)
    (hnp : ∀ t : ℕ, 4 ≤ t → (np t : ℝ) ≤ (t : ℝ) ^ k / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4))
    (ha : ∀ t : ℕ, 4 ≤ t → (1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2) ≤ (a t : ℝ)) :
    AsymptoticSim (fun t ↦ (p t : ℝ)) (fun t ↦ (a t : ℝ)) := by
  rw [asymptoticSim_iff]
  let err : ℕ → ℝ := fun t ↦
    ((t : ℝ) ^ k / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4)) /
      ((1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2))
  have hlo : Tendsto (fun t ↦ 1 - err t) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_mul_rpow_div_rpow k)
    simpa [err] using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with t ht
    have hlow_pos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2) := by positivity
    have ha_pos : 0 < (a t : ℝ) := lt_of_lt_of_le hlow_pos (ha t ht)
    have hsum_real : (p t : ℝ) + (np t : ℝ) = (a t : ℝ) := by exact_mod_cast hsplit t
    have hratio : (p t : ℝ) / (a t : ℝ) = 1 - (np t : ℝ) / (a t : ℝ) := by
      field_simp [ne_of_gt ha_pos]
      linarith
    rw [hratio]
    have hdiv_le : (np t : ℝ) / (a t : ℝ) ≤ err t := by
      dsimp only [err]
      calc (np t : ℝ) / (a t : ℝ)
          ≤ ((t : ℝ) ^ k / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4)) / (a t : ℝ) := by
            gcongr
            exact hnp t ht
        _ ≤ ((t : ℝ) ^ k / 2 * (2 : ℝ) ^ (((t : ℝ) + 2) / 4)) /
              ((1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2)) := by
            gcongr
            exact ha t ht
    linarith
  · filter_upwards [eventually_ge_atTop 4] with t ht
    have hlow_pos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 2) := by positivity
    have ha_pos : 0 < (a t : ℝ) := lt_of_lt_of_le hlow_pos (ha t ht)
    have hp_le : (p t : ℝ) ≤ (a t : ℝ) := by
      have : p t ≤ a t := by have := hsplit t; omega
      exact_mod_cast this
    exact (div_le_one ha_pos).mpr hp_le

/-- Lemma 3.5(1) (`\label{3.5}`): `|𝒜^p_{2t}| ~ |𝒜_{2t}|` as `t → ∞`. -/
theorem lemma_3_5_1 :
    AsymptoticSim
      (fun t ↦ (Nat.card (primAmbiguousClassesExact (2 * t)) : ℝ))
      (fun t ↦ (Nat.card (ambiguousClassesExact (2 * t)) : ℝ)) := by
  refine asymptoticSim_of_split_bounds (k := 1)
    (fun t ↦ card_prim_add_nonPrimAmbiguousClassesExact (2 * t))
    (fun t ht ↦ by simpa using lemma_3_4_1 (by omega : 1 ≤ t))
    (fun t ht ↦ by linarith [card_ambiguousClassesExact_ge_half_add_one ht])

/-- Lemma 3.5(2) (`\label{3.5}`): `|𝒜^p_{≤ 2t}| ~ |𝒜_{≤ 2t}|` as `t → ∞`. -/
theorem lemma_3_5_2 :
    AsymptoticSim
      (fun t ↦ (Nat.card (primAmbiguousClassesLe (2 * t)) : ℝ))
      (fun t ↦ (Nat.card (ambiguousClassesLe (2 * t)) : ℝ)) := by
  refine asymptoticSim_of_split_bounds (k := 2)
    (fun t ↦ card_prim_add_nonPrimAmbiguousClassesLe (2 * t))
    (fun t _ ↦ lemma_3_4_2 t)
    (fun t ht ↦ ?_)
  have hle_card : Nat.card (ambiguousClassesExact (2 * t)) ≤
      Nat.card (ambiguousClassesLe (2 * t)) := by
    rw [card_ambiguousClassesLe]
    exact Finset.single_le_sum (f := fun n ↦ Nat.card (ambiguousClassesExact (2 * n)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hle_real : (Nat.card (ambiguousClassesExact (2 * t)) : ℝ) ≤
      (Nat.card (ambiguousClassesLe (2 * t)) : ℝ) := by exact_mod_cast hle_card
  linarith [card_ambiguousClassesExact_ge_half_add_one ht]

/-- Theorem 1.2(1) (`\label{ambiguous}`): the number `|𝒜_{≤ 2t}|` of ambiguous conjugacy classes
of minimal word length at most `2t` satisfies `|𝒜_{≤ 2t}| ≃ 2^{t/2}`. -/
theorem thm_1_2_1_ambiguous_main :
    AsymptoticTheta
      (fun t ↦ (Nat.card (ambiguousClassesLe (2 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ ((t : ℝ) / 2)) :=
  lemma_3_3_2_ambiguous_theta

/-- Theorem 1.2(2) (`\label{ambiguous}`): the number `|𝒜^p_{≤ 2t}|` of primitive ambiguous
conjugacy classes of minimal word length at most `2t` is asymptotic to `|𝒜_{≤ 2t}|`. -/
theorem thm_1_2_2_ambiguous_main :
    AsymptoticSim
      (fun t ↦ (Nat.card (primAmbiguousClassesLe (2 * t)) : ℝ))
      (fun t ↦ (Nat.card (ambiguousClassesLe (2 * t)) : ℝ)) :=
  lemma_3_5_2

end Papers.arxiv_2602_19176
