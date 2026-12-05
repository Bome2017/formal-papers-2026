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

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.SpecificLimits.StolzCesaro
public import Papers.arxiv_2602_19176.InertCounting

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Asymptotics of Inert and Primitive Inert Conjugacy Classes

Asymptotic cardinality of `𝒯_{4t}` and `T_{2t}` (Theorem 2.12), cumulative length-stratified
bridges for `ℐ_{≤4t}` and `ℐ^{np}_{≤4t}`, Stolz–Cesàro asymptotics for `|ℐ_{4t}|` and
`|ℐ_{≤4t}|` (Theorem 2.13), non-primitive upper bounds `|ℐ^{np}_{4t}|` and `|ℐ^{np}_{≤4t}|`
(Lemma 2.14), primitive dominance (Theorem 2.15), and Theorem 1.1 from `arXiv:2602.19176v1` under
standard Lean axioms.

## Main declarations

* `thm_2_11_card_inertSeqSet_sim`, `thm_2_11_card_inertWordSet_sim`: `|T_{2t}| ~ 2^t` and
  `|𝒯_{4t}| ~ 2^t` (Theorem 2.12).
* `card_inertClassesLe_four_mul`, `card_nonPrimInertClassesLe_four_mul`,
  `card_primInertClassesExact_add_nonPrim`, `card_primInertClassesLe_add_nonPrim`,
  `properDivisors_subset_Icc_half`, `card_properDivisors_le_half`,
  `card_inertClassesExact_bounds_real`: cumulative `4t`-bridges, splits, and error bounds.
* `thm_2_12_1_card_inertClassesExact_sim`, `stolz_cesaro_inert_sum_sim`,
  `thm_2_12_2_card_inertClassesLe_sim`: Theorem 2.13.
* `lemma_2_13_1`, `lemma_2_13_2`: Lemma 2.14.
* `thm_2_14_1`, `thm_2_14_1_explicit`, `thm_2_14_2`, `thm_2_14_2_explicit`: Theorem 2.15.
* `inertClassesLe_two_mul_eq`, `primInertClassesLe_two_mul_eq`, `thm_1_1_1_inert_main`,
  `thm_1_1_2_inert_main`: Theorem 1.1 (`\label{inert}`).

## Source correspondence

* `main.tex` (`arXiv:2602.19176v1`):
  - Theorem 2.12 (`\label{2.11}`, lines 704–722); Theorem 2.13 (`\label{2.12}`, lines 723–766);
  - Lemma 2.14 (`\label{2.13}`, lines 767–785); Theorem 2.15 (`\label{2.14}`, lines 787–813);
  - Theorem 1.1 (`\label{inert}`, lines 176–187, 816–835).
-/

public section

namespace Papers.arxiv_2602_19176

open Filter Topology
open scoped MatrixGroups

/-! ### Exponential decay and finite-set cardinality helpers -/

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_pow_eq (n : ℕ) : (Real.sqrt 2) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

private lemma two_pow_half_div_two_pow_le (t : ℕ) :
    (2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t ≤ 1 / (Real.sqrt 2) ^ t := by
  have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt_pos : 0 < Real.sqrt 2 := by linarith [one_lt_sqrt_two]
  have hnum : (2 : ℝ) ^ (t / 2) ≤ (Real.sqrt 2) ^ t := by
    calc (2 : ℝ) ^ (t / 2) = (Real.sqrt 2 ^ 2) ^ (t / 2) := by rw [hsq]
      _ = (Real.sqrt 2) ^ (2 * (t / 2)) := by rw [← pow_mul]
      _ ≤ (Real.sqrt 2) ^ t := pow_le_pow_right₀ one_lt_sqrt_two.le (Nat.mul_div_le t 2)
  have hden : (2 : ℝ) ^ t = (Real.sqrt 2) ^ t * (Real.sqrt 2) ^ t := by
    calc (2 : ℝ) ^ t = (Real.sqrt 2 ^ 2) ^ t := by rw [hsq]
      _ = (Real.sqrt 2) ^ (t + t) := by rw [← pow_mul, two_mul]
      _ = (Real.sqrt 2) ^ t * (Real.sqrt 2) ^ t := pow_add _ t t
  rw [hden]
  calc (2 : ℝ) ^ (t / 2) / ((Real.sqrt 2) ^ t * (Real.sqrt 2) ^ t)
      ≤ (Real.sqrt 2) ^ t / ((Real.sqrt 2) ^ t * (Real.sqrt 2) ^ t) := by gcongr
    _ = 1 / (Real.sqrt 2) ^ t := by
        field_simp [pow_ne_zero t hsqrt_pos.ne']

private lemma tendsto_pow_mul_two_pow_half_div_two_pow (k : ℕ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ k * ((2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ k / (Real.sqrt 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k one_lt_sqrt_two
  refine squeeze_zero (fun t ↦ by positivity) (fun t ↦ ?_) hlim
  have hle := mul_le_mul_of_nonneg_left (two_pow_half_div_two_pow_le t)
    (by positivity : 0 ≤ (t : ℝ) ^ k)
  simpa only [mul_one_div] using hle

private lemma tendsto_pow_div_rpow_half (k : ℕ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ k / (2 : ℝ) ^ ((t : ℝ) / 2)) atTop (𝓝 0) := by
  simpa only [← sqrt_two_pow_eq] using
    tendsto_pow_const_div_const_pow_of_one_lt k one_lt_sqrt_two

private lemma rpow_half_div_two_pow (t : ℕ) :
    (2 : ℝ) ^ ((t : ℝ) / 2) / (2 : ℝ) ^ t = 1 / (2 : ℝ) ^ ((t : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  have hexp : (t : ℝ) / 2 - (t : ℝ) = -((t : ℝ) / 2) := by ring
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]

private lemma natCard_eq_toFinset_card {α : Type*} {s : Set α} (hs : s.Finite) :
    Nat.card s = hs.toFinset.card := by
  classical
  have : Fintype s := hs.fintype
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1; ext x; simp

/-! ### Theorem 2.12: asymptotic cardinality of `T_{2t}` and `𝒯_{4t}` -/

private lemma card_inertSeqSet_bounds {t : ℕ} (ht : 1 ≤ t) :
    2 ^ t ≤ Nat.card (inertSeqSet t) ∧
      Nat.card (inertSeqSet t) ≤ 2 ^ t + t * 2 ^ (t / 2) := by
  rw [thm_2_7_card_inertSeqSet ht, Finset.sum_range_succ, two_pow_mul_oddPart t]
  refine ⟨Nat.le_add_left _ _, ?_⟩
  have hsum_le :
      ∑ l ∈ Finset.range (t.factorization 2), 2 ^ (2 ^ l * oddPart t) ≤
        t.factorization 2 * 2 ^ (t / 2) := by
    calc ∑ l ∈ Finset.range (t.factorization 2), 2 ^ (2 ^ l * oddPart t)
        ≤ ∑ _l ∈ Finset.range (t.factorization 2), 2 ^ (t / 2) := by
          refine Finset.sum_le_sum fun l hl ↦ Nat.pow_le_pow_right (by decide) ?_
          have hl1 : l + 1 ≤ t.factorization 2 := Finset.mem_range.mp hl
          have h2le : 2 * (2 ^ l * oddPart t) ≤ t := by
            calc 2 * (2 ^ l * oddPart t)
                = 2 ^ (l + 1) * oddPart t := by rw [pow_succ']; ring
              _ ≤ 2 ^ t.factorization 2 * oddPart t :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl1)
              _ = t := two_pow_mul_oddPart t
          omega
      _ = t.factorization 2 * 2 ^ (t / 2) := by simp
  have hfac_le : t.factorization 2 ≤ t := by
    have h1 : t.factorization 2 < 2 ^ t.factorization 2 := Nat.lt_two_pow_self
    have h2 : 2 ^ t.factorization 2 ≤ 2 ^ t.factorization 2 * oddPart t :=
      Nat.le_mul_of_pos_right _ (oddPart_pos ht)
    rw [two_pow_mul_oddPart t] at h2; omega
  calc (∑ l ∈ Finset.range (t.factorization 2), 2 ^ (2 ^ l * oddPart t)) + 2 ^ t
      ≤ t.factorization 2 * 2 ^ (t / 2) + 2 ^ t := by gcongr
    _ ≤ t * 2 ^ (t / 2) + 2 ^ t := by gcongr
    _ = 2 ^ t + t * 2 ^ (t / 2) := add_comm _ _

/-- **Theorem 2.12** (`\label{2.11}`): `|T_{2t}| ~ 2^t` as `t → ∞`. -/
theorem thm_2_11_card_inertSeqSet_sim :
    AsymptoticSim (fun t ↦ (Nat.card (inertSeqSet t) : ℝ)) (fun t ↦ (2 : ℝ) ^ t) := by
  rw [asymptoticSim_iff]
  have hhi :
      Tendsto (fun t : ℕ ↦ 1 + (t : ℝ) * ((2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t)) atTop (𝓝 1) := by
    simpa only [pow_one, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_pow_mul_two_pow_half_div_two_pow 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hlow : (2 : ℝ) ^ t ≤ (Nat.card (inertSeqSet t) : ℝ) := by
      exact_mod_cast (card_inertSeqSet_bounds ht).1
    exact (one_le_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)).mpr hlow
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hup : (Nat.card (inertSeqSet t) : ℝ) ≤ (2 : ℝ) ^ t + (t : ℝ) * (2 : ℝ) ^ (t / 2) := by
      exact_mod_cast (card_inertSeqSet_bounds ht).2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    calc (Nat.card (inertSeqSet t) : ℝ) / (2 : ℝ) ^ t
        ≤ ((2 : ℝ) ^ t + (t : ℝ) * (2 : ℝ) ^ (t / 2)) / (2 : ℝ) ^ t := by gcongr
      _ = 1 + (t : ℝ) * ((2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t) := by field_simp [hpow_pos.ne']

/-- **Theorem 2.12** (`\label{2.11}`): `|𝒯_{4t}| ~ 2^t` as `t → ∞`. -/
theorem thm_2_11_card_inertWordSet_sim :
    AsymptoticSim (fun t ↦ (Nat.card (inertWordSet t) : ℝ)) (fun t ↦ (2 : ℝ) ^ t) := by
  rw [asymptoticSim_iff]
  refine (asymptoticSim_iff.mp thm_2_11_card_inertSeqSet_sim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [Nat.card_congr (inertWordEquivSeq ht)]

/-! ### Cumulative `4t`-bridges, splits, proper-divisor bounds, and error estimates -/

private lemma card_inertLe_four_mul_pred (P : ConjClasses PSL(2, ℤ) → Prop) (t : ℕ) :
    Nat.card {c ∈ inertClassesLe (4 * t) | P c} =
      ∑ n ∈ Finset.Icc 1 t, Nat.card {c ∈ inertClassesExact (4 * n) | P c} := by
  classical
  have hfin_le : ({c ∈ inertClassesLe (4 * t) | P c} : Set _).Finite :=
    (finite_inertClassesLe (4 * t)).subset fun _ h ↦ h.1
  have hfin_ex : ∀ n, ({c ∈ inertClassesExact (4 * n) | P c} : Set _).Finite := fun n ↦
    (finite_inertClassesExact (4 * n)).subset fun _ h ↦ h.1
  have hunion : {c ∈ inertClassesLe (4 * t) | P c} =
      ⋃ n ∈ Finset.Icc 1 t, {c ∈ inertClassesExact (4 * n) | P c} := by
    ext c
    simp only [Set.mem_ofPred_eq, mem_inertClassesLe_iff, Set.mem_iUnion, Finset.mem_Icc,
      mem_inertClassesExact_iff]
    constructor
    · rintro ⟨⟨hc, hle⟩, hP⟩
      obtain ⟨n, hn⟩ := four_dvd_conjWordLength_inert hc
      have h4 := (even_conjWordLength_of_isHyperbolicClass (mem_inertClasses_iff.mp hc).1).1
      exact ⟨n, ⟨by omega, by omega⟩, ⟨hc, hn⟩, hP⟩
    · rintro ⟨n, ⟨_, hnt⟩, ⟨hc, hlen⟩, hP⟩
      exact ⟨⟨hc, by omega⟩, hP⟩
  rw [natCard_eq_toFinset_card hfin_le]
  have hfin : hfin_le.toFinset = (Finset.Icc 1 t).biUnion fun n ↦ (hfin_ex n).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, hunion, Set.mem_iUnion, exists_prop]
  rw [hfin, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ (natCard_eq_toFinset_card (hfin_ex n)).symm
  · intro m _ n _ hmn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hm hn
    rw [Set.Finite.mem_toFinset] at hm hn
    have h1 := (mem_inertClassesExact_iff.mp hm.1).2
    have h2 := (mem_inertClassesExact_iff.mp hn.1).2
    omega

/-- Cumulative cardinality bridge: `|ℐ_{≤4t}| = ∑_{n=1}^t |ℐ_{4n}|` for all `t : ℕ`. -/
theorem card_inertClassesLe_four_mul (t : ℕ) :
    Nat.card (inertClassesLe (4 * t)) =
      ∑ n ∈ Finset.Icc 1 t, Nat.card (inertClassesExact (4 * n)) := by
  simpa only [Set.sep_true] using card_inertLe_four_mul_pred (fun _ ↦ True) t

/-- Cumulative non-primitive cardinality bridge: `|ℐ^{np}_{≤4t}| = ∑_{n=1}^t |ℐ^{np}_{4n}|`
for all `t : ℕ`. -/
theorem card_nonPrimInertClassesLe_four_mul (t : ℕ) :
    Nat.card (nonPrimInertClassesLe (4 * t)) =
      ∑ n ∈ Finset.Icc 1 t, Nat.card (nonPrimInertClassesExact (4 * n)) := by
  have hle : nonPrimInertClassesLe (4 * t) =
      {c ∈ inertClassesLe (4 * t) | ¬ IsPrimitiveHyperbolicClass c} := by
    ext c; simp [mem_nonPrimInertClassesLe_iff]
  have hex : ∀ n, nonPrimInertClassesExact (4 * n) =
      {c ∈ inertClassesExact (4 * n) | ¬ IsPrimitiveHyperbolicClass c} := fun n ↦ by
    ext c; simp [mem_nonPrimInertClassesExact_iff]
  rw [hle]
  simp_rw [hex]
  exact card_inertLe_four_mul_pred (fun c ↦ ¬ IsPrimitiveHyperbolicClass c) t

/-- Exact-length primitive/non-primitive cardinality split:
`|ℐ^p_k| + |ℐ^{np}_k| = |ℐ_k|`. -/
theorem card_primInertClassesExact_add_nonPrim (k : ℕ) :
    Nat.card (primInertClassesExact k) + Nat.card (nonPrimInertClassesExact k) =
      Nat.card (inertClassesExact k) :=
  card_prim_add_nonPrimInertClassesExact k

/-- Cumulative primitive/non-primitive cardinality split:
`|ℐ^p_{≤k}| + |ℐ^{np}_{≤k}| = |ℐ_{≤k}|`. -/
theorem card_primInertClassesLe_add_nonPrim (k : ℕ) :
    Nat.card (primInertClassesLe k) + Nat.card (nonPrimInertClassesLe k) =
      Nat.card (inertClassesLe k) := by
  classical
  rw [natCard_eq_toFinset_card (finite_primInertClassesLe k),
    natCard_eq_toFinset_card (finite_nonPrimInertClassesLe k),
    natCard_eq_toFinset_card (finite_inertClassesLe k)]
  have hunion : (finite_inertClassesLe k).toFinset =
      (finite_primInertClassesLe k).toFinset ∪ (finite_nonPrimInertClassesLe k).toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, inertClassesLe_eq_union, Set.mem_union]
  have hdisj : Disjoint (finite_primInertClassesLe k).toFinset
      (finite_nonPrimInertClassesLe k).toFinset := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp (disjoint_prim_nonPrimInertClassesLe k) h1 h2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Every proper divisor of `t ≥ 1` lies in `[1, ⌊t/2⌋]`. -/
theorem properDivisors_subset_Icc_half {t : ℕ} (ht : 1 ≤ t) :
    t.properDivisors ⊆ Finset.Icc 1 (t / 2) := by
  intro s hs
  rw [Nat.mem_properDivisors] at hs
  rcases hs with ⟨⟨q, hq⟩, hlt⟩
  have hs1 : 1 ≤ s := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ ht
  have hq2 : 2 ≤ q := by
    by_contra h
    have hq_le : q ≤ 1 := by omega
    interval_cases q <;> simp at hq <;> omega
  have h2s : 2 * s ≤ t := by nlinarith
  exact Finset.mem_Icc.mpr ⟨hs1, by omega⟩

/-- The number of proper divisors of `t ≥ 1` is at most `t / 2`. -/
theorem card_properDivisors_le_half {t : ℕ} (ht : 1 ≤ t) :
    t.properDivisors.card ≤ t / 2 := by
  calc t.properDivisors.card
      ≤ (Finset.Icc 1 (t / 2)).card := Finset.card_le_card (properDivisors_subset_Icc_half ht)
    _ = t / 2 := by simp

private lemma sum_properDivisors_le_quarter_mul {t : ℕ} (ht : 1 ≤ t) {f : ℕ → ℝ}
    (hf : ∀ s ∈ t.properDivisors, f s ≤ (2 : ℝ) ^ (t / 2) / 2) :
    ∑ s ∈ t.properDivisors, f s ≤ (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4 := by
  have hcard : (t.properDivisors.card : ℝ) ≤ (t : ℝ) / 2 := by
    have h1 : 2 * t.properDivisors.card ≤ t := by have := card_properDivisors_le_half ht; omega
    have h1r : (2 : ℝ) * (t.properDivisors.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1
    linarith
  calc ∑ s ∈ t.properDivisors, f s
      ≤ ∑ _s ∈ t.properDivisors, (2 : ℝ) ^ (t / 2) / 2 := Finset.sum_le_sum hf
    _ = (t.properDivisors.card : ℝ) * ((2 : ℝ) ^ (t / 2) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((t : ℝ) / 2) * ((2 : ℝ) ^ (t / 2) / 2) := by gcongr
    _ = (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4 := by ring

/-- Two-sided quantitative bounds on `|ℐ_{4t}|` (`1 ≤ t`) around `2^t / (2t)` with error at
most `(t / 4) * 2^{⌊t/2⌋}`. -/
theorem card_inertClassesExact_bounds_real {t : ℕ} (ht : 1 ≤ t) :
    (2 : ℝ) ^ t / (2 * (t : ℝ)) - (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4 ≤
        (Nat.card (inertClassesExact (4 * t)) : ℝ) ∧
      (Nat.card (inertClassesExact (4 * t)) : ℝ) ≤
        (2 : ℝ) ^ t / (2 * (t : ℝ)) + (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4 := by
  constructor
  · have hge := card_inertClassesExact_ge_real ht
    have hsplit : ((2 : ℝ) ^ t - ∑ k ∈ t.properDivisors, (2 : ℝ) ^ k) / (2 * (t : ℝ)) =
        (2 : ℝ) ^ t / (2 * (t : ℝ)) - ∑ k ∈ t.properDivisors, (2 : ℝ) ^ k / (2 * (t : ℝ)) := by
      rw [sub_div, Finset.sum_div]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have herr := sum_properDivisors_le_quarter_mul ht (f := fun k ↦ (2 : ℝ) ^ k / (2 * (t : ℝ)))
      fun k hk ↦ by
        have hk_icc := Finset.mem_Icc.mp (properDivisors_subset_Icc_half ht hk)
        calc (2 : ℝ) ^ k / (2 * (t : ℝ))
            ≤ (2 : ℝ) ^ (t / 2) / (2 * (t : ℝ)) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hk_icc.2) (by positivity)
          _ ≤ (2 : ℝ) ^ (t / 2) / 2 := by gcongr; linarith
    linarith
  · have hle := card_inertClassesExact_le_sum_divisors ht
    have hdiv : t.divisors = insert t t.properDivisors :=
      (Nat.insert_self_properDivisors (by omega : t ≠ 0)).symm
    have hnot : t ∉ t.properDivisors := by simp [Nat.mem_properDivisors]
    have hsum : ∑ m ∈ t.divisors, (2 : ℝ) ^ m / (2 * (m : ℝ)) =
        (2 : ℝ) ^ t / (2 * (t : ℝ)) + ∑ m ∈ t.properDivisors, (2 : ℝ) ^ m / (2 * (m : ℝ)) := by
      rw [hdiv, Finset.sum_insert hnot]
    have herr := sum_properDivisors_le_quarter_mul ht (f := fun m ↦ (2 : ℝ) ^ m / (2 * (m : ℝ)))
      fun m hm ↦ by
        have hm_icc := Finset.mem_Icc.mp (properDivisors_subset_Icc_half ht hm)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_icc.1
        calc (2 : ℝ) ^ m / (2 * (m : ℝ))
            ≤ (2 : ℝ) ^ (t / 2) / (2 * (m : ℝ)) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hm_icc.2) (by positivity)
          _ ≤ (2 : ℝ) ^ (t / 2) / 2 := by gcongr; linarith
    linarith

/-! ### Theorem 2.13: Stolz–Cesàro asymptotics for `|ℐ_{4t}|` and `|ℐ_{≤4t}|` -/

private lemma asymptoticSim_of_two_sided_err {f g err : ℕ → ℝ}
    (hg_pos : ∀ᶠ t : ℕ in atTop, 0 < g t)
    (herr_lim : Tendsto (fun t ↦ err t / g t) atTop (𝓝 0))
    (hbounds : ∀ᶠ t : ℕ in atTop, g t - err t ≤ f t ∧ f t ≤ g t + err t) :
    AsymptoticSim f g := by
  rw [asymptoticSim_iff]
  have hlo : Tendsto (fun t ↦ 1 - err t / g t) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub herr_lim
  have hhi : Tendsto (fun t ↦ 1 + err t / g t) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add herr_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hg_pos, hbounds] with t hgt0 hb
    calc 1 - err t / g t = (g t - err t) / g t := by field_simp [hgt0.ne']
      _ ≤ f t / g t := by gcongr; exact hb.1
  · filter_upwards [hg_pos, hbounds] with t hgt0 hb
    calc f t / g t ≤ (g t + err t) / g t := by gcongr; exact hb.2
      _ = 1 + err t / g t := by field_simp [hgt0.ne']

/-- **Theorem 2.13(1)** (`\label{2.12}`): `|ℐ_{4t}| ~ 2^{t-1} / t` as `t → ∞`. -/
theorem thm_2_12_1_card_inertClassesExact_sim :
    AsymptoticSim
      (fun t ↦ (Nat.card (inertClassesExact (4 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ (t - 1) / (t : ℝ)) := by
  have hmain_eq : ∀ {t : ℕ}, 1 ≤ t →
      (2 : ℝ) ^ t / (2 * (t : ℝ)) = (2 : ℝ) ^ (t - 1) / (t : ℝ) := fun {t} ht ↦ by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => arg 1; rw [ht1, pow_succ']
    field_simp [Nat.cast_ne_zero.mpr (by omega : t ≠ 0)]
  have hsim_main :
      AsymptoticSim
        (fun t ↦ (Nat.card (inertClassesExact (4 * t)) : ℝ))
        (fun t ↦ (2 : ℝ) ^ t / (2 * (t : ℝ))) := by
    refine asymptoticSim_of_two_sided_err
      (err := fun t ↦ (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht; positivity
    · have hlim : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) *
          ((t : ℝ) ^ 2 * ((2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_mul_two_pow_half_div_two_pow 2).const_mul (1 / 2 : ℝ)
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2t0 : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
      rw [show (4 : ℝ) = 2 * 2 by norm_num]
      field_simp [ht0, h2t0]
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact card_inertClassesExact_bounds_real ht
  rw [asymptoticSim_iff]
  refine (asymptoticSim_iff.mp hsim_main).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [hmain_eq ht]

/-- Stolz–Cesàro asymptotic for the harmonic-weighted powers of `2`:
`∑_{n=1}^t 2^n / (2n) ~ 2^t / (t + 1)` as `t → ∞`. -/
theorem stolz_cesaro_inert_sum_sim :
    AsymptoticSim
      (fun t ↦ ∑ n ∈ Finset.Icc 1 t, (2 : ℝ) ^ n / (2 * (n : ℝ)))
      (fun t ↦ (2 : ℝ) ^ t / ((t : ℝ) + 1)) := by
  rw [asymptoticSim_iff]
  let a : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 (n + 1), (2 : ℝ) ^ k / (2 * (k : ℝ))
  let b : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2)
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by positivity
  have hb_diff : ∀ n : ℕ,
      b (n + 1) - b n = (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) :=
    fun n ↦ by
      dsimp only [b]; push_cast
      rw [pow_succ _ (n + 1)]
      field_simp [(by positivity : (n : ℝ) + 2 ≠ 0), (by positivity : (n : ℝ) + 3 ≠ 0)]
      ring
  have hb_mono : StrictMono b := strictMono_nat_of_lt_succ fun n ↦ by
    rw [← sub_pos, hb_diff n]; positivity
  have hb_inv_zero : Tendsto (fun n : ℕ ↦ (b n)⁻¹) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-((n : ℤ))) * 1) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
      have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h1.const_mul (1 / 2 : ℝ)).add h2
    refine hlin.congr fun n ↦ ?_
    dsimp only [b]
    rw [inv_div, pow_succ _ n, zpow_neg, zpow_natCast, one_div, mul_one]
    field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]
  have hb_top : Tendsto b atTop atTop := by
    rw [tendsto_atTop]; intro C
    set ε : ℝ := 1 / max C 1
    have hε : 0 < ε := by positivity
    filter_upwards [hb_inv_zero.eventually_lt_const hε] with n hn
    have hinv : (b n)⁻¹ < (max C 1)⁻¹ := by simpa [ε, one_div] using hn
    exact (le_max_left C 1).trans ((inv_lt_inv₀ (hb_pos n) (by positivity)).mp hinv).le
  have ha_diff : ∀ n : ℕ, a (n + 1) - a n = (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 2) := fun n ↦ by
    dsimp only [a]
    have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp : n + 2 ∉ Finset.Icc 1 (n + 1)), add_sub_cancel_right]
    push_cast; rw [pow_succ _ (n + 1)]
    field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]
  have hratio_lim : Tendsto (fun n ↦ (b (n + 1) - b n)⁻¹ • (a (n + 1) - a n)) atTop (𝓝 1) := by
    have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv_nat.const_mul 2)
    refine h1.congr fun n ↦ ?_
    rw [smul_eq_mul, ha_diff n, hb_diff n]
    field_simp [(by positivity : (2 : ℝ) ^ (n + 1) ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0),
      (by positivity : (n : ℝ) + 2 ≠ 0), (by positivity : (n : ℝ) + 3 ≠ 0)]
    ring
  have hsc := Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hratio_lim
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hsc.congr fun n ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]
  dsimp only [a, b]; push_cast; ring

private lemma sum_Icc_bounds_of_bounds {t : ℕ} {f g : ℕ → ℝ} {E : ℝ}
    (h : ∀ n ∈ Finset.Icc 1 t, g n - E ≤ f n ∧ f n ≤ g n + E) :
    ∑ n ∈ Finset.Icc 1 t, g n - (t : ℝ) * E ≤ ∑ n ∈ Finset.Icc 1 t, f n ∧
      ∑ n ∈ Finset.Icc 1 t, f n ≤ ∑ n ∈ Finset.Icc 1 t, g n + (t : ℝ) * E := by
  have hcard : ((Finset.Icc 1 t).card : ℝ) = (t : ℝ) := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  constructor
  · have hle : ∑ n ∈ Finset.Icc 1 t, (g n - E) ≤ ∑ n ∈ Finset.Icc 1 t, f n :=
      Finset.sum_le_sum fun n hn ↦ (h n hn).1
    rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hle
  · have hle : ∑ n ∈ Finset.Icc 1 t, f n ≤ ∑ n ∈ Finset.Icc 1 t, (g n + E) :=
      Finset.sum_le_sum fun n hn ↦ (h n hn).2
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hle

/-- **Theorem 2.13(2)** (`\label{2.12}`): `|ℐ_{≤4t}| ~ 2^t / (t + 1)` as `t → ∞`. -/
theorem thm_2_12_2_card_inertClassesLe_sim :
    AsymptoticSim
      (fun t ↦ (Nat.card (inertClassesLe (4 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ t / ((t : ℝ) + 1)) := by
  let S : ℕ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 t, (2 : ℝ) ^ n / (2 * (n : ℝ))
  have hS_pos : ∀ {t : ℕ}, 1 ≤ t → (2 : ℝ) ^ t / (2 * (t : ℝ)) ≤ S t := fun {t} ht ↦ by
    dsimp only [S]
    exact Finset.single_le_sum (s := Finset.Icc 1 t)
      (f := fun n : ℕ ↦ (2 : ℝ) ^ n / (2 * (n : ℝ)))
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
  have hsim_S : AsymptoticSim (fun t ↦ (Nat.card (inertClassesLe (4 * t)) : ℝ)) S := by
    refine asymptoticSim_of_two_sided_err
      (err := fun t ↦ (t : ℝ) ^ 2 * (2 : ℝ) ^ (t / 2) / 4) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact lt_of_lt_of_le (by positivity) (hS_pos ht)
    · have hhi : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) *
          ((t : ℝ) ^ 3 * ((2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_mul_two_pow_half_div_two_pow 3).const_mul (1 / 2 : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun t : ℕ ↦ ?_) ?_ hhi
      · have hS0 : 0 ≤ S t := Finset.sum_nonneg fun _ _ ↦ by positivity
        positivity
      · filter_upwards [eventually_ge_atTop 1] with t ht
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2t0 : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
        calc ((t : ℝ) ^ 2 * (2 : ℝ) ^ (t / 2) / 4) / S t
            ≤ ((t : ℝ) ^ 2 * (2 : ℝ) ^ (t / 2) / 4) / ((2 : ℝ) ^ t / (2 * (t : ℝ))) := by
              gcongr; exact hS_pos ht
          _ = (1 / 2 : ℝ) * ((t : ℝ) ^ 3 * ((2 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t)) := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num]; field_simp [ht0, h2t0]
    · filter_upwards [eventually_ge_atTop 1] with t _
      have hcard_eq : (Nat.card (inertClassesLe (4 * t)) : ℝ) =
          ∑ n ∈ Finset.Icc 1 t, (Nat.card (inertClassesExact (4 * n)) : ℝ) := by
        rw [card_inertClassesLe_four_mul, Nat.cast_sum]
      have hb := sum_Icc_bounds_of_bounds (t := t)
        (f := fun n ↦ (Nat.card (inertClassesExact (4 * n)) : ℝ))
        (g := fun n ↦ (2 : ℝ) ^ n / (2 * (n : ℝ)))
        (E := (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4) fun n hn ↦ by
          have hnt : n ≤ t := (Finset.mem_Icc.mp hn).2
          have hb_n := card_inertClassesExact_bounds_real (Finset.mem_Icc.mp hn).1
          have herr_n : (n : ℝ) * (2 : ℝ) ^ (n / 2) / 4 ≤ (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4 :=
            div_le_div_of_nonneg_right
              (mul_le_mul (Nat.cast_le.mpr hnt) (pow_le_pow_right₀ (by norm_num) (by omega))
                (by positivity) (by positivity))
              (by norm_num)
          exact ⟨by linarith [hb_n.1], by linarith [hb_n.2]⟩
      rw [← hcard_eq] at hb
      have hmul : (t : ℝ) * ((t : ℝ) * (2 : ℝ) ^ (t / 2) / 4) =
          (t : ℝ) ^ 2 * (2 : ℝ) ^ (t / 2) / 4 := by ring
      dsimp only [S]; rw [← hmul]; exact hb
  refine hsim_S.trans stolz_cesaro_inert_sum_sim ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (hS_pos ht))

/-! ### Lemma 2.14 and Theorem 2.15: non-primitive upper bounds and primitive dominance -/

private lemma two_pow_half_le_rpow_half (t : ℕ) :
    (2 : ℝ) ^ (t / 2) ≤ (2 : ℝ) ^ ((t : ℝ) / 2) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have h2r : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.mul_div_le t 2
  linarith

/-- **Lemma 2.14(1)** (`\label{2.13}`): for all `t : ℕ`,
`|ℐ^{np}_{4t}| ≤ (t / 4) * 2^{t/2}`. -/
theorem lemma_2_13_1 (t : ℕ) :
    (Nat.card (nonPrimInertClassesExact (4 * t)) : ℝ) ≤
      (t : ℝ) / 4 * (2 : ℝ) ^ ((t : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hempty : nonPrimInertClassesExact (4 * 0) = ∅ := by
      ext c
      simp only [mem_nonPrimInertClassesExact_iff, mul_zero, inertClassesExact_zero,
        Set.mem_empty_iff_false, false_and]
    rw [hempty, Nat.card_eq_fintype_card]; simp
  · rw [card_nonPrimInertClassesExact ht, Nat.cast_sum]
    have herr := sum_properDivisors_le_quarter_mul ht
      (f := fun s ↦ (Nat.card (primInertClassesExact (4 * s)) : ℝ)) fun s hs ↦ by
        have hs_icc := Finset.mem_Icc.mp (properDivisors_subset_Icc_half ht hs)
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_icc.1
        calc (Nat.card (primInertClassesExact (4 * s)) : ℝ)
            ≤ (2 : ℝ) ^ s / (2 * (s : ℝ)) := card_primInertClassesExact_le_real hs_icc.1
          _ ≤ (2 : ℝ) ^ (t / 2) / (2 * (s : ℝ)) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hs_icc.2) (by positivity)
          _ ≤ (2 : ℝ) ^ (t / 2) / 2 := by gcongr; linarith
    calc ∑ s ∈ t.properDivisors, (Nat.card (primInertClassesExact (4 * s)) : ℝ)
        ≤ (t : ℝ) * (2 : ℝ) ^ (t / 2) / 4 := herr
      _ = (t : ℝ) / 4 * (2 : ℝ) ^ (t / 2) := by ring
      _ ≤ (t : ℝ) / 4 * (2 : ℝ) ^ ((t : ℝ) / 2) := by gcongr; exact two_pow_half_le_rpow_half t

/-- **Lemma 2.14(2)** (`\label{2.13}`): for all `t : ℕ`,
`|ℐ^{np}_{≤4t}| ≤ (t^2 / 4) * 2^{t/2}`. -/
theorem lemma_2_13_2 (t : ℕ) :
    (Nat.card (nonPrimInertClassesLe (4 * t)) : ℝ) ≤
      (t : ℝ) ^ 2 / 4 * (2 : ℝ) ^ ((t : ℝ) / 2) := by
  rw [card_nonPrimInertClassesLe_four_mul, Nat.cast_sum]
  calc ∑ n ∈ Finset.Icc 1 t, (Nat.card (nonPrimInertClassesExact (4 * n)) : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 t, (n : ℝ) / 4 * (2 : ℝ) ^ ((n : ℝ) / 2) :=
        Finset.sum_le_sum fun n _ ↦ lemma_2_13_1 n
    _ ≤ ∑ _n ∈ Finset.Icc 1 t, (t : ℝ) / 4 * (2 : ℝ) ^ ((t : ℝ) / 2) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnt : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    _ = ((Finset.Icc 1 t).card : ℝ) * ((t : ℝ) / 4 * (2 : ℝ) ^ ((t : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (t : ℝ) ^ 2 / 4 * (2 : ℝ) ^ ((t : ℝ) / 2) := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel]; ring

private lemma eventually_half_le_of_asymptoticSim {f g : ℕ → ℝ}
    (hsim : AsymptoticSim f g) (hg : ∀ᶠ t : ℕ in atTop, 0 < g t) :
    ∀ᶠ t : ℕ in atTop, (1 / 2 : ℝ) * g t ≤ f t := by
  have hgt := (asymptoticSim_iff.mp hsim).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hg, hgt] with t hgt0 hratio
  exact ((lt_div_iff₀ hgt0).mp hratio).le

private lemma asymptoticSim_sub_of_nonPrim {p np a g : ℕ → ℝ}
    (hsplit : ∀ t : ℕ, p t + np t = a t)
    (ha_sim : AsymptoticSim a g) (hg_pos : ∀ᶠ t : ℕ in atTop, 0 < g t)
    (hnp_nn : ∀ t : ℕ, 0 ≤ np t)
    (hratio : Tendsto (fun t : ℕ ↦ np t / ((1 / 2 : ℝ) * g t)) atTop (𝓝 0)) :
    AsymptoticSim p a := by
  rw [asymptoticSim_iff]
  have hlow := eventually_half_le_of_asymptoticSim ha_sim hg_pos
  have hnp_ratio : Tendsto (fun t : ℕ ↦ np t / a t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hratio
    · filter_upwards [hg_pos, hlow] with t hgt0 hlt
      exact div_nonneg (hnp_nn t) (lt_of_lt_of_le (by positivity) hlt).le
    · filter_upwards [hg_pos, hlow] with t hgt0 hlt
      gcongr; exact hnp_nn t
  have hlim : Tendsto (fun t : ℕ ↦ 1 - np t / a t) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnp_ratio
  refine hlim.congr' ?_
  filter_upwards [hg_pos, hlow] with t hgt0 hlt
  have ha_pos : 0 < a t := lt_of_lt_of_le (by positivity) hlt
  field_simp [ha_pos.ne']
  linarith [hsplit t]

/-- **Theorem 2.15(1)** (`\label{2.14}`): `|ℐ^p_{4t}| ~ |ℐ_{4t}|` as `t → ∞`. -/
theorem thm_2_14_1 :
    AsymptoticSim
      (fun t ↦ (Nat.card (primInertClassesExact (4 * t)) : ℝ))
      (fun t ↦ (Nat.card (inertClassesExact (4 * t)) : ℝ)) := by
  have hmain_pos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < (2 : ℝ) ^ (t - 1) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with t ht; positivity
  refine asymptoticSim_sub_of_nonPrim
    (np := fun t ↦ (Nat.card (nonPrimInertClassesExact (4 * t)) : ℝ))
    (fun t ↦ by exact_mod_cast card_primInertClassesExact_add_nonPrim (4 * t))
    thm_2_12_1_card_inertClassesExact_sim hmain_pos (fun _ ↦ by positivity) ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_pow_div_rpow_half 2)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h2sub : (2 : ℝ) ^ (t - 1) = (2 : ℝ) ^ t / 2 := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_rhs => rw [ht1, pow_succ']
    ring
  calc (Nat.card (nonPrimInertClassesExact (4 * t)) : ℝ) /
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ (t - 1) / (t : ℝ)))
      ≤ ((t : ℝ) / 4 * (2 : ℝ) ^ ((t : ℝ) / 2)) /
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ (t - 1) / (t : ℝ))) := by gcongr; exact lemma_2_13_1 t
    _ = (t : ℝ) ^ 2 * ((2 : ℝ) ^ ((t : ℝ) / 2) / (2 : ℝ) ^ t) := by
        rw [h2sub]
        have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2t0 : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
        field_simp [ht0, h2t0]; ring
    _ = (t : ℝ) ^ 2 / (2 : ℝ) ^ ((t : ℝ) / 2) := by
        rw [rpow_half_div_two_pow, mul_one_div]

/-- **Theorem 2.15(1)** (`\label{2.14}`): `|ℐ^p_{4t}| ~ 2^{t-1} / t` as `t → ∞`. -/
theorem thm_2_14_1_explicit :
    AsymptoticSim
      (fun t ↦ (Nat.card (primInertClassesExact (4 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ (t - 1) / (t : ℝ)) := by
  have hmain_pos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < (2 : ℝ) ^ (t - 1) / (t : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with t ht; positivity
  have hlow := eventually_half_le_of_asymptoticSim thm_2_12_1_card_inertClassesExact_sim hmain_pos
  refine thm_2_14_1.trans thm_2_12_1_card_inertClassesExact_sim ?_
  filter_upwards [eventually_ge_atTop 1, hlow] with t ht hlt
  exact ne_of_gt (lt_of_lt_of_le (by positivity) hlt)

/-- **Theorem 2.15(2)** (`\label{2.14}`): `|ℐ^p_{≤4t}| ~ |ℐ_{≤4t}|` as `t → ∞`. -/
theorem thm_2_14_2 :
    AsymptoticSim
      (fun t ↦ (Nat.card (primInertClassesLe (4 * t)) : ℝ))
      (fun t ↦ (Nat.card (inertClassesLe (4 * t)) : ℝ)) := by
  have hmain_pos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < (2 : ℝ) ^ t / ((t : ℝ) + 1) :=
    Eventually.of_forall fun t ↦ by positivity
  refine asymptoticSim_sub_of_nonPrim
    (np := fun t ↦ (Nat.card (nonPrimInertClassesLe (4 * t)) : ℝ))
    (fun t ↦ by exact_mod_cast card_primInertClassesLe_add_nonPrim (4 * t))
    thm_2_12_2_card_inertClassesLe_sim hmain_pos (fun _ ↦ by positivity) ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_pow_div_rpow_half 3)
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht1 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  calc (Nat.card (nonPrimInertClassesLe (4 * t)) : ℝ) /
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ t / ((t : ℝ) + 1)))
      ≤ ((t : ℝ) ^ 2 / 4 * (2 : ℝ) ^ ((t : ℝ) / 2)) /
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ t / ((t : ℝ) + 1))) := by gcongr; exact lemma_2_13_2 t
    _ = ((t : ℝ) ^ 2 * ((t : ℝ) + 1) / 2) * ((2 : ℝ) ^ ((t : ℝ) / 2) / (2 : ℝ) ^ t) := by
        have h2t0 : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
        field_simp [h2t0]; ring
    _ = ((t : ℝ) ^ 2 * ((t : ℝ) + 1) / 2) / (2 : ℝ) ^ ((t : ℝ) / 2) := by
        rw [rpow_half_div_two_pow, mul_one_div]
    _ ≤ ((t : ℝ) ^ 2 * (2 * (t : ℝ)) / 2) / (2 : ℝ) ^ ((t : ℝ) / 2) := by gcongr
    _ = (t : ℝ) ^ 3 / (2 : ℝ) ^ ((t : ℝ) / 2) := by ring

/-- **Theorem 2.15(2)** (`\label{2.14}`): `|ℐ^p_{≤4t}| ~ 2^t / (t + 1)` as `t → ∞`. -/
theorem thm_2_14_2_explicit :
    AsymptoticSim
      (fun t ↦ (Nat.card (primInertClassesLe (4 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ t / ((t : ℝ) + 1)) := by
  have hmain_pos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < (2 : ℝ) ^ t / ((t : ℝ) + 1) :=
    Eventually.of_forall fun t ↦ by positivity
  have hlow := eventually_half_le_of_asymptoticSim thm_2_12_2_card_inertClassesLe_sim hmain_pos
  refine thm_2_14_2.trans thm_2_12_2_card_inertClassesLe_sim ?_
  filter_upwards [hlow] with t hlt
  exact ne_of_gt (lt_of_lt_of_le (by positivity) hlt)

/-! ### Theorem 1.1: asymptotics of `|ℐ_{≤2t}|` and `|ℐ^p_{≤2t}|` -/

/-- Because every inert class has word length divisible by `4`,
`inertClassesLe (2 * t) = inertClassesLe (4 * (t / 2))`. -/
theorem inertClassesLe_two_mul_eq (t : ℕ) :
    inertClassesLe (2 * t) = inertClassesLe (4 * (t / 2)) := by
  ext c
  simp only [mem_inertClassesLe_iff]
  constructor
  · rintro ⟨hc, hle⟩
    obtain ⟨n, hn⟩ := four_dvd_conjWordLength_inert hc
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, hle⟩
    exact ⟨hc, by omega⟩

/-- Because every inert class has word length divisible by `4`,
`primInertClassesLe (2 * t) = primInertClassesLe (4 * (t / 2))`. -/
theorem primInertClassesLe_two_mul_eq (t : ℕ) :
    primInertClassesLe (2 * t) = primInertClassesLe (4 * (t / 2)) := by
  ext c
  simp only [mem_primInertClassesLe_iff, inertClassesLe_two_mul_eq]

private lemma tendsto_div_two_atTop : Tendsto (fun t : ℕ ↦ t / 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩

/-- **Theorem 1.1(1)** (`\label{inert}`): `|ℐ_{≤2t}| ~ 2^{⌊t/2⌋} / (⌊t/2⌋ + 1)` as `t → ∞`. -/
theorem thm_1_1_1_inert_main :
    AsymptoticSim
      (fun t ↦ (Nat.card (inertClassesLe (2 * t)) : ℝ))
      (fun t ↦ (2 : ℝ) ^ (t / 2) / ((t / 2 : ℕ) + 1 : ℝ)) := by
  rw [asymptoticSim_iff]
  have hcomp := (asymptoticSim_iff.mp thm_2_12_2_card_inertClassesLe_sim).comp
    tendsto_div_two_atTop
  refine hcomp.congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [inertClassesLe_two_mul_eq t]

/-- **Theorem 1.1(2)** (`\label{inert}`): `|ℐ^p_{≤2t}| ~ |ℐ_{≤2t}|` as `t → ∞`. -/
theorem thm_1_1_2_inert_main :
    AsymptoticSim
      (fun t ↦ (Nat.card (primInertClassesLe (2 * t)) : ℝ))
      (fun t ↦ (Nat.card (inertClassesLe (2 * t)) : ℝ)) := by
  rw [asymptoticSim_iff]
  have hcomp := (asymptoticSim_iff.mp thm_2_14_2).comp tendsto_div_two_atTop
  refine hcomp.congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  rw [primInertClassesLe_two_mul_eq t, inertClassesLe_two_mul_eq t]

end Papers.arxiv_2602_19176
