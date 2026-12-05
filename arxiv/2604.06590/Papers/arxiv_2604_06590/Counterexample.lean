module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritish Kamath, Ravi Kumar, Pasin
   Manurangsi, "When Majority Fails: Tight Bounds for Correlation Distillation Conjectures",
   arXiv:2604.06590, https://arxiv.org/abs/2604.06590. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06590.Binomial
import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Correlation Distillation Conjectures (`arXiv:2604.06590`, Section 4.2)

This module establishes the properties of Gopi's counterexample `g_n`, the exact gap formula
(`thm:counterexample-formula`, `main.tex:394-401`), the main counterexample theorem
(`thm:main-counterexample`, `main.tex:292-299`), and the negative background corollaries
(`thm:gopi-negative`, `thm:ix-negative`, and refutations of the original `MLS` and `NICD-E`
conjectures).

## Main results

* `Papers.arxiv_2604_06590.gopiCounterexample_isUnbiased`,
  `Papers.arxiv_2604_06590.gopiCounterexample_isPTF_one`: `g_n` is an unbiased LTF for odd
  `n ≥ 5`.
* `Papers.arxiv_2604_06590.counterexample_gap_formula`: Theorem `thm:counterexample-formula`.
* `Papers.arxiv_2604_06590.main_counterexample`: Theorem `thm:main-counterexample`.
* `Papers.arxiv_2604_06590.gopi_negative`, `Papers.arxiv_2604_06590.ivanisvili_xie_negative`,
  `Papers.arxiv_2604_06590.not_mlsConjecture`, `Papers.arxiv_2604_06590.not_nicdeConjecture`.
-/

public section

namespace Papers.arxiv_2604_06590

open Cslib Cslib.BitString Finset
open scoped BigOperators

private theorem bitString_add_self {n : ℕ} (x : BitString n) : x + x = 0 := by
  funext i
  change (x i ^^ x i) = false
  cases x i <;> rfl

/-! ### Properties of Gopi's counterexample `g_n` -/

/-- The Hamming weight of `boundaryPoint n` is `n / 2` for every odd `n`. -/
theorem weight_boundaryPoint {n : ℕ} (hn : Odd n) :
    weight (boundaryPoint n) = n / 2 := by
  obtain ⟨h, rfl⟩ := hn
  have hdiv : (2 * h + 1) / 2 = h := by omega
  rw [weight, hdiv]
  refine (card_bij (fun i _ ↦ i.val - (h + 1)) ?_ ?_ ?_).trans (card_range h)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, boundaryPoint_apply, hdiv, decide_eq_true_eq] at hi
    exact mem_range.2 (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [mem_filter, mem_univ, true_and, boundaryPoint_apply, hdiv, decide_eq_true_eq]
      at hi₁ hi₂
    exact Fin.ext (by omega)
  · intro k hk
    rw [mem_range] at hk
    refine ⟨⟨k + (h + 1), by omega⟩, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, boundaryPoint_apply, hdiv, decide_eq_true_eq]
    omega

/-- For odd `n`, `majority n (boundaryPoint n) = false` (sign `+1`). -/
theorem majority_boundaryPoint {n : ℕ} (hn : Odd n) :
    majority n (boundaryPoint n) = false := by
  rw [Bool.eq_false_iff, ne_eq, majority_eq_true_iff, weight_boundaryPoint hn]
  obtain ⟨h, rfl⟩ := hn
  omega

/-- For odd `n`, `majority n (!boundaryPoint n) = true` (sign `-1`). -/
theorem majority_not_boundaryPoint {n : ℕ} (hn : Odd n) :
    majority n (fun i ↦ !(boundaryPoint n i)) = true := by
  rw [majority_not_odd hn, majority_boundaryPoint hn]
  rfl

/-- For odd `n`, `boundaryPoint n` differs from its antipode. -/
theorem boundaryPoint_ne_not {n : ℕ} (hn : Odd n) :
    boundaryPoint n ≠ fun i ↦ !(boundaryPoint n i) := by
  obtain ⟨h, rfl⟩ := hn
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  simp [boundaryPoint_apply] at h0

/-- For odd `n`, `gopiCounterexample n` is self-dual (odd). -/
theorem gopiCounterexample_not {n : ℕ} (hn : Odd n) (x : BitString n) :
    gopiCounterexample n (fun i ↦ !x i) = !gopiCounterexample n x := by
  have hiff :
      ((fun i ↦ !x i) = boundaryPoint n ∨ (fun i ↦ !x i) = (fun i ↦ !boundaryPoint n i)) ↔
        (x = boundaryPoint n ∨ x = (fun i ↦ !boundaryPoint n i)) := by
    constructor
    · rintro (h | h)
      · right; funext i; have := congrFun h i
        cases hxi : x i <;> cases hbi : boundaryPoint n i <;> simp_all
      · left; funext i; have := congrFun h i
        cases hxi : x i <;> cases hbi : boundaryPoint n i <;> simp_all
    · rintro (h | h)
      · right; funext i; simp [h]
      · left; funext i; simp [h]
  rw [gopiCounterexample_apply, gopiCounterexample_apply, if_congr hiff rfl rfl,
    majority_not_odd hn]
  split_ifs <;> simp

/-- For every odd `n`, `gopiCounterexample n` is unbiased (`main.tex:253`). -/
theorem gopiCounterexample_isUnbiased {n : ℕ} (hn : Odd n) :
    IsUnbiased (gopiCounterexample n) :=
  isUnbiased_of_selfDual (gopiCounterexample_not hn)

/-- Explicit homogeneous linear form realizing `gopiCounterexample n` as an LTF for odd `n ≥ 5`:
weight `a = n - 4` on `A = {0, ..., h}` and `b = n - 2` on `B = {h + 1, ..., n - 1}`. -/
theorem gopiCounterexample_ltf_linearForm {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) (x : BitString n) :
    0 < signVal (gopiCounterexample n x) *
      ∑ i : Fin n, (if i.val ≤ n / 2 then (n - 4 : ℝ) else (n - 2 : ℝ)) * signVal (x i) := by
  obtain ⟨h, rfl⟩ := hn
  have hh : 2 ≤ h := by omega
  have hdiv : (2 * h + 1) / 2 = h := by omega
  let wA : ℕ := #{i : Fin (2 * h + 1) | i.val ≤ h ∧ x i = true}
  let wB : ℕ := #{i : Fin (2 * h + 1) | h < i.val ∧ x i = true}
  let Aset : Finset (Fin (2 * h + 1)) := univ.filter fun i ↦ i.val ≤ h
  let Bset : Finset (Fin (2 * h + 1)) := univ.filter fun i ↦ h < i.val
  have hAcard : Aset.card = h + 1 := by
    refine (card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (card_range (h + 1))
    · intro i hi
      simp only [Aset, mem_filter, mem_univ, true_and] at hi
      exact mem_range.2 (by omega)
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro k hk; rw [mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp only [Aset, mem_filter, mem_univ, true_and]; omega, rfl⟩
  have hBcard : Bset.card = h := by
    have hcomp : Bset = univ.filter fun i : Fin (2 * h + 1) ↦ ¬ (i.val ≤ h) := by
      ext i; simp [Bset]
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h + 1))))
      (fun i ↦ i.val ≤ h)
    simp only [card_univ, Fintype.card_fin] at hadd
    rw [hcomp]
    have hA' : #{i : Fin (2 * h + 1) | i.val ≤ h} = h + 1 := hAcard
    omega
  have hwA_le : wA ≤ h + 1 := by
    calc wA ≤ Aset.card := card_le_card fun i hi ↦ by
          simp only [Aset, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
      _ = h + 1 := hAcard
  have hwB_le : wB ≤ h := by
    calc wB ≤ Bset.card := card_le_card fun i hi ↦ by
          simp only [Bset, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
      _ = h := hBcard
  have hw_eq : weight x = wA + wB := by
    rw [weight]
    have hdisj : Disjoint (univ.filter fun i : Fin (2 * h + 1) ↦ i.val ≤ h ∧ x i = true)
        (univ.filter fun i : Fin (2 * h + 1) ↦ h < i.val ∧ x i = true) := by
      rw [disjoint_filter]
      intro i _ h1 h2; omega
    rw [← card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hx; rcases le_or_gt i.val h with hle | hgt
      · exact Or.inl ⟨hle, hx⟩
      · exact Or.inr ⟨hgt, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  have hsumA : ∑ i ∈ Aset, signVal (x i) = (h + 1 : ℝ) - 2 * (wA : ℝ) := by
    have hs : ∑ i ∈ Aset, signVal (x i) =
        ∑ i ∈ Aset, (1 - 2 * (if x i = true then (1 : ℝ) else 0)) :=
      sum_congr rfl fun i _ ↦ by cases x i <;> norm_num
    rw [hs, sum_sub_distrib, sum_const, hAcard, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole,
      filter_filter]
    change ((h + 1 : ℕ) : ℝ) - 2 * (wA : ℝ) = (h + 1 : ℝ) - 2 * (wA : ℝ)
    push_cast
    ring
  have hsumB : ∑ i ∈ Bset, signVal (x i) = (h : ℝ) - 2 * (wB : ℝ) := by
    have hs : ∑ i ∈ Bset, signVal (x i) =
        ∑ i ∈ Bset, (1 - 2 * (if x i = true then (1 : ℝ) else 0)) :=
      sum_congr rfl fun i _ ↦ by cases x i <;> norm_num
    rw [hs, sum_sub_distrib, sum_const, hBcard, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole,
      filter_filter]
  have hL :
      ∑ i : Fin (2 * h + 1),
        (if i.val ≤ (2 * h + 1) / 2 then ((2 * h + 1 : ℕ) - 4 : ℝ) else ((2 * h + 1 : ℕ) - 2 : ℝ)) *
          signVal (x i) =
        (2 * (h : ℝ) - 3) * ((h + 1 : ℝ) - 2 * (wA : ℝ)) +
          (2 * (h : ℝ) - 1) * ((h : ℝ) - 2 * (wB : ℝ)) := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (2 * h + 1))))
      (p := fun i ↦ i.val ≤ h)
      (f := fun i ↦ (if i.val ≤ h then (2 * (h : ℝ) - 3) else (2 * (h : ℝ) - 1)) * signVal (x i))
    have hcastA : ((2 * h + 1 : ℕ) : ℝ) - 4 = 2 * (h : ℝ) - 3 := by push_cast; ring
    have hcastB : ((2 * h + 1 : ℕ) : ℝ) - 2 = 2 * (h : ℝ) - 1 := by push_cast; ring
    simp_rw [hdiv, hcastA, hcastB]
    rw [← hsplit]
    have h1 :
        ∑ i ∈ univ.filter (fun i : Fin (2 * h + 1) ↦ i.val ≤ h),
          (if i.val ≤ h then 2 * (h : ℝ) - 3 else 2 * (h : ℝ) - 1) * signVal (x i) =
            (2 * (h : ℝ) - 3) * ∑ i ∈ Aset, signVal (x i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi ↦ by rw [ite_eq_left (mem_filter.1 hi).2]
    have h2 :
        ∑ i ∈ univ.filter (fun i : Fin (2 * h + 1) ↦ ¬ i.val ≤ h),
          (if i.val ≤ h then 2 * (h : ℝ) - 3 else 2 * (h : ℝ) - 1) * signVal (x i) =
            (2 * (h : ℝ) - 1) * ∑ i ∈ Bset, signVal (x i) := by
      rw [mul_sum]
      refine sum_congr (by ext i; simp [Bset]) fun i hi ↦ ?_
      rw [ite_eq_right (not_le.2 (mem_filter.1 hi).2)]
    rw [h1, h2, hsumA, hsumB]
  rw [hL]
  have he_iff : x = boundaryPoint (2 * h + 1) ↔ wA = 0 ∧ wB = h := by
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro i _; simp only [boundaryPoint_apply, hdiv, decide_eq_true_eq]; omega
      · have : (univ.filter fun i : Fin (2 * h + 1) ↦
            h < i.val ∧ boundaryPoint (2 * h + 1) i = true) = Bset := by
          ext i; simp only [Bset, mem_filter, mem_univ, true_and, boundaryPoint_apply, hdiv,
            decide_eq_true_eq, and_self]
        change (univ.filter fun i : Fin (2 * h + 1) ↦
            h < i.val ∧ boundaryPoint (2 * h + 1) i = true).card = h
        rw [this, hBcard]
    · rintro ⟨hwA0, hwBh⟩
      funext i
      rw [boundaryPoint_apply, hdiv]
      rcases le_or_gt i.val h with hle | hgt
      · have : ¬ h < i.val := by omega
        rw [decide_eq_false this]
        by_contra hx
        have hmem : i ∈ univ.filter fun j : Fin (2 * h + 1) ↦ j.val ≤ h ∧ x j = true :=
          mem_filter.2 ⟨mem_univ _, hle, by simpa using hx⟩
        have hpos : 0 < wA := card_pos.2 ⟨i, hmem⟩
        omega
      · rw [decide_eq_true hgt]
        have hsub : (univ.filter fun j : Fin (2 * h + 1) ↦ h < j.val ∧ x j = true) ⊆ Bset :=
          fun j hj ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [hBcard]; exact hwBh.ge)
        have hiB : i ∈ Bset := mem_filter.2 ⟨mem_univ _, hgt⟩
        rw [← heq] at hiB
        exact (mem_filter.1 hiB).2.2
  have hne_iff : x = (fun i ↦ !boundaryPoint (2 * h + 1) i) ↔ wA = h + 1 ∧ wB = 0 := by
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · have : (univ.filter fun i : Fin (2 * h + 1) ↦
            i.val ≤ h ∧ (!boundaryPoint (2 * h + 1) i) = true) = Aset := by
          ext i; simp only [Aset, mem_filter, mem_univ, true_and, boundaryPoint_apply, hdiv,
            Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_self]
        change (univ.filter fun i : Fin (2 * h + 1) ↦
            i.val ≤ h ∧ (!boundaryPoint (2 * h + 1) i) = true).card = h + 1
        rw [this, hAcard]
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro i _
        simp only [boundaryPoint_apply, hdiv, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        omega
    · rintro ⟨hwAh, hwB0⟩
      funext i
      rw [boundaryPoint_apply, hdiv]
      rcases le_or_gt i.val h with hle | hgt
      · have : ¬ h < i.val := by omega
        rw [decide_eq_false this, Bool.not_false]
        have hsub : (univ.filter fun j : Fin (2 * h + 1) ↦ j.val ≤ h ∧ x j = true) ⊆ Aset :=
          fun j hj ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2.1⟩
        have heq := eq_of_subset_of_card_le hsub (by rw [hAcard]; exact hwAh.ge)
        have hiA : i ∈ Aset := mem_filter.2 ⟨mem_univ _, hle⟩
        rw [← heq] at hiA
        exact (mem_filter.1 hiA).2.2
      · rw [decide_eq_true hgt, Bool.not_true]
        by_contra hx
        have hmem : i ∈ univ.filter fun j : Fin (2 * h + 1) ↦ h < j.val ∧ x j = true :=
          mem_filter.2 ⟨mem_univ _, hgt, by simpa using hx⟩
        have hpos : 0 < wB := card_pos.2 ⟨i, hmem⟩
        omega
  have hhr : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  by_cases hxe : x = boundaryPoint (2 * h + 1)
  · obtain ⟨hwA0, hwBh⟩ := he_iff.1 hxe
    have hg : gopiCounterexample (2 * h + 1) x = true := by
      rw [hxe, gopiCounterexample_boundaryPoint, majority_boundaryPoint ⟨h, rfl⟩]; rfl
    rw [hg, signVal_true, hwA0, hwBh]
    push_cast; ring_nf; norm_num
  · by_cases hxne : x = fun i ↦ !boundaryPoint (2 * h + 1) i
    · obtain ⟨hwAh, hwB0⟩ := hne_iff.1 hxne
      have hg : gopiCounterexample (2 * h + 1) x = false := by
        rw [hxne, gopiCounterexample_not_boundaryPoint, majority_not_boundaryPoint ⟨h, rfl⟩]; rfl
      rw [hg, signVal_false, hwAh, hwB0]
      push_cast; ring_nf; norm_num
    · have hg : gopiCounterexample (2 * h + 1) x = majority (2 * h + 1) x :=
        gopiCounterexample_of_ne hxe hxne
      rw [hg]
      by_cases hmaj : h + 1 ≤ weight x
      · have hm : majority (2 * h + 1) x = true := majority_eq_true_iff.2 (by omega)
        rw [hm, signVal_true]
        have h1 : 1 ≤ wB ∨ wA + wB ≥ h + 2 := by
          by_contra hc
          push Not at hc
          exact hxne (hne_iff.2 (by omega))
        have hsum_ge : (h + 1 : ℝ) ≤ (wA : ℝ) + (wB : ℝ) := by exact_mod_cast (hw_eq ▸ hmaj)
        have hwB_r : (wB : ℝ) ≤ (h : ℝ) := by exact_mod_cast hwB_le
        have hwA_r : (wA : ℝ) ≤ (h : ℝ) + 1 := by exact_mod_cast hwA_le
        rcases h1 with hwB1 | hbig
        · have hwB1_r : (1 : ℝ) ≤ (wB : ℝ) := by exact_mod_cast hwB1
          nlinarith
        · have hbig_r : (h : ℝ) + 2 ≤ (wA : ℝ) + (wB : ℝ) := by exact_mod_cast hbig
          have hwB1_r : (1 : ℝ) ≤ (wB : ℝ) := by linarith
          nlinarith
      · have hm : majority (2 * h + 1) x = false :=
          Bool.eq_false_iff.2 (mt majority_eq_true_iff.1 (by omega))
        rw [hm, signVal_false]
        have hw_le : wA + wB ≤ h := by omega
        have h1 : wB + 1 ≤ h := by
          by_contra hc
          exact hxe (he_iff.2 (by omega))
        have hsum_le : (wA : ℝ) + (wB : ℝ) ≤ (h : ℝ) := by exact_mod_cast hw_le
        have hwB1_r : (wB : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
        nlinarith

/-- For every odd `n ≥ 5`, `gopiCounterexample n` is a linear threshold function (`IsPTF 1`). -/
theorem gopiCounterexample_isPTF_one {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) :
    IsPTF 1 (gopiCounterexample n) := by
  let w : Fin n → ℝ := fun i ↦ if i.val ≤ n / 2 then (n - 4 : ℝ) else (n - 2 : ℝ)
  let p : BitString n → ℝ := fun x ↦ ∑ i : Fin n, w i * signVal (x i)
  refine isPTF_iff.2 ⟨p, fun S hS ↦ ?_, gopiCounterexample_ltf_linearForm hn hn5⟩
  have hp_mem : p ∈ lowDegree ℝ (Fin n) 1 := by
    have hpeq : p = ∑ i : Fin n, w i • chi ℝ {i} := by
      funext x
      dsimp only [p]
      rw [Finset.sum_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [chi_singleton]
    rw [hpeq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (by simpa using chi_mem_lowDegree (F := ℝ) ({i} : Finset (Fin n)))
  exact fourierCoeff_eq_zero_of_mem_lowDegree hp_mem hS

/-! ### Section 4.2: Characterization of the Gaps (`thm:counterexample-formula`) -/

private def splitFinOdd (h : ℕ) : Fin (2 * h + 1) ≃ Fin (h + 1) ⊕ Fin h where
  toFun i := if hi : i.val ≤ h then Sum.inl ⟨i.val, by omega⟩
    else Sum.inr ⟨i.val - (h + 1), by omega⟩
  invFun s := match s with
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨b.val + (h + 1), by omega⟩
  left_inv i := by
    by_cases hi : i.val ≤ h
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl a => simp [show a.val ≤ h by omega]
    | inr b => simp [show ¬ (b.val + (h + 1) ≤ h) by omega]

private theorem splitFinOdd_weight_add_boundaryPoint (h : ℕ) (P₁ : BitString (h + 1))
    (P₂ : BitString h) :
    weight (boundaryPoint (2 * h + 1) +
      fun i ↦ Sum.elim P₁ P₂ (splitFinOdd h i)) = weight P₁ + (h - weight P₂) := by
  let P : BitString (2 * h + 1) := fun i ↦ Sum.elim P₁ P₂ (splitFinOdd h i)
  have heq : weight (boundaryPoint (2 * h + 1) + P) =
      weight (fun s : Fin (h + 1) ⊕ Fin h ↦
        (boundaryPoint (2 * h + 1) + P) ((splitFinOdd h).symm s)) :=
    (weight_comp_equiv (boundaryPoint (2 * h + 1) + P) (splitFinOdd h).symm).symm
  rw [heq]
  have hdiv : (2 * h + 1) / 2 = h := by omega
  have hfun :
      (fun s : Fin (h + 1) ⊕ Fin h ↦
        (boundaryPoint (2 * h + 1) + P) ((splitFinOdd h).symm s)) =
        Sum.elim P₁ (fun j ↦ !P₂ j) := by
    funext s
    cases s with
    | inl a =>
      have ha : ¬ h < a.val := by omega
      have ha' : a.val ≤ h := by omega
      change (boundaryPoint (2 * h + 1) ((splitFinOdd h).symm (Sum.inl a)) ^^
        P ((splitFinOdd h).symm (Sum.inl a))) = P₁ a
      simp [P, boundaryPoint_apply, splitFinOdd, hdiv, ha, ha']
    | inr b =>
      have hb : h < b.val + (h + 1) := by omega
      have hb' : ¬ b.val + (h + 1) ≤ h := by omega
      change (boundaryPoint (2 * h + 1) ((splitFinOdd h).symm (Sum.inr b)) ^^
        P ((splitFinOdd h).symm (Sum.inr b))) = !P₂ b
      simp [P, boundaryPoint_apply, splitFinOdd, hdiv, hb, hb']
  rw [hfun, weight_sum_elim, weight_not, Fintype.card_fin]

private theorem noiseOp_majority_boundaryPoint (h : ℕ) (q : ℝ) :
    noiseOp (1 - 2 * q) (fun x ↦ signVal (majority (2 * h + 1) x)) (boundaryPoint (2 * h + 1)) =
      (1 - 2 * q) * binomEqProb h q := by
  rw [noiseOp, show (1 - (1 - 2 * q)) / 2 = q by ring]
  let F : (Fin (h + 1) ⊕ Fin h → Bool) → ℝ := fun Q ↦
    signVal (majority (2 * h + 1) (boundaryPoint (2 * h + 1) +
      fun i ↦ Q (splitFinOdd h i)))
  have hre := bernoulliAverage_reindex (splitFinOdd h) q F
  have hF :
      (fun P : BitString (2 * h + 1) ↦
        signVal (majority (2 * h + 1) (boundaryPoint (2 * h + 1) + P))) =
        fun P ↦ F (fun s ↦ P ((splitFinOdd h).symm s)) := by
    funext P
    simp only [F, Equiv.symm_apply_apply]
  rw [hF, hre, bernoulliAverage_sumElim]
  have hpt (P₁ : BitString (h + 1)) (P₂ : BitString h) :
      F (Sum.elim P₁ P₂) = if weight P₂ < weight P₁ then (-1 : ℝ) else 1 := by
    dsimp only [F]
    have hw := splitFinOdd_weight_add_boundaryPoint h P₁ P₂
    have hP2 : weight P₂ ≤ h := weight_le_length P₂
    by_cases hlt : weight P₂ < weight P₁
    · have hm : majority (2 * h + 1) (boundaryPoint (2 * h + 1) +
          fun i ↦ Sum.elim P₁ P₂ (splitFinOdd h i)) = true :=
        majority_eq_true_iff.2 (by omega)
      simp [hm, hlt]
    · have hm : majority (2 * h + 1) (boundaryPoint (2 * h + 1) +
          fun i ↦ Sum.elim P₁ P₂ (splitFinOdd h i)) = false :=
        Bool.eq_false_iff.2 (mt majority_eq_true_iff.1 (by omega))
      simp [hm, hlt]
  simp_rw [hpt]
  exact binom_comp_bernoulliAverage h q

private theorem noiseStability_counterexample_gap {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (q : ℝ) :
    (2 : ℝ) ^ (n - 3) *
      (noiseStability (1 - 2 * q) (fun x ↦ signVal (majority n x)) -
        noiseStability (1 - 2 * q) (fun x ↦ signVal (gopiCounterexample n x))) =
      (1 - 2 * q) * binomEqProb (n / 2) q + q ^ n - (1 - q) ^ n := by
  obtain ⟨h, rfl⟩ := hn
  have hh : 1 ≤ h := by omega
  let e : BitString (2 * h + 1) := boundaryPoint (2 * h + 1)
  let ne : BitString (2 * h + 1) := fun i ↦ !e i
  have hne : e ≠ ne := boundaryPoint_ne_not ⟨h, rfl⟩
  let M : BitString (2 * h + 1) → ℝ := fun x ↦ signVal (majority (2 * h + 1) x)
  let G : BitString (2 * h + 1) → ℝ := fun x ↦ signVal (gopiCounterexample (2 * h + 1) x)
  let δ : BitString (2 * h + 1) → ℝ := fun x ↦ M x - G x
  have hδ (x : BitString (2 * h + 1)) :
      δ x = if x = e then 2 else if x = ne then -2 else 0 := by
    by_cases h1 : x = e
    · subst h1
      simp [δ, M, G, e, gopiCounterexample_boundaryPoint, majority_boundaryPoint ⟨h, rfl⟩]
      norm_num
    · by_cases h2 : x = ne
      · subst h2
        simp [δ, M, G, e, ne, gopiCounterexample_not_boundaryPoint,
          majority_not_boundaryPoint ⟨h, rfl⟩, hne.symm]
        norm_num
      · simp [δ, M, G, gopiCounterexample_of_ne h1 h2, h1, h2]
  have hGeq : G = fun x ↦ M x - δ x := funext fun x ↦ by dsimp only [δ]; ring
  have hdecomp :
      noiseStability (1 - 2 * q) M - noiseStability (1 - 2 * q) G =
        2 * (𝔼 x, δ x * noiseOp (1 - 2 * q) M x) -
          (𝔼 x, δ x * noiseOp (1 - 2 * q) δ x) := by
    have h1 : noiseStability (1 - 2 * q) G =
        (𝔼 x, M x * noiseOp (1 - 2 * q) M x) -
          (𝔼 x, M x * noiseOp (1 - 2 * q) δ x) -
          (𝔼 x, δ x * noiseOp (1 - 2 * q) M x) +
          (𝔼 x, δ x * noiseOp (1 - 2 * q) δ x) := by
      rw [noiseStability, hGeq]
      simp_rw [noiseOp_sub]
      have hpt (x : BitString (2 * h + 1)) :
          (M x - δ x) * (noiseOp (1 - 2 * q) M x - noiseOp (1 - 2 * q) δ x) =
            M x * noiseOp (1 - 2 * q) M x - M x * noiseOp (1 - 2 * q) δ x -
              δ x * noiseOp (1 - 2 * q) M x + δ x * noiseOp (1 - 2 * q) δ x := by ring
      simp_rw [hpt, expect_add_distrib, expect_sub_distrib]
    have hcomm : 𝔼 x, M x * noiseOp (1 - 2 * q) δ x = 𝔼 x, δ x * noiseOp (1 - 2 * q) M x :=
      (expect_mul_noiseOp_comm (1 - 2 * q) M δ).trans (expect_congr rfl fun _ _ ↦ mul_comm _ _)
    rw [noiseStability, h1, hcomm]
    ring
  have hδ_self :
      𝔼 x, δ x * noiseOp (1 - 2 * q) δ x =
        8 / (2 : ℝ) ^ (2 * h + 1) * ((1 - q) ^ (2 * h + 1) - q ^ (2 * h + 1)) := by
    have hTδ (x : BitString (2 * h + 1)) :
        noiseOp (1 - 2 * q) δ x =
          2 * bernoulliWeight q (x + e) - 2 * bernoulliWeight q (x + ne) := by
      rw [noiseOp, show (1 - (1 - 2 * q)) / 2 = q by ring, bernoulliAverage]
      have hpt (P : BitString (2 * h + 1)) :
          bernoulliWeight q P * δ (x + P) =
            (if P = x + e then 2 * bernoulliWeight q (x + e) else 0) +
              (if P = x + ne then -2 * bernoulliWeight q (x + ne) else 0) := by
        have hP1 : x + P = e ↔ P = x + e := by
          constructor
          · intro h; rw [← h, ← add_assoc, bitString_add_self, zero_add]
          · rintro rfl; rw [← add_assoc, bitString_add_self, zero_add]
        have hP2 : x + P = ne ↔ P = x + ne := by
          constructor
          · intro h; rw [← h, ← add_assoc, bitString_add_self, zero_add]
          · rintro rfl; rw [← add_assoc, bitString_add_self, zero_add]
        rw [hδ]
        by_cases h1 : P = x + e
        · have h1' : x + P = e := hP1.2 h1
          have h2 : P ≠ x + ne := fun h2 ↦ hne (add_left_cancel (h1.symm.trans h2))
          rw [ite_eq_left h1', ite_eq_left h1, ite_eq_right h2, h1]; ring
        · have h1' : x + P ≠ e := mt hP1.1 h1
          by_cases h2 : P = x + ne
          · have h2' : x + P = ne := hP2.2 h2
            rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h1, ite_eq_left h2, h2]; ring
          · have h2' : x + P ≠ ne := mt hP2.1 h2
            rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1, ite_eq_right h2]; ring
      simp_rw [hpt, sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    have he_ne : e + ne = fun _ ↦ true := by
      funext i; change (e i ^^ !e i) = true; cases e i <;> rfl
    have hw_zero : bernoulliWeight q (0 : BitString (2 * h + 1)) = (1 - q) ^ (2 * h + 1) := by
      simp [bernoulliWeight, Bool.zero_eq_false]
    have hw_one : bernoulliWeight q (fun _ : Fin (2 * h + 1) ↦ true) = q ^ (2 * h + 1) := by
      simp [bernoulliWeight]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    have hsum :
        ∑ x : BitString (2 * h + 1), δ x * noiseOp (1 - 2 * q) δ x =
          2 * noiseOp (1 - 2 * q) δ e - 2 * noiseOp (1 - 2 * q) δ ne := by
      have hpt (x : BitString (2 * h + 1)) :
          δ x * noiseOp (1 - 2 * q) δ x =
            (if x = e then 2 * noiseOp (1 - 2 * q) δ e else 0) +
              (if x = ne then -2 * noiseOp (1 - 2 * q) δ ne else 0) := by
        rw [hδ]
        by_cases h1 : x = e
        · simp [h1, hne]
        · by_cases h2 : x = ne <;> simp [h1, h2, hne.symm]
      simp_rw [hpt, sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    rw [hsum, hTδ e, hTδ ne, bitString_add_self, bitString_add_self, add_comm ne e, he_ne,
      hw_zero, hw_one]
    ring
  have hδM :
      𝔼 x, δ x * noiseOp (1 - 2 * q) M x =
        4 / (2 : ℝ) ^ (2 * h + 1) * ((1 - 2 * q) * binomEqProb h q) := by
    have hTM_ne : noiseOp (1 - 2 * q) M ne = -noiseOp (1 - 2 * q) M e := by
      have hne_add : ne = e + fun _ ↦ true := by
        funext i; dsimp only [ne]; change (!e i) = (e i ^^ true); cases e i <;> rfl
      rw [hne_add, ← noiseOp_comp_add]
      have hneg : (fun y : BitString (2 * h + 1) ↦ M (y + fun _ ↦ true)) = fun y ↦ -M y := by
        funext y
        have hynot : y + (fun _ ↦ true) = fun i ↦ !y i := by
          funext i; change (y i ^^ true) = !y i; cases y i <;> rfl
        simp [M, hynot, majority_not_odd ⟨h, rfl⟩]
      rw [hneg]
      have hconst : (fun y : BitString (2 * h + 1) ↦ -M y) = fun y ↦ (-1 : ℝ) * M y :=
        funext fun _ ↦ by ring
      rw [hconst, noiseOp_const_mul]
      ring
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
    have hsum :
        ∑ x : BitString (2 * h + 1), δ x * noiseOp (1 - 2 * q) M x =
          2 * noiseOp (1 - 2 * q) M e - 2 * noiseOp (1 - 2 * q) M ne := by
      have hpt (x : BitString (2 * h + 1)) :
          δ x * noiseOp (1 - 2 * q) M x =
            (if x = e then 2 * noiseOp (1 - 2 * q) M e else 0) +
              (if x = ne then -2 * noiseOp (1 - 2 * q) M ne else 0) := by
        rw [hδ]
        by_cases h1 : x = e
        · simp [h1, hne]
        · by_cases h2 : x = ne <;> simp [h1, h2, hne.symm]
      simp_rw [hpt, sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    rw [hsum, hTM_ne, noiseOp_majority_boundaryPoint h q]
    ring
  have hdiv : (2 * h + 1) / 2 = h := by omega
  have hpow : (2 : ℝ) ^ (2 * h + 1) = (2 : ℝ) ^ (2 * h + 1 - 3) * 8 := by
    have he : 2 * h + 1 = (2 * h + 1 - 3) + 3 := by omega
    conv_lhs => rw [he, pow_add]
    norm_num
  rw [hdecomp, hδM, hδ_self, hdiv, hpow]
  have hne0 : (2 : ℝ) ^ (2 * h + 1 - 3) ≠ 0 := by positivity
  field_simp [hne0]
  ring

private theorem sum_signVal_majority_fiber_pos_iff (h : ℕ) (s : BitString (2 * h + 1))
    (hs1 : s ≠ fun _ ↦ true) :
    0 < (∑ y : {i // s i = false} → Bool,
      signVal (majority (2 * h + 1)
        (fun i ↦ if hi : s i = false then y ⟨i, hi⟩ else boundaryPoint (2 * h + 1) i))) ↔
      #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true} <
        #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true} := by
  let e := boundaryPoint (2 * h + 1)
  let cA : ℕ := #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true}
  let cB : ℕ := #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true}
  let m : ℕ := Fintype.card {i // s i = false}
  have hm_pos : 0 < m := by
    have : ∃ i, s i = false := by
      by_contra hall; push Not at hall
      exact hs1 (funext fun i ↦ by simpa using hall i)
    obtain ⟨i, hi⟩ := this
    exact Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
  have hcard_split : cA + cB + m = 2 * h + 1 := by
    have hdisj : Disjoint (univ.filter fun i : Fin (2 * h + 1) ↦ i.val ≤ h ∧ s i = true)
        (univ.filter fun i : Fin (2 * h + 1) ↦ h < i.val ∧ s i = true) := by
      rw [disjoint_filter]; intro i _ h1 h2; omega
    have hunion :
        (univ.filter fun i : Fin (2 * h + 1) ↦ i.val ≤ h ∧ s i = true) ∪
          (univ.filter fun i : Fin (2 * h + 1) ↦ h < i.val ∧ s i = true) =
            univ.filter fun i : Fin (2 * h + 1) ↦ s i = true := by
      ext i; simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, hs⟩ | ⟨_, hs⟩) <;> exact hs
      · intro hs; rcases le_or_gt i.val h with hle | hgt
        · exact Or.inl ⟨hle, hs⟩
        · exact Or.inr ⟨hgt, hs⟩
    have ht : cA + cB = #{i : Fin (2 * h + 1) | s i = true} := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have hnot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h + 1))))
      (fun i ↦ s i = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at hnot
    have hm_eq : m = #{i : Fin (2 * h + 1) | s i = false} := Fintype.card_subtype _
    omega
  let comp (y : {i // s i = false} → Bool) : BitString (2 * h + 1) :=
    fun i ↦ if hi : s i = false then y ⟨i, hi⟩ else e i
  have hw_comp (y : {i // s i = false} → Bool) :
      weight (comp y) = cB + weight y := by
    have hsplit := card_filter_add_card_filter_not
      (s := univ.filter fun i : Fin (2 * h + 1) ↦ comp y i = true)
      (fun i ↦ s i = false)
    have h1 : #{i ∈ univ.filter (fun i ↦ comp y i = true) | s i = false} = weight y := by
      rw [weight]
      refine card_bij (fun i hi ↦ ⟨i, (mem_filter.1 hi).2⟩) ?_ ?_ ?_
      · intro i hi
        have hci := (mem_filter.1 (mem_filter.1 hi).1).2
        have hsi := (mem_filter.1 hi).2
        simp only [comp, hsi, ↓reduceDIte] at hci
        exact mem_filter.2 ⟨mem_univ _, hci⟩
      · intro i₁ _ i₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨i, hi⟩ hy
        have hyi := (mem_filter.1 hy).2
        refine ⟨i, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, hi⟩, rfl⟩
        simp [comp, hi, hyi]
    have h2 : #{i ∈ univ.filter (fun i ↦ comp y i = true) | ¬ s i = false} = cB := by
      have hdiv : (2 * h + 1) / 2 = h := by omega
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false]
      constructor
      · rintro ⟨hci, hsi⟩
        simp only [comp, hsi, Bool.true_eq_false, ↓reduceDIte, e, boundaryPoint_apply, hdiv,
          decide_eq_true_eq] at hci
        exact ⟨hci, hsi⟩
      · rintro ⟨hgt, hsi⟩
        refine ⟨?_, hsi⟩
        simp only [comp, hsi, Bool.true_eq_false, ↓reduceDIte, e, boundaryPoint_apply, hdiv,
          decide_eq_true_eq]
        exact hgt
    rw [weight, ← hsplit, h1, h2, add_comm]
  have hmaj_comp (y : {i // s i = false} → Bool) :
      signVal (majority (2 * h + 1) (comp y)) =
        if 2 * weight y + 2 * cB < 2 * h + 1 then (1 : ℝ) else -1 := by
    by_cases hlt : 2 * weight y + 2 * cB < 2 * h + 1
    · have hm : majority (2 * h + 1) (comp y) = false :=
        Bool.eq_false_iff.2 (mt majority_eq_true_iff.1 (by rw [hw_comp]; omega))
      simp [hm, hlt]
    · have hm : majority (2 * h + 1) (comp y) = true :=
        majority_eq_true_iff.2 (by rw [hw_comp]; omega)
      simp [hm, hlt]
  let F : ({i // s i = false} → Bool) → ℝ := fun y ↦ signVal (majority (2 * h + 1) (comp y))
  have hpair :
      2 * (∑ y : {i // s i = false} → Bool, F y) =
        ∑ y : {i // s i = false} → Bool, (F y + F (fun i ↦ !y i)) := by
    have hinv : ∑ y : {i // s i = false} → Bool, F (fun i ↦ !y i) =
        ∑ y : {i // s i = false} → Bool, F y :=
      Fintype.sum_equiv (Function.Involutive.toPerm (fun y i ↦ !y i)
        fun y ↦ funext fun i ↦ Bool.not_not (y i)) _ _ fun _ ↦ rfl
    rw [sum_add_distrib, hinv, two_mul]
  have hpair_val (y : {i // s i = false} → Bool) :
      F y + F (fun i ↦ !y i) =
        (if 2 * weight y < m + cA - cB then (1 : ℝ) else -1) +
          (if 2 * (m - weight y) < m + cA - cB then (1 : ℝ) else -1) := by
    dsimp only [F]
    rw [hmaj_comp y, hmaj_comp (fun i ↦ !y i), weight_not]
    have hm : Fintype.card {i // s i = false} = m := rfl
    rw [hm]
    have hwy : weight y ≤ m := weight_le y
    have h1 : (2 * weight y + 2 * cB < 2 * h + 1) ↔ (2 * weight y < m + cA - cB) := by omega
    have h2 : (2 * (m - weight y) + 2 * cB < 2 * h + 1) ↔
        (2 * (m - weight y) < m + cA - cB) := by omega
    simp only [h1, h2]
  constructor
  · intro hpos
    by_contra hle; push Not at hle
    have hnonpos : ∀ y : {i // s i = false} → Bool, F y + F (fun i ↦ !y i) ≤ 0 := by
      intro y; rw [hpair_val]
      have hwy : weight y ≤ m := weight_le y
      split_ifs with h1 h2
      · exfalso; omega
      · norm_num
      · norm_num
      · norm_num
    have hsum_le : ∑ y : {i // s i = false} → Bool, (F y + F (fun i ↦ !y i)) ≤ 0 :=
      sum_nonpos fun y _ ↦ hnonpos y
    linarith
  · intro hlt
    have hnonneg : ∀ y : {i // s i = false} → Bool, 0 ≤ F y + F (fun i ↦ !y i) := by
      intro y; rw [hpair_val]
      have hwy : weight y ≤ m := weight_le y
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · norm_num
      · exfalso; omega
    have hex_y0 : ∃ y₀ : {i // s i = false} → Bool, weight y₀ = m / 2 := by
      have hcard := card_filter_weight_eq (ι := {i // s i = false}) (m / 2)
      have hpos_c : 0 < #{y : {i // s i = false} → Bool | weight y = m / 2} := by
        rw [hcard]; exact Nat.choose_pos (Nat.div_le_self m 2)
      obtain ⟨y₀, hy₀⟩ := card_pos.1 hpos_c
      exact ⟨y₀, (mem_filter.1 hy₀).2⟩
    obtain ⟨y₀, hy₀⟩ := hex_y0
    have hy0_pos : 0 < F y₀ + F (fun i ↦ !y₀ i) := by
      rw [hpair_val, hy₀]
      have h1 : 2 * (m / 2) < m + cA - cB := by omega
      have h2 : 2 * (m - m / 2) < m + cA - cB := by omega
      simp [h1, h2]
    have hsum_pos : 0 < ∑ y : {i // s i = false} → Bool, (F y + F (fun i ↦ !y i)) :=
      sum_pos' (fun y _ ↦ hnonneg y) ⟨y₀, mem_univ _, hy0_pos⟩
    linarith

private theorem erasureCorrelation_counterexample_gap {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (q : ℝ) :
    (2 : ℝ) ^ (n - 2) *
      (erasureCorrelation q (gopiCounterexample n) - erasureCorrelation q (majority n)) =
      (1 - 2 * q) * binomEqProb (n / 2) q + q ^ n - (1 - q) ^ n := by
  obtain ⟨h, rfl⟩ := hn
  have hh : 1 ≤ h := by omega
  let e : BitString (2 * h + 1) := boundaryPoint (2 * h + 1)
  let ne : BitString (2 * h + 1) := fun i ↦ !e i
  let M : BitString (2 * h + 1) → ℝ := fun x ↦ signVal (majority (2 * h + 1) x)
  let G : BitString (2 * h + 1) → ℝ := fun x ↦ signVal (gopiCounterexample (2 * h + 1) x)
  rw [erasureCorrelation_eq_bernoulliAverage, erasureCorrelation_eq_bernoulliAverage,
    ← bernoulliAverage_sub]
  have hD (s : BitString (2 * h + 1)) :
      (𝔼 x, |projectionAverage G s x|) - (𝔼 x, |projectionAverage M s x|) =
        if s = (fun _ ↦ false) ∨ s = (fun _ ↦ true) then 0
        else (1 / (2 : ℝ) ^ (2 * h - 1)) *
          (if #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true} <
              #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true}
            then (-1 : ℝ) else 1) := by
    rw [← expect_sub_distrib]
    by_cases hs0 : s = fun _ ↦ false
    · subst hs0
      simp only [true_or, ↓reduceIte]
      refine expect_eq_zero fun x _ ↦ ?_
      have hG0 : projectionAverage G (fun _ ↦ false) x = 0 := by
        simpa [G, projectionAverage, resample_false] using
          (gopiCounterexample_isUnbiased ⟨h, rfl⟩).expect_signVal_eq_zero
      have hM0 : projectionAverage M (fun _ ↦ false) x = 0 := by
        simpa [M, projectionAverage, resample_false] using
          (isUnbiased_majority ⟨h, rfl⟩).expect_signVal_eq_zero
      simp [hG0, hM0]
    · by_cases hs1 : s = fun _ ↦ true
      · subst hs1
        simp only [or_true, ↓reduceIte]
        refine expect_eq_zero fun x _ ↦ ?_
        have hG1 : |projectionAverage G (fun _ ↦ true) x| = 1 := by
          simp [G, projectionAverage, resample_true]
        have hM1 : |projectionAverage M (fun _ ↦ true) x| = 1 := by
          simp [M, projectionAverage, resample_true]
        linarith
      · simp only [hs0, hs1, or_self, ↓reduceIte]
        have hex_t : ∃ i, s i = true := by
          by_contra hc; push Not at hc
          exact hs0 (funext fun i ↦ by simpa using hc i)
        have hex_f : ∃ i, s i = false := by
          by_contra hc; push Not at hc
          exact hs1 (funext fun i ↦ by simpa using hc i)
        let diff (x : BitString (2 * h + 1)) : ℝ :=
          |projectionAverage G s x| - |projectionAverage M s x|
        have hproj_dep (f : BitString (2 * h + 1) → ℝ) (x y : BitString (2 * h + 1))
            (hxy : ∀ i, s i = true → x i = y i) :
            projectionAverage f s x = projectionAverage f s y := by
          simp only [projectionAverage]
          refine expect_congr rfl fun z _ ↦ congrArg f (funext fun i ↦ ?_)
          simp only [resample_apply]
          split_ifs with hi
          · exact hxy i hi
          · rfl
        have hdiff_zero (x : BitString (2 * h + 1))
            (h1 : ¬ ∀ i, s i = true → x i = e i)
            (h2 : ¬ ∀ i, s i = true → x i = ne i) : diff x = 0 := by
          have hGM : projectionAverage G s x = projectionAverage M s x := by
            simp only [projectionAverage]
            refine expect_congr rfl fun z _ ↦ ?_
            have hne1 : resample s z x ≠ e := by
              intro hEq; apply h1; intro i hi
              simpa [resample, hi] using congrFun hEq i
            have hne2 : resample s z x ≠ ne := by
              intro hEq; apply h2; intro i hi
              simpa [resample, hi] using congrFun hEq i
            simp [G, M, gopiCounterexample_of_ne hne1 hne2]
          simp [diff, hGM]
        have hdiff_ne : diff ne = diff e := by
          have hGne : projectionAverage G s ne = -projectionAverage G s e := by
            simp only [projectionAverage]
            rw [← Fintype.expect_comp_not (fun y ↦ G (resample s y e)), ← expect_neg_distrib]
            refine expect_congr rfl fun y _ ↦ ?_
            have hres : resample s y ne = fun i ↦ !(resample s (fun j ↦ !y j) e i) := by
              funext i; simp only [resample_apply, ne]; split_ifs <;> simp
            rw [hres]
            simp only [G, gopiCounterexample_not ⟨h, rfl⟩, signVal_not]
          have hMne : projectionAverage M s ne = -projectionAverage M s e := by
            simp only [projectionAverage]
            rw [← Fintype.expect_comp_not (fun y ↦ M (resample s y e)), ← expect_neg_distrib]
            refine expect_congr rfl fun y _ ↦ ?_
            have hres : resample s y ne = fun i ↦ !(resample s (fun j ↦ !y j) e i) := by
              funext i; simp only [resample_apply, ne]; split_ifs <;> simp
            rw [hres]
            simp only [M, majority_not_odd ⟨h, rfl⟩, signVal_not]
          simp [diff, hGne, hMne]
        let Fe : Finset (BitString (2 * h + 1)) := univ.filter fun x ↦ ∀ i, s i = true → x i = e i
        let Fne : Finset (BitString (2 * h + 1)) := univ.filter fun x ↦ ∀ i, s i = true → x i = ne i
        have hdisj : Disjoint Fe Fne := by
          rw [disjoint_filter]
          intro x _ h1 h2
          obtain ⟨i, hi⟩ := hex_t
          have : e i = !e i := (h1 i hi).symm.trans (h2 i hi)
          cases h : e i <;> simp [h] at this
        have hcard_fiber (a : BitString (2 * h + 1)) :
            #{x : BitString (2 * h + 1) | ∀ i, s i = true → x i = a i} =
              2 ^ Fintype.card {i // s i = false} := by
          have heq :
              #{x : BitString (2 * h + 1) | ∀ i, s i = true → x i = a i} =
                Fintype.card ({i // s i = false} → Bool) := by
            refine card_bij (fun x _ i ↦ x i.1) (fun _ _ ↦ mem_univ _) ?_ ?_
            · intro x₁ hx₁ x₂ hx₂ heq
              funext i
              cases hsi : s i
              · exact congrFun heq ⟨i, hsi⟩
              · rw [(mem_filter.1 hx₁).2 i hsi, (mem_filter.1 hx₂).2 i hsi]
            · intro z _
              refine ⟨fun i ↦ if hi : s i = false then z ⟨i, hi⟩ else a i,
                mem_filter.2 ⟨mem_univ _, fun i hi ↦ ?_⟩, ?_⟩
              · have hnf : ¬ s i = false := by simp [hi]
                simp [hnf]
              · funext ⟨i, hi⟩; simp [hi]
          rw [heq, Fintype.card_fun, Fintype.card_bool]
        have hexp_diff :
            𝔼 x, diff x =
              ((2 : ℝ) ^ Fintype.card {i // s i = false} / (2 : ℝ) ^ (2 * h + 1)) *
                (2 * diff e) := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
          have hsum : ∑ x, diff x = (∑ x ∈ Fe, diff x) + (∑ x ∈ Fne, diff x) := by
            rw [← sum_union hdisj]
            refine (sum_subset (subset_univ _) fun x _ hx ↦ ?_).symm
            rw [mem_union, not_or] at hx
            exact hdiff_zero x (fun h1 ↦ hx.1 (mem_filter.2 ⟨mem_univ _, h1⟩))
              (fun h2 ↦ hx.2 (mem_filter.2 ⟨mem_univ _, h2⟩))
          have hFe : ∑ x ∈ Fe, diff x = (Fe.card : ℝ) * diff e := by
            have hconst : ∀ x ∈ Fe, diff x = diff e := fun x hx ↦ by
              dsimp only [diff]
              rw [hproj_dep G x e (mem_filter.1 hx).2, hproj_dep M x e (mem_filter.1 hx).2]
            rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
          have hFne : ∑ x ∈ Fne, diff x = (Fne.card : ℝ) * diff e := by
            have hconst : ∀ x ∈ Fne, diff x = diff e := fun x hx ↦ by
              have h1 : diff x = diff ne := by
                dsimp only [diff]
                rw [hproj_dep G x ne (mem_filter.1 hx).2, hproj_dep M x ne (mem_filter.1 hx).2]
              exact h1.trans hdiff_ne
            rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
          rw [hsum, hFe, hFne, hcard_fiber e, hcard_fiber ne, Nat.cast_pow, Nat.cast_ofNat]
          ring
        let m : ℕ := Fintype.card {i // s i = false}
        have hm_pos : 0 < m := by
          obtain ⟨i, hi⟩ := hex_f
          exact Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
        let comp (z : {i // s i = false} → Bool) : BitString (2 * h + 1) :=
          fun i ↦ if hi : s i = false then z ⟨i, hi⟩ else e i
        let Nz : ℤ := ∑ z : {i // s i = false} → Bool,
          if majority (2 * h + 1) (comp z) then (-1 : ℤ) else 1
        have hproj_M_eq : projectionAverage M s e = (Nz : ℝ) / (2 : ℝ) ^ m := by
          rw [projectionAverage_eq_coordinateMarginal, coordinateMarginal]
          have heq_f :
              (𝔼 rest : {i // s i ≠ true} → Bool,
                M (fun i ↦ if hi : s i = true then e i else rest ⟨i, hi⟩)) =
              (𝔼 z : {i // s i = false} → Bool, M (comp z)) := by
            let eqv : {i // s i ≠ true} ≃ {i // s i = false} :=
              Equiv.subtypeEquivRight fun i ↦ (Bool.not_eq_true (s i)).to_iff
            refine Fintype.expect_equiv (eqv.arrowCongr (Equiv.refl Bool)) _ _ fun rest ↦ ?_
            congr 1; funext i
            by_cases hsi : s i = true
            · simp [comp, hsi]
            · simp [comp, hsi, eqv]; rfl
          rw [heq_f, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
            Nat.cast_pow, Nat.cast_ofNat]
          congr 1
          simp only [Nz, Int.cast_sum, M]
          refine sum_congr rfl fun z _ ↦ by cases majority (2 * h + 1) (comp z) <;> simp
        have hproj_G_eq : projectionAverage G s e = ((Nz : ℝ) - 2) / (2 : ℝ) ^ m := by
          rw [projectionAverage_eq_coordinateMarginal, coordinateMarginal]
          have heq_f :
              (𝔼 rest : {i // s i ≠ true} → Bool,
                G (fun i ↦ if hi : s i = true then e i else rest ⟨i, hi⟩)) =
              (𝔼 z : {i // s i = false} → Bool, G (comp z)) := by
            let eqv : {i // s i ≠ true} ≃ {i // s i = false} :=
              Equiv.subtypeEquivRight fun i ↦ (Bool.not_eq_true (s i)).to_iff
            refine Fintype.expect_equiv (eqv.arrowCongr (Equiv.refl Bool)) _ _ fun rest ↦ ?_
            congr 1; funext i
            by_cases hsi : s i = true
            · simp [comp, hsi]
            · simp [comp, hsi, eqv]; rfl
          rw [heq_f, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
            Nat.cast_pow, Nat.cast_ofNat]
          congr 1
          let z₀ : {i // s i = false} → Bool := fun i ↦ e i.1
          have hG_pt (z : {i // s i = false} → Bool) :
              G (comp z) = M (comp z) - (if z = z₀ then 2 else 0) := by
            have hne_ne : comp z ≠ ne := by
              intro hEq
              obtain ⟨i, hi⟩ := hex_t
              have hnf : ¬ s i = false := by simp [hi]
              have := congrFun hEq i
              simp [comp, hnf, ne] at this
            have he_eq : comp z = e ↔ z = z₀ := by
              constructor
              · intro hEq; funext ⟨i, hi⟩
                have := congrFun hEq i; simpa [comp, hi, z₀] using this
              · rintro rfl; funext i; by_cases hi : s i = false <;> simp [comp, hi, z₀]
            by_cases hz : z = z₀
            · have hce : comp z = e := he_eq.2 hz
              rw [ite_eq_left hz, hce]
              simp only [G, M, e, gopiCounterexample_boundaryPoint,
                majority_boundaryPoint ⟨h, rfl⟩, signVal_false]
              norm_num
            · have hce : comp z ≠ e := fun h' ↦ hz (he_eq.1 h')
              simp [G, M, gopiCounterexample_of_ne hce hne_ne, hz]
          simp_rw [hG_pt, sum_sub_distrib]
          simp only [sum_ite_eq', mem_univ, ↓reduceIte]
          congr 1
          simp only [Nz, Int.cast_sum, M]
          refine sum_congr rfl fun z _ ↦ by cases majority (2 * h + 1) (comp z) <;> simp
        have hNz_even : Even Nz := by
          have hmod :
              Nz = (Fintype.card ({i // s i = false} → Bool) : ℤ) -
                2 * (#{z : {i // s i = false} → Bool |
                  majority (2 * h + 1) (comp z) = true} : ℤ) := by
            have hpt (z : {i // s i = false} → Bool) :
                (if majority (2 * h + 1) (comp z) = true then (-1 : ℤ) else 1) =
                  1 - 2 * (if majority (2 * h + 1) (comp z) = true then (1 : ℤ) else 0) := by
              cases majority (2 * h + 1) (comp z) <;> norm_num
            simp only [Nz]
            simp_rw [hpt, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
              ← mul_sum, sum_boole]
          rw [hmod, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          have hm'' : Fintype.card {i // s i = false} = m'.succ := hm'
          rw [hm'', pow_succ']
          refine ⟨(2 : ℤ) ^ m' - #{z : {i // s i = false} → Bool |
            majority (2 * h + 1) (comp z) = true}, ?_⟩
          ring
        have hNz_abs :
            |(Nz : ℝ) - 2| - |(Nz : ℝ)| = if 0 < (Nz : ℝ) then (-2 : ℝ) else 2 := by
          obtain ⟨k, hk⟩ := hNz_even
          rcases lt_or_ge 0 k with hpos | hnonpos
          · have h1 : (0 : ℝ) < (Nz : ℝ) := by exact_mod_cast (by omega : 0 < Nz)
            have h2 : (0 : ℝ) ≤ (Nz : ℝ) - 2 := by exact_mod_cast (by omega : 0 ≤ Nz - 2)
            rw [ite_eq_left h1, abs_of_nonneg h2, abs_of_pos h1]; ring
          · have h1 : ¬ (0 : ℝ) < (Nz : ℝ) := by
              rw [not_lt]; exact_mod_cast (by omega : Nz ≤ 0)
            have h2 : (Nz : ℝ) ≤ 0 := by exact_mod_cast (by omega : Nz ≤ 0)
            have h3 : (Nz : ℝ) - 2 ≤ 0 := by linarith
            rw [ite_eq_right h1, abs_of_nonpos h3, abs_of_nonpos h2]; ring
        have hNz_pos_iff :
            (0 : ℝ) < (Nz : ℝ) ↔
              #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true} <
                #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true} := by
          have hcast :
              (Nz : ℝ) = ∑ z : {i // s i = false} → Bool,
                signVal (majority (2 * h + 1) (comp z)) := by
            simp only [Nz, Int.cast_sum]
            refine sum_congr rfl fun z _ ↦ by cases majority (2 * h + 1) (comp z) <;> simp
          rw [hcast]
          exact sum_signVal_majority_fiber_pos_iff h s hs1
        have hdiff_e :
            diff e =
              (if #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true} <
                  #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true}
                then (-2 : ℝ) else 2) / (2 : ℝ) ^ m := by
          dsimp only [diff]
          rw [hproj_G_eq, hproj_M_eq, abs_div, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m), ← sub_div, hNz_abs]
          simp only [hNz_pos_iff]
        rw [show (𝔼 x, (|projectionAverage G s x| - |projectionAverage M s x|)) = 𝔼 x, diff x
            from rfl, hexp_diff, hdiff_e]
        have hm2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2pow : (2 : ℝ) ^ (2 * h + 1) = (2 : ℝ) ^ (2 * h - 1) * 4 := by
          have he : 2 * h + 1 = (2 * h - 1) + 2 := by omega
          conv_lhs => rw [he, pow_add]
          norm_num
        rw [h2pow]
        split_ifs <;> field_simp [hm2] <;> ring
  have hber :
      bernoulliAverage q
        (fun s ↦
          (𝔼 x, |projectionAverage (fun x ↦ signVal (gopiCounterexample (2 * h + 1) x)) s x|) -
            𝔼 x, |projectionAverage (fun x ↦ signVal (majority (2 * h + 1) x)) s x|) =
      bernoulliAverage q
        (fun s ↦ (𝔼 x, |projectionAverage G s x|) - 𝔼 x, |projectionAverage M s x|) := rfl
  rw [hber]
  simp_rw [hD]
  let ind (s : BitString (2 * h + 1)) : ℝ :=
    if #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true} <
        #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true}
      then (-1 : ℝ) else 1
  have hind_eq (s : BitString (2 * h + 1)) :
      (if s = (fun _ ↦ false) ∨ s = (fun _ ↦ true) then (0 : ℝ)
        else (1 / (2 : ℝ) ^ (2 * h - 1)) * ind s) =
      (1 / (2 : ℝ) ^ (2 * h - 1)) *
        (ind s + (if s = fun _ ↦ true then (1 : ℝ) else 0) -
          (if s = fun _ ↦ false then (1 : ℝ) else 0)) := by
    by_cases hs0 : s = fun _ ↦ false
    · subst hs0
      have htf : (fun _ : Fin (2 * h + 1) ↦ false) ≠ fun _ ↦ true := fun hc ↦ by
        have := congrFun hc ⟨0, by omega⟩; simp at this
      have hind0 : ind (fun _ ↦ false) = 1 := by simp [ind]
      simp [htf, hind0]
    · by_cases hs1 : s = fun _ ↦ true
      · subst hs1
        have hind1 : ind (fun _ ↦ true) = -1 := by
          have hA : #{i : Fin (2 * h + 1) | i.val ≤ h} = h + 1 := by
            refine (card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (card_range (h + 1))
            · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
              exact mem_range.2 (by omega)
            · intro i₁ _ i₂ _ heq; exact Fin.ext heq
            · intro k hk; rw [mem_range] at hk
              exact ⟨⟨k, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, rfl⟩
          have hB : #{i : Fin (2 * h + 1) | h < i.val} = h := by
            have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * h + 1))))
              (fun i ↦ i.val ≤ h)
            simp only [card_univ, Fintype.card_fin] at hadd
            have h2 : #{i : Fin (2 * h + 1) | h < i.val} =
                #{i : Fin (2 * h + 1) | ¬ i.val ≤ h} := by congr 1; ext i; simp
            omega
          simp only [ind, and_true, hA, hB, Nat.lt_succ_self, ↓reduceIte]
        simp [hs0, hind1]
      · simp [hs0, hs1]
  have hber_ind :
      bernoulliAverage q
        (fun s : BitString (2 * h + 1) ↦
          if s = (fun _ ↦ false) ∨ s = (fun _ ↦ true) then (0 : ℝ)
          else (1 / (2 : ℝ) ^ (2 * h - 1)) *
            (if #{i : Fin (2 * h + 1) | h < i.val ∧ s i = true} <
                #{i : Fin (2 * h + 1) | i.val ≤ h ∧ s i = true}
              then (-1 : ℝ) else 1)) =
      bernoulliAverage q
        (fun s : BitString (2 * h + 1) ↦
          if s = (fun _ ↦ false) ∨ s = (fun _ ↦ true) then (0 : ℝ)
          else (1 / (2 : ℝ) ^ (2 * h - 1)) * ind s) := rfl
  rw [hber_ind]
  simp_rw [hind_eq, bernoulliAverage_const_mul, bernoulliAverage_sub, bernoulliAverage_add]
  have hb_true :
      bernoulliAverage q (fun s : BitString (2 * h + 1) ↦ if s = fun _ ↦ true then (1 : ℝ) else 0) =
        q ^ (2 * h + 1) := by
    simp [bernoulliAverage, bernoulliWeight]
  have hb_false :
      bernoulliAverage q
          (fun s : BitString (2 * h + 1) ↦ if s = fun _ ↦ false then (1 : ℝ) else 0) =
        (1 - q) ^ (2 * h + 1) := by
    simp [bernoulliAverage, bernoulliWeight]
  have hb_ind : bernoulliAverage q ind = (1 - 2 * q) * binomEqProb h q := by
    let F : (Fin (h + 1) ⊕ Fin h → Bool) → ℝ := fun Q ↦ ind (fun i ↦ Q (splitFinOdd h i))
    have hre := bernoulliAverage_reindex (splitFinOdd h) q F
    have hF : ind = fun s ↦ F (fun t ↦ s ((splitFinOdd h).symm t)) := by
      funext s; simp only [F, Equiv.symm_apply_apply]
    rw [hF, hre, bernoulliAverage_sumElim]
    have hpt (P₁ : BitString (h + 1)) (P₂ : BitString h) :
        F (Sum.elim P₁ P₂) = if weight P₂ < weight P₁ then (-1 : ℝ) else 1 := by
      dsimp only [F, ind]
      have hA :
          #{i : Fin (2 * h + 1) | i.val ≤ h ∧ Sum.elim P₁ P₂ (splitFinOdd h i) = true} =
            weight P₁ := by
        rw [weight]
        refine card_bij (fun i hi ↦ ⟨i.val, by simp at hi; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have h1 : splitFinOdd h i = Sum.inl ⟨i.val, by omega⟩ := by simp [splitFinOdd, hi.1]
          rw [h1, Sum.elim_inl] at hi
          exact mem_filter.2 ⟨mem_univ _, hi.2⟩
        · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin (h + 1) → ℕ) heq)
        · intro a ha
          have ha' := (mem_filter.1 ha).2
          refine ⟨⟨a.val, by omega⟩, mem_filter.2 ⟨mem_univ _, by dsimp only; omega, ?_⟩, rfl⟩
          have h1 : splitFinOdd h ⟨a.val, by omega⟩ = Sum.inl a := by
            simp [splitFinOdd, show a.val ≤ h by omega]
          rw [h1, Sum.elim_inl]; exact ha'
      have hB :
          #{i : Fin (2 * h + 1) | h < i.val ∧ Sum.elim P₁ P₂ (splitFinOdd h i) = true} =
            weight P₂ := by
        rw [weight]
        refine card_bij (fun i hi ↦ ⟨i.val - (h + 1), by simp at hi; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have h1 : splitFinOdd h i = Sum.inr ⟨i.val - (h + 1), by omega⟩ := by
            simp [splitFinOdd, show ¬ i.val ≤ h by omega]
          rw [h1, Sum.elim_inr] at hi
          exact mem_filter.2 ⟨mem_univ _, hi.2⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
          have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
        · intro b hb
          have hb' := (mem_filter.1 hb).2
          refine ⟨⟨b.val + (h + 1), by omega⟩,
            mem_filter.2 ⟨mem_univ _, by dsimp only; omega, ?_⟩, ?_⟩
          · have h1 : splitFinOdd h ⟨b.val + (h + 1), by omega⟩ = Sum.inr b := by
              simp [splitFinOdd, show ¬ b.val + (h + 1) ≤ h by omega]
            rw [h1, Sum.elim_inr]; exact hb'
          · ext; dsimp only; omega
      rw [hA, hB]
    simp_rw [hpt]
    exact binom_comp_bernoulliAverage h q
  rw [hb_ind, hb_true, hb_false]
  have hdiv : (2 * h + 1) / 2 = h := by omega
  have he : 2 * h + 1 - 2 = 2 * h - 1 := by omega
  rw [hdiv, he]
  have hne0 : (2 : ℝ) ^ (2 * h - 1) ≠ 0 := by positivity
  field_simp [hne0]

/-- **Theorem `thm:counterexample-formula` (`main.tex:394-401`)**: for all odd `n ≥ 3` and
`q ∈ (0, 1)`,
`2^{n - 2} (Φ_q[g_n] - Φ_q[Maj_n]) = 2^{n - 3} (Stab_{1 - 2q}[Maj_n] - Stab_{1 - 2q}[g_n]) =
(1 - 2q) Pr_{z, z' ~ Bin((n - 1)/2, q)}[z = z'] + q^n - (1 - q)^n`. -/
theorem counterexample_gap_formula {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) (q : ℝ) :
    (2 : ℝ) ^ (n - 2) *
      (erasureCorrelation q (gopiCounterexample n) - erasureCorrelation q (majority n)) =
    (2 : ℝ) ^ (n - 3) *
      (noiseStability (1 - 2 * q) (fun x ↦ signVal (majority n x)) -
        noiseStability (1 - 2 * q) (fun x ↦ signVal (gopiCounterexample n x))) ∧
    (2 : ℝ) ^ (n - 3) *
      (noiseStability (1 - 2 * q) (fun x ↦ signVal (majority n x)) -
        noiseStability (1 - 2 * q) (fun x ↦ signVal (gopiCounterexample n x))) =
      (1 - 2 * q) * binomEqProb (n / 2) q + q ^ n - (1 - q) ^ n := by
  have h1 := erasureCorrelation_counterexample_gap hn hn3 q
  have h2 := noiseStability_counterexample_gap hn hn3 q
  exact ⟨h1.trans h2.symm, h2⟩

/-! ### Main Counterexample Theorem (`thm:main-counterexample`) and Background Corollaries -/

/-- Stronger form of `thm:main-counterexample` with the sharp threshold `4 / ((n - 3)^2 + 8)`. -/
theorem main_counterexample_sharp {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) :
    (IsUnbiased (gopiCounterexample n) ∧ IsPTF 1 (gopiCounterexample n)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 - 2 * (4 / (((n : ℝ) - 3) ^ 2 + 8)) →
      noiseStability ρ (fun x ↦ signVal (gopiCounterexample n x)) <
        noiseStability ρ (fun x ↦ signVal (majority n x))) ∧
    (∀ p : ℝ, 4 / (((n : ℝ) - 3) ^ 2 + 8) < p → p < 1 / 2 →
      erasureCorrelation p (majority n) < erasureCorrelation p (gopiCounterexample n)) := by
  obtain ⟨h, rfl⟩ := hn
  have hh : 2 ≤ h := by omega
  have hdiv : (2 * h + 1) / 2 = h := by omega
  have hthr : 4 / ((((2 * h + 1 : ℕ) : ℝ) - 3) ^ 2 + 8) = 1 / (((h : ℝ) - 1) ^ 2 + 2) := by
    push_cast
    have hd : ((h : ℝ) - 1) ^ 2 + 2 ≠ 0 := by positivity
    have hd2 : (2 * (h : ℝ) + 1 - 3) ^ 2 + 8 = 4 * (((h : ℝ) - 1) ^ 2 + 2) := by ring
    rw [hd2]; field_simp [hd]
  refine ⟨⟨gopiCounterexample_isUnbiased ⟨h, rfl⟩, gopiCounterexample_isPTF_one ⟨h, rfl⟩ hn5⟩,
    ?_, ?_⟩
  · intro ρ hρ0 hρ1
    set q : ℝ := (1 - ρ) / 2
    have hρeq : ρ = 1 - 2 * q := by simp only [q]; ring
    have hq_lo : 1 / (((h : ℝ) - 1) ^ 2 + 2) < q := by rw [← hthr]; dsimp only [q]; linarith
    have hq_hi : q < 1 / 2 := by dsimp only [q]; linarith
    have hgap := binomEqProb_gap_pos hh hq_lo hq_hi
    have hform := noiseStability_counterexample_gap ⟨h, rfl⟩ (by omega) q
    rw [hdiv] at hform
    rw [hρeq]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * h + 1 - 3) := by positivity
    nlinarith
  · intro p hp_lo hp_hi
    have hq_lo : 1 / (((h : ℝ) - 1) ^ 2 + 2) < p := by rw [← hthr]; exact hp_lo
    have hgap := binomEqProb_gap_pos hh hq_lo hp_hi
    have hform := erasureCorrelation_counterexample_gap ⟨h, rfl⟩ (by omega) p
    rw [hdiv] at hform
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * h + 1 - 2) := by positivity
    nlinarith

/-- **Theorem `thm:main-counterexample` (`main.tex:292-299`)**: with
`ε_n = 4 / ((n - 3)^2 + 6)`, the family `g_n = gopiCounterexample n` of unbiased LTFs satisfies,
for all odd `n ≥ 5`:
(i) `Stab_ρ[g_n] < Stab_ρ[Maj_n]` for all `ρ ∈ (0, 1 - 2 ε_n)`, and
(ii) `Φ_p[g_n] > Φ_p[Maj_n]` for all `p ∈ (ε_n, 1 / 2)`. -/
theorem main_counterexample {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) :
    (IsUnbiased (gopiCounterexample n) ∧ IsPTF 1 (gopiCounterexample n)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 - 2 * epsThreshold n →
      noiseStability ρ (fun x ↦ signVal (gopiCounterexample n x)) <
        noiseStability ρ (fun x ↦ signVal (majority n x))) ∧
    (∀ p : ℝ, epsThreshold n < p → p < 1 / 2 →
      erasureCorrelation p (majority n) < erasureCorrelation p (gopiCounterexample n)) := by
  obtain ⟨hLTF, hStab, hPhi⟩ := main_counterexample_sharp hn hn5
  have hlt : 4 / (((n : ℝ) - 3) ^ 2 + 8) < epsThreshold n := by
    rw [epsThreshold_val]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  refine ⟨hLTF, fun ρ hρ0 hρ1 ↦ hStab ρ hρ0 (by linarith),
    fun p hp0 hp1 ↦ hPhi p (lt_trans hlt hp0) hp1⟩

/-- **Theorem `thm:gopi-negative` (Gopi 2013, `main.tex:256-258`)**: for every odd `n ≥ 5`,
there exists `ρ_n > 0` such that `Stab_ρ[g_n] < Stab_ρ[Maj_n]` for all `ρ ∈ (0, ρ_n)`. -/
theorem gopi_negative {n : ℕ} (hn : Odd n) (hn5 : 5 ≤ n) :
    ∃ ρ_n : ℝ, 0 < ρ_n ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ_n →
      noiseStability ρ (fun x ↦ signVal (gopiCounterexample n x)) <
        noiseStability ρ (fun x ↦ signVal (majority n x)) := by
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  have hpos : 0 < 1 - 2 * epsThreshold n := by
    rw [epsThreshold_val]
    have hd : (10 : ℝ) ≤ ((n : ℝ) - 3) ^ 2 + 6 := by nlinarith
    have hle : 4 / (((n : ℝ) - 3) ^ 2 + 6) ≤ 4 / 10 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    linarith
  exact ⟨1 - 2 * epsThreshold n, hpos, (main_counterexample hn hn5).2.1⟩

/-- **Theorem `thm:ix-negative` (Ivanisvili–Xie 2025, `main.tex:280-282`)**: for `n = 5` and
`p = 0.4 = 2 / 5`, there exists an unbiased `f : BooleanFunction 5` with
`Φ_p[f] > Φ_p[Maj_5]`. -/
theorem ivanisvili_xie_negative :
    ∃ f : BooleanFunction 5, IsUnbiased f ∧
      erasureCorrelation (2 / 5) (majority 5) < erasureCorrelation (2 / 5) f := by
  obtain ⟨⟨hunb, _⟩, _, hPhi⟩ := main_counterexample_sharp ⟨2, rfl⟩ (by decide : 5 ≤ 5)
  exact ⟨gopiCounterexample 5, hunb, hPhi (2 / 5) (by norm_num) (by norm_num)⟩

/-- Refutation of the original Majority is Least Stable conjecture (`main.tex:242-244`). -/
theorem not_mlsConjecture : ¬ MLSConjecture := by
  intro hMLS
  rw [mlsConjecture_iff] at hMLS
  obtain ⟨⟨hunb, hltf⟩, hStab, _⟩ := main_counterexample (n := 5) ⟨2, rfl⟩ (by decide : 5 ≤ 5)
  have hlt := hStab (1 / 10) (by norm_num) (by rw [epsThreshold_val]; norm_num)
  have hle := hMLS 5 ⟨2, rfl⟩ (gopiCounterexample 5) hunb hltf (1 / 10) (by norm_num) (by norm_num)
  linarith

/-- Refutation of the original NICD for Erasures conjecture (`main.tex:273-275`). -/
theorem not_nicdeConjecture : ¬ NICDEConjecture := by
  intro hNICD
  rw [nicdeConjecture_iff] at hNICD
  obtain ⟨f, hunb, hlt⟩ := ivanisvili_xie_negative
  have hle := hNICD 5 ⟨2, rfl⟩ f hunb (2 / 5) (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2604_06590
