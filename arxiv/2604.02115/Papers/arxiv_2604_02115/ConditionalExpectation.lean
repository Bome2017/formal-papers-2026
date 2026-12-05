module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# Method of Conditional Expectations

This module formalizes the method of conditional expectations from Section 5 of Gang Yang and
Yaping Mao, *Complete Resolution of the Butler--Costello--Graham Conjecture on Monochromatic
Constellations* (`arXiv:2604.02115`), under standard Lean axioms.

## Main declarations

* `prodExpectation`: expectation of a real-valued function under a finite product of discrete
  probability mass functions.
* `prefixCondExp`, `prefixCondExp_zero`, `prefixCondExp_self`, `prefixCondExp_eq_sum_update`,
  `exists_step_prefixCondExp_le`, `exists_decreasing_condExp_pmf`: prefix conditional expectation
  for finite product distributions, the one-coordinate convex-combination step, and sequential
  selection of a realization with nonincreasing conditional expectations.
* `marginalPMF`, `condExpPrefix`, `integral_comp_eq_sum_pi_of_iIndepFun`,
  `condExpPrefix_zero_eq_integral`, `setIntegral_condExpPrefix`,
  `exists_realization_le_integral_of_iIndepFun`, `exists_sample_le_integral_of_iIndepFun`:
  general measure-theoretic formulation for finitely valued independent random variables
  `ProbabilityTheory.iIndepFun`.
* `exists_coloring_le_sum_prod`, `exists_Icc_coloring_le_sum_prod`: finite-index two-coloring
  specializations for product distributions on `I → ℤˣ` and `(Finset.Icc 1 n) → ℤˣ`.

## Source correspondence

* Method of conditional expectations (`lem:cond-exp`): Section 5 of
  `Ramsey_Minimal_Graphs.tex` (`exists_decreasing_condExp_pmf`,
  `integral_comp_eq_sum_pi_of_iIndepFun`, `exists_realization_le_integral_of_iIndepFun`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_02115

open MeasureTheory

/-! ### Product-PMF Conditional Expectation -/

section DiscretePMF

private theorem sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑ a : α, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), htsum, ENNReal.toReal_one]

/-- Expectation of `F : (∀ i, β i) → ℝ` with respect to a product of finite-support `PMF`s. -/
@[expose] noncomputable def prodExpectation {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) : ℝ :=
  ∑ x : ∀ i, β i, (∏ i, (P i (x i)).toReal) * F x

theorem prodExpectation_def {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) :
    prodExpectation P F = ∑ x : ∀ i, β i, (∏ i, (P i (x i)).toReal) * F x := rfl

/-- Conditional expectation of `F` under the product distribution `P`, fixing coordinates
`i.1 < m` to `x i` and averaging over coordinates `i.1 ≥ m`. -/
@[expose] noncomputable def prefixCondExp {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) (m : ℕ) (_hm : m ≤ n) (x : ∀ i, β i) : ℝ :=
  ∑ z : ∀ i : {i : Fin n // m ≤ i.1}, β i.1,
    (∏ i : {i : Fin n // m ≤ i.1}, (P i.1 (z i)).toReal) *
      F (fun i ↦ if h : i.1 < m then x i else z ⟨i, Nat.le_of_not_lt h⟩)

theorem prefixCondExp_def {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) (m : ℕ) (hm : m ≤ n) (x : ∀ i, β i) :
    prefixCondExp P F m hm x =
      ∑ z : ∀ i : {i : Fin n // m ≤ i.1}, β i.1,
        (∏ i : {i : Fin n // m ≤ i.1}, (P i.1 (z i)).toReal) *
          F (fun i ↦ if h : i.1 < m then x i else z ⟨i, Nat.le_of_not_lt h⟩) := rfl

/-- `prefixCondExp` at level `m` depends only on coordinates `i.1 < m` of `x`. -/
theorem prefixCondExp_congr_lt {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) {m : ℕ} (hm : m ≤ n) {x x' : ∀ i, β i}
    (hx : ∀ i : Fin n, i.1 < m → x i = x' i) :
    prefixCondExp P F m hm x = prefixCondExp P F m hm x' := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 2
  funext i
  split_ifs with h
  · exact hx i h
  · rfl

/-- Full-space sum representation of `prefixCondExp` obtained by indicator restriction to tuples
agreeing with `x` on coordinates `i.1 < m`. -/
theorem prefixCondExp_eq_sum_ite {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ)
    (m : ℕ) (hm : m ≤ n) (x : ∀ i, β i) :
    prefixCondExp P F m hm x =
      ∑ y : ∀ i, β i,
        if ∀ i : Fin n, i.1 < m → y i = x i then
          (∏ i : Fin n, if i.1 < m then 1 else (P i (y i)).toReal) * F y
        else 0 := by
  rw [prefixCondExp_def, ← Finset.sum_filter]
  let g : (∀ i : {i : Fin n // m ≤ i.1}, β i.1) → (∀ i, β i) :=
    fun z i ↦ if h : i.1 < m then x i else z ⟨i, Nat.le_of_not_lt h⟩
  refine Finset.sum_bij (fun z _ ↦ g z)
    (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [g, hi]⟩)
    (fun z₁ _ z₂ _ h ↦ by
      funext ⟨i, hi⟩
      have hnot : ¬ i.1 < m := Nat.not_lt.mpr hi
      have hi_eq := congrFun h i
      simpa [g, hnot] using hi_eq)
    (fun y hy ↦ by
      have hy' := (Finset.mem_filter.mp hy).2
      refine ⟨fun i ↦ y i.1, Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i.1 < m
      · simp [g, hi, (hy' i hi).symm]
      · simp [g, hi])
    (fun z _ ↦ ?_)
  congr 1
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m),
      (if i.1 < m then (1 : ℝ) else (P i (g z i)).toReal) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have him : i.1 < m := (Finset.mem_filter.mp hi).2
    simp [him]
  rw [h1, one_mul]
  refine Finset.prod_bij (fun i hi ↦ (⟨i, Nat.le_of_not_lt (Finset.mem_filter.mp hi).2⟩ :
      {i : Fin n // m ≤ i.1}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr j.2⟩, rfl⟩)
    (fun i hi ↦ ?_)
  have hnot : ¬ i.1 < m := (Finset.mem_filter.mp hi).2
  simp [g, hnot]

/-- At `m = 0`, `prefixCondExp` equals the unconditional product expectation `prodExpectation`. -/
@[simp]
theorem prefixCondExp_zero {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) (x : ∀ i, β i) :
    prefixCondExp P F 0 (Nat.zero_le n) x = prodExpectation P F := by
  classical
  rw [prefixCondExp_eq_sum_ite, prodExpectation_def]
  simp

/-- At `m = n`, all coordinates are fixed, so `prefixCondExp` equals `F x`. -/
@[simp]
theorem prefixCondExp_self {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) (x : ∀ i, β i) :
    prefixCondExp P F n le_rfl x = F x := by
  classical
  rw [prefixCondExp_eq_sum_ite]
  have hsum : ∑ y : ∀ i, β i,
      (if ∀ i : Fin n, i.1 < n → y i = x i then
        (∏ i : Fin n, if i.1 < n then (1 : ℝ) else (P i (y i)).toReal) * F y
      else 0) = ∑ y : ∀ i, β i, if y = x then F y else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have heq : (∀ i : Fin n, i.1 < n → y i = x i) ↔ y = x :=
      ⟨fun h ↦ funext fun i ↦ h i i.isLt, fun h i _ ↦ congrFun h i⟩
    have hprod : (∏ i : Fin n, if i.1 < n then (1 : ℝ) else (P i (y i)).toReal) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [i.isLt]
    rw [hprod, one_mul]
    exact if_congr heq rfl rfl
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- At step `m < n`, `prefixCondExp` at level `m` is the `P ⟨m, hm⟩`-average of
`prefixCondExp` at level `m + 1` as coordinate `⟨m, hm⟩` varies. -/
theorem prefixCondExp_eq_sum_update {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) {m : ℕ} (hm : m < n) (x : ∀ i, β i) :
    prefixCondExp P F m hm.le x =
      ∑ v : β ⟨m, hm⟩,
        (P ⟨m, hm⟩ v).toReal * prefixCondExp P F (m + 1) hm (Function.update x ⟨m, hm⟩ v) := by
  classical
  rw [prefixCondExp_eq_sum_ite]
  simp_rw [prefixCondExp_eq_sum_ite, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : ∀ v : β ⟨m, hm⟩,
      (∀ i : Fin n, i.1 < m + 1 → y i = Function.update x ⟨m, hm⟩ v i) ↔
        (∀ i : Fin n, i.1 < m → y i = x i) ∧ v = y ⟨m, hm⟩ := by
    intro v
    constructor
    · intro hy
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl m hi
        simpa [Function.update_of_ne hne] using hy i (Nat.lt_succ_of_lt hi)
      · have hym := hy ⟨m, hm⟩ (Nat.lt_succ_self m)
        simpa using hym.symm
    · rintro ⟨hy, rfl⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | him
      · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl m him
        rw [Function.update_of_ne hne]
        exact hy i him
      · have him' : i = ⟨m, hm⟩ := Fin.ext him
        subst him'
        simp
  by_cases hlt : ∀ i : Fin n, i.1 < m → y i = x i
  · have hrhs : ∑ v : β ⟨m, hm⟩,
        (P ⟨m, hm⟩ v).toReal *
          (if ∀ i : Fin n, i.1 < m + 1 → y i = Function.update x ⟨m, hm⟩ v i then
            (∏ i : Fin n, if i.1 < m + 1 then (1 : ℝ) else (P i (y i)).toReal) * F y
          else 0) =
        (P ⟨m, hm⟩ (y ⟨m, hm⟩)).toReal *
          ((∏ i : Fin n, if i.1 < m + 1 then (1 : ℝ) else (P i (y i)).toReal) * F y) := by
      have hterm : ∀ v : β ⟨m, hm⟩,
          (P ⟨m, hm⟩ v).toReal *
            (if ∀ i : Fin n, i.1 < m + 1 → y i = Function.update x ⟨m, hm⟩ v i then
              (∏ i : Fin n, if i.1 < m + 1 then (1 : ℝ) else (P i (y i)).toReal) * F y
            else 0) =
          if v = y ⟨m, hm⟩ then
            (P ⟨m, hm⟩ v).toReal *
              ((∏ i : Fin n, if i.1 < m + 1 then (1 : ℝ) else (P i (y i)).toReal) * F y)
          else 0 := fun v ↦ by
        by_cases hv : v = y ⟨m, hm⟩
        · have hcond : ∀ i : Fin n, i.1 < m + 1 → y i = Function.update x ⟨m, hm⟩ v i :=
            (hiff v).mpr ⟨hlt, hv⟩
          split_ifs
          rfl
        · have hcond : ¬ ∀ i : Fin n, i.1 < m + 1 → y i = Function.update x ⟨m, hm⟩ v i :=
            fun h ↦ hv ((hiff v).mp h).2
          split_ifs
          exact mul_zero _
      simp_rw [hterm, Finset.sum_ite_eq']
      simp
    rw [hrhs]
    have hlt_lhs : (if ∀ i : Fin n, i.1 < m → y i = x i then
        (∏ i : Fin n, if i.1 < m then (1 : ℝ) else (P i (y i)).toReal) * F y else 0) =
        (∏ i : Fin n, if i.1 < m then (1 : ℝ) else (P i (y i)).toReal) * F y := by
      split_ifs
      rfl
    rw [hlt_lhs, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ if i.1 < m then (1 : ℝ) else (P i (y i)).toReal)
        (Finset.mem_univ ⟨m, hm⟩),
      ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ if i.1 < m + 1 then (1 : ℝ) else (P i (y i)).toReal)
        (Finset.mem_univ ⟨m, hm⟩)]
    have hlt_true : (⟨m, hm⟩ : Fin n).1 < m + 1 := Nat.lt_succ_self m
    have herase : ∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
        (if i.1 < m then (1 : ℝ) else (P i (y i)).toReal) =
      ∏ i ∈ Finset.univ.erase ⟨m, hm⟩,
        (if i.1 < m + 1 then (1 : ℝ) else (P i (y i)).toReal) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ ⟨m, hm⟩ := (Finset.mem_erase.mp hi).1
      have hval_ne : i.1 ≠ m := fun h ↦ hne (Fin.ext h)
      have hcmp : i.1 < m ↔ i.1 < m + 1 := by omega
      simp [hcmp]
    simp [hlt_true, herase]
  · have hlt_lhs : (if ∀ i : Fin n, i.1 < m → y i = x i then
        (∏ i : Fin n, if i.1 < m then (1 : ℝ) else (P i (y i)).toReal) * F y else 0) = 0 := by
      split_ifs
      rfl
    rw [hlt_lhs]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hfalse : ¬ ∀ i : Fin n, i.1 < m + 1 → y i = Function.update x ⟨m, hm⟩ v i := by
      rw [hiff v]
      exact fun h ↦ hlt h.1
    split_ifs
    exact mul_zero _

/-- One-step selection: given `m < n` and any prefix configuration `x`, there exists a value
`v : β ⟨m, hm⟩` in the support of `P ⟨m, hm⟩` that does not increase `prefixCondExp`. -/
theorem exists_step_prefixCondExp_le {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) {m : ℕ} (hm : m < n) (x : ∀ i, β i) :
    ∃ v : β ⟨m, hm⟩,
      P ⟨m, hm⟩ v ≠ 0 ∧
      prefixCondExp P F (m + 1) hm (Function.update x ⟨m, hm⟩ v) ≤
        prefixCondExp P F m hm.le x := by
  by_contra h
  push Not at h
  obtain ⟨v₀, hv₀⟩ := (P ⟨m, hm⟩).support_nonempty
  have hv₀_ne : P ⟨m, hm⟩ v₀ ≠ 0 := (P ⟨m, hm⟩).mem_support_iff v₀ |>.mp hv₀
  have hstrict :
      ∑ v : β ⟨m, hm⟩, (P ⟨m, hm⟩ v).toReal * prefixCondExp P F m hm.le x <
        ∑ v : β ⟨m, hm⟩, (P ⟨m, hm⟩ v).toReal *
          prefixCondExp P F (m + 1) hm (Function.update x ⟨m, hm⟩ v) := by
    refine Finset.sum_lt_sum ?_ ⟨v₀, Finset.mem_univ v₀, ?_⟩
    · intro v _
      by_cases hv : P ⟨m, hm⟩ v = 0
      · simp [hv]
      · exact mul_le_mul_of_nonneg_left (h v hv).le ENNReal.toReal_nonneg
    · have hw_pos : 0 < (P ⟨m, hm⟩ v₀).toReal :=
        ENNReal.toReal_pos hv₀_ne ((P ⟨m, hm⟩).apply_ne_top v₀)
      exact mul_lt_mul_of_pos_left (h v₀ hv₀_ne) hw_pos
  rw [← Finset.sum_mul, sum_pmf_toReal, one_mul, ← prefixCondExp_eq_sum_update] at hstrict
  exact lt_irrefl _ hstrict

/-- Method of conditional expectations for a finite product of `PMF`s: there exists a realization
`x` in the product support along which all prefix conditional expectations are nonincreasing, and in
particular `F x ≤ prodExpectation P F`. -/
theorem exists_decreasing_condExp_pmf {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)]
    (P : ∀ i, PMF (β i)) (F : (∀ i, β i) → ℝ) :
    ∃ x : ∀ i, β i,
      (∀ i, P i (x i) ≠ 0) ∧
      (∀ m (hm : m < n),
        prefixCondExp P F (m + 1) hm x ≤ prefixCondExp P F m hm.le x) ∧
      F x ≤ prodExpectation P F := by
  have hex₀ : ∀ i : Fin n, ∃ b : β i, P i b ≠ 0 := fun i ↦ (P i).support_nonempty
  choose x₀ hx₀ using hex₀
  have hprefix : ∀ k (hk : k ≤ n), ∃ x : ∀ i, β i,
      (∀ i, P i (x i) ≠ 0) ∧
      ∀ m (hm : m < k),
        prefixCondExp P F (m + 1) (Nat.lt_of_lt_of_le hm hk) x ≤
          prefixCondExp P F m (hm.le.trans hk) x := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨x₀, hx₀, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hx_supp, hx_mono⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < n := hk
      obtain ⟨v, hv_ne, hv_le⟩ := exists_step_prefixCondExp_le P F hk_lt x
      refine ⟨Function.update x ⟨k, hk_lt⟩ v, fun i ↦ ?_, fun m hm ↦ ?_⟩
      · by_cases hi : i = ⟨k, hk_lt⟩
        · subst hi; simpa using hv_ne
        · rw [Function.update_of_ne hi]; exact hx_supp i
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmk | hmk
        · have hcongr1 :
              prefixCondExp P F (m + 1) (Nat.lt_of_lt_of_le hm hk)
                  (Function.update x ⟨k, hk_lt⟩ v) =
                prefixCondExp P F (m + 1) (Nat.lt_of_lt_of_le hmk (Nat.le_of_succ_le hk)) x := by
            refine prefixCondExp_congr_lt P F _ fun i hi ↦ ?_
            have hne : i ≠ ⟨k, hk_lt⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            exact Function.update_of_ne hne v x
          have hcongr0 :
              prefixCondExp P F m (hm.le.trans hk) (Function.update x ⟨k, hk_lt⟩ v) =
                prefixCondExp P F m (hmk.le.trans (Nat.le_of_succ_le hk)) x := by
            refine prefixCondExp_congr_lt P F _ fun i hi ↦ ?_
            have hne : i ≠ ⟨k, hk_lt⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            exact Function.update_of_ne hne v x
          rw [hcongr1, hcongr0]
          exact hx_mono m hmk
        · subst hmk
          have hcongr0 :
              prefixCondExp P F m (hm.le.trans hk) (Function.update x ⟨m, hk_lt⟩ v) =
                prefixCondExp P F m hk_lt.le x := by
            refine prefixCondExp_congr_lt P F _ fun i hi ↦ ?_
            have hne : i ≠ ⟨m, hk_lt⟩ := Fin.ne_of_val_ne (by dsimp; omega)
            exact Function.update_of_ne hne v x
          rw [hcongr0]
          exact hv_le
  obtain ⟨x, hx_supp, hx_mono⟩ := hprefix n le_rfl
  have hle_zero : ∀ m (hm : m ≤ n), prefixCondExp P F m hm x ≤ prodExpectation P F := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [prefixCondExp_zero]
    | succ m ih =>
      intro hm
      exact (hx_mono m hm).trans (ih (Nat.le_of_succ_le hm))
  exact ⟨x, hx_supp, hx_mono, by simpa [prefixCondExp_self] using hle_zero n le_rfl⟩

end DiscretePMF

/-! ### Measure-Theoretic Form for Finitely Valued Independent Random Variables -/

section IndependentRandomVariables

/-- Empirical marginal `PMF` of a measurable random variable `X i` with finite range under a
probability measure `μ`. -/
@[expose] noncomputable def marginalPMF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (i : Fin n) :
    PMF ↥(hX_fin i).toFinset :=
  PMF.ofFintype (fun a ↦ μ (X i ⁻¹' {a.1})) (by
    classical
    have hdisj : ((Finset.univ : Finset ↥(hX_fin i).toFinset) :
        Set ↥(hX_fin i).toFinset).PairwiseDisjoint (fun a ↦ X i ⁻¹' {a.1}) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωa hωb
      exact hab (Subtype.ext (hωa.symm.trans hωb))
    have hunion : (⋃ a ∈ (Finset.univ : Finset ↥(hX_fin i).toFinset),
        X i ⁻¹' {a.1}) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iUnion₂.mpr
        ⟨⟨X i ω, (hX_fin i).mem_toFinset.mpr ⟨ω, rfl⟩⟩, Finset.mem_univ _, rfl⟩
    rw [← MeasureTheory.measure_biUnion_finset hdisj
      (fun a _ ↦ (hX_meas i) (MeasurableSet.singleton a.1)), hunion,
      MeasureTheory.measure_univ])

@[simp]
theorem marginalPMF_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (i : Fin n)
    (a : ↥(hX_fin i).toFinset) :
    marginalPMF μ hX_meas hX_fin i a = μ (X i ⁻¹' {a.1}) := rfl

theorem marginalPMF_toReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (i : Fin n)
    (a : ↥(hX_fin i).toFinset) :
    (marginalPMF μ hX_meas hX_fin i a).toReal = μ.real (X i ⁻¹' {a.1}) := rfl

/-- Prefix conditional expectation of `F(X₁, ..., Xₙ)` given `X_i = x_i` for `i.1 < m`, defined
via the empirical marginals `μ.real (X i ⁻¹' {·})` on the finite ranges of `X`. -/
@[expose] noncomputable def condExpPrefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {α : Fin n → Type*} (X : ∀ i, Ω → α i)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (F : (∀ i, α i) → ℝ)
    (m : ℕ) (_hm : m ≤ n) (x : ∀ i, α i) : ℝ :=
  ∑ z : ∀ i : {i : Fin n // m ≤ i.1}, ↥(hX_fin i.1).toFinset,
    (∏ i : {i : Fin n // m ≤ i.1}, μ.real (X i.1 ⁻¹' {(z i).1})) *
      F (fun i ↦ if h : i.1 < m then x i else (z ⟨i, Nat.le_of_not_lt h⟩).1)

theorem condExpPrefix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {α : Fin n → Type*} (X : ∀ i, Ω → α i)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (F : (∀ i, α i) → ℝ)
    (m : ℕ) (hm : m ≤ n) (x : ∀ i, α i) :
    condExpPrefix μ X hX_fin F m hm x =
      ∑ z : ∀ i : {i : Fin n // m ≤ i.1}, ↥(hX_fin i.1).toFinset,
        (∏ i : {i : Fin n // m ≤ i.1}, μ.real (X i.1 ⁻¹' {(z i).1})) *
          F (fun i ↦ if h : i.1 < m then x i else (z ⟨i, Nat.le_of_not_lt h⟩).1) := rfl

/-- `condExpPrefix` at level `m` depends only on coordinates `i.1 < m` of `x`. -/
theorem condExpPrefix_congr_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {α : Fin n → Type*} (X : ∀ i, Ω → α i)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (F : (∀ i, α i) → ℝ)
    {m : ℕ} (hm : m ≤ n) {x x' : ∀ i, α i} (hx : ∀ i : Fin n, i.1 < m → x i = x' i) :
    condExpPrefix μ X hX_fin F m hm x = condExpPrefix μ X hX_fin F m hm x' := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 2
  funext i
  split_ifs with h
  · exact hx i h
  · rfl

/-- At `m = 0`, `condExpPrefix` equals the unconditional finite-product sum over the ranges of
`X`. -/
theorem condExpPrefix_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {α : Fin n → Type*} (X : ∀ i, Ω → α i)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (F : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    condExpPrefix μ X hX_fin F 0 (Nat.zero_le n) x =
      ∑ y : ∀ i, ↥(hX_fin i).toFinset,
        (∏ i, μ.real (X i ⁻¹' {(y i).1})) * F (fun i ↦ (y i).1) := by
  rw [condExpPrefix_def]
  let e : (∀ i : {i : Fin n // 0 ≤ i.1}, ↥(hX_fin i.1).toFinset) ≃
      (∀ i : Fin n, ↥(hX_fin i).toFinset) :=
    { toFun := fun z i ↦ z ⟨i, Nat.zero_le i.1⟩
      invFun := fun y i ↦ y i.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hprod : ∏ i : {i : Fin n // 0 ≤ i.1}, μ.real (X i.1 ⁻¹' {(z i).1}) =
      ∏ i : Fin n, μ.real (X i ⁻¹' {(e z i).1}) :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun i : Fin n ↦ Nat.zero_le i.1) _ _ fun _ ↦ rfl
  have harg : (fun i : Fin n ↦
      if h : i.1 < 0 then x i else (z ⟨i, Nat.le_of_not_lt h⟩).1) =
      fun i : Fin n ↦ (e z i).1 := by
    funext i
    simp [e]
  rw [hprod, harg]

/-- At `m = n`, `condExpPrefix` fixes every coordinate and reduces to `F x`. -/
@[simp]
theorem condExpPrefix_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {α : Fin n → Type*} (X : ∀ i, Ω → α i)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (F : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    condExpPrefix μ X hX_fin F n le_rfl x = F x := by
  rw [condExpPrefix_def]
  let z₀ : ∀ i : {i : Fin n // n ≤ i.1}, ↥(hX_fin i.1).toFinset :=
    fun i ↦ absurd i.2 (Nat.not_le.mpr i.1.isLt)
  rw [Finset.sum_eq_single z₀ (fun z _ hz ↦ False.elim <| hz <|
      funext fun i ↦ absurd i.2 (Nat.not_le.mpr i.1.isLt)) (fun h ↦ absurd (Finset.mem_univ z₀) h)]
  have hempty : (Finset.univ : Finset {i : Fin n // n ≤ i.1}) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.2 (Nat.not_le.mpr i.1.isLt)
  have harg : (fun i : Fin n ↦
      if h : i.1 < n then x i else (z₀ ⟨i, Nat.le_of_not_lt h⟩).1) = x := by
    funext i
    simp [i.isLt]
  rw [harg]
  simp [hempty]

/-- Identification of `condExpPrefix` on range-valued tuples with `prefixCondExp` of the
empirical marginal `PMF`s. -/
theorem condExpPrefix_eq_prefixCondExp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_fin : ∀ i, Set.Finite (Set.range (X i))) (F : (∀ i, α i) → ℝ)
    (m : ℕ) (hm : m ≤ n) (x : ∀ i, ↥(hX_fin i).toFinset) :
    condExpPrefix μ X hX_fin F m hm (fun i ↦ (x i).1) =
      prefixCondExp (marginalPMF μ hX_meas hX_fin) (fun y ↦ F (fun i ↦ (y i).1)) m hm x := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 2
  funext i
  by_cases h : i.1 < m <;> simp [h]

/-- Integral identity for a function of finitely valued independent random variables via the
product law `hX_indep.map_fun_eq_pi_map`. -/
theorem integral_comp_eq_sum_pi_of_iIndepFun
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i)))
    (F : (∀ i, α i) → ℝ) (hF_int : Integrable (fun ω ↦ F (fun i ↦ X i ω)) μ) :
    ∫ ω, F (fun i ↦ X i ω) ∂μ =
      ∑ x : ∀ i, ↥(hX_fin i).toFinset,
        (∏ i, μ.real (X i ⁻¹' {(x i).1})) * F (fun i ↦ (x i).1) := by
  classical
  let Φ : Ω → (∀ i, α i) := fun ω i ↦ X i ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX_meas
  let S : Finset (∀ i, α i) := Fintype.piFinset (fun i ↦ (hX_fin i).toFinset)
  let F_fin : (∀ i, α i) → ℝ := ∑ y ∈ S, Set.indicator {y} (fun _ ↦ F y)
  have hF_fin_eq : ∀ x, F_fin x = if x ∈ S then F x else 0 := fun x ↦ by
    dsimp only [F_fin]
    rw [Finset.sum_apply]
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ Set.indicator_of_notMem (by simp [hyx.symm]) _)
        (fun hnx ↦ absurd hx hnx), Set.indicator_of_mem (Set.mem_singleton x)]
      simp [hx]
    · rw [Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem (fun hxy ↦
        hx (by rwa [Set.mem_singleton_iff.mp hxy])) _]
      simp [hx]
  have hF_fin_comp : ∀ ω, F_fin (Φ ω) = F (Φ ω) := fun ω ↦ by
    have hmem : Φ ω ∈ S :=
      Fintype.mem_piFinset.mpr fun i ↦ (hX_fin i).mem_toFinset.mpr ⟨ω, rfl⟩
    simp [hF_fin_eq, hmem]
  have hF_fin_smeas : StronglyMeasurable F_fin :=
    Finset.stronglyMeasurable_sum S fun y _ ↦
      stronglyMeasurable_const.indicator (MeasurableSet.singleton y)
  have hF_fin_int_map : Integrable F_fin (μ.map Φ) :=
    (integrable_map_measure hF_fin_smeas.aestronglyMeasurable hΦ_meas.aemeasurable).mpr
      (by simpa [Function.comp_def, hF_fin_comp] using hF_int)
  have hmap : μ.map Φ = Measure.pi (fun i ↦ μ.map (X i)) :=
    hX_indep.map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)
  have hF_fin_int_pi : Integrable F_fin (Measure.pi (fun i ↦ μ.map (X i))) :=
    hmap ▸ hF_fin_int_map
  have hint_eq : ∫ ω, F (Φ ω) ∂μ = ∑ x ∈ S, (∏ i, μ.real (X i ⁻¹' {x i})) * F x := by
    calc ∫ ω, F (Φ ω) ∂μ
        = ∫ ω, F_fin (Φ ω) ∂μ := by simp_rw [hF_fin_comp]
      _ = ∫ x, F_fin x ∂(μ.map Φ) :=
          (integral_map hΦ_meas.aemeasurable hF_fin_smeas.aestronglyMeasurable).symm
      _ = ∫ x, F_fin x ∂(Measure.pi (fun i ↦ μ.map (X i))) := by rw [hmap]
      _ = ∫ x in (S : Set (∀ i, α i)), F_fin x ∂(Measure.pi (fun i ↦ μ.map (X i))) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          have hx' : x ∉ S := by simpa using hx
          simp [hF_fin_eq, hx']
      _ = ∑ x ∈ S, (Measure.pi (fun i ↦ μ.map (X i))).real {x} • F_fin x :=
          setIntegral_finset S hF_fin_int_pi.integrableOn
      _ = ∑ x ∈ S, (∏ i, μ.real (X i ⁻¹' {x i})) * F x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hF_fin_eq, smul_eq_mul]
          split_ifs
          congr 1
          rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [measureReal_def, Measure.map_apply (hX_meas i) (MeasurableSet.singleton (x i))]
  rw [hint_eq, ← Finset.sum_coe_sort S]
  let e : (∀ i, ↥(hX_fin i).toFinset) ≃ ↥S :=
    { toFun := fun y ↦ ⟨fun i ↦ (y i).1, Fintype.mem_piFinset.mpr fun i ↦ (y i).2⟩
      invFun := fun x i ↦ ⟨x.1 i, Fintype.mem_piFinset.mp x.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- At `m = 0`, `condExpPrefix` equals the expectation `∫ ω, F (fun i ↦ X i ω) ∂μ`. -/
theorem condExpPrefix_zero_eq_integral
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i)))
    (F : (∀ i, α i) → ℝ) (hF_int : Integrable (fun ω ↦ F (fun i ↦ X i ω)) μ) (x : ∀ i, α i) :
    condExpPrefix μ X hX_fin F 0 (Nat.zero_le n) x = ∫ ω, F (fun i ↦ X i ω) ∂μ := by
  rw [condExpPrefix_zero, integral_comp_eq_sum_pi_of_iIndepFun Ω μ hX_meas hX_indep hX_fin F hF_int]

/-- Conditional-expectation identity connecting `condExpPrefix` to the set integral on the
prefix cylinder event `{ω | ∀ i : Fin n, i.1 < m → X i ω = x i}`. -/
theorem setIntegral_condExpPrefix
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i)))
    (F : (∀ i, α i) → ℝ) (hF_int : Integrable (fun ω ↦ F (fun i ↦ X i ω)) μ)
    {m : ℕ} (hm : m ≤ n) (x : ∀ i, α i) :
    ∫ ω in {ω | ∀ i : Fin n, i.1 < m → X i ω = x i}, F (fun i ↦ X i ω) ∂μ =
      μ.real {ω | ∀ i : Fin n, i.1 < m → X i ω = x i} *
        condExpPrefix μ X hX_fin F m hm x := by
  classical
  let E : Set Ω := {ω | ∀ i : Fin n, i.1 < m → X i ω = x i}
  have hE_eq : E = ⋂ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), X i ⁻¹' {x i} := by
    ext ω
    simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact Finset.measurableSet_biInter _ fun i _ ↦
      (hX_meas i) (MeasurableSet.singleton (x i))
  let G : (∀ i, α i) → ℝ := fun y ↦ if ∀ i : Fin n, i.1 < m → y i = x i then F y else 0
  have hG_eq : ∀ ω, E.indicator (fun ω ↦ F (fun i ↦ X i ω)) ω = G (fun i ↦ X i ω) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; dsimp only [G]; split_ifs with h
      · rfl
      · exact absurd hω h
    · rw [Set.indicator_of_notMem hω]; dsimp only [G]; split_ifs with h
      · exact absurd h hω
      · rfl
  have hG_int : Integrable (fun ω ↦ G (fun i ↦ X i ω)) μ := by
    simp_rw [← hG_eq]
    exact hF_int.indicator hE_meas
  have hint := integral_comp_eq_sum_pi_of_iIndepFun Ω μ hX_meas hX_indep hX_fin G hG_int
  rw [← integral_indicator hE_meas]
  simp_rw [hG_eq]
  rw [hint]
  by_cases hrange : ∀ i : Fin n, i.1 < m → x i ∈ Set.range (X i)
  · have hμE : μ.real E =
        ∏ i : {i : Fin n // i.1 < m}, μ.real (X i.1 ⁻¹' {x i.1}) := by
      have hmeas_indep : μ E =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m), μ (X i ⁻¹' {x i}) := by
        rw [hE_eq]
        exact hX_indep.meas_biInter fun i _ ↦ ⟨{x i}, MeasurableSet.singleton (x i), rfl⟩
      rw [measureReal_def, hmeas_indep, ENNReal.toReal_prod]
      refine (Finset.prod_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ :
          {i : Fin n // i.1 < m}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ ↦ rfl))
    let hx_sub : ∀ i : {i : Fin n // i.1 < m}, (hX_fin i.1).toFinset :=
      fun i ↦ ⟨x i.1, (hX_fin i.1).mem_toFinset.mpr (hrange i.1 i.2)⟩
    let φ : (∀ i : {i : Fin n // m ≤ i.1}, ↥(hX_fin i.1).toFinset) →
        (∀ i : Fin n, ↥(hX_fin i).toFinset) :=
      fun z i ↦ if h : i.1 < m then hx_sub ⟨i, h⟩ else z ⟨i, Nat.le_of_not_lt h⟩
    have hsplit : ∑ y : ∀ i, ↥(hX_fin i).toFinset,
        (∏ i, μ.real (X i ⁻¹' {(y i).1})) * G (fun i ↦ (y i).1) =
        ∑ z : ∀ i : {i : Fin n // m ≤ i.1}, ↥(hX_fin i.1).toFinset,
          (∏ i, μ.real (X i ⁻¹' {(φ z i).1})) * F (fun i ↦ (φ z i).1) := by
      rw [show (∑ y : ∀ i, ↥(hX_fin i).toFinset,
          (∏ i, μ.real (X i ⁻¹' {(y i).1})) * G (fun i ↦ (y i).1)) =
        ∑ y ∈ Finset.univ.filter (fun y : ∀ i, ↥(hX_fin i).toFinset ↦
            ∀ i : Fin n, i.1 < m → (y i).1 = x i),
          (∏ i, μ.real (X i ⁻¹' {(y i).1})) * F (fun i ↦ (y i).1) from by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [G]
        split_ifs <;> simp]
      symm
      refine Finset.sum_bij (fun z _ ↦ φ z)
        (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by simp [φ, hi]; rfl⟩)
        (fun z₁ _ z₂ _ h ↦ by
          funext ⟨i, hi⟩
          have hnot : ¬ i.1 < m := Nat.not_lt.mpr hi
          have hi_eq := congrFun h i
          simpa [φ, hnot] using hi_eq)
        (fun y hy ↦ by
          have hy' := (Finset.mem_filter.mp hy).2
          refine ⟨fun i ↦ y i.1, Finset.mem_univ _, funext fun i ↦ ?_⟩
          by_cases hi : i.1 < m
          · dsimp only [φ]; split_ifs; exact Subtype.ext (hy' i hi).symm
          · simp [φ, hi])
        (fun _ _ ↦ rfl)
    rw [hsplit, hμE, condExpPrefix_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hprod_split :
        (∏ i : Fin n, μ.real (X i ⁻¹' {(φ z i).1})) =
          (∏ i : {i : Fin n // i.1 < m}, μ.real (X i.1 ⁻¹' {x i.1})) *
            (∏ i : {i : Fin n // m ≤ i.1}, μ.real (X i.1 ⁻¹' {(z i).1})) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m)]
      congr 1
      · refine Finset.prod_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ :
            {i : Fin n // i.1 < m}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun i hi ↦ by
            have him : i.1 < m := (Finset.mem_filter.mp hi).2
            simp [φ, him]; rfl)
      · refine Finset.prod_bij (fun i hi ↦ (⟨i, Nat.le_of_not_lt (Finset.mem_filter.mp hi).2⟩ :
            {i : Fin n // m ≤ i.1}))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr j.2⟩, rfl⟩)
          (fun i hi ↦ by
            have hnot : ¬ i.1 < m := (Finset.mem_filter.mp hi).2
            simp [φ, hnot])
    have harg_eq : (fun i : Fin n ↦ (φ z i).1) =
        fun i : Fin n ↦ if h : i.1 < m then x i else (z ⟨i, Nat.le_of_not_lt h⟩).1 := by
      funext i
      by_cases hi : i.1 < m
      · simp [φ, hi]; rfl
      · simp [φ, hi]
    rw [hprod_split, harg_eq, mul_assoc]
  · push Not at hrange
    obtain ⟨i₀, hi₀_lt, hi₀_nmem⟩ := hrange
    have hE_empty : E = ∅ := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hi₀_nmem ⟨ω, h i₀ hi₀_lt⟩
    have hE_real : μ.real {ω | ∀ i : Fin n, i.1 < m → X i ω = x i} = 0 := by
      change μ.real E = 0
      rw [hE_empty, measureReal_empty]
    have hsum_zero : ∑ y : ∀ i, ↥(hX_fin i).toFinset,
        (∏ i, μ.real (X i ⁻¹' {(y i).1})) * G (fun i ↦ (y i).1) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hnot : ¬ ∀ i : Fin n, i.1 < m → (y i).1 = x i := fun h ↦
        hi₀_nmem ((hX_fin i₀).mem_toFinset.mp (by rw [← h i₀ hi₀_lt]; exact (y i₀).2))
      simp [G, hnot]
    rw [hsum_zero, hE_real, zero_mul]

/-- Method of conditional expectations for finitely valued independent random variables: there
exists a realization `x` in the positive-probability product support with monotonically
nonincreasing conditional expectations `condExpPrefix` at every step `0 ≤ m < n`, and
`F x ≤ ∫ ω, F (fun i ↦ X i ω) ∂μ`. -/
theorem exists_realization_le_integral_of_iIndepFun
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i)))
    (F : (∀ i, α i) → ℝ) (hF_int : Integrable (fun ω ↦ F (fun i ↦ X i ω)) μ) :
    ∃ x : ∀ i, α i,
      (∀ i, 0 < μ (X i ⁻¹' {x i})) ∧
      (∀ m (hm : m < n),
        condExpPrefix μ X hX_fin F (m + 1) hm x ≤
          condExpPrefix μ X hX_fin F m hm.le x) ∧
      F x ≤ ∫ ω, F (fun i ↦ X i ω) ∂μ := by
  obtain ⟨y, hy_supp, hy_mono, hy_le⟩ :=
    exists_decreasing_condExp_pmf (marginalPMF μ hX_meas hX_fin)
      (fun z ↦ F (fun i ↦ (z i).1))
  refine ⟨fun i ↦ (y i).1, fun i ↦ pos_iff_ne_zero.mpr (hy_supp i), fun m hm ↦ ?_, ?_⟩
  · rw [condExpPrefix_eq_prefixCondExp μ hX_meas hX_fin F (m + 1) hm y,
      condExpPrefix_eq_prefixCondExp μ hX_meas hX_fin F m hm.le y]
    exact hy_mono m hm
  · rw [integral_comp_eq_sum_pi_of_iIndepFun Ω μ hX_meas hX_indep hX_fin F hF_int]
    exact hy_le

/-- Sample-point corollary of `exists_realization_le_integral_of_iIndepFun`: there exists `ω : Ω`
whose realization `(X 0 ω, ..., X (n-1) ω)` satisfies the monotone prefix conditional expectation
property and `F (fun i ↦ X i ω) ≤ ∫ ω', F (fun i ↦ X i ω') ∂μ`. -/
theorem exists_sample_le_integral_of_iIndepFun
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    {X : ∀ i, Ω → α i} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_fin : ∀ i, Set.Finite (Set.range (X i)))
    (F : (∀ i, α i) → ℝ) (hF_int : Integrable (fun ω ↦ F (fun i ↦ X i ω)) μ) :
    ∃ ω : Ω,
      (∀ m (hm : m < n),
        condExpPrefix μ X hX_fin F (m + 1) hm (fun i ↦ X i ω) ≤
          condExpPrefix μ X hX_fin F m hm.le (fun i ↦ X i ω)) ∧
      F (fun i ↦ X i ω) ≤ ∫ ω', F (fun i ↦ X i ω') ∂μ := by
  obtain ⟨x, hx_pos, hx_mono, hx_le⟩ :=
    exists_realization_le_integral_of_iIndepFun Ω μ hX_meas hX_indep hX_fin F hF_int
  have hmeas_pos : 0 < μ (⋂ i : Fin n, X i ⁻¹' {x i}) := by
    rw [hX_indep.meas_iInter fun i ↦ ⟨{x i}, MeasurableSet.singleton (x i), rfl⟩]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact (hx_pos i).ne'
  have hne : (⋂ i : Fin n, X i ⁻¹' {x i}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hmeas_pos
  obtain ⟨ω, hω⟩ := hne
  have hXω : (fun i ↦ X i ω) = x := by
    funext i
    simpa using Set.mem_iInter.mp hω i
  exact ⟨ω, by simpa [hXω] using hx_mono, by simpa [hXω] using hx_le⟩

end IndependentRandomVariables

/-! ### Two-Coloring Specializations -/

section TwoColoring

/-- Product-PMF derandomization for `I → ℤˣ` over any finite index type `I`: there exists a
coloring `χ : I → ℤˣ` in the support of `P` with
`F χ ≤ ∑ σ : I → ℤˣ, (∏ i, (P i (σ i)).toReal) * F σ`. -/
theorem exists_coloring_le_sum_prod (I : Type*) [Fintype I] [Fintype (I → ℤˣ)]
    (P : I → PMF ℤˣ) (F : (I → ℤˣ) → ℝ) :
    ∃ χ : I → ℤˣ,
      (∀ i, P i (χ i) ≠ 0) ∧
      F χ ≤ ∑ σ : I → ℤˣ, (∏ i, (P i (σ i)).toReal) * F σ := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let P' : Fin (Fintype.card I) → PMF ℤˣ := fun k ↦ P (e.symm k)
  let F' : (Fin (Fintype.card I) → ℤˣ) → ℝ := fun y ↦ F (y ∘ e)
  obtain ⟨y, hy_supp, _, hy_le⟩ := exists_decreasing_condExp_pmf P' F'
  refine ⟨y ∘ e, fun i ↦ ?_, ?_⟩
  · simpa [P'] using hy_supp (e i)
  · refine hy_le.trans_eq ?_
    rw [prodExpectation_def]
    let φ : (Fin (Fintype.card I) → ℤˣ) ≃ (I → ℤˣ) :=
      { toFun := fun z ↦ z ∘ e
        invFun := fun σ ↦ σ ∘ e.symm
        left_inv := fun z ↦ by funext k; simp
        right_inv := fun σ ↦ by funext i; simp }
    refine Fintype.sum_equiv φ _ _ fun z ↦ ?_
    congr 1
    exact (Fintype.prod_equiv e _ _ fun i ↦ by simp [P', φ]).symm

/-- Specialized derandomization on the discrete interval `Finset.Icc 1 n → ℤˣ`. -/
theorem exists_Icc_coloring_le_sum_prod (n : ℕ) (P : Finset.Icc 1 n → PMF ℤˣ)
    (F : (Finset.Icc 1 n → ℤˣ) → ℝ) :
    ∃ χ : Finset.Icc 1 n → ℤˣ,
      (∀ i, P i (χ i) ≠ 0) ∧
      F χ ≤ ∑ σ : Finset.Icc 1 n → ℤˣ, (∏ i, (P i (σ i)).toReal) * F σ :=
  exists_coloring_le_sum_prod (Finset.Icc 1 n) P F

end TwoColoring

end Papers.arxiv_2604_02115
