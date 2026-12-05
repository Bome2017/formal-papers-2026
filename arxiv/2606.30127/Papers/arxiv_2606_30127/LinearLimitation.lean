module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carsten Fuhs, "Beyond Absolute Positiveness
   for Universally Quantified Non-Linear Polynomial Constraints", arXiv:2606.30127,
   https://arxiv.org/abs/2606.30127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2606_30127.AbsolutePositiveness

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Limitation of Case-Split Absolute Positiveness for Linear Polynomials

This module formalizes Section 4 (`\label{sec:limitation}`, `main.tex` lines 375–413) of
Carsten Fuhs, "Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial
Constraints" (`arXiv:2606.30127`), showing that for linear polynomials over `ℤ`, universal
positivity (and non-negativity) over `ℕ` is equivalent to conventional absolute positiveness,
so the threshold-`μ` case-split criterion coincides with conventional absolute positiveness
whenever the polynomial has degree at most `1`.

## Main definitions

* `linearPoly`: the `n`-variable linear integer polynomial `a₀ + ∑ i, a i * X i`.

## Main results

* `isPosOnNat_iff_isAbsPosStrict_of_totalDegree_le_one`: coordinate-free characterization for
  any polynomial `p ∈ ℤ[σ]` of total degree `≤ 1`.
* `isNonnegOnNat_iff_isAbsPosWeak_of_totalDegree_le_one`: weak (`≥ 0`) analogue for total
  degree `≤ 1`.
* `linearPoly_pos_iff`, `linearPoly_eval_pos_iff`: Section 4 Theorem (`main.tex` lines 385–390).
* `linearPoly_nonneg_iff`: weak analogue of the Section 4 Theorem.
* `isAbsPosFromStrict_iff_isAbsPosStrict_of_totalDegree_le_one`,
  `isAbsPosFromWeak_iff_isAbsPosWeak_of_totalDegree_le_one`: the threshold-`μ` case-split
  criterion gives no additional power over regular absolute positiveness for linear polynomials
  (`main.tex` lines 380–383).
-/

public section

namespace Papers.arxiv_2606_30127

open MvPolynomial

/-! ### Structure of polynomials with total degree at most `1` -/

/-- Any monomial exponent vector `d` of total weight `≤ 1` is either `0` or a single variable
`Finsupp.single i 1`. -/
private lemma finsupp_eq_zero_or_single_one_of_sum_le_one {σ : Type*} {d : σ →₀ ℕ}
    (hd : d.sum (fun _ k ↦ k) ≤ 1) :
    d = 0 ∨ ∃ i : σ, d = Finsupp.single i 1 := by
  by_cases h0 : d = 0
  · exact Or.inl h0
  · right
    have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    obtain ⟨i, hi⟩ := hsupp
    refine ⟨i, ?_⟩
    have hdi_pos : 1 ≤ d i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hdi_le : d i ≤ d.sum (fun _ k ↦ k) :=
      Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
    have hdi_eq : d i = 1 := le_antisymm (hdi_le.trans hd) hdi_pos
    ext j
    classical
    by_cases hji : j = i
    · subst hji
      simp [hdi_eq]
    · simp only [Finsupp.single_eq_of_ne hji]
      by_contra hdj
      have hdj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
      have hdj_pos : 1 ≤ d j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hdj)
      have hpair : d i + d j ≤ d.sum (fun _ k ↦ k) := by
        rw [Finsupp.sum]
        have hsub : ({i, j} : Finset σ) ⊆ d.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc
          d i + d j = ∑ x ∈ ({i, j} : Finset σ), d x := by
            rw [Finset.sum_pair (Ne.symm hji)]
          _ ≤ ∑ x ∈ d.support, d x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      omega

/-- Evaluating a degree-`≤ 1` polynomial along a single coordinate axis `i` yields the affine
expression `p.coeff 0 + p.coeff (Finsupp.single i 1) * k`. -/
private lemma evalNat_update_zero_of_totalDegree_le_one {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ ℤ} (hp : p.totalDegree ≤ 1) (i : σ) (k : ℕ) :
    evalNat p (Function.update (fun _ ↦ 0) i k) =
      p.coeff 0 + p.coeff (Finsupp.single i 1) * (k : ℤ) := by
  rw [evalNat_eq_sum]
  have hterm :
      ∀ d ∈ p.support,
        p.coeff d * (∏ j ∈ d.support, ((Function.update (fun _ ↦ 0) i k j : ℕ) : ℤ) ^ d j) =
          if d = 0 then p.coeff 0
          else if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) * (k : ℤ)
          else 0 := by
    intro d hd
    have hsum_le : d.sum (fun _ e ↦ e) ≤ 1 :=
      (le_totalDegree hd).trans hp
    rcases finsupp_eq_zero_or_single_one_of_sum_le_one hsum_le with rfl | ⟨j, rfl⟩
    · simp
    · have hne0 : Finsupp.single j 1 ≠ (0 : σ →₀ ℕ) := by
        intro heq
        have := congrArg (fun f : σ →₀ ℕ ↦ f j) heq
        simp at this
      by_cases hji : j = i
      · subst hji
        simp [hne0]
      · have hne_i : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
          intro heq
          have := congrArg (fun f : σ →₀ ℕ ↦ f j) heq
          simp [Finsupp.single_eq_of_ne hji] at this
        simp [hne0, hne_i, Function.update_of_ne hji]
  rw [Finset.sum_congr rfl hterm]
  have hsplit :
      (∑ d ∈ p.support,
          if d = 0 then p.coeff 0
          else if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) * (k : ℤ)
          else 0) =
        (∑ d ∈ p.support, if d = 0 then p.coeff 0 else 0) +
        (∑ d ∈ p.support,
          if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) * (k : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h0 : d = 0
    · subst h0
      have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 := by
        intro heq
        have := congrArg (fun f : σ →₀ ℕ ↦ f i) heq
        simp at this
      simp [hne]
    · simp [h0]
  rw [hsplit]
  have h1 : (∑ d ∈ p.support, if d = 0 then p.coeff 0 else 0) = p.coeff 0 := by
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  have h2 :
      (∑ d ∈ p.support,
        if d = Finsupp.single i 1 then p.coeff (Finsupp.single i 1) * (k : ℤ) else 0) =
      p.coeff (Finsupp.single i 1) * (k : ℤ) := by
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [notMem_support_iff.mp hmem, zero_mul]
  rw [h1, h2]

/-! ### Coordinate-free linear characterizations -/

/-- Weak (`≥ 0`) characterization for any linear polynomial (`totalDegree ≤ 1`) over `ℤ`:
universal non-negativity on `ℕ` is equivalent to weak absolute positiveness. -/
theorem isNonnegOnNat_iff_isAbsPosWeak_of_totalDegree_le_one {σ : Type*}
    {p : MvPolynomial σ ℤ} (hp : p.totalDegree ≤ 1) :
    IsNonnegOnNat p ↔ IsAbsPosWeak p := by
  classical
  constructor
  · rw [isAbsPosWeak_iff]
    intro hnn d
    by_cases hmem : d ∈ p.support
    · have hsum_le : d.sum (fun _ e ↦ e) ≤ 1 := (le_totalDegree hmem).trans hp
      have ha0 : 0 ≤ p.coeff 0 := by
        have h0 := hnn.nonneg (fun _ ↦ 0)
        simpa using h0
      rcases finsupp_eq_zero_or_single_one_of_sum_le_one hsum_le with rfl | ⟨i, rfl⟩
      · exact ha0
      · by_contra hlt
        push Not at hlt
        let k : ℕ := (p.coeff 0).toNat + 1
        have hk : (k : ℤ) = p.coeff 0 + 1 := by
          dsimp only [k]
          omega
        have hev := hnn.nonneg (Function.update (fun _ ↦ 0) i k)
        rw [evalNat_update_zero_of_totalDegree_le_one hp i k, hk] at hev
        have hmul : p.coeff 0 * (1 + p.coeff (Finsupp.single i 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha0 (by omega)
        linarith
    · rw [notMem_support_iff.mp hmem]
  · exact IsAbsPosWeak.isNonnegOnNat

/-- Strict (`> 0`) characterization for any linear polynomial (`totalDegree ≤ 1`) over `ℤ`:
universal positivity on `ℕ` is equivalent to strict absolute positiveness
(generalization of the Section 4 Theorem in `main.tex`, lines 385–390). -/
theorem isPosOnNat_iff_isAbsPosStrict_of_totalDegree_le_one {σ : Type*}
    {p : MvPolynomial σ ℤ} (hp : p.totalDegree ≤ 1) :
    IsPosOnNat p ↔ IsAbsPosStrict p := by
  rw [isPosOnNat_iff_sub_one_nonneg, isAbsPosStrict_iff_sub_one_weak]
  have hdeg : (p - 1).totalDegree ≤ 1 := by
    calc
      (p - 1).totalDegree ≤ max p.totalDegree (1 : MvPolynomial σ ℤ).totalDegree :=
        totalDegree_sub p 1
      _ ≤ 1 := by
        rw [totalDegree_one]
        exact max_le hp (Nat.zero_le 1)
  exact isNonnegOnNat_iff_isAbsPosWeak_of_totalDegree_le_one hdeg

/-- For any polynomial of total degree `≤ 1` and any threshold `μ : ℕ`, strict threshold-`μ`
case-split absolute positiveness coincides with conventional strict absolute positiveness
(`main.tex`, Section 4, lines 380–383). -/
theorem isAbsPosFromStrict_iff_isAbsPosStrict_of_totalDegree_le_one {σ : Type*}
    {p : MvPolynomial σ ℤ} (hp : p.totalDegree ≤ 1) (μ : ℕ) :
    IsAbsPosFromStrict μ p ↔ IsAbsPosStrict p := by
  constructor
  · intro hμ
    exact (isPosOnNat_iff_isAbsPosStrict_of_totalDegree_le_one hp).mp hμ.isPosOnNat
  · intro h0
    exact ((isAbsPosFromStrict_zero_iff p).mpr h0).mono (Nat.zero_le μ)

/-- For any polynomial of total degree `≤ 1` and any threshold `μ : ℕ`, weak threshold-`μ`
case-split absolute positiveness coincides with conventional weak absolute positiveness
(`main.tex`, Section 4, lines 380–383). -/
theorem isAbsPosFromWeak_iff_isAbsPosWeak_of_totalDegree_le_one {σ : Type*}
    {p : MvPolynomial σ ℤ} (hp : p.totalDegree ≤ 1) (μ : ℕ) :
    IsAbsPosFromWeak μ p ↔ IsAbsPosWeak p := by
  constructor
  · intro hμ
    exact (isNonnegOnNat_iff_isAbsPosWeak_of_totalDegree_le_one hp).mp hμ.isNonnegOnNat
  · intro h0
    exact ((isAbsPosFromWeak_zero_iff p).mpr h0).mono (Nat.zero_le μ)

/-! ### Explicit `n`-variable linear polynomial Theorem (`main.tex`, lines 385–390) -/

/-- The explicit linear polynomial `p(x_1, …, x_n) = a₀ + a₁ x₁ + ⋯ + aₙ xₙ` over `ℤ`
(`main.tex`, Section 4, lines 386–387). -/
noncomputable def linearPoly {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  C a₀ + ∑ i : Fin n, C (a i) * X i

@[simp]
theorem evalNat_linearPoly {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) (x : Fin n → ℕ) :
    evalNat (linearPoly a₀ a) x = a₀ + ∑ i : Fin n, a i * (x i : ℤ) := by
  simp [linearPoly]

/-- The constant coefficient of `linearPoly a₀ a` is `a₀`. -/
@[simp]
theorem coeff_zero_linearPoly {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    (linearPoly a₀ a).coeff 0 = a₀ := by
  have h := evalNat_linearPoly a₀ a (fun _ ↦ 0)
  simp only [evalNat_zero_arg, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

/-- The coefficient of `X i` in `linearPoly a₀ a` is `a i`. -/
@[simp]
theorem coeff_single_linearPoly {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) (i : Fin n) :
    (linearPoly a₀ a).coeff (Finsupp.single i 1) = a i := by
  have hne0 : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := by
    intro heq
    have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq
    simp at this
  have hadd :
      (linearPoly a₀ a).coeff (Finsupp.single i 1) =
        (C a₀ : MvPolynomial (Fin n) ℤ).coeff (Finsupp.single i 1) +
        (∑ j : Fin n, C (a j) * X j).coeff (Finsupp.single i 1) := by
    simp [linearPoly]
  rw [hadd, coeff_C_of_ne_zero hne0, zero_add, coeff_sum]
  calc
    ∑ j : Fin n, (C (a j) * X j : MvPolynomial (Fin n) ℤ).coeff (Finsupp.single i 1)
        = ∑ j : Fin n, if j = i then a j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coeff_C_mul, coeff_X]
          by_cases hji : j = i
          · subst hji
            simp
          · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
              intro heq
              have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
              simp [Finsupp.single_eq_of_ne hji] at this
            simp [hji, hne]
    _ = a i := by simp

/-- Every `linearPoly a₀ a` has total degree at most `1`. -/
theorem totalDegree_linearPoly_le_one {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    (linearPoly a₀ a).totalDegree ≤ 1 := by
  rw [linearPoly]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]
    exact Nat.zero_le 1
  · have hsum : ∀ s : Finset (Fin n), (∑ i ∈ s, C (a i) * X i).totalDegree ≤ 1 := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, totalDegree_zero]
        exact Nat.zero_le 1
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        refine (totalDegree_add _ _).trans (max_le ?_ ih)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, totalDegree_X]
    exact hsum Finset.univ

/-- Characterization of strict absolute positiveness for `linearPoly a₀ a`. -/
theorem isAbsPosStrict_linearPoly_iff {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    IsAbsPosStrict (linearPoly a₀ a) ↔ 0 < a₀ ∧ ∀ i : Fin n, 0 ≤ a i := by
  constructor
  · intro hp
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa using hp.coeff_zero_pos
    · simpa using hp.coeff_nonneg (Finsupp.single i 1)
  · rintro ⟨ha0, ha⟩
    rw [linearPoly]
    refine (isAbsPosStrict_C ha0).add_weak ?_
    exact isAbsPosWeak_sum Finset.univ fun i _ ↦ (isAbsPosWeak_C (ha i)).mul (isAbsPosWeak_X i)

/-- Characterization of weak absolute positiveness for `linearPoly a₀ a`. -/
theorem isAbsPosWeak_linearPoly_iff {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    IsAbsPosWeak (linearPoly a₀ a) ↔ 0 ≤ a₀ ∧ ∀ i : Fin n, 0 ≤ a i := by
  constructor
  · intro hp
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa using hp.coeff_nonneg 0
    · simpa using hp.coeff_nonneg (Finsupp.single i 1)
  · rintro ⟨ha0, ha⟩
    rw [linearPoly]
    exact (isAbsPosWeak_C ha0).add
      (isAbsPosWeak_sum Finset.univ fun i _ ↦ (isAbsPosWeak_C (ha i)).mul (isAbsPosWeak_X i))

/-- Section 4 Theorem (`main.tex`, lines 385–390): for a linear integer polynomial
`p(x_1, …, x_n) = a₀ + a₁ x₁ + ⋯ + aₙ xₙ`, universal positivity over `ℕ` holds iff
`a₀ > 0` and `a_i ≥ 0` for all `i`. -/
theorem linearPoly_pos_iff {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    IsPosOnNat (linearPoly a₀ a) ↔ 0 < a₀ ∧ ∀ i : Fin n, 0 ≤ a i := by
  rw [isPosOnNat_iff_isAbsPosStrict_of_totalDegree_le_one (totalDegree_linearPoly_le_one a₀ a),
    isAbsPosStrict_linearPoly_iff]

/-- Direct evaluation statement of the Section 4 Theorem (`main.tex`, lines 385–390):
`∀ x : Fin n → ℕ, a₀ + ∑ i, a i * x i > 0 ↔ a₀ > 0 ∧ ∀ i, a i ≥ 0`. -/
theorem linearPoly_eval_pos_iff {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    (∀ x : Fin n → ℕ, 0 < a₀ + ∑ i : Fin n, a i * (x i : ℤ)) ↔
      0 < a₀ ∧ ∀ i : Fin n, 0 ≤ a i := by
  simpa [isPosOnNat_iff, evalNat_linearPoly] using linearPoly_pos_iff a₀ a

/-- Weak (`≥ 0`) version of the Section 4 Theorem for `linearPoly a₀ a`. -/
theorem linearPoly_nonneg_iff {n : ℕ} (a₀ : ℤ) (a : Fin n → ℤ) :
    IsNonnegOnNat (linearPoly a₀ a) ↔ 0 ≤ a₀ ∧ ∀ i : Fin n, 0 ≤ a i := by
  rw [isNonnegOnNat_iff_isAbsPosWeak_of_totalDegree_le_one (totalDegree_linearPoly_le_one a₀ a),
    isAbsPosWeak_linearPoly_iff]

/-- Non-vacuity witness for `linearPoly_pos_iff` on a non-degenerate 3-variable positive
linear polynomial (`2 + x₁ + 3 x₃ > 0` on `ℕ³`). -/
theorem linearPoly_pos_witness :
    IsPosOnNat (linearPoly (n := 3) 2 (fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 3)) ∧
      ¬ IsPosOnNat (linearPoly (n := 3) 5 (fun i ↦ match i with | 0 => 2 | 1 => -1 | 2 => 3)) := by
  constructor
  · rw [linearPoly_pos_iff]
    refine ⟨by norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  · rw [linearPoly_pos_iff]
    intro h
    have h1 := h.2 1
    norm_num at h1

end Papers.arxiv_2606_30127
