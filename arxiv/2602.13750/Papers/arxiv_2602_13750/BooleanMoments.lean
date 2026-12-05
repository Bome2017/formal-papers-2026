module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Ge and Yamin Yu, "The bipartite analogue of a classical spanning tree enumeration formula,
Boolean functions, and their applications to counting odd spanning trees", arXiv:2602.13750v1,
https://arxiv.org/abs/2602.13750v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Tactic.Positivity

/-!
# Boolean Sign-Cube Moments and Binomial Sign-Sum Bridge

Formalization of the Boolean/sign-cube expectation calculus, moment lemma (`\label{bo}`), and
binomial sign-sum reduction from Section 2 and Section 1 (`lines 112–120`, `130–158`) of
`odd_spanning_tree.tex`.

## Main declarations

- `Papers.«arxiv-2602.13750».signCube`, `Papers.«arxiv-2602.13750».signCube_def`,
  `Papers.«arxiv-2602.13750».mem_signCube`, `Papers.«arxiv-2602.13750».card_signCube`,
  `Papers.«arxiv-2602.13750».sum_signCube_zero`, `Papers.«arxiv-2602.13750».sum_signCube_succ`:
  finite sign hypercube `{-1, 1}^ι ⊆ ι → ℝ`, membership, cardinality `2 ^ |ι|`, and recursive
  decomposition on `Fin n`.
- `Papers.«arxiv-2602.13750».signExpectation`, `Papers.«arxiv-2602.13750».signExpectation_def`,
  `Papers.«arxiv-2602.13750».signExpectation_const`,
  `Papers.«arxiv-2602.13750».signExpectation_add`,
  `Papers.«arxiv-2602.13750».signExpectation_smul`, `Papers.«arxiv-2602.13750».signExpectation_sum`,
  `Papers.«arxiv-2602.13750».signExpectation_prod`,
  `Papers.«arxiv-2602.13750».signExpectation_prod_pow`,
  `Papers.«arxiv-2602.13750».signExpectation_coord_pow_even`,
  `Papers.«arxiv-2602.13750».signExpectation_coord_pow_odd`: uniform expectation on `signCube ι`,
  linearity, product factorization, and coordinate moment vanishing/evaluation.
- `Papers.«arxiv-2602.13750».signExpectation_sum_mul_pow`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_mul_pow`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_mul_pow_div_factorial`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_pow_div_factorial`: even-exponent multinomial moment
  expansion for powers of linear forms over `signCube` (including the factorial-quotient form and
  unit-weight specialization).
- `Papers.«arxiv-2602.13750».sum_signCube_comp_sum`,
  `Papers.«arxiv-2602.13750».sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd`,
  `Papers.«arxiv-2602.13750».sum_choose_mul_two_mul_sub_pow_eq_zero_of_odd`:
  binomial sign-sum bridge
  `∑ y ∈ signCube (Fin n), g (∑ i, y i) = ∑ k, choose n k * g (2 * k - n)` and parity vanishing
  for odd exponent / odd length.
- `Papers.«arxiv-2602.13750».sum_signCube_fin2_sq_benchmark`,
  `Papers.«arxiv-2602.13750».sum_multinomial_fin2_sq_benchmark`,
  `Papers.«arxiv-2602.13750».sum_signCube_comp_sum_fin3_sq_benchmark`,
  `Papers.«arxiv-2602.13750».sum_choose_fin3_zpow_one_benchmark`,
  `Papers.«arxiv-2602.13750».sum_choose_fin3_zpow_neg_one_benchmark`,
  `Papers.«arxiv-2602.13750».sum_choose_fin3_zpow_two_ne_zero`: concrete small-`n` non-vacuity and
  sharpness witnesses.

## Source correspondence

Corresponds to `odd_spanning_tree.tex`:

- Section 2 (`lines 130–158`) and `\label{bo}`: `Papers.«arxiv-2602.13750».signCube`,
  `Papers.«arxiv-2602.13750».card_signCube`, `Papers.«arxiv-2602.13750».signExpectation`,
  `Papers.«arxiv-2602.13750».signExpectation_add`,
  `Papers.«arxiv-2602.13750».signExpectation_smul`,
  `Papers.«arxiv-2602.13750».signExpectation_sum`,
  `Papers.«arxiv-2602.13750».signExpectation_prod`,
  `Papers.«arxiv-2602.13750».signExpectation_coord_pow_even`,
  `Papers.«arxiv-2602.13750».signExpectation_coord_pow_odd`,
  `Papers.«arxiv-2602.13750».signExpectation_sum_mul_pow`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_mul_pow`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_mul_pow_div_factorial`,
  `Papers.«arxiv-2602.13750».sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial`.
- Section 1 (`lines 112–120`) and Section 4 sign-sum bridge (`lines 246–250`, `283–287`):
  `Papers.«arxiv-2602.13750».sum_signCube_comp_sum`,
  `Papers.«arxiv-2602.13750».sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd`,
  `Papers.«arxiv-2602.13750».sum_choose_mul_two_mul_sub_pow_eq_zero_of_odd`.
-/

@[expose] public section

namespace Papers.arxiv_2602_13750

/-! ### Sign Hypercube -/

/-- The finite sign hypercube `{-1, 1}^ι ⊆ ι → ℝ`. -/
noncomputable def signCube (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → ℝ) :=
  Fintype.piFinset (fun _ : ι ↦ ({-1, 1} : Finset ℝ))

/-- Definitional unfolding of `Papers.«arxiv-2602.13750».signCube`. -/
lemma signCube_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    signCube ι = Fintype.piFinset (fun _ : ι ↦ ({-1, 1} : Finset ℝ)) :=
  rfl

/-- A vector belongs to `signCube ι` if and only if every coordinate is `-1` or `1`. -/
@[simp, grind =]
lemma mem_signCube {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → ℝ} :
    y ∈ signCube ι ↔ ∀ i, y i = -1 ∨ y i = 1 := by
  simp [signCube_def]

/-- The sign hypercube `{-1, 1}^ι` has cardinality `2 ^ Fintype.card ι`. -/
@[simp]
lemma card_signCube (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (signCube ι).card = 2 ^ Fintype.card ι := by
  rw [signCube_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Finset.card_pair (by norm_num)]

/-- Sum over the `0`-dimensional sign hypercube `signCube (Fin 0)` evaluates at `Fin.elim0`. -/
lemma sum_signCube_zero (f : (Fin 0 → ℝ) → ℝ) :
    ∑ y ∈ signCube (Fin 0), f y = f Fin.elim0 := by
  have huniq : signCube (Fin 0) = {Fin.elim0} := by
    ext y
    simp [Subsingleton.elim y Fin.elim0]
  rw [huniq, Finset.sum_singleton]

/-- Recursive decomposition of a sum over `signCube (Fin (n + 1))` by splitting off coordinate
`0`. -/
lemma sum_signCube_succ {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) :
    ∑ y ∈ signCube (Fin (n + 1)), f y =
      ∑ y ∈ signCube (Fin n), (f (Fin.cons (-1) y) + f (Fin.cons 1 y)) := by
  have hbij :
      ∑ p ∈ ({-1, 1} : Finset ℝ) ×ˢ signCube (Fin n), f (Fin.cons p.1 p.2) =
        ∑ y ∈ signCube (Fin (n + 1)), f y := by
    refine Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2) (fun y ↦ (y 0, Fin.tail y))
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨b, y⟩ hby
      rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, mem_signCube] at hby
      rw [mem_signCube, Fin.forall_fin_succ]
      exact ⟨hby.1, fun i ↦ hby.2 i⟩
    · intro y hy
      rw [mem_signCube] at hy
      rw [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, mem_signCube]
      exact ⟨hy 0, fun i ↦ hy i.succ⟩
    · rintro ⟨b, y⟩ _
      ext <;> simp
    · intro y _
      exact Fin.cons_self_tail y
  rw [← hbij, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact Finset.sum_pair (by norm_num)

/-! ### Uniform Expectation on the Sign Hypercube -/

/-- Uniform expectation `(1 / 2 ^ |ι|) * ∑ y ∈ signCube ι, f y` on the sign hypercube. -/
noncomputable def signExpectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ y ∈ signCube ι, f y

/-- Definitional unfolding of `Papers.«arxiv-2602.13750».signExpectation`. -/
lemma signExpectation_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ) :
    signExpectation f = (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ y ∈ signCube ι, f y :=
  rfl

/-- Expectation of a constant function on `signCube ι`. -/
@[simp]
lemma signExpectation_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    signExpectation (fun _ : ι → ℝ ↦ c) = c := by
  rw [signExpectation_def, Finset.sum_const, card_signCube, nsmul_eq_mul]
  push_cast
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel_left₀ hpos]

/-- Additivity of `Papers.«arxiv-2602.13750».signExpectation`. -/
lemma signExpectation_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → ℝ) → ℝ) :
    signExpectation (fun y ↦ f y + g y) = signExpectation f + signExpectation g := by
  simp [signExpectation_def, Finset.sum_add_distrib, mul_add]

/-- Scalar multiplication law for `Papers.«arxiv-2602.13750».signExpectation`. -/
lemma signExpectation_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : (ι → ℝ) → ℝ) :
    signExpectation (fun y ↦ c * f y) = c * signExpectation f := by
  simp [signExpectation_def, ← Finset.mul_sum, mul_left_comm]

/-- Finite sum linearity of `Papers.«arxiv-2602.13750».signExpectation`. -/
lemma signExpectation_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → (ι → ℝ) → ℝ) :
    signExpectation (fun y ↦ ∑ a ∈ s, f a y) = ∑ a ∈ s, signExpectation (f a) := by
  simp only [signExpectation_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation of a product of coordinatewise functions over `signCube ι` factors as the product
of coordinate expectations `(f i (-1) + f i 1) / 2`. -/
lemma signExpectation_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ) :
    signExpectation (fun y ↦ ∏ i, f i (y i)) = ∏ i, ((f i (-1) + f i 1) / 2) := by
  rw [signExpectation_def, signCube_def, Finset.sum_prod_piFinset]
  have hpair (i : ι) : ∑ x ∈ ({-1, 1} : Finset ℝ), f i x = f i (-1) + f i 1 :=
    Finset.sum_pair (by norm_num)
  simp_rw [hpair]
  have hpow : (1 / (2 : ℝ) ^ Fintype.card ι) = ∏ _ : ι, (1 / 2 : ℝ) := by
    simp [Finset.prod_const, Finset.card_univ]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Uniform expectation of a monomial `∏ i, y i ^ k i` on `signCube ι` equals `1` if every
exponent `k i` is even and `0` otherwise. -/
lemma signExpectation_prod_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) :
    signExpectation (fun y : ι → ℝ ↦ ∏ i, y i ^ k i) =
      if ∀ i, Even (k i) then 1 else 0 := by
  rw [signExpectation_prod (fun i x ↦ x ^ k i)]
  split_ifs with hev
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [(hev i).neg_one_pow, one_pow]
    norm_num
  · push Not at hev
    obtain ⟨i, hi⟩ := hev
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi.neg_one_pow, one_pow]
    norm_num

/-- Any even power of a single coordinate has uniform expectation `1` on `signCube ι`. -/
lemma signExpectation_coord_pow_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {k : ℕ} (hk : Even k) :
    signExpectation (fun y : ι → ℝ ↦ y i ^ k) = 1 := by
  have hprod :
      (fun y : ι → ℝ ↦ y i ^ k) = fun y ↦ ∏ j, if j = i then y j ^ k else 1 := by
    funext y
    simp
  rw [hprod, signExpectation_prod (fun j x ↦ if j = i then x ^ k else 1)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs
  · rw [hk.neg_one_pow, one_pow]
    norm_num
  · norm_num

/-- Any odd power of a single coordinate has uniform expectation `0` on `signCube ι`. -/
lemma signExpectation_coord_pow_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {k : ℕ} (hk : Odd k) :
    signExpectation (fun y : ι → ℝ ↦ y i ^ k) = 0 := by
  have hprod :
      (fun y : ι → ℝ ↦ y i ^ k) = fun y ↦ ∏ j, if j = i then y j ^ k else 1 := by
    funext y
    simp
  rw [hprod, signExpectation_prod (fun j x ↦ if j = i then x ^ k else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hk.neg_one_pow]

/-! ### Moment Expansion for Linear Forms on the Sign Hypercube -/

/-- Uniform expectation of `(∑ i, a i * y i) ^ m` over `y ∈ signCube ι` expands as the sum over
even-exponent tuples `k ∈ Finset.piAntidiag Finset.univ m` of
`(Nat.multinomial Finset.univ k : ℝ) * ∏ i, a i ^ k i`. -/
theorem signExpectation_sum_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (m : ℕ) :
    signExpectation (fun y : ι → ℝ ↦ (∑ i : ι, a i * y i) ^ m) =
      ∑ k ∈ (Finset.piAntidiag Finset.univ m).filter (fun k ↦ ∀ i, Even (k i)),
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, a i ^ k i := by
  have hexp (y : ι → ℝ) :
      (∑ i : ι, a i * y i) ^ m =
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, a i ^ k i) * ∏ i : ι, y i ^ k i := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hexp]
  rw [signExpectation_sum]
  have hterm :
      ∑ k ∈ Finset.piAntidiag Finset.univ m,
          signExpectation (fun y : ι → ℝ ↦
            ((Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, a i ^ k i) * ∏ i : ι, y i ^ k i) =
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          if ∀ i, Even (k i) then
            (Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, a i ^ k i
          else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [signExpectation_smul, signExpectation_prod_pow]
    split_ifs <;> simp
  rw [hterm, Finset.sum_filter]

/-- Sum of `(∑ i, a i * y i) ^ m` over `y ∈ signCube ι` equals `2 ^ |ι|` times the sum over
even-exponent tuples `k ∈ Finset.piAntidiag Finset.univ m` of
`(Nat.multinomial Finset.univ k : ℝ) * ∏ i, a i ^ k i`. -/
theorem sum_signCube_sum_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (m : ℕ) :
    ∑ y ∈ signCube ι, (∑ i : ι, a i * y i) ^ m =
      (2 : ℝ) ^ Fintype.card ι *
        ∑ k ∈ (Finset.piAntidiag Finset.univ m).filter (fun k ↦ ∀ i, Even (k i)),
          (Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, a i ^ k i := by
  have h := signExpectation_sum_mul_pow a m
  rw [signExpectation_def] at h
  have hpos : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  calc
    ∑ y ∈ signCube ι, (∑ i : ι, a i * y i) ^ m
      = (2 : ℝ) ^ Fintype.card ι *
          ((1 / (2 : ℝ) ^ Fintype.card ι) * ∑ y ∈ signCube ι, (∑ i : ι, a i * y i) ^ m) := by
          rw [← mul_assoc, one_div, mul_inv_cancel₀ hpos, one_mul]
    _ = (2 : ℝ) ^ Fintype.card ι *
          ∑ k ∈ (Finset.piAntidiag Finset.univ m).filter (fun k ↦ ∀ i, Even (k i)),
            (Nat.multinomial Finset.univ k : ℝ) * ∏ i : ι, a i ^ k i := by rw [h]

/-- Factorial-quotient form of the sign-cube moment identity over `Fin n`:
`∑ y ∈ signCube (Fin n), (∑ i, a i * y i) ^ m` equals `2 ^ n` times the sum over even-exponent
tuples `k` summing to `m` of `(m! / ∏ i, (k i)!) * ∏ i, a i ^ k i`. -/
theorem sum_signCube_sum_mul_pow_div_factorial {n : ℕ} (a : Fin n → ℝ) (m : ℕ) :
    ∑ y ∈ signCube (Fin n), (∑ i : Fin n, a i * y i) ^ m =
      (2 : ℝ) ^ n *
        ∑ k ∈ (Finset.piAntidiag Finset.univ m).filter (fun k ↦ ∀ i, Even (k i)),
          ((Nat.factorial m : ℝ) / ∏ i : Fin n, (Nat.factorial (k i) : ℝ)) *
            ∏ i : Fin n, a i ^ k i := by
  rw [sum_signCube_sum_mul_pow a m, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr_decidable ..) fun k hk ↦ ?_
  have hk_sum : ∑ i : Fin n, k i = m :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hk).1).1
  have hspec :
      (∏ i : Fin n, (Nat.factorial (k i) : ℝ)) * (Nat.multinomial Finset.univ k : ℝ) =
        (Nat.factorial m : ℝ) := by
    have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) k
    rw [hk_sum] at hnat
    exact_mod_cast hnat
  have hden : (∏ i : Fin n, (Nat.factorial (k i) : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))
  have hmult :
      (Nat.multinomial Finset.univ k : ℝ) =
        (Nat.factorial m : ℝ) / ∏ i : Fin n, (Nat.factorial (k i) : ℝ) :=
    eq_div_of_mul_eq hden (by rw [mul_comm, hspec])
  rw [hmult]

/-- Unit-weight specialization of `Papers.«arxiv-2602.13750».sum_signCube_sum_mul_pow`
(`a = fun _ ↦ 1`). -/
theorem sum_signCube_sum_pow_eq_two_pow_mul_sum_multinomial
    (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    ∑ y ∈ signCube ι, (∑ i : ι, y i) ^ m =
      (2 : ℝ) ^ Fintype.card ι *
        ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset ι) m).filter (fun k ↦ ∀ i, Even (k i)),
          (Nat.multinomial Finset.univ k : ℝ) := by
  simpa using sum_signCube_sum_mul_pow (fun _ : ι ↦ (1 : ℝ)) m

/-- Unit-weight factorial-quotient specialization of the sign-cube moment identity over `Fin n`. -/
theorem sum_signCube_sum_pow_div_factorial (n m : ℕ) :
    ∑ y ∈ signCube (Fin n), (∑ i : Fin n, y i) ^ m =
      (2 : ℝ) ^ n *
        ∑ k ∈ (Finset.piAntidiag Finset.univ m).filter (fun k ↦ ∀ i, Even (k i)),
          (Nat.factorial m : ℝ) / ∏ i : Fin n, (Nat.factorial (k i) : ℝ) := by
  have h := sum_signCube_sum_mul_pow_div_factorial (fun _ : Fin n ↦ (1 : ℝ)) m
  simpa only [one_mul, one_pow, Finset.prod_const_one, mul_one] using h

/-! ### Binomial Sign-Sum Bridge and Odd-Parity Vanishing -/

/-- Binomial bridge on `signCube (Fin n)`: summing `g (∑ i, y i)` over `y ∈ signCube (Fin n)`
equals `∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * g (2 * (k : ℝ) - n)`. -/
theorem sum_signCube_comp_sum (n : ℕ) (g : ℝ → ℝ) :
    ∑ y ∈ signCube (Fin n), g (∑ i : Fin n, y i) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * g (2 * (k : ℝ) - n) := by
  classical
  have hbij :
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          g (∑ i : Fin n, if i ∈ s then (1 : ℝ) else -1) =
        ∑ y ∈ signCube (Fin n), g (∑ i : Fin n, y i) := by
    refine Finset.sum_nbij'
      (fun s i ↦ if i ∈ s then (1 : ℝ) else -1)
      (fun y ↦ Finset.univ.filter fun i : Fin n ↦ y i = 1)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s _
      rw [mem_signCube]
      intro i
      split_ifs <;> simp
    · intro y _
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro s _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · simp [h]
      · simp [h]
        norm_num
    · intro y hy
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (mem_signCube.mp hy) i with h | h
      · simp [h]
        norm_num
      · simp [h]
  rw [← hbij]
  have hsum (s : Finset (Fin n)) :
      (∑ i : Fin n, if i ∈ s then (1 : ℝ) else -1) = 2 * (s.card : ℝ) - n := by
    have hite (i : Fin n) :
        (if i ∈ s then (1 : ℝ) else (-1 : ℝ)) = 2 * (if i ∈ s then (1 : ℝ) else 0) - 1 := by
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [hsum]
  rw [Finset.sum_powerset_apply_card (fun k ↦ g (2 * (k : ℝ) - n))]
  simp [nsmul_eq_mul]

/-- For any odd natural number `n` and odd integer exponent `e`, the signed binomial sum
`∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ e` vanishes. -/
theorem sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd {n : ℕ} {e : ℤ}
    (hn : Odd n) (he : Odd e) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ e = 0 := by
  obtain ⟨m, rfl⟩ := hn
  let f : ℕ → ℝ :=
    fun k ↦ (Nat.choose (2 * m + 1) k : ℝ) * (2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) ^ e
  change ∑ k ∈ Finset.range (2 * m + 1 + 1), f k = 0
  rw [← Finset.sum_range_add_sum_Ico f (show m + 1 ≤ 2 * m + 1 + 1 by omega)]
  have href :
      ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1 + 1), f k =
        ∑ k ∈ Finset.range (m + 1), f (2 * m + 1 - k) := by
    have h := (Finset.sum_Ico_reflect f 0 (show m + 1 ≤ 2 * m + 1 + 1 by omega)).symm
    simpa [Nat.Ico_zero_eq_range, Nat.sub_zero,
      show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] using h
  rw [href, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ 2 * m + 1 := by
    have hlt := Finset.mem_range.mp hk
    omega
  dsimp [f]
  rw [Nat.choose_symm hk_le, Nat.cast_sub hk_le]
  have hbase : 2 * (((2 * m + 1 : ℕ) : ℝ) - (k : ℝ)) - ((2 * m + 1 : ℕ) : ℝ) =
      -(2 * (k : ℝ) - ((2 * m + 1 : ℕ) : ℝ)) := by
    ring
  rw [hbase, he.neg_zpow]
  ring

/-- For any natural number `n` and odd natural exponent `m`, the signed binomial sum
`∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ m` vanishes. -/
theorem sum_choose_mul_two_mul_sub_pow_eq_zero_of_odd (n : ℕ) {m : ℕ} (hm : Odd m) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ m = 0 := by
  let f : ℕ → ℝ := fun k ↦ (Nat.choose n k : ℝ) * (2 * (k : ℝ) - n) ^ m
  have hrefl : ∑ k ∈ Finset.range (n + 1), f (n - k) = ∑ k ∈ Finset.range (n + 1), f k := by
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect f (n + 1)
  have hneg : ∑ k ∈ Finset.range (n + 1), f (n - k) = -∑ k ∈ Finset.range (n + 1), f k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [f]
    rw [Nat.choose_symm hk_le, Nat.cast_sub hk_le]
    have hbase : 2 * ((n : ℝ) - (k : ℝ)) - (n : ℝ) = -(2 * (k : ℝ) - (n : ℝ)) := by ring
    rw [hbase, hm.neg_pow]
    ring
  rw [hrefl] at hneg
  linarith

/-! ### Non-Vacuity and Small-`n` Benchmarks -/

/-- Explicit evaluation of `∑ y ∈ signCube (Fin 2), (∑ i, ![1, 3] i * y i) ^ 2 = 40`. -/
theorem sum_signCube_fin2_sq_benchmark :
    ∑ y ∈ signCube (Fin 2), (∑ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i * y i) ^ 2 = 40 := by
  rw [sum_signCube_succ, sum_signCube_succ, sum_signCube_zero]
  simp only [Fin.sum_univ_two, Fin.cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Explicit direct evaluation of the even-exponent multinomial RHS of `sum_signCube_sum_mul_pow`
at `n = 2`, `m = 2`, `a = ![1, 3]` matching `40`. -/
theorem sum_multinomial_fin2_sq_benchmark :
    (2 : ℝ) ^ Fintype.card (Fin 2) *
      ∑ k ∈ (Finset.piAntidiag Finset.univ 2).filter (fun k ↦ ∀ i, Even (k i)),
        (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i ^ k i = 40 := by
  have hfilt :
      (Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2).filter (fun k ↦ ∀ i, Even (k i)) =
        {![0, 2], ![2, 0]} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
      and_true, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two, Fin.forall_fin_two]
    constructor
    · rintro ⟨hsum, h0, _⟩
      have hmod := Nat.even_iff.mp h0
      have hcases : k 0 = 0 ∨ k 0 = 2 := by omega
      rcases hcases with h00 | h02
      · left
        ext i
        revert i
        rw [Fin.forall_fin_two]
        exact ⟨h00, by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega⟩
      · right
        ext i
        revert i
        rw [Fin.forall_fin_two]
        exact ⟨h02, by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega⟩
    · rintro (rfl | rfl) <;> refine ⟨by decide, by decide, by decide⟩
  have hne : (![0, 2] : Fin 2 → ℕ) ≠ ![2, 0] := by decide
  have hsum :
      ∑ k ∈ (Finset.piAntidiag Finset.univ 2).filter (fun k ↦ ∀ i, Even (k i)),
          (Nat.multinomial Finset.univ k : ℝ) *
            ∏ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i ^ k i =
        (Nat.multinomial Finset.univ ![0, 2] : ℝ) *
            ∏ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i ^ ![0, 2] i +
          (Nat.multinomial Finset.univ ![2, 0] : ℝ) *
            ∏ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i ^ ![2, 0] i := by
    rw [Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ ↦ rfl]
    rw [hfilt, Finset.sum_pair hne]
  rw [hsum, Nat.multinomial_univ_two, Nat.multinomial_univ_two]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  norm_num

/-- Explicit evaluation of `sum_signCube_comp_sum` at `n = 3` and `g = (· ^ 2)` matching `24`. -/
theorem sum_signCube_comp_sum_fin3_sq_benchmark :
    ∑ y ∈ signCube (Fin 3), (∑ i : Fin 3, y i) ^ 2 = 24 := by
  rw [sum_signCube_comp_sum 3 (fun t ↦ t ^ 2)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Explicit evaluation of `sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd` at `n = 3`, `e = 1`. -/
theorem sum_choose_fin3_zpow_one_benchmark :
    ∑ k ∈ Finset.range 4, (Nat.choose 3 k : ℝ) * (2 * (k : ℝ) - 3) ^ (1 : ℤ) = 0 := by
  simpa using sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd (n := 3) (e := 1)
    (by decide) (by decide)

/-- Explicit evaluation of `sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd` at `n = 3`, `e = -1`
(negative odd exponent). -/
theorem sum_choose_fin3_zpow_neg_one_benchmark :
    ∑ k ∈ Finset.range 4, (Nat.choose 3 k : ℝ) * (2 * (k : ℝ) - 3) ^ (-1 : ℤ) = 0 := by
  simpa using sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd (n := 3) (e := -1)
    (by decide) (by decide)

/-- Sharpness witness for odd-exponent parity in `sum_choose_mul_two_mul_sub_zpow_eq_zero_of_odd`:
at `n = 3` and even exponent `e = 2`, the binomial sum equals `24 ≠ 0`. -/
theorem sum_choose_fin3_zpow_two_ne_zero :
    ∑ k ∈ Finset.range 4, (Nat.choose 3 k : ℝ) * (2 * (k : ℝ) - 3) ^ (2 : ℤ) ≠ 0 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

end Papers.arxiv_2602_13750
