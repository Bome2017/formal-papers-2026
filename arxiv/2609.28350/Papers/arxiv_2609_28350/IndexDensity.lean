module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Divyanshu Kala,
"On the monomials of Poincaré series of negative index", arXiv:2609.28350 (v1),
https://arxiv.org/abs/2609.28350. Original paper copyright (c) 2026 Divyanshu Kala,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Equidistribution.Polynomial
import PaperLib.NumberTheory.Equidistribution.WeylCriterion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Weyl Equidistribution and Asymptotic Density of Admissible Negative Indices

This module formalizes the irrationality, Weyl equidistribution, concrete index witnesses, and
$93\%$ asymptotic density results from the Abstract and Section 1 ("Introduction") of Divyanshu
Kala, *On the monomials of Poincaré series of negative index* (`arXiv:2609.28350v1`), proved under
standard Lean axioms.

For a negative integer index $m < 0$, the main monomial-separation theorem for level-one Poincaré
series $G_k(z, m)$ of even weights $k \ge 50$ imposes the fractional-part condition
$0.06 \le \{-2m\pi\} \le 0.99$ (`Papers.arxiv_2609_28350.IsAdmissibleNegIndex`). Setting
$m = -n$ for $n \ge 1$ identifies $-2m\pi$ with $2n\pi$, which has irrational slope $2\pi$. By the
Kronecker–Weyl–Lawton criterion and Weyl's exponential-sum criterion:

1. **Irrationality, equidistribution, and Weyl exponential sums for $-2m\pi$**:
   Both $2\pi$ and $-2\pi$ are irrational (`Papers.arxiv_2609_28350.irrational_two_mul_pi`,
   `Papers.arxiv_2609_28350.irrational_neg_two_mul_pi`), the sequence $n \mapsto 2n\pi$ is
   well-distributed and equidistributed modulo $1$
   (`Papers.arxiv_2609_28350.isWellDistributedModOne_two_mul_pi`,
   `Papers.arxiv_2609_28350.isEquidistributedModOne_two_mul_pi`), the negative-index sequence
   $n \mapsto -2(-n)\pi$ is well-distributed and equidistributed modulo $1$
   (`Papers.arxiv_2609_28350.isWellDistributedModOne_neg_index_two_pi`,
   `Papers.arxiv_2609_28350.isEquidistributedModOne_neg_index_two_pi`), and for every nonzero
   integer $r \neq 0$ its normalized Weyl exponential sum tends to $0$ as $N \to \infty$
   (`Papers.arxiv_2609_28350.tendsto_weylSum_neg_index_two_pi`).
2. **Admissible negative indices, concrete witnesses, $93\%$ asymptotic density, and infinitude**:
   The predicate `Papers.arxiv_2609_28350.IsAdmissibleNegIndex` characterizes integers
   $m < 0$ with $6/100 \le \{-2m\pi\} \le 99/100$, witnessed concretely by $m = -1$, $m = -2$, and
   $m = -100$ (`Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_one`,
   `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_two`,
   `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_hundred`). The proportion of integers in
   $[-N, -1]$ (and likewise in $[-N, 0]$) satisfying $6/100 \le \{-2m\pi\} \le 99/100$ converges to
   $93/100$ as $N \to \infty$ (`Papers.arxiv_2609_28350.tendsto_density_admissibleNegIndex`,
   `Papers.arxiv_2609_28350.tendsto_density_admissibleNonposIndex`), and the set of
   admissible negative indices is infinite
   (`Papers.arxiv_2609_28350.infinite_setOf_isAdmissibleNegIndex`).

## Main declarations

- `Papers.arxiv_2609_28350.irrational_two_mul_pi`,
  `Papers.arxiv_2609_28350.irrational_neg_two_mul_pi`: irrationality of $2\pi$ and $-2\pi$.
- `Papers.arxiv_2609_28350.isWellDistributedModOne_two_mul_pi`,
  `Papers.arxiv_2609_28350.isEquidistributedModOne_two_mul_pi`,
  `Papers.arxiv_2609_28350.isWellDistributedModOne_neg_index_two_pi`,
  `Papers.arxiv_2609_28350.isEquidistributedModOne_neg_index_two_pi`: well-distribution and
  equidistribution modulo $1$ of $n \mapsto 2n\pi$ and $n \mapsto -2(-n)\pi$.
- `Papers.arxiv_2609_28350.tendsto_weylSum_neg_index_two_pi`: Weyl $o(N)$ exponential-sum
  bound $N^{-1} \sum_{n=1}^N \exp(2\pi i r (-2(-n)\pi)) \to 0$ for every $r \in \mathbb{Z}$ with
  $r \neq 0$.
- `Papers.arxiv_2609_28350.IsAdmissibleNegIndex`,
  `Papers.arxiv_2609_28350.isAdmissibleNegIndex_def`,
  `Papers.arxiv_2609_28350.isAdmissibleNegIndex_iff`: admissible negative index predicate
  $m < 0 \wedge 6/100 \le \{-2m\pi\} \le 99/100$.
- `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_one`,
  `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_two`,
  `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_hundred`: concrete admissible negative
  indices $m = -1, -2, -100$.
- `Papers.arxiv_2609_28350.tendsto_density_admissibleNegIndex`,
  `Papers.arxiv_2609_28350.tendsto_density_admissibleNonposIndex`: exact $93/100$ asymptotic
  density over $m \in [-N, -1]$ and over $m \in [-N, 0]$.
- `Papers.arxiv_2609_28350.infinite_setOf_isAdmissibleNegIndex`: infinitude of admissible
  negative indices.

## Source correspondence

- `arXiv:2609.28350v1`, Abstract and Section 1 ("Introduction", Theorem 1  index
  hypothesis and Weyl equidistribution / $93\%$ density discussion):
  - Irrationality of $\pm 2\pi$ and uniform distribution modulo $1$ of $(n \cdot 2\pi)_{n \ge 1}$
    and $(\{-2m\pi\})_{m \le -1}$:
    `Papers.arxiv_2609_28350.irrational_two_mul_pi`,
    `Papers.arxiv_2609_28350.irrational_neg_two_mul_pi`,
    `Papers.arxiv_2609_28350.isWellDistributedModOne_two_mul_pi`,
    `Papers.arxiv_2609_28350.isEquidistributedModOne_two_mul_pi`,
    `Papers.arxiv_2609_28350.isWellDistributedModOne_neg_index_two_pi`,
    `Papers.arxiv_2609_28350.isEquidistributedModOne_neg_index_two_pi`.
  - Weyl exponential-sum $o(N)$ characterization $\sum_{n=1}^N e^{2\pi i r x_n} = o(N)$ for
    $r = \pm 1, \pm 2, \dots$:
    `Papers.arxiv_2609_28350.tendsto_weylSum_neg_index_two_pi`.
  - Admissible negative index condition $m < 0$ and $0.06 \le \{-2m\pi\} \le 0.99$, concrete
    witnesses, $93\%$ asymptotic density over $m \le -1$ and $m \le 0$, and infinitude:
    `Papers.arxiv_2609_28350.IsAdmissibleNegIndex`,
    `Papers.arxiv_2609_28350.isAdmissibleNegIndex_def`,
    `Papers.arxiv_2609_28350.isAdmissibleNegIndex_iff`,
    `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_one`,
    `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_two`,
    `Papers.arxiv_2609_28350.isAdmissibleNegIndex_neg_hundred`,
    `Papers.arxiv_2609_28350.tendsto_density_admissibleNegIndex`,
    `Papers.arxiv_2609_28350.tendsto_density_admissibleNonposIndex`,
    `Papers.arxiv_2609_28350.infinite_setOf_isAdmissibleNegIndex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28350

/-! ### 1. Irrationality and Weyl equidistribution of `-2mπ` -/

/-- The real number $2\pi$ is irrational. -/
theorem irrational_two_mul_pi : Irrational (2 * Real.pi) := by
  simpa using irrational_pi.natCast_mul (m := 2) (by decide)

/-- The real number $-2\pi$ is irrational. -/
theorem irrational_neg_two_mul_pi : Irrational (-2 * Real.pi) := by
  simpa only [neg_mul] using irrational_two_mul_pi.neg

/-- The sequence $n \mapsto n \cdot (2\pi)$ is well-distributed modulo $1$. -/
theorem isWellDistributedModOne_two_mul_pi :
    Real.IsWellDistributedModOne (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) := by
  simpa only [add_zero] using
    (Real.isWellDistributedModOne_nat_mul_add_iff (2 * Real.pi) 0).mpr irrational_two_mul_pi

/-- The sequence $n \mapsto n \cdot (2\pi)$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_two_mul_pi :
    Real.IsEquidistributedModOne (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) := by
  simpa only [add_zero] using
    (Real.isEquidistributedModOne_nat_mul_add_iff (2 * Real.pi) 0).mpr irrational_two_mul_pi

/-- Writing negative indices as $m = -n$ for $n \in \mathbb{N}$, the sequence
$n \mapsto -2(-n)\pi$ is well-distributed modulo $1$. -/
theorem isWellDistributedModOne_neg_index_two_pi :
    Real.IsWellDistributedModOne (fun n : ℕ ↦ -2 * (-(n : ℤ) : ℝ) * Real.pi) := by
  have heq : (fun n : ℕ ↦ -2 * (-(n : ℤ) : ℝ) * Real.pi) = fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi) :=
    funext fun n ↦ by push_cast; ring
  rw [heq]
  exact isWellDistributedModOne_two_mul_pi

/-- Writing negative indices as $m = -n$ for $n \in \mathbb{N}$, the sequence
$n \mapsto -2(-n)\pi$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_neg_index_two_pi :
    Real.IsEquidistributedModOne (fun n : ℕ ↦ -2 * (-(n : ℤ) : ℝ) * Real.pi) :=
  isWellDistributedModOne_neg_index_two_pi.isEquidistributedModOne

/-- Weyl exponential-sum $o(N)$ bound for the negative-index phase sequence $x_n = -2(-n)\pi$: for
every nonzero integer frequency $r \neq 0$, the normalized sum
$N^{-1} \sum_{n=1}^N \exp(2\pi i r x_n)$ converges to $0$ as $N \to \infty$. -/
theorem tendsto_weylSum_neg_index_two_pi {r : ℤ} (hr : r ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (-2 * (-(n : ℤ) : ℝ) * Real.pi)))
      Filter.atTop (nhds 0) := by
  have hweyl := (Real.isEquidistributedModOne_iff_tendsto_stdExp_int
    (fun n : ℕ ↦ -2 * (-(n : ℤ) : ℝ) * Real.pi)).mp
    isEquidistributedModOne_neg_index_two_pi r hr
  refine hweyl.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [CircleMethod.stdExp_def]
  congr 1
  push_cast
  ring

/-! ### 2. Admissible negative indices, concrete witnesses, 93% density, and infinitude -/

/-- An integer $m$ is an admissible negative Poincaré index if $m < 0$ and the fractional part of
$-2m\pi$ lies in the closed interval $[6/100, 99/100]$. -/
def IsAdmissibleNegIndex (m : ℤ) : Prop :=
  m < 0 ∧
    (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
    Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100

/-- Definitional equality for `Papers.arxiv_2609_28350.IsAdmissibleNegIndex`. -/
theorem isAdmissibleNegIndex_def (m : ℤ) :
    IsAdmissibleNegIndex m =
      (m < 0 ∧
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
        Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100) := by
  rfl

@[simp, grind =]
theorem isAdmissibleNegIndex_iff {m : ℤ} :
    IsAdmissibleNegIndex m ↔
      m < 0 ∧
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
        Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100 := by
  rfl

private lemma fract_bounds_of_sub_int {x a b : ℝ} {k : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ x - (k : ℝ)) (hxb : x - (k : ℝ) ≤ b) (hb : b < 1) :
    a ≤ Int.fract x ∧ Int.fract x ≤ b := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [Int.fract, hfl]
  exact ⟨hab, hxb⟩

/-- Concrete witness: $m = -1$ is an admissible negative index ($2\pi \approx 6.283185$, so
$\{2\pi\} \in [0.06, 0.99]$). -/
theorem isAdmissibleNegIndex_neg_one : IsAdmissibleNegIndex (-1) := by
  rw [isAdmissibleNegIndex_iff]
  refine ⟨by decide, fract_bounds_of_sub_int (k := 6) (by norm_num) ?_ ?_ (by norm_num)⟩
  · linarith [Real.pi_gt_d6]
  · linarith [Real.pi_lt_d6]

/-- Concrete witness: $m = -2$ is an admissible negative index ($4\pi \approx 12.56637$, so
$\{4\pi\} \in [0.06, 0.99]$). -/
theorem isAdmissibleNegIndex_neg_two : IsAdmissibleNegIndex (-2) := by
  rw [isAdmissibleNegIndex_iff]
  refine ⟨by decide, fract_bounds_of_sub_int (k := 12) (by norm_num) ?_ ?_ (by norm_num)⟩
  · linarith [Real.pi_gt_d6]
  · linarith [Real.pi_lt_d6]

/-- Concrete witness: $m = -100$ is an admissible negative index ($200\pi \approx 628.3185$, so
$\{200\pi\} \in [0.06, 0.99]$). -/
theorem isAdmissibleNegIndex_neg_hundred : IsAdmissibleNegIndex (-100) := by
  rw [isAdmissibleNegIndex_iff]
  refine ⟨by decide, fract_bounds_of_sub_int (k := 628) (by norm_num) ?_ ?_ (by norm_num)⟩
  · linarith [Real.pi_gt_d6]
  · linarith [Real.pi_lt_d6]

private lemma card_filter_Icc_neg_one_eq (N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) (-1)).filter fun m : ℤ ↦
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
          Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card =
      ((Finset.Icc 1 N).filter fun n : ℕ ↦
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (-(n : ℤ) : ℝ) * Real.pi) ∧
          Int.fract (-2 * (-(n : ℤ) : ℝ) * Real.pi) ≤ 99 / 100).card := by
  symm
  refine Finset.card_bij (fun n _ ↦ -(n : ℤ)) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, by simpa only [Int.cast_neg] using hn.2⟩
  · intro n₁ _ n₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨(-m).toNat, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hcast : -(((-m).toNat : ℤ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (by omega : -((-m).toNat : ℤ) = m)
    rw [hcast]
    exact ⟨⟨by omega, by omega⟩, hm.2⟩

/-- Asymptotic density over negative integers: the proportion of $m \in [-N, -1]$ satisfying
$6/100 \le \{-2m\pi\} \le 99/100$ converges to $93/100$ as $N \to \infty$. -/
theorem tendsto_density_admissibleNegIndex :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc (-(N : ℤ)) (-1)).filter fun m : ℤ ↦
          (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
            Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (93 / 100)) := by
  have heq := isEquidistributedModOne_neg_index_two_pi (6 / 100) (99 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (99 / 100 : ℝ) - 6 / 100 = 93 / 100 by norm_num] at heq
  refine heq.congr fun N ↦ ?_
  rw [card_filter_Icc_neg_one_eq]

private lemma card_filter_Icc_nonpos_eq (N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) 0).filter fun m : ℤ ↦
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
          Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card =
      ((Finset.Icc (-(N : ℤ)) (-1)).filter fun m : ℤ ↦
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
          Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card := by
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hfract⟩
    rcases eq_or_lt_of_le hhi with rfl | hneg
    · exfalso
      simp only [Int.cast_zero, mul_zero, zero_mul, Int.fract_zero] at hfract
      linarith [hfract.1]
    · exact ⟨⟨hlo, by omega⟩, hfract⟩
  · rintro ⟨⟨hlo, hhi⟩, hfract⟩
    exact ⟨⟨hlo, by omega⟩, hfract⟩

/-- Asymptotic density over nonpositive integers: the proportion of $m \in [-N, 0]$ satisfying
$6/100 \le \{-2m\pi\} \le 99/100$ converges to $93/100$ as $N \to \infty$. -/
theorem tendsto_density_admissibleNonposIndex :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc (-(N : ℤ)) 0).filter fun m : ℤ ↦
          (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
            Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card : ℝ) / ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (93 / 100)) := by
  have hratio : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1))
        Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at hinv
    refine hinv.congr fun N ↦ ?_
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    push_cast
    field_simp [hpos.ne']
    ring
  have hprod := tendsto_density_admissibleNegIndex.mul hratio
  rw [mul_one] at hprod
  refine (hprod.congr' ?_)
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [card_filter_Icc_nonpos_eq, div_mul_div_cancel₀ hNR]

/-- There are infinitely many admissible negative Poincaré indices $m < 0$. -/
theorem infinite_setOf_isAdmissibleNegIndex :
    {m : ℤ | IsAdmissibleNegIndex m}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set M : ℕ := hfin.toFinset.card
  have hcard_le : ∀ N : ℕ,
      ((Finset.Icc (-(N : ℤ)) (-1)).filter fun m : ℤ ↦
        (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
          Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card ≤ M := fun N ↦ by
    refine Finset.card_le_card fun m hm ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hfin.mem_toFinset.mpr ⟨by omega, hm.2⟩
  have hlim_zero : Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc (-(N : ℤ)) (-1)).filter fun m : ℤ ↦
          (6 / 100 : ℝ) ≤ Int.fract (-2 * (m : ℝ) * Real.pi) ∧
            Int.fract (-2 * (m : ℝ) * Real.pi) ≤ 99 / 100).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    have hrhs : Filter.Tendsto (fun N : ℕ ↦ (M : ℝ) * (1 / (N : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (M : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ by positivity) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard_le N)) (Nat.cast_nonneg N)
  have heq : (93 / 100 : ℝ) = 0 := tendsto_nhds_unique tendsto_density_admissibleNegIndex hlim_zero
  norm_num at heq

end Papers.arxiv_2609_28350
