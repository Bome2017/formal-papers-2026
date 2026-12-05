module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prashant M. Gade and Sachin Bhalekar, "Pantograph Difference Equations: Stability, Multistability,
and Chaos", arXiv:2610.21635, https://arxiv.org/abs/2610.21635. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2610_21635.Defs

/-!
# Pantograph Difference Equations: Solution Structure and Explicit Polynomials

Formalization of the variation-of-constants representation, iterated delay substitution,
decreasing delay-chain polynomial expansion, bivariate total degree, and explicit low-horizon
polynomial solutions for linear pantograph difference equations.

## Main declarations

- **Variation-of-constants and iterated substitution**:
  - `Dynamics.Pantograph.nonhomogFirstOrderSeq_eq`: closed-form sum formula for the
    nonhomogeneous first-order recurrence $x_{n+1} = \lambda x_n + g(n)$.
  - `Dynamics.Pantograph.linearDelaySeq_eq_sum`, `Dynamics.Pantograph.linearDelaySeq_one_eq_sum`:
    variation-of-constants representation for `linearDelaySeq`.
  - `Dynamics.Pantograph.linearDelaySeq_one_eq_double_sum`: one-step iterated substitution
    formula with explicit double sum.
- **Decreasing delay chains and polynomial structure**:
  - `Dynamics.Pantograph.IsDelayChain`, `Dynamics.Pantograph.delayChains`,
    `Dynamics.Pantograph.delayChainExp`, `Dynamics.Pantograph.maxDelayChainLen`: valid
    decreasing delay chains below $n$, termination at $h(r_k) = 0$, length bound $\le n$, and
    maximal chain length.
  - `Dynamics.Pantograph.delayCoeffPoly`: univariate nonnegative-integer coefficient polynomials
    $P_j(\lambda)$ (`delayCoeffPoly_def`, `delayCoeffPoly_zero`, `delayCoeffPoly_succ`),
    vanishing for $j \ge n$ and nonvanishing up to `maxDelayChainLen`.
  - `Dynamics.Pantograph.delayMvPoly`: bivariate polynomial in $\mathbb{N}[\lambda, \delta]$
    (`delayMvPoly_def`, `delayMvPoly_zero`, `delayMvPoly_succ`), evaluation bridges
    (`mvPolynomial_aeval_delayMvPoly`, `mvPolynomial_eval_map_delayMvPoly`,
    `linearDelaySeq_one_eq_poly_sum`), presence of $\lambda^n$ (`delayMvPoly_coeff_lam_pow`),
    and exact total degree $n$ (`delayMvPoly_totalDegree`).
- **Explicit Appendix polynomials**:
  - `Dynamics.Pantograph.linearDelaySeq_congr` and
    `Dynamics.Pantograph.linearDelaySeq_propDelay_inv_natCast`: bridge from `propDelay (1 / m)` to
    `natDivDelay m`.
  - `Dynamics.Pantograph.linearDelaySeq_natDivTwo_1` ..
    `Dynamics.Pantograph.linearDelaySeq_natDivFive_13`: all 52 explicit polynomial expansions for
    $h(n) = \lfloor n / m \rfloor$ ($m = 2, 3, 4, 5$, $1 \le n \le 13$).

## Source correspondence

- `NewPantographRevised2.tex` (`arXiv:2610.21635`):
  - Section 2.1 (lines 97–120): `nonhomogFirstOrderSeq_eq`,
    `linearDelaySeq_eq_sum`, `linearDelaySeq_one_eq_sum`, `linearDelaySeq_one_eq_double_sum`,
    `IsDelayChain`, `delayCoeffPoly`, `delayMvPoly`, `linearDelaySeq_one_eq_poly_sum`,
    `delayMvPoly_coeff_lam_pow`, and `delayMvPoly_totalDegree`.
  - Appendix (lines 768–938): explicit polynomial expansions for $h(n) = \lfloor n / m \rfloor$,
    $m = 2, 3, 4, 5$, $n = 1, \dots, 13$.

## Formalization Notes

None.
-/

public section

namespace Dynamics.Pantograph

/-! ### 1. Variation-of-Constants and Iterated Substitution -/

section VariationOfConstants

/-- Closed-form sum representation of the nonhomogeneous first-order recurrence
`x_{n+1} = lam * x_n + g n` starting at `x_0 = x0`. -/
theorem nonhomogFirstOrderSeq_eq (lam : ℝ) (g : ℕ → ℝ) (x0 : ℝ) (n : ℕ) :
    nonhomogFirstOrderSeq lam g x0 n =
      lam ^ n * x0 + ∑ r ∈ Finset.range n, lam ^ (n - r - 1) * g r := by
  induction n with
  | zero =>
    rw [nonhomogFirstOrderSeq_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
      add_zero]
  | succ n ih =>
    rw [nonhomogFirstOrderSeq_succ, ih, Finset.sum_range_succ]
    have hlast : n + 1 - n - 1 = 0 := by omega
    rw [hlast, pow_zero, one_mul, mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
    have hsum :
        ∑ r ∈ Finset.range n, lam * (lam ^ (n - r - 1) * g r) =
          ∑ r ∈ Finset.range n, lam ^ (n + 1 - r - 1) * g r := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrlt : r < n := Finset.mem_range.mp hr
      have hexp : n + 1 - r - 1 = (n - r - 1) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [hsum]
    ring

/-- Variation-of-constants sum formula for `linearDelaySeq` under a causal delay `h`. -/
theorem linearDelaySeq_eq_sum (lam delta : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta h x0 n =
      lam ^ n * x0 +
        delta *
          ∑ r0 ∈ Finset.range n, lam ^ (n - r0 - 1) * linearDelaySeq lam delta h x0 (h r0) := by
  rw [linearDelaySeq_eq_nonhomogFirstOrderSeq lam delta hh x0 n, nonhomogFirstOrderSeq_eq,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r0 _ ↦ ?_
  ring

/-- Variation-of-constants sum formula for `linearDelaySeq` with unit initial value `x0 = 1`. -/
theorem linearDelaySeq_one_eq_sum (lam delta : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    linearDelaySeq lam delta h 1 n =
      lam ^ n +
        delta *
          ∑ r0 ∈ Finset.range n, lam ^ (n - r0 - 1) * linearDelaySeq lam delta h 1 (h r0) := by
  rw [linearDelaySeq_eq_sum lam delta hh 1 n, mul_one]

/-- One-step iterated substitution formula for `linearDelaySeq` with unit initial value `x0 = 1`
under a causal delay `h`. -/
theorem linearDelaySeq_one_eq_double_sum (lam delta : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (n : ℕ) :
    linearDelaySeq lam delta h 1 n =
      lam ^ n + delta * ∑ r0 ∈ Finset.range n, lam ^ (n - r0 - 1 + h r0) +
        delta ^ 2 *
          ∑ r0 ∈ Finset.range n, ∑ r1 ∈ Finset.range (h r0),
            lam ^ (n + h r0 - r0 - r1 - 2) * linearDelaySeq lam delta h 1 (h r1) := by
  rw [linearDelaySeq_one_eq_sum lam delta hh n]
  have hinner :
      ∑ r0 ∈ Finset.range n, lam ^ (n - r0 - 1) * linearDelaySeq lam delta h 1 (h r0) =
        ∑ r0 ∈ Finset.range n,
          (lam ^ (n - r0 - 1 + h r0) +
            delta *
              ∑ r1 ∈ Finset.range (h r0),
                lam ^ (n + h r0 - r0 - r1 - 2) * linearDelaySeq lam delta h 1 (h r1)) := by
    refine Finset.sum_congr rfl fun r0 hr0_mem ↦ ?_
    have hr0 : r0 < n := Finset.mem_range.mp hr0_mem
    rw [linearDelaySeq_one_eq_sum lam delta hh (h r0), mul_add, ← pow_add]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r1 hr1_mem ↦ ?_
    have hr1 : r1 < h r0 := Finset.mem_range.mp hr1_mem
    have hexp : n - r0 - 1 + (h r0 - r1 - 1) = n + h r0 - r0 - r1 - 2 := by omega
    rw [← mul_assoc, ← pow_add, hexp]
  rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end VariationOfConstants

/-! ### 2. Decreasing Delay Chains and Polynomial Structure -/

section DelayChainsAndPolynomials

/-- A list of indices `c = [r₀, ..., rₖ]` is a **valid delay chain** below `n` for `h` if `r₀ < n`
and `rᵢ₊₁ < h rᵢ` at every consecutive step. Under `IsCausalDelay h`, any valid delay chain is
strictly decreasing: `n > r₀ > r₁ > ... > rₖ`. -/
def IsDelayChain (h : ℕ → ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | n, r :: rs => r < n ∧ IsDelayChain h (h r) rs

/-- Definitional equality for `IsDelayChain` on the empty chain. -/
@[simp]
theorem isDelayChain_nil (h : ℕ → ℕ) (n : ℕ) : IsDelayChain h n [] ↔ True := by
  rfl

/-- Definitional equality for `IsDelayChain` on a nonempty chain. -/
@[simp, grind =]
theorem isDelayChain_cons (h : ℕ → ℕ) (n r : ℕ) (rs : List ℕ) :
    IsDelayChain h n (r :: rs) ↔ r < n ∧ IsDelayChain h (h r) rs := by
  rfl

/-- Appending an index `r` preserves `IsDelayChain h n` if and only if `r < h (c.getLast hc)`. -/
theorem isDelayChain_append_singleton_iff (h : ℕ → ℕ) (n : ℕ) {c : List ℕ} (hc : c ≠ [])
    (r : ℕ) :
    IsDelayChain h n (c ++ [r]) ↔ IsDelayChain h n c ∧ r < h (c.getLast hc) := by
  induction c generalizing n with
  | nil => exact absurd rfl hc
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      rw [List.cons_append, isDelayChain_cons, ih (h x) hne, List.getLast_cons hne]
      nth_rw 2 [isDelayChain_cons]
      exact and_assoc.symm

/-- Under a causal delay `h`, prepending `n` to any valid delay chain `c` yields a strictly
decreasing chain `n > r₀ > r₁ > ... > rₖ`. -/
theorem IsDelayChain.isChain_gt {h : ℕ → ℕ} (hh : IsCausalDelay h) {n : ℕ} {c : List ℕ}
    (hc : IsDelayChain h n c) :
    (n :: c).IsChain (· > ·) := by
  induction c generalizing n with
  | nil => exact List.isChain_singleton n
  | cons r rs ih =>
    rw [isDelayChain_cons] at hc
    refine List.IsChain.cons_cons hc.1 ?_
    have ih' := ih hc.2
    rw [List.isChain_cons_iff] at ih' ⊢
    rcases ih' with rfl | ⟨b, l', hgt, hch, hEq⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨b, l', ?_, hch, hEq⟩
      exact lt_of_lt_of_le hgt (hh.apply_le r)

/-- Under a causal delay `h`, every valid delay chain below `n` has length at most `n`. -/
theorem IsDelayChain.length_le {h : ℕ → ℕ} (hh : IsCausalDelay h) {n : ℕ} {c : List ℕ}
    (hc : IsDelayChain h n c) :
    c.length ≤ n := by
  induction c generalizing n with
  | nil => exact Nat.zero_le n
  | cons r rs ih =>
    rw [isDelayChain_cons] at hc
    have hlen : rs.length ≤ h r := ih hc.2
    have hle : h r ≤ r := hh.apply_le r
    have hlt : r < n := hc.1
    simp only [List.length_cons]
    omega

/-- A nonempty valid delay chain `c` cannot be extended further if and only if `h` vanishes at its
last element `rₖ`. -/
theorem isDelayChain_maximal_iff_apply_last_eq_zero (h : ℕ → ℕ) {n : ℕ} {c : List ℕ}
    (hc : IsDelayChain h n c) (hne : c ≠ []) :
    (∀ r : ℕ, ¬ IsDelayChain h n (c ++ [r])) ↔ h (c.getLast hne) = 0 := by
  simp only [isDelayChain_append_singleton_iff h n hne, hc, true_and, not_lt]
  constructor
  · intro h0
    exact Nat.eq_zero_of_le_zero (h0 0)
  · intro h0 r
    rw [h0]
    exact Nat.zero_le r

/-- For a causal delay `h` and `1 ≤ n`, every nonempty valid chain below `n` either already
terminates with `h (c.getLast _) = 0` or extends to a valid terminating chain below `n`. -/
theorem exists_terminating_delayChain_from {h : ℕ → ℕ} (hh : IsCausalDelay h) {n : ℕ}
    {c : List ℕ} (hc : IsDelayChain h n c) (hne : c ≠ []) :
    ∃ c' : List ℕ, ∃ (hne' : c' ≠ []),
      IsDelayChain h n c' ∧ h (c'.getLast hne') = 0 ∧ c.length ≤ c'.length := by
  by_cases hzero : h (c.getLast hne) = 0
  · exact ⟨c, hne, hc, hzero, le_rfl⟩
  · have hpos : 0 < h (c.getLast hne) := Nat.pos_of_ne_zero hzero
    refine ⟨c ++ [0], List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil 0 []), ?_, ?_, ?_⟩
    · exact (isDelayChain_append_singleton_iff h n hne 0).mpr ⟨hc, hpos⟩
    · rw [List.getLast_append_singleton]
      exact hh.apply_zero
    · simp

/-- Under a causal delay `h`, for every `1 ≤ n` there exists a nonempty valid delay chain below `n`
that terminates at `h (c.getLast _) = 0`. -/
theorem exists_terminating_delayChain {h : ℕ → ℕ} (hh : IsCausalDelay h) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : List ℕ, ∃ (hne : c ≠ []), IsDelayChain h n c ∧ h (c.getLast hne) = 0 := by
  have hc0 : IsDelayChain h n [0] := ⟨hn, trivial⟩
  obtain ⟨c', hne', hc', hlast, _⟩ :=
    exists_terminating_delayChain_from hh hc0 (List.cons_ne_nil 0 [])
  exact ⟨c', hne', hc', hlast⟩

/-- Finset of all valid delay chains `[r₀, ..., rⱼ]` of length `j + 1` starting below `n`. -/
def delayChains (h : ℕ → ℕ) (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => (Finset.range n).image fun r0 ↦ [r0]
  | j + 1 => (Finset.range n).biUnion fun r0 ↦ (delayChains h (h r0) j).image (r0 :: ·)

/-- Membership in `delayChains h n j` characterizes valid delay chains of length `j + 1` below
`n`. -/
theorem mem_delayChains_iff (h : ℕ → ℕ) (n j : ℕ) (c : List ℕ) :
    c ∈ delayChains h n j ↔ IsDelayChain h n c ∧ c.length = j + 1 := by
  induction j generalizing n c with
  | zero =>
    rw [delayChains, Finset.mem_image]
    constructor
    · rintro ⟨r0, hr0, rfl⟩
      exact ⟨⟨Finset.mem_range.mp hr0, trivial⟩, rfl⟩
    · rintro ⟨hc, hlen⟩
      rcases c with _ | ⟨r0, _ | ⟨_, _⟩⟩
      · simp at hlen
      · rw [isDelayChain_cons] at hc
        exact ⟨r0, Finset.mem_range.mpr hc.1, rfl⟩
      · simp at hlen
  | succ j ih =>
    rw [delayChains, Finset.mem_biUnion]
    constructor
    · rintro ⟨r0, hr0, hmem⟩
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨rs, hrs, rfl⟩
      obtain ⟨hrs_chain, hrs_len⟩ := (ih (h r0) rs).mp hrs
      exact ⟨⟨Finset.mem_range.mp hr0, hrs_chain⟩, by simp [hrs_len]⟩
    · rintro ⟨hc, hlen⟩
      rcases c with _ | ⟨r0, rs⟩
      · simp at hlen
      · rw [isDelayChain_cons] at hc
        refine ⟨r0, Finset.mem_range.mpr hc.1, Finset.mem_image.mpr ?_⟩
        refine ⟨rs, (ih (h r0) rs).mpr ⟨hc.2, by simpa using hlen⟩, rfl⟩

/-- Exponent of `λ` contributed by a delay chain `c` starting from horizon `n`. -/
def delayChainExp (h : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | n, [r0] => n - r0 - 1 + h r0
  | n, r0 :: r1 :: rs => (n - r0 - 1) + delayChainExp h (h r0) (r1 :: rs)

/-- Recurrence for `delayChainExp` when prepending `r0` to a nonempty chain `rs`. -/
@[simp]
theorem delayChainExp_cons_of_ne_nil (h : ℕ → ℕ) (n r0 : ℕ) {rs : List ℕ} (hrs : rs ≠ []) :
    delayChainExp h n (r0 :: rs) = (n - r0 - 1) + delayChainExp h (h r0) rs := by
  rcases rs with _ | ⟨r1, rs'⟩
  · exact absurd rfl hrs
  · rfl

/-- Maximal length of a valid delay chain starting below `n` (with delay clamped by `min (h n) n`
for arbitrary `h`). -/
def maxDelayChainLen (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (maxDelayChainLen h n) (maxDelayChainLen h (min (h n) n) + 1)
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_le (min_le_right _ _)

/-- The maximal delay chain length below `0` is `0`. -/
@[simp]
theorem maxDelayChainLen_zero (h : ℕ → ℕ) : maxDelayChainLen h 0 = 0 := by
  rw [maxDelayChainLen]

/-- Raw one-step recurrence for `maxDelayChainLen`. -/
theorem maxDelayChainLen_succ_raw (h : ℕ → ℕ) (n : ℕ) :
    maxDelayChainLen h (n + 1) =
      max (maxDelayChainLen h n) (maxDelayChainLen h (min (h n) n) + 1) := by
  rw [maxDelayChainLen]

/-- One-step recurrence for `maxDelayChainLen` under a causal delay `h`. -/
@[grind =]
theorem maxDelayChainLen_succ {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    maxDelayChainLen h (n + 1) =
      max (maxDelayChainLen h n) (maxDelayChainLen h (h n) + 1) := by
  rw [maxDelayChainLen_succ_raw, min_eq_left (hh.apply_le n)]

/-- `maxDelayChainLen h` is monotone non-decreasing in the horizon `n`. -/
theorem monotone_maxDelayChainLen (h : ℕ → ℕ) : Monotone (maxDelayChainLen h) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [maxDelayChainLen_succ_raw]
  exact le_max_left _ _

/-- For `1 ≤ n`, the maximal delay chain length below `n` is positive. -/
theorem maxDelayChainLen_pos (h : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 < maxDelayChainLen h n := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨k, rfl⟩
  rw [maxDelayChainLen_succ_raw]
  exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)

/-- The maximal delay chain length below `n` is at most `n`. -/
theorem maxDelayChainLen_le (h : ℕ → ℕ) (n : ℕ) : maxDelayChainLen h n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [maxDelayChainLen_succ_raw]
      have hk : maxDelayChainLen h k ≤ k := ih k (Nat.lt_succ_self k)
      have hm : maxDelayChainLen h (min (h k) k) ≤ min (h k) k :=
        ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))
      have hm_le : min (h k) k ≤ k := min_le_right _ _
      omega

/-- Under a causal delay `h`, every valid delay chain below `n` has length at most
`maxDelayChainLen h n`. -/
theorem IsDelayChain.length_le_maxDelayChainLen {h : ℕ → ℕ} (hh : IsCausalDelay h) {n : ℕ}
    {c : List ℕ} (hc : IsDelayChain h n c) :
    c.length ≤ maxDelayChainLen h n := by
  induction c generalizing n with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [isDelayChain_cons] at hc
    have hrs : rs.length ≤ maxDelayChainLen h (h r) := ih hc.2
    have hstep : maxDelayChainLen h (h r) + 1 ≤ maxDelayChainLen h (r + 1) := by
      rw [maxDelayChainLen_succ hh r]
      exact le_max_right _ _
    have hmono : maxDelayChainLen h (r + 1) ≤ maxDelayChainLen h n :=
      monotone_maxDelayChainLen h hc.1
    simp only [List.length_cons]
    omega

/-- Under a causal delay `h`, there exists a valid delay chain below `n` realizing the maximal
length `maxDelayChainLen h n`. -/
theorem exists_delayChain_length_eq_maxDelayChainLen {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    ∃ c : List ℕ, IsDelayChain h n c ∧ c.length = maxDelayChainLen h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[], trivial, by simp⟩
    | succ k =>
      rw [maxDelayChainLen_succ hh k]
      rcases le_total (maxDelayChainLen h k) (maxDelayChainLen h (h k) + 1) with hle | hle
      · rw [max_eq_right hle]
        obtain ⟨rs, hrs_chain, hrs_len⟩ := ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))
        exact ⟨k :: rs, ⟨Nat.lt_succ_self k, hrs_chain⟩, by simp [hrs_len]⟩
      · rw [max_eq_left hle]
        obtain ⟨c, hc_chain, hc_len⟩ := ih k (Nat.lt_succ_self k)
        cases c with
        | nil => exact ⟨[], trivial, hc_len⟩
        | cons r rs =>
          rw [isDelayChain_cons] at hc_chain
          exact ⟨r :: rs, ⟨Nat.lt_succ_of_lt hc_chain.1, hc_chain.2⟩, hc_len⟩

/-- Polynomial `P_j(λ) : Polynomial ℕ` multiplying `δ^(j + 1)` in the solution expansion of
`linearDelaySeq lam delta h 1 n`. -/
noncomputable def delayCoeffPoly (h : ℕ → ℕ) (n : ℕ) : ℕ → Polynomial ℕ
  | 0 => ∑ r0 ∈ Finset.range n, Polynomial.X ^ (n - r0 - 1 + min (h r0) r0)
  | j + 1 =>
    ∑ r0 ∈ Finset.range n, Polynomial.X ^ (n - r0 - 1) * delayCoeffPoly h (min (h r0) r0) j

/-- Definitional characterization of `delayCoeffPoly`. -/
theorem delayCoeffPoly_def (h : ℕ → ℕ) (n j : ℕ) :
    delayCoeffPoly h n j =
      match j with
      | 0 => ∑ r0 ∈ Finset.range n, Polynomial.X ^ (n - r0 - 1 + min (h r0) r0)
      | k + 1 =>
        ∑ r0 ∈ Finset.range n,
          Polynomial.X ^ (n - r0 - 1) * delayCoeffPoly h (min (h r0) r0) k := by
  cases j <;> rfl

private lemma delayCoeffPoly_eq_sum_zero (h : ℕ → ℕ) (n : ℕ) :
    delayCoeffPoly h n 0 =
      ∑ r0 ∈ Finset.range n, Polynomial.X ^ (n - r0 - 1 + min (h r0) r0) :=
  rfl

private lemma delayCoeffPoly_eq_sum_succ (h : ℕ → ℕ) (n j : ℕ) :
    delayCoeffPoly h n (j + 1) =
      ∑ r0 ∈ Finset.range n, Polynomial.X ^ (n - r0 - 1) * delayCoeffPoly h (min (h r0) r0) j :=
  rfl

/-- At horizon `n = 0`, every coefficient polynomial `delayCoeffPoly h 0 j` is zero. -/
@[simp]
theorem delayCoeffPoly_zero (h : ℕ → ℕ) (j : ℕ) : delayCoeffPoly h 0 j = 0 := by
  cases j with
  | zero => rw [delayCoeffPoly_eq_sum_zero, Finset.range_zero, Finset.sum_empty]
  | succ k => rw [delayCoeffPoly_eq_sum_succ, Finset.range_zero, Finset.sum_empty]

/-- Raw one-step recurrence for `delayCoeffPoly` in the horizon `n` at index `j = 0`. -/
theorem delayCoeffPoly_succ_zero_raw (h : ℕ → ℕ) (n : ℕ) :
    delayCoeffPoly h (n + 1) 0 =
      Polynomial.X * delayCoeffPoly h n 0 + Polynomial.X ^ min (h n) n := by
  rw [delayCoeffPoly_eq_sum_zero, delayCoeffPoly_eq_sum_zero, Finset.sum_range_succ]
  have hlast : n + 1 - n - 1 = 0 := by omega
  rw [hlast, zero_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r0 hr0 ↦ ?_
  have hr0_lt : r0 < n := Finset.mem_range.mp hr0
  have hexp : n + 1 - r0 - 1 + min (h r0) r0 = 1 + (n - r0 - 1 + min (h r0) r0) := by omega
  rw [hexp, pow_add, pow_one]

/-- Raw one-step recurrence for `delayCoeffPoly` in the horizon `n` at index `j + 1`. -/
theorem delayCoeffPoly_succ_succ_raw (h : ℕ → ℕ) (n j : ℕ) :
    delayCoeffPoly h (n + 1) (j + 1) =
      Polynomial.X * delayCoeffPoly h n (j + 1) + delayCoeffPoly h (min (h n) n) j := by
  rw [delayCoeffPoly_eq_sum_succ, delayCoeffPoly_eq_sum_succ, Finset.sum_range_succ]
  have hlast : n + 1 - n - 1 = 0 := by omega
  rw [hlast, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r0 hr0 ↦ ?_
  have hr0_lt : r0 < n := Finset.mem_range.mp hr0
  have hexp : n + 1 - r0 - 1 = 1 + (n - r0 - 1) := by omega
  rw [hexp, pow_add, pow_one, mul_assoc]

/-- Raw one-step recurrence for `delayCoeffPoly` in the horizon `n`. -/
theorem delayCoeffPoly_succ_raw (h : ℕ → ℕ) (n j : ℕ) :
    delayCoeffPoly h (n + 1) j =
      Polynomial.X * delayCoeffPoly h n j +
        match j with
        | 0 => Polynomial.X ^ min (h n) n
        | k + 1 => delayCoeffPoly h (min (h n) n) k := by
  cases j with
  | zero => exact delayCoeffPoly_succ_zero_raw h n
  | succ k => exact delayCoeffPoly_succ_succ_raw h n k

/-- Under a causal delay `h`, one-step recurrence for `delayCoeffPoly` at `j = 0`. -/
@[grind =]
theorem delayCoeffPoly_succ_zero {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    delayCoeffPoly h (n + 1) 0 =
      Polynomial.X * delayCoeffPoly h n 0 + Polynomial.X ^ h n := by
  rw [delayCoeffPoly_succ_zero_raw, min_eq_left (hh.apply_le n)]

/-- Under a causal delay `h`, one-step recurrence for `delayCoeffPoly` at `j + 1`. -/
@[grind =]
theorem delayCoeffPoly_succ_succ {h : ℕ → ℕ} (hh : IsCausalDelay h) (n j : ℕ) :
    delayCoeffPoly h (n + 1) (j + 1) =
      Polynomial.X * delayCoeffPoly h n (j + 1) + delayCoeffPoly h (h n) j := by
  rw [delayCoeffPoly_succ_succ_raw, min_eq_left (hh.apply_le n)]

/-- Under a causal delay `h`, one-step recurrence for `delayCoeffPoly` in the horizon `n`. -/
theorem delayCoeffPoly_succ {h : ℕ → ℕ} (hh : IsCausalDelay h) (n j : ℕ) :
    delayCoeffPoly h (n + 1) j =
      Polynomial.X * delayCoeffPoly h n j +
        match j with
        | 0 => Polynomial.X ^ h n
        | k + 1 => delayCoeffPoly h (h n) k := by
  rw [delayCoeffPoly_succ_raw, min_eq_left (hh.apply_le n)]

/-- Every coefficient polynomial `delayCoeffPoly h n j` vanishes for `j ≥ n`. -/
theorem delayCoeffPoly_eq_zero_of_le (h : ℕ → ℕ) {n j : ℕ} (hj : n ≤ j) :
    delayCoeffPoly h n j = 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => exact delayCoeffPoly_zero h j
    | succ k =>
      cases j with
      | zero => omega
      | succ m =>
        rw [delayCoeffPoly_succ_succ_raw]
        have hk : delayCoeffPoly h k (m + 1) = 0 := ih k (Nat.lt_succ_self k) (by omega)
        have hm : delayCoeffPoly h (min (h k) k) m = 0 :=
          ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))
            (le_trans (min_le_right _ _) (Nat.succ_le_succ_iff.mp hj))
        rw [hk, hm, mul_zero, zero_add]

/-- Under a causal delay `h`, `delayCoeffPoly h n j` equals the sum of `X ^ delayChainExp h n c`
over all valid delay chains `c` of length `j + 1` below `n`. -/
theorem delayCoeffPoly_eq_sum_delayChains {h : ℕ → ℕ} (hh : IsCausalDelay h) (n j : ℕ) :
    delayCoeffPoly h n j =
      ∑ c ∈ delayChains h n j, Polynomial.X ^ delayChainExp h n c := by
  induction j generalizing n with
  | zero =>
    rw [delayCoeffPoly_eq_sum_zero, delayChains, Finset.sum_image]
    · refine Finset.sum_congr rfl fun r0 _ ↦ ?_
      rw [min_eq_left (hh.apply_le r0)]
      rfl
    · intro a _ b _ hab
      exact List.singleton_injective hab
  | succ j ih =>
    rw [delayCoeffPoly_eq_sum_succ, delayChains, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r0 _ ↦ ?_
      rw [min_eq_left (hh.apply_le r0), ih (h r0), Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun rs hrs ↦ ?_
        have hlen : rs.length = j + 1 := ((mem_delayChains_iff h (h r0) j rs).mp hrs).2
        have hne : rs ≠ [] := by
          intro hnil
          simp [hnil] at hlen
        rw [delayChainExp_cons_of_ne_nil h n r0 hne, pow_add]
      · intro a _ b _ hab
        exact (List.cons.inj hab).2
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hca hcb
      rcases Finset.mem_image.mp hca with ⟨rs1, _, rfl⟩
      rcases Finset.mem_image.mp hcb with ⟨rs2, _, hEq⟩
      exact hab (List.cons.inj hEq).1.symm

/-- `delayCoeffPoly h n j` is nonzero if and only if `j < maxDelayChainLen h n`. -/
theorem delayCoeffPoly_ne_zero_iff (h : ℕ → ℕ) (n j : ℕ) :
    delayCoeffPoly h n j ≠ 0 ↔ j < maxDelayChainLen h n := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      cases j with
      | zero =>
        rw [delayCoeffPoly_succ_zero_raw, maxDelayChainLen_succ_raw]
        have hsum :
            Polynomial.X * delayCoeffPoly h k 0 + Polynomial.X ^ min (h k) k ≠ 0 := by
          intro hzero
          have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff (min (h k) k)) hzero
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
            Polynomial.coeff_zero] at hcoeff
          omega
        exact iff_of_true hsum (lt_sup_iff.mpr (Or.inr (Nat.succ_pos _)))
      | succ m =>
        rw [delayCoeffPoly_succ_succ_raw, maxDelayChainLen_succ_raw]
        have ih1 := ih k (Nat.lt_succ_self k) (m + 1)
        have ih2 := ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _)) m
        have hXmul :
            Polynomial.X * delayCoeffPoly h k (m + 1) ≠ 0 ↔
              delayCoeffPoly h k (m + 1) ≠ 0 := by
          simp [mul_eq_zero, Polynomial.X_ne_zero]
        have hadd :
            Polynomial.X * delayCoeffPoly h k (m + 1) + delayCoeffPoly h (min (h k) k) m ≠ 0 ↔
              Polynomial.X * delayCoeffPoly h k (m + 1) ≠ 0 ∨
                delayCoeffPoly h (min (h k) k) m ≠ 0 := by
          constructor
          · intro hne
            by_contra! hboth
            exact hne (by rw [hboth.1, hboth.2, add_zero])
          · rintro (h1 | h2) hzero
            · apply h1
              ext d
              have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff d) hzero
              rw [Polynomial.coeff_add, Polynomial.coeff_zero, Nat.add_eq_zero_iff] at hcoeff
              exact hcoeff.1
            · apply h2
              ext d
              have hcoeff := congrArg (fun p : Polynomial ℕ ↦ p.coeff d) hzero
              rw [Polynomial.coeff_add, Polynomial.coeff_zero, Nat.add_eq_zero_iff] at hcoeff
              exact hcoeff.2
        rw [hadd, hXmul, ih1, ih2, lt_sup_iff, Nat.succ_lt_succ_iff]

/-- For `1 ≤ n`, every coefficient polynomial `delayCoeffPoly h n j` up to the maximal chain
length is nonzero. -/
theorem delayCoeffPoly_ne_zero_of_lt_maxLen (h : ℕ → ℕ) {n j : ℕ}
    (hj : j < maxDelayChainLen h n) :
    delayCoeffPoly h n j ≠ 0 :=
  (delayCoeffPoly_ne_zero_iff h n j).mpr hj

/-- Under a causal delay `h`, for every valid delay chain `c` below `n`, every polynomial
`delayCoeffPoly h n j` with `j < c.length` is nonzero. -/
theorem delayCoeffPoly_ne_zero_of_delayChain {h : ℕ → ℕ} (hh : IsCausalDelay h) {n : ℕ}
    {c : List ℕ} (hc : IsDelayChain h n c) {j : ℕ} (hj : j < c.length) :
    delayCoeffPoly h n j ≠ 0 :=
  delayCoeffPoly_ne_zero_of_lt_maxLen h (lt_of_lt_of_le hj (hc.length_le_maxDelayChainLen hh))

/-- When cast to `ℝ`, every coefficient of `delayCoeffPoly h n j` is a nonnegative integer. -/
theorem delayCoeffPoly_coeff_nonneg (h : ℕ → ℕ) (n j k : ℕ) :
    0 ≤ (((delayCoeffPoly h n j).map (Nat.castRingHom ℝ)).coeff k) := by
  simp [Polynomial.coeff_map]

private lemma delayPoly_sum_step {R : Type*} [CommSemiring R] [Algebra ℕ R]
    (x y : R) (h : ℕ → ℕ) (n : ℕ) :
    x ^ (n + 1) +
        ∑ j ∈ Finset.range (n + 1), y ^ (j + 1) * Polynomial.aeval x (delayCoeffPoly h (n + 1) j) =
      x * (x ^ n + ∑ j ∈ Finset.range n, y ^ (j + 1) * Polynomial.aeval x (delayCoeffPoly h n j)) +
        y * (x ^ min (h n) n +
          ∑ j ∈ Finset.range (min (h n) n),
            y ^ (j + 1) * Polynomial.aeval x (delayCoeffPoly h (min (h n) n) j)) := by
  set m := min (h n) n
  have hm_le : m ≤ n := min_le_right _ _
  have hsplit_succ :
      ∑ j ∈ Finset.range (n + 1), y ^ (j + 1) * Polynomial.aeval x (delayCoeffPoly h (n + 1) j) =
        y * Polynomial.aeval x (delayCoeffPoly h (n + 1) 0) +
          ∑ k ∈ Finset.range n,
            y ^ (k + 2) * Polynomial.aeval x (delayCoeffPoly h (n + 1) (k + 1)) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [zero_add, pow_one]
  have hsplit_n :
      ∑ j ∈ Finset.range n, y ^ (j + 1) * Polynomial.aeval x (delayCoeffPoly h n j) =
        y * Polynomial.aeval x (delayCoeffPoly h n 0) +
          ∑ k ∈ Finset.range n, y ^ (k + 2) * Polynomial.aeval x (delayCoeffPoly h n (k + 1)) := by
    cases n with
    | zero => simp
    | succ p =>
      rw [Finset.sum_range_succ', add_comm]
      simp only [zero_add, pow_one]
      congr 1
      rw [Finset.sum_range_succ, delayCoeffPoly_eq_zero_of_le h (le_refl (p + 1)),
        Polynomial.aeval_zero _, mul_zero, add_zero]
  have hsplit_m :
      ∑ k ∈ Finset.range m, y ^ (k + 1) * Polynomial.aeval x (delayCoeffPoly h m k) =
        ∑ k ∈ Finset.range n, y ^ (k + 1) * Polynomial.aeval x (delayCoeffPoly h m k) := by
    refine Finset.sum_subset (Finset.range_mono hm_le) fun k _ hk_m ↦ ?_
    have hk_ge : m ≤ k := Nat.le_of_not_lt (by simpa using hk_m)
    rw [delayCoeffPoly_eq_zero_of_le h hk_ge, Polynomial.aeval_zero _, mul_zero]
  rw [hsplit_succ, delayCoeffPoly_succ_zero_raw, map_add, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_X_pow]
  have hsum_succ :
      ∑ k ∈ Finset.range n, y ^ (k + 2) * Polynomial.aeval x (delayCoeffPoly h (n + 1) (k + 1)) =
        ∑ k ∈ Finset.range n,
          y ^ (k + 2) *
            (x * Polynomial.aeval x (delayCoeffPoly h n (k + 1)) +
              Polynomial.aeval x (delayCoeffPoly h m k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [delayCoeffPoly_succ_succ_raw, map_add, map_mul, Polynomial.aeval_X]
  rw [hsum_succ, hsplit_n, hsplit_m]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have h1 :
      ∑ k ∈ Finset.range n, y ^ (k + 2) * (x * Polynomial.aeval x (delayCoeffPoly h n (k + 1))) =
        ∑ k ∈ Finset.range n,
          x * (y ^ (k + 2) * Polynomial.aeval x (delayCoeffPoly h n (k + 1))) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      ∑ k ∈ Finset.range n, y ^ (k + 2) * Polynomial.aeval x (delayCoeffPoly h m k) =
        ∑ k ∈ Finset.range n, y * (y ^ (k + 1) * Polynomial.aeval x (delayCoeffPoly h m k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ', mul_assoc]
  rw [h1, h2, pow_succ']
  ring

/-- Polynomial `aeval` expansion for `linearDelaySeq` at `x0 = 1` under a causal delay `h`. -/
theorem linearDelaySeq_one_eq_aeval_sum (lam delta : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (n : ℕ) :
    linearDelaySeq lam delta h 1 n =
      lam ^ n +
        ∑ j ∈ Finset.range n, delta ^ (j + 1) * Polynomial.aeval lam (delayCoeffPoly h n j) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [linearDelaySeq_succ hh, ih k (Nat.lt_succ_self k),
        ih (h k) (Nat.lt_succ_of_le (hh.apply_le k)),
        delayPoly_sum_step lam delta h k, min_eq_left (hh.apply_le k)]

/-- Polynomial expansion (with nonnegative integer coefficients) for `linearDelaySeq` at `x0 = 1`
under a causal delay `h`. -/
theorem linearDelaySeq_one_eq_poly_sum (lam delta : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (n : ℕ) :
    linearDelaySeq lam delta h 1 n =
      lam ^ n +
        ∑ j ∈ Finset.range n,
          delta ^ (j + 1) *
            Polynomial.eval lam ((delayCoeffPoly h n j).map (Nat.castRingHom ℝ)) := by
  rw [linearDelaySeq_one_eq_aeval_sum lam delta hh n]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.eval_map_algebraMap]
  rfl

/-- Trimmed polynomial expansion up to the maximal chain length `maxDelayChainLen h n`, in which
every coefficient polynomial `delayCoeffPoly h n j` is nonzero. -/
theorem linearDelaySeq_one_eq_poly_sum_maxLen (lam delta : ℝ) {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (n : ℕ) :
    linearDelaySeq lam delta h 1 n =
      lam ^ n +
        ∑ j ∈ Finset.range (maxDelayChainLen h n),
          delta ^ (j + 1) *
            Polynomial.eval lam ((delayCoeffPoly h n j).map (Nat.castRingHom ℝ)) := by
  rw [linearDelaySeq_one_eq_poly_sum lam delta hh n]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (maxDelayChainLen_le h n)) fun j _ hj ↦ ?_
  have hge : maxDelayChainLen h n ≤ j := Nat.le_of_not_lt (by simpa using hj)
  have hzero : delayCoeffPoly h n j = 0 := by
    by_contra hne
    exact (Nat.not_le.mpr ((delayCoeffPoly_ne_zero_iff h n j).mp hne)) hge
  rw [hzero, Polynomial.map_zero, Polynomial.eval_zero, mul_zero]

/-- Bivariate polynomial in `MvPolynomial (Fin 2) ℕ` (`0 ↦ λ`, `1 ↦ δ`) representing
`linearDelaySeq lam delta h 1 n`. -/
noncomputable def delayMvPoly (h : ℕ → ℕ) (n : ℕ) : MvPolynomial (Fin 2) ℕ :=
  MvPolynomial.X 0 ^ n +
    ∑ j ∈ Finset.range n,
      MvPolynomial.X 1 ^ (j + 1) * Polynomial.aeval (MvPolynomial.X 0) (delayCoeffPoly h n j)

/-- Definitional equality for `delayMvPoly`. -/
theorem delayMvPoly_def (h : ℕ → ℕ) (n : ℕ) :
    delayMvPoly h n =
      MvPolynomial.X 0 ^ n +
        ∑ j ∈ Finset.range n,
          MvPolynomial.X 1 ^ (j + 1) *
            Polynomial.aeval (MvPolynomial.X 0) (delayCoeffPoly h n j) := by
  rfl

/-- At `n = 0`, `delayMvPoly h 0 = 1`. -/
@[simp]
theorem delayMvPoly_zero (h : ℕ → ℕ) : delayMvPoly h 0 = 1 := by
  rw [delayMvPoly_def, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]

/-- Raw one-step recurrence for `delayMvPoly`. -/
theorem delayMvPoly_succ_raw (h : ℕ → ℕ) (n : ℕ) :
    delayMvPoly h (n + 1) =
      MvPolynomial.X 0 * delayMvPoly h n +
        MvPolynomial.X 1 * delayMvPoly h (min (h n) n) := by
  rw [delayMvPoly_def, delayMvPoly_def, delayMvPoly_def]
  exact delayPoly_sum_step (MvPolynomial.X 0) (MvPolynomial.X 1) h n

/-- Under a causal delay `h`, one-step recurrence for `delayMvPoly`. -/
@[grind =]
theorem delayMvPoly_succ {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    delayMvPoly h (n + 1) =
      MvPolynomial.X 0 * delayMvPoly h n + MvPolynomial.X 1 * delayMvPoly h (h n) := by
  rw [delayMvPoly_succ_raw, min_eq_left (hh.apply_le n)]

/-- Evaluating `delayMvPoly h n` at `0 ↦ lam`, `1 ↦ delta` via `MvPolynomial.aeval` recovers
`linearDelaySeq lam delta h 1 n`. -/
theorem mvPolynomial_aeval_delayMvPoly (lam delta : ℝ) (h : ℕ → ℕ) (n : ℕ) :
    MvPolynomial.aeval ![lam, delta] (delayMvPoly h n) = linearDelaySeq lam delta h 1 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [delayMvPoly_succ_raw, linearDelaySeq_succ_raw, map_add, map_mul, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ih k (Nat.lt_succ_self k),
        ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))]

/-- Evaluating `(delayMvPoly h n).map (Nat.castRingHom ℝ)` at `![lam, delta]` via
`MvPolynomial.eval` recovers `linearDelaySeq lam delta h 1 n`. -/
theorem mvPolynomial_eval_map_delayMvPoly (lam delta : ℝ) (h : ℕ → ℕ) (n : ℕ) :
    MvPolynomial.eval ![lam, delta] (MvPolynomial.map (Nat.castRingHom ℝ) (delayMvPoly h n)) =
      linearDelaySeq lam delta h 1 n := by
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (algebraMap ℕ ℝ) ![lam, delta] (delayMvPoly h n) =
    linearDelaySeq lam delta h 1 n
  rw [← MvPolynomial.aeval_def]
  exact mvPolynomial_aeval_delayMvPoly lam delta h n

/-- In `delayMvPoly h n`, the monomial `λ^n` (`Finsupp.single 0 n`) always appears with
coefficient `1`. -/
theorem delayMvPoly_coeff_lam_pow {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    (delayMvPoly h n).coeff (Finsupp.single 0 n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [delayMvPoly_succ hh, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hsplit : Finsupp.single (0 : Fin 2) (n + 1) = Finsupp.single 0 1 + Finsupp.single 0 n := by
      rw [← Finsupp.single_add, add_comm]
    have h1 :
        (MvPolynomial.X 0 * delayMvPoly h n).coeff (Finsupp.single (0 : Fin 2) (n + 1)) = 1 := by
      rw [hsplit, MvPolynomial.coeff_X_mul, ih]
    have h2 :
        (MvPolynomial.X 1 * delayMvPoly h (h n)).coeff (Finsupp.single (0 : Fin 2) (n + 1)) =
          0 := by
      classical
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hmem
      · exfalso
        rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne (by decide)] at hmem
        exact hmem rfl
      · rfl
    rw [h1, h2, add_zero]

/-- Under a causal delay `h`, the bivariate polynomial `delayMvPoly h n` has total degree `n`. -/
theorem delayMvPoly_totalDegree {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    (delayMvPoly h n).totalDegree = n := by
  have hle : ∀ m : ℕ, (delayMvPoly h m).totalDegree ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ k =>
        rw [delayMvPoly_succ hh]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X]
          have ihk := ih k (Nat.lt_succ_self k)
          omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X]
          have ihh := ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))
          have hhk : h k ≤ k := hh.apply_le k
          omega
  refine le_antisymm (hle n) ?_
  have hmem : Finsupp.single (0 : Fin 2) n ∈ (delayMvPoly h n).support := by
    rw [MvPolynomial.mem_support_iff, delayMvPoly_coeff_lam_pow hh n]
    exact one_ne_zero
  have hdeg := MvPolynomial.le_totalDegree hmem
  simpa using hdeg


/-- Under a causal delay `h`, the `δ`-degree (`degreeOf 1`) of `delayMvPoly h n` equals
`maxDelayChainLen h n`. -/
theorem delayMvPoly_degreeOf_delta {h : ℕ → ℕ} (hh : IsCausalDelay h) (n : ℕ) :
    (delayMvPoly h n).degreeOf 1 = maxDelayChainLen h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [delayMvPoly_succ hh, maxDelayChainLen_succ hh]
      set A : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0 * delayMvPoly h k
      set B : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 1 * delayMvPoly h (h k)
      have hsupp : (A + B).support = A.support ∪ B.support := by
        rw [Finset.ext_iff]
        intro d
        simp only [MvPolynomial.mem_support_iff, Finset.mem_union, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply]
        omega
      have hA : A.degreeOf 1 = (delayMvPoly h k).degreeOf 1 := by
        dsimp only [A]
        rw [mul_comm]
        exact MvPolynomial.degreeOf_mul_X_of_ne _ (by decide)
      have hne : delayMvPoly h (h k) ≠ 0 := by
        intro hz
        have hc := congrArg (fun p : MvPolynomial (Fin 2) ℕ ↦ p.coeff (Finsupp.single 0 (h k))) hz
        rw [delayMvPoly_coeff_lam_pow hh (h k)] at hc
        simp at hc
      have hB : B.degreeOf 1 = (delayMvPoly h (h k)).degreeOf 1 + 1 := by
        dsimp only [B]
        rw [mul_comm]
        exact (MvPolynomial.degreeOf_mul_X_eq_degreeOf_add_one_iff 1 _).mpr hne
      rw [MvPolynomial.degreeOf_eq_sup, hsupp, Finset.sup_union, ← MvPolynomial.degreeOf_eq_sup,
        ← MvPolynomial.degreeOf_eq_sup, hA, hB, ih k (Nat.lt_succ_self k),
        ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))]

end DelayChainsAndPolynomials

/-! ### 3. Explicit Appendix Polynomials -/

section AppendixPolynomials

/-- Two delay functions that agree on all indices `< n` produce the same `linearDelaySeq` orbit
up to time `n`. -/
theorem linearDelaySeq_congr (lam delta : ℝ) {h₁ h₂ : ℕ → ℕ} {n : ℕ}
    (hh : ∀ k, k < n → h₁ k = h₂ k) (x0 : ℝ) :
    linearDelaySeq lam delta h₁ x0 n = linearDelaySeq lam delta h₂ x0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [linearDelaySeq_succ_raw, linearDelaySeq_succ_raw, hh k (Nat.lt_succ_self k)]
      have ihk :
          linearDelaySeq lam delta h₁ x0 k = linearDelaySeq lam delta h₂ x0 k :=
        ih k (Nat.lt_succ_self k) fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)
      have ihd :
          linearDelaySeq lam delta h₁ x0 (min (h₂ k) k) =
            linearDelaySeq lam delta h₂ x0 (min (h₂ k) k) :=
        ih (min (h₂ k) k) (Nat.lt_succ_of_le (min_le_right _ _))
          fun j hj ↦ hh j (lt_of_lt_of_le hj (le_trans (min_le_right _ _) (Nat.le_succ k)))
      rw [ihk, ihd]

/-- For `1 ≤ m`, the linear delay recurrence with proportional delay `propDelay (1 / m)` agrees
with that for `natDivDelay m`. -/
theorem linearDelaySeq_propDelay_inv_natCast (lam delta : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (x0 : ℝ) (n : ℕ) :
    linearDelaySeq lam delta (propDelay (1 / (m : ℝ))) x0 n =
      linearDelaySeq lam delta (natDivDelay m) x0 n :=
  linearDelaySeq_congr lam delta (fun k _ ↦ propDelay_inv_natCast_eq hm k) x0

private lemma linearDelaySeq_natDivDelay_step (lam delta : ℝ) (m n : ℕ) :
    linearDelaySeq lam delta (natDivDelay m) 1 (n + 1) =
      lam * linearDelaySeq lam delta (natDivDelay m) 1 n +
        delta * linearDelaySeq lam delta (natDivDelay m) 1 (n / m) := by
  rw [linearDelaySeq_succ (isCausalDelay_natDivDelay m), natDivDelay_apply]

/-! #### Explicit polynomials for `h(n) = ⌊n / 2⌋` -/

/-- Explicit solution polynomial $x_1$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_1 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 1 =
      delta + lam := by
  rw [linearDelaySeq_natDivDelay_step, Nat.zero_div, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_2$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_2 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 2 =
      delta + delta * lam + lam ^ 2 := by
  rw [linearDelaySeq_natDivDelay_step, show (1 : ℕ) / 2 = 0 from rfl,
    linearDelaySeq_natDivTwo_1, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_3$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_3 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 3 =
      delta ^ 2 + 2 * delta * lam + delta * lam ^ 2 + lam ^ 3 := by
  rw [linearDelaySeq_natDivDelay_step, show (2 : ℕ) / 2 = 1 from rfl,
    linearDelaySeq_natDivTwo_2, linearDelaySeq_natDivTwo_1]
  ring

/-- Explicit solution polynomial $x_4$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_4 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 4 =
      delta ^ 2 + (delta + delta ^ 2) * lam + 2 * delta * lam ^ 2 + delta * lam ^ 3 + lam ^ 4 := by
  rw [linearDelaySeq_natDivDelay_step, show (3 : ℕ) / 2 = 1 from rfl,
    linearDelaySeq_natDivTwo_3, linearDelaySeq_natDivTwo_1]
  ring

/-- Explicit solution polynomial $x_5$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_5 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 5 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (2 * delta + delta ^ 2) * lam ^ 2 + 2 * delta * lam ^ 3 +
        delta * lam ^ 4 + lam ^ 5 := by
  rw [linearDelaySeq_natDivDelay_step, show (4 : ℕ) / 2 = 2 from rfl,
    linearDelaySeq_natDivTwo_4, linearDelaySeq_natDivTwo_2]
  ring

/-- Explicit solution polynomial $x_6$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_6 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 6 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (2 * delta + delta ^ 2) * lam ^ 3 + 2 * delta * lam ^ 4 + delta * lam ^ 5 + lam ^ 6 := by
  rw [linearDelaySeq_natDivDelay_step, show (5 : ℕ) / 2 = 2 from rfl,
    linearDelaySeq_natDivTwo_5, linearDelaySeq_natDivTwo_2]
  ring

/-- Explicit solution polynomial $x_7$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_7 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 7 =
      delta ^ 3 + 3 * delta ^ 2 * lam + 3 * delta ^ 2 * lam ^ 2 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 3 + (2 * delta + delta ^ 2) * lam ^ 4 +
        2 * delta * lam ^ 5 + delta * lam ^ 6 + lam ^ 7 := by
  rw [linearDelaySeq_natDivDelay_step, show (6 : ℕ) / 2 = 3 from rfl,
    linearDelaySeq_natDivTwo_6, linearDelaySeq_natDivTwo_3]
  ring

/-- Explicit solution polynomial $x_8$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_8 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 8 =
      delta ^ 3 + (2 * delta ^ 2 + delta ^ 3) * lam + 4 * delta ^ 2 * lam ^ 2 +
        (delta + 3 * delta ^ 2) * lam ^ 3 + (2 * delta + 2 * delta ^ 2) * lam ^ 4 +
        (2 * delta + delta ^ 2) * lam ^ 5 + 2 * delta * lam ^ 6 + delta * lam ^ 7 + lam ^ 8 := by
  rw [linearDelaySeq_natDivDelay_step, show (7 : ℕ) / 2 = 3 from rfl,
    linearDelaySeq_natDivTwo_7, linearDelaySeq_natDivTwo_3]
  ring

/-- Explicit solution polynomial $x_9$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_9 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 9 =
      delta ^ 3 + (delta ^ 2 + 2 * delta ^ 3) * lam + (4 * delta ^ 2 + delta ^ 3) * lam ^ 2 +
        5 * delta ^ 2 * lam ^ 3 + (2 * delta + 3 * delta ^ 2) * lam ^ 4 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 5 + (2 * delta + delta ^ 2) * lam ^ 6 +
        2 * delta * lam ^ 7 + delta * lam ^ 8 + lam ^ 9 := by
  rw [linearDelaySeq_natDivDelay_step, show (8 : ℕ) / 2 = 4 from rfl,
    linearDelaySeq_natDivTwo_8, linearDelaySeq_natDivTwo_4]
  ring

/-- Explicit solution polynomial $x_{10}$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_10 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 10 =
      delta ^ 3 + (delta ^ 2 + 2 * delta ^ 3) * lam + (3 * delta ^ 2 + 2 * delta ^ 3) * lam ^ 2 +
        (5 * delta ^ 2 + delta ^ 3) * lam ^ 3 + (delta + 5 * delta ^ 2) * lam ^ 4 +
        (2 * delta + 3 * delta ^ 2) * lam ^ 5 + (2 * delta + 2 * delta ^ 2) * lam ^ 6 +
        (2 * delta + delta ^ 2) * lam ^ 7 + 2 * delta * lam ^ 8 + delta * lam ^ 9 + lam ^ 10 := by
  rw [linearDelaySeq_natDivDelay_step, show (9 : ℕ) / 2 = 4 from rfl,
    linearDelaySeq_natDivTwo_9, linearDelaySeq_natDivTwo_4]
  ring

/-- Explicit solution polynomial $x_{11}$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_11 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 11 =
      delta ^ 3 + 3 * delta ^ 3 * lam + (3 * delta ^ 2 + 3 * delta ^ 3) * lam ^ 2 +
        (5 * delta ^ 2 + 2 * delta ^ 3) * lam ^ 3 + (6 * delta ^ 2 + delta ^ 3) * lam ^ 4 +
        (2 * delta + 5 * delta ^ 2) * lam ^ 5 + (2 * delta + 3 * delta ^ 2) * lam ^ 6 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 7 + (2 * delta + delta ^ 2) * lam ^ 8 +
        2 * delta * lam ^ 9 + delta * lam ^ 10 + lam ^ 11 := by
  rw [linearDelaySeq_natDivDelay_step, show (10 : ℕ) / 2 = 5 from rfl,
    linearDelaySeq_natDivTwo_10, linearDelaySeq_natDivTwo_5]
  ring

/-- Explicit solution polynomial $x_{12}$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_12 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 12 =
      delta ^ 3 + 3 * delta ^ 3 * lam + (2 * delta ^ 2 + 4 * delta ^ 3) * lam ^ 2 +
        (5 * delta ^ 2 + 3 * delta ^ 3) * lam ^ 3 + (6 * delta ^ 2 + 2 * delta ^ 3) * lam ^ 4 +
        (delta + 6 * delta ^ 2 + delta ^ 3) * lam ^ 5 + (2 * delta + 5 * delta ^ 2) * lam ^ 6 +
        (2 * delta + 3 * delta ^ 2) * lam ^ 7 + (2 * delta + 2 * delta ^ 2) * lam ^ 8 +
        (2 * delta + delta ^ 2) * lam ^ 9 + 2 * delta * lam ^ 10 + delta * lam ^ 11 + lam ^ 12 := by
  rw [linearDelaySeq_natDivDelay_step, show (11 : ℕ) / 2 = 5 from rfl,
    linearDelaySeq_natDivTwo_11, linearDelaySeq_natDivTwo_5]
  ring

/-- Explicit solution polynomial $x_{13}$ for `natDivDelay 2` and `x0 = 1`. -/
theorem linearDelaySeq_natDivTwo_13 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 2) 1 13 =
      delta ^ 3 + 3 * delta ^ 3 * lam + (delta ^ 2 + 5 * delta ^ 3) * lam ^ 2 +
        (4 * delta ^ 2 + 5 * delta ^ 3) * lam ^ 3 + (7 * delta ^ 2 + 3 * delta ^ 3) * lam ^ 4 +
        (7 * delta ^ 2 + 2 * delta ^ 3) * lam ^ 5 +
        (2 * delta + 6 * delta ^ 2 + delta ^ 3) * lam ^ 6 + (2 * delta + 5 * delta ^ 2) * lam ^ 7 +
        (2 * delta + 3 * delta ^ 2) * lam ^ 8 + (2 * delta + 2 * delta ^ 2) * lam ^ 9 +
        (2 * delta + delta ^ 2) * lam ^ 10 + 2 * delta * lam ^ 11 + delta * lam ^ 12 +
        lam ^ 13 := by
  rw [linearDelaySeq_natDivDelay_step, show (12 : ℕ) / 2 = 6 from rfl,
    linearDelaySeq_natDivTwo_12, linearDelaySeq_natDivTwo_6]
  ring

/-! #### Explicit polynomials for `h(n) = ⌊n / 3⌋` -/

/-- Explicit solution polynomial $x_1$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_1 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 1 =
      delta + lam := by
  rw [linearDelaySeq_natDivDelay_step, Nat.zero_div, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_2$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_2 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 2 =
      delta + delta * lam + lam ^ 2 := by
  rw [linearDelaySeq_natDivDelay_step, show (1 : ℕ) / 3 = 0 from rfl,
    linearDelaySeq_natDivThree_1, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_3$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_3 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 3 =
      delta + delta * lam + delta * lam ^ 2 + lam ^ 3 := by
  rw [linearDelaySeq_natDivDelay_step, show (2 : ℕ) / 3 = 0 from rfl,
    linearDelaySeq_natDivThree_2, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_4$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_4 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 4 =
      delta ^ 2 + 2 * delta * lam + delta * lam ^ 2 + delta * lam ^ 3 + lam ^ 4 := by
  rw [linearDelaySeq_natDivDelay_step, show (3 : ℕ) / 3 = 1 from rfl,
    linearDelaySeq_natDivThree_3, linearDelaySeq_natDivThree_1]
  ring

/-- Explicit solution polynomial $x_5$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_5 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 5 =
      delta ^ 2 + (delta + delta ^ 2) * lam + 2 * delta * lam ^ 2 + delta * lam ^ 3 +
        delta * lam ^ 4 + lam ^ 5 := by
  rw [linearDelaySeq_natDivDelay_step, show (4 : ℕ) / 3 = 1 from rfl,
    linearDelaySeq_natDivThree_4, linearDelaySeq_natDivThree_1]
  ring

/-- Explicit solution polynomial $x_6$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_6 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 6 =
      delta ^ 2 + (delta + delta ^ 2) * lam + (delta + delta ^ 2) * lam ^ 2 + 2 * delta * lam ^ 3 +
        delta * lam ^ 4 + delta * lam ^ 5 + lam ^ 6 := by
  rw [linearDelaySeq_natDivDelay_step, show (5 : ℕ) / 3 = 1 from rfl,
    linearDelaySeq_natDivThree_5, linearDelaySeq_natDivThree_1]
  ring

/-- Explicit solution polynomial $x_7$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_7 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 7 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (2 * delta + delta ^ 2) * lam ^ 2 +
        (delta + delta ^ 2) * lam ^ 3 + 2 * delta * lam ^ 4 + delta * lam ^ 5 + delta * lam ^ 6 +
        lam ^ 7 := by
  rw [linearDelaySeq_natDivDelay_step, show (6 : ℕ) / 3 = 2 from rfl,
    linearDelaySeq_natDivThree_6, linearDelaySeq_natDivThree_2]
  ring

/-- Explicit solution polynomial $x_8$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_8 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 8 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (2 * delta + delta ^ 2) * lam ^ 3 + (delta + delta ^ 2) * lam ^ 4 + 2 * delta * lam ^ 5 +
        delta * lam ^ 6 + delta * lam ^ 7 + lam ^ 8 := by
  rw [linearDelaySeq_natDivDelay_step, show (7 : ℕ) / 3 = 2 from rfl,
    linearDelaySeq_natDivThree_7, linearDelaySeq_natDivThree_2]
  ring

/-- Explicit solution polynomial $x_9$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_9 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 9 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (delta + 2 * delta ^ 2) * lam ^ 3 + (2 * delta + delta ^ 2) * lam ^ 4 +
        (delta + delta ^ 2) * lam ^ 5 + 2 * delta * lam ^ 6 + delta * lam ^ 7 + delta * lam ^ 8 +
        lam ^ 9 := by
  rw [linearDelaySeq_natDivDelay_step, show (8 : ℕ) / 3 = 2 from rfl,
    linearDelaySeq_natDivThree_8, linearDelaySeq_natDivThree_2]
  ring

/-- Explicit solution polynomial $x_{10}$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_10 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 10 =
      delta ^ 2 + 2 * delta ^ 2 * lam + 3 * delta ^ 2 * lam ^ 2 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 3 + (delta + 2 * delta ^ 2) * lam ^ 4 +
        (2 * delta + delta ^ 2) * lam ^ 5 + (delta + delta ^ 2) * lam ^ 6 + 2 * delta * lam ^ 7 +
        delta * lam ^ 8 + delta * lam ^ 9 + lam ^ 10 := by
  rw [linearDelaySeq_natDivDelay_step, show (9 : ℕ) / 3 = 3 from rfl,
    linearDelaySeq_natDivThree_9, linearDelaySeq_natDivThree_3]
  ring

/-- Explicit solution polynomial $x_{11}$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_11 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 11 =
      delta ^ 2 + 2 * delta ^ 2 * lam + 3 * delta ^ 2 * lam ^ 2 +
        (delta + 3 * delta ^ 2) * lam ^ 3 + (2 * delta + 2 * delta ^ 2) * lam ^ 4 +
        (delta + 2 * delta ^ 2) * lam ^ 5 + (2 * delta + delta ^ 2) * lam ^ 6 +
        (delta + delta ^ 2) * lam ^ 7 + 2 * delta * lam ^ 8 + delta * lam ^ 9 + delta * lam ^ 10 +
        lam ^ 11 := by
  rw [linearDelaySeq_natDivDelay_step, show (10 : ℕ) / 3 = 3 from rfl,
    linearDelaySeq_natDivThree_10, linearDelaySeq_natDivThree_3]
  ring

/-- Explicit solution polynomial $x_{12}$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_12 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 12 =
      delta ^ 2 + 2 * delta ^ 2 * lam + 3 * delta ^ 2 * lam ^ 2 +
        (delta + 3 * delta ^ 2) * lam ^ 3 + (delta + 3 * delta ^ 2) * lam ^ 4 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 5 + (delta + 2 * delta ^ 2) * lam ^ 6 +
        (2 * delta + delta ^ 2) * lam ^ 7 + (delta + delta ^ 2) * lam ^ 8 + 2 * delta * lam ^ 9 +
        delta * lam ^ 10 + delta * lam ^ 11 + lam ^ 12 := by
  rw [linearDelaySeq_natDivDelay_step, show (11 : ℕ) / 3 = 3 from rfl,
    linearDelaySeq_natDivThree_11, linearDelaySeq_natDivThree_3]
  ring

/-- Explicit solution polynomial $x_{13}$ for `natDivDelay 3` and `x0 = 1`. -/
theorem linearDelaySeq_natDivThree_13 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 3) 1 13 =
      delta ^ 3 + 3 * delta ^ 2 * lam + 3 * delta ^ 2 * lam ^ 2 + 4 * delta ^ 2 * lam ^ 3 +
        (2 * delta + 3 * delta ^ 2) * lam ^ 4 + (delta + 3 * delta ^ 2) * lam ^ 5 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 6 + (delta + 2 * delta ^ 2) * lam ^ 7 +
        (2 * delta + delta ^ 2) * lam ^ 8 + (delta + delta ^ 2) * lam ^ 9 + 2 * delta * lam ^ 10 +
        delta * lam ^ 11 + delta * lam ^ 12 + lam ^ 13 := by
  rw [linearDelaySeq_natDivDelay_step, show (12 : ℕ) / 3 = 4 from rfl,
    linearDelaySeq_natDivThree_12, linearDelaySeq_natDivThree_4]
  ring

/-! #### Explicit polynomials for `h(n) = ⌊n / 4⌋` -/

/-- Explicit solution polynomial $x_1$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_1 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 1 =
      delta + lam := by
  rw [linearDelaySeq_natDivDelay_step, Nat.zero_div, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_2$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_2 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 2 =
      delta + delta * lam + lam ^ 2 := by
  rw [linearDelaySeq_natDivDelay_step, show (1 : ℕ) / 4 = 0 from rfl,
    linearDelaySeq_natDivFour_1, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_3$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_3 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 3 =
      delta + delta * lam + delta * lam ^ 2 + lam ^ 3 := by
  rw [linearDelaySeq_natDivDelay_step, show (2 : ℕ) / 4 = 0 from rfl,
    linearDelaySeq_natDivFour_2, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_4$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_4 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 4 =
      delta + delta * lam + delta * lam ^ 2 + delta * lam ^ 3 + lam ^ 4 := by
  rw [linearDelaySeq_natDivDelay_step, show (3 : ℕ) / 4 = 0 from rfl,
    linearDelaySeq_natDivFour_3, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_5$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_5 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 5 =
      delta ^ 2 + 2 * delta * lam + delta * lam ^ 2 + delta * lam ^ 3 + delta * lam ^ 4 +
        lam ^ 5 := by
  rw [linearDelaySeq_natDivDelay_step, show (4 : ℕ) / 4 = 1 from rfl,
    linearDelaySeq_natDivFour_4, linearDelaySeq_natDivFour_1]
  ring

/-- Explicit solution polynomial $x_6$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_6 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 6 =
      delta ^ 2 + (delta + delta ^ 2) * lam + 2 * delta * lam ^ 2 + delta * lam ^ 3 +
        delta * lam ^ 4 + delta * lam ^ 5 + lam ^ 6 := by
  rw [linearDelaySeq_natDivDelay_step, show (5 : ℕ) / 4 = 1 from rfl,
    linearDelaySeq_natDivFour_5, linearDelaySeq_natDivFour_1]
  ring

/-- Explicit solution polynomial $x_7$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_7 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 7 =
      delta ^ 2 + (delta + delta ^ 2) * lam + (delta + delta ^ 2) * lam ^ 2 + 2 * delta * lam ^ 3 +
        delta * lam ^ 4 + delta * lam ^ 5 + delta * lam ^ 6 + lam ^ 7 := by
  rw [linearDelaySeq_natDivDelay_step, show (6 : ℕ) / 4 = 1 from rfl,
    linearDelaySeq_natDivFour_6, linearDelaySeq_natDivFour_1]
  ring

/-- Explicit solution polynomial $x_8$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_8 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 8 =
      delta ^ 2 + (delta + delta ^ 2) * lam + (delta + delta ^ 2) * lam ^ 2 +
        (delta + delta ^ 2) * lam ^ 3 + 2 * delta * lam ^ 4 + delta * lam ^ 5 + delta * lam ^ 6 +
        delta * lam ^ 7 + lam ^ 8 := by
  rw [linearDelaySeq_natDivDelay_step, show (7 : ℕ) / 4 = 1 from rfl,
    linearDelaySeq_natDivFour_7, linearDelaySeq_natDivFour_1]
  ring

/-- Explicit solution polynomial $x_9$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_9 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 9 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (2 * delta + delta ^ 2) * lam ^ 2 +
        (delta + delta ^ 2) * lam ^ 3 + (delta + delta ^ 2) * lam ^ 4 + 2 * delta * lam ^ 5 +
        delta * lam ^ 6 + delta * lam ^ 7 + delta * lam ^ 8 + lam ^ 9 := by
  rw [linearDelaySeq_natDivDelay_step, show (8 : ℕ) / 4 = 2 from rfl,
    linearDelaySeq_natDivFour_8, linearDelaySeq_natDivFour_2]
  ring

/-- Explicit solution polynomial $x_{10}$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_10 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 10 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (2 * delta + delta ^ 2) * lam ^ 3 + (delta + delta ^ 2) * lam ^ 4 +
        (delta + delta ^ 2) * lam ^ 5 + 2 * delta * lam ^ 6 + delta * lam ^ 7 + delta * lam ^ 8 +
        delta * lam ^ 9 + lam ^ 10 := by
  rw [linearDelaySeq_natDivDelay_step, show (9 : ℕ) / 4 = 2 from rfl,
    linearDelaySeq_natDivFour_9, linearDelaySeq_natDivFour_2]
  ring

/-- Explicit solution polynomial $x_{11}$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_11 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 11 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (delta + 2 * delta ^ 2) * lam ^ 3 + (2 * delta + delta ^ 2) * lam ^ 4 +
        (delta + delta ^ 2) * lam ^ 5 + (delta + delta ^ 2) * lam ^ 6 + 2 * delta * lam ^ 7 +
        delta * lam ^ 8 + delta * lam ^ 9 + delta * lam ^ 10 + lam ^ 11 := by
  rw [linearDelaySeq_natDivDelay_step, show (10 : ℕ) / 4 = 2 from rfl,
    linearDelaySeq_natDivFour_10, linearDelaySeq_natDivFour_2]
  ring

/-- Explicit solution polynomial $x_{12}$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_12 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 12 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (delta + 2 * delta ^ 2) * lam ^ 3 + (delta + 2 * delta ^ 2) * lam ^ 4 +
        (2 * delta + delta ^ 2) * lam ^ 5 + (delta + delta ^ 2) * lam ^ 6 +
        (delta + delta ^ 2) * lam ^ 7 + 2 * delta * lam ^ 8 + delta * lam ^ 9 + delta * lam ^ 10 +
        delta * lam ^ 11 + lam ^ 12 := by
  rw [linearDelaySeq_natDivDelay_step, show (11 : ℕ) / 4 = 2 from rfl,
    linearDelaySeq_natDivFour_11, linearDelaySeq_natDivFour_2]
  ring

/-- Explicit solution polynomial $x_{13}$ for `natDivDelay 4` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFour_13 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 4) 1 13 =
      delta ^ 2 + 2 * delta ^ 2 * lam + 3 * delta ^ 2 * lam ^ 2 +
        (2 * delta + 2 * delta ^ 2) * lam ^ 3 + (delta + 2 * delta ^ 2) * lam ^ 4 +
        (delta + 2 * delta ^ 2) * lam ^ 5 + (2 * delta + delta ^ 2) * lam ^ 6 +
        (delta + delta ^ 2) * lam ^ 7 + (delta + delta ^ 2) * lam ^ 8 + 2 * delta * lam ^ 9 +
        delta * lam ^ 10 + delta * lam ^ 11 + delta * lam ^ 12 + lam ^ 13 := by
  rw [linearDelaySeq_natDivDelay_step, show (12 : ℕ) / 4 = 3 from rfl,
    linearDelaySeq_natDivFour_12, linearDelaySeq_natDivFour_3]
  ring

/-! #### Explicit polynomials for `h(n) = ⌊n / 5⌋` -/

/-- Explicit solution polynomial $x_1$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_1 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 1 =
      delta + lam := by
  rw [linearDelaySeq_natDivDelay_step, Nat.zero_div, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_2$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_2 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 2 =
      delta + delta * lam + lam ^ 2 := by
  rw [linearDelaySeq_natDivDelay_step, show (1 : ℕ) / 5 = 0 from rfl,
    linearDelaySeq_natDivFive_1, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_3$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_3 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 3 =
      delta + delta * lam + delta * lam ^ 2 + lam ^ 3 := by
  rw [linearDelaySeq_natDivDelay_step, show (2 : ℕ) / 5 = 0 from rfl,
    linearDelaySeq_natDivFive_2, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_4$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_4 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 4 =
      delta + delta * lam + delta * lam ^ 2 + delta * lam ^ 3 + lam ^ 4 := by
  rw [linearDelaySeq_natDivDelay_step, show (3 : ℕ) / 5 = 0 from rfl,
    linearDelaySeq_natDivFive_3, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_5$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_5 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 5 =
      delta + delta * lam + delta * lam ^ 2 + delta * lam ^ 3 + delta * lam ^ 4 + lam ^ 5 := by
  rw [linearDelaySeq_natDivDelay_step, show (4 : ℕ) / 5 = 0 from rfl,
    linearDelaySeq_natDivFive_4, linearDelaySeq_zero]
  ring

/-- Explicit solution polynomial $x_6$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_6 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 6 =
      delta ^ 2 + 2 * delta * lam + delta * lam ^ 2 + delta * lam ^ 3 + delta * lam ^ 4 +
        delta * lam ^ 5 + lam ^ 6 := by
  rw [linearDelaySeq_natDivDelay_step, show (5 : ℕ) / 5 = 1 from rfl,
    linearDelaySeq_natDivFive_5, linearDelaySeq_natDivFive_1]
  ring

/-- Explicit solution polynomial $x_7$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_7 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 7 =
      delta ^ 2 + (delta + delta ^ 2) * lam + 2 * delta * lam ^ 2 + delta * lam ^ 3 +
        delta * lam ^ 4 + delta * lam ^ 5 + delta * lam ^ 6 + lam ^ 7 := by
  rw [linearDelaySeq_natDivDelay_step, show (6 : ℕ) / 5 = 1 from rfl,
    linearDelaySeq_natDivFive_6, linearDelaySeq_natDivFive_1]
  ring

/-- Explicit solution polynomial $x_8$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_8 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 8 =
      delta ^ 2 + (delta + delta ^ 2) * lam + (delta + delta ^ 2) * lam ^ 2 + 2 * delta * lam ^ 3 +
        delta * lam ^ 4 + delta * lam ^ 5 + delta * lam ^ 6 + delta * lam ^ 7 + lam ^ 8 := by
  rw [linearDelaySeq_natDivDelay_step, show (7 : ℕ) / 5 = 1 from rfl,
    linearDelaySeq_natDivFive_7, linearDelaySeq_natDivFive_1]
  ring

/-- Explicit solution polynomial $x_9$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_9 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 9 =
      delta ^ 2 + (delta + delta ^ 2) * lam + (delta + delta ^ 2) * lam ^ 2 +
        (delta + delta ^ 2) * lam ^ 3 + 2 * delta * lam ^ 4 + delta * lam ^ 5 + delta * lam ^ 6 +
        delta * lam ^ 7 + delta * lam ^ 8 + lam ^ 9 := by
  rw [linearDelaySeq_natDivDelay_step, show (8 : ℕ) / 5 = 1 from rfl,
    linearDelaySeq_natDivFive_8, linearDelaySeq_natDivFive_1]
  ring

/-- Explicit solution polynomial $x_{10}$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_10 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 10 =
      delta ^ 2 + (delta + delta ^ 2) * lam + (delta + delta ^ 2) * lam ^ 2 +
        (delta + delta ^ 2) * lam ^ 3 + (delta + delta ^ 2) * lam ^ 4 + 2 * delta * lam ^ 5 +
        delta * lam ^ 6 + delta * lam ^ 7 + delta * lam ^ 8 + delta * lam ^ 9 + lam ^ 10 := by
  rw [linearDelaySeq_natDivDelay_step, show (9 : ℕ) / 5 = 1 from rfl,
    linearDelaySeq_natDivFive_9, linearDelaySeq_natDivFive_1]
  ring

/-- Explicit solution polynomial $x_{11}$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_11 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 11 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (2 * delta + delta ^ 2) * lam ^ 2 +
        (delta + delta ^ 2) * lam ^ 3 + (delta + delta ^ 2) * lam ^ 4 +
        (delta + delta ^ 2) * lam ^ 5 + 2 * delta * lam ^ 6 + delta * lam ^ 7 + delta * lam ^ 8 +
        delta * lam ^ 9 + delta * lam ^ 10 + lam ^ 11 := by
  rw [linearDelaySeq_natDivDelay_step, show (10 : ℕ) / 5 = 2 from rfl,
    linearDelaySeq_natDivFive_10, linearDelaySeq_natDivFive_2]
  ring

/-- Explicit solution polynomial $x_{12}$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_12 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 12 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (2 * delta + delta ^ 2) * lam ^ 3 + (delta + delta ^ 2) * lam ^ 4 +
        (delta + delta ^ 2) * lam ^ 5 + (delta + delta ^ 2) * lam ^ 6 + 2 * delta * lam ^ 7 +
        delta * lam ^ 8 + delta * lam ^ 9 + delta * lam ^ 10 + delta * lam ^ 11 + lam ^ 12 := by
  rw [linearDelaySeq_natDivDelay_step, show (11 : ℕ) / 5 = 2 from rfl,
    linearDelaySeq_natDivFive_11, linearDelaySeq_natDivFive_2]
  ring

/-- Explicit solution polynomial $x_{13}$ for `natDivDelay 5` and `x0 = 1`. -/
theorem linearDelaySeq_natDivFive_13 (lam delta : ℝ) :
    linearDelaySeq lam delta (natDivDelay 5) 1 13 =
      delta ^ 2 + 2 * delta ^ 2 * lam + (delta + 2 * delta ^ 2) * lam ^ 2 +
        (delta + 2 * delta ^ 2) * lam ^ 3 + (2 * delta + delta ^ 2) * lam ^ 4 +
        (delta + delta ^ 2) * lam ^ 5 + (delta + delta ^ 2) * lam ^ 6 +
        (delta + delta ^ 2) * lam ^ 7 + 2 * delta * lam ^ 8 + delta * lam ^ 9 + delta * lam ^ 10 +
        delta * lam ^ 11 + delta * lam ^ 12 + lam ^ 13 := by
  rw [linearDelaySeq_natDivDelay_step, show (12 : ℕ) / 5 = 2 from rfl,
    linearDelaySeq_natDivFive_12, linearDelaySeq_natDivFive_2]
  ring

/-- Concrete verification of the maximal delay chain length (`3 < 13`) for `natDivDelay 2` at
horizon `n = 13`, explaining why `δ^3` is the highest power of `δ` in `x₁₃`. -/
theorem maxDelayChainLen_natDivTwo_13 : maxDelayChainLen (natDivDelay 2) 13 = 3 := by
  have hc : IsDelayChain (natDivDelay 2) 13 [12, 5, 1] := by simp [natDivDelay_apply]
  have hlo : 3 ≤ maxDelayChainLen (natDivDelay 2) 13 :=
    hc.length_le_maxDelayChainLen (isCausalDelay_natDivDelay 2)
  have h2 : ∀ n ≤ 2, maxDelayChainLen (natDivDelay 2) n ≤ 1 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [maxDelayChainLen_succ (isCausalDelay_natDivDelay 2), natDivDelay_apply,
        show k / 2 = 0 by omega, maxDelayChainLen_zero]
      have hk := ih (by omega)
      omega
  have h6 : ∀ n ≤ 6, maxDelayChainLen (natDivDelay 2) n ≤ 2 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [maxDelayChainLen_succ (isCausalDelay_natDivDelay 2), natDivDelay_apply]
      have hk := ih (by omega)
      have hhk := h2 (k / 2) (by omega)
      omega
  have h13 : ∀ n ≤ 13, maxDelayChainLen (natDivDelay 2) n ≤ 3 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [maxDelayChainLen_succ (isCausalDelay_natDivDelay 2), natDivDelay_apply]
      have hk := ih (by omega)
      have hhk := h6 (k / 2) (by omega)
      omega
  exact le_antisymm (h13 13 le_rfl) hlo

end AppendixPolynomials

end Dynamics.Pantograph
