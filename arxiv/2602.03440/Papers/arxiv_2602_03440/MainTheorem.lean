module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Merve Mutluer, "A New
   Expression for the Bernoulli Numbers and its Applications", arXiv:2602.03440,
   https://arxiv.org/abs/2602.03440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2602_03440.Preliminaries

import Mathlib.Tactic

/-!
# Main Theorem: Harmonic–Stirling Convolution Formula for Bernoulli Numbers

This module formalizes the main identity and its immediate special cases from Levent Kargın and
Merve Mutluer's *A New Expression for the Bernoulli Numbers and its Applications*
(`arXiv:2602.03440`, Sections 1 and 3 of `KM-arxiv.tex`):

- The finite discrete harmonic–Stirling convolution
  $\mathcal{B}_{n, j} = \sum_{k=j}^n (-1)^{k-j} \genfrac{\{}{\}}{0pt}{}{n}{k}
  \genfrac{[}{]}{0pt}{}{k}{j} H_k$ (`bernoulliHarmonicSum`), together with its boundary values
  $\mathcal{B}_{m, 0} = 0$, $\mathcal{B}_{0, j} = 0$, $\mathcal{B}_{n, n} = H_n$, and
  $\mathcal{B}_{n, j} = 0$ for $n < j$.
- The Section 3 recurrence proof: splitting via the Stirling second-kind recurrence
  (Eq. `\eqref{3}`), reducing $\mathcal{B}_{n+1, j}$ to
  $\mathcal{B}_{n, j-1} + \binom{n}{j}\frac{B_{n+1-j}}{n+1-j}$ via `shifted_worpitzky_succ`,
  iterating down to $j = 0$ (Eq. `\eqref{2}`), and evaluating the binomial sum via Gould's
  hockey-stick identity (Eq. `\eqref{8}`).
- The Main Theorem (Eq. `\eqref{1}`): for all $0 \le j < n$,
  $\mathcal{B}_{n, j} = \left(\binom{n}{j} - 1\right) \frac{B_{n-j}}{n-j}$, along with the
  diagonal value $H_n$ at $j = n$, a piecewise version for $0 \le j \le n$, and explicit
  counterexamples showing the failure of Eq. `\eqref{1}` as written at $j = n$.
- The three Section 1 special cases at $j = 1$ (Eq. `\eqref{6}`), $j = 2$ (Eq. `\eqref{7}`), and
  $j = 3$.

## Main declarations

- `Papers.arxiv_2602_03440.bernoulliHarmonicSum`, `bernoulliHarmonicSum_def`,
  `bernoulliHarmonicSum_of_lt`, `bernoulliHarmonicSum_diag`, `bernoulliHarmonicSum_zero_right`,
  `bernoulliHarmonicSum_zero_left`
- `Papers.arxiv_2602_03440.bernoulliHarmonicSum_succ_split`,
  `bernoulliHarmonicSum_succ_eq_add`, `hockey_stick_choose`, `sum_choose_sub_eq_choose_sub_one`,
  `sum_choose_sub_eq_choose_sub_one_rat`, `bernoulliHarmonicSum_reduction`
- `Papers.arxiv_2602_03440.bernoulliHarmonicSum_eq`, `mainTheorem`, `mainTheorem_diag`,
  `mainTheorem_piecewise`, `not_mainTheorem_at_one_one`, `not_mainTheorem_diag`
- `Papers.arxiv_2602_03440.sum_stirlingSecond_factorial_harmonic`,
  `sum_stirlingSecond_factorial_harmonic_sq`,
  `sum_stirlingSecond_factorial_generalizedHarmonic`

## Source correspondence

- `KM-arxiv.tex`, Section 1: Eq. `\eqref{6}` (L141) is
  `sum_stirlingSecond_factorial_harmonic`; Eq. `\eqref{7}` (L147) is
  `sum_stirlingSecond_factorial_harmonic_sq`; Eq. `\eqref{1}` (L183–199) is `mainTheorem` (for
  $0 \le j < n$), `mainTheorem_diag` ($j = n$), `mainTheorem_piecewise` ($0 \le j \le n$), and
  `not_mainTheorem_at_one_one`, `not_mainTheorem_diag`; the $j = 3$ specialization (L218–225) is
  `sum_stirlingSecond_factorial_generalizedHarmonic`.
- Section 3: $\mathcal{B}_{n, j}$ (L867–876) is `bernoulliHarmonicSum`; Eq. `\eqref{3}` (L898–918)
  is `bernoulliHarmonicSum_succ_split`; L1000 is `bernoulliHarmonicSum_succ_eq_add`; Eq. `\eqref{2}`
  (L1009, corrected from $\mathcal{B}_{n-j, 0}$ to $\mathcal{B}_{n+1-j, 0}$, both equal to $0$) is
  `bernoulliHarmonicSum_reduction`; Eq. `\eqref{8}` (L1014) is `sum_choose_sub_eq_choose_sub_one`;
  L1018 (Gould) is `hockey_stick_choose`.

## Formalization Notes and formalization notes

- In `KM-arxiv.tex` (`arXiv:2602.03440`), Eq. `\eqref{1}` (L184–197) is stated for all
  $0 \le j \le n$. At the boundary $j = n$ ($1 \le n$), the right-hand side has $n - j = 0$ in the
  denominator (evaluating to $0$ under Lean's totalized division, and indeterminate $0 / 0$
  analytically), whereas the left-hand side evaluates to $H_n > 0$ (`mainTheorem_diag`,
  `not_mainTheorem_at_one_one`, `not_mainTheorem_diag`). In contrast, the three specialized
  identities at $j = 1, 2, 3$ remain valid at $n = 1, 2, 3$ respectively because the factor
  $(n - j)$ cancels algebraically before setting $j = n$.
- **Formalization note**: In Eq. `\eqref{2}` (L1009), the leading term is printed as
  $\mathcal{B}_{n - j, 0}$ whereas the $j$-step iteration from $(n + 1, j)$ reaches
  $\mathcal{B}_{n + 1 - j, 0}$; since $\mathcal{B}_{m, 0} = 0$ for every $m \in \mathbb{N}$
  (`bernoulliHarmonicSum_zero_right`), both expressions vanish identically.
-/

@[expose] public section

namespace Papers.arxiv_2602_03440

open Finset

/-! ### 1. Main harmonic–Stirling convolution and boundary values -/

section DefinitionAndBoundaries

/-- The finite harmonic–Stirling convolution
$\mathcal{B}_{n, j} = \sum_{k=j}^n (-1)^{k-j} \genfrac{\{}{\}}{0pt}{}{n}{k}
\genfrac{[}{]}{0pt}{}{k}{j} H_k \in \mathbb{Q}$. -/
def bernoulliHarmonicSum (n j : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc j n,
    (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
      harmonic k

/-- Definitional unfolding of `bernoulliHarmonicSum`. -/
theorem bernoulliHarmonicSum_def (n j : ℕ) :
    bernoulliHarmonicSum n j =
      ∑ k ∈ Finset.Icc j n,
        (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          harmonic k :=
  rfl

/-- Above the diagonal ($n < j$), the sum is empty so $\mathcal{B}_{n, j} = 0$. -/
theorem bernoulliHarmonicSum_of_lt {n j : ℕ} (hnj : n < j) :
    bernoulliHarmonicSum n j = 0 := by
  rw [bernoulliHarmonicSum_def, Finset.Icc_eq_empty (Nat.not_le_of_gt hnj), Finset.sum_empty]

/-- Diagonal evaluation $\mathcal{B}_{n, n} = H_n$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem bernoulliHarmonicSum_diag (n : ℕ) : bernoulliHarmonicSum n n = harmonic n := by
  rw [bernoulliHarmonicSum_def, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero,
    Nat.stirlingSecond_self, Nat.stirlingFirst_self]
  simp

/-- Column-zero evaluation $\mathcal{B}_{m, 0} = 0$ for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem bernoulliHarmonicSum_zero_right (m : ℕ) : bernoulliHarmonicSum m 0 = 0 := by
  rw [bernoulliHarmonicSum_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k => simp [Nat.stirlingFirst_succ_zero]

/-- Row-zero evaluation $\mathcal{B}_{0, j} = 0$ for every $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem bernoulliHarmonicSum_zero_left (j : ℕ) : bernoulliHarmonicSum 0 j = 0 := by
  cases j with
  | zero => exact bernoulliHarmonicSum_zero_right 0
  | succ j => exact bernoulliHarmonicSum_of_lt (Nat.succ_pos j)

end DefinitionAndBoundaries

/-! ### 2. Recurrence, binomial identities, and reduction formula -/

section RecurrenceAndReduction

/-- Decomposition of $\mathcal{B}_{n+1, j}$ obtained from the recurrence
$\genfrac{\{}{\}}{0pt}{}{n+1}{k} = k \genfrac{\{}{\}}{0pt}{}{n}{k} +
\genfrac{\{}{\}}{0pt}{}{n}{k-1}$ for all $n, j \in \mathbb{N}$. -/
theorem bernoulliHarmonicSum_succ_split (n j : ℕ) :
    bernoulliHarmonicSum (n + 1) j =
      (∑ k ∈ Finset.Icc j (n + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          (k : ℚ) * harmonic k) +
      (∑ k ∈ Finset.Icc j (n + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n (k - 1) : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          harmonic k) := by
  rw [bernoulliHarmonicSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.stirlingSecond_succ_succ n k]
    push_cast
    ring

/-- One-step reduction formula: for $1 \le j \le n$,
$\mathcal{B}_{n+1, j} = \mathcal{B}_{n, j-1} + \binom{n}{j} \frac{B_{n+1-j}}{n+1-j}$. -/
theorem bernoulliHarmonicSum_succ_eq_add {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    bernoulliHarmonicSum (n + 1) j =
      bernoulliHarmonicSum n (j - 1) +
        (n.choose j : ℚ) * _root_.bernoulli (n + 1 - j) / ((n : ℚ) + 1 - (j : ℚ)) := by
  have hIcc : Finset.Icc (j - 1) n = insert (j - 1) (Finset.Icc j n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : j - 1 ∉ Finset.Icc j n := by
    simp only [Finset.mem_Icc]
    omega
  have hS1 :
      ∑ k ∈ Finset.Icc j (n + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          (k : ℚ) * harmonic k =
        (∑ k ∈ Finset.Icc j n,
          (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) *
            (Nat.stirlingFirst (k + 1) j : ℚ) * harmonic k) +
        (∑ k ∈ Finset.Icc j n,
          (-1 : ℚ) ^ (k - (j - 1)) * (Nat.stirlingSecond n k : ℚ) *
            (Nat.stirlingFirst k (j - 1) : ℚ) * harmonic k) := by
    rw [Finset.sum_Icc_succ_top (by omega : j ≤ n + 1),
      Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hk).1
    have hrec : Nat.stirlingFirst (k + 1) j =
        k * Nat.stirlingFirst k j + Nat.stirlingFirst k (j - 1) := by
      have h := Nat.stirlingFirst_succ_succ k (j - 1)
      rwa [Nat.sub_add_cancel hj] at h
    have hpow : (-1 : ℚ) ^ (k - (j - 1)) = -((-1 : ℚ) ^ (k - j)) := by
      rw [show k - (j - 1) = (k - j) + 1 by omega, pow_succ]
      ring
    rw [hrec, hpow]
    push_cast
    ring
  have hS2_reindex :
      ∑ k ∈ Finset.Icc j (n + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n (k - 1) : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          harmonic k =
        ∑ r ∈ Finset.Icc (j - 1) n,
          (-1 : ℚ) ^ (r + 1 - j) * (Nat.stirlingSecond n r : ℚ) *
            (Nat.stirlingFirst (r + 1) j : ℚ) * harmonic (r + 1) := by
    symm
    refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkj, hkn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r _
      simp
  have hS2 :
      ∑ k ∈ Finset.Icc j (n + 1),
        (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n (k - 1) : ℚ) * (Nat.stirlingFirst k j : ℚ) *
          harmonic k =
        (Nat.stirlingSecond n (j - 1) : ℚ) * harmonic (j - 1) -
          (∑ r ∈ Finset.Icc j n,
            (-1 : ℚ) ^ (r - j) * (Nat.stirlingSecond n r : ℚ) *
              (Nat.stirlingFirst (r + 1) j : ℚ) * harmonic r) +
          (n.choose j : ℚ) * _root_.bernoulli (n + 1 - j) / ((n : ℚ) + 1 - (j : ℚ)) := by
    rw [hS2_reindex]
    have hsplit :
        ∑ r ∈ Finset.Icc (j - 1) n,
          (-1 : ℚ) ^ (r + 1 - j) * (Nat.stirlingSecond n r : ℚ) *
            (Nat.stirlingFirst (r + 1) j : ℚ) * harmonic (r + 1) =
          (∑ r ∈ Finset.Icc (j - 1) n,
            (-1 : ℚ) ^ (r + 1 - j) * (Nat.stirlingSecond n r : ℚ) *
              (Nat.stirlingFirst (r + 1) j : ℚ) * harmonic r) +
          (∑ r ∈ Finset.Icc (j - 1) n,
            (-1 : ℚ) ^ (r + 1 - j) / (r + 1 : ℚ) * (Nat.stirlingSecond n r : ℚ) *
              (Nat.stirlingFirst (r + 1) j : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [harmonic_succ r]
      push_cast
      ring
    rw [hsplit, shifted_worpitzky_succ hj hjn, hIcc, Finset.sum_insert hnotmem]
    have hbot :
        (-1 : ℚ) ^ (j - 1 + 1 - j) * (Nat.stirlingSecond n (j - 1) : ℚ) *
          (Nat.stirlingFirst (j - 1 + 1) j : ℚ) * harmonic (j - 1) =
          (Nat.stirlingSecond n (j - 1) : ℚ) * harmonic (j - 1) := by
      rw [Nat.sub_add_cancel hj, Nat.sub_self, pow_zero, Nat.stirlingFirst_self]
      ring
    have hneg :
        ∑ r ∈ Finset.Icc j n,
          (-1 : ℚ) ^ (r + 1 - j) * (Nat.stirlingSecond n r : ℚ) *
            (Nat.stirlingFirst (r + 1) j : ℚ) * harmonic r =
          -(∑ r ∈ Finset.Icc j n,
            (-1 : ℚ) ^ (r - j) * (Nat.stirlingSecond n r : ℚ) *
              (Nat.stirlingFirst (r + 1) j : ℚ) * harmonic r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hjr : j ≤ r := (Finset.mem_Icc.mp hr).1
      have hpow : (-1 : ℚ) ^ (r + 1 - j) = -((-1 : ℚ) ^ (r - j)) := by
        rw [show r + 1 - j = (r - j) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      ring
    rw [hbot, hneg]
    ring
  have hB :
      bernoulliHarmonicSum n (j - 1) =
        (Nat.stirlingSecond n (j - 1) : ℚ) * harmonic (j - 1) +
          ∑ k ∈ Finset.Icc j n,
            (-1 : ℚ) ^ (k - (j - 1)) * (Nat.stirlingSecond n k : ℚ) *
              (Nat.stirlingFirst k (j - 1) : ℚ) * harmonic k := by
    rw [bernoulliHarmonicSum_def, hIcc, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero,
      Nat.stirlingFirst_self]
    ring
  rw [bernoulliHarmonicSum_succ_split, hS1, hS2, hB]
  ring

/-- Gould's hockey-stick binomial identity
$\sum_{k=0}^n \binom{x + k}{k} = \binom{x + n + 1}{n}$ for all $x, n \in \mathbb{N}$. -/
theorem hockey_stick_choose (x n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (x + k).choose k = (x + n + 1).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show x + (n + 1) = x + n + 1 by omega,
      show x + n + 1 + 1 = (x + n + 1) + 1 by rfl, Nat.choose_succ_succ (x + n + 1) n, add_comm]

/-- Reversed hockey-stick binomial sum: for $j \le n + 1$,
$\sum_{k=0}^{j - 1} \binom{n - k}{j - k} = \binom{n + 1}{j} - 1$. -/
theorem sum_choose_sub_eq_choose_sub_one {n j : ℕ} (hjn : j ≤ n + 1) :
    ∑ k ∈ Finset.range j, (n - k).choose (j - k) = (n + 1).choose j - 1 := by
  rcases eq_or_lt_of_le hjn with rfl | hlt
  · have hzero : ∑ k ∈ Finset.range (n + 1), (n - k).choose (n + 1 - k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n + 1 := Finset.mem_range.mp hk
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.choose_self, Nat.sub_self]
  · have hle : j ≤ n := Nat.lt_succ_iff.mp hlt
    have hsum :
        (∑ k ∈ Finset.range j, (n - k).choose (j - k)) + 1 = (n + 1).choose j := by
      have hhs := hockey_stick_choose (n - j) j
      have htop : n - j + j + 1 = n + 1 := by omega
      rw [htop, Finset.sum_range_succ'] at hhs
      simp only [add_zero, Nat.choose_zero_right] at hhs
      rw [← hhs]
      congr 1
      refine Finset.sum_bij (fun k _ ↦ j - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨j - 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have h1 : n - k = n - j + (j - 1 - k + 1) := by omega
        have h2 : j - k = j - 1 - k + 1 := by omega
        rw [h1, h2]
    omega

/-- Rational-cast form of `sum_choose_sub_eq_choose_sub_one`: for $j \le n + 1$,
$\sum_{k=0}^{j - 1} \binom{n - k}{j - k} = \binom{n + 1}{j} - 1 \in \mathbb{Q}$. -/
theorem sum_choose_sub_eq_choose_sub_one_rat {n j : ℕ} (hjn : j ≤ n + 1) :
    ∑ k ∈ Finset.range j, ((n - k).choose (j - k) : ℚ) = ((n + 1).choose j : ℚ) - 1 := by
  have hpos : 1 ≤ (n + 1).choose j := Nat.choose_pos hjn
  have hnat : ((∑ k ∈ Finset.range j, (n - k).choose (j - k) : ℕ) : ℚ) =
      (((n + 1).choose j - 1 : ℕ) : ℚ) := by
    exact_mod_cast sum_choose_sub_eq_choose_sub_one hjn
  simpa [Nat.cast_sum, Nat.cast_sub hpos] using hnat

/-- Iterated reduction formula: for $j \le n$,
$\mathcal{B}_{n+1, j} = \mathcal{B}_{n+1-j, 0} +
\frac{B_{n+1-j}}{n+1-j} \sum_{k=0}^{j - 1} \binom{n - k}{j - k}$. -/
theorem bernoulliHarmonicSum_reduction {n j : ℕ} (hjn : j ≤ n) :
    bernoulliHarmonicSum (n + 1) j =
      bernoulliHarmonicSum (n + 1 - j) 0 +
        (_root_.bernoulli (n + 1 - j) / ((n : ℚ) + 1 - (j : ℚ))) *
          ∑ k ∈ Finset.range j, ((n - k).choose (j - k) : ℚ) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hjm : j ≤ m := by omega
    rw [bernoulliHarmonicSum_succ_eq_add (Nat.succ_pos j) hjn]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_eq_add_one]
    rw [ih hjm]
    have hcast : ((m + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ) = (m : ℚ) + 1 - (j : ℚ) := by
      push_cast
      ring
    have hbin :
        ((m + 1).choose (j + 1) : ℚ) + ∑ k ∈ Finset.range j, ((m - k).choose (j - k) : ℚ) =
          ∑ k ∈ Finset.range (j + 1), (((m + 1) - k).choose ((j + 1) - k) : ℚ) := by
      rw [Finset.sum_range_succ' (fun k ↦ (((m + 1) - k).choose ((j + 1) - k) : ℚ)) j,
        add_comm]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [hcast]
    calc
      bernoulliHarmonicSum (m + 1 - j) 0 +
          _root_.bernoulli (m + 1 - j) / ((m : ℚ) + 1 - (j : ℚ)) *
            ∑ k ∈ Finset.range j, ((m - k).choose (j - k) : ℚ) +
          ((m + 1).choose (j + 1) : ℚ) * _root_.bernoulli (m + 1 - j) /
            ((m : ℚ) + 1 - (j : ℚ))
          = bernoulliHarmonicSum (m + 1 - j) 0 +
              _root_.bernoulli (m + 1 - j) / ((m : ℚ) + 1 - (j : ℚ)) *
                (((m + 1).choose (j + 1) : ℚ) +
                  ∑ k ∈ Finset.range j, ((m - k).choose (j - k) : ℚ)) := by
            ring
      _ = bernoulliHarmonicSum (m + 1 - j) 0 +
            _root_.bernoulli (m + 1 - j) / ((m : ℚ) + 1 - (j : ℚ)) *
              ∑ k ∈ Finset.range (j + 1), (((m + 1) - k).choose ((j + 1) - k) : ℚ) := by
            rw [hbin]

end RecurrenceAndReduction

/-! ### 3. Main Theorem, diagonal case, and boundary counterexamples -/

section MainTheoremSection

private lemma harmonic_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonic n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [zero_add, harmonic_succ, harmonic_zero]
    norm_num
  | succ m ih =>
    have ih' := ih (Nat.le_add_left 1 m)
    rw [harmonic_succ]
    positivity

/-- Closed form for `bernoulliHarmonicSum`: for all $n, j \in \mathbb{N}$ with $j < n$,
$\mathcal{B}_{n, j} = \left(\binom{n}{j} - 1\right) \frac{B_{n - j}}{n - j}$. -/
theorem bernoulliHarmonicSum_eq {n j : ℕ} (hj : j < n) :
    bernoulliHarmonicSum n j =
      ((n.choose j : ℚ) - 1) * _root_.bernoulli (n - j) / ((n : ℚ) - (j : ℚ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hjm : j ≤ m := by omega
  rw [bernoulliHarmonicSum_reduction hjm, bernoulliHarmonicSum_zero_right, zero_add,
    sum_choose_sub_eq_choose_sub_one_rat (by omega : j ≤ m + 1)]
  push_cast
  ring

/-- Main Theorem: for all $n, j \in \mathbb{N}$ with $j < n$,
$\sum_{k=j}^n (-1)^{k-j} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{j} H_k =
\left(\binom{n}{j} - 1\right) \frac{B_{n-j}}{n-j}$. -/
theorem mainTheorem {n j : ℕ} (hj : j < n) :
    ∑ k ∈ Finset.Icc j n,
      (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
        harmonic k =
      ((n.choose j : ℚ) - 1) * _root_.bernoulli (n - j) / ((n : ℚ) - (j : ℚ)) := by
  rw [← bernoulliHarmonicSum_def]
  exact bernoulliHarmonicSum_eq hj

/-- Diagonal evaluation ($j = n$) of the Main Theorem sum:
$\sum_{k=n}^n (-1)^{k-n} \genfrac{\{}{\}}{0pt}{}{n}{k} \genfrac{[}{]}{0pt}{}{k}{n} H_k = H_n$. -/
theorem mainTheorem_diag (n : ℕ) :
    ∑ k ∈ Finset.Icc n n,
      (-1 : ℚ) ^ (k - n) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k n : ℚ) *
        harmonic k =
      harmonic n := by
  rw [← bernoulliHarmonicSum_def]
  exact bernoulliHarmonicSum_diag n

/-- Piecewise Main Theorem valid for all $0 \le j \le n$, returning $H_n$ at $j = n$ and
$\left(\binom{n}{j} - 1\right) \frac{B_{n-j}}{n-j}$ for $j < n$. -/
theorem mainTheorem_piecewise {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n,
      (-1 : ℚ) ^ (k - j) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k j : ℚ) *
        harmonic k =
      if j = n then harmonic n
      else ((n.choose j : ℚ) - 1) * _root_.bernoulli (n - j) / ((n : ℚ) - (j : ℚ)) := by
  rcases eq_or_lt_of_le hjn with rfl | hj
  · rw [ite_eq_left rfl]
    exact mainTheorem_diag j
  · rw [ite_eq_right hj.ne]
    exact mainTheorem hj

/-- Boundary counterexample at $(n, j) = (1, 1)$: the Main Theorem sum evaluates to $1$, whereas
the closed-form right-hand side vanishes ($0 / 0 = 0$ under totalized division). -/
theorem not_mainTheorem_at_one_one :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1,
      (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond 1 k : ℚ) * (Nat.stirlingFirst k 1 : ℚ) *
        harmonic k ≠
      (((1 : ℕ).choose 1 : ℚ) - 1) * _root_.bernoulli (1 - 1) / ((1 : ℚ) - (1 : ℚ)) := by
  rw [mainTheorem_diag, harmonic_succ, harmonic_zero]
  norm_num

/-- Diagonal counterexample for every $n \ge 1$ at $j = n$: the Main Theorem sum equals
$H_n > 0$, whereas the right-hand side has zero denominator $n - n = 0$ and vanishes. -/
theorem not_mainTheorem_diag {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc n n,
      (-1 : ℚ) ^ (k - n) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k n : ℚ) *
        harmonic k ≠
      ((n.choose n : ℚ) - 1) * _root_.bernoulli (n - n) / ((n : ℚ) - (n : ℚ)) := by
  rw [mainTheorem_diag, sub_self, div_zero]
  exact ne_of_gt (harmonic_pos_of_pos hn)

end MainTheoremSection

/-! ### 4. Section 1 special cases ($j = 1, 2, 3$) -/

section SpecialCases

/-- First specialization ($j = 1$): for every integer $n \ge 1$,
$\sum_{k=1}^n (-1)^{k-1} \genfrac{\{}{\}}{0pt}{}{n}{k} (k - 1)!\, H_k = B_{n - 1}$. -/
theorem sum_stirlingSecond_factorial_harmonic {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
        harmonic k =
      _root_.bernoulli (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp [Nat.stirlingSecond_self, harmonic_succ, bernoulli_zero]
  · have h := mainTheorem hlt
    have hlhs :
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
            harmonic k =
          ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k 1 : ℚ) *
              harmonic k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [stirlingFirst_one_right_of_pos hk1]
    have hden : ((n : ℚ) - 1) ≠ 0 := by
      have : (1 : ℚ) < (n : ℚ) := Nat.one_lt_cast.mpr hlt
      linarith
    rw [hlhs, h, Nat.choose_one_right, Nat.cast_one]
    field_simp [hden]

/-- Second specialization ($j = 2$): for every integer $n \ge 2$,
$\sum_{k=2}^n (-1)^k \genfrac{\{}{\}}{0pt}{}{n}{k} (k - 1)!\, H_{k-1} H_k =
\frac{n + 1}{2} B_{n - 2}$. -/
theorem sum_stirlingSecond_factorial_harmonic_sq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n,
      (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
        harmonic (k - 1) * harmonic k =
      ((n : ℚ) + 1) / 2 * _root_.bernoulli (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self, Nat.sub_self,
      bernoulli_zero]
    rw [show (2 - 1 : ℕ) = 1 by rfl, Nat.factorial_one, harmonic_succ 1, harmonic_succ 0,
      harmonic_zero]
    norm_num
  · have h := mainTheorem hlt
    have hlhs :
        ∑ k ∈ Finset.Icc 2 n,
          (-1 : ℚ) ^ k * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
            harmonic (k - 1) * harmonic k =
          ∑ k ∈ Finset.Icc 2 n,
            (-1 : ℚ) ^ (k - 2) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k 2 : ℚ) *
              harmonic k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hpow : (-1 : ℚ) ^ k = (-1 : ℚ) ^ (k - 2) := by
        rw [show k = (k - 2) + 2 by omega, pow_add]
        norm_num
      rw [hpow, stirlingFirst_two_right hk1]
      ring
    have hch : 2 * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
      have hnat : n.choose 2 * 2 = n * (n - 1) := by
        have hm := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ n)
        have h1 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
        have h2 : (n - 1) * (n - 2).factorial = (n - 1).factorial :=
          Nat.mul_factorial_pred (by omega)
        have hm' : n.choose 2 * 2 * (n - 2).factorial = n * (n - 1) * (n - 2).factorial := by
          calc
            n.choose 2 * 2 * (n - 2).factorial
                = n.choose 2 * Nat.factorial 2 * (n - 2).factorial := by rw [Nat.factorial_two]
            _ = n.factorial := hm
            _ = n * (n - 1).factorial := h1.symm
            _ = n * ((n - 1) * (n - 2).factorial) := by rw [h2]
            _ = n * (n - 1) * (n - 2).factorial := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 2)) hm'
      have hq : (n.choose 2 : ℚ) * 2 = (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hq
      linarith
    have hden : ((n : ℚ) - 2) ≠ 0 := by
      have : (2 : ℚ) < (n : ℚ) := by exact_mod_cast hlt
      linarith
    rw [hlhs, h]
    simp only [Nat.cast_ofNat]
    field_simp [hden]
    linear_combination _root_.bernoulli (n - 2) * hch

/-- Third specialization ($j = 3$): for every integer $n \ge 3$,
$\sum_{k=3}^n (-1)^{k-1} \genfrac{\{}{\}}{0pt}{}{n}{k} (k - 1)!
\left(H_{k-1}^2 - H_{k-1}^{(2)}\right) H_k = \frac{n^2 + 2}{3} B_{n - 3}$. -/
theorem sum_stirlingSecond_factorial_generalizedHarmonic {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.Icc 3 n,
      (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
        (harmonic (k - 1) ^ 2 - generalizedHarmonic 2 (k - 1)) * harmonic k =
      (((n : ℚ) ^ 2 + 2) / 3) * _root_.bernoulli (n - 3) := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self, Nat.sub_self,
      bernoulli_zero]
    rw [show (3 - 1 : ℕ) = 2 by rfl, Nat.factorial_two, harmonic_succ 2, harmonic_succ 1,
      harmonic_succ 0, harmonic_zero, generalizedHarmonic_succ, generalizedHarmonic_succ,
      generalizedHarmonic_zero]
    norm_num
  · have h := mainTheorem hlt
    have hlhs :
        ∑ k ∈ Finset.Icc 3 n,
          (-1 : ℚ) ^ (k - 1) * (Nat.stirlingSecond n k : ℚ) * ((k - 1).factorial : ℚ) *
            (harmonic (k - 1) ^ 2 - generalizedHarmonic 2 (k - 1)) * harmonic k =
          2 * ∑ k ∈ Finset.Icc 3 n,
            (-1 : ℚ) ^ (k - 3) * (Nat.stirlingSecond n k : ℚ) * (Nat.stirlingFirst k 3 : ℚ) *
              harmonic k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : 1 ≤ k := by omega
      have hpow : (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (k - 3) := by
        rw [show k - 1 = (k - 3) + 2 by omega, pow_add]
        norm_num
      rw [hpow, stirlingFirst_three_right hk1]
      ring
    have hch : 6 * (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
      have hnat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        have hm := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n)
        have h1 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
        have h2 : (n - 1) * (n - 2).factorial = (n - 1).factorial :=
          Nat.mul_factorial_pred (by omega)
        have h3 : (n - 2) * (n - 3).factorial = (n - 2).factorial :=
          Nat.mul_factorial_pred (by omega)
        have hm' : n.choose 3 * 6 * (n - 3).factorial =
            n * (n - 1) * (n - 2) * (n - 3).factorial := by
          calc
            n.choose 3 * 6 * (n - 3).factorial
                = n.choose 3 * Nat.factorial 3 * (n - 3).factorial := by
              rw [show (3 : ℕ).factorial = 6 by decide]
            _ = n.factorial := hm
            _ = n * (n - 1).factorial := h1.symm
            _ = n * ((n - 1) * (n - 2).factorial) := by rw [h2]
            _ = n * ((n - 1) * ((n - 2) * (n - 3).factorial)) := by rw [h3]
            _ = n * (n - 1) * (n - 2) * (n - 3).factorial := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n - 3)) hm'
      have hq : (n.choose 3 : ℚ) * 6 = (n : ℚ) * ((n - 1 : ℕ) : ℚ) * ((n - 2 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
        Nat.cast_one, Nat.cast_two] at hq
      linarith
    have hden : ((n : ℚ) - 3) ≠ 0 := by
      have : (3 : ℚ) < (n : ℚ) := by exact_mod_cast hlt
      linarith
    rw [hlhs, h]
    simp only [Nat.cast_ofNat]
    field_simp [hden]
    linear_combination _root_.bernoulli (n - 3) * hch

end SpecialCases

end Papers.arxiv_2602_03440
