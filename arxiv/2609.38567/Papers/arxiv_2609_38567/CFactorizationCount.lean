module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Hylock, Matthew C. Lettington, Karl
   Michael Schmidt, "On c-polynomial factorisations", arXiv:2609.38567,
   https://arxiv.org/abs/2609.38567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PathProfileColoring
public import PaperLib.NumberTheory.ArithmeticFunction.AssociatedDivisorInversion
public import Papers.arxiv_2609_38567.JointFactorization

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic.Ring

/-!
# Precise Path Chromatic Polynomial and Joint Factorisation Counting Formulae

This module formalizes Section 3 of Hylock, Lettington, and Schmidt (`arXiv:2609.38567`,
`cPFJOF_arXiv.tex`), establishing MacMahon's prime-factorisation formula for $c_L(n)$, the path
chromatic polynomial $P(L, m)$, the precise chromatic polynomial $P^\#(L, m)$ and its Stirling
formula, unlabeled path colorings, the reconciliation between the two counting formulae for
$\mathcal{N}_m(n)$ via associated divisor functions $c_L^{(-L)}(n)$, and the tuple stratification
and multinomial infinite series for $\mathcal{N}_{(n_1, \dots, n_m)}$ under standard Lean axioms.

## Source correspondence

* Section 3, MacMahon's formula (`cPFJOF_arXiv.tex`, lines 422--431):
  `cast_nontrivialDivisor_eq_macmahon`.
* Section 3, Definition 5, Theorem 2, and Remark 3
  (`\label{rmk:pcp}`, `cPFJOF_arXiv.tex`, lines 441--544):
  `pathChromaticCount_eq`, `cast_factorial_mul_stirlingSecond_eq_alternating_sum`,
  `precisePathChromaticCount_eq_zero_of_lt`, `precisePathChromaticCount_one_left`,
  `precisePathChromaticCount_one_right_of_gt_one`,
  `pathChromaticCount_eq_sum_precisePathChromaticCount_mul_choose`,
  `precisePathChromaticCount_recurrence`, `mul_sub_one_pow_eq_sum_stirlingSecond_mul_choose`,
  `factorial_mul_stirlingSecond_recurrence`,
  `precisePathChromaticCount_eq_factorial_mul_stirlingSecond`,
  `card_unlabeledPreciseColoring_pathGraph`.
* Section 3, Remark 4(a) (`\label{eq:Nm}`, `cPFJOF_arXiv.tex`, lines 560--599):
  `cast_card_mPartJOF_eq_sum_assocDivisorNeg`.
* Section 3, Remark 4(b) (`\label{eq:Ntup}`, `cPFJOF_arXiv.tex`, lines 600--613):
  `mPartJOFEquivSigmaTupleJOF`, `card_mPartJOF_eq_sum_card_tupleJOF`, `tupleJOFFiberEquiv`,
  `card_tupleJOF_eq_sum_pathProfileColoringCount`, `cast_card_tupleJOF_eq_sum_assocDivisorNeg`,
  `summable_multinomial_mul_prod_assocDivisorNeg`, `cast_card_tupleJOF_eq_tsum`.
-/

public section

namespace Papers.arxiv_2609_38567

open scoped ArithmeticFunction.Omega Finset

/-! ### Section 3: MacMahon formula, path chromatic polynomial, and Theorem 2 (`thm:pcp`) -/

/-- MacMahon's prime-factorisation formula for the non-trivial divisor function $c_L(n)$ (`1 ≤ n`):
$c_L(n) = \sum_{k=0}^L (-1)^k \binom{L}{k} \prod_{p \in \mathcal{P}(n)}
\binom{v_p(n) + L - k - 1}{v_p(n)}$. -/
theorem cast_nontrivialDivisor_eq_macmahon {n : ℕ} (hn : 1 ≤ n) (L : ℕ) :
    (ArithmeticFunction.nontrivialDivisor L n : ℤ) =
      ∑ k ∈ Finset.range (L + 1),
        (-1 : ℤ) ^ k * (L.choose k : ℤ) *
          ∏ p ∈ n.primeFactors,
            ((n.factorization p + L - k - 1).choose (n.factorization p) : ℤ) :=
  ArithmeticFunction.cast_nontrivialDivisor_eq_sum_choose (Nat.pos_iff_ne_zero.mp hn) L

/-- Chromatic polynomial of the $L$-vertex path graph (`1 ≤ L`):
$P(L, m) = m (m - 1)^{L - 1}$. -/
theorem pathChromaticCount_eq {L : ℕ} (hL : 1 ≤ L) (m : ℕ) :
    SimpleGraph.pathChromaticCount L m = m * (m - 1) ^ (L - 1) :=
  SimpleGraph.pathChromaticCount_eq_mul_pow hL m

private lemma sub_mul_choose_succ (m j : ℕ) (hj : j ≤ m) :
    (m + 1 - j) * (m + 1).choose j = (m + 1) * m.choose j := by
  have h1 := Nat.add_one_mul_choose_eq m (m - j)
  rw [Nat.choose_symm hj, show m - j + 1 = m + 1 - j by omega,
    Nat.choose_symm (by omega : j ≤ m + 1)] at h1
  linarith

/-- Comtet's alternating binomial formula for the Stirling numbers of the second kind:
$m! \genfrac{\{}{\}}{0pt}{}{L}{m} = \sum_{k=0}^m (-1)^{m - k} \binom{m}{k} k^L$. -/
theorem cast_factorial_mul_stirlingSecond_eq_alternating_sum (L m : ℕ) :
    ((m.factorial * L.stirlingSecond m : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (m.choose k : ℤ) * (k : ℤ) ^ L := by
  induction L generalizing m with
  | zero =>
    rcases m with _ | m
    · simp
    · rw [Nat.stirlingSecond_zero_succ, mul_zero, Nat.cast_zero]
      have hsum : ∑ k ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * (k : ℤ) ^ 0 =
          ∑ k ∈ Finset.range (m + 1 + 1),
            (1 : ℤ) ^ k * (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, ← add_pow (1 : ℤ) (-1 : ℤ) (m + 1)]; simp
  | succ L ih =>
    rcases m with _ | m
    · simp [Nat.stirlingSecond_succ_zero]
    · calc (((m + 1).factorial * (L + 1).stirlingSecond (m + 1) : ℕ) : ℤ)
          = ((m + 1 : ℕ) : ℤ) * (((m + 1).factorial * L.stirlingSecond (m + 1) : ℕ) : ℤ) +
              ((m + 1 : ℕ) : ℤ) * ((m.factorial * L.stirlingSecond m : ℕ) : ℤ) := by
            rw [Nat.stirlingSecond_succ_succ]; push_cast [Nat.factorial_succ]; ring
        _ = ((m + 1 : ℕ) : ℤ) * (∑ k ∈ Finset.range (m + 2),
              (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * (k : ℤ) ^ L) -
            ∑ k ∈ Finset.range (m + 2), (-1 : ℤ) ^ (m + 1 - k) *
              (((m + 1 - k) * (m + 1).choose k : ℕ) : ℤ) * (k : ℤ) ^ L := by
            rw [ih (m + 1), ih m, sub_eq_add_neg]; congr 1; symm
            rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, Nat.cast_zero, mul_zero, zero_mul,
              add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [sub_mul_choose_succ m k hkm, show m + 1 - k = (m - k) + 1 by omega, pow_succ]
            push_cast; ring
        _ = ∑ k ∈ Finset.range (m + 2),
              (-1 : ℤ) ^ (m + 1 - k) * ((m + 1).choose k : ℤ) * (k : ℤ) ^ (L + 1) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Nat.cast_mul, show ((m + 1 - k : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - k by omega,
              pow_succ]; ring

/-- If $L < m$, no proper $m$-coloring of the $L$-vertex path graph can use all $m$ colors, so
$P^\#(L, m) = 0$. -/
theorem precisePathChromaticCount_eq_zero_of_lt {L m : ℕ} (h : L < m) :
    SimpleGraph.precisePathChromaticCount L m = 0 :=
  SimpleGraph.precisePathChromaticCount_eq_zero_of_lt h

/-- Boundary value on the $1$-vertex path graph: $P^\#(1, m) = \delta_{m, 1}$. -/
theorem precisePathChromaticCount_one_left (m : ℕ) :
    SimpleGraph.precisePathChromaticCount 1 m = if m = 1 then 1 else 0 :=
  SimpleGraph.precisePathChromaticCount_one_left m

/-- A path graph with $L > 1$ vertices has at least one edge and therefore admits no proper
$1$-coloring: $P^\#(L, 1) = 0$. -/
theorem precisePathChromaticCount_one_right_of_gt_one {L : ℕ} (hL : 1 < L) :
    SimpleGraph.precisePathChromaticCount L 1 = 0 :=
  SimpleGraph.precisePathChromaticCount_one_right_of_two_le hL

/-- Classification of path colorings by exact palette size (`1 ≤ L`):
$P(L, m) = \sum_{n=1}^m P^\#(L, n) \binom{m}{n}$. -/
theorem pathChromaticCount_eq_sum_precisePathChromaticCount_mul_choose {L : ℕ} (hL : 1 ≤ L)
    (m : ℕ) :
    SimpleGraph.pathChromaticCount L m =
      ∑ n ∈ Finset.Icc 1 m, SimpleGraph.precisePathChromaticCount L n * m.choose n := by
  rw [SimpleGraph.pathChromaticCount_eq_sum_Icc_choose_mul_precisePathChromaticCount hL m]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Triangular recurrence relation for the precise chromatic polynomial (`1 ≤ L`, `1 ≤ m`):
$P^\#(L, m) = m (m - 1)^{L - 1} - \sum_{n=1}^{m - 1} P^\#(L, n) \binom{m}{n}$. -/
theorem precisePathChromaticCount_recurrence {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    SimpleGraph.precisePathChromaticCount L m =
      m * (m - 1) ^ (L - 1) -
        ∑ n ∈ Finset.Ico 1 m, SimpleGraph.precisePathChromaticCount L n * m.choose n := by
  rw [SimpleGraph.precisePathChromaticCount_eq_sub_sum hL hm]
  exact congrArg (m * (m - 1) ^ (L - 1) - ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Falling-factorial expansion of $m (m - 1)^{L - 1}$ in terms of Stirling numbers of the second
kind (`1 ≤ m`):
$m (m - 1)^{L - 1} = \sum_{n=1}^m n! \genfrac{\{}{\}}{0pt}{}{L - 1}{n - 1} \binom{m}{n}$. -/
theorem mul_sub_one_pow_eq_sum_stirlingSecond_mul_choose (L : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    m * (m - 1) ^ (L - 1) =
      ∑ n ∈ Finset.Icc 1 m, n.factorial * (L - 1).stirlingSecond (n - 1) * m.choose n := by
  have htrunc :
      ∑ r ∈ Finset.range (L - 1 + 1), (L - 1).stirlingSecond r * (m - 1).descFactorial r =
        ∑ r ∈ Finset.range m, (L - 1).stirlingSecond r * (m - 1).descFactorial r := by
    rcases le_total (L - 1 + 1) m with hle | hle
    · refine Finset.sum_subset (Finset.range_mono hle) fun r _ hr ↦ ?_
      rw [Finset.mem_range, not_lt] at hr
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : L - 1 < r), zero_mul]
    · symm
      refine Finset.sum_subset (Finset.range_mono hle) fun r _ hr ↦ ?_
      rw [Finset.mem_range, not_lt] at hr
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - 1 < r), mul_zero]
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial, htrunc, Finset.mul_sum]
  refine Finset.sum_bij (fun r _ ↦ r + 1)
    (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun n hn ↦ ⟨n - 1, by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega,
      by rw [Finset.mem_Icc] at hn; omega⟩) fun r _ ↦ ?_
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [show (m' + 1) * ((L - 1).stirlingSecond r * m'.descFactorial r) =
    (L - 1).stirlingSecond r * ((m' + 1) * m'.descFactorial r) by ring,
    ← Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose]
  ring

/-- Triangular recurrence satisfied by $m! \genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1}$ (`1 ≤ m`):
$m! \genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1} = m (m - 1)^{L - 1} -
\sum_{n=1}^{m - 1} n! \genfrac{\{}{\}}{0pt}{}{L - 1}{n - 1} \binom{m}{n}$. -/
theorem factorial_mul_stirlingSecond_recurrence (L : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    m.factorial * (L - 1).stirlingSecond (m - 1) =
      m * (m - 1) ^ (L - 1) -
        ∑ n ∈ Finset.Ico 1 m, n.factorial * (L - 1).stirlingSecond (n - 1) * m.choose n := by
  have htot := mul_sub_one_pow_eq_sum_stirlingSecond_mul_choose L hm
  have hIcc : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.choose_self, mul_one] at htot
  omega

/-- Closed Stirling formula for the precise chromatic polynomial of a path graph (`1 ≤ L`,
`1 ≤ m`), proved by comparing the triangular recurrences for $P^\#(L, m)$ and
$m! \genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1}$:
$P^\#(L, m) = m! \genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1}$. -/
theorem precisePathChromaticCount_eq_factorial_mul_stirlingSecond {L m : ℕ} (hL : 1 ≤ L)
    (hm : 1 ≤ m) :
    SimpleGraph.precisePathChromaticCount L m = m.factorial * (L - 1).stirlingSecond (m - 1) := by
  refine Nat.strong_induction_on m (fun m ih hm ↦ ?_) hm
  rw [precisePathChromaticCount_recurrence hL hm, factorial_mul_stirlingSecond_recurrence L hm]
  exact congrArg (m * (m - 1) ^ (L - 1) - ·) (Finset.sum_congr rfl fun n hn ↦ by
    rw [Finset.mem_Ico] at hn; rw [ih n hn.2 hn.1])

/-- Counting path colorings with $m$ interchangeable colors (`1 ≤ L`, `1 ≤ m`): the number of
`Equiv.Perm (Fin m)`-orbits of surjective proper $m$-colorings of the $L$-vertex path graph equals
$\genfrac{\{}{\}}{0pt}{}{L - 1}{m - 1}$. -/
theorem card_unlabeledPreciseColoring_pathGraph {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    Fintype.card (SimpleGraph.UnlabeledPreciseColoring (SimpleGraph.pathGraph L) m) =
      (L - 1).stirlingSecond (m - 1) :=
  SimpleGraph.card_unlabeledPreciseColoring_pathGraph hL hm

/-! ### Section 3, Remark 4(a): Reconciliation of the two formulae for $\mathcal{N}_m(n)$ -/

/-- Reconciliation between the Stirling--MacMahon formula and the Law--Lettington--Schmidt
associated-divisor formula (`1 ≤ m`, `1 < n`):
$\mathcal{N}_m(n) = \sum_{L=0}^{\Omega(n)} m! \genfrac{\{}{\}}{0pt}{}{L}{m} c_L^{(-L)}(n)$. -/
theorem cast_card_mPartJOF_eq_sum_assocDivisorNeg {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n) :
    (Fintype.card (MPartJOF m n) : ℤ) =
      ∑ L ∈ Finset.range (Ω n + 1),
        (m.factorial : ℤ) * ((L.stirlingSecond m : ℕ) : ℤ) *
          ArithmeticFunction.assocDivisorNeg L n := by
  have hextL : Fintype.card (MPartJOF m n) = ∑ L ∈ Finset.Icc 1 (Ω n),
      m.factorial * (L - 1).stirlingSecond (m - 1) * ArithmeticFunction.nontrivialDivisor L n := by
    rw [card_mPartJOF hm hn]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left hm) fun L hL1 hLm ↦ ?_
    rw [Finset.mem_Icc] at hL1 hLm
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : L - 1 < m - 1), mul_zero, zero_mul]
  have hfold : ∀ L ∈ Finset.Icc 1 (Ω n),
      ∑ r ∈ Finset.range m,
          (m : ℤ) * (-1 : ℤ) ^ (m - 1 - r) * ((m - 1).choose r : ℤ) *
            ((r + 1 : ℕ) : ℤ) ^ (L - 1) =
        (m.factorial : ℤ) * ((L.stirlingSecond m : ℕ) : ℤ) := fun L hL ↦ by
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hcom := cast_factorial_mul_stirlingSecond_eq_alternating_sum L (m' + 1)
    rw [Finset.sum_range_succ' _ (m' + 1), Nat.cast_zero, zero_pow (by omega : L ≠ 0), mul_zero,
      add_zero, Nat.cast_mul] at hcom
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hcom.symm
    simp only [Nat.succ_sub_succ_eq_sub]
    have hch : ((m' + 1 : ℕ) : ℤ) * (m'.choose r : ℤ) =
        ((m' + 1).choose (r + 1) : ℤ) * ((r + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m' r
    have hpow : ((r + 1 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) ^ (L - 1) = ((r + 1 : ℕ) : ℤ) ^ L := by
      conv_rhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    calc ((m' + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (m' - r) * (m'.choose r : ℤ) *
            ((r + 1 : ℕ) : ℤ) ^ (L - 1)
        = (-1 : ℤ) ^ (m' - r) * (((m' + 1 : ℕ) : ℤ) * (m'.choose r : ℤ)) *
            ((r + 1 : ℕ) : ℤ) ^ (L - 1) := by ring
      _ = (-1 : ℤ) ^ (m' - r) * ((m' + 1).choose (r + 1) : ℤ) *
            (((r + 1 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) ^ (L - 1)) := by rw [hch]; ring
      _ = (-1 : ℤ) ^ (m' - r) * ((m' + 1).choose (r + 1) : ℤ) * ((r + 1 : ℕ) : ℤ) ^ L := by
            rw [hpow]
  have h1 : ∀ L ∈ Finset.Icc 1 (Ω n),
      ((m : ℤ) * (((m - 1).factorial * (L - 1).stirlingSecond (m - 1) : ℕ) : ℤ)) *
          (ArithmeticFunction.nontrivialDivisor L n : ℤ) =
        ∑ r ∈ Finset.range m, (m : ℤ) * (-1 : ℤ) ^ (m - 1 - r) * ((m - 1).choose r : ℤ) *
          ((((r + 1 : ℕ) : ℤ) - 1) ^ (L - 1) *
            (ArithmeticFunction.nontrivialDivisor L n : ℤ)) := fun L _ ↦ by
    rw [cast_factorial_mul_stirlingSecond_eq_alternating_sum (L - 1) (m - 1),
      show m - 1 + 1 = m by omega, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [show (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) by push_cast; ring]; ring
  calc (Fintype.card (MPartJOF m n) : ℤ)
      = ∑ L ∈ Finset.Icc 1 (Ω n),
          ((m : ℤ) * (((m - 1).factorial * (L - 1).stirlingSecond (m - 1) : ℕ) : ℤ)) *
            (ArithmeticFunction.nontrivialDivisor L n : ℤ) := by
        rw [hextL, Nat.cast_sum]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        have hfac : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
        push_cast; rw [hfac]; ring
    _ = ∑ r ∈ Finset.range m, (m : ℤ) * (-1 : ℤ) ^ (m - 1 - r) * ((m - 1).choose r : ℤ) *
          ∑ L ∈ Finset.Icc 1 (Ω n),
            (((r + 1 : ℕ) : ℤ) - 1) ^ (L - 1) * (ArithmeticFunction.nontrivialDivisor L n : ℤ) := by
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ r ∈ Finset.range m, ∑ L ∈ Finset.Icc 1 (Ω n),
          ((m : ℤ) * (-1 : ℤ) ^ (m - 1 - r) * ((m - 1).choose r : ℤ) *
            ((r + 1 : ℕ) : ℤ) ^ (L - 1)) * ArithmeticFunction.assocDivisorNeg L n :=
        Finset.sum_congr rfl fun r _ ↦ by
          have hgen := ArithmeticFunction.sum_Icc_sub_one_pow_mul_nontrivialDivisor n
            ((r + 1 : ℕ) : ℤ)
          simp only [Int.cast_id] at hgen
          rw [hgen, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ L ∈ Finset.Icc 1 (Ω n),
          (m.factorial : ℤ) * ((L.stirlingSecond m : ℕ) : ℤ) *
            ArithmeticFunction.assocDivisorNeg L n := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun L hL ↦ by rw [← Finset.sum_mul, hfold L hL]
    _ = ∑ L ∈ Finset.range (Ω n + 1),
          (m.factorial : ℤ) * ((L.stirlingSecond m : ℕ) : ℤ) *
            ArithmeticFunction.assocDivisorNeg L n := by
        have hrange : Finset.range (Ω n + 1) = insert 0 (Finset.Icc 1 (Ω n)) := by
          ext L; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp),
          ArithmeticFunction.assocDivisorNeg_zero_of_ne_one (by omega : n ≠ 1), mul_zero, zero_add]

/-! ### Section 3, Remark 4(b): Tuple stratification and multinomial series (`eq:Ntup`) -/

/-- Equivalence partitioning `MPartJOF m n` (`1 < n`) over its fiberwise factor-product tuple
`ntup ∈ Nat.fixedLengthFactorizations m n` into `TupleJOF ntup`. -/
def mPartJOFEquivSigmaTupleJOF {m n : ℕ} (hn : 1 < n) :
    MPartJOF m n ≃ Σ ntup : Nat.fixedLengthFactorizations m n, TupleJOF ntup.1 where
  toFun x :=
    let ntup : Fin m → ℕ := fun j ↦ ((x.toList.filter (·.1 = j)).map Prod.snd).prod
    have hmem : ntup ∈ Nat.fixedLengthFactorizations m n := by
      obtain ⟨_, ntup₀, hprod₀, htup₀⟩ := (isMPartJOF_def m n x.toList).mp x.isMPartJOF
      rw [(funext htup₀.filter_prod_eq : ntup = ntup₀), Nat.mem_fixedLengthFactorizations]
      exact ⟨htup₀.one_lt_tuple, hprod₀⟩
    have htup : IsTupleJOF ntup x.toList := by
      obtain ⟨_, ntup₀, _, htup₀⟩ := (isMPartJOF_def m n x.toList).mp x.isMPartJOF
      exact (funext htup₀.filter_prod_eq : ntup = ntup₀) ▸ htup₀
    ⟨⟨ntup, hmem⟩, ⟨x.toList, htup⟩⟩
  invFun p :=
    ⟨p.2.toList, (isMPartJOF_def m n p.2.toList).mpr
      ⟨hn, p.1.1, (Nat.mem_fixedLengthFactorizations.mp p.1.2).2, p.2.isTupleJOF⟩⟩
  left_inv x := by ext1; rfl
  right_inv p := by
    rcases p with ⟨⟨ntup, hntup⟩, y⟩
    have haux : ∀ (a b : Fin m → ℕ) (_ : a = b)
        (ha : a ∈ Nat.fixedLengthFactorizations m n) (hb : b ∈ Nat.fixedLengthFactorizations m n)
        (ya : TupleJOF a) (yb : TupleJOF b), ya.toList = yb.toList →
        (⟨⟨a, ha⟩, ya⟩ : Σ t : Nat.fixedLengthFactorizations m n, TupleJOF t.1) =
          ⟨⟨b, hb⟩, yb⟩ := by
      rintro a _ rfl _ _ ya yb h; exact congrArg _ (TupleJOF.ext h)
    exact haux _ ntup (funext y.isTupleJOF.filter_prod_eq) _ hntup _ y rfl

@[simp] lemma fst_coe_mPartJOFEquivSigmaTupleJOF {m n : ℕ} (hn : 1 < n) (x : MPartJOF m n)
    (j : Fin m) : (mPartJOFEquivSigmaTupleJOF hn x).1.1 j =
      ((x.toList.filter (·.1 = j)).map Prod.snd).prod := by rfl

@[simp] lemma snd_toList_mPartJOFEquivSigmaTupleJOF {m n : ℕ} (hn : 1 < n) (x : MPartJOF m n) :
    (mPartJOFEquivSigmaTupleJOF hn x).2.toList = x.toList := by rfl

/-- Partitioning `MPartJOF m n` (`1 < n`) by its underlying $m$-tuple ordered factorisation
$n = n_1 \cdots n_m$ expresses $\mathcal{N}_m(n)$ as the sum of $\mathcal{N}_{(n_1, \dots, n_m)}$
over `Nat.fixedLengthFactorizations m n`. -/
theorem card_mPartJOF_eq_sum_card_tupleJOF {m n : ℕ} (hn : 1 < n) :
    Fintype.card (MPartJOF m n) =
      ∑ ntup ∈ Nat.fixedLengthFactorizations m n, Fintype.card (TupleJOF ntup) := by
  rw [Fintype.card_congr (mPartJOFEquivSigmaTupleJOF hn), Fintype.card_sigma,
    Finset.sum_coe_sort (Nat.fixedLengthFactorizations m n)
      (fun ntup ↦ Fintype.card (TupleJOF ntup))]

private lemma card_filter_fin_congr {K L : ℕ} (hKL : K = L) {P : Fin K → Prop} {Q : Fin L → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ (u : Fin K) (v : Fin L), u.1 = v.1 → (P u ↔ Q v)) :
    #{u : Fin K | P u} = #{v : Fin L | Q v} := by
  subst hKL; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hPQ u u rfl

private def occIndex {L m : ℕ} (c : Fin L → Fin m) (i : Fin L) : ℕ :=
  #{u : Fin L | u < i ∧ c u = c i}

private lemma occIndex_lt {L m : ℕ} (c : Fin L → Fin m) (i : Fin L) :
    occIndex c i < #{u : Fin L | c u = c i} :=
  Finset.card_lt_card ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
    (Finset.mem_filter.mp hu).2.2⟩, fun hsub ↦ lt_irrefl i
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))).2.1⟩

private lemma occIndex_strictMono {L m : ℕ} (c : Fin L → Fin m) {i₁ i₂ : Fin L}
    (hlt : i₁ < i₂) (hc : c i₁ = c i₂) : occIndex c i₁ < occIndex c i₂ :=
  Finset.card_lt_card ⟨fun u hu ↦ by
    obtain ⟨_, hu1, hu2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1.trans hlt, hu2.trans hc⟩,
    fun hsub ↦ lt_irrefl i₁
      (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hlt, hc⟩))).2.1⟩

private lemma exists_occIndex_eq {L m : ℕ} {c : Fin L → Fin m} {ν : Fin m → ℕ}
    (hc : ∀ j : Fin m, #{i : Fin L | c i = j} = ν j) (j : Fin m) (r : Fin (ν j)) :
    ∃ i : Fin L, c i = j ∧ occIndex c i = r.1 := by
  let S : Finset (Fin L) := {i : Fin L | c i = j}
  let φ : S → Fin (ν j) := fun x ↦
    ⟨occIndex c x.1, by rw [← hc j, ← (Finset.mem_filter.mp x.2).2]; exact occIndex_lt c x.1⟩
  have hinj : Function.Injective φ := fun x₁ x₂ hφ ↦ by
    have hval : occIndex c x₁.1 = occIndex c x₂.1 := congrArg Fin.val hφ
    have hc12 : c x₁.1 = c x₂.1 :=
      ((Finset.mem_filter.mp x₁.2).2).trans ((Finset.mem_filter.mp x₂.2).2).symm
    rcases lt_trichotomy x₁.1 x₂.1 with hlt | heq | hgt
    · exact absurd hval (occIndex_strictMono c hlt hc12).ne
    · exact Subtype.ext heq
    · exact absurd hval.symm (occIndex_strictMono c hgt hc12.symm).ne
  have hcard : Fintype.card S = Fintype.card (Fin (ν j)) := by
    rw [Fintype.card_coe, Fintype.card_fin, hc j]
  obtain ⟨⟨i, hi⟩, hφi⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩).2 r
  exact ⟨i, (Finset.mem_filter.mp hi).2, congrArg Fin.val hφi⟩

private lemma length_filter_fst_take_eq {m : ℕ} :
    ∀ (ps : List (Fin m × ℕ)) (i : ℕ) (j : Fin m),
      ((ps.take i).filter (·.1 = j)).length =
        #{u : Fin ps.length | u.1 < i ∧ (ps[u.1]'u.2).1 = j}
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | p :: tl, k + 1, j => by
    have hcard : #{u : Fin (p :: tl).length | u.1 < k + 1 ∧ ((p :: tl)[u.1]'u.2).1 = j} =
        (if p.1 = j then 1 else 0) +
          #{u : Fin tl.length | u.1 < k ∧ (tl[u.1]'u.2).1 = j} := by
      simp only [List.length_cons, Finset.card_filter, Fin.sum_univ_succ, Fin.val_zero,
        Nat.zero_lt_succ, true_and, Fin.val_succ, add_lt_add_iff_right, List.getElem_cons_zero,
        List.getElem_cons_succ]
    rw [List.take_succ_cons, List.filter_cons, hcard, ← length_filter_fst_take_eq tl k j]
    by_cases hp : p.1 = j <;> simp [hp, Nat.add_comm]

private lemma length_filter_fst_eq {m : ℕ} (ps : List (Fin m × ℕ)) (j : Fin m) :
    (ps.filter (·.1 = j)).length = #{u : Fin ps.length | (ps[u.1]'u.2).1 = j} := by
  have h := length_filter_fst_take_eq ps ps.length j
  rw [List.take_length] at h
  exact h.trans (congrArg Finset.card (by ext u; simp))

private lemma sum_length_filter_fst {m : ℕ} (ps : List (Fin m × ℕ)) :
    ∑ j : Fin m, (ps.filter (·.1 = j)).length = ps.length := by
  have heach : ∀ j : Fin m, (ps.filter (·.1 = j)).length =
      SimpleGraph.colorMultiplicityProfile (fun u : Fin ps.length ↦ (ps[u.1]'u.2).1) j :=
    fun j ↦ (length_filter_fst_eq ps j).trans (SimpleGraph.colorMultiplicityProfile_apply _ j).symm
  simp_rw [heach]; exact SimpleGraph.sum_colorMultiplicityProfile _

private lemma getElem_filter_fst_take_length {α β : Type*} [DecidableEq α] :
    ∀ (ps : List (α × β)) (i : ℕ) (hi : i < ps.length) (j : α), (ps[i]'hi).1 = j →
      let r := ((ps.take i).filter (·.1 = j)).length
      ∃ hr : r < (ps.filter (·.1 = j)).length, (ps.filter (·.1 = j))[r]'hr = ps[i]'hi
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, rfl => ⟨by simp, by simp⟩
  | p :: tl, k + 1, hi, j, hj => by
    have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨hr, hget⟩ := getElem_filter_fst_take_length tl k hk j hj
    by_cases hp : p.1 = j <;> exact ⟨by simp [hp]; omega, by simpa [hp] using hget⟩

private lemma map_snd_filter_fst_ofFn_occIndex {L m : ℕ} {c : Fin L → Fin m} {ν : Fin m → ℕ}
    (hc : ∀ j : Fin m, #{i : Fin L | c i = j} = ν j) (f : ∀ j : Fin m, Fin (ν j) → ℕ)
    (j : Fin m) :
    ((List.ofFn fun i : Fin L ↦
        (c i, f (c i) ⟨occIndex c i, by rw [← hc (c i)]; exact occIndex_lt c i⟩)).filter
          (·.1 = j)).map Prod.snd = List.ofFn (f j) := by
  let g : Fin L → Fin m × ℕ := fun i ↦
    (c i, f (c i) ⟨occIndex c i, by rw [← hc (c i)]; exact occIndex_lt c i⟩)
  have hlen : (((List.ofFn g).filter (·.1 = j)).map Prod.snd).length = ν j := by
    rw [List.length_map, length_filter_fst_eq]
    refine (card_filter_fin_congr List.length_ofFn fun u v huv ↦ ?_).trans (hc j)
    simp only [List.getElem_ofFn, g]
    rw [show (⟨u.1, _⟩ : Fin L) = v from Fin.ext huv]
  have hdep : ∀ (j₁ j₂ : Fin m), j₁ = j₂ → ∀ (a : Fin (ν j₁)) (b : Fin (ν j₂)),
      a.1 = b.1 → f j₁ a = f j₂ b := by
    rintro j₁ _ rfl a b hab; exact congrArg (f j₁) (Fin.ext hab)
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun r hr₁ hr₂ ↦ ?_
  have hrν : r < ν j := by simpa using hr₂
  obtain ⟨i, hci, hocc⟩ := exists_occIndex_eq hc j ⟨r, hrν⟩
  have hiL : i.1 < (List.ofFn g).length := by simp
  obtain ⟨hflt, hget⟩ := getElem_filter_fst_take_length (List.ofFn g) i.1 hiL j (by simp [g, hci])
  have hr_eq : (((List.ofFn g).take i.1).filter (·.1 = j)).length = r := by
    rw [length_filter_fst_take_eq]
    refine (card_filter_fin_congr List.length_ofFn fun u v huv ↦ ?_).trans hocc
    simp only [List.getElem_ofFn, g]
    rw [show (⟨u.1, _⟩ : Fin L) = v from Fin.ext huv, hci, huv]; rfl
  have h2 := congrArg Prod.snd hget
  simp only [hr_eq] at hflt h2
  rw [List.getElem_map, h2, List.getElem_ofFn, List.getElem_ofFn]
  exact hdep (c i) j hci _ ⟨r, hrν⟩ hocc

/-- Bijection identifying the fiber of `TupleJOF ntup` (`1 ≤ m`, `∀ j, 1 < ntup j`) of part-length
profile `ν` (`∀ j, 1 ≤ ν j`) with proper `m`-colorings of `pathGraph (∑ j, ν j)` of color-profile
`ν` paired with per-part ordered non-trivial factorisations of length `ν j` for `ntup j`, assigning
the `r`-th occurrence of color `j` (`r = #{u | u < i ∧ c u = c i}`) to the `r`-th factor of
`ntup j`. -/
def tupleJOFFiberEquiv {m : ℕ} {ntup ν : Fin m → ℕ} (hm : 1 ≤ m)
    (hgt : ∀ j : Fin m, 1 < ntup j) (hν : ∀ j : Fin m, 1 ≤ ν j) :
    {x : TupleJOF ntup // ∀ j : Fin m, (x.toList.filter (·.1 = j)).length = ν j} ≃
      {c : (SimpleGraph.pathGraph (∑ j, ν j)).Coloring (Fin m) //
        ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} ×
        (∀ j : Fin m, Nat.fixedLengthFactorizations (ν j) (ntup j)) where
  toFun x :=
    have hL : ∑ j : Fin m, ν j = x.1.toList.length := by
      rw [← sum_length_filter_fst x.1.toList]
      exact Finset.sum_congr rfl fun j _ ↦ (x.2 j).symm
    let c : (SimpleGraph.pathGraph (∑ j, ν j)).Coloring (Fin m) :=
      SimpleGraph.Coloring.mk (fun i ↦ (x.1.toList[i.1]'(by omega)).1) fun {u v} hadj ↦ by
        rw [SimpleGraph.pathGraph_adj] at hadj
        have hch := List.isChain_iff_getElem.mp x.1.isTupleJOF.isChain_fst
        rcases hadj with huv | hvu
        · have hu : u.1 + 1 < (x.1.toList.map Prod.fst).length := by simp; omega
          simpa [← huv] using hch u.1 hu
        · have hv : v.1 + 1 < (x.1.toList.map Prod.fst).length := by simp; omega
          exact Ne.symm (by simpa [← hvu] using hch v.1 hv)
    have hc : ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j := fun j ↦ by
      rw [← x.2 j, length_filter_fst_eq]
      exact card_filter_fin_congr hL fun u v huv ↦ by simp [c, SimpleGraph.Coloring.mk, huv]
    let f : ∀ j : Fin m, Nat.fixedLengthFactorizations (ν j) (ntup j) := fun j ↦
      let l_j := (x.1.toList.filter (·.1 = j)).map Prod.snd
      have hlj : l_j.length = ν j := (List.length_map _).trans (x.2 j)
      ⟨fun r ↦ l_j[r.1]'(by omega), Nat.mem_fixedLengthFactorizations.mpr ⟨fun r ↦ by
        obtain ⟨p, hp, hp2⟩ := List.mem_map.mp (List.getElem_mem (by omega : r.1 < l_j.length))
        rw [← hp2]; exact x.1.isTupleJOF.one_lt_snd (List.mem_of_mem_filter hp),
        by
          have hofFn : List.ofFn (fun r : Fin (ν j) ↦ l_j[r.1]'(by omega)) = l_j :=
            List.ext_getElem (by simp [hlj]) fun _ _ _ ↦ by simp
          rw [← List.prod_ofFn, hofFn]; exact x.1.isTupleJOF.filter_prod_eq j⟩⟩
    (⟨c, hc⟩, f)
  invFun cf :=
    let g : Fin (∑ j : Fin m, ν j) → Fin m × ℕ := fun i ↦
      (cf.1.1 i, (cf.2 (cf.1.1 i)).1
        ⟨occIndex cf.1.1 i, by rw [← cf.1.2 (cf.1.1 i)]; exact occIndex_lt cf.1.1 i⟩)
    let ps := List.ofFn g
    have hmap_fst : ps.map Prod.fst = List.ofFn cf.1.1 :=
      List.ext_getElem (by simp [ps]) fun _ _ _ ↦ by simp [ps, g]
    have hfilt_snd : ∀ j : Fin m, (ps.filter (·.1 = j)).map Prod.snd = List.ofFn (cf.2 j).1 :=
      map_snd_filter_fst_ofFn_occIndex cf.1.2 fun j ↦ (cf.2 j).1
    have hLpos : 1 ≤ ps.length := by
      rw [List.length_ofFn]
      have h0 : 1 ≤ ν ⟨0, hm⟩ := hν ⟨0, hm⟩
      have hle : ν ⟨0, hm⟩ ≤ ∑ j : Fin m, ν j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
      omega
    have htup : IsTupleJOF ntup ps := (isTupleJOF_def ntup ps).mpr
      ⟨hgt, hLpos, by
        rw [hmap_fst, List.isChain_ofFn]
        exact fun i _ ↦ cf.1.1.valid (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)),
        fun p hp ↦ by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
          exact (Nat.mem_fixedLengthFactorizations.mp (cf.2 (cf.1.1 i)).2).1 _,
        fun j ↦ by
          rw [hfilt_snd j, List.prod_ofFn]
          exact (Nat.mem_fixedLengthFactorizations.mp (cf.2 j).2).2⟩
    ⟨⟨ps, htup⟩, fun j ↦ by simpa using congrArg List.length (hfilt_snd j)⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    have hL : ∑ j : Fin m, ν j = x.toList.length := by
      rw [← sum_length_filter_fst x.toList]
      exact Finset.sum_congr rfl fun j _ ↦ (hx j).symm
    ext1; ext1
    refine List.ext_getElem (by simp [hL]) fun i hi₁ hi₂ ↦ ?_
    have hi₂' : i < x.toList.length := hi₂
    have hiν : i < ∑ j, ν j := by omega
    let c : Fin (∑ j, ν j) → Fin m := fun u ↦ (x.toList[u.1]'(by omega)).1
    obtain ⟨hflt, hget⟩ := getElem_filter_fst_take_length x.toList i hi₂' _ rfl
    have hocc_eq : ((x.toList.take i).filter (·.1 = (x.toList[i]'hi₂').1)).length =
        occIndex c ⟨i, hiν⟩ := by
      rw [length_filter_fst_take_eq]
      refine card_filter_fin_congr hL.symm fun u v huv ↦ ?_
      change (u.1 < i ∧ _) ↔ (v.1 < i ∧ _); simp [c, huv]
    have hsnd : (((x.toList.filter (·.1 = (x.toList[i]'hi₂').1)).map Prod.snd)[
        occIndex c ⟨i, hiν⟩]'(by rw [List.length_map, ← hocc_eq]; exact hflt)) =
        (x.toList[i]'hi₂').2 := by
      rw [List.getElem_map]; simpa [hocc_eq] using congrArg Prod.snd hget
    simp only [List.getElem_ofFn, SimpleGraph.Coloring.mk]
    exact Prod.ext rfl hsnd
  right_inv cf := by
    rcases cf with ⟨⟨c, hc⟩, f⟩
    have hfilt := map_snd_filter_fst_ofFn_occIndex hc fun j ↦ (f j).1
    refine Prod.ext (Subtype.ext (RelHom.ext fun i ↦ by simp [SimpleGraph.Coloring.mk]))
      (funext fun j ↦ Subtype.ext (funext fun r ↦ ?_))
    dsimp only; simp only [hfilt j, List.getElem_ofFn]

@[simp]
lemma length_toList_tupleJOFFiberEquiv_symm {m : ℕ} {ntup ν : Fin m → ℕ} (hm : 1 ≤ m)
    (hgt : ∀ j : Fin m, 1 < ntup j) (hν : ∀ j : Fin m, 1 ≤ ν j)
    (cf : {c : (SimpleGraph.pathGraph (∑ j, ν j)).Coloring (Fin m) //
        ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} ×
      (∀ j : Fin m, Nat.fixedLengthFactorizations (ν j) (ntup j))) :
    ((tupleJOFFiberEquiv hm hgt hν).symm cf).1.toList.length = ∑ j, ν j := List.length_ofFn

private lemma mem_piFinset_profile_of_tupleJOF {m : ℕ} {ntup : Fin m → ℕ} (x : TupleJOF ntup) :
    (fun j : Fin m ↦ (x.toList.filter (·.1 = j)).length) ∈
      Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))) := by
  refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_
  let l_j := (x.toList.filter (·.1 = j)).map Prod.snd
  have hprod : l_j.prod = ntup j := x.isTupleJOF.filter_prod_eq j
  have hgt : 1 < ntup j := x.isTupleJOF.one_lt_tuple j
  have hpos : 1 ≤ (x.toList.filter (·.1 = j)).length := by
    by_contra h0
    have he : x.toList.filter (·.1 = j) = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [l_j, he] at hprod; omega
  have hmem_of :
      (fun r : Fin l_j.length ↦ l_j[r.1]'r.2) ∈
        Nat.fixedLengthFactorizations l_j.length (ntup j) := by
    rw [Nat.mem_fixedLengthFactorizations]
    refine ⟨fun r ↦ ?_, ?_⟩
    · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp (List.getElem_mem r.2)
      rw [← hp2]; exact x.isTupleJOF.one_lt_snd (List.mem_of_mem_filter hp)
    · have hofFn : List.ofFn (fun r : Fin l_j.length ↦ l_j[r.1]'r.2) = l_j :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [← List.prod_ofFn, hofFn, hprod]
  have hle : l_j.length ≤ Ω (ntup j) := Nat.le_cardFactors_of_mem_fixedLengthFactorizations hmem_of
  rw [List.length_map] at hle
  exact ⟨hpos, hle⟩

/-- Profile-stratified counting formula for `TupleJOF ntup` (`1 ≤ m`, `∀ j, 1 < ntup j`):
$\mathcal{N}_{(n_1, \dots, n_m)} = \sum_{\nu_1 = 1}^{\Omega(n_1)} \cdots
\sum_{\nu_m = 1}^{\Omega(n_m)} P^\#_{\nu}(m) \prod_{j=1}^m c_{\nu_j}(n_j)$. -/
theorem card_tupleJOF_eq_sum_pathProfileColoringCount {m : ℕ} {ntup : Fin m → ℕ}
    (hm : 1 ≤ m) (hgt : ∀ j : Fin m, 1 < ntup j) :
    Fintype.card (TupleJOF ntup) =
      ∑ ν ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
        SimpleGraph.pathProfileColoringCount m ν *
          ∏ j : Fin m, ArithmeticFunction.nontrivialDivisor (ν j) (ntup j) := by
  let Box := Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j)))
  let prof (x : TupleJOF ntup) : Fin m → ℕ := fun j ↦ (x.toList.filter (·.1 = j)).length
  have haux : ∀ (a b : Fin m → ℕ) (_ : a = b) (ha : a ∈ Box) (hb : b ∈ Box)
      (xa : {x : TupleJOF ntup // ∀ j, prof x j = a j})
      (xb : {x : TupleJOF ntup // ∀ j, prof x j = b j}), xa.1 = xb.1 →
      (⟨⟨a, ha⟩, xa⟩ : Σ ν : Box, {x : TupleJOF ntup // ∀ j, prof x j = ν.1 j}) =
        ⟨⟨b, hb⟩, xb⟩ := by
    rintro a _ rfl _ _ xa xb h; exact congrArg _ (Subtype.ext h)
  let stratEquiv : TupleJOF ntup ≃ Σ ν : Box, {x : TupleJOF ntup // ∀ j, prof x j = ν.1 j} :=
    { toFun := fun x ↦ ⟨⟨prof x, mem_piFinset_profile_of_tupleJOF x⟩, ⟨x, fun _ ↦ rfl⟩⟩
      invFun := fun y ↦ y.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨ν, hν⟩, ⟨x, hx⟩⟩ ↦ haux (prof x) ν (funext hx) _ hν _ ⟨x, hx⟩ rfl }
  rw [Fintype.card_congr stratEquiv, Fintype.card_sigma,
    Finset.sum_coe_sort Box (fun ν ↦ Fintype.card {x : TupleJOF ntup // ∀ j, prof x j = ν j})]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν1 : ∀ j : Fin m, 1 ≤ ν j := fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hν j)).1
  rw [Fintype.card_congr (tupleJOFFiberEquiv hm hgt hν1), Fintype.card_prod,
    ← SimpleGraph.pathProfileColoringCount_def, Fintype.card_pi]
  exact congrArg (SimpleGraph.pathProfileColoringCount m ν * ·) (Finset.prod_congr rfl fun j _ ↦ by
    rw [Fintype.card_coe, ArithmeticFunction.nontrivialDivisor_eq_card_fixedLengthFactorizations])

/-- Finite box form of the Lettington--Schmidt formula for $\mathcal{N}_{(n_1, \dots, n_m)}$
(`1 ≤ m`, `∀ j, 1 < ntup j`) in terms of multinomial coefficients and associated divisor functions
$c_{l_j}^{(-l_j)}(n_j)$. -/
theorem cast_card_tupleJOF_eq_sum_assocDivisorNeg {m : ℕ} {ntup : Fin m → ℕ}
    (hm : 1 ≤ m) (hgt : ∀ j : Fin m, 1 < ntup j) :
    (Fintype.card (TupleJOF ntup) : ℤ) =
      ∑ l ∈ Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j))),
        (Nat.multinomial Finset.univ l : ℤ) *
          ∏ j : Fin m, ArithmeticFunction.assocDivisorNeg (l j) (ntup j) := by
  classical
  let Box : Finset (Fin m → ℕ) := Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j)))
  let KBox : Finset (Fin m → ℕ) := Fintype.piFinset (fun j : Fin m ↦ Finset.range (Ω (ntup j) + 1))
  let term : (Fin m → ℕ) → (Fin m → ℕ) → ℤ := fun l k ↦
    (Nat.multinomial Finset.univ l : ℤ) * ∏ j : Fin m,
      ((-1 : ℤ) ^ (k j) * (((k j + l j - 1).choose (k j) : ℕ) : ℤ) *
        (ArithmeticFunction.nontrivialDivisor (k j + l j) (ntup j) : ℤ))
  have hlhs : (Fintype.card (TupleJOF ntup) : ℤ) =
      ∑ νk ∈ Box.sigma (fun ν ↦ Fintype.piFinset (fun j : Fin m ↦ Finset.range (ν j))),
        term (fun j ↦ νk.1 j - νk.2 j) νk.2 := by
    rw [card_tupleJOF_eq_sum_pathProfileColoringCount hm hgt, Nat.cast_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν1 : ∀ j : Fin m, 1 ≤ ν j :=
      fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hν j)).1
    rw [Nat.cast_mul, Nat.cast_prod,
      SimpleGraph.cast_pathProfileColoringCount_eq_alternating_sum hν1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [term]
    rw [show ∏ j : Fin m, ((-1 : ℤ) ^ (k j) * (((k j + (ν j - k j) - 1).choose (k j) : ℕ) : ℤ) *
          (ArithmeticFunction.nontrivialDivisor (k j + (ν j - k j)) (ntup j) : ℤ)) =
        (∏ j : Fin m, (-1 : ℤ) ^ (k j)) * (∏ j : Fin m, ((ν j - 1).choose (k j) : ℤ)) *
          (∏ j : Fin m, (ArithmeticFunction.nontrivialDivisor (ν j) (ntup j) : ℤ)) by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hkj : k j < ν j := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)
      rw [show k j + (ν j - k j) = ν j by omega],
      ← Finset.prod_pow_eq_pow_sum Finset.univ k (-1 : ℤ)]
    ring
  have hrhs : ∑ l ∈ Box, (Nat.multinomial Finset.univ l : ℤ) *
          ∏ j : Fin m, ArithmeticFunction.assocDivisorNeg (l j) (ntup j) =
      ∑ lk ∈ (Box ×ˢ KBox).filter (fun lk ↦ ∀ j : Fin m, lk.2 j + lk.1 j ≤ Ω (ntup j)),
        term lk.1 lk.2 := by
    rw [show ∑ l ∈ Box, (Nat.multinomial Finset.univ l : ℤ) *
            ∏ j : Fin m, ArithmeticFunction.assocDivisorNeg (l j) (ntup j) =
          ∑ lk ∈ Box ×ˢ KBox, term lk.1 lk.2 by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl1 : ∀ j : Fin m, 1 ≤ l j :=
        fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1
      rw [Finset.prod_congr rfl fun j _ ↦
        (ArithmeticFunction.sum_range_alternating_choose_mul_nontrivialDivisor (hl1 j)
          (ntup j)).symm, Finset.prod_univ_sum, Finset.mul_sum]]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun lk hlk hnot ↦ ?_
    rw [Finset.mem_filter, not_and] at hnot
    have hex : ∃ j : Fin m, Ω (ntup j) < lk.2 j + lk.1 j := by
      have h := hnot hlk; push Not at h; exact h
    obtain ⟨j₀, hj₀⟩ := hex
    dsimp only [term]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by
      rw [ArithmeticFunction.nontrivialDivisor_eq_zero_of_cardFactors_lt hj₀,
        Nat.cast_zero, mul_zero]), mul_zero]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun νk _ ↦ (fun j ↦ νk.1 j - νk.2 j, νk.2))
    (fun νk hνk ↦ ?_) (fun νk₁ h₁ νk₂ h₂ heq ↦ ?_) (fun lk hlk ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hν, hk⟩ := Finset.mem_sigma.mp hνk
    have hb : ∀ j : Fin m, (1 ≤ νk.1 j ∧ νk.1 j ≤ Ω (ntup j)) ∧ νk.2 j < νk.1 j := fun j ↦
      ⟨Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hν j),
        Finset.mem_range.mp (Fintype.mem_piFinset.mp hk j)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (by have := hb j; dsimp only; omega),
        Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by have := hb j; dsimp only; omega)⟩,
      fun j ↦ by have := hb j; dsimp only; omega⟩
  · obtain ⟨_, hk₁⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨_, hk₂⟩ := Finset.mem_sigma.mp h₂
    have hl_eq := (Prod.mk.inj heq).1; have hk_eq := (Prod.mk.inj heq).2
    have hν_eq : νk₁.1 = νk₂.1 := funext fun j ↦ by
      have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk₁ j)
      have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hk₂ j)
      have := congrFun hl_eq j; have := congrFun hk_eq j; omega
    rcases νk₁ with ⟨ν₁, k₁⟩; rcases νk₂ with ⟨ν₂, k₂⟩
    dsimp only at hν_eq hk_eq; subst hν_eq; subst hk_eq; rfl
  · obtain ⟨hlk_prod, hle⟩ := Finset.mem_filter.mp hlk
    have hl := (Finset.mem_product.mp hlk_prod).1
    refine ⟨⟨fun j ↦ lk.2 j + lk.1 j, lk.2⟩, Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr
      fun j ↦ Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1; dsimp only; omega, hle j⟩,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1; dsimp only; omega)⟩, ?_⟩
    rcases lk with ⟨l, k⟩
    exact Prod.ext (funext fun j ↦ Nat.add_sub_cancel_left (k j) (l j)) rfl

private lemma multinomial_mul_prod_assocDivisorNeg_eq_zero {m : ℕ} (ntup : Fin m → ℕ)
    (l : {l : Fin m → ℕ // ∀ j : Fin m, 1 ≤ l j})
    (hl : l ∉ (Fintype.piFinset (fun j : Fin m ↦ Finset.Icc 1 (Ω (ntup j)))).subtype
      (fun l : Fin m → ℕ ↦ ∀ j : Fin m, 1 ≤ l j)) :
    (Nat.multinomial Finset.univ l.1 : ℤ) *
      ∏ j : Fin m, ArithmeticFunction.assocDivisorNeg (l.1 j) (ntup j) = 0 := by
  rw [Finset.mem_subtype] at hl
  have hex : ∃ j : Fin m, Ω (ntup j) < l.1 j := by
    by_contra hall; push Not at hall
    exact hl (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨l.2 j, hall j⟩)
  obtain ⟨j₀, hj₀⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
    (ArithmeticFunction.assocDivisorNeg_eq_zero_of_cardFactors_lt hj₀), mul_zero]

/-- Because $c_{l_j}^{(-l_j)}(n_j) = 0$ whenever $l_j > \Omega(n_j)$, the multinomial-product family
over `{l : Fin m → ℕ // ∀ j, 1 ≤ l j}` has finite support and is therefore `Summable` in `ℤ`. -/
theorem summable_multinomial_mul_prod_assocDivisorNeg {m : ℕ} (ntup : Fin m → ℕ) :
    Summable fun l : {l : Fin m → ℕ // ∀ j : Fin m, 1 ≤ l j} ↦
      (Nat.multinomial Finset.univ l.1 : ℤ) *
        ∏ j : Fin m, ArithmeticFunction.assocDivisorNeg (l.1 j) (ntup j) :=
  summable_of_ne_finset_zero (multinomial_mul_prod_assocDivisorNeg_eq_zero ntup)

/-- Lettington--Schmidt multinomial infinite-series formula for the number of joint ordered
factorisations of an $m$-tuple $(n_1, \dots, n_m)$ (`1 ≤ m`, `∀ j, 1 < ntup j`):
$\mathcal{N}_{(n_1, \dots, n_m)} = \sum_{l_1=1}^\infty \cdots \sum_{l_m=1}^\infty
\binom{l_1 + \cdots + l_m}{l_1\ \dots\ l_m} \prod_{j=1}^m c_{l_j}^{(-l_j)}(n_j)$. -/
theorem cast_card_tupleJOF_eq_tsum {m : ℕ} {ntup : Fin m → ℕ}
    (hm : 1 ≤ m) (hgt : ∀ j : Fin m, 1 < ntup j) :
    (Fintype.card (TupleJOF ntup) : ℤ) =
      ∑' l : {l : Fin m → ℕ // ∀ j : Fin m, 1 ≤ l j},
        (Nat.multinomial Finset.univ l.1 : ℤ) *
          ∏ j : Fin m, ArithmeticFunction.assocDivisorNeg (l.1 j) (ntup j) := by
  rw [cast_card_tupleJOF_eq_sum_assocDivisorNeg hm hgt,
    tsum_eq_sum (multinomial_mul_prod_assocDivisorNeg_eq_zero ntup)]
  exact Finset.sum_bij
    (fun l hl ↦ ⟨l, fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hl j)).1⟩)
    (fun _ hl ↦ Finset.mem_subtype.mpr hl)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun l hl ↦ ⟨l.1, Finset.mem_subtype.mp hl, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

end Papers.arxiv_2609_38567
