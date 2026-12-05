module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Fibonacci number systems
   and the localization criterion in the many-body Aubry-André model", arXiv:2608.03458 (v1),
   https://arxiv.org/abs/2608.03458v1, DOI: https://doi.org/10.1088/1751-8121/ae91a5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BasePhi.RealExpansions
public import PaperLib.NumberTheory.Additive.LucasRepresentation.Basic

import Mathlib.NumberTheory.Real.Irrational

/-!
# Fractional Fibonacci Number Systems, Table 1, and Localization Digit Criterion

This module formalizes the Fibonacci and fractional Fibonacci number systems of Hetényi
(`arXiv:2608.03458v1`, `artcl_3.tex`, Eqs. 6–16 and Table 1),
digit-reversal and system-size inheritance under `Nat.fibSuccShift`, and the irrationality /
infinite-digit dichotomy distinguishing localized golden-ratio-related fillings from metallic
rational fillings at $W = 0$.

## Main declarations

* `fib_number_system_eq`, `fib_digit_binary`, `fib_digit_no_adjacent`, `zeckendorf_twelve`:
  Zeckendorf number system $N = \sum_{j=2}^{\infty} a_j F_j$ (Eq. 9) and example $12 = 10101_F$.
* `fracFibEval`, `fracFib_general_eq`, `fracFib_unit_eq`, `example_six_eighths`:
  fractional Fibonacci number system $M / F_n$ and $N / F_n$ for $N < F_n$ (Eqs. 10, 11, 13).
* `revFracDigit`, `revFracDigit_isAdmissibleUnitSeq`, `sum_revFracDigit_zpow_eq`,
  `tendsto_fracFib_shifted_of_fixed_digits`: inverted fractional digits $b_j = a_{n-j}$ and their
  base-$\varphi$ limit (Eqs. 15–16).
* `revFracDigit_fibSuccShift`, `zeckendorfDigitSum_fibSuccShift`,
  `small_system_five_densities`, `small_system_eight_inherited_and_new`: inheritance of
  fractional Fibonacci representations from $F_n$ to $F_{n+1}$ and $L = 5, 8$ examples.
* `example_half_finite_sizes`, `half_unitEval`, `example_inv_phi_finite_sizes`,
  `example_inv_sqrt3_approximants`, `table1_entries`: exact verifications of Eqs. 6–8, Table 1,
  and the periodic expansion $1/2 = 0.\overline{010}_\varphi$.
* `irrational_unitEval_of_finite_support`, `infinite_ones_of_rational_unitEval`: irrationality of
  nonzero finite-support base-$\varphi$ densities in $(0, 1)$ and infinitude of nonzero digits for
  rational densities in $(0, 1)$.

## Source correspondence

* `artcl_3.tex`:
  * Lines 89–102 (Eqs. 6–8) — `example_half_finite_sizes`, `example_inv_phi_finite_sizes`,
    `example_inv_sqrt3_approximants`
  * Lines 104–108 (Eq. 9) — `fib_number_system_eq`, `fib_digit_binary`, `fib_digit_no_adjacent`,
    `zeckendorf_twelve`
  * Lines 114–132 (Eqs. 10, 11, 13) — `fracFibEval`, `fracFib_general_eq`, `fracFib_unit_eq`,
    `example_six_eighths`
  * Lines 138–151 (Eqs. 15–16) — `revFracDigit`, `revFracDigit_isAdmissibleUnitSeq`,
    `sum_revFracDigit_zpow_eq`, `tendsto_fracFib_shifted_of_fixed_digits`
  * Lines 175–193 (Table 1) — `half_unitEval`, `table1_entries`
  * Line 195 — `revFracDigit_fibSuccShift`, `zeckendorfDigitSum_fibSuccShift`,
    `small_system_five_densities`, `small_system_eight_inherited_and_new`
  * Lines 51, 175, 216 — `irrational_unitEval_of_finite_support`,
    `infinite_ones_of_rational_unitEval`

## Formalization Notes

* In Table 1 (`artcl_3.tex:185`), the third column at $L = F_{12} = 144$ writes
  $0.0101001001_{F_{12}}$, which evaluates to $(F_{10} + F_8 + F_5 + F_2)/144 = 82/144$
  (`zeckendorf 82 = [10, 8, 5, 2]`), whereas the closest rational approximant to
  $1/\sqrt{3} \approx 0.57735$ with denominator $144$ is $83/144 = 0.0101001010_{F_{12}}$
  (`zeckendorf 83 = [10, 8, 5, 3]`). Both decompositions are verified in `table1_entries`.
* At `artcl_3.tex:195`, system sizes $L = 5$ and $L = 8$ are referred to as $F_4$ and $F_5$ rather
  than $F_5$ and $F_6$ under the paper's convention $F_2 = 1$ (line 104).
-/

public section

open Filter Topology PaperLib

namespace Papers.arxiv_2608_03458

private lemma isZeckendorfRep_cons_of_rec {a : ℕ} {l : List ℕ}
    (ha : 2 ≤ a) (hhead : ∀ b ∈ l.head?, b + 2 ≤ a) (hl : l.IsZeckendorfRep) :
    (a :: l).IsZeckendorfRep :=
  List.isZeckendorfRep_cons_iff.mpr ⟨ha, hhead, hl⟩

private lemma zeckendorf_eq_of_rep {l : List ℕ} (hl : l.IsZeckendorfRep) (n : ℕ)
    (hsum : (l.map Nat.fib).sum = n) : Nat.zeckendorf n = l := by
  rw [← hsum]
  exact Nat.zeckendorf_sum_fib hl

/-! ### Fibonacci Number System (Eq. 9) -/

/-- Every Zeckendorf digit `Nat.zeckendorfDigit N j` belongs to `{0, 1}`. -/
theorem fib_digit_binary (N j : ℕ) :
    Nat.zeckendorfDigit N j = 0 ∨ Nat.zeckendorfDigit N j = 1 :=
  Nat.zeckendorfDigit_eq_zero_or_one N j

/-- No two consecutive Fibonacci indices carry digit `1` in `Nat.zeckendorfDigit N`. -/
theorem fib_digit_no_adjacent (N j : ℕ) :
    Nat.zeckendorfDigit N j + Nat.zeckendorfDigit N (j + 1) ≤ 1 :=
  Nat.zeckendorfDigit_add_add_one_le_one N j

/-- Fibonacci number system expansion $N = \sum_{j=2}^{N+1} a_j F_j$ (Eq. 9). -/
theorem fib_number_system_eq (N : ℕ) :
    N = ∑ j ∈ Finset.Icc 2 (N + 1), Nat.zeckendorfDigit N j * Nat.fib j := by
  have hsum := Nat.sum_zeckendorfDigit_mul_fib N
  have hsplit : Finset.range (N + 2) = Finset.range 2 ∪ Finset.Icc 2 (N + 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 (N + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hsum
  have hzero : ∑ j ∈ Finset.range 2, Nat.zeckendorfDigit N j * Nat.fib j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Nat.zeckendorfDigit_eq_zero_of_lt_two hj, zero_mul]
  omega

/-- Concrete Fibonacci number system example $12 = 1 + 3 + 8 = F_2 + F_4 + F_6 = 10101_F$. -/
theorem zeckendorf_twelve :
    Nat.zeckendorf 12 = [6, 4, 2] ∧
      12 = Nat.fib 2 + Nat.fib 4 + Nat.fib 6 := by
  refine ⟨zeckendorf_eq_of_rep ?_ 12 (by decide), by decide⟩
  exact isZeckendorfRep_cons_of_rec (by decide) (by simp)
    (isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (List.isZeckendorfRep_singleton_iff.mpr (by decide)))

/-! ### Fractional Fibonacci Number System (Eqs. 10, 11, 13) -/

/-- Evaluation $\sum_{j=2}^{K} a_j (F_j / F_n)$ in the fractional Fibonacci base $F_n$. -/
noncomputable def fracFibEval (n : ℕ) (a : ℕ → ℕ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 K, (a j : ℝ) * ((Nat.fib j : ℝ) / (Nat.fib n : ℝ))

/-- Definitional equality for `fracFibEval`. -/
lemma fracFibEval_def (n : ℕ) (a : ℕ → ℕ) (K : ℕ) :
    fracFibEval n a K =
      ∑ j ∈ Finset.Icc 2 K, (a j : ℝ) * ((Nat.fib j : ℝ) / (Nat.fib n : ℝ)) := by
  rfl

/-- General fractional Fibonacci representation of $\omega = M / F_n$ (Eq. 11). -/
theorem fracFib_general_eq (M n : ℕ) :
    (M : ℝ) / (Nat.fib n : ℝ) = fracFibEval n (Nat.zeckendorfDigit M) (M + 1) := by
  rw [fracFibEval_def, div_eq_mul_inv]
  have hnat : (M : ℝ) = ((∑ j ∈ Finset.Icc 2 (M + 1),
      Nat.zeckendorfDigit M j * Nat.fib j : ℕ) : ℝ) := by
    exact_mod_cast fib_number_system_eq M
  rw [hnat, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Unit-interval fractional Fibonacci representation $\rho = N / F_n$ for $N < F_n$ (Eq. 13). -/
theorem fracFib_unit_eq {N n : ℕ} (hn : 3 ≤ n) (hN : N < Nat.fib n) :
    (N : ℝ) / (Nat.fib n : ℝ) = fracFibEval n (Nat.zeckendorfDigit N) (n - 1) := by
  rw [fracFibEval_def, div_eq_mul_inv]
  have hsum := Nat.sum_zeckendorfDigit_mul_fib_of_lt_fib hN
  have hsplit : Finset.range n = Finset.range 2 ∪ Finset.Icc 2 (n - 1) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 (n - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hsum
  have hzero : ∑ j ∈ Finset.range 2, Nat.zeckendorfDigit N j * Nat.fib j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Nat.zeckendorfDigit_eq_zero_of_lt_two hj, zero_mul]
  have hnat : (N : ℝ) = ((∑ j ∈ Finset.Icc 2 (n - 1),
      Nat.zeckendorfDigit N j * Nat.fib j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N = ∑ j ∈ Finset.Icc 2 (n - 1),
      Nat.zeckendorfDigit N j * Nat.fib j)
  rw [hnat, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Concrete fractional Fibonacci example $6 / 8 = 0.1001_{F_6}$ at $L = F_6 = 8, N = 6$
(Eq. 10). -/
theorem example_six_eighths :
    Nat.fib 6 = 8 ∧ Nat.zeckendorf 6 = [5, 2] ∧
      (6 : ℝ) / (Nat.fib 6 : ℝ) =
        ((Nat.fib 2 : ℝ) + (Nat.fib 5 : ℝ)) / (Nat.fib 6 : ℝ) := by
  have hf6 : Nat.fib 6 = 8 := by decide
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf5 : Nat.fib 5 = 5 := by decide
  refine ⟨hf6, zeckendorf_eq_of_rep ?_ 6 (by decide), ?_⟩
  · exact isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (List.isZeckendorfRep_singleton_iff.mpr (by decide))
  · rw [hf6, hf2, hf5]
    norm_num

/-! ### Reversed Fractional Digits and Base-$\varphi$ Limit (Eqs. 15–16) -/

/-- Reversed fractional Fibonacci digit sequence $b_k := a_{n - 1 - k}$ for $0 \le k < n - 2$
(corresponding to $b_1 = a_{n-1}, \dots, b_{n-2} = a_2$ in `artcl_3.tex:146`), padded by `0`. -/
def revFracDigit (N n k : ℕ) : ℕ :=
  if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0

/-- Definitional equality for `revFracDigit`. -/
lemma revFracDigit_def (N n k : ℕ) :
    revFracDigit N n k =
      if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0 := by
  rfl

/-- Inverting the digit order preserves admissibility (`{0, 1}` digits with no adjacent `1`s). -/
theorem revFracDigit_isAdmissibleUnitSeq (N n : ℕ) :
    BasePhi.IsAdmissibleUnitSeq (revFracDigit N n) := by
  rw [BasePhi.isAdmissibleUnitSeq_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [revFracDigit_def]
    split_ifs
    · exact Nat.zeckendorfDigit_eq_zero_or_one N (n - 1 - k)
    · exact Or.inl rfl
  · rw [revFracDigit_def, revFracDigit_def]
    by_cases hk1 : k + 1 ≤ n - 2
    · by_cases hk2 : k + 1 + 1 ≤ n - 2
      · have h1 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0) =
            Nat.zeckendorfDigit N (n - 1 - k) :=
          ite_eq_left_iff.mpr fun h ↦ (h hk1).elim
        have h2 : (if k + 1 + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - (k + 1)) else 0) =
            Nat.zeckendorfDigit N (n - 1 - (k + 1)) :=
          ite_eq_left_iff.mpr fun h ↦ (h hk2).elim
        rw [h1, h2]
        have hidx : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
        rw [hidx, add_comm]
        exact Nat.zeckendorfDigit_add_add_one_le_one N (n - 1 - (k + 1))
      · have h1 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0) =
            Nat.zeckendorfDigit N (n - 1 - k) :=
          ite_eq_left_iff.mpr fun h ↦ (h hk1).elim
        have h2 : (if k + 1 + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - (k + 1)) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hk2 h).elim
        rw [h1, h2, add_zero]
        have hlt := Nat.zeckendorfDigit_lt_two N (n - 1 - k)
        omega
    · have h1 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim
      have h2 : (if k + 1 + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - (k + 1)) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hk1 (by omega)).elim
      rw [h1, h2]
      norm_num

/-- Index-reversal identity (Eq. 15) identifying the base-$\varphi$ approximation
$\sum_{j=2}^{n-1} a_j \varphi^{j-n}$ with `BasePhi.unitEval (revFracDigit N n)`. -/
theorem sum_revFracDigit_zpow_eq (N n : ℕ) :
    (∑ j ∈ Finset.Icc 2 (n - 1),
      (Nat.zeckendorfDigit N j : ℝ) * Real.goldenRatio ^ ((j : ℤ) - (n : ℤ))) =
      BasePhi.unitEval (revFracDigit N n) := by
  rw [BasePhi.unitEval_def]
  have htsum : (∑' k : ℕ, (revFracDigit N n k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))) =
      ∑ k ∈ Finset.range (n - 2),
        (revFracDigit N n k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have h0 : revFracDigit N n k = 0 := by
      rw [revFracDigit_def, ite_eq_right_iff]
      intro h; omega
    simp [h0]
  rw [htsum]
  refine Finset.sum_bij (fun j _ ↦ n - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨n - 1 - k, ?_, by omega⟩
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hcond : n - 1 - j + 1 ≤ n - 2 := by omega
    have hrev : revFracDigit N n (n - 1 - j) = Nat.zeckendorfDigit N j := by
      rw [revFracDigit_def, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
      congr 1; omega
    rw [hrev]
    congr 2
    omega

/-- Limit of shifted fractional Fibonacci representations with fixed leading digits (Eqs. 14–16). -/
theorem tendsto_fracFib_shifted_of_fixed_digits (b : ℕ → ℕ) (n K : ℕ) (hK : K + 2 ≤ n) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range K,
      (b k : ℝ) * ((Nat.fib (n - 1 - k + m) : ℝ) / (Nat.fib (n + m) : ℝ)))
      atTop
      (𝓝 (∑ k ∈ Finset.range K, (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)))) := by
  have hterm : ∀ k ∈ Finset.range K,
      Tendsto (fun m : ℕ ↦
        (b k : ℝ) * ((Nat.fib (n - 1 - k + m) : ℝ) / (Nat.fib (n + m) : ℝ)))
        atTop (𝓝 ((b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hlim := Real.tendsto_fib_add_div_fib_add_atTop (n - 1 - k) n
    have hexp : ((n - 1 - k : ℕ) : ℤ) - (n : ℤ) = -(k + 1 : ℤ) := by omega
    rw [hexp] at hlim
    exact tendsto_const_nhds.mul hlim
  revert hterm
  refine Finset.induction_on (Finset.range K) ?_ ?_
  · intro _
    simp
  · intro a s ha ih hterm
    simp only [Finset.sum_insert ha]
    exact (hterm a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hterm k (Finset.mem_insert_of_mem hk))

/-! ### Inheritance Under System-Size Shift $F_n \mapsto F_{n+1}$ (`artcl_3.tex:195`) -/

/-- Shifting $N \mapsto \mathrm{fibSuccShift}(N)$ and $n \mapsto n + 1$ preserves the exact
fractional Fibonacci digit sequence `revFracDigit` and the bound $N < F_n$. -/
theorem revFracDigit_fibSuccShift {N n : ℕ} (hn : 3 ≤ n) (hN : N < Nat.fib n) :
    Nat.fibSuccShift N < Nat.fib (n + 1) ∧
      revFracDigit (Nat.fibSuccShift N) (n + 1) = revFracDigit N n := by
  refine ⟨?_, ?_⟩
  · have hfib : Nat.fibSuccShift (Nat.fib n) = Nat.fib (n + 1) :=
      Nat.fibSuccShift_fib (by omega)
    rw [← hfib]
    exact Nat.fibSuccShift_strictMono hN
  · ext k
    rw [revFracDigit_def, revFracDigit_def]
    by_cases hk : k + 1 ≤ n - 2
    · have hk' : k + 1 ≤ n + 1 - 2 := by omega
      have h1 : (if k + 1 ≤ n + 1 - 2 then
          Nat.zeckendorfDigit (Nat.fibSuccShift N) (n + 1 - 1 - k) else 0) =
          Nat.zeckendorfDigit (Nat.fibSuccShift N) (n + 1 - 1 - k) :=
        ite_eq_left_iff.mpr fun h ↦ (h hk').elim
      have h2 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0) =
          Nat.zeckendorfDigit N (n - 1 - k) :=
        ite_eq_left_iff.mpr fun h ↦ (h hk).elim
      rw [h1, h2]
      have hidx : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
      rw [hidx, Nat.zeckendorfDigit_def, Nat.zeckendorfDigit_def, Nat.zeckendorf_fibSuccShift]
      simp only [List.mem_map]
      by_cases hmem : n - 1 - k ∈ N.zeckendorf
      · simp [hmem]
      · have hnot : ¬ ∃ a ∈ N.zeckendorf, a + 1 = n - 1 - k + 1 := by
          rintro ⟨a, ha, heq⟩
          have : a = n - 1 - k := by omega
          exact hmem (this ▸ ha)
        simp [hmem]
    · by_cases hk' : k + 1 ≤ n + 1 - 2
      · have h1 : (if k + 1 ≤ n + 1 - 2 then
            Nat.zeckendorfDigit (Nat.fibSuccShift N) (n + 1 - 1 - k) else 0) =
            Nat.zeckendorfDigit (Nat.fibSuccShift N) (n + 1 - 1 - k) :=
          ite_eq_left_iff.mpr fun h ↦ (h hk').elim
        have h2 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hk h).elim
        rw [h1, h2]
        have hidx : n + 1 - 1 - k = 2 := by omega
        rw [hidx, Nat.zeckendorfDigit_eq_zero_iff, Nat.zeckendorf_fibSuccShift, List.mem_map]
        rintro ⟨a, ha, ha2⟩
        have ha_ge : 2 ≤ a := (Nat.isZeckendorfRep_zeckendorf N).two_le_of_mem ha
        omega
      · have h1 : (if k + 1 ≤ n + 1 - 2 then
            Nat.zeckendorfDigit (Nat.fibSuccShift N) (n + 1 - 1 - k) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hk' h).elim
        have h2 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit N (n - 1 - k) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hk h).elim
        rw [h1, h2]

/-- Shifting $N \mapsto \mathrm{fibSuccShift}(N)$ preserves the count of nonzero digits. -/
theorem zeckendorfDigitSum_fibSuccShift (N : ℕ) :
    Nat.zeckendorfDigitSum (Nat.fibSuccShift N) = Nat.zeckendorfDigitSum N := by
  rw [Nat.zeckendorfDigitSum_def, Nat.zeckendorfDigitSum_def, Nat.zeckendorf_fibSuccShift,
    List.length_map]

/-- The four nonzero densities for $L = F_5 = 5$: $1/5, 2/5, 3/5, 4/5$ with Zeckendorf supports
`[2], [3], [4], [4, 2]` (`0.001, 0.01, 0.1, 0.101` in base $F_5$). -/
theorem small_system_five_densities :
    Nat.fib 5 = 5 ∧
      Nat.zeckendorf 1 = [2] ∧ Nat.zeckendorf 2 = [3] ∧
      Nat.zeckendorf 3 = [4] ∧ Nat.zeckendorf 4 = [4, 2] := by
  refine ⟨by decide,
    zeckendorf_eq_of_rep (List.isZeckendorfRep_singleton_iff.mpr (by decide)) 1 (by decide),
    zeckendorf_eq_of_rep (List.isZeckendorfRep_singleton_iff.mpr (by decide)) 2 (by decide),
    zeckendorf_eq_of_rep (List.isZeckendorfRep_singleton_iff.mpr (by decide)) 3 (by decide),
    zeckendorf_eq_of_rep (isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (List.isZeckendorfRep_singleton_iff.mpr (by decide))) 4 (by decide)⟩

/-- Inheritance from $L = 5$ to $L = F_6 = 8$: `fibSuccShift` maps `{1, 2, 3, 4}` to
`{2, 3, 5, 7}` (`[3], [4], [5], [5, 3]`), while `{1, 4, 6}` (`[2], [4, 2], [5, 2]`) are the new
densities with an extra terminal `1` digit (`0.0001, 0.0101, 0.1001` in base $F_6$). -/
theorem small_system_eight_inherited_and_new :
    Nat.fib 6 = 8 ∧
      Nat.fibSuccShift 1 = 2 ∧ Nat.fibSuccShift 2 = 3 ∧
      Nat.fibSuccShift 3 = 5 ∧ Nat.fibSuccShift 4 = 7 ∧
      Nat.zeckendorf 1 = [2] ∧ Nat.zeckendorf 4 = [4, 2] ∧ Nat.zeckendorf 6 = [5, 2] := by
  have hz5 : Nat.zeckendorf 5 = [5] :=
    zeckendorf_eq_of_rep (List.isZeckendorfRep_singleton_iff.mpr (by decide)) 5 (by decide)
  have hz7 : Nat.zeckendorf 7 = [5, 3] :=
    zeckendorf_eq_of_rep (isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (List.isZeckendorfRep_singleton_iff.mpr (by decide))) 7 (by decide)
  refine ⟨by decide,
    Nat.zeckendorf_strictMono.injective (by
      rw [Nat.zeckendorf_fibSuccShift, small_system_five_densities.2.1,
        small_system_five_densities.2.2.1]; rfl),
    Nat.zeckendorf_strictMono.injective (by
      rw [Nat.zeckendorf_fibSuccShift, small_system_five_densities.2.2.1,
        small_system_five_densities.2.2.2.1]; rfl),
    Nat.zeckendorf_strictMono.injective (by
      rw [Nat.zeckendorf_fibSuccShift, small_system_five_densities.2.2.2.1, hz5]; rfl),
    Nat.zeckendorf_strictMono.injective (by
      rw [Nat.zeckendorf_fibSuccShift, small_system_five_densities.2.2.2.2, hz7]; rfl),
    small_system_five_densities.2.1,
    small_system_five_densities.2.2.2.2,
    zeckendorf_eq_of_rep (isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (List.isZeckendorfRep_singleton_iff.mpr (by decide))) 6 (by decide)⟩

/-! ### Concrete Examples (Eqs. 6–8, Table 1) and Periodic $1/2 = 0.\overline{010}_\varphi$ -/

/-- Exact Zeckendorf decompositions for $\rho = 1/2$ at $L = 34, 144, 610$ (Eq. 6). -/
theorem example_half_finite_sizes :
    Nat.fib 9 = 34 ∧ Nat.fib 12 = 144 ∧ Nat.fib 15 = 610 ∧
      Nat.zeckendorf 17 = [7, 4, 2] ∧
      Nat.zeckendorf 72 = [10, 7, 4, 2] ∧
      Nat.zeckendorf 305 = [13, 10, 7, 4, 2] ∧
      (17 : ℝ) / 34 = 1 / 2 ∧ (72 : ℝ) / 144 = 1 / 2 ∧ (305 : ℝ) / 610 = 1 / 2 := by
  have hr17 : ([7, 4, 2] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (List.isZeckendorfRep_singleton_iff.mpr (by decide)))
  have hr72 : ([10, 7, 4, 2] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp) hr17
  have hr305 : ([13, 10, 7, 4, 2] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp) hr72
  refine ⟨by decide, by decide, by decide,
    zeckendorf_eq_of_rep hr17 17 (by decide),
    zeckendorf_eq_of_rep hr72 72 (by decide),
    zeckendorf_eq_of_rep hr305 305 (by decide),
    by norm_num, by norm_num, by norm_num⟩

private lemma goldenRatio_zpow_neg_three_lt_one : Real.goldenRatio ^ (-3 : ℤ) < 1 := by
  have h : (1 : ℝ) < Real.goldenRatio ^ (3 : ℕ) :=
    one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num)
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ h

private lemma goldenRatio_zpow_neg_two_div_one_sub_neg_three :
    Real.goldenRatio ^ (-2 : ℤ) / (1 - Real.goldenRatio ^ (-3 : ℤ)) = 1 / 2 := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    calc
      Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio := by ring
      _ = (Real.goldenRatio + 1) * Real.goldenRatio := by rw [hsq]
      _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
      _ = 2 * Real.goldenRatio + 1 := by rw [hsq]; ring
  have hneg2 : Real.goldenRatio ^ (-2 : ℤ) = (Real.goldenRatio ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have hneg3 : Real.goldenRatio ^ (-3 : ℤ) = (Real.goldenRatio ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [hneg2, hneg3]
  have h2ne : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have h3ne : Real.goldenRatio ^ 3 ≠ 0 := pow_ne_zero 3 hne
  have h3gt : (1 : ℝ) < Real.goldenRatio ^ 3 :=
    one_lt_pow₀ Real.one_lt_goldenRatio (by norm_num)
  have hden : 1 - (Real.goldenRatio ^ 3)⁻¹ ≠ 0 := by
    have hinv_lt : (Real.goldenRatio ^ 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h3gt
    linarith
  rw [div_eq_iff hden]
  apply mul_right_cancel₀ h3ne
  have hmul_lhs : (Real.goldenRatio ^ 2)⁻¹ * Real.goldenRatio ^ 3 = Real.goldenRatio := by
    calc
      (Real.goldenRatio ^ 2)⁻¹ * Real.goldenRatio ^ 3 =
          ((Real.goldenRatio ^ 2)⁻¹ * Real.goldenRatio ^ 2) * Real.goldenRatio := by ring
      _ = Real.goldenRatio := by rw [inv_mul_cancel₀ h2ne, one_mul]
  have hmul_rhs :
      1 / 2 * (1 - (Real.goldenRatio ^ 3)⁻¹) * Real.goldenRatio ^ 3 = Real.goldenRatio := by
    calc
      1 / 2 * (1 - (Real.goldenRatio ^ 3)⁻¹) * Real.goldenRatio ^ 3 =
          1 / 2 * (Real.goldenRatio ^ 3 - (Real.goldenRatio ^ 3)⁻¹ * Real.goldenRatio ^ 3) := by
        ring
      _ = 1 / 2 * (Real.goldenRatio ^ 3 - 1) := by rw [inv_mul_cancel₀ h3ne]
      _ = 1 / 2 * ((2 * Real.goldenRatio + 1) - 1) := by rw [h3]
      _ = Real.goldenRatio := by ring
  rw [hmul_lhs, hmul_rhs]

/-- Infinite periodic base-$\varphi$ representation $1/2 = 0.\overline{010}_\varphi$ (Table 1). -/
theorem half_unitEval :
    BasePhi.IsAdmissibleUnitSeq (fun k ↦ if k % 3 = 1 then 1 else 0) ∧
      BasePhi.unitEval (fun k ↦ if k % 3 = 1 then 1 else 0) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [BasePhi.isAdmissibleUnitSeq_iff]
    refine ⟨fun k ↦ by split_ifs <;> simp, fun k ↦ ?_⟩
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · have hk1 : (k + 1) % 3 = 1 := by omega
      simp [h0, hk1]
    · have hk1 : (k + 1) % 3 = 2 := by omega
      simp [h1, hk1]
    · have hk1 : (k + 1) % 3 = 0 := by omega
      simp [h2, hk1]
  · rw [BasePhi.unitEval_def]
    let g : ℕ → ℝ := fun k ↦
      ((if k % 3 = 1 then 1 else 0 : ℕ) : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))
    have hs : Summable g :=
      BasePhi.summable_unitEval fun k ↦ by split_ifs <;> omega
    have htrip : Summable fun m : ℕ ↦ g (3 * m) + g (3 * m + 1) + g (3 * m + 2) := by
      have h0 := hs.comp_injective (fun a b (h : 3 * a = 3 * b) ↦ by omega)
      have h1 := hs.comp_injective (fun a b (h : 3 * a + 1 = 3 * b + 1) ↦ by omega)
      have h2 := hs.comp_injective (fun a b (h : 3 * a + 2 = 3 * b + 2) ↦ by omega)
      exact (h0.add h1).add h2
    have hmul : Tendsto (fun N : ℕ ↦ 3 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun a ha ↦ by omega⟩
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (3 * N), g k) atTop (𝓝 (∑' k, g k)) :=
      (hs.hasSum.tendsto_sum_nat).comp hmul
    have hlim2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        (g (3 * m) + g (3 * m + 1) + g (3 * m + 2)))
        atTop (𝓝 (∑' m, (g (3 * m) + g (3 * m + 1) + g (3 * m + 2)))) :=
      htrip.hasSum.tendsto_sum_nat
    have heq_sum : ∀ N : ℕ,
        ∑ k ∈ Finset.range (3 * N), g k =
          ∑ m ∈ Finset.range N, (g (3 * m) + g (3 * m + 1) + g (3 * m + 2)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 3 * (N + 1) = 3 * N + 2 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    simp_rw [heq_sum] at hlim1
    have hts := tendsto_nhds_unique hlim1 hlim2
    change ∑' k : ℕ, g k = 1 / 2
    rw [hts]
    have hterm : (fun m : ℕ ↦ g (3 * m) + g (3 * m + 1) + g (3 * m + 2)) =
        fun m : ℕ ↦ Real.goldenRatio ^ (-2 : ℤ) * (Real.goldenRatio ^ (-3 : ℤ)) ^ m := by
      ext m
      have hm0 : ¬ (3 * m) % 3 = 1 := by omega
      have hm1 : (3 * m + 1) % 3 = 1 := by omega
      have hm2 : ¬ (3 * m + 2) % 3 = 1 := by omega
      simp only [g, hm0, hm1, hm2, ↓reduceIte, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
        zero_add, add_zero]
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ Real.goldenRatio_ne_zero]
      congr 1
      omega
    rw [hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (zpow_nonneg Real.goldenRatio_pos.le _)
        goldenRatio_zpow_neg_three_lt_one,
      ← div_eq_mul_inv, goldenRatio_zpow_neg_two_div_one_sub_neg_three]

/-- Single-digit fractional Fibonacci representations $F_{n-1}/F_n = 0.1_{F_n}$ for all $n \ge 3$,
specialized to $L = 233, 377, 610$ ($n = 13, 14, 15$, Eq. 7). -/
theorem example_inv_phi_finite_sizes :
    Nat.fib 12 = 144 ∧ Nat.fib 13 = 233 ∧ Nat.fib 14 = 377 ∧ Nat.fib 15 = 610 ∧
      Nat.zeckendorf 144 = [12] ∧ Nat.zeckendorf 233 = [13] ∧ Nat.zeckendorf 377 = [14] ∧
      ∀ n : ℕ, 3 ≤ n →
        revFracDigit (Nat.fib (n - 1)) n = fun k ↦ if k = 0 then 1 else 0 := by
  have hf12 : Nat.fib 12 = 144 := by decide
  have hf13 : Nat.fib 13 = 233 := by decide
  have hf14 : Nat.fib 14 = 377 := by decide
  have hf15 : Nat.fib 15 = 610 := by decide
  refine ⟨hf12, hf13, hf14, hf15,
    hf12 ▸ Nat.zeckendorf_fib (by decide),
    hf13 ▸ Nat.zeckendorf_fib (by decide),
    hf14 ▸ Nat.zeckendorf_fib (by decide), fun n hn ↦ ?_⟩
  ext k
  rw [revFracDigit_def]
  rcases eq_or_ne k 0 with rfl | hk0
  · have hcond : 0 + 1 ≤ n - 2 := by omega
    have h1 : (if 0 + 1 ≤ n - 2 then Nat.zeckendorfDigit (Nat.fib (n - 1)) (n - 1 - 0) else 0) =
        Nat.zeckendorfDigit (Nat.fib (n - 1)) (n - 1 - 0) :=
      ite_eq_left_iff.mpr fun h ↦ (h hcond).elim
    rw [h1, Nat.sub_zero]
    simp only [↓reduceIte]
    rw [Nat.zeckendorfDigit_eq_one_iff, Nat.zeckendorf_fib (by omega), List.mem_singleton]
  · simp only [hk0, ↓reduceIte]
    by_cases hcond : k + 1 ≤ n - 2
    · have h1 : (if k + 1 ≤ n - 2 then Nat.zeckendorfDigit (Nat.fib (n - 1)) (n - 1 - k) else 0) =
          Nat.zeckendorfDigit (Nat.fib (n - 1)) (n - 1 - k) :=
        ite_eq_left_iff.mpr fun h ↦ (h hcond).elim
      rw [h1, Nat.zeckendorfDigit_eq_zero_iff, Nat.zeckendorf_fib (by omega), List.mem_singleton]
      omega
    · exact ite_eq_right_iff.mpr fun h ↦ (hcond h).elim

/-- Rational approximants to $1/\sqrt{3}$ at $L = 233, 377, 4181$ (Eq. 8). -/
theorem example_inv_sqrt3_approximants :
    Nat.fib 13 = 233 ∧ Nat.fib 14 = 377 ∧ Nat.fib 19 = 4181 ∧
      Nat.zeckendorf 134 = [11, 9, 6, 4] ∧
      Nat.zeckendorf 218 = [12, 10, 7, 5, 2] ∧
      Nat.zeckendorf 2413 = [17, 15, 12, 10, 5, 3] := by
  have hr134 : ([11, 9, 6, 4] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (isZeckendorfRep_cons_of_rec (by decide) (by simp)
          (List.isZeckendorfRep_singleton_iff.mpr (by decide))))
  have hr218 : ([12, 10, 7, 5, 2] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (isZeckendorfRep_cons_of_rec (by decide) (by simp)
          (isZeckendorfRep_cons_of_rec (by decide) (by simp)
            (List.isZeckendorfRep_singleton_iff.mpr (by decide)))))
  have hr2413 : ([17, 15, 12, 10, 5, 3] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (isZeckendorfRep_cons_of_rec (by decide) (by simp)
          (isZeckendorfRep_cons_of_rec (by decide) (by simp)
            (isZeckendorfRep_cons_of_rec (by decide) (by simp)
              (List.isZeckendorfRep_singleton_iff.mpr (by decide))))))
  refine ⟨by decide, by decide, by decide,
    zeckendorf_eq_of_rep hr134 134 (by decide),
    zeckendorf_eq_of_rep hr218 218 (by decide),
    zeckendorf_eq_of_rep hr2413 2413 (by decide)⟩

/-- Exact Zeckendorf entries for Table 1 at $L = F_6, F_{12}, F_{15}$,
including both $N = 82$ (`0.0101001001_{F_{12}}`) and $N = 83$ (`0.0101001010_{F_{12}}`) at
$L = F_{12} = 144$. -/
theorem table1_entries :
    Nat.zeckendorf 4 = [4, 2] ∧ Nat.zeckendorf 5 = [5] ∧
      Nat.zeckendorf 72 = [10, 7, 4, 2] ∧
      Nat.zeckendorf 82 = [10, 8, 5, 2] ∧ Nat.zeckendorf 83 = [10, 8, 5, 3] ∧
      Nat.zeckendorf 305 = [13, 10, 7, 4, 2] ∧ Nat.zeckendorf 352 = [13, 11, 8, 6, 2] := by
  have hr82 : ([10, 8, 5, 2] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (isZeckendorfRep_cons_of_rec (by decide) (by simp)
          (List.isZeckendorfRep_singleton_iff.mpr (by decide))))
  have hr83 : ([10, 8, 5, 3] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (isZeckendorfRep_cons_of_rec (by decide) (by simp)
          (List.isZeckendorfRep_singleton_iff.mpr (by decide))))
  have hr352 : ([13, 11, 8, 6, 2] : List ℕ).IsZeckendorfRep :=
    isZeckendorfRep_cons_of_rec (by decide) (by simp)
      (isZeckendorfRep_cons_of_rec (by decide) (by simp)
        (isZeckendorfRep_cons_of_rec (by decide) (by simp)
          (isZeckendorfRep_cons_of_rec (by decide) (by simp)
            (List.isZeckendorfRep_singleton_iff.mpr (by decide)))))
  refine ⟨small_system_five_densities.2.2.2.2,
    zeckendorf_eq_of_rep (List.isZeckendorfRep_singleton_iff.mpr (by decide)) 5 (by decide),
    example_half_finite_sizes.2.2.2.2.1,
    zeckendorf_eq_of_rep hr82 82 (by decide),
    zeckendorf_eq_of_rep hr83 83 (by decide),
    example_half_finite_sizes.2.2.2.2.2.1,
    zeckendorf_eq_of_rep hr352 352 (by decide)⟩

/-! ### Irrationality of Finite-Digit Base-$\varphi$ Densities (`artcl_3.tex:51, 175, 216`) -/

/-- Every nonzero eventually-zero admissible fractional base-$\varphi$ expansion
`BasePhi.unitEval b` is irrational (`Irrational (BasePhi.unitEval b)`), since it lies strictly in
`(0, 1)` by the Bergman tail bound and belongs to $\mathbb{Z}[\varphi]$. -/
theorem irrational_unitEval_of_finite_support {b : ℕ → ℕ}
    (hb : BasePhi.IsAdmissibleUnitSeq b) (hne : ∃ k, b k ≠ 0)
    (hfin : ∃ K, ∀ k ≥ K, b k = 0) :
    Irrational (BasePhi.unitEval b) := by
  rw [BasePhi.isAdmissibleUnitSeq_iff] at hb
  rcases hfin with ⟨K, hK⟩
  rw [BasePhi.unitEval_def]
  have htsum : (∑' k : ℕ, (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))) =
      ∑ k ∈ Finset.range K, (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ)) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [hK k hk]
  rw [htsum]
  let S : Finset ℤ :=
    ((Finset.range K).filter (fun k ↦ b k = 1)).image (fun k : ℕ ↦ -(k + 1 : ℤ))
  have hB_eval : (∑ k ∈ Finset.range K, (b k : ℝ) * Real.goldenRatio ^ (-(k + 1 : ℤ))) =
      BasePhi.eval S := by
    rw [BasePhi.eval_def, Finset.sum_image]
    · have hfilt : (∑ k ∈ (Finset.range K).filter (fun k ↦ b k = 1),
          Real.goldenRatio ^ (-(k + 1 : ℤ))) =
          ∑ k ∈ Finset.range K,
            if b k = 1 then Real.goldenRatio ^ (-(k + 1 : ℤ)) else 0 := by
        rw [Finset.sum_filter]
      rw [hfilt]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases hb.1 k with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro k₁ _ k₂ _ heq
      push_cast at heq
      omega
  rw [hB_eval]
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨k₀, hk₀⟩
    have hk₀_lt : k₀ < K := by
      by_contra hge
      exact hk₀ (hK k₀ (by omega))
    have hk₀_one : b k₀ = 1 := by
      rcases hb.1 k₀ with h0 | h1
      · exact absurd h0 hk₀
      · exact h1
    refine ⟨-(k₀ + 1 : ℤ), Finset.mem_image.mpr ⟨k₀, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀_lt, hk₀_one⟩
  have hS_neg : ∀ i ∈ S, i ≤ -1 := by
    rintro i hi
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    omega
  have hS_berg : BasePhi.IsBergman S := by
    intro i hi hi1
    rcases Finset.mem_image.mp hi with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hi1 with ⟨k₂, hk₂, heq⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have hk_eq : k₁ = k₂ + 1 := by omega
    rw [hk_eq] at hk₁
    have hsum := hb.2 k₂
    omega
  have hS_lt_one : BasePhi.eval S < 1 := by
    have hlt := BasePhi.eval_lt_zpow_of_isBergman hS_berg (m := 0) fun i hi ↦ by
      have := hS_neg i hi
      omega
    simpa only [zpow_zero] using hlt
  have hsum_int : BasePhi.eval S =
      ((∑ i ∈ S, Int.fib i : ℤ) : ℝ) * Real.goldenRatio +
        ((∑ i ∈ S, Int.fib (i - 1) : ℤ) : ℝ) := by
    calc
      BasePhi.eval S = ∑ i ∈ S, Real.goldenRatio ^ i := BasePhi.eval_def S
      _ = ∑ i ∈ S, ((Int.fib i : ℝ) * Real.goldenRatio + (Int.fib (i - 1) : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ Real.goldenRatio_zpow_eq_intFib i
      _ = ((∑ i ∈ S, Int.fib i : ℤ) : ℝ) * Real.goldenRatio +
            ((∑ i ∈ S, Int.fib (i - 1) : ℤ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        push_cast
        rfl
  set A : ℤ := ∑ i ∈ S, Int.fib i
  set C : ℤ := ∑ i ∈ S, Int.fib (i - 1)
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hev_int : BasePhi.eval S = (C : ℝ) := by
      rw [hsum_int, hA0, Int.cast_zero, zero_mul, zero_add]
    have hC_pos : (0 : ℤ) < C := by
      have : (0 : ℝ) < (C : ℝ) := hev_int ▸ BasePhi.eval_pos_of_nonempty hS_ne
      exact_mod_cast this
    have hC_lt : C < 1 := by
      have : (C : ℝ) < 1 := hev_int ▸ hS_lt_one
      exact_mod_cast this
    omega
  rintro ⟨q, hq⟩
  have hAne : (A : ℝ) ≠ 0 := by exact_mod_cast hA_ne
  have hrat : Real.goldenRatio = (((q : ℝ) - (C : ℝ)) / (A : ℝ)) := by
    apply mul_right_cancel₀ hAne
    rw [div_mul_cancel₀ _ hAne]
    linarith [hsum_int, hq]
  have hqrat : Real.goldenRatio = (((q - (C : ℚ)) / (A : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hrat
  exact Real.goldenRatio_irrational ⟨(q - (C : ℚ)) / (A : ℚ), hqrat.symm⟩

/-- Every rational density $\rho \in (0, 1)$ requires infinitely many nonzero digits in any
admissible fractional base-$\varphi$ representation (`artcl_3.tex:175, 216`). -/
theorem infinite_ones_of_rational_unitEval {b : ℕ → ℕ} (hb : BasePhi.IsAdmissibleUnitSeq b)
    (hpos : 0 < BasePhi.unitEval b) (hrat : ¬ Irrational (BasePhi.unitEval b)) :
    Set.Infinite { k : ℕ | b k = 1 } := by
  have hb' := BasePhi.isAdmissibleUnitSeq_iff.mp hb
  rw [Irrational, not_not] at hrat
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hbdd : BddAbove { k : ℕ | b k = 1 } := hfin.bddAbove
  obtain ⟨M, hM⟩ := hbdd
  have hev_zero : ∀ k ≥ M + 1, b k = 0 := by
    intro k hk
    rcases hb'.1 k with h0 | h1
    · exact h0
    · have hle : k ≤ M := hM h1
      omega
  have hne : ∃ k, b k ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hz : BasePhi.unitEval b = 0 := by
      rw [BasePhi.unitEval_def]
      simp [hall0]
    linarith
  exact irrational_unitEval_of_finite_support hb hne ⟨M + 1, hev_zero⟩ hrat

end Papers.arxiv_2608_03458
