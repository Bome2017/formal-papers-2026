/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Ummer Mushtaq, Leonardo de
   Lima, "On distance integral and distance Laplacian integral graphs", arXiv:2603.07232,
   https://arxiv.org/abs/2603.07232. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07232/README.md.
-/

public import Papers.arxiv_2603_07232.BipartiteCycleSpectra
public import Papers.arxiv_2603_07232.DumbbellSpectra

/-!
# Characterization of Distance Integral Graph Families for `arXiv:2603.07232`

This module formalizes the four distance-integrality classification theorems in Section 2 of
Pirzada–Mushtaq–de Lima (`arXiv:2603.07232`), together with Fact 1 and Lean counterexamples on
canonical `SimpleGraph` carriers for the Section 2 spectral/classification discrepancies:

1. **Theorem 1** (`isDistanceIntegral_generalizedWheelGraph_iff`): for `1 ≤ m` and `3 ≤ n`,
   `D(W_{m,n})` has integral spectrum iff `(m, n) ∈ {(1, 3), (4, 3), (2, 4), (4, 6), (12, 6)}`.
2. **Theorem 2** (`isDistanceIntegral_extendedGeneralizedWheelGraph_iff`): for `1 ≤ a`, `1 ≤ m`,
   and `3 ≤ n`, `D(EGW(a, m, n))` has integral spectrum iff `(a, m, n)` lies in the 15-element
   list `extendedWheelIntegralTriples`.
3. **Fact 1** (`pythagorean_four_unique`): `(3, 4, 5)` (up to swapping `a, b`) is the unique
   positive Pythagorean triple containing `4`.
4. **Repaired Theorem 4** (`isDistanceIntegral_bipartiteCycleJoinGraph_iff`): for `1 ≤ p` and
   `3 ≤ n`, `D(K_{p,p} \nabla C_n)` has integral spectrum iff
   `(p, n) ∈ {(1, 3), (2, 4), (9, 4), (4, 6)}`.
5. **Theorem 5** (`not_isDistanceIntegral_dumbbellWheelGraph`): for `1 ≤ m` and `3 ≤ n`,
   `D(\mathbf{DB}(W_{m,n}))` never has integral spectrum.
6. **Section 2 source-errata counterexamples** (all on genuine `SimpleGraph` instances):
   - `counterexample_lemma1_cycleGraph`: `2` is an eigenvalue of `A(C_3)`.
   - `counterexample_theorem3_bipartiteCycleJoinGraph`: `0` is an eigenvalue of
     `D(K_{2,2} \nabla C_3)` (omitted `p - 2`).
   - `counterexample_theorem4_bipartiteCycleJoinGraph_2_4` and
     `counterexample_theorem4_bipartiteCycleJoinGraph_9_4`: `K_{2,2} \nabla C_4` and
     `K_{9,9} \nabla C_4` are `D`-integral.
   - `counterexample_lemma_dumbbell_cycleEigenvalues_2_3`: for `\mathbf{DB}(W_{2,3})`, `-1` is an
     eigenvalue of multiplicity `5` (rather than `3`) whereas `-4` has multiplicity `1` (rather
     than `3`), and the paper's `k = 2, 3` indexing evaluates to `-1` and `-4`.

## Source correspondence

Corresponds to Section 2 (Theorems 1, 2, 4, 5, Fact 1, and counterexamples for Lemmas
`\ref{l1}`, `\ref{121}`, Theorem `\ref{t3}`, and Theorem 4) of
`main_after_referee.tex`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2603_07232

section DistanceIntegralTheorems

private lemma mul_eq_bound_cases {a m k : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (ham : a * m = k) :
    a ≤ k ∧ m ≤ k := by
  have ha' : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
  have hm' : m ≤ a * m := Nat.le_mul_of_pos_left m (by omega)
  omega

/-- Diophantine case `n = 3` for Theorem 1 (`m^2 - m + 4 = c^2`). -/
private lemma generalizedWheel_n3_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ c : ℤ, ((m : ℝ) + (3 : ℝ) - 3) ^ 2 -
        (3 * (m : ℝ) * (3 : ℝ) - 8 * (m : ℝ) - 4 * (3 : ℝ) + 8) = (c : ℝ) ^ 2) ↔
      m = 1 ∨ m = 4 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : (m : ℤ) ^ 2 - (m : ℤ) + 4 = c ^ 2 := by
      have hR : ((m : ℝ) ^ 2 - (m : ℝ) + 4) = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have h4 : (2 * (m : ℤ) - 1) ^ 2 + 15 = (2 * c) ^ 2 := by linarith
    have hfac : (2 * |c| - (2 * (m : ℤ) - 1)) * (2 * |c| + (2 * (m : ℤ) - 1)) = 15 := by
      nlinarith [sq_abs c]
    have hm1 : 1 ≤ 2 * (m : ℤ) - 1 := by omega
    have hpos2 : 0 < 2 * |c| + (2 * (m : ℤ) - 1) := by nlinarith [abs_nonneg c]
    have hpos1 : 0 < 2 * |c| - (2 * (m : ℤ) - 1) := by nlinarith
    have hle : 2 * |c| - (2 * (m : ℤ) - 1) ≤ 15 := by nlinarith
    have hdvd : (2 * |c| - (2 * (m : ℤ) - 1)) ∣ 15 := ⟨_, hfac.symm⟩
    interval_cases hA : 2 * |c| - (2 * (m : ℤ) - 1) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : 2 * |c| + (2 * (m : ℤ) - 1) = 15 := by nlinarith
      right; omega
    · have hB : 2 * |c| + (2 * (m : ℤ) - 1) = 5 := by nlinarith
      left; omega
    · have hB : 2 * |c| + (2 * (m : ℤ) - 1) = 3 := by nlinarith
      omega
    · have hB : 2 * |c| + (2 * (m : ℤ) - 1) = 1 := by nlinarith
      omega
  · rintro (rfl | rfl)
    · exact ⟨2, by norm_num⟩
    · exact ⟨4, by norm_num⟩

/-- Diophantine case `n = 4` for Theorem 1 (`(m - 1)^2 + 8 = c^2`). -/
private lemma generalizedWheel_n4_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ c : ℤ, ((m : ℝ) + (4 : ℝ) - 3) ^ 2 -
        (3 * (m : ℝ) * (4 : ℝ) - 8 * (m : ℝ) - 4 * (4 : ℝ) + 8) = (c : ℝ) ^ 2) ↔
      m = 2 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : ((m : ℤ) - 1) ^ 2 + 8 = c ^ 2 := by
      have hR : ((m : ℝ) - 1) ^ 2 + 8 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have hfac : (|c| - ((m : ℤ) - 1)) * (|c| + ((m : ℤ) - 1)) = 8 := by
      nlinarith [sq_abs c]
    have hm0 : 0 ≤ (m : ℤ) - 1 := by omega
    have hpos2 : 0 < |c| + ((m : ℤ) - 1) := by nlinarith [abs_nonneg c]
    have hpos1 : 0 < |c| - ((m : ℤ) - 1) := by nlinarith
    have hle : |c| - ((m : ℤ) - 1) ≤ 8 := by nlinarith
    have hdvd : (|c| - ((m : ℤ) - 1)) ∣ 8 := ⟨_, hfac.symm⟩
    interval_cases hA : |c| - ((m : ℤ) - 1) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : |c| + ((m : ℤ) - 1) = 8 := by nlinarith
      omega
    · have hB : |c| + ((m : ℤ) - 1) = 4 := by nlinarith
      omega
    · have hB : |c| + ((m : ℤ) - 1) = 2 := by nlinarith
      omega
    · have hB : |c| + ((m : ℤ) - 1) = 1 := by nlinarith
      omega
  · rintro rfl
    exact ⟨3, by norm_num⟩

/-- Diophantine case `n = 6` for Theorem 1 (`(m - 2)^2 + 21 = c^2`). -/
private lemma generalizedWheel_n6_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ c : ℤ, ((m : ℝ) + (6 : ℝ) - 3) ^ 2 -
        (3 * (m : ℝ) * (6 : ℝ) - 8 * (m : ℝ) - 4 * (6 : ℝ) + 8) = (c : ℝ) ^ 2) ↔
      m = 4 ∨ m = 12 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : ((m : ℤ) - 2) ^ 2 + 21 = c ^ 2 := by
      have hR : ((m : ℝ) - 2) ^ 2 + 21 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    by_cases hm2 : m = 1
    · subst hm2
      norm_num at hz
      have hsq : |c| ^ 2 = 22 := by nlinarith [sq_abs c]
      have hlt : |c| < 5 := by
        by_contra hge
        nlinarith [sq_abs c]
      have hnn : 0 ≤ |c| := abs_nonneg c
      interval_cases hC : |c| <;> norm_num at hsq
    · have hm0 : 0 ≤ (m : ℤ) - 2 := by omega
      have hfac : (|c| - ((m : ℤ) - 2)) * (|c| + ((m : ℤ) - 2)) = 21 := by
        nlinarith [sq_abs c]
      have hpos2 : 0 < |c| + ((m : ℤ) - 2) := by nlinarith [abs_nonneg c]
      have hpos1 : 0 < |c| - ((m : ℤ) - 2) := by nlinarith
      have hle : |c| - ((m : ℤ) - 2) ≤ 21 := by nlinarith
      have hdvd : (|c| - ((m : ℤ) - 2)) ∣ 21 := ⟨_, hfac.symm⟩
      interval_cases hA : |c| - ((m : ℤ) - 2) <;>
        try (exfalso; exact absurd hdvd (by decide))
      · have hB : |c| + ((m : ℤ) - 2) = 21 := by nlinarith
        right; omega
      · have hB : |c| + ((m : ℤ) - 2) = 7 := by nlinarith
        left; omega
      · have hB : |c| + ((m : ℤ) - 2) = 3 := by nlinarith
        omega
      · have hB : |c| + ((m : ℤ) - 2) = 1 := by nlinarith
        omega
  · rintro (rfl | rfl)
    · exact ⟨5, by norm_num⟩
    · exact ⟨11, by norm_num⟩

/-- Theorem 1 of `arXiv:2603.07232`: for `1 ≤ m` and `3 ≤ n`, the generalized wheel graph
`W_{m,n} = \overline{K_m} \nabla C_n` is `D`-integral if and only if
`(m, n) ∈ {(1, 3), (4, 3), (2, 4), (4, 6), (12, 6)}`. -/
theorem isDistanceIntegral_generalizedWheelGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((generalizedWheelGraph m n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      (m = 1 ∧ n = 3) ∨ (m = 4 ∧ n = 3) ∨ (m = 2 ∧ n = 4) ∨
        (m = 4 ∧ n = 6) ∨ (m = 12 ∧ n = 6) := by
  rw [hasIntegralSpectrum_distanceMatrix_generalizedWheelGraph_iff hm hn]
  constructor
  · rintro ⟨rfl | rfl | rfl, hc⟩
    · rcases (generalizedWheel_n3_iff hm).mp hc with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hm2 := (generalizedWheel_n4_iff hm).mp hc
      exact Or.inr (Or.inr (Or.inl ⟨hm2, rfl⟩))
    · rcases (generalizedWheel_n6_iff hm).mp hc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, (generalizedWheel_n3_iff (by omega)).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, (generalizedWheel_n3_iff (by omega)).mpr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), (generalizedWheel_n4_iff (by omega)).mpr rfl⟩
    · exact ⟨Or.inr (Or.inr rfl), (generalizedWheel_n6_iff (by omega)).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), (generalizedWheel_n6_iff (by omega)).mpr (Or.inr rfl)⟩

/-- Finite list `S` of the 15 `D`-integral parameter triples `(a, m, n)` for `EGW(a, m, n)`. -/
def extendedWheelIntegralTriples : Finset (ℕ × ℕ × ℕ) :=
  {(1, 4, 3), (4, 1, 3), (2, 2, 3), (1, 1, 3),
   (1, 2, 4), (2, 1, 4),
   (1, 4, 6), (2, 2, 6), (4, 1, 6),
   (1, 12, 6), (2, 6, 6), (3, 4, 6), (4, 3, 6), (6, 2, 6), (12, 1, 6)}

/-- Theorem 2 of `arXiv:2603.07232`: for `1 ≤ a`, `1 ≤ m`, and `3 ≤ n`, the extended generalized
wheel graph `EGW(a, m, n) = a\overline{K_m} \nabla C_n` is `D`-integral if and only if
`(a, m, n) ∈ extendedWheelIntegralTriples`. -/
theorem isDistanceIntegral_extendedGeneralizedWheelGraph_iff {a m n : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hn : 3 ≤ n) :
    ((extendedGeneralizedWheelGraph a m n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      (a, m, n) ∈ extendedWheelIntegralTriples := by
  rw [hasIntegralSpectrum_distanceMatrix_extendedGeneralizedWheelGraph_iff ha hm hn,
    isDistanceIntegral_generalizedWheelGraph_iff (Nat.mul_pos ha hm) hn]
  constructor
  · rintro (⟨ham, rfl⟩ | ⟨ham, rfl⟩ | ⟨ham, rfl⟩ | ⟨ham, rfl⟩ | ⟨ham, rfl⟩)
    · have ⟨ha1, hm1⟩ := mul_eq_bound_cases ha hm ham
      have ha_eq : a = 1 := by nlinarith
      have hm_eq : m = 1 := by nlinarith
      subst ha_eq; subst hm_eq; decide
    · have ⟨ha4, hm4⟩ := mul_eq_bound_cases ha hm ham
      interval_cases a <;> interval_cases m <;> first | exact (by decide) | omega
    · have ⟨ha2, hm2⟩ := mul_eq_bound_cases ha hm ham
      interval_cases a <;> interval_cases m <;> first | exact (by decide) | omega
    · have ⟨ha4, hm4⟩ := mul_eq_bound_cases ha hm ham
      interval_cases a <;> interval_cases m <;> first | exact (by decide) | omega
    · have ⟨ha12, hm12⟩ := mul_eq_bound_cases ha hm ham
      interval_cases a <;> interval_cases m <;> first | exact (by decide) | omega
  · intro hmem
    simp only [extendedWheelIntegralTriples, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    all_goals exact (by decide)

/-- Fact 1 of `arXiv:2603.07232`: `(3, 4, 5)` (up to swapping the two legs) is the unique
positive integer Pythagorean triple with a leg equal to `4` (or `c = 4` is impossible). -/
theorem pythagorean_four_unique {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) (hfour : a = 4 ∨ b = 4 ∨ c = 4) :
    (a = 4 ∧ b = 3 ∧ c = 5) ∨ (a = 3 ∧ b = 4 ∧ c = 5) := by
  rcases hfour with rfl | rfl | rfl
  · have hfac : (c - b) * (c + b) = 16 := by
      have hcb : b < c := by nlinarith
      zify [hcb.le]
      nlinarith
    have hdvd : (c - b) ∣ 16 := ⟨c + b, hfac.symm⟩
    have hle : c - b ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hd : c - b <;> try (exfalso; exact absurd hdvd (by decide))
    · have hs : c + b = 16 := by nlinarith
      omega
    · have hs : c + b = 8 := by nlinarith
      left; omega
    · have hs : c + b = 4 := by nlinarith
      omega
    · have hs : c + b = 2 := by nlinarith
      omega
    · have hs : c + b = 1 := by nlinarith
      omega
  · have hfac : (c - a) * (c + a) = 16 := by
      have hca : a < c := by nlinarith
      zify [hca.le]
      nlinarith
    have hdvd : (c - a) ∣ 16 := ⟨c + a, hfac.symm⟩
    have hle : c - a ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hd : c - a <;> try (exfalso; exact absurd hdvd (by decide))
    · have hs : c + a = 16 := by nlinarith
      omega
    · have hs : c + a = 8 := by nlinarith
      right; omega
    · have hs : c + a = 4 := by nlinarith
      omega
    · have hs : c + a = 2 := by nlinarith
      omega
    · have hs : c + a = 1 := by nlinarith
      omega
  · exfalso
    have ha4 : a ≤ 4 := by nlinarith
    have hb4 : b ≤ 4 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega

/-- Diophantine case `n = 3` for Theorem 4 (`(3p)^2 + 16 = c^2`). -/
private lemma bipartiteCycle_n3_iff {p : ℕ} (hp : 1 ≤ p) :
    (∃ c : ℤ, (2 * (3 : ℝ) + 3 * (p : ℝ) - 6) ^ 2 -
        16 * (p : ℝ) * (3 : ℝ) + 48 * (p : ℝ) + 16 * (3 : ℝ) - 32 = (c : ℝ) ^ 2) ↔
      p = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : (3 * (p : ℤ)) ^ 2 + 4 ^ 2 = c ^ 2 := by
      have hR : (3 * (p : ℝ)) ^ 2 + 4 ^ 2 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have hc_pos : 0 < c.natAbs := by
      by_contra h0
      have hz0 : c = 0 := Int.natAbs_eq_zero.mp (by omega)
      subst hz0; nlinarith
    have hpyth : (3 * p) ^ 2 + 4 ^ 2 = c.natAbs ^ 2 := by
      zify
      simpa [sq_abs] using hz
    have huniq := pythagorean_four_unique (a := 3 * p) (b := 4) (c := c.natAbs)
      (by omega) (by decide) hc_pos hpyth (Or.inr (Or.inl rfl))
    omega
  · rintro rfl
    exact ⟨5, by norm_num⟩

/-- Diophantine case `n = 4` for repaired Theorem 4 (`9p^2 - 4p + 36 = c^2` has solutions
`p = 2` and `p = 9`). -/
private lemma bipartiteCycle_n4_iff {p : ℕ} (hp : 1 ≤ p) :
    (∃ c : ℤ, (2 * (4 : ℝ) + 3 * (p : ℝ) - 6) ^ 2 -
        16 * (p : ℝ) * (4 : ℝ) + 48 * (p : ℝ) + 16 * (4 : ℝ) - 32 = (c : ℝ) ^ 2) ↔
      p = 2 ∨ p = 9 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : 9 * (p : ℤ) ^ 2 - 4 * (p : ℤ) + 36 = c ^ 2 := by
      have hR : 9 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 36 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have hfac : (3 * |c| - (9 * (p : ℤ) - 2)) * (3 * |c| + (9 * (p : ℤ) - 2)) = 320 := by
      nlinarith [sq_abs c]
    have hp1 : 0 < 9 * (p : ℤ) - 2 := by omega
    have hpos2 : 0 < 3 * |c| + (9 * (p : ℤ) - 2) := by nlinarith [abs_nonneg c]
    have hpos1 : 0 < 3 * |c| - (9 * (p : ℤ) - 2) := by nlinarith
    have hlt : 3 * |c| - (9 * (p : ℤ) - 2) < 18 := by
      have hgt : 3 * |c| - (9 * (p : ℤ) - 2) < 3 * |c| + (9 * (p : ℤ) - 2) := by omega
      nlinarith
    have hdvd : (3 * |c| - (9 * (p : ℤ) - 2)) ∣ 320 := ⟨_, hfac.symm⟩
    interval_cases hA : 3 * |c| - (9 * (p : ℤ) - 2) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 320 := by nlinarith
      omega
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 160 := by nlinarith
      right; omega
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 80 := by nlinarith
      omega
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 64 := by nlinarith
      omega
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 40 := by nlinarith
      left; omega
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 32 := by nlinarith
      omega
    · have hB : 3 * |c| + (9 * (p : ℤ) - 2) = 20 := by nlinarith
      omega
  · rintro (rfl | rfl)
    · exact ⟨8, by norm_num⟩
    · exact ⟨27, by norm_num⟩

/-- Diophantine case `n = 6` for Theorem 4 (`9p^2 - 12p + 100 = c^2`). -/
private lemma bipartiteCycle_n6_iff {p : ℕ} (hp : 1 ≤ p) :
    (∃ c : ℤ, (2 * (6 : ℝ) + 3 * (p : ℝ) - 6) ^ 2 -
        16 * (p : ℝ) * (6 : ℝ) + 48 * (p : ℝ) + 16 * (6 : ℝ) - 32 = (c : ℝ) ^ 2) ↔
      p = 4 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : 9 * (p : ℤ) ^ 2 - 12 * (p : ℤ) + 100 = c ^ 2 := by
      have hR : 9 * (p : ℝ) ^ 2 - 12 * (p : ℝ) + 100 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have hfac : (|c| - (3 * (p : ℤ) - 2)) * (|c| + (3 * (p : ℤ) - 2)) = 96 := by
      nlinarith [sq_abs c]
    have hp1 : 0 < 3 * (p : ℤ) - 2 := by omega
    have hpos2 : 0 < |c| + (3 * (p : ℤ) - 2) := by nlinarith [abs_nonneg c]
    have hpos1 : 0 < |c| - (3 * (p : ℤ) - 2) := by nlinarith
    have hlt : |c| - (3 * (p : ℤ) - 2) < 10 := by
      have hgt : |c| - (3 * (p : ℤ) - 2) < |c| + (3 * (p : ℤ) - 2) := by omega
      nlinarith
    have hdvd : (|c| - (3 * (p : ℤ) - 2)) ∣ 96 := ⟨_, hfac.symm⟩
    interval_cases hA : |c| - (3 * (p : ℤ) - 2) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : |c| + (3 * (p : ℤ) - 2) = 96 := by nlinarith
      omega
    · have hB : |c| + (3 * (p : ℤ) - 2) = 48 := by nlinarith
      omega
    · have hB : |c| + (3 * (p : ℤ) - 2) = 32 := by nlinarith
      omega
    · have hB : |c| + (3 * (p : ℤ) - 2) = 24 := by nlinarith
      omega
    · have hB : |c| + (3 * (p : ℤ) - 2) = 16 := by nlinarith
      omega
    · have hB : |c| + (3 * (p : ℤ) - 2) = 12 := by nlinarith
      omega
  · rintro rfl
    exact ⟨14, by norm_num⟩

/-- Repaired Theorem 4 of `arXiv:2603.07232`: for `1 ≤ p` and `3 ≤ n`, `K_{p,p} \nabla C_n` is
`D`-integral if and only if `(p, n) ∈ {(1, 3), (2, 4), (9, 4), (4, 6)}`, restoring the two
solutions `(2, 4)` and `(9, 4)` missed in Case 2 of the source proof. -/
theorem isDistanceIntegral_bipartiteCycleJoinGraph_iff {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) :
    ((bipartiteCycleJoinGraph p n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      (p = 1 ∧ n = 3) ∨ (p = 2 ∧ n = 4) ∨ (p = 9 ∧ n = 4) ∨ (p = 4 ∧ n = 6) := by
  rw [hasIntegralSpectrum_distanceMatrix_bipartiteCycleJoinGraph_iff hp hn]
  constructor
  · rintro ⟨rfl | rfl | rfl, hc⟩
    · exact Or.inl ⟨(bipartiteCycle_n3_iff hp).mp hc, rfl⟩
    · rcases (bipartiteCycle_n4_iff hp).mp hc with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(bipartiteCycle_n6_iff hp).mp hc, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, (bipartiteCycle_n3_iff (by omega)).mpr rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), (bipartiteCycle_n4_iff (by omega)).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), (bipartiteCycle_n4_iff (by omega)).mpr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), (bipartiteCycle_n6_iff (by omega)).mpr rfl⟩

private lemma not_sq_241 : ¬ ∃ c : ℤ, (241 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (241 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 15 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 241 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_640 : ¬ ∃ c : ℤ, (640 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (640 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 25 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 640 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_3321 : ¬ ∃ c : ℤ, (3321 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (3321 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 57 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 3321 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_964 : ¬ ∃ c : ℤ, (964 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (964 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 31 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 964 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_5185 : ¬ ∃ c : ℤ, (5185 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (5185 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 72 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 5185 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_873 : ¬ ∃ c : ℤ, (873 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (873 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 29 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 873 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_1828 : ¬ ∃ c : ℤ, (1828 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (1828 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 42 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 1828 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

private lemma not_sq_10161 : ¬ ∃ c : ℤ, (10161 : ℝ) = (c : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  have hz : (10161 : ℤ) = c ^ 2 := by exact_mod_cast hc
  have hle : |c| ≤ 100 := by nlinarith [sq_abs c]
  have hnn : 0 ≤ |c| := abs_nonneg c
  have habs : |c| ^ 2 = 10161 := by nlinarith [sq_abs c]
  interval_cases hC : |c| <;> norm_num at habs

/-- Theorem 5 of `arXiv:2603.07232`: for `1 ≤ m` and `3 ≤ n`, the dumbbell graph
`\mathbf{DB}(W_{m,n})` is never `D`-integral. -/
theorem not_isDistanceIntegral_dumbbellWheelGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ¬ ((dumbbellWheelGraph m n).distanceMatrix ℝ).HasIntegralSpectrum := by
  rw [hasIntegralSpectrum_distanceMatrix_dumbbellWheelGraph_iff hm hn]
  rintro ⟨rfl | rfl | rfl, ⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  · have hz₁ : (c₁ ^ 2 - ((m : ℤ) - 1) ^ 2 : ℤ) = 48 := by
      have hR : ((c₁ : ℝ) ^ 2 - ((m : ℝ) - 1) ^ 2) = 48 := by
        norm_num at hc₁
        linarith
      exact_mod_cast hR
    have hfac : (|c₁| - ((m : ℤ) - 1)) * (|c₁| + ((m : ℤ) - 1)) = 48 := by
      nlinarith [sq_abs c₁]
    have hm0 : 0 ≤ (m : ℤ) - 1 := by omega
    have hpos2 : 0 < |c₁| + ((m : ℤ) - 1) := by nlinarith [abs_nonneg c₁]
    have hpos1 : 0 < |c₁| - ((m : ℤ) - 1) := by
      by_contra hle0
      nlinarith [hfac, hpos2]
    have hlt : |c₁| - ((m : ℤ) - 1) < 7 := by
      have : |c₁| - ((m : ℤ) - 1) ≤ |c₁| + ((m : ℤ) - 1) := by omega
      nlinarith
    have hdvd : (|c₁| - ((m : ℤ) - 1)) ∣ 48 := ⟨_, hfac.symm⟩
    interval_cases hA : |c₁| - ((m : ℤ) - 1) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : |c₁| + ((m : ℤ) - 1) = 48 := by nlinarith
      omega
    · have hB : |c₁| + ((m : ℤ) - 1) = 24 := by nlinarith
      have hm12 : m = 12 := by omega
      subst hm12
      norm_num at hc₂
      exact not_sq_3321 ⟨c₂, hc₂⟩
    · have hB : |c₁| + ((m : ℤ) - 1) = 16 := by nlinarith
      omega
    · have hB : |c₁| + ((m : ℤ) - 1) = 12 := by nlinarith
      have hm5 : m = 5 := by omega
      subst hm5
      norm_num at hc₂
      exact not_sq_640 ⟨c₂, hc₂⟩
    · have hB : |c₁| + ((m : ℤ) - 1) = 8 := by nlinarith
      have hm2 : m = 2 := by omega
      subst hm2
      norm_num at hc₂
      exact not_sq_241 ⟨c₂, hc₂⟩
  · have hz₁ : (c₁ ^ 2 - (m : ℤ) ^ 2 : ℤ) = 64 := by
      have hR : ((c₁ : ℝ) ^ 2 - (m : ℝ) ^ 2) = 64 := by
        norm_num at hc₁
        linarith
      exact_mod_cast hR
    have hfac : (|c₁| - (m : ℤ)) * (|c₁| + (m : ℤ)) = 64 := by
      nlinarith [sq_abs c₁]
    have hpos2 : 0 < |c₁| + (m : ℤ) := by nlinarith [abs_nonneg c₁]
    have hpos1 : 0 < |c₁| - (m : ℤ) := by
      by_contra hle0
      nlinarith [hfac, hpos2]
    have hlt : |c₁| - (m : ℤ) < 8 := by
      have : |c₁| - (m : ℤ) < |c₁| + (m : ℤ) := by omega
      nlinarith
    have hdvd : (|c₁| - (m : ℤ)) ∣ 64 := ⟨_, hfac.symm⟩
    interval_cases hA : |c₁| - (m : ℤ) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : |c₁| + (m : ℤ) = 64 := by nlinarith
      omega
    · have hB : |c₁| + (m : ℤ) = 32 := by nlinarith
      have hm15 : m = 15 := by omega
      subst hm15
      norm_num at hc₂
      exact not_sq_5185 ⟨c₂, hc₂⟩
    · have hB : |c₁| + (m : ℤ) = 16 := by nlinarith
      have hm6 : m = 6 := by omega
      subst hm6
      norm_num at hc₂
      exact not_sq_964 ⟨c₂, hc₂⟩
  · have hz₁ : (c₁ ^ 2 - ((m : ℤ) + 2) ^ 2 : ℤ) = 96 := by
      have hR : ((c₁ : ℝ) ^ 2 - ((m : ℝ) + 2) ^ 2) = 96 := by
        norm_num at hc₁
        linarith
      exact_mod_cast hR
    have hfac : (|c₁| - ((m : ℤ) + 2)) * (|c₁| + ((m : ℤ) + 2)) = 96 := by
      nlinarith [sq_abs c₁]
    have hpos2 : 0 < |c₁| + ((m : ℤ) + 2) := by nlinarith [abs_nonneg c₁]
    have hpos1 : 0 < |c₁| - ((m : ℤ) + 2) := by
      by_contra hle0
      nlinarith [hfac, hpos2]
    have hlt : |c₁| - ((m : ℤ) + 2) < 10 := by
      have : |c₁| - ((m : ℤ) + 2) < |c₁| + ((m : ℤ) + 2) := by omega
      nlinarith
    have hdvd : (|c₁| - ((m : ℤ) + 2)) ∣ 96 := ⟨_, hfac.symm⟩
    interval_cases hA : |c₁| - ((m : ℤ) + 2) <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : |c₁| + ((m : ℤ) + 2) = 96 := by nlinarith
      omega
    · have hB : |c₁| + ((m : ℤ) + 2) = 48 := by nlinarith
      have hm21 : m = 21 := by omega
      subst hm21
      norm_num at hc₂
      exact not_sq_10161 ⟨c₂, hc₂⟩
    · have hB : |c₁| + ((m : ℤ) + 2) = 32 := by nlinarith
      omega
    · have hB : |c₁| + ((m : ℤ) + 2) = 24 := by nlinarith
      have hm8 : m = 8 := by omega
      subst hm8
      norm_num at hc₂
      exact not_sq_1828 ⟨c₂, hc₂⟩
    · have hB : |c₁| + ((m : ℤ) + 2) = 16 := by nlinarith
      have hm3 : m = 3 := by omega
      subst hm3
      norm_num at hc₂
      exact not_sq_873 ⟨c₂, hc₂⟩
    · have hB : |c₁| + ((m : ℤ) + 2) = 12 := by nlinarith
      omega

end DistanceIntegralTheorems

/-! ### Source-Errata Counterexamples on Canonical `SimpleGraph` Carriers -/

section Counterexamples

/-- Counterexample for Lemma `\ref{l1}`: `2` (the `k = 0` eigenvalue `2 \cos(0)`) is an eigenvalue
of `(SimpleGraph.cycleGraph 3).adjMatrix ℝ`, whereas `\ref{l1}` restricts `k` to `1, \dots, n - 1`
(which yields only `-1` for `n = 3`). -/
theorem counterexample_lemma1_cycleGraph :
    ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly.IsRoot 2 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 → 2 * Real.cos (2 * Real.pi * (k : ℝ) / 3) = -1 := by
  constructor
  · have hmem : (2 : ℝ) ∈ ((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly.roots := by
      rw [roots_charpoly_adjMatrix_cycleGraph (by decide)]
      refine Multiset.mem_map.mpr ⟨(0 : Fin 3), Finset.mem_univ (0 : Fin 3), ?_⟩
      simp
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hmem
  · intro k hk1 hk2
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      ring

/-- Counterexample for Theorem `\ref{t3}`: `0` (equal to `p - 2` at `p = 2`) is an eigenvalue of
`D(K_{2,2} \nabla C_3)`, whereas none of the eigenvalues listed in Theorem `\ref{t3}` equals `0`. -/
theorem counterexample_theorem3_bipartiteCycleJoinGraph :
    ((bipartiteCycleJoinGraph 2 3).distanceMatrix ℝ).charpoly.IsRoot 0 ∧
      (-2 : ℝ) ≠ 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 → -2 - 2 * Real.cos (2 * Real.pi * (k : ℝ) / 3) ≠ 0) ∧
      ((2 * (3 : ℝ) + 3 * 2 - 6 +
          Real.sqrt ((2 * 3 + 3 * 2 - 6) ^ 2 - 16 * 2 * 3 + 48 * 2 + 16 * 3 - 32)) / 2 ≠ 0) ∧
      ((2 * (3 : ℝ) + 3 * 2 - 6 -
          Real.sqrt ((2 * 3 + 3 * 2 - 6) ^ 2 - 16 * 2 * 3 + 48 * 2 + 16 * 3 - 32)) / 2 ≠ 0) := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def,
      charpoly_distanceMatrix_bipartiteCycleJoinGraph (by decide) (by decide)]
    norm_num
  · intro k hk1 hk2
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
  · intro h
    have hsqrt : Real.sqrt 52 = -6 := by linarith
    have hnn : 0 ≤ Real.sqrt 52 := Real.sqrt_nonneg 52
    linarith
  · intro h
    have hsqrt : Real.sqrt 52 = 6 := by linarith
    have hsq := congrArg (fun x : ℝ => x ^ 2) hsqrt
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Counterexample for Theorem 4 (Case 2): `K_{2,2} \nabla C_4` is `D`-integral. -/
theorem counterexample_theorem4_bipartiteCycleJoinGraph_2_4 :
    ((bipartiteCycleJoinGraph 2 4).distanceMatrix ℝ).HasIntegralSpectrum :=
  (isDistanceIntegral_bipartiteCycleJoinGraph_iff (by decide) (by decide)).mpr
    (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Counterexample for Theorem 4 (Case 2): `K_{9,9} \nabla C_4` is `D`-integral. -/
theorem counterexample_theorem4_bipartiteCycleJoinGraph_9_4 :
    ((bipartiteCycleJoinGraph 9 4).distanceMatrix ℝ).HasIntegralSpectrum :=
  (isDistanceIntegral_bipartiteCycleJoinGraph_iff (by decide) (by decide)).mpr
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Counterexample for Lemma `\ref{121}` on `\mathbf{DB}(W_{2,3})` (`m = 2 ≥ 2, n = 3 ≥ 3`): the
eigenvalue `-1` has multiplicity `5` (four from `k = 1, 2` and one from the first quadratic) and
`-4` has multiplicity `1` (from `(-4)^{m-1}`), whereas Lemma `\ref{121}`'s indexing `k = 2, 3`
gives `-2 - 2\cos(4\pi/3) = -1` and `-2 - 2\cos(2\pi) = -4` with multiplicity `2` each, predicting
multiplicities `3` for `-1` and `3` for `-4`. -/
theorem counterexample_lemma_dumbbell_cycleEigenvalues_2_3 :
    ((dumbbellWheelGraph 2 3).distanceMatrix ℝ).charpoly.rootMultiplicity (-1) = 5 ∧
      ((dumbbellWheelGraph 2 3).distanceMatrix ℝ).charpoly.rootMultiplicity (-4) = 1 ∧
      -2 - 2 * Real.cos (2 * Real.pi * 2 / 3) = -1 ∧
      -2 - 2 * Real.cos (2 * Real.pi * 3 / 3) = -4 := by
  have hcp2 := charpoly_distanceMatrix_dumbbellWheelGraph (m := 2) (n := 3) (by decide) (by decide)
  have hprod :
      (∏ k ∈ Finset.Ico (1 : ℕ) 3,
        (Polynomial.X +
          Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / ((3 : ℕ) : ℝ)))) ^ 2) =
        (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 4 := by
    have hIco : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
    rw [hIco, Finset.prod_pair (by decide)]
    have hcos1 : 2 + 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
          push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hcos2 : 2 + 2 * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi by
          push_cast; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      ring
    rw [hcos1, hcos2]
    ring
  change _ = _ * _ * _ * _ *
      (∏ k ∈ Finset.Ico (1 : ℕ) 3,
        (Polynomial.X +
          Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / ((3 : ℕ) : ℝ)))) ^ 2) at hcp2
  rw [hprod] at hcp2
  norm_num at hcp2
  simp only [map_ofNat] at hcp2
  have hq1 : Polynomial.X ^ 2 + (9 : Polynomial ℝ) * Polynomial.X + 8 =
      (Polynomial.X + 1) * (Polynomial.X + 8) := by
    ring
  have hcp_ne2 : ((dumbbellWheelGraph 2 3).distanceMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfac :
        ((dumbbellWheelGraph 2 3).distanceMatrix ℝ).charpoly =
          (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 5 *
            ((Polynomial.X + 8) *
              (Polynomial.X ^ 2 - 17 * Polynomial.X + 12) *
              (Polynomial.X + 4) * Polynomial.X) := by
      rw [hcp2, hq1, map_neg, map_one, sub_neg_eq_add]
      ring
    have hnroot : ¬ ((Polynomial.X + 8) *
        (Polynomial.X ^ 2 - 17 * Polynomial.X + 12) *
        (Polynomial.X + 4) * Polynomial.X).IsRoot (-1 : ℝ) := by
      rw [Polynomial.IsRoot.def]
      norm_num
    rw [hfac, Polynomial.rootMultiplicity_mul (by rw [← hfac]; exact hcp_ne2),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero hnroot, add_zero]
  · have hfac :
        ((dumbbellWheelGraph 2 3).distanceMatrix ℝ).charpoly =
          (Polynomial.X - Polynomial.C (-4 : ℝ)) ^ 1 *
            ((Polynomial.X + 1) ^ 5 * (Polynomial.X + 8) *
              (Polynomial.X ^ 2 - 17 * Polynomial.X + 12) *
              Polynomial.X) := by
      rw [hcp2, hq1, map_neg, map_ofNat, sub_neg_eq_add]
      ring
    have hnroot : ¬ ((Polynomial.X + 1) ^ 5 * (Polynomial.X + 8) *
        (Polynomial.X ^ 2 - 17 * Polynomial.X + 12) *
        Polynomial.X).IsRoot (-4 : ℝ) := by
      rw [Polynomial.IsRoot.def]
      norm_num
    rw [hfac, Polynomial.rootMultiplicity_mul (by rw [← hfac]; exact hcp_ne2),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero hnroot, add_zero]
  · rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  · rw [show 2 * Real.pi * 3 / 3 = 2 * Real.pi by ring, Real.cos_two_pi]
    ring

end Counterexamples

end Papers.arxiv_2603_07232
