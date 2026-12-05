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

public import Papers.arxiv_2603_07232.DumbbellSpectra

/-!
# Characterization of Distance Laplacian Integral Dumbbell Graphs for `arXiv:2603.07232`

This module formalizes Section 3 of Pirzada–Mushtaq–de Lima (`arXiv:2603.07232`), giving the
complete classification of `D^L`-integral dumbbell graphs `\mathbf{DB}(W_{m,n})`, together with
Lean counterexamples on canonical `SimpleGraph` carriers for the Section 3 statement and count
discrepancies:

1. **Repaired Theorem 6** (`isDistLapIntegral_dumbbellWheelGraph_iff`): for `1 ≤ m` and `3 ≤ n`,
   `D^L(\mathbf{DB}(W_{m,n}))` has integral spectrum if and only if `(m, n)` is one of the
   **11** pairs in
   `{(4, 3), (5, 3), (5, 4), (6, 4), (14, 4), (4, 6), (5, 6), (7, 6), (8, 6), (12, 6), (19, 6)}`.
2. **Section 3 source-errata counterexamples** (all on genuine `SimpleGraph` instances):
   - `counterexample_lemma6_dumbbell_cycleEigenvalues_2_3`: for `\mathbf{DB}(W_{2,3})`
     (`m = 2, n = 3`), the true cycle eigenvalue `3m + 5n - 2 + 2\cos(2\pi/3) = 18` is an
     eigenvalue of `D^L(\mathbf{DB}(W_{2,3}))` with multiplicity `4`, whereas the literal formula
     `(3m + 5n - 2)^{n - 1} + 2\cos(2k\pi/n)` of Lemma `\ref{l6}` yields `19^2 - 1 = 360`, which
     is not an eigenvalue of `D^L(\mathbf{DB}(W_{2,3}))`.
   - `counterexample_theorem6_dumbbell_4_6` and `counterexample_theorem6_dumbbell_5_6`: both
     `\mathbf{DB}(W_{4,6})` and `\mathbf{DB}(W_{5,6})` are `D^L`-integral (and both satisfy
     `m ≥ 2`), showing there are 11 `D^L`-integral dumbbell graphs rather than 9 (or 8).

## Source correspondence

Corresponds to Section 3 (Lemma `\ref{l6}`, Theorem 6, and the Section 3 count remark) of
`main_after_referee.tex`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2603_07232

section DistanceLaplacianIntegralTheorems

/-- Diophantine case `n = 3` for Theorem 6 (`(3m - 11)^2 + 48 = c^2` has solutions `m = 4, 5`). -/
private lemma dumbbell_distLap_n3_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ c : ℤ, (3 * (m : ℝ) - 3 * (3 : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (3 : ℝ) = (c : ℝ) ^ 2) ↔
      m = 4 ∨ m = 5 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : (3 * (m : ℤ) - 11) ^ 2 + 48 = c ^ 2 := by
      have hR : (3 * (m : ℝ) - 11) ^ 2 + 48 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    by_cases hm3 : m ≤ 3
    · interval_cases m <;> norm_num at hz
      · have hle : |c| ≤ 11 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 112 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
      · have hle : |c| ≤ 9 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 73 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
      · have hle : |c| ≤ 8 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 52 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
    · have hm4 : 4 ≤ m := by omega
      have hfac : (|c| - (3 * (m : ℤ) - 11)) * (|c| + (3 * (m : ℤ) - 11)) = 48 := by
        nlinarith [sq_abs c]
      have hpos : 0 < 3 * (m : ℤ) - 11 := by omega
      have hpos2 : 0 < |c| + (3 * (m : ℤ) - 11) := by nlinarith [abs_nonneg c]
      have hpos1 : 0 < |c| - (3 * (m : ℤ) - 11) := by nlinarith
      have hlt : |c| - (3 * (m : ℤ) - 11) < 7 := by
        have : |c| - (3 * (m : ℤ) - 11) ≤ |c| + (3 * (m : ℤ) - 11) := by omega
        nlinarith
      have hdvd : (|c| - (3 * (m : ℤ) - 11)) ∣ 48 := ⟨_, hfac.symm⟩
      interval_cases hA : |c| - (3 * (m : ℤ) - 11) <;>
        try (exfalso; exact absurd hdvd (by decide))
      · have hB : |c| + (3 * (m : ℤ) - 11) = 48 := by nlinarith
        omega
      · have hB : |c| + (3 * (m : ℤ) - 11) = 24 := by nlinarith
        omega
      · have hB : |c| + (3 * (m : ℤ) - 11) = 16 := by nlinarith
        omega
      · have hB : |c| + (3 * (m : ℤ) - 11) = 12 := by nlinarith
        right; omega
      · have hB : |c| + (3 * (m : ℤ) - 11) = 8 := by nlinarith
        left; omega
  · rintro (rfl | rfl)
    · exact ⟨7, by norm_num⟩
    · exact ⟨8, by norm_num⟩

/-- Diophantine case `n = 4` for Theorem 6 (`(3m - 16)^2 + 16m = c^2` has solutions
`m = 5, 6, 14`). -/
private lemma dumbbell_distLap_n4_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ c : ℤ, (3 * (m : ℝ) - 3 * (4 : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (4 : ℝ) = (c : ℝ) ^ 2) ↔
      m = 5 ∨ m = 6 ∨ m = 14 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : 9 * (m : ℤ) ^ 2 - 80 * (m : ℤ) + 256 = c ^ 2 := by
      have hR : 9 * (m : ℝ) ^ 2 - 80 * (m : ℝ) + 256 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    by_cases hm4 : m ≤ 4
    · interval_cases m <;> norm_num at hz
      · have hle : |c| ≤ 14 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 185 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
      · have hle : |c| ≤ 12 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 132 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
      · have hle : |c| ≤ 10 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 97 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
      · have hle : |c| ≤ 9 := by nlinarith [sq_abs c]
        have hnn : 0 ≤ |c| := abs_nonneg c
        have hsq : |c| ^ 2 = 80 := by nlinarith [sq_abs c]
        interval_cases |c| <;> omega
    · have hm5 : 5 ≤ m := by omega
      have hfac : (3 * |c| - (9 * (m : ℤ) - 40)) * (3 * |c| + (9 * (m : ℤ) - 40)) = 704 := by
        nlinarith [sq_abs c]
      have hpos : 0 < 9 * (m : ℤ) - 40 := by omega
      have hpos2 : 0 < 3 * |c| + (9 * (m : ℤ) - 40) := by nlinarith [abs_nonneg c]
      have hpos1 : 0 < 3 * |c| - (9 * (m : ℤ) - 40) := by nlinarith
      have hlt : 3 * |c| - (9 * (m : ℤ) - 40) < 27 := by
        have hgt : 3 * |c| - (9 * (m : ℤ) - 40) < 3 * |c| + (9 * (m : ℤ) - 40) := by omega
        nlinarith
      have hdvd : (3 * |c| - (9 * (m : ℤ) - 40)) ∣ 704 := ⟨_, hfac.symm⟩
      interval_cases hA : 3 * |c| - (9 * (m : ℤ) - 40) <;>
        try (exfalso; exact absurd hdvd (by decide))
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 704 := by nlinarith
        omega
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 352 := by nlinarith
        omega
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 176 := by nlinarith
        right; right; omega
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 88 := by nlinarith
        omega
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 64 := by nlinarith
        omega
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 44 := by nlinarith
        right; left; omega
      · have hB : 3 * |c| + (9 * (m : ℤ) - 40) = 32 := by nlinarith
        left; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨9, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨30, by norm_num⟩

/-- Diophantine case `n = 6` for repaired Theorem 6 (`(3m - 18)^2 + 160 = c^2` has solutions
`m ∈ {4, 5, 7, 8, 12, 19}`, handling both signs of `3m - 18`). -/
private lemma dumbbell_distLap_n6_iff {m : ℕ} (hm : 1 ≤ m) :
    (∃ c : ℤ, (3 * (m : ℝ) - 3 * (6 : ℝ) - 4) ^ 2 + 4 * (m : ℝ) * (6 : ℝ) = (c : ℝ) ^ 2) ↔
      m = 4 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 12 ∨ m = 19 := by
  constructor
  · rintro ⟨c, hc⟩
    have hz : (3 * (m : ℤ) - 18) ^ 2 + 160 = c ^ 2 := by
      have hR : (3 * (m : ℝ) - 18) ^ 2 + 160 = (c : ℝ) ^ 2 := by linarith
      exact_mod_cast hR
    have hfac : (|c| - |3 * (m : ℤ) - 18|) * (|c| + |3 * (m : ℤ) - 18|) = 160 := by
      nlinarith [sq_abs c, sq_abs (3 * (m : ℤ) - 18)]
    have hpos2 : 0 < |c| + |3 * (m : ℤ) - 18| := by
      nlinarith [abs_nonneg c, abs_nonneg (3 * (m : ℤ) - 18)]
    have hpos1 : 0 < |c| - |3 * (m : ℤ) - 18| := by nlinarith
    have hlt : |c| - |3 * (m : ℤ) - 18| < 13 := by
      have : |c| - |3 * (m : ℤ) - 18| ≤ |c| + |3 * (m : ℤ) - 18| := by
        linarith [abs_nonneg (3 * (m : ℤ) - 18)]
      nlinarith
    have hdvd : (|c| - |3 * (m : ℤ) - 18|) ∣ 160 := ⟨_, hfac.symm⟩
    interval_cases hA : |c| - |3 * (m : ℤ) - 18| <;>
      try (exfalso; exact absurd hdvd (by decide))
    · have hB : |c| + |3 * (m : ℤ) - 18| = 160 := by nlinarith
      omega
    · have hB : |c| + |3 * (m : ℤ) - 18| = 80 := by nlinarith
      have habs : |3 * (m : ℤ) - 18| = 39 := by omega
      rcases abs_eq (by omega : (0 : ℤ) ≤ 39) |>.mp habs with h | h
      · right; right; right; right; right; omega
      · exfalso; omega
    · have hB : |c| + |3 * (m : ℤ) - 18| = 40 := by nlinarith
      have habs : |3 * (m : ℤ) - 18| = 18 := by omega
      rcases abs_eq (by omega : (0 : ℤ) ≤ 18) |>.mp habs with h | h
      · right; right; right; right; left; omega
      · exfalso; omega
    · have hB : |c| + |3 * (m : ℤ) - 18| = 32 := by nlinarith
      omega
    · have hB : |c| + |3 * (m : ℤ) - 18| = 20 := by nlinarith
      have habs : |3 * (m : ℤ) - 18| = 6 := by omega
      rcases abs_eq (by omega : (0 : ℤ) ≤ 6) |>.mp habs with h | h
      · right; right; right; left; omega
      · left; omega
    · have hB : |c| + |3 * (m : ℤ) - 18| = 16 := by nlinarith
      have habs : |3 * (m : ℤ) - 18| = 3 := by omega
      rcases abs_eq (by omega : (0 : ℤ) ≤ 3) |>.mp habs with h | h
      · right; right; left; omega
      · right; left; omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨14, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨41, by norm_num⟩

/-- Finite list of the 11 `D^L`-integral dumbbell graph parameters `(m, n)` (`1 ≤ m`, `3 ≤ n`). -/
def dumbbellDistLapIntegralPairs : Finset (ℕ × ℕ) :=
  {(4, 3), (5, 3), (5, 4), (6, 4), (14, 4), (4, 6), (5, 6), (7, 6), (8, 6), (12, 6), (19, 6)}

/-- Repaired Theorem 6 of `arXiv:2603.07232`: for `1 ≤ m` and `3 ≤ n`, the dumbbell graph
`\mathbf{DB}(W_{m,n})` is `D^L`-integral if and only if `(m, n) ∈ dumbbellDistLapIntegralPairs`,
restoring the two omitted `n = 6` solutions `(4, 6)` and `(5, 6)`. -/
theorem isDistLapIntegral_dumbbellWheelGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ((dumbbellWheelGraph m n).distLapMatrix ℝ).HasIntegralSpectrum ↔
      (m, n) ∈ dumbbellDistLapIntegralPairs := by
  rw [hasIntegralSpectrum_distLapMatrix_dumbbellWheelGraph_iff hm hn]
  constructor
  · rintro ⟨rfl | rfl | rfl, hc⟩
    · rcases (dumbbell_distLap_n3_iff hm).mp hc with rfl | rfl <;> decide
    · rcases (dumbbell_distLap_n4_iff hm).mp hc with rfl | rfl | rfl <;> decide
    · rcases (dumbbell_distLap_n6_iff hm).mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hmem
    simp only [dumbbellDistLapIntegralPairs, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, (dumbbell_distLap_n3_iff (by omega)).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, (dumbbell_distLap_n3_iff (by omega)).mpr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), (dumbbell_distLap_n4_iff (by omega)).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), (dumbbell_distLap_n4_iff (by omega)).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨Or.inr (Or.inl rfl), (dumbbell_distLap_n4_iff (by omega)).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨Or.inr (Or.inr rfl), (dumbbell_distLap_n6_iff (by omega)).mpr (Or.inl rfl)⟩
    · exact ⟨Or.inr (Or.inr rfl), (dumbbell_distLap_n6_iff (by omega)).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨Or.inr (Or.inr rfl),
        (dumbbell_distLap_n6_iff (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨Or.inr (Or.inr rfl),
        (dumbbell_distLap_n6_iff (by omega)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact ⟨Or.inr (Or.inr rfl),
        (dumbbell_distLap_n6_iff (by omega)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    · exact ⟨Or.inr (Or.inr rfl),
        (dumbbell_distLap_n6_iff (by omega)).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩

end DistanceLaplacianIntegralTheorems

/-! ### Section 3 Source-Errata Counterexamples on Canonical `SimpleGraph` Carriers -/

section Counterexamples

/-- Counterexample for Lemma `\ref{l6}`: for `\mathbf{DB}(W_{2,3})` (`m = 2, n = 3`), `18`
(`3m + 5n - 2 + 2\cos(2\pi/3)`) is an eigenvalue of `D^L(\mathbf{DB}(W_{2,3}))` with multiplicity
`4`, whereas the literal expression `(3m + 5n - 2)^{n - 1} + 2\cos(2\pi/3) = 19^2 - 1 = 360` of
Lemma `\ref{l6}` is not an eigenvalue of `D^L(\mathbf{DB}(W_{2,3}))`. -/
theorem counterexample_lemma6_dumbbell_cycleEigenvalues_2_3 :
    ((dumbbellWheelGraph 2 3).distLapMatrix ℝ).charpoly.rootMultiplicity 18 = 4 ∧
      ¬ ((dumbbellWheelGraph 2 3).distLapMatrix ℝ).charpoly.IsRoot
        ((3 * (2 : ℝ) + 5 * (3 : ℝ) - 2) ^ (3 - 1) + 2 * Real.cos (2 * Real.pi * 1 / 3)) := by
  have hcp := charpoly_distLapMatrix_dumbbellWheelGraph (m := 2) (n := 3) (by decide) (by decide)
  have hprod :
      (∏ k ∈ Finset.Ico (1 : ℕ) 3,
        (Polynomial.X - Polynomial.C (3 * (2 : ℝ) + 5 * (3 : ℝ) - 2 +
          2 * Real.cos (2 * Real.pi * (k : ℝ) / ((3 : ℕ) : ℝ)))) ^ 2) =
        (Polynomial.X - Polynomial.C (18 : ℝ)) ^ 4 := by
    have hIco : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
    rw [hIco, Finset.prod_pair (by decide)]
    have hcos1 : 3 * (2 : ℝ) + 5 * (3 : ℝ) - 2 +
        2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 18 := by
      rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
          push_cast; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hcos2 : 3 * (2 : ℝ) + 5 * (3 : ℝ) - 2 +
        2 * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 18 := by
      rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi by
          push_cast; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      ring
    rw [hcos1, hcos2]
    ring
  change _ = _ * _ * _ * _ * _ *
      (∏ k ∈ Finset.Ico (1 : ℕ) 3,
        (Polynomial.X - Polynomial.C (3 * (2 : ℝ) + 5 * (3 : ℝ) - 2 +
          2 * Real.cos (2 * Real.pi * (k : ℝ) / ((3 : ℕ) : ℝ)))) ^ 2) at hcp
  rw [hprod] at hcp
  norm_num at hcp
  simp only [map_ofNat] at hcp
  have hcp_ne : ((dumbbellWheelGraph 2 3).distLapMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  constructor
  · let q : ℝ[X] :=
      Polynomial.X * (Polynomial.X - 15) * (Polynomial.X ^ 2 - 41 * Polynomial.X + 402) *
        (Polynomial.X - 19) * (Polynomial.X - 15)
    have hfac :
        ((dumbbellWheelGraph 2 3).distLapMatrix ℝ).charpoly =
          (Polynomial.X - Polynomial.C (18 : ℝ)) ^ 4 * q := by
      rw [hcp, map_ofNat]
      dsimp [q]
      ring
    have hnroot : ¬ q.IsRoot 18 := by
      dsimp [q]
      rw [Polynomial.IsRoot.def]
      norm_num
    rw [hfac, Polynomial.rootMultiplicity_mul (by rw [← hfac]; exact hcp_ne),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero hnroot, add_zero]
  · have hcos360 : (3 * (2 : ℝ) + 5 * (3 : ℝ) - 2) ^ (3 - 1) +
        2 * Real.cos (2 * Real.pi * 1 / 3) = 360 := by
      rw [show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    rw [hcos360, Polynomial.IsRoot.def, hcp]
    norm_num

/-- Counterexample for Theorem 6 (and Section 3 count remark): `\mathbf{DB}(W_{4,6})` is a
`D^L`-integral dumbbell graph omitted by Theorem 6. -/
theorem counterexample_theorem6_dumbbell_4_6 :
    ((dumbbellWheelGraph 4 6).distLapMatrix ℝ).HasIntegralSpectrum :=
  (isDistLapIntegral_dumbbellWheelGraph_iff (by decide) (by decide)).mpr (by decide)

/-- Counterexample for Theorem 6 (and Section 3 count remark): `\mathbf{DB}(W_{5,6})` is a
`D^L`-integral dumbbell graph omitted by Theorem 6. -/
theorem counterexample_theorem6_dumbbell_5_6 :
    ((dumbbellWheelGraph 5 6).distLapMatrix ℝ).HasIntegralSpectrum :=
  (isDistLapIntegral_dumbbellWheelGraph_iff (by decide) (by decide)).mpr (by decide)

end Counterexamples

end Papers.arxiv_2603_07232
