module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticIndex
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2608_05056.UpperBound

import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
import PaperLib.Combinatorics.SimpleGraph.TokenGraph
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_05056.LowerBoundEven
import Papers.arxiv_2608_05056.LowerBoundOdd

/-!
# Main Lower Bounds, Exact Small Cases, and Bounds for the Achromatic Index of $J(n, 2)$

This module assembles the main results of Araujo-Pardo, Dalfó, and Reyes,
*On the achromatic index of Johnson graphs $J(n, 2)$* (`arXiv:2608.05056v1`), combining the explicit
box-decomposition lower bounds (`LowerBoundOdd`, `LowerBoundEven`) with the general optimization
upper bound (`UpperBound`):

1. **Combined lower bound**: defines `Papers.arxiv_2608_05056.johnsonTwoLowerBound` and
   proves `(johnsonTwoLowerBound n : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex` for all
   `n ≥ 3`, together with the four-case theorem
   `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_cases`.
2. **Observations on `upperF`**: identifies `n * (n - 2)` with `upperF n ((n - 1) / 2)` for odd
   `n ≥ 3`, and `n * (n - 3) + 2` with `upperF n (n / 2)` for even `n ≥ 4`.
3. **Exact small values and general bounds**: establishes exact achromatic indices
   `α₂(J(3, 2)) = 3`, `α₂(J(4, 2)) = 7`, and `α₂(J(5, 2)) = 15`, and packages the general lower and
   upper bounds in terms of `upperF` and `upperBoundU` for `n ≥ 6`.
4. **Conclusion and concrete bounds**: records `35 ≤ α₂(J(7, 2)) ≤ 37` along with concrete
   intended-domain bounds for `J(6, 2)`, `J(8, 2)`, and `J(12, 2)`.

## Main declarations

- **Combined lower bound**:
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound`,
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound_def`,
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound_odd`,
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound_four`,
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound_dvd_six`,
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound_even_not_dvd_six`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_cases`.
- **Observations on `upperF`**:
  `Papers.arxiv_2608_05056.upperF_observation_odd`,
  `Papers.arxiv_2608_05056.upperF_observation_even`.
- **Exact small values and general bounds**:
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_three_two`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_four_two`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_five_two`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_odd_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_even_not_dvd_six_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_dvd_six_bounds`.
- **Concrete bounds**:
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_seven_two_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_six_two_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_eight_two_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_twelve_two_bounds`.

## Source correspondence

Corresponds to `FINALOnlyJhonsonGraphs_250726_.tex`:
- Theorem `\label{lower}` (lines 261–277):
  `Papers.arxiv_2608_05056.johnsonTwoLowerBound`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_cases` (note that the printed fourth branch
  `n ≥ 6` and `n ≢ 0 (mod 6)` overlaps with odd `n ≥ 7`, where it still holds since
  `n(n - 3) + 2 ≤ n(n - 2)`; `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_cases` proves
  all four implications unconditionally).
- Corollary `\label{mainth}` (lines 392–430, proof lines 1195–1254):
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_three_two`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_four_two`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_five_two`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_odd_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_even_not_dvd_six_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_two_dvd_six_bounds`.
- Observation (lines 1312–1315):
  `Papers.arxiv_2608_05056.upperF_observation_odd`,
  `Papers.arxiv_2608_05056.upperF_observation_even`
  (the even algebraic identity `n(n - 3) + 2 = upperF n (n / 2)` holds for all even `n ≥ 4`,
  including `n = 4` where the sharper lower bound `7` applies).
- Section 3 (`\label{sec:conclusion}`, line 1353) and concrete
  Table `\label{tab:betterupper-bounds}` evaluations:
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_seven_two_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_six_two_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_eight_two_bounds`,
  `Papers.arxiv_2608_05056.achromaticIndex_johnsonGraph_fin_twelve_two_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

/-! ### 1. Combined Lower Bound -/

section CombinedLowerBound

/-- Piecewise lower bound for the achromatic index of `johnsonGraph (Fin n) 2` (`n ≥ 3`):
`n * (n - 2)` when `n` is odd, `7` when `n = 4`, `n * (n - 3) + 3` when `n` is even with `6 ∣ n`,
and `n * (n - 3) + 2` otherwise. -/
def johnsonTwoLowerBound (n : ℕ) : ℕ :=
  if Odd n then n * (n - 2)
  else if n = 4 then 7
  else if 6 ∣ n then n * (n - 3) + 3
  else n * (n - 3) + 2

/-- Definitional expansion of `Papers.arxiv_2608_05056.johnsonTwoLowerBound`. -/
lemma johnsonTwoLowerBound_def (n : ℕ) :
    johnsonTwoLowerBound n =
      if Odd n then n * (n - 2)
      else if n = 4 then 7
      else if 6 ∣ n then n * (n - 3) + 3
      else n * (n - 3) + 2 := by
  rfl

/-- Evaluation of `johnsonTwoLowerBound` for odd `n`. -/
@[simp]
theorem johnsonTwoLowerBound_odd {n : ℕ} (hodd : Odd n) :
    johnsonTwoLowerBound n = n * (n - 2) := by
  simp only [johnsonTwoLowerBound_def, hodd, ↓reduceIte]

/-- Evaluation of `johnsonTwoLowerBound` at `n = 4`. -/
@[simp]
theorem johnsonTwoLowerBound_four : johnsonTwoLowerBound 4 = 7 := by
  simp only [johnsonTwoLowerBound_def, show ¬ Odd 4 by decide, ↓reduceIte]

/-- Evaluation of `johnsonTwoLowerBound` when `6 ∣ n`. -/
theorem johnsonTwoLowerBound_dvd_six {n : ℕ} (h6 : 6 ∣ n) :
    johnsonTwoLowerBound n = n * (n - 3) + 3 := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) h6)
  have hnodd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
  have hne4 : n ≠ 4 := fun h ↦ by subst h; exact absurd h6 (by decide)
  simp only [johnsonTwoLowerBound_def, hnodd, hne4, h6, ↓reduceIte]

/-- Evaluation of `johnsonTwoLowerBound` for even `n ≥ 6` not divisible by `6`. -/
theorem johnsonTwoLowerBound_even_not_dvd_six {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (h6 : ¬ 6 ∣ n) : johnsonTwoLowerBound n = n * (n - 3) + 2 := by
  have hnodd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
  have hne4 : n ≠ 4 := by omega
  simp only [johnsonTwoLowerBound_def, hnodd, hne4, h6, ↓reduceIte]

/-- Combined lower bound on the achromatic index of `johnsonGraph (Fin n) 2` for every `n ≥ 3`.
-/
theorem lowerBound_johnsonGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (johnsonTwoLowerBound n : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex := by
  rcases Nat.even_or_odd n with heven | hodd
  · by_cases hn4 : n = 4
    · subst hn4
      rw [johnsonTwoLowerBound_four]
      exact seven_le_achromaticIndex_johnsonGraph_fin_four_two
    · have hn6 : 6 ≤ n := by obtain ⟨k, rfl⟩ := heven; omega
      by_cases h6 : 6 ∣ n
      · rw [johnsonTwoLowerBound_dvd_six h6]
        exact lowerBound_johnsonGraph_two_dvd_six hn6 h6
      · rw [johnsonTwoLowerBound_even_not_dvd_six hn6 heven h6]
        exact lowerBound_johnsonGraph_two_even hn6 heven
  · rw [johnsonTwoLowerBound_odd hodd]
    exact lowerBound_johnsonGraph_two_odd hn hodd

/-- Four-case lower bound on the achromatic index of `johnsonGraph (Fin n) 2` for `n ≥ 3`,
covering odd `n`, `n = 4`, `6 ≤ n` with `6 ∣ n`, and `6 ≤ n` with `¬ 6 ∣ n` unconditionally. -/
theorem lowerBound_johnsonGraph_two_cases {n : ℕ} (hn : 3 ≤ n) :
    (Odd n → ((n * (n - 2) : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex) ∧
    (n = 4 → (7 : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex) ∧
    (6 ≤ n ∧ 6 ∣ n → ((n * (n - 3) + 3 : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex) ∧
    (6 ≤ n ∧ ¬ 6 ∣ n →
      ((n * (n - 3) + 2 : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex) := by
  refine ⟨fun hodd ↦ lowerBound_johnsonGraph_two_odd hn hodd, ?_, ?_, ?_⟩
  · rintro rfl
    exact seven_le_achromaticIndex_johnsonGraph_fin_four_two
  · rintro ⟨hn6, h6⟩
    exact lowerBound_johnsonGraph_two_dvd_six hn6 h6
  · rintro ⟨hn6, _⟩
    rcases Nat.even_or_odd n with heven | hodd
    · exact lowerBound_johnsonGraph_two_even hn6 heven
    · have hsub : n - 2 = (n - 3) + 1 := by omega
      have hle : n * (n - 3) + 2 ≤ n * (n - 2) := by
        rw [hsub, Nat.mul_add, Nat.mul_one]
        omega
      exact (Nat.cast_le.mpr hle).trans (lowerBound_johnsonGraph_two_odd hn hodd)

end CombinedLowerBound

/-! ### 2. Observations Linking Lower Bounds to `upperF` -/

section Observations

/-- For every odd `n ≥ 3`, `n * (n - 2)` equals `upperF n ((n - 1) / 2)`. -/
theorem upperF_observation_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    n * (n - 2) = upperF n ((n - 1) / 2) := by
  obtain ⟨k, hk⟩ := hodd
  have hk_pos : 0 < k := by omega
  have hdiv2 : (n - 1) / 2 = k := by omega
  have hchoose : n.choose 2 = n * k := by
    rw [Nat.choose_two_right, show n - 1 = 2 * k by omega,
      show n * (2 * k) = 2 * (n * k) by ring]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [upperF_def, hdiv2, hchoose, show n * k * (n - 2) = n * (n - 2) * k by ring]
  exact (Nat.mul_div_cancel _ hk_pos).symm

/-- For every even `n ≥ 4`, `n * (n - 3) + 2` equals `upperF n (n / 2)`. -/
theorem upperF_observation_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    n * (n - 3) + 2 = upperF n (n / 2) := by
  obtain ⟨k, hk⟩ := heven
  have hk2 : 2 ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  have hn_eq : n = 2 * m + 4 := by omega
  have hdiv2 : n / 2 = m + 2 := by omega
  have hsub2 : n - 2 = 2 * m + 2 := by omega
  have hsub3 : n - 3 = 2 * m + 1 := by omega
  have hchoose : n.choose 2 = (m + 2) * (2 * m + 3) := by
    rw [Nat.choose_two_right, hn_eq, show 2 * m + 4 - 1 = 2 * m + 3 by omega,
      show (2 * m + 4) * (2 * m + 3) = 2 * ((m + 2) * (2 * m + 3)) by ring]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [upperF_def, hdiv2, hchoose, hsub2,
    show (m + 2) * (2 * m + 3) * (2 * m + 2) = (2 * m + 3) * (2 * m + 2) * (m + 2) by ring,
    Nat.mul_div_cancel _ (by omega : 0 < m + 2), hsub3, hn_eq]
  ring

end Observations

/-! ### 3. Exact Small Cases and General Bounds -/

section MainCorollary

/-- Exact achromatic index of `johnsonGraph (Fin 3) 2` (`J(3, 2) ≃g K_3`): `3`. -/
theorem achromaticIndex_johnsonGraph_fin_three_two :
    (johnsonGraph (Fin 3) 2).achromaticIndex = 3 := by
  rw [achromaticIndex_eq_of_iso (johnsonGraphComplIso (V := Fin 3) (by decide)),
    show Fintype.card (Fin 3) - 2 = 1 by decide,
    achromaticIndex_eq_of_iso (johnsonGraphOneIsoTop (Fin 3)), achromaticIndex_top_fin_three]

/-- Exact achromatic index of `johnsonGraph (Fin 4) 2`: `7`. -/
theorem achromaticIndex_johnsonGraph_fin_four_two :
    (johnsonGraph (Fin 4) 2).achromaticIndex = 7 := by
  refine le_antisymm ?_ seven_le_achromaticIndex_johnsonGraph_fin_four_two
  have hup := achromaticIndex_johnsonGraph_two_le_upperBoundU (n := 4) (by decide)
  rwa [upperBoundU_four] at hup

/-- Exact achromatic index of `johnsonGraph (Fin 5) 2`: `15`. -/
theorem achromaticIndex_johnsonGraph_fin_five_two :
    (johnsonGraph (Fin 5) 2).achromaticIndex = 15 := by
  refine le_antisymm ?_ ?_
  · have hup := achromaticIndex_johnsonGraph_two_le_upperBoundU (n := 5) (by decide)
    rwa [upperBoundU_five] at hup
  · have hlo := lowerBound_johnsonGraph_two_odd (n := 5) (by decide) ⟨2, rfl⟩
    simpa using hlo

/-- Lower and upper bounds on `(johnsonGraph (Fin n) 2).achromaticIndex` for odd `n ≥ 7`,
identifying the lower bound `n * (n - 2)` with `upperF n ((n - 1) / 2)`. -/
theorem achromaticIndex_johnsonGraph_two_odd_bounds {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    n * (n - 2) = upperF n ((n - 1) / 2) ∧
      ((upperF n ((n - 1) / 2) : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex ∧
      (johnsonGraph (Fin n) 2).achromaticIndex ≤ (upperBoundU n : ℕ∞) := by
  have hobs := upperF_observation_odd (by omega) hodd
  have hlo := lowerBound_johnsonGraph_two_odd (by omega) hodd
  rw [hobs] at hlo
  exact ⟨hobs, hlo, achromaticIndex_johnsonGraph_two_le_upperBoundU (by omega)⟩

/-- Lower and upper bounds on `(johnsonGraph (Fin n) 2).achromaticIndex` for even `n ≥ 6` with
`¬ 6 ∣ n`, identifying `n * (n - 3) + 2` with `upperF n (n / 2)`. -/
theorem achromaticIndex_johnsonGraph_two_even_not_dvd_six_bounds {n : ℕ} (hn : 6 ≤ n)
    (heven : Even n) (h6 : ¬ 6 ∣ n) :
    n * (n - 3) + 2 = upperF n (n / 2) ∧
      ((upperF n (n / 2) : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex ∧
      (johnsonGraph (Fin n) 2).achromaticIndex ≤ (upperBoundU n : ℕ∞) := by
  have hobs := upperF_observation_even (by omega) heven
  have hlo := lowerBound_johnsonGraph_two (by omega : 3 ≤ n)
  rw [johnsonTwoLowerBound_even_not_dvd_six hn heven h6, hobs] at hlo
  exact ⟨hobs, hlo, achromaticIndex_johnsonGraph_two_le_upperBoundU (by omega)⟩

/-- Lower and upper bounds on `(johnsonGraph (Fin n) 2).achromaticIndex` when `n ≥ 6` and
`6 ∣ n`, identifying `n * (n - 3) + 3` with `upperF n (n / 2) + 1`. -/
theorem achromaticIndex_johnsonGraph_two_dvd_six_bounds {n : ℕ} (hn : 6 ≤ n) (h6 : 6 ∣ n) :
    n * (n - 3) + 3 = upperF n (n / 2) + 1 ∧
      ((upperF n (n / 2) + 1 : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex ∧
      (johnsonGraph (Fin n) 2).achromaticIndex ≤ (upperBoundU n : ℕ∞) := by
  have heven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) h6)
  have hobs : n * (n - 3) + 3 = upperF n (n / 2) + 1 := by
    have h := upperF_observation_even (by omega) heven
    omega
  have hlo := lowerBound_johnsonGraph_two (by omega : 3 ≤ n)
  rw [johnsonTwoLowerBound_dvd_six h6, hobs] at hlo
  exact ⟨hobs, hlo, achromaticIndex_johnsonGraph_two_le_upperBoundU (by omega)⟩

end MainCorollary

/-! ### 4. Conclusion $J(7, 2)$ Bounds and Concrete Intended-Domain Instantiations -/

section ConcreteBounds

/-- Best bounds for `J(7, 2)`: `35 ≤ (johnsonGraph (Fin 7) 2).achromaticIndex ≤ 37`. -/
theorem achromaticIndex_johnsonGraph_fin_seven_two_bounds :
    (35 : ℕ∞) ≤ (johnsonGraph (Fin 7) 2).achromaticIndex ∧
      (johnsonGraph (Fin 7) 2).achromaticIndex ≤ 37 := by
  refine ⟨?_, ?_⟩
  · simpa using lowerBound_johnsonGraph_two_odd (n := 7) (by decide) ⟨3, rfl⟩
  · have hup := achromaticIndex_johnsonGraph_two_le_upperBoundU (n := 7) (by decide)
    rwa [upperBoundU_seven] at hup

/-- Concrete bounds for `J(6, 2)`: `21 ≤ (johnsonGraph (Fin 6) 2).achromaticIndex ≤ 29`. -/
theorem achromaticIndex_johnsonGraph_fin_six_two_bounds :
    (21 : ℕ∞) ≤ (johnsonGraph (Fin 6) 2).achromaticIndex ∧
      (johnsonGraph (Fin 6) 2).achromaticIndex ≤ 29 := by
  refine ⟨?_, ?_⟩
  · simpa using lowerBound_johnsonGraph_two_dvd_six (n := 6) (by decide) (by decide)
  · have hup := achromaticIndex_johnsonGraph_two_le_upperBoundU (n := 6) (by decide)
    rwa [upperBoundU_six] at hup

/-- Concrete bounds for `J(8, 2)`: `42 ≤ (johnsonGraph (Fin 8) 2).achromaticIndex ≤ 56`. -/
theorem achromaticIndex_johnsonGraph_fin_eight_two_bounds :
    (42 : ℕ∞) ≤ (johnsonGraph (Fin 8) 2).achromaticIndex ∧
      (johnsonGraph (Fin 8) 2).achromaticIndex ≤ 56 := by
  refine ⟨?_, ?_⟩
  · simpa using lowerBound_johnsonGraph_two_even (n := 8) (by decide) ⟨4, rfl⟩
  · have hup := achromaticIndex_johnsonGraph_two_le_upperBoundU (n := 8) (by decide)
    rwa [upperBoundU_eight] at hup

/-- Concrete bounds for `J(12, 2)`: `111 ≤ (johnsonGraph (Fin 12) 2).achromaticIndex ≤ 153`. -/
theorem achromaticIndex_johnsonGraph_fin_twelve_two_bounds :
    (111 : ℕ∞) ≤ (johnsonGraph (Fin 12) 2).achromaticIndex ∧
      (johnsonGraph (Fin 12) 2).achromaticIndex ≤ 153 := by
  refine ⟨?_, ?_⟩
  · simpa using lowerBound_johnsonGraph_two_dvd_six (n := 12) (by decide) (by decide)
  · have hup := achromaticIndex_johnsonGraph_two_le_upperBoundU (n := 12) (by decide)
    rwa [upperBoundU_twelve] at hup

end ConcreteBounds

end Papers.arxiv_2608_05056
