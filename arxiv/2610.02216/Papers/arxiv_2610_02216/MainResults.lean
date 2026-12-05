module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.Computation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Main Theorems: Exact Four-Point Compression, Rigidity, and Asymptotics

Assembles the main theorems of Enkai Zhang, *Exact diameter compression for four-point sumset
cardinalities* (`arXiv:2610.02216`), under standard Lean axioms:

* Exact universal four-point diameter formula,
  with the uniform branch `h ≥ 17` proved independently of finite certificates.
* The order-eleven separating example `{0, 7, 17, 80}` of cardinality `347` and diameter `80`
  versus the diameter-`79` realization of maximal cardinality `364`.
* Asymptotic quadratic law `\lim_{h \to \infty} \nu(h, 4) / h^2 = 1`.

## Main declarations

* `theorem_compression_ge_seventeen`: uniform exact compression `universalDiameter h 4 =
  rigidityDiam h` for `h ≥ 17`, proved directly from `theorem_uniform_upper` and
  `rigidityDiam_le_universalDiameter`.
* `theorem_compression`, `theorem_compression_le_ten`, `theorem_compression_ge_eleven`:
  exact formula for `universalDiameter h 4` for all `h ≥ 2`.
* `example_counterexample_eleven`: complete verification of the `h = 11` example
  `{0, 7, 17, 80}` (`|11A| = 347`, `normDiam ≥ 80` for every four-set of size `347`, while
  maximal size `364` is realized in `[0, 79]`).
* `cor_asymptotic`: `Filter.Tendsto (fun h : ℕ ↦ (universalDiameter h 4 : ℝ) / (h : ℝ) ^ 2)
  Filter.atTop (nhds 1)`.

## Source correspondence

* `main.tex`: `\label{thm:compression}`, `\label{cor:asymptotic}`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2610_02216

/-! ### Exact Compression Theorem -/

section ExactCompression

/-- Uniform branch of exact compression: for every `h ≥ 17`,
`universalDiameter h 4 = rigidityDiam h = (h - 3) * (h - 1)`, proved directly from the uniform
upper bound and defect-seventeen rigidity without finite certificates. -/
theorem theorem_compression_ge_seventeen {h : ℕ} (hh : 17 ≤ h) :
    universalDiameter h 4 = rigidityDiam h :=
  le_antisymm (theorem_uniform_upper hh) (rigidityDiam_le_universalDiameter (by omega))

/-- Exact compression theorem: for every integer
`h ≥ 2`, `universalDiameter h 4` equals `maxRulerDiam h = Nat.choose (h + 2) 2 + h % 2` when
`2 ≤ h ≤ 10` and `rigidityDiam h = (h - 3) * (h - 1)` when `h ≥ 11`. -/
theorem theorem_compression {h : ℕ} (hh : 2 ≤ h) :
    universalDiameter h 4 = if h ≤ 10 then maxRulerDiam h else rigidityDiam h := by
  by_cases h20 : h ≤ 20
  · exact theorem_finite hh h20
  · rw [ite_eq_right_iff.mpr (fun hp ↦ by omega)]
    exact theorem_compression_ge_seventeen (by omega)

/-- First branch of exact compression: for
`2 ≤ h ≤ 10`, `universalDiameter h 4 = Nat.choose (h + 2) 2 + h % 2`. -/
theorem theorem_compression_le_ten {h : ℕ} (hh : 2 ≤ h) (hh10 : h ≤ 10) :
    universalDiameter h 4 = Nat.choose (h + 2) 2 + h % 2 := by
  rw [theorem_compression hh, ite_eq_left_iff.mpr (fun hn ↦ (hn hh10).elim), maxRulerDiam_def]

/-- Second branch of exact compression: for
`h ≥ 11`, `universalDiameter h 4 = (h - 3) * (h - 1)`. -/
theorem theorem_compression_ge_eleven {h : ℕ} (hh11 : 11 ≤ h) :
    universalDiameter h 4 = (h - 3) * (h - 1) := by
  rw [theorem_compression (by omega), ite_eq_right_iff.mpr (fun hp ↦ by omega), rigidityDiam_def]

end ExactCompression

/-! ### Separating Example at Order Eleven -/

section CounterexampleEleven

private lemma card_eleven_ruler79 : (11 • fourSet 1 67 79).card = 364 := by
  have ha : 0 < 1 := by omega
  have hab : 1 < 67 := by omega
  have hbD : 67 < 79 := by omega
  have hgcd : Nat.gcd (Nat.gcd 1 67) 79 = 1 := by decide
  let u : Fin 4 → ℤ := ![-6, 5, 7, -6]
  let v : Fin 4 → ℤ := ![6, -7, 6, -5]
  have huL : u ∈ relLattice (fourVec 1 67 79) := by
    rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [u, fourVec_zero, fourVec_one, fourVec_two, fourVec_three]
  have hvL : v ∈ relLattice (fourVec 1 67 79) := by
    rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [v, fourVec_zero, fourVec_one, fourVec_two, fourVec_three]
  have hminor : (u 1 * v 2 - u 2 * v 1).natAbs = 79 := by decide
  have hdu : relDeg u = 12 := by
    rw [relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u]
  have hdv : relDeg v = 12 := by
    rw [relDeg_def, Fin.sum_univ_four]; simp [posPart_def, v]
  have hbasis := span_eq_relLattice_of_minor_eq ha hab hbD hgcd huL hvL hminor
  have hrank0 : activeRank 11 (fourVec 1 67 79) = 0 := by
    rw [activeRank_eq_zero_iff, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
    obtain ⟨⟨m, n⟩, hz_eq, _⟩ := hbasis z hzL
    obtain ⟨hm, hn⟩ := cramer_coeff_bound huL hvL hminor hz_eq
    rw [hdv] at hm
    rw [hdu] at hn
    have hm1 : m = -1 ∨ m = 0 ∨ m = 1 := by
      have : m.natAbs ≤ 1 := by nlinarith
      omega
    have hn1 : n = -1 ∨ n = 0 ∨ n = 1 := by
      have : n.natAbs ≤ 1 := by nlinarith
      omega
    rcases hm1 with rfl | rfl | rfl <;> rcases hn1 with rfl | rfl | rfl
    · have : relDeg z = 13 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u, v]
      omega
    · have : relDeg z = 12 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u]
      omega
    · have : relDeg z = 13 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u, v]
      omega
    · have : relDeg z = 12 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, v]
      omega
    · exact hz0 (by simp [hz_eq])
    · have : relDeg z = 12 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, v]
      omega
    · have : relDeg z = 13 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u, v]
      omega
    · have : relDeg z = 12 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u]
      omega
    · have : relDeg z = 13 := by rw [hz_eq, relDeg_def, Fin.sum_univ_four]; simp [posPart_def, u, v]
      omega
  have hcard := (rank_le_one_card ha hab hbD).1 hrank0
  have hm11 : multisetCount 11 = 364 := by decide
  exact hcard.trans hm11

/-- Order-eleven separating example: the set `A = {0, 7, 17, 80}`
has cardinality `4`, normalized diameter `80`, and `|11 • A| = 347`; every four-element integer set
with `11`-fold sumset size `347` has normalized diameter at least `80`; meanwhile the maximal
sumset size `multisetCount 11 = 364` is already attained inside `[0, 79]` by `{0, 1, 67, 79}`. -/
theorem example_counterexample_eleven :
    let A := fourSet 7 17 80
    A.card = 4 ∧ normDiam A = 80 ∧ (11 • A).card = 347 ∧
    (∀ B : Finset ℤ, B.card = 4 → (11 • B).card = 347 → 80 ≤ normDiam B) ∧
    multisetCount 11 = 364 ∧ maxRulerDiam 11 = 79 ∧
    364 ∈ intervalSumsetCardSpectrum 11 4 79 := by
  have huf : uniformFamily 11 = fourSet 7 17 80 := by
    rw [uniformFamily_def, rigidityDiam_def]
    simp
  have hm11 : multisetCount 11 = 364 := by decide
  have hmr11 : maxRulerDiam 11 = 79 := by decide
  have hrig11 : rigidityDiam 11 = 80 := by decide
  obtain ⟨hrig, _, hucard, hund, hunsmul⟩ := theorem_rigidity (by omega : 9 ≤ 11)
  rw [huf] at hucard hund hunsmul
  rw [hrig11] at hund
  rw [hm11] at hunsmul
  refine ⟨hucard, hund, hunsmul, ?_, hm11, hmr11, ?_⟩
  · intro B hB hBcard
    have hcases := hrig B hB (by rw [hm11]; exact hBcard)
    rw [hrig11] at hcases
    omega
  · refine mem_intervalSumsetCardSpectrum_iff.mpr
      ⟨fourSet 1 67 79, ?_, fourSet_card (by omega) (by omega) (by omega), card_eleven_ruler79⟩
    intro x hx
    rw [Finset.mem_Icc]
    rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega

end CounterexampleEleven

/-! ### Asymptotic Quadratic Law -/

section Asymptotics

/-- Asymptotic law: `\lim_{h \to \infty} \nu(h, 4) / h^2 = 1`. -/
theorem cor_asymptotic :
    Tendsto (fun h : ℕ ↦ (universalDiameter h 4 : ℝ) / (h : ℝ) ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun h : ℕ ↦ (1 : ℝ) - 4 / (h : ℝ) + 3 / (h : ℝ) * (1 / (h : ℝ)))
      atTop (𝓝 ((1 : ℝ) - 0 + 0 * 0)) := by
    refine (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))).add ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).mul
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hlim : (1 : ℝ) - 0 + 0 * 0 = 1 := by norm_num
  rw [hlim] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 11] with h hh
  have hpos : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnu : universalDiameter h 4 = (h - 3) * (h - 1) := theorem_compression_ge_eleven hh
  rw [hnu, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ h), Nat.cast_sub (by omega : 1 ≤ h)]
  push_cast
  field_simp [hpos]
  ring

end Asymptotics

end Papers.arxiv_2610_02216

end
