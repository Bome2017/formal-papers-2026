module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Ilias S. Kotsireas, Stephen
   London, Pádraig Ó Catháin, "Recent progress in the construction of Hadamard matrices",
   arXiv:2610.27175 (v1), https://arxiv.org/abs/2610.27175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2610_27175.BorderedConstructions
public import Papers.arxiv_2610_27175.ComplementarySequences
public import Papers.arxiv_2610_27175.GroupDevelopedAndGS
public import Papers.arxiv_2610_27175.HadamardDeterminant
public import Papers.arxiv_2610_27175.MultipliersAndSpectra
public import Papers.arxiv_2610_27175.PaleyConstruction
public import Papers.arxiv_2610_27175.RecursiveConstructions

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Open Orders `≤ 10,000`, Maximal Determinant Bounds, Spectral Criterion, and Open Problems

Formalization of Section 4 (`\label{tab:open}`, lines 838–881) and Section 5
(`\label{sec:problems}`, lines 884–1148) of `surveyV1_Oct2026.tex`
(`arXiv:2610.27175v1`), proved under standard Lean axioms:

1. **Table 5 (`\label{tab:open}`, lines 847–881) — The 95 open orders `n ≤ 10,000`**:
   explicit enumeration `tableFiveOpenOrders` grouped by `4p` (69), `4·3·p` (7), `4·5·p` (6),
   `4·7·p` (3), `4·9·p` (1), `4·11·p` (1), `4·13·p` (2), and `8p` (6), together with machine-checked
   proofs that there are `95` distinct orders, all `≤ 10,000`, all divisible by `4`, with minimum
   `2396 = 4 · 599`, and every prime factor `p ≡ 3 (mod 4)` (line 845).
2. **Maximal determinant problem (`\label{sec:problems}`, Section 5.2, lines 926–972)**:
   `barbaBound`, `ehlichWojtasBound`, integer-power improvements over Hadamard's bound
   (`barba_sq_le_hadamard_pow`, `ehlichWojtas_sq_le_hadamard_pow`), and Cohn's integrality locus
   `112 t^2 ± 28 t + 7` (`cohn_ehlich_locus_mod_four_and_seven`).
3. **Character-theoretic criterion for group-developed Hadamard matrices (Section 5.6, lines
   1094–1095)**: `isGroupDev_isHadamard_iff_normSq_charTransform` (`[f(y - x)]` is Hadamard iff
   `‖\hat{f}(χ)‖^2 = |G|` for every character `χ : AddChar G ℂ`).
4. **Formal `Prop` statements of all Section 5 open problems** and the
   implication `fourthRootButsonConjecture_implies_hadamardConjecture` (`\label{prob:fourth}`,
   line 1005).

## Main declarations

- `tableFivePrimes4p`, `tableFivePrimes12p`, `tableFivePrimes20p`, `tableFivePrimes28p`,
  `tableFivePrimes36p`, `tableFivePrimes44p`, `tableFivePrimes52p`, `tableFivePrimes8p`,
  `tableFiveAllPrimes`, `tableFiveOpenOrders`, `tableFiveOpenOrders_length`,
  `tableFiveOpenOrders_nodup`, `tableFiveOpenOrders_bounds`,
  `tableFiveAllPrimes_prime_and_mod_four`.
- `barbaBound`, `ehlichWojtasBound`, `barba_sq_le_hadamard_pow`,
  `ehlichWojtas_sq_le_hadamard_pow`, `cohn_ehlich_locus_mod_four_and_seven`.
- `isGroupDev_isHadamard_iff_normSq_charTransform`.
- `LegendrePairConjecture`, `qSquaredCompression`, `KotsireasLegendreUncompressionConjecture`,
  `TurynTypeConjecture`, `SkewHadamardConjecture`, `BarbaBoundAttainmentConjecture`,
  `FourthRootButsonConjecture`, `fourthRootButsonConjecture_implies_hadamardConjecture`,
  `SixthRootButsonConjecture`, `Modular128HadamardConjecture`, `Modular7HadamardConjecture`,
  `ArithmeticProgressionHadamardConjecture`, `BoundedExponentHadamardConjecture`,
  `RyserCirculantConjecture`, `IsSkewHadamardDiffSet`, `SkewHadamardDiffSetConjecture`,
  `IsCocyclicSignMatrix`, `CocyclicHadamardConjecture`.

## Source correspondence

`surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`):
- Table 5 `\label{tab:open}` (lines 845–881): `tableFiveOpenOrders`, `tableFiveOpenOrders_length`,
  `tableFiveOpenOrders_bounds`, `tableFiveAllPrimes_prime_and_mod_four`.
- Section 5.1 (`\label{prob:lp}`,
  lines 893–920): `LegendrePairConjecture`, `KotsireasLegendreUncompressionConjecture`,
  `TurynTypeConjecture`, `SkewHadamardConjecture`.
- Section 5.2 (`\label{prob:barba}`, lines 926–960): `barbaBound`, `ehlichWojtasBound`,
  `barba_sq_le_hadamard_pow`, `ehlichWojtas_sq_le_hadamard_pow`,
  `cohn_ehlich_locus_mod_four_and_seven`, `BarbaBoundAttainmentConjecture`.
- Section 5.3 (`\label{prob:fourth}`, lines 1003–1014):
  `FourthRootButsonConjecture`, `fourthRootButsonConjecture_implies_hadamardConjecture`,
  `SixthRootButsonConjecture`.
- Section 5.4 (`\label{prob:mod64}`, lines 1038–1046):
  `Modular128HadamardConjecture`, `Modular7HadamardConjecture`.
- Section 5.5 (`\label{prob:density}`, lines 1078–1087):
  `ArithmeticProgressionHadamardConjecture`, `BoundedExponentHadamardConjecture`.
- Section 5.6 (`\label{prob:skew-ds}`, lines 1094–1147):
  `isGroupDev_isHadamard_iff_normSq_charTransform`, `RyserCirculantConjecture`,
  `SkewHadamardDiffSetConjecture`, `CocyclicHadamardConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

/-! ### 1. Table 5: The 95 Open Orders `≤ 10,000` -/

section OpenOrdersTableFive

/-- The 69 primes `p` for which `n = 4p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes4p : List ℕ :=
  [599, 643, 719, 739, 751, 839, 859, 863, 907, 947,
   971, 1019, 1031, 1039, 1051, 1087, 1103, 1187, 1223, 1259,
   1283, 1291, 1319, 1327, 1367, 1423, 1427, 1439, 1451, 1471,
   1487, 1499, 1543, 1559, 1567, 1571, 1579, 1583, 1619, 1663,
   1667, 1699, 1747, 1783, 1787, 1831, 1847, 1871, 1879, 1907,
   1979, 1987, 2027, 2039, 2063, 2083, 2087, 2099, 2203, 2207,
   2251, 2287, 2339, 2347, 2371, 2383, 2399, 2423, 2459]

/-- The 7 primes `p` for which `n = 4 · 3 · p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes12p : List ℕ := [223, 419, 479, 491, 571, 631, 643]

/-- The 6 primes `p` for which `n = 4 · 5 · p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes20p : List ℕ := [191, 223, 359, 419, 443, 463]

/-- The 3 primes `p` for which `n = 4 · 7 · p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes28p : List ℕ := [167, 283, 347]

/-- The prime `p` for which `n = 4 · 9 · p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes36p : List ℕ := [191]

/-- The prime `p` for which `n = 4 · 11 · p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes44p : List ℕ := [179]

/-- The 2 primes `p` for which `n = 4 · 13 · p ≤ 10,000` are open in Table 5. -/
def tableFivePrimes52p : List ℕ := [167, 179]

/-- The 6 primes `p` for which `n = 8p ≤ 10,000` is open in Table 5. -/
def tableFivePrimes8p : List ℕ := [599, 719, 739, 839, 1031, 1087]

private def tableFivePrimes4p1 : List ℕ :=
  [599, 643, 719, 739, 751, 839, 859, 863, 907, 947,
   971, 1019, 1031, 1039, 1051, 1087, 1103, 1187]

private def tableFivePrimes4p2 : List ℕ :=
  [1223, 1259, 1283, 1291, 1319, 1327, 1367, 1423, 1427, 1439,
   1451, 1471, 1487, 1499, 1543, 1559, 1567]

private def tableFivePrimes4p3 : List ℕ :=
  [1571, 1579, 1583, 1619, 1663, 1667, 1699, 1747, 1783, 1787,
   1831, 1847, 1871, 1879, 1907, 1979, 1987]

private def tableFivePrimes4p4 : List ℕ :=
  [2027, 2039, 2063, 2083, 2087, 2099, 2203, 2207, 2251, 2287,
   2339, 2347, 2371, 2383, 2399, 2423, 2459]

private def tableFivePrimesRest : List ℕ :=
  tableFivePrimes12p ++ tableFivePrimes20p ++ tableFivePrimes28p ++
    tableFivePrimes36p ++ tableFivePrimes44p ++ tableFivePrimes52p ++ tableFivePrimes8p

private def tableFiveOrdersRest : List ℕ :=
  tableFivePrimes12p.map (12 * ·) ++
    tableFivePrimes20p.map (20 * ·) ++
    tableFivePrimes28p.map (28 * ·) ++
    tableFivePrimes36p.map (36 * ·) ++
    tableFivePrimes44p.map (44 * ·) ++
    tableFivePrimes52p.map (52 * ·) ++
    tableFivePrimes8p.map (8 * ·)

/-- All prime entries appearing across the eight rows of Table 5. -/
def tableFiveAllPrimes : List ℕ :=
  tableFivePrimes4p ++ tableFivePrimes12p ++ tableFivePrimes20p ++ tableFivePrimes28p ++
    tableFivePrimes36p ++ tableFivePrimes44p ++ tableFivePrimes52p ++ tableFivePrimes8p

/-- The complete list of 95 open Hadamard orders `n ≤ 10,000` in Table 5. -/
def tableFiveOpenOrders : List ℕ :=
  tableFivePrimes4p.map (4 * ·) ++
    tableFivePrimes12p.map (12 * ·) ++
    tableFivePrimes20p.map (20 * ·) ++
    tableFivePrimes28p.map (28 * ·) ++
    tableFivePrimes36p.map (36 * ·) ++
    tableFivePrimes44p.map (44 * ·) ++
    tableFivePrimes52p.map (52 * ·) ++
    tableFivePrimes8p.map (8 * ·)

/-- Table 5 lists `95` open orders (`69 + 7 + 6 + 3 + 1 + 1 + 2 + 6 = 95`). -/
theorem tableFiveOpenOrders_length : tableFiveOpenOrders.length = 95 := by decide

/-- All `95` open orders in Table 5 are pairwise distinct. -/
theorem tableFiveOpenOrders_nodup : tableFiveOpenOrders.Nodup := by
  have h1 : (tableFivePrimes4p1.map (4 * ·)).Nodup := by decide
  have h2 : (tableFivePrimes4p2.map (4 * ·)).Nodup := by decide
  have h3 : (tableFivePrimes4p3.map (4 * ·)).Nodup := by decide
  have h4 : (tableFivePrimes4p4.map (4 * ·)).Nodup := by decide
  have hr : tableFiveOrdersRest.Nodup := by decide
  have hb1 : ∀ n ∈ tableFivePrimes4p1.map (4 * ·), n < 4800 := by decide
  have hb2 : ∀ n ∈ tableFivePrimes4p2.map (4 * ·), 4800 < n ∧ n < 6275 := by decide
  have hb3 : ∀ n ∈ tableFivePrimes4p3.map (4 * ·), 6275 < n ∧ n < 8000 := by decide
  have hb4 : ∀ n ∈ tableFivePrimes4p4.map (4 * ·), 8000 < n := by decide
  have h4_nodup : (tableFivePrimes4p.map (4 * ·)).Nodup := by
    have heq : tableFivePrimes4p =
        tableFivePrimes4p1 ++ tableFivePrimes4p2 ++ tableFivePrimes4p3 ++ tableFivePrimes4p4 := rfl
    rw [heq, List.map_append, List.map_append, List.map_append]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
    · intro x hx y hy; have := hb1 x hx; have := hb2 y hy; omega
    · intro x hx y hy
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · have := hb1 x hx; have := hb3 y hy; omega
      · have := hb2 x hx; have := hb3 y hy; omega
    · intro x hx y hy
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · have := hb1 x hx; have := hb4 y hy; omega
      · have := hb2 x hx; have := hb4 y hy; omega
      · have := hb3 x hx; have := hb4 y hy; omega
  have hdisj : ∀ n ∈ tableFiveOrdersRest, n ∉ tableFivePrimes4p.map (4 * ·) := by
    have hr1 : ∀ n ∈ tableFiveOrdersRest, n ∉ tableFivePrimes4p1.map (4 * ·) := by decide
    have hr2 : ∀ n ∈ tableFiveOrdersRest, n ∉ tableFivePrimes4p2.map (4 * ·) := by decide
    have hr3 : ∀ n ∈ tableFiveOrdersRest, n ∉ tableFivePrimes4p3.map (4 * ·) := by decide
    have hr4 : ∀ n ∈ tableFiveOrdersRest, n ∉ tableFivePrimes4p4.map (4 * ·) := by decide
    have heq : tableFivePrimes4p =
        tableFivePrimes4p1 ++ tableFivePrimes4p2 ++ tableFivePrimes4p3 ++ tableFivePrimes4p4 := rfl
    rw [heq]
    intro n hn hm
    simp only [List.map_append, List.mem_append] at hm
    rcases hm with ((h | h) | h) | h
    · exact hr1 n hn h
    · exact hr2 n hn h
    · exact hr3 n hn h
    · exact hr4 n hn h
  have hsplit : tableFiveOpenOrders = tableFivePrimes4p.map (4 * ·) ++ tableFiveOrdersRest := by
    simp [tableFiveOpenOrders, tableFiveOrdersRest, List.append_assoc]
  rw [hsplit, List.nodup_append]
  exact ⟨h4_nodup, hr, fun x hx y hy hxy ↦ hdisj y hy (hxy ▸ hx)⟩

/-- Every open order in Table 5 satisfies `2396 ≤ n ≤ 10,000` and `4 ∣ n` (Section 4,
lines 838–845). -/
theorem tableFiveOpenOrders_bounds :
    ∀ n ∈ tableFiveOpenOrders, 2396 ≤ n ∧ n ≤ 10000 ∧ 4 ∣ n := by
  have h1 : ∀ n ∈ tableFivePrimes4p1.map (4 * ·), 2396 ≤ n ∧ n ≤ 10000 ∧ 4 ∣ n := by decide
  have h2 : ∀ n ∈ tableFivePrimes4p2.map (4 * ·), 2396 ≤ n ∧ n ≤ 10000 ∧ 4 ∣ n := by decide
  have h3 : ∀ n ∈ tableFivePrimes4p3.map (4 * ·), 2396 ≤ n ∧ n ≤ 10000 ∧ 4 ∣ n := by decide
  have h4 : ∀ n ∈ tableFivePrimes4p4.map (4 * ·), 2396 ≤ n ∧ n ≤ 10000 ∧ 4 ∣ n := by decide
  have hr : ∀ n ∈ tableFiveOrdersRest, 2396 ≤ n ∧ n ≤ 10000 ∧ 4 ∣ n := by decide
  have heq : tableFivePrimes4p =
      tableFivePrimes4p1 ++ tableFivePrimes4p2 ++ tableFivePrimes4p3 ++ tableFivePrimes4p4 := rfl
  have hsplit : tableFiveOpenOrders = tableFivePrimes4p.map (4 * ·) ++ tableFiveOrdersRest := by
    simp [tableFiveOpenOrders, tableFiveOrdersRest, List.append_assoc]
  rw [hsplit, heq]
  intro n hn
  simp only [List.map_append, List.mem_append] at hn
  rcases hn with (((h | h) | h) | h) | h
  · exact h1 n h
  · exact h2 n h
  · exact h3 n h
  · exact h4 n h
  · exact hr n h

private lemma prime_of_lt_2500 {p : ℕ} (h2 : 2 ≤ p) (hlt : p < 2500)
    (hdiv : ∀ m ∈ List.range 50, 2 ≤ m → ¬ m ∣ p) : Nat.Prime p := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hmsqrt ↦ hdiv m (List.mem_range.mpr ?_) hm2⟩
  have : Nat.sqrt p < 50 := Nat.sqrt_lt.mpr (by omega)
  omega

/-- Every prime entry `p` appearing in Table 5 is prime and satisfies `p ≡ 3 (mod 4)` (Section 4,
line 845). -/
theorem tableFiveAllPrimes_prime_and_mod_four :
    ∀ p ∈ tableFiveAllPrimes, Nat.Prime p ∧ p % 4 = 3 := by
  have h1 : ∀ p ∈ tableFivePrimes4p1,
      2 ≤ p ∧ p < 2500 ∧ (∀ m ∈ List.range 50, 2 ≤ m → ¬ m ∣ p) ∧ p % 4 = 3 := by decide
  have h2 : ∀ p ∈ tableFivePrimes4p2,
      2 ≤ p ∧ p < 2500 ∧ (∀ m ∈ List.range 50, 2 ≤ m → ¬ m ∣ p) ∧ p % 4 = 3 := by decide
  have h3 : ∀ p ∈ tableFivePrimes4p3,
      2 ≤ p ∧ p < 2500 ∧ (∀ m ∈ List.range 50, 2 ≤ m → ¬ m ∣ p) ∧ p % 4 = 3 := by decide
  have h4 : ∀ p ∈ tableFivePrimes4p4,
      2 ≤ p ∧ p < 2500 ∧ (∀ m ∈ List.range 50, 2 ≤ m → ¬ m ∣ p) ∧ p % 4 = 3 := by decide
  have hr : ∀ p ∈ tableFivePrimesRest,
      2 ≤ p ∧ p < 2500 ∧ (∀ m ∈ List.range 50, 2 ≤ m → ¬ m ∣ p) ∧ p % 4 = 3 := by decide
  have heq : tableFivePrimes4p =
      tableFivePrimes4p1 ++ tableFivePrimes4p2 ++ tableFivePrimes4p3 ++ tableFivePrimes4p4 := rfl
  have hsplit : tableFiveAllPrimes = tableFivePrimes4p ++ tableFivePrimesRest := by
    simp [tableFiveAllPrimes, tableFivePrimesRest, List.append_assoc]
  rw [hsplit, heq]
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with (((h | h) | h) | h) | h
  · obtain ⟨a, b, c, d⟩ := h1 p h; exact ⟨prime_of_lt_2500 a b c, d⟩
  · obtain ⟨a, b, c, d⟩ := h2 p h; exact ⟨prime_of_lt_2500 a b c, d⟩
  · obtain ⟨a, b, c, d⟩ := h3 p h; exact ⟨prime_of_lt_2500 a b c, d⟩
  · obtain ⟨a, b, c, d⟩ := h4 p h; exact ⟨prime_of_lt_2500 a b c, d⟩
  · obtain ⟨a, b, c, d⟩ := hr p h; exact ⟨prime_of_lt_2500 a b c, d⟩

end OpenOrdersTableFive

/-! ### 2. Maximal Determinant Bounds (`\label{sec:problems}`, Section 5.2) -/

section MaximalDeterminant

/-- **Barba's bound** `B_n = \sqrt{2n - 1} (n - 1)^{(n - 1)/2}` for odd `n` (Section 5.2,
line 931, citing `[Barba]`). -/
noncomputable def barbaBound (n : ℕ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) - 1) * ((n : ℝ) - 1) ^ (((n : ℝ) - 1) / 2)

/-- **Ehlich–Wojtas bound** `W_n = (2n - 2)(n - 2)^{(n - 2)/2}` for `n ≡ 2 (mod 4)` (Section 5.2,
line 934, citing `[Ehlich, Wojtas]`). -/
noncomputable def ehlichWojtasBound (n : ℕ) : ℝ :=
  (2 * (n : ℝ) - 2) * ((n : ℝ) - 2) ^ (((n : ℝ) - 2) / 2)

/-- Algebraic comparison `(2n - 1)(n - 1)^{n - 1} ≤ n^n` for `n ≥ 1` (with strict inequality for
`n ≥ 2`), showing that Barba's bound improves on Hadamard's bound `n^{n/2}`. -/
theorem barba_sq_le_hadamard_pow {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) * (n - 1) ^ (n - 1) ≤ n ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  have hbin : (m + 1) ^ (m + 1) = ∑ k ∈ Finset.range (m + 2), m ^ k * (m + 1).choose k := by
    simpa [one_pow, mul_one] using (add_pow m 1 (m + 1))
  cases m with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_eq_add_one] at hbin ⊢
    have hsub : ({k + 1, k + 2} : Finset ℕ) ⊆ Finset.range (k + 3) := by
      intro x hx; simp at hx ⊢; omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ (k + 1) ^ i * (k + 2).choose i) hsub (fun _ _ _ ↦ Nat.zero_le _)
    have hpair : ∑ i ∈ ({k + 1, k + 2} : Finset ℕ), (k + 1) ^ i * (k + 2).choose i =
        (k + 1) ^ (k + 1) * (k + 2) + (k + 1) ^ (k + 2) := by
      rw [Finset.sum_pair (by omega), Nat.choose_succ_self_right, Nat.choose_self, mul_one]
    rw [hpair, ← hbin] at hsum
    have hrew : (2 * (k + 1 + 1) - 1) * (k + 1) ^ (k + 1) =
        (k + 1) ^ (k + 1) * (k + 2) + (k + 1) ^ (k + 2) := by
      rw [pow_succ (k + 1) (k + 1)]
      have hsub2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
      rw [hsub2]; ring
    omega

/-- Algebraic comparison `(2n - 2)^2 (n - 2)^{n - 2} ≤ n^n` for `n ≥ 2`, showing that the
Ehlich–Wojtas bound improves on Hadamard's bound `n^{n/2}` when `n > 2` is even. -/
theorem ehlichWojtas_sq_le_hadamard_pow {n : ℕ} (hn : 2 ≤ n) :
    (2 * n - 2) ^ 2 * (n - 2) ^ (n - 2) ≤ n ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  cases k with
  | zero => decide
  | succ m =>
    have hbin : (m + 3) ^ (m + 3) =
        ∑ i ∈ Finset.range (m + 4), (m + 1) ^ i * 2 ^ (m + 3 - i) * (m + 3).choose i := by
      have h := add_pow (m + 1) 2 (m + 3)
      simpa [show m + 1 + 2 = m + 3 by omega] using h
    have hsub : ({m + 1, m + 2, m + 3} : Finset ℕ) ⊆ Finset.range (m + 4) := by
      intro x hx; simp at hx ⊢; omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ (m + 1) ^ i * 2 ^ (m + 3 - i) * (m + 3).choose i)
      hsub (fun _ _ _ ↦ Nat.zero_le _)
    have htriple : ∑ i ∈ ({m + 1, m + 2, m + 3} : Finset ℕ),
        (m + 1) ^ i * 2 ^ (m + 3 - i) * (m + 3).choose i =
        (m + 1) ^ (m + 1) * 4 * (m + 3).choose (m + 1) +
        (m + 1) ^ (m + 2) * 2 * (m + 3).choose (m + 2) +
        (m + 1) ^ (m + 3) := by
      rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
      simp only [show m + 3 - (m + 1) = 2 by omega, show m + 3 - (m + 2) = 1 by omega,
        Nat.sub_self, pow_zero, pow_one, Nat.choose_self, mul_one]
      ring
    have hc1 : (m + 3).choose (m + 1) = (m + 3) * (m + 2) / 2 := by
      rw [← Nat.choose_symm (by omega : m + 1 ≤ m + 3),
        show m + 3 - (m + 1) = 2 by omega, Nat.choose_two_right]
      simp only [show m + 3 - 1 = m + 2 by omega]
    have hc2 : (m + 3).choose (m + 2) = m + 3 := Nat.choose_succ_self_right (m + 2)
    rw [htriple, hc1, hc2, ← hbin] at hsum
    have h2div : 2 ∣ (m + 3) * (m + 2) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
      · exact ⟨(r + 2) * (2 * r + 3), by ring⟩
    have h4 : 4 * ((m + 3) * (m + 2) / 2) = 2 * ((m + 3) * (m + 2)) := by
      rcases h2div with ⟨q, hq⟩; rw [hq]; omega
    have hrew : (2 * (m + 3) - 2) ^ 2 * (m + 1) ^ (m + 1) =
        (2 * m + 4) ^ 2 * (m + 1) ^ (m + 1) := by
      have : 2 * (m + 3) - 2 = 2 * m + 4 := by omega
      rw [this]
    rw [hrew]
    have hpow2 : (m + 1) ^ (m + 2) = (m + 1) ^ (m + 1) * (m + 1) := pow_succ (m + 1) (m + 1)
    have hpow3 : (m + 1) ^ (m + 3) = (m + 1) ^ (m + 1) * (m + 1) ^ 2 := by
      rw [show m + 3 = (m + 1) + 2 by omega, pow_add]
    rw [hpow2, hpow3] at hsum
    have hquad : (2 * m + 4) ^ 2 * (m + 1) ^ (m + 1) ≤
        (m + 1) ^ (m + 1) * 4 * ((m + 3) * (m + 2) / 2) +
        (m + 1) ^ (m + 1) * (m + 1) * 2 * (m + 3) +
        (m + 1) ^ (m + 1) * (m + 1) ^ 2 := by
      calc (2 * m + 4) ^ 2 * (m + 1) ^ (m + 1)
          ≤ (2 * ((m + 3) * (m + 2)) + (m + 1) * 2 * (m + 3) + (m + 1) ^ 2) *
              (m + 1) ^ (m + 1) := by
            gcongr; nlinarith
        _ = (4 * ((m + 3) * (m + 2) / 2) + (m + 1) * 2 * (m + 3) + (m + 1) ^ 2) *
              (m + 1) ^ (m + 1) := by rw [← h4]
        _ = (m + 1) ^ (m + 1) * 4 * ((m + 3) * (m + 2) / 2) +
              (m + 1) ^ (m + 1) * (m + 1) * 2 * (m + 3) +
              (m + 1) ^ (m + 1) * (m + 1) ^ 2 := by ring
    exact hquad.trans hsum

/-- Cohn's integrality locus `112 t^2 ± 28 t + 7` for Ehlich's bound (`[Cohn2000]`, Section 5.2,
line 938) satisfies `n ≡ 3 (mod 4)` and `7 ∣ n` for every `t : ℤ`. -/
theorem cohn_ehlich_locus_mod_four_and_seven (t : ℤ) :
    ((112 * t ^ 2 + 28 * t + 7) % 4 = 3 ∧ 7 ∣ (112 * t ^ 2 + 28 * t + 7)) ∧
    ((112 * t ^ 2 - 28 * t + 7) % 4 = 3 ∧ 7 ∣ (112 * t ^ 2 - 28 * t + 7)) := by
  refine ⟨⟨?_, ⟨16 * t ^ 2 + 4 * t + 1, by ring⟩⟩,
    ⟨?_, ⟨16 * t ^ 2 - 4 * t + 1, by ring⟩⟩⟩
  · have : 112 * t ^ 2 + 28 * t + 7 = 4 * (28 * t ^ 2 + 7 * t + 1) + 3 := by ring
    omega
  · have : 112 * t ^ 2 - 28 * t + 7 = 4 * (28 * t ^ 2 - 7 * t + 1) + 3 := by ring
    omega

end MaximalDeterminant

/-! ### 3. Character Criterion for Group-Developed Hadamard Matrices (Section 5.6) -/

section GroupDevCharacter

/-- **Character criterion for group-developed Hadamard matrices** (Section 5.6, lines 1094–1095):
for a finite abelian group `G` and `f : G → {±1}`, the group-developed matrix
`[f(y - x)]_{x,y ∈ G}` is a Hadamard matrix if and only if `‖\hat{f}(χ)‖^2 = |G|` for every
additive character `χ : AddChar G ℂ`. -/
theorem isGroupDev_isHadamard_iff_normSq_charTransform {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {f : G → ℤ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (groupDevMatrix f).IsHadamard ↔
      ∀ χ : AddChar G ℂ, ‖charTransform f χ‖ ^ 2 = (Fintype.card G : ℝ) := by
  classical
  have hpaf0 : paf f 0 = Fintype.card G := by
    rw [paf_zero]
    have h1 : ∀ x : G, f x * f x = 1 := fun x ↦ by rcases hf x with h | h <;> simp [h]
    simp [h1]
  have hgram_iff : (groupDevMatrix f).IsHadamard ↔ ∀ d : G, d ≠ 0 → paf f d = 0 := by
    rw [isHadamard_int_iff]
    refine ⟨fun ⟨_, hmul⟩ d hd ↦ ?_, fun hpaf ↦ ⟨fun x y ↦ hf (y - x), ?_⟩⟩
    · have h0 := congrFun (congrFun hmul d) (0 : G)
      simpa [groupDevMatrix_mul_transpose_apply, hd] using h0
    · ext x y
      simp only [groupDevMatrix_mul_transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hxy : x = y
      · subst hxy; simp [hpaf0]
      · simp [hxy, hpaf (x - y) (sub_ne_zero.mpr hxy)]
  rw [hgram_iff]
  refine ⟨fun hpaf χ ↦ ?_, fun hspec d hd ↦ ?_⟩
  · have hc : ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card G : ℝ) : ℂ) := by
      rw [normSq_charTransform_eq_sum_paf,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G)), hpaf0]
      have herase : ∑ d ∈ Finset.univ.erase (0 : G), ((paf f d : ℤ) : ℂ) * χ d = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by simp [hpaf d (Finset.ne_of_mem_erase hd)]
      simp [herase]
    exact Complex.ofReal_injective hc
  · have horth : ∀ d₁ d₂ : G,
        ∑ χ : AddChar G ℂ, χ d₁ * starRingEnd ℂ (χ d₂) =
          if d₁ = d₂ then (Fintype.card G : ℂ) else 0 := by
      intro d₁ d₂
      have hor := AddChar.sum_char_star_mul_eq_ite (x := d₂) (y := d₁)
      have hswap : ∑ χ : AddChar G ℂ, χ d₁ * starRingEnd ℂ (χ d₂) =
          ∑ χ : AddChar G ℂ, star (χ d₂) * χ d₁ :=
        Finset.sum_congr rfl fun χ _ ↦ mul_comm _ _
      rw [hswap, hor]
      by_cases heq : d₁ = d₂
      · subst heq; simp
      · simp [heq, Ne.symm heq]
    have hsum : ∑ χ : AddChar G ℂ, ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (χ d) =
        ((Fintype.card G : ℝ) : ℂ) * ∑ χ : AddChar G ℂ, starRingEnd ℂ (χ d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ by rw [hspec χ]
    have hcard_pos : (Fintype.card G : ℂ) ≠ 0 := by
      have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
      exact_mod_cast this.ne'
    have hzero_rhs : ∑ χ : AddChar G ℂ, starRingEnd ℂ (χ d) = 0 := by
      have hor := horth 0 d
      simp only [AddChar.map_zero_eq_one, one_mul, Ne.symm hd, ↓reduceIte] at hor
      exact hor
    have hlhs : ∑ χ : AddChar G ℂ, ((‖charTransform f χ‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (χ d) =
        ((Fintype.card G : ℝ) : ℂ) * ((paf f d : ℤ) : ℂ) := by
      simp_rw [normSq_charTransform_eq_sum_paf, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ e : G,
          ∑ χ : AddChar G ℂ, ((paf f e : ℤ) : ℂ) * χ e * starRingEnd ℂ (χ d) =
            if e = d then ((Fintype.card G : ℝ) : ℂ) * ((paf f d : ℤ) : ℂ) else 0 := by
        intro e
        have hassoc : ∑ χ : AddChar G ℂ, ((paf f e : ℤ) : ℂ) * χ e * starRingEnd ℂ (χ d) =
            ((paf f e : ℤ) : ℂ) * ∑ χ : AddChar G ℂ, χ e * starRingEnd ℂ (χ d) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ by ring
        rw [hassoc, horth e d]
        split_ifs with he
        · subst he; simp [mul_comm]
        · simp
      simp_rw [hinner]
      simp
    rw [hlhs, hzero_rhs, mul_zero] at hsum
    simp only [Complex.ofReal_natCast] at hsum
    rw [← mul_zero (Fintype.card G : ℂ)] at hsum
    have hcast : ((paf f d : ℤ) : ℂ) = 0 := mul_left_cancel₀ hcard_pos hsum
    exact Int.cast_eq_zero.mp hcast

end GroupDevCharacter

/-! ### 4. Formal Statements of Open Problems -/

section OpenConjectures

/-- **Problem 1** (`\label{prob:lp}`, line 893): does a Legendre pair exist at every odd
length `ℓ ≥ 1`? -/
def LegendrePairConjecture : Prop :=
  ∀ ℓ : ℕ, Odd ℓ → ∃ a b : Fin ℓ → ℤ, IsLegendrePair ℓ a b

/-- The **`q^2`-compression** of a sequence `a : Fin (p * q ^ 2) → ℤ` to length `p`
(`\label{prob:lp-pq2}`, lines 902–904): `(C a)_j = ∑_{i=0}^{q^2 - 1} a_{j + i p}`. -/
def qSquaredCompression (p q : ℕ) [NeZero p] (a : Fin (p * q ^ 2) → ℤ) : Fin p → ℤ :=
  fun j ↦ ∑ i : Fin (q ^ 2), a ⟨(j.1 + i.1 * p) % (p * q ^ 2),
    Nat.mod_lt _ (Nat.mul_pos (NeZero.pos p) (Nat.pow_pos (by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact absurd i.isLt (by simp)
      · exact hq)))⟩

/-- **Problem 2** (`\label{prob:lp-pq2}`, Kotsireas 2019, lines 897–905): for odd primes `p, q`,
do the sequences `A_{(p,q)} = [1, q (1/p), ..., q ((p-1)/p)]` and
`B_{(p,q)} = [1, -q (1/p), ..., -q ((p-1)/p)]` always uncompress to a Legendre pair of length
`p q^2`? -/
def KotsireasLegendreUncompressionConjecture : Prop :=
  ∀ (p q : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime q)], Odd p → Odd q →
    ∃ a b : Fin (p * q ^ 2) → ℤ,
      IsLegendrePair (p * q ^ 2) a b ∧
      qSquaredCompression p q a =
        (fun j : Fin p ↦ (q : ℤ) * legendreSeq p j - if j.1 = 0 then (q : ℤ) - 1 else 0) ∧
      qSquaredCompression p q b =
        (fun j : Fin p ↦ -(q : ℤ) * legendreSeq p j + if j.1 = 0 then (q : ℤ) + 1 else 0)

/-- **Problem 3** (`\label{prob:tt}`, lines 908–911): does `TT(n)` exist for every even `n ≥ 2`? -/
def TurynTypeConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n →
    ∃ (A B C : Fin n → ℤ) (D : Fin (n - 1) → ℤ), IsTurynTypeSequences n A B C D

/-- **Problem 4** (`\label{prob:skew}`, Seberry's conjecture, lines 918–920): does a skew Hadamard
matrix exist at every order `4k` (`k ≥ 1`)? -/
def SkewHadamardConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsSkewHadamard H

/-- **Problem 5** (`\label{prob:barba}`, lines 955–960): is Barba's bound attained at every odd
`n ≥ 1` for which `2n - 1` is a square? -/
def BarbaBoundAttainmentConjecture : Prop :=
  ∀ n : ℕ, Odd n → IsSquare (2 * n - 1) →
    ∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      |(M.map (Int.cast : ℤ → ℝ)).det| = barbaBound n

/-- **Problem 8** (`\label{prob:fourth}`, Seberry's conjecture, lines 1003–1006): does a
Butson Hadamard matrix `BH(2k, 4)` exist at every even order `2k` (`k ≥ 1`)? -/
def FourthRootButsonConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ H : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ, IsButsonHadamard 4 H

/-- **Seberry's implication** (Section 5.3, lines 1005–1006): `FourthRootButsonConjecture`
implies `HadamardConjecture` via Turyn's `BH(2k, 4) → H(4k)` construction. -/
theorem fourthRootButsonConjecture_implies_hadamardConjecture
    (h4 : FourthRootButsonConjecture) : HadamardConjecture := by
  intro k hk
  obtain ⟨H, hH⟩ := h4 k hk
  have hreal := isHadamard_bh4ToRealMatrix hH
  have hcard : Fintype.card (Fin (2 * k) ⊕ Fin (2 * k)) = 4 * k := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : Fin (4 * k) ≃ Fin (2 * k) ⊕ Fin (2 * k) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(bh4ToRealMatrix H).submatrix e e, ?_⟩
  rw [isHadamard_int_iff] at hreal ⊢
  refine ⟨fun i j ↦ hreal.1 (e i) (e j), ?_⟩
  ext i j
  have hij := congrFun (congrFun hreal.2 (e i)) (e j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard] at hij ⊢
  rw [Equiv.sum_comp e (fun x ↦ bh4ToRealMatrix H (e i) x * bh4ToRealMatrix H (e j) x), hij]
  simp [e.injective.eq_iff]

/-- **Problem 9** (`\label{prob:sixth}`, Szőllősi's conjecture, lines 1009–1014): does a Butson
Hadamard matrix `BH(2p, 6)` exist for every prime `p`? -/
def SixthRootButsonConjecture : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ H : Matrix (Fin (2 * p)) (Fin (2 * p)) ℂ, IsButsonHadamard 6 H

/-- **Problem 10** (`\label{prob:mod64}`, lines 1038–1041): does a `128`-modular Hadamard matrix
exist at every order `4k` (`k ≥ 1`)? -/
def Modular128HadamardConjecture : Prop :=
  MModularHadamardConjecture 128

/-- **Problem 11** (`\label{prob:mod7}`, lines 1043–1046): does a `7`-modular Hadamard matrix
exist at every order `4k` (`k ≥ 1`)? -/
def Modular7HadamardConjecture : Prop :=
  MModularHadamardConjecture 7

/-- **Problem 12** (`\label{prob:density}`, lines 1078–1082): is there an infinite arithmetic
progression `{a + b k : k ≥ 0}` (`b ≥ 1`) such that a Hadamard matrix of order `4(a + b k)`
exists for every `k`? -/
def ArithmeticProgressionHadamardConjecture : Prop :=
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ k : ℕ, ∃ H : Matrix (Fin (4 * (a + b * k))) (Fin (4 * (a + b * k))) ℤ, H.IsHadamard

/-- **Problem 13** (`\label{prob:asymptotics}`, lines 1084–1087): is there an absolute constant
`c` such that a Hadamard matrix of order `2^t q` exists for every odd `q ≥ 1` and every `t ≥ c`? -/
def BoundedExponentHadamardConjecture : Prop :=
  ∃ c : ℕ, ∀ q t : ℕ, Odd q → c ≤ t →
    ∃ H : Matrix (Fin (2 ^ t * q)) (Fin (2 ^ t * q)) ℤ, H.IsHadamard

/-- **Ryser's circulant Hadamard conjecture** (`[Ryser]`, Section 5.6, lines 1111–1112): there is
no circulant Hadamard matrix of order `n > 4`. -/
def RyserCirculantConjecture : Prop :=
  ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ), 4 < n → IsCirculant H → ¬ H.IsHadamard

/-- A **skew Hadamard difference set** `D` in an additive group `G` (Section 5.6, lines
1118–1119): `G` is the disjoint union of `D`, `-D`, and `{0}` (with `|D| = (|G| - 1)/2` and
constant nonzero difference multiplicity). -/
def IsSkewHadamardDiffSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) : Prop :=
  (0 : G) ∉ D ∧
    (∀ x ∈ D, -x ∉ D) ∧
    (∀ x : G, x ≠ 0 → x ∈ D ∨ -x ∈ D) ∧
    ∃ lam : ℕ, ∀ d : G, d ≠ 0 → ((D ×ˢ D).filter fun p : G × G ↦ p.1 - p.2 = d).card = lam

/-- **Problem 14** (`\label{prob:skew-ds}`, lines 1123–1127): if a finite abelian group `G`
contains a skew Hadamard difference set, must `G` be elementary abelian (`∀ x : G, 2 • x = 0`)? -/
def SkewHadamardDiffSetConjecture : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G),
    IsSkewHadamardDiffSet D → ∀ x : G, (2 : ℕ) • x = 0

/-- A `{±1}`-valued `2`-cocycle `ψ : G × G → ℤ` over a group `G` (`[HoradamHadamard]`,
Section 5.6, lines 1138–1140). -/
def IsCocyclicSignMatrix {G : Type*} [MulOneClass G] (H : Matrix G G ℤ) : Prop :=
  ∃ ψ : G → G → ℤ,
    (∀ g h, ψ g h = 1 ∨ ψ g h = -1) ∧
    (∀ g h k, ψ g h * ψ (g * h) k = ψ g (h * k) * ψ h k) ∧
    H = Matrix.of ψ

/-- **Problem 16** (`\label{prob:cocyclic}`, de Launey–Horadam conjecture, lines 1144–1147):
does a cocyclic Hadamard matrix exist at every order `4k` (`k ≥ 1`)? -/
def CocyclicHadamardConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G) (H : Matrix G G ℤ),
      Fintype.card G = 4 * k ∧ IsCocyclicSignMatrix H ∧ H.IsHadamard

end OpenConjectures

end Papers.arxiv_2610_27175
