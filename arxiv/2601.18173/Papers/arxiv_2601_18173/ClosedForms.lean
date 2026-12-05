module

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2601_18173.DegreeFour
public import Papers.arxiv_2601_18173.DegreeOne
public import Papers.arxiv_2601_18173.HorizontalEdges

/-!
# Global Degree Totals, Closed Forms, Uniform Expectations, and `312` Transfer

Formalization of Sections 5 and 8, Remark 8.2, and the full Corollary `\ref{cor:312}` transfer
from N. B. Huamaní, *Vertex degrees in grid graphs associated with 213-avoiding permutations*
(`arXiv:2601.18173v1`, `CC0 1.0`): global vertex totals `V_n`, degree-sum totals `\Sigma_n`, the
linear system closing `(Q_1, Q_2, Q_3, Q_4)`, closed-form expressions for `Q_1(n), \dots, Q_4(n)`
in terms of central binomial coefficients and powers of `4`, concrete small-`n` benchmarks, uniform
expectations on `\mathrm{Av}_n(213)` using `MeasureTheory.Measure.uniformOfFinset`, and the
verbatim reversal transfer to `\mathrm{Av}_n(312)`.

## Main declarations

- `totalVertCount`, `totalVertCount_def`, `totalVertCount_zero`, `totalVertCount_eq_mul_catalan`,
  `totalVertCount_eq_rat`, `totalVertCount_eq`: global vertex count
  `V_n = (n / 2) * \binom{2n}{n}`.
- `totalDegSum`, `totalDegSum_def`, `totalDegSum_zero`, `totalDegSum_one`, `totalDegSum_eq_nat`,
  `totalDegSum_eq_rat`: global degree sum
  `\Sigma_n = 2 n^2 / (n + 1) \binom{2n}{n} - 2 \cdot 4^{n - 1}`.
- `sum_totalDegCount_eq_totalVertCount`, `sum_mul_totalDegCount_eq_totalDegSum`: global linear
  relations closing the degree totals for `2 ≤ n`.
- `totalDegCount_four_eq_rat`, `totalDegCount_three_eq_rat`, `totalDegCount_two_eq_rat`,
  `totalDegCount_all_eq_rat`: closed forms for `Q_1(n), Q_2(n), Q_3(n), Q_4(n)` when `2 ≤ n`,
  together with small-`n` benchmarks (`n = 2, 3, 4`).
- `UniformAv213.instMeasurableSpacePerm`, `UniformAv213.instDiscreteMeasurableSpacePerm`,
  `uniformAv213Measure`, `uniformAv213Measure_def`, `isProbabilityMeasure_uniformAv213`,
  `integral_uniformAv213`, `expectation_degCount_uniformAv213`,
  `expectation_horizEdges_uniformAv213`: uniform probability measure on `\mathrm{Av}_n(213)` and
  expected degree/edge formulas.
- `sum_avoidsFinset_perm312_degCount`, `sum_avoidsFinset_perm312_card_gridVertexFinset`,
  `sum_avoidsFinset_perm312_sum_degrees`, `sum_avoidsFinset_perm312_horizEdges_eq_rat`,
  `sum_avoidsFinset_perm312_horizEdges_eq`, `sum_avoidsFinset_perm312_all_eq_rat`,
  `uniformAv312Measure`, `uniformAv312Measure_def`, `isProbabilityMeasure_uniformAv312`,
  `integral_uniformAv312`, `expectation_degCount_uniformAv312`,
  `expectation_horizEdges_uniformAv312`: full reversal transfer of all closed-form degree,
  vertex, edge, and uniform-expectation statistics to `\mathrm{Av}_n(312)`.

## Source correspondence

Sections 5 and 8, Remark 8.2, and Corollary `\ref{cor:312}` of
`sample-dmtcs-episciences.tex`:
- Section 5: `totalVertCount`, `totalVertCount_eq_mul_catalan`,
  `totalVertCount_eq_rat`, `totalVertCount_eq`, `totalDegSum`, `totalDegSum_eq_nat`,
  `totalDegSum_eq_rat`, `sum_totalDegCount_eq_totalVertCount`,
  `sum_mul_totalDegCount_eq_totalDegSum`.
- Section 8: `totalDegCount_four_eq_rat`,
  `totalDegCount_three_eq_rat`, `totalDegCount_two_eq_rat`, `totalDegCount_all_eq_rat`, and
  concrete benchmarks `totalDegCount_two_two`, `totalDegCount_three_two`,
  `totalDegCount_two_three`, `totalDegCount_three_three`, `totalDegCount_one_four`,
  `totalDegCount_two_four`, `totalDegCount_three_four`, `totalDegCount_four_four`.
- Remark 8.2 (uniform expectation on `\mathrm{Av}_n(213)`): `uniformAv213Measure`,
  `isProbabilityMeasure_uniformAv213`, `integral_uniformAv213`,
  `expectation_degCount_uniformAv213`, `expectation_horizEdges_uniformAv213`.
- Corollary `\ref{cor:312}`: `sum_avoidsFinset_perm312_degCount`,
  `sum_avoidsFinset_perm312_card_gridVertexFinset`,
  `sum_avoidsFinset_perm312_sum_degrees`, `sum_avoidsFinset_perm312_horizEdges_eq_rat`,
  `sum_avoidsFinset_perm312_horizEdges_eq`, `sum_avoidsFinset_perm312_all_eq_rat`,
  `uniformAv312Measure`, `isProbabilityMeasure_uniformAv312`, `integral_uniformAv312`,
  `expectation_degCount_uniformAv312`, `expectation_horizEdges_uniformAv312`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_18173

open Equiv (Perm)
open Equiv.Perm

section GlobalTotals

/-- Total number `V_n` of vertices across the grid graphs of all `213`-avoiding permutations of
length `n`. -/
def totalVertCount (n : ℕ) : ℕ :=
  ∑ π ∈ avoidsFinset n PatternPerm.perm213, (gridVertexFinset π).card

/-- Definitional unfolding of `Papers.arxiv_2601_18173.totalVertCount`. -/
theorem totalVertCount_def (n : ℕ) :
    totalVertCount n = ∑ π ∈ avoidsFinset n PatternPerm.perm213, (gridVertexFinset π).card := rfl

/-- For `n = 0`, the total vertex count `V_0` is `0`. -/
@[simp, grind =] theorem totalVertCount_zero : totalVertCount 0 = 0 := by
  simp [totalVertCount_def, card_gridVertexFinset]

/-- Expression for `Papers.arxiv_2601_18173.totalVertCount` in terms of `catalan n`:
`V_n = catalan n * (n * (n + 1) / 2)`. -/
theorem totalVertCount_eq_mul_catalan (n : ℕ) :
    totalVertCount n = catalan n * (n * (n + 1) / 2) := by
  rw [totalVertCount_def]
  simp_rw [card_gridVertexFinset_eq_mul_div, Finset.sum_const, smul_eq_mul,
    card_avoidsFinset_perm213]

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Rational central-binomial formula `V_n = (n / 2) * \binom{2n}{n}` for `n ≥ 1`. -/
theorem totalVertCount_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (totalVertCount n : ℚ) = (n : ℚ) / 2 * n.centralBinom := by
  cases n with
  | zero => omega
  | succ m =>
    rw [totalVertCount_eq_mul_catalan]
    have hd := congrArg (Nat.cast (R := ℚ)) (Nat.mul_div_cancel' (two_dvd_mul_succ (m + 1)))
    have hcat : ((m + 1 : ℚ) + 1) * (catalan (m + 1) : ℚ) = ((m + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1)
    push_cast at hd ⊢
    linear_combination (catalan (m + 1) : ℚ) / 2 * hd + ((m : ℚ) + 1) / 2 * hcat

/-- Natural-number closed form `V_n = n * \binom{2n}{n} / 2` for `n ≥ 1`. -/
theorem totalVertCount_eq {n : ℕ} (hn : 1 ≤ n) :
    totalVertCount n = n * n.centralBinom / 2 := by
  obtain ⟨k, hk⟩ := two_dvd_mul_centralBinom hn
  have hdiv : n * n.centralBinom / 2 = k := by
    rw [hk, Nat.mul_div_right _ Nat.zero_lt_two]
  have hrat := totalVertCount_eq_rat hn
  have hk_rat : (n : ℚ) / 2 * (n.centralBinom : ℚ) = (k : ℚ) := by
    have hk' : (n : ℚ) * (n.centralBinom : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
    linear_combination hk' / 2
  rw [hk_rat] at hrat
  rw [hdiv]
  exact Nat.cast_injective hrat

/-- Total sum `\Sigma_n` of vertex degrees over the grid graphs of all `213`-avoiding permutations
of length `n`. -/
def totalDegSum (n : ℕ) : ℕ :=
  ∑ π ∈ avoidsFinset n PatternPerm.perm213, ∑ v : gridVertexFinset π, (gridGraph π).degree v

/-- Definitional unfolding of `Papers.arxiv_2601_18173.totalDegSum`. -/
theorem totalDegSum_def (n : ℕ) :
    totalDegSum n =
      ∑ π ∈ avoidsFinset n PatternPerm.perm213, ∑ v : gridVertexFinset π, (gridGraph π).degree v :=
  rfl

/-- For `n = 0`, the total degree sum `\Sigma_0` is `0`. -/
@[simp, grind =] theorem totalDegSum_zero : totalDegSum 0 = 0 := by
  simp [totalDegSum_def]

/-- For `n = 1`, the total degree sum `\Sigma_1` is `0`. -/
@[simp, grind =] theorem totalDegSum_one : totalDegSum 1 = 0 := by
  rw [totalDegSum_def]
  exact Finset.sum_eq_zero fun π _ ↦ by rw [sum_degrees_gridGraph]; simp

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

/-- Natural-number identity `\Sigma_n = |\mathrm{Av}_n(213)| \cdot n (n - 1) + 2 H_n`. -/
theorem totalDegSum_eq_nat (n : ℕ) :
    totalDegSum n = catalan n * (n * (n - 1)) + 2 * totalHorizEdges n := by
  rw [totalDegSum_def, totalHorizEdges_def]
  simp_rw [sum_degrees_gridGraph, mul_add, two_mul_choose_two, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, card_avoidsFinset_perm213, ← Finset.mul_sum]

/-- Rational closed form `\Sigma_n = 2 n^2 / (n + 1) \cdot \binom{2n}{n} - 2 \cdot 4^{n - 1}` for
`n ≥ 1`. -/
theorem totalDegSum_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    (totalDegSum n : ℚ) =
      2 * (n : ℚ) ^ 2 / ((n : ℚ) + 1) * n.centralBinom - 2 * 4 ^ (n - 1) := by
  rw [totalDegSum_eq_nat]
  have hcat : ((n : ℚ) + 1) * (catalan n : ℚ) = (n.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hH := totalHorizEdges_eq_rat hn
  have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
  push_cast
  rw [hsub, hH]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [← hcat]
  field_simp
  ring

/-- Global vertex-count identity closing the degree totals for `n ≥ 2`:
`Q_1(n) + Q_2(n) + Q_3(n) + Q_4(n) = V_n`. -/
theorem sum_totalDegCount_eq_totalVertCount {n : ℕ} (hn : 2 ≤ n) :
    totalDegCount 1 n + totalDegCount 2 n + totalDegCount 3 n + totalDegCount 4 n =
      totalVertCount n := by
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hsum : ∀ π : Perm (Fin n),
      degCount 1 π + degCount 2 π + degCount 3 π + degCount 4 π = (gridVertexFinset π).card := by
    intro π
    have h := sum_degCount_eq_card hn π
    rw [hIcc] at h
    simpa [Finset.sum_insert, add_assoc] using h
  rw [totalVertCount_def, totalDegCount_def, totalDegCount_def, totalDegCount_def,
    totalDegCount_def]
  simp_rw [← hsum, Finset.sum_add_distrib]

/-- Global degree-sum identity closing the degree totals for `n ≥ 2`:
`Q_1(n) + 2 Q_2(n) + 3 Q_3(n) + 4 Q_4(n) = \Sigma_n`. -/
theorem sum_mul_totalDegCount_eq_totalDegSum {n : ℕ} (hn : 2 ≤ n) :
    totalDegCount 1 n + 2 * totalDegCount 2 n + 3 * totalDegCount 3 n + 4 * totalDegCount 4 n =
      totalDegSum n := by
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hsum : ∀ π : Perm (Fin n),
      degCount 1 π + 2 * degCount 2 π + 3 * degCount 3 π + 4 * degCount 4 π =
        ∑ v : gridVertexFinset π, (gridGraph π).degree v := by
    intro π
    have h := sum_mul_degCount_eq_sum_degrees hn π
    rw [hIcc] at h
    simpa [Finset.sum_insert, add_assoc] using h
  rw [totalDegSum_def, totalDegCount_def, totalDegCount_def, totalDegCount_def,
    totalDegCount_def]
  simp_rw [← hsum, Finset.sum_add_distrib, ← Finset.mul_sum]

end GlobalTotals

section ClosedForms

/-- Closed-form expression for `Q_4(n)` when `n ≥ 2`. -/
theorem totalDegCount_four_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 4 n : ℚ) =
      (4 * (n : ℚ) ^ 3 - 7 * (n : ℚ) ^ 2 + 29 * (n : ℚ) - 20) /
          (4 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) * (n.centralBinom : ℚ) -
        7 * (4 : ℚ) ^ (n - 2) := by
  rw [totalDegCount_def]
  exact sum_degCount_four_eq_rat hn

private lemma four_pow_div_relations {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℚ) ^ (n - 1) = (4 : ℚ) ^ n / 4 ∧ (4 : ℚ) ^ (n - 2) = (4 : ℚ) ^ n / 16 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, pow_add, pow_add]
  norm_num
  ring

/-- Closed-form expression for `Q_3(n)` when `n ≥ 2`:
`Q_3(n) = ((8 n^2 - 96 n + 88) \binom{2n}{n} + (6 n^2 + 3 n - 3) 4^n) / (8 (n + 1) (2n - 1))`. -/
theorem totalDegCount_three_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 3 n : ℚ) =
      ((8 * (n : ℚ) ^ 2 - 96 * (n : ℚ) + 88) * (n.centralBinom : ℚ) +
          (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 3) * (4 : ℚ) ^ n) /
        (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) := by
  have h1 : (totalDegCount 1 n : ℚ) + totalDegCount 2 n + totalDegCount 3 n + totalDegCount 4 n =
      totalVertCount n := by
    exact_mod_cast sum_totalDegCount_eq_totalVertCount hn
  have h2 : (totalDegCount 1 n : ℚ) + 2 * totalDegCount 2 n + 3 * totalDegCount 3 n +
      4 * totalDegCount 4 n = totalDegSum n := by
    exact_mod_cast sum_mul_totalDegCount_eq_totalDegSum hn
  have h3 : (totalDegCount 3 n : ℚ) =
      (totalDegSum n : ℚ) - 2 * (totalVertCount n : ℚ) + (totalDegCount 1 n : ℚ) -
        2 * (totalDegCount 4 n : ℚ) := by
    linarith
  have hn1 : 1 ≤ n := by omega
  rw [h3, totalDegSum_eq_rat hn1, totalVertCount_eq_rat hn1, totalDegCount_one_eq_rat hn,
    totalDegCount_four_eq_rat hn]
  obtain ⟨hp1, hp2⟩ := four_pow_div_relations hn
  rw [hp1, hp2]
  have hn_pos : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2n_pos : 2 * (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  ring

/-- Closed-form expression for `Q_2(n)` when `n ≥ 2`:
`Q_2(n) = ((12 n^2 + 44 n - 112) \binom{2n}{n} + (2 n^2 + n - 1) 4^n) / (16 (n + 1) (2n - 1))`.
-/
theorem totalDegCount_two_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 2 n : ℚ) =
      ((12 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 112) * (n.centralBinom : ℚ) +
          (2 * (n : ℚ) ^ 2 + (n : ℚ) - 1) * (4 : ℚ) ^ n) /
        (16 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) := by
  have h1 : (totalDegCount 1 n : ℚ) + totalDegCount 2 n + totalDegCount 3 n + totalDegCount 4 n =
      totalVertCount n := by
    exact_mod_cast sum_totalDegCount_eq_totalVertCount hn
  have h2 : (totalDegCount 2 n : ℚ) =
      (totalVertCount n : ℚ) - totalDegCount 1 n - totalDegCount 3 n - totalDegCount 4 n := by
    linarith
  have hn1 : 1 ≤ n := by omega
  rw [h2, totalVertCount_eq_rat hn1, totalDegCount_one_eq_rat hn,
    totalDegCount_three_eq_rat hn, totalDegCount_four_eq_rat hn]
  rw [(four_pow_div_relations hn).2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  push_cast
  have hm1 : (m : ℚ) + 2 + 1 = (m : ℚ) + 3 := by ring
  have hm2 : 2 * ((m : ℚ) + 2) - 1 = 2 * (m : ℚ) + 3 := by ring
  rw [hm1, hm2]
  field_simp
  ring

/-- Packaged closed forms for all degree totals `Q_1(n), Q_2(n), Q_3(n), Q_4(n)` over
`\mathrm{Av}_n(213)` when `n ≥ 2`. -/
theorem totalDegCount_all_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    (totalDegCount 1 n : ℚ) =
        ((n : ℚ) + 2) / (2 * (2 * (n : ℚ) - 1)) * (n.centralBinom : ℚ) ∧
      (totalDegCount 2 n : ℚ) =
        ((12 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 112) * (n.centralBinom : ℚ) +
            (2 * (n : ℚ) ^ 2 + (n : ℚ) - 1) * (4 : ℚ) ^ n) /
          (16 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) ∧
      (totalDegCount 3 n : ℚ) =
        ((8 * (n : ℚ) ^ 2 - 96 * (n : ℚ) + 88) * (n.centralBinom : ℚ) +
            (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 3) * (4 : ℚ) ^ n) /
          (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) ∧
      (totalDegCount 4 n : ℚ) =
        (4 * (n : ℚ) ^ 3 - 7 * (n : ℚ) ^ 2 + 29 * (n : ℚ) - 20) /
            (4 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) * (n.centralBinom : ℚ) -
          7 * (4 : ℚ) ^ (n - 2) :=
  ⟨totalDegCount_one_eq_rat hn, totalDegCount_two_eq_rat hn,
    totalDegCount_three_eq_rat hn, totalDegCount_four_eq_rat hn⟩

private lemma centralBinom_two : Nat.centralBinom 2 = 6 := by decide
private lemma centralBinom_three : Nat.centralBinom 3 = 20 := by decide
private lemma centralBinom_four : Nat.centralBinom 4 = 70 := by decide

/-- Concrete small-`n` benchmark `Q_2(2) = 2`. -/
theorem totalDegCount_two_two : totalDegCount 2 2 = 2 := by
  have h : (totalDegCount 2 2 : ℚ) = 2 := by
    rw [totalDegCount_two_eq_rat (by decide), centralBinom_two]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_3(2) = 0`. -/
theorem totalDegCount_three_two : totalDegCount 3 2 = 0 := by
  have h : (totalDegCount 3 2 : ℚ) = 0 := by
    rw [totalDegCount_three_eq_rat (by decide), centralBinom_two]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_2(3) = 12`. -/
theorem totalDegCount_two_three : totalDegCount 2 3 = 12 := by
  have h : (totalDegCount 2 3 : ℚ) = 12 := by
    rw [totalDegCount_two_eq_rat (by decide), centralBinom_three]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_3(3) = 8`. -/
theorem totalDegCount_three_three : totalDegCount 3 3 = 8 := by
  have h : (totalDegCount 3 3 : ℚ) = 8 := by
    rw [totalDegCount_three_eq_rat (by decide), centralBinom_three]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_1(4) = 30`. -/
theorem totalDegCount_one_four : totalDegCount 1 4 = 30 := by
  have h : (totalDegCount 1 4 : ℚ) = 30 := by
    rw [totalDegCount_one_eq_rat (by decide), centralBinom_four]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_2(4) = 48`. -/
theorem totalDegCount_two_four : totalDegCount 2 4 = 48 := by
  have h : (totalDegCount 2 4 : ℚ) = 48 := by
    rw [totalDegCount_two_eq_rat (by decide), centralBinom_four]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_3(4) = 54`. -/
theorem totalDegCount_three_four : totalDegCount 3 4 = 54 := by
  have h : (totalDegCount 3 4 : ℚ) = 54 := by
    rw [totalDegCount_three_eq_rat (by decide), centralBinom_four]
    norm_num
  exact_mod_cast h

/-- Concrete small-`n` benchmark `Q_4(4) = 8`. -/
theorem totalDegCount_four_four : totalDegCount 4 4 = 8 := by
  rw [totalDegCount_def]
  exact sum_degCount_four_small.2.2.1

end ClosedForms

section UniformExpectation

namespace UniformAv213

/-- Discrete measurable space on `Equiv.Perm (Fin n)`, scoped to
`Papers.arxiv_2601_18173.UniformAv213` to avoid global orphan instances on `Equiv.Perm`. -/
scoped instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Perm (Fin n)) := ⊤

/-- Under `Papers.arxiv_2601_18173.UniformAv213`, every subset of `Equiv.Perm (Fin n)` is
measurable. -/
scoped instance instDiscreteMeasurableSpacePerm (n : ℕ) :
    DiscreteMeasurableSpace (Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

end UniformAv213

open scoped UniformAv213

/-- Uniform probability measure on `213`-avoiding permutations of length `n`. -/
noncomputable def uniformAv213Measure (n : ℕ) : MeasureTheory.Measure (Perm (Fin n)) :=
  MeasureTheory.Measure.uniformOfFinset (avoidsFinset n PatternPerm.perm213)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.uniformAv213Measure`. -/
theorem uniformAv213Measure_def (n : ℕ) :
    uniformAv213Measure n =
      MeasureTheory.Measure.uniformOfFinset (avoidsFinset n PatternPerm.perm213) := rfl

/-- For every `n : ℕ`, `Papers.arxiv_2601_18173.uniformAv213Measure n` is a probability
measure. -/
theorem isProbabilityMeasure_uniformAv213 (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformAv213Measure n) := by
  refine ⟨?_⟩
  rw [uniformAv213Measure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, card_avoidsFinset_perm213]
  have hpos : 0 < catalan n := by
    simpa only [card_avoidsFinset_perm213] using (avoidsFinset_nonempty_perm213 n).card_pos
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner expectation of any real-valued statistic under
`Papers.arxiv_2601_18173.uniformAv213Measure n` equals its arithmetic mean over
`avoidsFinset n PatternPerm.perm213`. -/
theorem integral_uniformAv213 (n : ℕ) (f : Perm (Fin n) → ℝ) :
    ∫ π, f π ∂uniformAv213Measure n =
      (∑ π ∈ avoidsFinset n PatternPerm.perm213, f π) / (catalan n : ℝ) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (uniformAv213Measure n) :=
    isProbabilityMeasure_uniformAv213 n
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  have hterm : ∀ π : Perm (Fin n),
      (uniformAv213Measure n).real {π} • f π =
        if π ∈ avoidsFinset n PatternPerm.perm213 then (catalan n : ℝ)⁻¹ * f π else 0 := by
    intro π
    rw [MeasureTheory.measureReal_def, uniformAv213Measure_def,
      MeasureTheory.Measure.uniformOfFinset_apply_singleton, card_avoidsFinset_perm213]
    split_ifs <;> simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  ring

/-- Expected number of degree-`r` vertices in the grid graph of a uniformly random
`213`-avoiding permutation of length `n`: `\mathbb{E}[\#\{v : \deg(v) = r\}] = Q_r(n) / C_n`. -/
theorem expectation_degCount_uniformAv213 (r n : ℕ) :
    ∫ π, (degCount r π : ℝ) ∂uniformAv213Measure n =
      (totalDegCount r n : ℝ) / (catalan n : ℝ) := by
  rw [integral_uniformAv213, totalDegCount_def, Nat.cast_sum]

/-- Expected number of horizontal edges in the grid graph of a uniformly random `213`-avoiding
permutation of length `n`: `\mathbb{E}[H(\pi)] = H_n / C_n`. -/
theorem expectation_horizEdges_uniformAv213 (n : ℕ) :
    ∫ π, (horizEdges π : ℝ) ∂uniformAv213Measure n =
      (totalHorizEdges n : ℝ) / (catalan n : ℝ) := by
  rw [integral_uniformAv213, totalHorizEdges_def, Nat.cast_sum]

end UniformExpectation

section Transfer312

/-- Reversal symmetry transfers `totalDegCount r n` identically to
`avoidsFinset n PatternPerm.perm312`. -/
theorem sum_avoidsFinset_perm312_degCount (r n : ℕ) :
    ∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount r π = totalDegCount r n := by
  rw [totalDegCount_def, avoidsFinset_def, avoidsFinset_def]
  exact sum_avoidsPattern_perm312_degCount r n

/-- Reversal symmetry transfers `totalVertCount n` identically to
`avoidsFinset n PatternPerm.perm312`. -/
theorem sum_avoidsFinset_perm312_card_gridVertexFinset (n : ℕ) :
    ∑ π ∈ avoidsFinset n PatternPerm.perm312, (gridVertexFinset π).card = totalVertCount n := by
  rw [totalVertCount_def, avoidsFinset_def, avoidsFinset_def]
  refine sum_avoidsPattern_perm312_eq_perm213 (fun π ↦ (gridVertexFinset π).card) fun π ↦ ?_
  simpa only [Fintype.card_coe] using Fintype.card_congr (gridGraphReversalIso π).symm.toEquiv

/-- Reversal symmetry transfers `totalDegSum n` identically to
`avoidsFinset n PatternPerm.perm312`. -/
theorem sum_avoidsFinset_perm312_sum_degrees (n : ℕ) :
    ∑ π ∈ avoidsFinset n PatternPerm.perm312,
        ∑ v : gridVertexFinset π, (gridGraph π).degree v =
      totalDegSum n := by
  rw [totalDegSum_def, avoidsFinset_def, avoidsFinset_def]
  refine sum_avoidsPattern_perm312_eq_perm213
    (fun π ↦ ∑ v : gridVertexFinset π, (gridGraph π).degree v) fun π ↦ ?_
  rw [sum_degrees_gridGraph, sum_degrees_gridGraph, horizEdges_mul_revPerm]

/-- Reversal symmetry transfers `totalHorizEdges n` rational closed form to
`avoidsFinset n PatternPerm.perm312` for `n ≥ 1`. -/
theorem sum_avoidsFinset_perm312_horizEdges_eq_rat {n : ℕ} (hn : 1 ≤ n) :
    ((∑ π ∈ avoidsFinset n PatternPerm.perm312, horizEdges π : ℕ) : ℚ) =
      (n : ℚ) / 2 * n.centralBinom - 4 ^ (n - 1) := by
  rw [sum_avoidsFinset_perm312_horizEdges, totalHorizEdges_eq_rat hn]

/-- Reversal symmetry transfers `totalHorizEdges n` closed form to
`avoidsFinset n PatternPerm.perm312` for `n ≥ 1`. -/
theorem sum_avoidsFinset_perm312_horizEdges_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ π ∈ avoidsFinset n PatternPerm.perm312, horizEdges π =
      n * n.centralBinom / 2 - 4 ^ (n - 1) := by
  rw [sum_avoidsFinset_perm312_horizEdges, totalHorizEdges_eq hn]

/-- Full closed-form transfer of `Q_1(n), Q_2(n), Q_3(n), Q_4(n)` to
`avoidsFinset n PatternPerm.perm312` for `n ≥ 2`. -/
theorem sum_avoidsFinset_perm312_all_eq_rat {n : ℕ} (hn : 2 ≤ n) :
    ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 1 π : ℕ) : ℚ) =
        ((n : ℚ) + 2) / (2 * (2 * (n : ℚ) - 1)) * (n.centralBinom : ℚ) ∧
      ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 2 π : ℕ) : ℚ) =
        ((12 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 112) * (n.centralBinom : ℚ) +
            (2 * (n : ℚ) ^ 2 + (n : ℚ) - 1) * (4 : ℚ) ^ n) /
          (16 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) ∧
      ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 3 π : ℕ) : ℚ) =
        ((8 * (n : ℚ) ^ 2 - 96 * (n : ℚ) + 88) * (n.centralBinom : ℚ) +
            (6 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 3) * (4 : ℚ) ^ n) /
          (8 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) ∧
      ((∑ π ∈ avoidsFinset n PatternPerm.perm312, degCount 4 π : ℕ) : ℚ) =
        (4 * (n : ℚ) ^ 3 - 7 * (n : ℚ) ^ 2 + 29 * (n : ℚ) - 20) /
            (4 * ((n : ℚ) + 1) * (2 * (n : ℚ) - 1)) * (n.centralBinom : ℚ) -
          7 * (4 : ℚ) ^ (n - 2) := by
  simp only [sum_avoidsFinset_perm312_degCount]
  exact totalDegCount_all_eq_rat hn

section
open scoped UniformAv213

/-- Uniform probability measure on `312`-avoiding permutations of length `n`. -/
noncomputable def uniformAv312Measure (n : ℕ) : MeasureTheory.Measure (Perm (Fin n)) :=
  MeasureTheory.Measure.uniformOfFinset (avoidsFinset n PatternPerm.perm312)

/-- Definitional unfolding of `Papers.arxiv_2601_18173.uniformAv312Measure`. -/
theorem uniformAv312Measure_def (n : ℕ) :
    uniformAv312Measure n =
      MeasureTheory.Measure.uniformOfFinset (avoidsFinset n PatternPerm.perm312) := rfl

/-- For every `n : ℕ`, `Papers.arxiv_2601_18173.uniformAv312Measure n` is a probability
measure. -/
theorem isProbabilityMeasure_uniformAv312 (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformAv312Measure n) := by
  refine ⟨?_⟩
  rw [uniformAv312Measure_def, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, card_avoidsFinset_perm312]
  have hpos : 0 < catalan n := by
    simpa only [card_avoidsFinset_perm213] using (avoidsFinset_nonempty_perm213 n).card_pos
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Bochner expectation of any real-valued statistic under
`Papers.arxiv_2601_18173.uniformAv312Measure n` equals its arithmetic mean over
`avoidsFinset n PatternPerm.perm312`. -/
theorem integral_uniformAv312 (n : ℕ) (f : Perm (Fin n) → ℝ) :
    ∫ π, f π ∂uniformAv312Measure n =
      (∑ π ∈ avoidsFinset n PatternPerm.perm312, f π) / (catalan n : ℝ) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (uniformAv312Measure n) :=
    isProbabilityMeasure_uniformAv312 n
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  have hterm : ∀ π : Perm (Fin n),
      (uniformAv312Measure n).real {π} • f π =
        if π ∈ avoidsFinset n PatternPerm.perm312 then (catalan n : ℝ)⁻¹ * f π else 0 := by
    intro π
    rw [MeasureTheory.measureReal_def, uniformAv312Measure_def,
      MeasureTheory.Measure.uniformOfFinset_apply_singleton, card_avoidsFinset_perm312]
    split_ifs <;> simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  ring

/-- Expected number of degree-`r` vertices in the grid graph of a uniformly random
`312`-avoiding permutation of length `n`: `\mathbb{E}[\#\{v : \deg(v) = r\}] = Q_r(n) / C_n`. -/
theorem expectation_degCount_uniformAv312 (r n : ℕ) :
    ∫ π, (degCount r π : ℝ) ∂uniformAv312Measure n =
      (totalDegCount r n : ℝ) / (catalan n : ℝ) := by
  rw [integral_uniformAv312, ← Nat.cast_sum, sum_avoidsFinset_perm312_degCount]

/-- Expected number of horizontal edges in the grid graph of a uniformly random `312`-avoiding
permutation of length `n`: `\mathbb{E}[H(\pi)] = H_n / C_n`. -/
theorem expectation_horizEdges_uniformAv312 (n : ℕ) :
    ∫ π, (horizEdges π : ℝ) ∂uniformAv312Measure n =
      (totalHorizEdges n : ℝ) / (catalan n : ℝ) := by
  rw [integral_uniformAv312, ← Nat.cast_sum, sum_avoidsFinset_perm312_horizEdges]

end

end Transfer312

end Papers.arxiv_2601_18173
