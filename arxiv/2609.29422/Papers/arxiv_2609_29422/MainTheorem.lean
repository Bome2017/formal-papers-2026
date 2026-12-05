module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.ProjectionBounds
public import Papers.arxiv_2609_29422.BassoFourSix

/-!
# Main Theorem: Complementary-Dimension Maximal Relative Projection Constants (Theorem 3.1)

This module proves Theorem 3.1 of Deregowska and Lewandowska's paper
*From Sidelnikov-Welch bounds to projection constants* (`arXiv:2609.29422`), together with its
real and complex attainment statements (by an equiangular tight frame for `k = 1` and a biangular
tight frame for `k ≥ 2`) and explicit non-vacuity witnesses in `ℝ^2` and `ℂ^2`, entirely under
standard Lean axioms.

## Main results

- `Papers.arxiv_2609_29422.main_theorem_real`,
  `Papers.arxiv_2609_29422.main_theorem_real_attained_etf`,
  `Papers.arxiv_2609_29422.main_theorem_real_attained_btf`: Theorem 3.1 over `ℝ`, giving
  `λ_ℝ(k M_ℝ - m, k M_ℝ) = λ_ℝ(m) - 2m / (k M_ℝ) + 1` for every `m ≥ 2` admitting a maximal real
  ETF and every `k ≥ 1`, attained by a Parseval ETF for `k = 1` and a Parseval biangular tight
  frame for `k ≥ 2`.
- `Papers.arxiv_2609_29422.main_theorem_complex`,
  `Papers.arxiv_2609_29422.main_theorem_complex_attained_etf`,
  `Papers.arxiv_2609_29422.main_theorem_complex_attained_btf`: Theorem 3.1 over `ℂ`, giving
  `λ_ℂ(k M_ℂ - m, k M_ℂ) = λ_ℂ(m) - 2m / (k M_ℂ) + 1` for every `m ≥ 2` admitting a maximal
  complex ETF and every `k ≥ 1`, attained by a Parseval ETF for `k = 1` and a Parseval biangular
  tight frame for `k ≥ 2`.
- `Papers.arxiv_2609_29422.hasMaximalRealETF_two`,
  `Papers.arxiv_2609_29422.hasMaximalComplexETF_two`: explicit non-vacuity witnesses
  establishing existence of maximal ETFs in `ℝ^2` (`3` vectors) and `ℂ^2` (`4` vectors), with
  immediate concrete evaluations of Theorem 3.1 for all `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace Matrix

section RealMainTheorem

private lemma lt_maximalETFCountReal {m : ℕ} (hm : 2 ≤ m) : m < maximalETFCountReal m := by
  rw [maximalETFCountReal_apply]
  refine Nat.lt_of_mul_lt_mul_left (a := 2) ?_
  rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd]
  nlinarith

private lemma main_theorem_real_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hETF : HasMaximalRealETF m) :
    NormedSpace.maxRelProjConstOf ℝ
        (k * maximalETFCountReal m - m) (k * maximalETFCountReal m) ≤
      NormedSpace.maxProjConstOf ℝ m -
        2 * (m : ℝ) / ((k * maximalETFCountReal m : ℕ) : ℝ) + 1 := by
  set M : ℕ := maximalETFCountReal m
  set N : ℕ := k * M
  set d : ℕ := N - m
  have hmM : m < M := lt_maximalETFCountReal hm
  have hNge : m < N := lt_of_lt_of_le hmM (Nat.le_mul_of_pos_left M (by omega))
  have hd1 : 1 ≤ d := by omega
  have hdN : d ≤ N := by omega
  have hdm : d + m = N := by omega
  have hlam : NormedSpace.maxProjConstOf ℝ m =
      (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) :=
    maxProjConstOf_real_eq_of_hasMaximalRealETF hm hETF
  by_cases hsp : (m = 2 ∧ k = 1) ∨ (m = 2 ∧ k = 2) ∨ (m = 3 ∧ k = 1) ∨ (m = 4 ∧ k = 1)
  · rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : NormedSpace.maxRelProjConstOf ℝ (1 * maximalETFCountReal 2 - 2)
          (1 * maximalETFCountReal 2) = 1 := by
        simp [maximalETFCountReal_apply]
      rw [h1, hlam]
      have hsq : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hN : N = 3 := by simp [N, M, maximalETFCountReal_apply]
      rw [hN]
      norm_num [hsq]
    · have h46 : NormedSpace.maxRelProjConstOf ℝ (2 * maximalETFCountReal 2 - 2)
          (2 * maximalETFCountReal 2) = 5 / 3 := by
        simpa [maximalETFCountReal_apply, NormedSpace.maxRelProjConstOf_real] using
          maxRelProjConst_real_four_six
      rw [h46, hlam]
      have hsq : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hN : N = 6 := by simp [N, M, maximalETFCountReal_apply]
      rw [hN]
      norm_num [hsq]
    · have hle : NormedSpace.maxRelProjConstOf ℝ (1 * maximalETFCountReal 3 - 3)
          (1 * maximalETFCountReal 3) ≤ NormedSpace.maxProjConstOf ℝ 3 := by
        simpa [maximalETFCountReal_apply] using
          (NormedSpace.maxRelProjConstOf_le_maxProjConstOf (𝕜 := ℝ) (by decide : 3 ≤ 6))
      have hcancel : (2 * (3 : ℝ) / ((1 * maximalETFCountReal 3 : ℕ) : ℝ)) = 1 := by
        simp only [maximalETFCountReal_apply]; norm_num
      linarith
    · exact absurd hETF not_hasMaximalRealETF_four
  · obtain ⟨V, t, hV, ht, hatt⟩ :=
      NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := ℝ) hd1 hdN
    obtain ⟨U, hU, hcomp⟩ := exists_complementary_parseval hdm hV
    have hcomp_le := complementary_gram_abs_sum_le (by omega : 1 ≤ N) hcomp ht
    have hbc := bukh_cox_parseval_real hm hU ht.nonneg (le_of_eq ht.sum_sq)
    have hU_abs : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * |⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℝ| := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul, Real.norm_eq_abs]
    have hcoeff : 0 ≤ (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2) -
        2 / ((N : ℕ) : ℝ) := real_coeff_nonneg hm hk hsp
    have hS : (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 ≤ (m : ℝ) :=
      sum_mul_norm_frameCol_sq_le hU (le_of_eq ht.sum_sq)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hN_ne : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c₀ : ℝ := (2 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) ^ 2)
    set S : ℝ := (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2
    have hstep1 : NormedSpace.maxRelProjConstOf ℝ d N ≤
        1 + c₀ * ((m : ℝ) + 2) + (c₀ - 2 / ((N : ℕ) : ℝ)) * S := by
      rw [← hatt, Matrix.parsevalGramAbsSum_def]
      linarith [hcomp_le, hU_abs, hbc]
    have hstep2 : 1 + c₀ * ((m : ℝ) + 2) + (c₀ - 2 / ((N : ℕ) : ℝ)) * S ≤
        1 + c₀ * ((m : ℝ) + 2) + (c₀ - 2 / ((N : ℕ) : ℝ)) * (m : ℝ) := by
      nlinarith [hcoeff, hS]
    have halg : 1 + c₀ * ((m : ℝ) + 2) + (c₀ - 2 / ((N : ℕ) : ℝ)) * (m : ℝ) =
        (2 / ((m : ℝ) + 1)) * (1 + (((m : ℝ) - 1) / 2) * Real.sqrt ((m : ℝ) + 2)) -
          2 * (m : ℝ) / ((N : ℕ) : ℝ) + 1 := by
      dsimp only [c₀]
      field_simp [hm1_ne, hN_ne]
      ring
    rw [hlam]
    linarith

/-- Theorem 3.1 (real case): if `m ≥ 2` and `ℝ^m` admits a maximal real ETF (with
`M_ℝ = m(m + 1) / 2` vectors), then for every `k ≥ 1`,
`λ_ℝ(k M_ℝ - m, k M_ℝ) = λ_ℝ(m) - 2m / (k M_ℝ) + 1`. -/
theorem main_theorem_real {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hETF : HasMaximalRealETF m) :
    NormedSpace.maxRelProjConstOf ℝ
        (k * maximalETFCountReal m - m) (k * maximalETFCountReal m) =
      NormedSpace.maxProjConstOf ℝ m -
        2 * (m : ℝ) / ((k * maximalETFCountReal m : ℕ) : ℝ) + 1 := by
  refine le_antisymm (main_theorem_real_le hm hk hETF) ?_
  have hmM : m < maximalETFCountReal m := lt_maximalETFCountReal hm
  have hlam : NormedSpace.maxProjConstOf ℝ m = welchProjBound m (maximalETFCountReal m) := by
    rw [maxProjConstOf_real_eq_of_hasMaximalRealETF hm hETF, welchProjBound_maximalETFCountReal hm]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨V, _a', hV, _hVetf, _hHasETF, ht, hsum⟩ :=
      exists_complementary_etf_attaining hm hmM ((hasMaximalRealETF_iff m).mp hETF)
    have hle : Matrix.parsevalGramAbsSum V (fun _ ↦ (Real.sqrt (maximalETFCountReal m : ℝ))⁻¹) ≤
        NormedSpace.maxRelProjConstOf ℝ (maximalETFCountReal m - m) (maximalETFCountReal m) :=
      Matrix.parsevalGramAbsSum_le_maxRelProjConstOf (by omega) hV ht
    rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam] at hle
    simpa [one_mul] using hle
  · obtain ⟨V, _a₁, _a₂, hV, _hVbtf, ht, hsum⟩ :=
      exists_complementary_btf_attaining hm hmM hk2 ((hasMaximalRealETF_iff m).mp hETF)
    have hle : Matrix.parsevalGramAbsSum V
          (fun _ ↦ (Real.sqrt ((k * maximalETFCountReal m : ℕ) : ℝ))⁻¹) ≤
        NormedSpace.maxRelProjConstOf ℝ
          (k * maximalETFCountReal m - m) (k * maximalETFCountReal m) :=
      Matrix.parsevalGramAbsSum_le_maxRelProjConstOf (by omega) hV ht
    rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam] at hle
    exact hle

/-- Theorem 3.1 (real attainment for `k = 1`): when `m ≥ 2` admits a maximal real ETF, the value
`λ_ℝ(M_ℝ - m, M_ℝ)` is attained in the Foucart–Skrzypek variational formula by a Parseval
equiangular tight frame `V : Matrix (Fin (M_ℝ - m)) (Fin M_ℝ) ℝ` with uniform feasible weight,
witnessing `HasETF ℝ (M_ℝ - m) M_ℝ`. -/
theorem main_theorem_real_attained_etf {m : ℕ} (hm : 2 ≤ m) (hETF : HasMaximalRealETF m) :
    ∃ (V : Matrix (Fin (maximalETFCountReal m - m)) (Fin (maximalETFCountReal m)) ℝ)
      (t : Fin (maximalETFCountReal m) → ℝ) (a' : ℝ),
      V * Vᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      Matrix.IsETF V 1
        (((maximalETFCountReal m - m : ℕ) : ℝ) / ((maximalETFCountReal m : ℕ) : ℝ)) a' ∧
      HasETF ℝ (maximalETFCountReal m - m) (maximalETFCountReal m) ∧
      Matrix.parsevalGramAbsSum V t =
        NormedSpace.maxRelProjConstOf ℝ (maximalETFCountReal m - m) (maximalETFCountReal m) := by
  have hmM : m < maximalETFCountReal m := lt_maximalETFCountReal hm
  obtain ⟨V, a', hV, hVetf, hHasETF, ht, hsum⟩ :=
    exists_complementary_etf_attaining hm hmM ((hasMaximalRealETF_iff m).mp hETF)
  have hval := main_theorem_real hm (le_rfl : 1 ≤ 1) hETF
  have hlam : NormedSpace.maxProjConstOf ℝ m = welchProjBound m (maximalETFCountReal m) := by
    rw [maxProjConstOf_real_eq_of_hasMaximalRealETF hm hETF, welchProjBound_maximalETFCountReal hm]
  refine ⟨V, (fun _ ↦ (Real.sqrt (maximalETFCountReal m : ℝ))⁻¹), a', hV, ht, hVetf, hHasETF, ?_⟩
  rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam]
  simpa [one_mul] using hval.symm

/-- Theorem 3.1 (real attainment for `k ≥ 2`): when `m ≥ 2` admits a maximal real ETF and `k ≥ 2`,
the value `λ_ℝ(k M_ℝ - m, k M_ℝ)` is attained in the Foucart–Skrzypek variational formula by a
Parseval biangular tight frame `V : Matrix (Fin (k M_ℝ - m)) (Fin (k M_ℝ)) ℝ` with uniform
feasible weight. -/
theorem main_theorem_real_attained_btf {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hETF : HasMaximalRealETF m) :
    ∃ (V : Matrix (Fin (k * maximalETFCountReal m - m)) (Fin (k * maximalETFCountReal m)) ℝ)
      (t : Fin (k * maximalETFCountReal m) → ℝ) (a₁ a₂ : ℝ),
      V * Vᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      IsBiangularTightFrame V 1
        (((k * maximalETFCountReal m - m : ℕ) : ℝ) /
          ((k * maximalETFCountReal m : ℕ) : ℝ)) a₁ a₂ ∧
      Matrix.parsevalGramAbsSum V t =
        NormedSpace.maxRelProjConstOf ℝ
          (k * maximalETFCountReal m - m) (k * maximalETFCountReal m) := by
  have hmM : m < maximalETFCountReal m := lt_maximalETFCountReal hm
  obtain ⟨V, a₁, a₂, hV, hVbtf, ht, hsum⟩ :=
    exists_complementary_btf_attaining hm hmM hk ((hasMaximalRealETF_iff m).mp hETF)
  have hval := main_theorem_real hm (by omega : 1 ≤ k) hETF
  have hlam : NormedSpace.maxProjConstOf ℝ m = welchProjBound m (maximalETFCountReal m) := by
    rw [maxProjConstOf_real_eq_of_hasMaximalRealETF hm hETF, welchProjBound_maximalETFCountReal hm]
  refine ⟨V, (fun _ ↦ (Real.sqrt ((k * maximalETFCountReal m : ℕ) : ℝ))⁻¹),
    a₁, a₂, hV, ht, hVbtf, ?_⟩
  rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam, hval]

end RealMainTheorem

section ComplexMainTheorem

private lemma lt_maximalETFCountComplex {m : ℕ} (hm : 2 ≤ m) : m < maximalETFCountComplex m := by
  rw [maximalETFCountComplex_apply]
  nlinarith

private lemma main_theorem_complex_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hETF : HasMaximalComplexETF m) :
    NormedSpace.maxRelProjConstOf ℂ
        (k * maximalETFCountComplex m - m) (k * maximalETFCountComplex m) ≤
      NormedSpace.maxProjConstOf ℂ m -
        2 * (m : ℝ) / ((k * maximalETFCountComplex m : ℕ) : ℝ) + 1 := by
  set M : ℕ := maximalETFCountComplex m
  set N : ℕ := k * M
  set d : ℕ := N - m
  have hmM : m < M := lt_maximalETFCountComplex hm
  have hNge : m < N := lt_of_lt_of_le hmM (Nat.le_mul_of_pos_left M (by omega))
  have hd1 : 1 ≤ d := by omega
  have hdN : d ≤ N := by omega
  have hdm : d + m = N := by omega
  by_cases hsp : m = 2 ∧ k = 1
  · rcases hsp with ⟨rfl, rfl⟩
    have hle : NormedSpace.maxRelProjConstOf ℂ (1 * maximalETFCountComplex 2 - 2)
        (1 * maximalETFCountComplex 2) ≤ NormedSpace.maxProjConstOf ℂ 2 := by
      simpa [maximalETFCountComplex_apply] using
        (NormedSpace.maxRelProjConstOf_le_maxProjConstOf (𝕜 := ℂ) (by decide : 2 ≤ 4))
    have hcancel : (2 * (2 : ℝ) / ((1 * maximalETFCountComplex 2 : ℕ) : ℝ)) = 1 := by
      simp only [maximalETFCountComplex_apply]; norm_num
    linarith
  · have hlam : NormedSpace.maxProjConstOf ℂ m =
        (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) :=
      maxProjConstOf_complex_eq_of_hasMaximalComplexETF hm hETF
    obtain ⟨V, t, hV, ht, hatt⟩ :=
      NormedSpace.exists_parseval_feasibleWeight_attaining_maxRelProjConstOf (𝕜 := ℂ) hd1 hdN
    obtain ⟨U, hU, hcomp⟩ := exists_complementary_parseval hdm hV
    have hcomp_le := complementary_gram_abs_sum_le (by omega : 1 ≤ N) hcomp ht
    have hbc := bukh_cox_parseval_complex hm hU ht.nonneg (le_of_eq ht.sum_sq)
    have hU_norm : ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖(Uᴴ * U) i j‖ =
        ∑ i : Fin N, ∑ j : Fin N, t i * t j * ‖⟪Matrix.frameCol U i, Matrix.frameCol U j⟫_ℂ‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.inner_frameCol_eq_conjTranspose_mul]
    have hcoeff : 0 ≤ (1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2 -
        2 / ((N : ℕ) : ℝ) := complex_coeff_nonneg hm hk hsp
    have hS : (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2 ≤ (m : ℝ) :=
      sum_mul_norm_frameCol_sq_le hU (le_of_eq ht.sum_sq)
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hN_ne : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c₀ : ℝ := (1 + ((m : ℝ) / 2 - 1) * Real.sqrt ((m : ℝ) + 1)) / (m : ℝ) ^ 2
    set S : ℝ := (∑ i : Fin N, t i * ‖Matrix.frameCol U i‖) ^ 2
    have hstep1 : NormedSpace.maxRelProjConstOf ℂ d N ≤
        1 + Real.sqrt ((m : ℝ) + 1) / 2 + (c₀ - 2 / ((N : ℕ) : ℝ)) * S := by
      rw [← hatt, Matrix.parsevalGramAbsSum_def]
      linarith [hcomp_le, hU_norm, hbc]
    have hstep2 : 1 + Real.sqrt ((m : ℝ) + 1) / 2 + (c₀ - 2 / ((N : ℕ) : ℝ)) * S ≤
        1 + Real.sqrt ((m : ℝ) + 1) / 2 + (c₀ - 2 / ((N : ℕ) : ℝ)) * (m : ℝ) := by
      nlinarith [hcoeff, hS]
    have halg : 1 + Real.sqrt ((m : ℝ) + 1) / 2 + (c₀ - 2 / ((N : ℕ) : ℝ)) * (m : ℝ) =
        (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) + 1)) -
          2 * (m : ℝ) / ((N : ℕ) : ℝ) + 1 := by
      dsimp only [c₀]
      field_simp [hm_ne, hN_ne]
      ring
    rw [hlam]
    linarith

/-- Theorem 3.1 (complex case): if `m ≥ 2` and `ℂ^m` admits a maximal complex ETF (with
`M_ℂ = m^2` vectors), then for every `k ≥ 1`,
`λ_ℂ(k M_ℂ - m, k M_ℂ) = λ_ℂ(m) - 2m / (k M_ℂ) + 1`. -/
theorem main_theorem_complex {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hETF : HasMaximalComplexETF m) :
    NormedSpace.maxRelProjConstOf ℂ
        (k * maximalETFCountComplex m - m) (k * maximalETFCountComplex m) =
      NormedSpace.maxProjConstOf ℂ m -
        2 * (m : ℝ) / ((k * maximalETFCountComplex m : ℕ) : ℝ) + 1 := by
  refine le_antisymm (main_theorem_complex_le hm hk hETF) ?_
  have hmM : m < maximalETFCountComplex m := lt_maximalETFCountComplex hm
  have hlam : NormedSpace.maxProjConstOf ℂ m = welchProjBound m (maximalETFCountComplex m) := by
    rw [maxProjConstOf_complex_eq_of_hasMaximalComplexETF hm hETF,
      welchProjBound_maximalETFCountComplex hm]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨V, _a', hV, _hVetf, _hHasETF, ht, hsum⟩ :=
      exists_complementary_etf_attaining hm hmM ((hasMaximalComplexETF_iff m).mp hETF)
    have hle : Matrix.parsevalGramAbsSum V
          (fun _ ↦ (Real.sqrt (maximalETFCountComplex m : ℝ))⁻¹) ≤
        NormedSpace.maxRelProjConstOf ℂ (maximalETFCountComplex m - m) (maximalETFCountComplex m) :=
      Matrix.parsevalGramAbsSum_le_maxRelProjConstOf (by omega) hV ht
    rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam] at hle
    simpa [one_mul] using hle
  · obtain ⟨V, _a₁, _a₂, hV, _hVbtf, ht, hsum⟩ :=
      exists_complementary_btf_attaining hm hmM hk2 ((hasMaximalComplexETF_iff m).mp hETF)
    have hle : Matrix.parsevalGramAbsSum V
          (fun _ ↦ (Real.sqrt ((k * maximalETFCountComplex m : ℕ) : ℝ))⁻¹) ≤
        NormedSpace.maxRelProjConstOf ℂ
          (k * maximalETFCountComplex m - m) (k * maximalETFCountComplex m) :=
      Matrix.parsevalGramAbsSum_le_maxRelProjConstOf (by omega) hV ht
    rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam] at hle
    exact hle

/-- Theorem 3.1 (complex attainment for `k = 1`): when `m ≥ 2` admits a maximal complex ETF, the
value `λ_ℂ(M_ℂ - m, M_ℂ)` is attained in the Foucart–Skrzypek variational formula by a Parseval
equiangular tight frame `V : Matrix (Fin (M_ℂ - m)) (Fin M_ℂ) ℂ` with uniform feasible weight,
witnessing `HasETF ℂ (M_ℂ - m) M_ℂ`. -/
theorem main_theorem_complex_attained_etf {m : ℕ} (hm : 2 ≤ m) (hETF : HasMaximalComplexETF m) :
    ∃ (V : Matrix (Fin (maximalETFCountComplex m - m)) (Fin (maximalETFCountComplex m)) ℂ)
      (t : Fin (maximalETFCountComplex m) → ℝ) (a' : ℝ),
      V * Vᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      Matrix.IsETF V 1
        (((maximalETFCountComplex m - m : ℕ) : ℝ) / ((maximalETFCountComplex m : ℕ) : ℝ)) a' ∧
      HasETF ℂ (maximalETFCountComplex m - m) (maximalETFCountComplex m) ∧
      Matrix.parsevalGramAbsSum V t =
        NormedSpace.maxRelProjConstOf ℂ
          (maximalETFCountComplex m - m) (maximalETFCountComplex m) := by
  have hmM : m < maximalETFCountComplex m := lt_maximalETFCountComplex hm
  obtain ⟨V, a', hV, hVetf, hHasETF, ht, hsum⟩ :=
    exists_complementary_etf_attaining hm hmM ((hasMaximalComplexETF_iff m).mp hETF)
  have hval := main_theorem_complex hm (le_rfl : 1 ≤ 1) hETF
  have hlam : NormedSpace.maxProjConstOf ℂ m = welchProjBound m (maximalETFCountComplex m) := by
    rw [maxProjConstOf_complex_eq_of_hasMaximalComplexETF hm hETF,
      welchProjBound_maximalETFCountComplex hm]
  refine ⟨V, (fun _ ↦ (Real.sqrt (maximalETFCountComplex m : ℝ))⁻¹), a', hV, ht, hVetf, hHasETF,
    ?_⟩
  rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam]
  simpa [one_mul] using hval.symm

/-- Theorem 3.1 (complex attainment for `k ≥ 2`): when `m ≥ 2` admits a maximal complex ETF and
`k ≥ 2`, the value `λ_ℂ(k M_ℂ - m, k M_ℂ)` is attained in the Foucart–Skrzypek variational formula
by a Parseval biangular tight frame `V : Matrix (Fin (k M_ℂ - m)) (Fin (k M_ℂ)) ℂ` with uniform
feasible weight. -/
theorem main_theorem_complex_attained_btf {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hETF : HasMaximalComplexETF m) :
    ∃ (V : Matrix (Fin (k * maximalETFCountComplex m - m)) (Fin (k * maximalETFCountComplex m)) ℂ)
      (t : Fin (k * maximalETFCountComplex m) → ℝ) (a₁ a₂ : ℝ),
      V * Vᴴ = 1 ∧ Matrix.IsFeasibleWeight t ∧
      IsBiangularTightFrame V 1
        (((k * maximalETFCountComplex m - m : ℕ) : ℝ) /
          ((k * maximalETFCountComplex m : ℕ) : ℝ)) a₁ a₂ ∧
      Matrix.parsevalGramAbsSum V t =
        NormedSpace.maxRelProjConstOf ℂ
          (k * maximalETFCountComplex m - m) (k * maximalETFCountComplex m) := by
  have hmM : m < maximalETFCountComplex m := lt_maximalETFCountComplex hm
  obtain ⟨V, a₁, a₂, hV, hVbtf, ht, hsum⟩ :=
    exists_complementary_btf_attaining hm hmM hk ((hasMaximalComplexETF_iff m).mp hETF)
  have hval := main_theorem_complex hm (by omega : 1 ≤ k) hETF
  have hlam : NormedSpace.maxProjConstOf ℂ m = welchProjBound m (maximalETFCountComplex m) := by
    rw [maxProjConstOf_complex_eq_of_hasMaximalComplexETF hm hETF,
      welchProjBound_maximalETFCountComplex hm]
  refine ⟨V, (fun _ ↦ (Real.sqrt ((k * maximalETFCountComplex m : ℕ) : ℝ))⁻¹),
    a₁, a₂, hV, ht, hVbtf, ?_⟩
  rw [Matrix.parsevalGramAbsSum_def, hsum, ← hlam, hval]

end ComplexMainTheorem

section NonVacuityWitnesses

/-- Non-vacuity witness for the real case of Theorems 1.4 and 3.1: `ℝ^2` admits a maximal real
equiangular tight frame of `M_ℝ(2) = 3` unit vectors (the regular Mercedes-Benz frame). -/
theorem hasMaximalRealETF_two : HasMaximalRealETF 2 := by
  rw [hasMaximalRealETF_iff, hasETF_iff, maximalETFCountReal_apply]
  change ∃ (Φ : Matrix (Fin 2) (Fin 3) ℝ) (A a : ℝ), Matrix.IsETF Φ A 1 a
  let s : ℝ := Real.sqrt 3 / 2
  have hs2 : s ^ 2 = 3 / 4 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  let Φ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of ![![1, -(1 / 2), -(1 / 2)], ![0, s, -s]]
  refine ⟨Φ, 3 / 2, 1 / 2, ?_⟩
  rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  refine ⟨⟨by norm_num, ?_⟩, zero_lt_one, by norm_num, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hs2]
  · intro j
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases j <;> simp [Φ, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] <;> nlinarith [hs2]
  · intro i j hij
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul, Real.norm_eq_abs]
    have hss : (2⁻¹ : ℝ) * 2⁻¹ + -(s * s) = -(2⁻¹) := by nlinarith [hs2]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd rfl hij
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, hss]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, hss]
    · exact absurd rfl hij

/-- Concrete real application of Theorem 1.4(i): Grünbaum's constant `λ_ℝ(2) = 4 / 3`. -/
theorem maxProjConstOf_real_two : NormedSpace.maxProjConstOf ℝ 2 = 4 / 3 := by
  rw [maxProjConstOf_real_eq_of_hasMaximalRealETF (by decide : 1 < 2) hasMaximalRealETF_two]
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsq]

/-- Concrete real application of Theorem 3.1 at `m = 2`: for every `k ≥ 1`,
`λ_ℝ(3k - 2, 3k) = 7 / 3 - 4 / (3k)`. -/
theorem maxRelProjConstOf_real_three_mul_sub_two {k : ℕ} (hk : 1 ≤ k) :
    NormedSpace.maxRelProjConstOf ℝ (3 * k - 2) (3 * k) = 7 / 3 - 4 / (3 * (k : ℝ)) := by
  have h := main_theorem_real (m := 2) (k := k) (by decide) hk hasMaximalRealETF_two
  simp only [maximalETFCountReal_apply, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,
    maxProjConstOf_real_two] at h
  rw [mul_comm k 3] at h
  rw [h, Nat.cast_mul]
  push_cast
  ring

/-- Non-vacuity witness for the complex case of Theorems 1.4 and 3.1: `ℂ^2` admits a maximal
complex equiangular tight frame of `M_ℂ(2) = 4` unit vectors (the tetrahedral SIC-POVM). -/
theorem hasMaximalComplexETF_two : HasMaximalComplexETF 2 := by
  rw [hasMaximalComplexETF_iff, hasETF_iff, maximalETFCountComplex_apply]
  change ∃ (Φ : Matrix (Fin 2) (Fin 4) ℂ) (A a : ℝ), Matrix.IsETF Φ A 1 a
  let c : ℝ := (Real.sqrt 3)⁻¹
  let s : ℝ := Real.sqrt (2 / 3)
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  let ω2 : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hc2 : c ^ 2 = 1 / 3 := by
    dsimp only [c]; rw [inv_pow, hsq3]; norm_num
  have hs2 : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hω_star : (starRingEnd ℂ) ω = ω2 := by
    apply Complex.ext <;> simp [ω, ω2]
  have hω2_star : (starRingEnd ℂ) ω2 = ω := by
    apply Complex.ext <;> simp [ω, ω2]
  have hω_norm : ‖ω‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ω]; nlinarith [hsq3]
  have hω2_norm : ‖ω2‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ω2]; nlinarith [hsq3]
  have hω_mul_star : ω * ω2 = 1 := by
    apply Complex.ext <;> simp [ω, ω2] <;> nlinarith [hsq3]
  have hω_sum : (1 : ℂ) + ω + ω2 = 0 := by
    apply Complex.ext <;> simp [ω, ω2]; ring
  have hω_sq : ω * ω = ω2 := by
    apply Complex.ext <;> simp [ω, ω2] <;> nlinarith [hsq3]
  have hω2_sq : ω2 * ω2 = ω := by
    apply Complex.ext <;> simp [ω, ω2] <;> nlinarith [hsq3]
  have hoff_norm1 : ‖((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) * ω)‖ = c := by
    have heq : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) * ω =
        ⟨0, Real.sqrt 3 / 3⟩ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, hc2, hs2]
      apply Complex.ext <;> simp [ω]; ring
    rw [heq]
    have hsq : ‖(⟨0, Real.sqrt 3 / 3⟩ : ℂ)‖ ^ 2 = c ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hc2]
      simp only; nlinarith [hsq3]
    nlinarith [norm_nonneg (⟨0, Real.sqrt 3 / 3⟩ : ℂ), hc_pos]
  have hoff_norm2 : ‖((c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) * ω2)‖ = c := by
    have heq : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) * ω2 =
        ⟨0, -(Real.sqrt 3 / 3)⟩ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, hc2, hs2]
      apply Complex.ext <;> simp [ω2]; ring
    rw [heq]
    have hsq : ‖(⟨0, -(Real.sqrt 3 / 3)⟩ : ℂ)‖ ^ 2 = c ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hc2]
      simp only; nlinarith [hsq3]
    nlinarith [norm_nonneg (⟨0, -(Real.sqrt 3 / 3)⟩ : ℂ), hc_pos]
  let Φ : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of ![![1, (c : ℂ), (c : ℂ), (c : ℂ)], ![0, (s : ℂ), (s : ℂ) * ω, (s : ℂ) * ω2]]
  refine ⟨Φ, 2, c, ?_⟩
  rw [Matrix.isETF_iff, Matrix.isTightFrameMatrix_iff, Matrix.isEquiangular_iff]
  refine ⟨⟨by norm_num, ?_⟩, zero_lt_one, hc_pos.le, ?_, ?_⟩
  · ext i j
    have hcc : (c : ℂ) * (c : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hc2]
    have hss : (s : ℂ) * (s : ℂ) = ((2 / 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hs2]
    fin_cases i <;> fin_cases j
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_four] using
        show (1 : ℂ) + (c : ℂ) * (c : ℂ) + (c : ℂ) * (c : ℂ) + (c : ℂ) * (c : ℂ) = 2 by
          rw [hcc]; push_cast; ring
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_four, hω_star, hω2_star] using
        show (c : ℂ) * (s : ℂ) + (c : ℂ) * ((s : ℂ) * ω2) + (c : ℂ) * ((s : ℂ) * ω) = 0 by
          calc (c : ℂ) * (s : ℂ) + (c : ℂ) * ((s : ℂ) * ω2) + (c : ℂ) * ((s : ℂ) * ω)
              = (c : ℂ) * (s : ℂ) * ((1 : ℂ) + ω + ω2) := by ring
            _ = 0 := by rw [hω_sum, mul_zero]
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_four] using
        show (s : ℂ) * (c : ℂ) + (s : ℂ) * ω * (c : ℂ) + (s : ℂ) * ω2 * (c : ℂ) = 0 by
          calc (s : ℂ) * (c : ℂ) + (s : ℂ) * ω * (c : ℂ) + (s : ℂ) * ω2 * (c : ℂ)
              = (s : ℂ) * (c : ℂ) * ((1 : ℂ) + ω + ω2) := by ring
            _ = 0 := by rw [hω_sum, mul_zero]
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_four, hω_star, hω2_star] using
        show (s : ℂ) * (s : ℂ) + (s : ℂ) * ω * ((s : ℂ) * ω2) +
            (s : ℂ) * ω2 * ((s : ℂ) * ω) = 2 by
          calc (s : ℂ) * (s : ℂ) + (s : ℂ) * ω * ((s : ℂ) * ω2) +
                  (s : ℂ) * ω2 * ((s : ℂ) * ω)
              = (s : ℂ) * (s : ℂ) * (1 + ω * ω2 + ω * ω2) := by ring
            _ = ((2 / 3 : ℝ) : ℂ) * (1 + 1 + 1) := by rw [hss, hω_mul_star]
            _ = 2 := by push_cast; ring
  · intro j
    rw [EuclideanSpace.norm_sq_eq]
    have hcs1 : c ^ 2 + s ^ 2 = 1 := by linarith [hc2, hs2]
    fin_cases j
    · simp [Φ, Fin.sum_univ_two]
    · simpa [Φ, Fin.sum_univ_two] using hcs1
    · simpa [Φ, Fin.sum_univ_two, mul_pow, hω_norm] using hcs1
    · simpa [Φ, Fin.sum_univ_two, mul_pow, hω2_norm] using hcs1
  · intro i j hij
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos hc_pos]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos hc_pos]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos hc_pos]
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos hc_pos]
    · exact absurd rfl hij
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using hoff_norm1
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc] using hoff_norm2
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos hc_pos]
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_two, hω_star,
        show (s : ℂ) * ω2 * (s : ℂ) = (s : ℂ) * (s : ℂ) * ω2 by ring] using hoff_norm2
    · exact absurd rfl hij
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_two, hω_star,
        show (s : ℂ) * ω2 * ((s : ℂ) * ω2) = (s : ℂ) * (s : ℂ) * ω by
          calc (s : ℂ) * ω2 * ((s : ℂ) * ω2) = (s : ℂ) * (s : ℂ) * (ω2 * ω2) := by ring
            _ = (s : ℂ) * (s : ℂ) * ω := by rw [hω2_sq]] using hoff_norm1
    · simp [Φ, Matrix.mul_apply, Fin.sum_univ_two, abs_of_pos hc_pos]
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_two, hω2_star,
        show (s : ℂ) * ω * (s : ℂ) = (s : ℂ) * (s : ℂ) * ω by ring] using hoff_norm1
    · simpa [Φ, Matrix.mul_apply, Fin.sum_univ_two, hω2_star,
        show (s : ℂ) * ω * ((s : ℂ) * ω) = (s : ℂ) * (s : ℂ) * ω2 by
          calc (s : ℂ) * ω * ((s : ℂ) * ω) = (s : ℂ) * (s : ℂ) * (ω * ω) := by ring
            _ = (s : ℂ) * (s : ℂ) * ω2 := by rw [hω_sq]] using hoff_norm2
    · exact absurd rfl hij

/-- Concrete complex application of Theorem 1.4(ii): `λ_ℂ(2) = (1 + √3) / 2`. -/
theorem maxProjConstOf_complex_two :
    NormedSpace.maxProjConstOf ℂ 2 = (1 + Real.sqrt 3) / 2 := by
  rw [maxProjConstOf_complex_eq_of_hasMaximalComplexETF (by decide : 1 < 2)
    hasMaximalComplexETF_two]
  norm_num
  ring

/-- Concrete complex application of Theorem 3.1 at `m = 2`: for every `k ≥ 1`,
`λ_ℂ(4k - 2, 4k) = (3 + √3) / 2 - 1 / k`. -/
theorem maxRelProjConstOf_complex_four_mul_sub_two {k : ℕ} (hk : 1 ≤ k) :
    NormedSpace.maxRelProjConstOf ℂ (4 * k - 2) (4 * k) =
      (3 + Real.sqrt 3) / 2 - 1 / (k : ℝ) := by
  have h := main_theorem_complex (m := 2) (k := k) (by decide) hk hasMaximalComplexETF_two
  simp only [maximalETFCountComplex_apply, Nat.reducePow, maxProjConstOf_complex_two] at h
  rw [mul_comm k 4] at h
  rw [h, Nat.cast_mul]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp [hk_ne]
  ring

end NonVacuityWitnesses

end Papers.arxiv_2609_29422
