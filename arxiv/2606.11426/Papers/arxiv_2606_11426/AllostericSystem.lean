module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stephan, "Sharpness characterizes Hill
   functions", arXiv:2606.11426 (v1), https://arxiv.org/abs/2606.11426v1. Original paper
   copyright (c) 2026 Marc Stephan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11426.SharpnessBasics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2606_11426.HopfieldBarrier

/-!
# Allosteric System with Two Conformations and One Binding Site

Formalization of Section 4 (Application: allosteric system with two conformations) and Example 4.1
of Marc Stephan, *Sharpness characterizes Hill functions*
(`arXiv:2606.11426v1`). For eight rate parameters `k : Fin 8 → ℝ` (where `k 0` corresponds to
$k_1$, ..., `k 7` corresponds to $k_8$), we formalize both the thermodynamic-equilibrium
Michaelis–Menten response `allostericEq` and the non-equilibrium steady-state response
`allostericNe`, prove that the equilibrium response always has absolute sharpness `1 / 4`
while the non-equilibrium response has absolute sharpness at most `1 / 2`, and verify that the
non-equilibrium response for `allostericExampleRates` surpasses `1 / 4` at `x = 1`.

## Main declarations

- **Thermodynamic equilibrium response**:
  `allostericEqA`, `allostericEqB`, `allostericEq`,
  `Papers.arxiv_2606_11426.allostericEqA_pos`, `Papers.arxiv_2606_11426.allostericEqB_pos`,
  `allostericEq_eq_hillFunction`, `allostericEq_eq_rationalResponse`,
  `allostericEq_coeffs`, `abs_semiLogDeriv_allostericEq_le_quarter`,
  `absSharpness_allostericEq_eq_quarter`, `posSharpness_allostericEq_eq_quarter`.
- **Non-equilibrium steady-state response**:
  `allostericNeA`, `allostericNeB`, `allostericNeC`, `allostericNeD`,
  `allostericNe`, `allostericNeA_pos`, `allostericNeB_pos`,
  `Papers.arxiv_2606_11426.allostericNeC_pos`, `Papers.arxiv_2606_11426.allostericNeD_pos`,
  `allostericNe_eq_rationalResponse`, `allostericNe_coeffs`,
  `bddAbove_abs_semiLogDeriv_allostericNe`, `bddAbove_semiLogDeriv_allostericNe`,
  `abs_semiLogDeriv_allostericNe_le_half`, `absSharpness_allostericNe_le_half`.
- **Non-equilibrium counterexample surpassing the Hopfield barrier**:
  `allostericExampleRates`, `allostericExampleRates_pos`,
  `allostericNeA_example`, `allostericNeB_example`, `allostericNeC_example`,
  `Papers.arxiv_2606_11426.allostericNeD_example`, `Papers.arxiv_2606_11426.allostericNe_example`,
  `hasDerivAt_allostericNe_example`, `semiLogDeriv_allostericNe_example`,
  `Papers.arxiv_2606_11426.semiLogDeriv_allostericNe_example_one`,
  `Papers.arxiv_2606_11426.quarter_lt_semiLogDeriv_allostericNe_example_one`,
  `Papers.arxiv_2606_11426.quarter_lt_posSharpness_allostericNe_example`,
  `Papers.arxiv_2606_11426.quarter_lt_absSharpness_allostericNe_example`,
  `allostericEqA_example`, `allostericEqB_example`, `allostericEq_example`,
  `Papers.arxiv_2606_11426.absSharpness_allostericEq_example`,
  `Papers.arxiv_2606_11426.absSharpness_allostericEq_lt_allostericNe_example`.

## Source correspondence

- Section 4 (Application: allosteric system with two conformations): `allostericEqA`,
  `allostericEqB`,
  `allostericEq`, `allostericNeA`, `allostericNeB`, `allostericNeC`,
  `Papers.arxiv_2606_11426.allostericNeD`, `Papers.arxiv_2606_11426.allostericNe`.
- Example 4.1: `Papers.arxiv_2606_11426.allostericExampleRates`,
  `allostericNe_example`, `semiLogDeriv_allostericNe_example`,
  `Papers.arxiv_2606_11426.semiLogDeriv_allostericNe_example_one`,
  `Papers.arxiv_2606_11426.quarter_lt_absSharpness_allostericNe_example`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11426

/-! ### Thermodynamic Equilibrium Response -/

section EquilibriumResponse

/-- Equilibrium coefficient `A = (k₁ / k₇) * (1 + k₂ / k₆)` (in 1-based indexing,
`(k₂ / k₈) * (1 + k₃ / k₇)`) of the two-conformation allosteric system. -/
noncomputable def allostericEqA (k : Fin 8 → ℝ) : ℝ := (k 1 / k 7) * (1 + k 2 / k 6)

/-- Definitional expansion of `Real.allostericEqA`. -/
theorem allostericEqA_def (k : Fin 8 → ℝ) :
    allostericEqA k = (k 1 / k 7) * (1 + k 2 / k 6) := rfl

/-- Equilibrium coefficient `B = 1 + k₄ / k₀` (in 1-based indexing, `1 + k₅ / k₁`)
of the two-conformation allosteric system. -/
noncomputable def allostericEqB (k : Fin 8 → ℝ) : ℝ := 1 + k 4 / k 0

/-- Definitional expansion of `Real.allostericEqB`. -/
theorem allostericEqB_def (k : Fin 8 → ℝ) :
    allostericEqB k = 1 + k 4 / k 0 := rfl

/-- Thermodynamic-equilibrium input-output response `A * x / (B + A * x)` of the
two-conformation allosteric system with one binding site. -/
noncomputable def allostericEq (k : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  allostericEqA k * x / (allostericEqB k + allostericEqA k * x)

/-- Definitional expansion of `Real.allostericEq`. -/
theorem allostericEq_def (k : Fin 8 → ℝ) (x : ℝ) :
    allostericEq k x = allostericEqA k * x / (allostericEqB k + allostericEqA k * x) := rfl

/-- Positivity of `Real.allostericEqA` for positive rate parameters. -/
theorem allostericEqA_pos {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) : 0 < allostericEqA k := by
  rw [allostericEqA_def]
  exact mul_pos (div_pos (hk 1) (hk 7)) (add_pos zero_lt_one (div_pos (hk 2) (hk 6)))

/-- Positivity of `Real.allostericEqB` for positive rate parameters. -/
theorem allostericEqB_pos {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) : 0 < allostericEqB k := by
  rw [allostericEqB_def]
  exact add_pos zero_lt_one (div_pos (hk 4) (hk 0))

/-- For positive rate parameters, `Real.allostericEq k` coincides with the Hill function
`hillFunction (allostericEqB k / allostericEqA k) 1`. -/
theorem allostericEq_eq_hillFunction {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) (x : ℝ) :
    allostericEq k x = hillFunction (allostericEqB k / allostericEqA k) 1 x := by
  rw [allostericEq_def, hillFunction_def, pow_one, pow_one]
  have hA : allostericEqA k ≠ 0 := (allostericEqA_pos hk).ne'
  rw [show allostericEqB k / allostericEqA k + x =
      (allostericEqB k + allostericEqA k * x) / allostericEqA k by field_simp]
  rw [div_div_eq_mul_div, mul_comm x (allostericEqA k)]

/-- Rational-response representation of `Real.allostericEq k` with coefficients
`![0, allostericEqA k]` and `![allostericEqB k, allostericEqA k]`. -/
theorem allostericEq_eq_rationalResponse (k : Fin 8 → ℝ) (x : ℝ) :
    allostericEq k x =
      rationalResponse ![0, allostericEqA k] ![allostericEqB k, allostericEqA k] x := by
  rw [allostericEq_def, rationalResponse_def, eval_polyOfCoeffs, eval_polyOfCoeffs]
  simp [Fin.sum_univ_two]

/-- For positive rate parameters, the rational-response coefficients of `Real.allostericEq k`
satisfy `0 ≤ α i ≤ β i` with nonzero denominator coefficients. -/
theorem allostericEq_coeffs {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    (∀ i : Fin 2, 0 ≤ (![0, allostericEqA k] : Fin 2 → ℝ) i) ∧
      (∀ i : Fin 2, (![0, allostericEqA k] : Fin 2 → ℝ) i ≤
        (![allostericEqB k, allostericEqA k] : Fin 2 → ℝ) i) ∧
      (∃ i : Fin 2, (![allostericEqB k, allostericEqA k] : Fin 2 → ℝ) i ≠ 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ⟨0, (allostericEqB_pos hk).ne'⟩⟩
  · fin_cases i
    · simp
    · exact (allostericEqA_pos hk).le
  · fin_cases i
    · exact (allostericEqB_pos hk).le
    · exact le_rfl

/-- On `[0, ∞)`, the semi-log derivative of `Real.allostericEq k` is bounded in magnitude by
`1 / 4` whenever all rate parameters are positive. -/
theorem abs_semiLogDeriv_allostericEq_le_quarter {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ} (hx : 0 ≤ x) : |semiLogDeriv (allostericEq k) x| ≤ 1 / 4 := by
  have hK : 0 < allostericEqB k / allostericEqA k :=
    div_pos (allostericEqB_pos hk) (allostericEqA_pos hk)
  have hfun : allostericEq k = hillFunction (allostericEqB k / allostericEqA k) 1 :=
    funext (allostericEq_eq_hillFunction hk)
  rw [hfun, abs_of_nonneg (semiLogDeriv_hillFunction_nonneg hK 1 hx)]
  simpa only [Nat.cast_one] using semiLogDeriv_hillFunction_le hK 1 hx

/-- For positive rate parameters, the absolute sharpness of `Real.allostericEq k` is `1 / 4`. -/
theorem absSharpness_allostericEq_eq_quarter {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    absSharpness (allostericEq k) = 1 / 4 := by
  have hK : 0 < allostericEqB k / allostericEqA k :=
    div_pos (allostericEqB_pos hk) (allostericEqA_pos hk)
  rw [absSharpness_congr_Ioi fun x _ ↦ allostericEq_eq_hillFunction hk x,
    absSharpness_hillFunction hK 1]
  norm_num

/-- For positive rate parameters, the positive sharpness of `Real.allostericEq k` is `1 / 4`. -/
theorem posSharpness_allostericEq_eq_quarter {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    posSharpness (allostericEq k) = 1 / 4 := by
  have hK : 0 < allostericEqB k / allostericEqA k :=
    div_pos (allostericEqB_pos hk) (allostericEqA_pos hk)
  rw [posSharpness_congr_Ioi fun x _ ↦ allostericEq_eq_hillFunction hk x]
  have hle : ∀ x > 0, semiLogDeriv (hillFunction (allostericEqB k / allostericEqA k) 1) x ≤ 1 / 4 :=
    fun x hx ↦ by simpa only [Nat.cast_one] using semiLogDeriv_hillFunction_le hK 1 hx.le
  have hbdd : BddAbove
      (semiLogDeriv (hillFunction (allostericEqB k / allostericEqA k) 1) '' Set.Ioi 0) :=
    ⟨1 / 4, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hle x hx⟩
  refine le_antisymm (posSharpness_le hle) (le_posSharpness hbdd hK ?_)
  simpa only [Nat.cast_one] using (semiLogDeriv_hillFunction_self hK 1).ge

end EquilibriumResponse

/-! ### Non-Equilibrium Steady-State Response -/

section NonEquilibriumResponse

/-- Non-equilibrium coefficient `A*` of the two-conformation allosteric system. -/
noncomputable def allostericNeA (k : Fin 8 → ℝ) : ℝ :=
  k 0 * k 1 * k 2 + k 2 * k 4 * k 5 + k 4 * k 5 * k 7 +
    k 0 * k 1 * k 6 + k 4 * k 5 * k 6 + k 0 * k 1 * k 3

/-- Definitional expansion of `Real.allostericNeA`. -/
theorem allostericNeA_def (k : Fin 8 → ℝ) :
    allostericNeA k =
      k 0 * k 1 * k 2 + k 2 * k 4 * k 5 + k 4 * k 5 * k 7 +
        k 0 * k 1 * k 6 + k 4 * k 5 * k 6 + k 0 * k 1 * k 3 := rfl

/-- Non-equilibrium coefficient `B*` of the two-conformation allosteric system. -/
noncomputable def allostericNeB (k : Fin 8 → ℝ) : ℝ := k 1 * k 2 * k 5 + k 1 * k 5 * k 6

/-- Definitional expansion of `Real.allostericNeB`. -/
theorem allostericNeB_def (k : Fin 8 → ℝ) :
    allostericNeB k = k 1 * k 2 * k 5 + k 1 * k 5 * k 6 := rfl

/-- Non-equilibrium coefficient `C*` of the two-conformation allosteric system. -/
noncomputable def allostericNeC (k : Fin 8 → ℝ) : ℝ :=
  k 0 * k 6 * k 7 + k 0 * k 2 * k 3 + k 0 * k 3 * k 7 +
    k 4 * k 6 * k 7 + k 2 * k 3 * k 4 + k 3 * k 4 * k 7

/-- Definitional expansion of `Real.allostericNeC`. -/
theorem allostericNeC_def (k : Fin 8 → ℝ) :
    allostericNeC k =
      k 0 * k 6 * k 7 + k 0 * k 2 * k 3 + k 0 * k 3 * k 7 +
        k 4 * k 6 * k 7 + k 2 * k 3 * k 4 + k 3 * k 4 * k 7 := rfl

/-- Non-equilibrium coefficient `D* = A* + k₁ k₂ k₃ + k₅ k₆ k₇` (in 1-based indexing,
`A* + k₂ k₃ k₄ + k₆ k₇ k₈`) of the two-conformation allosteric system. -/
noncomputable def allostericNeD (k : Fin 8 → ℝ) : ℝ :=
  allostericNeA k + k 1 * k 2 * k 3 + k 5 * k 6 * k 7

/-- Definitional expansion of `Real.allostericNeD`. -/
theorem allostericNeD_def (k : Fin 8 → ℝ) :
    allostericNeD k = allostericNeA k + k 1 * k 2 * k 3 + k 5 * k 6 * k 7 := rfl

/-- Non-equilibrium steady-state input-output response
`(A* x + B* x^2) / (C* + D* x + B* x^2)` of the two-conformation allosteric system. -/
noncomputable def allostericNe (k : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  (allostericNeA k * x + allostericNeB k * x ^ 2) /
    (allostericNeC k + allostericNeD k * x + allostericNeB k * x ^ 2)

/-- Definitional expansion of `Real.allostericNe`. -/
theorem allostericNe_def (k : Fin 8 → ℝ) (x : ℝ) :
    allostericNe k x =
      (allostericNeA k * x + allostericNeB k * x ^ 2) /
        (allostericNeC k + allostericNeD k * x + allostericNeB k * x ^ 2) := rfl

/-- Positivity of `Real.allostericNeA` for positive rate parameters. -/
theorem allostericNeA_pos {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) : 0 < allostericNeA k := by
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  have h4 := hk 4; have h5 := hk 5; have h6 := hk 6; have h7 := hk 7
  rw [allostericNeA_def]; positivity

/-- Positivity of `Real.allostericNeB` for positive rate parameters. -/
theorem allostericNeB_pos {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) : 0 < allostericNeB k := by
  rw [allostericNeB_def]
  exact add_pos (mul_pos (mul_pos (hk 1) (hk 2)) (hk 5)) (mul_pos (mul_pos (hk 1) (hk 5)) (hk 6))

/-- Positivity of `Real.allostericNeC` for positive rate parameters. -/
theorem allostericNeC_pos {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) : 0 < allostericNeC k := by
  have h0 := hk 0; have h2 := hk 2; have h3 := hk 3
  have h4 := hk 4; have h6 := hk 6; have h7 := hk 7
  rw [allostericNeC_def]; positivity

/-- Positivity of `Real.allostericNeD` for positive rate parameters. -/
theorem allostericNeD_pos {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) : 0 < allostericNeD k := by
  rw [allostericNeD_def]
  exact add_pos (add_pos (allostericNeA_pos hk) (mul_pos (mul_pos (hk 1) (hk 2)) (hk 3)))
    (mul_pos (mul_pos (hk 5) (hk 6)) (hk 7))

/-- Rational-response representation of `Real.allostericNe k` with numerator coefficients
`![0, allostericNeA k, allostericNeB k]` and denominator coefficients
`![allostericNeC k, allostericNeD k, allostericNeB k]`. -/
theorem allostericNe_eq_rationalResponse (k : Fin 8 → ℝ) (x : ℝ) :
    allostericNe k x =
      rationalResponse ![0, allostericNeA k, allostericNeB k]
        ![allostericNeC k, allostericNeD k, allostericNeB k] x := by
  rw [allostericNe_def, rationalResponse_def, eval_polyOfCoeffs, eval_polyOfCoeffs]
  simp [Fin.sum_univ_three, add_assoc]

/-- For positive rate parameters, the rational-response coefficients of `Real.allostericNe k`
satisfy `0 ≤ α i ≤ β i` with nonzero denominator coefficients. -/
theorem allostericNe_coeffs {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    (∀ i : Fin 3, 0 ≤ (![0, allostericNeA k, allostericNeB k] : Fin 3 → ℝ) i) ∧
      (∀ i : Fin 3, (![0, allostericNeA k, allostericNeB k] : Fin 3 → ℝ) i ≤
        (![allostericNeC k, allostericNeD k, allostericNeB k] : Fin 3 → ℝ) i) ∧
      (∃ i : Fin 3, (![allostericNeC k, allostericNeD k, allostericNeB k] : Fin 3 → ℝ) i ≠ 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ⟨0, (allostericNeC_pos hk).ne'⟩⟩
  · fin_cases i
    · simp
    · exact (allostericNeA_pos hk).le
    · exact (allostericNeB_pos hk).le
  · fin_cases i
    · exact (allostericNeC_pos hk).le
    · change allostericNeA k ≤ allostericNeD k
      rw [allostericNeD_def]
      linarith [mul_pos (mul_pos (hk 1) (hk 2)) (hk 3), mul_pos (mul_pos (hk 5) (hk 6)) (hk 7)]
    · exact le_rfl

/-- Boundedness above of `|semiLogDeriv (allostericNe k) x|` on `(0, ∞)` for positive rates. -/
theorem bddAbove_abs_semiLogDeriv_allostericNe {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    BddAbove ((fun x ↦ |semiLogDeriv (allostericNe k) x|) '' Set.Ioi 0) := by
  obtain ⟨hα, hαβ, hβ_ne⟩ := allostericNe_coeffs hk
  have hfun : allostericNe k =
      rationalResponse ![0, allostericNeA k, allostericNeB k]
        ![allostericNeC k, allostericNeD k, allostericNeB k] :=
    funext (allostericNe_eq_rationalResponse k)
  rw [hfun]
  exact bddAbove_abs_semiLogDeriv_rationalResponse _ _
    (fun i ↦ (hα i).trans (hαβ i)) hβ_ne fun i hi ↦ le_antisymm (hi ▸ hαβ i) (hα i)

/-- Boundedness above of `semiLogDeriv (allostericNe k) x` on `(0, ∞)` for positive rates. -/
theorem bddAbove_semiLogDeriv_allostericNe {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    BddAbove (semiLogDeriv (allostericNe k) '' Set.Ioi 0) := by
  obtain ⟨hα, hαβ, hβ_ne⟩ := allostericNe_coeffs hk
  have hfun : allostericNe k =
      rationalResponse ![0, allostericNeA k, allostericNeB k]
        ![allostericNeC k, allostericNeD k, allostericNeB k] :=
    funext (allostericNe_eq_rationalResponse k)
  rw [hfun]
  exact bddAbove_semiLogDeriv_rationalResponse _ _
    (fun i ↦ (hα i).trans (hαβ i)) hβ_ne fun i hi ↦ le_antisymm (hi ▸ hαβ i) (hα i)

/-- For positive rate parameters, the semi-log derivative of `Real.allostericNe k` on `(0, ∞)`
is bounded in magnitude by `1 / 2`. -/
theorem abs_semiLogDeriv_allostericNe_le_half {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ} (hx : 0 < x) : |semiLogDeriv (allostericNe k) x| ≤ 1 / 2 := by
  obtain ⟨hα, hαβ, hβ_ne⟩ := allostericNe_coeffs hk
  have hbound := semiLogDeriv_mem_Icc_of_eqOn_rationalResponse
    ![0, allostericNeA k, allostericNeB k] ![allostericNeC k, allostericNeD k, allostericNeB k]
    (fun y _ ↦ allostericNe_eq_rationalResponse k y) hα hαβ hβ_ne hx
  norm_num at hbound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For positive rate parameters, the absolute sharpness of `Real.allostericNe k` is at most
`1 / 2`. -/
theorem absSharpness_allostericNe_le_half {k : Fin 8 → ℝ} (hk : ∀ i, 0 < k i) :
    absSharpness (allostericNe k) ≤ 1 / 2 :=
  absSharpness_le fun _ hx ↦ abs_semiLogDeriv_allostericNe_le_half hk hx

end NonEquilibriumResponse

/-! ### Non-Equilibrium Counterexample Surpassing `1 / 4` -/

section Counterexample

/-- Explicit rate parameters `![1, 2, 1, 1, 10, 1, 1, 1]` exhibiting non-equilibrium sharpness
strictly exceeding `1 / 4`. -/
noncomputable def allostericExampleRates : Fin 8 → ℝ := ![1, 2, 1, 1, 10, 1, 1, 1]

/-- Definitional expansion of `Real.allostericExampleRates`. -/
theorem allostericExampleRates_def :
    allostericExampleRates = ![1, 2, 1, 1, 10, 1, 1, 1] := rfl

/-- All coordinates of `Real.allostericExampleRates` are strictly positive. -/
theorem allostericExampleRates_pos : ∀ i, 0 < allostericExampleRates i := by
  intro i
  fin_cases i <;> norm_num [allostericExampleRates_def]

/-- Exact value `allostericNeA allostericExampleRates = 36`. -/
theorem allostericNeA_example : allostericNeA allostericExampleRates = 36 := by
  rw [allostericNeA_def, allostericExampleRates_def]; norm_num

/-- Exact value `allostericNeB allostericExampleRates = 4`. -/
theorem allostericNeB_example : allostericNeB allostericExampleRates = 4 := by
  rw [allostericNeB_def, allostericExampleRates_def]; norm_num

/-- Exact value `allostericNeC allostericExampleRates = 33`. -/
theorem allostericNeC_example : allostericNeC allostericExampleRates = 33 := by
  rw [allostericNeC_def, allostericExampleRates_def]; norm_num

/-- Exact value `allostericNeD allostericExampleRates = 39`. -/
theorem allostericNeD_example : allostericNeD allostericExampleRates = 39 := by
  rw [allostericNeD_def, allostericNeA_example, allostericExampleRates_def]; norm_num

/-- Closed-form expression for `Real.allostericNe Real.allostericExampleRates`. -/
theorem allostericNe_example (x : ℝ) :
    allostericNe allostericExampleRates x = (36 * x + 4 * x ^ 2) / (33 + 39 * x + 4 * x ^ 2) := by
  rw [allostericNe_def, allostericNeA_example, allostericNeB_example,
    allostericNeC_example, allostericNeD_example]

/-- Derivative of `Real.allostericNe Real.allostericExampleRates` wherever
`4 * x ^ 2 + 39 * x + 33 ≠ 0`. -/
theorem hasDerivAt_allostericNe_example {x : ℝ} (hx : 4 * x ^ 2 + 39 * x + 33 ≠ 0) :
    HasDerivAt (allostericNe allostericExampleRates)
      (12 * (x ^ 2 + 22 * x + 99) / (4 * x ^ 2 + 39 * x + 33) ^ 2) x := by
  have hfun : allostericNe allostericExampleRates =
      fun y : ℝ ↦ (36 * y + 4 * y ^ 2) / (33 + 39 * y + 4 * y ^ 2) :=
    funext allostericNe_example
  rw [hfun]
  have hnum : HasDerivAt (fun y : ℝ ↦ 36 * y + 4 * y ^ 2) (36 + 8 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 36 * y) 36 x := by
      simpa using (hasDerivAt_id x).const_mul 36
    have h2 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (4 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul 4)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun y : ℝ ↦ 33 + 39 * y + 4 * y ^ 2) (39 + 8 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (33 : ℝ) + 39 * y) 39 x := by
      simpa using (hasDerivAt_const x (33 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 39)
    have h2 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (4 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul 4)
    exact (h1.fun_add h2).congr_deriv (by ring)
  exact (hnum.fun_div hden fun h ↦ hx (by linear_combination h)).congr_deriv (by ring)

/-- Closed-form semi-log derivative of `Real.allostericNe Real.allostericExampleRates`
for `x > 0`. -/
theorem semiLogDeriv_allostericNe_example {x : ℝ} (hx : 0 < x) :
    semiLogDeriv (allostericNe allostericExampleRates) x =
      12 * (x ^ 3 + 22 * x ^ 2 + 99 * x) / (4 * x ^ 2 + 39 * x + 33) ^ 2 := by
  rw [semiLogDeriv_def, (hasDerivAt_allostericNe_example (by positivity)).deriv]
  ring

/-- Evaluation of `semiLogDeriv (allostericNe allostericExampleRates)` at `x = 1`. -/
theorem semiLogDeriv_allostericNe_example_one :
    semiLogDeriv (allostericNe allostericExampleRates) 1 = 12 * 122 / 76 ^ 2 := by
  rw [semiLogDeriv_allostericNe_example zero_lt_one]
  norm_num

/-- At `x = 1`, the semi-log derivative of `Real.allostericNe Real.allostericExampleRates`
strictly exceeds `1 / 4`. -/
theorem quarter_lt_semiLogDeriv_allostericNe_example_one :
    (1 / 4 : ℝ) < semiLogDeriv (allostericNe allostericExampleRates) 1 := by
  rw [semiLogDeriv_allostericNe_example_one]
  norm_num

/-- Positive sharpness of `Real.allostericNe Real.allostericExampleRates` strictly exceeds
`1 / 4`. -/
theorem quarter_lt_posSharpness_allostericNe_example :
    (1 / 4 : ℝ) < posSharpness (allostericNe allostericExampleRates) :=
  quarter_lt_semiLogDeriv_allostericNe_example_one.trans_le
    (semiLogDeriv_le_posSharpness
      (bddAbove_semiLogDeriv_allostericNe allostericExampleRates_pos) zero_lt_one)

/-- Absolute sharpness of `Real.allostericNe Real.allostericExampleRates` strictly exceeds
`1 / 4`. -/
theorem quarter_lt_absSharpness_allostericNe_example :
    (1 / 4 : ℝ) < absSharpness (allostericNe allostericExampleRates) :=
  (quarter_lt_semiLogDeriv_allostericNe_example_one.trans_le (le_abs_self _)).trans_le
    (abs_semiLogDeriv_le_absSharpness
      (bddAbove_abs_semiLogDeriv_allostericNe allostericExampleRates_pos) zero_lt_one)

/-- Exact value `allostericEqA allostericExampleRates = 4`. -/
theorem allostericEqA_example : allostericEqA allostericExampleRates = 4 := by
  rw [allostericEqA_def, allostericExampleRates_def]; norm_num

/-- Exact value `allostericEqB allostericExampleRates = 11`. -/
theorem allostericEqB_example : allostericEqB allostericExampleRates = 11 := by
  rw [allostericEqB_def, allostericExampleRates_def]; norm_num

/-- Closed-form expression for `Real.allostericEq Real.allostericExampleRates`. -/
theorem allostericEq_example (x : ℝ) :
    allostericEq allostericExampleRates x = 4 * x / (11 + 4 * x) := by
  rw [allostericEq_def, allostericEqA_example, allostericEqB_example]

/-- Absolute sharpness of `Real.allostericEq Real.allostericExampleRates` equals `1 / 4`. -/
theorem absSharpness_allostericEq_example :
    absSharpness (allostericEq allostericExampleRates) = 1 / 4 :=
  absSharpness_allostericEq_eq_quarter allostericExampleRates_pos

/-- For `Real.allostericExampleRates`, the non-equilibrium response has strictly greater absolute
sharpness than the thermodynamic-equilibrium response. -/
theorem absSharpness_allostericEq_lt_allostericNe_example :
    absSharpness (allostericEq allostericExampleRates) <
      absSharpness (allostericNe allostericExampleRates) := by
  rw [absSharpness_allostericEq_example]
  exact quarter_lt_absSharpness_allostericNe_example

end Counterexample

end Papers.arxiv_2606_11426
