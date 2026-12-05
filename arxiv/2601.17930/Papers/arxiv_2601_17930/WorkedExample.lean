module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17930.GroverRudolph

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.1 Worked Three-Qubit Example

Formalization of the concrete three-qubit worked example from Section 5.1
(`subsec:numerical_example`) of Falco, Falco-Pomares, and Matthies, *A Rigorous and
Self-Contained Proof of the Grover-Rudolph State Preparation Algorithm* (`arXiv:2601.17930v2`).

## Main declarations

- `tentDensity`: piecewise-linear tent density `ϱ(x) = 4x` on `[0, 1/2]` and `ϱ(x) = 4 - 4x` on
  `[1/2, 1]`.
- `tentDensity_nonneg`, `tentDensity_integral_one`: verification that `tentDensity` is nonnegative
  on `[0, 1]` with unit integral.
- `tentDensity_dyadicProb_eq`: exact evaluation of all `8` dyadic probabilities
  `(1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32)` for `n = 3`.
- `tentDensity_angle_empty`, `tentDensity_angle_zero`, `tentDensity_angle_one`,
  `tentDensity_angle_zero_zero`, `tentDensity_angle_one_zero`, `tentDensity_angle_zero_one`,
  `tentDensity_angle_one_one`: exact evaluation of all `7` Grover--Rudolph rotation angles
  (`π/4`, `π/3`, `π/6`, `π/3`, `arccos(√15/6)`, `arccos(√21/6)`, `π/6`).
- `tentDensity_groverRudolph`, `tentDensity_groverRudolph_bornProb`: instantiation of
  `groverRudolph_bornProbMatrix` and `groverRudolph_bornProb` on `tentDensity` for `n = 3`,
  witnessing joint consistency and non-vacuity of the main-theorem hypotheses on a genuine
  non-constant density.

## Source correspondence

- `arXiv:2601.17930v2`, Section 5.1 (`subsec:numerical_example`):
  - Density `ϱ`: `tentDensity`, `tentDensity_nonneg`, `tentDensity_integral_one`.
  - Target probabilities `p_0, ..., p_7`: `tentDensity_dyadicProb_eq`.
  - Stage 1, 2, 3 rotation angles: `tentDensity_angle_empty`, `tentDensity_angle_zero`,
    `tentDensity_angle_one`, `tentDensity_angle_zero_zero`, `tentDensity_angle_one_zero`,
    `tentDensity_angle_zero_one`, `tentDensity_angle_one_one`.
  - Circuit verification (`n = 3`, `7` gates): `tentDensity_groverRudolph`,
    `tentDensity_groverRudolph_bornProb`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2601_17930

/-! ### 1. Piecewise-Linear Tent Density and Dyadic Integrals -/

section TentDensity

/-- Piecewise-linear probability density on `[0, 1]` from Section 5.1:
$\varrho(x) = 4x$ for $x \le 1/2$ and $\varrho(x) = 4 - 4x$ for $x > 1/2$. -/
noncomputable def tentDensity (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 4 * x else 4 - 4 * x

/-- Definitional expansion of `tentDensity`. -/
theorem tentDensity_def (x : ℝ) :
    tentDensity x = if x ≤ 1 / 2 then 4 * x else 4 - 4 * x := rfl

/-- On `[0, 1]`, `tentDensity` is nonnegative. -/
theorem tentDensity_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ tentDensity x := by
  intro x hx
  rw [tentDensity_def]
  split_ifs <;> linarith [hx.1, hx.2]

private theorem tentDensity_eqOn_left :
    Set.EqOn tentDensity (fun x : ℝ ↦ 4 * x) (Set.Icc 0 (1 / 2)) := by
  intro x hx
  rw [tentDensity_def, ite_eq_left hx.2]

private theorem tentDensity_eqOn_right :
    Set.EqOn tentDensity (fun x : ℝ ↦ 4 - 4 * x) (Set.Icc (1 / 2) 1) := by
  intro x hx
  rw [tentDensity_def]
  split_ifs with h
  · have hx_eq : x = 1 / 2 := le_antisymm h hx.1
    subst hx_eq
    ring
  · rfl

private theorem integral_tentDensity_left {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 2) :
    ∫ x in a..b, tentDensity x = 2 * b ^ 2 - 2 * a ^ 2 := by
  have hu : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) (1 / 2) := by
    rw [Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc ha hb
  have hcongr : ∫ x in a..b, tentDensity x = ∫ x in a..b, (4 * x : ℝ) :=
    intervalIntegral.integral_congr (tentDensity_eqOn_left.mono hu)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
    intro x _
    convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ 4 * x) MeasureTheory.volume a b :=
    (by continuity : Continuous (fun x : ℝ ↦ 4 * x)).intervalIntegrable a b
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

private theorem integral_tentDensity_right {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ x in a..b, tentDensity x = (4 * b - 2 * b ^ 2) - (4 * a - 2 * a ^ 2) := by
  have hu : Set.uIcc a b ⊆ Set.Icc (1 / 2 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc ha hb
  have hcongr : ∫ x in a..b, tentDensity x = ∫ x in a..b, (4 - 4 * x : ℝ) :=
    intervalIntegral.integral_congr (tentDensity_eqOn_right.mono hu)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ 4 * t - 2 * t ^ 2) (4 - 4 * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1
      ring
    exact h1.fun_sub h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ 4 - 4 * x) MeasureTheory.volume a b :=
    (by continuity : Continuous (fun x : ℝ ↦ 4 - 4 * x)).intervalIntegrable a b
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]

/-- Total integral of `tentDensity` on `[0, 1]` equals `1`. -/
theorem tentDensity_integral_one : ∫ x in (0 : ℝ)..1, tentDensity x = 1 := by
  have hint1 : IntervalIntegrable tentDensity MeasureTheory.volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((by continuity : Continuous (fun x : ℝ ↦ 4 * x)).integrableOn_Ioc).congr_fun
      (fun x hx ↦ (tentDensity_eqOn_left (Set.Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
  have hint2 : IntervalIntegrable tentDensity MeasureTheory.volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((by continuity : Continuous (fun x : ℝ ↦ 4 - 4 * x)).integrableOn_Ioc).congr_fun
      (fun x hx ↦ (tentDensity_eqOn_right (Set.Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    integral_tentDensity_left le_rfl (by norm_num) le_rfl,
    integral_tentDensity_right le_rfl (by norm_num) le_rfl]
  norm_num

end TentDensity

/-! ### 2. Exact `n = 3` Probabilities and Seven Grover--Rudolph Angles -/

section ExactParameters

/-- Exact `n = 3` dyadic target probabilities for `tentDensity`:
`(1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32)`. -/
theorem tentDensity_dyadicProb_eq (k : Fin 8) :
    dyadicProb tentDensity 3 k =
      (![1 / 32, 3 / 32, 5 / 32, 7 / 32, 7 / 32, 5 / 32, 3 / 32, 1 / 32] k : ℝ) := by
  rw [dyadicProb_eq_intervalIntegral]
  fin_cases k <;> simp only [dyadicPoint_def]
  · rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]; norm_num

private theorem arccos_sqrt_eq_of_cos_sq {θ r : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2)
    (hcos : Real.cos θ ^ 2 = r) :
    Real.arccos (Real.sqrt r) = θ := by
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← hcos, Real.sqrt_sq hcos_nonneg, Real.arccos_cos h0 (by linarith [Real.pi_pos])]

private theorem tentDensity_grAngle_eq {m : ℕ} (w : Fin m → Fin 2)
    {num den : ℝ} (hnum : wordMass tentDensity (Fin.cons 0 w) = num)
    (hden : wordMass tentDensity w = den) (hden_ne : den ≠ 0) :
    grAngle tentDensity w = Real.arccos (Real.sqrt (num / den)) := by
  rw [grAngle_def, hnum, hden, ite_eq_right hden_ne]

/-- Stage-1 rotation angle $\theta_\emptyset = \pi / 4$. -/
theorem tentDensity_angle_empty (w : Fin 0 → Fin 2) :
    grAngle tentDensity w = Real.pi / 4 := by
  rw [grAngle_empty tentDensity_integral_one w,
    integral_tentDensity_left le_rfl (by norm_num) le_rfl]
  refine arccos_sqrt_eq_of_cos_sq (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Stage-2 rotation angle $\theta_0 = \pi / 3$. -/
theorem tentDensity_angle_zero :
    grAngle tentDensity ![0] = Real.pi / 3 := by
  have hden : wordMass tentDensity ![0] = 1 / 2 := by
    rw [wordMass_def]
    have h0 : bitsToNat ![0] = 0 := by decide
    rw [h0]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnum : wordMass tentDensity (Fin.cons 0 ![0]) = 1 / 8 := by
    rw [wordMass_def]
    have h0 : bitsToNat (Fin.cons (0 : Fin 2) ![0]) = 0 := by decide
    rw [h0]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [tentDensity_grAngle_eq ![0] hnum hden (by norm_num)]
  refine arccos_sqrt_eq_of_cos_sq (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.cos_pi_div_three]
  norm_num

/-- Stage-2 rotation angle $\theta_1 = \pi / 6$. -/
theorem tentDensity_angle_one :
    grAngle tentDensity ![1] = Real.pi / 6 := by
  have hden : wordMass tentDensity ![1] = 1 / 2 := by
    rw [wordMass_def]
    have h1 : bitsToNat ![1] = 1 := by decide
    rw [h1]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnum : wordMass tentDensity (Fin.cons 0 ![1]) = 3 / 8 := by
    rw [wordMass_def]
    have h2 : bitsToNat (Fin.cons (0 : Fin 2) ![1]) = 2 := by decide
    rw [h2]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [tentDensity_grAngle_eq ![1] hnum hden (by norm_num)]
  refine arccos_sqrt_eq_of_cos_sq (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Stage-3 rotation angle $\theta_{00} = \pi / 3$. -/
theorem tentDensity_angle_zero_zero :
    grAngle tentDensity ![0, 0] = Real.pi / 3 := by
  have hden : wordMass tentDensity ![0, 0] = 1 / 8 := by
    rw [wordMass_def]
    have h0 : bitsToNat ![0, 0] = 0 := by decide
    rw [h0]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnum : wordMass tentDensity (Fin.cons 0 ![0, 0]) = 1 / 32 := by
    rw [wordMass_def]
    have h0 : bitsToNat (Fin.cons (0 : Fin 2) ![0, 0]) = 0 := by decide
    rw [h0]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [tentDensity_grAngle_eq ![0, 0] hnum hden (by norm_num)]
  refine arccos_sqrt_eq_of_cos_sq (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.cos_pi_div_three]
  norm_num

/-- Stage-3 rotation angle $\theta_{10} = \arccos(\sqrt{15} / 6)$ (for little-endian word
`![1, 0]`, corresponding to dyadic interval `[1/4, 1/2]`). -/
theorem tentDensity_angle_one_zero :
    grAngle tentDensity ![1, 0] = Real.arccos (Real.sqrt 15 / 6) := by
  have hden : wordMass tentDensity ![1, 0] = 3 / 8 := by
    rw [wordMass_def]
    have h1 : bitsToNat ![1, 0] = 1 := by decide
    rw [h1]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnum : wordMass tentDensity (Fin.cons 0 ![1, 0]) = 5 / 32 := by
    rw [wordMass_def]
    have h2 : bitsToNat (Fin.cons (0 : Fin 2) ![1, 0]) = 2 := by decide
    rw [h2]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [tentDensity_grAngle_eq ![1, 0] hnum hden (by norm_num)]
  congr 1
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 15 / 6), div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Stage-3 rotation angle $\theta_{01} = \arccos(\sqrt{21} / 6)$ (for little-endian word
`![0, 1]`, corresponding to dyadic interval `[1/2, 3/4]`). -/
theorem tentDensity_angle_zero_one :
    grAngle tentDensity ![0, 1] = Real.arccos (Real.sqrt 21 / 6) := by
  have hden : wordMass tentDensity ![0, 1] = 3 / 8 := by
    rw [wordMass_def]
    have h2 : bitsToNat ![0, 1] = 2 := by decide
    rw [h2]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnum : wordMass tentDensity (Fin.cons 0 ![0, 1]) = 7 / 32 := by
    rw [wordMass_def]
    have h4 : bitsToNat (Fin.cons (0 : Fin 2) ![0, 1]) = 4 := by decide
    rw [h4]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [tentDensity_grAngle_eq ![0, 1] hnum hden (by norm_num)]
  congr 1
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 21 / 6), div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Stage-3 rotation angle $\theta_{11} = \pi / 6$. -/
theorem tentDensity_angle_one_one :
    grAngle tentDensity ![1, 1] = Real.pi / 6 := by
  have hden : wordMass tentDensity ![1, 1] = 1 / 8 := by
    rw [wordMass_def]
    have h3 : bitsToNat ![1, 1] = 3 := by decide
    rw [h3]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnum : wordMass tentDensity (Fin.cons 0 ![1, 1]) = 3 / 32 := by
    rw [wordMass_def]
    have h6 : bitsToNat (Fin.cons (0 : Fin 2) ![1, 1]) = 6 := by decide
    rw [h6]
    simp only [dyadicPoint_def]
    rw [integral_tentDensity_right (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [tentDensity_grAngle_eq ![1, 1] hnum hden (by norm_num)]
  refine arccos_sqrt_eq_of_cos_sq (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Complete `n = 3` Grover--Rudolph circuit verification on `tentDensity`:
`grCircuit tentDensity 3` is unitary, prepares a valid `8 × 8` density matrix with exact Born
probabilities `![1/32, 3/32, 5/32, 7/32, 7/32, 5/32, 3/32, 1/32]`, and uses `7` controlled
rotations. -/
theorem tentDensity_groverRudolph :
    let U := grCircuit tentDensity 3
    let ρ := U * initialDensity 3 * Uᴴ
    U ∈ Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ ∧
      ρ.IsDensityMatrix ∧
      (∀ k : Fin 8,
        Matrix.bornProb ρ (compProjector (binaryEquiv 3 k)) =
          (![1 / 32, 3 / 32, 5 / 32, 7 / 32, 7 / 32, 5 / 32, 3 / 32, 1 / 32] k : ℝ)) ∧
      grCircuitGateCount 3 = 7 := by
  have hmain := groverRudolph_bornProbMatrix 3 tentDensity tentDensity_nonneg
    tentDensity_integral_one
  refine ⟨hmain.1, hmain.2.1, fun k ↦ ?_, by simpa using hmain.2.2.2⟩
  rw [hmain.2.2.1 k, tentDensity_dyadicProb_eq k]

/-- Hilbert-space Born-rule verification on `QuantumInformation.QubitSpace 3` for `tentDensity`. -/
theorem tentDensity_groverRudolph_bornProb (k : Fin 8) :
    QuantumInformation.bornProb
        (qubitSpaceEquiv 3 (Matrix.toEuclideanLin (grCircuit tentDensity 3) (zeroKet 3)))
        (qubitIndexEquiv 3 (binaryEquiv 3 k)) =
      (![1 / 32, 3 / 32, 5 / 32, 7 / 32, 7 / 32, 5 / 32, 3 / 32, 1 / 32] k : ℝ) := by
  rw [groverRudolph_bornProb 3 tentDensity tentDensity_nonneg tentDensity_integral_one k,
    tentDensity_dyadicProb_eq k]

end ExactParameters

end Papers.arxiv_2601_17930
