module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Sangjin Lee, Kyunghyun Baek,
   "Dual channel multi-product formulas", arXiv:2602.01713v1, https://arxiv.org/abs/2602.01713v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01713.Defs
public import Papers.arxiv_2602_01713.LogExpansion
public import Papers.arxiv_2602_01713.MPF
public import Papers.arxiv_2602_01713.ProductFormulas
public import Papers.arxiv_2602_01713.SpinModels
public import Papers.arxiv_2602_01713.Vandermonde

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples for Formalization Notes

This module provides compiling counterexample theorems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) supporting the `## Formalization Notes` section
of `Papers/arxiv-2602.01713/README.md` for Seung Park, Sangjin Lee, and Kyunghyun Baek,
*"Dual channel multi-product formulas"* (`arXiv:2602.01713`).

## Main definitions

* `asymSecondOrderPF`: an explicit 4-exponential non-symmetric 2nd-order product formula for
  `pauliXOp + pauliZOp`.
* `literalDualExps`: literal exponent schedule as written in Section 3 Eq. `eq:vander_dual`
  (`main.tex` line 134, final-row exponent `-2K + α - 1`).
* `literalRegularExps`: literal exponent schedule as written in Appendix A.1 Eq. `eq:vander`
  (`main.tex` line 287, final-row exponent `-(K - 1)`).

## Main results

* `asymSecondOrderPF_isProductFormula`: verifies `IsProductFormula (pauliXOp + pauliZOp) 2`.
* `counterexample_dcmpf_even_order_not_alpha_plus_2K`: shows that for even `α = 2` and `K = 1`,
  `dcmpfOperator asymSecondOrderPF ![1] ![1] t - U(t)` fails to be `O(t^4)` (`t^(α + 2K)`),
  confirming the odd-`α` restriction stated in Appendix B (`main.tex` lines 343, 355) and
  omitted in Section 3 (`main.tex` lines 121–140).
* `counterexample_literal_vander_dual_singular` and
  `counterexample_literal_vander_dual_fails_order`: show that the literal final-row exponent
  `-2K + α - 1` in Eq. `eq:vander_dual` (`main.tex` line 134) yields a singular matrix at
  `(α, K) = (3, 3)` and fails `O(t^7)` on `firstOrderPF [pauliXOp, pauliZOp]` at
  `(α, K) = (1, 3)`, `n = ![1, 2, 3]`.
* `counterexample_literal_vander_regular_singular`: shows that the literal final-row exponent
  `-(K - 1)` in Eq. `eq:vander` (`main.tex` line 287) yields a singular matrix at
  `(α, K) = (2, 3)`.
* `counterexample_eq_temp_extra_factor`: shows that the extra left `exp(i t H)` factor in
  Appendix A.1 Eq. `eq:temp` (`main.tex` line 257) disagrees at `O(t^3)` with
  `exp(-i t H + i t^2 E) - exp(-i t H)`.
-/

public section

open Filter Topology Asymptotics Finset
open scoped BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2602_01713

/-! ### Taylor-coefficient helpers on `QubitOp` -/

private lemma pfCoeff_dualChannel_eq {A : Type*} [CStarAlgebra A] {f : ℝ → A}
    (hf : AnalyticAt ℝ f 0) (q : ℕ) :
    pfCoeff (dualChannel f) q = (-1 : ℝ) ^ q • star (pfCoeff f q) := by
  have heq : dualChannel f = fun t : ℝ ↦ star (f ((-1 : ℝ) * t)) := by
    funext t
    simp [dualChannel_apply]
  rw [heq]
  have hneg : AnalyticAt ℝ (fun t : ℝ ↦ f ((-1 : ℝ) * t)) 0 :=
    (by simpa using hf : AnalyticAt ℝ f ((-1 : ℝ) * 0)).comp
      (((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
  have hstar := pfCoeff_clm_comp (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap hneg q
  change pfCoeff (fun t : ℝ ↦ star (f ((-1 : ℝ) * t))) q = _ at hstar
  rw [hstar, pfCoeff_comp_mul hf (-1) q]
  simp

private lemma pfCoeff_pauli_exp {P : QubitOp} (hP2 : P * P = 1) (a : ℝ) :
    pfCoeff (fun t ↦ timeEvolution P (a * t)) 0 = (1 : QubitOp) ∧
    pfCoeff (fun t ↦ timeEvolution P (a * t)) 1 = (-(Complex.I * (a : ℂ))) • P ∧
    pfCoeff (fun t ↦ timeEvolution P (a * t)) 2 = ((-(a : ℂ) ^ 2 / 2 : ℂ)) • (1 : QubitOp) ∧
    pfCoeff (fun t ↦ timeEvolution P (a * t)) 3 =
      ((Complex.I * (a : ℂ) ^ 3 / 6 : ℂ)) • P ∧
    pfCoeff (fun t ↦ timeEvolution P (a * t)) 4 = (((a : ℂ) ^ 4 / 24 : ℂ)) • (1 : QubitOp) ∧
    pfCoeff (fun t ↦ timeEvolution P (a * t)) 5 =
      ((-(Complex.I * (a : ℂ) ^ 5) / 120 : ℂ)) • P := by
  have hP2' : P ^ 2 = 1 := by rw [sq, hP2]
  have hP3 : P ^ 3 = P := by rw [pow_succ, hP2', one_mul]
  have hP4 : P ^ 4 = 1 := by rw [pow_succ, hP3, hP2]
  have hP5 : P ^ 5 = P := by rw [pow_succ, hP4, one_mul]
  have hbase : ∀ q : ℕ, pfCoeff (fun t ↦ timeEvolution P (a * t)) q =
      ((a ^ q * ((q.factorial : ℝ)⁻¹)) : ℂ) • ((-Complex.I) ^ q • P ^ q) := by
    intro q
    rw [pfCoeff_comp_mul (timeEvolution_analyticAt P 0) a q, pfCoeff_timeEvolution, smul_smul,
      ← Complex.coe_smul, ← neg_smul, smul_pow]
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbase 0]; simp
  · rw [hbase 1, pow_one, pow_one, smul_smul]
    congr 1; push_cast; norm_num; ring
  · rw [hbase 2, hP2', smul_smul]
    congr 1
    have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [hI2]; push_cast; norm_num; ring
  · rw [hbase 3, hP3, smul_smul]
    congr 1
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    rw [hI3]; push_cast; norm_num; ring
  · rw [hbase 4, hP4, smul_smul]
    congr 1
    have hI4 : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; ring
    rw [hI4]; push_cast; norm_num; ring
  · rw [hbase 5, hP5, smul_smul]
    congr 1
    have hI5 : (-Complex.I) ^ 5 = -Complex.I := by
      calc (-Complex.I) ^ 5 = -((Complex.I ^ 2) ^ 2 * Complex.I) := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [hI5]; push_cast; norm_num; ring

private lemma pfCoeff_XZ_exp :
    pfCoeff (timeEvolution (pauliXOp + pauliZOp)) 0 = (1 : QubitOp) ∧
    pfCoeff (timeEvolution (pauliXOp + pauliZOp)) 1 = (-Complex.I) • (pauliXOp + pauliZOp) ∧
    pfCoeff (timeEvolution (pauliXOp + pauliZOp)) 2 = (-1 : ℂ) • (1 : QubitOp) ∧
    pfCoeff (timeEvolution (pauliXOp + pauliZOp)) 3 =
      ((Complex.I / 3 : ℂ)) • (pauliXOp + pauliZOp) ∧
    pfCoeff (timeEvolution (pauliXOp + pauliZOp)) 5 =
      ((-(Complex.I / 30) : ℂ)) • (pauliXOp + pauliZOp) := by
  set H : QubitOp := pauliXOp + pauliZOp
  have hH2 : H ^ 2 = (2 : ℂ) • (1 : QubitOp) := pauliXOp_add_pauliZOp_sq
  have hH3 : H ^ 3 = (2 : ℂ) • H := by rw [pow_succ, hH2, smul_mul_assoc, one_mul]
  have hH4 : H ^ 4 = (4 : ℂ) • (1 : QubitOp) := by
    rw [pow_succ, hH3, smul_mul_assoc, ← sq, hH2, smul_smul]; norm_num
  have hH5 : H ^ 5 = (4 : ℂ) • H := by rw [pow_succ, hH4, smul_mul_assoc, one_mul]
  have hbase : ∀ q : ℕ, pfCoeff (timeEvolution H) q =
      (((q.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((-Complex.I) ^ q • H ^ q) := by
    intro q
    rw [pfCoeff_timeEvolution, ← Complex.coe_smul, ← neg_smul, smul_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [pfCoeff_timeEvolution]
  · rw [hbase 1, pow_one, pow_one, smul_smul]; simp
  · rw [hbase 2, hH2, smul_smul, smul_smul]
    congr 1
    have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [hI2]; norm_num
  · rw [hbase 3, hH3, smul_smul, smul_smul]
    congr 1
    have hI3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    rw [hI3]; norm_num; ring
  · rw [hbase 5, hH5, smul_smul, smul_smul]
    congr 1
    have hI5 : (-Complex.I) ^ 5 = -Complex.I := by
      calc (-Complex.I) ^ 5 = -((Complex.I ^ 2) ^ 2 * Complex.I) := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [hI5]; norm_num; ring

private lemma pfCoeff_pair_XZ (a b : ℝ) :
    let f : ℝ → QubitOp := fun t ↦ timeEvolution pauliXOp (a * t) * timeEvolution pauliZOp (b * t)
    pfCoeff f 0 = (1 : QubitOp) ∧
    pfCoeff f 1 = (-(Complex.I * (a : ℂ))) • pauliXOp + (-(Complex.I * (b : ℂ))) • pauliZOp ∧
    pfCoeff f 2 = ((-(a : ℂ) ^ 2 / 2 - (b : ℂ) ^ 2 / 2 : ℂ)) • (1 : QubitOp) +
      ((-(a : ℂ) * (b : ℂ) : ℂ)) • (pauliXOp * pauliZOp) ∧
    pfCoeff f 3 =
      ((Complex.I * ((a : ℂ) ^ 3 / 6) + Complex.I * ((a : ℂ) * (b : ℂ) ^ 2 / 2) : ℂ)) • pauliXOp +
      ((Complex.I * ((b : ℂ) ^ 3 / 6) + Complex.I * ((a : ℂ) ^ 2 * (b : ℂ) / 2) : ℂ)) •
        pauliZOp := by
  intro f
  have hXa : AnalyticAt ℝ (fun t : ℝ ↦ timeEvolution pauliXOp (a * t)) 0 :=
    (by simpa using timeEvolution_analyticAt pauliXOp 0 :
      AnalyticAt ℝ (timeEvolution pauliXOp) (a * 0)).comp
      ((a • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
  have hZb : AnalyticAt ℝ (fun t : ℝ ↦ timeEvolution pauliZOp (b * t)) 0 :=
    (by simpa using timeEvolution_analyticAt pauliZOp 0 :
      AnalyticAt ℝ (timeEvolution pauliZOp) (b * 0)).comp
      ((b • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
  have hX := pfCoeff_pauli_exp pauliXOp_mul_self a
  have hZ := pfCoeff_pauli_exp pauliZOp_mul_self b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pfCoeff_mul hXa hZb 0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hX.1, hZ.1,
      one_mul]
  · rw [pfCoeff_mul hXa hZb 1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [Nat.zero_add, hX.1, hX.2.1, hZ.1, hZ.2.1, one_mul, mul_one]
    abel
  · rw [pfCoeff_mul hXa hZb 2, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, hX.1, hX.2.1, hX.2.2.1, hZ.1, hZ.2.1, hZ.2.2.1,
      one_mul, mul_one, smul_mul_smul_comm]
    have hI2 : -(Complex.I * (a : ℂ)) * -(Complex.I * (b : ℂ)) = -(a : ℂ) * (b : ℂ) := by
      calc -(Complex.I * (a : ℂ)) * -(Complex.I * (b : ℂ))
          = Complex.I ^ 2 * ((a : ℂ) * (b : ℂ)) := by ring
        _ = -(a : ℂ) * (b : ℂ) := by rw [Complex.I_sq]; ring
    rw [hI2, add_comm ((-(a : ℂ) * (b : ℂ)) • (pauliXOp * pauliZOp)), ← add_assoc, ← add_smul]
    congr 1; congr 1; ring
  · rw [pfCoeff_mul hXa hZb 3, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, one_mul, mul_one, smul_mul_smul_comm]
    have h1 : (-(Complex.I * (a : ℂ)) * (-(b : ℂ) ^ 2 / 2)) =
        Complex.I * ((a : ℂ) * (b : ℂ) ^ 2 / 2) := by ring
    have h2 : ((-(a : ℂ) ^ 2 / 2) * -(Complex.I * (b : ℂ))) =
        Complex.I * ((a : ℂ) ^ 2 * (b : ℂ) / 2) := by ring
    rw [h1, h2]
    have hX_grp :
        ((Complex.I * (a : ℂ) ^ 3 / 6 : ℂ)) • pauliXOp +
          ((Complex.I * ((a : ℂ) * (b : ℂ) ^ 2 / 2) : ℂ)) • pauliXOp =
        ((Complex.I * ((a : ℂ) ^ 3 / 6) + Complex.I * ((a : ℂ) * (b : ℂ) ^ 2 / 2) : ℂ)) •
          pauliXOp := by
      rw [← add_smul]; congr 1; ring
    have hZ_grp :
        ((Complex.I * (b : ℂ) ^ 3 / 6 : ℂ)) • pauliZOp +
          ((Complex.I * ((a : ℂ) ^ 2 * (b : ℂ) / 2) : ℂ)) • pauliZOp =
        ((Complex.I * ((b : ℂ) ^ 3 / 6) + Complex.I * ((a : ℂ) ^ 2 * (b : ℂ) / 2) : ℂ)) •
          pauliZOp := by
      rw [← add_smul]; congr 1; ring
    rw [← hX_grp, ← hZ_grp]
    abel

/-! ### Counterexample 1: Even `α` in Section 3 `eq:mpf_dual_basic` (`main.tex` lines 121–140) -/

/-- Explicit 4-exponential regular (non-symmetric) 2nd-order product formula for
`pauliXOp + pauliZOp`:
`T(t) = e^{-i (t/4) σ_x} e^{-i (2t/3) σ_z} e^{-i (3t/4) σ_x} e^{-i (t/3) σ_z}`. -/
def asymSecondOrderPF (t : ℝ) : QubitOp :=
  (timeEvolution pauliXOp ((1 / 4 : ℝ) * t) * timeEvolution pauliZOp ((2 / 3 : ℝ) * t)) *
    (timeEvolution pauliXOp ((3 / 4 : ℝ) * t) * timeEvolution pauliZOp ((1 / 3 : ℝ) * t))

private lemma asymSecondOrderPF_analyticAt : AnalyticAt ℝ asymSecondOrderPF 0 := by
  have hmk : ∀ (P : QubitOp) (a : ℝ), AnalyticAt ℝ (fun t : ℝ ↦ timeEvolution P (a * t)) 0 :=
    fun P a ↦ (by simpa using timeEvolution_analyticAt P 0 :
      AnalyticAt ℝ (timeEvolution P) (a * 0)).comp
      ((a • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
  exact ((hmk pauliXOp (1 / 4)).mul (hmk pauliZOp (2 / 3))).mul
    ((hmk pauliXOp (3 / 4)).mul (hmk pauliZOp (1 / 3)))

private lemma asymSecondOrderPF_pfCoeffs :
    pfCoeff asymSecondOrderPF 0 = (1 : QubitOp) ∧
    pfCoeff asymSecondOrderPF 1 = (-Complex.I) • (pauliXOp + pauliZOp) ∧
    pfCoeff asymSecondOrderPF 2 = (-1 : ℂ) • (1 : QubitOp) ∧
    pfCoeff asymSecondOrderPF 3 =
      ((Complex.I / 3 : ℂ)) • pauliXOp + ((Complex.I * 5 / 12 : ℂ)) • pauliZOp := by
  let g₁ : ℝ → QubitOp := fun t ↦
    timeEvolution pauliXOp ((1 / 4 : ℝ) * t) * timeEvolution pauliZOp ((2 / 3 : ℝ) * t)
  let g₂ : ℝ → QubitOp := fun t ↦
    timeEvolution pauliXOp ((3 / 4 : ℝ) * t) * timeEvolution pauliZOp ((1 / 3 : ℝ) * t)
  have hmk : ∀ (P : QubitOp) (a : ℝ), AnalyticAt ℝ (fun t : ℝ ↦ timeEvolution P (a * t)) 0 :=
    fun P a ↦ (by simpa using timeEvolution_analyticAt P 0 :
      AnalyticAt ℝ (timeEvolution P) (a * 0)).comp
      ((a • ContinuousLinearMap.id ℝ ℝ).analyticAt 0)
  have hg₁_an : AnalyticAt ℝ g₁ 0 := (hmk pauliXOp (1 / 4)).mul (hmk pauliZOp (2 / 3))
  have hg₂_an : AnalyticAt ℝ g₂ 0 := (hmk pauliXOp (3 / 4)).mul (hmk pauliZOp (1 / 3))
  have h1 := pfCoeff_pair_XZ (1 / 4) (2 / 3)
  have h2 := pfCoeff_pair_XZ (3 / 4) (1 / 3)
  change pfCoeff g₁ 0 = _ ∧ pfCoeff g₁ 1 = _ ∧ pfCoeff g₁ 2 = _ ∧ pfCoeff g₁ 3 = _ at h1
  change pfCoeff g₂ 0 = _ ∧ pfCoeff g₂ 1 = _ ∧ pfCoeff g₂ 2 = _ ∧ pfCoeff g₂ 3 = _ at h2
  have hXZ_X : (pauliXOp * pauliZOp) * pauliXOp = -pauliZOp := by
    rw [mul_assoc, pauliZOp_mul_pauliXOp, mul_neg, ← mul_assoc, pauliXOp_mul_self, one_mul]
  have hXZ_Z : (pauliXOp * pauliZOp) * pauliZOp = pauliXOp := by
    rw [mul_assoc, pauliZOp_mul_self, mul_one]
  have hX_XZ : pauliXOp * (pauliXOp * pauliZOp) = pauliZOp := by
    rw [← mul_assoc, pauliXOp_mul_self, one_mul]
  have hZ_XZ : pauliZOp * (pauliXOp * pauliZOp) = -pauliXOp := by
    rw [← mul_assoc, pauliZOp_mul_pauliXOp, neg_mul, mul_assoc, pauliZOp_mul_self, mul_one]
  have heq : asymSecondOrderPF = fun t ↦ g₁ t * g₂ t := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq, pfCoeff_mul hg₁_an hg₂_an 0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      h1.1, h2.1, one_mul]
  · rw [heq, pfCoeff_mul hg₁_an hg₂_an 1, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, h1.1, h1.2.1, h2.1, h2.2.1, one_mul, mul_one]
    rw [smul_add]
    have hX : (-(Complex.I * ((1 / 4 : ℝ) : ℂ))) • pauliXOp +
        (-(Complex.I * ((3 / 4 : ℝ) : ℂ))) • pauliXOp = (-Complex.I) • pauliXOp := by
      rw [← add_smul]; congr 1; push_cast; ring
    have hZ : (-(Complex.I * ((2 / 3 : ℝ) : ℂ))) • pauliZOp +
        (-(Complex.I * ((1 / 3 : ℝ) : ℂ))) • pauliZOp = (-Complex.I) • pauliZOp := by
      rw [← add_smul]; congr 1; push_cast; ring
    rw [← hX, ← hZ]; abel
  · rw [heq, pfCoeff_mul hg₁_an hg₂_an 2, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1, h2.2.2.1,
      one_mul, mul_one, add_mul, mul_add, smul_mul_smul_comm, pauliXOp_mul_self, pauliZOp_mul_self,
      pauliZOp_mul_pauliXOp, smul_neg]
    have c1 : -(Complex.I * ((1 / 4 : ℝ) : ℂ)) * -(Complex.I * ((3 / 4 : ℝ) : ℂ)) = -3 / 16 := by
      calc _ = Complex.I ^ 2 * (3 / 16) := by push_cast; ring
        _ = -3 / 16 := by rw [Complex.I_sq]; ring
    have c2 : -(Complex.I * ((1 / 4 : ℝ) : ℂ)) * -(Complex.I * ((1 / 3 : ℝ) : ℂ)) = -1 / 12 := by
      calc _ = Complex.I ^ 2 * (1 / 12) := by push_cast; ring
        _ = -1 / 12 := by rw [Complex.I_sq]; ring
    have c3 : -(Complex.I * ((2 / 3 : ℝ) : ℂ)) * -(Complex.I * ((3 / 4 : ℝ) : ℂ)) = -1 / 2 := by
      calc _ = Complex.I ^ 2 * (1 / 2) := by push_cast; ring
        _ = -1 / 2 := by rw [Complex.I_sq]; ring
    have c4 : -(Complex.I * ((2 / 3 : ℝ) : ℂ)) * -(Complex.I * ((1 / 3 : ℝ) : ℂ)) = -2 / 9 := by
      calc _ = Complex.I ^ 2 * (2 / 9) := by push_cast; ring
        _ = -2 / 9 := by rw [Complex.I_sq]; ring
    rw [c1, c2, c3, c4, ← neg_smul]
    have hA :
        (((-((3 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((1 / 3 : ℝ) : ℂ) ^ 2 / 2 : ℂ)) • (1 : QubitOp) +
          ((-3 / 16 : ℂ)) • (1 : QubitOp) + ((-2 / 9 : ℂ)) • (1 : QubitOp) +
          (((-((1 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((2 / 3 : ℝ) : ℂ) ^ 2 / 2 : ℂ)) • (1 : QubitOp))) =
        (-1 : ℂ) • (1 : QubitOp) := by
      simp only [← add_smul]; congr 1; push_cast; norm_num
    have hB :
        (((-((3 / 4 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) : ℂ)) • (pauliXOp * pauliZOp) +
          (-(-1 / 2 : ℂ)) • (pauliXOp * pauliZOp) + ((-1 / 12 : ℂ)) • (pauliXOp * pauliZOp) +
          (((-((1 / 4 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ) : ℂ)) • (pauliXOp * pauliZOp))) = 0 := by
      simp only [← add_smul]
      have hz : (-((3 / 4 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) + -(-1 / 2 : ℂ) + (-1 / 12 : ℂ) +
          -((1 / 4 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ)) = 0 := by push_cast; norm_num
      rw [hz, zero_smul]
    calc _ = ((((-((3 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((1 / 3 : ℝ) : ℂ) ^ 2 / 2 : ℂ)) • (1 : QubitOp) +
              ((-3 / 16 : ℂ)) • (1 : QubitOp) + ((-2 / 9 : ℂ)) • (1 : QubitOp) +
              (((-((1 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((2 / 3 : ℝ) : ℂ) ^ 2 / 2 : ℂ)) • (1 : QubitOp))) +
            (((-((3 / 4 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) : ℂ)) • (pauliXOp * pauliZOp) +
              (-(-1 / 2 : ℂ)) • (pauliXOp * pauliZOp) + ((-1 / 12 : ℂ)) • (pauliXOp * pauliZOp) +
              (((-((1 / 4 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ) : ℂ)) • (pauliXOp * pauliZOp)))) := by
          abel
      _ = (-1 : ℂ) • (1 : QubitOp) := by rw [hA, hB, add_zero]
  · rw [heq, pfCoeff_mul hg₁_an hg₂_an 3, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
      h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, one_mul, mul_one, add_mul, mul_add, smul_mul_smul_comm,
      hXZ_X, hXZ_Z, hX_XZ, hZ_XZ, smul_neg]
    have hX_sum :
        ((Complex.I * (((3 / 4 : ℝ) : ℂ) ^ 3 / 6) +
            Complex.I * (((3 / 4 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ) ^ 2 / 2)) • pauliXOp +
          ((-(Complex.I * ((1 / 4 : ℝ) : ℂ))) *
            (-((3 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((1 / 3 : ℝ) : ℂ) ^ 2 / 2)) • pauliXOp +
          -((((-(Complex.I * ((2 / 3 : ℝ) : ℂ))) *
            (-((3 / 4 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ))) • pauliXOp)) +
          ((-((1 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((2 / 3 : ℝ) : ℂ) ^ 2 / 2) *
            (-(Complex.I * ((3 / 4 : ℝ) : ℂ)))) • pauliXOp +
          ((-((1 / 4 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ)) *
            (-(Complex.I * ((1 / 3 : ℝ) : ℂ)))) • pauliXOp +
          (Complex.I * (((1 / 4 : ℝ) : ℂ) ^ 3 / 6) +
            Complex.I * (((1 / 4 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ) ^ 2 / 2)) • pauliXOp) =
        (Complex.I / 3 : ℂ) • pauliXOp := by
      simp only [← neg_smul, ← add_smul]
      congr 1; push_cast; ring
    have hZ_sum :
        ((Complex.I * (((1 / 3 : ℝ) : ℂ) ^ 3 / 6) +
            Complex.I * (((3 / 4 : ℝ) : ℂ) ^ 2 * ((1 / 3 : ℝ) : ℂ) / 2)) • pauliZOp +
          ((-(Complex.I * ((1 / 4 : ℝ) : ℂ))) *
            (-((3 / 4 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ))) • pauliZOp +
          ((-(Complex.I * ((2 / 3 : ℝ) : ℂ))) *
            (-((3 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((1 / 3 : ℝ) : ℂ) ^ 2 / 2)) • pauliZOp +
          ((-((1 / 4 : ℝ) : ℂ) ^ 2 / 2 - ((2 / 3 : ℝ) : ℂ) ^ 2 / 2) *
            (-(Complex.I * ((1 / 3 : ℝ) : ℂ)))) • pauliZOp +
          -((((-( (1 / 4 : ℝ) : ℂ) * ((2 / 3 : ℝ) : ℂ)) *
            (-(Complex.I * ((3 / 4 : ℝ) : ℂ)))) • pauliZOp)) +
          (Complex.I * (((2 / 3 : ℝ) : ℂ) ^ 3 / 6) +
            Complex.I * (((1 / 4 : ℝ) : ℂ) ^ 2 * ((2 / 3 : ℝ) : ℂ) / 2)) • pauliZOp) =
        (Complex.I * 5 / 12 : ℂ) • pauliZOp := by
      simp only [← neg_smul, ← add_smul]
      congr 1; push_cast; ring
    rw [← hX_sum, ← hZ_sum]
    abel

/-- `asymSecondOrderPF` is a genuine 2nd-order unitary real-analytic product formula for
`pauliXOp + pauliZOp`. -/
theorem asymSecondOrderPF_isProductFormula :
    IsProductFormula (pauliXOp + pauliZOp) 2 asymSecondOrderPF where
  analyticAt_zero := asymSecondOrderPF_analyticAt
  mem_unitary t := by
    have h1 := timeEvolution_mem_unitary pauliXOp_isSelfAdjoint ((1 / 4 : ℝ) * t)
    have h2 := timeEvolution_mem_unitary pauliZOp_isSelfAdjoint ((2 / 3 : ℝ) * t)
    have h3 := timeEvolution_mem_unitary pauliXOp_isSelfAdjoint ((3 / 4 : ℝ) * t)
    have h4 := timeEvolution_mem_unitary pauliZOp_isSelfAdjoint ((1 / 3 : ℝ) * t)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) (Submonoid.mul_mem _ h3 h4)
  isBigO_sub := by
    have hdiff : AnalyticAt ℝ
        (fun t : ℝ ↦ asymSecondOrderPF t - timeEvolution (pauliXOp + pauliZOp) t) 0 :=
      asymSecondOrderPF_analyticAt.sub (timeEvolution_analyticAt _ 0)
    refine (isBigO_pow_iff_pfCoeff_eq_zero hdiff 3).mpr fun q hq ↦ ?_
    rw [pfCoeff_sub asymSecondOrderPF_analyticAt (timeEvolution_analyticAt _ 0) q]
    have hT := asymSecondOrderPF_pfCoeffs
    have hU := pfCoeff_XZ_exp
    interval_cases q
    · rw [hT.1, hU.1, sub_self]
    · rw [hT.2.1, hU.2.1, sub_self]
    · rw [hT.2.2.1, hU.2.2.1, sub_self]

/-- **Counterexample 1 (Parity condition `α` odd in Section 3 Eq. `eq:mpf_dual_basic`,
`main.tex` lines 121–140)**: for even order `α = 2`, `K = 1`, `c = ![1]`, `n = ![1]`, the
regular 2nd-order product formula `asymSecondOrderPF` satisfies `SatisfiesDualVandermonde 2 c n`,
yet `dcmpfOperator asymSecondOrderPF ![1] ![1] t - U(t)` is NOT `O(t^4)` (`t^(α + 2K)`),
because its `t^3` Taylor coefficient is `(i / 12) • σ_z ≠ 0`. -/
theorem counterexample_dcmpf_even_order_not_alpha_plus_2K :
    IsProductFormula (pauliXOp + pauliZOp) 2 asymSecondOrderPF ∧
    SatisfiesDualVandermonde 2 (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) ∧
    ¬ ((fun t : ℝ ↦
        dcmpfOperator asymSecondOrderPF (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) t -
          timeEvolution (pauliXOp + pauliZOp) t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4) := by
  refine ⟨asymSecondOrderPF_isProductFormula, ⟨by simp, fun k hk ↦ by omega⟩, ?_⟩
  intro hbig
  have hH : IsSelfAdjoint (pauliXOp + pauliZOp) :=
    pauliXOp_isSelfAdjoint.add pauliZOp_isSelfAdjoint
  have hTbar_an : AnalyticAt ℝ (dualChannel asymSecondOrderPF) 0 :=
    (asymSecondOrderPF_isProductFormula.dualChannel hH).analyticAt_zero
  have hdc_eq : dcmpfOperator asymSecondOrderPF (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) =
      fun t : ℝ ↦ (1 / 2 : ℝ) • (asymSecondOrderPF t + dualChannel asymSecondOrderPF t) := by
    funext t
    simp [dcmpfOperator_eq, foldedPF_eq]
  have hadd_an : AnalyticAt ℝ
      (fun t : ℝ ↦ asymSecondOrderPF t + dualChannel asymSecondOrderPF t) 0 :=
    asymSecondOrderPF_analyticAt.add hTbar_an
  have hdc_an : AnalyticAt ℝ
      (dcmpfOperator asymSecondOrderPF (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ)) 0 := by
    rw [hdc_eq]
    exact (analyticAt_const (v := (1 / 2 : ℝ))).smul hadd_an
  have hdiff_an : AnalyticAt ℝ
      (fun t : ℝ ↦ dcmpfOperator asymSecondOrderPF (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℕ) t -
        timeEvolution (pauliXOp + pauliZOp) t) 0 :=
    hdc_an.sub (timeEvolution_analyticAt _ 0)
  have hzero := pfCoeff_eq_zero_of_isBigO_pow hdiff_an hbig 3 (by norm_num)
  rw [pfCoeff_sub hdc_an (timeEvolution_analyticAt _ 0) 3, hdc_eq,
    pfCoeff_const_smul hadd_an (1 / 2 : ℝ) 3] at hzero
  have hsum2 := pfCoeff_finset_sum (Finset.univ : Finset (Fin 2))
    (f := fun i t ↦ if i = 0 then asymSecondOrderPF t else dualChannel asymSecondOrderPF t)
    (fun i _ ↦ by
      fin_cases i
      · simpa using asymSecondOrderPF_analyticAt
      · simpa using hTbar_an) 3
  have hadd_c : pfCoeff (fun t ↦ asymSecondOrderPF t + dualChannel asymSecondOrderPF t) 3 =
      pfCoeff asymSecondOrderPF 3 + pfCoeff (dualChannel asymSecondOrderPF) 3 := by
    simpa [Fin.sum_univ_two] using hsum2
  rw [hadd_c, pfCoeff_dualChannel_eq asymSecondOrderPF_analyticAt 3,
    asymSecondOrderPF_pfCoeffs.2.2.2, pfCoeff_XZ_exp.2.2.2.1] at hzero
  set v3 : QubitOp :=
    ((Complex.I / 3 : ℂ)) • pauliXOp + ((Complex.I * 5 / 12 : ℂ)) • pauliZOp
  have hstar3 : (-1 : ℝ) ^ 3 • star v3 = v3 := by
    dsimp only [v3]
    rw [star_add, star_smul, star_smul, pauliXOp_isSelfAdjoint.star_eq,
      pauliZOp_isSelfAdjoint.star_eq]
    have hc1 : star (Complex.I / 3 : ℂ) = -(Complex.I / 3) := by simp [div_eq_mul_inv]
    have hc2 : star (Complex.I * 5 / 12 : ℂ) = -(Complex.I * 5 / 12) := by
      simp [div_eq_mul_inv]
    rw [hc1, hc2, neg_smul, neg_smul, ← neg_add]
    have hm1 : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [hm1, neg_one_smul, neg_neg]
  rw [hstar3, ← two_smul ℝ v3, smul_smul] at hzero
  have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [h12, one_smul] at hzero
  have hdiff3 : v3 - ((Complex.I / 3 : ℂ)) • (pauliXOp + pauliZOp) =
      ((Complex.I / 12 : ℂ)) • pauliZOp := by
    dsimp only [v3]
    rw [smul_add, sub_add_eq_sub_sub]
    have hc : ((Complex.I * 5 / 12 : ℂ)) • pauliZOp - ((Complex.I / 3 : ℂ)) • pauliZOp =
        ((Complex.I / 12 : ℂ)) • pauliZOp := by
      rw [← sub_smul]; congr 1; ring
    calc _ = ((Complex.I * 5 / 12 : ℂ)) • pauliZOp - ((Complex.I / 3 : ℂ)) • pauliZOp := by abel
      _ = ((Complex.I / 12 : ℂ)) • pauliZOp := hc
  rw [hdiff3] at hzero
  have hval : (((Complex.I / 12 : ℂ) • pauliZOp) ketZero) false = 0 := by
    rw [hzero]; rfl
  simp only [smul_apply, PiLp.smul_apply, pauliZOp_ketZero, ketZero_false,
    smul_eq_mul, mul_one] at hval
  exact (div_ne_zero Complex.I_ne_zero (by norm_num)) hval

/-! ### Counterexamples 2 & 3: Literal last-row exponents in `eq:vander_dual` and `eq:vander` -/

/-- Literal exponent vector as written in `main.tex` Eq. `eq:vander_dual` (line 134), where
the final row has exponent `2 * K - α + 1` (from `-2K + α - 1`) rather than `α + 2 * K - 3`. -/
def literalDualExps (α K : ℕ) (j : Fin K) : ℕ :=
  if j.val = 0 then 0
  else if j.val + 1 < K then α + 2 * j.val - 1
  else 2 * K - α + 1

/-- **Counterexample 2a (`eq:vander_dual`, `main.tex` line 134)**: at `α = 3, K = 3`, the
literal exponent vector is `(0, 4, 4)` with duplicate rows 1 and 2, so the Vandermonde
matrix has determinant `0` for every choice of folding numbers `n : Fin 3 → ℕ`. -/
theorem counterexample_literal_vander_dual_singular (n : Fin 3 → ℕ) :
    Matrix.det (genVandermonde (literalDualExps 3 3) n) = 0 := by
  refine Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) ?_
  ext k
  simp [genVandermonde_apply, literalDualExps]

/-- Literal exponent vector as written in `main.tex` Eq. `eq:vander` (Appendix A.1, line 287),
where the final row has exponent `K - 1` (from `-(K - 1)`) rather than `α + K - 2`. -/
def literalRegularExps (α K : ℕ) (j : Fin K) : ℕ :=
  if j.val = 0 then 0
  else if j.val + 1 < K then α + j.val - 1
  else K - 1

/-- **Counterexample 3 (`eq:vander`, `main.tex` line 287)**: at `α = 2, K = 3`, the literal
exponent vector is `(0, 2, 2)` with duplicate rows 1 and 2, so the Vandermonde matrix has
determinant `0` for every choice of folding numbers `n : Fin 3 → ℕ`. -/
theorem counterexample_literal_vander_regular_singular (n : Fin 3 → ℕ) :
    Matrix.det (genVandermonde (literalRegularExps 2 3) n) = 0 := by
  refine Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) ?_
  ext k
  simp [genVandermonde_apply, literalRegularExps]

/-- Helper computing the `q = 0..5` Taylor coefficients of `T₁(t) = U_X(t) U_Z(t)`. -/
private lemma firstOrderPF_XZ_pfCoeffs :
    let T₁ : ℝ → QubitOp := firstOrderPF [pauliXOp, pauliZOp]
    pfCoeff T₁ 0 = (1 : QubitOp) ∧
    pfCoeff T₁ 1 = (-Complex.I) • pauliXOp + (-Complex.I) • pauliZOp ∧
    pfCoeff T₁ 2 = (-1 : ℂ) • (1 : QubitOp) + (-1 : ℂ) • (pauliXOp * pauliZOp) ∧
    pfCoeff T₁ 3 = ((Complex.I * 2 / 3 : ℂ)) • (pauliXOp + pauliZOp) ∧
    pfCoeff T₁ 4 = ((1 / 3 : ℂ)) • (1 : QubitOp) + ((1 / 3 : ℂ)) • (pauliXOp * pauliZOp) ∧
    pfCoeff T₁ 5 = ((-(Complex.I * 2 / 15) : ℂ)) • (pauliXOp + pauliZOp) := by
  intro T₁
  have hT₁_eq : T₁ = fun t ↦ timeEvolution pauliXOp ((1 : ℝ) * t) *
      timeEvolution pauliZOp ((1 : ℝ) * t) := by
    funext t; simp [T₁]
  have hpair := pfCoeff_pair_XZ 1 1
  rw [← hT₁_eq] at hpair
  have hXa := timeEvolution_analyticAt pauliXOp 0
  have hZb := timeEvolution_analyticAt pauliZOp 0
  have hX := pfCoeff_pauli_exp pauliXOp_mul_self 1
  have hZ := pfCoeff_pauli_exp pauliZOp_mul_self 1
  have hXeq : (fun t : ℝ ↦ timeEvolution pauliXOp ((1 : ℝ) * t)) = timeEvolution pauliXOp := by
    funext t; simp
  have hZeq : (fun t : ℝ ↦ timeEvolution pauliZOp ((1 : ℝ) * t)) = timeEvolution pauliZOp := by
    funext t; simp
  rw [hXeq] at hX
  rw [hZeq] at hZ
  have hT₁_eq' : T₁ = fun t ↦ timeEvolution pauliXOp t * timeEvolution pauliZOp t := by
    funext t; simp [T₁]
  refine ⟨hpair.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair.2.1]; simp
  · rw [hpair.2.2.1]; norm_num
  · rw [hpair.2.2.2, smul_add]
    congr 1 <;> (congr 1; norm_num; ring)
  · rw [hT₁_eq', pfCoeff_mul hXa hZb 4, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2.1,
      hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, Complex.ofReal_one, one_mul, mul_one,
      smul_mul_smul_comm]
    have hA :
        (((1 : ℂ) ^ 4 / 24 : ℂ)) • (1 : QubitOp) +
        ((-(1 : ℂ) ^ 2 / 2) * (-(1 : ℂ) ^ 2 / 2)) • (1 : QubitOp) +
        (((1 : ℂ) ^ 4 / 24 : ℂ)) • (1 : QubitOp) = ((1 / 3 : ℂ)) • (1 : QubitOp) := by
      rw [← add_smul, ← add_smul]; congr 1; norm_num
    have hB :
        ((-Complex.I) * (Complex.I * (1 : ℂ) ^ 3 / 6)) • (pauliXOp * pauliZOp) +
        ((Complex.I * (1 : ℂ) ^ 3 / 6) * (-Complex.I)) • (pauliXOp * pauliZOp) =
        ((1 / 3 : ℂ)) • (pauliXOp * pauliZOp) := by
      rw [← add_smul]
      congr 1
      calc (-Complex.I) * (Complex.I * (1 : ℂ) ^ 3 / 6) +
            (Complex.I * (1 : ℂ) ^ 3 / 6) * (-Complex.I)
          = -(Complex.I ^ 2) / 3 := by ring
        _ = 1 / 3 := by rw [Complex.I_sq]; ring
    rw [← hA, ← hB]
    abel
  · rw [hT₁_eq', pfCoeff_mul hXa hZb 5, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1,
      hX.2.2.2.2.1, hX.2.2.2.2.2, hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2,
      Complex.ofReal_one, one_mul, mul_one, smul_mul_smul_comm]
    rw [smul_add]
    have hA :
        ((-(Complex.I * (1 : ℂ) ^ 5) / 120)) • pauliXOp +
        ((Complex.I * (1 : ℂ) ^ 3 / 6) * (-(1 : ℂ) ^ 2 / 2)) • pauliXOp +
        ((-Complex.I) * ((1 : ℂ) ^ 4 / 24)) • pauliXOp =
        ((-(Complex.I * 2 / 15) : ℂ)) • pauliXOp := by
      rw [← add_smul, ← add_smul]; congr 1; norm_num; ring
    have hB :
        ((-(Complex.I * (1 : ℂ) ^ 5) / 120)) • pauliZOp +
        ((-(1 : ℂ) ^ 2 / 2) * (Complex.I * (1 : ℂ) ^ 3 / 6)) • pauliZOp +
        (((1 : ℂ) ^ 4 / 24) * (-Complex.I)) • pauliZOp =
        ((-(Complex.I * 2 / 15) : ℂ)) • pauliZOp := by
      rw [← add_smul, ← add_smul]; congr 1; norm_num; ring
    rw [← hA, ← hB]
    abel

/-- Helper showing that `errorCoeffD (logCoeff T₁) 5 4 ≠ 0` for
`T₁ = firstOrderPF [pauliXOp, pauliZOp]`. -/
private lemma errorCoeffD_firstOrderPF_XZ_5_4_ne_zero :
    errorCoeffD (logCoeff (firstOrderPF [pauliXOp, pauliZOp])) 5 4 ≠ 0 := by
  let H : QubitOp := pauliXOp + pauliZOp
  let T₁ : ℝ → QubitOp := firstOrderPF [pauliXOp, pauliZOp]
  have hH : IsSelfAdjoint H := pauliXOp_isSelfAdjoint.add pauliZOp_isSelfAdjoint
  have hT₁ : IsProductFormula H 1 T₁ := by
    have hsum : ([pauliXOp, pauliZOp]).sum = H := by simp [H]
    rw [← hsum]
    refine firstOrderPF_isProductFormula fun K hK ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · exact pauliXOp_isSelfAdjoint
    · exact pauliZOp_isSelfAdjoint
  have havg1 := avg_foldedPF_pfCoeff_eq (le_refl 1) hH hT₁ (le_refl 1) (by omega : 0 < 5)
  have havg2 := avg_foldedPF_pfCoeff_eq (le_refl 1) hH hT₁ (by omega : 1 ≤ 2) (by omega : 0 < 5)
  have hIco5 : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hIco5] at havg1 havg2
  have hcomb :
      pfCoeff (fun t ↦ (1 / 2 : ℝ) • (foldedPF T₁ 1 t + foldedPF (dualChannel T₁) 1 t)) 5 -
        (4 : ℝ) • pfCoeff
          (fun t ↦ (1 / 2 : ℝ) • (foldedPF T₁ 2 t + foldedPF (dualChannel T₁) 2 t)) 5 +
        (3 : ℝ) • pfCoeff (timeEvolution H) 5 =
      (3 / 4 : ℝ) • errorCoeffD (logCoeff T₁) 5 4 := by
    rw [havg1, havg2]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one, inv_one, Nat.cast_ofNat]
    have h1 : (1 + (-1 : ℝ) ^ 1) / 2 = 0 := by norm_num
    have h2 : (1 + (-1 : ℝ) ^ 2) / 2 = 1 := by norm_num
    have h3 : (1 + (-1 : ℝ) ^ 3) / 2 = 0 := by norm_num
    have h4 : (1 + (-1 : ℝ) ^ 4) / 2 = 1 := by norm_num
    simp only [h1, h2, h3, h4, zero_mul, zero_smul, one_mul, one_pow, one_smul, zero_add,
      smul_add, smul_smul]
    have hU : pfCoeff (timeEvolution H) 5 + (3 : ℝ) • pfCoeff (timeEvolution H) 5 -
        (4 : ℝ) • pfCoeff (timeEvolution H) 5 = 0 := by
      nth_rw 1 [← one_smul ℝ (pfCoeff (timeEvolution H) 5)]
      rw [← add_smul, ← sub_smul]
      norm_num
    have hD2 : errorCoeffD (logCoeff T₁) 5 2 -
        ((4 : ℝ) * (2 : ℝ)⁻¹ ^ 2) • errorCoeffD (logCoeff T₁) 5 2 = 0 := by
      have c2 : (4 : ℝ) * (2 : ℝ)⁻¹ ^ 2 = 1 := by norm_num
      rw [c2, one_smul, sub_self]
    have hD4 : errorCoeffD (logCoeff T₁) 5 4 -
        ((4 : ℝ) * (2 : ℝ)⁻¹ ^ 4) • errorCoeffD (logCoeff T₁) 5 4 =
        (3 / 4 : ℝ) • errorCoeffD (logCoeff T₁) 5 4 := by
      nth_rw 1 [← one_smul ℝ (errorCoeffD (logCoeff T₁) 5 4)]
      rw [← sub_smul]
      congr 1; norm_num
    calc _ = (pfCoeff (timeEvolution H) 5 + (3 : ℝ) • pfCoeff (timeEvolution H) 5 -
            (4 : ℝ) • pfCoeff (timeEvolution H) 5) +
          (errorCoeffD (logCoeff T₁) 5 2 -
            ((4 : ℝ) * (2 : ℝ)⁻¹ ^ 2) • errorCoeffD (logCoeff T₁) 5 2) +
          (errorCoeffD (logCoeff T₁) 5 4 -
            ((4 : ℝ) * (2 : ℝ)⁻¹ ^ 4) • errorCoeffD (logCoeff T₁) 5 4) := by abel
      _ = (3 / 4 : ℝ) • errorCoeffD (logCoeff T₁) 5 4 := by
          rw [hU, hD2, hD4, zero_add, zero_add]
  have hc := firstOrderPF_XZ_pfCoeffs
  change pfCoeff T₁ 0 = _ ∧ pfCoeff T₁ 1 = _ ∧ pfCoeff T₁ 2 = _ ∧ pfCoeff T₁ 3 = _ ∧
    pfCoeff T₁ 4 = _ ∧ pfCoeff T₁ 5 = _ at hc
  have hT1_1 : foldedPF T₁ 1 = T₁ := by funext t; simp [foldedPF_eq]
  have hT1bar_1 : foldedPF (dualChannel T₁) 1 = dualChannel T₁ := by funext t; simp [foldedPF_eq]
  have havg1_val :
      pfCoeff (fun t ↦ (1 / 2 : ℝ) • (foldedPF T₁ 1 t + foldedPF (dualChannel T₁) 1 t)) 5 =
      ((-(Complex.I * 2 / 15) : ℂ)) • H := by
    simp only [hT1_1, hT1bar_1]
    have hadd_an : AnalyticAt ℝ (fun t ↦ T₁ t + dualChannel T₁ t) 0 :=
      hT₁.analyticAt_zero.add (hT₁.dualChannel hH).analyticAt_zero
    rw [pfCoeff_const_smul hadd_an (1 / 2 : ℝ) 5]
    have hsum2 := pfCoeff_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun i t ↦ if i = 0 then T₁ t else dualChannel T₁ t)
      (fun i _ ↦ by
        fin_cases i
        · simpa using hT₁.analyticAt_zero
        · simpa using (hT₁.dualChannel hH).analyticAt_zero) 5
    have hadd_c : pfCoeff (fun t ↦ T₁ t + dualChannel T₁ t) 5 =
        pfCoeff T₁ 5 + pfCoeff (dualChannel T₁) 5 := by
      simpa [Fin.sum_univ_two] using hsum2
    rw [hadd_c, pfCoeff_dualChannel_eq hT₁.analyticAt_zero 5, hc.2.2.2.2.2]
    have hst : (-1 : ℝ) ^ 5 • star (((-(Complex.I * 2 / 15) : ℂ)) • H) =
        ((-(Complex.I * 2 / 15) : ℂ)) • H := by
      rw [star_smul, hH.star_eq]
      have hsc : star (-(Complex.I * 2 / 15) : ℂ) = Complex.I * 2 / 15 := by
        simp [div_eq_mul_inv]
      have hm1 : (-1 : ℝ) ^ 5 = -1 := by norm_num
      rw [hsc, hm1, neg_one_smul, ← neg_smul]
    rw [hst, ← two_smul ℝ (((-(Complex.I * 2 / 15) : ℂ)) • H), smul_smul]
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, one_smul]
  have hT1sq_5 : pfCoeff (fun t : ℝ ↦ T₁ t * T₁ t) 5 =
      ((-(Complex.I * 34 / 15) : ℂ)) • H := by
    rw [pfCoeff_mul hT₁.analyticAt_zero hT₁.analyticAt_zero 5, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Nat.zero_add, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2, one_mul, mul_one]
    have hanticomm : H * (pauliXOp * pauliZOp) + (pauliXOp * pauliZOp) * H = 0 := by
      dsimp only [H]
      rw [add_mul, mul_add, ← mul_assoc, pauliXOp_mul_self, one_mul,
        ← mul_assoc, pauliZOp_mul_pauliXOp, neg_mul, mul_assoc, pauliZOp_mul_self, mul_one,
        mul_assoc, pauliZOp_mul_pauliXOp, mul_neg, ← mul_assoc, pauliXOp_mul_self, one_mul]
      abel
    have h1eq : (-Complex.I) • pauliXOp + (-Complex.I) • pauliZOp = (-Complex.I) • H := by
      rw [smul_add]
    rw [h1eq]
    have h14 :
        ((-Complex.I) • H) *
            (((1 / 3 : ℂ)) • (1 : QubitOp) + ((1 / 3 : ℂ)) • (pauliXOp * pauliZOp)) +
          (((1 / 3 : ℂ)) • (1 : QubitOp) + ((1 / 3 : ℂ)) • (pauliXOp * pauliZOp)) *
            ((-Complex.I) • H) =
        ((-(Complex.I * 2 / 3) : ℂ)) • H := by
      simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul]
      have hcross :
          ((-Complex.I) * (1 / 3 : ℂ)) • (H * (pauliXOp * pauliZOp)) +
            ((1 / 3 : ℂ) * (-Complex.I)) • ((pauliXOp * pauliZOp) * H) = 0 := by
        have hcomm : (1 / 3 : ℂ) * (-Complex.I) = (-Complex.I) * (1 / 3 : ℂ) := by ring
        rw [hcomm, ← smul_add, hanticomm, smul_zero]
      have hmain :
          ((-Complex.I) * (1 / 3 : ℂ)) • H + ((1 / 3 : ℂ) * (-Complex.I)) • H =
            ((-(Complex.I * 2 / 3) : ℂ)) • H := by
        rw [← add_smul]; congr 1; ring
      calc _ = (((-Complex.I) * (1 / 3 : ℂ)) • H + ((1 / 3 : ℂ) * (-Complex.I)) • H) +
            (((-Complex.I) * (1 / 3 : ℂ)) • (H * (pauliXOp * pauliZOp)) +
              ((1 / 3 : ℂ) * (-Complex.I)) • ((pauliXOp * pauliZOp) * H)) := by abel
        _ = ((-(Complex.I * 2 / 3) : ℂ)) • H := by rw [hmain, hcross, add_zero]
    have h23 :
        ((-1 : ℂ) • (1 : QubitOp) + (-1 : ℂ) • (pauliXOp * pauliZOp)) *
          ((Complex.I * 2 / 3 : ℂ)) • H +
        (((Complex.I * 2 / 3 : ℂ)) • H) *
          ((-1 : ℂ) • (1 : QubitOp) + (-1 : ℂ) • (pauliXOp * pauliZOp)) =
        ((-(Complex.I * 4 / 3) : ℂ)) • H := by
      simp only [mul_add, add_mul, smul_mul_smul_comm, mul_one, one_mul]
      have hcross :
          ((-1 : ℂ) * (Complex.I * 2 / 3 : ℂ)) • ((pauliXOp * pauliZOp) * H) +
            ((Complex.I * 2 / 3 : ℂ) * (-1 : ℂ)) • (H * (pauliXOp * pauliZOp)) = 0 := by
        have hcomm : (Complex.I * 2 / 3 : ℂ) * (-1 : ℂ) =
            (-1 : ℂ) * (Complex.I * 2 / 3 : ℂ) := by ring
        rw [hcomm, ← smul_add, add_comm, hanticomm, smul_zero]
      have hmain :
          ((-1 : ℂ) * (Complex.I * 2 / 3 : ℂ)) • H +
            ((Complex.I * 2 / 3 : ℂ) * (-1 : ℂ)) • H =
            ((-(Complex.I * 4 / 3) : ℂ)) • H := by
        rw [← add_smul]; congr 1; ring
      calc _ = (((-1 : ℂ) * (Complex.I * 2 / 3 : ℂ)) • H +
              ((Complex.I * 2 / 3 : ℂ) * (-1 : ℂ)) • H) +
            (((-1 : ℂ) * (Complex.I * 2 / 3 : ℂ)) • ((pauliXOp * pauliZOp) * H) +
              ((Complex.I * 2 / 3 : ℂ) * (-1 : ℂ)) • (H * (pauliXOp * pauliZOp))) := by abel
        _ = ((-(Complex.I * 4 / 3) : ℂ)) • H := by rw [hmain, hcross, add_zero]
    have h05 : ((-(Complex.I * 2 / 15) : ℂ)) • H + ((-(Complex.I * 2 / 15) : ℂ)) • H =
        ((-(Complex.I * 4 / 15) : ℂ)) • H := by
      rw [← add_smul]; congr 1; ring
    calc _ = (((-(Complex.I * 2 / 15) : ℂ)) • H + ((-(Complex.I * 2 / 15) : ℂ)) • H) +
          (((-Complex.I) • H) *
              (((1 / 3 : ℂ)) • (1 : QubitOp) + ((1 / 3 : ℂ)) • (pauliXOp * pauliZOp)) +
            (((1 / 3 : ℂ)) • (1 : QubitOp) + ((1 / 3 : ℂ)) • (pauliXOp * pauliZOp)) *
              ((-Complex.I) • H)) +
          (((-1 : ℂ) • (1 : QubitOp) + (-1 : ℂ) • (pauliXOp * pauliZOp)) *
              ((Complex.I * 2 / 3 : ℂ)) • H +
            (((Complex.I * 2 / 3 : ℂ)) • H) *
              ((-1 : ℂ) • (1 : QubitOp) + (-1 : ℂ) • (pauliXOp * pauliZOp))) := by abel
      _ = ((-(Complex.I * 4 / 15) : ℂ)) • H + ((-(Complex.I * 2 / 3) : ℂ)) • H +
          ((-(Complex.I * 4 / 3) : ℂ)) • H := by rw [h05, h14, h23]
      _ = ((-(Complex.I * 34 / 15) : ℂ)) • H := by
          rw [← add_smul, ← add_smul]; congr 1; ring
  have hfold2_5 : pfCoeff (foldedPF T₁ 2) 5 = ((-(Complex.I * 17 / 240) : ℂ)) • H := by
    have heq : foldedPF T₁ 2 = fun t : ℝ ↦ (T₁ * T₁) ((2 : ℝ)⁻¹ * t) := by
      funext t
      rw [foldedPF_eq, sq, div_eq_inv_mul]
      simp [Pi.mul_apply]
    have hsq_an : AnalyticAt ℝ (T₁ * T₁) 0 := hT₁.analyticAt_zero.mul hT₁.analyticAt_zero
    rw [heq, pfCoeff_comp_mul hsq_an (2 : ℝ)⁻¹ 5]
    change ((2 : ℝ)⁻¹ ^ 5) • pfCoeff (fun t : ℝ ↦ T₁ t * T₁ t) 5 = _
    rw [hT1sq_5, ← Complex.coe_smul, smul_smul]
    congr 1; push_cast; ring
  have havg2_val :
      pfCoeff (fun t ↦ (1 / 2 : ℝ) • (foldedPF T₁ 2 t + foldedPF (dualChannel T₁) 2 t)) 5 =
      ((-(Complex.I * 17 / 240) : ℂ)) • H := by
    have h2_an := foldedPF_analyticAt hT₁ 2
    have h2bar_an := foldedPF_analyticAt (hT₁.dualChannel hH) 2
    have hadd_an : AnalyticAt ℝ
        (fun t ↦ foldedPF T₁ 2 t + foldedPF (dualChannel T₁) 2 t) 0 := h2_an.add h2bar_an
    rw [pfCoeff_const_smul hadd_an (1 / 2 : ℝ) 5]
    have hsum2 := pfCoeff_finset_sum (Finset.univ : Finset (Fin 2))
      (f := fun i t ↦ if i = 0 then foldedPF T₁ 2 t else foldedPF (dualChannel T₁) 2 t)
      (fun i _ ↦ by
        fin_cases i
        · simpa using h2_an
        · simpa using h2bar_an) 5
    have hadd_c : pfCoeff (fun t ↦ foldedPF T₁ 2 t + foldedPF (dualChannel T₁) 2 t) 5 =
        pfCoeff (foldedPF T₁ 2) 5 + pfCoeff (foldedPF (dualChannel T₁) 2) 5 := by
      simpa [Fin.sum_univ_two] using hsum2
    have hdual_fold : foldedPF (dualChannel T₁) 2 = dualChannel (foldedPF T₁ 2) := by
      funext t
      exact (dualChannel_foldedPF T₁ 2 t).symm
    rw [hadd_c, hdual_fold, pfCoeff_dualChannel_eq h2_an 5, hfold2_5]
    have hst : (-1 : ℝ) ^ 5 • star (((-(Complex.I * 17 / 240) : ℂ)) • H) =
        ((-(Complex.I * 17 / 240) : ℂ)) • H := by
      rw [star_smul, hH.star_eq]
      have hsc : star (-(Complex.I * 17 / 240) : ℂ) = Complex.I * 17 / 240 := by
        simp [div_eq_mul_inv]
      have hm1 : (-1 : ℝ) ^ 5 = -1 := by norm_num
      rw [hsc, hm1, neg_one_smul, ← neg_smul]
    rw [hst, ← two_smul ℝ (((-(Complex.I * 17 / 240) : ℂ)) • H), smul_smul]
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h12, one_smul]
  rw [havg1_val, havg2_val, pfCoeff_XZ_exp.2.2.2.2] at hcomb
  have hlhs :
      ((-(Complex.I * 2 / 15) : ℂ)) • H - (4 : ℝ) • ((-(Complex.I * 17 / 240) : ℂ)) • H +
        (3 : ℝ) • ((-(Complex.I / 30) : ℂ)) • H = ((Complex.I / 20 : ℂ)) • H := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul]
    congr 1; push_cast; ring
  rw [hlhs] at hcomb
  intro hD0
  rw [hD0, smul_zero] at hcomb
  have hval : (((Complex.I / 20 : ℂ) • H) ketZero) false = 0 := by
    rw [hcomb]; rfl
  simp only [smul_apply, PiLp.smul_apply, H, add_apply, PiLp.add_apply, pauliXOp_ketZero_apply,
    pauliZOp_ketZero, ketZero_false, Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul,
    mul_one] at hval
  exact (div_ne_zero Complex.I_ne_zero (by norm_num)) hval

/-- **Counterexample 2b (`eq:vander_dual`, `main.tex` line 134)**: at `α = 1, K = 3`,
`n = ![1, 2, 3]`, the literal Vandermonde system with exponents `(0, 2, 6)` has solution
`c = ![13 / 1176, -128 / 147, 729 / 392]`, yet the resulting DCMPF for
`T₁ = firstOrderPF [pauliXOp, pauliZOp]` fails to be `O(t^7)` (`t^(α + 2K)`) because the
omitted `n_i^(-4)` constraint leaves a nonzero `t^5` error. -/
theorem counterexample_literal_vander_dual_fails_order :
    let c : Fin 3 → ℝ := ![13 / 1176, -128 / 147, 729 / 392]
    let n : Fin 3 → ℕ := ![1, 2, 3]
    genVandermonde (literalDualExps 1 3) n *ᵥ c = ![1, 0, 0] ∧
    ¬ ((fun t : ℝ ↦
        dcmpfOperator (firstOrderPF [pauliXOp, pauliZOp]) c n t -
          timeEvolution (pauliXOp + pauliZOp) t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 7) := by
  intro c n
  have hsol : genVandermonde (literalDualExps 1 3) n *ᵥ c = ![1, 0, 0] := by
    ext j
    fin_cases j <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, genVandermonde_apply, literalDualExps,
        c, n]; norm_num)
  refine ⟨hsol, ?_⟩
  intro hbig
  let H : QubitOp := pauliXOp + pauliZOp
  let T₁ : ℝ → QubitOp := firstOrderPF [pauliXOp, pauliZOp]
  have hH : IsSelfAdjoint H := pauliXOp_isSelfAdjoint.add pauliZOp_isSelfAdjoint
  have hT₁ : IsProductFormula H 1 T₁ := by
    have hsum : ([pauliXOp, pauliZOp]).sum = H := by simp [H]
    rw [← hsum]
    refine firstOrderPF_isProductFormula fun K hK ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl
    · exact pauliXOp_isSelfAdjoint
    · exact pauliZOp_isSelfAdjoint
  have hn : ∀ i : Fin 3, 1 ≤ n i := by
    intro i; fin_cases i <;> simp [n]
  have havg_an : ∀ i : Fin 3,
      AnalyticAt ℝ (fun t ↦ (1 / 2 : ℝ) •
        (foldedPF T₁ (n i) t + foldedPF (dualChannel T₁) (n i) t)) 0 := fun i ↦
    (analyticAt_const (v := (1 / 2 : ℝ))).smul
      ((foldedPF_analyticAt hT₁ (n i)).add (foldedPF_analyticAt (hT₁.dualChannel hH) (n i)))
  have hdc_eq : dcmpfOperator T₁ c n =
      fun t ↦ ∑ i : Fin 3, c i • ((1 / 2 : ℝ) •
        (foldedPF T₁ (n i) t + foldedPF (dualChannel T₁) (n i) t)) := by
    funext t
    rw [dcmpfOperator_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm]
  have hdc_an : AnalyticAt ℝ (dcmpfOperator T₁ c n) 0 := by
    rw [hdc_eq]
    have h := Finset.analyticAt_sum (Finset.univ : Finset (Fin 3)) fun i _ ↦
      (analyticAt_const (v := c i)).smul (havg_an i)
    convert h using 1; funext t; simp
  have hdiff_an : AnalyticAt ℝ (fun t : ℝ ↦ dcmpfOperator T₁ c n t - timeEvolution H t) 0 :=
    hdc_an.sub (timeEvolution_analyticAt H 0)
  have hzero := pfCoeff_eq_zero_of_isBigO_pow hdiff_an hbig 5 (by norm_num)
  rw [pfCoeff_sub hdc_an (timeEvolution_analyticAt H 0) 5, hdc_eq,
    pfCoeff_finset_sum Finset.univ
      (f := fun i t ↦ c i • ((1 / 2 : ℝ) •
        (foldedPF T₁ (n i) t + foldedPF (dualChannel T₁) (n i) t)))
      (fun i _ ↦ (analyticAt_const (v := c i)).smul (havg_an i)) 5] at hzero
  have hsmul : ∀ i : Fin 3,
      pfCoeff (fun t ↦ c i • ((1 / 2 : ℝ) •
          (foldedPF T₁ (n i) t + foldedPF (dualChannel T₁) (n i) t))) 5 =
        c i • pfCoeff (fun t ↦ (1 / 2 : ℝ) •
          (foldedPF T₁ (n i) t + foldedPF (dualChannel T₁) (n i) t)) 5 :=
    fun i ↦ pfCoeff_const_smul (havg_an i) (c i) 5
  simp_rw [hsmul, avg_foldedPF_pfCoeff_eq (le_refl 1) hH hT₁ (hn _) (by omega : 0 < 5),
    smul_add, Finset.sum_add_distrib, ← Finset.sum_smul] at hzero
  have hsum_c : ∑ i : Fin 3, c i = 1 := by
    simp [Fin.sum_univ_three, c]; norm_num
  rw [hsum_c, one_smul, add_sub_cancel_left] at hzero
  simp_rw [Finset.smul_sum, smul_smul] at hzero
  rw [Finset.sum_comm] at hzero
  have hIco5 : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hIco5] at hzero
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at hzero
  have hodd1 : ∑ i : Fin 3,
      (c i * ((1 + (-1 : ℝ) ^ 1) / 2 * ((n i : ℝ)⁻¹) ^ 1)) • errorCoeffD (logCoeff T₁) 5 1 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ by norm_num
  have hodd3 : ∑ i : Fin 3,
      (c i * ((1 + (-1 : ℝ) ^ 3) / 2 * ((n i : ℝ)⁻¹) ^ 3)) • errorCoeffD (logCoeff T₁) 5 3 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ by norm_num
  have heven2 : ∑ i : Fin 3,
      (c i * ((1 + (-1 : ℝ) ^ 2) / 2 * ((n i : ℝ)⁻¹) ^ 2)) • errorCoeffD (logCoeff T₁) 5 2 = 0 := by
    rw [← Finset.sum_smul]
    have hcoeff : ∑ i : Fin 3, c i * ((1 + (-1 : ℝ) ^ 2) / 2 * ((n i : ℝ)⁻¹) ^ 2) = 0 := by
      simp [Fin.sum_univ_three, c, n]; norm_num
    rw [hcoeff, zero_smul]
  have heven4 : ∑ i : Fin 3,
      (c i * ((1 + (-1 : ℝ) ^ 4) / 2 * ((n i : ℝ)⁻¹) ^ 4)) • errorCoeffD (logCoeff T₁) 5 4 =
      (-1 / 49 : ℝ) • errorCoeffD (logCoeff T₁) 5 4 := by
    rw [← Finset.sum_smul]
    congr 1
    simp [Fin.sum_univ_three, c, n]; norm_num
  rw [hodd1, heven2, hodd3, heven4, zero_add, zero_add, zero_add] at hzero
  have hD0 : errorCoeffD (logCoeff T₁) 5 4 = 0 := by
    rcases smul_eq_zero.mp hzero with h1 | h2
    · norm_num at h1
    · exact h2
  exact errorCoeffD_firstOrderPF_XZ_5_4_ne_zero hD0

/-! ### Counterexample 4: Extra `exp[itH]` factor in Appendix A.1 Eq. `eq:temp` -/

/-- **Counterexample 4 (`eq:temp`, `main.tex` line 257)**: with `H = 1` and `E₂⁽⁰⁾ = 1` in `ℂ`,
the literal RHS `exp(i t H) exp(-i t H + i t^2 E₂⁽⁰⁾) - 1` of Eq. `eq:temp` has `t^3` Taylor
coefficient `0`, whereas the true error `exp(-i t H + i t^2 E₂⁽⁰⁾) - exp(-i t H)` has `t^3`
Taylor coefficient `1` (matching `C^{(3)}_{1, 1} = H E₂⁽⁰⁾ = 1` on `main.tex` line 265). -/
theorem counterexample_eq_temp_extra_factor :
    pfCoeff (fun t : ℝ ↦
        NormedSpace.exp (Complex.I * (t : ℂ)) *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) ^ 2) - 1) 3 = 0 ∧
    pfCoeff (fun t : ℝ ↦
        NormedSpace.exp (-(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) ^ 2) -
          NormedSpace.exp (-(Complex.I * (t : ℂ)))) 3 = 1 := by
  have h1_an : AnalyticAt ℝ (fun t : ℝ ↦ Complex.I * (t : ℂ)) 0 :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt 0)
  have h2_an : AnalyticAt ℝ (fun t : ℝ ↦ Complex.I * (t : ℂ) ^ 2) 0 :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt 0).pow 2)
  have hexp_sq : AnalyticAt ℝ (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2)) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h2_an
  have hsq_sub_an : AnalyticAt ℝ (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) 0 :=
    hexp_sq.sub analyticAt_const
  have hexp_neg : AnalyticAt ℝ (fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)))) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp h1_an.neg
  have hlit_eq :
      (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ)) *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) ^ 2) - 1) =
      fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1 := by
    funext t
    rw [← NormedSpace.exp_add_of_commute (Commute.all _ _)]
    simp
  have heven : ∀ q : ℕ, Odd q →
      pfCoeff (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) q = 0 := by
    intro q hq
    have hneg : (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ) ^ 2) - 1) =
        fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1 := by
      funext t; push_cast; ring_nf
    have hcomp := pfCoeff_comp_mul hsq_sub_an (-1) q
    rw [hneg, hq.neg_one_pow, neg_one_smul] at hcomp
    have h2 : (2 : ℂ) * pfCoeff (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) q =
        0 := by
      have := eq_neg_iff_add_eq_zero.mp hcomp
      linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  constructor
  · rw [hlit_eq]
    exact heven 3 ⟨1, rfl⟩
  · have htrue_eq :
        (fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) ^ 2) -
          NormedSpace.exp (-(Complex.I * (t : ℂ)))) =
        fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ))) *
          (NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) := by
      funext t
      rw [NormedSpace.exp_add_of_commute (Commute.all _ _), mul_sub, mul_one]
    rw [htrue_eq, pfCoeff_mul hexp_neg hsq_sub_an 3,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hsq0 : pfCoeff (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) 0 = 0 := by
      obtain ⟨p, hp⟩ := hsq_sub_an
      rw [pfCoeff_eq_coeff hp 0, FormalMultilinearSeries.coeff,
        Subsingleton.elim (1 : Fin 0 → ℝ) 0, hp.coeff_zero 0]
      simp
    have hsq1 : pfCoeff (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) 1 = 0 :=
      heven 1 odd_one
    have hsq3 : pfCoeff (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) 3 = 0 :=
      heven 3 ⟨1, rfl⟩
    have hsq2 : pfCoeff (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) 2 =
        Complex.I := by
      have hbig_exp : (fun z : ℂ ↦ NormedSpace.exp z - (1 + z)) =O[𝓝 (0 : ℂ)]
          fun z : ℂ ↦ z ^ 2 := by
        have hps : HasFPowerSeriesAt (NormedSpace.exp : ℂ → ℂ) (NormedSpace.expSeries ℂ ℂ) 0 :=
          NormedSpace.hasFPowerSeriesAt_exp_zero_of_radius_pos
            (by rw [NormedSpace.expSeries_radius_eq_top]; exact ENNReal.zero_lt_top)
        have hrem : (fun z : ℂ ↦ NormedSpace.exp z - (1 + z)) =O[𝓝 (0 : ℂ)]
            fun z : ℂ ↦ ‖z‖ ^ 2 := by
          refine (hps.isBigO_sub_partialSum_pow 2).congr'
            (Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
          simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, NormedSpace.expSeries]
        refine hrem.trans (IsBigO.of_bound 1 ?_)
        filter_upwards with z
        simp [norm_pow]
      have hcomp_big : (fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) -
          (1 + Complex.I * (t : ℂ) ^ 2)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 4 := by
        have hcont : Tendsto (fun t : ℝ ↦ Complex.I * (t : ℂ) ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
          have := h2_an.continuousAt.tendsto
          simpa using this
        have h1 := hbig_exp.comp_tendsto hcont
        refine h1.trans (IsBigO.of_bound 1 ?_)
        filter_upwards with t
        simp only [Function.comp_apply, one_mul, norm_pow, norm_mul, Complex.norm_I,
          Complex.norm_real]
        rw [← pow_mul]
      have hsub_an : AnalyticAt ℝ (fun t : ℝ ↦
          (NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) - Complex.I * (t : ℂ) ^ 2) 0 :=
        hsq_sub_an.sub h2_an
      have hrew : (fun t : ℝ ↦
          (NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) - 1) - Complex.I * (t : ℂ) ^ 2) =
          fun t : ℝ ↦ NormedSpace.exp (Complex.I * (t : ℂ) ^ 2) -
            (1 + Complex.I * (t : ℂ) ^ 2) := by
        funext t; ring
      have hz2 := pfCoeff_eq_zero_of_isBigO_pow hsub_an (hrew ▸ hcomp_big) 2 (by norm_num)
      rw [pfCoeff_sub hsq_sub_an h2_an 2, sub_eq_zero] at hz2
      rw [hz2]
      have hcoe_an : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ)) 0 := Complex.ofRealCLM.analyticAt 0
      have hmul2 : (fun t : ℝ ↦ Complex.I * (t : ℂ) ^ 2) =
          fun t : ℝ ↦ (Complex.I * (t : ℂ)) * (t : ℂ) := by
        funext t; ring
      rw [hmul2, pfCoeff_mul h1_an hcoe_an 2,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      have hcoe : ∀ k : ℕ, pfCoeff (fun t : ℝ ↦ (t : ℂ)) k = if k = 1 then 1 else 0 := by
        intro k
        have hps := Complex.ofRealCLM.hasFPowerSeriesAt 0
        change pfCoeff Complex.ofRealCLM k = _
        rw [pfCoeff_eq_coeff hps k, FormalMultilinearSeries.coeff]
        rcases k with _ | _ | k <;> simp
      have hIcoe : ∀ k : ℕ, pfCoeff (fun t : ℝ ↦ Complex.I * (t : ℂ)) k =
          if k = 1 then Complex.I else 0 := by
        intro k
        let L : ℂ →L[ℝ] ℂ :=
          (LinearMap.mulLeft ℝ Complex.I).toContinuousLinearMap
        have hclm := pfCoeff_clm_comp L hcoe_an k
        simpa [L, hcoe k] using hclm
      simp [hcoe, hIcoe]
    have hneg1 : pfCoeff (fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)))) 1 =
        -Complex.I := by
      have heq : (fun t : ℝ ↦ NormedSpace.exp (-(Complex.I * (t : ℂ)))) =
          timeEvolution (1 : ℂ) := by
        funext t
        rw [timeEvolution_eq]
        simp [mul_comm]
      rw [heq, pfCoeff_timeEvolution]
      simp
    simp only [hsq0, hsq1, hsq2, hsq3, hneg1, mul_zero, add_zero, zero_add]
    rw [neg_mul, Complex.I_mul_I, neg_neg]

end Papers.arxiv_2602_01713
