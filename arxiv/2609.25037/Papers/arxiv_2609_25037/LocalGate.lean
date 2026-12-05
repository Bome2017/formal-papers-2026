/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianProduct
public import PaperLib.Combinatorics.MatroidHodge.LorentzianSymbol
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2609_25037.PolyEncoding

import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Local Heat Gate, Two-Site Symbol, and Lorentzian Preservation

Formalizes Section 3 (`lem:local`, `rem:local-range`) and `eq:intro-spectrum` of
`main.tex` (`arXiv:2609.25037v1`) inside
`namespace Papers.arxiv_2609_25037`:
1. Gate coefficients (`localGateCoeffAlpha`, `localGateCoeffBeta`), gate matrix/operator
   (`localGateMatrix`, `localGatePoly`), and `exp_twoSiteBlock` (`eq:alpha-beta`,
   `eq:local-exponential`).
2. Exact basis action on `{i, j}` pairs (`eq:local-basis-generator`, `eq:local-basis-gate`).
3. Two-site symbol `twoSiteSymbolPoly`, Hessian `twoSiteHessianMatrix`, sign eigenvectors and
   spectrum (`eq:local-symbol`–`eq:sign-diagonalization`, `eq:intro-spectrum`), Lorentzianity on
   `[-1, 1]`, and sharpness outside `[-1, 1]` at positive time (`rem:local-range`).
4. Full bounded symbol `boundedSymbol_localGatePoly` (`eq:full-symbol`) and local Lorentzian
   preservation `isLorentzian_localGatePoly` (`lem:local`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix symmDiff

namespace Papers.arxiv_2609_25037

/-! ### 1. Gate Coefficients, Local Gate Operator, and Exponential Action -/

section CoefficientsAndOperator

/-- Hyperbolic cosine gate coefficient `α(ϑ, s) = exp(ϑ * s) * cosh s`. -/
noncomputable def localGateCoeffAlpha (ϑ s : ℝ) : ℝ := Real.exp (ϑ * s) * Real.cosh s

theorem localGateCoeffAlpha_def (ϑ s : ℝ) :
    localGateCoeffAlpha ϑ s = Real.exp (ϑ * s) * Real.cosh s := rfl

/-- Hyperbolic sine gate coefficient `β(ϑ, s) = exp(ϑ * s) * sinh s`. -/
noncomputable def localGateCoeffBeta (ϑ s : ℝ) : ℝ := Real.exp (ϑ * s) * Real.sinh s

theorem localGateCoeffBeta_def (ϑ s : ℝ) :
    localGateCoeffBeta ϑ s = Real.exp (ϑ * s) * Real.sinh s := rfl

/-- `localGateCoeffAlpha ϑ s` is strictly positive for all `ϑ, s : ℝ`. -/
theorem localGateCoeffAlpha_pos (ϑ s : ℝ) : 0 < localGateCoeffAlpha ϑ s := by
  rw [localGateCoeffAlpha_def, Real.cosh_eq]; positivity

/-- `localGateCoeffAlpha ϑ s` is nonnegative for all `ϑ, s : ℝ`. -/
theorem localGateCoeffAlpha_nonneg (ϑ s : ℝ) : 0 ≤ localGateCoeffAlpha ϑ s :=
  (localGateCoeffAlpha_pos ϑ s).le

/-- `localGateCoeffBeta ϑ s` is nonnegative whenever `0 ≤ s`. -/
theorem localGateCoeffBeta_nonneg {ϑ s : ℝ} (hs : 0 ≤ s) : 0 ≤ localGateCoeffBeta ϑ s := by
  rw [localGateCoeffBeta_def, Real.sinh_eq]
  exact mul_nonneg (Real.exp_pos _).le
    (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num))

@[simp, grind =]
theorem localGateCoeffAlpha_zero_time (ϑ : ℝ) : localGateCoeffAlpha ϑ 0 = 1 := by
  simp [localGateCoeffAlpha_def]

@[simp, grind =]
theorem localGateCoeffBeta_zero_time (ϑ : ℝ) : localGateCoeffBeta ϑ 0 = 0 := by
  simp [localGateCoeffBeta_def]

/-- Sum identity `α(ϑ, s) + β(ϑ, s) = exp((ϑ + 1) * s)`. -/
theorem localGateCoeffAlpha_add_beta (ϑ s : ℝ) :
    localGateCoeffAlpha ϑ s + localGateCoeffBeta ϑ s = Real.exp ((ϑ + 1) * s) := by
  rw [localGateCoeffAlpha_def, localGateCoeffBeta_def, ← mul_add, Real.cosh_add_sinh,
    ← Real.exp_add]
  congr 1; ring

/-- Difference identity `α(ϑ, s) - β(ϑ, s) = exp((ϑ - 1) * s)`. -/
theorem localGateCoeffAlpha_sub_beta (ϑ s : ℝ) :
    localGateCoeffAlpha ϑ s - localGateCoeffBeta ϑ s = Real.exp ((ϑ - 1) * s) := by
  rw [localGateCoeffAlpha_def, localGateCoeffBeta_def, Real.cosh_eq, Real.sinh_eq, ← mul_sub,
    show (Real.exp s + Real.exp (-s)) / 2 - (Real.exp s - Real.exp (-s)) / 2 =
      Real.exp (-s) by ring, ← Real.exp_add]
  congr 1; ring

variable {V : Type*}

/-- Matrix on `BoundedIdx V` of the local edge heat gate `T_e^(ϑ)(s) = exp(s * L_e^(ϑ))`. -/
noncomputable def localGateMatrix [Fintype V] (e : Finset V) (ϑ s : ℝ) :
    Matrix (BoundedIdx V) (BoundedIdx V) ℝ := by
  classical exact NormedSpace.exp (s • localEdgeGenMatrix e ϑ)

theorem localGateMatrix_def [Fintype V] (e : Finset V) (ϑ s : ℝ) :
    localGateMatrix e ϑ s = by
      classical exact NormedSpace.exp (s • localEdgeGenMatrix e ϑ) := rfl

/-- Explicit `DecidableEq`-independent evaluation of `localGateMatrix`. -/
theorem localGateMatrix_eq [Fintype V] [DecidableEq V] (e : Finset V) (ϑ s : ℝ) :
    localGateMatrix e ϑ s = NormedSpace.exp (s • localEdgeGenMatrix e ϑ) := by
  classical rw [localGateMatrix_def]; convert rfl

/-- At `s = 0`, `localGateMatrix e ϑ 0` is the identity matrix. -/
@[simp]
theorem localGateMatrix_zero_time [Fintype V] [DecidableEq V] (e : Finset V) (ϑ : ℝ) :
    localGateMatrix e ϑ 0 = 1 := by
  rw [localGateMatrix_eq, zero_smul, NormedSpace.exp_zero]

/-- The local edge heat gate `T_e^(ϑ)(s)` acting on `MvPolynomial (Option V) ℝ`. -/
noncomputable def localGatePoly [Fintype V] (e : Finset V) (ϑ s : ℝ) :
    MvPolynomial (Option V) ℝ →ₗ[ℝ] MvPolynomial (Option V) ℝ :=
  boundedVecToPoly ∘ₗ Matrix.mulVecLin (localGateMatrix e ϑ s) ∘ₗ polyToBoundedVec

theorem localGatePoly_def [Fintype V] (e : Finset V) (ϑ s : ℝ) :
    localGatePoly e ϑ s =
      boundedVecToPoly ∘ₗ Matrix.mulVecLin (localGateMatrix e ϑ s) ∘ₗ polyToBoundedVec := rfl

/-- Every polynomial in the image of `localGatePoly` satisfies `HasDegBound (tokenKappa V)`. -/
theorem hasDegBound_localGatePoly [Fintype V] (e : Finset V) (ϑ s : ℝ)
    (f : MvPolynomial (Option V) ℝ) :
    MvPolynomial.HasDegBound (tokenKappa V) (localGatePoly e ϑ s f) :=
  hasDegBound_boundedVecToPoly _

/-- At `s = 0`, `localGatePoly e ϑ 0` acts as the identity on `κ`-bounded polynomials. -/
theorem localGatePoly_zero_time [Fintype V] (e : Finset V) (ϑ : ℝ)
    {f : MvPolynomial (Option V) ℝ} (hf : MvPolynomial.HasDegBound (tokenKappa V) f) :
    localGatePoly e ϑ 0 f = f := by
  classical
  rw [localGatePoly_def, LinearMap.comp_apply, LinearMap.comp_apply, localGateMatrix_zero_time,
    Matrix.mulVecLin_apply, Matrix.one_mulVec, boundedVecToPoly_polyToBoundedVec hf]

private lemma exp_smul_mulVec_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (μ s : ℝ) (hv : M *ᵥ v = μ • v) :
    NormedSpace.exp (s • M) *ᵥ v = Real.exp (μ * s) • v := by
  have hpow : ∀ m : ℕ, (s • M) ^ m *ᵥ v = (μ * s) ^ m • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hv,
        smul_smul, smul_smul, pow_succ']
      congr 1; ring
  ext i
  have h1 := hasSum_exp_mulVec (s • M) v i
  simp_rw [hpow, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : HasSum (fun m : ℕ ↦ (m.factorial⁻¹ : ℚ) • ((μ * s) ^ m * v i))
      (Real.exp (μ * s) * v i) := by
    have hq := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (μ * s)).mul_right (v i)
    rw [← Real.exp_eq_exp_ℝ] at hq
    exact hq.congr_fun fun m ↦ by simp [Rat.smul_def, mul_assoc]
  exact h1.unique h2

/-- Explicit `2 × 2` matrix exponential `exp(s • (ϑ I + P)) = ![![α, β], ![β, α]]`. -/
theorem exp_twoSiteBlock (ϑ s : ℝ) :
    NormedSpace.exp (s • Matrix.of ![![ϑ, 1], ![1, ϑ]]) =
      Matrix.of ![![localGateCoeffAlpha ϑ s, localGateCoeffBeta ϑ s],
        ![localGateCoeffBeta ϑ s, localGateCoeffAlpha ϑ s]] := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![ϑ, 1], ![1, ϑ]]
  let u : Fin 2 → ℝ := ![1, 1]; let v : Fin 2 → ℝ := ![1, -1]
  have hu := exp_smul_mulVec_eigenvector M u (ϑ + 1) s (by
    ext i; fin_cases i <;> simp [M, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hv := exp_smul_mulVec_eigenvector M v (ϑ - 1) s (by
    ext i; fin_cases i <;> simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
  have hstep : ∀ c : ℝ, NormedSpace.exp (s • M) *ᵥ ((1 / 2 : ℝ) • (u + c • v)) =
      (1 / 2 : ℝ) • (Real.exp ((ϑ + 1) * s) • u + (c * Real.exp ((ϑ - 1) * s)) • v) := fun c ↦ by
    rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hu, hv, smul_smul]
  have hcol0 : NormedSpace.exp (s • M) *ᵥ Pi.single 0 1 =
      ![localGateCoeffAlpha ϑ s, localGateCoeffBeta ϑ s] := by
    rw [show Pi.single (0 : Fin 2) (1 : ℝ) = (1 / 2 : ℝ) • (u + (1 : ℝ) • v) by
        ext i; fin_cases i <;> simp [u, v]; norm_num,
      hstep 1, ← localGateCoeffAlpha_add_beta, ← localGateCoeffAlpha_sub_beta]
    ext i; fin_cases i <;> simp [u, v] <;> ring
  have hcol1 : NormedSpace.exp (s • M) *ᵥ Pi.single 1 1 =
      ![localGateCoeffBeta ϑ s, localGateCoeffAlpha ϑ s] := by
    rw [show Pi.single (1 : Fin 2) (1 : ℝ) = (1 / 2 : ℝ) • (u + (-1 : ℝ) • v) by
        ext i; fin_cases i <;> simp [u, v]; norm_num,
      hstep (-1), ← localGateCoeffAlpha_add_beta, ← localGateCoeffAlpha_sub_beta]
    ext i; fin_cases i <;> simp [u, v] <;> ring
  ext i j
  have hc0 := congrFun hcol0 i; have hc1 := congrFun hcol1 i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hc0 hc1
  fin_cases j
  · exact hc0.trans (by fin_cases i <;> simp)
  · exact hc1.trans (by fin_cases i <;> simp)

end CoefficientsAndOperator

/-! ### 2. Exact Basis Gate Action and Two-Site Pair Formulas -/

section BasisAction

variable {V : Type*}

private lemma inter_pair_empty_of_notMem [DecidableEq V] {i j : V} {R : Finset V}
    (hiR : i ∉ R) (hjR : j ∉ R) : R ∩ ({i, j} : Finset V) = ∅ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  rintro hx (rfl | rfl) <;> [exact hiR hx; exact hjR hx]

private lemma inter_pair_insert_left [DecidableEq V] {i j : V} (hij : i ≠ j) {R : Finset V}
    (hjR : j ∉ R) : (insert i R) ∩ ({i, j} : Finset V) = {i} := by
  ext x; by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij.symm, hjR]

private lemma inter_pair_insert_right [DecidableEq V] {i j : V} (hij : i ≠ j) {R : Finset V}
    (hiR : i ∉ R) : (insert j R) ∩ ({i, j} : Finset V) = {j} := by
  ext x; by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, hiR]

private lemma symmDiff_insert_left_pair [DecidableEq V] {i j : V} (hij : i ≠ j) {R : Finset V}
    (hiR : i ∉ R) (hjR : j ∉ R) : symmDiff (insert i R) ({i, j} : Finset V) = insert j R := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, hij.symm, hiR, hjR]

private lemma symmDiff_insert_right_pair [DecidableEq V] {i j : V} (hij : i ≠ j) {R : Finset V}
    (hiR : i ∉ R) (hjR : j ∉ R) : symmDiff (insert j R) ({i, j} : Finset V) = insert i R := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, hij.symm, hiR, hjR]

private lemma inter_pair_insert_both [DecidableEq V] (i j : V) (R : Finset V) :
    (insert i (insert j R)) ∩ ({i, j} : Finset V) = {i, j} := by
  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma symmDiff_inter_card_one [DecidableEq V] {S e : Finset V} (he : e.card = 2)
    (hS : (S ∩ e).card = 1) : ((symmDiff S e) ∩ e).card = 1 := by
  have hdiff : symmDiff S e ∩ e = e \ (S ∩ e) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
  rw [hdiff, Finset.card_sdiff_of_subset Finset.inter_subset_right, he, hS]

private lemma localEdgeGenMatrix_mulVec_single_eq_one [Fintype V] [DecidableEq V]
    {e : Finset V} (he : e.card = 2) (ϑ : ℝ) (q : Fin (Fintype.card V + 1))
    {S : Finset V} (hS : (S ∩ e).card = 1) :
    localEdgeGenMatrix e ϑ *ᵥ Pi.single (q, S) 1 =
      ϑ • Pi.single (q, S) 1 + Pi.single (q, symmDiff S e) 1 := by
  ext ⟨q₁, S₁⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, localEdgeGenMatrix_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq,
    he, hS, true_and]
  by_cases hq : q₁ = q <;> by_cases hS1 : S₁ = S <;> by_cases hS2 : S₁ = symmDiff S e <;>
    simp [hq, hS1, hS2]

/-- Local generator action on basis monomials missing both `i` and `j`. -/
theorem localEdgeGenPoly_apply_pair_none [Fintype V] [DecidableEq V] {i j : V} (ϑ : ℝ)
    (q : Fin (Fintype.card V + 1)) {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    localEdgeGenPoly {i, j} ϑ (boundedBasisMonomial (q, R)) = 0 :=
  localEdgeGenPoly_apply_of_card_inter_ne_one {i, j} ϑ q
    (by rw [inter_pair_empty_of_notMem hiR hjR, Finset.card_empty]; omega)

/-- Local generator action on basis monomials occupied at `i` only. -/
theorem localEdgeGenPoly_apply_pair_left [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ : ℝ) (q : Fin (Fintype.card V + 1)) {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    localEdgeGenPoly {i, j} ϑ (boundedBasisMonomial (q, insert i R)) =
      ϑ • boundedBasisMonomial (q, insert i R) + boundedBasisMonomial (q, insert j R) := by
  rw [localEdgeGenPoly_apply_of_card_inter_eq_one (Finset.card_pair hij) ϑ q
    (by rw [inter_pair_insert_left hij hjR, Finset.card_singleton]),
    symmDiff_insert_left_pair hij hiR hjR]

/-- Local generator action on basis monomials occupied at `j` only. -/
theorem localEdgeGenPoly_apply_pair_right [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ : ℝ) (q : Fin (Fintype.card V + 1)) {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    localEdgeGenPoly {i, j} ϑ (boundedBasisMonomial (q, insert j R)) =
      boundedBasisMonomial (q, insert i R) + ϑ • boundedBasisMonomial (q, insert j R) := by
  rw [localEdgeGenPoly_apply_of_card_inter_eq_one (Finset.card_pair hij) ϑ q
    (by rw [inter_pair_insert_right hij hiR, Finset.card_singleton]),
    symmDiff_insert_right_pair hij hiR hjR, add_comm]

/-- Local generator action on basis monomials occupied at both `i` and `j`. -/
theorem localEdgeGenPoly_apply_pair_both [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ : ℝ) (q : Fin (Fintype.card V + 1)) (R : Finset V) :
    localEdgeGenPoly {i, j} ϑ (boundedBasisMonomial (q, insert i (insert j R))) = 0 :=
  localEdgeGenPoly_apply_of_card_inter_ne_one {i, j} ϑ q
    (by rw [inter_pair_insert_both, Finset.card_pair hij]; omega)

/-- When `|S ∩ e| ≠ 1`, the local heat gate fixes `y^q z^S`. -/
theorem localGatePoly_apply_of_card_inter_ne_one [Fintype V] [DecidableEq V] (e : Finset V)
    (ϑ s : ℝ) (q : Fin (Fintype.card V + 1)) {S : Finset V} (hS : (S ∩ e).card ≠ 1) :
    localGatePoly e ϑ s (boundedBasisMonomial (q, S)) = boundedBasisMonomial (q, S) := by
  have hzero : localEdgeGenMatrix e ϑ *ᵥ Pi.single (q, S) 1 = (0 : ℝ) • Pi.single (q, S) 1 := by
    ext p₁; rw [Matrix.mulVec_single_one, Matrix.col_apply, localEdgeGenMatrix_apply]; simp [hS]
  have hexp := exp_smul_mulVec_eigenvector (localEdgeGenMatrix e ϑ) (Pi.single (q, S) 1) 0 s hzero
  rw [zero_mul, Real.exp_zero, one_smul] at hexp
  rw [localGatePoly_def, LinearMap.comp_apply, LinearMap.comp_apply,
    polyToBoundedVec_boundedBasisMonomial, Matrix.mulVecLin_apply, localGateMatrix_eq, hexp,
    boundedVecToPoly_single_one]

/-- When `|e| = 2` and `|S ∩ e| = 1`, `localGatePoly e ϑ s` maps `y^q z^S` to
`α(ϑ, s) • y^q z^S + β(ϑ, s) • y^q z^{S ∆ e}`. -/
theorem localGatePoly_apply_of_card_inter_eq_one [Fintype V] [DecidableEq V] {e : Finset V}
    (he : e.card = 2) (ϑ s : ℝ) (q : Fin (Fintype.card V + 1)) {S : Finset V}
    (hS : (S ∩ e).card = 1) :
    localGatePoly e ϑ s (boundedBasisMonomial (q, S)) =
      localGateCoeffAlpha ϑ s • boundedBasisMonomial (q, S) +
        localGateCoeffBeta ϑ s • boundedBasisMonomial (q, symmDiff S e) := by
  let M := localEdgeGenMatrix e ϑ
  let u : BoundedIdx V → ℝ := Pi.single (q, S) 1
  let v : BoundedIdx V → ℝ := Pi.single (q, symmDiff S e) 1
  have hu : M *ᵥ u = ϑ • u + v := localEdgeGenMatrix_mulVec_single_eq_one he ϑ q hS
  have hv : M *ᵥ v = ϑ • v + u := by
    have hv' := localEdgeGenMatrix_mulVec_single_eq_one he ϑ q (symmDiff_inter_card_one he hS)
    rwa [symmDiff_symmDiff_cancel_right] at hv'
  have hexp_add := exp_smul_mulVec_eigenvector M (u + v) (ϑ + 1) s
    (by rw [Matrix.mulVec_add, hu, hv, add_smul, one_smul, smul_add]; abel)
  have hexp_sub := exp_smul_mulVec_eigenvector M (u - v) (ϑ - 1) s
    (by rw [Matrix.mulVec_sub, hu, hv, sub_smul, one_smul, smul_sub]; abel)
  have hmul : localGateMatrix e ϑ s *ᵥ u =
      localGateCoeffAlpha ϑ s • u + localGateCoeffBeta ϑ s • v := by
    rw [localGateMatrix_eq, show u = (1 / 2 : ℝ) • ((u + v) + (u - v)) by
        ext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring,
      Matrix.mulVec_smul, Matrix.mulVec_add, hexp_add, hexp_sub,
      ← localGateCoeffAlpha_add_beta ϑ s, ← localGateCoeffAlpha_sub_beta ϑ s]
    ext p; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [localGatePoly_def, LinearMap.comp_apply, LinearMap.comp_apply,
    polyToBoundedVec_boundedBasisMonomial, Matrix.mulVecLin_apply, hmul, map_add, map_smul,
    map_smul, boundedVecToPoly_single_one, boundedVecToPoly_single_one]

/-- Gate action on basis monomials missing both `i` and `j`. -/
theorem localGatePoly_apply_pair_none [Fintype V] [DecidableEq V] {i j : V} (ϑ s : ℝ)
    (q : Fin (Fintype.card V + 1)) {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    localGatePoly {i, j} ϑ s (boundedBasisMonomial (q, R)) = boundedBasisMonomial (q, R) :=
  localGatePoly_apply_of_card_inter_ne_one {i, j} ϑ s q
    (by rw [inter_pair_empty_of_notMem hiR hjR, Finset.card_empty]; omega)

/-- Gate action on basis monomials occupied at `i` only. -/
theorem localGatePoly_apply_pair_left [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ s : ℝ) (q : Fin (Fintype.card V + 1)) {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    localGatePoly {i, j} ϑ s (boundedBasisMonomial (q, insert i R)) =
      localGateCoeffAlpha ϑ s • boundedBasisMonomial (q, insert i R) +
        localGateCoeffBeta ϑ s • boundedBasisMonomial (q, insert j R) := by
  rw [localGatePoly_apply_of_card_inter_eq_one (Finset.card_pair hij) ϑ s q
    (by rw [inter_pair_insert_left hij hjR, Finset.card_singleton]),
    symmDiff_insert_left_pair hij hiR hjR]

/-- Gate action on basis monomials occupied at `j` only. -/
theorem localGatePoly_apply_pair_right [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ s : ℝ) (q : Fin (Fintype.card V + 1)) {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    localGatePoly {i, j} ϑ s (boundedBasisMonomial (q, insert j R)) =
      localGateCoeffBeta ϑ s • boundedBasisMonomial (q, insert i R) +
        localGateCoeffAlpha ϑ s • boundedBasisMonomial (q, insert j R) := by
  rw [localGatePoly_apply_of_card_inter_eq_one (Finset.card_pair hij) ϑ s q
    (by rw [inter_pair_insert_right hij hiR, Finset.card_singleton]),
    symmDiff_insert_right_pair hij hiR hjR, add_comm]

/-- Gate action on basis monomials occupied at both `i` and `j`. -/
theorem localGatePoly_apply_pair_both [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ s : ℝ) (q : Fin (Fintype.card V + 1)) (R : Finset V) :
    localGatePoly {i, j} ϑ s (boundedBasisMonomial (q, insert i (insert j R))) =
      boundedBasisMonomial (q, insert i (insert j R)) :=
  localGatePoly_apply_of_card_inter_ne_one {i, j} ϑ s q
    (by rw [inter_pair_insert_both, Finset.card_pair hij]; omega)

end BasisAction

/-! ### 3. Two-Site Symbol, Hessian Diagonalization, and Exact Parameter Range -/

section TwoSiteSymbol

/-- The two-site operator symbol `Ψ(z_i, z_j, u_i, u_j)` indexed by `Fin 4`. -/
noncomputable def twoSiteSymbolPoly (α β : ℝ) : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C α * (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2) +
    MvPolynomial.C β * (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3)

theorem twoSiteSymbolPoly_def (α β : ℝ) :
    twoSiteSymbolPoly α β =
      MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C α *
          (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2) +
        MvPolynomial.C β *
          (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3) := rfl

/-- `twoSiteSymbolPoly α β` is homogeneous of degree `2`. -/
theorem isHomogeneous_twoSiteSymbolPoly (α β : ℝ) :
    (twoSiteSymbolPoly α β).IsHomogeneous 2 := by
  have hx : ∀ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℝ).IsHomogeneous 1 :=
    fun k ↦ MvPolynomial.isHomogeneous_X ℝ k
  rw [twoSiteSymbolPoly_def]
  exact ((((hx 2).mul (hx 3)).add ((hx 0).mul (hx 1))).add
    ((((hx 0).mul (hx 3)).add ((hx 1).mul (hx 2))).C_mul α)).add
    ((((hx 0).mul (hx 2)).add ((hx 1).mul (hx 3))).C_mul β)

/-- Coefficients of `twoSiteSymbolPoly α β` are nonnegative when `0 ≤ α` and `0 ≤ β`. -/
theorem coeff_twoSiteSymbolPoly_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (m : Fin 4 →₀ ℕ) : 0 ≤ (twoSiteSymbolPoly α β).coeff m := by
  have hc : ∀ a b : Fin 4, 0 ≤ (MvPolynomial.X a * MvPolynomial.X b :
      MvPolynomial (Fin 4) ℝ).coeff m := fun a b ↦ by
    classical
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    split_ifs <;> norm_num
  rw [twoSiteSymbolPoly_def]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
  exact add_nonneg (add_nonneg (add_nonneg (hc _ _) (hc _ _))
    (mul_nonneg hα (add_nonneg (hc _ _) (hc _ _))))
    (mul_nonneg hβ (add_nonneg (hc _ _) (hc _ _)))

/-- The `4 × 4` symmetric Hessian matrix `H` of `twoSiteSymbolPoly α β`. -/
def twoSiteHessianMatrix (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, β, α], ![1, 0, α, β], ![β, α, 0, 1], ![α, β, 1, 0]]

theorem twoSiteHessianMatrix_def (α β : ℝ) :
    twoSiteHessianMatrix α β =
      Matrix.of ![![0, 1, β, α], ![1, 0, α, β], ![β, α, 0, 1], ![α, β, 1, 0]] := rfl

/-- The scalar Hessian of `twoSiteSymbolPoly α β` equals `twoSiteHessianMatrix α β`. -/
theorem scalarHessian_twoSiteSymbolPoly (α β : ℝ) :
    MvPolynomial.scalarHessian (twoSiteSymbolPoly α β) = twoSiteHessianMatrix α β := by
  ext i j
  rw [MvPolynomial.scalarHessian_apply, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one,
    twoSiteSymbolPoly_def]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  fin_cases i <;> fin_cases j <;>
    simp [twoSiteHessianMatrix_def, Finsupp.ext_iff, Fin.forall_fin_succ]

/-- Sign eigenvector `![1, 1, 1, 1]` with eigenvalue `1 + α + β`. -/
theorem twoSiteHessianMatrix_mulVec_sign0 (α β : ℝ) :
    twoSiteHessianMatrix α β *ᵥ ![1, 1, 1, 1] = (1 + α + β) • ![1, 1, 1, 1] := by
  ext i; fin_cases i <;>
    simp [twoSiteHessianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Sign eigenvector `![1, 1, -1, -1]` with eigenvalue `1 - α - β`. -/
theorem twoSiteHessianMatrix_mulVec_sign1 (α β : ℝ) :
    twoSiteHessianMatrix α β *ᵥ ![1, 1, -1, -1] = (1 - α - β) • ![1, 1, -1, -1] := by
  ext i; fin_cases i <;>
    simp [twoSiteHessianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Sign eigenvector `![1, -1, 1, -1]` with eigenvalue `-1 - α + β`. -/
theorem twoSiteHessianMatrix_mulVec_sign2 (α β : ℝ) :
    twoSiteHessianMatrix α β *ᵥ ![1, -1, 1, -1] = (-1 - α + β) • ![1, -1, 1, -1] := by
  ext i; fin_cases i <;>
    simp [twoSiteHessianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Sign eigenvector `![1, -1, -1, 1]` with eigenvalue `-1 + α - β`. -/
theorem twoSiteHessianMatrix_mulVec_sign3 (α β : ℝ) :
    twoSiteHessianMatrix α β *ᵥ ![1, -1, -1, 1] = (-1 + α - β) • ![1, -1, -1, 1] := by
  ext i; fin_cases i <;>
    simp [twoSiteHessianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- First eigenvalue of the local gate Hessian: `1 + α + β = 1 + exp((ϑ + 1) * s)`. -/
theorem localGate_eigenvalue0 (ϑ s : ℝ) :
    1 + localGateCoeffAlpha ϑ s + localGateCoeffBeta ϑ s = 1 + Real.exp ((ϑ + 1) * s) := by
  rw [add_assoc, localGateCoeffAlpha_add_beta]

/-- Second eigenvalue of the local gate Hessian: `1 - α - β = 1 - exp((ϑ + 1) * s)`. -/
theorem localGate_eigenvalue1 (ϑ s : ℝ) :
    1 - localGateCoeffAlpha ϑ s - localGateCoeffBeta ϑ s = 1 - Real.exp ((ϑ + 1) * s) := by
  rw [sub_sub, localGateCoeffAlpha_add_beta]

/-- Third eigenvalue of the local gate Hessian: `-1 - α + β = -1 - exp((ϑ - 1) * s)`. -/
theorem localGate_eigenvalue2 (ϑ s : ℝ) :
    -1 - localGateCoeffAlpha ϑ s + localGateCoeffBeta ϑ s = -1 - Real.exp ((ϑ - 1) * s) := by
  rw [show -1 - localGateCoeffAlpha ϑ s + localGateCoeffBeta ϑ s =
    -1 - (localGateCoeffAlpha ϑ s - localGateCoeffBeta ϑ s) by ring, localGateCoeffAlpha_sub_beta]

/-- Fourth eigenvalue of the local gate Hessian: `-1 + α - β = exp((ϑ - 1) * s) - 1`. -/
theorem localGate_eigenvalue3 (ϑ s : ℝ) :
    -1 + localGateCoeffAlpha ϑ s - localGateCoeffBeta ϑ s = Real.exp ((ϑ - 1) * s) - 1 := by
  rw [show -1 + localGateCoeffAlpha ϑ s - localGateCoeffBeta ϑ s =
    (localGateCoeffAlpha ϑ s - localGateCoeffBeta ϑ s) - 1 by ring, localGateCoeffAlpha_sub_beta]

/-- Quadratic-form diagonalization of `twoSiteHessianMatrix α β` in the sign eigenbasis. -/
theorem four_mul_toQuadraticForm'_twoSiteHessianMatrix (α β : ℝ) (v : Fin 4 → ℝ) :
    4 * (twoSiteHessianMatrix α β).toQuadraticForm' v =
      (1 + α + β) * (v 0 + v 1 + v 2 + v 3) ^ 2 +
        (1 - α - β) * (v 0 + v 1 - v 2 - v 3) ^ 2 +
        (-1 - α + β) * (v 0 - v 1 + v 2 - v 3) ^ 2 +
        (-1 + α - β) * (v 0 - v 1 - v 2 + v 3) ^ 2 := by
  simp [Matrix.toQuadraticForm'_apply, twoSiteHessianMatrix_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]
  ring

/-- For `s ≥ 0` and `-1 ≤ ϑ ≤ 1`, the two-site gate symbol `Ψ_{ϑ,s}` is Lorentzian of degree `2`.
-/
theorem isLorentzian_twoSiteSymbolPoly {ϑ s : ℝ} (hs : 0 ≤ s) (hϑ_ge : -1 ≤ ϑ)
    (hϑ_le : ϑ ≤ 1) :
    (twoSiteSymbolPoly (localGateCoeffAlpha ϑ s) (localGateCoeffBeta ϑ s)).IsLorentzian 2 := by
  rw [MvPolynomial.isLorentzian_two_iff_hasLorentzianSignature]
  refine ⟨isHomogeneous_twoSiteSymbolPoly _ _,
    coeff_twoSiteSymbolPoly_nonneg (localGateCoeffAlpha_nonneg ϑ s)
      (localGateCoeffBeta_nonneg hs), ?_⟩
  rw [scalarHessian_twoSiteSymbolPoly, Matrix.hasLorentzianSignature_iff,
    ← QuadraticForm.hasLorentzianBound_iff, QuadraticForm.hasLorentzianBound_iff_exists_ker]
  refine ⟨{ toFun := fun v ↦ v 0 + v 1 + v 2 + v 3
            map_add' := fun _ _ ↦ by simp; ring
            map_smul' := fun _ _ ↦ by simp; ring }, fun v hv ↦ ?_⟩
  have h4 := four_mul_toQuadraticForm'_twoSiteHessianMatrix
    (localGateCoeffAlpha ϑ s) (localGateCoeffBeta ϑ s) v
  have hker : v 0 + v 1 + v 2 + v 3 = 0 := hv
  rw [hker, zero_pow two_ne_zero, mul_zero, zero_add,
    localGate_eigenvalue1, localGate_eigenvalue2, localGate_eigenvalue3] at h4
  have h1 : 1 - Real.exp ((ϑ + 1) * s) ≤ 0 :=
    sub_nonpos.mpr (Real.one_le_exp (mul_nonneg (by linarith) hs))
  have h2 : -1 - Real.exp ((ϑ - 1) * s) ≤ 0 := by linarith [Real.exp_pos ((ϑ - 1) * s)]
  have h3 : Real.exp ((ϑ - 1) * s) - 1 ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs))
  have hnonpos : 4 * (twoSiteHessianMatrix (localGateCoeffAlpha ϑ s)
      (localGateCoeffBeta ϑ s)).toQuadraticForm' v ≤ 0 := by
    rw [h4]
    exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _))
      (mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)))
      (mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg _))
  linarith

/-- At `s = 0`, the two-site gate Hessian has eigenvalues `2, 0, -2, 0`. -/
theorem twoSiteHessianMatrix_zero_time_spectrum (ϑ : ℝ) :
    1 + localGateCoeffAlpha ϑ 0 + localGateCoeffBeta ϑ 0 = 2 ∧
      1 - localGateCoeffAlpha ϑ 0 - localGateCoeffBeta ϑ 0 = 0 ∧
      -1 - localGateCoeffAlpha ϑ 0 + localGateCoeffBeta ϑ 0 = -2 ∧
      -1 + localGateCoeffAlpha ϑ 0 - localGateCoeffBeta ϑ 0 = 0 := by
  simp; norm_num

private lemma not_isLorentzian_twoSiteSymbolPoly_of_posDef_pair {α β : ℝ}
    (u₁ u₂ : Fin 4 → ℝ) (hli : LinearIndependent ℝ ![u₁, u₂])
    (hpos : ∀ a b : ℝ, (a, b) ≠ (0, 0) →
      0 < (twoSiteHessianMatrix α β).toQuadraticForm' (a • u₁ + b • u₂)) :
    ¬ (twoSiteSymbolPoly α β).IsLorentzian 2 := by
  intro hL
  have hsig := (MvPolynomial.isLorentzian_two_iff_hasLorentzianSignature.mp hL).2.2
  rw [scalarHessian_twoSiteSymbolPoly, Matrix.hasLorentzianSignature_iff] at hsig
  let U := Submodule.span ℝ (Set.range ![u₁, u₂])
  have hU_pos : ((twoSiteHessianMatrix α β).toQuadraticForm'.restrict U).PosDef := by
    rintro ⟨x, hx⟩ hx0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    have hcab : c 0 • u₁ + c 1 • u₂ = x := by simpa [Fin.sum_univ_two] using hc
    have hne : (c 0, c 1) ≠ (0, 0) := fun h0 ↦
      hx0 (Subtype.ext (by rcases Prod.mk.inj h0 with ⟨h00, h01⟩; simp [← hcab, h00, h01]))
    rw [QuadraticMap.restrict_apply]; change 0 < (twoSiteHessianMatrix α β).toQuadraticForm' x
    rw [← hcab]; exact hpos (c 0) (c 1) hne
  have hle := le_sigPos_of_posDef _ hU_pos
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
  omega

private lemma pos_weighted_two_squares {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hab : (a, b) ≠ (0, 0)) : 0 < c₁ * (4 * a) ^ 2 + c₂ * (4 * b) ^ 2 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
    rw [ha, mul_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    exact mul_pos hc₂ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hb))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos hc₁ (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) ha)))
      (mul_nonneg hc₂.le (sq_nonneg _))

/-- For `ϑ < -1` and `s > 0`, `twoSiteSymbolPoly (α(ϑ, s)) (β(ϑ, s))` is not Lorentzian. -/
theorem not_isLorentzian_twoSiteSymbolPoly_of_lt_neg_one {ϑ s : ℝ} (hϑ : ϑ < -1) (hs : 0 < s) :
    ¬ (twoSiteSymbolPoly (localGateCoeffAlpha ϑ s) (localGateCoeffBeta ϑ s)).IsLorentzian 2 := by
  let u₁ : Fin 4 → ℝ := ![1, 1, 1, 1]; let u₂ : Fin 4 → ℝ := ![1, 1, -1, -1]
  have hli : LinearIndependent ℝ ![u₁, u₂] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 := congrFun hc 0; have h2 := congrFun hc 2
    simp [u₁, u₂, Fin.sum_univ_two] at h0 h2; fin_cases i <;> (dsimp; linarith)
  refine not_isLorentzian_twoSiteSymbolPoly_of_posDef_pair u₁ u₂ hli fun a b hab ↦ ?_
  have h4 : 4 * (twoSiteHessianMatrix (localGateCoeffAlpha ϑ s)
      (localGateCoeffBeta ϑ s)).toQuadraticForm' (a • u₁ + b • u₂) =
      (1 + Real.exp ((ϑ + 1) * s)) * (4 * a) ^ 2 +
        (1 - Real.exp ((ϑ + 1) * s)) * (4 * b) ^ 2 := by
    rw [four_mul_toQuadraticForm'_twoSiteHessianMatrix, localGate_eigenvalue0,
      localGate_eigenvalue1]
    simp [u₁, u₂]; ring
  have hexp_lt : Real.exp ((ϑ + 1) * s) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hs)
  have hsum := pos_weighted_two_squares
    (show 0 < 1 + Real.exp ((ϑ + 1) * s) by linarith [Real.exp_pos ((ϑ + 1) * s)])
    (sub_pos.mpr hexp_lt) hab
  linarith

/-- For `1 < ϑ` and `s > 0`, `twoSiteSymbolPoly (α(ϑ, s)) (β(ϑ, s))` is not Lorentzian. -/
theorem not_isLorentzian_twoSiteSymbolPoly_of_one_lt {ϑ s : ℝ} (hϑ : 1 < ϑ) (hs : 0 < s) :
    ¬ (twoSiteSymbolPoly (localGateCoeffAlpha ϑ s) (localGateCoeffBeta ϑ s)).IsLorentzian 2 := by
  let u₁ : Fin 4 → ℝ := ![1, 1, 1, 1]; let u₂ : Fin 4 → ℝ := ![1, -1, -1, 1]
  have hli : LinearIndependent ℝ ![u₁, u₂] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp [u₁, u₂, Fin.sum_univ_two] at h0 h1; fin_cases i <;> (dsimp; linarith)
  refine not_isLorentzian_twoSiteSymbolPoly_of_posDef_pair u₁ u₂ hli fun a b hab ↦ ?_
  have h4 : 4 * (twoSiteHessianMatrix (localGateCoeffAlpha ϑ s)
      (localGateCoeffBeta ϑ s)).toQuadraticForm' (a • u₁ + b • u₂) =
      (1 + Real.exp ((ϑ + 1) * s)) * (4 * a) ^ 2 +
        (Real.exp ((ϑ - 1) * s) - 1) * (4 * b) ^ 2 := by
    rw [four_mul_toQuadraticForm'_twoSiteHessianMatrix, localGate_eigenvalue0,
      localGate_eigenvalue3]
    simp [u₁, u₂]; ring
  have hexp_gt : 1 < Real.exp ((ϑ - 1) * s) := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hs)
  have hsum := pos_weighted_two_squares
    (show 0 < 1 + Real.exp ((ϑ + 1) * s) by linarith [Real.exp_pos ((ϑ + 1) * s)])
    (sub_pos.mpr hexp_gt) hab
  linarith

end TwoSiteSymbol

/-! ### 4. Full Bounded Symbol and Local Preserver Lemma -/

section FullSymbolAndLocalPreserver

variable {V : Type*}

private lemma choose_prod_boundedMultiIdx [Fintype V] (p : BoundedIdx V) :
    (∏ x : Option V, ((tokenKappa V x).choose (boundedMultiIdx p x) : ℝ)) =
      ((Fintype.card V).choose (p.1 : ℕ) : ℝ) := by
  classical
  rw [Fintype.prod_option, tokenKappa_none, boundedMultiIdx_none]
  have h1 : (∏ v : V, ((tokenKappa V (some v)).choose (boundedMultiIdx p (some v)) : ℝ)) = 1 :=
    Finset.prod_eq_one fun v _ ↦ by
      rw [tokenKappa_some, boundedMultiIdx_some]; split_ifs <;> simp
  rw [h1, mul_one]

private lemma finsuppOfFun_tokenKappa_sub_boundedMultiIdx [Fintype V] [DecidableEq V]
    (p : BoundedIdx V) :
    MvPolynomial.finsuppOfFun (tokenKappa V) - boundedMultiIdx p =
      Finsupp.single none (Fintype.card V - (p.1 : ℕ)) +
        ∑ v ∈ Finset.univ \ p.2, Finsupp.single (some v) 1 := by
  have hsum : ∀ (T : Finset V) (x : Option V),
      (∑ v ∈ T, Finsupp.single (some v : Option V) 1) x =
        match x with | none => 0 | some u => if u ∈ T then 1 else 0 := fun T x ↦ by
    rw [Finset.sum_apply']
    cases x with
    | none => exact Finset.sum_eq_zero fun _ _ ↦ Finsupp.single_eq_of_ne (by simp)
    | some u => simp only [Finsupp.single_apply, Option.some.injEq, Finset.sum_ite_eq']
  ext x; cases x with
  | none =>
    rw [Finsupp.tsub_apply, MvPolynomial.finsuppOfFun_apply, tokenKappa_none,
      boundedMultiIdx_none, Finsupp.add_apply, Finsupp.single_eq_same, hsum, add_zero]
  | some v =>
    rw [Finsupp.tsub_apply, MvPolynomial.finsuppOfFun_apply, tokenKappa_some,
      boundedMultiIdx_some, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add, hsum]
    by_cases hv : v ∈ p.2 <;> simp [hv]

private lemma rename_monomial_finsupp_sub [Fintype V] [DecidableEq V] (p : BoundedIdx V) :
    MvPolynomial.rename (Sum.inr : Option V → Option V ⊕ Option V)
        (MvPolynomial.monomial (MvPolynomial.finsuppOfFun (tokenKappa V) - boundedMultiIdx p)
          (1 : ℝ)) =
      MvPolynomial.X (Sum.inr none) ^ (Fintype.card V - (p.1 : ℕ)) *
        ∏ v ∈ Finset.univ \ p.2, MvPolynomial.X (Sum.inr (some v)) := by
  have hmadd : ∀ a b : Option V ⊕ Option V →₀ ℕ, MvPolynomial.monomial (a + b) (1 : ℝ) =
      MvPolynomial.monomial a 1 * MvPolynomial.monomial b 1 :=
    fun a b ↦ by rw [MvPolynomial.monomial_mul_monomial, mul_one]
  rw [finsuppOfFun_tokenKappa_sub_boundedMultiIdx, MvPolynomial.rename_monomial,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single, hmadd, ← MvPolynomial.X_pow_eq_monomial]
  congr 1
  induction (Finset.univ \ p.2) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hmadd,
      Finset.prod_insert ha, ← ih, MvPolynomial.X]

private lemma rename_inl_boundedBasisMonomial [Fintype V] (p : BoundedIdx V) :
    MvPolynomial.rename (Sum.inl : Option V → Option V ⊕ Option V) (boundedBasisMonomial p) =
      MvPolynomial.X (Sum.inl none) ^ (p.1 : ℕ) *
        ∏ v ∈ p.2, MvPolynomial.X (Sum.inl (some v)) := by
  rw [boundedBasisMonomial_def, map_mul, map_pow, MvPolynomial.rename_X, map_prod]
  congr 1; exact Finset.prod_congr rfl fun v _ ↦ MvPolynomial.rename_X _ _

private lemma filter_sdiff_pair_eq [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    (Finset.univ : Finset (Finset V)).filter (fun S ↦ S \ {i, j} = R) =
      {R, insert i R, insert j R, insert i (insert j R)} := by
  ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun hS ↦ ?_, fun h ↦ ?_⟩
  · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      [(right; right; right); (right; left); (right; right; left); left] <;>
      (ext x; rw [← hS]; by_cases hxi : x = i <;> by_cases hxj : x = j <;>
        simp [hxi, hxj, hi, hj, hij, hij.symm])
  · rcases h with rfl | rfl | rfl | rfl <;> ext x <;>
      by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp [hxi, hxj, hij, hij.symm, hiR, hjR]

private lemma compl_sdiff_pair_eq [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    {R : Finset V} (hiR : i ∉ R) (hjR : j ∉ R) :
    let R' := (Finset.univ \ {i, j}) \ R
    Finset.univ \ R = insert i (insert j R') ∧ Finset.univ \ insert i R = insert j R' ∧
      Finset.univ \ insert j R = insert i R' ∧ Finset.univ \ insert i (insert j R) = R' := by
  intro R'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    simp [R', hxi, hxj, hij, hij.symm, hiR, hjR]

/-- **Full bounded-degree symbol (`eq:full-symbol`)**: on `κ = (n, 1, ..., 1)`, the symbol of
`localGatePoly {i, j} ϑ s` factors into `(y_L + y_R)^n`, the spectator product over
`r ∉ {i, j}`, and the two-site symbol `Ψ_{ϑ, s}`. -/
theorem boundedSymbol_localGatePoly [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (ϑ s : ℝ) :
    MvPolynomial.boundedSymbol (tokenKappa V) (localGatePoly {i, j} ϑ s) =
      (MvPolynomial.X (Sum.inl none) + MvPolynomial.X (Sum.inr none)) ^ Fintype.card V *
        (∏ r ∈ Finset.univ \ {i, j},
          (MvPolynomial.X (Sum.inl (some r)) + MvPolynomial.X (Sum.inr (some r)))) *
        MvPolynomial.rename
          ![Sum.inl (some i), Sum.inl (some j), Sum.inr (some i), Sum.inr (some j)]
          (twoSiteSymbolPoly (localGateCoeffAlpha ϑ s) (localGateCoeffBeta ϑ s)) := by
  let U : Finset V := Finset.univ \ {i, j}
  let α := localGateCoeffAlpha ϑ s; let β := localGateCoeffBeta ϑ s
  let yL : MvPolynomial (Option V ⊕ Option V) ℝ := MvPolynomial.X (Sum.inl none)
  let yR : MvPolynomial (Option V ⊕ Option V) ℝ := MvPolynomial.X (Sum.inr none)
  let zL : V → MvPolynomial (Option V ⊕ Option V) ℝ := fun v ↦ MvPolynomial.X (Sum.inl (some v))
  let zR : V → MvPolynomial (Option V ⊕ Option V) ℝ := fun v ↦ MvPolynomial.X (Sum.inr (some v))
  let Ψ : MvPolynomial (Option V ⊕ Option V) ℝ :=
    zR i * zR j + zL i * zL j + MvPolynomial.C α * (zL i * zR j + zL j * zR i) +
      MvPolynomial.C β * (zL i * zR i + zL j * zR j)
  have hΨ : MvPolynomial.rename
      ![Sum.inl (some i), Sum.inl (some j), Sum.inr (some i), Sum.inr (some j)]
      (twoSiteSymbolPoly α β) = Ψ := by simp [twoSiteSymbolPoly_def, Ψ, zL, zR]
  have hy_pow : (yL + yR) ^ Fintype.card V =
      ∑ q : Fin (Fintype.card V + 1), ((Fintype.card V).choose (q : ℕ) : ℝ) •
        (yL ^ (q : ℕ) * yR ^ (Fintype.card V - (q : ℕ))) := by
    rw [add_pow]; symm
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ ((Fintype.card V).choose m : ℝ) • (yL ^ m * yR ^ (Fintype.card V - m)))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, ← map_natCast (MvPolynomial.C : ℝ →+* _)]; ring
  have hU_prod : (∏ r ∈ U, (zL r + zR r)) =
      ∑ R ∈ U.powerset, (∏ r ∈ R, zL r) * ∏ r ∈ U \ R, zR r := Finset.prod_add _ _ U
  rw [MvPolynomial.boundedSymbol_def]
  have hbij : (∑ γ ∈ MvPolynomial.finsuppIic (tokenKappa V),
      (∏ x : Option V, ((tokenKappa V x).choose (γ x) : ℝ)) •
        (MvPolynomial.rename (Sum.inl : Option V → Option V ⊕ Option V)
            (localGatePoly {i, j} ϑ s (MvPolynomial.monomial γ 1)) *
          MvPolynomial.rename Sum.inr
            (MvPolynomial.monomial (MvPolynomial.finsuppOfFun (tokenKappa V) - γ) 1))) =
      ∑ p : BoundedIdx V, ((Fintype.card V).choose (p.1 : ℕ) : ℝ) •
        (MvPolynomial.rename (Sum.inl : Option V → Option V ⊕ Option V)
            (localGatePoly {i, j} ϑ s (boundedBasisMonomial p)) *
          (yR ^ (Fintype.card V - (p.1 : ℕ)) * ∏ v ∈ Finset.univ \ p.2, zR v)) := by
    refine (Finset.sum_bij (fun p _ ↦ boundedMultiIdx p) ?_
      (fun _ _ _ _ h ↦ boundedMultiIdx_injective h) ?_ ?_).symm
    · intro p _; rw [MvPolynomial.mem_finsuppIic]; rintro (none | v)
      · rw [boundedMultiIdx_none, tokenKappa_none]; exact Nat.lt_succ_iff.mp p.1.2
      · rw [boundedMultiIdx_some, tokenKappa_some]; split_ifs <;> simp
    · intro γ hγ
      obtain ⟨p, hp⟩ := exists_boundedIdx_of_le_tokenKappa (MvPolynomial.mem_finsuppIic.mp hγ)
      exact ⟨p, Finset.mem_univ p, hp⟩
    · intro p _
      rw [choose_prod_boundedMultiIdx, boundedBasisMonomial_eq_monomial,
        rename_monomial_finsupp_sub]
  rw [hbij, Fintype.sum_prod_type]; dsimp only
  have hinner : ∀ q : Fin (Fintype.card V + 1), (∑ S : Finset V,
      ((Fintype.card V).choose (q : ℕ) : ℝ) •
        (MvPolynomial.rename (Sum.inl : Option V → Option V ⊕ Option V)
            (localGatePoly {i, j} ϑ s (boundedBasisMonomial (q, S))) *
          (yR ^ (Fintype.card V - (q : ℕ)) * ∏ v ∈ Finset.univ \ S, zR v))) =
      ((Fintype.card V).choose (q : ℕ) : ℝ) • (yL ^ (q : ℕ) * yR ^ (Fintype.card V - (q : ℕ))) *
        (∑ R ∈ U.powerset, (∏ r ∈ R, zL r) * ∏ r ∈ U \ R, zR r) * Ψ := by
    intro q
    rw [← Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (g := fun S : Finset V ↦ S \ {i, j}) (t := U.powerset) fun S _ ↦
        Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩]
    have hR_sum : ∀ R ∈ U.powerset,
        (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ S \ {i, j} = R),
          MvPolynomial.rename (Sum.inl : Option V → Option V ⊕ Option V)
              (localGatePoly {i, j} ϑ s (boundedBasisMonomial (q, S))) *
            (yR ^ (Fintype.card V - (q : ℕ)) * ∏ v ∈ Finset.univ \ S, zR v)) =
          (yL ^ (q : ℕ) * yR ^ (Fintype.card V - (q : ℕ))) *
            ((∏ r ∈ R, zL r) * ∏ r ∈ U \ R, zR r) * Ψ := by
      intro R hRU
      have hRU' := fun {x} (hx : x ∈ R) ↦ Finset.mem_sdiff.mp (Finset.mem_powerset.mp hRU hx)
      have hiR : i ∉ R := fun hi ↦ (hRU' hi).2 (Finset.mem_insert_self i _)
      have hjR : j ∉ R :=
        fun hj ↦ (hRU' hj).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      have hne : ∀ {x : V} {A B : Finset V}, x ∈ A → x ∉ B → A ≠ B := fun hA hB h ↦ hB (h ▸ hA)
      rw [filter_sdiff_pair_eq hij hiR hjR,
        Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(hne (Finset.mem_insert_self i R) hiR).symm,
            (hne (Finset.mem_insert_self j R) hjR).symm,
            (hne (Finset.mem_insert_self i _) hiR).symm⟩),
        Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne (Finset.mem_insert_self i R) (by simp [hij, hiR]),
            (hne (Finset.mem_insert_of_mem (Finset.mem_insert_self j R))
              (by simp [hij.symm, hjR])).symm⟩),
        Finset.sum_insert (by
          simp only [Finset.mem_singleton]
          exact (hne (Finset.mem_insert_self i _) (by simp [hij, hiR])).symm),
        Finset.sum_singleton]
      obtain ⟨hc0, hc1, hc2, hc3⟩ := compl_sdiff_pair_eq hij hiR hjR
      have hi_insR : i ∉ insert j R := by simp [hij, hiR]
      have hiR' : i ∉ U \ R := by simp [U]
      have hjR' : j ∉ U \ R := by simp [U]
      have hi_insR' : i ∉ insert j (U \ R) := by simp [U, hij]
      rw [localGatePoly_apply_pair_none ϑ s q hiR hjR,
        localGatePoly_apply_pair_left hij ϑ s q hiR hjR,
        localGatePoly_apply_pair_right hij ϑ s q hiR hjR,
        localGatePoly_apply_pair_both hij ϑ s q R]
      simp only [map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.smul_eq_C_mul,
        rename_inl_boundedBasisMonomial]
      rw [Finset.prod_insert hiR, Finset.prod_insert hi_insR, Finset.prod_insert hjR,
        hc0, hc1, hc2, hc3, Finset.prod_insert hi_insR', Finset.prod_insert hjR',
        Finset.prod_insert hiR']
      dsimp only [yL, yR, zL, zR, Ψ, α, β]; ring
    rw [Finset.sum_congr rfl hR_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hinner q, ← Finset.sum_mul, ← Finset.sum_mul,
    hy_pow, hU_prod, hΨ]

/-- For `|e| = 2`, `s ≥ 0`, and `-1 ≤ ϑ ≤ 1`, `boundedSymbol (tokenKappa V) (localGatePoly e ϑ s)`
is Lorentzian of degree `∑ x, tokenKappa V x = 2 * |V|`. -/
theorem isLorentzian_boundedSymbol_localGatePoly [Fintype V] {e : Finset V} (he : e.card = 2)
    {ϑ s : ℝ} (hs : 0 ≤ s) (hϑ_ge : -1 ≤ ϑ) (hϑ_le : ϑ ≤ 1) :
    (MvPolynomial.boundedSymbol (tokenKappa V) (localGatePoly e ϑ s)).IsLorentzian
      (∑ x : Option V, tokenKappa V x) := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp he
  rw [boundedSymbol_localGatePoly hij ϑ s]
  have hlin : ∀ a b : Option V ⊕ Option V,
      (MvPolynomial.X a + MvPolynomial.X b : MvPolynomial (Option V ⊕ Option V) ℝ).IsLorentzian 1 :=
    fun a b ↦ MvPolynomial.isLorentzian_one_iff.mpr
      ⟨(MvPolynomial.isHomogeneous_X ℝ a).add (MvPolynomial.isHomogeneous_X ℝ b), fun m ↦ by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
          MvPolynomial.coeff_X]
        split_ifs <;> norm_num⟩
  have hy : ((MvPolynomial.X (Sum.inl none) +
      MvPolynomial.X (Sum.inr none) : MvPolynomial (Option V ⊕ Option V) ℝ) ^
      Fintype.card V).IsLorentzian (Fintype.card V) := by
    simpa using MvPolynomial.isLorentzian_finset_prod (Finset.range (Fintype.card V))
      (fun _ ↦ (MvPolynomial.X (Sum.inl none) + MvPolynomial.X (Sum.inr none) :
        MvPolynomial (Option V ⊕ Option V) ℝ)) (fun _ ↦ 1) (fun _ _ ↦ hlin _ _)
  have hU : (∏ r ∈ Finset.univ \ {i, j},
      (MvPolynomial.X (Sum.inl (some r)) +
        MvPolynomial.X (Sum.inr (some r)) : MvPolynomial (Option V ⊕ Option V) ℝ)).IsLorentzian
      (Finset.univ \ {i, j} : Finset V).card := by
    simpa using MvPolynomial.isLorentzian_finset_prod (Finset.univ \ {i, j})
      (fun r ↦ (MvPolynomial.X (Sum.inl (some r)) +
        MvPolynomial.X (Sum.inr (some r)) : MvPolynomial (Option V ⊕ Option V) ℝ))
      (fun _ ↦ 1) (fun _ _ ↦ hlin _ _)
  have hΨ : (MvPolynomial.rename
      ![Sum.inl (some i), Sum.inl (some j), Sum.inr (some i), Sum.inr (some j)]
      (twoSiteSymbolPoly (localGateCoeffAlpha ϑ s) (localGateCoeffBeta ϑ s))).IsLorentzian 2 :=
    (isLorentzian_twoSiteSymbolPoly hs hϑ_ge hϑ_le).rename _
  have hdeg : Fintype.card V + (Finset.univ \ {i, j} : Finset V).card + 2 =
      ∑ x : Option V, tokenKappa V x := by
    have hcard_le : 2 ≤ Fintype.card V := by
      rw [← Finset.card_pair hij]; exact Finset.card_le_univ _
    have hcard_sdiff : (Finset.univ \ {i, j} : Finset V).card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hij]
    rw [hcard_sdiff, Fintype.sum_option, tokenKappa_none]
    simp only [tokenKappa_some, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  rw [← hdeg]; exact (hy.mul hU).mul hΨ

/-- **Local preserver (`lem:local`)**: for `|e| = 2`, `s ≥ 0`, and `-1 ≤ ϑ ≤ 1`,
`localGatePoly e ϑ s` preserves Lorentzian polynomials satisfying `HasDegBound (tokenKappa V)`. -/
theorem isLorentzian_localGatePoly [Fintype V] {e : Finset V} (he : e.card = 2) {ϑ s : ℝ}
    (hs : 0 ≤ s) (hϑ_ge : -1 ≤ ϑ) (hϑ_le : ϑ ≤ 1) {d : ℕ} {f : MvPolynomial (Option V) ℝ}
    (hf : f.IsLorentzian d) (hb : MvPolynomial.HasDegBound (tokenKappa V) f) :
    (localGatePoly e ϑ s f).IsLorentzian d :=
  MvPolynomial.IsLorentzian.map_of_boundedSymbol
    (isLorentzian_boundedSymbol_localGatePoly he hs hϑ_ge hϑ_le) hf hb

end FullSymbolAndLocalPreserver

end Papers.arxiv_2609_25037
