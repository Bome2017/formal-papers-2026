/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Topology.Algebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Basic lemmas on diagonal states, codeword bias, and Haar concentration (Section 3)

This module formalizes all four lemmas of Section 3 (`main.tex:187-366`):

* **Lemma 3.1 (`lem:diagonal-pauli`, `main.tex:192-206`)**: `diagonal_pauli_Z_expect` and
  `diagonal_pauli_XY_expect`.
* **Lemma 3.2 (`lem:bias-weight`, `main.tex:229-241`)**: `bias_weight_eq` and
  `bias_weight_padded_eq`.
* **Lemma 3.3 (`lem:pauli-expectation-concentration`, `main.tex:272-280`)**:
  `pauli_expectation_concentration` and `exists_pauli_expectation_concentration` (proved
  unconditionally with explicit constant `c₀ = 1 / 16` via the complex Gaussian representation of
  the Haar sphere measure and Chernoff/Markov bounds).
* **Lemma 3.4 (`lem:pauli-flat-encoding`, `main.tex:292-301`)**: `pauli_flat_encoding` (proved
  via Haar unitary invariance, a `6 * (4^c - 1)` union bound, and the polarization identity).
-/

public section

namespace Papers.arxiv_2606_19545

open scoped ComplexOrder InnerProductSpace NNReal ENNReal
open Cslib.Quantum Matrix Finset MeasureTheory ProbabilityTheory

/-! ### Lemma 3.1: Pauli expectations of diagonal states (`main.tex:192-206`) -/

/-- The diagonal density matrix `ρ_V = 𝔼_V[|V⟩⟨V|]` associated with a distribution `μ` on
`𝔽₂^n` (`main.tex:196`). -/
noncomputable def diagonalDensityMatrix {n : ℕ} (μ : PMF (Fin n → ZMod 2)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun y => ((μ (fun i => boolToZMod2 (y i))).toReal : ℂ)

theorem diagonalDensityMatrix_apply {n : ℕ} (μ : PMF (Fin n → ZMod 2)) (y z : Fin n → Bool) :
    diagonalDensityMatrix μ y z =
      if y = z then ((μ (fun i => boolToZMod2 (y i))).toReal : ℂ) else 0 := by
  simp [diagonalDensityMatrix, Matrix.diagonal_apply]

/-- Bijection between `Fin n → Bool` and `Fin n → ZMod 2` via `boolToZMod2` / `zmod2ToBool`. -/
def bitVecEquivZMod2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun y i := boolToZMod2 (y i)
  invFun v i := zmod2ToBool (v i)
  left_inv y := funext fun i => zmod2ToBool_boolToZMod2 (y i)
  right_inv v := funext fun i => boolToZMod2_zmod2ToBool (v i)

/-- Every diagonal state `ρ_V = 𝔼_V[|V⟩⟨V|]` is a valid density matrix. -/
theorem isDensityMatrix_diagonalDensityMatrix {n : ℕ} (μ : PMF (Fin n → ZMod 2)) :
    IsDensityMatrix (diagonalDensityMatrix μ) := by
  constructor
  · rw [diagonalDensityMatrix, Matrix.posSemidef_diagonal_iff]
    intro y
    exact_mod_cast ENNReal.toReal_nonneg
  · simp only [diagonalDensityMatrix, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    have hsum := Fintype.sum_equiv (bitVecEquivZMod2 n)
      (fun y : Fin n → Bool => ((μ (fun i => boolToZMod2 (y i))).toReal : ℂ))
      (fun v : Fin n → ZMod 2 => ((μ v).toReal : ℂ)) (fun _ => rfl)
    rw [hsum, ← Complex.ofReal_sum]
    have hone : ∑ v : Fin n → ZMod 2, (μ v).toReal = 1 := by
      have htsum := μ.tsum_coe
      rw [tsum_fintype] at htsum
      have hne : ∀ v : Fin n → ZMod 2, μ v ≠ ⊤ := fun v => μ.apply_ne_top v
      have h := congrArg ENNReal.toReal htsum
      rw [ENNReal.toReal_sum (fun v _ => hne v), ENNReal.toReal_one] at h
      exact h
    rw [hone, Complex.ofReal_one]

/-- **Lemma 3.1 (Part 1, `lem:diagonal-pauli`, `main.tex:198-201`)**: For any diagonal state
`ρ_V = 𝔼_V[|V⟩⟨V|]` and `x ∈ 𝔽₂^n`, `Tr(Z^x ρ_V) = 𝔼_V[(-1)^{x · V}]`. -/
theorem diagonal_pauli_Z_expect {n : ℕ} (μ : PMF (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    pauliExpect (pauliZString x) (diagonalDensityMatrix μ) =
      ∑ v : Fin n → ZMod 2, ((μ v).toReal : ℂ) * (-1 : ℂ) ^ (x ⬝ᵥ v).val := by
  rw [pauliExpect_eq_trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, diagonalDensityMatrix_apply, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, pauliMatrix_pauliZString_apply,
    ite_true]
  refine Fintype.sum_equiv (bitVecEquivZMod2 n) _ _ fun y => ?_
  simp only [bitVecEquivZMod2, Equiv.coe_fn_mk]
  ring

/-- **Lemma 3.1 (Part 2, `lem:diagonal-pauli`, `main.tex:202-205`)**: If a Pauli string `P`
contains at least one `X` or `Y`, then `Tr(P ρ_V) = 0`. -/
theorem diagonal_pauli_XY_expect {n : ℕ} (μ : PMF (Fin n → ZMod 2)) {P : PauliString n}
    (hP : ∃ i : Fin n, P i = .X ∨ P i = .Y) :
    pauliExpect P (diagonalDensityMatrix μ) = 0 := by
  rw [pauliExpect_eq_trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, diagonalDensityMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_eq_zero fun y _ => by rw [pauliMatrix_diag_eq_zero_of_X_or_Y hP y, zero_mul]

/-! ### Lemma 3.2: Bias–weight identity (`main.tex:229-241`) -/

private theorem zmod2_neg_one_pow (a : ZMod 2) :
    (-1 : ℝ) ^ a.val = if a = 0 then 1 else -1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · have ha : a = 0 := ZMod.val_injective 2 (by rw [h, ZMod.val_zero])
    simp [ha]
  · have ha : a = 1 := ZMod.val_injective 2 (by rw [h, ZMod.val_one])
    simp [ha, ZMod.val_one]

/-- **Lemma 3.2 (Part 1, `lem:bias-weight`, `main.tex:231-235`)**: For `G ∈ 𝔽₂^{r × m}` with
columns `g_1, …, g_m` and any `x ∈ 𝔽₂^r`, `∑_j (-1)^{x · g_j} = m - 2 wt(x G)`. -/
theorem bias_weight_eq {r m : ℕ} (G : Matrix (Fin r) (Fin m) (ZMod 2)) (x : Fin r → ZMod 2) :
    ∑ j : Fin m, (-1 : ℝ) ^ (x ⬝ᵥ fun i => G i j).val =
      (m : ℝ) - 2 * (hammingNorm (x ᵥ* G) : ℝ) := by
  have hterm (j : Fin m) :
      (-1 : ℝ) ^ (x ⬝ᵥ fun i => G i j).val = 1 - 2 * (if (x ᵥ* G) j ≠ 0 then (1 : ℝ) else 0) := by
    have hdot : (x ⬝ᵥ fun i => G i j) = (x ᵥ* G) j := rfl
    rw [hdot, zmod2_neg_one_pow]
    by_cases h : (x ᵥ* G) j = 0 <;> simp [h] ; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 2
  simp only [hammingNorm, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast; rfl

/-- **Lemma 3.2 (Part 2, `lem:bias-weight`, `main.tex:236-240`)**: Appending `N - m` zero columns
yields `∑_{j=1}^N (-1)^{x · g̃_j} = N - 2 wt(x G)`. -/
theorem bias_weight_padded_eq {r m N : ℕ} (hmN : m ≤ N) (G : Matrix (Fin r) (Fin m) (ZMod 2))
    (gTilde : Fin N → Fin r → ZMod 2)
    (hg : ∀ j : Fin N, gTilde j = if h : j.val < m then fun i => G i ⟨j.val, h⟩ else 0)
    (x : Fin r → ZMod 2) :
    ∑ j : Fin N, (-1 : ℝ) ^ (x ⬝ᵥ gTilde j).val =
      (N : ℝ) - 2 * (hammingNorm (x ᵥ* G) : ℝ) := by
  let e : Fin N ≃ Fin m ⊕ Fin (N - m) :=
    (finCongr (by omega : N = m + (N - m))).trans finSumFinEquiv.symm
  rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_sum_type]
  have hleft :
      (∑ j : Fin m, (-1 : ℝ) ^ (x ⬝ᵥ gTilde (e.symm (Sum.inl j))).val) =
        ∑ j : Fin m, (-1 : ℝ) ^ (x ⬝ᵥ fun i => G i j).val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hval : (e.symm (Sum.inl j)).val = j.val := by simp [e]
    rw [hg, dite_eq_left (by omega)]
    exact congrArg (fun k => (-1 : ℝ) ^ (x ⬝ᵥ fun i => G i k).val) (Fin.ext hval)
  have hright :
      (∑ k : Fin (N - m), (-1 : ℝ) ^ (x ⬝ᵥ gTilde (e.symm (Sum.inr k))).val) =
        ((N - m : ℕ) : ℝ) := by
    have h1 (k : Fin (N - m)) :
        (-1 : ℝ) ^ (x ⬝ᵥ gTilde (e.symm (Sum.inr k))).val = 1 := by
      have hval : (e.symm (Sum.inr k)).val = m + k.val := by simp [e]
      rw [hg, dite_eq_right (by omega), dotProduct_zero, ZMod.val_zero, pow_zero]
    simp [h1]
  rw [hleft, hright, bias_weight_eq]
  have hNm : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN
  linarith

/-! ### Haar measure on the unit sphere of `ℂ^D` and Levy concentration (Lemma 3.3) -/

/-- Real-to-complex linear isomorphism `(Fin D × Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin D)`
identifying real and imaginary parts of each coordinate. -/
noncomputable def realToComplexEquiv (D : ℕ) :
    (Fin D × Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin D) where
  toFun z := WithLp.toLp 2 fun j => (⟨z (j, 0), z (j, 1)⟩ : ℂ)
  invFun v p := if p.2 = 0 then (v.ofLp p.1).re else (v.ofLp p.1).im
  map_add' z₁ z₂ := by ext j; apply Complex.ext <;> simp
  map_smul' c z := by ext j; apply Complex.ext <;> simp
  left_inv z := by
    funext ⟨j, k⟩
    fin_cases k <;> simp
  right_inv v := by
    ext j
    simp

private theorem norm_sq_realToComplexEquiv (D : ℕ) (z : Fin D × Fin 2 → ℝ) :
    ‖realToComplexEquiv D z‖ ^ 2 = ∑ p : Fin D × Fin 2, (z p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  change ‖(⟨z (j, 0), z (j, 1)⟩ : ℂ)‖ ^ 2 = z (j, 0) ^ 2 + z (j, 1) ^ 2
  rw [Complex.sq_norm, Complex.normSq_mk, sq, sq]

private theorem continuous_realToComplexEquiv (D : ℕ) :
    Continuous (realToComplexEquiv D) :=
  (realToComplexEquiv D).toLinearMap.continuous_of_finiteDimensional

private theorem continuous_realToComplexEquiv_symm (D : ℕ) :
    Continuous (realToComplexEquiv D).symm :=
  (realToComplexEquiv D).symm.toLinearMap.continuous_of_finiteDimensional

/-- Normalization map onto the unit sphere of `ℂ^D` (with a fixed unit fallback at `0`, which
has measure zero under the complex Gaussian measure). -/
noncomputable def normalizeSphere {D : ℕ} (hD : 0 < D) (v : EuclideanSpace ℂ (Fin D)) :
    EuclideanSpace ℂ (Fin D) :=
  if v = 0 then EuclideanSpace.single ⟨0, hD⟩ (1 : ℂ) else (‖v‖ : ℂ)⁻¹ • v

private theorem measurable_normalizeSphere {D : ℕ} (hD : 0 < D) :
    Measurable (normalizeSphere hD) := by
  unfold normalizeSphere
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Complex.continuous_ofReal.comp continuous_norm).measurable.inv.smul measurable_id

private theorem norm_normalizeSphere {D : ℕ} (hD : 0 < D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖normalizeSphere hD v‖ = 1 := by
  unfold normalizeSphere
  split_ifs with h0
  · simp
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

/-- Standard complex Gaussian product measure on `ℝ^{2D} ≃ ℂ^D`. -/
private noncomputable def stdGaussianPi (D : ℕ) : Measure (Fin D × Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin D × Fin 2 => ProbabilityTheory.gaussianReal 0 1

private instance isProbabilityMeasure_stdGaussianPi (D : ℕ) :
    IsProbabilityMeasure (stdGaussianPi D) := by
  unfold stdGaussianPi
  infer_instance

/-- The **Haar (rotation-invariant) probability measure** on the unit sphere of `ℂ^D`, realized
as the pushforward of the standard complex Gaussian on `ℂ^D` under radial normalization. -/
noncomputable def haarSphereMeasure (D : ℕ) (hD : 0 < D) : Measure (EuclideanSpace ℂ (Fin D)) :=
  (stdGaussianPi D).map (normalizeSphere hD ∘ realToComplexEquiv D)

/-- `haarSphereMeasure D hD` is a probability measure. -/
theorem isProbabilityMeasure_haarSphereMeasure (D : ℕ) (hD : 0 < D) :
    IsProbabilityMeasure (haarSphereMeasure D hD) := by
  constructor
  rw [haarSphereMeasure, Measure.map_apply
    ((measurable_normalizeSphere hD).comp (continuous_realToComplexEquiv D).measurable)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- `haarSphereMeasure D hD` is supported on the unit sphere `{ψ | ‖ψ‖ = 1}`. -/
theorem ae_norm_eq_one_haarSphereMeasure (D : ℕ) (hD : 0 < D) :
    ∀ᵐ ψ ∂(haarSphereMeasure D hD), ‖ψ‖ = 1 := by
  unfold haarSphereMeasure
  have hm : AEMeasurable (normalizeSphere hD ∘ realToComplexEquiv D) (stdGaussianPi D) :=
    ((measurable_normalizeSphere hD).comp (continuous_realToComplexEquiv D).measurable).aemeasurable
  rw [ae_map_iff hm (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Filter.Eventually.of_forall fun z => norm_normalizeSphere hD (realToComplexEquiv D z)

private theorem stdGaussianPi_zero_eq_zero {D : ℕ} (hD : 0 < D) :
    stdGaussianPi D {0} = 0 := by
  have hsub : ({0} : Set (Fin D × Fin 2 → ℝ)) = Set.univ.pi fun _ => ({0} : Set ℝ) := by
    ext z; simp [funext_iff]
  rw [hsub, stdGaussianPi, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hD⟩, 0)) ?_
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (measurableSet_singleton 0)]
  simp

private theorem stdGaussianPi_eq_withDensity (D : ℕ) :
    stdGaussianPi D =
      (volume : Measure (Fin D × Fin 2 → ℝ)).withDensity
        fun z => ∏ p : Fin D × Fin 2, ProbabilityTheory.gaussianPDF 0 1 (z p) := by
  have h1 : stdGaussianPi D =
      Measure.pi fun _ : Fin D × Fin 2 =>
        (volume : Measure ℝ).withDensity (ProbabilityTheory.gaussianPDF 0 1) := by
    unfold stdGaussianPi
    congr 1; funext _
    exact ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [h1]
  have hsf : ∀ _ : Fin D × Fin 2, SigmaFinite
      ((volume : Measure ℝ).withDensity (ProbabilityTheory.gaussianPDF 0 1)) := by
    intro _
    rw [← ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  exact @TauCeti.pi_withDensity (Fin D × Fin 2) _ (fun _ => ℝ) _
    (fun _ => (volume : Measure ℝ)) _ (fun _ => ProbabilityTheory.gaussianPDF 0 1)
    (fun _ => ProbabilityTheory.measurable_gaussianPDF 0 1) hsf

private theorem prod_gaussianPDF_eq (D : ℕ) (z : Fin D × Fin 2 → ℝ) :
    (∏ p : Fin D × Fin 2, ProbabilityTheory.gaussianPDF 0 1 (z p)) =
      ENNReal.ofReal (((√(2 * Real.pi))⁻¹) ^ (2 * D) *
        Real.exp (-(∑ p : Fin D × Fin 2, (z p) ^ 2) / 2)) := by
  have hpdf (x : ℝ) :
      ProbabilityTheory.gaussianPDF 0 1 x =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
    simp [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal]
  simp_rw [hpdf]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm D 2, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- For any unitary matrix `U`, the standard complex Gaussian measure is `U`-invariant. -/
private theorem stdGaussianPi_map_unitary {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ) :
    (stdGaussianPi D).map
        (fun z => (realToComplexEquiv D).symm
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val (realToComplexEquiv D z))) =
      stdGaussianPi D := by
  let Uclm : EuclideanSpace ℂ (Fin D) →ₗ[ℝ] EuclideanSpace ℂ (Fin D) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val).toLinearMap.restrictScalars ℝ
  let Uinvclm : EuclideanSpace ℂ (Fin D) →ₗ[ℝ] EuclideanSpace ℂ (Fin D) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) U.valᴴ).toLinearMap.restrictScalars ℝ
  have hcomp_id : ∀ v : EuclideanSpace ℂ (Fin D),
      Matrix.toEuclideanCLM (𝕜 := ℂ) U.valᴴ (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v) = v := by
    intro v
    have hmul : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
    ext i
    change (U.valᴴ *ᵥ (U.val *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hcomp_id' : ∀ v : EuclideanSpace ℂ (Fin D),
      Matrix.toEuclideanCLM (𝕜 := ℂ) U.val (Matrix.toEuclideanCLM (𝕜 := ℂ) U.valᴴ v) = v := by
    intro v
    have hmul : U.val * U.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp U.2)
    ext i
    change (U.val *ᵥ (U.valᴴ *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  let L : (Fin D × Fin 2 → ℝ) ≃ₗ[ℝ] (Fin D × Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap
      ((realToComplexEquiv D).symm.toLinearMap.comp (Uclm.comp (realToComplexEquiv D).toLinearMap))
      ((realToComplexEquiv D).symm.toLinearMap.comp
        (Uinvclm.comp (realToComplexEquiv D).toLinearMap))
      (by ext z p; simp [Uclm, Uinvclm, hcomp_id'])
      (by ext z p; simp [Uclm, Uinvclm, hcomp_id])
  have hnorm_eq (z : Fin D × Fin 2 → ℝ) :
      ∑ p : Fin D × Fin 2, (L z p) ^ 2 = ∑ p : Fin D × Fin 2, (z p) ^ 2 := by
    rw [← norm_sq_realToComplexEquiv, ← norm_sq_realToComplexEquiv]
    have hUnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.val).mp U.2
    have hLz : realToComplexEquiv D (L z) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U.val (realToComplexEquiv D z) := by
      simp [L, Uclm]
    rw [hLz, hUnorm]
  -- Real matrix of `L` is orthogonal, hence `|det L| = 1`
  let M : Matrix (Fin D × Fin 2) (Fin D × Fin 2) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin D × Fin 2)) (Pi.basisFun ℝ (Fin D × Fin 2)) L.toLinearMap
  have hM_orth : Mᵀ * M = 1 := by
    have hdot (z w : Fin D × Fin 2 → ℝ) :
        ∑ p, L z p * L w p = ∑ p, z p * w p := by
      have h1 := hnorm_eq (z + w)
      have h2 := hnorm_eq z
      have h3 := hnorm_eq w
      have hadd : ∀ p, (L (z + w) p) ^ 2 = (L z p) ^ 2 + 2 * (L z p * L w p) + (L w p) ^ 2 := by
        intro p; rw [map_add, Pi.add_apply]; ring
      have hadd' : ∀ p, ((z + w) p) ^ 2 = (z p) ^ 2 + 2 * (z p * w p) + (w p) ^ 2 := by
        intro p; rw [Pi.add_apply]; ring
      simp_rw [hadd, hadd', Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      linarith
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hij := hdot (Pi.single i 1) (Pi.single j 1)
    have hLcol (k : Fin D × Fin 2) (p : Fin D × Fin 2) : L (Pi.single k 1) p = M p k := by
      simp [M]
    simp_rw [hLcol] at hij
    have hrhs : (∑ p : Fin D × Fin 2,
        Pi.single (M := fun _ => ℝ) i (1 : ℝ) p * Pi.single (M := fun _ => ℝ) j (1 : ℝ) p) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_apply]
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [Matrix.transpose_apply] using hij.trans hrhs
  have hdet_abs : |LinearMap.det L.toLinearMap| = 1 := by
    have hdetM : LinearMap.det L.toLinearMap = M.det :=
      (LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin D × Fin 2)) L.toLinearMap).symm
    rw [hdetM]
    have hsq : M.det ^ 2 = 1 := by
      calc M.det ^ 2 = Mᵀ.det * M.det := by rw [Matrix.det_transpose, sq]
        _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
        _ = 1 := by rw [hM_orth, Matrix.det_one]
    have habs_sq : |M.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
    rcases sq_eq_one_iff.mp habs_sq with h | h
    · exact h
    · linarith [abs_nonneg M.det]
  have hvol_map : (volume : Measure (Fin D × Fin 2 → ℝ)).map L = volume := by
    ext s hs
    have hLmeas : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
    rw [Measure.map_apply hLmeas hs]
    have hpre : L ⁻¹' s = L.symm.toLinearMap '' s := (L.image_symm_eq_preimage s).symm
    rw [hpre, Measure.addHaar_image_linearMap]
    have hdet_inv : |LinearMap.det L.symm.toLinearMap| = 1 := by
      have hmul : LinearMap.det L.symm.toLinearMap * LinearMap.det L.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext x; simp
        rw [this, LinearMap.det_id]
      have habs := congrArg abs hmul
      rw [abs_mul, hdet_abs, mul_one, abs_one] at habs
      exact habs
    rw [hdet_inv, ENNReal.ofReal_one, one_mul]
  let ρ : (Fin D × Fin 2 → ℝ) → ℝ≥0∞ :=
    fun z => ∏ p : Fin D × Fin 2, ProbabilityTheory.gaussianPDF 0 1 (z p)
  have hρ_meas : Measurable ρ :=
    Finset.measurable_prod _ fun p _ =>
      (ProbabilityTheory.measurable_gaussianPDF 0 1).comp (measurable_pi_apply p)
  have hρ_inv (z : Fin D × Fin 2 → ℝ) : ρ (L z) = ρ z := by
    simp only [ρ, prod_gaussianPDF_eq, hnorm_eq z]
  change (stdGaussianPi D).map L = stdGaussianPi D
  rw [stdGaussianPi_eq_withDensity]
  ext s hs
  have hLmeas : Measurable L := L.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [Measure.map_apply hLmeas hs, withDensity_apply _ (hLmeas hs), withDensity_apply _ hs]
  have hlhs :
      ∫⁻ z in L ⁻¹' s, ρ z ∂volume = ∫⁻ z in L ⁻¹' s, ρ (L z) ∂volume :=
    setLIntegral_congr_fun (hLmeas hs) fun z _ => (hρ_inv z).symm
  rw [hlhs, ← setLIntegral_map hs hρ_meas hLmeas, hvol_map]

/-- **Unitary invariance of `haarSphereMeasure`**: for every `U ∈ U(D)`, the pushforward of
`haarSphereMeasure D hD` under `U` equals `haarSphereMeasure D hD`. -/
theorem haarSphereMeasure_unitary_invariant {D : ℕ} (hD : 0 < D)
    (U : Matrix.unitaryGroup (Fin D) ℂ) :
    (haarSphereMeasure D hD).map (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val) =
      haarSphereMeasure D hD := by
  let fU : EuclideanSpace ℂ (Fin D) → EuclideanSpace ℂ (Fin D) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) U.val
  have hfU_meas : Measurable fU := (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val).continuous.measurable
  have hnorm_meas : Measurable (normalizeSphere hD ∘ realToComplexEquiv D) :=
    (measurable_normalizeSphere hD).comp (continuous_realToComplexEquiv D).measurable
  let LU : (Fin D × Fin 2 → ℝ) → (Fin D × Fin 2 → ℝ) :=
    fun z => (realToComplexEquiv D).symm (fU (realToComplexEquiv D z))
  have hLU_meas : Measurable LU :=
    (continuous_realToComplexEquiv_symm D).measurable.comp
      (hfU_meas.comp (continuous_realToComplexEquiv D).measurable)
  unfold haarSphereMeasure
  rw [Measure.map_map hfU_meas hnorm_meas]
  have hae : (fU ∘ (normalizeSphere hD ∘ realToComplexEquiv D)) =ᵐ[stdGaussianPi D]
      ((normalizeSphere hD ∘ realToComplexEquiv D) ∘ LU) := by
    have hne : ∀ᵐ z ∂(stdGaussianPi D), z ≠ 0 := by
      rw [ae_iff]
      simpa using stdGaussianPi_zero_eq_zero hD
    filter_upwards [hne] with z hz
    have hUnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U.val).mp U.2
    have hv : realToComplexEquiv D z ≠ 0 :=
      fun h => hz ((realToComplexEquiv D).map_eq_zero_iff.mp h)
    have hfv : fU (realToComplexEquiv D z) ≠ 0 := by
      intro h
      have h0 := congrArg norm h
      rw [hUnorm, norm_zero, norm_eq_zero] at h0
      exact hv h0
    simp only [Function.comp_apply, LU, LinearEquiv.apply_symm_apply, normalizeSphere,
      ite_eq_right hv, ite_eq_right hfv]
    dsimp only [fU]
    rw [hUnorm]
    exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val) _ _
  rw [Measure.map_congr hae, ← Measure.map_map hnorm_meas hLU_meas, stdGaussianPi_map_unitary U]

/-- Normalized Haar probability measure on the compact unitary group `U(D)` with its Borel
measurable structure. -/
private noncomputable def haarUnitaryMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @Measure (Matrix.unitaryGroup ι ℂ) (borel _) :=
  let _ : MeasurableSpace (Matrix.unitaryGroup ι ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩

private theorem isProbabilityMeasure_haarUnitaryMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    @IsProbabilityMeasure (Matrix.unitaryGroup ι ℂ) (borel _) (haarUnitaryMeasure ι) := by
  let _ : MeasurableSpace (Matrix.unitaryGroup ι ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩
  constructor
  change Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩,
    by rw [interior_univ]; exact Set.univ_nonempty⟩ Set.univ = 1
  exact Measure.haarMeasure_self

/-- Existence of a unitary mapping any unit vector `v` in `ℂ^D` to any unit vector `w` in `ℂ^D`. -/
private theorem exists_unitary_map_vec {D : ℕ} {v w : EuclideanSpace ℂ (Fin D)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ W : Matrix.unitaryGroup (Fin D) ℂ, Matrix.toEuclideanCLM (𝕜 := ℂ) W.val v = w := by
  by_cases hD : D = 0
  · subst hD; exact ⟨1, Subsingleton.elim _ _⟩
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin D)) = Fintype.card (Fin D) := by
    simp [finrank_euclideanSpace]
  have hfv : Orthonormal ℂ (({⟨0, hDpos⟩} : Set (Fin D)).domRestrict fun _ => v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have : (⟨i, hi⟩ : ({⟨0, hDpos⟩} : Set (Fin D))) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [this, inner_self_eq_norm_sq_to_K, hv]
  have hfw : Orthonormal ℂ (({⟨0, hDpos⟩} : Set (Fin D)).domRestrict fun _ => w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have : (⟨i, hi⟩ : ({⟨0, hDpos⟩} : Set (Fin D))) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [this, inner_self_eq_norm_sq_to_K, hw]
  obtain ⟨bv, hbv⟩ := hfv.exists_orthonormalBasis_extension_of_card_eq hcard
  obtain ⟨bw, hbw⟩ := hfw.exists_orthonormalBasis_extension_of_card_eq hcard
  let e : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) :=
    bv.repr.trans bw.repr.symm
  let stdB := EuclideanSpace.basisFun (Fin D) ℂ
  let M : Matrix (Fin D) (Fin D) ℂ := e.toLinearEquiv.toLinearMap.toMatrix stdB.toBasis stdB.toBasis
  have hM : M ∈ Matrix.unitaryGroup (Fin D) ℂ := e.toMatrix_mem_unitaryGroup stdB stdB
  refine ⟨⟨M, hM⟩, ?_⟩
  have hev : e v = w := by
    have hv0 : v = bv ⟨0, hDpos⟩ := (hbv ⟨0, hDpos⟩ rfl).symm
    have hw0 : w = bw ⟨0, hDpos⟩ := (hbw ⟨0, hDpos⟩ rfl).symm
    rw [hv0, hw0]
    simp [e]
  rw [← hev]
  ext i
  change (M *ᵥ v.ofLp) i = (e v).ofLp i
  have h1 := LinearMap.toMatrix_mulVec_repr stdB.toBasis stdB.toBasis e.toLinearEquiv.toLinearMap v
  have hrepr : ⇑(stdB.toBasis.repr v) = v.ofLp := by
    funext j; simp [stdB]
  rw [hrepr] at h1
  simpa [M, stdB] using congrFun h1 i

/-- **Haar unitary pushforward equals Haar sphere measure**: for any unit vector `v ∈ ℂ^D`,
the pushforward of `haarUnitaryMeasure (Fin D)` under `U ↦ U v` is `haarSphereMeasure D hD`. -/
private theorem haarUnitary_map_eq_haarSphere {D : ℕ} (hD : 0 < D) {v : EuclideanSpace ℂ (Fin D)}
    (hv : ‖v‖ = 1) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin D) ℂ) := borel _
    (haarUnitaryMeasure (Fin D)).map (fun U => Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v) =
      haarSphereMeasure D hD := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin D) ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup (Fin D) ℂ) := ⟨rfl⟩
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin D)) :=
    isProbabilityMeasure_haarUnitaryMeasure (Fin D)
  have : IsProbabilityMeasure (haarSphereMeasure D hD) :=
    isProbabilityMeasure_haarSphereMeasure D hD
  have : (haarUnitaryMeasure (Fin D)).IsHaarMeasure := by
    unfold haarUnitaryMeasure; infer_instance
  have : (haarUnitaryMeasure (Fin D)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarUnitaryMeasure (Fin D))
  have hact_cont : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × EuclideanSpace ℂ (Fin D) =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) p.1.val p.2) := by
    have hcoord : Continuous (fun p : Matrix.unitaryGroup (Fin D) ℂ × EuclideanSpace ℂ (Fin D) =>
        fun i : Fin D => ∑ j : Fin D, p.1.val i j * p.2.ofLp j) := by
      refine continuous_pi fun i => ?_
      have hsum : ∀ s : Finset (Fin D),
          Continuous fun p : Matrix.unitaryGroup (Fin D) ℂ × EuclideanSpace ℂ (Fin D) =>
            ∑ j ∈ s, p.1.val i j * p.2.ofLp j := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert j s hjs ih =>
          simp_rw [Finset.sum_insert hjs]
          have h1 : Continuous fun M : Matrix (Fin D) (Fin D) ℂ => M i j :=
            (continuous_apply j).comp (continuous_apply i)
          have h2 : Continuous fun p : Matrix.unitaryGroup (Fin D) ℂ × EuclideanSpace ℂ (Fin D) =>
              p.1.val i j :=
            h1.comp (continuous_subtype_val.comp continuous_fst)
          have h3 : Continuous fun p : Matrix.unitaryGroup (Fin D) ℂ × EuclideanSpace ℂ (Fin D) =>
              p.2.ofLp j :=
            (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
          exact (h2.mul h3).add ih
      exact hsum Finset.univ
    exact (PiLp.continuous_toLp 2 _).comp hcoord
  have hmap_meas : Measurable (fun U : Matrix.unitaryGroup (Fin D) ℂ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v) :=
    (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable
  ext S hS
  rw [Measure.map_apply hmap_meas hS]
  have hS_ind : Measurable (fun p : Matrix.unitaryGroup (Fin D) ℂ × EuclideanSpace ℂ (Fin D) =>
      S.indicator (fun _ => (1 : ℝ≥0∞))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) p.1.val p.2)) :=
    (measurable_const.indicator hS).comp hact_cont.measurable
  -- Compute the double integral in both orders via Tonelli
  have hLHS :
      (∫⁻ U, ∫⁻ ψ, S.indicator (fun _ => (1 : ℝ≥0∞)) (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ)
        ∂(haarSphereMeasure D hD) ∂(haarUnitaryMeasure (Fin D))) =
      haarSphereMeasure D hD S := by
    have hinner (U : Matrix.unitaryGroup (Fin D) ℂ) :
        (∫⁻ ψ, S.indicator (fun _ => (1 : ℝ≥0∞)) (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ)
          ∂(haarSphereMeasure D hD)) = haarSphereMeasure D hD S := by
      have hm := (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val).continuous.measurable
      have h1 := lintegral_map (μ := haarSphereMeasure D hD)
        (f := S.indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator hS) hm
      rw [haarSphereMeasure_unitary_invariant hD U, lintegral_indicator hS, setLIntegral_one] at h1
      exact h1.symm
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hRHS :
      (∫⁻ ψ, ∫⁻ U, S.indicator (fun _ => (1 : ℝ≥0∞)) (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ)
        ∂(haarUnitaryMeasure (Fin D)) ∂(haarSphereMeasure D hD)) =
      haarUnitaryMeasure (Fin D) ((fun U => Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v) ⁻¹' S) := by
    have hae : (fun ψ => ∫⁻ U, S.indicator (fun _ => (1 : ℝ≥0∞))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ)
        ∂(haarUnitaryMeasure (Fin D))) =ᵐ[haarSphereMeasure D hD]
        fun _ => haarUnitaryMeasure (Fin D)
          ((fun U => Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v) ⁻¹' S) := by
      filter_upwards [ae_norm_eq_one_haarSphereMeasure D hD] with ψ hψ
      obtain ⟨W, hW⟩ := exists_unitary_map_vec hv hψ
      have hmul_act (U : Matrix.unitaryGroup (Fin D) ℂ) :
          Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ =
            Matrix.toEuclideanCLM (𝕜 := ℂ) (U * W).val v := by
        rw [← hW]
        ext i
        change (U.val *ᵥ (W.val *ᵥ v.ofLp)) i = ((U.val * W.val) *ᵥ v.ofLp) i
        rw [Matrix.mulVec_mulVec]
      simp_rw [hmul_act]
      have hshift := lintegral_mul_right_eq_self (μ := haarUnitaryMeasure (Fin D))
        (fun U : Matrix.unitaryGroup (Fin D) ℂ =>
          S.indicator (fun _ => (1 : ℝ≥0∞))
            (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v)) W
      rw [hshift]
      have hind :
          (fun U : Matrix.unitaryGroup (Fin D) ℂ =>
            S.indicator (fun _ => (1 : ℝ≥0∞))
              (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v)) =
          ((fun U => Matrix.toEuclideanCLM (𝕜 := ℂ) U.val v) ⁻¹' S).indicator
            (fun _ => (1 : ℝ≥0∞)) := by
        ext U; simp only [Set.indicator]; rfl
      rw [hind, lintegral_indicator (hmap_meas hS), setLIntegral_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [← hRHS, ← lintegral_lintegral_swap hS_ind.aemeasurable, hLHS]

/-! ### Elementary MGF bound and proof of Lemma 3.3 (`c₀ = 1 / 16`) -/

/-- For every `s ≤ 1 / 2`, `(1 - s)⁻¹ ≤ exp (s + s ^ 2)`. -/
private theorem inv_one_sub_le_exp_add_sq {s : ℝ} (hs : s ≤ 1 / 2) :
    (1 - s)⁻¹ ≤ Real.exp (s + s ^ 2) := by
  have h1s : 0 < 1 - s := by linarith
  rw [inv_le_iff_one_le_mul₀' h1s]
  let f : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2)
  have hderiv (t : ℝ) : HasDerivAt f (t * (1 - 2 * t) * Real.exp (t + t ^ 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x + x ^ 2) (1 + 2 * t) t := by
      simpa [pow_one] using (hasDerivAt_id' t).fun_add (hasDerivAt_pow 2 t)
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (x + x ^ 2))
        ((1 + 2 * t) * Real.exp (t + t ^ 2)) t := by
      simpa [mul_comm] using h2.exp
    have h4 := h1.fun_mul h3
    convert h4 using 1
    ring
  have hf0 : f 0 = 1 := by simp [f]
  suffices hle : f 0 ≤ f s by simpa [hf0, f] using hle
  by_cases h0 : 0 ≤ s
  · have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x).deriv]
        have hx1 : 0 < x := hx.1
        have hx2 : 0 < 1 - 2 * x := by linarith [hx.2]
        positivity
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨h0, hs⟩ h0
  · have hanti : AntitoneOn f (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Iic] at hx
        rw [(hderiv x).deriv]
        have hx1 : x < 0 := hx
        have hx2 : 0 < 1 - 2 * x := by linarith
        have hexp : 0 < Real.exp (x + x ^ 2) := Real.exp_pos _
        nlinarith
    exact hanti (le_of_lt (not_le.mp h0)) le_rfl (le_of_lt (not_le.mp h0))

/-- Moment generating function of `X²` for standard Gaussian `X ~ N(0, 1)`. -/
private theorem lintegral_exp_half_sq_gaussianReal {s : ℝ} (hs : s < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((s / 2) * x ^ 2)) ∂(ProbabilityTheory.gaussianReal 0 1) =
      ENNReal.ofReal ((Real.sqrt (1 - s))⁻¹) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (by fun_prop)]
  have hprod (x : ℝ) :
      ProbabilityTheory.gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp ((s / 2) * x ^ 2)) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - s) / 2) * x ^ 2)) := by
    simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine (lintegral_congr fun x => hprod x).trans ?_
  have hb : 0 < (1 - s) / 2 := by linarith
  have hint : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((1 - s) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => by positivity),
    integral_const_mul, integral_gaussian]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1s : 0 < 1 - s := by linarith
  rw [show Real.pi / ((1 - s) / 2) = (2 * Real.pi) * (1 - s)⁻¹ by field_simp,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_inv, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]

/-- One-sided tail bound for a diagonal Hermitian traceless form under `haarSphereMeasure`. -/
private theorem haarSphereMeasure_quad_tail {D : ℕ} (hD : 0 < D)
    (lam : Fin D → ℝ) (hsum : ∑ j : Fin D, lam j = 0) (hle : ∀ j, |lam j| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ((haarSphereMeasure D hD)
      {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2}).toReal ≤
        Real.exp (-(1 / 16 : ℝ) * (D : ℝ) * δ ^ 2) := by
  by_cases hδ1 : 1 ≤ δ
  · have hempty :
        haarSphereMeasure D hD {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2} = 0 := by
      refine measure_mono_null (t := {ψ : EuclideanSpace ℂ (Fin D) | ‖ψ‖ ≠ 1}) (fun ψ hψ => ?_) ?_
      · intro hnorm
        have hle1 : ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2 ≤ 1 := by
          calc ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2
              ≤ ∑ j : Fin D, 1 * ‖ψ.ofLp j‖ ^ 2 :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hle j)) (sq_nonneg _)
            _ = ‖ψ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
            _ = 1 := by rw [hnorm, one_pow]
        exact not_lt.mpr (hle1.trans hδ1) hψ
      · simpa [ae_iff] using ae_norm_eq_one_haarSphereMeasure D hD
    rw [hempty, ENNReal.toReal_zero]
    positivity
  · push Not at hδ1
    set t : ℝ := δ / 8
    have ht_pos : 0 < t := by positivity
    let f : (Fin D × Fin 2 → ℝ) → ℝ≥0∞ :=
      fun z => ∏ p : Fin D × Fin 2, ENNReal.ofReal (Real.exp ((t * (lam p.1 - δ) / 2) * (z p) ^ 2))
    have hf_meas : Measurable f :=
      Finset.measurable_prod _ fun p _ =>
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (by fun_prop))
    have hs_le (j : Fin D) : t * (lam j - δ) ≤ 1 / 2 := by
      have hlj : lam j ≤ 1 := (le_abs_self _).trans (hle j)
      have : t * (lam j - δ) ≤ (1 / 8) * 1 := by dsimp only [t]; nlinarith
      linarith
    have hE_ge_one :
        ∀ z ∈ (normalizeSphere hD ∘ realToComplexEquiv D) ⁻¹'
          {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2},
          z ≠ 0 → 1 ≤ f z := by
      intro z hz hz0
      have hv0 : realToComplexEquiv D z ≠ 0 :=
        fun h => hz0 ((realToComplexEquiv D).map_eq_zero_iff.mp h)
      have hnorm_pos : 0 < ‖realToComplexEquiv D z‖ ^ 2 := by positivity
      have hz' : δ < ∑ j : Fin D, lam j *
          ‖(normalizeSphere hD (realToComplexEquiv D z)).ofLp j‖ ^ 2 := hz
      have hcoord (j : Fin D) :
          ‖(normalizeSphere hD (realToComplexEquiv D z)).ofLp j‖ ^ 2 =
            ((z (j, 0)) ^ 2 + (z (j, 1)) ^ 2) / ‖realToComplexEquiv D z‖ ^ 2 := by
        simp only [normalizeSphere, ite_eq_right hv0, WithLp.ofLp_smul, Pi.smul_apply,
          norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow,
          inv_pow, div_eq_inv_mul]
        congr 1
        change ‖(⟨z (j, 0), z (j, 1)⟩ : ℂ)‖ ^ 2 = z (j, 0) ^ 2 + z (j, 1) ^ 2
        rw [Complex.sq_norm, Complex.normSq_mk, sq, sq]
      simp_rw [hcoord, mul_div_assoc', ← Finset.sum_div] at hz'
      rw [lt_div_iff₀ hnorm_pos, norm_sq_realToComplexEquiv, Fintype.sum_prod_type] at hz'
      have hexp_pos : 0 < ∑ p : Fin D × Fin 2, (t * (lam p.1 - δ) / 2) * (z p) ^ 2 := by
        rw [Fintype.sum_prod_type]
        have hrew :
            (∑ j : Fin D, ∑ k : Fin 2, (t * (lam j - δ) / 2) * (z (j, k)) ^ 2) =
              (t / 2) * ((∑ j : Fin D, lam j * (z (j, 0) ^ 2 + z (j, 1) ^ 2)) -
                δ * ∑ j : Fin D, ∑ k : Fin 2, z (j, k) ^ 2) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          ring
        rw [hrew]
        have hdiff : 0 < (∑ j : Fin D, lam j * (z (j, 0) ^ 2 + z (j, 1) ^ 2)) -
            δ * ∑ j : Fin D, ∑ k : Fin 2, z (j, k) ^ 2 := by linarith
        positivity
      have hf_eq : f z = ENNReal.ofReal (Real.exp (∑ p : Fin D × Fin 2,
          (t * (lam p.1 - δ) / 2) * (z p) ^ 2)) := by
        simp only [f, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
          ← Real.exp_sum]
      rw [hf_eq, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hexp_pos.le)
    -- Markov inequality via `stdGaussianPi`
    have hS_meas : MeasurableSet {ψ : EuclideanSpace ℂ (Fin D) |
        δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2} :=
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((continuous_norm.comp
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).measurable.pow_const 2))
    have hmap_meas : Measurable (normalizeSphere hD ∘ realToComplexEquiv D) :=
      (measurable_normalizeSphere hD).comp (continuous_realToComplexEquiv D).measurable
    let E : Set (Fin D × Fin 2 → ℝ) :=
      (normalizeSphere hD ∘ realToComplexEquiv D) ⁻¹'
        {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2}
    have hE_meas : MeasurableSet E := hmap_meas hS_meas
    have hmarkov : stdGaussianPi D E ≤ ∫⁻ z, f z ∂(stdGaussianPi D) := by
      have h1 : stdGaussianPi D E = stdGaussianPi D (E \ {0}) := by
        rw [measure_sdiff_null (stdGaussianPi_zero_eq_zero hD)]
      rw [h1, ← setLIntegral_one]
      calc ∫⁻ z in E \ {0}, (1 : ℝ≥0∞) ∂(stdGaussianPi D)
          ≤ ∫⁻ z in E \ {0}, f z ∂(stdGaussianPi D) :=
            setLIntegral_mono_ae hf_meas.aemeasurable
              (Filter.Eventually.of_forall fun z hz => hE_ge_one z hz.1 hz.2)
        _ ≤ ∫⁻ z, f z ∂(stdGaussianPi D) := setLIntegral_le_lintegral _ _
    have hprod_int :
        ∫⁻ z, f z ∂(stdGaussianPi D) =
          ∏ j : Fin D, ENNReal.ofReal ((1 - t * (lam j - δ))⁻¹) := by
      have hpi := TauCeti.lintegral_fintype_prod_eq_prod
        (μ := fun _ : Fin D × Fin 2 => ProbabilityTheory.gaussianReal 0 1)
        (f := fun (p : Fin D × Fin 2) (x : ℝ) =>
          ENNReal.ofReal (Real.exp ((t * (lam p.1 - δ) / 2) * x ^ 2)))
        (fun p => ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (by fun_prop)))
      rw [stdGaussianPi]
      change (∫⁻ z, ∏ p : Fin D × Fin 2,
          ENNReal.ofReal (Real.exp ((t * (lam p.1 - δ) / 2) * (z p) ^ 2))
          ∂Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1) = _
      rw [hpi]
      simp_rw [lintegral_exp_half_sq_gaussianReal (lt_of_le_of_lt (hs_le _) (by norm_num))]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpos : 0 < 1 - t * (lam j - δ) := by linarith [hs_le j]
      rw [← mul_inv, Real.mul_self_sqrt hpos.le]
    have hbound_enn :
        (∏ j : Fin D, ENNReal.ofReal ((1 - t * (lam j - δ))⁻¹)) ≤
          ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * (D : ℝ) * δ ^ 2)) := by
      calc (∏ j : Fin D, ENNReal.ofReal ((1 - t * (lam j - δ))⁻¹))
          ≤ ∏ j : Fin D, ENNReal.ofReal (Real.exp (t * (lam j - δ) + (t * (lam j - δ)) ^ 2)) :=
            Finset.prod_le_prod fun j _ =>
              ENNReal.ofReal_le_ofReal (inv_one_sub_le_exp_add_sq (hs_le j))
        _ = ENNReal.ofReal (Real.exp (∑ j : Fin D,
              (t * (lam j - δ) + (t * (lam j - δ)) ^ 2))) := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum]
        _ ≤ ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * (D : ℝ) * δ ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            rw [Finset.sum_add_distrib]
            have hlin : (∑ j : Fin D, t * (lam j - δ)) = -t * (D : ℝ) * δ := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            have hsq : (∑ j : Fin D, (t * (lam j - δ)) ^ 2) ≤ 4 * t ^ 2 * (D : ℝ) := by
              calc (∑ j : Fin D, (t * (lam j - δ)) ^ 2)
                  ≤ ∑ _j : Fin D, 4 * t ^ 2 := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    have hlj := abs_le.mp (hle j)
                    have hsq2 : (lam j - δ) ^ 2 ≤ 4 := by nlinarith
                    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
                    nlinarith [mul_pow t (lam j - δ) 2]
                _ = 4 * t ^ 2 * (D : ℝ) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            rw [hlin]
            have hDnonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
            have hcalc : -t * (D : ℝ) * δ + 4 * t ^ 2 * (D : ℝ) =
                -(1 / 16 : ℝ) * (D : ℝ) * δ ^ 2 := by
              dsimp only [t]; ring
            linarith
    have hmeas_le :
        haarSphereMeasure D hD {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2} ≤
          ENNReal.ofReal (Real.exp (-(1 / 16 : ℝ) * (D : ℝ) * δ ^ 2)) := by
      rw [haarSphereMeasure, Measure.map_apply hmap_meas hS_meas]
      exact hmarkov.trans (hprod_int ▸ hbound_enn)
    have : IsProbabilityMeasure (haarSphereMeasure D hD) :=
      isProbabilityMeasure_haarSphereMeasure D hD
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hmeas_le
      |>.trans (by rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)])

/-- **Lemma 3.3 (`lem:pauli-expectation-concentration`, `main.tex:272-280`)** with explicit
universal constant `c₀ = 1 / 16`: for any traceless Hermitian `A` over `ℂ^D` with `‖A‖ ≤ 1` and
any `δ > 0`, `Pr_{ψ ~ Haar}[|⟨ψ|A|ψ⟩| > δ] ≤ 2 exp(-D δ² / 16)`. -/
theorem pauli_expectation_concentration {D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin D) (Fin D) ℂ) (hH : A.IsHermitian) (htr : A.trace = 0)
    (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ((haarSphereMeasure D hD)
      {ψ | δ < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ‖}).toReal ≤
        2 * Real.exp (-(1 / 16 : ℝ) * (D : ℝ) * δ ^ 2) := by
  let U : Matrix.unitaryGroup (Fin D) ℂ := hH.eigenvectorUnitary
  let lam : Fin D → ℝ := hH.eigenvalues
  -- Eigenvalues sum to `0` and have magnitude `≤ 1`
  have hsum : ∑ j : Fin D, lam j = 0 := by
    have htr_eq : A.trace = ∑ j : Fin D, (lam j : ℂ) := by
      have hspec := hH.spectral_theorem
      rw [hspec]
      change (U.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * U.valᴴ).trace = _
      have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [htr, ← Complex.ofReal_sum] at htr_eq
    exact Complex.ofReal_eq_zero.mp htr_eq.symm
  have hle (j : Fin D) : |lam j| ≤ 1 := by
    let e := hH.eigenvectorBasis j
    have he_norm : ‖e‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    have hAe : Matrix.toEuclideanCLM (𝕜 := ℂ) A e = (lam j : ℂ) • e := by
      have h1 := hH.mulVec_eigenvectorBasis j
      ext i
      change (A *ᵥ e.ofLp) i = (lam j : ℂ) * e.ofLp i
      exact congrFun h1 i
    have hbound := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm e
    rw [hAe, norm_smul, Complex.norm_real, he_norm, mul_one, mul_one] at hbound
    exact hbound.trans hnorm
  -- Diagonalize the quadratic form via unitary invariance of `haarSphereMeasure`
  have hquad (ψ : EuclideanSpace ℂ (Fin D)) :
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ,
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ)⟫_ℂ =
        ((∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2 : ℝ) : ℂ) := by
    have hUAU : U.valᴴ * A * U.val = Matrix.diagonal (fun j => (lam j : ℂ)) := by
      have h1 : A = U.val * Matrix.diagonal (fun j => (lam j : ℂ)) * U.valᴴ := hH.spectral_theorem
      have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      calc U.valᴴ * A * U.val
          = U.valᴴ * (U.val * Matrix.diagonal (fun j => (lam j : ℂ)) * U.valᴴ) * U.val := by rw [h1]
        _ = (U.valᴴ * U.val) * Matrix.diagonal (fun j => (lam j : ℂ)) * (U.valᴴ * U.val) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (lam j : ℂ)) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have hinner :
        ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val ψ)⟫_ℂ =
        ⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) (U.valᴴ * A * U.val) ψ⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (A *ᵥ (U.val *ᵥ ψ.ofLp)) ⬝ᵥ star (U.val *ᵥ ψ.ofLp) =
        ((U.valᴴ * A * U.val) *ᵥ ψ.ofLp) ⬝ᵥ star ψ.ofLp
      calc (A *ᵥ (U.val *ᵥ ψ.ofLp)) ⬝ᵥ star (U.val *ᵥ ψ.ofLp)
          = star (U.val *ᵥ ψ.ofLp) ⬝ᵥ (A *ᵥ (U.val *ᵥ ψ.ofLp)) := dotProduct_comm _ _
        _ = (star ψ.ofLp ᵥ* U.valᴴ) ⬝ᵥ (A *ᵥ (U.val *ᵥ ψ.ofLp)) := by rw [Matrix.star_mulVec]
        _ = star ψ.ofLp ⬝ᵥ (U.valᴴ *ᵥ (A *ᵥ (U.val *ᵥ ψ.ofLp))) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = star ψ.ofLp ⬝ᵥ ((U.valᴴ * A * U.val) *ᵥ ψ.ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((U.valᴴ * A * U.val) *ᵥ ψ.ofLp) ⬝ᵥ star ψ.ofLp := dotProduct_comm _ _
    rw [hinner, hUAU]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiag : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun k => (lam k : ℂ)) ψ).ofLp j =
        (lam j : ℂ) * ψ.ofLp j := by
      change (Matrix.diagonal (fun k => (lam k : ℂ)) *ᵥ ψ.ofLp) j = _
      simp [Matrix.mulVec_diagonal]
    rw [hdiag]
    have hsq : star (ψ.ofLp j) * ψ.ofLp j = ((‖ψ.ofLp j‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    calc (lam j : ℂ) * ψ.ofLp j * star (ψ.ofLp j)
        = (lam j : ℂ) * (star (ψ.ofLp j) * ψ.ofLp j) := by ring
      _ = (lam j : ℂ) * (‖ψ.ofLp j‖ : ℂ) ^ 2 := by rw [hsq]
  have hS_meas : MeasurableSet {ψ : EuclideanSpace ℂ (Fin D) |
      δ < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ‖} := by
    have hcont : Continuous fun ψ : EuclideanSpace ℂ (Fin D) =>
        ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ‖ :=
      continuous_norm.comp (continuous_inner.comp
        (continuous_id.prodMk (Matrix.toEuclideanCLM (𝕜 := ℂ) A).continuous))
    exact measurableSet_lt measurable_const hcont.measurable
  have hset :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val) ⁻¹'
        {ψ | δ < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ‖} =
      {ψ | δ < |∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2|} := by
    ext ψ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hquad ψ, Complex.norm_real, Real.norm_eq_abs]
  have hpre :
      haarSphereMeasure D hD {ψ | δ < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ‖} =
      haarSphereMeasure D hD {ψ | δ < |∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2|} := by
    conv_lhs => rw [← haarSphereMeasure_unitary_invariant hD U]
    rw [Measure.map_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val).continuous.measurable
      hS_meas, hset]
  rw [hpre]
  have hunion :
      {ψ : EuclideanSpace ℂ (Fin D) | δ < |∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2|} ⊆
      {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2} ∪
      {ψ | δ < ∑ j : Fin D, (-lam j) * ‖ψ.ofLp j‖ ^ 2} := by
    intro ψ hψ
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs] at hψ ⊢
    rcases hψ with h1 | h2
    · exact Or.inl h1
    · right
      have : ∑ j : Fin D, (-lam j) * ‖ψ.ofLp j‖ ^ 2 = -(∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2) := by
        simp [Finset.sum_neg_distrib]
      linarith
  have : IsProbabilityMeasure (haarSphereMeasure D hD) :=
    isProbabilityMeasure_haarSphereMeasure D hD
  have hle_sum :
      (haarSphereMeasure D hD {ψ | δ < |∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2|}).toReal ≤
        (haarSphereMeasure D hD {ψ | δ < ∑ j : Fin D, lam j * ‖ψ.ofLp j‖ ^ 2}).toReal +
        (haarSphereMeasure D hD {ψ | δ < ∑ j : Fin D, (-lam j) * ‖ψ.ofLp j‖ ^ 2}).toReal := by
    have h1 := (measure_mono (μ := haarSphereMeasure D hD) hunion).trans (measure_union_le _ _)
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  have hpos := haarSphereMeasure_quad_tail hD lam hsum hle hδ
  have hneg := haarSphereMeasure_quad_tail hD (fun j => -lam j)
    (by simp [Finset.sum_neg_distrib, hsum]) (fun j => by simpa using hle j) hδ
  linarith

/-- **Lemma 3.3 (existential form, `lem:pauli-expectation-concentration`, `main.tex:272-280`)**. -/
theorem exists_pauli_expectation_concentration :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (D : ℕ) (hD : 0 < D) (A : Matrix (Fin D) (Fin D) ℂ),
        A.IsHermitian → A.trace = 0 → ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ 1 →
        ∀ δ : ℝ, 0 < δ →
          ((haarSphereMeasure D hD)
            {ψ | δ < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ‖}).toReal ≤
            2 * Real.exp (-c₀ * (D : ℝ) * δ ^ 2) :=
  ⟨1 / 16, by norm_num, fun _ hD A hH htr hnorm _ hδ =>
    pauli_expectation_concentration hD A hH htr hnorm hδ⟩

/-! ### Lemma 3.4: Pauli-flat encoding via Haar concentration (`main.tex:292-301`) -/

/-- Basis bitstring `|x 0^{c-1}⟩` on `c` qubits (`main.tex:297`). -/
def encodeBasisBit (c : ℕ) (x : Bool) : Fin c → Bool :=
  fun i => if i.val = 0 then x else false

theorem encodeBasisBit_apply (c : ℕ) (x : Bool) (i : Fin c) :
    encodeBasisBit c x i = if i.val = 0 then x else false := by rfl

/-- The operator norm of any `n`-qubit Pauli matrix is at most `1` (it is unitary). -/
private theorem norm_toEuclideanCLM_pauliMatrix_le_one {n : ℕ} (P : PauliString n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hmem : pauliMatrix P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    (pauliMatrix_isHermitian P).mem_unitaryGroup_of_mul_self (pauliMatrix_mul_self P)
  exact ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (pauliMatrix P)).mp hmem v).le

/-- **Lemma 3.4 (`lem:pauli-flat-encoding`, `main.tex:292-301`)**: For every `η > 0`, there exist
a positive constant `c` and a `c`-qubit unitary `U` such that
`|⟨x 0^{c-1}| U† P U |y 0^{c-1}⟩| ≤ η` for all `x, y ∈ {0, 1}` and all non-identity Pauli strings
`P ≠ I^{⊗ c}`. -/
theorem pauli_flat_encoding {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ) (_ : 0 < c) (U : Matrix.unitaryGroup (Fin c → Bool) ℂ),
      ∀ (x y : Bool) (P : PauliString c), P ≠ pauliIdentity c →
        ‖⟪ket (encodeBasisBit c x),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (U.valᴴ * pauliMatrix P * U.val)
            (ket (encodeBasisBit c y))⟫_ℂ‖ ≤ η := by
  -- Choose `c ≥ 1` so that `12 * 4^c * exp (-(1/64) * 2^c * η^2) < 1`
  have hchoose : ∃ c : ℕ, 0 < c ∧
      (12 : ℝ) * (4 : ℝ) ^ c * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2) < 1 := by
    set α : ℝ := (1 / 64 : ℝ) * η ^ 2
    have hα : 0 < α := by positivity
    -- For large `c`, `2^c > (2 * c * log 4 + log 13) / α` since `2^c` grows exponentially
    have hbound : ∃ c : ℕ, 0 < c ∧ Real.log 12 + (c : ℝ) * Real.log 4 < α * (2 : ℝ) ^ c := by
      -- Since `2^c ≥ c^2 / 2` for `c ≥ 4`, pick `c` large enough
      obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log 12 + Real.log 4 + 1) / α)
      let c := max 4 (2 * N + 2)
      refine ⟨c, by omega, ?_⟩
      have hc4 : 4 ≤ c := le_max_left _ _
      have h2pow : (c : ℝ) * (c : ℝ) ≤ 2 * (2 : ℝ) ^ c := by
        have hnat : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 * 2 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk4 : k < 4
            · have : k = 3 := by omega
              subst this; decide
            · have hk4' : 4 ≤ k := by omega
              have h1 := ih hk4'
              have h2 : 2 * k + 1 ≤ k * k := by nlinarith
              rw [pow_succ]; nlinarith
        exact_mod_cast hnat c hc4
      have hlog4 : Real.log 4 ≤ 4 :=
        le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      have hlog12 : Real.log 12 ≤ 12 :=
        le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      have hc_gt : (Real.log 12 + Real.log 4 + 1) / α < (c : ℝ) / 2 := by
        have hNle : (N : ℝ) < (c : ℝ) / 2 := by
          have : 2 * N < c := by omega
          have : (2 * N : ℝ) < (c : ℝ) := by exact_mod_cast this
          linarith
        exact lt_trans hN hNle
      have hc_mul : Real.log 12 + Real.log 4 + 1 < α * ((c : ℝ) / 2) := by
        rw [div_lt_iff₀ hα] at hc_gt
        linarith
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
      have hlog_pos : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
      have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    obtain ⟨c, hcpos, hlt⟩ := hbound
    refine ⟨c, hcpos, ?_⟩
    have hexp_lt : Real.exp (Real.log 12 + (c : ℝ) * Real.log 4 - α * (2 : ℝ) ^ c) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have hrew : (12 : ℝ) * (4 : ℝ) ^ c * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2) =
        Real.exp (Real.log 12 + (c : ℝ) * Real.log 4 - α * (2 : ℝ) ^ c) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num),
        mul_comm (c : ℝ) (Real.log 4), ← Real.rpow_def_of_pos (by norm_num),
        Real.rpow_natCast,
        show -(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2 = -(α * (2 : ℝ) ^ c) by dsimp only [α]; ring,
        Real.exp_neg, ← div_eq_mul_inv]
    rw [hrew]
    exact hexp_lt
  obtain ⟨c, hcpos, hsmall⟩ := hchoose
  -- Index basis strings by `Fin (2 ^ c)`
  let eIdx : (Fin c → Bool) ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq (by simp)
  have hDpos : 0 < 2 ^ c := by positivity
  let e0 : Qubits c := ket (encodeBasisBit c false)
  let e1 : Qubits c := ket (encodeBasisBit c true)
  have he01_ne : encodeBasisBit c false ≠ encodeBasisBit c true := by
    intro h
    have := congrFun h ⟨0, hcpos⟩
    simp [encodeBasisBit] at this
  have hinner01 : ⟪e0, e1⟫_ℂ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, he01_ne]
  have hnorm0 : ‖e0‖ = 1 := norm_ket _
  have hnorm1 : ‖e1‖ = 1 := norm_ket _
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by simp [s, inv_pow]
  let Svec : Fin 6 → Qubits c
    | 0 => e0
    | 1 => e1
    | 2 => (s : ℂ) • (e0 + e1)
    | 3 => (s : ℂ) • (e0 - e1)
    | 4 => (s : ℂ) • (e0 + Complex.I • e1)
    | 5 => (s : ℂ) • (e0 - Complex.I • e1)
  have hSvec_norm (k : Fin 6) : ‖Svec k‖ = 1 := by
    have horth (z : ℂ) (hz : ‖z‖ = 1) : ‖(s : ℂ) • (e0 + z • e1)‖ = 1 := by
      have hsq : ‖(s : ℂ) • (e0 + z • e1)‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hs2]
        have hpyth : ‖e0 + z • e1‖ ^ 2 = ‖e0‖ ^ 2 + ‖z • e1‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hinner01, mul_zero, RCLike.zero_re, mul_zero,
            add_zero]
        rw [hpyth, norm_smul, hnorm0, hnorm1, hz]
        norm_num
      nlinarith [norm_nonneg ((s : ℂ) • (e0 + z • e1))]
    fin_cases k
    · exact hnorm0
    · exact hnorm1
    · simpa only [Svec, one_smul] using horth 1 (by simp)
    · simpa only [Svec, sub_eq_add_neg, neg_smul, one_smul] using horth (-1) (by simp)
    · exact horth Complex.I (by simp)
    · simpa only [Svec, sub_eq_add_neg, neg_smul] using horth (-Complex.I) (by simp)
  -- Transfer unitary group on `Fin c → Bool` to `Fin (2^c)` via `eIdx`
  let Uconj (U : Matrix.unitaryGroup (Fin (2 ^ c)) ℂ) : Matrix.unitaryGroup (Fin c → Bool) ℂ :=
    ⟨U.val.submatrix eIdx eIdx, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext x y
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, Matrix.one_apply]
      rw [Fintype.sum_equiv eIdx _ (fun k => U.val (eIdx x) k * star (U.val (eIdx y) k))
        (fun _ => rfl)]
      have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) (eIdx x)) (eIdx y)
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply, eIdx.injective.eq_iff] using h1⟩
  let Pmat (P : PauliString c) : Matrix (Fin (2 ^ c)) (Fin (2 ^ c)) ℂ :=
    (pauliMatrix P).submatrix eIdx.symm eIdx.symm
  have hPmat_herm (P : PauliString c) : (Pmat P).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Pmat, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    have h := congrFun (congrFun (pauliMatrix_isHermitian P) (eIdx.symm i)) (eIdx.symm j)
    simpa [Matrix.conjTranspose_apply] using h
  have hPmat_tr (P : PauliString c) (hP : P ≠ pauliIdentity c) : (Pmat P).trace = 0 := by
    simp only [Pmat, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eIdx.symm _ (fun x => pauliMatrix P x x) fun _ => rfl]
    exact trace_pauliMatrix_eq_zero hP
  have hPmat_norm (P : PauliString c) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hmem : Pmat P ∈ Matrix.unitaryGroup (Fin (2 ^ c)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      simp only [Pmat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, Matrix.one_apply]
      rw [Fintype.sum_equiv eIdx.symm _
        (fun x => pauliMatrix P (eIdx.symm i) x * star (pauliMatrix P (eIdx.symm j) x))
        (fun _ => rfl)]
      have hU : pauliMatrix P * (pauliMatrix P)ᴴ = 1 := by
        rw [pauliMatrix_isHermitian P, pauliMatrix_mul_self P]
      have h1 := congrFun (congrFun hU (eIdx.symm i)) (eIdx.symm j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        eIdx.symm.injective.eq_iff] using h1
    exact ((Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (Pmat P)).mp hmem v).le
  -- Bad event for each `(k : Fin 6, P ≠ I)` under `haarUnitaryMeasure (Fin (2 ^ c))`
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin (2 ^ c)) ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup (Fin (2 ^ c)) ℂ) := ⟨rfl⟩
  let pushVec (v : Qubits c) : EuclideanSpace ℂ (Fin (2 ^ c)) :=
    WithLp.toLp 2 fun i => v.ofLp (eIdx.symm i)
  have hpush_norm (v : Qubits c) : ‖pushVec v‖ = ‖v‖ := by
    have hsq : ‖pushVec v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, pushVec]
      exact Fintype.sum_equiv eIdx.symm _ (fun x => ‖v.ofLp x‖ ^ 2) fun _ => rfl
    nlinarith [norm_nonneg (pushVec v), norm_nonneg v]
  let bad (k : Fin 6) (P : PauliString c) : Set (Matrix.unitaryGroup (Fin (2 ^ c)) ℂ) :=
    {U | η / 2 < ‖⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U.val (pushVec (Svec k)),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U.val (pushVec (Svec k)))⟫_ℂ‖}
  have hbad_le (k : Fin 6) (P : PauliString c) (hP : P ≠ pauliIdentity c) :
      ((haarUnitaryMeasure (Fin (2 ^ c))) (bad k P)).toReal ≤
        2 * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2) := by
    have hS_meas : MeasurableSet {ψ : EuclideanSpace ℂ (Fin (2 ^ c)) |
        η / 2 < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P) ψ⟫_ℂ‖} := by
      have hcont : Continuous fun ψ : EuclideanSpace ℂ (Fin (2 ^ c)) =>
          ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P) ψ⟫_ℂ‖ :=
        continuous_norm.comp (continuous_inner.comp
          (continuous_id.prodMk (Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P)).continuous))
      exact measurableSet_lt measurable_const hcont.measurable
    have hact_meas : Measurable (fun U : Matrix.unitaryGroup (Fin (2 ^ c)) ℂ =>
        Matrix.toEuclideanCLM (𝕜 := ℂ) U.val (pushVec (Svec k))) := by
      have hcoord : Continuous (fun U : Matrix.unitaryGroup (Fin (2 ^ c)) ℂ =>
          fun i : Fin (2 ^ c) => ∑ j : Fin (2 ^ c), U.val i j * (pushVec (Svec k)).ofLp j) := by
        refine continuous_pi fun i => ?_
        have hsum : ∀ s : Finset (Fin (2 ^ c)),
            Continuous fun U : Matrix.unitaryGroup (Fin (2 ^ c)) ℂ =>
              ∑ j ∈ s, U.val i j * (pushVec (Svec k)).ofLp j := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert j s hjs ih =>
            simp_rw [Finset.sum_insert hjs]
            have h1 : Continuous fun M : Matrix (Fin (2 ^ c)) (Fin (2 ^ c)) ℂ => M i j :=
              (continuous_apply j).comp (continuous_apply i)
            have h2 : Continuous fun U : Matrix.unitaryGroup (Fin (2 ^ c)) ℂ => U.val i j :=
              h1.comp continuous_subtype_val
            exact (h2.mul continuous_const).add ih
        exact hsum Finset.univ
      exact ((PiLp.continuous_toLp 2 _).comp hcoord).measurable
    have hmap := haarUnitary_map_eq_haarSphere hDpos (v := pushVec (Svec k))
      (by rw [hpush_norm, hSvec_norm k])
    have heq : haarUnitaryMeasure (Fin (2 ^ c)) (bad k P) =
        haarSphereMeasure (2 ^ c) hDpos
          {ψ | η / 2 < ‖⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P) ψ⟫_ℂ‖} := by
      rw [← hmap, Measure.map_apply hact_meas hS_meas]
      rfl
    rw [heq]
    have hconc := pauli_expectation_concentration hDpos (Pmat P) (hPmat_herm P) (hPmat_tr P hP)
      (hPmat_norm P) (by linarith : 0 < η / 2)
    have hpow : (-(1 / 16 : ℝ) * ((2 ^ c : ℕ) : ℝ) * (η / 2) ^ 2) =
        -(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2 := by
      push_cast; ring
    simpa only [hpow] using hconc
  -- Union bound over `Fin 6 × {P : PauliString c | P ≠ I}`
  let nonId : Finset (PauliString c) := univ.filter fun P => P ≠ pauliIdentity c
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin (2 ^ c))) :=
    isProbabilityMeasure_haarUnitaryMeasure (Fin (2 ^ c))
  have hunion_lt :
      ((haarUnitaryMeasure (Fin (2 ^ c)))
        (⋃ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId, bad p.1 p.2)).toReal < 1 := by
    have hle1 : haarUnitaryMeasure (Fin (2 ^ c))
        (⋃ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId, bad p.1 p.2) ≤
        ∑ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId, haarUnitaryMeasure (Fin (2 ^ c)) (bad p.1 p.2) :=
      measure_biUnion_finset_le _ _
    have hsum_ne_top :
        (∑ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId,
          haarUnitaryMeasure (Fin (2 ^ c)) (bad p.1 p.2)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
    have hle2 : ((haarUnitaryMeasure (Fin (2 ^ c)))
        (⋃ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId, bad p.1 p.2)).toReal ≤
        ∑ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId,
          ((haarUnitaryMeasure (Fin (2 ^ c))) (bad p.1 p.2)).toReal := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono hsum_ne_top hle1
    have hle3 : (∑ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId,
        ((haarUnitaryMeasure (Fin (2 ^ c))) (bad p.1 p.2)).toReal) ≤
        (((univ : Finset (Fin 6)) ×ˢ nonId).card : ℝ) *
          (2 * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2)) := by
      calc _ ≤ ∑ _p ∈ (univ : Finset (Fin 6)) ×ˢ nonId,
              (2 * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2)) :=
            Finset.sum_le_sum fun p hp =>
              hbad_le p.1 p.2 (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((univ : Finset (Fin 6)) ×ˢ nonId).card : ℝ) ≤ 6 * (4 : ℝ) ^ c := by
      have h1 : nonId.card ≤ Fintype.card (PauliString c) := Finset.card_le_univ _
      have h2 : Fintype.card (PauliString c) = 4 ^ c := by
        change Fintype.card (Fin c → SinglePauli) = 4 ^ c
        have h4 : Fintype.card SinglePauli = 4 := by decide
        rw [Fintype.card_fun, h4, Fintype.card_fin]
      have h3 : ((univ : Finset (Fin 6)) ×ˢ nonId).card ≤ 6 * 4 ^ c := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left 6 (h1.trans_eq h2)
      exact_mod_cast h3
    have hle4 : (((univ : Finset (Fin 6)) ×ˢ nonId).card : ℝ) *
        (2 * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2)) ≤
        12 * (4 : ℝ) ^ c * Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2) := by
      have hexp : 0 ≤ Real.exp (-(1 / 64 : ℝ) * (2 : ℝ) ^ c * η ^ 2) := Real.exp_nonneg _
      nlinarith
    linarith
  -- Therefore some `U` lies outside all bad sets
  have hexistsU : ∃ U : Matrix.unitaryGroup (Fin (2 ^ c)) ℂ,
      U ∉ ⋃ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId, bad p.1 p.2 := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ p ∈ (univ : Finset (Fin 6)) ×ˢ nonId, bad p.1 p.2) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hall
    rw [huniv, measure_univ, ENNReal.toReal_one] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  obtain ⟨U₀, hU₀⟩ := hexistsU
  have hgood (k : Fin 6) (P : PauliString c) (hP : P ≠ pauliIdentity c) :
      ‖⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U₀.val (pushVec (Svec k)),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U₀.val (pushVec (Svec k)))⟫_ℂ‖ ≤ η / 2 := by
    by_contra hgt
    push Not at hgt
    have hmem : (k, P) ∈ (univ : Finset (Fin 6)) ×ˢ nonId :=
      Finset.mem_product.mpr ⟨Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩⟩
    have hbad : U₀ ∈ bad k P := hgt
    exact hU₀ (Set.mem_biUnion (x := (k, P)) hmem hbad)
  -- Relate `⟪U₀ (pushVec v), Pmat P (U₀ (pushVec w))⟫` to `⟪v, (Uconj U₀)ᴴ P (Uconj U₀) w⟫`
  have hinner_eq (v w : Qubits c) (P : PauliString c) :
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) ((Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val) w⟫_ℂ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) U₀.val (pushVec v),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U₀.val (pushVec w))⟫_ℂ := by
    have hmulU (u : Qubits c) :
        pushVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (Uconj U₀).val u) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) U₀.val (pushVec u) := by
      ext i
      change (∑ x : Fin c → Bool, U₀.val (eIdx (eIdx.symm i)) (eIdx x) * u.ofLp x) =
        ∑ j : Fin (2 ^ c), U₀.val i j * u.ofLp (eIdx.symm j)
      rw [Equiv.apply_symm_apply]
      exact Fintype.sum_equiv eIdx _ _ fun x => by simp
    have hmulP (u : Qubits c) :
        pushVec (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P) u) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Pmat P) (pushVec u) := by
      ext i
      change (∑ x : Fin c → Bool, pauliMatrix P (eIdx.symm i) x * u.ofLp x) =
        ∑ j : Fin (2 ^ c), pauliMatrix P (eIdx.symm i) (eIdx.symm j) * u.ofLp (eIdx.symm j)
      exact (Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl).symm
    have hpush_inner (u₁ u₂ : Qubits c) : ⟪u₁, u₂⟫_ℂ = ⟪pushVec u₁, pushVec u₂⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, pushVec]
      exact (Fintype.sum_equiv eIdx.symm _ _ fun _ => rfl).symm
    have hconj :
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) ((Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val) w⟫_ℂ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (Uconj U₀).val v,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (Uconj U₀).val w)⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (((Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val) *ᵥ w.ofLp) ⬝ᵥ star v.ofLp =
        (pauliMatrix P *ᵥ ((Uconj U₀).val *ᵥ w.ofLp)) ⬝ᵥ star ((Uconj U₀).val *ᵥ v.ofLp)
      calc (((Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val) *ᵥ w.ofLp) ⬝ᵥ star v.ofLp
          = star v.ofLp ⬝ᵥ (((Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val) *ᵥ w.ofLp) :=
            dotProduct_comm _ _
        _ = star v.ofLp ⬝ᵥ ((Uconj U₀).valᴴ *ᵥ (pauliMatrix P *ᵥ ((Uconj U₀).val *ᵥ w.ofLp))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v.ofLp ᵥ* (Uconj U₀).valᴴ) ⬝ᵥ (pauliMatrix P *ᵥ ((Uconj U₀).val *ᵥ w.ofLp)) := by
            rw [Matrix.dotProduct_mulVec]
        _ = star ((Uconj U₀).val *ᵥ v.ofLp) ⬝ᵥ (pauliMatrix P *ᵥ ((Uconj U₀).val *ᵥ w.ofLp)) := by
            rw [Matrix.star_mulVec]
        _ = (pauliMatrix P *ᵥ ((Uconj U₀).val *ᵥ w.ofLp)) ⬝ᵥ star ((Uconj U₀).val *ᵥ v.ofLp) :=
            dotProduct_comm _ _
    rw [hconj, hpush_inner, hmulU, hmulP, hmulU]
  -- Now finish via polarization for all `x, y ∈ Bool`
  refine ⟨c, hcpos, Uconj U₀, fun x y P hP => ?_⟩
  let A := Matrix.toEuclideanCLM (𝕜 := ℂ) ((Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val)
  have hA_bound (k : Fin 6) : ‖⟪Svec k, A (Svec k)⟫_ℂ‖ ≤ η / 2 := by
    rw [show ⟪Svec k, A (Svec k)⟫_ℂ = _ from hinner_eq (Svec k) (Svec k) P]
    exact hgood k P hP
  have hA_herm (v w : Qubits c) : ⟪w, A v⟫_ℂ = star ⟪v, A w⟫_ℂ := by
    let M : Matrix (Fin c → Bool) (Fin c → Bool) ℂ :=
      (Uconj U₀).valᴴ * pauliMatrix P * (Uconj U₀).val
    have hHerm : Mᴴ = M := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [(pauliMatrix_isHermitian P).eq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (M *ᵥ v.ofLp) ⬝ᵥ star w.ofLp = star ((M *ᵥ w.ofLp) ⬝ᵥ star v.ofLp)
    calc (M *ᵥ v.ofLp) ⬝ᵥ star w.ofLp
        = star w.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := dotProduct_comm _ _
      _ = (star w.ofLp ᵥ* M) ⬝ᵥ v.ofLp := by rw [Matrix.dotProduct_mulVec]
      _ = (star w.ofLp ᵥ* Mᴴ) ⬝ᵥ v.ofLp := by rw [hHerm]
      _ = star (M *ᵥ w.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.star_mulVec]
      _ = star ((M *ᵥ w.ofLp) ⬝ᵥ star v.ofLp) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  have hoff_bound : ‖⟪e0, A e1⟫_ℂ‖ ≤ η := by
    have hpol :
        ⟪e0, A e1⟫_ℂ =
          ((⟪Svec 2, A (Svec 2)⟫_ℂ - ⟪Svec 3, A (Svec 3)⟫_ℂ) +
            Complex.I * (⟪Svec 5, A (Svec 5)⟫_ℂ - ⟪Svec 4, A (Svec 4)⟫_ℂ)) / 2 := by
      have hexpand (z : ℂ) :
          ⟪(s : ℂ) • (e0 + z • e1), A ((s : ℂ) • (e0 + z • e1))⟫_ℂ =
            (1 / 2 : ℂ) * (⟪e0, A e0⟫_ℂ + z * ⟪e0, A e1⟫_ℂ +
              star z * ⟪e1, A e0⟫_ℂ + (star z * z) * ⟪e1, A e1⟫_ℂ) := by
        simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
          inner_add_right, Complex.conj_ofReal, ← Complex.star_def]
        have hs' : (s : ℂ) * (s : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hs2]; norm_num
        linear_combination
          (⟪e0, A e0⟫_ℂ + z * ⟪e0, A e1⟫_ℂ + star z * ⟪e1, A e0⟫_ℂ +
            star z * z * ⟪e1, A e1⟫_ℂ) * hs'
      have h2 : ⟪Svec 2, A (Svec 2)⟫_ℂ =
          (1 / 2 : ℂ) * (⟪e0, A e0⟫_ℂ + ⟪e0, A e1⟫_ℂ + ⟪e1, A e0⟫_ℂ + ⟪e1, A e1⟫_ℂ) := by
        simpa [Svec] using hexpand 1
      have h3 : ⟪Svec 3, A (Svec 3)⟫_ℂ =
          (1 / 2 : ℂ) * (⟪e0, A e0⟫_ℂ + (-1) * ⟪e0, A e1⟫_ℂ +
            star (-1 : ℂ) * ⟪e1, A e0⟫_ℂ + (star (-1 : ℂ) * (-1)) * ⟪e1, A e1⟫_ℂ) := by
        simpa [Svec, sub_eq_add_neg] using hexpand (-1)
      have h4 : ⟪Svec 4, A (Svec 4)⟫_ℂ =
          (1 / 2 : ℂ) * (⟪e0, A e0⟫_ℂ + Complex.I * ⟪e0, A e1⟫_ℂ +
            star Complex.I * ⟪e1, A e0⟫_ℂ + (star Complex.I * Complex.I) * ⟪e1, A e1⟫_ℂ) := by
        simpa [Svec] using hexpand Complex.I
      have h5 : ⟪Svec 5, A (Svec 5)⟫_ℂ =
          (1 / 2 : ℂ) * (⟪e0, A e0⟫_ℂ + (-Complex.I) * ⟪e0, A e1⟫_ℂ +
            star (-Complex.I) * ⟪e1, A e0⟫_ℂ +
              (star (-Complex.I) * (-Complex.I)) * ⟪e1, A e1⟫_ℂ) := by
        simpa [Svec, sub_eq_add_neg] using hexpand (-Complex.I)
      rw [h2, h3, h4, h5]
      simp only [map_one, map_neg, Complex.star_def, Complex.conj_I, one_mul, neg_mul,
        mul_neg, neg_neg]
      linear_combination (1 / 2 : ℂ) * (⟪e0, A e1⟫_ℂ - ⟪e1, A e0⟫_ℂ) * Complex.I_sq
    rw [hpol, norm_div, Complex.norm_ofNat]
    have htri :
        ‖(⟪Svec 2, A (Svec 2)⟫_ℂ - ⟪Svec 3, A (Svec 3)⟫_ℂ) +
          Complex.I * (⟪Svec 5, A (Svec 5)⟫_ℂ - ⟪Svec 4, A (Svec 4)⟫_ℂ)‖ ≤
        ‖⟪Svec 2, A (Svec 2)⟫_ℂ‖ + ‖⟪Svec 3, A (Svec 3)⟫_ℂ‖ +
          (‖⟪Svec 5, A (Svec 5)⟫_ℂ‖ + ‖⟪Svec 4, A (Svec 4)⟫_ℂ‖) := by
      calc _ ≤ ‖⟪Svec 2, A (Svec 2)⟫_ℂ - ⟪Svec 3, A (Svec 3)⟫_ℂ‖ +
              ‖Complex.I * (⟪Svec 5, A (Svec 5)⟫_ℂ - ⟪Svec 4, A (Svec 4)⟫_ℂ)‖ := norm_add_le _ _
        _ = ‖⟪Svec 2, A (Svec 2)⟫_ℂ - ⟪Svec 3, A (Svec 3)⟫_ℂ‖ +
              ‖⟪Svec 5, A (Svec 5)⟫_ℂ - ⟪Svec 4, A (Svec 4)⟫_ℂ‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ (‖⟪Svec 2, A (Svec 2)⟫_ℂ‖ + ‖⟪Svec 3, A (Svec 3)⟫_ℂ‖) +
              (‖⟪Svec 5, A (Svec 5)⟫_ℂ‖ + ‖⟪Svec 4, A (Svec 4)⟫_ℂ‖) :=
            add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    linarith [hA_bound 2, hA_bound 3, hA_bound 4, hA_bound 5]
  cases x <;> cases y
  · exact (hA_bound 0).trans (by linarith)
  · exact hoff_bound
  · change ‖⟪e1, A e0⟫_ℂ‖ ≤ η
    rw [hA_herm e0 e1, norm_star]
    exact hoff_bound
  · exact (hA_bound 1).trans (by linarith)

end Papers.arxiv_2606_19545
