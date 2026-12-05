module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.Analysis.Matrix.RealSpectralSplitting
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.MinimumDuration
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.SlowObstruction
public import Papers.arxiv_2610_02187.SpectralBoundary
public import Papers.arxiv_2610_02187.SpectralBoundaryCRT
public import Papers.arxiv_2610_02187.SpectralFloor
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 6 Examples: Weak Link, Fully Actuated Slow Plant, and Nonnormal Oscillator

This module formalizes the three spectral-geometry examples from Section 6
of Peregudin and Dinh (`arXiv:2610.02187v1`). All proofs use only standard Lean axioms.

## Main declarations

- **Section 6.1 (Weak link)**: `weakLinkA`, `weakLinkB`, `isControllable_weakLink`,
  `leastSingularValue_controllabilityMatrix_weakLink`, `realSpectralRadius_weakLink`,
  `minpoly_weakLink`, `boundaryMargin_weakLink`, and `weakLink_competitive`
  (`E_meas^κ ≍ μ`, `Γ ≍ μ`, `E_meas^κ / Γ ≍ 1`).
- **Section 6.1 (Fully actuated slow plant)**: `slowActG`, `slowActA`, `fullyActB`,
  `isControllable_slowAct_fullyAct`,
  `one_le_leastSingularValue_controllabilityMatrix_slowAct_fullyAct`,
  `realSpectralRadius_slowAct`, `minpoly_slowAct`, `boundaryMargin_slowAct`,
  `oracleTolerance_slowAct_fullyAct_le`, and `slowAct_fullyAct_competitive`
  (uniform competitiveness despite `b_∂(A_h) = 2 h → 0`).
- **Section 6.2 (Nonnormal oscillator)**: `oscA`, `oscB`, `oscScale`, `oscAAlt`,
  `l2OpNorm_oscA`, `oscA_sq`, `realSpectralRadius_oscA`, `minpoly_oscA`, `boundaryMargin_oscA`,
  `controllabilityMatrix_oscA_apply`, `leastSingularValue_controllabilityMatrix_oscA`,
  `isControllable_oscA`, `oscScale_inv_mul_oscA_mul`, `oscScale_inv_mul_oscB`,
  `not_isSchurStable_oscAAlt_add_mul`, `oracleTolerance_oscA_le`,
  `oscA_exactPulseTolerance_ge_div`, `oscA_measPulseTolerance_ge_div`, and `oscA_competitive`
  (`E_exact ≍ E_meas^κ ≍ Γ ≍ k⁻¹` despite `‖A_k‖ = k → ∞`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 6.1: weak-link family, fully actuated slow family `B = I_2`.
- Section 6.2: nonnormal oscillator family `A_k`, analysis factor `L_k = diag(1, k⁻¹)`, direct
  lower bound, and explicit disturbance / unstabilizable alternative `A'_k`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. General 2×2 Spectral, Controllability, and Similarity Helpers -/

section Helpers

private lemma norm_sq_fin_two (v : Fin 2 → ℝ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma norm_toLp_fin_two_sq (v : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  norm_sq_fin_two v

private lemma isControllable_of_leastSingularValue_pos {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hpos : 0 < Matrix.leastSingularValue (Matrix.controllabilityMatrix A B)) :
    A.IsControllable B := by
  rw [Matrix.leastSingularValue_pos_iff_posDef_mul_transpose,
    controllabilityMatrix_mul_transpose, Matrix.posDef_controllabilityGramian_iff] at hpos
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin]
  exact hpos

private lemma minpoly_eq_of_monic_natDegree_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    {p : Polynomial ℝ} (hp_monic : p.Monic) (hp_deg : p.natDegree = 2)
    (hp_aeval : Polynomial.aeval A p = 0) (hnot_scalar : ∀ c : ℝ, A ≠ c • 1) :
    minpoly ℝ A = p := by
  have hInt : IsIntegral ℝ A :=
    ⟨A.charpoly, Matrix.charpoly_monic A, Matrix.aeval_self_charpoly A⟩
  have hm_monic : (minpoly ℝ A).Monic := minpoly.monic hInt
  have hdvd : minpoly ℝ A ∣ p := minpoly.dvd ℝ A hp_aeval
  have hm_pos : 0 < (minpoly ℝ A).natDegree := minpoly.natDegree_pos hInt
  have hm_le : (minpoly ℝ A).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero).trans_eq hp_deg
  have hm_ne_one : (minpoly ℝ A).natDegree ≠ 1 := by
    intro hdeg
    let μ : ℝ := -(minpoly ℝ A).coeff 0
    have hmp_eq : minpoly ℝ A = Polynomial.X - Polynomial.C μ := by
      have hsum := (minpoly ℝ A).as_sum_range' 2 (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
      have hc1 : (minpoly ℝ A).coeff 1 = 1 := by
        rw [← hdeg, Polynomial.coeff_natDegree]
        exact hm_monic.leadingCoeff
      rw [hsum, hc1, Polynomial.monomial_zero_left, Polynomial.monomial_one_one_eq_X]
      dsimp only [μ]
      rw [map_neg, sub_neg_eq_add, add_comm]
    have haeval : Polynomial.aeval A (minpoly ℝ A) = 0 := minpoly.aeval ℝ A
    rw [hmp_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at haeval
    exact hnot_scalar μ (sub_eq_zero.mp haeval)
  have hm_eq : (minpoly ℝ A).natDegree = 2 := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q ≠ 0 := fun hq0 ↦ hp_monic.ne_zero (by rw [hq, hq0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hadd := Polynomial.natDegree_mul hm_monic.ne_zero hq_ne
    rw [← hq, hp_deg, hm_eq] at hadd
    omega
  have hq_monic : q.Monic := by
    have hl : p.leadingCoeff = (minpoly ℝ A).leadingCoeff * q.leadingCoeff := by
      rw [hq, Polynomial.leadingCoeff_mul]
    rw [hp_monic.leadingCoeff, hm_monic.leadingCoeff, one_mul] at hl
    exact hl.symm
  rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]

private lemma mem_spectrum_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔
      (z - A 0 0) * (z - A 1 1) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, smul_eq_mul, h01, h10, ↓reduceIte, mul_one, mul_zero, zero_sub,
    neg_mul, mul_neg, neg_neg]

private lemma realSpectralRadius_nonneg_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ A.realSpectralRadius := by
  rw [Matrix.realSpectralRadius_def]
  exact ENNReal.toReal_nonneg

private lemma prevBlock_mul_left_ex {n T : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : prevBlock (L * X) = L * prevBlock X := by
  ext i t; simp [prevBlock_apply, Matrix.mul_apply]

private lemma nextBlock_mul_left_ex {n T : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : nextBlock (L * X) = L * nextBlock X := by
  ext i t; simp [nextBlock_apply, Matrix.mul_apply]

private lemma posDef_conj_unit {n : ℕ} {P M : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hM : IsUnit M) : (Mᵀ * P * M).PosDef := by
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
    have hPT : Pᵀ = P := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    rw [hPT]
  · have hMv : M *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      have h1 : M⁻¹ *ᵥ (M *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
      simpa [h0] using h1.symm
    have hdot : v ⬝ᵥ (Mᵀ * P * M) *ᵥ v = (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) := by
      simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simpa only [star_trivial, hdot] using hP.dotProduct_mulVec_pos hMv

private lemma mem_compatibilitySet_conj {n m T : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hLLinv : L * L⁻¹ = 1)
    {δw δv : ℝ} {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    (hmem : (A', B') ∈ compatibilitySet δw δv xTilde U) :
    (L⁻¹ * A' * L, L⁻¹ * B') ∈
      compatibilitySet (‖L⁻¹‖ * δw) (‖L⁻¹‖ * δv) (L⁻¹ * xTilde) U := by
  obtain ⟨x', W', V', hx'0, hdyn', hmeas', hW', hV'⟩ := mem_compatibilitySet_iff.mp hmem
  refine mem_compatibilitySet_iff.mpr ⟨L⁻¹ * x', L⁻¹ * W', L⁻¹ * V',
    fun i ↦ by simp [Matrix.mul_apply, hx'0], ?_, by rw [hmeas', Matrix.mul_add],
    (Matrix.l2_opNorm_mul L⁻¹ W').trans (mul_le_mul_of_nonneg_left hW' (norm_nonneg _)),
    (Matrix.l2_opNorm_mul L⁻¹ V').trans (mul_le_mul_of_nonneg_left hV' (norm_nonneg _))⟩
  rw [nextBlock_mul_left_ex, prevBlock_mul_left_ex, hdyn', Matrix.mul_add, Matrix.mul_add]
  congr 1; congr 1
  · calc L⁻¹ * (A' * prevBlock x') = (L⁻¹ * A' * (L * L⁻¹)) * prevBlock x' := by
          rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L⁻¹ * A' * L * (L⁻¹ * prevBlock x') := by simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]

/-- Coordinate-change lower bound for predetermined policies: if `L` is invertible with
`L⁻¹ A L = A₀` and `L⁻¹ B = B₀`, then `ε_T^κ(U; A₀, B₀) / ‖L⁻¹‖ ≤ ε_T^κ(U; A, B)`. -/
private lemma tolerance_predetermined_ge_div_of_conj {n m T : ℕ} [NeZero n] {κ : ℝ} (hκ : 0 ≤ κ)
    {U : Matrix (Fin m) (Fin T) ℝ} (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1)
    {A A₀ L : Matrix (Fin n) (Fin n) ℝ} {B B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hL : IsUnit L) (hA : L⁻¹ * A * L = A₀) (hB : L⁻¹ * B = B₀) :
    tolerance κ T (predeterminedPolicy U) A₀ B₀ / ‖L⁻¹‖ ≤
      tolerance κ T (predeterminedPolicy U) A B := by
  have hL_det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_det
  have hLinv_unit : IsUnit L⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact hL_det.ringInverse
  have hLinv_ne : L⁻¹ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M 0 0) hLLinv
    simp [h0] at h1
  have hLinv_pos : 0 < ‖L⁻¹‖ := norm_pos_iff.mpr hLinv_ne
  refine le_tolerance_of_forall_lt hκ (isCausalPolicy_predeterminedPolicy hU)
    fun eps heps0 heps_lt ↦ ?_
  have hcert0 := isCertifiedLevel_of_lt_tolerance (mul_nonneg heps0 hLinv_pos.le)
    ((lt_div_iff₀ hLinv_pos).mp heps_lt)
  rw [isCertifiedLevel_iff] at hcert0 ⊢
  refine ⟨heps0, fun W V x xTilde U' hrun hW hV ↦ ?_⟩
  have hrun_d := isPhysicalRun_iff.mp hrun
  have hU'_eq : U' = U := hrun_d.2.2.1.trans (predeterminedPolicy_apply U xTilde)
  rw [hU'_eq] at hrun hrun_d ⊢
  have hrun0 : IsPhysicalRun (predeterminedPolicy U) A₀ B₀ (L⁻¹ * W) (L⁻¹ * V)
      (L⁻¹ * x) (L⁻¹ * xTilde) U := by
    rw [isPhysicalRun_iff]
    refine ⟨fun i ↦ by simp [Matrix.mul_apply, hrun_d.1],
      by rw [hrun_d.2.1, Matrix.mul_add], (predeterminedPolicy_apply U _).symm, ?_⟩
    rw [nextBlock_mul_left_ex, prevBlock_mul_left_ex, hrun_d.2.2.2,
      Matrix.mul_add, Matrix.mul_add]
    congr 1; congr 1
    · calc L⁻¹ * (A * prevBlock x) = (L⁻¹ * A * (L * L⁻¹)) * prevBlock x := by
            rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A₀ * (L⁻¹ * prevBlock x) := by rw [← hA]; simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hB]
  have hdw : ‖L⁻¹‖ * (eps * Real.sqrt T) = eps * ‖L⁻¹‖ * Real.sqrt T := by ring
  have hdv : ‖L⁻¹‖ * (κ * eps * Real.sqrt T) = κ * (eps * ‖L⁻¹‖) * Real.sqrt T := by ring
  have hW0 : ‖L⁻¹ * W‖ ≤ eps * ‖L⁻¹‖ * Real.sqrt T :=
    ((Matrix.l2_opNorm_mul L⁻¹ W).trans (mul_le_mul_of_nonneg_left hW hLinv_pos.le)).trans_eq hdw
  have hV0 : ‖L⁻¹ * V‖ ≤ κ * (eps * ‖L⁻¹‖) * Real.sqrt T :=
    ((Matrix.l2_opNorm_mul L⁻¹ V).trans (mul_le_mul_of_nonneg_left hV hLinv_pos.le)).trans_eq hdv
  obtain ⟨_, K₀, P₀, hKP₀⟩ := isCertifiable_iff.mp
    (hcert0.2 (L⁻¹ * W) (L⁻¹ * V) (L⁻¹ * x) (L⁻¹ * xTilde) U hrun0 hW0 hV0)
  rw [isCertificate_iff] at hKP₀
  refine isCertifiable_iff.mpr ⟨⟨(A, B), hrun.mem_compatibilitySet hW hV⟩,
    K₀ * L⁻¹, (L⁻¹)ᵀ * P₀ * L⁻¹, isCertificate_iff.mpr ⟨posDef_conj_unit hKP₀.1 hLinv_unit, ?_⟩⟩
  rintro ⟨A', B'⟩ hmem
  have hmem0 : (L⁻¹ * A' * L, L⁻¹ * B') ∈
      compatibilitySet (eps * ‖L⁻¹‖ * Real.sqrt T) (κ * (eps * ‖L⁻¹‖) * Real.sqrt T)
        (L⁻¹ * xTilde) U := by
    simpa only [hdw, hdv] using mem_compatibilitySet_conj hLLinv hmem
  have hcl : (L⁻¹ * A' * L + L⁻¹ * B' * K₀) * L⁻¹ = L⁻¹ * (A' + B' * (K₀ * L⁻¹)) := by
    calc (L⁻¹ * A' * L + L⁻¹ * B' * K₀) * L⁻¹
        = L⁻¹ * A' * (L * L⁻¹) + L⁻¹ * B' * (K₀ * L⁻¹) := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (A' + B' * (K₀ * L⁻¹)) := by
            rw [hLLinv, Matrix.mul_one, Matrix.mul_add]; simp only [Matrix.mul_assoc]
  have hlyap :
      (L⁻¹)ᵀ * P₀ * L⁻¹ -
        (A' + B' * (K₀ * L⁻¹))ᵀ * ((L⁻¹)ᵀ * P₀ * L⁻¹) * (A' + B' * (K₀ * L⁻¹)) =
      (L⁻¹)ᵀ * (P₀ - (L⁻¹ * A' * L + L⁻¹ * B' * K₀)ᵀ * P₀ *
        (L⁻¹ * A' * L + L⁻¹ * B' * K₀)) * L⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    have hclT : (L⁻¹)ᵀ * (L⁻¹ * A' * L + L⁻¹ * B' * K₀)ᵀ =
        (A' + B' * (K₀ * L⁻¹))ᵀ * (L⁻¹)ᵀ := by
      rw [← transpose_mul, hcl, transpose_mul]
    calc (A' + B' * (K₀ * L⁻¹))ᵀ * ((L⁻¹)ᵀ * P₀ * L⁻¹) * (A' + B' * (K₀ * L⁻¹))
        = ((A' + B' * (K₀ * L⁻¹))ᵀ * (L⁻¹)ᵀ) * P₀ * (L⁻¹ * (A' + B' * (K₀ * L⁻¹))) := by
            simp only [Matrix.mul_assoc]
      _ = ((L⁻¹)ᵀ * (L⁻¹ * A' * L + L⁻¹ * B' * K₀)ᵀ) * P₀ *
            ((L⁻¹ * A' * L + L⁻¹ * B' * K₀) * L⁻¹) := by rw [← hclT, ← hcl]
      _ = (L⁻¹)ᵀ * ((L⁻¹ * A' * L + L⁻¹ * B' * K₀)ᵀ * P₀ *
            (L⁻¹ * A' * L + L⁻¹ * B' * K₀)) * L⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hlyap]
  exact posDef_conj_unit (hKP₀.2 (L⁻¹ * A' * L, L⁻¹ * B') hmem0) hLinv_unit

end Helpers

/-! ### 2. Section 6.1: Weak Link (`A_μ = !![0, μ; 0, 0]`, `B = !![0; 1]`) -/

section WeakLink

/-- Weak-link state matrix `A_μ = !![0, μ; 0, 0]`. -/
def weakLinkA (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, μ; 0, 0]

lemma weakLinkA_def (μ : ℝ) : weakLinkA μ = !![0, μ; 0, 0] := by rfl

/-- Weak-link input matrix `B = !![0; 1]`. -/
def weakLinkB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

lemma weakLinkB_def : weakLinkB = !![0; 1] := by rfl

private lemma controllabilityBlock_weakLink_transpose_mulVec (μ : ℝ) (q : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((controllabilityBlock (weakLinkA μ) weakLinkB 2)ᵀ *ᵥ q)‖ ^ 2 =
      μ ^ 2 * q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    controllabilityBlock_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, weakLinkA_def,
    weakLinkB_def, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Real.norm_eq_abs, sq_abs]
  ring

/-- For `0 < μ ≤ 1`, the weak-link controllability scale satisfies `σ_min(𝒞(A_μ, B)) = μ`. -/
theorem leastSingularValue_controllabilityMatrix_weakLink {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    Matrix.leastSingularValue (Matrix.controllabilityMatrix (weakLinkA μ) weakLinkB) = μ := by
  rw [leastSingularValue_controllabilityMatrix_eq]
  refine le_antisymm ?_ ?_
  · let q : Fin 2 → ℝ := ![1, 0]
    have hq_norm : ‖WithLp.toLp 2 q‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_fin_two_sq]; simp [q])
    have hle := Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec
      (controllabilityBlock (weakLinkA μ) weakLinkB 2) q
    rw [hq_norm, mul_one] at hle
    have hval : ‖WithLp.toLp 2 ((controllabilityBlock (weakLinkA μ) weakLinkB 2)ᵀ *ᵥ q)‖ = μ :=
      (sq_eq_sq₀ (norm_nonneg _) hμ0.le).mp
        (by rw [controllabilityBlock_weakLink_transpose_mulVec]; simp [q])
    rwa [hval] at hle
  · refine Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, norm_toLp_fin_two_sq, controllabilityBlock_weakLink_transpose_mulVec]
    have hμsq : μ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (q 1)]

/-- For every `0 < μ`, the weak-link pair `(A_μ, B)` is controllable. -/
theorem isControllable_weakLink {μ : ℝ} (hμ : 0 < μ) :
    (weakLinkA μ).IsControllable weakLinkB := by
  refine isControllable_of_leastSingularValue_pos ?_
  rw [leastSingularValue_controllabilityMatrix_eq]
  refine lt_of_lt_of_le (lt_min hμ zero_lt_one) ?_
  refine Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, norm_toLp_fin_two_sq, controllabilityBlock_weakLink_transpose_mulVec]
  have hm1 : min μ 1 ^ 2 ≤ μ ^ 2 :=
    pow_le_pow_left₀ (le_min hμ.le zero_le_one) (min_le_left _ _) 2
  have hm2 : min μ 1 ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_min hμ.le zero_le_one) (min_le_right μ 1) 2
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- The weak-link matrix `A_μ` is nilpotent and has spectral radius `0`. -/
theorem realSpectralRadius_weakLink (μ : ℝ) : (weakLinkA μ).realSpectralRadius = 0 := by
  refine le_antisymm ?_ (realSpectralRadius_nonneg_fin_two _)
  refine Matrix.realSpectralRadius_le_of_forall_mem_spectrum le_rfl fun z hz ↦ ?_
  rw [mem_spectrum_fin_two_iff] at hz
  simp only [weakLinkA_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_zero, sub_zero, mul_zero] at hz
  simp [mul_self_eq_zero.mp hz]

/-- For `μ ≠ 0`, the minimal polynomial of `A_μ` is `X^2`. -/
theorem minpoly_weakLink {μ : ℝ} (hμ : μ ≠ 0) :
    minpoly ℝ (weakLinkA μ) = Polynomial.X ^ 2 := by
  refine minpoly_eq_of_monic_natDegree_two (Polynomial.monic_X_pow 2)
    (Polynomial.natDegree_X_pow 2) ?_ fun c hc ↦ ?_
  · rw [map_pow, Polynomial.aeval_X, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weakLinkA_def, Matrix.mul_apply, Fin.sum_univ_two]
  · have h01 : weakLinkA μ 0 1 = (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 :=
      congrFun (congrFun hc 0) 1
    have h01' : μ = 0 := by
      simpa only [weakLinkA_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero,
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] using h01
    exact hμ h01'

/-- For `μ ≠ 0`, the spectral boundary margin of `A_μ` equals `1`. -/
theorem boundaryMargin_weakLink {μ : ℝ} (hμ : μ ≠ 0) :
    boundaryMargin (weakLinkA μ) = 1 := by
  rw [boundaryMargin_def, minpoly_weakLink hμ, Polynomial.map_pow, Polynomial.map_X]
  let p : Polynomial ℂ := (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 0)
  have hfac : (Polynomial.X : Polynomial ℂ) ^ 2 = p := by simp [p, sq]
  rw [hfac]
  refine le_antisymm ?_ ?_
  · calc polyBoundaryMargin p
        ≤ leaveOneRootProd p.roots 1 := polyBoundaryMargin_le p (by simp)
      _ = 1 := by dsimp only [p]; rw [leaveOneRootProd_X_sub_C_mul_X_sub_C]; simp
  · obtain ⟨z, hz, hEq⟩ := exists_unit_norm_polyBoundaryMargin_eq p
    rw [hEq]
    dsimp only [p]
    rw [leaveOneRootProd_X_sub_C_mul_X_sub_C]
    simp [hz]

/-- Section 6.1 weak-link competitiveness: for every `κ ≥ 0`, there exist constants `c₁, c₂ > 0`
independent of `μ ∈ (0, 1]` such that `c₁ μ ≤ E_meas^κ(A_μ, B) ≤ Γ(A_μ, B) ≤ c₂ μ` and
`c₁ / c₂ ≤ E_meas^κ(A_μ, B) / Γ(A_μ, B)`. -/
theorem weakLink_competitive {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 →
        c₁ * μ ≤ measPulseTolerance κ (weakLinkA μ) weakLinkB ∧
        measPulseTolerance κ (weakLinkA μ) weakLinkB ≤ oracleTolerance (weakLinkA μ) weakLinkB ∧
        oracleTolerance (weakLinkA μ) weakLinkB ≤ c₂ * μ ∧
        c₁ / c₂ ≤
          measPulseTolerance κ (weakLinkA μ) weakLinkB /
            oracleTolerance (weakLinkA μ) weakLinkB := by
  obtain ⟨α, hα, _, hcomp⟩ := theorem_competitive 2 1 (M := 0) le_rfl
  obtain ⟨β, hβ, _, hchain⟩ := hcomp (b₀ := 1) zero_lt_one
  have hmax_pos : 0 < max 1 κ := lt_of_lt_of_le zero_lt_one (le_max_left 1 κ)
  refine ⟨α / max 1 κ, β, div_pos hα hmax_pos, hβ, fun {μ} hμ0 hμ1 ↦ ?_⟩
  have hch := hchain hκ (weakLinkA μ) weakLinkB (isControllable_weakLink hμ0)
    (realSpectralRadius_weakLink μ).le (boundaryMargin_weakLink hμ0.ne').ge
  rw [leastSingularValue_controllabilityMatrix_weakLink hμ0 hμ1] at hch
  have hlow : α / max 1 κ * μ ≤ measPulseTolerance κ (weakLinkA μ) weakLinkB := by
    simpa [div_mul_eq_mul_div] using hch.1
  have hmid : measPulseTolerance κ (weakLinkA μ) weakLinkB ≤
      oracleTolerance (weakLinkA μ) weakLinkB := hch.2.1
  have hhigh : oracleTolerance (weakLinkA μ) weakLinkB ≤ β * μ := by
    simpa using hch.2.2.2.1
  have hΓ_pos : 0 < oracleTolerance (weakLinkA μ) weakLinkB :=
    lt_of_lt_of_le (mul_pos (div_pos hα hmax_pos) hμ0) (hlow.trans hmid)
  have hratio : (α / max 1 κ) / β ≤
      measPulseTolerance κ (weakLinkA μ) weakLinkB / oracleTolerance (weakLinkA μ) weakLinkB := by
    rw [le_div_iff₀ hΓ_pos]
    calc (α / max 1 κ) / β * oracleTolerance (weakLinkA μ) weakLinkB
        ≤ (α / max 1 κ) / β * (β * μ) := mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = α / max 1 κ * μ := by field_simp [hβ.ne']
      _ ≤ measPulseTolerance κ (weakLinkA μ) weakLinkB := hlow
  exact ⟨hlow, hmid, hhigh, hratio⟩

end WeakLink

/-! ### 3. Section 6.1: Fully Actuated Slow Plant (`A_h = diag(1 - h, 1 - 2 h)`, `B = I_2`) -/

section FullyActuatedSlow

/-- Generator `G = diag(-1, -2)` of the two-state slow family. -/
def slowActG : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 0; 0, -2]

lemma slowActG_def : slowActG = !![(-1 : ℝ), 0; 0, -2] := by rfl

/-- Slow-actuation state matrix `A_h = I + h G = diag(1 - h, 1 - 2 h)`. -/
def slowActA (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := slowStateMatrix slowActG h

lemma slowActA_def (h : ℝ) : slowActA h = slowStateMatrix slowActG h := by rfl

/-- Explicit entrywise form `A_h = !![1 - h, 0; 0, 1 - 2 * h]`. -/
lemma slowActA_eq_of (h : ℝ) : slowActA h = !![1 - h, 0; 0, 1 - 2 * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slowActA_def, slowStateMatrix_apply, slowActG_def] <;> ring

/-- Full-actuation input matrix `B = I_2`. -/
def fullyActB : Matrix (Fin 2) (Fin 2) ℝ := 1

lemma fullyActB_def : fullyActB = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- For every `h : ℝ`, the fully actuated slow pair `(A_h, I_2)` has `σ_min(𝒞(A_h, I_2)) ≥ 1`. -/
theorem one_le_leastSingularValue_controllabilityMatrix_slowAct_fullyAct (h : ℝ) :
    1 ≤ Matrix.leastSingularValue (Matrix.controllabilityMatrix (slowActA h) fullyActB) := by
  rw [leastSingularValue_controllabilityMatrix_eq]
  have h1 : (1 : ℝ) ≤ Matrix.leastSingularValue fullyActB :=
    Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ by simp [fullyActB_def]
  calc (1 : ℝ) ≤ Matrix.leastSingularValue fullyActB := h1
    _ = Matrix.leastSingularValue (controllabilityBlock (slowActA h) fullyActB 1) :=
        (leastSingularValue_controllabilityBlock_one (slowActA h) fullyActB).symm
    _ ≤ Matrix.leastSingularValue (controllabilityBlock (slowActA h) fullyActB 2) :=
        leastSingularValue_controllabilityBlock_mono (slowActA h) fullyActB (by omega)

/-- For every `h : ℝ`, the fully actuated slow pair `(A_h, I_2)` is controllable. -/
theorem isControllable_slowAct_fullyAct (h : ℝ) :
    (slowActA h).IsControllable fullyActB :=
  isControllable_of_leastSingularValue_pos
    (lt_of_lt_of_le zero_lt_one
      (one_le_leastSingularValue_controllabilityMatrix_slowAct_fullyAct h))

/-- For `0 < h ≤ 1 / 2`, the spectral radius of `A_h` equals `1 - h`. -/
theorem realSpectralRadius_slowAct {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    (slowActA h).realSpectralRadius = 1 - h := by
  have h1h_nn : 0 ≤ 1 - h := by linarith
  have h2h_nn : 0 ≤ 1 - 2 * h := by linarith
  refine le_antisymm ?_ ?_
  · refine Matrix.realSpectralRadius_le_of_forall_mem_spectrum h1h_nn fun z hz ↦ ?_
    rw [mem_spectrum_fin_two_iff, slowActA_eq_of] at hz
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, mul_zero, sub_zero] at hz
    rcases mul_eq_zero.mp hz with h0 | h1
    · rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1h_nn]
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2h_nn]
      linarith
  · have hmem : ((1 - h : ℝ) : ℂ) ∈ spectrum ℂ ((slowActA h).map Complex.ofRealHom) := by
      rw [mem_spectrum_fin_two_iff, slowActA_eq_of]; simp
    have hle := Matrix.norm_le_realSpectralRadius_of_mem_spectrum hmem
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1h_nn] at hle

/-- For `0 < h ≤ 1 / 2`, the spectral radius of `A_h` is at most `1`. -/
theorem realSpectralRadius_slowAct_le_one {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    (slowActA h).realSpectralRadius ≤ 1 := by
  rw [realSpectralRadius_slowAct hh0 hh1]; linarith

/-- For `h ≠ 0`, the minimal polynomial of `A_h` is `(X - (1 - h))(X - (1 - 2 h))`. -/
theorem minpoly_slowAct {h : ℝ} (hh : h ≠ 0) :
    minpoly ℝ (slowActA h) =
      (Polynomial.X - Polynomial.C (1 - h)) * (Polynomial.X - Polynomial.C (1 - 2 * h)) := by
  have hm1 : (Polynomial.X - Polynomial.C (1 - h)).Monic := Polynomial.monic_X_sub_C _
  have hm2 : (Polynomial.X - Polynomial.C (1 - 2 * h)).Monic := Polynomial.monic_X_sub_C _
  refine minpoly_eq_of_monic_natDegree_two (hm1.mul hm2) ?_ ?_ fun c hc ↦ ?_
  · rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  · have hd : slowActA h = Matrix.diagonal ![1 - h, 1 - 2 * h] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [slowActA_eq_of, Matrix.diagonal]
    have h1 : Matrix.diagonal ![1 - h, 1 - 2 * h] - (1 - h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![0, -h] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]; ring
    have h2 : Matrix.diagonal ![1 - h, 1 - 2 * h] - (1 - 2 * h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![h, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]; ring
    have ha1 : Polynomial.aeval (slowActA h) (Polynomial.X - Polynomial.C (1 - h)) =
        Matrix.diagonal ![0, -h] := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hd, h1]
    have ha2 : Polynomial.aeval (slowActA h) (Polynomial.X - Polynomial.C (1 - 2 * h)) =
        Matrix.diagonal ![h, 0] := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hd, h2]
    rw [map_mul, ha1, ha2, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  · rw [slowActA_eq_of] at hc
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one] at h00 h11
    exact hh (by linarith)

/-- For `0 < h ≤ 1 / 2`, the spectral boundary margin of `A_h` equals `2 h` (tending to `0` as
`h ↓ 0`). -/
theorem boundaryMargin_slowAct {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    boundaryMargin (slowActA h) = 2 * h := by
  rw [boundaryMargin_def, minpoly_slowAct hh0.ne', Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  let μ₁ : ℂ := ((1 - h : ℝ) : ℂ)
  let μ₂ : ℂ := ((1 - 2 * h : ℝ) : ℂ)
  let p : Polynomial ℂ := (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂)
  change polyBoundaryMargin p = 2 * h
  have h2h_nn : 0 ≤ 1 - 2 * h := by linarith
  refine le_antisymm ?_ ?_
  · calc polyBoundaryMargin p
        ≤ leaveOneRootProd p.roots 1 := polyBoundaryMargin_le p (by simp)
      _ = max ‖(1 : ℂ) - μ₁‖ ‖(1 : ℂ) - μ₂‖ := leaveOneRootProd_X_sub_C_mul_X_sub_C μ₁ μ₂ 1
      _ = 2 * h := by
          have hd1 : ‖(1 : ℂ) - μ₁‖ = h := by
            rw [show (1 : ℂ) - μ₁ = (h : ℂ) by dsimp only [μ₁]; push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
          have hd2 : ‖(1 : ℂ) - μ₂‖ = 2 * h := by
            rw [show (1 : ℂ) - μ₂ = ((2 * h : ℝ) : ℂ) by dsimp only [μ₂]; push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          rw [hd1, hd2, max_eq_right (by linarith)]
  · obtain ⟨z, hz, hEq⟩ := exists_unit_norm_polyBoundaryMargin_eq p
    rw [hEq]
    dsimp only [p]
    rw [leaveOneRootProd_X_sub_C_mul_X_sub_C]
    have hμ₂_norm : ‖μ₂‖ = 1 - 2 * h := by
      dsimp only [μ₂]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2h_nn]
    have htri := norm_sub_norm_le z μ₂
    rw [hz, hμ₂_norm] at htri
    exact (by linarith : 2 * h ≤ ‖z - μ₂‖).trans (le_max_right _ _)

/-- For every `h : ℝ`, the causal oracle tolerance of `(A_h, I_2)` is at most `√2`. -/
theorem oracleTolerance_slowAct_fullyAct_le (h : ℝ) :
    oracleTolerance (slowActA h) fullyActB ≤ Real.sqrt 2 := by
  have hB : ‖fullyActB‖ ≤ 1 := l2OpNorm_le_of_mulVec zero_le_one fun x ↦ by simp [fullyActB_def]
  calc oracleTolerance (slowActA h) fullyActB
      ≤ Real.sqrt (2 : ℕ) * ‖fullyActB‖ :=
        oracleTolerance_le_sqrt_mul_l2OpNorm (slowActA h) fullyActB
    _ ≤ Real.sqrt 2 * 1 := by
        simpa using mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg (2 : ℝ))
    _ = Real.sqrt 2 := mul_one _

/-- Fully actuated slow-plant competitiveness: for every `κ ≥ 0`, there exists `c > 0`
independent of `h ∈ (0, 1 / 2]` such that `c ≤ E_meas^κ(A_h, I_2) ≤ Γ(A_h, I_2) ≤ √2` and
`c / √2 ≤ E_meas^κ(A_h, I_2) / Γ(A_h, I_2)`, even though `b_∂(A_h) = 2 h → 0`. -/
theorem slowAct_fullyAct_competitive {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
        c ≤ measPulseTolerance κ (slowActA h) fullyActB ∧
        measPulseTolerance κ (slowActA h) fullyActB ≤ oracleTolerance (slowActA h) fullyActB ∧
        oracleTolerance (slowActA h) fullyActB ≤ Real.sqrt 2 ∧
        c / Real.sqrt 2 ≤
          measPulseTolerance κ (slowActA h) fullyActB /
            oracleTolerance (slowActA h) fullyActB := by
  obtain ⟨α, hα, hfloor⟩ := short_experiment_floor 2 2 (M := 1) zero_le_one
  have hmax_pos : 0 < max 1 κ := lt_of_lt_of_le zero_lt_one (le_max_left 1 κ)
  refine ⟨α / max 1 κ, div_pos hα hmax_pos, fun {h} hh0 hh1 ↦ ?_⟩
  have hfl := (hfloor hκ (slowActA h) fullyActB (isControllable_slowAct_fullyAct h)
    (realSpectralRadius_slowAct_le_one hh0 hh1)).2.1
  have hlow : α / max 1 κ ≤ measPulseTolerance κ (slowActA h) fullyActB := by
    calc α / max 1 κ = α * 1 / max 1 κ := by ring
      _ ≤ α * Matrix.leastSingularValue (Matrix.controllabilityMatrix (slowActA h) fullyActB) /
            max 1 κ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (one_le_leastSingularValue_controllabilityMatrix_slowAct_fullyAct h) hα.le) hmax_pos.le
      _ ≤ measPulseTolerance κ (slowActA h) fullyActB := hfl
  have hmid : measPulseTolerance κ (slowActA h) fullyActB ≤
      oracleTolerance (slowActA h) fullyActB := by
    rw [measPulseTolerance_def]
    exact tolerance_le_oracleTolerance hκ (by omega)
      (isCausalPolicy_predeterminedPolicy (measPulseInput_colVec_norm_le_one 2 2))
      (slowActA h) fullyActB
  have hhigh := oracleTolerance_slowAct_fullyAct_le h
  have hΓ_pos : 0 < oracleTolerance (slowActA h) fullyActB :=
    lt_of_lt_of_le (div_pos hα hmax_pos) (hlow.trans hmid)
  have hratio : (α / max 1 κ) / Real.sqrt 2 ≤
      measPulseTolerance κ (slowActA h) fullyActB / oracleTolerance (slowActA h) fullyActB := by
    rw [le_div_iff₀ hΓ_pos]
    calc (α / max 1 κ) / Real.sqrt 2 * oracleTolerance (slowActA h) fullyActB
        ≤ (α / max 1 κ) / Real.sqrt 2 * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ = α / max 1 κ := div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne'
      _ ≤ measPulseTolerance κ (slowActA h) fullyActB := hlow
  exact ⟨hlow, hmid, hhigh, hratio⟩

end FullyActuatedSlow

/-! ### 4. Section 6.2: Nonnormal Oscillator (`A_k = !![0, -k; k⁻¹, 0]`, `B = !![1; 0]`) -/

section NonnormalOscillator

/-- Nonnormal oscillator state matrix `A_k = !![0, -k; k⁻¹, 0]`. -/
def oscA (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -k; k⁻¹, 0]

lemma oscA_def (k : ℝ) : oscA k = !![0, -k; k⁻¹, 0] := by rfl

/-- Nonnormal oscillator input matrix `B = !![1; 0]`. -/
def oscB : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

lemma oscB_def : oscB = !![1; 0] := by rfl

/-- Diagonal similarity factor `L_k = diag(1, k⁻¹)` normalizing `(A_k, B)` to `(A_1, B)`. -/
def oscScale (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, k⁻¹]

lemma oscScale_def (k : ℝ) : oscScale k = Matrix.diagonal ![1, k⁻¹] := by rfl

/-- Unstabilizable alternative state matrix `A'_k = !![0, -k; 0, 1]`. -/
def oscAAlt (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -k; 0, 1]

lemma oscAAlt_def (k : ℝ) : oscAAlt k = !![0, -k; 0, 1] := by rfl

/-- For `1 ≤ k`, the `ℓ²` operator norm of `A_k` equals `k`. -/
theorem l2OpNorm_oscA {k : ℝ} (hk : 1 ≤ k) : ‖oscA k‖ = k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  refine le_antisymm ?_ ?_
  · refine l2OpNorm_le_of_mulVec hk_pos.le fun x ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hk_pos.le (norm_nonneg x)) ?_
    rw [mul_pow, norm_sq_fin_two, norm_toLp_fin_two_sq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, oscA_def, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero]
    have hinv_le : (k⁻¹) ^ 2 ≤ k ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hk_pos.le) ((inv_le_one_of_one_le₀ hk).trans hk) 2
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx_norm : ‖x‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_fin_two_sq]; simp)
    have hle := (oscA k).l2_opNorm_mulVec x
    rw [hx_norm, mul_one] at hle
    have hval : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (oscA k *ᵥ x.ofLp)‖ = k :=
      (sq_eq_sq₀ (norm_nonneg _) hk_pos.le).mp (by
        rw [norm_sq_fin_two]; simp [x, oscA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    rwa [hval] at hle

/-- For `k ≠ 0`, `A_k^2 = -I_2`. -/
theorem oscA_sq {k : ℝ} (hk : k ≠ 0) :
    oscA k ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oscA_def, Matrix.mul_apply, Fin.sum_univ_two, hk]

/-- For `k ≠ 0`, the spectral radius of `A_k` equals `1`. -/
theorem realSpectralRadius_oscA {k : ℝ} (hk : k ≠ 0) :
    (oscA k).realSpectralRadius = 1 := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  refine le_antisymm ?_ ?_
  · refine Matrix.realSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun z hz ↦ ?_
    rw [mem_spectrum_fin_two_iff] at hz
    simp only [oscA_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero, sub_zero, Complex.ofReal_neg,
      Complex.ofReal_inv, neg_mul, sub_neg_eq_add] at hz
    rw [mul_inv_cancel₀ hkC] at hz
    have hzsq : z ^ 2 = -1 := by linear_combination hz
    have hnsq : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hzsq, norm_neg, norm_one]
    exact ((sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using hnsq)).le
  · have hmem : Complex.I ∈ spectrum ℂ ((oscA k).map Complex.ofRealHom) := by
      rw [mem_spectrum_fin_two_iff]
      simp [oscA_def, Complex.I_mul_I, mul_inv_cancel₀ hkC]
    simpa using Matrix.norm_le_realSpectralRadius_of_mem_spectrum hmem

/-- For `k ≠ 0`, the minimal polynomial of `A_k` is `X^2 + 1`. -/
theorem minpoly_oscA {k : ℝ} (hk : k ≠ 0) :
    minpoly ℝ (oscA k) = Polynomial.X ^ 2 + 1 := by
  have hlt : (1 : Polynomial ℝ).degree < (Polynomial.X ^ 2 : Polynomial ℝ).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]
    decide
  have hnat_lt : (1 : Polynomial ℝ).natDegree < (Polynomial.X ^ 2 : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
    omega
  have hp_monic : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).Monic := by
    rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt,
      Polynomial.leadingCoeff_X_pow]
  have hp_deg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hnat_lt, Polynomial.natDegree_X_pow]
  refine minpoly_eq_of_monic_natDegree_two hp_monic hp_deg ?_ fun c hc ↦ ?_
  · rw [map_add, map_pow, Polynomial.aeval_X, map_one, oscA_sq hk, neg_add_cancel]
  · have h01 : oscA k 0 1 = (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 :=
      congrFun (congrFun hc 0) 1
    have h01' : -k = 0 := by
      simpa only [oscA_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero,
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] using h01
    exact hk (neg_eq_zero.mp h01')

/-- For `k ≠ 0`, the spectral boundary margin of `A_k` equals `√2`. -/
theorem boundaryMargin_oscA {k : ℝ} (hk : k ≠ 0) :
    boundaryMargin (oscA k) = Real.sqrt 2 := by
  rw [boundaryMargin_def, minpoly_oscA hk, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  let p : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I))
  have hfac : (Polynomial.X : Polynomial ℂ) ^ 2 + 1 = p := by
    dsimp only [p]
    have hI2 : Polynomial.C Complex.I ^ 2 = (-1 : Polynomial ℂ) := by
      rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
    rw [map_neg, sub_neg_eq_add]
    linear_combination hI2
  rw [hfac]
  refine le_antisymm ?_ ?_
  · calc polyBoundaryMargin p
        ≤ leaveOneRootProd p.roots 1 := polyBoundaryMargin_le p (by simp)
      _ = max ‖(1 : ℂ) - Complex.I‖ ‖(1 : ℂ) - (-Complex.I)‖ :=
          leaveOneRootProd_X_sub_C_mul_X_sub_C Complex.I (-Complex.I) 1
      _ = Real.sqrt 2 := by
          have h1 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
            rw [Complex.norm_def, Complex.normSq_apply]; norm_num
          have h2 : ‖(1 : ℂ) - (-Complex.I)‖ = Real.sqrt 2 := by
            rw [sub_neg_eq_add, Complex.norm_def, Complex.normSq_apply]; norm_num
          rw [h1, h2, max_self]
  · obtain ⟨z, hz, hEq⟩ := exists_unit_norm_polyBoundaryMargin_eq p
    rw [hEq]
    dsimp only [p]
    rw [leaveOneRootProd_X_sub_C_mul_X_sub_C]
    have hnormSq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [Complex.normSq_apply] at h1
      linarith [sq z.re, sq z.im]
    have hsum : ‖z - Complex.I‖ ^ 2 + ‖z - (-Complex.I)‖ ^ 2 = 4 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_neg_eq_add, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, sub_zero, add_zero]
      nlinarith [hnormSq]
    have hmax_sq : 2 ≤ (max ‖z - Complex.I‖ ‖z - (-Complex.I)‖) ^ 2 := by
      rcases le_total ‖z - Complex.I‖ ‖z - (-Complex.I)‖ with hle | hle
      · rw [max_eq_right hle]
        linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
      · rw [max_eq_left hle]
        linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
    exact Real.sqrt_le_iff.mpr ⟨le_trans (norm_nonneg _) (le_max_left _ _), hmax_sq⟩

/-- Entrywise form of the 2-step controllability matrix `𝒞(A_k, B) = diag(1, k⁻¹)` (up to column
index `Fin 2 × Fin 1`). -/
theorem controllabilityMatrix_oscA_apply (k : ℝ) (i : Fin 2)
    (p : Fin (Fintype.card (Fin 2)) × Fin 1) :
    Matrix.controllabilityMatrix (oscA k) oscB i p =
      (!![1, 0; 0, k⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) i (p.1.cast (Fintype.card_fin 2)) := by
  rcases p with ⟨j, r⟩
  fin_cases r
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.controllabilityMatrix_apply, oscA_def, oscB_def, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.cast]

private lemma controllabilityBlock_oscA_transpose_mulVec (k : ℝ) (q : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((controllabilityBlock (oscA k) oscB 2)ᵀ *ᵥ q)‖ ^ 2 =
      q 0 ^ 2 + (k⁻¹) ^ 2 * q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    controllabilityBlock_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, oscA_def, oscB_def,
    Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, Real.norm_eq_abs, sq_abs]
  ring

/-- For `1 ≤ k`, the controllability scale of `(A_k, B)` satisfies `σ_min(𝒞(A_k, B)) = k⁻¹`. -/
theorem leastSingularValue_controllabilityMatrix_oscA {k : ℝ} (hk : 1 ≤ k) :
    Matrix.leastSingularValue (Matrix.controllabilityMatrix (oscA k) oscB) = k⁻¹ := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [leastSingularValue_controllabilityMatrix_eq]
  refine le_antisymm ?_ ?_
  · let q : Fin 2 → ℝ := ![0, 1]
    have hq_norm : ‖WithLp.toLp 2 q‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_fin_two_sq]; simp [q])
    have hle := Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec
      (controllabilityBlock (oscA k) oscB 2) q
    rw [hq_norm, mul_one] at hle
    have hval : ‖WithLp.toLp 2 ((controllabilityBlock (oscA k) oscB 2)ᵀ *ᵥ q)‖ = k⁻¹ :=
      (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hk_pos.le)).mp
        (by rw [controllabilityBlock_oscA_transpose_mulVec]; simp [q])
    rwa [hval] at hle
  · refine Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, norm_toLp_fin_two_sq, controllabilityBlock_oscA_transpose_mulVec]
    have hinv_le : (k⁻¹) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (inv_nonneg.mpr hk_pos.le) (inv_le_one_of_one_le₀ hk) 2
    nlinarith [sq_nonneg (q 0)]

/-- For every `k ≠ 0`, the nonnormal oscillator `(A_k, B)` is controllable. -/
theorem isControllable_oscA {k : ℝ} (hk : k ≠ 0) :
    (oscA k).IsControllable oscB := by
  refine isControllable_of_leastSingularValue_pos ?_
  rw [leastSingularValue_controllabilityMatrix_eq]
  have hinv_pos : 0 < |k⁻¹| := abs_pos.mpr (inv_ne_zero hk)
  refine lt_of_lt_of_le (lt_min zero_lt_one hinv_pos) ?_
  refine Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, norm_toLp_fin_two_sq, controllabilityBlock_oscA_transpose_mulVec]
  have hm1 : min 1 |k⁻¹| ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_min zero_le_one hinv_pos.le) (min_le_left 1 |k⁻¹|) 2
  have hm2 : min 1 |k⁻¹| ^ 2 ≤ (k⁻¹) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (le_min zero_le_one hinv_pos.le) (min_le_right 1 |k⁻¹|) 2
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

private lemma oscScale_isUnit {k : ℝ} (hk : k ≠ 0) : IsUnit (oscScale k) := by
  rw [Matrix.isUnit_iff_isUnit_det, oscScale_def, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [isUnit_iff_ne_zero, hk]

private lemma oscScale_inv_eq {k : ℝ} (hk : k ≠ 0) :
    (oscScale k)⁻¹ = Matrix.diagonal ![1, k] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [oscScale_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hk]

private lemma l2OpNorm_oscScale_inv {k : ℝ} (hk : 1 ≤ k) :
    ‖(oscScale k)⁻¹‖ = k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [oscScale_inv_eq hk_pos.ne']
  refine le_antisymm ?_ ?_
  · refine l2OpNorm_le_of_mulVec hk_pos.le fun x ↦ ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hk_pos.le (norm_nonneg x)) ?_
    rw [mul_pow, norm_sq_fin_two, norm_toLp_fin_two_sq]
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h1k : (1 : ℝ) ≤ k ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx_norm : ‖x‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_toLp_fin_two_sq]; simp)
    have hle := (Matrix.diagonal (![1, k] : Fin 2 → ℝ)).l2_opNorm_mulVec x
    rw [hx_norm, mul_one] at hle
    have hval :
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm
          ((Matrix.diagonal (![1, k] : Fin 2 → ℝ)) *ᵥ x.ofLp)‖ = k :=
      (sq_eq_sq₀ (norm_nonneg _) hk_pos.le).mp (by
        rw [norm_sq_fin_two]; simp [x, Matrix.mulVec_diagonal])
    rwa [hval] at hle

/-- Similarity identity `L_k⁻¹ A_k L_k = A_1`. -/
theorem oscScale_inv_mul_oscA_mul {k : ℝ} (hk : k ≠ 0) :
    (oscScale k)⁻¹ * oscA k * oscScale k = oscA 1 := by
  rw [oscScale_inv_eq hk, oscScale_def, oscA_def, oscA_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal, hk]

/-- Input invariance `L_k⁻¹ B = B` under the oscillator analysis scaling. -/
theorem oscScale_inv_mul_oscB {k : ℝ} (hk : k ≠ 0) :
    (oscScale k)⁻¹ * oscB = oscB := by
  rw [oscScale_inv_eq hk, oscB_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]

/-- Direct coordinate-scaling lower bound for `E_exact(A_k, B)` via `L_k = diag(1, k⁻¹)`. -/
theorem oscA_exactPulseTolerance_ge_div {k : ℝ} (hk : 1 ≤ k) :
    exactPulseTolerance (oscA 1) oscB * k⁻¹ ≤ exactPulseTolerance (oscA k) oscB := by
  have hk_ne : k ≠ 0 := (lt_of_lt_of_le zero_lt_one hk).ne'
  rw [exactPulseTolerance_def (oscA k) oscB]
  calc exactPulseTolerance (oscA 1) oscB * k⁻¹
      = tolerance 0 (1 * 2 + 1) (predeterminedPolicy (exactPulseInput 2 1)) (oscA 1) oscB /
          ‖(oscScale k)⁻¹‖ := by
        rw [exactPulseTolerance_def, ← div_eq_mul_inv, l2OpNorm_oscScale_inv hk]
    _ ≤ tolerance 0 (1 * 2 + 1) (predeterminedPolicy (exactPulseInput 2 1)) (oscA k) oscB :=
        tolerance_predetermined_ge_div_of_conj le_rfl (exactPulseInput_colVec_norm_le_one 2 1)
          (oscScale_isUnit hk_ne) (oscScale_inv_mul_oscA_mul hk_ne) (oscScale_inv_mul_oscB hk_ne)

/-- Direct coordinate-scaling lower bound for `E_meas^κ(A_k, B)` via `L_k = diag(1, k⁻¹)`. -/
theorem oscA_measPulseTolerance_ge_div {κ k : ℝ} (hκ : 0 ≤ κ) (hk : 1 ≤ k) :
    measPulseTolerance κ (oscA 1) oscB * k⁻¹ ≤ measPulseTolerance κ (oscA k) oscB := by
  have hk_ne : k ≠ 0 := (lt_of_lt_of_le zero_lt_one hk).ne'
  rw [measPulseTolerance_def κ (oscA k) oscB]
  calc measPulseTolerance κ (oscA 1) oscB * k⁻¹
      = tolerance κ (1 * (2 + 1)) (predeterminedPolicy (measPulseInput 2 1)) (oscA 1) oscB /
          ‖(oscScale k)⁻¹‖ := by
        rw [measPulseTolerance_def, ← div_eq_mul_inv, l2OpNorm_oscScale_inv hk]
    _ ≤ tolerance κ (1 * (2 + 1)) (predeterminedPolicy (measPulseInput 2 1)) (oscA k) oscB :=
        tolerance_predetermined_ge_div_of_conj hκ (measPulseInput_colVec_norm_le_one 2 1)
          (oscScale_isUnit hk_ne) (oscScale_inv_mul_oscA_mul hk_ne) (oscScale_inv_mul_oscB hk_ne)

/-- The alternative oscillator pair `(A'_k, B)` has uncontrollable eigenvalue `1`, so no state
feedback gain `K` stabilizes it. -/
theorem not_isSchurStable_oscAAlt_add_mul (k : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    ¬ (oscAAlt k + oscB * K).IsSchurStable := by
  intro hschur
  have hmem : (1 : ℂ) ∈ spectrum ℂ ((oscAAlt k + oscB * K).map Complex.ofRealHom) := by
    rw [mem_spectrum_fin_two_iff]
    simp [oscAAlt_def, oscB_def, Matrix.vecMul, dotProduct]
  have hlt := Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur 1 hmem
  simp at hlt

/-- Explicit causal oracle upper bound `Γ(A_k, B) ≤ k⁻¹` via the state-feedback disturbance
`w_t = (0, -x_{1,t} / k)ᵀ` and the unstabilizable alternative `A'_k = !![0, -k; 0, 1]`. -/
theorem oracleTolerance_oscA_le {k : ℝ} (hk : 0 < k) :
    oracleTolerance (oscA k) oscB ≤ k⁻¹ := by
  let π₀ := predeterminedPolicy (n := 2) (0 : Matrix (Fin 1) (Fin 1) ℝ)
  have hπ₀ : IsCausalPolicy π₀ := isCausalPolicy_predeterminedPolicy fun t ↦ by
    have hc0 : colVec (0 : Matrix (Fin 1) (Fin 1) ℝ) t = 0 := by ext; simp [colVec_apply]
    rw [hc0, norm_zero]
    exact zero_le_one
  rw [oracleTolerance_def]
  refine csSup_le ⟨tolerance 0 1 π₀ (oscA k) oscB, ⟨1, le_rfl, π₀, hπ₀, rfl⟩⟩ ?_
  rintro r ⟨T, hT, π, hπ, rfl⟩
  refine tolerance_le_of_not_isCertifiedLevel (inv_nonneg.mpr hk.le) fun hcert ↦ ?_
  obtain ⟨run, hrun, _⟩ := existsUnique_physicalRun hπ (oscAAlt k) oscB 0 0
  let x := run.1
  let U := run.2.2
  have hrun_d := isPhysicalRun_iff.mp hrun
  have hx0 : ∀ i : Fin 2, x i 0 = 0 := hrun_d.1
  have hxt_eq : run.2.1 = x := by simpa [x] using hrun_d.2.1
  have hU_eq : U = π x := hrun_d.2.2.1.trans (congrArg π hxt_eq)
  have hdyn : nextBlock x = oscAAlt k * prevBlock x + oscB * U := by
    simpa [x, U] using hrun_d.2.2.2
  have hx1_zero : ∀ s : Fin (T + 1), x 1 s = 0 := by
    rintro ⟨j, hj⟩
    induction j with
    | zero => exact hx0 1
    | succ j ih =>
      let t : Fin T := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hd := congrFun (congrFun hdyn 1) t
      simp only [nextBlock_apply, prevBlock_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, oscAAlt_def, oscB_def, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
        zero_add, add_zero] at hd
      change x 1 t.succ = 0
      rw [hd]
      exact ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
  have hx0_bound : ∀ s : Fin (T + 1), |x 0 s| ≤ 1 := by
    rintro ⟨j, hj⟩
    cases j with
    | zero =>
      change |x 0 0| ≤ 1
      rw [hx0 0, abs_zero]
      exact zero_le_one
    | succ j =>
      let t : Fin T := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hd := congrFun (congrFun hdyn 0) t
      simp only [nextBlock_apply, prevBlock_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, oscAAlt_def, oscB_def, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
        zero_add, add_zero, hx1_zero t.castSucc, mul_zero] at hd
      change |x 0 t.succ| ≤ 1
      rw [hd]
      have hU_le : ‖colVec U t‖ ≤ 1 := by
        rw [hU_eq]
        exact (isCausalPolicy_iff.mp hπ).1 x t
      simpa only [colVec_apply, Real.norm_eq_abs] using (norm_le_pi_norm (colVec U t) 0).trans hU_le
  let W : Matrix (Fin 2) (Fin T) ℝ :=
    Matrix.of fun i t ↦ if i = 0 then 0 else -(x 0 t.castSucc) / k
  have hrun_osc : IsPhysicalRun π (oscA k) oscB W 0 x x U := by
    rw [isPhysicalRun_iff]
    refine ⟨hx0, (add_zero x).symm, hU_eq, ?_⟩
    ext i t
    fin_cases i
    · have hd := congrFun (congrFun hdyn 0) t
      change nextBlock x 0 t = (oscA k * prevBlock x + oscB * U + W) 0 t
      simp only [nextBlock_apply, prevBlock_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, oscA_def, oscAAlt_def, oscB_def, W, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, add_zero] at hd ⊢
      exact hd
    · have hd := congrFun (congrFun hdyn 1) t
      change nextBlock x 1 t = (oscA k * prevBlock x + oscB * U + W) 1 t
      simp only [nextBlock_apply, prevBlock_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, oscA_def, oscAAlt_def, oscB_def, W, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : Fin 2) ≠ 0 by decide,
        ↓reduceIte, zero_mul, add_zero, hx1_zero t.castSucc, mul_zero] at hd ⊢
      rw [hd, div_eq_mul_inv]
      ring
  have hW_norm : ‖W‖ ≤ k⁻¹ * Real.sqrt T := by
    refine (l2OpNorm_le_frobeniusNorm W).trans ?_
    rw [frobeniusNorm_def, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [W, Matrix.of_apply, ↓reduceIte, zero_pow two_ne_zero, Finset.sum_const_zero,
      zero_add, show (1 : Fin 2) ≠ 0 by decide]
    calc ∑ t : Fin T, (-x 0 t.castSucc / k) ^ 2
        ≤ ∑ _t : Fin T, (k⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [neg_div, neg_sq, div_eq_mul_inv, mul_pow]
          have hxsq : x 0 t.castSucc ^ 2 ≤ 1 := by
            have h1 := hx0_bound t.castSucc
            nlinarith [sq_abs (x 0 t.castSucc), abs_nonneg (x 0 t.castSucc)]
          nlinarith [sq_nonneg k⁻¹]
      _ = (T : ℝ) * (k⁻¹) ^ 2 := by simp
      _ = (k⁻¹ * Real.sqrt T) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
  rw [isCertifiedLevel_iff] at hcert
  have hcompat := hcert.2 W 0 x x U hrun_osc hW_norm (by rw [norm_zero]; simp)
  have hmem_alt : (oscAAlt k, oscB) ∈
      compatibilitySet (k⁻¹ * Real.sqrt T) (0 * k⁻¹ * Real.sqrt T) x U := by
    refine mem_compatibilitySet_iff.mpr ⟨x, 0, 0, hx0, by simpa using hdyn, (add_zero x).symm,
      by rw [norm_zero]; positivity, by rw [norm_zero]; simp⟩
  obtain ⟨_, K, P, hKP⟩ := isCertifiable_iff.mp hcompat
  exact not_isSchurStable_oscAAlt_add_mul k K (hKP.isSchurStable hmem_alt)

/-- Nonnormal-oscillator competitiveness: for every `κ ≥ 0`, there exists `c₁ > 0`
independent of `k ≥ 1` such that `c₁ k⁻¹ ≤ E_exact(A_k, B) ≤ Γ(A_k, B) ≤ k⁻¹`,
`c₁ k⁻¹ ≤ E_meas^κ(A_k, B) ≤ Γ(A_k, B) ≤ k⁻¹`, and both shortest pulse sequences retain at least
the constant fraction `c₁` of `Γ(A_k, B)` despite `‖A_k‖ = k → ∞`. -/
theorem oscA_competitive {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {k : ℝ}, 1 ≤ k →
        c₁ * k⁻¹ ≤ exactPulseTolerance (oscA k) oscB ∧
        c₁ * k⁻¹ ≤ measPulseTolerance κ (oscA k) oscB ∧
        measPulseTolerance κ (oscA k) oscB ≤ oracleTolerance (oscA k) oscB ∧
        exactPulseTolerance (oscA k) oscB ≤ oracleTolerance (oscA k) oscB ∧
        oracleTolerance (oscA k) oscB ≤ k⁻¹ ∧
        c₁ ≤ measPulseTolerance κ (oscA k) oscB / oracleTolerance (oscA k) oscB ∧
        c₁ ≤ exactPulseTolerance (oscA k) oscB / oracleTolerance (oscA k) oscB := by
  have hctrl1 : (oscA 1).IsControllable oscB := isControllable_oscA one_ne_zero
  have hexact1_pos : 0 < exactPulseTolerance (oscA 1) oscB := by
    rw [exactPulseTolerance_def]
    exact (isUniversalPredetermined_iff.mp (isUniversalPredetermined_exactPulseInput 2 1)).2
      (oscA 1) oscB hctrl1
  have hmeas1_pos : 0 < measPulseTolerance κ (oscA 1) oscB := by
    rw [measPulseTolerance_def]
    exact (isUniversalPredetermined_iff.mp (isUniversalPredetermined_measPulseInput 2 1 hκ)).2
      (oscA 1) oscB hctrl1
  let c₁ := min (exactPulseTolerance (oscA 1) oscB) (measPulseTolerance κ (oscA 1) oscB)
  have hc₁_pos : 0 < c₁ := lt_min hexact1_pos hmeas1_pos
  refine ⟨c₁, hc₁_pos, fun {k} hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hexact_lo : c₁ * k⁻¹ ≤ exactPulseTolerance (oscA k) oscB :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hk_pos.le)).trans
      (oscA_exactPulseTolerance_ge_div hk)
  have hmeas_lo : c₁ * k⁻¹ ≤ measPulseTolerance κ (oscA k) oscB :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hk_pos.le)).trans
      (oscA_measPulseTolerance_ge_div hκ hk)
  have hmeas_le_Γ : measPulseTolerance κ (oscA k) oscB ≤ oracleTolerance (oscA k) oscB := by
    rw [measPulseTolerance_def]
    exact tolerance_le_oracleTolerance hκ (by omega)
      (isCausalPolicy_predeterminedPolicy (measPulseInput_colVec_norm_le_one 2 1))
      (oscA k) oscB
  have hexact_le_Γ : exactPulseTolerance (oscA k) oscB ≤ oracleTolerance (oscA k) oscB := by
    rw [exactPulseTolerance_def]
    exact tolerance_le_oracleTolerance le_rfl (by omega)
      (isCausalPolicy_predeterminedPolicy (exactPulseInput_colVec_norm_le_one 2 1))
      (oscA k) oscB
  have hΓ_hi : oracleTolerance (oscA k) oscB ≤ k⁻¹ := oracleTolerance_oscA_le hk_pos
  have hΓ_pos : 0 < oracleTolerance (oscA k) oscB :=
    lt_of_lt_of_le (mul_pos hc₁_pos (inv_pos.mpr hk_pos)) (hmeas_lo.trans hmeas_le_Γ)
  have hratio_meas : c₁ ≤ measPulseTolerance κ (oscA k) oscB / oracleTolerance (oscA k) oscB := by
    rw [le_div_iff₀ hΓ_pos]
    exact (mul_le_mul_of_nonneg_left hΓ_hi hc₁_pos.le).trans hmeas_lo
  have hratio_exact : c₁ ≤ exactPulseTolerance (oscA k) oscB / oracleTolerance (oscA k) oscB := by
    rw [le_div_iff₀ hΓ_pos]
    exact (mul_le_mul_of_nonneg_left hΓ_hi hc₁_pos.le).trans hexact_lo
  exact ⟨hexact_lo, hmeas_lo, hmeas_le_Γ, hexact_le_Γ, hΓ_hi, hratio_meas, hratio_exact⟩

end NonnormalOscillator

end Papers.arxiv_2610_02187
