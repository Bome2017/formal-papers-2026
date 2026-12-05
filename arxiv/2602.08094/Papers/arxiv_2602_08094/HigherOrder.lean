module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2602_08094.Definitions

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist

/-!
# Higher-Order Decoupled Symplectic Tableaus and Multistep Obstructions

Formalization of Section 4.2 (`main.tex` L720–724) and Appendix D (`main.tex` L1690–1746) of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`):
repaired trace determinant identities (`decoupledTrace`, `traceScalarS`,
`decoupledTrace_eq_det_div`, Erratum #4), repaired full-rank limit
(`tendsto_decoupledTrace_atTop_of_det_ne_zero`), constructive 2-stage arbitrary trace limits
(`exists_twoStage_tendsto_decoupledTrace`), SDIRK2 (`dirk2Tableau`) trace / `√44` instability /
coupled PRK unboundedness, the 2-stage 2nd-order stiffly accurate counterexample
`sdirk2PosTableau` (Erratum #5), and BDF2/FDF2 multistep / companion obstructions.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open scoped Topology Matrix
open ButcherTableau NumericalAnalysis LinearMultistep

/-! ### 1. Repaired Trace Determinant Identity (Appendix D, L1694–1698) -/

section TraceDeterminantIdentity

/-- Harmonic-oscillator trace `Re(R_T(i h) + R_{T†}(i h))` of the decoupled symplectic method `Ξ₁`
built from an `s`-stage Runge–Kutta tableau `T` at normalized frequency `h` (L1638, L1696). -/
def decoupledTrace {s : ℕ} (T : ButcherTableau s) (h : ℝ) : ℝ :=
  (T.stabilityFunction (Complex.I * h) + T.symmAdjoint.stabilityFunction (Complex.I * h)).re

lemma decoupledTrace_def {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    decoupledTrace T h =
      (T.stabilityFunction (Complex.I * h) + T.symmAdjoint.stabilityFunction (Complex.I * h)).re :=
  by rfl

@[simp, grind =] lemma decoupledTrace_apply {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    decoupledTrace T h =
      (T.stabilityFunction (Complex.I * h) + T.symmAdjoint.stabilityFunction (Complex.I * h)).re :=
  by rfl

theorem decoupledTrace_symmAdjoint {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    decoupledTrace T.symmAdjoint h = decoupledTrace T h := by simp [add_comm]

/-- Scalar `s = bᵀ (I - h² A A†)⁻¹ e` in the rank-one determinant factorization (L1698). -/
def traceScalarS {s : ℕ} (T : ButcherTableau s) (h : ℝ) : ℝ :=
  dotProduct T.weights ((1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix))⁻¹ *ᵥ (1 : Fin s → ℝ))

lemma traceScalarS_def {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    traceScalarS T h =
      dotProduct T.weights ((1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix))⁻¹ *ᵥ (1 : Fin s → ℝ)) :=
  by rfl

@[simp, grind =] lemma traceScalarS_apply {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    traceScalarS T h =
      dotProduct T.weights ((1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix))⁻¹ *ᵥ (1 : Fin s → ℝ)) :=
  by rfl

/-- Equivalence between `traceScalarS T h` and `h⁻² bᵀ (h⁻² I - A A†)⁻¹ e` (L1698) for `h ≠ 0`. -/
theorem traceScalarS_eq_inv_sq_mul {s : ℕ} (T : ButcherTableau s) {h : ℝ} (hh : h ≠ 0) :
    traceScalarS T h = (h ^ 2)⁻¹ * dotProduct T.weights
      ((((h ^ 2)⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) -
        T.matrix * T.symmAdjoint.matrix)⁻¹) *ᵥ (1 : Fin s → ℝ)) := by
  rw [traceScalarS_def]
  set W : Matrix (Fin s) (Fin s) ℝ := 1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hsc : (h ^ 2)⁻¹ • (1 : Matrix (Fin s) (Fin s) ℝ) - T.matrix * T.symmAdjoint.matrix =
      (h ^ 2)⁻¹ • W := by dsimp only [W]; rw [smul_sub, smul_smul, inv_mul_cancel₀ hh2, one_smul]
  rw [hsc]
  by_cases hu : IsUnit W.det
  · have hinv : ((h ^ 2)⁻¹ • W)⁻¹ = h ^ 2 • W⁻¹ := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hh2, one_smul,
        Matrix.mul_nonsing_inv _ hu])
    rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hh2, one_mul]
  · have hdet0 : W.det = 0 := by by_contra hne; exact hu (isUnit_iff_ne_zero.mpr hne)
    have hu_sc : ¬ IsUnit ((h ^ 2)⁻¹ • W).det := by
      rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit W hu, Matrix.nonsing_inv_apply_not_isUnit _ hu_sc]; simp

/-- Sylvester's determinant commutativity `det(I - c A† A) = det(I - c A A†)`. -/
theorem det_one_sub_smul_symmAdjoint_mul_comm {s : ℕ} (T : ButcherTableau s) (c : ℝ) :
    (1 - c • (T.symmAdjoint.matrix * T.matrix)).det =
      (1 - c • (T.matrix * T.symmAdjoint.matrix)).det := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul T.matrix c, Matrix.det_one_sub_mul_comm]

private lemma map_ofReal_det {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    (M.map (algebraMap ℝ ℂ)).det = (M.det : ℂ) := by
  change ((algebraMap ℝ ℂ).mapMatrix M).det = (algebraMap ℝ ℂ) M.det; rw [RingHom.map_det]

private lemma det_one_add_imag_conj {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (h : ℝ) :
    starRingEnd ℂ ((1 - (Complex.I * h) • A.map (algebraMap ℝ ℂ)).det) =
      (1 + (Complex.I * h) • A.map (algebraMap ℝ ℂ)).det := by
  rw [RingHom.map_det]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp [Complex.conj_ofReal]

private lemma normSq_stabilityPencil_eq_det_one_add_sq {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    Complex.normSq (T.stabilityPencil (Complex.I * h)).det = (1 + h ^ 2 • T.matrix ^ 2).det := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, T.stabilityPencil_def]
  have hA : T.complexMatrix = T.matrix.map (algebraMap ℝ ℂ) := by ext; simp [complexMatrix_apply]
  rw [hA, det_one_add_imag_conj, ← Matrix.det_mul, ← map_ofReal_det]
  congr 1
  have hsqI : (Complex.I * (h : ℂ)) * (Complex.I * (h : ℂ)) = -((h ^ 2 : ℝ) : ℂ) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]; push_cast; ring
  have hexp : (1 - (Complex.I * h) • T.matrix.map (algebraMap ℝ ℂ)) *
      (1 + (Complex.I * h) • T.matrix.map (algebraMap ℝ ℂ)) =
      1 - ((Complex.I * (h : ℂ)) * (Complex.I * (h : ℂ))) •
        (T.matrix.map (algebraMap ℝ ℂ) ^ 2) := by
    rw [mul_add, mul_one, sub_mul, one_mul, smul_mul_smul, ← sq (T.matrix.map (algebraMap ℝ ℂ))]
    abel
  rw [hexp, hsqI]
  ext i j
  have h2 : ((T.matrix.map (algebraMap ℝ ℂ)) ^ 2) i j = ((T.matrix ^ 2) i j : ℂ) := by
    change (((algebraMap ℝ ℂ).mapMatrix T.matrix) ^ 2) i j = _; rw [← map_pow]; rfl
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, neg_mul, sub_neg_eq_add, h2]
  simp only [Complex.coe_algebraMap]
  split_ifs <;> push_cast <;> ring

/-- Strict positivity of `det(I + h² A²)` whenever `T.stabilityPencil (i h)` is nonsingular. -/
theorem det_one_add_sq_smul_matrix_sq_pos {s : ℕ} (T : ButcherTableau s) {h : ℝ}
    (hdet : (T.stabilityPencil (Complex.I * h)).det ≠ 0) :
    0 < (1 + h ^ 2 • T.matrix ^ 2).det := by
  rw [← normSq_stabilityPencil_eq_det_one_add_sq]; exact Complex.normSq_pos.mpr hdet

private lemma prod_one_add_imag_symmAdjoint {s : ℕ} (T : ButcherTableau s) (h : ℝ) :
    (1 + (Complex.I * h) • T.complexMatrix) * (1 + (Complex.I * h) • T.symmAdjoint.complexMatrix) =
    (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).map (algebraMap ℝ ℂ) +
      (Complex.I * h) • Matrix.vecMulVec (1 : Fin s → ℂ) T.complexWeights := by
  have hsum : T.complexMatrix + T.symmAdjoint.complexMatrix =
      Matrix.vecMulVec (1 : Fin s → ℂ) T.complexWeights := by
    ext i j; simp [complexMatrix_apply, symmAdjoint_matrix_apply, Matrix.vecMulVec_apply,
      complexWeights_apply]
  have hmul : T.complexMatrix * T.symmAdjoint.complexMatrix =
      (T.matrix * T.symmAdjoint.matrix).map (algebraMap ℝ ℂ) := by
    ext i j; simp [Matrix.mul_apply, complexMatrix_apply]
  have hsqI : (Complex.I * (h : ℂ)) * (Complex.I * (h : ℂ)) = -((h ^ 2 : ℝ) : ℂ) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]; push_cast; ring
  have hexp : (1 + (Complex.I * h) • T.complexMatrix) *
      (1 + (Complex.I * h) • T.symmAdjoint.complexMatrix) =
      1 + (Complex.I * h) • (T.complexMatrix + T.symmAdjoint.complexMatrix) +
        ((Complex.I * h) * (Complex.I * h)) • (T.complexMatrix * T.symmAdjoint.complexMatrix) := by
    rw [mul_add, mul_one, add_mul, one_mul, smul_add, smul_mul_smul]; abel
  rw [hexp, hsum, hmul, hsqI]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, neg_mul, Complex.coe_algebraMap]
  split_ifs <;> push_cast <;> ring

private lemma re_det_add_imag_vecMulVec {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ)
    (u v : Fin s → ℝ) (y : ℝ) :
    ((M.map (algebraMap ℝ ℂ) +
      (Complex.I * y) • Matrix.vecMulVec (fun i ↦ (u i : ℂ)) (fun j ↦ (v j : ℂ))).det).re =
      M.det := by
  let D : (Fin s → ℂ) [⋀^Fin s]→ₗ[ℂ] ℂ := Matrix.detRowAlternating
  let Mc : Matrix (Fin s) (Fin s) ℂ := M.map (algebraMap ℝ ℂ)
  let uc : Fin s → ℂ := fun i ↦ Complex.I * ((y * u i : ℝ) : ℂ)
  let vc : Fin s → ℂ := fun j ↦ (v j : ℂ)
  let e (S : Finset (Fin s)) : ℂ := D (S.piecewise (fun _ ↦ vc) fun i ↦ Mc i)
  have hexp : (Mc + (Complex.I * y) • Matrix.vecMulVec (fun i ↦ (u i : ℂ)) vc).det =
      ∑ S : Finset (Fin s), (∏ i ∈ S, uc i) * e S := by
    have hm : (fun i ↦ (Mc + (Complex.I * y) • Matrix.vecMulVec (fun i ↦ (u i : ℂ)) vc) i) =
        (fun i ↦ uc i • vc) + fun i ↦ Mc i := by
      ext i j; simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, uc, vc]; push_cast; ring
    refine (congrArg D hm).trans <| (D.map_add_univ _ _).trans <| Finset.sum_congr rfl fun S _ ↦ ?_
    convert D.map_piecewise_smul uc (S.piecewise (fun _ ↦ vc) fun i ↦ Mc i) S using 2
    exact congrArg D <| S.piecewise_congr (fun i hi ↦ by simp [hi]) fun i hi ↦ by simp [hi]
  have hterm (S : Finset (Fin s)) : ((∏ i ∈ S, uc i) * e S).re = if S = ∅ then M.det else 0 := by
    obtain rfl | hS := S.eq_empty_or_nonempty
    · have he0 : e ∅ = (M.det : ℂ) := map_ofReal_det M
      simp [he0]
    · obtain ⟨i, rfl⟩ | ⟨i, hi, j, hj, hij⟩ := hS.exists_eq_singleton_or_nontrivial
      · have hei : e {i} = ((M.updateRow i v).det : ℂ) := by
          have hup : (Finset.piecewise {i} (fun _ ↦ vc) fun k ↦ Mc k) =
              (M.updateRow i v).map (algebraMap ℝ ℂ) := by
            ext k l; by_cases hk : k = i <;> simp [hk, vc, Mc]
          exact (congrArg D hup).trans (map_ofReal_det (M.updateRow i v))
        simp [hei, uc]
      · have hzero : e S = 0 :=
          D.map_eq_zero_of_eq _ (by simp [Finset.mem_coe.mp hi, Finset.mem_coe.mp hj]) hij
        simp [hzero, hS.ne_empty]
  change ((Mc + (Complex.I * y) • Matrix.vecMulVec (fun i ↦ (u i : ℂ)) vc).det).re = M.det
  rw [hexp, Complex.re_sum]; simp_rw [hterm]; simp

/-- Exact real part `Re R_T(i h) = det(I - h² A A†) / det(I + h² A²)`. -/
theorem re_stabilityFunction_imag_eq_det_div {s : ℕ} (T : ButcherTableau s) {h : ℝ}
    (hdet : (T.stabilityPencil (Complex.I * h)).det ≠ 0) :
    (T.stabilityFunction (Complex.I * h)).re =
      (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det / (1 + h ^ 2 • T.matrix ^ 2).det := by
  rw [T.stabilityFunction_eq_det_symmAdjoint_div hdet, Complex.div_re,
    normSq_stabilityPencil_eq_det_one_add_sq, ← add_div]
  have hconj : starRingEnd ℂ ((T.stabilityPencil (Complex.I * h)).det) =
      (1 + (Complex.I * h) • T.complexMatrix).det := by
    rw [T.stabilityPencil_def]
    have hA : T.complexMatrix = T.matrix.map (algebraMap ℝ ℂ) := by ext; simp [complexMatrix_apply]
    rw [hA, det_one_add_imag_conj]
  have hmul : ((1 + (Complex.I * h) • T.symmAdjoint.complexMatrix).det).re *
        ((T.stabilityPencil (Complex.I * h)).det).re +
      ((1 + (Complex.I * h) • T.symmAdjoint.complexMatrix).det).im *
        ((T.stabilityPencil (Complex.I * h)).det).im =
      ((1 + (Complex.I * h) • T.complexMatrix) *
        (1 + (Complex.I * h) • T.symmAdjoint.complexMatrix)).det.re := by
    rw [Matrix.det_mul, ← hconj, mul_comm]; simp [Complex.mul_re]; ring
  rw [hmul, prod_one_add_imag_symmAdjoint]
  have h1 : (1 : Fin s → ℂ) = fun _ ↦ ((1 : ℝ) : ℂ) := by ext; simp
  have hb : T.complexWeights = fun j ↦ (T.weights j : ℂ) := by ext; rfl
  rw [h1, hb, re_det_add_imag_vecMulVec _ (fun _ ↦ 1) T.weights h]

/-- Sum-of-ratios formula for `decoupledTrace T h`. -/
theorem decoupledTrace_eq_sum_det_div {s : ℕ} (T : ButcherTableau s) {h : ℝ}
    (h1 : (T.stabilityPencil (Complex.I * h)).det ≠ 0)
    (h2 : (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0) :
    decoupledTrace T h =
      (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det / (1 + h ^ 2 • T.matrix ^ 2).det +
        (1 - h ^ 2 • (T.symmAdjoint.matrix * T.matrix)).det /
          (1 + h ^ 2 • T.symmAdjoint.matrix ^ 2).det := by
  rw [decoupledTrace_def, Complex.add_re, re_stabilityFunction_imag_eq_det_div T h1,
    re_stabilityFunction_imag_eq_det_div T.symmAdjoint h2, symmAdjoint_symmAdjoint]

/-- Unconditional common-denominator determinant formula for `decoupledTrace T h`. -/
theorem decoupledTrace_eq_common_det_div {s : ℕ} (T : ButcherTableau s) {h : ℝ}
    (h1 : (T.stabilityPencil (Complex.I * h)).det ≠ 0)
    (h2 : (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0) :
    decoupledTrace T h =
      ((1 - h ^ 2 • (T.symmAdjoint.matrix * T.matrix)).det * (1 + h ^ 2 • T.matrix ^ 2).det +
        (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det *
          (1 + h ^ 2 • T.symmAdjoint.matrix ^ 2).det) /
        ((1 + h ^ 2 • T.matrix ^ 2).det * (1 + h ^ 2 • T.symmAdjoint.matrix ^ 2).det) := by
  rw [decoupledTrace_eq_sum_det_div T h1 h2,
    div_add_div _ _ (det_one_add_sq_smul_matrix_sq_pos T h1).ne'
      (det_one_add_sq_smul_matrix_sq_pos T.symmAdjoint h2).ne']
  congr 1; ring

/-- Rank-one determinant norm identity:
`det(I + h² A²) * det(I + h² (A†)²) = det(I - h² A A†)² * (1 + h² s²)` when
`det(I - h² A A†) ≠ 0`. -/
theorem det_mul_det_eq_sq_mul_one_add_sq_traceScalarS {s : ℕ} (T : ButcherTableau s) {h : ℝ}
    (hM : (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det ≠ 0) :
    (1 + h ^ 2 • T.matrix ^ 2).det * (1 + h ^ 2 • T.symmAdjoint.matrix ^ 2).det =
      (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det ^ 2 *
        (1 + h ^ 2 * (traceScalarS T h) ^ 2) := by
  let M : Matrix (Fin s) (Fin s) ℝ := 1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)
  let Mc : Matrix (Fin s) (Fin s) ℂ := M.map (algebraMap ℝ ℂ)
  have huR : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have huC : IsUnit Mc.det := by
    rw [map_ofReal_det]; exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hM)
  have hMc_inv : Mc⁻¹ = M⁻¹.map (algebraMap ℝ ℂ) := Matrix.inv_eq_right_inv <| by
    change (algebraMap ℝ ℂ).mapMatrix M * (algebraMap ℝ ℂ).mapMatrix M⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ huR, map_one]
  have hvec : (Complex.I * h) • Matrix.vecMulVec (1 : Fin s → ℂ) T.complexWeights =
      Matrix.vecMulVec (fun _ : Fin s ↦ Complex.I * (h : ℂ)) T.complexWeights := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  have hdet_prod : ((1 + (Complex.I * h) • T.complexMatrix) *
        (1 + (Complex.I * h) • T.symmAdjoint.complexMatrix)).det =
      (M.det : ℂ) * (1 + Complex.I * ((h * traceScalarS T h : ℝ) : ℂ)) := by
    rw [prod_one_add_imag_symmAdjoint, hvec]
    change (Mc + Matrix.vecMulVec (fun _ : Fin s ↦ Complex.I * (h : ℂ)) T.complexWeights).det = _
    rw [Matrix.det_add_vecMulVec_of_isUnit huC, map_ofReal_det, hMc_inv]; congr 2
    have h1 : (fun _ : Fin s ↦ Complex.I * (h : ℂ)) = (Complex.I * (h : ℂ)) • (1 : Fin s → ℂ) := by
      ext; simp
    rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct T.complexWeights ((M⁻¹.map (algebraMap ℝ ℂ)) *ᵥ (1 : Fin s → ℂ)) =
        (traceScalarS T h : ℂ) := by
      simp only [traceScalarS_def, dotProduct, Matrix.mulVec, complexWeights_apply,
        Matrix.map_apply, Pi.one_apply, mul_one, Complex.coe_algebraMap, M]; push_cast; rfl
    rw [hdot]; push_cast; ring
  have hn : ∀ B : ButcherTableau s,
      Complex.normSq (1 + (Complex.I * h) • B.complexMatrix).det =
        (1 + h ^ 2 • B.matrix ^ 2).det := fun B ↦ by
    have hc : (1 + (Complex.I * h) • B.complexMatrix).det =
        starRingEnd ℂ ((B.stabilityPencil (Complex.I * h)).det) := by
      rw [B.stabilityPencil_def]
      have hB : B.complexMatrix = B.matrix.map (algebraMap ℝ ℂ) := by
        ext; simp [complexMatrix_apply]
      rw [hB, det_one_add_imag_conj]
    rw [hc, Complex.normSq_conj, normSq_stabilityPencil_eq_det_one_add_sq]
  rw [← hn T, ← hn T.symmAdjoint, ← map_mul, ← Matrix.det_mul, hdet_prod, map_mul,
    Complex.normSq_ofReal, ← sq]
  congr 1; simp [Complex.normSq_apply]; ring

/-- **Repaired Matrix-Determinant-Lemma Trace Identity** (`main.tex` L1696 repaired):
`decoupledTrace T h = (det(I + h² A²) + det(I + h² (A†)²)) / (det(I - h² A A†) * (1 + h² s²))`. -/
theorem decoupledTrace_eq_det_div {s : ℕ} (T : ButcherTableau s) {h : ℝ}
    (h1 : (T.stabilityPencil (Complex.I * h)).det ≠ 0)
    (h2 : (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0)
    (hM : (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det ≠ 0) :
    decoupledTrace T h =
      ((1 + h ^ 2 • T.matrix ^ 2).det + (1 + h ^ 2 • T.symmAdjoint.matrix ^ 2).det) /
        ((1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det *
          (1 + h ^ 2 * (traceScalarS T h) ^ 2)) := by
  rw [decoupledTrace_eq_common_det_div T h1 h2, det_one_sub_smul_symmAdjoint_mul_comm T (h ^ 2),
    det_mul_det_eq_sq_mul_one_add_sq_traceScalarS T hM]
  have h1s : 1 + h ^ 2 * (traceScalarS T h) ^ 2 ≠ 0 := by positivity
  field_simp [hM, h1s]

/-- Erratum #4 witness on `backwardEulerTableau` at `h = 1`: `decoupledTrace = 3 / 2`, whereas the
duplicated-numerator formula in `main.tex` L1696 evaluates to `1`. -/
theorem backwardEulerTableau_decoupledTrace_one_erratum :
    let paperRhs :=
      ((1 + (1 : ℝ) ^ 2 • backwardEulerTableau.symmAdjoint.matrix).det +
        (1 + (1 : ℝ) ^ 2 • backwardEulerTableau.symmAdjoint.matrix).det) /
        ((1 - (1 : ℝ) ^ 2 •
            (backwardEulerTableau.matrix * backwardEulerTableau.symmAdjoint.matrix)).det *
          (1 + (1 : ℝ) ^ 2 * (traceScalarS backwardEulerTableau 1) ^ 2))
    decoupledTrace backwardEulerTableau 1 = 3 / 2 ∧
      paperRhs = 1 ∧ decoupledTrace backwardEulerTableau 1 ≠ paperRhs := by
  intro paperRhs
  have hp1 : (backwardEulerTableau.stabilityPencil (Complex.I * (1 : ℝ))).det ≠ 0 := by
    rw [det_backwardEulerTableau_stabilityPencil]
    intro h0; have hre := congrArg Complex.re h0; simp at hre
  have hp2 : (backwardEulerTableau.symmAdjoint.stabilityPencil (Complex.I * (1 : ℝ))).det ≠ 0 := by
    rw [symmAdjoint_backwardEulerTableau, Matrix.det_unique]; simp
  have htr : decoupledTrace backwardEulerTableau 1 = 3 / 2 := by
    rw [decoupledTrace_eq_sum_det_div backwardEulerTableau hp1 hp2]
    simp [Matrix.det_unique, sq, Matrix.mul_apply]; norm_num
  have hM1 : 1 - (1 : ℝ) ^ 2 •
      (backwardEulerTableau.matrix * backwardEulerTableau.symmAdjoint.matrix) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hs1 : traceScalarS backwardEulerTableau 1 = 1 := by
    rw [traceScalarS_def, hM1, Matrix.inv_eq_right_inv (mul_one 1), Matrix.one_mulVec]
    simp [dotProduct]
  have hp : paperRhs = 1 := by dsimp only [paperRhs]; rw [hM1, hs1]; simp [Matrix.det_unique]
  exact ⟨htr, hp, by rw [htr, hp]; norm_num⟩

end TraceDeterminantIdentity

/-! ### 2. Repaired Full-Rank Asymptotic Limit (Appendix D, L1700–1703) -/

section FullRankLimit

private lemma continuous_det_smul_one_add {s : ℕ} (M : Matrix (Fin s) (Fin s) ℂ) :
    Continuous fun w : ℂ ↦ (w • (1 : Matrix (Fin s) (Fin s) ℂ) + M).det := by
  classical
  have heq : (fun w : ℂ ↦ (w • (1 : Matrix (Fin s) (Fin s) ℂ) + M).det) =
      fun w : ℂ ↦ ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin s, (w * (1 : Matrix (Fin s) (Fin s) ℂ) (σ i) i + M (σ i) i) := by
    ext w; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [heq]; fun_prop

private lemma tendsto_stabilityFunction_imag_atTop_of_det_ne_zero {s : ℕ} (T : ButcherTableau s)
    (hA : T.matrix.det ≠ 0) :
    Filter.Tendsto (fun h : ℝ ↦ T.stabilityFunction (Complex.I * h)) Filter.atTop
      (𝓝 ((((-1 : ℝ) ^ s * (T.symmAdjoint.matrix.det / T.matrix.det) : ℝ) : ℂ))) := by
  let invZ : ℝ → ℂ := fun h ↦ (Complex.I * (h : ℂ))⁻¹
  have hinv_re : Filter.Tendsto (fun h : ℝ ↦ h⁻¹) Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinvZ : Filter.Tendsto invZ Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : ℂ)) Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_re
    have heq : invZ = fun h : ℝ ↦ Complex.I⁻¹ * ((h⁻¹ : ℝ) : ℂ) := by
      ext h; simp [invZ, mul_inv_rev, mul_comm]
    rw [heq]; simpa using h1.const_mul Complex.I⁻¹
  have hnum_lim : Filter.Tendsto
      (fun h : ℝ ↦ (invZ h • (1 : Matrix (Fin s) (Fin s) ℂ) + T.symmAdjoint.complexMatrix).det)
      Filter.atTop (𝓝 (T.symmAdjoint.matrix.det : ℂ)) := by
    have h0 : ((0 : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) + T.symmAdjoint.complexMatrix).det =
        (T.symmAdjoint.matrix.det : ℂ) := by
      have hAd : T.symmAdjoint.complexMatrix = T.symmAdjoint.matrix.map (algebraMap ℝ ℂ) := by
        ext; simp [complexMatrix_apply]
      rw [zero_smul, zero_add, hAd, map_ofReal_det]
    rw [← h0]
    exact (continuous_det_smul_one_add T.symmAdjoint.complexMatrix).continuousAt.tendsto.comp hinvZ
  have hden_lim : Filter.Tendsto
      (fun h : ℝ ↦ (invZ h • (1 : Matrix (Fin s) (Fin s) ℂ) + (-T.complexMatrix)).det)
      Filter.atTop (𝓝 (((-1 : ℝ) ^ s * T.matrix.det : ℝ) : ℂ)) := by
    have h0 : ((0 : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) + (-T.complexMatrix)).det =
        (((-1 : ℝ) ^ s * T.matrix.det : ℝ) : ℂ) := by
      have hAc : T.complexMatrix = T.matrix.map (algebraMap ℝ ℂ) := by
        ext; simp [complexMatrix_apply]
      rw [zero_smul, zero_add, Matrix.det_neg, Fintype.card_fin, hAc, map_ofReal_det]
      push_cast; rfl
    rw [← h0]
    exact (continuous_det_smul_one_add (-T.complexMatrix)).continuousAt.tendsto.comp hinvZ
  have hdenR : (-1 : ℝ) ^ s * T.matrix.det ≠ 0 := mul_ne_zero (pow_ne_zero s (by norm_num)) hA
  have hden_ne0 : (((-1 : ℝ) ^ s * T.matrix.det : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenR
  have hquot := hnum_lim.div hden_lim hden_ne0
  have htarget : (T.symmAdjoint.matrix.det : ℂ) / (((-1 : ℝ) ^ s * T.matrix.det : ℝ) : ℂ) =
      ((((-1 : ℝ) ^ s * (T.symmAdjoint.matrix.det / T.matrix.det) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_div]; congr 1; rw [div_eq_iff hdenR]
    have hpm : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
    calc T.symmAdjoint.matrix.det
        = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ s) * ((T.symmAdjoint.matrix.det / T.matrix.det) *
            T.matrix.det) := by rw [hpm, one_mul, div_mul_cancel₀ _ hA]
      _ = (-1 : ℝ) ^ s * (T.symmAdjoint.matrix.det / T.matrix.det) *
            ((-1 : ℝ) ^ s * T.matrix.det) := by ring
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hden_lim.eventually_ne hden_ne0]
    with h hh1 hden_h
  dsimp only [Pi.div_apply]
  have hz_ne : Complex.I * (h : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
  have hpencil : T.stabilityPencil (Complex.I * h) =
      (Complex.I * (h : ℂ)) • (invZ h • (1 : Matrix (Fin s) (Fin s) ℂ) + (-T.complexMatrix)) := by
    rw [T.stabilityPencil_def, smul_add, smul_smul, mul_inv_cancel₀ hz_ne, one_smul, smul_neg,
      sub_eq_add_neg]
  have hnum_eq : 1 + (Complex.I * (h : ℂ)) • T.symmAdjoint.complexMatrix =
      (Complex.I * (h : ℂ)) •
        (invZ h • (1 : Matrix (Fin s) (Fin s) ℂ) + T.symmAdjoint.complexMatrix) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  have hpencil_det : (T.stabilityPencil (Complex.I * h)).det ≠ 0 := by
    rw [hpencil, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero s hz_ne) hden_h
  rw [T.stabilityFunction_eq_det_symmAdjoint_div hpencil_det, hpencil, hnum_eq, Matrix.det_smul,
    Matrix.det_smul, Fintype.card_fin, mul_div_mul_left _ _ (pow_ne_zero s hz_ne)]

/-- **Repaired Full-Rank Trace Limit** (`main.tex` L1700–1703 repaired): if both `A` and `A†` are
nonsingular, `decoupledTrace T h → (-1)^s * (det A / det A† + det A† / det A)` as `h → +∞`. -/
theorem tendsto_decoupledTrace_atTop_of_det_ne_zero {s : ℕ} (T : ButcherTableau s)
    (hA : T.matrix.det ≠ 0) (hAd : T.symmAdjoint.matrix.det ≠ 0) :
    Filter.Tendsto (decoupledTrace T) Filter.atTop
      (𝓝 ((-1 : ℝ) ^ s *
        (T.matrix.det / T.symmAdjoint.matrix.det + T.symmAdjoint.matrix.det / T.matrix.det))) := by
  have h1 := tendsto_stabilityFunction_imag_atTop_of_det_ne_zero T hA
  have h2 := tendsto_stabilityFunction_imag_atTop_of_det_ne_zero T.symmAdjoint hAd
  rw [symmAdjoint_symmAdjoint] at h2
  refine ((Complex.continuous_re.continuousAt.tendsto.comp (h1.add h2)).congr'
    (Filter.Eventually.of_forall fun _ ↦ rfl)).trans (le_of_eq ?_)
  congr 1; simp only [Complex.add_re, Complex.ofReal_re]; ring

/-- Erratum #4 full-rank counterexample: for `innerThetaTableau (1 / 3)`, `det A = 1 / 3` and
`det A† = 2 / 3` are both nonzero, yet `decoupledTrace` converges to `-5 / 2 ≠ -2`. -/
theorem innerThetaTableau_one_third_limit_ne_neg_two :
    (innerThetaTableau (1 / 3)).matrix.det = 1 / 3 ∧
      (innerThetaTableau (1 / 3)).symmAdjoint.matrix.det = 2 / 3 ∧
      Filter.Tendsto (decoupledTrace (innerThetaTableau (1 / 3))) Filter.atTop (𝓝 (-5 / 2)) ∧
      ¬ Filter.Tendsto (decoupledTrace (innerThetaTableau (1 / 3))) Filter.atTop (𝓝 (-2)) := by
  have hdA : (innerThetaTableau (1 / 3)).matrix.det = 1 / 3 := by rw [Matrix.det_unique]; simp
  have hdAd : (innerThetaTableau (1 / 3)).symmAdjoint.matrix.det = 2 / 3 := by
    rw [Matrix.det_unique]; simp; norm_num
  have hlim := tendsto_decoupledTrace_atTop_of_det_ne_zero (innerThetaTableau (1 / 3))
    (by rw [hdA]; norm_num) (by rw [hdAd]; norm_num)
  rw [show (-1 : ℝ) ^ 1 * ((innerThetaTableau (1 / 3)).matrix.det /
      (innerThetaTableau (1 / 3)).symmAdjoint.matrix.det +
      (innerThetaTableau (1 / 3)).symmAdjoint.matrix.det /
      (innerThetaTableau (1 / 3)).matrix.det) = -5 / 2 by rw [hdA, hdAd]; norm_num] at hlim
  exact ⟨hdA, hdAd, hlim, fun hneg2 ↦ by
    have heq := tendsto_nhds_unique hlim hneg2; norm_num at heq⟩

end FullRankLimit

/-! ### 3. Constructive 2-Stage Arbitrary Trace Limit (Appendix D, L1707) -/

private lemma tendsto_inv_sq_atTop_zero :
    Filter.Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun h : ℝ ↦ h⁻¹) Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa [inv_pow] using h1.pow 2

private lemma tendsto_one_add_mul_sq_div {a b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun h : ℝ ↦ (1 + a * h ^ 2) / (1 + b * h ^ 2)) Filter.atTop (𝓝 (a / b)) := by
  have hq := (tendsto_inv_sq_atTop_zero.add_const a).div
    (tendsto_inv_sq_atTop_zero.add_const b) (by linarith : (0 : ℝ) + b ≠ 0)
  rw [zero_add, zero_add] at hq
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with h hh1
  dsimp only [Pi.div_apply]
  have hh2 : h ^ 2 ≠ 0 := by positivity
  have hd : 1 + b * h ^ 2 ≠ 0 := by positivity
  have hd' : (h ^ 2)⁻¹ + b ≠ 0 := by positivity
  rw [div_eq_div_iff hd' hd]
  linear_combination (b - a) * inv_mul_cancel₀ hh2

private lemma tendsto_one_add_mul_sq_div_sq (a : ℝ) {d : ℝ} (e : ℝ) (hd : d ≠ 0) :
    Filter.Tendsto (fun h : ℝ ↦ (1 + a * h ^ 2) / ((1 + d * h ^ 2) ^ 2 + e * h ^ 2))
      Filter.atTop (𝓝 0) := by
  have hnum := (tendsto_inv_sq_atTop_zero.pow 2).add (tendsto_inv_sq_atTop_zero.const_mul a)
  have hden := ((tendsto_inv_sq_atTop_zero.add_const d).pow 2).add
    (tendsto_inv_sq_atTop_zero.const_mul e)
  have hq := hnum.div hden (by simp [hd])
  rw [show ((0 : ℝ) ^ 2 + a * 0) / ((0 + d) ^ 2 + e * 0) = 0 by simp] at hq
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with h hh1
  dsimp only [Pi.div_apply]
  have hh2 : h ^ 2 ≠ 0 := by positivity
  have hu2 : (h ^ 2)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hh2)
  have hn_eq : (h ^ 2)⁻¹ ^ 2 + a * (h ^ 2)⁻¹ = (h ^ 2)⁻¹ ^ 2 * (1 + a * h ^ 2) := by
    linear_combination -a * (h ^ 2)⁻¹ * inv_mul_cancel₀ hh2
  have hd_eq : ((h ^ 2)⁻¹ + d) ^ 2 + e * (h ^ 2)⁻¹ =
      (h ^ 2)⁻¹ ^ 2 * ((1 + d * h ^ 2) ^ 2 + e * h ^ 2) := by
    linear_combination -(2 * d * (h ^ 2)⁻¹ + d ^ 2 * ((h ^ 2)⁻¹ * h ^ 2 + 1) + e * (h ^ 2)⁻¹) *
      inv_mul_cancel₀ hh2
  rw [hn_eq, hd_eq, mul_div_mul_left _ _ hu2]

section ArbitraryTwoStageLimit

private def arbLimitTableau (a β : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 0, 0 => a | _, _ => 0
  weights i := match i.1 with | 0 => 1 - β | _ => β
  nodes i := match i.1 with | 0 => a | _ => 0

private lemma arbLimitTableau_props {a β : ℝ} (ha2 : a ^ 2 = 1) :
    let T := arbLimitTableau a β
    T.IsNodeConsistent ∧ T.IsOrderOne ∧
      (∀ h : ℝ, (T.stabilityPencil (Complex.I * h)).det = 1 - ((a * h : ℝ) : ℂ) * Complex.I) ∧
      (∀ h : ℝ, (T.symmAdjoint.stabilityPencil (Complex.I * h)).det =
        ((1 + a * β * h ^ 2 : ℝ) : ℂ) - (((1 - a) * h : ℝ) : ℂ) * Complex.I) ∧
      (∀ h : ℝ, (1 - h ^ 2 • (T.matrix * T.symmAdjoint.matrix)).det =
        1 + (1 - a + a * β) * h ^ 2) ∧
      (∀ h : ℝ, (1 + h ^ 2 • T.matrix ^ 2).det = 1 + h ^ 2) ∧
      (∀ h : ℝ, (1 + h ^ 2 • T.symmAdjoint.matrix ^ 2).det =
        (1 + a * β * h ^ 2) ^ 2 + (1 - a) ^ 2 * h ^ 2) := by
  intro T
  have hnc : T.IsNodeConsistent := by
    rw [isNodeConsistent_iff]; intro i; fin_cases i <;> simp [T, arbLimitTableau, Fin.sum_univ_two]
  have ho1 : T.IsOrderOne := by
    rw [isOrderOne_iff]; simp [T, arbLimitTableau, Fin.sum_univ_two]
  have hp1 : ∀ h : ℝ, (T.stabilityPencil (Complex.I * h)).det =
      1 - ((a * h : ℝ) : ℂ) * Complex.I := fun h ↦ by
    rw [Matrix.det_fin_two]; simp [T, arbLimitTableau, stabilityPencil_apply]; ring
  have hp2 : ∀ h : ℝ, (T.symmAdjoint.stabilityPencil (Complex.I * h)).det =
      ((1 + a * β * h ^ 2 : ℝ) : ℂ) - (((1 - a) * h : ℝ) : ℂ) * Complex.I := fun h ↦ by
    rw [Matrix.det_fin_two]; simp [T, arbLimitTableau, stabilityPencil_apply,
      symmAdjoint_matrix_apply]; ring_nf; rw [Complex.I_sq]; ring
  refine ⟨hnc, ho1, hp1, hp2, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Matrix.det_fin_two]
    simp [T, arbLimitTableau, symmAdjoint_matrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h ^ 2 * ha2
  · rw [Matrix.det_fin_two]
    simp [T, arbLimitTableau, sq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination h ^ 2 * ha2
  · rw [← normSq_stabilityPencil_eq_det_one_add_sq T.symmAdjoint h, hp2 h]
    simp [sq, Complex.normSq_apply]; ring

/-- **Constructive 2-Stage Arbitrary Trace Limit** (`main.tex` L1707): for every `c : ℝ`, there
exists a node-consistent, order-1, 2-stage Butcher tableau `T` with nonsingular stability pencils
at `i h` for all `h : ℝ` such that `decoupledTrace T h → c` as `h → +∞`. -/
theorem exists_twoStage_tendsto_decoupledTrace (c : ℝ) :
    ∃ T : ButcherTableau 2,
      T.IsNodeConsistent ∧ T.IsOrderOne ∧
        (∀ h : ℝ, (T.stabilityPencil (Complex.I * h)).det ≠ 0 ∧
          (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0) ∧
        Filter.Tendsto (decoupledTrace T) Filter.atTop (𝓝 c) := by
  by_cases hc : c = 2
  · subst hc
    obtain ⟨hnc, ho1, hp1, hp2, hd1, hd2, hd4⟩ :=
      arbLimitTableau_props (a := 1) (β := 2) (by norm_num)
    let T := arbLimitTableau 1 2
    have hne : ∀ h : ℝ, (T.stabilityPencil (Complex.I * h)).det ≠ 0 ∧
        (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0 := fun h ↦
      ⟨fun h0 ↦ by rw [hp1] at h0; have hr := congrArg Complex.re h0; simp at hr,
        fun h0 ↦ by
          rw [hp2] at h0; have hr := congrArg Complex.re h0; simp [sq] at hr
          nlinarith [mul_self_nonneg h]⟩
    refine ⟨T, hnc, ho1, hne, ?_⟩
    have htr : decoupledTrace T = fun h : ℝ ↦
        (1 + 2 * h ^ 2) / (1 + 1 * h ^ 2) + (1 + 0 * h ^ 2) / (1 + 2 * h ^ 2) := by
      ext h; rw [decoupledTrace_eq_sum_det_div T (hne h).1 (hne h).2,
        det_one_sub_smul_symmAdjoint_mul_comm, hd1, hd2, hd4]
      have hpos : 1 + 2 * h ^ 2 ≠ 0 := by positivity
      have hex : (1 + (1 - 1 + 1 * 2) * h ^ 2) / (1 + h ^ 2) +
          (1 + (1 - 1 + 1 * 2) * h ^ 2) / ((1 + 1 * 2 * h ^ 2) ^ 2 + (1 - 1) ^ 2 * h ^ 2) =
          (1 + 2 * h ^ 2) / (1 + 1 * h ^ 2) + (1 + 0 * h ^ 2) / (1 + 2 * h ^ 2) := by
        field_simp [hpos]; ring
      exact hex
    rw [htr]
    simpa using (tendsto_one_add_mul_sq_div (a := 2) (b := 1) zero_lt_one).add
      (tendsto_one_add_mul_sq_div (a := 0) (b := 2) zero_lt_two)
  · let β : ℝ := 2 - c
    have hβ : -β ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hc))
    obtain ⟨hnc, ho1, hp1, hp2, hd1, hd2, hd4⟩ :=
      arbLimitTableau_props (a := -1) (β := β) (by norm_num)
    let T := arbLimitTableau (-1) β
    have hne : ∀ h : ℝ, (T.stabilityPencil (Complex.I * h)).det ≠ 0 ∧
        (T.symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0 := fun h ↦ by
      refine ⟨fun h0 ↦ by rw [hp1] at h0; have hr := congrArg Complex.re h0; simp at hr,
        fun h0 ↦ ?_⟩
      rw [hp2] at h0
      rcases eq_or_ne h 0 with rfl | hh0
      · have hr := congrArg Complex.re h0; simp at hr
      · have hi := congrArg Complex.im h0; simp [sq] at hi; exact hh0 (by linarith)
    refine ⟨T, hnc, ho1, hne, ?_⟩
    have htr : decoupledTrace T = fun h : ℝ ↦
        (1 + c * h ^ 2) / (1 + 1 * h ^ 2) +
          (1 + c * h ^ 2) / ((1 + (-β) * h ^ 2) ^ 2 + 4 * h ^ 2) := by
      ext h; rw [decoupledTrace_eq_sum_det_div T (hne h).1 (hne h).2,
        det_one_sub_smul_symmAdjoint_mul_comm, hd1, hd2, hd4]
      dsimp only [β]; ring
    rw [htr]
    simpa using (tendsto_one_add_mul_sq_div (a := c) (b := 1) zero_lt_one).add
      (tendsto_one_add_mul_sq_div_sq c 4 hβ)

end ArbitraryTwoStageLimit

/-! ### 4. SDIRK2 (`dirk2Tableau`) Decoupled Trace and Coupled PRK Unboundedness -/

section SDIRK2Analysis

private def sdirk2Family (ν : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => ν | 1, 0 => 1 - ν | 1, 1 => ν | _, _ => 0
  weights i := match i.1 with | 0 => 1 - ν | _ => ν
  nodes i := match i.1 with | 0 => ν | _ => 1

private lemma sdirk2Family_decoupledTrace (ν h : ℝ) :
    decoupledTrace (sdirk2Family ν) h =
      (1 + (3 * ν ^ 2 - 2 * ν) * h ^ 2) *
        (1 / (1 + ν ^ 2 * h ^ 2) ^ 2 + 1 / (1 + (1 - 2 * ν) ^ 2 * h ^ 2)) := by
  have hp1 : ((sdirk2Family ν).stabilityPencil (Complex.I * h)).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have heq : ((sdirk2Family ν).stabilityPencil (Complex.I * h)) 0 0 *
        ((sdirk2Family ν).stabilityPencil (Complex.I * h)) 1 1 -
        ((sdirk2Family ν).stabilityPencil (Complex.I * h)) 0 1 *
        ((sdirk2Family ν).stabilityPencil (Complex.I * h)) 1 0 =
        (1 - (ν : ℂ) * (Complex.I * h)) ^ 2 := by
      simp [sdirk2Family, stabilityPencil_apply]; ring
    rw [heq]; apply pow_ne_zero 2; intro h0; have hr := congrArg Complex.re h0; simp at hr
  have hp2 : ((sdirk2Family ν).symmAdjoint.stabilityPencil (Complex.I * h)).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have heq : ((sdirk2Family ν).symmAdjoint.stabilityPencil (Complex.I * h)) 0 0 *
        ((sdirk2Family ν).symmAdjoint.stabilityPencil (Complex.I * h)) 1 1 -
        ((sdirk2Family ν).symmAdjoint.stabilityPencil (Complex.I * h)) 0 1 *
        ((sdirk2Family ν).symmAdjoint.stabilityPencil (Complex.I * h)) 1 0 =
        1 - ((1 - 2 * ν : ℝ) : ℂ) * (Complex.I * h) := by
      simp [sdirk2Family, stabilityPencil_apply, symmAdjoint_matrix_apply]; ring
    rw [heq]; intro h0; have hr := congrArg Complex.re h0; simp at hr
  rw [decoupledTrace_eq_sum_det_div (sdirk2Family ν) hp1 hp2,
    det_one_sub_smul_symmAdjoint_mul_comm]
  have hd1 : (1 - h ^ 2 • ((sdirk2Family ν).matrix * (sdirk2Family ν).symmAdjoint.matrix)).det =
      1 + (3 * ν ^ 2 - 2 * ν) * h ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [sdirk2Family, symmAdjoint_matrix_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hd2 : (1 + h ^ 2 • (sdirk2Family ν).matrix ^ 2).det = (1 + ν ^ 2 * h ^ 2) ^ 2 := by
    rw [Matrix.det_fin_two]; simp [sdirk2Family, sq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hd4 : (1 + h ^ 2 • (sdirk2Family ν).symmAdjoint.matrix ^ 2).det =
      1 + (1 - 2 * ν) ^ 2 * h ^ 2 := by
    rw [Matrix.det_fin_two]
    simp [sdirk2Family, symmAdjoint_matrix_apply, sq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hd1, hd2, hd4]; ring

/-- Closed-form rational formula for `decoupledTrace dirk2Tableau h`
(`main.tex` L720–722, L1708). -/
theorem dirk2Tableau_decoupledTrace (h : ℝ) :
    decoupledTrace dirk2Tableau h =
      (1 + (3 * dirk2Nu ^ 2 - 2 * dirk2Nu) * h ^ 2) *
        (1 / (1 + dirk2Nu ^ 2 * h ^ 2) ^ 2 + 1 / (1 + (1 - 2 * dirk2Nu) ^ 2 * h ^ 2)) :=
  sdirk2Family_decoupledTrace dirk2Nu h

/-- Asymptotic limit `decoupledTrace dirk2Tableau h → -√2 - 1 / 2` as `h → +∞` (L1708). -/
theorem tendsto_decoupledTrace_dirk2Tableau :
    Filter.Tendsto (decoupledTrace dirk2Tableau) Filter.atTop (𝓝 (-Real.sqrt 2 - 1 / 2)) := by
  have hnu2 : dirk2Nu ^ 2 ≠ 0 := pow_ne_zero 2 dirk2Nu_ne_zero
  have h12_ne : 1 - 2 * dirk2Nu ≠ 0 := by linarith [dirk2Nu_lt_one_third]
  let c : ℝ := 3 * dirk2Nu ^ 2 - 2 * dirk2Nu
  have hl1 := tendsto_one_add_mul_sq_div_sq c 0 hnu2
  have hl2 := tendsto_one_add_mul_sq_div (a := c) (sq_pos_of_ne_zero h12_ne)
  have hval : c / (1 - 2 * dirk2Nu) ^ 2 = -Real.sqrt 2 - 1 / 2 := by
    rw [div_eq_iff (pow_ne_zero 2 h12_ne)]; dsimp only [c]; rw [dirk2Nu_def]
    linear_combination (Real.sqrt 2 - 3 / 4) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← hval, ← zero_add (c / (1 - 2 * dirk2Nu) ^ 2)]
  refine (hl1.add hl2).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [dirk2Tableau_decoupledTrace]; dsimp only [c, Pi.add_apply]; ring

/-- The asymptotic SDIRK2 trace limit `-√2 - 1 / 2` lies strictly inside `(-2, 2)`. -/
theorem abs_limit_decoupledTrace_dirk2Tableau_lt_two : |-Real.sqrt 2 - 1 / 2| < 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [abs_lt]; constructor <;> linarith

/-- Eventual stability `|decoupledTrace dirk2Tableau h| ≤ 2` outside a bounded interval (L722). -/
theorem eventually_abs_decoupledTrace_dirk2Tableau_le_two :
    ∀ᶠ h : ℝ in Filter.atTop, |decoupledTrace dirk2Tableau h| ≤ 2 :=
  ((continuous_abs.continuousAt.tendsto.comp tendsto_decoupledTrace_dirk2Tableau).eventually
    (gt_mem_nhds abs_limit_decoupledTrace_dirk2Tableau_lt_two)).mono fun _ hh ↦ hh.le

/-- Finite-step instability witness `decoupledTrace dirk2Tableau (√44) < -2` (L1709). -/
theorem decoupledTrace_dirk2Tableau_sqrt_44_lt_neg_two :
    decoupledTrace dirk2Tableau (Real.sqrt 44) < -2 := by
  rw [dirk2Tableau_decoupledTrace, Real.sq_sqrt (by norm_num)]
  set s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lt1 : 44 * s < 67 := by
    nlinarith [Real.sqrt_nonneg 2, show (44 * s) ^ 2 < 67 ^ 2 by rw [mul_pow, hs2]; norm_num]
  have hs_lt2 : 88 * s < 133 := by
    nlinarith [Real.sqrt_nonneg 2, show (88 * s) ^ 2 < 133 ^ 2 by rw [mul_pow, hs2]; norm_num]
  have hN : 1 + (3 * dirk2Nu ^ 2 - 2 * dirk2Nu) * 44 = 111 - 88 * s := by
    rw [dirk2Nu_def]
    change 1 + (3 * (1 - s / 2) ^ 2 - 2 * (1 - s / 2)) * 44 = _
    linear_combination 33 * hs2
  have hlin : 1 + dirk2Nu ^ 2 * 44 = 67 - 44 * s := by
    rw [dirk2Nu_def]; change 1 + (1 - s / 2) ^ 2 * 44 = _; linear_combination 11 * hs2
  have hD1 : (1 + dirk2Nu ^ 2 * 44) ^ 2 = 8361 - 5896 * s := by
    rw [hlin]; linear_combination 1936 * hs2
  have hD2 : 1 + (1 - 2 * dirk2Nu) ^ 2 * 44 = 133 - 88 * s := by
    rw [dirk2Nu_def]; change 1 + (1 - 2 * (1 - s / 2)) ^ 2 * 44 = _; linear_combination 44 * hs2
  have hD1_pos : 0 < 8361 - 5896 * s := by rw [← hD1]; exact sq_pos_of_pos (by linarith)
  have hD2_pos : 0 < 133 - 88 * s := by linarith
  rw [hN, hD1, hD2, div_add_div _ _ hD1_pos.ne' hD2_pos.ne', ← mul_div_assoc,
    div_lt_iff₀ (mul_pos hD1_pos hD2_pos)]
  have hexp : (111 - 88 * s) * (1 * (133 - 88 * s) + (8361 - 5896 * s) * 1) +
      2 * ((8361 - 5896 * s) * (133 - 88 * s)) = 6295436 - 4451568 * s := by
    linear_combination 1564288 * hs2
  have hneg : 6295436 - 4451568 * s < 0 := by
    nlinarith [Real.sqrt_nonneg 2,
      show (6295436 : ℝ) ^ 2 < (4451568 * s) ^ 2 by rw [mul_pow, hs2]; norm_num]
  linarith

/-- Coupled partitioned Runge–Kutta scheme `⟨dirk2Tableau, dirk2Tableau.symmAdjoint⟩` (L723). -/
def dirk2CoupledPRK : PartitionedButcherTableau 2 where
  pos := dirk2Tableau
  mom := dirk2Tableau.symmAdjoint

lemma dirk2CoupledPRK_def : dirk2CoupledPRK = ⟨dirk2Tableau, dirk2Tableau.symmAdjoint⟩ := by rfl
@[simp, grind =] lemma dirk2CoupledPRK_pos : dirk2CoupledPRK.pos = dirk2Tableau := by rfl
@[simp, grind =] lemma dirk2CoupledPRK_mom :
    dirk2CoupledPRK.mom = dirk2Tableau.symmAdjoint := by rfl

/-- Closed-form harmonic-oscillator trace of `dirk2CoupledPRK` at step size `h`. -/
def dirk2CoupledPRKHarmonicTrace (h : ℝ) : ℝ :=
  (1 - (1 - 2 * dirk2Nu) ^ 2 * h ^ 2 + (1 - dirk2Nu ^ 2 * h ^ 2) ^ 2) /
    (1 + (2 * dirk2Nu - 3 * dirk2Nu ^ 2) * h ^ 2)

lemma dirk2CoupledPRKHarmonicTrace_def (h : ℝ) :
    dirk2CoupledPRKHarmonicTrace h =
      (1 - (1 - 2 * dirk2Nu) ^ 2 * h ^ 2 + (1 - dirk2Nu ^ 2 * h ^ 2) ^ 2) /
        (1 + (2 * dirk2Nu - 3 * dirk2Nu ^ 2) * h ^ 2) := by rfl

private lemma two_mul_dirk2Nu_sub_three_sq_pos : 0 < 2 * dirk2Nu - 3 * dirk2Nu ^ 2 := by
  have heq : 2 * dirk2Nu - 3 * dirk2Nu ^ 2 = 2 * Real.sqrt 2 - 5 / 2 := by
    rw [dirk2Nu_def]; linear_combination -(3 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2,
    show (5 / 2 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]

/-- Unique stage solvability of `dirk2CoupledPRK` on `harmonicVecField` at `(1, 0)` and `(0, 1)` for
all `h : ℝ`, with linear update trace equal to `dirk2CoupledPRKHarmonicTrace h`. -/
theorem dirk2CoupledPRK_harmonic_trace (h : ℝ) :
    (∃! Y₁ : Fin 2 → ℝ × ℝ, dirk2CoupledPRK.IsStageSolution harmonicVecField h (1, 0) Y₁) ∧
      (∃! Y₂ : Fin 2 → ℝ × ℝ, dirk2CoupledPRK.IsStageSolution harmonicVecField h (0, 1) Y₂) ∧
      ∀ Y₁ Y₂ : Fin 2 → ℝ × ℝ,
        dirk2CoupledPRK.IsStageSolution harmonicVecField h (1, 0) Y₁ →
        dirk2CoupledPRK.IsStageSolution harmonicVecField h (0, 1) Y₂ →
        (dirk2CoupledPRK.stageOut harmonicVecField h (1, 0) Y₁).1 +
          (dirk2CoupledPRK.stageOut harmonicVecField h (0, 1) Y₂).2 =
          dirk2CoupledPRKHarmonicTrace h := by
  set ν := dirk2Nu
  set δ := 2 * ν - 3 * ν ^ 2
  have hden_pos : 0 < 1 + δ * h ^ 2 := by
    have hδ : 0 < δ := two_mul_dirk2Nu_sub_three_sq_pos; positivity
  have hden_ne : 1 + δ * h ^ 2 ≠ 0 := hden_pos.ne'
  have hsol_iff : ∀ (x₀ v₀ : ℝ) (Y : Fin 2 → ℝ × ℝ),
      dirk2CoupledPRK.IsStageSolution harmonicVecField h (x₀, v₀) Y ↔
        (Y 0).2 = (v₀ * (1 - ν ^ 2 * h ^ 2) - h * (1 - ν) * x₀) / (1 + δ * h ^ 2) ∧
        (Y 1).2 = v₀ ∧ (Y 0).1 = x₀ + h * ν * (Y 0).2 ∧
        (Y 1).1 = x₀ + h * ((1 - ν) * (Y 0).2 + ν * v₀) := fun x₀ v₀ Y ↦ by
    rw [PartitionedButcherTableau.isStageSolution_iff, Fin.forall_fin_two]
    simp only [Prod.ext_iff, PartitionedButcherTableau.stageMap_fst,
      PartitionedButcherTableau.stageMap_snd, Fin.sum_univ_two, Fin.isValue, dirk2CoupledPRK_pos,
      dirk2CoupledPRK_mom, dirk2Tableau_matrix_zero_zero, dirk2Tableau_matrix_zero_one,
      dirk2Tableau_matrix_one_zero, dirk2Tableau_matrix_one_one, symmAdjoint_matrix_apply,
      dirk2Tableau_weights_zero, dirk2Tableau_weights_one, harmonicVecField_apply, smul_eq_mul,
      mul_zero, add_zero, sub_self, zero_mul]
    constructor
    · rintro ⟨⟨hx0, hv0⟩, ⟨hx1, hv1⟩⟩
      rw [hv1] at hx1
      refine ⟨?_, hv1, by dsimp only [ν]; linarith, by dsimp only [ν]; linarith⟩
      rw [eq_div_iff hden_ne]; rw [hx0, hx1] at hv0; dsimp only [δ, ν] at hv0 ⊢; linarith
    · rintro ⟨hv0_eq, hv1_eq, hx0_eq, hx1_eq⟩
      have hv0_lin := (eq_div_iff hden_ne).mp hv0_eq
      refine ⟨⟨by dsimp only [ν] at hx0_eq ⊢; linarith, ?_⟩,
        ⟨by rw [hv1_eq]; dsimp only [ν] at hx1_eq ⊢; linarith, hv1_eq⟩⟩
      rw [hx0_eq, hx1_eq]; dsimp only [δ, ν] at hv0_lin ⊢; linarith
  let mkY (x₀ v₀ : ℝ) : Fin 2 → ℝ × ℝ :=
    let v0Stage := (v₀ * (1 - ν ^ 2 * h ^ 2) - h * (1 - ν) * x₀) / (1 + δ * h ^ 2)
    ![(x₀ + h * ν * v0Stage, v0Stage), (x₀ + h * ((1 - ν) * v0Stage + ν * v₀), v₀)]
  have hmk_sol : ∀ x₀ v₀ : ℝ,
      dirk2CoupledPRK.IsStageSolution harmonicVecField h (x₀, v₀) (mkY x₀ v₀) :=
    fun x₀ v₀ ↦ (hsol_iff x₀ v₀ _).mpr (by simp [mkY])
  have hmk_uniq : ∀ (x₀ v₀ : ℝ) (Y : Fin 2 → ℝ × ℝ),
      dirk2CoupledPRK.IsStageSolution harmonicVecField h (x₀, v₀) Y → Y = mkY x₀ v₀ :=
    fun x₀ v₀ Y hY ↦ by
      obtain ⟨hv0, hv1, hx0, hx1⟩ := (hsol_iff x₀ v₀ Y).mp hY
      ext i <;> fin_cases i <;> simp [mkY, hx0, hv0, hx1, hv1]
  refine ⟨⟨mkY 1 0, hmk_sol 1 0, hmk_uniq 1 0⟩, ⟨mkY 0 1, hmk_sol 0 1, hmk_uniq 0 1⟩,
    fun Y₁ Y₂ hY₁ hY₂ ↦ ?_⟩
  rw [hmk_uniq 1 0 Y₁ hY₁, hmk_uniq 0 1 Y₂ hY₂, dirk2CoupledPRKHarmonicTrace_def]
  simp only [PartitionedButcherTableau.stageOut_fst, PartitionedButcherTableau.stageOut_snd,
    Fin.sum_univ_two, Fin.isValue, dirk2CoupledPRK_pos, dirk2CoupledPRK_mom,
    dirk2Tableau_weights_zero, dirk2Tableau_weights_one, symmAdjoint_weights_apply,
    harmonicVecField_apply, smul_eq_mul, mkY, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (1 : ℝ) + h * ((1 - ν) * ((0 * (1 - ν ^ 2 * h ^ 2) - h * (1 - ν) * 1) / (1 + δ * h ^ 2)) +
      ν * 0) +
    (1 + h * ((1 - ν) * -(0 + h * ν *
        ((1 * (1 - ν ^ 2 * h ^ 2) - h * (1 - ν) * 0) / (1 + δ * h ^ 2))) +
      ν * -(0 + h * ((1 - ν) *
        ((1 * (1 - ν ^ 2 * h ^ 2) - h * (1 - ν) * 0) / (1 + δ * h ^ 2)) + ν * 1)))) =
    (1 - (1 - 2 * ν) ^ 2 * h ^ 2 + (1 - ν ^ 2 * h ^ 2) ^ 2) / (1 + δ * h ^ 2)
  generalize hD : 1 + δ * h ^ 2 = D at hden_ne ⊢
  field_simp [hden_ne]; rw [← hD]; dsimp only [δ]; ring

/-- Unbounded growth `dirk2CoupledPRKHarmonicTrace h → +∞` as `h → +∞` (`main.tex` L723–724). -/
theorem tendsto_dirk2CoupledPRKHarmonicTrace_atTop :
    Filter.Tendsto dirk2CoupledPRKHarmonicTrace Filter.atTop Filter.atTop := by
  set ν := dirk2Nu
  set δ := 2 * ν - 3 * ν ^ 2
  have hδ : 0 < δ := two_mul_dirk2Nu_sub_three_sq_pos
  have hν : 0 < ν := dirk2Nu_pos
  have hν4 : 0 < ν ^ 4 := pow_pos hν 4
  rw [Filter.tendsto_atTop]; intro B
  filter_upwards [Filter.eventually_ge_atTop
    (max 1 ((max B 0 * (1 + δ) + (6 * ν ^ 2 + 1)) / ν ^ 4))] with h hh
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hmul : max B 0 * (1 + δ) + (6 * ν ^ 2 + 1) ≤ h ^ 2 * ν ^ 4 :=
    (div_le_iff₀ hν4).mp (((le_max_right _ _).trans hh).trans (by nlinarith))
  have hnum_pos : 0 ≤ ν ^ 4 * h ^ 2 - (6 * ν ^ 2 + 1) := by
    have h0 : 0 ≤ max B 0 * (1 + δ) := mul_nonneg (le_max_right B 0) (by positivity)
    linarith
  have hB_le : B ≤ (ν ^ 4 * h ^ 2 - (6 * ν ^ 2 + 1)) / (1 + δ) :=
    (le_max_left B 0).trans ((le_div_iff₀ (by positivity)).mpr (by linarith))
  rw [dirk2CoupledPRKHarmonicTrace_def]
  change B ≤ (1 - (1 - 2 * ν) ^ 2 * h ^ 2 + (1 - ν ^ 2 * h ^ 2) ^ 2) / (1 + δ * h ^ 2)
  have hden_pos : 0 < 1 + δ * h ^ 2 := by positivity
  have hnum_ge : (ν ^ 4 * h ^ 2 - (6 * ν ^ 2 + 1)) * h ^ 2 ≤
      1 - (1 - 2 * ν) ^ 2 * h ^ 2 + (1 - ν ^ 2 * h ^ 2) ^ 2 := by
    have hdiff : (1 - (1 - 2 * ν) ^ 2 * h ^ 2 + (1 - ν ^ 2 * h ^ 2) ^ 2) -
        (ν ^ 4 * h ^ 2 - (6 * ν ^ 2 + 1)) * h ^ 2 = 2 + 4 * ν * h ^ 2 := by ring
    linarith [show 0 ≤ 2 + 4 * ν * h ^ 2 by positivity]
  calc B ≤ ((ν ^ 4 * h ^ 2 - (6 * ν ^ 2 + 1)) * h ^ 2) / ((1 + δ) * h ^ 2) := by
          rwa [mul_div_mul_right _ _ (by positivity)]
    _ ≤ ((ν ^ 4 * h ^ 2 - (6 * ν ^ 2 + 1)) * h ^ 2) / (1 + δ * h ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hnum_pos (by positivity)) hden_pos (by nlinarith)
    _ ≤ (1 - (1 - 2 * ν) ^ 2 * h ^ 2 + (1 - ν ^ 2 * h ^ 2) ^ 2) / (1 + δ * h ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le

end SDIRK2Analysis

/-! ### 5. 2-Stage 2nd-Order Stiffly Accurate Counterexample (Appendix D, L1712–1713) -/

section SDIRK2PosCounterexample

/-- Second root `ν = 1 + √2 / 2` of `ν² - 2ν + 1/2 = 0` (`main.tex` L1712–1713 counterexample). -/
def sdirk2PosNu : ℝ := 1 + Real.sqrt 2 / 2

lemma sdirk2PosNu_def : sdirk2PosNu = 1 + Real.sqrt 2 / 2 := by rfl

theorem sdirk2PosNu_sq : sdirk2PosNu ^ 2 - 2 * sdirk2PosNu + 1 / 2 = 0 := by
  rw [sdirk2PosNu_def]; linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem one_lt_sdirk2PosNu : 1 < sdirk2PosNu := by
  rw [sdirk2PosNu_def]; linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

theorem sdirk2PosNu_pos : 0 < sdirk2PosNu := zero_lt_one.trans one_lt_sdirk2PosNu

theorem sdirk2PosNu_ne_zero : sdirk2PosNu ≠ 0 := sdirk2PosNu_pos.ne'

/-- The 2-stage, 2nd-order, stiffly accurate, $A$- and $L$-stable SDIRK Butcher tableau with
`ν = 1 + √2 / 2`: `A = [[ν, 0], [1 - ν, ν]]`, `b = [1 - ν, ν]`, `c = [ν, 1]`. -/
def sdirk2PosTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => sdirk2PosNu | 1, 0 => 1 - sdirk2PosNu | 1, 1 => sdirk2PosNu | _, _ => 0
  weights i := match i.1 with | 0 => 1 - sdirk2PosNu | _ => sdirk2PosNu
  nodes i := match i.1 with | 0 => sdirk2PosNu | _ => 1

lemma sdirk2PosTableau_def : sdirk2PosTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => sdirk2PosNu | 1, 0 => 1 - sdirk2PosNu | 1, 1 => sdirk2PosNu | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 - sdirk2PosNu | _ => sdirk2PosNu,
      fun i ↦ match i.1 with | 0 => sdirk2PosNu | _ => 1⟩ := by rfl

@[simp, grind =] lemma sdirk2PosTableau_matrix_zero_zero :
    sdirk2PosTableau.matrix 0 0 = sdirk2PosNu := by rfl
@[simp, grind =] lemma sdirk2PosTableau_matrix_zero_one : sdirk2PosTableau.matrix 0 1 = 0 := by rfl
@[simp, grind =] lemma sdirk2PosTableau_matrix_one_zero :
    sdirk2PosTableau.matrix 1 0 = 1 - sdirk2PosNu := by rfl
@[simp, grind =] lemma sdirk2PosTableau_matrix_one_one :
    sdirk2PosTableau.matrix 1 1 = sdirk2PosNu := by rfl
@[simp, grind =] lemma sdirk2PosTableau_weights_zero :
    sdirk2PosTableau.weights 0 = 1 - sdirk2PosNu := by rfl
@[simp, grind =] lemma sdirk2PosTableau_weights_one :
    sdirk2PosTableau.weights 1 = sdirk2PosNu := by rfl
@[simp, grind =] lemma sdirk2PosTableau_nodes_zero :
    sdirk2PosTableau.nodes 0 = sdirk2PosNu := by rfl
@[simp, grind =] lemma sdirk2PosTableau_nodes_one : sdirk2PosTableau.nodes 1 = 1 := by rfl

theorem sdirk2PosTableau_isSDIRK : sdirk2PosTableau.IsSDIRK := by
  rw [isSDIRK_iff, isDiagonallyImplicit_iff]
  exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

theorem sdirk2PosTableau_isNodeConsistent : sdirk2PosTableau.IsNodeConsistent := by
  rw [isNodeConsistent_iff]; intro i; fin_cases i <;> simp [Fin.sum_univ_two]

theorem sdirk2PosTableau_isStifflyAccurate : sdirk2PosTableau.IsStifflyAccurate := by
  rw [isStifflyAccurate_iff]; intro j; fin_cases j <;> simp

theorem sdirk2PosTableau_isOrderTwo : sdirk2PosTableau.IsOrderTwo := by
  rw [isOrderTwo_iff, isOrderOne_iff]
  simp only [Fin.sum_univ_two, sdirk2PosTableau_weights_zero, sdirk2PosTableau_weights_one,
    sdirk2PosTableau_nodes_zero, sdirk2PosTableau_nodes_one]
  exact ⟨by ring, by linear_combination -sdirk2PosNu_sq⟩

private lemma det_sdirk2PosTableau_stabilityPencil (z : ℂ) :
    (sdirk2PosTableau.stabilityPencil z).det = (1 - (sdirk2PosNu : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    sdirk2PosTableau_matrix_zero_zero, sdirk2PosTableau_matrix_zero_one,
    sdirk2PosTableau_matrix_one_zero, sdirk2PosTableau_matrix_one_one]
  norm_num; ring

private lemma sdirk2PosTableau_stabilityFunction {z : ℂ} (hz : 1 - (sdirk2PosNu : ℂ) * z ≠ 0) :
    sdirk2PosTableau.stabilityFunction z =
      (1 + (1 - 2 * (sdirk2PosNu : ℂ)) * z) / (1 - (sdirk2PosNu : ℂ) * z) ^ 2 := by
  have hdet_ne : (sdirk2PosTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_sdirk2PosTableau_stabilityPencil]; exact pow_ne_zero 2 hz
  rw [sdirk2PosTableau.stabilityFunction_eq_det_div hdet_ne, det_sdirk2PosTableau_stabilityPencil]
  congr 1; rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, stabilityPencil_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, complexWeights_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue,
    sdirk2PosTableau_matrix_zero_zero, sdirk2PosTableau_matrix_zero_one,
    sdirk2PosTableau_matrix_one_zero, sdirk2PosTableau_matrix_one_one,
    sdirk2PosTableau_weights_zero, sdirk2PosTableau_weights_one]
  push_cast; ring

theorem sdirk2PosTableau_isAStable : sdirk2PosTableau.IsAStable := by
  rw [isAStable_iff]; intro z hz
  have hre : 0 < (1 - (sdirk2PosNu : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [sdirk2PosNu_pos]
  have hlin_ne : 1 - (sdirk2PosNu : ℂ) * z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  refine ⟨by rw [det_sdirk2PosTableau_stabilityPencil]; exact pow_ne_zero 2 hlin_ne, ?_⟩
  rw [sdirk2PosTableau_stabilityFunction hlin_ne, norm_div, norm_pow]
  have hden_pos : 0 < ‖1 - (sdirk2PosNu : ℂ) * z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hlin_ne) 2
  rw [div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) (by positivity), ← pow_mul]
  have hdiff : ‖1 - (sdirk2PosNu : ℂ) * z‖ ^ (2 * 2) - ‖1 + (1 - 2 * (sdirk2PosNu : ℂ)) * z‖ ^ 2 =
      sdirk2PosNu ^ 4 * z.im ^ 4 +
        2 * sdirk2PosNu ^ 2 * (-2 * sdirk2PosNu * z.re + sdirk2PosNu ^ 2 * z.re ^ 2) * z.im ^ 2 +
        (sdirk2PosNu ^ 2 * z.re ^ 2 - z.re) *
          (2 + (1 - 4 * sdirk2PosNu) * z.re + sdirk2PosNu ^ 2 * z.re ^ 2) := by
    rw [pow_mul, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination -2 * z.im ^ 2 * sdirk2PosNu_sq
  have h14 : 1 - 4 * sdirk2PosNu < 0 := by linarith [one_lt_sdirk2PosNu]
  have ht2 : 0 ≤ 2 * sdirk2PosNu ^ 2 *
      (-2 * sdirk2PosNu * z.re + sdirk2PosNu ^ 2 * z.re ^ 2) * z.im ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by nlinarith [sdirk2PosNu_pos])) (sq_nonneg _)
  have ht3 : 0 ≤ (sdirk2PosNu ^ 2 * z.re ^ 2 - z.re) *
      (2 + (1 - 4 * sdirk2PosNu) * z.re + sdirk2PosNu ^ 2 * z.re ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  linarith [show 0 ≤ sdirk2PosNu ^ 4 * z.im ^ 4 by positivity]

theorem sdirk2PosTableau_isLStable : sdirk2PosTableau.IsLStable := by
  refine ⟨sdirk2PosTableau_isAStable, sdirk2PosTableau.tendsto_stabilityFunction_cobounded_zero ?_
    ⟨1, fun j ↦ sdirk2PosTableau_isStifflyAccurate j⟩⟩
  rw [Matrix.det_fin_two]
  simp only [sdirk2PosTableau_matrix_zero_zero, sdirk2PosTableau_matrix_zero_one,
    sdirk2PosTableau_matrix_one_zero, sdirk2PosTableau_matrix_one_one, zero_mul, sub_zero]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero sdirk2PosNu_ne_zero sdirk2PosNu_ne_zero)

theorem not_sdirk2PosTableau_isSymplecticTableau : ¬ sdirk2PosTableau.IsSymplecticTableau := by
  rw [isSymplecticTableau_iff_forall]; intro hsym
  have h00 := hsym 0 0
  simp only [sdirk2PosTableau_weights_zero, sdirk2PosTableau_matrix_zero_zero] at h00
  exact (mul_neg_of_neg_of_pos (show 1 - sdirk2PosNu < 0 by linarith [one_lt_sdirk2PosNu])
    (show 0 < 3 * sdirk2PosNu - 1 by linarith [one_lt_sdirk2PosNu])).ne (by linear_combination h00)

theorem sdirk2PosTableau_symmAdjoint_ne_self :
    sdirk2PosTableau.symmAdjoint ≠ sdirk2PosTableau := fun heq ↦ by
  have h11 := congrFun (congrFun (congrArg ButcherTableau.matrix heq) 1) 1
  simp only [symmAdjoint_matrix_apply, sdirk2PosTableau_weights_one,
    sdirk2PosTableau_matrix_one_one, sub_self] at h11
  exact sdirk2PosNu_ne_zero h11.symm

theorem sdirk2PosTableau_reflectedAdjoint_ne_self :
    sdirk2PosTableau.reflectedAdjoint ≠ sdirk2PosTableau := fun heq ↦ by
  have h00 := congrFun (congrFun (congrArg ButcherTableau.matrix heq) 0) 0
  simp only [reflectedAdjoint_matrix_apply, Fin.rev, Fin.val_zero,
    show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, sdirk2PosTableau_weights_one,
    sdirk2PosTableau_matrix_one_one, sub_self, sdirk2PosTableau_matrix_zero_zero] at h00
  exact sdirk2PosNu_ne_zero h00.symm

theorem not_sdirk2PosTableau_isLinearlySymmetric : ¬ sdirk2PosTableau.IsLinearlySymmetric := by
  intro hls
  have h1r : 1 - sdirk2PosNu ≠ 0 := by linarith [one_lt_sdirk2PosNu]
  have h2r : 1 + sdirk2PosNu ≠ 0 := by linarith [one_lt_sdirk2PosNu]
  have hne1 : 1 - (sdirk2PosNu : ℂ) * 1 ≠ 0 := by
    rw [mul_one, show (1 : ℂ) - (sdirk2PosNu : ℂ) = ((1 - sdirk2PosNu : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr h1r
  have hne2 : 1 - (sdirk2PosNu : ℂ) * (-1) ≠ 0 := by
    rw [show 1 - (sdirk2PosNu : ℂ) * (-1) = ((1 + sdirk2PosNu : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr h2r
  have hp1 : (sdirk2PosTableau.stabilityPencil 1).det ≠ 0 := by
    rw [det_sdirk2PosTableau_stabilityPencil]; exact pow_ne_zero 2 hne1
  have hp2 : (sdirk2PosTableau.stabilityPencil (-1)).det ≠ 0 := by
    rw [det_sdirk2PosTableau_stabilityPencil]; exact pow_ne_zero 2 hne2
  have hprod := hls 1 hp1 hp2
  rw [sdirk2PosTableau_stabilityFunction hne1, sdirk2PosTableau_stabilityFunction hne2] at hprod
  have hcast : ((1 + (1 - 2 * (sdirk2PosNu : ℂ)) * 1) / (1 - (sdirk2PosNu : ℂ) * 1) ^ 2) *
      ((1 + (1 - 2 * (sdirk2PosNu : ℂ)) * (-1)) / (1 - (sdirk2PosNu : ℂ) * (-1)) ^ 2) =
      ((((2 - 2 * sdirk2PosNu) * (2 * sdirk2PosNu)) /
        ((1 - sdirk2PosNu) ^ 2 * (1 + sdirk2PosNu) ^ 2) : ℝ) : ℂ) := by
    have hc1 : (1 : ℂ) - (sdirk2PosNu : ℂ) ≠ 0 := by simpa using hne1
    have hc2 : (1 : ℂ) + (sdirk2PosNu : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (sdirk2PosNu : ℂ) = 1 - (sdirk2PosNu : ℂ) * (-1) by ring]; exact hne2
    push_cast; field_simp [hc1, hc2]; ring
  rw [hcast] at hprod
  have hreal : ((2 - 2 * sdirk2PosNu) * (2 * sdirk2PosNu)) /
      ((1 - sdirk2PosNu) ^ 2 * (1 + sdirk2PosNu) ^ 2) = 1 :=
    Complex.ofReal_injective (by simpa using hprod)
  linarith [div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (show 2 - 2 * sdirk2PosNu < 0 by linarith [one_lt_sdirk2PosNu])
      (show 0 < 2 * sdirk2PosNu by linarith [one_lt_sdirk2PosNu]))
    (mul_pos (sq_pos_of_ne_zero h1r) (sq_pos_of_ne_zero h2r))]

/-- **Erratum #5 Counterexample** (`main.tex` L1712–1713): `sdirk2PosTableau` is 2-stage,
2nd-order, stiffly accurate, and neither symmetric nor symplectic, yet satisfies
`0 ≤ decoupledTrace sdirk2PosTableau h ≤ 2` for **every** `h : ℝ`. -/
theorem sdirk2PosTableau_decoupledTrace_mem_Icc (h : ℝ) :
    0 ≤ decoupledTrace sdirk2PosTableau h ∧ decoupledTrace sdirk2PosTableau h ≤ 2 := by
  have heq : sdirk2PosTableau = sdirk2Family sdirk2PosNu := rfl
  rw [heq, sdirk2Family_decoupledTrace]
  set ν := sdirk2PosNu
  have hsq : ν ^ 2 - 2 * ν + 1 / 2 = 0 := sdirk2PosNu_sq
  have hν : 1 < ν := one_lt_sdirk2PosNu
  have hc_pos : 0 < 3 * ν ^ 2 - 2 * ν := by
    have hc : 3 * ν ^ 2 - 2 * ν = 4 * ν - 3 / 2 := by linear_combination 3 * hsq
    linarith
  have hd1_pos : 0 < (1 + ν ^ 2 * h ^ 2) ^ 2 := by positivity
  have hd2_pos : 0 < 1 + (1 - 2 * ν) ^ 2 * h ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [mul_add, mul_one_div, mul_one_div]
  have hle1 : (1 + (3 * ν ^ 2 - 2 * ν) * h ^ 2) / (1 + ν ^ 2 * h ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one hd1_pos]
    have hdiff : (1 + ν ^ 2 * h ^ 2) ^ 2 - (1 + (3 * ν ^ 2 - 2 * ν) * h ^ 2) =
        (1 / 2) * h ^ 2 + ν ^ 4 * h ^ 4 := by linear_combination -h ^ 2 * hsq
    linarith [show 0 ≤ (1 / 2) * h ^ 2 + ν ^ 4 * h ^ 4 by positivity]
  have hle2 : (1 + (3 * ν ^ 2 - 2 * ν) * h ^ 2) / (1 + (1 - 2 * ν) ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_le_one hd2_pos]
    have hdiff : (1 + (1 - 2 * ν) ^ 2 * h ^ 2) - (1 + (3 * ν ^ 2 - 2 * ν) * h ^ 2) =
        (1 / 2) * h ^ 2 := by linear_combination h ^ 2 * hsq
    linarith [show 0 ≤ (1 / 2) * h ^ 2 by positivity]
  linarith

end SDIRK2PosCounterexample

/-! ### 6. Multistep BDF2/FDF2 Phase-Space Symplecticity and Zero-Stability Obstruction -/

section MultistepObstruction

/-- Sliding-window BDF2 companion matrix `[[4 / 3, -1 / 3], [1, 0]]` on `(z_n, z_{n-1})` (L1731). -/
def bdf2Companion : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 3, -1 / 3; 1, 0]

lemma bdf2Companion_def : bdf2Companion = !![4 / 3, -1 / 3; 1, 0] := by rfl
@[simp, grind =] lemma bdf2Companion_zero_zero : bdf2Companion 0 0 = 4 / 3 := by rfl
@[simp, grind =] lemma bdf2Companion_zero_one : bdf2Companion 0 1 = -1 / 3 := by rfl
@[simp, grind =] lemma bdf2Companion_one_zero : bdf2Companion 1 0 = 1 := by rfl
@[simp, grind =] lemma bdf2Companion_one_one : bdf2Companion 1 1 = 0 := by rfl

/-- Adjoint companion matrix `R_{BDF2}⁻¹ = [[0, 1], [-3, 4]]` (`main.tex` L1732). -/
def fdf2Companion : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -3, 4]

lemma fdf2Companion_def : fdf2Companion = !![0, 1; -3, 4] := by rfl
@[simp, grind =] lemma fdf2Companion_zero_zero : fdf2Companion 0 0 = 0 := by rfl
@[simp, grind =] lemma fdf2Companion_zero_one : fdf2Companion 0 1 = 1 := by rfl
@[simp, grind =] lemma fdf2Companion_one_zero : fdf2Companion 1 0 = -3 := by rfl
@[simp, grind =] lemma fdf2Companion_one_one : fdf2Companion 1 1 = 4 := by rfl

@[simp] theorem bdf2Companion_mul_fdf2Companion : bdf2Companion * fdf2Companion = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem fdf2Companion_mul_bdf2Companion : fdf2Companion * bdf2Companion = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem bdf2Companion_inv : bdf2Companion⁻¹ = fdf2Companion :=
  Matrix.inv_eq_right_inv bdf2Companion_mul_fdf2Companion

/-- Normalized 2-step Forward Differentiation Formula (`z_{n+1} - 4 z_n + 3 z_{n-1} =
-2 h f(z_{n-1})`), the time-reversal adjoint of `LinearMultistep.bdf2` (`main.tex` L1720). -/
def fdf2 : LinearMultistep 2 := ⟨![3, -4, 1], ![-2, 0, 0]⟩

lemma fdf2_def : fdf2 = ⟨![3, -4, 1], ![-2, 0, 0]⟩ := by rfl
lemma isNormalized_fdf2 : fdf2.IsNormalized := by rfl
lemma isExplicit_fdf2 : fdf2.IsExplicit := by rfl

theorem isConsistentOfOrder_fdf2 : fdf2.IsConsistentOfOrder 2 := fun q hq ↦ by
  interval_cases q <;> (simp [fdf2, Fin.sum_univ_three, Nat.factorial]; norm_num)

theorem fdf2_companionMatrix_eq : fdf2.companionMatrix = fdf2Companion := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fdf2, fdf2Companion]

/-- Exact time-reversal adjointness between `bdf2` and `fdf2`: stepping `(z₀, z₁) ↦ z₂` forward by
`h` with `bdf2` is equivalent to stepping `(z₂, z₁) ↦ z₀` backward by `-h` with `fdf2`. -/
theorem bdf2_step_iff_fdf2_rev {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (z₀ z₁ z₂ : E) :
    (∑ j : Fin 3, bdf2.alpha j • (![z₀, z₁, z₂] j) =
        h • ∑ j : Fin 3, bdf2.beta j • f (![z₀, z₁, z₂] j)) ↔
      (∑ j : Fin 3, fdf2.alpha j • (![z₂, z₁, z₀] j) =
        (-h) • ∑ j : Fin 3, fdf2.beta j • f (![z₂, z₁, z₀] j)) := by
  rw [bdf2_step_eq_recurrence]
  simp only [fdf2, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero, one_smul]
  constructor
  · intro hz₂
    conv_lhs => rw [hz₂]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show (3 : ℝ) * (2 / 3 * h) = 2 * h by ring, show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      show (-4 : ℝ) = -(3 + 1) by norm_num, show (-h) * (-2 : ℝ) = 2 * h by ring,
      neg_smul, add_smul]
    simp only [one_smul]
    abel
  · intro hrev
    have h1 := congrArg ((1 / 3 : ℝ) • ·) hrev
    simp only [smul_add, smul_smul] at h1
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, show (1 / 3 : ℝ) * (-4) = -(1 + 1 / 3) by norm_num,
      show (1 / 3 : ℝ) * (-h * -2) = 2 / 3 * h by ring,
      one_smul, neg_smul, add_smul, one_smul] at h1
    rw [smul_sub]
    have hgoal : z₂ - (z₁ + (2 / 3 * h) • f z₂ + ((1 / 3 : ℝ) • z₁ - (1 / 3 : ℝ) • z₀)) =
        (z₂ + -(z₁ + (1 / 3 : ℝ) • z₁) + (1 / 3 : ℝ) • z₀) - (2 / 3 * h) • f z₂ := by abel
    exact sub_eq_zero.mp (hgoal.trans (sub_eq_zero.mpr h1))

/-- The `4 × 4` two-step harmonic-oscillator update matrix mapping
`u_n = (x_n, v_n, x_{n-1}, v_{n-1})` to `u_{n+1} = (x_{n+1}, v_{n+1}, x_n, v_n)` under BDF2 on
positions and FDF2 on velocities (`main.tex` L1721–1723). -/
def bdf2Fdf2HarmonicMatrix (h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Δ := 1 + (4 / 9 : ℝ) * h ^ 2
  !![4 / (3 * Δ), 8 * h / (9 * Δ), -1 / (3 * Δ), -2 * h / (9 * Δ);
     0, 4, 2 * h, -3;
     1, 0, 0, 0;
     0, 1, 0, 0]

lemma bdf2Fdf2HarmonicMatrix_def (h : ℝ) :
    bdf2Fdf2HarmonicMatrix h =
      let Δ := 1 + (4 / 9 : ℝ) * h ^ 2
      !![4 / (3 * Δ), 8 * h / (9 * Δ), -1 / (3 * Δ), -2 * h / (9 * Δ);
         0, 4, 2 * h, -3;
         1, 0, 0, 0;
         0, 1, 0, 0] := by rfl

/-- Step realization of `bdf2Fdf2HarmonicMatrix h` from `bdf2` on positions and `fdf2` on
velocities on `harmonicVecField`. -/
theorem bdf2Fdf2HarmonicMatrix_step_iff (h x₀ v₀ x₁ v₁ x₂ v₂ vTilde xStar : ℝ) :
    ((∑ j : Fin 3, bdf2.alpha j • (![(x₀, v₀), (x₁, v₁), (x₂, vTilde)] j) =
        h • ∑ j : Fin 3, bdf2.beta j •
          harmonicVecField (![(x₀, v₀), (x₁, v₁), (x₂, vTilde)] j)) ∧
      (∑ j : Fin 3, fdf2.alpha j • (![(x₀, v₀), (x₁, v₁), (xStar, v₂)] j) =
        h • ∑ j : Fin 3, fdf2.beta j •
          harmonicVecField (![(x₀, v₀), (x₁, v₁), (xStar, v₂)] j))) ↔
    vTilde = (4 * v₁ - v₀ - 2 * h * x₂) / 3 ∧
      xStar = 4 * x₁ - 3 * x₀ - 2 * h * v₀ ∧
      ![x₂, v₂, x₁, v₁] = bdf2Fdf2HarmonicMatrix h *ᵥ ![x₁, v₁, x₀, v₀] := by
  rw [bdf2_step_eq_recurrence]
  have hΔ : 1 + (4 / 9 : ℝ) * h ^ 2 ≠ 0 := by positivity
  have h94 : (9 : ℝ) + 4 * h ^ 2 ≠ 0 := by positivity
  simp only [fdf2, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, harmonicVecField_apply, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul, zero_mul, add_zero, one_mul]
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun hP ↦ ⟨hP 0, hP 1, hP 2, hP 3⟩,
      fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  have hmat_iff : (![x₂, v₂, x₁, v₁] = bdf2Fdf2HarmonicMatrix h *ᵥ ![x₁, v₁, x₀, v₀]) ↔
      (x₂ = (12 * x₁ - 3 * x₀ + 8 * h * v₁ - 2 * h * v₀) / (9 + 4 * h ^ 2) ∧
        v₂ = 4 * v₁ + 2 * h * x₀ - 3 * v₀) := by
    rw [funext_iff, hfin4]
    have hr0 : (bdf2Fdf2HarmonicMatrix h *ᵥ ![x₁, v₁, x₀, v₀]) 0 =
        4 / (3 * (1 + (4 / 9 : ℝ) * h ^ 2)) * x₁ +
          8 * h / (9 * (1 + (4 / 9 : ℝ) * h ^ 2)) * v₁ +
          (-1 / (3 * (1 + (4 / 9 : ℝ) * h ^ 2))) * x₀ +
          (-2 * h / (9 * (1 + (4 / 9 : ℝ) * h ^ 2))) * v₀ := by
      simp [bdf2Fdf2HarmonicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hr1 : (bdf2Fdf2HarmonicMatrix h *ᵥ ![x₁, v₁, x₀, v₀]) 1 =
        4 * v₁ + 2 * h * x₀ - 3 * v₀ := by
      simp [bdf2Fdf2HarmonicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hr2 : (bdf2Fdf2HarmonicMatrix h *ᵥ ![x₁, v₁, x₀, v₀]) 2 = x₁ := by
      simp [bdf2Fdf2HarmonicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hr3 : (bdf2Fdf2HarmonicMatrix h *ᵥ ![x₁, v₁, x₀, v₀]) 3 = v₁ := by
      simp [bdf2Fdf2HarmonicMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hr0, hr1, hr2, hr3]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, and_true]
    exact and_congr
      ⟨fun hx ↦ by rw [hx]; field_simp [hΔ, h94]; ring,
        fun hx ↦ by rw [hx]; field_simp [hΔ, h94]; ring⟩
      Iff.rfl
  rw [hmat_iff]
  constructor
  · rintro ⟨⟨hx₂, hvT⟩, ⟨hxS, hv₂⟩⟩
    have hvT' : vTilde = (4 * v₁ - v₀ - 2 * h * x₂) / 3 := by linarith
    refine ⟨hvT', by linarith, ?_, by linarith⟩
    rw [eq_div_iff h94]; rw [hvT'] at hx₂; linarith
  · rintro ⟨hvT', hxS', hx₂', hv₂'⟩
    have hx₂_lin := (eq_div_iff h94).mp hx₂'
    exact ⟨⟨by rw [hvT']; linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Two-Step Phase-Space Linear Symplecticity Determinant Identity** (`main.tex` L1722–1723):
for every step size `h : ℝ`, `det (bdf2Fdf2HarmonicMatrix h) = 1`. -/
theorem det_bdf2Fdf2HarmonicMatrix (h : ℝ) : (bdf2Fdf2HarmonicMatrix h).det = 1 := by
  have hΔ : 1 + (4 / 9 : ℝ) * h ^ 2 ≠ 0 := by positivity
  rw [Matrix.det_succ_row (bdf2Fdf2HarmonicMatrix h) 2, Fin.sum_univ_four]
  have hr0 : bdf2Fdf2HarmonicMatrix h 2 0 = 1 := rfl
  have hr1 : bdf2Fdf2HarmonicMatrix h 2 1 = 0 := rfl
  have hr2 : bdf2Fdf2HarmonicMatrix h 2 2 = 0 := rfl
  have hr3 : bdf2Fdf2HarmonicMatrix h 2 3 = 0 := rfl
  rw [hr0, hr1, hr2, hr3, Matrix.det_fin_three]
  have hs00 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 0) ((0 : Fin 4).succAbove 0) =
      8 * h / (9 * (1 + (4 / 9 : ℝ) * h ^ 2)) := rfl
  have hs01 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 0) ((0 : Fin 4).succAbove 1) =
      -1 / (3 * (1 + (4 / 9 : ℝ) * h ^ 2)) := rfl
  have hs02 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 0) ((0 : Fin 4).succAbove 2) =
      -2 * h / (9 * (1 + (4 / 9 : ℝ) * h ^ 2)) := rfl
  have hs10 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 1) ((0 : Fin 4).succAbove 0) = 4 :=
    rfl
  have hs11 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 1) ((0 : Fin 4).succAbove 1) =
      2 * h := rfl
  have hs12 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 1) ((0 : Fin 4).succAbove 2) = -3 :=
    rfl
  have hs20 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 2) ((0 : Fin 4).succAbove 0) = 1 :=
    rfl
  have hs21 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 2) ((0 : Fin 4).succAbove 1) = 0 :=
    rfl
  have hs22 : bdf2Fdf2HarmonicMatrix h ((2 : Fin 4).succAbove 2) ((0 : Fin 4).succAbove 2) = 0 :=
    rfl
  simp only [Matrix.submatrix_apply, hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22,
    Fin.val_two, Fin.val_zero]
  field_simp [hΔ]; ring

private lemma aeval_rhoPoly_fdf2 (ζ : ℂ) :
    Polynomial.aeval ζ fdf2.rhoPoly = (ζ - 1) * (ζ - 3) := by
  simp [rhoPoly_def, fdf2, Fin.sum_univ_three, Complex.real_smul, Algebra.algebraMap_eq_smul_one]
  ring

/-- `fdf2.rhoPoly` has characteristic root `ζ = 3` (`‖(3 : ℂ)‖ = 3 > 1`). -/
theorem fdf2_rhoPoly_root_three :
    Polynomial.aeval (3 : ℂ) fdf2.rhoPoly = 0 ∧ 1 < ‖(3 : ℂ)‖ := by
  rw [aeval_rhoPoly_fdf2]; exact ⟨by ring, by norm_num⟩

/-- `fdf2.rhoPoly` violates Dahlquist's root condition (`main.tex` L1724). -/
theorem not_satisfiesDahlquistRootCondition_fdf2 :
    ¬ SatisfiesDahlquistRootCondition fdf2.rhoPoly := fun hcond ↦
  not_le_of_gt fdf2_rhoPoly_root_three.2 (hcond 3 fdf2_rhoPoly_root_three.1).1

/-- `fdf2` is not zero-stable (`main.tex` L1724). -/
theorem not_isZeroStable_fdf2 : ¬ fdf2.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_fdf2]
  exact not_satisfiesDahlquistRootCondition_fdf2

/-- **General Invertible Companion Eigenvalue Obstruction** (`main.tex` L1732–1738): if an
invertible `k × k` complex matrix `R` (`IsUnit R.det`) and its inverse `R⁻¹` both have all
eigenvalues in the closed unit disk (`‖μ‖ ≤ 1`), then **every** eigenvalue `μ` of `R` satisfies
`‖μ‖ = 1`, ruling out any strictly stable sub-unit eigenvalue `‖μ‖ < 1`. -/
theorem eigenvalue_norm_eq_one_of_inv_le_one {k : ℕ} {R : Matrix (Fin k) (Fin k) ℂ}
    (hR : IsUnit R.det)
    (hEig : ∀ μ : ℂ, Module.End.HasEigenvalue R.mulVecLin μ → ‖μ‖ ≤ 1)
    (hEigInv : ∀ μ : ℂ, Module.End.HasEigenvalue R⁻¹.mulVecLin μ → ‖μ‖ ≤ 1)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue R.mulVecLin μ) :
    ‖μ‖ = 1 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hRv : R *ᵥ v = μ • v := hv.apply_eq_smul
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hv_ne <| by
    rw [h0, zero_smul] at hRv
    calc v = (R⁻¹ * R) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
      _ = R⁻¹ *ᵥ (R *ᵥ v) := (Matrix.mulVec_mulVec v R⁻¹ R).symm
      _ = 0 := by rw [hRv, Matrix.mulVec_zero]
  have h1 : μ • (R⁻¹ *ᵥ v) = v := by
    calc μ • (R⁻¹ *ᵥ v) = R⁻¹ *ᵥ (μ • v) := (Matrix.mulVec_smul R⁻¹ μ v).symm
      _ = R⁻¹ *ᵥ (R *ᵥ v) := by rw [← hRv]
      _ = (R⁻¹ * R) *ᵥ v := Matrix.mulVec_mulVec v R⁻¹ R
      _ = v := by rw [Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
  have hRinv_v : R⁻¹.mulVecLin v = μ⁻¹ • v := by
    change R⁻¹ *ᵥ v = μ⁻¹ • v
    calc R⁻¹ *ᵥ v = (μ⁻¹ * μ) • (R⁻¹ *ᵥ v) := by rw [inv_mul_cancel₀ hμ_ne, one_smul]
      _ = μ⁻¹ • (μ • (R⁻¹ *ᵥ v)) := (smul_smul _ _ _).symm
      _ = μ⁻¹ • v := by rw [h1]
  have hle1 : ‖μ‖ ≤ 1 := hEig μ hμ
  have hle2 : ‖μ⁻¹‖ ≤ 1 := hEigInv μ⁻¹
    (Module.End.HasUnifEigenvector.hasUnifEigenvalue ⟨Module.End.mem_eigenspace_iff.mpr hRinv_v,
      hv_ne⟩)
  rw [norm_inv] at hle2
  exact le_antisymm hle1 ((inv_le_one₀ (norm_pos_iff.mpr hμ_ne)).mp hle2)

private lemma eigenvalue_norm_le_one_of_matrixInfNorm_bounded {k : ℕ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hBdd : ∃ K : ℝ, ∀ n : ℕ, matrixInfNorm (R ^ n) ≤ K)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (R.map (algebraMap ℝ ℂ)).mulVecLin μ) :
    ‖μ‖ ≤ 1 := by
  obtain ⟨K, hK⟩ := hBdd
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : (R.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := hv.apply_eq_smul
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v i₀ ≠ 0 := Function.ne_iff.mp hv.2
  obtain ⟨im, _, him_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k ↦ ‖v i‖)
    ⟨i₀, Finset.mem_univ i₀⟩
  have him_pos : 0 < ‖v im‖ := (norm_pos_iff.mpr hi₀).trans_le (him_max i₀ (Finset.mem_univ i₀))
  have hpow_eig : ∀ n : ℕ, ((R ^ n).map (algebraMap ℝ ℂ)) *ᵥ v = (μ ^ n) • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      have hmap_mul : (R ^ (m + 1)).map (algebraMap ℝ ℂ) =
          (R.map (algebraMap ℝ ℂ)) * ((R ^ m).map (algebraMap ℝ ℂ)) := by
        rw [pow_succ']; change (algebraMap ℝ ℂ).mapMatrix (R * R ^ m) = _; rw [map_mul]; rfl
      rw [hmap_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eq, smul_smul, ← pow_succ]
  have hpow_le : ∀ n : ℕ, ‖μ‖ ^ n ≤ K := fun n ↦ by
    have hn_eq := congrFun (hpow_eig n) im
    have hnorm_lhs : ‖((μ ^ n) • v) im‖ = ‖μ‖ ^ n * ‖v im‖ := by simp [norm_pow]
    have hnorm_rhs : ‖(((R ^ n).map (algebraMap ℝ ℂ)) *ᵥ v) im‖ ≤
        matrixInfNorm (R ^ n) * ‖v im‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
      calc ‖∑ j : Fin k, ((R ^ n) im j : ℂ) * v j‖
          ≤ ∑ j : Fin k, ‖((R ^ n) im j : ℂ) * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin k, |(R ^ n) im j| * ‖v im‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (him_max j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j : Fin k, |(R ^ n) im j|) * ‖v im‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ matrixInfNorm (R ^ n) * ‖v im‖ :=
            mul_le_mul_of_nonneg_right (row_sum_le_matrixInfNorm (R ^ n) im) him_pos.le
    rw [← hn_eq] at hnorm_lhs
    exact le_of_mul_le_mul_right ((hnorm_lhs.symm.trans_le hnorm_rhs).trans
      (mul_le_mul_of_nonneg_right (hK n) him_pos.le)) him_pos
  by_contra! hgt1
  obtain ⟨N, hN⟩ :=
    (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt1) (K + 1)).exists
  linarith [hpow_le N]

/-- **Power-Bounded Zero-Stability Companion Obstruction** (`main.tex` L1733–1738): if an
invertible real `k × k` companion/update matrix `R` and its inverse `R⁻¹` both have
`matrixInfNorm`-bounded powers, then every complex eigenvalue `μ` of `R` satisfies `‖μ‖ = 1`. -/
theorem eigenvalue_norm_eq_one_of_power_bounded {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : IsUnit R.det)
    (hBdd : ∃ K : ℝ, ∀ n : ℕ, matrixInfNorm (R ^ n) ≤ K)
    (hBddInv : ∃ K : ℝ, ∀ n : ℕ, matrixInfNorm (R⁻¹ ^ n) ≤ K)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (R.map (algebraMap ℝ ℂ)).mulVecLin μ) :
    ‖μ‖ = 1 := by
  let Rc : Matrix (Fin k) (Fin k) ℂ := R.map (algebraMap ℝ ℂ)
  have hRc_det : IsUnit Rc.det := by
    rw [map_ofReal_det]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hR))
  have hRc_inv : Rc⁻¹ = R⁻¹.map (algebraMap ℝ ℂ) := Matrix.inv_eq_right_inv <| by
    change (algebraMap ℝ ℂ).mapMatrix R * (algebraMap ℝ ℂ).mapMatrix R⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ hR, map_one]
  refine eigenvalue_norm_eq_one_of_inv_le_one hRc_det
    (fun _ hν ↦ eigenvalue_norm_le_one_of_matrixInfNorm_bounded hBdd hν) (fun _ hν ↦ ?_) hμ
  rw [hRc_inv] at hν
  exact eigenvalue_norm_le_one_of_matrixInfNorm_bounded hBddInv hν

end MultistepObstruction

end Papers.arxiv_2602_08094
