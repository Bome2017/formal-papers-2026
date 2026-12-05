module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Ziao Tang, Guocheng Zhen,
   Yinan Li, Ge Bai, Xin Wang, "Simulation of Adjoints and Petz Recovery Maps for Unknown
   Quantum Channels", arXiv:2602.05828v1, https://arxiv.org/abs/2602.05828v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import Papers.arxiv_2602_05828.Channels
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Basis

/-!
# `n`-Slot Quantum Combs, Testers, and Spectral Helpers (`arXiv:2602.05828`, §3.2 & App. A)

This module defines the `n`-slot quantum comb, virtual comb, and quantum tester infrastructure
underlying **Lemma 2** (`lemma:basenorm=diamondnorm`, `main.tex:301-324, 541-583`), together with
reusable spectral and trace-norm helpers for positive semidefinite matrices.

## Main definitions

* `Papers.«arxiv-2602.05828».CombIdx`: total computational-basis index space for an `n`-slot comb
  `(P, I_1, O_1, ..., I_n, O_n, F)`.
* `Papers.«arxiv-2602.05828».replaceFrom`: partial-trace-and-replace projection `Π_m` replacing
  registers `≥ m` by the maximally mixed state (`main.tex:548`).
* `Papers.«arxiv-2602.05828».InCombSubspace`, `Papers.«arxiv-2602.05828».InTesterSubspace`:
  causality subspaces of Hermitian operators for `n`-slot combs and testers.
* `Papers.«arxiv-2602.05828».IsQuantumComb`, `Papers.«arxiv-2602.05828».IsVirtualComb`,
  `Papers.«arxiv-2602.05828».IsQuantumTester`: canonical Chiribella–Gutoski `n`-slot quantum
  combs, virtual combs, and quantum testers.
* `Papers.«arxiv-2602.05828».combBaseNorm`, `Papers.«arxiv-2602.05828».combDiamondNorm`:
  base norm `‖C̃‖_blacklozenge` (`main.tex:307`) and comb diamond norm `‖C̃‖_Diamond`
  (`main.tex:311`).

## Main results

* `Papers.«arxiv-2602.05828».trace_mul_comb_tester`: exact pairing `Tr(S T) = Tr(S) Tr(T) / D`
  between comb-subspace and tester-subspace operators.
* `Papers.«arxiv-2602.05828».inTesterSubspace_of_orth_comb`: orthogonal complement characterization
  of the tester subspace.
* `Papers.«arxiv-2602.05828».isVirtualComb_iff`: affine-subspace characterization of `n`-slot
  virtual combs (`main.tex:562-563, 576-577`).
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

section MatrixTraceNormHelpers

variable {ι : Type*} [Fintype ι]

/-- The real part of the trace of a positive semidefinite matrix is nonnegative. -/
theorem posSemidef_trace_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

/-- The real part of `Tr(A B)` is nonnegative for positive semidefinite `A, B`. -/
theorem posSemidef_trace_mul_re_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re :=
  (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).1

/-- A positive semidefinite matrix with zero real trace is zero. -/
theorem posSemidef_eq_zero_of_trace_re_eq_zero {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  classical
  have hH := hA.isHermitian
  have hsum : ∑ i : ι, hH.eigenvalues i = 0 := by
    have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simpa [htr] using h1.symm
  have hnn : ∀ i : ι, 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg
  have heig : ∀ i : ι, hH.eigenvalues i = 0 := fun i ↦ by
    have hle : hH.eigenvalues i ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := hH.eigenvalues) (fun j _ ↦ hnn j) (Finset.mem_univ i)
    exact le_antisymm hle (hnn i)
  exact hH.eigenvalues_eq_zero_iff.mp (funext heig)

/-- Spectral formula for the operator square root `CFC.sqrt T` of a PSD matrix `T`. -/
theorem cfc_sqrt_eq_unitary_diag [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T.PosSemidef) :
    CFC.sqrt T =
      (hT.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ ((Real.sqrt (hT.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        (hT.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let hH := hT.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ))
  let B' : Matrix ι ι ℂ := U * D * Uᴴ
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.prop
  have hD_pos : D.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    have hr : (0 : ℝ) ≤ Real.sqrt (hH.eigenvalues i) := Real.sqrt_nonneg _
    exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
  have hB'_pos : B'.PosSemidef := hD_pos.mul_mul_conjTranspose_same U
  have hB'_sq : B' * B' = T := by
    have h1 : B' * B' = U * (D * D) * Uᴴ := by
      simp only [B', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [h1]
    have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      change ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) *
          ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ) = ((hH.eigenvalues i : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
    rw [hDD]
    have hspec := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hspec.symm
  exact (CFC.sqrt_eq_iff T B' hT.nonneg hB'_pos.nonneg).mpr hB'_sq

/-- Dual trace-norm bound: if `-I ≤ M ≤ I` and `A` is Hermitian, then `Re Tr(M A) ≤ ‖A‖₁`. -/
theorem re_trace_mul_le_traceNorm_of_abs_le_one [DecidableEq ι] {M A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (h1 : (1 - M).PosSemidef) (h2 : (1 + M).PosSemidef) :
    (M * A).trace.re ≤ A.traceNorm := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let Apos : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun i ↦ ((max (hA.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  let Aneg : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun i ↦ ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  have hApos : Apos.PosSemidef := by
    refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
    exact Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact le_max_right _ _, by rw [Complex.ofReal_im]⟩
  have hAneg : Aneg.PosSemidef := by
    refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
    exact Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact le_max_right _ _, by rw [Complex.ofReal_im]⟩
  have hA_eq : A = Apos - Aneg := by
    have hspec := hA.spectral_theorem
    have hsub :
        Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
          Matrix.diagonal (fun i ↦ ((max (hA.eigenvalues i) 0 : ℝ) : ℂ)) -
            Matrix.diagonal (fun i ↦ ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply]
        change ((hA.eigenvalues i : ℝ) : ℂ) =
          ((max (hA.eigenvalues i) 0 : ℝ) : ℂ) - ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)
        rw [← Complex.ofReal_sub]
        congr 1
        rcases le_total 0 (hA.eigenvalues i) with hi | hi
        · rw [max_eq_left hi, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right hi, max_eq_left (by linarith), zero_sub, neg_neg]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, hsub, Matrix.mul_sub,
      Matrix.sub_mul]
  have htr_sum : (Apos + Aneg).trace.re = A.traceNorm := by
    rw [hA.traceNorm_eq_sum_abs_eigenvalues]
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.prop
    have hadd : Apos + Aneg =
        U * Matrix.diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
      simp only [Apos, Aneg, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_add]
        congr 1
        rcases le_total 0 (hA.eigenvalues i) with hi | hi
        · rw [abs_of_nonneg hi, max_eq_left hi, max_eq_right (by linarith), add_zero]
        · rw [abs_of_nonpos hi, max_eq_right hi, max_eq_left (by linarith), zero_add]
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hadd, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  have hp1 := posSemidef_trace_mul_re_nonneg h1 hApos
  have hp2 := posSemidef_trace_mul_re_nonneg h2 hAneg
  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hp1
  rw [add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re] at hp2
  conv_lhs => rw [hA_eq]
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [Matrix.trace_add, Complex.add_re] at htr_sum
  linarith

/-- For any PSD `T` and Hermitian `H`, there exist PSD `T₀, T₁` summing to `T` attaining
`Re Tr((T₀ - T₁) H) = ‖√T H √T‖₁`. -/
theorem exists_tester_decomp_eq_traceNorm [DecidableEq ι] {T H : Matrix ι ι ℂ}
    (hT : T.PosSemidef) (hH : H.IsHermitian) :
    ∃ T₀ T₁ : Matrix ι ι ℂ,
      T₀.PosSemidef ∧ T₁.PosSemidef ∧ T₀ + T₁ = T ∧
        ((T₀ - T₁) * H).trace.re = (CFC.sqrt T * H * CFC.sqrt T).traceNorm := by
  let B : Matrix ι ι ℂ := CFC.sqrt T
  have hB_pos : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have hB_sq : B * B = T := CFC.sqrt_mul_sqrt_self T hT.nonneg
  let A : Matrix ι ι ℂ := B * H * B
  have hA : A.IsHermitian := by
    simp only [A, Matrix.IsHermitian, Matrix.conjTranspose_mul, hB_pos.isHermitian.eq, hH.eq,
      Matrix.mul_assoc]
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.prop
  have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.prop
  let P₀ : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then 1 else 0) * Uᴴ
  let P₁ : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then 0 else 1) * Uᴴ
  have hP₀ : P₀.PosSemidef := by
    refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
    by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
  have hP₁ : P₁.PosSemidef := by
    refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
    by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
  have hPsum : P₀ + P₁ = 1 := by
    simp only [P₀, P₁, ← Matrix.add_mul, ← Matrix.mul_add]
    have hdiag :
        Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0) +
          Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then (0 : ℂ) else 1) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_one, hUU']
  refine ⟨B * P₀ * B, B * P₁ * B, ?_, ?_, ?_, ?_⟩
  · simpa [hB_pos.isHermitian.eq] using hP₀.mul_mul_conjTranspose_same B
  · simpa [hB_pos.isHermitian.eq] using hP₁.mul_mul_conjTranspose_same B
  · rw [← Matrix.add_mul, ← Matrix.mul_add, hPsum, Matrix.mul_one, hB_sq]
  · have htr1 : ((B * P₀ * B - B * P₁ * B) * H).trace = ((P₀ - P₁) * A).trace := by
      have hfactor : B * P₀ * B - B * P₁ * B = B * (P₀ - P₁) * B := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [hfactor]
      calc
        (B * (P₀ - P₁) * B * H).trace
            = (B * ((P₀ - P₁) * B * H)).trace := by simp only [Matrix.mul_assoc]
        _ = (((P₀ - P₁) * B * H) * B).trace := Matrix.trace_mul_comm B _
        _ = ((P₀ - P₁) * A).trace := by simp only [A, Matrix.mul_assoc]
    rw [htr1, hA.traceNorm_eq_sum_abs_eigenvalues]
    have hspec := hA.spectral_theorem
    have hdiff : P₀ - P₁ =
        U * Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) * Uᴴ := by
      simp only [P₀, P₁, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hprod :
        (P₀ - P₁) * A = U * Matrix.diagonal (fun i ↦ ((|hA.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
      rw [hdiff]
      have hspec' : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
      refine (congrArg
        ((U * Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) * Uᴴ) * ·)
        hspec').trans ?_
      have h1 :
          U * Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) * Uᴴ *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) =
          U * (Matrix.diagonal (fun i ↦ if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) *
            Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      rw [h1, Matrix.diagonal_mul_diagonal]
      congr 3
      funext i
      by_cases hi : 0 ≤ hA.eigenvalues i
      · simp [hi, abs_of_nonneg hi]
      · have hlt : hA.eigenvalues i < 0 := not_le.mp hi
        simp [hi, abs_of_neg hlt]
    rw [hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    simp

/-- Converse bound: for any PSD decomposition `T₀ + T₁ = T` and Hermitian `H`,
`Re Tr((T₀ - T₁) H) ≤ ‖√T H √T‖₁`. -/
theorem re_trace_sub_le_sqrt_traceNorm [DecidableEq ι] {T T₀ T₁ H : Matrix ι ι ℂ}
    (hT : T.PosSemidef) (hT₀ : T₀.PosSemidef) (hT₁ : T₁.PosSemidef)
    (hsum : T₀ + T₁ = T) (hH : H.IsHermitian) :
    ((T₀ - T₁) * H).trace.re ≤ (CFC.sqrt T * H * CFC.sqrt T).traceNorm := by
  let hHT := hT.isHermitian
  let U : Matrix ι ι ℂ := (hHT.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hHT.eigenvectorUnitary.prop
  have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hHT.eigenvectorUnitary.prop
  let μ : ι → ℝ := hHT.eigenvalues
  have hμ_nn : ∀ i, 0 ≤ μ i := hT.eigenvalues_nonneg
  let B : Matrix ι ι ℂ := CFC.sqrt T
  have hB_eq : B = U * Matrix.diagonal (fun i ↦ ((Real.sqrt (μ i) : ℝ) : ℂ)) * Uᴴ :=
    cfc_sqrt_eq_unitary_diag hT
  have hB_pos : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  let Dpinv : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i ↦ if μ i = 0 then (0 : ℂ) else ((Real.sqrt (μ i))⁻¹ : ℝ))
  let Bpinv : Matrix ι ι ℂ := U * Dpinv * Uᴴ
  have hBpinv_herm : Bpinv.IsHermitian := by
    have hD_herm : Dpinv.IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hμ : μ i = 0 <;> simp [Dpinv, hμ]
      · simp [Dpinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    simp only [Bpinv, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]
  let Dsupp : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ if μ i = 0 then (0 : ℂ) else 1)
  have hBBpinv : B * Bpinv = U * Dsupp * Uᴴ := by
    rw [hB_eq]
    simp only [Bpinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc _ Dpinv,
      Matrix.diagonal_mul_diagonal]
    dsimp only [Dsupp]
    congr 3
    funext i
    by_cases hμ : μ i = 0
    · simp [hμ]
    · have hpos : 0 < Real.sqrt (μ i) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (hμ_nn i) (Ne.symm hμ))
      simp only [hμ, ↓reduceIte]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  have hBpinvB : Bpinv * B = U * Dsupp * Uᴴ := by
    rw [hB_eq]
    simp only [Bpinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Dpinv,
      Matrix.diagonal_mul_diagonal]
    dsimp only [Dsupp]
    congr 3
    funext i
    by_cases hμ : μ i = 0
    · simp [hμ]
    · have hpos : 0 < Real.sqrt (μ i) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (hμ_nn i) (Ne.symm hμ))
      simp only [hμ, ↓reduceIte]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hsupp_fix : ∀ X : Matrix ι ι ℂ, X.PosSemidef → (T - X).PosSemidef →
      (U * Dsupp * Uᴴ) * X * (U * Dsupp * Uᴴ) = X := by
    intro X hX hTX
    let Y : Matrix ι ι ℂ := Uᴴ * X * U
    have hY_pos : Y.PosSemidef := by
      simpa [Y, Matrix.conjTranspose_conjTranspose] using hX.mul_mul_conjTranspose_same Uᴴ
    have hUTU : Uᴴ * T * U = Matrix.diagonal (fun i ↦ ((μ i : ℝ) : ℂ)) := by
      have hspec := hHT.conjStarAlgAut_star_eigenvectorUnitary
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        Matrix.mul_assoc] using hspec
    have hTY_pos : (Matrix.diagonal (fun i ↦ ((μ i : ℝ) : ℂ)) - Y).PosSemidef := by
      have heq : Matrix.diagonal (fun i ↦ ((μ i : ℝ) : ℂ)) - Y = Uᴴ * (T - X) * U := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hUTU]
      rw [heq]
      simpa [Matrix.conjTranspose_conjTranspose] using hTX.mul_mul_conjTranspose_same Uᴴ
    have hY_zero : ∀ i j : ι, μ i = 0 → Y j i = 0 := by
      intro i j hμi
      have hdiag0 : Y i i = 0 := by
        have h1 : 0 ≤ (Y i i).re := by
          have := hY_pos.dotProduct_mulVec_nonneg (Pi.single i 1)
          have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ Y *ᵥ Pi.single i 1 = Y i i := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [heq] at this
          exact (Complex.nonneg_iff.mp this).1
        have h2 : (Y i i).re ≤ 0 := by
          have := hTY_pos.dotProduct_mulVec_nonneg (Pi.single i 1)
          have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ
              (Matrix.diagonal (fun k ↦ ((μ k : ℝ) : ℂ)) - Y) *ᵥ Pi.single i 1 =
              ((μ i : ℝ) : ℂ) - Y i i := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [heq, hμi, Complex.ofReal_zero, zero_sub] at this
          have hre := (Complex.nonneg_iff.mp this).1
          simp only [Complex.neg_re] at hre
          linarith
        have him : (Y i i).im = 0 := by
          have := hY_pos.dotProduct_mulVec_nonneg (Pi.single i 1)
          have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ Y *ᵥ Pi.single i 1 = Y i i := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [heq] at this
          exact (Complex.nonneg_iff.mp this).2.symm
        exact Complex.ext (le_antisymm h2 h1) him
      have hquad : star (Pi.single i (1 : ℂ)) ⬝ᵥ Y *ᵥ Pi.single i 1 = 0 := by
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdiag0
      have hmul := (hY_pos.dotProduct_mulVec_zero_iff).mp hquad
      have hentry := congrFun hmul j
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hentry
    have hDYD : Dsupp * Y * Dsupp = Y := by
      ext i j
      simp only [Dsupp, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hi : μ i = 0
      · have hji : Y j i = 0 := hY_zero i j hi
        have hij : Y i j = 0 := by
          have hH := congrFun (congrFun hY_pos.isHermitian.eq i) j
          simp only [Matrix.conjTranspose_apply, hji, star_zero] at hH
          exact hH.symm
        simp [hi, hij]
      · by_cases hj : μ j = 0
        · simp [hi, hj, hY_zero j i hj]
        · simp [hi, hj]
    calc
      (U * Dsupp * Uᴴ) * X * (U * Dsupp * Uᴴ)
          = U * (Dsupp * Y * Dsupp) * Uᴴ := by simp only [Y, Matrix.mul_assoc]
      _ = U * (Uᴴ * X * U) * Uᴴ := by rw [hDYD]
      _ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  let M : Matrix ι ι ℂ := Bpinv * (T₀ - T₁) * Bpinv
  have hBMB : B * M * B = T₀ - T₁ := by
    have h1 : B * M * B = (U * Dsupp * Uᴴ) * (T₀ - T₁) * (U * Dsupp * Uᴴ) := by
      calc
        B * M * B = (B * Bpinv) * (T₀ - T₁) * (Bpinv * B) := by simp only [M, Matrix.mul_assoc]
        _ = (U * Dsupp * Uᴴ) * (T₀ - T₁) * (U * Dsupp * Uᴴ) := by rw [hBBpinv, hBpinvB]
    rw [h1, Matrix.mul_sub, Matrix.sub_mul,
      hsupp_fix T₀ hT₀ (by rw [← hsum, add_sub_cancel_left]; exact hT₁),
      hsupp_fix T₁ hT₁ (by rw [← hsum, add_sub_cancel_right]; exact hT₀)]
  have hBTB : Bpinv * T * Bpinv = U * Dsupp * Uᴴ := by
    have hT_eq : T = B * B := (CFC.sqrt_mul_sqrt_self T hT.nonneg).symm
    rw [hT_eq]
    have h1 : Bpinv * (B * B) * Bpinv = (Bpinv * B) * (B * Bpinv) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hBpinvB, hBBpinv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc Dsupp Dsupp,
      Matrix.diagonal_mul_diagonal]
    dsimp only [Dsupp]
    congr 3
    funext i
    by_cases hμ : μ i = 0 <;> simp [hμ]
  have h1subP : (1 - U * Dsupp * Uᴴ).PosSemidef := by
    have heq : 1 - U * Dsupp * Uᴴ =
        U * Matrix.diagonal (fun i ↦ if μ i = 0 then (1 : ℂ) else 0) * Uᴴ := by
      rw [← hUU']
      have h1 : U * Uᴴ = U * (1 : Matrix ι ι ℂ) * Uᴴ := by rw [Matrix.mul_one]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hμ : μ i = 0 <;> simp [Dsupp, hμ]
      · simp [Dsupp, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [heq]
    refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
    by_cases hμ : μ i = 0 <;> simp [hμ]
  have hMle1 : (1 - M).PosSemidef := by
    have heq : 1 - M = (1 - U * Dsupp * Uᴴ) + (2 : ℂ) • (Bpinv * T₁ * Bpinv) := by
      rw [← hBTB, ← hsum]
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    have h2pos : (0 : ℂ) ≤ (2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    have hT1conj : (Bpinv * T₁ * Bpinv).PosSemidef := by
      simpa [hBpinv_herm.eq] using hT₁.mul_mul_conjTranspose_same Bpinv
    exact h1subP.add (hT1conj.smul h2pos)
  have hMge1 : (1 + M).PosSemidef := by
    have heq : 1 + M = (1 - U * Dsupp * Uᴴ) + (2 : ℂ) • (Bpinv * T₀ * Bpinv) := by
      rw [← hBTB, ← hsum]
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    have h2pos : (0 : ℂ) ≤ (2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    have hT0conj : (Bpinv * T₀ * Bpinv).PosSemidef := by
      simpa [hBpinv_herm.eq] using hT₀.mul_mul_conjTranspose_same Bpinv
    exact h1subP.add (hT0conj.smul h2pos)
  have htr : ((T₀ - T₁) * H).trace = (M * (B * H * B)).trace := by
    rw [← hBMB]
    calc
      (B * M * B * H).trace = (B * (M * B * H)).trace := by simp only [Matrix.mul_assoc]
      _ = ((M * B * H) * B).trace := Matrix.trace_mul_comm B _
      _ = (M * (B * H * B)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  have hBHB : (B * H * B).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hB_pos.isHermitian.eq, hH.eq,
      Matrix.mul_assoc]
  exact re_trace_mul_le_traceNorm_of_abs_le_one hBHB hMle1 hMge1

/-- Explicit representation of any `ℝ`-linear functional on Hermitian matrices as
`A ↦ Re Tr(T * A)` for a Hermitian matrix `T`. -/
theorem exists_hermitian_repr_linearMap (f : selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] ℝ) :
    ∃ T : Matrix ι ι ℂ, T.IsHermitian ∧
      ∀ A : selfAdjoint (Matrix ι ι ℂ), f A = (T * A.val).trace.re := by
  classical
  have hsingleH : ∀ i j : ι, (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) := by
    intro i j; ext p q
    simp [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, and_comm]
  have h2star : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
  let Hre : ι → ι → selfAdjoint (Matrix ι ι ℂ) := fun i j ↦
    ⟨((2 : ℂ)⁻¹) • (Matrix.single i j (1 : ℂ) + (Matrix.single i j (1 : ℂ))ᴴ), by
      rw [selfAdjoint.mem_iff]
      change (((2 : ℂ)⁻¹) • (Matrix.single i j (1 : ℂ) + (Matrix.single i j (1 : ℂ))ᴴ))ᴴ = _
      rw [Matrix.conjTranspose_smul, h2star, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm]⟩
  let Him : ι → ι → selfAdjoint (Matrix ι ι ℂ) := fun i j ↦
    ⟨((2 : ℂ)⁻¹) • (Complex.I • (Matrix.single i j (1 : ℂ) - (Matrix.single i j (1 : ℂ))ᴴ)), by
      rw [selfAdjoint.mem_iff]
      change (((2 : ℂ)⁻¹) •
        (Complex.I • (Matrix.single i j (1 : ℂ) - (Matrix.single i j (1 : ℂ))ᴴ)))ᴴ = _
      rw [Matrix.conjTranspose_smul, h2star, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
      rw [hI, neg_smul, ← smul_neg, neg_sub]⟩
  have hHre_symm : ∀ i j, Hre j i = Hre i j := fun i j ↦ by
    apply Subtype.ext
    change ((2 : ℂ)⁻¹) • (Matrix.single j i 1 + (Matrix.single j i 1)ᴴ) =
      ((2 : ℂ)⁻¹) • (Matrix.single i j 1 + (Matrix.single i j 1)ᴴ)
    rw [hsingleH, hsingleH, add_comm]
  have hHim_anti : ∀ i j, Him j i = -Him i j := fun i j ↦ by
    apply Subtype.ext
    change ((2 : ℂ)⁻¹) • (Complex.I • (Matrix.single j i 1 - (Matrix.single j i 1)ᴴ)) =
      -(((2 : ℂ)⁻¹) • (Complex.I • (Matrix.single i j 1 - (Matrix.single i j 1)ᴴ)))
    rw [hsingleH, hsingleH, ← smul_neg, ← smul_neg, neg_sub]
  let T : Matrix ι ι ℂ := Matrix.of fun j i ↦ ⟨f (Hre i j), -f (Him i j)⟩
  have hT : T.IsHermitian := by
    ext j i
    simp only [Matrix.conjTranspose_apply, T, Matrix.of_apply, Complex.star_def]
    apply Complex.ext
    · rw [Complex.conj_re, hHre_symm]
    · rw [Complex.conj_im, hHim_anti, map_neg, neg_neg]
  refine ⟨T, hT, fun A ↦ ?_⟩
  have hA_herm : A.val.IsHermitian := by
    have := A.prop
    rwa [selfAdjoint.mem_iff] at this
  have hdecomp : A = ∑ i : ι, ∑ j : ι,
      ((A.val i j).re • Hre i j + (A.val i j).im • Him i j) := by
    apply Subtype.ext
    have hcoe_sum : ∀ (s : Finset ι) (g : ι → selfAdjoint (Matrix ι ι ℂ)),
        (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := fun s g ↦
      map_sum (AddSubgroup.subtype (selfAdjoint (Matrix ι ι ℂ))) g s
    rw [hcoe_sum]
    simp_rw [hcoe_sum]
    ext p q
    simp only [Hre, Him, hsingleH]
    simp only [Matrix.sum_apply, AddSubgroup.coe_add, Matrix.add_apply, selfAdjoint.val_smul,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply, Complex.real_smul,
      smul_eq_mul]
    have hterm : ∀ i j : ι,
        ((A.val i j).re : ℂ) * ((2 : ℂ)⁻¹ *
          ((if i = p ∧ j = q then (1 : ℂ) else 0) + if j = p ∧ i = q then 1 else 0)) +
        ((A.val i j).im : ℂ) * ((2 : ℂ)⁻¹ *
          (Complex.I * ((if i = p ∧ j = q then 1 else 0) -
            if j = p ∧ i = q then 1 else 0))) =
        (if i = p ∧ j = q then (2 : ℂ)⁻¹ * A.val p q else 0) +
          (if j = p ∧ i = q then (2 : ℂ)⁻¹ * star (A.val q p) else 0) := fun i j ↦ by
      by_cases h1 : i = p ∧ j = q <;> by_cases h2 : j = p ∧ i = q
      · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨hqp, _⟩; subst hqp
        simp only [and_self, ↓reduceIte]
        apply Complex.ext
        · simp; ring
        · simp
      · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, h2]
        apply Complex.ext <;> simp <;> ring
      · rcases h2 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte, h1]
        apply Complex.ext <;> simp <;> ring
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hS1 : (∑ i : ι, ∑ j : ι, if i = p ∧ j = q then (2 : ℂ)⁻¹ * A.val p q else 0) =
        (2 : ℂ)⁻¹ * A.val p q := by
      rw [Finset.sum_eq_single p (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single q (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hS2 : (∑ i : ι, ∑ j : ι, if j = p ∧ i = q then (2 : ℂ)⁻¹ * star (A.val q p) else 0) =
        (2 : ℂ)⁻¹ * star (A.val q p) := by
      rw [Finset.sum_eq_single q (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single p (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hS1, hS2]
    have hqp : star (A.val q p) = A.val p q := by
      have := congrFun (congrFun hA_herm.eq p) q
      simpa [Matrix.conjTranspose_apply] using this
    rw [hqp]
    ring
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_add, LinearMap.map_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
    T, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MatrixTraceNormHelpers

section NSlotCombs

variable {n : ℕ} (Sys : Fin (2 * n + 2) → Type*)

/-- Total computational-basis index type for an `n`-slot quantum comb on systems
`(P, I_1, O_1, ..., I_n, O_n, F)`. -/
abbrev CombIdx : Type _ := ∀ i : Fin (2 * n + 2), Sys i

/-- Splice prefix `< m` from `x` with suffix `≥ m` from `z`. -/
def combSplice (m : ℕ) (x z : CombIdx Sys) : CombIdx Sys :=
  fun i ↦ if i.1 < m then x i else z i

theorem combSplice_lt {m : ℕ} (x z : CombIdx Sys) {i : Fin (2 * n + 2)} (hi : i.1 < m) :
    combSplice Sys m x z i = x i := by
  simp [combSplice, hi]

theorem combSplice_ge {m : ℕ} (x z : CombIdx Sys) {i : Fin (2 * n + 2)} (hi : m ≤ i.1) :
    combSplice Sys m x z i = z i := by
  simp [combSplice, not_lt.mpr hi]

/-- Partial-trace-and-replace linear map `Π_m(X) = Tr_{≥ m}(X) ⊗ I_{≥ m} / d_{≥ m}`
(`main.tex:548`). -/
noncomputable def replaceFrom [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (m : ℕ) (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    Matrix (CombIdx Sys) (CombIdx Sys) ℂ :=
  Matrix.of fun x y ↦
    if ∀ i : Fin (2 * n + 2), m ≤ i.1 → x i = y i then
      ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
        ∑ z : CombIdx Sys, X (combSplice Sys m x z) (combSplice Sys m y z)
    else 0

theorem replaceFrom_apply [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (m : ℕ) (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) (x y : CombIdx Sys) :
    replaceFrom Sys m X x y =
      if ∀ i : Fin (2 * n + 2), m ≤ i.1 → x i = y i then
        ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
          ∑ z : CombIdx Sys, X (combSplice Sys m x z) (combSplice Sys m y z)
      else 0 := by rfl

theorem replaceFrom_zero_mat [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ) :
    replaceFrom Sys m 0 = 0 := by
  ext x y
  simp [replaceFrom_apply]

theorem replaceFrom_add [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ)
    (X Y : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys m (X + Y) = replaceFrom Sys m X + replaceFrom Sys m Y := by
  ext x y
  simp only [replaceFrom_apply, Matrix.add_apply]
  split_ifs
  · rw [Finset.sum_add_distrib, mul_add]
  · simp

theorem replaceFrom_sub [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ)
    (X Y : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys m (X - Y) = replaceFrom Sys m X - replaceFrom Sys m Y := by
  ext x y
  simp only [replaceFrom_apply, Matrix.sub_apply]
  split_ifs
  · rw [Finset.sum_sub_distrib, mul_sub]
  · simp

theorem replaceFrom_smul [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ) (c : ℂ)
    (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys m (c • X) = c • replaceFrom Sys m X := by
  ext x y
  simp only [replaceFrom_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← Finset.mul_sum]; ring
  · simp

theorem replaceFrom_real_smul [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ) (r : ℝ)
    (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys m (r • X) = r • replaceFrom Sys m X := by
  simpa [Complex.real_smul] using replaceFrom_smul Sys m (r : ℂ) X

theorem replaceFrom_one [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] (m : ℕ) : replaceFrom Sys m 1 = 1 := by
  have hcard : (Fintype.card (CombIdx Sys) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  simp only [replaceFrom_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [implies_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcard
  · by_cases hge : ∀ i : Fin (2 * n + 2), m ≤ i.1 → x i = y i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge), ite_eq_right_of_eq_false _ _ (eq_false hxy)]
      have hne_sp : ∀ z : CombIdx Sys, combSplice Sys m x z ≠ combSplice Sys m y z := by
        intro z heq
        apply hxy
        funext i
        by_cases hi : i.1 < m
        · have := congrFun heq i
          simpa [combSplice, hi] using this
        · exact hge i (not_lt.mp hi)
      have hsum0 : (∑ z : CombIdx Sys,
          if combSplice Sys m x z = combSplice Sys m y z then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by simp [hne_sp z]
      rw [hsum0, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge), ite_eq_right_of_eq_false _ _ (eq_false hxy)]

theorem replaceFrom_top [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys (2 * n + 2) X = X := by
  have hcard : (Fintype.card (CombIdx Sys) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  rw [replaceFrom_apply]
  have hvac : ∀ i : Fin (2 * n + 2), 2 * n + 2 ≤ i.1 → x i = y i := fun i hi ↦ by omega
  have hsp : ∀ (u z : CombIdx Sys), combSplice Sys (2 * n + 2) u z = u := fun u z ↦ by
    funext i; simp [combSplice, i.isLt]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hvac)]
  simp only [hsp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem replaceFrom_zero [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys 0 X = ((Fintype.card (CombIdx Sys) : ℂ)⁻¹ * X.trace) • 1 := by
  ext x y
  simp only [replaceFrom_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsp : ∀ (u z : CombIdx Sys), combSplice Sys 0 u z = z := fun u z ↦ by
    funext i; simp [combSplice]
  have heq : (∀ i : Fin (2 * n + 2), 0 ≤ i.1 → x i = y i) ↔ x = y :=
    ⟨fun h ↦ funext fun i ↦ h i (Nat.zero_le _), fun h i _ ↦ by rw [h]⟩
  simp only [heq, hsp]
  by_cases hxy : x = y
  · simp [hxy, Matrix.trace, Matrix.diag]
  · simp [hxy]

theorem replaceFrom_conjTranspose [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ)
    (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    (replaceFrom Sys m X)ᴴ = replaceFrom Sys m Xᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, replaceFrom_apply]
  have heq : (∀ i : Fin (2 * n + 2), m ≤ i.1 → y i = x i) ↔
      (∀ i : Fin (2 * n + 2), m ≤ i.1 → x i = y i) :=
    ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
  by_cases h : ∀ i : Fin (2 * n + 2), m ≤ i.1 → x i = y i
  · have h' : ∀ i : Fin (2 * n + 2), m ≤ i.1 → y i = x i := heq.mpr h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    simp only [star_mul', star_sum, star_inv₀]
    have hcard_star :
        star (Fintype.card (CombIdx Sys) : ℂ) = (Fintype.card (CombIdx Sys) : ℂ) := by simp
    rw [hcard_star, mul_comm]
  · have h' : ¬∀ i : Fin (2 * n + 2), m ≤ i.1 → y i = x i := fun hh ↦ h (heq.mp hh)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

theorem replaceFrom_isHermitian [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ)
    {X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ} (hX : X.IsHermitian) :
    (replaceFrom Sys m X).IsHermitian := by
  rw [Matrix.IsHermitian, replaceFrom_conjTranspose, hX.eq]

theorem trace_replaceFrom_mul [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)] (m : ℕ)
    (X Y : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    (replaceFrom Sys m X * Y).trace = (X * replaceFrom Sys m Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, replaceFrom_apply]
  let P : CombIdx Sys × CombIdx Sys → Prop :=
    fun p ↦ ∀ i : Fin (2 * n + 2), m ≤ i.1 → p.1 i = p.2 i
  have hL : (∑ x : CombIdx Sys, ∑ y : CombIdx Sys,
      (if P (x, y) then ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
        ∑ z : CombIdx Sys, X (combSplice Sys m x z) (combSplice Sys m y z) else 0) * Y y x) =
      ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
        ∑ x : CombIdx Sys, ∑ y : CombIdx Sys, ∑ z : CombIdx Sys,
          if P (x, y) then X (combSplice Sys m x z) (combSplice Sys m y z) * Y y x else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hP : P (x, y)
    · simp only [hP, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    · simp [hP]
  have hR : (∑ x : CombIdx Sys, ∑ y : CombIdx Sys,
      X x y * (if P (y, x) then ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
        ∑ z : CombIdx Sys, Y (combSplice Sys m y z) (combSplice Sys m x z) else 0)) =
      ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
        ∑ x : CombIdx Sys, ∑ y : CombIdx Sys, ∑ z : CombIdx Sys,
          if P (x, y) then X x y * Y (combSplice Sys m y z) (combSplice Sys m x z) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hPsym : P (y, x) ↔ P (x, y) :=
      ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
    by_cases hP : P (x, y)
    · simp only [hP, hPsym.mpr hP, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    · simp [hP, mt hPsym.mp hP]
  rw [hL, hR]
  congr 1
  let φ : CombIdx Sys × CombIdx Sys × CombIdx Sys → CombIdx Sys × CombIdx Sys × CombIdx Sys :=
    fun t ↦
      if P (t.1, t.2.1) then
        (combSplice Sys m t.1 t.2.2, combSplice Sys m t.2.1 t.2.2, combSplice Sys m t.2.2 t.1)
      else t
  have hφ_inv : Function.Involutive φ := by
    intro ⟨x, y, z⟩
    by_cases hP : P (x, y)
    · have hP' : P (combSplice Sys m x z, combSplice Sys m y z) := fun i hi ↦ by
        simp [combSplice, not_lt.mpr hi]
      simp only [φ, hP, hP', ↓reduceIte]
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      · by_cases hi : i.1 < m <;> simp [combSplice, hi]
      · by_cases hi : i.1 < m
        · simp [combSplice, hi]
        · simp only [combSplice, hi, ↓reduceIte]
          exact hP i (not_lt.mp hi)
      · by_cases hi : i.1 < m <;> simp [combSplice, hi]
    · simp [φ, hP]
  have hsum :
      (∑ t : CombIdx Sys × CombIdx Sys × CombIdx Sys,
        if P (t.1, t.2.1) then
          X (combSplice Sys m t.1 t.2.2) (combSplice Sys m t.2.1 t.2.2) * Y t.2.1 t.1
        else 0) =
      ∑ t : CombIdx Sys × CombIdx Sys × CombIdx Sys,
        if P (t.1, t.2.1) then
          X t.1 t.2.1 * Y (combSplice Sys m t.2.1 t.2.2) (combSplice Sys m t.1 t.2.2)
        else 0 := by
    rw [← Equiv.sum_comp hφ_inv.toPerm]
    refine Finset.sum_congr rfl fun ⟨x, y, z⟩ _ ↦ ?_
    change (if P ((φ (x, y, z)).1, (φ (x, y, z)).2.1) then
        X (combSplice Sys m (φ (x, y, z)).1 (φ (x, y, z)).2.2)
          (combSplice Sys m (φ (x, y, z)).2.1 (φ (x, y, z)).2.2) *
          Y (φ (x, y, z)).2.1 (φ (x, y, z)).1
      else 0) = _
    by_cases hP : P (x, y)
    · have hP' : P (combSplice Sys m x z, combSplice Sys m y z) := fun i hi ↦ by
        simp [combSplice, not_lt.mpr hi]
      simp only [φ, hP, hP', ↓reduceIte]
      have h1 : combSplice Sys m (combSplice Sys m x z) (combSplice Sys m z x) = x := by
        funext i; by_cases hi : i.1 < m <;> simp [combSplice, hi]
      have h2 : combSplice Sys m (combSplice Sys m y z) (combSplice Sys m z x) = y := by
        funext i
        by_cases hi : i.1 < m
        · simp [combSplice, hi]
        · simp only [combSplice, hi, ↓reduceIte]
          exact hP i (not_lt.mp hi)
      rw [h1, h2]
    · simp [φ, hP]
  simpa [Fintype.sum_prod_type] using hsum

theorem trace_replaceFrom [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] (m : ℕ) (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    (replaceFrom Sys m X).trace = X.trace := by
  have h := trace_replaceFrom_mul Sys m X 1
  rw [Matrix.mul_one, replaceFrom_one, Matrix.mul_one] at h
  exact h

theorem replaceFrom_comp_le [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys m₁ (replaceFrom Sys m₂ X) = replaceFrom Sys m₁ X := by
  have hcard : (Fintype.card (CombIdx Sys) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  simp only [replaceFrom_apply]
  by_cases h1 : ∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → x i = y i
  · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    have h2 : ∀ z : CombIdx Sys,
        ∀ i : Fin (2 * n + 2), m₂ ≤ i.1 → combSplice Sys m₁ x z i = combSplice Sys m₁ y z i :=
      fun z i hi ↦ by
        have hi' : m₁ ≤ i.1 := hle.trans hi
        simp [combSplice, not_lt.mpr hi']
    have hinner : ∀ z : CombIdx Sys,
        (if ∀ i : Fin (2 * n + 2), m₂ ≤ i.1 → combSplice Sys m₁ x z i = combSplice Sys m₁ y z i
          then ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
            ∑ w : CombIdx Sys,
              X (combSplice Sys m₂ (combSplice Sys m₁ x z) w)
                (combSplice Sys m₂ (combSplice Sys m₁ y z) w)
          else 0) =
        ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
          ∑ w : CombIdx Sys,
            X (combSplice Sys m₁ x (combSplice Sys m₂ z w))
              (combSplice Sys m₁ y (combSplice Sys m₂ z w)) := fun z ↦ by
      rw [ite_eq_left_of_eq_true _ _ (eq_true (h2 z))]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hsp : ∀ u : CombIdx Sys,
          combSplice Sys m₂ (combSplice Sys m₁ u z) w =
            combSplice Sys m₁ u (combSplice Sys m₂ z w) := fun u ↦ by
        funext i
        by_cases hi1 : i.1 < m₁
        · have hi2 : i.1 < m₂ := lt_of_lt_of_le hi1 hle
          simp [combSplice, hi1, hi2]
        · by_cases hi2 : i.1 < m₂ <;> simp [combSplice, hi1, hi2]
      rw [hsp x, hsp y]
    simp_rw [hinner, ← Finset.mul_sum]
    let ψ : CombIdx Sys × CombIdx Sys → CombIdx Sys × CombIdx Sys :=
      fun p ↦ (combSplice Sys m₂ p.1 p.2, combSplice Sys m₂ p.2 p.1)
    have hψ : Function.Involutive ψ := fun ⟨z, w⟩ ↦ by
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
        by_cases hi : i.1 < m₂ <;> simp [ψ, combSplice, hi]
    have hdouble :
        (∑ z : CombIdx Sys, ∑ w : CombIdx Sys,
          X (combSplice Sys m₁ x (combSplice Sys m₂ z w))
            (combSplice Sys m₁ y (combSplice Sys m₂ z w))) =
        (Fintype.card (CombIdx Sys) : ℂ) *
          ∑ z : CombIdx Sys, X (combSplice Sys m₁ x z) (combSplice Sys m₁ y z) := by
      have hswap :
          (∑ p : CombIdx Sys × CombIdx Sys,
            X (combSplice Sys m₁ x (combSplice Sys m₂ p.1 p.2))
              (combSplice Sys m₁ y (combSplice Sys m₂ p.1 p.2))) =
          ∑ p : CombIdx Sys × CombIdx Sys,
            X (combSplice Sys m₁ x p.1) (combSplice Sys m₁ y p.1) := by
        rw [← Equiv.sum_comp hψ.toPerm]
        refine Finset.sum_congr rfl fun ⟨z, w⟩ _ ↦ ?_
        have hinv := hψ (z, w)
        change X (combSplice Sys m₁ x (ψ (ψ (z, w))).1)
          (combSplice Sys m₁ y (ψ (ψ (z, w))).1) = _
        rw [hinv]
      rw [← Fintype.sum_prod_type', hswap, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    rw [hdouble]
    field_simp [hcard]
  · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]

theorem replaceFrom_comp_ge [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (X : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    replaceFrom Sys m₂ (replaceFrom Sys m₁ X) = replaceFrom Sys m₁ X := by
  have hcard : (Fintype.card (CombIdx Sys) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x y
  simp only [replaceFrom_apply]
  by_cases h2 : ∀ i : Fin (2 * n + 2), m₂ ≤ i.1 → x i = y i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    have heq : ∀ z : CombIdx Sys,
        (∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → combSplice Sys m₂ x z i = combSplice Sys m₂ y z i) ↔
          (∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → x i = y i) := fun z ↦ by
      constructor
      · intro h i hi1
        by_cases hi2 : i.1 < m₂
        · have := h i hi1
          simpa [combSplice, hi2] using this
        · exact h2 i (not_lt.mp hi2)
      · intro h i hi1
        by_cases hi2 : i.1 < m₂
        · simp [combSplice, hi2, h i hi1]
        · simp [combSplice, hi2]
    by_cases h1 : ∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → x i = y i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have hinner : ∀ z : CombIdx Sys,
          (if ∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → combSplice Sys m₂ x z i = combSplice Sys m₂ y z i
            then ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
              ∑ w : CombIdx Sys,
                X (combSplice Sys m₁ (combSplice Sys m₂ x z) w)
                  (combSplice Sys m₁ (combSplice Sys m₂ y z) w)
            else 0) =
          ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
            ∑ w : CombIdx Sys, X (combSplice Sys m₁ x w) (combSplice Sys m₁ y w) := fun z ↦ by
        rw [ite_eq_left_of_eq_true _ _ (eq_true ((heq z).mpr h1))]
        congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hsp : ∀ u : CombIdx Sys,
            combSplice Sys m₁ (combSplice Sys m₂ u z) w = combSplice Sys m₁ u w := fun u ↦ by
          funext i
          by_cases hi1 : i.1 < m₁
          · have hi2 : i.1 < m₂ := lt_of_lt_of_le hi1 hle
            simp [combSplice, hi1, hi2]
          · simp [combSplice, hi1]
        rw [hsp x, hsp y]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      have hsum0 : (∑ z : CombIdx Sys,
          if ∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → combSplice Sys m₂ x z i = combSplice Sys m₂ y z i
          then ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) *
            ∑ w : CombIdx Sys,
              X (combSplice Sys m₁ (combSplice Sys m₂ x z) w)
                (combSplice Sys m₁ (combSplice Sys m₂ y z) w)
          else 0) = 0 :=
        Finset.sum_eq_zero fun z _ ↦
          ite_eq_right_of_eq_false _ _ (eq_false fun hh ↦ h1 ((heq z).mp hh))
      rw [hsum0, mul_zero]
  · have h1 : ¬∀ i : Fin (2 * n + 2), m₁ ≤ i.1 → x i = y i :=
      fun hh ↦ h2 fun i hi ↦ hh i (hle.trans hi)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h1)]

/-- Product of dimensions of even-indexed systems `d_P d_{O_1} ... d_{O_n}` (comb trace). -/
def evenDim [∀ i, Fintype (Sys i)] : ℕ :=
  ∏ k : Fin (n + 1), Fintype.card (Sys ⟨2 * k.1, by omega⟩)

/-- Product of dimensions of odd-indexed systems `d_{I_1} ... d_{I_n} d_F` (tester trace). -/
def oddDim [∀ i, Fintype (Sys i)] : ℕ :=
  ∏ k : Fin (n + 1), Fintype.card (Sys ⟨2 * k.1 + 1, by omega⟩)

theorem evenDim_eq_prod [∀ i, Fintype (Sys i)] :
    evenDim Sys = ∏ k : Fin (n + 1), Fintype.card (Sys ⟨2 * k.1, by omega⟩) := by rfl

theorem oddDim_eq_prod [∀ i, Fintype (Sys i)] :
    oddDim Sys = ∏ k : Fin (n + 1), Fintype.card (Sys ⟨2 * k.1 + 1, by omega⟩) := by rfl

theorem evenDim_mul_oddDim [∀ i, Fintype (Sys i)] :
    evenDim Sys * oddDim Sys = Fintype.card (CombIdx Sys) := by
  rw [evenDim, oddDim, Fintype.card_pi]
  let e : Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin (2 * n + 2) :=
    { toFun := Sum.elim (fun k ↦ ⟨2 * k.1, by omega⟩) (fun k ↦ ⟨2 * k.1 + 1, by omega⟩)
      invFun := fun i ↦
        if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
        else Sum.inr ⟨i.1 / 2, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl k => simp
        | inr k =>
          have hmod : (2 * k.1 + 1) % 2 ≠ 0 := by omega
          simp only [Sum.elim_inr, hmod, ↓reduceIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun i ↦ by
        by_cases h : i.1 % 2 = 0
        · ext; simp [h]; omega
        · ext; simp [h]; omega }
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  rfl

theorem evenDim_pos [∀ i, Fintype (Sys i)] [∀ i, Nonempty (Sys i)] : 0 < evenDim Sys :=
  Finset.prod_pos fun _ _ ↦ Fintype.card_pos

theorem oddDim_pos [∀ i, Fintype (Sys i)] [∀ i, Nonempty (Sys i)] : 0 < oddDim Sys :=
  Finset.prod_pos fun _ _ ↦ Fintype.card_pos

/-- Linear subspace of Hermitian matrices satisfying all `n`-slot quantum comb causality
identities (`main.tex:562-563, 576-577`). -/
structure InCombSubspace [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (S : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : Prop where
  /-- Hermiticity. -/
  isHermitian : S.IsHermitian
  /-- Nested comb causality identities `Π_{2k+1}(S) = Π_{2k}(S)`. -/
  causal : ∀ k : Fin (n + 1), replaceFrom Sys (2 * k.1 + 1) S = replaceFrom Sys (2 * k.1) S

/-- Linear subspace of Hermitian matrices satisfying all `n`-slot quantum tester causality
identities (`main.tex:316-318, 554-555`). -/
structure InTesterSubspace [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : Prop where
  /-- Hermiticity. -/
  isHermitian : T.IsHermitian
  /-- Nested tester causality identities `Π_{2k+2}(T) = Π_{2k+1}(T)`. -/
  causal : ∀ k : Fin (n + 1), replaceFrom Sys (2 * k.1 + 2) T = replaceFrom Sys (2 * k.1 + 1) T

/-- Exact pairing identity between comb-subspace and tester-subspace operators:
`Tr(S T) = Tr(S) Tr(T) / D`. -/
theorem trace_mul_comb_tester [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] {S T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ}
    (hS : InCombSubspace Sys S) (hT : InTesterSubspace Sys T) :
    (S * T).trace = ((Fintype.card (CombIdx Sys) : ℂ)⁻¹) * S.trace * T.trace := by
  have htele : S = replaceFrom Sys 0 S +
      ∑ k : Fin (n + 1), (replaceFrom Sys (2 * k.1 + 2) S - replaceFrom Sys (2 * k.1 + 1) S) := by
    have hstep : ∀ m : ℕ, m ≤ n + 1 →
        replaceFrom Sys (2 * m) S = replaceFrom Sys 0 S +
          ∑ k ∈ Finset.range m,
            (replaceFrom Sys (2 * k + 2) S - replaceFrom Sys (2 * k + 1) S) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ← ih (by omega)]
        have hk := hS.2 ⟨m, by omega⟩
        change replaceFrom Sys (2 * m + 1) S = replaceFrom Sys (2 * m) S at hk
        rw [← hk]
        simp [Nat.mul_succ]
    have hfull := hstep (n + 1) le_rfl
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2, replaceFrom_top] at hfull
    exact hfull.trans (by rw [← Fin.sum_univ_eq_sum_range])
  conv_lhs => rw [htele]
  rw [add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
  have hsum0 : (∑ k : Fin (n + 1),
      ((replaceFrom Sys (2 * k.1 + 2) S - replaceFrom Sys (2 * k.1 + 1) S) * T).trace) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sub_mul, Matrix.trace_sub, trace_replaceFrom_mul, trace_replaceFrom_mul,
      ← Matrix.trace_sub, ← Matrix.mul_sub, hT.2 k, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  rw [hsum0, add_zero, replaceFrom_zero, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, mul_assoc]

/-- Orthogonal complement characterization: a Hermitian operator orthogonal to all traceless
comb-subspace operators lies in the tester subspace. -/
theorem inTesterSubspace_of_orth_comb [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] {T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ}
    (hH : T.IsHermitian)
    (horth : ∀ W : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
      InCombSubspace Sys W → W.trace = 0 → (W * T).trace.re = 0) :
    InTesterSubspace Sys T := by
  refine ⟨hH, fun k ↦ ?_⟩
  let W : Matrix (CombIdx Sys) (CombIdx Sys) ℂ :=
    replaceFrom Sys (2 * k.1 + 2) T - replaceFrom Sys (2 * k.1 + 1) T
  have hW_herm : W.IsHermitian :=
    (replaceFrom_isHermitian Sys _ hH).sub (replaceFrom_isHermitian Sys _ hH)
  have hW_tr : W.trace = 0 := by
    simp [W, Matrix.trace_sub, trace_replaceFrom]
  have hW_comb : InCombSubspace Sys W := by
    refine ⟨hW_herm, fun j ↦ ?_⟩
    simp only [W, replaceFrom_sub]
    rcases le_or_gt j.1 k.1 with hjk | hjk
    · have h1 : 2 * j.1 + 1 ≤ 2 * k.1 + 1 := by omega
      have h2 : 2 * j.1 + 1 ≤ 2 * k.1 + 2 := by omega
      have h3 : 2 * j.1 ≤ 2 * k.1 + 1 := by omega
      have h4 : 2 * j.1 ≤ 2 * k.1 + 2 := by omega
      rw [replaceFrom_comp_le Sys h2, replaceFrom_comp_le Sys h1, sub_self,
        replaceFrom_comp_le Sys h4, replaceFrom_comp_le Sys h3, sub_self]
    · have h1 : 2 * k.1 + 2 ≤ 2 * j.1 := by omega
      have h2 : 2 * k.1 + 1 ≤ 2 * j.1 := by omega
      have h3 : 2 * k.1 + 2 ≤ 2 * j.1 + 1 := by omega
      have h4 : 2 * k.1 + 1 ≤ 2 * j.1 + 1 := by omega
      rw [replaceFrom_comp_ge Sys h3, replaceFrom_comp_ge Sys h4,
        replaceFrom_comp_ge Sys h1, replaceFrom_comp_ge Sys h2]
  have hW_orth := horth W hW_comb hW_tr
  have hWW : (W * T).trace = (Wᴴ * W).trace := by
    rw [hW_herm.eq]
    have hidem : replaceFrom Sys (2 * k.1 + 2) W - replaceFrom Sys (2 * k.1 + 1) W = W := by
      simp only [W, replaceFrom_sub, replaceFrom_comp_le Sys (le_refl _),
        replaceFrom_comp_ge Sys (show 2 * k.1 + 1 ≤ 2 * k.1 + 2 by omega),
        replaceFrom_comp_le Sys (show 2 * k.1 + 1 ≤ 2 * k.1 + 2 by omega), sub_self, sub_zero]
    calc
      (W * T).trace =
          ((replaceFrom Sys (2 * k.1 + 2) W - replaceFrom Sys (2 * k.1 + 1) W) * T).trace := by
        rw [hidem]
      _ = (W * (replaceFrom Sys (2 * k.1 + 2) T - replaceFrom Sys (2 * k.1 + 1) T)).trace := by
        rw [sub_mul, Matrix.trace_sub, trace_replaceFrom_mul, trace_replaceFrom_mul,
          ← Matrix.trace_sub, ← Matrix.mul_sub]
      _ = (W * W).trace := rfl
  have hWW_zero : (Wᴴ * W).trace.re = 0 := by
    rw [← hWW]; exact hW_orth
  have hW_zero : W = 0 := by
    have hsum :
        (Wᴴ * W).trace.re = ∑ x : CombIdx Sys, ∑ y : CombIdx Sys, Complex.normSq (W y x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum] at hWW_zero
    ext y x
    have hle : Complex.normSq (W y x) ≤ 0 := by
      rw [← hWW_zero]
      have h1 : Complex.normSq (W y x) ≤ ∑ y' : CombIdx Sys, Complex.normSq (W y' x) :=
        Finset.single_le_sum (f := fun y' ↦ Complex.normSq (W y' x))
          (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ y)
      exact h1.trans (Finset.single_le_sum
        (f := fun x' ↦ ∑ y' : CombIdx Sys, Complex.normSq (W y' x'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ x))
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  exact sub_eq_zero.mp hW_zero

/-- An `n`-slot quantum comb (`C ∈ Comb_n`, `main.tex:307, 573-578`). -/
structure IsQuantumComb [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : Prop where
  /-- Positive semidefiniteness (complete positivity). -/
  posSemidef : C.PosSemidef
  /-- Causality constraints (`InCombSubspace`). -/
  causal : InCombSubspace Sys C
  /-- Trace normalization `Tr(C) = d_P d_{O_1} ... d_{O_n}`. -/
  trace_eq : C.trace = (evenDim Sys : ℂ)

/-- An `n`-slot virtual comb is an affine real combination of `n`-slot quantum combs
(`main.tex:301-304`). -/
def IsVirtualComb [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : Prop :=
  ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ),
    0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ - α₂ = 1 ∧ IsQuantumComb Sys C₁ ∧ IsQuantumComb Sys C₂ ∧
      C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂

/-- An `n`-slot quantum tester total operator `T = I_F ⊗ Ξ^{(n)}` (`main.tex:313-320, 554-555`). -/
structure IsQuantumTester [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : Prop where
  /-- Positive semidefiniteness. -/
  posSemidef : T.PosSemidef
  /-- Tester causality constraints (`InTesterSubspace`). -/
  causal : InTesterSubspace Sys T
  /-- Trace normalization `Tr(T) = d_{I_1} ... d_{I_n} d_F`. -/
  trace_eq : T.trace = (oddDim Sys : ℂ)

/-- The canonical maximally mixed `n`-slot quantum comb `(1 / d_{test}) • I`. -/
theorem isQuantumComb_maximallyMixed [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] :
    IsQuantumComb Sys (((oddDim Sys : ℂ)⁻¹) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)) := by
  have hodd : (oddDim Sys : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDim_pos Sys).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hr : (0 : ℝ) ≤ (oddDim Sys : ℝ)⁻¹ := by positivity
    have hcast : (((oddDim Sys : ℝ)⁻¹ : ℝ) : ℂ) = (oddDim Sys : ℂ)⁻¹ := by push_cast; rfl
    have hnn : (0 : ℂ) ≤ (oddDim Sys : ℂ)⁻¹ := by
      rw [← hcast, Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
    exact Matrix.PosSemidef.one.smul hnn
  · refine ⟨?_, fun k ↦ by simp [replaceFrom_smul, replaceFrom_one]⟩
    have hr : star ((oddDim Sys : ℂ)⁻¹) = (oddDim Sys : ℂ)⁻¹ := by simp
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hr]
  · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← evenDim_mul_oddDim Sys, Nat.cast_mul]
    field_simp [hodd]

/-- The canonical maximally mixed `n`-slot quantum tester `(1 / d_{comb}) • I`. -/
theorem isQuantumTester_maximallyMixed [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] :
    IsQuantumTester Sys (((evenDim Sys : ℂ)⁻¹) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)) := by
  have heven : (evenDim Sys : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (evenDim_pos Sys).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hr : (0 : ℝ) ≤ (evenDim Sys : ℝ)⁻¹ := by positivity
    have hcast : (((evenDim Sys : ℝ)⁻¹ : ℝ) : ℂ) = (evenDim Sys : ℂ)⁻¹ := by push_cast; rfl
    have hnn : (0 : ℂ) ≤ (evenDim Sys : ℂ)⁻¹ := by
      rw [← hcast, Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
    exact Matrix.PosSemidef.one.smul hnn
  · refine ⟨?_, fun k ↦ by simp [replaceFrom_smul, replaceFrom_one]⟩
    have hr : star ((evenDim Sys : ℂ)⁻¹) = (evenDim Sys : ℂ)⁻¹ := by simp
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hr]
  · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← evenDim_mul_oddDim Sys, Nat.cast_mul]
    field_simp [heven]

/-- Base norm `‖C̃‖_blacklozenge` of an `n`-slot virtual comb (`main.tex:307`). -/
noncomputable def combBaseNorm [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ),
    0 ≤ α₁ ∧ 0 ≤ α₂ ∧ IsQuantumComb Sys C₁ ∧ IsQuantumComb Sys C₂ ∧
      C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ ∧ r = α₁ + α₂ }

theorem combBaseNorm_eq_sInf [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    combBaseNorm Sys C = sInf { r : ℝ | ∃ (α₁ α₂ : ℝ)
      (C₁ C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ),
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ IsQuantumComb Sys C₁ ∧ IsQuantumComb Sys C₂ ∧
        C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ ∧ r = α₁ + α₂ } := by rfl

/-- Comb diamond norm `‖C̃‖_Diamond = sup_T ‖√T C̃ √T‖_1` over all `n`-slot quantum testers
`T = I_F ⊗ Ξ^{(n)}` (`main.tex:311`). -/
noncomputable def combDiamondNorm [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
    IsQuantumTester Sys T ∧ r = (CFC.sqrt T * C * CFC.sqrt T).traceNorm }

theorem combDiamondNorm_eq_sSup [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    combDiamondNorm Sys C = sSup { r : ℝ | ∃ T : Matrix (CombIdx Sys) (CombIdx Sys) ℂ,
      IsQuantumTester Sys T ∧ r = (CFC.sqrt T * C * CFC.sqrt T).traceNorm } := by rfl

theorem isVirtualComb_iff_decomp [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    IsVirtualComb Sys C ↔ ∃ (α₁ α₂ : ℝ) (C₁ C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ),
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ - α₂ = 1 ∧ IsQuantumComb Sys C₁ ∧ IsQuantumComb Sys C₂ ∧
        C = (α₁ : ℂ) • C₁ - (α₂ : ℂ) • C₂ := Iff.rfl

/-- Characterization of `IsVirtualComb`: affine combinations of `n`-slot quantum combs are
precisely the Hermitian comb-subspace operators of trace `evenDim Sys`. -/
theorem isVirtualComb_iff [∀ i, Fintype (Sys i)] [∀ i, DecidableEq (Sys i)]
    [∀ i, Nonempty (Sys i)] (C : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) :
    IsVirtualComb Sys C ↔ InCombSubspace Sys C ∧ C.trace = (evenDim Sys : ℂ) := by
  constructor
  · rintro ⟨α₁, α₂, C₁, C₂, _, _, hdiff, hC₁, hC₂, rfl⟩
    refine ⟨⟨?_, fun k ↦ ?_⟩, ?_⟩
    · have h1 : ((α₁ : ℂ) • C₁).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hC₁.causal.1.eq]
      have h2 : ((α₂ : ℂ) • C₂).IsHermitian := by
        simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, hC₂.causal.1.eq]
      exact h1.sub h2
    · rw [replaceFrom_sub, replaceFrom_smul, replaceFrom_smul, replaceFrom_sub,
        replaceFrom_smul, replaceFrom_smul, hC₁.causal.2 k, hC₂.causal.2 k]
    · simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hC₁.trace_eq, hC₂.trace_eq]
      have hdiffC : (α₁ : ℂ) - (α₂ : ℂ) = 1 := by exact_mod_cast hdiff
      calc
        (α₁ : ℂ) * (evenDim Sys : ℂ) - (α₂ : ℂ) * (evenDim Sys : ℂ)
            = ((α₁ : ℂ) - (α₂ : ℂ)) * (evenDim Sys : ℂ) := by ring
        _ = (evenDim Sys : ℂ) := by rw [hdiffC, one_mul]
  · rintro ⟨hcomb, htr⟩
    let hH := hcomb.1
    let M : ℝ := ∑ i : CombIdx Sys, |hH.eigenvalues i|
    let p : ℝ := max 2 (M * (oddDim Sys : ℝ) + 2)
    have hp1 : 1 < p := by
      have : (2 : ℝ) ≤ p := le_max_left _ _
      linarith
    let S : Matrix (CombIdx Sys) (CombIdx Sys) ℂ :=
      ((p / (oddDim Sys : ℝ) : ℝ) : ℂ) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ)
    have hS_ge : (S - C).PosSemidef ∧ (S + C).PosSemidef := by
      have heig_le : ∀ i : CombIdx Sys, |hH.eigenvalues i| ≤ p / (oddDim Sys : ℝ) := fun i ↦ by
        have h1 : |hH.eigenvalues i| ≤ M :=
          Finset.single_le_sum (f := fun j ↦ |hH.eigenvalues j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have hodd_pos : (0 : ℝ) < oddDim Sys := Nat.cast_pos.mpr (oddDim_pos Sys)
        have h2 : M * (oddDim Sys : ℝ) ≤ p := le_trans (by linarith) (le_max_right _ _)
        rw [le_div_iff₀ hodd_pos]
        exact (mul_le_mul_of_nonneg_right h1 hodd_pos.le).trans h2
      let U : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
      have hUU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
      have hS_diag : S = U * Matrix.diagonal (fun _ ↦ ((p / (oddDim Sys : ℝ) : ℝ) : ℂ)) * Uᴴ := by
        have h1 : Matrix.diagonal (fun _ : CombIdx Sys ↦ ((p / (oddDim Sys : ℝ) : ℝ) : ℂ)) =
            ((p / (oddDim Sys : ℝ) : ℝ) : ℂ) • (1 : Matrix (CombIdx Sys) (CombIdx Sys) ℂ) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      have hC_spec : C = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
          using hH.spectral_theorem
      constructor
      · rw [hS_diag, hC_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
        have hsub :
            Matrix.diagonal (fun _ : CombIdx Sys ↦ ((p / (oddDim Sys : ℝ) : ℝ) : ℂ)) -
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
            Matrix.diagonal (fun i ↦ ((p / (oddDim Sys : ℝ) - hH.eigenvalues i : ℝ) : ℂ)) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [hsub]
        refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
        have hi := (abs_le.mp (heig_le i)).2
        exact Complex.nonneg_iff.mpr
          ⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_im]⟩
      · rw [hS_diag, hC_spec, ← Matrix.add_mul, ← Matrix.mul_add]
        have hadd :
            Matrix.diagonal (fun _ : CombIdx Sys ↦ ((p / (oddDim Sys : ℝ) : ℝ) : ℂ)) +
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
            Matrix.diagonal (fun i ↦ ((p / (oddDim Sys : ℝ) + hH.eigenvalues i : ℝ) : ℂ)) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [hadd]
        refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
        have hi := (abs_le.mp (heig_le i)).1
        exact Complex.nonneg_iff.mpr
          ⟨by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_im]⟩
    have hS_comb : InCombSubspace Sys S := by
      refine ⟨?_, fun k ↦ by
        simp only [S]
        rw [replaceFrom_smul, replaceFrom_one, replaceFrom_smul, replaceFrom_one]⟩
      simp [S, Matrix.IsHermitian, Matrix.conjTranspose_smul]
    have hS_tr : S.trace = (p : ℂ) * (evenDim Sys : ℂ) := by
      have hodd : (oddDim Sys : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDim_pos Sys).ne'
      simp only [S, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← evenDim_mul_oddDim Sys,
        Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hodd]
    let α₁ : ℝ := (p + 1) / 2
    let α₂ : ℝ := (p - 1) / 2
    have hα₁ : 0 < α₁ := by simp only [α₁]; linarith
    have hα₂ : 0 < α₂ := by simp only [α₂]; linarith
    let C₁ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (((2 * α₁)⁻¹ : ℝ) : ℂ) • (S + C)
    let C₂ : Matrix (CombIdx Sys) (CombIdx Sys) ℂ := (((2 * α₂)⁻¹ : ℝ) : ℂ) • (S - C)
    refine ⟨α₁, α₂, C₁, C₂, hα₁.le, hα₂.le, by simp only [α₁, α₂]; ring, ?_, ?_, ?_⟩
    · refine ⟨?_, ⟨?_, fun k ↦ ?_⟩, ?_⟩
      · have hnn : (0 : ℂ) ≤ (((2 * α₁)⁻¹ : ℝ) : ℂ) :=
          Complex.nonneg_iff.mpr
            ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
        exact hS_ge.2.smul hnn
      · simp [C₁, Matrix.IsHermitian, Matrix.conjTranspose_smul, hS_comb.1.eq, hH.eq]
      · simp only [C₁]
        calc
          replaceFrom Sys (2 * k.1 + 1) ((((2 * α₁)⁻¹ : ℝ) : ℂ) • (S + C))
              = (((2 * α₁)⁻¹ : ℝ) : ℂ) • (replaceFrom Sys (2 * k.1 + 1) S +
                  replaceFrom Sys (2 * k.1 + 1) C) := by
                rw [replaceFrom_smul, replaceFrom_add]
          _ = (((2 * α₁)⁻¹ : ℝ) : ℂ) • (replaceFrom Sys (2 * k.1) S +
                replaceFrom Sys (2 * k.1) C) := by rw [hS_comb.2 k, hcomb.2 k]
          _ = replaceFrom Sys (2 * k.1) ((((2 * α₁)⁻¹ : ℝ) : ℂ) • (S + C)) := by
                conv_rhs => rw [replaceFrom_smul, replaceFrom_add]
      · simp only [C₁, Matrix.trace_smul, Matrix.trace_add, hS_tr, htr, smul_eq_mul]
        have hne : (2 * α₁ : ℂ) ≠ 0 := by exact_mod_cast (show 2 * α₁ ≠ 0 by linarith)
        have hnum : (p : ℂ) * (evenDim Sys : ℂ) + (evenDim Sys : ℂ) =
            (2 * α₁ : ℂ) * (evenDim Sys : ℂ) := by
          simp only [α₁]; push_cast; ring
        rw [hnum, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
          inv_mul_cancel₀ hne, one_mul]
    · refine ⟨?_, ⟨?_, fun k ↦ ?_⟩, ?_⟩
      · have hnn : (0 : ℂ) ≤ (((2 * α₂)⁻¹ : ℝ) : ℂ) :=
          Complex.nonneg_iff.mpr
            ⟨by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_im]⟩
        exact hS_ge.1.smul hnn
      · simp [C₂, Matrix.IsHermitian, Matrix.conjTranspose_smul, hS_comb.1.eq, hH.eq]
      · simp only [C₂]
        calc
          replaceFrom Sys (2 * k.1 + 1) ((((2 * α₂)⁻¹ : ℝ) : ℂ) • (S - C))
              = (((2 * α₂)⁻¹ : ℝ) : ℂ) • (replaceFrom Sys (2 * k.1 + 1) S -
                  replaceFrom Sys (2 * k.1 + 1) C) := by
                rw [replaceFrom_smul, replaceFrom_sub]
          _ = (((2 * α₂)⁻¹ : ℝ) : ℂ) • (replaceFrom Sys (2 * k.1) S -
                replaceFrom Sys (2 * k.1) C) := by rw [hS_comb.2 k, hcomb.2 k]
          _ = replaceFrom Sys (2 * k.1) ((((2 * α₂)⁻¹ : ℝ) : ℂ) • (S - C)) := by
                conv_rhs => rw [replaceFrom_smul, replaceFrom_sub]
      · simp only [C₂, Matrix.trace_smul, Matrix.trace_sub, hS_tr, htr, smul_eq_mul]
        have hne : (2 * α₂ : ℂ) ≠ 0 := by exact_mod_cast (show 2 * α₂ ≠ 0 by linarith)
        have hnum : (p : ℂ) * (evenDim Sys : ℂ) - (evenDim Sys : ℂ) =
            (2 * α₂ : ℂ) * (evenDim Sys : ℂ) := by
          simp only [α₂]; push_cast; ring
        rw [hnum, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
          inv_mul_cancel₀ hne, one_mul]
    · ext x y
      simp only [C₁, C₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h1 : (α₁ : ℂ) ≠ 0 := by exact_mod_cast hα₁.ne'
      have h2 : (α₂ : ℂ) ≠ 0 := by exact_mod_cast hα₂.ne'
      field_simp [h1, h2]
      ring

end NSlotCombs

end Papers.arxiv_2602_05828
