module

/- Source paper attribution (adapted work):
   Authors: Ding Lu, Tom Werner, and Zhaojun Bai
   Title: Anderson Acceleration of SCF Iteration and Newton's Method for Solving Nonlinear
     Eigenvector Problems
   Source: arXiv:2611.22819 (v1), https://arxiv.org/abs/2611.22819
   Copyright © 2026 Ding Lu, Tom Werner, and Zhaojun Bai
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor the licensor endorse this formalization. -/

public import Papers.arxiv_2611_22819.NewtonConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Examples and Numerical Model Problems for Unitarily Invariant NEPv

This module formalizes the unitarily invariant parameterization examples (`rmk:parameterization`)
and the analytical properties of the four nonlinear eigenvector problems (NEPv) in Section 4 of
`arXiv:2611.22819v1`:
* Sparse matrix updates, Kohn--Sham charge density, and Rayleigh-quotient / sum-of-trace-ratio
  parameterizations (`rmk:parameterization`).
* Section 4.1: 1D model Kohn--Sham problem (`eq:1dks`), tridiagonal Laplacian positive
  definiteness, Fréchet derivative, and a concrete non-degenerate nonlinear `2 × 2` (`k = 1`)
  instantiation of `Matrix.IsQSPD` and basis-aligned Newton quadratic convergence.
* Section 4.2: Discrete Gross--Pitaevskii NEPv (`eq:gpe`, `eq:gperho`, `eq:gpeder`).
* Section 4.3: Sparse PCA NEPv (`eq:spcanepv`, `eq:spcanepvuip`), its repaired Fréchet derivative,
  and an explicit counterexample refuting the typographical derivative printed in `eq:spcanepvder`.
* Section 4.4: Uniform multidimensional scaling NEPv (`eq:umdsnepv`, `eq:umdsdirectional`).

## Main declarations

* `Matrix.sparseParamRho`, `Matrix.sparseParamHhat`, `Matrix.sparseParam_isUIParam`:
  sparse lower-triangular `IsUIParam` update (`rmk:parameterization`(i)).
* `Matrix.ksGeneralRho`, `Matrix.ksGeneralHam`, `Matrix.ksGeneralHhat`,
  `Matrix.ksGeneral_isUIParam`: charge-density Kohn--Sham `IsUIParam` (`rmk:parameterization`(ii)).
* `Matrix.rayleighParamRho`, `Matrix.rayleighParam_isUIParam`, `Matrix.sumTraceRatioHam`,
  `Matrix.sumTraceRatioHhat`, `Matrix.sumTraceRatio_isUIParam`: Rayleigh-quotient and
  sum-of-trace-ratio `IsUIParam` (`rmk:parameterization`(iii)).
* `Matrix.tridiagLaplacian`, `Matrix.tridiagLaplacian_isHermitian`,
  `Matrix.tridiagLaplacian_posDef`, `Matrix.ks1dRho`, `Matrix.ks1dHam`, `Matrix.ks1dHhat`,
  `Matrix.ks1dHam_isHermitianValued`, `Matrix.ks1dHam_isRightUnitaryInvariant`,
  `Matrix.ks1d_isUIParam`, `Matrix.ks1dHam_hasFDerivAt`, `Matrix.ks1d_finTwo_isQSPD`,
  `Matrix.ks1d_finTwo_newtonOp_bijective`, `Matrix.ks1d_finTwo_newton_local_quadratic_convergence`:
  1D model Kohn--Sham Hamiltonian, derivative, and concrete `Fin 2` `IsQSPD` and Newton
  convergence instantiations.
* `Matrix.gpeRho`, `Matrix.gpeHam`, `Matrix.gpeHhat`, `Matrix.gpeHam_isHermitianValued`,
  `Matrix.gpeHam_isRightUnitaryInvariant`, `Matrix.gpe_isUIParam`, `Matrix.gpeHam_hasFDerivAt`:
  Gross--Pitaevskii NEPv (`eq:gpe`, `eq:gperho`, `eq:gpeder`).
* `Matrix.spcaRho`, `Matrix.spcaHam`, `Matrix.spcaHhat`, `Matrix.spcaHam_isHermitianValued`,
  `Matrix.spcaHam_isRightUnitaryInvariant`, `Matrix.spca_isUIParam`, `Matrix.spcaHam_hasFDerivAt`,
  `Matrix.spcaHam_tex_derivative_counterexample`: Sparse PCA NEPv, repaired derivative, and
  counterexample to the literal `eq:spcanepvder` formula.
* `Matrix.umdsHam`, `Matrix.umdsHam_isHermitianValued`,
  `Matrix.umdsHam_isRightUnitaryInvariant`, `Matrix.umdsHam_hasFDerivAt`:
  uniform multidimensional scaling NEPv (`eq:umdsnepv`, `eq:umdsdirectional`).

## Source correspondence

`local_acceleration_uiNEPv.tex` (`arXiv:2611.22819v1`):
* Section 2.2 (`\label{rmk:parameterization}`): sparse update, charge-density Kohn--Sham,
  Rayleigh-quotient, and sum-of-trace-ratio parameterizations.
* Section 4.1 (`\label{eq:1dks}` and derivative equation): `Matrix.tridiagLaplacian`,
  `Matrix.ks1dHam`, `Matrix.ks1dHam_hasFDerivAt`, `Matrix.ks1d_finTwo_isQSPD`.
* Section 4.2 (`\label{eq:gpe}`, `\label{eq:gperho}`, `\label{eq:gpeder}`): `Matrix.gpeRho`,
  `Matrix.gpeHam`, `Matrix.gpeHam_hasFDerivAt`.
* Section 4.3 (`\label{eq:spcanepv}`, `\label{eq:spcanepvuip}`, `\label{eq:spcanepvder}`):
  `spcaRho`, `spcaHam`, `spcaHam_hasFDerivAt` (using the repaired `(diag(X Xᵀ) + ε² 1_n)^{-3/2}`
  factor in place of the printed `(diag(X) + ε² 1_n)^{-3/2}`), and
  `spcaHam_tex_derivative_counterexample`.
* Section 4.4 (`\label{eq:umdsnepv}`, `\label{eq:umdsdirectional}`): `umdsHam`,
  `umdsHam_hasFDerivAt`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2611_22819

open Matrix

/-! ### Common Private Helpers -/

section Helpers

private def realCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) :
    E →L[ℝ] F :=
  let L : E →ₗ[ℝ] F :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun r x ↦ by rw [RingHom.id_apply, hsmul] }
  { L with cont := LinearMap.continuous_of_finiteDimensional L }

@[simp]
private lemma realCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (x : E) :
    realCLM f hadd hsmul x = f x :=
  rfl

private def transposeRectCLM (n k : ℕ) :
    Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin k) (Fin n) ℝ :=
  realCLM transpose transpose_add transpose_smul

@[simp]
private lemma transposeRectCLM_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    transposeRectCLM n k X = Xᵀ := rfl

private def mulRectCLM {𝕜 : Type*} [RCLike 𝕜] (l m r : ℕ) :
    Matrix (Fin l) (Fin m) 𝕜 →L[ℝ] Matrix (Fin m) (Fin r) 𝕜 →L[ℝ]
      Matrix (Fin l) (Fin r) 𝕜 :=
  realCLM
    (fun A ↦ realCLM (fun B ↦ A * B) (Matrix.mul_add A) (fun c B ↦ by simp [Matrix.mul_smul]))
    (fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul])
    (fun c A ↦ by ext B i j; simp [Matrix.smul_mul])

@[simp]
private lemma mulRectCLM_apply {𝕜 : Type*} [RCLike 𝕜] {l m r : ℕ}
    (A : Matrix (Fin l) (Fin m) 𝕜) (B : Matrix (Fin m) (Fin r) 𝕜) :
    mulRectCLM l m r A B = A * B := rfl

private def diagEntryCLM {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] (Fin n → 𝕜) :=
  realCLM (fun A i ↦ A i i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma mul_transpose_unitary {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q ∈ unitaryGroup (Fin k) ℝ) :
    (X * Q) * (X * Q)ᵀ = X * Xᵀ := by
  have hQmul : Q * Qᵀ = 1 := by
    simpa [conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp hQ
  calc (X * Q) * (X * Q)ᵀ
      = X * (Q * Qᵀ) * Xᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = X * Xᵀ := by rw [hQmul, Matrix.mul_one]

private lemma isHermitian_diagonal_real {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.diagonal v).IsHermitian := by
  rw [isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

private lemma isHermitian_diagonal_ofReal {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : Fin n → ℝ) :
    (Matrix.diagonal fun i ↦ (v i : 𝕜)).IsHermitian := by
  rw [isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint, RCLike.star_def]

private lemma mul_transpose_diag_comm {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    (A * Bᵀ) i i = (B * Aᵀ) i i := by
  simp only [Matrix.mul_apply, transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hasFDerivAt_mul_transpose_diag {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) :
    HasFDerivAt (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ (Y * Yᵀ) i i)
      (realCLM (fun E ↦ 2 * (E * Xᵀ) i i)
        (fun E₁ E₂ ↦ by simp [Matrix.add_mul, mul_add])
        (fun r E ↦ by
          simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          ring)) X := by
  have hprod :=
    ((mulRectCLM (𝕜 := ℝ) n k n).hasFDerivAt.comp X (hasFDerivAt_id X)).clm_apply
      (transposeRectCLM n k).hasFDerivAt
  have hdiag := (diagEntryCLM (𝕜 := ℝ) n).hasFDerivAt.comp X hprod
  have heval := (ContinuousLinearMap.proj i).hasFDerivAt.comp X hdiag
  refine heval.congr_fderiv ?_
  ext E
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    add_apply, realCLM_apply, diagEntryCLM, mulRectCLM, transposeRectCLM]
  change (X * Eᵀ + E * Xᵀ) i i = 2 * (E * Xᵀ) i i
  rw [Matrix.add_apply, mul_transpose_diag_comm X E i]
  ring

end Helpers

/-! ### Example `rmk:parameterization`: Three UI-Parameterization Families -/

section ParameterizationExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Sparse UI-parameterization map `ρ(X)` collecting entries of `B X` at pattern `patt`
(`rmk:parameterization`(i)). -/
def sparseParamRho {n k p : ℕ}
    (B : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (patt : Fin p → Fin n × Fin n) (X : Matrix (Fin n) (Fin k) 𝕜) : Fin p → 𝕜 :=
  fun m ↦ B X (patt m).1 (patt m).2

/-- Reconstruction map `Hhat(y)` updating constant `A` at lower-triangular sparsity pattern `patt`
with entries `y`, symmetrized into a Hermitian matrix (`rmk:parameterization`(i)). -/
def sparseParamHhat {n p : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (patt : Fin p → Fin n × Fin n)
    (y : Fin p → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  A + Matrix.of fun i j ↦
    if j < i then ∑ m : Fin p, if patt m = (i, j) then y m else 0
    else if i < j then ∑ m : Fin p, if patt m = (j, i) then star (y m) else 0
    else ∑ m : Fin p, if patt m = (i, i) then ((RCLike.re (y m) : ℝ) : 𝕜) else 0

/-- **Remark `rmk:parameterization`(i)**: if `A` is Hermitian, `B` is Hermitian-valued and right
unitarily invariant with lower-triangular entries supported on an injective lower-triangular
pattern `patt`, then `(sparseParamRho B patt, sparseParamHhat A patt)` is a unitarily invariant
parameterization of `fun X ↦ A + B X`. -/
theorem sparseParam_isUIParam {n k p : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {B : Matrix (Fin n) (Fin k) 𝕜 → Matrix (Fin n) (Fin n) 𝕜}
    (hB_herm : IsHermitianValued B) (hB_inv : IsRightUnitaryInvariant B)
    {patt : Fin p → Fin n × Fin n} (hpatt_inj : Function.Injective patt)
    (hB_supp : ∀ X (i j : Fin n), j ≤ i → (i, j) ∉ Set.range patt → B X i j = 0) :
    IsUIParam (fun X ↦ A + B X) (sparseParamRho B patt) (sparseParamHhat A patt) := by
  rw [isUIParam_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro X _ Q hQ
    ext m
    simp [sparseParamRho, hB_inv X Q hQ]
  · intro y
    refine hA.add ?_
    ext i j
    simp only [conjTranspose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp only [hij, hnot, ↓reduceIte, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    · simp only [lt_irrefl, ↓reduceIte, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp [RCLike.star_def, RCLike.conj_ofReal]
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      simp only [hji, hnot, ↓reduceIte, star_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
  · intro X _
    have hBX : (B X).IsHermitian := (isHermitianValued_iff B).mp hB_herm X
    congr 1
    ext i j
    simp only [Matrix.of_apply, sparseParamRho]
    have hsum_entry : ∀ a b : Fin n, b ≤ a →
        (∑ m : Fin p, if patt m = (a, b) then B X (patt m).1 (patt m).2 else 0) = B X a b := by
      intro a b hba
      by_cases hmem : (a, b) ∈ Set.range patt
      · obtain ⟨m₀, hm₀⟩ := hmem
        have hsum_eq : (∑ m : Fin p, if patt m = (a, b) then B X (patt m).1 (patt m).2 else 0) =
            ∑ m : Fin p, if m = m₀ then B X a b else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : m = m₀
          · subst hm; simp [hm₀]
          · have hne : patt m ≠ (a, b) := fun h ↦ hm (hpatt_inj (h.trans hm₀.symm))
            simp [hm, hne]
        rw [hsum_eq, Finset.sum_ite_eq']
        simp
      · have hzero : ∀ m : Fin p, patt m ≠ (a, b) := fun m h ↦ hmem ⟨m, h⟩
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
        exact (hB_supp X a b hba hmem).symm
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp only [hji, ↓reduceIte]
      exact (hsum_entry i j hji.le).symm
    · simp only [lt_irrefl, ↓reduceIte]
      have hself : star (B X j j) = B X j j := by
        simpa [conjTranspose_apply] using congrFun (congrFun hBX.eq j) j
      have him : RCLike.im (B X j j) = 0 := by
        have := congrArg RCLike.im hself
        simp only [RCLike.star_def, RCLike.conj_im] at this
        linarith
      have hre : ((RCLike.re (B X j j) : ℝ) : 𝕜) = B X j j := by
        apply RCLike.ext <;> simp [him]
      by_cases hmem : (j, j) ∈ Set.range patt
      · obtain ⟨m₀, hm₀⟩ := hmem
        have hsum_eq : (∑ m : Fin p,
            if patt m = (j, j) then ((RCLike.re (B X (patt m).1 (patt m).2) : ℝ) : 𝕜) else 0) =
            ∑ m : Fin p, if m = m₀ then B X j j else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : m = m₀
          · subst hm; simp [hm₀, hre]
          · have hne : patt m ≠ (j, j) := fun h ↦ hm (hpatt_inj (h.trans hm₀.symm))
            simp [hm, hne]
        rw [hsum_eq, Finset.sum_ite_eq']
        simp
      · have hzero : ∀ m : Fin p, patt m ≠ (j, j) := fun m h ↦ hmem ⟨m, h⟩
        simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
        exact hB_supp X j j le_rfl hmem
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp only [hnot, hij, ↓reduceIte]
      have hs := congrArg star (hsum_entry j i hij.le)
      rw [star_sum] at hs
      have hs' : (∑ m : Fin p, if patt m = (j, i) then star (B X (patt m).1 (patt m).2) else 0) =
          star (B X j i) := by
        convert hs using 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp
      rw [hs']
      simpa [conjTranspose_apply] using (congrFun (congrFun hBX.eq i) j).symm

/-- Charge-density parameterization `ρ(X) = diag(X Xᵀ)` for Kohn--Sham NEPv
(`rmk:parameterization`(ii)). -/
def ksGeneralRho {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Fin n → ℝ :=
  fun i ↦ (X * Xᵀ) i i

/-- General Kohn--Sham Hamiltonian
`H(X) = A + Diag(L^\dag ρ(X)) + Diag(μ_xc(ρ(X))ᵀ 1)` (`rmk:parameterization`(ii)). -/
def ksGeneralHam {n k : ℕ} (A Lpinv : Matrix (Fin n) (Fin n) ℝ)
    (μ_xc : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + Matrix.diagonal (Lpinv *ᵥ ksGeneralRho X) +
    Matrix.diagonal ((μ_xc (ksGeneralRho X))ᵀ *ᵥ (fun _ ↦ 1))

/-- Charge-density parameterized Kohn--Sham reconstruction `Hhat(y)`
(`rmk:parameterization`(ii)). -/
def ksGeneralHhat {n : ℕ} (A Lpinv : Matrix (Fin n) (Fin n) ℝ)
    (μ_xc : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + Matrix.diagonal (Lpinv *ᵥ y) + Matrix.diagonal ((μ_xc y)ᵀ *ᵥ (fun _ ↦ 1))

/-- **Remark `rmk:parameterization`(ii)**: for symmetric `A`, `(ksGeneralRho, ksGeneralHhat)` is a
unitarily invariant parameterization of `ksGeneralHam`. -/
theorem ksGeneral_isUIParam {n k : ℕ} {A Lpinv : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (μ_xc : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    IsUIParam (ksGeneralHam (k := k) A Lpinv μ_xc) ksGeneralRho (ksGeneralHhat A Lpinv μ_xc) := by
  rw [isUIParam_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro X _ Q hQ
    ext i
    dsimp [ksGeneralRho]
    rw [mul_transpose_unitary X hQ]
  · intro y
    exact (hA.add (isHermitian_diagonal_real _)).add (isHermitian_diagonal_real _)
  · intro _ _
    rfl

/-- Rayleigh-quotient parameterization `ρ_j(X) = tr(Xᴴ M_j X)` (`rmk:parameterization`(iii)). -/
def rayleighParamRho {n k p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) : Fin p → 𝕜 :=
  fun j ↦ (Xᴴ * M j * X).trace

/-- Every Rayleigh quotient `tr(Xᴴ M_j X)` is right unitarily invariant
(`rmk:parameterization`(iii)). -/
theorem rayleighParamRho_mul_unitary {n k p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) {Q : Matrix (Fin k) (Fin k) 𝕜}
    (hQ : Q ∈ unitaryGroup (Fin k) 𝕜) :
    rayleighParamRho M (X * Q) = rayleighParamRho M X := by
  have hQmul : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  ext j
  simp only [rayleighParamRho, conjTranspose_mul]
  calc (Qᴴ * Xᴴ * M j * (X * Q)).trace
      = (Qᴴ * (Xᴴ * M j * X * Q)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * M j * X * Q) * Qᴴ).trace := trace_mul_comm Qᴴ _
    _ = (Xᴴ * M j * X * (Q * Qᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Xᴴ * M j * X).trace := by rw [hQmul, Matrix.mul_one]

/-- **Remark `rmk:parameterization`(iii)**: any Hamiltonian `X ↦ Hhat (rayleighParamRho M X)` with
Hermitian-valued `Hhat` admits `rayleighParamRho M` as a unitarily invariant parameterization. -/
theorem rayleighParam_isUIParam {n k p : ℕ} (M : Fin p → Matrix (Fin n) (Fin n) 𝕜)
    (Hhat : (Fin p → 𝕜) → Matrix (Fin n) (Fin n) 𝕜)
    (hHhat : ∀ y, (Hhat y).IsHermitian) :
    IsUIParam (fun X : Matrix (Fin n) (Fin k) 𝕜 ↦ Hhat (rayleighParamRho M X))
      (rayleighParamRho M) Hhat := by
  rw [isUIParam_iff]
  exact ⟨fun X _ Q hQ ↦ rayleighParamRho_mul_unitary M X hQ, hHhat, fun _ _ ↦ rfl⟩

/-- Representative sum-of-trace-ratio Hamiltonian (`rmk:parameterization`(iii)):
`H(X) = (1 / ρ₂(X)) • M₁ - (ρ₁(X) / ρ₂(X)²) • M₂ + M₃`,
where `ρ_j(X) = tr(Xᴴ M_j X)`. -/
def sumTraceRatioHam {n k : ℕ} (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  ((Xᴴ * M₂ * X).trace)⁻¹ • M₁ -
    ((Xᴴ * M₁ * X).trace / ((Xᴴ * M₂ * X).trace) ^ 2) • M₂ + M₃

/-- Real-projected reconstruction `Hhat(y)` for `sumTraceRatioHam`, Hermitian for all
`y : Fin 2 → 𝕜` (`rmk:parameterization`(iii)). -/
def sumTraceRatioHhat {n : ℕ} (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) 𝕜)
    (y : Fin 2 → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  (((RCLike.re (y 1) : ℝ) : 𝕜))⁻¹ • M₁ -
    (((RCLike.re (y 0) : ℝ) : 𝕜) / ((RCLike.re (y 1) : ℝ) : 𝕜) ^ 2) • M₂ + M₃

private lemma trace_conjTranspose_mul_hermitian_eq_re {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) (X : Matrix (Fin n) (Fin k) 𝕜) :
    ((RCLike.re (Xᴴ * M * X).trace : ℝ) : 𝕜) = (Xᴴ * M * X).trace := by
  have hH : (Xᴴ * M * X).IsHermitian := isHermitian_conjTranspose_mul_mul X hM
  have hstar : star (Xᴴ * M * X).trace = (Xᴴ * M * X).trace := by
    rw [← trace_conjTranspose, hH.eq]
  have him : RCLike.im (Xᴴ * M * X).trace = 0 := by
    have := congrArg RCLike.im hstar
    simp only [RCLike.star_def, RCLike.conj_im] at this
    linarith
  apply RCLike.ext <;> simp [him]

/-- **Remark `rmk:parameterization`(iii), sum-of-trace-ratio**: for Hermitian `M₁, M₂, M₃`,
`(rayleighParamRho ![M₁, M₂], sumTraceRatioHhat M₁ M₂ M₃)` is a unitarily invariant
parameterization of `sumTraceRatioHam M₁ M₂ M₃`. -/
theorem sumTraceRatio_isUIParam {n k : ℕ} {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) 𝕜}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hM₃ : M₃.IsHermitian) :
    IsUIParam (sumTraceRatioHam (k := k) M₁ M₂ M₃) (rayleighParamRho ![M₁, M₂])
      (sumTraceRatioHhat M₁ M₂ M₃) := by
  rw [isUIParam_iff]
  refine ⟨fun X _ Q hQ ↦ rayleighParamRho_mul_unitary ![M₁, M₂] X hQ, ?_, ?_⟩
  · intro y
    have hsmul : ∀ (r : ℝ) {A : Matrix (Fin n) (Fin n) 𝕜}, A.IsHermitian →
        ((r : 𝕜) • A).IsHermitian := fun r A hA ↦ by
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal, hA.eq]
    have h1 : (((RCLike.re (y 1) : ℝ)⁻¹ : ℝ) : 𝕜) • M₁ =
        (((RCLike.re (y 1) : ℝ) : 𝕜))⁻¹ • M₁ := by
      rw [RCLike.ofReal_inv]
    have h2 : (((RCLike.re (y 0) / (RCLike.re (y 1)) ^ 2 : ℝ) : 𝕜)) • M₂ =
        (((RCLike.re (y 0) : ℝ) : 𝕜) / ((RCLike.re (y 1) : ℝ) : 𝕜) ^ 2) • M₂ := by
      push_cast; rfl
    dsimp [sumTraceRatioHhat]
    rw [← h1, ← h2]
    exact ((hsmul _ hM₁).sub (hsmul _ hM₂)).add hM₃
  · intro X _
    simp only [sumTraceRatioHam, sumTraceRatioHhat, rayleighParamRho, Matrix.cons_val_zero,
      Matrix.cons_val_one, trace_conjTranspose_mul_hermitian_eq_re hM₁ X,
      trace_conjTranspose_mul_hermitian_eq_re hM₂ X]

/-- Explicit nonzero-denominator rewriting lemma for `sumTraceRatioHam`. -/
theorem sumTraceRatioHam_eq_div_of_trace_ne_zero {n k : ℕ}
    (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) 𝕜) (X : Matrix (Fin n) (Fin k) 𝕜)
    (_hρ₂ : (Xᴴ * M₂ * X).trace ≠ 0) :
    sumTraceRatioHam M₁ M₂ M₃ X =
      ((1 : 𝕜) / (Xᴴ * M₂ * X).trace) • M₁ -
        ((Xᴴ * M₁ * X).trace / ((Xᴴ * M₂ * X).trace) ^ 2) • M₂ + M₃ := by
  simp [sumTraceRatioHam, one_div]

end ParameterizationExamples

/-! ### Section 4.1: 1D Model Kohn--Sham Problem -/

section ModelKohnSham

/-- The `n × n` tridiagonal discrete 1D Laplacian `tridiag(-1, 2, -1)`. -/
def tridiagLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- `tridiagLaplacian n` is symmetric (Hermitian over `ℝ`). -/
theorem tridiagLaplacian_isHermitian (n : ℕ) : (tridiagLaplacian n).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, tridiagLaplacian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

private lemma dotProduct_tridiagLaplacian_mulVec (m : ℕ) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (tridiagLaplacian (m + 1)) *ᵥ x =
      (x 0) ^ 2 + (∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2) + (x (Fin.last m)) ^ 2 := by
  have hdiag : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), tridiagLaplacian (m + 1) i j * x j) =
        2 * x i - (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : i.1 + 1 < m + 1 then x ⟨i.1 + 1, h⟩ else 0) := by
    intro i
    have hsplit : (∑ j : Fin (m + 1), tridiagLaplacian (m + 1) i j * x j) =
        (∑ j : Fin (m + 1), if j = i then 2 * x j else 0) -
        (∑ j : Fin (m + 1), if j.1 + 1 = i.1 then x j else 0) -
        (∑ j : Fin (m + 1), if i.1 + 1 = j.1 then x j else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [tridiagLaplacian]
      split_ifs with h1 h2 h3 h4 <;> try omega
      all_goals ring
    rw [hsplit]
    congr 1
    · congr 1
      · rw [Finset.sum_ite_eq']
        simp
      · split_ifs with h0
        · have huniq : ∀ j : Fin (m + 1),
              (if j.1 + 1 = i.1 then x j else 0) =
                if j = ⟨i.1 - 1, by omega⟩ then x ⟨i.1 - 1, by omega⟩ else 0 := by
            intro j
            by_cases hj : j = ⟨i.1 - 1, by omega⟩
            · subst hj
              have hval : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).1 + 1 = i.1 := by dsimp; omega
              simp [hval]
            · have hne : j.1 + 1 ≠ i.1 := fun heq ↦ hj (Fin.ext (by dsimp; omega))
              simp [hj, hne]
          simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · have hzero : ∀ j : Fin (m + 1), j.1 + 1 ≠ i.1 := fun j heq ↦ by omega
          simp [hzero]
    · split_ifs with hm
      · have huniq : ∀ j : Fin (m + 1),
            (if i.1 + 1 = j.1 then x j else 0) =
              if j = ⟨i.1 + 1, hm⟩ then x ⟨i.1 + 1, hm⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨i.1 + 1, hm⟩
          · subst hj; simp
          · have hne : i.1 + 1 ≠ j.1 := fun heq ↦ hj (Fin.ext (by dsimp; exact heq.symm))
            simp [hj, hne]
        simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · have hzero : ∀ j : Fin (m + 1), i.1 + 1 ≠ j.1 := fun j heq ↦ by omega
        simp [hzero]
  simp_rw [dotProduct, Matrix.mulVec, dotProduct, hdiag, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hterm1 : (∑ i : Fin (m + 1), x i * (2 * x i)) =
      (x 0) ^ 2 + (∑ i : Fin m, (x i.castSucc) ^ 2) +
        (∑ i : Fin m, (x i.succ) ^ 2) + (x (Fin.last m)) ^ 2 := by
    have hsq : ∀ i : Fin (m + 1), x i * (2 * x i) = 2 * (x i) ^ 2 := fun i ↦ by ring
    simp_rw [hsq, ← Finset.mul_sum]
    have h1 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (x i) ^ 2)
    have h2 := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (x i) ^ 2)
    linarith
  have hterm2 : (∑ i : Fin (m + 1), x i * if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) =
      ∑ i : Fin m, x i.succ * x i.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : 0 < i.succ.1 := Nat.succ_pos i.1
    rw [dite_eq_left_of_eq_true (eq_true hpos)]
    rfl
  have hterm3 : (∑ i : Fin (m + 1), x i * if h : i.1 + 1 < m + 1 then x ⟨i.1 + 1, h⟩ else 0) =
      ∑ i : Fin m, x i.castSucc * x i.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last m).1 + 1 < m + 1 := by simp
    simp only [hlast, ↓reduceDIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : i.castSucc.1 + 1 < m + 1 := by simp [i.2]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    rfl
  have hsq_diff : (∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2) =
      (∑ i : Fin m, (x i.castSucc) ^ 2) + (∑ i : Fin m, (x i.succ) ^ 2) -
        2 * ∑ i : Fin m, x i.castSucc * x i.succ := by
    have hsub : ∀ i : Fin m, (x i.castSucc - x i.succ) ^ 2 =
        (x i.castSucc) ^ 2 + (x i.succ) ^ 2 - 2 * (x i.castSucc * x i.succ) := fun i ↦ by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h23 : (∑ i : Fin m, x i.succ * x i.castSucc) = ∑ i : Fin m, x i.castSucc * x i.succ :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hterm1, hterm2, hterm3, h23, hsq_diff]
  ring

/-- `tridiagLaplacian n` is positive definite for every `n : ℕ`. -/
theorem tridiagLaplacian_posDef (n : ℕ) : (tridiagLaplacian n).PosDef := by
  refine ⟨tridiagLaplacian_isHermitian n, fun x hx ↦ ?_⟩
  cases n with
  | zero => exact absurd (Subsingleton.elim x 0) hx
  | succ m =>
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * tridiagLaplacian (m + 1) i j * xj) =
          (x : Fin (m + 1) → ℝ) ⬝ᵥ
            (tridiagLaplacian (m + 1)) *ᵥ (x : Fin (m + 1) → ℝ) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp [zero_mul])]
      have hinner : ∀ i : Fin (m + 1),
          (x.sum fun j xj ↦ star (x i) * tridiagLaplacian (m + 1) i j * xj) =
            ∑ j : Fin (m + 1), x i * tridiagLaplacian (m + 1) i j * x j := fun i ↦ by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp_rw [star_trivial]
      simp_rw [hinner, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, dotProduct_tridiagLaplacian_mulVec]
    have hnonneg : 0 ≤ ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    by_contra! hle
    have hx0 : x 0 = 0 := by
      have : (x 0) ^ 2 ≤ 0 := by linarith [sq_nonneg (x (Fin.last m))]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hdiff0 : ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 = 0 := by
      have : ∑ i : Fin m, (x i.castSucc - x i.succ) ^ 2 ≤ 0 := by
        linarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))]
      exact le_antisymm this hnonneg
    have hstep : ∀ i : Fin m, x i.castSucc = x i.succ := by
      intro i
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hdiff0 i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hxall : ∀ j : Fin (m + 1), x j = 0 := by
      intro j
      induction j using Fin.induction with
      | zero => exact hx0
      | succ i ih => rw [← hstep i]; exact ih
    exact hx (Finsupp.ext hxall)

/-- Charge-density parameterization `ρ(X) = diag(X Xᵀ)` for the 1D model Kohn--Sham problem
(`eq:1dks`). -/
def ks1dRho {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Fin n → ℝ :=
  fun i ↦ (X * Xᵀ) i i

/-- 1D model Kohn--Sham Hamiltonian `H(X) = L + γ Diag(L⁻¹ diag(X Xᵀ))` (`eq:1dks`). -/
def ks1dHam {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  L + γ • Matrix.diagonal (L⁻¹ *ᵥ ks1dRho X)

/-- Parameterized 1D model Kohn--Sham Hamiltonian `Hhat(y) = L + γ Diag(L⁻¹ y)` (`eq:1dks`). -/
def ks1dHhat {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  L + γ • Matrix.diagonal (L⁻¹ *ᵥ y)

/-- `ks1dHam L γ` is symmetric (Hermitian) whenever `L` is Hermitian (`eq:1dks`). -/
theorem ks1dHam_isHermitianValued {n k : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (γ : ℝ) : IsHermitianValued (ks1dHam (k := k) L γ) := by
  rw [isHermitianValued_iff]
  intro X
  exact hL.add (by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_diagonal_real _).eq])

/-- `ks1dHam L γ` is right unitarily invariant (`eq:1dks`). -/
theorem ks1dHam_isRightUnitaryInvariant {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    IsRightUnitaryInvariant (ks1dHam (k := k) L γ) := by
  rw [isRightUnitaryInvariant_iff]
  intro X Q hQ
  have hrho : ks1dRho (X * Q) = ks1dRho X := by
    ext i
    dsimp [ks1dRho]
    rw [mul_transpose_unitary X hQ]
  simp [ks1dHam, hrho]

/-- `(ks1dRho, ks1dHhat L γ)` is a unitarily invariant parameterization of `ks1dHam L γ`
(`eq:1dks`). -/
theorem ks1d_isUIParam {n k : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian)
    (γ : ℝ) :
    IsUIParam (ks1dHam (k := k) L γ) ks1dRho (ks1dHhat L γ) := by
  rw [isUIParam_iff]
  refine ⟨fun X _ Q hQ ↦ ?_, fun y ↦ ?_, fun _ _ ↦ rfl⟩
  · ext i; dsimp [ks1dRho]; rw [mul_transpose_unitary X hQ]
  · exact hL.add (by
      rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_diagonal_real _).eq])

/-- Continuous linear map representing the Fréchet derivative `D H(X)[E]` of `ks1dHam L γ`. -/
def ks1dDerivCLM {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let LM : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun E ↦ (2 * γ) • Matrix.diagonal (L⁻¹ *ᵥ fun i ↦ (E * Xᵀ) i i)
      map_add' := fun E₁ E₂ ↦ by
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
            Matrix.mulVec, dotProduct, Matrix.add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        · simp [Matrix.diagonal, h]
      map_smul' := fun r E ↦ by
        ext i j
        by_cases h : i = j
        · subst h
          simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
            Matrix.mulVec, dotProduct, Matrix.smul_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        · simp [Matrix.diagonal, h] }
  { LM with cont := LinearMap.continuous_of_finiteDimensional LM }

@[simp]
theorem ks1dDerivCLM_apply {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (X E : Matrix (Fin n) (Fin k) ℝ) :
    ks1dDerivCLM L γ X E = (2 * γ) • Matrix.diagonal (L⁻¹ *ᵥ fun i ↦ (E * Xᵀ) i i) :=
  rfl

/-- Exact Fréchet derivative of `ks1dHam L γ` (Section 4.1 equation):
`D H(X)[E] = 2 γ Diag(L⁻¹ diag(E Xᵀ))`. -/
theorem ks1dHam_hasFDerivAt {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    HasFDerivAt (ks1dHam L γ) (ks1dDerivCLM L γ X) X := by
  have hrho := hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_mul_transpose_diag X i
  let A_lin : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    realCLM (fun v ↦ γ • Matrix.diagonal (L⁻¹ *ᵥ v))
      (fun u v ↦ by
        ext i j
        by_cases h : i = j
        · subst h
          simp [Matrix.mulVec_add, Matrix.diagonal_apply_eq, mul_add]
        · simp [Matrix.diagonal, h])
      (fun r v ↦ by
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
            Matrix.mulVec_smul]
          simp [mul_left_comm]
        · simp [Matrix.diagonal, h])
  refine ((A_lin.hasFDerivAt.comp X hrho).const_add L).congr_fderiv ?_
  ext E i j
  change (γ • Matrix.diagonal (L⁻¹ *ᵥ fun r ↦ 2 * (E * Xᵀ) r r)) i j =
    (ks1dDerivCLM L γ X E) i j
  rw [ks1dDerivCLM_apply]
  by_cases h : i = j
  · subst h
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  · simp [Matrix.diagonal, h]

/-- Evaluation of `fderiv ℝ (ks1dHam L γ) X E`. -/
theorem ks1dHam_fderiv_apply {n k : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (X E : Matrix (Fin n) (Fin k) ℝ) :
    fderiv ℝ (ks1dHam L γ) X E =
      (2 * γ) • Matrix.diagonal (L⁻¹ *ᵥ fun i ↦ (E * Xᵀ) i i) := by
  rw [(ks1dHam_hasFDerivAt L γ X).fderiv, ks1dDerivCLM_apply]

/-- Concrete non-degenerate nonlinear `2 × 2` (`k = 1`, `γ = 1`) instantiation of `Matrix.IsQSPD`
for the 1D model Kohn--Sham Hamiltonian `ks1dHam (tridiagLaplacian 2) 1` at
`X_star = (1 / √2) [1; 1]`, `X_perp = (1 / √2) [1; -1]`, `Λ_star = Diag(3 / 2)`, where
`qspdOp` evaluates to `(7 / 3) • Z`. -/
theorem ks1d_finTwo_isQSPD :
    let L₂ := tridiagLaplacian 2
    let X_star : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![1]]
    let X_perp : Matrix (Fin 2) (Fin (2 - 1)) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![-1]]
    let Λ_star : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3 / 2]
    IsQSPD (by decide : 0 < 1) (by decide : 1 < 2) (ks1dHam L₂ 1)
      (ks1dHam_isHermitianValued (tridiagLaplacian_isHermitian 2) 1) X_star X_perp Λ_star := by
  dsimp only
  set L₂ : Matrix (Fin 2) (Fin 2) ℝ := tridiagLaplacian 2
  set X_star : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![1]]
  set X_perp : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![-1]]
  set Λ_star : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3 / 2]
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv_sqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hsqrt2, one_div]
  have hinv_eq : L₂⁻¹ = (1 / 3 : ℝ) • Matrix.of ![![2, 1], ![1, 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L₂, tridiagLaplacian, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hHX_eq : ks1dHam L₂ 1 X_star = Matrix.of ![![5 / 2, -1], ![-1, 5 / 2]] := by
    have hrho : ks1dRho X_star = ![1 / 2, 1 / 2] := by
      ext i
      fin_cases i <;>
        simp [ks1dRho, X_star, Matrix.mul_apply, hinv_sqrt2]
    rw [ks1dHam, hrho, hinv_eq]
    ext i j
    dsimp [L₂, tridiagLaplacian]
    fin_cases i <;> fin_cases j
    · simp; norm_num
    · simp
    · simp
    · simp; norm_num
  have hHX_symm : (ks1dHam L₂ 1 X_star).IsSymm := by
    rw [hHX_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hHX_herm : (ks1dHam L₂ 1 X_star).IsHermitian := isHermitian_iff_isSymm.mpr hHX_symm
  have htr : (ks1dHam L₂ 1 X_star).trace = 5 := by
    rw [hHX_eq]; simp [Matrix.trace_fin_two]
  have hdet : (ks1dHam L₂ 1 X_star).det = 21 / 4 := by
    rw [hHX_eq]; simp [Matrix.det_fin_two]; norm_num
  have hmin : hHX_herm.minEigenvalue = 3 / 2 := by
    have h := minEigenvalue_fin_two_of_isSymm hHX_symm
    rw [htr, hdet] at h
    have h4 : (5 : ℝ) ^ 2 - 4 * (21 / 4) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)] at h
    linarith
  have hmax : hHX_herm.maxEigenvalue = 7 / 2 := by
    have h := maxEigenvalue_fin_two_of_isSymm hHX_symm
    rw [htr, hdet] at h
    have h4 : (5 : ℝ) ^ 2 - 4 * (21 / 4) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)] at h
    linarith
  have hX_st : X_star ∈ stiefelSet ℝ 2 1 := by
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, X_star, hinv_sqrt2]
    norm_num
  have hXp_st : X_perp ∈ stiefelSet ℝ 2 1 := by
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, X_perp, hinv_sqrt2]
    norm_num
  have h_orth : X_starᴴ * X_perp = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [X_star, X_perp, Matrix.mul_apply, Fin.sum_univ_two]
  have h_proj : X_star * X_starᴴ + X_perp * X_perpᴴ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;>
      dsimp [X_star, X_perp]
    · simp only [one_div, mul_one, map_inv₀, conj_trivial, one_apply_eq]
      rw [hinv_sqrt2]; norm_num
    · simp
    · simp
    · simp only [one_div, mul_one, map_inv₀, conj_trivial, mul_neg, neg_mul, neg_neg,
        one_apply_eq]
      rw [hinv_sqrt2]; norm_num
  have hHX_mul_X : ks1dHam L₂ 1 X_star * X_star = X_star * Λ_star := by
    rw [hHX_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_star, Λ_star, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hXAX : X_starᴴ * ks1dHam L₂ 1 X_star * X_star = Λ_star := by
    rw [Matrix.mul_assoc, hHX_mul_X, ← Matrix.mul_assoc,
      conjTranspose_mul_self_of_mem_stiefelSet hX_st, Matrix.one_mul]
  have hΛ_herm : Λ_star.IsHermitian := isHermitian_diagonal_real _
  have h_lowest : IsLowestNEPvSol (ks1dHam L₂ 1)
      (ks1dHam_isHermitianValued (tridiagLaplacian_isHermitian 2) 1) X_star Λ_star := by
    rw [isLowestNEPvSol_iff]
    refine ⟨⟨hX_st, by rw [hXAX, hHX_mul_X], by decide,
      isHermitian_conjTranspose_mul_mul X_star (ks1dHam_isHermitianValued
        (tridiagLaplacian_isHermitian 2) 1 X_star), fun i ↦ ?_⟩, hXAX.symm⟩
    fin_cases i
    have hcongr := IsHermitian.eigenvaluesInc_congr hXAX
      (isHermitian_conjTranspose_mul_mul X_star hHX_herm) hΛ_herm
    have hdiag0 := IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (k := 1) (d := ![3 / 2])
      (fun a b _ ↦ by fin_cases a; fin_cases b; exact le_rfl) hΛ_herm ⟨0, by simp⟩
    rw [hcongr]
    change hΛ_herm.eigenvaluesInc ⟨0, by simp⟩ = _
    rw [hdiag0]
    simpa [IsHermitian.minEigenvalue_def] using hmin.symm
  have h_gap : IsHermitian.eigengap
      (ks1dHam_isHermitianValued (tridiagLaplacian_isHermitian 2) 1 X_star)
      (by decide : 0 < 1) (by decide : 1 < 2) := by
    rw [IsHermitian.eigengap_def]
    have h0 : hHX_herm.eigenvaluesInc ⟨0, by decide⟩ = 3 / 2 := by
      simpa [IsHermitian.minEigenvalue_def] using hmin
    have h1 : hHX_herm.eigenvaluesInc ⟨1, by decide⟩ = 7 / 2 := by
      simpa [IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last] using hmax
    rw [h0, h1]
    norm_num
  have h_smooth : ∃ U : Set (Matrix (Fin 2) (Fin 1) ℝ), IsOpen U ∧ X_star ∈ U ∧
      DifferentiableOn ℝ (ks1dHam L₂ 1) U ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ X ∈ U, ∀ Y ∈ U, ∀ E : Matrix (Fin 2) (Fin 1) ℝ,
          ‖fderiv ℝ (ks1dHam L₂ 1) X E - fderiv ℝ (ks1dHam L₂ 1) Y E‖ ≤
            K * ‖X - Y‖ * ‖E‖ := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _,
      fun X _ ↦ (ks1dHam_hasFDerivAt L₂ 1 X).differentiableAt.differentiableWithinAt,
      4, by norm_num, fun X _ Y _ E ↦ ?_⟩
    rw [ks1dHam_fderiv_apply, ks1dHam_fderiv_apply]
    let Z := X - Y
    have hEntry_le : ∀ {A : Matrix (Fin 2) (Fin 1) ℝ} (i : Fin 2), |A i 0| ≤ ‖A‖ := by
      intro A i
      have hsq : |A i 0| ^ 2 ≤ ‖A‖ ^ 2 := by
        conv_rhs =>
          rw [frobenius_norm_def, ← Real.rpow_natCast,
            ← Real.rpow_mul
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
          norm_num
        have hi : (A i 0) ^ 2 ≤ ∑ r : Fin 2, ∑ c : Fin 1, ‖A r c‖ ^ 2 := by
          refine le_trans ?_
            (Finset.single_le_sum (f := fun r : Fin 2 ↦ ∑ c : Fin 1, ‖A r c‖ ^ 2)
              (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _) (Finset.mem_univ i))
          simp [Real.norm_eq_abs]
        simpa [sq_abs] using hi
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    have hvec_le :
        ∀ i : Fin 2, |(L₂⁻¹ *ᵥ fun r ↦ ((E * Zᵀ) r r)) i| ≤ ‖Z‖ * ‖E‖ := by
      intro i
      have hr : ∀ r : Fin 2, |(E * Zᵀ) r r| ≤ ‖Z‖ * ‖E‖ := fun r ↦ by
        have : (E * Zᵀ) r r = E r 0 * Z r 0 := by simp [Matrix.mul_apply]
        rw [this, abs_mul, mul_comm]
        exact mul_le_mul (hEntry_le r) (hEntry_le r) (abs_nonneg _) (norm_nonneg _)
      rw [hinv_eq]
      fin_cases i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply]
        calc |(1 / 3 : ℝ) * 2 * (E * Zᵀ) 0 0 + (1 / 3 : ℝ) * 1 * (E * Zᵀ) 1 1|
            ≤ |(1 / 3 : ℝ) * 2 * (E * Zᵀ) 0 0| + |(1 / 3 : ℝ) * 1 * (E * Zᵀ) 1 1| :=
              abs_add_le _ _
          _ = (2 / 3 : ℝ) * |(E * Zᵀ) 0 0| + (1 / 3 : ℝ) * |(E * Zᵀ) 1 1| := by
              norm_num
          _ ≤ (2 / 3 : ℝ) * (‖Z‖ * ‖E‖) + (1 / 3 : ℝ) * (‖Z‖ * ‖E‖) := by
              gcongr <;> exact hr _
          _ = ‖Z‖ * ‖E‖ := by ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply]
        calc |(1 / 3 : ℝ) * 1 * (E * Zᵀ) 0 0 + (1 / 3 : ℝ) * 2 * (E * Zᵀ) 1 1|
            ≤ |(1 / 3 : ℝ) * 1 * (E * Zᵀ) 0 0| + |(1 / 3 : ℝ) * 2 * (E * Zᵀ) 1 1| :=
              abs_add_le _ _
          _ = (1 / 3 : ℝ) * |(E * Zᵀ) 0 0| + (2 / 3 : ℝ) * |(E * Zᵀ) 1 1| := by
              norm_num
          _ ≤ (1 / 3 : ℝ) * (‖Z‖ * ‖E‖) + (2 / 3 : ℝ) * (‖Z‖ * ‖E‖) := by
              gcongr <;> exact hr _
          _ = ‖Z‖ * ‖E‖ := by ring
    let D := (2 * 1 : ℝ) • Matrix.diagonal (L₂⁻¹ *ᵥ fun i ↦ (E * Zᵀ) i i)
    have hdiff_eq : (2 * 1 : ℝ) • Matrix.diagonal (L₂⁻¹ *ᵥ fun i ↦ (E * Xᵀ) i i) -
        (2 * 1 : ℝ) • Matrix.diagonal (L₂⁻¹ *ᵥ fun i ↦ (E * Yᵀ) i i) = D := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [D, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Z, transpose_sub, Matrix.mul_sub]
        ring
      · simp [D, Matrix.diagonal, h]
    rw [hdiff_eq]
    have hD_sq : ‖D‖ ^ 2 ≤ (4 * ‖Z‖ * ‖E‖) ^ 2 := by
      rw [frobenius_norm_def, ← Real.rpow_natCast,
        ← Real.rpow_mul
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      norm_num
      simp only [D, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, mul_one]
      have h0 := sq_le_sq' (abs_le.mp (hvec_le 0)).1 (abs_le.mp (hvec_le 0)).2
      have h1 := sq_le_sq' (abs_le.mp (hvec_le 1)).1 (abs_le.mp (hvec_le 1)).2
      nlinarith [sq_nonneg (‖Z‖ * ‖E‖)]
    exact (abs_le_of_sq_le_sq' hD_sq (by positivity)).2
  have hqspd_eq : ∀ Z : Matrix (Fin (2 - 1)) (Fin 1) ℝ,
      qspdOp (ks1dHam L₂ 1) X_star X_perp Λ_star Z = (7 / 3 : ℝ) • Z := by
    intro Z
    rw [qspdOp_def, ks1dHam_fderiv_apply]
    have hterm1 : X_perpᴴ * ((2 * 1 : ℝ) •
        Matrix.diagonal (L₂⁻¹ *ᵥ fun i ↦ ((X_perp * Z) * X_starᵀ) i i)) * X_star =
        (1 / 3 : ℝ) • Z := by
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.smul_apply,
        smul_eq_mul, hinv_eq, Matrix.mulVec, dotProduct, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Fin.sum_univ_two, Fin.sum_univ_one, X_perp, X_star, Matrix.of_apply, transpose_apply,
        Fin.eq_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring_nf
      rw [show (Real.sqrt 2)⁻¹ ^ 4 = 1 / 4 from by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, hinv_sqrt2]; norm_num]
      ring
    have hterm2 :
        (X_perpᴴ * ks1dHam L₂ 1 X_star * X_perp) * Z - Z * Λ_star = (2 : ℝ) • Z := by
      rw [hHX_eq]
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one, X_perp, Λ_star,
        Matrix.of_apply, Matrix.diagonal_apply_eq, Fin.eq_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring_nf
      simp only [show (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 from by rw [sq, hinv_sqrt2]]
      ring
    rw [add_sub_assoc, hterm1, hterm2, ← add_smul]
    norm_num
  refine ⟨h_lowest, hXp_st, h_orth, h_proj, h_gap, h_smooth,
    fun T Z ↦ by
      rw [hqspd_eq, hqspd_eq]
      simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        RCLike.re_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
    fun Z hZ ↦ ?_⟩
  rw [hqspd_eq Z]
  simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, RCLike.re_to_real,
    Fin.sum_univ_one, Fin.eq_zero]
  rw [show (∑ _ : Fin (2 - 1), Z 0 0 * (7 / 3 * Z 0 0)) = Z 0 0 * (7 / 3 * Z 0 0) from
    Fin.sum_univ_one _]
  have hZ0 : Z 0 0 ≠ 0 := by
    intro h0
    apply hZ
    ext i j
    fin_cases i; fin_cases j
    exact h0
  nlinarith [sq_pos_of_ne_zero hZ0]

/-- The basis-aligned Newton operator is bijective at the `2 × 2` 1D Kohn--Sham solution
`((1 / √2) [1; 1], Diag(3 / 2))`. -/
theorem ks1d_finTwo_newtonOp_bijective :
    let L₂ := tridiagLaplacian 2
    let X_star : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![1]]
    let Λ_star : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3 / 2]
    Function.Bijective (newtonLinearMap (ks1dHam L₂ 1) X_star Λ_star) :=
  newtonOp_bijective_of_isQSPD ks1d_finTwo_isQSPD

/-- Basis-aligned Newton acceleration converges locally quadratically near the `2 × 2` 1D
Kohn--Sham solution `((1 / √2) [1; 1], Diag(3 / 2))`. -/
theorem ks1d_finTwo_newton_local_quadratic_convergence {C_Λ : ℝ} (hC_Λ : 0 ≤ C_Λ) :
    let L₂ := tridiagLaplacian 2
    let X_star : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • Matrix.of ![![1], ![1]]
    ∃ δ > 0, ∃ C > 0,
      ∀ (X : Matrix (Fin 2) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ),
        X ∈ stiefelSet ℝ 2 1 → canonAngleNorm X X_star < δ →
        ‖Λ - Xᴴ * ks1dHam L₂ 1 X * X‖ ≤ C_Λ * canonAngleNorm X X_star →
        Function.Bijective (newtonLinearMap (ks1dHam L₂ 1) X Λ) ∧
          ∀ (dX : Matrix (Fin 2) (Fin 1) ℝ) (dL : Matrix (Fin 1) (Fin 1) ℝ),
            newtonLinearMap (ks1dHam L₂ 1) X Λ (dX, dL) =
              nepvNewtonRHS (ks1dHam L₂ 1) X Λ →
            ((X + dX)ᴴ * (X + dX)).PosDef ∧
              canonAngleNorm (orth (X + dX)) X_star ≤ C * canonAngleNorm X X_star ^ 2 :=
  newton_local_quadratic_convergence (ks1dHam_isRightUnitaryInvariant (tridiagLaplacian 2) 1)
    ks1d_finTwo_isQSPD hC_Λ

end ModelKohnSham

/-! ### Section 4.2: Gross--Pitaevskii NEPv -/

section GrossPitaevskii

/-- Density parameterization `ρ(x) = |x|²` for the discrete Gross--Pitaevskii NEPv
(`eq:gperho`). -/
def gpeRho {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℂ) : Fin n → ℂ :=
  fun i ↦ ((‖X i 0‖ ^ 2 : ℝ) : ℂ)

/-- Discrete Gross--Pitaevskii Hamiltonian `H(x) = A_f + γ Diag(|x|²)` (`eq:gpe`). -/
def gpeHam {n : ℕ} (A_f : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (X : Matrix (Fin n) (Fin 1) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A_f + (γ : ℂ) • Matrix.diagonal (fun i ↦ ((‖X i 0‖ ^ 2 : ℝ) : ℂ))

/-- Parameterized Gross--Pitaevskii Hamiltonian `Hhat(y) = A_f + γ Diag(Re y)` (`eq:gpe`,
`eq:gperho`). -/
def gpeHhat {n : ℕ} (A_f : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) (y : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A_f + (γ : ℂ) • Matrix.diagonal (fun i ↦ ((RCLike.re (y i) : ℝ) : ℂ))

private lemma gpeHhat_isHermitian {n : ℕ} {A_f : Matrix (Fin n) (Fin n) ℂ}
    (hAf : A_f.IsHermitian) (γ : ℝ) (y : Fin n → ℂ) :
    (gpeHhat A_f γ y).IsHermitian := by
  refine hAf.add ?_
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal, h, Ne.symm h]

/-- `gpeHam A_f γ` is Hermitian-valued whenever `A_f` is Hermitian (`eq:gpe`). -/
theorem gpeHam_isHermitianValued {n : ℕ} {A_f : Matrix (Fin n) (Fin n) ℂ}
    (hAf : A_f.IsHermitian) (γ : ℝ) : IsHermitianValued (gpeHam A_f γ) := by
  rw [isHermitianValued_iff]
  intro X
  have h := gpeHhat_isHermitian hAf γ (gpeRho X)
  simp only [gpeHhat, gpeRho, RCLike.re_to_complex, Complex.ofReal_re] at h
  exact h

private lemma gpeRho_mul_unitary {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℂ)
    {Q : Matrix (Fin 1) (Fin 1) ℂ} (hQ : Q ∈ unitaryGroup (Fin 1) ℂ) :
    gpeRho (X * Q) = gpeRho X := by
  have hQmul : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQ0 : ‖Q 0 0‖ ^ 2 = 1 := by
    have h00 := congrFun (congrFun hQmul 0) 0
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
    have hnorm : ((‖Q 0 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa [RCLike.conj_mul] using h00
    exact RCLike.ofReal_injective hnorm
  ext i
  simp only [gpeRho, Matrix.mul_apply, Fin.sum_univ_one, norm_mul, mul_pow, hQ0, mul_one]

/-- `gpeHam A_f γ` is right unitarily invariant (`eq:gpe`). -/
theorem gpeHam_isRightUnitaryInvariant {n : ℕ} (A_f : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) :
    IsRightUnitaryInvariant (gpeHam A_f γ) := by
  rw [isRightUnitaryInvariant_iff]
  intro X Q hQ
  have h := gpeRho_mul_unitary X hQ
  dsimp [gpeHam]
  have hdiag : (fun i : Fin n ↦ ((‖(X * Q) i 0‖ ^ 2 : ℝ) : ℂ)) =
      fun i : Fin n ↦ ((‖X i 0‖ ^ 2 : ℝ) : ℂ) := h
  rw [hdiag]

/-- `(gpeRho, gpeHhat A_f γ)` is a unitarily invariant parameterization of `gpeHam A_f γ`
(`eq:gperho`). -/
theorem gpe_isUIParam {n : ℕ} {A_f : Matrix (Fin n) (Fin n) ℂ} (hAf : A_f.IsHermitian)
    (γ : ℝ) :
    IsUIParam (gpeHam A_f γ) gpeRho (gpeHhat A_f γ) := by
  rw [isUIParam_iff]
  refine ⟨fun X _ Q hQ ↦ gpeRho_mul_unitary X hQ, gpeHhat_isHermitian hAf γ, fun X _ ↦ ?_⟩
  simp only [gpeHam, gpeHhat, gpeRho, RCLike.re_to_complex, Complex.ofReal_re]

/-- Continuous `ℝ`-linear map representing the Fréchet derivative `D H(x)[e]` of `gpeHam A_f γ`
(`eq:gpeder`). -/
def gpeDerivCLM {n : ℕ} (γ : ℝ) (X : Matrix (Fin n) (Fin 1) ℂ) :
    Matrix (Fin n) (Fin 1) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  let LM : Matrix (Fin n) (Fin 1) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun E ↦
          (2 * γ : ℂ) •
            Matrix.diagonal (fun i ↦ ((RCLike.re (star (X i 0) * E i 0) : ℝ) : ℂ))
        map_add' := fun E₁ E₂ ↦ by
          ext i j
          by_cases h : i = j
          · simp [Matrix.diagonal, h, mul_add, map_add]
          · simp [Matrix.diagonal, h]
        map_smul' := fun r E ↦ by
          ext i j
          by_cases h : i = j
          · subst h
            simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq,
              RCLike.real_smul_eq_coe_mul, RCLike.re_to_complex, Complex.coe_algebraMap]
            have hmul :
                star (X i 0) * ((r : ℂ) * E i 0) = (r : ℂ) * (star (X i 0) * E i 0) := by
              ring
            rw [hmul, Complex.re_ofReal_mul]
            push_cast
            ring
          · simp [Matrix.diagonal, h] }
  { LM with cont := LinearMap.continuous_of_finiteDimensional LM }

@[simp]
theorem gpeDerivCLM_apply {n : ℕ} (γ : ℝ) (X E : Matrix (Fin n) (Fin 1) ℂ) :
    gpeDerivCLM γ X E =
      (2 * γ : ℂ) •
        Matrix.diagonal (fun i ↦ ((RCLike.re (star (X i 0) * E i 0) : ℝ) : ℂ)) :=
  rfl

/-- Exact `ℝ`-Fréchet derivative of `gpeHam A_f γ` (`eq:gpeder`):
`D H(x)[e] = 2 γ Diag(Re(x̄ ⊛ e))`. -/
theorem gpeHam_hasFDerivAt {n : ℕ} (A_f : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (X : Matrix (Fin n) (Fin 1) ℂ) :
    HasFDerivAt (gpeHam A_f γ) (gpeDerivCLM γ X) X := by
  have hcomp_i : ∀ i : Fin n,
      HasFDerivAt (fun Y : Matrix (Fin n) (Fin 1) ℂ ↦ ((‖Y i 0‖ ^ 2 : ℝ) : ℂ))
        (realCLM (fun E ↦ ((2 * RCLike.re (star (X i 0) * E i 0) : ℝ) : ℂ))
          (fun E₁ E₂ ↦ by
            simp only [Matrix.add_apply, mul_add, map_add]
            push_cast; ring)
          (fun r E ↦ by
            simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
              RCLike.re_to_complex, Complex.coe_algebraMap]
            have hmul : star (X i 0) * ((r : ℂ) * E i 0) =
                (r : ℂ) * (star (X i 0) * E i 0) := by ring
            rw [hmul, Complex.re_ofReal_mul]
            push_cast; ring)) X := by
    intro i
    let proj_i : Matrix (Fin n) (Fin 1) ℂ →L[ℝ] ℂ :=
      realCLM (fun Y ↦ Y i 0) (fun _ _ ↦ rfl)
        (fun r Y ↦ by simp [RCLike.real_smul_eq_coe_mul])
    have hnorm := HasFDerivAt.norm_sq (proj_i.hasFDerivAt (x := X))
    have hofReal : HasFDerivAt (fun r : ℝ ↦ (r : ℂ)) Complex.ofRealCLM (‖X i 0‖ ^ 2) :=
      Complex.ofRealCLM.hasFDerivAt
    have hproj_apply : ∀ Y, proj_i Y = Y i 0 := fun _ ↦ rfl
    refine (hofReal.comp X hnorm).congr_fderiv ?_
    ext E
    rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, hproj_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    change ((2 * (E i 0 * star (X i 0)).re : ℝ) : ℂ) =
      ((2 * RCLike.re (star (X i 0) * E i 0) : ℝ) : ℂ)
    rw [RCLike.re_to_complex, mul_comm (E i 0)]
  have hpi := hasFDerivAt_pi.mpr hcomp_i
  let A_lin : (Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    realCLM (fun v ↦ (γ : ℂ) • Matrix.diagonal v)
      (fun u v ↦ by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, mul_add])
      (fun r v ↦ by
        ext i j
        by_cases h : i = j
        · simp [Matrix.diagonal, h, RCLike.real_smul_eq_coe_mul]; ring
        · simp [Matrix.diagonal, h])
  refine ((A_lin.hasFDerivAt.comp X hpi).const_add A_f).congr_fderiv ?_
  ext E i j
  change ((γ : ℂ) • Matrix.diagonal
      (fun r ↦ ((2 * RCLike.re (star (X r 0) * E r 0) : ℝ) : ℂ))) i j =
    (gpeDerivCLM γ X E) i j
  rw [gpeDerivCLM_apply]
  by_cases h : i = j
  · subst h
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
    push_cast
    ring
  · simp [Matrix.diagonal, h]

/-- Evaluation of `fderiv ℝ (gpeHam A_f γ) X E`. -/
theorem gpeHam_fderiv_apply {n : ℕ} (A_f : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ)
    (X E : Matrix (Fin n) (Fin 1) ℂ) :
    fderiv ℝ (gpeHam A_f γ) X E =
      (2 * γ : ℂ) •
        Matrix.diagonal (fun i ↦ ((RCLike.re (star (X i 0) * E i 0) : ℝ) : ℂ)) := by
  rw [(gpeHam_hasFDerivAt A_f γ X).fderiv, gpeDerivCLM_apply]

end GrossPitaevskii

/-! ### Section 4.3: Sparse PCA NEPv and Derivative Erratum -/

section SparsePCA

/-- Parameterization `ρ(X) = (diag(X Xᵀ) + ε² 1_n)^{1/2}` for Sparse PCA (`eq:spcanepvuip`). -/
def spcaRho {n k : ℕ} (ε : ℝ) (X : Matrix (Fin n) (Fin k) ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sqrt ((X * Xᵀ) i i + ε ^ 2)

/-- Sparse PCA Hamiltonian `H_ε(X) = -2 A + α Diag((diag(X Xᵀ) + ε² 1_n)^{-1/2})`
(`eq:spcanepv`). -/
def spcaHam {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α ε : ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (-2 : ℝ) • A + α • Matrix.diagonal (fun i ↦ ((X * Xᵀ) i i + ε ^ 2) ^ (-(1 / 2 : ℝ)))

/-- Parameterized Sparse PCA Hamiltonian `Hhat(y) = -2 A + α Diag(y⁻¹)` (`eq:spcanepvuip`). -/
def spcaHhat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (-2 : ℝ) • A + α • Matrix.diagonal (fun i ↦ (y i)⁻¹)

private lemma spca_arg_pos {n k : ℕ} {ε : ℝ} (hε : ε ≠ 0) (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) : 0 < (X * Xᵀ) i i + ε ^ 2 := by
  have hdiag : 0 ≤ (X * Xᵀ) i i := by
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X i j)
  exact add_pos_of_nonneg_of_pos hdiag (sq_pos_of_ne_zero hε)

/-- `spcaHam A α ε` is symmetric (Hermitian) whenever `A` is Hermitian (`eq:spcanepv`). -/
theorem spcaHam_isHermitianValued {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (α ε : ℝ) : IsHermitianValued (spcaHam (k := k) A α ε) := by
  rw [isHermitianValued_iff]
  intro X
  have h2A : ((-2 : ℝ) • A).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  have hdiag :
      (α • Matrix.diagonal
        (fun i ↦ ((X * Xᵀ) i i + ε ^ 2) ^ (-(1 / 2 : ℝ)))).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_diagonal_real _).eq]
  exact h2A.add hdiag

/-- `spcaHam A α ε` is right unitarily invariant (`eq:spcanepv`). -/
theorem spcaHam_isRightUnitaryInvariant {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α ε : ℝ) :
    IsRightUnitaryInvariant (spcaHam (k := k) A α ε) := by
  rw [isRightUnitaryInvariant_iff]
  intro X Q hQ
  dsimp [spcaHam]
  rw [mul_transpose_unitary X hQ]

/-- For `ε ≠ 0` and symmetric `A`, `(spcaRho ε, spcaHhat A α)` is a unitarily invariant
parameterization of `spcaHam A α ε` (`eq:spcanepvuip`). -/
theorem spca_isUIParam {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (α : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    IsUIParam (spcaHam (k := k) A α ε) (spcaRho ε) (spcaHhat A α) := by
  rw [isUIParam_iff]
  refine ⟨fun X _ Q hQ ↦ ?_, fun y ↦ ?_, fun X _ ↦ ?_⟩
  · ext i; dsimp [spcaRho]; rw [mul_transpose_unitary X hQ]
  · have h2A : ((-2 : ℝ) • A).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
    have hdiag : (α • Matrix.diagonal (fun i ↦ (y i)⁻¹)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, (isHermitian_diagonal_real _).eq]
    exact h2A.add hdiag
  · simp only [spcaHam, spcaHhat, spcaRho]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (spca_arg_pos hε X i).le]
    · simp [Matrix.diagonal, h]

/-- Continuous linear map representing the repaired Fréchet derivative `D H_ε(X)[E]` of
`spcaHam A α ε`. -/
def spcaDerivCLM {n k : ℕ} (α ε : ℝ) (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let LM : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun E ↦ (-α) • Matrix.diagonal
        (fun i ↦ ((X * Xᵀ) i i + ε ^ 2) ^ (-(3 / 2 : ℝ)) * (E * Xᵀ) i i)
      map_add' := fun E₁ E₂ ↦ by
        ext i j
        by_cases h : i = j
        · simp [Matrix.diagonal, h, Matrix.add_mul, mul_add]
        · simp [Matrix.diagonal, h]
      map_smul' := fun r E ↦ by
        ext i j
        by_cases h : i = j
        · subst h
          simp [Matrix.diagonal, Matrix.smul_mul]
          ring
        · simp [Matrix.diagonal, h] }
  { LM with cont := LinearMap.continuous_of_finiteDimensional LM }

@[simp]
theorem spcaDerivCLM_apply {n k : ℕ} (α ε : ℝ) (X E : Matrix (Fin n) (Fin k) ℝ) :
    spcaDerivCLM α ε X E =
      (-α) • Matrix.diagonal
        (fun i ↦ ((X * Xᵀ) i i + ε ^ 2) ^ (-(3 / 2 : ℝ)) * (E * Xᵀ) i i) :=
  rfl

/-- **Repaired Fréchet derivative for Sparse PCA** (`eq:spcanepvder` repaired):
`D H_ε(X)[E] = -α Diag((diag(X Xᵀ) + ε² 1_n)^{-3/2} ⊛ diag(E Xᵀ))`. -/
theorem spcaHam_hasFDerivAt {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (X : Matrix (Fin n) (Fin k) ℝ) :
    HasFDerivAt (spcaHam A α ε) (spcaDerivCLM α ε X) X := by
  have hcomp_i : ∀ i : Fin n,
      HasFDerivAt
        (fun Y : Matrix (Fin n) (Fin k) ℝ ↦ ((Y * Yᵀ) i i + ε ^ 2) ^ (-(1 / 2 : ℝ)))
        (realCLM (fun E ↦ -(((X * Xᵀ) i i + ε ^ 2) ^ (-(3 / 2 : ℝ)) * (E * Xᵀ) i i))
          (fun E₁ E₂ ↦ by simp [Matrix.add_mul, mul_add]; ring)
          (fun r E ↦ by
            simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            ring)) X := by
    intro i
    have hinner := (hasFDerivAt_mul_transpose_diag X i).add_const (ε ^ 2)
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * ((X * Xᵀ) i i + ε ^ 2) ^ (-(1 / 2 : ℝ) - 1))
        ((X * Xᵀ) i i + ε ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl (spca_arg_pos hε X i).ne')
    refine (hrpow.comp_hasFDerivAt X hinner).congr_fderiv ?_
    ext E
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    simp only [smul_apply, realCLM_apply, hexp]
    ring
  have hpi := hasFDerivAt_pi.mpr hcomp_i
  let D_lin : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    realCLM (fun v ↦ α • Matrix.diagonal v)
      (fun u v ↦ by ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, mul_add])
      (fun r v ↦ by
        ext i j
        by_cases h : i = j
        · simp [Matrix.diagonal, h]; ring
        · simp [Matrix.diagonal, h])
  refine ((D_lin.hasFDerivAt.comp X hpi).const_add ((-2 : ℝ) • A)).congr_fderiv ?_
  ext E i j
  change (α • Matrix.diagonal
      (fun r ↦ -(((X * Xᵀ) r r + ε ^ 2) ^ (-(3 / 2 : ℝ)) * (E * Xᵀ) r r))) i j =
    (spcaDerivCLM α ε X E) i j
  rw [spcaDerivCLM_apply]
  by_cases h : i = j
  · subst h
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
    ring
  · simp [Matrix.diagonal, h]

/-- Evaluation of `fderiv ℝ (spcaHam A α ε) X E`. -/
theorem spcaHam_fderiv_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (X E : Matrix (Fin n) (Fin k) ℝ) :
    fderiv ℝ (spcaHam A α ε) X E =
      (-α) • Matrix.diagonal
        (fun i ↦ ((X * Xᵀ) i i + ε ^ 2) ^ (-(3 / 2 : ℝ)) * (E * Xᵀ) i i) := by
  rw [(spcaHam_hasFDerivAt A α hε X).fderiv, spcaDerivCLM_apply]

/-- **Erratum counterexample to `eq:spcanepvder` in `arXiv:2611.22819v1`**:
the literally printed formula `-α Diag((diag(X) + ε² 1_n)^{-3/2} ⊛ diag(E Xᵀ))` disagrees
with the true Fréchet derivative `fderiv ℝ (spcaHam A α ε) X E` even when `A = 0` is symmetric
positive semidefinite, `α = 1 ≥ 0`, `ε = 2 > 0`, `X = -1 ∈ stiefelSet ℝ 2 2`,
and `E = -1`. -/
theorem spcaHam_tex_derivative_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let α : ℝ := 1
    let ε : ℝ := 2
    let X : Matrix (Fin 2) (Fin 2) ℝ := -1
    let E : Matrix (Fin 2) (Fin 2) ℝ := -1
    A.PosSemidef ∧ 0 ≤ α ∧ 0 < ε ∧ X ∈ stiefelSet ℝ 2 2 ∧
      fderiv ℝ (spcaHam A α ε) X E ≠
        (-α) •
          Matrix.diagonal (fun i ↦ (X i i + ε ^ 2) ^ (-(3 / 2 : ℝ)) * (E * Xᵀ) i i) := by
  dsimp only
  refine ⟨PosSemidef.zero, by norm_num, by norm_num, ?_, ?_⟩
  · rw [mem_stiefelSet_iff]
    simp
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [spcaHam_fderiv_apply (0 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (by norm_num : (2 : ℝ) ≠ 0) (-1) (-1)] at h00
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, neg_mul, mul_neg,
      neg_neg, transpose_neg, transpose_one, Matrix.one_apply_eq, mul_one,
      Matrix.neg_apply] at h00
    have h5 : (1 : ℝ) + 2 ^ 2 = 5 := by norm_num
    have h3 : (-1 : ℝ) + 2 ^ 2 = 3 := by norm_num
    rw [h5, h3] at h00
    have hpos3 : (0 : ℝ) < 3 := by norm_num
    have hpos5 : (0 : ℝ) < 5 := by norm_num
    have hlt : (3 : ℝ) ^ (3 / 2 : ℝ) < (5 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow hpos3.le (by norm_num) (by norm_num)
    have hlt_neg : (5 : ℝ) ^ (-(3 / 2 : ℝ)) < (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hpos5.le, Real.rpow_neg hpos3.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hpos3 _) hlt
    linarith

end SparsePCA

/-! ### Section 4.4: Uniform Multidimensional Scaling NEPv -/

section UniformMDS

/-- Uniform multidimensional scaling Hamiltonian `H(X) = -∑ j, A_j X Xᵀ A_j`
(`eq:umdsnepv`). -/
def umdsHam {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -∑ j : Fin s, A j * X * Xᵀ * A j

/-- `umdsHam A` is symmetric (Hermitian) whenever every `A j` is Hermitian (`eq:umdsnepv`). -/
theorem umdsHam_isHermitianValued {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j, (A j).IsHermitian) : IsHermitianValued (umdsHam (k := k) A) := by
  rw [isHermitianValued_iff]
  intro X
  rw [IsHermitian, umdsHam, conjTranspose_neg, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAj : (A j)ᴴ = A j := (hA j).eq
  have hXT : (Xᵀ)ᴴ = X := by simp [conjTranspose_eq_transpose_of_trivial]
  have hXH : Xᴴ = Xᵀ := conjTranspose_eq_transpose_of_trivial X
  simp only [conjTranspose_mul, hAj, hXT, hXH, Matrix.mul_assoc]

/-- `umdsHam A` is right unitarily invariant (`eq:umdsnepv`). -/
theorem umdsHam_isRightUnitaryInvariant {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ) :
    IsRightUnitaryInvariant (umdsHam (k := k) A) := by
  rw [isRightUnitaryInvariant_iff]
  intro X Q hQ
  simp only [umdsHam]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc A j * (X * Q) * (X * Q)ᵀ * A j
      = A j * ((X * Q) * (X * Q)ᵀ) * A j := by simp only [Matrix.mul_assoc]
    _ = A j * (X * Xᵀ) * A j := by rw [mul_transpose_unitary X hQ]
    _ = A j * X * Xᵀ * A j := by simp only [Matrix.mul_assoc]

/-- Continuous linear map representing the Fréchet derivative `D H(X)[E]` of `umdsHam A`
(`eq:umdsdirectional`). -/
def umdsDerivCLM {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  let LM : Matrix (Fin n) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun E ↦ -∑ j : Fin s, (A j * E * Xᵀ * A j + A j * X * Eᵀ * A j)
      map_add' := fun E₁ E₂ ↦ by
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.add_mul, Matrix.mul_add, transpose_add]
        abel
      map_smul' := fun r E ↦ by
        simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, transpose_smul,
          ← smul_add, ← Finset.smul_sum, smul_neg] }
  { LM with cont := LinearMap.continuous_of_finiteDimensional LM }

@[simp]
theorem umdsDerivCLM_apply {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (X E : Matrix (Fin n) (Fin k) ℝ) :
    umdsDerivCLM A X E = -∑ j : Fin s, (A j * E * Xᵀ * A j + A j * X * Eᵀ * A j) :=
  rfl

/-- Exact Fréchet derivative of `umdsHam A` (`eq:umdsdirectional`):
`D H(X)[E] = -∑ j, (A_j E Xᵀ A_j + A_j X Eᵀ A_j)`. -/
theorem umdsHam_hasFDerivAt {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    HasFDerivAt (umdsHam A) (umdsDerivCLM A X) X := by
  have hprod :=
    ((mulRectCLM (𝕜 := ℝ) n k n).hasFDerivAt.comp X (hasFDerivAt_id X)).clm_apply
      (transposeRectCLM n k).hasFDerivAt
  let W : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    realCLM (fun M ↦ -∑ j : Fin s, A j * M * A j)
      (fun M₁ M₂ ↦ by
        rw [← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.mul_add, Matrix.add_mul])
      (fun r M ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_neg])
  have hW_comp : HasFDerivAt (fun Y ↦ W (Y * Yᵀ)) _ X := W.hasFDerivAt.comp X hprod
  refine (hW_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ ?_)).congr_fderiv ?_
  · change umdsHam A Y = -∑ j : Fin s, A j * (Y * Yᵀ) * A j
    simp only [umdsHam, Matrix.mul_assoc]
  · ext1 E
    change -∑ j : Fin s, A j * (X * Eᵀ + E * Xᵀ) * A j = umdsDerivCLM A X E
    rw [umdsDerivCLM_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [add_comm]

/-- Evaluation of `fderiv ℝ (umdsHam A) X E`. -/
theorem umdsHam_fderiv_apply {n k s : ℕ} (A : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (X E : Matrix (Fin n) (Fin k) ℝ) :
    fderiv ℝ (umdsHam A) X E = -∑ j : Fin s, (A j * E * Xᵀ * A j + A j * X * Eᵀ * A j) := by
  rw [(umdsHam_hasFDerivAt A X).fderiv, umdsDerivCLM_apply]

end UniformMDS

end Papers.arxiv_2611_22819

end
