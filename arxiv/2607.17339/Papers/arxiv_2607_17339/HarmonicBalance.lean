module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schütz, Fabia Bayer, Remco I.
   Leine, "Koopman-based stability analysis of differential-algebraic equations with applications
   to frictional multibody systems", arXiv:2607.17339v1, https://arxiv.org/abs/2607.17339v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2607_17339.HarmonicOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Harmonic Balance Residual, Kronecker Erratum, and Truncated Hill Matrix

Formalization of the second half of Section 3 (`\label{ch:HBM}`) of Alexander Schütz, Fabia Bayer,
and Remco I. Leine, *Koopman-based stability analysis of differential-algebraic equations with
applications to frictional multibody systems* (`arXiv:2607.17339`,
`main.tex`, lines 208–237).

## Main declarations

* `hbmTimeResidual`, `harmDiffDiag`, `harmDiffOp`, `hbmResidual`,
  `hbmResidual_eq_fourierAnalysis_hbmTimeResidual`, `card_erratum_kronecker_ne`,
  `erratum_kronecker_resolution`: time residual, Galerkin HBM equation, and Kronecker erratum.
* `truncatedHillMatrix`, `hasFDerivAt_hbmResidual`, `hasFDerivAt_hbmResidual_of_continuousOn`:
  truncated Hill matrix and Fréchet derivative of the HBM residual.
* `witnessA`, `witnessF`, `witnessJ`, `witnessX`, `witness_hbm_singular_dae`: `6 × 6` witness.

## Source correspondence

* `\label{eq:background:residu}`, `\label{eq:hbm:Rofx}` (lines 208–221): `hbmTimeResidual`,
  `harmDiffDiag`, `harmDiffOp`, `hbmResidual`, `hbmResidual_eq_fourierAnalysis_hbmTimeResidual`.
* `\label{eq:hillhbm:dRdX:matrix}` (lines 228–236): `truncatedHillMatrix`, corner entries,
  `hasFDerivAt_hbmResidual`, `hasFDerivAt_hbmResidual_of_continuousOn`.
-/

public section

namespace Papers.arxiv_2607_17339

open Complex MeasureTheory Set Topology
open scoped Matrix Kronecker ComplexConjugate Interval

private theorem continuous_finsetSum' {α M ι' : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι')
    {g : ι' → α → M} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finsetSum' {E ι' : Type*} [NormedAddCommGroup E]
    (s : Finset ι') {a b : ℝ} {g : ι' → ℝ → E}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a₀ s ha₀ ih =>
    simp_rw [Finset.sum_insert ha₀]
    exact (hg a₀ (Finset.mem_insert_self a₀ s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem continuous_matrix_entry {ι α : Type*} [TopologicalSpace α] (i j : ι) :
    Continuous (fun M : Matrix ι ι α ↦ M i j) := (continuous_apply j).comp (continuous_apply i)

private theorem continuous_fourier_coe (T : ℝ) (m : ℤ) :
    Continuous (fun t : ℝ ↦ fourier m (t : AddCircle T)) :=
  (fourier m).continuous.comp (AddCircle.continuous_mk' T)

/-! ## 1. Time-Domain Residual, HBM Equation, and Kronecker Erratum -/

section HBMResidualAndErratum

/-- Time-domain residual `\eqref{eq:background:residu}`. -/
noncomputable def hbmTimeResidual {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) :
    ι → ℂ := f t (fourierSynthesis N T X t) - A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t
theorem hbmTimeResidual_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) :
    hbmTimeResidual A f N T X t =
      f t (fourierSynthesis N T X t) - A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t := by rfl
@[simp] theorem hbmTimeResidual_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (T : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) :
    hbmTimeResidual A f N T X t =
      f t (fourierSynthesis N T X t) - A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t := by rfl

/-- Frequency differentiation diagonal matrix `diag(-iN, ..., iN)`. -/
def harmDiffDiag (N : ℕ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  Matrix.diagonal fun k ↦ Complex.I * (harmFreq N k : ℂ)
theorem harmDiffDiag_def (N : ℕ) :
    harmDiffDiag N = Matrix.diagonal (fun k ↦ Complex.I * (harmFreq N k : ℂ)) := by rfl
@[simp] theorem harmDiffDiag_apply (N : ℕ) (k m : Fin (2 * N + 1)) :
    harmDiffDiag N k m = if k = m then Complex.I * (harmFreq N k : ℂ) else 0 := by
  simp [harmDiffDiag_def, Matrix.diagonal_apply]

/-- Harmonic differentiation operator `D := diag(-iN, ..., iN) ⊗ I_n` (`main.tex:217`). -/
def harmDiffOp {ι : Type*} [DecidableEq ι] (N : ℕ) :
    Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ := harmDiffDiag N ⊗ₖ (1 : Matrix ι ι ℂ)
theorem harmDiffOp_def {ι : Type*} [DecidableEq ι] (N : ℕ) :
    harmDiffOp (ι := ι) N = harmDiffDiag N ⊗ₖ (1 : Matrix ι ι ℂ) := by rfl
@[simp] theorem harmDiffOp_apply {ι : Type*} [DecidableEq ι] (N : ℕ)
    (ki mj : Fin (2 * N + 1) × ι) : harmDiffOp (ι := ι) N ki mj =
      (if ki.1 = mj.1 then Complex.I * (harmFreq N ki.1 : ℂ) else 0) *
        (if ki.2 = mj.2 then (1 : ℂ) else 0) := by simp [harmDiffOp_def, Matrix.one_apply]

theorem one_kronecker_mul_harmDiffOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (A : Matrix ι ι ℂ) :
    ((1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ) ⊗ₖ A) * harmDiffOp N =
      harmDiffDiag N ⊗ₖ A := by
  rw [harmDiffOp_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem harmDiffOp_mul_one_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (A : Matrix ι ι ℂ) :
    harmDiffOp N * ((1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ) ⊗ₖ A) =
      harmDiffDiag N ⊗ₖ A := by
  rw [harmDiffOp_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem harmDiffDiag_kronecker_mulVec {ι : Type*} [Fintype ι] (N : ℕ) (A : Matrix ι ι ℂ)
    (X : Fin (2 * N + 1) × ι → ℂ) (k : Fin (2 * N + 1)) (i : ι) :
    ((harmDiffDiag N ⊗ₖ A) *ᵥ X) (k, i) =
      Complex.I * (harmFreq N k : ℂ) * ∑ j : ι, A i j * X (k, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    harmDiffDiag_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (by simp)]
  simp [Finset.mul_sum, mul_assoc]

theorem mulVec_deriv_fourierSynthesis {ι : Type*} [Fintype ι] (N : ℕ) (T : ℝ) (A : Matrix ι ι ℂ)
    (X : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) : A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t =
      fourierSynthesis N T ((angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X)) t := by
  ext i
  rw [Matrix.mulVec, dotProduct, deriv_fourierSynthesis, fourierSynthesis_def]
  simp only [Pi.smul_apply, smul_eq_mul, harmDiffDiag_kronecker_mulVec]
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Corrected HBM equation `\eqref{eq:hbm:Rofx}`:
`R(X) = ℱ(f(·, ℱ⁻¹(X, ·))) - ω (diag(-iN, ..., iN) ⊗ A) X`. -/
noncomputable def hbmResidual {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) :
    Fin (2 * N + 1) × ι → ℂ := fourierAnalysis hT N (fun t ↦ f t (fourierSynthesis N T X t)) -
  (angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X)
theorem hbmResidual_def {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) :
    hbmResidual hT A f N X = fourierAnalysis hT N (fun t ↦ f t (fourierSynthesis N T X t)) -
      (angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X) := by rfl
@[simp] theorem hbmResidual_apply {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ)
    (ki : Fin (2 * N + 1) × ι) : hbmResidual hT A f N X ki =
      fourierAnalysis hT N (fun t ↦ f t (fourierSynthesis N T X t)) ki -
        (angularFreq T : ℂ) * ((harmDiffDiag N ⊗ₖ A) *ᵥ X) ki := by rfl

/-- Galerkin equivalence: `hbmResidual hT A f N X = ℱ(hbmTimeResidual A f N T X)`. -/
theorem hbmResidual_eq_fourierAnalysis_hbmTimeResidual {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ)
    (X : Fin (2 * N + 1) × ι → ℂ)
    (hf : ∀ i, IntervalIntegrable (fun t ↦ f t (fourierSynthesis N T X t) i) volume 0 T) :
    hbmResidual hT A f N X = fourierAnalysis hT N (hbmTimeResidual A f N T X) := by
  have hderiv_eq : (fun t ↦ A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t) =
      fourierSynthesis N T ((angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X)) :=
    funext fun t ↦ mulVec_deriv_fourierSynthesis N T A X t
  have hderiv_int : ∀ i, IntervalIntegrable
      (fun t ↦ (A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t) i) volume 0 T := fun i ↦ by
    simp_rw [congrFun (mulVec_deriv_fourierSynthesis N T A X _) i]
    exact ((continuous_apply i).comp (continuous_fourierSynthesis N T _)).intervalIntegrable 0 T
  rw [show hbmTimeResidual A f N T X = (fun t ↦ f t (fourierSynthesis N T X t)) -
      (fun t ↦ A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t) from by ext t i; rfl,
    fourierAnalysis_sub hT N hf hderiv_int, hderiv_eq, fourierAnalysis_fourierSynthesis,
    hbmResidual_def]

theorem hbmResidual_eq_fourierAnalysis_hbmTimeResidual_of_continuousOn
    {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ)
    (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ)
    (hf : ContinuousOn (fun t ↦ f t (fourierSynthesis N T X t)) [[(0 : ℝ), T]]) :
    hbmResidual hT A f N X = fourierAnalysis hT N (hbmTimeResidual A f N T X) :=
  hbmResidual_eq_fourierAnalysis_hbmTimeResidual hT A f N X
    fun i ↦ ((continuous_apply i).comp_continuousOn hf).intervalIntegrable

/-- Vanishing of the continuous-time HBM residual on `(0, T]` forces the Galerkin residual to
vanish. -/
theorem hbmResidual_eq_zero_of_hbmTimeResidual_eq_zero {ι : Type*} [Fintype ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (N : ℕ)
    (X : Fin (2 * N + 1) × ι → ℂ)
    (hr : ∀ t ∈ Set.Ioc (0 : ℝ) T, hbmTimeResidual A f N T X t = 0) :
    hbmResidual hT A f N X = 0 := by
  have hf_int : ∀ i, IntervalIntegrable
      (fun t ↦ f t (fourierSynthesis N T X t) i) volume 0 T := fun i ↦ by
    have hderiv_int : IntervalIntegrable
        (fun t ↦ (A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t) i) volume 0 T := by
      simp_rw [congrFun (mulVec_deriv_fourierSynthesis N T A X _) i]
      exact ((continuous_apply i).comp (continuous_fourierSynthesis N T _)).intervalIntegrable 0 T
    refine hderiv_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hT.le] at ht; exact congrFun (sub_eq_zero.mp (hr t ht)).symm i
  rw [hbmResidual_eq_fourierAnalysis_hbmTimeResidual hT A f N X hf_int]; ext ⟨k, i⟩
  have hcongr : (fun t ↦ hbmTimeResidual A f N T X t i) =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact congrFun (hr t ht) i
  rw [fourierAnalysis_def, Pi.zero_apply, fourierCoeffOn_congr_ae hT hcongr]
  simp [fourierCoeffOn_eq_integral]

private theorem card_erratum_kronecker_eq (ι : Type*) [Fintype ι] (N : ℕ) :
    Fintype.card ((Fin (2 * N + 1) × ι) × ι) = (Fintype.card ι) ^ 2 * (2 * N + 1) ∧
      Fintype.card (Fin (2 * N + 1) × ι) = Fintype.card ι * (2 * N + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; constructor <;> ring

/-- Source erratum (`main.tex:215–217`): for `n ≥ 2`, `D ⊗ A` has size `n^2(2N+1) ≠ n(2N+1)`. -/
theorem card_erratum_kronecker_ne {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (N : ℕ) :
    Fintype.card ((Fin (2 * N + 1) × ι) × ι) ≠ Fintype.card (Fin (2 * N + 1) × ι) := by
  obtain ⟨h1, h2⟩ := card_erratum_kronecker_eq ι N; rw [h1, h2]; nlinarith

/-- Erratum resolution: `harmDiffDiag N ⊗ₖ A = (I_{2N+1} ⊗ A) * D` matches dimension `n(2N+1)`. -/
theorem erratum_kronecker_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (A : Matrix ι ι ℂ) (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) :
    ((1 : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ) ⊗ₖ A) * harmDiffOp N =
        harmDiffDiag N ⊗ₖ A ∧
      fourierAnalysis hT N (fun t ↦ A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t) =
        (angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X) := by
  refine ⟨one_kronecker_mul_harmDiffOp N A, ?_⟩
  rw [show (fun t ↦ A *ᵥ deriv (fun s ↦ fourierSynthesis N T X s) t) =
      fourierSynthesis N T ((angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X)) from
    funext fun t ↦ mulVec_deriv_fourierSynthesis N T A X t, fourierAnalysis_fourierSynthesis]

end HBMResidualAndErratum

/-! ## 2. Truncated Hill Matrix and Fréchet Derivative of the HBM Residual -/

section TruncatedHillMatrix

/-- Truncated Hill matrix `\eqref{eq:hillhbm:dRdX:matrix}`. -/
noncomputable def truncatedHillMatrix {ι : Type*} {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) :
    Matrix (Fin (2 * N + 1) × ι) (Fin (2 * N + 1) × ι) ℂ := Matrix.of fun (k, i) (m, j) ↦
  fourierCoeffOn hT (fun t ↦ J t i j) (harmFreq N k - harmFreq N m) -
    (if k = m then Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * A i j else 0)
theorem truncatedHillMatrix_def {ι : Type*} {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) : truncatedHillMatrix hT A J N =
      Matrix.of (fun (k, i) (m, j) ↦
        fourierCoeffOn hT (fun t ↦ J t i j) (harmFreq N k - harmFreq N m) -
          (if k = m then Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * A i j else 0)) :=
  by rfl
@[simp] theorem truncatedHillMatrix_apply {ι : Type*} {T : ℝ}
    (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (k m : Fin (2 * N + 1))
    (i j : ι) : truncatedHillMatrix hT A J N (k, i) (m, j) =
      fourierCoeffOn hT (fun t ↦ J t i j) (harmFreq N k - harmFreq N m) -
        (if k = m then Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * A i j else 0) :=
  by rfl

theorem truncatedHillMatrix_eq_sub {ι : Type*} {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) : truncatedHillMatrix hT A J N =
      Matrix.of (fun (k, i) (m, j) ↦
        fourierCoeffOn hT (fun t ↦ J t i j) (harmFreq N k - harmFreq N m)) -
        (angularFreq T : ℂ) • (harmDiffDiag N ⊗ₖ A) := by
  ext ⟨k, i⟩ ⟨m, j⟩
  simp only [truncatedHillMatrix_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.kronecker_apply, harmDiffDiag_apply]
  split_ifs <;> ring

theorem truncatedHillMatrix_apply_of_ne {ι : Type*} {T : ℝ}
    (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) {k m : Fin (2 * N + 1)}
    (hkm : k ≠ m) (i j : ι) : truncatedHillMatrix hT A J N (k, i) (m, j) =
      fourierCoeffOn hT (fun t ↦ J t i j) (harmFreq N k - harmFreq N m) := by simp [hkm]

theorem truncatedHillMatrix_apply_diag {ι : Type*} {T : ℝ}
    (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (k : Fin (2 * N + 1))
    (i j : ι) : truncatedHillMatrix hT A J N (k, i) (k, j) =
      fourierCoeffOn hT (fun t ↦ J t i j) 0 -
        Complex.I * (harmFreq N k : ℂ) * (angularFreq T : ℂ) * A i j := by simp

theorem truncatedHillMatrix_topLeft {ι : Type*} {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (i j : ι) :
    truncatedHillMatrix hT A J N (0, i) (0, j) = fourierCoeffOn hT (fun t ↦ J t i j) 0 +
      Complex.I * (N : ℂ) * (angularFreq T : ℂ) * A i j := by simp

theorem truncatedHillMatrix_topRight {ι : Type*} {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) {N : ℕ} (hN : 0 < N) (i j : ι) :
    truncatedHillMatrix hT A J N (0, i) (⟨2 * N, by omega⟩, j) =
      fourierCoeffOn hT (fun t ↦ J t i j) (-(2 * (N : ℤ))) := by
  have hne : (0 : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [truncatedHillMatrix_apply_of_ne hT A J N hne, harmFreq_zero, harmFreq_last]; congr 1; ring

theorem truncatedHillMatrix_bottomLeft {ι : Type*} {T : ℝ}
    (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) {N : ℕ} (hN : 0 < N) (i j : ι) :
    truncatedHillMatrix hT A J N (⟨2 * N, by omega⟩, i) (0, j) =
      fourierCoeffOn hT (fun t ↦ J t i j) (2 * (N : ℤ)) := by
  have hne : (⟨2 * N, by omega⟩ : Fin (2 * N + 1)) ≠ 0 :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [truncatedHillMatrix_apply_of_ne hT A J N hne, harmFreq_last, harmFreq_zero]; congr 1; ring

theorem truncatedHillMatrix_bottomRight {ι : Type*} {T : ℝ}
    (hT : 0 < T) (A : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (N : ℕ) (i j : ι) :
    truncatedHillMatrix hT A J N (⟨2 * N, by omega⟩, i) (⟨2 * N, by omega⟩, j) =
      fourierCoeffOn hT (fun t ↦ J t i j) 0 -
        Complex.I * (N : ℂ) * (angularFreq T : ℂ) * A i j := by
  rw [truncatedHillMatrix_apply_diag, harmFreq_last]; norm_cast

private noncomputable def fourierSynthesisCLM {ι : Type*}
    (N : ℕ) (T : ℝ) (t : ℝ) : (Fin (2 * N + 1) × ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ∑ k : Fin (2 * N + 1), fourier (harmFreq N k) (t : AddCircle T) •
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℂ) (k, i))

private theorem fourierSynthesisCLM_apply {ι : Type*}
    (N : ℕ) (T : ℝ) (t : ℝ) (X : Fin (2 * N + 1) × ι → ℂ) :
    fourierSynthesisCLM N T t X = fourierSynthesis N T X t := by
  ext i
  simp only [fourierSynthesisCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    fourierSynthesis_eq_sum_fourier, mul_comm]

private theorem continuous_fourierSynthesisCLM {ι : Type*}
    (N : ℕ) (T : ℝ) : Continuous (fourierSynthesisCLM (ι := ι) N T) :=
  continuous_finsetSum' _ fun _ _ ↦ (continuous_fourier_coe T _).smul continuous_const

private noncomputable def matrixMulVecCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) := ∑ a : ι, ∑ b : ι,
  M a b • ((ContinuousLinearMap.proj (R := ℂ) b).smulRight (Pi.single a (1 : ℂ)))

private theorem matrixMulVecCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) : matrixMulVecCLM M v = M *ᵥ v := by
  ext i; simp [matrixMulVecCLM, Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem continuous_matrixMulVecCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (matrixMulVecCLM (ι := ι)) :=
  continuous_finsetSum' _ fun a _ ↦ continuous_finsetSum' _ fun b _ ↦
    (continuous_matrix_entry a b).smul continuous_const

private noncomputable def hillIntegrandCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (T : ℝ) (J : ℝ → (ι → ℂ) → Matrix ι ι ℂ) (k : Fin (2 * N + 1)) (i : ι)
    (X' : Fin (2 * N + 1) × ι → ℂ) (t : ℝ) : (Fin (2 * N + 1) × ι → ℂ) →L[ℂ] ℂ :=
  fourier (-harmFreq N k) (t : AddCircle T) • ((ContinuousLinearMap.proj (R := ℂ) i).comp
    ((matrixMulVecCLM (J t (fourierSynthesis N T X' t))).comp (fourierSynthesisCLM N T t)))

private theorem hasFDerivAt_fourierAnalysis_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℝ} (hT : 0 < T) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (J : ℝ → (ι → ℂ) → Matrix ι ι ℂ) (N : ℕ)
    (X : Fin (2 * N + 1) × ι → ℂ) {v : Set (Fin (2 * N + 1) × ι → ℂ)} (hv_nhds : v ∈ 𝓝 X)
    (hf_v : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ f p.2 (fourierSynthesis N T p.1 p.2))
      (v ×ˢ [[(0 : ℝ), T]]))
    (hf_diff : ∀ t ∈ [[(0 : ℝ), T]], ∀ X' ∈ v,
      HasFDerivAt (f t) ((J t (fourierSynthesis N T X' t)).mulVecLin.toContinuousLinearMap)
        (fourierSynthesis N T X' t))
    (hJ_v : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ J p.2 (fourierSynthesis N T p.1 p.2))
      (v ×ˢ [[(0 : ℝ), T]])) (ki : Fin (2 * N + 1) × ι) :
    HasFDerivAt (fun X' ↦ fourierAnalysis hT N (fun t ↦ f t (fourierSynthesis N T X' t)) ki)
      (((1 / T : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T, hillIntegrandCLM N T J ki.1 ki.2 X t) X := by
  let F : (Fin (2 * N + 1) × ι → ℂ) → ℝ → ℂ := fun X' t ↦
    fourier (-harmFreq N ki.1) (t : AddCircle T) * f t (fourierSynthesis N T X' t) ki.2
  have hF_has : ∀ t ∈ [[(0 : ℝ), T]], ∀ X' ∈ v,
      HasFDerivAt (fun Y ↦ F Y t) (hillIntegrandCLM N T J ki.1 ki.2 X' t) X' := by
    intro t ht X' hX'
    have hs : HasFDerivAt (fun Y ↦ fourierSynthesis N T Y t) (fourierSynthesisCLM N T t) X' := by
      rw [show (fun Y ↦ fourierSynthesis N T Y t) = fourierSynthesisCLM N T t from
        funext fun Y ↦ (fourierSynthesisCLM_apply N T t Y).symm]
      exact (fourierSynthesisCLM N T t).hasFDerivAt
    have hcomp := (hf_diff t ht X' hX').comp X' hs
    rw [show (J t (fourierSynthesis N T X' t)).mulVecLin.toContinuousLinearMap =
        matrixMulVecCLM (J t (fourierSynthesis N T X' t)) from
      ContinuousLinearMap.ext fun y ↦ (matrixMulVecCLM_apply _ y).symm] at hcomp
    exact ((ContinuousLinearMap.proj (R := ℂ) ki.2).hasFDerivAt.comp X' hcomp).const_smul
      (fourier (-harmFreq N ki.1) (t : AddCircle T))
  have hF₁ : ContinuousOn (Function.uncurry F) (v ×ˢ [[(0 : ℝ), T]]) :=
    ((continuous_fourier_coe T _).comp continuous_snd).continuousOn.mul
      ((continuous_apply ki.2).comp_continuousOn hf_v)
  have hL_cont : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ hillIntegrandCLM N T J ki.1 ki.2 p.1 p.2)
      (v ×ˢ [[(0 : ℝ), T]]) :=
    ((continuous_fourier_coe T _).comp continuous_snd).continuousOn.smul
      (ContinuousOn.clm_comp continuousOn_const
        (ContinuousOn.clm_comp (continuous_matrixMulVecCLM.comp_continuousOn hJ_v)
          ((continuous_fourierSynthesisCLM N T).comp continuous_snd).continuousOn))
  have hint := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (𝕜 := ℂ) hv_nhds hF₁
    (fun t ht X' hX' ↦ (hF_has t ht X' hX').differentiableAt.differentiableWithinAt)
    (hL_cont.congr fun ⟨X', t⟩ ⟨hX', ht⟩ ↦ (hF_has t ht X' hX').fderiv)
  rw [intervalIntegral.integral_congr fun t ht ↦
    (hF_has t ht X (mem_of_mem_nhds hv_nhds)).fderiv] at hint
  rw [show (fun X' ↦ fourierAnalysis hT N (fun t ↦ f t (fourierSynthesis N T X' t)) ki) =
      fun X' ↦ ((1 / T : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T, F X' t from funext fun X' ↦ by
    simp [fourierCoeffOn_eq_integral, F, smul_eq_mul, real_smul] ]
  exact hint.const_smul ((1 / T : ℝ) : ℂ)

/-- Fréchet differentiability of `X' ↦ hbmResidual hT A f N X'` matching
`truncatedHillMatrix` (`\eqref{eq:hillhbm:dRdX:matrix}`). -/
theorem hasFDerivAt_hbmResidual {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 < T)
    (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (J : ℝ → (ι → ℂ) → Matrix ι ι ℂ) (N : ℕ)
    (X : Fin (2 * N + 1) × ι → ℂ) {u : Set (Fin (2 * N + 1) × ι → ℂ)} (hu : u ∈ 𝓝 X)
    (hf_cont : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ f p.2 (fourierSynthesis N T p.1 p.2))
      (u ×ˢ [[(0 : ℝ), T]]))
    (hf_diff : ∀ t ∈ [[(0 : ℝ), T]], ∀ X' ∈ u,
      HasFDerivAt (f t) ((J t (fourierSynthesis N T X' t)).mulVecLin.toContinuousLinearMap)
        (fourierSynthesis N T X' t))
    (hJ_cont : ContinuousOn
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ J p.2 (fourierSynthesis N T p.1 p.2))
      (u ×ˢ [[(0 : ℝ), T]])) :
    HasFDerivAt (fun X' ↦ hbmResidual hT A f N X')
      ((truncatedHillMatrix hT A (fun t ↦ J t (fourierSynthesis N T X t)) N)
        |>.mulVecLin.toContinuousLinearMap) X := by
  classical
  let v := interior u
  have hv_nhds : v ∈ 𝓝 X := interior_mem_nhds.mpr hu
  have hJ_v := hJ_cont.mono (Set.prod_mono_left interior_subset)
  have hnl : HasFDerivAt
      (fun X' ↦ fourierAnalysis hT N (fun t ↦ f t (fourierSynthesis N T X' t)))
      (ContinuousLinearMap.pi fun ki ↦
        ((1 / T : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T, hillIntegrandCLM N T J ki.1 ki.2 X t) X :=
    hasFDerivAt_pi.mpr fun ki ↦ hasFDerivAt_fourierAnalysis_entry hT f J N X hv_nhds
      (hf_cont.mono (Set.prod_mono_left interior_subset))
      (fun t ht X' hX' ↦ hf_diff t ht X' (interior_subset hX')) hJ_v ki
  have hlin : HasFDerivAt (fun X' ↦ (angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X'))
      (((angularFreq T : ℂ) • (harmDiffDiag N ⊗ₖ A)).mulVecLin.toContinuousLinearMap) X := by
    rw [show (fun X' ↦ (angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X')) =
        fun X' ↦ ((angularFreq T : ℂ) • (harmDiffDiag N ⊗ₖ A)).mulVecLin.toContinuousLinearMap X'
      from funext fun X' ↦ by simp]
    exact ContinuousLinearMap.hasFDerivAt _
  have hL_eval (k : Fin (2 * N + 1)) (i : ι) (Y : Fin (2 * N + 1) × ι → ℂ) :
      (((1 / T : ℝ) : ℂ) • ∫ t in (0 : ℝ)..T, hillIntegrandCLM N T J k i X t) Y =
        ∑ m : Fin (2 * N + 1), ∑ j : ι,
          fourierCoeffOn hT (fun t ↦ J t (fourierSynthesis N T X t) i j)
            (harmFreq N k - harmFreq N m) * Y (m, j) := by
    have hJ_t : ContinuousOn (fun t ↦ J t (fourierSynthesis N T X t)) [[(0 : ℝ), T]] :=
      hJ_v.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨mem_of_mem_nhds hv_nhds, ht⟩
    have hL_int : IntervalIntegrable (fun t ↦ hillIntegrandCLM N T J k i X t) volume 0 T :=
      ((continuous_fourier_coe T _).continuousOn.smul
        (ContinuousOn.clm_comp continuousOn_const
          (ContinuousOn.clm_comp (continuous_matrixMulVecCLM.comp_continuousOn hJ_t)
            (continuous_fourierSynthesisCLM N T).continuousOn))).intervalIntegrable
    rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply hL_int Y]
    have hbody (t : ℝ) : hillIntegrandCLM N T J k i X t Y = ∑ m : Fin (2 * N + 1), ∑ j : ι,
        (fourier (-(harmFreq N k - harmFreq N m)) (t : AddCircle T) *
          J t (fourierSynthesis N T X t) i j) * Y (m, j) := by
      simp only [hillIntegrandCLM, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, matrixMulVecCLM_apply, fourierSynthesisCLM_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, fourierSynthesis_eq_sum_fourier]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hfm : fourier (-(harmFreq N k - harmFreq N m)) (t : AddCircle T) =
          fourier (-harmFreq N k) (t : AddCircle T) * fourier (harmFreq N m) (t : AddCircle T) := by
        rw [← fourier_add, neg_sub, sub_eq_add_neg, add_comm]
      rw [hfm]; ring
    have hJ_int (m : Fin (2 * N + 1)) (j : ι) : IntervalIntegrable
        (fun t ↦ (fourier (-(harmFreq N k - harmFreq N m)) (t : AddCircle T) *
          J t (fourierSynthesis N T X t) i j) * Y (m, j)) volume 0 T :=
      (((continuous_fourier_coe T _).continuousOn.mul
        ((continuous_matrix_entry i j).comp_continuousOn hJ_t)).mul
        continuousOn_const).intervalIntegrable
    simp_rw [hbody]
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      intervalIntegrable_finsetSum' _ fun j _ ↦ hJ_int m j, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hJ_int m j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, fourierCoeffOn_eq_integral, sub_zero]
    simp only [smul_eq_mul, real_smul, Complex.ofReal_div, Complex.ofReal_one]; ring
  rw [show (fun X' ↦ hbmResidual hT A f N X') = (fun X' ↦ fourierAnalysis hT N
      (fun t ↦ f t (fourierSynthesis N T X' t)) -
      (angularFreq T : ℂ) • ((harmDiffDiag N ⊗ₖ A) *ᵥ X')) from funext fun X' ↦ rfl]
  refine (hnl.sub hlin).congr_fderiv ?_
  ext Y ⟨k, i⟩
  rw [FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply, ContinuousLinearMap.pi_apply, hL_eval k i Y,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  rw [truncatedHillMatrix_eq_sub, Matrix.sub_mulVec, Pi.sub_apply]
  congr 1
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- State-space `C¹` corollary of `hasFDerivAt_hbmResidual` on an open orbit neighborhood `Ω`. -/
theorem hasFDerivAt_hbmResidual_of_continuousOn {ι : Type*} [Fintype ι] {T : ℝ}
    (hT : 0 < T) (A : Matrix ι ι ℂ) (f : ℝ → (ι → ℂ) → (ι → ℂ)) (J : ℝ → (ι → ℂ) → Matrix ι ι ℂ)
    (N : ℕ) (X : Fin (2 * N + 1) × ι → ℂ) {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hOrb : ∀ t ∈ [[(0 : ℝ), T]], fourierSynthesis N T X t ∈ Ω)
    (hf_cont : ContinuousOn (fun q : ℝ × (ι → ℂ) ↦ f q.1 q.2) ([[(0 : ℝ), T]] ×ˢ Ω))
    (hf_diff : ∀ t ∈ [[(0 : ℝ), T]], ∀ x ∈ Ω,
      HasFDerivAt (f t) ((J t x).mulVecLin.toContinuousLinearMap) x)
    (hJ_cont : ContinuousOn (fun q : ℝ × (ι → ℂ) ↦ J q.1 q.2) ([[(0 : ℝ), T]] ×ˢ Ω)) :
    HasFDerivAt (fun X' ↦ hbmResidual hT A f N X')
      ((truncatedHillMatrix hT A (fun t ↦ J t (fourierSynthesis N T X t)) N)
        |>.mulVecLin.toContinuousLinearMap) X := by
  have hsynth_cont : Continuous (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦
      fourierSynthesis N T p.1 p.2) :=
    continuous_pi fun i ↦ by
      simp only [fourierSynthesis_def]
      exact continuous_finsetSum' _ fun k _ ↦ ((continuous_apply (k, i)).comp continuous_fst).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).comp continuous_snd))
  have hsub_pre : ({X} ×ˢ [[(0 : ℝ), T]]) ⊆
      (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦ fourierSynthesis N T p.1 p.2) ⁻¹' Ω :=
    fun ⟨X', t⟩ ⟨hX', ht⟩ ↦ by subst hX'; exact hOrb t ht
  obtain ⟨u, _, hu_open, _, hXu, hTv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_uIcc (hΩ.preimage hsynth_cont) hsub_pre
  have hu_orb : ∀ p ∈ u ×ˢ [[(0 : ℝ), T]], fourierSynthesis N T p.1 p.2 ∈ Ω :=
    fun p hp ↦ huv ⟨hp.1, hTv hp.2⟩
  have hmap : Continuous (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦
      (p.2, fourierSynthesis N T p.1 p.2)) := continuous_snd.prodMk hsynth_cont
  have hmaps : Set.MapsTo (fun p : (Fin (2 * N + 1) × ι → ℂ) × ℝ ↦
      (p.2, fourierSynthesis N T p.1 p.2)) (u ×ˢ [[(0 : ℝ), T]]) ([[(0 : ℝ), T]] ×ˢ Ω) :=
    fun p hp ↦ ⟨hp.2, hu_orb p hp⟩
  exact hasFDerivAt_hbmResidual hT A f J N X (hu_open.mem_nhds (hXu rfl))
    (hf_cont.comp hmap.continuousOn hmaps)
    (fun t ht X' hX' ↦ hf_diff t ht (fourierSynthesis N T X' t) (hu_orb (X', t) ⟨hX', ht⟩))
    (hJ_cont.comp hmap.continuousOn hmaps)

end TruncatedHillMatrix

/-! ## 3. Concrete `6 × 6` Singular DAE Witness (`n = 2`, `N = 1`) -/

section ConcreteWitness

/-- Singular `2 × 2` pseudo-mass matrix `diag(1, 0)` for the `6 × 6` HBM witness. -/
def witnessA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
theorem witnessA_def : witnessA = Matrix.diagonal ![1, 0] := by rfl

/-- Nonlinear `2π`-periodic vector field for the `6 × 6` singular-DAE HBM witness. -/
noncomputable def witnessF (t : ℝ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 0 * x 1 + Complex.exp (Complex.I * (t : ℂ)), x 0 ^ 2 - x 1]
theorem witnessF_def (t : ℝ) (x : Fin 2 → ℂ) :
    witnessF t x = ![x 0 * x 1 + Complex.exp (Complex.I * (t : ℂ)), x 0 ^ 2 - x 1] := by rfl

/-- Exact state-space Jacobian `∂f/∂x` of `witnessF` at `(t, x)`. -/
def witnessJ (_t : ℝ) (x : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x 1, x 0; 2 * x 0, -1]
theorem witnessJ_def (t : ℝ) (x : Fin 2 → ℂ) :
    witnessJ t x = !![x 1, x 0; 2 * x 0, -1] := by rfl

/-- Explicit `N = 1` Hermitian Fourier coefficient vector for the `6 × 6` HBM witness. -/
def witnessX : Fin 3 × Fin 2 → ℂ
  | (⟨0, _⟩, ⟨0, _⟩) => 1 | (⟨1, _⟩, ⟨0, _⟩) => 1 | (⟨2, _⟩, ⟨0, _⟩) => 1
  | (⟨0, _⟩, ⟨1, _⟩) => Complex.I | (⟨1, _⟩, ⟨1, _⟩) => 2 | (⟨2, _⟩, ⟨1, _⟩) => -Complex.I

private theorem hasFDerivAt_witnessF (t : ℝ) (x : Fin 2 → ℂ) :
    HasFDerivAt (witnessF t) ((witnessJ t x).mulVecLin.toContinuousLinearMap) x := by
  let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
  let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  have h0 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 0 * y 1 + Complex.exp (Complex.I * (t : ℂ)))
      (x 1 • p0 + x 0 • p1) x :=
    ((p0.hasFDerivAt.mul p1.hasFDerivAt).add_const _).congr_fderiv
      (by ext1 v; simp [p0, p1]; ring)
  have h1 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ y 0 ^ 2 - y 1) ((2 * x 0) • p0 - p1) x := by
    rw [show (fun y : Fin 2 → ℂ ↦ y 0 ^ 2 - y 1) = fun y ↦ y 0 * y 0 - y 1 from
      funext fun y ↦ by simp [sq] ]
    exact ((p0.hasFDerivAt.mul p0.hasFDerivAt).sub p1.hasFDerivAt).congr_fderiv
      (by ext1 v; simp [p0, p1]; ring)
  have hpi : HasFDerivAt (witnessF t)
      (ContinuousLinearMap.pi ![x 1 • p0 + x 0 • p1, (2 * x 0) • p0 - p1]) x := by
    refine hasFDerivAt_pi.mpr fun i : Fin 2 ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  refine hpi.congr_fderiv ?_
  ext1 v; ext i; fin_cases i <;>
    simp [witnessJ_def, p0, p1, Matrix.mulVec, dotProduct, sub_eq_add_neg]

private theorem fourierCoeffOn_two_pi_add_fourier (m n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t : ℝ ↦ fourier m (t : AddCircle (2 * Real.pi))) n =
      (Pi.single m 1 : ℤ → ℂ) n := fourierCoeffOn_zero_fourier Real.two_pi_pos m n

/-- Non-degenerate `n = 2`, `N = 1` (`6 × 6`) singular DAE witness verifying singularity,
Hermitian reality, `ℱ ∘ ℱ⁻¹ = id`, erratum mismatch (`12 ≠ 6`), residual `R(X)(1, 0) = 2`,
and `HasFDerivAt` matching `truncatedHillMatrix`. -/
theorem witness_hbm_singular_dae :
    witnessA.det = 0 ∧ witnessA ≠ 0 ∧ witnessA ≠ 1 ∧
      (∀ t i, (fourierSynthesis 1 (2 * Real.pi) witnessX t i).im = 0) ∧
      fourierAnalysis Real.two_pi_pos 1 (fourierSynthesis 1 (2 * Real.pi) witnessX) = witnessX ∧
      Fintype.card ((Fin 3 × Fin 2) × Fin 2) = 12 ∧
      Fintype.card (Fin 3 × Fin 2) = 6 ∧
      Fintype.card ((Fin 3 × Fin 2) × Fin 2) ≠ Fintype.card (Fin 3 × Fin 2) ∧
      hbmResidual Real.two_pi_pos witnessA witnessF 1 witnessX (1, 0) = 2 ∧
      HasFDerivAt (fun X' ↦ hbmResidual Real.two_pi_pos witnessA witnessF 1 X')
        ((truncatedHillMatrix Real.two_pi_pos witnessA
          (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t)) 1)
            |>.mulVecLin.toContinuousLinearMap) witnessX ∧
      truncatedHillMatrix Real.two_pi_pos witnessA
        (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t)) 1 (0, 0) (0, 0) =
          2 + Complex.I ∧
      truncatedHillMatrix Real.two_pi_pos witnessA
        (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t)) 1 (0, 0) (2, 0) = 0 ∧
      truncatedHillMatrix Real.two_pi_pos witnessA
        (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t)) 1 (2, 0) (2, 0) =
          2 - Complex.I ∧
      truncatedHillMatrix Real.two_pi_pos witnessA
        (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t)) 1 (0, 1) (0, 1) =
          -1 := by
  have hdet : witnessA.det = 0 := by simp [witnessA_def]
  have hne0 : witnessA ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [witnessA_def] at this
  have hne1 : witnessA ≠ 1 := fun h ↦ by
    have := congrFun (congrFun h 1) 1; simp [witnessA_def] at this
  have h0_im : ∀ i : Fin 2, (witnessX (harmMidIdx 1, i)).im = 0 :=
    fun i ↦ by fin_cases i <;> simp [harmMidIdx_def, witnessX]
  have hstar : ∀ (k : Fin 1) (i : Fin 2),
      witnessX (harmNegIdx 1 k, i) = star (witnessX (harmPosIdx 1 k, i)) :=
    fun k i ↦ by fin_cases k; fin_cases i <;> simp [harmNegIdx_def, harmPosIdx_def, witnessX]
  have hf_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℂ) ↦ witnessF q.1 q.2)
      ([[(0 : ℝ), 2 * Real.pi]] ×ˢ Set.univ) :=
    (continuous_pi fun i ↦ by
      fin_cases i
      · change Continuous fun q : ℝ × (Fin 2 → ℂ) ↦
          q.2 0 * q.2 1 + Complex.exp (Complex.I * (q.1 : ℂ))
        fun_prop
      · change Continuous fun q : ℝ × (Fin 2 → ℂ) ↦ q.2 0 ^ 2 - q.2 1
        fun_prop).continuousOn
  have hJ_cont : ContinuousOn (fun q : ℝ × (Fin 2 → ℂ) ↦ witnessJ q.1 q.2)
      ([[(0 : ℝ), 2 * Real.pi]] ×ˢ Set.univ) :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i <;> fin_cases j
      · change Continuous fun q : ℝ × (Fin 2 → ℂ) ↦ q.2 1; fun_prop
      · change Continuous fun q : ℝ × (Fin 2 → ℂ) ↦ q.2 0; fun_prop
      · change Continuous fun q : ℝ × (Fin 2 → ℂ) ↦ 2 * q.2 0; fun_prop
      · change Continuous fun _ : ℝ × (Fin 2 → ℂ) ↦ (-1 : ℂ); fun_prop).continuousOn
  have hderiv := hasFDerivAt_hbmResidual_of_continuousOn Real.two_pi_pos witnessA witnessF
    witnessJ 1 witnessX (Ω := Set.univ) isOpen_univ (fun _ _ ↦ Set.mem_univ _) hf_cont
    (fun t _ x _ ↦ hasFDerivAt_witnessF t x) hJ_cont
  have hx0_fun : (fun t ↦ fourierSynthesis 1 (2 * Real.pi) witnessX t 0) = fun t : ℝ ↦
      fourier (-1) (t : AddCircle (2 * Real.pi)) + fourier 0 (t : AddCircle (2 * Real.pi)) +
        fourier 1 (t : AddCircle (2 * Real.pi)) := by
    ext t; rw [fourierSynthesis_eq_sum_fourier, Fin.sum_univ_three]; simp [witnessX]
  have hx1_fun : (fun t ↦ fourierSynthesis 1 (2 * Real.pi) witnessX t 1) = fun t : ℝ ↦
      Complex.I * fourier (-1) (t : AddCircle (2 * Real.pi)) +
        2 * fourier 0 (t : AddCircle (2 * Real.pi)) +
        (-Complex.I) * fourier 1 (t : AddCircle (2 * Real.pi)) := by
    ext t; rw [fourierSynthesis_eq_sum_fourier, Fin.sum_univ_three]; simp [witnessX]
  have hω : angularFreq (2 * Real.pi) = 1 := by simp [angularFreq_def]
  have hm (t : ℝ) (c : ℂ) (m n : ℤ) : fourier m (t : AddCircle (2 * Real.pi)) *
      (c * fourier n (t : AddCircle (2 * Real.pi))) =
      c * fourier (m + n) (t : AddCircle (2 * Real.pi)) := by
    rw [← mul_assoc, mul_comm (fourier m _), mul_assoc, ← fourier_add, add_comm]
  have hres10 : hbmResidual Real.two_pi_pos witnessA witnessF 1 witnessX (1, 0) = 2 := by
    rw [hbmResidual_apply, fourierAnalysis_apply]
    have hmid : harmFreq 1 (1 : Fin 3) = 0 := harmFreq_mid 1
    have hmul : ((harmDiffDiag 1 ⊗ₖ witnessA) *ᵥ witnessX) (1, 0) = 0 := by
      simp [harmDiffDiag_kronecker_mulVec]
    rw [hmul, mul_zero, sub_zero, hmid]
    let c5 : Fin 5 → ℂ := ![Complex.I, 2 + Complex.I, 2, 3 - Complex.I, -Complex.I]
    let k5 : Fin 5 → ℤ := ![(-2 : ℤ), -1, 0, 1, 2]
    have hf0 : (fun t ↦ witnessF t (fourierSynthesis 1 (2 * Real.pi) witnessX t) 0) =
        fun t : ℝ ↦ ∑ m : Fin 5, c5 m * fourier (k5 m) (t : AddCircle (2 * Real.pi)) := by
      ext t
      have hexp : Complex.exp (Complex.I * (t : ℂ)) =
          fourier 1 (t : AddCircle (2 * Real.pi)) := by rw [fourier_coe_eq_exp, hω]; simp
      simp only [witnessF_def, Matrix.cons_val_zero, Fin.sum_univ_five, c5, k5,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [congrFun hx0_fun t, congrFun hx1_fun t, hexp]
      simp only [add_mul, mul_add, hm, Int.reduceNeg, Int.reduceAdd, add_zero, zero_add,
        add_neg_cancel, neg_add_cancel]
      ring
    rw [hf0, fourierCoeffOn_finset_sum Real.two_pi_pos _ _
      fun m _ ↦ (intervalIntegrable_fourier _ _ 0 _).const_mul _]
    simp only [Fin.sum_univ_five, c5, k5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, fourierCoeffOn.const_mul, fourierCoeffOn_two_pi_add_fourier]
    simp
  have hJ00 (n : ℤ) : fourierCoeffOn Real.two_pi_pos
      (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t) 0 0) n =
        Complex.I * (Pi.single (-1 : ℤ) 1 : ℤ → ℂ) n + 2 * (Pi.single (0 : ℤ) 1 : ℤ → ℂ) n +
          (-Complex.I) * (Pi.single (1 : ℤ) 1 : ℤ → ℂ) n := by
    let c3 : Fin 3 → ℂ := ![Complex.I, 2, -Complex.I]
    let k3 : Fin 3 → ℤ := ![(-1 : ℤ), 0, 1]
    have heq : (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t) 0 0) =
        fun t : ℝ ↦ ∑ m : Fin 3, c3 m * fourier (k3 m) (t : AddCircle (2 * Real.pi)) := by
      ext t; simp only [witnessJ_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Fin.sum_univ_three, c3, k3, Matrix.cons_val_one, Matrix.cons_val]
      rw [congrFun hx1_fun t]
    rw [heq, fourierCoeffOn_finset_sum Real.two_pi_pos _ _
      fun m _ ↦ (intervalIntegrable_fourier _ _ 0 _).const_mul _]
    simp only [Fin.sum_univ_three, c3, k3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, fourierCoeffOn.const_mul, fourierCoeffOn_two_pi_add_fourier]
  have hJ11_0 : fourierCoeffOn Real.two_pi_pos
      (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t) 1 1) 0 = -1 := by
    rw [show (fun t ↦ witnessJ t (fourierSynthesis 1 (2 * Real.pi) witnessX t) 1 1) =
        fun t : ℝ ↦ (-1 : ℂ) * fourier 0 (t : AddCircle (2 * Real.pi)) from
      funext fun t ↦ by simp [witnessJ_def],
      fourierCoeffOn.const_mul, fourierCoeffOn_two_pi_add_fourier]
    simp
  refine ⟨hdet, hne0, hne1,
    fun t i ↦ fourierSynthesis_im_eq_zero_of_hermitian 1 (2 * Real.pi) h0_im hstar t i,
    fourierAnalysis_fourierSynthesis Real.two_pi_pos 1 witnessX,
    by decide, by decide, card_erratum_kronecker_ne (ι := Fin 2) (by decide) 1,
    hres10, hderiv, ?_, ?_, ?_, ?_⟩
  · rw [truncatedHillMatrix_topLeft, hJ00 0, hω]; simp [witnessA_def]
  · rw [show (2 : Fin 3) = ⟨2 * 1, by omega⟩ from rfl,
      truncatedHillMatrix_topRight Real.two_pi_pos _ _ (by decide),
      show -(2 * ((1 : ℕ) : ℤ)) = -2 from rfl, hJ00 (-2)]; simp
  · rw [show (2 : Fin 3) = ⟨2 * 1, by omega⟩ from rfl,
      truncatedHillMatrix_bottomRight, hJ00 0, hω]; simp [witnessA_def]
  · rw [truncatedHillMatrix_apply_diag, hJ11_0, hω]; simp [witnessA_def]

end ConcreteWitness

end Papers.arxiv_2607_17339
