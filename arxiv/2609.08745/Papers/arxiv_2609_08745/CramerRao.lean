module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2609_08745.BuresChi2
public import Papers.arxiv_2609_08745.PolyExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Cramér-Rao Bounds, QFI Additivity, and Polynomial Nuisance Parameterizations

This module formalizes Sections IV-A, IV-B, and IV-C of `arXiv:2609.08745v1` under standard
Lean axioms:
1. **Jordan Product, SLD Inner Product, SLD Operators, and QFI Matrix** (Section IV-A,
   `\eqref{eq:sld_lyapunov}`, `\eqref{eq:SLD_QFI_matrix}`): `jordanProd`, `sldInner`,
   `sldOperator`, `qfiMatrix`, symmetry, trace duality, positivity, and positive definiteness.
2. **POVMs and Multiparameter Helstrom-Holevo QCRB** (`\label{eq:loc_jac}`, lines 953–1047):
`Matrix.IsPOVM`, `povmExpect`, `povmCovMatrix`,
   `estimatorJacobian`, directional differentiation, unconditional multiparameter QCRB
   `multiparameter_qcrb_general`, locally unbiased form `multiparameter_qcrb_locally_unbiased`,
   and orthogonal nuisance reduction `prop_qcrb_local_orthogonal`.
3. **QFI Additivity over i.i.d. Copies** (Section IV-B, lines 1003–1018): `productSLD`,
   product Lyapunov rule `jordanProd_kroneckerPower_productSLD`, zero-expectation identity,
   and exact linear scaling `qfiMatrix_kroneckerPower` and `qfiMatrix_kroneckerPower_inv`.
4. **Explicit `(d^2 - 1)`-Parameter Nuisance Framework for Polynomial Functionals**
   (Section IV-C, `\eqref{local_framework:eq1}`–
   `\eqref{local_framework:eq5}`, lines 1022–1135): `tracelessHermSubspace` of finrank `d^2 - 1`,
   `centeredPolyGrad`, `primaryTangent`, `nuisanceSubspace` of finrank `d^2 - 2`, explicit basis
   construction, `localParamState`, open full-rank density neighborhood around `θ₀`,
   unbiasedness/orthogonality verification, single-copy and `n`-copy Cramér-Rao variance bounds
   `qcrb_localParamState_single_copy` and `qcrb_localParamState_n_copy`, and the stationary
   gradient remark `qVar_polyGrad_eq_zero_of_eq_smul_one`.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2609.08745v1`, Sections IV-A–IV-C,
lines 916–1135). Errata in this portion: none.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

private lemma re_smul_real (r : ℝ) (z : ℂ) : RCLike.re (r • z) = r * RCLike.re z := by simp

section JordanSLD

/-! ### Section IV-A: Jordan Product, SLD Inner Product, SLD Operator, and QFI Matrix -/

section JordanAndSLD

variable {α : Type*} [Fintype α]

/-- Matrix Jordan product `A ∘ B = (1 / 2) • (A * B + B * A)` (Section IV-A, line 939). -/
def jordanProd (A B : Matrix α α ℂ) : Matrix α α ℂ := (1 / 2 : ℂ) • (A * B + B * A)

theorem jordanProd_def (A B : Matrix α α ℂ) :
    jordanProd A B = (1 / 2 : ℂ) • (A * B + B * A) := rfl

theorem jordanProd_comm (A B : Matrix α α ℂ) : jordanProd A B = jordanProd B A := by
  rw [jordanProd_def, jordanProd_def, add_comm]

theorem jordanProd_self (A : Matrix α α ℂ) : jordanProd A A = A * A := by
  rw [jordanProd_def, ← two_smul ℂ (A * A), smul_smul]; norm_num

@[simp] theorem jordanProd_zero_right (A : Matrix α α ℂ) : jordanProd A 0 = 0 := by
  simp [jordanProd_def]

@[simp] theorem jordanProd_one_right [DecidableEq α] (A : Matrix α α ℂ) : jordanProd A 1 = A := by
  rw [jordanProd_def, Matrix.mul_one, Matrix.one_mul, ← two_smul ℂ A, smul_smul]; norm_num

theorem jordanProd_add_left (A₁ A₂ B : Matrix α α ℂ) :
    jordanProd (A₁ + A₂) B = jordanProd A₁ B + jordanProd A₂ B := by
  simp only [jordanProd_def, Matrix.add_mul, Matrix.mul_add, ← smul_add]; congr 1; abel

theorem jordanProd_add_right (A B₁ B₂ : Matrix α α ℂ) :
    jordanProd A (B₁ + B₂) = jordanProd A B₁ + jordanProd A B₂ := by
  rw [jordanProd_comm, jordanProd_add_left, jordanProd_comm A B₁, jordanProd_comm A B₂]

theorem jordanProd_smul_left (c : ℂ) (A B : Matrix α α ℂ) :
    jordanProd (c • A) B = c • jordanProd A B := by
  rw [jordanProd_def, jordanProd_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm]

theorem jordanProd_smul_right (c : ℂ) (A B : Matrix α α ℂ) :
    jordanProd A (c • B) = c • jordanProd A B := by
  rw [jordanProd_comm, jordanProd_smul_left, jordanProd_comm]

theorem jordanProd_real_smul_right (c : ℝ) (A B : Matrix α α ℂ) :
    jordanProd A (c • B) = c • jordanProd A B := jordanProd_smul_right (c : ℂ) A B

theorem jordanProd_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix α α ℂ)
    (B : Matrix α α ℂ) : jordanProd (∑ i ∈ s, f i) B = ∑ i ∈ s, jordanProd (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jordanProd_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, jordanProd_add_left, ih, Finset.sum_insert hi]

theorem jordanProd_sum_right {ι : Type*} (s : Finset ι) (A : Matrix α α ℂ)
    (f : ι → Matrix α α ℂ) : jordanProd A (∑ i ∈ s, f i) = ∑ i ∈ s, jordanProd A (f i) := by
  rw [jordanProd_comm, jordanProd_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ jordanProd_comm _ _

theorem conjTranspose_jordanProd (A B : Matrix α α ℂ) :
    (jordanProd A B)ᴴ = jordanProd Aᴴ Bᴴ := by
  simp [jordanProd_def, add_comm]

theorem isHermitian_jordanProd {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (jordanProd A B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_jordanProd, hA.eq, hB.eq]

/-- Trace duality of the Jordan product: `Tr[(A ∘ B) * C] = Tr[A * (B ∘ C)]`. -/
theorem trace_jordanProd_mul (A B C : Matrix α α ℂ) :
    (jordanProd A B * C).trace = (A * jordanProd B C).trace := by
  rw [jordanProd_def, jordanProd_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.mul_assoc A B C, Matrix.trace_mul_comm (B * A) C, ← Matrix.mul_assoc C B A,
    Matrix.trace_mul_comm (C * B) A]

theorem trace_mul_jordanProd (A B C : Matrix α α ℂ) :
    (A * jordanProd B C).trace = (jordanProd A B * C).trace := (trace_jordanProd_mul A B C).symm

theorem trace_jordanProd (A B : Matrix α α ℂ) : (jordanProd A B).trace = (A * B).trace := by
  rw [jordanProd_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm B A,
    ← two_mul, smul_eq_mul]; ring

/-- SLD inner product `⟨A, B⟩_ρ = Re Tr[ρ (A ∘ B)]` (Section IV-A/C, lines 944 and 1033). -/
def sldInner (ρ A B : Matrix α α ℂ) : ℝ := RCLike.re (ρ * jordanProd A B).trace

theorem sldInner_def (ρ A B : Matrix α α ℂ) :
    sldInner ρ A B = RCLike.re (ρ * jordanProd A B).trace := rfl

theorem sldInner_comm (ρ A B : Matrix α α ℂ) : sldInner ρ A B = sldInner ρ B A := by
  rw [sldInner_def, sldInner_def, jordanProd_comm]

theorem sldInner_add_left (ρ A₁ A₂ B : Matrix α α ℂ) :
    sldInner ρ (A₁ + A₂) B = sldInner ρ A₁ B + sldInner ρ A₂ B := by
  simp [sldInner_def, jordanProd_add_left, Matrix.mul_add, Matrix.trace_add]

theorem sldInner_add_right (ρ A B₁ B₂ : Matrix α α ℂ) :
    sldInner ρ A (B₁ + B₂) = sldInner ρ A B₁ + sldInner ρ A B₂ := by
  rw [sldInner_comm, sldInner_add_left, sldInner_comm ρ B₁ A, sldInner_comm ρ B₂ A]

theorem sldInner_smul_left (ρ : Matrix α α ℂ) (c : ℝ) (A B : Matrix α α ℂ) :
    sldInner ρ (c • A) B = c * sldInner ρ A B := by
  rw [sldInner_def, RCLike.real_smul_eq_coe_smul (K := ℂ), jordanProd_smul_left, Matrix.mul_smul,
    Matrix.trace_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ), re_smul_real, sldInner_def]

theorem sldInner_smul_right (ρ : Matrix α α ℂ) (c : ℝ) (A B : Matrix α α ℂ) :
    sldInner ρ A (c • B) = c * sldInner ρ A B := by
  rw [sldInner_comm, sldInner_smul_left, sldInner_comm]

theorem sldInner_sum_left {ι : Type*} (s : Finset ι) (ρ : Matrix α α ℂ)
    (f : ι → Matrix α α ℂ) (B : Matrix α α ℂ) :
    sldInner ρ (∑ i ∈ s, f i) B = ∑ i ∈ s, sldInner ρ (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sldInner_def, jordanProd_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, sldInner_add_left, ih, Finset.sum_insert hi]

theorem sldInner_sum_right {ι : Type*} (s : Finset ι) (ρ : Matrix α α ℂ)
    (A : Matrix α α ℂ) (f : ι → Matrix α α ℂ) :
    sldInner ρ A (∑ i ∈ s, f i) = ∑ i ∈ s, sldInner ρ A (f i) := by
  rw [sldInner_comm, sldInner_sum_left]; exact Finset.sum_congr rfl fun i _ ↦ sldInner_comm _ _ _

theorem sldInner_self_nonneg {ρ A : Matrix α α ℂ} (hρ : ρ.PosSemidef) (hA : A.IsHermitian) :
    0 ≤ sldInner ρ A A := by
  rw [sldInner_def, jordanProd_self]; nth_rw 1 [← hA.eq]
  exact re_trace_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self A)

theorem re_trace_posDef_mul_conjTranspose_mul_self_pos {ρ B : Matrix α α ℂ}
    (hρ : ρ.PosDef) (hB : B ≠ 0) : 0 < RCLike.re (ρ * (Bᴴ * B)).trace := by
  classical
  let U : Matrix α α ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let C : Matrix α α ℂ := B * U
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have htr : (ρ * (Bᴴ * B)).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * (Cᴴ * C)).trace := by
    have htr0 := congrArg (· * (Bᴴ * B)) hspec
    rw [htr0, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [C, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hC_ne : C ≠ 0 := fun hC ↦ hB <| by
    simpa [C, Matrix.mul_assoc, hU_mul] using congrArg (· * Uᴴ) hC
  obtain ⟨l₀, k₀, hlk₀⟩ : ∃ l₀ k₀ : α, C l₀ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hC_ne (Matrix.ext h)
  have hre : RCLike.re (ρ * (Bᴴ * B)).trace =
      ∑ k : α, hρ.isHermitian.eigenvalues k * ∑ l : α, ‖C l k‖ ^ 2 := by
    rw [htr]; simp only [Matrix.trace, Matrix.diag_apply, map_sum, RCLike.re_eq_complex_re]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diagonal_mul]
    simp only [Function.comp_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hsum_c : (∑ l : α, star (C l k) * C l k) = ((∑ l : α, ‖C l k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
    rw [hsum_c, show (RCLike.ofReal (hρ.isHermitian.eigenvalues k) : ℂ) =
        ((hρ.isHermitian.eigenvalues k : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hρ.eigenvalues_pos k).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hρ.eigenvalues_pos k₀)
      (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨l₀, Finset.mem_univ l₀, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hlk₀)⟩)⟩

theorem sldInner_pos_of_posDef {ρ A : Matrix α α ℂ}
    (hρ : ρ.PosDef) (hA : A.IsHermitian) (hAne : A ≠ 0) : 0 < sldInner ρ A A := by
  rw [sldInner_def, jordanProd_self]; nth_rw 1 [← hA.eq]
  exact re_trace_posDef_mul_conjTranspose_mul_self_pos hρ hAne

theorem sldInner_self_eq_qVar [DecidableEq α] {ρ A : Matrix α α ℂ}
    (hA : RCLike.re (ρ * A).trace = 0) : sldInner ρ A A = qVar ρ A := by
  rw [sldInner_def, jordanProd_self, qVar_def, qExpect_def, qExpect_def, sq,
    Matrix.trace_mul_comm (A * A) ρ, Matrix.trace_mul_comm A ρ, hA]; ring

/-- The Symmetric Logarithmic Derivative (SLD) operator `L` solving `ρ ∘ L = dρ`
(`\eqref{eq:sld_lyapunov}`, line 939). -/
def sldOperator (ρ dρ : Matrix α α ℂ) : Matrix α α ℂ := Matrix.lyapunovSolve ρ ((2 : ℂ) • dρ)

theorem sldOperator_def (ρ dρ : Matrix α α ℂ) :
    sldOperator ρ dρ = Matrix.lyapunovSolve ρ ((2 : ℂ) • dρ) := rfl

@[simp] theorem sldOperator_zero_right (ρ : Matrix α α ℂ) : sldOperator ρ 0 = 0 := by
  simp [sldOperator_def]

theorem isHermitian_sldOperator {ρ dρ : Matrix α α ℂ} (hρ : ρ.PosDef) (hd : dρ.IsHermitian) :
    (sldOperator ρ dρ).IsHermitian := by
  rw [sldOperator_def]; refine hρ.isHermitian_lyapunovSolve_of_isHermitian ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hd.eq]; simp

theorem jordanProd_sldOperator {ρ : Matrix α α ℂ} (hρ : ρ.PosDef) (dρ : Matrix α α ℂ) :
    jordanProd ρ (sldOperator ρ dρ) = dρ := by
  rw [jordanProd_def, sldOperator_def, hρ.mul_lyapunovSolve_add, smul_smul]; norm_num

theorem sldOperator_eq_of_eq {ρ dρ L : Matrix α α ℂ} (hρ : ρ.PosDef)
    (h : jordanProd ρ L = dρ) : sldOperator ρ dρ = L := by
  have hlyap : ρ * L + L * ρ = (2 : ℂ) • dρ := by
    simpa [jordanProd_def, smul_smul] using congrArg ((2 : ℂ) • ·) h
  rw [sldOperator_def, hρ.lyapunovSolve_eq_of_eq hlyap]

theorem sldOperator_jordanProd {ρ : Matrix α α ℂ} (hρ : ρ.PosDef) (L : Matrix α α ℂ) :
    sldOperator ρ (jordanProd ρ L) = L := sldOperator_eq_of_eq hρ rfl

/-- Expectation value of an SLD operator vanishes for any traceless tangent
(`Tr[ρ L] = 0`, lines 948–951). -/
theorem trace_mul_sldOperator_eq_zero {ρ dρ : Matrix α α ℂ} (hρ : ρ.PosDef)
    (hd : dρ.trace = 0) : (ρ * sldOperator ρ dρ).trace = 0 := by
  rw [← trace_jordanProd, jordanProd_sldOperator hρ, hd]

theorem linearIndependent_sldOperator {m : Type*} {ρ : Matrix α α ℂ} (hρ : ρ.PosDef)
    {dρ : m → Matrix α α ℂ} (hlin : LinearIndependent ℝ dρ) :
    LinearIndependent ℝ (fun j ↦ sldOperator ρ (dρ j)) := by
  refine linearIndependent_iff'.mpr fun s g hg j hj ↦ ?_
  have h0 : ∑ i ∈ s, g i • dρ i = 0 := by
    have hsum := congrArg (jordanProd ρ) hg
    simp only [jordanProd_zero_right, jordanProd_sum_right, jordanProd_real_smul_right,
      jordanProd_sldOperator hρ] at hsum
    exact hsum
  exact linearIndependent_iff'.mp hlin s g h0 j hj

end JordanAndSLD

section QFIMatrix

variable {α m : Type*} [Fintype α]

/-- SLD Quantum Fisher Information (QFI) matrix `J_{ij} = ⟨L_i, L_j⟩_ρ`
(`\eqref{eq:SLD_QFI_matrix}`, line 944). -/
def qfiMatrix (ρ : Matrix α α ℂ) (L : m → Matrix α α ℂ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ sldInner ρ (L i) (L j)

theorem qfiMatrix_def (ρ : Matrix α α ℂ) (L : m → Matrix α α ℂ) :
    qfiMatrix ρ L = Matrix.of fun i j ↦ sldInner ρ (L i) (L j) := rfl

@[simp] theorem qfiMatrix_apply (ρ : Matrix α α ℂ) (L : m → Matrix α α ℂ) (i j : m) :
    qfiMatrix ρ L i j = sldInner ρ (L i) (L j) := rfl

theorem qfiMatrix_isSymm (ρ : Matrix α α ℂ) (L : m → Matrix α α ℂ) : (qfiMatrix ρ L).IsSymm := by
  ext i j; simp [sldInner_comm]

theorem dotProduct_mulVec_qfiMatrix [Fintype m] (ρ : Matrix α α ℂ) (L : m → Matrix α α ℂ)
    (u : m → ℝ) :
    u ⬝ᵥ (qfiMatrix ρ L *ᵥ u) = sldInner ρ (∑ i, u i • L i) (∑ i, u i • L i) := by
  rw [sldInner_sum_left]; simp_rw [sldInner_sum_right, sldInner_smul_left, sldInner_smul_right]
  simp only [dotProduct, Matrix.mulVec, qfiMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [Fintype α] in
private lemma isHermitian_sum_smul [Fintype m] (v : m → ℝ) {L : m → Matrix α α ℂ}
    (hL : ∀ i, (L i).IsHermitian) : (∑ i, v i • L i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hL i).smul (IsSelfAdjoint.all (v i))

theorem qfiMatrix_posSemidef [Finite m] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    {L : m → Matrix α α ℂ} (hL : ∀ i, (L i).IsHermitian) :
    (qfiMatrix ρ L).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using qfiMatrix_isSymm ρ L) ?_
  intro u; rw [star_trivial, dotProduct_mulVec_qfiMatrix]
  exact sldInner_self_nonneg hρ (isHermitian_sum_smul u hL)

theorem qfiMatrix_posDef [Finite m] {ρ : Matrix α α ℂ} (hρ : ρ.PosDef)
    {L : m → Matrix α α ℂ} (hL : ∀ i, (L i).IsHermitian) (hlin : LinearIndependent ℝ L) :
    (qfiMatrix ρ L).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simpa using qfiMatrix_isSymm ρ L) ?_
  intro u hu; rw [star_trivial, dotProduct_mulVec_qfiMatrix]
  have hne : ∑ i, u i • L i ≠ 0 :=
    fun h0 ↦ hu (funext (Fintype.linearIndependent_iff.mp hlin u h0))
  exact sldInner_pos_of_posDef hρ (isHermitian_sum_smul u hL) hne

end QFIMatrix

end JordanSLD

section MultiparameterQCRB

/-! ### Section IV-A/B: POVMs and Unconditional Multiparameter Helstrom-Holevo QCRB -/

section POVMDefs

variable {α Ω m : Type*} [Fintype Ω]

/-- Expected value `𝔼_ρ[θ̂^i] = ∑_x θ̂^i(x) Re Tr[ρ M_x]` of estimator component `i`
(line 955). -/
def povmExpect [Fintype α] (ρ : Matrix α α ℂ) (M : Ω → Matrix α α ℂ)
    (est : Ω → m → ℝ) (i : m) : ℝ :=
  ∑ x : Ω, est x i * RCLike.re (ρ * M x).trace

theorem povmExpect_def [Fintype α] (ρ : Matrix α α ℂ) (M : Ω → Matrix α α ℂ) (est : Ω → m → ℝ)
    (i : m) : povmExpect ρ M est i = ∑ x : Ω, est x i * RCLike.re (ρ * M x).trace := rfl

/-- Estimator covariance matrix `Cov(θ̂)_{ij} = ∑_x (θ̂^i(x) - μ_i)(θ̂^j(x) - μ_j) Re Tr[ρ M_x]`
(line 970). -/
def povmCovMatrix [Fintype α] (ρ : Matrix α α ℂ) (M : Ω → Matrix α α ℂ) (est : Ω → m → ℝ)
    (mean : m → ℝ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ ∑ x : Ω, (est x i - mean i) * (est x j - mean j) * RCLike.re (ρ * M x).trace

theorem povmCovMatrix_def [Fintype α] (ρ : Matrix α α ℂ) (M : Ω → Matrix α α ℂ)
    (est : Ω → m → ℝ) (mean : m → ℝ) :
    povmCovMatrix ρ M est mean = Matrix.of fun i j ↦
      ∑ x : Ω, (est x i - mean i) * (est x j - mean j) * RCLike.re (ρ * M x).trace := rfl

@[simp] theorem povmCovMatrix_apply [Fintype α] (ρ : Matrix α α ℂ) (M : Ω → Matrix α α ℂ)
    (est : Ω → m → ℝ) (mean : m → ℝ) (i j : m) : povmCovMatrix ρ M est mean i j =
      ∑ x : Ω, (est x i - mean i) * (est x j - mean j) * RCLike.re (ρ * M x).trace := rfl

theorem povmCovMatrix_isSymm [Fintype α] (ρ : Matrix α α ℂ) (M : Ω → Matrix α α ℂ)
    (est : Ω → m → ℝ) (mean : m → ℝ) : (povmCovMatrix ρ M est mean).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, povmCovMatrix_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Local Jacobian `(J_E)_{ij} = ∑_x θ̂^i(x) Re Tr[(∂_j ρ) M_x]` (`\eqref{eq:loc_jac}`). -/
def estimatorJacobian [Fintype α] (M : Ω → Matrix α α ℂ) (est : Ω → m → ℝ)
    (dρ : m → Matrix α α ℂ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ ∑ x : Ω, est x i * RCLike.re (dρ j * M x).trace

theorem estimatorJacobian_def [Fintype α] (M : Ω → Matrix α α ℂ) (est : Ω → m → ℝ)
    (dρ : m → Matrix α α ℂ) : estimatorJacobian M est dρ =
      Matrix.of fun i j ↦ ∑ x : Ω, est x i * RCLike.re (dρ j * M x).trace := rfl

@[simp] theorem estimatorJacobian_apply [Fintype α] (M : Ω → Matrix α α ℂ) (est : Ω → m → ℝ)
    (dρ : m → Matrix α α ℂ) (i j : m) :
    estimatorJacobian M est dρ i j = ∑ x : Ω, est x i * RCLike.re (dρ j * M x).trace := rfl

theorem hasDerivAt_povmExpect_of_entrywise [Fintype α] [DecidableEq m]
    {ρ : (m → ℝ) → Matrix α α ℂ} {θ₀ : m → ℝ} {dρ : m → Matrix α α ℂ}
    (M : Ω → Matrix α α ℂ) (est : Ω → m → ℝ) (i j : m)
    (hderiv : ∀ a b, HasDerivAt (fun s : ℝ ↦ ρ (θ₀ + s • Pi.single j 1) a b) (dρ j a b) 0) :
    HasDerivAt (fun s : ℝ ↦ povmExpect (ρ (θ₀ + s • Pi.single j 1)) M est i)
      (estimatorJacobian M est dρ i j) 0 := by
  have htr (x : Ω) : HasDerivAt (fun s : ℝ ↦ (ρ (θ₀ + s • Pi.single j 1) * M x).trace)
      (dρ j * M x).trace 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (hderiv a b).mul_const (M x b a)
  have hre (x : Ω) : HasDerivAt (fun s : ℝ ↦ RCLike.re (ρ (θ₀ + s • Pi.single j 1) * M x).trace)
      (RCLike.re (dρ j * M x).trace) 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (htr x)
  simp_rw [povmExpect_def, estimatorJacobian_apply]
  exact HasDerivAt.fun_sum fun x _ ↦ (hre x).const_mul (est x i)

theorem hasDerivAt_povmExpect [Fintype α] [DecidableEq m]
    {ρ : (m → ℝ) → Matrix α α ℂ} {θ₀ : m → ℝ} {dρ : m → Matrix α α ℂ} (M : Ω → Matrix α α ℂ)
    (est : Ω → m → ℝ) (i j : m)
    (hderiv : HasDerivAt (fun s : ℝ ↦ ρ (θ₀ + s • Pi.single j 1)) (dρ j) 0) :
    HasDerivAt (fun s : ℝ ↦ povmExpect (ρ (θ₀ + s • Pi.single j 1)) M est i)
      (estimatorJacobian M est dρ i j) 0 := by
  refine hasDerivAt_povmExpect_of_entrywise M est i j fun a b ↦ ?_
  let E : Matrix α α ℂ →L[ℝ] ℂ :=
    { toFun := fun A ↦ A a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_id.matrix_elem a b }
  refine HasFDerivAtFilter.of_isLittleOTVS <|
    (E.isBigOTVS_comp.trans_isLittleOTVS hderiv.isLittleOTVS).congr_left fun p ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, map_sub, map_smul]
  rfl

end POVMDefs

section HelstromHolevoQCRB

variable {α Ω m : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]

/-- **Full Unconditional Multiparameter Helstrom-Holevo Quantum Cramér-Rao Bound**
(Section IV-A, line 970): for any full-rank state `ρ`, linearly independent traceless Hermitian
tangents `dρ`, POVM `M`, estimator `est`, and reference vector `mean`,
`Cov(est) - J_E * J⁻¹ * J_Eᵀ ≥ 0`. -/
theorem multiparameter_qcrb_general [Fintype m] [DecidableEq m] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosDef) {dρ : m → Matrix α α ℂ} (hd_herm : ∀ j, (dρ j).IsHermitian)
    (hd_tr : ∀ j, (dρ j).trace = 0) (hlin : LinearIndependent ℝ dρ)
    {M : Ω → Matrix α α ℂ} (hM : Matrix.IsPOVM M) (est : Ω → m → ℝ) (mean : m → ℝ) :
    let L : m → Matrix α α ℂ := fun j ↦ sldOperator ρ (dρ j)
    let J_E : Matrix m m ℝ := estimatorJacobian M est dρ
    (povmCovMatrix ρ M est mean - J_E * (qfiMatrix ρ L)⁻¹ * J_Eᵀ).PosSemidef := by
  intro L J_E; set J : Matrix m m ℝ := qfiMatrix ρ L
  rcases Matrix.isPOVM_iff.mp hM with ⟨hM_psd, hM_sum⟩
  have hL_herm : ∀ j, (L j).IsHermitian := fun j ↦ isHermitian_sldOperator hρ (hd_herm j)
  have hJ : J.PosDef := qfiMatrix_posDef hρ hL_herm (linearIndependent_sldOperator hρ hlin)
  have hJinv_symm : (J⁻¹).IsSymm := by simpa using hJ.inv.isHermitian
  have hDiff_herm : (povmCovMatrix ρ M est mean - J_E * J⁻¹ * J_Eᵀ).IsHermitian := by
    have hsymm : (povmCovMatrix ρ M est mean - J_E * J⁻¹ * J_Eᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, (povmCovMatrix_isSymm ρ M est mean).eq,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJinv_symm.eq,
        Matrix.mul_assoc]
    simpa using hsymm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hDiff_herm fun u ↦ ?_
  rw [star_trivial]
  let w : m → ℝ := J_Eᵀ *ᵥ u; let v : m → ℝ := J⁻¹ *ᵥ w
  let T : Ω → ℝ := fun x ↦ ∑ i : m, u i * (est x i - mean i)
  let A_v : Matrix α α ℂ := ∑ j : m, v j • L j
  have hAv_herm : A_v.IsHermitian := isHermitian_sum_smul v hL_herm
  let B : Ω → Matrix α α ℂ := fun x ↦ T x • (1 : Matrix α α ℂ) - A_v
  have hB_herm (x : Ω) : (B x).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (T x))).sub hAv_herm
  have hnonneg : 0 ≤ ∑ x : Ω, RCLike.re (ρ * (B x * M x * B x)).trace := by
    refine Finset.sum_nonneg fun x _ ↦ re_trace_mul_nonneg hρ.posSemidef ?_
    nth_rw 2 [← (hB_herm x).eq]; exact (hM_psd x).mul_mul_conjTranspose_same (B x)
  have hterm (x : Ω) : RCLike.re (ρ * (B x * M x * B x)).trace =
      (T x ^ 2 * RCLike.re (ρ * M x).trace -
        T x * RCLike.re (ρ * (A_v * M x + M x * A_v)).trace) +
        RCLike.re (ρ * (A_v * M x * A_v)).trace := by
    have hBM : B x * M x * B x =
        T x ^ 2 • M x - T x • (A_v * M x + M x * A_v) + A_v * M x * A_v := by
      dsimp only [B]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one,
        Matrix.smul_mul, smul_smul, ← sq, smul_add]; abel
    rw [hBM, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, map_add, map_sub, re_smul_real,
      re_smul_real]
  have hP1 : (∑ x : Ω, T x ^ 2 * RCLike.re (ρ * M x).trace) =
      u ⬝ᵥ (povmCovMatrix ρ M est mean *ᵥ u) := by
    have hsq (x : Ω) : T x ^ 2 * RCLike.re (ρ * M x).trace =
        ∑ i : m, ∑ j : m, u i * (est x i - mean i) * (est x j - mean j) *
          RCLike.re (ρ * M x).trace * u j := by
      simp only [T, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsq]; rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, povmCovMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hJord : jordanProd ρ A_v = ∑ j : m, v j • dρ j := by
    simp [A_v, L, jordanProd_sum_right, jordanProd_real_smul_right, jordanProd_sldOperator hρ]
  have hP2_term (x : Ω) : RCLike.re (ρ * (A_v * M x + M x * A_v)).trace =
      2 * ∑ j : m, v j * RCLike.re (dρ j * M x).trace := by
    have htr : (ρ * (A_v * M x + M x * A_v)).trace =
        ((2 : ℂ) • jordanProd ρ A_v * M x).trace := by
      rw [jordanProd_def, smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul,
        Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
        Matrix.mul_assoc ρ A_v, ← Matrix.mul_assoc ρ (M x) A_v,
        Matrix.trace_mul_comm (ρ * M x) A_v, ← Matrix.mul_assoc A_v ρ (M x)]
    rw [htr, hJord, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      two_smul ℂ, map_add, ← two_mul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, re_smul_real]
  have hP2 : (∑ x : Ω, T x * RCLike.re (ρ * (A_v * M x + M x * A_v)).trace) =
      2 * (u ⬝ᵥ (J_E *ᵥ v)) := by
    simp_rw [hP2_term]
    have htr_zero (j : m) : ∑ x : Ω, RCLike.re (dρ j * M x).trace = 0 := by
      rw [show (∑ x : Ω, RCLike.re (dρ j * M x).trace) =
          RCLike.re (dρ j * ∑ x : Ω, M x).trace by rw [Matrix.mul_sum, Matrix.trace_sum, map_sum],
        hM_sum, Matrix.mul_one, hd_tr j, map_zero]
    have hsub (x : Ω) : T x * (2 * ∑ j : m, v j * RCLike.re (dρ j * M x).trace) =
        2 * ∑ i : m, ∑ j : m,
          u i * v j * ((est x i - mean i) * RCLike.re (dρ j * M x).trace) := by
      rw [mul_left_comm]; congr 1; dsimp only [T]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsub, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hkill (i j : m) :
        (∑ x : Ω, (est x i - mean i) * RCLike.re (dρ j * M x).trace) = J_E i j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, htr_zero j, mul_zero, sub_zero]
      rfl
    simp only [dotProduct, Matrix.mulVec]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hkill]; ring
  have hP3 : (∑ x : Ω, RCLike.re (ρ * (A_v * M x * A_v)).trace) = v ⬝ᵥ (J *ᵥ v) := by
    have hcyc (x : Ω) : (ρ * (A_v * M x * A_v)).trace = (A_v * ρ * A_v * M x).trace := by
      rw [show ρ * (A_v * M x * A_v) = (ρ * A_v * M x) * A_v by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    simp_rw [hcyc]
    rw [← map_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hM_sum, Matrix.mul_one,
      show A_v * ρ * A_v = (A_v * ρ) * A_v by rfl, Matrix.trace_mul_comm (A_v * ρ) A_v,
      ← Matrix.mul_assoc, ← jordanProd_self A_v, Matrix.trace_mul_comm (jordanProd A_v A_v) ρ,
      ← sldInner_def, ← dotProduct_mulVec_qfiMatrix]
  have hsum_eq : (∑ x : Ω, RCLike.re (ρ * (B x * M x * B x)).trace) =
      u ⬝ᵥ (povmCovMatrix ρ M est mean *ᵥ u) - 2 * (u ⬝ᵥ (J_E *ᵥ v)) + v ⬝ᵥ (J *ᵥ v) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP1, hP2, hP3]
  have hvec : u ᵥ* J_E = w := by
    ext j; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hw1 : u ⬝ᵥ (J_E *ᵥ v) = w ⬝ᵥ (J⁻¹ *ᵥ w) := by rw [Matrix.dotProduct_mulVec, hvec]
  have hw2 : v ⬝ᵥ (J *ᵥ v) = w ⬝ᵥ (J⁻¹ *ᵥ w) := by
    have hJJ := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ.det_pos.ne')
    have hJv : J *ᵥ v = w := by dsimp only [v]; rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
    rw [hJv, dotProduct_comm]
  have hw3 : u ⬝ᵥ ((J_E * J⁻¹ * J_Eᵀ) *ᵥ u) = w ⬝ᵥ (J⁻¹ *ᵥ w) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hvec]
  rw [Matrix.sub_mulVec, dotProduct_sub]; linarith [hnonneg, hsum_eq, hw1, hw2, hw3]

/-- Standard locally unbiased multiparameter QCRB `Cov(est) ≥ J⁻¹` (line 976). -/
theorem multiparameter_qcrb_locally_unbiased [Fintype m] [DecidableEq m] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosDef) {dρ : m → Matrix α α ℂ} (hd_herm : ∀ j, (dρ j).IsHermitian)
    (hd_tr : ∀ j, (dρ j).trace = 0) (hlin : LinearIndependent ℝ dρ)
    {M : Ω → Matrix α α ℂ} (hM : Matrix.IsPOVM M) (est : Ω → m → ℝ) (mean : m → ℝ)
    (hjac : estimatorJacobian M est dρ = 1) :
    let L : m → Matrix α α ℂ := fun j ↦ sldOperator ρ (dρ j)
    (povmCovMatrix ρ M est mean - (qfiMatrix ρ L)⁻¹).PosSemidef := by
  simpa [hjac] using multiparameter_qcrb_general hρ hd_herm hd_tr hlin hM est mean

omit [DecidableEq α] in
theorem qfiMatrix_inv_diag_eq_of_orthogonal [Fintype m] [DecidableEq m] {ρ : Matrix α α ℂ}
    {L : m → Matrix α α ℂ} (hJ : (qfiMatrix ρ L).PosDef) {i₀ : m}
    (horth : ∀ j ≠ i₀, sldInner ρ (L i₀) (L j) = 0) :
    (qfiMatrix ρ L)⁻¹ i₀ i₀ = (sldInner ρ (L i₀) (L i₀))⁻¹ := by
  let J : Matrix m m ℝ := qfiMatrix ρ L; let c : ℝ := J i₀ i₀
  let e : m → ℝ := Pi.single i₀ (1 : ℝ); let v : m → ℝ := c⁻¹ • e
  have hJv : J *ᵥ v = e := by
    ext k; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single]
    by_cases hk : k = i₀
    · subst hk; dsimp only [c, e]
      simp only [MulOpposite.op_one, Pi.smul_apply, Matrix.col_apply, one_smul,
        Pi.single_eq_same]
      exact inv_mul_cancel₀ hJ.diag_pos.ne'
    · have hz : J k i₀ = 0 := by simpa [J, sldInner_comm] using horth k hk
      simp [e, hk, hz]
  have hinv_eq : J⁻¹ *ᵥ e = v := by
    have hJJ := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ.det_pos.ne')
    rw [← hJv, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
  calc (J⁻¹) i₀ i₀ = (J⁻¹ *ᵥ e) i₀ := by simp [e, Matrix.mulVec_single]
    _ = c⁻¹ := by simp [hinv_eq, v, e]

/-- **Proposition (`\label{prop:qcrb_loca}`, line 1045)**: under local unbiasedness at target
index `i₀` and SLD orthogonality to all nuisance parameters `j ≠ i₀`, the target variance is bounded
below by `⟨L_{i₀}, L_{i₀}⟩_ρ⁻¹`. Holds without requiring global Jacobian identity on nuisance
rows. -/
theorem prop_qcrb_local_orthogonal [Finite m] {ρ : Matrix α α ℂ} (hρ : ρ.PosDef)
    {dρ : m → Matrix α α ℂ} (hd_herm : ∀ j, (dρ j).IsHermitian)
    (hd_tr : ∀ j, (dρ j).trace = 0) (hlin : LinearIndependent ℝ dρ)
    {M : Ω → Matrix α α ℂ} (hM : Matrix.IsPOVM M) (est : Ω → m → ℝ) (mean : m → ℝ)
    {i₀ : m}
    (horth : ∀ j ≠ i₀, sldInner ρ (sldOperator ρ (dρ i₀)) (sldOperator ρ (dρ j)) = 0)
    (hjac_diag : estimatorJacobian M est dρ i₀ i₀ = 1)
    (hjac_off : ∀ j ≠ i₀, estimatorJacobian M est dρ i₀ j = 0) :
    (sldInner ρ (sldOperator ρ (dρ i₀)) (sldOperator ρ (dρ i₀)))⁻¹ ≤
      povmCovMatrix ρ M est mean i₀ i₀ := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let L : m → Matrix α α ℂ := fun j ↦ sldOperator ρ (dρ j)
  let J : Matrix m m ℝ := qfiMatrix ρ L; let J_E : Matrix m m ℝ := estimatorJacobian M est dρ
  have hJ : J.PosDef := qfiMatrix_posDef hρ (fun j ↦ isHermitian_sldOperator hρ (hd_herm j))
    (linearIndependent_sldOperator hρ hlin)
  have hdiag : 0 ≤ (povmCovMatrix ρ M est mean - J_E * J⁻¹ * J_Eᵀ) i₀ i₀ :=
    (multiparameter_qcrb_general hρ hd_herm hd_tr hlin hM est mean).diag_nonneg
  have hrow (j : m) : J_E i₀ j = if j = i₀ then 1 else 0 := by
    split_ifs with hj <;> [exact hj ▸ hjac_diag; exact hjac_off j hj]
  have hquad : (J_E * J⁻¹ * J_Eᵀ) i₀ i₀ = (J⁻¹) i₀ i₀ := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, hrow]
    simp [Finset.sum_ite_eq']
  rw [Matrix.sub_apply, hquad, qfiMatrix_inv_diag_eq_of_orthogonal hJ horth] at hdiag; linarith

theorem prop_qcrb_local_orthogonal_of_jac_eq_one [Finite m] [DecidableEq m]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosDef) {dρ : m → Matrix α α ℂ}
    (hd_herm : ∀ j, (dρ j).IsHermitian) (hd_tr : ∀ j, (dρ j).trace = 0)
    (hlin : LinearIndependent ℝ dρ) {M : Ω → Matrix α α ℂ} (hM : Matrix.IsPOVM M)
    (est : Ω → m → ℝ) (mean : m → ℝ) {i₀ : m}
    (horth : ∀ j ≠ i₀, sldInner ρ (sldOperator ρ (dρ i₀)) (sldOperator ρ (dρ j)) = 0)
    (hjac : estimatorJacobian M est dρ = 1) :
    (sldInner ρ (sldOperator ρ (dρ i₀)) (sldOperator ρ (dρ i₀)))⁻¹ ≤
      povmCovMatrix ρ M est mean i₀ i₀ :=
  prop_qcrb_local_orthogonal hρ hd_herm hd_tr hlin hM est mean horth
    (by rw [hjac, Matrix.one_apply_eq]) (fun j hj ↦ by rw [hjac, Matrix.one_apply_ne hj.symm])

end HelstromHolevoQCRB

end MultiparameterQCRB

section QFIAdditivity

/-! ### Section IV-B: Additivity of QFI over `ρ^{⊗ n}` (lines 1003–1018) -/

section ProductSLD

variable {d : Type*} [DecidableEq d]

/-- Additive `n`-copy SLD operator `∑_{a=0}^{n-1} L^{(a)}` on `(Fin n → d)`. -/
def productSLD (n : ℕ) (L : Matrix d d ℂ) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  ∑ a : Fin n, Matrix.subsystemLift a L

theorem productSLD_def (n : ℕ) (L : Matrix d d ℂ) :
    productSLD n L = ∑ a : Fin n, Matrix.subsystemLift a L := rfl

theorem productSLD_eq_multiKroneckerSum (n : ℕ) (L : Matrix d d ℂ) :
    productSLD n L = Matrix.multiKroneckerSum (fun _ : Fin n ↦ L) := by
  rw [productSLD_def, Matrix.multiKroneckerSum_def]

theorem linearIndependent_productSLD [Nonempty d] {n : ℕ} (hn : n ≠ 0) {m : Type*}
    {L : m → Matrix d d ℂ} (hlin : LinearIndependent ℝ L) :
    LinearIndependent ℝ (fun j ↦ productSLD n (L j)) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj ↦ ?_
  let A : Matrix d d ℂ := ∑ i ∈ s, g i • L i
  have hprod0 : productSLD n A = 0 := by
    have hsum : (∑ i ∈ s, g i • productSLD n (L i)) = productSLD n A := by
      dsimp only [A]; simp_rw [productSLD_def, Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      clear hg hj
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, Matrix.subsystemLift_add,
          Matrix.subsystemLift_smul]
    rwa [hsum] at hg
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  rw [productSLD_eq_multiKroneckerSum, Matrix.multiKroneckerSum_eq_zero_iff] at hprod0
  obtain ⟨α, hαsum, hαeq⟩ := hprod0
  have hsumA : (n : ℂ) • A = 0 := by
    calc (n : ℂ) • A = ∑ _a : Fin n, A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      _ = (∑ a : Fin n, α a) • (1 : Matrix d d ℂ) := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun a _ ↦ hαeq a
      _ = 0 := by rw [hαsum, zero_smul]
  have hA0 : A = 0 := by
    have h0 := congrArg ((n : ℂ)⁻¹ • ·) hsumA
    rwa [smul_smul, inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr hn), one_smul,
      smul_zero] at h0
  exact linearIndependent_iff'.mp hlin s g hA0 j hj

private lemma sitePerm_injective_local {ι R : Type*} [DecidableEq ι] {α : ι → Type*} (i : ι) :
    Function.Injective (Matrix.sitePerm (R := R) (α := α) i) := fun _ _ h ↦
  Matrix.submatrix_injective (Matrix.piSplitRight i α).symm.surjective
    (Matrix.piSplitRight i α).symm.surjective (by simpa [Matrix.sitePerm_def] using h)

private lemma jordanProd_kroneckerPower_subsystemLift [Fintype d] {n : ℕ} (a : Fin n)
    (ρ L : Matrix d d ℂ) :
    jordanProd (ρ.kroneckerPower (Fin n)) (Matrix.subsystemLift a L) =
      Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a (jordanProd ρ L)) := by
  apply sitePerm_injective_local a
  have hupd : Matrix.sitePerm a
        (Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a (jordanProd ρ L))) =
      Matrix.piKronecker (fun _ : {j : Fin n // j ≠ a} ↦ ρ) ⊗ₖ jordanProd ρ L := by
    rw [Matrix.sitePerm_piKronecker, Function.update_self,
      show (fun j : {j : Fin n // j ≠ a} ↦
          Function.update (fun _ : Fin n ↦ ρ) a (jordanProd ρ L) j.1) = fun _ ↦ ρ from
        funext fun j ↦ Function.update_of_ne j.2 _ _]
  have hrho : Matrix.sitePerm a (ρ.kroneckerPower (Fin n)) =
      Matrix.piKronecker (fun _ : {j : Fin n // j ≠ a} ↦ ρ) ⊗ₖ ρ := by
    rw [kroneckerPower_eq_piKronecker, Matrix.sitePerm_piKronecker]
  rw [hupd, jordanProd_def, Matrix.sitePerm_smul, Matrix.sitePerm_add, Matrix.sitePerm_mul,
    Matrix.sitePerm_mul, hrho, Matrix.sitePerm_subsystemLift_self, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.kronecker_add,
    ← Matrix.kronecker_smul, jordanProd_def]

theorem jordanProd_kroneckerPower_productSLD [Fintype d] (n : ℕ) (ρ L : Matrix d d ℂ) :
    jordanProd (ρ.kroneckerPower (Fin n)) (productSLD n L) =
      ∑ a : Fin n,
        Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a (jordanProd ρ L)) := by
  rw [productSLD_def, jordanProd_sum_right]
  exact Finset.sum_congr rfl fun a _ ↦ jordanProd_kroneckerPower_subsystemLift a ρ L

theorem jordanProd_kroneckerPower_productSLD_sldOperator [Fintype d] (n : ℕ) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosDef) (dρ : Matrix d d ℂ) :
    jordanProd (ρ.kroneckerPower (Fin n)) (productSLD n (sldOperator ρ dρ)) =
      ∑ a : Fin n, Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a dρ) := by
  rw [jordanProd_kroneckerPower_productSLD, jordanProd_sldOperator hρ]

theorem sldOperator_kroneckerPower_eq_productSLD [Fintype d] (n : ℕ) {ρ : Matrix d d ℂ}
    (hρ : ρ.PosDef) (dρ : Matrix d d ℂ) :
    sldOperator (ρ.kroneckerPower (Fin n))
        (∑ a : Fin n, Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a dρ)) =
      productSLD n (sldOperator ρ dρ) := by
  have hρn : (ρ.kroneckerPower (Fin n)).PosDef := by
    rw [kroneckerPower_eq_piKronecker]; exact Matrix.PosDef.piKronecker fun _ ↦ hρ
  exact sldOperator_eq_of_eq hρn (jordanProd_kroneckerPower_productSLD_sldOperator n hρ dρ)

private lemma trace_subsystemLift_mul_kroneckerPower [Fintype d] {n : ℕ} (a : Fin n)
    {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) (A : Matrix d d ℂ) :
    (Matrix.subsystemLift a A * ρ.kroneckerPower (Fin n)).trace = (A * ρ).trace := by
  rw [← Matrix.trace_mul_marginal, kroneckerPower_eq_piKronecker,
    Matrix.marginal_piKronecker_of_trace_one _ (fun _ _ ↦ hρ)]

private lemma isSupportedOn_singleton_subsystemLift {n : ℕ} (a : Fin n) (A : Matrix d d ℂ) :
    IsSupportedOn ({a} : Finset (Fin n)) (Matrix.subsystemLift a A) :=
  ⟨Matrix.of fun u v ↦ A (u ⟨a, by simp⟩) (v ⟨a, by simp⟩), fun x y ↦ by
    simp only [Matrix.subsystemLift_apply, Finset.mem_singleton, Matrix.of_apply, ne_eq]
    split_ifs <;> rfl⟩

theorem trace_mul_productSLD_eq_zero [Fintype d] (n : ℕ) {ρ L : Matrix d d ℂ}
    (hρ : ρ.trace = 1) (hL : (ρ * L).trace = 0) :
    (ρ.kroneckerPower (Fin n) * productSLD n L).trace = 0 := by
  rw [productSLD_def, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [Matrix.trace_mul_comm, trace_subsystemLift_mul_kroneckerPower a hρ,
      Matrix.trace_mul_comm, hL]

theorem sldInner_kroneckerPower_productSLD [Fintype d] (n : ℕ) {ρ L₁ L₂ : Matrix d d ℂ}
    (hρ : ρ.trace = 1) (hL₁ : (ρ * L₁).trace = 0) (hL₂ : (ρ * L₂).trace = 0) :
    sldInner (ρ.kroneckerPower (Fin n)) (productSLD n L₁) (productSLD n L₂) =
      (n : ℝ) * sldInner ρ L₁ L₂ := by
  rw [sldInner_def, productSLD_def, productSLD_def, jordanProd_sum_left]
  simp_rw [jordanProd_sum_right, Matrix.mul_sum, Matrix.trace_sum, map_sum]
  have hdiag (a : Fin n) : RCLike.re (ρ.kroneckerPower (Fin n) *
      jordanProd (Matrix.subsystemLift a L₁) (Matrix.subsystemLift a L₂)).trace =
      sldInner ρ L₁ L₂ := by
    have hj : jordanProd (Matrix.subsystemLift a L₁) (Matrix.subsystemLift a L₂) =
        Matrix.subsystemLift (α := fun _ ↦ d) a (jordanProd L₁ L₂) := by simp [jordanProd_def]
    rw [hj, Matrix.trace_mul_comm, trace_subsystemLift_mul_kroneckerPower a hρ,
      Matrix.trace_mul_comm, sldInner_def]
  have hmul_disj {a b : Fin n} (hab : a ≠ b) {A B : Matrix d d ℂ} (hA : (ρ * A).trace = 0) :
      ((Matrix.subsystemLift a A * Matrix.subsystemLift b B) *
        ρ.kroneckerPower (Fin n)).trace = 0 := by
    rw [trace_mul_kroneckerPower_of_disjoint (Finset.disjoint_singleton.mpr hab) hρ
        (isSupportedOn_singleton_subsystemLift a A) (isSupportedOn_singleton_subsystemLift b B),
      trace_subsystemLift_mul_kroneckerPower a hρ, Matrix.trace_mul_comm A ρ, hA, zero_mul]
  have hoff {a b : Fin n} (hab : a ≠ b) : RCLike.re (ρ.kroneckerPower (Fin n) *
      jordanProd (Matrix.subsystemLift a L₁) (Matrix.subsystemLift b L₂)).trace = 0 := by
    rw [jordanProd_def, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_mul_comm (ρ.kroneckerPower (Fin n)), hmul_disj hab hL₁,
      Matrix.trace_mul_comm (ρ.kroneckerPower (Fin n)), hmul_disj hab.symm hL₂,
      add_zero, smul_zero, map_zero]
  have hinner (a : Fin n) : (∑ b : Fin n, RCLike.re (ρ.kroneckerPower (Fin n) *
      jordanProd (Matrix.subsystemLift a L₁) (Matrix.subsystemLift b L₂)).trace) =
      sldInner ρ L₁ L₂ := by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ hoff hb.symm) (by simp)]; exact hdiag a
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Additivity of the SLD QFI Matrix over `ρ^{⊗ n}`** (Section IV-B, lines 1005–1008):
`J^{(n)} = n J`. -/
theorem qfiMatrix_kroneckerPower [Fintype d] {m : Type*} (n : ℕ)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {L : m → Matrix d d ℂ} (hLtr : ∀ j, (ρ * L j).trace = 0) :
    qfiMatrix (ρ.kroneckerPower (Fin n)) (fun j ↦ productSLD n (L j)) =
      (n : ℝ) • qfiMatrix ρ L := by
  ext i j; simp only [qfiMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  exact sldInner_kroneckerPower_productSLD n hρ.trace (hLtr i) (hLtr j)

private lemma matrix_inv_smul_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix m m ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hdet : IsUnit (c • A).det ↔ IsUnit A.det := by
    rw [Matrix.det_smul, isUnit_iff_ne_zero, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact and_iff_right (pow_ne_zero _ hc)
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hA]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.nonsing_inv_apply_not_isUnit _ (mt hdet.mp hA), smul_zero]

/-- **Inverse QFI Scaling over `ρ^{⊗ n}`** (Section IV-B, line 1012):
`[J^{(n)}]⁻¹ = n⁻¹ J⁻¹` for `n ≠ 0`. -/
theorem qfiMatrix_kroneckerPower_inv [Fintype d] {m : Type*} [Fintype m] [DecidableEq m]
    {n : ℕ} (hn : n ≠ 0) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {L : m → Matrix d d ℂ} (hLtr : ∀ j, (ρ * L j).trace = 0) :
    (qfiMatrix (ρ.kroneckerPower (Fin n)) (fun j ↦ productSLD n (L j)))⁻¹ =
      (n : ℝ)⁻¹ • (qfiMatrix ρ L)⁻¹ := by
  rw [qfiMatrix_kroneckerPower n hρ hLtr]
  exact matrix_inv_smul_of_ne_zero (Nat.cast_ne_zero.mpr hn) _

end ProductSLD

end QFIAdditivity

section LocalNuisanceParam

/-! ### Section IV-C: Explicit `(d² - 1)`-Parameter Nuisance Framework (lines 1022–1135) -/

section SubspaceFinrank

/-- Real subspace of `d × d` Hermitian matrices. -/
def hermSubspace (d : Type*) : Submodule ℝ (Matrix d d ℂ) where
  carrier := {X | X.IsHermitian}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c _ hA := hA.smul (IsSelfAdjoint.all c)

/-- Real subspace of traceless `d × d` Hermitian tangent operators (dimension `d² - 1`). -/
def tracelessHermSubspace (d : Type*) [Fintype d] :
    Submodule ℝ (Matrix d d ℂ) where
  carrier := {X | X.IsHermitian ∧ X.trace = 0}
  add_mem' hA hB := ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero d ℂ⟩
  smul_mem' c _ hA :=
    ⟨hA.1.smul (IsSelfAdjoint.all c), by rw [Matrix.trace_smul, hA.2, smul_zero]⟩

private def hermProdEquiv (d : Type*) :
    (hermSubspace d × hermSubspace d) ≃ₗ[ℝ] Matrix d d ℂ where
  toFun p := (p.1 : Matrix d d ℂ) + Complex.I • (p.2 : Matrix d d ℂ)
  invFun X :=
    (⟨X.hermitianPart, X.isHermitian_hermitianPart⟩,
     ⟨X.skewHermitianPart, X.isHermitian_skewHermitianPart⟩)
  map_add' p q := by
    change ((p.1 : Matrix d d ℂ) + (q.1 : Matrix d d ℂ)) +
      Complex.I • ((p.2 : Matrix d d ℂ) + (q.2 : Matrix d d ℂ)) = _
    rw [smul_add]; abel
  map_smul' c p := by
    change (c • (p.1 : Matrix d d ℂ)) + Complex.I • (c • (p.2 : Matrix d d ℂ)) =
      c • ((p.1 : Matrix d d ℂ) + Complex.I • (p.2 : Matrix d d ℂ))
    rw [smul_add, smul_comm Complex.I c]
  left_inv p := by
    have h1 : ((p.1 : Matrix d d ℂ) + Complex.I • (p.2 : Matrix d d ℂ)).hermitianPart =
        (p.1 : Matrix d d ℂ) := by
      ext i j
      rw [Matrix.hermitianPart_apply]
      simp [p.1.2.apply i j, p.2.2.apply i j]
      ring
    have h2 : ((p.1 : Matrix d d ℂ) + Complex.I • (p.2 : Matrix d d ℂ)).skewHermitianPart =
        (p.2 : Matrix d d ℂ) := by
      ext i j
      rw [Matrix.skewHermitianPart_apply]
      simp [p.1.2.apply i j, p.2.2.apply i j]
      ring_nf; rw [Complex.I_sq]; ring
    ext1 <;> [exact Subtype.ext h1; exact Subtype.ext h2]
  right_inv X := (Matrix.eq_hermitianPart_add_I_smul_skewHermitianPart X).symm

private lemma moduleFiniteMatrixReal (d : Type*) [Finite d] :
    Module.Finite ℝ (Matrix d d ℂ) := by
  have : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  change Module.Finite ℝ (d → d → ℂ); exact .pi

theorem finrank_hermSubspace (d : Type*) [Fintype d] :
    Module.finrank ℝ (hermSubspace d) = Fintype.card d ^ 2 := by
  have := moduleFiniteMatrixReal d
  have hmat : Module.finrank ℝ (Matrix d d ℂ) = 2 * Fintype.card d ^ 2 := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]; ring
  have hprod : Module.finrank ℝ (hermSubspace d) + Module.finrank ℝ (hermSubspace d) =
      Module.finrank ℝ (Matrix d d ℂ) := by
    rw [← Module.finrank_prod, (hermProdEquiv d).finrank_eq]
  omega

theorem finrank_tracelessHermSubspace (d : Type*) [Fintype d] [Nonempty d] :
    Module.finrank ℝ (tracelessHermSubspace d) = Fintype.card d ^ 2 - 1 := by
  classical
  have := moduleFiniteMatrixReal d
  let trMap : hermSubspace d →ₗ[ℝ] ℝ :=
    { toFun := fun H ↦ RCLike.re (H : Matrix d d ℂ).trace
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }
  have hker_eq : (LinearMap.ker trMap).map (hermSubspace d).subtype = tracelessHermSubspace d := by
    ext X; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
    refine ⟨fun ⟨Y, hY, h0, h⟩ ↦ h ▸ ⟨hY, Complex.ext h0 (Complex.conj_eq_iff_im.mp (by
      have hYh : Y.IsHermitian := hY
      change star Y.trace = Y.trace; rw [← Matrix.trace_conjTranspose, hYh.eq]))⟩,
      fun ⟨hX, htr⟩ ↦ ⟨X, hX, by simp [trMap, htr], rfl⟩⟩
  have hfin_ker : Module.finrank ℝ (tracelessHermSubspace d) =
      Module.finrank ℝ (LinearMap.ker trMap) := by
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]
  have hrange : LinearMap.range trMap = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r ↦ ?_
    let H1 : hermSubspace d := ⟨1, Matrix.isHermitian_one⟩
    have htr1 : trMap H1 = Fintype.card d := by simp [trMap, H1]
    exact ⟨(r / (Fintype.card d : ℝ)) • H1, by
      rw [map_smul, htr1, smul_eq_mul,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hrange, finrank_top, Module.finrank_self, finrank_hermSubspace] at hrn
  omega

end SubspaceFinrank

section PolynomialLocalModel

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Centered polynomial gradient `L^1_f = ∇f(ρ_*) - Tr[ρ_* ∇f(ρ_*)] I` (line 1063). -/
def centeredPolyGrad (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  polyGrad P ρ - (qExpect ρ (polyGrad P ρ) : ℂ) • 1

theorem centeredPolyGrad_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    centeredPolyGrad P ρ = polyGrad P ρ - (qExpect ρ (polyGrad P ρ) : ℂ) • 1 := rfl

theorem isHermitian_centeredPolyGrad {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) : (centeredPolyGrad P ρ).IsHermitian :=
  (isHermitian_polyGrad_of_isRealOnHermitian hP hρ).sub
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (qExpect ρ (polyGrad P ρ) : ℂ) from
      Complex.conj_ofReal _))

theorem trace_mul_centeredPolyGrad_eq_zero {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    (ρ * centeredPolyGrad P ρ).trace = 0 := by
  have hG : (polyGrad P ρ).IsHermitian := isHermitian_polyGrad_of_isRealOnHermitian hP hρ
  rw [centeredPolyGrad_def, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_one, htr, smul_eq_mul, mul_one, Matrix.trace_mul_comm,
    trace_mul_eq_ofReal_qExpect hρ hG, sub_self]

theorem sldInner_centeredPolyGrad_self {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    sldInner ρ (centeredPolyGrad P ρ) (centeredPolyGrad P ρ) = qVar ρ (polyGrad P ρ) := by
  have h0 : RCLike.re (ρ * centeredPolyGrad P ρ).trace = 0 := by
    rw [trace_mul_centeredPolyGrad_eq_zero hP hρ htr, map_zero]
  rw [sldInner_self_eq_qVar h0, centeredPolyGrad_def]
  exact qVar_sub_smul_one htr (polyGrad P ρ) (qExpect ρ (polyGrad P ρ))

/-- Remark (line 1134): when `∇f(ρ_*) = c I`, its intrinsic variance vanishes. -/
theorem qVar_polyGrad_eq_zero_of_eq_smul_one {P : InterleavedPoly d} {ρ : Matrix d d ℂ}
    (hρ : ρ.trace = 1) {c : ℝ} (hc : polyGrad P ρ = (c : ℂ) • 1) : qVar ρ (polyGrad P ρ) = 0 :=
  qVar_eq_zero_of_eq_smul_one hρ (by simpa [RCLike.real_smul_eq_coe_smul] using hc)

/-- Non-degeneracy `∇f(ρ_*) ≠ c I` is equivalent to strict positivity `Var_{ρ_*}(∇f(ρ_*)) > 0`. -/
theorem nondeg_polyGrad_iff_qVar_pos {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix) :
    (¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) ↔ 0 < qVar ρ (polyGrad P ρ) := by
  constructor
  · intro hnondeg
    have hne : centeredPolyGrad P ρ ≠ 0 :=
      fun h0 ↦ hnondeg ⟨qExpect ρ (polyGrad P ρ), sub_eq_zero.mp h0⟩
    rw [← sldInner_centeredPolyGrad_self hP hρ.isHermitian hρ.trace]
    exact sldInner_pos_of_posDef hρpd (isHermitian_centeredPolyGrad hP hρ.isHermitian) hne
  · intro hpos ⟨c, hc⟩
    rw [qVar_polyGrad_eq_zero_of_eq_smul_one hρ.trace hc] at hpos; exact lt_irrefl 0 hpos

/-- Primary tangent operator `X_1 = Var_{ρ_*}(∇f(ρ_*))⁻¹ (ρ_* ∘ L^1_f)` (line 1069). -/
def primaryTangent (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  (qVar ρ (polyGrad P ρ))⁻¹ • jordanProd ρ (centeredPolyGrad P ρ)

theorem primaryTangent_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) :
    primaryTangent P ρ = (qVar ρ (polyGrad P ρ))⁻¹ • jordanProd ρ (centeredPolyGrad P ρ) := rfl

theorem primaryTangent_mem_tracelessHermSubspace {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    primaryTangent P ρ ∈ tracelessHermSubspace d := by
  refine Submodule.smul_mem (tracelessHermSubspace d) _
    ⟨isHermitian_jordanProd hρ.isHermitian (isHermitian_centeredPolyGrad hP hρ.isHermitian), ?_⟩
  rw [trace_jordanProd, trace_mul_centeredPolyGrad_eq_zero hP hρ.isHermitian hρ.trace]

theorem trace_primaryTangent_mul_polyGrad {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    (primaryTangent P ρ * polyGrad P ρ).trace = 1 := by
  have hvar_pos : 0 < qVar ρ (polyGrad P ρ) :=
    (nondeg_polyGrad_iff_qVar_pos hP hρpd hρ).mp hnondeg
  have hcent : (centeredPolyGrad P ρ).IsHermitian :=
    isHermitian_centeredPolyGrad hP hρ.isHermitian
  have hj : (jordanProd ρ (centeredPolyGrad P ρ) * polyGrad P ρ).trace =
      (qVar ρ (polyGrad P ρ) : ℂ) := by
    nth_rw 1 [show polyGrad P ρ =
        centeredPolyGrad P ρ + (qExpect ρ (polyGrad P ρ) : ℂ) • 1 by simp [centeredPolyGrad_def]]
    rw [trace_jordanProd_mul, jordanProd_add_right, jordanProd_smul_right, jordanProd_one_right,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      trace_mul_centeredPolyGrad_eq_zero hP hρ.isHermitian hρ.trace, smul_zero, add_zero]
    have hre_eq : RCLike.re (ρ * jordanProd (centeredPolyGrad P ρ) (centeredPolyGrad P ρ)).trace =
        qVar ρ (polyGrad P ρ) := by
      rw [← sldInner_def, sldInner_centeredPolyGrad_self hP hρ.isHermitian hρ.trace]
    have him : (ρ * jordanProd (centeredPolyGrad P ρ) (centeredPolyGrad P ρ)).trace.im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        change star (ρ * jordanProd (centeredPolyGrad P ρ) (centeredPolyGrad P ρ)).trace = _
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.isHermitian.eq,
          (isHermitian_jordanProd hcent hcent).eq, Matrix.trace_mul_comm])
    exact Complex.ext hre_eq him
  rw [primaryTangent_def, show (qVar ρ (polyGrad P ρ))⁻¹ • jordanProd ρ (centeredPolyGrad P ρ) =
      ((qVar ρ (polyGrad P ρ) : ℂ)⁻¹) • jordanProd ρ (centeredPolyGrad P ρ) by ext; simp,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hj,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hvar_pos.ne')]

theorem sldOperator_primaryTangent (P : InterleavedPoly d) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) :
    sldOperator ρ (primaryTangent P ρ) = (qVar ρ (polyGrad P ρ))⁻¹ • centeredPolyGrad P ρ :=
  sldOperator_eq_of_eq hρpd (by rw [jordanProd_real_smul_right, primaryTangent_def])

/-- Nuisance tangent subspace `{X ∈ tracelessHermSubspace d | Re Tr[X ∇f(ρ_*)] = 0}`
(dimension `d² - 2`, line 1071). -/
def nuisanceSubspace (P : InterleavedPoly d) (ρ : Matrix d d ℂ) : Submodule ℝ (Matrix d d ℂ) where
  carrier := {X | X.IsHermitian ∧ X.trace = 0 ∧ RCLike.re (X * polyGrad P ρ).trace = 0}
  add_mem' hA hB := ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2.1, hB.2.1, add_zero],
    by rw [Matrix.add_mul, Matrix.trace_add, map_add, hA.2.2, hB.2.2, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero d ℂ, by simp⟩
  smul_mem' c _ hA := ⟨hA.1.smul (IsSelfAdjoint.all c),
    by rw [Matrix.trace_smul, hA.2.1, smul_zero],
    by rw [Matrix.smul_mul, Matrix.trace_smul, re_smul_real, hA.2.2, mul_zero]⟩

theorem finrank_nuisanceSubspace [Nonempty d] {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    Module.finrank ℝ (nuisanceSubspace P ρ) = Fintype.card d ^ 2 - 2 := by
  have := moduleFiniteMatrixReal d
  let gradMap : tracelessHermSubspace d →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ RCLike.re ((X : Matrix d d ℂ) * polyGrad P ρ).trace
      map_add' := fun A B ↦ by simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by simp }
  have hker_eq : (LinearMap.ker gradMap).map (tracelessHermSubspace d).subtype =
      nuisanceSubspace P ρ := by
    ext X; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨Y, hY, hgp, h⟩ ↦ h ▸ ⟨hY.1, hY.2, hgp⟩,
      fun ⟨hH, htr, hgp⟩ ↦ ⟨X, ⟨hH, htr⟩, hgp, rfl⟩⟩
  have hfin_ker : Module.finrank ℝ (nuisanceSubspace P ρ) =
      Module.finrank ℝ (LinearMap.ker gradMap) := by
    rw [← hker_eq, Submodule.finrank_map_subtype_eq]
  have hrange : LinearMap.range gradMap = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r ↦ ?_
    let X₁ : tracelessHermSubspace d :=
      ⟨primaryTangent P ρ, primaryTangent_mem_tracelessHermSubspace hP hρ⟩
    have hX1 : gradMap X₁ = 1 := by
      change RCLike.re (primaryTangent P ρ * polyGrad P ρ).trace = 1
      rw [trace_primaryTangent_mul_polyGrad hP hρpd hρ hnondeg, RCLike.one_re]
    exact ⟨r • X₁, by rw [map_smul, hX1, smul_eq_mul, mul_one]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker gradMap
  rw [hrange, finrank_top, Module.finrank_self, finrank_tracelessHermSubspace] at hrn; omega

/-- Explicit `ℝ`-basis of the `(d² - 2)`-dimensional nuisance subspace. -/
def nuisanceBasis [Nonempty d] {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    Module.Basis (Fin (Fintype.card d ^ 2 - 2)) ℝ (nuisanceSubspace P ρ) :=
  have : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  have : Module.Finite ℝ (Matrix d d ℂ) := by change Module.Finite ℝ (d → d → ℂ); exact .pi
  Module.finBasisOfFinrankEq ℝ (nuisanceSubspace P ρ) (finrank_nuisanceSubspace hP hρpd hρ hnondeg)

/-- Canonical `d² - 2` nuisance tangent operators `X_j` orthogonal to `∇f(ρ_*)`. -/
def nuisanceVecs [Nonempty d] {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    Fin (Fintype.card d ^ 2 - 2) → Matrix d d ℂ :=
  fun j ↦ (nuisanceBasis hP hρpd hρ hnondeg j : Matrix d d ℂ)

theorem nuisanceVecs_mem [Nonempty d] {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) (j : Fin (Fintype.card d ^ 2 - 2)) :
    nuisanceVecs hP hρpd hρ hnondeg j ∈ nuisanceSubspace P ρ :=
  (nuisanceBasis hP hρpd hρ hnondeg j).2

theorem linearIndependent_nuisanceVecs [Nonempty d] {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    LinearIndependent ℝ (nuisanceVecs hP hρpd hρ hnondeg) :=
  (nuisanceBasis hP hρpd hρ hnondeg).linearIndependent.map'
    (nuisanceSubspace P ρ).subtype (nuisanceSubspace P ρ).ker_subtype

/-- Base parameter vector `θ_0 = (f(ρ_*), 0, ..., 0)` (line 1026). -/
def localParamBase (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*} : Option ν → ℝ
  | none => RCLike.re (evalPoly P ρ)
  | some _ => 0

@[simp] theorem localParamBase_none (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*} :
    localParamBase (ν := ν) P ρ none = RCLike.re (evalPoly P ρ) := rfl

@[simp] theorem localParamBase_some (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*}
    (j : ν) : localParamBase P ρ (some j) = 0 := rfl

/-- Tangent operator family `(X_1, X_2, ..., X_{d²-1})` for the local parameterization. -/
def localParamTangent (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*}
    (X : ν → Matrix d d ℂ) : Option ν → Matrix d d ℂ
  | none => primaryTangent P ρ
  | some j => X j

@[simp] theorem localParamTangent_none (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*}
    (X : ν → Matrix d d ℂ) : localParamTangent P ρ X none = primaryTangent P ρ := rfl

@[simp] theorem localParamTangent_some (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*}
    (X : ν → Matrix d d ℂ) (j : ν) : localParamTangent P ρ X (some j) = X j := rfl

/-- Linear local state parameterization `ρ_θ = ρ_* + (θ^1 - θ_0^1) X_1 + ∑_j θ^j X_j`
(line 1073). -/
def localParamState (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*} [Fintype ν]
    (X : ν → Matrix d d ℂ) (θ : Option ν → ℝ) : Matrix d d ℂ :=
  ρ + (θ none - RCLike.re (evalPoly P ρ)) • primaryTangent P ρ + ∑ j : ν, θ (some j) • X j

theorem localParamState_def (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*} [Fintype ν]
    (X : ν → Matrix d d ℂ) (θ : Option ν → ℝ) : localParamState P ρ X θ =
      ρ + (θ none - RCLike.re (evalPoly P ρ)) • primaryTangent P ρ + ∑ j, θ (some j) • X j :=
  rfl

/-- Condition `\eqref{local_framework:eq1}`: `ρ_{θ_0} = ρ_*`. -/
theorem localParamState_base (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*} [Fintype ν]
    (X : ν → Matrix d d ℂ) : localParamState P ρ X (localParamBase P ρ) = ρ := by
  simp [localParamState_def]

theorem isHermitian_localParamState {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {ν : Type*} [Fintype ν]
    {X : ν → Matrix d d ℂ} (hX : ∀ j, X j ∈ nuisanceSubspace P ρ) (θ : Option ν → ℝ) :
    (localParamState P ρ X θ).IsHermitian := by
  have h1 := (primaryTangent_mem_tracelessHermSubspace hP hρ).1
  rw [localParamState_def]
  refine (hρ.isHermitian.add (h1.smul (IsSelfAdjoint.all _))).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ ((hX j).1.smul (IsSelfAdjoint.all (θ (some j)))).eq

theorem trace_localParamState {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {ν : Type*} [Fintype ν]
    {X : ν → Matrix d d ℂ} (hX : ∀ j, X j ∈ nuisanceSubspace P ρ) (θ : Option ν → ℝ) :
    (localParamState P ρ X θ).trace = 1 := by
  have h1 := (primaryTangent_mem_tracelessHermSubspace hP hρ).2
  rw [localParamState_def, Matrix.trace_add, Matrix.trace_add, hρ.trace, Matrix.trace_smul, h1,
    smul_zero, add_zero, Matrix.trace_sum,
    Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.trace_smul, (hX j).2.1, smul_zero], add_zero]

/-- Regularity Condition 1: the set of parameters `θ` where
`localParamState P ρ X θ` is strictly positive definite is an open neighborhood of `θ_0`, and
every state in it is a valid full-rank density matrix. -/
theorem isOpen_posDef_localParamState {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {ν : Type*} [Fintype ν]
    {X : ν → Matrix d d ℂ} (hX : ∀ j, X j ∈ nuisanceSubspace P ρ) :
    IsOpen {θ : Option ν → ℝ | (localParamState P ρ X θ).PosDef} := by
  have hcont : Continuous (localParamState P ρ X) := by
    refine continuous_matrix fun a b ↦ ?_
    simp only [localParamState_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    refine (continuous_const.add (((Complex.continuous_ofReal.comp
      ((continuous_apply none).sub continuous_const)).mul continuous_const))).add ?_
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (Complex.continuous_ofReal.comp (continuous_apply (some j))).mul continuous_const
  have heq : {θ : Option ν → ℝ | (localParamState P ρ X θ).PosDef} =
      (localParamState P ρ X) ⁻¹'
        {M : Matrix d d ℂ | ∀ x : d → ℂ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hHerm := isHermitian_localParamState hP hρ hX θ
    exact ⟨fun hpd x hx ↦ hpd.re_dotProduct_pos hx, fun hpos ↦
      Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦
        RCLike.pos_iff.mpr ⟨hpos x hx, hHerm.im_star_dotProduct_mulVec_self x⟩⟩
  rw [heq]; exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := d) (𝕜 := ℂ)).preimage hcont

theorem exists_ball_posDef_isDensityMatrix_localParamState {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    {ν : Type*} [Fintype ν] {X : ν → Matrix d d ℂ} (hX : ∀ j, X j ∈ nuisanceSubspace P ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : Option ν → ℝ,
      (∀ k : Option ν, |θ k - localParamBase P ρ k| < ε) →
        (localParamState P ρ X θ).PosDef ∧ (localParamState P ρ X θ).IsDensityMatrix := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_posDef_localParamState hP hρ hX)
    (localParamBase P ρ) (by simpa [localParamState_base] using hρpd)
  refine ⟨ε, hε, fun θ hθ ↦ ?_⟩
  have hpd := hball ((dist_pi_lt_iff hε).mpr fun k ↦ by simpa [Real.dist_eq] using hθ k)
  exact ⟨hpd, Matrix.isDensityMatrix_iff.mpr ⟨hpd.posSemidef, trace_localParamState hP hρ hX θ⟩⟩

theorem linearIndependent_localParamTangent {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {ν : Type*} [Finite ν] {X : ν → Matrix d d ℂ} (hX : ∀ j, X j ∈ nuisanceSubspace P ρ)
    (hXlin : LinearIndependent ℝ X) :
    LinearIndependent ℝ (localParamTangent P ρ X) := by
  let _ : Fintype ν := Fintype.ofFinite ν
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  rw [Fintype.sum_option, localParamTangent_none] at hc; simp_rw [localParamTangent_some] at hc
  have htr1 : RCLike.re (primaryTangent P ρ * polyGrad P ρ).trace = 1 := by
    rw [trace_primaryTangent_mul_polyGrad hP hρpd hρ hnondeg, RCLike.one_re]
  have hc0 : c none = 0 := by
    have hzero : RCLike.re ((c none • primaryTangent P ρ + ∑ j : ν, c (some j) • X j) *
        polyGrad P ρ).trace = 0 := by rw [hc, Matrix.zero_mul, Matrix.trace_zero, map_zero]
    simp_rw [Matrix.add_mul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum,
      Matrix.trace_smul, map_add, map_sum, re_smul_real, htr1, mul_one] at hzero
    have hnuis : (∑ j : ν, c (some j) * RCLike.re (X j * polyGrad P ρ).trace) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [(hX j).2.2, mul_zero]
    linarith
  cases k with
  | none => exact hc0
  | some j =>
    exact Fintype.linearIndependent_iff.mp hXlin (fun a ↦ c (some a))
      (by simpa [hc0] using hc) j

theorem localParamState_add_single (P : InterleavedPoly d) (ρ : Matrix d d ℂ) {ν : Type*}
    [Fintype ν] [DecidableEq ν] (X : ν → Matrix d d ℂ) (θ : Option ν → ℝ) (k : Option ν)
    (s : ℝ) :
    localParamState P ρ X (θ + s • Pi.single k 1) =
      localParamState P ρ X θ + (s : ℂ) • localParamTangent P ρ X k := by
  cases k with
  | none =>
    have hsum : (∑ j : ν, (θ (some j) +
        s * (Pi.single (none : Option ν) (1 : ℝ) : Option ν → ℝ) (some j)) • X j) =
        ∑ j : ν, θ (some j) • X j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Pi.single_eq_of_ne (by simp), mul_zero, add_zero]
    simp only [localParamState_def, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, localParamTangent_none, hsum]
    rw [show θ none + s - RCLike.re (evalPoly P ρ) =
        (θ none - RCLike.re (evalPoly P ρ)) + s by ring, add_smul,
      show s • primaryTangent P ρ = (s : ℂ) • primaryTangent P ρ by ext; simp]; abel
  | some j₀ =>
    have hnone : θ none + s *
        (Pi.single (some j₀ : Option ν) (1 : ℝ) : Option ν → ℝ) none = θ none := by
      rw [Pi.single_eq_of_ne (by simp), mul_zero, add_zero]
    have hterm (j : ν) :
        (θ (some j) + s * (Pi.single (some j₀ : Option ν) (1 : ℝ) : Option ν → ℝ) (some j)) •
          X j = θ (some j) • X j + if j = j₀ then s • X j₀ else 0 := by
      by_cases hj : j = j₀
      · subst hj; simp [add_smul]
      · rw [Pi.single_eq_of_ne (by simpa using hj), ite_eq_right_iff.mpr fun h ↦ absurd h hj,
          mul_zero, add_zero, add_zero]
    have hsum : (∑ j : ν, (θ (some j) +
        s * (Pi.single (some j₀ : Option ν) (1 : ℝ) : Option ν → ℝ) (some j)) • X j) =
        (∑ j : ν, θ (some j) • X j) + s • X j₀ := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    simp only [localParamState_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      localParamTangent_some, hnone, hsum]
    rw [show s • X j₀ = (s : ℂ) • X j₀ by ext; simp]; abel

theorem hasDerivAt_localParamState_entrywise (P : InterleavedPoly d) (ρ : Matrix d d ℂ)
    {ν : Type*} [Fintype ν] [DecidableEq ν] (X : ν → Matrix d d ℂ) (θ : Option ν → ℝ)
    (k : Option ν) (a b : d) :
    HasDerivAt (fun s : ℝ ↦ localParamState P ρ X (θ + s • Pi.single k 1) a b)
      (localParamTangent P ρ X k a b) 0 := by
  simp_rw [localParamState_add_single]
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa using (hs.mul_const (localParamTangent P ρ X k a b)).const_add
    (localParamState P ρ X θ a b)

theorem estimatorJacobian_localParamState_eq_one_of_hasDerivAt (P : InterleavedPoly d)
    (ρ : Matrix d d ℂ) {ν Ω : Type*} [Fintype ν] [DecidableEq ν] [Fintype Ω]
    (X : ν → Matrix d d ℂ) (θ₀ : Option ν → ℝ) (M : Ω → Matrix d d ℂ) (est : Ω → Option ν → ℝ)
    (hderiv : ∀ i j, HasDerivAt
      (fun s : ℝ ↦ povmExpect (localParamState P ρ X (θ₀ + s • Pi.single j 1)) M est i)
      ((1 : Matrix (Option ν) (Option ν) ℝ) i j) 0) :
    estimatorJacobian M est (localParamTangent P ρ X) = 1 := by
  ext i j; exact (hasDerivAt_povmExpect_of_entrywise M est i j
    (hasDerivAt_localParamState_entrywise P ρ X θ₀ j)).unique (hderiv i j)

/-- Condition `\eqref{local_framework:eq2}`: directional derivative of `f(ρ_θ)` along `θ^1` at
`θ_0` equals `1`. -/
theorem hasDerivAt_evalPoly_localParamState_none {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {ν : Type*} [Fintype ν] [DecidableEq ν] (X : ν → Matrix d d ℂ) :
    HasDerivAt (fun s : ℝ ↦ RCLike.re (evalPoly P
        (localParamState P ρ X (localParamBase P ρ + s • Pi.single none 1)))) 1 0 := by
  simp_rw [localParamState_add_single, localParamState_base, localParamTangent_none]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_evalPoly P ρ (primaryTangent P ρ))).congr_deriv ?_
  change RCLike.re (polyGrad P ρ * primaryTangent P ρ).trace = 1
  rw [Matrix.trace_mul_comm, trace_primaryTangent_mul_polyGrad hP hρpd hρ hnondeg, RCLike.one_re]

/-- Condition `\eqref{local_framework:eq3}`: directional derivative of `f(ρ_θ)` along each
nuisance parameter `θ^j` at `θ_0` equals `0`. -/
theorem hasDerivAt_evalPoly_localParamState_some {P : InterleavedPoly d} {ρ : Matrix d d ℂ}
    {ν : Type*} [Fintype ν] [DecidableEq ν] {X : ν → Matrix d d ℂ}
    (hX : ∀ j, X j ∈ nuisanceSubspace P ρ) (j : ν) :
    HasDerivAt (fun s : ℝ ↦ RCLike.re (evalPoly P
        (localParamState P ρ X (localParamBase P ρ + s • Pi.single (some j) 1)))) 0 0 := by
  simp_rw [localParamState_add_single, localParamState_base, localParamTangent_some]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_evalPoly P ρ (X j))).congr_deriv ?_
  change RCLike.re (polyGrad P ρ * X j).trace = 0
  rw [Matrix.trace_mul_comm, (hX j).2.2]

/-- Condition `\eqref{local_framework:eq4}` for the target parameter:
`L_1 = Var_{ρ_*}(∇f(ρ_*))⁻¹ L^1_f`. -/
theorem sld_localParamTangent_none (P : InterleavedPoly d)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) {ν : Type*} (X : ν → Matrix d d ℂ) :
    sldOperator ρ (localParamTangent P ρ X none) =
      (qVar ρ (polyGrad P ρ))⁻¹ • centeredPolyGrad P ρ := sldOperator_primaryTangent P hρpd

/-- Condition `\eqref{local_framework:eq5}`: target SLD `L_1` is orthogonal to every nuisance
SLD `L_j`. -/
theorem sldInner_localParamTangent_orthogonal (P : InterleavedPoly d)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) {ν : Type*} {X : ν → Matrix d d ℂ}
    (hX : ∀ j, X j ∈ nuisanceSubspace P ρ) (j : ν) :
    sldInner ρ (sldOperator ρ (localParamTangent P ρ X none))
      (sldOperator ρ (localParamTangent P ρ X (some j))) = 0 := by
  rw [sld_localParamTangent_none P hρpd, localParamTangent_some, sldInner_smul_left, sldInner_def,
    jordanProd_comm, trace_mul_jordanProd, Matrix.trace_mul_comm, jordanProd_sldOperator hρpd,
    centeredPolyGrad_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.one_mul, (hX j).2.1, smul_zero, sub_zero, Matrix.trace_mul_comm, (hX j).2.2, mul_zero]

/-- Exact evaluation `⟨L_1, L_1⟩_{ρ_*}⁻¹ = Var_{ρ_*}(∇f(ρ_*))` (lines 1121–1129). -/
theorem inv_sldInner_localParamTangent_none {P : InterleavedPoly d} (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {ν : Type*} (X : ν → Matrix d d ℂ) :
    (sldInner ρ (sldOperator ρ (localParamTangent P ρ X none))
      (sldOperator ρ (localParamTangent P ρ X none)))⁻¹ = qVar ρ (polyGrad P ρ) := by
  have hvar_pos : 0 < qVar ρ (polyGrad P ρ) :=
    (nondeg_polyGrad_iff_qVar_pos hP hρpd hρ).mp hnondeg
  rw [sld_localParamTangent_none P hρpd, sldInner_smul_left, sldInner_smul_right,
    sldInner_centeredPolyGrad_self hP hρ.isHermitian hρ.trace,
    inv_mul_cancel₀ hvar_pos.ne', mul_one, inv_inv]

private lemma localParamTangent_nuisance_isHermitian [Nonempty d] {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    ∀ k, (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) k).IsHermitian
  | none => (primaryTangent_mem_tracelessHermSubspace hP hρ).1
  | some j => (nuisanceVecs_mem hP hρpd hρ hnondeg j).1

private lemma localParamTangent_nuisance_trace [Nonempty d] {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1) :
    ∀ k, (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) k).trace = 0
  | none => (primaryTangent_mem_tracelessHermSubspace hP hρ).2
  | some j => (nuisanceVecs_mem hP hρpd hρ hnondeg j).2.1

/-- **Final Lemma (Single-Copy Cramér-Rao Bound for Generic Polynomial Functionals, lines
1053–1131)**: for every POVM estimator `(M, est)` locally unbiased for the scalar target parameter
`θ¹ = f(ρ)` (`none`) at `ρ_*` in the `(d² - 1)`-parameter local nuisance model (without requiring
nuisance-parameter estimation), `Var_{ρ_*}(∇f(ρ_*)) ≤ Cov(est)_{none, none}`. -/
theorem qcrb_localParamState_single_copy [Nonempty d] {P : InterleavedPoly d}
    (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef) (hρ : ρ.IsDensityMatrix)
    (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {Ω : Type*} [Fintype Ω] {M : Ω → Matrix d d ℂ} (hM : Matrix.IsPOVM M)
    (est : Ω → Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ)
    (mean : Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ)
    (hjac_diag : estimatorJacobian M est
      (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg)) none none = 1)
    (hjac_off : ∀ j, estimatorJacobian M est
      (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg)) none (some j) = 0) :
    qVar ρ (polyGrad P ρ) ≤ povmCovMatrix ρ M est mean none none := by
  let X := nuisanceVecs hP hρpd hρ hnondeg; let dρ := localParamTangent P ρ X
  have hd_herm (k) : (dρ k).IsHermitian :=
    localParamTangent_nuisance_isHermitian hP hρpd hρ hnondeg k
  have hd_tr (k) : (dρ k).trace = 0 := localParamTangent_nuisance_trace hP hρpd hρ hnondeg k
  have hlin : LinearIndependent ℝ dρ := linearIndependent_localParamTangent hP hρpd hρ hnondeg
    (nuisanceVecs_mem hP hρpd hρ hnondeg) (linearIndependent_nuisanceVecs hP hρpd hρ hnondeg)
  have horth : ∀ k ≠ (none : Option (Fin (Fintype.card d ^ 2 - 2))),
      sldInner ρ (sldOperator ρ (dρ none)) (sldOperator ρ (dρ k)) = 0
    | none, hk => absurd rfl hk
    | some j, _ =>
      sldInner_localParamTangent_orthogonal P hρpd (nuisanceVecs_mem hP hρpd hρ hnondeg) j
  have hjac_off' : ∀ k ≠ (none : Option (Fin (Fintype.card d ^ 2 - 2))),
      estimatorJacobian M est dρ none k = 0
    | none, hk => absurd rfl hk
    | some j, _ => hjac_off j
  have hbound := prop_qcrb_local_orthogonal hρpd hd_herm hd_tr hlin hM est mean
    horth hjac_diag hjac_off'
  rwa [inv_sldInner_localParamTangent_none hP hρpd hρ hnondeg X] at hbound

/-- **`n`-Copy Cramér-Rao Scaling Bound for Generic Polynomial Functionals**
(Sections IV-B & IV-C, lines 1014–1019 & 1141–1144): for `n ≠ 0` i.i.d. copies `ρ_*^{⊗ n}` and
every `n`-copy POVM estimator `(M, est)` locally unbiased for the scalar target parameter `none`
along the lifted local tangent family, `Var_{ρ_*}(∇f(ρ_*)) / n ≤ Cov_n(est)_{none, none}`. -/
theorem qcrb_localParamState_n_copy [Nonempty d] {n : ℕ} (hn : n ≠ 0)
    {P : InterleavedPoly d} (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ} (hρpd : ρ.PosDef)
    (hρ : ρ.IsDensityMatrix) (hnondeg : ¬ ∃ c : ℝ, polyGrad P ρ = (c : ℂ) • 1)
    {Ω : Type*} [Fintype Ω] {M : Ω → Matrix (Fin n → d) (Fin n → d) ℂ} (hM : Matrix.IsPOVM M)
    (est : Ω → Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ)
    (mean : Option (Fin (Fintype.card d ^ 2 - 2)) → ℝ)
    (hjac_diag : estimatorJacobian M est (fun k ↦ ∑ a : Fin n,
      Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a
        (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) k))) none none = 1)
    (hjac_off : ∀ j, estimatorJacobian M est (fun k ↦ ∑ a : Fin n,
      Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a
        (localParamTangent P ρ (nuisanceVecs hP hρpd hρ hnondeg) k))) none (some j) = 0) :
    qVar ρ (polyGrad P ρ) / (n : ℝ) ≤
      povmCovMatrix (ρ.kroneckerPower (Fin n)) M est mean none none := by
  let X := nuisanceVecs hP hρpd hρ hnondeg; let dρ := localParamTangent P ρ X
  let L := fun k ↦ sldOperator ρ (dρ k); let L_n := fun k ↦ productSLD n (L k)
  let dρ_n := fun k ↦ ∑ a : Fin n, Matrix.piKronecker (Function.update (fun _ : Fin n ↦ ρ) a (dρ k))
  have hρn : (ρ.kroneckerPower (Fin n)).PosDef := by
    rw [kroneckerPower_eq_piKronecker]; exact Matrix.PosDef.piKronecker fun _ ↦ hρpd
  have hd_herm (k) : (dρ k).IsHermitian :=
    localParamTangent_nuisance_isHermitian hP hρpd hρ hnondeg k
  have hd_tr (k) : (dρ k).trace = 0 := localParamTangent_nuisance_trace hP hρpd hρ hnondeg k
  have hlin : LinearIndependent ℝ dρ := linearIndependent_localParamTangent hP hρpd hρ hnondeg
    (nuisanceVecs_mem hP hρpd hρ hnondeg) (linearIndependent_nuisanceVecs hP hρpd hρ hnondeg)
  have hL_tr (k) : (ρ * L k).trace = 0 := trace_mul_sldOperator_eq_zero hρpd (hd_tr k)
  have hLn_eq (k) : sldOperator (ρ.kroneckerPower (Fin n)) (dρ_n k) = L_n k :=
    sldOperator_kroneckerPower_eq_productSLD n hρpd (dρ k)
  have hdn_herm (k) : (dρ_n k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.piKronecker_conjTranspose]; congr 1; funext b
    by_cases hba : b = a
    · subst hba; simp [Function.update_self, (hd_herm k).eq]
    · simp [Function.update_of_ne hba, hρ.isHermitian.eq]
  have hdn_tr (k) : (dρ_n k).trace = 0 := by
    dsimp only [dρ_n]; rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [Matrix.trace_piKronecker, Finset.prod_eq_zero (Finset.mem_univ a)]; simp [hd_tr k]
  have hdn_lin : LinearIndependent ℝ dρ_n := by
    have hLn_lin := linearIndependent_productSLD hn (linearIndependent_sldOperator hρpd hlin)
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hLsum : (∑ k, c k • L_n k) = 0 := by
      have hjord : jordanProd (ρ.kroneckerPower (Fin n)) (∑ k, c k • L_n k) = 0 := by
        rw [jordanProd_sum_right]
        simp_rw [jordanProd_real_smul_right, ← hLn_eq, jordanProd_sldOperator hρn]; exact hc
      have h0 := congrArg (sldOperator (ρ.kroneckerPower (Fin n))) hjord
      rwa [sldOperator_jordanProd hρn, sldOperator_zero_right] at h0
    exact Fintype.linearIndependent_iff.mp hLn_lin c hLsum i
  have horth_n : ∀ k ≠ (none : Option (Fin (Fintype.card d ^ 2 - 2))),
      sldInner (ρ.kroneckerPower (Fin n))
        (sldOperator (ρ.kroneckerPower (Fin n)) (dρ_n none))
        (sldOperator (ρ.kroneckerPower (Fin n)) (dρ_n k)) = 0
    | none, hk => absurd rfl hk
    | some j, _ => by
      rw [hLn_eq none, hLn_eq (some j), sldInner_kroneckerPower_productSLD n hρ.trace
        (hL_tr none) (hL_tr (some j)), sldInner_localParamTangent_orthogonal P hρpd
        (nuisanceVecs_mem hP hρpd hρ hnondeg) j, mul_zero]
  have hjac_off' : ∀ k ≠ (none : Option (Fin (Fintype.card d ^ 2 - 2))),
      estimatorJacobian M est dρ_n none k = 0
    | none, hk => absurd rfl hk
    | some j, _ => hjac_off j
  have hbound := prop_qcrb_local_orthogonal hρn hdn_herm hdn_tr hdn_lin hM est mean
    horth_n hjac_diag hjac_off'
  have hdiag : (sldInner (ρ.kroneckerPower (Fin n))
        (sldOperator (ρ.kroneckerPower (Fin n)) (dρ_n none))
        (sldOperator (ρ.kroneckerPower (Fin n)) (dρ_n none)))⁻¹ =
      qVar ρ (polyGrad P ρ) / (n : ℝ) := by
    rw [hLn_eq none]; dsimp only [L_n]
    rw [sldInner_kroneckerPower_productSLD n hρ.trace (hL_tr none) (hL_tr none), mul_inv,
      inv_sldInner_localParamTangent_none hP hρpd hρ hnondeg X, mul_comm, div_eq_mul_inv]
  rwa [hdiag] at hbound

end PolynomialLocalModel

end LocalNuisanceParam

end arxiv_2609_08745

end Papers
