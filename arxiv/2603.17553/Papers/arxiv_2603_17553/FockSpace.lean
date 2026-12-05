module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coupled Field-Molecule Fock-Spinor Space and Boson Polynomial Algebra

This module formalizes the coupled single-mode bosonic field and two-level molecule Hilbert space
$X = F \mathbin{\widehat{\otimes}} \mathbb{C}^2$, the Pauli matrices $\sigma_1$ and $\sigma_3$
with eigenbasis $s_\pm$, the product orthonormal basis $|n, s_\pm\rangle$, the dense subspace
$X_\infty$ of finite linear combinations of basis kets, the bosonic annihilation and creation
operators $a$ and $a^\dagger$ satisfying $[a, a^\dagger] = 1$, and the noncommutative star-algebra
of polynomials in $(a, a^\dagger)$ with $2 \times 2$ complex matrix coefficients, together with
its operator representation on $X_\infty$ and banded matrix-entry vanishing bound.

All results in this module rely only on standard Lean axioms.

## Main Definitions

* `Papers.arxiv_2603_17553.SpinSpace`, `Papers.arxiv_2603_17553.SpinSign`,
  `Papers.arxiv_2603_17553.spinVec`, `Papers.arxiv_2603_17553.spinOrthonormalBasis`:
  two-level spinor space $\mathbb{C}^2$ and the $\sigma_3$-eigenbasis $s_\pm$.
* `Papers.arxiv_2603_17553.pauliSigma1Mat`, `Papers.arxiv_2603_17553.pauliSigma3Mat`,
  `Papers.arxiv_2603_17553.spinMatCLM`: Pauli matrices $\sigma_1, \sigma_3$ and bounded operator
  action of $M_2(\mathbb{C})$ on $\mathbb{C}^2$.
* `Papers.arxiv_2603_17553.JCStateSpace`, `Papers.arxiv_2603_17553.basisKet`,
  `Papers.arxiv_2603_17553.jcHilbertBasis`, `Papers.arxiv_2603_17553.finiteKetSubmodule`,
  `Papers.arxiv_2603_17553.finiteKetBasis`: completed tensor Hilbert space
  $X = F \mathbin{\widehat{\otimes}} \mathbb{C}^2$, orthonormal basis $|n, s_\pm\rangle$, and
  dense finite-ket subspace $X_\infty$.
* `Papers.arxiv_2603_17553.annihilOp`, `Papers.arxiv_2603_17553.createOp`,
  `Papers.arxiv_2603_17553.numberOp`, `Papers.arxiv_2603_17553.spinMatOp`: annihilation,
  creation, number, and lifted spin-matrix operators on $X_\infty$.
* `Papers.arxiv_2603_17553.BosonPoly`, `Papers.arxiv_2603_17553.bosonPolyDeg`,
  `Papers.arxiv_2603_17553.bosonPolyStar`, `Papers.arxiv_2603_17553.evalBosonPoly`:
  $M_2(\mathbb{C})$-coefficient polynomial algebra in $(a, a^\dagger)$, degree, formal adjoint
  involution, and representation on $X_\infty$.
-/

public section

namespace Papers.arxiv_2603_17553

open scoped InnerProductSpace ComplexOrder Pointwise

universe u

/-! ### Two-level spinor space, Pauli matrices, and eigenbasis -/
/-- Two-dimensional complex spinor Hilbert space $\mathbb{C}^2$ of the two-level molecule. -/
abbrev SpinSpace : Type := EuclideanSpace ℂ (Fin 2)
/-- Eigenvalue sign index $\pm$ for the $\sigma_3$-eigenbasis $s_\pm \in \mathbb{C}^2$. -/
inductive SpinSign : Type
  | plus : SpinSign
  | minus : SpinSign
  deriving DecidableEq
/-- Equivalence identifying `SpinSign.plus` with `0` and `SpinSign.minus` with `1` in `Fin 2`. -/
def SpinSign.toFin : SpinSign ≃ Fin 2 where
  toFun s := match s with | .plus => 0 | .minus => 1
  invFun i := if i = 0 then .plus else .minus
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Evaluation of `SpinSign.toFin` at `SpinSign.plus`. -/
@[simp, grind =] theorem SpinSign.toFin_plus : SpinSign.plus.toFin = 0 := by rfl
/-- Evaluation of `SpinSign.toFin` at `SpinSign.minus`. -/
@[simp, grind =] theorem SpinSign.toFin_minus : SpinSign.minus.toFin = 1 := by rfl
/-- Evaluation of `SpinSign.toFin.symm` at `0`. -/
@[simp, grind =] theorem SpinSign.toFin_symm_zero : SpinSign.toFin.symm 0 = .plus := by rfl
/-- Evaluation of `SpinSign.toFin.symm` at `1`. -/
@[simp, grind =] theorem SpinSign.toFin_symm_one : SpinSign.toFin.symm 1 = .minus := by rfl
/-- Finite type instance on `SpinSign` transferred along `SpinSign.toFin`. -/
instance instFintypeSpinSign : Fintype SpinSign :=
  Fintype.ofEquiv (Fin 2) SpinSign.toFin.symm
/-- `SpinSign` has cardinality `2`. -/
@[simp, grind =] theorem card_spinSign : Fintype.card SpinSign = 2 := by
  rw [Fintype.card_congr SpinSign.toFin, Fintype.card_fin]
/-- Summation over `SpinSign` expands to the sum of the `.plus` and `.minus` terms. -/
theorem sum_spinSign {M : Type*} [AddCommMonoid M] (f : SpinSign → M) :
    ∑ s : SpinSign, f s = f .plus + f .minus := by
  rw [← SpinSign.toFin.symm.sum_comp, Fin.sum_univ_two]
  simp
/-- Real eigenvalue $\pm 1$ associated with `SpinSign`. -/
def SpinSign.signVal : SpinSign → ℝ
  | .plus => 1
  | .minus => -1
/-- Eigenvalue `+1` for `SpinSign.plus`. -/
@[simp, grind =] theorem SpinSign.signVal_plus : SpinSign.plus.signVal = 1 := by rfl
/-- Eigenvalue `-1` for `SpinSign.minus`. -/
@[simp, grind =] theorem SpinSign.signVal_minus : SpinSign.minus.signVal = -1 := by rfl
/-- The square of `SpinSign.signVal` is `1`. -/
@[simp, grind =] theorem SpinSign.signVal_sq (s : SpinSign) : s.signVal ^ 2 = 1 := by
  cases s <;> norm_num
/-- Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
noncomputable def pauliSigma1Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]
/-- Definitional unfolding of `pauliSigma1Mat`. -/
theorem pauliSigma1Mat_def : pauliSigma1Mat = TauCeti.pauli ![1, 0, 0] := by rfl
/-- Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
noncomputable def pauliSigma3Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]
/-- Definitional unfolding of `pauliSigma3Mat`. -/
theorem pauliSigma3Mat_def : pauliSigma3Mat = TauCeti.pauli ![0, 0, 1] := by rfl
/-- Matrix entries of `pauliSigma1Mat`. -/
@[simp, grind =] theorem pauliSigma1Mat_apply (i j : Fin 2) :
    pauliSigma1Mat i j = if i = j then 0 else 1 := by
  rw [pauliSigma1Mat_def, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp
/-- Matrix entries of `pauliSigma3Mat`. -/
@[simp, grind =] theorem pauliSigma3Mat_apply (i j : Fin 2) :
    pauliSigma3Mat i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  rw [pauliSigma3Mat_def, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases j <;> simp
/-- The Pauli matrix $\sigma_1$ is Hermitian. -/
theorem isHermitian_pauliSigma1Mat : pauliSigma1Mat.IsHermitian :=
  TauCeti.isHermitian_pauli ![1, 0, 0]
/-- The Pauli matrix $\sigma_3$ is Hermitian. -/
theorem isHermitian_pauliSigma3Mat : pauliSigma3Mat.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 0, 1]
/-- Conjugate transpose of `pauliSigma1Mat`. -/
@[simp, grind =] theorem conjTranspose_pauliSigma1Mat :
    pauliSigma1Mat.conjTranspose = pauliSigma1Mat :=
  isHermitian_pauliSigma1Mat.eq
/-- Conjugate transpose of `pauliSigma3Mat`. -/
@[simp, grind =] theorem conjTranspose_pauliSigma3Mat :
    pauliSigma3Mat.conjTranspose = pauliSigma3Mat :=
  isHermitian_pauliSigma3Mat.eq
/-- Square of `pauliSigma1Mat` is the identity matrix. -/
@[simp, grind =] theorem pauliSigma1Mat_mul_self : pauliSigma1Mat * pauliSigma1Mat = 1 := by
  rw [pauliSigma1Mat_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]
/-- Square of `pauliSigma3Mat` is the identity matrix. -/
@[simp, grind =] theorem pauliSigma3Mat_mul_self : pauliSigma3Mat * pauliSigma3Mat = 1 := by
  rw [pauliSigma3Mat_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]
/-- Standard spinor basis vector $s_\pm \in \mathbb{C}^2$. -/
noncomputable def spinVec (s : SpinSign) : SpinSpace :=
  EuclideanSpace.single s.toFin (1 : ℂ)
/-- Definitional unfolding of `spinVec`. -/
theorem spinVec_def (s : SpinSign) : spinVec s = EuclideanSpace.single s.toFin (1 : ℂ) := by rfl
/-- Coordinate evaluation of `spinVec`. -/
@[simp, grind =] theorem spinVec_apply (s : SpinSign) (i : Fin 2) :
    spinVec s i = if i = s.toFin then 1 else 0 := by
  rw [spinVec_def, PiLp.single_apply]
/-- Inner product of spinor basis vectors $s_\pm$. -/
@[simp, grind =] theorem inner_spinVec (s s' : SpinSign) :
    ⟪spinVec s, spinVec s'⟫_ℂ = if s = s' then 1 else 0 := by
  rw [spinVec_def, spinVec_def, EuclideanSpace.inner_single_left]
  simp [SpinSign.toFin.injective.eq_iff]
/-- Norm of each spinor basis vector $s_\pm$ is `1`. -/
@[simp, grind =] theorem norm_spinVec (s : SpinSign) : ‖spinVec s‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_spinVec]
  simp
/-- The family `spinVec` is orthonormal in `SpinSpace`. -/
theorem orthonormal_spinVec : Orthonormal ℂ spinVec := by
  rw [orthonormal_iff_ite]
  intro s s'
  exact inner_spinVec s s'
/-- Orthonormal basis $s_\pm$ of `SpinSpace` indexed by `SpinSign`. -/
noncomputable def spinOrthonormalBasis : OrthonormalBasis SpinSign ℂ SpinSpace :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).reindex SpinSign.toFin.symm
/-- Definitional unfolding of `spinOrthonormalBasis`. -/
theorem spinOrthonormalBasis_def :
    spinOrthonormalBasis = (EuclideanSpace.basisFun (Fin 2) ℂ).reindex SpinSign.toFin.symm := by
  rfl
/-- Evaluation of `spinOrthonormalBasis` at `s` gives `spinVec s`. -/
@[simp, grind =] theorem spinOrthonormalBasis_apply (s : SpinSign) :
    spinOrthonormalBasis s = spinVec s := by
  rw [spinOrthonormalBasis_def, OrthonormalBasis.coe_reindex, Function.comp_apply,
    Equiv.symm_symm, EuclideanSpace.basisFun_apply, spinVec_def]
/-- Bounded linear operator on `SpinSpace` associated with a $2 \times 2$ complex matrix. -/
noncomputable def spinMatCLM (M : Matrix (Fin 2) (Fin 2) ℂ) : SpinSpace →L[ℂ] SpinSpace :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
/-- Definitional unfolding of `spinMatCLM`. -/
theorem spinMatCLM_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by rfl
/-- Evaluation of `spinMatCLM M` on a spinor vector. -/
theorem spinMatCLM_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinSpace) :
    spinMatCLM M v = Matrix.toEuclideanLin M v := by rfl
/-- Coordinatewise action of `spinMatCLM M`. -/
theorem spinMatCLM_apply_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (v : SpinSpace) (i : Fin 2) :
    spinMatCLM M v i = ∑ j : Fin 2, M i j * v j := by
  have h : spinMatCLM M v = Matrix.toEuclideanCLM (𝕜 := ℂ) M v := by
    rw [Matrix.toEuclideanCLM_apply, spinMatCLM_apply]
  rw [h, Matrix.toEuclideanCLM_apply_apply]
/-- `spinMatCLM` sends `0` to `0`. -/
@[simp, grind =] theorem spinMatCLM_zero : spinMatCLM 0 = 0 := by
  ext v i
  simp [spinMatCLM_apply_apply]
/-- `spinMatCLM` sends `1` to the identity continuous linear map. -/
@[simp, grind =] theorem spinMatCLM_one : spinMatCLM 1 = ContinuousLinearMap.id ℂ SpinSpace := by
  ext v i
  simp [spinMatCLM_apply_apply, Matrix.one_apply]
/-- `spinMatCLM` preserves addition. -/
@[simp, grind =] theorem spinMatCLM_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM (M + N) = spinMatCLM M + spinMatCLM N := by
  ext v i
  simp [spinMatCLM_apply_apply, add_mul, Finset.sum_add_distrib]
/-- `spinMatCLM` preserves negation. -/
@[simp, grind =] theorem spinMatCLM_neg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM (-M) = -spinMatCLM M := by
  ext v i
  simp [spinMatCLM_apply_apply]
/-- `spinMatCLM` preserves subtraction. -/
@[simp, grind =] theorem spinMatCLM_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM (M - N) = spinMatCLM M - spinMatCLM N := by
  rw [sub_eq_add_neg, spinMatCLM_add, spinMatCLM_neg, sub_eq_add_neg]
/-- `spinMatCLM` preserves complex scalar multiplication. -/
@[simp, grind =] theorem spinMatCLM_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM (c • M) = c • spinMatCLM M := by
  ext v i
  simp only [spinMatCLM_apply_apply, smul_apply, PiLp.smul_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma spinMatCLM_eq_toEuclideanCLM (A : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM A = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A := by
  ext v i
  rw [spinMatCLM_apply, Matrix.toEuclideanCLM_apply]
/-- `spinMatCLM` converts matrix multiplication to operator composition. -/
theorem spinMatCLM_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatCLM (M * N) = spinMatCLM M ∘L spinMatCLM N := by
  rw [spinMatCLM_eq_toEuclideanCLM (M * N), map_mul, ← spinMatCLM_eq_toEuclideanCLM M,
    ← spinMatCLM_eq_toEuclideanCLM N, ContinuousLinearMap.mul_def]
/-- Hilbert-space adjoint of `spinMatCLM M` is `spinMatCLM M.conjTranspose`. -/
@[simp, grind =] theorem adjoint_spinMatCLM (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ContinuousLinearMap.adjoint (spinMatCLM M) = spinMatCLM M.conjTranspose := by
  rw [spinMatCLM_eq_toEuclideanCLM M, spinMatCLM_eq_toEuclideanCLM M.conjTranspose,
    Matrix.adjoint_toEuclideanCLM]
/-- Expansion of `spinMatCLM M (spinVec s)` in the `spinVec` basis. -/
theorem spinMatCLM_spinVec (M : Matrix (Fin 2) (Fin 2) ℂ) (s : SpinSign) :
    spinMatCLM M (spinVec s) = ∑ s' : SpinSign, M s'.toFin s.toFin • spinVec s' := by
  ext i
  rw [spinMatCLM_apply_apply]
  simp only [spinVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
     ↓reduceIte]
  rw [sum_spinSign]
  fin_cases i <;> simp
/-- Eigenvalue equation $\sigma_3 s_\pm = \pm s_\pm$ on `SpinSpace`. -/
@[simp, grind =] theorem pauliSigma3_spinVec (s : SpinSign) :
    spinMatCLM pauliSigma3Mat (spinVec s) = (s.signVal : ℂ) • spinVec s := by
  rw [spinMatCLM_spinVec, sum_spinSign]
  cases s <;> simp
/-- Action $\sigma_1 s_+ = s_-$ of the first Pauli operator on $s_+$. -/
@[simp, grind =] theorem pauliSigma1_spinVec_plus :
    spinMatCLM pauliSigma1Mat (spinVec .plus) = spinVec .minus := by
  rw [spinMatCLM_spinVec, sum_spinSign]
  simp
/-- Action $\sigma_1 s_- = s_+$ of the first Pauli operator on $s_-$. -/
@[simp, grind =] theorem pauliSigma1_spinVec_minus :
    spinMatCLM pauliSigma1Mat (spinVec .minus) = spinVec .plus := by
  rw [spinMatCLM_spinVec, sum_spinSign]
  simp

/-! ### Coupled Hilbert space and dense finite-ket core -/
/-- Coupled field-molecule Hilbert space $X = F \mathbin{\widehat{\otimes}} \mathbb{C}^2$. -/
abbrev JCStateSpace (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F] : Type u :=
  HilbertTensor ℂ F SpinSpace

section StateSpace

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
/-- Product basis ket $|n, s\rangle = |n\rangle \mathbin{\widehat{\otimes}} s$ in
`JCStateSpace F`. -/
noncomputable def basisKet (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) : JCStateSpace F :=
  HilbertTensor.tmul ℂ (ket n) (spinVec s)
/-- Definitional unfolding of `basisKet`. -/
theorem basisKet_def (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    basisKet ket n s = HilbertTensor.tmul ℂ (ket n) (spinVec s) := by rfl
/-- Inner product of product basis kets $|n, s\rangle$ and $|n', s'\rangle$. -/
@[simp, grind =] theorem inner_basisKet (ket : HilbertBasis ℕ ℂ F) (n n' : ℕ) (s s' : SpinSign) :
    ⟪basisKet ket n s, basisKet ket n' s'⟫_ℂ = if n = n' ∧ s = s' then 1 else 0 := by
  rw [basisKet_def, basisKet_def, HilbertTensor.inner_tmul,
    orthonormal_iff_ite.mp ket.orthonormal n n', inner_spinVec]
  by_cases hn : n = n' <;> by_cases hs : s = s' <;> simp [hn, hs]
/-- Norm of each product basis ket $|n, s\rangle$ is `1`. -/
@[simp, grind =] theorem norm_basisKet (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    ‖basisKet ket n s‖ = 1 := by
  rw [basisKet_def, HilbertTensor.norm_tmul, ket.orthonormal.1 n, norm_spinVec, mul_one]
/-- The product family `(n, s) ↦ basisKet ket n s` is orthonormal in `JCStateSpace F`. -/
theorem orthonormal_basisKet (ket : HilbertBasis ℕ ℂ F) :
    Orthonormal ℂ (fun p : ℕ × SpinSign ↦ basisKet ket p.1 p.2) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_basisKet]
  simp [Prod.ext_iff]

private lemma clm_eq_zero_of_hilbertBasis {ι E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (b : HilbertBasis ι ℂ E) (f : E →L[ℂ] G) (hf : ∀ i, f (b i) = 0) (x : E) : f x = 0 := by
  have hker : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker (f : E →ₗ[ℂ] G) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (hf i)
  have hcl := Submodule.topologicalClosure_minimal _ hker f.isClosed_ker
  rw [b.dense_span] at hcl
  exact LinearMap.mem_ker.mp (hcl (Submodule.mem_top (x := x)))
/-- The orthogonal complement of the span of product basis kets `basisKet ket n s` is `⊥`. -/
theorem orthogonal_span_basisKet_eq_bot (ket : HilbertBasis ℕ ℂ F) :
    (Submodule.span ℂ (Set.range fun p : ℕ × SpinSign ↦ basisKet ket p.1 p.2))ᗮ = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  have hbasis (n : ℕ) (s : SpinSign) : ⟪u, basisKet ket n s⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ u).mp hu _ (Submodule.subset_span ⟨(n, s), rfl⟩)
  have h1 (n : ℕ) (y : SpinSpace) : ⟪u, HilbertTensor.tmul ℂ (ket n) y⟫_ℂ = 0 := by
    have hzero := clm_eq_zero_of_hilbertBasis spinOrthonormalBasis.toHilbertBasis
      ((innerSL ℂ u).comp (HilbertTensor.tmulRight ℂ (ket n)))
      (fun s ↦ by
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, HilbertTensor.tmulRight_apply]
        have hbs : spinOrthonormalBasis.toHilbertBasis s = spinVec s := by
          rw [OrthonormalBasis.coe_toHilbertBasis, spinOrthonormalBasis_apply]
        rw [hbs, ← basisKet_def]
        exact hbasis n s) y
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      HilbertTensor.tmulRight_apply] using hzero
  refine HilbertTensor.ext_inner_tmul_right fun x y ↦ ?_
  rw [inner_zero_left]
  have hzero := clm_eq_zero_of_hilbertBasis ket
    ((innerSL ℂ u).comp (HilbertTensor.tmulLeft ℂ y))
    (fun n ↦ by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, HilbertTensor.tmulLeft_apply]
      exact h1 n y) x
  simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    HilbertTensor.tmulLeft_apply] using hzero
/-- Orthonormal Hilbert basis $|n, s_\pm\rangle$ of the coupled Hilbert space `JCStateSpace F`. -/
noncomputable def jcHilbertBasis (ket : HilbertBasis ℕ ℂ F) :
    HilbertBasis (ℕ × SpinSign) ℂ (JCStateSpace F) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_basisKet ket)
    (orthogonal_span_basisKet_eq_bot ket)
/-- Definitional unfolding of `jcHilbertBasis`. -/
theorem jcHilbertBasis_def (ket : HilbertBasis ℕ ℂ F) :
    jcHilbertBasis ket = HilbertBasis.mkOfOrthogonalEqBot (orthonormal_basisKet ket)
      (orthogonal_span_basisKet_eq_bot ket) := by rfl
/-- Evaluation of `jcHilbertBasis ket` at `(n, s)` yields `basisKet ket n s`. -/
@[simp, grind =] theorem jcHilbertBasis_apply (ket : HilbertBasis ℕ ℂ F) (p : ℕ × SpinSign) :
    jcHilbertBasis ket p = basisKet ket p.1 p.2 := by
  rw [jcHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
/-- Subspace $X_\infty \subset X$ of finite complex linear combinations of $|n, s_\pm\rangle$. -/
noncomputable def finiteKetSubmodule (ket : HilbertBasis ℕ ℂ F) : Submodule ℂ (JCStateSpace F) :=
  Submodule.span ℂ (Set.range fun p : ℕ × SpinSign ↦ basisKet ket p.1 p.2)
/-- Definitional unfolding of `finiteKetSubmodule`. -/
theorem finiteKetSubmodule_def (ket : HilbertBasis ℕ ℂ F) :
    finiteKetSubmodule ket =
      Submodule.span ℂ (Set.range fun p : ℕ × SpinSign ↦ basisKet ket p.1 p.2) := by rfl
/-- Each product basis ket `basisKet ket n s` belongs to `finiteKetSubmodule ket`. -/
theorem basisKet_mem_finiteKetSubmodule (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    basisKet ket n s ∈ finiteKetSubmodule ket := by
  rw [finiteKetSubmodule_def]
  exact Submodule.subset_span ⟨(n, s), rfl⟩
/-- Product basis ket $|n, s\rangle$ viewed as an element of `finiteKetSubmodule ket`. -/
noncomputable def basisKetMem (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    finiteKetSubmodule ket :=
  ⟨basisKet ket n s, basisKet_mem_finiteKetSubmodule ket n s⟩
/-- Definitional unfolding of `basisKetMem`. -/
theorem basisKetMem_def (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    basisKetMem ket n s = ⟨basisKet ket n s, basisKet_mem_finiteKetSubmodule ket n s⟩ := by rfl
/-- Coercion of `basisKetMem ket n s` to `JCStateSpace F` is `basisKet ket n s`. -/
@[simp, grind =] theorem coe_basisKetMem (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    (basisKetMem ket n s : JCStateSpace F) = basisKet ket n s := by rfl
/-- The finite-ket subspace $X_\infty$ is dense in `JCStateSpace F`. -/
theorem dense_finiteKetSubmodule (ket : HilbertBasis ℕ ℂ F) :
    Dense (finiteKetSubmodule ket : Set (JCStateSpace F)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, finiteKetSubmodule_def]
  have hrange : (Set.range fun p : ℕ × SpinSign ↦ basisKet ket p.1 p.2) =
      Set.range (jcHilbertBasis ket) := by
    ext x
    simp
  rw [hrange]
  exact (jcHilbertBasis ket).dense_span
/-- Linear independence of `basisKetMem ket` in `finiteKetSubmodule ket`. -/
theorem linearIndependent_basisKetMem (ket : HilbertBasis ℕ ℂ F) :
    LinearIndependent ℂ (fun p : ℕ × SpinSign ↦ basisKetMem ket p.1 p.2) := by
  have hli := (orthonormal_basisKet ket).linearIndependent
  exact LinearIndependent.of_comp (finiteKetSubmodule ket).subtype hli
/-- The family `basisKetMem ket` spans `finiteKetSubmodule ket`. -/
theorem top_le_span_basisKetMem (ket : HilbertBasis ℕ ℂ F) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun p : ℕ × SpinSign ↦ basisKetMem ket p.1 p.2) := by
  intro u _
  have hu : (u : JCStateSpace F) ∈
      Submodule.map (finiteKetSubmodule ket).subtype
        (Submodule.span ℂ (Set.range fun p : ℕ × SpinSign ↦ basisKetMem ket p.1 p.2)) := by
    have hmem : (u : JCStateSpace F) ∈
        Submodule.span ℂ (Set.range fun p : ℕ × SpinSign ↦ basisKet ket p.1 p.2) := by
      rw [← finiteKetSubmodule_def]
      exact u.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨p, rfl⟩
      exact ⟨basisKetMem ket p.1 p.2, Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      exact Submodule.smul_mem _ c hy
  rcases hu with ⟨v, hv, hvu⟩
  exact Subtype.ext hvu ▸ hv
/-- Algebraic `ℂ`-basis of `finiteKetSubmodule ket` indexed by `ℕ × SpinSign`. -/
noncomputable def finiteKetBasis (ket : HilbertBasis ℕ ℂ F) :
    Module.Basis (ℕ × SpinSign) ℂ ↥(finiteKetSubmodule ket) :=
  Module.Basis.mk (linearIndependent_basisKetMem ket) (top_le_span_basisKetMem ket)
/-- Definitional unfolding of `finiteKetBasis`. -/
theorem finiteKetBasis_def (ket : HilbertBasis ℕ ℂ F) :
    finiteKetBasis ket =
      Module.Basis.mk (linearIndependent_basisKetMem ket) (top_le_span_basisKetMem ket) := by rfl
/-- Evaluation of `finiteKetBasis ket` at `(n, s)` is `basisKetMem ket n s`. -/
@[simp, grind =] theorem finiteKetBasis_apply (ket : HilbertBasis ℕ ℂ F) (p : ℕ × SpinSign) :
    finiteKetBasis ket p = basisKetMem ket p.1 p.2 := by
  rw [finiteKetBasis_def, Module.Basis.coe_mk]
/-- Coordinates of `u : finiteKetSubmodule ket` in `finiteKetBasis ket` equal inner products
with `basisKet ket p.1 p.2`. -/
@[simp, grind =] theorem finiteKetBasis_repr_eq_inner (ket : HilbertBasis ℕ ℂ F)
    (u : finiteKetSubmodule ket) (p : ℕ × SpinSign) :
    (finiteKetBasis ket).repr u p = ⟪basisKet ket p.1 p.2, (u : JCStateSpace F)⟫_ℂ := by
  conv_rhs => rw [← (finiteKetBasis ket).linearCombination_repr u]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, inner_sum]
  simp only [Submodule.coe_smul_of_tower, finiteKetBasis_apply, coe_basisKetMem, inner_smul_right,
    inner_basisKet, ← Prod.ext_iff]
  by_cases hp : p ∈ ((finiteKetBasis ket).repr u).support
  · rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [Ne.symm hqp]
    · intro hp'
      exact absurd hp hp'
  · rw [Finsupp.notMem_support_iff.mp hp, Finset.sum_eq_zero]
    intro q hq
    have hne : p ≠ q := fun h ↦ hp (h ▸ hq)
    simp [hne]
/-- Every vector in `JCStateSpace F` whose coordinates vanish above mode `N` equals its finite
basis expansion up to `N`. -/
theorem eq_sum_basisKet_of_bound (ket : HilbertBasis ℕ ℂ F) {x : JCStateSpace F} {N : ℕ}
    (hx : ∀ n : ℕ, ∀ s : SpinSign, N < n → ⟪basisKet ket n s, x⟫_ℂ = 0) :
    x = ∑ n ∈ Finset.Iic N, ∑ s : SpinSign, ⟪basisKet ket n s, x⟫_ℂ • basisKet ket n s := by
  have hsum := (jcHilbertBasis ket).hasSum_repr x
  have hsupp : Function.support
      (fun p : ℕ × SpinSign ↦ (jcHilbertBasis ket).repr x p • jcHilbertBasis ket p) ⊆
      ↑(Finset.Iic N ×ˢ (Finset.univ : Finset SpinSign)) := by
    intro p hp
    rw [Function.mem_support, HilbertBasis.repr_apply_apply, jcHilbertBasis_apply] at hp
    simp only [Finset.coe_product, Finset.coe_Iic, Finset.coe_univ, Set.mem_prod, Set.mem_Iic,
      Set.mem_univ, and_true]
    by_contra hlt
    exact hp (by rw [hx p.1 p.2 (not_le.mp hlt), zero_smul])
  conv_lhs => rw [← hsum.tsum_eq]
  rw [tsum_eq_sum fun p hp ↦ Function.notMem_support.mp (fun h ↦ hp (hsupp h)),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [HilbertBasis.repr_apply_apply, jcHilbertBasis_apply]
/-- Characterization of `finiteKetSubmodule ket` by vanishing of high-mode inner products. -/
theorem mem_finiteKetSubmodule_iff_exists_bound (ket : HilbertBasis ℕ ℂ F) (x : JCStateSpace F) :
    x ∈ finiteKetSubmodule ket ↔
      ∃ N : ℕ, ∀ n : ℕ, ∀ s : SpinSign, N < n → ⟪basisKet ket n s, x⟫_ℂ = 0 := by
  constructor
  · intro hx
    refine ⟨(((finiteKetBasis ket).repr ⟨x, hx⟩).support.sup Prod.fst), fun n s hn ↦ ?_⟩
    have hnot : (n, s) ∉ ((finiteKetBasis ket).repr ⟨x, hx⟩).support := by
      intro hmem
      exact not_le_of_gt hn (Finset.le_sup (f := Prod.fst) hmem)
    rw [← finiteKetBasis_repr_eq_inner ket ⟨x, hx⟩ (n, s)]
    exact Finsupp.notMem_support_iff.mp hnot
  · rintro ⟨N, hN⟩
    rw [eq_sum_basisKet_of_bound ket hN]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (basisKetMem ket n s).2

/-! ### Annihilation, creation, number, and lifted spin-matrix operators on $X_\infty$ -/
/-- Bosonic annihilation operator $a$ on $X_\infty$. -/
noncomputable def annihilOp (ket : HilbertBasis ℕ ℂ F) :
    Module.End ℂ ↥(finiteKetSubmodule ket) :=
  (finiteKetBasis ket).constr ℂ fun p : ℕ × SpinSign ↦
    match p.1 with
    | 0 => 0
    | m + 1 => (Real.sqrt (m + 1 : ℝ) : ℂ) • basisKetMem ket m p.2
/-- Definitional unfolding of `annihilOp`. -/
theorem annihilOp_def (ket : HilbertBasis ℕ ℂ F) :
    annihilOp ket = (finiteKetBasis ket).constr ℂ fun p : ℕ × SpinSign ↦
      match p.1 with
      | 0 => 0
      | m + 1 => (Real.sqrt (m + 1 : ℝ) : ℂ) • basisKetMem ket m p.2 := by rfl
/-- The annihilation operator annihilates vacuum kets $|0, s\rangle$. -/
@[simp, grind =] theorem annihilOp_basisKetMem_zero (ket : HilbertBasis ℕ ℂ F) (s : SpinSign) :
    annihilOp ket (basisKetMem ket 0 s) = 0 := by
  rw [annihilOp_def, ← finiteKetBasis_apply ket (0, s), Module.Basis.constr_basis]
/-- Action of the annihilation operator on excited kets $|m + 1, s\rangle$. -/
@[simp, grind =] theorem annihilOp_basisKetMem_succ (ket : HilbertBasis ℕ ℂ F) (m : ℕ)
    (s : SpinSign) :
    annihilOp ket (basisKetMem ket (m + 1) s) =
      (Real.sqrt (m + 1 : ℝ) : ℂ) • basisKetMem ket m s := by
  rw [annihilOp_def, ← finiteKetBasis_apply ket (m + 1, s), Module.Basis.constr_basis]
/-- Unified formula $a |n, s\rangle = \sqrt{n} |n - 1, s\rangle$ for all $n \in \mathbb{N}$. -/
theorem annihilOp_basisKetMem (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    annihilOp ket (basisKetMem ket n s) =
      (Real.sqrt (n : ℝ) : ℂ) • basisKetMem ket (n - 1) s := by
  cases n with
  | zero => simp
  | succ m => simp
/-- Bosonic creation operator $a^\dagger$ on $X_\infty$. -/
noncomputable def createOp (ket : HilbertBasis ℕ ℂ F) :
    Module.End ℂ ↥(finiteKetSubmodule ket) :=
  (finiteKetBasis ket).constr ℂ fun p : ℕ × SpinSign ↦
    (Real.sqrt (p.1 + 1 : ℝ) : ℂ) • basisKetMem ket (p.1 + 1) p.2
/-- Definitional unfolding of `createOp`. -/
theorem createOp_def (ket : HilbertBasis ℕ ℂ F) :
    createOp ket = (finiteKetBasis ket).constr ℂ fun p : ℕ × SpinSign ↦
      (Real.sqrt (p.1 + 1 : ℝ) : ℂ) • basisKetMem ket (p.1 + 1) p.2 := by rfl
/-- Action $a^\dagger |n, s\rangle = \sqrt{n + 1} |n + 1, s\rangle$ of the creation operator. -/
@[simp, grind =] theorem createOp_basisKetMem (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    createOp ket (basisKetMem ket n s) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • basisKetMem ket (n + 1) s := by
  rw [createOp_def, ← finiteKetBasis_apply ket (n, s), Module.Basis.constr_basis]
/-- Bosonic number operator $a^\dagger a$ on $X_\infty$. -/
noncomputable def numberOp (ket : HilbertBasis ℕ ℂ F) :
    Module.End ℂ ↥(finiteKetSubmodule ket) :=
  createOp ket * annihilOp ket
/-- Definitional unfolding of `numberOp`. -/
theorem numberOp_def (ket : HilbertBasis ℕ ℂ F) :
    numberOp ket = createOp ket * annihilOp ket := by rfl
/-- Eigenvalue action $a^\dagger a |n, s\rangle = n |n, s\rangle$ of `numberOp`. -/
@[simp, grind =] theorem numberOp_basisKetMem (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    numberOp ket (basisKetMem ket n s) = (n : ℂ) • basisKetMem ket n s := by
  rw [numberOp_def, mul_apply_eq_comp]
  cases n with
  | zero => simp
  | succ m =>
    rw [annihilOp_basisKetMem_succ, map_smul, createOp_basisKetMem, smul_smul]
    congr 1
    have hsq : Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ) = (m : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    exact_mod_cast hsq
/-- Canonical commutation relation $[a, a^\dagger] = a a^\dagger - a^\dagger a = 1$ on
$X_\infty$. -/
theorem commutator_annihilOp_createOp (ket : HilbertBasis ℕ ℂ F) :
    annihilOp ket * createOp ket - createOp ket * annihilOp ket = 1 := by
  refine (finiteKetBasis ket).ext fun p ↦ ?_
  rcases p with ⟨n, s⟩
  rw [finiteKetBasis_apply, LinearMap.sub_apply, one_apply_eq_self, ← numberOp_def,
    numberOp_basisKetMem, mul_apply_eq_comp, createOp_basisKetMem, map_smul,
    annihilOp_basisKetMem_succ, smul_smul]
  have hsq : ((Real.sqrt (n + 1 : ℝ) : ℂ) * (Real.sqrt (n + 1 : ℝ) : ℂ)) = (n : ℂ) + 1 := by
    have hr : Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    exact_mod_cast hr
  rw [hsq, add_smul, one_smul, add_sub_cancel_left]

private lemma inner_end_eq_of_basis (ket : HilbertBasis ℕ ℂ F)
    (A B : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hb : ∀ n k : ℕ, ∀ s r : SpinSign,
      ⟪(A (basisKetMem ket n s) : JCStateSpace F), (basisKet ket k r)⟫_ℂ =
        ⟪basisKet ket n s, (B (basisKetMem ket k r) : JCStateSpace F)⟫_ℂ)
    (u v : finiteKetSubmodule ket) :
    ⟪(A u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F), (B v : JCStateSpace F)⟫_ℂ := by
  have hv (n : ℕ) (s : SpinSign) (w : finiteKetSubmodule ket) :
      ⟪(A (basisKetMem ket n s) : JCStateSpace F), (w : JCStateSpace F)⟫_ℂ =
        ⟪basisKet ket n s, (B w : JCStateSpace F)⟫_ℂ := by
    let f : ↥(finiteKetSubmodule ket) →ₗ[ℂ] ℂ :=
      { toFun x := ⟪(A (basisKetMem ket n s) : JCStateSpace F), (x : JCStateSpace F)⟫_ℂ
        map_add' x y := by simp [inner_add_right]
        map_smul' c x := by simp [inner_smul_right] }
    let g : ↥(finiteKetSubmodule ket) →ₗ[ℂ] ℂ :=
      { toFun x := ⟪basisKet ket n s, (B x : JCStateSpace F)⟫_ℂ
        map_add' x y := by simp [map_add, inner_add_right]
        map_smul' c x := by simp [map_smul, inner_smul_right] }
    have hfg : f = g := (finiteKetBasis ket).ext fun q ↦ by
      simpa [f, g] using hb n q.1 s q.2
    exact LinearMap.congr_fun hfg w
  let f' : ↥(finiteKetSubmodule ket) →ₗ[ℂ] ℂ :=
    { toFun x := ⟪(v : JCStateSpace F), (A x : JCStateSpace F)⟫_ℂ
      map_add' x y := by simp [map_add, inner_add_right]
      map_smul' c x := by simp [map_smul, inner_smul_right] }
  let g' : ↥(finiteKetSubmodule ket) →ₗ[ℂ] ℂ :=
    { toFun x := ⟪(B v : JCStateSpace F), (x : JCStateSpace F)⟫_ℂ
      map_add' x y := by simp [inner_add_right]
      map_smul' c x := by simp [inner_smul_right] }
  have hfg' : f' = g' := (finiteKetBasis ket).ext fun p ↦ by
    change ⟪(v : JCStateSpace F), (A (finiteKetBasis ket p) : JCStateSpace F)⟫_ℂ =
      ⟪(B v : JCStateSpace F), (finiteKetBasis ket p : JCStateSpace F)⟫_ℂ
    rw [finiteKetBasis_apply, ← inner_conj_symm (v : JCStateSpace F), hv p.1 p.2 v,
      inner_conj_symm]
    rfl
  have hu := LinearMap.congr_fun hfg' u
  change ⟪(v : JCStateSpace F), (A u : JCStateSpace F)⟫_ℂ =
    ⟪(B v : JCStateSpace F), (u : JCStateSpace F)⟫_ℂ at hu
  simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) hu
/-- Formal adjointness $\langle a u, v \rangle = \langle u, a^\dagger v \rangle$ on $X_\infty$. -/
theorem inner_annihilOp_eq_createOp (ket : HilbertBasis ℕ ℂ F)
    (u v : finiteKetSubmodule ket) :
    ⟪(annihilOp ket u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F), (createOp ket v : JCStateSpace F)⟫_ℂ := by
  refine inner_end_eq_of_basis ket (annihilOp ket) (createOp ket) (fun n k s r ↦ ?_) u v
  cases n with
  | zero =>
    rw [annihilOp_basisKetMem_zero, createOp_basisKetMem, Submodule.coe_zero, inner_zero_left,
      Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_right, inner_basisKet]
    simp
  | succ m =>
    rw [annihilOp_basisKetMem_succ, createOp_basisKetMem, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, coe_basisKetMem, coe_basisKetMem, inner_smul_left,
      inner_smul_right, inner_basisKet, inner_basisKet]
    simp only [Complex.conj_ofReal, Nat.add_right_cancel_iff]
    by_cases hmk : m = k
    · subst hmk
      rfl
    · simp [hmk]
/-- Formal adjointness $\langle a^\dagger u, v \rangle = \langle u, a v \rangle$ on $X_\infty$. -/
theorem inner_createOp_eq_annihilOp (ket : HilbertBasis ℕ ℂ F)
    (u v : finiteKetSubmodule ket) :
    ⟪(createOp ket u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F), (annihilOp ket v : JCStateSpace F)⟫_ℂ := by
  simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) (inner_annihilOp_eq_createOp ket v u).symm
/-- The bounded tensor operator `HilbertTensor.mapL (.id ℂ F) (spinMatCLM M)` maps
`finiteKetSubmodule ket` into itself. -/
theorem mapsTo_mapL_spinMatCLM (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) {x : JCStateSpace F} (hx : x ∈ finiteKetSubmodule ket) :
    HilbertTensor.mapL (.id ℂ F) (spinMatCLM M) x ∈ finiteKetSubmodule ket := by
  rw [finiteKetSubmodule_def] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨n, s⟩, rfl⟩
    dsimp only
    rw [basisKet_def, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, spinMatCLM_spinVec]
    have htmul : HilbertTensor.tmul ℂ (ket n)
        (∑ s' : SpinSign, M s'.toFin s.toFin • spinVec s') =
        ∑ s' : SpinSign, M s'.toFin s.toFin • basisKet ket n s' := by
      rw [← HilbertTensor.tmulRight_apply, map_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [map_smul, HilbertTensor.tmulRight_apply, basisKet_def]
    rw [htmul]
    exact Submodule.sum_mem _ fun s' _ ↦ Submodule.smul_mem _ _ (basisKetMem ket n s').2
  · simp
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    rw [map_smul]
    exact Submodule.smul_mem _ c hy
/-- Restriction of $\mathrm{Id}_F \mathbin{\widehat{\otimes}} M$ to the invariant core
$X_\infty$. -/
noncomputable def spinMatOp (ket : HilbertBasis ℕ ℂ F) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ ↥(finiteKetSubmodule ket) :=
  LinearMap.restrict (HilbertTensor.mapL (.id ℂ F) (spinMatCLM M)).toLinearMap
    fun _ hx ↦ mapsTo_mapL_spinMatCLM ket M hx
/-- Definitional unfolding of `spinMatOp`. -/
theorem spinMatOp_def (ket : HilbertBasis ℕ ℂ F) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOp ket M = LinearMap.restrict (HilbertTensor.mapL (.id ℂ F) (spinMatCLM M)).toLinearMap
      fun _ hx ↦ mapsTo_mapL_spinMatCLM ket M hx := by rfl
/-- Coercion of `spinMatOp ket M u` to `JCStateSpace F` equals the action of
`HilbertTensor.mapL (.id ℂ F) (spinMatCLM M)`. -/
@[simp, grind =] theorem coe_spinMatOp_apply (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (u : finiteKetSubmodule ket) :
    (spinMatOp ket M u : JCStateSpace F) =
      HilbertTensor.mapL (.id ℂ F) (spinMatCLM M) (u : JCStateSpace F) := by rfl
/-- Action of `spinMatOp ket M` on product basis kets $|n, s\rangle$. -/
@[simp, grind =] theorem spinMatOp_basisKetMem (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (s : SpinSign) :
    spinMatOp ket M (basisKetMem ket n s) =
      ∑ s' : SpinSign, M s'.toFin s.toFin • basisKetMem ket n s' := by
  apply Subtype.ext
  rw [coe_spinMatOp_apply, coe_basisKetMem, basisKet_def, HilbertTensor.mapL_tmul,
    ContinuousLinearMap.id_apply, spinMatCLM_spinVec, Submodule.coe_sum,
    ← HilbertTensor.tmulRight_apply, map_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [map_smul, HilbertTensor.tmulRight_apply, Submodule.coe_smul_of_tower, coe_basisKetMem,
    basisKet_def]
/-- `spinMatOp ket` sends `0` to `0`. -/
@[simp, grind =] theorem spinMatOp_zero (ket : HilbertBasis ℕ ℂ F) :
    spinMatOp ket 0 = 0 := by
  ext u : 1
  apply Subtype.ext
  simp
/-- `spinMatOp ket` sends `1` to `1`. -/
@[simp, grind =] theorem spinMatOp_one (ket : HilbertBasis ℕ ℂ F) :
    spinMatOp ket 1 = 1 := by
  ext u : 1
  apply Subtype.ext
  simp [HilbertTensor.mapL_id_id]
/-- `spinMatOp ket` preserves addition. -/
@[simp, grind =] theorem spinMatOp_add (ket : HilbertBasis ℕ ℂ F)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOp ket (M + N) = spinMatOp ket M + spinMatOp ket N := by
  ext u : 1
  apply Subtype.ext
  simp [HilbertTensor.mapL_add_right]
/-- `spinMatOp ket` preserves complex scalar multiplication. -/
@[simp, grind =] theorem spinMatOp_smul (ket : HilbertBasis ℕ ℂ F) (c : ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOp ket (c • M) = c • spinMatOp ket M := by
  ext u : 1
  apply Subtype.ext
  simp [HilbertTensor.mapL_smul_right]
/-- `spinMatOp ket` preserves negation. -/
@[simp, grind =] theorem spinMatOp_neg (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOp ket (-M) = -spinMatOp ket M := by
  have hneg : (-M : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • M := by simp
  rw [hneg, spinMatOp_smul, neg_one_smul]
/-- `spinMatOp ket` preserves subtraction. -/
@[simp, grind =] theorem spinMatOp_sub (ket : HilbertBasis ℕ ℂ F)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOp ket (M - N) = spinMatOp ket M - spinMatOp ket N := by
  rw [sub_eq_add_neg, spinMatOp_add, spinMatOp_neg, sub_eq_add_neg]
/-- `spinMatOp ket` preserves multiplication. -/
@[simp, grind =] theorem spinMatOp_mul (ket : HilbertBasis ℕ ℂ F)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOp ket (M * N) = spinMatOp ket M * spinMatOp ket N := by
  ext u : 1
  apply Subtype.ext
  rw [mul_apply_eq_comp, coe_spinMatOp_apply, coe_spinMatOp_apply, coe_spinMatOp_apply,
    spinMatCLM_mul, ← ContinuousLinearMap.comp_apply, ← HilbertTensor.mapL_comp,
    ContinuousLinearMap.id_comp]
/-- Ring homomorphism embedding $M_2(\mathbb{C})$ into `Module.End ℂ ↥(finiteKetSubmodule ket)`. -/
noncomputable def spinMatOpHom (ket : HilbertBasis ℕ ℂ F) :
    Matrix (Fin 2) (Fin 2) ℂ →+* Module.End ℂ ↥(finiteKetSubmodule ket) where
  toFun := spinMatOp ket
  map_one' := spinMatOp_one ket
  map_mul' := spinMatOp_mul ket
  map_zero' := spinMatOp_zero ket
  map_add' := spinMatOp_add ket
/-- Evaluation of `spinMatOpHom` is `spinMatOp`. -/
@[simp, grind =] theorem spinMatOpHom_apply (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinMatOpHom ket M = spinMatOp ket M := by rfl
/-- Formal adjointness $\langle (\mathrm{Id} \otimes M) u, v \rangle =
\langle u, (\mathrm{Id} \otimes M^*) v \rangle$ on $X_\infty$. -/
theorem inner_spinMatOp_eq_conjTranspose (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : finiteKetSubmodule ket) :
    ⟪(spinMatOp ket M u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F), (spinMatOp ket M.conjTranspose v : JCStateSpace F)⟫_ℂ := by
  rw [coe_spinMatOp_apply, coe_spinMatOp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    HilbertTensor.adjoint_mapL_id_left, adjoint_spinMatCLM]
/-- Every lifted spin matrix commutes with the annihilation operator on $X_\infty$. -/
theorem commute_spinMatOp_annihilOp (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinMatOp ket M) (annihilOp ket) := by
  rw [Commute, SemiconjBy]
  refine (finiteKetBasis ket).ext fun p ↦ ?_
  rcases p with ⟨n, s⟩
  rw [finiteKetBasis_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  cases n with
  | zero =>
    rw [annihilOp_basisKetMem_zero, map_zero, spinMatOp_basisKetMem, map_sum]
    refine (Finset.sum_eq_zero fun s' _ ↦ ?_).symm
    rw [map_smul, annihilOp_basisKetMem_zero, smul_zero]
  | succ m =>
    rw [annihilOp_basisKetMem_succ, map_smul, spinMatOp_basisKetMem, spinMatOp_basisKetMem,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [map_smul, annihilOp_basisKetMem_succ, smul_comm]
/-- Every lifted spin matrix commutes with the creation operator on $X_\infty$. -/
theorem commute_spinMatOp_createOp (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinMatOp ket M) (createOp ket) := by
  rw [Commute, SemiconjBy]
  refine (finiteKetBasis ket).ext fun p ↦ ?_
  rcases p with ⟨n, s⟩
  rw [finiteKetBasis_apply, mul_apply_eq_comp, mul_apply_eq_comp, createOp_basisKetMem,
    map_smul, spinMatOp_basisKetMem, spinMatOp_basisKetMem, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [map_smul, createOp_basisKetMem, smul_comm]

end StateSpace

/-! ### Polynomial algebra `BosonPoly` in $(a, a^\dagger)$ with $M_2(\mathbb{C})$ coefficients -/
/-- Noncommutative polynomial algebra in formal bosonic generators `(a, a†)` (`false` for $a$,
`true` for $a^\dagger$) with $2 \times 2$ complex matrix coefficients. -/
abbrev BosonPoly : Type :=
  MonoidAlgebra (Matrix (Fin 2) (Fin 2) ℂ) (FreeMonoid Bool)
/-- Constant matrix polynomial embedding $M \in M_2(\mathbb{C})$ into `BosonPoly`. -/
noncomputable def bpMat (M : Matrix (Fin 2) (Fin 2) ℂ) : BosonPoly :=
  MonoidAlgebra.single 1 M
/-- Definitional unfolding of `bpMat`. -/
theorem bpMat_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMat M = MonoidAlgebra.single 1 M := by rfl
/-- Ring homomorphism embedding $M_2(\mathbb{C})$ into `BosonPoly`. -/
noncomputable def bpMatHom : Matrix (Fin 2) (Fin 2) ℂ →+* BosonPoly :=
  MonoidAlgebra.singleOneRingHom
/-- Definitional unfolding of `bpMatHom`. -/
theorem bpMatHom_def : bpMatHom = MonoidAlgebra.singleOneRingHom := by rfl
/-- Evaluation of `bpMatHom` is `bpMat`. -/
@[simp, grind =] theorem bpMatHom_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMatHom M = bpMat M := by rfl
/-- `bpMat` sends `0` to `0`. -/
@[simp, grind =] theorem bpMat_zero : bpMat 0 = 0 := map_zero bpMatHom
/-- `bpMat` sends `1` to `1`. -/
@[simp, grind =] theorem bpMat_one : bpMat 1 = 1 := map_one bpMatHom
/-- `bpMat` preserves addition. -/
@[simp, grind =] theorem bpMat_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMat (M + N) = bpMat M + bpMat N := map_add bpMatHom M N
/-- `bpMat` preserves negation. -/
@[simp, grind =] theorem bpMat_neg (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMat (-M) = -bpMat M := map_neg bpMatHom M
/-- `bpMat` preserves subtraction. -/
@[simp, grind =] theorem bpMat_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMat (M - N) = bpMat M - bpMat N := map_sub bpMatHom M N
/-- `bpMat` preserves multiplication. -/
@[simp, grind =] theorem bpMat_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMat (M * N) = bpMat M * bpMat N := map_mul bpMatHom M N
/-- `bpMat` preserves complex scalar multiplication. -/
@[simp, grind =] theorem bpMat_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bpMat (c • M) = c • bpMat M := by
  rw [bpMat_def, bpMat_def, MonoidAlgebra.smul_single]
/-- Formal bosonic annihilation generator $a$ in `BosonPoly`. -/
noncomputable def bpAnnihil : BosonPoly :=
  MonoidAlgebra.single (FreeMonoid.of false) 1
/-- Definitional unfolding of `bpAnnihil`. -/
theorem bpAnnihil_def : bpAnnihil = MonoidAlgebra.single (FreeMonoid.of false) 1 := by rfl
/-- Formal bosonic creation generator $a^\dagger$ in `BosonPoly`. -/
noncomputable def bpCreate : BosonPoly :=
  MonoidAlgebra.single (FreeMonoid.of true) 1
/-- Definitional unfolding of `bpCreate`. -/
theorem bpCreate_def : bpCreate = MonoidAlgebra.single (FreeMonoid.of true) 1 := by rfl
/-- Formal bosonic number polynomial $a^\dagger a$ in `BosonPoly`. -/
noncomputable def bpNumber : BosonPoly :=
  bpCreate * bpAnnihil
/-- Definitional unfolding of `bpNumber`. -/
theorem bpNumber_def : bpNumber = bpCreate * bpAnnihil := by rfl
/-- Every matrix coefficient `bpMat M` commutes with any word monomial `single w 1`. -/
theorem commute_bpMat_single_one (M : Matrix (Fin 2) (Fin 2) ℂ) (w : FreeMonoid Bool) :
    Commute (bpMat M) (MonoidAlgebra.single w 1) := by
  rw [Commute, SemiconjBy, bpMat_def, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, mul_one, mul_one, one_mul]
/-- Every matrix polynomial `bpMat M` commutes with `bpAnnihil`. -/
theorem commute_bpMat_bpAnnihil (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (bpMat M) bpAnnihil :=
  commute_bpMat_single_one M (FreeMonoid.of false)
/-- Every matrix polynomial `bpMat M` commutes with `bpCreate`. -/
theorem commute_bpMat_bpCreate (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (bpMat M) bpCreate :=
  commute_bpMat_single_one M (FreeMonoid.of true)
/-- Word degree of a boson polynomial `P : BosonPoly`, defined as the maximum word length over
its nonzero coefficient support. -/
def bosonPolyDeg (P : BosonPoly) : ℕ :=
  P.coeff.support.sup fun w ↦ w.toList.length
/-- Definitional unfolding of `bosonPolyDeg`. -/
theorem bosonPolyDeg_def (P : BosonPoly) :
    bosonPolyDeg P = P.coeff.support.sup fun w ↦ w.toList.length := by rfl
/-- Degree of `0` is `0`. -/
@[simp, grind =] theorem bosonPolyDeg_zero : bosonPolyDeg 0 = 0 := by
  simp [bosonPolyDeg_def]
/-- Degree of `MonoidAlgebra.single w M` is at most `w.toList.length`. -/
theorem bosonPolyDeg_single_le (w : FreeMonoid Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bosonPolyDeg (MonoidAlgebra.single w M) ≤ w.toList.length := by
  rw [bosonPolyDeg_def, MonoidAlgebra.coeff_single]
  refine Finset.sup_le fun u hu ↦ ?_
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
/-- Degree of `MonoidAlgebra.single w M` equals `w.toList.length` when `M ≠ 0`. -/
@[simp] theorem bosonPolyDeg_single_of_ne_zero (w : FreeMonoid Bool)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    bosonPolyDeg (MonoidAlgebra.single w M) = w.toList.length := by
  rw [bosonPolyDeg_def, MonoidAlgebra.coeff_single, Finsupp.support_single w hM,
    Finset.sup_singleton]
/-- Degree of any constant matrix polynomial `bpMat M` is `0`. -/
@[simp, grind =] theorem bosonPolyDeg_bpMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bosonPolyDeg (bpMat M) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [bpMat_def]
  simpa [FreeMonoid.toList_one] using bosonPolyDeg_single_le 1 M
/-- Degree of `1` is `0`. -/
@[simp, grind =] theorem bosonPolyDeg_one : bosonPolyDeg 1 = 0 := by
  rw [← bpMat_one, bosonPolyDeg_bpMat]
/-- Upper bound `bosonPolyDeg (bpMat M) ≤ 0`. -/
theorem bosonPolyDeg_bpMat_le (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bosonPolyDeg (bpMat M) ≤ 0 := by
  simp
/-- Degree of `bpAnnihil` is `1`. -/
@[simp, grind =] theorem bosonPolyDeg_bpAnnihil : bosonPolyDeg bpAnnihil = 1 := by
  rw [bpAnnihil_def, bosonPolyDeg_single_of_ne_zero _ one_ne_zero, FreeMonoid.toList_of,
    List.length_singleton]
/-- Degree of `bpCreate` is `1`. -/
@[simp, grind =] theorem bosonPolyDeg_bpCreate : bosonPolyDeg bpCreate = 1 := by
  rw [bpCreate_def, bosonPolyDeg_single_of_ne_zero _ one_ne_zero, FreeMonoid.toList_of,
    List.length_singleton]
/-- Degree of `bpNumber` is `2`. -/
@[simp, grind =] theorem bosonPolyDeg_bpNumber : bosonPolyDeg bpNumber = 2 := by
  rw [bpNumber_def, bpCreate_def, bpAnnihil_def, MonoidAlgebra.single_mul_single, one_mul,
    bosonPolyDeg_single_of_ne_zero _ one_ne_zero]
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]
/-- Degree of a sum is at most the maximum of the degrees. -/
theorem bosonPolyDeg_add_le (P Q : BosonPoly) :
    bosonPolyDeg (P + Q) ≤ max (bosonPolyDeg P) (bosonPolyDeg Q) := by
  classical
  rw [bosonPolyDeg_def, bosonPolyDeg_def, bosonPolyDeg_def, MonoidAlgebra.coeff_add]
  exact le_trans (Finset.sup_mono Finsupp.support_add) (by rw [Finset.sup_union])
/-- Negation preserves `bosonPolyDeg`. -/
@[simp, grind =] theorem bosonPolyDeg_neg (P : BosonPoly) :
    bosonPolyDeg (-P) = bosonPolyDeg P := by
  simp [bosonPolyDeg_def]
/-- Degree of a difference is at most the maximum of the degrees. -/
theorem bosonPolyDeg_sub_le (P Q : BosonPoly) :
    bosonPolyDeg (P - Q) ≤ max (bosonPolyDeg P) (bosonPolyDeg Q) := by
  rw [sub_eq_add_neg, ← bosonPolyDeg_neg Q]
  exact bosonPolyDeg_add_le P (-Q)
/-- Degree of a product is at most the sum of the degrees. -/
theorem bosonPolyDeg_mul_le (P Q : BosonPoly) :
    bosonPolyDeg (P * Q) ≤ bosonPolyDeg P + bosonPolyDeg Q := by
  classical
  rw [bosonPolyDeg_def, bosonPolyDeg_def, bosonPolyDeg_def]
  refine Finset.sup_le fun w hw ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset P Q hw)
  rw [FreeMonoid.toList_mul, List.length_append]
  exact add_le_add (Finset.le_sup (f := fun x : FreeMonoid Bool ↦ x.toList.length) hu)
    (Finset.le_sup (f := fun x : FreeMonoid Bool ↦ x.toList.length) hv)
/-- Scalar multiplication does not increase `bosonPolyDeg`. -/
theorem bosonPolyDeg_smul_le (c : ℂ) (P : BosonPoly) :
    bosonPolyDeg (c • P) ≤ bosonPolyDeg P := by
  rw [bosonPolyDeg_def, bosonPolyDeg_def]
  exact Finset.sup_mono (by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw ⊢
    intro h0
    apply hw
    simp [h0])

/-! ### Formal star involution on `BosonPoly` -/
/-- Word-level star involution reversing a word in `FreeMonoid Bool` and flipping `Bool.not`. -/
def bosonWordStar (w : FreeMonoid Bool) : FreeMonoid Bool :=
  FreeMonoid.ofList (w.toList.reverse.map Bool.not)
/-- Definitional unfolding of `bosonWordStar`. -/
theorem bosonWordStar_def (w : FreeMonoid Bool) :
    bosonWordStar w = FreeMonoid.ofList (w.toList.reverse.map Bool.not) := by rfl
/-- `bosonWordStar` fixes the empty word `1`. -/
@[simp, grind =] theorem bosonWordStar_one : bosonWordStar 1 = 1 := by
  rw [bosonWordStar_def, FreeMonoid.toList_one, List.reverse_nil, List.map_nil,
    FreeMonoid.ofList_nil]
/-- `bosonWordStar` flips a single letter `FreeMonoid.of b` to `FreeMonoid.of (!b)`. -/
@[simp, grind =] theorem bosonWordStar_of (b : Bool) :
    bosonWordStar (FreeMonoid.of b) = FreeMonoid.of (!b) := by
  rw [bosonWordStar_def, FreeMonoid.toList_of, List.reverse_singleton, List.map_singleton,
    FreeMonoid.ofList_singleton]
/-- `bosonWordStar` reverses multiplication order. -/
@[simp, grind =] theorem bosonWordStar_mul (u v : FreeMonoid Bool) :
    bosonWordStar (u * v) = bosonWordStar v * bosonWordStar u := by
  rw [bosonWordStar_def, FreeMonoid.toList_mul, List.reverse_append, List.map_append,
    FreeMonoid.ofList_append, ← bosonWordStar_def, ← bosonWordStar_def]
/-- `bosonWordStar` is an involution on `FreeMonoid Bool`. -/
@[simp, grind =] theorem bosonWordStar_bosonWordStar (w : FreeMonoid Bool) :
    bosonWordStar (bosonWordStar w) = w := by
  rw [bosonWordStar_def, bosonWordStar_def, FreeMonoid.toList_ofList, ← List.map_reverse,
    List.reverse_reverse, List.map_map]
  have hnot : Bool.not ∘ Bool.not = id := by ext b; cases b <;> rfl
  rw [hnot, List.map_id, FreeMonoid.ofList_toList]
/-- `Function.Involutive` statement for `bosonWordStar`. -/
theorem bosonWordStar_involutive : Function.Involutive bosonWordStar :=
  bosonWordStar_bosonWordStar
/-- `bosonWordStar` preserves word length. -/
@[simp, grind =] theorem length_bosonWordStar (w : FreeMonoid Bool) :
    (bosonWordStar w).toList.length = w.toList.length := by
  rw [bosonWordStar_def, FreeMonoid.toList_ofList, List.length_map, List.length_reverse]

private noncomputable def bpStarMatHom : Matrix (Fin 2) (Fin 2) ℂ →+* BosonPolyᵐᵒᵖ where
  toFun M := MulOpposite.op (bpMat M.conjTranspose)
  map_one' := by simp
  map_mul' M N := by rw [Matrix.conjTranspose_mul, bpMat_mul, MulOpposite.op_mul]
  map_zero' := by simp
  map_add' M N := by rw [Matrix.conjTranspose_add, bpMat_add, MulOpposite.op_add]

private noncomputable def bpStarWordHom : FreeMonoid Bool →* BosonPolyᵐᵒᵖ where
  toFun w := MulOpposite.op (MonoidAlgebra.of _ _ (bosonWordStar w))
  map_one' := by simp [MonoidAlgebra.of_apply, ← bpMat_def]
  map_mul' u v := by rw [bosonWordStar_mul, map_mul, MulOpposite.op_mul]

private lemma commute_bpStarMatHom_bpStarWordHom (M : Matrix (Fin 2) (Fin 2) ℂ)
    (w : FreeMonoid Bool) :
    Commute (bpStarMatHom M) (bpStarWordHom w) := by
  simpa [bpStarMatHom, bpStarWordHom, Commute, SemiconjBy, ← MulOpposite.op_mul,
    MonoidAlgebra.of_apply] using
    congrArg MulOpposite.op (commute_bpMat_single_one M.conjTranspose (bosonWordStar w)).symm
/-- Opposite-ring homomorphism underlying `bosonPolyStar`. -/
noncomputable def bosonPolyStarOpHom : BosonPoly →+* BosonPolyᵐᵒᵖ :=
  MonoidAlgebra.liftNCRingHom bpStarMatHom bpStarWordHom commute_bpStarMatHom_bpStarWordHom
/-- Formal adjoint involution on `BosonPoly`, sending `single w M` to
`single (bosonWordStar w) M.conjTranspose`. -/
noncomputable def bosonPolyStar (P : BosonPoly) : BosonPoly :=
  MulOpposite.unop (bosonPolyStarOpHom P)
/-- Definitional unfolding of `bosonPolyStar`. -/
theorem bosonPolyStar_def (P : BosonPoly) :
    bosonPolyStar P = MulOpposite.unop (bosonPolyStarOpHom P) := by rfl
/-- Action of `bosonPolyStar` on a monomial `MonoidAlgebra.single w M`. -/
@[simp, grind =] theorem bosonPolyStar_single (w : FreeMonoid Bool)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bosonPolyStar (MonoidAlgebra.single w M) =
      MonoidAlgebra.single (bosonWordStar w) M.conjTranspose := by
  change MulOpposite.unop (MonoidAlgebra.liftNCRingHom bpStarMatHom bpStarWordHom
    commute_bpStarMatHom_bpStarWordHom (MonoidAlgebra.single w M)) = _
  rw [MonoidAlgebra.liftNCRingHom_single]
  dsimp [bpStarMatHom, bpStarWordHom]
  rw [MonoidAlgebra.of_apply, bpMat_def, MonoidAlgebra.single_mul_single, mul_one, one_mul]
/-- `bosonPolyStar` sends `0` to `0`. -/
@[simp, grind =] theorem bosonPolyStar_zero : bosonPolyStar 0 = 0 := by simp [bosonPolyStar_def]
/-- `bosonPolyStar` sends `1` to `1`. -/
@[simp, grind =] theorem bosonPolyStar_one : bosonPolyStar 1 = 1 := by simp [bosonPolyStar_def]
/-- `bosonPolyStar` preserves addition. -/
@[simp, grind =] theorem bosonPolyStar_add (P Q : BosonPoly) :
    bosonPolyStar (P + Q) = bosonPolyStar P + bosonPolyStar Q := by simp [bosonPolyStar_def]
/-- `bosonPolyStar` preserves negation. -/
@[simp, grind =] theorem bosonPolyStar_neg (P : BosonPoly) :
    bosonPolyStar (-P) = -bosonPolyStar P := by simp [bosonPolyStar_def]
/-- `bosonPolyStar` preserves subtraction. -/
@[simp, grind =] theorem bosonPolyStar_sub (P Q : BosonPoly) :
    bosonPolyStar (P - Q) = bosonPolyStar P - bosonPolyStar Q := by simp [bosonPolyStar_def]
/-- `bosonPolyStar` reverses multiplication order: `(P * Q)* = Q* * P*`. -/
@[simp, grind =] theorem bosonPolyStar_mul (P Q : BosonPoly) :
    bosonPolyStar (P * Q) = bosonPolyStar Q * bosonPolyStar P := by simp [bosonPolyStar_def]
/-- `bosonPolyStar` is conjugate-linear with respect to `ℂ`-scalar multiplication. -/
@[simp, grind =] theorem bosonPolyStar_smul (c : ℂ) (P : BosonPoly) :
    bosonPolyStar (c • P) = star c • bosonPolyStar P := by
  have hc : ∀ (z : ℂ) (Q : BosonPoly), z • Q = bpMat (z • 1) * Q := by
    intro z Q
    rw [bpMat_smul, bpMat_one, smul_mul_assoc, one_mul]
  rw [hc c P, bosonPolyStar_mul, bpMat_def, bosonPolyStar_single, bosonWordStar_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← bpMat_def, bpMat_smul, bpMat_one,
    mul_smul_comm, mul_one]
/-- `bosonPolyStar` is `ℝ`-linear. -/
@[simp, grind =] theorem bosonPolyStar_real_smul (r : ℝ) (P : BosonPoly) :
    bosonPolyStar (r • P) = r • bosonPolyStar P := by
  have hr : (r • P : BosonPoly) = (r : ℂ) • P := rfl
  rw [hr, bosonPolyStar_smul, RCLike.star_def, Complex.conj_ofReal]
  rfl
/-- Coefficient of `bosonPolyStar P` at word `w` is `(P.coeff (bosonWordStar w)).conjTranspose`. -/
@[simp, grind =] theorem coeff_bosonPolyStar (P : BosonPoly) (w : FreeMonoid Bool) :
    (bosonPolyStar P).coeff w = (P.coeff (bosonWordStar w)).conjTranspose := by
  rcases P with ⟨f⟩
  change (bosonPolyStar (MonoidAlgebra.ofCoeff f)).coeff w = (f (bosonWordStar w)).conjTranspose
  induction f using Finsupp.induction with
  | zero => simp [MonoidAlgebra.ofCoeff_zero]
  | single_add u M g hu hM hg =>
    rw [MonoidAlgebra.ofCoeff_add, MonoidAlgebra.ofCoeff_single, bosonPolyStar_add,
      bosonPolyStar_single, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
    simp only [Finsupp.add_apply, Matrix.conjTranspose_add, hg]
    by_cases hwu : bosonWordStar u = w
    · subst hwu
      simp
    · have huw : u ≠ bosonWordStar w := fun h ↦ hwu (by rw [h, bosonWordStar_bosonWordStar])
      simp [hwu, huw]
/-- `bosonPolyStar` is an involution on `BosonPoly`. -/
@[simp, grind =] theorem bosonPolyStar_bosonPolyStar (P : BosonPoly) :
    bosonPolyStar (bosonPolyStar P) = P := by
  apply MonoidAlgebra.coeff_injective
  ext w i j
  simp
/-- `Function.Involutive` statement for `bosonPolyStar`. -/
theorem bosonPolyStar_involutive : Function.Involutive bosonPolyStar :=
  bosonPolyStar_bosonPolyStar
/-- `bosonPolyStar` maps `bpAnnihil` to `bpCreate`. -/
@[simp, grind =] theorem bosonPolyStar_bpAnnihil : bosonPolyStar bpAnnihil = bpCreate := by
  simp [bpAnnihil_def, bpCreate_def]
/-- `bosonPolyStar` maps `bpCreate` to `bpAnnihil`. -/
@[simp, grind =] theorem bosonPolyStar_bpCreate : bosonPolyStar bpCreate = bpAnnihil := by
  simp [bpAnnihil_def, bpCreate_def]
/-- `bosonPolyStar` fixes `bpNumber`. -/
@[simp, grind =] theorem bosonPolyStar_bpNumber : bosonPolyStar bpNumber = bpNumber := by
  simp [bpNumber_def]
/-- `bosonPolyStar` maps `bpMat M` to `bpMat M.conjTranspose`. -/
@[simp, grind =] theorem bosonPolyStar_bpMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bosonPolyStar (bpMat M) = bpMat M.conjTranspose := by
  simp [bpMat_def]
/-- `bosonPolyStar` preserves `bosonPolyDeg`. -/
@[simp, grind =] theorem bosonPolyDeg_bosonPolyStar (P : BosonPoly) :
    bosonPolyDeg (bosonPolyStar P) = bosonPolyDeg P := by
  have hle : ∀ Q : BosonPoly, bosonPolyDeg (bosonPolyStar Q) ≤ bosonPolyDeg Q := by
    intro Q
    rw [bosonPolyDeg_def, bosonPolyDeg_def]
    refine Finset.sup_le fun w hw ↦ ?_
    rw [Finsupp.mem_support_iff, coeff_bosonPolyStar] at hw
    have hw' : bosonWordStar w ∈ Q.coeff.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hw (by simp [h0])
    have hsup := Finset.le_sup (f := fun x : FreeMonoid Bool ↦ x.toList.length) hw'
    rwa [length_bosonWordStar] at hsup
  exact le_antisymm (hle P) (by simpa using hle (bosonPolyStar P))

/-! ### Operator representation of `BosonPoly` on $X_\infty$ and banded support bound -/

section EvalBosonPoly

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
/-- Monoid homomorphism evaluating words in `FreeMonoid Bool` on $X_\infty$ by sending `false` to
`annihilOp ket` and `true` to `createOp ket`. -/
noncomputable def evalBosonWord (ket : HilbertBasis ℕ ℂ F) :
    FreeMonoid Bool →* Module.End ℂ ↥(finiteKetSubmodule ket) :=
  FreeMonoid.lift fun b ↦ cond b (createOp ket) (annihilOp ket)
/-- Definitional unfolding of `evalBosonWord`. -/
theorem evalBosonWord_def (ket : HilbertBasis ℕ ℂ F) :
    evalBosonWord ket = FreeMonoid.lift fun b ↦ cond b (createOp ket) (annihilOp ket) := by rfl
/-- Evaluation of `evalBosonWord` at `FreeMonoid.of false` is `annihilOp ket`. -/
@[simp, grind =] theorem evalBosonWord_of_false (ket : HilbertBasis ℕ ℂ F) :
    evalBosonWord ket (FreeMonoid.of false) = annihilOp ket := by
  rw [evalBosonWord_def, FreeMonoid.lift_eval_of]
  rfl
/-- Evaluation of `evalBosonWord` at `FreeMonoid.of true` is `createOp ket`. -/
@[simp, grind =] theorem evalBosonWord_of_true (ket : HilbertBasis ℕ ℂ F) :
    evalBosonWord ket (FreeMonoid.of true) = createOp ket := by
  rw [evalBosonWord_def, FreeMonoid.lift_eval_of]
  rfl
/-- Every lifted spin matrix commutes with `evalBosonWord ket w` on $X_\infty$. -/
theorem commute_spinMatOp_evalBosonWord (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (w : FreeMonoid Bool) :
    Commute (spinMatOp ket M) (evalBosonWord ket w) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [map_one]
    exact Commute.one_right _
  | of_mul b u hu =>
    rw [map_mul]
    refine Commute.mul_right ?_ hu
    cases b
    · simpa using commute_spinMatOp_annihilOp ket M
    · simpa using commute_spinMatOp_createOp ket M
/-- Commutation of `spinMatOpHom ket M` and `evalBosonWord ket w`. -/
theorem commute_spinMatOpHom_evalBosonWord (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (w : FreeMonoid Bool) :
    Commute (spinMatOpHom ket M) (evalBosonWord ket w) := by
  rw [spinMatOpHom_apply]
  exact commute_spinMatOp_evalBosonWord ket M w
/-- Ring homomorphism evaluating boson polynomials `P : BosonPoly` as operators on $X_\infty$. -/
noncomputable def evalBosonPoly (ket : HilbertBasis ℕ ℂ F) :
    BosonPoly →+* Module.End ℂ ↥(finiteKetSubmodule ket) :=
  MonoidAlgebra.liftNCRingHom (spinMatOpHom ket) (evalBosonWord ket)
    (commute_spinMatOpHom_evalBosonWord ket)
/-- Definitional unfolding of `evalBosonPoly`. -/
theorem evalBosonPoly_def (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket = MonoidAlgebra.liftNCRingHom (spinMatOpHom ket) (evalBosonWord ket)
      (commute_spinMatOpHom_evalBosonWord ket) := by rfl
/-- Evaluation of `evalBosonPoly` on `MonoidAlgebra.single w M`. -/
@[simp, grind =] theorem evalBosonPoly_single (ket : HilbertBasis ℕ ℂ F) (w : FreeMonoid Bool)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    evalBosonPoly ket (MonoidAlgebra.single w M) = spinMatOp ket M * evalBosonWord ket w := by
  rw [evalBosonPoly_def, MonoidAlgebra.liftNCRingHom_single, spinMatOpHom_apply]
/-- `evalBosonPoly` preserves complex scalar multiplication. -/
@[simp, grind =] theorem evalBosonPoly_smul (ket : HilbertBasis ℕ ℂ F) (c : ℂ) (P : BosonPoly) :
    evalBosonPoly ket (c • P) = c • evalBosonPoly ket P := by
  have hc : c • P = bpMat (c • 1) * P := by
    rw [bpMat_smul, bpMat_one, smul_mul_assoc, one_mul]
  rw [hc, map_mul, bpMat_def, evalBosonPoly_single, map_one, mul_one, spinMatOp_smul,
    spinMatOp_one, smul_mul_assoc, one_mul]
/-- `evalBosonPoly` preserves real scalar multiplication. -/
@[simp, grind =] theorem evalBosonPoly_real_smul (ket : HilbertBasis ℕ ℂ F) (r : ℝ)
    (P : BosonPoly) :
    evalBosonPoly ket (r • P) = r • evalBosonPoly ket P := by
  have hr : (r • P : BosonPoly) = (r : ℂ) • P := rfl
  rw [hr, evalBosonPoly_smul]
  rfl
/-- Evaluation of `evalBosonPoly` on `bpMat M` is `spinMatOp ket M`. -/
@[simp, grind =] theorem evalBosonPoly_bpMat (ket : HilbertBasis ℕ ℂ F)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    evalBosonPoly ket (bpMat M) = spinMatOp ket M := by simp [bpMat_def]
/-- Evaluation of `evalBosonPoly` on `bpAnnihil` is `annihilOp ket`. -/
@[simp, grind =] theorem evalBosonPoly_bpAnnihil (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket bpAnnihil = annihilOp ket := by simp [bpAnnihil_def]
/-- Evaluation of `evalBosonPoly` on `bpCreate` is `createOp ket`. -/
@[simp, grind =] theorem evalBosonPoly_bpCreate (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket bpCreate = createOp ket := by simp [bpCreate_def]
/-- Evaluation of `evalBosonPoly` on `bpNumber` is `numberOp ket`. -/
@[simp, grind =] theorem evalBosonPoly_bpNumber (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket bpNumber = numberOp ket := by
  rw [bpNumber_def, map_mul, evalBosonPoly_bpCreate, evalBosonPoly_bpAnnihil, numberOp_def]

private lemma inner_evalBosonWord_eq_star (ket : HilbertBasis ℕ ℂ F) (w : FreeMonoid Bool) :
    ∀ u v : finiteKetSubmodule ket,
      ⟪(evalBosonWord ket w u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
        ⟪(u : JCStateSpace F), (evalBosonWord ket (bosonWordStar w) v : JCStateSpace F)⟫_ℂ := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    intro u v
    simp
  | of_mul b w' hw' =>
    intro u v
    rw [map_mul, mul_apply_eq_comp, bosonWordStar_mul, map_mul, mul_apply_eq_comp]
    cases b
    · rw [evalBosonWord_of_false, inner_annihilOp_eq_createOp, hw', bosonWordStar_of,
        Bool.not_false, evalBosonWord_of_true]
    · rw [evalBosonWord_of_true, inner_createOp_eq_annihilOp, hw', bosonWordStar_of,
        Bool.not_true, evalBosonWord_of_false]

private lemma inner_evalBosonPoly_single_eq_star (ket : HilbertBasis ℕ ℂ F)
    (w : FreeMonoid Bool) (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : finiteKetSubmodule ket) :
    ⟪(evalBosonPoly ket (MonoidAlgebra.single w M) u : JCStateSpace F),
      (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F),
        (evalBosonPoly ket (bosonPolyStar (MonoidAlgebra.single w M)) v : JCStateSpace F)⟫_ℂ := by
  have hcomm : spinMatOp ket M.conjTranspose * evalBosonWord ket (bosonWordStar w) =
      evalBosonWord ket (bosonWordStar w) * spinMatOp ket M.conjTranspose :=
    commute_spinMatOp_evalBosonWord ket M.conjTranspose (bosonWordStar w)
  rw [bosonPolyStar_single, evalBosonPoly_single, evalBosonPoly_single, hcomm,
    mul_apply_eq_comp, mul_apply_eq_comp, inner_spinMatOp_eq_conjTranspose,
    inner_evalBosonWord_eq_star]
/-- Formal adjointness of `evalBosonPoly` on $X_\infty$:
$\langle P(a, a^\dagger) u, v \rangle = \langle u, P^*(a, a^\dagger) v \rangle$. -/
theorem inner_evalBosonPoly_eq_star (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly)
    (u v : finiteKetSubmodule ket) :
    ⟪(evalBosonPoly ket P u : JCStateSpace F), (v : JCStateSpace F)⟫_ℂ =
      ⟪(u : JCStateSpace F), (evalBosonPoly ket (bosonPolyStar P) v : JCStateSpace F)⟫_ℂ := by
  have hP : P = P.coeff.sum MonoidAlgebra.single := by
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_finsuppSum]
    simp [MonoidAlgebra.coeff_single]
  rw [hP, Finsupp.sum, map_sum, LinearMap.sum_apply, Submodule.coe_sum, sum_inner,
    show bosonPolyStar (∑ w ∈ P.coeff.support, MonoidAlgebra.single w (P.coeff w)) =
      ∑ w ∈ P.coeff.support, bosonPolyStar (MonoidAlgebra.single w (P.coeff w)) from by
        induction P.coeff.support using Finset.cons_induction with
        | empty => simp
        | cons a s ha hs => rw [Finset.sum_cons, Finset.sum_cons, bosonPolyStar_add, hs],
    map_sum, LinearMap.sum_apply, Submodule.coe_sum, inner_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact inner_evalBosonPoly_single_eq_star ket w (P.coeff w) u v

private lemma inner_basisKet_evalBosonWord_eq_zero_of_dist_gt (ket : HilbertBasis ℕ ℂ F)
    (w : FreeMonoid Bool) :
    ∀ {k n : ℕ} (s r : SpinSign),
      w.toList.length < Int.natAbs ((k : ℤ) - (n : ℤ)) →
        ⟪basisKet ket k r, (evalBosonWord ket w (basisKetMem ket n s) : JCStateSpace F)⟫_ℂ = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    intro k n s r hdist
    rw [FreeMonoid.toList_one, List.length_nil] at hdist
    have hkn : k ≠ n := by omega
    simp [hkn]
  | of_mul b w' hw' =>
    intro k n s r hdist
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hdist
    rw [map_mul, mul_apply_eq_comp, ← coe_basisKetMem ket k r]
    cases b
    · rw [evalBosonWord_of_false, ← inner_createOp_eq_annihilOp, createOp_basisKetMem,
        Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_left]
      have hdist' : w'.toList.length < Int.natAbs (((k + 1 : ℕ) : ℤ) - (n : ℤ)) := by omega
      rw [hw' s r hdist', mul_zero]
    · rw [evalBosonWord_of_true, ← inner_annihilOp_eq_createOp]
      cases k with
      | zero => simp
      | succ k' =>
        rw [annihilOp_basisKetMem_succ, Submodule.coe_smul_of_tower, coe_basisKetMem,
          inner_smul_left]
        have hdist' : w'.toList.length < Int.natAbs ((k' : ℤ) - (n : ℤ)) := by omega
        rw [hw' s r hdist', mul_zero]
/-- Banded matrix-entry support bound: $\langle k, r \mid P(a, a^\dagger) \mid n, s \rangle = 0$
whenever $\deg P < |k - n|$. -/
theorem inner_basisKet_evalBosonPoly_eq_zero_of_dist_gt (ket : HilbertBasis ℕ ℂ F)
    (P : BosonPoly) {k n : ℕ} (s r : SpinSign)
    (hdist : bosonPolyDeg P < Int.natAbs ((k : ℤ) - (n : ℤ))) :
    ⟪basisKet ket k r, (evalBosonPoly ket P (basisKetMem ket n s) : JCStateSpace F)⟫_ℂ = 0 := by
  have hP : P = P.coeff.sum MonoidAlgebra.single := by
    apply MonoidAlgebra.coeff_injective
    rw [MonoidAlgebra.coeff_finsuppSum]
    simp [MonoidAlgebra.coeff_single]
  rw [hP, Finsupp.sum, map_sum, LinearMap.sum_apply, Submodule.coe_sum, inner_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw_len : w.toList.length < Int.natAbs ((k : ℤ) - (n : ℤ)) := by
    rw [bosonPolyDeg_def] at hdist
    exact lt_of_le_of_lt
      (Finset.le_sup (f := fun x : FreeMonoid Bool ↦ x.toList.length) hw) hdist
  have hspin :
      ⟪basisKet ket k r,
        (spinMatOp ket (P.coeff w) (evalBosonWord ket w (basisKetMem ket n s)) :
          JCStateSpace F)⟫_ℂ =
        ⟪(spinMatOp ket (P.coeff w).conjTranspose (basisKetMem ket k r) : JCStateSpace F),
          (evalBosonWord ket w (basisKetMem ket n s) : JCStateSpace F)⟫_ℂ := by
    simpa [inner_conj_symm] using congrArg (starRingEnd ℂ)
      (inner_spinMatOp_eq_conjTranspose ket (P.coeff w)
        (evalBosonWord ket w (basisKetMem ket n s)) (basisKetMem ket k r))
  rw [evalBosonPoly_single, mul_apply_eq_comp, hspin, spinMatOp_basisKetMem, Submodule.coe_sum,
    sum_inner]
  refine Finset.sum_eq_zero fun r' _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_left,
    inner_basisKet_evalBosonWord_eq_zero_of_dist_gt ket w s r' hw_len, mul_zero]

end EvalBosonPoly

end Papers.arxiv_2603_17553
