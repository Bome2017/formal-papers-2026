module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Aksamit, Małgorzata M. O'Reilly,
   Zbigniew Palmowski, "Sensitivity analysis of Stochastic Fluid Models: Stationary and
   transient quantities with applications", arXiv:2605.21209, https://arxiv.org/abs/2605.21209.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2605_21209.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Sensitivity Analysis of Stochastic Fluid Models: Key Matrix Derivatives (Theorems 1 and 2)

Block-Kronecker Sylvester unique-solvability bridges (`K * X + X * (I ⊗ D) = -RHS`) via
coordinate slicing and characteristic-polynomial coprimality / spectral disjointness, the
Riccati matrix differential equation and unique Sylvester characterization for `∂_θ Ψ(s; θ)`
(Theorem 1), sign-reversal duality and the Sylvester characterization for
`∂_θ Ξ(s; θ)` (Theorem 2), real `s = 0` specializations, and a concrete
non-vacuous two-phase on--off SFM instantiation verifying joint satisfiability of all hypotheses.

## Main declarations

* Block-Kronecker Sylvester bridges: `paramColSlice`, `ofParamColSlices`,
  `paramColSliceLinearEquiv`, `sylvester_one_kronecker_eq_iff_slice`,
  `existsUnique_sylvester_one_kronecker_of_isCoprime_charpoly`,
  `isCoprime_charpoly_iff_disjoint_spectrum_complex`,
  `existsUnique_sylvester_one_kronecker_of_disjoint_spectrum`.
* Riccati derivative and Theorem 1: `riccatiSylvesterRHS`,
  `psiSylvesterRHS`, `riccati_paramDeriv_sylvester`, `psiDer_sylvester_unique`,
  `psiDer_sylvester_unique_of_disjoint_spectrum`, `psiDer_sylvester_unique_of_isMarkovGenerator`.
* Dual Riccati derivative and Theorem 2: `xiSylvesterRHS`,
  `psiSylvesterRHS_sfmDualGen`, `dualRiccati_paramDeriv_sylvester`, `xiDer_sylvester_unique`,
  `xiDer_sylvester_unique_of_disjoint_spectrum`, `xiDer_sylvester_unique_of_isMarkovGenerator`.
* Real (`s = 0` / `σ : ℝ`) Sylvester identities: `psiSylvesterRHSReal`, `xiSylvesterRHSReal`,
  `riccatiReal_paramDeriv_sylvester`, `psiDerReal_sylvester_unique`.
* Concrete non-vacuous two-phase SFM witness: `twoPhasePsiFun`, `twoPhaseXiFun`,
  `twoPhase_keyMatrices_witness`.

## Source correspondence

`sens_sfms_2024_v32.tex` (`arXiv:2605.21209`), Section 2.2:
* `L429-472`: Theorem 1 for `∂_θ Ψ(s; θ)`.
* `L474-608`: proof of Theorem 1 by differentiating `(eq:PsiRic)` (`L475-488`).
* `L611-655`: sign-reversal symmetry and Theorem 2 for `∂_θ Ξ(s; θ)`.

## Formalization Notes

None in Section 2.2 Theorem 1 and Theorem 2;
explicit regularity (`IsParamDiffAt`) and spectral separation (`IsCoprime K.charpoly
(-D).charpoly` / `Disjoint (spectrum ℂ K) (spectrum ℂ (-D))`) hypotheses are stated directly.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Topology
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2605_21209

/-! ### 1. Block-Kronecker Sylvester Equation Bridges -/

section BlockKroneckerSylvester

variable {ι m n R : Type*}

/-- Extract the `k`-th `m × n` coordinate slice from a block-concatenated matrix
`X : Matrix m (ι × n) R`. -/
def paramColSlice (X : Matrix m (ι × n) R) (k : ι) : Matrix m n R :=
  fun i j ↦ X i (k, j)

/-- Reassemble a family of `m × n` coordinate slices `X_k` into `Matrix m (ι × n) R`. -/
def ofParamColSlices (f : ι → Matrix m n R) : Matrix m (ι × n) R :=
  fun i kj ↦ f kj.1 i kj.2

@[simp] theorem paramColSlice_apply (X : Matrix m (ι × n) R) (k : ι) (i : m) (j : n) :
    paramColSlice X k i j = X i (k, j) := by unfold paramColSlice; rfl

@[simp] theorem ofParamColSlices_apply (f : ι → Matrix m n R) (i : m) (kj : ι × n) :
    ofParamColSlices f i kj = f kj.1 i kj.2 := by unfold ofParamColSlices; rfl

@[simp] theorem paramColSlice_ofParamColSlices (f : ι → Matrix m n R) (k : ι) :
    paramColSlice (ofParamColSlices f) k = f k := by
  ext i j; simp

@[simp] theorem ofParamColSlices_paramColSlice (X : Matrix m (ι × n) R) :
    ofParamColSlices (paramColSlice X) = X := by
  ext i ⟨k, j⟩; simp

@[simp] theorem paramColSlice_paramDeriv {𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι]
    (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) (k : ι) :
    paramColSlice (paramDeriv A θ) k = coordMatrixDeriv A θ k := by
  ext i j; simp [paramDeriv_apply]

/-- Bundled `R`-linear equivalence between block-concatenated matrices `Matrix m (ι × n) R` and
families of coordinate slices `ι → Matrix m n R`. -/
def paramColSliceLinearEquiv (ι m n R : Type*) [Semiring R] :
    Matrix m (ι × n) R ≃ₗ[R] (ι → Matrix m n R) where
  toFun := paramColSlice
  invFun := ofParamColSlices
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem paramColSliceLinearEquiv_apply [Semiring R] (X : Matrix m (ι × n) R) (k : ι) :
    paramColSliceLinearEquiv ι m n R X k = paramColSlice X k := by
  unfold paramColSliceLinearEquiv; rfl

@[simp] theorem paramColSliceLinearEquiv_symm_apply [Semiring R] (f : ι → Matrix m n R) :
    (paramColSliceLinearEquiv ι m n R).symm f = ofParamColSlices f := by
  unfold paramColSliceLinearEquiv; rfl

@[simp] theorem paramColSlice_add [Add R] (X Y : Matrix m (ι × n) R) (k : ι) :
    paramColSlice (X + Y) k = paramColSlice X k + paramColSlice Y k := by
  ext i j; simp

@[simp] theorem paramColSlice_mul_left [Fintype m] [Mul R] [AddCommMonoid R]
    (A : Matrix m m R) (X : Matrix m (ι × n) R) (k : ι) :
    paramColSlice (A * X) k = A * paramColSlice X k := by
  ext i j; simp [Matrix.mul_apply]

@[simp] theorem paramColSlice_mul_one_kronecker [Semiring R] [Fintype ι] [DecidableEq ι]
    [Fintype n] (X : Matrix m (ι × n) R) (B : Matrix n n R) (k : ι) :
    paramColSlice (X * ((1 : Matrix ι ι R) ⊗ₖ B)) k = paramColSlice X k * B := by
  ext i l; rw [paramColSlice_apply, mul_one_kronecker_right_apply, Matrix.mul_apply]; rfl

@[simp] theorem paramColSlice_neg [Neg R] (X : Matrix m (ι × n) R) (k : ι) :
    paramColSlice (-X) k = -paramColSlice X k := by
  ext i j; simp

section RingSlice
variable [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]

/-- Block-Kronecker Sylvester equation `A * X + X * (1 ⊗ₖ B) = C` holds if and only if each
`k`-th slice `paramColSlice X k` satisfies `sylvesterMap A (-B) (paramColSlice X k) =
paramColSlice C k`. -/
theorem sylvester_one_kronecker_eq_iff_slice (A : Matrix m m R) (B : Matrix n n R)
    (X C : Matrix m (ι × n) R) :
    A * X + X * ((1 : Matrix ι ι R) ⊗ₖ B) = C ↔
      ∀ k : ι, sylvesterMap A (-B) (paramColSlice X k) = paramColSlice C k := by
  constructor
  · intro h k
    simpa [sylvesterMap_apply, sub_eq_add_neg] using congr_arg (fun M ↦ paramColSlice M k) h
  · intro h
    ext i ⟨k, j⟩
    have hk : paramColSlice (A * X + X * ((1 : Matrix ι ι R) ⊗ₖ B)) k i j =
        paramColSlice C k i j := by
      rw [paramColSlice_add, paramColSlice_mul_left, paramColSlice_mul_one_kronecker]
      simpa [sylvesterMap_apply, sub_eq_add_neg] using congr_fun (congr_fun (h k) i) j
    simpa only [paramColSlice_apply] using hk

/-- Unique solvability of `A * X + X * (1 ⊗ₖ B) = C` over any commutative ring `R` whenever
`IsCoprime A.charpoly (-B).charpoly`. -/
theorem existsUnique_sylvester_one_kronecker_of_isCoprime_charpoly
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly (-B).charpoly) (C : Matrix m (ι × n) R) :
    ∃! X : Matrix m (ι × n) R, A * X + X * ((1 : Matrix ι ι R) ⊗ₖ B) = C := by
  have hex : ∀ k : ι, ∃! Xk : Matrix m n R,
      sylvesterMap A (-B) Xk = paramColSlice C k := fun k ↦ by
    simpa only [sylvesterMap_apply] using
      existsUnique_sylvester_of_isCoprime_charpoly A (-B) hcop (paramColSlice C k)
  choose Xf hXf_eq hXf_uniq using hex
  refine ⟨ofParamColSlices Xf, ?_, ?_⟩
  · dsimp only
    rw [sylvester_one_kronecker_eq_iff_slice]
    intro k; simpa only [paramColSlice_ofParamColSlices] using hXf_eq k
  · intro Y hY
    rw [sylvester_one_kronecker_eq_iff_slice] at hY
    ext i ⟨k, j⟩
    exact congr_fun (congr_fun (hXf_uniq k (paramColSlice Y k) (hY k)) i) j

end RingSlice

section ComplexSpectral
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over `ℂ`, characteristic polynomials of `A` and `B` are coprime if and only if
`spectrum ℂ A` and `spectrum ℂ B` are disjoint. -/
theorem isCoprime_charpoly_iff_disjoint_spectrum_complex
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    IsCoprime A.charpoly B.charpoly ↔ Disjoint (spectrum ℂ A) (spectrum ℂ B) := by
  rw [Set.disjoint_left]
  refine ⟨fun ⟨u, v, huv⟩ μ hμA hμB ↦ ?_, fun hdisj ↦ ?_⟩
  · have hrA : A.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμA
    have hrB : B.charpoly.eval μ = 0 := mem_spectrum_iff_isRoot_charpoly.mp hμB
    exact zero_ne_one (by simpa [hrA, hrB] using congrArg (Polynomial.eval μ) huv : (0 : ℂ) = 1)
  · refine EuclideanDomain.isCoprime_of_dvd
      (fun ⟨hA0, _⟩ ↦ A.charpoly_monic.ne_zero hA0) fun z hz_nu _ hzA hzB ↦ ?_
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root z (mt Polynomial.isUnit_iff_degree_eq_zero.mpr hz_nu)
    exact hdisj
      (mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hzA hμ))
      (mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hzB hμ))

/-- Over `ℂ`, `A * X + X * (1 ⊗ₖ B) = C` has a unique solution `X : Matrix m (ι × n) ℂ`
whenever `Disjoint (spectrum ℂ A) (spectrum ℂ (-B))`. -/
theorem existsUnique_sylvester_one_kronecker_of_disjoint_spectrum [Fintype ι] [DecidableEq ι]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (hdisj : Disjoint (spectrum ℂ A) (spectrum ℂ (-B))) (C : Matrix m (ι × n) ℂ) :
    ∃! X : Matrix m (ι × n) ℂ, A * X + X * ((1 : Matrix ι ι ℂ) ⊗ₖ B) = C :=
  existsUnique_sylvester_one_kronecker_of_isCoprime_charpoly A B
    ((isCoprime_charpoly_iff_disjoint_spectrum_complex A (-B)).mpr hdisj) C

end ComplexSpectral

end BlockKroneckerSylvester

/-! ### 2. Riccati Differentiation and Theorem 1 -/

section RiccatiDerivativePsi

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype ι]
  [Fintype Spos] [Fintype Sneg]

/-- Algebraic Sylvester right-hand side assembly from block derivatives `(dQpp, dQpm, dQmm, dQmp)`
and `Ψ`: `dQpm + dQpp * (1 ⊗ₖ Ψ) + Ψ * dQmm + Ψ * (dQmp * (1 ⊗ₖ Ψ))`. -/
def riccatiSylvesterRHS {R : Type*} [CommRing R]
    (dQpp : Matrix Spos (ι × Spos) R) (dQpm : Matrix Spos (ι × Sneg) R)
    (dQmm : Matrix Sneg (ι × Sneg) R) (dQmp : Matrix Sneg (ι × Spos) R)
    (Ψ : Matrix Spos Sneg R) : Matrix Spos (ι × Sneg) R :=
  dQpm + dQpp * ((1 : Matrix ι ι R) ⊗ₖ Ψ) + Ψ * dQmm + Ψ * (dQmp * ((1 : Matrix ι ι R) ⊗ₖ Ψ))

lemma riccatiSylvesterRHS_def {R : Type*} [CommRing R]
    (dQpp : Matrix Spos (ι × Spos) R) (dQpm : Matrix Spos (ι × Sneg) R)
    (dQmm : Matrix Sneg (ι × Sneg) R) (dQmp : Matrix Sneg (ι × Spos) R)
    (Ψ : Matrix Spos Sneg R) :
    riccatiSylvesterRHS dQpp dQpm dQmm dQmp Ψ =
      dQpm + dQpp * ((1 : Matrix ι ι R) ⊗ₖ Ψ) + Ψ * dQmm +
        Ψ * (dQmp * ((1 : Matrix ι ι R) ⊗ₖ Ψ)) := by
  unfold riccatiSylvesterRHS; rfl

@[simp] theorem paramColSlice_riccatiSylvesterRHS {R : Type*} [CommRing R]
    (dQpp : Matrix Spos (ι × Spos) R) (dQpm : Matrix Spos (ι × Sneg) R)
    (dQmm : Matrix Sneg (ι × Sneg) R) (dQmp : Matrix Sneg (ι × Spos) R)
    (Ψ : Matrix Spos Sneg R) (k : ι) :
    paramColSlice (riccatiSylvesterRHS dQpp dQpm dQmm dQmp Ψ) k =
      paramColSlice dQpm k + paramColSlice dQpp k * Ψ +
        Ψ * paramColSlice dQmm k + Ψ * (paramColSlice dQmp k * Ψ) := by
  ext i j
  simp [riccatiSylvesterRHS_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

private theorem riccati_paramDeriv_sylvester_aux {𝕂 a b : Type*} [RCLike 𝕂]
    [Fintype a] [Fintype b]
    {Qaa : (ι → ℝ) → Matrix a a 𝕂} {Qab : (ι → ℝ) → Matrix a b 𝕂}
    {Qbb : (ι → ℝ) → Matrix b b 𝕂} {Qba : (ι → ℝ) → Matrix b a 𝕂}
    {X : (ι → ℝ) → Matrix a b 𝕂} {θ : ι → ℝ}
    (hQaa : IsParamDiffAt Qaa θ) (hQab : IsParamDiffAt Qab θ)
    (hQbb : IsParamDiffAt Qbb θ) (hQba : IsParamDiffAt Qba θ) (hX : IsParamDiffAt X θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, Qab θ' + Qaa θ' * X θ' + X θ' * Qbb θ' + X θ' * Qba θ' * X θ' = 0)
    {K : Matrix a a 𝕂} {D : Matrix b b 𝕂} {RHS : Matrix a (ι × b) 𝕂}
    (hK : K = Qaa θ + X θ * Qba θ) (hD : D = Qbb θ + Qba θ * X θ)
    (hRHS : RHS = riccatiSylvesterRHS (paramDeriv Qaa θ) (paramDeriv Qab θ)
      (paramDeriv Qbb θ) (paramDeriv Qba θ) (X θ)) :
    K * paramDeriv X θ + paramDeriv X θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ D) = -RHS := by
  have h0 : paramDeriv (fun θ' ↦
      Qab θ' + Qaa θ' * X θ' + X θ' * Qbb θ' + X θ' * Qba θ' * X θ') θ = 0 := by
    rw [paramDeriv_congr_of_eventuallyEq hsol, paramDeriv_zero]
  rw [paramDeriv_add ((hQab.add (hQaa.mul hX)).add (hX.mul hQbb)) ((hX.mul hQba).mul hX),
    paramDeriv_add (hQab.add (hQaa.mul hX)) (hX.mul hQbb),
    paramDeriv_add hQab (hQaa.mul hX), paramDeriv_mul hQaa hX, paramDeriv_mul hX hQbb,
    paramDeriv_mul (hX.mul hQba) hX, paramDeriv_mul hX hQba,
    Matrix.add_mul, mul_one_kronecker_assoc_right, Matrix.mul_assoc] at h0
  rw [hK, hD, hRHS, riccatiSylvesterRHS_def]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [Matrix.add_mul, Matrix.kronecker_add, Matrix.mul_add]
  calc
    (Qaa θ * paramDeriv X θ + X θ * Qba θ * paramDeriv X θ) +
      (paramDeriv X θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ Qbb θ) +
        paramDeriv X θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (Qba θ * X θ))) +
      (paramDeriv Qab θ + paramDeriv Qaa θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ X θ) +
        X θ * paramDeriv Qbb θ +
        X θ * (paramDeriv Qba θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ X θ)))
      = paramDeriv Qab θ +
          (paramDeriv Qaa θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ X θ) + Qaa θ * paramDeriv X θ) +
          (paramDeriv X θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ Qbb θ) + X θ * paramDeriv Qbb θ) +
          (paramDeriv X θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (Qba θ * X θ)) +
            X θ * (paramDeriv Qba θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ X θ)) +
            X θ * Qba θ * paramDeriv X θ) := by abel
    _ = 0 := h0

variable [DecidableEq Spos] [DecidableEq Sneg] [Fintype Szero] [DecidableEq Szero]

/-- Right-hand side coefficient matrix `D` in Theorem 1 (`\label{th:PsiDer}`, `L442-470`):
`∂_θ Q_{+-}(s; θ) + ∂_θ Q_{++}(s; θ) (I ⊗ Ψ(θ)) + Ψ(θ) ∂_θ Q_{--}(s; θ) +
  Ψ(θ) (∂_θ Q_{-+}(s; θ) (I ⊗ Ψ(θ)))`. -/
def psiSylvesterRHS
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ) (θ : ι → ℝ) : Matrix Spos (ι × Sneg) ℂ :=
  riccatiSylvesterRHS
    (paramDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (paramDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (paramDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (paramDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (Ψ θ)

lemma psiSylvesterRHS_def
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ) (θ : ι → ℝ) :
    psiSylvesterRHS T cPos cNeg s Ψ θ =
      paramDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ +
        paramDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ * ((1 : Matrix ι ι ℂ) ⊗ₖ Ψ θ) +
        Ψ θ * paramDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ +
        Ψ θ * (paramDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ Ψ θ)) := by
  unfold psiSylvesterRHS; rfl

@[simp] theorem paramColSlice_psiSylvesterRHS
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ) (θ : ι → ℝ) (k : ι) :
    paramColSlice (psiSylvesterRHS T cPos cNeg s Ψ θ) k =
      coordMatrixDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ k +
        coordMatrixDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ k * Ψ θ +
        Ψ θ * coordMatrixDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ k +
        Ψ θ * (coordMatrixDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ k * Ψ θ) := by
  simp only [psiSylvesterRHS, paramColSlice_riccatiSylvesterRHS, paramColSlice_paramDeriv]

section PsiTheorems
variable {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ} {s : ℂ}
  {Ψ : (ι → ℝ) → Matrix Spos Sneg ℂ} {θ : ι → ℝ}

/-- Differentiating the fluid Riccati equation `(eq:PsiRic)` (`L475-608`): `∂_θ Ψ(θ)` satisfies
`K(s; θ) * ∂_θ Ψ(θ) + ∂_θ Ψ(θ) * (I ⊗ D(s; θ)) = -psiSylvesterRHS T cPos cNeg s Ψ θ`. -/
theorem riccati_paramDeriv_sylvester
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (hΨ : IsParamDiffAt Ψ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ψ θ')) :
    fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * paramDeriv Ψ θ +
        paramDeriv Ψ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
      -psiSylvesterRHS T cPos cNeg s Ψ θ :=
  riccati_paramDeriv_sylvester_aux hQpp hQpm hQmm hQmp hΨ hsol rfl rfl rfl

/-- **Theorem 1**: Under characteristic-polynomial coprimality of
`K(s; θ)` and `-D(s; θ)`, the Sylvester equation `K(s; θ) X + X (I ⊗ D(s; θ)) = -D` has a
unique solution `X : Matrix Spos (ι × Sneg) ℂ`, and `∂_θ Ψ(s; θ)` is that unique solution. -/
theorem psiDer_sylvester_unique
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (hΨ : IsParamDiffAt Ψ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ψ θ'))
    (hcop : IsCoprime (fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ)).charpoly
      (-fluidDOf (T θ) (cNeg θ) s (Ψ θ)).charpoly) :
    (∃! X : Matrix Spos (ι × Sneg) ℂ,
      fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * X +
          X * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
        -psiSylvesterRHS T cPos cNeg s Ψ θ) ∧
      fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * paramDeriv Ψ θ +
          paramDeriv Ψ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
        -psiSylvesterRHS T cPos cNeg s Ψ θ :=
  ⟨existsUnique_sylvester_one_kronecker_of_isCoprime_charpoly _ _ hcop _,
    riccati_paramDeriv_sylvester hQpp hQpm hQmm hQmp hΨ hsol⟩

/-- Spectral-disjointness formulation of Theorem 1. -/
theorem psiDer_sylvester_unique_of_disjoint_spectrum
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (hΨ : IsParamDiffAt Ψ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ψ θ'))
    (hdisj : Disjoint (spectrum ℂ (fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ)))
      (spectrum ℂ (-fluidDOf (T θ) (cNeg θ) s (Ψ θ)))) :
    (∃! X : Matrix Spos (ι × Sneg) ℂ,
      fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * X +
          X * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
        -psiSylvesterRHS T cPos cNeg s Ψ θ) ∧
      fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * paramDeriv Ψ θ +
          paramDeriv Ψ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
        -psiSylvesterRHS T cPos cNeg s Ψ θ :=
  psiDer_sylvester_unique hQpp hQpm hQmm hQmp hΨ hsol
    ((isCoprime_charpoly_iff_disjoint_spectrum_complex _ _).mpr hdisj)

/-- Generator-level formulation of Theorem 1 for `Re(s) > 0`. -/
theorem psiDer_sylvester_unique_of_isMarkovGenerator
    (hT_gen : (T θ).IsMarkovGenerator) (hs : 0 < s.re) (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) (hneg : ∀ j, cNeg θ j ≠ 0) (hΨ : IsParamDiffAt Ψ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ψ θ'))
    (hcop : IsCoprime (fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ)).charpoly
      (-fluidDOf (T θ) (cNeg θ) s (Ψ θ)).charpoly) :
    (∃! X : Matrix Spos (ι × Sneg) ℂ,
      fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * X +
          X * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
        -psiSylvesterRHS T cPos cNeg s Ψ θ) ∧
      fluidKOf (T θ) (cPos θ) (cNeg θ) s (Ψ θ) * paramDeriv Ψ θ +
          paramDeriv Ψ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidDOf (T θ) (cNeg θ) s (Ψ θ)) =
        -psiSylvesterRHS T cPos cNeg s Ψ θ := by
  have hres := isUnit_sub_sfmBlock00_of_re_pos hT_gen hs
  exact psiDer_sylvester_unique
    (isParamDiffAt_fluidQpp hT hcPos hpos hres) (isParamDiffAt_fluidQpm hT hcPos hpos hres)
    (isParamDiffAt_fluidQmm hT hcNeg hneg hres) (isParamDiffAt_fluidQmp hT hcNeg hneg hres)
    hΨ hsol hcop

end PsiTheorems

end RiccatiDerivativePsi

/-! ### 3. Sign-Reversal Symmetry and Theorem 2 -/

section DualRiccatiDerivativeXi

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype ι]
  [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
  [Fintype Szero] [DecidableEq Szero]

/-- Right-hand side coefficient matrix `D` in Theorem 2 (`\label{th:KsiDer}`, `L626-653`):
`∂_θ Q_{-+}(s; θ) + ∂_θ Q_{--}(s; θ) (I ⊗ Ξ(θ)) + Ξ(θ) ∂_θ Q_{++}(s; θ) +
  Ξ(θ) (∂_θ Q_{+-}(s; θ) (I ⊗ Ξ(θ)))`. -/
def xiSylvesterRHS
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ) (θ : ι → ℝ) : Matrix Sneg (ι × Spos) ℂ :=
  riccatiSylvesterRHS
    (paramDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (paramDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ)
    (paramDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (paramDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ) (Ξ θ)

lemma xiSylvesterRHS_def
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ) (θ : ι → ℝ) :
    xiSylvesterRHS T cPos cNeg s Ξ θ =
      paramDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ +
        paramDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ * ((1 : Matrix ι ι ℂ) ⊗ₖ Ξ θ) +
        Ξ θ * paramDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ +
        Ξ θ * (paramDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ *
          ((1 : Matrix ι ι ℂ) ⊗ₖ Ξ θ)) := by
  unfold xiSylvesterRHS; rfl

@[simp] theorem paramColSlice_xiSylvesterRHS
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ) (θ : ι → ℝ) (k : ι) :
    paramColSlice (xiSylvesterRHS T cPos cNeg s Ξ θ) k =
      coordMatrixDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ k +
        coordMatrixDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ k * Ξ θ +
        Ξ θ * coordMatrixDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ k +
        Ξ θ * (coordMatrixDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ k * Ξ θ) := by
  simp only [xiSylvesterRHS, paramColSlice_riccatiSylvesterRHS, paramColSlice_paramDeriv]

/-- Sign-reversal duality correspondence (`L611-615`): `psiSylvesterRHS` on the sign-reversed
model `(sfmDualGen T, sfmDualCPos cNeg, sfmDualCNeg cPos)` equals `xiSylvesterRHS` on
`(T, cPos, cNeg)` whenever `cPos θ' i ≥ 0` near `θ`. -/
theorem psiSylvesterRHS_sfmDualGen
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (s : ℂ)
    (Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ) (θ : ι → ℝ)
    (hc : ∀ᶠ θ' in 𝓝 θ, ∀ i, 0 ≤ cPos θ' i) :
    psiSylvesterRHS (fun θ' ↦ sfmDualGen (T θ'))
        (fun θ' ↦ sfmDualCPos (cNeg θ')) (fun θ' ↦ sfmDualCNeg (cPos θ')) s Ξ θ =
      xiSylvesterRHS T cPos cNeg s Ξ θ := by
  have hQpp : (fun θ' ↦ fluidQpp (sfmDualGen (T θ')) (sfmDualCPos (cNeg θ')) s) =
      fun θ' ↦ fluidQmm (T θ') (cNeg θ') s := by
    funext θ'; exact fluidQpp_sfmDualGen (T θ') (cNeg θ') s
  have hQpm : (fun θ' ↦ fluidQpm (sfmDualGen (T θ')) (sfmDualCPos (cNeg θ')) s) =
      fun θ' ↦ fluidQmp (T θ') (cNeg θ') s := by
    funext θ'; exact fluidQpm_sfmDualGen (T θ') (cNeg θ') s
  have hQmm : (fun θ' ↦ fluidQmm (sfmDualGen (T θ')) (sfmDualCNeg (cPos θ')) s) =ᶠ[𝓝 θ]
      fun θ' ↦ fluidQpp (T θ') (cPos θ') s :=
    hc.mono fun θ' hθ' ↦ fluidQmm_sfmDualGen (T θ') (cPos θ') s hθ'
  have hQmp : (fun θ' ↦ fluidQmp (sfmDualGen (T θ')) (sfmDualCNeg (cPos θ')) s) =ᶠ[𝓝 θ]
      fun θ' ↦ fluidQpm (T θ') (cPos θ') s :=
    hc.mono fun θ' hθ' ↦ fluidQmp_sfmDualGen (T θ') (cPos θ') s hθ'
  rw [psiSylvesterRHS_def, xiSylvesterRHS_def, hQpp, hQpm,
    paramDeriv_congr_of_eventuallyEq hQmm, paramDeriv_congr_of_eventuallyEq hQmp]

section XiTheorems
variable {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ} {s : ℂ}
  {Ξ : (ι → ℝ) → Matrix Sneg Spos ℂ} {θ : ι → ℝ}

/-- Differentiating the dual fluid Riccati equation (`L611-655`): `∂_θ Ξ(θ)` satisfies
`J(s; θ) * ∂_θ Ξ(θ) + ∂_θ Ξ(θ) * (I ⊗ U(s; θ)) = -xiSylvesterRHS T cPos cNeg s Ξ θ`. -/
theorem dualRiccati_paramDeriv_sylvester
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (hΞ : IsParamDiffAt Ξ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidDualRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ξ θ')) :
    fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * paramDeriv Ξ θ +
        paramDeriv Ξ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
      -xiSylvesterRHS T cPos cNeg s Ξ θ :=
  riccati_paramDeriv_sylvester_aux hQmm hQmp hQpp hQpm hΞ hsol rfl rfl rfl

/-- **Theorem 2**: Under characteristic-polynomial coprimality of
`J(s; θ)` and `-U(s; θ)`, the Sylvester equation `J(s; θ) X + X (I ⊗ U(s; θ)) = -D` has a
unique solution `X : Matrix Sneg (ι × Spos) ℂ`, and `∂_θ Ξ(s; θ)` is that unique solution. -/
theorem xiDer_sylvester_unique
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (hΞ : IsParamDiffAt Ξ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidDualRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ξ θ'))
    (hcop : IsCoprime (fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ)).charpoly
      (-fluidUOf (T θ) (cPos θ) s (Ξ θ)).charpoly) :
    (∃! X : Matrix Sneg (ι × Spos) ℂ,
      fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * X +
          X * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
        -xiSylvesterRHS T cPos cNeg s Ξ θ) ∧
      fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * paramDeriv Ξ θ +
          paramDeriv Ξ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
        -xiSylvesterRHS T cPos cNeg s Ξ θ :=
  ⟨existsUnique_sylvester_one_kronecker_of_isCoprime_charpoly _ _ hcop _,
    dualRiccati_paramDeriv_sylvester hQpp hQpm hQmm hQmp hΞ hsol⟩

/-- Spectral-disjointness formulation of Theorem 2. -/
theorem xiDer_sylvester_unique_of_disjoint_spectrum
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQpp (T θ') (cPos θ') s) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpm (T θ') (cPos θ') s) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmm (T θ') (cNeg θ') s) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmp (T θ') (cNeg θ') s) θ) (hΞ : IsParamDiffAt Ξ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidDualRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ξ θ'))
    (hdisj : Disjoint (spectrum ℂ (fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ)))
      (spectrum ℂ (-fluidUOf (T θ) (cPos θ) s (Ξ θ)))) :
    (∃! X : Matrix Sneg (ι × Spos) ℂ,
      fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * X +
          X * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
        -xiSylvesterRHS T cPos cNeg s Ξ θ) ∧
      fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * paramDeriv Ξ θ +
          paramDeriv Ξ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
        -xiSylvesterRHS T cPos cNeg s Ξ θ :=
  xiDer_sylvester_unique hQpp hQpm hQmm hQmp hΞ hsol
    ((isCoprime_charpoly_iff_disjoint_spectrum_complex _ _).mpr hdisj)

/-- Generator-level formulation of Theorem 2 for `Re(s) > 0`. -/
theorem xiDer_sylvester_unique_of_isMarkovGenerator
    (hT_gen : (T θ).IsMarkovGenerator) (hs : 0 < s.re) (hT : IsParamDiffAt T θ)
    (hcPos : IsParamDiffAt (fun θ' ↦ fluidCPos (cPos θ')) θ)
    (hcNeg : IsParamDiffAt (fun θ' ↦ fluidAbsCNeg (cNeg θ')) θ)
    (hpos : ∀ i, cPos θ i ≠ 0) (hneg : ∀ j, cNeg θ j ≠ 0) (hΞ : IsParamDiffAt Ξ θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidDualRiccatiSol (T θ') (cPos θ') (cNeg θ') s (Ξ θ'))
    (hcop : IsCoprime (fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ)).charpoly
      (-fluidUOf (T θ) (cPos θ) s (Ξ θ)).charpoly) :
    (∃! X : Matrix Sneg (ι × Spos) ℂ,
      fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * X +
          X * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
        -xiSylvesterRHS T cPos cNeg s Ξ θ) ∧
      fluidJOf (T θ) (cPos θ) (cNeg θ) s (Ξ θ) * paramDeriv Ξ θ +
          paramDeriv Ξ θ * ((1 : Matrix ι ι ℂ) ⊗ₖ fluidUOf (T θ) (cPos θ) s (Ξ θ)) =
        -xiSylvesterRHS T cPos cNeg s Ξ θ := by
  have hres := isUnit_sub_sfmBlock00_of_re_pos hT_gen hs
  exact xiDer_sylvester_unique
    (isParamDiffAt_fluidQpp hT hcPos hpos hres) (isParamDiffAt_fluidQpm hT hcPos hpos hres)
    (isParamDiffAt_fluidQmm hT hcNeg hneg hres) (isParamDiffAt_fluidQmp hT hcNeg hneg hres)
    hΞ hsol hcop

end XiTheorems

end DualRiccatiDerivativeXi

/-! ### 4. Real (`s = 0` / `σ : ℝ`) Sylvester Equations for Stationary Sensitivity -/

section RealKeyMatrices

variable {ι Spos Sneg Szero : Type*} [DecidableEq ι] [Fintype ι]
  [Fintype Spos] [DecidableEq Spos] [Fintype Sneg] [DecidableEq Sneg]
  [Fintype Szero] [DecidableEq Szero]

/-- Real Sylvester right-hand side `D_ℝ(σ; θ)` for `∂_θ Ψ_ℝ(σ; θ)` (used at `σ = 0` for
`∂_θ Ψ(θ)` in Section 3). -/
def psiSylvesterRHSReal
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (σ : ℝ)
    (ΨR : (ι → ℝ) → Matrix Spos Sneg ℝ) (θ : ι → ℝ) : Matrix Spos (ι × Sneg) ℝ :=
  riccatiSylvesterRHS
    (paramDeriv (fun θ' ↦ fluidQppReal (T θ') (cPos θ') σ) θ)
    (paramDeriv (fun θ' ↦ fluidQpmReal (T θ') (cPos θ') σ) θ)
    (paramDeriv (fun θ' ↦ fluidQmmReal (T θ') (cNeg θ') σ) θ)
    (paramDeriv (fun θ' ↦ fluidQmpReal (T θ') (cNeg θ') σ) θ) (ΨR θ)

/-- Real dual Sylvester right-hand side `D_ℝ^♯(σ; θ)` for `∂_θ Ξ_ℝ(σ; θ)`. -/
def xiSylvesterRHSReal
    (T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ)
    (cPos : (ι → ℝ) → Spos → ℝ) (cNeg : (ι → ℝ) → Sneg → ℝ) (σ : ℝ)
    (ΞR : (ι → ℝ) → Matrix Sneg Spos ℝ) (θ : ι → ℝ) : Matrix Sneg (ι × Spos) ℝ :=
  riccatiSylvesterRHS
    (paramDeriv (fun θ' ↦ fluidQmmReal (T θ') (cNeg θ') σ) θ)
    (paramDeriv (fun θ' ↦ fluidQmpReal (T θ') (cNeg θ') σ) θ)
    (paramDeriv (fun θ' ↦ fluidQppReal (T θ') (cPos θ') σ) θ)
    (paramDeriv (fun θ' ↦ fluidQpmReal (T θ') (cPos θ') σ) θ) (ΞR θ)

section RealTheorems
variable {T : (ι → ℝ) → Matrix ((Spos ⊕ Sneg) ⊕ Szero) ((Spos ⊕ Sneg) ⊕ Szero) ℝ}
  {cPos : (ι → ℝ) → Spos → ℝ} {cNeg : (ι → ℝ) → Sneg → ℝ} {σ : ℝ}
  {ΨR : (ι → ℝ) → Matrix Spos Sneg ℝ} {θ : ι → ℝ}

/-- Real Sylvester equation for `∂_θ Ψ_ℝ(σ; θ)` (and at `σ = 0` for `∂_θ Ψ(θ)`). -/
theorem riccatiReal_paramDeriv_sylvester
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQppReal (T θ') (cPos θ') σ) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpmReal (T θ') (cPos θ') σ) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmmReal (T θ') (cNeg θ') σ) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmpReal (T θ') (cNeg θ') σ) θ) (hΨ : IsParamDiffAt ΨR θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidRiccatiSolReal (T θ') (cPos θ') (cNeg θ') σ (ΨR θ')) :
    fluidKOfReal (T θ) (cPos θ) (cNeg θ) σ (ΨR θ) * paramDeriv ΨR θ +
        paramDeriv ΨR θ * ((1 : Matrix ι ι ℝ) ⊗ₖ fluidDOfReal (T θ) (cNeg θ) σ (ΨR θ)) =
      -psiSylvesterRHSReal T cPos cNeg σ ΨR θ :=
  riccati_paramDeriv_sylvester_aux hQpp hQpm hQmm hQmp hΨ hsol rfl rfl rfl

/-- Unique solvability of the real Sylvester equation for `∂_θ Ψ_ℝ(σ; θ)`. -/
theorem psiDerReal_sylvester_unique
    (hQpp : IsParamDiffAt (fun θ' ↦ fluidQppReal (T θ') (cPos θ') σ) θ)
    (hQpm : IsParamDiffAt (fun θ' ↦ fluidQpmReal (T θ') (cPos θ') σ) θ)
    (hQmm : IsParamDiffAt (fun θ' ↦ fluidQmmReal (T θ') (cNeg θ') σ) θ)
    (hQmp : IsParamDiffAt (fun θ' ↦ fluidQmpReal (T θ') (cNeg θ') σ) θ) (hΨ : IsParamDiffAt ΨR θ)
    (hsol : ∀ᶠ θ' in 𝓝 θ, IsFluidRiccatiSolReal (T θ') (cPos θ') (cNeg θ') σ (ΨR θ'))
    (hcop : IsCoprime (fluidKOfReal (T θ) (cPos θ) (cNeg θ) σ (ΨR θ)).charpoly
      (-fluidDOfReal (T θ) (cNeg θ) σ (ΨR θ)).charpoly) :
    (∃! X : Matrix Spos (ι × Sneg) ℝ,
      fluidKOfReal (T θ) (cPos θ) (cNeg θ) σ (ΨR θ) * X +
          X * ((1 : Matrix ι ι ℝ) ⊗ₖ fluidDOfReal (T θ) (cNeg θ) σ (ΨR θ)) =
        -psiSylvesterRHSReal T cPos cNeg σ ΨR θ) ∧
      fluidKOfReal (T θ) (cPos θ) (cNeg θ) σ (ΨR θ) * paramDeriv ΨR θ +
          paramDeriv ΨR θ * ((1 : Matrix ι ι ℝ) ⊗ₖ fluidDOfReal (T θ) (cNeg θ) σ (ΨR θ)) =
        -psiSylvesterRHSReal T cPos cNeg σ ΨR θ :=
  ⟨existsUnique_sylvester_one_kronecker_of_isCoprime_charpoly _ _ hcop _,
    riccatiReal_paramDeriv_sylvester hQpp hQpm hQmm hQmp hΨ hsol⟩

end RealTheorems

end RealKeyMatrices

/-! ### 5. Non-Vacuous Two-Phase SFM Instantiation of Theorems 1 and 2 -/

section TwoPhaseWitnesses

/-- Parametric busy-period Laplace transform `Ψ(1; θ)` for the two-phase on--off SFM
`twoPhaseGen (θ 0) (θ 1)` with `c_+ = 1`, `c_- = -1`, and `s = 1`, solving
`b Ψ² - (a + b + 2) Ψ + a = 0` for `a = θ 0`, `b = θ 1`. -/
def twoPhasePsiFun (θ : Fin 2 → ℝ) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ ↦
    ((((θ 0 + θ 1 + 2) - Real.sqrt ((θ 0 + θ 1 + 2) ^ 2 - 4 * θ 0 * θ 1)) /
      (2 * θ 1) : ℝ) : ℂ)

/-- Parametric dual busy-period Laplace transform `Ξ(1; θ)` for the two-phase on--off SFM
`twoPhaseGen (θ 0) (θ 1)` with `c_+ = 1`, `c_- = -1`, and `s = 1`, solving
`a Ξ² - (a + b + 2) Ξ + b = 0` for `a = θ 0`, `b = θ 1`. -/
def twoPhaseXiFun (θ : Fin 2 → ℝ) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ ↦
    ((((θ 0 + θ 1 + 2) - Real.sqrt ((θ 0 + θ 1 + 2) ^ 2 - 4 * θ 0 * θ 1)) /
      (2 * θ 0) : ℝ) : ℂ)

private lemma twoPhaseDisc_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (a + b + 2) ^ 2 - 4 * a * b := by
  nlinarith [sq_nonneg (a - b)]

private lemma twoPhaseDisc_sqrt : Real.sqrt ((3 + 2 + 2 : ℝ) ^ 2 - 4 * 3 * 2) = 5 := by
  rw [show (3 + 2 + 2 : ℝ) ^ 2 - 4 * 3 * 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma twoPhasePsiFun_eval_three_two :
    twoPhasePsiFun ![3, 2] = Matrix.of fun _ _ ↦ (1 / 2 : ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp only [twoPhasePsiFun, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    twoPhaseDisc_sqrt]
  norm_num

private lemma twoPhaseXiFun_eval_three_two :
    twoPhaseXiFun ![3, 2] = Matrix.of fun _ _ ↦ (1 / 3 : ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp only [twoPhaseXiFun, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    twoPhaseDisc_sqrt]
  norm_num

private lemma isParamDiffAt_twoPhaseGen :
    IsParamDiffAt (fun θ : Fin 2 → ℝ ↦ twoPhaseGen (θ 0) (θ 1)) ![3, 2] := by
  intro k x y
  fin_cases k
  · rcases x with (_ | _) | ⟨⟨⟩⟩ <;> rcases y with (_ | _) | ⟨⟨⟩⟩ <;>
      simp only [twoPhaseGen_pos_pos, twoPhaseGen_pos_neg, twoPhaseGen_neg_pos,
        twoPhaseGen_neg_neg, Fin.zero_eta, Fin.isValue, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] <;> fun_prop
  · rcases x with (_ | _) | ⟨⟨⟩⟩ <;> rcases y with (_ | _) | ⟨⟨⟩⟩ <;>
      simp only [twoPhaseGen_pos_pos, twoPhaseGen_pos_neg, twoPhaseGen_neg_pos,
        twoPhaseGen_neg_neg, Fin.mk_one, Fin.isValue, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] <;> fun_prop

private lemma isParamDiffAt_twoPhasePsiFun : IsParamDiffAt twoPhasePsiFun ![3, 2] := by
  intro k ⟨⟩ ⟨⟩
  have hd : ((3 + 2 + 2 : ℝ) ^ 2 - 4 * 3 * 2) ≠ 0 :=
    (twoPhaseDisc_pos (a := 3) (b := 2) (by norm_num) (by norm_num)).ne'
  fin_cases k
  · simp only [twoPhasePsiFun, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Complex.ofRealCLM.differentiableAt.comp _
      (DifferentiableAt.div (by fun_prop (disch := exact hd)) (by fun_prop) (by norm_num))
  · simp only [twoPhasePsiFun, Matrix.of_apply, Fin.mk_one, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Complex.ofRealCLM.differentiableAt.comp _
      (DifferentiableAt.div (by fun_prop (disch := exact hd)) (by fun_prop) (by norm_num))

private lemma isParamDiffAt_twoPhaseXiFun : IsParamDiffAt twoPhaseXiFun ![3, 2] := by
  intro k ⟨⟩ ⟨⟩
  have hd : ((3 + 2 + 2 : ℝ) ^ 2 - 4 * 3 * 2) ≠ 0 :=
    (twoPhaseDisc_pos (a := 3) (b := 2) (by norm_num) (by norm_num)).ne'
  fin_cases k
  · simp only [twoPhaseXiFun, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Complex.ofRealCLM.differentiableAt.comp _
      (DifferentiableAt.div (by fun_prop (disch := exact hd)) (by fun_prop) (by norm_num))
  · simp only [twoPhaseXiFun, Matrix.of_apply, Fin.mk_one, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Complex.ofRealCLM.differentiableAt.comp _
      (DifferentiableAt.div (by fun_prop (disch := exact hd)) (by fun_prop) (by norm_num))

private lemma eventually_isFluidRiccatiSol_twoPhase :
    ∀ᶠ θ' : Fin 2 → ℝ in 𝓝 ![3, 2],
      IsFluidRiccatiSol (twoPhaseGen (θ' 0) (θ' 1))
        (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) 1 (twoPhasePsiFun θ') := by
  have h0 : ∀ᶠ θ' : Fin 2 → ℝ in 𝓝 ![3, 2], 0 < θ' 0 :=
    (continuous_apply 0).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  have h1 : ∀ᶠ θ' : Fin 2 → ℝ in 𝓝 ![3, 2], 0 < θ' 1 :=
    (continuous_apply 1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [h0, h1] with θ' ha hb
  rw [isFluidRiccatiSol_iff, sfmRiccatiResidual_def, fluidQpp_twoPhaseGen, fluidQpm_twoPhaseGen,
    fluidQmm_twoPhaseGen, fluidQmp_twoPhaseGen]
  ext ⟨⟩ ⟨⟩
  simp only [twoPhasePsiFun, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.of_apply, Matrix.zero_apply]
  norm_cast
  set r := Real.sqrt ((θ' 0 + θ' 1 + 2) ^ 2 - 4 * θ' 0 * θ' 1)
  have hr2 : r ^ 2 = (θ' 0 + θ' 1 + 2) ^ 2 - 4 * θ' 0 * θ' 1 :=
    Real.sq_sqrt (twoPhaseDisc_pos ha hb).le
  have hb2 : 2 * θ' 1 ≠ 0 := by linarith
  field_simp [hb2]; linear_combination hr2

private lemma eventually_isFluidDualRiccatiSol_twoPhase :
    ∀ᶠ θ' : Fin 2 → ℝ in 𝓝 ![3, 2],
      IsFluidDualRiccatiSol (twoPhaseGen (θ' 0) (θ' 1))
        (fun _ : Unit ↦ (1 : ℝ)) (fun _ : Unit ↦ (-1 : ℝ)) 1 (twoPhaseXiFun θ') := by
  have h0 : ∀ᶠ θ' : Fin 2 → ℝ in 𝓝 ![3, 2], 0 < θ' 0 :=
    (continuous_apply 0).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  have h1 : ∀ᶠ θ' : Fin 2 → ℝ in 𝓝 ![3, 2], 0 < θ' 1 :=
    (continuous_apply 1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [h0, h1] with θ' ha hb
  rw [isFluidDualRiccatiSol_iff, fluidQpp_twoPhaseGen, fluidQpm_twoPhaseGen,
    fluidQmm_twoPhaseGen, fluidQmp_twoPhaseGen]
  ext ⟨⟩ ⟨⟩
  simp only [twoPhaseXiFun, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.of_apply, Matrix.zero_apply]
  norm_cast
  set r := Real.sqrt ((θ' 0 + θ' 1 + 2) ^ 2 - 4 * θ' 0 * θ' 1)
  have hr2 : r ^ 2 = (θ' 0 + θ' 1 + 2) ^ 2 - 4 * θ' 0 * θ' 1 :=
    Real.sq_sqrt (twoPhaseDisc_pos ha hb).le
  have ha2 : 2 * θ' 0 ≠ 0 := by linarith
  field_simp [ha2]; linear_combination hr2

/-- Concrete non-vacuous domain witness for Theorem 1 and Theorem 2 on the two-phase on--off SFM
`twoPhaseGen (θ 0) (θ 1)` at `θ = ![3, 2]`
and `s = 1`. -/
theorem twoPhase_keyMatrices_witness :
    let T : (Fin 2 → ℝ) → Matrix ((Unit ⊕ Unit) ⊕ Empty) ((Unit ⊕ Unit) ⊕ Empty) ℝ :=
      fun θ ↦ twoPhaseGen (θ 0) (θ 1)
    let cPos : (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ 1
    let cNeg : (Fin 2 → ℝ) → Unit → ℝ := fun _ _ ↦ -1
    let θ : Fin 2 → ℝ := ![3, 2]
    let K := fluidKOf (T θ) (cPos θ) (cNeg θ) 1 (twoPhasePsiFun θ)
    let D := fluidDOf (T θ) (cNeg θ) 1 (twoPhasePsiFun θ)
    let J := fluidJOf (T θ) (cPos θ) (cNeg θ) 1 (twoPhaseXiFun θ)
    let U := fluidUOf (T θ) (cPos θ) 1 (twoPhaseXiFun θ)
    (T θ).IsMarkovGenerator ∧
      IsCoprime K.charpoly (-D).charpoly ∧ Disjoint (spectrum ℂ K) (spectrum ℂ (-D)) ∧
      IsCoprime J.charpoly (-U).charpoly ∧ Disjoint (spectrum ℂ J) (spectrum ℂ (-U)) ∧
      (∃! X : Matrix Unit (Fin 2 × Unit) ℂ,
        K * X + X * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ D) =
          -psiSylvesterRHS T cPos cNeg 1 twoPhasePsiFun θ) ∧
      (∃! Y : Matrix Unit (Fin 2 × Unit) ℂ,
        J * Y + Y * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U) =
          -xiSylvesterRHS T cPos cNeg 1 twoPhaseXiFun θ) ∧
      paramDeriv twoPhasePsiFun θ () (0, ()) = (1 / 10 : ℂ) ∧
      paramDeriv twoPhasePsiFun θ () (1, ()) = (-1 / 20 : ℂ) ∧
      paramDeriv twoPhaseXiFun θ () (0, ()) = (-2 / 45 : ℂ) ∧
      paramDeriv twoPhaseXiFun θ () (1, ()) = (2 / 15 : ℂ) := by
  intro T cPos cNeg θ K D J U
  have hgen : (T θ).IsMarkovGenerator := by
    dsimp only [T, θ]; exact isMarkovGenerator_twoPhaseGen (by norm_num) (by norm_num)
  have hK_eq : K = Matrix.of fun _ _ ↦ (-3 : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [K, fluidKOf_def, T, cPos, cNeg, θ, twoPhasePsiFun_eval_three_two,
      fluidQpp_twoPhaseGen, fluidQmp_twoPhaseGen, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hD_eq : D = Matrix.of fun _ _ ↦ (-2 : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [D, fluidDOf_def, T, cNeg, θ, twoPhasePsiFun_eval_three_two,
      fluidQmm_twoPhaseGen, fluidQmp_twoPhaseGen, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hJ_eq : J = Matrix.of fun _ _ ↦ (-2 : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [J, fluidJOf_def, T, cPos, cNeg, θ, twoPhaseXiFun_eval_three_two,
      fluidQmm_twoPhaseGen, fluidQpm_twoPhaseGen, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hU_eq : U = Matrix.of fun _ _ ↦ (-3 : ℂ) := by
    ext ⟨⟩ ⟨⟩
    simp only [U, fluidUOf_def, T, cPos, θ, twoPhaseXiFun_eval_three_two,
      fluidQpp_twoPhaseGen, fluidQpm_twoPhaseGen, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_unique, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hchar_one (c : ℂ) :
      (Matrix.of fun _ _ : Unit ↦ c).charpoly = Polynomial.X - Polynomial.C c := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]
  have hcop_KD : IsCoprime K.charpoly (-D).charpoly := by
    have hnegD : (-D) = Matrix.of fun _ _ ↦ (2 : ℂ) := by rw [hD_eq]; ext ⟨⟩ ⟨⟩; simp
    rw [hK_eq, hnegD, hchar_one (-3), hchar_one 2, map_neg, sub_neg_eq_add]
    exact ⟨Polynomial.C (1 / 5 : ℂ), Polynomial.C (-1 / 5 : ℂ), by
      ext n; rcases n with _ | _ | n <;> simp [Polynomial.coeff_one] <;> norm_num⟩
  have hcop_JU : IsCoprime J.charpoly (-U).charpoly := by
    have hnegU : (-U) = Matrix.of fun _ _ ↦ (3 : ℂ) := by rw [hU_eq]; ext ⟨⟩ ⟨⟩; simp
    rw [hJ_eq, hnegU, hchar_one (-2), hchar_one 3, map_neg, sub_neg_eq_add]
    exact ⟨Polynomial.C (1 / 5 : ℂ), Polynomial.C (-1 / 5 : ℂ), by
      ext n; rcases n with _ | _ | n <;> simp [Polynomial.coeff_one] <;> norm_num⟩
  have hthm1 := psiDer_sylvester_unique_of_isMarkovGenerator
    hgen (by norm_num : (0 : ℝ) < (1 : ℂ).re) isParamDiffAt_twoPhaseGen
    (isParamDiffAt_const _ θ) (isParamDiffAt_const _ θ) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    isParamDiffAt_twoPhasePsiFun eventually_isFluidRiccatiSol_twoPhase hcop_KD
  have hthm2 := xiDer_sylvester_unique_of_isMarkovGenerator
    hgen (by norm_num : (0 : ℝ) < (1 : ℂ).re) isParamDiffAt_twoPhaseGen
    (isParamDiffAt_const _ θ) (isParamDiffAt_const _ θ) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    isParamDiffAt_twoPhaseXiFun eventually_isFluidDualRiccatiSol_twoPhase hcop_JU
  have hderiv_neg : ∀ x : ℝ, deriv (fun t : ℝ ↦ -((t : ℂ) + 1)) x = -1 := fun x ↦ by
    have hfn : (fun t : ℝ ↦ -((t : ℂ) + 1)) = fun t : ℝ ↦ (-1 : ℂ) * (t : ℂ) - 1 := by
      funext t; ring
    rw [hfn, deriv_sub_const]
    simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (-1 : ℂ)).deriv
  have hQpp_d0 : coordMatrixDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') 1) θ 0 =
      Matrix.of fun _ _ ↦ (-1 : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp only [T, cPos, θ, fluidQpp_twoPhaseGen, coordMatrixDeriv_apply,
      Matrix.of_apply, Function.update, ↓reduceDIte, Matrix.cons_val_zero]; exact hderiv_neg 3
  have hQpp_d1 : coordMatrixDeriv (fun θ' ↦ fluidQpp (T θ') (cPos θ') 1) θ 1 = 0 := by
    ext ⟨⟩ ⟨⟩; simp [T, cPos, θ, fluidQpp_twoPhaseGen, coordMatrixDeriv_apply, Function.update]
  have hQpm_d0 : coordMatrixDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') 1) θ 0 =
      Matrix.of fun _ _ ↦ (1 : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp only [T, cPos, θ, fluidQpm_twoPhaseGen, coordMatrixDeriv_apply,
      Matrix.of_apply, Function.update, ↓reduceDIte, Matrix.cons_val_zero]
    exact Complex.ofRealCLM.hasDerivAt.deriv
  have hQpm_d1 : coordMatrixDeriv (fun θ' ↦ fluidQpm (T θ') (cPos θ') 1) θ 1 = 0 := by
    ext ⟨⟩ ⟨⟩; simp [T, cPos, θ, fluidQpm_twoPhaseGen, coordMatrixDeriv_apply, Function.update]
  have hQmm_d0 : coordMatrixDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') 1) θ 0 = 0 := by
    ext ⟨⟩ ⟨⟩; simp [T, cNeg, θ, fluidQmm_twoPhaseGen, coordMatrixDeriv_apply, Function.update]
  have hQmm_d1 : coordMatrixDeriv (fun θ' ↦ fluidQmm (T θ') (cNeg θ') 1) θ 1 =
      Matrix.of fun _ _ ↦ (-1 : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp only [T, cNeg, θ, fluidQmm_twoPhaseGen, coordMatrixDeriv_apply,
      Matrix.of_apply, Function.update, ↓reduceDIte, Matrix.cons_val_one]; exact hderiv_neg 2
  have hQmp_d0 : coordMatrixDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') 1) θ 0 = 0 := by
    ext ⟨⟩ ⟨⟩; simp [T, cNeg, θ, fluidQmp_twoPhaseGen, coordMatrixDeriv_apply, Function.update]
  have hQmp_d1 : coordMatrixDeriv (fun θ' ↦ fluidQmp (T θ') (cNeg θ') 1) θ 1 =
      Matrix.of fun _ _ ↦ (1 : ℂ) := by
    ext ⟨⟩ ⟨⟩; simp only [T, cNeg, θ, fluidQmp_twoPhaseGen, coordMatrixDeriv_apply,
      Matrix.of_apply, Function.update, ↓reduceDIte, Matrix.cons_val_one]
    exact Complex.ofRealCLM.hasDerivAt.deriv
  have hsyl1 := (sylvester_one_kronecker_eq_iff_slice K D (paramDeriv twoPhasePsiFun θ)
    (-psiSylvesterRHS T cPos cNeg 1 twoPhasePsiFun θ)).mp hthm1.2
  have hsyl2 := (sylvester_one_kronecker_eq_iff_slice J U (paramDeriv twoPhaseXiFun θ)
    (-xiSylvesterRHS T cPos cNeg 1 twoPhaseXiFun θ)).mp hthm2.2
  have hsyl1_0 := congr_fun (congr_fun (hsyl1 0) ()) ()
  have hsyl1_1 := congr_fun (congr_fun (hsyl1 1) ()) ()
  have hsyl2_0 := congr_fun (congr_fun (hsyl2 0) ()) ()
  have hsyl2_1 := congr_fun (congr_fun (hsyl2 1) ()) ()
  simp only [sylvesterMap_apply, sub_eq_add_neg, neg_neg, paramColSlice_neg,
    paramColSlice_psiSylvesterRHS, paramColSlice_xiSylvesterRHS, hK_eq, hD_eq, hJ_eq, hU_eq,
    hQpp_d0, hQpp_d1, hQpm_d0, hQpm_d1, hQmm_d0, hQmm_d1, hQmp_d0, hQmp_d1,
    Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.neg_apply,
    Matrix.add_apply, Matrix.zero_apply] at hsyl1_0 hsyl1_1 hsyl2_0 hsyl2_1
  have hPsi_val : twoPhasePsiFun θ default () = (1 / 2 : ℂ) :=
    congr_fun (congr_fun twoPhasePsiFun_eval_three_two default) ()
  have hXi_val : twoPhaseXiFun θ default () = (1 / 3 : ℂ) :=
    congr_fun (congr_fun twoPhaseXiFun_eval_three_two default) ()
  rw [hPsi_val] at hsyl1_0 hsyl1_1
  rw [hXi_val] at hsyl2_0 hsyl2_1
  dsimp only [paramColSlice] at hsyl1_0 hsyl1_1 hsyl2_0 hsyl2_1
  simp only [Unique.eq_default ()] at hsyl1_0 hsyl1_1 hsyl2_0 hsyl2_1
  refine ⟨hgen, hcop_KD, (isCoprime_charpoly_iff_disjoint_spectrum_complex K (-D)).mp hcop_KD,
    hcop_JU, (isCoprime_charpoly_iff_disjoint_spectrum_complex J (-U)).mp hcop_JU,
    hthm1.1, hthm2.1, ?_, ?_, ?_, ?_⟩
  · linear_combination (-1 / 5 : ℂ) * hsyl1_0
  · linear_combination (-1 / 5 : ℂ) * hsyl1_1
  · linear_combination (-1 / 5 : ℂ) * hsyl2_0
  · linear_combination (-1 / 5 : ℂ) * hsyl2_1

end TwoPhaseWitnesses

end Papers.arxiv_2605_21209
