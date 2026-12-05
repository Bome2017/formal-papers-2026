module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanlin Guan, Yuqin Guo, "Constant Chern
   holomorphic sectional curvature on two-step solvmanifolds", arXiv:2610.34820,
   https://arxiv.org/abs/2610.34820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.BiInvariant
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_34820.ChernCurvature

import Mathlib.Algebra.Lie.Engel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Frame Formalism, 6D Counterexample, and Preliminary Lemmas

Formalizes the `(1,0)` frame formalism, unimodular two-step solvable counterexample to the
literal printed Jacobi identity, and preliminary algebraic and curvature lemmas for
`arXiv:2610.34820`:

1. **Frame formalism**: structure constants `structC` and `structD`, bracket expansions, metric
   matrix `metricMat`, connection matrices `connMatA` and `connMatB`, curvature matrix `curvMat`,
   unitary-frame curvature formula, Jacobi identities (`jacobi_eq6`, `jacobi_eq7_repaired`), and
   the unimodularity trace characterization (`isUnimodular_iff_sum_structC_add_structD`).
2. **6D counterexample to literal printed Eq. (7)**: `Counterex6D` (6D unimodular two-step
   nilpotent Hermitian Lie algebra) and `counterex6DBasis` witnessing `literalEq7 ≠ 0`.
3. **Preliminary lemmas**: nonnegativity of Chern holomorphic sectional curvature on `[x, Jx] = 0`
   (`lem_positive`), two-step solvability (`IsTwoStepSolvable`), and finite-dimensional commutative
   associative algebra lemmas (`lem_algebra_nilpotent_of_trace_eq_zero`,
   `lem_algebra_exists_idempotent_of_not_nilpotent`, `lem_algebra_exists_idempotent_of_sq_eq_self`).

## Main declarations

- `Papers.arxiv_2610_34820.structC`, `structD`, `metricMat`, `dMat`, `connMatA`, `connMatB`,
  `curvMat`, `chernCurv4_unitary`, `jacobi_eq6`, `jacobi_eq7_repaired`,
  `isUnimodular_iff_sum_structC_add_structD`.
- `Papers.arxiv_2610_34820.Counterex6D`, `counterex6DBasis`, `literalEq7`,
  `counterex6D_literal_eq7_ne_zero`, `counterex6D_jacobi_eq7_repaired`.
- `Papers.arxiv_2610_34820.IsTwoStepSolvable`, `lem_positive`, `algPow`, `IsNilpotentAlgebra`,
  `lem_algebra_nilpotent_of_trace_eq_zero`, `lem_algebra_exists_idempotent_of_not_nilpotent`,
  `lem_algebra_exists_idempotent_of_sq_eq_self`.

## Source correspondence & errata

- Section 2 of `arXiv:2610.34820`:
  - Eqs. (2)–(10): `bracket_oneZero_basis`, `bracket_oneZero_conj_basis`, `chernCurv4_unitary`,
    `jacobi_eq6`, `jacobi_eq7_repaired`, `isUnimodular_iff_sum_structC_add_structD`, `connMatA`,
    `connMatB`, `curvMat`.
  - Lemma 2.1: `lem_positive`.
  - Lemma 2.2: `lem_algebra_nilpotent_of_trace_eq_zero`,
    `lem_algebra_exists_idempotent_of_not_nilpotent`, `lem_algebra_exists_idempotent_of_sq_eq_self`.
- **Source erratum (`arXiv:2610.34820v1`, Eq. (7))**: Eq. (7) prints
  `C_{ik}^r \overline{D_{r\ell}^j}` in its first summand instead of
  `C_{ik}^r \overline{D_{j\ell}^r}` (`jacobi_eq7_repaired`);
  `counterex6D_literal_eq7_ne_zero` witnesses `literalEq7 = -(2⁻¹ : ℂ) ≠ 0`.
-/

public section

open scoped TensorProduct ComplexOrder Matrix

namespace Papers.arxiv_2610_34820

/-! ### 1. Frame Formalism (Section 2, Eqs. (2)–(10)) -/

section FrameFormalism

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {ι : Type*}

private lemma coe_sum_oneZero {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    {κ : Type*} (s : Finset κ) (f : κ → oneZeroSpace hJ) :
    ((∑ i ∈ s, f i : oneZeroSpace hJ) : ℂ ⊗[ℝ] L) = ∑ i ∈ s, (f i : ℂ ⊗[ℝ] L) :=
  map_sum (oneZeroSpace hJ).toSubmodule.subtype f s

private lemma hermitianMetric_sum_left_finset
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} {κ : Type*}
    (s : Finset κ) (u : κ → oneZeroSpace hJ) (W : oneZeroSpace hJ) :
    hermitianMetric hJ g (∑ i ∈ s, u i) W = ∑ i ∈ s, hermitianMetric hJ g (u i) W := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma hermitianMetric_sum_right_finset
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} {κ : Type*}
    (s : Finset κ) (W : oneZeroSpace hJ) (u : κ → oneZeroSpace hJ) :
    hermitianMetric hJ g W (∑ j ∈ s, u j) = ∑ j ∈ s, hermitianMetric hJ g W (u j) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private lemma sum_lie_finset {κ : Type*} (s : Finset κ) (f : κ → ℂ ⊗[ℝ] L) (w : ℂ ⊗[ℝ] L) :
    ⁅∑ r ∈ s, f r, w⁆ = ∑ r ∈ s, ⁅f r, w⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ h ih => simp [h, add_lie, ih]

/-- Holomorphic structure constant `C_{ij}^k` of a `(1,0)` frame `e` via
`[e_i, e_j] = ∑_k C_{ij}^k e_k`. -/
@[expose] noncomputable def structC (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j k : ι) : ℂ :=
  e.repr ⁅e i, e j⁆ k

/-- Mixed structure constant `D_{kj}^i` of a `(1,0)` frame `e` matching
`[e_i, \bar{e}_j] = ∑_k (\overline{D_{kj}^i} e_k - D_{ki}^j \bar{e}_k)`. -/
@[expose] noncomputable def structD (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k j i : ι) : ℂ :=
  star (e.repr (projOneZero h.isComplex ⁅(e i : ℂ ⊗[ℝ] L),
    TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆) k)

theorem structC_def (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j k : ι) :
    structC h e i j k = e.repr ⁅e i, e j⁆ k := rfl

theorem structD_def (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k j i : ι) :
    structD h e k j i = star (e.repr (projOneZero h.isComplex ⁅(e i : ℂ ⊗[ℝ] L),
      TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆) k) := rfl

theorem structC_skew (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j k : ι) :
    structC h e j i k = -structC h e i j k := by
  simp only [structC_def, ← lie_skew (e j) (e i), map_neg, Finsupp.neg_apply]

@[simp] theorem structC_self (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i k : ι) : structC h e i i k = 0 := by
  simp [structC_def]

/-- Expansion of `[e_i, e_j]` in a `(1,0)` frame `e`: `[e_i, e_j] = ∑_k C_{ij}^k e_k`. -/
theorem bracket_oneZero_basis [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j : ι) :
    ⁅(e i : ℂ ⊗[ℝ] L), (e j : ℂ ⊗[ℝ] L)⁆ = ∑ k : ι, structC h e i j k • (e k : ℂ ⊗[ℝ] L) := by
  have hsum := congrArg (fun Z : oneZeroSpace h.isComplex ↦ (Z : ℂ ⊗[ℝ] L))
    (e.sum_repr ⁅e i, e j⁆).symm
  rw [coe_sum_oneZero] at hsum; simpa [structC_def, SetLike.val_smul] using hsum

private theorem projOneZero_bracket_oneZero_conj_eq [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j : ι) :
    (projOneZero h.isComplex ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆ :
      ℂ ⊗[ℝ] L) = ∑ k : ι, star (structD h e k j i) • (e k : ℂ ⊗[ℝ] L) := by
  have hsum := congrArg (fun Z : oneZeroSpace h.isComplex ↦ (Z : ℂ ⊗[ℝ] L))
    (e.sum_repr (projOneZero h.isComplex ⁅(e i : ℂ ⊗[ℝ] L),
      TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆)).symm
  rw [coe_sum_oneZero] at hsum; simpa [structD_def, SetLike.val_smul] using hsum

private theorem projZeroOne_bracket_oneZero_conj_eq [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j : ι) :
    (projZeroOne h.isComplex ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆ :
      ℂ ⊗[ℝ] L) = -∑ k : ι, structD h e k i j • TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L) := by
  have hc := congrArg (TauCeti.tmulConj L) (projOneZero_conj_coe h.isComplex
    ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆)
  rw [TauCeti.tmulConj_tmulConj] at hc
  have hconj : TauCeti.tmulConj L ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆ =
      -⁅(e j : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e i : ℂ ⊗[ℝ] L)⁆ := by
    rw [LieAlgebra.tmulConj_lie, TauCeti.tmulConj_tmulConj, ← lie_skew]
  rw [← hc, hconj, map_neg, Submodule.coe_neg, map_neg,
    projOneZero_bracket_oneZero_conj_eq h e j i, map_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smulₛₗ, starRingEnd_apply, star_star]

/-- Expansion of `[e_i, \bar{e}_j]` in a `(1,0)` frame `e`:
`[e_i, \bar{e}_j] = ∑_k (\overline{D_{kj}^i} e_k - D_{ki}^j \bar{e}_k)`. -/
theorem bracket_oneZero_conj_basis [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j : ι) :
    ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆ =
      ∑ k : ι, (star (structD h e k j i) • (e k : ℂ ⊗[ℝ] L) -
        structD h e k i j • TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L)) := by
  rw [← projOneZero_add_projZeroOne h.isComplex
      ⁅(e i : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e j : ℂ ⊗[ℝ] L)⁆,
    projOneZero_bracket_oneZero_conj_eq, projZeroOne_bracket_oneZero_conj_eq, ← sub_eq_add_neg,
    Finset.sum_sub_distrib]

/-- The Hermitian metric matrix `ℋ_{ij} = h(e_i, e_j)` of a `(1,0)` basis `e`. -/
@[expose] noncomputable def metricMat (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ hermitianMetric h.isComplex g (e i) (e j)

@[simp, grind =] theorem metricMat_apply (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j : ι) :
    metricMat h e i j = hermitianMetric h.isComplex g (e i) (e j) := rfl

theorem metricMat_isHermitian (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : (metricMat h e).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, metricMat_apply]
  exact (hermitianMetric_conj_symm h.isSymm (e j) (e i)).symm

@[simp] theorem metricMat_conjTranspose (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : (metricMat h e)ᴴ = metricMat h e :=
  metricMat_isHermitian h e

theorem metricMat_posDef [Finite ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : (metricMat h e).PosDef := by
  classical
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (metricMat_isHermitian h e) fun x hx ↦ ?_
  let Z : oneZeroSpace h.isComplex := ∑ i : ι, star (x i) • e i
  have hZ : Z ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by
    have hi : e.coord i Z = 0 := by simp [h0]
    simp only [Z, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hi
    exact star_eq_zero.mp hi)
  have hdot : star x ⬝ᵥ (metricMat h e *ᵥ x) = hermitianMetric h.isComplex g Z Z := by
    change (∑ i : ι, star (x i) * ∑ j : ι, hermitianMetric h.isComplex g (e i) (e j) * x j) =
      hermitianMetric h.isComplex g (∑ i : ι, star (x i) • e i) (∑ j : ι, star (x j) • e j)
    rw [hermitianMetric_sum_left_finset]
    simp_rw [hermitianMetric_sum_right_finset, hermitianMetric_smul_left,
      hermitianMetric_smul_right, star_star, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, ← coe_normSqOneZero_eq_hermitianMetric h.isSymm Z, Complex.zero_lt_real]
  exact normSqOneZero_pos_of_ne_zero h hZ

theorem metricMat_isUnit [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : IsUnit (metricMat h e) :=
  (metricMat_posDef h e).isUnit

theorem metricMat_det_isUnit [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : IsUnit (metricMat h e).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (metricMat_isUnit h e)

theorem metricMat_transpose_posDef [Finite ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : (metricMat h e)ᵀ.PosDef := by
  have := Fintype.ofFinite ι; exact (metricMat_posDef h e).transpose

theorem metricMat_transpose_isUnit [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : IsUnit (metricMat h e)ᵀ :=
  (metricMat_transpose_posDef h e).isUnit

theorem metricMat_transpose_inv_posDef [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : ((metricMat h e)ᵀ⁻¹).PosDef :=
  (metricMat_transpose_posDef h e).inv

/-- The matrix `(𝒟_k)_{ij} = D_{ik}^j` associated to index `k`. -/
@[expose] noncomputable def dMat (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ structD h e i k j

@[simp, grind =] theorem dMat_apply (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k i j : ι) :
    dMat h e k i j = structD h e i k j := rfl

section ConnectionAndCurvatureMatrices

/-- Connection matrix `A_k = ℋ^{-T} 𝒟_k^T ℋ^T` of `∇_{e_k}` on `g^{1,0}`. -/
@[expose] noncomputable def connMatA [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) : Matrix ι ι ℂ :=
  ((metricMat h e)ᵀ)⁻¹ * (dMat h e k)ᵀ * (metricMat h e)ᵀ

/-- Connection matrix `B_k = -\overline{𝒟_k}` of `∇_{\bar{e}_k}` on `g^{1,0}`. -/
@[expose] noncomputable def connMatB (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) : Matrix ι ι ℂ :=
  -((dMat h e k).map star)

theorem connMatA_def [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) :
    connMatA h e k = ((metricMat h e)ᵀ)⁻¹ * (dMat h e k)ᵀ * (metricMat h e)ᵀ := rfl

theorem connMatB_def (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) :
    connMatB h e k = -((dMat h e k).map star) := rfl

@[simp, grind =] theorem connMatB_apply (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k i j : ι) :
    connMatB h e k i j = -star (structD h e i k j) := rfl

/-- Curvature matrix `R_{k\bar\ell}` of `chernCurvOp h (e k) (e l)` in basis `e`. -/
@[expose] noncomputable def curvMat [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k l : ι) : Matrix ι ι ℂ :=
  connMatA h e k * connMatB h e l - connMatB h e l * connMatA h e k -
    ∑ p : ι, star (structD h e p l k) • connMatA h e p +
    ∑ p : ι, structD h e p k l • connMatB h e p

theorem curvMat_def [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k l : ι) :
    curvMat h e k l = connMatA h e k * connMatB h e l - connMatB h e l * connMatA h e k -
      ∑ p : ι, star (structD h e p l k) • connMatA h e p +
      ∑ p : ι, structD h e p k l • connMatB h e p := rfl

variable [FiniteDimensional ℝ L]

theorem repr_chernConnOneZero_conj_basis (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k i j : ι) :
    e.repr (chernConnOneZero h (TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L)) (e j)) i =
      connMatB h e k i j := by
  rw [chernConnOneZero_conj_apply h ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr (e k).2) (e j),
    ← lie_skew (TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L)) (e j : ℂ ⊗[ℝ] L), map_neg, map_neg,
    Finsupp.neg_apply, connMatB_apply, structD_def, star_star]

theorem toMatrix_chernConnOneZero_conj_basis [Fintype ι] [DecidableEq ι]
    (h : IsHermitianLieAlgebra J g) (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) :
    LinearMap.toMatrix e e (chernConnOneZero h (TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L))) =
      connMatB h e k := by ext i j; rw [LinearMap.toMatrix_apply, repr_chernConnOneZero_conj_basis]

theorem toMatrix_chernConnOneZero_basis [Fintype ι] [DecidableEq ι]
    (h : IsHermitianLieAlgebra J g) (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k : ι) :
    LinearMap.toMatrix e e (chernConnOneZero h (e k : ℂ ⊗[ℝ] L)) = connMatA h e k := by
  let A : Matrix ι ι ℂ := LinearMap.toMatrix e e (chernConnOneZero h (e k : ℂ ⊗[ℝ] L))
  have hmul : (metricMat h e)ᵀ * A = (dMat h e k)ᵀ * (metricMat h e)ᵀ := by
    ext p j
    have hL : hermitianMetric h.isComplex g (chernConnOneZero h (e k : ℂ ⊗[ℝ] L) (e j)) (e p) =
        ((metricMat h e)ᵀ * A) p j := by
      (conv_lhs => rw [← e.sum_repr (chernConnOneZero h (e k : ℂ ⊗[ℝ] L) (e j))])
      simp only [hermitianMetric_sum_left_finset, hermitianMetric_smul_left, Matrix.mul_apply,
        Matrix.transpose_apply, metricMat_apply, A, LinearMap.toMatrix_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hR : -hermitianMetric h.isComplex g (e j) (projOneZero h.isComplex
          ⁅TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L), (e p : ℂ ⊗[ℝ] L)⁆) =
        ((dMat h e k)ᵀ * (metricMat h e)ᵀ) p j := by
      rw [← lie_skew (TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L)) (e p : ℂ ⊗[ℝ] L), map_neg,
        hermitianMetric_neg_right, neg_neg]
      (conv_lhs => rw [← e.sum_repr (projOneZero h.isComplex
        ⁅(e p : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L)⁆)])
      simp only [hermitianMetric_sum_right_finset, hermitianMetric_smul_right, Matrix.mul_apply,
        Matrix.transpose_apply, dMat_apply, metricMat_apply, structD_def]
    rw [← hL, ← hR, hermitianMetric_chernConnOneZero_left h (e k) (e j) (e p)]
  have hu : IsUnit (metricMat h e)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (metricMat_transpose_isUnit h e)
  calc A = (((metricMat h e)ᵀ)⁻¹ * (metricMat h e)ᵀ) * A := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = ((metricMat h e)ᵀ)⁻¹ * ((metricMat h e)ᵀ * A) := Matrix.mul_assoc _ _ _
    _ = connMatA h e k := by rw [hmul, connMatA_def, Matrix.mul_assoc]

theorem repr_chernConnOneZero_basis [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k i j : ι) :
    e.repr (chernConnOneZero h (e k : ℂ ⊗[ℝ] L) (e j)) i = connMatA h e k i j := by
  rw [← LinearMap.toMatrix_apply e e, toMatrix_chernConnOneZero_basis]

theorem toMatrix_chernCurvOp_basis [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k l : ι) :
    LinearMap.toMatrix e e (chernCurvOp h (e k) (e l)) = curvMat h e k l := by
  have hOp : chernCurvOp h (e k) (e l) =
      chernConnOneZero h (e k : ℂ ⊗[ℝ] L) ∘ₗ
        chernConnOneZero h (TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)) -
      chernConnOneZero h (TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)) ∘ₗ
        chernConnOneZero h (e k : ℂ ⊗[ℝ] L) -
      chernConnOneZero h ⁅(e k : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆ := rfl
  have hbr : chernConnOneZero h ⁅(e k : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆ =
      ∑ p : ι, star (structD h e p l k) • chernConnOneZero h (e p : ℂ ⊗[ℝ] L) -
      ∑ p : ι, structD h e p k l • chernConnOneZero h (TauCeti.tmulConj L (e p : ℂ ⊗[ℝ] L)) := by
    rw [bracket_oneZero_conj_basis h e k l, Finset.sum_sub_distrib, map_sub, map_sum, map_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _
  rw [hOp, hbr, sub_sub_eq_add_sub, add_sub_assoc]
  simp only [map_sub, map_add, map_sum, map_smul]
  rw [LinearMap.toMatrix_comp e e e, LinearMap.toMatrix_comp e e e]
  simp only [toMatrix_chernConnOneZero_basis, toMatrix_chernConnOneZero_conj_basis]
  rw [curvMat_def]; abel_nf

theorem repr_chernCurvOp_basis [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (k l i j : ι) :
    e.repr (chernCurvOp h (e k) (e l) (e j)) i = curvMat h e k l i j := by
  rw [← LinearMap.toMatrix_apply e e, toMatrix_chernCurvOp_basis]

theorem chernCurv4_basis [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j k l : ι) :
    chernCurv4 h (e i) (e j) (e k) (e l) = ((metricMat h e)ᵀ * curvMat h e i j) l k := by
  rw [chernCurv4_def, ← e.sum_repr (chernCurvOp h (e i) (e j) (e k))]
  simp only [hermitianMetric_sum_left_finset, hermitianMetric_smul_left, repr_chernCurvOp_basis,
    Matrix.mul_apply, Matrix.transpose_apply, metricMat_apply]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

/-- Chern curvature components in a unitary `(1,0)` frame (`metricMat h e = 1`). -/
theorem chernCurv4_unitary [Fintype ι] [DecidableEq ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (hu : metricMat h e = 1) (i j k l : ι) :
    chernCurv4 h (e i) (e j) (e k) (e l) =
      ∑ s : ι, (structD h e k i s * star (structD h e l j s) -
        structD h e s i l * star (structD h e s j k) -
        structD h e s i j * star (structD h e l s k) -
        star (structD h e s j i) * structD h e k s l) := by
  have hconnA : ∀ p, connMatA h e p = (dMat h e p)ᵀ := fun p ↦ by simp [connMatA_def, hu]
  rw [chernCurv4_basis, hu, Matrix.transpose_one, Matrix.one_mul, curvMat_def]
  simp only [hconnA, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dMat_apply, connMatB_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

end ConnectionAndCurvatureMatrices

private lemma coe_basis_repr [Fintype ι]
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J}
    (e : Module.Basis ι ℂ (oneZeroSpace hJ)) (Z : oneZeroSpace hJ) :
    (Z : ℂ ⊗[ℝ] L) = ∑ s : ι, e.repr Z s • (e s : ℂ ⊗[ℝ] L) := by
  have hsum := congrArg (fun W : oneZeroSpace hJ ↦ (W : ℂ ⊗[ℝ] L)) (e.sum_repr Z).symm
  rw [coe_sum_oneZero] at hsum; simpa [SetLike.val_smul] using hsum

private lemma projZeroOne_coe_eq_conj
    {hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J} (u : ℂ ⊗[ℝ] L) :
    (projZeroOne hJ u : ℂ ⊗[ℝ] L) =
      TauCeti.tmulConj L (projOneZero hJ (TauCeti.tmulConj L u) : ℂ ⊗[ℝ] L) := by
  have hp := congrArg (TauCeti.tmulConj L) (projOneZero_conj_coe hJ u)
  simpa [TauCeti.tmulConj_tmulConj] using hp.symm

private lemma double_oneZero_conj_bracket [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i k l : ι) :
    ⁅⁅(e i : ℂ ⊗[ℝ] L), (e k : ℂ ⊗[ℝ] L)⁆, TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆ =
      ∑ r : ι, structC h e i k r •
        ⁅(e r : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆ := by
  rw [bracket_oneZero_basis h e i k, sum_lie_finset]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← lie_skew _ (TauCeti.tmulConj L _), ← LieAlgebra.ad_apply ℂ (ℂ ⊗[ℝ] L), map_smul,
    LieAlgebra.ad_apply, ← smul_neg, ← lie_skew]; rw [neg_neg]

/-- Jacobi identity for `[e_i, e_k, \bar{e}_\ell]` projected onto `\bar{e}_j`. -/
theorem jacobi_eq6 [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j k l : ι) :
    ∑ r : ι, (structC h e i k r * structD h e j r l + structD h e j i r * structD h e r k l -
      structD h e j k r * structD h e r i l) = 0 := by
  classical
  let X : ℂ ⊗[ℝ] L := (e i : ℂ ⊗[ℝ] L); let Y : ℂ ⊗[ℝ] L := (e k : ℂ ⊗[ℝ] L)
  let Z : ℂ ⊗[ℝ] L := TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)
  have hjac : ⁅X, ⁅Y, Z⁆⁆ - ⁅Y, ⁅X, Z⁆⁆ - ⁅⁅X, Y⁆, Z⁆ = 0 := by rw [leibniz_lie X Y Z]; abel
  have hc_conj : ∀ a b : ι, star (e.repr (projOneZero h.isComplex (TauCeti.tmulConj L
      ⁅(e a : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e b : ℂ ⊗[ℝ] L)⁆)) j) = -structD h e j a b := by
    intro a b
    have hsub : projOneZero h.isComplex (TauCeti.tmulConj L
        ⁅(e a : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e b : ℂ ⊗[ℝ] L)⁆) =
        -∑ r : ι, star (structD h e r a b) • e r := Subtype.ext (by
      rw [projOneZero_conj_coe, projZeroOne_bracket_oneZero_conj_eq h e a b, map_neg, map_sum,
        Submodule.coe_neg, coe_sum_oneZero, neg_inj]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [map_smulₛₗ, starRingEnd_apply, TauCeti.tmulConj_tmulConj, SetLike.val_smul])
    rw [hsub, map_neg, Finsupp.neg_apply]
    change -star ((e.coord j) (∑ r : ι, star (structD h e r a b) • e r)) = -structD h e j a b
    simp [map_sum, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hXY : e.repr (projOneZero h.isComplex (TauCeti.tmulConj L ⁅⁅X, Y⁆, Z⁆)) j =
      -star (∑ r : ι, structC h e i k r * structD h e j r l) := by
    change (e.coord j) (projOneZero h.isComplex (TauCeti.tmulConj L ⁅⁅X, Y⁆, Z⁆)) = _
    rw [show ⁅⁅X, Y⁆, Z⁆ = _ from double_oneZero_conj_bracket h e i k l, map_sum, map_sum, map_sum]
    have hs : ∀ r : ι, projOneZero h.isComplex (TauCeti.tmulConj L
        (structC h e i k r • ⁅(e r : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆)) =
        star (structC h e i k r) • projOneZero h.isComplex (TauCeti.tmulConj L
          ⁅(e r : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆) := fun r ↦ by
      rw [map_smulₛₗ, map_smul]; rfl
    simp only [hs, map_smul, Module.Basis.coord_apply, smul_eq_mul, star_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hc := congrArg star (hc_conj r l); simp only [star_star, star_neg] at hc
      rw [hc, star_mul']; ring
  have h_nested : ∀ a b : ι,
      e.repr (projOneZero h.isComplex (TauCeti.tmulConj L
        ⁅(e a : ℂ ⊗[ℝ] L), ⁅(e b : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆⁆)) j =
      star (∑ r : ι, structD h e j a r * structD h e r b l) := fun a b ↦ by
    change (e.coord j) _ = _
    rw [bracket_oneZero_conj_basis h e b l]
    change (e.coord j) (projOneZero h.isComplex (TauCeti.tmulConj L
      (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e a : ℂ ⊗[ℝ] L) (∑ k : ι, _)))) = _
    rw [map_sum (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e a : ℂ ⊗[ℝ] L)), map_sum, map_sum, map_sum]
    have hterm : ∀ r : ι, projOneZero h.isComplex (TauCeti.tmulConj L
        (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e a : ℂ ⊗[ℝ] L)
          (star (structD h e r l b) • (e r : ℂ ⊗[ℝ] L) -
            structD h e r b l • TauCeti.tmulConj L (e r : ℂ ⊗[ℝ] L)))) =
        -(star (structD h e r b l) • projOneZero h.isComplex (TauCeti.tmulConj L
          ⁅(e a : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e r : ℂ ⊗[ℝ] L)⁆)) := fun r ↦ by
      rw [LieAlgebra.ad_apply]
      simp only [lie_sub, lie_smul, map_sub, map_smulₛₗ]
      rw [projOneZero_zeroOne h.isComplex ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr
        ((oneZeroSpace h.isComplex).lie_mem (e a).2 (e r).2)), smul_zero, zero_sub,
        starRingEnd_apply]; rfl
    simp only [hterm, map_neg, map_smul, Module.Basis.coord_apply, smul_eq_mul, star_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hc := congrArg star (hc_conj a r); simp only [star_star, star_neg] at hc
      rw [hc, star_mul']; ring
  have htotal : e.repr (projOneZero h.isComplex (TauCeti.tmulConj L
      (⁅X, ⁅Y, Z⁆⁆ - ⁅Y, ⁅X, Z⁆⁆ - ⁅⁅X, Y⁆, Z⁆))) j =
      star (∑ r : ι, (structC h e i k r * structD h e j r l +
        structD h e j i r * structD h e r k l - structD h e j k r * structD h e r i l)) := by
    rw [map_sub, map_sub, map_sub, map_sub, map_sub, map_sub, Finsupp.sub_apply,
      Finsupp.sub_apply, h_nested i k, h_nested k i, hXY]
    simp only [star_sub, star_add, star_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  rw [hjac, map_zero, map_zero, map_zero, Finsupp.zero_apply] at htotal
  simpa using congrArg star htotal.symm

/-- Repaired Jacobi identity for `[e_i, e_k, \bar{e}_\ell]` projected onto `e_j`. -/
theorem jacobi_eq7_repaired [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i j k l : ι) :
    ∑ r : ι, (structC h e i k r * star (structD h e j l r) -
      structC h e r k j * star (structD h e r l i) +
      structC h e r i j * star (structD h e r l k) -
      structD h e r i l * star (structD h e j r k) +
      structD h e r k l * star (structD h e j r i)) = 0 := by
  classical
  let X : ℂ ⊗[ℝ] L := (e i : ℂ ⊗[ℝ] L); let Y : ℂ ⊗[ℝ] L := (e k : ℂ ⊗[ℝ] L)
  let Z : ℂ ⊗[ℝ] L := TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)
  have hjac : ⁅⁅X, Y⁆, Z⁆ - ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅X, Z⁆⁆ = 0 := by rw [leibniz_lie X Y Z]; abel
  have hd : ∀ x y z : ι, e.repr (projOneZero h.isComplex
        ⁅(e x : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e y : ℂ ⊗[ℝ] L)⁆) z =
      star (structD h e z y x) := fun x y z ↦ by rw [structD_def, star_star]
  have hXY : e.repr (projOneZero h.isComplex ⁅⁅X, Y⁆, Z⁆) j =
      ∑ r : ι, structC h e i k r * star (structD h e j l r) := by
    change (e.coord j) _ = _
    rw [show ⁅⁅X, Y⁆, Z⁆ = _ from double_oneZero_conj_bracket h e i k l, map_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [map_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply, hd r l j]
  have h_nested : ∀ a b : ι,
      e.repr (projOneZero h.isComplex
        ⁅(e a : ℂ ⊗[ℝ] L), ⁅(e b : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (e l : ℂ ⊗[ℝ] L)⁆⁆) j =
      ∑ r : ι, (-(structC h e r a j * star (structD h e r l b)) -
        structD h e r b l * star (structD h e j r a)) := fun a b ↦ by
    change (e.coord j) _ = _
    rw [bracket_oneZero_conj_basis h e b l]
    change (e.coord j) (projOneZero h.isComplex
      (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e a : ℂ ⊗[ℝ] L) (∑ k : ι, _))) = _
    rw [map_sum (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e a : ℂ ⊗[ℝ] L)), map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [LieAlgebra.ad_apply, lie_sub, lie_smul, lie_smul, map_sub, map_sub, map_smul, map_smul,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.coord_apply]
    have h10 : e.repr (projOneZero h.isComplex ⁅(e a : ℂ ⊗[ℝ] L), (e r : ℂ ⊗[ℝ] L)⁆) j =
        -structC h e r a j := by
      have hp : projOneZero h.isComplex ⁅(e a : ℂ ⊗[ℝ] L), (e r : ℂ ⊗[ℝ] L)⁆ = ⁅e a, e r⁆ :=
        Subtype.ext (projOneZero_of_mem h.isComplex (⁅e a, e r⁆).2)
      rw [hp, ← structC_def, structC_skew]
    rw [h10, hd a r j]; ring
  have htotal : e.repr (projOneZero h.isComplex (⁅⁅X, Y⁆, Z⁆ - ⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅X, Z⁆⁆)) j =
      ∑ r : ι, (structC h e i k r * star (structD h e j l r) -
        structC h e r k j * star (structD h e r l i) +
        structC h e r i j * star (structD h e r l k) -
        structD h e r i l * star (structD h e j r k) +
        structD h e r k l * star (structD h e j r i)) := by
    rw [map_add, map_sub, map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply, hXY,
      h_nested i k, h_nested k i]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hjac, map_zero, map_zero, Finsupp.zero_apply] at htotal; exact htotal.symm

/-- Combined `ℂ`-basis `{e_s} ∪ {\bar{e}_s}` of `ℂ ⊗[ℝ] L` from a `(1,0)` basis `e`. -/
private noncomputable def complexSplitBasis [Fintype ι] (h : IsHermitianLieAlgebra J g)
    (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) : Module.Basis (ι ⊕ ι) ℂ (ℂ ⊗[ℝ] L) :=
  Module.Basis.mk
    (v := Sum.elim (fun s ↦ (e s : ℂ ⊗[ℝ] L)) (fun s ↦ TauCeti.tmulConj L (e s : ℂ ⊗[ℝ] L)))
    (by
      classical
      rw [Fintype.linearIndependent_iff]; intro c hc p
      have hc' : (∑ s : ι, c (Sum.inl s) • (e s : ℂ ⊗[ℝ] L)) +
          (∑ s : ι, c (Sum.inr s) • TauCeti.tmulConj L (e s : ℂ ⊗[ℝ] L)) = 0 := by
        simpa [Fintype.sum_sum_type] using hc
      have h10 : ∑ s : ι, c (Sum.inl s) • (e s : ℂ ⊗[ℝ] L) = 0 :=
        Submodule.disjoint_def.mp (isCompl_oneZeroSpace_zeroOneSpace h.isComplex).disjoint _
          (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (e s).2) (by
            rw [eq_neg_of_add_eq_zero_left hc']
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun s _ ↦
              Submodule.smul_mem _ _ ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr (e s).2)))
      have h01 : ∑ s : ι, c (Sum.inr s) • TauCeti.tmulConj L (e s : ℂ ⊗[ℝ] L) = 0 := by
        rwa [h10, zero_add] at hc'
      rcases p with s | s
      · have hsub : ∑ k : ι, c (Sum.inl k) • e k = 0 := Subtype.ext (by
          simpa [coe_sum_oneZero, SetLike.val_smul] using h10)
        simpa [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply] using congrArg (fun Z ↦ e.coord s Z) hsub
      · have hconj := congrArg (TauCeti.tmulConj L) h01
        simp only [map_sum, map_smulₛₗ, starRingEnd_apply, TauCeti.tmulConj_tmulConj,
          map_zero] at hconj
        have hsub : ∑ k : ι, star (c (Sum.inr k)) • e k = 0 := Subtype.ext (by
          simpa [coe_sum_oneZero, SetLike.val_smul] using hconj)
        exact star_eq_zero.mp (by
          simpa [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply] using congrArg (fun Z ↦ e.coord s Z) hsub))
    (by
      intro u _; rw [← projOneZero_add_projZeroOne h.isComplex u]
      refine Submodule.add_mem _ ?_ ?_
      · rw [coe_basis_repr e (projOneZero h.isComplex u)]
        exact Submodule.sum_mem _ fun s _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl s, rfl⟩)
      · rw [projZeroOne_coe_eq_conj u, coe_basis_repr e (projOneZero h.isComplex
          (TauCeti.tmulConj L u)), map_sum]
        refine Submodule.sum_mem _ fun s _ ↦ ?_
        rw [map_smulₛₗ, starRingEnd_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr s, rfl⟩))

private theorem trace_ad_complex_basis [Fintype ι]
    (h : IsHermitianLieAlgebra J g) (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) (i : ι) :
    LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e i : ℂ ⊗[ℝ] L)) =
      -∑ s : ι, (structC h e s i s + structD h e s i s) := by
  classical
  let bC := complexSplitBasis h e
  have hbC_inl : ∀ s : ι, bC (Sum.inl s) = (e s : ℂ ⊗[ℝ] L) := fun s ↦ by
    simp [bC, complexSplitBasis]
  have hbC_inr : ∀ s : ι, bC (Sum.inr s) = TauCeti.tmulConj L (e s : ℂ ⊗[ℝ] L) := fun s ↦ by
    simp [bC, complexSplitBasis]
  have h1 : ∀ s : ι, bC.repr ⁅(e i : ℂ ⊗[ℝ] L), bC (Sum.inl s)⁆ (Sum.inl s) =
      -structC h e s i s := fun s ↦ by
    rw [hbC_inl]
    have hbr : ⁅(e i : ℂ ⊗[ℝ] L), (e s : ℂ ⊗[ℝ] L)⁆ =
        ∑ k : ι, structC h e i s k • bC (Sum.inl k) := by
      rw [bracket_oneZero_basis h e i s]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hbC_inl]
    change (bC.coord (Sum.inl s)) ⁅(e i : ℂ ⊗[ℝ] L), (e s : ℂ ⊗[ℝ] L)⁆ = _
    rw [hbr, map_sum]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ← structC_skew h e s i s]
  have h2 : ∀ s : ι, bC.repr ⁅(e i : ℂ ⊗[ℝ] L), bC (Sum.inr s)⁆ (Sum.inr s) =
      -structD h e s i s := fun s ↦ by
    change (bC.coord (Sum.inr s)) ⁅(e i : ℂ ⊗[ℝ] L), bC (Sum.inr s)⁆ = _
    rw [hbC_inr, bracket_oneZero_conj_basis h e i s, map_sum]
    have hterm : ∀ k : ι, bC.coord (Sum.inr s) (star (structD h e k s i) • (e k : ℂ ⊗[ℝ] L) -
        structD h e k i s • TauCeti.tmulConj L (e k : ℂ ⊗[ℝ] L)) =
        if k = s then -structD h e s i s else 0 := fun k ↦ by
      rw [map_sub, map_smul, map_smul, Module.Basis.coord_apply, Module.Basis.coord_apply,
        ← hbC_inr k, ← hbC_inl k, Module.Basis.repr_self, Module.Basis.repr_self]
      split_ifs with hk <;> simp [hk]
    exact (Finset.sum_congr rfl fun k _ ↦ hterm k).trans (by simp)
  rw [LinearMap.trace_eq_matrix_trace ℂ bC, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, LinearMap.toMatrix_apply,
    LieAlgebra.ad_apply, h1, h2, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- Unimodularity of `(L, J, g)` is equivalent to `∑_s (C_{si}^s + D_{si}^s) = 0` for all `i`. -/
theorem isUnimodular_iff_sum_structC_add_structD [FiniteDimensional ℝ L] [Fintype ι]
    (h : IsHermitianLieAlgebra J g) (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex)) :
    LieAlgebra.IsUnimodular ℝ L ↔
      ∀ i : ι, ∑ s : ι, (structC h e s i s + structD h e s i s) = 0 := by
  have htr_base : ∀ x : L, LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) =
      (LieAlgebra.traceAd ℝ L x : ℂ) := fun x ↦ by
    have h_ad : LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) =
        (LieAlgebra.ad ℝ L x).baseChange ℂ := LinearMap.ext fun y ↦ by
      induction y using TensorProduct.inductionOn with
      | tmul c v => simp [LieAlgebra.ad_apply, LinearMap.baseChange_tmul,
          LieAlgebra.ExtendScalars.bracket_tmul]
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [LieAlgebra.traceAd_apply, LieAlgebra.traceAd_apply, h_ad, LinearMap.trace_baseChange]; rfl
  have htrC_conj : ∀ Z : ℂ ⊗[ℝ] L, LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) (TauCeti.tmulConj L Z) =
      star (LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) Z) := fun Z ↦ by
    obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul Z
    simp only [map_add, TauCeti.tmulConj_tmul, map_one, Complex.conj_I, TensorProduct.neg_tmul]
    rw [show Complex.I ⊗ₜ[ℝ] y = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] y) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_neg, map_smul, smul_eq_mul, htr_base x, htr_base y]; simp [Complex.conj_I]
  rw [LieAlgebra.isUnimodular_iff]
  refine ⟨fun hunim i ↦ ?_, fun hsum x ↦ ?_⟩
  · have hZ : ∀ u : ℂ ⊗[ℝ] L, LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) u = 0 := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul c x =>
        rw [show (c ⊗ₜ[ℝ] x) = c • ((1 : ℂ) ⊗ₜ[ℝ] x) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, htr_base x, LieAlgebra.traceAd_apply, hunim x, Complex.ofReal_zero, smul_zero]
      | add u₁ u₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    have h0 := hZ (e i : ℂ ⊗[ℝ] L)
    rwa [LieAlgebra.traceAd_apply, trace_ad_complex_basis h e i, neg_eq_zero] at h0
  · have htr_e : ∀ i : ι, LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) (e i : ℂ ⊗[ℝ] L) = 0 := fun i ↦ by
      rw [LieAlgebra.traceAd_apply, trace_ad_complex_basis h e i, hsum i, neg_zero]
    have htr_part : ∀ Z : oneZeroSpace h.isComplex,
        LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) (Z : ℂ ⊗[ℝ] L) = 0 := fun Z ↦ by
      rw [coe_basis_repr e Z, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, htr_e i, smul_zero]
    have htr_all : ∀ u : ℂ ⊗[ℝ] L, LieAlgebra.traceAd ℂ (ℂ ⊗[ℝ] L) u = 0 := fun u ↦ by
      rw [← projOneZero_add_projZeroOne h.isComplex u, map_add,
        htr_part (projOneZero h.isComplex u), projZeroOne_coe_eq_conj u, htrC_conj,
        htr_part (projOneZero h.isComplex (TauCeti.tmulConj L u)), star_zero, add_zero]
    have hcx := htr_all ((1 : ℂ) ⊗ₜ[ℝ] x)
    rwa [htr_base x, Complex.ofReal_eq_zero, LieAlgebra.traceAd_apply] at hcx

end FrameFormalism

/-! ### 2. Two-Step Solvability and the 6D Counterexample to Literal Eq. (7) -/

/-- A real Lie algebra `L` is two-step solvable if its derived ideal `[L, L]` is abelian. -/
@[expose] def IsTwoStepSolvable (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1)

theorem isTwoStepSolvable_def (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    IsTwoStepSolvable L = IsLieAbelian (LieAlgebra.derivedSeries ℝ L 1) := rfl

@[simp, grind =]
theorem isTwoStepSolvable_iff_derivedSeries_two_eq_bot (L : Type*)
    [LieRing L] [LieAlgebra ℝ L] :
    IsTwoStepSolvable L ↔ LieAlgebra.derivedSeries ℝ L 2 = ⊥ :=
  LieAlgebra.abelian_iff_derived_succ_eq_bot ⊤ 1

section CounterexampleEq7

/-- The literal printed Jacobi expression using `C_{ik}^r \overline{D_{r\ell}^j}` in the first
summand instead of `C_{ik}^r \overline{D_{j\ell}^r}`. -/
@[expose] noncomputable def literalEq7 {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {ι : Type*} [Fintype ι]
    (h : IsHermitianLieAlgebra J g) (e : Module.Basis ι ℂ (oneZeroSpace h.isComplex))
    (i j k l : ι) : ℂ :=
  ∑ r : ι, (structC h e i k r * star (structD h e r l j) -
    structC h e r k j * star (structD h e r l i) +
    structC h e r i j * star (structD h e r l k) -
    structD h e r i l * star (structD h e j r k) +
    structD h e r k l * star (structD h e j r i))

/-- Explicit 6-dimensional real Lie algebra `ℂ³` with Lie bracket
`[(a₁, a₂, a₃), (b₁, b₂, b₃)] = (0, 0, Re(a₁) b₂ - Re(b₁) a₂)`. -/
@[ext]
structure Counterex6D where
  /-- First complex coordinate. -/
  z₁ : ℂ
  /-- Second complex coordinate. -/
  z₂ : ℂ
  /-- Third complex coordinate (center / derived subalgebra). -/
  z₃ : ℂ

/-- Coordinatewise additive commutative group structure on `Counterex6D`. -/
@[expose, instance_reducible]
def Counterex6D.addCommGroup : AddCommGroup Counterex6D :=
  let : Zero Counterex6D := ⟨⟨0, 0, 0⟩⟩
  let : Add Counterex6D := ⟨fun a b ↦ ⟨a.z₁ + b.z₁, a.z₂ + b.z₂, a.z₃ + b.z₃⟩⟩
  let : Neg Counterex6D := ⟨fun a ↦ ⟨-a.z₁, -a.z₂, -a.z₃⟩⟩
  let : Sub Counterex6D := ⟨fun a b ↦ ⟨a.z₁ - b.z₁, a.z₂ - b.z₂, a.z₃ - b.z₃⟩⟩
  let : SMul ℕ Counterex6D := ⟨fun n a ↦ ⟨n • a.z₁, n • a.z₂, n • a.z₃⟩⟩
  let : SMul ℤ Counterex6D := ⟨fun z a ↦ ⟨z • a.z₁, z • a.z₂, z • a.z₃⟩⟩
  (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl :
      Function.Injective (fun a : Counterex6D ↦ (a.z₁, a.z₂, a.z₃))).addCommGroup
    (fun a ↦ (a.z₁, a.z₂, a.z₃)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : LieRing Counterex6D :=
  let := Counterex6D.addCommGroup
  { toAddCommGroup := Counterex6D.addCommGroup
    bracket := fun a b ↦ ⟨0, 0, (a.z₁.re : ℂ) * b.z₂ - (b.z₁.re : ℂ) * a.z₂⟩
    add_lie := fun a b c ↦ Counterex6D.ext (by change (0 : ℂ) = 0 + 0; ring)
      (by change (0 : ℂ) = 0 + 0; ring)
      (by change ((a.z₁ + b.z₁).re : ℂ) * c.z₂ - (c.z₁.re : ℂ) * (a.z₂ + b.z₂) =
            ((a.z₁.re : ℂ) * c.z₂ - (c.z₁.re : ℂ) * a.z₂) +
              ((b.z₁.re : ℂ) * c.z₂ - (c.z₁.re : ℂ) * b.z₂); simp; ring)
    lie_add := fun a b c ↦ Counterex6D.ext (by change (0 : ℂ) = 0 + 0; ring)
      (by change (0 : ℂ) = 0 + 0; ring)
      (by change (a.z₁.re : ℂ) * (b.z₂ + c.z₂) - ((b.z₁ + c.z₁).re : ℂ) * a.z₂ =
            ((a.z₁.re : ℂ) * b.z₂ - (b.z₁.re : ℂ) * a.z₂) +
              ((a.z₁.re : ℂ) * c.z₂ - (c.z₁.re : ℂ) * a.z₂); simp; ring)
    lie_self := fun _ ↦ Counterex6D.ext rfl rfl (sub_self _)
    leibniz_lie := fun a b c ↦ Counterex6D.ext (by change (0 : ℂ) = 0 + 0; ring)
      (by change (0 : ℂ) = 0 + 0; ring) (by
        change (a.z₁.re : ℂ) * 0 - ((0 : ℂ).re : ℂ) * a.z₂ =
          ((0 : ℂ).re : ℂ) * c.z₂ - (c.z₁.re : ℂ) * 0 +
            ((b.z₁.re : ℂ) * 0 - ((0 : ℂ).re : ℂ) * b.z₂); simp) }

@[simp] lemma Counterex6D.zero_z₁ : (0 : Counterex6D).z₁ = 0 := rfl
@[simp] lemma Counterex6D.zero_z₂ : (0 : Counterex6D).z₂ = 0 := rfl
@[simp] lemma Counterex6D.zero_z₃ : (0 : Counterex6D).z₃ = 0 := rfl
@[simp] lemma Counterex6D.add_z₁ (a b : Counterex6D) : (a + b).z₁ = a.z₁ + b.z₁ := rfl
@[simp] lemma Counterex6D.add_z₂ (a b : Counterex6D) : (a + b).z₂ = a.z₂ + b.z₂ := rfl
@[simp] lemma Counterex6D.add_z₃ (a b : Counterex6D) : (a + b).z₃ = a.z₃ + b.z₃ := rfl
@[simp] lemma Counterex6D.sub_z₁ (a b : Counterex6D) : (a - b).z₁ = a.z₁ - b.z₁ := rfl
@[simp] lemma Counterex6D.sub_z₂ (a b : Counterex6D) : (a - b).z₂ = a.z₂ - b.z₂ := rfl
@[simp] lemma Counterex6D.sub_z₃ (a b : Counterex6D) : (a - b).z₃ = a.z₃ - b.z₃ := rfl
@[simp] lemma Counterex6D.neg_z₁ (a : Counterex6D) : (-a).z₁ = -a.z₁ := rfl
@[simp] lemma Counterex6D.neg_z₂ (a : Counterex6D) : (-a).z₂ = -a.z₂ := rfl
@[simp] lemma Counterex6D.neg_z₃ (a : Counterex6D) : (-a).z₃ = -a.z₃ := rfl
@[simp] lemma Counterex6D.bracket_z₁ (a b : Counterex6D) : ⁅a, b⁆.z₁ = 0 := rfl
@[simp] lemma Counterex6D.bracket_z₂ (a b : Counterex6D) : ⁅a, b⁆.z₂ = 0 := rfl
@[simp] lemma Counterex6D.bracket_z₃ (a b : Counterex6D) :
    ⁅a, b⁆.z₃ = (a.z₁.re : ℂ) * b.z₂ - (b.z₁.re : ℂ) * a.z₂ := rfl

instance : LieAlgebra ℝ Counterex6D where
  smul r a := ⟨(r : ℂ) * a.z₁, (r : ℂ) * a.z₂, (r : ℂ) * a.z₃⟩
  one_smul _ := by ext <;> change ((1 : ℝ) : ℂ) * _ = _ <;> simp
  mul_smul r s _ := by
    ext <;> change ((r * s : ℝ) : ℂ) * _ = (r : ℂ) * ((s : ℂ) * _) <;> push_cast <;> ring
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul r s _ := by
    ext <;> change ((r + s : ℝ) : ℂ) * _ = (r : ℂ) * _ + (s : ℂ) * _ <;> push_cast <;> ring
  zero_smul _ := by ext <;> change ((0 : ℝ) : ℂ) * _ = 0 <;> simp
  lie_smul r a b := Counterex6D.ext (by change (0 : ℂ) = (r : ℂ) * 0; ring)
    (by change (0 : ℂ) = (r : ℂ) * 0; ring) (by
      change (a.z₁.re : ℂ) * ((r : ℂ) * b.z₂) - ((r : ℂ) * b.z₁).re * a.z₂ =
        (r : ℂ) * ((a.z₁.re : ℂ) * b.z₂ - (b.z₁.re : ℂ) * a.z₂)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.ofReal_mul]; ring)

@[simp] lemma Counterex6D.smul_z₁ (r : ℝ) (a : Counterex6D) : (r • a).z₁ = (r : ℂ) * a.z₁ := rfl
@[simp] lemma Counterex6D.smul_z₂ (r : ℝ) (a : Counterex6D) : (r • a).z₂ = (r : ℂ) * a.z₂ := rfl
@[simp] lemma Counterex6D.smul_z₃ (r : ℝ) (a : Counterex6D) : (r • a).z₃ = (r : ℂ) * a.z₃ := rfl

/-- Real linear equivalence `Counterex6D ≃ₗ[ℝ] ℂ × ℂ × ℂ`. -/
@[expose] def counterex6DLinearEquiv : Counterex6D ≃ₗ[ℝ] ℂ × ℂ × ℂ where
  toFun a := (a.z₁, a.z₂, a.z₃); map_add' _ _ := rfl
  map_smul' _ _ := by ext <;> simp [Complex.real_smul]
  invFun p := ⟨p.1, p.2.1, p.2.2⟩; left_inv _ := rfl; right_inv _ := rfl

instance : FiniteDimensional ℝ Counterex6D := Module.Finite.equiv counterex6DLinearEquiv.symm

/-- `Counterex6D` has real dimension `6`. -/
theorem finrank_counterex6D : Module.finrank ℝ Counterex6D = 6 := by
  rw [counterex6DLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Complex.finrank_real_complex]

/-- `Counterex6D` is two-step solvable (in fact two-step nilpotent). -/
theorem isTwoStepSolvable_counterex6D : IsTwoStepSolvable Counterex6D := by
  rw [isTwoStepSolvable_def]
  have hmem : ∀ z ∈ LieAlgebra.derivedSeries ℝ Counterex6D 1, z.z₁ = 0 ∧ z.z₂ = 0 := by
    intro z hz
    replace hz : z ∈ Submodule.span ℝ {⁅u, v⁆ | (u : Counterex6D) (v : Counterex6D)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    induction hz using Submodule.span_induction with
    | mem _ h => obtain ⟨_, _, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ ha hb => exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
    | smul _ _ _ ha => exact ⟨by simp [ha.1], by simp [ha.2]⟩
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (by ext <;> simp [(hmem x hx).1, (hmem y hy).1])⟩

instance instIsUnimodularCounterex6D : LieAlgebra.IsUnimodular ℝ Counterex6D := by
  rw [LieAlgebra.isUnimodular_iff]; intro x
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, LinearMap.ext fun y ↦ ?_⟩).eq_zero
  rw [sq]; ext <;> simp

/-- The complex structure `J(z₁, z₂, z₃) = (i z₁, i z₂, i z₃)` on `Counterex6D`. -/
@[expose] def counterex6DJ : Module.End ℝ Counterex6D where
  toFun a := ⟨Complex.I * a.z₁, Complex.I * a.z₂, Complex.I * a.z₃⟩
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp] lemma counterex6DJ_z₁ (a : Counterex6D) : (counterex6DJ a).z₁ = Complex.I * a.z₁ := rfl
@[simp] lemma counterex6DJ_z₂ (a : Counterex6D) : (counterex6DJ a).z₂ = Complex.I * a.z₂ := rfl
@[simp] lemma counterex6DJ_z₃ (a : Counterex6D) : (counterex6DJ a).z₃ = Complex.I * a.z₃ := rfl

/-- The standard Euclidean inner product `g` on `Counterex6D`. -/
@[expose] def counterex6DG : LinearMap.BilinForm ℝ Counterex6D where
  toFun a :=
    { toFun := fun b ↦ (a.z₁.re * b.z₁.re + a.z₁.im * b.z₁.im) +
        (a.z₂.re * b.z₂.re + a.z₂.im * b.z₂.im) + (a.z₃.re * b.z₃.re + a.z₃.im * b.z₃.im)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; ring
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp; ring

@[simp] lemma counterex6DG_apply (a b : Counterex6D) : counterex6DG a b =
    (a.z₁.re * b.z₁.re + a.z₁.im * b.z₁.im) + (a.z₂.re * b.z₂.re + a.z₂.im * b.z₂.im) +
      (a.z₃.re * b.z₃.re + a.z₃.im * b.z₃.im) := rfl

/-- `(Counterex6D, counterex6DJ, counterex6DG)` is a Hermitian Lie algebra. -/
theorem isHermitianLieAlgebra_counterex6D : IsHermitianLieAlgebra counterex6DJ counterex6DG := by
  refine ⟨⟨by ext a <;> simp [← mul_assoc], LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_⟩,
    ⟨fun a b ↦ by simp only [counterex6DG_apply]; ring⟩, fun a ha ↦ ?_, fun a b ↦ ?_⟩
  · rw [LinearMap.nijenhuisTorsion_apply]
    change ⁅counterex6DJ a, counterex6DJ b⁆ - counterex6DJ ⁅counterex6DJ a, b⁆ -
      counterex6DJ ⁅a, counterex6DJ b⁆ + counterex6DJ (counterex6DJ ⁅a, b⁆) = 0
    ext <;> [simp; simp; (simp only [Counterex6D.add_z₃, Counterex6D.sub_z₃,
      Counterex6D.bracket_z₃, counterex6DJ_z₁, counterex6DJ_z₂, counterex6DJ_z₃, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, zero_sub, Counterex6D.zero_z₃]; ring)]
  · change 0 < counterex6DG a a; rw [counterex6DG_apply]
    have h1 : 0 ≤ a.z₁.re * a.z₁.re + a.z₁.im * a.z₁.im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have h2 : 0 ≤ a.z₂.re * a.z₂.re + a.z₂.im * a.z₂.im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have h3 : 0 ≤ a.z₃.re * a.z₃.re + a.z₃.im * a.z₃.im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hne : a.z₁ ≠ 0 ∨ a.z₂ ≠ 0 ∨ a.z₃ ≠ 0 := by
      by_contra hc; push Not at hc; exact ha (Counterex6D.ext hc.1 hc.2.1 hc.2.2)
    rcases hne with h | h | h <;>
      · have hp := Complex.normSq_pos.mpr h; rw [Complex.normSq_apply] at hp; linarith
  · simp only [counterex6DG_apply, counterex6DJ_z₁, counterex6DJ_z₂, counterex6DJ_z₃,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private def counterex6DVec : Fin 3 → Counterex6D
  | 0 => ⟨1, 0, 0⟩ | 1 => ⟨0, 1, 0⟩ | 2 => ⟨0, 0, 1⟩

private noncomputable def counterex6DElem (k : Fin 3) :
    oneZeroSpace isHermitianLieAlgebra_counterex6D.isComplex :=
  ((Real.sqrt 2 : ℂ)⁻¹) • oneZeroVec isHermitianLieAlgebra_counterex6D.isComplex (counterex6DVec k)

private lemma counterex6DElem_metric (i j : Fin 3) :
    hermitianMetric isHermitianLieAlgebra_counterex6D.isComplex counterex6DG
      (counterex6DElem i) (counterex6DElem j) = if i = j then 1 else 0 := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hc : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    norm_cast; have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num), hsq]
  simp only [counterex6DElem, hermitianMetric_smul_left, hermitianMetric_smul_right,
    hermitianMetric_oneZeroVec isHermitianLieAlgebra_counterex6D, hstar]
  fin_cases i <;> fin_cases j <;> (simp only [counterex6DVec, counterex6DG_apply]; norm_num)
  all_goals (rw [← mul_assoc]; exact hc)

/-- Canonical unitary `(1,0)` frame on `Counterex6D`. -/
noncomputable def counterex6DBasis :
    Module.Basis (Fin 3) ℂ (oneZeroSpace isHermitianLieAlgebra_counterex6D.isComplex) :=
  basisOfLinearIndependentOfCardEqFinrank (b := counterex6DElem)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := congrArg (fun Z ↦ hermitianMetric isHermitianLieAlgebra_counterex6D.isComplex
        counterex6DG Z (counterex6DElem i)) hc
      simpa [hermitianMetric_sum_left_finset, hermitianMetric_smul_left, counterex6DElem_metric]
        using h0)
    (by
      have h2 := finrank_oneZeroSpace isHermitianLieAlgebra_counterex6D.isComplex
      rw [finrank_counterex6D] at h2; simp only [Fintype.card_fin]; omega)

private theorem counterex6DBasis_apply (i : Fin 3) : counterex6DBasis i = counterex6DElem i := by
  simp [counterex6DBasis]

/-- The canonical `(1,0)` frame `counterex6DBasis` on `Counterex6D` is unitary. -/
theorem counterex6DBasis_unitary :
    metricMat isHermitianLieAlgebra_counterex6D counterex6DBasis = 1 := by
  ext i j
  simp only [metricMat_apply, counterex6DBasis_apply, counterex6DElem_metric, Matrix.one_apply]

private lemma counterex6D_mk_zero : (⟨0, 0, 0⟩ : Counterex6D) = 0 := rfl
private lemma counterex6D_mk_neg (a₁ a₂ a₃ : ℂ) :
    -(⟨a₁, a₂, a₃⟩ : Counterex6D) = ⟨-a₁, -a₂, -a₃⟩ := rfl
private lemma counterex6D_bracket_mk (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ) :
    ⁅(⟨a₁, a₂, a₃⟩ : Counterex6D), (⟨b₁, b₂, b₃⟩ : Counterex6D)⁆ =
      (⟨0, 0, (a₁.re : ℂ) * b₂ - (b₁.re : ℂ) * a₂⟩ : Counterex6D) := rfl
private lemma counterex6DJ_mk (a₁ a₂ a₃ : ℂ) :
    counterex6DJ ⟨a₁, a₂, a₃⟩ = ⟨Complex.I * a₁, Complex.I * a₂, Complex.I * a₃⟩ := rfl

/-- Evaluation of `literalEq7` on `Counterex6D` at indices `(0, 1, 1, 0)`, yielding `-2⁻¹`. -/
theorem counterex6D_literal_eq7_at_0110 :
    literalEq7 isHermitianLieAlgebra_counterex6D counterex6DBasis 0 1 1 0 = -(2⁻¹ : ℂ) := by
  let h := isHermitianLieAlgebra_counterex6D
  let c : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)
  have hstar_c : star c = c := by
    dsimp only [c]; rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hc2 : c * c = (2⁻¹ : ℂ) := by
    dsimp only [c]; rw [← mul_inv]; norm_cast; rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hov : ∀ a b : Fin 3,
      ⁅(oneZeroVec h.isComplex (counterex6DVec a) : ℂ ⊗[ℝ] Counterex6D),
        (oneZeroVec h.isComplex (counterex6DVec b) : ℂ ⊗[ℝ] Counterex6D)⁆ =
        if a = 0 ∧ b = 1 then (oneZeroVec h.isComplex (counterex6DVec 2) : ℂ ⊗[ℝ] Counterex6D)
        else if a = 1 ∧ b = 0 then
          -(oneZeroVec h.isComplex (counterex6DVec 2) : ℂ ⊗[ℝ] Counterex6D) else 0 := by
    intro a b
    have hb : ∀ x y : Counterex6D,
        ⁅(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] counterex6DJ x,
          (1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] counterex6DJ y⁆ =
          (1 : ℂ) ⊗ₜ[ℝ] (⁅x, y⁆ - ⁅counterex6DJ x, counterex6DJ y⁆) -
            Complex.I ⊗ₜ[ℝ] (⁅counterex6DJ x, y⁆ + ⁅x, counterex6DJ y⁆) := fun x y ↦ by
      simp only [sub_lie, lie_sub, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
        Complex.I_mul_I, TensorProduct.neg_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_add]
      module
    rw [coe_oneZeroVec, coe_oneZeroVec, hb]
    fin_cases a <;> fin_cases b <;> first
      | (simp [coe_oneZeroVec, counterex6DVec, counterex6DJ_mk, counterex6D_bracket_mk,
          counterex6D_mk_zero]; done)
      | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, and_self,
          ↓reduceIte, coe_oneZeroVec, counterex6DVec, counterex6DJ_mk, counterex6D_bracket_mk,
          Complex.one_re, Complex.zero_re, Complex.I_re, Complex.ofReal_one, Complex.ofReal_zero,
          mul_one, one_mul, mul_zero, zero_mul, zero_sub, sub_zero, add_zero,
          counterex6D_mk_zero]
         rw [show ({ z₁ := 0, z₂ := 0, z₃ := -1 } : Counterex6D) = -⟨0, 0, 1⟩ from
            Counterex6D.ext (by simp) (by simp) rfl,
          show ({ z₁ := 0, z₂ := 0, z₃ := -Complex.I } : Counterex6D) = -⟨0, 0, Complex.I⟩ from
            Counterex6D.ext (by simp) (by simp) rfl,
          TensorProduct.tmul_neg, TensorProduct.tmul_neg]; module)
  have hovc : ∀ a b : Fin 3,
      ⁅(oneZeroVec h.isComplex (counterex6DVec a) : ℂ ⊗[ℝ] Counterex6D),
        TauCeti.tmulConj Counterex6D
          (oneZeroVec h.isComplex (counterex6DVec b) : ℂ ⊗[ℝ] Counterex6D)⁆ =
        if a = 1 ∧ b = 0 then -(oneZeroVec h.isComplex (counterex6DVec 2) : ℂ ⊗[ℝ] Counterex6D)
        else if a = 0 ∧ b = 1 then TauCeti.tmulConj Counterex6D
          (oneZeroVec h.isComplex (counterex6DVec 2) : ℂ ⊗[ℝ] Counterex6D) else 0 := by
    intro a b
    have hb : ∀ x y : Counterex6D,
        ⁅(1 : ℂ) ⊗ₜ[ℝ] x - Complex.I ⊗ₜ[ℝ] counterex6DJ x,
          TauCeti.tmulConj Counterex6D ((1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] counterex6DJ y)⁆ =
          (1 : ℂ) ⊗ₜ[ℝ] (⁅x, y⁆ + ⁅counterex6DJ x, counterex6DJ y⁆) +
            Complex.I ⊗ₜ[ℝ] (⁅x, counterex6DJ y⁆ - ⁅counterex6DJ x, y⁆) := fun x y ↦ by
      simp only [map_sub, TauCeti.tmulConj_tmul, map_one, Complex.conj_I, TensorProduct.neg_tmul,
        sub_neg_eq_add, sub_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one,
        Complex.I_mul_I, TensorProduct.tmul_add, TensorProduct.tmul_sub]; module
    rw [coe_oneZeroVec, coe_oneZeroVec, hb]
    fin_cases a <;> fin_cases b <;> first
      | (simp [coe_oneZeroVec, counterex6DVec, counterex6DJ_mk, counterex6D_bracket_mk,
          counterex6D_mk_neg, counterex6D_mk_zero]; done)
      | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
          ↓reduceIte, coe_oneZeroVec, counterex6DVec, counterex6DJ_mk, counterex6D_bracket_mk,
          Complex.one_re, Complex.zero_re, Complex.I_re, Complex.ofReal_one, Complex.ofReal_zero,
          mul_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub, map_sub, TauCeti.tmulConj_tmul,
          map_one, Complex.conj_I, counterex6D_mk_zero]
         first
         | rw [TensorProduct.neg_tmul, sub_neg_eq_add, add_zero]
         | (rw [show ({ z₁ := 0, z₂ := 0, z₃ := -1 } : Counterex6D) = -⟨0, 0, 1⟩ from
              Counterex6D.ext (by simp) (by simp) rfl,
            show ({ z₁ := 0, z₂ := 0, z₃ := -Complex.I } : Counterex6D) = -⟨0, 0, Complex.I⟩ from
              Counterex6D.ext (by simp) (by simp) rfl,
            add_zero, neg_neg, TensorProduct.tmul_neg]; module))
  have hC : ∀ i j k : Fin 3, structC h counterex6DBasis i j k =
      if i = 0 ∧ j = 1 ∧ k = 2 then c else if i = 1 ∧ j = 0 ∧ k = 2 then -c else 0 := by
    intro i j k
    have hbr : ⁅counterex6DBasis i, counterex6DBasis j⁆ =
        if i = 0 ∧ j = 1 then c • counterex6DBasis 2
        else if i = 1 ∧ j = 0 then (-c) • counterex6DBasis 2 else 0 := by
      apply Subtype.ext
      have h0 : ⁅(counterex6DBasis i : ℂ ⊗[ℝ] Counterex6D),
          (counterex6DBasis j : ℂ ⊗[ℝ] Counterex6D)⁆ = (c * c) •
          ⁅(oneZeroVec h.isComplex (counterex6DVec i) : ℂ ⊗[ℝ] Counterex6D),
            (oneZeroVec h.isComplex (counterex6DVec j) : ℂ ⊗[ℝ] Counterex6D)⁆ := by
        rw [counterex6DBasis_apply, counterex6DBasis_apply]; dsimp only [counterex6DElem]
        rw [SetLike.val_smul, SetLike.val_smul, smul_lie, lie_smul, smul_smul]
      change ⁅(counterex6DBasis i : ℂ ⊗[ℝ] Counterex6D),
          (counterex6DBasis j : ℂ ⊗[ℝ] Counterex6D)⁆ = _
      rw [h0, hov i j]
      split_ifs <;> simp [counterex6DBasis_apply, counterex6DElem, c, smul_smul, neg_smul,
        SetLike.val_smul]; module
    rw [structC_def, hbr]; split_ifs <;> fin_cases k <;> simp [Module.Basis.repr_self] <;> tauto
  have hD : ∀ k b a : Fin 3, structD h counterex6DBasis k b a =
      if a = 1 ∧ b = 0 ∧ k = 2 then -c else 0 := by
    intro k b a
    have hp : projOneZero h.isComplex ⁅(counterex6DBasis a : ℂ ⊗[ℝ] Counterex6D),
          TauCeti.tmulConj Counterex6D (counterex6DBasis b : ℂ ⊗[ℝ] Counterex6D)⁆ =
        if a = 1 ∧ b = 0 then (-c) • counterex6DBasis 2 else 0 := by
      have h0 : ⁅(counterex6DBasis a : ℂ ⊗[ℝ] Counterex6D),
          TauCeti.tmulConj Counterex6D (counterex6DBasis b : ℂ ⊗[ℝ] Counterex6D)⁆ = (c * c) •
          ⁅(oneZeroVec h.isComplex (counterex6DVec a) : ℂ ⊗[ℝ] Counterex6D),
            TauCeti.tmulConj Counterex6D
              (oneZeroVec h.isComplex (counterex6DVec b) : ℂ ⊗[ℝ] Counterex6D)⁆ := by
        rw [counterex6DBasis_apply, counterex6DBasis_apply]; dsimp only [counterex6DElem]
        rw [SetLike.val_smul, SetLike.val_smul, map_smulₛₗ, starRingEnd_apply, hstar_c,
          smul_lie, lie_smul, smul_smul]
      rw [h0, hovc a b]
      split_ifs with h10 h01
      · apply Subtype.ext
        rw [smul_neg, map_neg, Submodule.coe_neg, map_smul, projOneZero_oneZeroVec,
          SetLike.val_smul, SetLike.val_smul, neg_smul, counterex6DBasis_apply]
        dsimp only [counterex6DElem]; rw [SetLike.val_smul, smul_smul]
      · rw [map_smul, projOneZero_zeroOne h.isComplex
          ((tmulConj_mem_zeroOneSpace_iff h.isComplex).mpr
            (oneZeroVec h.isComplex (counterex6DVec 2)).2), smul_zero]
      · simp
    rw [structD_def, hp]
    split_ifs <;> fin_cases k <;> simp [Module.Basis.repr_self, hstar_c] <;> tauto
  rw [literalEq7, Fin.sum_univ_three]; simp only [hC, hD]; norm_num
  rw [starRingEnd_apply, hstar_c, hc2]; norm_num

/-- `literalEq7` does not vanish on `Counterex6D` at indices `(0, 1, 1, 0)`. -/
theorem counterex6D_literal_eq7_ne_zero :
    literalEq7 isHermitianLieAlgebra_counterex6D counterex6DBasis 0 1 1 0 ≠ 0 := by
  rw [counterex6D_literal_eq7_at_0110]; norm_num

/-- Verification that the repaired Jacobi identity vanishes identically on `Counterex6D`. -/
theorem counterex6D_jacobi_eq7_repaired (i j k l : Fin 3) :
    ∑ r : Fin 3, (structC isHermitianLieAlgebra_counterex6D counterex6DBasis i k r *
        star (structD isHermitianLieAlgebra_counterex6D counterex6DBasis j l r) -
      structC isHermitianLieAlgebra_counterex6D counterex6DBasis r k j *
        star (structD isHermitianLieAlgebra_counterex6D counterex6DBasis r l i) +
      structC isHermitianLieAlgebra_counterex6D counterex6DBasis r i j *
        star (structD isHermitianLieAlgebra_counterex6D counterex6DBasis r l k) -
      structD isHermitianLieAlgebra_counterex6D counterex6DBasis r i l *
        star (structD isHermitianLieAlgebra_counterex6D counterex6DBasis j r k) +
      structD isHermitianLieAlgebra_counterex6D counterex6DBasis r k l *
        star (structD isHermitianLieAlgebra_counterex6D counterex6DBasis j r i)) = 0 :=
  jacobi_eq7_repaired isHermitianLieAlgebra_counterex6D counterex6DBasis i j k l

end CounterexampleEq7

/-! ### 3. Preliminary Curvature and Algebraic Lemmas -/

@[instance_reducible]
private noncomputable def oneZeroCore {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g) :
    InnerProductSpace.Core ℂ (oneZeroSpace h.isComplex) where
  inner X Y := hermitianMetric h.isComplex g Y X
  conj_inner_symm X Y := by
    rw [starRingEnd_apply]; exact (hermitianMetric_conj_symm h.isSymm X Y).symm
  re_inner_nonneg := normSqOneZero_nonneg h
  add_left X Y Z := hermitianMetric_add_right Z X Y
  smul_left X Y c := by rw [starRingEnd_apply]; exact hermitianMetric_smul_right c Y X
  definite X hX := (normSqOneZero_eq_zero_iff h).mp (by
    rw [← Complex.ofReal_eq_zero, coe_normSqOneZero_eq_hermitianMetric h.isSymm X]; exact hX)

/-- If `x ≠ 0` satisfies `[x, Jx] = 0`, then `chernHSC h (oneZeroVec h.isComplex x) ≥ 0`. -/
theorem lem_positive {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} (h : IsHermitianLieAlgebra J g)
    {x : L} (hx : x ≠ 0) (hcom : ⁅x, J x⁆ = 0) :
    0 ≤ chernHSC h (oneZeroVec h.isComplex x) := by
  let Z : oneZeroSpace h.isComplex := oneZeroVec h.isComplex x
  have hZ_pos : 0 < normSqOneZero h.isComplex g Z := by
    rw [normSqOneZero_oneZeroVec h x]; exact mul_pos (by norm_num) (h.apply_self_pos hx)
  let r : ℝ := Real.sqrt (normSqOneZero h.isComplex g Z)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hZ_pos
  have hr_sq : r ^ 2 = normSqOneZero h.isComplex g Z := Real.sq_sqrt hZ_pos.le
  let c : ℂ := (r⁻¹ : ℝ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')
  let u : oneZeroSpace h.isComplex := c • Z
  have hu_metric : hermitianMetric h.isComplex g u u = 1 := by
    rw [hermitianMetric_smul_left, hermitianMetric_smul_right,
      ← coe_normSqOneZero_eq_hermitianMetric h.isSymm Z]
    dsimp only [c]; rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]; norm_cast; rw [← hr_sq]; field_simp [hr_pos.ne']
  have hu_normSq : normSqOneZero h.isComplex g u = 1 := by
    rw [← Complex.ofReal_inj, coe_normSqOneZero_eq_hermitianMetric h.isSymm u, hu_metric]; rfl
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_metric
  have : FiniteDimensional ℂ (oneZeroSpace h.isComplex) :=
    (inferInstance : FiniteDimensional ℂ (oneZeroSpace h.isComplex).toSubmodule)
  let : NormedAddCommGroup (oneZeroSpace h.isComplex) := (oneZeroCore h).toNormedAddCommGroup
  let : InnerProductSpace ℂ (oneZeroSpace h.isComplex) :=
    InnerProductSpace.ofCore (oneZeroCore h).toCore
  let n : ℕ := Module.finrank ℂ (oneZeroSpace h.isComplex)
  have hn_pos : 0 < n := Module.finrank_pos_iff.mpr ⟨⟨u, 0, hu_ne⟩⟩
  let i0 : Fin n := ⟨0, hn_pos⟩
  let v : Fin n → oneZeroSpace h.isComplex := fun i ↦ if i = i0 then u else 0
  have hv_ortho : Orthonormal ℂ (({i0} : Set (Fin n)).domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    simp only [Set.domRestrict_apply, v, ↓reduceIte]; exact hu_metric
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℂ (oneZeroSpace h.isComplex) = Fintype.card (Fin n) from
      (Fintype.card_fin n).symm)
  let e : Module.Basis (Fin n) ℂ (oneZeroSpace h.isComplex) := b.toBasis
  have he0 : e i0 = u := by simpa [e, v] using hb i0 (Set.mem_singleton i0)
  have he_unitary : metricMat h e = 1 := by
    ext i j; have hor := (orthonormal_iff_ite.mp b.orthonormal) j i
    change hermitianMetric h.isComplex g (b i) (b j) = if i = j then 1 else 0
    change hermitianMetric h.isComplex g (b i) (b j) = if j = i then 1 else 0 at hor
    simpa [eq_comm] using hor
  have hu_conj : ⁅(u : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (u : ℂ ⊗[ℝ] L)⁆ = 0 := by
    have hz_conj : ⁅(Z : ℂ ⊗[ℝ] L), TauCeti.tmulConj L (Z : ℂ ⊗[ℝ] L)⁆ = 0 := by
      simp only [Z, coe_oneZeroVec, map_sub, TauCeti.tmulConj_tmul, map_one, Complex.conj_I,
        TensorProduct.neg_tmul, sub_neg_eq_add, sub_lie, lie_add,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul, mul_one, Complex.I_mul_I]
      have hJx : ⁅J x, x⁆ = 0 := by rw [← lie_skew (J x) x, hcom, neg_zero]
      rw [lie_self, lie_self, hcom, hJx]; simp
    simp only [u, SetLike.val_smul, map_smulₛₗ, smul_lie, lie_smul, hz_conj, smul_zero]
  have hD0 : ∀ k : Fin n, structD h e k i0 i0 = 0 := fun k ↦ by
    rw [structD_def, he0, hu_conj, map_zero, map_zero, Finsupp.zero_apply, star_zero]
  rw [show chernHSC h Z = chernHSC h u from (chernHSC_smul h hc0 Z).symm,
    chernHSC_def, hu_normSq, one_pow, div_one, ← he0,
    chernCurv4_unitary h e he_unitary i0 i0 i0 i0]
  have hsum : (∑ k : Fin n, (structD h e i0 i0 k * star (structD h e i0 i0 k) -
      structD h e k i0 i0 * star (structD h e k i0 i0) -
      structD h e k i0 i0 * star (structD h e i0 k i0) -
      star (structD h e k i0 i0) * structD h e i0 k i0)) =
      ∑ k : Fin n, (Complex.normSq (structD h e i0 i0 k) : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦ by simp [hD0 k, Complex.mul_conj]
  rw [hsum, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ ↦ by simpa using Complex.normSq_nonneg (structD h e i0 i0 k)

section AssociativeAlgebraLemmas

/-- Powers `A^n` of a non-unital commutative associative `ℝ`-algebra, with `A^1 = A` and
`A^{n+1} = A * A^n` for `n ≥ 1`. -/
@[expose] noncomputable def algPow (A : Type*) [NonUnitalCommRing A] [Module ℝ A] :
    ℕ → Submodule ℝ A
  | 0 => ⊤ | 1 => ⊤
  | n + 2 => Submodule.span ℝ {z : A | ∃ x : A, ∃ y ∈ algPow A (n + 1), z = x * y}

@[simp] theorem algPow_zero (A : Type*) [NonUnitalCommRing A] [Module ℝ A] : algPow A 0 = ⊤ := rfl
@[simp] theorem algPow_one (A : Type*) [NonUnitalCommRing A] [Module ℝ A] : algPow A 1 = ⊤ := rfl
theorem algPow_two (A : Type*) [NonUnitalCommRing A] [Module ℝ A] :
    algPow A 2 = Submodule.span ℝ {z : A | ∃ x y : A, z = x * y} := by simp [algPow]
theorem algPow_succ_of_pos (A : Type*) [NonUnitalCommRing A] [Module ℝ A] {n : ℕ} (hn : 1 ≤ n) :
    algPow A (n + 1) = Submodule.span ℝ {z : A | ∃ x : A, ∃ y ∈ algPow A n, z = x * y} := by
  cases n with | zero => omega | succ _ => rfl
theorem mul_mem_algPow (A : Type*) [NonUnitalCommRing A] [Module ℝ A] {n : ℕ} (hn : 1 ≤ n)
    {x y : A} (hy : y ∈ algPow A n) : x * y ∈ algPow A (n + 1) := by
  rw [algPow_succ_of_pos A hn]; exact Submodule.subset_span ⟨x, y, hy, rfl⟩
theorem algPow_antitone (A : Type*) [NonUnitalCommRing A] [Module ℝ A] {m n : ℕ}
    (hmn : m ≤ n) : algPow A n ≤ algPow A m := by
  have hstep : ∀ k : ℕ, algPow A (k + 1) ≤ algPow A k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [algPow_succ_of_pos A (Nat.succ_pos k), Submodule.span_le]; rintro z ⟨x, y, hy, rfl⟩
      cases k with | zero => simp | succ k' =>
        rw [algPow_succ_of_pos A (Nat.succ_pos k')]; exact Submodule.subset_span ⟨x, y, ih hy, rfl⟩
  induction hmn with | refl => exact le_rfl | step _ ih => exact (hstep _).trans ih

/-- Predicate that a non-unital algebra `A` is nilpotent (`∃ N ≥ 1, A^N = ⊥`). -/
@[expose] def IsNilpotentAlgebra (A : Type*) [NonUnitalCommRing A] [Module ℝ A] : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ algPow A N = ⊥

@[ext] private structure AlgLieWrap (A : Type*) where val : A

@[instance_reducible]
private def AlgLieWrap.instACG (A : Type*) [AddCommGroup A] : AddCommGroup (AlgLieWrap A) :=
  let : Zero (AlgLieWrap A) := ⟨⟨0⟩⟩
  let : Add (AlgLieWrap A) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
  let : Neg (AlgLieWrap A) := ⟨fun a ↦ ⟨-a.val⟩⟩
  let : Sub (AlgLieWrap A) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
  let : SMul ℕ (AlgLieWrap A) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
  let : SMul ℤ (AlgLieWrap A) := ⟨fun z a ↦ ⟨z • a.val⟩⟩
  (by rintro ⟨_⟩ ⟨_⟩ rfl; rfl : Function.Injective (AlgLieWrap.val : AlgLieWrap A → A)).addCommGroup
    AlgLieWrap.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance (A : Type*) [AddCommGroup A] : LieRing (AlgLieWrap A) :=
  let := AlgLieWrap.instACG A
  { bracket := fun _ _ ↦ ⟨0⟩
    add_lie := fun _ _ _ ↦ AlgLieWrap.ext (add_zero (0 : A)).symm
    lie_add := fun _ _ _ ↦ AlgLieWrap.ext (add_zero (0 : A)).symm
    lie_self := fun _ ↦ rfl
    leibniz_lie := fun _ _ _ ↦ AlgLieWrap.ext (add_zero (0 : A)).symm }

private instance (A : Type*) [AddCommGroup A] [Module ℝ A] : LieAlgebra ℝ (AlgLieWrap A) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := AlgLieWrap.ext (one_smul ℝ _); mul_smul _ _ _ := AlgLieWrap.ext (mul_smul _ _ _)
  smul_zero _ := AlgLieWrap.ext (smul_zero _); smul_add _ _ _ := AlgLieWrap.ext (smul_add _ _ _)
  add_smul _ _ _ := AlgLieWrap.ext (add_smul _ _ _); zero_smul _ := AlgLieWrap.ext (zero_smul ℝ _)
  lie_smul _ _ _ := AlgLieWrap.ext (smul_zero _).symm

private instance (A : Type*) [NonUnitalCommRing A] : LieRingModule (AlgLieWrap A) A where
  bracket x z := x.val * z; add_lie x y z := add_mul x.val y.val z
  lie_add x y z := mul_add x.val y z
  leibniz_lie x y z := by
    have h0 : (⁅x, y⁆ : AlgLieWrap A).val = 0 := rfl
    change x.val * (y.val * z) = ⁅x, y⁆.val * z + y.val * (x.val * z)
    rw [h0, zero_mul, zero_add, ← mul_assoc, ← mul_assoc, mul_comm x.val y.val]

private instance (A : Type*) [NonUnitalCommRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] : LieModule ℝ (AlgLieWrap A) A where
  smul_lie r x z := smul_mul_assoc r x.val z; lie_smul r x z := mul_smul_comm r x.val z

variable {A : Type*} [NonUnitalCommRing A] [Module ℝ A] [IsScalarTower ℝ A A]
  [SMulCommClass ℝ A A]

omit [IsScalarTower ℝ A A] in
private lemma mulLeft_mul (x y : A) :
    LinearMap.mulLeft ℝ (x * y) = LinearMap.mulLeft ℝ x * LinearMap.mulLeft ℝ y := by
  ext z; change (x * y) * z = x * (y * z); exact mul_assoc x y z

private lemma exists_idempotent_mulLeft_of_not_isNilpotent [FiniteDimensional ℝ A]
    {x : A} (hx : ¬ IsNilpotent (LinearMap.mulLeft ℝ x)) :
    ∃ y : A, y * y = y ∧ LinearMap.mulLeft ℝ y ≠ 0 ∧
      0 < LinearMap.trace ℝ A (LinearMap.mulLeft ℝ y) := by
  let Lx := LinearMap.mulLeft ℝ x
  let m := minpoly ℝ Lx
  have hm_ne : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral Lx)
  have hm_monic : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hm_aeval : Polynomial.aeval Lx m = 0 := minpoly.aeval ℝ _
  let k := m.rootMultiplicity 0
  obtain ⟨q, hmq⟩ := Polynomial.pow_rootMultiplicity_dvd m 0
  simp only [map_zero, sub_zero] at hmq
  have hq0 : q.coeff 0 ≠ 0 := fun h0 ↦ by
    have hdvd' : Polynomial.X ^ (k + 1) ∣ m := by
      have hXdvd : Polynomial.X ∣ q := by
        have h := Polynomial.dvd_iff_isRoot.mpr
          (by change q.eval 0 = 0; rw [← Polynomial.coeff_zero_eq_eval_zero]; exact h0)
        rwa [Polynomial.C_0, sub_zero] at h
      rw [hmq, pow_succ]; exact mul_dvd_mul_left _ hXdvd
    have hle : k + 1 ≤ k := (Polynomial.le_rootMultiplicity_iff hm_ne).mpr (by simpa using hdvd')
    omega
  have hcop_X : IsCoprime Polynomial.X q := by
    refine ⟨-(Polynomial.C (q.coeff 0)⁻¹ * q.divX), Polynomial.C (q.coeff 0)⁻¹, ?_⟩
    rw [show -(Polynomial.C (q.coeff 0)⁻¹ * q.divX) * Polynomial.X +
        Polynomial.C (q.coeff 0)⁻¹ * q =
      Polynomial.C (q.coeff 0)⁻¹ * (q - Polynomial.X * q.divX) by ring,
      sub_eq_of_eq_add' (Polynomial.X_mul_divX_add q).symm, ← map_mul, inv_mul_cancel₀ hq0, map_one]
  let k' := max k 1
  obtain ⟨a, b, hab⟩ := hcop_X.pow_left (m := k')
  let p : Polynomial ℝ := a * Polynomial.X ^ k'; let r : Polynomial ℝ := a * Polynomial.X ^ (k' - 1)
  have hpr : p = Polynomial.X * r := by
    simp only [p, r]; (conv_lhs => rw [show k' = (k' - 1) + 1 by omega, pow_succ']); ring
  have hP_idem : IsIdempotentElem (Polynomial.aeval Lx p) := by
    have hmul : p * (1 - p) = (a * b * Polynomial.X ^ (k' - k)) * m := by
      rw [show (1 - p : Polynomial ℝ) = b * q from by rw [← hab]; ring, hmq]
      simp only [p]
      rw [show (Polynomial.X : Polynomial ℝ) ^ k' = Polynomial.X ^ (k' - k) * Polynomial.X ^ k by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left k 1)]]
      ring
    have haeval := congrArg (Polynomial.aeval Lx) hmul
    simp only [map_mul, map_sub, hm_aeval, mul_zero, mul_sub, mul_one, sub_eq_zero] at haeval
    exact haeval.symm
  have hP_ne : Polynomial.aeval Lx p ≠ 0 := fun h0 ↦ by
    have hdvd_q : q ∣ p := (hmq ▸ dvd_mul_left q _).trans (minpoly.dvd ℝ _ h0)
    have hq_const : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_zero_of_isUnit
        (isUnit_of_dvd_one (hab ▸ dvd_add hdvd_q (dvd_mul_left q b))))
    have hq_one : q.coeff 0 = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hmq; rw [hm_monic.leadingCoeff] at hlc
      (conv_rhs at hlc => rw [hq_const])
      rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow k).leadingCoeff, one_mul,
        Polynomial.leadingCoeff_C] at hlc
      exact hlc.symm
    rw [hq_const, hq_one, map_one, mul_one] at hmq
    exact hx ⟨k, by have hae := hm_aeval; rwa [hmq, map_pow, Polynomial.aeval_X] at hae⟩
  have hmul_poly : ∀ s : Polynomial ℝ,
      LinearMap.mulLeft ℝ (Polynomial.aeval Lx s x) =
        Polynomial.aeval Lx (Polynomial.X * s) := fun s ↦ by
    induction s using Polynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ =>
      have hml : ∀ u v : A,
          LinearMap.mulLeft ℝ (u + v) = LinearMap.mulLeft ℝ u + LinearMap.mulLeft ℝ v :=
        fun u v ↦ by ext z; exact add_mul u v z
      rw [show (Polynomial.aeval Lx (s₁ + s₂)) x = Polynomial.aeval Lx s₁ x +
          Polynomial.aeval Lx s₂ x by simp only [map_add, LinearMap.add_apply],
        hml, hs₁, hs₂, mul_add, map_add]
    | monomial n c =>
      have hpow_mul : ∀ (j : ℕ) (z : A), ((Lx ^ j) x) * z = (Lx ^ (j + 1)) z := fun j ↦ by
        induction j with | zero => intro z; rfl | succ j ih_j =>
          intro z; rw [pow_succ', pow_succ']
          change (x * ((Lx ^ j) x)) * z = x * ((Lx ^ (j + 1)) z); rw [mul_assoc, ih_j]
      ext z
      rw [← Polynomial.C_mul_X_pow_eq_monomial, show Polynomial.X * (Polynomial.C c *
          Polynomial.X ^ n) = Polynomial.C c * Polynomial.X ^ (n + 1) by ring,
        map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one]
      change ((c • (1 : Module.End ℝ A) * Lx ^ n) x) * z =
        ((c • (1 : Module.End ℝ A) * Lx ^ (n + 1)) z)
      simp only [smul_mul_assoc, one_mul, LinearMap.smul_apply]; rw [hpow_mul]
  let y₀ : A := Polynomial.aeval Lx r x
  have hy₀_eq : LinearMap.mulLeft ℝ y₀ = Polynomial.aeval Lx p := by rw [hpr, ← hmul_poly]
  have hy₀_idem : IsIdempotentElem (LinearMap.mulLeft ℝ y₀) := hy₀_eq ▸ hP_idem
  let y : A := y₀ * y₀
  have hy_left : LinearMap.mulLeft ℝ y = LinearMap.mulLeft ℝ y₀ := by
    rw [show y = y₀ * y₀ from rfl, mulLeft_mul]; exact hy₀_idem.eq
  have hy_idem : IsIdempotentElem (LinearMap.mulLeft ℝ y) := hy_left ▸ hy₀_idem
  refine ⟨y, ?_, hy_left ▸ hy₀_eq ▸ hP_ne, ?_⟩
  · change (LinearMap.mulLeft ℝ y) y = y; rw [hy_left]
    change (LinearMap.mulLeft ℝ y₀ * LinearMap.mulLeft ℝ y₀) y₀ = LinearMap.mulLeft ℝ y₀ y₀
    rw [hy₀_idem.eq]
  · rw [(LinearMap.IsIdempotentElem.isProj_range (LinearMap.mulLeft ℝ y) hy_idem).trace,
      Nat.cast_pos, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, ne_eq,
      LinearMap.range_eq_bot, hy_left, hy₀_eq]
    exact hP_ne

/-- If `tr(L_x) = 0` for every `x` in a finite-dimensional commutative associative `ℝ`-algebra
`A`, then `A` is nilpotent (`∃ N ≥ 1, A^N = ⊥`). -/
theorem lem_algebra_nilpotent_of_trace_eq_zero [FiniteDimensional ℝ A]
    (htr : ∀ x : A, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ algPow A N = ⊥ := by
  have hnil : LieModule.IsNilpotent (AlgLieWrap A) A := by
    rw [LieModule.isNilpotent_iff_forall' (R := ℝ)]; intro x
    change IsNilpotent (LinearMap.mulLeft ℝ x.val); by_contra hnot
    obtain ⟨y, _, _, hy_pos⟩ := exists_idempotent_mulLeft_of_not_isNilpotent hnot; linarith [htr y]
  obtain ⟨N, hN⟩ := (LieModule.isNilpotent_iff ℝ (AlgLieWrap A) A).mp hnil
  have hle : ∀ n : ℕ, algPow A (n + 1) ≤
      (LieModule.lowerCentralSeries ℝ (AlgLieWrap A) A n).toSubmodule := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [algPow_succ_of_pos A (Nat.succ_pos k), Submodule.span_le]; rintro z ⟨x, y, hy, rfl⟩
      change ⁅(⟨x⟩ : AlgLieWrap A), y⁆ ∈ LieModule.lowerCentralSeries ℝ (AlgLieWrap A) A (k + 1)
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih hy)
  refine ⟨N + 1, Nat.succ_pos N, eq_bot_iff.mpr ?_⟩
  have hbot : (LieModule.lowerCentralSeries ℝ (AlgLieWrap A) A N).toSubmodule = ⊥ := by rw [hN]; rfl
  exact hbot ▸ hle N

/-- A non-nilpotent finite-dimensional commutative associative `ℝ`-algebra `A` admits an
idempotent `y * y = y` with `L_y ≠ 0` and `tr(L_y) > 0`. -/
theorem lem_algebra_exists_idempotent_of_not_nilpotent [FiniteDimensional ℝ A]
    (hnot : ¬ ∃ N : ℕ, 1 ≤ N ∧ algPow A N = ⊥) :
    ∃ y : A, y * y = y ∧ LinearMap.mulLeft ℝ y ≠ 0 ∧
      0 < LinearMap.trace ℝ A (LinearMap.mulLeft ℝ y) := by
  have hex_tr : ∃ x : A, LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) ≠ 0 := by
    by_contra hc; push Not at hc; exact hnot (lem_algebra_nilpotent_of_trace_eq_zero hc)
  obtain ⟨x, hx⟩ := hex_tr
  exact exists_idempotent_mulLeft_of_not_isNilpotent fun hnil ↦
    hx (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

/-- If `A ≠ 0` and `A^2 = A` in a finite-dimensional commutative associative `ℝ`-algebra `A`, then
`A` admits an idempotent `y * y = y` with `L_y ≠ 0` and `tr(L_y) > 0`. -/
theorem lem_algebra_exists_idempotent_of_sq_eq_self [FiniteDimensional ℝ A]
    (hnt : Nontrivial A) (hsq : algPow A 2 = ⊤) :
    ∃ y : A, y * y = y ∧ LinearMap.mulLeft ℝ y ≠ 0 ∧
      0 < LinearMap.trace ℝ A (LinearMap.mulLeft ℝ y) := by
  have hall : ∀ n : ℕ, 1 ≤ n → algPow A n = ⊤ := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; exact algPow_one A
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        rw [algPow_succ_of_pos A hk1, ih hk1]; simpa [algPow_two] using hsq
  refine lem_algebra_exists_idempotent_of_not_nilpotent ?_
  rintro ⟨N, hN, hbot⟩; exact top_ne_bot ((hall N hN).symm.trans hbot)

end AssociativeAlgebraLemmas

end Papers.arxiv_2610_34820
