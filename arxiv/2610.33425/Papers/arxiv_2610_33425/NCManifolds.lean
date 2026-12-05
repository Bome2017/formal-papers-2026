module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Noncommutative Universe, NC Manifolds, and Dimension Obstructions

This module formalizes Section 2 (`NC sets`, `NC functions`, `holomorphic nc-functions`,
`nc-mappings`, `nc-atlases`, `nc-manifolds`) and the Section 1 dimension obstructions
(`lines 85–156`) of Jiachen Lu, *Noncommutative algebraic sets are not generically nc manifolds*
(`arXiv:2610.33425v1`):

* **Noncommutative universe $\mathbb{M}^n$ and free polynomial evaluation**:
  `NCUniverse`, `ncDirectSumSingle`, `ncDirectSum`,
  `ncConjSingle`, `ncConj`, `freeEval`, `freeEvalNC`,
  `ncZeroLocusAt`, `ncZeroLocus`, and `commZeroLocusAt`, together with
  gradedness, direct-sum preservation (`freeEval_ncDirectSum`), and joint-similarity
  preservation (`freeEval_ncConj`).
* **NC sets, NC functions, holomorphic NC functions, and NC mappings**:
  `IsNCSet`, `isNCSet_ncZeroLocus`, `IsNCFun`,
  `IsLocallyBoundedNCFun`, `IsHolomorphicNCFun`, and `IsNCMapping`,
  with concrete non-degenerate instantiations (`isHolomorphicNCFun_freeEvalNC`,
  `pauliAnticommPair`, `pauliAnticommPair_mem_ncZeroLocusAt`,
  `pauliAnticommPair_not_commute`).
* **NC charts, NC atlases, and NC manifolds**:
  `NCChart`, `ncTransition`, `IsNCAtlas`, `IsNCManifold`, and the
  canonical coordinate atlas `isNCAtlas_singleton_ncUniverse` on `NCUniverse n`.
* **Section 1 algebraic and analytic graph/parametrization dimension obstructions**:
  `not_subset_image_poly_of_dim_gt`, `not_subset_iUnion_image_poly_of_dim_gt`,
  `not_subset_image_contDiffOn_of_dimH_ge`, and concrete `d = 2` algebraic and
  complex-analytic `5`-dimensional witnesses inside the `2 × 2` anticommuting locus
  $\{(X, Y) \in \mathbb{M}_2^2 \mid X Y + Y X = 0\}$.

## Main declarations

* `NCUniverse`, `ncDirectSumSingle`, `ncDirectSum`,
  `ncConjSingle`, `ncConj`, `freeEval`, `freeEvalNC`,
  `freeEval_ncDirectSum`, `freeEval_ncConj`, `ncZeroLocusAt`,
  `ncZeroLocus`, `commZeroLocusAt`
* `IsNCSet`, `isNCSet_ncZeroLocus`, `gradedMatrix`, `IsNCFun`,
  `IsLocallyBoundedNCFun`, `IsHolomorphicNCFun`, `ncComponent`,
  `IsNCMapping`, `isHolomorphicNCFun_freeEvalNC`
* `NCChart`, `NCChart.univ`, `ncTransition`, `IsNCAtlas`,
  `IsNCManifold`, `isNCAtlas_singleton_ncUniverse`,
  `isNCManifold_ncUniverse`
* `pauliX`, `pauliZ`, `pauliAnticommPair`,
  `anticommPoly`, `pauliAnticommPair_mem_ncZeroLocusAt`,
  `pauliAnticommPair_not_commute`
* `not_subset_image_poly_of_dim_gt`, `not_subset_iUnion_image_poly_of_dim_gt`,
  `not_subset_image_contDiffOn_of_dimH_ge`,
  `anticommCoordsSetFinTwo`, `anticommPairSetFinTwo`,
  `anticomm_fin_two_dim_ge_five`,
  `anticomm_fin_two_not_subset_image_poly`,
  `anticomm_fin_two_not_subset_iUnion_image_poly`,
  `anticomm_fin_two_dimH_ge_ten`,
  `anticomm_fin_two_not_subset_image_contDiffOn`,
  `anticomm_fin_two_not_subset_ball_image_contDiffOn`

## Source correspondence

* Source file `Noncommutative_algebraic_sets_are_not_generically_nc_manifolds_new.tex`
  in `arXiv:2610.33425v1`:
  * Section 1 (`lines 85–102`): `NCUniverse`, `freeEval`,
    `ncZeroLocusAt`, `ncZeroLocus`, `commZeroLocusAt`,
    `not_subset_image_poly_of_dim_gt`, `not_subset_iUnion_image_poly_of_dim_gt`,
    `not_subset_image_contDiffOn_of_dimH_ge`,
    `anticomm_fin_two_dim_ge_five`,
    `anticomm_fin_two_not_subset_image_poly`,
    `anticomm_fin_two_not_subset_iUnion_image_poly`,
    `anticomm_fin_two_dimH_ge_ten`,
    `anticomm_fin_two_not_subset_image_contDiffOn`,
    `anticomm_fin_two_not_subset_ball_image_contDiffOn`.
  * Section 2 (`lines 119–156`):
    * Graded, direct-sum, and joint-similarity properties (`lines 121–126`):
      `freeEvalNC_fst`, `freeEval_ncDirectSum`, `freeEval_ncConj`.
    * Definition 2.1 (`NC sets`, `lines 127–133`): `IsNCSet`,
      `isNCSet_ncZeroLocus`.
    * Definition 2.2 (`NC functions`, `holomorphic nc-functions`, `nc-mappings`, `lines 134–138`):
      `IsNCFun`, `IsLocallyBoundedNCFun`, `IsHolomorphicNCFun`,
      `IsNCMapping`, `isHolomorphicNCFun_freeEvalNC`.
    * Definition 2.3 (`NC manifolds`, `lines 139–155`): `NCChart`,
      `ncTransition`, `IsNCAtlas`, `IsNCManifold`,
      `isNCAtlas_singleton_ncUniverse`, `isNCManifold_ncUniverse`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Matrix Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2610_33425

/-! ### 1. Noncommutative Universe, Direct Sums, Joint Similarity, and Free Polynomials -/

/-- The $n$-dimensional noncommutative universe
$\mathbb{M}^n = \bigsqcup_{d=1}^\infty M_d(\mathbb{C})^n$, modeled as the sigma type
`(d : ℕ+) × (Fin n → Matrix (Fin d) (Fin d) ℂ)`. -/
abbrev NCUniverse (n : ℕ) : Type :=
  Σ d : ℕ+, (Fin n → Matrix (Fin d) (Fin d) ℂ)

/-- Direct sum $A \oplus B \in M_{d_1 + d_2}(\mathbb{C})$ of single square matrices
$A \in M_{d_1}(\mathbb{C})$ and $B \in M_{d_2}(\mathbb{C})$, formed as a block-diagonal matrix
reindexed along `finSumFinEquiv` and `finCongr`. -/
def ncDirectSumSingle {d₁ d₂ : ℕ+} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin ↑(d₁ + d₂)) (Fin ↑(d₁ + d₂)) ℂ :=
  Matrix.reindex (finSumFinEquiv.trans (finCongr (PNat.add_coe d₁ d₂).symm))
    (finSumFinEquiv.trans (finCongr (PNat.add_coe d₁ d₂).symm))
    (Matrix.fromBlocks A 0 0 B)

/-- Definitional expansion of `ncDirectSumSingle`. -/
theorem ncDirectSumSingle_def {d₁ d₂ : ℕ+} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    ncDirectSumSingle A B =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (PNat.add_coe d₁ d₂).symm))
        (finSumFinEquiv.trans (finCongr (PNat.add_coe d₁ d₂).symm))
        (Matrix.fromBlocks A 0 0 B) :=
  rfl

/-- Componentwise direct sum $x \oplus y \in M_{d_1 + d_2}(\mathbb{C})^n$ of matrix $n$-tuples
$x \in M_{d_1}(\mathbb{C})^n$ and $y \in M_{d_2}(\mathbb{C})^n$. -/
def ncDirectSum {n : ℕ} {d₁ d₂ : ℕ+} (x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ)
    (y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ) :
    Fin n → Matrix (Fin ↑(d₁ + d₂)) (Fin ↑(d₁ + d₂)) ℂ :=
  fun r ↦ ncDirectSumSingle (x r) (y r)

/-- Definitional expansion of `ncDirectSum`. -/
theorem ncDirectSum_def {n : ℕ} {d₁ d₂ : ℕ+} (x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ)
    (y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ) :
    ncDirectSum x y = fun r ↦ ncDirectSumSingle (x r) (y r) :=
  rfl

@[simp, grind =]
theorem ncDirectSum_apply {n : ℕ} {d₁ d₂ : ℕ+} (x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ)
    (y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ) (r : Fin n) :
    ncDirectSum x y r = ncDirectSumSingle (x r) (y r) :=
  rfl

private theorem ncDirectSumSingle_eq_reindexAlgEquiv {d₁ d₂ : ℕ+}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    ncDirectSumSingle A B =
      Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv.trans (finCongr (PNat.add_coe d₁ d₂).symm))
        (Matrix.fromBlocks A 0 0 B) :=
  rfl

@[simp, grind =]
theorem ncDirectSumSingle_zero {d₁ d₂ : ℕ+} :
    ncDirectSumSingle (0 : Matrix (Fin d₁) (Fin d₁) ℂ) (0 : Matrix (Fin d₂) (Fin d₂) ℂ) = 0 := by
  rw [ncDirectSumSingle_eq_reindexAlgEquiv, Matrix.fromBlocks_zero, map_zero]

@[simp, grind =]
theorem ncDirectSumSingle_one {d₁ d₂ : ℕ+} :
    ncDirectSumSingle (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  rw [ncDirectSumSingle_eq_reindexAlgEquiv, Matrix.fromBlocks_one, map_one]

@[simp, grind =]
theorem ncDirectSumSingle_add {d₁ d₂ : ℕ+} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    ncDirectSumSingle (A₁ + A₂) (B₁ + B₂) =
      ncDirectSumSingle A₁ B₁ + ncDirectSumSingle A₂ B₂ := by
  have hfb :
      Matrix.fromBlocks (A₁ + A₂) (0 : Matrix (Fin d₁) (Fin d₂) ℂ)
          (0 : Matrix (Fin d₂) (Fin d₁) ℂ) (B₁ + B₂) =
        Matrix.fromBlocks A₁ 0 0 B₁ + Matrix.fromBlocks A₂ 0 0 B₂ := by
    simpa using (Matrix.fromBlocks_add A₁ (0 : Matrix (Fin d₁) (Fin d₂) ℂ)
      (0 : Matrix (Fin d₂) (Fin d₁) ℂ) B₁ A₂ 0 0 B₂).symm
  rw [ncDirectSumSingle_eq_reindexAlgEquiv, ncDirectSumSingle_eq_reindexAlgEquiv,
    ncDirectSumSingle_eq_reindexAlgEquiv, hfb, map_add]

@[simp, grind =]
theorem ncDirectSumSingle_smul {d₁ d₂ : ℕ+} (c : ℂ) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    ncDirectSumSingle (c • A) (c • B) = c • ncDirectSumSingle A B := by
  have hfb :
      Matrix.fromBlocks (c • A) (0 : Matrix (Fin d₁) (Fin d₂) ℂ)
          (0 : Matrix (Fin d₂) (Fin d₁) ℂ) (c • B) =
        c • Matrix.fromBlocks A 0 0 B := by
    simpa using (Matrix.fromBlocks_smul c A (0 : Matrix (Fin d₁) (Fin d₂) ℂ)
      (0 : Matrix (Fin d₂) (Fin d₁) ℂ) B).symm
  rw [ncDirectSumSingle_eq_reindexAlgEquiv, ncDirectSumSingle_eq_reindexAlgEquiv, hfb, map_smul]

@[simp, grind =]
theorem ncDirectSumSingle_mul {d₁ d₂ : ℕ+} (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    ncDirectSumSingle (A₁ * A₂) (B₁ * B₂) =
      ncDirectSumSingle A₁ B₁ * ncDirectSumSingle A₂ B₂ := by
  have hfb :
      Matrix.fromBlocks (A₁ * A₂) (0 : Matrix (Fin d₁) (Fin d₂) ℂ)
          (0 : Matrix (Fin d₂) (Fin d₁) ℂ) (B₁ * B₂) =
        Matrix.fromBlocks A₁ 0 0 B₁ * Matrix.fromBlocks A₂ 0 0 B₂ := by
    simp [Matrix.fromBlocks_multiply]
  rw [ncDirectSumSingle_eq_reindexAlgEquiv, ncDirectSumSingle_eq_reindexAlgEquiv,
    ncDirectSumSingle_eq_reindexAlgEquiv, hfb, map_mul]

@[simp]
theorem ncDirectSumSingle_algebraMap {d₁ d₂ : ℕ+} (c : ℂ) :
    ncDirectSumSingle (algebraMap ℂ (Matrix (Fin d₁) (Fin d₁) ℂ) c)
        (algebraMap ℂ (Matrix (Fin d₂) (Fin d₂) ℂ) c) =
      algebraMap ℂ (Matrix (Fin ↑(d₁ + d₂)) (Fin ↑(d₁ + d₂)) ℂ) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, ncDirectSumSingle_smul, ncDirectSumSingle_one]

/-- Similarity conjugation $S A S^{-1}$ of a single matrix $A \in M_d(\mathbb{C})$ by
$S \in \mathrm{GL}_d(\mathbb{C})$. -/
def ncConjSingle {d : ℕ+} (S : GL (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  S.val * A * S.inv

/-- Definitional expansion of `ncConjSingle`. -/
theorem ncConjSingle_def {d : ℕ+} (S : GL (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ncConjSingle S A = S.val * A * S.inv :=
  rfl

/-- Joint similarity conjugation $S x S^{-1} = (S x_1 S^{-1}, \dots, S x_n S^{-1})$ of an $n$-tuple
$x \in M_d(\mathbb{C})^n$ by $S \in \mathrm{GL}_d(\mathbb{C})$. -/
def ncConj {n : ℕ} {d : ℕ+} (S : GL (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Fin n → Matrix (Fin d) (Fin d) ℂ :=
  fun r ↦ S.val * x r * S.inv

/-- Definitional expansion of `ncConj`. -/
theorem ncConj_def {n : ℕ} {d : ℕ+} (S : GL (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ncConj S x = fun r ↦ S.val * x r * S.inv :=
  rfl

@[simp, grind =]
theorem ncConj_apply {n : ℕ} {d : ℕ+} (S : GL (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (r : Fin n) :
    ncConj S x r = S.val * x r * S.inv :=
  rfl

@[simp]
theorem ncConj_one {n : ℕ} {d : ℕ+} (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ncConj (1 : GL (Fin d) ℂ) x = x := by
  ext r i j
  simp

@[simp]
theorem ncConj_mul {n : ℕ} {d : ℕ+} (S T : GL (Fin d) ℂ) (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ncConj (S * T) x = ncConj S (ncConj T x) := by
  ext r i j
  simp [ncConj_def, Matrix.mul_assoc]

/-- Evaluation of a free polynomial $p \in \mathbb{C}\langle x_1, \dots, x_n \rangle$ on a matrix
tuple $x \in M_d(\mathbb{C})^n$, defined via the universal property `FreeAlgebra.lift`. -/
noncomputable def freeEval {n : ℕ} {d : ℕ+} (p : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  FreeAlgebra.lift ℂ x p

/-- Definitional expansion of `freeEval`. -/
theorem freeEval_def {n : ℕ} {d : ℕ+} (p : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval p x = FreeAlgebra.lift ℂ x p :=
  rfl

@[simp, grind =]
theorem freeEval_ι {n : ℕ} {d : ℕ+} (r : Fin n) (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (FreeAlgebra.ι ℂ r) x = x r :=
  FreeAlgebra.lift_ι_apply x r

@[simp, grind =]
theorem freeEval_algebraMap {n : ℕ} {d : ℕ+} (c : ℂ) (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (algebraMap ℂ (FreeAlgebra ℂ (Fin n)) c) x =
      algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) c :=
  AlgHom.commutes (FreeAlgebra.lift ℂ x) c

@[simp, grind =]
theorem freeEval_zero {n : ℕ} {d : ℕ+} (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (0 : FreeAlgebra ℂ (Fin n)) x = 0 :=
  map_zero (FreeAlgebra.lift ℂ x)

@[simp, grind =]
theorem freeEval_one {n : ℕ} {d : ℕ+} (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (1 : FreeAlgebra ℂ (Fin n)) x = 1 :=
  map_one (FreeAlgebra.lift ℂ x)

@[simp, grind =]
theorem freeEval_add {n : ℕ} {d : ℕ+} (p q : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (p + q) x = freeEval p x + freeEval q x :=
  map_add (FreeAlgebra.lift ℂ x) p q

@[simp, grind =]
theorem freeEval_sub {n : ℕ} {d : ℕ+} (p q : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (p - q) x = freeEval p x - freeEval q x :=
  map_sub (FreeAlgebra.lift ℂ x) p q

@[simp, grind =]
theorem freeEval_smul {n : ℕ} {d : ℕ+} (c : ℂ) (p : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (c • p) x = c • freeEval p x :=
  map_smul (FreeAlgebra.lift ℂ x) c p

@[simp, grind =]
theorem freeEval_mul {n : ℕ} {d : ℕ+} (p q : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval (p * q) x = freeEval p x * freeEval q x :=
  map_mul (FreeAlgebra.lift ℂ x) p q

/-- Free polynomial evaluation preserves direct sums:
$p(x \oplus y) = p(x) \oplus p(y)$. -/
theorem freeEval_ncDirectSum {n : ℕ} {d₁ d₂ : ℕ+} (p : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ) (y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ) :
    freeEval p (ncDirectSum x y) = ncDirectSumSingle (freeEval p x) (freeEval p y) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    simp
  | grade1 r =>
    rw [freeEval_ι, freeEval_ι, freeEval_ι, ncDirectSum_apply]
  | mul p q hp hq =>
    rw [freeEval_mul, freeEval_mul, freeEval_mul, hp, hq, ncDirectSumSingle_mul]
  | add p q hp hq =>
    rw [freeEval_add, freeEval_add, freeEval_add, hp, hq, ncDirectSumSingle_add]

/-- Free polynomial evaluation preserves joint similarity:
$p(S x S^{-1}) = S p(x) S^{-1}$ for every $S \in \mathrm{GL}_d(\mathbb{C})$. -/
theorem freeEval_ncConj {n : ℕ} {d : ℕ+} (p : FreeAlgebra ℂ (Fin n)) (S : GL (Fin d) ℂ)
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    freeEval p (ncConj S x) = ncConjSingle S (freeEval p x) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [freeEval_algebraMap, freeEval_algebraMap, ncConjSingle_def,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, S.val_inv]
  | grade1 r =>
    simp [ncConjSingle_def]
  | mul p q hp hq =>
    rw [freeEval_mul, freeEval_mul, hp, hq, ncConjSingle_def, ncConjSingle_def, ncConjSingle_def]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc S.inv S.val _, S.inv_val, one_mul]
  | add p q hp hq =>
    rw [freeEval_add, freeEval_add, hp, hq, ncConjSingle_def, ncConjSingle_def, ncConjSingle_def,
      Matrix.mul_add, Matrix.add_mul]

/-- Graded map $\mathbb{M}^n \to \mathbb{M}^1$ induced by a free polynomial
$p \in \mathbb{C}\langle x_1, \dots, x_n \rangle$. -/
noncomputable def freeEvalNC {n : ℕ} (p : FreeAlgebra ℂ (Fin n)) :
    NCUniverse n → NCUniverse 1 :=
  fun ⟨d, x⟩ ↦ ⟨d, fun _ ↦ freeEval p x⟩

/-- Definitional expansion of `freeEvalNC`. -/
theorem freeEvalNC_def {n : ℕ} (p : FreeAlgebra ℂ (Fin n)) (u : NCUniverse n) :
    freeEvalNC p u = ⟨u.1, fun _ ↦ freeEval p u.2⟩ :=
  rfl

@[simp, grind =]
theorem freeEvalNC_fst {n : ℕ} (p : FreeAlgebra ℂ (Fin n)) (u : NCUniverse n) :
    (freeEvalNC p u).1 = u.1 :=
  rfl

@[simp, grind =]
theorem freeEvalNC_snd {n : ℕ} {d : ℕ+} (p : FreeAlgebra ℂ (Fin n))
    (x : Fin n → Matrix (Fin d) (Fin d) ℂ) (i : Fin 1) :
    (freeEvalNC p ⟨d, x⟩).2 i = freeEval p x :=
  rfl

/-- Level-$d$ noncommutative zero locus
$\{x \in M_d(\mathbb{C})^n \mid \forall p \in S,\, p(x) = 0\}$ of a set $S$ of free polynomials. -/
def ncZeroLocusAt {n : ℕ} (d : ℕ+) (S : Set (FreeAlgebra ℂ (Fin n))) :
    Set (Fin n → Matrix (Fin d) (Fin d) ℂ) :=
  {x | ∀ p ∈ S, freeEval p x = 0}

/-- Definitional expansion of `ncZeroLocusAt`. -/
theorem ncZeroLocusAt_def {n : ℕ} (d : ℕ+) (S : Set (FreeAlgebra ℂ (Fin n))) :
    ncZeroLocusAt d S = {x | ∀ p ∈ S, freeEval p x = 0} :=
  rfl

@[simp, grind =]
theorem mem_ncZeroLocusAt_iff {n : ℕ} {d : ℕ+} {S : Set (FreeAlgebra ℂ (Fin n))}
    {x : Fin n → Matrix (Fin d) (Fin d) ℂ} :
    x ∈ ncZeroLocusAt d S ↔ ∀ p ∈ S, freeEval p x = 0 :=
  Iff.rfl

/-- Graded noncommutative zero locus $\{u \in \mathbb{M}^n \mid \forall p \in S,\, p(u) = 0\}$
across all matrix sizes $d \in \mathbb{N}_+$. -/
def ncZeroLocus {n : ℕ} (S : Set (FreeAlgebra ℂ (Fin n))) : Set (NCUniverse n) :=
  {u | u.2 ∈ ncZeroLocusAt u.1 S}

/-- Definitional expansion of `ncZeroLocus`. -/
theorem ncZeroLocus_def {n : ℕ} (S : Set (FreeAlgebra ℂ (Fin n))) :
    ncZeroLocus S = {u | u.2 ∈ ncZeroLocusAt u.1 S} :=
  rfl

@[simp, grind =]
theorem mem_ncZeroLocus_iff {n : ℕ} {S : Set (FreeAlgebra ℂ (Fin n))} {u : NCUniverse n} :
    u ∈ ncZeroLocus S ↔ ∀ p ∈ S, freeEval p u.2 = 0 :=
  Iff.rfl

/-- Level-$d$ commutative zero locus of $S \subseteq \mathbb{C}\langle x_1, \dots, x_n \rangle$,
consisting of pairwise commuting $n$-tuples $x \in M_d(\mathbb{C})^n$ on which every $p \in S$
vanishes. -/
def commZeroLocusAt {n : ℕ} (d : ℕ+) (S : Set (FreeAlgebra ℂ (Fin n))) :
    Set (Fin n → Matrix (Fin d) (Fin d) ℂ) :=
  {x | (∀ p ∈ S, freeEval p x = 0) ∧ ∀ r s : Fin n, Commute (x r) (x s)}

/-- Definitional expansion of `commZeroLocusAt`. -/
theorem commZeroLocusAt_def {n : ℕ} (d : ℕ+) (S : Set (FreeAlgebra ℂ (Fin n))) :
    commZeroLocusAt d S =
      {x | (∀ p ∈ S, freeEval p x = 0) ∧ ∀ r s : Fin n, Commute (x r) (x s)} :=
  rfl

@[simp, grind =]
theorem mem_commZeroLocusAt_iff {n : ℕ} {d : ℕ+} {S : Set (FreeAlgebra ℂ (Fin n))}
    {x : Fin n → Matrix (Fin d) (Fin d) ℂ} :
    x ∈ commZeroLocusAt d S ↔
      (∀ p ∈ S, freeEval p x = 0) ∧ ∀ r s : Fin n, Commute (x r) (x s) :=
  Iff.rfl

/-- Every point of the commutative zero locus at level $d$ lies in the noncommutative zero locus
at level $d$. -/
theorem commZeroLocusAt_subset_ncZeroLocusAt {n : ℕ} (d : ℕ+) (S : Set (FreeAlgebra ℂ (Fin n))) :
    commZeroLocusAt d S ⊆ ncZeroLocusAt d S :=
  fun _ hx ↦ hx.1

/-! ### 2. NC Sets, NC Functions, Holomorphic NC Functions, and NC Mappings -/

/-- A subset $D \subseteq \mathbb{M}^n$ is an *nc-set* if it is closed under direct sums across
all matrix sizes $d_1, d_2 \in \mathbb{N}_+$. -/
def IsNCSet {n : ℕ} (D : Set (NCUniverse n)) : Prop :=
  ∀ {d₁ d₂ : ℕ+} {x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ}
    {y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ},
    ⟨d₁, x⟩ ∈ D → ⟨d₂, y⟩ ∈ D → ⟨d₁ + d₂, ncDirectSum x y⟩ ∈ D

/-- Definitional expansion of `IsNCSet`. -/
theorem isNCSet_def {n : ℕ} (D : Set (NCUniverse n)) :
    IsNCSet D = ∀ {d₁ d₂ : ℕ+} {x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ}
      {y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ},
      ⟨d₁, x⟩ ∈ D → ⟨d₂, y⟩ ∈ D → ⟨d₁ + d₂, ncDirectSum x y⟩ ∈ D :=
  rfl

@[simp, grind =]
theorem isNCSet_iff {n : ℕ} {D : Set (NCUniverse n)} :
    IsNCSet D ↔ ∀ {d₁ d₂ : ℕ+} {x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ}
      {y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ},
      ⟨d₁, x⟩ ∈ D → ⟨d₂, y⟩ ∈ D → ⟨d₁ + d₂, ncDirectSum x y⟩ ∈ D :=
  Iff.rfl

/-- The empty subset of $\mathbb{M}^n$ is an nc-set. -/
theorem isNCSet_empty (n : ℕ) : IsNCSet (∅ : Set (NCUniverse n)) :=
  fun hx _ ↦ False.elim hx

/-- The entire noncommutative universe $\mathbb{M}^n$ is an nc-set. -/
theorem isNCSet_univ (n : ℕ) : IsNCSet (Set.univ : Set (NCUniverse n)) :=
  fun _ _ ↦ trivial

/-- Binary intersection preserves `IsNCSet`. -/
theorem IsNCSet.inter {n : ℕ} {D₁ D₂ : Set (NCUniverse n)} (h₁ : IsNCSet D₁) (h₂ : IsNCSet D₂) :
    IsNCSet (D₁ ∩ D₂) :=
  fun hx hy ↦ ⟨h₁ hx.1 hy.1, h₂ hx.2 hy.2⟩

/-- Every noncommutative algebraic zero locus `ncZeroLocus S` is an nc-set. -/
theorem isNCSet_ncZeroLocus {n : ℕ} (S : Set (FreeAlgebra ℂ (Fin n))) :
    IsNCSet (ncZeroLocus S) := by
  intro d₁ d₂ x y hx hy p hp
  change freeEval p (ncDirectSum x y) = 0
  rw [freeEval_ncDirectSum, hx p hp, hy p hp, ncDirectSumSingle_zero]

/-- Extract the underlying $d \times d$ matrix of `u : NCUniverse 1` when `u.1 = d`, returning `0`
if `u.1 ≠ d`. -/
def gradedMatrix (d : ℕ+) (u : NCUniverse 1) : Matrix (Fin d) (Fin d) ℂ :=
  if h : u.1 = d then
    Matrix.reindex (finCongr (congrArg PNat.val h)) (finCongr (congrArg PNat.val h)) (u.2 0)
  else
    0

/-- Definitional expansion of `gradedMatrix`. -/
theorem gradedMatrix_def (d : ℕ+) (u : NCUniverse 1) :
    gradedMatrix d u =
      if h : u.1 = d then
        Matrix.reindex (finCongr (congrArg PNat.val h)) (finCongr (congrArg PNat.val h)) (u.2 0)
      else
        0 :=
  rfl

@[simp, grind =]
theorem gradedMatrix_mk {d : ℕ+} (y : Fin 1 → Matrix (Fin d) (Fin d) ℂ) :
    gradedMatrix d ⟨d, y⟩ = y 0 := by
  rw [gradedMatrix_def, dite_eq_left rfl]
  ext i j
  rfl

/-- Reconstructing `u : NCUniverse 1` from `gradedMatrix d u` when `u.1 = d`. -/
theorem mk_gradedMatrix_of_fst_eq {d : ℕ+} {u : NCUniverse 1} (h : u.1 = d) :
    (⟨d, fun _ ↦ gradedMatrix d u⟩ : NCUniverse 1) = u := by
  rcases u with ⟨d', y⟩
  dsimp only at h
  subst h
  rw [gradedMatrix_mk]
  congr
  ext i
  fin_cases i
  rfl

/-- An *nc-function* on $D \subseteq \mathbb{M}^n$ is a map $f : \mathbb{M}^n \to \mathbb{M}^1$
whose domain $D$ is an nc-set and which is graded, preserves direct sums on $D$, and preserves
joint similarities whenever both $x$ and $S x S^{-1}$ lie in $D$. -/
def IsNCFun {n : ℕ} (D : Set (NCUniverse n)) (f : NCUniverse n → NCUniverse 1) : Prop :=
  IsNCSet D ∧
  (∀ u ∈ D, (f u).1 = u.1) ∧
  (∀ {d₁ d₂ : ℕ+} {x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ}
      {y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ},
      ⟨d₁, x⟩ ∈ D → ⟨d₂, y⟩ ∈ D →
      gradedMatrix (d₁ + d₂) (f ⟨d₁ + d₂, ncDirectSum x y⟩) =
        ncDirectSumSingle (gradedMatrix d₁ (f ⟨d₁, x⟩)) (gradedMatrix d₂ (f ⟨d₂, y⟩))) ∧
  (∀ {d : ℕ+} (S : GL (Fin d) ℂ) {x : Fin n → Matrix (Fin d) (Fin d) ℂ},
      ⟨d, x⟩ ∈ D → ⟨d, ncConj S x⟩ ∈ D →
      gradedMatrix d (f ⟨d, ncConj S x⟩) = ncConjSingle S (gradedMatrix d (f ⟨d, x⟩)))

/-- Definitional expansion of `IsNCFun`. -/
theorem isNCFun_def {n : ℕ} (D : Set (NCUniverse n)) (f : NCUniverse n → NCUniverse 1) :
    IsNCFun D f =
      (IsNCSet D ∧
        (∀ u ∈ D, (f u).1 = u.1) ∧
        (∀ {d₁ d₂ : ℕ+} {x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ}
            {y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ},
            ⟨d₁, x⟩ ∈ D → ⟨d₂, y⟩ ∈ D →
            gradedMatrix (d₁ + d₂) (f ⟨d₁ + d₂, ncDirectSum x y⟩) =
              ncDirectSumSingle (gradedMatrix d₁ (f ⟨d₁, x⟩)) (gradedMatrix d₂ (f ⟨d₂, y⟩))) ∧
        (∀ {d : ℕ+} (S : GL (Fin d) ℂ) {x : Fin n → Matrix (Fin d) (Fin d) ℂ},
            ⟨d, x⟩ ∈ D → ⟨d, ncConj S x⟩ ∈ D →
            gradedMatrix d (f ⟨d, ncConj S x⟩) = ncConjSingle S (gradedMatrix d (f ⟨d, x⟩)))) :=
  rfl

@[simp, grind =]
theorem isNCFun_iff {n : ℕ} {D : Set (NCUniverse n)} {f : NCUniverse n → NCUniverse 1} :
    IsNCFun D f ↔
      IsNCSet D ∧
        (∀ u ∈ D, (f u).1 = u.1) ∧
        (∀ {d₁ d₂ : ℕ+} {x : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ}
            {y : Fin n → Matrix (Fin d₂) (Fin d₂) ℂ},
            ⟨d₁, x⟩ ∈ D → ⟨d₂, y⟩ ∈ D →
            gradedMatrix (d₁ + d₂) (f ⟨d₁ + d₂, ncDirectSum x y⟩) =
              ncDirectSumSingle (gradedMatrix d₁ (f ⟨d₁, x⟩)) (gradedMatrix d₂ (f ⟨d₂, y⟩))) ∧
        (∀ {d : ℕ+} (S : GL (Fin d) ℂ) {x : Fin n → Matrix (Fin d) (Fin d) ℂ},
            ⟨d, x⟩ ∈ D → ⟨d, ncConj S x⟩ ∈ D →
            gradedMatrix d (f ⟨d, ncConj S x⟩) = ncConjSingle S (gradedMatrix d (f ⟨d, x⟩))) :=
  Iff.rfl

/-- An nc-function restricted to an nc-subset $W \subseteq D$ remains an nc-function on $W$. -/
theorem IsNCFun.mono {n : ℕ} {W D : Set (NCUniverse n)} {f : NCUniverse n → NCUniverse 1}
    (hf : IsNCFun D f) (hW : IsNCSet W) (hWD : W ⊆ D) :
    IsNCFun W f :=
  ⟨hW, fun u hu ↦ hf.2.1 u (hWD hu),
    fun hx hy ↦ hf.2.2.1 (hWD hx) (hWD hy),
    fun S _ hx hSx ↦ hf.2.2.2 S (hWD hx) (hWD hSx)⟩

/-- Two maps agreeing on an nc-set $D$ simultaneously satisfy `IsNCFun`. -/
theorem IsNCFun.congr {n : ℕ} {D : Set (NCUniverse n)} {f g : NCUniverse n → NCUniverse 1}
    (hf : IsNCFun D f) (hfg : EqOn f g D) :
    IsNCFun D g := by
  refine ⟨hf.1, fun u hu ↦ ?_, fun hx hy ↦ ?_, fun S _ hx hSx ↦ ?_⟩
  · rw [← hfg hu]
    exact hf.2.1 u hu
  · rw [← hfg (hf.1 hx hy), ← hfg hx, ← hfg hy]
    exact hf.2.2.1 hx hy
  · rw [← hfg hSx, ← hfg hx]
    exact hf.2.2.2 S hx hSx

/-- A map $f : \mathbb{M}^n \to \mathbb{M}^1$ is a *locally bounded nc-function* on
$D \subseteq \mathbb{M}^n$ if it is an nc-function on $D$ and at each level $d \in \mathbb{N}_+$,
every $x$ with $\langle d, x \rangle \in D$ admits an open neighborhood
$U \subseteq M_d(\mathbb{C})^n$ on which $\lVert f(d, y) \rVert \le C$ for all
$y \in U$ with $\langle d, y \rangle \in D$. -/
def IsLocallyBoundedNCFun {n : ℕ} (D : Set (NCUniverse n)) (f : NCUniverse n → NCUniverse 1) :
    Prop :=
  IsNCFun D f ∧
  ∀ (d : ℕ+) (x : Fin n → Matrix (Fin d) (Fin d) ℂ), ⟨d, x⟩ ∈ D →
    ∃ (U : Set (Fin n → Matrix (Fin d) (Fin d) ℂ)) (C : ℝ),
      IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ⟨d, y⟩ ∈ D → ‖gradedMatrix d (f ⟨d, y⟩)‖ ≤ C

/-- Definitional expansion of `IsLocallyBoundedNCFun`. -/
theorem isLocallyBoundedNCFun_def {n : ℕ} (D : Set (NCUniverse n))
    (f : NCUniverse n → NCUniverse 1) :
    IsLocallyBoundedNCFun D f =
      (IsNCFun D f ∧
        ∀ (d : ℕ+) (x : Fin n → Matrix (Fin d) (Fin d) ℂ), ⟨d, x⟩ ∈ D →
          ∃ (U : Set (Fin n → Matrix (Fin d) (Fin d) ℂ)) (C : ℝ),
            IsOpen U ∧ x ∈ U ∧
            ∀ y ∈ U, ⟨d, y⟩ ∈ D → ‖gradedMatrix d (f ⟨d, y⟩)‖ ≤ C) :=
  rfl

@[simp, grind =]
theorem isLocallyBoundedNCFun_iff {n : ℕ} {D : Set (NCUniverse n)}
    {f : NCUniverse n → NCUniverse 1} :
    IsLocallyBoundedNCFun D f ↔
      IsNCFun D f ∧
        ∀ (d : ℕ+) (x : Fin n → Matrix (Fin d) (Fin d) ℂ), ⟨d, x⟩ ∈ D →
          ∃ (U : Set (Fin n → Matrix (Fin d) (Fin d) ℂ)) (C : ℝ),
            IsOpen U ∧ x ∈ U ∧
            ∀ y ∈ U, ⟨d, y⟩ ∈ D → ‖gradedMatrix d (f ⟨d, y⟩)‖ ≤ C :=
  Iff.rfl

/-- By Definition 2.2 of the source paper, a *holomorphic nc-function* on $D \subseteq \mathbb{M}^n$
is defined as a locally bounded nc-function on $D$. -/
def IsHolomorphicNCFun {n : ℕ} (D : Set (NCUniverse n)) (f : NCUniverse n → NCUniverse 1) : Prop :=
  IsLocallyBoundedNCFun D f

/-- Definitional expansion of `IsHolomorphicNCFun`. -/
theorem isHolomorphicNCFun_def {n : ℕ} (D : Set (NCUniverse n)) (f : NCUniverse n → NCUniverse 1) :
    IsHolomorphicNCFun D f = IsLocallyBoundedNCFun D f :=
  rfl

@[simp, grind =]
theorem isHolomorphicNCFun_iff {n : ℕ} {D : Set (NCUniverse n)} {f : NCUniverse n → NCUniverse 1} :
    IsHolomorphicNCFun D f ↔ IsLocallyBoundedNCFun D f :=
  Iff.rfl

/-- Restriction of a holomorphic nc-function to an nc-subset $W \subseteq D$. -/
theorem IsHolomorphicNCFun.mono {n : ℕ} {W D : Set (NCUniverse n)}
    {f : NCUniverse n → NCUniverse 1} (hf : IsHolomorphicNCFun D f) (hW : IsNCSet W)
    (hWD : W ⊆ D) :
    IsHolomorphicNCFun W f := by
  refine ⟨hf.1.mono hW hWD, fun d x hx ↦ ?_⟩
  obtain ⟨U, C, hUo, hxU, hbound⟩ := hf.2 d x (hWD hx)
  exact ⟨U, C, hUo, hxU, fun y hyU hyW ↦ hbound y hyU (hWD hyW)⟩

/-- Agreement on $D$ preserves `IsHolomorphicNCFun`. -/
theorem IsHolomorphicNCFun.congr {n : ℕ} {D : Set (NCUniverse n)}
    {f g : NCUniverse n → NCUniverse 1} (hf : IsHolomorphicNCFun D f) (hfg : EqOn f g D) :
    IsHolomorphicNCFun D g := by
  refine ⟨hf.1.congr hfg, fun d x hx ↦ ?_⟩
  obtain ⟨U, C, hUo, hxU, hbound⟩ := hf.2 d x hx
  refine ⟨U, C, hUo, hxU, fun y hyU hyD ↦ ?_⟩
  rw [← hfg hyD]
  exact hbound y hyU hyD

/-- The $j$-th scalar/matrix-component map $\mathbb{M}^n \to \mathbb{M}^1$ of a mapping
$F : \mathbb{M}^n \to \mathbb{M}^k$. -/
def ncComponent {n k : ℕ} (F : NCUniverse n → NCUniverse k) (j : Fin k) :
    NCUniverse n → NCUniverse 1 :=
  fun u ↦ ⟨(F u).1, fun _ ↦ (F u).2 j⟩

/-- Definitional expansion of `ncComponent`. -/
theorem ncComponent_def {n k : ℕ} (F : NCUniverse n → NCUniverse k) (j : Fin k)
    (u : NCUniverse n) :
    ncComponent F j u = ⟨(F u).1, fun _ ↦ (F u).2 j⟩ :=
  rfl

@[simp, grind =]
theorem ncComponent_fst {n k : ℕ} (F : NCUniverse n → NCUniverse k) (j : Fin k)
    (u : NCUniverse n) :
    (ncComponent F j u).1 = (F u).1 :=
  rfl

@[simp, grind =]
theorem ncComponent_snd {n k : ℕ} (F : NCUniverse n → NCUniverse k) (j : Fin k)
    (u : NCUniverse n) (i : Fin 1) :
    (ncComponent F j u).2 i = (F u).2 j :=
  rfl

/-- An *nc-mapping* on $D \subseteq \mathbb{M}^n$ into $\mathbb{M}^k$ is a graded map
$F : \mathbb{M}^n \to \mathbb{M}^k$ on an nc-set $D$ whose components `ncComponent F j`
($j \in \mathrm{Fin}\, k$) are holomorphic nc-functions on $D$. -/
def IsNCMapping {n k : ℕ} (D : Set (NCUniverse n)) (F : NCUniverse n → NCUniverse k) : Prop :=
  IsNCSet D ∧
  (∀ u ∈ D, (F u).1 = u.1) ∧
  ∀ j : Fin k, IsHolomorphicNCFun D (ncComponent F j)

/-- Definitional expansion of `IsNCMapping`. -/
theorem isNCMapping_def {n k : ℕ} (D : Set (NCUniverse n)) (F : NCUniverse n → NCUniverse k) :
    IsNCMapping D F =
      (IsNCSet D ∧
        (∀ u ∈ D, (F u).1 = u.1) ∧
        ∀ j : Fin k, IsHolomorphicNCFun D (ncComponent F j)) :=
  rfl

@[simp, grind =]
theorem isNCMapping_iff {n k : ℕ} {D : Set (NCUniverse n)} {F : NCUniverse n → NCUniverse k} :
    IsNCMapping D F ↔
      IsNCSet D ∧
        (∀ u ∈ D, (F u).1 = u.1) ∧
        ∀ j : Fin k, IsHolomorphicNCFun D (ncComponent F j) :=
  Iff.rfl

/-- Restriction of an nc-mapping to an nc-subset $W \subseteq D$. -/
theorem IsNCMapping.mono {n k : ℕ} {W D : Set (NCUniverse n)} {F : NCUniverse n → NCUniverse k}
    (hF : IsNCMapping D F) (hW : IsNCSet W) (hWD : W ⊆ D) :
    IsNCMapping W F :=
  ⟨hW, fun u hu ↦ hF.2.1 u (hWD hu), fun j ↦ (hF.2.2 j).mono hW hWD⟩

/-- Agreement on $D$ preserves `IsNCMapping`. -/
theorem IsNCMapping.congr {n k : ℕ} {D : Set (NCUniverse n)}
    {F G : NCUniverse n → NCUniverse k} (hF : IsNCMapping D F) (hFG : EqOn F G D) :
    IsNCMapping D G := by
  refine ⟨hF.1, fun u hu ↦ ?_, fun j ↦ (hF.2.2 j).congr fun u hu ↦ ?_⟩
  · rw [← hFG hu]
    exact hF.2.1 u hu
  · rw [ncComponent_def, ncComponent_def, hFG hu]

private theorem continuous_freeEval {n : ℕ} {d : ℕ+} (p : FreeAlgebra ℂ (Fin n)) :
    Continuous (fun x : Fin n → Matrix (Fin d) (Fin d) ℂ ↦ freeEval p x) := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    have hfun : (fun x : Fin n → Matrix (Fin d) (Fin d) ℂ ↦
        freeEval (algebraMap ℂ (FreeAlgebra ℂ (Fin n)) c) x) =
        fun _ ↦ algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) c := by
      ext x i j
      rw [freeEval_algebraMap]
    rw [hfun]
    exact continuous_const
  | grade1 r =>
    have hfun : (fun x : Fin n → Matrix (Fin d) (Fin d) ℂ ↦ freeEval (FreeAlgebra.ι ℂ r) x) =
        fun x ↦ x r := by
      ext x i j
      rw [freeEval_ι]
    rw [hfun]
    exact continuous_apply r
  | mul p q hp hq =>
    have hfun : (fun x : Fin n → Matrix (Fin d) (Fin d) ℂ ↦ freeEval (p * q) x) =
        fun x ↦ freeEval p x * freeEval q x := by
      ext x i j
      rw [freeEval_mul]
    rw [hfun]
    exact hp.mul hq
  | add p q hp hq =>
    have hfun : (fun x : Fin n → Matrix (Fin d) (Fin d) ℂ ↦ freeEval (p + q) x) =
        fun x ↦ freeEval p x + freeEval q x := by
      ext x i j
      rw [freeEval_add]
    rw [hfun]
    exact hp.add hq

/-- Every free polynomial $p \in \mathbb{C}\langle x_1, \dots, x_n \rangle$ defines a global
holomorphic nc-function `freeEvalNC p` on `Set.univ : Set (NCUniverse n)`. -/
theorem isHolomorphicNCFun_freeEvalNC {n : ℕ} (p : FreeAlgebra ℂ (Fin n)) :
    IsHolomorphicNCFun Set.univ (freeEvalNC p) := by
  refine ⟨⟨isNCSet_univ n, fun _ _ ↦ rfl, ?_, ?_⟩, fun d x _ ↦ ?_⟩
  · intro d₁ d₂ x y _ _
    rw [freeEvalNC_def, freeEvalNC_def, freeEvalNC_def, gradedMatrix_mk, gradedMatrix_mk,
      gradedMatrix_mk, freeEval_ncDirectSum]
  · intro d S x _ _
    rw [freeEvalNC_def, freeEvalNC_def, gradedMatrix_mk, gradedMatrix_mk, freeEval_ncConj]
  · have hcont : Continuous (fun y : Fin n → Matrix (Fin d) (Fin d) ℂ ↦ ‖freeEval p y‖) :=
      continuous_norm.comp (continuous_freeEval p)
    let U : Set (Fin n → Matrix (Fin d) (Fin d) ℂ) := {y | ‖freeEval p y‖ < ‖freeEval p x‖ + 1}
    have hpre : IsOpen U := isOpen_lt hcont continuous_const
    have hxU : x ∈ U := lt_add_one ‖freeEval p x‖
    refine ⟨U, ‖freeEval p x‖ + 1, hpre, hxU, fun y hy _ ↦ ?_⟩
    rw [freeEvalNC_def, gradedMatrix_mk]
    exact le_of_lt hy

/-- The identity map on any nc-set $D \subseteq \mathbb{M}^n$ is an nc-mapping. -/
theorem isNCMapping_id {n : ℕ} {D : Set (NCUniverse n)} (hD : IsNCSet D) :
    IsNCMapping D id := by
  refine ⟨hD, fun _ _ ↦ rfl, fun j ↦ ?_⟩
  have heq : EqOn (freeEvalNC (FreeAlgebra.ι ℂ j)) (ncComponent id j) D := by
    rintro ⟨d, x⟩ _
    simp [freeEvalNC_def, ncComponent_def]
  exact ((isHolomorphicNCFun_freeEvalNC (FreeAlgebra.ι ℂ j)).mono hD (subset_univ D)).congr heq

/-! ### 3. NC Charts, NC Atlases, and NC Manifolds -/

/-- An $n$-dimensional coordinate patch (or *nc-chart*) on a type $X$ is a bijection between a
subset `source ⊆ X` and a subset `target ⊆ NCUniverse n`. -/
structure NCChart (X : Type*) (n : ℕ) where
  /-- Domain $U_\alpha \subseteq X$ of the coordinate patch. -/
  source : Set X
  /-- Codomain $D_\alpha \subseteq \mathbb{M}^n$ of the coordinate patch. -/
  target : Set (NCUniverse n)
  /-- Bijection $\alpha : U_\alpha \simeq D_\alpha$. -/
  toEquiv : source ≃ target

/-- The global identity nc-chart on `NCUniverse n`. -/
def NCChart.univ (n : ℕ) : NCChart (NCUniverse n) n where
  source := Set.univ
  target := Set.univ
  toEquiv := Equiv.refl _

/-- Definitional expansion of `NCChart.univ`. -/
theorem NCChart.univ_def (n : ℕ) :
    NCChart.univ n = ⟨Set.univ, Set.univ, Equiv.refl _⟩ :=
  rfl

@[simp, grind =]
theorem NCChart.univ_source (n : ℕ) : (NCChart.univ n).source = Set.univ :=
  rfl

@[simp, grind =]
theorem NCChart.univ_target (n : ℕ) : (NCChart.univ n).target = Set.univ :=
  rfl

/-- Image $\alpha(U_\alpha \cap U_\beta) \subseteq \mathbb{M}^n$ of the overlap of two nc-charts
$\alpha, \beta$ inside $\alpha$'s coordinate target. -/
def ncOverlap {X : Type*} {n : ℕ} (α β : NCChart X n) : Set (NCUniverse n) :=
  {u : NCUniverse n | ∃ h : u ∈ α.target, ((α.toEquiv.symm ⟨u, h⟩ : α.source) : X) ∈ β.source}

/-- Definitional expansion of `ncOverlap`. -/
theorem ncOverlap_def {X : Type*} {n : ℕ} (α β : NCChart X n) :
    ncOverlap α β =
      {u : NCUniverse n |
        ∃ h : u ∈ α.target, ((α.toEquiv.symm ⟨u, h⟩ : α.source) : X) ∈ β.source} :=
  rfl

@[simp, grind =]
theorem mem_ncOverlap_iff {X : Type*} {n : ℕ} {α β : NCChart X n} {u : NCUniverse n} :
    u ∈ ncOverlap α β ↔
      ∃ h : u ∈ α.target, ((α.toEquiv.symm ⟨u, h⟩ : α.source) : X) ∈ β.source :=
  Iff.rfl

/-- Transition map $T_{\alpha\beta} : \mathbb{M}^n \to \mathbb{M}^n$ between two $n$-dimensional
nc-charts $\alpha$ and $\beta$ on $X$, sending $u \in \alpha(U_\alpha \cap U_\beta)$ to
$\beta(\alpha^{-1}(u))$ (and returning $u$ off the overlap). -/
noncomputable def ncTransition {X : Type*} {n : ℕ} (α β : NCChart X n) (u : NCUniverse n) :
    NCUniverse n := by
  classical
  exact
    if h : ∃ hu : u ∈ α.target, ((α.toEquiv.symm ⟨u, hu⟩ : α.source) : X) ∈ β.source then
      (β.toEquiv ⟨(α.toEquiv.symm ⟨u, h.1⟩ : α.source), h.2⟩ : β.target)
    else
      u

/-- Explicit formula for `ncTransition` on `ncOverlap α β`. -/
@[simp, grind =]
theorem ncTransition_apply_of_mem {X : Type*} {n : ℕ} (α β : NCChart X n) {u : NCUniverse n}
    (hu : u ∈ α.target) (hβ : ((α.toEquiv.symm ⟨u, hu⟩ : α.source) : X) ∈ β.source) :
    ncTransition α β u = (β.toEquiv ⟨(α.toEquiv.symm ⟨u, hu⟩ : α.source), hβ⟩ : β.target) := by
  classical
  rw [ncTransition, dite_eq_left ⟨hu, hβ⟩]

@[simp, grind =]
theorem ncOverlap_self {X : Type*} {n : ℕ} (α : NCChart X n) :
    ncOverlap α α = α.target := by
  ext u
  simp only [mem_ncOverlap_iff]
  exact ⟨fun ⟨hu, _⟩ ↦ hu, fun hu ↦ ⟨hu, (α.toEquiv.symm ⟨u, hu⟩).2⟩⟩

@[simp, grind =]
theorem ncTransition_self {X : Type*} {n : ℕ} (α : NCChart X n) (u : NCUniverse n) :
    ncTransition α α u = u := by
  classical
  rw [ncTransition]
  split_ifs with h
  · exact congrArg Subtype.val (α.toEquiv.apply_symm_apply ⟨u, h.1⟩)
  · rfl

/-- A collection $A$ of $n$-dimensional coordinate patches on $X$ is an *nc-atlas* if the chart
domains cover $X$, every overlap $\alpha(U_\alpha \cap U_\beta)$ is a union of nc-sets, and for
every nc-subset $W \subseteq \alpha(U_\alpha \cap U_\beta)$, the transition map $T_{\alpha\beta}$
is an nc-mapping on $W$. -/
def IsNCAtlas {X : Type*} {n : ℕ} (A : Set (NCChart X n)) : Prop :=
  (⋃ α ∈ A, α.source) = Set.univ ∧
  ∀ α ∈ A, ∀ β ∈ A,
    (∃ F : Set (Set (NCUniverse n)), (∀ V ∈ F, IsNCSet V) ∧ ⋃₀ F = ncOverlap α β) ∧
    ∀ W : Set (NCUniverse n), IsNCSet W → W ⊆ ncOverlap α β → IsNCMapping W (ncTransition α β)

/-- Definitional expansion of `IsNCAtlas`. -/
theorem isNCAtlas_def {X : Type*} {n : ℕ} (A : Set (NCChart X n)) :
    IsNCAtlas A =
      ((⋃ α ∈ A, α.source) = Set.univ ∧
        ∀ α ∈ A, ∀ β ∈ A,
          (∃ F : Set (Set (NCUniverse n)), (∀ V ∈ F, IsNCSet V) ∧ ⋃₀ F = ncOverlap α β) ∧
          ∀ W : Set (NCUniverse n), IsNCSet W → W ⊆ ncOverlap α β →
            IsNCMapping W (ncTransition α β)) :=
  rfl

@[simp, grind =]
theorem isNCAtlas_iff {X : Type*} {n : ℕ} {A : Set (NCChart X n)} :
    IsNCAtlas A ↔
      (⋃ α ∈ A, α.source) = Set.univ ∧
        ∀ α ∈ A, ∀ β ∈ A,
          (∃ F : Set (Set (NCUniverse n)), (∀ V ∈ F, IsNCSet V) ∧ ⋃₀ F = ncOverlap α β) ∧
          ∀ W : Set (NCUniverse n), IsNCSet W → W ⊆ ncOverlap α β →
            IsNCMapping W (ncTransition α β) :=
  Iff.rfl

/-- A type $X$ admits the structure of an $n$-dimensional *nc-manifold* if there exists an
$n$-dimensional nc-atlas on $X$. -/
def IsNCManifold (X : Type*) (n : ℕ) : Prop :=
  ∃ A : Set (NCChart X n), IsNCAtlas A

/-- Definitional expansion of `IsNCManifold`. -/
theorem isNCManifold_def (X : Type*) (n : ℕ) :
    IsNCManifold X n = ∃ A : Set (NCChart X n), IsNCAtlas A :=
  rfl

@[simp, grind =]
theorem isNCManifold_iff {X : Type*} {n : ℕ} :
    IsNCManifold X n ↔ ∃ A : Set (NCChart X n), IsNCAtlas A :=
  Iff.rfl

/-- The singleton global identity chart `{NCChart.univ n}` is an nc-atlas on `NCUniverse n`. -/
theorem isNCAtlas_singleton_ncUniverse (n : ℕ) :
    IsNCAtlas ({NCChart.univ n} : Set (NCChart (NCUniverse n) n)) := by
  refine ⟨by simp, ?_⟩
  rintro α (rfl : α = NCChart.univ n) β (rfl : β = NCChart.univ n)
  rw [ncOverlap_self, NCChart.univ_target]
  refine ⟨⟨{Set.univ}, fun V hV ↦ by rw [mem_singleton_iff.mp hV]; exact isNCSet_univ n, by simp⟩,
    fun W hW _ ↦ ?_⟩
  exact (isNCMapping_id hW).congr fun u _ ↦ (ncTransition_self (NCChart.univ n) u).symm

/-- For every $n \in \mathbb{N}$, the $n$-dimensional noncommutative universe `NCUniverse n` is an
$n$-dimensional nc-manifold. -/
theorem isNCManifold_ncUniverse (n : ℕ) : IsNCManifold (NCUniverse n) n :=
  ⟨{NCChart.univ n}, isNCAtlas_singleton_ncUniverse n⟩

/-! ### 4. Concrete Non-Commuting Pauli Instantiation on $X Y + Y X = 0$ -/

/-- The free anticommutator polynomial
$X_0 X_1 + X_1 X_0 \in \mathbb{C}\langle X_0, X_1 \rangle$. -/
noncomputable def anticommPoly : FreeAlgebra ℂ (Fin 2) :=
  FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 + FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0

/-- Definitional expansion of `anticommPoly`. -/
theorem anticommPoly_def :
    anticommPoly =
      FreeAlgebra.ι ℂ 0 * FreeAlgebra.ι ℂ 1 + FreeAlgebra.ι ℂ 1 * FreeAlgebra.ι ℂ 0 :=
  rfl

@[simp, grind =]
theorem freeEval_anticommPoly {d : ℕ+} (x : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    freeEval anticommPoly x = x 0 * x 1 + x 1 * x 0 := by
  simp [anticommPoly_def]

/-- The $2 \times 2$ Pauli matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

/-- Definitional expansion of `pauliX`. -/
theorem pauliX_def :
    pauliX = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 :=
  rfl

/-- The $2 \times 2$ Pauli matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional expansion of `pauliZ`. -/
theorem pauliZ_def :
    pauliZ = Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 else -1) else 0 :=
  rfl

/-- The $2$-tuple $(\sigma_x, \sigma_z) \in M_2(\mathbb{C})^2$ of anticommuting Pauli matrices. -/
def pauliAnticommPair : Fin 2 → Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℂ :=
  ![pauliX, pauliZ]

/-- Definitional expansion of `pauliAnticommPair`. -/
theorem pauliAnticommPair_def :
    pauliAnticommPair = ![pauliX, pauliZ] :=
  rfl

/-- $(\sigma_x, \sigma_z)$ belongs to the level-$2$ noncommutative zero locus of
$\{X_0 X_1 + X_1 X_0\}$, and hence $\langle 2, (\sigma_x, \sigma_z) \rangle$ belongs to the nc-set
`ncZeroLocus {anticommPoly}`. -/
theorem pauliAnticommPair_mem_ncZeroLocusAt :
    pauliAnticommPair ∈ ncZeroLocusAt (2 : ℕ+) {anticommPoly} := by
  rw [mem_ncZeroLocusAt_iff]
  rintro p (rfl : p = anticommPoly)
  rw [freeEval_anticommPoly, pauliAnticommPair_def]
  change pauliX * pauliZ + pauliZ * pauliX = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX_def, pauliZ_def, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Pauli matrices $\sigma_x$ and $\sigma_z$ do not commute, so `pauliAnticommPair` lies in
`ncZeroLocusAt 2 {anticommPoly} \ commZeroLocusAt 2 {anticommPoly}`. -/
theorem pauliAnticommPair_not_commute :
    pauliX * pauliZ ≠ pauliZ * pauliX ∧
    pauliAnticommPair ∉ commZeroLocusAt (2 : ℕ+) {anticommPoly} := by
  have hne : pauliX * pauliZ ≠ pauliZ * pauliX := by
    intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [pauliX_def, pauliZ_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue] at h01
    norm_num at h01
  refine ⟨hne, fun hcomm ↦ hne ?_⟩
  exact hcomm.2 0 1

/-! ### 5. Section 1 Algebraic and Analytic Dimension Obstructions -/

/-- **Algebraic single-map dimension obstruction (Section 1, lines 101–102).**
If $Z \subseteq \mathrm{Fin}\, 2 \times \mathrm{Fin}\, d \times \mathrm{Fin}\, d \to \mathbb{C}$
has Zariski subspace Krull dimension strictly greater than $d^2$, then $Z$ is not contained in
the image of any polynomial map
$P : (\mathrm{Fin}\, 2 \times \mathrm{Fin}\, d \times \mathrm{Fin}\, d) \to
  \mathrm{MvPolynomial}\, (\mathrm{Fin}\, d \times \mathrm{Fin}\, d)\, \mathbb{C}$. -/
theorem not_subset_image_poly_of_dim_gt {d : ℕ}
    {Z : Set (Fin 2 × Fin d × Fin d → ℂ)}
    (hdim : ((d ^ 2 : ℕ) : WithBot ℕ∞) <
      @topologicalKrullDim {z // z ∈ Z}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))))
    (P : (Fin 2 × Fin d × Fin d) → MvPolynomial (Fin d × Fin d) ℂ) :
    ¬ Z ⊆ Set.range (fun z j ↦ MvPolynomial.aeval z (P j)) := by
  intro hsub
  let _ : TopologicalSpace (Fin 2 × Fin d × Fin d → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d)
  have hle₁ := AlgebraicGeometry.topologicalKrullDim_subspace_mono hsub
  have hle₂ := AlgebraicGeometry.topologicalKrullDim_range_poly_le P
  have hcard : (Nat.card (Fin d × Fin d) : WithBot ℕ∞) = ((d ^ 2 : ℕ) : WithBot ℕ∞) := by
    simp [sq]
  rw [hcard] at hle₂
  exact not_le_of_gt hdim (hle₁.trans hle₂)

/-- **Algebraic finite-union polynomial-image obstruction (Section 1, lines 101–102).**
If $Z \subseteq \mathrm{Fin}\, 2 \times \mathrm{Fin}\, d \times \mathrm{Fin}\, d \to \mathbb{C}$
has Zariski subspace Krull dimension strictly greater than $d^2$, then $Z$ is not contained in
any finite union of images of polynomial maps from
$\mathrm{Fin}\, d \times \mathrm{Fin}\, d \to \mathbb{C}$. -/
theorem not_subset_iUnion_image_poly_of_dim_gt {d : ℕ} {α : Type*} [Finite α]
    {Z : Set (Fin 2 × Fin d × Fin d → ℂ)}
    (hdim : ((d ^ 2 : ℕ) : WithBot ℕ∞) <
      @topologicalKrullDim {z // z ∈ Z}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d))))
    (P : α → (Fin 2 × Fin d × Fin d) → MvPolynomial (Fin d × Fin d) ℂ) :
    ¬ Z ⊆ ⋃ a : α, Set.range (fun z j ↦ MvPolynomial.aeval z (P a j)) := by
  intro hsub
  let _ : TopologicalSpace (Fin 2 × Fin d × Fin d → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin d × Fin d)
  let W : α → Set (Fin 2 × Fin d × Fin d → ℂ) := fun a ↦
    MvPolynomial.zariskiClosure ℂ (Set.range fun z j ↦ MvPolynomial.aeval z (P a j))
  have hW_closed (a : α) : IsClosed (W a) :=
    AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure.mpr
      ((MvPolynomial.zariskiClosure ℂ).idempotent _)
  have hsubW : Z ⊆ ⋃ a : α, W a :=
    hsub.trans (Set.iUnion_mono fun a ↦ (MvPolynomial.zariskiClosure ℂ).le_closure _)
  have hle := AlgebraicGeometry.topologicalKrullDim_iUnion_le hW_closed hsubW
  have hcard : (Nat.card (Fin d × Fin d) : WithBot ℕ∞) = ((d ^ 2 : ℕ) : WithBot ℕ∞) := by
    simp [sq]
  have hsup : (⨆ a : α, @topologicalKrullDim {y // y ∈ W a} _) ≤ ((d ^ 2 : ℕ) : WithBot ℕ∞) := by
    refine iSup_le fun a ↦ ?_
    simpa only [W, hcard] using
      AlgebraicGeometry.topologicalKrullDim_zariskiClosure_range_poly_le (P a)
  exact not_le_of_gt hdim (hle.trans hsup)

/-- **Analytic / $C^1$ Hausdorff-dimension parametrization obstruction (Section 1, lines 101–102).**
If $M \subseteq M_d(\mathbb{C}) \times M_d(\mathbb{C})$ has Hausdorff dimension strictly greater
than $2 d^2$ (for instance $\mathrm{dim}_H(M) \ge 2(d^2 + 1)$), then $M$ is not contained in the
image $\{(f(Z), g(Z)) \mid Z \in U\}$ of any $C^1$ (in particular, any holomorphic) map
$\Phi : U \subseteq M_d(\mathbb{C}) \to M_d(\mathbb{C}) \times M_d(\mathbb{C})$. -/
theorem not_subset_image_contDiffOn_of_dimH_ge {d : ℕ}
    {M : Set (Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ)}
    (hdim : ((2 * (d ^ 2 + 1) : ℕ) : ℝ≥0∞) ≤ dimH M)
    {U : Set (Matrix (Fin d) (Fin d) ℂ)}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ}
    (hΦ : ContDiffOn ℝ 1 Φ U) :
    ¬ M ⊆ Φ '' U := by
  intro hsub
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfinM : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℂ) = 2 * d ^ 2 := by
    have heq : Module.finrank ℝ (Matrix (Fin d) (Fin d) ℂ) =
        Module.finrank ℝ (Fin d → Fin d → ℂ) := rfl
    rw [heq, Module.finrank_pi_fintype ℝ]
    simp only [Module.finrank_pi_fintype ℝ, hfinC, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hle : dimH M ≤ ((2 * d ^ 2 : ℕ) : ℝ≥0∞) := calc
    dimH M ≤ dimH (Φ '' U) := dimH_mono hsub
    _ ≤ dimH U := (hΦ.differentiableOn one_ne_zero).dimH_image_le
    _ ≤ dimH (Set.univ : Set (Matrix (Fin d) (Fin d) ℂ)) := dimH_mono (subset_univ U)
    _ = (Module.finrank ℝ (Matrix (Fin d) (Fin d) ℂ) : ℝ≥0∞) :=
      Real.dimH_univ_eq_finrank (Matrix (Fin d) (Fin d) ℂ)
    _ = ((2 * d ^ 2 : ℕ) : ℝ≥0∞) := by rw [hfinM]
  have hlt : ((2 * d ^ 2 : ℕ) : ℝ≥0∞) < ((2 * (d ^ 2 + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 2 * d ^ 2 < 2 * (d ^ 2 + 1))
  exact not_lt_of_ge (hdim.trans hle) hlt

/-! ### 6. Concrete $d = 2$ Algebraic and Analytic `5`-Dimensional Witnesses -/

/-- Coordinate zero locus in
$\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2 \to \mathbb{C}$ corresponding to
$2 \times 2$ anticommuting matrix pairs $(X, Y)$ with $X Y + Y X = 0$. -/
def anticommCoordsSetFinTwo : Set (Fin 2 × Fin 2 × Fin 2 → ℂ) :=
  {z |
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ z (0, i, j)
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ z (1, i, j)
    X * Y + Y * X = 0}

/-- Definitional expansion of `anticommCoordsSetFinTwo`. -/
theorem anticommCoordsSetFinTwo_def :
    anticommCoordsSetFinTwo =
      {z : Fin 2 × Fin 2 × Fin 2 → ℂ |
        (Matrix.of fun i j ↦ z (0, i, j)) * (Matrix.of fun i j ↦ z (1, i, j)) +
          (Matrix.of fun i j ↦ z (1, i, j)) * (Matrix.of fun i j ↦ z (0, i, j)) = 0} :=
  rfl

/-- Product-space anticommuting locus
$\{(X, Y) \in M_2(\mathbb{C}) \times M_2(\mathbb{C}) \mid X Y + Y X = 0\}$. -/
def anticommPairSetFinTwo : Set (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :=
  {p | p.1 * p.2 + p.2 * p.1 = 0}

/-- Definitional expansion of `anticommPairSetFinTwo`. -/
theorem anticommPairSetFinTwo_def :
    anticommPairSetFinTwo =
      {p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ | p.1 * p.2 + p.2 * p.1 = 0} :=
  rfl

private noncomputable def anticommParamPolyFinTwo :
    (Fin 2 × Fin 2 × Fin 2) → MvPolynomial (Fin 5) ℂ
  | (0, 0, 0) => MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 * MvPolynomial.X 4
  | (0, 0, 1) => MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 1 * MvPolynomial.X 3
  | (0, 1, 0) => MvPolynomial.X 3 - MvPolynomial.X 4 * MvPolynomial.X 4 * MvPolynomial.X 2
  | (0, 1, 1) => -(MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 * MvPolynomial.X 4)
  | (1, 0, 0) => MvPolynomial.X 0 * (1 + MvPolynomial.X 1 * MvPolynomial.X 4)
  | (1, 0, 1) => -(2 * MvPolynomial.X 0 * MvPolynomial.X 1)
  | (1, 1, 0) => 2 * MvPolynomial.X 0 * MvPolynomial.X 4
  | (1, 1, 1) => -(MvPolynomial.X 0 * (1 + MvPolynomial.X 1 * MvPolynomial.X 4))

private theorem range_anticommParamPolyFinTwo_subset :
    Set.range (fun (u : Fin 5 → ℂ) j ↦ MvPolynomial.aeval u (anticommParamPolyFinTwo j)) ⊆
      anticommCoordsSetFinTwo := by
  rintro _ ⟨u, rfl⟩
  rw [anticommCoordsSetFinTwo_def, Set.mem_ofPred_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [anticommParamPolyFinTwo, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, map_add, map_sub, map_neg, map_mul, map_one,
      map_ofNat, MvPolynomial.aeval_X] <;>
    ring

/-- The $2 \times 2$ anticommuting locus $X Y + Y X = 0$ has Zariski subspace Krull dimension at
least $5 > 2^2 = 4$. -/
theorem anticomm_fin_two_dim_ge_five :
    (5 : WithBot ℕ∞) ≤
      @topologicalKrullDim {z // z ∈ anticommCoordsSetFinTwo}
        (@instTopologicalSpaceSubtype _ _
          (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) := by
  let _ : TopologicalSpace (Fin 2 × Fin 2 × Fin 2 → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2)
  have hmono := AlgebraicGeometry.topologicalKrullDim_subspace_mono
    range_anticommParamPolyFinTwo_subset
  rw [← Set.image_univ] at hmono
  refine le_trans ?_ hmono
  let v : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
  let idxFun : Fin 5 → Fin 2 × Fin 2 × Fin 2 :=
    ![(1, 0, 0), (1, 0, 1), (0, 0, 1), (0, 1, 0), (1, 1, 0)]
  have hidx_inj : Function.Injective idxFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idxFun] at hab ⊢
  let rIdx : Fin 5 ↪ Fin 2 × Fin 2 × Fin 2 := ⟨idxFun, hidx_inj⟩
  let cIdx : Fin 5 ↪ Fin 5 := Function.Embedding.refl (Fin 5)
  have hmat :
      (TauCeti.jacobiMatrixAt anticommParamPolyFinTwo v).submatrix rIdx cIdx =
        Matrix.diagonal ![(1 : ℂ), -2, 1, 1, 2] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rIdx, cIdx, idxFun, v, anticommParamPolyFinTwo, TauCeti.jacobiMatrixAt_apply]
  have hdet :
      ((TauCeti.jacobiMatrixAt anticommParamPolyFinTwo v).submatrix rIdx cIdx).det ≠ 0 := by
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_five]
    norm_num
  exact AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero
    anticommParamPolyFinTwo (@isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin 5)))
    (Set.mem_univ v) rIdx cIdx hdet

/-- Concrete `d = 2` algebraic obstruction: the anticommuting locus $X Y + Y X = 0$ in
$M_2(\mathbb{C})^2$ is not contained in the image of any polynomial map from $M_2(\mathbb{C})$. -/
theorem anticomm_fin_two_not_subset_image_poly
    (P : (Fin 2 × Fin 2 × Fin 2) → MvPolynomial (Fin 2 × Fin 2) ℂ) :
    ¬ anticommCoordsSetFinTwo ⊆ Set.range (fun z j ↦ MvPolynomial.aeval z (P j)) := by
  refine not_subset_image_poly_of_dim_gt ?_ P
  exact lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 5) anticomm_fin_two_dim_ge_five

/-- Concrete `d = 2` finite-union algebraic obstruction: the anticommuting locus $X Y + Y X = 0$ in
$M_2(\mathbb{C})^2$ is not contained in any finite union of polynomial images from
$M_2(\mathbb{C})$. -/
theorem anticomm_fin_two_not_subset_iUnion_image_poly {α : Type*} [Finite α]
    (P : α → (Fin 2 × Fin 2 × Fin 2) → MvPolynomial (Fin 2 × Fin 2) ℂ) :
    ¬ anticommCoordsSetFinTwo ⊆ ⋃ a : α, Set.range (fun z j ↦ MvPolynomial.aeval z (P a j)) := by
  refine not_subset_iUnion_image_poly_of_dim_gt ?_ P
  exact lt_of_lt_of_le (by norm_num : ((2 ^ 2 : ℕ) : WithBot ℕ∞) < 5) anticomm_fin_two_dim_ge_five

private def anticommAnalyticMapFinTwo (u : Fin 5 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => u 1 * u 3 - u 2 * u 4
      | 0, 1 => u 2 - u 1 * u 1 * u 3
      | 1, 0 => u 3 - u 4 * u 4 * u 2
      | 1, 1 => -(u 1 * u 3 - u 2 * u 4),
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => u 0 * (1 + u 1 * u 4)
      | 0, 1 => -2 * u 0 * u 1
      | 1, 0 => 2 * u 0 * u 4
      | 1, 1 => -(u 0 * (1 + u 1 * u 4)))

private theorem range_anticommAnalyticMapFinTwo_subset :
    Set.range anticommAnalyticMapFinTwo ⊆ anticommPairSetFinTwo := by
  rintro _ ⟨u, rfl⟩
  rw [anticommPairSetFinTwo_def, Set.mem_ofPred_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [anticommAnalyticMapFinTwo, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] <;>
    ring

private theorem quad_diff_bound {a b c d : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (ha : ‖a‖ ≤ 1 / 16)
    (hd : ‖d‖ ≤ 1 / 16) (hac : ‖a - c‖ ≤ δ) (hbd : ‖b - d‖ ≤ δ) :
    ‖a * b - c * d‖ ≤ (1 / 8) * δ := by
  have hid : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [hid]
  have htri := norm_add_le (a * (b - d)) ((a - c) * d)
  rw [norm_mul, norm_mul] at htri
  have hs1 : ‖a‖ * ‖b - d‖ ≤ (1 / 16) * δ := mul_le_mul ha hbd (norm_nonneg _) (by norm_num)
  have hs2 : ‖a - c‖ * ‖d‖ ≤ δ * (1 / 16) := mul_le_mul hac hd (norm_nonneg _) hδ
  linarith

private theorem cubic_diff_bound {p₁ c₁ p₂ c₂ : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hp₁ : ‖p₁‖ ≤ 1 / 256) (hc₂ : ‖c₂‖ ≤ 1 / 16) (hp : ‖p₁ - p₂‖ ≤ (1 / 8) * δ)
    (hc : ‖c₁ - c₂‖ ≤ δ) :
    ‖p₁ * c₁ - p₂ * c₂‖ ≤ (3 / 256) * δ := by
  have hid : p₁ * c₁ - p₂ * c₂ = p₁ * (c₁ - c₂) + (p₁ - p₂) * c₂ := by ring
  rw [hid]
  have htri := norm_add_le (p₁ * (c₁ - c₂)) ((p₁ - p₂) * c₂)
  rw [norm_mul, norm_mul] at htri
  have hs1 : ‖p₁‖ * ‖c₁ - c₂‖ ≤ (1 / 256) * δ := mul_le_mul hp₁ hc (norm_nonneg _) (by norm_num)
  have hs2 : ‖p₁ - p₂‖ * ‖c₂‖ ≤ ((1 / 8) * δ) * (1 / 16) :=
    mul_le_mul hp hc₂ (norm_nonneg _) (by linarith)
  linarith

private theorem antilipschitzWith_anticommAnalyticMapFinTwo :
    let u₀ : Fin 5 → ℂ := fun k ↦ if k = 0 then 1 else 0
    AntilipschitzWith 4 ((Metric.ball u₀ (1 / 16)).domRestrict anticommAnalyticMapFinTwo) := by
  intro u₀
  let B : Set (Fin 5 → ℂ) := Metric.ball u₀ (1 / 16)
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  have hx_dist (k : Fin 5) : ‖x.1 k - u₀ k‖ < 1 / 16 := by
    simpa [dist_eq_norm] using (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 16)).mp
      (Metric.mem_ball.mp x.2) k
  have hy_dist (k : Fin 5) : ‖y.1 k - u₀ k‖ < 1 / 16 := by
    simpa [dist_eq_norm] using (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 16)).mp
      (Metric.mem_ball.mp y.2) k
  have hx_small {k : Fin 5} (hk : k ≠ 0) : ‖x.1 k‖ ≤ 1 / 16 := by
    have h := hx_dist k; simp only [u₀, hk, ↓reduceIte, sub_zero] at h; exact le_of_lt h
  have hy_small {k : Fin 5} (hk : k ≠ 0) : ‖y.1 k‖ ≤ 1 / 16 := by
    have h := hy_dist k; simp only [u₀, hk, ↓reduceIte, sub_zero] at h; exact le_of_lt h
  have hx0_lo : (15 / 16 : ℝ) ≤ ‖x.1 0‖ := by
    have h := hx_dist 0; simp only [u₀, ↓reduceIte] at h
    have htri := norm_add_le (x.1 0) (1 - x.1 0)
    have hsum : x.1 0 + (1 - x.1 0) = 1 := by ring
    have hrev : ‖1 - x.1 0‖ = ‖x.1 0 - 1‖ := norm_sub_rev _ _
    rw [hsum, norm_one, hrev] at htri
    linarith
  have hx0_ub : ‖x.1 0‖ ≤ 17 / 16 := by
    have h := hx_dist 0; simp only [u₀, ↓reduceIte] at h
    have htri := norm_add_le (1 : ℂ) (x.1 0 - 1)
    rw [show (1 : ℂ) + (x.1 0 - 1) = x.1 0 by ring, norm_one] at htri; linarith
  set D : ℝ := dist (B.domRestrict anticommAnalyticMapFinTwo x)
    (B.domRestrict anticommAnalyticMapFinTwo y)
  have hD : 0 ≤ D := dist_nonneg
  have hentry1 (i j : Fin 2) :
      ‖(anticommAnalyticMapFinTwo x.1).1 i j - (anticommAnalyticMapFinTwo y.1).1 i j‖ ≤ D := by
    have hle1 : dist (anticommAnalyticMapFinTwo x.1).1 (anticommAnalyticMapFinTwo y.1).1 ≤ D :=
      le_max_left _ _
    rw [dist_eq_norm] at hle1
    have happ := Matrix.norm_apply_le_norm
      ((anticommAnalyticMapFinTwo x.1).1 - (anticommAnalyticMapFinTwo y.1).1) (i := i) (j := j)
    exact happ.trans hle1
  have hentry2 (i j : Fin 2) :
      ‖(anticommAnalyticMapFinTwo x.1).2 i j - (anticommAnalyticMapFinTwo y.1).2 i j‖ ≤ D := by
    have hle2 : dist (anticommAnalyticMapFinTwo x.1).2 (anticommAnalyticMapFinTwo y.1).2 ≤ D :=
      le_max_right _ _
    rw [dist_eq_norm] at hle2
    have happ := Matrix.norm_apply_le_norm
      ((anticommAnalyticMapFinTwo x.1).2 - (anticommAnalyticMapFinTwo y.1).2) (i := i) (j := j)
    exact happ.trans hle2
  set δ : ℝ := dist x y
  have hδ : 0 ≤ δ := dist_nonneg
  have hδ_k (k : Fin 5) : ‖x.1 k - y.1 k‖ ≤ δ := by
    simpa [δ, Subtype.dist_eq, dist_eq_norm] using dist_le_pi_dist x.1 y.1 k
  have hx1 : ‖x.1 1‖ ≤ 1 / 16 := hx_small (by decide)
  have hy1 : ‖y.1 1‖ ≤ 1 / 16 := hy_small (by decide)
  have hy2 : ‖y.1 2‖ ≤ 1 / 16 := hy_small (by decide)
  have hy3 : ‖y.1 3‖ ≤ 1 / 16 := hy_small (by decide)
  have hx4 : ‖x.1 4‖ ≤ 1 / 16 := hx_small (by decide)
  have hy4 : ‖y.1 4‖ ≤ 1 / 16 := hy_small (by decide)
  have h14 := quad_diff_bound hδ hx1 hy4 (hδ_k 1) (hδ_k 4)
  have h11 := quad_diff_bound hδ hx1 hy1 (hδ_k 1) (hδ_k 1)
  have h44 := quad_diff_bound hδ hx4 hy4 (hδ_k 4) (hδ_k 4)
  have hy14_le : ‖y.1 1 * y.1 4‖ ≤ 1 / 256 := by
    rw [norm_mul]; exact (mul_le_mul hy1 hy4 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hx11_le : ‖x.1 1 * x.1 1‖ ≤ 1 / 256 := by
    rw [norm_mul]; exact (mul_le_mul hx1 hx1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hx44_le : ‖x.1 4 * x.1 4‖ ≤ 1 / 256 := by
    rw [norm_mul]; exact (mul_le_mul hx4 hx4 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hb0 : ‖x.1 0 - y.1 0‖ ≤ 2 * D + (1 / 2) * δ := by
    have hY00 := hentry2 0 0; simp only [anticommAnalyticMapFinTwo, Matrix.of_apply] at hY00
    have hid : x.1 0 - y.1 0 =
        (x.1 0 * (1 + x.1 1 * x.1 4) - y.1 0 * (1 + y.1 1 * y.1 4)) -
          x.1 0 * (x.1 1 * x.1 4 - y.1 1 * y.1 4) -
          (x.1 0 - y.1 0) * (y.1 1 * y.1 4) := by ring
    have htri1 := norm_sub_le
      ((x.1 0 * (1 + x.1 1 * x.1 4) - y.1 0 * (1 + y.1 1 * y.1 4)) -
        x.1 0 * (x.1 1 * x.1 4 - y.1 1 * y.1 4))
      ((x.1 0 - y.1 0) * (y.1 1 * y.1 4))
    have htri2 := norm_sub_le
      (x.1 0 * (1 + x.1 1 * x.1 4) - y.1 0 * (1 + y.1 1 * y.1 4))
      (x.1 0 * (x.1 1 * x.1 4 - y.1 1 * y.1 4))
    rw [← hid] at htri1
    have ht1 : ‖x.1 0 * (x.1 1 * x.1 4 - y.1 1 * y.1 4)‖ ≤ (17 / 128) * δ := by
      rw [norm_mul]
      linarith [mul_le_mul hx0_ub h14 (norm_nonneg _) (by norm_num)]
    have ht2 : ‖(x.1 0 - y.1 0) * (y.1 1 * y.1 4)‖ ≤ (1 / 256) * δ := by
      rw [norm_mul]
      linarith [mul_le_mul (hδ_k 0) hy14_le (norm_nonneg _) hδ]
    linarith [hD, hδ]
  have hb2 : ‖x.1 2 - y.1 2‖ ≤ 2 * D + (1 / 2) * δ := by
    have hX01 := hentry1 0 1; simp only [anticommAnalyticMapFinTwo, Matrix.of_apply] at hX01
    have hid : x.1 2 - y.1 2 =
        ((x.1 2 - x.1 1 * x.1 1 * x.1 3) - (y.1 2 - y.1 1 * y.1 1 * y.1 3)) +
          (x.1 1 * x.1 1 * x.1 3 - y.1 1 * y.1 1 * y.1 3) := by ring
    have htri := norm_add_le
      ((x.1 2 - x.1 1 * x.1 1 * x.1 3) - (y.1 2 - y.1 1 * y.1 1 * y.1 3))
      (x.1 1 * x.1 1 * x.1 3 - y.1 1 * y.1 1 * y.1 3)
    rw [← hid] at htri
    linarith [hD, hδ, cubic_diff_bound hδ hx11_le hy3 h11 (hδ_k 3)]
  have hb3 : ‖x.1 3 - y.1 3‖ ≤ 2 * D + (1 / 2) * δ := by
    have hX10 := hentry1 1 0; simp only [anticommAnalyticMapFinTwo, Matrix.of_apply] at hX10
    have hid : x.1 3 - y.1 3 =
        ((x.1 3 - x.1 4 * x.1 4 * x.1 2) - (y.1 3 - y.1 4 * y.1 4 * y.1 2)) +
          (x.1 4 * x.1 4 * x.1 2 - y.1 4 * y.1 4 * y.1 2) := by ring
    have htri := norm_add_le
      ((x.1 3 - x.1 4 * x.1 4 * x.1 2) - (y.1 3 - y.1 4 * y.1 4 * y.1 2))
      (x.1 4 * x.1 4 * x.1 2 - y.1 4 * y.1 4 * y.1 2)
    rw [← hid] at htri
    linarith [hD, hδ, cubic_diff_bound hδ hx44_le hy2 h44 (hδ_k 2)]
  have hb1 : ‖x.1 1 - y.1 1‖ ≤ 2 * D + (1 / 2) * δ := by
    have hY01 := hentry2 0 1; simp only [anticommAnalyticMapFinTwo, Matrix.of_apply] at hY01
    have hid : 2 * x.1 0 * (x.1 1 - y.1 1) =
        ((-2 * y.1 0 * y.1 1) - (-2 * x.1 0 * x.1 1)) - 2 * (x.1 0 - y.1 0) * y.1 1 := by ring
    have hrev : ‖(-2 * y.1 0 * y.1 1) - (-2 * x.1 0 * x.1 1)‖ ≤ D := by rwa [norm_sub_rev]
    have htri := norm_sub_le ((-2 * y.1 0 * y.1 1) - (-2 * x.1 0 * x.1 1))
      (2 * (x.1 0 - y.1 0) * y.1 1)
    rw [← hid, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at htri
    have hs : 2 * ‖x.1 0 - y.1 0‖ * ‖y.1 1‖ ≤ 2 * (2 * D + (1 / 2) * δ) * (1 / 16) :=
      mul_le_mul (by linarith) hy1 (norm_nonneg _) (by linarith [hD, hδ])
    have hlo := mul_le_mul_of_nonneg_right (by linarith : 2 * (15 / 16) ≤ 2 * ‖x.1 0‖)
      (norm_nonneg (x.1 1 - y.1 1))
    linarith [hD, hδ]
  have hb4 : ‖x.1 4 - y.1 4‖ ≤ 2 * D + (1 / 2) * δ := by
    have hY10 := hentry2 1 0; simp only [anticommAnalyticMapFinTwo, Matrix.of_apply] at hY10
    have hid : 2 * x.1 0 * (x.1 4 - y.1 4) =
        ((2 * x.1 0 * x.1 4) - (2 * y.1 0 * y.1 4)) - 2 * (x.1 0 - y.1 0) * y.1 4 := by ring
    have htri := norm_sub_le ((2 * x.1 0 * x.1 4) - (2 * y.1 0 * y.1 4))
      (2 * (x.1 0 - y.1 0) * y.1 4)
    rw [← hid, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat] at htri
    have hs : 2 * ‖x.1 0 - y.1 0‖ * ‖y.1 4‖ ≤ 2 * (2 * D + (1 / 2) * δ) * (1 / 16) :=
      mul_le_mul (by linarith) hy4 (norm_nonneg _) (by linarith [hD, hδ])
    have hlo := mul_le_mul_of_nonneg_right (by linarith : 2 * (15 / 16) ≤ 2 * ‖x.1 0‖)
      (norm_nonneg (x.1 4 - y.1 4))
    linarith [hD, hδ]
  have hall : δ ≤ 2 * D + (1 / 2) * δ := by
    change dist x.1 y.1 ≤ 2 * D + (1 / 2) * δ
    refine (dist_pi_le_iff (by linarith [hD, hδ])).mpr fun k ↦ ?_
    rw [dist_eq_norm]
    fin_cases k
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
  change δ ≤ (4 : ℝ≥0) * D
  push_cast
  linarith

/-- The $2 \times 2$ anticommuting locus
$\{(X, Y) \in M_2(\mathbb{C}) \times M_2(\mathbb{C}) \mid X Y + Y X = 0\}$ has Hausdorff dimension
at least $10 = 2 \cdot (2^2 + 1) > 8 = 2 \cdot 2^2$. -/
theorem anticomm_fin_two_dimH_ge_ten :
    ((2 * (2 ^ 2 + 1) : ℕ) : ℝ≥0∞) ≤ dimH anticommPairSetFinTwo := by
  let u₀ : Fin 5 → ℂ := fun k ↦ if k = 0 then 1 else 0
  let B : Set (Fin 5 → ℂ) := Metric.ball u₀ (1 / 16)
  have hanti := antilipschitzWith_anticommAnalyticMapFinTwo
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfin5 : Module.finrank ℝ (Fin 5 → ℂ) = 2 * (2 ^ 2 + 1) := by
    rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfinC,
      smul_eq_mul]
    norm_num
  have hB_nhds : B ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ (by norm_num)
  have hdimB : dimH B = ((2 * (2 ^ 2 + 1) : ℕ) : ℝ≥0∞) := by
    rw [Real.dimH_of_mem_nhds hB_nhds, hfin5]
  have hdim_univ : dimH (Set.univ : Set B) = dimH B := by
    have himg : ((↑) : B → Fin 5 → ℂ) '' (Set.univ : Set B) = B := by simp
    exact (isometry_subtype_coe.dimH_image (Set.univ : Set B)).symm.trans (congrArg dimH himg)
  have hrew : (B.domRestrict anticommAnalyticMapFinTwo) '' (Set.univ : Set B) =
      anticommAnalyticMapFinTwo '' B := by
    ext p
    simp [Set.domRestrict]
  have hsub : anticommAnalyticMapFinTwo '' B ⊆ anticommPairSetFinTwo :=
    (Set.image_subset_range anticommAnalyticMapFinTwo B).trans
      range_anticommAnalyticMapFinTwo_subset
  calc
    ((2 * (2 ^ 2 + 1) : ℕ) : ℝ≥0∞) = dimH (Set.univ : Set B) := by rw [hdim_univ, hdimB]
    _ ≤ dimH ((B.domRestrict anticommAnalyticMapFinTwo) '' (Set.univ : Set B)) :=
      hanti.le_dimH_image (Set.univ : Set B)
    _ = dimH (anticommAnalyticMapFinTwo '' B) := by rw [hrew]
    _ ≤ dimH anticommPairSetFinTwo := dimH_mono hsub

/-- Concrete `d = 2` analytic/$C^1$ obstruction: the anticommuting locus
$\{(X, Y) \in M_2(\mathbb{C}) \times M_2(\mathbb{C}) \mid X Y + Y X = 0\}$ is not contained in the
image $\{(f(Z), g(Z)) \mid Z \in U\}$ of any $C^1$ (in particular, any holomorphic) map
$\Phi : U \subseteq M_2(\mathbb{C}) \to M_2(\mathbb{C}) \times M_2(\mathbb{C})$. -/
theorem anticomm_fin_two_not_subset_image_contDiffOn
    {U : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    {Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ContDiffOn ℝ 1 Φ U) :
    ¬ anticommPairSetFinTwo ⊆ Φ '' U :=
  not_subset_image_contDiffOn_of_dimH_ge anticomm_fin_two_dimH_ge_ten hΦ

/-- Local concrete `d = 2` analytic/$C^1$ obstruction (`Section 1`, `line 102`): there exists
a point `p₀` in the $2 \times 2$ anticommuting locus such that for every radius `ε > 0`, the
neighborhood `anticommPairSetFinTwo ∩ Metric.ball p₀ ε` is not contained in the image `Φ '' U`
of any $C^1$ (in particular, holomorphic) map
`Φ : U ⊆ M_2(ℂ) → M_2(ℂ) × M_2(ℂ)`. -/
theorem anticomm_fin_two_not_subset_ball_image_contDiffOn :
    ∃ p₀ ∈ anticommPairSetFinTwo, ∀ ε : ℝ, 0 < ε →
      ∀ {U : Set (Matrix (Fin 2) (Fin 2) ℂ)}
        {Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ},
        ContDiffOn ℝ 1 Φ U → ¬ (anticommPairSetFinTwo ∩ Metric.ball p₀ ε) ⊆ Φ '' U := by
  let u₀ : Fin 5 → ℂ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨anticommAnalyticMapFinTwo u₀,
    range_anticommAnalyticMapFinTwo_subset ⟨u₀, rfl⟩, fun ε hε U Φ hΦ ↦ ?_⟩
  let B : Set (Fin 5 → ℂ) := Metric.ball u₀ (1 / 16)
  let B' : Set (Fin 5 → ℂ) :=
    B ∩ anticommAnalyticMapFinTwo ⁻¹' Metric.ball (anticommAnalyticMapFinTwo u₀) ε
  have hcont : Continuous anticommAnalyticMapFinTwo := by
    refine Continuous.prodMk ?_ ?_ <;>
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_ <;>
      fin_cases i <;> fin_cases j <;> dsimp [anticommAnalyticMapFinTwo] <;> continuity
  have hB'_open : IsOpen B' :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hcont)
  have hu₀_B' : u₀ ∈ B' :=
    ⟨Metric.mem_ball_self (by norm_num), Metric.mem_ball_self hε⟩
  have hB'_nhds : B' ∈ 𝓝 u₀ := hB'_open.mem_nhds hu₀_B'
  have hfinC : Module.finrank ℝ ℂ = 2 := by
    rw [Complex.equivRealProdLm.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfin5 : Module.finrank ℝ (Fin 5 → ℂ) = 2 * (2 ^ 2 + 1) := by
    rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfinC,
      smul_eq_mul]
    norm_num
  have hdimB' : dimH B' = ((2 * (2 ^ 2 + 1) : ℕ) : ℝ≥0∞) := by
    rw [Real.dimH_of_mem_nhds hB'_nhds, hfin5]
  have hdim_univ : dimH (Set.univ : Set B') = dimH B' := by
    have himg : ((↑) : B' → Fin 5 → ℂ) '' (Set.univ : Set B') = B' := by simp
    exact (isometry_subtype_coe.dimH_image (Set.univ : Set B')).symm.trans (congrArg dimH himg)
  have hanti : AntilipschitzWith 4 (B'.domRestrict anticommAnalyticMapFinTwo) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    exact antilipschitzWith_anticommAnalyticMapFinTwo.le_mul_dist
      ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
  have hrew : (B'.domRestrict anticommAnalyticMapFinTwo) '' (Set.univ : Set B') =
      anticommAnalyticMapFinTwo '' B' := by
    ext p; simp [Set.domRestrict]
  have hsub : anticommAnalyticMapFinTwo '' B' ⊆
      anticommPairSetFinTwo ∩ Metric.ball (anticommAnalyticMapFinTwo u₀) ε := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨range_anticommAnalyticMapFinTwo_subset ⟨u, rfl⟩, hu.2⟩
  have hdim : ((2 * (2 ^ 2 + 1) : ℕ) : ℝ≥0∞) ≤
      dimH (anticommPairSetFinTwo ∩ Metric.ball (anticommAnalyticMapFinTwo u₀) ε) := calc
    ((2 * (2 ^ 2 + 1) : ℕ) : ℝ≥0∞) = dimH (Set.univ : Set B') := by rw [hdim_univ, hdimB']
    _ ≤ dimH ((B'.domRestrict anticommAnalyticMapFinTwo) '' (Set.univ : Set B')) :=
      hanti.le_dimH_image (Set.univ : Set B')
    _ = dimH (anticommAnalyticMapFinTwo '' B') := by rw [hrew]
    _ ≤ dimH (anticommPairSetFinTwo ∩ Metric.ball (anticommAnalyticMapFinTwo u₀) ε) :=
      dimH_mono hsub
  exact not_subset_image_contDiffOn_of_dimH_ge hdim hΦ

end Papers.arxiv_2610_33425
