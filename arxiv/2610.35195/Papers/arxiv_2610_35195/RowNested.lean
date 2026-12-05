module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Matthias Voigt, "Global
   $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton
   Methods", arXiv:2610.35195, https://arxiv.org/abs/2610.35195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2610_35195.Multilevel
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Row-Nested Restriction Operators: Algebraic, Spectral, and Projector Structure

Formalization under standard Lean axioms of row-nested restriction hierarchies for the multilevel
gradient-regularized Newton method (MLRN), covering their algebraic, subspace-nesting, spectral
interlacing, and orthogonal-projector properties together with canonical constructions:

1. **Row-nested restriction operators**: typeclass `IsRowNested`, block decomposition, reduced
   gradient norm monotonicity (`norm_sq_toEuclideanLin_eq_add`, `norm_toEuclideanLin_le_of_lt`),
   prolongation range and restriction kernel nesting (`range_prolongation_le`,
   `range_prolongation_lt`, `ker_restriction_le`, `ker_restriction_lt`), operator norm monotonicity
   (`opNorm_le_of_lt`, `maxOpNorm_eq_last`, `forall_lt_opNorm_iff`), and simplification of the
   eligible, coarse, and fine iteration index sets (`multilevelEligible_subset_of_lt`,
   `biUnion_multilevelEligible_lt_eq`, `multilevelCoarseSet_zero`, `multilevelCoarseSet_succ`,
   `multilevelAllCoarse_eq_eligible_last`, `multilevelFineSet_eq_compl_eligible_last`).
2. **Reduced Hessian principal submatrices and Cauchy interlacing**: principal submatrix identity
   `reducedHessian_submatrix_eq`, symmetry `isHermitian_reducedHessian`, decreasing and increasing
   eigenvalue interlacing (`reducedHessian_eigenvalues₀_submatrix_le`,
   `reducedHessian_eigenvalues₀_le_submatrix`, `reducedHessianEigInc`,
   `reducedHessian_cauchy_interlacing`), and preservation of positive semidefiniteness and
   positive definiteness (`reducedHessian_posSemidef`, `reducedHessian_posDef`).
3. **Orthonormal-row projectors and canonical constructions**: orthogonal projectors
   `nestedProjector` ($Q_i = R_i^\top R_i$), symmetry, idempotence, prolongation-range agreement
   `range_nestedProjector_eq`, nested absorption `nestedProjector_mul_eq_of_lt`, Loewner
   monotonicity `nestedProjector_loewner_le`, full row rank and unit spectral norm from
   $A A^\top = I$, standard-basis row-selection restrictions `basisRestriction`, and top-rows
   restrictions `topRowsRestriction`.

## Main declarations

- `Papers.arxiv_2610_35195.IsRowNested`: row-nested restriction operator hierarchy.
- `Papers.arxiv_2610_35195.norm_toEuclideanLin_le_of_lt`,
  `Papers.arxiv_2610_35195.range_prolongation_lt`,
  `Papers.arxiv_2610_35195.ker_restriction_lt`,
  `Papers.arxiv_2610_35195.maxOpNorm_eq_last`: norm monotonicity and subspace nesting.
- `Papers.arxiv_2610_35195.reducedHessian_submatrix_eq`,
  `Papers.arxiv_2610_35195.reducedHessian_cauchy_interlacing`,
  `Papers.arxiv_2610_35195.reducedHessian_posSemidef`,
  `Papers.arxiv_2610_35195.reducedHessian_posDef`: spectral interlacing and definiteness.
- `Papers.arxiv_2610_35195.nestedProjector`,
  `Papers.arxiv_2610_35195.nestedProjector_loewner_le`,
  `Papers.arxiv_2610_35195.basisRestriction`,
  `Papers.arxiv_2610_35195.topRowsRestriction`: orthonormal projectors and canonical families.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 3.2: `IsRowNested`, `rowNested_prefix_eq`,
  `exists_rowNested_subblock`, `isRowNested_iff`, `norm_sq_toEuclideanLin_eq_add`,
  `norm_toEuclideanLin_le_of_lt`, `range_prolongation_le`, `range_prolongation_lt`,
  `ker_restriction_le`, `ker_restriction_lt`, `opNorm_le_of_lt`, `maxOpNorm_eq_last`,
  `forall_lt_opNorm_iff`, `multilevelEligible_subset_of_lt`, `biUnion_multilevelEligible_lt_eq`,
  `multilevelCoarseSet_zero`, `multilevelCoarseSet_succ`, `multilevelAllCoarse_eq_eligible_last`,
  `multilevelFineSet_eq_compl_eligible_last`.
- Section 3.2 (`\label{rem:nested-orthonormal}` and surrounding remarks):
  `reducedHessian_submatrix_eq`, `isHermitian_reducedHessian`,
  `reducedHessian_eigenvalues₀_submatrix_le`, `reducedHessian_eigenvalues₀_le_submatrix`,
  `reducedHessianEigInc`, `reducedHessian_cauchy_interlacing`, `reducedHessian_posSemidef`,
  `reducedHessian_posDef`, `nestedProjector`, `nestedProjector_isHermitian`,
  `nestedProjector_idempotent`, `range_nestedProjector_eq`, `nestedProjector_mul_eq_of_lt`,
  `nestedProjector_loewner_le`, `fullRowRank_of_mul_transpose_eq_one`,
  `opNorm_eq_one_of_mul_transpose_eq_one`, `basisRestriction`, `isRowNested_basisRestriction`,
  `basisRestriction_mul_transpose`, `rank_basisRestriction`, `opNorm_basisRestriction`,
  `topRowsRestriction`, `isRowNested_topRowsRestriction`, `rank_topRowsRestriction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Row-nested restriction operators and algebraic properties -/

section RowNestedAlgebra

/-- A family of restriction operators `R i : Matrix (Fin (d i)) (Fin n) ℝ` is row-nested if
the coarse dimensions satisfy `d 0 < d 1 < ... < d (ℓ - 1) < n` and each `R (i + 1)` extends
`R i` by appending `d (i + 1) - d i` additional rows at the bottom. -/
class IsRowNested {ℓ n : ℕ} (d : Fin ℓ → ℕ)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) : Prop where
  /-- Coarse dimensions are strictly increasing across levels. -/
  dim_strictMono : StrictMono d
  /-- Every coarse level dimension is strictly smaller than the ambient dimension `n`. -/
  dim_lt : ∀ i : Fin ℓ, d i < n
  /-- Each restriction operator `R (i + 1)` stacks `R i` above an additional block `R_hat` of
  `d (i + 1) - d i` rows. -/
  row_nested : ∀ (i : Fin ℓ) (hi : (i : ℕ) + 1 < ℓ),
    ∃ R_hat : Matrix (Fin (d ⟨i + 1, hi⟩ - d i)) (Fin n) ℝ,
      (∀ r c, R ⟨i + 1, hi⟩
        (Fin.castLE (dim_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).le r) c =
        R i r c) ∧
      (∀ r c, R ⟨i + 1, hi⟩ ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ c = R_hat r c)

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ} {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}

/-- Every coarse level dimension in a row-nested family satisfies `d i ≤ n`. -/
theorem IsRowNested.dim_le [IsRowNested d R] (i : Fin ℓ) : d i ≤ n :=
  (IsRowNested.dim_lt (R := R) i).le

private lemma rowNested_prefix_aux [IsRowNested d R] :
    ∀ (m : ℕ) (i j : Fin ℓ), j.1 = i.1 + m → ∀ (hle : d i ≤ d j)
      (r : Fin (d i)) (c : Fin n),
      R j (Fin.castLE hle r) c = R i r c := by
  intro m
  induction m with
  | zero =>
    intro i j hij hle r c
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    rfl
  | succ m ih =>
    intro i j hij hle r c
    have hi1 : i.1 + 1 < ℓ := by omega
    let i1 : Fin ℓ := ⟨i.1 + 1, hi1⟩
    have hle1 : d i ≤ d i1 :=
      (IsRowNested.dim_strictMono (R := R) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).le
    have hle2 : d i1 ≤ d j :=
      (IsRowNested.dim_strictMono (R := R)).monotone (Fin.mk_le_mk.mpr (by omega))
    obtain ⟨_, hpref, _⟩ := IsRowNested.row_nested (R := R) i hi1
    have hstep1 := ih i1 j (by dsimp [i1]; omega) hle2 (Fin.castLE hle1 r) c
    have hcast : Fin.castLE hle2 (Fin.castLE hle1 r) = Fin.castLE hle r := rfl
    rw [hcast] at hstep1
    exact hstep1.trans (hpref r c)

/-- For any `i ≤ j`, the top `d i` rows of `R j` coincide with `R i`. -/
theorem rowNested_prefix_eq [IsRowNested d R] {i j : Fin ℓ} (hij : i ≤ j)
    (r : Fin (d i)) (c : Fin n) :
    R j (Fin.castLE ((IsRowNested.dim_strictMono (R := R)).monotone hij) r) c = R i r c := by
  have hij_nat : i.1 ≤ j.1 := hij
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hij_nat
  exact rowNested_prefix_aux m i j hm ((IsRowNested.dim_strictMono (R := R)).monotone hij) r c

/-- For any `i < j`, `R j` decomposes into `R i` stacked above a matrix
`R_hat : Matrix (Fin (d j - d i)) (Fin n) ℝ`. -/
theorem exists_rowNested_subblock [IsRowNested d R] {i j : Fin ℓ} (hij : i < j) :
    ∃ R_hat : Matrix (Fin (d j - d i)) (Fin n) ℝ,
      (∀ r c, R j (Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le r) c = R i r c) ∧
      (∀ r c, R j ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ c = R_hat r c) := by
  refine ⟨Matrix.of fun r c ↦ R j ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ c,
    fun r c ↦ rowNested_prefix_eq hij.le r c, fun _ _ ↦ rfl⟩

/-- Characterization of `IsRowNested` in terms of strict dimension monotonicity, ambient
dimension bounds, and one-step row prefix agreement. -/
theorem isRowNested_iff (d : Fin ℓ → ℕ) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) :
    IsRowNested d R ↔
      StrictMono d ∧ (∀ i : Fin ℓ, d i < n) ∧
        ∀ (i : Fin ℓ) (hi : (i : ℕ) + 1 < ℓ) (hdi : d i ≤ d ⟨i + 1, hi⟩)
          (r : Fin (d i)) (c : Fin n),
          R ⟨i + 1, hi⟩ (Fin.castLE hdi r) c = R i r c := by
  refine ⟨fun h ↦ ⟨h.dim_strictMono, h.dim_lt, fun i hi _ r c ↦ ?_⟩,
    fun ⟨hd_mono, hd_lt, hpref⟩ ↦ ⟨hd_mono, hd_lt, fun i hi ↦ ?_⟩⟩
  · obtain ⟨_, hp, _⟩ := h.row_nested i hi
    exact hp r c
  · refine ⟨Matrix.of fun r c ↦ R ⟨i + 1, hi⟩ ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ c,
      fun r c ↦ hpref i hi _ r c, fun _ _ ↦ rfl⟩

private lemma sum_fin_split {a b : ℕ} (hab : a ≤ b) (g : Fin b → ℝ) :
    (∑ k : Fin b, g k) =
      (∑ r : Fin a, g (Fin.castLE hab r)) +
        (∑ r : Fin (b - a), g ⟨a + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩) := by
  let e : Fin (a + (b - a)) ≃ Fin b := finCongr (Nat.add_sub_of_le hab)
  rw [← Equiv.sum_comp e g, Fin.sum_univ_add]
  rfl

/-- Pythagorean norm decomposition $\|R_j v\|^2 = \|R_i v\|^2 + \|\widehat R_{ij} v\|^2$ for
row-nested restriction operators with `i < j`. -/
theorem norm_sq_toEuclideanLin_eq_add [IsRowNested d R] {i j : Fin ℓ} (hij : i < j) :
    ∃ R_hat : Matrix (Fin (d j - d i)) (Fin n) ℝ,
      ∀ v : EuclideanSpace ℝ (Fin n),
        ‖(R j).toEuclideanLin v‖ ^ 2 =
          ‖(R i).toEuclideanLin v‖ ^ 2 + ‖R_hat.toEuclideanLin v‖ ^ 2 := by
  obtain ⟨R_hat, htop, hbot⟩ := exists_rowNested_subblock (R := R) hij
  refine ⟨R_hat, fun v ↦ ?_⟩
  have hle : d i ≤ d j := (IsRowNested.dim_strictMono (R := R) hij).le
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [sum_fin_split hle]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, htop r]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hbot r]

/-- Monotonicity of reduced gradient norms $\|R_i v\| \le \|R_j v\|$ for `i < j`. -/
theorem norm_toEuclideanLin_le_of_lt [IsRowNested d R] {i j : Fin ℓ} (hij : i < j)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(R i).toEuclideanLin v‖ ≤ ‖(R j).toEuclideanLin v‖ := by
  obtain ⟨R_hat, hsq⟩ := norm_sq_toEuclideanLin_eq_add (R := R) hij
  have hsq_le : ‖(R i).toEuclideanLin v‖ ^ 2 ≤ ‖(R j).toEuclideanLin v‖ ^ 2 := by
    linarith [hsq v, sq_nonneg ‖R_hat.toEuclideanLin v‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le

/-- Monotonicity of reduced gradient norms $\|R_i v\| \le \|R_j v\|$ for `i ≤ j`. -/
theorem norm_toEuclideanLin_le_of_le [IsRowNested d R] {i j : Fin ℓ} (hij : i ≤ j)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(R i).toEuclideanLin v‖ ≤ ‖(R j).toEuclideanLin v‖ := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact norm_toEuclideanLin_le_of_lt hlt v

private lemma injective_vecMul_iff_rank_eq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Function.Injective A.vecMul ↔ A.rank = m := by
  have hlin : (A.vecMulLinear : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = Aᵀ.mulVecLin := by
    ext x c
    simp
  have hrange : Module.finrank ℝ (LinearMap.range A.vecMulLinear) = A.rank := by
    rw [hlin, ← Matrix.rank_transpose]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  rw [hrange, Module.finrank_fin_fun] at hdim
  have hinj_ker : Function.Injective A.vecMul ↔ LinearMap.ker A.vecMulLinear = ⊥ := by
    change Function.Injective A.vecMulLinear ↔ LinearMap.ker A.vecMulLinear = ⊥
    exact LinearMap.ker_eq_bot.symm
  rw [hinj_ker, ← Submodule.finrank_eq_zero]
  omega

private lemma rank_le_rows {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : A.rank ≤ m := by
  have hlin : (A.vecMulLinear : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = Aᵀ.mulVecLin := by
    ext x c
    simp
  have hrange : Module.finrank ℝ (LinearMap.range A.vecMulLinear) = A.rank := by
    rw [hlin, ← Matrix.rank_transpose]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker A.vecMulLinear
  rw [hrange, Module.finrank_fin_fun] at hdim
  omega

/-- Prolongation range nesting $\mathrm{range}(R_i^\top) \le \mathrm{range}(R_j^\top)$ for
`i < j`. -/
theorem range_prolongation_le [IsRowNested d R] {i j : Fin ℓ} (hij : i < j) :
    LinearMap.range (Matrix.toEuclideanLin (R i)ᵀ) ≤
      LinearMap.range (Matrix.toEuclideanLin (R j)ᵀ) := by
  rintro y ⟨u, rfl⟩
  have hle : d i ≤ d j := (IsRowNested.dim_strictMono (R := R) hij).le
  let w : EuclideanSpace ℝ (Fin (d j)) :=
    WithLp.toLp 2 fun k : Fin (d j) ↦ if hk : k.1 < d i then u ⟨k.1, hk⟩ else 0
  refine ⟨w, ?_⟩
  ext c
  change (Matrix.toEuclideanLin (R j)ᵀ w).ofLp c = (Matrix.toEuclideanLin (R i)ᵀ u).ofLp c
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [sum_fin_split hle]
  have hfirst : (∑ r : Fin (d i), R j (Fin.castLE hle r) c * w (Fin.castLE hle r)) =
      ∑ r : Fin (d i), R i r c * u r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_lt : (Fin.castLE hle r).1 < d i := r.2
    have hw : w (Fin.castLE hle r) = u r := by
      simp only [w, hr_lt, ↓reduceDIte]
      rfl
    exact congrArg₂ (· * ·) (rowNested_prefix_eq (R := R) hij.le r c) hw
  have hsecond :
      (∑ r : Fin (d j - d i),
        R j ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ c *
          w ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : ¬ (d i + r.1 < d i) := by omega
    have hw : w ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ = 0 := by
      simp only [w, hnot, ↓reduceDIte]
    rw [hw, mul_zero]
  rw [hfirst, hsecond, add_zero]

/-- Strict prolongation range nesting $\mathrm{range}(R_i^\top) < \mathrm{range}(R_j^\top)$ for
`i < j` when `R j` has full row rank. -/
theorem range_prolongation_lt [IsRowNested d R] {i j : Fin ℓ} (hij : i < j)
    (hRj : (R j).rank = d j) :
    LinearMap.range (Matrix.toEuclideanLin (R i)ᵀ) <
      LinearMap.range (Matrix.toEuclideanLin (R j)ᵀ) := by
  refine lt_of_le_of_ne (range_prolongation_le hij) fun heq ↦ ?_
  have hfin_eq :=
    congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ S) heq
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose,
    Matrix.rank_transpose, hRj] at hfin_eq
  have hle_i : (R i).rank ≤ d i := rank_le_rows (R i)
  have hlt_dim : d i < d j := IsRowNested.dim_strictMono (R := R) hij
  omega

/-- Reverse kernel nesting $\ker(R_j) \le \ker(R_i)$ for `i < j`. -/
theorem ker_restriction_le [IsRowNested d R] {i j : Fin ℓ} (hij : i < j) :
    LinearMap.ker (Matrix.toEuclideanLin (R j)) ≤
      LinearMap.ker (Matrix.toEuclideanLin (R i)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  have hnorm_le : ‖(R i).toEuclideanLin v‖ ≤ 0 := by
    simpa [hv] using norm_toEuclideanLin_le_of_lt (R := R) hij v
  exact norm_le_zero_iff.mp hnorm_le

/-- Strict reverse kernel nesting $\ker(R_j) < \ker(R_i)$ for `i < j` when `R j` has full row
rank. -/
theorem ker_restriction_lt [IsRowNested d R] {i j : Fin ℓ} (hij : i < j)
    (hRj : (R j).rank = d j) :
    LinearMap.ker (Matrix.toEuclideanLin (R j)) <
      LinearMap.ker (Matrix.toEuclideanLin (R i)) := by
  refine lt_of_le_of_ne (ker_restriction_le hij) fun heq ↦ ?_
  have hker_eq :=
    congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ S) heq
  have hdim_i := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (R i))
  have hdim_j := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (R j))
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at hdim_i hdim_j
  rw [hRj] at hdim_j
  have hle_i : (R i).rank ≤ d i := rank_le_rows (R i)
  have hlt_dim : d i < d j := IsRowNested.dim_strictMono (R := R) hij
  omega

/-- Operator norm monotonicity $\|R_i\| \le \|R_j\|$ for `i < j`. -/
theorem opNorm_le_of_lt [IsRowNested d R] {i j : Fin ℓ} (hij : i < j) :
    ‖R i‖ ≤ ‖R j‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (R j)) fun v ↦ ?_
  change ‖(R i).toEuclideanLin v‖ ≤ ‖R j‖ * ‖v‖
  exact (norm_toEuclideanLin_le_of_lt hij v).trans ((R j).l2_opNorm_mulVec v)

/-- Operator norm monotonicity $\|R_i\| \le \|R_j\|$ for `i ≤ j`. -/
theorem opNorm_le_of_le [IsRowNested d R] {i j : Fin ℓ} (hij : i ≤ j) :
    ‖R i‖ ≤ ‖R j‖ := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact opNorm_le_of_lt hlt

/-- For row-nested operators, `maxOpNorm hℓ R` is attained at the top coarse level `ℓ - 1`. -/
theorem maxOpNorm_eq_last (hℓ : 0 < ℓ) [IsRowNested d R] :
    maxOpNorm hℓ R = ‖R ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩‖ := by
  refine le_antisymm ?_ (le_maxOpNorm hℓ R ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)
  rw [maxOpNorm_def]
  exact Finset.sup'_le _ _ fun i _ ↦
    opNorm_le_of_le (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))

/-- For row-nested operators, `σ < ‖R i‖` holds across all coarse levels if and only if
`σ < ‖R ⟨0, hℓ⟩‖` holds at the coarsest level. -/
theorem forall_lt_opNorm_iff (hℓ : 0 < ℓ) [IsRowNested d R] (σ : ℝ) :
    (∀ i : Fin ℓ, σ < ‖R i‖) ↔ σ < ‖R ⟨0, hℓ⟩‖ :=
  ⟨fun h ↦ h ⟨0, hℓ⟩,
    fun h i ↦ h.trans_le (opNorm_le_of_le (Fin.mk_le_mk.mpr (Nat.zero_le i.1)))⟩

/-- Eligibility set nesting $\mathcal{E}_i \subseteq \mathcal{E}_j$ for `i < j`. -/
theorem multilevelEligible_subset_of_lt [IsRowNested d R]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (σ ε : ℝ) {i j : Fin ℓ} (hij : i < j) :
    multilevelEligible f x R σ ε i ⊆ multilevelEligible f x R σ ε j := by
  intro k hk
  rw [mem_multilevelEligible_iff, isLevelEligible_iff] at hk ⊢
  have hnorm := norm_toEuclideanLin_le_of_lt (R := R) hij (∇ f (x k))
  exact ⟨hk.1.trans hnorm, hk.2.trans hnorm⟩

/-- Eligibility set nesting $\mathcal{E}_i \subseteq \mathcal{E}_j$ for `i ≤ j`. -/
theorem multilevelEligible_subset_of_le [IsRowNested d R]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (σ ε : ℝ) {i j : Fin ℓ} (hij : i ≤ j) :
    multilevelEligible f x R σ ε i ⊆ multilevelEligible f x R σ ε j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact Set.Subset.rfl
  · exact multilevelEligible_subset_of_lt f x σ ε hlt

/-- Union of eligibility sets strictly below level `i + 1` equals the eligibility set at level `i`:
$\bigcup_{j < i + 1} \mathcal{E}_j = \mathcal{E}_i$. -/
theorem biUnion_multilevelEligible_lt_eq [IsRowNested d R]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (σ ε : ℝ) (i : Fin ℓ) (hi : (i : ℕ) + 1 < ℓ) :
    (⋃ (j : Fin ℓ) (_ : j < ⟨i + 1, hi⟩), multilevelEligible f x R σ ε j) =
      multilevelEligible f x R σ ε i := by
  refine Subset.antisymm (iUnion₂_subset fun j hj ↦ ?_)
    (subset_iUnion₂_of_subset i (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) Subset.rfl)
  exact multilevelEligible_subset_of_le (R := R) f x σ ε (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj))

/-- Lowest-level coarse set identity $\mathcal{C}_0 = \mathcal{E}_0$ at the coarsest level. -/
theorem multilevelCoarseSet_zero (hℓ : 0 < ℓ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (σ ε : ℝ) :
    multilevelCoarseSet f x R σ ε ⟨0, hℓ⟩ = multilevelEligible f x R σ ε ⟨0, hℓ⟩ := by
  ext k
  simp only [mem_multilevelCoarseSet_iff, isLowestEligible_iff, mem_multilevelEligible_iff,
    and_iff_left_iff_imp]
  intro _ j hj
  exact absurd hj (Nat.not_lt_zero j.1)

/-- Lowest-level coarse set difference identity $\mathcal{C}_{i+1} = \mathcal{E}_{i+1} \setminus
\mathcal{E}_i$ for row-nested operators. -/
theorem multilevelCoarseSet_succ [IsRowNested d R] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) (i : Fin ℓ) (hi : (i : ℕ) + 1 < ℓ) :
    multilevelCoarseSet f x R σ ε ⟨i + 1, hi⟩ =
      multilevelEligible f x R σ ε ⟨i + 1, hi⟩ \ multilevelEligible f x R σ ε i := by
  ext k
  simp only [mem_multilevelCoarseSet_iff, isLowestEligible_iff, Set.mem_sdiff,
    mem_multilevelEligible_iff]
  constructor
  · rintro ⟨hi1, hnot⟩
    exact ⟨hi1, hnot i (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩
  · rintro ⟨hi1, hni⟩
    refine ⟨hi1, fun j hj hjk ↦ hni ?_⟩
    have hji : j ≤ i := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj)
    exact multilevelEligible_subset_of_le (R := R) f x σ ε hji hjk

/-- Union of all coarse iteration sets equals the top-level eligibility set:
$\mathcal{C}^{(\ell)} = \mathcal{E}_{\ell - 1}$. -/
theorem multilevelAllCoarse_eq_eligible_last (hℓ : 0 < ℓ) [IsRowNested d R]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) :
    multilevelAllCoarse f x R σ ε =
      multilevelEligible f x R σ ε ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ := by
  ext k
  rw [mem_multilevelAllCoarse_iff_exists_eligible, mem_multilevelEligible_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hle : i ≤ ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)
    exact multilevelEligible_subset_of_le (R := R) f x σ ε hle hi
  · intro hlast
    exact ⟨⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩, hlast⟩

/-- Fine iteration index set equals the complement of the top-level eligibility set:
$\mathcal{F}^{(\ell)} = \mathbb{N} \setminus \mathcal{E}_{\ell - 1}$. -/
theorem multilevelFineSet_eq_compl_eligible_last (hℓ : 0 < ℓ) [IsRowNested d R]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) :
    multilevelFineSet f x R σ ε =
      (multilevelEligible f x R σ ε ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)ᶜ := by
  rw [multilevelFineSet_def, multilevelAllCoarse_eq_eligible_last hℓ]

end RowNestedAlgebra

/-! ### Reduced Hessian principal submatrices, Cauchy interlacing, and definiteness -/

section ReducedHessianSpectral

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

/-- Principal submatrix relation for reduced Hessians: for `i < j`, the leading `d i × d i`
principal submatrix of $R_j H R_j^\top$ equals $R_i H R_i^\top$. -/
theorem reducedHessian_submatrix_eq {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    [IsRowNested d R] {i j : Fin ℓ} (hij : i < j) (H : Matrix (Fin n) (Fin n) ℝ) :
    (R j * H * (R j)ᵀ).submatrix
        (Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le)
        (Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le) =
      R i * H * (R i)ᵀ := by
  ext r s
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    rowNested_prefix_eq hij.le]

/-- Symmetry of the reduced Hessian $R_i \nabla^2 f(x) R_i^\top$ for `C²` functions. -/
theorem isHermitian_reducedHessian {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin ℓ) :
    (R i * hessianMatrix f x * (R i)ᵀ).IsHermitian := by
  have hH : (hessianMatrix f x)ᵀ = hessianMatrix f x := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_hessianMatrix hf x).eq
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hH,
    Matrix.mul_assoc]

private lemma eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (r : Fin (Fintype.card (Fin m))) :
    hA.eigenvalues₀ r = hB.eigenvalues₀ r := by
  subst hAB
  rfl

/-- Cauchy interlacing upper bound in decreasing eigenvalue order:
$\lambda_r^{\downarrow}(R_i \nabla^2 f(x) R_i^\top) \le
\lambda_r^{\downarrow}(R_j \nabla^2 f(x) R_j^\top)$ for `i < j`. -/
theorem reducedHessian_eigenvalues₀_submatrix_le
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {i j : Fin ℓ} (hij : i < j) (r : Fin (d i)) :
    (isHermitian_reducedHessian hf R x i).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d i)).symm r) ≤
      (isHermitian_reducedHessian hf R x j).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d j)).symm
          (Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le r)) := by
  let emb : Fin (d i) ↪ Fin (d j) :=
    ⟨Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le, Fin.castLE_injective _⟩
  let r₀ : Fin (Fintype.card (Fin (d i))) := Fin.cast (Fintype.card_fin (d i)).symm r
  have hsub := (isHermitian_reducedHessian hf R x j).eigenvalues₀_submatrix_le emb r₀
  have heq := reducedHessian_submatrix_eq (R := R) hij (hessianMatrix f x)
  have hlhs : ((isHermitian_reducedHessian hf R x j).submatrix emb).eigenvalues₀ r₀ =
      (isHermitian_reducedHessian hf R x i).eigenvalues₀ r₀ :=
    eigenvalues₀_congr heq _ _ r₀
  have hrhs : (isHermitian_reducedHessian hf R x j).eigenvalues₀
      (Fin.castLE (Fintype.card_le_of_embedding emb) r₀) =
      (isHermitian_reducedHessian hf R x j).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d j)).symm
          (Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le r)) :=
    congrArg _ (Fin.ext rfl)
  linarith

/-- Cauchy interlacing lower bound in decreasing eigenvalue order:
$\lambda_{r + d_j - d_i}^{\downarrow}(R_j \nabla^2 f(x) R_j^\top) \le
\lambda_r^{\downarrow}(R_i \nabla^2 f(x) R_i^\top)$ for `i < j`. -/
theorem reducedHessian_eigenvalues₀_le_submatrix
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {i j : Fin ℓ} (hij : i < j) (r : Fin (d i)) :
    (isHermitian_reducedHessian hf R x j).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d j)).symm
          ⟨r.1 + (d j - d i), by have := IsRowNested.dim_strictMono (R := R) hij; omega⟩) ≤
      (isHermitian_reducedHessian hf R x i).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d i)).symm r) := by
  let emb : Fin (d i) ↪ Fin (d j) :=
    ⟨Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le, Fin.castLE_injective _⟩
  let r₀ : Fin (Fintype.card (Fin (d i))) := Fin.cast (Fintype.card_fin (d i)).symm r
  have hsub := (isHermitian_reducedHessian hf R x j).eigenvalues₀_le_eigenvalues₀_submatrix emb r₀
  have heq := reducedHessian_submatrix_eq (R := R) hij (hessianMatrix f x)
  have hrhs : ((isHermitian_reducedHessian hf R x j).submatrix emb).eigenvalues₀ r₀ =
      (isHermitian_reducedHessian hf R x i).eigenvalues₀ r₀ :=
    eigenvalues₀_congr heq _ _ r₀
  have hlhs : (isHermitian_reducedHessian hf R x j).eigenvalues₀
      (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding emb))
        (r₀.addNat (Fintype.card (Fin (d j)) - Fintype.card (Fin (d i))))) =
      (isHermitian_reducedHessian hf R x j).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d j)).symm
          ⟨r.1 + (d j - d i),
            by have := IsRowNested.dim_strictMono (R := R) hij; omega⟩) := by
    congr 1
    ext
    simp [r₀, Fintype.card_fin]
  linarith

/-- Eigenvalues of the reduced Hessian $R_i \nabla^2 f(x) R_i^\top$ ordered nondecreasingly:
$\lambda_0^{\uparrow} \le \lambda_1^{\uparrow} \le \cdots \le \lambda_{d_i - 1}^{\uparrow}$. -/
noncomputable def reducedHessianEigInc {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin ℓ) (r : Fin (d i)) : ℝ :=
  (isHermitian_reducedHessian hf R x i).eigenvalues₀
    (Fin.cast (Fintype.card_fin (d i)).symm ⟨d i - 1 - r.1, by omega⟩)

/-- Unfolding equation for `reducedHessianEigInc`. -/
theorem reducedHessianEigInc_def {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin ℓ) (r : Fin (d i)) :
    reducedHessianEigInc hf R x i r =
      (isHermitian_reducedHessian hf R x i).eigenvalues₀
        (Fin.cast (Fintype.card_fin (d i)).symm ⟨d i - 1 - r.1, by omega⟩) := rfl

/-- `reducedHessianEigInc hf R x i` is monotone (nondecreasing) in `r`. -/
theorem monotone_reducedHessianEigInc {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin ℓ) :
    Monotone (reducedHessianEigInc hf R x i) := by
  intro r₁ r₂ hr
  rw [reducedHessianEigInc_def, reducedHessianEigInc_def]
  exact (isHermitian_reducedHessian hf R x i).eigenvalues₀_antitone
    (Fin.le_iff_val_le_val.mpr (by simp; omega))

/-- Cauchy interlacing theorem for reduced Hessians in nondecreasing eigenvalue order:
$\lambda_r^{\uparrow}(R_j \nabla^2 f(x) P_j) \le \lambda_r^{\uparrow}(R_i \nabla^2 f(x) P_i) \le
\lambda_{r + d_j - d_i}^{\uparrow}(R_j \nabla^2 f(x) P_j)$ for `i < j`. -/
theorem reducedHessian_cauchy_interlacing
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} [IsRowNested d R]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) {i j : Fin ℓ} (hij : i < j) (r : Fin (d i)) :
    reducedHessianEigInc hf R x j
        (Fin.castLE (IsRowNested.dim_strictMono (R := R) hij).le r) ≤
      reducedHessianEigInc hf R x i r ∧
    reducedHessianEigInc hf R x i r ≤
      reducedHessianEigInc hf R x j
        ⟨r.1 + (d j - d i), by have := IsRowNested.dim_strictMono (R := R) hij; omega⟩ := by
  have hdim : d i < d j := IsRowNested.dim_strictMono (R := R) hij
  let s : Fin (d i) := ⟨d i - 1 - r.1, by omega⟩
  rw [reducedHessianEigInc_def, reducedHessianEigInc_def, reducedHessianEigInc_def]
  constructor
  · have hlow := reducedHessian_eigenvalues₀_le_submatrix (R := R) hf x hij s
    have hidx : Fin.cast (Fintype.card_fin (d j)).symm
        (⟨s.1 + (d j - d i), by omega⟩ : Fin (d j)) =
        Fin.cast (Fintype.card_fin (d j)).symm
          ⟨d j - 1 - (Fin.castLE hdim.le r).1, by omega⟩ := by
      congr 1
      exact Fin.ext (by dsimp [s]; omega)
    rw [hidx] at hlow
    exact hlow
  · have hupp := reducedHessian_eigenvalues₀_submatrix_le (R := R) hf x hij s
    have hidx : Fin.cast (Fintype.card_fin (d j)).symm (Fin.castLE hdim.le s) =
        Fin.cast (Fintype.card_fin (d j)).symm
          (⟨d j - 1 - (r.1 + (d j - d i)), by omega⟩ : Fin (d j)) := by
      congr 1
      exact Fin.ext (by dsimp [s]; omega)
    rw [hidx] at hupp
    exact hupp

/-- Positive semidefiniteness of reduced Hessians $R_i \nabla^2 f(x) R_i^\top \succeq 0$ for
convex `C²` functions. -/
theorem reducedHessian_posSemidef {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    (R i * hessianMatrix f x * (R i)ᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_hessianMatrix hf hconv x).mul_mul_conjTranspose_same (R i)

/-- Strict positive definiteness of reduced Hessians $R_i \nabla^2 f(x) R_i^\top \succ 0$ when
$\nabla^2 f(x) \succ 0$ and `R i` has full row rank. -/
theorem reducedHessian_posDef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hH : (hessianMatrix f x).PosDef) (i : Fin ℓ) (hRi : (R i).rank = d i) :
    (R i * hessianMatrix f x * (R i)ᵀ).PosDef := by
  have hinj : Function.Injective (R i).vecMul :=
    (injective_vecMul_iff_rank_eq (R i)).mpr hRi
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.mul_mul_conjTranspose_same hinj

end ReducedHessianSpectral

/-! ### Orthonormal-row projectors and canonical constructions -/

section OrthonormalAndCanonical

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

/-- Orthogonal projector $Q_i = R_i^\top R_i \in \mathbb{R}^{n \times n}$ associated with
restriction operator `R i`. -/
def nestedProjector (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (i : Fin ℓ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (R i)ᵀ * R i

/-- Unfolding equation for `nestedProjector`. -/
theorem nestedProjector_def (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (i : Fin ℓ) :
    nestedProjector R i = (R i)ᵀ * R i := rfl

/-- Symmetry of the orthogonal projector $Q_i = R_i^\top R_i$. -/
theorem nestedProjector_isHermitian (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (i : Fin ℓ) :
    (nestedProjector R i).IsHermitian := by
  rw [nestedProjector_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

private lemma nestedProjector_transpose (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (i : Fin ℓ) : (nestedProjector R i)ᵀ = nestedProjector R i := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (nestedProjector_isHermitian R i).eq

/-- Idempotence $Q_i^2 = Q_i$ when `R i` has orthonormal rows ($R_i R_i^\top = I_{d_i}$). -/
theorem nestedProjector_idempotent (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (i : Fin ℓ) (hR : R i * (R i)ᵀ = 1) :
    nestedProjector R i * nestedProjector R i = nestedProjector R i := by
  rw [nestedProjector_def, Matrix.mul_assoc, ← Matrix.mul_assoc (R i), hR, Matrix.one_mul]

/-- Under orthonormal rows ($R_i R_i^\top = I_{d_i}$), the Euclidean range of $Q_i = R_i^\top R_i$
coincides with the prolongation subspace $\mathrm{range}(R_i^\top)$. -/
theorem range_nestedProjector_eq (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ)
    (i : Fin ℓ) (hR : R i * (R i)ᵀ = 1) :
    LinearMap.range (Matrix.toEuclideanLin (nestedProjector R i)) =
      LinearMap.range (Matrix.toEuclideanLin (R i)ᵀ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨(R i).toEuclideanLin v, ?_⟩
    ext c
    simp [nestedProjector_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  · rintro _ ⟨u, rfl⟩
    refine ⟨(R i)ᵀ.toEuclideanLin u, ?_⟩
    have hmul : nestedProjector R i * (R i)ᵀ = (R i)ᵀ := by
      rw [nestedProjector_def, Matrix.mul_assoc, hR, Matrix.mul_one]
    ext c
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul]

/-- Nested projector absorption $Q_i Q_j = Q_i$ and $Q_j Q_i = Q_i$ for `i < j` under
orthonormal rows. -/
theorem nestedProjector_mul_eq_of_lt {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    [IsRowNested d R] (hR : ∀ k : Fin ℓ, R k * (R k)ᵀ = 1) {i j : Fin ℓ} (hij : i < j) :
    nestedProjector R i * nestedProjector R j = nestedProjector R i ∧
      nestedProjector R j * nestedProjector R i = nestedProjector R i := by
  have hle : d i ≤ d j := (IsRowNested.dim_strictMono (R := R) hij).le
  have hij_mul : R i * (R j)ᵀ * R j = R i := by
    ext r c
    have hrow : (R i * (R j)ᵀ) =
        Matrix.of fun (a : Fin (d i)) (b : Fin (d j)) ↦
          (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) (Fin.castLE hle a) b := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      have hjj := congrArg (fun M : Matrix (Fin (d j)) (Fin (d j)) ℝ ↦ M (Fin.castLE hle a) b)
        (hR j)
      simpa [Matrix.mul_apply, rowNested_prefix_eq hij.le a] using hjj
    rw [hrow]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, rowNested_prefix_eq hij.le r c]
  have h1 : nestedProjector R i * nestedProjector R j = nestedProjector R i := by
    rw [nestedProjector_def, nestedProjector_def, Matrix.mul_assoc,
      ← Matrix.mul_assoc (R i), hij_mul]
  have h2 : nestedProjector R j * nestedProjector R i = nestedProjector R i := by
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul, nestedProjector_transpose R i, nestedProjector_transpose R j]
    exact h1
  exact ⟨h1, h2⟩

/-- Loewner order monotonicity $Q_j - Q_i \succeq 0$ for `i < j` under orthonormal rows. -/
theorem nestedProjector_loewner_le {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    [IsRowNested d R] (hR : ∀ k : Fin ℓ, R k * (R k)ᵀ = 1) {i j : Fin ℓ} (hij : i < j) :
    (nestedProjector R j - nestedProjector R i).PosSemidef := by
  set Q_i := nestedProjector R i
  set Q_j := nestedProjector R j
  obtain ⟨hij1, hij2⟩ := nestedProjector_mul_eq_of_lt hR hij
  have hidem_i := nestedProjector_idempotent R i (hR i)
  have hidem_j := nestedProjector_idempotent R j (hR j)
  have hsq : (Q_j - Q_i)ᵀ * (Q_j - Q_i) = Q_j - Q_i := by
    rw [Matrix.transpose_sub, nestedProjector_transpose R j, nestedProjector_transpose R i,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hidem_j, hij2, hij1, hidem_i]
    abel
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((nestedProjector_isHermitian R j).sub (nestedProjector_isHermitian R i)) fun v ↦ ?_
  have hdot : star v ⬝ᵥ ((Q_j - Q_i) *ᵥ v) =
      ((Q_j - Q_i) *ᵥ v) ⬝ᵥ ((Q_j - Q_i) *ᵥ v) := by
    calc star v ⬝ᵥ ((Q_j - Q_i) *ᵥ v)
        = v ⬝ᵥ (((Q_j - Q_i)ᵀ * (Q_j - Q_i)) *ᵥ v) := by rw [hsq, star_trivial]
      _ = v ⬝ᵥ ((Q_j - Q_i)ᵀ *ᵥ ((Q_j - Q_i) *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
      _ = ((Q_j - Q_i) *ᵥ v) ⬝ᵥ ((Q_j - Q_i) *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot, dotProduct]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- Any matrix $A \in \mathbb{R}^{m \times k}$ satisfying $A A^\top = I_m$ has full row rank
`A.rank = m`. -/
theorem fullRowRank_of_mul_transpose_eq_one {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    (hA : A * Aᵀ = 1) :
    A.rank = m := by
  refine (injective_vecMul_iff_rank_eq A).mp fun x y hxy ↦ ?_
  have hx : x ᵥ* A ᵥ* Aᵀ = x := by
    rw [Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
  have hy : y ᵥ* A ᵥ* Aᵀ = y := by
    rw [Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
  dsimp at hxy
  rw [← hx, ← hy, hxy]

/-- Any nonempty matrix $A \in \mathbb{R}^{m \times k}$ satisfying $A A^\top = I_m$ has unit
spectral norm `‖A‖ = 1`. -/
theorem opNorm_eq_one_of_mul_transpose_eq_one {m k : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin k) ℝ} (hA : A * Aᵀ = 1) :
    ‖A‖ = 1 := by
  have hisom : ∀ w : EuclideanSpace ℝ (Fin m), ‖Aᵀ.toEuclideanLin w‖ = ‖w‖ := by
    intro w
    have hsq : ‖Aᵀ.toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Aᵀ (1 : Matrix (Fin k) (Fin k) ℝ) w
      have hone_k : ∀ u : EuclideanSpace ℝ (Fin k),
          (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin u = u := fun u ↦ by ext c; simp
      have hone_m : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin w = w := by ext r; simp
      rw [hone_k] at h1
      rw [h1, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        Matrix.mul_one, hA, hone_m]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hAt : ‖Aᵀ‖ = 1 := by
    rw [Matrix.l2_opNorm_def]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      change ‖Aᵀ.toEuclideanLin w‖ ≤ 1 * ‖w‖
      rw [hisom w, one_mul]
    · let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hle :=
        ((Matrix.toEuclideanLin Aᵀ :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)).toContinuousLinearMap).le_opNorm
          e₀
      have hact : ‖Aᵀ.toEuclideanLin e₀‖ = 1 := by rw [hisom e₀, he₀]
      change ‖Aᵀ.toEuclideanLin e₀‖ ≤ _ * ‖e₀‖ at hle
      rw [hact, he₀, mul_one] at hle
      exact hle
  have hnorm_eq : ‖Aᵀ‖ = ‖A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A
  rw [← hnorm_eq, hAt]

/-- Row-selection restriction operator $R_i \in \mathbb{R}^{d_i \times n}$ whose $r$-th row is
the standard basis vector $e_{S_i(r)}^\top$ for an injective index map
`S i : Fin (d i) ↪ Fin n`. -/
def basisRestriction (S : ∀ i : Fin ℓ, Fin (d i) ↪ Fin n) (i : Fin ℓ) :
    Matrix (Fin (d i)) (Fin n) ℝ :=
  Matrix.of fun r c ↦ if c = S i r then (1 : ℝ) else 0

/-- Unfolding equation for `basisRestriction`. -/
theorem basisRestriction_def (S : ∀ i : Fin ℓ, Fin (d i) ↪ Fin n) (i : Fin ℓ) :
    basisRestriction S i = Matrix.of fun r c ↦ if c = S i r then (1 : ℝ) else 0 := rfl

/-- Prefix-compatible row-selection maps `S i : Fin (d i) ↪ Fin n` define a row-nested
restriction family. -/
theorem isRowNested_basisRestriction (hd_mono : StrictMono d) (hd_lt : ∀ i : Fin ℓ, d i < n)
    (S : ∀ i : Fin ℓ, Fin (d i) ↪ Fin n)
    (hS : ∀ (i : Fin ℓ) (hi : (i : ℕ) + 1 < ℓ)
      (hdi : d i ≤ d ⟨i + 1, hi⟩) (r : Fin (d i)),
      S ⟨i + 1, hi⟩ (Fin.castLE hdi r) = S i r) :
    IsRowNested d (basisRestriction S) := by
  refine (isRowNested_iff d (basisRestriction S)).mpr ⟨hd_mono, hd_lt, fun i hi hdi r c ↦ ?_⟩
  simp only [basisRestriction_def, Matrix.of_apply, hS i hi hdi r]

/-- Orthonormal-row identity $R_i R_i^\top = I_{d_i}$ for standard-basis row-selection
restrictions. -/
theorem basisRestriction_mul_transpose (S : ∀ i : Fin ℓ, Fin (d i) ↪ Fin n) (i : Fin ℓ) :
    basisRestriction S i * (basisRestriction S i)ᵀ = 1 := by
  ext r₁ r₂
  simp only [basisRestriction_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ ((S i) r₂)]
  simp only [Finset.mem_univ, ↓reduceIte, (S i).injective.eq_iff, eq_comm]

/-- Full row rank `(basisRestriction S i).rank = d i` for standard-basis row-selection
restrictions. -/
theorem rank_basisRestriction (S : ∀ i : Fin ℓ, Fin (d i) ↪ Fin n) (i : Fin ℓ) :
    (basisRestriction S i).rank = d i :=
  fullRowRank_of_mul_transpose_eq_one (basisRestriction_mul_transpose S i)

/-- Unit spectral norm `‖basisRestriction S i‖ = 1` for nonempty standard-basis row-selection
restrictions. -/
theorem opNorm_basisRestriction (S : ∀ i : Fin ℓ, Fin (d i) ↪ Fin n) (i : Fin ℓ)
    (hdi : 0 < d i) :
    ‖basisRestriction S i‖ = 1 :=
  opNorm_eq_one_of_mul_transpose_eq_one hdi (basisRestriction_mul_transpose S i)

/-- Top-$d_i$-rows restriction operator obtained by taking the first `d i` rows of a top-level
matrix `R_last : Matrix (Fin (d ⟨ℓ - 1, _⟩)) (Fin n) ℝ`. -/
def topRowsRestriction (hℓ : 0 < ℓ) (hd_mono : StrictMono d)
    (R_last : Matrix (Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)) (Fin n) ℝ) (i : Fin ℓ) :
    Matrix (Fin (d i)) (Fin n) ℝ :=
  R_last.submatrix
    (Fin.castLE (hd_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)))) id

/-- Unfolding equation for `topRowsRestriction`. -/
theorem topRowsRestriction_def (hℓ : 0 < ℓ) (hd_mono : StrictMono d)
    (R_last : Matrix (Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)) (Fin n) ℝ) (i : Fin ℓ) :
    topRowsRestriction hℓ hd_mono R_last i =
      R_last.submatrix
        (Fin.castLE (hd_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)))) id :=
  rfl

/-- Top-$d_i$-rows restrictions form a row-nested family whenever `d (ℓ - 1) < n`. -/
theorem isRowNested_topRowsRestriction (hℓ : 0 < ℓ) (hd_mono : StrictMono d)
    (hd_lt : d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ < n)
    (R_last : Matrix (Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)) (Fin n) ℝ) :
    IsRowNested d (topRowsRestriction hℓ hd_mono R_last) := by
  refine (isRowNested_iff d (topRowsRestriction hℓ hd_mono R_last)).mpr
    ⟨hd_mono, fun i ↦ ?_, fun _ _ _ _ _ ↦ rfl⟩
  exact lt_of_le_of_lt
    (hd_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))) hd_lt

/-- Top-$d_i$-rows restrictions inherit full row rank from `R_last`. -/
theorem rank_topRowsRestriction (hℓ : 0 < ℓ) (hd_mono : StrictMono d)
    (R_last : Matrix (Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)) (Fin n) ℝ)
    (hR_last : R_last.rank = d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩) (i : Fin ℓ) :
    (topRowsRestriction hℓ hd_mono R_last i).rank = d i := by
  have hinj_last : Function.Injective R_last.vecMul :=
    (injective_vecMul_iff_rank_eq R_last).mpr hR_last
  refine (injective_vecMul_iff_rank_eq (topRowsRestriction hℓ hd_mono R_last i)).mp ?_
  intro x y hxy
  dsimp at hxy
  have hle : d i ≤ d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ :=
    hd_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
  let x_ext : Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩) → ℝ :=
    fun k ↦ if hk : k.1 < d i then x ⟨k.1, hk⟩ else 0
  let y_ext : Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩) → ℝ :=
    fun k ↦ if hk : k.1 < d i then y ⟨k.1, hk⟩ else 0
  have hext_eq : ∀ z : Fin (d i) → ℝ,
      (fun k ↦ if hk : k.1 < d i then z ⟨k.1, hk⟩ else 0) ᵥ* R_last =
        z ᵥ* topRowsRestriction hℓ hd_mono R_last i := by
    intro z
    ext c
    simp only [Matrix.vecMul, dotProduct, topRowsRestriction_def, Matrix.submatrix_apply, id_eq]
    rw [sum_fin_split hle]
    have h1 : (∑ r : Fin (d i),
        (if h : (Fin.castLE hle r).1 < d i then z ⟨(Fin.castLE hle r).1, h⟩ else 0) *
          R_last (Fin.castLE hle r) c) =
        ∑ r : Fin (d i), z r * R_last (Fin.castLE hle r) c := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (Fin.castLE hle r).1 < d i := r.2
      simp only [hr, ↓reduceDIte]
      rfl
    have h2 : (∑ r : Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩ - d i),
        (if h : (⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ :
            Fin (d ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩)).1 < d i
          then z ⟨_, h⟩ else 0) *
          R_last ⟨d i + r.1, Nat.lt_sub_iff_add_lt'.mp r.2⟩ c) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ (d i + r.1 < d i) := by omega
      simp [hnot]
    rw [h1, h2, add_zero]
  have hxy_ext : x_ext ᵥ* R_last = y_ext ᵥ* R_last := by
    dsimp [x_ext, y_ext]
    rw [hext_eq x, hext_eq y, hxy]
  have hExt := hinj_last hxy_ext
  ext r
  have hr : (Fin.castLE hle r).1 < d i := r.2
  have hpt := congrFun hExt (Fin.castLE hle r)
  simpa [x_ext, y_ext, hr] using hpt

end OrthonormalAndCanonical

end Papers.arxiv_2610_35195
