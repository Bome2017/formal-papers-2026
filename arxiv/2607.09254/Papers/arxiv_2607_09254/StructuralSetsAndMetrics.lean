module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On feasibility problems
   with spectral constraints", arXiv:2607.09254, https://arxiv.org/abs/2607.09254. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09254.AlternatingProjections
public import Papers.arxiv_2607_09254.PolyhedralSpectralSets
public import Papers.arxiv_2607_09254.SpectralProjection

/-!
# Structural Matrix Sets, Spectral Constraint Metrics, and Applications

This module formalizes the two structural convex matrix set families, the seven spectral
constraint metrics, and the four matrix feasibility applications from Shravan Mohan,
*"On feasibility problems with spectral constraints"* (`arXiv:2607.09254`), inside
`namespace Papers.arxiv_2607_09254` under standard Lean axioms:

1. **Structural convex matrix set families (Subsection 5.1 & Appendix A.2)**:
   - `affineBoxMatrixSet` and `stdAffineBoxMatrixSet` (`{X | A_lin * X = B_lin ∧ ∀ i j,
     -β ≤ X i j ∧ X i j ≤ β}`), together with the general linear-measurement set
     `linearBoxMatrixSet` (`{X | 𝒜 X = b ∧ ∀ i j, |X i j| ≤ β}`), with closedness, convexity,
     and nonemptiness results.
   - `frobeniusEllipsoidMatrixSet` (`{X | ∑ i, ∑ j, (w i j) ^ 2 * (X i j - X_c i j) ^ 2 ≤
     rad ^ 2}`), with closedness, convexity, and center membership.
2. **Seven spectral constraint metrics `φ(A)` (Subsection 5.2)**:
   - `condNumMetric`, `spreadMetric`, `boxViolationMetric`, `weightedCapMetric`,
     `polyhedralMetric`, `lipschitzSpectrumMetric`, and `simplexMetric`, together with their
     nonnegativity, threshold equivalence (`_le_iff` / `_eq_zero_iff`), and early-stopping
     characterizations.
3. **Four spectral feasibility applications (Appendix A)**:
   - **Preconditioning**: `preconditioningFeasible` and its intersection characterization
     `preconditioningFeasible_iff_mem_inter`.
   - **Weighted nuclear-norm low-rank recovery**: `wnnmFeasible` (for a general linear
     measurement operator `𝒜`) and `wnnmFeasible_iff_mem_inter`.
   - **Gain shaping and contraction stability**: `gainShapingFeasible`,
     `gainShapingFeasible_iff_mem_inter`, `opNorm_toEuclideanLin_eq_sigmaVec_zero`,
     `gain_band_submultiplicative_bound`, and `gain_band_tendsto_zero_of_lt_one`.
   - **Spectrum shaping and whitening**: `whitening_equal_singularValues_iff`,
     `whitening_of_lipschitzSpectrumMetric_eq_zero`, and `whitening_scaled_orthogonal_of_equal_pos`.

## Main declarations

* `affineBoxMatrixSet`, `stdAffineBoxMatrixSet`, `isClosed_affineBoxMatrixSet`,
  `convex_affineBoxMatrixSet`, `affineBoxMatrixSet_nonempty_of_zero`, `linearBoxMatrixSet`,
  `isClosed_linearBoxMatrixSet`, `convex_linearBoxMatrixSet`, `linearBoxMatrixSet_nonempty_of_zero`.
* `frobeniusEllipsoidMatrixSet`, `isClosed_frobeniusEllipsoidMatrixSet`,
  `convex_frobeniusEllipsoidMatrixSet`, `center_mem_frobeniusEllipsoidMatrixSet`.
* `condNumMetric`, `condNumMetric_le_iff`, `spreadMetric`, `spreadMetric_le_iff`,
  `boxViolationMetric`, `boxViolationMetric_eq_zero_iff`, `weightedCapMetric`,
  `polyhedralMetric`, `polyhedralMetric_le_iff`, `lipschitzSpectrumMetric`,
  `lipschitzSpectrumMetric_le_iff`, `simplexMetric`, `simplexEarlyStopCond_simplexMetric_iff`.
* `preconditioningFeasible`, `preconditioningFeasible_iff_mem_inter`, `wnnmFeasible`,
  `wnnmFeasible_iff_mem_inter`, `gainShapingFeasible`, `gainShapingFeasible_iff_mem_inter`,
  `opNorm_toEuclideanLin_eq_sigmaVec_zero`, `gain_band_submultiplicative_bound`,
  `gain_band_tendsto_zero_of_lt_one`, `whitening_equal_singularValues_iff`,
  `whitening_of_lipschitzSpectrumMetric_eq_zero`, `whitening_scaled_orthogonal_of_equal_pos`.

## Source correspondence

Anchored to `paper.tex`:

* Subsection 5.1: `affineBoxMatrixSet`, `stdAffineBoxMatrixSet`,
  `isClosed_affineBoxMatrixSet`, `convex_affineBoxMatrixSet`, `frobeniusEllipsoidMatrixSet`,
  `isClosed_frobeniusEllipsoidMatrixSet`, `convex_frobeniusEllipsoidMatrixSet`,
  `center_mem_frobeniusEllipsoidMatrixSet`.
* Subsection 5.2: `condNumMetric`, `spreadMetric`, `boxViolationMetric`, `weightedCapMetric`,
  `polyhedralMetric`, `lipschitzSpectrumMetric`, `simplexMetric`,
  `simplexEarlyStopCond_simplexMetric_iff`.
* Appendix A: `linearBoxMatrixSet`, `preconditioningFeasible`,
  `preconditioningFeasible_iff_mem_inter`, `wnnmFeasible`, `wnnmFeasible_iff_mem_inter`,
  `gainShapingFeasible`, `gainShapingFeasible_iff_mem_inter`,
  `opNorm_toEuclideanLin_eq_sigmaVec_zero`, `gain_band_submultiplicative_bound`,
  `gain_band_tendsto_zero_of_lt_one`, `whitening_equal_singularValues_iff`,
  `whitening_scaled_orthogonal_of_equal_pos`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2607_09254

/-! ### 1. Structural Convex Matrix Set Families (Subsection 5.1) -/

section StructuralMatrixSets

/-- The affine-plus-box structural matrix constraint set
`{X : Matrix (Fin m) (Fin n) ℝ | A_lin * X = B_lin ∧ ∀ i j, -β ≤ X i j ∧ X i j ≤ β}`. -/
@[nolint defsWithUnderscore]
def affineBoxMatrixSet {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) (β : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | A_lin * X = B_lin ∧ ∀ i j, -β ≤ X i j ∧ X i j ≤ β}

/-- Definitional expansion of `affineBoxMatrixSet`. -/
theorem affineBoxMatrixSet_def {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) (β : ℝ) :
    affineBoxMatrixSet A_lin B_lin β =
      {X : Matrix (Fin m) (Fin n) ℝ | A_lin * X = B_lin ∧ ∀ i j, -β ≤ X i j ∧ X i j ≤ β} := by
  rfl

/-- Membership characterization for `affineBoxMatrixSet`. -/
@[simp, grind =]
theorem mem_affineBoxMatrixSet_iff {p m n : ℕ} {A_lin : Matrix (Fin p) (Fin m) ℝ}
    {B_lin : Matrix (Fin p) (Fin n) ℝ} {β : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ affineBoxMatrixSet A_lin B_lin β ↔
      A_lin * X = B_lin ∧ ∀ i j, -β ≤ X i j ∧ X i j ≤ β :=
  Iff.rfl

/-- The standard unit-box affine structural set (`β = 1`):
`{X : Matrix (Fin m) (Fin n) ℝ | A_lin * X = B_lin ∧ ∀ i j, -1 ≤ X i j ∧ X i j ≤ 1}`. -/
@[nolint defsWithUnderscore]
def stdAffineBoxMatrixSet {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  affineBoxMatrixSet A_lin B_lin 1

/-- Definitional expansion of `stdAffineBoxMatrixSet`. -/
theorem stdAffineBoxMatrixSet_def {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) :
    stdAffineBoxMatrixSet A_lin B_lin = affineBoxMatrixSet A_lin B_lin 1 := by
  rfl

/-- Membership characterization for `stdAffineBoxMatrixSet`. -/
@[simp, grind =]
theorem mem_stdAffineBoxMatrixSet_iff {p m n : ℕ} {A_lin : Matrix (Fin p) (Fin m) ℝ}
    {B_lin : Matrix (Fin p) (Fin n) ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ stdAffineBoxMatrixSet A_lin B_lin ↔
      A_lin * X = B_lin ∧ ∀ i j, -1 ≤ X i j ∧ X i j ≤ 1 :=
  Iff.rfl

/-- `affineBoxMatrixSet A_lin B_lin β` is closed in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isClosed_affineBoxMatrixSet {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) (β : ℝ) :
    IsClosed (affineBoxMatrixSet A_lin B_lin β) := by
  have hset : affineBoxMatrixSet A_lin B_lin β =
      {X : Matrix (Fin m) (Fin n) ℝ | A_lin * X = B_lin} ∩
        ⋂ i : Fin m, ⋂ j : Fin n,
          {X : Matrix (Fin m) (Fin n) ℝ | -β ≤ X i j} ∩
            {X : Matrix (Fin m) (Fin n) ℝ | X i j ≤ β} := by
    ext X
    simp only [mem_affineBoxMatrixSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  refine IsClosed.inter (isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
  exact IsClosed.inter (isClosed_Ici.preimage (continuous_apply_apply i j))
    (isClosed_Iic.preimage (continuous_apply_apply i j))

/-- `stdAffineBoxMatrixSet A_lin B_lin` is closed. -/
theorem isClosed_stdAffineBoxMatrixSet {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) :
    IsClosed (stdAffineBoxMatrixSet A_lin B_lin) :=
  isClosed_affineBoxMatrixSet A_lin B_lin 1

/-- `affineBoxMatrixSet A_lin B_lin β` is convex. -/
theorem convex_affineBoxMatrixSet {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) (β : ℝ) :
    Convex ℝ (affineBoxMatrixSet A_lin B_lin β) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_affineBoxMatrixSet_iff] at hX hY ⊢
  refine ⟨?_, fun i j ↦ ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hX.1, hY.1, ← add_smul, hab, one_smul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : a * (-β) ≤ a * X i j := mul_le_mul_of_nonneg_left (hX.2 i j).1 ha
    have h2 : b * (-β) ≤ b * Y i j := mul_le_mul_of_nonneg_left (hY.2 i j).1 hb
    calc -β = (a + b) * (-β) := by rw [hab, one_mul]
      _ = a * (-β) + b * (-β) := add_mul a b (-β)
      _ ≤ a * X i j + b * Y i j := add_le_add h1 h2
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : a * X i j ≤ a * β := mul_le_mul_of_nonneg_left (hX.2 i j).2 ha
    have h2 : b * Y i j ≤ b * β := mul_le_mul_of_nonneg_left (hY.2 i j).2 hb
    calc a * X i j + b * Y i j ≤ a * β + b * β := add_le_add h1 h2
      _ = (a + b) * β := (add_mul a b β).symm
      _ = β := by rw [hab, one_mul]

/-- `stdAffineBoxMatrixSet A_lin B_lin` is convex. -/
theorem convex_stdAffineBoxMatrixSet {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    (B_lin : Matrix (Fin p) (Fin n) ℝ) :
    Convex ℝ (stdAffineBoxMatrixSet A_lin B_lin) :=
  convex_affineBoxMatrixSet A_lin B_lin 1

/-- When `B_lin = 0` and `0 ≤ β`, the zero matrix belongs to `affineBoxMatrixSet A_lin 0 β`,
so the set is nonempty. -/
theorem affineBoxMatrixSet_nonempty_of_zero {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (affineBoxMatrixSet (n := n) A_lin 0 β).Nonempty := by
  refine ⟨0, ?_, fun _ _ ↦ ⟨neg_nonpos.mpr hβ, hβ⟩⟩
  simp

/-- When `B_lin = 0`, `stdAffineBoxMatrixSet A_lin 0` is nonempty. -/
theorem stdAffineBoxMatrixSet_nonempty_of_zero {p m n : ℕ} (A_lin : Matrix (Fin p) (Fin m) ℝ) :
    (stdAffineBoxMatrixSet (n := n) A_lin 0).Nonempty :=
  affineBoxMatrixSet_nonempty_of_zero A_lin zero_le_one

/-- The general linear-measurement-plus-box structural matrix constraint set
`{X : Matrix (Fin m) (Fin n) ℝ | 𝒜 X = b ∧ ∀ i j, |X i j| ≤ β}` (Appendix A.2). -/
@[nolint defsWithUnderscore]
def linearBoxMatrixSet {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | 𝒜 X = b ∧ ∀ i j, |X i j| ≤ β}

/-- Definitional expansion of `linearBoxMatrixSet`. -/
theorem linearBoxMatrixSet_def {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ) :
    linearBoxMatrixSet 𝒜 b β =
      {X : Matrix (Fin m) (Fin n) ℝ | 𝒜 X = b ∧ ∀ i j, |X i j| ≤ β} := by
  rfl

/-- Membership characterization for `linearBoxMatrixSet`. -/
@[grind =]
theorem mem_linearBoxMatrixSet_iff {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V} {b : V} {β : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ linearBoxMatrixSet 𝒜 b β ↔ 𝒜 X = b ∧ ∀ i j, |X i j| ≤ β :=
  Iff.rfl

/-- `affineBoxMatrixSet A_lin B_lin β` is the specialization of `linearBoxMatrixSet` to the
left-multiplication operator `X ↦ A_lin * X`. -/
theorem affineBoxMatrixSet_eq_linearBoxMatrixSet {p m n : ℕ}
    (A_lin : Matrix (Fin p) (Fin m) ℝ) (B_lin : Matrix (Fin p) (Fin n) ℝ) (β : ℝ) :
    affineBoxMatrixSet A_lin B_lin β =
      linearBoxMatrixSet
        { toFun := (A_lin * ·)
          map_add' := Matrix.mul_add A_lin
          map_smul' := fun c X ↦ Matrix.mul_smul A_lin c X } B_lin β := by
  ext X
  simp [mem_linearBoxMatrixSet_iff, abs_le]

/-- `linearBoxMatrixSet 𝒜 b β` is closed in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isClosed_linearBoxMatrixSet {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ) :
    IsClosed (linearBoxMatrixSet 𝒜 b β) := by
  have hset : linearBoxMatrixSet 𝒜 b β =
      {X : Matrix (Fin m) (Fin n) ℝ | 𝒜 X = b} ∩
        ⋂ i : Fin m, ⋂ j : Fin n,
          {X : Matrix (Fin m) (Fin n) ℝ | -β ≤ X i j} ∩
            {X : Matrix (Fin m) (Fin n) ℝ | X i j ≤ β} := by
    ext X
    simp only [mem_linearBoxMatrixSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      abs_le]
  rw [hset]
  refine IsClosed.inter
    (isClosed_eq (LinearMap.continuous_of_finiteDimensional 𝒜) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
  exact IsClosed.inter (isClosed_Ici.preimage (continuous_apply_apply i j))
    (isClosed_Iic.preimage (continuous_apply_apply i j))

/-- `linearBoxMatrixSet 𝒜 b β` is convex. -/
theorem convex_linearBoxMatrixSet {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ) :
    Convex ℝ (linearBoxMatrixSet 𝒜 b β) := by
  intro X hX Y hY a c ha hc hac
  rw [mem_linearBoxMatrixSet_iff] at hX hY ⊢
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [map_add, map_smul, map_smul, hX.1, hY.1, ← add_smul, hac, one_smul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc |a * X i j + c * Y i j|
        ≤ |a * X i j| + |c * Y i j| := abs_add_le _ _
      _ = a * |X i j| + c * |Y i j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
      _ ≤ a * β + c * β :=
            add_le_add (mul_le_mul_of_nonneg_left (hX.2 i j) ha)
              (mul_le_mul_of_nonneg_left (hY.2 i j) hc)
      _ = (a + c) * β := (add_mul a c β).symm
      _ = β := by rw [hac, one_mul]

/-- When `b = 0` and `0 ≤ β`, the zero matrix belongs to `linearBoxMatrixSet 𝒜 0 β`,
so the set is nonempty. -/
theorem linearBoxMatrixSet_nonempty_of_zero {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) {β : ℝ} (hβ : 0 ≤ β) :
    (linearBoxMatrixSet 𝒜 0 β).Nonempty :=
  ⟨0, map_zero 𝒜, fun _ _ ↦ by simpa using hβ⟩

/-- The anisotropic Frobenius ellipsoid matrix constraint set
`{X : Matrix (Fin m) (Fin n) ℝ | ∑ i, ∑ j, (w i j) ^ 2 * (X i j - X_c i j) ^ 2 ≤ rad ^ 2}`. -/
@[nolint defsWithUnderscore]
def frobeniusEllipsoidMatrixSet {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
    (X_c : Matrix (Fin m) (Fin n) ℝ) (rad : ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X | ∑ i, ∑ j, (w i j) ^ 2 * (X i j - X_c i j) ^ 2 ≤ rad ^ 2}

/-- Definitional expansion of `frobeniusEllipsoidMatrixSet`. -/
theorem frobeniusEllipsoidMatrixSet_def {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
    (X_c : Matrix (Fin m) (Fin n) ℝ) (rad : ℝ) :
    frobeniusEllipsoidMatrixSet w X_c rad =
      {X : Matrix (Fin m) (Fin n) ℝ |
        ∑ i, ∑ j, (w i j) ^ 2 * (X i j - X_c i j) ^ 2 ≤ rad ^ 2} := by
  rfl

/-- Membership characterization for `frobeniusEllipsoidMatrixSet`. -/
@[simp, grind =]
theorem mem_frobeniusEllipsoidMatrixSet_iff {m n : ℕ} {w : Matrix (Fin m) (Fin n) ℝ}
    {X_c : Matrix (Fin m) (Fin n) ℝ} {rad : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ frobeniusEllipsoidMatrixSet w X_c rad ↔
      ∑ i, ∑ j, (w i j) ^ 2 * (X i j - X_c i j) ^ 2 ≤ rad ^ 2 :=
  Iff.rfl

/-- `frobeniusEllipsoidMatrixSet w X_c rad` is closed in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isClosed_frobeniusEllipsoidMatrixSet {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
    (X_c : Matrix (Fin m) (Fin n) ℝ) (rad : ℝ) :
    IsClosed (frobeniusEllipsoidMatrixSet w X_c rad) := by
  refine isClosed_le ?_ continuous_const
  have hrow : ∀ i : Fin m,
      Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦
        ∑ j : Fin n, (w i j) ^ 2 * (X i j - X_c i j) ^ 2 := by
    intro i
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun j s _ ih ↦ ?_
    simp only [Finset.sum_insert ‹j ∉ s›]
    exact (continuous_const.mul
      (((continuous_apply_apply i j).sub continuous_const).pow 2)).add ih
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s _ ih ↦ ?_
  simp only [Finset.sum_insert ‹i ∉ s›]
  exact (hrow i).add ih

/-- `frobeniusEllipsoidMatrixSet w X_c rad` is convex. -/
theorem convex_frobeniusEllipsoidMatrixSet {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
    (X_c : Matrix (Fin m) (Fin n) ℝ) (rad : ℝ) :
    Convex ℝ (frobeniusEllipsoidMatrixSet w X_c rad) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_frobeniusEllipsoidMatrixSet_iff] at hX hY ⊢
  have hterm : ∀ i j,
      (w i j) ^ 2 * ((a • X + b • Y) i j - X_c i j) ^ 2 ≤
        a * ((w i j) ^ 2 * (X i j - X_c i j) ^ 2) +
          b * ((w i j) ^ 2 * (Y i j - X_c i j) ^ 2) := by
    intro i j
    have hlin : (a • X + b • Y) i j - X_c i j =
        a * (X i j - X_c i j) + b * (Y i j - X_c i j) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc a * X i j + b * Y i j - X_c i j
          = a * X i j + b * Y i j - (a + b) * X_c i j := by rw [hab, one_mul]
        _ = a * (X i j - X_c i j) + b * (Y i j - X_c i j) := by ring
    have hsq : (a * (X i j - X_c i j) + b * (Y i j - X_c i j)) ^ 2 ≤
        a * (X i j - X_c i j) ^ 2 + b * (Y i j - X_c i j) ^ 2 := by
      nlinarith [sq_nonneg ((X i j - X_c i j) - (Y i j - X_c i j)), mul_nonneg ha hb]
    rw [hlin]
    have hw : 0 ≤ (w i j) ^ 2 := sq_nonneg (w i j)
    nlinarith
  calc ∑ i, ∑ j, (w i j) ^ 2 * ((a • X + b • Y) i j - X_c i j) ^ 2
      ≤ ∑ i, ∑ j, (a * ((w i j) ^ 2 * (X i j - X_c i j) ^ 2) +
          b * ((w i j) ^ 2 * (Y i j - X_c i j) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = a * (∑ i, ∑ j, (w i j) ^ 2 * (X i j - X_c i j) ^ 2) +
          b * (∑ i, ∑ j, (w i j) ^ 2 * (Y i j - X_c i j) ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * rad ^ 2 + b * rad ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)
    _ = rad ^ 2 := by rw [← add_mul, hab, one_mul]

/-- The center matrix `X_c` belongs to `frobeniusEllipsoidMatrixSet w X_c rad`. -/
theorem center_mem_frobeniusEllipsoidMatrixSet {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
    (X_c : Matrix (Fin m) (Fin n) ℝ) (rad : ℝ) :
    X_c ∈ frobeniusEllipsoidMatrixSet w X_c rad := by
  rw [mem_frobeniusEllipsoidMatrixSet_iff]
  simp [sq_nonneg rad]

/-- `frobeniusEllipsoidMatrixSet w X_c rad` is nonempty. -/
theorem frobeniusEllipsoidMatrixSet_nonempty {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
    (X_c : Matrix (Fin m) (Fin n) ℝ) (rad : ℝ) :
    (frobeniusEllipsoidMatrixSet w X_c rad).Nonempty :=
  ⟨X_c, center_mem_frobeniusEllipsoidMatrixSet w X_c rad⟩

end StructuralMatrixSets

/-! ### 2. Seven Spectral Constraint Metrics (Subsection 5.2) -/

section ConstraintMetrics

/-- Condition-number early-stopping metric `φ(A) = σ₀(A) / σ_{r-1}(A)` (zero when `min m n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def condNumMetric {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h0 : 0 < min m n then
    sigmaVec A ⟨0, h0⟩ / sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩
  else 0

/-- Definitional expansion of `condNumMetric`. -/
theorem condNumMetric_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    condNumMetric A =
      if h0 : 0 < min m n then
        sigmaVec A ⟨0, h0⟩ / sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩
      else 0 := by
  rfl

/-- Evaluation of `condNumMetric` when `0 < min m n`. -/
theorem condNumMetric_of_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h0 : 0 < min m n) :
    condNumMetric A =
      sigmaVec A ⟨0, h0⟩ / sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
  dite_eq_left_of_eq_true (eq_true h0)

/-- `condNumMetric A` is nonnegative. -/
theorem condNumMetric_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ condNumMetric A := by
  unfold condNumMetric
  split_ifs with h0
  · exact div_nonneg ((sigmaVec_mem_orderedNonnegCone A).1 _)
      ((sigmaVec_mem_orderedNonnegCone A).1 _)
  · exact le_rfl

/-- When `0 < min m n` and the smallest singular value is strictly positive,
`condNumMetric A ≤ κ` is equivalent to `σ₀(A) ≤ κ * σ_{r-1}(A)`. -/
theorem condNumMetric_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h0 : 0 < min m n)
    (hsig : 0 < sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩) (κ : ℝ) :
    condNumMetric A ≤ κ ↔
      sigmaVec A ⟨0, h0⟩ ≤ κ * sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ := by
  rw [condNumMetric_of_pos A h0, div_le_iff₀ hsig]

/-- Spectral spread metric `φ(A) = σ₀(A) - σ_{r-1}(A)` (zero when `min m n = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def spreadMetric {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h0 : 0 < min m n then
    sigmaVec A ⟨0, h0⟩ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩
  else 0

/-- Definitional expansion of `spreadMetric`. -/
theorem spreadMetric_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    spreadMetric A =
      if h0 : 0 < min m n then
        sigmaVec A ⟨0, h0⟩ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩
      else 0 := by
  rfl

/-- Evaluation of `spreadMetric` when `0 < min m n`. -/
theorem spreadMetric_of_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h0 : 0 < min m n) :
    spreadMetric A =
      sigmaVec A ⟨0, h0⟩ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
  dite_eq_left_of_eq_true (eq_true h0)

/-- `spreadMetric A` is nonnegative. -/
theorem spreadMetric_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ spreadMetric A := by
  unfold spreadMetric
  split_ifs with h0
  · exact sub_nonneg.mpr ((sigmaVec_mem_orderedNonnegCone A).2 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  · exact le_rfl

/-- Endpoint characterization of `spreadMetric A ≤ δ` when `0 < min m n`. -/
theorem spreadMetric_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (h0 : 0 < min m n) (δ : ℝ) :
    spreadMetric A ≤ δ ↔
      sigmaVec A ⟨0, h0⟩ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ δ := by
  rw [spreadMetric_of_pos A h0]

/-- Pairwise spread characterization for `0 ≤ δ`: `spreadMetric A ≤ δ` if and only if
`σ_i(A) - σ_j(A) ≤ δ` for all `i ≤ j`. -/
theorem spreadMetric_le_iff_forall {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    spreadMetric A ≤ δ ↔ ∀ i j : Fin (min m n), i ≤ j → sigmaVec A i - sigmaVec A j ≤ δ := by
  constructor
  · intro h i j _
    have h0 : 0 < min m n := Nat.pos_of_ne_zero (Fin.pos i).ne'
    have hanti := (sigmaVec_mem_orderedNonnegCone A).2
    have hi : sigmaVec A i ≤ sigmaVec A ⟨0, h0⟩ := hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hj : sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ sigmaVec A j :=
      hanti (Nat.le_pred_of_lt j.2)
    rw [spreadMetric_of_pos A h0] at h
    linarith
  · intro h
    unfold spreadMetric
    split_ifs with h0
    · exact h ⟨0, h0⟩ ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    · exact hδ

/-- Two-sided spectral box violation metric `φ(A) = max (σ₀(A) - u) (max (ℓ - σ_{r-1}(A)) 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def boxViolationMetric {m n : ℕ} (ℓ u : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h0 : 0 < min m n then
    max (sigmaVec A ⟨0, h0⟩ - u)
      (max (ℓ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩) 0)
  else 0

/-- Definitional expansion of `boxViolationMetric`. -/
theorem boxViolationMetric_def {m n : ℕ} (ℓ u : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    boxViolationMetric ℓ u A =
      if h0 : 0 < min m n then
        max (sigmaVec A ⟨0, h0⟩ - u)
          (max (ℓ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩) 0)
      else 0 := by
  rfl

/-- Evaluation of `boxViolationMetric` when `0 < min m n`. -/
theorem boxViolationMetric_of_pos {m n : ℕ} (ℓ u : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (h0 : 0 < min m n) :
    boxViolationMetric ℓ u A =
      max (sigmaVec A ⟨0, h0⟩ - u)
        (max (ℓ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩) 0) :=
  dite_eq_left_of_eq_true (eq_true h0)

/-- `boxViolationMetric ℓ u A` is nonnegative. -/
theorem boxViolationMetric_nonneg {m n : ℕ} (ℓ u : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ boxViolationMetric ℓ u A := by
  unfold boxViolationMetric
  split_ifs with h0
  · exact le_max_of_le_right (le_max_right _ _)
  · exact le_rfl

/-- `boxViolationMetric ℓ u A = 0` holds if and only if every singular value of `A` lies in
`[ℓ, u]`. -/
theorem boxViolationMetric_eq_zero_iff {m n : ℕ} (ℓ u : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    boxViolationMetric ℓ u A = 0 ↔ ∀ i : Fin (min m n), ℓ ≤ sigmaVec A i ∧ sigmaVec A i ≤ u := by
  unfold boxViolationMetric
  split_ifs with h0
  · have hnonneg : 0 ≤ max (sigmaVec A ⟨0, h0⟩ - u)
        (max (ℓ - sigmaVec A ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩) 0) :=
      le_max_of_le_right (le_max_right _ _)
    rw [le_antisymm_iff, and_iff_left hnonneg, max_le_iff, max_le_iff, and_iff_left le_rfl,
      sub_nonpos, sub_nonpos]
    constructor
    · intro ⟨hu, hℓ⟩ i
      have hanti := (sigmaVec_mem_orderedNonnegCone A).2
      exact ⟨le_trans hℓ (hanti (Nat.le_pred_of_lt i.2)),
        le_trans (hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))) hu⟩
    · intro hall
      exact ⟨(hall ⟨0, h0⟩).2, (hall ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩).1⟩
  · constructor
    · intro _ i
      exact absurd (Nat.pos_of_ne_zero (Fin.pos i).ne') h0
    · intro _
      rfl

/-- Weighted singular-value cap metric `φ(A) = ∑ i, w i * σ_i(A)`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedCapMetric {m n : ℕ} (w : Fin (min m n) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, w i * sigmaVec A i

/-- Definitional expansion of `weightedCapMetric`. -/
theorem weightedCapMetric_def {m n : ℕ} (w : Fin (min m n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedCapMetric w A = ∑ i, w i * sigmaVec A i := by
  rfl

/-- Evaluation of `weightedCapMetric`. -/
@[simp, grind =]
theorem weightedCapMetric_apply {m n : ℕ} (w : Fin (min m n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    weightedCapMetric w A = ∑ i, w i * sigmaVec A i := by
  rfl

/-- Polyhedral normalized-row metric `φ(A) = max_j (L *ᵥ σ(A))_j / b₀_j` (zero when `p = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def polyhedralMetric {p m n : ℕ} (L : Matrix (Fin p) (Fin (min m n)) ℝ)
    (b₀ : Fin p → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if hp : 0 < p then
    Finset.sup' Finset.univ ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j ↦
      (L *ᵥ (sigmaVec A).ofLp) j / b₀ j
  else 0

/-- Definitional expansion of `polyhedralMetric`. -/
theorem polyhedralMetric_def {p m n : ℕ} (L : Matrix (Fin p) (Fin (min m n)) ℝ)
    (b₀ : Fin p → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    polyhedralMetric L b₀ A =
      if hp : 0 < p then
        Finset.sup' Finset.univ ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j ↦
          (L *ᵥ (sigmaVec A).ofLp) j / b₀ j
      else 0 := by
  rfl

/-- Evaluation of `polyhedralMetric` when `0 < p`. -/
theorem polyhedralMetric_of_pos {p m n : ℕ} (L : Matrix (Fin p) (Fin (min m n)) ℝ)
    (b₀ : Fin p → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (hp : 0 < p) :
    polyhedralMetric L b₀ A =
      Finset.sup' Finset.univ ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j ↦
        (L *ᵥ (sigmaVec A).ofLp) j / b₀ j :=
  dite_eq_left_of_eq_true (eq_true hp)

/-- When `0 < p` and every baseline entry `b₀ j` is strictly positive,
`polyhedralMetric L b₀ A ≤ τ` holds if and only if `(L *ᵥ σ(A)) j ≤ τ * b₀ j` for all `j`. -/
theorem polyhedralMetric_le_iff {p m n : ℕ} (L : Matrix (Fin p) (Fin (min m n)) ℝ)
    (b₀ : Fin p → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (hp : 0 < p) (hb : ∀ j, 0 < b₀ j) (τ : ℝ) :
    polyhedralMetric L b₀ A ≤ τ ↔ ∀ j : Fin p, (L *ᵥ (sigmaVec A).ofLp) j ≤ τ * b₀ j := by
  rw [polyhedralMetric_of_pos L b₀ A hp]
  refine ⟨fun h j ↦ (div_le_iff₀ (hb j)).mp
      (le_trans (Finset.le_sup' (fun j ↦ (L *ᵥ (sigmaVec A).ofLp) j / b₀ j)
        (Finset.mem_univ j)) h),
    fun h ↦ Finset.sup'_le _ _ fun j _ ↦ (div_le_iff₀ (hb j)).mpr (h j)⟩

/-- Lipschitz spectrum metric `φ(A) = max_i (σ_i(A) - σ_{i+1}(A))` (zero when `min m n ≤ 1`). -/
@[nolint defsWithUnderscore]
noncomputable def lipschitzSpectrumMetric {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h1 : 1 < min m n then
    Finset.sup' Finset.univ ⟨⟨0, Nat.sub_pos_of_lt h1⟩, Finset.mem_univ _⟩
      fun i : Fin (min m n - 1) ↦
        sigmaVec A ⟨i.1, Nat.lt_of_lt_pred i.2⟩ -
          sigmaVec A ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  else 0

/-- Definitional expansion of `lipschitzSpectrumMetric`. -/
theorem lipschitzSpectrumMetric_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    lipschitzSpectrumMetric A =
      if h1 : 1 < min m n then
        Finset.sup' Finset.univ ⟨⟨0, Nat.sub_pos_of_lt h1⟩, Finset.mem_univ _⟩
          fun i : Fin (min m n - 1) ↦
            sigmaVec A ⟨i.1, Nat.lt_of_lt_pred i.2⟩ -
              sigmaVec A ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
      else 0 := by
  rfl

/-- `lipschitzSpectrumMetric A` is nonnegative. -/
theorem lipschitzSpectrumMetric_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ lipschitzSpectrumMetric A := by
  unfold lipschitzSpectrumMetric
  split_ifs with h1
  · let i₀ : Fin (min m n - 1) := ⟨0, Nat.sub_pos_of_lt h1⟩
    have hstep : 0 ≤ sigmaVec A ⟨i₀.1, Nat.lt_of_lt_pred i₀.2⟩ -
        sigmaVec A ⟨i₀.1 + 1, Nat.add_lt_of_lt_sub i₀.2⟩ :=
      sub_nonneg.mpr ((sigmaVec_mem_orderedNonnegCone A).2 (Nat.le_succ 0))
    exact le_trans hstep (Finset.le_sup' (fun i : Fin (min m n - 1) ↦
      sigmaVec A ⟨i.1, Nat.lt_of_lt_pred i.2⟩ -
        sigmaVec A ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (Finset.mem_univ i₀))
  · exact le_rfl

/-- For `0 ≤ δ`, `lipschitzSpectrumMetric A ≤ δ` holds if and only if every adjacent singular-value
gap `σ_i(A) - σ_{i+1}(A)` is at most `δ`. -/
theorem lipschitzSpectrumMetric_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    lipschitzSpectrumMetric A ≤ δ ↔
      ∀ i : Fin (min m n - 1),
        sigmaVec A ⟨i.1, Nat.lt_of_lt_pred i.2⟩ -
          sigmaVec A ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ ≤ δ := by
  unfold lipschitzSpectrumMetric
  split_ifs with h1
  · refine ⟨fun h i ↦ le_trans (Finset.le_sup' (fun i : Fin (min m n - 1) ↦
        sigmaVec A ⟨i.1, Nat.lt_of_lt_pred i.2⟩ -
          sigmaVec A ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (Finset.mem_univ i)) h,
      fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩
  · constructor
    · intro _ i
      exact absurd i.2 (by omega)
    · intro _
      exact hδ

/-- Spectral simplex metric `φ(A) = ∑ i, σ_i(A)` (nuclear norm). -/
@[nolint defsWithUnderscore]
noncomputable def simplexMetric {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, sigmaVec A i

/-- Definitional expansion of `simplexMetric`. -/
theorem simplexMetric_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    simplexMetric A = ∑ i, sigmaVec A i := by
  rfl

/-- Evaluation of `simplexMetric`. -/
@[simp, grind =]
theorem simplexMetric_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    simplexMetric A = ∑ i, sigmaVec A i := by
  rfl

/-- `simplexMetric A` is nonnegative. -/
theorem simplexMetric_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ simplexMetric A :=
  Finset.sum_nonneg fun i _ ↦ (sigmaVec_mem_orderedNonnegCone A).1 i

/-- Equivalence between `simplexEarlyStopCond simplexMetric z tol A` and
`|∑ i, σ_i(A) - z| ≤ tol * z`. -/
theorem simplexEarlyStopCond_simplexMetric_iff {m n : ℕ} {z tol : ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    simplexEarlyStopCond simplexMetric z tol A ↔ |(∑ i, sigmaVec A i) - z| ≤ tol * z := by
  rw [simplexEarlyStopCond_iff, simplexMetric_apply]

end ConstraintMetrics

/-! ### 3. The Four Applications (Appendix A) -/

section Applications

/-- Feasibility predicate for preconditioning to a target condition number `κ_max`
(Appendix A.1): `X ∈ K_struct` and `σ₀(X) ≤ κ_max * σ_{r-1}(X)`. -/
@[nolint defsWithUnderscore]
def preconditioningFeasible {m n : ℕ} (K_struct : Set (Matrix (Fin m) (Fin n) ℝ))
    (κ_max : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ K_struct ∧ ∀ (h0 : 0 < min m n),
    sigmaVec X ⟨0, h0⟩ ≤ κ_max * sigmaVec X ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩

/-- Definitional expansion of `preconditioningFeasible`. -/
theorem preconditioningFeasible_def {m n : ℕ} (K_struct : Set (Matrix (Fin m) (Fin n) ℝ))
    (κ_max : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    preconditioningFeasible K_struct κ_max X =
      (X ∈ K_struct ∧ ∀ (h0 : 0 < min m n),
        sigmaVec X ⟨0, h0⟩ ≤ κ_max * sigmaVec X ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩) := by
  rfl

/-- Membership characterization for `preconditioningFeasible`. -/
@[grind =]
theorem preconditioningFeasible_iff {m n : ℕ} {K_struct : Set (Matrix (Fin m) (Fin n) ℝ)}
    {κ_max : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    preconditioningFeasible K_struct κ_max X ↔
      X ∈ K_struct ∧ ∀ (h0 : 0 < min m n),
        sigmaVec X ⟨0, h0⟩ ≤ κ_max * sigmaVec X ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
  Iff.rfl

/-- Identification of `preconditioningFeasible` as intersection membership
`X ∈ K_struct ∩ spectralMatrixSet m n (condNumSpectralSet (min m n) κ_max)` (Appendix A.1). -/
theorem preconditioningFeasible_iff_mem_inter {m n : ℕ}
    (K_struct : Set (Matrix (Fin m) (Fin n) ℝ)) (κ_max : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    preconditioningFeasible K_struct κ_max X ↔
      X ∈ K_struct ∩ spectralMatrixSet m n (condNumSpectralSet (min m n) κ_max) := by
  simp only [preconditioningFeasible_iff, Set.mem_inter_iff, mem_spectralMatrixSet_iff,
    mem_condNumSpectralSet_iff]
  exact ⟨fun ⟨hK, hκ⟩ ↦ ⟨hK, sigmaVec_mem_orderedNonnegCone X, hκ⟩,
    fun ⟨hK, _, hκ⟩ ↦ ⟨hK, hκ⟩⟩

/-- Feasibility predicate for weighted nuclear-norm low-rank recovery (Appendix A.2):
`𝒜 X = b`, `|X i j| ≤ β` entrywise, and `∑ i, w i * σ_i(X) ≤ τ`. -/
@[nolint defsWithUnderscore]
def wnnmFeasible {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ)
    (w : Fin (min m n) → ℝ) (τ : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  𝒜 X = b ∧ (∀ i j, |X i j| ≤ β) ∧ ∑ i, w i * sigmaVec X i ≤ τ

/-- Definitional expansion of `wnnmFeasible`. -/
theorem wnnmFeasible_def {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ)
    (w : Fin (min m n) → ℝ) (τ : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    wnnmFeasible 𝒜 b β w τ X =
      (𝒜 X = b ∧ (∀ i j, |X i j| ≤ β) ∧ ∑ i, w i * sigmaVec X i ≤ τ) := by
  rfl

/-- Membership characterization for `wnnmFeasible`. -/
@[grind =]
theorem wnnmFeasible_iff {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V} {b : V} {β : ℝ}
    {w : Fin (min m n) → ℝ} {τ : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    wnnmFeasible 𝒜 b β w τ X ↔
      𝒜 X = b ∧ (∀ i j, |X i j| ≤ β) ∧ ∑ i, w i * sigmaVec X i ≤ τ :=
  Iff.rfl

/-- Identification of `wnnmFeasible` as intersection membership
`X ∈ linearBoxMatrixSet 𝒜 b β ∩ spectralMatrixSet m n (weightedCapSpectralSet w τ)`
(Appendix A.2). -/
theorem wnnmFeasible_iff_mem_inter {m n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒜 : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] V) (b : V) (β : ℝ)
    (w : Fin (min m n) → ℝ) (τ : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    wnnmFeasible 𝒜 b β w τ X ↔
      X ∈ linearBoxMatrixSet 𝒜 b β ∩
        spectralMatrixSet m n (weightedCapSpectralSet w τ) := by
  simp only [wnnmFeasible_iff, Set.mem_inter_iff, mem_linearBoxMatrixSet_iff,
    mem_spectralMatrixSet_iff, mem_weightedCapSpectralSet_iff]
  exact ⟨fun ⟨hA, hbox, hτ⟩ ↦ ⟨⟨hA, hbox⟩, sigmaVec_mem_orderedNonnegCone X, hτ⟩,
    fun ⟨⟨hA, hbox⟩, _, hτ⟩ ↦ ⟨hA, hbox, hτ⟩⟩

/-- Specialization of `wnnmFeasible` to left matrix multiplication `X ↦ A_lin * X`. -/
theorem wnnmFeasible_mulLeft_iff_mem_inter {p m n : ℕ}
    (A_lin : Matrix (Fin p) (Fin m) ℝ) (b : Matrix (Fin p) (Fin n) ℝ) (β : ℝ)
    (w : Fin (min m n) → ℝ) (τ : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    wnnmFeasible
        { toFun := (A_lin * ·)
          map_add' := Matrix.mul_add A_lin
          map_smul' := fun c Y ↦ Matrix.mul_smul A_lin c Y }
        b β w τ X ↔
      X ∈ affineBoxMatrixSet A_lin b β ∩
        spectralMatrixSet m n (weightedCapSpectralSet w τ) := by
  rw [wnnmFeasible_iff_mem_inter, affineBoxMatrixSet_eq_linearBoxMatrixSet]

/-- Feasibility predicate for gain shaping of system matrices (Appendix A.3):
`X ∈ K_patt` and `ℓ ≤ σ_i(X) ≤ u` for all `i`. -/
@[nolint defsWithUnderscore]
def gainShapingFeasible {m n : ℕ} (K_patt : Set (Matrix (Fin m) (Fin n) ℝ))
    (ℓ u : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  X ∈ K_patt ∧ ∀ i : Fin (min m n), ℓ ≤ sigmaVec X i ∧ sigmaVec X i ≤ u

/-- Definitional expansion of `gainShapingFeasible`. -/
theorem gainShapingFeasible_def {m n : ℕ} (K_patt : Set (Matrix (Fin m) (Fin n) ℝ))
    (ℓ u : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    gainShapingFeasible K_patt ℓ u X =
      (X ∈ K_patt ∧ ∀ i : Fin (min m n), ℓ ≤ sigmaVec X i ∧ sigmaVec X i ≤ u) := by
  rfl

/-- Membership characterization for `gainShapingFeasible`. -/
@[grind =]
theorem gainShapingFeasible_iff {m n : ℕ} {K_patt : Set (Matrix (Fin m) (Fin n) ℝ)}
    {ℓ u : ℝ} {X : Matrix (Fin m) (Fin n) ℝ} :
    gainShapingFeasible K_patt ℓ u X ↔
      X ∈ K_patt ∧ ∀ i : Fin (min m n), ℓ ≤ sigmaVec X i ∧ sigmaVec X i ≤ u :=
  Iff.rfl

/-- Identification of `gainShapingFeasible` as intersection membership
`X ∈ K_patt ∩ spectralMatrixSet m n (uniformBoxSpectralSet (min m n) ℓ u)` (Appendix A.3). -/
theorem gainShapingFeasible_iff_mem_inter {m n : ℕ}
    (K_patt : Set (Matrix (Fin m) (Fin n) ℝ)) (ℓ u : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) :
    gainShapingFeasible K_patt ℓ u X ↔
      X ∈ K_patt ∩ spectralMatrixSet m n (uniformBoxSpectralSet (min m n) ℓ u) := by
  simp only [gainShapingFeasible_iff, Set.mem_inter_iff, mem_spectralMatrixSet_iff,
    mem_uniformBoxSpectralSet_iff]
  exact ⟨fun ⟨hK, hband⟩ ↦ ⟨hK, sigmaVec_mem_orderedNonnegCone X, hband⟩,
    fun ⟨hK, _, hband⟩ ↦ ⟨hK, hband⟩⟩

/-- The Euclidean operator norm of `X` equals its leading singular value `σ₀(X)` whenever
`0 < min m n`. -/
theorem opNorm_toEuclideanLin_eq_sigmaVec_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (h0 : 0 < min m n) :
    ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ = sigmaVec X ⟨0, h0⟩ := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD X
  rw [sigmaVec_apply, ← hD.singularValues_eq ⟨0, h0⟩, hD.singularValues_zero_eq_l2_opNorm h0]

/-- If `ℓ ≤ σ_i(X) ≤ u` for all `i` with `0 ≤ u`, then the Euclidean operator norm of `X` is at
most `u`. -/
theorem opNorm_toEuclideanLin_le_of_gain_band {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {ℓ u : ℝ} (hu : 0 ≤ u) (hband : ∀ i : Fin (min m n), ℓ ≤ sigmaVec X i ∧ sigmaVec X i ≤ u) :
    ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ u := by
  by_cases h0 : 0 < min m n
  · rw [opNorm_toEuclideanLin_eq_sigmaVec_zero X h0]
    exact (hband ⟨0, h0⟩).2
  · have hmn : m = 0 ∨ n = 0 := by omega
    have hX0 : X = 0 := by
      ext i j
      rcases hmn with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    subst hX0
    simp [hu]

/-- Submultiplicative power bound under a singular-value gain band (Appendix A.3): if
`ℓ ≤ σ_i(X) ≤ u` for all `i` with `0 ≤ u`, then for every `k : ℕ` and
`x : EuclideanSpace ℝ (Fin n)`, `‖(X ^ k) x‖ ≤ u ^ k * ‖x‖`. -/
theorem gain_band_submultiplicative_bound {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {ℓ u : ℝ} (hu : 0 ≤ u)
    (hband : ∀ i : Fin (min n n), ℓ ≤ sigmaVec X i ∧ sigmaVec X i ≤ u)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖((Matrix.toEuclideanLin X).toContinuousLinearMap ^ k) x‖ ≤ u ^ k * ‖x‖ := by
  have hop : ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ ≤ u :=
    opNorm_toEuclideanLin_le_of_gain_band X hu hband
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul hop ih (norm_nonneg _) hu)

/-- Contraction stability under `u < 1` (Appendix A.3): if `0 ≤ u < 1` and `ℓ ≤ σ_i(X) ≤ u` for
all `i`, then `(X ^ k) x → 0` as `k → ∞` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem gain_band_tendsto_zero_of_lt_one {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {ℓ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hband : ∀ i : Fin (min n n), ℓ ≤ sigmaVec X i ∧ sigmaVec X i ≤ u)
    (x : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k ↦ ((Matrix.toEuclideanLin X).toContinuousLinearMap ^ k) x)
      Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _)
    (fun k ↦ gain_band_submultiplicative_bound X hu0 hband k x) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1).mul_const ‖x‖

/-- Zero-spread characterization of a flat spectrum (Appendix A.4):
`σ₀(X) - σ_{r-1}(X) ≤ 0` holds if and only if all singular values of `X` are equal. -/
theorem whitening_equal_singularValues_iff {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (h0 : 0 < min m n),
      sigmaVec X ⟨0, h0⟩ - sigmaVec X ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ 0) ↔
      (∀ i j : Fin (min m n), sigmaVec X i = sigmaVec X j) := by
  constructor
  · intro h i j
    have h0 : 0 < min m n := Nat.pos_of_ne_zero (Fin.pos i).ne'
    have hanti := (sigmaVec_mem_orderedNonnegCone X).2
    have hspread : sigmaVec X ⟨0, h0⟩ ≤ sigmaVec X ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
      sub_nonpos.mp (h h0)
    have hi_eq : sigmaVec X i = sigmaVec X ⟨0, h0⟩ :=
      le_antisymm (hanti (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (le_trans hspread (hanti (Nat.le_pred_of_lt i.2)))
    have hj_eq : sigmaVec X j = sigmaVec X ⟨0, h0⟩ :=
      le_antisymm (hanti (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (le_trans hspread (hanti (Nat.le_pred_of_lt j.2)))
    exact hi_eq.trans hj_eq.symm
  · intro hall h0
    rw [hall ⟨0, h0⟩ ⟨min m n - 1, Nat.sub_lt h0 zero_lt_one⟩, sub_self]

/-- Zero Lipschitz spectrum metric forces all singular values to be equal (Appendix A.4). -/
theorem whitening_of_lipschitzSpectrumMetric_eq_zero {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (hlip : lipschitzSpectrumMetric X ≤ 0) :
    ∀ i j : Fin (min m n), sigmaVec X i = sigmaVec X j := by
  rw [← whitening_equal_singularValues_iff]
  intro h0
  have hstep := (lipschitzSpectrumMetric_le_iff X le_rfl).mp hlip
  have hchain : ∀ k (hk : k < min m n), sigmaVec X ⟨0, h0⟩ ≤ sigmaVec X ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
        intro hk
        have hk' : k < min m n := Nat.lt_of_succ_lt hk
        have hlt_sub : k < min m n - 1 := Nat.lt_sub_of_add_lt hk
        have hstep_k : sigmaVec X ⟨k, hk'⟩ ≤ sigmaVec X ⟨k + 1, hk⟩ :=
          sub_nonpos.mp (hstep ⟨k, hlt_sub⟩)
        exact le_trans (ih hk') hstep_k
  exact sub_nonpos.mpr (hchain (min m n - 1) (Nat.sub_lt h0 zero_lt_one))

/-- Whitening characterization for square matrices (Appendix A.4): if `X : Matrix (Fin n) (Fin n) ℝ`
has all singular values equal to `c > 0`, then `c⁻¹ • X` is orthogonal and
`Xᵀ * X = (c ^ 2) • 1`. -/
theorem whitening_scaled_orthogonal_of_equal_pos {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hc : 0 < c) (heq : ∀ i : Fin (min n n), sigmaVec X i = c) :
    (c⁻¹ • X) ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      Xᵀ * X = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hU : D.U ∈ Matrix.orthogonalGroup (Fin n) ℝ := hD.1
  have hV : D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hD.2.1
  have hs_eq : ∀ i : Fin (min n n), D.s i = c := fun i ↦ by
    rw [hD.singularValues_eq i, ← sigmaVec_apply, heq i]
  have hsigma : D.sigmaMatrix = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij1 hij2 hij2
    · rw [hs_eq, mul_one]
    · exact absurd (Fin.ext hij1) hij2
    · exact absurd (congrArg Fin.val hij2) hij1
    · rw [mul_zero]
  have hX_eq : X = c • (D.U * D.Vᵀ) := by
    rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, hsigma, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
  have hVt : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have horth : (c⁻¹ • X) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [hX_eq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact mul_mem hU hVt
  refine ⟨horth, ?_⟩
  have hmul : (c⁻¹ • X)ᵀ * (c⁻¹ • X) = (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp horth
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hmul
  calc Xᵀ * X = (c ^ 2) • ((c⁻¹ * c⁻¹) • (Xᵀ * X)) := by
        rw [smul_smul]
        have hcancel : c ^ 2 * (c⁻¹ * c⁻¹) = 1 := by field_simp [hc.ne']
        rw [hcancel, one_smul]
    _ = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hmul]

end Applications

end Papers.arxiv_2607_09254
