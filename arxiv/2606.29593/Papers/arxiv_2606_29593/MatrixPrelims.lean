module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dereziński, Xiaoyu Dong, "How AI
   settled the complexity of the oldest SGD algorithm", arXiv:2606.29593 (v1),
   https://arxiv.org/abs/2606.29593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order

/-!
# Matrix Preliminaries, Loewner Order, and Complex Matrix Calculus

This module formalizes the matrix analysis preliminaries, positive contractions in the Loewner
partial order, the induced operator-to-operator norm on real symmetric matrices, Cauchy's
derivative estimate on circles in the complex plane, complex matrix differentiation rules
(including the ordered multiple-product rule and linear functional rule), and complex
interpolation of positive contractions from `arXiv:2606.29593v1`.

## Main declarations

* `Papers.arxiv_2606_29593.IsPositiveContraction`: Predicate on `B : Matrix n n ℝ` stating that
  `B` is symmetric and satisfies `0 ≤ B ≤ 1` in the Loewner partial order.
* `Papers.arxiv_2606_29593.le_one_iff_eigenvalues_le_one` and
  `Papers.arxiv_2606_29593.norm_le_one_iff_le_one_of_nonneg`: Eigenvalue and spectral norm
  characterizations of the Loewner bound `M ≤ 1`.
* `Papers.arxiv_2606_29593.IsPositiveContraction.norm_le_one`: Every positive contraction has
  spectral operator norm at most `1`.
* `Papers.arxiv_2606_29593.norm_le_one_iff_mul_transpose_le_one`: Characterization
  `‖R‖ ≤ 1 ↔ R * Rᵀ ≤ 1` in the Loewner order.
* `Papers.arxiv_2606_29593.IsPositiveContraction.one_sub_sq_le_one_sub_sq`: For any positive
  contraction `B`, `(1 - B) ^ 2 ≤ 1 - B ^ 2`.
* `Papers.arxiv_2606_29593.neg_norm_smul_one_le_of_isSymm` and
  `Papers.arxiv_2606_29593.le_norm_smul_one_of_isSymm`: Two-sided Loewner bound
  `-‖X‖ • 1 ≤ X ≤ ‖X‖ • 1` for symmetric matrices `X`.
* `Papers.arxiv_2606_29593.norm_le_of_neg_le_of_le`: If `Y` and `M` are symmetric and
  `-M ≤ Y ≤ M`, then `‖Y‖ ≤ ‖M‖`.
* `Papers.arxiv_2606_29593.norm_eq_sSup_rayleigh`: Quadratic-form characterization of the
  spectral operator norm of a real symmetric matrix.
* `Papers.arxiv_2606_29593.opToOpNorm`: Induced operator-to-operator norm
  `sup_{X ∈ S_n, X ≠ 0} ‖Ψ X‖ / ‖X‖` on real symmetric matrices.
* `Papers.arxiv_2606_29593.cauchy_estimate_iteratedDeriv` and
  `Papers.arxiv_2606_29593.cauchy_estimate_deriv`: Cauchy's derivative estimates on circles.
* `Papers.arxiv_2606_29593.hasDerivAt_matrix_mul`,
  `Papers.arxiv_2606_29593.hasDerivAt_prefixProd`, and
  `Papers.arxiv_2606_29593.hasDerivAt_linearMap_comp`: Complex matrix differentiation rules.
* `Papers.arxiv_2606_29593.complexifyMatrix` and
  `Papers.arxiv_2606_29593.norm_complex_interp_le_one`: Complexification of real matrices and
  contraction bound `‖B + z • (1 - B)‖ ≤ 1` for positive contractions `B` and `‖z‖ ≤ 1`.

## Source correspondence

* Section 2 (`ai-case-study.tex`, lines 108–119): Quadratic-form expression for the symmetric
  spectral norm and definition of the induced norm `‖Ψ‖_{op → op}`.
* Section 3 (`ai-result.tex`, line 3; `ai-paper.tex`, lines 200–202, 266–321): Positive
  contractions, Loewner order inequalities, ordered matrix products, and operator norm bounds.
* Appendix A.1 (`ai-paper.tex`, lines 391–489):
  - Lemma A.1: Cauchy's estimate.
  - Lemma A.2: Complex matrix differentiation rules.
  - Lemma A.3: Complex interpolation of a positive contraction.
-/

@[expose] public section

open Filter Function Metric Matrix Set Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2606_29593

variable {n : Type*}

/-! ### Eigenvalue characterization of the L2 operator norm and Loewner bounds -/

/-- For a Hermitian matrix `A` over an `RCLike` field `𝕜`, the L2 operator norm equals the
supremum norm of its eigenvalue tuple `hA.eigenvalues`. -/
theorem l2_opNorm_eq_norm_eigenvalues [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) : ‖A‖ = ‖hA.eigenvalues‖ := by
  have hspec := hA.spectral_theorem
  have h1 : ‖A‖ = ‖(diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix n n 𝕜)‖ := by
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hA.eigenvectorUnitary.2),
      CStarRing.norm_mem_unitary_mul _ hA.eigenvectorUnitary.2]
  rw [h1, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

/-- For a real symmetric matrix `A`, `A ≤ r • 1` in the Loewner order if and only if every
eigenvalue of `A` is at most `r`. -/
theorem le_smul_one_iff_eigenvalues_le [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (r : ℝ) :
    A ≤ r • (1 : Matrix n n ℝ) ↔ ∀ i : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ r := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hSA : IsSelfAdjoint A := hH.isSelfAdjoint
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le (ha := hSA),
    hH.spectrum_real_eq_range_eigenvalues]
  simp

/-- For a real symmetric matrix `A`, `r • 1 ≤ A` in the Loewner order if and only if every
eigenvalue of `A` is at least `r`. -/
theorem smul_one_le_iff_le_eigenvalues [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (r : ℝ) :
    r • (1 : Matrix n n ℝ) ≤ A ↔ ∀ i : n, r ≤ (isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hSA : IsSelfAdjoint A := hH.isSelfAdjoint
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum (ha := hSA),
    hH.spectrum_real_eq_range_eigenvalues]
  simp

/-- For a real symmetric matrix `A`, `A ≤ 1` in the Loewner order if and only if every
eigenvalue of `A` is at most `1`. -/
theorem le_one_iff_eigenvalues_le_one [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    A ≤ 1 ↔ ∀ i : n, (isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ 1 := by
  simpa using le_smul_one_iff_eigenvalues_le hA 1

/-- For a positive semidefinite real matrix `M` and `r ≥ 0`, `‖M‖ ≤ r ↔ M ≤ r • 1`. -/
theorem norm_le_iff_le_smul_one_of_nonneg [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : 0 ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    ‖M‖ ≤ r ↔ M ≤ r • (1 : Matrix n n ℝ) := by
  have hH : M.IsHermitian := hM.posSemidef.isHermitian
  have hS : M.IsSymm := hH.isSymm
  rw [l2_opNorm_eq_norm_eigenvalues hH, pi_norm_le_iff_of_nonneg hr,
    le_smul_one_iff_eigenvalues_le hS]
  refine forall_congr' fun i ↦ ?_
  have hi : 0 ≤ hH.eigenvalues i := hM.posSemidef.eigenvalues_nonneg i
  rw [Real.norm_eq_abs, abs_of_nonneg hi]

/-- For a positive semidefinite real matrix `M`, `‖M‖ ≤ 1 ↔ M ≤ 1`. -/
theorem norm_le_one_iff_le_one_of_nonneg [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : 0 ≤ M) :
    ‖M‖ ≤ 1 ↔ M ≤ 1 := by
  simpa using norm_le_iff_le_smul_one_of_nonneg hM zero_le_one

/-! ### 1. Positive contractions and Loewner order inequalities -/

/-- A real matrix `B : Matrix n n ℝ` is a positive contraction if it is symmetric and satisfies
`0 ≤ B` and `B ≤ 1` in the Loewner partial order. -/
def IsPositiveContraction [DecidableEq n] (B : Matrix n n ℝ) : Prop :=
  B.IsSymm ∧ 0 ≤ B ∧ B ≤ 1

theorem isPositiveContraction_def [DecidableEq n] (B : Matrix n n ℝ) :
    IsPositiveContraction B ↔ B.IsSymm ∧ 0 ≤ B ∧ B ≤ 1 :=
  Iff.rfl

@[grind =]
theorem isPositiveContraction_iff [DecidableEq n] (B : Matrix n n ℝ) :
    IsPositiveContraction B ↔ B.IsSymm ∧ 0 ≤ B ∧ B ≤ 1 :=
  Iff.rfl

namespace IsPositiveContraction

variable [DecidableEq n] {B : Matrix n n ℝ}

theorem isSymm (hB : IsPositiveContraction B) : B.IsSymm :=
  hB.1

theorem isHermitian (hB : IsPositiveContraction B) : B.IsHermitian :=
  isHermitian_iff_isSymm.mpr hB.1

theorem nonneg (hB : IsPositiveContraction B) : 0 ≤ B :=
  hB.2.1

theorem le_one (hB : IsPositiveContraction B) : B ≤ 1 :=
  hB.2.2

theorem posSemidef (hB : IsPositiveContraction B) : B.PosSemidef :=
  hB.nonneg.posSemidef

theorem one_sub_posSemidef (hB : IsPositiveContraction B) : (1 - B).PosSemidef :=
  hB.le_one

theorem one_sub_nonneg (hB : IsPositiveContraction B) : 0 ≤ 1 - B :=
  sub_nonneg.mpr hB.le_one

theorem eigenvalues_nonneg [Fintype n] (hB : IsPositiveContraction B) (i : n) :
    0 ≤ hB.isHermitian.eigenvalues i :=
  hB.posSemidef.eigenvalues_nonneg i

theorem eigenvalues_le_one [Fintype n] (hB : IsPositiveContraction B) (i : n) :
    hB.isHermitian.eigenvalues i ≤ 1 :=
  (le_one_iff_eigenvalues_le_one hB.isSymm).mp hB.le_one i

end IsPositiveContraction

/-- The zero matrix is a positive contraction. -/
@[simp]
theorem isPositiveContraction_zero [DecidableEq n] :
    IsPositiveContraction (0 : Matrix n n ℝ) :=
  ⟨isSymm_zero, le_rfl, PosSemidef.one.nonneg⟩

/-- The identity matrix is a positive contraction. -/
@[simp]
theorem isPositiveContraction_one [DecidableEq n] :
    IsPositiveContraction (1 : Matrix n n ℝ) :=
  ⟨isSymm_one, PosSemidef.one.nonneg, le_rfl⟩

namespace IsPositiveContraction

variable [DecidableEq n] {B : Matrix n n ℝ}

/-- If `B` is a positive contraction, then `1 - B` is also a positive contraction. -/
theorem one_sub (hB : IsPositiveContraction B) : IsPositiveContraction (1 - B) :=
  ⟨isSymm_one.sub hB.isSymm, sub_nonneg.mpr hB.le_one, sub_le_self 1 hB.nonneg⟩

/-- Every positive contraction has L2 operator norm at most `1`. -/
theorem norm_le_one [Fintype n] (hB : IsPositiveContraction B) : ‖B‖ ≤ 1 :=
  (norm_le_one_iff_le_one_of_nonneg hB.nonneg).mpr hB.le_one

/-- For a positive contraction `B`, the product `B * (1 - B)` is positive semidefinite
(`0 ≤ B * (1 - B)`). -/
theorem mul_one_sub_nonneg [Fintype n] (hB : IsPositiveContraction B) : 0 ≤ B * (1 - B) := by
  have h1 : 0 ≤ (1 - B) * B * star (1 - B) :=
    star_right_conjugate_nonneg hB.nonneg (1 - B)
  have h2 : 0 ≤ B * (1 - B) * star B :=
    star_right_conjugate_nonneg hB.one_sub_nonneg B
  have hstarB : star B = B := hB.isSymm
  have hstar1B : star (1 - B) = 1 - B := by
    rw [star_sub, star_one, hstarB]
  rw [hstar1B] at h1
  rw [hstarB] at h2
  have hid : (1 - B) * B * (1 - B) + B * (1 - B) * B = B * (1 - B) := by
    noncomm_ring
  rw [← hid]
  exact add_nonneg h1 h2

/-- For a positive contraction `B`, `(1 - B) ^ 2 ≤ 1 - B ^ 2` in the Loewner order. -/
theorem one_sub_sq_le_one_sub_sq [Fintype n] (hB : IsPositiveContraction B) :
    (1 - B) ^ 2 ≤ 1 - B ^ 2 := by
  rw [← sub_nonneg]
  have hid : 1 - B ^ 2 - (1 - B) ^ 2 = B * (1 - B) + B * (1 - B) := by
    noncomm_ring
  rw [hid]
  exact add_nonneg hB.mul_one_sub_nonneg hB.mul_one_sub_nonneg

end IsPositiveContraction

/-- A real matrix `R` has L2 operator norm at most `1` if and only if `R * Rᵀ ≤ 1` in the Loewner
partial order. -/
theorem norm_le_one_iff_mul_transpose_le_one [Fintype n] [DecidableEq n] {R : Matrix n n ℝ} :
    ‖R‖ ≤ 1 ↔ R * Rᵀ ≤ 1 := by
  have hpos : 0 ≤ R * Rᵀ := (posSemidef_self_mul_conjTranspose R).nonneg
  rw [← norm_le_one_iff_le_one_of_nonneg hpos]
  have hnorm : ‖R * Rᵀ‖ = ‖R‖ ^ 2 := by
    simpa [sq, star_eq_conjTranspose] using CStarRing.norm_self_mul_star (x := R)
  rw [hnorm, sq_le_one_iff₀ (norm_nonneg R)]

/-- A real matrix `R` has L2 operator norm at most `1` if and only if `Rᵀ * R ≤ 1` in the Loewner
partial order. -/
theorem norm_le_one_iff_transpose_mul_le_one [Fintype n] [DecidableEq n] {R : Matrix n n ℝ} :
    ‖R‖ ≤ 1 ↔ Rᵀ * R ≤ 1 := by
  have hpos : 0 ≤ Rᵀ * R := (posSemidef_conjTranspose_mul_self R).nonneg
  rw [← norm_le_one_iff_le_one_of_nonneg hpos]
  have hnorm : ‖Rᵀ * R‖ = ‖R‖ ^ 2 := by
    simpa [sq, star_eq_conjTranspose] using CStarRing.norm_star_mul_self (x := R)
  rw [hnorm, sq_le_one_iff₀ (norm_nonneg R)]

/-- Congruence monotonicity of the Loewner order: `M ≤ N` implies `S * M * Sᵀ ≤ S * N * Sᵀ`. -/
theorem mul_le_mul_transpose_of_le [Fintype n] {M N S : Matrix n n ℝ} (h : M ≤ N) :
    S * M * Sᵀ ≤ S * N * Sᵀ :=
  star_right_conjugate_le_conjugate h S

/-- Congruence monotonicity of the Loewner order: `M ≤ N` implies `Sᵀ * M * S ≤ Sᵀ * N * S`. -/
theorem transpose_mul_le_transpose_mul_of_le [Fintype n] {M N S : Matrix n n ℝ} (h : M ≤ N) :
    Sᵀ * M * S ≤ Sᵀ * N * S :=
  star_left_conjugate_le_conjugate h S

/-- For any real symmetric matrix `X`, `X ≤ ‖X‖ • 1` in the Loewner partial order. -/
theorem le_norm_smul_one_of_isSymm [Fintype n] [DecidableEq n] {X : Matrix n n ℝ} (hX : X.IsSymm) :
    X ≤ ‖X‖ • (1 : Matrix n n ℝ) := by
  have hH : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  rw [le_smul_one_iff_eigenvalues_le hX, l2_opNorm_eq_norm_eigenvalues hH]
  intro i
  exact (Real.le_norm_self _).trans (norm_le_pi_norm hH.eigenvalues i)

/-- For any real symmetric matrix `X`, `-‖X‖ • 1 ≤ X` in the Loewner partial order. -/
theorem neg_norm_smul_one_le_of_isSymm [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (hX : X.IsSymm) :
    -‖X‖ • (1 : Matrix n n ℝ) ≤ X := by
  rw [neg_smul, neg_le, ← norm_neg]
  exact le_norm_smul_one_of_isSymm hX.neg

/-- For any real symmetric matrix `X` and any `A : Matrix n n ℝ`,
`A * X * Aᵀ ≤ ‖X‖ • (A * Aᵀ)` in the Loewner order. -/
theorem mul_transpose_le_norm_smul [Fintype n] [DecidableEq n] {X : Matrix n n ℝ} (hX : X.IsSymm)
    (A : Matrix n n ℝ) :
    A * X * Aᵀ ≤ ‖X‖ • (A * Aᵀ) := by
  simpa [mul_smul_comm, smul_mul_assoc] using
    mul_le_mul_transpose_of_le (le_norm_smul_one_of_isSymm hX) (S := A)

/-- For any real symmetric matrix `X` and any `A : Matrix n n ℝ`,
`-‖X‖ • (A * Aᵀ) ≤ A * X * Aᵀ` in the Loewner order. -/
theorem neg_norm_smul_mul_transpose_le [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (hX : X.IsSymm) (A : Matrix n n ℝ) :
    -‖X‖ • (A * Aᵀ) ≤ A * X * Aᵀ := by
  simpa [mul_smul_comm, smul_mul_assoc] using
    mul_le_mul_transpose_of_le (neg_norm_smul_one_le_of_isSymm hX) (S := A)

/-- If `Y` is a real symmetric matrix satisfying `-r • 1 ≤ Y` and `Y ≤ r • 1` for `r ≥ 0`, then
`‖Y‖ ≤ r`. -/
theorem norm_le_of_neg_smul_one_le_of_le_smul_one [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ}
    (hY : Y.IsSymm) {r : ℝ} (hr : 0 ≤ r) (h1 : -r • (1 : Matrix n n ℝ) ≤ Y)
    (h2 : Y ≤ r • (1 : Matrix n n ℝ)) :
    ‖Y‖ ≤ r := by
  have hH : Y.IsHermitian := isHermitian_iff_isSymm.mpr hY
  rw [l2_opNorm_eq_norm_eigenvalues hH, pi_norm_le_iff_of_nonneg hr]
  intro i
  have hlow := (smul_one_le_iff_le_eigenvalues hY (-r)).mp h1 i
  have hhigh := (le_smul_one_iff_eigenvalues_le hY r).mp h2 i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hlow, hhigh⟩

/-- If `Y` and `M` are real symmetric matrices satisfying `-M ≤ Y` and `Y ≤ M`, then
`‖Y‖ ≤ ‖M‖`. -/
theorem norm_le_of_neg_le_of_le [Fintype n] [DecidableEq n] {Y M : Matrix n n ℝ} (hY : Y.IsSymm)
    (hM : M.IsSymm) (h1 : -M ≤ Y) (h2 : Y ≤ M) : ‖Y‖ ≤ ‖M‖ := by
  have hM_upper : M ≤ ‖M‖ • (1 : Matrix n n ℝ) := le_norm_smul_one_of_isSymm hM
  have hM_lower : -‖M‖ • (1 : Matrix n n ℝ) ≤ -M := by
    rw [neg_smul]
    exact neg_le_neg hM_upper
  exact norm_le_of_neg_smul_one_le_of_le_smul_one hY (norm_nonneg M)
    (hM_lower.trans h1) (h2.trans hM_upper)

/-! ### Quadratic-form characterization of the symmetric spectral norm -/

/-- For any real matrix `M` and vector `v : EuclideanSpace ℝ n`,
`|⟪v, M v⟫| ≤ ‖M‖ * ‖v‖ ^ 2`. -/
theorem abs_inner_toEuclideanCLM_le [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (v : EuclideanSpace ℝ n) :
    |⟪v, toEuclideanCLM (𝕜 := ℝ) M v⟫| ≤ ‖M‖ * ‖v‖ ^ 2 := by
  calc
    |⟪v, toEuclideanCLM (𝕜 := ℝ) M v⟫|
      ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℝ) M v‖ := abs_real_inner_le_norm v _
    _ ≤ ‖v‖ * (‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖v‖) := by
      gcongr
      exact (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
    _ = ‖M‖ * ‖v‖ ^ 2 := by
      rw [cstar_norm_def]
      ring

/-- For any real symmetric matrix `M`, its L2 operator norm equals the supremum of the normalized
quadratic form `|⟪v, M v⟫| / ‖v‖ ^ 2` over nonzero vectors `v`. -/
theorem norm_eq_sSup_rayleigh [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsSymm) :
    ‖M‖ = sSup {r : ℝ | ∃ v : EuclideanSpace ℝ n, v ≠ 0 ∧
      r = |⟪v, toEuclideanCLM (𝕜 := ℝ) M v⟫| / ‖v‖ ^ 2} := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := toEuclideanCLM (𝕜 := ℝ) M
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  have hTsym : (T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hH
  let S : Set ℝ := {r : ℝ | ∃ v : EuclideanSpace ℝ n, v ≠ 0 ∧ r = |⟪v, T v⟫| / ‖v‖ ^ 2}
  change ‖M‖ = sSup S
  have hT_eq : ‖M‖ = ⨆ v : EuclideanSpace ℝ n, |T.rayleighQuotient v| :=
    T.norm_eq_iSup_rayleighQuotient hTsym
  have hray (v : EuclideanSpace ℝ n) : |T.rayleighQuotient v| = |⟪v, T v⟫| / ‖v‖ ^ 2 := by
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      real_inner_comm, abs_div]
  have hS_le : ∀ r ∈ S, r ≤ ‖M‖ := by
    rintro r ⟨v, -, rfl⟩
    rw [← hray v]
    exact T.rayleighQuotient_le_norm v
  have hS_bdd : BddAbove S := ⟨‖M‖, hS_le⟩
  have hS_nonneg : 0 ≤ sSup S := by
    by_cases hne : S.Nonempty
    · obtain ⟨r, hrS⟩ := hne
      have hr0 : 0 ≤ r := by
        obtain ⟨v, -, rfl⟩ := hrS
        positivity
      exact hr0.trans (le_csSup hS_bdd hrS)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  refine le_antisymm ?_ ?_
  · rw [hT_eq]
    refine ciSup_le fun v ↦ ?_
    by_cases hv : v = 0
    · simpa [hv] using hS_nonneg
    · rw [hray v]
      exact le_csSup hS_bdd ⟨v, hv, rfl⟩
  · by_cases hne : S.Nonempty
    · exact csSup_le hne hS_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact norm_nonneg M

/-! ### 2. Induced operator-to-operator norm on symmetric matrices -/

/-- The induced operator-to-operator norm `‖Ψ‖_{op → op}` of a map
`Ψ : Matrix n n ℝ → Matrix n n ℝ` restricted to the space of real symmetric matrices:
`sup_{X ∈ S_n, X ≠ 0} ‖Ψ X‖ / ‖X‖`. -/
noncomputable def opToOpNorm [Fintype n] [DecidableEq n]
    (Ψ : Matrix n n ℝ → Matrix n n ℝ) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix n n ℝ, X.IsSymm ∧ X ≠ 0 ∧ r = ‖Ψ X‖ / ‖X‖}

theorem opToOpNorm_def [Fintype n] [DecidableEq n] (Ψ : Matrix n n ℝ → Matrix n n ℝ) :
    opToOpNorm Ψ = sSup {r : ℝ | ∃ X : Matrix n n ℝ, X.IsSymm ∧ X ≠ 0 ∧ r = ‖Ψ X‖ / ‖X‖} :=
  rfl

/-- The induced operator-to-operator norm `opToOpNorm Ψ` is always nonnegative. -/
theorem opToOpNorm_nonneg [Fintype n] [DecidableEq n]
    (Ψ : Matrix n n ℝ → Matrix n n ℝ) : 0 ≤ opToOpNorm Ψ := by
  apply Real.sSup_nonneg
  rintro r ⟨X, -, -, rfl⟩
  positivity

/-- If `‖Ψ X‖ ≤ C * ‖X‖` for all symmetric matrices `X` (with `C ≥ 0`), then
`opToOpNorm Ψ ≤ C`. -/
theorem opToOpNorm_le_of_forall_isSymm [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ → Matrix n n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X : Matrix n n ℝ, X.IsSymm → ‖Ψ X‖ ≤ C * ‖X‖) :
    opToOpNorm Ψ ≤ C := by
  let S : Set ℝ := {r : ℝ | ∃ X : Matrix n n ℝ, X.IsSymm ∧ X ≠ 0 ∧ r = ‖Ψ X‖ / ‖X‖}
  change sSup S ≤ C
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨X, hX, hX0, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr hX0)]
    exact h X hX
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

/-- If `Ψ 0 = 0` and `Ψ` is linearly bounded on symmetric matrices, then
`‖Ψ X‖ ≤ opToOpNorm Ψ * ‖X‖` for every symmetric matrix `X`. -/
theorem norm_apply_le_opToOpNorm_mul [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ → Matrix n n ℝ} (h0 : Ψ 0 = 0)
    (hbdd : ∃ C : ℝ, ∀ X : Matrix n n ℝ, X.IsSymm → ‖Ψ X‖ ≤ C * ‖X‖)
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ‖Ψ X‖ ≤ opToOpNorm Ψ * ‖X‖ := by
  by_cases hX0 : X = 0
  · simp [hX0, h0]
  · have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    rw [← div_le_iff₀ hpos]
    let S : Set ℝ := {r : ℝ | ∃ Y : Matrix n n ℝ, Y.IsSymm ∧ Y ≠ 0 ∧ r = ‖Ψ Y‖ / ‖Y‖}
    have hS_bdd : BddAbove S := by
      obtain ⟨C, hC⟩ := hbdd
      refine ⟨max C 0, ?_⟩
      rintro r ⟨Y, hY, hY0, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hY0)]
      exact (hC Y hY).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg Y))
    exact le_csSup hS_bdd ⟨X, hX, hX0, rfl⟩

/-- Because the identity matrix `1 : Matrix n n ℝ` is symmetric and satisfies `‖1‖ ≤ 1`, any map
`Ψ` with `Ψ 0 = 0` that is bounded on symmetric matrices satisfies `‖Ψ 1‖ ≤ opToOpNorm Ψ`. -/
theorem norm_apply_one_le_opToOpNorm [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ → Matrix n n ℝ} (h0 : Ψ 0 = 0)
    (hbdd : ∃ C : ℝ, ∀ X : Matrix n n ℝ, X.IsSymm → ‖Ψ X‖ ≤ C * ‖X‖) :
    ‖Ψ 1‖ ≤ opToOpNorm Ψ := by
  calc
    ‖Ψ 1‖ ≤ opToOpNorm Ψ * ‖(1 : Matrix n n ℝ)‖ :=
      norm_apply_le_opToOpNorm_mul h0 hbdd isSymm_one
    _ ≤ opToOpNorm Ψ * 1 :=
      mul_le_mul_of_nonneg_left (isPositiveContraction_one (n := n)).norm_le_one
        (opToOpNorm_nonneg Ψ)
    _ = opToOpNorm Ψ := mul_one _

/-! ### 3. Appendix A.1 Preliminaries: Cauchy's estimate and complex matrix calculus -/

/-- **Cauchy's estimate** for higher derivatives: if `f : ℂ → E` is differentiable on the open ball
`ball a r` (`r > 0`), continuous on its closure, and bounded in norm by `M` on the boundary circle
`sphere a r`, then for every `k : ℕ`,
`‖iteratedDeriv k f a‖ ≤ M * k.factorial * r ^ (-(k : ℤ))`. -/
theorem cauchy_estimate_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (Metric.ball a r)) (hM : ∀ ζ ∈ Metric.sphere a r, ‖f ζ‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f a‖ ≤ M * (k.factorial : ℝ) * r ^ (-(k : ℤ)) := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf hM
  calc
    ‖iteratedDeriv k f a‖ ≤ (k.factorial : ℝ) * M / r ^ k := h
    _ = M * (k.factorial : ℝ) * r ^ (-(k : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm (k.factorial : ℝ) M]

/-- **Cauchy's estimate** for the first derivative: if `f : ℂ → E` is differentiable on `ball a r`
(`r > 0`), continuous on its closure, and bounded by `M` on `sphere a r`, then
`‖deriv f a‖ ≤ M / r`. -/
theorem cauchy_estimate_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (Metric.ball a r)) (hM : ∀ ζ ∈ Metric.sphere a r, ‖f ζ‖ ≤ M) :
    ‖deriv f a‖ ≤ M / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf hM

/-- **Cauchy's estimate** on the unit circle for an entire function `f : ℂ → E`: if `‖f ζ‖ ≤ M` for
all `ζ` with `‖ζ‖ = 1`, then `‖deriv f 0‖ ≤ M`. -/
theorem cauchy_estimate_deriv_unit_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : ℝ} {f : ℂ → E} (hf : Differentiable ℂ f) (hM : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖f ζ‖ ≤ M) :
    ‖deriv f 0‖ ≤ M := by
  have hest := cauchy_estimate_deriv zero_lt_one hf.diffContOnCl (a := 0) (M := M) (fun ζ hζ ↦ by
    apply hM ζ
    simpa using hζ)
  simpa using hest

/-! #### Ordered matrix products and leave-one-out products -/

section OrderedProducts

variable [Fintype n] [DecidableEq n] {R : Type*} [Ring R]

/-- Descending ordered prefix product `G (k - 1) * ⋯ * G 0` of `k` matrices indexed by `ℕ`, with
the empty product `prefixProd G 0 = 1`. -/
def prefixProd (G : ℕ → Matrix n n R) : ℕ → Matrix n n R
  | 0 => 1
  | k + 1 => G k * prefixProd G k

@[simp]
theorem prefixProd_zero (G : ℕ → Matrix n n R) : prefixProd G 0 = 1 :=
  rfl

@[simp]
theorem prefixProd_succ (G : ℕ → Matrix n n R) (k : ℕ) :
    prefixProd G (k + 1) = G k * prefixProd G k :=
  rfl

theorem prefixProd_one (G : ℕ → Matrix n n R) : prefixProd G 1 = G 0 := by
  simp [prefixProd]

theorem prefixProd_congr {G H : ℕ → Matrix n n R} {m : ℕ} (h : ∀ k < m, G k = H k) :
    prefixProd G m = prefixProd H m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixProd_succ, prefixProd_succ, h m (Nat.lt_succ_self m),
      ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))]

/-- Descending ordered suffix product `G (m - 1) * ⋯ * G k` for `k ≤ m` (and `1` when `m ≤ k`). -/
def suffixProd (G : ℕ → Matrix n n R) : ℕ → ℕ → Matrix n n R
  | 0, _ => 1
  | m + 1, k => if k ≤ m then G m * suffixProd G m k else 1

@[simp]
theorem suffixProd_zero_left (G : ℕ → Matrix n n R) (k : ℕ) : suffixProd G 0 k = 1 :=
  rfl

theorem suffixProd_succ_of_le (G : ℕ → Matrix n n R) {m k : ℕ} (h : k ≤ m) :
    suffixProd G (m + 1) k = G m * suffixProd G m k := by
  simp [suffixProd, h]

theorem suffixProd_of_le (G : ℕ → Matrix n n R) {m k : ℕ} (h : m ≤ k) :
    suffixProd G m k = 1 := by
  induction m with
  | zero => rfl
  | succ m _ =>
    have hnot : ¬ k ≤ m := Nat.not_le_of_gt h
    simp [suffixProd, hnot]

@[simp]
theorem suffixProd_self (G : ℕ → Matrix n n R) (m : ℕ) : suffixProd G m m = 1 :=
  suffixProd_of_le G le_rfl

@[simp]
theorem suffixProd_zero_right (G : ℕ → Matrix n n R) (m : ℕ) :
    suffixProd G m 0 = prefixProd G m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [suffixProd_succ_of_le G (Nat.zero_le m), prefixProd_succ, ih]

theorem suffixProd_congr {G H : ℕ → Matrix n n R} {m k : ℕ}
    (h : ∀ j, k ≤ j → j < m → G j = H j) :
    suffixProd G m k = suffixProd H m k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [suffixProd_succ_of_le G hkm, suffixProd_succ_of_le H hkm,
        h m hkm (Nat.lt_succ_self m), ih (fun j hkj hjm ↦ h j hkj (Nat.lt_succ_of_lt hjm))]
    · have hmk : m + 1 ≤ k := Nat.gt_of_not_le hkm
      rw [suffixProd_of_le G hmk, suffixProd_of_le H hmk]

/-- Right-step recurrence for the suffix product: for `k < m`,
`(G (m - 1) * ⋯ * G (k + 1)) * G k = G (m - 1) * ⋯ * G k`. -/
theorem suffixProd_succ_mul (G : ℕ → Matrix n n R) {m k : ℕ} (hk : k < m) :
    suffixProd G m (k + 1) * G k = suffixProd G m k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have hkm : k ≤ m := Nat.le_of_lt hlt
      have hk1m : k + 1 ≤ m := hlt
      rw [suffixProd_succ_of_le G hk1m, suffixProd_succ_of_le G hkm, mul_assoc, ih hlt]
    · rw [suffixProd_self, one_mul, suffixProd_succ_of_le G le_rfl, suffixProd_self, mul_one]

/-- Splitting identity for the ordered product at any index `k ≤ m`:
`suffixProd G m k * prefixProd G k = prefixProd G m`. -/
theorem suffixProd_mul_prefixProd (G : ℕ → Matrix n n R) {m k : ℕ} (hk : k ≤ m) :
    suffixProd G m k * prefixProd G k = prefixProd G m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := hk
    rw [prefixProd_succ, ← mul_assoc, suffixProd_succ_mul G hkm, ih (Nat.le_of_lt hkm)]

/-- The leave-one-out product `O_k = G (m - 1) * ⋯ * G (k + 1) * G (k - 1) * ⋯ * G 0`
obtained by omitting the `k`-th factor from `prefixProd G m`. -/
def leaveOneOutProd (G : ℕ → Matrix n n R) (m k : ℕ) : Matrix n n R :=
  suffixProd G m (k + 1) * prefixProd G k

theorem leaveOneOutProd_def (G : ℕ → Matrix n n R) (m k : ℕ) :
    leaveOneOutProd G m k = suffixProd G m (k + 1) * prefixProd G k :=
  rfl

/-- For `k < m`, the first-order difference `A_k = O_k - W` factors as
`suffixProd G m (k + 1) * (1 - G k) * prefixProd G k`. -/
theorem leaveOneOutProd_sub_prefixProd (G : ℕ → Matrix n n R) {m k : ℕ} (hk : k < m) :
    leaveOneOutProd G m k - prefixProd G m =
      suffixProd G m (k + 1) * (1 - G k) * prefixProd G k := by
  have hW : prefixProd G m = suffixProd G m (k + 1) * G k * prefixProd G k := by
    rw [suffixProd_succ_mul G hk, suffixProd_mul_prefixProd G (Nat.le_of_lt hk)]
  rw [leaveOneOutProd_def, hW]
  noncomm_ring

/-- Telescoping sum identity for suffix products:
`∑ k ∈ Finset.range m, (L_{k+1} L_{k+1}ᵀ - L_k L_kᵀ) = 1 - W Wᵀ`,
where `L_k = suffixProd G m k` and `W = prefixProd G m`. -/
theorem sum_suffixProd_mul_transpose_sub {R' : Type*} [CommRing R'] (G : ℕ → Matrix n n R')
    (m : ℕ) :
    ∑ k ∈ Finset.range m,
      (suffixProd G m (k + 1) * (suffixProd G m (k + 1))ᵀ -
        suffixProd G m k * (suffixProd G m k)ᵀ) =
      1 - prefixProd G m * (prefixProd G m)ᵀ := by
  rw [Finset.sum_range_sub (fun k ↦ suffixProd G m k * (suffixProd G m k)ᵀ),
    suffixProd_self, transpose_one, mul_one, suffixProd_zero_right]

end OrderedProducts

/-- Norm bound for `prefixProd`: if `‖G k‖ ≤ 1` for all `k < m`, then `‖prefixProd G m‖ ≤ 1`. -/
theorem norm_prefixProd_le_one [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {G : ℕ → Matrix n n 𝕜} {m : ℕ} (hG : ∀ k < m, ‖G k‖ ≤ 1) : ‖prefixProd G m‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [prefixProd_zero]
    obtain (_ | _) := subsingleton_or_nontrivial (Matrix n n 𝕜)
    · simp [Subsingleton.elim (1 : Matrix n n 𝕜) 0]
    · exact le_of_eq CStarRing.norm_one
  | succ m ih =>
    rw [prefixProd_succ]
    calc
      ‖G m * prefixProd G m‖ ≤ ‖G m‖ * ‖prefixProd G m‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hG m (Nat.lt_succ_self m))
        (ih (fun k hk ↦ hG k (Nat.lt_succ_of_lt hk))) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

/-- Norm bound for `suffixProd`: if `‖G j‖ ≤ 1` for all `k ≤ j < m`, then
`‖suffixProd G m k‖ ≤ 1`. -/
theorem norm_suffixProd_le_one [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {G : ℕ → Matrix n n 𝕜} {m k : ℕ} (hG : ∀ j, k ≤ j → j < m → ‖G j‖ ≤ 1) :
    ‖suffixProd G m k‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [suffixProd_zero_left]
    obtain (_ | _) := subsingleton_or_nontrivial (Matrix n n 𝕜)
    · simp [Subsingleton.elim (1 : Matrix n n 𝕜) 0]
    · exact le_of_eq CStarRing.norm_one
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [suffixProd_succ_of_le G hkm]
      calc
        ‖G m * suffixProd G m k‖ ≤ ‖G m‖ * ‖suffixProd G m k‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hG m hkm (Nat.lt_succ_self m))
          (ih (fun j hkj hjm ↦ hG j hkj (Nat.lt_succ_of_lt hjm))) (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    · rw [suffixProd_of_le G (Nat.gt_of_not_le hkm)]
      obtain (_ | _) := subsingleton_or_nontrivial (Matrix n n 𝕜)
      · simp [Subsingleton.elim (1 : Matrix n n 𝕜) 0]
      · exact le_of_eq CStarRing.norm_one

/-! #### Complex matrix differentiation rules (Lemma A.2) -/

/-- **Complex matrix product rule**: if `G, H : ℂ → Matrix n n ℂ` have complex derivatives `G'`
and `H'` at `z : ℂ`, then `w ↦ G w * H w` has complex derivative `G' * H z + G z * H'` at `z`. -/
theorem hasDerivAt_matrix_mul [Fintype n] {G H : ℂ → Matrix n n ℂ} {G' H' : Matrix n n ℂ} {z : ℂ}
    (hG : HasDerivAt G G' z) (hH : HasDerivAt H H' z) :
    HasDerivAt (fun w ↦ G w * H w) (G' * H z + G z * H') z := by
  classical
  exact hG.mul hH

/-- **Complex matrix product rule** in `deriv` form. -/
theorem deriv_matrix_mul [Fintype n] {G H : ℂ → Matrix n n ℂ} {z : ℂ}
    (hG : DifferentiableAt ℂ G z) (hH : DifferentiableAt ℂ H z) :
    deriv (fun w ↦ G w * H w) z = deriv G z * H z + G z * deriv H z := by
  have h := hasDerivAt_matrix_mul hG.hasFDerivAt.hasDerivAt hH.hasFDerivAt.hasDerivAt
  simpa [deriv] using congr($(h.hasFDerivAt.fderiv) (1 : ℂ))

/-- **Complex matrix multiple-product rule**: if `G : ℕ → ℂ → Matrix n n ℂ` satisfies
`HasDerivAt (G k) (G' k) z` for every `k < m`, then the descending ordered product
`w ↦ prefixProd (fun k ↦ G k w) m` has derivative
`∑ k ∈ Finset.range m, suffixProd (fun i ↦ G i z) m (k + 1) * G' k * prefixProd (fun i ↦ G i z) k`
at `z`. -/
theorem hasDerivAt_prefixProd [Fintype n] [DecidableEq n] (m : ℕ) {G : ℕ → ℂ → Matrix n n ℂ}
    {G' : ℕ → Matrix n n ℂ} {z : ℂ} (hG : ∀ k < m, HasDerivAt (G k) (G' k) z) :
    HasDerivAt (fun w ↦ prefixProd (fun k ↦ G k w) m)
      (∑ k ∈ Finset.range m,
        suffixProd (fun i ↦ G i z) m (k + 1) * G' k * prefixProd (fun i ↦ G i z) k) z := by
  induction m with
  | zero =>
    simpa [prefixProd_zero] using hasDerivAt_const z (1 : Matrix n n ℂ)
  | succ m ih =>
    have hm : HasDerivAt (G m) (G' m) z := hG m (Nat.lt_succ_self m)
    have hprev := ih (fun k hk ↦ hG k (Nat.lt_succ_of_lt hk))
    have hmul := hasDerivAt_matrix_mul hm hprev
    simp only [prefixProd_succ]
    convert hmul using 1
    rw [Finset.sum_range_succ, suffixProd_self, one_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
    simp only [suffixProd_succ_of_le _ hkm, mul_assoc]

/-- Entireness of an ordered matrix product: if each factor `w ↦ G k w` (`k < m`) is complex
differentiable everywhere on `ℂ`, then `w ↦ prefixProd (fun k ↦ G k w) m` is complex
differentiable everywhere on `ℂ`. -/
theorem differentiable_prefixProd [Fintype n] [DecidableEq n] (m : ℕ) {G : ℕ → ℂ → Matrix n n ℂ}
    (hG : ∀ k < m, Differentiable ℂ (G k)) :
    Differentiable ℂ (fun w ↦ prefixProd (fun k ↦ G k w) m) := by
  intro z
  exact (hasDerivAt_prefixProd m (fun k hk ↦ (hG k hk z).hasFDerivAt.hasDerivAt)).differentiableAt

/-- **Complex linear-functional differentiation rule** for continuous linear functionals
`φ : Matrix n n ℂ →L[ℂ] ℂ`. -/
theorem hasDerivAt_clm_comp (φ : Matrix n n ℂ →L[ℂ] ℂ) {G : ℂ → Matrix n n ℂ}
    {G' : Matrix n n ℂ} {z : ℂ} (hG : HasDerivAt G G' z) :
    HasDerivAt (fun w ↦ φ (G w)) (φ G') z := by
  refine .of_isLittleOTVS <|
    (φ.isBigOTVS_comp.trans_isLittleOTVS hG.isLittleOTVS).congr_left fun p ↦ ?_
  simp

/-- **Complex linear-functional differentiation rule**: because `Matrix n n ℂ` is
finite-dimensional over `ℂ`, every complex-linear functional `φ : Matrix n n ℂ →ₗ[ℂ] ℂ` is
automatically continuous and satisfies `HasDerivAt (fun w ↦ φ (G w)) (φ G') z` whenever
`HasDerivAt G G' z`. -/
theorem hasDerivAt_linearMap_comp [Finite n] (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) {G : ℂ → Matrix n n ℂ}
    {G' : Matrix n n ℂ} {z : ℂ} (hG : HasDerivAt G G' z) :
    HasDerivAt (fun w ↦ φ (G w)) (φ G') z := by
  have := Fintype.ofFinite n
  exact hasDerivAt_clm_comp φ.toContinuousLinearMap hG

/-- If `G : ℂ → Matrix n n ℂ` is entire and `φ : Matrix n n ℂ →ₗ[ℂ] ℂ` is a complex-linear
functional, then `w ↦ φ (G w)` is entire. -/
theorem differentiable_linearMap_comp [Finite n] (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) {G : ℂ → Matrix n n ℂ}
    (hG : Differentiable ℂ G) : Differentiable ℂ (fun w ↦ φ (G w)) :=
  fun z ↦ (hasDerivAt_linearMap_comp φ (hG z).hasFDerivAt.hasDerivAt).differentiableAt

/-- The sesquilinear testing functional `T ↦ ⟪u, toEuclideanCLM T v⟫_ℂ` as a complex-linear map
on `Matrix n n ℂ`. -/
noncomputable def matrixTestingLinearMap [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℂ n) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun T := inner ℂ u (toEuclideanCLM (𝕜 := ℂ) T v)
  map_add' S T := by simp [inner_add_right]
  map_smul' c T := by simp [inner_smul_right]

@[simp]
theorem matrixTestingLinearMap_apply [Fintype n] [DecidableEq n] (u v : EuclideanSpace ℂ n)
    (T : Matrix n n ℂ) :
    matrixTestingLinearMap u v T = inner ℂ u (toEuclideanCLM (𝕜 := ℂ) T v) :=
  rfl

/-- Norm bound for the testing functional `matrixTestingLinearMap u v T`:
`‖⟪u, T v⟫_ℂ‖ ≤ ‖T‖ * ‖u‖ * ‖v‖`. -/
theorem norm_matrixTestingLinearMap_le [Fintype n] [DecidableEq n] (u v : EuclideanSpace ℂ n)
    (T : Matrix n n ℂ) :
    ‖matrixTestingLinearMap u v T‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ := by
  rw [matrixTestingLinearMap_apply]
  calc
    ‖inner ℂ u (toEuclideanCLM (𝕜 := ℂ) T v)‖
      ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℂ) T v‖ := norm_inner_le_norm u _
    _ ≤ ‖u‖ * (‖toEuclideanCLM (𝕜 := ℂ) T‖ * ‖v‖) := by
      gcongr
      exact (toEuclideanCLM (𝕜 := ℂ) T).le_opNorm v
    _ = ‖T‖ * ‖u‖ * ‖v‖ := by
      rw [cstar_norm_def]
      ring

/-- If `‖⟪u, T v⟫_𝕜‖ ≤ C` (with `C ≥ 0`) for all unit vectors `u, v : EuclideanSpace 𝕜 n`, then
`‖T‖ ≤ C`. -/
theorem l2_opNorm_le_of_forall_unit_inner_le [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    {T : Matrix n n 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : EuclideanSpace 𝕜 n, ‖u‖ = 1 → ‖v‖ = 1 →
      ‖inner 𝕜 u (toEuclideanCLM (𝕜 := 𝕜) T v)‖ ≤ C) :
    ‖T‖ ≤ C := by
  rw [cstar_norm_def]
  refine (toEuclideanCLM (𝕜 := 𝕜) T).opNorm_le_bound hC fun v ↦ ?_
  let w := toEuclideanCLM (𝕜 := 𝕜) T v
  change ‖w‖ ≤ C * ‖v‖
  by_cases hv : v = 0
  · simp [w, hv]
  by_cases hw : w = 0
  · rw [hw, norm_zero]
    positivity
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u' : EuclideanSpace 𝕜 n := (‖w‖⁻¹ : 𝕜) • w
  let v' : EuclideanSpace 𝕜 n := (‖v‖⁻¹ : 𝕜) • v
  have hu' : ‖u'‖ = 1 := by
    simp [u', norm_smul, inv_mul_cancel₀ hwn.ne']
  have hv' : ‖v'‖ = 1 := by
    simp [v', norm_smul, inv_mul_cancel₀ hvn.ne']
  have hinner : ‖inner 𝕜 u' (toEuclideanCLM (𝕜 := 𝕜) T v')‖ = ‖w‖ / ‖v‖ := by
    have h1 : toEuclideanCLM (𝕜 := 𝕜) T v' = (‖v‖⁻¹ : 𝕜) • w := by
      simp [v', w]
    change ‖inner 𝕜 ((‖w‖⁻¹ : 𝕜) • w) (toEuclideanCLM (𝕜 := 𝕜) T v')‖ = ‖w‖ / ‖v‖
    rw [h1, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.conj_inv, RCLike.conj_ofReal, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hwn, abs_of_pos hvn, norm_pow]
    field_simp [hwn.ne', hvn.ne']
  rw [← div_le_iff₀ hvn, ← hinner]
  exact h u' v' hu' hv'

/-! #### Complexification of real matrices and Lemma A.3 -/

/-- Complexification of a real matrix `B : Matrix n n ℝ`, obtained by applying `Complex.ofReal`
entrywise. -/
def complexifyMatrix (B : Matrix n n ℝ) : Matrix n n ℂ :=
  B.map Complex.ofReal

theorem complexifyMatrix_def (B : Matrix n n ℝ) :
    complexifyMatrix B = B.map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem complexifyMatrix_apply (B : Matrix n n ℝ) (i j : n) :
    complexifyMatrix B i j = (B i j : ℂ) :=
  rfl

@[simp]
theorem complexifyMatrix_zero : complexifyMatrix (0 : Matrix n n ℝ) = 0 := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_one [DecidableEq n] : complexifyMatrix (1 : Matrix n n ℝ) = 1 := by
  ext i j
  simp only [complexifyMatrix_apply, Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem complexifyMatrix_add (A B : Matrix n n ℝ) :
    complexifyMatrix (A + B) = complexifyMatrix A + complexifyMatrix B := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_sub (A B : Matrix n n ℝ) :
    complexifyMatrix (A - B) = complexifyMatrix A - complexifyMatrix B := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_neg (A : Matrix n n ℝ) :
    complexifyMatrix (-A) = -complexifyMatrix A := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_mul [Fintype n] (A B : Matrix n n ℝ) :
    complexifyMatrix (A * B) = complexifyMatrix A * complexifyMatrix B := by
  ext i j
  simp [Matrix.mul_apply]

@[simp]
theorem complexifyMatrix_smul (c : ℝ) (A : Matrix n n ℝ) :
    complexifyMatrix (c • A) = (c : ℂ) • complexifyMatrix A := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_transpose (A : Matrix n n ℝ) :
    (complexifyMatrix A)ᵀ = complexifyMatrix Aᵀ := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_conjTranspose (A : Matrix n n ℝ) :
    (complexifyMatrix A)ᴴ = complexifyMatrix Aᵀ := by
  ext i j
  simp

@[simp]
theorem complexifyMatrix_star (A : Matrix n n ℝ) :
    star (complexifyMatrix A) = complexifyMatrix (star A) := by
  ext i j
  simp [star_eq_conjTranspose]

@[simp]
theorem complexifyMatrix_diagonal [DecidableEq n] (d : n → ℝ) :
    complexifyMatrix (diagonal d) = diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j
  simp only [complexifyMatrix_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

@[simp]
theorem complexifyMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ) :
    complexifyMatrix (∑ i ∈ s, f i) = ∑ i ∈ s, complexifyMatrix (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

@[simp]
theorem complexifyMatrix_prefixProd [Fintype n] [DecidableEq n] (G : ℕ → Matrix n n ℝ) (m : ℕ) :
    complexifyMatrix (prefixProd G m) = prefixProd (fun k ↦ complexifyMatrix (G k)) m := by
  induction m with
  | zero => simp
  | succ m ih => simp [prefixProd_succ, ih]

@[simp]
theorem complexifyMatrix_suffixProd [Fintype n] [DecidableEq n] (G : ℕ → Matrix n n ℝ) (m k : ℕ) :
    complexifyMatrix (suffixProd G m k) = suffixProd (fun j ↦ complexifyMatrix (G j)) m k := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp [suffixProd_succ_of_le _ hkm, ih]
    · simp [suffixProd_of_le _ (Nat.gt_of_not_le hkm)]

/-- If `U` is a real orthogonal matrix (`U ∈ Matrix.unitaryGroup n ℝ`), its complexification is a
complex unitary matrix (`complexifyMatrix U ∈ Matrix.unitaryGroup n ℂ`). -/
theorem mem_unitaryGroup_complexifyMatrix [Fintype n] [DecidableEq n] {U : Matrix n n ℝ}
    (hU : U ∈ Matrix.unitaryGroup n ℝ) :
    complexifyMatrix U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Unitary.mem_iff] at hU ⊢
  refine ⟨?_, ?_⟩
  · rw [complexifyMatrix_star, ← complexifyMatrix_mul, hU.1, complexifyMatrix_one]
  · rw [complexifyMatrix_star, ← complexifyMatrix_mul, hU.2, complexifyMatrix_one]

/-- Complexification preserves the L2 operator norm: `‖complexifyMatrix A‖ = ‖A‖`. -/
@[simp]
theorem norm_complexifyMatrix [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ‖complexifyMatrix A‖ = ‖A‖ := by
  have hsymm : ∀ M : Matrix n n ℝ, M.IsHermitian → ‖complexifyMatrix M‖ = ‖M‖ := by
    intro M hM
    let U := hM.eigenvectorUnitary
    have hU : complexifyMatrix (U : Matrix n n ℝ) ∈ Matrix.unitaryGroup n ℂ :=
      mem_unitaryGroup_complexifyMatrix U.2
    have hUstar : complexifyMatrix (star (U : Matrix n n ℝ)) ∈ Matrix.unitaryGroup n ℂ :=
      mem_unitaryGroup_complexifyMatrix (star U).2
    have hspec : M = (U : Matrix n n ℝ) * diagonal hM.eigenvalues * star (U : Matrix n n ℝ) :=
      hM.spectral_theorem
    have hspecC : complexifyMatrix M =
        complexifyMatrix (U : Matrix n n ℝ) *
          diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) *
          complexifyMatrix (star (U : Matrix n n ℝ)) := by
      conv_lhs => rw [hspec]
      simp
    rw [hspecC, CStarRing.norm_mul_mem_unitary _ hUstar,
      CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal,
      l2_opNorm_eq_norm_eigenvalues hM]
    simp [Pi.norm_def]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self,
    complexifyMatrix_star, ← complexifyMatrix_mul]
  exact hsymm (star A * A) (isHermitian_conjTranspose_mul_self A)

/-- **Complex interpolation of a positive contraction**: if `B` is a positive contraction
(`B.IsSymm`, `0 ≤ B ≤ 1`) and `z : ℂ` satisfies `‖z‖ ≤ 1`, then after complexification,
`‖complexifyMatrix B + z • (1 - complexifyMatrix B)‖ ≤ 1`. -/
theorem norm_complex_interp_le_one [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : IsPositiveContraction B) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖complexifyMatrix B + z • (1 - complexifyMatrix B)‖ ≤ 1 := by
  have hH : B.IsHermitian := hB.isHermitian
  let U := hH.eigenvectorUnitary
  let UC : Matrix n n ℂ := complexifyMatrix (U : Matrix n n ℝ)
  have hUC : UC ∈ Matrix.unitaryGroup n ℂ := mem_unitaryGroup_complexifyMatrix U.2
  have hUC_star : star UC ∈ Matrix.unitaryGroup n ℂ := Unitary.star_mem hUC
  have hB_diag : complexifyMatrix B =
      UC * diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star UC := by
    have hspec : B = (U : Matrix n n ℝ) * diagonal hH.eigenvalues * star (U : Matrix n n ℝ) :=
      hH.spectral_theorem
    conv_lhs => rw [hspec]
    simp [UC]
  have hinterp_diag :
      complexifyMatrix B + z • (1 - complexifyMatrix B) =
        UC * diagonal (fun i ↦ (hH.eigenvalues i : ℂ) + z * (1 - (hH.eigenvalues i : ℂ))) *
          star UC := by
    have hd : diagonal (fun i ↦ (hH.eigenvalues i : ℂ) + z * (1 - (hH.eigenvalues i : ℂ))) =
        diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) +
          z • (1 - diagonal (fun i ↦ (hH.eigenvalues i : ℂ))) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hd, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, mul_one, (Unitary.mem_iff.mp hUC).2, ← hB_diag]
  rw [hinterp_diag, CStarRing.norm_mul_mem_unitary _ hUC_star,
    CStarRing.norm_mem_unitary_mul _ hUC, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h0 : 0 ≤ hH.eigenvalues i := hB.eigenvalues_nonneg i
  have h1 : hH.eigenvalues i ≤ 1 := hB.eigenvalues_le_one i
  have h1_sub : 0 ≤ 1 - hH.eigenvalues i := sub_nonneg.mpr h1
  calc
    ‖(hH.eigenvalues i : ℂ) + z * (1 - (hH.eigenvalues i : ℂ))‖
      ≤ ‖(hH.eigenvalues i : ℂ)‖ + ‖z * (1 - (hH.eigenvalues i : ℂ))‖ := norm_add_le _ _
    _ = ‖(hH.eigenvalues i : ℂ)‖ + ‖z‖ * ‖((1 - hH.eigenvalues i : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.ofReal_sub, Complex.ofReal_one]
    _ = hH.eigenvalues i + ‖z‖ * (1 - hH.eigenvalues i) := by
      rw [Complex.norm_real, Real.norm_of_nonneg h0,
        Complex.norm_real, Real.norm_of_nonneg h1_sub]
    _ ≤ hH.eigenvalues i + 1 * (1 - hH.eigenvalues i) := by
      gcongr
    _ = 1 := by ring

end Papers.arxiv_2606_29593
