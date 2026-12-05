module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "An RDT based approach to
   large deviations of Wishart and Wigner matrices spectral edges", arXiv:2606.25501,
   https://arxiv.org/abs/2606.25501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Wishart and Wigner Ensembles, Spectral Edges, and Covariance Identities

Under standard Lean axioms, this module defines the Wishart Gram matrix `wishartMatrix A`,
the symmetrized Wigner matrix `wignerMatrix A`, and the finite-`n` scaled spectral-edge statistics
`xiPlusSph`, `xiMinusSph`, and `xiPlusWig`, establishes their variational and spectral identities
(including lower-edge negation symmetry and the `(eq:wiginteq1ab0)` extra-square-root
counterexample), and proves the Wishart and Wigner Gaussian process covariance identities used
for Slepian and Gordon comparisons.

## Main declarations

* `Papers.arxiv_2606_25501.wishartMatrix`, `Papers.arxiv_2606_25501.wishartGramSym`,
  `Papers.arxiv_2606_25501.wignerMatrix`.
* `Papers.arxiv_2606_25501.xiPlusSph`, `Papers.arxiv_2606_25501.xiMinusSph`,
  `Papers.arxiv_2606_25501.xiPlusWig`, with variational and eigenvalue identities,
  `Papers.arxiv_2606_25501.map_neg_stdGaussianMatrix`,
  `Papers.arxiv_2606_25501.xiPlusWig_neg`, and
  `Papers.arxiv_2606_25501.counterexample_eq_wiginteq1ab0_sqrt`.
* `Papers.arxiv_2606_25501.wishart_cov_sub_nonneg`,
  `Papers.arxiv_2606_25501.wishart_cov_same_row_eq`,
  `Papers.arxiv_2606_25501.wigner_cov_sub_nonneg`.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`, Section 2 and Section 3.

## Formalization Notes

* Equation `(eq:wiginteq1ab0)` writes `\xi^+_{wig}` as `\lim_{n \to \infty} n^{-1/2}
  \sqrt{\lambda_n(\bar{W})}` with an extraneous square root around the maximal Wigner eigenvalue
  (which can also be negative). See `counterexample_eq_wiginteq1ab0_sqrt`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25501

/-! ### 1. Ensembles and finite-n spectral edges -/

section Ensembles

/-- The Wishart Gram matrix `Aᵀ * A` associated with a real `m × n` matrix `A`. -/
@[expose] def wishartMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A

/-- Definitional unfolding of `wishartMatrix`. -/
theorem wishartMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    wishartMatrix A = Aᵀ * A := rfl

/-- `wishartMatrix` is continuous in `A`. -/
@[fun_prop]
theorem continuous_wishartMatrix (m n : ℕ) :
    Continuous (wishartMatrix (m := m) (n := n)) :=
  (continuous_id.matrix_transpose).matrix_mul continuous_id

/-- `wishartMatrix` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_wishartMatrix (m n : ℕ) :
    Measurable (wishartMatrix (m := m) (n := n)) :=
  (continuous_wishartMatrix m n).measurable

/-- Every Wishart matrix `Aᵀ * A` is Hermitian (symmetric). -/
theorem isHermitian_wishartMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (wishartMatrix A).IsHermitian := by
  rw [wishartMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self A

/-- Every Wishart matrix `Aᵀ * A` is positive semidefinite. -/
theorem posSemidef_wishartMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (wishartMatrix A).PosSemidef := by
  rw [wishartMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- The Wishart Gram matrix `Aᵀ * A` viewed in the submodule of real symmetric `n × n`
matrices. -/
@[expose] def wishartGramSym {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨wishartMatrix A, isHermitian_wishartMatrix A⟩

/-- Coercion of `wishartGramSym A` back to `Matrix (Fin n) (Fin n) ℝ` equals `wishartMatrix A`. -/
@[simp]
theorem coe_wishartGramSym {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (wishartGramSym A : Matrix (Fin n) (Fin n) ℝ) = wishartMatrix A := rfl

/-- `wishartGramSym` is continuous in `A`. -/
@[fun_prop]
theorem continuous_wishartGramSym (m n : ℕ) :
    Continuous (wishartGramSym (m := m) (n := n)) :=
  (continuous_wishartMatrix m n).subtype_mk _

/-- `wishartGramSym` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_wishartGramSym (m n : ℕ) :
    Measurable (wishartGramSym (m := m) (n := n)) :=
  (continuous_wishartGramSym m n).measurable

/-- The symmetrized Wigner matrix `(1 / 2) • (Aᵀ + A)` of a real `n × n` matrix `A`. -/
@[expose] def wignerMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (Aᵀ + A)

/-- Definitional unfolding of `wignerMatrix`. -/
theorem wignerMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    wignerMatrix A = (1 / 2 : ℝ) • (Aᵀ + A) := rfl

/-- `wignerMatrix` is continuous in `A`. -/
@[fun_prop]
theorem continuous_wignerMatrix (n : ℕ) :
    Continuous (wignerMatrix (n := n)) := by
  change Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ) • (Aᵀ + A)
  have hid : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A) := continuous_id
  have hc : Continuous (fun _ : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 2 : ℝ)) := continuous_const
  exact hc.smul (hid.matrix_transpose.add hid)

/-- `wignerMatrix` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_wignerMatrix (n : ℕ) :
    Measurable (wignerMatrix (n := n)) :=
  (continuous_wignerMatrix n).measurable

/-- Every symmetrized Wigner matrix `(1 / 2) • (Aᵀ + A)` is Hermitian (symmetric). -/
theorem isHermitian_wignerMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (wignerMatrix A).IsHermitian := by
  ext i j
  simp only [wignerMatrix_def, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, star_trivial, smul_eq_mul]
  ring

/-- The quadratic form of `wignerMatrix A` coincides with the quadratic form of `A`. -/
theorem inner_wignerMatrix_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = ⟪x, A.toEuclideanLin x⟫ := by
  have hT : ⟪x, Aᵀ.toEuclideanLin x⟫ = ⟪x, A.toEuclideanLin x⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [wignerMatrix_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hT]
  ring

private lemma sphere_nonempty_of_pos {d : ℕ} (hd : 0 < d) :
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

private lemma inner_toEuclideanLin_quad_eq_dot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp [Matrix.toLpLin_apply]

private lemma norm_sq_toEuclideanLin_eq_wishart_quad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ ((wishartMatrix A) *ᵥ x.ofLp) := by
  have hid : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (A.toEuclideanLin x) =
      A.toEuclideanLin x := by
    apply PiLp.ext fun i ↦ ?_
    simp [Matrix.toLpLin_apply]
  have h1 : ‖A.toEuclideanLin x‖ ^ 2 =
      ⟪A.toEuclideanLin x, (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (A.toEuclideanLin x)⟫ := by
    rw [hid, real_inner_self_eq_norm_sq]
  have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin m) (Fin m) ℝ) x
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at h2
  rw [h1, h2, inner_toEuclideanLin_quad_eq_dot, wishartMatrix_def]

private lemma opNorm_toEuclideanLin_eq_sSup {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ =
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r} := by
  let S : Set ℝ := {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r}
  obtain ⟨x₀, hx₀⟩ := sphere_nonempty_of_pos hn
  have hS_ne : S.Nonempty := ⟨‖A.toEuclideanLin x₀‖, x₀, hx₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, by
    rintro r ⟨x, hx, rfl⟩; simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun r ⟨x, hx, hr⟩ ↦ by
    rw [← hr]; simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x)
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (le_trans (norm_nonneg _)
    (le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩)) fun x hx ↦ le_csSup hS_bdd ⟨x, hx, rfl⟩

private lemma sSup_bilinear_eq_norm {m : ℕ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin m)) :
    sSup {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 ∧ ⟪y, v⟫ = r} = ‖v‖ := by
  let S : Set ℝ := {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 ∧ ⟪y, v⟫ = r}
  obtain ⟨y₀, hy₀⟩ := sphere_nonempty_of_pos hm
  have hS_bdd : BddAbove S := ⟨‖v‖, by
    rintro r ⟨y, hy, rfl⟩; simpa [hy] using real_inner_le_norm y v⟩
  refine le_antisymm (csSup_le ⟨⟪y₀, v⟫, y₀, hy₀, rfl⟩ fun r ⟨y, hy, hr⟩ ↦ by
    rw [← hr]; simpa [hy] using real_inner_le_norm y v) ?_
  by_cases hv : v = 0
  · subst hv
    rw [norm_zero]
    exact le_csSup hS_bdd ⟨y₀, hy₀, by simp⟩
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let y : EuclideanSpace ℝ (Fin m) := (‖v‖⁻¹) • v
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hv_pos.ne']
    have hin : ⟪y, v⟫ = ‖v‖ := by
      dsimp only [y]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      field_simp [hv_pos.ne']
    exact le_csSup hS_bdd ⟨y, hy, hin⟩

private lemma sSup_hermitian_quad_eq_eigenvalues₀ {n : ℕ} (hn : 0 < n)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) :
    sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ⟪x, H.toEuclideanLin x⟫ = r} =
      hH.eigenvalues₀ ⟨0, by simpa using hn⟩ := by
  let S : Set ℝ :=
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ⟪x, H.toEuclideanLin x⟫ = r}
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let j0 : Fin n := e idx0
  let b := hH.eigenvectorBasis
  let v0 : EuclideanSpace ℝ (Fin n) := b j0
  have hv0_norm : ‖v0‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j0
  have hmul_eig : ∀ i : Fin n, H.toEuclideanLin (b i) = hH.eigenvalues i • b i := fun i ↦ by
    apply PiLp.ext fun k ↦ ?_
    simpa [b, Matrix.toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis i) k
  have hv0_in : ⟪v0, H.toEuclideanLin v0⟫ = hH.eigenvalues₀ idx0 := by
    rw [hmul_eig j0, real_inner_smul_right, real_inner_self_eq_norm_sq, hv0_norm, one_pow, mul_one]
    exact hH.eigenvalues_apply_equivOfCardEq idx0
  have hle : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      ⟪x, H.toEuclideanLin x⟫ ≤ hH.eigenvalues₀ idx0 := fun x hx ↦ by
    have hnorm_sum : ∑ i : Fin n, (b.repr x i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq (b.repr x), LinearIsometryEquiv.norm_map b.repr x, hx,
        one_pow]
    have hrepr : ∀ i : Fin n, b.repr (H.toEuclideanLin x) i = hH.eigenvalues i * b.repr x i := by
      intro i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      nth_rw 1 [← hH.eq]
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        hmul_eig i, real_inner_smul_left]
    have hquad : ⟪x, H.toEuclideanLin x⟫ = ∑ i : Fin n, hH.eigenvalues i * (b.repr x i) ^ 2 := by
      rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr i]
      ring
    rw [hquad]
    calc ∑ i : Fin n, hH.eigenvalues i * (b.repr x i) ^ 2
        ≤ ∑ i : Fin n, hH.eigenvalues₀ idx0 * (b.repr x i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← e.apply_symm_apply i, hH.eigenvalues_apply_equivOfCardEq (e.symm i)]
          exact hH.eigenvalues₀_antitone (show idx0 ≤ e.symm i from Nat.zero_le _)
      _ = hH.eigenvalues₀ idx0 * ∑ i : Fin n, (b.repr x i) ^ 2 := by rw [← Finset.mul_sum]
      _ = hH.eigenvalues₀ idx0 := by rw [hnorm_sum, mul_one]
  refine le_antisymm (csSup_le ⟨_, v0, hv0_norm, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ hr ▸ hle x hx) ?_
  exact le_csSup ⟨hH.eigenvalues₀ idx0, fun r ⟨x, hx, hr⟩ ↦ hr ▸ hle x hx⟩ ⟨v0, hv0_norm, hv0_in⟩

/-- Scaled maximal singular value `n^{-1/2} ‖A‖_op` of a real `m × n` matrix `A`. -/
@[expose] def xiPlusSph (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ‖A.toEuclideanLin.toContinuousLinearMap‖

/-- Definitional unfolding of `xiPlusSph`. -/
theorem xiPlusSph_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiPlusSph m n A = (√(n : ℝ))⁻¹ * ‖A.toEuclideanLin.toContinuousLinearMap‖ := rfl

/-- `xiPlusSph` is always nonnegative. -/
theorem xiPlusSph_nonneg (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ xiPlusSph m n A := by
  rw [xiPlusSph_def]; positivity

/-- `xiPlusSph` is continuous in `A`. -/
@[fun_prop]
theorem continuous_xiPlusSph (m n : ℕ) :
    Continuous (xiPlusSph m n) := by
  let φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_const.mul (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ))

/-- `xiPlusSph` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_xiPlusSph (m n : ℕ) :
    Measurable (xiPlusSph m n) :=
  (continuous_xiPlusSph m n).measurable

/-- Bilinear variational formula for `xiPlusSph`:
`xiPlusSph m n A = (√n)⁻¹ * sup_{‖x‖=1, ‖y‖=1} ⟪y, A x⟫`. -/
theorem xiPlusSph_eq_sSup_bilinear {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    xiPlusSph m n A = (√(n : ℝ))⁻¹ *
      sSup {r : ℝ | ∃ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, A.toEuclideanLin x⟫ = r} := by
  rw [xiPlusSph_def, opNorm_toEuclideanLin_eq_sSup hn]
  congr 1
  let S₁ : Set ℝ :=
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r}
  let S₂ : Set ℝ := {r : ℝ | ∃ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪y, A.toEuclideanLin x⟫ = r}
  obtain ⟨x₀, hx₀⟩ := sphere_nonempty_of_pos hn
  obtain ⟨y₀, hy₀⟩ := sphere_nonempty_of_pos hm
  have hS₁_bdd : BddAbove S₁ := ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, by
    rintro r ⟨x, hx, rfl⟩; simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x⟩
  have hS₂_bdd : BddAbove S₂ := ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, by
    rintro r ⟨x, y, hx, hy, rfl⟩
    calc ⟪y, A.toEuclideanLin x⟫ ≤ ‖y‖ * ‖A.toEuclideanLin x‖ := real_inner_le_norm _ _
      _ ≤ 1 * (‖A.toEuclideanLin.toContinuousLinearMap‖ * 1) := by
          rw [hy]; gcongr; simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by ring⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, x₀, hx₀, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ ?_
    rw [← hr, ← sSup_bilinear_eq_norm hm (A.toEuclideanLin x)]
    exact csSup_le ⟨_, y₀, hy₀, rfl⟩ fun s ⟨y, hy, hs⟩ ↦ hs ▸ le_csSup hS₂_bdd ⟨x, y, hx, hy, rfl⟩
  · refine csSup_le ⟨_, x₀, y₀, hx₀, hy₀, rfl⟩ fun r ⟨x, y, hx, hy, hr⟩ ↦ ?_
    have hle : ⟪y, A.toEuclideanLin x⟫ ≤ ‖A.toEuclideanLin x‖ := by
      simpa [hy] using real_inner_le_norm y (A.toEuclideanLin x)
    exact hr ▸ hle.trans (le_csSup hS₁_bdd ⟨x, hx, rfl⟩)

/-- Norm variational formula for `xiPlusSph`:
`xiPlusSph m n A = (√n)⁻¹ * sup_{‖x‖=1} ‖A x‖`. -/
theorem xiPlusSph_eq_sSup_norm {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiPlusSph m n A = (√(n : ℝ))⁻¹ *
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r} := by
  rw [xiPlusSph_def, opNorm_toEuclideanLin_eq_sSup hn]

/-- Quadratic-form variational formula for `xiPlusSph`:
`xiPlusSph m n A = (√n)⁻¹ * sup_{‖x‖=1} √(xᵀ (Aᵀ A) x)`. -/
theorem xiPlusSph_eq_sSup_sqrt_quad {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiPlusSph m n A = (√(n : ℝ))⁻¹ *
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ = 1 ∧ √(x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp)) = r} := by
  rw [xiPlusSph_eq_sSup_norm hn A]
  congr 1
  refine congrArg sSup (Set.ext fun r ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
  rw [← wishartMatrix_def, ← norm_sq_toEuclideanLin_eq_wishart_quad, Real.sqrt_sq (norm_nonneg _)]

/-- Largest-eigenvalue characterization of `xiPlusSph`:
`xiPlusSph m n A = (√n)⁻¹ * √(λ_max(Aᵀ A))`. -/
theorem xiPlusSph_eq_sqrt_eigenvalues₀ {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiPlusSph m n A = (√(n : ℝ))⁻¹ *
      √((isHermitian_wishartMatrix A).eigenvalues₀ ⟨0, by simpa using hn⟩) := by
  rw [xiPlusSph_def]
  congr 1
  have h1 : ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
      (isHermitian_wishartMatrix A).eigenvalues₀ ⟨0, by simpa using hn⟩ := by
    rw [← sSup_hermitian_quad_eq_eigenvalues₀ hn (wishartMatrix A) (isHermitian_wishartMatrix A)]
    have hop := opNorm_toEuclideanLin_eq_sSup hn A
    let S₁ : Set ℝ :=
      {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r}
    let S₂ : Set ℝ :=
      {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ = 1 ∧ ⟪x, (wishartMatrix A).toEuclideanLin x⟫ = r}
    have hS_eq : ∀ x : EuclideanSpace ℝ (Fin n),
        ⟪x, (wishartMatrix A).toEuclideanLin x⟫ = ‖A.toEuclideanLin x‖ ^ 2 := fun x ↦ by
      rw [norm_sq_toEuclideanLin_eq_wishart_quad, inner_toEuclideanLin_quad_eq_dot]
    obtain ⟨x₀, hx₀⟩ := sphere_nonempty_of_pos hn
    have hS₁_bdd : BddAbove S₁ := ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, by
      rintro r ⟨x, hx, rfl⟩
      simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x⟩
    have hS₂_bdd : BddAbove S₂ := ⟨‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2, by
      rintro r ⟨x, hx, rfl⟩; rw [hS_eq]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x) 2⟩
    refine le_antisymm ?_ (csSup_le ⟨_, x₀, hx₀, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ by
      rw [← hr, hS_eq x]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x) 2)
    rw [hop]
    have hs1_nn : 0 ≤ sSup S₁ := le_trans (norm_nonneg _) (le_csSup hS₁_bdd ⟨x₀, hx₀, rfl⟩)
    have hs2_nn : 0 ≤ sSup S₂ :=
      le_trans (by rw [hS_eq]; exact sq_nonneg _) (le_csSup hS₂_bdd ⟨x₀, hx₀, rfl⟩)
    have hsq : sSup S₁ ≤ √(sSup S₂) := csSup_le ⟨_, x₀, hx₀, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ by
      rw [← hr, ← Real.sqrt_sq (norm_nonneg _), ← hS_eq x]
      exact Real.sqrt_le_sqrt (le_csSup hS₂_bdd ⟨x, hx, rfl⟩)
    exact (pow_le_pow_left₀ hs1_nn hsq 2).trans_eq (Real.sq_sqrt hs2_nn)
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

/-- Scaled minimal singular value `n^{-1/2} √(λ_min(Aᵀ A))` of a real `m × n` matrix `A`. -/
@[expose] def xiMinusSph (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * √(TauCeti.Probability.wishartMinEigenvalue (wishartGramSym A))

/-- Definitional unfolding of `xiMinusSph`. -/
theorem xiMinusSph_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiMinusSph m n A =
      (√(n : ℝ))⁻¹ * √(TauCeti.Probability.wishartMinEigenvalue (wishartGramSym A)) := rfl

/-- `xiMinusSph` is always nonnegative. -/
theorem xiMinusSph_nonneg (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ xiMinusSph m n A := by
  rw [xiMinusSph_def]; positivity

/-- `xiMinusSph` is continuous in `A`. -/
@[fun_prop]
theorem continuous_xiMinusSph (m n : ℕ) :
    Continuous (xiMinusSph m n) :=
  continuous_const.mul
    (Real.continuous_sqrt.comp ((continuous_wishartMinEigenvalue n).comp
      (continuous_wishartGramSym m n)))

/-- `xiMinusSph` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_xiMinusSph (m n : ℕ) :
    Measurable (xiMinusSph m n) :=
  (continuous_xiMinusSph m n).measurable

private lemma toLp_norm_eq_one_of_dot_eq_one {k : ℕ} {v : Fin k → ℝ} (hv : v ⬝ᵥ v = 1) :
    ‖WithLp.toLp 2 v‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [dotProduct, sq] using hv
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

private lemma wishartMinEigenvalue_gram_witness {m k : ℕ}
    (A : Matrix (Fin m) (Fin (k + 1)) ℝ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin (k + 1)), ‖x₀‖ = 1 ∧
      ‖A.toEuclideanLin x₀‖ ^ 2 =
        TauCeti.Probability.wishartMinEigenvalue (wishartGramSym A) := by
  obtain ⟨v0, hv0_dot, hv0_eig⟩ := exists_unit_eigenvector_wishartMinEigenvalue (wishartGramSym A)
  refine ⟨WithLp.toLp 2 v0, toLp_norm_eq_one_of_dot_eq_one hv0_dot, ?_⟩
  rw [norm_sq_toEuclideanLin_eq_wishart_quad]
  change v0 ⬝ᵥ ((wishartGramSym A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ v0) = _
  rw [hv0_eig, dotProduct_smul, smul_eq_mul, hv0_dot, mul_one]

/-- Minimal singular value is bounded above by maximal singular value for `0 < n`. -/
theorem xiMinusSph_le_xiPlusSph {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiMinusSph m n A ≤ xiPlusSph m n A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [xiMinusSph_def, xiPlusSph_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨x0, hx0_norm, hx0_val⟩ := wishartMinEigenvalue_gram_witness A
  rw [← hx0_val, Real.sqrt_sq (norm_nonneg _)]
  simpa [hx0_norm] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x0

/-- Norm variational formula for `xiMinusSph`:
`xiMinusSph m n A = (√n)⁻¹ * inf_{‖x‖=1} ‖A x‖`. -/
theorem xiMinusSph_eq_sInf_norm {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiMinusSph m n A = (√(n : ℝ))⁻¹ *
      sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [xiMinusSph_def]
  congr 1
  obtain ⟨x0, hx0_norm, hx0_val⟩ := wishartMinEigenvalue_gram_witness A
  let S₂ : Set ℝ :=
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 ∧ ‖A.toEuclideanLin x‖ = r}
  have hS₂_bdd : BddBelow S₂ := ⟨0, by rintro r ⟨x, _, rfl⟩; exact norm_nonneg _⟩
  have hs₂_nn : 0 ≤ sInf S₂ := le_csInf ⟨_, x0, hx0_norm, rfl⟩ fun r ⟨x, _, hr⟩ ↦ hr ▸ norm_nonneg _
  have hmin_le : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ = 1 →
      TauCeti.Probability.wishartMinEigenvalue (wishartGramSym A) ≤ ‖A.toEuclideanLin x‖ ^ 2 := by
    intro x hx
    rw [norm_sq_toEuclideanLin_eq_wishart_quad]
    have hxx : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      simpa [dotProduct, sq, EuclideanSpace.real_norm_sq_eq] using
        (EuclideanSpace.real_norm_sq_eq x).symm.trans (by rw [hx, one_pow])
    simpa [hxx, coe_wishartGramSym] using
      wishartMinEigenvalue_mul_dotProduct_le (wishartGramSym A) x.ofLp
  refine le_antisymm (le_csInf ⟨_, x0, hx0_norm, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ by
    rw [← hr, ← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hmin_le x hx)) ?_
  refine Real.le_sqrt_of_sq_le ?_
  calc sInf S₂ ^ 2 ≤ ‖A.toEuclideanLin x0‖ ^ 2 :=
        pow_le_pow_left₀ hs₂_nn (csInf_le hS₂_bdd ⟨x0, hx0_norm, rfl⟩) 2
    _ = TauCeti.Probability.wishartMinEigenvalue (wishartGramSym A) := hx0_val

/-- Bilinear min-max variational formula for `xiMinusSph`:
`xiMinusSph m n A = (√n)⁻¹ * inf_{‖x‖=1} sup_{‖y‖=1} ⟪y, A x⟫`. -/
theorem xiMinusSph_eq_sInf_sSup_bilinear {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    xiMinusSph m n A = (√(n : ℝ))⁻¹ *
      sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧
        sSup {s : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 ∧
          ⟪y, A.toEuclideanLin x⟫ = s} = r} := by
  rw [xiMinusSph_eq_sInf_norm hn A]
  congr 1
  refine congrArg sInf (Set.ext fun r ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
  rw [sSup_bilinear_eq_norm hm (A.toEuclideanLin x)]

/-- Quadratic-form variational formula for `xiMinusSph`:
`xiMinusSph m n A = (√n)⁻¹ * inf_{‖x‖=1} √(xᵀ (Aᵀ A) x)`. -/
theorem xiMinusSph_eq_sInf_sqrt_quad {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    xiMinusSph m n A = (√(n : ℝ))⁻¹ *
      sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ = 1 ∧ √(x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp)) = r} := by
  rw [xiMinusSph_eq_sInf_norm hn A]
  congr 1
  refine congrArg sInf (Set.ext fun r ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
  rw [← wishartMatrix_def, ← norm_sq_toEuclideanLin_eq_wishart_quad, Real.sqrt_sq (norm_nonneg _)]

/-- Scaled maximal eigenvalue `n^{-1/2} λ_max(wignerMatrix A)` of the symmetrized Wigner
matrix `(1 / 2) • (Aᵀ + A)` (defined as `0` at `n = 0`). -/
@[expose] def xiPlusWig (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    (√(n : ℝ))⁻¹ * (isHermitian_wignerMatrix A).eigenvalues₀ ⟨0, by simpa using hn⟩
  else 0

/-- Definitional unfolding of `xiPlusWig` for `0 < n`. -/
theorem xiPlusWig_def {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    xiPlusWig n A =
      (√(n : ℝ))⁻¹ * (isHermitian_wignerMatrix A).eigenvalues₀ ⟨0, by simpa using hn⟩ :=
  dite_eq_left hn

/-- At `n = 0`, `xiPlusWig` vanishes. -/
@[simp]
theorem xiPlusWig_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : xiPlusWig 0 A = 0 :=
  dite_eq_right (Nat.lt_irrefl 0)

/-- `xiPlusWig` is continuous in `A`. -/
@[fun_prop]
theorem continuous_xiPlusWig (n : ℕ) : Continuous (xiPlusWig n) := by
  by_cases hn : 0 < n
  · have hfun : xiPlusWig n = fun A : Matrix (Fin n) (Fin n) ℝ ↦
        (√(n : ℝ))⁻¹ * (isHermitian_wignerMatrix A).eigenvalues₀ ⟨0, by simpa using hn⟩ :=
      funext fun A ↦ dite_eq_left hn
    rw [hfun]
    exact continuous_const.mul ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      ((continuous_wignerMatrix n).subtype_mk fun A ↦ isHermitian_wignerMatrix A)))
  · have hfun : xiPlusWig n = fun _ ↦ 0 := funext fun A ↦ dite_eq_right hn
    rw [hfun]; exact continuous_const

/-- `xiPlusWig` is Borel measurable in `A`. -/
@[fun_prop]
theorem measurable_xiPlusWig (n : ℕ) : Measurable (xiPlusWig n) :=
  (continuous_xiPlusWig n).measurable

/-- Rayleigh variational formula for `xiPlusWig` via `wignerMatrix`:
`xiPlusWig n A = (√n)⁻¹ * sup_{‖x‖=1} ⟪x, (wignerMatrix A) x⟫`. -/
theorem xiPlusWig_eq_sSup_wigner {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    xiPlusWig n A = (√(n : ℝ))⁻¹ *
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ = 1 ∧ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = r} := by
  rw [xiPlusWig_def hn A,
    sSup_hermitian_quad_eq_eigenvalues₀ hn (wignerMatrix A) (isHermitian_wignerMatrix A)]

/-- Rayleigh variational formula for `xiPlusWig` via `A`:
`xiPlusWig n A = (√n)⁻¹ * sup_{‖x‖=1} ⟪x, A x⟫`. -/
theorem xiPlusWig_eq_sSup_quad {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    xiPlusWig n A = (√(n : ℝ))⁻¹ *
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ⟪x, A.toEuclideanLin x⟫ = r} := by
  rw [xiPlusWig_eq_sSup_wigner hn A]
  congr 1
  refine congrArg sSup (Set.ext fun r ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
  rw [inner_wignerMatrix_toEuclideanLin]

/-- `|xiPlusWig n A| ≤ xiPlusSph n n A` for all `n` and `A`. -/
theorem abs_xiPlusWig_le_xiPlusSph (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    |xiPlusWig n A| ≤ xiPlusSph n n A := by
  by_cases hn : 0 < n
  · rw [xiPlusWig_eq_sSup_quad hn A, xiPlusSph_def, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let S : Set ℝ :=
      {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ⟪x, A.toEuclideanLin x⟫ = r}
    obtain ⟨x₀, hx₀⟩ := sphere_nonempty_of_pos hn
    have hS_bdd : BddAbove S := ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, by
      rintro r ⟨x, hx, rfl⟩
      exact (le_abs_self _).trans ((abs_real_inner_le_norm x _).trans (by
        simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x))⟩
    refine abs_le.mpr ⟨?_, csSup_le ⟨_, x₀, hx₀, rfl⟩ fun r ⟨x, hx, hr⟩ ↦ by
      rw [← hr]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm x _).trans (by
        simpa [hx] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x))⟩
    calc -‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ⟪x₀, A.toEuclideanLin x₀⟫ :=
          (abs_le.mp ((abs_real_inner_le_norm x₀ (A.toEuclideanLin x₀)).trans (by
            simpa [hx₀] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x₀))).1
      _ ≤ sSup S := le_csSup hS_bdd ⟨x₀, hx₀, rfl⟩
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    simp [xiPlusWig_zero, xiPlusSph_nonneg]

/-- Sign-flip invariance of `stdGaussianMatrix m n`. -/
theorem map_neg_stdGaussianMatrix (m n : ℕ) :
    (stdGaussianMatrix m n).map (-·) = stdGaussianMatrix m n := by
  have h := scaledGaussianMatrix_neg m n 1
  rw [scaledGaussianMatrix_one, scaledGaussianMatrix_def] at h
  simpa only [neg_one_smul] using h

/-- Lower spectral-edge negation symmetry for `xiPlusWig`:
`xiPlusWig n (-A) = -((√n)⁻¹ * inf_{‖x‖=1} ⟪x, (wignerMatrix A) x⟫)`. -/
theorem xiPlusWig_neg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    xiPlusWig n (-A) = -((√(n : ℝ))⁻¹ *
      sInf {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
        ‖x‖ = 1 ∧ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = r}) := by
  rw [xiPlusWig_eq_sSup_wigner hn (-A), ← mul_neg]
  congr 1
  let S : Set ℝ :=
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧ ⟪x, (wignerMatrix A).toEuclideanLin x⟫ = r}
  let Sn : Set ℝ :=
    {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ = 1 ∧ ⟪x, (wignerMatrix (-A)).toEuclideanLin x⟫ = r}
  have hSn_eq : Sn = Neg.neg '' S := by
    ext r
    simp only [Sn, S, Set.mem_image, Set.mem_ofPred_eq]
    have hwneg : wignerMatrix (-A) = -wignerMatrix A := by
      ext i j
      simp only [wignerMatrix_def, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      ring
    refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨⟪x, (wignerMatrix A).toEuclideanLin x⟫, ⟨x, hx, rfl⟩, ?_⟩,
      fun ⟨s, ⟨x, hx, hs⟩, hr⟩ ↦ ⟨x, hx, ?_⟩⟩
    · rw [← hr, hwneg, map_neg, LinearMap.neg_apply, inner_neg_right]
    · rw [← hr, ← hs, hwneg, map_neg, LinearMap.neg_apply, inner_neg_right]
  change sSup Sn = -sInf S
  rw [hSn_eq, Set.image_neg_eq_neg, sSup_neg]

/-- Source erratum counterexample for the extra square root on `\lambda_n(\bar{W})`:
at `n = 2` and `A₁ = 4 • 1`, `(√2)⁻¹ * √(λ_max(wignerMatrix A₁)) ≠ xiPlusWig 2 A₁`,
and at `A₂ = -1`, `xiPlusWig 2 A₂ < 0`. -/
theorem counterexample_eq_wiginteq1ab0_sqrt :
    (√(2 : ℝ))⁻¹ * √((isHermitian_wignerMatrix ((4 : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))).eigenvalues₀ ⟨0, by simp⟩) ≠
      xiPlusWig 2 ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      xiPlusWig 2 (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) < 0 := by
  have hval (c : ℝ) :
      (isHermitian_wignerMatrix (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).eigenvalues₀
        ⟨0, by simp⟩ = c := by
    rw [← sSup_hermitian_quad_eq_eigenvalues₀ (by norm_num : 0 < 2)
      (wignerMatrix (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (isHermitian_wignerMatrix _)]
    have hconst (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1) :
        ⟪x, (wignerMatrix (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).toEuclideanLin x⟫ = c := by
      rw [inner_wignerMatrix_toEuclideanLin]
      have hlin : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin x = c • x := by
        apply PiLp.ext fun i ↦ ?_
        simp
      rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
    have hS : {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 ∧
        ⟪x, (wignerMatrix (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))).toEuclideanLin x⟫ = r} = {c} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hr⟩ ↦ hr ▸ hconst x hx, fun hr ↦ by
        obtain ⟨x₀, hx₀⟩ := sphere_nonempty_of_pos (by norm_num : 0 < 2)
        exact ⟨x₀, hx₀, hr ▸ hconst x₀ hx₀⟩⟩
    rw [hS, csSup_singleton]
  have h1 := hval 4
  have h2 : (isHermitian_wignerMatrix (-(1 : Matrix (Fin 2) (Fin 2) ℝ))).eigenvalues₀
      ⟨0, by simp⟩ = -1 := by simpa only [neg_one_smul] using hval (-1)
  refine ⟨?_, ?_⟩
  · rw [xiPlusWig_def (by norm_num : 0 < 2), h1,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    intro heq
    have := mul_left_cancel₀ (by positivity : (√(2 : ℝ))⁻¹ ≠ 0) heq
    norm_num at this
  · rw [xiPlusWig_def (by norm_num : 0 < 2), h2]
    have hpos : 0 < (√(2 : ℝ))⁻¹ := by positivity
    nlinarith

end Ensembles

/-! ### 2. Process covariance identities -/

section ProcessCovariances

/-- Off-diagonal covariance comparison for the Wishart processes on unit spheres:
`⟪y₁, y₂⟫ + ⟪x₁, x₂⟫ ≤ ⟪x₁, x₂⟫ * ⟪y₁, y₂⟫ + 1` whenever `‖x₁‖ = ‖x₂‖ = ‖y₁‖ = ‖y₂‖ = 1`. -/
theorem wishart_cov_sub_nonneg {n m : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1)
    (hy₁ : ‖y₁‖ = 1) (hy₂ : ‖y₂‖ = 1) :
    ⟪y₁, y₂⟫ + ⟪x₁, x₂⟫ ≤ ⟪x₁, x₂⟫ * ⟪y₁, y₂⟫ + 1 := by
  have h1 : ⟪x₁, x₂⟫ ≤ 1 := by simpa [hx₁, hx₂] using real_inner_le_norm x₁ x₂
  have h2 : ⟪y₁, y₂⟫ ≤ 1 := by simpa [hy₁, hy₂] using real_inner_le_norm y₁ y₂
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Same-row and diagonal covariance equality for the Wishart comparison processes:
`⟪x, x⟫ * ⟪y₁, y₂⟫ + 1 = ⟪y₁, y₂⟫ + ⟪x, x⟫` whenever `‖x‖ = 1`. -/
theorem wishart_cov_same_row_eq {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (y₁ y₂ : EuclideanSpace ℝ (Fin m)) :
    ⟪x, x⟫ * ⟪y₁, y₂⟫ + 1 = ⟪y₁, y₂⟫ + ⟪x, x⟫ := by
  rw [real_inner_self_eq_norm_sq, hx]; ring

/-- Covariance comparison (both diagonal equality and off-diagonal inequality) for the Wigner
processes on the unit sphere: `2 * ⟪x₁, x₂⟫ ≤ ⟪x₁, x₂⟫ ^ 2 + 1`, with equality on the diagonal
`‖x‖ = 1`. -/
theorem wigner_cov_sub_nonneg {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    2 * ⟪x₁, x₂⟫ ≤ ⟪x₁, x₂⟫ ^ 2 + 1 := by
  nlinarith [sq_nonneg (1 - ⟪x₁, x₂⟫)]

end ProcessCovariances

end Papers.arxiv_2606_25501
