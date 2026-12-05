module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant-Power Ratios for Finite Vector Sequences

This module formalizes the determinant-power ratio $R_{\mathcal U, v}^{(p)}[a, b]$ from Section 1.2
of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums* (`arXiv:2608.24081`):

1. **Full and projected absolute determinants** (`fullAbsDet`, `projAbsDet`): permutation
   invariance, basis-independence over arbitrary orthonormal bases of `(ℝ ∙ v)ᗮ`
   (`projAbsDet_eq_of_orthonormalBasis`), equivalence with the augmented determinant appending `v`
   (`projAbsDet_eq_fullAbsDet_snoc`), and orthogonal equivariance (`projAbsDet_map_orth`).
2. **Determinant-power sums and ratios** (`determinantNum`, `determinantDen`,
   `determinantRatioOn`, `indexSlice`, `determinantRatio`): nonnegativity, empty-slice vanishing,
   orthogonal invariance, and invertible-linear-map invariance fixing `v`.

## Main declarations

- `Papers.arxiv_2608_24081.fullAbsDet`, `Papers.arxiv_2608_24081.projAbsDet`
- `Papers.arxiv_2608_24081.projAbsDet_eq_of_orthonormalBasis`,
  `Papers.arxiv_2608_24081.projAbsDet_eq_fullAbsDet_snoc`
- `Papers.arxiv_2608_24081.determinantNum`, `Papers.arxiv_2608_24081.determinantDen`,
  `Papers.arxiv_2608_24081.determinantRatioOn`, `Papers.arxiv_2608_24081.indexSlice`,
  `Papers.arxiv_2608_24081.determinantRatio`
- `Papers.arxiv_2608_24081.determinantRatio_map_orth`,
  `Papers.arxiv_2608_24081.determinantRatio_map_linearEquiv`

## Source correspondence

- Section 1.2 (L224–238): `fullAbsDet`, `projAbsDet`, `determinantNum`, `determinantDen`,
  `determinantRatioOn`, `determinantRatio`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Module
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_24081

section DeterminantRatio

/-- Absolute determinant $|\det(w_0, \dots, w_{n-1})|$ of an $n$-tuple of vectors in
`EuclideanSpace ℝ (Fin n)`. -/
def fullAbsDet {n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  |(Matrix.of fun i j : Fin n ↦ w j i).det|

/-- Definitional unfolding of `fullAbsDet`. -/
theorem fullAbsDet_def {n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    fullAbsDet w = |(Matrix.of fun i j : Fin n ↦ w j i).det| := by rfl

/-- Nonnegativity of `fullAbsDet`. -/
theorem fullAbsDet_nonneg {n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    0 ≤ fullAbsDet w := abs_nonneg _

/-- Permuting the vector tuple preserves `fullAbsDet`. -/
theorem fullAbsDet_comp_equiv {n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin n))
    (e : Fin n ≃ Fin n) : fullAbsDet (w ∘ e) = fullAbsDet w := by
  rw [fullAbsDet_def, fullAbsDet_def]
  exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin n)) e
    (Matrix.of fun i j : Fin n ↦ w j i)

private lemma fullAbsDet_map_linearMap {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    fullAbsDet (fun j ↦ T (w j)) =
      |(LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis T).det| * fullAbsDet w := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ w j i
  let MT : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis T
  have hprod : (Matrix.of fun i j ↦ (T (w j)) i) = MT * M := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    have hmv := congrArg (fun v ↦ v i)
      (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis T (w j))
    have hl : b.toBasis.repr (T (w j)) i = (T (w j)) i := by
      rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hl] at hmv
    rw [← hmv, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change MT i k * b.toBasis.repr (w j) k = MT i k * M k j
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rfl
  rw [fullAbsDet_def, fullAbsDet_def, hprod, Matrix.det_mul, abs_mul]

/-- Orthogonal transformations preserve `fullAbsDet`. -/
theorem fullAbsDet_map_orth {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    fullAbsDet (fun j ↦ Q (w j)) = fullAbsDet w := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let MQ : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis Q.toLinearMap
  have hMQ : |MQ.det| = 1 := by
    have hunit := LinearIsometryEquiv.toMatrix_mem_unitaryGroup Q b b
    have hmul : MQ.det * MQ.det = 1 := by
      simpa only [star_trivial] using (Matrix.det_of_mem_unitary hunit).2
    have hsq : |MQ.det| * |MQ.det| = 1 := by rw [← abs_mul, hmul, abs_one]
    nlinarith [abs_nonneg MQ.det]
  have hQ : (fun j ↦ Q (w j)) = fun j ↦ Q.toLinearMap (w j) := rfl
  rw [hQ, fullAbsDet_map_linearMap Q.toLinearMap w]
  change |MQ.det| * fullAbsDet w = fullAbsDet w
  rw [hMQ, one_mul]

/-- Absolute determinant $|\det(P_{v^\perp} w_0, \dots, P_{v^\perp} w_{n-2})|$ computed in the
canonical orthonormal basis of `(ℝ ∙ v)ᗮ` (vanishing when `v = 0`). -/
def projAbsDet {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (w : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hv : v = 0 then 0
  else
    have h1 : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact hv (Subsingleton.elim v 0)
    have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n - 1) hv
    |(Matrix.of fun i j : Fin (n - 1) ↦
        b.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j),
          Submodule.starProjection_apply_mem _ (w j)⟩ i).det|

/-- Nonnegativity of `projAbsDet`. -/
theorem projAbsDet_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (w : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ projAbsDet v w := by
  rw [projAbsDet]
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

/-- Any orthonormal basis `b` of `(ℝ ∙ v)ᗮ` computes the exact same `projAbsDet v w`. -/
theorem projAbsDet_eq_of_orthonormalBasis {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ v)ᗮ)
    (w : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    projAbsDet v w =
      |(Matrix.of fun i j : Fin (n - 1) ↦
          b.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j),
            Submodule.starProjection_apply_mem _ (w j)⟩ i).det| := by
  have h1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    exact hv (Subsingleton.elim v 0)
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let b₀ := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n - 1) hv
  have hdef : projAbsDet v w =
      |(Matrix.of fun i j : Fin (n - 1) ↦
          b₀.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j),
            Submodule.starProjection_apply_mem _ (w j)⟩ i).det| := by
    simp [projAbsDet, hv, b₀]
  rw [hdef]
  let Pmat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := b.toBasis.toMatrix b₀.toBasis
  have hmul : (Matrix.of fun i j : Fin (n - 1) ↦
        b.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j),
          Submodule.starProjection_apply_mem _ (w j)⟩ i) =
      Pmat * Matrix.of fun i j : Fin (n - 1) ↦
        b₀.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j),
          Submodule.starProjection_apply_mem _ (w j)⟩ i := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    set p : (ℝ ∙ v)ᗮ :=
      ⟨(ℝ ∙ v)ᗮ.starProjection (w j), Submodule.starProjection_apply_mem _ (w j)⟩
    have hmv := congrArg (fun u ↦ u i)
      (LinearMap.toMatrix_mulVec_repr b₀.toBasis b.toBasis LinearMap.id p)
    have hP_eq : LinearMap.toMatrix b₀.toBasis b.toBasis LinearMap.id = Pmat := by
      ext r s
      simp [Pmat, LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    rw [hP_eq, Matrix.mulVec, dotProduct, OrthonormalBasis.coe_toBasis_repr_apply] at hmv
    simp only [LinearMap.id_apply] at hmv
    change (b.repr p) i = ∑ k, Pmat i k * (b₀.repr p) k
    rw [← hmv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
  have hdetP : |Pmat.det| = 1 := by
    have hdet_eq : Pmat.det = b.toBasis.det b₀ :=
      (Basis.det_apply b.toBasis b₀).symm
    rw [hdet_eq]
    rcases b.det_to_matrix_orthonormalBasis_real b₀ with h | h <;> simp [h]
  rw [hmul, Matrix.det_mul, abs_mul, hdetP, one_mul]

/-- For a unit vector `v` in `ℝ^n` (`1 ≤ n`), `projAbsDet v w` equals the full $n$-dimensional
absolute determinant obtained by appending `v` as the final column. -/
theorem projAbsDet_eq_fullAbsDet_snoc {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (w : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    projAbsDet v w =
      fullAbsDet (fun j : Fin n ↦
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) w v)
          (Fin.cast (by omega : n = (n - 1) + 1) j)) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n - 1) hv0
  rw [projAbsDet_eq_of_orthonormalBasis hv0 b w, fullAbsDet_def]
  let idx : Fin (n - 1) ⊕ Unit ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun _ ↦ ⟨n - 1, by omega⟩)
      invFun := fun k ↦ if h : k.1 < n - 1 then Sum.inl ⟨k.1, h⟩ else Sum.inr ()
      left_inv := fun s ↦ by
        rcases s with i | ⟨⟩
        · simp [i.2]
        · simp
      right_inv := fun k ↦ by
        ext; by_cases h : k.1 < n - 1
        · simp [h]
        · have hk : k.1 = n - 1 := by omega
          simp [hk] }
  let Bvec : Fin (n - 1) ⊕ Unit → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i ↦ (b i : EuclideanSpace ℝ (Fin n))) (fun _ ↦ v)
  have hBon : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · have hij := orthonormal_iff_ite.mp b.orthonormal i j
      simpa [Bvec] using hij
    · simp only [Bvec, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
    · simp only [Bvec, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).2
    · simp only [Bvec, Sum.elim_inr, ↓reduceIte, real_inner_self_eq_norm_sq, hv, one_pow]
  let B : OrthonormalBasis (Fin (n - 1) ⊕ Unit) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hBon (ge_of_eq (hBon.linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, finrank_euclideanSpace_fin]
      omega)))
  let cols : Fin (n - 1) ⊕ Unit → EuclideanSpace ℝ (Fin n) := Sum.elim w (fun _ ↦ v)
  let Mb : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j ↦
      b.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j), Submodule.starProjection_apply_mem _ (w j)⟩ i
  let G : Matrix (Fin (n - 1) ⊕ Unit) (Fin (n - 1) ⊕ Unit) ℝ :=
    Matrix.of fun p q ↦ ⟪B p, cols q⟫
  have hG_block : G = Matrix.fromBlocks Mb 0
      (Matrix.of fun _ j ↦ ⟪v, w j⟫) (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [G, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, B, OrthonormalBasis.coe_mk,
        Bvec, Sum.elim_inl, cols, Mb, OrthonormalBasis.repr_apply_apply]
      rw [Submodule.coe_inner]
      conv_rhs =>
        rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (b i).2, real_inner_comm]
    · simp only [G, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, B,
        OrthonormalBasis.coe_mk, Bvec, Sum.elim_inl, cols, Sum.elim_inr]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2
    · simp [G, B, OrthonormalBasis.coe_mk, Bvec, cols]
    · simp [G, B, OrthonormalBasis.coe_mk, Bvec, cols, hv]
  have hG_det : G.det = Mb.det := by
    rw [hG_block, Matrix.det_fromBlocks_zero₁₂]
    have h1 : (Matrix.of fun (_ _ : Unit) ↦ (1 : ℝ)).det = 1 := by
      simp [Matrix.det_unique]
    rw [h1, mul_one]
  let Bstd : OrthonormalBasis (Fin (n - 1) ⊕ Unit) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).reindex idx.symm
  let Wstd : Matrix (Fin (n - 1) ⊕ Unit) (Fin (n - 1) ⊕ Unit) ℝ :=
    Matrix.of fun p q ↦ ⟪Bstd p, cols q⟫
  let Qmat : Matrix (Fin (n - 1) ⊕ Unit) (Fin (n - 1) ⊕ Unit) ℝ :=
    B.toBasis.toMatrix Bstd.toBasis
  have hG_eq : G = Qmat * Wstd := by
    ext p q
    rw [Matrix.mul_apply]
    change ⟪B p, cols q⟫ = ∑ k, Qmat p k * Wstd k q
    have hcol : cols q = ∑ k : Fin (n - 1) ⊕ Unit, ⟪Bstd k, cols q⟫ • Bstd k := by
      simpa [OrthonormalBasis.repr_apply_apply] using (Bstd.sum_repr' (cols q)).symm
    conv_lhs => rw [hcol, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Qmat, Wstd]
    rw [real_inner_smul_right, mul_comm, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    rfl
  have hQ_det : |Qmat.det| = 1 := by
    have hdet_eq : Qmat.det = B.toBasis.det Bstd :=
      (Basis.det_apply B.toBasis Bstd).symm
    rw [hdet_eq]
    rcases B.det_to_matrix_orthonormalBasis_real Bstd with h | h <;> simp [h]
  have hWstd_eq : |Wstd.det| =
      |(Matrix.of fun i j : Fin n ↦
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) w v)
          (Fin.cast (by omega : n = (n - 1) + 1) j) i).det| := by
    have hsub : Wstd =
        (Matrix.of fun i j : Fin n ↦
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) w v)
            (Fin.cast (by omega : n = (n - 1) + 1) j) i).submatrix
          idx idx := by
      ext p q
      simp only [Wstd, Matrix.submatrix_apply, Matrix.of_apply, Bstd,
        OrthonormalBasis.coe_reindex, Equiv.symm_symm, Function.comp_apply,
        EuclideanSpace.basisFun_apply]
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      rcases q with j | ⟨⟩
      · simp [cols, idx, Fin.snoc, Fin.cast_mk, j.2]
      · simp [cols, idx, Fin.snoc, Fin.cast_mk]
    rw [hsub, Matrix.abs_det_submatrix_equiv_equiv]
  rw [← hWstd_eq, ← one_mul |Wstd.det|, ← hQ_det, ← abs_mul, ← Matrix.det_mul, ← hG_eq, hG_det]

/-- Permuting the vector tuple preserves `projAbsDet`. -/
theorem projAbsDet_comp_equiv {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (w : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) (e : Fin (n - 1) ≃ Fin (n - 1)) :
    projAbsDet v (w ∘ e) = projAbsDet v w := by
  by_cases hv : v = 0
  · simp [projAbsDet, hv]
  · have h1 : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact hv (Subsingleton.elim v 0)
    have hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (n - 1) hv
    rw [projAbsDet_eq_of_orthonormalBasis hv b, projAbsDet_eq_of_orthonormalBasis hv b]
    exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Fin (n - 1))) e
      (Matrix.of fun i j : Fin (n - 1) ↦
        b.repr ⟨(ℝ ∙ v)ᗮ.starProjection (w j), Submodule.starProjection_apply_mem _ (w j)⟩ i)

/-- Orthogonal equivariance of `projAbsDet`: `projAbsDet (Q v) (Q ∘ w) = projAbsDet v w` for
any unit vector `v` and orthogonal equivalence `Q`. -/
theorem projAbsDet_map_orth {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (w : Fin (n - 1) → EuclideanSpace ℝ (Fin n)) :
    projAbsDet (Q v) (fun j ↦ Q (w j)) = projAbsDet v w := by
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    have : v = 0 := Subsingleton.elim v 0
    simp [this] at hv
  have hQv : ‖Q v‖ = 1 := by simpa [Q.norm_map] using hv
  rw [projAbsDet_eq_fullAbsDet_snoc hn hQv, projAbsDet_eq_fullAbsDet_snoc hn hv]
  have hsnoc : (fun j : Fin n ↦
        (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun k ↦ Q (w k)) (Q v))
          (Fin.cast (by omega : n = (n - 1) + 1) j)) =
      fun j : Fin n ↦
        Q ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) w v)
          (Fin.cast (by omega : n = (n - 1) + 1) j)) := by
    funext j
    set k := Fin.cast (by omega : n = (n - 1) + 1) j
    refine Fin.lastCases ?_ ?_ k
    · simp [Fin.snoc_last]
    · intro i; simp [Fin.snoc_castSucc]
  rw [hsnoc, fullAbsDet_map_orth]

/-- Numerator of $R_{\mathcal U, v}^{(p)}[I]$:
$\sum_{M \subseteq I,\; |M| = n} |\det(u_m)_{m \in M}|^p$. -/
def determinantNum {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (I : Finset (Fin N)) : ℝ :=
  ∑ M ∈ I.powersetCard n,
    if hM : M.card = n then (fullAbsDet (fun k ↦ U (M.orderEmbOfFin hM k))) ^ p else 0

/-- Denominator of $R_{\mathcal U, v}^{(p)}[I]$:
$\sum_{M \subseteq I,\; |M| = n - 1} |\det(P_{v^\perp} u_m)_{m \in M}|^p$. -/
def determinantDen {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (I : Finset (Fin N)) : ℝ :=
  ∑ M ∈ I.powersetCard (n - 1),
    if hM : M.card = n - 1 then
      (projAbsDet v (fun k ↦ U (M.orderEmbOfFin hM k))) ^ p else 0

/-- Determinant-power ratio $R_{\mathcal U, v}^{(p)}[I]$ on an arbitrary subset `I` of indices
(equal to `0` when the denominator vanishes). -/
def determinantRatioOn {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (I : Finset (Fin N)) : ℝ :=
  determinantNum U p I / determinantDen U v p I

/-- Index slice `{i : Fin N | a ≤ i + 1 ≤ b}` matching 1-based interval notation `[a, b]`. -/
def indexSlice (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b

/-- Definitional unfolding of `indexSlice`. -/
theorem indexSlice_def (N a b : ℕ) :
    indexSlice N a b = Finset.univ.filter fun i : Fin N ↦ a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b := by rfl

/-- Membership criterion for `indexSlice`. -/
@[simp, grind =]
theorem mem_indexSlice_iff {N a b : ℕ} {i : Fin N} :
    i ∈ indexSlice N a b ↔ a ≤ i.1 + 1 ∧ i.1 + 1 ≤ b := by
  simp [indexSlice_def]

/-- `indexSlice N 1 N = Finset.univ`. -/
@[simp]
theorem indexSlice_one_self (N : ℕ) : indexSlice N 1 N = Finset.univ := by
  ext i; simp only [mem_indexSlice_iff, Finset.mem_univ, iff_true]
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), i.2⟩

/-- Determinant-power ratio $R_{\mathcal U, v}^{(p)}[a, b]$ from Section 1.2 of the paper. -/
def determinantRatio {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (a b : ℕ) : ℝ :=
  determinantRatioOn U v p (indexSlice N a b)

/-- Definitional unfolding of `determinantNum`. -/
theorem determinantNum_def {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (I : Finset (Fin N)) :
    determinantNum U p I = ∑ M ∈ I.powersetCard n,
      if hM : M.card = n then (fullAbsDet (fun k ↦ U (M.orderEmbOfFin hM k))) ^ p else 0 := by
  rfl

/-- Definitional unfolding of `determinantDen`. -/
theorem determinantDen_def {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (I : Finset (Fin N)) :
    determinantDen U v p I = ∑ M ∈ I.powersetCard (n - 1),
      if hM : M.card = n - 1 then
        (projAbsDet v (fun k ↦ U (M.orderEmbOfFin hM k))) ^ p else 0 := by
  rfl

/-- Definitional unfolding of `determinantRatioOn`. -/
theorem determinantRatioOn_def {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (I : Finset (Fin N)) :
    determinantRatioOn U v p I = determinantNum U p I / determinantDen U v p I := by rfl

/-- Definitional unfolding of `determinantRatio`. -/
theorem determinantRatio_def {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (a b : ℕ) :
    determinantRatio U v p a b = determinantRatioOn U v p (indexSlice N a b) := by rfl

/-- Nonnegativity of `determinantNum`. -/
theorem determinantNum_nonneg {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (I : Finset (Fin N)) : 0 ≤ determinantNum U p I := by
  rw [determinantNum_def]
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs
  · exact Real.rpow_nonneg (fullAbsDet_nonneg _) p
  · exact le_rfl

/-- Nonnegativity of `determinantDen`. -/
theorem determinantDen_nonneg {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (I : Finset (Fin N)) :
    0 ≤ determinantDen U v p I := by
  rw [determinantDen_def]
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs
  · exact Real.rpow_nonneg (projAbsDet_nonneg _ _) p
  · exact le_rfl

/-- Nonnegativity of `determinantRatio`. -/
theorem determinantRatio_nonneg {n N : ℕ} (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) (a b : ℕ) :
    0 ≤ determinantRatio U v p a b :=
  div_nonneg (determinantNum_nonneg U p _) (determinantDen_nonneg U v p _)

/-- If `a > b` (with `1 ≤ n`), then `indexSlice N a b` is empty and
`determinantRatio U v p a b = 0`. -/
theorem determinantRatio_of_gt {n N : ℕ} (hn : 1 ≤ n)
    (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (p : ℝ) {a b : ℕ} (hab : b < a) :
    determinantRatio U v p a b = 0 := by
  have hempty : indexSlice N a b = ∅ := by
    ext i; simp only [mem_indexSlice_iff, Finset.notMem_empty, iff_false]
    omega
  rw [determinantRatio_def, determinantRatioOn_def, hempty, determinantNum_def,
    Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty, zero_div]

/-- Orthogonal invariance of `determinantRatioOn`. -/
theorem determinantRatioOn_map_orth {n N : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Fin N → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (p : ℝ) (I : Finset (Fin N)) :
    determinantRatioOn (fun j ↦ Q (U j)) (Q v) p I = determinantRatioOn U v p I := by
  rw [determinantRatioOn_def, determinantRatioOn_def, determinantNum_def, determinantNum_def,
    determinantDen_def, determinantDen_def]
  congr 1
  · refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs with hM <;> simp [fullAbsDet_map_orth]
  · refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs with hM <;> simp [projAbsDet_map_orth Q hv]

/-- Orthogonal invariance of `determinantRatio`. -/
theorem determinantRatio_map_orth {n N : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Fin N → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (p : ℝ) (a b : ℕ) :
    determinantRatio (fun j ↦ Q (U j)) (Q v) p a b = determinantRatio U v p a b :=
  determinantRatioOn_map_orth Q U hv p (indexSlice N a b)

/-- An invertible linear map fixing `v` preserves `determinantRatioOn` (for `‖v‖ = 1`). -/
theorem determinantRatioOn_map_linearEquiv {n N : ℕ} (hn : 1 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Fin N → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hTv : T v = v)
    (p : ℝ) (I : Finset (Fin N)) :
    determinantRatioOn (fun j ↦ T (U j)) v p I = determinantRatioOn U v p I := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let MT : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  have hMT_det : MT.det ≠ 0 := by
    dsimp only [MT]
    rw [LinearMap.det_toMatrix, ← LinearEquiv.coe_det]
    exact T.det.isUnit.ne_zero
  have hfull : ∀ w : Fin n → EuclideanSpace ℝ (Fin n),
      fullAbsDet (fun j ↦ T (w j)) = |MT.det| * fullAbsDet w := fun w ↦ by
    have hT : (fun j ↦ T (w j)) = fun j ↦ T.toLinearMap (w j) := rfl
    rw [hT, fullAbsDet_map_linearMap T.toLinearMap w]
  have hproj : ∀ w : Fin (n - 1) → EuclideanSpace ℝ (Fin n),
      projAbsDet v (fun j ↦ T (w j)) = |MT.det| * projAbsDet v w := fun w ↦ by
    rw [projAbsDet_eq_fullAbsDet_snoc hn hv, projAbsDet_eq_fullAbsDet_snoc hn hv]
    have hsnoc : (fun j : Fin n ↦
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun k ↦ T (w k)) v)
            (Fin.cast (by omega : n = (n - 1) + 1) j)) =
        fun j : Fin n ↦
          T ((Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) w v)
            (Fin.cast (by omega : n = (n - 1) + 1) j)) := by
      funext j
      set k := Fin.cast (by omega : n = (n - 1) + 1) j
      refine Fin.lastCases ?_ ?_ k
      · simp [Fin.snoc_last, hTv]
      · intro i; simp [Fin.snoc_castSucc]
    rw [hsnoc, hfull]
  have hpos : 0 < |MT.det| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hMT_det) p
  rw [determinantRatioOn_def, determinantRatioOn_def, determinantNum_def, determinantNum_def,
    determinantDen_def, determinantDen_def]
  have hnum : (∑ M ∈ I.powersetCard n,
      if hM : M.card = n then (fullAbsDet (fun k ↦ T (U (M.orderEmbOfFin hM k)))) ^ p else 0) =
      |MT.det| ^ p * ∑ M ∈ I.powersetCard n,
        if hM : M.card = n then (fullAbsDet (fun k ↦ U (M.orderEmbOfFin hM k))) ^ p else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs with hM
    · rw [hfull, Real.mul_rpow (abs_nonneg _) (fullAbsDet_nonneg _)]
    · rw [mul_zero]
  have hden : (∑ M ∈ I.powersetCard (n - 1),
      if hM : M.card = n - 1 then
        (projAbsDet v (fun k ↦ T (U (M.orderEmbOfFin hM k)))) ^ p else 0) =
      |MT.det| ^ p * ∑ M ∈ I.powersetCard (n - 1),
        if hM : M.card = n - 1 then
          (projAbsDet v (fun k ↦ U (M.orderEmbOfFin hM k))) ^ p else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs with hM
    · rw [hproj, Real.mul_rpow (abs_nonneg _) (projAbsDet_nonneg _ _)]
    · rw [mul_zero]
  rw [hnum, hden, mul_div_mul_left _ _ hpos.ne']

/-- An invertible linear map fixing `v` preserves `determinantRatio` (for `‖v‖ = 1`). -/
theorem determinantRatio_map_linearEquiv {n N : ℕ} (hn : 1 ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (U : Fin N → EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) (hTv : T v = v)
    (p : ℝ) (a b : ℕ) :
    determinantRatio (fun j ↦ T (U j)) v p a b = determinantRatio U v p a b :=
  determinantRatioOn_map_linearEquiv hn T U hv hTv p (indexSlice N a b)

/-- Non-vacuity witness: the determinant ratio of the standard basis of `ℝ^2` with `v = e_0`
equals `1`. -/
theorem determinantRatio_basis_finTwo_witness :
    determinantRatio (n := 2) (N := 2)
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
      (EuclideanSpace.single 0 1) 2 1 2 = 1 := by
  have hv : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [determinantRatio_def, determinantRatioOn_def, indexSlice_one_self]
  have hnum : determinantNum (n := 2) (N := 2)
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 2 Finset.univ = 1 := by
    rw [determinantNum_def]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    rw [hcard, Finset.sum_singleton]
    simp only [Finset.card_univ, Fintype.card_fin, ↓reduceDIte, fullAbsDet_def]
    have hM : (Matrix.of fun i j : Fin 2 ↦
        (![EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single 1 1]
          ((Finset.univ : Finset (Fin 2)).orderEmbOfFin (by simp) j)) i) = 1 := by
      ext i j
      have hord : ((Finset.univ : Finset (Fin 2)).orderEmbOfFin (by simp) j) = j :=
        (congrArg (fun f ↦ f j) (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin 2)))
          (h := by simp) (f := id) (fun _ ↦ Finset.mem_univ _) strictMono_id)).symm
      rw [Matrix.of_apply, hord]
      fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
    rw [hM, Matrix.det_one, abs_one, Real.one_rpow]
  have hden : determinantDen (n := 2) (N := 2)
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
      (EuclideanSpace.single 0 1) 2 Finset.univ = 1 := by
    rw [determinantDen_def]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hcard, Finset.sum_pair (by decide)]
    have hp0 : projAbsDet (EuclideanSpace.single (0 : Fin 2) 1)
        (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
          (({0} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 0) k)) = 0 := by
      rw [projAbsDet_eq_fullAbsDet_snoc (by omega) hv, fullAbsDet_def]
      have hdet0 : (Matrix.of fun i j : Fin 2 ↦
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
            (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
              (({0} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 0) k))
            (EuclideanSpace.single 0 1)) (Fin.cast rfl j) i).det = 0 := by
        rw [Matrix.det_fin_two]
        have hs0 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
            (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
              (({0} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 0) k))
            (EuclideanSpace.single 0 1)) (0 : Fin 2) = EuclideanSpace.single 0 1 := by
          simp
        have hs1 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
            (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
              (({0} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 0) k))
            (EuclideanSpace.single 0 1)) (1 : Fin 2) = EuclideanSpace.single 0 1 :=
          Fin.snoc_last _ _
        simp only [Matrix.of_apply, Fin.cast_refl, id_eq, Fin.isValue]
        rw [hs0, hs1]
        simp [EuclideanSpace.single]
      rw [hdet0, abs_zero]
    have hp1 : projAbsDet (EuclideanSpace.single (0 : Fin 2) 1)
        (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
          (({1} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 1) k)) = 1 := by
      rw [projAbsDet_eq_fullAbsDet_snoc (by omega) hv, fullAbsDet_def]
      have hdet1 : |(Matrix.of fun i j : Fin 2 ↦
          (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
            (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
              (({1} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 1) k))
            (EuclideanSpace.single 0 1)) (Fin.cast rfl j) i).det| = 1 := by
        rw [Matrix.det_fin_two]
        have hs0 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
            (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
              (({1} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 1) k))
            (EuclideanSpace.single 0 1)) (0 : Fin 2) = EuclideanSpace.single 1 1 := by
          simp
        have hs1 : (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin 2))
            (fun k ↦ ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
              (({1} : Finset (Fin 2)).orderEmbOfFin (Finset.card_singleton 1) k))
            (EuclideanSpace.single 0 1)) (1 : Fin 2) = EuclideanSpace.single 0 1 :=
          Fin.snoc_last _ _
        simp only [Matrix.of_apply, Fin.cast_refl, id_eq, Fin.isValue]
        rw [hs0, hs1]
        simp [EuclideanSpace.single]
      exact hdet1
    simp only [Finset.card_singleton, ↓reduceDIte, hp0, hp1]
    norm_num
  rw [hnum, hden, div_one]

end DeterminantRatio

end Papers.arxiv_2608_24081
