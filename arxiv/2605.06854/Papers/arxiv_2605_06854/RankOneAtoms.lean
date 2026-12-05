module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06854.MomentCones
public import Papers.arxiv_2605_06854.SpectrahedralFaces

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Rank-One Extreme Rays, Planted Moment Matrices, and Hankel Chain Gram Structure

This module formalizes rank-one and extreme-ray characterizations of the homogeneous and
inhomogeneous pseudo-moment cones, homogenization congruence on symmetric matrices, planted moment
matrices, and the chain-constraint operator and block-tridiagonal Gram identity
$\mathcal{A}\mathcal{A}^\top$ of Kang and Yang (`arXiv:2605.06854v1`, Sections 3 and 5.4) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».eq_smul_outerSelf_of_mem_pseudoMomentMatrixCone_of_rank_eq_one`,
  `Papers.«arxiv-2605.06854».eq_smul_pointEvalHomog_of_mem_pseudoMomentDualCone_of_rank_eq_one`,
  `Papers.«arxiv-2605.06854».homogenizeSymmMatrixEquiv`,
  `Papers.«arxiv-2605.06854».plantedAtomMatrix`, `Papers.«arxiv-2605.06854».plantedMomentMatrix`,
  `Papers.«arxiv-2605.06854».inhomogPseudoMomentMatrixCone`.
- `Papers.«arxiv-2605.06854».isExtremeRay_psdCone_outerSelf`,
  `Papers.«arxiv-2605.06854».isExtremeRay_pseudoMomentMatrixCone_and_rank_eq_one_iff`,
  `Papers.«arxiv-2605.06854».isExtremeRay_pseudoMomentDualCone_and_rank_eq_one_iff`.
- `Papers.«arxiv-2605.06854».hankelUpperFiber`, `Papers.«arxiv-2605.06854».secondDiffTridiag`,
  `Papers.«arxiv-2605.06854».sum_card_hankelUpperFiber`, `Papers.«arxiv-2605.06854».hankelChainMap`,
  `Papers.«arxiv-2605.06854».hankelChainMatrix_mul_transpose`,
  `Papers.«arxiv-2605.06854».posDef_hankelChainMatrix_mul_transpose`.

## Source correspondence

- `sections/preliminary.tex` (`\label{sec:pre}`): rank-one extreme rays of $\Sigma_{n,2d}^*$ and
  $\mathcal{M}_{n,2d}^{\mathsf{ps}}$, and homogenization $m_d(z) = v_d([1; z])$.
- `sections/raydecomp.tex` (`\label{sec:ray:complexity}`, `\eqref{eq:ray:complexity-AAT}`):
  Hankel fiber partition $\{\mathcal{E}_\gamma\}$, chain constraints, and
  $\mathcal{A}\mathcal{A}^\top = \mathrm{blkdiag}(T_{s_\gamma-1})$.

-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open scoped Matrix

/-! ### Rank-one elements, homogenization congruence, and planted moment matrices -/

/-- **Rank-one characterization of $\mathcal{M}_{n,2d}^{\mathsf{ps}}$**: for `1 ≤ d`, every
rank-one $X \in \mathcal{M}_{n,2d}^{\mathsf{ps}}$ equals $c \, v_d(z) v_d(z)^\top$ with $c > 0$. -/
theorem eq_smul_outerSelf_of_mem_pseudoMomentMatrixCone_of_rank_eq_one {n d : ℕ} (hd : 1 ≤ d)
    {X : Matrix.SymmFrobenius (HomogeneousIndex n d)} (hX : X ∈ pseudoMomentMatrixCone n d)
    (hrank : X.toMatrix.rank = 1) :
    ∃ (c : ℝ) (z : Fin n → ℝ), 0 < c ∧
      X = c • Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z) := by
  obtain ⟨hHankel, hpsd⟩ := mem_pseudoMomentMatrixCone_iff.mp hX
  obtain ⟨A, hA⟩ := Matrix.PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le hpsd
    (m := Fin 1) (by simp [hrank])
  set u : HomogeneousIndex n d → ℝ := fun α ↦ A 0 α
  have hX_mat : X.toMatrix = Matrix.vecMulVec u u := by
    rw [hA]; ext α β; simp [u, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h0 : X.toMatrix = 0 := by ext α β; simp [hX_mat, hu0]
    rw [h0, Matrix.rank_zero] at hrank; omega
  obtain ⟨a, z, ha_ne, hu_eq⟩ := eq_smul_homogMonomialVec_of_hankel_mul hd hu_ne fun α β α' β' h ↦
    by simpa only [hX_mat, Matrix.vecMulVec_apply] using hHankel α β α' β' h
  refine ⟨a ^ 2, z, sq_pos_of_ne_zero ha_ne, ?_⟩
  ext α β; rw [hX_mat, hu_eq]
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, homogMonomialVec_apply, map_smul,
    Matrix.smul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, homogMonomialVecLp_apply]
  ring

/-- Dual-cone rank-one characterization: for `1 ≤ d`, every $\ell \in \Sigma_{n,2d}^*$ with
$\mathrm{rank}\, M(\ell) = 1$ equals $c \ell_z$ for some $c > 0$ and $z \in \mathbb{R}^n$. -/
theorem eq_smul_pointEvalHomog_of_mem_pseudoMomentDualCone_of_rank_eq_one {n d : ℕ} (hd : 1 ≤ d)
    {ℓ : Module.Dual ℝ (HomogPoly n (2 * d))} (hℓ : ℓ ∈ pseudoMomentDualCone n d)
    (hrank : (rieszHomogMatrix n d ℓ).toMatrix.rank = 1) :
    ∃ (c : ℝ) (z : Fin n → ℝ), 0 < c ∧ ℓ = c • pointEvalHomog n (2 * d) z := by
  have hX : rieszHomogMatrix n d ℓ ∈ pseudoMomentMatrixCone n d := by
    rw [← map_rieszHomogMatrix_pseudoMomentDualCone]; exact ⟨ℓ, hℓ, rfl⟩
  obtain ⟨c, z, hc_pos, hmat⟩ :=
    eq_smul_outerSelf_of_mem_pseudoMomentMatrixCone_of_rank_eq_one hd hX hrank
  refine ⟨c, z, hc_pos, rieszHomogMatrix_injective n d ?_⟩
  rw [map_smul, rieszHomogMatrix_pointEvalHomog, hmat]

/-- Congruence linear equivalence between symmetric matrices on `BoundedMultiIndex n d` and on
`HomogeneousIndex (n + 1) d` induced by `homogenizeIndex`. -/
def homogenizeSymmMatrixEquiv (n d : ℕ) :
    Matrix.SymmFrobenius (BoundedMultiIndex n d) ≃ₗ[ℝ]
      Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) where
  toFun X := Matrix.SymmFrobenius.ofIsSymm
    (X.toMatrix.submatrix homogenizeIndex.symm homogenizeIndex.symm)
    (X.isSymm_toMatrix.submatrix _)
  map_add' _ _ := by ext α β; simp
  map_smul' _ _ := by ext α β; simp
  invFun Y := Matrix.SymmFrobenius.ofIsSymm
    (Y.toMatrix.submatrix homogenizeIndex homogenizeIndex) (Y.isSymm_toMatrix.submatrix _)
  left_inv _ := by ext α β; simp
  right_inv _ := by ext α β; simp

theorem homogenizeSymmMatrixEquiv_def (n d : ℕ)
    (X : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    (homogenizeSymmMatrixEquiv n d X).toMatrix =
      X.toMatrix.submatrix homogenizeIndex.symm homogenizeIndex.symm := rfl
@[simp, grind =] theorem homogenizeSymmMatrixEquiv_toMatrix_apply (n d : ℕ)
    (X : Matrix.SymmFrobenius (BoundedMultiIndex n d)) (α β : HomogeneousIndex (n + 1) d) :
    (homogenizeSymmMatrixEquiv n d X).toMatrix α β =
      X.toMatrix (homogenizeIndex.symm α) (homogenizeIndex.symm β) := rfl
@[simp, grind =] theorem homogenizeSymmMatrixEquiv_symm_toMatrix_apply (n d : ℕ)
    (Y : Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)) (α β : BoundedMultiIndex n d) :
    ((homogenizeSymmMatrixEquiv n d).symm Y).toMatrix α β =
      Y.toMatrix (homogenizeIndex α) (homogenizeIndex β) := rfl

@[simp, grind =] theorem posSemidef_homogenizeSymmMatrixEquiv_iff (n d : ℕ)
    (X : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    (homogenizeSymmMatrixEquiv n d X).toMatrix.PosSemidef ↔ X.toMatrix.PosSemidef := by
  rw [homogenizeSymmMatrixEquiv_def]; exact Matrix.posSemidef_submatrix_equiv homogenizeIndex.symm

@[simp, grind =] theorem posDef_homogenizeSymmMatrixEquiv_iff (n d : ℕ)
    (X : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    (homogenizeSymmMatrixEquiv n d X).toMatrix.PosDef ↔ X.toMatrix.PosDef := by
  rw [homogenizeSymmMatrixEquiv_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix homogenizeIndex.symm.injective⟩
  simpa only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] using
    h.submatrix homogenizeIndex.injective

@[simp, grind =] theorem trace_homogenizeSymmMatrixEquiv (n d : ℕ)
    (X : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    (homogenizeSymmMatrixEquiv n d X).toMatrix.trace = X.toMatrix.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, homogenizeSymmMatrixEquiv_toMatrix_apply]
  exact Equiv.sum_comp homogenizeIndex.symm fun α ↦ X.toMatrix α α

@[simp, grind =] theorem rank_homogenizeSymmMatrixEquiv (n d : ℕ)
    (X : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    (homogenizeSymmMatrixEquiv n d X).toMatrix.rank = X.toMatrix.rank := by
  rw [homogenizeSymmMatrixEquiv_def, Matrix.rank_submatrix]

@[simp, grind =] theorem inner_homogenizeSymmMatrixEquiv (n d : ℕ)
    (X Y : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    inner ℝ (homogenizeSymmMatrixEquiv n d X) (homogenizeSymmMatrixEquiv n d Y) = inner ℝ X Y := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
  simp only [homogenizeSymmMatrixEquiv_toMatrix_apply]
  exact (Equiv.sum_comp homogenizeIndex.symm fun α ↦
    ∑ β, X.toMatrix α (homogenizeIndex.symm β) * Y.toMatrix α (homogenizeIndex.symm β)).trans
    (Finset.sum_congr rfl fun α _ ↦
      Equiv.sum_comp homogenizeIndex.symm fun β ↦ X.toMatrix α β * Y.toMatrix α β)

/-- `homogenizeSymmMatrixEquiv` reindexes rank-one outer products along `homogenizeIndex.symm`. -/
theorem homogenizeSymmMatrixEquiv_outerSelf (n d : ℕ)
    (v : EuclideanSpace ℝ (BoundedMultiIndex n d)) :
    homogenizeSymmMatrixEquiv n d (Matrix.SymmFrobenius.outerSelf v) =
      Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (v.ofLp ∘ homogenizeIndex.symm)) := by
  ext α β; simp

/-- Single planted homogenized atom matrix $v_d([1; z]) v_d([1; z])^\top$. -/
noncomputable def plantedAtomMatrix {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) :=
  Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d (prependOne z))

theorem plantedAtomMatrix_def {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    plantedAtomMatrix d z =
      Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d (prependOne z)) := rfl

@[simp, grind =] theorem homogenizeSymmMatrixEquiv_outerSelf_inhomogMonomialVecLp {n : ℕ} (d : ℕ)
    (z : Fin n → ℝ) : homogenizeSymmMatrixEquiv n d
      (Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d z)) = plantedAtomMatrix d z := by
  ext α β; rw [homogenizeSymmMatrixEquiv_toMatrix_apply, plantedAtomMatrix_def,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  simp only [inhomogMonomialVecLp_apply, ← inhomogMonomialVec_apply, ← homogMonomialVec_prependOne,
    Equiv.apply_symm_apply, homogMonomialVecLp_apply, homogMonomialVec_apply]

theorem homogMonomialVecLp_prependOne_ne_zero {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    homogMonomialVecLp d (prependOne z) ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) <| by
  have h0 : (homogMonomialVecLp d (prependOne z)).ofLp
      (homogenizeIndex (zeroBoundedMultiIndex n d)) = 0 := by rw [h]; rfl
  rwa [homogMonomialVecLp_apply, ← homogMonomialVec_apply, homogMonomialVec_prependOne,
    inhomogMonomialVec_zeroBoundedMultiIndex] at h0

/-- Planted moment matrix $\sum_{i=1}^s w_i^2 v_d([1; z_i]) v_d([1; z_i])^\top$. -/
noncomputable def plantedMomentMatrix {n s : ℕ} (d : ℕ) (w : Fin s → ℝ)
    (z : Fin s → Fin n → ℝ) : Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) :=
  ∑ i : Fin s, (w i ^ 2) • Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d (prependOne (z i)))

theorem plantedMomentMatrix_def {n s : ℕ} (d : ℕ) (w : Fin s → ℝ) (z : Fin s → Fin n → ℝ) :
    plantedMomentMatrix d w z = ∑ i : Fin s,
      (w i ^ 2) • Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d (prependOne (z i))) := rfl
theorem plantedMomentMatrix_eq_sum_plantedAtomMatrix {n s : ℕ} (d : ℕ) (w : Fin s → ℝ)
    (z : Fin s → Fin n → ℝ) :
    plantedMomentMatrix d w z = ∑ i : Fin s, (w i ^ 2) • plantedAtomMatrix d (z i) := rfl

theorem plantedAtomMatrix_mem_pseudoMomentMatrixCone {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    plantedAtomMatrix d z ∈ pseudoMomentMatrixCone (n + 1) d :=
  atomicMomentMatrixCone_le_pseudoMomentMatrixCone (n + 1) d
    (outerSelf_homogMonomialVecLp_mem_atomicMomentMatrixCone (n + 1) d (prependOne z))

theorem plantedMomentMatrix_mem_pseudoMomentMatrixCone {n s : ℕ} (d : ℕ) (w : Fin s → ℝ)
    (z : Fin s → Fin n → ℝ) : plantedMomentMatrix d w z ∈ pseudoMomentMatrixCone (n + 1) d :=
  Submodule.sum_mem _ fun i _ ↦ (pseudoMomentMatrixCone (n + 1) d).smul_mem (sq_nonneg (w i))
    (plantedAtomMatrix_mem_pseudoMomentMatrixCone d (z i))

/-- Inhomogeneous pseudo-moment matrix cone on `BoundedMultiIndex n d`, obtained by pulling back
`pseudoMomentMatrixCone (n + 1) d` along `homogenizeSymmMatrixEquiv n d`. -/
noncomputable def inhomogPseudoMomentMatrixCone (n d : ℕ) :
    PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d)) :=
  (pseudoMomentMatrixCone (n + 1) d).comap (homogenizeSymmMatrixEquiv n d).toLinearMap

theorem inhomogPseudoMomentMatrixCone_def (n d : ℕ) :
    inhomogPseudoMomentMatrixCone n d =
      (pseudoMomentMatrixCone (n + 1) d).comap (homogenizeSymmMatrixEquiv n d).toLinearMap := rfl
@[simp, grind =] theorem mem_inhomogPseudoMomentMatrixCone_iff {n d : ℕ}
    {X : Matrix.SymmFrobenius (BoundedMultiIndex n d)} :
    X ∈ inhomogPseudoMomentMatrixCone n d ↔
      homogenizeSymmMatrixEquiv n d X ∈ pseudoMomentMatrixCone (n + 1) d := Iff.rfl

theorem map_homogenizeSymmMatrixEquiv_inhomogPseudoMomentMatrixCone (n d : ℕ) :
    (inhomogPseudoMomentMatrixCone n d).map (homogenizeSymmMatrixEquiv n d).toLinearMap =
      pseudoMomentMatrixCone (n + 1) d := by
  ext Y; rw [PointedCone.mem_map]
  exact ⟨fun ⟨X, hX, hXY⟩ ↦ hXY ▸ mem_inhomogPseudoMomentMatrixCone_iff.mp hX,
    fun hY ↦ ⟨(homogenizeSymmMatrixEquiv n d).symm Y, mem_inhomogPseudoMomentMatrixCone_iff.mpr
      (by simpa only [LinearEquiv.apply_symm_apply] using hY), LinearEquiv.apply_symm_apply _ Y⟩⟩

theorem outerSelf_inhomogMonomialVecLp_mem_inhomogPseudoMomentMatrixCone {n : ℕ} (d : ℕ)
    (z : Fin n → ℝ) :
    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d z) ∈
      inhomogPseudoMomentMatrixCone n d := by
  rw [mem_inhomogPseudoMomentMatrixCone_iff,
    homogenizeSymmMatrixEquiv_outerSelf_inhomogMonomialVecLp]
  exact plantedAtomMatrix_mem_pseudoMomentMatrixCone d z

/-- `pseudoMomentMatrixCone n d` is a spectrahedral cone (`\mathcal{H}_{n,d} \cap \mathbb{S}_+`). -/
theorem isSpectrahedralCone_pseudoMomentMatrixCone (n d : ℕ) :
    IsSpectrahedralCone (pseudoMomentMatrixCone n d) :=
  ⟨hankelSubspace n d, by rw [pseudoMomentMatrixCone_def, spectrahedralCone_def]⟩

/-- `inhomogPseudoMomentMatrixCone n d` is a spectrahedral cone. -/
theorem isSpectrahedralCone_inhomogPseudoMomentMatrixCone (n d : ℕ) :
    IsSpectrahedralCone (inhomogPseudoMomentMatrixCone n d) := by
  refine ⟨(hankelSubspace (n + 1) d).comap (homogenizeSymmMatrixEquiv n d).toLinearMap, ?_⟩
  ext X; rw [mem_inhomogPseudoMomentMatrixCone_iff, mem_pseudoMomentMatrixCone_iff,
    mem_spectrahedralCone_iff, Submodule.mem_comap, LinearEquiv.coe_coe,
    posSemidef_homogenizeSymmMatrixEquiv_iff]

/-! ### Rank-one extreme-ray characterizations -/

private lemma mulVec_outerSelf {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix *ᵥ x = (v.ofLp ⬝ᵥ x) • v.ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rank_smul_outerSelf_eq_one {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    (c • Matrix.SymmFrobenius.outerSelf v).toMatrix.rank = 1 := by
  have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)
  have hdot_ne : v.ofLp ⬝ᵥ v.ofLp ≠ 0 := fun h0 ↦ hv_lp (dotProduct_self_eq_zero.mp h0)
  have hrange : LinearMap.range (Matrix.SymmFrobenius.outerSelf v).toMatrix.mulVecLin =
      Submodule.span ℝ {v.ofLp} := le_antisymm
    (by rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, mulVec_outerSelf]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨(v.ofLp ⬝ᵥ v.ofLp)⁻¹ • v.ofLp, by
      rw [Matrix.mulVecLin_apply, mulVec_outerSelf, dotProduct_smul, smul_eq_mul,
        inv_mul_cancel₀ hdot_ne, one_smul]⟩)
  rw [map_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    Matrix.rank, hrange, finrank_span_singleton hv_lp]

/-- Every nonzero `outerSelf v` generates an extreme ray of `ProperCone.psdCone ι`. -/
theorem isExtremeRay_psdCone_outerSelf {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) :
    IsExtremeRay (ProperCone.psdCone ι).toPointedCone (Matrix.SymmFrobenius.outerSelf v) := by
  have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)
  have hdot_pos : 0 < v.ofLp ⬝ᵥ v.ofLp := lt_of_le_of_ne (dotProduct_self_star_nonneg v.ofLp)
    (fun h0 ↦ hv_lp (dotProduct_self_eq_zero.mp h0.symm))
  let c : ℝ := (v.ofLp ⬝ᵥ v.ofLp)⁻¹
  have hhalf : ∀ {Y Z : Matrix.SymmFrobenius ι},
      Y ∈ (ProperCone.psdCone ι).toPointedCone → Z ∈ (ProperCone.psdCone ι).toPointedCone →
      Y + Z = Matrix.SymmFrobenius.outerSelf v →
      Y ∈ PointedCone.hull ℝ ({Matrix.SymmFrobenius.outerSelf v} : Set _) := by
    intro Y Z hY hZ hsum
    have hY_psd : Y.toMatrix.PosSemidef := hY
    have horth : ∀ w : ι → ℝ, v.ofLp ⬝ᵥ w = 0 → Y.toMatrix *ᵥ w = 0 := fun w hw ↦ by
      have hw0 : w ∈ LinearMap.ker (Y + Z).toMatrix.mulVecLin := by
        rw [hsum, LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_outerSelf, hw, zero_smul]
      rw [map_add, hY_psd.ker_add_eq_inf hZ] at hw0; exact LinearMap.mem_ker.mp hw0.1
    have hproj : ∀ x : ι → ℝ,
        Y.toMatrix *ᵥ x = (c * (v.ofLp ⬝ᵥ x)) • (Y.toMatrix *ᵥ v.ofLp) := fun x ↦ by
      have hx : v.ofLp ⬝ᵥ (x - (c * (v.ofLp ⬝ᵥ x)) • v.ofLp) = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; dsimp only [c]
        rw [mul_right_comm, inv_mul_cancel₀ hdot_pos.ne', one_mul, sub_self]
      conv_lhs => rw [(sub_add_cancel x ((c * (v.ofLp ⬝ᵥ x)) • v.ofLp)).symm]
      rw [Matrix.mulVec_add, horth _ hx, zero_add, Matrix.mulVec_smul]
    have hvu : ∀ x : ι → ℝ, x ⬝ᵥ (Y.toMatrix *ᵥ v.ofLp) =
        c * (v.ofLp ⬝ᵥ x) * (v.ofLp ⬝ᵥ (Y.toMatrix *ᵥ v.ofLp)) := fun x ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Y.transpose_toMatrix,
        dotProduct_comm, hproj x, dotProduct_smul, smul_eq_mul]
    refine mem_hull_singleton_iff.mpr ⟨c ^ 2 * (v.ofLp ⬝ᵥ (Y.toMatrix *ᵥ v.ofLp)),
      mul_nonneg (sq_nonneg c) (by simpa [star_trivial] using hY_psd.dotProduct_mulVec_nonneg _), by
      classical
      ext i j
      have hij : Y.toMatrix i j = Pi.single i 1 ⬝ᵥ (Y.toMatrix *ᵥ Pi.single j 1) := by simp
      symm; rw [hij, hproj, dotProduct_smul, smul_eq_mul, hvu]
      simp [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]; ring⟩
  rw [isExtremeRay_iff_forall_add_eq]
  exact ⟨ProperCone.outerSelf_mem_psdCone v, Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mpr hv,
    fun Y hY Z hZ hsum ↦ ⟨hhalf hY hZ hsum, hhalf hZ hY (add_comm Z Y ▸ hsum)⟩⟩

private lemma isExtremeRay_of_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    {C₁ C₂ : PointedCone ℝ M} (hle : C₁ ≤ C₂) {X : M} (hX : X ∈ C₁) (hext : IsExtremeRay C₂ X) :
    IsExtremeRay C₁ X := by
  rw [isExtremeRay_iff_forall_add_eq] at hext ⊢
  exact ⟨hX, hext.2.1, fun Y hY Z hZ hsum ↦ hext.2.2 Y (hle hY) Z (hle hZ) hsum⟩

private lemma isExtremeRay_smul_of_pos {M : Type*} [AddCommGroup M] [Module ℝ M]
    {C : PointedCone ℝ M} {c : ℝ} (hc : 0 < c) {X : M} (hX : IsExtremeRay C X) :
    IsExtremeRay C (c • X) := by
  have hhull : PointedCone.hull ℝ ({c • X} : Set M) = PointedCone.hull ℝ ({X} : Set M) := by
    ext Y; rw [mem_hull_singleton_iff, mem_hull_singleton_iff]
    exact ⟨fun ⟨a, ha, hY⟩ ↦ ⟨a * c, mul_nonneg ha hc.le, by rwa [← smul_smul]⟩,
      fun ⟨a, ha, hY⟩ ↦ ⟨a * c⁻¹, mul_nonneg ha (inv_nonneg.mpr hc.le),
        by rwa [mul_smul, inv_smul_smul₀ hc.ne']⟩⟩
  rw [isExtremeRay_iff] at hX ⊢
  exact ⟨C.smul_mem hc.le hX.1, smul_ne_zero hc.ne' hX.2.1, hhull.symm ▸ hX.2.2⟩

private lemma isExtremeRay_map_iff_of_injective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂] {f : M₁ →ₗ[ℝ] M₂}
    (hf : Function.Injective f) {C₁ : PointedCone ℝ M₁} {C₂ : PointedCone ℝ M₂}
    (hmap : C₁.map f = C₂) {x : M₁} : IsExtremeRay C₂ (f x) ↔ IsExtremeRay C₁ x := by
  subst hmap; rw [isExtremeRay_iff_forall_add_eq, isExtremeRay_iff_forall_add_eq,
    show (f x ∈ C₁.map f ↔ x ∈ C₁) from ⟨fun ⟨z, hz, hzx⟩ ↦ hf hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩,
    map_ne_zero_iff f hf]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h y hy z hz hsum ↦ ?_, fun h Y hY Z hZ hsum ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := h (f y) ⟨y, hy, rfl⟩ (f z) ⟨z, hz, rfl⟩ (by rw [← map_add, hsum])
    obtain ⟨a, ha, hay⟩ := mem_hull_singleton_iff.mp h₁
    obtain ⟨b, hb, hbz⟩ := mem_hull_singleton_iff.mp h₂
    exact ⟨mem_hull_singleton_iff.mpr ⟨a, ha, hf (by rwa [map_smul])⟩,
      mem_hull_singleton_iff.mpr ⟨b, hb, hf (by rwa [map_smul])⟩⟩
  · obtain ⟨y, hy, rfl⟩ := hY; obtain ⟨z, hz, rfl⟩ := hZ
    obtain ⟨h₁, h₂⟩ := h y hy z hz (hf (by rwa [map_add]))
    obtain ⟨a, ha, rfl⟩ := mem_hull_singleton_iff.mp h₁
    obtain ⟨b, hb, rfl⟩ := mem_hull_singleton_iff.mp h₂
    exact ⟨mem_hull_singleton_iff.mpr ⟨a, ha, (map_smul f a x).symm⟩,
      mem_hull_singleton_iff.mpr ⟨b, hb, (map_smul f b x).symm⟩⟩

/-- Whenever $v_d(z) \ne 0$, $v_d(z) v_d(z)^\top$ generates an extreme ray of
$\mathcal{M}_{n,2d}^{\mathsf{ps}}$. -/
theorem isExtremeRay_pseudoMomentMatrixCone_outerSelf {n d : ℕ} {z : Fin n → ℝ}
    (hz : homogMonomialVecLp d z ≠ 0) :
    IsExtremeRay (pseudoMomentMatrixCone n d)
      (Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z)) :=
  isExtremeRay_of_le (isSpectrahedralCone_pseudoMomentMatrixCone n d).le_psdCone
    (atomicMomentMatrixCone_le_pseudoMomentMatrixCone n d
      (outerSelf_homogMonomialVecLp_mem_atomicMomentMatrixCone n d z))
    (isExtremeRay_psdCone_outerSelf hz)

/-- Every planted homogenized atom matrix $v_d([1; z]) v_d([1; z])^\top$ generates an extreme ray
of $\mathcal{M}_{n+1,2d}^{\mathsf{ps}}$ (`∀ n d : ℕ` and `z : Fin n → ℝ`). -/
theorem isExtremeRay_pseudoMomentMatrixCone_plantedAtomMatrix {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    IsExtremeRay (pseudoMomentMatrixCone (n + 1) d) (plantedAtomMatrix d z) := by
  rw [plantedAtomMatrix_def]
  exact isExtremeRay_pseudoMomentMatrixCone_outerSelf (homogMonomialVecLp_prependOne_ne_zero d z)

/-- Every inhomogeneous moment atom $m_d(z) m_d(z)^\top$ generates an extreme ray of
`inhomogPseudoMomentMatrixCone n d` (`∀ n d : ℕ` and `z : Fin n → ℝ`). -/
theorem isExtremeRay_inhomogPseudoMomentMatrixCone_outerSelf {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    IsExtremeRay (inhomogPseudoMomentMatrixCone n d)
      (Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d z)) := by
  rw [← isExtremeRay_map_iff_of_injective (homogenizeSymmMatrixEquiv n d).injective
    (map_homogenizeSymmMatrixEquiv_inhomogPseudoMomentMatrixCone n d),
    LinearEquiv.coe_coe, homogenizeSymmMatrixEquiv_outerSelf_inhomogMonomialVecLp]
  exact isExtremeRay_pseudoMomentMatrixCone_plantedAtomMatrix d z

/-- **Rank-one extreme-ray characterization of $\mathcal{M}_{n,2d}^{\mathsf{ps}}$**: for `1 ≤ d`,
$X$ generates a rank-one extreme ray of $\mathcal{M}_{n,2d}^{\mathsf{ps}}$ iff
$X = c \, v_d(z) v_d(z)^\top$ with $c > 0$ and $v_d(z) \ne 0$. -/
theorem isExtremeRay_pseudoMomentMatrixCone_and_rank_eq_one_iff {n d : ℕ} (hd : 1 ≤ d)
    {X : Matrix.SymmFrobenius (HomogeneousIndex n d)} :
    IsExtremeRay (pseudoMomentMatrixCone n d) X ∧ X.toMatrix.rank = 1 ↔
      ∃ (c : ℝ) (z : Fin n → ℝ), 0 < c ∧ homogMonomialVecLp d z ≠ 0 ∧
        X = c • Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z) := by
  refine ⟨fun ⟨hext, hrank⟩ ↦ ?_, fun ⟨c, z, hc, hz, hX⟩ ↦ ?_⟩
  · obtain ⟨c, z, hc, hX⟩ :=
      eq_smul_outerSelf_of_mem_pseudoMomentMatrixCone_of_rank_eq_one hd hext.1 hrank
    refine ⟨c, z, hc, fun hz0 ↦ hext.2.1 ?_, hX⟩
    rw [hX, hz0, Matrix.SymmFrobenius.outerSelf_zero, smul_zero]
  · subst hX
    exact ⟨isExtremeRay_smul_of_pos hc (isExtremeRay_pseudoMomentMatrixCone_outerSelf hz),
      rank_smul_outerSelf_eq_one hc.ne' hz⟩

/-- **Rank-one extreme-ray characterization of $\Sigma_{n,2d}^*$**: for `1 ≤ d`, $\ell$ generates
an extreme ray of $\Sigma_{n,2d}^*$ with $\mathrm{rank}\, M(\ell) = 1$ iff $\ell = c \, \ell_z$
with $c > 0$ and $v_d(z) \ne 0$. -/
theorem isExtremeRay_pseudoMomentDualCone_and_rank_eq_one_iff {n d : ℕ} (hd : 1 ≤ d)
    {ℓ : Module.Dual ℝ (HomogPoly n (2 * d))} :
    IsExtremeRay (pseudoMomentDualCone n d) ℓ ∧ (rieszHomogMatrix n d ℓ).toMatrix.rank = 1 ↔
      ∃ (c : ℝ) (z : Fin n → ℝ), 0 < c ∧ homogMonomialVecLp d z ≠ 0 ∧
        ℓ = c • pointEvalHomog n (2 * d) z := by
  rw [← isExtremeRay_map_iff_of_injective (rieszHomogMatrix_injective n d)
    (map_rieszHomogMatrix_pseudoMomentDualCone n d),
    isExtremeRay_pseudoMomentMatrixCone_and_rank_eq_one_iff hd]
  refine exists_congr fun c ↦ exists_congr fun z ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [← rieszHomogMatrix_pointEvalHomog, ← map_smul, (rieszHomogMatrix_injective n d).eq_iff]

/-! ### Section 5.4: Hankel fibers, chain operator, and block-tridiagonal Gram matrix -/

/-- Upper-triangular multi-index pairs indexing the independent entries of
`Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)`. -/
abbrev HankelUpperPair (n d : ℕ) : Type :=
  {p : HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d // p.1 ≤ p.2}

/-- Upper-triangular Hankel fiber $\mathcal{E}_\gamma = \{(\alpha, \beta) \in
(\mathbb{N}_d^{n+1})^2 \mid \alpha \le \beta,\ \alpha + \beta = \gamma\}$. -/
noncomputable def hankelUpperFiber (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d)) :
    Finset (HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d) :=
  Finset.univ.filter fun p ↦ p.1 ≤ p.2 ∧ p.1.1 + p.2.1 = γ.1

theorem hankelUpperFiber_def (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d)) :
    hankelUpperFiber n d γ = Finset.univ.filter fun p ↦ p.1 ≤ p.2 ∧ p.1.1 + p.2.1 = γ.1 := rfl
@[simp, grind =] theorem mem_hankelUpperFiber_iff {n d : ℕ} {γ : HomogeneousIndex (n + 1) (2 * d)}
    {p : HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d} :
    p ∈ hankelUpperFiber n d γ ↔ p.1 ≤ p.2 ∧ p.1.1 + p.2.1 = γ.1 := by
  simp [hankelUpperFiber_def]

/-- Every upper-triangular Hankel fiber $\mathcal{E}_\gamma$ is nonempty (`1 ≤ s_γ`). -/
theorem hankelUpperFiber_nonempty (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d)) :
    (hankelUpperFiber n d γ).Nonempty := by
  let ℓ : Module.Dual ℝ (HomogPoly (n + 1) (2 * d)) :=
    (homogMonomialBasis (n + 1) (2 * d)).coord γ
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) <| by
    simpa [ℓ] using (congrArg (fun f ↦ f (homogMonomialBasis (n + 1) (2 * d) γ)) h0).symm
  obtain ⟨α, β, hαβ_ne⟩ : ∃ α β, (rieszHomogMatrix (n + 1) d ℓ).toMatrix α β ≠ 0 := by
    by_contra! hall
    exact (map_ne_zero_iff _ (rieszHomogMatrix_injective (n + 1) d)).mpr hℓ_ne
      (Matrix.SymmFrobenius.ext hall)
  let γ' : HomogeneousIndex (n + 1) (2 * d) :=
    ⟨α.1 + β.1, by simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩
  have hne : ℓ (homogMonomialBasis (n + 1) (2 * d) γ') ≠ 0 := by
    rwa [homogMonomialBasis_apply, ← rieszHomogMatrix_toMatrix_apply]
  have hsum : α.1 + β.1 = γ.1 := by
    by_contra hval; exact hne (by simpa [ℓ, Module.Basis.coord_apply] using hval)
  rcases le_total α β with hle | hle
  · exact ⟨(α, β), mem_hankelUpperFiber_iff.mpr ⟨hle, hsum⟩⟩
  · exact ⟨(β, α), mem_hankelUpperFiber_iff.mpr ⟨hle, add_comm β.1 α.1 ▸ hsum⟩⟩

/-- Every upper-triangular Hankel fiber has cardinality at least `1`. -/
theorem one_le_card_hankelUpperFiber (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d)) :
    1 ≤ (hankelUpperFiber n d γ).card :=
  Finset.card_pos.mpr (hankelUpperFiber_nonempty n d γ)

/-- Graded-lexicographic enumeration of `hankelUpperFiber n d γ` via `Finset.orderEmbOfFin`. -/
noncomputable def hankelFiberEnum (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d))
    (k : Fin (hankelUpperFiber n d γ).card) : HankelUpperPair n d :=
  ⟨ofLex (((hankelUpperFiber n d γ).map toLex.toEmbedding).orderEmbOfFin (Finset.card_map _) k), by
    obtain ⟨q, hq, hq_eq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem
      ((hankelUpperFiber n d γ).map toLex.toEmbedding) (Finset.card_map _) k)
    exact (mem_hankelUpperFiber_iff.mp
      (by simpa only [← hq_eq, Equiv.coe_toEmbedding, ofLex_toLex] using hq)).1⟩

theorem hankelFiberEnum_val_mem (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d))
    (k : Fin (hankelUpperFiber n d γ).card) :
    (hankelFiberEnum n d γ k).1 ∈ hankelUpperFiber n d γ := by
  obtain ⟨q, hq, hq_eq⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem
    ((hankelUpperFiber n d γ).map toLex.toEmbedding) (Finset.card_map _) k)
  simpa only [hankelFiberEnum, ← hq_eq, Equiv.coe_toEmbedding, ofLex_toLex] using hq

theorem hankelFiberEnum_injective (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d)) :
    Function.Injective (hankelFiberEnum n d γ) := fun _ _ h ↦ by
  have hlex := congrArg toLex (congrArg Subtype.val h)
  dsimp only [hankelFiberEnum] at hlex; rw [toLex_ofLex, toLex_ofLex] at hlex
  exact (((hankelUpperFiber n d γ).map toLex.toEmbedding).orderEmbOfFin
    (Finset.card_map _)).injective hlex

private lemma hankelFiberEnum_eq_iff {n d : ℕ} {γ₁ γ₂ : HomogeneousIndex (n + 1) (2 * d)}
    {k₁ : Fin (hankelUpperFiber n d γ₁).card} {k₂ : Fin (hankelUpperFiber n d γ₂).card} :
    hankelFiberEnum n d γ₁ k₁ = hankelFiberEnum n d γ₂ k₂ ↔ γ₁ = γ₂ ∧ k₁.1 = k₂.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hγ, hk⟩ ↦ by subst hγ; exact congrArg _ (Fin.ext hk)⟩
  have hm₁ := (mem_hankelUpperFiber_iff.mp (hankelFiberEnum_val_mem n d γ₁ k₁)).2
  have hm₂ := (mem_hankelUpperFiber_iff.mp (hankelFiberEnum_val_mem n d γ₂ k₂)).2
  have hγ : γ₁ = γ₂ := HomogeneousIndex.ext (hm₁.symm.trans ((congrArg Subtype.val h) ▸ hm₂))
  subst hγ; exact ⟨rfl, congrArg Fin.val (hankelFiberEnum_injective n d γ₁ h)⟩

private lemma exists_hankelFiberEnum_eq_of_mem {n d : ℕ}
    {γ : HomogeneousIndex (n + 1) (2 * d)} {p : HankelUpperPair n d}
    (hp : p.1 ∈ hankelUpperFiber n d γ) :
    ∃ k : Fin (hankelUpperFiber n d γ).card, hankelFiberEnum n d γ k = p := by
  have hmem : toLex p.1 ∈ ((hankelUpperFiber n d γ).map toLex.toEmbedding : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨p.1, hp, rfl⟩)
  rw [← Finset.range_orderEmbOfFin _ (Finset.card_map _)] at hmem; obtain ⟨k, hk⟩ := hmem
  exact ⟨k, Subtype.ext (by dsimp only [hankelFiberEnum]; rw [hk, ofLex_toLex])⟩

/-- **Upper-triangular Hankel fiber partition count**:
$2 \sum_\gamma |\mathcal{E}_\gamma| = N (N + 1)$ where $N = \binom{n + d}{d}$. -/
theorem sum_card_hankelUpperFiber (n d : ℕ) :
    2 * ∑ γ : HomogeneousIndex (n + 1) (2 * d), (hankelUpperFiber n d γ).card =
      Nat.choose (n + d) d * (Nat.choose (n + d) d + 1) := by
  let U₁ := (Finset.univ : Finset (HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d)).filter
    fun p ↦ p.1 ≤ p.2
  let U₂ := (Finset.univ : Finset (HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d)).filter
    fun p ↦ p.2 ≤ p.1
  have hfib : ∑ γ : HomogeneousIndex (n + 1) (2 * d), (hankelUpperFiber n d γ).card = U₁.card := by
    let g : HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d →
        HomogeneousIndex (n + 1) (2 * d) :=
      fun p ↦ ⟨p.1.1 + p.2.1, by simp [Finset.sum_add_distrib, p.1.2, p.2.2, two_mul]⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun γ _ ↦ congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and, mem_hankelUpperFiber_iff]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ HomogeneousIndex.ext h, congrArg Subtype.val⟩
  have hswap : U₂.card = U₁.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) fun p hp ↦ ⟨p.swap,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩
  have hunion : U₁ ∪ U₂ = Finset.univ := Finset.ext fun p ↦ by
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : (U₁ ∩ U₂).card = Fintype.card (HomogeneousIndex (n + 1) d) := by
    have heq : U₁ ∩ U₂ = Finset.univ.image fun i ↦ (i, i) := Finset.ext fun ⟨a, b⟩ ↦ by
      simp only [U₁, U₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨a, rfl, le_antisymm h₁ h₂⟩,
        fun ⟨_, ha, hb⟩ ↦ by subst ha hb; exact ⟨le_rfl, le_rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hsum := Finset.card_union_add_card_inter U₁ U₂
  rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, hswap, card_homogeneousIndex_succ]
    at hsum; rw [hfib]; linarith

/-- **Independent Hankel chain constraint count**:
$\sum_\gamma (|\mathcal{E}_\gamma| - 1) = \frac{1}{2} N (N + 1) - \binom{n + 2d}{2d}$ where
$N = \binom{n + d}{d}$. -/
theorem sum_pred_card_hankelUpperFiber (n d : ℕ) :
    ∑ γ : HomogeneousIndex (n + 1) (2 * d), ((hankelUpperFiber n d γ).card - 1) =
      Nat.choose (n + d) d * (Nat.choose (n + d) d + 1) / 2 -
        Nat.choose (n + 2 * d) (2 * d) := by
  have hadd : (∑ γ : HomogeneousIndex (n + 1) (2 * d), ((hankelUpperFiber n d γ).card - 1)) +
      Nat.choose (n + 2 * d) (2 * d) =
      ∑ γ : HomogeneousIndex (n + 1) (2 * d), (hankelUpperFiber n d γ).card := by
    rw [← card_homogeneousIndex_succ n (2 * d), Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ by have := one_le_card_hankelUpperFiber n d γ; omega
  have := sum_card_hankelUpperFiber n d; omega

private def firstDiffMatrix (q : ℕ) : Matrix (Fin q) (Fin (q + 1)) ℝ :=
  Matrix.of fun i j ↦ (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

-- Source: \eqref{eq:ray:complexity-AAT}
/-- The `q × q` symmetric `(2, -1)`-tridiagonal matrix $T_q$ of the Hankel chain constraint
system. -/
def secondDiffTridiag (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

theorem secondDiffTridiag_def (q : ℕ) :
    secondDiffTridiag q = Matrix.of fun i j ↦
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl
@[simp, grind =] theorem secondDiffTridiag_apply (q : ℕ) (i j : Fin q) :
    secondDiffTridiag q i j =
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

private lemma sum_sub_ite_mul_sub_ite {α : Type*} [Fintype α] [DecidableEq α] (a₁ b₁ a₂ b₂ : α) :
    (∑ x : α, ((if x = a₁ then (1 : ℝ) else 0) - (if x = b₁ then 1 else 0)) *
        ((if x = a₂ then 1 else 0) - (if x = b₂ then 1 else 0))) =
      (if a₁ = a₂ then 1 else 0) - (if a₁ = b₂ then 1 else 0) -
        (if b₁ = a₂ then 1 else 0) + (if b₁ = b₂ then 1 else 0) := by
  simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma tridiag_four_ite_eq (a b : ℕ) :
    (if a + 1 = b + 1 then (1 : ℝ) else 0) - (if a + 1 = b then 1 else 0) -
      (if a = b + 1 then 1 else 0) + (if a = b then 1 else 0) =
    if a = b then 2 else if a + 1 = b ∨ b + 1 = a then -1 else 0 := by
  split_ifs <;> first | omega | norm_num

private lemma firstDiffMatrix_mul_transpose (q : ℕ) :
    firstDiffMatrix q * (firstDiffMatrix q)ᵀ = secondDiffTridiag q := by
  ext i k; rw [Matrix.mul_apply, secondDiffTridiag_apply]
  simp only [Matrix.transpose_apply, firstDiffMatrix, Matrix.of_apply, sum_sub_ite_mul_sub_ite]
  simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; exact tridiag_four_ite_eq i.1 k.1

/-- Every `(2, -1)`-tridiagonal matrix `secondDiffTridiag q` is positive definite (`∀ q : ℕ`). -/
theorem posDef_secondDiffTridiag (q : ℕ) : (secondDiffTridiag q).PosDef := by
  rw [← firstDiffMatrix_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.mul_conjTranspose_self (firstDiffMatrix q) fun w₁ w₂ hw ↦ funext fun i₀ ↦ ?_
  let u : Fin (q + 1) → ℝ := fun j ↦ if i₀.1 < j.1 then 1 else 0
  have hBu : firstDiffMatrix q *ᵥ u = fun i ↦ if i = i₀ then 1 else 0 := funext fun i ↦ by
    have hmul : (firstDiffMatrix q *ᵥ u) i = u i.succ - u i.castSucc := by
      simp [Matrix.mulVec, dotProduct, firstDiffMatrix, sub_mul, ite_mul]
    rw [hmul]; dsimp only [u]; rw [Fin.val_succ, Fin.val_castSucc]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi, show (i₀.1 < i.1 + 1) ↔ (i₀.1 < i.1) by omega]
  have heval : ∀ w : Fin q → ℝ, (w ᵥ* firstDiffMatrix q) ⬝ᵥ u = w i₀ := fun w ↦ by
    rw [← Matrix.dotProduct_mulVec, hBu]; simp [dotProduct]
  change w₁ ᵥ* firstDiffMatrix q = w₂ ᵥ* firstDiffMatrix q at hw; rw [← heval w₁, ← heval w₂, hw]

-- Source: \eqref{eq:ray:complexity-AAT}
/-- Sigma index type for the independent chain constraints of the Hankel chain constraint system. -/
abbrev HankelChainRow (n d : ℕ) : Type :=
  Σ γ : HomogeneousIndex (n + 1) (2 * d), Fin ((hankelUpperFiber n d γ).card - 1)

/-- Cardinality of `HankelChainRow n d` equals $\frac{1}{2} N (N + 1) - \binom{n + 2d}{2d}$. -/
theorem card_hankelChainRow (n d : ℕ) :
    Fintype.card (HankelChainRow n d) =
      Nat.choose (n + d) d * (Nat.choose (n + d) d + 1) / 2 -
        Nat.choose (n + 2 * d) (2 * d) := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_pred_card_hankelUpperFiber n d

/-- Matrix of the Hankel chain constraint operator $\mathcal{A}$. -/
noncomputable def hankelChainMatrix (n d : ℕ) :
    Matrix (HankelChainRow n d) (HankelUpperPair n d) ℝ :=
  Matrix.of fun r p ↦
    (if p = hankelFiberEnum n d r.1 ⟨r.2.1 + 1, Nat.add_lt_of_lt_sub r.2.2⟩ then 1 else 0) -
      (if p = hankelFiberEnum n d r.1 ⟨r.2.1, Nat.lt_of_lt_pred r.2.2⟩ then 1 else 0)

theorem hankelChainMatrix_def (n d : ℕ) :
    hankelChainMatrix n d = Matrix.of fun r p ↦
      (if p = hankelFiberEnum n d r.1 ⟨r.2.1 + 1, Nat.add_lt_of_lt_sub r.2.2⟩ then 1 else 0) -
        (if p = hankelFiberEnum n d r.1 ⟨r.2.1, Nat.lt_of_lt_pred r.2.2⟩ then 1 else 0) := rfl
@[simp, grind =] theorem hankelChainMatrix_apply (n d : ℕ) (r : HankelChainRow n d)
    (p : HankelUpperPair n d) :
    hankelChainMatrix n d r p =
      (if p = hankelFiberEnum n d r.1 ⟨r.2.1 + 1, Nat.add_lt_of_lt_sub r.2.2⟩ then 1 else 0) -
        (if p = hankelFiberEnum n d r.1 ⟨r.2.1, Nat.lt_of_lt_pred r.2.2⟩ then 1 else 0) := rfl

/-- Linear chain constraint operator $\mathcal{A}$ on `HankelUpperPair n d → ℝ`. -/
noncomputable def hankelChainMap (n d : ℕ) :
    (HankelUpperPair n d → ℝ) →ₗ[ℝ] (HankelChainRow n d → ℝ) :=
  (hankelChainMatrix n d).mulVecLin

theorem hankelChainMap_def (n d : ℕ) : hankelChainMap n d = (hankelChainMatrix n d).mulVecLin := rfl
@[simp, grind =] theorem hankelChainMap_apply (n d : ℕ) (x : HankelUpperPair n d → ℝ)
    (r : HankelChainRow n d) :
    hankelChainMap n d x r =
      x (hankelFiberEnum n d r.1 ⟨r.2.1 + 1, Nat.add_lt_of_lt_sub r.2.2⟩) -
        x (hankelFiberEnum n d r.1 ⟨r.2.1, Nat.lt_of_lt_pred r.2.2⟩) := by
  rw [hankelChainMap_def, Matrix.mulVecLin_apply]
  simp [Matrix.mulVec, dotProduct, hankelChainMatrix_apply, sub_mul, ite_mul]

/-- `LinearMap.ker (hankelChainMap n d)` consists of vectors constant on each `hankelUpperFiber`. -/
theorem mem_ker_hankelChainMap_iff (n d : ℕ) (x : HankelUpperPair n d → ℝ) :
    x ∈ LinearMap.ker (hankelChainMap n d) ↔
      ∀ (γ : HomogeneousIndex (n + 1) (2 * d)) (p q : HankelUpperPair n d),
        p.1 ∈ hankelUpperFiber n d γ → q.1 ∈ hankelUpperFiber n d γ → x p = x q := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hx γ p q hp hq ↦ ?_, fun hconst ↦ funext fun r ↦ ?_⟩
  · have hzero : ∀ k : Fin (hankelUpperFiber n d γ).card, x (hankelFiberEnum n d γ k) =
        x (hankelFiberEnum n d γ ⟨0, one_le_card_hankelUpperFiber n d γ⟩) := by
      rintro ⟨m, hm⟩; induction m with
      | zero => rfl
      | succ m ih =>
        have hstep := congrFun hx ⟨γ, ⟨m, by omega⟩⟩
        rw [hankelChainMap_apply, Pi.zero_apply, sub_eq_zero] at hstep
        exact hstep.trans (ih (by omega))
    obtain ⟨k₁, rfl⟩ := exists_hankelFiberEnum_eq_of_mem hp
    obtain ⟨k₂, rfl⟩ := exists_hankelFiberEnum_eq_of_mem hq; rw [hzero k₁, hzero k₂]
  · rw [hankelChainMap_apply, Pi.zero_apply, sub_eq_zero]
    exact hconst r.1 _ _ (hankelFiberEnum_val_mem n d r.1 _) (hankelFiberEnum_val_mem n d r.1 _)

/-- Symmetric-matrix Hankel chain constraint operator $\mathcal{A}$ on `SymmFrobenius`. -/
noncomputable def hankelSymmChainMap (n d : ℕ) :
    Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) →ₗ[ℝ] (HankelChainRow n d → ℝ) :=
  (hankelChainMap n d).comp
    ({ toFun := fun X p ↦ X.toMatrix p.1.1 p.1.2, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } :
      Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) →ₗ[ℝ] (HankelUpperPair n d → ℝ))

@[simp, grind =] theorem hankelSymmChainMap_apply (n d : ℕ)
    (X : Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)) (r : HankelChainRow n d) :
    hankelSymmChainMap n d X r = hankelChainMap n d (fun p ↦ X.toMatrix p.1.1 p.1.2) r := rfl

/-- The kernel of `hankelSymmChainMap n d` is precisely `hankelSubspace (n + 1) d`. -/
theorem ker_hankelSymmChainMap (n d : ℕ) :
    LinearMap.ker (hankelSymmChainMap n d) = hankelSubspace (n + 1) d := by
  ext X
  have hker : X ∈ LinearMap.ker (hankelSymmChainMap n d) ↔
      (fun p : HankelUpperPair n d ↦ X.toMatrix p.1.1 p.1.2) ∈
        LinearMap.ker (hankelChainMap n d) := Iff.rfl
  rw [hker, mem_ker_hankelChainMap_iff, mem_hankelSubspace_iff]
  refine ⟨fun h α β α' β' hsum ↦ ?_, fun h γ p q hp hq ↦ h p.1.1 p.1.2 q.1.1 q.1.2
    (((mem_hankelUpperFiber_iff.mp hp).2).trans (mem_hankelUpperFiber_iff.mp hq).2.symm)⟩
  let γ : HomogeneousIndex (n + 1) (2 * d) :=
    ⟨α.1 + β.1, by simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩
  have hsymm_pair : ∀ u v : HomogeneousIndex (n + 1) d,
      X.toMatrix u v = X.toMatrix (min u v) (max u v) ∧
        (min u v).1 + (max u v).1 = u.1 + v.1 := fun u v ↦ by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv]; exact ⟨rfl, rfl⟩
    · rw [min_eq_right hvu, max_eq_left hvu]; exact ⟨X.toMatrix_apply_comm u v, add_comm v.1 u.1⟩
  obtain ⟨hX₁, hsum₁⟩ := hsymm_pair α β; obtain ⟨hX₂, hsum₂⟩ := hsymm_pair α' β'
  rw [hX₁, hX₂]
  exact h γ ⟨(min α β, max α β), min_le_max⟩ ⟨(min α' β', max α' β'), min_le_max⟩
    (mem_hankelUpperFiber_iff.mpr ⟨min_le_max, hsum₁⟩)
    (mem_hankelUpperFiber_iff.mpr ⟨min_le_max, hsum₂.trans hsum.symm⟩)

-- Source: \eqref{eq:ray:complexity-AAT}
/-- **Block-diagonal tridiagonal Gram identity for the Hankel chain operator**. -/
theorem hankelChainMatrix_mul_transpose (n d : ℕ) :
    hankelChainMatrix n d * (hankelChainMatrix n d)ᵀ = Matrix.blockDiagonal'
      fun γ : HomogeneousIndex (n + 1) (2 * d) ↦
        secondDiffTridiag ((hankelUpperFiber n d γ).card - 1) := by
  classical
  ext ⟨γ₁, i₁⟩ ⟨γ₂, i₂⟩; rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hankelChainMatrix_apply, sum_sub_ite_mul_sub_ite,
    hankelFiberEnum_eq_iff]
  by_cases hγ : γ₁ = γ₂
  · subst hγ; rw [Matrix.blockDiagonal'_apply_eq, secondDiffTridiag_apply]
    simp only [true_and, Fin.ext_iff]; exact tridiag_four_ite_eq i₁.1 i₂.1
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hγ]; simp [hγ]

-- Source: \eqref{eq:ray:complexity-AAT}
/-- **Positive definiteness of $\mathcal{A}\mathcal{A}^\top$**. -/
theorem posDef_hankelChainMatrix_mul_transpose (n d : ℕ) :
    (hankelChainMatrix n d * (hankelChainMatrix n d)ᵀ).PosDef := by
  classical
  let M := fun γ : HomogeneousIndex (n + 1) (2 * d) ↦
    secondDiffTridiag ((hankelUpperFiber n d γ).card - 1)
  have hM : ∀ γ, (M γ).PosDef := fun _ ↦ posDef_secondDiffTridiag _
  rw [hankelChainMatrix_mul_transpose]; change (Matrix.blockDiagonal' M).PosDef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_blockDiagonal'_iff.mpr fun γ ↦ (hM γ).isHermitian) fun u hu ↦ ?_
  rw [star_trivial]
  have hquad : u ⬝ᵥ ((Matrix.blockDiagonal' M) *ᵥ u) =
      ∑ k, (fun i ↦ u ⟨k, i⟩) ⬝ᵥ (M k *ᵥ fun i ↦ u ⟨k, i⟩) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_
    exact Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (fun _ _ hk' ↦
      Finset.sum_eq_zero fun _ _ ↦ by rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul])
      |>.trans (by simp only [Matrix.blockDiagonal'_apply_eq])
  rw [hquad]; obtain ⟨⟨k₀, i₀⟩, huk₀⟩ : ∃ x, u x ≠ 0 := by by_contra! hall; exact hu (funext hall)
  exact Finset.sum_pos' (fun k _ ↦ by simpa only [star_trivial] using
      (hM k).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ u ⟨k, i⟩))
    ⟨k₀, Finset.mem_univ k₀, by simpa only [star_trivial] using
      (hM k₀).dotProduct_mulVec_pos (fun h0 ↦ huk₀ (congrFun h0 i₀))⟩

/-- Surjectivity of `hankelChainMap n d` (linear independence of the $m$ chain constraints). -/
theorem hankelChainMap_surjective (n d : ℕ) : Function.Surjective (hankelChainMap n d) := fun y ↦
  let hinj : Function.Injective (hankelChainMatrix n d * (hankelChainMatrix n d)ᵀ).mulVecLin :=
    (posDef_hankelChainMatrix_mul_transpose n d).mulVec_injective
  let ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj y
  ⟨(hankelChainMatrix n d)ᵀ *ᵥ z, by rwa [hankelChainMap_def, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec]⟩

end Papers.arxiv_2605_06854
