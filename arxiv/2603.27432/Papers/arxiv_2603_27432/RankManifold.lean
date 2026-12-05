module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungbae Chun, "The Geometric Cost of
   Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks", arXiv:2603.27432
   (v1), https://arxiv.org/abs/2603.27432v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Rank Manifolds and Constrained Weight Manifolds

This module formalizes Section 2.5 ("Supporting Geometric Results") of Sungbae Chun,
*The Geometric Cost of Normalization: Affine Bounds on the Bayesian Complexity of Neural Networks*
(`arXiv:2603.27432v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2603_27432.rankSet`, `Papers.arxiv_2603_27432.mem_rankSet_iff`:
  the locus $\mathcal{R}_r = \{A \in \mathbb{R}^{m \times d} \mid \mathrm{rk}(A) = r\}$ of real
  $m \times d$ matrices of exact rank $r$.
- `Papers.arxiv_2603_27432.isEmbeddedSubmanifold_rankSet`,
  `Papers.arxiv_2603_27432.exists_inducedManifold_rankSet`:
  for $r \le m$ and $r \le d$, $\mathcal{R}_r$ is a smooth ($C^\omega$) embedded submanifold of
  $\mathbb{R}^{m \times d}$ of dimension $r(m + d - r)$ and codimension $(m - r)(d - r)$, via the
  local Schur complement submersion (`\label{thm:rank_manifold}`, following Guillemin & Pollack,
  Ch. 1, §4, Ex. 13).
- `Papers.arxiv_2603_27432.constrainedWeightSet`,
  `Papers.arxiv_2603_27432.mem_constrainedWeightSet_iff`:
  the constrained weight locus
  $W_{\mathcal{M}, r} = \{W \in \mathbb{R}^{m \times d} \mid \mathrm{rk}(W) = r,\
  \forall x \in \mathcal{M},\ Wx = 0\}$.
- `Papers.arxiv_2603_27432.isEmbeddedSubmanifold_constrainedWeightSet`,
  `Papers.arxiv_2603_27432.exists_inducedManifold_constrainedWeightSet`:
  for $d_s = \dim(\mathrm{span}(\mathcal{M}))$, $r \le m$, and $r \le d - d_s$,
  $W_{\mathcal{M}, r}$ is a smooth ($C^\omega$) embedded submanifold of $\mathbb{R}^{m \times d}$
  of dimension $r(d - d_s + m - r)$.
-/

public section

namespace Papers.arxiv_2603_27432

open Function Module Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Core definitions -/

/-- The set of real `m × d` matrices of exact rank `r`. -/
def rankSet (m d r : ℕ) : Set (Matrix (Fin m) (Fin d) ℝ) :=
  {A | A.rank = r}

/-- Membership characterization for `rankSet`. -/
@[simp]
theorem mem_rankSet_iff {m d r : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} :
    A ∈ rankSet m d r ↔ A.rank = r :=
  Iff.rfl

/-- The constrained rank-`r` weight set `{W ∈ ℝ^{m × d} | rank(W) = r ∧ ∀ x ∈ ℳ, W x = 0}`. -/
def constrainedWeightSet (m : ℕ) {d : ℕ} (ℳ : Set (Fin d → ℝ)) (r : ℕ) :
    Set (Matrix (Fin m) (Fin d) ℝ) :=
  {W | W.rank = r ∧ ∀ x ∈ ℳ, W.mulVec x = 0}

/-- Membership characterization for `constrainedWeightSet`. -/
@[simp]
theorem mem_constrainedWeightSet_iff {m d r : ℕ} {ℳ : Set (Fin d → ℝ)}
    {W : Matrix (Fin m) (Fin d) ℝ} :
    W ∈ constrainedWeightSet m ℳ r ↔ W.rank = r ∧ ∀ x ∈ ℳ, W.mulVec x = 0 :=
  Iff.rfl

/-! ### Block matrix rank and Schur complement rank identity -/

section BlockRank

private def sumPiEquiv {α β : Type*} : (α ⊕ β → ℝ) ≃ₗ[ℝ] (α → ℝ) × (β → ℝ) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv f := by
    ext (i | j) <;> rfl
  right_inv p := by
    ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def submoduleProdEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (P : Submodule ℝ E₁) (Q : Submodule ℝ E₂) :
    P.prod Q ≃ₗ[ℝ] P × Q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rank_fromBlocks_zero₁₂_zero₂₁ {p q s t : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin s) (Fin t) ℝ) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let eDom : (Fin p ⊕ Fin s → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin s → ℝ) := sumPiEquiv
  have hrange :
      (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin).map eDom.toLinearMap =
        (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    ext ⟨u, w⟩
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_range, Matrix.mulVecLin_apply,
      Submodule.mem_prod]
    constructor
    · rintro ⟨v, ⟨z, rfl⟩, hvw⟩
      have hu : A.mulVec (z ∘ Sum.inl) = u := by
        have h1 := congrArg Prod.fst hvw
        ext i
        simpa [eDom, sumPiEquiv, Matrix.fromBlocks, Matrix.mulVec, dotProduct] using congrFun h1 i
      have hw : D.mulVec (z ∘ Sum.inr) = w := by
        have h2 := congrArg Prod.snd hvw
        ext j
        simpa [eDom, sumPiEquiv, Matrix.fromBlocks, Matrix.mulVec, dotProduct] using congrFun h2 j
      exact ⟨⟨z ∘ Sum.inl, hu⟩, ⟨z ∘ Sum.inr, hw⟩⟩
    · rintro ⟨⟨z₁, rfl⟩, ⟨z₂, rfl⟩⟩
      refine ⟨(Matrix.fromBlocks A 0 0 D).mulVec (Sum.elim z₁ z₂), ⟨Sum.elim z₁ z₂, rfl⟩, ?_⟩
      ext i
      · simp [eDom, sumPiEquiv, Matrix.fromBlocks, Matrix.mulVec, dotProduct]
      · simp [eDom, sumPiEquiv, Matrix.fromBlocks, Matrix.mulVec, dotProduct]
  have hfin₁ :
      Module.finrank ℝ ((LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin).map
        eDom.toLinearMap) =
      Module.finrank ℝ (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin) :=
    eDom.finrank_map_eq _
  have hfin₂ : Module.finrank ℝ ((LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin)) =
      A.rank + D.rank :=
    (submoduleProdEquiv _ _).finrank_eq.trans Module.finrank_prod
  rw [Matrix.rank, ← hfin₁, hrange, hfin₂]

private theorem rank_fromBlocks_eq_add_schurComplement {r p q : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin r) (Fin q) ℝ)
    (D : Matrix (Fin p) (Fin r) ℝ) (E : Matrix (Fin p) (Fin q) ℝ) (hB : IsUnit B.det) :
    (Matrix.fromBlocks B C D E).rank = r + (E - D * B⁻¹ * C).rank := by
  cases (B.isUnit_iff_isUnit_det.mpr hB).nonempty_invertible
  rw [Matrix.fromBlocks_eq_of_invertible₁₁ B C D E, Matrix.invOf_eq_nonsing_inv]
  have hL : IsUnit (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 (D * B⁻¹)
      (1 : Matrix (Fin p) (Fin p) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩)
  have hU : IsUnit (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (B⁻¹ * C) 0
      (1 : Matrix (Fin q) (Fin q) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_one, isUnit_one⟩)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_fromBlocks_zero₁₂_zero₂₁, Matrix.rank_of_det_ne_zero hB.ne_zero, Fintype.card_fin]

private theorem rank_eq_zero_iff_eq_zero {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    M.rank = 0 ↔ M = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    ext i j
    have hj := congrFun (DFunLike.congr_fun h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using hj
  · rintro rfl
    ext v i
    simp

end BlockRank

/-! ### Existence of an invertible `r × r` submatrix -/

section SubmatrixMinor

private theorem exists_submatrix_det_ne_zero {m d r : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} (hr : A.rank = r) :
    ∃ (rows : Fin r → Fin m) (cols : Fin r → Fin d), (A.submatrix rows cols).det ≠ 0 := by
  have hcolSel : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      ∃ sel : Fin M.rank → Fin q, LinearIndependent ℝ (M.submatrix id sel).col := by
    intro p q M
    obtain ⟨sC, hsC_sub, hsC_span, hsC_ind⟩ := exists_linearIndependent ℝ (Set.range M.col)
    have : Fintype sC := Set.Finite.fintype ((Set.finite_range M.col).subset hsC_sub)
    have hcard : Fintype.card sC = M.rank := by
      have hsp : Submodule.span ℝ (Set.range ((↑) : sC → Fin p → ℝ)) =
          Submodule.span ℝ (Set.range M.col) := by
        simpa [Subtype.range_coe] using hsC_span
      exact (Module.finrank_eq_card_basis
        ((Basis.span hsC_ind).map (LinearEquiv.ofEq _ _ hsp))).symm.trans
        M.rank_eq_finrank_span_cols.symm
    choose idxOf hidxOf using fun c : sC ↦ hsC_sub c.2
    let eC : Fin M.rank ≃ sC := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨fun t ↦ idxOf (eC t), ?_⟩
    have hcol : (M.submatrix id fun t ↦ idxOf (eC t)).col = fun t ↦ (eC t : Fin p → ℝ) := by
      ext t i
      exact congrFun (hidxOf (eC t)) i
    rw [hcol]
    exact hsC_ind.comp eC eC.injective
  obtain ⟨cols₀, hB_ind⟩ := hcolSel A
  let cols : Fin r → Fin d := cols₀ ∘ finCongr hr.symm
  have hcols_ind : LinearIndependent ℝ (A.submatrix id cols).col :=
    hB_ind.comp _ (finCongr hr.symm).injective
  let B : Matrix (Fin m) (Fin r) ℝ := A.submatrix id cols
  have hBt_rank : Bᵀ.rank = r := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcols_ind, Fintype.card_fin]
  obtain ⟨rows₀, hR_ind⟩ := hcolSel Bᵀ
  let rows : Fin r → Fin m := rows₀ ∘ finCongr hBt_rank.symm
  refine ⟨rows, cols, ?_⟩
  have hM_rows : LinearIndependent ℝ (A.submatrix rows cols).row := by
    have hrow_eq : (A.submatrix rows cols).row =
        (Bᵀ.submatrix id rows₀).col ∘ finCongr hBt_rank.symm := by
      ext t j
      rfl
    rw [hrow_eq]
    exact hR_ind.comp _ (finCongr hBt_rank.symm).injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hM_rows)).ne_zero

private theorem exists_finset_submatrix_isUnit_det {m d r : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} (hr : A.rank = r) :
    ∃ (I : Finset (Fin m)) (J : Finset (Fin d)) (hI : I.card = r) (hJ : J.card = r),
      IsUnit (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
  obtain ⟨rows, cols, hdet⟩ := exists_submatrix_det_ne_zero hr
  have hrows_inj : Injective rows := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext k; simp [hij]))
  have hcols_inj : Injective cols := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun k ↦ by simp [hij])
  let I : Finset (Fin m) := Finset.univ.image rows
  let J : Finset (Fin d) := Finset.univ.image cols
  have hI : I.card = r := by
    rw [Finset.card_image_of_injective _ hrows_inj, Finset.card_univ, Fintype.card_fin]
  have hJ : J.card = r := by
    rw [Finset.card_image_of_injective _ hcols_inj, Finset.card_univ, Fintype.card_fin]
  let fI : Fin r → I := fun t ↦ ⟨rows t, Finset.mem_image_of_mem rows (Finset.mem_univ t)⟩
  let fJ : Fin r → J := fun t ↦ ⟨cols t, Finset.mem_image_of_mem cols (Finset.mem_univ t)⟩
  have hfI_bij : Bijective fI :=
    (Fintype.bijective_iff_injective_and_card fI).2
      ⟨fun i j h ↦ hrows_inj (congrArg Subtype.val h), by simp [hI]⟩
  have hfJ_bij : Bijective fJ :=
    (Fintype.bijective_iff_injective_and_card fJ).2
      ⟨fun i j h ↦ hcols_inj (congrArg Subtype.val h), by simp [hJ]⟩
  let σ : Equiv.Perm (Fin r) :=
    (Equiv.ofBijective fI hfI_bij).trans (I.orderIsoOfFin hI).toEquiv.symm
  let τ : Equiv.Perm (Fin r) :=
    (Equiv.ofBijective fJ hfJ_bij).trans (J.orderIsoOfFin hJ).toEquiv.symm
  have hsub : A.submatrix rows cols =
      (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix σ τ := by
    ext i j
    have hσi : (I.orderEmbOfFin hI) (σ i) = rows i :=
      congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply (fI i))
    have hτj : (J.orderEmbOfFin hJ) (τ j) = cols j :=
      congrArg Subtype.val ((J.orderIsoOfFin hJ).apply_symm_apply (fJ j))
    simp [hσi, hτj]
  refine ⟨I, J, hI, hJ, isUnit_iff_ne_zero.2 fun h0 ↦ hdet ?_⟩
  let M₀ := A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)
  have hsplit : M₀.submatrix σ τ = (M₀.submatrix σ id).submatrix id τ := by
    ext i j
    rfl
  rw [hsub, hsplit, ← Matrix.det_transpose ((M₀.submatrix σ id).submatrix id τ),
    Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose, Matrix.det_permute,
    h0, mul_zero, mul_zero]

end SubmatrixMinor

/-! ### Local Schur complement submersion and Theorem 2 (`thm:rank_manifold`) -/

section RankManifold

private noncomputable def complIndexEquiv {n r : ℕ} (hrn : r ≤ n) (S : Finset (Fin n))
    (hS : S.card = r) (hSc : Sᶜ.card = n - r) : (Fin r ⊕ Fin (n - r)) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (S.orderEmbOfFin hS) (Sᶜ.orderEmbOfFin hSc)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.add_sub_of_le hrn]⟩
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl ((S.orderEmbOfFin hS).injective h)
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      have hmem : (Sᶜ.orderEmbOfFin hSc) j₂ ∈ S := h ▸ Finset.orderEmbOfFin_mem S hS i₁
      exact absurd hmem (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ hSc j₂))
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      have hmem : (Sᶜ.orderEmbOfFin hSc) j₁ ∈ S := h.symm ▸ Finset.orderEmbOfFin_mem S hS i₂
      exact absurd hmem (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ hSc j₁))
    · exact congrArg Sum.inr ((Sᶜ.orderEmbOfFin hSc).injective h)

private def flatMatrixEquiv (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] (Fin (p * q) → ℝ) where
  toFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv M := by
    ext i j
    simp
  right_inv v := by
    ext k
    dsimp only [Matrix.of_apply]
    rw [finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def blockB {m d r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (J : Finset (Fin d)) (hJ : J.card = r) (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)

private noncomputable def blockC {m d r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (J : Finset (Fin d)) (hJc : Jᶜ.card = d - r) (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin r) (Fin (d - r)) ℝ :=
  A.submatrix (I.orderEmbOfFin hI) (Jᶜ.orderEmbOfFin hJc)

private noncomputable def blockD {m d r : ℕ} (I : Finset (Fin m)) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin (m - r)) (Fin r) ℝ :=
  A.submatrix (Iᶜ.orderEmbOfFin hIc) (J.orderEmbOfFin hJ)

private noncomputable def blockE {m d r : ℕ} (I : Finset (Fin m)) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJc : Jᶜ.card = d - r) (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin (m - r)) (Fin (d - r)) ℝ :=
  A.submatrix (Iᶜ.orderEmbOfFin hIc) (Jᶜ.orderEmbOfFin hJc)

private theorem fromBlocks_eq_submatrix_complIndexEquiv {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d)
    (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (hJc : Jᶜ.card = d - r)
    (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.fromBlocks (blockB I hI J hJ A) (blockC I hI J hJc A)
      (blockD I hIc J hJ A) (blockE I hIc J hJc A) =
      A.submatrix (complIndexEquiv hrm I hI hIc) (complIndexEquiv hrd J hJ hJc) := by
  ext (i | i) (j | j) <;> rfl

private def chartDomain {m d r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (J : Finset (Fin d)) (hJ : J.card = r) : Set (Matrix (Fin m) (Fin d) ℝ) :=
  {A | IsUnit (blockB I hI J hJ A).det}

private noncomputable def schurMatrix {m d r : ℕ}
    (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (hJc : Jᶜ.card = d - r)
    (A : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin (m - r)) (Fin (d - r)) ℝ :=
  blockE I hIc J hJc A - blockD I hIc J hJ A * (blockB I hI J hJ A)⁻¹ * blockC I hI J hJc A

private noncomputable def schurComplement {m d r : ℕ}
    (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (hJc : Jᶜ.card = d - r)
    (A : Matrix (Fin m) (Fin d) ℝ) : Fin ((m - r) * (d - r)) → ℝ :=
  flatMatrixEquiv (m - r) (d - r) (schurMatrix I hI hIc J hJ hJc A)

private theorem rankSet_inter_chartDomain_eq {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d)
    (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (hJc : Jᶜ.card = d - r) :
    rankSet m d r ∩ chartDomain I hI J hJ =
      {A ∈ chartDomain I hI J hJ | schurComplement I hI hIc J hJ hJc A = 0} := by
  ext A
  simp only [mem_inter_iff, mem_rankSet_iff, mem_ofPred_eq, and_comm (a := A.rank = r)]
  refine and_congr_right fun hA ↦ ?_
  have hrank : A.rank = r + (schurMatrix I hI hIc J hJ hJc A).rank := by
    calc A.rank
      _ = (A.submatrix (complIndexEquiv hrm I hI hIc) (complIndexEquiv hrd J hJ hJc)).rank :=
          (Matrix.rank_submatrix A _ _).symm
      _ = (Matrix.fromBlocks (blockB I hI J hJ A) (blockC I hI J hJc A)
            (blockD I hIc J hJ A) (blockE I hIc J hJc A)).rank := by
          rw [fromBlocks_eq_submatrix_complIndexEquiv]
      _ = r + (schurMatrix I hI hIc J hJ hJc A).rank :=
          rank_fromBlocks_eq_add_schurComplement _ _ _ _ hA
  rw [hrank, Nat.add_eq_left, rank_eq_zero_iff_eq_zero]
  exact ⟨fun h ↦ by simp [schurComplement, h],
    fun h ↦ (flatMatrixEquiv (m - r) (d - r)).injective (by simpa [schurComplement] using h)⟩

private theorem contDiff_entry {p q : ℕ} (i : Fin p) (j : Fin q) :
    ContDiff ℝ ⊤ fun M : Matrix (Fin p) (Fin q) ℝ ↦ M i j :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff

private theorem contDiff_det_blockB {m d r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (J : Finset (Fin d)) (hJ : J.card = r) :
    ContDiff ℝ ⊤ fun A : Matrix (Fin m) (Fin d) ℝ ↦ (blockB I hI J hJ A).det :=
  ContDiff.matrix_det fun i j ↦ contDiff_entry (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)

private theorem isOpen_chartDomain {m d r : ℕ} (I : Finset (Fin m)) (hI : I.card = r)
    (J : Finset (Fin d)) (hJ : J.card = r) : IsOpen (chartDomain I hI J hJ) := by
  have hset : chartDomain I hI J hJ =
      {A : Matrix (Fin m) (Fin d) ℝ | (blockB I hI J hJ A).det ≠ 0} := by
    ext A
    exact isUnit_iff_ne_zero
  rw [hset]
  exact isOpen_ne.preimage (contDiff_det_blockB I hI J hJ).continuous

private theorem contDiffOn_schurComplement {m d r : ℕ}
    (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (hJc : Jᶜ.card = d - r) :
    ContDiffOn ℝ ⊤ (schurComplement I hI hIc J hJ hJc) (chartDomain I hI J hJ) := by
  have hB_entry : ∀ i j, ContDiff ℝ ⊤ fun A : Matrix (Fin m) (Fin d) ℝ ↦ blockB I hI J hJ A i j :=
    fun i j ↦ contDiff_entry (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)
  have hC_entry : ∀ i j, ContDiff ℝ ⊤ fun A : Matrix (Fin m) (Fin d) ℝ ↦ blockC I hI J hJc A i j :=
    fun i j ↦ contDiff_entry (I.orderEmbOfFin hI i) (Jᶜ.orderEmbOfFin hJc j)
  have hD_entry : ∀ i j, ContDiff ℝ ⊤ fun A : Matrix (Fin m) (Fin d) ℝ ↦ blockD I hIc J hJ A i j :=
    fun i j ↦ contDiff_entry (Iᶜ.orderEmbOfFin hIc i) (J.orderEmbOfFin hJ j)
  have hE_entry : ∀ i j, ContDiff ℝ ⊤ fun A : Matrix (Fin m) (Fin d) ℝ ↦ blockE I hIc J hJc A i j :=
    fun i j ↦ contDiff_entry (Iᶜ.orderEmbOfFin hIc i) (Jᶜ.orderEmbOfFin hJc j)
  have hdet_inv : ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ ((blockB I hI J hJ A).det)⁻¹)
      (chartDomain I hI J hJ) :=
    (contDiffOn_inv ℝ).comp (contDiff_det_blockB I hI J hJ).contDiffOn fun A hA ↦ hA.ne_zero
  have hadj_entry : ∀ i j, ContDiff ℝ ⊤
      fun A : Matrix (Fin m) (Fin d) ℝ ↦ (blockB I hI J hJ A).adjugate i j := by
    intro i j
    have hcof : ContDiff ℝ ⊤ fun A : Matrix (Fin m) (Fin d) ℝ ↦
        ((blockB I hI J hJ A).updateRow j (Pi.single i 1)).det := by
      refine ContDiff.matrix_det fun a b ↦ ?_
      by_cases ha : a = j
      · subst ha
        simp only [Matrix.updateRow_self]
        exact contDiff_const
      · simp only [Matrix.updateRow_ne ha]
        exact hB_entry a b
    simpa [Matrix.adjugate_apply, Matrix.cramer_apply] using hcof
  have hBinv_entry : ∀ i j, ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ (blockB I hI J hJ A)⁻¹ i j)
      (chartDomain I hI J hJ) := by
    intro i j
    have hfun : (fun A : Matrix (Fin m) (Fin d) ℝ ↦ (blockB I hI J hJ A)⁻¹ i j) =
        fun A ↦ ((blockB I hI J hJ A).det)⁻¹ * (blockB I hI J hJ A).adjugate i j := by
      ext A
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hfun]
    exact hdet_inv.mul (hadj_entry i j).contDiffOn
  have hschur_entry : ∀ i j, ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin m) (Fin d) ℝ ↦ schurMatrix I hI hIc J hJ hJc A i j)
      (chartDomain I hI J hJ) := by
    intro i j
    simp only [schurMatrix, Matrix.sub_apply, Matrix.mul_apply]
    refine (hE_entry i j).contDiffOn.sub (ContDiffOn.sum fun l _ ↦ ?_)
    exact (ContDiffOn.sum fun k _ ↦ (hD_entry i k).contDiffOn.mul (hBinv_entry k l)).mul
      (hC_entry l j).contDiffOn
  rw [contDiffOn_pi]
  intro k
  exact hschur_entry (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private theorem surjective_mfderiv_schurComplement {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d)
    (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = m - r)
    (J : Finset (Fin d)) (hJ : J.card = r) (hJc : Jᶜ.card = d - r)
    {A₀ : Matrix (Fin m) (Fin d) ℝ} (hA₀ : A₀ ∈ chartDomain I hI J hJ) :
    Surjective (mfderiv 𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ)
      𝓘(ℝ, Fin ((m - r) * (d - r)) → ℝ) (schurComplement I hI hIc J hJ hJc) A₀) := by
  let eRow := complIndexEquiv hrm I hI hIc
  let eCol := complIndexEquiv hrd J hJ hJc
  let embedE : Matrix (Fin (m - r)) (Fin (d - r)) ℝ → Matrix (Fin m) (Fin d) ℝ :=
    fun ΔE ↦ (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 0 0 ΔE).submatrix
      eRow.symm eCol.symm
  have hB_pert : ∀ ΔE, blockB I hI J hJ (A₀ + embedE ΔE) = blockB I hI J hJ A₀ := by
    intro ΔE
    ext i j
    have hi : eRow.symm (I.orderEmbOfFin hI i) = Sum.inl i := eRow.symm_apply_eq.2 rfl
    have hj : eCol.symm (J.orderEmbOfFin hJ j) = Sum.inl j := eCol.symm_apply_eq.2 rfl
    simp [blockB, embedE, hi, hj]
  have hC_pert : ∀ ΔE, blockC I hI J hJc (A₀ + embedE ΔE) = blockC I hI J hJc A₀ := by
    intro ΔE
    ext i j
    have hi : eRow.symm (I.orderEmbOfFin hI i) = Sum.inl i := eRow.symm_apply_eq.2 rfl
    have hj : eCol.symm (Jᶜ.orderEmbOfFin hJc j) = Sum.inr j := eCol.symm_apply_eq.2 rfl
    simp [blockC, embedE, hi, hj]
  have hD_pert : ∀ ΔE, blockD I hIc J hJ (A₀ + embedE ΔE) = blockD I hIc J hJ A₀ := by
    intro ΔE
    ext i j
    have hi : eRow.symm (Iᶜ.orderEmbOfFin hIc i) = Sum.inr i := eRow.symm_apply_eq.2 rfl
    have hj : eCol.symm (J.orderEmbOfFin hJ j) = Sum.inl j := eCol.symm_apply_eq.2 rfl
    simp [blockD, embedE, hi, hj]
  have hE_pert : ∀ ΔE, blockE I hIc J hJc (A₀ + embedE ΔE) = blockE I hIc J hJc A₀ + ΔE := by
    intro ΔE
    ext i j
    have hi : eRow.symm (Iᶜ.orderEmbOfFin hIc i) = Sum.inr i := eRow.symm_apply_eq.2 rfl
    have hj : eCol.symm (Jᶜ.orderEmbOfFin hJc j) = Sum.inr j := eCol.symm_apply_eq.2 rfl
    simp [blockE, embedE, hi, hj]
  have hschur_pert : ∀ ΔE, schurComplement I hI hIc J hJ hJc (A₀ + embedE ΔE) =
      schurComplement I hI hIc J hJ hJc A₀ + flatMatrixEquiv (m - r) (d - r) ΔE := by
    intro ΔE
    have hmat : schurMatrix I hI hIc J hJ hJc (A₀ + embedE ΔE) =
        schurMatrix I hI hIc J hJ hJc A₀ + ΔE := by
      simp only [schurMatrix, hB_pert, hC_pert, hD_pert, hE_pert]
      abel
    simp [schurComplement, hmat, map_add]
  have hdiff : DifferentiableAt ℝ (schurComplement I hI hIc J hJ hJc) A₀ :=
    ((contDiffOn_schurComplement I hI hIc J hJ hJc).differentiableOn (by simp)).differentiableAt
      ((isOpen_chartDomain I hI J hJ).mem_nhds hA₀)
  intro v
  let v₀ : Fin ((m - r) * (d - r)) → ℝ :=
    NormedSpace.fromTangentSpace (schurComplement I hI hIc J hJ hJc A₀) v
  let ΔE := (flatMatrixEquiv (m - r) (d - r)).symm v₀
  refine ⟨(NormedSpace.fromTangentSpace A₀).symm (embedE ΔE), ?_⟩
  rw [mfderiv_eq_fderiv]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  suffices hfd : (fderiv ℝ (schurComplement I hI hIc J hJ hJc) A₀) (embedE ΔE) = v₀ by
    rw [hfd]
    exact (NormedSpace.fromTangentSpace _).symm_apply_apply v
  have hline : HasFDerivAt (fun t : ℝ ↦ A₀ + t • embedE ΔE)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (embedE ΔE)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (embedE ΔE)).const_add A₀
  have hcomp₁ : HasFDerivAt (fun t : ℝ ↦ schurComplement I hI hIc J hJ hJc (A₀ + t • embedE ΔE))
      ((fderiv ℝ (schurComplement I hI hIc J hJ hJc) A₀).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (embedE ΔE))) 0 := by
    have hdiff0 : DifferentiableAt ℝ (schurComplement I hI hIc J hJ hJc)
        (A₀ + (0 : ℝ) • embedE ΔE) := by
      simpa using hdiff
    simpa using hdiff0.hasFDerivAt.comp (0 : ℝ) hline
  have hcomp₂ : HasFDerivAt (fun t : ℝ ↦ schurComplement I hI hIc J hJ hJc A₀ + t • v₀)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v₀) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const v₀).const_add (schurComplement I hI hIc J hJ hJc A₀)
  have heq_fun : (fun t : ℝ ↦ schurComplement I hI hIc J hJ hJc (A₀ + t • embedE ΔE)) =
      fun t : ℝ ↦ schurComplement I hI hIc J hJ hJc A₀ + t • v₀ := by
    ext t
    have hsmul : t • embedE ΔE = embedE (t • ΔE) := by
      ext i j
      rcases h1 : eRow.symm i with a | a <;> rcases h2 : eCol.symm j with b | b <;>
        simp [embedE, Matrix.fromBlocks, h1, h2]
    rw [hsmul, hschur_pert]
    simp [ΔE, map_smul]
  rw [heq_fun] at hcomp₁
  simpa using DFunLike.congr_fun (hcomp₁.unique hcomp₂) (1 : ℝ)

private theorem finrank_matrix_sub_rank_dim {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d) :
    Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) - r * (m + d - r) = (m - r) * (d - r) := by
  have hfin : Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) = m * d := by
    simp [Module.finrank_matrix]
  have hid : m * d = r * (m + d - r) + (m - r) * (d - r) := by
    zify [hrm, hrd, show r ≤ m + d by omega]
    ring
  omega

private theorem rank_dim_le_finrank_matrix {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d) :
    r * (m + d - r) ≤ Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) := by
  have hfin : Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) = m * d := by
    simp [Module.finrank_matrix]
  have hid : m * d = r * (m + d - r) + (m - r) * (d - r) := by
    zify [hrm, hrd, show r ≤ m + d by omega]
    ring
  omega

/-- **Theorem 2 (`thm:rank_manifold`, Rank Manifold Codimension).** For `r ≤ m` and `r ≤ d`, the set
`rankSet m d r = {A : Matrix (Fin m) (Fin d) ℝ | A.rank = r}` is a smooth (`C^ω`) embedded
submanifold of `Matrix (Fin m) (Fin d) ℝ` of dimension `r * (m + d - r)` and codimension
`(m - r) * (d - r)`. -/
theorem isEmbeddedSubmanifold_rankSet {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ) ⊤
      (r * (m + d - r)) (rankSet m d r) := by
  have hcod := finrank_matrix_sub_rank_dim hrm hrd
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion le_top
    (rank_dim_le_finrank_matrix hrm hrd) fun A₀ hA₀ ↦ ?_
  obtain ⟨I, J, hI, hJ, hB₀⟩ := exists_finset_submatrix_isUnit_det hA₀
  have hIc : Iᶜ.card = m - r := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hJc : Jᶜ.card = d - r := by rw [Finset.card_compl, Fintype.card_fin, hJ]
  let eCod : (Fin (Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) - r * (m + d - r)) → ℝ) ≃L[ℝ]
      (Fin ((m - r) * (d - r)) → ℝ) :=
    (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr hcod)).toContinuousLinearEquiv
  let g : Matrix (Fin m) (Fin d) ℝ →
      (Fin (Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) - r * (m + d - r)) → ℝ) :=
    fun A ↦ eCod.symm (schurComplement I hI hIc J hJ hJc A)
  refine ⟨chartDomain I hI J hJ, g, isOpen_chartDomain I hI J hJ, hB₀,
    contMDiffOn_iff_contDiffOn.mpr
      (eCod.symm.contDiff.comp_contDiffOn (contDiffOn_schurComplement I hI hIc J hJ hJc)), ?_, ?_⟩
  · rw [rankSet_inter_chartDomain_eq hrm hrd I hI hIc J hJ hJc]
    ext A
    simp only [mem_ofPred_eq, g, map_eq_zero_iff eCod.symm eCod.symm.injective]
  · have hmf : mfderiv 𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (Matrix (Fin m) (Fin d) ℝ) - r * (m + d - r)) → ℝ) g A₀ =
        eCod.symm.toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ)
            𝓘(ℝ, Fin ((m - r) * (d - r)) → ℝ) (schurComplement I hI hIc J hJ hJc) A₀) := by
      have hg_diff : DifferentiableAt ℝ (schurComplement I hI hIc J hJ hJc) A₀ :=
        ((contDiffOn_schurComplement I hI hIc J hJ hJc).differentiableOn (by simp)).differentiableAt
          ((isOpen_chartDomain I hI J hJ).mem_nhds hB₀)
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      have hcomp := (eCod.symm.hasFDerivAt.comp A₀ hg_diff.hasFDerivAt).fderiv
      ext v
      change (NormedSpace.fromTangentSpace (g A₀)).symm
          (fderiv ℝ g A₀ (NormedSpace.fromTangentSpace A₀ v)) =
        eCod.symm ((NormedSpace.fromTangentSpace (schurComplement I hI hIc J hJ hJc A₀)).symm
          (fderiv ℝ (schurComplement I hI hIc J hJ hJc) A₀ (NormedSpace.fromTangentSpace A₀ v)))
      exact DFunLike.congr_fun hcomp (NormedSpace.fromTangentSpace A₀ v)
    rw [hmf]
    exact eCod.symm.surjective.comp
      (surjective_mfderiv_schurComplement hrm hrd I hI hIc J hJ hJc hB₀)

/-- Induced smooth (`C^ω`) manifold structure and smooth embedding of `rankSet m d r` into
`Matrix (Fin m) (Fin d) ℝ`. -/
theorem exists_inducedManifold_rankSet {m d r : ℕ} (hrm : r ≤ m) (hrd : r ≤ d) :
    ∃ C : ChartedSpace (Fin (r * (m + d - r)) → ℝ) (rankSet m d r),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (r * (m + d - r)) → ℝ) ⊤ (rankSet m d r) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (r * (m + d - r)) → ℝ)
        𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ) ⊤ (Subtype.val : rankSet m d r → Matrix (Fin m) (Fin d) ℝ) :=
  (isEmbeddedSubmanifold_rankSet hrm hrd).exists_inducedManifold_smoothEmbedding

end RankManifold

/-! ### Constrained weight manifold dimension and Theorem 3 (`thm:constrained_weight`) -/

section ConstrainedWeight

private theorem isEmbeddedSubmanifold_preimage_cle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ∞ω} {k : ℕ} {Z : Set F} (L : E ≃L[ℝ] F)
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F) r k Z) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r k (L ⁻¹' Z) := by
  have hfin : Module.finrank ℝ E = Module.finrank ℝ F := L.toLinearEquiv.finrank_eq
  rw [Manifold.isEmbeddedSubmanifold_def] at hZ ⊢
  refine ⟨hfin ▸ hZ.1, fun y hy ↦ ?_⟩
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hZ.2 (L y) hy
  let G_E := Fin (Module.finrank ℝ E - k) → ℝ
  let G_F := Fin (Module.finrank ℝ F - k) → ℝ
  let Ψ : G_F ≃L[ℝ] G_E :=
    (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr (by rw [hfin]))).toContinuousLinearEquiv
  let P : ((Fin k → ℝ) × G_F) ≃L[ℝ] ((Fin k → ℝ) × G_E) :=
    (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr Ψ
  let e' : OpenPartialHomeomorph E ((Fin k → ℝ) × G_E) :=
    (L.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph P.toHomeomorph
  have hye' : y ∈ e'.source := hysrc
  have hslice' : TauCeti.IsSliceChart e' (Set.univ ×ˢ ({0} : Set G_E)) (L ⁻¹' Z) := by
    refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    have hLz : L z ∈ e.source := hz
    rw [mem_preimage, hslice.mem_iff hLz]
    simp only [e', P, Homeomorph.transOpenPartialHomeomorph_apply,
      OpenPartialHomeomorph.transHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph,
      Function.comp_apply, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
      mem_prod, mem_univ, mem_singleton_iff, true_and, map_eq_zero_iff Ψ Ψ.injective]
  have he'_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin k → ℝ) × G_E) r e' e'.source := by
    rw [contMDiffOn_iff_contDiffOn]
    have h1 : ContDiffOn ℝ r (fun z ↦ e (L z)) (L ⁻¹' e.source) :=
      (contMDiffOn_iff_contDiffOn.mp he).comp L.contDiff.contDiffOn fun _ hz ↦ hz
    exact P.contDiff.comp_contDiffOn h1
  have he'_symm_smooth : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × G_E) 𝓘(ℝ, E) r e'.symm e'.target := by
    rw [contMDiffOn_iff_contDiffOn]
    have h1 : ContDiffOn ℝ r e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm
    have h2 : ContDiffOn ℝ r (e.symm ∘ P.symm) (P.symm ⁻¹' e.target) :=
      h1.comp P.symm.contDiff.contDiffOn fun _ hw ↦ hw
    exact L.symm.contDiff.comp_contDiffOn h2
  exact ⟨e', hye', hslice', he'_smooth, he'_symm_smooth⟩

private theorem rank_submatrix_inr_of_submatrix_inl_eq_zero {m d₁ d₂ : ℕ}
    {M : Matrix (Fin m) (Fin d₁ ⊕ Fin d₂) ℝ} (hzero : M.submatrix id Sum.inl = 0) :
    M.rank = (M.submatrix id Sum.inr).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine congrArg (fun S : Submodule ℝ (Fin m → ℝ) ↦ Module.finrank ℝ S) (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨j | j, rfl⟩
    · have hcol : M.col (Sum.inl j) = 0 := by
        ext i
        exact congrFun (congrFun hzero i) j
      rw [hcol]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨j, rfl⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨Sum.inr j, rfl⟩

private theorem exists_basis_equiv_span {d : ℕ} (ℳ : Set (Fin d → ℝ)) :
    ∃ (B : Matrix (Fin d)
        (Fin (Module.finrank ℝ (Submodule.span ℝ ℳ)) ⊕
          Fin (d - Module.finrank ℝ (Submodule.span ℝ ℳ))) ℝ)
      (B' : Matrix (Fin d) (Fin d) ℝ)
      (eIdx : (Fin (Module.finrank ℝ (Submodule.span ℝ ℳ)) ⊕
        Fin (d - Module.finrank ℝ (Submodule.span ℝ ℳ))) ≃ Fin d),
      B = B'.submatrix id eIdx ∧
      IsUnit B'.det ∧
      ∀ (m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ),
        (∀ x ∈ ℳ, W.mulVec x = 0) ↔ (W * B).submatrix id Sum.inl = 0 := by
  set ds := Module.finrank ℝ (Submodule.span ℝ ℳ)
  let S : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ ℳ
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hdim : ds + Module.finrank ℝ T = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [hST.sup_eq_top, hST.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    exact h.symm
  have hT_dim : Module.finrank ℝ T = d - ds := Nat.eq_sub_of_add_eq' hdim
  let bS : Basis (Fin ds) ℝ S := Module.finBasis ℝ S
  let bT : Basis (Fin (d - ds)) ℝ T := (Module.finBasis ℝ T).reindex (finCongr hT_dim)
  let ψ_lin : ((Fin ds → ℝ) × (Fin (d - ds) → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
    (S.subtype.comp bS.equivFun.symm.toLinearMap).coprod
      (T.subtype.comp bT.equivFun.symm.toLinearMap)
  have hψ_bij : Bijective ψ_lin := by
    refine ⟨(injective_iff_map_eq_zero ψ_lin).2 fun ⟨u, v⟩ h ↦ ?_, fun x ↦ ?_⟩
    · have ha : (bS.equivFun.symm u : Fin d → ℝ) = -(bT.equivFun.symm v : Fin d → ℝ) :=
        eq_neg_of_add_eq_zero_left h
      have hmem : (bS.equivFun.symm u : Fin d → ℝ) ∈ S ⊓ T :=
        ⟨(bS.equivFun.symm u).2, ha ▸ T.neg_mem (bT.equivFun.symm v).2⟩
      rw [hST.inf_eq_bot, Submodule.mem_bot] at hmem
      have hu : u = 0 := bS.equivFun.symm.injective (Subtype.ext (by simpa using hmem))
      have hv0 : (bT.equivFun.symm v : Fin d → ℝ) = 0 := by
        calc (bT.equivFun.symm v : Fin d → ℝ)
          _ = 0 + (bT.equivFun.symm v : Fin d → ℝ) := (zero_add _).symm
          _ = (bS.equivFun.symm u : Fin d → ℝ) + (bT.equivFun.symm v : Fin d → ℝ) := by rw [hmem]
          _ = 0 := h
      have hv : v = 0 := bT.equivFun.symm.injective (Subtype.ext (by simpa using hv0))
      exact Prod.ext hu hv
    · have hx : x ∈ S ⊔ T := by
        rw [hST.sup_eq_top]
        trivial
      obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨(bS.equivFun ⟨s, hs⟩, bT.equivFun ⟨t, ht⟩), ?_⟩
      simp [ψ_lin]
  let ψ : ((Fin ds → ℝ) × (Fin (d - ds) → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofBijective ψ_lin hψ_bij
  let B : Matrix (Fin d) (Fin ds ⊕ Fin (d - ds)) ℝ :=
    Matrix.of fun k idx ↦
      ψ (Sum.elim (fun i ↦ (Pi.single i 1, 0)) (fun j ↦ (0, Pi.single j 1)) idx) k
  have hB_mulVec : ∀ (u : Fin ds → ℝ) (v : Fin (d - ds) → ℝ),
      B.mulVec (Sum.elim u v) = ψ (u, v) := by
    intro u v
    have hlin : (u, v) =
        (∑ i : Fin ds, u i • (Pi.single i 1, (0 : Fin (d - ds) → ℝ))) +
        (∑ j : Fin (d - ds), v j • ((0 : Fin ds → ℝ), Pi.single j 1)) := by
      refine Prod.ext ?_ ?_
      · ext i
        simp [Prod.fst_sum, Pi.single_apply]
      · ext j
        simp [Prod.snd_sum, Pi.single_apply]
    have hψ := congrArg ψ hlin
    rw [map_add, map_sum, map_sum] at hψ
    ext k
    have hk := congrFun hψ k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul] at hk
    simpa [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm] using hk.symm
  let eIdx : (Fin ds ⊕ Fin (d - ds)) ≃ Fin d :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le (show ds ≤ d by omega)])
  let B' : Matrix (Fin d) (Fin d) ℝ := B.submatrix id eIdx.symm
  have hB_eq : B = B'.submatrix id eIdx := by
    ext k idx
    simp [B']
  have hB'_inj : Injective B'.mulVec := by
    intro x₁ x₂ h
    let z₁ : Fin ds ⊕ Fin (d - ds) → ℝ := x₁ ∘ eIdx
    let z₂ : Fin ds ⊕ Fin (d - ds) → ℝ := x₂ ∘ eIdx
    have hz₁ : z₁ = Sum.elim (z₁ ∘ Sum.inl) (z₁ ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    have hz₂ : z₂ = Sum.elim (z₂ ∘ Sum.inl) (z₂ ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    have hmul₁ : B'.mulVec x₁ = B.mulVec z₁ := by
      ext k
      simp only [B', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      exact (eIdx.sum_comp fun k' ↦ B' k k' * x₁ k').symm.trans <|
        Finset.sum_congr rfl fun idx _ ↦ by
          have hb : B' k (eIdx idx) = B k idx := by simp [B']
          rw [hb]
          rfl
    have hmul₂ : B'.mulVec x₂ = B.mulVec z₂ := by
      ext k
      simp only [B', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      exact (eIdx.sum_comp fun k' ↦ B' k k' * x₂ k').symm.trans <|
        Finset.sum_congr rfl fun idx _ ↦ by
          have hb : B' k (eIdx idx) = B k idx := by simp [B']
          rw [hb]
          rfl
    rw [hmul₁, hmul₂, hz₁, hz₂, hB_mulVec, hB_mulVec] at h
    have hp := ψ.injective h
    have hp1 : z₁ ∘ Sum.inl = z₂ ∘ Sum.inl := congrArg Prod.fst hp
    have hp2 : z₁ ∘ Sum.inr = z₂ ∘ Sum.inr := congrArg Prod.snd hp
    have hz_eq : z₁ = z₂ := by
      rw [hz₁, hz₂, hp1, hp2]
    ext i
    simpa [z₁, z₂] using congrFun hz_eq (eIdx.symm i)
  have hB'_det : IsUnit B'.det := by
    have hinj : Injective B'.mulVecLin := hB'_inj
    have hsurj : Surjective B'.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    let eB' := LinearEquiv.ofBijective B'.mulVecLin ⟨hinj, hsurj⟩
    let C' : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ eB'.symm (Pi.single j 1) i
    have hBC : B' * C' = 1 := by
      ext i j
      have hcol : B'.mulVec (C'.col j) = Pi.single j 1 :=
        eB'.apply_symm_apply (Pi.single j 1)
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congrFun hcol i
    exact Matrix.isUnit_det_of_right_inverse hBC
  refine ⟨B, B', eIdx, hB_eq, hB'_det, fun m W ↦ ?_⟩
  have hspan : (∀ x ∈ ℳ, W.mulVec x = 0) ↔ ∀ x ∈ S, W.mulVec x = 0 := by
    have hsub : ℳ ⊆ (LinearMap.ker W.mulVecLin : Set (Fin d → ℝ)) ↔
        S ≤ LinearMap.ker W.mulVecLin := Submodule.span_le.symm
    simpa [S, Set.subset_def, IsConcreteLE.le_iff, LinearMap.mem_ker] using hsub
  rw [hspan]
  constructor
  · intro hS
    ext r i
    have hcol : B.col (Sum.inl i) = ψ (Pi.single i 1, 0) := by
      ext k
      have h1 := congrFun (hB_mulVec (Pi.single i 1) 0) k
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] using h1
    have hmem : B.col (Sum.inl i) ∈ S := by
      rw [hcol]
      change (bS.equivFun.symm (Pi.single i 1) : Fin d → ℝ) +
        (bT.equivFun.symm 0 : Fin d → ℝ) ∈ S
      simp
    have h0 := hS _ hmem
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun h0 r
  · intro hW x hxS
    have hproj : ψ (bS.equivFun ⟨x, hxS⟩, 0) = x := by
      change (bS.equivFun.symm (bS.equivFun ⟨x, hxS⟩) : Fin d → ℝ) +
        (bT.equivFun.symm 0 : Fin d → ℝ) = x
      simp
    rw [← hproj, ← hB_mulVec, Matrix.mulVec_mulVec]
    ext r
    change ∑ idx : Fin ds ⊕ Fin (d - ds),
      (W * B) r idx * Sum.elim (bS.equivFun ⟨x, hxS⟩) (0 : Fin (d - ds) → ℝ) idx = 0
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hri : (W * B) r (Sum.inl i) = 0 := congrFun (congrFun hW r) i
    simp [hri]

private theorem isEmbeddedSubmanifold_prod_self {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {r : ℕ∞ω} {k : ℕ} {Z : Set (F₁ × F₂)}
    (hZ : Manifold.IsEmbeddedSubmanifold (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) r k Z) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F₁ × F₂) r k Z := by
  rw [Manifold.isEmbeddedSubmanifold_def] at hZ ⊢
  refine ⟨by simpa only [Module.finrank_prod] using hZ.1, fun y hy ↦ ?_⟩
  obtain ⟨e, hysrc, hslice, he, hesymm⟩ := hZ.2 y hy
  have hcs : chartedSpaceSelf (F₁ × F₂) = prodChartedSpace F₁ F₁ F₂ F₂ := chartedSpaceSelf_prod.symm
  have hmc : 𝓘(ℝ, F₁ × F₂) = 𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂) :=
    modelWithCornersSelf_prod (E := F₁) (F := F₂)
  refine ⟨e, hysrc, hslice, ?_, ?_⟩
  · rw [hmc, hcs]
    exact he
  · rw [hmc, hcs]
    exact hesymm

/-- **Theorem 3 (`thm:constrained_weight`, Constrained Weight Manifold Dimension).** For a subset
`ℳ : Set (Fin d → ℝ)` with `d_s = Module.finrank ℝ (Submodule.span ℝ ℳ)`, `r ≤ m`, and
`r ≤ d - d_s`, the constrained weight set `constrainedWeightSet m ℳ r` is a smooth (`C^ω`) embedded
submanifold of `Matrix (Fin m) (Fin d) ℝ` of dimension
`r * (d - Module.finrank ℝ (Submodule.span ℝ ℳ) + m - r)`. -/
theorem isEmbeddedSubmanifold_constrainedWeightSet {m d r : ℕ} (ℳ : Set (Fin d → ℝ))
    (hrm : r ≤ m) (hrd : r ≤ d - Module.finrank ℝ (Submodule.span ℝ ℳ)) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ) ⊤
      (r * (d - Module.finrank ℝ (Submodule.span ℝ ℳ) + m - r))
      (constrainedWeightSet m ℳ r) := by
  set ds := Module.finrank ℝ (Submodule.span ℝ ℳ)
  obtain ⟨B, B', eIdx, hB_eq, hB'_det, hB_iff⟩ := exists_basis_equiv_span ℳ
  have hWB : ∀ W : Matrix (Fin m) (Fin d) ℝ, W * B = (W * B').submatrix id eIdx := by
    intro W
    rw [hB_eq]
    ext r idx
    simp [Matrix.mul_apply]
  have hB'_unit : IsUnit B' := (Matrix.isUnit_iff_isUnit_det B').mpr hB'_det
  obtain ⟨uB, huB⟩ := hB'_unit
  let Φ_lin : Matrix (Fin m) (Fin d) ℝ ≃ₗ[ℝ]
      Matrix (Fin m) (Fin ds) ℝ × Matrix (Fin m) (Fin (d - ds)) ℝ :=
    { toFun := fun W ↦ ((W * B).submatrix id Sum.inl, (W * B).submatrix id Sum.inr)
      invFun := fun P ↦
        (Matrix.of fun r k ↦ Sum.elim (P.1 r) (P.2 r) (eIdx.symm k)) * (uB⁻¹ : Units _).val
      left_inv := fun W ↦ by
        have hcat : (Matrix.of fun r k ↦
            Sum.elim ((W * B).submatrix id Sum.inl r) ((W * B).submatrix id Sum.inr r)
              (eIdx.symm k)) = W * B' := by
          ext r k
          dsimp only [Matrix.of_apply]
          rcases h : eIdx.symm k with i | j
          · have hk : eIdx (Sum.inl i) = k := by rw [← h, eIdx.apply_symm_apply]
            simp [hWB, hk]
          · have hk : eIdx (Sum.inr j) = k := by rw [← h, eIdx.apply_symm_apply]
            simp [hWB, hk]
        change (Matrix.of fun r k ↦
            Sum.elim ((W * B).submatrix id Sum.inl r) ((W * B).submatrix id Sum.inr r)
              (eIdx.symm k)) * (uB⁻¹ : Units _).val = W
        rw [hcat, ← huB, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      right_inv := fun P ↦ by
        have hmul : ((Matrix.of fun r k ↦ Sum.elim (P.1 r) (P.2 r) (eIdx.symm k)) *
            (uB⁻¹ : Units _).val) * B' =
            Matrix.of fun r k ↦ Sum.elim (P.1 r) (P.2 r) (eIdx.symm k) := by
          rw [Matrix.mul_assoc, ← huB, Units.inv_mul, Matrix.mul_one]
        ext
        · simp only [hWB, hmul, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
            Equiv.symm_apply_apply, Sum.elim_inl]
        · simp only [hWB, hmul, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
            Equiv.symm_apply_apply, Sum.elim_inr]
      map_add' := fun W₁ W₂ ↦ by
        ext <;> simp [Matrix.add_mul]
      map_smul' := fun c W ↦ by
        ext <;> simp [Matrix.smul_mul] }
  let Φ : Matrix (Fin m) (Fin d) ℝ ≃L[ℝ]
      Matrix (Fin m) (Fin ds) ℝ × Matrix (Fin m) (Fin (d - ds)) ℝ :=
    Φ_lin.toContinuousLinearEquiv
  have hpre : constrainedWeightSet m ℳ r =
      Φ ⁻¹' (({0} : Set (Matrix (Fin m) (Fin ds) ℝ)) ×ˢ rankSet m (d - ds) r) := by
    ext W
    simp only [mem_constrainedWeightSet_iff, mem_preimage, mem_prod, mem_singleton_iff,
      mem_rankSet_iff, hB_iff m W]
    change W.rank = r ∧ (W * B).submatrix id Sum.inl = 0 ↔
      (W * B).submatrix id Sum.inl = 0 ∧ ((W * B).submatrix id Sum.inr).rank = r
    have hsub_rk : ((W * B').submatrix id eIdx).rank = (W * B').rank :=
      Matrix.rank_submatrix (W * B') (Equiv.refl _) eIdx
    refine ⟨fun ⟨hrk, h0⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hrk⟩ ↦ ⟨?_, h0⟩⟩
    · rw [← rank_submatrix_inr_of_submatrix_inl_eq_zero h0, hWB, hsub_rk,
        Matrix.rank_mul_eq_left_of_isUnit_det B' W hB'_det, hrk]
    · rw [← Matrix.rank_mul_eq_left_of_isUnit_det B' W hB'_det, ← hsub_rk, ← hWB,
        rank_submatrix_inr_of_submatrix_inl_eq_zero h0, hrk]
  have hprod : Manifold.IsEmbeddedSubmanifold
      (𝓘(ℝ, Matrix (Fin m) (Fin ds) ℝ).prod 𝓘(ℝ, Matrix (Fin m) (Fin (d - ds)) ℝ)) ⊤
      (0 + r * (m + (d - ds) - r))
      (({0} : Set (Matrix (Fin m) (Fin ds) ℝ)) ×ˢ rankSet m (d - ds) r) :=
    Manifold.isEmbeddedSubmanifold_prod
      (Manifold.isEmbeddedSubmanifold_singleton (0 : Matrix (Fin m) (Fin ds) ℝ))
      (isEmbeddedSubmanifold_rankSet hrm hrd)
  have hdim_eq : 0 + r * (m + (d - ds) - r) = r * (d - ds + m - r) := by
    have : m + (d - ds) - r = d - ds + m - r := by omega
    rw [zero_add, this]
  rw [hdim_eq] at hprod
  rw [hpre]
  exact isEmbeddedSubmanifold_preimage_cle Φ (isEmbeddedSubmanifold_prod_self hprod)

/-- Induced smooth (`C^ω`) manifold structure and smooth embedding of `constrainedWeightSet m ℳ r`
into `Matrix (Fin m) (Fin d) ℝ`. -/
theorem exists_inducedManifold_constrainedWeightSet {m d r : ℕ} (ℳ : Set (Fin d → ℝ))
    (hrm : r ≤ m) (hrd : r ≤ d - Module.finrank ℝ (Submodule.span ℝ ℳ)) :
    ∃ C : ChartedSpace
        (Fin (r * (d - Module.finrank ℝ (Submodule.span ℝ ℳ) + m - r)) → ℝ)
        (constrainedWeightSet m ℳ r),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (r * (d - Module.finrank ℝ (Submodule.span ℝ ℳ) + m - r)) → ℝ) ⊤
        (constrainedWeightSet m ℳ r) ∧
      Manifold.IsSmoothEmbedding
        𝓘(ℝ, Fin (r * (d - Module.finrank ℝ (Submodule.span ℝ ℳ) + m - r)) → ℝ)
        𝓘(ℝ, Matrix (Fin m) (Fin d) ℝ) ⊤
        (Subtype.val : constrainedWeightSet m ℳ r → Matrix (Fin m) (Fin d) ℝ) :=
  (isEmbeddedSubmanifold_constrainedWeightSet ℳ hrm hrd).exists_inducedManifold_smoothEmbedding

end ConstrainedWeight

end Papers.arxiv_2603_27432
