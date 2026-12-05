module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.LinearAlgebra.Matrix.SymmetricSignature
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gould's Inertia Lemma and Kernel Basis Matrices

Formalization of Lemma 2.12 and Remark 2.13
of Stefano Cipolla, Oliver Stein, and Alain Zemkoho, *A single loop method for quadratic minmax
optimization* (`arXiv:2608.17830`):

- `kerBasisMatrix`: canonical kernel basis matrix of `B : Matrix τ ι ℝ`, including the empty-kernel
  case `Fin 0` when `B` has full column rank.
- `inertia_fromBlocks_saddle_gen` / `inertia_fromBlocks_saddle`: exact inertia, nullity, and
  signature formulas for real symmetric saddle-point block matrices `fromBlocks A Bᵀ B 0`.
- `isUnit_saddleBlock_iff`: invertibility of `fromBlocks A Bᵀ B 0` iff `B` has full row rank and
  `Nᵀ * A * N` is invertible.
- `emptyKernel_saddleBlock_remark`: empty-kernel `Fin 0` reduction when `B` has full column rank.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_17830

/-! ### 1. Gould's Inertia Lemma (`lem:inertia`) and Empty-Kernel Case (`rem:emptymatrix`) -/

section GouldInertia

private lemma isSymm_iff_isHermitian {ι : Type*} (A : Matrix ι ι ℝ) :
    A.IsSymm ↔ A.IsHermitian :=
  ⟨fun h ↦ by ext i j; simpa using congrFun₂ h i j,
   fun h ↦ by ext i j; simpa using congrFun₂ h i j⟩

private lemma isSymm_saddleBlock {ι τ : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (B : Matrix τ ι ℝ) : (Matrix.fromBlocks A Bᵀ B 0).IsSymm := by
  ext (i | i) (j | j)
  · exact congrFun₂ hA.eq i j
  · rfl
  · rfl
  · rfl

private lemma isUnit_iff_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : IsUnit M ↔ Function.Injective M.mulVec := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.nullity_eq_zero_iff_det_ne_zero,
    ← Matrix.rank_eq_card_iff_mulVec_injective]
  have h := M.rank_add_nullity; omega

private lemma isUnit_iff_forall_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : IsUnit M ↔ ∀ v : ι → ℝ, M *ᵥ v = 0 → v = 0 := by
  rw [isUnit_iff_mulVec_injective]
  exact ⟨fun hinj v hv ↦ hinj (hv.trans (Matrix.mulVec_zero M).symm),
    fun h v₁ v₂ hv ↦ sub_eq_zero.mp (h _ (by rw [Matrix.mulVec_sub, hv, sub_self]))⟩

private lemma isHermitian_signature_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) : hM.signature = M.signature := by
  have hM' : (M.map ((↑) : ℝ → ℝ)).IsHermitian := by simpa using hM
  simpa using hM'.signature_map_ofReal

private lemma congr_bijective {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α α ℝ)
    {P : Matrix α β ℝ} (hP : Function.Bijective P.mulVec) :
    (Pᵀ * M * P).nullity = M.nullity ∧ (Pᵀ * M * P).signature = M.signature := by
  classical
  let e : α ≃ β := Fintype.equivOfCardEq (by
    simpa using (LinearEquiv.ofBijective P.mulVecLin hP).finrank_eq.symm)
  let Q : Matrix α α ℝ := P.submatrix id e
  have hQmul (x : α → ℝ) : Q *ᵥ x = P *ᵥ (x ∘ e.symm) := by
    ext i; simpa [Q, Matrix.mulVec, dotProduct] using
      (Fintype.sum_equiv e (fun j ↦ P i (e j) * x j) (fun k ↦ P i k * x (e.symm k))
        fun j ↦ by simp)
  have hQbij : Function.Bijective Q.mulVec :=
    (show Q.mulVec = P.mulVec ∘ (fun x : α → ℝ ↦ x ∘ e.symm) from funext hQmul) ▸ hP.comp
      (Function.bijective_iff_has_inverse.mpr
        ⟨fun y ↦ y ∘ e, fun x ↦ by ext i; simp, fun y ↦ by ext j; simp⟩)
  have hQdet : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp ((isUnit_iff_mulVec_injective Q).mpr hQbij.injective)
  have hQTdet : IsUnit Qᵀ.det := by simpa using hQdet
  have hsub : (Pᵀ * M * P).submatrix e e = Qᵀ * M * Q := by
    ext i j; simp [Q, Matrix.mul_apply, Finset.sum_mul]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.nullity_submatrix_equiv (Pᵀ * M * P) e e, hsub]
    exact Matrix.nullity_congr hQTdet hQdet M
  · rw [← Matrix.signature_submatrix_equiv_self e.symm (Pᵀ * M * P), Equiv.symm_symm, hsub,
      show Qᵀ * M * Q = Qᵀ * M * (Qᵀ)ᵀ from by rw [Matrix.transpose_transpose]]
    exact Matrix.signature_congr hQTdet M

private noncomputable def subspaceBasisMatrix {α : Type*} [Fintype α]
    (S : Submodule ℝ (α → ℝ)) {d : ℕ} (hd : Module.finrank ℝ S = d) : Matrix α (Fin d) ℝ :=
  let b := (Module.finBasis ℝ S).reindex (finCongr hd)
  Matrix.of fun i j ↦ (b j : α → ℝ) i

private lemma subspaceBasisMatrix_mulVec {α : Type*} [Fintype α]
    (S : Submodule ℝ (α → ℝ)) {d : ℕ} (hd : Module.finrank ℝ S = d) (c : Fin d → ℝ) :
    subspaceBasisMatrix S hd *ᵥ c =
      (((Module.finBasis ℝ S).reindex (finCongr hd)).equivFun.symm c : α → ℝ) := by
  ext i; let b := (Module.finBasis ℝ S).reindex (finCongr hd)
  have hs : (b.equivFun.symm c : α → ℝ) = ∑ j : Fin d, c j • (b j : α → ℝ) := by
    rw [b.equivFun_symm_apply]; simp
  rw [hs]; simp [subspaceBasisMatrix, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, b]

private lemma subspaceBasisMatrix_injective {α : Type*} [Fintype α]
    (S : Submodule ℝ (α → ℝ)) {d : ℕ} (hd : Module.finrank ℝ S = d) :
    Function.Injective (subspaceBasisMatrix S hd).mulVec := fun c₁ c₂ hc ↦ by
  rw [subspaceBasisMatrix_mulVec, subspaceBasisMatrix_mulVec] at hc
  exact ((Module.finBasis ℝ S).reindex (finCongr hd)).equivFun.symm.injective (Subtype.ext hc)

private lemma range_subspaceBasisMatrix {α : Type*} [Fintype α]
    (S : Submodule ℝ (α → ℝ)) {d : ℕ} (hd : Module.finrank ℝ S = d) :
    LinearMap.range (subspaceBasisMatrix S hd).mulVecLin = S := by
  ext x; let b := (Module.finBasis ℝ S).reindex (finCongr hd)
  constructor
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, subspaceBasisMatrix_mulVec]
    exact SetLike.coe_mem _
  · intro hx; refine ⟨b.equivFun ⟨x, hx⟩, ?_⟩
    rw [Matrix.mulVecLin_apply, subspaceBasisMatrix_mulVec, b.equivFun.symm_apply_apply]

/-- Canonical kernel basis matrix of `B : Matrix τ ι ℝ`, with `B.nullity` columns spanning
`LinearMap.ker B.mulVecLin`. When `B` has trivial kernel, `Fin B.nullity = Fin 0`. -/
noncomputable def kerBasisMatrix {ι τ : Type*} [Fintype ι]
    (B : Matrix τ ι ℝ) : Matrix ι (Fin B.nullity) ℝ :=
  let b := (Module.finBasis ℝ (LinearMap.ker B.mulVecLin)).reindex (finCongr B.nullity_def.symm)
  Matrix.of fun i j ↦ (b j : ι → ℝ) i

private lemma kerBasisMatrix_eq_subspaceBasisMatrix {ι τ : Type*} [Fintype ι]
    (B : Matrix τ ι ℝ) :
    kerBasisMatrix B = subspaceBasisMatrix (LinearMap.ker B.mulVecLin) B.nullity_def.symm := rfl

theorem kerBasisMatrix_mulVec_injective {ι τ : Type*} [Fintype ι]
    (B : Matrix τ ι ℝ) : Function.Injective (kerBasisMatrix B).mulVec := by
  rw [kerBasisMatrix_eq_subspaceBasisMatrix]; exact subspaceBasisMatrix_injective _ _

theorem range_kerBasisMatrix_mulVecLin {ι τ : Type*} [Fintype ι]
    (B : Matrix τ ι ℝ) :
    LinearMap.range (kerBasisMatrix B).mulVecLin = LinearMap.ker B.mulVecLin := by
  rw [kerBasisMatrix_eq_subspaceBasisMatrix]; exact range_subspaceBasisMatrix _ _

private lemma fromCols_bijective_of_isCompl {α β γ : Type*} [Fintype β] [Fintype γ]
    {M₁ : Matrix α β ℝ} {M₂ : Matrix α γ ℝ} (h1 : Function.Injective M₁.mulVec)
    (h2 : Function.Injective M₂.mulVec)
    (hc : IsCompl (LinearMap.range M₁.mulVecLin) (LinearMap.range M₂.mulVecLin)) :
    Function.Bijective (Matrix.fromCols M₁ M₂).mulVec := by
  constructor
  · intro u₁ u₂ hu
    have h0 : Matrix.fromCols M₁ M₂ *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
    rw [Matrix.fromCols_mulVec] at h0
    have hmem : M₁ *ᵥ (u₁ - u₂) ∘ Sum.inl ∈
        LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin :=
      ⟨⟨_, rfl⟩, ⟨-((u₁ - u₂) ∘ Sum.inr), by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hmem
    have huL := h1 (hmem.trans (Matrix.mulVec_zero M₁).symm)
    have huR := h2 ((by simpa [hmem] using h0 : M₂ *ᵥ (u₁ - u₂) ∘ Sum.inr = 0).trans
      (Matrix.mulVec_zero M₂).symm)
    ext (i | j)
    · exact sub_eq_zero.mp (congrFun huL i)
    · exact sub_eq_zero.mp (congrFun huR j)
  · intro x
    have hx : x ∈ LinearMap.range M₁.mulVecLin ⊔ LinearMap.range M₂.mulVecLin := by
      rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, ⟨c, rfl⟩, v, ⟨d, rfl⟩, huv⟩ := Submodule.mem_sup.mp hx
    exact ⟨Sum.elim c d, by simpa [Matrix.fromCols_mulVec_sumElim] using huv⟩

private lemma hyperbolic_inertia (r : ℕ) :
    let H : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 0 1 1 0
    H.nullity = 0 ∧ H.signature = 0 := by
  intro H
  have hHu : IsUnit H := isUnit_iff_exists_inv.mpr ⟨H, by simp [H, Matrix.fromBlocks_multiply]⟩
  have hHnull : H.nullity = 0 :=
    H.nullity_eq_zero_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det H).mp hHu).ne_zero
  let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp
    (isUnit_iff_exists_inv.mpr ⟨J, by simp [J, Matrix.fromBlocks_multiply]⟩)
  have hneg : J * H * Jᵀ = -H := by
    ext (i | i) (j | j) <;> simp [J, H, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hsig : H.signature = -H.signature := calc
    H.signature = (J * H * Jᵀ).signature := (Matrix.signature_congr hJdet H).symm
    _ = (-H).signature := by rw [hneg]
    _ = -H.signature := Matrix.signature_neg H
  exact ⟨hHnull, by omega⟩

/-- **Gould's inertia lemma (`lem:inertia`)** over arbitrary finite index types: for symmetric `A`,
any `B`, and any kernel basis matrix `N` of `B`, `C = fromBlocks A Bᵀ B 0` satisfies
`inertia(C) = inertia(Nᵀ * A * N) + (B.rank, B.rank, |τ| - B.rank)` and preserves signature. -/
theorem inertia_fromBlocks_saddle_gen {ι τ κ : Type*} [Fintype ι] [Fintype τ] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (B : Matrix τ ι ℝ) {N : Matrix ι κ ℝ}
    (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = LinearMap.ker B.mulVecLin) :
    let C : Matrix (ι ⊕ τ) (ι ⊕ τ) ℝ := Matrix.fromBlocks A Bᵀ B 0
    let M : Matrix κ κ ℝ := Nᵀ * A * N
    ∃ (hC : C.IsHermitian) (hM : M.IsHermitian),
      hC.posInertia = hM.posInertia + B.rank ∧
      hC.negInertia = hM.negInertia + B.rank ∧
      C.nullity = M.nullity + (Fintype.card τ - B.rank) ∧
      C.signature = M.signature := by
  classical
  intro C M
  have hC : C.IsHermitian := (isSymm_iff_isHermitian C).mp (isSymm_saddleBlock hA B)
  have hM : M.IsHermitian := (isSymm_iff_isHermitian M).mp
    (by simp [M, Matrix.IsSymm, Matrix.transpose_mul, hA.eq, Matrix.mul_assoc])
  let r : ℕ := B.rank
  let W : Submodule ℝ (ι → ℝ) := LinearMap.range Bᴴ.mulVecLin
  have hcomp1 : IsCompl (LinearMap.ker B.mulVecLin) W :=
    Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose B
  have hdimW : Module.finrank ℝ W = r := by
    change Bᴴ.rank = B.rank; exact Matrix.rank_conjTranspose_of_field B
  let WMat := subspaceBasisMatrix W hdimW
  have hW_inj := subspaceBasisMatrix_injective W hdimW
  have hW_range := range_subspaceBasisMatrix W hdimW
  let P₁ : Matrix ι (κ ⊕ Fin r) ℝ := Matrix.fromCols N WMat
  have hP₁_bij : Function.Bijective P₁.mulVec :=
    fromCols_bijective_of_isCompl hN_inj hW_inj (by rw [hN_range, hW_range]; exact hcomp1)
  have hBW_inj : Function.Injective (B * WMat).mulVec := fun d₁ d₂ hd ↦ by
    have h0 : B *ᵥ (WMat *ᵥ (d₁ - d₂)) = 0 := by
      simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hd]
    have hmem : WMat *ᵥ (d₁ - d₂) ∈ LinearMap.ker B.mulVecLin ⊓ W :=
      ⟨h0, hW_range ▸ ⟨d₁ - d₂, rfl⟩⟩
    rw [hcomp1.inf_eq_bot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp (hW_inj (hmem.trans (Matrix.mulVec_zero WMat).symm))
  have hdimV : Module.finrank ℝ (LinearMap.range (B * WMat).mulVecLin) = r := by
    simpa using LinearMap.finrank_range_of_inj
      (show Function.Injective (B * WMat).mulVecLin from hBW_inj)
  obtain ⟨U, hcomp2⟩ := Submodule.exists_isCompl (LinearMap.range (B * WMat).mulVecLin)
  have hdimU : Module.finrank ℝ U = Fintype.card τ - r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp2
    rw [hdimV, Module.finrank_fintype_fun_eq_card] at hsum; omega
  let P₂ : Matrix τ (Fin r ⊕ Fin (Fintype.card τ - r)) ℝ :=
    Matrix.fromCols (B * WMat) (subspaceBasisMatrix U hdimU)
  have hP₂_bij : Function.Bijective P₂.mulVec := fromCols_bijective_of_isCompl hBW_inj
    (subspaceBasisMatrix_injective U hdimU)
    (by rw [range_subspaceBasisMatrix]; exact hcomp2)
  let e₂ := LinearEquiv.ofBijective P₂.mulVecLin hP₂_bij
  let L₂ : Matrix (Fin r ⊕ Fin (Fintype.card τ - r)) τ ℝ :=
    LinearMap.toMatrix' e₂.symm.toLinearMap
  have hL₂_apply (y : τ → ℝ) : L₂ *ᵥ y = e₂.symm y := by
    change Matrix.toLin' L₂ y = e₂.symm y; rw [Matrix.toLin'_toMatrix']; rfl
  have hL₂P₂ : L₂ * P₂ = 1 := by
    rw [← LinearMap.toMatrix'_toLin' P₂]
    change LinearMap.toMatrix' e₂.symm.toLinearMap * LinearMap.toMatrix' e₂.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]; simp
  have hP₂L₂ : P₂ * L₂ = 1 := by
    rw [← LinearMap.toMatrix'_toLin' P₂]
    change LinearMap.toMatrix' e₂.toLinearMap * LinearMap.toMatrix' e₂.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp]; simp
  let Q₂ : Matrix τ (Fin r ⊕ Fin (Fintype.card τ - r)) ℝ := L₂ᵀ
  have hQ₂_bij : Function.Bijective Q₂.mulVec := by
    have hQP : Q₂ * P₂ᵀ = 1 := by simpa [Q₂, ← Matrix.transpose_mul] using congrArg transpose hP₂L₂
    have hPQ : P₂ᵀ * Q₂ = 1 := by simpa [Q₂, ← Matrix.transpose_mul] using congrArg transpose hL₂P₂
    exact Function.bijective_iff_has_inverse.mpr ⟨P₂ᵀ.mulVec,
      fun x ↦ by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec],
      fun y ↦ by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]⟩
  let e₁ := LinearEquiv.ofBijective P₁.mulVecLin hP₁_bij
  let eQ := LinearEquiv.ofBijective Q₂.mulVecLin hQ₂_bij
  let P : Matrix (ι ⊕ τ) ((κ ⊕ Fin r) ⊕ (Fin r ⊕ Fin (Fintype.card τ - r))) ℝ :=
    Matrix.fromBlocks P₁ 0 0 Q₂
  have hP_bij : Function.Bijective P.mulVec := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ Sum.elim (e₁.symm (x ∘ Sum.inl)) (eQ.symm (x ∘ Sum.inr)), ?_, ?_⟩
    · intro u; dsimp [P]; rw [Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext (i | j)
      · exact congrFun (e₁.symm_apply_apply _) i
      · exact congrFun (eQ.symm_apply_apply _) j
    · intro x; dsimp [P]; rw [Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      ext (i | j)
      · exact congrFun (e₁.apply_symm_apply _) i
      · exact congrFun (eQ.apply_symm_apply _) j
  obtain ⟨hnull1, hsig1⟩ := congr_bijective C hP_bij
  have hBN : B * N = 0 := by
    ext i j
    have hv : B *ᵥ (N *ᵥ Pi.single j 1) = 0 := by
      have hmem : N *ᵥ Pi.single j 1 ∈ LinearMap.ker B.mulVecLin := hN_range ▸ ⟨Pi.single j 1, rfl⟩
      exact hmem
    rw [Matrix.mulVec_mulVec] at hv; simpa [Matrix.mulVec_single] using congrFun hv i
  have hL₂BW : L₂ * (B * WMat) =
      Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ)
        (0 : Matrix (Fin (Fintype.card τ - r)) (Fin r) ℝ) := by
    ext i j
    have hv : (L₂ * (B * WMat)) *ᵥ Pi.single j 1 =
        (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hL₂_apply]
      have hP2v : P₂ *ᵥ Sum.elim (Pi.single j (1 : ℝ)) 0 = (B * WMat) *ᵥ Pi.single j 1 := by
        rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]
      rw [← hP2v]; change e₂.symm (e₂ (Sum.elim (Pi.single j (1 : ℝ)) 0)) = _
      rw [e₂.symm_apply_apply]; ext (k | k) <;> simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    simpa [Matrix.mulVec_single] using congrFun hv i
  let A₁₂ : Matrix κ (Fin r) ℝ := Nᵀ * A * WMat
  let A₂₂ : Matrix (Fin r) (Fin r) ℝ := WMatᵀ * A * WMat
  let A₁ : Matrix (κ ⊕ Fin r) (κ ⊕ Fin r) ℝ := Matrix.fromBlocks M A₁₂ A₁₂ᵀ A₂₂
  let B₁ : Matrix (Fin r ⊕ Fin (Fintype.card τ - r)) (κ ⊕ Fin r) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin r) κ ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) 0 0
  have hA₁eq : P₁ᵀ * A * P₁ = A₁ := by
    simp only [P₁, Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.mul_fromCols, A₁, M,
      A₁₂, A₂₂]
    simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
  have hB₁eq : Q₂ᵀ * B * P₁ = B₁ := by
    rw [Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_fromCols, Matrix.mul_fromCols, hBN,
      Matrix.mul_zero, hL₂BW]
    ext (i | i) (j | j) <;> simp [B₁]
  have hPCP : Pᵀ * C * P = Matrix.fromBlocks A₁ B₁ᵀ B₁ 0 := by
    have hBT : P₁ᵀ * Bᵀ * Q₂ = B₁ᵀ := by
      rw [← hB₁eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    dsimp [P, C]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hA₁eq, hB₁eq, hBT]
  let S : Matrix (Fin r ⊕ Fin (Fintype.card τ - r)) (κ ⊕ Fin r) ℝ :=
    Matrix.fromBlocks (-A₁₂ᵀ) (-(1 / 2 : ℝ) • A₂₂) 0 0
  let U_sh := Matrix.blockLowerShear S
  have hUdet : IsUnit U_sh.det := by rw [Matrix.det_blockLowerShear]; exact isUnit_one
  have hU_congr : U_shᵀ * Matrix.fromBlocks A₁ B₁ᵀ B₁ 0 * U_sh =
      Matrix.fromBlocks (Matrix.fromBlocks M 0 0 0) B₁ᵀ B₁ 0 := by
    have hA₂₂sym : A₂₂ᵀ = A₂₂ := by simp [A₂₂, Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
    have hSTmul : Sᵀ * B₁ = Matrix.fromBlocks 0 (-A₁₂) 0 (-(1 / 2 : ℝ) • A₂₂) := by
      ext (i | i) (j | j) <;>
        simp [S, B₁, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hA₂₂sym]
    have hB₁mul : B₁ᵀ * S = Matrix.fromBlocks 0 0 (-A₁₂ᵀ) (-(1 / 2 : ℝ) • A₂₂) := by
      ext (i | i) (j | j) <;> simp [S, B₁, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    dsimp [U_sh]
    rw [Matrix.transpose_blockLowerShear, Matrix.blockUpperShear_def, Matrix.blockLowerShear_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1; rw [hSTmul, hB₁mul]; ext (i | i) (j | j) <;> simp [A₁]; ring
  let D : Matrix (κ ⊕ ((Fin r ⊕ Fin r) ⊕ Fin (Fintype.card τ - r)))
      (κ ⊕ ((Fin r ⊕ Fin r) ⊕ Fin (Fintype.card τ - r))) ℝ :=
    Matrix.fromBlocks M 0 0
      (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ) 1 1 0) 0 0
        (0 : Matrix (Fin (Fintype.card τ - r)) (Fin (Fintype.card τ - r)) ℝ))
  let eR : κ ⊕ ((Fin r ⊕ Fin r) ⊕ Fin (Fintype.card τ - r)) ≃
      (κ ⊕ Fin r) ⊕ (Fin r ⊕ Fin (Fintype.card τ - r)) :=
    ((Equiv.refl κ).sumCongr (Equiv.sumAssoc (Fin r) (Fin r) _)).trans
      (Equiv.sumAssoc κ (Fin r) _).symm
  have hsubD : (Matrix.fromBlocks (Matrix.fromBlocks M 0 0 0) B₁ᵀ B₁ 0).submatrix eR eR = D := by
    ext (k₁ | ((j₁ | j₁) | l₁)) (k₂ | ((j₂ | j₂) | l₂)) <;>
      simp [D, eR, B₁, Matrix.fromBlocks_transpose, Matrix.one_apply]
  obtain ⟨hHnull, hHsig⟩ := hyperbolic_inertia r
  have hUT_det : IsUnit U_shᵀ.det := by simpa using hUdet
  have hnull_final : C.nullity = M.nullity + (Fintype.card τ - r) := by
    rw [← hnull1, hPCP, ← Matrix.nullity_congr hUT_det hUdet (Matrix.fromBlocks A₁ B₁ᵀ B₁ 0),
      ← Matrix.nullity_submatrix_equiv _ eR eR, hU_congr, hsubD]
    simp [D, Matrix.nullity_fromBlocks_zero, hHnull]
  have hsig_final : C.signature = M.signature := by
    rw [← hsig1, hPCP, ← Matrix.signature_congr hUT_det (Matrix.fromBlocks A₁ B₁ᵀ B₁ 0),
      Matrix.transpose_transpose, ← Matrix.signature_submatrix_equiv_self eR.symm _,
      Equiv.symm_symm, hU_congr, hsubD]
    simp [D, Matrix.signature_fromBlocks_zero, hHsig]
  have hcard1 : Fintype.card ι = Fintype.card κ + r := by
    simpa using (LinearEquiv.ofBijective P₁.mulVecLin hP₁_bij).finrank_eq.symm
  have hrkC := C.rank_add_nullity; have hrkM := M.rank_add_nullity
  have hrle : r ≤ Fintype.card τ := B.rank_le_card_height
  have h2pC := hC.two_mul_posInertia; have h2nC := hC.two_mul_negInertia
  have h2pM := hM.two_mul_posInertia; have h2nM := hM.two_mul_negInertia
  rw [isHermitian_signature_eq hC, hsig_final] at h2pC h2nC
  rw [isHermitian_signature_eq hM] at h2pM h2nM
  rw [Fintype.card_sum, hcard1, hnull_final] at hrkC
  exact ⟨hC, hM, by omega, by omega, hnull_final, hsig_final⟩

/-- **Gould's inertia lemma (`lem:inertia`)** in `Fin`-indexed form for
`A : Matrix (Fin q) (Fin q) ℝ` and `B : Matrix (Fin t) (Fin q) ℝ`. -/
theorem inertia_fromBlocks_saddle {q t k : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin t) (Fin q) ℝ) {N : Matrix (Fin q) (Fin k) ℝ}
    (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = LinearMap.ker B.mulVecLin) :
    let C : Matrix (Fin q ⊕ Fin t) (Fin q ⊕ Fin t) ℝ := Matrix.fromBlocks A Bᵀ B 0
    let M : Matrix (Fin k) (Fin k) ℝ := Nᵀ * A * N
    ∃ (hC : C.IsHermitian) (hM : M.IsHermitian),
      hC.posInertia = hM.posInertia + B.rank ∧
      hC.negInertia = hM.negInertia + B.rank ∧
      C.nullity = M.nullity + (t - B.rank) ∧
      C.signature = M.signature := by
  simpa using inertia_fromBlocks_saddle_gen hA B hN_inj hN_range

/-- **Invertibility criterion for symmetric saddle-point blocks**: `fromBlocks A Bᵀ B 0` is
invertible iff `B` has full row rank and `Nᵀ * A * N` is invertible. -/
theorem isUnit_saddleBlock_iff {ι τ κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    [DecidableEq τ] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (B : Matrix τ ι ℝ) {N : Matrix ι κ ℝ} (hN_inj : Function.Injective N.mulVec)
    (hN_range : LinearMap.range N.mulVecLin = LinearMap.ker B.mulVecLin) :
    IsUnit (Matrix.fromBlocks A Bᵀ B 0) ↔ B.rank = Fintype.card τ ∧ IsUnit (Nᵀ * A * N) := by
  obtain ⟨_, _, _, _, hnull, _⟩ := inertia_fromBlocks_saddle_gen hA B hN_inj hN_range
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, ← Matrix.nullity_eq_zero_iff_det_ne_zero,
    ← Matrix.nullity_eq_zero_iff_det_ne_zero, hnull, Nat.add_eq_zero_iff, and_comm]
  have hle : B.rank ≤ Fintype.card τ := B.rank_le_card_height; omega

/-- **Remark 2.13 (`rem:emptymatrix`, empty-kernel case)**: when `B` has full column rank
(`B.rank = Fintype.card ι`), `Fin B.nullity` is empty (`Fin 0`), `Nᵀ * A * N` is a `0 × 0` unit
matrix with zero inertia/nullity/signature, and `fromBlocks A Bᵀ B 0` is invertible iff `B` has
full row rank. -/
theorem emptyKernel_saddleBlock_remark {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    [DecidableEq τ] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (B : Matrix τ ι ℝ)
    (hBcol : B.rank = Fintype.card ι) :
    B.nullity = 0 ∧ IsEmpty (Fin B.nullity) ∧
      let N := kerBasisMatrix B; let M := Nᵀ * A * N
      IsUnit M ∧ M.nullity = 0 ∧ M.signature = 0 ∧
        (IsUnit (Matrix.fromBlocks A Bᵀ B 0) ↔ B.rank = Fintype.card τ) := by
  have hsum := B.rank_add_nullity; have hnull : B.nullity = 0 := by omega
  have hEmp : IsEmpty (Fin B.nullity) := by rw [hnull]; infer_instance
  refine ⟨hnull, hEmp, ?_⟩; dsimp only
  have hMunit : IsUnit ((kerBasisMatrix B)ᵀ * A * kerBasisMatrix B) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]; exact isUnit_one
  have hisu := isUnit_saddleBlock_iff hA B (kerBasisMatrix_mulVec_injective B)
    (range_kerBasisMatrix_mulVecLin B)
  simp only [hMunit, and_true] at hisu
  exact ⟨hMunit, Matrix.nullity_of_isEmpty _, Matrix.signature_of_isEmpty _, hisu⟩

end GouldInertia

end Papers.arxiv_2608_17830
