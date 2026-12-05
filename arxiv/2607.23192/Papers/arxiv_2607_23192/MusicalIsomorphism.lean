module

public import Papers.arxiv_2607_23192.ArrayAlgebra

import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

/-!
# Orthonormal Wedge Basis and Generalized Musical Isomorphism on Subspaces

This module completes the finite-dimensional linear algebra of Section 2 and Appendix A of
Alvaro Almeida Gomez and Jorge Duque Franco, *Data-Driven Diffusion Processes on Differential Forms
via the Projected Ambient Connection Laplacian* (`arXiv:2607.23192`).

Given an orthonormal basis `b` of a subspace `V ⊆ ℝⁿ`, the wedge arrays `b_{j₁} ∧ ⋯ ∧ b_{jₖ}`
form an orthonormal basis `alternatingArrayBasis b k` of `alternatingArraySubspace V k`. Every
continuous alternating `k`-form `α : V [⋀^Fin k]→L[ℝ] ℝ` is represented uniquely against elementary
tensors by an alternating array in `alternatingArraySubspace V k` (`existsUnique_musicalArray`,
`musicalArrayEquiv`).

## Main declarations

* `Papers.«arxiv-2607.23192».DifferentialArray.basisWedgeElem`,
  `Papers.«arxiv-2607.23192».DifferentialArray.span_basisWedgeElem`,
  `Papers.«arxiv-2607.23192».DifferentialArray.alternatingArrayBasis`,
  `Papers.«arxiv-2607.23192».DifferentialArray.finrank_alternatingArraySubspace`:
  orthonormal basis of `Λ^k V` and its dimension `(dim V).choose k`.
* `Papers.«arxiv-2607.23192».DifferentialArray.arrayToAlternatingForm`,
  `Papers.«arxiv-2607.23192».DifferentialArray.existsUnique_musicalArray`,
  `Papers.«arxiv-2607.23192».DifferentialArray.musicalArrayEquiv`,
  `Papers.«arxiv-2607.23192».DifferentialArray.musicalArrayEquiv_eq_sum_orthonormalBasis`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_musicalArrayEquiv`,
  `Papers.«arxiv-2607.23192».DifferentialArray.inner_musicalArrayEquiv_one`:
  generalized musical isomorphism between `V [⋀^Fin k]→L[ℝ] ℝ` and `alternatingArraySubspace V k`.

## Source correspondence

* Orthonormal basis of `Λ^k V` (`main.tex` lines 396–418):
  `basisWedgeElem`, `span_basisWedgeElem`, `alternatingArrayBasis`.
* `prop:musical-generalization` and `eq:musical-iso` (`main.tex` lines 419–431, Appendix A lines
  1602–1718): `existsUnique_musicalArray`, `musicalArrayEquiv`,
  `inner_musicalArrayEquiv_vecTensorProd`.
-/

@[expose] public section

noncomputable section

open Function Matrix Module Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_23192.DifferentialArray

/-! ### 1. Orthonormal basis of `Λ^k V` -/

/-- The wedge array of `b ∘ multiIndexFun J` as an element of `alternatingArraySubspace V k`. -/
def basisWedgeElem {n d k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (J : MultiIndex d k) :
    alternatingArraySubspace V k :=
  ⟨wedgeArray (fun r ↦ (b (multiIndexFun J r) : EuclideanSpace ℝ (Fin n))),
    wedgeArray_mem_alternatingArraySubspace fun r ↦ (b (multiIndexFun J r)).2⟩

@[simp]
theorem coe_basisWedgeElem {n d k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (J : MultiIndex d k) :
    (basisWedgeElem b J : KArray n k) =
      wedgeArray (fun r ↦ (b (multiIndexFun J r) : EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Orthonormality of `basisWedgeElem b` in `alternatingArraySubspace V k`. -/
theorem orthonormal_basisWedgeElem {n d k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) :
    Orthonormal ℝ (basisWedgeElem b (k := k)) := by
  classical
  have he : Orthonormal ℝ (fun i : Fin d ↦ (b i : EuclideanSpace ℝ (Fin n))) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact b.inner_eq_ite i j
  have hw := orthonormal_wedgeArray_of_orthonormal (k := k) he
  rw [orthonormal_iff_ite] at hw ⊢
  intro J L
  exact hw J L

private def altSymm {n k : ℕ} (W : KArray n k) : KArray n k :=
  ((Nat.factorial k : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) • permArray σ W

private theorem altSymm_eq_self_of_isAlternatingArray {n k : ℕ} {W : KArray n k}
    (hW : IsAlternatingArray W) : altSymm W = W := by
  rw [altSymm]
  have hterm (σ : Equiv.Perm (Fin k)) :
      (Equiv.Perm.sign σ : ℤ) • permArray σ W = W := by
    rw [isAlternatingArray_iff_permArray.mp hW σ, smul_smul]
    have hunit : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hunit, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hpos : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [inv_mul_cancel₀ hpos, one_smul]

private theorem altSymm_vecTensorProd {n k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    altSymm (vecTensorProd v) =
      ((Nat.factorial k : ℝ)⁻¹ * Real.sqrt (Nat.factorial k : ℝ)) • wedgeArray v := by
  rw [altSymm, wedgeArray_def, smul_smul]
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsqrt : Real.sqrt (Nat.factorial k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hscalar :
      (Nat.factorial k : ℝ)⁻¹ * Real.sqrt (Nat.factorial k : ℝ) *
        (1 / Real.sqrt (Nat.factorial k : ℝ)) = (Nat.factorial k : ℝ)⁻¹ := by
    field_simp [hsqrt]
  rw [hscalar]
  congr 1
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) := Equiv.inv (Equiv.Perm (Fin k))
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign : Equiv.Perm.sign (e σ) = Equiv.Perm.sign σ := by
    change Equiv.Perm.sign (σ⁻¹) = Equiv.Perm.sign σ
    rw [map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> rfl
  rw [hsign]
  congr 1
  ext I
  exact vecTensorProd_apply_comp_perm v σ I

private theorem wedgeArray_mem_span_basisWedgeElem {n d k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (idx : Fin k → Fin d) :
    (⟨wedgeArray (fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))),
      wedgeArray_mem_alternatingArraySubspace fun r ↦ (b (idx r)).2⟩ :
        alternatingArraySubspace V k) ∈
      Submodule.span ℝ (Set.range (basisWedgeElem b (k := k))) := by
  classical
  by_cases hinj : Function.Injective idx
  · let s : Finset (Fin d) := Finset.univ.image idx
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hs_mem : s ∈ Set.powersetCard (Fin d) k := by
      rw [Set.powersetCard.mem_iff]
      exact hs
    let J : MultiIndex d k := ⟨s, hs_mem⟩
    have hrange : Set.range idx = Set.range (multiIndexFun J) := by
      ext x
      rw [multiIndexFun_def, Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      change x ∈ Set.range idx ↔ x ∈ (s : Set (Fin d))
      simp [s]
    let e₁ : Fin k ≃ Set.range idx := Equiv.ofInjective idx hinj
    let e₂ : Fin k ≃ Set.range (multiIndexFun J) :=
      Equiv.ofInjective (multiIndexFun J) (multiIndexFun J).injective
    let eqvSet : Set.range idx ≃ Set.range (multiIndexFun J) :=
      { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let τ : Equiv.Perm (Fin k) := e₁.trans (eqvSet.trans e₂.symm)
    have hidx : idx = multiIndexFun J ∘ τ := by
      funext r
      have h1 : (multiIndexFun J (τ r)) = (e₂ (τ r) : Fin d) :=
        (congrArg Subtype.val (Equiv.ofInjective_apply (f := (multiIndexFun J : Fin k → Fin d))
          (multiIndexFun J).injective (τ r))).symm
      have h2 : (e₂ (τ r) : Fin d) = (e₁ r : Fin d) := by
        simp [τ, eqvSet]
      have h3 : (e₁ r : Fin d) = idx r :=
        congrArg Subtype.val (Equiv.ofInjective_apply (f := idx) hinj r)
      exact (h1.trans (h2.trans h3)).symm
    have hw : (⟨wedgeArray (fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))),
        wedgeArray_mem_alternatingArraySubspace fun r ↦ (b (idx r)).2⟩ :
          alternatingArraySubspace V k) =
        (Equiv.Perm.sign τ : ℤ) • basisWedgeElem b J := by
      apply Subtype.ext
      change wedgeArray ((fun i ↦ (b i : EuclideanSpace ℝ (Fin n))) ∘ idx) = _
      rw [hidx, ← Function.comp_assoc, wedgeArray_comp_perm]
      rfl
    rw [hw, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, rfl⟩)
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hinj
    have hzero : wedgeArray (fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ) (E := KArray n k)).mp
      rw [inner_wedgeArray_wedgeArray]
      exact Matrix.det_zero_of_row_eq hij_ne (by ext q; simp [hij_eq])
    have hsub : (⟨wedgeArray (fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))),
        wedgeArray_mem_alternatingArraySubspace fun r ↦ (b (idx r)).2⟩ :
          alternatingArraySubspace V k) = 0 := Subtype.ext hzero
    rw [hsub]
    exact Submodule.zero_mem _

private theorem vecTensorProd_mem_span_basisTuple {n d : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) :
    ∀ (m : ℕ) (v : Fin m → V),
      vecTensorProd (fun r ↦ (v r : EuclideanSpace ℝ (Fin n))) ∈
        Submodule.span ℝ (Set.range fun idx : Fin m → Fin d ↦
          vecTensorProd fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n)))
  | 0, v => by
    have heq : (fun r : Fin 0 ↦ (v r : EuclideanSpace ℝ (Fin n))) =
        fun r : Fin 0 ↦ (b (Fin.elim0 r) : EuclideanSpace ℝ (Fin n)) := by
      ext r; exact Fin.elim0 r
    rw [heq]
    exact Submodule.subset_span ⟨Fin.elim0, rfl⟩
  | m + 1, v => by
    have hv0 : v 0 = ∑ i : Fin d, b.repr (v 0) i • b i := (b.sum_repr (v 0)).symm
    let prependLin (x : EuclideanSpace ℝ (Fin n)) : KArray n m →ₗ[ℝ] KArray n (m + 1) :=
      { toFun := fun A ↦ WithLp.toLp 2 fun I ↦ x (I 0) * A (Fin.tail I)
        map_add' := fun A B ↦ by ext I; simp [mul_add]
        map_smul' := fun c A ↦ by ext I; simp [mul_left_comm] }
    have hprep_tensor (x : EuclideanSpace ℝ (Fin n)) (u : Fin m → EuclideanSpace ℝ (Fin n)) :
        prependLin x (vecTensorProd u) = vecTensorProd (Fin.cons x u) := by
      ext I
      simp [prependLin, vecTensorProd_apply, Fin.prod_univ_succ, Fin.tail]
    have hcons : (fun r : Fin (m + 1) ↦ (v r : EuclideanSpace ℝ (Fin n))) =
        Fin.cons (v 0 : EuclideanSpace ℝ (Fin n))
          (fun r : Fin m ↦ (Fin.tail v r : EuclideanSpace ℝ (Fin n))) := by
      ext r
      exact Fin.cases rfl (fun _ ↦ rfl) r
    rw [hcons, ← hprep_tensor]
    have hv0_coe : (v 0 : EuclideanSpace ℝ (Fin n)) =
        ∑ i : Fin d, b.repr (v 0) i • (b i : EuclideanSpace ℝ (Fin n)) := by
      simpa using congrArg Subtype.val hv0
    have hsum_prep (A : KArray n m) :
        prependLin (v 0 : EuclideanSpace ℝ (Fin n)) A =
          ∑ i : Fin d, b.repr (v 0) i • prependLin (b i : EuclideanSpace ℝ (Fin n)) A := by
      ext I
      simp [prependLin, hv0_coe, Finset.sum_mul, mul_assoc]
    rw [hsum_prep]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hmap : ∀ T ∈ Submodule.span ℝ (Set.range fun idx : Fin m → Fin d ↦
          vecTensorProd fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))),
        prependLin (b i : EuclideanSpace ℝ (Fin n)) T ∈
          Submodule.span ℝ (Set.range fun idx : Fin (m + 1) → Fin d ↦
            vecTensorProd fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))) := by
      intro T hT
      induction hT using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨idx, rfl⟩ := hx
        rw [hprep_tensor]
        have hidx : Fin.cons (b i : EuclideanSpace ℝ (Fin n))
            (fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))) =
            fun r ↦ (b (Fin.cons (α := fun _ ↦ Fin d) i idx r) : EuclideanSpace ℝ (Fin n)) := by
          ext r j
          exact Fin.cases rfl (fun _ ↦ rfl) r
        rw [hidx]
        exact Submodule.subset_span ⟨Fin.cons (α := fun _ ↦ Fin d) i idx, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    exact hmap _ (vecTensorProd_mem_span_basisTuple b m (Fin.tail v))

/-- The wedge arrays `basisWedgeElem b` span `alternatingArraySubspace V k`. -/
theorem span_basisWedgeElem {n d k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) :
    Submodule.span ℝ (Set.range (basisWedgeElem b (k := k))) = ⊤ := by
  rw [eq_top_iff]
  intro W _
  have hW_mem : W.1 ∈ tensorPowerSubspace V k := W.2.1
  have hW_eq : W.1 = altSymm W.1 := (altSymm_eq_self_of_isAlternatingArray W.2.2).symm
  let altSymmLin : KArray n k →ₗ[ℝ] KArray n k :=
    { toFun := altSymm
      map_add' := fun A B ↦ by
        simp only [altSymm, permArray_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp only [altSymm, permArray_smul, RingHom.id_apply]
        rw [smul_comm]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_comm] }
  have hbasis_span : ∀ T ∈ Submodule.span ℝ (Set.range fun idx : Fin k → Fin d ↦
        vecTensorProd fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))),
      ∃ U ∈ Submodule.span ℝ (Set.range (basisWedgeElem b (k := k))),
        (U : KArray n k) = altSymmLin T := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨idx, rfl⟩ := hy
      refine ⟨((Nat.factorial k : ℝ)⁻¹ * Real.sqrt (Nat.factorial k : ℝ)) •
          ⟨wedgeArray (fun r ↦ (b (idx r) : EuclideanSpace ℝ (Fin n))),
            wedgeArray_mem_alternatingArraySubspace fun r ↦ (b (idx r)).2⟩,
        Submodule.smul_mem _ _ (wedgeArray_mem_span_basisWedgeElem b idx), ?_⟩
      change _ = altSymm (vecTensorProd _)
      rw [altSymm_vecTensorProd]
      rfl
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨Ux, hUx, hUx_eq⟩ := hx
      obtain ⟨Uy, hUy, hUy_eq⟩ := hy
      exact ⟨Ux + Uy, Submodule.add_mem _ hUx hUy, by simp [hUx_eq, hUy_eq]⟩
    | smul c x _ hx =>
      obtain ⟨Ux, hUx, hUx_eq⟩ := hx
      exact ⟨c • Ux, Submodule.smul_mem _ c hUx, by simp [hUx_eq]⟩
  suffices hspan : ∀ T ∈ tensorPowerSubspace V k,
      ∃ U ∈ Submodule.span ℝ (Set.range (basisWedgeElem b (k := k))),
        (U : KArray n k) = altSymmLin T by
    obtain ⟨U, hU_mem, hU_eq⟩ := hspan W.1 hW_mem
    have hUW : U = W := Subtype.ext (hU_eq.trans hW_eq.symm)
    rwa [← hUW]
  intro T hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact hbasis_span _ (vecTensorProd_mem_span_basisTuple b k v)
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Ux, hUx, hUx_eq⟩ := hx
    obtain ⟨Uy, hUy, hUy_eq⟩ := hy
    exact ⟨Ux + Uy, Submodule.add_mem _ hUx hUy, by simp [hUx_eq, hUy_eq]⟩
  | smul c x _ hx =>
    obtain ⟨Ux, hUx, hUx_eq⟩ := hx
    exact ⟨c • Ux, Submodule.smul_mem _ c hUx, by simp [hUx_eq]⟩

/-- **Orthonormal basis of `Λ^k V`** (`main.tex` lines 398–417): given an orthonormal basis `b` of
`V` indexed by `Fin d`, the family `J ↦ b_{j₁} ∧ ⋯ ∧ b_{jₖ}` indexed by `MultiIndex d k` is an
orthonormal basis of `alternatingArraySubspace V k`. -/
def alternatingArrayBasis {n d : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (k : ℕ) :
    OrthonormalBasis (MultiIndex d k) ℝ (alternatingArraySubspace V k) :=
  OrthonormalBasis.mk (orthonormal_basisWedgeElem b) (span_basisWedgeElem b).ge

@[simp, grind =]
theorem alternatingArrayBasis_apply {n d k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (J : MultiIndex d k) :
    (alternatingArrayBasis b k J : KArray n k) =
      wedgeArray (fun r ↦ (b (multiIndexFun J r) : EuclideanSpace ℝ (Fin n))) := by
  change ((OrthonormalBasis.mk (orthonormal_basisWedgeElem b) (span_basisWedgeElem b).ge) J :
    KArray n k) = _
  rw [OrthonormalBasis.coe_mk]
  rfl

/-- The dimension of `alternatingArraySubspace V k` is `(dim V).choose k`. -/
@[simp]
theorem finrank_alternatingArraySubspace {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (k : ℕ) :
    Module.finrank ℝ (alternatingArraySubspace V k) = (Module.finrank ℝ V).choose k := by
  let b := stdOrthonormalBasis ℝ V
  rw [Module.finrank_eq_card_basis (alternatingArrayBasis b k).toBasis, card_multiIndex]

/-! ### 2. Generalized musical isomorphism on a subspace `V ⊆ ℝⁿ` -/

/-- Evaluating an alternating array `W ∈ alternatingArraySubspace V k` against elementary tensors
`v₁ ⊗ ⋯ ⊗ vₖ` defines a continuous alternating `k`-form on `V`. -/
def arrayToAlternatingForm {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (W : alternatingArraySubspace V k) : V [⋀^Fin k]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    { toMultilinearMap :=
        LinearMap.compMultilinearMap (innerₗ (KArray n k) W.1)
          ((vecTensorProdMultilinear n k).compLinearMap fun _ ↦ V.subtype)
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        change ⟪W.1, vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ = 0
        exact inner_vecTensorProd_eq_zero_of_isAlternatingArray W.2.2
          (congrArg Subtype.val hv) hij }

@[simp, grind =]
theorem arrayToAlternatingForm_apply {n k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (W : alternatingArraySubspace V k) (v : Fin k → V) :
    arrayToAlternatingForm V k W v =
      ⟪(W : KArray n k), vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ := by
  simp [arrayToAlternatingForm]

/-- Explicit orthonormal-basis representation of the musical array associated to `α`. -/
private def musicalArrayOfBasis {n d k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingArraySubspace V k :=
  ∑ J : MultiIndex d k,
    (Real.sqrt (Nat.factorial k : ℝ) * α (fun r ↦ b (multiIndexFun J r))) •
      alternatingArrayBasis b k J

private theorem inner_musicalArrayOfBasis_vecTensorProd {n d k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    ⟪(musicalArrayOfBasis b α : KArray n k),
      vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ = α v := by
  have hdual : LinearMap.BilinForm.dualBasis (innerₗ V) TauCeti.nondegenerate_inner b.toBasis =
      b.toBasis := by
    apply DFunLike.coe_injective
    funext i
    refine ext_inner_right ℝ fun (w : V) ↦ ?_
    rw [← b.sum_repr w, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_right, OrthonormalBasis.coe_toBasis]
    have hinner := LinearMap.BilinForm.apply_dualBasis_left (B := innerₗ V)
      TauCeti.nondegenerate_inner b.toBasis i j
    change ⟪LinearMap.BilinForm.dualBasis (innerₗ V) TauCeti.nondegenerate_inner b.toBasis i,
      b j⟫ = _ at hinner
    rw [hinner, b.inner_eq_ite]
    by_cases hij : j = i
    · subst hij; simp
    · have hij' : i ≠ j := Ne.symm hij
      simp [hij, hij']
  have hα_val : α v = ⟪(TauCeti.alternatingFormEquiv V k).symm α, exteriorPower.ιMulti ℝ k v⟫ :=
    (TauCeti.inner_alternatingFormEquiv_symm_ιMulti α v).symm
  rw [hα_val, Module.Basis.alternatingFormEquiv_symm_eq_sum b.toBasis α, hdual, sum_inner]
  rw [musicalArrayOfBasis, Submodule.coe_sum, sum_inner]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [SetLike.val_smul, real_inner_smul_left, real_inner_smul_left, alternatingArrayBasis_apply,
    inner_wedgeArray_vecTensorProd, OrthonormalBasis.coe_toBasis, exteriorPower.inner_ιMulti_ιMulti]
  have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsqrt : Real.sqrt (Nat.factorial k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdet : (Matrix.of fun p q ↦
      ⟪(b (multiIndexFun J p) : EuclideanSpace ℝ (Fin n)), (v q : EuclideanSpace ℝ (Fin n))⟫).det =
      (Matrix.of fun i j ↦ ⟪(b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) j, v i⟫).det := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hdet]
  change Real.sqrt (Nat.factorial k : ℝ) * α (b ∘ multiIndexFun J) *
      (1 / Real.sqrt (Nat.factorial k : ℝ) * _) =
    α (b ∘ multiIndexFun J) * _
  field_simp [hsqrt]

/-- **Generalized musical isomorphism, existence and uniqueness**
(`prop:musical-generalization`, `main.tex` lines 419–431 and Appendix A lines 1602–1718):
for every linear subspace `V ⊆ ℝⁿ` and alternating `k`-form `α : V [⋀^Fin k]→L[ℝ] ℝ`, there exists
a unique alternating array `W ∈ alternatingArraySubspace V k` such that
`α(v₁, …, vₖ) = ⟪W, v₁ ⊗ ⋯ ⊗ vₖ⟫_F` for all `v₁, …, vₖ ∈ V`. -/
theorem existsUnique_musicalArray {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    ∃! W : alternatingArraySubspace V k,
      ∀ v : Fin k → V,
        α v = ⟪(W : KArray n k), vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ := by
  let b := stdOrthonormalBasis ℝ V
  refine ⟨musicalArrayOfBasis b α, fun v ↦ (inner_musicalArrayOfBasis_vecTensorProd b α v).symm,
    fun W' hW' ↦ Subtype.ext <| ext_inner_vecTensorProd W'.2.1 (musicalArrayOfBasis b α).2.1
      fun v ↦ ?_⟩
  rw [← hW' v, inner_musicalArrayOfBasis_vecTensorProd]

/-- **Musical linear equivalence on `V ⊆ ℝⁿ`**: identifies continuous alternating `k`-forms
`V [⋀^Fin k]→L[ℝ] ℝ` with alternating `k`-arrays `alternatingArraySubspace V k`. -/
def musicalArrayEquiv {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] alternatingArraySubspace V k :=
  LinearEquiv.symm
    { toFun := arrayToAlternatingForm V k
      map_add' := fun W₁ W₂ ↦ by ext v; simp [inner_add_left]
      map_smul' := fun c W ↦ by ext v; simp [real_inner_smul_left]
      invFun := fun α ↦ (existsUnique_musicalArray V k α).exists.choose
      left_inv := fun W ↦ (existsUnique_musicalArray V k (arrayToAlternatingForm V k W)).unique
        (existsUnique_musicalArray V k (arrayToAlternatingForm V k W)).exists.choose_spec
        (fun v ↦ arrayToAlternatingForm_apply V W v)
      right_inv := fun α ↦ by
        ext v
        rw [arrayToAlternatingForm_apply]
        exact ((existsUnique_musicalArray V k α).exists.choose_spec v).symm }

/-- Pairing `musicalArrayEquiv V k α` against an elementary tensor `v₁ ⊗ ⋯ ⊗ vₖ` recovers `α v`
(`eq:musical-iso`). -/
@[simp]
theorem inner_musicalArrayEquiv_vecTensorProd {n k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    ⟪(musicalArrayEquiv V k α : KArray n k),
      vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ = α v := by
  have h := (musicalArrayEquiv V k).symm_apply_apply α
  simpa [musicalArrayEquiv] using (congrArg (fun β : V [⋀^Fin k]→L[ℝ] ℝ ↦ β v) h)

/-- The inverse of `musicalArrayEquiv V k` evaluates an alternating array against elementary
tensors. -/
@[simp, grind =]
theorem musicalArrayEquiv_symm_apply {n k : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (W : alternatingArraySubspace V k)
    (v : Fin k → V) :
    (musicalArrayEquiv V k).symm W v =
      ⟪(W : KArray n k), vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ := by
  simp [musicalArrayEquiv]

/-- Uniqueness characterization of `musicalArrayEquiv V k α`: an alternating array in
`alternatingArraySubspace V k` equals `musicalArrayEquiv V k α` iff its Frobenius inner product
with every elementary tensor `v₁ ⊗ ⋯ ⊗ vₖ` equals `α v`. -/
theorem eq_musicalArrayEquiv_iff {n k : ℕ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {W : alternatingArraySubspace V k} {α : V [⋀^Fin k]→L[ℝ] ℝ} :
    W = musicalArrayEquiv V k α ↔
      ∀ v : Fin k → V,
        α v = ⟪(W : KArray n k), vecTensorProd fun r ↦ (v r : EuclideanSpace ℝ (Fin n))⟫ := by
  rw [← (musicalArrayEquiv V k).symm_apply_eq]
  refine ⟨fun h v ↦ by rw [← h, musicalArrayEquiv_symm_apply], fun h ↦ ?_⟩
  ext v
  rw [musicalArrayEquiv_symm_apply, h v]

/-- **Explicit orthonormal-basis expansion of `musicalArrayEquiv`**: for any orthonormal basis `b`
of `V` indexed by `Fin d`, the musical array representing `α` is
`∑_{J} √(k!) α(b_{j₁}, …, b_{jₖ}) (b_{j₁} ∧ ⋯ ∧ b_{jₖ})`. -/
theorem musicalArrayEquiv_eq_sum_orthonormalBasis {n d k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    musicalArrayEquiv V k α =
      ∑ J : MultiIndex d k,
        (Real.sqrt (Nat.factorial k : ℝ) * α (fun r ↦ b (multiIndexFun J r))) •
          alternatingArrayBasis b k J := by
  symm
  rw [eq_musicalArrayEquiv_iff]
  intro v
  exact (inner_musicalArrayOfBasis_vecTensorProd b α v).symm

/-- Ambient `KArray` expansion of `musicalArrayEquiv V k α` in any orthonormal basis `b` of `V`. -/
theorem coe_musicalArrayEquiv_eq_sum_orthonormalBasis {n d k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (musicalArrayEquiv V k α : KArray n k) =
      ∑ J : MultiIndex d k,
        (Real.sqrt (Nat.factorial k : ℝ) * α (fun r ↦ b (multiIndexFun J r))) •
          wedgeArray (fun r ↦ (b (multiIndexFun J r) : EuclideanSpace ℝ (Fin n))) := by
  rw [musicalArrayEquiv_eq_sum_orthonormalBasis b α, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [SetLike.val_smul, alternatingArrayBasis_apply]

/-- Pairing `musicalArrayEquiv V k α` against the basis wedge `b_{J}` extracts
`√(k!) * α(b_{j₁}, …, b_{jₖ})`. -/
theorem inner_musicalArrayEquiv_wedgeArray {n d k : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (b : OrthonormalBasis (Fin d) ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (J : MultiIndex d k) :
    ⟪(musicalArrayEquiv V k α : KArray n k),
      wedgeArray (fun r ↦ (b (multiIndexFun J r) : EuclideanSpace ℝ (Fin n)))⟫ =
      Real.sqrt (Nat.factorial k : ℝ) * α (fun r ↦ b (multiIndexFun J r)) := by
  have hsub : ⟪musicalArrayEquiv V k α, alternatingArrayBasis b k J⟫ =
      Real.sqrt (Nat.factorial k : ℝ) * α (fun r ↦ b (multiIndexFun J r)) := by
    classical
    rw [musicalArrayEquiv_eq_sum_orthonormalBasis b α, sum_inner]
    simp_rw [real_inner_smul_left, OrthonormalBasis.inner_eq_ite]
    simp
  rw [← alternatingArrayBasis_apply]
  exact hsub

/-- **Relation between the Frobenius inner product of musical arrays and the Gram inner product of
forms**: `⟪α₁^♯, α₂^♯⟫_F = k! * TauCeti.alternatingFormInner V k α₁ α₂`. -/
theorem inner_musicalArrayEquiv {n k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (α₁ α₂ : V [⋀^Fin k]→L[ℝ] ℝ) :
    ⟪(musicalArrayEquiv V k α₁ : KArray n k), (musicalArrayEquiv V k α₂ : KArray n k)⟫ =
      (Nat.factorial k : ℝ) * TauCeti.alternatingFormInner V k α₁ α₂ := by
  let b := stdOrthonormalBasis ℝ V
  change ⟪musicalArrayEquiv V k α₁, musicalArrayEquiv V k α₂⟫ = _
  rw [← (alternatingArrayBasis b k).sum_inner_mul_inner (musicalArrayEquiv V k α₁)
    (musicalArrayEquiv V k α₂)]
  rw [TauCeti.alternatingFormInner_eq_sum b α₁ α₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have h₁ : ⟪musicalArrayEquiv V k α₁, alternatingArrayBasis b k J⟫ =
      Real.sqrt (Nat.factorial k : ℝ) * α₁ (fun r ↦ b (multiIndexFun J r)) := by
    change ⟪(musicalArrayEquiv V k α₁ : KArray n k),
      (alternatingArrayBasis b k J : KArray n k)⟫ = _
    rw [alternatingArrayBasis_apply]
    exact inner_musicalArrayEquiv_wedgeArray b α₁ J
  have h₂ : ⟪alternatingArrayBasis b k J, musicalArrayEquiv V k α₂⟫ =
      Real.sqrt (Nat.factorial k : ℝ) * α₂ (fun r ↦ b (multiIndexFun J r)) := by
    rw [real_inner_comm]
    change ⟪(musicalArrayEquiv V k α₂ : KArray n k),
      (alternatingArrayBasis b k J : KArray n k)⟫ = _
    rw [alternatingArrayBasis_apply]
    exact inner_musicalArrayEquiv_wedgeArray b α₂ J
  rw [h₁, h₂]
  have hpos : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
  calc
    (Real.sqrt (Nat.factorial k : ℝ) * α₁ (fun r ↦ b (multiIndexFun J r))) *
        (Real.sqrt (Nat.factorial k : ℝ) * α₂ (fun r ↦ b (multiIndexFun J r))) =
      (Real.sqrt (Nat.factorial k : ℝ) * Real.sqrt (Nat.factorial k : ℝ)) *
        (α₁ (fun r ↦ b (multiIndexFun J r)) * α₂ (fun r ↦ b (multiIndexFun J r))) := by ring
    _ = (Nat.factorial k : ℝ) *
        (α₁ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J) *
          α₂ (b ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) := by
      rw [Real.mul_self_sqrt hpos]
      rfl

/-- For `k = 1`, `musicalArrayEquiv V 1` reproduces the classical Riesz musical isomorphism
`α(![v]) = ⟪W, v⟫` upon identifying `KArray n 1` with `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_musicalArrayEquiv_one {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) :
    α ![v] =
      ⟪(WithLp.toLp 2 (fun j : Fin n ↦ (musicalArrayEquiv V 1 α : KArray n 1) (fun _ ↦ j)) :
          EuclideanSpace ℝ (Fin n)),
        (v : EuclideanSpace ℝ (Fin n))⟫ := by
  have h1 := inner_musicalArrayEquiv_vecTensorProd V α ![v]
  rw [← h1, frobInner_eq_sum, PiLp.inner_apply]
  let e : Fin n ≃ (Fin 1 → Fin n) :=
    { toFun := fun j _ ↦ j
      invFun := fun I ↦ I 0
      left_inv := fun _ ↦ rfl
      right_inv := fun I ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e, vecTensorProd_apply, mul_comm]

end Papers.arxiv_2607_23192.DifferentialArray

end
