module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.GaloisRingSNF
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Local Algebra Modulo `p^2`: Schur Complement Reduction and Divided Schur Rank

This module formalizes Section 3 of `arXiv:2607.05800` (`main.tex:396-513`):
* `snf_r0_eq_rank_mod_p`: the unit multiplicity `r₀` equals `rank_F (A mod p)` (`main.tex:408`).
* `schur_complement_reduction`: Lemma 3.1 (`\label{lem:schur}`, `main.tex:429-441`), showing that
  when the leading `a × a` block `B` of `A' = [[B, C], [D, E]]` is nonsingular modulo `p` and
  `rank_F (A' mod p) = a`, `B` is invertible over `Rhat`, `A'` is unimodularly equivalent over
  `Rhat` to `diag(B, J)` with `J = E - D B⁻¹ C`, and `J ≡ 0 (mod p)`.
* `divided_schur_rank`: Lemma 3.2 (`\label{lem:divided-schur-rank}`, `main.tex:486-492`),
  showing that `T = J / p mod p ∈ F^{k × k}` satisfies `r₁ = rank_F(T)` and `r₂ = k - rank_F(T)`.
* `exists_snf_galoisRing` and `exists_snf_zmod`: unconditional existence (and uniqueness) of
  Smith normal form modulo `p^2` over `GR(p^2, d)` and `ℤ/p^2ℤ`.
-/

public section

namespace Papers.arxiv_2607_05800

open Polynomial

section MatrixUnitsAndRank

/-- Reindex a `(Fin a ⊕ Fin k) × (Fin a ⊕ Fin k)` block matrix to `Fin n × Fin n` given
`h : a + k = n`. -/
def reindexBlocks {a k n : ℕ} {R : Type*} (h : a + k = n)
    (M : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) R) : Matrix (Fin n) (Fin n) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  M.submatrix e.symm e.symm

/-- Reindexing blocks preserves matrix multiplication. -/
theorem reindexBlocks_mul {a k n : ℕ} {R : Type*} [Semiring R] (h : a + k = n)
    (M N : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) R) :
    reindexBlocks h (M * N) = reindexBlocks h M * reindexBlocks h N := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  exact (Matrix.submatrix_mul_equiv M N e.symm e.symm e.symm).symm

/-- Reindexing blocks maps the identity to the identity. -/
theorem reindexBlocks_one {a k n : ℕ} {R : Type*} [Zero R] [One R] (h : a + k = n) :
    reindexBlocks h (1 : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) R) = 1 := by
  ext i j
  simp [reindexBlocks, Matrix.one_apply]

/-- Reindexing blocks commutes with entrywise maps. -/
theorem reindexBlocks_map {a k n : ℕ} {R S : Type*} (h : a + k = n) (φ : R → S)
    (M : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) R) :
    (reindexBlocks h M).map φ = reindexBlocks h (M.map φ) := by
  ext i j
  rfl

/-- Top-left `a × a` block of an `n × n` matrix given `a + k = n`. -/
def topLeftBlock {a k n : ℕ} {R : Type*} (h : a + k = n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin a) (Fin a) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)

/-- Top-right `a × k` block of an `n × n` matrix. -/
def topRightBlock {a k n : ℕ} {R : Type*} (h : a + k = n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin a) (Fin k) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)

/-- Bottom-left `k × a` block of an `n × n` matrix. -/
def botLeftBlock {a k n : ℕ} {R : Type*} (h : a + k = n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin a) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)

/-- Bottom-right `k × k` block of an `n × n` matrix. -/
def botRightBlock {a k n : ℕ} {R : Type*} (h : a + k = n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)

/-- Entry formula for `topLeftBlock`. -/
theorem topLeftBlock_apply {a k n : ℕ} {R : Type*} (h : a + k = n) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin a) :
    topLeftBlock h A i j = A ((finSumFinEquiv.trans (finCongr h)) (Sum.inl i))
      ((finSumFinEquiv.trans (finCongr h)) (Sum.inl j)) := by
  simp [topLeftBlock]

/-- Entry formula for `botRightBlock`. -/
theorem botRightBlock_apply {a k n : ℕ} {R : Type*} (h : a + k = n) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin k) :
    botRightBlock h A i j = A ((finSumFinEquiv.trans (finCongr h)) (Sum.inr i))
      ((finSumFinEquiv.trans (finCongr h)) (Sum.inr j)) := by
  simp [botRightBlock]

/-- Entry formula for `reindexBlocks`. -/
theorem reindexBlocks_apply {a k n : ℕ} {R : Type*} (h : a + k = n)
    (M : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) R) (i j : Fin n) :
    reindexBlocks h M i j =
      M ((finSumFinEquiv.trans (finCongr h)).symm i)
        ((finSumFinEquiv.trans (finCongr h)).symm j) := by
  simp [reindexBlocks]

/-- Any `n × n` matrix equals the reindexed `fromBlocks` of its four blocks. -/
theorem reindexBlocks_fromBlocks_eq {a k n : ℕ} {R : Type*} (h : a + k = n)
    (A : Matrix (Fin n) (Fin n) R) :
    reindexBlocks h (Matrix.fromBlocks (topLeftBlock h A) (topRightBlock h A)
      (botLeftBlock h A) (botRightBlock h A)) = A := by
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  ext i j
  change Matrix.fromBlocks (topLeftBlock h A) (topRightBlock h A)
      (botLeftBlock h A) (botRightBlock h A) (e.symm i) (e.symm j) = A i j
  cases hi : e.symm i with
  | inl i1 =>
    cases hj : e.symm j with
    | inl j1 =>
      simp only [Matrix.fromBlocks_apply₁₁, topLeftBlock, Matrix.submatrix_apply,
        Function.comp_apply]
      have hi' : e (Sum.inl i1) = i := by rw [← hi, Equiv.apply_symm_apply]
      have hj' : e (Sum.inl j1) = j := by rw [← hj, Equiv.apply_symm_apply]
      rw [hi', hj']
    | inr j2 =>
      simp only [Matrix.fromBlocks_apply₁₂, topRightBlock, Matrix.submatrix_apply,
        Function.comp_apply]
      have hi' : e (Sum.inl i1) = i := by rw [← hi, Equiv.apply_symm_apply]
      have hj' : e (Sum.inr j2) = j := by rw [← hj, Equiv.apply_symm_apply]
      rw [hi', hj']
  | inr i2 =>
    cases hj : e.symm j with
    | inl j1 =>
      simp only [Matrix.fromBlocks_apply₂₁, botLeftBlock, Matrix.submatrix_apply,
        Function.comp_apply]
      have hi' : e (Sum.inr i2) = i := by rw [← hi, Equiv.apply_symm_apply]
      have hj' : e (Sum.inl j1) = j := by rw [← hj, Equiv.apply_symm_apply]
      rw [hi', hj']
    | inr j2 =>
      simp only [Matrix.fromBlocks_apply₂₂, botRightBlock, Matrix.submatrix_apply,
        Function.comp_apply]
      have hi' : e (Sum.inr i2) = i := by rw [← hi, Equiv.apply_symm_apply]
      have hj' : e (Sum.inr j2) = j := by rw [← hj, Equiv.apply_symm_apply]
      rw [hi', hj']

/-- Reindexing rows and columns by equivalences preserves matrix rank over a field. -/
theorem rank_submatrix_equiv {K : Type*} [Field K] {m n m' n' : Type*}
    [Fintype n] [Fintype n'] (A : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  let f₁ : (m → K) ≃ₗ[K] (m' → K) := LinearEquiv.funCongrLeft K K e₁
  let f₂ : (n' → K) ≃ₗ[K] (n → K) := LinearEquiv.funCongrLeft K K e₂.symm
  have hcomp : (A.submatrix e₁ e₂).mulVecLin =
      f₁.toLinearMap ∘ₗ A.mulVecLin ∘ₗ f₂.toLinearMap := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change ∑ j : n', A (e₁ i) (e₂ j) * v j = ∑ j : n, A (e₁ i) j * v (e₂.symm j)
    rw [← Equiv.sum_comp e₂]
    refine Finset.sum_congr rfl fun j _ => by simp
  unfold Matrix.rank
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

/-- A square matrix over `GaloisRing p 2 f` is invertible iff its reduction modulo `p` has
nonzero determinant. -/
theorem isUnit_matrix_iff_residue_det_ne_zero {p a : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f)) :
    IsUnit B ↔ (B.map (GaloisRing.residue p 2 f)).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, GaloisRing.isUnit_iff hf hirr, RingHom.map_det]
  rfl

/-- Any invertible matrix over the residue field lifts to an invertible matrix over
`GaloisRing p 2 f`. -/
theorem exists_gl_lift {p k : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (U₀ : Matrix.GeneralLinearGroup (Fin k) (ResField p f)) :
    ∃ U : Matrix.GeneralLinearGroup (Fin k) (GaloisRing p 2 f),
      (U : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)).map (GaloisRing.residue p 2 f) = U₀ := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  let M : Matrix (Fin k) (Fin k) (GaloisRing p 2 f) :=
    (U₀ : Matrix (Fin k) (Fin k) (ResField p f)).map (liftRing p f hf)
  have hmap : M.map (GaloisRing.residue p 2 f) = U₀ := by
    ext i j
    simp [M]
  have hdet : (M.map (GaloisRing.residue p 2 f)).det ≠ 0 := by
    rw [hmap]
    exact (Matrix.isUnit_iff_isUnit_det _).mp U₀.isUnit |>.ne_zero
  have hunit : IsUnit M := (isUnit_matrix_iff_residue_det_ne_zero hf hirr M).mpr hdet
  exact ⟨hunit.unit, by simpa using hmap⟩

/-- Rank of a diagonal `1^{r₀}, 0^{n-r₀}` matrix over a field equals `r₀` (when `r₀ ≤ n`). -/
theorem rank_diag_ones_zeros {K : Type*} [Field K] {n r₀ : ℕ} (hr : r₀ ≤ n) :
    (Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r₀ then (1 : K) else 0)).rank = r₀ := by
  let D : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal fun i : Fin n => if (i : ℕ) < r₀ then (1 : K) else 0
  let basisVec : Fin r₀ → (Fin n → K) :=
    fun j => Pi.single (M := fun _ => K) (⟨j.1, by omega⟩ : Fin n) (1 : K)
  have hrange : LinearMap.range D.mulVecLin = Submodule.span K (Set.range basisVec) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hvec : D.mulVecLin v = ∑ j : Fin r₀, v ⟨j.1, by omega⟩ • basisVec j := by
        ext i
        simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
        by_cases hi : (i : ℕ) < r₀
        · rw [ite_eq_left hi, one_mul, Finset.sum_eq_single ⟨i.1, hi⟩]
          · simp
          · intro b _ hb
            have hne : i ≠ (⟨b.1, by omega⟩ : Fin n) := fun h =>
              hb (Fin.ext (congrArg (fun x : Fin n => x.1) h).symm)
            simp [hne]
          · simp
        · rw [ite_eq_right (fun h => absurd h hi), zero_mul]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : i ≠ (⟨b.1, by omega⟩ : Fin n) := fun h => by
            have : i.1 = b.1 := congrArg (fun x : Fin n => x.1) h
            omega
          simp [hne]
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨basisVec j, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, basisVec, Pi.single_apply]
      by_cases hij : i = ⟨j.1, by omega⟩
      · subst hij; simp [j.2]
      · simp [hij]
  have hli : LinearIndependent K basisVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrFun hg ⟨j.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply,
      Pi.zero_apply] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb
      have hne : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨b.1, by omega⟩ := fun h =>
        hb (Fin.ext (congrArg (fun x : Fin n => x.1) h).symm)
      simp [hne]
    · simp
  unfold Matrix.rank
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Over a field `K`, every `k × k` matrix `M` is equivalent via `GL_k(K)` to
`diag(1^{rank M}, 0^{k - rank M})`. -/
theorem exists_gl_mul_mul_eq_diag_rank {K : Type*} [Field K] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) K) :
    ∃ U₀ V₀ : Matrix.GeneralLinearGroup (Fin k) K,
      (U₀ : Matrix (Fin k) (Fin k) K) * M * (V₀ : Matrix (Fin k) (Fin k) K) =
        Matrix.diagonal fun i : Fin k => if (i : ℕ) < M.rank then (1 : K) else 0 := by
  classical
  let f : (Fin k → K) →ₗ[K] (Fin k → K) := M.mulVecLin
  set r := M.rank
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  have hker_W : Module.finrank K (LinearMap.ker f) + Module.finrank K W = k := by
    have := Submodule.finrank_add_eq_of_isCompl hW
    simpa [Module.finrank_pi] using this
  let hW_iso : W ≃ₗ[K] LinearMap.range f := by
    refine LinearEquiv.ofBijective (f.domRestrict W |>.codRestrict (LinearMap.range f)
      fun x => LinearMap.mem_range_self f x.1) ⟨?_, ?_⟩
    · intro x y hxy
      have h0 : f (x.1 - y.1) = 0 := by
        have h1 : f x.1 = f y.1 := congrArg Subtype.val hxy
        rw [map_sub, h1, sub_self]
      have hmem : x.1 - y.1 ∈ LinearMap.ker f ⊓ W := ⟨h0, W.sub_mem x.2 y.2⟩
      rw [hW.inf_eq_bot] at hmem
      have hzero : x.1 - y.1 = 0 := by simpa using hmem
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · rintro ⟨_, ⟨v, rfl⟩⟩
      have hmem : v ∈ LinearMap.ker f ⊔ W := by rw [hW.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change f w = f (u + w)
      rw [map_add, LinearMap.mem_ker.mp hu, zero_add]
  have hrW : Module.finrank K W = r := by
    rw [hW_iso.finrank_eq]; rfl
  have hr_le : r ≤ k := by omega
  have hker_dim : Module.finrank K (LinearMap.ker f) = k - r := by omega
  obtain ⟨U_comp, hU_comp⟩ := Submodule.exists_isCompl (LinearMap.range f)
  have hU_dim : Module.finrank K U_comp = k - r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hU_comp
    have hrf : Module.finrank K (LinearMap.range f) = r := rfl
    rw [Module.finrank_pi, Fintype.card_fin, hrf] at h1
    omega
  let bW : Module.Basis (Fin r) K W :=
    (Module.finBasis K W).reindex (finCongr hrW)
  let bK : Module.Basis (Fin (k - r)) K (LinearMap.ker f) :=
    (Module.finBasis K (LinearMap.ker f)).reindex (finCongr hker_dim)
  let bR : Module.Basis (Fin r) K (LinearMap.range f) := bW.map hW_iso
  let bU : Module.Basis (Fin (k - r)) K U_comp :=
    (Module.finBasis K U_comp).reindex (finCongr hU_dim)
  let eIdx : Fin r ⊕ Fin (k - r) ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega))
  let bDomSum : Module.Basis (Fin r ⊕ Fin (k - r)) K (Fin k → K) :=
    (bW.prod bK).map (Submodule.prodEquivOfIsCompl W (LinearMap.ker f) hW.symm)
  let bCodSum : Module.Basis (Fin r ⊕ Fin (k - r)) K (Fin k → K) :=
    (bR.prod bU).map (Submodule.prodEquivOfIsCompl (LinearMap.range f) U_comp hU_comp)
  let bDom : Module.Basis (Fin k) K (Fin k → K) := bDomSum.reindex eIdx
  let bCod : Module.Basis (Fin k) K (Fin k → K) := bCodSum.reindex eIdx
  let bStd : Module.Basis (Fin k) K (Fin k → K) := Pi.basisFun K (Fin k)
  let V_mat : Matrix (Fin k) (Fin k) K := bStd.toMatrix bDom
  let U_mat : Matrix (Fin k) (Fin k) K := bCod.toMatrix bStd
  have hV_unit : IsUnit V_mat := by
    refine ⟨⟨V_mat, bDom.toMatrix bStd, ?_, ?_⟩, rfl⟩
    · exact Module.Basis.toMatrix_mul_toMatrix_flip bStd bDom
    · exact Module.Basis.toMatrix_mul_toMatrix_flip bDom bStd
  have hU_unit : IsUnit U_mat := by
    refine ⟨⟨U_mat, bStd.toMatrix bCod, ?_, ?_⟩, rfl⟩
    · exact Module.Basis.toMatrix_mul_toMatrix_flip bCod bStd
    · exact Module.Basis.toMatrix_mul_toMatrix_flip bStd bCod
  refine ⟨hU_unit.unit, hV_unit.unit, ?_⟩
  change U_mat * M * V_mat = _
  have hmul_entry : ∀ i j : Fin k, (U_mat * M * V_mat) i j = bCod.repr (f (bDom j)) i := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hMV : ∀ l : Fin k, (M * V_mat) l j = f (bDom j) l := by
      intro l
      rw [Matrix.mul_apply]
      simp only [V_mat, Module.Basis.toMatrix_apply, bStd, Pi.basisFun_repr]
      rfl
    simp_rw [hMV]
    have hlin_sum : f (bDom j) = ∑ l : Fin k, f (bDom j) l • bStd l :=
      (bStd.sum_repr (f (bDom j))).symm
    conv_rhs => rw [hlin_sum, map_sum]
    have hsum_apply : ∀ (s : Finset (Fin k)) (g : Fin k → Fin k →₀ K),
        (∑ l ∈ s, g l) i = ∑ l ∈ s, g l i := fun s g =>
      map_sum (Finsupp.applyAddHom i) g s
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hej : ∀ x : Fin k, eIdx.symm x =
      if h : (x : ℕ) < r then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1 - r, by omega⟩ := by
    intro x
    apply eIdx.injective
    rw [Equiv.apply_symm_apply]
    split_ifs with h
    · ext; simp [eIdx, finSumFinEquiv]
    · ext; simp [eIdx, finSumFinEquiv]; omega
  have hfbDom : ∀ j : Fin k, f (bDom j) = if (j : ℕ) < r then bCod j else 0 := by
    intro j
    simp only [bDom, bCod, Module.Basis.reindex_apply, hej]
    split_ifs with hj
    · have hdom : bDomSum (Sum.inl ⟨j.1, hj⟩) = (bW ⟨j.1, hj⟩ : Fin k → K) := by
        simp only [bDomSum, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (bW ⟨j.1, hj⟩ : Fin k → K) + (0 : LinearMap.ker f) = _
        rw [ZeroMemClass.coe_zero, add_zero]
      have hcod : bCodSum (Sum.inl ⟨j.1, hj⟩) = (bR ⟨j.1, hj⟩ : Fin k → K) := by
        simp only [bCodSum, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (bR ⟨j.1, hj⟩ : Fin k → K) + (0 : U_comp) = _
        rw [ZeroMemClass.coe_zero, add_zero]
      rw [hdom, hcod]
      simp only [bR, Module.Basis.map_apply]
      rfl
    · have hdom : bDomSum (Sum.inr ⟨j.1 - r, by omega⟩) =
          (bK ⟨j.1 - r, by omega⟩ : Fin k → K) := by
        simp only [bDomSum, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (0 : W) + (bK ⟨j.1 - r, by omega⟩ : Fin k → K) = _
        rw [ZeroMemClass.coe_zero, zero_add]
      rw [hdom]
      exact LinearMap.mem_ker.mp (bK ⟨j.1 - r, by omega⟩).2
  ext i j
  rw [hmul_entry i j, hfbDom j, Matrix.diagonal_apply]
  by_cases hj : (j : ℕ) < r
  · rw [ite_eq_left hj]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left hj, Module.Basis.repr_self, Finsupp.single_eq_same]
    · rw [ite_eq_right (fun h => absurd h hij), Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hij]
  · rw [ite_eq_right (fun h => absurd h hj), map_zero, Finsupp.zero_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_right (fun h => absurd h hj)]
    · rw [ite_eq_right (fun h => absurd h hij)]

/-- The unit multiplicity `r₀` in the Smith normal form modulo `p^2` equals `rank_F(A mod p)`
(`main.tex:408`). -/
theorem snf_r0_eq_rank_mod_p {p n r₀ r₁ r₂ : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    {A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)}
    (hA : HasSNFMultiplicities p A r₀ r₁ r₂) :
    r₀ = (A.map (GaloisRing.residue p 2 f)).rank := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  obtain ⟨hsum, U, V, hUV⟩ := hasSNFMultiplicities_iff.mp hA
  have hmap := congrArg (Matrix.map · (GaloisRing.residue p 2 f)) hUV
  rw [Matrix.map_mul, Matrix.map_mul] at hmap
  have hdiag : (snfDiag p n r₀ r₁ (R := GaloisRing p 2 f)).map (GaloisRing.residue p 2 f) =
      Matrix.diagonal fun i : Fin n =>
        if (i : ℕ) < r₀ then (1 : ResField p f) else 0 := by
    ext i j
    simp only [Matrix.map_apply, snfDiag_apply, Matrix.diagonal_apply]
    split_ifs with hij h1 h2
    · exact map_one _
    · rw [map_natCast, ← map_natCast (AdjoinRoot.of _), ZMod.natCast_self, map_zero]
    · exact map_zero _
    · exact map_zero _
  rw [hdiag] at hmap
  have hU_unit : IsUnit ((U : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).map
      (GaloisRing.residue p 2 f)) :=
    (Matrix.GeneralLinearGroup.map (GaloisRing.residue p 2 f) U).isUnit
  have hV_unit : IsUnit ((V : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).map
      (GaloisRing.residue p 2 f)) :=
    (Matrix.GeneralLinearGroup.map (GaloisRing.residue p 2 f) V).isUnit
  have hrank_eq :
      ((U : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).map (GaloisRing.residue p 2 f) *
        A.map (GaloisRing.residue p 2 f) *
        (V : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).map (GaloisRing.residue p 2 f)).rank =
      (A.map (GaloisRing.residue p 2 f)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit)]
  rw [← hrank_eq, hmap]
  exact (rank_diag_ones_zeros (K := ResField p f) (by omega : r₀ ≤ n)).symm

/-- Rank of a block-diagonal matrix over a field equals the sum of the ranks of its blocks. -/
theorem rank_fromBlocks_diag {K : Type*} [Field K] {a k : ℕ}
    (B : Matrix (Fin a) (Fin a) K) (J : Matrix (Fin k) (Fin k) K) :
    (Matrix.fromBlocks B 0 0 J).rank = B.rank + J.rank := by
  let e : (Fin a ⊕ Fin k → K) ≃ₗ[K] (Fin a → K) × (Fin k → K) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin k) K K
  have hmap : (Matrix.fromBlocks B 0 0 J).mulVecLin =
      e.symm.toLinearMap ∘ₗ (B.mulVecLin.prodMap J.mulVecLin) ∘ₗ e.toLinearMap := by
    refine LinearMap.ext fun v => funext fun i => ?_
    cases i with
    | inl i1 =>
      change ∑ x : Fin a ⊕ Fin k, Matrix.fromBlocks B 0 0 J (Sum.inl i1) x * v x =
        ∑ j : Fin a, B i1 j * v (Sum.inl j)
      simp [Fintype.sum_sum_type]
    | inr i2 =>
      change ∑ x : Fin a ⊕ Fin k, Matrix.fromBlocks B 0 0 J (Sum.inr i2) x * v x =
        ∑ j : Fin k, J i2 j * v (Sum.inr j)
      simp [Fintype.sum_sum_type]
  unfold Matrix.rank
  rw [hmap, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq,
    LinearMap.range_prodMap]
  let fProd : (LinearMap.range B.mulVecLin × LinearMap.range J.mulVecLin) →ₗ[K]
      (LinearMap.range B.mulVecLin).prod (LinearMap.range J.mulVecLin) :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eProd : (LinearMap.range B.mulVecLin × LinearMap.range J.mulVecLin) ≃ₗ[K]
      (LinearMap.range B.mulVecLin).prod (LinearMap.range J.mulVecLin) :=
    LinearEquiv.ofBijective fProd
      ⟨fun a b h => by
        have h1 : a.1.1 = b.1.1 := congrArg (fun x => x.1.1) h
        have h2 : a.2.1 = b.2.1 := congrArg (fun x => x.1.2) h
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h2),
       fun ⟨⟨x, y⟩, hx, hy⟩ => ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
  rw [← eProd.finrank_eq, Module.finrank_prod]

end MatrixUnitsAndRank

section SchurComplement

variable {p a k n : ℕ} {f : ℤ[X]} [Fact p.Prime]

/-- **Lemma 3.1 (`lem:schur`, Schur complement reduction, `main.tex:429-441`)**:
Let `A' = [[B, C], [D, E]]` over `Rhat = GR(p^2, d)` with `B ∈ Rhat^{a × a}` and
`rank_F(A' mod p) = a`. If `B mod p` is nonsingular, then:
1. `B` is invertible over `Rhat`;
2. `A'` is unimodularly equivalent over `Rhat` to `diag(B, J)` where `J = E - D B⁻¹ C`;
3. `J ≡ 0 (mod p)` (every entry of `J` vanishes under `GaloisRing.residue p 2 f`). -/
theorem schur_complement_reduction (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (hB_ns : (B.map (GaloisRing.residue p 2 f)).det ≠ 0)
    (hrank : have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      ((Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f)).rank = a) :
    IsUnit B ∧
      (∃ L R : Matrix.GeneralLinearGroup (Fin a ⊕ Fin k) (GaloisRing p 2 f),
        (L : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f)) *
            Matrix.fromBlocks B C D E *
            (R : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f)) =
          Matrix.fromBlocks B 0 0 (E - D * B⁻¹ * C)) ∧
      (E - D * B⁻¹ * C).map (GaloisRing.residue p 2 f) = 0 := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hB_unit : IsUnit B := (isUnit_matrix_iff_residue_det_ne_zero hf hirr B).mpr hB_ns
  have hB_inv_left : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB_unit)
  have hB_inv_right : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB_unit)
  let L_mat : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f) :=
    Matrix.fromBlocks 1 0 (-(D * B⁻¹)) 1
  let R_mat : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f) :=
    Matrix.fromBlocks 1 (-(B⁻¹ * C)) 0 1
  have hL_unit : IsUnit L_mat := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_one, isUnit_one⟩
  have hR_unit : IsUnit R_mat := by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  have heq : L_mat * Matrix.fromBlocks B C D E * R_mat =
      Matrix.fromBlocks B 0 0 (E - D * B⁻¹ * C) := by
    simp only [L_mat, R_mat, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    · rw [← Matrix.mul_assoc, hB_inv_right, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.mul_assoc, hB_inv_left, Matrix.mul_one, neg_add_cancel]
    · simp only [Matrix.mul_assoc, hB_inv_left, Matrix.mul_one, neg_add_cancel,
        Matrix.zero_mul]
      rw [sub_eq_neg_add]
      simp
  have hJ_mod : (E - D * B⁻¹ * C).map (GaloisRing.residue p 2 f) = 0 := by
    have hmap := congrArg (Matrix.map · (GaloisRing.residue p 2 f)) heq
    rw [Matrix.map_mul, Matrix.map_mul] at hmap
    have hL_mod : IsUnit (L_mat.map (GaloisRing.residue p 2 f)) :=
      (Matrix.GeneralLinearGroup.map (GaloisRing.residue p 2 f) hL_unit.unit).isUnit
    have hR_mod : IsUnit (R_mat.map (GaloisRing.residue p 2 f)) :=
      (Matrix.GeneralLinearGroup.map (GaloisRing.residue p 2 f) hR_unit.unit).isUnit
    have hrank_diag : (Matrix.fromBlocks (B.map (GaloisRing.residue p 2 f)) 0 0
        ((E - D * B⁻¹ * C).map (GaloisRing.residue p 2 f))).rank = a := by
      have hfb : (Matrix.fromBlocks B 0 0 (E - D * B⁻¹ * C)).map (GaloisRing.residue p 2 f) =
          Matrix.fromBlocks (B.map (GaloisRing.residue p 2 f)) 0 0
            ((E - D * B⁻¹ * C).map (GaloisRing.residue p 2 f)) := by
        ext (i | i) (j | j) <;> simp
      rw [← hfb, ← hmap,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hR_mod),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hL_mod)]
      exact hrank
    rw [rank_fromBlocks_diag] at hrank_diag
    have hBrank : (B.map (GaloisRing.residue p 2 f)).rank = a := by
      have hBu : IsUnit (B.map (GaloisRing.residue p 2 f)).det := isUnit_iff_ne_zero.mpr hB_ns
      have := Matrix.rank_of_isUnit (B.map (GaloisRing.residue p 2 f))
        ((Matrix.isUnit_iff_isUnit_det _).mpr hBu)
      simpa using this
    have hJrank : ((E - D * B⁻¹ * C).map (GaloisRing.residue p 2 f)).rank = 0 := by omega
    exact Matrix.rank_eq_zero_iff.mp hJrank
  exact ⟨hB_unit, ⟨hL_unit.unit, hR_unit.unit, heq⟩, hJ_mod⟩

/-- The unique divided Schur complement `T = J / p mod p ∈ F^{k × k}` (`main.tex:484`),
where `J = E - D B⁻¹ C`. -/
noncomputable def dividedSchur (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)) :
    Matrix (Fin k) (Fin k) (ResField p f) :=
  Matrix.of fun i j => divP p f hf ((E - D * B⁻¹ * C) i j)

/-- Entry formula for `dividedSchur`. -/
theorem dividedSchur_apply (hf : f.Monic)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)) (i j : Fin k) :
    dividedSchur hf B C D E i j = divP p f hf ((E - D * B⁻¹ * C) i j) := by
  simp [dividedSchur]

/-- `dividedSchur` satisfies `mulP (T i j) = J i j` whenever `J ≡ 0 (mod p)`. -/
theorem mulP_dividedSchur (hf : f.Monic)
    {B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f)}
    {C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f)}
    {D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f)}
    {E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)}
    (hJ : (E - D * B⁻¹ * C).map (GaloisRing.residue p 2 f) = 0)
    (i j : Fin k) :
    mulP p f hf (dividedSchur hf B C D E i j) = (E - D * B⁻¹ * C) i j := by
  have hij : GaloisRing.residue p 2 f ((E - D * B⁻¹ * C) i j) = 0 := by
    have := congrFun (congrFun hJ i) j
    simpa using this
  exact mulP_divP p f hf hij

/-- **Lemma 3.2 (`lem:divided-schur-rank`, `main.tex:486-492`)**:
With `A'` reindexed from `[[B, C], [D, E]]` (`a + k = n`), `B mod p` nonsingular, and
`rank_F(A' mod p) = a`, the Smith normal form multiplicities of `A'` over `GR(p^2, d)` are
`r₀ = a`, `r₁ = rank_F(T)`, and `r₂ = k - rank_F(T)` where `T = dividedSchur`. -/
theorem divided_schur_rank (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (hsum : a + k = n)
    (B : Matrix (Fin a) (Fin a) (GaloisRing p 2 f))
    (C : Matrix (Fin a) (Fin k) (GaloisRing p 2 f))
    (D : Matrix (Fin k) (Fin a) (GaloisRing p 2 f))
    (E : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
    (hB_ns : (B.map (GaloisRing.residue p 2 f)).det ≠ 0)
    (hrank : have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      ((Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f)).rank = a) :
    have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
    HasSNFMultiplicities p (reindexBlocks hsum (Matrix.fromBlocks B C D E))
      a (dividedSchur hf B C D E).rank (k - (dividedSchur hf B C D E).rank) := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  obtain ⟨hB_unit, ⟨L, R, hLR⟩, hJ_mod⟩ :=
    schur_complement_reduction hf hirr B C D E hB_ns hrank
  set J := E - D * B⁻¹ * C
  set T := dividedSchur hf B C D E
  set b := T.rank
  have hb_le : b ≤ k := Matrix.rank_le_height T
  obtain ⟨U₀, V₀, hU₀V₀⟩ := exists_gl_mul_mul_eq_diag_rank T
  obtain ⟨U_lift, hU_lift⟩ := exists_gl_lift hf hirr U₀
  obtain ⟨V_lift, hV_lift⟩ := exists_gl_lift hf hirr V₀
  have hUJV : (U_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)) * J *
      (V_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)) =
      Matrix.diagonal fun i : Fin k => if (i : ℕ) < b then (p : GaloisRing p 2 f) else 0 := by
    let T_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f) := T.map (liftRing p f hf)
    have hJ_eq : J = (p : GaloisRing p 2 f) • T_lift := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, T_lift, Matrix.map_apply]
      have h1 := mulP_residue p f hf (liftRing p f hf (T i j))
      rw [residue_liftRing] at h1
      rw [← h1]
      exact (mulP_dividedSchur hf hJ_mod i j).symm
    have hres_prod :
        ((U_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f)) * T_lift *
          (V_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))).map (GaloisRing.residue p 2 f) =
        Matrix.diagonal fun i : Fin k => if (i : ℕ) < b then (1 : ResField p f) else 0 := by
      rw [Matrix.map_mul, Matrix.map_mul, hU_lift, hV_lift]
      have hT_map : T_lift.map (GaloisRing.residue p 2 f) = T := by
        ext i j; simp [T_lift]
      rw [hT_map, hU₀V₀]
    rw [hJ_eq, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    rw [← mulP_residue p f hf]
    have hij := congrFun (congrFun hres_prod i) j
    simp only [Matrix.map_apply, Matrix.diagonal_apply] at hij
    rw [hij]
    split_ifs with h1 h2
    · exact mulP_one p f hf
    · exact mulP_zero p f hf
    · exact mulP_zero p f hf
  let U_blk : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f) :=
    Matrix.fromBlocks B⁻¹ 0 0 (U_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
  let V_blk : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f) :=
    Matrix.fromBlocks 1 0 0 (V_lift : Matrix (Fin k) (Fin k) (GaloisRing p 2 f))
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_det
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_det
  have hB_inv_unit : IsUnit B⁻¹ := ⟨⟨B⁻¹, B, hB_inv_mul, hB_mul_inv⟩, rfl⟩
  have hU_blk_unit : IsUnit U_blk := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨hB_inv_unit, U_lift.isUnit⟩
  have hV_blk_unit : IsUnit V_blk := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨isUnit_one, V_lift.isUnit⟩
  have hdiag_blk : U_blk * Matrix.fromBlocks B 0 0 J * V_blk =
      Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) (GaloisRing p 2 f)) 0 0
        (Matrix.diagonal fun i : Fin k => if (i : ℕ) < b then (p : GaloisRing p 2 f) else 0) := by
    simp only [U_blk, V_blk, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_one, add_zero, zero_add, hB_inv_mul, hUJV]
  let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
  let U_tot_blk := U_blk * (L : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f))
  let V_tot_blk := (R : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) (GaloisRing p 2 f)) * V_blk
  have hU_tot_unit : IsUnit (reindexBlocks hsum U_tot_blk) := by
    rcases hU_blk_unit.mul L.isUnit with ⟨u, hu⟩
    refine ⟨⟨reindexBlocks hsum U_tot_blk, reindexBlocks hsum (u.inv : Matrix _ _ _), ?_, ?_⟩, rfl⟩
    · rw [← reindexBlocks_mul]
      change reindexBlocks hsum (U_blk * (L : Matrix _ _ _) * u.inv) = 1
      rw [← hu, u.val_inv, reindexBlocks_one]
    · rw [← reindexBlocks_mul]
      change reindexBlocks hsum (u.inv * (U_blk * (L : Matrix _ _ _))) = 1
      rw [← hu, u.inv_val, reindexBlocks_one]
  have hV_tot_unit : IsUnit (reindexBlocks hsum V_tot_blk) := by
    rcases R.isUnit.mul hV_blk_unit with ⟨v, hv⟩
    refine ⟨⟨reindexBlocks hsum V_tot_blk, reindexBlocks hsum (v.inv : Matrix _ _ _), ?_, ?_⟩, rfl⟩
    · rw [← reindexBlocks_mul]
      change reindexBlocks hsum ((R : Matrix _ _ _) * V_blk * v.inv) = 1
      rw [← hv, v.val_inv, reindexBlocks_one]
    · rw [← reindexBlocks_mul]
      change reindexBlocks hsum (v.inv * ((R : Matrix _ _ _) * V_blk)) = 1
      rw [← hv, v.inv_val, reindexBlocks_one]
  refine HasSNFMultiplicities.mk (by omega) hU_tot_unit.unit hV_tot_unit.unit ?_
  change reindexBlocks hsum U_tot_blk * reindexBlocks hsum (Matrix.fromBlocks B C D E) *
      reindexBlocks hsum V_tot_blk = snfDiag p n a b
  rw [← reindexBlocks_mul, ← reindexBlocks_mul]
  have hblk_prod : U_tot_blk * Matrix.fromBlocks B C D E * V_tot_blk =
      Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) (GaloisRing p 2 f)) 0 0
        (Matrix.diagonal fun i : Fin k => if (i : ℕ) < b then (p : GaloisRing p 2 f) else 0) := by
    calc
      U_tot_blk * Matrix.fromBlocks B C D E * V_tot_blk
        = U_blk * ((L : Matrix _ _ _) * Matrix.fromBlocks B C D E * (R : Matrix _ _ _)) *
            V_blk := by
          simp only [U_tot_blk, V_tot_blk, Matrix.mul_assoc]
      _ = U_blk * Matrix.fromBlocks B 0 0 J * V_blk := by rw [hLR]
      _ = _ := hdiag_blk
  rw [hblk_prod]
  ext i j
  rw [reindexBlocks_apply, snfDiag_apply]
  have he_symm : ∀ x : Fin n, e.symm x =
      if hx : (x : ℕ) < a then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1 - a, by omega⟩ := by
    intro x
    apply e.injective
    rw [Equiv.apply_symm_apply]
    split_ifs with hx
    · ext; simp [e, finSumFinEquiv]
    · ext; simp [e, finSumFinEquiv]; omega
  change Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) (GaloisRing p 2 f)) 0 0
      (Matrix.diagonal fun i : Fin k => if (i : ℕ) < b then (p : GaloisRing p 2 f) else 0)
      (e.symm i) (e.symm j) = _
  rw [he_symm i, he_symm j]
  by_cases hi : (i : ℕ) < a
  · by_cases hj : (j : ℕ) < a
    · rw [dite_eq_left hi, dite_eq_left hj, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hi]
      · have hne : (⟨i.1, hi⟩ : Fin a) ≠ ⟨j.1, hj⟩ := fun h =>
          hij (Fin.ext (congrArg (fun x : Fin a => x.1) h))
        rw [ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h hij)]
    · rw [dite_eq_left hi, dite_eq_right hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [ite_eq_right (fun h => absurd h hij)]
  · by_cases hj : (j : ℕ) < a
    · rw [dite_eq_right hi, dite_eq_left hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [ite_eq_right (fun h => absurd h hij)]
    · rw [dite_eq_right hi, dite_eq_right hj, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun h => absurd h hi)]
        by_cases hlt : i.1 - a < b
        · rw [ite_eq_left hlt, ite_eq_left (by omega : (i : ℕ) < a + b)]
        · rw [ite_eq_right (fun h => absurd h hlt), ite_eq_right (fun h => hlt (by omega))]
      · have hne : (⟨i.1 - a, by omega⟩ : Fin k) ≠ ⟨j.1 - a, by omega⟩ := fun h => by
          have : i.1 - a = j.1 - a := congrArg Fin.val h
          exact hij (Fin.ext (by omega))
        rw [ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h hij)]

end SchurComplement

section SNFExistence

/-- **Existence of Smith normal form over `GR(p^2, d)`**: every `n × n` matrix over
`GaloisRing p 2 f` admits Smith multiplicities `(r₀, r₁, r₂)`. -/
theorem exists_snf_galoisRing {p n : ℕ} {f : ℤ[X]} [Fact p.Prime]
    (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p))))
    (A : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) :
    ∃ r₀ r₁ r₂ : ℕ, HasSNFMultiplicities p A r₀ r₁ r₂ := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  let A₀ := A.map (GaloisRing.residue p 2 f)
  set a := A₀.rank
  have ha_le : a ≤ n := Matrix.rank_le_height A₀
  set k := n - a
  have hsum : a + k = n := by omega
  obtain ⟨U₀, V₀, hU₀V₀⟩ := exists_gl_mul_mul_eq_diag_rank A₀
  obtain ⟨U, hU⟩ := exists_gl_lift hf hirr U₀
  obtain ⟨V, hV⟩ := exists_gl_lift hf hirr V₀
  let A' := (U : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) * A *
    (V : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))
  have hA'_mod : A'.map (GaloisRing.residue p 2 f) =
      Matrix.diagonal fun i : Fin n => if (i : ℕ) < a then (1 : ResField p f) else 0 := by
    simp only [A', Matrix.map_mul, hU, hV]
    exact hU₀V₀
  let B := topLeftBlock hsum A'
  let C := topRightBlock hsum A'
  let D := botLeftBlock hsum A'
  let E := botRightBlock hsum A'
  have hB_mod : B.map (GaloisRing.residue p 2 f) = 1 := by
    ext i j
    simp only [B, topLeftBlock, Matrix.map_apply, Matrix.submatrix_apply, Function.comp_apply]
    have hidx : (finSumFinEquiv.trans (finCongr hsum)) (Sum.inl i) = ⟨i.1, by omega⟩ := by
      ext; simp [finSumFinEquiv]
    have hidxj : (finSumFinEquiv.trans (finCongr hsum)) (Sum.inl j) = ⟨j.1, by omega⟩ := by
      ext; simp [finSumFinEquiv]
    have hij := congrFun (congrFun hA'_mod ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
    simp only [Matrix.map_apply, Matrix.diagonal_apply] at hij
    rw [hidx, hidxj, hij]
    simp [Matrix.one_apply, Fin.ext_iff, i.2]
  have hB_ns : (B.map (GaloisRing.residue p 2 f)).det ≠ 0 := by
    rw [hB_mod, Matrix.det_one]; exact one_ne_zero
  have hA'_eq : reindexBlocks hsum (Matrix.fromBlocks B C D E) = A' :=
    reindexBlocks_fromBlocks_eq hsum A'
  have hrank : ((Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f)).rank = a := by
    let e : Fin a ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
    have hsub : (Matrix.fromBlocks B C D E).map (GaloisRing.residue p 2 f) =
        (A'.map (GaloisRing.residue p 2 f)).submatrix e e := by
      ext i j
      have h1 := congrFun (congrFun hA'_eq (e i)) (e j)
      rw [reindexBlocks_apply] at h1
      change GaloisRing.residue p 2 f (Matrix.fromBlocks B C D E i j) =
        GaloisRing.residue p 2 f (A' (e i) (e j))
      simpa [e] using congrArg (GaloisRing.residue p 2 f) h1
    rw [hsub, rank_submatrix_equiv, hA'_mod]
    exact rank_diag_ones_zeros ha_le
  have hsnf' := divided_schur_rank hf hirr hsum B C D E hB_ns hrank
  rw [hA'_eq] at hsnf'
  have hsnfA := hsnf'.mul_equiv U⁻¹ V⁻¹
  have hcancel :
      ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) *
      A' * ((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) = A := by
    have hUinv : ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) *
        (U : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) = 1 := by exact_mod_cast Units.inv_mul U
    have hVinv : (V : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
        ((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) = 1 := by
      exact_mod_cast Units.mul_inv V
    calc
      ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) * A' *
          ((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _)
        = (((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _) *
            (U : Matrix (Fin n) (Fin n) (GaloisRing p 2 f))) * A *
          ((V : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)) *
            ((V⁻¹ : Matrix.GeneralLinearGroup (Fin n) (GaloisRing p 2 f)) : Matrix _ _ _)) := by
          simp only [A', Matrix.mul_assoc]
      _ = A := by rw [hUinv, hVinv, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel] at hsnfA
  exact ⟨a, (dividedSchur hf B C D E).rank, k - (dividedSchur hf B C D E).rank, hsnfA⟩

/-- **Existence of Smith normal form over `ℤ/p^2ℤ`**: every `n × n` matrix over `ℤ/p^2ℤ` admits
Smith multiplicities `(r₀, r₁, r₂)`. -/
theorem exists_snf_zmod {p n : ℕ} [Fact p.Prime] (A : Matrix (Fin n) (Fin n) (ZMod (p ^ 2))) :
    ∃ r₀ r₁ r₂ : ℕ, HasSNFMultiplicities p A r₀ r₁ r₂ := by
  have hirr : Irreducible ((X : ℤ[X]).map (Int.castRingHom (ZMod p))) := by
    simpa using Polynomial.irreducible_X (R := ZMod p)
  obtain ⟨r₀, r₁, r₂, h⟩ :=
    exists_snf_galoisRing Polynomial.monic_X hirr (A.map (zmodToGaloisRing p X))
  have hback := h.map (galoisRingXEquiv p).toRingHom
  have hA : (A.map (zmodToGaloisRing p X)).map (galoisRingXEquiv p).toRingHom = A := by
    ext i j
    exact galoisRingXEquiv_zmodToGaloisRing p (A i j)
  rw [hA] at hback
  exact ⟨r₀, r₁, r₂, hback⟩

end SNFExistence

end Papers.arxiv_2607_05800
