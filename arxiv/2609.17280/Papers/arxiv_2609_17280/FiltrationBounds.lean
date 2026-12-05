module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17280.Filtration
public import Papers.arxiv_2609_17280.Profiles
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Refined first-step filtration bound and Lie-algebra stabilizer bounds

Formalizes Step 3 Claim 2 (the normal-form matrix-pencil bound on the first filtration step),
the Lie-algebra form of the matrix-tuple stabilizer dimension bound, and the Lie-algebra form of
the good-basis tensor stabilizer dimension bound, built on Mathlib, TauCeti, and PaperLib
under standard Lean axioms.

## Main declarations

* `rowProfile_one_add_colProfile_one_le`, `finrank_range_filtrationMap_zero_le_sub`,
  `finrank_range_filtrationMap_zero_le`.
* `two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt`, `one_le_colProfile_one_of_antitone`,
  `one_le_rowProfile_one_of_antitone`, `finrank_tupleStabLie_le`,
  `finrank_stabLie_le_of_isInGoodBasis`.

## Source correspondence

Formalizes `arXiv:2609.17280v1`: Section 6 (`sec:filtration`, Step 3 `claim:2`), the Lie-algebra
form of `th:matrix-tuple` (Section 1.4), and the Lie-algebra form of `th:dim-stab-good-basis`
(Section 5).

-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_17280

/-! ### Step 3, Claim 2: Normal form and refined bound at the first step -/

section ClaimTwo

private lemma finrank_eq_of_submodule_eq' {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P Q : Submodule ℂ V} (h : P = Q) : Module.finrank ℂ P = Module.finrank ℂ Q := by
  subst h; rfl

private def stdRankMat (n q : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = j ∧ i.1 < q then 1 else 0

private lemma stdRankMat_apply {n q : ℕ} (i j : Fin n) :
    stdRankMat n q i j = if i = j ∧ i.1 < q then 1 else 0 := rfl

private lemma mulVec_stdRankMat {n q : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    (stdRankMat n q *ᵥ v) i = if i.1 < q then v i else 0 := by
  simp only [Matrix.mulVec, dotProduct, stdRankMat_apply]
  by_cases hi : i.1 < q <;> simp [hi]

private lemma stdRankMat_transpose (n q : ℕ) : (stdRankMat n q)ᵀ = stdRankMat n q := by
  ext i j
  simp only [Matrix.transpose_apply, stdRankMat_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma exists_tupleAction_eq_stdRankMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ g : MatrixTupleGroup n, g.1.1 * A * g.2.1ᵀ = stdRankMat n A.rank := by
  set q := A.rank
  have hqn : q ≤ n := Matrix.rank_le_height A
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.mulVecLin A
  let K := LinearMap.ker f
  let R := LinearMap.range f
  obtain ⟨W, hKW0⟩ := Submodule.exists_isCompl K
  have hWK : IsCompl W K := hKW0.symm
  let eWR_map : W →ₗ[ℂ] R := f.restrict (p := W) (q := R) fun x _ ↦ ⟨x, rfl⟩
  have heWR_bij : Function.Bijective eWR_map := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro w hw
      have hmem : w.1 ∈ W ⊓ K := ⟨w.2, congrArg Subtype.val hw⟩
      rw [hWK.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · rintro ⟨_, v, rfl⟩
      rcases Submodule.mem_sup.mp (show v ∈ W ⊔ K by rw [hWK.sup_eq_top]; trivial) with
        ⟨w, hw, k, hk, rfl⟩
      refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change f w = f (w + k)
      rw [map_add, LinearMap.mem_ker.mp hk, add_zero]
  let eWR : W ≃ₗ[ℂ] R := LinearEquiv.ofBijective eWR_map heWR_bij
  have hfinR : Module.finrank ℂ R = q := rfl
  have hfinW : Module.finrank ℂ W = q := (LinearEquiv.finrank_eq eWR).trans hfinR
  have hfinK : Module.finrank ℂ K = n - q := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at hrk
    change q + Module.finrank ℂ K = n at hrk
    omega
  obtain ⟨R', hRR'⟩ := Submodule.exists_isCompl R
  have hfinR' : Module.finrank ℂ R' = n - q := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hRR'
    rw [Module.finrank_fin_fun, hfinR] at hsum
    omega
  let bW : Module.Basis (Fin q) ℂ W := (Module.finBasis ℂ W).reindex (finCongr hfinW)
  let bK : Module.Basis (Fin (n - q)) ℂ K := (Module.finBasis ℂ K).reindex (finCongr hfinK)
  let bR : Module.Basis (Fin q) ℂ R := bW.map eWR
  let bR' : Module.Basis (Fin (n - q)) ℂ R' := (Module.finBasis ℂ R').reindex (finCongr hfinR')
  let eIdx : Fin q ⊕ Fin (n - q) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hqn))
  let bDom : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    ((bW.prod bK).map (Submodule.prodEquivOfIsCompl W K hWK)).reindex eIdx
  let bCod : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
    ((bR.prod bR').map (Submodule.prodEquivOfIsCompl R R' hRR')).reindex eIdx
  let eStd := Pi.basisFun ℂ (Fin n)
  let P : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := bCod.toMatrix eStd
      inv := eStd.toMatrix bCod
      val_inv := bCod.toMatrix_mul_toMatrix_flip eStd
      inv_val := eStd.toMatrix_mul_toMatrix_flip bCod }
  let Q : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := (eStd.toMatrix bDom)ᵀ
      inv := (bDom.toMatrix eStd)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, bDom.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, eStd.toMatrix_mul_toMatrix_flip, Matrix.transpose_one] }
  refine ⟨(P, Q), ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  have hQj : Q.1ᵀ *ᵥ Pi.single j (1 : ℂ) = bDom j := by
    rw [show Q.1ᵀ = eStd.toMatrix bDom from Matrix.transpose_transpose _]
    ext i; simp [Matrix.mulVec_single, Module.Basis.toMatrix_apply, eStd]
  have hPb : ∀ i : Fin n, P.1 *ᵥ bCod i = Pi.single i (1 : ℂ) := fun i ↦ by
    have hcol : eStd.toMatrix bCod *ᵥ Pi.single i (1 : ℂ) = bCod i := by
      ext r; simp [Matrix.mulVec_single, Module.Basis.toMatrix_apply, eStd]
    rw [← hcol, Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQj]
  have heIdx_lt : ∀ (j : Fin n) (hj : j.1 < q), eIdx.symm j = Sum.inl ⟨j.1, hj⟩ := fun j hj ↦ by
    apply eIdx.injective
    simp only [Equiv.apply_symm_apply, eIdx, Equiv.trans_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  have heIdx_ge : ∀ (j : Fin n) (hj : ¬ j.1 < q), eIdx.symm j = Sum.inr ⟨j.1 - q, by omega⟩ :=
    fun j hj ↦ by
      apply eIdx.injective
      simp only [Equiv.apply_symm_apply, eIdx, Equiv.trans_apply, finSumFinEquiv_apply_right]
      exact Fin.ext (by simp; omega)
  by_cases hj : j.1 < q
  · have hA : A *ᵥ bDom j = bCod j := by
      have hdom : bDom j = (bW ⟨j.1, hj⟩ : Fin n → ℂ) := by simp [bDom, heIdx_lt j hj]
      have hcod : bCod j = (bR ⟨j.1, hj⟩ : Fin n → ℂ) := by simp [bCod, heIdx_lt j hj]
      rw [hdom, hcod]; rfl
    rw [hA, hPb j]; ext i; rw [mulVec_stdRankMat]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [Pi.single_eq_of_ne hij]
  · have hA : A *ᵥ bDom j = 0 := by
      have hdom : bDom j = (bK ⟨j.1 - q, by omega⟩ : Fin n → ℂ) := by simp [bDom, heIdx_ge j hj]
      rw [hdom]; exact LinearMap.mem_ker.mp (bK ⟨j.1 - q, by omega⟩).2
    rw [hA, Matrix.mulVec_zero]; ext i; rw [mulVec_stdRankMat]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [Pi.single_eq_of_ne hij]

private noncomputable def mulVecEquiv' {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin A.1) (Matrix.mulVecLin (A⁻¹).1)
    (by apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec])
    (by apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec])

private noncomputable def lrMatEquiv' {n : ℕ} (g : MatrixTupleGroup n) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := g.1.1 * A * g.2.1ᵀ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
  invFun A := (g.1⁻¹).1 * A * (g.2⁻¹).1ᵀ
  left_inv A := by
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv A := by
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

private lemma colSpace_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (i : Fin d) :
    colSpace (tupleAction g M i) = (colSpace (M i)).map (mulVecEquiv' g.1).toLinearMap := by
  ext u
  simp only [colSpace_def, LinearMap.mem_range, Submodule.mem_map, tupleAction_apply,
    Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨M i *ᵥ (g.2.1ᵀ *ᵥ v), ⟨g.2.1ᵀ *ᵥ v, rfl⟩, ?_⟩
    change g.1.1 *ᵥ (M i *ᵥ (g.2.1ᵀ *ᵥ v)) = (g.1.1 * M i * g.2.1ᵀ) *ᵥ v
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨(g.2⁻¹).1ᵀ *ᵥ v, ?_⟩
    change (g.1.1 * M i * g.2.1ᵀ) *ᵥ ((g.2⁻¹).1ᵀ *ᵥ v) = g.1.1 *ᵥ (M i *ᵥ v)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one]

private lemma rowSpace_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (i : Fin d) :
    rowSpace (tupleAction g M i) = (rowSpace (M i)).map (mulVecEquiv' g.2).toLinearMap := by
  have htr : (tupleAction g M i)ᵀ = g.2.1 * (M i)ᵀ * g.1.1ᵀ := by
    rw [tupleAction_apply, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [rowSpace_eq_colSpace_transpose, rowSpace_eq_colSpace_transpose]
  have h := colSpace_tupleAction (g.2, g.1) (fun j ↦ (M j)ᵀ) i
  rw [tupleAction_apply] at h; rw [htr]; exact h

private lemma prefixColSpace_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    prefixColSpace (tupleAction g M) k =
      (prefixColSpace M k).map (mulVecEquiv' g.1).toLinearMap := by
  rw [prefixColSpace_def, prefixColSpace_def, Submodule.map_iSup]
  congr 1; funext i; rw [Submodule.map_iSup]; congr 1; funext _; exact colSpace_tupleAction g M i

private lemma prefixRowSpace_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    prefixRowSpace (tupleAction g M) k =
      (prefixRowSpace M k).map (mulVecEquiv' g.2).toLinearMap := by
  rw [prefixRowSpace_def, prefixRowSpace_def, Submodule.map_iSup]
  congr 1; funext i; rw [Submodule.map_iSup]; congr 1; funext _; exact rowSpace_tupleAction g M i

private lemma colProfile_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    colProfile (tupleAction g M) k = colProfile M k := by
  rw [colProfile_def, colProfile_def,
    finrank_eq_of_submodule_eq' (prefixColSpace_tupleAction g M (k.1 + 1)),
    finrank_eq_of_submodule_eq' (prefixColSpace_tupleAction g M k.1),
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

private lemma rowProfile_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    rowProfile (tupleAction g M) k = rowProfile M k := by
  rw [rowProfile_def, rowProfile_def,
    finrank_eq_of_submodule_eq' (prefixRowSpace_tupleAction g M (k.1 + 1)),
    finrank_eq_of_submodule_eq' (prefixRowSpace_tupleAction g M k.1),
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

private lemma rank_lrMatEquiv' {n : ℕ} (g : MatrixTupleGroup n)
    (A : Matrix (Fin n) (Fin n) ℂ) : (lrMatEquiv' g A).rank = A.rank := by
  have hle : ∀ (h : MatrixTupleGroup n) (B : Matrix (Fin n) (Fin n) ℂ),
      (lrMatEquiv' h B).rank ≤ B.rank := fun h B ↦
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine le_antisymm (hle g A) ?_
  have h2 := hle g⁻¹ (lrMatEquiv' g A)
  have hinv : lrMatEquiv' g⁻¹ (lrMatEquiv' g A) = A := (lrMatEquiv' g).left_inv A
  rwa [hinv] at h2

private lemma tupleMaxRank_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    tupleMaxRank (tupleAction g M) = tupleMaxRank M := by
  have hspan : Submodule.span ℂ (Set.range (tupleAction g M)) =
      (Submodule.span ℂ (Set.range M)).map (lrMatEquiv' g).toLinearMap := by
    rw [Submodule.map_span]
    congr 1; ext A
    have hact : ∀ i : Fin d, tupleAction g M i = lrMatEquiv' g (M i) := fun i ↦
      tupleAction_apply g M i
    simp only [Set.mem_range, Set.mem_image, hact]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨M i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  have hset : (Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
        (Submodule.span ℂ (Set.range (tupleAction g M)) : Set (Matrix (Fin n) (Fin n) ℂ)) =
      (Matrix.rank : Matrix (Fin n) (Fin n) ℂ → ℕ) ''
        (Submodule.span ℂ (Set.range M) : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    rw [hspan]; ext r; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨B, hB, rfl⟩, h⟩ ↦ ⟨B, hB, h ▸ (rank_lrMatEquiv' g B).symm⟩,
      fun ⟨B, hB, h⟩ ↦ ⟨lrMatEquiv' g B, ⟨B, hB, rfl⟩, h ▸ rank_lrMatEquiv' g B⟩⟩
  rw [tupleMaxRank_def, tupleMaxRank_def, hset]

private lemma range_filtrationMap_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    LinearMap.range (filtrationMap (tupleAction g M) k) =
      (LinearMap.range (filtrationMap M k)).map (lrMatEquiv' g).toLinearMap := by
  have hconj : ∀ (h : MatrixTupleGroup n) (N : Fin d → Matrix (Fin n) (Fin n) ℂ)
      (xy : tupleFiltration N k.1),
      (lrMatEquiv' h) (filtrationMap N k xy) ∈
        LinearMap.range (filtrationMap (tupleAction h N) k) := by
    intro h N xy
    let X' := h.1.1 * xy.1.1.1 * (h.1⁻¹).1
    let Y' := h.2.1 * xy.1.1.2 * (h.2⁻¹).1
    have hstab' : (X', Y') ∈ tupleStabLie (tupleAction h N) := by
      rw [mem_tupleStabLie_iff]; intro i
      have hi := (mem_tupleStabLie_iff.mp xy.1.2) i
      have h1 : X' * (h.1.1 * N i * h.2.1ᵀ) = h.1.1 * (xy.1.1.1 * N i) * h.2.1ᵀ := by
        simp only [X', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (h.1⁻¹).1 h.1.1, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
      have h2 : (h.1.1 * N i * h.2.1ᵀ) * Y'ᵀ = h.1.1 * (N i * xy.1.1.2ᵀ) * h.2.1ᵀ := by
        simp only [Y', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc h.2.1ᵀ (h.2⁻¹).1ᵀ, ← Matrix.transpose_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]
      rw [tupleAction_apply, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hi, Matrix.mul_zero,
        Matrix.zero_mul]
    have hfilt' : (⟨(X', Y'), hstab'⟩ : tupleStabLie (tupleAction h N)) ∈
        tupleFiltration (tupleAction h N) k.1 := by
      rw [mem_tupleFiltration_iff, prefixColSpace_tupleAction]
      rintro _ ⟨v, hv, rfl⟩
      change (h.1.1 * xy.1.1.1 * (h.1⁻¹).1) *ᵥ (h.1.1 *ᵥ v) = 0
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, (mem_tupleFiltration_iff.mp xy.2) v hv, Matrix.mulVec_zero]
    refine ⟨⟨⟨(X', Y'), hstab'⟩, hfilt'⟩, ?_⟩
    simp only [filtrationMap_apply, tupleAction_apply, lrMatEquiv', LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, X', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (h.1⁻¹).1 h.1.1, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  apply le_antisymm
  · rintro _ ⟨xy, rfl⟩
    have hmem := hconj g⁻¹ (tupleAction g M) xy
    have hinv : tupleAction g⁻¹ (tupleAction g M) = M := by
      rw [← tupleAction_mul, inv_mul_cancel, tupleAction_one]; rfl
    rw [hinv] at hmem
    exact ⟨lrMatEquiv' g⁻¹ (filtrationMap (tupleAction g M) k xy), hmem,
      (lrMatEquiv' g).right_inv _⟩
  · rintro _ ⟨_, ⟨xy, rfl⟩, rfl⟩
    exact hconj g M xy

private lemma finrank_range_filtrationMap_tupleAction {n d : ℕ} (g : MatrixTupleGroup n)
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (k : Fin d) :
    Module.finrank ℂ (LinearMap.range (filtrationMap (tupleAction g M) k)) =
      Module.finrank ℂ (LinearMap.range (filtrationMap M k)) := by
  rw [finrank_eq_of_submodule_eq' (range_filtrationMap_tupleAction g M k),
    LinearEquiv.finrank_map_eq]

private def mkIdxEmb {n q : ℕ} (hqn : q < n) (k : Fin n) (hk : q ≤ k.1) :
    Fin (q + 1) ↪ Fin n :=
  ⟨fun a ↦ if h : a.1 < q then ⟨a.1, lt_trans h hqn⟩ else k, by
    intro a b hab
    by_cases ha : a.1 < q <;> by_cases hb : b.1 < q
    · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; exact Fin.ext hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab; dsimp at hval; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab; dsimp at hval; omega
    · exact Fin.ext (by omega)⟩

private lemma stdRankMat_bottom_right_zero {n q : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hrk : ∀ t : ℂ, (t • stdRankMat n q + B).rank ≤ q)
    {i₀ j₀ : Fin n} (hi₀ : q ≤ i₀.1) (hj₀ : q ≤ j₀.1) : B i₀ j₀ = 0 := by
  by_contra hne
  have hqn : q < n := lt_of_le_of_lt hi₀ i₀.2
  let r : Fin (q + 1) ↪ Fin n := mkIdxEmb hqn i₀ hi₀
  let c : Fin (q + 1) ↪ Fin n := mkIdxEmb hqn j₀ hj₀
  have hr_lt : ∀ (a : Fin (q + 1)) (ha : a.1 < q), r a = ⟨a.1, lt_trans ha hqn⟩ :=
    fun _ ha ↦ by change (if h : _ then _ else _) = _; simp [ha]
  have hr_ge : ∀ (a : Fin (q + 1)), ¬ a.1 < q → r a = i₀ :=
    fun _ ha ↦ by change (if h : _ then _ else _) = _; simp [ha]
  have hc_lt : ∀ (b : Fin (q + 1)) (hb : b.1 < q), c b = ⟨b.1, lt_trans hb hqn⟩ :=
    fun _ hb ↦ by change (if h : _ then _ else _) = _; simp [hb]
  have hc_ge : ∀ (b : Fin (q + 1)), ¬ b.1 < q → c b = j₀ :=
    fun _ hb ↦ by change (if h : _ then _ else _) = _; simp [hb]
  let A : Matrix (Fin (q + 1)) (Fin (q + 1)) (Polynomial ℂ) :=
    Matrix.of fun a b ↦
      Polynomial.C (stdRankMat n q (r a) (c b)) * Polynomial.X + Polynomial.C (B (r a) (c b))
  have hA_eval : ∀ t : ℂ,
      Polynomial.eval t A.det = ((t • stdRankMat n q + B).submatrix r c).det := fun t ↦ by
    have hmap := RingHom.map_det (Polynomial.evalRingHom t) A
    change Polynomial.eval t A.det = (A.map (Polynomial.evalRingHom t)).det at hmap
    rw [hmap]; congr 1; ext a b
    simp only [A, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdet_zero : A.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have _ : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
    have hall : {t : ℂ | Polynomial.IsRoot A.det t} = Set.univ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, hA_eval]
      by_contra hdet_ne
      have hge := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hdet_ne⟩
      have hle := hrk t; omega
    rw [hall]; exact Set.infinite_univ
  have hA_entry : ∀ a b : Fin (q + 1),
      A a b = if a = b ∧ a.1 < q then Polynomial.X + Polynomial.C (B (r a) (c b))
        else Polynomial.C (B (r a) (c b)) := by
    intro a b
    by_cases h : a = b ∧ a.1 < q
    · rcases h with ⟨rfl, ha⟩
      simp [A, hr_lt a ha, hc_lt a ha, stdRankMat_apply, ha]
    · have h0 : stdRankMat n q (r a) (c b) = 0 := by
        rw [stdRankMat_apply]
        split_ifs with hcond
        · exfalso
          by_cases ha : a.1 < q
          · by_cases hb : b.1 < q
            · have hr : (r a).1 = a.1 := congrArg Fin.val (hr_lt a ha)
              have hc : (c b).1 = b.1 := congrArg Fin.val (hc_lt b hb)
              exact h ⟨Fin.ext (by rw [← hr, ← hc, hcond.1]), ha⟩
            · have hc : (c b).1 = j₀.1 := congrArg Fin.val (hc_ge b hb)
              have hval := congrArg Fin.val hcond.1; omega
          · have hr : (r a).1 = i₀.1 := congrArg Fin.val (hr_ge a ha); omega
        · rfl
      simp [A, h, h0]
  have hcoeff : A.det.coeff q = B i₀ j₀ := by
    rw [Matrix.det_apply]
    change Polynomial.lcoeff ℂ q (∑ σ : Equiv.Perm (Fin (q + 1)), _) = B i₀ j₀
    rw [map_sum]
    change ∑ σ : Equiv.Perm (Fin (q + 1)), _ = B i₀ j₀
    rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin (q + 1))) (Finset.mem_univ _)]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq,
        Polynomial.lcoeff_apply]
      rw [Fin.prod_univ_castSucc]
      have hlast : A (Fin.last q) (Fin.last q) = Polynomial.C (B i₀ j₀) := by
        rw [hA_entry, hr_ge (Fin.last q) (by simp), hc_ge (Fin.last q) (by simp)]; simp
      have hinit : ∀ a : Fin q,
          A a.castSucc a.castSucc = Polynomial.X + Polynomial.C (B (r a.castSucc) (c a.castSucc)) :=
        fun a ↦ by rw [hA_entry]; simp [a.2]
      simp_rw [hinit, hlast]
      set P : Polynomial ℂ := ∏ a : Fin q,
        (Polynomial.X + Polynomial.C (B (r a.castSucc) (c a.castSucc)))
      have hmonic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ ↦
        Polynomial.monic_X_add_C _
      have hdeg : P.natDegree = q := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_add_C _]; simp
      rw [Polynomial.coeff_mul_C, ← hdeg, hmonic.coeff_natDegree, one_mul]
    · intro σ _ hσ1
      rw [Polynomial.lcoeff_apply, Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
      have hlt : (∏ a : Fin (q + 1), A (σ a) a).natDegree < q := by
        have hnotall : ∃ a : Fin (q + 1), a.1 < q ∧ σ a ≠ a := by
          by_contra hall; push Not at hall
          apply hσ1; apply Equiv.ext; intro a; change σ a = a
          by_cases ha : a.1 < q
          · exact hall a ha
          · have halast : a = Fin.last q := Fin.ext (by simp [Fin.last]; omega)
            subst halast; by_contra hne_last
            have hlt_q : (σ (Fin.last q)).1 < q := by
              have : (σ (Fin.last q)).1 ≠ q := fun hq' ↦ hne_last (Fin.ext hq')
              omega
            exact hne_last (σ.injective (hall (σ (Fin.last q)) hlt_q))
        obtain ⟨a₀, ha₀_lt, ha₀_ne⟩ := hnotall
        have hdeg_le : ∀ a : Fin (q + 1),
            (A (σ a) a).natDegree ≤ if σ a = a ∧ a.1 < q then 1 else 0 := fun a ↦ by
          rw [hA_entry]
          by_cases h : σ a = a ∧ a.1 < q
          · simp [h]
          · have h' : ¬ (σ a = a ∧ (σ a).1 < q) := fun ⟨h1, h2⟩ ↦ h ⟨h1, h1 ▸ h2⟩
            simp [h, h']
        calc (∏ a : Fin (q + 1), A (σ a) a).natDegree
            ≤ ∑ a : Fin (q + 1), (A (σ a) a).natDegree := Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ a : Fin (q + 1), if σ a = a ∧ a.1 < q then 1 else 0 :=
              Finset.sum_le_sum fun a _ ↦ hdeg_le a
          _ < ∑ a : Fin (q + 1), if a.1 < q then 1 else 0 :=
              Finset.sum_lt_sum (fun a _ ↦ by split_ifs <;> omega)
                ⟨a₀, Finset.mem_univ _, by simp [ha₀_lt, ha₀_ne]⟩
          _ = q := by rw [Fin.sum_univ_castSucc]; simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  rw [hdet_zero, Polynomial.coeff_zero] at hcoeff
  exact hne hcoeff.symm

private def projBotLin {n q : ℕ} : (Fin n → ℂ) →ₗ[ℂ] (Fin (n - q) → ℂ) where
  toFun v a := v ⟨q + a.1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ker_projBotLin_eq_colSpace_stdRankMat {n q : ℕ} :
    LinearMap.ker (projBotLin (n := n) (q := q)) = colSpace (stdRankMat n q) := by
  ext v
  simp only [LinearMap.mem_ker, projBotLin, LinearMap.coe_mk, AddHom.coe_mk, colSpace_def,
    LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro hv; refine ⟨v, ?_⟩; ext i; rw [mulVec_stdRankMat]
    split_ifs with hi
    · rfl
    · have ha : (⟨q + (i.1 - q), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simpa [ha] using (congrFun hv ⟨i.1 - q, by omega⟩).symm
  · rintro ⟨w, rfl⟩; funext a; rw [mulVec_stdRankMat]; simp [show ¬ q + a.1 < q by omega]

private def botLeftBlock {n q : ℕ} (hq : q ≤ n) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n - q)) (Fin q) ℂ :=
  Matrix.of fun a b ↦ B ⟨q + a.1, by omega⟩ ⟨b.1, lt_of_lt_of_le b.2 hq⟩

private def topRightBlock {n q : ℕ} (hq : q ≤ n) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin q) (Fin (n - q)) ℂ :=
  Matrix.of fun a b ↦ B ⟨a.1, lt_of_lt_of_le a.2 hq⟩ ⟨q + b.1, by omega⟩

private lemma map_projBotLin_colSpace {n q : ℕ} (hq : q ≤ n) {B : Matrix (Fin n) (Fin n) ℂ}
    (hBR : ∀ i j : Fin n, q ≤ i.1 → q ≤ j.1 → B i j = 0) :
    (colSpace B).map (projBotLin (n := n) (q := q)) =
      LinearMap.range (Matrix.mulVecLin (botLeftBlock hq B)) := by
  have hcomp : projBotLin (n := n) (q := q) ∘ₗ Matrix.mulVecLin B =
      Matrix.mulVecLin (botLeftBlock hq B) ∘ₗ
        { toFun := fun (v : Fin n → ℂ) (b : Fin q) ↦ v ⟨b.1, lt_of_lt_of_le b.2 hq⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } := by
    apply LinearMap.ext; intro v; ext a
    simp only [LinearMap.comp_apply, projBotLin, Matrix.mulVecLin_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVec, dotProduct, botLeftBlock, Matrix.of_apply]
    let e : Fin q ⊕ Fin (n - q) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hzero : ∑ b : Fin (n - q), B ⟨q + a.1, by omega⟩ (e (Sum.inr b)) * v (e (Sum.inr b)) =
        0 := Finset.sum_eq_zero fun b _ ↦ by
      rw [hBR _ _ (by dsimp; omega) (by simp [e]), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show e (Sum.inl b) = ⟨b.1, lt_of_lt_of_le b.2 hq⟩ from Fin.ext (by simp [e])]
  have hsurj : Function.Surjective
      ({ toFun := fun (v : Fin n → ℂ) (b : Fin q) ↦ v ⟨b.1, lt_of_lt_of_le b.2 hq⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (Fin n → ℂ) →ₗ[ℂ] (Fin q → ℂ)) := fun w ↦
    ⟨fun j ↦ if h : j.1 < q then w ⟨j.1, h⟩ else 0, by ext b; simp [b.2]⟩
  rw [colSpace_def, ← LinearMap.range_comp, hcomp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]

private lemma colProfile_one_eq_rank_botLeft {n d q : ℕ} (hq : q ≤ n)
    {M : Fin d → Matrix (Fin n) (Fin n) ℂ} (hd : 2 ≤ d)
    (hM0 : M ⟨0, by omega⟩ = stdRankMat n q)
    (hBR : ∀ i j : Fin n, q ≤ i.1 → q ≤ j.1 → M ⟨1, by omega⟩ i j = 0) :
    colProfile M ⟨1, by omega⟩ = (botLeftBlock hq (M ⟨1, by omega⟩)).rank := by
  set M₁ := M ⟨1, by omega⟩
  have hU1 : prefixColSpace M 1 = colSpace (stdRankMat n q) := by
    simpa [prefixColSpace_zero, hM0] using prefixColSpace_succ M ⟨0, by omega⟩
  have hU2 : prefixColSpace M 2 = colSpace (stdRankMat n q) ⊔ colSpace M₁ := by
    simpa [hU1, M₁] using prefixColSpace_succ M ⟨1, by omega⟩
  let g : (colSpace (stdRankMat n q) ⊔ colSpace M₁ : Submodule ℂ (Fin n → ℂ)) →ₗ[ℂ]
      (Fin (n - q) → ℂ) :=
    (projBotLin (n := n) (q := q)).comp (colSpace (stdRankMat n q) ⊔ colSpace M₁).subtype
  have hker_g : (LinearMap.ker g).map (colSpace (stdRankMat n q) ⊔ colSpace M₁).subtype =
      colSpace (stdRankMat n q) := by
    ext v; simp only [Submodule.mem_map, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨u, hu⟩, hker, rfl⟩
      change u ∈ colSpace (stdRankMat n q)
      rw [← ker_projBotLin_eq_colSpace_stdRankMat]; exact hker
    · intro hv
      refine ⟨⟨v, Submodule.mem_sup_left hv⟩, ?_, rfl⟩
      change projBotLin (n := n) (q := q) v = 0
      rwa [← LinearMap.mem_ker, ker_projBotLin_eq_colSpace_stdRankMat]
  have hrange_g : LinearMap.range g = (colSpace M₁).map (projBotLin (n := n) (q := q)) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map, g, LinearMap.comp_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
      have hu0 : projBotLin (n := n) (q := q) u = 0 := by
        rw [← LinearMap.mem_ker, ker_projBotLin_eq_colSpace_stdRankMat]; exact hu
      exact ⟨w, hw, by rw [map_add, hu0, zero_add]⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, Submodule.mem_sup_right hw⟩, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  have hfin_ker :
      Module.finrank ℂ (LinearMap.ker g) = Module.finrank ℂ (colSpace (stdRankMat n q)) := by
    calc Module.finrank ℂ (LinearMap.ker g)
        = Module.finrank ℂ
            ((LinearMap.ker g).map (colSpace (stdRankMat n q) ⊔ colSpace M₁).subtype) :=
          (Submodule.finrank_map_subtype_eq _ _).symm
      _ = Module.finrank ℂ (colSpace (stdRankMat n q)) := finrank_eq_of_submodule_eq' hker_g
  rw [colProfile_def, finrank_eq_of_submodule_eq' hU2, finrank_eq_of_submodule_eq' hU1,
    Matrix.rank, ← map_projBotLin_colSpace hq hBR, ← hrange_g]
  omega

private lemma rowProfile_one_eq_rank_topRight {n d q : ℕ} (hq : q ≤ n)
    {M : Fin d → Matrix (Fin n) (Fin n) ℂ} (hd : 2 ≤ d)
    (hM0 : M ⟨0, by omega⟩ = stdRankMat n q)
    (hBR : ∀ i j : Fin n, q ≤ i.1 → q ≤ j.1 → M ⟨1, by omega⟩ i j = 0) :
    rowProfile M ⟨1, by omega⟩ = (topRightBlock hq (M ⟨1, by omega⟩)).rank := by
  let Mt : Fin d → Matrix (Fin n) (Fin n) ℂ := fun i ↦ (M i)ᵀ
  have hrow : rowProfile M ⟨1, by omega⟩ = colProfile Mt ⟨1, by omega⟩ := by
    rw [rowProfile_def, colProfile_def]
    congr 1 <;> exact finrank_eq_of_submodule_eq' (prefixRowSpace_eq_prefixColSpace_transpose M _)
  have hMt0 : Mt ⟨0, by omega⟩ = stdRankMat n q := by simp [Mt, hM0, stdRankMat_transpose]
  have hMtBR : ∀ i j : Fin n, q ≤ i.1 → q ≤ j.1 → Mt ⟨1, by omega⟩ i j = 0 := fun i j hi hj ↦
    hBR j i hj hi
  have htr : botLeftBlock hq (Mt ⟨1, by omega⟩) = (topRightBlock hq (M ⟨1, by omega⟩))ᵀ := by
    ext a b; rfl
  rw [hrow, colProfile_one_eq_rank_botLeft hq hd hMt0 hMtBR, htr, Matrix.rank_transpose]

private lemma rank_topRight_add_rank_botLeft_le {n q : ℕ} (hq : q ≤ n)
    {B : Matrix (Fin n) (Fin n) ℂ}
    (hBR : ∀ i j : Fin n, q ≤ i.1 → q ≤ j.1 → B i j = 0) :
    (topRightBlock hq B).rank + (botLeftBlock hq B).rank ≤ B.rank := by
  let g : colSpace B →ₗ[ℂ] (Fin (n - q) → ℂ) :=
    (projBotLin (n := n) (q := q)).comp (colSpace B).subtype
  have hrange_g : LinearMap.range g = LinearMap.range (Matrix.mulVecLin (botLeftBlock hq B)) := by
    rw [← map_projBotLin_colSpace hq hBR]; ext y; simp [g]
  let embTop : (Fin q → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun u i ↦ if h : i.1 < q then u ⟨i.1, h⟩ else 0
      map_add' := fun _ _ ↦ by ext i; by_cases h : i.1 < q <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i; by_cases h : i.1 < q <;> simp [h] }
  have hemb_inj : Function.Injective embTop := fun u₁ u₂ h ↦ by
    ext a; simpa [embTop, a.2] using congrFun h ⟨a.1, lt_of_lt_of_le a.2 hq⟩
  have hle_ker : (LinearMap.range (Matrix.mulVecLin (topRightBlock hq B))).map embTop ≤
      (LinearMap.ker g).map (colSpace B).subtype := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    let v : Fin n → ℂ := fun j ↦ if h : q ≤ j.1 then w ⟨j.1 - q, by omega⟩ else 0
    have hBv : B *ᵥ v = embTop (topRightBlock hq B *ᵥ w) := by
      ext i
      let e : Fin q ⊕ Fin (n - q) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq))
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hleft : ∑ a : Fin q, B i (e (Sum.inl a)) * v (e (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [show v (e (Sum.inl a)) = 0 by simp [v, e, show ¬ q ≤ a.1 by omega], mul_zero]
      rw [hleft, zero_add]
      by_cases hi : i.1 < q
      · simp only [embTop, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte, Matrix.mulVec,
          dotProduct, topRightBlock, Matrix.of_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show e (Sum.inr b) = ⟨q + b.1, by omega⟩ from Fin.ext (by simp [e]),
          show v ⟨q + b.1, by omega⟩ = w b by simp [v]]
      · simp only [embTop, LinearMap.coe_mk, AddHom.coe_mk, hi, ↓reduceDIte]
        exact Finset.sum_eq_zero fun b _ ↦ by rw [hBR i _ (by omega) (by simp [e]), zero_mul]
    have hmem_col : embTop (topRightBlock hq B *ᵥ w) ∈ colSpace B := by
      rw [colSpace_def]; exact ⟨v, hBv⟩
    refine ⟨⟨embTop (topRightBlock hq B *ᵥ w), hmem_col⟩, ?_, rfl⟩
    change projBotLin (n := n) (q := q) (embTop (topRightBlock hq B *ᵥ w)) = 0
    ext a; simp [projBotLin, embTop, show ¬ q + a.1 < q by omega]
  have hfin_top : (topRightBlock hq B).rank ≤ Module.finrank ℂ (LinearMap.ker g) := by
    calc (topRightBlock hq B).rank
        = Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (topRightBlock hq B))) := rfl
      _ = Module.finrank ℂ
            ((LinearMap.range (Matrix.mulVecLin (topRightBlock hq B))).map embTop) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective embTop hemb_inj _)
      _ ≤ Module.finrank ℂ ((LinearMap.ker g).map (colSpace B).subtype) :=
          Submodule.finrank_mono hle_ker
      _ = Module.finrank ℂ (LinearMap.ker g) := Submodule.finrank_map_subtype_eq _ _
  have hrk := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange_g, finrank_eq_of_submodule_eq' (colSpace_def B)] at hrk
  change (botLeftBlock hq B).rank + Module.finrank ℂ (LinearMap.ker g) = B.rank at hrk
  omega

private lemma exists_stdRankMat_normalForm {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : 2 ≤ d)
    (hc0 : colProfile M ⟨0, by omega⟩ = tupleMaxRank M) :
    ∃ g : MatrixTupleGroup n,
      tupleAction g M ⟨0, by omega⟩ = stdRankMat n (tupleMaxRank M) ∧
      (∀ i j : Fin n, tupleMaxRank M ≤ i.1 → tupleMaxRank M ≤ j.1 →
        tupleAction g M ⟨1, by omega⟩ i j = 0) := by
  set q := tupleMaxRank M
  have hM0_rk : (M ⟨0, by omega⟩).rank = q := by rwa [← colProfile_zero M (by omega)]
  obtain ⟨g, hg⟩ := exists_tupleAction_eq_stdRankMat (M ⟨0, by omega⟩)
  rw [hM0_rk] at hg
  have hM'0 : tupleAction g M ⟨0, by omega⟩ = stdRankMat n q :=
    (tupleAction_apply g M ⟨0, by omega⟩).trans hg
  have hq' : tupleMaxRank (tupleAction g M) = q := tupleMaxRank_tupleAction g M
  have hrk_lin : ∀ t : ℂ, (t • stdRankMat n q + tupleAction g M ⟨1, by omega⟩).rank ≤ q :=
    fun t ↦ by
      rw [← hM'0, ← hq']
      refine rank_le_tupleMaxRank ?_
      exact Submodule.add_mem _
        (Submodule.smul_mem _ t (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
        (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩)
  exact ⟨g, hM'0, fun i j hi hj ↦ stdRankMat_bottom_right_zero hrk_lin hi hj⟩

/-- If `d ≥ 2` and `colProfile M 0 = tupleMaxRank M`, then
`rowProfile M 1 + colProfile M 1 ≤ tupleMaxRank M`. -/
theorem rowProfile_one_add_colProfile_one_le {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : 2 ≤ d)
    (hc0 : colProfile M ⟨0, by omega⟩ = tupleMaxRank M) :
    rowProfile M ⟨1, by omega⟩ + colProfile M ⟨1, by omega⟩ ≤ tupleMaxRank M := by
  set q := tupleMaxRank M
  have hqn : q ≤ n := tupleMaxRank_le M
  obtain ⟨g, hM'0, hBR⟩ := exists_stdRankMat_normalForm M hd hc0
  set M' := tupleAction g M
  have hr1 : rowProfile M ⟨1, by omega⟩ = (topRightBlock hqn (M' ⟨1, by omega⟩)).rank := by
    rw [← rowProfile_tupleAction g M ⟨1, by omega⟩, rowProfile_one_eq_rank_topRight hqn hd hM'0 hBR]
  have hc1 : colProfile M ⟨1, by omega⟩ = (botLeftBlock hqn (M' ⟨1, by omega⟩)).rank := by
    rw [← colProfile_tupleAction g M ⟨1, by omega⟩, colProfile_one_eq_rank_botLeft hqn hd hM'0 hBR]
  rw [hr1, hc1]
  have hM'1_rk : (M' ⟨1, by omega⟩).rank ≤ q := by
    rw [show q = tupleMaxRank M' from (tupleMaxRank_tupleAction g M).symm]
    exact rank_le_tupleMaxRank (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩)
  exact (rank_topRight_add_rank_botLeft_le hqn hBR).trans hM'1_rk

private def subStabMap {q : ℕ} (S : Submodule ℂ (Fin q → ℂ)) :
    Matrix (Fin q) (Fin q) ℂ →ₗ[ℂ] (S →ₗ[ℂ] ((Fin q → ℂ) ⧸ S)) :=
  LinearMap.mk₂ ℂ (fun (P : Matrix (Fin q) (Fin q) ℂ) (v : S) ↦ S.mkQ (P *ᵥ v.1))
    (fun _ _ _ ↦ by rw [Matrix.add_mulVec, map_add])
    (fun _ _ _ ↦ by rw [Matrix.smul_mulVec, map_smul])
    (fun _ _ _ ↦ by rw [Submodule.coe_add, Matrix.mulVec_add, map_add])
    (fun _ _ _ ↦ by rw [Submodule.coe_smul_of_tower, Matrix.mulVec_smul, map_smul])

private lemma finrank_ker_subStabMap {q : ℕ} (S : Submodule ℂ (Fin q → ℂ)) :
    Module.finrank ℂ (LinearMap.ker (subStabMap S)) =
      q ^ 2 - Module.finrank ℂ S * (q - Module.finrank ℂ S) := by
  have hsurj : Function.Surjective (subStabMap S) := by
    intro f
    obtain ⟨S', hSS'⟩ := Submodule.exists_isCompl S
    let eQ : S' ≃ₗ[ℂ] ((Fin q → ℂ) ⧸ S) :=
      LinearEquiv.ofBijective (S.mkQ.comp S'.subtype) (by
        refine ⟨?_, ?_⟩
        · rw [injective_iff_map_eq_zero]; intro x hx
          have hbot : x.1 ∈ S ⊓ S' := ⟨(Submodule.Quotient.mk_eq_zero S).mp hx, x.2⟩
          rw [hSS'.inf_eq_bot, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
        · intro y
          induction y using Submodule.Quotient.induction_on with
          | H v =>
            rcases Submodule.mem_sup.mp (show v ∈ S ⊔ S' by rw [hSS'.sup_eq_top]; trivial) with
              ⟨s, hs, s', hs', rfl⟩
            exact ⟨⟨s', hs'⟩, by simp [Submodule.Quotient.mk_eq_zero, hs]⟩)
    let pS : (Fin q → ℂ) →ₗ[ℂ] S := Submodule.projectionOnto S S' hSS'
    let L : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) := S'.subtype.comp (eQ.symm.toLinearMap.comp (f.comp pS))
    refine ⟨LinearMap.toMatrix' L, ?_⟩
    ext v
    change S.mkQ ((LinearMap.toMatrix' L) *ᵥ v.1) = f v
    rw [show (LinearMap.toMatrix' L) *ᵥ v.1 = L v.1 by simp]
    change S.mkQ (S'.subtype (eQ.symm (f (pS v.1)))) = f v
    rw [Submodule.projectionOnto_apply_left hSS' v]; exact eQ.apply_symm_apply (f v)
  have hrk := LinearMap.finrank_range_add_finrank_ker (subStabMap S)
  have hrange : Module.finrank ℂ (LinearMap.range (subStabMap S)) =
      Module.finrank ℂ S * (q - Module.finrank ℂ S) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap]
    have hqsub := Submodule.finrank_quotient_add_finrank S
    rw [Module.finrank_fin_fun] at hqsub; congr 1; omega
  have hdom : Module.finrank ℂ (Matrix (Fin q) (Fin q) ℂ) = q ^ 2 := by
    simp [Module.finrank_matrix, sq]
  omega

/-- Sharper first-step filtration bound: if `d ≥ 2` and `colProfile M 0 = tupleMaxRank M`, then
`dim (range (filtrationMap M 0)) ≤ q^2 - r_1 * (q - r_1)` where `q = tupleMaxRank M` and
`r_1 = rowProfile M 1`. -/
theorem finrank_range_filtrationMap_zero_le_sub {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : 2 ≤ d)
    (hc0 : colProfile M ⟨0, by omega⟩ = tupleMaxRank M) :
    Module.finrank ℂ (LinearMap.range (filtrationMap M ⟨0, by omega⟩)) ≤
      (tupleMaxRank M) ^ 2 -
        rowProfile M ⟨1, by omega⟩ * (tupleMaxRank M - rowProfile M ⟨1, by omega⟩) := by
  set q := tupleMaxRank M
  have hqn : q ≤ n := tupleMaxRank_le M
  obtain ⟨g, hM'0, hBR⟩ := exists_stdRankMat_normalForm M hd hc0
  set M' := tupleAction g M
  rw [← finrank_range_filtrationMap_tupleAction g M ⟨0, by omega⟩,
    ← rowProfile_tupleAction g M ⟨1, by omega⟩, rowProfile_one_eq_rank_topRight hqn hd hM'0 hBR]
  set B := M' ⟨1, by omega⟩
  set S : Submodule ℂ (Fin q → ℂ) := LinearMap.range (Matrix.mulVecLin (topRightBlock hqn B))
  let castQ : Fin q → Fin n := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hqn⟩
  let castR : Fin (n - q) → Fin n := fun b ↦ ⟨q + b.1, by omega⟩
  let topLeft : LinearMap.range (filtrationMap M' ⟨0, by omega⟩) →ₗ[ℂ]
      LinearMap.ker (subStabMap S) :=
    { toFun := fun N ↦
        ⟨Matrix.of fun a b ↦ N.1 (castQ a) (castQ b), by
          rcases N with ⟨Nmat, xy, hNmat⟩
          have hNmat' : Nmat = xy.1.1.1 * stdRankMat n q := by
            rw [← hNmat, filtrationMap_apply, hM'0]
          set X := xy.1.1.1; set Y := xy.1.1.2
          have h0 : X * stdRankMat n q + stdRankMat n q * Yᵀ = 0 := by
            simpa [hM'0] using (mem_tupleStabLie_iff.mp xy.1.2) ⟨0, by omega⟩
          have h1 : X * B + B * Yᵀ = 0 := (mem_tupleStabLie_iff.mp xy.1.2) ⟨1, by omega⟩
          have hY_bl : ∀ (j k : Fin n), q ≤ j.1 → k.1 < q → Y j k = 0 := fun j k hj hk ↦ by
            have hent := congrFun (congrFun h0 k) j
            simp only [Matrix.add_apply, Matrix.mul_apply, stdRankMat_apply, Matrix.transpose_apply,
              Matrix.zero_apply] at hent
            have hs1 : ∑ l : Fin n, X k l * (if l = j ∧ l.1 < q then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun l _ ↦ by split_ifs with h <;> [omega; simp]
            have hs2 : ∑ l : Fin n, (if k = l ∧ k.1 < q then 1 else 0) * Y j l = Y j k := by
              rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
              · simp [hk]
              · intro l _ hlk; simp [Ne.symm hlk]
            rw [hs1, hs2, zero_add] at hent; exact hent
          have hP_entry : ∀ a b : Fin q, Nmat (castQ a) (castQ b) = X (castQ a) (castQ b) :=
            fun a b ↦ by
              rw [hNmat']; simp only [Matrix.mul_apply, stdRankMat_apply]
              rw [Finset.sum_eq_single_of_mem (castQ b) (Finset.mem_univ _)]
              · simp [castQ, b.2]
              · intro l _ hlb; simp [hlb]
          rw [LinearMap.mem_ker]; ext v; rcases v with ⟨_, w, rfl⟩
          change S.mkQ ((Matrix.of fun a b ↦ Nmat (castQ a) (castQ b)) *ᵥ
            (topRightBlock hqn B *ᵥ w)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          let Y22 : Matrix (Fin (n - q)) (Fin (n - q)) ℂ :=
            Matrix.of fun c d ↦ Y (castR c) (castR d)
          refine ⟨-(Y22ᵀ *ᵥ w), ?_⟩; ext a
          have hblock : ∀ b : Fin (n - q),
              (∑ c : Fin q, X (castQ a) (castQ c) * B (castQ c) (castR b)) +
              (∑ d : Fin (n - q), B (castQ a) (castR d) * Y (castR b) (castR d)) = 0 := fun b ↦ by
            have hent := congrFun (congrFun h1 (castQ a)) (castR b)
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.zero_apply] at hent
            let e : Fin q ⊕ Fin (n - q) ≃ Fin n :=
              finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hqn))
            have he_l : ∀ c : Fin q, e (Sum.inl c) = castQ c := fun c ↦ Fin.ext (by simp [e, castQ])
            have he_r : ∀ d : Fin (n - q), e (Sum.inr d) = castR d := fun d ↦
              Fin.ext (by simp [e, castR])
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hent
            have h1_rhs : ∑ d : Fin (n - q),
                X (castQ a) (e (Sum.inr d)) * B (e (Sum.inr d)) (castR b) = 0 :=
              Finset.sum_eq_zero fun d _ ↦ by
                rw [he_r, hBR _ _ (by simp [castR, q]) (by simp [castR, q]), mul_zero]
            have h2_lhs : ∑ c : Fin q,
                B (castQ a) (e (Sum.inl c)) * Y (castR b) (e (Sum.inl c)) = 0 :=
              Finset.sum_eq_zero fun c _ ↦ by
                rw [he_l, hY_bl _ _ (by simp [castR]) (by simp [castQ, c.2]), mul_zero]
            simp_rw [h1_rhs, add_zero] at hent
            have hent2 : (∑ c : Fin q, X (castQ a) (castQ c) * B (castQ c) (castR b)) +
                (∑ k : Fin n, B (castQ a) k * Y (castR b) k) = 0 := by simpa only [he_l] using hent
            rw [← Equiv.sum_comp e, Fintype.sum_sum_type, h2_lhs, zero_add] at hent2
            simpa only [he_r] using hent2
          have hL : (topRightBlock hqn B *ᵥ -(Y22ᵀ *ᵥ w)) a =
              -∑ b : Fin (n - q),
                (∑ d : Fin (n - q), B (castQ a) (castR d) * Y (castR b) (castR d)) * w b := by
            simp only [Matrix.mulVec, dotProduct, topRightBlock, Y22, Matrix.of_apply,
              Matrix.transpose_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
              Finset.mul_sum, Finset.sum_mul, castQ, castR]
            rw [Finset.sum_comm]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          have hR : ((Matrix.of fun a b ↦ Nmat (castQ a) (castQ b)) *ᵥ
                (topRightBlock hqn B *ᵥ w)) a =
              ∑ b : Fin (n - q),
                (∑ c : Fin q, X (castQ a) (castQ c) * B (castQ c) (castR b)) * w b := by
            simp only [Matrix.mulVec, dotProduct, topRightBlock, Matrix.of_apply, hP_entry,
              Finset.mul_sum, Finset.sum_mul, castQ, castR]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          change (topRightBlock hqn B *ᵥ -(Y22ᵀ *ᵥ w)) a = _
          rw [hL, hR, neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun b _ ↦ by rw [← add_mul, add_comm, hblock b, zero_mul]⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext a b; rfl
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext a b; rfl }
  have htopLeft_inj : Function.Injective topLeft := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨Nmat, xy, hNmat⟩ h0
    apply Subtype.ext
    have hNmat' : Nmat = xy.1.1.1 * stdRankMat n q := by rw [← hNmat, filtrationMap_apply, hM'0]
    have h0mat : ∀ a b : Fin q, Nmat (castQ a) (castQ b) = 0 := fun a b ↦
      congrFun (congrFun (congrArg Subtype.val h0) a) b
    have hstab0 : xy.1.1.1 * stdRankMat n q + stdRankMat n q * xy.1.1.2ᵀ = 0 := by
      simpa [hM'0] using (mem_tupleStabLie_iff.mp xy.1.2) ⟨0, by omega⟩
    change Nmat = 0; rw [hNmat']; ext i j
    simp only [Matrix.mul_apply, stdRankMat_apply, Matrix.zero_apply]
    by_cases hj : j.1 < q
    · have hsum_j : ∑ l : Fin n, xy.1.1.1 i l * (if l = j ∧ l.1 < q then 1 else 0) =
          xy.1.1.1 i j := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp [hj]
        · intro l _ hlj; simp [hlj]
      rw [hsum_j]
      by_cases hi : i.1 < q
      · have h : Nmat i j = 0 := h0mat ⟨i.1, hi⟩ ⟨j.1, hj⟩
        rw [hNmat', Matrix.mul_apply] at h; simp_rw [stdRankMat_apply] at h; rwa [hsum_j] at h
      · have hent := congrFun (congrFun hstab0 i) j
        simp only [Matrix.add_apply, Matrix.mul_apply, stdRankMat_apply, Matrix.transpose_apply,
          Matrix.zero_apply] at hent
        have hs2 : ∑ l : Fin n, (if i = l ∧ i.1 < q then 1 else 0) * xy.1.1.2 j l = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [hi]
        rw [hsum_j, hs2, add_zero] at hent; exact hent
    · exact Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with h
        · exfalso; exact hj (h.1 ▸ h.2)
        · simp
  calc Module.finrank ℂ (LinearMap.range (filtrationMap M' ⟨0, by omega⟩))
      ≤ Module.finrank ℂ (LinearMap.ker (subStabMap S)) :=
        LinearMap.finrank_le_finrank_of_injective htopLeft_inj
    _ = q ^ 2 - Module.finrank ℂ S * (q - Module.finrank ℂ S) := finrank_ker_subStabMap S
    _ = q ^ 2 - (topRightBlock hqn B).rank * (q - (topRightBlock hqn B).rank) := rfl

/-- First-step filtration bound: if `d ≥ 2`, `colProfile M 0 = tupleMaxRank M`,
`rowProfile M 1 ≥ 1`, and `colProfile M 1 ≥ 1`, then
`dim (range (filtrationMap M 0)) ≤ q^2 - (q - 1)`. -/
theorem finrank_range_filtrationMap_zero_le {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ) (hd : 2 ≤ d)
    (hc0 : colProfile M ⟨0, by omega⟩ = tupleMaxRank M)
    (hr1 : 1 ≤ rowProfile M ⟨1, by omega⟩)
    (hc1 : 1 ≤ colProfile M ⟨1, by omega⟩) :
    Module.finrank ℂ (LinearMap.range (filtrationMap M ⟨0, by omega⟩)) ≤
      (tupleMaxRank M) ^ 2 - (tupleMaxRank M - 1) := by
  have hsum := rowProfile_one_add_colProfile_one_le M hd hc0
  have hsub := finrank_range_filtrationMap_zero_le_sub M hd hc0
  set q := tupleMaxRank M
  set r := rowProfile M ⟨1, by omega⟩
  have hle : q - 1 ≤ r * (q - r) := by
    have hrq : r ≤ q - 1 := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hq1, hr1, hrq, show r ≤ q by omega]
    nlinarith
  exact hsub.trans (Nat.sub_le_sub_left hle (q ^ 2))

end ClaimTwo

/-! ### Matrix-tuple and good-basis Lie-algebra stabilizer bounds -/

section MainLieBounds

/-- If a matrix tuple `M` has total column space `⊤` and `tupleMaxRank M < n`, then `2 ≤ d`. -/
theorem two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt {n d : ℕ}
    {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤) (hq : tupleMaxRank M < n) : 2 ≤ d := by
  have hsum : ∑ i : Fin d, colProfile M i = n := by
    rw [sum_colProfile_eq_finrank_iSup, hcol, finrank_top, Module.finrank_fin_fun]
  by_contra hlt
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp at hsum; omega
  · have h1 : ∑ i : Fin 1, colProfile M i = (M ⟨0, by omega⟩).rank := by
      rw [Fin.sum_univ_one]; exact colProfile_zero M (by omega)
    have hrk : (M ⟨0, by omega⟩).rank ≤ tupleMaxRank M :=
      rank_le_tupleMaxRank (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
    omega

private lemma one_le_at_one_of_antitone {d n q : ℕ} {f : Fin d → ℕ}
    (hd : 2 ≤ d) (hq : q < n) (hf_anti : Antitone f)
    (hsum : ∑ i : Fin d, f i = n) (hf0 : f ⟨0, by omega⟩ = q) :
    1 ≤ f ⟨1, by omega⟩ := by
  by_contra hlt
  have hf1 : f ⟨1, by omega⟩ = 0 := by omega
  have honly : ∑ i : Fin d, f i = f ⟨0, by omega⟩ := by
    refine Finset.sum_eq_single_of_mem (⟨0, by omega⟩ : Fin d) (Finset.mem_univ _) fun i _ hi ↦ ?_
    have hge : (⟨1, by omega⟩ : Fin d) ≤ i :=
      Fin.mk_le_mk.mpr (by have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); omega)
    exact Nat.eq_zero_of_le_zero ((hf_anti hge).trans_eq hf1)
  rw [honly, hf0] at hsum; omega

/-- Under non-increasing column profile starting at `tupleMaxRank M < n` with total column space
`⊤`, the second column profile entry satisfies `1 ≤ colProfile M 1`. -/
theorem one_le_colProfile_one_of_antitone {n d : ℕ} {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤) (hq : tupleMaxRank M < n)
    (hcol_anti : Antitone (colProfile M))
    (hc0 : colProfile M ⟨0, Nat.lt_of_lt_of_le (by decide)
      (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩ = tupleMaxRank M) :
    1 ≤ colProfile M ⟨1, Nat.lt_of_lt_of_le (by decide)
      (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩ :=
  one_le_at_one_of_antitone (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq) hq
    hcol_anti (by rw [sum_colProfile_eq_finrank_iSup, hcol, finrank_top, Module.finrank_fin_fun])
    hc0

/-- Under non-increasing row profile starting at `tupleMaxRank M < n` with total row space `⊤`,
the second row profile entry satisfies `1 ≤ rowProfile M 1`. -/
theorem one_le_rowProfile_one_of_antitone {n d : ℕ} {M : Fin d → Matrix (Fin n) (Fin n) ℂ}
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤) (hrow : (⨆ i : Fin d, rowSpace (M i)) = ⊤)
    (hq : tupleMaxRank M < n) (hrow_anti : Antitone (rowProfile M))
    (hr0 : rowProfile M ⟨0, Nat.lt_of_lt_of_le (by decide)
      (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩ = tupleMaxRank M) :
    1 ≤ rowProfile M ⟨1, Nat.lt_of_lt_of_le (by decide)
      (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩ :=
  one_le_at_one_of_antitone (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq) hq
    hrow_anti (by rw [sum_rowProfile_eq_finrank_iSup, hrow, finrank_top, Module.finrank_fin_fun])
    hr0

/-- Matrix-tuple stabilizer Lie-algebra bound: for a matrix tuple `M` spanning all rows and columns
with `q = tupleMaxRank M < n` and `r_0 = c_0 = q`,
`dim (tupleStabLie M) ≤ ∑ i, r_i * c_i - r_1 * (q - r_1)`. -/
theorem finrank_tupleStabLie_le {n d : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hcol : (⨆ i : Fin d, colSpace (M i)) = ⊤)
    (hrow : (⨆ i : Fin d, rowSpace (M i)) = ⊤)
    (hq : tupleMaxRank M < n)
    (h0 : ∀ hd : 0 < d,
      rowProfile M ⟨0, hd⟩ = tupleMaxRank M ∧ colProfile M ⟨0, hd⟩ = tupleMaxRank M) :
    Module.finrank ℂ (tupleStabLie M) ≤
      (∑ i : Fin d, rowProfile M i * colProfile M i) -
        rowProfile M ⟨1, Nat.lt_of_lt_of_le (by decide)
          (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩ *
          (tupleMaxRank M -
            rowProfile M ⟨1, Nat.lt_of_lt_of_le (by decide)
              (two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq)⟩) := by
  have hd2 := two_le_of_iSup_colSpace_eq_top_of_tupleMaxRank_lt hcol hq
  let z : Fin d := ⟨0, by omega⟩
  let o : Fin d := ⟨1, by omega⟩
  have hrc0 := h0 (by omega)
  have hro_le : rowProfile M o ≤ tupleMaxRank M :=
    (Nat.le_add_right _ _).trans (rowProfile_one_add_colProfile_one_le M hd2 hrc0.2)
  rw [finrank_tupleStabLie_eq_sum_range_filtrationMap M hcol hrow,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hsum_rc : ∑ i : Fin d, rowProfile M i * colProfile M i =
      (tupleMaxRank M) ^ 2 + ∑ i ∈ Finset.univ.erase z, rowProfile M i * colProfile M i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hrc0.1, hrc0.2, sq]
  rw [hsum_rc]
  have h0_bound := finrank_range_filtrationMap_zero_le_sub M hd2 hrc0.2
  have hrest_bound :
      ∑ k ∈ Finset.univ.erase z, Module.finrank ℂ (LinearMap.range (filtrationMap M k)) ≤
        ∑ k ∈ Finset.univ.erase z, rowProfile M k * colProfile M k :=
    Finset.sum_le_sum fun k _ ↦ finrank_range_filtrationMap_le M k
  have hsub_le : rowProfile M o * (tupleMaxRank M - rowProfile M o) ≤ (tupleMaxRank M) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hro_le (Nat.sub_le _ _)
  calc Module.finrank ℂ (LinearMap.range (filtrationMap M z)) +
          ∑ k ∈ Finset.univ.erase z, Module.finrank ℂ (LinearMap.range (filtrationMap M k))
      ≤ ((tupleMaxRank M) ^ 2 - rowProfile M o * (tupleMaxRank M - rowProfile M o)) +
          ∑ k ∈ Finset.univ.erase z, rowProfile M k * colProfile M k :=
        Nat.add_le_add h0_bound hrest_bound
    _ = ((tupleMaxRank M) ^ 2 +
          ∑ k ∈ Finset.univ.erase z, rowProfile M k * colProfile M k) -
          rowProfile M o * (tupleMaxRank M - rowProfile M o) :=
        (Nat.sub_add_comm hsub_le).symm

private lemma prefixColSpace_castLE {n d : ℕ} (T : CubeTensor n) (hd : d ≤ n) {k : ℕ}
    (hk : k ≤ d) :
    prefixColSpace (fun i : Fin d ↦ slice 2 T (Fin.castLE hd i)) k =
      prefixColSpace (slice 2 T) k := by
  rw [prefixColSpace_def, prefixColSpace_def]
  exact le_antisymm
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (Fin.castLE hd i) hi le_rfl)
    (iSup₂_le fun j hj ↦ le_iSup₂_of_le ⟨j.1, lt_of_lt_of_le hj hk⟩ hj (by rfl))

private lemma prefixRowSpace_castLE {n d : ℕ} (T : CubeTensor n) (hd : d ≤ n) {k : ℕ}
    (hk : k ≤ d) :
    prefixRowSpace (fun i : Fin d ↦ slice 2 T (Fin.castLE hd i)) k =
      prefixRowSpace (slice 2 T) k := by
  rw [prefixRowSpace_def, prefixRowSpace_def]
  exact le_antisymm
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (Fin.castLE hd i) hi le_rfl)
    (iSup₂_le fun j hj ↦ le_iSup₂_of_le ⟨j.1, lt_of_lt_of_le hj hk⟩ hj (by rfl))

/-- Good-basis tensor stabilizer Lie-algebra bound: for a concise tensor `T : CubeTensor n` in a
good basis with `maxRank 2 T < n` and `d = profileSupportLen T`,
`dim 𝔤_T ≤ n * d + ∑ i, r_i * c_i - (maxRank 2 T - 1)`. -/
theorem finrank_stabLie_le_of_isInGoodBasis {n : ℕ} {T : CubeTensor n}
    (hT : IsConcise T) (hgood : IsInGoodBasis T) (hq : maxRank 2 T < n) :
    Module.finrank ℂ (stabLie T) ≤
      n * profileSupportLen T +
        (∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i) - (maxRank 2 T - 1) := by
  set d := profileSupportLen T
  have hdn : d ≤ n := profileSupportLen_le T
  have hd2 : 2 ≤ d := two_le_profileSupportLen_of_goodBasis hT hgood hq
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  set M : Fin d → Matrix (Fin n) (Fin n) ℂ := fun i ↦ slice 2 T (Fin.castLE hdn i)
  have hcol_prof : ∀ i : Fin d, colProfile M i = tensorColProfile T (Fin.castLE hdn i) := fun i ↦ by
    rw [colProfile_def, tensorColProfile_apply, colProfile_def,
      finrank_eq_of_submodule_eq' (prefixColSpace_castLE T hdn i.2),
      finrank_eq_of_submodule_eq' (prefixColSpace_castLE T hdn (Nat.le_of_lt i.2))]; rfl
  have hrow_prof : ∀ i : Fin d, rowProfile M i = tensorRowProfile T (Fin.castLE hdn i) := fun i ↦ by
    rw [rowProfile_def, tensorRowProfile_apply, rowProfile_def,
      finrank_eq_of_submodule_eq' (prefixRowSpace_castLE T hdn i.2),
      finrank_eq_of_submodule_eq' (prefixRowSpace_castLE T hdn (Nat.le_of_lt i.2))]; rfl
  have hcol_top : (⨆ i : Fin d, colSpace (M i)) = ⊤ := by
    rw [← prefixColSpace_eq_iSup_of_le M le_rfl, prefixColSpace_castLE T hdn le_rfl]
    exact prefixColSpace_profileSupportLen_eq_top hT hgood
  have hrow_top : (⨆ i : Fin d, rowSpace (M i)) = ⊤ := by
    rw [← prefixRowSpace_eq_iSup_of_le M le_rfl, prefixRowSpace_castLE T hdn le_rfl]
    exact prefixRowSpace_profileSupportLen_eq_top hT hgood
  rcases isInGoodBasis_iff.mp hgood with ⟨hc_anti, hr_anti, h0_good⟩
  rcases h0_good hn with ⟨hc0_T, hr0_T⟩
  have hqM : tupleMaxRank M = maxRank 2 T := by
    apply le_antisymm
    · obtain ⟨A, hA, hArk⟩ := exists_mem_span_rank_eq_tupleMaxRank M
      rw [← hArk]
      have hspan_le : Submodule.span ℂ (Set.range M) ≤ sliceSpan 2 T := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact slice_mem_sliceSpan 2 T (Fin.castLE hdn i)
      exact rank_le_maxRank (hspan_le hA)
    · have hM0_rk : (M ⟨0, by omega⟩).rank = maxRank 2 T := by
        rw [← colProfile_zero M (by omega), hcol_prof]; exact hc0_T
      rw [← hM0_rk]; exact rank_le_tupleMaxRank (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
  have hcolM_anti : Antitone (colProfile M) := fun a b hab ↦ by
    rw [hcol_prof, hcol_prof]; exact hc_anti (Fin.mk_le_mk.mpr hab)
  have hrowM_anti : Antitone (rowProfile M) := fun a b hab ↦ by
    rw [hrow_prof, hrow_prof]; exact hr_anti (Fin.mk_le_mk.mpr hab)
  have h0M : ∀ hd0 : 0 < d,
      rowProfile M ⟨0, hd0⟩ = tupleMaxRank M ∧ colProfile M ⟨0, hd0⟩ = tupleMaxRank M := fun _ ↦ by
    rw [hrow_prof, hcol_prof, hqM]; exact ⟨hr0_T, hc0_T⟩
  have hsum_eq : ∑ i : Fin d, rowProfile M i * colProfile M i =
      ∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i := by
    have hfilt : ∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i =
        ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < d),
          tensorRowProfile T i * tensorColProfile T i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · rw [tensorRowProfile_eq_zero_of_ge_profileSupportLen hgood (Nat.le_of_not_lt hi), zero_mul]
    rw [hfilt]
    have himg : Finset.univ.filter (fun j : Fin n ↦ j.1 < d) =
        Finset.univ.image (Fin.castLE hdn) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hdn h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hrow_prof, hcol_prof]
  have hstep1 := finrank_stabLie_le_mul_add_tupleStabLie hT hdn
  have htuple := finrank_tupleStabLie_le M hcol_top hrow_top (hqM.symm ▸ hq) h0M
  have hr1 : 1 ≤ rowProfile M ⟨1, by omega⟩ :=
    one_le_rowProfile_one_of_antitone hcol_top hrow_top (hqM.symm ▸ hq) hrowM_anti
      (h0M (by omega)).1
  have hc1 : 1 ≤ colProfile M ⟨1, by omega⟩ :=
    one_le_colProfile_one_of_antitone hcol_top (hqM.symm ▸ hq) hcolM_anti (h0M (by omega)).2
  have hrc_sum := rowProfile_one_add_colProfile_one_le M hd2 (h0M (by omega)).2
  have hq_sub : maxRank 2 T - 1 ≤
      rowProfile M ⟨1, by omega⟩ * (tupleMaxRank M - rowProfile M ⟨1, by omega⟩) := by
    rw [hqM] at hrc_sum ⊢
    set q := maxRank 2 T; set r := rowProfile M ⟨1, by omega⟩
    have hrq : r ≤ q - 1 := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hq1, hr1, hrq, show r ≤ q by omega]; nlinarith
  have htuple' : Module.finrank ℂ (tupleStabLie M) ≤
      (∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i) - (maxRank 2 T - 1) := by
    rw [hsum_eq] at htuple; exact htuple.trans (Nat.sub_le_sub_left hq_sub _)
  have hle_sum : maxRank 2 T - 1 ≤ ∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i := by
    have h0term := Finset.single_le_sum
      (f := fun i : Fin n ↦ tensorRowProfile T i * tensorColProfile T i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    rw [hr0_T, hc0_T] at h0term
    exact ((Nat.sub_le _ _).trans (Nat.le_mul_self _)).trans h0term
  calc Module.finrank ℂ (stabLie T)
      ≤ n * d + Module.finrank ℂ (tupleStabLie M) := hstep1
    _ ≤ n * d + ((∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i) - (maxRank 2 T - 1)) :=
        Nat.add_le_add_left htuple' (n * d)
    _ = n * d + (∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i) - (maxRank 2 T - 1) :=
        (Nat.add_sub_assoc hle_sum _).symm

end MainLieBounds

end Papers.arxiv_2609_17280
