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

public import PaperLib.LinearAlgebra.Matrix.BoundedRankSubspace
public import Papers.arxiv_2609_17280.SliceDefs
import PaperLib.LinearAlgebra.Matrix.BoundedRankTwo
import Mathlib.Algebra.CharZero.Infinite

/-!
# Tensor max-rank lemmas from bounded-rank matrix subspaces

Mode-permutation and `GL_n(ℂ)^3` invariance of slice spans and conciseness, characterization of the
skew-symmetric 3-tensor slice span, and the two tensor max-rank classification lemmas derived from
bounded-rank matrix subspaces, built on Mathlib, TauCeti, and PaperLib under standard Lean
axioms.

## Main declarations

* `isConcise_iff_finrank_sliceSpan`, `isConcise_permuteTensor`, `isConcise_permuteTensor_iff`,
  `glTranspose`, `sliceSpan_two_tensorAction_leftRight`.
* `permuteTensor_skewTensor`, `areTensorIso_permuteTensor_skewTensor`, `sliceSpan_two_skewTensor`.
* `two_le_maxRank_of_isConcise`, `binding_or_iso_skewTensor_of_maxRank_two`,
  `binding_or_iso_skewTensor_of_maxRank_eq_two`.

## Source correspondence

Formalizes Section 2 (`lem:max-rank-at-least-2` and `lem:max-rank-equals-2`) of
`arXiv:2609.17280v1`.

-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2609_17280

/-! ### Invariance under mode permutations and `GL_n(ℂ)^3` actions -/

section Invariance

variable {n : ℕ}

private lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private lemma slice_permuteTensor_eq_or_transpose (σ : Equiv.Perm (Fin 3)) (m : Fin 3) :
    (∀ (T : CubeTensor n) (a : Fin n),
      slice m (permuteTensor σ T) a = slice (σ.symm m) T a) ∨
    (∀ (T : CubeTensor n) (a : Fin n),
      slice m (permuteTensor σ T) a = (slice (σ.symm m) T a)ᵀ) := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases fin3_eq_cases (σ 0) with h0 | h0 | h0 <;>
  rcases fin3_eq_cases (σ 1) with h1 | h1 | h1 <;>
  rcases fin3_eq_cases (σ 2) with h2 | h2 | h2
  all_goals first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | (have hs0 : σ.symm _ = 0 := (Equiv.symm_apply_eq σ).mpr h0.symm
       have hs1 : σ.symm _ = 1 := (Equiv.symm_apply_eq σ).mpr h1.symm
       have hs2 : σ.symm _ = 2 := (Equiv.symm_apply_eq σ).mpr h2.symm
       rcases fin3_eq_cases m with rfl | rfl | rfl <;>
         first
         | exact Or.inl fun T a ↦ by
             ext i j
             (try rw [hs0]); (try rw [hs1]); (try rw [hs2])
             simp only [slice_zero_apply, slice_one_apply, slice_two_apply,
               tensorCoord_permuteTensor, h0, h1, h2]; rfl
         | exact Or.inr fun T a ↦ by
             ext i j
             (try rw [hs0]); (try rw [hs1]); (try rw [hs2])
             simp only [slice_zero_apply, slice_one_apply, slice_two_apply,
               Matrix.transpose_apply, tensorCoord_permuteTensor, h0, h1, h2]; rfl)

private def transposeLinearEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' := Matrix.transpose_smul
  invFun := Matrix.transpose
  left_inv := Matrix.transpose_transpose
  right_inv := Matrix.transpose_transpose

private lemma sliceSpan_permuteTensor_eq_or_map_transpose (σ : Equiv.Perm (Fin 3)) (m : Fin 3)
    (T : CubeTensor n) :
    sliceSpan m (permuteTensor σ T) = sliceSpan (σ.symm m) T ∨
      sliceSpan m (permuteTensor σ T) =
        (sliceSpan (σ.symm m) T).map (transposeLinearEquiv n).toLinearMap := by
  rcases slice_permuteTensor_eq_or_transpose (n := n) σ m with heq | htr
  · left; rw [sliceSpan_def, sliceSpan_def, funext (heq T)]
  · right
    rw [sliceSpan_def, sliceSpan_def, Submodule.map_span]
    congr 1; ext M
    simp only [Set.mem_range, Set.mem_image, transposeLinearEquiv, LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨slice (σ.symm m) T a, ⟨a, rfl⟩, ha ▸ (htr T a).symm⟩,
      fun ⟨_, ⟨a, rfl⟩, hM⟩ ↦ ⟨a, hM ▸ htr T a⟩⟩

private lemma finrank_sliceSpan_permuteTensor (σ : Equiv.Perm (Fin 3)) (m : Fin 3)
    (T : CubeTensor n) :
    Module.finrank ℂ (sliceSpan m (permuteTensor σ T)) =
      Module.finrank ℂ (sliceSpan (σ.symm m) T) := by
  rcases sliceSpan_permuteTensor_eq_or_map_transpose σ m T with h | h
  · rw [h]
  · rw [h, ← LinearEquiv.finrank_eq
      ((transposeLinearEquiv n).submoduleMap (sliceSpan (σ.symm m) T))]

private lemma maxRank_permuteTensor_aux (σ : Equiv.Perm (Fin 3)) (m : Fin 3) (T : CubeTensor n) :
    maxRank m (permuteTensor σ T) = maxRank (σ.symm m) T := by
  rcases sliceSpan_permuteTensor_eq_or_map_transpose σ m T with h | h
  · rw [maxRank_def, maxRank_def, h]
  · rw [maxRank_def, maxRank_def, h]
    congr 1; ext r
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, transposeLinearEquiv,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hr⟩ ↦ ⟨A, hA, by simpa [Matrix.rank_transpose] using hr⟩,
      fun ⟨A, hA, hr⟩ ↦ ⟨Aᵀ, ⟨A, hA, rfl⟩, by simpa [Matrix.rank_transpose] using hr⟩⟩

private lemma finrank_sliceSpan_eq_rank_concat (m : Fin 3) (T : CubeTensor n)
    (A : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hA : ∀ (p : Fin n × Fin n) (k : Fin n), A p k = slice m T k p.2 p.1) :
    Module.finrank ℂ (sliceSpan m T) = A.rank := by
  let eMat : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun M p ↦ M p.2 p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ Matrix.of fun i j ↦ v (j, i), left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrange : LinearMap.range A.mulVecLin = (sliceSpan m T).map eMat.toLinearMap := by
    rw [sliceSpan_def, Submodule.map_span]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : A.mulVecLin c = ∑ k : Fin n, c k • eMat (slice m T k) := by
        ext p
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hA, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, eMat]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨slice m T k, ⟨k, rfl⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨Pi.single k (1 : ℂ), ?_⟩; ext p
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hA, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eMat, LinearMap.coe_mk]
      rfl
  rw [Matrix.rank, hrange, ← LinearEquiv.finrank_eq (eMat.submoduleMap (sliceSpan m T))]

/-- Conciseness is equivalent to all three directional slice spans having dimension `n`. -/
theorem isConcise_iff_finrank_sliceSpan (T : CubeTensor n) :
    IsConcise T ↔ ∀ m : Fin 3, Module.finrank ℂ (sliceSpan m T) = n := by
  have h0 : Module.finrank ℂ (sliceSpan 0 T) = (horizConcat (slice 2 T)).rank := by
    rw [← Matrix.rank_transpose (horizConcat (slice 2 T))]
    exact finrank_sliceSpan_eq_rank_concat 0 T (horizConcat (slice 2 T))ᵀ fun ⟨k, j⟩ i ↦ by simp
  have h1 : Module.finrank ℂ (sliceSpan 1 T) = (vertConcat (slice 2 T)).rank :=
    finrank_sliceSpan_eq_rank_concat 1 T (vertConcat (slice 2 T)) fun ⟨k, i⟩ j ↦ by simp
  rw [isConcise_iff, ← h0, ← h1]
  exact ⟨fun ⟨a0, a1, a2⟩ m ↦ by fin_cases m <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- Mode permutations preserve conciseness. -/
theorem isConcise_permuteTensor (σ : Equiv.Perm (Fin 3)) {T : CubeTensor n} (hT : IsConcise T) :
    IsConcise (permuteTensor σ T) := by
  rw [isConcise_iff_finrank_sliceSpan] at hT ⊢
  intro m; rw [finrank_sliceSpan_permuteTensor]; exact hT (σ.symm m)

/-- Mode permutations preserve conciseness as an equivalence. -/
theorem isConcise_permuteTensor_iff (σ : Equiv.Perm (Fin 3)) (T : CubeTensor n) :
    IsConcise (permuteTensor σ T) ↔ IsConcise T :=
  ⟨fun h ↦ by
    have h' := isConcise_permuteTensor σ⁻¹ h
    rwa [← permuteTensor_mul, inv_mul_cancel, permuteTensor_one] at h',
   isConcise_permuteTensor σ⟩

/-- Transpose of an invertible matrix `Q ∈ GL_n(ℂ)` as an element of `GL_n(ℂ)`. -/
def glTranspose (Q : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ
  inv := ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

@[simp, grind =] theorem coe_glTranspose (Q : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ((glTranspose Q : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ := by rfl

@[simp, grind =] theorem glTranspose_glTranspose (Q : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    glTranspose (glTranspose Q) = Q := by ext i j; rfl

private lemma sliceSpan_two_tensorAction_le (g : TensorGroup n) (T : CubeTensor n) :
    sliceSpan 2 (tensorAction g T) ≤
      (sliceSpan 2 T).map
        (Matrix.leftRightActionLinearEquiv (g 0) (glTranspose (g 1))).toLinearMap := by
  rw [sliceSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; rw [slice_two_tensorAction]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
    ⟨slice 2 T c, slice_mem_sliceSpan 2 T c, by simp [Matrix.leftRightActionLinearEquiv_apply]⟩

private lemma sliceSpan_two_tensorAction (g : TensorGroup n) (T : CubeTensor n) :
    sliceSpan 2 (tensorAction g T) =
      (sliceSpan 2 T).map
        (Matrix.leftRightActionLinearEquiv (g 0) (glTranspose (g 1))).toLinearMap := by
  apply le_antisymm (sliceSpan_two_tensorAction_le g T)
  have hinv := sliceSpan_two_tensorAction_le g⁻¹ (tensorAction g T)
  rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one, LinearEquiv.refl_apply] at hinv
  refine (Submodule.map_mono (f :=
    (Matrix.leftRightActionLinearEquiv (g 0) (glTranspose (g 1))).toLinearMap) hinv).trans ?_
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  have hcomp :
      Matrix.leftRightActionLinearEquiv (g 0) (glTranspose (g 1))
        (Matrix.leftRightActionLinearEquiv (g⁻¹ 0) (glTranspose (g⁻¹ 1)) M) = M := by
    simp only [Matrix.leftRightActionLinearEquiv_apply, coe_glTranspose, Pi.inv_apply,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ _ (M * _), Units.mul_inv, Matrix.one_mul, ← Matrix.transpose_mul,
      Units.mul_inv, Matrix.transpose_one, Matrix.mul_one]
  simpa only [LinearEquiv.coe_coe, hcomp, SetLike.mem_coe] using hM

/-- Left-right matrix action `(P, Q) ↦ P M Q` on `sliceSpan 2 T` is realized by `![P, Qᵀ, 1]`. -/
theorem sliceSpan_two_tensorAction_leftRight (P Q : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (T : CubeTensor n) :
    sliceSpan 2 (tensorAction ![P, glTranspose Q, 1] T) =
      (sliceSpan 2 T).map (Matrix.leftRightActionLinearEquiv P Q).toLinearMap := by
  simpa using sliceSpan_two_tensorAction ![P, glTranspose Q, 1] T

private lemma areSubspaceEquiv_sliceSpan_two_tensorAction (g : TensorGroup n) (T : CubeTensor n) :
    Matrix.AreSubspaceEquiv (sliceSpan 2 T) (sliceSpan 2 (tensorAction g T)) :=
  Matrix.areSubspaceEquiv_iff.mpr ⟨g 0, glTranspose (g 1), sliceSpan_two_tensorAction g T⟩

private lemma isConcise_tensorAction_aux (g : TensorGroup n) {T : CubeTensor n} (hT : IsConcise T) :
    IsConcise (tensorAction g T) := by
  rw [isConcise_iff_finrank_sliceSpan] at hT ⊢
  intro m
  let σ : Equiv.Perm (Fin 3) := Equiv.swap m 2
  have hσ2 : σ.symm 2 = m := by simp [σ]
  have h1 := finrank_sliceSpan_permuteTensor σ 2 (tensorAction g T)
  have h2 := finrank_sliceSpan_permuteTensor σ 2 T
  rw [hσ2] at h1 h2
  rw [← h1, permuteTensor_tensorAction,
    (areSubspaceEquiv_sliceSpan_two_tensorAction _ _).finrank_eq, h2]
  exact hT m

private lemma maxRank_tensorAction_aux (g : TensorGroup n) (m : Fin 3) (T : CubeTensor n) :
    maxRank m (tensorAction g T) = maxRank m T := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap m 2
  have hσ2 : σ.symm 2 = m := by simp [σ]
  have h1 := maxRank_permuteTensor_aux σ 2 (tensorAction g T)
  have h2 := maxRank_permuteTensor_aux σ 2 T
  rw [hσ2] at h1 h2; rw [← h1, permuteTensor_tensorAction, ← h2]
  have hEq := areSubspaceEquiv_sliceSpan_two_tensorAction (fun r ↦ g (σ.symm r)) (permuteTensor σ T)
  apply le_antisymm
  · obtain ⟨A, hA, hAr⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 _
    rw [← hAr]; exact hEq.forall_rank_le (fun _ hM ↦ rank_le_maxRank hM) A hA
  · obtain ⟨A, hA, hAr⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 _
    rw [← hAr]; exact hEq.symm.forall_rank_le (fun _ hM ↦ rank_le_maxRank hM) A hA

end Invariance

/-! ### Compression rank bounds and Lemma `lem:max-rank-at-least-2` -/

section MaxRankAtLeastTwo

private lemma rank_le_of_rows_zero {ι : Type*} [Fintype ι] {n a : ℕ}
    (M : Matrix (Fin n) ι ℂ) (hM : ∀ (i : Fin n) (p : ι), a ≤ i.1 → M i p = 0) :
    M.rank ≤ a := by
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < a
  have hcard : s.card ≤ a := by
    have hsub : s.map Fin.valEmbedding ⊆ Finset.range a := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc s.card = (s.map Fin.valEmbedding).card := (Finset.card_map _).symm
      _ ≤ (Finset.range a).card := Finset.card_le_card hsub
      _ = a := Finset.card_range a
  let t : Finset (Fin n → ℂ) := s.image fun i : Fin n ↦ Pi.single i (1 : ℂ)
  have hle : LinearMap.range M.mulVecLin ≤ Submodule.span ℂ (t : Set (Fin n → ℂ)) := by
    rintro _ ⟨v, rfl⟩
    have hv : M.mulVecLin v = ∑ i ∈ s, (M.mulVecLin v i) • Pi.single i (1 : ℂ) := by
      ext i; rw [Finset.sum_apply]
      by_cases hi : i.1 < a
      · rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
      · rw [Finset.sum_eq_zero]
        · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun p _ ↦ by rw [hM i p (by omega), zero_mul]
        · intro j hj; simp [show i ≠ j from fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2)]
    rw [hv]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  calc M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (Submodule.span ℂ (t : Set (Fin n → ℂ))) := Submodule.finrank_mono hle
    _ ≤ t.card := by
        simpa using finrank_span_le_card (R := ℂ) (s := (t : Set (Fin n → ℂ)))
    _ ≤ s.card := Finset.card_image_le
    _ ≤ a := hcard

private lemma rank_horizConcat_le_of_sliceSpan_le_compression {n a : ℕ} {T : CubeTensor n}
    (hW : sliceSpan 2 T ≤ Matrix.compressionSubspace ℂ n a 0) :
    (horizConcat (slice 2 T)).rank ≤ a :=
  rank_le_of_rows_zero _ fun i ⟨k, j⟩ hi ↦ by
    rw [horizConcat_apply]
    exact Matrix.mem_compressionSubspace_iff.mp (hW (slice_mem_sliceSpan 2 T k)) i j hi
      (Nat.zero_le _)

private lemma rank_vertConcat_le_of_sliceSpan_le_compression {n b : ℕ} {T : CubeTensor n}
    (hW : sliceSpan 2 T ≤ Matrix.compressionSubspace ℂ n 0 b) :
    (vertConcat (slice 2 T)).rank ≤ b := by
  rw [← Matrix.rank_transpose]
  exact rank_le_of_rows_zero _ fun j ⟨k, i⟩ hj ↦ by
    rw [Matrix.transpose_apply, vertConcat_apply]
    exact Matrix.mem_compressionSubspace_iff.mp (hW (slice_mem_sliceSpan 2 T k)) i j
      (Nat.zero_le _) hj

private lemma two_le_maxRank_two_of_isConcise {n : ℕ} (hn : 2 ≤ n) {T : CubeTensor n}
    (hT : IsConcise T) : 2 ≤ maxRank 2 T := by
  by_contra hlt
  have hle1 : ∀ M ∈ sliceSpan 2 T, M.rank ≤ 1 := fun M hM ↦ (rank_le_maxRank hM).trans (by omega)
  obtain ⟨W, hEq, hW⟩ :=
    Matrix.exists_areSubspaceEquiv_le_compressionSubspace_of_rank_le_one (sliceSpan 2 T) hle1
  obtain ⟨P, Q, hW_eq⟩ := Matrix.areSubspaceEquiv_iff.mp hEq
  let T' : CubeTensor n := tensorAction ![P, glTranspose Q, 1] T
  have hslice : sliceSpan 2 T' = W := by rw [sliceSpan_two_tensorAction_leftRight, hW_eq]
  have hT' : IsConcise T' := isConcise_tensorAction_aux _ hT
  rcases hW with h10 | h01
  · have := rank_horizConcat_le_of_sliceSpan_le_compression (hslice.trans_le h10)
    have := (isConcise_iff.mp hT').1; omega
  · have := rank_vertConcat_le_of_sliceSpan_le_compression (hslice.trans_le h01)
    have := (isConcise_iff.mp hT').2.1; omega

/-- Every concise cubic tensor of size `n ≥ 2` has max-rank at least `2` in all three directions. -/
theorem two_le_maxRank_of_isConcise {n : ℕ} (hn : 2 ≤ n) {T : CubeTensor n} (hT : IsConcise T) :
    2 ≤ maxRank 0 T ∧ 2 ≤ maxRank 1 T ∧ 2 ≤ maxRank 2 T := by
  refine ⟨?_, ?_, two_le_maxRank_two_of_isConcise hn hT⟩
  · have h := two_le_maxRank_two_of_isConcise hn (isConcise_permuteTensor (Equiv.swap 0 2) hT)
    rwa [maxRank_permuteTensor_aux, Equiv.symm_swap, Equiv.swap_apply_right] at h
  · have h := two_le_maxRank_two_of_isConcise hn (isConcise_permuteTensor (Equiv.swap 1 2) hT)
    rwa [maxRank_permuteTensor_aux, Equiv.symm_swap, Equiv.swap_apply_right] at h

end MaxRankAtLeastTwo

/-! ### Skew-symmetric 3-tensor properties -/

section SkewTensor

/-- Mode permutation acts on `skewTensor` by multiplication by the sign of the permutation. -/
theorem permuteTensor_skewTensor (σ : Equiv.Perm (Fin 3)) :
    permuteTensor σ skewTensor = ((Equiv.Perm.sign σ : ℤ) : ℂ) • skewTensor := by
  apply tensorCoord_ext; intro i j k
  rw [tensorCoord_permuteTensor, tensorCoord_smul, tensorCoord_skewTensor, tensorCoord_skewTensor,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun π ↦ ?_
  have hiff : (π 0 = ![i, j, k] (σ 0) ∧ π 1 = ![i, j, k] (σ 1) ∧ π 2 = ![i, j, k] (σ 2)) ↔
      ((π * σ⁻¹) 0 = i ∧ (π * σ⁻¹) 1 = j ∧ (π * σ⁻¹) 2 = k) := by
    have hall : (∀ r : Fin 3, π r = ![i, j, k] (σ r)) ↔
        (∀ m : Fin 3, (π * σ⁻¹) m = ![i, j, k] m) :=
      ⟨fun h m ↦ by simpa [Equiv.Perm.mul_apply] using h (σ⁻¹ m),
       fun h r ↦ by simpa [Equiv.Perm.mul_apply] using h (σ r)⟩
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ let hm := hall.mp fun r ↦ by fin_cases r <;> assumption
        ⟨hm 0, hm 1, hm 2⟩,
      fun ⟨h0, h1, h2⟩ ↦ let hr := hall.mpr fun m ↦ by fin_cases m <;> assumption
        ⟨hr 0, hr 1, hr 2⟩⟩
  have hsign : ((Equiv.Perm.sign π : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign (π * σ⁻¹) : ℤ) : ℂ) := by
    have hmul : Equiv.Perm.sign σ * Equiv.Perm.sign (π * σ⁻¹) = Equiv.Perm.sign π := by
      rw [mul_comm, ← map_mul, inv_mul_cancel_right]
    rw [← hmul, Units.val_mul, Int.cast_mul]
  rw [hsign]; simp only [hiff, mul_ite, mul_zero]; rfl

/-- Every mode permutation of `skewTensor` is `GL_3(ℂ)^3`-isomorphic to `skewTensor`. -/
theorem areTensorIso_permuteTensor_skewTensor (σ : Equiv.Perm (Fin 3)) :
    AreTensorIso (permuteTensor σ skewTensor) skewTensor := by
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs2 : s * s = 1 := by
    have hz : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hc : (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) : ℤ) : ℂ) = (1 : ℂ) := by
      rw [hz, Int.cast_one]
    simpa only [s, Int.cast_mul] using hc
  let D : Matrix.GeneralLinearGroup (Fin 3) ℂ :=
    ⟨s • 1, s • 1, by simp [Algebra.mul_smul_comm, smul_smul, hs2],
      by simp [Algebra.mul_smul_comm, smul_smul, hs2]⟩
  rw [areTensorIso_iff]; refine ⟨![D, 1, 1], ?_⟩
  rw [permuteTensor_skewTensor]
  apply tensorCoord_ext; intro i j k
  rw [tensorCoord_tensorAction, tensorCoord_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Units.val_one, Matrix.one_apply, D, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · simp [s]
      · intro c _ hck; simp [Ne.symm hck]
    · intro b _ hbj; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hbj]
  · intro a _ hai
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hai]

private lemma tensorCoord_skewTensor_perm (π : Equiv.Perm (Fin 3)) :
    tensorCoord skewTensor (π 0) (π 1) (π 2) = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
  have h1 : tensorCoord skewTensor 0 1 2 = 1 := by
    rw [tensorCoord_skewTensor, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · simp
    · intro τ _ hτ
      have hnot : ¬ (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) := fun ⟨h0, h1, h2⟩ ↦
        hτ (Equiv.ext fun m ↦ by fin_cases m <;> assumption)
      simp [hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 := congrArg (fun T ↦ tensorCoord T 0 1 2) (permuteTensor_skewTensor π)
  rw [tensorCoord_permuteTensor, tensorCoord_smul, h1, mul_one] at h2
  have hvec (m : Fin 3) : (![(0 : Fin 3), 1, 2] : Fin 3 → Fin 3) m = m := by fin_cases m <;> rfl
  simpa only [hvec] using h2

private lemma tensorCoord_skewTensor_eq_zero_of_eq {i j k : Fin 3}
    (h : i = j ∨ i = k ∨ j = k) : tensorCoord skewTensor i j k = 0 := by
  rw [tensorCoord_skewTensor]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  have hnot : ¬ (π 0 = i ∧ π 1 = j ∧ π 2 = k) := by
    rintro ⟨h0, h1, h2⟩
    rcases h with rfl | rfl | rfl
    · exact (by decide : (0 : Fin 3) ≠ 1) (π.injective (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 2) (π.injective (h0.trans h2.symm))
    · exact (by decide : (1 : Fin 3) ≠ 2) (π.injective (h1.trans h2.symm))
  simp [hnot]

/-- The direction-2 slice span of `skewTensor` equals `Matrix.skewThreeSubspace ℂ 3`. -/
theorem sliceSpan_two_skewTensor :
    sliceSpan 2 skewTensor = Matrix.skewThreeSubspace ℂ 3 := by
  have hswap (i j k : Fin 3) : tensorCoord skewTensor j i k = -tensorCoord skewTensor i j k := by
    have hsw := congrArg (fun T ↦ tensorCoord T i j k)
      (permuteTensor_skewTensor (Equiv.swap 0 1))
    rw [tensorCoord_permuteTensor, tensorCoord_smul] at hsw
    have hsign : ((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℂ) = -1 := by
      rw [Equiv.Perm.sign_swap (by decide)]; norm_num
    simpa [hsign, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide] using hsw
  have hmem (k : Fin 3) : slice 2 skewTensor k ∈ Matrix.skewThreeSubspace ℂ 3 := by
    rw [Matrix.mem_skewThreeSubspace_iff]
    exact ⟨fun i ↦ by rw [slice_two_apply]; exact tensorCoord_skewTensor_eq_zero_of_eq (Or.inl rfl),
      fun i j ↦ by simp only [slice_two_apply]; exact hswap i j k, fun _ _ _ ↦ by omega⟩
  apply le_antisymm
  · rw [sliceSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem k
  · intro M hM
    rcases Matrix.mem_skewThreeSubspace_iff.mp hM with ⟨hdiag, hskew, _⟩
    have hperm (π : Equiv.Perm (Fin 3)) (a b c : Fin 3) (h0 : π 0 = a) (h1 : π 1 = b)
        (h2 : π 2 = c) : tensorCoord skewTensor a b c = ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      rw [← h0, ← h1, ← h2, tensorCoord_skewTensor_perm]
    have h012 : tensorCoord skewTensor 0 1 2 = 1 := by
      rw [hperm 1 0 1 2 rfl rfl rfl]; simp
    have h021 : tensorCoord skewTensor 0 2 1 = -1 := by
      rw [hperm (Equiv.swap 1 2) 0 2 1 (by decide) (by decide) (by decide),
        Equiv.Perm.sign_swap (by decide)]; norm_num
    have h120 : tensorCoord skewTensor 1 2 0 = 1 := by
      rw [hperm (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 0 (by decide) (by decide) (by decide),
        map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; norm_num
    have heq : M = M 1 2 • slice 2 skewTensor 0 + (-M 0 2) • slice 2 skewTensor 1 +
        M 0 1 • slice 2 skewTensor 2 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, slice_two_apply]
      fin_cases i <;> fin_cases j <;>
        simp [hdiag, hskew 0 1, hskew 0 2, hskew 1 2, hswap 0 1 2, hswap 0 2 1, hswap 1 2 0,
          h012, h021, h120, tensorCoord_skewTensor_eq_zero_of_eq]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (slice_mem_sliceSpan 2 skewTensor 0))
        (Submodule.smul_mem _ _ (slice_mem_sliceSpan 2 skewTensor 1)))
      (Submodule.smul_mem _ _ (slice_mem_sliceSpan 2 skewTensor 2))

private lemma areTensorIso_of_sliceSpan_two_eq {n : ℕ} {S T : CubeTensor n}
    (hS : Module.finrank ℂ (sliceSpan 2 S) = n) (hEq : sliceSpan 2 T = sliceSpan 2 S) :
    AreTensorIso T S := by
  let Φ (R : CubeTensor n) : (Fin n → ℂ) →ₗ[ℂ] sliceSpan 2 R :=
    { toFun := fun v ↦ ⟨∑ k : Fin n, v k • slice 2 R k,
        Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (slice_mem_sliceSpan 2 R k)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  have hΦ_bij (R : CubeTensor n) (hR : Module.finrank ℂ (sliceSpan 2 R) = n) :
      Function.Bijective (Φ R) := by
    have hspan_surj : ∀ M ∈ Submodule.span ℂ (Set.range (slice 2 R)),
        ∃ v : Fin n → ℂ, (Φ R v : Matrix (Fin n) (Fin n) ℂ) = M := by
      intro M hM
      induction hM using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        refine ⟨Pi.single k (1 : ℂ), ?_⟩
        change ∑ c : Fin n, (Pi.single k (1 : ℂ) : Fin n → ℂ) c • slice 2 R c = slice 2 R k
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp
        · intro c _ hck; simp [hck]
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨u, hu⟩; rcases ihy with ⟨v, hv⟩
        exact ⟨u + v, by rw [map_add]; exact congrArg₂ (· + ·) hu hv⟩
      | smul a x _ ihx =>
        rcases ihx with ⟨u, hu⟩
        exact ⟨a • u, by rw [map_smul]; exact congrArg (a • ·) hu⟩
    have hsurj : Function.Surjective (Φ R) := fun ⟨M, hM⟩ ↦ by
      rcases hspan_surj M (by rwa [← sliceSpan_def]) with ⟨v, hv⟩
      exact ⟨v, Subtype.ext hv⟩
    have hfin : Module.finrank ℂ (Fin n → ℂ) = Module.finrank ℂ (sliceSpan 2 R) := by
      rw [Module.finrank_fin_fun, hR]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩
  let eS := LinearEquiv.ofBijective (Φ S) (hΦ_bij S hS)
  let eT := LinearEquiv.ofBijective (Φ T) (hΦ_bij T (by rw [hEq, hS]))
  let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := eT.trans ((LinearEquiv.ofEq _ _ hEq).trans eS.symm)
  let toMat (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ f (Pi.single j (1 : ℂ)) i
  have htoMat (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ) : toMat f *ᵥ v = f v := by
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply, Finset.sum_apply]
    conv_rhs => rw [hv, map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, toMat, Matrix.of_apply, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hAB : toMat L.toLinearMap * toMat L.symm.toLinearMap = 1 :=
    Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, htoMat, htoMat, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, Matrix.one_mulVec]
  have hBA : toMat L.symm.toLinearMap * toMat L.toLinearMap = 1 :=
    Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, htoMat, htoMat, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Matrix.one_mulVec]
  let C : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    glTranspose ⟨toMat L.toLinearMap, toMat L.symm.toLinearMap, hAB, hBA⟩
  rw [areTensorIso_iff]; refine ⟨![1, 1, C], tensorCoord_ext fun i j k ↦ ?_⟩
  rw [← slice_two_apply, ← slice_two_apply]
  have hslice : slice 2 (tensorAction ![1, 1, C] S) k = slice 2 T k := by
    rw [slice_two_tensorAction]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Units.val_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      C, coe_glTranspose, Matrix.transpose_apply, toMat, Matrix.of_apply, LinearEquiv.coe_coe]
    have heS : (eS (L (Pi.single k (1 : ℂ))) : Matrix (Fin n) (Fin n) ℂ) =
        ∑ c : Fin n, L (Pi.single k (1 : ℂ)) c • slice 2 S c := rfl
    rw [← heS]
    have hLval : (eS (L (Pi.single k (1 : ℂ))) : Matrix (Fin n) (Fin n) ℂ) =
        (eT (Pi.single k (1 : ℂ)) : Matrix (Fin n) (Fin n) ℂ) := by
      simp only [L, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; rfl
    rw [hLval]
    change ∑ c : Fin n, (Pi.single k (1 : ℂ) : Fin n → ℂ) c • slice 2 T c = slice 2 T k
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp
    · intro c _ hck; simp [hck]
  rw [hslice]

end SkewTensor

/-! ### Compression `(1, 1)` and Lemma `lem:max-rank-equals-2` -/

section MaxRankEqualsTwo

private lemma maxRank_one_eq_of_sliceSpan_le_comp11 {n : ℕ} (hn : 1 ≤ n) {T : CubeTensor n}
    (hT : IsConcise T) (hW : sliceSpan 2 T ≤ Matrix.compressionSubspace ℂ n 1 1) :
    maxRank 1 T = n := by
  let z : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℂ := Pi.single z (1 : ℂ)
  let L : Submodule ℂ (Fin n → ℂ) := ℂ ∙ e₀
  let N (j : Fin n) : Matrix (Fin n) (Fin n) ℂ := slice 1 T j
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h z; simp [e₀] at this
  have hNj_le (j : Fin n) (hj : j ≠ z) : LinearMap.range (N j).mulVecLin ≤ L := by
    rintro _ ⟨v, rfl⟩
    have hzero (i : Fin n) (hi : i ≠ z) : ((N j).mulVecLin v) i = 0 := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hki : slice 2 T k i j = 0 :=
        Matrix.mem_compressionSubspace_iff.mp (hW (slice_mem_sliceSpan 2 T k)) i j
          (Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0))
          (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0))
      rw [show N j i k = slice 2 T k i j by simp [N], hki, zero_mul]
    have hvec : (N j).mulVecLin v = ((N j).mulVecLin v z) • e₀ := by
      ext i; by_cases hi : i = z
      · subst hi; simp [e₀]
      · simp [e₀, hi, hzero i hi]
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)
  have hsup : LinearMap.range (N z).mulVecLin ⊔ L = ⊤ := by
    have htop : LinearMap.range (horizConcat (slice 2 T)).mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact (isConcise_iff.mp hT).1)
    rw [eq_top_iff, ← htop]
    rintro _ ⟨u, rfl⟩
    have hsum : (horizConcat (slice 2 T)).mulVecLin u =
        ∑ j : Fin n, (N j).mulVecLin (fun k ↦ u (k, j)) := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, horizConcat_apply,
        Finset.sum_apply, N, slice_one_apply, slice_two_apply]
      rw [Fintype.sum_prod_type_right]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j = z
    · subst hj; exact Submodule.mem_sup_left ⟨fun k ↦ u (k, z), rfl⟩
    · exact Submodule.mem_sup_right (hNj_le j hj ⟨fun k ↦ u (k, j), rfl⟩)
  by_cases he₀ : e₀ ∈ LinearMap.range (N z).mulVecLin
  · have htop : LinearMap.range (N z).mulVecLin = ⊤ := by
      rw [← hsup, sup_eq_left.mpr (Submodule.span_singleton_le_iff_mem _ _ |>.mpr he₀)]
    have hrank : (N z).rank = n := by
      rw [Matrix.rank, htop, finrank_top, Module.finrank_fin_fun]
    have hle := rank_le_maxRank (slice_mem_sliceSpan 1 T z)
    have hge := maxRank_le 1 T; change (N z).rank ≤ maxRank 1 T at hle; omega
  · have hinf : LinearMap.range (N z).mulVecLin ⊓ L = ⊥ := by
      rw [eq_bot_iff]; rintro w ⟨hwR, hwL⟩
      rcases Submodule.mem_span_singleton.mp hwL with ⟨a, rfl⟩
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        have := Submodule.smul_mem _ a⁻¹ hwR
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
        exact he₀ this
    have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (N z).mulVecLin) L
    rw [hsup, hinf, finrank_top, finrank_bot, Module.finrank_fin_fun, add_zero,
      finrank_span_singleton he₀_ne] at hfin_sup
    have hnull := LinearMap.finrank_range_add_finrank_ker (N z).mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have hker_dim : Module.finrank ℂ (LinearMap.ker (N z).mulVecLin) = 1 := by omega
    have hker_ne : LinearMap.ker (N z).mulVecLin ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_dim; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hker_eq : LinearMap.ker (N z).mulVecLin = ℂ ∙ c :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hc_mem)
        (by rw [finrank_span_singleton hc_ne, hker_dim])).symm
    let Φ : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun v ↦ ∑ k : Fin n, v k • slice 2 T k
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
    have hΦ_range : LinearMap.range Φ = sliceSpan 2 T := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        change ∑ k : Fin n, v k • slice 2 T k ∈ sliceSpan 2 T
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (slice_mem_sliceSpan 2 T k)
      · rw [sliceSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩
        refine ⟨Pi.single k (1 : ℂ), ?_⟩
        change ∑ r : Fin n, (Pi.single k (1 : ℂ) : Fin n → ℂ) r • slice 2 T r = slice 2 T k
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        · simp
        · intro r _ hrk; simp [hrk]
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot]
      have hΦ_null := LinearMap.finrank_range_add_finrank_ker Φ
      rw [hΦ_range, (isConcise_iff.mp hT).2.2, Module.finrank_fin_fun] at hΦ_null
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hM_ne : Φ c ≠ 0 := fun h0 ↦ hc_ne (hΦ_inj (h0.trans (map_zero Φ).symm))
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, Φ c i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hM_ne (Matrix.ext hall)
    have hEntry : Φ c i j = ((N j).mulVecLin c) i := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, N, slice_one_apply,
        slice_two_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hNjc_ne : (N j).mulVecLin c ≠ 0 := fun h0 ↦ hij (by rw [hEntry, h0]; rfl)
    have hj_ne : j ≠ z := fun hjz ↦ hNjc_ne (hjz ▸ LinearMap.mem_ker.mp hc_mem)
    have hker_sum : LinearMap.ker (N z + N j).mulVecLin = ⊥ := by
      rw [eq_bot_iff]; intro u hu
      have hadd : (N z).mulVecLin u + (N j).mulVecLin u = 0 := by
        simpa [Matrix.add_mulVec] using LinearMap.mem_ker.mp hu
      have hneg : (N z).mulVecLin u = -((N j).mulVecLin u) := eq_neg_of_add_eq_zero_left hadd
      have hin : (N z).mulVecLin u ∈ LinearMap.range (N z).mulVecLin ⊓ L :=
        ⟨⟨u, rfl⟩, hneg ▸ Submodule.neg_mem _ (hNj_le j hj_ne ⟨u, rfl⟩)⟩
      rw [hinf, Submodule.mem_bot] at hin
      have hNju : (N j).mulVecLin u = 0 := by rw [hin, zero_add] at hadd; exact hadd
      have hu_ker : u ∈ LinearMap.ker (N z).mulVecLin := LinearMap.mem_ker.mpr hin
      rw [hker_eq] at hu_ker
      rcases Submodule.mem_span_singleton.mp hu_ker with ⟨a, rfl⟩
      rw [map_smul, smul_eq_zero] at hNju
      rcases hNju with rfl | hc0
      · simp
      · exact (hNjc_ne hc0).elim
    have hrank : (N z + N j).rank = n := by
      have hnull' := LinearMap.finrank_range_add_finrank_ker (N z + N j).mulVecLin
      rw [hker_sum, finrank_bot, add_zero, Module.finrank_fin_fun] at hnull'
      exact hnull'
    have hmem : N z + N j ∈ sliceSpan 1 T :=
      Submodule.add_mem _ (slice_mem_sliceSpan 1 T z) (slice_mem_sliceSpan 1 T j)
    have hle := rank_le_maxRank hmem; have hge := maxRank_le 1 T; omega

/-- A concise tensor of size `n ≥ 3` with `maxRank 2 T = 2` is either binding in directions `0`
and `1` (`maxRank 0 T = n ∧ maxRank 1 T = n`) or has `n = 3` and is isomorphic to `skewTensor`. -/
theorem binding_or_iso_skewTensor_of_maxRank_two {n : ℕ} (hn : 3 ≤ n) {T : CubeTensor n}
    (hT : IsConcise T) (hq : maxRank 2 T = 2) :
    (maxRank 0 T = n ∧ maxRank 1 T = n) ∨
      ∃ h : n = 3, AreTensorIso (castCubeTensor h T) skewTensor := by
  have hle2 : ∀ M ∈ sliceSpan 2 T, M.rank ≤ 2 := fun M hM ↦ hq ▸ rank_le_maxRank hM
  obtain ⟨W, hEq, hW⟩ := Matrix.exists_areSubspaceEquiv_of_rank_le_two (sliceSpan 2 T) hle2
  obtain ⟨P, Q, hW_eq⟩ := Matrix.areSubspaceEquiv_iff.mp hEq
  let g : TensorGroup n := ![P, glTranspose Q, 1]
  let T' : CubeTensor n := tensorAction g T
  have hslice : sliceSpan 2 T' = W := by rw [sliceSpan_two_tensorAction_leftRight, hW_eq]
  have hT' : IsConcise T' := isConcise_tensorAction_aux g hT
  rcases hW with h20 | h02 | h11 | ⟨_, hskew⟩
  · exfalso
    have := rank_horizConcat_le_of_sliceSpan_le_compression (hslice.trans_le h20)
    have := (isConcise_iff.mp hT').1; omega
  · exfalso
    have := rank_vertConcat_le_of_sliceSpan_le_compression (hslice.trans_le h02)
    have := (isConcise_iff.mp hT').2.1; omega
  · left
    have hcomp : sliceSpan 2 T' ≤ Matrix.compressionSubspace ℂ n 1 1 := hslice.trans_le h11
    have h1 : maxRank 1 T' = n := maxRank_one_eq_of_sliceSpan_le_comp11 (by omega) hT' hcomp
    let T'' : CubeTensor n := permuteTensor (Equiv.swap 0 1) T'
    have hcomp'' : sliceSpan 2 T'' ≤ Matrix.compressionSubspace ℂ n 1 1 := by
      rw [sliceSpan_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Matrix.mem_compressionSubspace_iff]; intro i j hi hj
      have hmem :=
        Matrix.mem_compressionSubspace_iff.mp (hcomp (slice_mem_sliceSpan 2 T' k)) j i hj hi
      simpa [T'', slice_two_apply, tensorCoord_permuteTensor,
        show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide] using hmem
    have h0 : maxRank 0 T' = n := by
      have h0'' := maxRank_one_eq_of_sliceSpan_le_comp11 (by omega)
        (isConcise_permuteTensor (Equiv.swap 0 1) hT') hcomp''
      simpa [T'', maxRank_permuteTensor_aux] using h0''
    rw [← maxRank_tensorAction_aux g 0 T, ← maxRank_tensorAction_aux g 1 T]
    exact ⟨h0, h1⟩
  · right
    have hn3 : n = 3 := by
      have hdim := (isConcise_iff.mp hT').2.2
      rw [hslice, hskew, Matrix.finrank_skewThreeSubspace hn] at hdim
      exact hdim.symm
    subst hn3; refine ⟨rfl, ?_⟩
    rw [castCubeTensor_rfl, LinearEquiv.refl_apply]
    have hskew_eq : sliceSpan 2 T' = sliceSpan 2 skewTensor := by
      rw [hslice, hskew, sliceSpan_two_skewTensor]
    have hSdim : Module.finrank ℂ (sliceSpan 2 skewTensor) = 3 := by
      rw [sliceSpan_two_skewTensor, Matrix.finrank_skewThreeSubspace (le_refl 3)]
    exact (AreTensorIso.symm (areTensorIso_iff.mpr ⟨g, rfl⟩)).trans
      (areTensorIso_of_sliceSpan_two_eq hSdim hskew_eq)

/-- Symmetric version of `binding_or_iso_skewTensor_of_maxRank_two` for any direction
`m : Fin 3`. -/
theorem binding_or_iso_skewTensor_of_maxRank_eq_two {n : ℕ} (hn : 3 ≤ n) {T : CubeTensor n}
    (hT : IsConcise T) {m : Fin 3} (hq : maxRank m T = 2) :
    IsBinding T ∨ ∃ h : n = 3, AreTensorIso (castCubeTensor h T) skewTensor := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap m 2
  have hq' : maxRank 2 (permuteTensor σ T) = 2 := by
    rw [maxRank_permuteTensor_aux, show σ.symm 2 = m by simp [σ], hq]
  rcases binding_or_iso_skewTensor_of_maxRank_two hn (isConcise_permuteTensor σ hT) hq' with
    ⟨h0, h1⟩ | ⟨h3, hiso⟩
  · left
    rw [maxRank_permuteTensor_aux] at h0 h1
    rw [isBinding_iff]
    exact ⟨σ.symm 0, σ.symm 1, σ.symm.injective.ne (by decide), h0, h1⟩
  · right
    subst h3; refine ⟨rfl, ?_⟩
    rw [castCubeTensor_rfl, LinearEquiv.refl_apply] at hiso ⊢
    rcases areTensorIso_iff.mp hiso with ⟨g, hg⟩
    have hperm : AreTensorIso T (permuteTensor σ⁻¹ skewTensor) := by
      rw [areTensorIso_iff]; refine ⟨fun r ↦ g (σ r), ?_⟩
      have := congrArg (permuteTensor σ⁻¹) hg
      rw [permuteTensor_tensorAction, ← permuteTensor_mul, inv_mul_cancel, permuteTensor_one,
        LinearEquiv.refl_apply] at this
      simpa only [Equiv.Perm.inv_def, Equiv.symm_symm] using this
    exact hperm.trans (areTensorIso_permuteTensor_skewTensor σ⁻¹)

end MaxRankEqualsTwo

end Papers.arxiv_2609_17280
