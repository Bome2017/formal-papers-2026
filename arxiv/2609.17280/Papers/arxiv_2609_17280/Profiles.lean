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

public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
public import Papers.arxiv_2609_17280.TupleDefs
import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Row and column profiles, good bases, and profile numerics

Telescoping profile sums, `GL_n(ℂ)^3`-invariance of conciseness and max-rank, existence of a
good basis via Zariski-open polynomial nonvanishing on the slice span, support length of good-basis
profiles, and the profile-numerics inequalities, built on Mathlib, TauCeti, and PaperLib under
standard Lean axioms.

## Main declarations

* `sum_colProfile_eq_finrank_iSup`, `sum_rowProfile_eq_finrank_iSup`,
  `sum_tensorColProfile_of_isConcise`, `sum_tensorRowProfile_of_isConcise`.
* `isConcise_tensorAction_iff`, `isConcise_tensorAction`, `maxRank_permuteTensor`,
  `maxRank_tensorAction`.
* `exists_goodBasis_action`, `exists_areTensorIso_isInGoodBasis`.
* `profileSupportLen`, `profileSupportLen_le`, `mem_profileSupport_iff_lt`,
  `two_le_profileSupportLen_of_goodBasis`, `profileSupportLen_pos_at_last`,
  `tensorColProfile_eq_zero_of_ge_profileSupportLen`,
  `tensorRowProfile_eq_zero_of_ge_profileSupportLen`,
  `prefixColSpace_profileSupportLen_eq_top`, `prefixRowSpace_profileSupportLen_eq_top`.
* `profile_numerics_aux`, `stabDim_bound_of_goodBasis_bound`.

## Source correspondence

Formalizes `arXiv:2609.17280v1`, Section 4 (`sec:profiles`, `lemma: existance of good basis`) and
Section 5 (`lem:aux` and the arithmetic derivation of the stabilizer-dimension bound).

-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_17280

/-! ### Telescoping sums and invariance of conciseness and max-rank -/

section BasicProfiles

private lemma finrank_eq_of_submodule_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P Q : Submodule ℂ V} (h : P = Q) : Module.finrank ℂ P = Module.finrank ℂ Q := by
  subst h; rfl

private lemma sum_colProfile_filter_lt {n d : ℕ} (M : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) (hk : k ≤ d) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), colProfile M i =
      Module.finrank ℂ (prefixColSpace M k) := by
  induction k with
  | zero =>
    rw [prefixColSpace_zero, finrank_bot]
    simp
  | succ k ih =>
    have hk' : k < d := hk
    set j : Fin d := ⟨k, hk'⟩
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ i.1 < k + 1) =
        insert j (Finset.univ.filter (fun i : Fin d ↦ i.1 < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]
      omega
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin d ↦ i.1 < k) := by
      simp [j]
    rw [hfilt, Finset.sum_insert hj_not, ih (Nat.le_of_lt hk'), colProfile_def]
    exact Nat.sub_add_cancel (Submodule.finrank_mono (prefixColSpace_mono M (Nat.le_succ k)))

/-- The sum of the column profile of a matrix tuple equals the dimension of its total column
space. -/
theorem sum_colProfile_eq_finrank_iSup {n d : ℕ} (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin d, colProfile M i =
      Module.finrank ℂ (⨆ i : Fin d, colSpace (M i) : Submodule ℂ (Fin n → ℂ)) := by
  have huniv : Finset.univ.filter (fun i : Fin d ↦ i.1 < d) = Finset.univ := by
    ext i; simp
  rw [← huniv, sum_colProfile_filter_lt M d le_rfl]
  exact finrank_eq_of_submodule_eq (prefixColSpace_eq_iSup_of_le M le_rfl)

/-- The sum of the row profile of a matrix tuple equals the dimension of its total row space. -/
theorem sum_rowProfile_eq_finrank_iSup {n d : ℕ} (M : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin d, rowProfile M i =
      Module.finrank ℂ (⨆ i : Fin d, rowSpace (M i) : Submodule ℂ (Fin n → ℂ)) := by
  have hrow : ∀ i : Fin d, rowProfile M i = colProfile (fun j ↦ (M j)ᵀ) i := fun i ↦ by
    rw [rowProfile_def, colProfile_def]
    congr 1 <;> exact finrank_eq_of_submodule_eq (prefixRowSpace_eq_prefixColSpace_transpose M _)
  simp_rw [hrow]
  have hsup : (⨆ i : Fin d, rowSpace (M i) : Submodule ℂ (Fin n → ℂ)) =
      ⨆ i : Fin d, colSpace (M i)ᵀ := by
    congr 1; funext i; exact rowSpace_eq_colSpace_transpose (M i)
  rw [finrank_eq_of_submodule_eq hsup]
  exact sum_colProfile_eq_finrank_iSup (fun j ↦ (M j)ᵀ)

/-- For a concise tensor `T : CubeTensor n`, the column profile sums to `n`. -/
theorem sum_tensorColProfile_of_isConcise {n : ℕ} {T : CubeTensor n} (hT : IsConcise T) :
    ∑ i : Fin n, tensorColProfile T i = n := by
  simp only [tensorColProfile_apply]
  rw [sum_colProfile_eq_finrank_iSup, ← rank_horizConcat]
  exact (isConcise_iff.mp hT).1

/-- For a concise tensor `T : CubeTensor n`, the row profile sums to `n`. -/
theorem sum_tensorRowProfile_of_isConcise {n : ℕ} {T : CubeTensor n} (hT : IsConcise T) :
    ∑ i : Fin n, tensorRowProfile T i = n := by
  simp only [tensorRowProfile_apply]
  rw [sum_rowProfile_eq_finrank_iSup, ← rank_vertConcat]
  exact (isConcise_iff.mp hT).2.1

private noncomputable def mulVecEquiv {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofLinearMap
    (Matrix.mulVecLin A.1)
    (Matrix.mulVecLin (A⁻¹).1)
    (by apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec])
    (by apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec])

private lemma mulVecEquiv_apply {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    mulVecEquiv A v = A.1 *ᵥ v := rfl

private noncomputable def lrMatEquiv {n : ℕ} (P Q : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun M := P.1 * M * Q.1ᵀ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
  invFun M := (P⁻¹).1 * M * (Q⁻¹).1ᵀ
  left_inv M := by
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv M := by
    simp only [Matrix.mul_assoc, ← Matrix.transpose_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]

private lemma lrMatEquiv_symm_eq {n : ℕ} (P Q : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : lrMatEquiv P⁻¹ Q⁻¹ (lrMatEquiv P Q M) = M :=
  (lrMatEquiv P Q).left_inv M

private lemma rank_lrMatEquiv {n : ℕ} (P Q : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : (lrMatEquiv P Q M).rank = M.rank := by
  have hle : ∀ (P' Q' : Matrix.GeneralLinearGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
      (lrMatEquiv P' Q' A).rank ≤ A.rank := fun P' Q' A ↦
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine le_antisymm (hle P Q M) ?_
  have h2 := hle P⁻¹ Q⁻¹ (lrMatEquiv P Q M)
  rwa [lrMatEquiv_symm_eq] at h2

private lemma sliceSpan_two_tensorAction_le {n : ℕ} (g : TensorGroup n) (T : CubeTensor n) :
    sliceSpan 2 (tensorAction g T) ≤
      (sliceSpan 2 T).map (lrMatEquiv (g 0) (g 1)).toLinearMap := by
  rw [sliceSpan_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [slice_two_tensorAction]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
  exact ⟨slice 2 T c, slice_mem_sliceSpan 2 T c, rfl⟩

private lemma iSup_colSpace_tensorAction_le {n : ℕ} (g : TensorGroup n) (T : CubeTensor n) :
    (⨆ k : Fin n, colSpace (slice 2 (tensorAction g T) k)) ≤
      (⨆ c : Fin n, colSpace (slice 2 T c)).map (mulVecEquiv (g 0)).toLinearMap := by
  refine iSup_le fun k ↦ ?_
  rw [colSpace_def]
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, slice_two_tensorAction]
  have hvec : (∑ c : Fin n, (g 2 : Matrix (Fin n) (Fin n) ℂ) k c •
        ((g 0 : Matrix (Fin n) (Fin n) ℂ) * slice 2 T c *
          (g 1 : Matrix (Fin n) (Fin n) ℂ)ᵀ)) *ᵥ v =
      mulVecEquiv (g 0) (∑ c : Fin n, (g 2 : Matrix (Fin n) (Fin n) ℂ) k c •
        (slice 2 T c *ᵥ ((g 1 : Matrix (Fin n) (Fin n) ℂ)ᵀ *ᵥ v))) := by
    rw [mulVecEquiv_apply, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hvec]
  refine ⟨_, Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_, rfl⟩
  refine Submodule.mem_iSup_of_mem c ?_
  rw [colSpace_def]
  exact ⟨(g 1 : Matrix (Fin n) (Fin n) ℂ)ᵀ *ᵥ v, rfl⟩

private lemma iSup_rowSpace_tensorAction_le {n : ℕ} (g : TensorGroup n) (T : CubeTensor n) :
    (⨆ k : Fin n, rowSpace (slice 2 (tensorAction g T) k)) ≤
      (⨆ c : Fin n, rowSpace (slice 2 T c)).map (mulVecEquiv (g 1)).toLinearMap := by
  refine iSup_le fun k ↦ ?_
  rw [rowSpace_def]
  rintro _ ⟨v, rfl⟩
  rw [Matrix.mulVecLin_apply, slice_two_tensorAction, Matrix.transpose_sum]
  have hvec : (∑ c : Fin n, ((g 2 : Matrix (Fin n) (Fin n) ℂ) k c •
        ((g 0 : Matrix (Fin n) (Fin n) ℂ) * slice 2 T c *
          (g 1 : Matrix (Fin n) (Fin n) ℂ)ᵀ))ᵀ) *ᵥ v =
      mulVecEquiv (g 1) (∑ c : Fin n, (g 2 : Matrix (Fin n) (Fin n) ℂ) k c •
        ((slice 2 T c)ᵀ *ᵥ ((g 0 : Matrix (Fin n) (Fin n) ℂ)ᵀ *ᵥ v))) := by
    rw [mulVecEquiv_apply, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [hvec]
  refine ⟨_, Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_, rfl⟩
  refine Submodule.mem_iSup_of_mem c ?_
  rw [rowSpace_def]
  exact ⟨(g 0 : Matrix (Fin n) (Fin n) ℂ)ᵀ *ᵥ v, rfl⟩

/-- Conciseness is invariant under the `GL_n(ℂ)^3` action. -/
theorem isConcise_tensorAction {n : ℕ} (g : TensorGroup n) {T : CubeTensor n}
    (hT : IsConcise T) : IsConcise (tensorAction g T) := by
  have hcol : ∀ (g' : TensorGroup n) (S : CubeTensor n),
      (horizConcat (slice 2 (tensorAction g' S))).rank ≤ (horizConcat (slice 2 S)).rank := by
    intro g' S
    rw [rank_horizConcat, rank_horizConcat]
    calc Module.finrank ℂ (⨆ k : Fin n, colSpace (slice 2 (tensorAction g' S) k) :
            Submodule ℂ (Fin n → ℂ))
        ≤ Module.finrank ℂ ((⨆ c : Fin n, colSpace (slice 2 S c) :
            Submodule ℂ (Fin n → ℂ)).map (mulVecEquiv (g' 0)).toLinearMap) :=
          Submodule.finrank_mono (iSup_colSpace_tensorAction_le g' S)
      _ = Module.finrank ℂ (⨆ c : Fin n, colSpace (slice 2 S c) : Submodule ℂ (Fin n → ℂ)) :=
          LinearEquiv.finrank_map_eq _ _
  have hrow : ∀ (g' : TensorGroup n) (S : CubeTensor n),
      (vertConcat (slice 2 (tensorAction g' S))).rank ≤ (vertConcat (slice 2 S)).rank := by
    intro g' S
    rw [rank_vertConcat, rank_vertConcat]
    calc Module.finrank ℂ (⨆ k : Fin n, rowSpace (slice 2 (tensorAction g' S) k) :
            Submodule ℂ (Fin n → ℂ))
        ≤ Module.finrank ℂ ((⨆ c : Fin n, rowSpace (slice 2 S c) :
            Submodule ℂ (Fin n → ℂ)).map (mulVecEquiv (g' 1)).toLinearMap) :=
          Submodule.finrank_mono (iSup_rowSpace_tensorAction_le g' S)
      _ = Module.finrank ℂ (⨆ c : Fin n, rowSpace (slice 2 S c) : Submodule ℂ (Fin n → ℂ)) :=
          LinearEquiv.finrank_map_eq _ _
  have hspan : ∀ (g' : TensorGroup n) (S : CubeTensor n),
      Module.finrank ℂ (sliceSpan 2 (tensorAction g' S)) ≤ Module.finrank ℂ (sliceSpan 2 S) := by
    intro g' S
    calc Module.finrank ℂ (sliceSpan 2 (tensorAction g' S))
        ≤ Module.finrank ℂ ((sliceSpan 2 S).map
            (lrMatEquiv (g' 0) (g' 1)).toLinearMap) :=
          Submodule.finrank_mono (sliceSpan_two_tensorAction_le g' S)
      _ = Module.finrank ℂ (sliceSpan 2 S) := LinearEquiv.finrank_map_eq _ _
  have hinv : tensorAction g⁻¹ (tensorAction g T) = T := by
    rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl
  rcases isConcise_iff.mp hT with ⟨hc0, hc1, hc2⟩
  refine isConcise_iff.mpr ⟨?_, ?_, ?_⟩
  · have hge := hcol g⁻¹ (tensorAction g T); rw [hinv, hc0] at hge
    exact le_antisymm ((hcol g T).trans_eq hc0) hge
  · have hge := hrow g⁻¹ (tensorAction g T); rw [hinv, hc1] at hge
    exact le_antisymm ((hrow g T).trans_eq hc1) hge
  · have hge := hspan g⁻¹ (tensorAction g T); rw [hinv, hc2] at hge
    exact le_antisymm ((hspan g T).trans_eq hc2) hge

/-- `tensorAction g T` is concise if and only if `T` is concise. -/
theorem isConcise_tensorAction_iff {n : ℕ} (g : TensorGroup n) (T : CubeTensor n) :
    IsConcise (tensorAction g T) ↔ IsConcise T :=
  ⟨fun h ↦ by
    have hinv : tensorAction g⁻¹ (tensorAction g T) = T := by
      rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl
    simpa only [hinv] using isConcise_tensorAction g⁻¹ h,
   isConcise_tensorAction g⟩

private lemma maxRank_two_tensorAction {n : ℕ} (g : TensorGroup n) (T : CubeTensor n) :
    maxRank 2 (tensorAction g T) = maxRank 2 T := by
  have hle : ∀ (g' : TensorGroup n) (S : CubeTensor n),
      maxRank 2 (tensorAction g' S) ≤ maxRank 2 S := by
    intro g' S
    obtain ⟨A, hA, hArk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 (tensorAction g' S)
    obtain ⟨B, hB, rfl⟩ := sliceSpan_two_tensorAction_le g' S hA
    change (lrMatEquiv (g' 0) (g' 1) B).rank = maxRank 2 (tensorAction g' S) at hArk
    rw [← hArk, rank_lrMatEquiv]
    exact rank_le_maxRank hB
  have hinv : tensorAction g⁻¹ (tensorAction g T) = T := by
    rw [← tensorAction_mul, inv_mul_cancel, tensorAction_one]; rfl
  have hge := hle g⁻¹ (tensorAction g T)
  rw [hinv] at hge
  exact le_antisymm (hle g T) hge

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (m : Fin 3) : P m := by
  rcases m with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma slice_permuteTensor_eq_or_transpose {n : ℕ} (σ : Equiv.Perm (Fin 3)) (m : Fin 3) :
    (∀ (T : CubeTensor n) (k : Fin n), slice m (permuteTensor σ T) k = slice (σ.symm m) T k) ∨
    (∀ (T : CubeTensor n) (k : Fin n),
      slice m (permuteTensor σ T) k = (slice (σ.symm m) T k)ᵀ) := by
  have hσ : ∀ a : Fin 3, σ a = 0 ∨ σ a = 1 ∨ σ a = 2 := fun a ↦
    fin3_cases (P := fun x ↦ x = 0 ∨ x = 1 ∨ x = 2)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (σ a)
  rcases hσ 0 with h0 | h0 | h0 <;> rcases hσ 1 with h1 | h1 | h1
  all_goals
    try (exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide))
  all_goals
    rcases hσ 2 with h2 | h2 | h2
  all_goals
    try (exfalso; exact absurd (σ.injective (h0.trans h2.symm)) (by decide))
    try (exfalso; exact absurd (σ.injective (h1.trans h2.symm)) (by decide))
  all_goals
    have hs0 : σ.symm (σ 0) = 0 := σ.symm_apply_apply 0
    have hs1 : σ.symm (σ 1) = 1 := σ.symm_apply_apply 1
    have hs2 : σ.symm (σ 2) = 2 := σ.symm_apply_apply 2
    rw [h0] at hs0; rw [h1] at hs1; rw [h2] at hs2
    revert m; refine fin3_cases ?_ ?_ ?_ <;>
      first
      | (left; intro T k; ext i j
         (try rw [hs0]); (try rw [hs1]); (try rw [hs2])
         simp [h0, h1, h2]; done)
      | (right; intro T k; ext i j
         (try rw [hs0]); (try rw [hs1]); (try rw [hs2])
         simp [h0, h1, h2])

/-- Permuting the three tensor modes permutes the directional max-ranks accordingly. -/
theorem maxRank_permuteTensor {n : ℕ} (σ : Equiv.Perm (Fin 3)) (m : Fin 3) (T : CubeTensor n) :
    maxRank m (permuteTensor σ T) = maxRank (σ.symm m) T := by
  rcases slice_permuteTensor_eq_or_transpose (n := n) σ m with heq | htr
  · have hfun : slice m (permuteTensor σ T) = slice (σ.symm m) T := funext (heq T)
    rw [maxRank_def, maxRank_def, sliceSpan_def, sliceSpan_def, hfun]
  · let trEquiv : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul, invFun := Matrix.transpose
        left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose }
    have hspan : sliceSpan m (permuteTensor σ T) =
        (sliceSpan (σ.symm m) T).map trEquiv.toLinearMap := by
      rw [sliceSpan_def, sliceSpan_def, Submodule.map_span]
      congr 1; ext A
      simp only [Set.mem_range, Set.mem_image, trEquiv]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨slice (σ.symm m) T k, ⟨k, rfl⟩, (htr T k).symm⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, htr T k⟩
    apply le_antisymm
    · obtain ⟨A, hA, hArk⟩ := exists_mem_sliceSpan_rank_eq_maxRank m (permuteTensor σ T)
      rw [hspan] at hA; rcases hA with ⟨B, hB, rfl⟩
      rw [← hArk]; exact (Matrix.rank_transpose B).le.trans (rank_le_maxRank hB)
    · obtain ⟨B, hB, hBrk⟩ := exists_mem_sliceSpan_rank_eq_maxRank (σ.symm m) T
      have hBt : Bᵀ ∈ sliceSpan m (permuteTensor σ T) := by
        rw [hspan]; exact ⟨B, hB, rfl⟩
      rw [← hBrk, ← Matrix.rank_transpose B]
      exact rank_le_maxRank hBt

/-- Max-rank in every direction `m : Fin 3` is invariant under the `GL_n(ℂ)^3` action. -/
theorem maxRank_tensorAction {n : ℕ} (g : TensorGroup n) (m : Fin 3) (T : CubeTensor n) :
    maxRank m (tensorAction g T) = maxRank m T := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap m 2
  have hm : σ.symm 2 = m := by simp [σ]
  rw [← hm, ← maxRank_permuteTensor σ 2 (tensorAction g T),
    ← maxRank_permuteTensor σ 2 T, permuteTensor_tensorAction, maxRank_two_tensorAction]

end BasicProfiles

/-! ### Existence of a good basis (Section 4) -/

section GoodBasis

private def augColMatrix {n p : ℕ} (u : Fin p → Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin p ⊕ Fin n) ℂ :=
  Matrix.of fun i j ↦ Sum.elim (fun r ↦ u r i) (fun c ↦ M i c) j

private lemma range_augColMatrix {n p : ℕ} {U : Submodule ℂ (Fin n → ℂ)}
    (u : Module.Basis (Fin p) ℂ U) (M : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.range (Matrix.mulVecLin (augColMatrix (fun r ↦ (u r : Fin n → ℂ)) M)) =
      U ⊔ colSpace M := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have hsplit : augColMatrix (fun r ↦ (u r : Fin n → ℂ)) M *ᵥ w =
        (∑ r : Fin p, w (Sum.inl r) • (u r : Fin n → ℂ)) +
          M *ᵥ (fun c ↦ w (Sum.inr c)) := by
      ext i
      simp only [augColMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Matrix.mulVecLin_apply, hsplit]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (u r).2) ?_
    rw [colSpace_def]
    exact ⟨fun c ↦ w (Sum.inr c), rfl⟩
  · refine sup_le ?_ ?_
    · intro v hv
      refine ⟨Sum.elim (u.repr ⟨v, hv⟩) 0, ?_⟩
      ext i
      have hrep : (∑ r : Fin p, u.repr ⟨v, hv⟩ r • (u r : Fin n → ℂ)) i = v i := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrFun (congrArg Subtype.val (u.sum_repr ⟨v, hv⟩)) i
      simp only [Matrix.mulVecLin_apply, augColMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [← hrep]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [colSpace_def]
      rintro _ ⟨v, rfl⟩
      refine ⟨Sum.elim 0 v, ?_⟩
      ext i
      simp [augColMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rank_augColMatrix {n p : ℕ} {U : Submodule ℂ (Fin n → ℂ)}
    (u : Module.Basis (Fin p) ℂ U) (M : Matrix (Fin n) (Fin n) ℂ) :
    (augColMatrix (fun r ↦ (u r : Fin n → ℂ)) M).rank =
      Module.finrank ℂ (U ⊔ colSpace M : Submodule ℂ (Fin n → ℂ)) := by
  rw [Matrix.rank, range_augColMatrix]

private noncomputable def polyAugColMatrix {n p d : ℕ} (u : Fin p → Fin n → ℂ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin p ⊕ Fin n) (MvPolynomial (Fin d) ℂ) :=
  Matrix.of fun i j ↦ Sum.elim
    (fun r ↦ MvPolynomial.C (u r i))
    (fun c ↦ ∑ t : Fin d, MvPolynomial.C (B t i c) * MvPolynomial.X t) j

private lemma map_eval_polyAugColMatrix {n p d : ℕ} (u : Fin p → Fin n → ℂ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℂ) (x : Fin d → ℂ) :
    (polyAugColMatrix u B).map (MvPolynomial.eval x) =
      augColMatrix u (∑ t : Fin d, x t • B t) := by
  ext i j
  cases j with
  | inl r => simp [polyAugColMatrix, augColMatrix]
  | inr c =>
    simp only [Matrix.map_apply, polyAugColMatrix, augColMatrix, Matrix.of_apply, Sum.elim_inr,
      map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma eval_det_submatrix_polyAugColMatrix {n p d a : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (b : Module.Basis (Fin d) ℂ ℳ)
    (u : Fin p → Fin n → ℂ) (r : Fin a ↪ Fin n) (c : Fin a ↪ Fin p ⊕ Fin n) (M : ℳ) :
    MvPolynomial.eval (b.equivFun M)
        (((polyAugColMatrix u fun t ↦ (b t).1).submatrix r c).det) =
      ((augColMatrix u M.1).submatrix r c).det := by
  have hmap : MvPolynomial.eval (b.equivFun M)
      (((polyAugColMatrix u fun t ↦ (b t).1).submatrix r c).det) =
      (((polyAugColMatrix u fun t ↦ (b t).1).map
        (MvPolynomial.eval (b.equivFun M))).submatrix r c).det :=
    RingHom.map_det_submatrix (MvPolynomial.eval (b.equivFun M)) _ r c
  have hsum : ∑ t : Fin d, b.equivFun M t • (b t).1 = M.1 := by
    have h := congrArg Subtype.val (b.sum_equivFun M)
    rw [Submodule.coe_sum] at h
    exact h
  rw [hmap, map_eval_polyAugColMatrix, hsum]

private lemma exists_poly_colSpace_of_attain {n p d a : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (b : Module.Basis (Fin d) ℂ ℳ)
    {U : Submodule ℂ (Fin n → ℂ)} (u : Module.Basis (Fin p) ℂ U)
    (M₀ : ℳ)
    (ha_le : ∀ M : ℳ, Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ)) ≤ a)
    (hM₀ : Module.finrank ℂ (U ⊔ colSpace M₀.1 : Submodule ℂ (Fin n → ℂ)) = a) :
    ∃ f : MvPolynomial (Fin d) ℂ,
      f ≠ 0 ∧
      (∀ M : ℳ, MvPolynomial.eval (b.equivFun M) f ≠ 0 →
        Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ)) = a) := by
  have hM₀_rk : a ≤ (augColMatrix (fun r ↦ (u r : Fin n → ℂ)) M₀.1).rank := by
    rw [rank_augColMatrix, hM₀]
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hM₀_rk
  refine ⟨((polyAugColMatrix (fun r ↦ (u r : Fin n → ℂ)) fun t ↦ (b t).1).submatrix r c).det,
    ?_, ?_⟩
  · intro hf0
    apply hdet
    rw [← eval_det_submatrix_polyAugColMatrix b (fun r ↦ (u r : Fin n → ℂ)) r c M₀,
      hf0, map_zero]
  · intro M hneM
    apply le_antisymm (ha_le M)
    rw [← rank_augColMatrix u M.1]
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨r, c, by rwa [← eval_det_submatrix_polyAugColMatrix b (fun r ↦ (u r : Fin n → ℂ)) r c M]⟩

private lemma exists_poly_colSpace_max {n d : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (b : Module.Basis (Fin d) ℂ ℳ)
    (U : Submodule ℂ (Fin n → ℂ)) :
    ∃ (a : ℕ) (f : MvPolynomial (Fin d) ℂ),
      f ≠ 0 ∧
      (∀ M : ℳ, Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ)) ≤ a) ∧
      (∀ M : ℳ, MvPolynomial.eval (b.equivFun M) f ≠ 0 →
        Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ)) = a) := by
  let S : Set ℕ := (fun M : ℳ ↦
    Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ))) '' Set.univ
  have hne : S.Nonempty := ⟨_, 0, Set.mem_univ _, rfl⟩
  have hbdd : BddAbove S := ⟨n, by
    rintro _ ⟨M, _, rfl⟩
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U ⊔ colSpace M.1)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = sSup S := ⟨sSup S, rfl⟩
  have ha_le : ∀ M : ℳ, Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ)) ≤ a :=
    fun M ↦ ha ▸ le_csSup hbdd ⟨M, Set.mem_univ _, rfl⟩
  obtain ⟨M₀, -, hM₀⟩ : ∃ M₀ : ℳ, M₀ ∈ Set.univ ∧
      Module.finrank ℂ (U ⊔ colSpace M₀.1 : Submodule ℂ (Fin n → ℂ)) = a := by
    simpa only [S, Set.mem_image, ha] using Nat.sSup_mem hne hbdd
  obtain ⟨f, hf, hfeq⟩ := exists_poly_colSpace_of_attain b (Module.finBasis ℂ U) M₀ ha_le hM₀
  exact ⟨a, f, hf, ha_le, hfeq⟩

private lemma exists_poly_rowSpace_max {n d : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (b : Module.Basis (Fin d) ℂ ℳ)
    (V : Submodule ℂ (Fin n → ℂ)) :
    ∃ (a : ℕ) (g : MvPolynomial (Fin d) ℂ),
      g ≠ 0 ∧
      (∀ M : ℳ, Module.finrank ℂ (V ⊔ rowSpace M.1 : Submodule ℂ (Fin n → ℂ)) ≤ a) ∧
      (∀ M : ℳ, MvPolynomial.eval (b.equivFun M) g ≠ 0 →
        Module.finrank ℂ (V ⊔ rowSpace M.1 : Submodule ℂ (Fin n → ℂ)) = a) := by
  let trEquiv : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul, invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose }
  let ℳ' : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := ℳ.map trEquiv.toLinearMap
  let e : ℳ ≃ₗ[ℂ] ℳ' := trEquiv.submoduleMap ℳ
  let b' : Module.Basis (Fin d) ℂ ℳ' := b.map e
  obtain ⟨a, g, hg, hle, heq⟩ := exists_poly_colSpace_max b' V
  have he_val : ∀ M : ℳ, (e M).1 = M.1ᵀ := fun _ ↦ rfl
  have hsub : ∀ M : ℳ, (V ⊔ rowSpace M.1 : Submodule ℂ (Fin n → ℂ)) =
      (V ⊔ colSpace (e M).1 : Submodule ℂ (Fin n → ℂ)) := fun M ↦ by
    rw [he_val M, rowSpace_eq_colSpace_transpose]
  refine ⟨a, g, hg, fun M ↦ ?_, fun M hM ↦ ?_⟩
  · rw [finrank_eq_of_submodule_eq (hsub M)]; exact hle (e M)
  · have hcoord : b'.equivFun (e M) = b.equivFun M := by
      ext t; simp [b']
    rw [finrank_eq_of_submodule_eq (hsub M)]; exact heq (e M) (by rwa [hcoord])

private lemma exists_poly_not_mem_proper {n d : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (b : Module.Basis (Fin d) ℂ ℳ)
    {W : Submodule ℂ ℳ} (hW : W ≠ ⊤) :
    ∃ h : MvPolynomial (Fin d) ℂ, h ≠ 0 ∧
      ∀ M : ℳ, MvPolynomial.eval (b.equivFun M) h ≠ 0 → M ∉ W := by
  obtain ⟨y, hy⟩ : ∃ y : ℳ, y ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun x _ ↦ hall x)
  have hqy : W.mkQ y ≠ 0 := by
    intro h0; exact hy ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let bQ := Module.finBasis ℂ (ℳ ⧸ W)
  have hneq : bQ.equivFun (W.mkQ y) ≠ 0 := fun h0 ↦
    hqy (bQ.equivFun.injective (by simpa using h0))
  obtain ⟨j, hj⟩ : ∃ j, bQ.equivFun (W.mkQ y) j ≠ 0 := Function.ne_iff.mp hneq
  let φ : Module.Dual ℂ ℳ := (bQ.coord j).comp W.mkQ
  let h : MvPolynomial (Fin d) ℂ := ∑ t : Fin d, MvPolynomial.C (φ (b t)) * MvPolynomial.X t
  have heval : ∀ M : ℳ, MvPolynomial.eval (b.equivFun M) h = φ M := by
    intro M
    simp only [h, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    calc ∑ t : Fin d, φ (b t) * b.equivFun M t
        = ∑ t : Fin d, b.equivFun M t * φ (b t) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = φ (∑ t : Fin d, b.equivFun M t • b t) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      _ = φ M := by rw [b.sum_equivFun]
  refine ⟨h, ?_, ?_⟩
  · intro hh0
    apply hj
    have hφy : φ y = 0 := by rw [← heval y, hh0, map_zero]
    simpa [φ] using hφy
  · intro M hneM hMW
    apply hneM
    rw [heval M]
    simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hMW]

private lemma exists_next_good_slice {n d : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} (b : Module.Basis (Fin d) ℂ ℳ)
    (U V : Submodule ℂ (Fin n → ℂ)) {W : Submodule ℂ ℳ} (hW : W ≠ ⊤) :
    ∃ M : ℳ, M ∉ W ∧
      (∀ A : ℳ, Module.finrank ℂ (U ⊔ colSpace A.1 : Submodule ℂ (Fin n → ℂ)) ≤
        Module.finrank ℂ (U ⊔ colSpace M.1 : Submodule ℂ (Fin n → ℂ))) ∧
      (∀ A : ℳ, Module.finrank ℂ (V ⊔ rowSpace A.1 : Submodule ℂ (Fin n → ℂ)) ≤
        Module.finrank ℂ (V ⊔ rowSpace M.1 : Submodule ℂ (Fin n → ℂ))) := by
  obtain ⟨ac, f, hf, hcle, hceq⟩ := exists_poly_colSpace_max b U
  obtain ⟨ar, g, hg, hrle, hreq⟩ := exists_poly_rowSpace_max b V
  obtain ⟨h, hh, hnotW⟩ := exists_poly_not_mem_proper b hW
  have hprod : f * g * h ≠ 0 := mul_ne_zero (mul_ne_zero hf hg) hh
  have _ : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨M, hM⟩ := Module.nonempty_principal_of_ne_zero b hprod
  simp only [Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff] at hM
  refine ⟨M, hnotW M hM.2, ?_, ?_⟩
  · intro A; rw [hceq M hM.1.1]; exact hcle A
  · intro A; rw [hreq M hM.1.2]; exact hrle A

private lemma linearIndependent_snoc {n k : ℕ}
    {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {M : Fin k → ℳ}
    (hli : LinearIndependent ℂ M) {x : ℳ} (hx : x ∉ Submodule.span ℂ (Set.range M)) :
    LinearIndependent ℂ (Fin.snoc M x : Fin (k + 1) → ℳ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last k) = 0 := by
    by_contra hne
    have hmem : x ∈ Submodule.span ℂ (Set.range M) := by
      have hx_eq : x = (c (Fin.last k))⁻¹ • (-(∑ i : Fin k, c i.castSucc • M i)) := by
        have h1 : c (Fin.last k) • x = -(∑ i : Fin k, c i.castSucc • M i) :=
          eq_neg_of_add_eq_zero_right hc
        rw [← h1, inv_smul_smul₀ hne]
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    exact hx hmem
  rw [hlast, zero_smul, add_zero] at hc
  have hinit := (Fintype.linearIndependent_iff.mp hli) (fun i : Fin k ↦ c i.castSucc) hc
  intro i
  refine Fin.lastCases hlast (fun j ↦ hinit j) i

private lemma prefixColSpace_snoc {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (x : Matrix (Fin n) (Fin n) ℂ) {r : ℕ} (hr : r ≤ k) :
    prefixColSpace (Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) r =
      prefixColSpace M r := by
  rw [prefixColSpace_def, prefixColSpace_def]
  apply le_antisymm
  · refine iSup₂_le fun j hj ↦ ?_
    have hjk : j.1 < k := lt_of_lt_of_le hj hr
    have hjeq : (Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) j = M ⟨j.1, hjk⟩ := by
      have hc : (⟨j.1, hjk⟩ : Fin k).castSucc = j := Fin.ext rfl
      calc (Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) j
          = (Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ)
              (⟨j.1, hjk⟩ : Fin k).castSucc := congrArg _ hc.symm
        _ = M ⟨j.1, hjk⟩ := by simp only [Fin.snoc_castSucc]
    rw [hjeq]
    exact le_iSup₂_of_le ⟨j.1, hjk⟩ hj le_rfl
  · refine iSup₂_le fun j hj ↦ ?_
    have hjeq : (Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) j.castSucc = M j := by
      simp
    rw [← hjeq]
    exact le_iSup₂_of_le j.castSucc hj le_rfl

private lemma prefixRowSpace_snoc {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (x : Matrix (Fin n) (Fin n) ℂ) {r : ℕ} (hr : r ≤ k) :
    prefixRowSpace (Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) r =
      prefixRowSpace M r := by
  rw [prefixRowSpace_eq_prefixColSpace_transpose, prefixRowSpace_eq_prefixColSpace_transpose]
  have hfun : (fun i : Fin (k + 1) ↦
        ((Fin.snoc M x : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) i)ᵀ) =
      (Fin.snoc (fun i : Fin k ↦ (M i)ᵀ) xᵀ : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) := by
    ext i a b
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hfun]
  exact prefixColSpace_snoc (fun i ↦ (M i)ᵀ) xᵀ hr

private lemma exists_good_prefix {n : ℕ} {ℳ : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (b : Module.Basis (Fin n) ℂ ℳ) :
    ∀ k : ℕ, k ≤ n →
      ∃ M : Fin k → ℳ, LinearIndependent ℂ M ∧
        (∀ (i : Fin k) (A : ℳ),
          Module.finrank ℂ (prefixColSpace (fun j ↦ (M j).1) i.1 ⊔ colSpace A.1 :
            Submodule ℂ (Fin n → ℂ)) ≤
          Module.finrank ℂ (prefixColSpace (fun j ↦ (M j).1) (i.1 + 1))) ∧
        (∀ (i : Fin k) (A : ℳ),
          Module.finrank ℂ (prefixRowSpace (fun j ↦ (M j).1) i.1 ⊔ rowSpace A.1 :
            Submodule ℂ (Fin n → ℂ)) ≤
          Module.finrank ℂ (prefixRowSpace (fun j ↦ (M j).1) (i.1 + 1))) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨M, hli, hcol, hrow⟩ := ih (Nat.le_of_succ_le hk)
    let W : Submodule ℂ ℳ := Submodule.span ℂ (Set.range M)
    have hW : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℂ W = n := by
        rw [htop, finrank_top, Module.finrank_eq_card_basis b, Fintype.card_fin]
      have h2 : Module.finrank ℂ W = k := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      omega
    let U : Submodule ℂ (Fin n → ℂ) := prefixColSpace (fun j ↦ (M j).1) k
    let V : Submodule ℂ (Fin n → ℂ) := prefixRowSpace (fun j ↦ (M j).1) k
    obtain ⟨x, hxW, hxcol, hxrow⟩ := exists_next_good_slice b U V hW
    let M' : Fin (k + 1) → ℳ := Fin.snoc M x
    have hM'_val : (fun j : Fin (k + 1) ↦ (M' j).1) = Fin.snoc (fun j : Fin k ↦ (M j).1) x.1 := by
      ext j a b
      refine Fin.lastCases ?_ (fun r ↦ ?_) j <;> simp [M']
    have hpref_col : ∀ r ≤ k,
        prefixColSpace (fun j ↦ (M' j).1) r = prefixColSpace (fun j ↦ (M j).1) r := by
      intro r hr; rw [hM'_val]; exact prefixColSpace_snoc _ _ hr
    have hpref_row : ∀ r ≤ k,
        prefixRowSpace (fun j ↦ (M' j).1) r = prefixRowSpace (fun j ↦ (M j).1) r := by
      intro r hr; rw [hM'_val]; exact prefixRowSpace_snoc _ _ hr
    refine ⟨M', linearIndependent_snoc hli hxW, ?_, ?_⟩
    · intro i A
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.val_last]
        have h1 : (prefixColSpace (fun j ↦ (M' j).1) k ⊔ colSpace A.1 :
            Submodule ℂ (Fin n → ℂ)) = U ⊔ colSpace A.1 := by
          rw [hpref_col k le_rfl]
        have h2 : prefixColSpace (fun j ↦ (M' j).1) (k + 1) = U ⊔ colSpace x.1 := by
          have hs := prefixColSpace_succ (fun j ↦ (M' j).1) (Fin.last k)
          simp only [Fin.val_last, M', Fin.snoc_last] at hs
          rw [hs, hpref_col k le_rfl]
        rw [finrank_eq_of_submodule_eq h1, finrank_eq_of_submodule_eq h2]
        exact hxcol A
      · simp only [Fin.val_castSucc]
        have h1 : (prefixColSpace (fun r ↦ (M' r).1) j.1 ⊔ colSpace A.1 :
            Submodule ℂ (Fin n → ℂ)) = prefixColSpace (fun r ↦ (M r).1) j.1 ⊔ colSpace A.1 := by
          rw [hpref_col j.1 (Nat.le_of_lt j.2)]
        have h2 : prefixColSpace (fun r ↦ (M' r).1) (j.1 + 1) =
            prefixColSpace (fun r ↦ (M r).1) (j.1 + 1) := hpref_col (j.1 + 1) j.2
        rw [finrank_eq_of_submodule_eq h1, finrank_eq_of_submodule_eq h2]
        exact hcol j A
    · intro i A
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.val_last]
        have h1 : (prefixRowSpace (fun j ↦ (M' j).1) k ⊔ rowSpace A.1 :
            Submodule ℂ (Fin n → ℂ)) = V ⊔ rowSpace A.1 := by
          rw [hpref_row k le_rfl]
        have h2 : prefixRowSpace (fun j ↦ (M' j).1) (k + 1) = V ⊔ rowSpace x.1 := by
          have hs := prefixRowSpace_succ (fun j ↦ (M' j).1) (Fin.last k)
          simp only [Fin.val_last, M', Fin.snoc_last] at hs
          rw [hs, hpref_row k le_rfl]
        rw [finrank_eq_of_submodule_eq h1, finrank_eq_of_submodule_eq h2]
        exact hxrow A
      · simp only [Fin.val_castSucc]
        have h1 : (prefixRowSpace (fun r ↦ (M' r).1) j.1 ⊔ rowSpace A.1 :
            Submodule ℂ (Fin n → ℂ)) = prefixRowSpace (fun r ↦ (M r).1) j.1 ⊔ rowSpace A.1 := by
          rw [hpref_row j.1 (Nat.le_of_lt j.2)]
        have h2 : prefixRowSpace (fun r ↦ (M' r).1) (j.1 + 1) =
            prefixRowSpace (fun r ↦ (M r).1) (j.1 + 1) := hpref_row (j.1 + 1) j.2
        rw [finrank_eq_of_submodule_eq h1, finrank_eq_of_submodule_eq h2]
        exact hrow j A

private lemma antitone_colProfile_of_max {n : ℕ} (M : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hmax : ∀ (i j : Fin n),
      Module.finrank ℂ (prefixColSpace M i.1 ⊔ colSpace (M j) : Submodule ℂ (Fin n → ℂ)) ≤
        Module.finrank ℂ (prefixColSpace M (i.1 + 1))) :
    Antitone (colProfile M) := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < n),
      colProfile M ⟨i + 1, hi⟩ ≤ colProfile M ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    intro i hi
    set U := prefixColSpace M i
    set U' := prefixColSpace M (i + 1)
    set C := colSpace (M ⟨i + 1, hi⟩)
    have hUU' : U ≤ U' := prefixColSpace_mono M (Nat.le_succ i)
    have hsucc : prefixColSpace M (i + 2) = U' ⊔ C := prefixColSpace_succ M ⟨i + 1, hi⟩
    have hsub1 := Submodule.finrank_sup_add_finrank_inf_eq U C
    have hsub2 := Submodule.finrank_sup_add_finrank_inf_eq U' C
    have hinf : Module.finrank ℂ (U ⊓ C : Submodule ℂ (Fin n → ℂ)) ≤
        Module.finrank ℂ (U' ⊓ C : Submodule ℂ (Fin n → ℂ)) :=
      Submodule.finrank_mono (inf_le_inf_right C hUU')
    have hsup : Module.finrank ℂ (U ⊔ C : Submodule ℂ (Fin n → ℂ)) ≤ Module.finrank ℂ U' :=
      hmax ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
    have hUleU' : Module.finrank ℂ U ≤ Module.finrank ℂ U' := Submodule.finrank_mono hUU'
    have hU'le : Module.finrank ℂ U' ≤ Module.finrank ℂ (U' ⊔ C : Submodule ℂ (Fin n → ℂ)) :=
      Submodule.finrank_mono le_sup_left
    rw [colProfile_def, colProfile_def, finrank_eq_of_submodule_eq hsucc]
    change Module.finrank ℂ (U' ⊔ C : Submodule ℂ (Fin n → ℂ)) - Module.finrank ℂ U' ≤
      Module.finrank ℂ U' - Module.finrank ℂ U
    omega
  intro a b hab
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b.1 from hab)
  induction k generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    rw [heq]
  | succ k ih =>
    have hb' : a.1 + k < n := by omega
    have h1 : colProfile M b ≤ colProfile M ⟨a.1 + k, hb'⟩ := by
      have hbeq : b = ⟨a.1 + k + 1, by omega⟩ := Fin.ext (by omega)
      rw [hbeq]
      exact hstep (a.1 + k) (by omega)
    exact h1.trans (ih (b := ⟨a.1 + k, hb'⟩) (Fin.mk_le_mk.mpr (Nat.le_add_right a.1 k)) rfl)

/-- Existence of a good basis (Section 4, Lemma `lemma: existance of good basis`): for every
concise tensor `T : CubeTensor n`, a change of basis in the third tensor factor puts `T` into a
good basis. -/
theorem exists_goodBasis_action {n : ℕ} {T : CubeTensor n} (hT : IsConcise T) :
    ∃ g : TensorGroup n, g 0 = 1 ∧ g 1 = 1 ∧ IsInGoodBasis (tensorAction g T) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, rfl, rfl, isInGoodBasis_iff.mpr ⟨?_, ?_, fun h ↦ absurd h (by omega)⟩⟩
    · intro a; exact a.elim0
    · intro a; exact a.elim0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let ℳ := sliceSpan 2 T
  have hdim : Module.finrank ℂ ℳ = n := (isConcise_iff.mp hT).2.2
  let s : Fin n → ℳ := fun j ↦ ⟨slice 2 T j, slice_mem_sliceSpan 2 T j⟩
  have hspan_s : ⊤ ≤ Submodule.span ℂ (Set.range s) := by
    rintro ⟨A, hA⟩ _
    have hmap : (Submodule.span ℂ (Set.range s)).map ℳ.subtype = ℳ := by
      rw [Submodule.map_span, ← Set.range_comp]; exact (sliceSpan_def 2 T).symm
    have : A ∈ (Submodule.span ℂ (Set.range s)).map ℳ.subtype := by rwa [hmap]
    rcases this with ⟨⟨B, hB⟩, hBmem, hBA⟩
    have : (⟨B, hB⟩ : ℳ) = ⟨A, hA⟩ := Subtype.ext hBA
    rwa [← this]
  let bS : Module.Basis (Fin n) ℂ ℳ :=
    basisOfTopLeSpanOfCardEqFinrank s hspan_s (by rw [hdim, Fintype.card_fin])
  obtain ⟨M, hliM, hcolM, hrowM⟩ := exists_good_prefix bS n le_rfl
  let bM : Module.Basis (Fin n) ℂ ℳ :=
    basisOfLinearIndependentOfCardEqFinrank hliM (by rw [hdim, Fintype.card_fin])
  let C : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := (bS.toMatrix bM)ᵀ
      inv := (bM.toMatrix bS)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, bM.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, bS.toMatrix_mul_toMatrix_flip, Matrix.transpose_one] }
  let g : TensorGroup n := ![1, 1, C]
  have hslice : slice 2 (tensorAction g T) = fun i ↦ (M i).1 := by
    funext k
    rw [slice_two_tensorAction]
    have hg0 : (g 0 : Matrix (Fin n) (Fin n) ℂ) = 1 := rfl
    have hg1 : (g 1 : Matrix (Fin n) (Fin n) ℂ) = 1 := rfl
    have hg2 : (g 2 : Matrix (Fin n) (Fin n) ℂ) = (bS.toMatrix bM)ᵀ := rfl
    simp only [hg0, hg1, hg2, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hrep : ∑ c : Fin n, bS.repr (bM k) c • (bS c).1 = (bM k).1 := by
      have h := congrArg Subtype.val (bS.sum_repr (bM k))
      rw [Submodule.coe_sum] at h
      exact h
    have hbM : (bM k).1 = (M k).1 := by simp [bM]
    have hbS : ∀ c : Fin n, (bS c).1 = slice 2 T c := fun c ↦ by simp [bS, s]
    have hmat : ∀ c : Fin n, (bS.toMatrix bM)ᵀ k c = bS.repr (bM k) c := fun c ↦ by
      simp [Matrix.transpose_apply, Module.Basis.toMatrix_apply]
    simp_rw [hmat, ← hbS]
    rw [hrep, hbM]
  refine ⟨g, rfl, rfl, isInGoodBasis_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [tensorColProfile_def, hslice]
    exact antitone_colProfile_of_max (fun i ↦ (M i).1) fun i j ↦ hcolM i (M j)
  · rw [tensorRowProfile_def, hslice]
    have hrow_eq : rowProfile (fun i ↦ (M i).1) = colProfile (fun i ↦ (M i).1ᵀ) := by
      funext i; rw [rowProfile_def, colProfile_def]
      congr 1 <;> exact finrank_eq_of_submodule_eq (prefixRowSpace_eq_prefixColSpace_transpose _ _)
    rw [hrow_eq]
    refine antitone_colProfile_of_max (fun i ↦ (M i).1ᵀ) fun i j ↦ ?_
    have h1 : (prefixColSpace (fun r ↦ (M r).1ᵀ) i.1 ⊔ colSpace (M j).1ᵀ :
        Submodule ℂ (Fin n → ℂ)) = prefixRowSpace (fun r ↦ (M r).1) i.1 ⊔ rowSpace (M j).1 := by
      rw [prefixRowSpace_eq_prefixColSpace_transpose, rowSpace_eq_colSpace_transpose]
    have h2 : prefixColSpace (fun r ↦ (M r).1ᵀ) (i.1 + 1) =
        prefixRowSpace (fun r ↦ (M r).1) (i.1 + 1) :=
      (prefixRowSpace_eq_prefixColSpace_transpose _ _).symm
    rw [finrank_eq_of_submodule_eq h1, finrank_eq_of_submodule_eq h2]
    exact hrowM i (M j)
  · intro hn
    have hrk : (M ⟨0, hn⟩).1.rank = maxRank 2 T := by
      apply le_antisymm (rank_le_maxRank (M ⟨0, hn⟩).2)
      obtain ⟨A, hA, hArk⟩ := exists_mem_sliceSpan_rank_eq_maxRank 2 T
      have h0 := hcolM ⟨0, hn⟩ ⟨A, hA⟩
      have hl : (prefixColSpace (fun j ↦ (M j).1) 0 ⊔ colSpace A :
          Submodule ℂ (Fin n → ℂ)) = colSpace A := by rw [prefixColSpace_zero, bot_sup_eq]
      have hr : prefixColSpace (fun j ↦ (M j).1) 1 = colSpace (M ⟨0, hn⟩).1 := by
        have hs := prefixColSpace_succ (fun j ↦ (M j).1) ⟨0, hn⟩
        simpa [prefixColSpace_zero] using hs
      rw [finrank_eq_of_submodule_eq hl, finrank_eq_of_submodule_eq hr, finrank_colSpace,
        finrank_colSpace] at h0
      exact hArk ▸ h0
    rw [tensorColProfile_apply, tensorRowProfile_apply, hslice, colProfile_zero _ hn,
      rowProfile_zero _ hn, maxRank_tensorAction, hrk]
    exact ⟨rfl, rfl⟩

/-- Every concise tensor `T : CubeTensor n` is isomorphic to a concise tensor in a good basis. -/
theorem exists_areTensorIso_isInGoodBasis {n : ℕ} {T : CubeTensor n} (hT : IsConcise T) :
    ∃ T' : CubeTensor n, AreTensorIso T' T ∧ IsConcise T' ∧ IsInGoodBasis T' := by
  obtain ⟨g, -, -, hgood⟩ := exists_goodBasis_action hT
  exact ⟨tensorAction g T, areTensorIso_iff.mpr ⟨g, rfl⟩, isConcise_tensorAction g hT, hgood⟩

end GoodBasis

/-! ### Support length and profile numerics (Section 5) -/

section ProfileNumerics

/-- Number of indices `i : Fin n` at which `tensorColProfile T i > 0` or `tensorRowProfile T i > 0`.
For a tensor in a good basis, this equals the largest 1-based index `d ≤ n` with `c_d > 0` or
`r_d > 0`. -/
noncomputable def profileSupportLen {n : ℕ} (T : CubeTensor n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    0 < tensorColProfile T i ∨ 0 < tensorRowProfile T i).card

theorem profileSupportLen_def {n : ℕ} (T : CubeTensor n) :
    profileSupportLen T =
      (Finset.univ.filter fun i : Fin n ↦
        0 < tensorColProfile T i ∨ 0 < tensorRowProfile T i).card := by rfl

/-- The profile support length never exceeds the dimension `n`. -/
theorem profileSupportLen_le {n : ℕ} (T : CubeTensor n) : profileSupportLen T ≤ n := by
  rw [profileSupportLen_def]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Fintype.card_fin n)

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.1 < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]

/-- In a good basis, an index `i : Fin n` has positive column or row profile if and only if
`i.1 < profileSupportLen T`. -/
theorem mem_profileSupport_iff_lt {n : ℕ} {T : CubeTensor n} (hgood : IsInGoodBasis T)
    (i : Fin n) :
    (0 < tensorColProfile T i ∨ 0 < tensorRowProfile T i) ↔ i.1 < profileSupportLen T := by
  rcases isInGoodBasis_iff.mp hgood with ⟨hc_anti, hr_anti, -⟩
  set S := Finset.univ.filter fun j : Fin n ↦
    0 < tensorColProfile T j ∨ 0 < tensorRowProfile T j
  have hS : S.card = profileSupportLen T := rfl
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1 + 1) ⊆ S := by
      intro j hj
      have hji : j ≤ i := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rcases hi with hci | hri
      · exact Or.inl (lt_of_lt_of_le hci (hc_anti hji))
      · exact Or.inr (lt_of_lt_of_le hri (hr_anti hji))
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin (Nat.succ_le_of_lt i.2), hS] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      have hij : i ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)
      rcases (Finset.mem_filter.mp hj).2 with hcj | hrj
      · exact hnot (Or.inl (lt_of_lt_of_le hcj (hc_anti hij)))
      · exact hnot (Or.inr (lt_of_lt_of_le hrj (hr_anti hij)))
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_fin (Nat.le_of_lt i.2), hS] at hcard
    omega

/-- In a good basis, the column profile vanishes at every index `i ≥ profileSupportLen T`. -/
theorem tensorColProfile_eq_zero_of_ge_profileSupportLen {n : ℕ} {T : CubeTensor n}
    (hgood : IsInGoodBasis T) {i : Fin n} (hi : profileSupportLen T ≤ i.1) :
    tensorColProfile T i = 0 := by
  have hnot : ¬ (0 < tensorColProfile T i ∨ 0 < tensorRowProfile T i) := by
    rw [mem_profileSupport_iff_lt hgood]; omega
  omega

/-- In a good basis, the row profile vanishes at every index `i ≥ profileSupportLen T`. -/
theorem tensorRowProfile_eq_zero_of_ge_profileSupportLen {n : ℕ} {T : CubeTensor n}
    (hgood : IsInGoodBasis T) {i : Fin n} (hi : profileSupportLen T ≤ i.1) :
    tensorRowProfile T i = 0 := by
  have hnot : ¬ (0 < tensorColProfile T i ∨ 0 < tensorRowProfile T i) := by
    rw [mem_profileSupport_iff_lt hgood]; omega
  omega

/-- In a good basis with positive support length `d`, at least one of `c_{d-1}` or `r_{d-1}` is
positive. -/
theorem profileSupportLen_pos_at_last {n : ℕ} {T : CubeTensor n} (hgood : IsInGoodBasis T)
    (hd : 0 < profileSupportLen T) :
    0 < tensorColProfile T
        ⟨profileSupportLen T - 1, by have := profileSupportLen_le T; omega⟩ ∨
      0 < tensorRowProfile T
        ⟨profileSupportLen T - 1, by have := profileSupportLen_le T; omega⟩ := by
  rw [mem_profileSupport_iff_lt hgood]
  exact Nat.sub_lt hd Nat.zero_lt_one

/-- For a concise tensor in a good basis with `maxRank 2 T < n`, the profile support length is at
least `2`. -/
theorem two_le_profileSupportLen_of_goodBasis {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (hgood : IsInGoodBasis T) (hq : maxRank 2 T < n) :
    2 ≤ profileSupportLen T := by
  by_contra hlt
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  have hsum := sum_tensorColProfile_of_isConcise hT
  have honly : ∑ i : Fin n, tensorColProfile T i = tensorColProfile T ⟨0, hn⟩ := by
    refine Finset.sum_eq_single_of_mem (⟨0, hn⟩ : Fin n) (Finset.mem_univ _) fun i _ hi ↦ ?_
    apply tensorColProfile_eq_zero_of_ge_profileSupportLen hgood
    have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    omega
  rw [honly, ((isInGoodBasis_iff.mp hgood).2.2 hn).1] at hsum
  omega

/-- For a concise tensor in a good basis, the first `profileSupportLen T` slices already span the
entire ambient column space `ℂ^n`. -/
theorem prefixColSpace_profileSupportLen_eq_top {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (hgood : IsInGoodBasis T) :
    prefixColSpace (slice 2 T) (profileSupportLen T) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun, ← sum_colProfile_filter_lt (slice 2 T) (profileSupportLen T)
    (profileSupportLen_le T)]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < profileSupportLen T),
        colProfile (slice 2 T) i = ∑ i : Fin n, tensorColProfile T i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · exact (tensorColProfile_apply T i).symm
    · exact (tensorColProfile_eq_zero_of_ge_profileSupportLen hgood (Nat.le_of_not_lt hi)).symm
  rw [hsum, sum_tensorColProfile_of_isConcise hT]

/-- For a concise tensor in a good basis, the first `profileSupportLen T` slices already span the
entire ambient row space `ℂ^n`. -/
theorem prefixRowSpace_profileSupportLen_eq_top {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (hgood : IsInGoodBasis T) :
    prefixRowSpace (slice 2 T) (profileSupportLen T) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun,
    finrank_eq_of_submodule_eq (prefixRowSpace_eq_prefixColSpace_transpose (slice 2 T) _),
    ← sum_colProfile_filter_lt (fun i ↦ (slice 2 T i)ᵀ) (profileSupportLen T)
      (profileSupportLen_le T)]
  have hrow : ∀ i : Fin n,
      colProfile (fun j ↦ (slice 2 T j)ᵀ) i = tensorRowProfile T i := fun i ↦ by
    rw [tensorRowProfile_apply, rowProfile_def, colProfile_def]
    congr 1 <;>
      exact (finrank_eq_of_submodule_eq (prefixRowSpace_eq_prefixColSpace_transpose _ _)).symm
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < profileSupportLen T),
        colProfile (fun j ↦ (slice 2 T j)ᵀ) i = ∑ i : Fin n, tensorRowProfile T i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · exact hrow i
    · exact (tensorRowProfile_eq_zero_of_ge_profileSupportLen hgood (Nat.le_of_not_lt hi)).symm
  rw [hsum, sum_tensorRowProfile_of_isConcise hT]

private lemma profile_numerics_aux_of_pos {n q d : ℕ} {a b : Fin n → ℕ}
    (ha_anti : Antitone a) (hb_anti : Antitone b) (hq : q < n)
    (ha0 : a ⟨0, Nat.zero_lt_of_lt hq⟩ = q) (hb0 : b ⟨0, Nat.zero_lt_of_lt hq⟩ = q)
    (hsum_a : ∑ i : Fin n, a i = n) (hsum_b : ∑ i : Fin n, b i = n)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (halast : 0 < a ⟨d - 1, by omega⟩)
    (hzero : ∀ i : Fin n, d ≤ i.1 → a i = 0 ∧ b i = 0) :
    d ≤ n - q + 1 ∧ ∑ i : Fin n, a i * b i ≤ n + q * (n - d) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  let z : Fin n := ⟨0, hn⟩
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < i.1 ∧ i.1 < d
  have hI_insert : insert z I = Finset.univ.filter (fun i : Fin n ↦ i.1 < d) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, z, I]
    omega
  have hz_not : z ∉ I := by simp [z, I]
  have hI_card : I.card = d - 1 := by
    have hcard := Finset.card_insert_of_notMem hz_not
    rw [hI_insert, card_filter_lt_fin hdn] at hcard
    omega
  have ha_ge_one : ∀ i ∈ I, 1 ≤ a i := fun i hi ↦ by
    have hi_le : i ≤ ⟨d - 1, by omega⟩ := Fin.mk_le_mk.mpr (by
      have := (Finset.mem_filter.mp hi).2; omega)
    exact Nat.succ_le_of_lt (lt_of_lt_of_le halast (ha_anti hi_le))
  have hb_le_q : ∀ i : Fin n, b i ≤ q := fun i ↦
    (hb_anti (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans_eq hb0
  have hsplit_sum : ∀ f : Fin n → ℕ, (∀ i : Fin n, d ≤ i.1 → f i = 0) →
      ∑ i : Fin n, f i = f z + ∑ i ∈ I, f i := by
    intro f hf0
    have h1 : ∑ i : Fin n, f i = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < d), f i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · exact hf0 i (Nat.le_of_not_lt hi)
    rw [h1, ← hI_insert, Finset.sum_insert hz_not]
  have hsum_aI : q + ∑ i ∈ I, a i = n := by
    have h := hsplit_sum a (fun i hi ↦ (hzero i hi).1)
    rw [hsum_a, show a z = q from ha0] at h
    exact h.symm
  have hsum_bI : q + ∑ i ∈ I, b i = n := by
    have h := hsplit_sum b (fun i hi ↦ (hzero i hi).2)
    rw [hsum_b, show b z = q from hb0] at h
    exact h.symm
  have hd_le : d - 1 ≤ ∑ i ∈ I, a i := by
    calc d - 1 = I.card := hI_card.symm
      _ = ∑ _i ∈ I, 1 := by simp
      _ ≤ ∑ i ∈ I, a i := Finset.sum_le_sum ha_ge_one
  refine ⟨by omega, ?_⟩
  have hprod_split : ∑ i : Fin n, a i * b i = q * q + ∑ i ∈ I, a i * b i := by
    have h := hsplit_sum (fun i ↦ a i * b i) fun i hi ↦ by rw [(hzero i hi).1, zero_mul]
    simpa [show a z = q from ha0, show b z = q from hb0] using h
  have hterm : ∑ i ∈ I, a i * b i ≤ ∑ i ∈ I, b i + (∑ i ∈ I, (a i - 1)) * q := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hai := ha_ge_one i hi
    have hdecomp : a i * b i = b i + (a i - 1) * b i := by
      calc a i * b i = (1 + (a i - 1)) * b i := by rw [Nat.add_sub_cancel' hai]
        _ = b i + (a i - 1) * b i := by rw [add_mul, one_mul]
    rw [hdecomp]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hb_le_q i)) _
  have hsub_sum : ∑ i ∈ I, (a i - 1) + (d - 1) = ∑ i ∈ I, a i := by
    rw [← hI_card, show I.card = ∑ _i ∈ I, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (ha_ge_one i hi)
  rw [hprod_split]
  set Sa1 := ∑ i ∈ I, (a i - 1)
  set Sb := ∑ i ∈ I, b i
  have hstep : q * q + ∑ i ∈ I, a i * b i ≤ q * q + Sb + Sa1 * q := by omega
  refine hstep.trans ?_
  zify [hq.le, hd1, hdn] at hsum_aI hsum_bI hsub_sum ⊢
  nlinarith

/-- Profile-numerics auxiliary lemma (Section 5, Lemma `lem:aux`): for a concise tensor in a good
basis with `q = maxRank 2 T < n` and support length `d`, we have `d ≤ n - q + 1` and
`∑ i, r_i * c_i ≤ n + q * (n - d)`. -/
theorem profile_numerics_aux {n : ℕ} {T : CubeTensor n} (hT : IsConcise T)
    (hgood : IsInGoodBasis T) (hq : maxRank 2 T < n) {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hlast : 0 < tensorColProfile T ⟨d - 1, by omega⟩ ∨ 0 < tensorRowProfile T ⟨d - 1, by omega⟩)
    (hzero : ∀ i : Fin n, d ≤ i.1 → tensorColProfile T i = 0 ∧ tensorRowProfile T i = 0) :
    d ≤ n - maxRank 2 T + 1 ∧
      ∑ i : Fin n, tensorRowProfile T i * tensorColProfile T i ≤
        n + maxRank 2 T * (n - d) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  rcases isInGoodBasis_iff.mp hgood with ⟨hc_anti, hr_anti, h0⟩
  rcases h0 hn with ⟨hc0, hr0⟩
  have hsum_c := sum_tensorColProfile_of_isConcise hT
  have hsum_r := sum_tensorRowProfile_of_isConcise hT
  rcases hlast with hclast | hrlast
  · have h := profile_numerics_aux_of_pos hc_anti hr_anti hq hc0 hr0 hsum_c hsum_r hd1 hdn hclast
      hzero
    refine ⟨h.1, ?_⟩
    simpa only [mul_comm] using h.2
  · exact profile_numerics_aux_of_pos hr_anti hc_anti hq hr0 hc0 hsum_r hsum_c hd1 hdn hrlast
      fun i hi ↦ (hzero i hi).symm

/-- Arithmetic combination yielding the stabilizer-dimension bound from the good-basis bound and
the profile-numerics inequalities (Section 5). -/
theorem stabDim_bound_of_goodBasis_bound {n q d sumRC s : ℕ}
    (hq2 : 2 ≤ q) (hqn : q < n) (hd : d ≤ n - q + 1) (hsum : sumRC ≤ n + q * (n - d))
    (hs : s ≤ n * d + sumRC - (q - 1)) :
    s ≤ n ^ 2 + 1 - (q - 2) * (n - q) := by
  have hdn : d ≤ n := by omega
  have hbound : (q - 2) * (n - q) ≤ n ^ 2 + 1 := by
    have h1 : q - 2 ≤ n := by omega
    have h2 : n - q ≤ n := Nat.sub_le n q
    calc (q - 2) * (n - q) ≤ n * n := Nat.mul_le_mul h1 h2
      _ = n ^ 2 := (sq n).symm
      _ ≤ n ^ 2 + 1 := Nat.le_succ _
  refine hs.trans (Nat.sub_le_iff_le_add.mpr ?_)
  zify [hq2, hqn.le, hdn, hbound, show 1 ≤ q by omega] at hd hsum ⊢
  nlinarith

end ProfileNumerics

end Papers.arxiv_2609_17280
