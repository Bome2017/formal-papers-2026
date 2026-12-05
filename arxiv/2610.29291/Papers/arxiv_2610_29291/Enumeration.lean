module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.WideStructure
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Data.Nat.Choose.Sum

/-!
# Enumeration of Latin Tableaux via Permanents

Formalization of Lemma 4.1, Theorem 4.2 (`thm:main`), and Corollary 4.3 (Shao–Wei rectangle and
square specializations) from Section 4 of Daugherty et al. (`arXiv:2610.29291`).

## Main declarations

- `Papers.arxiv_2610_29291.IsSubPermMat`: `(0, 1)`-matrices in `S_{ℓ × m}(t)` with a `1` in
  each of the first `t` rows, zeros below, and at most one `1` per column.
- `Papers.arxiv_2610_29291.shapeMatrix`: the shape `(0, 1)`-matrix `J_λ`.
- `Papers.arxiv_2610_29291.rowPermanent`: the `k`-row permanent `per_k(A)`.
- `Papers.arxiv_2610_29291.rowPermanent_eq_permanent`: for square `n × n` matrices,
  `rowPermanent n le_rfl A = Matrix.permanent A`.
- `Papers.arxiv_2610_29291.latinTableauEquivMatrixSeq`: **Lemma 4.1**, bijection between
  `LatinTableau lam` and sequences of sub-permutation matrices summing to `shapeMatrix lam`.
- `Papers.arxiv_2610_29291.ltCount_eq_sum_submatrix_permanent`: **Theorem 4.2** (`thm:main`),
  inclusion–exclusion permanent formula for `ltCount lam`.
- `Papers.arxiv_2610_29291.ltCount_rect_eq_shao_wei`,
  `Papers.arxiv_2610_29291.ltCount_square_eq_shao_wei`: **Corollary 4.3**, rectangle and
  square (Shao–Wei) specializations.

## Source correspondence

Corresponds to Section 4 of Daugherty et al. (`arXiv:2610.29291`).
-/

@[expose] public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset Nat
open YoungDiagram (LatinTableau ltCount ltCount_def)

/-! ### Sub-Permutation Matrices, Shape Matrix, and `k`-Row Permanent -/

/-- A `(0, 1)`-matrix `M : Matrix (Fin ℓ) (Fin m) (Fin 2)` belongs to `S_{ℓ × m}(t)`
(`IsSubPermMat t M`) if each column has at most one `1`, the first `t` rows each contain
a `1` and at most one `1`, and rows `t ≤ i` are identically `0`. -/
structure IsSubPermMat {ℓ m : ℕ} (t : ℕ) (M : Matrix (Fin ℓ) (Fin m) (Fin 2)) : Prop where
  /-- Each row has at most one `1`. -/
  row_inj : ∀ i j₁ j₂, M i j₁ = 1 → M i j₂ = 1 → j₁ = j₂
  /-- Each column has at most one `1`. -/
  col_inj : ∀ j i₁ i₂, M i₁ j = 1 → M i₂ j = 1 → i₁ = i₂
  /-- Rows `i < t` contain a `1`. -/
  row_has_one : ∀ i : Fin ℓ, i.val < t → ∃ j : Fin m, M i j = 1
  /-- Rows `t ≤ i` are zero. -/
  row_zero_of_le : ∀ i : Fin ℓ, t ≤ i.val → ∀ j : Fin m, M i j = 0

/-- Decidability instance for `IsSubPermMat t M`. -/
noncomputable instance instDecidableIsSubPermMat {ℓ m : ℕ} (t : ℕ)
    (M : Matrix (Fin ℓ) (Fin m) (Fin 2)) : Decidable (IsSubPermMat t M) := by
  classical
  exact decidable_of_iff
    ((∀ i j₁ j₂, M i j₁ = 1 → M i j₂ = 1 → j₁ = j₂) ∧
      (∀ j i₁ i₂, M i₁ j = 1 → M i₂ j = 1 → i₁ = i₂) ∧
      (∀ i : Fin ℓ, i.val < t → ∃ j : Fin m, M i j = 1) ∧
      (∀ i : Fin ℓ, t ≤ i.val → ∀ j : Fin m, M i j = 0))
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
     fun h ↦ ⟨h.row_inj, h.col_inj, h.row_has_one, h.row_zero_of_le⟩⟩

/-- Every `M` in `S_{ℓ × m}(t)` with `t ≤ ℓ` has total entry sum `t` (over `ℕ`). -/
theorem sum_isSubPermMat {ℓ m t : ℕ} (ht : t ≤ ℓ) {M : Matrix (Fin ℓ) (Fin m) (Fin 2)}
    (hM : IsSubPermMat t M) : (∑ i : Fin ℓ, ∑ j : Fin m, (M i j).val) = t := by
  have hrow_sum : ∀ i : Fin ℓ, (∑ j : Fin m, (M i j).val) = if i.val < t then 1 else 0 :=
    fun i ↦ by
      by_cases hi : i.val < t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        obtain ⟨j₀, hj₀⟩ := hM.row_has_one i hi
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          have hj_le := (M i j).isLt
          by_contra h0
          have h1 : M i j = 1 := Fin.ext (by omega)
          exact hne (hM.row_inj i j j₀ h1 hj₀)
        · intro hm
          exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [hM.row_zero_of_le i (Nat.not_lt.mp hi) j]; rfl
  simp_rw [hrow_sum]
  rw [Finset.sum_boole, Nat.cast_id]
  have hcard : (Finset.univ.filter fun i : Fin ℓ ↦ i.val < t) =
      (Finset.range t).attach.image fun x ↦ ⟨x.val, (Finset.mem_range.mp x.2).trans_le ht⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    exact ⟨fun hi ↦ ⟨i.val, Finset.mem_range.mpr hi, rfl⟩,
      fun ⟨a, ha, heq⟩ ↦ heq ▸ Finset.mem_range.mp ha⟩
  rw [hcard, Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (congrArg Fin.val h),
    Finset.card_attach, Finset.card_range]

/-- The `ℓ × m` `(0, 1)`-matrix `J_λ` of `lam`, with `1` at `(i, j) ∈ lam` and `0` elsewhere. -/
def shapeMatrix (lam : YoungDiagram) :
    Matrix (Fin (lam.colLen 0)) (Fin (lam.rowLen 0)) (Fin 2) :=
  fun i j ↦ if (i.val, j.val) ∈ lam then 1 else 0

/-- Entry `(i, j)` of `shapeMatrix lam` is `1` inside `lam` and `0` outside. -/
@[simp]
theorem shapeMatrix_apply (lam : YoungDiagram) (i : Fin (lam.colLen 0))
    (j : Fin (lam.rowLen 0)) :
    shapeMatrix lam i j = if (i.val, j.val) ∈ lam then 1 else 0 := rfl

/-- The `k`-row permanent `per_k(A)` of a matrix `A : Matrix (Fin ℓ) (Fin m) R` (for `k ≤ ℓ`),
summing `∏ i : Fin k, A (Fin.castLE hk i) (f i)` over all `k`-permutations `f : Fin k ↪ Fin m`. -/
noncomputable def rowPermanent {R : Type*} [CommSemiring R] {ℓ m : ℕ} (k : ℕ) (hk : k ≤ ℓ)
    (A : Matrix (Fin ℓ) (Fin m) R) : R :=
  ∑ f : Fin k ↪ Fin m, ∏ i : Fin k, A (Fin.castLE hk i) (f i)

/-- Definitional unfolding of `rowPermanent k hk A`. -/
theorem rowPermanent_def {R : Type*} [CommSemiring R] {ℓ m : ℕ} (k : ℕ) (hk : k ≤ ℓ)
    (A : Matrix (Fin ℓ) (Fin m) R) :
    rowPermanent k hk A = ∑ f : Fin k ↪ Fin m, ∏ i : Fin k, A (Fin.castLE hk i) (f i) :=
  rfl

/-- For a square `n × n` matrix `A`, `rowPermanent n le_rfl A = Matrix.permanent A`. -/
theorem rowPermanent_eq_permanent {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    rowPermanent n le_rfl A = Matrix.permanent A := by
  classical
  let e : (Fin n ↪ Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun f ↦ Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨f.injective, rfl⟩)
      invFun := fun σ ↦ σ.toEmbedding
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun σ ↦ by ext x; rfl }
  rw [rowPermanent, Matrix.permanent]
  have h1 : (∑ f : Fin n ↪ Fin n, ∏ i : Fin n, A (Fin.castLE le_rfl i) (f i)) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i) :=
    Fintype.sum_equiv e _ _ fun f ↦ Fintype.prod_congr _ _ fun i ↦ rfl
  have h2 : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A (σ i) i := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    simp
  exact h1.trans h2

/-- Convert a `Fin 2`-valued matrix to a `ℕ`-valued `(0, 1)`-matrix. -/
def toNatMat {ℓ m : ℕ} (A : Matrix (Fin ℓ) (Fin m) (Fin 2)) : Matrix (Fin ℓ) (Fin m) ℕ :=
  A.map Fin.val

/-- Entry `(i, j)` of `toNatMat A` is `(A i j).val`. -/
@[simp]
theorem toNatMat_apply {ℓ m : ℕ} (A : Matrix (Fin ℓ) (Fin m) (Fin 2)) (i : Fin ℓ) (j : Fin m) :
    toNatMat A i j = (A i j).val := rfl

/-- For a `(0, 1)`-matrix `A` and `k ≤ ℓ`, `rowPermanent k hk (toNatMat A)` counts the number of
matrices `M` in `S_{ℓ × m}(k)` with `∀ i j, (M i j).val ≤ (A i j).val`. -/
theorem card_subPermMat_le_eq_rowPermanent {ℓ m k : ℕ} (hk : k ≤ ℓ)
    (A : Matrix (Fin ℓ) (Fin m) (Fin 2)) :
    (Finset.univ.filter fun M : Matrix (Fin ℓ) (Fin m) (Fin 2) ↦
        IsSubPermMat k M ∧ ∀ i j, (M i j).val ≤ (A i j).val).card =
      rowPermanent k hk (toNatMat A) := by
  classical
  let E := Finset.univ.filter fun f : Fin k ↪ Fin m ↦
    (∏ i : Fin k, toNatMat A (Fin.castLE hk i) (f i)) = 1
  have hprod_boole : rowPermanent k hk (toNatMat A) = E.card := by
    rw [rowPermanent, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hle1 : ∏ i : Fin k, toNatMat A (Fin.castLE hk i) (f i) ≤ 1 :=
      Finset.prod_le_one fun i _ ↦ by
        rw [toNatMat_apply]
        have := (A (Fin.castLE hk i) (f i)).isLt
        omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [hprod_boole]
  refine Finset.card_bij
    (fun (M : Matrix (Fin ℓ) (Fin m) (Fin 2)) hM ↦
      ({ toFun := fun i ↦ Classical.choose ((Finset.mem_filter.mp hM).2.1.row_has_one
            (Fin.castLE hk i) i.isLt)
         inj' := fun a b heq ↦ by
            have ha := Classical.choose_spec ((Finset.mem_filter.mp hM).2.1.row_has_one
              (Fin.castLE hk a) a.isLt)
            have hb := Classical.choose_spec ((Finset.mem_filter.mp hM).2.1.row_has_one
              (Fin.castLE hk b) b.isLt)
            have heq' : Classical.choose ((Finset.mem_filter.mp hM).2.1.row_has_one
                (Fin.castLE hk a) a.isLt) =
                Classical.choose ((Finset.mem_filter.mp hM).2.1.row_has_one
                  (Fin.castLE hk b) b.isLt) := heq
            rw [heq'] at ha
            have hcol := (Finset.mem_filter.mp hM).2.1.col_inj _ _ _ ha hb
            exact Fin.ext (congrArg (Fin.val : Fin ℓ → ℕ) hcol) } :
        Fin k ↪ Fin m))
    (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ heq ↦ ?_) (fun f hf ↦ ?_)
  · let hM' := Finset.mem_filter.mp hM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.prod_eq_one fun i _ ↦ ?_⟩
    change toNatMat A (Fin.castLE hk i)
      (Classical.choose (hM'.2.1.row_has_one (Fin.castLE hk i) i.isLt)) = 1
    set j := Classical.choose (hM'.2.1.row_has_one (Fin.castLE hk i) i.isLt)
    have hj1 := Classical.choose_spec (hM'.2.1.row_has_one (Fin.castLE hk i) i.isLt)
    have hle_i := hM'.2.2 (Fin.castLE hk i) j
    have hA_le := (A (Fin.castLE hk i) j).isLt
    rw [hj1] at hle_i
    rw [toNatMat_apply]
    change 1 ≤ (A (Fin.castLE hk i) j).val at hle_i
    omega
  · rcases Finset.mem_filter.mp hM₁ with ⟨_, hsp₁, _⟩
    rcases Finset.mem_filter.mp hM₂ with ⟨_, hsp₂, _⟩
    ext i j
    by_cases hi : i.val < k
    · let i' : Fin k := ⟨i.val, hi⟩
      have hcast : Fin.castLE hk i' = i := Fin.ext rfl
      have h1 := Classical.choose_spec (hsp₁.row_has_one (Fin.castLE hk i') i'.isLt)
      have h2 := Classical.choose_spec (hsp₂.row_has_one (Fin.castLE hk i') i'.isLt)
      have hf_eq : Classical.choose (hsp₁.row_has_one (Fin.castLE hk i') i'.isLt) =
          Classical.choose (hsp₂.row_has_one (Fin.castLE hk i') i'.isLt) :=
        DFunLike.congr_fun heq i'
      rw [← hcast]
      by_cases hj : j = Classical.choose (hsp₁.row_has_one (Fin.castLE hk i') i'.isLt)
      · subst hj
        rw [h1, hf_eq, h2]
      · have hzero₁ : M₁ (Fin.castLE hk i') j = 0 := by
          have := (M₁ (Fin.castLE hk i') j).isLt
          by_contra h0
          have h1' : M₁ (Fin.castLE hk i') j = 1 := Fin.ext (by omega)
          exact hj (hsp₁.row_inj _ j _ h1' h1)
        have hzero₂ : M₂ (Fin.castLE hk i') j = 0 := by
          have := (M₂ (Fin.castLE hk i') j).isLt
          by_contra h0
          have h2' : M₂ (Fin.castLE hk i') j = 1 := Fin.ext (by omega)
          have hj' : j ≠ Classical.choose (hsp₂.row_has_one (Fin.castLE hk i') i'.isLt) :=
            fun he ↦ hj (he.trans hf_eq.symm)
          exact hj' (hsp₂.row_inj _ j _ h2' h2)
        rw [hzero₁, hzero₂]
    · rw [hsp₁.row_zero_of_le i (Nat.not_lt.mp hi) j,
        hsp₂.row_zero_of_le i (Nat.not_lt.mp hi) j]
  · rcases Finset.mem_filter.mp hf with ⟨_, hf_prod⟩
    have hf_one : ∀ i : Fin k, A (Fin.castLE hk i) (f i) = 1 := fun i ↦ by
      by_contra hne
      have h0 : toNatMat A (Fin.castLE hk i) (f i) = 0 := by
        rw [toNatMat_apply]
        have := (A (Fin.castLE hk i) (f i)).isLt
        have hne1 : (A (Fin.castLE hk i) (f i)).val ≠ 1 := fun h1 ↦
          hne (Fin.ext h1)
        omega
      have hp0 := Finset.prod_eq_zero (f := fun i : Fin k ↦ toNatMat A (Fin.castLE hk i) (f i))
        (Finset.mem_univ i) h0
      rw [hp0] at hf_prod
      omega
    let M : Matrix (Fin ℓ) (Fin m) (Fin 2) := fun i j ↦
      if hi : i.val < k then if j = f ⟨i.val, hi⟩ then 1 else 0 else 0
    have hM_sp : IsSubPermMat k M := by
      refine ⟨fun i j₁ j₂ h₁ h₂ ↦ ?_, fun j i₁ i₂ h₁ h₂ ↦ ?_,
        fun i hi ↦ ?_, fun i hi j ↦ ?_⟩
      · dsimp [M] at h₁ h₂
        split_ifs at h₁ <;> try exact absurd h₁ (by decide)
        split_ifs at h₂ <;> try exact absurd h₂ (by decide)
        subst_vars; rfl
      · dsimp [M] at h₁ h₂
        split_ifs at h₁ with h1a h1b <;> try exact absurd h₁ (by decide)
        split_ifs at h₂ with h2a h2b <;> try exact absurd h₂ (by decide)
        have heq_fin := f.injective (h1b.symm.trans h2b)
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq_fin)
      · exact ⟨f ⟨i.val, hi⟩, by simp [M, hi]⟩
      · simp [M, Nat.not_lt.mpr hi]
    have hM_le : ∀ i j, (M i j).val ≤ (A i j).val := fun i j ↦ by
      dsimp [M]
      split_ifs with hi hj
      · subst hj
        have hA_eq : A i (f ⟨i.val, hi⟩) = A (Fin.castLE hk ⟨i.val, hi⟩) (f ⟨i.val, hi⟩) := rfl
        rw [hA_eq, hf_one ⟨i.val, hi⟩]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_sp, hM_le⟩, ?_⟩
    ext i
    have hspec := Classical.choose_spec (hM_sp.row_has_one (Fin.castLE hk i) i.isLt)
    have hM_app : M (Fin.castLE hk i)
        (Classical.choose (hM_sp.row_has_one (Fin.castLE hk i) i.isLt)) =
        if Classical.choose (hM_sp.row_has_one (Fin.castLE hk i) i.isLt) = f i
        then 1 else 0 := by
      have h_lt : ↑(Fin.castLE hk i) < k := i.isLt
      have hf_eq : ∀ p : ↑(Fin.castLE hk i) < k, f ⟨↑(Fin.castLE hk i), p⟩ = f i :=
        fun _ ↦ congrArg f (Fin.ext rfl)
      change (if hi : ↑(Fin.castLE hk i) < k then
        if Classical.choose (hM_sp.row_has_one (Fin.castLE hk i) i.isLt) =
            f ⟨↑(Fin.castLE hk i), hi⟩ then 1 else 0 else 0) = _
      simp only [h_lt, ↓reduceDIte, hf_eq]
    rw [hM_app] at hspec
    by_contra hne
    have hne' : Classical.choose (hM_sp.row_has_one (Fin.castLE hk i) i.isLt) ≠ f i :=
      fun h ↦ hne (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne'] at hspec
    exact absurd hspec (by decide)

/-! ### Lemma 4.1: Bijection with Sub-Permutation Matrix Sequences -/

/-- The type of valid matrix sequences `(M_1, ..., M_{λ_1})` for `lam`: each `M_s ∈ S(colLen s)`,
entrywise `≤ shapeMatrix lam`, and with `∑ s, (M s i j).val = (shapeMatrix lam i j).val`. -/
def LatinMatrixSeq (lam : YoungDiagram) : Type :=
  { M : Fin (lam.rowLen 0) → Matrix (Fin (lam.colLen 0)) (Fin (lam.rowLen 0)) (Fin 2) //
    (∀ s, IsSubPermMat (lam.colLen s.val) (M s)) ∧
    (∀ s i j, (M s i j).val ≤ (shapeMatrix lam i j).val) ∧
    (∀ i j, (∑ s : Fin (lam.rowLen 0), (M s i j).val) = (shapeMatrix lam i j).val) }

/-- `Fintype` instance for `LatinMatrixSeq lam`. -/
noncomputable instance LatinMatrixSeq.instFintype (lam : YoungDiagram) :
    Fintype (LatinMatrixSeq lam) := by
  classical
  exact Subtype.fintype _

/-- Every cell `(i, j) ∈ lam` has a unique `s` with `M.val s ⟨i, _⟩ ⟨j, _⟩ = 1`. -/
lemma existsUnique_seq_one {lam : YoungDiagram} (M : LatinMatrixSeq lam)
    {i j : ℕ} (h : (i, j) ∈ lam) :
    ∃! s : Fin (lam.rowLen 0),
      M.val s ⟨i, YoungDiagram.lt_colLen_zero_of_mem h⟩
        ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
          (lam.rowLen_anti 0 i i.zero_le)⟩ = 1 := by
  classical
  let i' : Fin (lam.colLen 0) := ⟨i, YoungDiagram.lt_colLen_zero_of_mem h⟩
  let j' : Fin (lam.rowLen 0) :=
    ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (lam.rowLen_anti 0 i i.zero_le)⟩
  have hsum : (∑ s : Fin (lam.rowLen 0), (M.val s i' j').val) = 1 := by
    have hs := M.2.2.2 i' j'
    rwa [shapeMatrix_apply, ite_eq_left_iff.mpr fun hm ↦ absurd h hm] at hs
  have hex : ∃ s : Fin (lam.rowLen 0), M.val s i' j' = 1 := by
    by_contra hno
    push Not at hno
    have hz : ∀ s : Fin (lam.rowLen 0), (M.val s i' j').val = 0 := fun s ↦ by
      have := (M.val s i' j').isLt
      have hne1 : (M.val s i' j').val ≠ 1 := fun h1 ↦ hno s (Fin.ext h1)
      omega
    simp [hz] at hsum
  obtain ⟨s₀, hs₀⟩ := hex
  refine ⟨s₀, hs₀, fun s hs ↦ ?_⟩
  by_contra hne
  have hle : (M.val s i' j').val + (M.val s₀ i' j').val ≤
      ∑ s' : Fin (lam.rowLen 0), (M.val s' i' j').val := by
    calc (M.val s i' j').val + (M.val s₀ i' j').val
        = ∑ s' ∈ ({s, s₀} : Finset (Fin (lam.rowLen 0))), (M.val s' i' j').val :=
          (Finset.sum_pair (f := fun s' ↦ (M.val s' i' j').val) hne).symm
      _ ≤ ∑ s' : Fin (lam.rowLen 0), (M.val s' i' j').val :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [hs, hs₀, hsum] at hle
  omega

/-- Cell value recovered from a matrix sequence `M : LatinMatrixSeq lam`. -/
noncomputable def seqCellVal {lam : YoungDiagram} (M : LatinMatrixSeq lam)
    (i j : ℕ) : ℕ := by
  classical
  exact if h : (i, j) ∈ lam then
    (Classical.choose (existsUnique_seq_one M h).exists).val + 1
  else 0

/-- Outside `lam`, `seqCellVal M i j` evaluates to `0`. -/
lemma seqCellVal_of_notMem {lam : YoungDiagram} (M : LatinMatrixSeq lam) {i j : ℕ}
    (h : (i, j) ∉ lam) : seqCellVal M i j = 0 := by
  classical
  simp only [seqCellVal, h, ↓reduceDIte]

/-- Specification of `seqCellVal M i j` at `(i, j) ∈ lam` via the unique matrix index `s`. -/
lemma seqCellVal_spec {lam : YoungDiagram} (M : LatinMatrixSeq lam) {i j : ℕ}
    (h : (i, j) ∈ lam) :
    ∃ s : Fin (lam.rowLen 0), seqCellVal M i j = s.val + 1 ∧
      M.val s ⟨i, YoungDiagram.lt_colLen_zero_of_mem h⟩
        ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
          (lam.rowLen_anti 0 i i.zero_le)⟩ = 1 := by
  classical
  refine ⟨Classical.choose (existsUnique_seq_one M h).exists, ?_, ?_⟩
  · simp only [seqCellVal, h, ↓reduceDIte]
  · exact Classical.choose_spec (existsUnique_seq_one M h).exists

/-- For `(i, j) ∈ lam`, `seqCellVal M i j = s.val + 1` iff `M.val s ⟨i, _⟩ ⟨j, _⟩ = 1`. -/
lemma seqCellVal_eq_succ_iff {lam : YoungDiagram} (M : LatinMatrixSeq lam) {i j : ℕ}
    (h : (i, j) ∈ lam) (s : Fin (lam.rowLen 0)) :
    seqCellVal M i j = s.val + 1 ↔
      M.val s ⟨i, YoungDiagram.lt_colLen_zero_of_mem h⟩
        ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
          (lam.rowLen_anti 0 i i.zero_le)⟩ = 1 := by
  obtain ⟨s₀, hval, hs₀⟩ := seqCellVal_spec M h
  constructor
  · intro heq
    have hs_eq : s = s₀ := Fin.ext (by omega)
    exact hs_eq ▸ hs₀
  · intro hs
    have hs_eq : s = s₀ := (existsUnique_seq_one M h).unique hs hs₀
    exact hs_eq ▸ hval

/-- Map a `LatinTableau lam` to its indicator matrix sequence in `LatinMatrixSeq lam`. -/
noncomputable def tableauToMatrixSeq (lam : YoungDiagram)
    (T : LatinTableau lam) : LatinMatrixSeq lam :=
  ⟨fun s i j ↦ if T.val i.val j.val = s.val + 1 then 1 else 0, by
    classical
    refine ⟨fun s ↦ ?_, fun s i j ↦ ?_, ?_⟩
    · refine ⟨fun i j₁ j₂ h₁ h₂ ↦ ?_,
        fun j i₁ i₂ h₁ h₂ ↦ ?_,
        fun i hi ↦ ?_,
        fun i hi j ↦ ?_⟩
      · dsimp only at h₁ h₂
        split_ifs at h₁ with hc₁ <;> try exact absurd h₁ (by decide)
        split_ifs at h₂ with hc₂ <;> try exact absurd h₂ (by decide)
        have hm₁ : (i.val, j₁.val) ∈ lam := by
          by_contra hnot
          rw [T.val_eq_zero_of_notMem _ _ hnot] at hc₁
          omega
        have hm₂ : (i.val, j₂.val) ∈ lam := by
          by_contra hnot
          rw [T.val_eq_zero_of_notMem _ _ hnot] at hc₂
          omega
        exact Fin.ext (T.row_injOn i.val hm₁ hm₂ (hc₁.trans hc₂.symm))
      · dsimp only at h₁ h₂
        split_ifs at h₁ with hc₁ <;> try exact absurd h₁ (by decide)
        split_ifs at h₂ with hc₂ <;> try exact absurd h₂ (by decide)
        have hm₁ : (i₁.val, j.val) ∈ lam := by
          by_contra hnot
          rw [T.val_eq_zero_of_notMem _ _ hnot] at hc₁
          omega
        have hm₂ : (i₂.val, j.val) ∈ lam := by
          by_contra hnot
          rw [T.val_eq_zero_of_notMem _ _ hnot] at hc₂
          omega
        exact Fin.ext (T.col_injOn j.val hm₁ hm₂ (hc₁.trans hc₂.symm))
      · let occ := lam.cells.filter fun c ↦ T.val c.1 c.2 = s.val + 1
        have hocc_card : occ.card = lam.colLen s.val := by
          have hc := T.count_eq (s.val + 1) (Nat.succ_pos s.val)
          rwa [Nat.add_sub_cancel, YoungDiagram.rowLen_transpose] at hc
        have hinj : Set.InjOn Prod.fst (occ : Set (ℕ × ℕ)) := by
          intro c₁ hc₁ c₂ hc₂ heq
          rw [Finset.mem_coe] at hc₁ hc₂
          rcases Finset.mem_filter.mp hc₁ with ⟨hm₁, hv₁⟩
          rcases Finset.mem_filter.mp hc₂ with ⟨hm₂, hv₂⟩
          rw [YoungDiagram.mem_cells] at hm₁ hm₂
          rcases c₁ with ⟨a₁, b₁⟩; rcases c₂ with ⟨a₂, b₂⟩
          dsimp at heq
          subst heq
          exact Prod.ext rfl (T.row_injOn a₁ hm₁ hm₂ (hv₁.trans hv₂.symm))
        have hsub : occ.image Prod.fst ⊆ Finset.range (lam.colLen s.val) := by
          intro r hr
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
          rcases Finset.mem_filter.mp hc with ⟨hc_lam, hc_val⟩
          rw [YoungDiagram.mem_cells] at hc_lam
          have hIcc := T.val_mem_Icc_rowLen hc_lam
          have hle := (Finset.mem_Icc.mp hIcc).2
          rw [hc_val] at hle
          exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr hle))
        have himg_eq : occ.image Prod.fst = Finset.range (lam.colLen s.val) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_image_of_injOn hinj, hocc_card, Finset.card_range])
        have hi_mem : i.val ∈ occ.image Prod.fst := by
          rw [himg_eq]; exact Finset.mem_range.mpr hi
        obtain ⟨c, hc, hcfst⟩ := Finset.mem_image.mp hi_mem
        rcases Finset.mem_filter.mp hc with ⟨hc_lam, hc_val⟩
        rw [YoungDiagram.mem_cells] at hc_lam
        have hcm : c.2 < lam.rowLen 0 :=
          (YoungDiagram.mem_iff_lt_rowLen.mp hc_lam).trans_le (lam.rowLen_anti 0 c.1 c.1.zero_le)
        refine ⟨⟨c.2, hcm⟩, ?_⟩
        rcases c with ⟨a, b⟩
        dsimp at hcfst hc_val ⊢
        subst hcfst
        simp [hc_val]
      · dsimp only
        by_cases hm : (i.val, j.val) ∈ lam
        · have hIcc := T.val_mem_Icc_rowLen hm
          have hle := (Finset.mem_Icc.mp hIcc).2
          have hnot_lt : ¬ s.val < lam.rowLen i.val := fun hs ↦
            (Nat.not_lt.mpr hi)
              (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hs))
          have hne : T.val i.val j.val ≠ s.val + 1 := by omega
          simp [hne]
        · have h0 := T.val_eq_zero_of_notMem i.val j.val hm
          simp [h0]
    · dsimp only
      by_cases hm : (i.val, j.val) ∈ lam
      · simp only [shapeMatrix_apply, hm, ↓reduceIte]
        split_ifs <;> decide
      · have h0 := T.val_eq_zero_of_notMem i.val j.val hm
        simp [shapeMatrix_apply, hm, h0]
    · intro i j
      dsimp only
      by_cases hm : (i.val, j.val) ∈ lam
      · simp only [shapeMatrix_apply, hm, ↓reduceIte]
        have hIcc := T.val_mem_Icc_rowLen hm
        have hle_row0 := lam.rowLen_anti 0 i.val i.val.zero_le
        rcases Finset.mem_Icc.mp hIcc with ⟨hpos, hle⟩
        have hs_lt : T.val i.val j.val - 1 < lam.rowLen 0 := by omega
        rw [Finset.sum_eq_single ⟨T.val i.val j.val - 1, hs_lt⟩]
        · simp [Nat.sub_add_cancel hpos]
        · intro b _ hb
          have hne : T.val i.val j.val ≠ b.val + 1 := fun hEq ↦
            hb (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · have h0 := T.val_eq_zero_of_notMem i.val j.val hm
        simp [shapeMatrix_apply, hm, h0]⟩

/-- Reconstruct a `LatinTableau lam` from a matrix sequence in `LatinMatrixSeq lam`. -/
noncomputable def matrixSeqToTableau (lam : YoungDiagram)
    (M : LatinMatrixSeq lam) : LatinTableau lam :=
  LatinTableau.mkOfRowIcc (seqCellVal M)
    (fun _ _ hij ↦ seqCellVal_of_notMem M hij)
    (fun i j hij ↦ by
      obtain ⟨s, hval, hs⟩ := seqCellVal_spec M hij
      let i' : Fin (lam.colLen 0) := ⟨i, YoungDiagram.lt_colLen_zero_of_mem hij⟩
      let j' : Fin (lam.rowLen 0) :=
        ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hij).trans_le (lam.rowLen_anti 0 i i.zero_le)⟩
      have hlt_col : i < lam.colLen s.val := by
        by_contra! hge
        have hz := (M.2.1 s).row_zero_of_le i' hge j'
        rw [hz] at hs
        exact absurd hs (by decide)
      have hlt_row : s.val < lam.rowLen i :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt_col)
      rw [hval]
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hlt_row⟩)
    (fun i _ hj₁ _ hj₂ heq ↦ by
      obtain ⟨s, hval₁, hs₁⟩ := seqCellVal_spec M hj₁
      have hs₂ := (seqCellVal_eq_succ_iff M hj₂ s).mp (heq.symm.trans hval₁)
      let i' : Fin (lam.colLen 0) := ⟨i, YoungDiagram.lt_colLen_zero_of_mem hj₁⟩
      exact congrArg Fin.val ((M.2.1 s).row_inj i' _ _ hs₁ hs₂))
    (fun _ _ hi₁ _ hi₂ heq ↦ by
      obtain ⟨s, hval₁, hs₁⟩ := seqCellVal_spec M hi₁
      have hs₂ := (seqCellVal_eq_succ_iff M hi₂ s).mp (heq.symm.trans hval₁)
      have hj_eq : (⟨_, (YoungDiagram.mem_iff_lt_rowLen.mp hi₁).trans_le
          (lam.rowLen_anti 0 _ (Nat.zero_le _))⟩ : Fin (lam.rowLen 0)) =
          ⟨_, (YoungDiagram.mem_iff_lt_rowLen.mp hi₂).trans_le
            (lam.rowLen_anti 0 _ (Nat.zero_le _))⟩ := Fin.ext rfl
      rw [← hj_eq] at hs₂
      exact congrArg Fin.val ((M.2.1 s).col_inj _ _ _ hs₁ hs₂))

/-- Entrywise evaluation of `matrixSeqToTableau lam M` agrees with `seqCellVal M`. -/
theorem matrixSeqToTableau_val (lam : YoungDiagram) (M : LatinMatrixSeq lam) (i j : ℕ) :
    (matrixSeqToTableau lam M).val i j = seqCellVal M i j :=
  LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j

/-- Entry `(i, j)` of `(tableauToMatrixSeq lam T).val s` indicates `T.val i j = s + 1`. -/
theorem tableauToMatrixSeq_val (lam : YoungDiagram) (T : LatinTableau lam)
    (s : Fin (lam.rowLen 0)) (i : Fin (lam.colLen 0)) (j : Fin (lam.rowLen 0)) :
    (tableauToMatrixSeq lam T).val s i j = if T.val i.val j.val = s.val + 1 then 1 else 0 := rfl

/-- Bijection between `LatinTableau lam` and `LatinMatrixSeq lam` for any Young diagram `lam`. -/
noncomputable def latinTableauEquivMatrixSeq (lam : YoungDiagram) :
    LatinTableau lam ≃ LatinMatrixSeq lam where
  toFun := tableauToMatrixSeq lam
  invFun := matrixSeqToTableau lam
  left_inv T := by
    ext i j
    rw [matrixSeqToTableau_val]
    by_cases hm : (i, j) ∈ lam
    · have hIcc := T.val_mem_Icc_rowLen hm
      have hle_row0 := lam.rowLen_anti 0 i i.zero_le
      rcases Finset.mem_Icc.mp hIcc with ⟨hpos, hle⟩
      let s : Fin (lam.rowLen 0) := ⟨T.val i j - 1, by omega⟩
      have hs_eq : (tableauToMatrixSeq lam T).val s
          ⟨i, YoungDiagram.lt_colLen_zero_of_mem hm⟩
          ⟨j, (YoungDiagram.mem_iff_lt_rowLen.mp hm).trans_le hle_row0⟩ = 1 := by
        rw [tableauToMatrixSeq_val]
        simp [s, Nat.sub_add_cancel hpos]
      have hcell := (seqCellVal_eq_succ_iff (tableauToMatrixSeq lam T) hm s).mpr hs_eq
      dsimp [s] at hcell
      omega
    · rw [seqCellVal_of_notMem _ hm, T.val_eq_zero_of_notMem i j hm]
  right_inv M := by
    refine Subtype.ext (funext fun s ↦ Matrix.ext fun i j ↦ ?_)
    rw [tableauToMatrixSeq_val, matrixSeqToTableau_val]
    by_cases hm : (i.val, j.val) ∈ lam
    · have h2 : (M.val s i j).val = 0 ∨ (M.val s i j).val = 1 := by
        have := (M.val s i j).isLt; omega
      rcases h2 with h0 | h1
      · have hne1 : M.val s i j ≠ 1 := fun h1 ↦ by
          have : (M.val s i j).val = 1 := congrArg Fin.val h1
          omega
        have hne : seqCellVal M i.val j.val ≠ s.val + 1 := fun heq ↦
          hne1 ((seqCellVal_eq_succ_iff M hm s).mp heq)
        simp only [hne, ↓reduceIte]
        exact Fin.ext h0.symm
      · have hs1 : M.val s i j = 1 := Fin.ext h1
        have heq : seqCellVal M i.val j.val = s.val + 1 :=
          (seqCellVal_eq_succ_iff M hm s).mpr hs1
        simp only [heq, ↓reduceIte]
        exact hs1.symm
    · have h0 : seqCellVal M i.val j.val = 0 := seqCellVal_of_notMem M hm
      have hne : seqCellVal M i.val j.val ≠ s.val + 1 := by omega
      have hle := M.2.2.1 s i j
      rw [shapeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm] at hle
      have hz : (0 : Fin 2).val = 0 := rfl
      simp only [hne, ↓reduceIte]
      exact Fin.ext (by omega)

/-! ### Theorem 4.2: Main Inclusion–Exclusion Permanent Formula -/

/-- The `Finset` of `(0, 1)`-matrices `A` of size `lam.colLen 0 × lam.rowLen 0` entrywise
`≤ shapeMatrix lam` (often denoted `B(λ)`). -/
noncomputable def subZeroOneMatrices (lam : YoungDiagram) :
    Finset (Matrix (Fin (lam.colLen 0)) (Fin (lam.rowLen 0)) (Fin 2)) :=
  Finset.univ.filter fun A ↦ ∀ i j, (A i j).val ≤ (shapeMatrix lam i j).val

/-- Number `σ_0^λ(A)` of zero entries of `A` at cells `(i, j) ∈ lam`. -/
noncomputable def zeroCountOn (lam : YoungDiagram)
    (A : Matrix (Fin (lam.colLen 0)) (Fin (lam.rowLen 0)) (Fin 2)) : ℕ :=
  (lam.cells.filter fun c ↦
    if h : c.1 < lam.colLen 0 ∧ c.2 < lam.rowLen 0 then A ⟨c.1, h.1⟩ ⟨c.2, h.2⟩ = 0
    else False).card

/-- Inclusion–exclusion permanent formula for `ltCount lam` over `A ∈ subZeroOneMatrices lam`,
summing `(-1)^(zeroCountOn lam A)` times `∏ s, rowPermanent (lam.colLen s) _ (toNatMat A)`. -/
theorem ltCount_eq_sum_submatrix_permanent (lam : YoungDiagram) :
    (ltCount lam : ℤ) =
      ∑ A ∈ subZeroOneMatrices lam,
        (-1 : ℤ) ^ (zeroCountOn lam A) *
          ∏ s : Fin (lam.rowLen 0),
            ((rowPermanent (lam.colLen s.val) (lam.colLen_anti 0 s.val s.val.zero_le)
              (toNatMat A) : ℕ) : ℤ) := by
  classical
  let ℓ := lam.colLen 0
  let m := lam.rowLen 0
  let U : Finset (Fin m → Matrix (Fin ℓ) (Fin m) (Fin 2)) :=
    Finset.univ.filter fun M ↦
      (∀ s, IsSubPermMat (lam.colLen s.val) (M s)) ∧
        ∀ s i j, (M s i j).val ≤ (shapeMatrix lam i j).val
  let cellSum (c : ℕ × ℕ) (M : Fin m → Matrix (Fin ℓ) (Fin m) (Fin 2)) : ℕ :=
    if h : c.1 < ℓ ∧ c.2 < m then ∑ s : Fin m, (M s ⟨c.1, h.1⟩ ⟨c.2, h.2⟩).val else 0
  let P (c : ℕ × ℕ) (M : Fin m → Matrix (Fin ℓ) (Fin m) (Fin 2)) : Prop :=
    ∀ (h₁ : c.1 < ℓ) (h₂ : c.2 < m) (s : Fin m), M s ⟨c.1, h₁⟩ ⟨c.2, h₂⟩ = 0
  have hlt_eq_U : ltCount lam = (U.filter fun M ↦ ∀ c ∈ lam.cells, ¬ P c M).card := by
    have e : LatinMatrixSeq lam ≃ { M ∈ U | ∀ c ∈ lam.cells, ¬ P c M } :=
      { toFun := fun M ↦ ⟨M.1, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2.1, M.2.2.1⟩, fun c hc hall ↦ by
            rw [YoungDiagram.mem_cells] at hc
            have hlt : c.1 < ℓ ∧ c.2 < m := ⟨YoungDiagram.lt_colLen_zero_of_mem hc,
              (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (lam.rowLen_anti 0 c.1 c.1.zero_le)⟩
            have hsum := M.2.2.2 ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩
            rw [shapeMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc h] at hsum
            have h0 : ∀ s : Fin m, (M.1 s ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).val = 0 := fun s ↦ by
              rw [hall hlt.1 hlt.2 s]; rfl
            simp [h0] at hsum⟩⟩
        invFun := fun M ↦ by
          have hmem := Finset.mem_filter.mp M.2
          have hU := Finset.mem_filter.mp hmem.1
          refine ⟨M.1, hU.2.1, hU.2.2, ?_⟩
          have htot_sum : (∑ c ∈ lam.cells, cellSum c M.1) = lam.card := by
            have hs_sum : (∑ s : Fin m, ∑ i : Fin ℓ, ∑ j : Fin m, (M.1 s i j).val) =
                lam.card := by
              have hcol_sum : ∀ s : Fin m,
                  (∑ i : Fin ℓ, ∑ j : Fin m, (M.1 s i j).val) = lam.colLen s.val := fun s ↦
                sum_isSubPermMat (lam.colLen_anti 0 s.val s.val.zero_le) (hU.2.1 s)
              simp_rw [hcol_sum]
              rw [← lam.card_transpose,
                YoungDiagram.card_eq_sum_range_rowLen lam.transpose
                  (by rw [YoungDiagram.colLen_transpose])]
              simp_rw [YoungDiagram.rowLen_transpose]
              exact Fin.sum_univ_eq_sum_range (fun s ↦ lam.colLen s) m
            have hswap : (∑ s : Fin m, ∑ i : Fin ℓ, ∑ j : Fin m, (M.1 s i j).val) =
                ∑ i : Fin ℓ, ∑ j : Fin m, ∑ s : Fin m, (M.1 s i j).val := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            have hout : ∀ i : Fin ℓ, ∀ j : Fin m, (i.val, j.val) ∉ lam →
                (∑ s : Fin m, (M.1 s i j).val) = 0 := fun i j hnot ↦
              Finset.sum_eq_zero fun s _ ↦ by
                have := hU.2.2 s i j
                rw [shapeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at this
                have hzero : (0 : Fin 2).val = 0 := rfl
                omega
            have hcell_bij : (∑ i : Fin ℓ, ∑ j : Fin m, ∑ s : Fin m, (M.1 s i j).val) =
                ∑ c ∈ lam.cells, cellSum c M.1 := by
              rw [← Finset.sum_product']
              refine Finset.sum_bij_ne_zero (fun p _ hp ↦ (p.1.val, p.2.val))
                (fun p _ hp ↦ ?_) (fun p₁ _ _ p₂ _ _ heq ↦ ?_)
                (fun c hc hc0 ↦ ?_) (fun p _ _ ↦ ?_)
              · rw [YoungDiagram.mem_cells]
                by_contra hnot
                exact hp (hout p.1 p.2 hnot)
              · exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
              · have hc' : c ∈ lam := (YoungDiagram.mem_cells _).mp hc
                have hlt : c.1 < ℓ ∧ c.2 < m := ⟨YoungDiagram.lt_colLen_zero_of_mem hc',
                  (YoungDiagram.mem_iff_lt_rowLen.mp hc').trans_le
                    (lam.rowLen_anti 0 c.1 c.1.zero_le)⟩
                refine ⟨(⟨c.1, hlt.1⟩, ⟨c.2, hlt.2⟩), Finset.mem_univ _, ?_, by ext <;> rfl⟩
                intro hz
                apply hc0
                dsimp only [cellSum]
                rw [dite_eq_left_of_eq_true (eq_true hlt)]
                exact hz
              · dsimp only [cellSum]
                have hlt : p.1.val < ℓ ∧ p.2.val < m := ⟨p.1.isLt, p.2.isLt⟩
                rw [dite_eq_left_of_eq_true (eq_true hlt)]
            rw [← hcell_bij, ← hswap, hs_sum]
          have hge1 : ∀ c ∈ lam.cells, 1 ≤ cellSum c M.1 := fun c hc ↦ by
            have hc' : c ∈ lam := (YoungDiagram.mem_cells _).mp hc
            have hlt : c.1 < ℓ ∧ c.2 < m := ⟨YoungDiagram.lt_colLen_zero_of_mem hc',
              (YoungDiagram.mem_iff_lt_rowLen.mp hc').trans_le
                (lam.rowLen_anti 0 c.1 c.1.zero_le)⟩
            have hnot_all := hmem.2 c hc
            dsimp only [P] at hnot_all
            push Not at hnot_all
            obtain ⟨_, _, s₀, hs₀⟩ := hnot_all
            have hs₀_pos : 1 ≤ (M.1 s₀ ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).val := by
              have h2 := (M.1 s₀ ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).isLt
              have hne0 : (M.1 s₀ ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).val ≠ 0 :=
                fun h0 ↦ hs₀ (Fin.ext h0)
              omega
            have hle_sum : (M.1 s₀ ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).val ≤
                ∑ s : Fin m, (M.1 s ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).val :=
              Finset.single_le_sum
                (f := fun s : Fin m ↦ (M.1 s ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩).val)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)
            dsimp only [cellSum]
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            exact hs₀_pos.trans hle_sum
          have heq1 : ∀ c ∈ lam.cells, cellSum c M.1 = 1 := by
            intro c hc
            by_contra hne1
            have hgt1 : 1 < cellSum c M.1 := by
              have := hge1 c hc; omega
            have hlt_tot : lam.card < ∑ c' ∈ lam.cells, cellSum c' M.1 := by
              calc lam.card = ∑ _ ∈ lam.cells, 1 := by simp [YoungDiagram.card]
                _ < ∑ c' ∈ lam.cells, cellSum c' M.1 :=
                  Finset.sum_lt_sum hge1 ⟨c, hc, hgt1⟩
            omega
          intro i j
          rw [shapeMatrix_apply]
          by_cases hm : (i.val, j.val) ∈ lam
          · simp only [hm, ↓reduceIte]
            have h1 := heq1 (i.val, j.val) ((YoungDiagram.mem_cells _).mpr hm)
            have hlt : i.val < ℓ ∧ j.val < m := ⟨i.isLt, j.isLt⟩
            dsimp only [cellSum] at h1
            rw [dite_eq_left_of_eq_true (eq_true hlt)] at h1
            exact h1
          · simp only [hm, ↓reduceIte]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have := hU.2.2 s i j
            rw [shapeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm] at this
            have hzero : (0 : Fin 2).val = 0 := rfl
            omega
        left_inv M := Subtype.ext (funext fun _ ↦ rfl)
        right_inv M := Subtype.ext rfl }
    rw [ltCount_def, Fintype.card_congr (latinTableauEquivMatrixSeq lam),
      Fintype.card_congr e, Fintype.card_coe]
  rw [hlt_eq_U]
  have hie : ((U.filter fun M ↦ ∀ c ∈ lam.cells, ¬ P c M).card : ℤ) =
      ∑ X ∈ lam.cells.powerset,
        (-1 : ℤ) ^ X.card * ((U.filter fun M ↦ ∀ c ∈ X, P c M).card : ℤ) := by
    let bad (M : Fin m → Matrix (Fin ℓ) (Fin m) (Fin 2)) : Finset (ℕ × ℕ) :=
      lam.cells.filter fun c ↦ P c M
    have hswap : (∑ X ∈ lam.cells.powerset,
        (-1 : ℤ) ^ X.card * ((U.filter fun M ↦ ∀ c ∈ X, P c M).card : ℤ)) =
        ∑ M ∈ U, ∑ X ∈ (bad M).powerset, (-1 : ℤ) ^ X.card := by
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one,
        Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext X
      simp only [Finset.mem_filter, Finset.mem_powerset, bad]
      exact ⟨fun ⟨hX, hP⟩ c hcX ↦ Finset.mem_filter.mpr ⟨hX hcX, hP c hcX⟩,
        fun hsub ↦ ⟨fun c hcX ↦ (Finset.mem_filter.mp (hsub hcX)).1,
          fun c hcX ↦ (Finset.mem_filter.mp (hsub hcX)).2⟩⟩
    rw [hswap]
    simp_rw [Finset.sum_powerset_neg_one_pow_card]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have heq_bad : (bad M = ∅) ↔ ∀ c ∈ lam.cells, ¬ P c M := by
      simp [bad, Finset.eq_empty_iff_forall_notMem]
    by_cases h : ∀ c ∈ lam.cells, ¬ P c M
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd (heq_bad.mpr h) h',
        ite_eq_left_iff.mpr fun h' ↦ absurd h h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd (heq_bad.mp h') h,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
  rw [hie]
  let matOf (X : Finset (ℕ × ℕ)) : Matrix (Fin ℓ) (Fin m) (Fin 2) :=
    fun i j ↦ if (i.val, j.val) ∈ lam ∧ (i.val, j.val) ∉ X then 1 else 0
  let setOf (A : Matrix (Fin ℓ) (Fin m) (Fin 2)) : Finset (ℕ × ℕ) :=
    lam.cells.filter fun c ↦
      if h : c.1 < ℓ ∧ c.2 < m then A ⟨c.1, h.1⟩ ⟨c.2, h.2⟩ = 0 else False
  refine Finset.sum_bij (fun X _ ↦ matOf X) (fun X hX ↦ ?_) (fun X₁ hX₁ X₂ hX₂ heq ↦ ?_)
    (fun A hA ↦ ?_) (fun X hX ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j ↦ ?_⟩
    by_cases hm : (i.val, j.val) ∈ lam <;> by_cases hx : (i.val, j.val) ∈ X <;>
      simp [matOf, shapeMatrix_apply, hm, hx]
  · rw [Finset.mem_powerset] at hX₁ hX₂
    ext ⟨i, j⟩
    constructor <;> intro hm
    · have hcell := hX₁ hm
      rw [YoungDiagram.mem_cells] at hcell
      have hi : i < ℓ := YoungDiagram.lt_colLen_zero_of_mem hcell
      have hj : j < m := (YoungDiagram.mem_iff_lt_rowLen.mp hcell).trans_le
        (lam.rowLen_anti 0 i i.zero_le)
      have hmat := congrArg (fun A : Matrix _ _ (Fin 2) ↦ A ⟨i, hi⟩ ⟨j, hj⟩) heq
      dsimp [matOf] at hmat
      by_contra hnot
      simp only [hcell, hm, not_true_eq_false, and_false, hnot, not_false_eq_true, and_self,
        ↓reduceIte] at hmat
      exact absurd hmat (by decide)
    · have hcell := hX₂ hm
      rw [YoungDiagram.mem_cells] at hcell
      have hi : i < ℓ := YoungDiagram.lt_colLen_zero_of_mem hcell
      have hj : j < m := (YoungDiagram.mem_iff_lt_rowLen.mp hcell).trans_le
        (lam.rowLen_anti 0 i i.zero_le)
      have hmat := congrArg (fun A : Matrix _ _ (Fin 2) ↦ A ⟨i, hi⟩ ⟨j, hj⟩) heq
      dsimp [matOf] at hmat
      by_contra hnot
      simp only [hcell, hm, not_true_eq_false, and_false, hnot, not_false_eq_true, and_self,
        ↓reduceIte] at hmat
      exact absurd hmat (by decide)
  · rcases Finset.mem_filter.mp hA with ⟨_, hAle⟩
    refine ⟨setOf A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext i j
    dsimp [matOf, setOf]
    by_cases hm : (i.val, j.val) ∈ lam
    · have hlt2 := (A i j).isLt
      have hval : (A i j).val = 0 ∨ (A i j).val = 1 := by omega
      rcases hval with h0 | h1
      · have hA0 : A i j = 0 := Fin.ext h0
        simp [hm, i.isLt, j.isLt, hA0]
      · have hA1 : A i j = 1 := Fin.ext h1
        simp [hm, i.isLt, j.isLt, hA1]
    · have hAle_ij := hAle i j
      rw [shapeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm] at hAle_ij
      have hzero : (0 : Fin 2).val = 0 := rfl
      have hA0 : A i j = 0 := Fin.ext (by omega)
      simp [hm, hA0]
  · rw [Finset.mem_powerset] at hX
    have hzero_eq : zeroCountOn lam (matOf X) = X.card := by
      rw [zeroCountOn]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hc, hd⟩
        rw [YoungDiagram.mem_cells] at hc
        have hlt : c.1 < lam.colLen 0 ∧ c.2 < lam.rowLen 0 :=
          ⟨YoungDiagram.lt_colLen_zero_of_mem hc,
            (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (lam.rowLen_anti 0 c.1 c.1.zero_le)⟩
        have hd' : matOf X ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩ = 0 := by
          simpa [hlt] using hd
        dsimp only [matOf] at hd'
        by_contra hnot
        simp only [hc, hnot, not_false_eq_true, and_self, ↓reduceIte] at hd'
        exact absurd hd' (by decide)
      · intro hcX
        have hc := (YoungDiagram.mem_cells _).mp (hX hcX)
        have hlt : c.1 < lam.colLen 0 ∧ c.2 < lam.rowLen 0 :=
          ⟨YoungDiagram.lt_colLen_zero_of_mem hc,
            (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (lam.rowLen_anti 0 c.1 c.1.zero_le)⟩
        refine ⟨(YoungDiagram.mem_cells _).mpr hc, ?_⟩
        have hmat : matOf X ⟨c.1, hlt.1⟩ ⟨c.2, hlt.2⟩ = 0 := by
          simp [matOf, hcX]
        simpa [hlt] using hmat
    rw [hzero_eq]
    congr 2
    have hU_eq : (U.filter fun M ↦ ∀ c ∈ X, P c M) =
        Fintype.piFinset (fun s : Fin m ↦
          Finset.univ.filter fun Ms : Matrix (Fin ℓ) (Fin m) (Fin 2) ↦
            IsSubPermMat (lam.colLen s.val) Ms ∧ ∀ i j, (Ms i j).val ≤ (matOf X i j).val) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, U]
      constructor
      · rintro ⟨⟨hsp, hleJ⟩, hP⟩ s
        refine ⟨hsp s, fun i j ↦ ?_⟩
        dsimp [matOf]
        by_cases hm : (i.val, j.val) ∈ lam
        · by_cases hx : (i.val, j.val) ∈ X
          · have hz := hP (i.val, j.val) hx i.isLt j.isLt s
            simp only [hm, hx, not_true_eq_false, and_false, ↓reduceIte, hz]
            exact le_rfl
          · simp only [hm, hx, not_false_eq_true, and_true, ↓reduceIte]
            have := hleJ s i j
            rwa [shapeMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h] at this
        · simp only [hm, false_and, ↓reduceIte]
          have := hleJ s i j
          rwa [shapeMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm] at this
      · intro hpi
        refine ⟨⟨fun s ↦ (hpi s).1, fun s i j ↦ ?_⟩, fun c hcX h₁ h₂ s ↦ ?_⟩
        · have hle := (hpi s).2 i j
          dsimp [matOf] at hle
          rw [shapeMatrix_apply]
          have h1 : (1 : Fin 2).val = 1 := rfl
          have h0 : (0 : Fin 2).val = 0 := rfl
          by_cases hm : (i.val, j.val) ∈ lam
          · by_cases hx : (i.val, j.val) ∈ X
            · simp only [hm, hx, not_true_eq_false, and_false, ↓reduceIte, h0, h1] at hle ⊢
              omega
            · simp only [hm, hx, not_false_eq_true, and_true, ↓reduceIte] at hle ⊢
              exact hle
          · simp only [hm, false_and, ↓reduceIte] at hle ⊢
            exact hle
        · have hc : c ∈ lam := (YoungDiagram.mem_cells _).mp (hX hcX)
          have hle := (hpi s).2 ⟨c.1, h₁⟩ ⟨c.2, h₂⟩
          dsimp [matOf] at hle
          simp only [hc, hcX, not_true_eq_false, and_false, ↓reduceIte] at hle
          have hzero : (0 : Fin 2).val = 0 := rfl
          exact Fin.ext (by omega)
    rw [hU_eq, Fintype.card_piFinset, Nat.cast_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [card_subPermMat_le_eq_rowPermanent (lam.colLen_anti 0 s.val s.val.zero_le) (matOf X)]

/-! ### Corollary 4.3: Rectangle and Square (Shao–Wei) Specializations -/

/-- Monotonicity helper for `rectDiagram`. -/
theorem rectDiagram_anti (k n : ℕ) : Antitone (fun _ : Fin k ↦ n) :=
  fun _ _ _ ↦ le_rfl

/-- Rectangular Young diagram of `k` rows of length `n` (or `⊥` when `n = 0`). -/
def rectDiagram (k n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun _ : Fin k ↦ n) (rectDiagram_anti k n)

/-- Row `i` of `rectDiagram k n` has length `n` for `i < k` and `0` otherwise. -/
@[simp]
theorem rowLen_rectDiagram (k n i : ℕ) :
    (rectDiagram k n).rowLen i = if i < k then n else 0 := by
  by_cases hi : i < k
  · rw [rectDiagram, YoungDiagram.rowLen_ofRowLensFin _ (rectDiagram_anti k n) ⟨i, hi⟩,
      ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  · rw [rectDiagram, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (rectDiagram_anti k n)
      (Nat.not_lt.mp hi), ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- Column `j` of `rectDiagram k n` has length `k` for `j < n` and `0` otherwise. -/
theorem colLen_rectDiagram {k n : ℕ} (j : ℕ) :
    (rectDiagram k n).colLen j = if j < n then k else 0 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_rectDiagram]
  constructor <;> intro h' <;> split_ifs at h' ⊢ <;> omega

/-- For `0 < n`, the height `(rectDiagram k n).colLen 0` equals `k`. -/
theorem colLen_zero_rectDiagram {k n : ℕ} (hn : 0 < n) :
    (rectDiagram k n).colLen 0 = k := by
  rw [colLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- For `0 < k`, the first-row length `(rectDiagram k n).rowLen 0` equals `n`. -/
theorem rowLen_zero_rectDiagram {k n : ℕ} (hk : 0 < k) :
    (rectDiagram k n).rowLen 0 = n := by
  rw [rowLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Number of zero entries of a `k × n` `(0, 1)`-matrix `A` (notation `σ₀(A)` in Shao–Wei). -/
noncomputable def matZeroCount {k n : ℕ} (A : Matrix (Fin k) (Fin n) (Fin 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin n ↦ A p.1 p.2 = 0).card

/-- **Shao–Wei Latin rectangles formula**: for `0 < k ≤ n`, `(ltCount (rectDiagram k n) : ℤ)`
equals `∑ A : Matrix (Fin k) (Fin n) (Fin 2), (-1)^(matZeroCount A) * (rowPermanent k _ A)^n`.
-/
theorem ltCount_rect_eq_shao_wei {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (ltCount (rectDiagram k n) : ℤ) =
      ∑ A : Matrix (Fin k) (Fin n) (Fin 2),
        (-1 : ℤ) ^ (matZeroCount A) * ((rowPermanent k le_rfl (toNatMat A) : ℕ) : ℤ) ^ n := by
  classical
  have hn : 0 < n := hk.trans_le hkn
  have hcol0 : (rectDiagram k n).colLen 0 = k := colLen_zero_rectDiagram hn
  have hrow0 : (rectDiagram k n).rowLen 0 = n := rowLen_zero_rectDiagram hk
  rw [ltCount_eq_sum_submatrix_permanent]
  let e : Matrix (Fin ((rectDiagram k n).colLen 0)) (Fin ((rectDiagram k n).rowLen 0)) (Fin 2) ≃
      Matrix (Fin k) (Fin n) (Fin 2) :=
    { toFun := fun A i j ↦ A (Fin.cast hcol0.symm i) (Fin.cast hrow0.symm j)
      invFun := fun A i j ↦ A (Fin.cast hcol0 i) (Fin.cast hrow0 j)
      left_inv := fun A ↦ by ext i j; simp
      right_inv := fun A ↦ by ext i j; simp }
  refine Finset.sum_bij (fun A _ ↦ e A) (fun A _ ↦ Finset.mem_univ _)
    (fun A₁ _ A₂ _ heq ↦ e.injective heq) (fun A _ ↦ ?_) (fun A _ ↦ ?_)
  · refine ⟨e.symm A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j ↦ ?_⟩, e.apply_symm_apply A⟩
    have hm : (i.val, j.val) ∈ rectDiagram k n := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_rectDiagram k n i.val]
      have hi : i.val < k := i.isLt.trans_eq hcol0
      have hj : j.val < n := j.isLt.trans_eq hrow0
      simp [hi, hj]
    rw [shapeMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have := (e.symm A i j).isLt
    change (e.symm A i j).val ≤ (1 : Fin 2).val
    have h1val : (1 : Fin 2).val = 1 := rfl
    omega
  · have hzero : zeroCountOn (rectDiagram k n) A = matZeroCount (e A) := by
      rw [zeroCountOn, matZeroCount]
      refine Finset.card_bij
        (fun c hc ↦
          (⟨c.1, (YoungDiagram.lt_colLen_zero_of_mem
              ((YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hc).1)).trans_eq hcol0⟩,
            ⟨c.2, ((YoungDiagram.mem_iff_lt_rowLen.mp
              ((YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hc).1)).trans_le
              ((rectDiagram k n).rowLen_anti 0 c.1 c.1.zero_le)).trans_eq hrow0⟩))
        (fun c hc ↦ ?_) (fun c₁ _ c₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
      · rcases Finset.mem_filter.mp hc with ⟨hc_lam, hdz⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [YoungDiagram.mem_cells] at hc_lam
        have hlt : c.1 < (rectDiagram k n).colLen 0 ∧ c.2 < (rectDiagram k n).rowLen 0 :=
          ⟨YoungDiagram.lt_colLen_zero_of_mem hc_lam,
            (YoungDiagram.mem_iff_lt_rowLen.mp hc_lam).trans_le
              ((rectDiagram k n).rowLen_anti 0 c.1 c.1.zero_le)⟩
        simp only [hlt] at hdz
        exact hdz
      · exact Prod.ext (congrArg (fun x : Fin k × Fin n ↦ x.1.val) heq)
          (congrArg (fun x : Fin k × Fin n ↦ x.2.val) heq)
      · rcases Finset.mem_filter.mp hp with ⟨_, hp0⟩
        have hc_mem : (p.1.val, p.2.val) ∈ rectDiagram k n := by
          rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_rectDiagram]
          simp [p.1.isLt, p.2.isLt]
        have hlt : p.1.val < (rectDiagram k n).colLen 0 ∧
            p.2.val < (rectDiagram k n).rowLen 0 :=
          ⟨p.1.isLt.trans_eq hcol0.symm, p.2.isLt.trans_eq hrow0.symm⟩
        refine ⟨(p.1.val, p.2.val), Finset.mem_filter.mpr
          ⟨(YoungDiagram.mem_cells _).mpr hc_mem, ?_⟩, by ext <;> rfl⟩
        simp only [hlt]
        exact hp0
    have hprod : (∏ s : Fin ((rectDiagram k n).rowLen 0),
        ((rowPermanent ((rectDiagram k n).colLen s.val)
          ((rectDiagram k n).colLen_anti 0 s.val s.val.zero_le) (toNatMat A) : ℕ) : ℤ)) =
        ((rowPermanent k le_rfl (toNatMat (e A)) : ℕ) : ℤ) ^ n := by
      have hterm : ∀ s : Fin ((rectDiagram k n).rowLen 0),
          ((rowPermanent ((rectDiagram k n).colLen s.val)
            ((rectDiagram k n).colLen_anti 0 s.val s.val.zero_le) (toNatMat A) : ℕ) : ℤ) =
            ((rowPermanent k le_rfl (toNatMat (e A)) : ℕ) : ℤ) := fun s ↦ by
        congr 1
        have hs_lt : s.val < n := s.isLt.trans_eq hrow0
        have hcol_s : (rectDiagram k n).colLen s.val = k := by
          rw [colLen_rectDiagram, ite_eq_left_iff.mpr fun h ↦ absurd hs_lt h]
        rw [rowPermanent_def, rowPermanent_def]
        let eEmb : (Fin ((rectDiagram k n).colLen s.val) ↪ Fin ((rectDiagram k n).rowLen 0)) ≃
            (Fin k ↪ Fin n) :=
          { toFun := fun f ↦
              ⟨fun i ↦ Fin.cast hrow0 (f (Fin.cast hcol_s.symm i)),
                fun a b heq ↦ Fin.ext
                  (congrArg (Fin.val : Fin ((rectDiagram k n).colLen s.val) → ℕ)
                    (f.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))))⟩
            invFun := fun f ↦
              ⟨fun i ↦ Fin.cast hrow0.symm (f (Fin.cast hcol_s i)),
                fun a b heq ↦ Fin.ext
                  (congrArg (Fin.val : Fin k → ℕ)
                    (f.injective (Fin.ext
                      (congrArg (Fin.val : Fin ((rectDiagram k n).rowLen 0) → ℕ) heq))))⟩
            left_inv := fun f ↦ by ext i; rfl
            right_inv := fun f ↦ by ext i; rfl }
        refine Fintype.sum_equiv eEmb _ _ fun f ↦ ?_
        let eFin : Fin ((rectDiagram k n).colLen s.val) ≃ Fin k :=
          (Fin.castOrderIso hcol_s).toEquiv
        exact Fintype.prod_equiv eFin _ _ fun i ↦ rfl
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hrow0]
    rw [hzero, hprod]

/-- **Shao–Wei Latin squares formula**: for `0 < n`, `(ltCount (rectDiagram n n) : ℤ)` equals
`∑ A : Matrix (Fin n) (Fin n) (Fin 2), (-1)^(matZeroCount A) * (Matrix.permanent _) ^ n`. -/
theorem ltCount_square_eq_shao_wei {n : ℕ} (hn : 0 < n) :
    (ltCount (rectDiagram n n) : ℤ) =
      ∑ A : Matrix (Fin n) (Fin n) (Fin 2),
        (-1 : ℤ) ^ (matZeroCount A) * ((Matrix.permanent (toNatMat A) : ℕ) : ℤ) ^ n := by
  rw [ltCount_rect_eq_shao_wei hn le_rfl]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [rowPermanent_eq_permanent]

end Papers.arxiv_2610_29291
