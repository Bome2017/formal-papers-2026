module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Blocky and Spiky Matrices and Ranks (Sections 1 and 2)

This module formalizes the foundational definitions and basic facts from Sections 1 and 2 of
*Spiky Rank and Its Applications to Rigidity and Circuits*:

- **Definitions 1 and 16**: Blocky matrices (`IsBlocky`) and spiky matrices (`IsSpiky`) over an
  arbitrary field (or semiring).
- **Definitions 2 and 17**: Blocky rank (`blockyRank`) and spiky rank (`spikyRank`).
- **Fact 18**: Subadditivity of spiky rank (and blocky rank).
- **Fact 19**: Upper bounds `spikyRank A ≤ A.rank` and `spikyRank A ≤ blockyRank A`.
- **Definition 20 and Fact 21**: Sign blocky rank (`signBlockyRank`), sign spiky rank
  (`signSpikyRank`), and their comparison with the exact measures.
- **Section 1.1 examples**: Separation between blocky and spiky rank on diagonal matrices.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix
open scoped BigOperators Matrix

section BasicDefs

variable {m n K : Type*}

/-- Sparsity of a matrix (Section 2): the number of its nonzero entries, matching
`Matrix.diffCount M 0`. -/
@[expose] noncomputable def sparsity [Zero K] (M : Matrix m n K) : ℕ :=
  Matrix.diffCount M 0

theorem sparsity_eq_card_filter [Fintype m] [Fintype n] [Zero K] [DecidableEq K]
    (M : Matrix m n K) :
    sparsity M = (Finset.univ.filter fun p : m × n => M p.1 p.2 ≠ 0).card :=
  Matrix.diffCount_eq_card_filter M 0

theorem sparsity_eq_sum [Fintype m] [Fintype n] [Zero K] [DecidableEq K] (M : Matrix m n K) :
    sparsity M = ∑ i, (Finset.univ.filter fun j : n => M i j ≠ 0).card := by
  rw [sparsity, Matrix.diffCount_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem diffCount_eq_sparsity_sub [Finite m] [Finite n] [AddGroup K] (A B : Matrix m n K) :
    Matrix.diffCount A B = sparsity (A - B) := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  rw [sparsity, Matrix.diffCount_eq_card_filter, Matrix.diffCount_eq_card_filter]
  congr 1
  ext p
  simp [sub_eq_zero]

/-- **Definition 16 (Blocky matrix)**: A matrix `M` over a type with `0` and `1` is *blocky* if
there exist an integer `k` and pairwise disjoint families `S₁, ..., Sₖ ⊆ m` and
`T₁, ..., Tₖ ⊆ n` such that `M i j = 1` if `(i, j) ∈ ⋃ l, S l × T l`, and `0` otherwise. -/
@[expose] def IsBlocky [Zero K] [One K] (M : Matrix m n K) : Prop :=
  ∃ (k : ℕ) (S : Fin k → Set m) (T : Fin k → Set n),
    Pairwise (fun a b => Disjoint (S a) (S b)) ∧ Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      ∀ i j, M i j = @ite K (∃ l, i ∈ S l ∧ j ∈ T l) (Classical.propDecidable _) 1 0

/-- **Definition 16 (Spiky matrix)**: A matrix `M` is *spiky* if it is the entrywise (Hadamard)
product `B ⊙ (vecMulVec u v)` of a blocky matrix `B` and a rank-at-most-one matrix
`vecMulVec u v`. Over a field with nonempty dimensions, this is equivalent to `M = B ⊙ C` for a
blocky matrix `B` and a rank-one matrix `C` (see `isSpiky_iff_exists_rank_eq_one`). -/
@[expose] def IsSpiky [Semiring K] (M : Matrix m n K) : Prop :=
  ∃ (B : Matrix m n K) (u : m → K) (v : n → K),
    IsBlocky B ∧ M = Matrix.hadamard B (Matrix.vecMulVec u v)

/-- **Definition 17 (Blocky rank)**: The blocky rank `br(M)` of `M` over `K` is the minimum `r`
such that `M` is a `K`-linear combination of `r` blocky matrices. -/
@[expose] noncomputable def blockyRank [Semiring K] (M : Matrix m n K) : ℕ :=
  sInf {r : ℕ | ∃ (α : Fin r → K) (B : Fin r → Matrix m n K),
    (∀ i, IsBlocky (B i)) ∧ M = ∑ i, α i • B i}

/-- **Definition 17 (Spiky rank)**: The spiky rank `spr(M)` of `M` over `K` is the minimum `r`
such that `M` is a sum of `r` spiky matrices. -/
@[expose] noncomputable def spikyRank [Semiring K] (M : Matrix m n K) : ℕ :=
  sInf {r : ℕ | ∃ S : Fin r → Matrix m n K, (∀ i, IsSpiky (S i)) ∧ M = ∑ i, S i}

/-- Two real matrices have the same entrywise sign. -/
@[expose] def SameSign (A B : Matrix m n ℝ) : Prop :=
  ∀ i j, SignType.sign (A i j) = SignType.sign (B i j)

/-- **Definition 20 (Sign blocky rank)**: `br_±(A) = min { br(B) : sign(A) = sign(B) }`. -/
@[expose] noncomputable def signBlockyRank (A : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | ∃ B : Matrix m n ℝ, SameSign A B ∧ blockyRank B ≤ r}

/-- **Definition 20 (Sign spiky rank)**: `spr_±(A) = min { spr(B) : sign(A) = sign(B) }`. -/
@[expose] noncomputable def signSpikyRank (A : Matrix m n ℝ) : ℕ :=
  sInf {r : ℕ | ∃ B : Matrix m n ℝ, SameSign A B ∧ spikyRank B ≤ r}

end BasicDefs

section BlockyLemmas

variable {m n m' n' K : Type*}

/-- Every zero matrix is blocky (`k = 0`). -/
theorem isBlocky_zero [Zero K] [One K] : IsBlocky (0 : Matrix m n K) :=
  ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun _ _ => by simp⟩

/-- The indicator matrix of a single combinatorial rectangle `S × T` is blocky (`k = 1`). -/
theorem isBlocky_rect [Zero K] [One K] (S : Set m) (T : Set n) :
    IsBlocky (Matrix.of fun i j =>
      @ite K (i ∈ S ∧ j ∈ T) (Classical.propDecidable _) 1 0) := by
  refine ⟨1, fun _ => S, fun _ => T, fun a b h => absurd (Subsingleton.elim a b) h,
    fun a b h => absurd (Subsingleton.elim a b) h, fun i j => ?_⟩
  simp only [Matrix.of_apply]
  congr 1
  exact propext ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

/-- The all-ones matrix is blocky. -/
theorem isBlocky_allOnes [Zero K] [One K] :
    IsBlocky (Matrix.of fun (_ : m) (_ : n) => (1 : K)) := by
  refine ⟨1, fun _ => Set.univ, fun _ => Set.univ, fun a b h => absurd (Subsingleton.elim a b) h,
    fun a b h => absurd (Subsingleton.elim a b) h, fun _ _ => by simp⟩

/-- The identity matrix on a finite type is blocky. -/
theorem isBlocky_one [Finite n] [DecidableEq n] [Zero K] [One K] :
    IsBlocky (1 : Matrix n n K) := by
  have := Fintype.ofFinite n
  let e := Fintype.equivFin n
  refine ⟨Fintype.card n, fun l => {e.symm l}, fun l => {e.symm l}, ?_, ?_, fun i j => ?_⟩
  · intro a b hab
    exact Set.disjoint_singleton.mpr (fun h => hab (e.symm.injective h))
  · intro a b hab
    exact Set.disjoint_singleton.mpr (fun h => hab (e.symm.injective h))
  · classical
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq]
      split_ifs with hex
      · rfl
      · exact absurd ⟨e i, (e.symm_apply_apply i).symm, (e.symm_apply_apply i).symm⟩ hex
    · rw [Matrix.one_apply_ne h]
      split_ifs with hex
      · rcases hex with ⟨l, hi, hj⟩
        simp only [Set.mem_singleton_iff] at hi hj
        exact absurd (hi.trans hj.symm) h
      · rfl

/-- Any submatrix (including row/column permutations, duplications, or restrictions) of a blocky
matrix is blocky. -/
theorem IsBlocky.submatrix [Zero K] [One K] {M : Matrix m n K} (hM : IsBlocky M)
    (f : m' → m) (g : n' → n) : IsBlocky (M.submatrix f g) := by
  rcases hM with ⟨k, S, T, hS, hT, h⟩
  refine ⟨k, fun l => f ⁻¹' S l, fun l => g ⁻¹' T l, ?_, ?_, fun i j => ?_⟩
  · intro a b hab
    exact (hS hab).preimage f
  · intro a b hab
    exact (hT hab).preimage g
  · simp only [Matrix.submatrix_apply, Set.mem_preimage]
    exact h (f i) (g j)

/-- Entrywise (Hadamard) product of two blocky matrices is blocky. -/
theorem IsBlocky.hadamard [MulZeroOneClass K] {A B : Matrix m n K}
    (hA : IsBlocky A) (hB : IsBlocky B) : IsBlocky (Matrix.hadamard A B) := by
  rcases hA with ⟨k₁, S₁, T₁, hS₁, hT₁, hAeq⟩
  rcases hB with ⟨k₂, S₂, T₂, hS₂, hT₂, hBeq⟩
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨k₁ * k₂, fun l => S₁ (e.symm l).1 ∩ S₂ (e.symm l).2,
    fun l => T₁ (e.symm l).1 ∩ T₂ (e.symm l).2, ?_, ?_, fun i j => ?_⟩
  · intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    by_cases h1 : (e.symm a).1 ≠ (e.symm b).1
    · exact (hS₁ h1).mono Set.inter_subset_left Set.inter_subset_left
    · push Not at h1
      have h2 : (e.symm a).2 ≠ (e.symm b).2 := fun h2 => hne (Prod.ext h1 h2)
      exact (hS₂ h2).mono Set.inter_subset_right Set.inter_subset_right
  · intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    by_cases h1 : (e.symm a).1 ≠ (e.symm b).1
    · exact (hT₁ h1).mono Set.inter_subset_left Set.inter_subset_left
    · push Not at h1
      have h2 : (e.symm a).2 ≠ (e.symm b).2 := fun h2 => hne (Prod.ext h1 h2)
      exact (hT₂ h2).mono Set.inter_subset_right Set.inter_subset_right
  · classical
    rw [Matrix.hadamard_apply, hAeq i j, hBeq i j]
    have hiff : (∃ l, i ∈ S₁ (e.symm l).1 ∩ S₂ (e.symm l).2 ∧
        j ∈ T₁ (e.symm l).1 ∩ T₂ (e.symm l).2) ↔
        (∃ l₁, i ∈ S₁ l₁ ∧ j ∈ T₁ l₁) ∧ (∃ l₂, i ∈ S₂ l₂ ∧ j ∈ T₂ l₂) := by
      constructor
      · rintro ⟨l, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
        exact ⟨⟨(e.symm l).1, hi1, hj1⟩, ⟨(e.symm l).2, hi2, hj2⟩⟩
      · rintro ⟨⟨l₁, hi1, hj1⟩, ⟨l₂, hi2, hj2⟩⟩
        exact ⟨e (l₁, l₂), by simp [hi1, hi2], by simp [hj1, hj2]⟩
    simp only [hiff]
    by_cases h1 : ∃ l₁, i ∈ S₁ l₁ ∧ j ∈ T₁ l₁ <;>
      by_cases h2 : ∃ l₂, i ∈ S₂ l₂ ∧ j ∈ T₂ l₂ <;>
      simp [h1, h2]

/-- Equivalent block-label characterization of blocky matrices (useful for counting). -/
theorem isBlocky_iff_exists_labels [Zero K] [One K] {M : Matrix m n K} :
    IsBlocky M ↔ ∃ (k : ℕ) (r : m → Option (Fin k)) (c : n → Option (Fin k)),
      ∀ i j, M i j =
        @ite K (∃ l, r i = some l ∧ c j = some l) (Classical.propDecidable _) 1 0 := by
  classical
  constructor
  · rintro ⟨k, S, T, hS, hT, hM⟩
    let r : m → Option (Fin k) := fun i =>
      if h : ∃ l, i ∈ S l then some (Classical.choose h) else none
    let c : n → Option (Fin k) := fun j =>
      if h : ∃ l, j ∈ T l then some (Classical.choose h) else none
    refine ⟨k, r, c, fun i j => ?_⟩
    rw [hM i j]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨l, hi, hj⟩
      refine ⟨l, ?_, ?_⟩
      · have hex : ∃ a, i ∈ S a := ⟨l, hi⟩
        have hr : r i = some (Classical.choose hex) := by simp [r, hex]
        rw [hr, Option.some.injEq]
        by_contra hne
        exact Set.disjoint_left.mp (hS hne) (Classical.choose_spec hex) hi
      · have hex : ∃ a, j ∈ T a := ⟨l, hj⟩
        have hc : c j = some (Classical.choose hex) := by simp [c, hex]
        rw [hc, Option.some.injEq]
        by_contra hne
        exact Set.disjoint_left.mp (hT hne) (Classical.choose_spec hex) hj
    · rintro ⟨l, hr, hc⟩
      have hi : i ∈ S l := by
        by_cases hex : ∃ a, i ∈ S a
        · have hr' : Classical.choose hex = l := by
            have : some (Classical.choose hex) = some l := by simpa [r, hex] using hr
            exact Option.some.inj this
          exact hr' ▸ Classical.choose_spec hex
        · simp [r, hex] at hr
      have hj : j ∈ T l := by
        by_cases hex : ∃ a, j ∈ T a
        · have hc' : Classical.choose hex = l := by
            have : some (Classical.choose hex) = some l := by simpa [c, hex] using hc
            exact Option.some.inj this
          exact hc' ▸ Classical.choose_spec hex
        · simp [c, hex] at hc
      exact ⟨l, hi, hj⟩
  · rintro ⟨k, r, c, hM⟩
    refine ⟨k, fun l => {i | r i = some l}, fun l => {j | c j = some l}, ?_, ?_, hM⟩
    · intro a b hab
      refine Set.disjoint_left.mpr fun i ha hb => hab ?_
      exact Option.some.inj (ha.symm.trans hb)
    · intro a b hab
      refine Set.disjoint_left.mpr fun j ha hb => hab ?_
      exact Option.some.inj (ha.symm.trans hb)

/-- Every blocky matrix takes values only in `{0, 1}`. -/
theorem IsBlocky.apply_eq_zero_or_one [Zero K] [One K] {B : Matrix m n K}
    (hB : IsBlocky B) (i : m) (j : n) : B i j = 0 ∨ B i j = 1 := by
  rcases hB with ⟨k, S, T, _, _, h⟩
  rw [h i j]
  split_ifs <;> simp

end BlockyLemmas

section SpikyLemmas

variable {m n m' n' K : Type*}

/-- The zero matrix is spiky. -/
theorem isSpiky_zero [Semiring K] : IsSpiky (0 : Matrix m n K) :=
  ⟨0, 0, 0, isBlocky_zero, by ext i j; simp [Matrix.hadamard_apply]⟩

/-- Every blocky matrix is spiky. -/
theorem IsBlocky.isSpiky [Semiring K] {B : Matrix m n K} (hB : IsBlocky B) : IsSpiky B :=
  ⟨B, fun _ => 1, fun _ => 1, hB, by ext i j; simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply]⟩

/-- Every rank-at-most-one outer product `vecMulVec u v` is spiky. -/
theorem isSpiky_vecMulVec [Semiring K] (u : m → K) (v : n → K) :
    IsSpiky (Matrix.vecMulVec u v) :=
  ⟨Matrix.of fun _ _ => 1, u, v, isBlocky_allOnes, by ext i j; simp [Matrix.hadamard_apply]⟩

/-- Scalar multiples of spiky matrices are spiky. -/
theorem IsSpiky.smul [CommSemiring K] {M : Matrix m n K} (hM : IsSpiky M) (c : K) :
    IsSpiky (c • M) := by
  rcases hM with ⟨B, u, v, hB, rfl⟩
  refine ⟨B, fun i => c * u i, v, hB, ?_⟩
  ext i j
  simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply, mul_assoc, mul_left_comm]

/-- Any submatrix of a spiky matrix is spiky. -/
theorem IsSpiky.submatrix [Semiring K] {M : Matrix m n K} (hM : IsSpiky M)
    (f : m' → m) (g : n' → n) : IsSpiky (M.submatrix f g) := by
  rcases hM with ⟨B, u, v, hB, rfl⟩
  refine ⟨B.submatrix f g, u ∘ f, v ∘ g, hB.submatrix f g, ?_⟩
  ext i j
  simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply]

/-- A diagonal matrix with arbitrary diagonal weights is spiky (Section 1.1). -/
theorem isSpiky_diagonal [Finite n] [DecidableEq n] [Semiring K] (w : n → K) :
    IsSpiky (Matrix.diagonal w) := by
  refine ⟨1, w, fun _ => 1, isBlocky_one, ?_⟩
  ext i j
  by_cases h : i = j <;> simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply, h]

/-- Over a field, every matrix of rank at most `1` is an outer product `vecMulVec u v`. -/
theorem exists_vecMulVec_of_rank_le_one [Fintype n] [Field K] {C : Matrix m n K}
    (hC : C.rank ≤ 1) : ∃ (u : m → K) (v : n → K), C = Matrix.vecMulVec u v := by
  classical
  by_cases h0 : C = 0
  · refine ⟨0, 0, ?_⟩
    ext i j
    simp [h0, Matrix.vecMulVec_apply]
  · have hex : ∃ i₀ j₀, C i₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact h0 (Matrix.ext h)
    rcases hex with ⟨i₀, j₀, hne⟩
    have hfin : Module.finrank K (LinearMap.range C.mulVecLin) ≤ 1 := hC
    let e₀ : n → K := Pi.single j₀ 1
    have hmem₀ : C *ᵥ e₀ ∈ LinearMap.range C.mulVecLin := ⟨e₀, rfl⟩
    have hne₀ : C *ᵥ e₀ ≠ 0 := by
      intro h
      have hi : C i₀ j₀ = 0 := by
        have := congrFun h i₀
        simpa [e₀, Matrix.mulVec_single] using this
      exact hne hi
    have hspan : Submodule.span K {C *ᵥ e₀} = LinearMap.range C.mulVecLin := by
      have hle : Submodule.span K {C *ᵥ e₀} ≤ LinearMap.range C.mulVecLin :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem₀)
      have hdim1 : Module.finrank K (Submodule.span K {C *ᵥ e₀}) = 1 :=
        finrank_span_singleton hne₀
      have hfin_range : Module.Finite K (LinearMap.range C.mulVecLin) :=
        Module.finite_of_finrank_pos (by
          have : 1 ≤ Module.finrank K (LinearMap.range C.mulVecLin) := by
            rw [← hdim1]
            exact Submodule.finrank_mono hle
          omega)
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
    refine ⟨fun i => C i j₀, fun j => C i₀ j * (C i₀ j₀)⁻¹, ?_⟩
    ext i j
    have hcol : C *ᵥ Pi.single j (1 : K) ∈ Submodule.span K {C *ᵥ e₀} := by
      rw [hspan]
      exact ⟨Pi.single j 1, rfl⟩
    rcases Submodule.mem_span_singleton.mp hcol with ⟨c, hc⟩
    have hci : ∀ r, c * C r j₀ = C r j := fun r => by
      have hr := congrFun hc r
      simpa [e₀, Matrix.mulVec_single, smul_eq_mul] using hr
    have hcval : c = C i₀ j * (C i₀ j₀)⁻¹ := by
      have h1 := hci i₀
      rw [← h1, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [Matrix.vecMulVec_apply, ← hcval, ← hci i, mul_comm]

/-- Equivalence with Definition 16: `M` is spiky iff `M = B ⊙ C` for blocky `B` and `C.rank ≤ 1`. -/
theorem isSpiky_iff_exists_rank_le_one [Fintype n] [Field K] {M : Matrix m n K} :
    IsSpiky M ↔ ∃ (B C : Matrix m n K), IsBlocky B ∧ C.rank ≤ 1 ∧ M = Matrix.hadamard B C := by
  constructor
  · rintro ⟨B, u, v, hB, rfl⟩
    refine ⟨B, Matrix.vecMulVec u v, hB, ?_, rfl⟩
    have hle : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span K {u} := by
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨v ⬝ᵥ x, ?_⟩
      ext i
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
        mul_left_comm]
    have h1 : Module.finrank K (Submodule.span K {u}) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({u} : Set (m → K))
    exact (Submodule.finrank_mono hle).trans h1
  · rintro ⟨B, C, hB, hC, rfl⟩
    rcases exists_vecMulVec_of_rank_le_one hC with ⟨u, v, rfl⟩
    exact ⟨B, u, v, hB, rfl⟩

/-- Equivalence with Definition 16 for nonempty dimensions: `M` is spiky iff `M = B ⊙ C` for
blocky `B` and a matrix `C` of rank *exactly* `1`. -/
theorem isSpiky_iff_exists_rank_eq_one [Fintype n] [Nonempty m] [Nonempty n] [Field K]
    {M : Matrix m n K} :
    IsSpiky M ↔ ∃ (B C : Matrix m n K), IsBlocky B ∧ C.rank = 1 ∧ M = Matrix.hadamard B C := by
  rw [isSpiky_iff_exists_rank_le_one]
  constructor
  · rintro ⟨B, C, hB, hCrk, rfl⟩
    by_cases h0 : C.rank = 0
    · have hC0 : C = 0 := Matrix.rank_eq_zero_iff.mp h0
      subst hC0
      let J : Matrix m n K := Matrix.of fun _ _ => 1
      have hJle : J.rank ≤ 1 := by
        have hle : LinearMap.range J.mulVecLin ≤ Submodule.span K {fun _ : m => (1 : K)} := by
          rintro _ ⟨x, rfl⟩
          rw [Submodule.mem_span_singleton]
          refine ⟨∑ j, x j, ?_⟩
          ext i
          simp [J, Matrix.mulVec, dotProduct]
        have h1 : Module.finrank K (Submodule.span K {fun _ : m => (1 : K)}) ≤ 1 := by
          simpa using finrank_span_le_card (R := K) ({fun _ : m => (1 : K)} : Set (m → K))
        exact (Submodule.finrank_mono hle).trans h1
      have hJne : J ≠ 0 := by
        intro h
        obtain ⟨i⟩ := ‹Nonempty m›
        obtain ⟨j⟩ := ‹Nonempty n›
        have := congrFun (congrFun h i) j
        simp [J] at this
      have hJpos : 0 < J.rank := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hJne)
      exact ⟨0, J, isBlocky_zero, by omega, by simp⟩
    · exact ⟨B, C, hB, by omega, rfl⟩
  · rintro ⟨B, C, hB, hC, rfl⟩
    exact ⟨B, C, hB, hC.le, rfl⟩

/-- Every spiky matrix has a canonical block representation where `B i j = 1 ↔ M i j ≠ 0`. -/
theorem IsSpiky.exists_tight_blocky [Field K] {M : Matrix m n K} (hM : IsSpiky M) :
    ∃ (k : ℕ) (S : Fin k → Set m) (T : Fin k → Set n) (u : m → K) (v : n → K),
      Pairwise (fun a b => Disjoint (S a) (S b)) ∧ Pairwise (fun a b => Disjoint (T a) (T b)) ∧
        (∀ l, ∀ i ∈ S l, u i ≠ 0) ∧ (∀ l, ∀ j ∈ T l, v j ≠ 0) ∧
        (∀ i j, M i j = @ite K (∃ l, i ∈ S l ∧ j ∈ T l) (Classical.propDecidable _)
          (u i * v j) 0) := by
  classical
  rcases hM with ⟨B, u, v, ⟨k, S, T, hS, hT, hB⟩, rfl⟩
  refine ⟨k, fun l => S l ∩ {i | u i ≠ 0}, fun l => T l ∩ {j | v j ≠ 0}, u, v, ?_, ?_,
    fun _ _ hi => hi.2, fun _ _ hj => hj.2, fun i j => ?_⟩
  · intro a b hab
    exact (hS hab).mono Set.inter_subset_left Set.inter_subset_left
  · intro a b hab
    exact (hT hab).mono Set.inter_subset_left Set.inter_subset_left
  · rw [Matrix.hadamard_apply, hB i j, Matrix.vecMulVec_apply]
    by_cases h : ∃ l, i ∈ S l ∧ j ∈ T l <;> by_cases hu : u i = 0 <;> by_cases hv : v j = 0 <;>
      simp_all

end SpikyLemmas

section RankAPI

variable {m n m' n' K : Type*}

/-- Every matrix over a finite domain is a finite linear combination of blocky matrices. -/
theorem exists_blocky_decomp [Finite m] [Finite n] [Semiring K] (M : Matrix m n K) :
    ∃ (r : ℕ) (α : Fin r → K) (B : Fin r → Matrix m n K),
      (∀ i, IsBlocky (B i)) ∧ M = ∑ i, α i • B i := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let e : m × n ≃ Fin (Fintype.card m * Fintype.card n) :=
    (Fintype.equivFin (m × n)).trans (finCongr (Fintype.card_prod m n))
  refine ⟨Fintype.card m * Fintype.card n,
    fun idx => M (e.symm idx).1 (e.symm idx).2,
    fun idx => Matrix.of fun i j =>
      @ite K (i ∈ ({(e.symm idx).1} : Set m) ∧ j ∈ ({(e.symm idx).2} : Set n))
        (Classical.propDecidable _) 1 0,
    fun idx => isBlocky_rect _ _, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single (e (i, j))]
  · simp
  · intro b _ hb
    have hne : e.symm b ≠ (i, j) := fun h => hb (e.symm.injective (by simpa using h))
    have hnot : ¬ (i = (e.symm b).1 ∧ j = (e.symm b).2) := by
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every matrix over a finite domain is a finite sum of spiky matrices. -/
theorem exists_spiky_decomp [Finite m] [Finite n] [CommSemiring K] (M : Matrix m n K) :
    ∃ (r : ℕ) (S : Fin r → Matrix m n K), (∀ i, IsSpiky (S i)) ∧ M = ∑ i, S i := by
  rcases exists_blocky_decomp M with ⟨r, α, B, hB, rfl⟩
  exact ⟨r, fun i => α i • B i, fun i => (hB i).isSpiky.smul (α i), rfl⟩

theorem blockyRank_le_iff [Finite m] [Finite n] [Semiring K] {M : Matrix m n K} {r : ℕ} :
    blockyRank M ≤ r ↔ ∃ (α : Fin r → K) (B : Fin r → Matrix m n K),
      (∀ i, IsBlocky (B i)) ∧ M = ∑ i, α i • B i := by
  constructor
  · intro h
    set k := blockyRank M with hk
    have hne : {j : ℕ | ∃ (α : Fin j → K) (B : Fin j → Matrix m n K),
        (∀ i, IsBlocky (B i)) ∧ M = ∑ i, α i • B i}.Nonempty := by
      rcases exists_blocky_decomp M with ⟨j, α, B, hB, hM⟩
      exact ⟨j, α, B, hB, hM⟩
    have hmem : k ∈ {j : ℕ | ∃ (α : Fin j → K) (B : Fin j → Matrix m n K),
        (∀ i, IsBlocky (B i)) ∧ M = ∑ i, α i • B i} := hk ▸ Nat.sInf_mem hne
    rcases hmem with ⟨α, B, hB, hM⟩
    refine ⟨fun i => if hi : i.val < k then α ⟨i.val, hi⟩ else 0,
      fun i => if hi : i.val < k then B ⟨i.val, hi⟩ else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hB _
      · exact isBlocky_zero
    · rw [hM]
      symm
      refine Finset.sum_bij_ne_zero (fun i _ hi => (⟨i.val, by
        by_contra hge
        exact hi (by simp [hge])⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro a _ _; exact Finset.mem_univ _
      · intro a₁ _ _ a₂ _ _ hEq
        exact Fin.ext (congrArg (Fin.val (n := k)) hEq)
      · intro b _ hb
        refine ⟨⟨b.val, lt_of_lt_of_le b.isLt h⟩, Finset.mem_univ _, ?_, ?_⟩
        · simpa [b.isLt] using hb
        · ext; rfl
      · intro a _ ha
        have hlt : a.val < k := by
          by_contra hge
          exact ha (by simp [hge])
        simp [hlt]
  · rintro ⟨α, B, hB, hM⟩
    exact Nat.sInf_le ⟨α, B, hB, hM⟩

theorem spikyRank_le_iff [Finite m] [Finite n] [CommSemiring K] {M : Matrix m n K} {r : ℕ} :
    spikyRank M ≤ r ↔ ∃ S : Fin r → Matrix m n K, (∀ i, IsSpiky (S i)) ∧ M = ∑ i, S i := by
  constructor
  · intro h
    set k := spikyRank M with hk
    have hne : {j : ℕ | ∃ S : Fin j → Matrix m n K,
        (∀ i, IsSpiky (S i)) ∧ M = ∑ i, S i}.Nonempty := by
      rcases exists_spiky_decomp M with ⟨j, S, hS, hM⟩
      exact ⟨j, S, hS, hM⟩
    have hmem : k ∈ {j : ℕ | ∃ S : Fin j → Matrix m n K,
        (∀ i, IsSpiky (S i)) ∧ M = ∑ i, S i} := hk ▸ Nat.sInf_mem hne
    rcases hmem with ⟨S, hS, hM⟩
    refine ⟨fun i => if hi : i.val < k then S ⟨i.val, hi⟩ else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hS _
      · exact isSpiky_zero
    · rw [hM]
      symm
      refine Finset.sum_bij_ne_zero (fun i _ hi => (⟨i.val, by
        by_contra hge
        exact hi (by simp [hge])⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro a _ _; exact Finset.mem_univ _
      · intro a₁ _ _ a₂ _ _ hEq
        exact Fin.ext (congrArg (Fin.val (n := k)) hEq)
      · intro b _ hb
        refine ⟨⟨b.val, lt_of_lt_of_le b.isLt h⟩, Finset.mem_univ _, ?_, ?_⟩
        · simpa [b.isLt] using hb
        · ext; rfl
      · intro a _ ha
        have hlt : a.val < k := by
          by_contra hge
          exact ha (by simp [hge])
        simp [hlt]
  · rintro ⟨S, hS, hM⟩
    exact Nat.sInf_le ⟨S, hS, hM⟩

theorem blockyRank_zero [Semiring K] : blockyRank (0 : Matrix m n K) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem spikyRank_zero [Semiring K] : spikyRank (0 : Matrix m n K) = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.sInf_le ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem blockyRank_eq_zero_iff [Finite m] [Finite n] [Semiring K] {M : Matrix m n K} :
    blockyRank M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rcases blockyRank_le_iff.mp h.le with ⟨_, _, _, hM⟩
    simpa using hM
  · rintro rfl; exact blockyRank_zero

theorem spikyRank_eq_zero_iff [Finite m] [Finite n] [CommSemiring K] {M : Matrix m n K} :
    spikyRank M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rcases spikyRank_le_iff.mp h.le with ⟨_, _, hM⟩
    simpa using hM
  · rintro rfl; exact spikyRank_zero

theorem IsBlocky.blockyRank_le_one [Semiring K] {B : Matrix m n K} (hB : IsBlocky B) :
    blockyRank B ≤ 1 :=
  Nat.sInf_le ⟨fun _ => 1, fun _ => B, fun _ => hB, by simp⟩

theorem IsSpiky.spikyRank_le_one [Semiring K] {S : Matrix m n K} (hS : IsSpiky S) :
    spikyRank S ≤ 1 :=
  Nat.sInf_le ⟨fun _ => S, fun _ => hS, by simp⟩

/-- **Fact 18 (Subadditivity of spiky rank)**: `spr(A + B) ≤ spr(A) + spr(B)`. -/
theorem spikyRank_add_le [Finite m] [Finite n] [CommSemiring K] (A B : Matrix m n K) :
    spikyRank (A + B) ≤ spikyRank A + spikyRank B := by
  rcases (spikyRank_le_iff (M := A)).mp le_rfl with ⟨S₁, hS₁, hA⟩
  rcases (spikyRank_le_iff (M := B)).mp le_rfl with ⟨S₂, hS₂, hB⟩
  rw [spikyRank_le_iff]
  refine ⟨Fin.append S₁ S₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hS₁ a
    · simpa using hS₂ b
  · rw [Fin.sum_univ_add]
    simp [hA, hB]

/-- Subadditivity of blocky rank: `br(A + B) ≤ br(A) + br(B)`. -/
theorem blockyRank_add_le [Finite m] [Finite n] [Semiring K] (A B : Matrix m n K) :
    blockyRank (A + B) ≤ blockyRank A + blockyRank B := by
  rcases (blockyRank_le_iff (M := A)).mp le_rfl with ⟨α₁, B₁, hB₁, hA⟩
  rcases (blockyRank_le_iff (M := B)).mp le_rfl with ⟨α₂, B₂, hB₂, hB⟩
  rw [blockyRank_le_iff]
  refine ⟨Fin.append α₁ α₂, Fin.append B₁ B₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa using hB₁ a
    · simpa using hB₂ b
  · rw [Fin.sum_univ_add]
    simp [hA, hB]

/-- Subadditivity of spiky rank over finite sums. -/
theorem spikyRank_sum_le [Finite m] [Finite n] [CommSemiring K] {ι : Type*}
    (s : Finset ι) (f : ι → Matrix m n K) :
    spikyRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spikyRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spikyRank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (spikyRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Scalar multiplication does not increase spiky rank. -/
theorem spikyRank_smul_le [Finite m] [Finite n] [CommSemiring K] (c : K) (A : Matrix m n K) :
    spikyRank (c • A) ≤ spikyRank A := by
  set r := spikyRank A with hr
  rcases (spikyRank_le_iff (M := A) (r := r)).mp hr.le with ⟨S, hS, hA⟩
  rw [spikyRank_le_iff]
  refine ⟨fun i => c • S i, fun i => (hS i).smul c, ?_⟩
  rw [hA, Finset.smul_sum]

/-- **Fact 19 (Part 1)**: `spr(A) ≤ br(A)`. -/
theorem spikyRank_le_blockyRank [Finite m] [Finite n] [CommSemiring K] (A : Matrix m n K) :
    spikyRank A ≤ blockyRank A := by
  rcases (blockyRank_le_iff (M := A)).mp le_rfl with ⟨α, B, hB, hA⟩
  rw [spikyRank_le_iff]
  exact ⟨fun i => α i • B i, fun i => (hB i).isSpiky.smul (α i), hA⟩

/-- **Fact 19 (Part 2)**: `spr(A) ≤ rank(A)` over any field `K`. -/
theorem spikyRank_le_rank [Finite m] [Fintype n] [Field K] (A : Matrix m n K) :
    spikyRank A ≤ A.rank := by
  classical
  set r := A.rank
  let b := Module.finBasisOfFinrankEq K (LinearMap.range A.mulVecLin) (rfl : _ = r)
  let u : Fin r → m → K := fun k => (b k).1
  let v : Fin r → n → K := fun k j => b.repr ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ k
  rw [spikyRank_le_iff]
  refine ⟨fun k => Matrix.vecMulVec (u k) (v k), fun k => isSpiky_vecMulVec _ _, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  have hrep := b.sum_repr ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
  have hval : (∑ k : Fin r, v k j * u k i) = (A *ᵥ Pi.single j (1 : K)) i := by
    have h := congrFun (congrArg Subtype.val hrep) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have hcol : (A *ᵥ Pi.single j (1 : K)) i = A i j := by
    simp [Matrix.mulVec_single]
  rw [← hcol, ← hval]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Submatrices do not increase blocky rank. -/
theorem blockyRank_submatrix_le [Finite m] [Finite n] [Finite m'] [Finite n'] [Semiring K]
    (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    blockyRank (A.submatrix f g) ≤ blockyRank A := by
  rcases (blockyRank_le_iff (M := A)).mp le_rfl with ⟨α, B, hB, hA⟩
  rw [blockyRank_le_iff]
  refine ⟨α, fun i => (B i).submatrix f g, fun i => (hB i).submatrix f g, ?_⟩
  ext i j
  simp [hA, Matrix.submatrix_apply, Matrix.sum_apply]

/-- Submatrices do not increase spiky rank. -/
theorem spikyRank_submatrix_le [Finite m] [Finite n] [Finite m'] [Finite n'] [CommSemiring K]
    (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    spikyRank (A.submatrix f g) ≤ spikyRank A := by
  rcases (spikyRank_le_iff (M := A)).mp le_rfl with ⟨S, hS, hA⟩
  rw [spikyRank_le_iff]
  refine ⟨fun i => (S i).submatrix f g, fun i => (hS i).submatrix f g, ?_⟩
  ext i j
  simp [hA, Matrix.submatrix_apply, Matrix.sum_apply]

/-- Every blocky matrix of a single `n × n` identity has blocky rank `1` when `n ≥ 1`. -/
theorem blockyRank_one [Finite n] [Nonempty n] [DecidableEq n] [Semiring K] [Nontrivial K] :
    blockyRank (1 : Matrix n n K) = 1 := by
  have hle : blockyRank (1 : Matrix n n K) ≤ 1 := isBlocky_one.blockyRank_le_one
  have hne : (1 : Matrix n n K) ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty n›
    have hi := congrFun (congrFun h i) i
    simp at hi
  have hpos : 0 < blockyRank (1 : Matrix n n K) :=
    Nat.pos_of_ne_zero (mt blockyRank_eq_zero_iff.mp hne)
  omega

/-- **Section 1.1 separation (spiky rank)**: Any diagonal matrix has spiky rank at most `1`
(and equal to `1` if nonzero). -/
theorem spikyRank_diagonal_le_one [Finite n] [DecidableEq n] [CommSemiring K] (w : n → K) :
    spikyRank (Matrix.diagonal w) ≤ 1 :=
  (isSpiky_diagonal w).spikyRank_le_one

/-- For any injective diagonal `w : n → K`, every diagonal entry is a subset-sum of the `r`
coefficients in a blocky decomposition, so `|n| ≤ 2 ^ br(diag(w))`. -/
theorem card_le_two_pow_blockyRank_diagonal [Fintype n] [DecidableEq n] [Semiring K]
    {w : n → K} (hinj : Function.Injective w) :
    Fintype.card n ≤ 2 ^ blockyRank (Matrix.diagonal w) := by
  classical
  set r := blockyRank (Matrix.diagonal w) with hr
  rcases (blockyRank_le_iff (M := Matrix.diagonal w) (r := r)).mp hr.le with ⟨α, B, hB, hM⟩
  let f : n → (Fin r → Bool) := fun i k => decide (B k i i = 1)
  have hf : Function.Injective f := by
    intro i j hij
    apply hinj
    have hi : w i = ∑ k : Fin r, α k * B k i i := by
      have h := congrFun (congrFun hM i) i
      simpa [Matrix.diagonal_apply_eq, Matrix.sum_apply, smul_eq_mul] using h
    have hj : w j = ∑ k : Fin r, α k * B k j j := by
      have h := congrFun (congrFun hM j) j
      simpa [Matrix.diagonal_apply_eq, Matrix.sum_apply, smul_eq_mul] using h
    rw [hi, hj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : decide (B k i i = 1) = decide (B k j j = 1) := congrFun hij k
    rcases (hB k).apply_eq_zero_or_one i i with h0 | h1 <;>
      rcases (hB k).apply_eq_zero_or_one j j with h0' | h1'
    · rw [h0, h0']
    · have : B k i i = 1 := of_decide_eq_true (hk.trans (decide_eq_true h1'))
      rw [this, h1']
    · have : B k j j = 1 := of_decide_eq_true (hk.symm.trans (decide_eq_true h1))
      rw [h1, this]
    · rw [h1, h1']
  calc Fintype.card n
      ≤ Fintype.card (Fin r → Bool) := Fintype.card_le_of_injective f hf
    _ = 2 ^ r := by simp

/-- Witness for the Section 1.1 prose remark on `D_n = diag(1, ..., n)`:
for `n = 3`, `diag(1, 2, 3) = 1 • diag(1, 0, 1) + 2 • diag(0, 1, 1)` has blocky rank at most `2`
(strictly less than `3`). -/
theorem blockyRank_diagonal_fin_three_le_two :
    blockyRank (Matrix.diagonal (fun i : Fin 3 => (i.val + 1 : ℝ))) ≤ 2 := by
  rw [blockyRank_le_iff]
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (fun i : Fin 3 => if i = 0 ∨ i = 2 then 1 else 0)
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal (fun i : Fin 3 => if i = 1 ∨ i = 2 then 1 else 0)
  have hB₀ : IsBlocky B₀ := by
    refine ⟨2, fun l => if l = 0 then {0} else {2}, fun l => if l = 0 then {0} else {2},
      ?_, ?_, fun i j => ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp [B₀, Fin.exists_fin_two]
  have hB₁ : IsBlocky B₁ := by
    refine ⟨2, fun l => if l = 0 then {1} else {2}, fun l => if l = 0 then {1} else {2},
      ?_, ?_, fun i j => ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp [B₁, Fin.exists_fin_two]
  refine ⟨![(1 : ℝ), 2], ![B₀, B₁], fun k => by fin_cases k <;> assumption, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B₀, B₁, Fin.sum_univ_two] <;> norm_num

/-- Sharp exactness for diagonal matrices: if the diagonal weights `w : n → ℝ` are `ℚ`-linearly
independent, then `br(diag(w)) = |n|`, while `spr(diag(w)) ≤ 1`. -/
theorem blockyRank_diagonal_eq_card_of_linearIndependent [Fintype n] [DecidableEq n]
    {w : n → ℝ} (hlin : LinearIndependent ℚ w) :
    blockyRank (Matrix.diagonal w) = Fintype.card n := by
  classical
  apply le_antisymm
  · let e := Fintype.equivFin n
    rw [blockyRank_le_iff]
    refine ⟨fun l => w (e.symm l),
      fun l => Matrix.of fun i j =>
        @ite ℝ (i ∈ ({e.symm l} : Set n) ∧ j ∈ ({e.symm l} : Set n))
          (Classical.propDecidable _) 1 0,
      fun l => isBlocky_rect _ _, ?_⟩
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (e i)]
      · simp
      · intro b _ hb
        have : i ≠ e.symm b := fun h => hb (by rw [h, e.apply_symm_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.diagonal_apply_ne _ hij]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ¬ (i = e.symm b ∧ j = e.symm b) := by
        rintro ⟨h1, h2⟩; exact hij (h1.trans h2.symm)
      simp [this]
  · set r := blockyRank (Matrix.diagonal w) with hr
    rcases (blockyRank_le_iff (M := Matrix.diagonal w) (r := r)).mp hr.le with ⟨α, B, hB, hM⟩
    have hmem : Set.range w ⊆ (Submodule.span ℚ (Set.range α) : Set ℝ) := by
      rintro _ ⟨i, rfl⟩
      have hi : w i = ∑ k : Fin r, (if B k i i = 1 then (1 : ℚ) else 0) • α k := by
        have h := congrFun (congrFun hM i) i
        simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul] at h
        rw [h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases (hB k).apply_eq_zero_or_one i i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hi]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hspan : Submodule.span ℚ (Set.range w) ≤ Submodule.span ℚ (Set.range α) :=
      Submodule.span_le.mpr hmem
    have : Module.Finite ℚ (Submodule.span ℚ (Set.range α)) :=
      Module.Finite.span_of_finite ℚ (Set.finite_range α)
    have hfin1 : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = Fintype.card n :=
      finrank_span_eq_card hlin
    have hfin2 : Module.finrank ℚ (Submodule.span ℚ (Set.range α)) ≤ r := by
      calc Module.finrank ℚ (Submodule.span ℚ (Set.range α))
          ≤ (Set.range α).toFinset.card := finrank_span_le_card (R := ℚ) (Set.range α)
        _ = (Finset.univ.image α).card := by congr 1; ext; simp
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    have hmono := Submodule.finrank_mono hspan
    omega

end RankAPI

section SignRankLemmas

variable {m n m' n' : Type*}

theorem sameSign_refl (A : Matrix m n ℝ) : SameSign A A := fun _ _ => rfl

theorem sameSign_symm {A B : Matrix m n ℝ} (h : SameSign A B) : SameSign B A :=
  fun i j => (h i j).symm

theorem sameSign_trans {A B C : Matrix m n ℝ} (h₁ : SameSign A B) (h₂ : SameSign B C) :
    SameSign A C := fun i j => (h₁ i j).trans (h₂ i j)

theorem SameSign.submatrix {A B : Matrix m n ℝ} (h : SameSign A B) (f : m' → m) (g : n' → n) :
    SameSign (A.submatrix f g) (B.submatrix f g) :=
  fun i j => h (f i) (g j)

/-- For matrices with no zero entries, `SameSign A B` is equivalent to `0 < A i j * B i j`. -/
theorem sameSign_iff_mul_pos {A B : Matrix m n ℝ} (hA : ∀ i j, A i j ≠ 0) :
    SameSign A B ↔ ∀ i j, 0 < A i j * B i j := by
  constructor
  · intro h i j
    have hij := h i j
    rcases lt_or_gt_of_ne (hA i j) with hneg | hpos
    · rw [sign_neg hneg] at hij
      rcases lt_trichotomy (B i j) 0 with hBneg | hB0 | hBpos
      · exact mul_pos_of_neg_of_neg hneg hBneg
      · rw [hB0, sign_zero] at hij; exact absurd hij (by decide)
      · rw [sign_pos hBpos] at hij; exact absurd hij (by decide)
    · rw [sign_pos hpos] at hij
      rcases lt_trichotomy (B i j) 0 with hBneg | hB0 | hBpos
      · rw [sign_neg hBneg] at hij; exact absurd hij (by decide)
      · rw [hB0, sign_zero] at hij; exact absurd hij (by decide)
      · exact mul_pos hpos hBpos
  · intro h i j
    have hij := h i j
    rcases lt_or_gt_of_ne (hA i j) with hneg | hpos
    · have hBneg : B i j < 0 := by nlinarith
      rw [sign_neg hneg, sign_neg hBneg]
    · have hBpos : 0 < B i j := by nlinarith
      rw [sign_pos hpos, sign_pos hBpos]

theorem signBlockyRank_le_iff {A : Matrix m n ℝ} {r : ℕ} :
    signBlockyRank A ≤ r ↔ ∃ B : Matrix m n ℝ, SameSign A B ∧ blockyRank B ≤ r := by
  constructor
  · intro h
    have hne : {k : ℕ | ∃ B : Matrix m n ℝ, SameSign A B ∧ blockyRank B ≤ k}.Nonempty :=
      ⟨blockyRank A, A, sameSign_refl A, le_rfl⟩
    obtain ⟨B, hAB, hB⟩ := Nat.sInf_mem hne
    exact ⟨B, hAB, hB.trans h⟩
  · rintro ⟨B, hAB, hB⟩
    exact Nat.sInf_le ⟨B, hAB, hB⟩

theorem signSpikyRank_le_iff {A : Matrix m n ℝ} {r : ℕ} :
    signSpikyRank A ≤ r ↔ ∃ B : Matrix m n ℝ, SameSign A B ∧ spikyRank B ≤ r := by
  constructor
  · intro h
    have hne : {k : ℕ | ∃ B : Matrix m n ℝ, SameSign A B ∧ spikyRank B ≤ k}.Nonempty :=
      ⟨spikyRank A, A, sameSign_refl A, le_rfl⟩
    obtain ⟨B, hAB, hB⟩ := Nat.sInf_mem hne
    exact ⟨B, hAB, hB.trans h⟩
  · rintro ⟨B, hAB, hB⟩
    exact Nat.sInf_le ⟨B, hAB, hB⟩

/-- **Fact 21 (Part 1)**: `br_±(A) ≤ br(A)`. -/
theorem signBlockyRank_le_blockyRank (A : Matrix m n ℝ) : signBlockyRank A ≤ blockyRank A :=
  signBlockyRank_le_iff.mpr ⟨A, sameSign_refl A, le_rfl⟩

/-- **Fact 21 (Part 2)**: `spr_±(A) ≤ spr(A)`. -/
theorem signSpikyRank_le_spikyRank (A : Matrix m n ℝ) : signSpikyRank A ≤ spikyRank A :=
  signSpikyRank_le_iff.mpr ⟨A, sameSign_refl A, le_rfl⟩

/-- Submatrices do not increase sign spiky rank. -/
theorem signSpikyRank_submatrix_le [Finite m] [Finite n] [Finite m'] [Finite n']
    (A : Matrix m n ℝ) (f : m' → m) (g : n' → n) :
    signSpikyRank (A.submatrix f g) ≤ signSpikyRank A := by
  rcases (signSpikyRank_le_iff (A := A)).mp le_rfl with ⟨B, hAB, hB⟩
  exact signSpikyRank_le_iff.mpr
    ⟨B.submatrix f g, hAB.submatrix f g, (spikyRank_submatrix_le B f g).trans hB⟩

end SignRankLemmas

end Papers.lipics_icalp_2026_106
