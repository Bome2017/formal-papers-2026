module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307
   (v1, 2026-04-16), https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.Hamming

/-!
# CSS Decomposition, Latent/Non-Latent Distances, and APM Specialization

Core definitions and foundational lemmas for Calderbank--Shor--Steane (CSS) codes decomposed into
active and latent parity-check matrices, their overall, latent, and non-latent minimum distances,
and the affine-permutation-matrix (APM) LDPC specialization.

## Main declarations

* `Papers.arxiv_2604_15307.hammingWeight`, `Papers.arxiv_2604_15307.indicatorVec`:
  binary Hamming weight (agreeing with `hammingNorm`) and indicator vectors of finite supports.
* `Papers.arxiv_2604_15307.rowSpace_eq_ker_euclideanDual`,
  `Papers.arxiv_2604_15307.not_mem_generatedBy_of_dotProduct`,
  `Papers.arxiv_2604_15307.generatedBy_le_checkedBy_iff_mul_transpose`:
  duality and orthogonality bridges between matrix row spaces and parity-check kernels.
* `Papers.arxiv_2604_15307.CSSDecomposition`:
  parent, active, and latent parity-check decomposition `(H_X, \tilde{H}_X, H_Z, \tilde{H}_Z)`
  with `HXHat`, `HZHat`, `codeX`, `codeZ`, `logicalRepsX`, `logicalRepsZ`, and extended distances
  `distX`, `distZ`, `distXLat`, `distZLat`, `distXNLat`, `distZNLat`.
* `Papers.arxiv_2604_15307.CSSDecomposition.distX_eq_min_lat_nlat`,
  `Papers.arxiv_2604_15307.CSSDecomposition.distZ_eq_min_lat_nlat`:
  decomposition of CSS minimum distances into latent and non-latent minima.
* `Papers.arxiv_2604_15307.APMFamily`, `Papers.arxiv_2604_15307.AffineAPMFamily`:
  structured APM-LDPC family indexed by `ZMod M` with lift size `P`, block matrices,
  `toCSSDecomposition`, mixed products `psi`, active residue set `activeResidues`, affine
  permutation matrices `affinePerm` and `affineAPM`, and modulo-`Q` affine quotient families.

## Source correspondence

* Section 2, Definition 2.1:
  `CSSDecomposition`, `CSSDecomposition.codeX_euclideanDual_le_codeZ_iff`,
  `CSSDecomposition.codeZ_euclideanDual_le_codeX_iff`, `CSSDecomposition.distX`,
  `CSSDecomposition.distZ`, `CSSDecomposition.distXLat`, `CSSDecomposition.distZLat`,
  `CSSDecomposition.distXNLat`, `CSSDecomposition.distZNLat`,
  `CSSDecomposition.distX_eq_min_lat_nlat`, `CSSDecomposition.distZ_eq_min_lat_nlat`.
* Section 3:
  `APMFamily`, `APMFamily.HXHatBlock`, `APMFamily.HZHatBlock`, `APMFamily.HXBlock`,
  `APMFamily.HXLatBlock`, `APMFamily.HZBlock`, `APMFamily.HZLatBlock`,
  `APMFamily.toCSSDecomposition`, `APMFamily.psi`, `activeResidues`,
  `APMFamily.toCSSDecomposition_orthog_iff`, `affinePerm`, `affineAPM`,
  `affineAPM_mul`, `affineAPM_transpose`, `affineAPM_comm_iff`,
  `AffineAPMFamily`, `AffineAPMFamily.toAPMFamily`, `AffineAPMFamily.quotient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

/-! ### Binary Hamming weight and indicator vectors -/

/-- The Hamming weight of a binary vector `x : ι → ZMod 2`, i.e., the number of nonzero
coordinates of `x`. -/
def hammingWeight {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ x i ≠ 0).card

/-- Defining equation for `hammingWeight`. -/
theorem hammingWeight_def {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingWeight x = (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  unfold hammingWeight
  rfl

/-- The binary Hamming weight coincides with `hammingNorm`. -/
theorem hammingWeight_eq_hammingNorm {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingWeight x = hammingNorm x := by
  unfold hammingWeight
  rfl

/-- The Hamming weight of the zero vector is zero. -/
@[simp]
theorem hammingWeight_zero {ι : Type*} [Fintype ι] :
    hammingWeight (0 : ι → ZMod 2) = 0 := by
  rw [hammingWeight_eq_hammingNorm, hammingNorm_zero]

/-- A binary vector has Hamming weight zero if and only if it is the zero vector. -/
@[simp]
theorem hammingWeight_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingWeight x = 0 ↔ x = 0 := by
  rw [hammingWeight_eq_hammingNorm, hammingNorm_eq_zero]

/-- A binary vector has positive Hamming weight if and only if it is nonzero. -/
@[simp]
theorem hammingWeight_pos_iff {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    0 < hammingWeight x ↔ x ≠ 0 := by
  rw [hammingWeight_eq_hammingNorm, hammingNorm_pos_iff]

/-- The Hamming weight of a binary vector is at most the number of coordinates. -/
theorem hammingWeight_le_card {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingWeight x ≤ Fintype.card ι := by
  rw [hammingWeight_eq_hammingNorm]
  exact hammingNorm_le_card_fintype

/-- Subadditivity of binary Hamming weight under addition. -/
theorem hammingWeight_add_le {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  classical
  rw [hammingWeight_def, hammingWeight_def, hammingWeight_def, ← Finset.card_union_add_card_inter]
  refine le_trans (Finset.card_le_card fun i hi ↦ ?_) (Nat.le_add_right _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
    Finset.mem_union] at hi ⊢
  by_contra! h
  exact hi (by rw [h.1, h.2, add_zero])

/-- Reindexing coordinates by an equivalence preserves Hamming weight. -/
theorem hammingWeight_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : κ → ZMod 2) :
    hammingWeight (x ∘ e) = hammingWeight x := by
  rw [hammingWeight_def, hammingWeight_def]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun k hk ↦ ⟨e.symm k, ?_, e.apply_symm_apply k⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      e.apply_symm_apply] at hk ⊢
    exact hk

/-- The binary indicator vector of a finite subset `S : Finset ι`. -/
def indicatorVec {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι → ZMod 2 :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Coordinate evaluation of an indicator vector. -/
@[simp]
theorem indicatorVec_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by
  unfold indicatorVec
  rfl

/-- The indicator vector of the empty set is the zero vector. -/
@[simp]
theorem indicatorVec_empty {ι : Type*} [DecidableEq ι] :
    indicatorVec (∅ : Finset ι) = 0 := by
  ext i
  simp [indicatorVec_apply]

/-- The Hamming weight of an indicator vector equals the cardinality of its support. -/
@[simp]
theorem hammingWeight_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hammingWeight (indicatorVec S) = S.card := by
  rw [hammingWeight_def]
  congr 1
  ext i
  simp [indicatorVec_apply]

/-- Over `\mathbb{F}_2`, the indicator vector of a symmetric difference equals the sum of the
individual indicator vectors. -/
theorem indicatorVec_symmDiff {ι : Type*} [DecidableEq ι] (S₁ S₂ : Finset ι) :
    indicatorVec (symmDiff S₁ S₂) = indicatorVec S₁ + indicatorVec S₂ := by
  ext i
  simp only [indicatorVec_apply, Pi.add_apply]
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
    simp only [Finset.mem_symmDiff, h1, h2, ↓reduceIte, not_false_eq_true, not_true_eq_false] <;>
    decide

/-- The map sending a finite support to its binary indicator vector is injective. -/
theorem indicatorVec_injective {ι : Type*} [DecidableEq ι] :
    Function.Injective (indicatorVec (ι := ι)) := by
  intro S₁ S₂ h
  ext i
  have hi := congrFun h i
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
    simp [indicatorVec_apply, h1, h2] at hi ⊢

/-- An indicator vector is zero if and only if its support is empty. -/
@[simp]
theorem indicatorVec_eq_zero_iff {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    indicatorVec S = 0 ↔ S = ∅ := by
  rw [← indicatorVec_empty (ι := ι)]
  exact indicatorVec_injective.eq_iff

/-- Dot product with an indicator vector on the right sums the entries over the support. -/
theorem dotProduct_indicatorVec_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod 2) (S : Finset ι) :
    dotProduct x (indicatorVec S) = ∑ i ∈ S, x i := by
  simp [dotProduct, indicatorVec_apply]

/-- Dot product with an indicator vector on the left sums the entries over the support. -/
theorem dotProduct_indicatorVec_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → ZMod 2) :
    dotProduct (indicatorVec S) x = ∑ i ∈ S, x i := by
  rw [dotProduct_comm, dotProduct_indicatorVec_right]

/-! ### CSS linear algebra helpers -/

/-- Over a field, the row space of a matrix equals the Euclidean dual of its kernel. -/
theorem rowSpace_eq_ker_euclideanDual {F ι ρ : Type*} [Field F] [Fintype ι] [Fintype ρ]
    (A : Matrix ρ ι F) :
    A.generatedBy = A.checkedBy.euclideanDual := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

/-- Witness criterion for non-membership in a matrix row space: if `A *ᵥ w = 0` and
`dotProduct x w = 1`, then `x ∉ A.generatedBy`. -/
theorem not_mem_generatedBy_of_dotProduct {F ι ρ : Type*} [Field F] [Fintype ι] [Fintype ρ]
    (A : Matrix ρ ι F) {x w : ι → F} (hw : A *ᵥ w = 0) (hxw : dotProduct x w = 1) :
    x ∉ A.generatedBy := by
  rw [rowSpace_eq_ker_euclideanDual, Submodule.mem_euclideanDual']
  intro h
  have h0 : dotProduct x w = 0 := h w (Matrix.mem_checkedBy_iff.mpr hw)
  exact one_ne_zero (hxw.symm.trans h0)

/-- The row space of `G` lies in the kernel of `H` if and only if `G * Hᵀ = 0`. -/
theorem generatedBy_le_checkedBy_iff_mul_transpose
    {F ι ρ σ : Type*} [Field F] [Fintype ι] [Fintype ρ]
    (G : Matrix ρ ι F) (H : Matrix σ ι F) :
    G.generatedBy ≤ H.checkedBy ↔ G * H.transpose = 0 := by
  rw [Matrix.generatedBy_le_checkedBy_iff, ← Matrix.transpose_eq_zero,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### Extended minimum weight -/

/-- Minimum Hamming weight over a set of binary vectors, taking values in `ℕ∞` (with `⊤` for
the empty set). -/
noncomputable def minWeight {ι : Type*} [Fintype ι] (S : Set (ι → ZMod 2)) : ℕ∞ :=
  sInf ((fun x ↦ (hammingWeight x : ℕ∞)) '' S)

/-- Defining equation for `minWeight`. -/
theorem minWeight_def {ι : Type*} [Fintype ι] (S : Set (ι → ZMod 2)) :
    minWeight S = sInf ((fun x ↦ (hammingWeight x : ℕ∞)) '' S) := by
  unfold minWeight
  rfl

/-- The minimum weight of the empty set is `⊤`. -/
@[simp]
theorem minWeight_empty {ι : Type*} [Fintype ι] :
    minWeight (∅ : Set (ι → ZMod 2)) = ⊤ := by
  simp [minWeight_def]

/-- Every element of `S` upper-bounds `minWeight S` by its Hamming weight. -/
theorem minWeight_le {ι : Type*} [Fintype ι] {S : Set (ι → ZMod 2)} {x : ι → ZMod 2}
    (hx : x ∈ S) :
    minWeight S ≤ hammingWeight x :=
  sInf_le ⟨x, hx, rfl⟩

/-- A lower bound on the Hamming weight of all vectors in `S` bounds `minWeight S` from below. -/
theorem le_minWeight {ι : Type*} [Fintype ι] {S : Set (ι → ZMod 2)} {d : ℕ∞}
    (hd : ∀ x ∈ S, d ≤ hammingWeight x) :
    d ≤ minWeight S :=
  le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ hd x hx

/-- The minimum weight of a union is the minimum of the individual minimum weights. -/
theorem minWeight_union {ι : Type*} [Fintype ι] (S T : Set (ι → ZMod 2)) :
    minWeight (S ∪ T) = min (minWeight S) (minWeight T) := by
  rw [minWeight_def, Set.image_union, sInf_union, ← minWeight_def, ← minWeight_def]

/-- Every nonempty set of binary vectors attains its minimum Hamming weight. -/
theorem exists_hammingWeight_eq_minWeight {ι : Type*} [Fintype ι]
    {S : Set (ι → ZMod 2)} (hS : S.Nonempty) :
    ∃ x ∈ S, (hammingWeight x : ℕ∞) = minWeight S := by
  obtain ⟨x₀, hx₀⟩ := hS
  let K : Set ℕ := {w : ℕ | ∃ x ∈ S, hammingWeight x = w}
  have hK : K.Nonempty := ⟨hammingWeight x₀, x₀, hx₀, rfl⟩
  obtain ⟨x, hxS, hxw⟩ := Nat.sInf_mem hK
  refine ⟨x, hxS, le_antisymm ?_ (minWeight_le hxS)⟩
  apply le_minWeight
  intro y hy
  rw [hxw]
  exact Nat.cast_le.mpr (Nat.sInf_le ⟨y, hy, rfl⟩)

/-- For a nonzero linear code, the extended minimum weight of its nonzero codewords equals its
classical `Set.hammingMinDist`. -/
theorem minWeight_eq_hammingMinDist {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (hC : C ≠ ⊥) :
    minWeight {x ∈ (C : Set (ι → ZMod 2)) | x ≠ 0} =
      (Set.hammingMinDist (C : Set (ι → ZMod 2)) : ℕ∞) := by
  have hE : C.toAddSubgroup ≠ ⊥ := by
    intro h
    apply hC
    ext x
    exact SetLike.ext_iff.mp h x
  rw [show (C : Set (ι → ZMod 2)) = C.toAddSubgroup from rfl,
    Set.hammingMinDist_eq_sInf_hammingNorm (E := C.toAddSubgroup)]
  set K : Set ℕ := {d | ∃ x ∈ C.toAddSubgroup, x ≠ 0 ∧ hammingNorm x = d}
  have hK : K.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hE
    exact ⟨hammingNorm x, x, hx, hx0, rfl⟩
  obtain ⟨x, hx, hx0, hxw⟩ := Nat.sInf_mem hK
  have hxmem : x ∈ {x ∈ (C : Set (ι → ZMod 2)) | x ≠ 0} := ⟨hx, hx0⟩
  apply le_antisymm
  · calc minWeight {x ∈ (C : Set (ι → ZMod 2)) | x ≠ 0}
        ≤ hammingWeight x := minWeight_le hxmem
      _ = ((sInf K : ℕ) : ℕ∞) := by rw [hammingWeight_eq_hammingNorm, hxw]
  · apply le_minWeight
    rintro y ⟨hyC, hy0⟩
    rw [hammingWeight_eq_hammingNorm]
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨y, hyC, hy0, rfl⟩)

/-! ### CSS decomposition and latent/non-latent distances (Section 2, Definition 2.1) -/

/-- Active and latent parity-check decomposition `(H_X, \tilde{H}_X, H_Z, \tilde{H}_Z)` of a
binary CSS code on `n` qubits. -/
@[ext]
structure CSSDecomposition (rX rXLat rZ rZLat n : ℕ) where
  /-- Active `X`-type parity-check matrix `H_X`. -/
  HX : Matrix (Fin rX) (Fin n) (ZMod 2)
  /-- Latent `X`-type matrix `\tilde{H}_X`. -/
  HXLat : Matrix (Fin rXLat) (Fin n) (ZMod 2)
  /-- Active `Z`-type parity-check matrix `H_Z`. -/
  HZ : Matrix (Fin rZ) (Fin n) (ZMod 2)
  /-- Latent `Z`-type matrix `\tilde{H}_Z`. -/
  HZLat : Matrix (Fin rZLat) (Fin n) (ZMod 2)

namespace CSSDecomposition

variable {rX rXLat rZ rZLat n : ℕ}

private lemma generatedBy_submatrix_rows {F ι ρ ρ' : Type*} [Field F] [Fintype ρ] [Fintype ρ']
    (A : Matrix ρ ι F) (e : ρ' ≃ ρ) :
    (A.submatrix e id).generatedBy = A.generatedBy := by
  ext x
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a ∘ e.symm, ?_⟩
    ext j
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]
    exact (Fintype.sum_equiv e (fun i ↦ a i * A (e i) j)
      (fun i ↦ a (e.symm i) * A i j) (fun i ↦ by simp)).symm
  · rintro ⟨a, rfl⟩
    refine ⟨a ∘ e, ?_⟩
    ext j
    simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]
    exact Fintype.sum_equiv e (fun i ↦ a (e i) * A (e i) j)
      (fun i ↦ a i * A i j) (fun _ ↦ rfl)

private lemma checkedBy_submatrix_rows {F ι ρ ρ' : Type*} [Field F] [Fintype ι]
    (A : Matrix ρ ι F) (e : ρ' ≃ ρ) :
    (A.submatrix e id).checkedBy = A.checkedBy := by
  ext x
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    ext i
    have hi := congrFun h (e.symm i)
    simpa [Matrix.mulVec, dotProduct] using hi
  · intro h
    ext i
    have hi := congrFun h (e i)
    simpa [Matrix.mulVec, dotProduct] using hi

private lemma generatedBy_fromRows {F ι ρ₁ ρ₂ : Type*} [Field F] [Fintype ρ₁] [Fintype ρ₂]
    (A₁ : Matrix ρ₁ ι F) (A₂ : Matrix ρ₂ ι F) :
    (Matrix.fromRows A₁ A₂).generatedBy = A₁.generatedBy ⊔ A₂.generatedBy := by
  ext x
  rw [Submodule.mem_sup]
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v ∘ Sum.inl ᵥ* A₁, ⟨v ∘ Sum.inl, rfl⟩,
      v ∘ Sum.inr ᵥ* A₂, ⟨v ∘ Sum.inr, rfl⟩, (Matrix.vecMul_fromRows A₁ A₂ v).symm⟩
  · rintro ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩
    exact ⟨Sum.elim v₁ v₂, Matrix.sumElim_vecMul_fromRows A₁ A₂ v₁ v₂⟩

private lemma checkedBy_fromRows {F ι ρ₁ ρ₂ : Type*} [Field F] [Fintype ι]
    (A₁ : Matrix ρ₁ ι F) (A₂ : Matrix ρ₂ ι F) :
    (Matrix.fromRows A₁ A₂).checkedBy = A₁.checkedBy ⊓ A₂.checkedBy := by
  ext x
  simp only [Submodule.mem_inf, Matrix.mem_checkedBy_iff, Matrix.fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
  · rintro ⟨h1, h2⟩
    ext (i | i) <;> simp [h1, h2]

/-- Parent `X`-type matrix `\hat{H}_X` formed by stacking `H_X` above `\tilde{H}_X`. -/
def HXHat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    Matrix (Fin (rX + rXLat)) (Fin n) (ZMod 2) :=
  (Matrix.fromRows C.HX C.HXLat).submatrix finSumFinEquiv.symm id

/-- Parent `Z`-type matrix `\hat{H}_Z` formed by stacking `H_Z` above `\tilde{H}_Z`. -/
def HZHat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    Matrix (Fin (rZ + rZLat)) (Fin n) (ZMod 2) :=
  (Matrix.fromRows C.HZ C.HZLat).submatrix finSumFinEquiv.symm id

/-- Defining equation for `HXHat`. -/
theorem HXHat_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.HXHat = (Matrix.fromRows C.HX C.HXLat).submatrix finSumFinEquiv.symm id := by
  unfold HXHat
  rfl

/-- Defining equation for `HZHat`. -/
theorem HZHat_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.HZHat = (Matrix.fromRows C.HZ C.HZLat).submatrix finSumFinEquiv.symm id := by
  unfold HZHat
  rfl

/-- Active row entry evaluation of `HXHat`. -/
@[simp]
theorem HXHat_castAdd (C : CSSDecomposition rX rXLat rZ rZLat n)
    (i : Fin rX) (j : Fin n) :
    C.HXHat (Fin.castAdd rXLat i) j = C.HX i j := by
  simp [HXHat_def]

/-- Latent row entry evaluation of `HXHat`. -/
@[simp]
theorem HXHat_natAdd (C : CSSDecomposition rX rXLat rZ rZLat n)
    (i : Fin rXLat) (j : Fin n) :
    C.HXHat (Fin.natAdd rX i) j = C.HXLat i j := by
  simp [HXHat_def]

/-- Active row entry evaluation of `HZHat`. -/
@[simp]
theorem HZHat_castAdd (C : CSSDecomposition rX rXLat rZ rZLat n)
    (i : Fin rZ) (j : Fin n) :
    C.HZHat (Fin.castAdd rZLat i) j = C.HZ i j := by
  simp [HZHat_def]

/-- Latent row entry evaluation of `HZHat`. -/
@[simp]
theorem HZHat_natAdd (C : CSSDecomposition rX rXLat rZ rZLat n)
    (i : Fin rZLat) (j : Fin n) :
    C.HZHat (Fin.natAdd rZ i) j = C.HZLat i j := by
  simp [HZHat_def]

/-- The row space of `\hat{H}_X` is the supremum of the active and latent `X` row spaces. -/
theorem HXHat_generatedBy (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.HXHat.generatedBy = C.HX.generatedBy ⊔ C.HXLat.generatedBy := by
  rw [HXHat_def, generatedBy_submatrix_rows, generatedBy_fromRows]

/-- The row space of `\hat{H}_Z` is the supremum of the active and latent `Z` row spaces. -/
theorem HZHat_generatedBy (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.HZHat.generatedBy = C.HZ.generatedBy ⊔ C.HZLat.generatedBy := by
  rw [HZHat_def, generatedBy_submatrix_rows, generatedBy_fromRows]

/-- The kernel of `\hat{H}_X` is the intersection of the active and latent `X` kernels. -/
theorem HXHat_checkedBy (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.HXHat.checkedBy = C.HX.checkedBy ⊓ C.HXLat.checkedBy := by
  rw [HXHat_def, checkedBy_submatrix_rows, checkedBy_fromRows]

/-- The kernel of `\hat{H}_Z` is the intersection of the active and latent `Z` kernels. -/
theorem HZHat_checkedBy (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.HZHat.checkedBy = C.HZ.checkedBy ⊓ C.HZLat.checkedBy := by
  rw [HZHat_def, checkedBy_submatrix_rows, checkedBy_fromRows]

/-- The constituent `X` code `C_X := \mathrm{Ker}(H_X)`. -/
def codeX (C : CSSDecomposition rX rXLat rZ rZLat n) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  C.HX.checkedBy

/-- The constituent `Z` code `C_Z := \mathrm{Ker}(H_Z)`. -/
def codeZ (C : CSSDecomposition rX rXLat rZ rZLat n) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  C.HZ.checkedBy

/-- Defining equation for `codeX`. -/
theorem codeX_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.codeX = C.HX.checkedBy := by
  unfold codeX
  rfl

/-- Defining equation for `codeZ`. -/
theorem codeZ_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.codeZ = C.HZ.checkedBy := by
  unfold codeZ
  rfl

/-- Membership characterization for `codeX`. -/
@[simp]
theorem mem_codeX_iff (C : CSSDecomposition rX rXLat rZ rZLat n) (x : Fin n → ZMod 2) :
    x ∈ C.codeX ↔ C.HX *ᵥ x = 0 := by
  rw [codeX_def, Matrix.mem_checkedBy_iff]

/-- Membership characterization for `codeZ`. -/
@[simp]
theorem mem_codeZ_iff (C : CSSDecomposition rX rXLat rZ rZLat n) (z : Fin n → ZMod 2) :
    z ∈ C.codeZ ↔ C.HZ *ᵥ z = 0 := by
  rw [codeZ_def, Matrix.mem_checkedBy_iff]

/-- The Euclidean dual `C_X^\perp` equals the row space of `H_X`. -/
theorem codeX_euclideanDual (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.codeX.euclideanDual = C.HX.generatedBy := by
  rw [codeX_def]
  exact (rowSpace_eq_ker_euclideanDual C.HX).symm

/-- The Euclidean dual `C_Z^\perp` equals the row space of `H_Z`. -/
theorem codeZ_euclideanDual (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.codeZ.euclideanDual = C.HZ.generatedBy := by
  rw [codeZ_def]
  exact (rowSpace_eq_ker_euclideanDual C.HZ).symm

/-- The `X`-stabilizer space `C_X^\perp = \mathrm{Row}(H_X)` is contained in
`C_Z = \mathrm{Ker}(H_Z)` if and only if `H_X H_Z^{\mathsf T} = 0`. -/
theorem codeX_euclideanDual_le_codeZ_iff (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.codeX.euclideanDual ≤ C.codeZ ↔ C.HX * C.HZ.transpose = 0 := by
  rw [codeX_euclideanDual, codeZ_def, generatedBy_le_checkedBy_iff_mul_transpose]

/-- The `Z`-stabilizer space `C_Z^\perp = \mathrm{Row}(H_Z)` is contained in
`C_X = \mathrm{Ker}(H_X)` if and only if `H_X H_Z^{\mathsf T} = 0`. -/
theorem codeZ_euclideanDual_le_codeX_iff (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.codeZ.euclideanDual ≤ C.codeX ↔ C.HX * C.HZ.transpose = 0 := by
  rw [codeZ_euclideanDual, codeX_def, generatedBy_le_checkedBy_iff_mul_transpose,
    ← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Set of nontrivial `X`-type logical representatives `C_Z \setminus C_X^\perp`. -/
def logicalRepsX (C : CSSDecomposition rX rXLat rZ rZLat n) :
    Set (Fin n → ZMod 2) :=
  (C.codeZ : Set (Fin n → ZMod 2)) \ (C.codeX.euclideanDual : Set (Fin n → ZMod 2))

/-- Set of nontrivial `Z`-type logical representatives `C_X \setminus C_Z^\perp`. -/
def logicalRepsZ (C : CSSDecomposition rX rXLat rZ rZLat n) :
    Set (Fin n → ZMod 2) :=
  (C.codeX : Set (Fin n → ZMod 2)) \ (C.codeZ.euclideanDual : Set (Fin n → ZMod 2))

/-- Membership in `logicalRepsX` means zero `H_Z`-syndrome and non-membership in
`\mathrm{Row}(H_X)`. -/
@[simp]
theorem mem_logicalRepsX_iff (C : CSSDecomposition rX rXLat rZ rZLat n)
    (x : Fin n → ZMod 2) :
    x ∈ C.logicalRepsX ↔ C.HZ *ᵥ x = 0 ∧ x ∉ C.HX.generatedBy := by
  unfold logicalRepsX
  simp [codeX_euclideanDual]

/-- Membership in `logicalRepsZ` means zero `H_X`-syndrome and non-membership in
`\mathrm{Row}(H_Z)`. -/
@[simp]
theorem mem_logicalRepsZ_iff (C : CSSDecomposition rX rXLat rZ rZLat n)
    (z : Fin n → ZMod 2) :
    z ∈ C.logicalRepsZ ↔ C.HX *ᵥ z = 0 ∧ z ∉ C.HZ.generatedBy := by
  unfold logicalRepsZ
  simp [codeZ_euclideanDual]

/-- Overall `X`-type CSS minimum distance
`d_X = \min\{\mathrm{wt}(x) : x \in C_Z \setminus C_X^\perp\}`. -/
noncomputable def distX (C : CSSDecomposition rX rXLat rZ rZLat n) : ℕ∞ :=
  minWeight C.logicalRepsX

/-- Overall `Z`-type CSS minimum distance
`d_Z = \min\{\mathrm{wt}(z) : z \in C_X \setminus C_Z^\perp\}`. -/
noncomputable def distZ (C : CSSDecomposition rX rXLat rZ rZLat n) : ℕ∞ :=
  minWeight C.logicalRepsZ

/-- Latent `X`-type minimum distance `d_X^{(\mathrm{lat})}`. -/
noncomputable def distXLat (C : CSSDecomposition rX rXLat rZ rZLat n) : ℕ∞ :=
  minWeight (C.logicalRepsX ∩ (C.HXLat.generatedBy : Set (Fin n → ZMod 2)))

/-- Latent `Z`-type minimum distance `d_Z^{(\mathrm{lat})}`. -/
noncomputable def distZLat (C : CSSDecomposition rX rXLat rZ rZLat n) : ℕ∞ :=
  minWeight (C.logicalRepsZ ∩ (C.HZLat.generatedBy : Set (Fin n → ZMod 2)))

/-- Non-latent `X`-type minimum distance `d_X^{(\mathrm{nlat})}`. -/
noncomputable def distXNLat (C : CSSDecomposition rX rXLat rZ rZLat n) : ℕ∞ :=
  minWeight (C.logicalRepsX \ (C.HXLat.generatedBy : Set (Fin n → ZMod 2)))

/-- Non-latent `Z`-type minimum distance `d_Z^{(\mathrm{nlat})}`. -/
noncomputable def distZNLat (C : CSSDecomposition rX rXLat rZ rZLat n) : ℕ∞ :=
  minWeight (C.logicalRepsZ \ (C.HZLat.generatedBy : Set (Fin n → ZMod 2)))

/-- Defining equation for `distX`. -/
theorem distX_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distX = minWeight C.logicalRepsX := by
  unfold distX
  rfl

/-- Defining equation for `distZ`. -/
theorem distZ_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZ = minWeight C.logicalRepsZ := by
  unfold distZ
  rfl

/-- Defining equation for `distXLat`. -/
theorem distXLat_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distXLat = minWeight (C.logicalRepsX ∩ (C.HXLat.generatedBy : Set (Fin n → ZMod 2))) := by
  unfold distXLat
  rfl

/-- Defining equation for `distZLat`. -/
theorem distZLat_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZLat = minWeight (C.logicalRepsZ ∩ (C.HZLat.generatedBy : Set (Fin n → ZMod 2))) := by
  unfold distZLat
  rfl

/-- Defining equation for `distXNLat`. -/
theorem distXNLat_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distXNLat = minWeight (C.logicalRepsX \ (C.HXLat.generatedBy : Set (Fin n → ZMod 2))) := by
  unfold distXNLat
  rfl

/-- Defining equation for `distZNLat`. -/
theorem distZNLat_def (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZNLat = minWeight (C.logicalRepsZ \ (C.HZLat.generatedBy : Set (Fin n → ZMod 2))) := by
  unfold distZNLat
  rfl

/-- Decomposition of the overall `X` distance as the minimum of latent and non-latent `X`
distances: `d_X = \min\{d_X^{(\mathrm{lat})}, d_X^{(\mathrm{nlat})}\}`. -/
theorem distX_eq_min_lat_nlat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distX = min C.distXLat C.distXNLat := by
  rw [distX_def, distXLat_def, distXNLat_def, ← minWeight_union, Set.inter_union_sdiff]

/-- Decomposition of the overall `Z` distance as the minimum of latent and non-latent `Z`
distances: `d_Z = \min\{d_Z^{(\mathrm{lat})}, d_Z^{(\mathrm{nlat})}\}`. -/
theorem distZ_eq_min_lat_nlat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZ = min C.distZLat C.distZNLat := by
  rw [distZ_def, distZLat_def, distZNLat_def, ← minWeight_union, Set.inter_union_sdiff]

/-- The overall `X` distance is at most the latent `X` distance. -/
theorem distX_le_distXLat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distX ≤ C.distXLat := by
  rw [C.distX_eq_min_lat_nlat]
  exact min_le_left _ _

/-- The overall `X` distance is at most the non-latent `X` distance. -/
theorem distX_le_distXNLat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distX ≤ C.distXNLat := by
  rw [C.distX_eq_min_lat_nlat]
  exact min_le_right _ _

/-- The overall `Z` distance is at most the latent `Z` distance. -/
theorem distZ_le_distZLat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZ ≤ C.distZLat := by
  rw [C.distZ_eq_min_lat_nlat]
  exact min_le_left _ _

/-- The overall `Z` distance is at most the non-latent `Z` distance. -/
theorem distZ_le_distZNLat (C : CSSDecomposition rX rXLat rZ rZLat n) :
    C.distZ ≤ C.distZNLat := by
  rw [C.distZ_eq_min_lat_nlat]
  exact min_le_right _ _

/-- Any nontrivial `X` logical representative upper-bounds `distX`. -/
theorem distX_le_of_mem (C : CSSDecomposition rX rXLat rZ rZLat n)
    {x : Fin n → ZMod 2} (hx : x ∈ C.logicalRepsX) :
    C.distX ≤ hammingWeight x :=
  minWeight_le hx

/-- Any nontrivial `X` logical representative in `\mathrm{Row}(\tilde{H}_X)` upper-bounds
`distXLat`. -/
theorem distXLat_le_of_mem (C : CSSDecomposition rX rXLat rZ rZLat n)
    {x : Fin n → ZMod 2} (hx : x ∈ C.logicalRepsX) (hlat : x ∈ C.HXLat.generatedBy) :
    C.distXLat ≤ hammingWeight x :=
  minWeight_le ⟨hx, hlat⟩

/-- Any nontrivial `X` logical representative outside `\mathrm{Row}(\tilde{H}_X)` upper-bounds
`distXNLat`. -/
theorem distXNLat_le_of_mem (C : CSSDecomposition rX rXLat rZ rZLat n)
    {x : Fin n → ZMod 2} (hx : x ∈ C.logicalRepsX) (hlat : x ∉ C.HXLat.generatedBy) :
    C.distXNLat ≤ hammingWeight x :=
  minWeight_le ⟨hx, hlat⟩

/-- Any nontrivial `Z` logical representative upper-bounds `distZ`. -/
theorem distZ_le_of_mem (C : CSSDecomposition rX rXLat rZ rZLat n)
    {z : Fin n → ZMod 2} (hz : z ∈ C.logicalRepsZ) :
    C.distZ ≤ hammingWeight z :=
  minWeight_le hz

/-- Any nontrivial `Z` logical representative in `\mathrm{Row}(\tilde{H}_Z)` upper-bounds
`distZLat`. -/
theorem distZLat_le_of_mem (C : CSSDecomposition rX rXLat rZ rZLat n)
    {z : Fin n → ZMod 2} (hz : z ∈ C.logicalRepsZ) (hlat : z ∈ C.HZLat.generatedBy) :
    C.distZLat ≤ hammingWeight z :=
  minWeight_le ⟨hz, hlat⟩

/-- Any nontrivial `Z` logical representative outside `\mathrm{Row}(\tilde{H}_Z)` upper-bounds
`distZNLat`. -/
theorem distZNLat_le_of_mem (C : CSSDecomposition rX rXLat rZ rZLat n)
    {z : Fin n → ZMod 2} (hz : z ∈ C.logicalRepsZ) (hlat : z ∉ C.HZLat.generatedBy) :
    C.distZNLat ≤ hammingWeight z :=
  minWeight_le ⟨hz, hlat⟩

end CSSDecomposition

/-- Extended minimum distance of the classical linear code `\mathrm{Ker}(H)` checked by `H`. -/
noncomputable def classicalMinDist {ι ρ : Type*} [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) : ℕ∞ :=
  minWeight {x ∈ (H.checkedBy : Set (ι → ZMod 2)) | x ≠ 0}

/-- Defining equation for `classicalMinDist`. -/
theorem classicalMinDist_def {ι ρ : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    classicalMinDist H = minWeight {x ∈ (H.checkedBy : Set (ι → ZMod 2)) | x ≠ 0} := by
  unfold classicalMinDist
  rfl

/-- Any nonzero codeword in `\mathrm{Ker}(H)` upper-bounds `classicalMinDist H`. -/
theorem classicalMinDist_le {ι ρ : Type*} [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    {x : ι → ZMod 2} (hx : H *ᵥ x = 0) (hx0 : x ≠ 0) :
    classicalMinDist H ≤ hammingWeight x :=
  minWeight_le ⟨Matrix.mem_checkedBy_iff.mpr hx, hx0⟩

/-- When `\mathrm{Ker}(H)` is nontrivial, `classicalMinDist H` equals `Set.hammingMinDist` of
`\mathrm{Ker}(H)`. -/
theorem classicalMinDist_eq_hammingMinDist {ι ρ : Type*} [Fintype ι]
    (H : Matrix ρ ι (ZMod 2)) (hH : H.checkedBy ≠ ⊥) :
    classicalMinDist H = (Set.hammingMinDist (H.checkedBy : Set (ι → ZMod 2)) : ℕ∞) :=
  minWeight_eq_hammingMinDist H.checkedBy hH

/-! ### APM-LDPC specialization (Section 3) -/

/-- An affine-permutation-matrix (APM) family with `M = L / 2` block rows/half-columns and lift
size `P`. -/
@[ext]
structure APMFamily (M P : ℕ) [NeZero M] [NeZero P] where
  /-- Left-half permutation blocks `F_u` indexed by `u \in \mathbb{Z}_M`. -/
  F : ZMod M → Equiv.Perm (Fin P)
  /-- Right-half permutation blocks `G_u` indexed by `u \in \mathbb{Z}_M`. -/
  G : ZMod M → Equiv.Perm (Fin P)

/-- Index equivalence between parent block-row pairs `Fin M × Fin P` and `Fin (M * P)`. -/
def parentRowEquiv (M P : ℕ) : Fin M × Fin P ≃ Fin (M * P) :=
  finProdFinEquiv

/-- Forward evaluation of `parentRowEquiv`. -/
@[simp]
theorem parentRowEquiv_apply (M P : ℕ) (x : Fin M × Fin P) :
    parentRowEquiv M P x = finProdFinEquiv x := by
  unfold parentRowEquiv
  rfl

/-- Inverse evaluation of `parentRowEquiv`. -/
@[simp]
theorem parentRowEquiv_symm_apply (M P : ℕ) (x : Fin (M * P)) :
    (parentRowEquiv M P).symm x = (x.divNat, x.modNat) := by
  unfold parentRowEquiv
  rfl

/-- Index equivalence between active block-row pairs `Fin J × Fin P` and `Fin (J * P)`. -/
def activeRowEquiv (J P : ℕ) : Fin J × Fin P ≃ Fin (J * P) :=
  finProdFinEquiv

/-- Forward evaluation of `activeRowEquiv`. -/
@[simp]
theorem activeRowEquiv_apply (J P : ℕ) (x : Fin J × Fin P) :
    activeRowEquiv J P x = finProdFinEquiv x := by
  unfold activeRowEquiv
  rfl

/-- Inverse evaluation of `activeRowEquiv`. -/
@[simp]
theorem activeRowEquiv_symm_apply (J P : ℕ) (x : Fin (J * P)) :
    (activeRowEquiv J P).symm x = (x.divNat, x.modNat) := by
  unfold activeRowEquiv
  rfl

/-- Index equivalence between latent block-row pairs `Fin (M - J) × Fin P` and
`Fin ((M - J) * P)`. -/
def latentRowEquiv (M J P : ℕ) : Fin (M - J) × Fin P ≃ Fin ((M - J) * P) :=
  finProdFinEquiv

/-- Forward evaluation of `latentRowEquiv`. -/
@[simp]
theorem latentRowEquiv_apply (M J P : ℕ) (x : Fin (M - J) × Fin P) :
    latentRowEquiv M J P x = finProdFinEquiv x := by
  unfold latentRowEquiv
  rfl

/-- Inverse evaluation of `latentRowEquiv`. -/
@[simp]
theorem latentRowEquiv_symm_apply (M J P : ℕ) (x : Fin ((M - J) * P)) :
    (latentRowEquiv M J P).symm x = (x.divNat, x.modNat) := by
  unfold latentRowEquiv
  rfl

/-- Index equivalence between column triples `(half, block, offset) : Fin 2 × Fin M × Fin P`
and linear column indices `Fin (2 * M * P)`. -/
def colEquiv (M P : ℕ) : Fin 2 × Fin M × Fin P ≃ Fin (2 * M * P) :=
  (Equiv.prodAssoc (Fin 2) (Fin M) (Fin P)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin P))).trans finProdFinEquiv)

/-- Left-half evaluation of `colEquiv`. -/
@[simp]
theorem colEquiv_zero (M P : ℕ) (j : Fin M) (p : Fin P) :
    colEquiv M P (0, j, p) =
      ⟨j.val * P + p.val, by nlinarith [j.isLt, p.isLt]⟩ := by
  unfold colEquiv
  ext
  simp [add_comm, mul_comm]

/-- Right-half evaluation of `colEquiv`. -/
@[simp]
theorem colEquiv_one (M P : ℕ) (j : Fin M) (p : Fin P) :
    colEquiv M P (1, j, p) =
      ⟨(M + j.val) * P + p.val, by nlinarith [j.isLt, p.isLt]⟩ := by
  unfold colEquiv
  ext
  simp
  ring

/-- Inverse evaluation of `colEquiv`. -/
@[simp]
theorem colEquiv_symm_apply (M P : ℕ) (x : Fin (2 * M * P)) :
    (colEquiv M P).symm x = (x.divNat.divNat, x.divNat.modNat, x.modNat) := by
  unfold colEquiv
  rfl

/-- Active residue set `\Delta = \{(k - i) \bmod M : 0 \le i, k < J\}` in `\mathbb{Z}_M`. -/
def activeResidues (M J : ℕ) : Finset (ZMod M) :=
  (Finset.univ (α := Fin J) ×ˢ Finset.univ (α := Fin J)).image
    fun p ↦ (p.2.val : ZMod M) - (p.1.val : ZMod M)

/-- Defining equation for `activeResidues`. -/
theorem activeResidues_def (M J : ℕ) :
    activeResidues M J = (Finset.univ (α := Fin J) ×ˢ Finset.univ (α := Fin J)).image
      fun p ↦ (p.2.val : ZMod M) - (p.1.val : ZMod M) := by
  unfold activeResidues
  rfl

/-- Membership characterization for `activeResidues`. -/
@[simp]
theorem mem_activeResidues_iff (M J : ℕ) (r : ZMod M) :
    r ∈ activeResidues M J ↔ ∃ i k : Fin J, (k.val : ZMod M) - (i.val : ZMod M) = r := by
  simp [activeResidues_def]

/-- In the `(J, L) = (3, 12)` (`M = 6`) concrete APM template, the active residue set is
`\{0, 1, 2, 4, 5\}`. -/
theorem activeResidues_six_three :
    activeResidues 6 3 = {0, 1, 2, 4, 5} := by
  decide

/-- In the `(J, L) = (3, 12)` (`M = 6`) concrete APM template, `3` is not an active residue. -/
theorem three_not_mem_activeResidues_six_three :
    (3 : ZMod 6) ∉ activeResidues 6 3 := by
  decide

namespace APMFamily

variable {M P : ℕ} [NeZero M] [NeZero P]

/-- Block-indexed parent `X`-type matrix `\hat{H}_X` with `(i, j)` block `F_{j - i}` and
`(i, M + j)` block `G_{j - i}`. -/
def HXHatBlock (C : APMFamily M P) :
    Matrix (Fin M × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2) :=
  Matrix.of fun (i, r) (b, j, c) ↦
    if b = 0 then
      (C.F ((j.val : ZMod M) - (i.val : ZMod M))).permMatrix (ZMod 2) r c
    else
      (C.G ((j.val : ZMod M) - (i.val : ZMod M))).permMatrix (ZMod 2) r c

/-- Block-indexed parent `Z`-type matrix `\hat{H}_Z` with `(i, j)` block `G_{i - j}^{\mathsf T}`
and `(i, M + j)` block `F_{i - j}^{\mathsf T}`. -/
def HZHatBlock (C : APMFamily M P) :
    Matrix (Fin M × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2) :=
  Matrix.of fun (i, r) (b, j, c) ↦
    if b = 0 then
      ((C.G ((i.val : ZMod M) - (j.val : ZMod M))).permMatrix (ZMod 2))ᵀ r c
    else
      ((C.F ((i.val : ZMod M) - (j.val : ZMod M))).permMatrix (ZMod 2))ᵀ r c

/-- Left-half block entry of `HXHatBlock`. -/
@[simp]
theorem HXHatBlock_zero (C : APMFamily M P) (i : Fin M) (r : Fin P) (j : Fin M) (c : Fin P) :
    C.HXHatBlock (i, r) (0, j, c) =
      (C.F ((j.val : ZMod M) - (i.val : ZMod M))).permMatrix (ZMod 2) r c := by
  unfold HXHatBlock
  rfl

/-- Right-half block entry of `HXHatBlock`. -/
@[simp]
theorem HXHatBlock_one (C : APMFamily M P) (i : Fin M) (r : Fin P) (j : Fin M) (c : Fin P) :
    C.HXHatBlock (i, r) (1, j, c) =
      (C.G ((j.val : ZMod M) - (i.val : ZMod M))).permMatrix (ZMod 2) r c := by
  unfold HXHatBlock
  rfl

/-- Left-half block entry of `HZHatBlock`. -/
@[simp]
theorem HZHatBlock_zero (C : APMFamily M P) (i : Fin M) (r : Fin P) (j : Fin M) (c : Fin P) :
    C.HZHatBlock (i, r) (0, j, c) =
      ((C.G ((i.val : ZMod M) - (j.val : ZMod M))).permMatrix (ZMod 2))ᵀ r c := by
  unfold HZHatBlock
  rfl

/-- Right-half block entry of `HZHatBlock`. -/
@[simp]
theorem HZHatBlock_one (C : APMFamily M P) (i : Fin M) (r : Fin P) (j : Fin M) (c : Fin P) :
    C.HZHatBlock (i, r) (1, j, c) =
      ((C.F ((i.val : ZMod M) - (j.val : ZMod M))).permMatrix (ZMod 2))ᵀ r c := by
  unfold HZHatBlock
  rfl

/-- Active `X`-type block matrix `H_X` consisting of the first `J` block rows of `\hat{H}_X`. -/
def HXBlock (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    Matrix (Fin J × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2) :=
  Matrix.of fun (i, r) col ↦ C.HXHatBlock (Fin.castLE hJ i, r) col

/-- Latent `X`-type block matrix `\tilde{H}_X` consisting of the remaining `M - J` block rows of
`\hat{H}_X`. -/
def HXLatBlock (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    Matrix (Fin (M - J) × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2) :=
  Matrix.of fun (l, r) col ↦
    C.HXHatBlock (Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l), r) col

/-- Active `Z`-type block matrix `H_Z` consisting of the first `J` block rows of `\hat{H}_Z`. -/
def HZBlock (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    Matrix (Fin J × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2) :=
  Matrix.of fun (i, r) col ↦ C.HZHatBlock (Fin.castLE hJ i, r) col

/-- Latent `Z`-type block matrix `\tilde{H}_Z` consisting of the remaining `M - J` block rows of
`\hat{H}_Z`. -/
def HZLatBlock (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    Matrix (Fin (M - J) × Fin P) (Fin 2 × Fin M × Fin P) (ZMod 2) :=
  Matrix.of fun (l, r) col ↦
    C.HZHatBlock (Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l), r) col

/-- Entry evaluation of `HXBlock`. -/
@[simp]
theorem HXBlock_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    C.HXBlock J hJ (i, r) col = C.HXHatBlock (Fin.castLE hJ i, r) col := by
  unfold HXBlock
  rfl

/-- Entry evaluation of `HXLatBlock`. -/
@[simp]
theorem HXLatBlock_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (l : Fin (M - J)) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    C.HXLatBlock J hJ (l, r) col =
      C.HXHatBlock (Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l), r) col := by
  unfold HXLatBlock
  rfl

/-- Entry evaluation of `HZBlock`. -/
@[simp]
theorem HZBlock_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    C.HZBlock J hJ (i, r) col = C.HZHatBlock (Fin.castLE hJ i, r) col := by
  unfold HZBlock
  rfl

/-- Entry evaluation of `HZLatBlock`. -/
@[simp]
theorem HZLatBlock_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (l : Fin (M - J)) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    C.HZLatBlock J hJ (l, r) col =
      C.HZHatBlock (Fin.cast (Nat.add_sub_of_le hJ) (Fin.natAdd J l), r) col := by
  unfold HZLatBlock
  rfl

/-- The `CSSDecomposition` obtained by flattening the active and latent blocks of an `APMFamily`
with `J` active row blocks and `M - J` latent row blocks. -/
def toCSSDecomposition (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    CSSDecomposition (J * P) ((M - J) * P) (J * P) ((M - J) * P) (2 * M * P) where
  HX := (C.HXBlock J hJ).submatrix (activeRowEquiv J P).symm (colEquiv M P).symm
  HXLat := (C.HXLatBlock J hJ).submatrix (latentRowEquiv M J P).symm (colEquiv M P).symm
  HZ := (C.HZBlock J hJ).submatrix (activeRowEquiv J P).symm (colEquiv M P).symm
  HZLat := (C.HZLatBlock J hJ).submatrix (latentRowEquiv M J P).symm (colEquiv M P).symm

/-- Active `X` matrix of `toCSSDecomposition`. -/
@[simp]
theorem toCSSDecomposition_HX (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    (C.toCSSDecomposition J hJ).HX =
      (C.HXBlock J hJ).submatrix (activeRowEquiv J P).symm (colEquiv M P).symm := by
  unfold toCSSDecomposition
  rfl

/-- Latent `X` matrix of `toCSSDecomposition`. -/
@[simp]
theorem toCSSDecomposition_HXLat (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    (C.toCSSDecomposition J hJ).HXLat =
      (C.HXLatBlock J hJ).submatrix (latentRowEquiv M J P).symm (colEquiv M P).symm := by
  unfold toCSSDecomposition
  rfl

/-- Active `Z` matrix of `toCSSDecomposition`. -/
@[simp]
theorem toCSSDecomposition_HZ (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    (C.toCSSDecomposition J hJ).HZ =
      (C.HZBlock J hJ).submatrix (activeRowEquiv J P).symm (colEquiv M P).symm := by
  unfold toCSSDecomposition
  rfl

/-- Latent `Z` matrix of `toCSSDecomposition`. -/
@[simp]
theorem toCSSDecomposition_HZLat (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    (C.toCSSDecomposition J hJ).HZLat =
      (C.HZLatBlock J hJ).submatrix (latentRowEquiv M J P).symm (colEquiv M P).symm := by
  unfold toCSSDecomposition
  rfl

/-- Active `X` entry evaluation of `toCSSDecomposition`. -/
theorem toCSSDecomposition_HX_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    (C.toCSSDecomposition J hJ).HX (activeRowEquiv J P (i, r)) (colEquiv M P col) =
      C.HXBlock J hJ (i, r) col := by
  rw [toCSSDecomposition_HX, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Latent `X` entry evaluation of `toCSSDecomposition`. -/
theorem toCSSDecomposition_HXLat_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (l : Fin (M - J)) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    (C.toCSSDecomposition J hJ).HXLat (latentRowEquiv M J P (l, r)) (colEquiv M P col) =
      C.HXLatBlock J hJ (l, r) col := by
  rw [toCSSDecomposition_HXLat, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Active `Z` entry evaluation of `toCSSDecomposition`. -/
theorem toCSSDecomposition_HZ_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i : Fin J) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    (C.toCSSDecomposition J hJ).HZ (activeRowEquiv J P (i, r)) (colEquiv M P col) =
      C.HZBlock J hJ (i, r) col := by
  rw [toCSSDecomposition_HZ, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Latent `Z` entry evaluation of `toCSSDecomposition`. -/
theorem toCSSDecomposition_HZLat_apply (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (l : Fin (M - J)) (r : Fin P) (col : Fin 2 × Fin M × Fin P) :
    (C.toCSSDecomposition J hJ).HZLat (latentRowEquiv M J P (l, r)) (colEquiv M P col) =
      C.HZLatBlock J hJ (l, r) col := by
  rw [toCSSDecomposition_HZLat, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Mixed product `\Psi_r = \sum_{u \in \mathbb{Z}_M} (F_u G_{r-u} + G_{r-u} F_u)` over
`\mathbb{F}_2`. -/
def psi (C : APMFamily M P) (r : ZMod M) : Matrix (Fin P) (Fin P) (ZMod 2) :=
  ∑ u : ZMod M,
    ((C.F u).permMatrix (ZMod 2) * (C.G (r - u)).permMatrix (ZMod 2) +
      (C.G (r - u)).permMatrix (ZMod 2) * (C.F u).permMatrix (ZMod 2))

/-- Defining equation for `psi`. -/
theorem psi_def (C : APMFamily M P) (r : ZMod M) :
    C.psi r = ∑ u : ZMod M,
      ((C.F u).permMatrix (ZMod 2) * (C.G (r - u)).permMatrix (ZMod 2) +
        (C.G (r - u)).permMatrix (ZMod 2) * (C.F u).permMatrix (ZMod 2)) := by
  unfold psi
  rfl

private lemma fin_natCast_zmod {m : ℕ} [NeZero m] (i : Fin m) :
    (i.val : ZMod m) = ZMod.finEquiv m i := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rfl

/-- Each `(i, k)` block of `\hat{H}_X \hat{H}_Z^{\mathsf T}` equals `\Psi_{k - i}`. -/
theorem HXHatBlock_mul_HZHatBlock_transpose (C : APMFamily M P)
    (i k : Fin M) (r s : Fin P) :
    (C.HXHatBlock * C.HZHatBlock.transpose) (i, r) (k, s) =
      C.psi ((k.val : ZMod M) - (i.val : ZMod M)) r s := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, Fintype.sum_prod_type, HXHatBlock_zero, HZHatBlock_zero,
    HXHatBlock_one, HZHatBlock_one]
  have h1 : (∑ j : Fin M, ∑ c : Fin P,
      (C.F ((j.val : ZMod M) - (i.val : ZMod M))).permMatrix (ZMod 2) r c *
        (C.G ((k.val : ZMod M) - (j.val : ZMod M))).permMatrix (ZMod 2) c s) =
      ∑ u : ZMod M, ((C.F u).permMatrix (ZMod 2) *
        (C.G (((k.val : ZMod M) - (i.val : ZMod M)) - u)).permMatrix (ZMod 2)) r s := by
    simp_rw [← Matrix.mul_apply, fin_natCast_zmod]
    rw [Fintype.sum_equiv (ZMod.finEquiv M).toEquiv
      (fun j ↦ ((C.F (ZMod.finEquiv M j - ZMod.finEquiv M i)).permMatrix (ZMod 2) *
        (C.G (ZMod.finEquiv M k - ZMod.finEquiv M j)).permMatrix (ZMod 2)) r s)
      (fun v ↦ ((C.F (v - ZMod.finEquiv M i)).permMatrix (ZMod 2) *
        (C.G (ZMod.finEquiv M k - v)).permMatrix (ZMod 2)) r s) (fun _ ↦ rfl)]
    refine Fintype.sum_equiv (Equiv.addLeft (ZMod.finEquiv M i)).symm _ _ fun v ↦ ?_
    simp only [Equiv.addLeft_symm_apply]
    ring_nf
  have h2 : (∑ j : Fin M, ∑ c : Fin P,
      (C.G ((j.val : ZMod M) - (i.val : ZMod M))).permMatrix (ZMod 2) r c *
        (C.F ((k.val : ZMod M) - (j.val : ZMod M))).permMatrix (ZMod 2) c s) =
      ∑ u : ZMod M, ((C.G (((k.val : ZMod M) - (i.val : ZMod M)) - u)).permMatrix (ZMod 2) *
        (C.F u).permMatrix (ZMod 2)) r s := by
    simp_rw [← Matrix.mul_apply, fin_natCast_zmod]
    rw [Fintype.sum_equiv (ZMod.finEquiv M).toEquiv
      (fun j ↦ ((C.G (ZMod.finEquiv M j - ZMod.finEquiv M i)).permMatrix (ZMod 2) *
        (C.F (ZMod.finEquiv M k - ZMod.finEquiv M j)).permMatrix (ZMod 2)) r s)
      (fun v ↦ ((C.G (v - ZMod.finEquiv M i)).permMatrix (ZMod 2) *
        (C.F (ZMod.finEquiv M k - v)).permMatrix (ZMod 2)) r s) (fun _ ↦ rfl)]
    refine Fintype.sum_equiv (Equiv.subLeft (ZMod.finEquiv M k)) _ _ fun v ↦ ?_
    simp only [Equiv.subLeft_apply]
    ring_nf
  rw [h1, h2, ← Finset.sum_add_distrib, psi_def]
  simp only [Matrix.sum_apply, Matrix.add_apply]

/-- Each `(i, k)` block of `H_X H_Z^{\mathsf T}` equals `\Psi_{k - i}`. -/
theorem HXBlock_mul_HZBlock_transpose (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M)
    (i k : Fin J) (r s : Fin P) :
    (C.HXBlock J hJ * (C.HZBlock J hJ).transpose) (i, r) (k, s) =
      C.psi (((Fin.castLE hJ k).val : ZMod M) - ((Fin.castLE hJ i).val : ZMod M)) r s := by
  have h : (C.HXBlock J hJ * (C.HZBlock J hJ).transpose) (i, r) (k, s) =
      (C.HXHatBlock * C.HZHatBlock.transpose) (Fin.castLE hJ i, r) (Fin.castLE hJ k, s) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, HXBlock_apply, HZBlock_apply]
  rw [h, HXHatBlock_mul_HZHatBlock_transpose]

/-- The CSS orthogonality condition `H_X H_Z^{\mathsf T} = 0` for an APM family holds if and
only if `\Psi_r = 0` for all active residues `r \in \Delta`. -/
theorem toCSSDecomposition_orthog_iff (C : APMFamily M P) (J : ℕ) (hJ : J ≤ M) :
    (C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZ.transpose = 0 ↔
      ∀ r ∈ activeResidues M J, C.psi r = 0 := by
  have hmul :
      (C.toCSSDecomposition J hJ).HX * (C.toCSSDecomposition J hJ).HZ.transpose =
        (C.HXBlock J hJ * (C.HZBlock J hJ).transpose).submatrix
          (activeRowEquiv J P).symm (activeRowEquiv J P).symm := by
    ext x y
    simp only [toCSSDecomposition_HX, toCSSDecomposition_HZ, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (colEquiv M P).symm _ _ fun _ ↦ rfl
  rw [hmul]
  have hzero :
      ((C.HXBlock J hJ * (C.HZBlock J hJ).transpose).submatrix
        (activeRowEquiv J P).symm (activeRowEquiv J P).symm = 0) ↔
        C.HXBlock J hJ * (C.HZBlock J hJ).transpose = 0 := by
    constructor
    · intro h
      ext a b
      have hab := congrFun (congrFun h (activeRowEquiv J P a)) (activeRowEquiv J P b)
      rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hab
      exact hab
    · intro h
      ext a b
      simp [h]
  rw [hzero]
  simp only [← Matrix.ext_iff, Matrix.zero_apply, Prod.forall, HXBlock_mul_HZBlock_transpose,
    Fin.val_castLE, mem_activeResidues_iff]
  constructor
  · rintro h r ⟨i, k, rfl⟩ r' s'
    exact h i r' k s'
  · intro h i r' k s'
    exact h ((k.val : ZMod M) - (i.val : ZMod M)) ⟨i, k, rfl⟩ r' s'

end APMFamily

/-! ### Affine permutations and affine permutation matrices -/

private lemma zmod_mul_inv_eq_one {P : ℕ} [NeZero P] (a : ZMod P) (ha : IsUnit a) :
    a * a⁻¹ = 1 := by
  have hcop : Nat.Coprime a.val P := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact ha
  have hcoe := ZMod.coe_mul_inv_eq_one a.val hcop
  rwa [ZMod.natCast_zmod_val] at hcoe

/-- If `a \in \mathbb{Z}_P` is a unit, then its modular inverse `a⁻¹` is also a unit. -/
theorem isUnit_inv_of_isUnit {P : ℕ} [NeZero P] {a : ZMod P} (ha : IsUnit a) : IsUnit a⁻¹ := by
  have hmul : a * a⁻¹ = 1 := zmod_mul_inv_eq_one a ha
  exact ⟨⟨a⁻¹, a, mul_comm a a⁻¹ ▸ hmul, hmul⟩, rfl⟩

/-- The affine permutation `x \mapsto a x + b \pmod P` on `Fin P`, where `a \in \mathbb{Z}_P`
is a unit. -/
def affinePerm (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) :
    Equiv.Perm (Fin P) :=
  let hmul : a * a⁻¹ = 1 := zmod_mul_inv_eq_one a ha
  let f : Equiv.Perm (ZMod P) :=
    { toFun := fun x ↦ a * x + b
      invFun := fun y ↦ a⁻¹ * (y - b)
      left_inv := fun x ↦ by
        calc a⁻¹ * (a * x + b - b) = (a * a⁻¹) * x := by ring
          _ = 1 * x := by rw [hmul]
          _ = x := one_mul x
      right_inv := fun y ↦ by
        calc a * (a⁻¹ * (y - b)) + b = (a * a⁻¹) * (y - b) + b := by ring
          _ = 1 * (y - b) + b := by rw [hmul]
          _ = y := by ring }
  (ZMod.finEquiv P).symm.toEquiv.permCongr f

/-- Action of `affinePerm` under `ZMod.finEquiv P`. -/
@[simp]
theorem finEquiv_affinePerm (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) (x : Fin P) :
    ZMod.finEquiv P (affinePerm P a b ha x) = a * ZMod.finEquiv P x + b := by
  unfold affinePerm
  simp

/-- Residue-class evaluation of `affinePerm`. -/
theorem natCast_affinePerm (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) (x : Fin P) :
    ((affinePerm P a b ha x).val : ZMod P) = a * (x.val : ZMod P) + b := by
  rw [APMFamily.fin_natCast_zmod, APMFamily.fin_natCast_zmod, finEquiv_affinePerm]

/-- Coordinate value of `affinePerm`. -/
@[simp]
theorem val_affinePerm (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) (x : Fin P) :
    (affinePerm P a b ha x).val = (a * (x.val : ZMod P) + b).val := by
  have h := congrArg ZMod.val (natCast_affinePerm P a b ha x)
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Fin.is_lt _)] at h

/-- Composition of two affine permutations. -/
theorem affinePerm_mul (P : ℕ) [NeZero P] (a₁ b₁ : ZMod P) (ha₁ : IsUnit a₁)
    (a₂ b₂ : ZMod P) (ha₂ : IsUnit a₂) :
    affinePerm P a₁ b₁ ha₁ * affinePerm P a₂ b₂ ha₂ =
      affinePerm P (a₁ * a₂) (a₁ * b₂ + b₁) (ha₁.mul ha₂) := by
  refine Equiv.ext fun x ↦ (ZMod.finEquiv P).injective ?_
  simp only [Equiv.Perm.mul_apply, finEquiv_affinePerm]
  ring

/-- Inverse of an affine permutation. -/
theorem affinePerm_inv (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) :
    (affinePerm P a b ha)⁻¹ =
      affinePerm P a⁻¹ (-a⁻¹ * b) (isUnit_inv_of_isUnit ha) := by
  rw [inv_eq_iff_mul_eq_one, affinePerm_mul]
  refine Equiv.ext fun x ↦ (ZMod.finEquiv P).injective ?_
  simp only [finEquiv_affinePerm, Equiv.Perm.one_apply]
  have hmul : a * a⁻¹ = 1 := zmod_mul_inv_eq_one a ha
  calc (a * a⁻¹) * ZMod.finEquiv P x + (a * (-a⁻¹ * b) + b)
      = (a * a⁻¹) * (ZMod.finEquiv P x - b) + b := by ring
    _ = 1 * (ZMod.finEquiv P x - b) + b := by rw [hmul]
    _ = ZMod.finEquiv P x := by ring

/-- Equality of affine permutations reduces to equality of coefficients in `\mathbb{Z}_P`. -/
theorem affinePerm_eq_iff (P : ℕ) [NeZero P] (a₁ b₁ : ZMod P) (ha₁ : IsUnit a₁)
    (a₂ b₂ : ZMod P) (ha₂ : IsUnit a₂) :
    affinePerm P a₁ b₁ ha₁ = affinePerm P a₂ b₂ ha₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hb : b₁ = b₂ := by
      have h0 := congrArg (ZMod.finEquiv P) (DFunLike.congr_fun h 0)
      simpa using h0
    have ha : a₁ = a₂ := by
      have h1 := congrArg (ZMod.finEquiv P) (DFunLike.congr_fun h 1)
      simpa [hb] using h1
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The `P \times P` binary affine permutation matrix (APM) corresponding to the affine
permutation `x \mapsto a x + b \pmod P`. -/
def affineAPM (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) :
    Matrix (Fin P) (Fin P) (ZMod 2) :=
  (affinePerm P a b ha).permMatrix (ZMod 2)

/-- Defining equation for `affineAPM`. -/
theorem affineAPM_def (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) :
    affineAPM P a b ha = (affinePerm P a b ha).permMatrix (ZMod 2) := by
  unfold affineAPM
  rfl

/-- Product of two affine permutation matrices over `\mathbb{F}_2`. -/
theorem affineAPM_mul (P : ℕ) [NeZero P] (a₁ b₁ : ZMod P) (ha₁ : IsUnit a₁)
    (a₂ b₂ : ZMod P) (ha₂ : IsUnit a₂) :
    affineAPM P a₁ b₁ ha₁ * affineAPM P a₂ b₂ ha₂ =
      affineAPM P (a₁ * a₂) (a₂ * b₁ + b₂) (ha₁.mul ha₂) := by
  rw [affineAPM_def, affineAPM_def, affineAPM_def, ← Matrix.permMatrix_mul, affinePerm_mul]
  congr 1
  rw [affinePerm_eq_iff, mul_comm a₂ a₁]
  exact ⟨rfl, rfl⟩

/-- Transpose of an affine permutation matrix over `\mathbb{F}_2`. -/
theorem affineAPM_transpose (P : ℕ) [NeZero P] (a b : ZMod P) (ha : IsUnit a) :
    (affineAPM P a b ha)ᵀ =
      affineAPM P a⁻¹ (-a⁻¹ * b) (isUnit_inv_of_isUnit ha) := by
  rw [affineAPM_def, affineAPM_def, Matrix.transpose_permMatrix, affinePerm_inv]

/-- Two affine permutation matrices commute if and only if their affine rules satisfy the
linear congruence `a_1 b_2 + b_1 = a_2 b_1 + b_2` in `\mathbb{Z}_P`. -/
theorem affineAPM_comm_iff (P : ℕ) [NeZero P] (a₁ b₁ : ZMod P) (ha₁ : IsUnit a₁)
    (a₂ b₂ : ZMod P) (ha₂ : IsUnit a₂) :
    affineAPM P a₁ b₁ ha₁ * affineAPM P a₂ b₂ ha₂ =
      affineAPM P a₂ b₂ ha₂ * affineAPM P a₁ b₁ ha₁ ↔
      a₁ * b₂ + b₁ = a₂ * b₁ + b₂ := by
  rw [affineAPM_mul, affineAPM_mul]
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin P) ↦ σ.permMatrix (ZMod 2)) := by
    intro σ τ h
    refine Equiv.ext fun i ↦ ?_
    have hi := congrFun (congrFun h i) (σ i)
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, ↓reduceIte] at hi
    by_cases hst : τ i = σ i
    · exact hst.symm
    · simp [hst] at hi
  simp only [affineAPM_def]
  rw [hinj.eq_iff, affinePerm_eq_iff, mul_comm a₁ a₂]
  simp [eq_comm]

/-- An explicit affine-permutation-matrix (APM) family with `M = L / 2` block rows/half-columns
and lift size `P`, storing the affine parameters `(a, b) \in (\mathbb{Z}/P\mathbb{Z})^\times
\times \mathbb{Z}/P\mathbb{Z}` of each block directly. -/
@[ext]
structure AffineAPMFamily (M P : ℕ) [NeZero M] [NeZero P] where
  /-- Left-half linear multiplier `a_{F,u} \in (\mathbb{Z}/P\mathbb{Z})^\times`. -/
  aF : ZMod M → Units (ZMod P)
  /-- Left-half shift `b_{F,u} \in \mathbb{Z}/P\mathbb{Z}`. -/
  bF : ZMod M → ZMod P
  /-- Right-half linear multiplier `a_{G,u} \in (\mathbb{Z}/P\mathbb{Z})^\times`. -/
  aG : ZMod M → Units (ZMod P)
  /-- Right-half shift `b_{G,u} \in \mathbb{Z}/P\mathbb{Z}`. -/
  bG : ZMod M → ZMod P

namespace AffineAPMFamily

variable {M P : ℕ} [NeZero M] [NeZero P]

/-- Realize an `AffineAPMFamily` as an `APMFamily` via `affinePerm`. -/
def toAPMFamily (A : AffineAPMFamily M P) : APMFamily M P where
  F u := affinePerm P (A.aF u : ZMod P) (A.bF u) (A.aF u).isUnit
  G u := affinePerm P (A.aG u : ZMod P) (A.bG u) (A.aG u).isUnit

/-- Left-half permutation evaluation of `toAPMFamily`. -/
@[simp]
theorem toAPMFamily_F (A : AffineAPMFamily M P) (u : ZMod M) :
    A.toAPMFamily.F u = affinePerm P (A.aF u : ZMod P) (A.bF u) (A.aF u).isUnit := by
  unfold toAPMFamily; rfl

/-- Right-half permutation evaluation of `toAPMFamily`. -/
@[simp]
theorem toAPMFamily_G (A : AffineAPMFamily M P) (u : ZMod M) :
    A.toAPMFamily.G u = affinePerm P (A.aG u : ZMod P) (A.bG u) (A.aG u).isUnit := by
  unfold toAPMFamily; rfl

/-- Modulo-`Q` quotient `AffineAPMFamily` induced by reducing all affine parameters modulo `Q`
when `P = m * Q`. -/
def quotient (A : AffineAPMFamily M P) (m Q : ℕ) [NeZero Q] (hP : P = m * Q) :
    AffineAPMFamily M Q where
  aF u := Units.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q)).toMonoidHom (A.aF u)
  bF u := ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q) (A.bF u)
  aG u := Units.map (ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q)).toMonoidHom (A.aG u)
  bG u := ZMod.castHom (Dvd.intro_left m hP.symm) (ZMod Q) (A.bG u)

/-- Left-half linear multiplier of `quotient`. -/
@[simp]
theorem quotient_aF (A : AffineAPMFamily M P) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    (u : ZMod M) :
    ((A.quotient m Q hP).aF u : ZMod Q) = ZMod.cast (A.aF u : ZMod P) := by
  unfold quotient; rfl

/-- Left-half shift of `quotient`. -/
@[simp]
theorem quotient_bF (A : AffineAPMFamily M P) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    (u : ZMod M) : (A.quotient m Q hP).bF u = ZMod.cast (A.bF u) := by
  unfold quotient; rfl

/-- Right-half linear multiplier of `quotient`. -/
@[simp]
theorem quotient_aG (A : AffineAPMFamily M P) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    (u : ZMod M) :
    ((A.quotient m Q hP).aG u : ZMod Q) = ZMod.cast (A.aG u : ZMod P) := by
  unfold quotient; rfl

/-- Right-half shift of `quotient`. -/
@[simp]
theorem quotient_bG (A : AffineAPMFamily M P) (m Q : ℕ) [NeZero Q] (hP : P = m * Q)
    (u : ZMod M) : (A.quotient m Q hP).bG u = ZMod.cast (A.bG u) := by
  unfold quotient; rfl

end AffineAPMFamily

end Papers.arxiv_2604_15307

end
