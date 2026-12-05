module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde

/-!
# Total Nonsingularity, Rectangular Vandermonde Matrices, and Erasure-Robust Frames

Total nonsingularity for arbitrary rectangular matrices (`Matrix.IsTotallyNonsingular`), bridges to
total positivity (`Matrix.isTotallyNonsingular_of_isTotallyPositive`) and full spark
(`Matrix.IsTotallyNonsingular.isFullSpark`), total positivity and total nonsingularity of
rectangular Vandermonde matrices (`Matrix.vandermondeRect` and Mathlib's `Matrix.rectVandermonde`),
full-spark and `m`-erasure-robust frames in finite-dimensional Hilbert spaces
(`FiniteFrame.IsFullSparkFrame`, `FiniteFrame.IsErasureRobust`), and concrete non-vacuity and
sharpness witnesses.

Because `Mathlib.LinearAlgebra.Vandermonde` already declares `Matrix.rectVandermonde` for the
homogeneous projective `α × Fin n` Vandermonde matrix, we name the `Fin m × κ` moment
Vandermonde matrix `(i, j) ↦ t j ^ i.1` as `Matrix.vandermondeRect`, prove its equivalence with
`(Matrix.rectVandermonde t 1 m)ᵀ`, and prove total positivity and total nonsingularity for both
`Matrix.vandermondeRect` and `Matrix.rectVandermonde t 1 m`.

## Main declarations

- Total nonsingularity (`Matrix`): `Matrix.IsTotallyNonsingular`,
  `Matrix.isTotallyNonsingular_def`, `Matrix.isTotallyNonsingular_iff`,
  `Matrix.isTotallyNonsingular_iff_emb`,
  `Matrix.IsTotallyNonsingular.det_submatrix_ne_zero`,
  `Matrix.IsTotallyNonsingular.det_emb_ne_zero`, `Matrix.IsTotallyNonsingular.det_ne_zero`,
  `Matrix.IsTotallyNonsingular.nontrivial`, `Matrix.IsTotallyNonsingular.submatrix`,
  `Matrix.isTotallyNonsingular_submatrix_equiv_iff`, `Matrix.IsTotallyNonsingular.transpose`,
  `Matrix.isTotallyNonsingular_transpose_iff`, `Matrix.IsTotallyNonsingular.conjTranspose`,
  `Matrix.isTotallyNonsingular_conjTranspose_iff`, `Matrix.IsTotallyNonsingular.map`,
  `Matrix.isTotallyNonsingular_map_iff`, `Matrix.isTotallyNonsingular_of_isTotallyPositive`,
  `Matrix.IsTotallyPositive.isTotallyNonsingular`,
  `Matrix.IsTotallyNonsingular.linearIndependent_rows`,
  `Matrix.IsTotallyNonsingular.linearIndependent_cols`, `Matrix.IsTotallyNonsingular.isFullSpark`,
  `Matrix.IsTotallyNonsingular.det_col_submatrix_ne_zero`,
  `Matrix.IsTotallyNonsingular.exists_det_col_submatrix_ne_zero`,
  `Matrix.IsTotallyNonsingular.mulVec_col_submatrix_injective`,
  `Matrix.IsTotallyNonsingular.linearIndependent_cols_submatrix`.
- Rectangular Vandermonde matrices (`Matrix`): `Matrix.vandermondeRect`,
  `Matrix.vandermondeRect_def`, `Matrix.vandermondeRect_apply`,
  `Matrix.vandermondeRect_submatrix_cols`, `Matrix.vandermondeRect_castLE`,
  `Matrix.vandermondeRect_map`, `Matrix.vandermondeRect_transpose_eq_vandermonde`,
  `Matrix.vandermondeRect_eq_transpose_rectVandermonde`,
  `Matrix.isTotallyPositive_vandermondeRect`, `Matrix.isTotallyNonsingular_vandermondeRect`,
  `Matrix.isFullSpark_vandermondeRect`, `Matrix.isTotallyPositive_rectVandermonde`,
  `Matrix.isTotallyNonsingular_rectVandermonde`.
- Full-spark and `m`-erasure-robust frames (`FiniteFrame`): `FiniteFrame.toBasisMatrix`,
  `FiniteFrame.toBasisMatrix_def`, `FiniteFrame.toBasisMatrix_apply`,
  `FiniteFrame.frameCol_toBasisMatrix`,
  `FiniteFrame.linearIndependent_frameCol_toBasisMatrix_iff`,
  `FiniteFrame.IsFullSparkFrame`, `FiniteFrame.isFullSparkFrame_def`,
  `FiniteFrame.isFullSparkFrame_iff`, `FiniteFrame.IsFullSparkFrame.isFrame`,
  `FiniteFrame.IsFullSparkFrame.linearIndependent`,
  `FiniteFrame.IsFullSparkFrame.linearIndependent_of_card_le`,
  `FiniteFrame.IsFullSparkFrame.finrank_le_card`,
  `FiniteFrame.isFullSparkFrame_iff_forall_span_eq_top`,
  `FiniteFrame.isFullSparkFrame_iff_isFullSpark_toBasisMatrix`,
  `FiniteFrame.IsErasureRobust`, `FiniteFrame.isErasureRobust_def`,
  `FiniteFrame.isErasureRobust_iff`, `FiniteFrame.IsErasureRobust.isFrame`,
  `FiniteFrame.IsErasureRobust.isFrame_compl`, `FiniteFrame.IsErasureRobust.mono`,
  `FiniteFrame.isErasureRobust_zero_iff`, `FiniteFrame.isErasureRobust_iff_forall_card_eq`,
  `FiniteFrame.isErasureRobust_iff_isFullSparkFrame`,
  `FiniteFrame.isErasureRobust_iff_forall_span_compl_eq_top`,
  `FiniteFrame.isErasureRobust_iff_finrank_span_compl_eq`,
  `FiniteFrame.isErasureRobust_iff_rank_compl_eq`,
  `FiniteFrame.IsErasureRobust.exists_card_sub_erasure_basis`,
  `FiniteFrame.isErasureRobust_iff_forall_exists_basis`,
  `FiniteFrame.IsErasureRobust.finrank_add_le_card`.
- Concrete non-vacuity and sharpness witnesses (`Matrix`, `FiniteFrame`):
  `Matrix.oneBasedNodes`, `Matrix.oneBasedNodes_def`, `Matrix.oneBasedNodes_apply`,
  `Matrix.isTotallyPositive_vandermondeRect_oneBased_three_five`,
  `Matrix.isTotallyNonsingular_vandermondeRect_oneBased_three_five`,
  `Matrix.isFullSpark_vandermondeRect_oneBased_three_five`,
  `Matrix.not_isTotallyNonsingular_vandermondeRect_dupNode`,
  `Matrix.not_isTotallyNonsingular_vandermondeRect_signFlip`,
  `Matrix.not_isTotallyNonsingular_vandermondeRect_zeroNode`,
  `FiniteFrame.fullSparkFrameFinThree`, `FiniteFrame.isFullSparkFrame_fullSparkFrameFinThree`,
  `FiniteFrame.isErasureRobust_one_fullSparkFrameFinThree`,
  `FiniteFrame.not_isErasureRobust_two_fullSparkFrameFinThree`,
  `FiniteFrame.dupAxisFrameFinThree`, `FiniteFrame.isFrame_dupAxisFrameFinThree`,
  `FiniteFrame.not_isErasureRobust_one_dupAxisFrameFinThree`,
  `FiniteFrame.not_isFullSparkFrame_dupAxisFrameFinThree`,
  `FiniteFrame.vandermondeBalancedFrameFinFive`,
  `FiniteFrame.sum_vandermondeRect_smul_vandermondeBalancedFrameFinFive`,
  `FiniteFrame.isFullSparkFrame_vandermondeBalancedFrameFinFive`,
  `FiniteFrame.isErasureRobust_three_vandermondeBalancedFrameFinFive`.

## Source correspondence

Corresponds to `main.tex`:
- Lines 215-219: `FiniteFrame.IsFullSparkFrame`,
  `FiniteFrame.isFullSparkFrame_iff_forall_span_eq_top`.
- Lines 257-264: `Matrix.IsTotallyNonsingular.mulVec_col_submatrix_injective`.
- Lines 272-329: `Matrix.IsTotallyNonsingular`,
  `Matrix.isTotallyNonsingular_of_isTotallyPositive`, `Matrix.vandermondeRect`,
  `Matrix.isTotallyPositive_vandermondeRect`, `Matrix.isTotallyNonsingular_vandermondeRect`.
- Lines 468-502: `Matrix.oneBasedNodes`,
  `Matrix.isTotallyNonsingular_vandermondeRect_oneBased_three_five`,
  `FiniteFrame.vandermondeBalancedFrameFinFive`.
- Lines 764-829, 890-893, 1028-1109: `FiniteFrame.IsErasureRobust`,
  `FiniteFrame.isErasureRobust_iff_isFullSparkFrame`,
  `FiniteFrame.isErasureRobust_iff_rank_compl_eq`,
  `FiniteFrame.IsErasureRobust.exists_card_sub_erasure_basis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11043

open Matrix FiniteFrame
open scoped Matrix

/-! ### 1. Total nonsingularity of matrices -/

section TotalNonsingular

variable {ι κ R : Type*}

/-- A matrix `A : Matrix ι κ R` is **totally nonsingular** if every finite square minor
`A.submatrix rows cols` determined by injective index maps `rows : Fin k → ι` and
`cols : Fin k → κ` has nonzero determinant. -/
def IsTotallyNonsingular [CommRing R] (A : Matrix ι κ R) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
    Function.Injective rows → Function.Injective cols → (A.submatrix rows cols).det ≠ 0

/-- Definitional equation for `IsTotallyNonsingular`. -/
theorem isTotallyNonsingular_def [CommRing R] (A : Matrix ι κ R) :
    IsTotallyNonsingular A =
      (∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        Function.Injective rows → Function.Injective cols → (A.submatrix rows cols).det ≠ 0) :=
  rfl

/-- Characterization of `IsTotallyNonsingular`. -/
@[simp, grind =]
theorem isTotallyNonsingular_iff [CommRing R] {A : Matrix ι κ R} :
    IsTotallyNonsingular A ↔
      ∀ ⦃k : ℕ⦄ ⦃rows : Fin k → ι⦄ ⦃cols : Fin k → κ⦄,
        Function.Injective rows → Function.Injective cols → (A.submatrix rows cols).det ≠ 0 :=
  Iff.rfl

/-- Embedding characterization of `IsTotallyNonsingular` via `Fin k ↪ ι` and `Fin k ↪ κ`. -/
theorem isTotallyNonsingular_iff_emb [CommRing R] {A : Matrix ι κ R} :
    IsTotallyNonsingular A ↔
      ∀ ⦃k : ℕ⦄ (rows : Fin k ↪ ι) (cols : Fin k ↪ κ), (A.submatrix rows cols).det ≠ 0 :=
  ⟨fun h _ rows cols ↦ h rows.injective cols.injective,
    fun h _ rows cols hr hc ↦ h ⟨rows, hr⟩ ⟨cols, hc⟩⟩

/-- Minor determinant nonvanishing for a totally nonsingular matrix given injective maps. -/
theorem IsTotallyNonsingular.det_submatrix_ne_zero [CommRing R] {A : Matrix ι κ R}
    (hA : IsTotallyNonsingular A) {k : ℕ} {rows : Fin k → ι} {cols : Fin k → κ}
    (hrows : Function.Injective rows) (hcols : Function.Injective cols) :
    (A.submatrix rows cols).det ≠ 0 :=
  hA hrows hcols

/-- Minor determinant nonvanishing for a totally nonsingular matrix given embeddings. -/
theorem IsTotallyNonsingular.det_emb_ne_zero [CommRing R] {A : Matrix ι κ R}
    (hA : IsTotallyNonsingular A) {k : ℕ} (rows : Fin k ↪ ι) (cols : Fin k ↪ κ) :
    (A.submatrix rows cols).det ≠ 0 :=
  hA rows.injective cols.injective

/-- Total nonsingularity implies `Nontrivial R` (from the `0 × 0` empty minor). -/
theorem IsTotallyNonsingular.nontrivial [CommRing R] {A : Matrix ι κ R}
    (hA : IsTotallyNonsingular A) : Nontrivial R := by
  have h0 : (A.submatrix (Fin.elim0 : Fin 0 → ι) (Fin.elim0 : Fin 0 → κ)).det ≠ 0 :=
    hA (fun a ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a)
  rw [det_isEmpty] at h0
  exact nontrivial_of_ne 1 0 h0

/-- A square totally nonsingular matrix has nonzero determinant. -/
theorem IsTotallyNonsingular.det_ne_zero [CommRing R] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (hA : IsTotallyNonsingular A) : A.det ≠ 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← det_submatrix_equiv_self e A]
  exact hA e.injective e.injective

/-- Passing to a submatrix along injective row and column maps preserves total nonsingularity. -/
protected theorem IsTotallyNonsingular.submatrix {ι' κ' : Type*} [CommRing R]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) {f : ι' → ι} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsTotallyNonsingular (A.submatrix f g) :=
  fun _ _ _ hrows hcols ↦ by
    simpa [submatrix_submatrix] using hA (hf.comp hrows) (hg.comp hcols)

/-- Reindexing rows and columns by equivalences preserves and reflects total nonsingularity. -/
theorem isTotallyNonsingular_submatrix_equiv_iff {ι' κ' : Type*} [CommRing R]
    (A : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    IsTotallyNonsingular (A.submatrix e₁ e₂) ↔ IsTotallyNonsingular A :=
  ⟨fun h ↦ by
      have hsub := h.submatrix e₁.symm.injective e₂.symm.injective
      simpa [submatrix_submatrix] using hsub,
    fun h ↦ h.submatrix e₁.injective e₂.injective⟩

/-- Transposition preserves total nonsingularity. -/
protected theorem IsTotallyNonsingular.transpose [CommRing R] {A : Matrix ι κ R}
    (hA : IsTotallyNonsingular A) : IsTotallyNonsingular Aᵀ :=
  fun _ _ _ hrows hcols ↦ by
    simpa [← transpose_submatrix, det_transpose] using hA hcols hrows

/-- Characterization of total nonsingularity of `Aᵀ`. -/
theorem isTotallyNonsingular_transpose_iff [CommRing R] (A : Matrix ι κ R) :
    IsTotallyNonsingular Aᵀ ↔ IsTotallyNonsingular A :=
  ⟨fun h ↦ by simpa using h.transpose, IsTotallyNonsingular.transpose⟩

/-- Conjugate transposition preserves total nonsingularity over any `[StarRing R]`. -/
protected theorem IsTotallyNonsingular.conjTranspose [CommRing R] [StarRing R]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) : IsTotallyNonsingular Aᴴ := by
  intro k rows cols hrows hcols
  have hsub : Aᴴ.submatrix rows cols = (A.submatrix cols rows)ᴴ := by
    ext i j
    simp
  rw [hsub, det_conjTranspose]
  exact star_ne_zero.mpr (hA hcols hrows)

/-- Characterization of total nonsingularity of `Aᴴ` over `[StarRing R]`. -/
theorem isTotallyNonsingular_conjTranspose_iff [CommRing R] [StarRing R] (A : Matrix ι κ R) :
    IsTotallyNonsingular Aᴴ ↔ IsTotallyNonsingular A :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsTotallyNonsingular.conjTranspose⟩

/-- Mapping entries along an injective ring homomorphism preserves total nonsingularity. -/
protected theorem IsTotallyNonsingular.map {S : Type*} [CommRing R] [CommRing S]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) {φ : R →+* S}
    (hφ : Function.Injective φ) : IsTotallyNonsingular (A.map φ) := by
  intro k rows cols hrows hcols
  have hsub : (A.map φ).submatrix rows cols = φ.mapMatrix (A.submatrix rows cols) := rfl
  rw [hsub, ← φ.map_det]
  intro hzero
  exact hA hrows hcols (hφ (hzero.trans (map_zero φ).symm))

/-- Mapping entries along an injective ring homomorphism preserves and reflects total
nonsingularity. -/
theorem isTotallyNonsingular_map_iff {S : Type*} [CommRing R] [CommRing S]
    (A : Matrix ι κ R) {φ : R →+* S} (hφ : Function.Injective φ) :
    IsTotallyNonsingular (A.map φ) ↔ IsTotallyNonsingular A := by
  refine ⟨fun h k rows cols hrows hcols hdet ↦ ?_, fun h ↦ h.map hφ⟩
  have hsub : (A.map φ).submatrix rows cols = φ.mapMatrix (A.submatrix rows cols) := rfl
  have h0 : ((A.map φ).submatrix rows cols).det = 0 := by
    rw [hsub, ← φ.map_det, hdet, map_zero]
  exact h hrows hcols h0

private lemma exists_perm_strictMono_comp {α : Type*} [LinearOrder α] {k : ℕ}
    {f : Fin k → α} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (f ∘ σ) := by
  classical
  let s : Finset α := Finset.univ.image f
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective Finset.univ hf, Finset.card_fin]
  let e : Fin k ≃ s :=
    Equiv.ofBijective
      (fun a ↦ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hy
        exact ⟨a, Subtype.ext ha⟩⟩
  let σ : Equiv.Perm (Fin k) := (s.orderIsoOfFin hs).toEquiv.trans e.symm
  refine ⟨σ, fun a b hab ↦ ?_⟩
  have he : ∀ i : Fin k, f (σ i) = (s.orderIsoOfFin hs i).1 := fun i ↦ by
    change f (e.symm (s.orderIsoOfFin hs i)) = _
    exact congrArg Subtype.val (e.apply_symm_apply (s.orderIsoOfFin hs i))
  simp only [Function.comp_apply, he]
  exact (s.orderIsoOfFin hs).strictMono hab

/-- Every totally positive matrix over linearly ordered index types is totally nonsingular:
sorting arbitrary injective index tuples into strictly increasing order multiplies each minor
determinant by `±1`. (Linear ordering of `ι` and `κ` is necessary, as `IsTotallyPositive` on a
non-linear partial order only constrains comparable tuples.) -/
theorem isTotallyNonsingular_of_isTotallyPositive [LinearOrder ι] [LinearOrder κ] [CommRing R]
    [PartialOrder R] {A : Matrix ι κ R} (hA : A.IsTotallyPositive) :
    IsTotallyNonsingular A := by
  intro k rows cols hrows hcols
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono_comp hrows
  obtain ⟨τ, hτ⟩ := exists_perm_strictMono_comp hcols
  have hpos : 0 < (A.submatrix (rows ∘ σ) (cols ∘ τ)).det := hA hσ hτ
  have hsub : A.submatrix (rows ∘ σ) (cols ∘ τ) =
      ((A.submatrix rows cols).submatrix σ id).submatrix id τ := rfl
  have hdet_ne : (((A.submatrix rows cols).submatrix σ id).submatrix id τ).det ≠ 0 :=
    hsub ▸ ne_of_gt hpos
  rw [det_permute', det_permute] at hdet_ne
  exact right_ne_zero_of_mul (right_ne_zero_of_mul hdet_ne)

/-- Prefix-application alias of `isTotallyNonsingular_of_isTotallyPositive`. -/
theorem isTotallyNonsingular_of_isTotallyPositive' [LinearOrder ι] [LinearOrder κ] [CommRing R]
    [PartialOrder R] {A : Matrix ι κ R} (hA : A.IsTotallyPositive) : IsTotallyNonsingular A :=
  isTotallyNonsingular_of_isTotallyPositive hA

/-- If `Fintype.card ι ≤ Fintype.card κ`, the rows of any totally nonsingular `ι × κ` matrix over
a field are linearly independent. -/
theorem IsTotallyNonsingular.linearIndependent_rows [Fintype ι] [Fintype κ] [Field R]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) (hle : Fintype.card ι ≤ Fintype.card κ) :
    LinearIndependent R fun i ↦ A i := by
  classical
  let e₁ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e₂ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let cols : Fin (Fintype.card ι) → κ := e₂ ∘ Fin.castLE hle
  have hcols : Function.Injective cols := e₂.injective.comp (Fin.castLE_injective hle)
  have hdet : (A.submatrix e₁ cols).det ≠ 0 := hA e₁.injective hcols
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have hsub : ∑ a : Fin (Fintype.card ι), c (e₁ a) • A.submatrix e₁ cols a = 0 := by
    ext b
    have hcb := congrFun hc (cols b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcb ⊢
    change ∑ x : Fin (Fintype.card ι), c (e₁ x) * A (e₁ x) (cols b) = 0
    rwa [Equiv.sum_comp e₁ (fun x ↦ c x * A x (cols b))]
  simpa using hli (c ∘ e₁) hsub (e₁.symm i)

/-- If `Fintype.card κ ≤ Fintype.card ι`, the columns of any totally nonsingular `ι × κ` matrix
over a field are linearly independent. -/
theorem IsTotallyNonsingular.linearIndependent_cols [Fintype ι] [Fintype κ] [Field R]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) (hle : Fintype.card κ ≤ Fintype.card ι) :
    LinearIndependent R A.col :=
  hA.transpose.linearIndependent_rows hle

/-- Every underdetermined (`Fintype.card ι < Fintype.card κ`) totally nonsingular matrix over a
field has full spark (`Matrix.IsFullSpark`). -/
theorem IsTotallyNonsingular.isFullSpark [Fintype ι] [Fintype κ] [Field R]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) (hcard : Fintype.card ι < Fintype.card κ) :
    A.IsFullSpark := by
  classical
  refine Matrix.isFullSpark_of_forall_det_submatrix_ne_zero hcard fun cols ↦ ?_
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← Matrix.det_submatrix_equiv_self e (A.submatrix id cols)]
  exact hA e.injective (cols.injective.comp e.injective)

/-- For any `m × κ` totally nonsingular matrix, the `k × k` submatrix formed by the first `k ≤ m`
rows and any `k` distinct columns `cols : Fin k ↪ κ` has nonzero determinant. -/
theorem IsTotallyNonsingular.det_col_submatrix_ne_zero [CommRing R] {m k : ℕ}
    {A : Matrix (Fin m) κ R} (hA : IsTotallyNonsingular A) (hk : k ≤ m) (cols : Fin k ↪ κ) :
    (A.submatrix (Fin.castLE hk) cols).det ≠ 0 :=
  hA (Fin.castLE_injective hk) cols.injective

/-- For any `ι × κ` totally nonsingular matrix with `k ≤ Fintype.card ι` and any column embedding
`cols : Fin k ↪ κ`, there exists a row selection `rows : Fin k ↪ ι` whose `k × k` minor has
nonzero determinant. -/
theorem IsTotallyNonsingular.exists_det_col_submatrix_ne_zero [CommRing R] [Fintype ι] {k : ℕ}
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) (hk : k ≤ Fintype.card ι)
    (cols : Fin k ↪ κ) :
    ∃ rows : Fin k ↪ ι, (A.submatrix rows cols).det ≠ 0 :=
  ⟨⟨(Fintype.equivFin ι).symm ∘ Fin.castLE hk,
      (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hk)⟩,
    hA ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hk)) cols.injective⟩

/-- Any column submatrix `A.submatrix id Subtype.val` on a subset `S : Finset κ` of size
`S.card ≤ Fintype.card ι` has injective `mulVec` over an integral domain (matching full column
rank for exact erasure recovery). -/
theorem IsTotallyNonsingular.mulVec_col_submatrix_injective [CommRing R] [IsDomain R] [Fintype ι]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) (S : Finset κ)
    (hS : S.card ≤ Fintype.card ι) :
    Function.Injective (A.submatrix id (Subtype.val : S → κ)).mulVec := by
  classical
  intro x y hxy
  let v : S → R := x - y
  have hv : (A.submatrix id (Subtype.val : S → κ)).mulVec v = 0 := by
    simp only [v, Matrix.mulVec_sub, hxy, sub_self]
  let k := S.card
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let rows : Fin k → ι := (Fintype.equivFin ι).symm ∘ Fin.castLE hS
  let cols : Fin k → κ := Subtype.val ∘ eS
  have hrows : Function.Injective rows :=
    (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective hS)
  have hcols : Function.Injective cols := Subtype.val_injective.comp eS.injective
  let M : Matrix (Fin k) (Fin k) R := A.submatrix rows cols
  have hM : M.det ≠ 0 := hA hrows hcols
  let w : Fin k → R := v ∘ eS
  have hMw : M *ᵥ w = 0 := funext fun a ↦ by
    have ha := congrFun hv (rows a)
    simp only [Matrix.mulVec, dotProduct, submatrix_apply, id_eq, Pi.zero_apply] at ha ⊢
    rw [← Equiv.sum_comp eS (fun s : S ↦ A (rows a) s.1 * v s)] at ha
    exact ha
  have hadj : M.det • w = 0 := by
    calc M.det • w = (M.det • (1 : Matrix (Fin k) (Fin k) R)) *ᵥ w := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M) *ᵥ w := by rw [Matrix.adjugate_mul]
      _ = M.adjugate *ᵥ (M *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMw, Matrix.mulVec_zero]
  have hw0 : ∀ b : Fin k, w b = 0 := fun b ↦
    (mul_eq_zero.mp (congrFun hadj b)).resolve_left hM
  ext s
  exact sub_eq_zero.mp (by simpa [v, w] using hw0 (eS.symm s))

/-- Any `S.card ≤ Fintype.card ι` columns of a totally nonsingular matrix over an integral domain
are linearly independent. -/
theorem IsTotallyNonsingular.linearIndependent_cols_submatrix [CommRing R] [IsDomain R] [Fintype ι]
    {A : Matrix ι κ R} (hA : IsTotallyNonsingular A) (S : Finset κ)
    (hS : S.card ≤ Fintype.card ι) :
    LinearIndependent R (fun j : S ↦ A.col j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hinj := hA.mulVec_col_submatrix_injective S hS
  have hmul : (A.submatrix id (Subtype.val : S → κ)).mulVec c =
      (A.submatrix id (Subtype.val : S → κ)).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    ext i
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Pi.zero_apply] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact congrFun (hinj hmul)

end TotalNonsingular

/-! ### 2. Rectangular Vandermonde matrices and total nonsingularity -/

section VandermondeRect

variable {κ R : Type*}

/-- The `m × κ` rectangular moment Vandermonde matrix with evaluation nodes `t : κ → R`, whose
`(i, j)` entry is `t j ^ i.1`. -/
def vandermondeRect [Monoid R] (m : ℕ) (t : κ → R) : Matrix (Fin m) κ R :=
  Matrix.of fun i j ↦ t j ^ i.1

/-- Definitional equation for `Matrix.vandermondeRect`. -/
theorem vandermondeRect_def [Monoid R] (m : ℕ) (t : κ → R) :
    vandermondeRect m t = Matrix.of fun i j ↦ t j ^ i.1 := rfl

/-- Entrywise evaluation of `Matrix.vandermondeRect`. -/
@[simp, grind =]
theorem vandermondeRect_apply [Monoid R] (m : ℕ) (t : κ → R) (i : Fin m) (j : κ) :
    vandermondeRect m t i j = t j ^ i.1 := rfl

/-- Reindexing columns of `Matrix.vandermondeRect` pulls back the node function. -/
@[simp]
theorem vandermondeRect_submatrix_cols {κ' : Type*} [Monoid R] (m : ℕ) (t : κ → R)
    (g : κ' → κ) :
    (vandermondeRect m t).submatrix id g = vandermondeRect m (t ∘ g) := rfl

/-- Restricting `Matrix.vandermondeRect` to the first `k ≤ m` rows yields
`vandermondeRect k t`. -/
theorem vandermondeRect_castLE [Monoid R] {m k : ℕ} (hk : k ≤ m) (t : κ → R) :
    (vandermondeRect m t).submatrix (Fin.castLE hk) id = vandermondeRect k t := rfl

/-- Ring-homomorphism naturality for `Matrix.vandermondeRect`. -/
theorem vandermondeRect_map {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (m : ℕ)
    (t : κ → R) : (vandermondeRect m t).map φ = vandermondeRect m (φ ∘ t) := by
  ext i j
  simp

/-- The transpose of a square `n × Fin n` `vandermondeRect` matrix is Mathlib's
`Matrix.vandermonde`. -/
theorem vandermondeRect_transpose_eq_vandermonde [CommRing R] (n : ℕ) (t : Fin n → R) :
    (vandermondeRect n t)ᵀ = vandermonde t := by
  ext i j
  simp

/-- Equivalence between `Matrix.vandermondeRect m t` and the transpose of Mathlib's
`Matrix.rectVandermonde t 1 m`. -/
theorem vandermondeRect_eq_transpose_rectVandermonde [CommRing R] (m : ℕ) (t : κ → R) :
    vandermondeRect m t = (Matrix.rectVandermonde t 1 m)ᵀ := by
  ext i j
  simp [Matrix.rectVandermonde_apply]

/-- A real rectangular Vandermonde matrix `vandermondeRect m t` with strictly increasing positive
nodes `t : κ → ℝ` is totally positive. -/
theorem isTotallyPositive_vandermondeRect [PartialOrder κ] (m : ℕ) {t : κ → ℝ}
    (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    (vandermondeRect m t).IsTotallyPositive := by
  intro k rows cols hrows hcols
  let x : Fin m → ℝ := fun i ↦ (i.1 : ℝ)
  let y : Fin k → ℝ := fun b ↦ Real.log (t (cols b))
  have hx : StrictMono x := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hy : StrictMono y := fun _ _ h ↦ Real.log_lt_log (ht_pos _) (ht_mono (hcols h))
  have htp : (Matrix.of fun i b ↦ Real.exp (x i * y b)).IsTotallyPositive :=
    Matrix.isTotallyPositive_exp_mul hx hy
  have hsub : (vandermondeRect m t).submatrix rows cols =
      (Matrix.of fun i b ↦ Real.exp (x i * y b)).submatrix rows id := by
    ext a b
    simp only [submatrix_apply, vandermondeRect_apply, Matrix.of_apply, id_eq, x, y]
    rw [Real.exp_nat_mul, Real.exp_log (ht_pos (cols b))]
  rw [hsub]
  exact htp hrows strictMono_id

/-- Over any linearly ordered commutative ring satisfying `IsStrictOrderedRing` (in particular
`ℝ`), `vandermondeRect m t` is totally nonsingular for every injective family of positive nodes
`t : κ → R`. -/
theorem isTotallyNonsingular_vandermondeRect [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (m : ℕ) {t : κ → R} (ht_inj : Function.Injective t) (ht_pos : ∀ j, 0 < t j) :
    IsTotallyNonsingular (vandermondeRect m t) := by
  intro k rows cols hrows hcols
  have htrans : ((vandermondeRect m t).submatrix rows cols)ᵀ =
      Matrix.genVandermonde (t ∘ cols) (fun a ↦ (rows a).1) := by
    ext i j
    simp
  rw [← Matrix.det_transpose, htrans]
  exact Matrix.det_genVandermonde_ne_zero (ht_inj.comp hcols) (fun a ↦ ht_pos (cols a))
    (Fin.val_injective.comp hrows)

/-- When `m < Fintype.card κ`, a rectangular Vandermonde matrix over an ordered field with
injective positive nodes has full spark. -/
theorem isFullSpark_vandermondeRect [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype κ] {m : ℕ} {t : κ → R} (hm : m < Fintype.card κ)
    (ht_inj : Function.Injective t) (ht_pos : ∀ j, 0 < t j) :
    (vandermondeRect m t).IsFullSpark :=
  (isTotallyNonsingular_vandermondeRect m ht_inj ht_pos).isFullSpark
    (by simpa [Fintype.card_fin] using hm)

/-- Total positivity of Mathlib's `Matrix.rectVandermonde t 1 m` for strictly increasing positive
real nodes `t : κ → ℝ`. -/
theorem isTotallyPositive_rectVandermonde [PartialOrder κ] (m : ℕ) {t : κ → ℝ}
    (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    (Matrix.rectVandermonde t 1 m).IsTotallyPositive := by
  rw [← isTotallyPositive_transpose_iff, ← vandermondeRect_eq_transpose_rectVandermonde]
  exact isTotallyPositive_vandermondeRect m ht_mono ht_pos

/-- Total nonsingularity of Mathlib's `Matrix.rectVandermonde t 1 m` over an ordered ring
satisfying `IsStrictOrderedRing` for injective positive nodes `t : κ → R`. -/
theorem isTotallyNonsingular_rectVandermonde [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (m : ℕ) {t : κ → R} (ht_inj : Function.Injective t) (ht_pos : ∀ j, 0 < t j) :
    IsTotallyNonsingular (Matrix.rectVandermonde t 1 m) := by
  rw [← isTotallyNonsingular_transpose_iff, ← vandermondeRect_eq_transpose_rectVandermonde]
  exact isTotallyNonsingular_vandermondeRect m ht_inj ht_pos

end VandermondeRect

/-! ### 3. Full-spark frames and `m`-erasure robustness -/

open scoped InnerProductSpace

section BasisMatrix

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype κ]

/-- The synthesis matrix `κ × ι` of a family `F : ι → E` with respect to an orthonormal basis
`b : OrthonormalBasis κ 𝕜 E`, whose `i`-th column records the coordinates `b.repr (F i)`. -/
noncomputable def toBasisMatrix (b : OrthonormalBasis κ 𝕜 E) (F : ι → E) : Matrix κ ι 𝕜 :=
  Matrix.of fun k i ↦ b.repr (F i) k

/-- Definitional equation for `FiniteFrame.toBasisMatrix`. -/
theorem toBasisMatrix_def (b : OrthonormalBasis κ 𝕜 E) (F : ι → E) :
    toBasisMatrix b F = Matrix.of fun k i ↦ b.repr (F i) k := rfl

/-- Entrywise evaluation of `FiniteFrame.toBasisMatrix`. -/
@[simp, grind =]
theorem toBasisMatrix_apply (b : OrthonormalBasis κ 𝕜 E) (F : ι → E) (k : κ) (i : ι) :
    toBasisMatrix b F k i = b.repr (F i) k := rfl

/-- The `i`-th column of `toBasisMatrix b F` viewed in `EuclideanSpace 𝕜 κ` equals
`b.repr (F i)`. -/
@[simp]
theorem frameCol_toBasisMatrix (b : OrthonormalBasis κ 𝕜 E) (F : ι → E) (i : ι) :
    Matrix.frameCol (toBasisMatrix b F) i = b.repr (F i) :=
  PiLp.ext fun _ ↦ rfl

/-- Linear independence of a subfamily of `F` is equivalent to linear independence of the
corresponding columns of `toBasisMatrix b F`. -/
theorem linearIndependent_frameCol_toBasisMatrix_iff (b : OrthonormalBasis κ 𝕜 E) (F : ι → E)
    (S : Finset ι) :
    LinearIndependent 𝕜 (fun i : S ↦ Matrix.frameCol (toBasisMatrix b F) i.1) ↔
      LinearIndependent 𝕜 (fun i : S ↦ F i.1) := by
  have hfun : (fun i : S ↦ Matrix.frameCol (toBasisMatrix b F) i.1) =
      b.repr.toLinearEquiv.toLinearMap ∘ fun i : S ↦ F i.1 :=
    funext fun i ↦ frameCol_toBasisMatrix b F i.1
  rw [hfun, b.repr.toLinearEquiv.toLinearMap.linearIndependent_iff b.repr.toLinearEquiv.ker]

end BasisMatrix

section FullSparkAndErasure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

private lemma isFrame_comp_linearIsometryEquiv_iff {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] (U : E ≃ₗᵢ[𝕜] E') (F : ι → E) :
    IsFrame 𝕜 (fun i ↦ U (F i)) ↔ IsFrame 𝕜 F := by
  simp only [isFrame_iff, hasBounds_iff]
  refine exists₂_congr fun A B ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (U x)
    rw [U.norm_map] at hx
    simpa only [U.inner_map_map] using hx
  · have hy := h (U.symm y)
    rw [U.symm.norm_map] at hy
    have heq : (∑ i : ι, ‖⟪U (F i), y⟫_𝕜‖ ^ 2) = ∑ i : ι, ‖⟪F i, U.symm y⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← U.inner_map_map (F i) (U.symm y), U.apply_symm_apply]
    simpa only [heq, U.apply_symm_apply] using hy

private lemma finiteDim_isFrame_iff_span_range_eq_top [FiniteDimensional 𝕜 E] (F : ι → E) :
    IsFrame 𝕜 F ↔ Submodule.span 𝕜 (Set.range F) = ⊤ := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [← isFrame_comp_linearIsometryEquiv_iff b.repr F, isFrame_iff_span_range_eq_top]
  have hmap : Submodule.map b.repr.toLinearEquiv.toLinearMap (Submodule.span 𝕜 (Set.range F)) =
      Submodule.span 𝕜 (Set.range fun i ↦ b.repr (F i)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap]
  refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ ?_⟩
  · have hx : b.repr x ∈ Submodule.map b.repr.toLinearEquiv.toLinearMap
        (Submodule.span 𝕜 (Set.range F)) := h ▸ Submodule.mem_top
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    exact (b.repr.injective hyx) ▸ hy
  · rw [h, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr b.repr.toLinearEquiv.surjective

variable (𝕜) in
/-- A finite frame `F : ι → E` is **full spark** if it is a frame and every subset of
cardinality `Module.finrank 𝕜 E` is linearly independent. -/
def IsFullSparkFrame (F : ι → E) : Prop :=
  IsFrame 𝕜 F ∧ ∀ S : Finset ι, S.card = Module.finrank 𝕜 E → LinearIndependent 𝕜 fun i : S ↦ F i.1

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsFullSparkFrame`. -/
theorem isFullSparkFrame_def (F : ι → E) :
    IsFullSparkFrame 𝕜 F =
      (IsFrame 𝕜 F ∧
        ∀ S : Finset ι, S.card = Module.finrank 𝕜 E → LinearIndependent 𝕜 fun i : S ↦ F i.1) :=
  rfl

/-- Characterization of `FiniteFrame.IsFullSparkFrame`. -/
@[simp, grind =]
theorem isFullSparkFrame_iff {F : ι → E} :
    IsFullSparkFrame 𝕜 F ↔
      IsFrame 𝕜 F ∧
        ∀ S : Finset ι, S.card = Module.finrank 𝕜 E → LinearIndependent 𝕜 fun i : S ↦ F i.1 :=
  Iff.rfl

/-- A full-spark frame is a finite frame. -/
theorem IsFullSparkFrame.isFrame {F : ι → E} (hF : IsFullSparkFrame 𝕜 F) : IsFrame 𝕜 F := hF.1

/-- Every `finrank 𝕜 E`-element subset of a full-spark frame is linearly independent. -/
theorem IsFullSparkFrame.linearIndependent {F : ι → E} (hF : IsFullSparkFrame 𝕜 F)
    {S : Finset ι} (hS : S.card = Module.finrank 𝕜 E) :
    LinearIndependent 𝕜 fun i : S ↦ F i.1 :=
  hF.2 S hS

section FiniteDimensionalFullSpark

variable [FiniteDimensional 𝕜 E]

omit [Fintype ι] in
private lemma linearIndependent_iff_span_eq_top_of_card_eq {F : ι → E} {S : Finset ι}
    (hS : S.card = Module.finrank 𝕜 E) :
    LinearIndependent 𝕜 (fun i : S ↦ F i.1) ↔
      Submodule.span 𝕜 (Set.range fun i : S ↦ F i.1) = ⊤ := by
  refine ⟨fun hli ↦ ?_, fun hsp ↦ ?_⟩
  · have hfr : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun i : S ↦ F i.1)) =
        Module.finrank 𝕜 E := by
      rw [finrank_span_eq_card hli, Fintype.card_coe, hS]
    exact Submodule.eq_top_of_finrank_eq hfr
  · have hli := (basisOfTopLeSpanOfCardEqFinrank (fun i : S ↦ F i.1) hsp.ge
        (by rw [Fintype.card_coe, hS])).linearIndependent
    rwa [coe_basisOfTopLeSpanOfCardEqFinrank] at hli

/-- A full-spark frame in a finite-dimensional Hilbert space satisfies
`Module.finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem IsFullSparkFrame.finrank_le_card {F : ι → E} (hF : IsFullSparkFrame 𝕜 F) :
    Module.finrank 𝕜 E ≤ Fintype.card ι := by
  have hsp : Submodule.span 𝕜 (Set.range F) = ⊤ :=
    (finiteDim_isFrame_iff_span_range_eq_top F).mp hF.isFrame
  calc Module.finrank 𝕜 E = Module.finrank 𝕜 (⊤ : Submodule 𝕜 E) := by simp
    _ = Set.finrank 𝕜 (Set.range F) := by rw [Set.finrank, hsp]
    _ ≤ Fintype.card ι := finrank_range_le_card F

/-- Every subset of cardinality at most `Module.finrank 𝕜 E` in a full-spark frame is linearly
independent. -/
theorem IsFullSparkFrame.linearIndependent_of_card_le {F : ι → E} (hF : IsFullSparkFrame 𝕜 F)
    {S : Finset ι} (hS : S.card ≤ Module.finrank 𝕜 E) :
    LinearIndependent 𝕜 fun i : S ↦ F i.1 := by
  obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS (by simpa using hF.finrank_le_card)
  exact (hF.linearIndependent hT).comp (Set.inclusion hST) (Set.inclusion_injective hST)

/-- A finite frame in a finite-dimensional Hilbert space is full spark if and only if every
`Module.finrank 𝕜 E`-element subset spans `E` (hence forms a basis). -/
theorem isFullSparkFrame_iff_forall_span_eq_top {F : ι → E} :
    IsFullSparkFrame 𝕜 F ↔
      IsFrame 𝕜 F ∧
        ∀ S : Finset ι, S.card = Module.finrank 𝕜 E →
          Submodule.span 𝕜 (Set.range fun i : S ↦ F i.1) = ⊤ := by
  rw [isFullSparkFrame_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ ?_
  exact imp_congr_right fun hS ↦ linearIndependent_iff_span_eq_top_of_card_eq hS

/-- Bridge between `FiniteFrame.IsFullSparkFrame` and `Matrix.IsFullSpark`: when
`Module.finrank 𝕜 E < Fintype.card ι`, a family `F : ι → E` is a full-spark frame if and only if
its coordinate matrix `toBasisMatrix b F` relative to any orthonormal basis `b` is full spark. -/
theorem isFullSparkFrame_iff_isFullSpark_toBasisMatrix {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) {F : ι → E} (hcard : Module.finrank 𝕜 E < Fintype.card ι) :
    IsFullSparkFrame 𝕜 F ↔ (toBasisMatrix b F).IsFullSpark := by
  have hκ : Fintype.card κ = Module.finrank 𝕜 E := (Module.finrank_eq_card_basis b.toBasis).symm
  have hκ_lt : Fintype.card κ < Fintype.card ι := hκ.symm ▸ hcard
  rw [Matrix.isFullSpark_iff_forall_card_le hκ_lt]
  refine ⟨fun hfull S hS hdep ↦ ?_, fun hmat ↦ ?_⟩
  · have hli := hfull.linearIndependent_of_card_le (hκ ▸ hS)
    rw [Matrix.isLinearlyDependentSubfamily_iff,
      linearIndependent_frameCol_toBasisMatrix_iff] at hdep
    exact hdep hli
  · have hforall : ∀ S : Finset ι, S.card = Module.finrank 𝕜 E →
        LinearIndependent 𝕜 fun i : S ↦ F i.1 := fun S hS ↦ by
      have hli := hmat S (by rw [hS, hκ])
      rwa [Matrix.isLinearlyDependentSubfamily_iff, not_not,
        linearIndependent_frameCol_toBasisMatrix_iff] at hli
    obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := Module.finrank 𝕜 E) (by simpa using hcard.le)
    have hsp₀ : Submodule.span 𝕜 (Set.range fun i : S₀ ↦ F i.1) = ⊤ :=
      (linearIndependent_iff_span_eq_top_of_card_eq hS₀).mp (hforall S₀ hS₀)
    have hsp : Submodule.span 𝕜 (Set.range F) = ⊤ :=
      eq_top_iff.mpr (hsp₀ ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩))
    exact ⟨(finiteDim_isFrame_iff_span_range_eq_top F).mpr hsp, hforall⟩

end FiniteDimensionalFullSpark

section ErasureRobust

variable [DecidableEq ι]

variable (𝕜) in
/-- A finite frame `F : ι → E` is **`m`-erasure robust** if it is a frame and remains a frame
after removing any subset `Λ : Finset ι` of at most `m` indices. -/
def IsErasureRobust (m : ℕ) (F : ι → E) : Prop :=
  IsFrame 𝕜 F ∧ ∀ Λ : Finset ι, Λ.card ≤ m → IsFrame 𝕜 fun i : {j // j ∉ Λ} ↦ F i.1

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsErasureRobust`. -/
theorem isErasureRobust_def (m : ℕ) (F : ι → E) :
    IsErasureRobust 𝕜 m F =
      (IsFrame 𝕜 F ∧ ∀ Λ : Finset ι, Λ.card ≤ m → IsFrame 𝕜 fun i : {j // j ∉ Λ} ↦ F i.1) :=
  rfl

/-- Characterization of `FiniteFrame.IsErasureRobust`. -/
@[simp, grind =]
theorem isErasureRobust_iff {m : ℕ} {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔
      IsFrame 𝕜 F ∧ ∀ Λ : Finset ι, Λ.card ≤ m → IsFrame 𝕜 fun i : {j // j ∉ Λ} ↦ F i.1 :=
  Iff.rfl

/-- An `m`-erasure-robust frame is a finite frame. -/
theorem IsErasureRobust.isFrame {m : ℕ} {F : ι → E} (hF : IsErasureRobust 𝕜 m F) : IsFrame 𝕜 F :=
  hF.1

/-- Removing any subset `Λ` of size at most `m` from an `m`-erasure-robust frame leaves a frame.
-/
theorem IsErasureRobust.isFrame_compl {m : ℕ} {F : ι → E} (hF : IsErasureRobust 𝕜 m F)
    {Λ : Finset ι} (hΛ : Λ.card ≤ m) :
    IsFrame 𝕜 fun i : {j // j ∉ Λ} ↦ F i.1 :=
  hF.2 Λ hΛ

/-- Monotonicity of `m`-erasure robustness in `m`. -/
theorem IsErasureRobust.mono {m₁ m₂ : ℕ} {F : ι → E} (hF : IsErasureRobust 𝕜 m₂ F)
    (hm : m₁ ≤ m₂) : IsErasureRobust 𝕜 m₁ F :=
  ⟨hF.1, fun Λ hΛ ↦ hF.2 Λ (hΛ.trans hm)⟩

private lemma hasBounds_of_finset_embedding {α β : Type*} [Fintype α] [Fintype β]
    {g : α → E} {f : β → E} {emb : α ↪ β} (hcomp : ∀ a, f (emb a) = g a)
    {A : ℝ} (hA : 0 < A) (hlow : ∀ x : E, A * ‖x‖ ^ 2 ≤ ∑ a : α, ‖⟪g a, x⟫_𝕜‖ ^ 2) :
    IsFrame 𝕜 f := by
  let B := max A (∑ b : β, ‖f b‖ ^ 2)
  refine ⟨A, B, hA, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · calc A * ‖x‖ ^ 2 ≤ ∑ a : α, ‖⟪g a, x⟫_𝕜‖ ^ 2 := hlow x
      _ = ∑ a : α, ‖⟪f (emb a), x⟫_𝕜‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by rw [hcomp a]
      _ ≤ ∑ b : β, ‖⟪f b, x⟫_𝕜‖ ^ 2 := by
          rw [← Finset.sum_map Finset.univ emb (fun b ↦ ‖⟪f b, x⟫_𝕜‖ ^ 2)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  · calc ∑ b : β, ‖⟪f b, x⟫_𝕜‖ ^ 2
        ≤ ∑ b : β, (‖f b‖ * ‖x‖) ^ 2 := Finset.sum_le_sum fun b _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = (∑ b : β, ‖f b‖ ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ B * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private lemma isFrame_compl_of_subset {F : ι → E} {Λ₁ Λ₂ : Finset ι} (hsub : Λ₁ ⊆ Λ₂)
    (h₂ : IsFrame 𝕜 fun i : {j // j ∉ Λ₂} ↦ F i.1) :
    IsFrame 𝕜 fun i : {j // j ∉ Λ₁} ↦ F i.1 := by
  obtain ⟨A, _, hA, _, hbounds⟩ := h₂
  let emb : {j // j ∉ Λ₂} ↪ {j // j ∉ Λ₁} :=
    ⟨fun i ↦ ⟨i.1, fun h ↦ i.2 (hsub h)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  exact hasBounds_of_finset_embedding (emb := emb) (fun _ ↦ rfl) hA fun x ↦ (hbounds x).1

/-- `0`-erasure robustness is equivalent to being a frame. -/
theorem isErasureRobust_zero_iff {F : ι → E} : IsErasureRobust 𝕜 0 F ↔ IsFrame 𝕜 F := by
  refine ⟨IsErasureRobust.isFrame, fun hF ↦ ⟨hF, fun Λ hΛ ↦ ?_⟩⟩
  have hΛ0 : Λ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hΛ)
  subst hΛ0
  obtain ⟨A, _, hA, _, hbounds⟩ := hF
  let emb : ι ↪ {j : ι // j ∉ (∅ : Finset ι)} :=
    ⟨fun j ↦ ⟨j, Finset.notMem_empty j⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  exact hasBounds_of_finset_embedding (emb := emb) (fun _ ↦ rfl) hA fun x ↦ (hbounds x).1

/-- When `m ≤ Fintype.card ι`, a family is `m`-erasure robust if and only if removing every subset
`Λ` of cardinality exactly `m` leaves a frame. -/
theorem isErasureRobust_iff_forall_card_eq {m : ℕ} (hm : m ≤ Fintype.card ι) {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔
      ∀ Λ : Finset ι, Λ.card = m → IsFrame 𝕜 fun i : {j // j ∉ Λ} ↦ F i.1 := by
  refine ⟨fun h Λ hΛ ↦ h.2 Λ hΛ.le, fun h ↦ ?_⟩
  have hcompl : ∀ Λ : Finset ι, Λ.card ≤ m → IsFrame 𝕜 fun i : {j // j ∉ Λ} ↦ F i.1 := by
    intro Λ hΛ
    obtain ⟨Λ', hsub, hΛ'⟩ := Finset.exists_superset_card_eq hΛ (by simpa using hm)
    exact isFrame_compl_of_subset hsub (h Λ' hΛ')
  have hempty := hcompl ∅ (Nat.zero_le m)
  obtain ⟨A, _, hA, _, hbounds⟩ := hempty
  let emb : {j : ι // j ∉ (∅ : Finset ι)} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  exact ⟨hasBounds_of_finset_embedding (emb := emb) (fun _ ↦ rfl) hA fun x ↦ (hbounds x).1,
    hcompl⟩

section FiniteDimensionalErasure

variable [FiniteDimensional 𝕜 E]

/-- When `Fintype.card ι = Module.finrank 𝕜 E + m`, `m`-erasure robustness is equivalent to being
a full-spark frame. -/
theorem isErasureRobust_iff_isFullSparkFrame {m : ℕ}
    (hcard : Fintype.card ι = Module.finrank 𝕜 E + m) {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔ IsFullSparkFrame 𝕜 F := by
  refine ⟨fun hrob ↦ ?_, fun hfull ↦ ?_⟩
  · refine isFullSparkFrame_iff_forall_span_eq_top.mpr ⟨hrob.1, fun S hS ↦ ?_⟩
    let Λ : Finset ι := Sᶜ
    have hΛ : Λ.card = m := by
      have hc : Λ.card = Fintype.card ι - S.card := Finset.card_compl S
      omega
    have hsp := (finiteDim_isFrame_iff_span_range_eq_top _).mp (hrob.2 Λ hΛ.le)
    have hrng : Set.range (fun i : {j // j ∉ Λ} ↦ F i.1) = Set.range (fun i : S ↦ F i.1) := by
      ext x
      simp only [Set.mem_range, Subtype.exists, Λ, Finset.mem_compl, not_not]
    rwa [← hrng]
  · refine ⟨hfull.1, fun Λ hΛ ↦ (finiteDim_isFrame_iff_span_range_eq_top _).mpr ?_⟩
    have hc_compl : Module.finrank 𝕜 E ≤ Λᶜ.card := by
      rw [Finset.card_compl]
      have hΛ_le : Λ.card ≤ Fintype.card ι := Λ.card_le_univ
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hc_compl
    have hspS : Submodule.span 𝕜 (Set.range fun i : S ↦ F i.1) = ⊤ :=
      (isFullSparkFrame_iff_forall_span_eq_top.mp hfull).2 S hS_card
    refine eq_top_iff.mpr (hspS ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    have hi_compl : i.1 ∉ Λ := Finset.mem_compl.mp (hS_sub i.2)
    exact ⟨⟨i.1, hi_compl⟩, rfl⟩

/-- In finite dimension, `IsErasureRobust 𝕜 m F` holds if and only if every surviving subfamily
after removing at most `m` indices spans `E`. -/
theorem isErasureRobust_iff_forall_span_compl_eq_top {m : ℕ} {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔
      ∀ Λ : Finset ι, Λ.card ≤ m →
        Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1) = ⊤ := by
  refine ⟨fun h Λ hΛ ↦ (finiteDim_isFrame_iff_span_range_eq_top _).mp (h.2 Λ hΛ),
    fun h ↦ ⟨?_, fun Λ hΛ ↦ ?_⟩⟩
  · have h0 := h ∅ (Nat.zero_le m)
    have hrng : Set.range (fun i : {j : ι // j ∉ (∅ : Finset ι)} ↦ F i.1) = Set.range F := by
      ext x
      simp
    rw [hrng] at h0
    exact (finiteDim_isFrame_iff_span_range_eq_top F).mpr h0
  · exact (finiteDim_isFrame_iff_span_range_eq_top _).mpr (h Λ hΛ)

/-- In finite dimension, `IsErasureRobust 𝕜 m F` holds if and only if every surviving subfamily
after removing at most `m` indices has span of dimension `Module.finrank 𝕜 E`. -/
theorem isErasureRobust_iff_finrank_span_compl_eq {m : ℕ} {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔
      ∀ Λ : Finset ι, Λ.card ≤ m →
        Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1)) =
          Module.finrank 𝕜 E := by
  rw [isErasureRobust_iff_forall_span_compl_eq_top]
  refine forall₂_congr fun Λ _ ↦ ?_
  exact ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq h⟩

/-- Matrix-rank characterization of `m`-erasure robustness: `F` is `m`-erasure robust if and
only if for every erasure `Λ` of size at most `m`, the surviving columns of `toBasisMatrix b F`
have rank `Module.finrank 𝕜 E`. -/
theorem isErasureRobust_iff_rank_compl_eq {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) {m : ℕ} {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔
      ∀ Λ : Finset ι, Λ.card ≤ m →
        ((toBasisMatrix b F).submatrix id (Subtype.val : {j // j ∉ Λ} → ι)).rank =
          Module.finrank 𝕜 E := by
  rw [isErasureRobust_iff_finrank_span_compl_eq]
  refine forall₂_congr fun Λ _ ↦ ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  let e : E ≃ₗ[𝕜] (κ → 𝕜) := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 𝕜 (κ → 𝕜))
  have hrng : Submodule.span 𝕜 (Set.range
        ((toBasisMatrix b F).submatrix id (Subtype.val : {j // j ∉ Λ} → ι)).col) =
      Submodule.map e.toLinearMap
        (Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hrng, (e.submoduleMap _).finrank_eq]

/-- In an `m`-erasure-robust frame, after removing any `Λ : Finset ι` with `Λ.card ≤ m`, the
surviving vectors contain a basis of `E` indexed by a subset `S` disjoint from `Λ` of cardinality
`Module.finrank 𝕜 E`. -/
theorem IsErasureRobust.exists_card_sub_erasure_basis {m : ℕ} {F : ι → E}
    (hF : IsErasureRobust 𝕜 m F) {Λ : Finset ι} (hΛ : Λ.card ≤ m) :
    ∃ (S : Finset ι) (B : Module.Basis S 𝕜 E),
      S.card = Module.finrank 𝕜 E ∧ Disjoint S Λ ∧ ∀ i : S, B i = F i.1 := by
  classical
  have hsp : Submodule.span 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1) = ⊤ :=
    isErasureRobust_iff_forall_span_compl_eq_top.mp hF Λ hΛ
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent 𝕜 (Set.range fun i : {j // j ∉ Λ} ↦ F i.1)
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  let tFin : Finset E := ht_fin.toFinset
  have hpick : ∀ x : tFin, ∃ j : {j // j ∉ Λ}, F j.1 = x.1 := fun x ↦
    ht_sub (ht_fin.mem_toFinset.mp x.2)
  let g : tFin → ι := fun x ↦ (hpick x).choose.1
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    apply Subtype.ext
    have hx := (hpick x).choose_spec
    have hy := (hpick y).choose_spec
    rw [← hx, ← hy]
    exact congrArg F hxy
  let S : Finset ι := Finset.univ.image g
  have hS_disj : Disjoint S Λ := Finset.disjoint_left.mpr fun i hi hiΛ ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hpick x).choose.2 hiΛ
  let e : tFin ≃ S :=
    Equiv.ofBijective (fun x ↦ ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩)
      ⟨fun _ _ h ↦ hg_inj (Subtype.mk.inj h), fun ⟨i, hi⟩ ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨x, rfl⟩⟩
  have hcomp : (fun i : S ↦ F i.1) ∘ e = fun x : tFin ↦ x.1 := funext fun x ↦
    (hpick x).choose_spec
  have ht_li_coe : LinearIndependent 𝕜 fun x : tFin ↦ x.1 := by
    have hfun : (fun x : tFin ↦ x.1) =
        (Subtype.val : t → E) ∘ fun x : tFin ↦ ⟨x.1, ht_fin.mem_toFinset.mp x.2⟩ := rfl
    rw [hfun]
    exact ht_li.comp _ fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hS_li : LinearIndependent 𝕜 fun i : S ↦ F i.1 := by
    rw [← linearIndependent_equiv e (f := fun i : S ↦ F i.1), hcomp]
    exact ht_li_coe
  have hS_span : Submodule.span 𝕜 (Set.range fun i : S ↦ F i.1) = ⊤ := by
    have hrng : Set.range (fun i : S ↦ F i.1) = t := by
      have h1 : Set.range (fun i : S ↦ F i.1) = Set.range ((fun i : S ↦ F i.1) ∘ e) :=
        (e.surjective.range_comp _).symm
      rw [h1, hcomp]
      ext z
      simp [tFin, ht_fin.mem_toFinset]
    rw [hrng, ht_span, hsp]
  let B : Module.Basis S 𝕜 E := Module.Basis.mk hS_li hS_span.ge
  refine ⟨S, B, ?_, hS_disj, fun i ↦ Module.Basis.mk_apply hS_li hS_span.ge i⟩
  rw [← Fintype.card_coe S, ← Module.finrank_eq_card_basis B]

/-- Characterization of `m`-erasure robustness in terms of the existence of a surviving basis
after every erasure of size at most `m`. -/
theorem isErasureRobust_iff_forall_exists_basis {m : ℕ} {F : ι → E} :
    IsErasureRobust 𝕜 m F ↔
      ∀ Λ : Finset ι, Λ.card ≤ m →
        ∃ (S : Finset ι) (B : Module.Basis S 𝕜 E),
          S.card = Module.finrank 𝕜 E ∧ Disjoint S Λ ∧ ∀ i : S, B i = F i.1 := by
  refine ⟨fun h _ hΛ ↦ h.exists_card_sub_erasure_basis hΛ, fun h ↦ ?_⟩
  refine isErasureRobust_iff_forall_span_compl_eq_top.mpr fun Λ hΛ ↦ ?_
  obtain ⟨S, B, _, hdisj, hB⟩ := h Λ hΛ
  have hspB : Submodule.span 𝕜 (Set.range fun i : S ↦ F i.1) = ⊤ := by
    have hfun : (fun i : S ↦ F i.1) = B := funext fun i ↦ (hB i).symm
    rw [hfun]
    exact B.span_eq
  refine eq_top_iff.mpr (hspB ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.1, Finset.disjoint_left.mp hdisj i.2⟩, rfl⟩

/-- When `0 < Module.finrank 𝕜 E`, any `m`-erasure-robust frame satisfies
`Module.finrank 𝕜 E + m ≤ Fintype.card ι`. -/
theorem IsErasureRobust.finrank_add_le_card {m : ℕ} {F : ι → E} (hF : IsErasureRobust 𝕜 m F)
    (hpos : 0 < Module.finrank 𝕜 E) : Module.finrank 𝕜 E + m ≤ Fintype.card ι := by
  by_cases hm : m ≤ Fintype.card ι
  · obtain ⟨Λ, -, hΛ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (by simpa using hm)
    obtain ⟨S, _, hS, hdisj, _⟩ := hF.exists_card_sub_erasure_basis hΛ.le
    have hsub : S ⊆ Λᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
    have hle := Finset.card_le_card hsub
    rw [Finset.card_compl, hS, hΛ] at hle
    omega
  · have hΛ : (Finset.univ : Finset ι).card ≤ m := by
      rw [Finset.card_univ]
      omega
    obtain ⟨S, _, hS, hdisj, _⟩ := hF.exists_card_sub_erasure_basis hΛ
    have hS0 : S = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact Finset.disjoint_left.mp hdisj hi (Finset.mem_univ i)
    rw [hS0, Finset.card_empty] at hS
    omega

end FiniteDimensionalErasure

end ErasureRobust

end FullSparkAndErasure

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

/-- Positive `1`-based evaluation nodes `t j = j + 1` on `Fin n`. -/
def oneBasedNodes (n : ℕ) (j : Fin n) : ℝ := (j.1 : ℝ) + 1

/-- Definitional equation for `Matrix.oneBasedNodes`. -/
theorem oneBasedNodes_def (n : ℕ) (j : Fin n) :
    oneBasedNodes n j = (j.1 : ℝ) + 1 := rfl

/-- Evaluation of `Matrix.oneBasedNodes`. -/
@[simp, grind =]
theorem oneBasedNodes_apply (n : ℕ) (j : Fin n) :
    oneBasedNodes n j = (j.1 : ℝ) + 1 := rfl

/-- Positive non-vacuity witness: the `3 × 5` Vandermonde matrix with `1`-based integer nodes
`1, 2, 3, 4, 5` is totally positive. -/
theorem isTotallyPositive_vandermondeRect_oneBased_three_five :
    (vandermondeRect 3 (oneBasedNodes 5)).IsTotallyPositive :=
  isTotallyPositive_vandermondeRect 3
    (fun _ _ hij ↦ by
      simp only [oneBasedNodes_apply]
      gcongr
      exact Nat.cast_lt.mpr hij)
    (fun j ↦ by simp only [oneBasedNodes_apply]; positivity)

/-- The `3 × 5` Vandermonde matrix with `1`-based integer nodes `1, 2, 3, 4, 5` is totally
nonsingular. -/
theorem isTotallyNonsingular_vandermondeRect_oneBased_three_five :
    IsTotallyNonsingular (vandermondeRect 3 (oneBasedNodes 5)) :=
  isTotallyNonsingular_of_isTotallyPositive isTotallyPositive_vandermondeRect_oneBased_three_five

/-- The `3 × 5` Vandermonde matrix with `1`-based integer nodes `1, 2, 3, 4, 5` is full spark. -/
theorem isFullSpark_vandermondeRect_oneBased_three_five :
    (vandermondeRect 3 (oneBasedNodes 5)).IsFullSpark :=
  isTotallyNonsingular_vandermondeRect_oneBased_three_five.isFullSpark (by decide)

private lemma not_isTotallyNonsingular_of_finTwo_rows {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ)
    (r₀ r₁ : Fin m) (hr : r₀ ≠ r₁) (hdet0 : A r₀ 0 * A r₁ 1 - A r₀ 1 * A r₁ 0 = 0) :
    ¬ IsTotallyNonsingular A := by
  intro hTN
  let rows : Fin 2 → Fin m := ![r₀, r₁]
  have hrows : Function.Injective rows := fun a b h ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hr
    · exact absurd h.symm hr
    · rfl
  have hdet := hTN hrows Function.injective_id
  rw [det_fin_two] at hdet
  exact hdet hdet0

/-- Sharpness witness for distinct nodes: `vandermondeRect 2 ![1, 1]` has positive nodes yet
fails total nonsingularity. -/
theorem not_isTotallyNonsingular_vandermondeRect_dupNode :
    (∀ j : Fin 2, (0 : ℝ) < ![1, 1] j) ∧
      ¬ IsTotallyNonsingular (vandermondeRect 2 (![1, 1] : Fin 2 → ℝ)) := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  exact not_isTotallyNonsingular_of_finTwo_rows _ 0 1 (by decide)
    (by norm_num [vandermondeRect_apply])

/-- Sharpness witness for positivity of nodes: `t = ![-1, 1]` is injective and nonzero, yet
`vandermondeRect 3 t` fails total nonsingularity because rows `{0, 2}` produce
`[1, 1; 1, 1]`. -/
theorem not_isTotallyNonsingular_vandermondeRect_signFlip :
    Function.Injective (![-1, 1] : Fin 2 → ℝ) ∧
      (∀ j : Fin 2, (![-1, 1] : Fin 2 → ℝ) j ≠ 0) ∧
      ¬ IsTotallyNonsingular (vandermondeRect 3 (![-1, 1] : Fin 2 → ℝ)) := by
  refine ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h,
    fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  exact not_isTotallyNonsingular_of_finTwo_rows _ 0 2 (by decide)
    (by norm_num [vandermondeRect_apply])

/-- Sharpness witness for strict positivity (`0 < t j`): `t = ![0, 1]` is injective and
nonnegative, yet `vandermondeRect 3 t` fails total nonsingularity on rows `{1, 2}`. -/
theorem not_isTotallyNonsingular_vandermondeRect_zeroNode :
    Function.Injective (![0, 1] : Fin 2 → ℝ) ∧
      (∀ j : Fin 2, (0 : ℝ) ≤ ![0, 1] j) ∧
      ¬ IsTotallyNonsingular (vandermondeRect 3 (![0, 1] : Fin 2 → ℝ)) := by
  refine ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h,
    fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  exact not_isTotallyNonsingular_of_finTwo_rows _ 1 2 (by decide)
    (by norm_num [vandermondeRect_apply])

private lemma span_finTwo_pair_eq_top {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    Submodule.span ℝ {u, v} = ⊤ := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hc
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    have hc0 : (u 0 * v 1 - u 1 * v 0) * c 0 = 0 := by linear_combination v 1 * h0 - v 0 * h1
    have hc1 : (u 0 * v 1 - u 1 * v 0) * c 1 = 0 := by linear_combination -u 1 * h0 + u 0 * h1
    fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_left hdet
    · exact (mul_eq_zero.mp hc1).resolve_left hdet
  have hrng : Set.range (![u, v] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = {u, v} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hfr : Module.finrank ℝ (Submodule.span ℝ {u, v}) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  exact Submodule.eq_top_of_finrank_eq hfr

private lemma isFullSparkFrame_finTwo_of_pair_det {n : ℕ} (hn : 2 ≤ n)
    {F : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hdet : ∀ a b : Fin n, a ≠ b → F a 0 * F b 1 - F a 1 * F b 0 ≠ 0) :
    IsFullSparkFrame ℝ F := by
  have hpair : ∀ S : Finset (Fin n), S.card = 2 →
      Submodule.span ℝ (Set.range fun i : S ↦ F i.1) = ⊤ := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    have hrng : Set.range (fun i : ({a, b} : Finset (Fin n)) ↦ F i.1) = {F a, F b} := by
      ext x
      simp [Subtype.exists, eq_comm]
    rw [hrng]
    exact span_finTwo_pair_eq_top (hdet a b hab)
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := 2) (by simpa using hn)
  have hsp : Submodule.span ℝ (Set.range F) = ⊤ :=
    eq_top_iff.mpr ((hpair S₀ hS₀) ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.1, rfl⟩))
  refine isFullSparkFrame_iff_forall_span_eq_top.mpr
    ⟨(finiteDim_isFrame_iff_span_range_eq_top F).mpr hsp, fun S hS ↦ ?_⟩
  rw [finrank_euclideanSpace_fin] at hS
  exact hpair S hS

/-- Concrete `Fin 3` full-spark, `1`-erasure-robust frame in `EuclideanSpace ℝ (Fin 2)` given by
`{(1, 0), (0, 1), (1, 1)}`. -/
def fullSparkFrameFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- The frame `fullSparkFrameFinThree` is full spark on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFullSparkFrame_fullSparkFrameFinThree :
    IsFullSparkFrame ℝ fullSparkFrameFinThree :=
  isFullSparkFrame_finTwo_of_pair_det (by decide) fun a b hab ↦ by
    revert hab
    fin_cases a <;> fin_cases b <;> simp [fullSparkFrameFinThree]

/-- `fullSparkFrameFinThree` is `1`-erasure robust on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isErasureRobust_one_fullSparkFrameFinThree :
    IsErasureRobust ℝ 1 fullSparkFrameFinThree :=
  (isErasureRobust_iff_isFullSparkFrame (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).mpr
    isFullSparkFrame_fullSparkFrameFinThree

/-- Sharpness witness: `fullSparkFrameFinThree` cannot be `2`-erasure robust since
`finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 = 4 > 3`. -/
theorem not_isErasureRobust_two_fullSparkFrameFinThree :
    ¬ IsErasureRobust ℝ 2 fullSparkFrameFinThree := fun h ↦ by
  have hle := h.finrank_add_le_card (by rw [finrank_euclideanSpace_fin]; norm_num)
  rw [finrank_euclideanSpace_fin, Fintype.card_fin] at hle
  omega

/-- Concrete `Fin 3` frame `{(1, 0), (1, 0), (0, 1)}` over `EuclideanSpace ℝ (Fin 2)` that is a
frame yet not `1`-erasure robust and not full spark. -/
def dupAxisFrameFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, 1]

/-- `dupAxisFrameFinThree` is a frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_dupAxisFrameFinThree : IsFrame ℝ dupAxisFrameFinThree := by
  refine (finiteDim_isFrame_iff_span_range_eq_top dupAxisFrameFinThree).mpr (eq_top_iff.mpr ?_)
  have h02 : Submodule.span ℝ {dupAxisFrameFinThree 0, dupAxisFrameFinThree 2} = ⊤ :=
    span_finTwo_pair_eq_top (by norm_num [dupAxisFrameFinThree])
  refine h02 ▸ Submodule.span_mono ?_
  rintro _ (rfl | rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- `dupAxisFrameFinThree` is not `1`-erasure robust (erasing index `2` collapses the span to
`span {(1, 0)}`). -/
theorem not_isErasureRobust_one_dupAxisFrameFinThree :
    ¬ IsErasureRobust ℝ 1 dupAxisFrameFinThree := by
  intro hrob
  have hsp := isErasureRobust_iff_forall_span_compl_eq_top.mp hrob {2} (by simp)
  have hmem : WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) ∈
      Submodule.span ℝ (Set.range fun i : {j : Fin 3 // j ∉ ({2} : Finset (Fin 3))} ↦
        dupAxisFrameFinThree i.1) := by
    rw [hsp]
    trivial
  have hcoord : ∀ v ∈ Submodule.span ℝ (Set.range fun i :
      {j : Fin 3 // j ∉ ({2} : Finset (Fin 3))} ↦ dupAxisFrameFinThree i.1), v 1 = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp only [PiLp.add_apply]; linarith)
      (fun c a _ ha ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; rw [ha, mul_zero]) hv
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    fin_cases i
    · simp [dupAxisFrameFinThree]
    · simp [dupAxisFrameFinThree]
    · exact absurd (Finset.mem_singleton_self 2) hi
  have h1 := hcoord _ hmem
  norm_num at h1

/-- `dupAxisFrameFinThree` is not full spark. -/
theorem not_isFullSparkFrame_dupAxisFrameFinThree :
    ¬ IsFullSparkFrame ℝ dupAxisFrameFinThree := by
  rw [← isErasureRobust_iff_isFullSparkFrame (m := 1)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])]
  exact not_isErasureRobust_one_dupAxisFrameFinThree

/-- The `5`-vector `vandermondeRect 3 (oneBasedNodes 5)`-balanced frame in
`EuclideanSpace ℝ (Fin 2)` from the running exact-recovery example:
`{(1, 0), (-3, 1), (3, -3), (-1, 3), (0, -1)}`. -/
def vandermondeBalancedFrameFinFive : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-3, 1]
  | 2 => WithLp.toLp 2 ![3, -3]
  | 3 => WithLp.toLp 2 ![-1, 3]
  | 4 => WithLp.toLp 2 ![0, -1]

/-- `vandermondeBalancedFrameFinFive` has vanishing
`vandermondeRect 3 (oneBasedNodes 5)`-moments. -/
theorem sum_vandermondeRect_smul_vandermondeBalancedFrameFinFive (i : Fin 3) :
    ∑ j : Fin 5,
      vandermondeRect 3 (oneBasedNodes 5) i j • vandermondeBalancedFrameFinFive j =
      0 := by
  ext c
  fin_cases i <;> fin_cases c <;>
    simp [Fin.sum_univ_five, vandermondeRect_apply, oneBasedNodes_apply,
      vandermondeBalancedFrameFinFive] <;> norm_num

/-- `vandermondeBalancedFrameFinFive` is a full-spark frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFullSparkFrame_vandermondeBalancedFrameFinFive :
    IsFullSparkFrame ℝ vandermondeBalancedFrameFinFive :=
  isFullSparkFrame_finTwo_of_pair_det (by decide) fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (dsimp [vandermondeBalancedFrameFinFive]; norm_num)

/-- `vandermondeBalancedFrameFinFive` is `3`-erasure robust on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isErasureRobust_three_vandermondeBalancedFrameFinFive :
    IsErasureRobust ℝ 3 vandermondeBalancedFrameFinFive :=
  (isErasureRobust_iff_isFullSparkFrame (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).mpr
    isFullSparkFrame_vandermondeBalancedFrameFinFive

end Papers.arxiv_2610_11043
