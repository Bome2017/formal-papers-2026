module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Hannes Gernandt, Maria C.
   Honecker, Karl Worthmann, "Data informativity for feedback rectification of switched linear
   systems", arXiv:2607.19578, https://arxiv.org/abs/2607.19578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19578.Defs
public import Papers.arxiv_2607_19578.Lyapunov
public import Papers.arxiv_2607_19578.MooreRectification
public import Papers.arxiv_2607_19578.WillemsData
public import Papers.arxiv_2607_19578.DataRectification
public import PaperLib.Combinatorics.Matroid.RadoTransversal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Rado Verification and Depth-First Search for Feedback Rectification

Formalization of Section 3.2 (`ssec:numerical_rectifiability`) of Schmitz, Gernandt, Honecker, and
Worthmann, *Data informativity for feedback rectification of switched linear systems*
(`arXiv:2607.19578v2`), proved under standard Lean axioms.

## Main declarations

- `blockSCols`, `transversalMatrix`, `range_blockSCols_eq_iSup`,
  `rank_blockSCols_eq_finrank_iSup`, `isUnit_transversalMatrix_iff_linearIndependent`,
  `exists_basisMatrix_ker_reducedDataPencilReal`, `range_map_ofReal_mulVecLin_eq_ker`: block column
  concatenation, transversal column matrices, real basis matrices for reduced data pencils, and
  real-to-complex range/kernel compatibility.
- `rado_rectification_tfae`, `rado_rectification_iff_rank_test`,
  `rado_rectification_iff_transversal`, `rado_rectification_feedback_recovery`: Rado rank-test
  characterization, transversal selection, and real feedback/CQLF recovery
  (`prop:rado_rectification`).
- `RadoVertex`, `vertexCols`, `InSearchTree`, `SearchTreeEdge`, `root_inSearchTree`,
  `inSearchTree_truncate`, `exists_path_from_root_of_inSearchTree`, `inSearchTree_full_iff_isUnit`,
  `searchTree_extension_count_bound`, `dfsRadoSearch`, `dfsRadoSearch_sound`,
  `dfsRadoSearch_isSome_iff_inSearchTree`, `algorithm1_correctness`: search tree, complexity bound
  (`rem:complexity_alg1`), and end-to-end correctness of Algorithm `alg:1`.
- `complexPairBlock`, `realImagPairCols`, `realBlock_eig_iff_complex_eig`,
  `realBlock_closedLoop_iff_complex_eig`: real block representation for complex-conjugate pole
  tuples (`rem:complex`).
-/

public section

namespace Papers.arxiv_2607_19578

open Matrix

/-! ### Private real/complex matrix helpers -/

private lemma map_ofReal_mul_matrix {l m k : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m k ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma mulVec_map_ofReal_re {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℂ) (i : ι) :
    ((M.map Complex.ofReal *ᵥ v) i).re = (M *ᵥ (Complex.re ∘ v)) i := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

private lemma mulVec_map_ofReal_im {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℂ) (i : ι) :
    ((M.map Complex.ofReal *ᵥ v) i).im = (M *ᵥ (Complex.im ∘ v)) i := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma mulVec_map_ofReal_ofReal {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) :
    M.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) = Complex.ofReal ∘ (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum]

private lemma mulVec_map_ofReal_eq_zero_iff {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℂ) :
    M.map Complex.ofReal *ᵥ v = 0 ↔
      M *ᵥ (Complex.re ∘ v) = 0 ∧ M *ᵥ (Complex.im ∘ v) = 0 := by
  constructor
  · intro h; constructor <;> ext i
    · rw [← mulVec_map_ofReal_re, h]; rfl
    · rw [← mulVec_map_ofReal_im, h]; rfl
  · rintro ⟨hR, hI⟩; ext i; apply Complex.ext
    · rw [mulVec_map_ofReal_re, hR]; rfl
    · rw [mulVec_map_ofReal_im, hI]; rfl

private lemma mem_range_map_ofReal_mulVecLin_iff {ι κ : Type*} [Fintype κ]
    (S : Matrix ι κ ℝ) (v : ι → ℂ) :
    v ∈ LinearMap.range (S.map Complex.ofReal).mulVecLin ↔
      (Complex.re ∘ v) ∈ LinearMap.range S.mulVecLin ∧
        (Complex.im ∘ v) ∈ LinearMap.range S.mulVecLin := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨Complex.re ∘ c, by ext i; exact (mulVec_map_ofReal_re S c i).symm⟩,
      ⟨Complex.im ∘ c, by ext i; exact (mulVec_map_ofReal_im S c i).symm⟩⟩
  · rintro ⟨⟨cR, hR⟩, ⟨cI, hI⟩⟩
    refine ⟨fun j ↦ (cR j : ℂ) + Complex.I * (cI j : ℂ), ?_⟩
    ext i; apply Complex.ext
    · rw [Matrix.mulVecLin_apply, mulVec_map_ofReal_re]
      have hre : Complex.re ∘ (fun j ↦ (cR j : ℂ) + Complex.I * (cI j : ℂ)) = cR := by ext j; simp
      rw [hre]; exact congr_fun hR i
    · rw [Matrix.mulVecLin_apply, mulVec_map_ofReal_im]
      have him : Complex.im ∘ (fun j ↦ (cR j : ℂ) + Complex.I * (cI j : ℂ)) = cI := by ext j; simp
      rw [him]; exact congr_fun hI i

private lemma rank_map_ofReal_le {n : ℕ} {κ : Type*} [Fintype κ] (A : Matrix (Fin n) κ ℝ) :
    (A.map Complex.ofReal).rank ≤ A.rank := by
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.range A.mulVecLin
  let b := Module.finBasis ℝ K
  let g : Fin (Module.finrank ℝ K) → (Fin n → ℂ) := fun k ↦ Complex.ofReal ∘ (b k : Fin n → ℝ)
  have hsub : LinearMap.range (A.map Complex.ofReal).mulVecLin ≤
      LinearMap.range (Fintype.linearCombination ℂ g) := by
    intro v hv
    rcases (mem_range_map_ofReal_mulVecLin_iff A v).mp hv with ⟨hR, hI⟩
    have hv_decomp : v = (Complex.ofReal ∘ (Complex.re ∘ v)) +
        Complex.I • (Complex.ofReal ∘ (Complex.im ∘ v)) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      calc v i = (v i).re + (v i).im * Complex.I := (Complex.re_add_im (v i)).symm
        _ = (v i).re + Complex.I * (v i).im := by ring
    have hreal : ∀ w : Fin n → ℝ, w ∈ K →
        (Complex.ofReal ∘ w) ∈ LinearMap.range (Fintype.linearCombination ℂ g) := by
      intro w hw
      refine ⟨fun k ↦ (b.repr ⟨w, hw⟩ k : ℂ), ?_⟩
      have hrepr : w = ∑ k, b.repr ⟨w, hw⟩ k • (b k : Fin n → ℝ) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      ext i
      rw [Fintype.linearCombination_apply, Finset.sum_apply]
      have hi := congr_fun hrepr i
      simp only [Function.comp_apply, hi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, g]
    rw [hv_decomp]
    exact Submodule.add_mem _ (hreal _ hR) (Submodule.smul_mem _ _ (hreal _ hI))
  calc
    (A.map Complex.ofReal).rank
        = Module.finrank ℂ (LinearMap.range (A.map Complex.ofReal).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (LinearMap.range (Fintype.linearCombination ℂ g)) :=
        Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℂ (Fin (Module.finrank ℝ K) → ℂ) := LinearMap.finrank_range_le _
    _ = A.rank := by rw [Module.finrank_pi, Fintype.card_fin]; rfl

private lemma rank_eq_cols_iff_linearIndependent {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    M.rank = k ↔ LinearIndependent ℝ M.col := by
  have hker_iff : LinearMap.ker M.mulVecLin = ⊥ ↔ LinearIndependent ℝ M.col := by
    rw [Submodule.eq_bot_iff, Fintype.linearIndependent_iff]
    constructor
    · intro h c hc i
      have hmul : M *ᵥ c = 0 := by
        ext r; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hc r
      exact congr_fun (h c hmul) i
    · intro h c hc; ext i; apply h c; ext r
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congr_fun hc r
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  constructor
  · intro hrank
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
      change Module.finrank ℝ (LinearMap.range M.mulVecLin) = k at hrank; omega
    exact hker_iff.mp (Submodule.finrank_eq_zero.mp hker0)
  · intro hli
    have hker0 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
      rw [hker_iff.mpr hli, finrank_bot]
    change Module.finrank ℝ (LinearMap.range M.mulVecLin) = k; omega

private lemma exists_col_transversal_of_linearIndependent {n : ℕ} {p : Fin n → Type*}
    [∀ i, Fintype (p i)] (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    {v : Fin n → Fin n → ℝ} (hv : LinearIndependent ℝ v)
    (hmem : ∀ i, v i ∈ LinearMap.range (S i).mulVecLin) :
    ∃ j : ∀ i, p i, LinearIndependent ℝ (fun i ↦ (S i).col (j i)) := by
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ w : Fin n → Fin n → ℝ, LinearIndependent ℝ w ∧
        (∀ i : Fin n, i.1 < k → ∃ c : p i, w i = (S i).col c) ∧
        (∀ i : Fin n, k ≤ i.1 → w i = v i) := by
    intro k; induction k with
    | zero => intro _; exact ⟨v, hv, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw_li, hw_lt, hw_ge⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin n := ⟨k, hk⟩
      let U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (w '' {i : Fin n | i ≠ i₀})
      have hnot : w i₀ ∉ U := by
        simpa [U] using hw_li.notMem_span_image (show i₀ ∉ {i : Fin n | i ≠ i₀} by simp)
      have hwi₀ : w i₀ ∈ Submodule.span ℝ (Set.range (S i₀).col) := by
        rw [← Matrix.range_mulVecLin, hw_ge i₀ le_rfl]; exact hmem i₀
      have hex : ∃ c : p i₀, (S i₀).col c ∉ U := by
        by_contra hall; push Not at hall
        exact hnot ((Submodule.span_le.mpr (by rintro _ ⟨c, rfl⟩; exact hall c)) hwi₀)
      rcases hex with ⟨c₀, hc₀⟩
      refine ⟨Function.update w i₀ ((S i₀).col c₀), ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro g hg i
        by_cases hgi₀ : g i₀ = 0
        · refine Fintype.linearIndependent_iff.mp hw_li g ?_ i
          rw [← hg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i₀
          · subst hj; simp [hgi₀]
          · simp [Function.update_of_ne hj]
        · exfalso; apply hc₀
          have hsum : g i₀ • (S i₀).col c₀ + ∑ j ∈ Finset.univ.erase i₀, g j • w j = 0 := by
            rw [← hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
            congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hcol_eq : (S i₀).col c₀ =
              -((g i₀)⁻¹ • ∑ j ∈ Finset.univ.erase i₀, g j • w j) := by
            have h2 := congrArg ((g i₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
            simpa only [smul_smul, inv_mul_cancel₀ hgi₀, one_smul, smul_neg] using h2
          rw [hcol_eq]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨j, Finset.ne_of_mem_erase hj, rfl⟩)))
      · intro i hi
        by_cases hik : i.1 < k
        · have hne : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
          rw [Function.update_of_ne hne]; exact hw_lt i hik
        · have heq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst heq; exact ⟨c₀, by simp⟩
      · intro i hi
        have hne : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega
        rw [Function.update_of_ne hne]; exact hw_ge i (Nat.le_of_succ_le hi)
  obtain ⟨w, hw_li, hw_lt, _⟩ := hstep n le_rfl
  choose j hj using fun i : Fin n ↦ hw_lt i i.isLt
  have heq : (fun i ↦ (S i).col (j i)) = w := by funext i; exact (hj i).symm
  exact ⟨j, heq.symm ▸ hw_li⟩

/-! ### Section 1: Block column matrix, transversal matrix, and real-to-complex compatibility -/

section BlockAndTransversal

/-- Horizontal concatenation `[S_i]_{i ∈ I}` of the real matrices `S i` for indices `i ∈ I`. -/
def blockSCols {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (I : Finset (Fin n)) : Matrix (Fin n) (Σ i : I, p i) ℝ :=
  Matrix.of fun r c ↦ S c.1.1 r c.2

/-- Definitional equation for `blockSCols`. -/
theorem blockSCols_def {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (I : Finset (Fin n)) :
    blockSCols S I = Matrix.of fun r c ↦ S c.1.1 r c.2 := by
  rfl

/-- Entry evaluation for `blockSCols`. -/
@[simp]
lemma blockSCols_apply {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (I : Finset (Fin n)) (r : Fin n) (c : Σ i : I, p i) :
    blockSCols S I r c = S c.1.1 r c.2 := by
  rfl

/-- Column evaluation for `blockSCols`. -/
@[simp]
lemma blockSCols_col {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (I : Finset (Fin n)) (c : Σ i : I, p i) :
    (blockSCols S I).col c = (S c.1.1).col c.2 := by
  rfl

/-- Square matrix `[s_{1, j_1} … s_{n, j_n}]` formed by picking one column `j i` from each `S i`. -/
def transversalMatrix {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (j : ∀ i, p i) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r i ↦ S i r (j i)

/-- Definitional equation for `transversalMatrix`. -/
theorem transversalMatrix_def {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (j : ∀ i, p i) :
    transversalMatrix S j = Matrix.of fun r i ↦ S i r (j i) := by
  rfl

/-- Entry evaluation for `transversalMatrix`. -/
@[simp]
lemma transversalMatrix_apply {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (j : ∀ i, p i) (r i : Fin n) :
    transversalMatrix S j r i = S i r (j i) := by
  rfl

/-- Column evaluation for `transversalMatrix`. -/
@[simp]
lemma transversalMatrix_col {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (j : ∀ i, p i) (i : Fin n) :
    (transversalMatrix S j).col i = (S i).col (j i) := by
  rfl

/-- The column space of `[S_i]_{i ∈ I}` equals the sum `⨆ i ∈ I, im(S_i)`. -/
theorem range_blockSCols_eq_iSup {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (I : Finset (Fin n)) :
    LinearMap.range (blockSCols S I).mulVecLin = ⨆ i ∈ I, LinearMap.range (S i).mulVecLin := by
  have hrange : Set.range (blockSCols S I).col = ⋃ i ∈ I, Set.range (S i).col := by
    ext v; simp only [Set.mem_range, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨⟨i, hi⟩, c⟩, h⟩ ↦ ⟨i, hi, c, h⟩, fun ⟨i, hi, c, h⟩ ↦ ⟨⟨⟨i, hi⟩, c⟩, h⟩⟩
  rw [Matrix.range_mulVecLin, hrange, Submodule.span_iUnion]
  refine iSup_congr fun i ↦ ?_
  rw [Submodule.span_iUnion]
  exact iSup_congr fun _ ↦ (Matrix.range_mulVecLin (S i)).symm

/-- The rank of `[S_i]_{i ∈ I}` equals `dim(∑_{i ∈ I} im(S_i))`. -/
theorem rank_blockSCols_eq_finrank_iSup {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (I : Finset (Fin n)) :
    (blockSCols S I).rank = Module.finrank ℝ ↥(⨆ i ∈ I, LinearMap.range (S i).mulVecLin) := by
  change Module.finrank ℝ (LinearMap.range (blockSCols S I).mulVecLin) = _
  rw [range_blockSCols_eq_iSup]

/-- The transversal matrix `[s_{1, j_1} … s_{n, j_n}]` is nonsingular iff its selected columns
are linearly independent over `ℝ`. -/
theorem isUnit_transversalMatrix_iff_linearIndependent {n : ℕ} {p : Fin n → Type*}
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (j : ∀ i, p i) :
    IsUnit (transversalMatrix S j) ↔ LinearIndependent ℝ (fun i ↦ (S i).col (j i)) := by
  have hcol : (transversalMatrix S j).col = fun i ↦ (S i).col (j i) := by
    funext i; exact transversalMatrix_col S j i
  rw [← hcol]
  exact (Matrix.linearIndependent_col_iff_isUnit (A := transversalMatrix S j)).symm

/-- Existence of a real basis matrix `S` with linearly independent columns whose range equals the
kernel of the real reduced data pencil `Φ(λ)`. -/
theorem exists_basisMatrix_ker_reducedDataPencilReal {Q : Type*} {n : ℕ} {r : Q → ℕ}
    (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ) (lam : Q → ℝ) :
    ∃ (d : ℕ) (S : Matrix (Fin n) (Fin d) ℝ),
      LinearIndependent ℝ S.col ∧
      LinearMap.range S.mulVecLin =
        LinearMap.ker (reducedDataPencilReal L₀ L₁ lam).mulVecLin := by
  let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (reducedDataPencilReal L₀ L₁ lam).mulVecLin
  let b := Module.finBasis ℝ K
  let d : ℕ := Module.finrank ℝ K
  let S : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun row col ↦ (b col : Fin n → ℝ) row
  have hcol : S.col = fun col ↦ (b col : Fin n → ℝ) := by funext col; ext row; rfl
  refine ⟨d, S, ?_, ?_⟩
  · rw [hcol]
    exact b.linearIndependent.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · rw [Matrix.range_mulVecLin, hcol]
    have hmap : Set.range (fun col ↦ (b col : Fin n → ℝ)) = K.subtype '' Set.range b := by
      ext v; simp
    rw [hmap, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Real-to-complex kernel/range compatibility: if a real matrix `S` satisfies `im(S) = ker(M)`
over `ℝ`, then its complexification satisfies `im(S_ℂ) = ker(M_ℂ)` over `ℂ`. -/
theorem range_map_ofReal_mulVecLin_eq_ker {ι p : Type*} [Fintype p] {n : ℕ}
    {S : Matrix (Fin n) p ℝ} {M : Matrix ι (Fin n) ℝ}
    (hSM : LinearMap.range S.mulVecLin = LinearMap.ker M.mulVecLin) :
    LinearMap.range (S.map Complex.ofReal).mulVecLin =
      LinearMap.ker (M.map Complex.ofReal).mulVecLin := by
  ext v
  rw [mem_range_map_ofReal_mulVecLin_iff, hSM, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    mulVec_map_ofReal_eq_zero_iff]

end BlockAndTransversal

/-! ### Section 2: Rado verification and feedback recovery (`prop:rado_rectification`) -/

section RadoRectification

variable {Q : Type*} {n m : ℕ} {T r : Q → ℕ}

/-- **Proposition `prop:rado_rectification`**: for prescribed real pole tuples `λ_i ∈ ℝ^Q` and
real matrices `S_i` spanning `ker Φ(λ_i)`, the following are equivalent:
1. the data are informative for feedback rectification with `{λ_i}`;
2. for every nonempty `I ⊆ Fin n`, `|I| ≤ rank([S_i]_{i ∈ I})`;
3. there exist column indices `j_i` such that `V = [s_{1, j_1} … s_{n, j_n}]` is nonsingular. -/
theorem rado_rectification_tfae
    {X : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {U : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    {lam : Fin n → Q → ℝ}
    {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {S : ∀ i, Matrix (Fin n) (p i) ℝ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hS : ∀ i, LinearMap.range (S i).mulVecLin =
      LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin) :
    List.TFAE
      [ IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)),
        ∀ I : Finset (Fin n), I.Nonempty → I.card ≤ (blockSCols S I).rank,
        ∃ j : ∀ i, p i, IsUnit (transversalMatrix S j) ] := by
  tfae_have 1 → 2 := by
    intro hInf I _
    rw [fixed_poles_informativity_iff_reducedDataPencil hCons hL] at hInf
    rcases hInf with ⟨_, v, hv, _, hker⟩
    have hv_mem : ∀ i ∈ I,
        v i ∈ LinearMap.range ((blockSCols S I).map Complex.ofReal).mulVecLin := by
      intro i hi
      have hkeri : v i ∈ LinearMap.ker
          ((reducedDataPencilReal L₀ L₁ (lam i)).map Complex.ofReal).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, reducedDataPencilReal_map_ofReal]
        exact hker i
      rw [← range_map_ofReal_mulVecLin_eq_ker (hS i)] at hkeri
      rcases hkeri with ⟨c, hc⟩
      refine ⟨fun idx ↦ if hidx : idx.1.1 = i then c (hidx ▸ idx.2) else 0, ?_⟩
      ext row
      rw [Matrix.mulVecLin_apply] at hc ⊢
      rw [← congr_fun hc row]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, blockSCols_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb; have hne : b.1 ≠ i := fun h ↦ hb (Subtype.ext h); simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hspan_le : Submodule.span ℂ (Set.range (fun i : I ↦ v i.1)) ≤
        LinearMap.range ((blockSCols S I).map Complex.ofReal).mulVecLin :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hv_mem i.1 i.2)
    have hli : LinearIndependent ℂ (fun i : I ↦ v i.1) := hv.comp Subtype.val Subtype.val_injective
    calc
      I.card = Fintype.card I := (Fintype.card_coe I).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i : I ↦ v i.1))) :=
          (finrank_span_eq_card hli).symm
      _ ≤ ((blockSCols S I).map Complex.ofReal).rank := Submodule.finrank_mono hspan_le
      _ ≤ (blockSCols S I).rank := rank_map_ofReal_le (blockSCols S I)
  tfae_have 2 → 3 := by
    intro hRank
    have hRado : ∀ I : Finset (Fin n),
        I.card ≤ Module.finrank ℝ ↥(⨆ i ∈ I, LinearMap.range (S i).mulVecLin) := by
      intro I
      by_cases hI : I.Nonempty
      · rw [← rank_blockSCols_eq_finrank_iSup]; exact hRank I hI
      · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; exact Nat.zero_le _
    obtain ⟨v, hv_li, hv_mem⟩ :=
      (LinearIndependent.exists_transversal_iff_forall_finrank_span_ge
        (fun i ↦ LinearMap.range (S i).mulVecLin)).mpr hRado
    obtain ⟨j, hj⟩ := exists_col_transversal_of_linearIndependent S hv_li hv_mem
    exact ⟨j, (isUnit_transversalMatrix_iff_linearIndependent S j).mpr hj⟩
  tfae_have 3 → 1 := by
    rintro ⟨j, hV⟩
    rw [fixed_poles_informativity_iff_reducedDataPencil hCons hL]
    let v : Fin n → Fin n → ℂ := fun i ↦ Complex.ofReal ∘ (S i).col (j i)
    have hV_eq : vecCols v = (transversalMatrix S j).map Complex.ofReal := by
      ext r c; simp [v, vecCols_apply, transversalMatrix_apply]
    have hv_lin : LinearIndependent ℂ v := by
      rw [← isUnit_vecCols_iff_linearIndependent, hV_eq]
      exact isUnit_map_ofReal_iff.mpr hV
    have hinv : IsTupleConjugateInvolution id (fun i q ↦ (lam i q : ℂ)) v := by
      rw [isTupleConjugateInvolution_iff]
      exact ⟨fun _ ↦ rfl, fun i q ↦ by simp, fun i ↦ by ext r; simp [v]⟩
    refine ⟨id, v, hv_lin, hinv, fun i ↦ ?_⟩
    have hcol_ker : (S i).col (j i) ∈
        LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin := by
      classical
      rw [← hS i]; exact ⟨Pi.single (j i) 1, by simp [Matrix.mulVec_single]⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hcol_ker
    rw [← reducedDataPencilReal_map_ofReal, mulVec_map_ofReal_ofReal, hcol_ker]
    ext idx; simp
  tfae_finish

/-- Equivalence between data informativity for prescribed real poles and the Rado rank test
(`prop:rado_rectification`, `(i) ↔ (ii)`). -/
theorem rado_rectification_iff_rank_test
    {X : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {U : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    {lam : Fin n → Q → ℝ}
    {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {S : ∀ i, Matrix (Fin n) (p i) ℝ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hS : ∀ i, LinearMap.range (S i).mulVecLin =
      LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin) :
    IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) ↔
      ∀ I : Finset (Fin n), I.Nonempty → I.card ≤ (blockSCols S I).rank :=
  (rado_rectification_tfae hCons hL hS).out 1 2

/-- Equivalence between data informativity for prescribed real poles and existence of a nonsingular
column transversal `V = [s_{1, j_1} … s_{n, j_n}]` (`prop:rado_rectification`, `(i) ↔ (iii)`). -/
theorem rado_rectification_iff_transversal
    {X : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {U : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    {lam : Fin n → Q → ℝ}
    {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {S : ∀ i, Matrix (Fin n) (p i) ℝ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hS : ∀ i, LinearMap.range (S i).mulVecLin =
      LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin) :
    IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) ↔
      ∃ j : ∀ i, p i, IsUnit (transversalMatrix S j) :=
  (rado_rectification_tfae hCons hL hS).out 1 3

/-- **Feedback recovery and CQLF certification (`prop:rado_rectification`, `eq:G_recovery`)**:
given a nonsingular transversal `V = [s_{1, j_1} … s_{n, j_n}]`:
1. for every mode `q`, there exists a real matrix `G_q` solving `X_q G_q = V` and
   `X_q^+ G_q = V Λ_q`;
2. for any such real family `G`, `F_q = U_q G_q V⁻¹` satisfies `F_q V = U_q G_q` and rectifies
   every consistent `(A, B) ∈ Σ_q(D_q)` with modal matrix `V`;
3. if `|λ_{q,i}| < 1` for all `i, q` and `Q` is finite, then `P = (V⁻¹)ᵀ V⁻¹` is a CQLF certifying
   exponential and asymptotic stability for every consistent switched family `(A, B)`. -/
theorem rado_rectification_feedback_recovery [Finite Q]
    {X : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {U : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    {lam : Fin n → Q → ℝ}
    {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {S : ∀ i, Matrix (Fin n) (p i) ℝ}
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hS : ∀ i, LinearMap.range (S i).mulVecLin =
      LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin)
    {j : ∀ i, p i} (hV : IsUnit (transversalMatrix S j)) :
    let V : Matrix (Fin n) (Fin n) ℝ := transversalMatrix S j
    (∀ q, ∃ Gq : Matrix (Fin (T q)) (Fin n) ℝ,
      X q * Gq = V ∧ XPlus q * Gq = V * Matrix.diagonal (fun i ↦ lam i q)) ∧
    (∀ G : ∀ q, Matrix (Fin (T q)) (Fin n) ℝ,
      (∀ q, X q * G q = V) →
      (∀ q, XPlus q * G q = V * Matrix.diagonal (fun i ↦ lam i q)) →
      let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ U q * G q * V⁻¹
      let P : Matrix (Fin n) (Fin n) ℝ := (V⁻¹)ᵀ * V⁻¹
      (∀ q, F q * V = U q * G q) ∧
      (∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
          (A + B * F q) * V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
          A + B * F q = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹) ∧
      ((∀ i q, |lam i q| < 1) →
        ∀ (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ),
          (∀ q, (A q, B q) ∈ consistentSet (X q) (U q) (XPlus q)) →
            IsCQLF (fun q ↦ A q + B q * F q) P ∧
            IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
            IsAsymptoticallyStable (fun q ↦ A q + B q * F q))) := by
  intro V
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  constructor
  · intro q
    have hcol : ∀ i : Fin n, ∃ g : Fin (T q) → ℝ,
        X q *ᵥ g = (S i).col (j i) ∧ XPlus q *ᵥ g = lam i q • (S i).col (j i) := by
      intro i
      have hker : (S i).col (j i) ∈
          LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin := by
        classical
        rw [← hS i]; exact ⟨Pi.single (j i) 1, by simp [Matrix.mulVec_single]⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
      have hmem : (Complex.ofReal ∘ (S i).col (j i)) ∈
          dataEigenspace X XPlus (fun q' ↦ (lam i q' : ℂ)) := by
        rw [dataEigenspace_eq_ker_reducedDataPencil hL, LinearMap.mem_ker, Matrix.mulVecLin_apply,
          ← reducedDataPencilReal_map_ofReal, mulVec_map_ofReal_ofReal, hker]
        ext idx; simp
      rcases (mem_dataEigenspaceMode_iff (X q) (XPlus q) (lam i q : ℂ) _).mp
          ((mem_dataEigenspace_iff X XPlus _ _).mp hmem q) with ⟨g_ℂ, hg_ker, hg_X⟩
      refine ⟨Complex.re ∘ g_ℂ, by ext r; rw [← mulVec_map_ofReal_re, hg_X]; rfl, ?_⟩
      ext r
      have hdiff : ((XPlus q - lam i q • X q).map Complex.ofReal) *ᵥ g_ℂ = 0 := by
        have hmap : (XPlus q - lam i q • X q).map Complex.ofReal =
            (XPlus q).map Complex.ofReal - (lam i q : ℂ) • (X q).map Complex.ofReal := by
          ext a b; simp
        rw [hmap, hg_ker]
      have h0 := congr_fun ((mulVec_map_ofReal_eq_zero_iff _ g_ℂ).mp hdiff).1 r
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec] at h0
      have hx : (X q *ᵥ (Complex.re ∘ g_ℂ)) r = (S i).col (j i) r := by
        rw [← mulVec_map_ofReal_re, hg_X]; rfl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hx] at h0 ⊢
      linarith
    choose g hgX hgXP using hcol
    refine ⟨Matrix.of fun t i ↦ g i t, ?_, ?_⟩
    · ext r i
      simpa [V, transversalMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congr_fun (hgX i) r
    · ext r i
      rw [Matrix.mul_diagonal]
      simpa [V, transversalMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        mul_comm] using
        congr_fun (hgXP i) r
  · intro G hXG hXPlusG F P
    have hFV : ∀ q, F q * V = U q * G q := fun q ↦ by
      simp only [F, Matrix.mul_assoc, Matrix.nonsing_inv_mul V hVdet, Matrix.mul_one]
    have hRect : ∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
          (A + B * F q) * V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
          A + B * F q = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹ := by
      intro q A B hAB
      have hmul : (A + B * F q) * V = V * Matrix.diagonal (fun i ↦ lam i q) := calc
        (A + B * F q) * V = A * V + B * (F q * V) := by rw [Matrix.add_mul, Matrix.mul_assoc]
        _ = A * (X q * G q) + B * (U q * G q) := by rw [hFV q, hXG q]
        _ = (A * X q + B * U q) * G q := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul]
        _ = XPlus q * G q := by rw [← (mem_consistentSet_iff _ _ _ _ _).mp hAB]
        _ = V * Matrix.diagonal (fun i ↦ lam i q) := hXPlusG q
      exact ⟨hmul, by
        calc A + B * F q = (A + B * F q) * V * V⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one]
          _ = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹ := by rw [hmul]⟩
    refine ⟨hFV, hRect, fun hEig A B hAB ↦ ?_⟩
    have hV_ℂ : IsUnit (V.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hV
    have hinv_ℂ : IsTupleConjugateInvolution id (fun i q ↦ (lam i q : ℂ))
        (fun i ↦ (V.map Complex.ofReal).col i) := by
      rw [isTupleConjugateInvolution_iff]
      exact ⟨fun _ ↦ rfl, fun i q ↦ by simp, fun i ↦ by ext r; simp⟩
    have hG_conj : ∀ q, IsConjugationCompatible id ((G q).map Complex.ofReal) := fun q ↦ by
      rw [isConjugationCompatible_iff]
      exact ⟨fun _ ↦ rfl, fun i ↦ by ext r; simp⟩
    have hstab := informativity_explicit_feedback_and_schur_stability (U := U)
      (lam := fun i q ↦ (lam i q : ℂ)) (fun i q ↦ by simpa [Complex.norm_real] using hEig i q)
      hV_ℂ hinv_ℂ hG_conj
      (fun q ↦ by rw [← map_ofReal_mul_matrix, hXG q])
      (fun q ↦ by rw [← map_ofReal_mul_matrix, hXPlusG q, map_ofReal_mul_matrix,
        map_ofReal_diagonal])
    have hF_eq : (fun q ↦ ((U q).map Complex.ofReal * (G q).map Complex.ofReal *
        (V.map Complex.ofReal)⁻¹).map Complex.re) = F := by
      funext q
      rw [inv_map_ofReal hV, ← map_ofReal_mul_matrix, ← map_ofReal_mul_matrix]
      ext r c; simp [F, V]
    have hP_eq : ((V.map Complex.ofReal)⁻¹ᴴ * (V.map Complex.ofReal)⁻¹).map Complex.re = P := by
      rw [inv_map_ofReal hV]
      have hconj : (V⁻¹.map Complex.ofReal)ᴴ = (V⁻¹)ᵀ.map Complex.ofReal := by ext r c; simp
      rw [hconj, ← map_ofReal_mul_matrix]
      ext r c; simp [P, V]
    have hres := hstab.2.2 A B hAB
    rw [hF_eq, hP_eq] at hres
    exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

end RadoRectification

/-! ### Section 3: Search tree `G = (V, E)` and Algorithm `alg:1` -/

section SearchTreeAndAlg1

/-- A vertex `ν = (j_1, …, j_k)` (`0 ≤ k ≤ n`) of the column-selection search tree `G = (V, E)`. -/
structure RadoVertex {n : ℕ} (p : Fin n → Type*) where
  /-- Length `k ≤ n` of the partial tuple. -/
  len : ℕ
  /-- Upper bound `len ≤ n`. -/
  hlen : len ≤ n
  /-- Chosen column indices `j_i ∈ p i` for `i < len`. -/
  idx : ∀ i : Fin len, p ⟨i.1, Nat.lt_of_lt_of_le i.isLt hlen⟩

namespace RadoVertex

/-- Extensionality for equal-length `RadoVertex` tuples. -/
lemma ext_of_len {n : ℕ} {p : Fin n → Type*} {ν₁ ν₂ : RadoVertex p} (hlen : ν₁.len = ν₂.len)
    (hidx : ∀ i : Fin ν₁.len, ν₁.idx i = ν₂.idx ⟨i.1, hlen ▸ i.isLt⟩) : ν₁ = ν₂ := by
  cases ν₁ with | mk l₁ hl₁ f₁ =>
  cases ν₂ with | mk l₂ hl₂ f₂ =>
  dsimp at hlen; subst hlen; congr 1; funext i; exact hidx i

/-- The root vertex `()` of length `0`. -/
@[expose] def root {n : ℕ} (p : Fin n → Type*) : RadoVertex p :=
  ⟨0, Nat.zero_le n, fun i ↦ Fin.elim0 i⟩

/-- One-entry extension `(ν, j)` appending `j ∈ p len` to a partial vertex `ν` of length `< n`. -/
@[expose] def extend {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (h : ν.len < n)
    (j : p ⟨ν.len, h⟩) : RadoVertex p :=
  ⟨ν.len + 1, h, fun i ↦
    if hi : i.1 < ν.len then ν.idx ⟨i.1, hi⟩
    else cast (congrArg p (Fin.ext (show ν.len = i.1 by omega))) j⟩

/-- Indexing an extended vertex at a strictly earlier position. -/
lemma extend_idx_lt {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (h : ν.len < n)
    (j : p ⟨ν.len, h⟩) (i : Fin (ν.len + 1)) (hi : i.1 < ν.len) :
    (ν.extend h j).idx i = ν.idx ⟨i.1, hi⟩ := by
  simp [extend, hi]

/-- Indexing an extended vertex at its newly appended last entry. -/
lemma extend_idx_last {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (h : ν.len < n)
    (j : p ⟨ν.len, h⟩) :
    (ν.extend h j).idx ⟨ν.len, Nat.lt_succ_self _⟩ = j := by
  simp [extend]

/-- Prefix truncation `(j_1, …, j_k)` of `ν` to length `k ≤ ν.len`. -/
@[expose] def truncate {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (k : ℕ) (hk : k ≤ ν.len) :
    RadoVertex p :=
  ⟨k, le_trans hk ν.hlen, fun i ↦ ν.idx ⟨i.1, Nat.lt_of_lt_of_le i.isLt hk⟩⟩

/-- Truncating to length `0` gives the root vertex. -/
lemma truncate_zero {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) :
    ν.truncate 0 (Nat.zero_le _) = root p :=
  ext_of_len rfl fun i ↦ Fin.elim0 i

/-- Truncating to full length `ν.len` is the identity. -/
lemma truncate_self {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) :
    ν.truncate ν.len le_rfl = ν :=
  ext_of_len rfl fun _ ↦ rfl

/-- Truncating a one-entry extension back to `ν.len` recovers `ν`. -/
lemma truncate_extend {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (h : ν.len < n)
    (j : p ⟨ν.len, h⟩) :
    (ν.extend h j).truncate ν.len (Nat.le_succ _) = ν :=
  ext_of_len rfl fun i ↦ extend_idx_lt ν h j ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ i.isLt

/-- Successive truncations differ by a single extension step. -/
lemma truncate_succ_eq_extend {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p)
    (k : ℕ) (hk : k < ν.len) :
    ν.truncate (k + 1) hk =
      (ν.truncate k (Nat.le_of_lt hk)).extend (Nat.lt_of_lt_of_le hk ν.hlen) (ν.idx ⟨k, hk⟩) := by
  refine ext_of_len rfl fun i ↦ ?_
  by_cases hi : i.1 < k
  · simp [truncate, extend, hi]
  · have hlt : i.1 < k + 1 := i.isLt
    have hik : i.1 = k := by omega
    cases i; dsimp at hik; subst hik; simp [truncate, extend]

/-- Construct a length-`n` vertex from a full transversal index tuple `j : ∀ i, p i`. -/
@[expose] def ofFull {n : ℕ} {p : Fin n → Type*} (j : ∀ i : Fin n, p i) : RadoVertex p :=
  ⟨n, le_rfl, fun i ↦ j i⟩

/-- Extract a full transversal index tuple from a length-`n` vertex. -/
@[expose] def toFull {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (h : ν.len = n) :
    ∀ i : Fin n, p i :=
  fun i ↦ ν.idx ⟨i.1, h.symm ▸ i.isLt⟩

/-- `toFull` is a left inverse to `ofFull`. -/
@[simp]
lemma toFull_ofFull {n : ℕ} {p : Fin n → Type*} (j : ∀ i : Fin n, p i) :
    (ofFull j).toFull rfl = j := by
  rfl

/-- `ofFull` is a left inverse to `toFull` on length-`n` vertices. -/
lemma ofFull_toFull {n : ℕ} {p : Fin n → Type*} (ν : RadoVertex p) (h : ν.len = n) :
    ofFull (ν.toFull h) = ν :=
  ext_of_len h.symm fun _ ↦ rfl

end RadoVertex

/-- Matrix `[s_{1, j_1} … s_{k, j_k}]` of columns selected by a partial vertex `ν`. -/
def vertexCols {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) : Matrix (Fin n) (Fin ν.len) ℝ :=
  Matrix.of fun r i ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.isLt ν.hlen⟩ r (ν.idx i)

/-- Definitional equation for `vertexCols`. -/
theorem vertexCols_def {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) :
    vertexCols S ν =
      Matrix.of fun r i ↦ S ⟨i.1, Nat.lt_of_lt_of_le i.isLt ν.hlen⟩ r (ν.idx i) := by
  rfl

/-- Entry evaluation for `vertexCols`. -/
@[simp]
lemma vertexCols_apply {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) (r : Fin n) (i : Fin ν.len) :
    vertexCols S ν r i = S ⟨i.1, Nat.lt_of_lt_of_le i.isLt ν.hlen⟩ r (ν.idx i) := by
  rfl

/-- Column evaluation for `vertexCols`. -/
@[simp]
lemma vertexCols_col {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) (i : Fin ν.len) :
    (vertexCols S ν).col i = (S ⟨i.1, Nat.lt_of_lt_of_le i.isLt ν.hlen⟩).col (ν.idx i) := by
  rfl

/-- Membership in the search tree vertex set `V`: `rank [s_{1, j_1} … s_{k, j_k}] = k`. -/
def InSearchTree {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) : Prop :=
  (vertexCols S ν).rank = ν.len

/-- Definitional equation for `InSearchTree`. -/
theorem inSearchTree_def {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) :
    InSearchTree S ν = ((vertexCols S ν).rank = ν.len) := by
  rfl

/-- Unfolding equivalence for `InSearchTree`. -/
@[simp]
lemma inSearchTree_iff {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν : RadoVertex p) :
    InSearchTree S ν ↔ (vertexCols S ν).rank = ν.len := by
  exact Iff.rfl

/-- A partial vertex `ν` lies in `V` iff the columns of `vertexCols S ν` are linearly independent
over `ℝ`. -/
theorem inSearchTree_iff_linearIndependent {n : ℕ} {p : Fin n → Type*}
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (ν : RadoVertex p) :
    InSearchTree S ν ↔ LinearIndependent ℝ (vertexCols S ν).col :=
  rank_eq_cols_iff_linearIndependent (vertexCols S ν)

/-- Directed edge relation `E` of the search tree `G = (V, E)`: `(ν₁, ν₂) ∈ E` iff both vertices
belong to `V` and `ν₂ = (ν₁, j)` is a one-entry extension of `ν₁`. -/
def SearchTreeEdge {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν₁ ν₂ : RadoVertex p) : Prop :=
  InSearchTree S ν₁ ∧ InSearchTree S ν₂ ∧
    ∃ (h : ν₁.len < n) (j : p ⟨ν₁.len, h⟩), ν₂ = ν₁.extend h j

/-- Definitional equation for `SearchTreeEdge`. -/
theorem searchTreeEdge_def {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν₁ ν₂ : RadoVertex p) :
    SearchTreeEdge S ν₁ ν₂ =
      (InSearchTree S ν₁ ∧ InSearchTree S ν₂ ∧
        ∃ (h : ν₁.len < n) (j : p ⟨ν₁.len, h⟩), ν₂ = ν₁.extend h j) := by
  rfl

/-- Unfolding equivalence for `SearchTreeEdge`. -/
@[simp]
lemma searchTreeEdge_iff {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    (ν₁ ν₂ : RadoVertex p) :
    SearchTreeEdge S ν₁ ν₂ ↔
      InSearchTree S ν₁ ∧ InSearchTree S ν₂ ∧
        ∃ (h : ν₁.len < n) (j : p ⟨ν₁.len, h⟩), ν₂ = ν₁.extend h j := by
  exact Iff.rfl

/-- The empty root tuple `()` always belongs to the search tree `V`. -/
theorem root_inSearchTree {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ) :
    InSearchTree S (RadoVertex.root p) := by
  rw [inSearchTree_iff_linearIndependent]
  have : IsEmpty (Fin (RadoVertex.root p).len) := Fin.isEmpty
  exact linearIndependent_empty_type

/-- Every prefix truncation of a vertex `ν ∈ V` also belongs to `V`. -/
theorem inSearchTree_truncate {n : ℕ} {p : Fin n → Type*} (S : ∀ i, Matrix (Fin n) (p i) ℝ)
    {ν : RadoVertex p} (hν : InSearchTree S ν) (k : ℕ) (hk : k ≤ ν.len) :
    InSearchTree S (ν.truncate k hk) := by
  rw [inSearchTree_iff_linearIndependent] at hν ⊢
  have hcomp : (vertexCols S (ν.truncate k hk)).col = (vertexCols S ν).col ∘ Fin.castLE hk := by
    funext i; ext r; rfl
  rw [hcomp]
  exact hν.comp (Fin.castLE hk) (Fin.castLE_injective hk)

/-- Every vertex `ν ∈ V` is connected to the root `()` by the chain of prefix-truncation edges
`(), (j_1), (j_1, j_2), …, ν` in `G = (V, E)`. -/
theorem exists_path_from_root_of_inSearchTree {n : ℕ} {p : Fin n → Type*}
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) {ν : RadoVertex p} (hν : InSearchTree S ν) :
    ∃ path : Fin (ν.len + 1) → RadoVertex p,
      path 0 = RadoVertex.root p ∧
      path ⟨ν.len, Nat.lt_succ_self _⟩ = ν ∧
      ∀ k : Fin ν.len, SearchTreeEdge S (path k.castSucc) (path k.succ) := by
  refine ⟨fun k ↦ ν.truncate k.1 (Nat.lt_succ_iff.mp k.isLt),
    ν.truncate_zero, ν.truncate_self, fun k ↦ ?_⟩
  exact ⟨inSearchTree_truncate S hν k.1 (Nat.le_of_lt k.isLt),
    inSearchTree_truncate S hν (k.1 + 1) k.isLt,
    Nat.lt_of_lt_of_le k.isLt ν.hlen, ν.idx k, ν.truncate_succ_eq_extend k.1 k.isLt⟩

/-- A length-`n` vertex belongs to `V` iff its transversal matrix `V = [s_{1,j_1} …]` is
nonsingular. -/
theorem inSearchTree_full_iff_isUnit {n : ℕ} {p : Fin n → Type*}
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (j : ∀ i, p i) :
    InSearchTree S (RadoVertex.ofFull j) ↔ IsUnit (transversalMatrix S j) := by
  rw [inSearchTree_iff_linearIndependent, isUnit_transversalMatrix_iff_linearIndependent]
  have hcol : (vertexCols S (RadoVertex.ofFull j)).col = fun i ↦ (S i).col (j i) := by
    funext i; exact vertexCols_col S (RadoVertex.ofFull j) i
  rw [hcol]
  exact Iff.rfl

/-- Explicit bijection between length-`n` vertices in `V` and nonsingular column transversals
`V = [s_{1, j_1} … s_{n, j_n}]`. -/
def inSearchTree_full_equiv_isUnit {n : ℕ} {p : Fin n → Type*}
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) :
    {ν : RadoVertex p // ν.len = n ∧ InSearchTree S ν} ≃
      {j : ∀ i, p i // IsUnit (transversalMatrix S j)} where
  toFun ν := ⟨ν.1.toFull ν.2.1, (inSearchTree_full_iff_isUnit S _).mp (by
    rw [RadoVertex.ofFull_toFull]; exact ν.2.2)⟩
  invFun j := ⟨RadoVertex.ofFull j.1, rfl, (inSearchTree_full_iff_isUnit S j.1).mpr j.2⟩
  left_inv ν := Subtype.ext (RadoVertex.ofFull_toFull ν.1 ν.2.1)
  right_inv j := Subtype.ext (RadoVertex.toFull_ofFull j.1)

/-- **Complexity bound (`rem:complexity_alg1`)**: the total number of non-root candidate tuples of
lengths `1, …, n` over `Fin (d i)` equals `∑_{k=1}^n ∏_{i=1}^k d_i`, and the number of one-entry
extension rank tests from vertices of `V` is at most `∑_{k=1}^n ∏_{i=1}^k d_i`. -/
theorem searchTree_extension_count_bound {n : ℕ} (d : Fin n → ℕ)
    (S : ∀ i, Matrix (Fin n) (Fin (d i)) ℝ) :
    Nat.card (Σ k : Fin n, ∀ i : Fin (k.1 + 1), Fin (d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩))
        = ∑ k : Fin n, ∏ i : Fin (k.1 + 1), d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ ∧
    Nat.card (Σ ν : {ν : RadoVertex (fun i ↦ Fin (d i)) // InSearchTree S ν ∧ ν.len < n},
        Fin (d ⟨ν.1.len, ν.2.2⟩))
        ≤ ∑ k : Fin n, ∏ i : Fin (k.1 + 1), d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := by
  have hcard :
      Nat.card
          (Σ k : Fin n, ∀ i : Fin (k.1 + 1), Fin (d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩)) =
        ∑ k : Fin n, ∏ i : Fin (k.1 + 1), d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := by
    rw [Nat.card_eq_fintype_card]; simp [Fintype.card_sigma, Fintype.card_pi]
  refine ⟨hcard, ?_⟩
  rw [← hcard]
  let f : (Σ ν : {ν : RadoVertex (fun i ↦ Fin (d i)) // InSearchTree S ν ∧ ν.len < n},
      Fin (d ⟨ν.1.len, ν.2.2⟩)) →
      Σ k : Fin n, ∀ i : Fin (k.1 + 1), Fin (d ⟨i.1, Nat.lt_of_lt_of_le i.isLt k.isLt⟩) :=
    fun ⟨⟨ν, _, hlt⟩, j⟩ ↦ ⟨⟨ν.len, hlt⟩, (ν.extend hlt j).idx⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨⟨l₁, hl₁, f₁⟩, hT₁, hlt₁⟩, j₁⟩ ⟨⟨⟨l₂, hl₂, f₂⟩, hT₂, hlt₂⟩, j₂⟩ hEq
    have hlen : l₁ = l₂ := congrArg (fun x ↦ x.1.1) hEq
    subst hlen
    let ν₁ : RadoVertex (fun i ↦ Fin (d i)) := ⟨l₁, hl₁, f₁⟩
    let ν₂ : RadoVertex (fun i ↦ Fin (d i)) := ⟨l₁, hl₂, f₂⟩
    have hidx : (ν₁.extend hlt₁ j₁).idx = (ν₂.extend hlt₂ j₂).idx := by
      dsimp only [f] at hEq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    have hf : f₁ = f₂ := by
      funext i
      have h := congr_fun hidx ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
      simpa only [ν₁, ν₂, RadoVertex.extend, i.isLt, ↓reduceDIte] using h
    subst hf
    have hj : j₁ = j₂ := by
      have h := congr_fun hidx ⟨l₁, Nat.lt_succ_self _⟩
      simpa only [ν₁, ν₂, RadoVertex.extend, lt_irrefl, ↓reduceDIte, cast_eq] using h
    subst hj; rfl
  exact Nat.card_le_card_of_injective f hfinj

/-- Depth-first search on the search tree `G = (V, E)` starting from a vertex `ν`, testing the rank
condition `(vertexCols S ν').rank = ν'.len` for each one-entry extension `ν'` (`alg:1`). -/
noncomputable def dfsRadoSearch {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (ν : RadoVertex p) : Option (∀ i, p i) :=
  if h : ν.len = n then
    if (vertexCols S ν).rank = ν.len then some (ν.toFull h) else none
  else
    have hlt : ν.len < n := Nat.lt_of_le_of_ne ν.hlen h
    (Finset.univ : Finset (p ⟨ν.len, hlt⟩)).toList.findSome? fun j ↦
      let ν' := ν.extend hlt j
      if (vertexCols S ν').rank = ν'.len then dfsRadoSearch S ν' else none
termination_by n - ν.len
decreasing_by
  change n - (ν.len + 1) < n - ν.len
  omega

private lemma dfsRadoSearch_sound_aux {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) :
    ∀ (k : ℕ) (ν : RadoVertex p), n - ν.len = k →
      ∀ j : ∀ i, p i, dfsRadoSearch S ν = some j →
        IsUnit (transversalMatrix S j) ∧
          ∀ i : Fin ν.len, j ⟨i.1, Nat.lt_of_lt_of_le i.isLt ν.hlen⟩ = ν.idx i := by
  intro k; induction k with
  | zero =>
    intro ν hk j hj
    have hlen : ν.len = n := by have := ν.hlen; omega
    rw [dfsRadoSearch] at hj
    split_ifs at hj with hT
    have hjeq : ν.toFull hlen = j := Option.some.inj hj
    subst hjeq
    have hT' : InSearchTree S ν := (inSearchTree_iff S ν).mpr hT
    exact ⟨(inSearchTree_full_iff_isUnit S _).mp (by rwa [RadoVertex.ofFull_toFull]), fun _ ↦ rfl⟩
  | succ k ih =>
    intro ν hk j hj
    have hne : ν.len ≠ n := by omega
    have hlt : ν.len < n := Nat.lt_of_le_of_ne ν.hlen hne
    rw [dfsRadoSearch] at hj
    split_ifs at hj with h'
    · exact (hne h').elim
    · rcases List.findSome?_eq_some_iff.mp hj with ⟨_, j₀, _, _, hstep, _⟩
      dsimp only at hstep
      split_ifs at hstep with hT'
      obtain ⟨hUnit, hAgree⟩ := ih (ν.extend hlt j₀) (by change n - (ν.len + 1) = k; omega) j hstep
      refine ⟨hUnit, fun i ↦ ?_⟩
      exact (hAgree ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩).trans
        (RadoVertex.extend_idx_lt ν hlt j₀ ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ i.isLt)

/-- Soundness of `dfsRadoSearch`: any tuple `j` returned by the search yields a nonsingular
transversal matrix `V = [s_{1, j_1} … s_{n, j_n}]`. -/
theorem dfsRadoSearch_sound {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) {ν : RadoVertex p} {j : ∀ i, p i}
    (h : dfsRadoSearch S ν = some j) :
    IsUnit (transversalMatrix S j) :=
  (dfsRadoSearch_sound_aux S (n - ν.len) ν rfl j h).1

private lemma dfsRadoSearch_complete_aux {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) :
    ∀ (k : ℕ) (ν : RadoVertex p), n - ν.len = k → InSearchTree S ν →
      ∀ j : ∀ i, p i, IsUnit (transversalMatrix S j) →
        (∀ i : Fin ν.len, j ⟨i.1, Nat.lt_of_lt_of_le i.isLt ν.hlen⟩ = ν.idx i) →
        (dfsRadoSearch S ν).isSome := by
  intro k; induction k with
  | zero =>
    intro ν hk hT _ _ _
    have hlen : ν.len = n := by have := ν.hlen; omega
    have hTrank : (vertexCols S ν).rank = ν.len := (inSearchTree_iff S ν).mp hT
    rw [dfsRadoSearch]
    split_ifs
    rfl
  | succ k ih =>
    intro ν hk _ j hUnit hAgree
    have hne : ν.len ≠ n := by omega
    have hlt : ν.len < n := Nat.lt_of_le_of_ne ν.hlen hne
    let j₀ : p ⟨ν.len, hlt⟩ := j ⟨ν.len, hlt⟩
    have hAgree' : ∀ i : Fin (ν.len + 1),
        j ⟨i.1, Nat.lt_of_lt_of_le i.isLt hlt⟩ = (ν.extend hlt j₀).idx i := by
      intro i
      by_cases hi : i.1 < ν.len
      · rw [RadoVertex.extend_idx_lt ν hlt j₀ i hi]; exact hAgree ⟨i.1, hi⟩
      · cases i with
        | mk iv hiv =>
          dsimp only at hi
          have hi_eq : iv = ν.len := by omega
          subst hi_eq
          exact (RadoVertex.extend_idx_last ν hlt j₀).symm
    have hν'_eq : ν.extend hlt j₀ = (RadoVertex.ofFull j).truncate (ν.len + 1) hlt :=
      RadoVertex.ext_of_len rfl fun i ↦ (hAgree' i).symm
    have hT' : InSearchTree S (ν.extend hlt j₀) := by
      rw [hν'_eq]
      exact inSearchTree_truncate S ((inSearchTree_full_iff_isUnit S j).mpr hUnit) _ hlt
    have hT'rank : (vertexCols S (ν.extend hlt j₀)).rank = (ν.extend hlt j₀).len :=
      (inSearchTree_iff S _).mp hT'
    have hSome' : (dfsRadoSearch S (ν.extend hlt j₀)).isSome :=
      ih (ν.extend hlt j₀) (by change n - (ν.len + 1) = k; omega) hT' j hUnit hAgree'
    obtain ⟨sol, hsol⟩ := Option.isSome_iff_exists.mp hSome'
    rw [dfsRadoSearch, dite_eq_right_of_eq_false (eq_false hne), Option.isSome_iff_ne_none]
    intro hEqNone
    have hbad := List.findSome?_eq_none_iff.mp hEqNone j₀ (by simp)
    dsimp only at hbad
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hT'rank).elim), hsol] at hbad
    exact Option.some_ne_none _ hbad

/-- Completeness and soundness of root-initiated DFS: `dfsRadoSearch S (root p)` succeeds iff the
search tree `V` contains a length-`n` vertex. -/
theorem dfsRadoSearch_isSome_iff_inSearchTree {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) :
    (dfsRadoSearch S (RadoVertex.root p)).isSome ↔
      ∃ ν : RadoVertex p, ν.len = n ∧ InSearchTree S ν := by
  constructor
  · intro hSome
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hSome
    exact ⟨RadoVertex.ofFull j, rfl,
      (inSearchTree_full_iff_isUnit S j).mpr (dfsRadoSearch_sound S hj)⟩
  · rintro ⟨ν, hlen, hT⟩
    have hUnit : IsUnit (transversalMatrix S (ν.toFull hlen)) :=
      (inSearchTree_full_iff_isUnit S _).mp (by rwa [RadoVertex.ofFull_toFull])
    exact dfsRadoSearch_complete_aux S n (RadoVertex.root p) (by change n - 0 = n; omega)
      (root_inSearchTree S) (ν.toFull hlen) hUnit (fun i ↦ Fin.elim0 i)

/-- **End-to-end correctness of Algorithm `alg:1`**:
1. `dfsRadoSearch S (root p)` returns `some j` iff the data are informative for feedback
   rectification with the prescribed real pole tuples `{λ_i}` (and returns `none` iff not
   informative).
2. Whenever `dfsRadoSearch S (root p) = some j`, `V = [s_{1, j_1} … s_{n, j_n}]` is nonsingular,
   `eq:G_recovery` is feasible over `ℝ`, any real solution `G` gives rectifying feedback
   `F_q = U_q G_q V⁻¹` with `F_q V = U_q G_q`, and if `|λ_{q,i}| < 1` for all `i, q`, then
   `P = (V⁻¹)ᵀ V⁻¹` is a CQLF certifying exponential and asymptotic stability of every consistent
   closed-loop switched system. -/
theorem algorithm1_correctness {Q : Type*} [Finite Q] {n m : ℕ} {T r : Q → ℕ}
    {X : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {U : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    {lam : Fin n → Q → ℝ}
    {p : Fin n → Type*} [∀ i, Fintype (p i)]
    {S : ∀ i, Matrix (Fin n) (p i) ℝ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (hS : ∀ i, LinearMap.range (S i).mulVecLin =
      LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin) :
    ((dfsRadoSearch S (RadoVertex.root p)).isSome ↔
      IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ))) ∧
    (dfsRadoSearch S (RadoVertex.root p) = none ↔
      ¬ IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ))) ∧
    (∀ j : ∀ i, p i, dfsRadoSearch S (RadoVertex.root p) = some j →
      let V : Matrix (Fin n) (Fin n) ℝ := transversalMatrix S j
      IsUnit V ∧
      (∀ q, ∃ Gq : Matrix (Fin (T q)) (Fin n) ℝ,
        X q * Gq = V ∧ XPlus q * Gq = V * Matrix.diagonal (fun i ↦ lam i q)) ∧
      (∀ G : ∀ q, Matrix (Fin (T q)) (Fin n) ℝ,
        (∀ q, X q * G q = V) →
        (∀ q, XPlus q * G q = V * Matrix.diagonal (fun i ↦ lam i q)) →
        let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ U q * G q * V⁻¹
        let P : Matrix (Fin n) (Fin n) ℝ := (V⁻¹)ᵀ * V⁻¹
        (∀ q, F q * V = U q * G q) ∧
        (∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
            (A + B * F q) * V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
            A + B * F q = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹) ∧
        ((∀ i q, |lam i q| < 1) →
          ∀ (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ),
            (∀ q, (A q, B q) ∈ consistentSet (X q) (U q) (XPlus q)) →
              IsCQLF (fun q ↦ A q + B q * F q) P ∧
              IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
              IsAsymptoticallyStable (fun q ↦ A q + B q * F q)))) := by
  have hSomeIff :
      (dfsRadoSearch S (RadoVertex.root p)).isSome ↔
        IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) := by
    rw [dfsRadoSearch_isSome_iff_inSearchTree, rado_rectification_iff_transversal hCons hL hS]
    exact ⟨fun ⟨ν, hlen, hT⟩ ↦ ⟨ν.toFull hlen,
        (inSearchTree_full_iff_isUnit S _).mp (by rwa [RadoVertex.ofFull_toFull])⟩,
      fun ⟨j, hUnit⟩ ↦ ⟨RadoVertex.ofFull j, rfl, (inSearchTree_full_iff_isUnit S j).mpr hUnit⟩⟩
  refine ⟨hSomeIff, ?_, fun j hj ↦ ?_⟩
  · rw [← hSomeIff]; cases dfsRadoSearch S (RadoVertex.root p) <;> simp
  · have hV : IsUnit (transversalMatrix S j) := dfsRadoSearch_sound S hj
    have hrec := rado_rectification_feedback_recovery (U := U) hL hS hV
    exact ⟨hV, hrec.1, hrec.2⟩

end SearchTreeAndAlg1

/-! ### Section 4: Complex-conjugate real block representation (`rem:complex`) -/

section ComplexConjugateBlock

/-- Real `2 × 2` block `Θ_{q,i} = [[a, b], [-b, a]]` representing a complex-conjugate eigenvalue
pair `a ± i b` (`rem:complex`). -/
def complexPairBlock (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; -b, a]

/-- Definitional equation for `complexPairBlock`. -/
theorem complexPairBlock_def (a b : ℝ) : complexPairBlock a b = !![a, b; -b, a] := by
  rfl

/-- `(0, 0)` entry of `complexPairBlock`. -/
@[simp] lemma complexPairBlock_apply_00 (a b : ℝ) : complexPairBlock a b 0 0 = a := by rfl

/-- `(0, 1)` entry of `complexPairBlock`. -/
@[simp] lemma complexPairBlock_apply_01 (a b : ℝ) : complexPairBlock a b 0 1 = b := by rfl

/-- `(1, 0)` entry of `complexPairBlock`. -/
@[simp] lemma complexPairBlock_apply_10 (a b : ℝ) : complexPairBlock a b 1 0 = -b := by rfl

/-- `(1, 1)` entry of `complexPairBlock`. -/
@[simp] lemma complexPairBlock_apply_11 (a b : ℝ) : complexPairBlock a b 1 1 = a := by rfl

/-- Real `n × 2` matrix `[v^R  v^I]` storing the real and imaginary parts of a complex vector. -/
def realImagPairCols {n : ℕ} (vR vI : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if c = 0 then vR r else vI r

/-- Definitional equation for `realImagPairCols`. -/
theorem realImagPairCols_def {n : ℕ} (vR vI : Fin n → ℝ) :
    realImagPairCols vR vI = Matrix.of fun r c ↦ if c = 0 then vR r else vI r := by
  rfl

/-- Column-`0` entry of `realImagPairCols`. -/
@[simp] lemma realImagPairCols_apply_zero {n : ℕ} (vR vI : Fin n → ℝ) (r : Fin n) :
    realImagPairCols vR vI r 0 = vR r := by rfl

/-- Column-`1` entry of `realImagPairCols`. -/
@[simp] lemma realImagPairCols_apply_one {n : ℕ} (vR vI : Fin n → ℝ) (r : Fin n) :
    realImagPairCols vR vI r 1 = vI r := by rfl

/-- Column `0` of `realImagPairCols vR vI` is `vR`. -/
@[simp] lemma realImagPairCols_col_zero {n : ℕ} (vR vI : Fin n → ℝ) :
    (realImagPairCols vR vI).col 0 = vR := by rfl

/-- Column `1` of `realImagPairCols vR vI` is `vI`. -/
@[simp] lemma realImagPairCols_col_one {n : ℕ} (vR vI : Fin n → ℝ) :
    (realImagPairCols vR vI).col 1 = vI := by rfl

/-- Real block eigenpair equivalence (`rem:complex`): for a real matrix `M`,
`M [v^R v^I] = [v^R v^I] Θ` with `Θ = [[a, b], [-b, a]]` iff
`M (v^R + i v^I) = (a + i b)(v^R + i v^I)` and `M (v^R - i v^I) = (a - i b)(v^R - i v^I)`. -/
theorem realBlock_eig_iff_complex_eig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (vR vI : Fin n → ℝ) (a b : ℝ) :
    M * realImagPairCols vR vI = realImagPairCols vR vI * complexPairBlock a b ↔
      (M.map Complex.ofReal *ᵥ (fun k ↦ (vR k : ℂ) + Complex.I * (vI k : ℂ)) =
          ((a : ℂ) + Complex.I * (b : ℂ)) • (fun k ↦ (vR k : ℂ) + Complex.I * (vI k : ℂ))) ∧
      (M.map Complex.ofReal *ᵥ (fun k ↦ (vR k : ℂ) - Complex.I * (vI k : ℂ)) =
          ((a : ℂ) - Complex.I * (b : ℂ)) • (fun k ↦ (vR k : ℂ) - Complex.I * (vI k : ℂ))) := by
  have hreal_iff :
      M * realImagPairCols vR vI = realImagPairCols vR vI * complexPairBlock a b ↔
        (∀ r, (M *ᵥ vR) r = a * vR r - b * vI r) ∧
          (∀ r, (M *ᵥ vI) r = b * vR r + a * vI r) := by
    constructor
    · intro h; constructor <;> intro r
      · have h0 := congr_fun (congr_fun h r) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, realImagPairCols_apply_zero,
          realImagPairCols_apply_one, complexPairBlock_apply_00, complexPairBlock_apply_10,
          Matrix.mulVec, dotProduct] at h0 ⊢; linarith
      · have h1 := congr_fun (congr_fun h r) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, realImagPairCols_apply_zero,
          realImagPairCols_apply_one, complexPairBlock_apply_01, complexPairBlock_apply_11,
          Matrix.mulVec, dotProduct] at h1 ⊢; linarith
    · rintro ⟨hR, hI⟩; ext r c; fin_cases c
      · change (M * realImagPairCols vR vI) r 0 =
        (realImagPairCols vR vI * complexPairBlock a b) r 0
        have h0 := hR r
        simp only [Matrix.mul_apply, Fin.sum_univ_two, realImagPairCols_apply_zero,
          realImagPairCols_apply_one, complexPairBlock_apply_00, complexPairBlock_apply_10,
          Matrix.mulVec, dotProduct] at h0 ⊢; linarith
      · change (M * realImagPairCols vR vI) r 1 =
        (realImagPairCols vR vI * complexPairBlock a b) r 1
        have h1 := hI r
        simp only [Matrix.mul_apply, Fin.sum_univ_two, realImagPairCols_apply_zero,
          realImagPairCols_apply_one, complexPairBlock_apply_01, complexPairBlock_apply_11,
          Matrix.mulVec, dotProduct] at h1 ⊢; linarith
  rw [hreal_iff]
  have hre_plus : Complex.re ∘ (fun k ↦ (vR k : ℂ) + Complex.I * (vI k : ℂ)) = vR := by ext k; simp
  have him_plus : Complex.im ∘ (fun k ↦ (vR k : ℂ) + Complex.I * (vI k : ℂ)) = vI := by ext k; simp
  have hre_minus : Complex.re ∘ (fun k ↦ (vR k : ℂ) - Complex.I * (vI k : ℂ)) = vR := by
    ext k; simp
  have him_minus : Complex.im ∘ (fun k ↦ (vR k : ℂ) - Complex.I * (vI k : ℂ)) = -vI := by
    ext k; simp
  constructor
  · rintro ⟨hR, hI⟩; constructor
    · ext r; apply Complex.ext
      · rw [mulVec_map_ofReal_re, hre_plus, hR r]; simp [sub_eq_add_neg]
      · rw [mulVec_map_ofReal_im, him_plus, hI r]; simp; ring
    · ext r; apply Complex.ext
      · rw [mulVec_map_ofReal_re, hre_minus, hR r]; simp [sub_eq_add_neg]
      · rw [mulVec_map_ofReal_im, him_minus, Matrix.mulVec_neg, Pi.neg_apply, hI r]; simp
  · rintro ⟨hPlus, _⟩; constructor <;> intro r
    · have hre := congr_arg Complex.re (congr_fun hPlus r)
      rw [mulVec_map_ofReal_re, hre_plus] at hre
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hre
      linarith
    · have him := congr_arg Complex.im (congr_fun hPlus r)
      rw [mulVec_map_ofReal_im, him_plus] at him
      simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_re] at him
      linarith

/-- Closed-loop real block form (`rem:complex`): `(A + B F) [v^R v^I] = [v^R v^I] Θ` iff
`v^R ± i v^I` are eigenvectors of `A + B F` with eigenvalues `a ± i b`. -/
theorem realBlock_closedLoop_iff_complex_eig {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) (vR vI : Fin n → ℝ) (a b : ℝ) :
    (A + B * F) * realImagPairCols vR vI = realImagPairCols vR vI * complexPairBlock a b ↔
      (((A + B * F).map Complex.ofReal) *ᵥ (fun k ↦ (vR k : ℂ) + Complex.I * (vI k : ℂ)) =
          ((a : ℂ) + Complex.I * (b : ℂ)) • (fun k ↦ (vR k : ℂ) + Complex.I * (vI k : ℂ))) ∧
      (((A + B * F).map Complex.ofReal) *ᵥ (fun k ↦ (vR k : ℂ) - Complex.I * (vI k : ℂ)) =
          ((a : ℂ) - Complex.I * (b : ℂ)) • (fun k ↦ (vR k : ℂ) - Complex.I * (vI k : ℂ))) :=
  realBlock_eig_iff_complex_eig (A + B * F) vR vI a b

end ComplexConjugateBlock

/-! ### Section 5: Empty-column early-exit check and concrete `Fin 2` non-vacuity witness -/

section Witnesses

/-- Early-exit failure of Algorithm `alg:1` (lines 852–854): if some eigenspace basis `S_i` has
zero columns (`IsEmpty (p i)`), then `dfsRadoSearch` returns `none`. -/
theorem dfsRadoSearch_eq_none_of_isEmpty {n : ℕ} {p : Fin n → Type*} [∀ i, Fintype (p i)]
    (S : ∀ i, Matrix (Fin n) (p i) ℝ) (i : Fin n) [IsEmpty (p i)] :
    dfsRadoSearch S (RadoVertex.root p) = none := by
  cases h : dfsRadoSearch S (RadoVertex.root p) with
  | none => rfl
  | some j => exact IsEmpty.elim inferInstance (j i)

/-- Non-degenerate 2-mode, 2-state witness jointly inhabiting the hypotheses of
`rado_rectification_tfae`, `rado_rectification_feedback_recovery`, and `algorithm1_correctness`
with nontrivial left annihilators (`0 < r q`) and distinct Schur-stable real pole tuples
`|λ_{q,i}| < 1`. -/
theorem rado_verification_fin2_witness :
    ∃ (r : Fin 2 → ℕ)
      (X XPlus : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (U : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ)
      (L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin 2) ℝ)
      (lam : Fin 2 → Fin 2 → ℝ) (S : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ),
      (∀ q, 0 < r q) ∧
      (∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty) ∧
      (∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q)) ∧
      (∀ i, LinearMap.range (S i).mulVecLin =
        LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin) ∧
      (∀ i q, |lam i q| < 1) ∧
      (dfsRadoSearch S (RadoVertex.root (fun _ : Fin 2 ↦ Fin 1))).isSome ∧
      IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) := by
  let r : Fin 2 → ℕ := fun _ ↦ 2
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 4; 0, 1]
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1 / 4; 0, 1]
  have hVW : V * W = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hWV : W * V = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  let lam : Fin 2 → Fin 2 → ℝ := fun i q ↦
    if i = 0 then (if q = 0 then 1 / 2 else -1 / 2) else (if q = 0 then 1 / 3 else -1 / 3)
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ V * Matrix.diagonal (fun i ↦ lam i q) * W
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ V
  let U : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ 0
  let XPlus : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦ V * Matrix.diagonal (fun i ↦ lam i q)
  let L₀ : ∀ q, Matrix (Fin (r q)) (Fin 2) ℝ := fun q ↦ -K q
  let L₁ : ∀ q, Matrix (Fin (r q)) (Fin 2) ℝ := fun _ ↦ 1
  let S : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦ if i = 0 then !![1; 0] else !![1 / 4; 1]
  have hKV : ∀ q, K q * V = XPlus q := fun q ↦ by
    simp only [K, XPlus, Matrix.mul_assoc, hWV, Matrix.mul_one]
  have hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty := fun q ↦
    ⟨(K q, 0), by rw [mem_consistentSet_iff]; simp [X, U, hKV q]⟩
  have hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q) := fun q ↦ by
    rw [isLeftAnnihilator_def]
    refine ⟨?_, ?_, ?_⟩
    · have htop : LinearMap.range (Matrix.fromCols (L₀ q) (L₁ q)).mulVecLin = ⊤ := by
        rw [eq_top_iff]
        intro y _
        refine ⟨Sum.elim 0 y, ?_⟩
        ext a
        fin_cases a <;> simp [L₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      change Module.finrank ℝ (LinearMap.range (Matrix.fromCols (L₀ q) (L₁ q)).mulVecLin) = 2
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    · ext a b
      have hmul : Matrix.fromCols (L₀ q) (L₁ q) * Matrix.fromRows (X q) (XPlus q) =
          L₀ q * X q + L₁ q * XPlus q := Matrix.fromCols_mul_fromRows _ _ _ _
      rw [hmul]
      simp [L₀, L₁, X, hKV q]
    · ext v
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range]
      have hker_iff : Matrix.fromCols (L₀ q) (L₁ q) *ᵥ v = 0 ↔
          v ∘ Sum.inr = K q *ᵥ (v ∘ Sum.inl) := by
        have hfc : Matrix.fromCols (L₀ q) (L₁ q) *ᵥ v =
            L₀ q *ᵥ (v ∘ Sum.inl) + L₁ q *ᵥ (v ∘ Sum.inr) := by
          ext a; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hfc]
        simp only [L₀, L₁, Matrix.neg_mulVec, Matrix.one_mulVec]
        constructor
        · intro h; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h)
        · intro h; rw [h, neg_add_cancel]
      rw [hker_iff]
      constructor
      · intro hv
        refine ⟨W *ᵥ (v ∘ Sum.inl), ?_⟩
        ext idx
        rcases idx with a | a
        · have h1 : V *ᵥ (W *ᵥ (v ∘ Sum.inl)) = v ∘ Sum.inl := by
            rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
          simpa [X, Matrix.mulVec, dotProduct] using congr_fun h1 a
        · have h2 : XPlus q *ᵥ (W *ᵥ (v ∘ Sum.inl)) = v ∘ Sum.inr := by
            rw [← hKV q, Matrix.mulVec_mulVec, Matrix.mul_assoc, hVW, Matrix.mul_one, hv]
          simpa [Matrix.mulVec, dotProduct] using congr_fun h2 a
      · rintro ⟨g, hg⟩
        have h1 : V *ᵥ g = v ∘ Sum.inl := by
          ext a; simpa [X, Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inl a)
        have h2 : XPlus q *ᵥ g = v ∘ Sum.inr := by
          ext a; simpa [Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inr a)
        rw [← h2, ← hKV q, ← Matrix.mulVec_mulVec, h1]
  have hS : ∀ i, LinearMap.range (S i).mulVecLin =
      LinearMap.ker (reducedDataPencilReal L₀ L₁ (lam i)).mulVecLin := by
    intro i; ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hK0 : K 0 = !![1 / 2, -1 / 24; 0, 1 / 3] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [K, V, W, lam, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]; norm_num
    have hK1 : K 1 = !![-1 / 2, 1 / 24; 0, -1 / 3] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [K, V, W, lam, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two]; norm_num
    fin_cases i
    · constructor
      · rintro ⟨c, rfl⟩
        ext ⟨q, a⟩
        fin_cases q <;> fin_cases a <;>
          simp [reducedDataPencilReal_apply, S, L₀, L₁, hK0, hK1, lam, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
      · intro hw
        have hw1 := congr_fun hw ⟨0, 1⟩
        simp only [reducedDataPencilReal_apply, L₀, L₁, hK0, lam, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hw1
        have hw1_zero : w 1 = 0 := by norm_num at hw1; linarith
        refine ⟨fun _ ↦ w 0, ?_⟩
        ext a; fin_cases a
        · simp [S, Matrix.mulVec, dotProduct]
        · simp [S, Matrix.mulVec, dotProduct, hw1_zero]
    · constructor
      · rintro ⟨c, rfl⟩
        ext ⟨q, a⟩
        fin_cases q <;> fin_cases a <;>
          simp [reducedDataPencilReal_apply, S, L₀, L₁, hK0, hK1, lam, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two] <;> ring
      · intro hw
        have hw0 := congr_fun hw ⟨0, 0⟩
        simp only [reducedDataPencilReal_apply, L₀, L₁, hK0, lam, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hw0
        have hw0_eq : w 0 = 1 / 4 * w 1 := by norm_num at hw0; linarith
        refine ⟨fun _ ↦ w 1, ?_⟩
        ext a; fin_cases a
        · simp [S, Matrix.mulVec, dotProduct, hw0_eq]
        · simp [S, Matrix.mulVec, dotProduct]
  have hEig : ∀ i q, |lam i q| < 1 := fun i q ↦ by
    fin_cases i <;> fin_cases q <;> norm_num [lam]
  have hUnit : IsUnit (transversalMatrix S (fun _ ↦ 0)) := by
    have hV_eq : transversalMatrix S (fun _ ↦ 0) = V := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [S, V, transversalMatrix_apply]
    rw [hV_eq]
    exact isUnit_iff_exists.mpr ⟨W, hVW, hWV⟩
  have hInf : IsInformativeForRectification X U XPlus (fun i q ↦ (lam i q : ℂ)) :=
    (rado_rectification_iff_transversal hCons hL hS).mpr ⟨fun _ ↦ 0, hUnit⟩
  exact ⟨r, X, XPlus, U, L₀, L₁, lam, S, fun _ ↦ Nat.zero_lt_two, hCons, hL, hS, hEig,
    (algorithm1_correctness hCons hL hS).1.mpr hInf, hInf⟩

end Witnesses

end Papers.arxiv_2607_19578
