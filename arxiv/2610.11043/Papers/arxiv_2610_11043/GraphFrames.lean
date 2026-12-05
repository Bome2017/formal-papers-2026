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

public import Papers.arxiv_2610_11043.HigherVanishingMoments
public import Papers.arxiv_2610_11043.LinearConnectedDecomp
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Balanced Frames and Graph Frames

Formalization of Subsection 4.1 (`main.tex` lines 1562–1914) of `arXiv:2610.11043`, covering
balanced frames, graph frames whose Gram matrix `(Matrix.gram 𝕜 F)ᵀ` equals the Laplacian matrix
of a simple graph, the associated graph `associatedGraph 𝕜 F`, the non-graph balanced frame in
Example 4.7, connectivity of the associated graph for linearly connected graph frames (Lemma 4.8),
the characterization of `{-1, 0}`-inner-product balanced frames (Proposition 4.9),
the componentwise redundancy characterization of frame equivalence to a graph frame (Theorem 4.11),
and its concrete application in Example 4.11.

## Main declarations

* `IsBalancedFrame`, `isBalancedFrame_def`, `isBalancedFrame_iff`,
  `IsBalancedFrame.isFrame`, `IsBalancedFrame.sum_eq_zero`,
  `isBalancedFrame_iff_hasKVanishingMoments_one`: balanced frames and equivalence with
  `1`-vanishing moment.
* `IsGraphFrame`, `isGraphFrame_def`, `isGraphFrame_iff`, `IsGraphFrame.isFrame`,
  `gram_transpose_eq_lapMatrix_iff`, `isGraphFrame_iff_gram_eq`, `IsGraphFrame.isBalancedFrame`:
  graph frames and Laplacian symmetry.
* `associatedGraph`, `associatedGraph_def`, `associatedGraph_adj`,
  `associatedGraph_adj_iff_inner_left_ne_zero`, `IsGraphFrame.eq_associatedGraph`,
  `IsGraphFrame.gram_transpose_eq_lapMatrix_associatedGraph`: associated simple graph `Γ(F)`.
* `example47Frame`, `example47Frame_def`, `isBalancedFrame_example47Frame`,
  `not_isGraphFrame_example47Frame`: Example 4.7.
* `IsGraphFrame.preconnected_associatedGraph`, `IsGraphFrame.connected_associatedGraph`:
  Lemma 4.8.
* `isGraphFrame_of_isBalancedFrame_of_inner_mem`,
  `card_eq_finrank_add_one_of_isBalancedFrame_of_inner_mem`: Proposition 4.9.
* `exists_sameSpace_equivalent_graphFrame_iff`, `exists_equivalent_graphFrame_iff`:
  Theorem 4.11, both in the ambient space `E` and over existential
  finite-dimensional Hilbert spaces `K`.
* `exists_equivalent_graphFrame_twoCompBalancedFrame`: Example 4.11.

## Source correspondence

Corresponds to `main.tex` Subsection 4.1 (lines 1562–1914):
* Lines 1572–1595: `IsBalancedFrame`, `IsGraphFrame`, `associatedGraph`,
  `IsGraphFrame.gram_transpose_eq_lapMatrix_associatedGraph`.
* Lines 1599–1626 (Example 4.7): `example47Frame`, `isBalancedFrame_example47Frame`,
  `not_isGraphFrame_example47Frame`.
* Lines 1653–1668 (Lemma 4.8): `IsGraphFrame.preconnected_associatedGraph`,
  `IsGraphFrame.connected_associatedGraph`.
* Lines 1670–1747 (Proposition 4.9): `isGraphFrame_of_isBalancedFrame_of_inner_mem`,
  `card_eq_finrank_add_one_of_isBalancedFrame_of_inner_mem`.
* Lines 1773–1857 (Theorem 4.11):
  `exists_sameSpace_equivalent_graphFrame_iff`, `exists_equivalent_graphFrame_iff`.
* Lines 1866–1913 (Example 4.11): `exists_equivalent_graphFrame_twoCompBalancedFrame`.

## Formalization Notes

* In `main.tex` line 1670 (Proposition 4.9), the conclusion $N = n + 1$ requires the frame index
  set to be nonempty (`[Nonempty ι]`, i.e., $N \ge 1$), since the empty family `Fin 0 → {0}` in
  the zero-dimensional space vacuously satisfies all hypotheses with $N = 0 \neq 0 + 1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_11043

open Module (finrank)
open FiniteFrame Matrix SimpleGraph
open scoped InnerProductSpace InnerProduct Matrix DirectSum

/-! ### Balanced Frames, Graph Frames, and Associated Graphs -/

section BalancedAndGraphFrames

variable (𝕜 : Type*) [RCLike 𝕜]

/-- A finite family `F : ι → E` is a **balanced frame** over `𝕜` if it is a frame and its vectors
sum to zero: `∑ i, F i = 0`. -/
def IsBalancedFrame {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
    (F : ι → E) : Prop :=
  IsFrame 𝕜 F ∧ ∑ i : ι, F i = 0

/-- Definitional equation for `IsBalancedFrame`. -/
theorem isBalancedFrame_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] (F : ι → E) :
    IsBalancedFrame 𝕜 F = (IsFrame 𝕜 F ∧ ∑ i : ι, F i = 0) := by
  unfold IsBalancedFrame
  rfl

/-- Characterization of `IsBalancedFrame`. -/
@[simp, grind =]
theorem isBalancedFrame_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] {F : ι → E} :
    IsBalancedFrame 𝕜 F ↔ IsFrame 𝕜 F ∧ ∑ i : ι, F i = 0 := by
  rw [isBalancedFrame_def]

/-- Every balanced frame is a finite frame. -/
theorem IsBalancedFrame.isFrame {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] {F : ι → E} (h : IsBalancedFrame 𝕜 F) : IsFrame 𝕜 F :=
  h.1

/-- The vectors of a balanced frame sum to zero. -/
theorem IsBalancedFrame.sum_eq_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] {F : ι → E} (h : IsBalancedFrame 𝕜 F) : ∑ i : ι, F i = 0 :=
  h.2

/-- A `Fin N`-indexed family is a balanced frame iff it is a frame with `1`-vanishing moment. -/
theorem isBalancedFrame_iff_hasKVanishingMoments_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {N : ℕ} (F : Fin N → E) :
    IsBalancedFrame 𝕜 F ↔ IsFrame 𝕜 F ∧ HasKVanishingMoments 𝕜 1 F := by
  rw [isBalancedFrame_iff, hasKVanishingMoments_one_iff]

/-- A finite family `F : ι → E` is a **graph frame** over `𝕜` if it is a frame whose Gram matrix
`(Matrix.gram 𝕜 F)ᵀ` (with `(i, j)` entry `⟪F j, F i⟫_𝕜`) coincides with the Laplacian matrix
`Γ.lapMatrix 𝕜` of some simple graph `Γ : SimpleGraph ι`. -/
def IsGraphFrame {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] (F : ι → E) : Prop :=
  IsFrame 𝕜 F ∧ ∃ (Γ : SimpleGraph ι) (_ : DecidableRel Γ.Adj),
    (Matrix.gram 𝕜 F)ᵀ = Γ.lapMatrix 𝕜

/-- Definitional equation for `IsGraphFrame`. -/
theorem isGraphFrame_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] (F : ι → E) :
    IsGraphFrame 𝕜 F =
      (IsFrame 𝕜 F ∧ ∃ (Γ : SimpleGraph ι) (_ : DecidableRel Γ.Adj),
        (Matrix.gram 𝕜 F)ᵀ = Γ.lapMatrix 𝕜) := by
  unfold IsGraphFrame
  rfl

/-- Characterization of `IsGraphFrame`. -/
@[simp, grind =]
theorem isGraphFrame_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] {F : ι → E} :
    IsGraphFrame 𝕜 F ↔
      IsFrame 𝕜 F ∧ ∃ (Γ : SimpleGraph ι) (_ : DecidableRel Γ.Adj),
        (Matrix.gram 𝕜 F)ᵀ = Γ.lapMatrix 𝕜 := by
  rw [isGraphFrame_def]

/-- Every graph frame is a finite frame. -/
theorem IsGraphFrame.isFrame {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] {F : ι → E} (h : IsGraphFrame 𝕜 F) : IsFrame 𝕜 F :=
  h.1

/-- Symmetry of the graph Laplacian equates `(Matrix.gram 𝕜 F)ᵀ = Γ.lapMatrix 𝕜` with
`Matrix.gram 𝕜 F = Γ.lapMatrix 𝕜`. -/
theorem gram_transpose_eq_lapMatrix_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] {Γ : SimpleGraph ι}
    [DecidableRel Γ.Adj] (F : ι → E) :
    (Matrix.gram 𝕜 F)ᵀ = Γ.lapMatrix 𝕜 ↔ Matrix.gram 𝕜 F = Γ.lapMatrix 𝕜 := by
  have hsym : (Γ.lapMatrix 𝕜)ᵀ = Γ.lapMatrix 𝕜 := Γ.isSymm_lapMatrix 𝕜
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hsym]⟩
  calc Matrix.gram 𝕜 F = ((Matrix.gram 𝕜 F)ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
    _ = (Γ.lapMatrix 𝕜)ᵀ := by rw [h]
    _ = Γ.lapMatrix 𝕜 := hsym

/-- Untransposed Gram matrix characterization of `IsGraphFrame`. -/
theorem isGraphFrame_iff_gram_eq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] {F : ι → E} :
    IsGraphFrame 𝕜 F ↔
      IsFrame 𝕜 F ∧ ∃ (Γ : SimpleGraph ι) (_ : DecidableRel Γ.Adj),
        Matrix.gram 𝕜 F = Γ.lapMatrix 𝕜 := by
  simp only [isGraphFrame_iff, gram_transpose_eq_lapMatrix_iff]

/-- The associated simple graph `Γ(F)` of a family `F : ι → E`, where distinct indices `i ≠ j`
are adjacent iff `⟪F j, F i⟫_𝕜 ≠ 0`. -/
def associatedGraph {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F : ι → E) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ⟪F j, F i⟫_𝕜 ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h0 ↦ h.2 (by rw [← inner_conj_symm, h0, map_zero])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equation for `associatedGraph`. -/
theorem associatedGraph_def {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F : ι → E) :
    associatedGraph 𝕜 F =
      { Adj := fun i j ↦ i ≠ j ∧ ⟪F j, F i⟫_𝕜 ≠ 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h0 ↦ h.2 (by rw [← inner_conj_symm, h0, map_zero])⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  unfold associatedGraph
  rfl

/-- Adjacency characterization for `associatedGraph`. -/
@[simp, grind =]
theorem associatedGraph_adj {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {F : ι → E} {i j : ι} :
    (associatedGraph 𝕜 F).Adj i j ↔ i ≠ j ∧ ⟪F j, F i⟫_𝕜 ≠ 0 := by
  rw [associatedGraph_def]

end BalancedAndGraphFrames

section AssociatedGraphProperties

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Symmetric inner-product characterization of adjacency in `associatedGraph 𝕜 F`. -/
theorem associatedGraph_adj_iff_inner_left_ne_zero {F : ι → E} {i j : ι} :
    (associatedGraph 𝕜 F).Adj i j ↔ i ≠ j ∧ ⟪F i, F j⟫_𝕜 ≠ 0 := by
  rw [associatedGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  rw [← inner_conj_symm, ne_eq, map_eq_zero]

private lemma lapMatrix_apply_diag [Fintype ι] [DecidableEq ι] (Γ : SimpleGraph ι)
    [DecidableRel Γ.Adj] (i : ι) :
    (Γ.lapMatrix 𝕜) i i = (Γ.degree i : 𝕜) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

private lemma lapMatrix_apply_of_ne [Fintype ι] [DecidableEq ι] (Γ : SimpleGraph ι)
    [DecidableRel Γ.Adj] {i j : ι} (hij : i ≠ j) :
    (Γ.lapMatrix 𝕜) i j = if Γ.Adj i j then (-1 : 𝕜) else 0 := by
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply_ne _ hij, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private lemma gram_eq_lapMatrix_iff [Fintype ι] [DecidableEq ι] (F : ι → E) (Γ : SimpleGraph ι)
    [DecidableRel Γ.Adj] :
    Matrix.gram 𝕜 F = Γ.lapMatrix 𝕜 ↔
      (∀ i : ι, ⟪F i, F i⟫_𝕜 = (Γ.degree i : 𝕜)) ∧
        (∀ i j : ι, i ≠ j → ⟪F i, F j⟫_𝕜 = if Γ.Adj i j then (-1 : 𝕜) else 0) := by
  rw [← Matrix.ext_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨hdiag, hoff⟩ i j ↦ ?_⟩
  · simpa [Matrix.gram_apply, lapMatrix_apply_diag] using h i i
  · simpa [Matrix.gram_apply, lapMatrix_apply_of_ne Γ hij] using h i j
  · by_cases hij : i = j
    · subst hij
      simpa [Matrix.gram_apply, lapMatrix_apply_diag] using hdiag i
    · simpa [Matrix.gram_apply, lapMatrix_apply_of_ne Γ hij] using hoff i j hij

/-- Any graph whose Laplacian equals `(Matrix.gram 𝕜 F)ᵀ` coincides with `associatedGraph 𝕜 F`. -/
theorem IsGraphFrame.eq_associatedGraph [Fintype ι] [DecidableEq ι] {F : ι → E}
    {Γ : SimpleGraph ι} [DecidableRel Γ.Adj]
    (hgram : (Matrix.gram 𝕜 F)ᵀ = Γ.lapMatrix 𝕜) :
    Γ = associatedGraph 𝕜 F := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : j ≠ i := Ne.symm hij
    have entry := congrFun (congrFun hgram i) j
    simp only [Matrix.transpose_apply, Matrix.gram_apply, lapMatrix_apply_of_ne Γ hij] at entry
    rw [associatedGraph_adj]
    refine ⟨fun hadj ↦ ⟨hij, ?_⟩, fun ⟨_, hne⟩ ↦ ?_⟩
    · rw [entry, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
      exact neg_ne_zero.mpr one_ne_zero
    · by_contra hnot
      rw [entry, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hne
      exact hne rfl

/-- For any graph frame `F`, `(Matrix.gram 𝕜 F)ᵀ` equals `(associatedGraph 𝕜 F).lapMatrix 𝕜`. -/
theorem IsGraphFrame.gram_transpose_eq_lapMatrix_associatedGraph [Fintype ι] [DecidableEq ι]
    {F : ι → E} (hF : IsGraphFrame 𝕜 F) [DecidableRel (associatedGraph 𝕜 F).Adj] :
    (Matrix.gram 𝕜 F)ᵀ = (associatedGraph 𝕜 F).lapMatrix 𝕜 := by
  obtain ⟨Γ, _, hgram⟩ := hF.2
  have hΓ : Γ = associatedGraph 𝕜 F := IsGraphFrame.eq_associatedGraph hgram
  subst hΓ
  convert hgram

/-- Every graph frame is automatically balanced (`∑ i, F i = 0`). -/
theorem IsGraphFrame.isBalancedFrame [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hF : IsGraphFrame 𝕜 F) : IsBalancedFrame 𝕜 F := by
  classical
  refine ⟨hF.isFrame, ?_⟩
  have hgram : Matrix.gram 𝕜 F = (associatedGraph 𝕜 F).lapMatrix 𝕜 :=
    (gram_transpose_eq_lapMatrix_iff 𝕜 F).mp hF.gram_transpose_eq_lapMatrix_associatedGraph
  have hnorm : ⟪∑ i : ι, F i, ∑ j : ι, F j⟫_𝕜 = 0 := by
    simp_rw [sum_inner, inner_sum]
    have hentry : ∀ i j : ι, ⟪F i, F j⟫_𝕜 = ((associatedGraph 𝕜 F).lapMatrix 𝕜) i j := fun i j ↦
      congrFun (congrFun hgram i) j
    simp_rw [hentry]
    have hrow : ∀ i : ι, ∑ j : ι, ((associatedGraph 𝕜 F).lapMatrix 𝕜) i j = 0 := fun i ↦ by
      have h1 := congrFun ((associatedGraph 𝕜 F).lapMatrix_mulVec_one_eq_zero 𝕜) i
      simpa [Matrix.mulVec, dotProduct] using h1
    simp [hrow]
  exact inner_self_eq_zero.mp hnorm

end AssociatedGraphProperties

/-! ### Example 4.7 -/

section Example47

/-- The 4-vector balanced frame `{(1,0), (0,1), (-1,1), (0,-2)}` in `EuclideanSpace ℝ (Fin 2)`
from Example 4.7, whose Gram matrix has positive off-diagonal entry `1` and hence is not a graph
frame. -/
def example47Frame : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![-1, 1]
  | 3 => WithLp.toLp 2 ![0, -2]

/-- Definitional equation for `example47Frame`. -/
theorem example47Frame_def :
    example47Frame = fun i : Fin 4 ↦ match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 1]
      | 2 => WithLp.toLp 2 ![-1, 1]
      | 3 => WithLp.toLp 2 ![0, -2] := by
  ext i
  fin_cases i <;> rfl

/-- `example47Frame` is a balanced frame for `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBalancedFrame_example47Frame : IsBalancedFrame ℝ example47Frame := by
  refine ⟨?_, ?_⟩
  · rw [isFrame_iff_span_range_eq_top, eq_top_iff]
    intro x _
    set W := Submodule.span ℝ (Set.range example47Frame)
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = example47Frame 0 := by
      ext j
      fin_cases j <;> simp [example47Frame, EuclideanSpace.single]
    have he1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = example47Frame 1 := by
      ext j
      fin_cases j <;> simp [example47Frame, EuclideanSpace.single]
    have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext j
      fin_cases j <;> simp [EuclideanSpace.single]
    rw [hx, he0, he1]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
  · ext j
    fin_cases j <;> simp [Fin.sum_univ_four, example47Frame]; norm_num

/-- `example47Frame` is not a graph frame since `⟪F 2, F 1⟫_ℝ = 1 > 0`. -/
theorem not_isGraphFrame_example47Frame : ¬ IsGraphFrame ℝ example47Frame := by
  rintro ⟨_, Γ, instΓ, hgram⟩
  have h12 := congrFun (congrFun hgram 1) 2
  have hgram12 : (Matrix.gram ℝ example47Frame)ᵀ 1 2 = 1 := by
    simp [Matrix.transpose_apply, Matrix.gram_apply, PiLp.inner_apply, example47Frame]
  rw [hgram12, lapMatrix_apply_of_ne Γ (by decide : (1 : Fin 4) ≠ 2)] at h12
  split_ifs at h12 <;> norm_num at h12

end Example47

/-! ### Lemma 4.8 and Proposition 4.9 -/

section ConnectivityAndCharacterization

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma span_disjoint_of_forall_inner_eq_zero [Fintype ι] [DecidableEq ι] {F : ι → E}
    {Λ : Finset ι} (horth : ∀ i ∈ Λ, ∀ j ∈ Λᶜ, ⟪F i, F j⟫_𝕜 = 0) :
    Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓ Submodule.span 𝕜 (F '' (Λᶜ : Finset ι)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.mp hw
  have hinner : ⟪w, w⟫_𝕜 = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, w⟫_𝕜 = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hw1
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦ ⟪F i, v⟫_𝕜 = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw2
    rintro _ ⟨j, hj, rfl⟩
    exact horth i hi j hj
  exact inner_self_eq_zero.mp hinner

/-- **Lemma 4.8**: if `F : ι → E` is linearly connected, then its
associated graph `associatedGraph 𝕜 F` is preconnected (in particular, this holds for every
linearly connected graph frame). -/
theorem IsLinearlyConnected.preconnected_associatedGraph [Fintype ι]
    {F : ι → E} (hlc : IsLinearlyConnected 𝕜 F) :
    (associatedGraph 𝕜 F).Preconnected := by
  classical
  intro u v
  by_contra hnot
  let Λ : Finset ι := Finset.univ.filter fun i ↦ (associatedGraph 𝕜 F).Reachable u i
  have hΛ_ne : Λ.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩⟩
  have hΛ_univ : Λ ≠ Finset.univ := fun heq ↦ by
    have hv : v ∈ Λ := by rw [heq]; exact Finset.mem_univ v
    exact hnot (Finset.mem_filter.mp hv).2
  have horth : ∀ i ∈ Λ, ∀ j ∈ Λᶜ, ⟪F i, F j⟫_𝕜 = 0 := by
    intro i hi j hj
    have hreach_i : (associatedGraph 𝕜 F).Reachable u i := (Finset.mem_filter.mp hi).2
    have hnreach_j : ¬ (associatedGraph 𝕜 F).Reachable u j := fun hr ↦
      (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩)
    have hij : i ≠ j := fun heq ↦ hnreach_j (heq ▸ hreach_i)
    have hnadj : ¬ (associatedGraph 𝕜 F).Adj i j := fun hadj ↦
      hnreach_j (hreach_i.trans hadj.reachable)
    by_contra hne
    exact hnadj (associatedGraph_adj_iff_inner_left_ne_zero.mpr ⟨hij, hne⟩)
  have hbot : Submodule.span 𝕜 (F '' (Λ : Set ι)) ⊓
      Submodule.span 𝕜 (F '' (Λᶜ : Finset ι)) = ⊥ :=
    span_disjoint_of_forall_inner_eq_zero horth
  exact (isLinearlyConnected_iff_compl.mp hlc) Λ hΛ_ne hΛ_univ hbot

/-- **Lemma 4.8**: for a linearly connected graph frame `F`,
`associatedGraph 𝕜 F` is preconnected. -/
theorem IsGraphFrame.preconnected_associatedGraph [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hlc : IsLinearlyConnected 𝕜 F) (_hG : IsGraphFrame 𝕜 F) :
    (associatedGraph 𝕜 F).Preconnected :=
  hlc.preconnected_associatedGraph

/-- **Lemma 4.8**: on a nonempty index set `ι`, the associated graph of a
linearly connected graph frame is connected. -/
theorem IsGraphFrame.connected_associatedGraph [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : ι → E} (hlc : IsLinearlyConnected 𝕜 F) (hG : IsGraphFrame 𝕜 F) :
    (associatedGraph 𝕜 F).Connected :=
  ⟨IsGraphFrame.preconnected_associatedGraph hlc hG⟩

private lemma re_star_dotProduct_lapMatrix_mulVec [Fintype ι] [DecidableEq ι]
    (Γ : SimpleGraph ι) [DecidableRel Γ.Adj] (x : ι → 𝕜) :
    2 * RCLike.re (star x ⬝ᵥ ((Γ.lapMatrix 𝕜) *ᵥ x)) =
      ∑ i : ι, ∑ j : ι, if Γ.Adj i j then ‖x i - x j‖ ^ 2 else 0 := by
  have h1 : star x ⬝ᵥ ((Γ.lapMatrix 𝕜) *ᵥ x) =
      ∑ i : ι, ∑ j : ι,
        if Γ.Adj i j then (star (x i) * x i - star (x i) * x j) else 0 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), lapMatrix_apply_diag,
      Γ.degree_eq_sum_if_adj i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Γ.loopless.irrefl i)), zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Γ.loopless.irrefl i)), zero_add,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [lapMatrix_apply_of_ne Γ hij]
    split_ifs <;> ring
  have hre : RCLike.re (star x ⬝ᵥ ((Γ.lapMatrix 𝕜) *ᵥ x)) =
      ∑ i : ι, ∑ j : ι,
        if Γ.Adj i j then RCLike.re (star (x i) * x i - star (x i) * x j) else 0 := by
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hsym : (∑ i : ι, ∑ j : ι,
        if Γ.Adj i j then RCLike.re (star (x i) * x i - star (x i) * x j) else 0) =
      ∑ i : ι, ∑ j : ι,
        if Γ.Adj i j then RCLike.re (star (x j) * x j - star (x j) * x i) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [if_congr (Γ.adj_comm i j) rfl rfl]
  have hnorm_id : ∀ a b : 𝕜,
      RCLike.re (star a * a - star a * b) + RCLike.re (star b * b - star b * a) =
        ‖a - b‖ ^ 2 := by
    intro a b
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right,
      map_sub, map_sub, map_sub]
    have hconj : RCLike.re (star a * b) = RCLike.re (star b * a) := by
      calc RCLike.re (star a * b) = RCLike.re (starRingEnd 𝕜 (star a * b)) :=
            (RCLike.conj_re _).symm
        _ = RCLike.re (star b * a) := by simp [RCLike.star_def, mul_comm]
    simp only [RCLike.inner_apply, RCLike.star_def, map_sub] at hconj ⊢
    have hmul : ∀ u v : 𝕜, u * starRingEnd 𝕜 v = starRingEnd 𝕜 v * u := fun u v ↦
      mul_comm u (starRingEnd 𝕜 v)
    rw [hmul a a, hmul b a, hmul a b, hmul b b]
    linarith
  calc 2 * RCLike.re (star x ⬝ᵥ ((Γ.lapMatrix 𝕜) *ᵥ x))
      = RCLike.re (star x ⬝ᵥ ((Γ.lapMatrix 𝕜) *ᵥ x)) +
          RCLike.re (star x ⬝ᵥ ((Γ.lapMatrix 𝕜) *ᵥ x)) := two_mul _
    _ = (∑ i : ι, ∑ j : ι,
          if Γ.Adj i j then RCLike.re (star (x i) * x i - star (x i) * x j) else 0) +
        (∑ i : ι, ∑ j : ι,
          if Γ.Adj i j then RCLike.re (star (x j) * x j - star (x j) * x i) else 0) := by
          conv_lhs => rw [hre]
          conv_lhs => enter [2]; rw [hsym]
    _ = ∑ i : ι, ∑ j : ι, if Γ.Adj i j then ‖x i - x j‖ ^ 2 else 0 := by
          simp_rw [← Finset.sum_add_distrib, ite_add_ite, hnorm_id]
          simp only [add_zero]

private lemma finrank_ker_toLin'_lapMatrix_eq_one_of_connected [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (Γ : SimpleGraph ι) [DecidableRel Γ.Adj] (hconn : Γ.Connected) :
    finrank 𝕜 (LinearMap.ker (Matrix.toLin' (Γ.lapMatrix 𝕜))) = 1 := by
  have hker_eq : LinearMap.ker (Matrix.toLin' (Γ.lapMatrix 𝕜)) =
      Submodule.span 𝕜 ({(1 : ι → 𝕜)} : Set (ι → 𝕜)) := by
    ext x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hsum0 : ∑ i : ι, ∑ j : ι, (if Γ.Adj i j then ‖x i - x j‖ ^ 2 else 0) = 0 := by
        rw [← re_star_dotProduct_lapMatrix_mulVec Γ x, hx, dotProduct_zero, map_zero, mul_zero]
      have hadj_eq : ∀ i j : ι, Γ.Adj i j → x i = x j := by
        intro i j hadj
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp hsum0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
          split_ifs <;> positivity).mp hi0 j (Finset.mem_univ j)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), sq_eq_zero_iff, norm_eq_zero,
          sub_eq_zero] at hij0
        exact hij0
      have hall_eq : ∀ i j : ι, x i = x j := by
        intro i j
        obtain ⟨w⟩ := hconn.preconnected i j
        induction w with
        | nil => rfl
        | cons hA _ ih => exact (hadj_eq _ _ hA).trans ih
      let i₀ : ι := Classical.arbitrary ι
      refine ⟨x i₀, funext fun j ↦ ?_⟩
      simp [hall_eq i₀ j]
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, Γ.lapMatrix_mulVec_one_eq_zero 𝕜, smul_zero]
  rw [hker_eq, finrank_span_singleton]
  intro h0
  have h00 := congrFun h0 (Classical.arbitrary ι)
  simp at h00

/-- **Proposition 4.9 (part 1)**: if `F : ι → E` is a balanced frame (`IsBalancedFrame 𝕜 F`)
with `⟪F i, F j⟫_𝕜 ∈ {-1, 0}` for all `i ≠ j`, then `F` is a graph frame (`IsGraphFrame 𝕜 F`). -/
theorem isGraphFrame_of_isBalancedFrame_of_inner_mem [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hbal : IsBalancedFrame 𝕜 F)
    (hinner : ∀ i j : ι, i ≠ j → ⟪F i, F j⟫_𝕜 ∈ ({(-1 : 𝕜), 0} : Set 𝕜)) :
    IsGraphFrame 𝕜 F := by
  classical
  let Γ := associatedGraph 𝕜 F
  have hoff : ∀ i j : ι, i ≠ j → ⟪F i, F j⟫_𝕜 = if Γ.Adj i j then (-1 : 𝕜) else 0 := by
    intro i j hij
    rcases hinner i j hij with hm1 | h0
    · have hadj : Γ.Adj i j :=
        associatedGraph_adj_iff_inner_left_ne_zero.mpr ⟨hij, hm1 ▸ neg_ne_zero.mpr one_ne_zero⟩
      rw [hm1, ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
    · have hnadj : ¬ Γ.Adj i j := fun hadj ↦
        (associatedGraph_adj_iff_inner_left_ne_zero.mp hadj).2 h0
      rw [h0, ite_eq_right_iff.mpr (fun h ↦ absurd h hnadj)]
  have hdiag : ∀ i : ι, ⟪F i, F i⟫_𝕜 = (Γ.degree i : 𝕜) := by
    intro i
    have hsum0 : ⟪F i, ∑ j : ι, F j⟫_𝕜 = 0 := by
      rw [hbal.sum_eq_zero, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum0
    have her : ∑ j ∈ Finset.univ.erase i, ⟪F i, F j⟫_𝕜 = - (Γ.degree i : 𝕜) := by
      have hcongr : ∑ j ∈ Finset.univ.erase i, ⟪F i, F j⟫_𝕜 =
          ∑ j ∈ Finset.univ.erase i, if Γ.Adj i j then (-1 : 𝕜) else 0 :=
        Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
      rw [hcongr]
      have hdeg : (Γ.degree i : 𝕜) = ∑ j : ι, if Γ.Adj i j then (1 : 𝕜) else 0 :=
        Γ.degree_eq_sum_if_adj i
      rw [hdeg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Γ.loopless.irrefl i)), zero_add,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [her] at hsum0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum0)
  have hgram : Matrix.gram 𝕜 F = Γ.lapMatrix 𝕜 :=
    (gram_eq_lapMatrix_iff F Γ).mpr ⟨hdiag, hoff⟩
  exact ⟨hbal.isFrame, Γ, inferInstance, (gram_transpose_eq_lapMatrix_iff 𝕜 F).mpr hgram⟩

/-- **Proposition 4.9 (part 2)**: if `F : ι → E` (`[Nonempty ι]`) is a linearly connected
balanced frame with `⟪F i, F j⟫_𝕜 ∈ {-1, 0}` for all `i ≠ j`, then `F` is a graph frame and
`Fintype.card ι = Module.finrank 𝕜 E + 1`. -/
theorem card_eq_finrank_add_one_of_isBalancedFrame_of_inner_mem [FiniteDimensional 𝕜 E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : ι → E}
    (hbal : IsBalancedFrame 𝕜 F) (hlc : IsLinearlyConnected 𝕜 F)
    (hinner : ∀ i j : ι, i ≠ j → ⟪F i, F j⟫_𝕜 ∈ ({(-1 : 𝕜), 0} : Set 𝕜)) :
    IsGraphFrame 𝕜 F ∧ Fintype.card ι = finrank 𝕜 E + 1 := by
  classical
  have hG : IsGraphFrame 𝕜 F := isGraphFrame_of_isBalancedFrame_of_inner_mem hbal hinner
  refine ⟨hG, ?_⟩
  let Γ := associatedGraph 𝕜 F
  have hconn : Γ.Connected := hG.connected_associatedGraph hlc
  have hgram : Matrix.gram 𝕜 F = Γ.lapMatrix 𝕜 :=
    (gram_transpose_eq_lapMatrix_iff 𝕜 F).mp hG.gram_transpose_eq_lapMatrix_associatedGraph
  have hker_dim : finrank 𝕜 (LinearMap.ker (Matrix.toLin' (Γ.lapMatrix 𝕜))) = 1 :=
    finrank_ker_toLin'_lapMatrix_eq_one_of_connected Γ hconn
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Γ.lapMatrix 𝕜))
  have hrange_dim :
      finrank 𝕜 (LinearMap.range (Matrix.toLin' (Γ.lapMatrix 𝕜))) = finrank 𝕜 E := by
    let eLp : (ι → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι := (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
    have hconj : Matrix.toEuclideanLin (Matrix.gram 𝕜 F) =
        eLp.toLinearMap ∘ₗ Matrix.toLin' (Γ.lapMatrix 𝕜) ∘ₗ eLp.symm.toLinearMap := by
      ext a j
      simp [eLp, Matrix.mulVec, dotProduct, hgram]
    have hrange_eq : LinearMap.range (Matrix.toEuclideanLin (Matrix.gram 𝕜 F)) =
        Submodule.map eLp.toLinearMap (LinearMap.range (Matrix.toLin' (Γ.lapMatrix 𝕜))) := by
      rw [hconj, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    have hgram_op : LinearMap.range (Matrix.toEuclideanLin (Matrix.gram 𝕜 F)) =
        LinearMap.range (TauCeti.analysisMap 𝕜 F) := by
      rw [← TauCeti.gramOperator_eq_toEuclideanLin_gram, TauCeti.gramOperator_def,
        LinearMap.range_comp, LinearMap.range_eq_top.mpr (IsFrame.surjective_synthesisMap hbal.1),
        Submodule.map_top]
    have hfin_map :
        finrank 𝕜 (Submodule.map eLp.toLinearMap
          (LinearMap.range (Matrix.toLin' (Γ.lapMatrix 𝕜)))) =
        finrank 𝕜 (LinearMap.range (Matrix.toLin' (Γ.lapMatrix 𝕜))) :=
      (eLp.submoduleMap _).finrank_eq.symm
    rw [← hfin_map, ← hrange_eq, hgram_op, IsFrame.finrank_range_analysisMap hbal.1]
  rw [hrange_dim, hker_dim, Module.finrank_pi] at hnull
  exact hnull.symm

end ConnectivityAndCharacterization

/-! ### Theorem 4.11 and Example 4.11 -/

section EquivalenceToGraphFrame

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun i h ↦ by
    change (i = 0 ∧ i ≠ 0) ∨ (i = 0 ∧ i ≠ 0) at h
    rcases h with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact hne h0⟩

private instance instDecidableRelStarGraph (d : ℕ) : DecidableRel (starGraph d).Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

private def starGraphFrame (d : ℕ) :
    Fin (d + 1) → EuclideanSpace 𝕜 (Fin d)
  | ⟨0, _⟩ => - ∑ r : Fin d, EuclideanSpace.single r (1 : 𝕜)
  | ⟨k + 1, hk⟩ => EuclideanSpace.single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (1 : 𝕜)

private lemma starGraphFrame_zero (d : ℕ) :
    starGraphFrame (𝕜 := 𝕜) d 0 = - ∑ r : Fin d, EuclideanSpace.single r (1 : 𝕜) := rfl

private lemma starGraphFrame_succ (d : ℕ) (r : Fin d) :
    starGraphFrame (𝕜 := 𝕜) d r.succ = EuclideanSpace.single r (1 : 𝕜) := rfl

private lemma span_starGraphFrame_eq_top (d : ℕ) :
    Submodule.span 𝕜 (Set.range (starGraphFrame (𝕜 := 𝕜) d)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  set W := Submodule.span 𝕜 (Set.range (starGraphFrame (𝕜 := 𝕜) d))
  have hx : x = ∑ r : Fin d, x r • EuclideanSpace.single r (1 : 𝕜) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  refine W.sum_mem fun r _ ↦ W.smul_mem (x r) ?_
  rw [← starGraphFrame_succ]
  exact Submodule.subset_span ⟨r.succ, rfl⟩

private lemma sum_starGraphFrame_eq_zero (d : ℕ) :
    ∑ i : Fin (d + 1), starGraphFrame (𝕜 := 𝕜) d i = 0 := by
  rw [Fin.sum_univ_succ, starGraphFrame_zero]
  simp_rw [starGraphFrame_succ]
  exact neg_add_cancel _

private lemma gram_starGraphFrame_eq_lapMatrix (d : ℕ) :
    Matrix.gram 𝕜 (starGraphFrame (𝕜 := 𝕜) d) = (starGraph d).lapMatrix 𝕜 := by
  rw [gram_eq_lapMatrix_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.cases ?_ (fun r ↦ ?_) i
    · have hdeg0 : ((starGraph d).degree 0 : 𝕜) = d := by
        rw [(starGraph d).degree_eq_sum_if_adj 0, Fin.sum_univ_succ]
        have hadj : ∀ r : Fin d, (starGraph d).Adj 0 r.succ := fun r ↦
          Or.inl ⟨rfl, Fin.succ_ne_zero r⟩
        simp [hadj]
      rw [hdeg0, starGraphFrame_zero, inner_neg_left, inner_neg_right, neg_neg, sum_inner]
      simp [inner_sum, PiLp.inner_apply]
    · have hdegr : ((starGraph d).degree r.succ : 𝕜) = 1 := by
        rw [(starGraph d).degree_eq_sum_if_adj r.succ, Fin.sum_univ_succ]
        have hadj0 : (starGraph d).Adj r.succ 0 := Or.inr ⟨rfl, Fin.succ_ne_zero r⟩
        have hadjs : ∀ s : Fin d, ¬ (starGraph d).Adj r.succ s.succ := fun s h ↦ by
          change (r.succ = 0 ∧ s.succ ≠ 0) ∨ (s.succ = 0 ∧ r.succ ≠ 0) at h
          rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact Fin.succ_ne_zero r h0
          · exact Fin.succ_ne_zero s h0
        simp [hadj0, hadjs]
      rw [hdegr, starGraphFrame_succ]
      simp
  · revert hij
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · refine Fin.cases (fun h0 ↦ absurd rfl h0) (fun s _ ↦ ?_) j
      have hadj : (starGraph d).Adj 0 s.succ := Or.inl ⟨rfl, Fin.succ_ne_zero s⟩
      simp only [hadj, ↓reduceIte, starGraphFrame_zero, starGraphFrame_succ, inner_neg_left,
        sum_inner, PiLp.inner_apply]
      simp
    · refine Fin.cases (fun _ ↦ ?_) (fun s hrs ↦ ?_) j
      · have hadj : (starGraph d).Adj r.succ 0 := Or.inr ⟨rfl, Fin.succ_ne_zero r⟩
        simp only [hadj, ↓reduceIte, starGraphFrame_succ, starGraphFrame_zero, inner_neg_right,
          inner_sum, PiLp.inner_apply]
        simp
      · have hnadj : ¬ (starGraph d).Adj r.succ s.succ := fun h ↦ by
          change (r.succ = 0 ∧ s.succ ≠ 0) ∨ (s.succ = 0 ∧ r.succ ≠ 0) at h
          rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
          · exact Fin.succ_ne_zero r h0
          · exact Fin.succ_ne_zero s h0
        have hrs' : r ≠ s := fun h ↦ hrs (congrArg Fin.succ h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnadj), starGraphFrame_succ,
          starGraphFrame_succ, PiLp.inner_apply]
        simp [hrs']

private lemma balanced_part_sum_eq_zero [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hbal : ∑ i : ι, F i = 0) {P : Finpartition (Finset.univ : Finset ι)}
    (hind : iSupIndep (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p : Set ι))))
    {p : Finset ι} (hp : p ∈ P.parts) :
    ∑ i ∈ p, F i = 0 := by
  have hbi : ∑ q ∈ P.parts, ∑ i ∈ q, F i = ∑ i ∈ P.parts.biUnion id, F i :=
    (Finset.sum_biUnion fun _ hq₁ _ hq₂ hne ↦ P.disjoint hq₁ hq₂ hne).symm
  have hsum_parts : ∑ q ∈ P.parts, ∑ i ∈ q, F i = 0 := by
    rw [hbi, P.biUnion_parts]
    exact hbal
  let p₀ : P.parts := ⟨p, hp⟩
  have hmem_self : (∑ i ∈ p, F i) ∈ Submodule.span 𝕜 (F '' (p₀.1 : Set ι)) :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
  have hadd := Finset.add_sum_erase P.parts (fun q ↦ ∑ i ∈ q, F i) hp
  rw [hsum_parts] at hadd
  have heq_neg : ∑ i ∈ p, F i = - ∑ q ∈ P.parts.erase p, ∑ i ∈ q, F i :=
    eq_neg_of_add_eq_zero_left hadd
  have hmem_rest : (∑ i ∈ p, F i) ∈
      ⨆ q ≠ p₀, Submodule.span 𝕜 (F '' (q.1 : Set ι)) := by
    rw [heq_neg]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun q hq ↦ ?_)
    have hq_mem : q ∈ P.parts := Finset.mem_of_mem_erase hq
    have hq_ne : (⟨q, hq_mem⟩ : P.parts) ≠ p₀ := fun h ↦
      Finset.ne_of_mem_erase hq (congrArg Subtype.val h)
    refine Submodule.mem_iSup_of_mem ⟨q, hq_mem⟩ (Submodule.mem_iSup_of_mem hq_ne ?_)
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
  have hdisj := iSupIndep_def.mp hind p₀
  exact (Submodule.disjoint_def.mp hdisj) (∑ i ∈ p, F i) hmem_self hmem_rest

private lemma disjoint_support_inner_eq_zero {κ : Type*} [Fintype κ]
    {α : κ → Type*} [∀ k, Fintype (α k)] (x y : EuclideanSpace 𝕜 (Σ k, α k))
    {k₁ k₂ : κ} (hk : k₁ ≠ k₂)
    (hx : ∀ k i, k ≠ k₁ → x ⟨k, i⟩ = 0) (hy : ∀ k i, k ≠ k₂ → y ⟨k, i⟩ = 0) :
    ⟪x, y⟫_𝕜 = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun ⟨k, i⟩ _ ↦ ?_
  by_cases hk1 : k = k₁
  · subst hk1
    rw [hy k i hk, inner_zero_right]
  · rw [hx k i hk1, inner_zero_left]

private lemma ker_synthesisMap_eq_span_ones {M α : Type*} [NormedAddCommGroup M]
    [InnerProductSpace 𝕜 M] [FiniteDimensional 𝕜 M] [Fintype α] [Nonempty α]
    {d : ℕ} (ψ : α → M) (hψ : IsFrame 𝕜 ψ) (hcard : Fintype.card α = d + 1)
    (hdimM : finrank 𝕜 M = d) (hsumψ : ∑ a : α, ψ a = 0) :
    LinearMap.ker (TauCeti.synthesisMap 𝕜 ψ) =
      Submodule.span 𝕜 ({WithLp.toLp 2 (fun _ : α ↦ (1 : 𝕜))} : Set (EuclideanSpace 𝕜 α)) := by
  let c1 : EuclideanSpace 𝕜 α := WithLp.toLp 2 (fun _ : α ↦ (1 : 𝕜))
  have hc1_mem : c1 ∈ LinearMap.ker (TauCeti.synthesisMap 𝕜 ψ) := by
    rw [LinearMap.mem_ker, TauCeti.synthesisMap_apply]
    simpa [c1] using hsumψ
  have hle : Submodule.span 𝕜 ({c1} : Set (EuclideanSpace 𝕜 α)) ≤
      LinearMap.ker (TauCeti.synthesisMap 𝕜 ψ) :=
    (Submodule.span_singleton_le_iff_mem c1 _).mpr hc1_mem
  have hc1_ne : c1 ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace 𝕜 α ↦ v (Classical.arbitrary α)) h0
    simp [c1] at h00
  have hfin_span : finrank 𝕜 (Submodule.span 𝕜 ({c1} : Set (EuclideanSpace 𝕜 α))) = 1 :=
    finrank_span_singleton hc1_ne
  have hfin_ker : finrank 𝕜 (LinearMap.ker (TauCeti.synthesisMap 𝕜 ψ)) = 1 := by
    rw [IsFrame.finrank_ker_synthesisMap hψ, hcard, hdimM]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hfin_ker])).symm

private lemma card_eq_finrank_add_one_of_areEquivalentFrames_isGraphFrame
    [Fintype ι] [DecidableEq ι] {F : ι → E}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [FiniteDimensional 𝕜 K]
    {G : ι → K} (hFG : AreEquivalentFrames 𝕜 F G) (hG : IsGraphFrame 𝕜 G) :
    ∀ p ∈ (linearlyConnectedDecomp 𝕜 F).parts,
      p.card = finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) + 1 := by
  classical
  set P := linearlyConnectedDecomp 𝕜 F
  have hP_decomp := isLinearlyConnectedDecomp_linearlyConnectedDecomp (𝕜 := 𝕜) F
  obtain ⟨T, hT⟩ := hFG
  intro p hp
  have hp_ne : p.Nonempty := P.nonempty_of_mem_parts hp
  have : Nonempty p := hp_ne.to_subtype
  have hG_bal : IsBalancedFrame 𝕜 G := hG.isBalancedFrame
  have hG_ind : iSupIndep (fun q : P.parts ↦ Submodule.span 𝕜 (G '' (q : Set ι))) := by
    rw [iSupIndep_def]
    intro p₀
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have hmap_span : ∀ q : P.parts,
        Submodule.span 𝕜 (G '' (q.1 : Set ι)) =
          Submodule.map T.toLinearMap (Submodule.span 𝕜 (F '' (q.1 : Set ι))) := fun q ↦ by
      rw [Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, LinearEquiv.coe_coe, exists_exists_and_eq_and, hT]
    rw [hmap_span p₀] at hv1
    obtain ⟨w, hw1, rfl⟩ := Submodule.mem_map.mp hv1
    have hw2 : w ∈ ⨆ q ≠ p₀, Submodule.span 𝕜 (F '' (q.1 : Set ι)) := by
      have hle : (⨆ q ≠ p₀, Submodule.span 𝕜 (G '' (q.1 : Set ι))) ≤
          Submodule.map T.toLinearMap (⨆ q ≠ p₀, Submodule.span 𝕜 (F '' (q.1 : Set ι))) := by
        refine iSup₂_le fun q hqp ↦ ?_
        rw [hmap_span q]
        exact Submodule.map_mono (le_iSup₂ (f := fun r (_ : r ≠ p₀) ↦
          Submodule.span 𝕜 (F '' (r.1 : Set ι))) q hqp)
      obtain ⟨w', hw', hTw'⟩ := Submodule.mem_map.mp (hle hv2)
      exact (T.injective hTw') ▸ hw'
    have hw0 : w = 0 := (Submodule.disjoint_def.mp (iSupIndep_def.mp hP_decomp.2 p₀)) w hw1 hw2
    rw [hw0, map_zero]
  have hGp_bal : ∑ i ∈ p, G i = 0 :=
    balanced_part_sum_eq_zero hG_bal.sum_eq_zero hG_ind hp
  have hG_gram : Matrix.gram 𝕜 G = (associatedGraph 𝕜 G).lapMatrix 𝕜 :=
    (gram_transpose_eq_lapMatrix_iff 𝕜 G).mp hG.gram_transpose_eq_lapMatrix_associatedGraph
  have hinner_all := (gram_eq_lapMatrix_iff G (associatedGraph 𝕜 G)).mp hG_gram
  let WpG := Submodule.span 𝕜 (G '' (p : Set ι))
  let Gp : p → WpG := fun a ↦ ⟨G a.1, Submodule.subset_span ⟨a.1, a.2, rfl⟩⟩
  have hGp_span : Submodule.span 𝕜 (Set.range (fun a : p ↦ (Gp a : K))) = WpG := by
    have hrng : Set.range (fun a : p ↦ (Gp a : K)) = G '' (p : Set ι) := by
      ext z
      simp [Gp]
    rw [hrng]
  have hGp_frame : IsFrame 𝕜 Gp := isFrame_coe_span hGp_span
  have hGp_lc_amb : IsLinearlyConnected 𝕜 (fun a : p ↦ G a.1) := by
    have hcomp : (T ∘ fun a : p ↦ F a.1) = fun a : p ↦ G a.1 := funext fun a ↦ hT a.1
    rw [← hcomp]
    exact (isLinearlyConnected_comp_linearEquiv T (fun a : p ↦ F a.1)).mpr (hP_decomp.1 p hp)
  have hGp_lc : IsLinearlyConnected 𝕜 Gp :=
    (isLinearlyConnected_comp_of_injective WpG.injective_subtype (F := Gp)).mp hGp_lc_amb
  have hGp_bal_sub : IsBalancedFrame 𝕜 Gp := by
    refine ⟨hGp_frame, Subtype.ext ?_⟩
    rw [Submodule.coe_sum, Finset.sum_coe_sort p (fun i ↦ G i)]
    exact hGp_bal
  have hGp_inner : ∀ a b : p, a ≠ b → ⟪Gp a, Gp b⟫_𝕜 ∈ ({(-1 : 𝕜), 0} : Set 𝕜) := by
    intro a b hab
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    change ⟪G a.1, G b.1⟫_𝕜 ∈ _
    rw [hinner_all.2 a.1 b.1 hab']
    split_ifs <;> simp
  have hcard :=
    (card_eq_finrank_add_one_of_isBalancedFrame_of_inner_mem hGp_bal_sub hGp_lc hGp_inner).2
  have hW_eq : WpG = Submodule.map T.toLinearMap (Submodule.span 𝕜 (F '' (p : Set ι))) := by
    dsimp only [WpG]
    rw [Submodule.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, LinearEquiv.coe_coe, exists_exists_and_eq_and, hT]
  have hfin_eq : finrank 𝕜 WpG = finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) := by
    rw [hW_eq]
    exact (T.submoduleMap _).finrank_eq.symm
  simpa [Fintype.card_coe, hfin_eq] using hcard

/-- **Theorem 4.11 (`\label{graphframethm4.10}`, same-space version)**: let `F : ι → E` be a
balanced frame (`IsBalancedFrame 𝕜 F`) in a finite-dimensional inner product space `E`, and let
`P = linearlyConnectedDecomp 𝕜 F` be its canonical linearly connected decomposition. Then `F` is
equivalent in `E` to a graph frame `G : ι → E` if and only if every linearly connected component
`p ∈ P.parts` satisfies `p.card = finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) + 1`. -/
theorem exists_sameSpace_equivalent_graphFrame_iff [FiniteDimensional 𝕜 E]
    [Fintype ι] [DecidableEq ι] {F : ι → E} (hbal : IsBalancedFrame 𝕜 F) :
    (∃ G : ι → E, AreEquivalentFrames 𝕜 F G ∧ IsGraphFrame 𝕜 G) ↔
      ∀ p ∈ (linearlyConnectedDecomp 𝕜 F).parts,
        p.card = finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) + 1 := by
  classical
  set P := linearlyConnectedDecomp 𝕜 F
  have hP_decomp := isLinearlyConnectedDecomp_linearlyConnectedDecomp (𝕜 := 𝕜) F
  refine ⟨fun ⟨G, hFG, hG⟩ ↦ card_eq_finrank_add_one_of_areEquivalentFrames_isGraphFrame hFG hG, ?_⟩
  · intro hcard_eq
    let W : P.parts → Submodule 𝕜 E := fun p ↦ Submodule.span 𝕜 (F '' (p.1 : Set ι))
    have hspan_top : Submodule.span 𝕜 (Set.range F) = ⊤ :=
      IsFrame.span_range_eq_top hbal.isFrame
    have hInternal : DirectSum.IsInternal W :=
      ((isLinearlyConnectedDecomp_iff_isInternal hspan_top).mp hP_decomp).2
    let d : P.parts → ℕ := fun p ↦ finrank 𝕜 (W p)
    have hp_card_succ : ∀ p : P.parts, p.1.card = d p + 1 := fun p ↦ hcard_eq p.1 p.2
    let ePart : ∀ p : P.parts, p.1 ≃ Fin (d p + 1) := fun p ↦
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hp_card_succ p)
    let gPart : ∀ p : P.parts, p.1 → EuclideanSpace 𝕜 (Fin (d p)) := fun p a ↦
      starGraphFrame (𝕜 := 𝕜) (d p) (ePart p a)
    have hTp_exists : ∀ p : P.parts,
        ∃ Tp : W p ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d p)),
          ∀ a : p.1, Tp ⟨F a.1, Submodule.subset_span ⟨a.1, a.2, rfl⟩⟩ = gPart p a := by
      intro p
      have : Nonempty p.1 := (P.nonempty_of_mem_parts p.2).to_subtype
      let fp : p.1 → W p := fun a ↦ ⟨F a.1, Submodule.subset_span ⟨a.1, a.2, rfl⟩⟩
      have hfp_span : Submodule.span 𝕜 (Set.range fp) = ⊤ := by
        apply Submodule.map_injective_of_injective (W p).injective_subtype
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
        have hrng : (W p).subtype '' Set.range fp = F '' (p.1 : Set ι) := by
          ext z
          constructor
          · rintro ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
            exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨fp ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
        rw [hrng]
      have hgp_span : Submodule.span 𝕜 (Set.range (gPart p)) = ⊤ := by
        have hrng : Set.range (gPart p) = Set.range (starGraphFrame (𝕜 := 𝕜) (d p)) :=
          (ePart p).surjective.range_comp (starGraphFrame (𝕜 := 𝕜) (d p))
        rw [hrng, span_starGraphFrame_eq_top]
      have hfp_frame : IsFrame 𝕜 fp := isFrame_coe_span (by
        have hrng : Set.range (fun a : p.1 ↦ (fp a : E)) = F '' (p.1 : Set ι) := by
          ext z
          simp [fp]
        rw [hrng])
      have hgp_frame : IsFrame 𝕜 (gPart p) :=
        isFrame_iff_surjective_synthesisMap.mpr
          (LinearMap.range_eq_top.mp (by rw [TauCeti.range_synthesisMap]; exact hgp_span))
      have hfp_bal : ∑ a : p.1, fp a = 0 := by
        apply Subtype.ext
        have hsum0 := balanced_part_sum_eq_zero hbal.sum_eq_zero hP_decomp.2 p.2
        rw [Submodule.coe_sum, Finset.sum_coe_sort p.1 (fun i ↦ F i)]
        exact hsum0
      have hgp_bal : ∑ a : p.1, gPart p a = 0 := by
        calc ∑ a : p.1, starGraphFrame (𝕜 := 𝕜) (d p) (ePart p a)
            = ∑ j : Fin (d p + 1), starGraphFrame (𝕜 := 𝕜) (d p) j :=
              (ePart p).sum_comp (starGraphFrame (𝕜 := 𝕜) (d p))
          _ = 0 := sum_starGraphFrame_eq_zero (d p)
      have hcard_p : Fintype.card p.1 = d p + 1 := by
        rw [Fintype.card_coe]
        exact hp_card_succ p
      have hker_fp := ker_synthesisMap_eq_span_ones fp hfp_frame hcard_p rfl hfp_bal
      have hker_gp := ker_synthesisMap_eq_span_ones (gPart p) hgp_frame hcard_p
        (by rw [finrank_euclideanSpace, Fintype.card_fin]) hgp_bal
      exact (areEquivalentFrames_iff_ker_synthesisMap_eq hfp_span hgp_span).mpr
        (hker_fp.trans hker_gp.symm)
    let Tp : ∀ p : P.parts, W p ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d p)) := fun p ↦
      (hTp_exists p).choose
    have hTp_spec : ∀ (p : P.parts) (a : p.1),
        Tp p ⟨F a.1, Submodule.subset_span ⟨a.1, a.2, rfl⟩⟩ = gPart p a := fun p a ↦
      (hTp_exists p).choose_spec a
    let SigmaIdx := Σ p : P.parts, Fin (d p)
    let K₀ := EuclideanSpace 𝕜 SigmaIdx
    let eDir : E ≃ₗ[𝕜] (Π p : P.parts, W p) :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hInternal).symm.trans
        (DirectSum.linearEquivFunOnFintype 𝕜 P.parts (fun p : P.parts ↦ ↥(W p)))
    let eProd : (Π p : P.parts, W p) ≃ₗ[𝕜] (Π p : P.parts, EuclideanSpace 𝕜 (Fin (d p))) :=
      LinearEquiv.piCongrRight Tp
    let eSigma : (Π p : P.parts, EuclideanSpace 𝕜 (Fin (d p))) ≃ₗ[𝕜] K₀ :=
      { toFun := fun f ↦ WithLp.toLp 2 (fun s : SigmaIdx ↦ f s.1 s.2)
        invFun := fun v p ↦ WithLp.toLp 2 (fun r : Fin (d p) ↦ v ⟨p, r⟩)
        left_inv := fun f ↦ by ext p r; rfl
        right_inv := fun v ↦ by ext ⟨p, r⟩; rfl
        map_add' := fun f g ↦ by ext ⟨p, r⟩; rfl
        map_smul' := fun c f ↦ by ext ⟨p, r⟩; rfl }
    have hdim_K₀ : finrank 𝕜 K₀ = finrank 𝕜 E := by
      have hsum_dim : ∑ p : P.parts, d p = finrank 𝕜 E := by
        have heq := (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hInternal).finrank_eq
        rw [Module.finrank_directSum] at heq
        exact heq
      rw [finrank_euclideanSpace, Fintype.card_sigma]
      simpa [Fintype.card_fin, d] using hsum_dim
    let U : K₀ ≃ₗᵢ[𝕜] E :=
      ((stdOrthonormalBasis 𝕜 K₀).reindex (finCongr hdim_K₀)).repr.trans
        (stdOrthonormalBasis 𝕜 E).repr.symm
    let T : E ≃ₗ[𝕜] E := eDir.trans (eProd.trans (eSigma.trans U.toLinearEquiv))
    let G : ι → E := fun i ↦ T (F i)
    let partOf : ι → P.parts := fun i ↦ ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
    have hG_eq_U : ∀ i : ι,
        G i = U (WithLp.toLp 2 (fun s : SigmaIdx ↦
          if h : s.1 = partOf i then gPart s.1 ⟨i, h ▸ P.mem_part (Finset.mem_univ i)⟩ s.2
          else 0)) := by
      intro i
      let p₀ := partOf i
      have hi₀ : i ∈ p₀.1 := P.mem_part (Finset.mem_univ i)
      have hFi_mem : F i ∈ W p₀ := Submodule.subset_span ⟨i, hi₀, rfl⟩
      have heDir_Fi : eDir (F i) = fun q : P.parts ↦
          if h : q = p₀ then h ▸ (⟨F i, hFi_mem⟩ : W p₀) else 0 := by
        ext q
        by_cases hqp : q = p₀
        · subst hqp
          simp only [eDir, LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_apply,
            hInternal.ofBijective_coeLinearMap_of_mem hFi_mem, ↓reduceDIte]
        · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hqp)]
          simp only [eDir, LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_apply]
          exact congrArg Subtype.val
            (hInternal.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hqp) hFi_mem)
      change U (eSigma (eProd (eDir (F i)))) = _
      congr 1
      ext ⟨q, r⟩
      rw [heDir_Fi]
      by_cases hqp : q = p₀
      · subst hqp
        simp only [eSigma, eProd, p₀, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.piCongrRight_apply, ↓reduceDIte]
        exact congrArg (fun v : EuclideanSpace 𝕜 (Fin (d (partOf i))) ↦ v.ofLp r)
          (hTp_spec (partOf i) ⟨i, hi₀⟩)
      · simp only [eSigma, eProd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.piCongrRight_apply]
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hqp),
          dite_eq_right_iff.mpr (fun h ↦ absurd h hqp), map_zero]
        rfl
    have hG_frame : IsFrame 𝕜 G := IsFrame.map_linearEquiv hbal.isFrame T
    have hG_inner : ∀ i j : ι, i ≠ j → ⟪G i, G j⟫_𝕜 ∈ ({(-1 : 𝕜), 0} : Set 𝕜) := by
      intro i j hij
      rw [hG_eq_U i, hG_eq_U j, U.inner_map_map]
      by_cases hp_eq : partOf i = partOf j
      · have hinner_part :
            ⟪WithLp.toLp 2 (fun s : SigmaIdx ↦
                if h : s.1 = partOf i then
                  gPart s.1 ⟨i, h ▸ P.mem_part (Finset.mem_univ i)⟩ s.2
                else 0),
              WithLp.toLp 2 (fun s : SigmaIdx ↦
                if h : s.1 = partOf j then
                  gPart s.1 ⟨j, h ▸ P.mem_part (Finset.mem_univ j)⟩ s.2
                else 0)⟫_𝕜 =
              ⟪gPart (partOf i) ⟨i, P.mem_part (Finset.mem_univ i)⟩,
                gPart (partOf i) ⟨j, hp_eq ▸ P.mem_part (Finset.mem_univ j)⟩⟫_𝕜 := by
          rw [PiLp.inner_apply]
          dsimp only [SigmaIdx]
          rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ (partOf i))]
          have hrest : ∑ q ∈ Finset.univ.erase (partOf i),
              ∑ r : Fin (d q),
                ⟪if h : q = partOf i then
                    gPart q ⟨i, h ▸ P.mem_part (Finset.mem_univ i)⟩ r
                  else 0,
                  if h : q = partOf j then
                    gPart q ⟨j, h ▸ P.mem_part (Finset.mem_univ j)⟩ r
                  else 0⟫_𝕜 = 0 := by
            refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun r _ ↦ ?_
            have hne : q ≠ partOf i := Finset.ne_of_mem_erase hq
            simp [hne]
          rw [hrest, add_zero]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hj_mem : j ∈ (partOf i).1 := hp_eq ▸ P.mem_part (Finset.mem_univ j)
          have h1 : (if h : partOf i = partOf i then
              gPart (partOf i) ⟨i, h ▸ P.mem_part (Finset.mem_univ i)⟩ r else 0) =
              gPart (partOf i) ⟨i, P.mem_part (Finset.mem_univ i)⟩ r := by
            simp only [↓reduceDIte]
          have h2 : (if h : partOf i = partOf j then
              gPart (partOf i) ⟨j, h ▸ P.mem_part (Finset.mem_univ j)⟩ r else 0) =
              gPart (partOf i) ⟨j, hj_mem⟩ r := by
            simp only [hp_eq, ↓reduceDIte]
          rw [h1, h2]
        rw [hinner_part]
        let ai : (partOf i).1 := ⟨i, P.mem_part (Finset.mem_univ i)⟩
        let aj : (partOf i).1 := ⟨j, hp_eq ▸ P.mem_part (Finset.mem_univ j)⟩
        have he_ne : ePart (partOf i) ai ≠ ePart (partOf i) aj := fun h ↦
          hij (congrArg Subtype.val ((ePart (partOf i)).injective h))
        have hgram_star := (gram_eq_lapMatrix_iff (starGraphFrame (𝕜 := 𝕜) (d (partOf i)))
          (starGraph (d (partOf i)))).mp (gram_starGraphFrame_eq_lapMatrix (d (partOf i)))
        have hval := hgram_star.2 (ePart (partOf i) ai) (ePart (partOf i) aj) he_ne
        change ⟪starGraphFrame (𝕜 := 𝕜) (d (partOf i)) (ePart (partOf i) ai),
          starGraphFrame (𝕜 := 𝕜) (d (partOf i)) (ePart (partOf i) aj)⟫_𝕜 ∈ _
        rw [hval]
        split_ifs <;> simp
      · have hzero :
            ⟪WithLp.toLp 2 (fun s : SigmaIdx ↦
                if h : s.1 = partOf i then
                  gPart s.1 ⟨i, h ▸ P.mem_part (Finset.mem_univ i)⟩ s.2
                else 0),
              WithLp.toLp 2 (fun s : SigmaIdx ↦
                if h : s.1 = partOf j then
                  gPart s.1 ⟨j, h ▸ P.mem_part (Finset.mem_univ j)⟩ s.2
                else 0)⟫_𝕜 = 0 :=
          disjoint_support_inner_eq_zero _ _ hp_eq
            (fun q _ hq ↦ by simp [hq]) (fun q _ hq ↦ by simp [hq])
        rw [hzero]
        simp
    have hG_bal : IsBalancedFrame 𝕜 G := by
      refine ⟨hG_frame, ?_⟩
      calc ∑ i : ι, T (F i) = T (∑ i : ι, F i) := (map_sum T F Finset.univ).symm
        _ = T 0 := by rw [hbal.sum_eq_zero]
        _ = 0 := map_zero T
    exact ⟨G, ⟨T, fun _ ↦ rfl⟩, isGraphFrame_of_isBalancedFrame_of_inner_mem hG_bal hG_inner⟩

end EquivalenceToGraphFrame

section ExistentialGraphFrame

universe u

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- **Theorem 4.11 (`\label{graphframethm4.10}`, existential Hilbert-space version)**: a balanced
frame `F : ι → E` is equivalent to a graph frame `G : ι → K` in some finite-dimensional Hilbert
space `K` (in the same universe as `E`) if and only if every linearly connected component
`p ∈ (linearlyConnectedDecomp 𝕜 F).parts` satisfies
`p.card = finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) + 1`. -/
theorem exists_equivalent_graphFrame_iff {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι]
    {F : ι → E} (hbal : IsBalancedFrame 𝕜 F) :
    (∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
        (_ : FiniteDimensional 𝕜 K) (G : ι → K),
        AreEquivalentFrames 𝕜 F G ∧ IsGraphFrame 𝕜 G) ↔
      ∀ p ∈ (linearlyConnectedDecomp 𝕜 F).parts,
        p.card = finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) + 1 := by
  refine ⟨fun ⟨_, _, _, _, _, hFG, hG⟩ ↦
      card_eq_finrank_add_one_of_areEquivalentFrames_isGraphFrame hFG hG, fun h ↦ ?_⟩
  obtain ⟨G, hFG, hG⟩ := (exists_sameSpace_equivalent_graphFrame_iff hbal).mpr h
  exact ⟨E, inferInstance, inferInstance, inferInstance, G, hFG, hG⟩

end ExistentialGraphFrame

/-! ### Example 4.11 -/

section Example411

/-- **Example 4.11**: the 6-vector balanced frame `twoCompBalancedFrame` in
`EuclideanSpace ℝ (Fin 4)` has two linearly connected components `{0, 1, 2}` and `{3, 4, 5}`,
each of cardinality `3 = 2 + 1`, and is therefore equivalent to a graph frame in
`EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_equivalent_graphFrame_twoCompBalancedFrame :
    ∃ G : Fin 6 → EuclideanSpace ℝ (Fin 4),
      AreEquivalentFrames ℝ twoCompBalancedFrame G ∧ IsGraphFrame ℝ G := by
  have hbal : IsBalancedFrame ℝ twoCompBalancedFrame :=
    ⟨isFrame_twoCompBalancedFrame, sum_twoCompBalancedFrame⟩
  rw [exists_sameSpace_equivalent_graphFrame_iff hbal]
  intro p hp
  rw [parts_linearlyConnectedDecomp_twoCompBalancedFrame] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · rw [finrank_span_twoCompBalancedFrame_parts.1]
    decide
  · rw [finrank_span_twoCompBalancedFrame_parts.2]
    decide

end Example411

end Papers.arxiv_2610_11043
