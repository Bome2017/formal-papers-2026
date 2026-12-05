module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20587.BatchSimplex
public import Papers.arxiv_2603_20587.Defs
public import Papers.arxiv_2603_20587.OrthoplexBound
public import Papers.arxiv_2603_20587.OrthoplexStructure
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Concrete Small-Dimension Examples of Low- and High-Entropy Softmax Codes

This module formalizes the geometric examples illustrating low- and high-entropy softmax codes in
Section 4 and Figure 2 (`\label{fig.softmax_codes}`) of `arXiv:2603.20587v1`:

1. Every `2d`-vertex cross-polytope (orthoplex) in $\mathbb{R}^d$ ($d \ge 2$) is simultaneously
   low-entropy with $p = 2$ and high-entropy with $p = 2$.
2. For $(d, n) = (3, 5)$, the triangular bipyramid is simultaneously low-entropy with $p = 3$ and
   high-entropy with $p = 2$.
3. For $(d, n) = (4, 6)$, a regular tetrahedron in $\mathbb{R}^3$ together with an antipodal pair
   in the orthogonal complement is low-entropy ($p = 4$) and not high-entropy for any $p$, whereas
   two equilateral triangles in orthogonal planes form a high-entropy softmax code ($p = 2$) that is
   not low-entropy for any $p$.

## Main declarations

- `crossPolytopeCode_low_and_high_entropy`: cross-polytope classification for $n = 2d$.
- `exists_triangularBipyramid_low_and_high_entropy`: triangular bipyramid in $(d, n) = (3, 5)$.
- `exists_dim4_sixPoints_low_vs_high_entropy`: separation of low- and high-entropy softmax codes
  in $(d, n) = (4, 6)$.

## Source correspondence

- `nc_submitted_version.tex`, Section 4 (lines 516–522 and Figure 2 `\label{fig.softmax_codes}`).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

public section

/-! ### 1. Reusable Helpers for Orthogonal Block Configurations -/

private lemma isSoftmaxCode_of_sphericalMaxInner_eq_zero {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d)
    {W : Fin n → EuclideanSpace ℝ (Fin d)} (hW : IsSphericalConfig W)
    (hinner : ∀ i j : Fin n, i ≠ j → ⟪W i, W j⟫_ℝ ≤ 0) :
    IsSoftmaxCode W := by
  have hα_le : sphericalMaxInner W ≤ 0 :=
    (sphericalMaxInner_le_iff (by omega) W 0).mpr hinner
  have hα : sphericalMaxInner W = 0 :=
    le_antisymm hα_le ((rankin_orthoplex_bound hd hn_lo).1 W hW)
  have hmin : IsSphericalCodeMin W := ⟨hW, fun Y hY ↦ by
    rw [hα]
    exact (rankin_orthoplex_bound hd hn_lo).1 Y hY⟩
  exact (isSoftmaxCode_iff_isSphericalCodeMin hd hn_lo hn_hi W).mpr hmin

private lemma span_eq_top_of_single_mem {d : ℕ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hsingle : ∀ m : Fin d, EuclideanSpace.single m (1 : ℝ) ∈ V) :
    V = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hbasis := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  rw [← hbasis]
  refine Submodule.sum_mem V fun m _ ↦ Submodule.smul_mem V _ ?_
  have hbm : (EuclideanSpace.basisFun (Fin d) ℝ) m = EuclideanSpace.single m (1 : ℝ) := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hbm]
  exact hsingle m

private lemma span_biUnion_eq_iSup_ex {d n : ℕ} {ι : Type*}
    (W : Fin n → EuclideanSpace ℝ (Fin d)) (T : Finset ι) (F : ι → Finset (Fin n)) :
    Submodule.span ℝ (W '' ((T.biUnion F : Finset (Fin n)) : Set (Fin n))) =
      ⨆ (a) (_ : a ∈ T), Submodule.span ℝ (W '' (F a : Set (Fin n))) := by
  have hcoe : ((T.biUnion F : Finset (Fin n)) : Set (Fin n)) =
      ⋃ a ∈ T, (F a : Set (Fin n)) := by
    ext i
    simp
  rw [hcoe, Set.image_iUnion₂, Submodule.span_iUnion₂]

/-- Concatenating two origin-centered regular simplices of sizes `k0` and `k1` residing in
orthogonal subspaces `U0` and `U1` of dimensions `k0 - 1` and `k1 - 1` produces a softmax code
decomposing into two orthogonal origin-centered regular simplices spanning `U0 ⊔ U1`. -/
private lemma exists_twoBlock_orthogonal_simplices {d k0 k1 : ℕ} (hd : 2 ≤ d)
    (hk0 : 3 ≤ k0) (hk1 : 2 ≤ k1)
    (hn_lo : d + 2 ≤ k0 + k1) (hn_hi : k0 + k1 ≤ 2 * d)
    {U0 U1 : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hU0_dim : Module.finrank ℝ U0 = k0 - 1)
    (hU1_dim : Module.finrank ℝ U1 = k1 - 1)
    (hU01_ortho : U0 ⟂ U1) :
    ∃ (W : Fin (k0 + k1) → EuclideanSpace ℝ (Fin d))
      (S0 S1 : Finset (Fin (k0 + k1))),
      IsSoftmaxCode W ∧
      Disjoint S0 S1 ∧
      S0 ∪ S1 = Finset.univ ∧
      S0.card = k0 ∧
      S1.card = k1 ∧
      IsOriginRegularSimplex S0 W ∧
      IsOriginRegularSimplex S1 W ∧
      Submodule.span ℝ (W '' (S0 : Set (Fin (k0 + k1)))) = U0 ∧
      Submodule.span ℝ (W '' (S1 : Set (Fin (k0 + k1)))) = U1 ∧
      (∀ i ∈ S0, ∀ j ∈ S1, ⟪W i, W j⟫_ℝ = 0) ∧
      (∀ i j : Fin (k0 + k1), i ≠ j → -1 ≤ ⟪W i, W j⟫_ℝ) ∧
      (∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → -1 < ⟪W i, W j⟫_ℝ) := by
  classical
  have hk0_2 : 2 ≤ k0 := by omega
  obtain ⟨y0, hy0_mem, hy0_norm, hy0_inner⟩ :=
    exists_originRegularSimplex_in_subspace hk0_2 U0 (by omega)
  obtain ⟨y1, hy1_mem, hy1_norm, hy1_inner⟩ :=
    exists_originRegularSimplex_in_subspace hk1 U1 (by omega)
  let W : Fin (k0 + k1) → EuclideanSpace ℝ (Fin d) := Fin.addCases y0 y1
  let S0 : Finset (Fin (k0 + k1)) := Finset.univ.image (Fin.castAdd k1)
  let S1 : Finset (Fin (k0 + k1)) := Finset.univ.image (Fin.natAdd k0)
  have hS0_card : S0.card = k0 := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k0 k1), Finset.card_univ,
      Fintype.card_fin]
  have hS1_card : S1.card = k1 := by
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective (n := k0) (m := k1)),
      Finset.card_univ, Fintype.card_fin]
  have hS01_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨b, _, hEq⟩
    have hv := congrArg Fin.val hEq
    simp at hv
    omega
  have hS01_cov : S0 ∪ S1 = Finset.univ := by
    ext x
    simp only [S0, S1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine Fin.addCases (fun a ↦ Or.inl ⟨a, rfl⟩) (fun b ↦ Or.inr ⟨b, rfl⟩) x
  have hW_cfg : IsSphericalConfig W := by
    intro x
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) x
    · simp [W, hy0_norm]
    · simp [W, hy1_norm]
  have hW_inner_nonpos : ∀ i j : Fin (k0 + k1), i ≠ j → ⟪W i, W j⟫_ℝ ≤ 0 := by
    intro i j hij
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left a' =>
        have haa' : a ≠ a' := fun h ↦ hij (congrArg (Fin.castAdd k1) h)
        simp only [W, Fin.addCases_left, hy0_inner a a' haa']
        have hp : (0 : ℝ) < ((k0 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [inv_pos.mpr hp]
      | right b =>
        simp only [W, Fin.addCases_left, Fin.addCases_right]
        exact (hU01_ortho.inner_eq (hy0_mem a) (hy1_mem b)).le
    | right b =>
      induction j using Fin.addCases with
      | left a =>
        simp only [W, Fin.addCases_left, Fin.addCases_right]
        rw [real_inner_comm]
        exact (hU01_ortho.inner_eq (hy0_mem a) (hy1_mem b)).le
      | right b' =>
        have hbb' : b ≠ b' := fun h ↦ hij (congrArg (Fin.natAdd k0) h)
        simp only [W, Fin.addCases_right, hy1_inner b b' hbb']
        have hp : (0 : ℝ) < ((k1 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [inv_pos.mpr hp]
  have hW_code : IsSoftmaxCode W :=
    isSoftmaxCode_of_sphericalMaxInner_eq_zero hd hn_lo hn_hi hW_cfg hW_inner_nonpos
  have hS0_simp : IsOriginRegularSimplex S0 W := by
    rw [isOriginRegularSimplex_def, hS0_card]
    refine ⟨hk0_2, fun x _ ↦ hW_cfg x, fun i hi j hj hij ↦ ?_⟩
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨a', _, rfl⟩
    have haa' : a ≠ a' := fun h ↦ hij (congrArg (Fin.castAdd k1) h)
    simp [W, hy0_inner a a' haa']
  have hS1_simp : IsOriginRegularSimplex S1 W := by
    rw [isOriginRegularSimplex_def, hS1_card]
    refine ⟨hk1, fun x _ ↦ hW_cfg x, fun i hi j hj hij ↦ ?_⟩
    rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨b', _, rfl⟩
    have hbb' : b ≠ b' := fun h ↦ hij (congrArg (Fin.natAdd k0) h)
    simp [W, hy1_inner b b' hbb']
  have hspan_S0 : Submodule.span ℝ (W '' (S0 : Set (Fin (k0 + k1)))) = U0 := by
    have heq : W '' (S0 : Set (Fin (k0 + k1))) = Set.range y0 := by
      ext z
      simp only [S0, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
        Set.mem_range]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, by simp [W]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨Fin.castAdd k1 a, ⟨a, rfl⟩, by simp [W]⟩
    rw [heq]
    exact span_eq_of_originRegularSimplex hk0_2 hU0_dim hy0_mem hy0_norm hy0_inner
  have hspan_S1 : Submodule.span ℝ (W '' (S1 : Set (Fin (k0 + k1)))) = U1 := by
    have heq : W '' (S1 : Set (Fin (k0 + k1))) = Set.range y1 := by
      ext z
      simp only [S1, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
        Set.mem_range]
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
        exact ⟨b, by simp [W]⟩
      · rintro ⟨b, rfl⟩
        exact ⟨Fin.natAdd k0 b, ⟨b, rfl⟩, by simp [W]⟩
    rw [heq]
    exact span_eq_of_originRegularSimplex hk1 hU1_dim hy1_mem hy1_norm hy1_inner
  have hS01_inner : ∀ i ∈ S0, ∀ j ∈ S1, ⟪W i, W j⟫_ℝ = 0 := by
    intro i hi j hj
    rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨b, _, rfl⟩
    simp only [W, Fin.addCases_left, Fin.addCases_right]
    exact hU01_ortho.inner_eq (hy0_mem a) (hy1_mem b)
  have hW_inner_ge : ∀ i j : Fin (k0 + k1), i ≠ j → -1 ≤ ⟪W i, W j⟫_ℝ := by
    intro i j _
    have habs : |⟪W i, W j⟫_ℝ| ≤ 1 := by
      simpa [hW_cfg i, hW_cfg j] using abs_real_inner_le_norm (W i) (W j)
    exact (abs_le.mp habs).1
  have hS0_inner_gt : ∀ i ∈ S0, ∀ j ∈ S0, i ≠ j → -1 < ⟪W i, W j⟫_ℝ := by
    intro i hi j hj hij
    rw [hS0_simp.2.2 i hi j hj hij, hS0_card]
    have hm1 : (2 : ℝ) ≤ ((k0 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k0 - 1)
    have hinv : ((k0 - 1 : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hm1
    linarith
  exact ⟨W, S0, S1, hW_code, hS01_disj, hS01_cov, hS0_card, hS1_card, hS0_simp, hS1_simp,
    hspan_S0, hspan_S1, hS01_inner, hW_inner_ge, hS0_inner_gt⟩

/-! ### 2. Small-Dimension Examples (`n = 2d`, `(3, 5)`, and `(4, 6)`) -/

/-- For every `d ≥ 2`, the `2d`-vertex cross-polytope configuration `{± e_i}_{i < d}` is both a
low-entropy softmax code (with parameter `p = 2`) and a high-entropy softmax code (with parameter
`p = 2`). -/
theorem crossPolytopeCode_low_and_high_entropy {d : ℕ} (hd : 2 ≤ d) :
    IsLowEntropySoftmaxCode 2 (InnerProductGeometry.crossPolytopeCode d) ∧
      IsHighEntropySoftmaxCode 2 (InnerProductGeometry.crossPolytopeCode d) := by
  classical
  let W := InnerProductGeometry.crossPolytopeCode d
  have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode d
  have hW_cfg : IsSphericalConfig W := fun j ↦ hcp.norm_eq_one j
  have hW_inner : ∀ i j : Fin (2 * d), i ≠ j → ⟪W i, W j⟫_ℝ ≤ 0 := by
    intro i j hij
    have h := hcp.inner_le_cos hij
    rwa [Real.cos_pi_div_two] at h
  have hW_code : IsSoftmaxCode W :=
    isSoftmaxCode_of_sphericalMaxInner_eq_zero hd (by omega) le_rfl hW_cfg hW_inner
  let pair : Fin d → Finset (Fin (2 * d)) :=
    fun m ↦ {⟨m.1, by omega⟩, ⟨m.1 + d, by omega⟩}
  have hpair_ne : ∀ m : Fin d, (⟨m.1, by omega⟩ : Fin (2 * d)) ≠ ⟨m.1 + d, by omega⟩ := by
    intro m h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hpair_card : ∀ m : Fin d, (pair m).card = 2 := fun m ↦ Finset.card_pair (hpair_ne m)
  have hW_pos_val : ∀ m : Fin d, W ⟨m.1, by omega⟩ = EuclideanSpace.single m (1 : ℝ) := by
    intro m
    simp [W, InnerProductGeometry.crossPolytopeCode_def, m.2]
  have hW_neg_val : ∀ m : Fin d, W ⟨m.1 + d, by omega⟩ = -EuclideanSpace.single m (1 : ℝ) := by
    intro m
    have hnot : ¬ (m.1 + d < d) := by omega
    simp [W, InnerProductGeometry.crossPolytopeCode_def, hnot]
  have hpair_simp : ∀ m : Fin d, IsOriginRegularSimplex (pair m) W := by
    intro m
    rw [isOriginRegularSimplex_def, hpair_card m]
    refine ⟨le_rfl, fun k _ ↦ hW_cfg k, fun i hi j hj hij ↦ ?_⟩
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · rw [hW_pos_val, hW_neg_val, inner_neg_right, EuclideanSpace.inner_single_left]
      simp
    · rw [hW_pos_val, hW_neg_val, inner_neg_left, EuclideanSpace.inner_single_left]
      simp
    · exact (hij rfl).elim
  have hpair_span : ∀ m : Fin d,
      Submodule.span ℝ (W '' (pair m : Set (Fin (2 * d)))) =
        Submodule.span ℝ ({EuclideanSpace.single m (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d))) := by
    intro m
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      simp only [pair, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · rw [hW_pos_val]
        exact Submodule.subset_span (Set.mem_singleton _)
      · rw [hW_neg_val]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      rw [← hW_pos_val m]
      exact Submodule.subset_span ⟨⟨m.1, by omega⟩, Finset.mem_coe.mpr (by simp [pair]), rfl⟩
  have hpair_disj : ∀ m₁ m₂ : Fin d, m₁ ≠ m₂ → Disjoint (pair m₁) (pair m₂) := by
    intro m₁ m₂ hm
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
    have hm_val : m₁.1 ≠ m₂.1 := Fin.val_ne_of_ne hm
    rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;>
      have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  have hpair_ortho : ∀ m₁ m₂ : Fin d, m₁ ≠ m₂ →
      Submodule.span ℝ (W '' (pair m₁ : Set (Fin (2 * d)))) ⟂
        Submodule.span ℝ (W '' (pair m₂ : Set (Fin (2 * d)))) := by
    intro m₁ m₂ hm
    rw [hpair_span m₁, hpair_span m₂, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    rw [EuclideanSpace.inner_single_left]
    simp [hm]
  have hpair_cov : Finset.univ.biUnion pair = Finset.univ := by
    ext k
    simp only [pair, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, iff_true]
    by_cases hkd : k.1 < d
    · exact ⟨⟨k.1, hkd⟩, Or.inl (Fin.ext rfl)⟩
    · refine ⟨⟨k.1 - d, by omega⟩, Or.inr (Fin.ext ?_)⟩
      dsimp
      omega
  have hspan_top : Submodule.span ℝ (Set.range W) = ⊤ := by
    refine span_eq_top_of_single_mem fun m ↦ ?_
    rw [← hW_pos_val m]
    exact Submodule.subset_span ⟨⟨m.1, by omega⟩, rfl⟩
  let m0 : Fin d := ⟨0, by omega⟩
  refine ⟨⟨hW_code, pair m0, Finset.univ \ pair m0, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset (Finset.subset_univ _), hpair_card m0, hpair_simp m0,
    ?_, ?_, hspan_top⟩,
    ⟨hW_code, d, pair, by omega, hpair_disj, hpair_cov,
      fun m ↦ ⟨Or.inl (hpair_card m), hpair_simp m⟩, hpair_ortho, hspan_top⟩⟩
  · refine ⟨d - 1, fun k ↦ pair ⟨k.1 + 1, by omega⟩, by omega, ?_, ?_, ?_, ?_⟩
    · intro k₁ k₂ hk
      refine hpair_disj _ _ fun h ↦ hk ?_
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨k, hxk⟩
        have hne : (⟨k.1 + 1, by omega⟩ : Fin d) ≠ m0 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [m0] at hv
          omega
        exact fun hxm0 ↦ Finset.disjoint_left.mp (hpair_disj _ _ hne) hxk hxm0
      · intro hxm0
        have hx_cov : x ∈ Finset.univ.biUnion pair := by
          rw [hpair_cov]
          exact Finset.mem_univ x
        rw [Finset.mem_biUnion] at hx_cov
        rcases hx_cov with ⟨m, _, hxm⟩
        have hm_ne : m ≠ m0 := fun h ↦ hxm0 (h ▸ hxm)
        have hm_pos : 1 ≤ m.1 := by
          have : m.1 ≠ 0 := fun h ↦ hm_ne (Fin.ext h)
          omega
        exact ⟨⟨m.1 - 1, by omega⟩, by
          have heq : (⟨m.1 - 1 + 1, by omega⟩ : Fin d) = m := Fin.ext (by dsimp; omega)
          rwa [heq]⟩
    · intro k
      exact ⟨hpair_simp _, hpair_card _⟩
    · intro k₁ k₂ hk
      refine hpair_ortho _ _ fun h ↦ hk ?_
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
  · have hsub_rest : Finset.univ \ pair m0 ⊆ (Finset.univ.erase m0).biUnion pair := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have hx_cov : x ∈ Finset.univ.biUnion pair := by
        rw [hpair_cov]
        exact Finset.mem_univ x
      rw [Finset.mem_biUnion] at hx_cov
      rcases hx_cov with ⟨m, _, hxm⟩
      have hm_ne : m ≠ m0 := fun h ↦ hx.2 (h ▸ hxm)
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ m⟩, hxm⟩
    have hspan_rest_le :
        Submodule.span ℝ (W '' ((Finset.univ \ pair m0 : Finset (Fin (2 * d))) :
          Set (Fin (2 * d)))) ≤
          ⨆ (m) (_ : m ∈ Finset.univ.erase m0),
            Submodule.span ℝ (W '' (pair m : Set (Fin (2 * d)))) := by
      rw [← span_biUnion_eq_iSup_ex]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rest))
    refine Submodule.IsOrtho.mono_right hspan_rest_le ?_
    rw [Submodule.isOrtho_iSup_right]
    intro m
    rw [Submodule.isOrtho_iSup_right]
    intro hm
    exact hpair_ortho m0 m (Finset.ne_of_mem_erase hm).symm

/-- For `(d, n) = (3, 5)`, the triangular bipyramid configuration (an equilateral triangle in a
plane together with two antipodal poles on the orthogonal axis) is simultaneously a low-entropy
softmax code (`p = 3`) and a high-entropy softmax code (`p = 2`). -/
theorem exists_triangularBipyramid_low_and_high_entropy :
    ∃ W : Fin 5 → EuclideanSpace ℝ (Fin 3),
      IsLowEntropySoftmaxCode 3 W ∧ IsHighEntropySoftmaxCode 2 W := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let U0 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({e0, e1} : Set _)
  let U1 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({e2} : Set _)
  have hU0_dim : Module.finrank ℝ U0 = 2 := by
    let f : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e0, e1]
    have hlin : LinearIndependent ℝ f := by
      have hstd := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
      let idx : Fin 2 → Fin 3 := ![0, 1]
      have hidx : Function.Injective idx := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp [idx] at h ⊢
      have heq : f = (EuclideanSpace.basisFun (Fin 3) ℝ) ∘ idx := by
        ext a
        fin_cases a <;> simp [f, idx, e0, e1, EuclideanSpace.basisFun_apply]
      rw [heq]
      exact hstd.comp idx hidx
    have hspan_eq : U0 = Submodule.span ℝ (Set.range f) := by
      dsimp only [U0, f]
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨a, rfl⟩
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
    rw [hspan_eq, finrank_span_eq_card hlin]
    simp
  have hU1_dim : Module.finrank ℝ U1 = 1 :=
    finrank_span_singleton (by simp [e2] : e2 ≠ 0)
  have hU01_ortho : U0 ⟂ U1 := by
    dsimp only [U0, U1]
    rw [Submodule.isOrtho_span]
    rintro x (rfl | rfl) _ rfl <;>
      simp [e0, e1, e2, EuclideanSpace.inner_single_left]
  obtain ⟨W, S0, S1, hW_code, hS01_disj, hS01_cov, hS0_card, hS1_card, hS0_simp, hS1_simp,
    hspan_S0, hspan_S1, _, _, _⟩ :=
    exists_twoBlock_orthogonal_simplices (d := 3) (k0 := 3) (k1 := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) hU0_dim hU1_dim hU01_ortho
  have hS01_ortho : Submodule.span ℝ (W '' (S0 : Set (Fin 5))) ⟂
      Submodule.span ℝ (W '' (S1 : Set (Fin 5))) := by
    rw [hspan_S0, hspan_S1]
    exact hU01_ortho
  have hspan_top : Submodule.span ℝ (Set.range W) = ⊤ := by
    refine span_eq_top_of_single_mem fun m ↦ ?_
    have hU0_le : U0 ≤ Submodule.span ℝ (Set.range W) := by
      rw [← hspan_S0]
      exact Submodule.span_mono (Set.image_subset_range W _)
    have hU1_le : U1 ≤ Submodule.span ℝ (Set.range W) := by
      rw [← hspan_S1]
      exact Submodule.span_mono (Set.image_subset_range W _)
    fin_cases m
    · exact hU0_le (Submodule.subset_span (by simp [e0]))
    · exact hU0_le (Submodule.subset_span (by simp [e1]))
    · exact hU1_le (Submodule.subset_span (by simp [e2]))
  refine ⟨W, ⟨hW_code, S0, S1, hS01_disj, hS01_cov, hS0_card, hS0_simp,
      ⟨1, fun _ ↦ S1, le_rfl, fun a b hab ↦ (hab (Subsingleton.elim a b)).elim,
        by simp, fun _ ↦ ⟨hS1_simp, hS1_card⟩,
        fun a b hab ↦ (hab (Subsingleton.elim a b)).elim⟩,
      hS01_ortho, hspan_top⟩,
    ⟨hW_code, 2, ![S0, S1], by omega, ?_, ?_, ?_, ?_, hspan_top⟩⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hS01_disj
    · exact hS01_disj.symm
    · exact (hab rfl).elim
  · ext k
    have hk : k ∈ S0 ∪ S1 := by
      rw [hS01_cov]
      exact Finset.mem_univ k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases Finset.mem_union.mp hk with hk0 | hk1
    · exact ⟨0, hk0⟩
    · exact ⟨1, hk1⟩
  · intro a
    fin_cases a
    · exact ⟨Or.inr (by simp [hS0_card]), hS0_simp⟩
    · exact ⟨Or.inl hS1_card, hS1_simp⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hS01_ortho
    · exact hS01_ortho.symm
    · exact (hab rfl).elim

/-- For `(d, n) = (4, 6)`, low-entropy and high-entropy softmax codes separate: a regular
tetrahedron in $\mathbb{R}^3$ plus an antipodal pair in the orthogonal complement is low-entropy
(`p = 4`) and not high-entropy for any `p`, while two equilateral triangles in orthogonal planes
form a high-entropy softmax code (`p = 2`) that is not low-entropy for any `p`. -/
theorem exists_dim4_sixPoints_low_vs_high_entropy :
    (∃ W_low : Fin 6 → EuclideanSpace ℝ (Fin 4),
      IsLowEntropySoftmaxCode 4 W_low ∧ ∀ p : ℕ, ¬ IsHighEntropySoftmaxCode p W_low) ∧
    (∃ W_high : Fin 6 → EuclideanSpace ℝ (Fin 4),
      IsHighEntropySoftmaxCode 2 W_high ∧ ∀ p : ℕ, ¬ IsLowEntropySoftmaxCode p W_high) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 2 1
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  constructor
  · let U0 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({e0, e1, e2} : Set _)
    let U1 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({e3} : Set _)
    have hU0_dim : Module.finrank ℝ U0 = 3 := by
      let f : Fin 3 → EuclideanSpace ℝ (Fin 4) := ![e0, e1, e2]
      have hlin : LinearIndependent ℝ f := by
        have hstd := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent
        let idx : Fin 3 → Fin 4 := ![0, 1, 2]
        have hidx : Function.Injective idx := by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp [idx] at h ⊢
        have heq : f = (EuclideanSpace.basisFun (Fin 4) ℝ) ∘ idx := by
          ext a
          fin_cases a <;> simp [f, idx, e0, e1, e2, EuclideanSpace.basisFun_apply]
        rw [heq]
        exact hstd.comp idx hidx
      have hspan_eq : U0 = Submodule.span ℝ (Set.range f) := by
        dsimp only [U0, f]
        congr 1
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨a, rfl⟩
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      rw [hspan_eq, finrank_span_eq_card hlin]
      simp
    have hU1_dim : Module.finrank ℝ U1 = 1 :=
      finrank_span_singleton (by simp [e3] : e3 ≠ 0)
    have hU01_ortho : U0 ⟂ U1 := by
      dsimp only [U0, U1]
      rw [Submodule.isOrtho_span]
      rintro x (rfl | rfl | rfl) _ rfl <;>
        simp [e0, e1, e2, e3, EuclideanSpace.inner_single_left]
    obtain ⟨W_low, S0, S1, hW_code, hS01_disj, hS01_cov, hS0_card, hS1_card, hS0_simp, hS1_simp,
      hspan_S0, hspan_S1, hS01_inner, _, _⟩ :=
      exists_twoBlock_orthogonal_simplices (d := 4) (k0 := 4) (k1 := 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hU0_dim hU1_dim hU01_ortho
    have hS01_ortho : Submodule.span ℝ (W_low '' (S0 : Set (Fin 6))) ⟂
        Submodule.span ℝ (W_low '' (S1 : Set (Fin 6))) := by
      rw [hspan_S0, hspan_S1]
      exact hU01_ortho
    have hspan_top : Submodule.span ℝ (Set.range W_low) = ⊤ := by
      refine span_eq_top_of_single_mem fun m ↦ ?_
      have hU0_le : U0 ≤ Submodule.span ℝ (Set.range W_low) := by
        rw [← hspan_S0]
        exact Submodule.span_mono (Set.image_subset_range W_low _)
      have hU1_le : U1 ≤ Submodule.span ℝ (Set.range W_low) := by
        rw [← hspan_S1]
        exact Submodule.span_mono (Set.image_subset_range W_low _)
      fin_cases m
      · exact hU0_le (Submodule.subset_span (by simp [e0]))
      · exact hU0_le (Submodule.subset_span (by simp [e1]))
      · exact hU0_le (Submodule.subset_span (by simp [e2]))
      · exact hU1_le (Submodule.subset_span (by simp [e3]))
    refine ⟨W_low, ⟨hW_code, S0, S1, hS01_disj, hS01_cov, hS0_card, hS0_simp,
        ⟨1, fun _ ↦ S1, le_rfl, fun a b hab ↦ (hab (Subsingleton.elim a b)).elim,
          by simp, fun _ ↦ ⟨hS1_simp, hS1_card⟩,
          fun a b hab ↦ (hab (Subsingleton.elim a b)).elim⟩,
        hS01_ortho, hspan_top⟩, fun p hhigh ↦ ?_⟩
    obtain ⟨_, l, S, _, _, hcov, hcard_simp, _, _⟩ := hhigh
    obtain ⟨k4, hk4_S1⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
    have hk4_cov : k4 ∈ Finset.univ.biUnion S := by
      rw [hcov]
      exact Finset.mem_univ k4
    obtain ⟨a4, _, hk4_mem⟩ := Finset.mem_biUnion.mp hk4_cov
    obtain ⟨hp4, hsimp4⟩ := hcard_simp a4
    have hcard4_ge2 : 2 ≤ (S a4).card := hsimp4.1
    have herase4 : 0 < ((S a4).erase k4).card := by
      rw [Finset.card_erase_of_mem hk4_mem]
      omega
    obtain ⟨j4, hj4_mem⟩ := Finset.card_pos.mp herase4
    obtain ⟨hj4_ne, hj4_in⟩ := Finset.mem_erase.mp hj4_mem
    have hinner4 := hsimp4.2.2 k4 hk4_mem j4 hj4_in hj4_ne.symm
    have hcard4_eq2 : (S a4).card = 2 := by
      have hm1_pos : (0 : ℝ) < (((S a4).card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj4_cov : j4 ∈ S0 ∪ S1 := by
        rw [hS01_cov]
        exact Finset.mem_univ j4
      rcases Finset.mem_union.mp hj4_cov with hj4_S0 | hj4_S1
      · have h0 : ⟪W_low k4, W_low j4⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hS01_inner j4 hj4_S0 k4 hk4_S1
        rw [h0] at hinner4
        linarith [inv_pos.mpr hm1_pos]
      · have h1 := hS1_simp.2.2 k4 hk4_S1 j4 hj4_S1 hj4_ne.symm
        rw [h1, hS1_card] at hinner4
        have hinv_eq : (((S a4).card - 1 : ℕ) : ℝ) = ((2 - 1 : ℕ) : ℝ) :=
          inv_injective (by linarith)
        have : (S a4).card - 1 = 2 - 1 := by exact_mod_cast hinv_eq
        omega
    obtain ⟨k0, hk0_S0⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
    have hk0_cov : k0 ∈ Finset.univ.biUnion S := by
      rw [hcov]
      exact Finset.mem_univ k0
    obtain ⟨a0, _, hk0_mem⟩ := Finset.mem_biUnion.mp hk0_cov
    obtain ⟨hp0, hsimp0⟩ := hcard_simp a0
    have hcard0_ge2 : 2 ≤ (S a0).card := hsimp0.1
    have herase0 : 0 < ((S a0).erase k0).card := by
      rw [Finset.card_erase_of_mem hk0_mem]
      omega
    obtain ⟨j0, hj0_mem⟩ := Finset.card_pos.mp herase0
    obtain ⟨hj0_ne, hj0_in⟩ := Finset.mem_erase.mp hj0_mem
    have hinner0 := hsimp0.2.2 k0 hk0_mem j0 hj0_in hj0_ne.symm
    have hcard0_eq4 : (S a0).card = 4 := by
      have hm1_pos : (0 : ℝ) < (((S a0).card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj0_cov : j0 ∈ S0 ∪ S1 := by
        rw [hS01_cov]
        exact Finset.mem_univ j0
      rcases Finset.mem_union.mp hj0_cov with hj0_S0 | hj0_S1
      · have h1 := hS0_simp.2.2 k0 hk0_S0 j0 hj0_S0 hj0_ne.symm
        rw [h1, hS0_card] at hinner0
        have hinv_eq : (((S a0).card - 1 : ℕ) : ℝ) = ((4 - 1 : ℕ) : ℝ) :=
          inv_injective (by linarith)
        have : (S a0).card - 1 = 4 - 1 := by exact_mod_cast hinv_eq
        omega
      · have h0 : ⟪W_low k0, W_low j0⟫_ℝ = 0 := hS01_inner k0 hk0_S0 j0 hj0_S1
        rw [h0] at hinner0
        linarith [inv_pos.mpr hm1_pos]
    omega
  · let U0 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({e0, e1} : Set _)
    let U1 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ ({e2, e3} : Set _)
    have hU0_dim : Module.finrank ℝ U0 = 2 := by
      let f : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![e0, e1]
      have hlin : LinearIndependent ℝ f := by
        have hstd := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent
        let idx : Fin 2 → Fin 4 := ![0, 1]
        have hidx : Function.Injective idx := by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp [idx] at h ⊢
        have heq : f = (EuclideanSpace.basisFun (Fin 4) ℝ) ∘ idx := by
          ext a
          fin_cases a <;> simp [f, idx, e0, e1, EuclideanSpace.basisFun_apply]
        rw [heq]
        exact hstd.comp idx hidx
      have hspan_eq : U0 = Submodule.span ℝ (Set.range f) := by
        dsimp only [U0, f]
        congr 1
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨a, rfl⟩
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [hspan_eq, finrank_span_eq_card hlin]
      simp
    have hU1_dim : Module.finrank ℝ U1 = 2 := by
      let f : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![e2, e3]
      have hlin : LinearIndependent ℝ f := by
        have hstd := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent
        let idx : Fin 2 → Fin 4 := ![2, 3]
        have hidx : Function.Injective idx := by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp [idx] at h ⊢
        have heq : f = (EuclideanSpace.basisFun (Fin 4) ℝ) ∘ idx := by
          ext a
          fin_cases a <;> simp [f, idx, e2, e3, EuclideanSpace.basisFun_apply]
        rw [heq]
        exact hstd.comp idx hidx
      have hspan_eq : U1 = Submodule.span ℝ (Set.range f) := by
        dsimp only [U1, f]
        congr 1
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨a, rfl⟩
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
      rw [hspan_eq, finrank_span_eq_card hlin]
      simp
    have hU01_ortho : U0 ⟂ U1 := by
      dsimp only [U0, U1]
      rw [Submodule.isOrtho_span]
      rintro x (rfl | rfl) y (rfl | rfl) <;>
        simp [e0, e1, e2, e3, EuclideanSpace.inner_single_left]
    obtain ⟨W_high, S0, S1, hW_code, hS01_disj, hS01_cov, hS0_card, hS1_card, hS0_simp, hS1_simp,
      hspan_S0, hspan_S1, hS01_inner, _, hS0_inner_gt⟩ :=
      exists_twoBlock_orthogonal_simplices (d := 4) (k0 := 3) (k1 := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega) hU0_dim hU1_dim hU01_ortho
    have hS01_ortho : Submodule.span ℝ (W_high '' (S0 : Set (Fin 6))) ⟂
        Submodule.span ℝ (W_high '' (S1 : Set (Fin 6))) := by
      rw [hspan_S0, hspan_S1]
      exact hU01_ortho
    have hspan_top : Submodule.span ℝ (Set.range W_high) = ⊤ := by
      refine span_eq_top_of_single_mem fun m ↦ ?_
      have hU0_le : U0 ≤ Submodule.span ℝ (Set.range W_high) := by
        rw [← hspan_S0]
        exact Submodule.span_mono (Set.image_subset_range W_high _)
      have hU1_le : U1 ≤ Submodule.span ℝ (Set.range W_high) := by
        rw [← hspan_S1]
        exact Submodule.span_mono (Set.image_subset_range W_high _)
      fin_cases m
      · exact hU0_le (Submodule.subset_span (by simp [e0]))
      · exact hU0_le (Submodule.subset_span (by simp [e1]))
      · exact hU1_le (Submodule.subset_span (by simp [e2]))
      · exact hU1_le (Submodule.subset_span (by simp [e3]))
    refine ⟨W_high, ⟨hW_code, 2, ![S0, S1], by omega, ?_, ?_, ?_, ?_, hspan_top⟩,
      fun p hlow ↦ ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact hS01_disj
      · exact hS01_disj.symm
      · exact (hab rfl).elim
    · ext k
      have hk : k ∈ S0 ∪ S1 := by
        rw [hS01_cov]
        exact Finset.mem_univ k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases Finset.mem_union.mp hk with hk0 | hk1
      · exact ⟨0, hk0⟩
      · exact ⟨1, hk1⟩
    · intro a
      fin_cases a
      · exact ⟨Or.inr (by simp [hS0_card]), hS0_simp⟩
      · exact ⟨Or.inr (by simp [hS1_card]), hS1_simp⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact hS01_ortho
      · exact hS01_ortho.symm
      · exact (hab rfl).elim
    · obtain ⟨_, _, S_orth, _, _, _, _, horth, _, _⟩ := hlow
      obtain ⟨r, P, hr, _, _, hP_simp, _⟩ := horth
      obtain ⟨hsimp0, hcard0⟩ := hP_simp ⟨0, by omega⟩
      obtain ⟨i, j, hij, hP0_eq⟩ := Finset.card_eq_two.mp hcard0
      have hinner := hsimp0.2.2 i (by simp [hP0_eq]) j (by simp [hP0_eq]) hij
      rw [hcard0] at hinner
      norm_num at hinner
      have hi_cov : i ∈ S0 ∪ S1 := by
        rw [hS01_cov]
        exact Finset.mem_univ i
      have hj_cov : j ∈ S0 ∪ S1 := by
        rw [hS01_cov]
        exact Finset.mem_univ j
      rcases Finset.mem_union.mp hi_cov with hi0 | hi1 <;>
        rcases Finset.mem_union.mp hj_cov with hj0 | hj1
      · have hgt := hS0_inner_gt i hi0 j hj0 hij
        linarith
      · have h0 := hS01_inner i hi0 j hj1
        linarith
      · have h0 := hS01_inner j hj0 i hi1
        rw [real_inner_comm] at h0
        linarith
      · have h1 := hS1_simp.2.2 i hi1 j hj1 hij
        rw [hS1_card] at h1
        norm_num at h1
        linarith

end

end Papers.arxiv_2603_20587
