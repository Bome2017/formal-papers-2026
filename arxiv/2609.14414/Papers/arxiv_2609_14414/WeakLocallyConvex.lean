module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.Defs
public import PaperLib.Topology.Cardinal.ProductSuslin
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Locally Convex Spaces in the Weak Topology and Arhangel'skii Factorization

This module establishes the topological properties of Cartesian powers $\mathbb{R}^\Gamma$, dense
linear subspaces of $\mathbb{R}^\Gamma$, locally convex spaces in their weak topology
`WeakSpace ℝ L`, and dense linear subspaces of weak* dual spaces `WeakDual ℝ E`:

1. **Perfect $\kappa$-normality and $C$-, $C^*$-, and $G_\delta$-density equivalence on
   $\mathbb{R}^\Gamma$**: every power $\mathbb{R}^\Gamma$ is perfectly $\kappa$-normal (using Zorn's
   lemma on open basic boxes and the Suslin property `TopologicalSpace.hasSuslinProperty_pi_real`),
   perfect $\kappa$-normality passes to dense topological embeddings, $G_\delta$-dense subsets of
   perfectly $\kappa$-normal spaces are $C$-embedded, $C^*$-embedded dense subsets of dense linear
   subspaces of $\mathbb{R}^\Gamma$ are $G_\delta$-dense, and Arhangel'skii's dense countable-factor
   factorization holds for continuous functions on dense subsets of $\mathbb{R}^\Gamma$.
2. **Locally convex spaces in the weak topology**: any Hausdorff locally convex space $L$ in the
   weak topology `WeakSpace ℝ L` linearly embeds as a dense subspace of $\mathbb{R}^\Gamma$ via a
   Hamel basis of `StrongDual ℝ L`, is perfectly $\kappa$-normal, satisfies the equivalence of
   $C^*$-embedding, $C$-embedding, and $G_\delta$-density for dense subsets, and admits countable
   factorization through sequences in `StrongDual ℝ L`.
3. **Weak* dual subspaces**: every separating-dual space $E$ induces a dense linear embedding of
   `WeakDual ℝ E` into $\mathbb{R}^\Gamma$ via a Hamel basis of $E$, yielding perfect
   $\kappa$-normality, the 3-way $C^*$-, $C$-, and $G_\delta$-density equivalence, and countable
   functional factorization for dense linear subspaces `S : Submodule ℝ (WeakDual ℝ E)`.

## Main declarations

- `Papers.arxiv_2609_14414.isPerfectlyKappaNormal_pi_real`,
  `Papers.arxiv_2609_14414.IsPerfectlyKappaNormal.of_dense_isEmbedding`,
  `Papers.arxiv_2609_14414.dense_subspace_cStarEmbedded_implies_gDeltaDense`,
  `Papers.arxiv_2609_14414.gDeltaDense_implies_cEmbedded_of_perfectlyKappaNormal`,
  `Papers.arxiv_2609_14414.tfae_dense_in_dense_linearSubspace_pi_real`,
  `Papers.arxiv_2609_14414.exists_countable_factor_dense_pi_real`.
- `Papers.arxiv_2609_14414.weakSpaceHamelMap`,
  `Papers.arxiv_2609_14414.weakSpace_dense_linear_embedding_pi_real`,
  `Papers.arxiv_2609_14414.isPerfectlyKappaNormal_weakSpace`,
  `Papers.arxiv_2609_14414.tfae_dense_weakSpace_embeddings`,
  `Papers.arxiv_2609_14414.exists_countable_factor_dense_weakSpace`,
  `Papers.arxiv_2609_14414.exists_countable_factor_weakSpace`.
- `Papers.arxiv_2609_14414.weakDualHamelMap`,
  `Papers.arxiv_2609_14414.weakDual_dense_linear_embedding_pi_real`,
  `Papers.arxiv_2609_14414.isPerfectlyKappaNormal_dense_submodule_weakDual`,
  `Papers.arxiv_2609_14414.tfae_dense_in_dense_submodule_weakDual`,
  `Papers.arxiv_2609_14414.exists_countable_factor_dense_in_dense_submodule_weakDual`.

## Source correspondence

- `gums-en-corrected.tex` (§3, `L892-950`, `arXiv:2609.14414v2`):
  - : `weakSpace_dense_linear_embedding_pi_real`.
  - : `isPerfectlyKappaNormal_weakSpace`.
  - : `tfae_dense_weakSpace_embeddings`.
  - : `exists_countable_factor_dense_weakSpace`.
  - : `exists_countable_factor_weakSpace`.
-/

public section

namespace Papers.arxiv_2609_14414

open Filter Function Set TopologicalSpace
open scoped Topology BoundedContinuousFunction

/-! ### 1. Perfect $\kappa$-normality and dense factorization on $\mathbb{R}^\Gamma$ -/

section RealPowers

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private def IsPiBox {Γ : Type*} (B : Set (Γ → ℝ)) : Prop :=
  ∃ (F : Finset Γ) (a b : Γ → ℝ), (∀ i ∈ F, a i < b i) ∧
    B = (F : Set Γ).pi fun i ↦ Set.Ioo (a i) (b i)

private lemma isOpen_of_isPiBox {Γ : Type*} {B : Set (Γ → ℝ)} (hB : IsPiBox B) :
    IsOpen B := by
  rcases hB with ⟨F, a, b, -, rfl⟩
  exact isOpen_set_pi F.finite_toSet fun _ _ ↦ isOpen_Ioo

private lemma nonempty_of_isPiBox {Γ : Type*} {B : Set (Γ → ℝ)} (hB : IsPiBox B) :
    B.Nonempty := by
  classical
  rcases hB with ⟨F, a, b, hlt, rfl⟩
  refine ⟨fun i ↦ if i ∈ F then (a i + b i) / 2 else 0, fun i hi ↦ ?_⟩
  have hiF : i ∈ F := Finset.mem_coe.mp hi
  have hi_lt : a i < b i := hlt i hiF
  simp only [hiF, ↓reduceIte, mem_Ioo]
  exact ⟨by linarith, by linarith⟩

private lemma exists_isPiBox_subset {Γ : Type*} {W : Set (Γ → ℝ)} (hW : IsOpen W)
    {x : Γ → ℝ} (hx : x ∈ W) :
    ∃ B : Set (Γ → ℝ), IsPiBox B ∧ x ∈ B ∧ B ⊆ W := by
  classical
  obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hW x hx
  have hex : ∀ i ∈ F, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (x i) ε ⊆ u i := fun i hi ↦
    Metric.isOpen_iff.mp (hFu i hi).1 (x i) (hFu i hi).2
  choose ε hε_pos hε_sub using hex
  let a : Γ → ℝ := fun i ↦ if hi : i ∈ F then x i - ε i hi else 0
  let b : Γ → ℝ := fun i ↦ if hi : i ∈ F then x i + ε i hi else 1
  refine ⟨(F : Set Γ).pi fun i ↦ Set.Ioo (a i) (b i), ⟨F, a, b, fun i hi ↦ ?_, rfl⟩,
    fun i hi ↦ ?_, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  · simp only [a, b, hi, ↓reduceDIte]
    linarith [hε_pos i hi]
  · have hiF : i ∈ F := Finset.mem_coe.mp hi
    simp only [a, b, hiF, ↓reduceDIte, mem_Ioo]
    exact ⟨by linarith [hε_pos i hiF], by linarith [hε_pos i hiF]⟩
  · have hyi : y i ∈ Set.Ioo (a i) (b i) := hy i hi
    have hiF : i ∈ F := Finset.mem_coe.mp hi
    simp only [a, b, hiF, ↓reduceDIte, mem_Ioo] at hyi
    refine hε_sub i hiF ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hyi.2], by linarith [hyi.1]⟩

private lemma exists_maximal_isPiBox_family {Γ : Type*} (U : Set (Γ → ℝ)) (hU : IsOpen U) :
    ∃ ℬ : Set (Set (Γ → ℝ)),
      ℬ.Countable ∧
      (∀ B ∈ ℬ, IsPiBox B ∧ B ⊆ U) ∧
      ℬ.PairwiseDisjoint id ∧
      U ⊆ closure (⋃₀ ℬ) := by
  let ℱ : Set (Set (Set (Γ → ℝ))) :=
    {ℬ | (∀ B ∈ ℬ, IsPiBox B ∧ B ⊆ U) ∧ ℬ.PairwiseDisjoint id}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → ∃ ub ∈ ℱ, ∀ ℬ ∈ C, ℬ ⊆ ub := by
    intro C hCF hCc
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun ℬ hℬ ↦ subset_sUnion_of_mem hℬ⟩
    · rintro B ⟨ℬ, hℬC, hB⟩
      exact (hCF hℬC).1 B hB
    · rintro B₁ ⟨ℬ₁, hℬ₁C, hB₁⟩ B₂ ⟨ℬ₂, hℬ₂C, hB₂⟩ hne
      rcases hCc.total hℬ₁C hℬ₂C with h12 | h21
      · exact (hCF hℬ₂C).2 (h12 hB₁) hB₂ hne
      · exact (hCF hℬ₁C).2 hB₁ (h21 hB₂) hne
  obtain ⟨ℬ, hℬF, hmax⟩ := zorn_subset ℱ hchain
  have hcell : IsCellularFamily ℬ := by
    refine isCellularFamily_iff.mpr ⟨fun B hB ↦ ?_, hℬF.2⟩
    exact ⟨isOpen_of_isPiBox (hℬF.1 B hB).1, nonempty_of_isPiBox (hℬF.1 B hB).1⟩
  have hcnt : ℬ.Countable :=
    (TopologicalSpace.hasSuslinProperty_pi_real Γ).countable_of_isCellularFamily hcell
  refine ⟨ℬ, hcnt, hℬF.1, hℬF.2, fun x hxU ↦ ?_⟩
  rw [mem_closure_iff]
  intro W hWo hxW
  obtain ⟨B₀, hB₀_box, hxB₀, hB₀_sub⟩ := exists_isPiBox_subset (hWo.inter hU) ⟨hxW, hxU⟩
  by_cases hdisj : ∀ B ∈ ℬ, Disjoint B₀ B
  · have hmem_F : insert B₀ ℬ ∈ ℱ := by
      refine ⟨?_, ?_⟩
      · rintro B (rfl | hB)
        · exact ⟨hB₀_box, hB₀_sub.trans inter_subset_right⟩
        · exact hℬF.1 B hB
      · refine hℬF.2.insert fun B hB _ ↦ ?_
        exact hdisj B hB
    have hsub : insert B₀ ℬ ⊆ ℬ := hmax hmem_F (subset_insert B₀ ℬ)
    have hB₀_mem : B₀ ∈ ℬ := hsub (mem_insert B₀ ℬ)
    exact ⟨x, hxW, mem_sUnion.mpr ⟨B₀, hB₀_mem, hxB₀⟩⟩
  · push Not at hdisj
    obtain ⟨B, hB, hnot⟩ := hdisj
    obtain ⟨y, hyB₀, hyB⟩ := not_disjoint_iff.mp hnot
    exact ⟨y, (hB₀_sub hyB₀).1, mem_sUnion.mpr ⟨B, hB, hyB⟩⟩

private lemma exists_countable_pi_box_cover {Γ : Type*} (U : Set (Γ → ℝ)) (hU : IsOpen U) :
    ∃ (S : Set Γ) (V₀ : Set (S → ℝ)),
      S.Countable ∧
      IsOpen V₀ ∧
      (fun x : Γ → ℝ ↦ fun i : S ↦ x i.1) ⁻¹' V₀ ⊆ U ∧
      U ⊆ closure ((fun x : Γ → ℝ ↦ fun i : S ↦ x i.1) ⁻¹' V₀) := by
  classical
  obtain ⟨ℬ, hℬ_cnt, hℬ_box, -, hU_cl⟩ := exists_maximal_isPiBox_family U hU
  have hex : ∀ B : ℬ, ∃ (F : Finset Γ) (a b : Γ → ℝ), (∀ i ∈ F, a i < b i) ∧
      B.1 = (F : Set Γ).pi fun i ↦ Set.Ioo (a i) (b i) :=
    fun B ↦ (hℬ_box B.1 B.2).1
  choose F a b hlt hBeq using hex
  let S : Set Γ := ⋃ B : ℬ, (F B : Set Γ)
  have : Countable ℬ := hℬ_cnt.to_subtype
  have hS_cnt : S.Countable := countable_iUnion fun B ↦ (F B).countable_toSet
  let πS : (Γ → ℝ) → (S → ℝ) := fun x i ↦ x i.1
  let B₀ : ℬ → Set (S → ℝ) := fun B ↦
    ((F B).subtype (· ∈ S) : Set S).pi fun i ↦ Set.Ioo (a B i.1) (b B i.1)
  have hB₀_open : ∀ B : ℬ, IsOpen (B₀ B) := fun B ↦
    isOpen_set_pi ((F B).subtype (· ∈ S)).finite_toSet fun _ _ ↦ isOpen_Ioo
  have hB₀_pre : ∀ B : ℬ, πS ⁻¹' (B₀ B) = B.1 := fun B ↦ by
    ext x
    rw [hBeq B]
    simp only [mem_preimage, B₀, Set.mem_pi, Finset.mem_coe, Finset.mem_subtype, πS]
    refine ⟨fun h i hi ↦ h ⟨i, mem_iUnion.mpr ⟨B, hi⟩⟩ hi, fun h i hi ↦ h i.1 hi⟩
  let V₀ : Set (S → ℝ) := ⋃ B : ℬ, B₀ B
  have hV₀_open : IsOpen V₀ := isOpen_iUnion hB₀_open
  have hV₀_pre : πS ⁻¹' V₀ = ⋃₀ ℬ := by
    rw [preimage_iUnion, sUnion_eq_iUnion]
    exact iUnion_congr hB₀_pre
  refine ⟨S, V₀, hS_cnt, hV₀_open, ?_, ?_⟩
  · rw [hV₀_pre]
    rintro x ⟨B, hB, hxB⟩
    exact (hℬ_box B hB).2 hxB
  · rw [hV₀_pre]
    exact hU_cl

private lemma closure_preimage_proj_eq {Γ : Type*} (S : Set Γ) (V₀ : Set (S → ℝ)) :
    closure ((fun x : Γ → ℝ ↦ fun i : S ↦ x i.1) ⁻¹' V₀) =
      (fun x : Γ → ℝ ↦ fun i : S ↦ x i.1) ⁻¹' (closure V₀) := by
  classical
  let πS : (Γ → ℝ) → (S → ℝ) := fun x i ↦ x i.1
  have hπ_cont : Continuous πS := continuous_pi fun i ↦ continuous_apply i.1
  refine Subset.antisymm (hπ_cont.closure_preimage_subset V₀) fun x hx ↦ ?_
  rw [mem_closure_iff]
  intro W hWo hxW
  obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hWo x hxW
  let W₀ : Set (S → ℝ) := ((F.subtype (· ∈ S)) : Set S).pi fun i ↦ u i.1
  have hW₀_open : IsOpen W₀ :=
    isOpen_set_pi (F.subtype (· ∈ S)).finite_toSet fun i hi ↦
      (hFu i.1 (Finset.mem_subtype.mp (Finset.mem_coe.mp hi))).1
  have hxW₀ : πS x ∈ W₀ := fun i hi ↦
    (hFu i.1 (Finset.mem_subtype.mp (Finset.mem_coe.mp hi))).2
  obtain ⟨y, hyW₀, hyV₀⟩ := mem_closure_iff.mp hx W₀ hW₀_open hxW₀
  let x' : Γ → ℝ := fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else x i
  have hx'W : x' ∈ W := hsub fun i hi ↦ by
    dsimp only [x']
    split_ifs with hiS
    · exact hyW₀ ⟨i, hiS⟩ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hi))
    · exact (hFu i hi).2
  have hx'V : x' ∈ πS ⁻¹' V₀ := by
    have hπx' : πS x' = y := funext fun ⟨i, hi⟩ ↦ by simp [πS, x', hi]
    rwa [mem_preimage, hπx']
  exact ⟨x', hx'W, hx'V⟩

/-- Every Cartesian product $\mathbb{R}^\Gamma$ is perfectly $\kappa$-normal. -/
theorem isPerfectlyKappaNormal_pi_real (Γ : Type*) : IsPerfectlyKappaNormal (Γ → ℝ) := by
  rw [isPerfectlyKappaNormal_iff]
  intro U hU
  obtain ⟨S, V₀, hS_cnt, _, hpre_sub, hU_cl⟩ := exists_countable_pi_box_cover U hU
  let πS : (Γ → ℝ) → (S → ℝ) := fun x i ↦ x i.1
  have hπ_cont : Continuous πS := continuous_pi fun i ↦ continuous_apply i.1
  have hcl_eq : closure U = πS ⁻¹' (closure V₀) := by
    have h1 : closure U = closure (πS ⁻¹' V₀) :=
      Subset.antisymm (closure_minimal hU_cl isClosed_closure) (closure_mono hpre_sub)
    rw [h1, closure_preimage_proj_eq]
  have : Countable S := hS_cnt.to_subtype
  let : PseudoMetricSpace (S → ℝ) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (S → ℝ)
  have hcl_zero : closure V₀ ∈ TopologicalSpace.zeroSets (S → ℝ) :=
    IsClosed.mem_zeroSets isClosed_closure
  obtain ⟨f₀, hf₀⟩ := mem_zeroSets_iff.mp hcl_zero
  refine mem_zeroSets_iff.mpr ⟨f₀.comp ⟨πS, hπ_cont⟩, ?_⟩
  ext x
  simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    hcl_eq, mem_preimage]
  rw [← hf₀]
  rfl

/-- Perfect $\kappa$-normality is inherited by any space admitting a dense topological embedding
into a perfectly $\kappa$-normal space. -/
theorem IsPerfectlyKappaNormal.of_dense_isEmbedding {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (hW : IsPerfectlyKappaNormal W) {e : Z → W}
    (he : Topology.IsEmbedding e) (hdense : DenseRange e) :
    IsPerfectlyKappaNormal Z := by
  rw [isPerfectlyKappaNormal_iff]
  intro U hUo
  obtain ⟨V, hVo, heV⟩ := he.isInducing.isOpen_iff.mp hUo
  have hcl_eq : closure U = e ⁻¹' (closure V) := by
    refine Subset.antisymm (closure_minimal ?_ (isClosed_closure.preimage he.continuous)) ?_
    · rw [← heV]
      exact preimage_mono subset_closure
    · intro z hz
      rw [mem_closure_iff]
      intro O hOo hzO
      obtain ⟨O', hO'o, heO'⟩ := he.isInducing.isOpen_iff.mp hOo
      have hzO' : e z ∈ O' := by change z ∈ e ⁻¹' O'; rw [heO']; exact hzO
      obtain ⟨w, hwO', hwV⟩ := mem_closure_iff.mp hz O' hO'o hzO'
      obtain ⟨_, ⟨hw'O', hw'V⟩, z', rfl⟩ :=
        hdense.inter_open_nonempty (O' ∩ V) (hO'o.inter hVo) ⟨w, hwO', hwV⟩
      exact ⟨z', by rw [← heO']; exact hw'O', by rw [← heV]; exact hw'V⟩
  obtain ⟨g, hg⟩ := mem_zeroSets_iff.mp ((isPerfectlyKappaNormal_iff.mp hW) V hVo)
  refine mem_zeroSets_iff.mpr ⟨g.comp ⟨e, he.continuous⟩, ?_⟩
  ext z
  simp only [ContinuousMap.mem_zeroSet_iff, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    hcl_eq, mem_preimage]
  rw [← hg]
  rfl

private lemma homeomorph_isGδDense_image_iff {Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (e : Z ≃ₜ W) {A : Set Z} :
    IsGδDense (e '' A) ↔ IsGδDense A := by
  rw [isGδDense_iff, isGδDense_iff]
  refine ⟨fun h G hG hGne ↦ ?_, fun h G hG hGne ↦ ?_⟩
  · obtain ⟨y, ⟨z, hzA, rfl⟩, hyG⟩ :=
      h (e.symm ⁻¹' G) (hG.preimage e.symm.continuous)
        (let ⟨z, hz⟩ := hGne; ⟨e z, by simpa using hz⟩)
    exact ⟨z, hzA, by simpa using hyG⟩
  · obtain ⟨z, hzA, hzG⟩ :=
      h (e ⁻¹' G) (hG.preimage e.continuous) (let ⟨w, hw⟩ := hGne; ⟨e.symm w, by simpa using hw⟩)
    exact ⟨e z, mem_image_of_mem e hzA, hzG⟩

private lemma exists_pi_box_metric_around {Γ : Type*} {W : Set (Γ → ℝ)} (hW : IsOpen W)
    {z : Γ → ℝ} (hz : z ∈ W) :
    ∃ (F : Finset Γ) (r : ℝ), 0 < r ∧ ∀ x : Γ → ℝ, (∀ i ∈ F, |x i - z i| < r) → x ∈ W := by
  classical
  obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hW z hz
  have hex : ∀ i ∈ F, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (z i) ε ⊆ u i := fun i hi ↦
    Metric.isOpen_iff.mp (hFu i hi).1 (z i) (hFu i hi).2
  choose ε hε_pos hε_sub using hex
  by_cases hF : F.Nonempty
  · let r : ℝ := F.inf' hF fun i ↦ if hi : i ∈ F then ε i hi else 1
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      simp only [hi, ↓reduceDIte]
      exact hε_pos i hi
    refine ⟨F, r, hr_pos, fun x hx ↦ hsub fun i hi ↦ hε_sub i hi ?_⟩
    have hle : r ≤ ε i hi := by
      have h1 : r ≤ if hi' : i ∈ F then ε i hi' else 1 :=
        Finset.inf'_le (f := fun j ↦ if hj : j ∈ F then ε j hj else 1) hi
      split_ifs at h1 with hi'
      · exact h1
      · exact False.elim (hi' hi)
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hx i hi).trans_le hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    exact ⟨∅, 1, zero_lt_one, fun _ _ ↦ hsub fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩

/-- Every dense $C^*$-embedded subset of a linear subspace of $\mathbb{R}^\Gamma$ is
$G_\delta$-dense in that subspace. -/
theorem dense_subspace_cStarEmbedded_implies_gDeltaDense {Γ : Type*}
    {L : Submodule ℝ (Γ → ℝ)} {M : Set L} (hM_dense : Dense M)
    (hC : TopologicalSpace.IsCStarEmbedded M) :
    IsGδDense M := by
  classical
  rw [isGδDense_iff]
  intro G hG ⟨z, hzG⟩
  by_contra hdisj
  have hM_disj : ∀ m ∈ M, m ∉ G := fun m hm hg ↦ hdisj ⟨m, hm, hg⟩
  obtain ⟨T, hTo, hTc, rfl⟩ := hG
  let T' : Set (Set L) := insert Set.univ T
  have hT'_ne : T'.Nonempty := ⟨Set.univ, mem_insert _ _⟩
  have hT'_cnt : T'.Countable := hTc.insert Set.univ
  obtain ⟨U, hU_range⟩ := hT'_cnt.exists_eq_range hT'_ne
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    have hmem : U n ∈ T' := hU_range.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hmem with h_eq | hTmem
    · rw [h_eq]; exact isOpen_univ
    · exact hTo _ hTmem
  have hzU : ∀ n : ℕ, z ∈ U n := fun n ↦ by
    have hmem : U n ∈ T' := hU_range.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hmem with h_eq | hTmem
    · rw [h_eq]; trivial
    · exact mem_sInter.mp hzG _ hTmem
  have hU_inter : (⋂ n : ℕ, U n) = ⋂₀ T := by
    ext x
    simp only [mem_iInter, mem_sInter]
    refine ⟨fun hx t ht ↦ ?_, fun hx n ↦ ?_⟩
    · have ht' : t ∈ Set.range U := hU_range ▸ mem_insert_of_mem _ ht
      obtain ⟨n, rfl⟩ := ht'
      exact hx n
    · have hmem : U n ∈ T' := hU_range.symm ▸ mem_range_self n
      rcases mem_insert_iff.mp hmem with h_eq | hTmem
      · rw [h_eq]; trivial
      · exact hx _ hTmem
  have hW_ex : ∀ n : ℕ, ∃ W : Set (Γ → ℝ), IsOpen W ∧ (Subtype.val : L → Γ → ℝ) ⁻¹' W = U n :=
    fun n ↦ isOpen_induced_iff.mp (hU_open n)
  choose W hWo hW_pre using hW_ex
  have hbox_ex : ∀ n : ℕ, ∃ (F : Finset Γ) (r : ℝ), 0 < r ∧
      ∀ x : Γ → ℝ, (∀ i ∈ F, |x i - z.1 i| < r) → x ∈ W n :=
    fun n ↦ exists_pi_box_metric_around (hWo n) (by
      change z ∈ (Subtype.val : L → Γ → ℝ) ⁻¹' W n; rw [hW_pre n]; exact hzU n)
  choose F r hr_pos hFr_sub using hbox_ex
  let φ : ℕ → (Γ → ℝ) → ℝ := fun n x ↦ min 1 (∑ i ∈ F n, |x i - z.1 i| / r n)
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦
    continuous_const.min (continuous_finset_sum'
      (f := fun i (x : Γ → ℝ) ↦ |x i - z.1 i| / r n) fun i _ ↦
        ((continuous_apply (A := fun _ : Γ ↦ ℝ) i).sub continuous_const).abs.div_const (r n))
  have hφ_nonneg : ∀ n x, 0 ≤ φ n x := fun n x ↦
    le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hr_pos n).le)
  have hφ_le_one : ∀ n x, φ n x ≤ 1 := fun n x ↦ min_le_left _ _
  have hφ_z : ∀ n, φ n z.1 = 0 := fun n ↦ by simp [φ]
  have hφ_mem : ∀ n x, φ n x < 1 → x ∈ W n := fun n x hx ↦ by
    have hsum_lt : (∑ i ∈ F n, |x i - z.1 i| / r n) < 1 := by
      rcases min_cases (1 : ℝ) (∑ i ∈ F n, |x i - z.1 i| / r n) with h1 | h2
      · linarith [h1.1]
      · linarith [h2.1]
    refine hFr_sub n x fun i hi ↦ ?_
    have hterm_le : |x i - z.1 i| / r n ≤ ∑ j ∈ F n, |x j - z.1 j| / r n :=
      Finset.single_le_sum (f := fun j ↦ |x j - z.1 j| / r n)
        (fun j _ ↦ div_nonneg (abs_nonneg _) (hr_pos n).le) hi
    exact (div_lt_one (hr_pos n)).mp (hterm_le.trans_lt hsum_lt)
  let h : (Γ → ℝ) → ℝ := fun x ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * φ n x
  have h_summable : ∀ x, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * φ n x) := fun x ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hφ_nonneg n x))
      (fun n ↦ mul_le_of_le_one_right (by positivity) (hφ_le_one n x))
      (summable_geometric_two.comp_injective Nat.succ_injective)
  have h_cont : Continuous h := by
    refine continuous_tsum (fun n ↦ continuous_const.mul (hφ_cont n))
      (summable_geometric_two.comp_injective Nat.succ_injective) fun n x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hφ_nonneg n x))]
    exact mul_le_of_le_one_right (by positivity) (hφ_le_one n x)
  have h_nonneg : ∀ x, 0 ≤ h x := fun x ↦
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hφ_nonneg n x)
  have h_z : h z.1 = 0 := by
    simp only [h, hφ_z, mul_zero, tsum_zero]
  have h_zero_mem : ∀ y : L, h y.1 = 0 → y ∈ ⋂₀ T := fun y hy ↦ by
    rw [← hU_inter, mem_iInter]
    intro n
    rw [← hW_pre n, mem_preimage]
    refine hφ_mem n y.1 ?_
    have hterm : (1 / 2 : ℝ) ^ (n + 1) * φ n y.1 = 0 := by
      have hle : (1 / 2 : ℝ) ^ (n + 1) * φ n y.1 ≤ h y.1 :=
        (h_summable y.1).le_tsum n fun k _ ↦ mul_nonneg (by positivity) (hφ_nonneg k y.1)
      have hge : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * φ n y.1 :=
        mul_nonneg (by positivity) (hφ_nonneg n y.1)
      linarith
    have hφ0 : φ n y.1 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (by positivity)
    linarith
  have hm_ne_zero : ∀ m : M, h m.1.1 ≠ 0 := fun m hm0 ↦ hM_disj m.1 m.2 (h_zero_mem m.1 hm0)
  obtain ⟨m₁, -, hm₁_mem⟩ := hM_dense.inter_open_nonempty Set.univ isOpen_univ ⟨z, Set.mem_univ z⟩
  let m₁L : L := m₁
  have hm₁_pos : 0 < h m₁L.1 := lt_of_le_of_ne (h_nonneg m₁L.1) (Ne.symm (hm_ne_zero ⟨m₁, hm₁_mem⟩))
  let γ : ℝ → L := fun t ↦ (1 - t) • z + t • m₁L
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let g : ℝ → ℝ := fun t ↦ h (γ t).1
  have hg_cont : Continuous g := h_cont.comp (continuous_subtype_val.comp hγ_cont)
  have hg_0 : g 0 = 0 := by simp [g, γ, h_z]
  have hg_1 : 0 < g 1 := by simpa [g, γ] using hm₁_pos
  let Z₀ : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0}
  have hZ₀_closed : IsClosed Z₀ := isClosed_Icc.inter (isClosed_eq hg_cont continuous_const)
  have hZ₀_ne : Z₀.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hg_0⟩
  have hZ₀_bdd : BddAbove Z₀ := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup Z₀
  have ht₀_mem : t₀ ∈ Z₀ := hZ₀_closed.csSup_mem hZ₀_ne hZ₀_bdd
  have ht₀_lt : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ ?_
    have : g 1 = 0 := heq ▸ ht₀_mem.2
    linarith
  have hg_pos_of_gt : ∀ t ∈ Set.Ioc t₀ 1, 0 < g t := fun t ⟨ht_gt, ht_le⟩ ↦ by
    refine lt_of_le_of_ne (h_nonneg (γ t).1) fun h0 ↦ ?_
    have ht_mem : t ∈ Z₀ := ⟨⟨ht₀_mem.1.1.trans ht_gt.le, ht_le⟩, h0.symm⟩
    exact ht_gt.not_ge (le_csSup hZ₀_bdd ht_mem)
  let fM : M →ᵇ ℝ :=
    { toFun := fun m ↦ Real.sin (1 / h m.1.1)
      continuous_toFun := Real.continuous_sin.comp
        (continuous_const.div (h_cont.comp (continuous_subtype_val.comp continuous_subtype_val))
          fun m ↦ hm_ne_zero m)
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]
        have hx := Real.sin_mem_Icc (1 / h x.1.1)
        have hy := Real.sin_mem_Icc (1 / h y.1.1)
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩ }
  obtain ⟨Fext, hFext⟩ := (TopologicalSpace.isCStarEmbedded_iff.mp hC) fM
  have hFext_eq : ∀ x : L, h x.1 ≠ 0 → Fext x = Real.sin (1 / h x.1) := fun x hx0 ↦ by
    have hsin_cont : ContinuousAt (fun y : L ↦ Real.sin (1 / h y.1)) x :=
      Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div (h_cont.comp continuous_subtype_val).continuousAt hx0)
    have h_diff_cont : ContinuousAt (fun y : L ↦ Fext y - Real.sin (1 / h y.1)) x :=
      Fext.continuous.continuousAt.sub hsin_cont
    have : (𝓝[M] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hM_dense x)
    have htend1 : Tendsto (fun y : L ↦ Fext y - Real.sin (1 / h y.1)) (𝓝[M] x)
        (𝓝 (Fext x - Real.sin (1 / h x.1))) :=
      h_diff_cont.continuousWithinAt
    have hconst : ∀ᶠ y in 𝓝[M] x, Fext y - Real.sin (1 / h y.1) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with m hm
      have hval := DFunLike.congr_fun hFext ⟨m, hm⟩
      change Fext m = Real.sin (1 / h m.1) at hval
      simp [hval]
    have htend0 : Tendsto (fun y : L ↦ Fext y - Real.sin (1 / h y.1)) (𝓝[M] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (hconst.mono fun _ hy ↦ hy.symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique htend1 htend0)
  have hFγ_cont : ContinuousAt (fun t : ℝ ↦ Fext (γ t)) t₀ :=
    Fext.continuous.continuousAt.comp hγ_cont.continuousAt
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hFγ_cont (1 / 2 : ℝ) (by norm_num)
  let t₁ : ℝ := min 1 (t₀ + δ / 2)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have ht₁_le : t₁ ≤ 1 := min_le_left _ _
  have ht₁_pos : 0 < g t₁ := hg_pos_of_gt t₁ ⟨ht₁_gt, ht₁_le⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / g t₁ / (2 * Real.pi))
  let θ₁ : ℝ := Real.pi / 2 + k * (2 * Real.pi)
  let θ₂ : ℝ := Real.pi / 2 + Real.pi + k * (2 * Real.pi)
  have hθ₁_gt : 1 / g t₁ < θ₁ := by
    have hk_mul : 1 / g t₁ < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hk
    dsimp only [θ₁]
    linarith [Real.pi_pos]
  have hθ₂_gt : 1 / g t₁ < θ₂ := by dsimp only [θ₁, θ₂] at *; linarith [Real.pi_pos]
  let y₁ : ℝ := 1 / θ₁
  let y₂ : ℝ := 1 / θ₂
  have hy₁_pos : 0 < y₁ := one_div_pos.mpr (lt_trans (one_div_pos.mpr ht₁_pos) hθ₁_gt)
  have hy₂_pos : 0 < y₂ := one_div_pos.mpr (lt_trans (one_div_pos.mpr ht₁_pos) hθ₂_gt)
  have hy₁_lt : y₁ < g t₁ := by
    rw [one_div_lt (lt_trans (one_div_pos.mpr ht₁_pos) hθ₁_gt) ht₁_pos]
    exact hθ₁_gt
  have hy₂_lt : y₂ < g t₁ := by
    rw [one_div_lt (lt_trans (one_div_pos.mpr ht₁_pos) hθ₂_gt) ht₁_pos]
    exact hθ₂_gt
  have hy₁_mem : y₁ ∈ Set.Icc (g t₀) (g t₁) := ⟨by rw [ht₀_mem.2]; exact hy₁_pos.le, hy₁_lt.le⟩
  have hy₂_mem : y₂ ∈ Set.Icc (g t₀) (g t₁) := ⟨by rw [ht₀_mem.2]; exact hy₂_pos.le, hy₂_lt.le⟩
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc ht₁_gt.le hg_cont.continuousOn hy₁_mem
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc ht₁_gt.le hg_cont.continuousOn hy₂_mem
  have hs₁_gt : t₀ < s₁ := lt_of_le_of_ne hs₁_mem.1 fun heq ↦ by
    have h0 : y₁ = 0 := hs₁_eq.symm.trans (heq ▸ ht₀_mem.2)
    linarith
  have hs₂_gt : t₀ < s₂ := lt_of_le_of_ne hs₂_mem.1 fun heq ↦ by
    have h0 : y₂ = 0 := hs₂_eq.symm.trans (heq ▸ ht₀_mem.2)
    linarith
  have hF_s₁ : Fext (γ s₁) = 1 := by
    have hne : h (γ s₁).1 ≠ 0 := by change g s₁ ≠ 0; rw [hs₁_eq]; exact hy₁_pos.ne'
    rw [hFext_eq (γ s₁) hne]
    change Real.sin (1 / g s₁) = 1
    rw [hs₁_eq, one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hF_s₂ : Fext (γ s₂) = -1 := by
    have hne : h (γ s₂).1 ≠ 0 := by change g s₂ ≠ 0; rw [hs₂_eq]; exact hy₂_pos.ne'
    rw [hFext_eq (γ s₂) hne]
    change Real.sin (1 / g s₂) = -1
    rw [hs₂_eq, one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hdist₁ : dist s₁ t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₁_mem.1)]
    have hs₁_le : s₁ ≤ t₀ + δ / 2 := hs₁_mem.2.trans (min_le_right _ _)
    linarith
  have hdist₂ : dist s₂ t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₂_mem.1)]
    have hs₂_le : s₂ ≤ t₀ + δ / 2 := hs₂_mem.2.trans (min_le_right _ _)
    linarith
  have h1 : |Fext (γ s₁) - Fext (γ t₀)| < 1 / 2 := by
    simpa [Real.dist_eq] using hδ_lt hdist₁
  have h2 : |Fext (γ s₂) - Fext (γ t₀)| < 1 / 2 := by
    simpa [Real.dist_eq] using hδ_lt hdist₂
  rw [hF_s₁] at h1
  rw [hF_s₂] at h2
  rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
  rcases abs_lt.mp h2 with ⟨h2a, h2b⟩
  linarith

private lemma closure_image_preimage_open_eq {Z : Type*} [TopologicalSpace Z] {M : Set Z}
    (hM_dense : Dense M) {O : Set Z} (hO : IsOpen O) :
    closure ((Subtype.val : M → Z) '' ((Subtype.val : M → Z) ⁻¹' O)) = closure O := by
  have himg : (Subtype.val : M → Z) '' ((Subtype.val : M → Z) ⁻¹' O) = O ∩ M := by
    ext z
    simp [and_comm]
  rw [himg]
  refine Subset.antisymm (closure_mono inter_subset_left) fun z hz ↦ ?_
  rw [mem_closure_iff]
  intro W hWo hzW
  obtain ⟨w, hwW, hwO⟩ := mem_closure_iff.mp hz W hWo hzW
  obtain ⟨y, ⟨hyW, hyO⟩, hyM⟩ :=
    hM_dense.inter_open_nonempty (W ∩ O) (hWo.inter hO) ⟨w, hwW, hwO⟩
  exact ⟨y, hyW, hyO, hyM⟩

/-- In a perfectly $\kappa$-normal space $Z$, every dense $G_\delta$-dense subset $M \subseteq Z$
is $C$-embedded in $Z$. -/
theorem gDeltaDense_implies_cEmbedded_of_perfectlyKappaNormal {Z : Type*} [TopologicalSpace Z]
    (hZ : IsPerfectlyKappaNormal Z) {M : Set Z} (hM_dense : Dense M) (hM_gdelta : IsGδDense M) :
    TopologicalSpace.IsCEmbedded M := by
  rw [TopologicalSpace.isCEmbedded_iff]
  intro f
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · exact ⟨ContinuousMap.const Z 0, fun m ↦ isEmptyElim m⟩
  let ψ : ℝ → ℝ := fun t ↦ t / (1 + |t|)
  let ψInv : ℝ → ℝ := fun y ↦ y / (1 - |y|)
  have hψ_cont : Continuous ψ :=
    continuous_id.div (continuous_const.add continuous_abs) fun t ↦ by positivity
  have hψ_lt : ∀ t : ℝ, |ψ t| < 1 := fun t ↦ by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |t|), div_lt_one (by positivity)]
    linarith
  have hψ_inv_eq : ∀ t : ℝ, ψInv (ψ t) = t := fun t ↦ by
    have h1 : (0 : ℝ) < 1 + |t| := by positivity
    have h2 : |ψ t| = |t| / (1 + |t|) := by
      rw [abs_div, abs_of_pos h1]
    have h3 : 1 - |ψ t| = 1 / (1 + |t|) := by
      rw [h2]; field_simp [h1.ne']; ring
    dsimp only [ψInv]
    rw [h3]
    dsimp only [ψ]
    field_simp [h1.ne']
  let h : C(M, ℝ) := ⟨fun m ↦ ψ (f m), hψ_cont.comp f.continuous⟩
  have hh_lt : ∀ m : M, |h m| < 1 := fun m ↦ hψ_lt (f m)
  let L : ℝ → Set Z := fun r ↦ closure ((Subtype.val : M → Z) '' {m : M | h m < r})
  let R : ℝ → Set Z := fun r ↦ closure ((Subtype.val : M → Z) '' {m : M | r < h m})
  have hL_zero : ∀ r : ℝ, L r ∈ TopologicalSpace.zeroSets Z := fun r ↦ by
    have hopen : IsOpen {m : M | h m < r} := isOpen_lt h.continuous continuous_const
    obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp hopen
    have heq : L r = closure O := by
      dsimp only [L]
      rw [← hO_eq, closure_image_preimage_open_eq hM_dense hOo]
    rw [heq]
    exact (isPerfectlyKappaNormal_iff.mp hZ) O hOo
  have hR_zero : ∀ r : ℝ, R r ∈ TopologicalSpace.zeroSets Z := fun r ↦ by
    have hopen : IsOpen {m : M | r < h m} := isOpen_lt continuous_const h.continuous
    obtain ⟨O, hOo, hO_eq⟩ := isOpen_induced_iff.mp hopen
    have heq : R r = closure O := by
      dsimp only [R]
      rw [← hO_eq, closure_image_preimage_open_eq hM_dense hOo]
    rw [heq]
    exact (isPerfectlyKappaNormal_iff.mp hZ) O hOo
  have hLR_disj : ∀ {a b : ℝ}, a < b → Disjoint (L a) (R b) := fun {a b} hab ↦ by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have hgd : IsGδ (L a ∩ R b) :=
      (isGδ_of_mem_zeroSets (hL_zero a)).inter (isGδ_of_mem_zeroSets (hR_zero b))
    obtain ⟨z, hzM, hzL, hzR⟩ :=
      (isGδDense_iff.mp hM_gdelta) (L a ∩ R b) hgd (nonempty_iff_ne_empty.mpr hne)
    let m : M := ⟨z, hzM⟩
    have hmL : m ∈ (Subtype.val : M → Z) ⁻¹' L a := hzL
    have hmR : m ∈ (Subtype.val : M → Z) ⁻¹' R b := hzR
    rw [← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hmL hmR
    have hle : h m ≤ a :=
      (closure_minimal (fun _ hm' ↦ le_of_lt hm') (isClosed_le h.continuous continuous_const)) hmL
    have hge : b ≤ h m :=
      (closure_minimal (fun _ hm' ↦ le_of_lt hm') (isClosed_le continuous_const h.continuous)) hmR
    linarith
  have hLR_cover : ∀ {a b : ℝ}, a < b → L b ∪ R a = Set.univ := fun {a b} hab ↦ by
    have huniv : {m : M | h m < b} ∪ {m : M | a < h m} = Set.univ := by
      ext m
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases lt_or_ge (h m) b with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hab.trans_le h1)
    dsimp only [L, R]
    rw [← closure_union, ← image_union, huniv, image_univ, Subtype.range_coe, hM_dense.closure_eq]
  have hL_mono : ∀ {a b : ℝ}, a ≤ b → L a ⊆ L b := fun {a b} hab ↦
    closure_mono (image_mono fun _ hm ↦ lt_of_lt_of_le hm hab)
  let S : Z → Set ℝ := fun z ↦ {r : ℝ | z ∈ L r}
  have hL_one : L 1 = Set.univ := by
    have huniv : {m : M | h m < 1} = Set.univ := by
      ext m
      simp [(abs_lt.mp (hh_lt m)).2]
    dsimp only [L]
    rw [huniv, image_univ, Subtype.range_coe, hM_dense.closure_eq]
  have hL_neg_one : ∀ r < -1, L r = ∅ := fun r hr ↦ by
    have hemp : {m : M | h m < r} = ∅ := by
      ext m
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [(abs_lt.mp (hh_lt m)).1]
    dsimp only [L]
    rw [hemp, image_empty, closure_empty]
  have hS_ne : ∀ z : Z, (S z).Nonempty := fun z ↦
    ⟨1, by change z ∈ L 1; rw [hL_one]; exact Set.mem_univ z⟩
  have hS_bdd : ∀ z : Z, BddBelow (S z) := fun z ↦
    ⟨-1, fun r hr ↦ by
      by_contra hlt
      rw [not_le] at hlt
      have : z ∈ (∅ : Set Z) := hL_neg_one r hlt ▸ hr
      exact this⟩
  let Hfun : Z → ℝ := fun z ↦ sInf (S z)
  have hH_ge : ∀ z : Z, -1 ≤ Hfun z := fun z ↦
    le_csInf (hS_ne z) fun r hr ↦ by
      by_contra hlt
      rw [not_le] at hlt
      have : z ∈ (∅ : Set Z) := hL_neg_one r hlt ▸ hr
      exact this
  have hH_le : ∀ z : Z, Hfun z ≤ 1 := fun z ↦
    csInf_le (hS_bdd z) (by change z ∈ L 1; rw [hL_one]; exact Set.mem_univ z)
  have hH_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    intro z
    change Tendsto Hfun (𝓝 z) (𝓝 (Hfun z))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let b₁ : ℝ := Hfun z + ε / 4
    let b₂ : ℝ := Hfun z + ε / 2
    let b₃ : ℝ := Hfun z + 3 * ε / 4
    let a₁ : ℝ := Hfun z - ε / 4
    let a₂ : ℝ := Hfun z - ε / 2
    let a₃ : ℝ := Hfun z - 3 * ε / 4
    have hHz_lt_b₁ : Hfun z < b₁ := by dsimp only [b₁]; linarith
    obtain ⟨r₀, hr₀S, hr₀_lt⟩ := (csInf_lt_iff (hS_bdd z) (hS_ne z)).mp hHz_lt_b₁
    have hzLb₁ : z ∈ L b₁ := hL_mono hr₀_lt.le hr₀S
    have hz_not_Rb₂ : z ∉ R b₂ := disjoint_left.mp (hLR_disj (by dsimp [b₁, b₂]; linarith)) hzLb₁
    have hz_not_La₁ : z ∉ L a₁ := fun hzLa₁ ↦ by
      have : Hfun z ≤ a₁ := csInf_le (hS_bdd z) hzLa₁
      dsimp only [a₁] at this
      linarith
    let W : Set Z := (R b₂)ᶜ ∩ (L a₁)ᶜ
    have hWo : IsOpen W :=
      isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl
    have hzW : z ∈ W := ⟨hz_not_Rb₂, hz_not_La₁⟩
    filter_upwards [hWo.mem_nhds hzW] with z' hz'W
    have hz'Lb₃ : z' ∈ L b₃ := by
      have hcov_eq : L b₃ ∪ R b₂ = Set.univ := hLR_cover (by dsimp [b₂, b₃]; linarith)
      have hcov : z' ∈ L b₃ ∪ R b₂ := hcov_eq.symm ▸ mem_univ z'
      exact hcov.resolve_right hz'W.1
    have hz'_upper : Hfun z' ≤ b₃ := csInf_le (hS_bdd z') hz'Lb₃
    have hz'Ra₂ : z' ∈ R a₂ := by
      have hcov_eq : L a₁ ∪ R a₂ = Set.univ := hLR_cover (by dsimp [a₁, a₂]; linarith)
      have hcov : z' ∈ L a₁ ∪ R a₂ := hcov_eq.symm ▸ mem_univ z'
      exact hcov.resolve_left hz'W.2
    have hz'_not_La₃ : z' ∉ L a₃ :=
      disjoint_right.mp (hLR_disj (by dsimp [a₂, a₃]; linarith)) hz'Ra₂
    have hz'_lower : a₃ ≤ Hfun z' := le_csInf (hS_ne z') fun r hr ↦ by
      by_contra hlt
      rw [not_le] at hlt
      exact hz'_not_La₃ (hL_mono hlt.le hr)
    rw [Real.dist_eq, abs_sub_lt_iff]
    dsimp only [a₃, b₃] at hz'_lower hz'_upper
    exact ⟨by linarith, by linarith⟩
  have hH_eq_h : ∀ m : M, Hfun m.1 = h m := fun m ↦ by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hm_mem : h m + ε ∈ S m.1 := subset_closure ⟨m, by simp [hε], rfl⟩
      exact csInf_le (hS_bdd m.1) hm_mem
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hm_not : m.1 ∉ L (h m - ε / 2) := fun hmL ↦ by
        have hm' : m ∈ (Subtype.val : M → Z) ⁻¹' L (h m - ε / 2) := hmL
        rw [← Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hm'
        have hle : h m ≤ h m - ε / 2 :=
          (closure_minimal (fun _ hm'' ↦ le_of_lt hm'')
            (isClosed_le h.continuous continuous_const)) hm'
        linarith
      have hge : h m - ε / 2 ≤ Hfun m.1 := le_csInf (hS_ne m.1) fun r hr ↦ by
        by_contra hlt
        rw [not_le] at hlt
        exact hm_not (hL_mono hlt.le hr)
      linarith
  have hH_lt_one : ∀ z : Z, Hfun z < 1 := fun z ↦ by
    refine lt_of_le_of_ne (hH_le z) fun h1 ↦ ?_
    have hgd : IsGδ (Hfun ⁻¹' {1}) := isClosed_singleton.isGδ.preimage hH_cont
    obtain ⟨m, hmM, hm_eq⟩ := (isGδDense_iff.mp hM_gdelta) (Hfun ⁻¹' {1}) hgd ⟨z, h1⟩
    have hm1 : h ⟨m, hmM⟩ = 1 := (hH_eq_h ⟨m, hmM⟩).symm.trans hm_eq
    linarith [(abs_lt.mp (hh_lt ⟨m, hmM⟩)).2]
  have hH_neg_one_lt : ∀ z : Z, -1 < Hfun z := fun z ↦ by
    refine lt_of_le_of_ne (hH_ge z) fun h1 ↦ ?_
    have hgd : IsGδ (Hfun ⁻¹' {-1}) := isClosed_singleton.isGδ.preimage hH_cont
    obtain ⟨m, hmM, hm_eq⟩ := (isGδDense_iff.mp hM_gdelta) (Hfun ⁻¹' {-1}) hgd ⟨z, h1.symm⟩
    have hm1 : h ⟨m, hmM⟩ = -1 := (hH_eq_h ⟨m, hmM⟩).symm.trans hm_eq
    linarith [(abs_lt.mp (hh_lt ⟨m, hmM⟩)).1]
  have hH_abs_lt : ∀ z : Z, |Hfun z| < 1 := fun z ↦ abs_lt.mpr ⟨hH_neg_one_lt z, hH_lt_one z⟩
  let g : C(Z, ℝ) :=
    ⟨fun z ↦ ψInv (Hfun z), hH_cont.div (continuous_const.sub hH_cont.abs) fun z ↦ by
      linarith [hH_abs_lt z]⟩
  refine ⟨g, fun m ↦ ?_⟩
  change ψInv (Hfun m.1) = f m
  rw [hH_eq_h m]
  exact hψ_inv_eq (f m)

/-- For a dense subset $M$ of a dense linear subspace $L \subseteq \mathbb{R}^\Gamma$,
$C^*$-embedding, $C$-embedding, and $G_\delta$-density in $L$ are equivalent. -/
theorem tfae_dense_in_dense_linearSubspace_pi_real {Γ : Type*}
    {L : Submodule ℝ (Γ → ℝ)} (hL : Dense (L : Set (Γ → ℝ))) {M : Set L} (hM : Dense M) :
    List.TFAE
      [TopologicalSpace.IsCStarEmbedded M,
       TopologicalSpace.IsCEmbedded M,
       IsGδDense M] := by
  have hL_kappa : IsPerfectlyKappaNormal L :=
    (isPerfectlyKappaNormal_pi_real Γ).of_dense_isEmbedding Topology.IsEmbedding.subtypeVal
      hL.denseRange_val
  tfae_have 1 → 3 := dense_subspace_cStarEmbedded_implies_gDeltaDense hM
  tfae_have 3 → 2 := gDeltaDense_implies_cEmbedded_of_perfectlyKappaNormal hL_kappa hM
  tfae_have 2 → 1 := TopologicalSpace.IsCEmbedded.isCStarEmbedded
  tfae_finish

/-- Arhangel'skii's dense factorization theorem: any continuous real-valued function on a dense
subset $M \subseteq \mathbb{R}^\Gamma$ factors continuously through a countable coordinate
projection $\mathbb{R}^\Gamma \to \mathbb{R}^S$. -/
theorem exists_countable_factor_dense_pi_real {Γ : Type*} {M : Set (Γ → ℝ)} (hM : Dense M)
    (f : C(M, ℝ)) :
    ∃ (S : Set Γ), S.Countable ∧
      ∃ (p : C(Set.range (fun x : M ↦ fun i : S ↦ x.1 i.1), ℝ)),
        ∀ x : M, f x = p ⟨fun i : S ↦ x.1 i.1, ⟨x, rfl⟩⟩ := by
  classical
  let openPre : ℚ × ℚ → Set (Γ → ℝ) := fun pq ↦
    Classical.choose (isOpen_induced_iff.mp
      (isOpen_lt (continuous_const (y := (pq.1 : ℝ))) f.continuous |>.inter
        (isOpen_lt f.continuous (continuous_const (y := (pq.2 : ℝ))))))
  have hopenPre_spec : ∀ pq : ℚ × ℚ, IsOpen (openPre pq) ∧
      (Subtype.val : M → Γ → ℝ) ⁻¹' openPre pq =
        {m : M | (pq.1 : ℝ) < f m} ∩ {m : M | f m < (pq.2 : ℝ)} := fun pq ↦
    Classical.choose_spec (isOpen_induced_iff.mp
      (isOpen_lt (continuous_const (y := (pq.1 : ℝ))) f.continuous |>.inter
        (isOpen_lt f.continuous (continuous_const (y := (pq.2 : ℝ))))))
  have hcov_ex : ∀ pq : ℚ × ℚ, ∃ ℬ : Set (Set (Γ → ℝ)),
      ℬ.Countable ∧
      (∀ B ∈ ℬ, IsPiBox B ∧ B ⊆ openPre pq) ∧
      ℬ.PairwiseDisjoint id ∧
      openPre pq ⊆ closure (⋃₀ ℬ) :=
    fun pq ↦ exists_maximal_isPiBox_family (openPre pq) (hopenPre_spec pq).1
  choose ℬ hℬ_cnt hℬ_box hℬ_disj hℬ_cl using hcov_ex
  have hsupp_ex : ∀ (pq : ℚ × ℚ) (B : ℬ pq), ∃ (F : Finset Γ) (a b : Γ → ℝ),
      (∀ i ∈ F, a i < b i) ∧ B.1 = (F : Set Γ).pi fun i ↦ Set.Ioo (a i) (b i) :=
    fun pq B ↦ (hℬ_box pq B.1 B.2).1
  choose F a b hlt hBeq using hsupp_ex
  let S_pq : ℚ × ℚ → Set Γ := fun pq ↦
    let : Countable (ℬ pq) := (hℬ_cnt pq).to_subtype
    ⋃ B : ℬ pq, (F pq B : Set Γ)
  have hS_pq_cnt : ∀ pq, (S_pq pq).Countable := fun pq ↦
    let : Countable (ℬ pq) := (hℬ_cnt pq).to_subtype
    countable_iUnion fun B ↦ (F pq B).countable_toSet
  let S : Set Γ := ⋃ pq : ℚ × ℚ, S_pq pq
  have hS_cnt : S.Countable := countable_iUnion hS_pq_cnt
  let πS : (Γ → ℝ) → (S → ℝ) := fun x i ↦ x i.1
  have hlocal : ∀ (x₀ : M) (ε : ℝ), 0 < ε → ∃ O₀ : Set (S → ℝ),
      IsOpen O₀ ∧ πS x₀.1 ∈ O₀ ∧ ∀ y : M, πS y.1 ∈ O₀ → |f y - f x₀| < ε := by
    intro x₀ ε hε
    obtain ⟨p, hp_lt, hp_gt⟩ := exists_rat_btwn (show f x₀ - ε / 2 < f x₀ by linarith)
    obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn (show f x₀ < f x₀ + ε / 2 by linarith)
    let pq : ℚ × ℚ := (p, q)
    let W : Set (Γ → ℝ) := openPre pq
    have hWo : IsOpen W := (hopenPre_spec pq).1
    have hx₀W : x₀.1 ∈ W := by
      change x₀ ∈ (Subtype.val : M → Γ → ℝ) ⁻¹' openPre pq
      rw [(hopenPre_spec pq).2]
      exact ⟨hp_gt, hq_lt⟩
    obtain ⟨Fu, u, hFu, hFu_sub⟩ := isOpen_pi_iff.mp hWo x₀.1 hx₀W
    let O₀ : Set (S → ℝ) := ((Fu.subtype (· ∈ S)) : Set S).pi fun i ↦ u i.1
    have hO₀_open : IsOpen O₀ :=
      isOpen_set_pi (Fu.subtype (· ∈ S)).finite_toSet fun i hi ↦
        (hFu i.1 (Finset.mem_subtype.mp (Finset.mem_coe.mp hi))).1
    have hx₀O₀ : πS x₀.1 ∈ O₀ := fun i hi ↦
      (hFu i.1 (Finset.mem_subtype.mp (Finset.mem_coe.mp hi))).2
    refine ⟨O₀, hO₀_open, hx₀O₀, fun y hyO₀ ↦ ?_⟩
    suffices hcc : (p : ℝ) ≤ f y ∧ f y ≤ (q : ℝ) by
      rw [abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    by_contra hnot
    have hy_mem_compl : y ∈ {m : M | f m < (p : ℝ) ∨ (q : ℝ) < f m} := by
      simp only [mem_ofPred_eq]
      by_cases h1 : (p : ℝ) ≤ f y
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    have hopen_compl : IsOpen {m : M | f m < (p : ℝ) ∨ (q : ℝ) < f m} :=
      (isOpen_lt f.continuous continuous_const).union (isOpen_lt continuous_const f.continuous)
    obtain ⟨Wy, hWyo, hWy_pre⟩ := isOpen_induced_iff.mp hopen_compl
    have hyWy : y.1 ∈ Wy := by
      change y ∈ (Subtype.val : M → Γ → ℝ) ⁻¹' Wy
      rw [hWy_pre]
      exact hy_mem_compl
    obtain ⟨Ev, v, hEv, hEv_sub⟩ := isOpen_pi_iff.mp hWyo y.1 hyWy
    let O_E : Set (S → ℝ) := ((Ev.subtype (· ∈ S)) : Set S).pi fun i ↦ v i.1
    have hO_E_open : IsOpen O_E :=
      isOpen_set_pi (Ev.subtype (· ∈ S)).finite_toSet fun i hi ↦
        (hEv i.1 (Finset.mem_subtype.mp (Finset.mem_coe.mp hi))).1
    have hyO_E : πS y.1 ∈ O_E := fun i hi ↦
      (hEv i.1 (Finset.mem_subtype.mp (Finset.mem_coe.mp hi))).2
    let w : Γ → ℝ := fun i ↦ if i ∈ S then y.1 i else x₀.1 i
    have hw_Fu : w ∈ (Fu : Set Γ).pi u := fun i hi ↦ by
      dsimp only [w]
      split_ifs with hiS
      · exact hyO₀ ⟨i, hiS⟩ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hi))
      · exact (hFu i hi).2
    have hwW : w ∈ W := hFu_sub hw_Fu
    have hw_pre : w ∈ (Fu : Set Γ).pi u ∩ πS ⁻¹' O_E := by
      refine ⟨hw_Fu, ?_⟩
      have hπw : πS w = πS y.1 := funext fun ⟨i, hi⟩ ↦ by simp [πS, w, hi]
      rwa [mem_preimage, hπw]
    have hopen_nbhd : IsOpen ((Fu : Set Γ).pi u ∩ πS ⁻¹' O_E) :=
      (isOpen_set_pi Fu.finite_toSet fun i hi ↦ (hFu i hi).1).inter
        (hO_E_open.preimage (continuous_pi fun i ↦ continuous_apply i.1))
    obtain ⟨z, ⟨_, hzO_E⟩, B, hB, hzB⟩ :=
      mem_closure_iff.mp (hℬ_cl pq hwW) _ hopen_nbhd hw_pre
    let w' : Γ → ℝ := fun i ↦ if i ∈ S then z i else y.1 i
    have hw'B : w' ∈ B := by
      change w' ∈ (⟨B, hB⟩ : ℬ pq).1
      rw [hBeq pq ⟨B, hB⟩]
      intro i hiF
      have hiS : i ∈ S := mem_iUnion.mpr ⟨pq, mem_iUnion.mpr ⟨⟨B, hB⟩, hiF⟩⟩
      have hz_mem : z ∈ (F pq ⟨B, hB⟩ : Set Γ).pi fun j ↦ Set.Ioo (a pq ⟨B, hB⟩ j)
          (b pq ⟨B, hB⟩ j) := by
        have hzB' : z ∈ (⟨B, hB⟩ : ℬ pq).1 := hzB
        rwa [hBeq pq ⟨B, hB⟩] at hzB'
      simpa [w', hiS] using hz_mem i hiF
    have hw'W : w' ∈ W := (hℬ_box pq B hB).2 hw'B
    have hw'Wy : w' ∈ Wy := hEv_sub fun i hi ↦ by
      dsimp only [w']
      split_ifs with hiS
      · exact hzO_E ⟨i, hiS⟩ (Finset.mem_coe.mpr (Finset.mem_subtype.mpr hi))
      · exact (hEv i hi).2
    obtain ⟨m, ⟨hmW, hmWy⟩, hmM⟩ :=
      hM.inter_open_nonempty (W ∩ Wy) (hWo.inter hWyo) ⟨w', hw'W, hw'Wy⟩
    have hm_in : (p : ℝ) < f ⟨m, hmM⟩ ∧ f ⟨m, hmM⟩ < (q : ℝ) := by
      have hm' : (⟨m, hmM⟩ : M) ∈ (Subtype.val : M → Γ → ℝ) ⁻¹' openPre pq := hmW
      rwa [(hopenPre_spec pq).2] at hm'
    have hm_out : f ⟨m, hmM⟩ < (p : ℝ) ∨ (q : ℝ) < f ⟨m, hmM⟩ := by
      have hm' : (⟨m, hmM⟩ : M) ∈ (Subtype.val : M → Γ → ℝ) ⁻¹' Wy := hmWy
      rwa [hWy_pre] at hm'
    rcases hm_out with hlt | hgt <;> linarith [hm_in.1, hm_in.2]
  have hwell : ∀ x₁ x₂ : M, πS x₁.1 = πS x₂.1 → f x₁ = f x₂ := fun x₁ x₂ heq ↦ by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨O₀, -, hx₁O₀, hO₀_lt⟩ := hlocal x₁ ε hε
    have hx₂O₀ : πS x₂.1 ∈ O₀ := heq ▸ hx₁O₀
    rw [abs_sub_comm]
    exact (hO₀_lt x₂ hx₂O₀).le.trans (by linarith)
  let Rng := Set.range (fun x : M ↦ πS x.1)
  let pFun : Rng → ℝ := fun u ↦ f (Classical.choose u.2)
  have hpFun_apply : ∀ x : M, pFun ⟨πS x.1, ⟨x, rfl⟩⟩ = f x := fun x ↦ by
    have hspec := Classical.choose_spec (show ∃ y : M, πS y.1 = πS x.1 from ⟨x, rfl⟩)
    exact hwell _ x hspec
  have hpFun_cont : Continuous pFun := by
    rw [continuous_iff_continuousAt]
    intro u₀
    change Tendsto pFun (𝓝 u₀) (𝓝 (pFun u₀))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let x₀ : M := Classical.choose u₀.2
    have hx₀_eq : πS x₀.1 = u₀.1 := Classical.choose_spec u₀.2
    obtain ⟨O₀, hO₀o, hx₀O₀, hO₀_lt⟩ := hlocal x₀ ε hε
    let V : Set Rng := Subtype.val ⁻¹' O₀
    have hVo : IsOpen V := hO₀o.preimage continuous_subtype_val
    have hu₀V : u₀ ∈ V := by
      change u₀.1 ∈ O₀
      rw [← hx₀_eq]
      exact hx₀O₀
    filter_upwards [hVo.mem_nhds hu₀V] with u huV
    obtain ⟨y, hy⟩ := u.2
    have hpy : pFun u = f y := by
      have hu_eq : u = ⟨πS y.1, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
      rw [hu_eq, hpFun_apply]
    have hpx₀ : pFun u₀ = f x₀ := by
      have hu₀_eq : u₀ = ⟨πS x₀.1, ⟨x₀, rfl⟩⟩ := Subtype.ext hx₀_eq.symm
      rw [hu₀_eq, hpFun_apply]
    rw [Real.dist_eq, hpy, hpx₀]
    have hyO₀ : πS y.1 ∈ O₀ := by
      change u.1 ∈ O₀ at huV
      have hy' : πS y.1 = u.1 := hy
      rwa [← hy'] at huV
    exact hO₀_lt y hyO₀
  exact ⟨S, hS_cnt, ⟨pFun, hpFun_cont⟩, fun x ↦ (hpFun_apply x).symm⟩

end RealPowers

/-! ### 2. Shared Embedding Bridges for Locally Convex and Weak* Dual Spaces -/

section SharedBridges

private theorem tfae_of_homeomorph_dense_linearSubspace {Z Γ : Type*} [TopologicalSpace Z]
    {L : Submodule ℝ (Γ → ℝ)} (hL : Dense (L : Set (Γ → ℝ))) (e : Z ≃ₜ L)
    {M : Set Z} (hM : Dense M) :
    List.TFAE
      [TopologicalSpace.IsCStarEmbedded M,
       TopologicalSpace.IsCEmbedded M,
       IsGδDense M] := by
  have hM_img : Dense (e '' M) := by
    rw [dense_iff_closure_eq]
    rw [← e.image_closure, hM.closure_eq, image_univ, e.range_coe]
  have htfae := tfae_dense_in_dense_linearSubspace_pi_real hL hM_img
  have h1 : TopologicalSpace.IsCStarEmbedded (e '' M) ↔ TopologicalSpace.IsCStarEmbedded M :=
    Homeomorph.isCStarEmbedded_image_iff e
  have h2 : TopologicalSpace.IsCEmbedded (e '' M) ↔ TopologicalSpace.IsCEmbedded M :=
    Homeomorph.isCEmbedded_image_iff e
  have h3 : IsGδDense (e '' M) ↔ IsGδDense M :=
    homeomorph_isGδDense_image_iff e
  tfae_have 1 ↔ 2 := by
    rw [← h1, ← h2]
    exact htfae.out 1 2
  tfae_have 2 ↔ 3 := by
    rw [← h2, ← h3]
    exact htfae.out 2 3
  tfae_finish

private theorem countable_factor_of_dense_pi_embedding {Z Γ α : Type*} [TopologicalSpace Z]
    (pair : Z → α → ℝ) (z0 : α) (_ : ∀ z : Z, pair z z0 = 0) (b : Γ → α)
    (ψ : Z → (Γ → ℝ)) (hψ_eq : ∀ z i, ψ z i = pair z (b i))
    (hψ_emb : Topology.IsEmbedding ψ) (hψ_dense : DenseRange ψ)
    {M : Set Z} (hM : Dense M) (f : C(M, ℝ)) :
    ∃ (seq : ℕ → α)
      (p : C(Set.range (fun z : M ↦ fun n : ℕ ↦ pair z.1 (seq n)), ℝ)),
      ∀ z : M, f z = p ⟨fun n : ℕ ↦ pair z.1 (seq n), ⟨z, rfl⟩⟩ := by
  classical
  let M₀ : Set (Γ → ℝ) := Set.range (fun z : M ↦ ψ z.1)
  have hM₀_dense : Dense M₀ := by
    intro w
    rw [mem_closure_iff]
    intro W hWo hwW
    obtain ⟨_, hyW, z₀, rfl⟩ := hψ_dense.inter_open_nonempty W hWo ⟨w, hwW⟩
    obtain ⟨m, hm_pre, hmM⟩ :=
      hM.inter_open_nonempty (ψ ⁻¹' W) (hWo.preimage hψ_emb.continuous) ⟨z₀, hyW⟩
    exact ⟨ψ m, hm_pre, ⟨⟨m, hmM⟩, rfl⟩⟩
  let fM_to_M₀ : M → M₀ := fun z ↦ ⟨ψ z.1, ⟨z, rfl⟩⟩
  have he_emb : Topology.IsEmbedding (fun z : M ↦ ψ z.1) :=
    hψ_emb.comp Topology.IsEmbedding.subtypeVal
  have he_surj : Surjective fM_to_M₀ := by
    rintro ⟨_, ⟨z, rfl⟩⟩
    exact ⟨z, rfl⟩
  let e : M ≃ₜ M₀ :=
    { toFun := fM_to_M₀
      invFun := Function.surjInv he_surj
      left_inv := fun z ↦ he_emb.injective (congrArg Subtype.val (Function.surjInv_eq he_surj _))
      right_inv := Function.rightInverse_surjInv he_surj
      continuous_toFun := he_emb.continuous.subtype_mk _
      continuous_invFun := by
        rw [he_emb.isInducing.continuous_iff]
        have hcomp : ((fun z : M ↦ ψ z.1) ∘ Function.surjInv he_surj) = Subtype.val := by
          ext u i
          exact congrFun (congrArg Subtype.val (Function.surjInv_eq he_surj u)) i
        rw [hcomp]
        exact continuous_subtype_val }
  let f₀ : C(M₀, ℝ) := f.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨S, hS_cnt, p₀, hp₀⟩ := exists_countable_factor_dense_pi_real hM₀_dense f₀
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · let seq : ℕ → α := fun _ ↦ z0
    rcases M.eq_empty_or_nonempty with hMe | ⟨z₀, hz₀M⟩
    · have : IsEmpty M := Set.isEmpty_coe_sort.mpr hMe
      refine ⟨seq, ContinuousMap.const _ 0, fun z ↦ isEmptyElim z⟩
    · let c : ℝ := f ⟨z₀, hz₀M⟩
      refine ⟨seq, ContinuousMap.const _ c, fun z ↦ ?_⟩
      change f z = c
      have heq₀ : (fun i : (∅ : Set Γ) ↦ (e z).1 i.1) =
          (fun i : (∅ : Set Γ) ↦ (e ⟨z₀, hz₀M⟩).1 i.1) := funext fun i ↦ isEmptyElim i
      have hfz : f z = f₀ (e z) := by simp [f₀]
      have hfz₀ : f ⟨z₀, hz₀M⟩ = f₀ (e ⟨z₀, hz₀M⟩) := by simp [f₀]
      dsimp only [c]
      rw [hfz, hp₀ (e z), hfz₀, hp₀ (e ⟨z₀, hz₀M⟩)]
      congr 1
      exact Subtype.ext heq₀
  · obtain ⟨g, hg⟩ := hS_cnt.exists_eq_range hS_ne
    let seq : ℕ → α := fun n ↦ b (g n)
    let idxOf : S → ℕ := fun i ↦ Classical.choose (show ∃ n, g n = i.1 from hg ▸ i.2)
    have hidxOf : ∀ i : S, g (idxOf i) = i.1 := fun i ↦
      Classical.choose_spec (show ∃ n, g n = i.1 from hg ▸ i.2)
    let sel : (ℕ → ℝ) → (S → ℝ) := fun u i ↦ u (idxOf i)
    have hsel_cont : Continuous sel := continuous_pi fun i ↦ continuous_apply (idxOf i)
    have hsel_apply : ∀ z : M, sel (fun n ↦ pair z.1 (seq n)) = fun i : S ↦ (e z).1 i.1 :=
      fun z ↦ funext fun i ↦ by
        change pair z.1 (b (g (idxOf i))) = ψ z.1 i.1
        rw [hidxOf i, hψ_eq]
    have hsel_mem : ∀ u : Set.range (fun z : M ↦ fun n ↦ pair z.1 (seq n)),
        sel u.1 ∈ Set.range (fun x : M₀ ↦ fun i : S ↦ x.1 i.1) := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      exact ⟨e z, (hsel_apply z).symm⟩
    let toDom : Set.range (fun z : M ↦ fun n ↦ pair z.1 (seq n)) →
        Set.range (fun x : M₀ ↦ fun i : S ↦ x.1 i.1) :=
      fun u ↦ ⟨sel u.1, hsel_mem u⟩
    have htoDom_cont : Continuous toDom :=
      (hsel_cont.comp continuous_subtype_val).subtype_mk hsel_mem
    let p : C(Set.range (fun z : M ↦ fun n ↦ pair z.1 (seq n)), ℝ) := p₀.comp ⟨toDom, htoDom_cont⟩
    refine ⟨seq, p, fun z ↦ ?_⟩
    have h1 : f z = f₀ (e z) := by simp [f₀]
    rw [h1, hp₀ (e z)]
    apply congrArg p₀
    exact Subtype.ext (hsel_apply z).symm

end SharedBridges

/-! ### 3. Locally Convex Spaces in the Weak Topology -/

section WeakSpaceResults

/-- The canonical evaluation linear map `WeakSpace ℝ L →ₗ[ℝ] (Γ → ℝ)` associated to a Hamel
basis `b` of `StrongDual ℝ L`. -/
noncomputable def weakSpaceHamelMap {L Γ : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] (b : Module.Basis Γ ℝ (StrongDual ℝ L)) :
    WeakSpace ℝ L →ₗ[ℝ] (Γ → ℝ) where
  toFun v i := b i ((toWeakSpace ℝ L).symm v)
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

lemma weakSpaceHamelMap_def {L Γ : Type*} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (b : Module.Basis Γ ℝ (StrongDual ℝ L)) :
    (weakSpaceHamelMap b : WeakSpace ℝ L → (Γ → ℝ)) =
      fun v i ↦ b i ((toWeakSpace ℝ L).symm v) := by
  rw [weakSpaceHamelMap]; rfl

@[simp]
lemma weakSpaceHamelMap_apply {L Γ : Type*} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    (b : Module.Basis Γ ℝ (StrongDual ℝ L)) (v : WeakSpace ℝ L) (i : Γ) :
    weakSpaceHamelMap b v i = b i ((toWeakSpace ℝ L).symm v) := by
  rw [weakSpaceHamelMap]; rfl

private lemma weakSpace_evalF_surjective {L Γ : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] (b : Module.Basis Γ ℝ (StrongDual ℝ L)) (F : Finset Γ) :
    Function.Surjective (fun (v : L) (i : F) ↦ b i.1 v) := by
  classical
  let evalF : L →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun v i ↦ b i.1 v
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  change Function.Surjective evalF
  rw [← LinearMap.range_eq_top]
  by_contra hlt
  obtain ⟨c, hc_ne, hc_ker⟩ :=
    Submodule.exists_le_ker_of_lt_top (LinearMap.range evalF) (lt_top_iff_ne_top.mpr hlt)
  let α : F → ℝ := fun i ↦ c (Pi.single i 1)
  have hα_ne : ∃ i₀ : F, α i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hc_ne
    apply LinearMap.ext
    intro w
    have hw : w = ∑ i : F, w i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    simp [α, hzero]
  let f : StrongDual ℝ L := ∑ i : F, α i • b i.1
  have hf_zero : f = 0 := by
    ext v
    have hv : c (evalF v) = 0 := hc_ker ⟨v, rfl⟩
    have heval : evalF v = ∑ i : F, (b i.1 v) • Pi.single i (1 : ℝ) := by
      ext j
      simp [evalF, Finset.sum_apply, Pi.single_apply]
    have hsum : ∑ i : F, α i * b i.1 v = 0 := by
      simpa [heval, map_sum, map_smul, α, mul_comm] using hv
    have hfv : f v = ∑ i : F, α i * b i.1 v := by
      dsimp only [f]
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    exact hfv.trans hsum
  have hcomb : ∑ i ∈ F, (if hi : i ∈ F then α ⟨i, hi⟩ else 0) • b i = 0 := by
    rw [← Finset.sum_coe_sort F (fun i ↦ (if hi : i ∈ F then α ⟨i, hi⟩ else 0) • b i)]
    have hsum : ∑ i : F, (if hi : i.1 ∈ F then α ⟨i.1, hi⟩ else 0) • b i.1 =
        ∑ i : F, α i • b i.1 := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    exact hsum.trans hf_zero
  have hα_zero := linearIndependent_iff'.mp b.linearIndependent F
    (fun i ↦ if hi : i ∈ F then α ⟨i, hi⟩ else 0) hcomb
  obtain ⟨i₀, hi₀⟩ := hα_ne
  have h0 := hα_zero i₀.1 i₀.2
  simp only [i₀.2, ↓reduceDIte] at h0
  exact hi₀ h0

/-- A Hausdorff locally convex topological vector space $L$ equipped with its weak topology
embeds linearly and homeomorphically as a dense linear subspace of $\mathbb{R}^\Gamma$, where
$\Gamma$ indexes a Hamel basis of the continuous dual of $L$. -/
theorem weakSpace_dense_linear_embedding_pi_real {L Γ : Type*}
    [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
    [LocallyConvexSpace ℝ L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T1Space L]
    (b : Module.Basis Γ ℝ (StrongDual ℝ L)) :
    Function.Injective (weakSpaceHamelMap b) ∧
      Topology.IsEmbedding (weakSpaceHamelMap b) ∧
      DenseRange (weakSpaceHamelMap b) := by
  classical
  let φ := weakSpaceHamelMap b
  have hinj : Function.Injective φ := fun u v huv ↦ by
    apply (toWeakSpace ℝ L).symm.injective
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro f
    have hf : ∀ v' : L, f v' = (b.repr f).sum fun i c ↦ c * b i v' := fun v' ↦ by
      have hb : (b.repr f).sum (fun i c ↦ c • b i) = f := by
        rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
      calc
        f v' = ((b.repr f).sum fun i c ↦ c • b i) v' := by rw [hb]
        _ = (b.repr f).sum fun i c ↦ c * b i v' := by
          rw [Finsupp.sum, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
    rw [hf, hf]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    have hi : φ u i = φ v i := congrFun huv i
    simp only [φ, weakSpaceHamelMap_apply] at hi
    rw [hi]
  have hφ_cont : Continuous φ :=
    continuous_pi fun i ↦ WeakBilin.eval_continuous (topDualPairing ℝ L).flip (b i)
  let Ψ : (Γ → ℝ) → (StrongDual ℝ L → ℝ) := fun z f ↦ (b.repr f).sum fun i c ↦ c * z i
  have hΨ_cont : Continuous Ψ := continuous_pi fun f ↦
    continuous_finset_sum' (s := (b.repr f).support) fun i _ ↦
      continuous_const.mul (continuous_apply i)
  have hcomp_eq : Ψ ∘ φ = fun (v : WeakSpace ℝ L) (f : StrongDual ℝ L) ↦
      (topDualPairing ℝ L).flip v f := by
    ext v f
    have hb : (b.repr f).sum (fun i c ↦ c • b i) = f := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    calc
      Ψ (φ v) f = (b.repr f).sum (fun i c ↦ c * b i ((toWeakSpace ℝ L).symm v)) := rfl
      _ = ((b.repr f).sum fun i c ↦ c • b i) ((toWeakSpace ℝ L).symm v) := by
        rw [Finsupp.sum, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      _ = f ((toWeakSpace ℝ L).symm v) := by rw [hb]
      _ = (topDualPairing ℝ L).flip v f := rfl
  have hB_inj : Function.Injective (topDualPairing ℝ L).flip := fun u v huv ↦ by
    apply (toWeakSpace ℝ L).symm.injective
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
    intro f
    exact DFunLike.congr_fun huv f
  have hcomp_ind : Topology.IsInducing (Ψ ∘ φ) := by
    rw [hcomp_eq]
    exact (WeakBilin.isEmbedding hB_inj).isInducing
  have hind : Topology.IsInducing φ := Topology.IsInducing.of_comp hφ_cont hΨ_cont hcomp_ind
  have hemb : Topology.IsEmbedding φ := ⟨hind, hinj⟩
  have hdense : DenseRange φ := by
    intro z
    rw [mem_closure_iff]
    intro U hUo hzU
    obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hUo z hzU
    obtain ⟨v₀, hv₀⟩ := weakSpace_evalF_surjective b F (fun i ↦ z i.1)
    let v : WeakSpace ℝ L := toWeakSpace ℝ L v₀
    have hvU : φ v ∈ U := hsub fun i hi ↦ by
      have hi_eq : φ v i = z i := by
        simp only [φ, weakSpaceHamelMap_apply, v, LinearEquiv.symm_apply_apply]
        exact congrFun hv₀ ⟨i, hi⟩
      rw [hi_eq]
      exact (hFu i hi).2
    exact ⟨φ v, hvU, mem_range_self v⟩
  exact ⟨hinj, hemb, hdense⟩

/-- Any Hausdorff locally convex topological vector space equipped with its weak topology is
perfectly $\kappa$-normal. -/
theorem isPerfectlyKappaNormal_weakSpace {L : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [LocallyConvexSpace ℝ L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T1Space L] :
    IsPerfectlyKappaNormal (WeakSpace ℝ L) := by
  let b := Module.Basis.ofVectorSpace ℝ (StrongDual ℝ L)
  have ⟨_, hemb, hdense⟩ := weakSpace_dense_linear_embedding_pi_real b
  exact (isPerfectlyKappaNormal_pi_real _).of_dense_isEmbedding hemb hdense

/-- For any dense subset $M$ of a Hausdorff locally convex space $L$ with the weak topology,
$C^*$-embedding, $C$-embedding, and $G_\delta$-density in $L_w$ are equivalent. -/
theorem tfae_dense_weakSpace_embeddings {L : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [LocallyConvexSpace ℝ L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T1Space L] {M : Set (WeakSpace ℝ L)} (hM : Dense M) :
    List.TFAE
      [TopologicalSpace.IsCStarEmbedded M,
       TopologicalSpace.IsCEmbedded M,
       IsGδDense M] := by
  let Γ := Module.Basis.ofVectorSpaceIndex ℝ (StrongDual ℝ L)
  let b : Module.Basis Γ ℝ (StrongDual ℝ L) := Module.Basis.ofVectorSpace ℝ (StrongDual ℝ L)
  let φ := weakSpaceHamelMap b
  have ⟨_, hemb, hdense⟩ := weakSpace_dense_linear_embedding_pi_real b
  let L₀ : Submodule ℝ (Γ → ℝ) := LinearMap.range φ
  have hL₀_dense : Dense (L₀ : Set (Γ → ℝ)) := by
    rw [LinearMap.coe_range]
    exact hdense
  let e : WeakSpace ℝ L ≃ₜ L₀ :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr (LinearMap.coe_range φ).symm)
  exact tfae_of_homeomorph_dense_linearSubspace hL₀_dense e hM

/-- Arhangel'skii's dense factorization for Hausdorff locally convex spaces in the weak topology:
any continuous real-valued function on a dense subset $M \subseteq L_w$ factors continuously
through a countable sequence of continuous linear functionals on $L$. -/
theorem exists_countable_factor_dense_weakSpace {L : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [LocallyConvexSpace ℝ L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T1Space L] {M : Set (WeakSpace ℝ L)} (hM : Dense M) (f : C(M, ℝ)) :
    ∃ (g_seq : ℕ → StrongDual ℝ L)
      (h : C(Set.range (fun v : M ↦ fun n : ℕ ↦ g_seq n ((toWeakSpace ℝ L).symm v.1)), ℝ)),
      ∀ v : M, f v = h ⟨fun n : ℕ ↦ g_seq n ((toWeakSpace ℝ L).symm v.1), ⟨v, rfl⟩⟩ := by
  let b := Module.Basis.ofVectorSpace ℝ (StrongDual ℝ L)
  have ⟨_, hemb, hdense⟩ := weakSpace_dense_linear_embedding_pi_real b
  exact countable_factor_of_dense_pi_embedding
    (fun (v : WeakSpace ℝ L) (g : StrongDual ℝ L) ↦ g ((toWeakSpace ℝ L).symm v))
    0 (fun _ ↦ by simp) b (weakSpaceHamelMap b) (weakSpaceHamelMap_apply b)
    hemb hdense hM f

/-- Any continuous real-valued function on a Hausdorff locally convex space $L$ in the weak
topology factors continuously through a countable sequence of continuous linear functionals. -/
theorem exists_countable_factor_weakSpace {L : Type*} [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [LocallyConvexSpace ℝ L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T1Space L] (f : C(WeakSpace ℝ L, ℝ)) :
    ∃ (g_seq : ℕ → StrongDual ℝ L)
      (h : C(Set.range (fun v : WeakSpace ℝ L ↦ fun n : ℕ ↦ g_seq n ((toWeakSpace ℝ L).symm v)),
        ℝ)),
      ∀ v : WeakSpace ℝ L,
        f v = h ⟨fun n : ℕ ↦ g_seq n ((toWeakSpace ℝ L).symm v), ⟨v, rfl⟩⟩ := by
  let fM : C((Set.univ : Set (WeakSpace ℝ L)), ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g_seq, h₀, hh₀⟩ := exists_countable_factor_dense_weakSpace dense_univ fM
  let incl : Set.range (fun v : WeakSpace ℝ L ↦ fun n ↦ g_seq n ((toWeakSpace ℝ L).symm v)) →
      Set.range (fun v : (Set.univ : Set (WeakSpace ℝ L)) ↦
        fun n ↦ g_seq n ((toWeakSpace ℝ L).symm v.1)) :=
    fun u ↦ ⟨u.1, let ⟨v, hv⟩ := u.2; ⟨⟨v, Set.mem_univ v⟩, hv⟩⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let h : C(Set.range (fun v : WeakSpace ℝ L ↦ fun n ↦ g_seq n ((toWeakSpace ℝ L).symm v)), ℝ) :=
    h₀.comp ⟨incl, hincl_cont⟩
  refine ⟨g_seq, h, fun v ↦ ?_⟩
  exact hh₀ ⟨v, Set.mem_univ v⟩

end WeakSpaceResults

/-! ### 4. Dense Linear Subspaces of Weak* Dual Spaces -/

section WeakDualSubspaces

/-- The canonical evaluation linear map `WeakDual ℝ E →ₗ[ℝ] (Γ → ℝ)` associated to a Hamel
basis `b` of `E`. -/
noncomputable def weakDualHamelMap {E Γ : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (b : Module.Basis Γ ℝ E) :
    WeakDual ℝ E →ₗ[ℝ] (Γ → ℝ) where
  toFun μ i := μ (b i)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

lemma weakDualHamelMap_def {E Γ : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (b : Module.Basis Γ ℝ E) :
    (weakDualHamelMap b : WeakDual ℝ E → (Γ → ℝ)) = fun μ i ↦ μ (b i) := by
  rw [weakDualHamelMap]; rfl

@[simp]
lemma weakDualHamelMap_apply {E Γ : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (b : Module.Basis Γ ℝ E) (μ : WeakDual ℝ E) (i : Γ) :
    weakDualHamelMap b μ i = μ (b i) := by
  rw [weakDualHamelMap]; rfl

/-- For a topological vector space $E$ with separating continuous dual, the weak* dual space
`WeakDual ℝ E` embeds linearly and homeomorphically as a dense linear subspace of
$\mathbb{R}^\Gamma$ via evaluation on a Hamel basis `b` of $E$. -/
theorem weakDual_dense_linear_embedding_pi_real {E Γ : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [SeparatingDual ℝ E]
    (b : Module.Basis Γ ℝ E) :
    Function.Injective (weakDualHamelMap b) ∧
      Topology.IsEmbedding (weakDualHamelMap b) ∧
      DenseRange (weakDualHamelMap b) := by
  classical
  let φ := weakDualHamelMap b
  have hinj : Function.Injective φ := fun μ ν hμν ↦ by
    apply DFunLike.ext
    intro x
    have hb : (b.repr x).sum (fun i c ↦ c • b i) = x := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    rw [← hb]
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : φ μ i = φ ν i := congrFun hμν i
    simp only [φ, weakDualHamelMap_apply] at hi
    rw [hi]
  have hφ_cont : Continuous φ := continuous_pi fun i ↦ WeakDual.eval_continuous (b i)
  let Ψ : (Γ → ℝ) → (E → ℝ) := fun z x ↦ (b.repr x).sum fun i c ↦ c * z i
  have hΨ_cont : Continuous Ψ := continuous_pi fun x ↦
    continuous_finset_sum' (s := (b.repr x).support) fun i _ ↦
      continuous_const.mul (continuous_apply i)
  have hcomp_eq : Ψ ∘ φ = fun (μ : WeakDual ℝ E) (x : E) ↦ topDualPairing ℝ E μ x := by
    ext μ x
    have hb : (b.repr x).sum (fun i c ↦ c • b i) = x := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    calc
      Ψ (φ μ) x = (b.repr x).sum (fun i c ↦ c * μ (b i)) := rfl
      _ = μ ((b.repr x).sum fun i c ↦ c • b i) := by
        simp [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
      _ = topDualPairing ℝ E μ x := by rw [hb]; rfl
  have hcomp_ind : Topology.IsInducing (Ψ ∘ φ) := by
    rw [hcomp_eq]
    exact (WeakBilin.isEmbedding ContinuousLinearMap.coe_injective).isInducing
  have hind : Topology.IsInducing φ := Topology.IsInducing.of_comp hφ_cont hΨ_cont hcomp_ind
  have hemb : Topology.IsEmbedding φ := ⟨hind, hinj⟩
  have hdense : DenseRange φ := by
    intro z
    rw [mem_closure_iff]
    intro U hUo hzU
    obtain ⟨F, u, hFu, hsub⟩ := isOpen_pi_iff.mp hUo z hzU
    let f : (F → ℝ) →ₗ[ℝ] E :=
      { toFun := fun c ↦ ∑ i : F, c i • b i.1
        map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hcomb : ∑ i ∈ F, (if hi : i ∈ F then c ⟨i, hi⟩ else 0) • b i = 0 := by
        rw [← Finset.sum_coe_sort F (fun i ↦ (if hi : i ∈ F then c ⟨i, hi⟩ else 0) • b i)]
        have hsum : ∑ i : F, (if hi : i.1 ∈ F then c ⟨i.1, hi⟩ else 0) • b i.1 =
            ∑ i : F, c i • b i.1 := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
        exact hsum.trans hc
      have hc_zero := linearIndependent_iff'.mp b.linearIndependent F
        (fun i ↦ if hi : i ∈ F then c ⟨i, hi⟩ else 0) hcomb
      ext i
      have h0 := hc_zero i.1 i.2
      simpa [i.2] using h0
    let ℓ : (F → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun c ↦ ∑ i : F, c i * z i.1
        map_add' := fun c₁ c₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [Finset.mul_sum, mul_assoc] }
    obtain ⟨μ₀, hμ₀⟩ := (SeparatingDual.dualMap_surjective_iff (R := ℝ) (V := E)).mpr hf_inj ℓ
    let μ : WeakDual ℝ E := StrongDual.toWeakDual μ₀
    have hμ_eq : ∀ i ∈ F, μ (b i) = z i := fun i hi ↦ by
      have hsing : f (Pi.single ⟨i, hi⟩ (1 : ℝ)) = b i := by
        simp [f, Pi.single_apply]
      have hval := LinearMap.ext_iff.mp hμ₀ (Pi.single ⟨i, hi⟩ (1 : ℝ))
      have hLHS : (f.dualMap μ₀.toLinearMap) (Pi.single ⟨i, hi⟩ (1 : ℝ)) = μ (b i) := by
        change μ₀ (f (Pi.single ⟨i, hi⟩ (1 : ℝ))) = (StrongDual.toWeakDual μ₀) (b i)
        rw [hsing, StrongDual.toWeakDual_apply]
      have hRHS : ℓ (Pi.single ⟨i, hi⟩ (1 : ℝ)) = z i := by
        simp [ℓ, Pi.single_apply]
      exact hLHS.symm.trans (hval.trans hRHS)
    have hμU : φ μ ∈ U := hsub fun i hi ↦ by
      change μ (b i) ∈ u i
      rw [hμ_eq i hi]
      exact (hFu i hi).2
    exact ⟨φ μ, hμU, mem_range_self μ⟩
  exact ⟨hinj, hemb, hdense⟩

private lemma dense_map_of_dense_submodule {E Γ : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (φ : WeakDual ℝ E →ₗ[ℝ] (Γ → ℝ))
    (hφ_emb : Topology.IsEmbedding φ) (hφ_dense : DenseRange φ)
    {S : Submodule ℝ (WeakDual ℝ E)} (hS : Dense (S : Set (WeakDual ℝ E))) :
    Dense ((S.map φ : Submodule ℝ (Γ → ℝ)) : Set (Γ → ℝ)) := by
  intro w
  rw [mem_closure_iff]
  intro U hUo hwU
  obtain ⟨_, hμ₀U, μ₀, rfl⟩ := hφ_dense.inter_open_nonempty U hUo ⟨w, hwU⟩
  obtain ⟨μ, hμU, hμS⟩ :=
    hS.inter_open_nonempty (φ ⁻¹' U) (hUo.preimage hφ_emb.continuous) ⟨μ₀, hμ₀U⟩
  exact ⟨φ μ, hμU, Submodule.mem_map_of_mem hμS⟩

/-- Every dense linear subspace $S$ of `WeakDual ℝ E` (for a separating-dual space $E$) is
perfectly $\kappa$-normal. -/
theorem isPerfectlyKappaNormal_dense_submodule_weakDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [SeparatingDual ℝ E]
    {S : Submodule ℝ (WeakDual ℝ E)} (hS : Dense (S : Set (WeakDual ℝ E))) :
    IsPerfectlyKappaNormal S := by
  let Γ := Module.Basis.ofVectorSpaceIndex ℝ E
  let b : Module.Basis Γ ℝ E := Module.Basis.ofVectorSpace ℝ E
  let φ := weakDualHamelMap b
  have ⟨_, hemb, hdense⟩ := weakDual_dense_linear_embedding_pi_real b
  have hL_dense := dense_map_of_dense_submodule φ hemb hdense hS
  have hemb_S : Topology.IsEmbedding (φ ∘ (Subtype.val : S → WeakDual ℝ E)) :=
    hemb.comp Topology.IsEmbedding.subtypeVal
  have hdense_S : DenseRange (φ ∘ (Subtype.val : S → WeakDual ℝ E)) := by
    change Dense (Set.range (φ ∘ (Subtype.val : S → WeakDual ℝ E)))
    have hrng : Set.range (φ ∘ (Subtype.val : S → WeakDual ℝ E)) =
        ((S.map φ : Submodule ℝ (Γ → ℝ)) : Set (Γ → ℝ)) := by
      ext z
      rw [Set.mem_range, SetLike.mem_coe, Submodule.mem_map]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨y, hyS, hy⟩ ↦ ⟨⟨y, hyS⟩, hy⟩⟩
    rw [hrng]
    exact hL_dense
  exact (isPerfectlyKappaNormal_pi_real _).of_dense_isEmbedding hemb_S hdense_S

/-- For any dense linear subspace $S \subseteq \mathrm{WeakDual}\ \mathbb{R}\ E$ and any dense
subset $A \subseteq S$, $C^*$-embedding, $C$-embedding, and $G_\delta$-density of $A$ in $S$
are equivalent. -/
theorem tfae_dense_in_dense_submodule_weakDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [SeparatingDual ℝ E]
    {S : Submodule ℝ (WeakDual ℝ E)} (hS : Dense (S : Set (WeakDual ℝ E)))
    {A : Set S} (hA : Dense A) :
    List.TFAE
      [TopologicalSpace.IsCStarEmbedded A,
       TopologicalSpace.IsCEmbedded A,
       IsGδDense A] := by
  let Γ := Module.Basis.ofVectorSpaceIndex ℝ E
  let b : Module.Basis Γ ℝ E := Module.Basis.ofVectorSpace ℝ E
  let φ := weakDualHamelMap b
  have ⟨_, hemb, hdense⟩ := weakDual_dense_linear_embedding_pi_real b
  let L : Submodule ℝ (Γ → ℝ) := S.map φ
  have hL_dense : Dense (L : Set (Γ → ℝ)) := dense_map_of_dense_submodule φ hemb hdense hS
  have himg_eq : φ '' (S : Set (WeakDual ℝ E)) = (L : Set (Γ → ℝ)) := by
    ext z
    rw [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
    rfl
  let e : S ≃ₜ L :=
    (hemb.homeomorphImage (S : Set (WeakDual ℝ E))).trans (Homeomorph.setCongr himg_eq)
  exact tfae_of_homeomorph_dense_linearSubspace hL_dense e hA

/-- Any continuous real-valued function on a dense subset $A$ of a dense linear subspace
$S \subseteq \mathrm{WeakDual}\ \mathbb{R}\ E$ factors continuously through evaluation on a
countable sequence of elements of $E$. -/
theorem exists_countable_factor_dense_in_dense_submodule_weakDual {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [SeparatingDual ℝ E]
    {S : Submodule ℝ (WeakDual ℝ E)} (hS : Dense (S : Set (WeakDual ℝ E)))
    {A : Set S} (hA : Dense A) (f : C(A, ℝ)) :
    ∃ (h_seq : ℕ → E)
      (p : C(Set.range (fun μ : A ↦ fun n : ℕ ↦ μ.1.1 (h_seq n)), ℝ)),
      ∀ μ : A, f μ = p ⟨fun n : ℕ ↦ μ.1.1 (h_seq n), ⟨μ, rfl⟩⟩ := by
  let Γ := Module.Basis.ofVectorSpaceIndex ℝ E
  let b : Module.Basis Γ ℝ E := Module.Basis.ofVectorSpace ℝ E
  let φ := weakDualHamelMap b
  have ⟨_, hemb, hdense⟩ := weakDual_dense_linear_embedding_pi_real b
  let ψ : S → (Γ → ℝ) := fun μ ↦ φ μ.1
  have hψ_emb : Topology.IsEmbedding ψ := hemb.comp Topology.IsEmbedding.subtypeVal
  have hψ_dense : DenseRange ψ := by
    intro w
    rw [mem_closure_iff]
    intro U hUo hwU
    obtain ⟨_, hμ₀U, μ₀, rfl⟩ := hdense.inter_open_nonempty U hUo ⟨w, hwU⟩
    obtain ⟨μ, hμU, hμS⟩ :=
      hS.inter_open_nonempty (φ ⁻¹' U) (hUo.preimage hemb.continuous) ⟨μ₀, hμ₀U⟩
    exact ⟨ψ ⟨μ, hμS⟩, hμU, ⟨⟨μ, hμS⟩, rfl⟩⟩
  exact countable_factor_of_dense_pi_embedding
    (fun (μ : S) (x : E) ↦ μ.1 x) 0 (fun μ ↦ map_zero μ.1)
    b ψ (fun μ i ↦ weakDualHamelMap_apply b μ.1 i) hψ_emb hψ_dense hA f

end WeakDualSubspaces

end Papers.arxiv_2609_14414
