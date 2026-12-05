module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33506.FlooredInvariants
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# One-Point Compactification of Discrete Spaces and Sorgenfrey Line Counterexamples

Formalization of Example 3.10 and Example 3.13 from Section 3 of Mandeep Kumar and Brij Kishore
Tyagi, *On some
bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.lindelofNum_fin_onePoint_discrete`,
  `Papers.arxiv_2610_33506.aleph0_lt_tight_pointwiseQuasicontinuousMap_onePoint_discrete`,
  `Papers.arxiv_2610_33506.onePoint_discrete_normal_compact_tight_gt_aleph0`,
  `Papers.arxiv_2610_33506.onePoint_discreteReal_exm`:
  Example 3.10, failure of Arkhangel'skii's tightness bound on
  $Q_p(\mathrm{OnePoint}\, D, \mathbb{R})$ for any uncountable discrete space $D$.
- `Papers.arxiv_2610_33506.topologicalTightness_le_of_isEmbedding`,
  `Papers.arxiv_2610_33506.tight_pointwiseContinuousMap_le_tight_pointwiseQuasicontinuousMap`,
  `Papers.arxiv_2610_33506.lindelofNum_fin_le_tight_pointwiseContinuousMap`,
  `Papers.arxiv_2610_33506.lindelofNum_sorgenfreyLine`,
  `Papers.arxiv_2610_33506.aleph0_lt_lindelofNum_sorgenfreyLine_prod_self`,
  `Papers.arxiv_2610_33506.lindelofNum_sorgenfreyLine_prod_self_le_tight_pointwiseContinuousMap`,
  `Papers.arxiv_2610_33506.lindelofNum_sorgenfreyLine_lt_tight_pointwiseQuasicontinuousMap`:
  Example 3.13, strict inequality
  $l(\mathbb{R}_\ell) = \aleph_0 < l(\mathbb{R}_\ell^2) \le t(C_p(\mathbb{R}_\ell, \mathbb{R}))
  \le t(Q_p(\mathbb{R}_\ell, \mathbb{R}))$ on the Sorgenfrey line $\mathbb{R}_\ell$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex`:
  - Example 3.10 (, lines 271–293).
  - Example 3.13 (, lines 316–318).

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function Set TopologicalSpace Topology
open scoped Topology

universe u v

namespace Papers.arxiv_2610_33506

/-! ### 1. Example 3.10: Failure of Arkhangel'skii's tightness bound on $Q_p(X, \mathbb{R})$ -/

section OnePointDiscreteExample

/-- For any space $D$ and any $n \in \mathbb{N}$, the finite power $(\mathrm{OnePoint}\, D)^n$
of the Alexandroff one-point compactification is compact and hence Lindelöf:
$l((\mathrm{OnePoint}\, D)^n) = \aleph_0$. -/
theorem lindelofNum_fin_onePoint_discrete (D : Type u) [TopologicalSpace D] (n : ℕ) :
    lindelofNum (Fin n → OnePoint D) = Cardinal.aleph0.{u} := by
  have hL : LindelofSpace (Fin n → OnePoint D) :=
    isLindelof_univ_iff.mp isCompact_univ.isLindelof
  exact (lindelofSpace_iff_lindelofNum_eq_aleph0 (Fin n → OnePoint D)).mp hL

open scoped OnePoint

private noncomputable def onePointDiscFinFun {D : Type u} (M : Set D) (F : Finset ↥M)
    (z : OnePoint D) : ℝ := by
  classical
  exact z.elim 0 (fun d ↦ if hd : d ∈ M then if (⟨d, hd⟩ : ↥M) ∈ F then 1 else 0 else 0)

private lemma onePointDiscFinFun_infty {D : Type u} (M : Set D) (F : Finset ↥M) :
    onePointDiscFinFun M F ∞ = 0 := by
  classical
  rfl

private lemma onePointDiscFinFun_coe_mem {D : Type u} (M : Set D) (F : Finset ↥M) {d : D}
    (hd : d ∈ M) (hdF : (⟨d, hd⟩ : ↥M) ∈ F) :
    onePointDiscFinFun M F d = 1 := by
  classical
  change (if h : d ∈ M then if (⟨d, h⟩ : ↥M) ∈ F then (1 : ℝ) else 0 else 0) = 1
  rw [dite_eq_left hd, ite_eq_left (by simpa using hdF)]

private lemma onePointDiscFinFun_coe_notMem_finset {D : Type u} (M : Set D) (F : Finset ↥M)
    {d : D} (hd : d ∈ M) (hdF : (⟨d, hd⟩ : ↥M) ∉ F) :
    onePointDiscFinFun M F d = 0 := by
  classical
  change (if h : d ∈ M then if (⟨d, h⟩ : ↥M) ∈ F then (1 : ℝ) else 0 else 0) = 0
  rw [dite_eq_left hd, ite_eq_right (by simpa using hdF)]

private lemma onePointDiscFinFun_coe_notMem {D : Type u} (M : Set D) (F : Finset ↥M) {d : D}
    (hd : d ∉ M) :
    onePointDiscFinFun M F d = 0 := by
  classical
  change (if h : d ∈ M then if (⟨d, h⟩ : ↥M) ∈ F then (1 : ℝ) else 0 else 0) = 0
  exact dite_eq_right hd

private noncomputable def onePointDiscFinMap {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (M : Set D) (F : Finset ↥M) :
    PointwiseQuasicontinuousMap (OnePoint D) ℝ := by
  classical
  refine PointwiseQuasicontinuousMap.ofQuasicontinuousMap ⟨onePointDiscFinFun M F, ?_⟩
  refine isQuasicontinuous_of_continuous ?_
  rw [OnePoint.continuous_iff_from_discrete]
  rw [onePointDiscFinFun_infty]
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine ((F.image Subtype.val : Finset D).finite_toSet).subset fun d hd ↦ ?_
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_and_right,
    exists_eq_right]
  by_contra hnot
  apply hd
  by_cases hdM : d ∈ M
  · have hdF : (⟨d, hdM⟩ : ↥M) ∉ F := fun hmem ↦ hnot ⟨hdM, hmem⟩
    exact (onePointDiscFinFun_coe_notMem_finset M F hdM hdF).symm
  · exact (onePointDiscFinFun_coe_notMem M F hdM).symm

private noncomputable def onePointDiscLimitFun {D : Type u} (M : Set D) (z : OnePoint D) : ℝ := by
  classical
  exact z.elim 0 (fun d ↦ if d ∈ M then 1 else 0)

private lemma onePointDiscLimitFun_infty {D : Type u} (M : Set D) :
    onePointDiscLimitFun M ∞ = 0 := by
  classical
  rfl

private lemma onePointDiscLimitFun_coe_mem {D : Type u} (M : Set D) {d : D} (hd : d ∈ M) :
    onePointDiscLimitFun M d = 1 := by
  classical
  change (if d ∈ M then (1 : ℝ) else 0) = 1
  exact ite_eq_left hd

private lemma onePointDiscLimitFun_coe_notMem {D : Type u} (M : Set D) {d : D} (hd : d ∉ M) :
    onePointDiscLimitFun M d = 0 := by
  classical
  change (if d ∈ M then (1 : ℝ) else 0) = 0
  exact ite_eq_right hd

private noncomputable def onePointDiscLimitMap {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] (N : Set D) (hNinf : N.Infinite) :
    PointwiseQuasicontinuousMap (OnePoint D) ℝ := by
  classical
  let M : Set D := Nᶜ
  refine PointwiseQuasicontinuousMap.ofQuasicontinuousMap ⟨onePointDiscLimitFun M, ?_⟩
  intro z
  induction z using OnePoint.rec with
  | infty =>
    rw [isQuasicontinuousAt_iff]
    intro U hUo hinfU V hVo h0V
    have hcomp : IsCompact (((↑) : D → OnePoint D) ⁻¹' U)ᶜ :=
      (OnePoint.isOpen_iff_of_mem' hinfU).mp hUo |>.1
    have hfin : (((↑) : D → OnePoint D) ⁻¹' U)ᶜ.Finite := isCompact_iff_finite.mp hcomp
    obtain ⟨n, hnN, hnU⟩ := (hNinf.sdiff hfin).nonempty
    have hn_in_U : (n : OnePoint D) ∈ U := by
      by_contra hnot
      exact hnU hnot
    have hnM : n ∉ M := fun hnMc ↦ hnMc hnN
    let G : Set (OnePoint D) := {(n : OnePoint D)}
    have hGo : IsOpen G := by
      rw [show G = ((↑) : D → OnePoint D) '' ({n} : Set D) from (Set.image_singleton).symm,
        OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    refine ⟨G, hGo, ⟨n, rfl⟩, Set.singleton_subset_iff.mpr hn_in_U, ?_⟩
    rintro y rfl
    change onePointDiscLimitFun M n ∈ V
    rw [onePointDiscLimitFun_coe_notMem M hnM, ← onePointDiscLimitFun_infty M]
    exact h0V
  | coe d =>
    have hcont : ContinuousAt (onePointDiscLimitFun M) d := by
      rw [OnePoint.continuousAt_coe]
      exact continuous_of_discreteTopology.continuousAt
    exact hcont.isQuasicontinuousAt

/-- For any uncountable discrete space $D$,
the tightness of $Q_p(\mathrm{OnePoint}\, D, \mathbb{R})$ is strictly uncountable. -/
theorem aleph0_lt_tight_pointwiseQuasicontinuousMap_onePoint_discrete (D : Type u)
    [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    Cardinal.aleph0.{u} < tight (PointwiseQuasicontinuousMap (OnePoint D) ℝ) := by
  classical
  let N : Set D := Set.range (Infinite.natEmbedding D)
  let M : Set D := Nᶜ
  have hNcnt : N.Countable := Set.countable_range _
  have hNinf : N.Infinite := Set.infinite_range_of_injective (Infinite.natEmbedding D).injective
  have hMunc : Uncountable ↥M := by
    rw [← not_countable_iff]
    intro hMcnt
    have hMc : M.Countable := Set.countable_coe_iff.mp hMcnt
    have hUc : (Set.univ : Set D).Countable := by
      rw [show (Set.univ : Set D) = M ∪ N by simp [M]]
      exact hMc.union hNcnt
    exact not_countable_iff.mpr ‹Uncountable D› (Set.countable_univ_iff.mp hUc)
  let h : PointwiseQuasicontinuousMap (OnePoint D) ℝ := onePointDiscLimitMap N hNinf
  let A : Set (PointwiseQuasicontinuousMap (OnePoint D) ℝ) := Set.range (onePointDiscFinMap M)
  have hhA : h ∈ closure A := by
    rw [mem_closure_iff]
    intro W hWo hWh
    rcases (PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder h).mem_iff.mp (hWo.mem_nhds hWh)
      with ⟨l, hl, hlW⟩
    let F₀ : Finset ↥M :=
      (l.filterMap fun p ↦ OnePoint.rec none
        (fun d ↦ if hd : d ∈ M then some (⟨d, hd⟩ : ↥M) else none) p.1).toFinset
    refine ⟨onePointDiscFinMap M F₀, hlW ?_, ⟨F₀, rfl⟩⟩
    rw [PointwiseQuasicontinuousMap.mem_cylinder]
    intro p hp
    cases hp1 : p.1 using OnePoint.rec with
    | infty =>
      change onePointDiscFinFun M F₀ ∞ ∈ p.2
      rw [onePointDiscFinFun_infty]
      have hhp : h p.1 = 0 := by rw [hp1]; exact onePointDiscLimitFun_infty M
      rw [← hhp]
      exact (hl p hp).2
    | coe d =>
      change onePointDiscFinFun M F₀ d ∈ p.2
      by_cases hdM : d ∈ M
      · have hdF : (⟨d, hdM⟩ : ↥M) ∈ F₀ := by
          rw [List.mem_toFinset, List.mem_filterMap]
          refine ⟨p, hp, ?_⟩
          rw [hp1]
          exact dite_eq_left hdM
        rw [onePointDiscFinFun_coe_mem M F₀ hdM hdF]
        have hhp : h p.1 = 1 := by
          rw [hp1]
          change onePointDiscLimitFun M d = 1
          exact onePointDiscLimitFun_coe_mem M hdM
        rw [← hhp]
        exact (hl p hp).2
      · rw [onePointDiscFinFun_coe_notMem M F₀ hdM]
        have hhp : h p.1 = 0 := by
          rw [hp1]
          change onePointDiscLimitFun M d = 0
          exact onePointDiscLimitFun_coe_notMem M hdM
        rw [← hhp]
        exact (hl p hp).2
  have hnot_cnt : ∀ B ⊆ A, #B ≤ Cardinal.aleph0.{u} → h ∉ closure B := by
    intro B hBA hBcard hcl
    have hBcnt : B.Countable := Cardinal.mk_le_aleph0_iff.mp hBcard
    have : Countable ↥B := hBcnt.to_subtype
    choose F hF using fun g : ↥B ↦ hBA g.2
    let S : Set ↥M := ⋃ g : ↥B, (F g : Set ↥M)
    have hScnt : S.Countable := Set.countable_iUnion fun g ↦ (F g).countable_toSet
    have hSne : S ≠ Set.univ := fun heq ↦
      not_countable_iff.mpr hMunc (Set.countable_univ_iff.mp (heq ▸ hScnt))
    rcases (Set.ne_univ_iff_exists_notMem _).mp hSne with ⟨m₀, hm₀S⟩
    let U : Set (PointwiseQuasicontinuousMap (OnePoint D) ℝ) :=
      PointwiseQuasicontinuousMap.subbaseSet (m₀.1 : OnePoint D) (Set.Ioo (1 / 2 : ℝ) (3 / 2))
    have hUo : IsOpen U := PointwiseQuasicontinuousMap.isOpen_subbaseSet isOpen_Ioo
    have hhU : h ∈ U := by
      rw [PointwiseQuasicontinuousMap.mem_subbaseSet]
      change onePointDiscLimitFun M m₀.1 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)
      rw [onePointDiscLimitFun_coe_mem M m₀.2]
      norm_num
    rcases mem_closure_iff.mp hcl U hUo hhU with ⟨g, hgU, hgB⟩
    have hm₀F : m₀ ∉ F ⟨g, hgB⟩ := fun hmem ↦ hm₀S (Set.mem_iUnion.mpr ⟨⟨g, hgB⟩, hmem⟩)
    have hg0 : g (m₀.1 : OnePoint D) = 0 := by
      have hg_eq : onePointDiscFinMap M (F ⟨g, hgB⟩) = g := hF ⟨g, hgB⟩
      rw [← hg_eq]
      change onePointDiscFinFun M (F ⟨g, hgB⟩) m₀.1 = 0
      exact onePointDiscFinFun_coe_notMem_finset M (F ⟨g, hgB⟩) m₀.2 hm₀F
    rw [PointwiseQuasicontinuousMap.mem_subbaseSet, hg0] at hgU
    linarith [hgU.1]
  by_contra! hle
  have htt : topologicalTightness (PointwiseQuasicontinuousMap (OnePoint D) ℝ) ≤
      Cardinal.aleph0.{u} :=
    (topologicalTightness_le_tight _).trans hle
  obtain ⟨B, hBA, hBcard, hcl⟩ := (topologicalTightness_le_iff.mp htt) hhA
  exact hnot_cnt B hBA hBcard hcl

/-- For any uncountable
discrete space $D$, $X = \mathrm{OnePoint}\, D$ is compact Hausdorff and normal with
$l(X^n) = \aleph_0$ for all $n \in \mathbb{N}$, yet $\aleph_0 < t(Q_p(X, \mathbb{R}))$. -/
theorem onePoint_discrete_normal_compact_tight_gt_aleph0 (D : Type u) [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] :
    T2Space (OnePoint D) ∧ CompactSpace (OnePoint D) ∧ NormalSpace (OnePoint D) ∧
      (∀ n : ℕ, lindelofNum (Fin n → OnePoint D) = Cardinal.aleph0.{u}) ∧
      Cardinal.aleph0.{u} < tight (PointwiseQuasicontinuousMap (OnePoint D) ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance, lindelofNum_fin_onePoint_discrete D,
    aleph0_lt_tight_pointwiseQuasicontinuousMap_onePoint_discrete D⟩

/-- Concrete specialization on the Alexandroff
one-point compactification of discrete $\mathbb{R}$ (`WithDiscreteTopology ℝ`). -/
theorem onePoint_discreteReal_exm :
    T2Space (OnePoint (WithDiscreteTopology ℝ)) ∧
      CompactSpace (OnePoint (WithDiscreteTopology ℝ)) ∧
      NormalSpace (OnePoint (WithDiscreteTopology ℝ)) ∧
      (∀ n : ℕ, lindelofNum (Fin n → OnePoint (WithDiscreteTopology ℝ)) = Cardinal.aleph0) ∧
      Cardinal.aleph0 <
        tight (PointwiseQuasicontinuousMap (OnePoint (WithDiscreteTopology ℝ)) ℝ) := by
  have hunc : Uncountable (WithDiscreteTopology ℝ) :=
    (WithTopology.toTopology_injective (⊥ : TopologicalSpace ℝ)).uncountable
  exact @onePoint_discrete_normal_compact_tight_gt_aleph0 (WithDiscreteTopology ℝ) _ _ hunc

end OnePointDiscreteExample

/-! ### 2. Example 3.13: $l(\mathbb{R}_\ell) < t(Q_p(\mathbb{R}_\ell, \mathbb{R}))$ -/

section SorgenfreyExample

/-- Monotonicity of topological tightness under topological embeddings. -/
theorem topologicalTightness_le_of_isEmbedding {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    topologicalTightness X ≤ topologicalTightness Y := by
  rw [topologicalTightness_le_iff]
  intro A x hx
  have hfx : f x ∈ closure (f '' A) := by
    rw [hf.isInducing.closure_eq_preimage_closure_image] at hx
    exact hx
  obtain ⟨B', hB'sub, hB'card, hfxB'⟩ := (topologicalTightness_le_iff.mp le_rfl) hfx
  let B : Set X := f ⁻¹' B' ∩ A
  have himg : f '' B = B' := by
    ext y
    simp only [B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x', ⟨hx'B', -⟩, rfl⟩; exact hx'B'
    · intro hyB'
      obtain ⟨x', hx'A, rfl⟩ := hB'sub hyB'
      exact ⟨x', ⟨hyB', hx'A⟩, rfl⟩
  have hBcard : #B ≤ topologicalTightness Y := by
    rw [← Cardinal.mk_image_eq hf.injective (s := B), himg]
    exact hB'card
  have hxB : x ∈ closure B := by
    rw [hf.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, himg]
    exact hfxB'
  exact ⟨B, Set.inter_subset_right, hBcard, hxB⟩

/-- For any spaces $X, Y$, $t(C_p(X, Y)) \le t(Q_p(X, Y))$ via the canonical embedding
$C_p(X, Y) \hookrightarrow Q_p(X, Y)$. -/
theorem tight_pointwiseContinuousMap_le_tight_pointwiseQuasicontinuousMap (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] :
    tight (PointwiseContinuousMap X Y) ≤ tight (PointwiseQuasicontinuousMap X Y) := by
  rw [tight_eq_max, tight_eq_max]
  exact max_le_max le_rfl
    (topologicalTightness_le_of_isEmbedding
      PointwiseQuasicontinuousMap.isEmbedding_ofPointwiseContinuousMap)

/-- Pytkeev's theorem (upper direction for $C_p(X, \mathbb{R})$): for any completely regular
space $X$ and any $n \in \mathbb{N}$, $l(X^n) \le t(C_p(X, \mathbb{R}))$. -/
theorem lindelofNum_fin_le_tight_pointwiseContinuousMap (X : Type u) [TopologicalSpace X]
    [CompletelyRegularSpace X] (n : ℕ) :
    lindelofNum (Fin n → X) ≤ tight (PointwiseContinuousMap X ℝ) := by
  classical
  let κ : Cardinal.{u} := tight (PointwiseContinuousMap X ℝ)
  have hκ_inf : Cardinal.aleph0.{u} ≤ κ := aleph0_le_tight _
  have hκ_tt : topologicalTightness (PointwiseContinuousMap X ℝ) ≤ κ :=
    topologicalTightness_le_tight _
  rw [lindelofNum_eq_max]
  refine max_le hκ_inf ?_
  rw [lindelofDegree_le_iff]
  intro 𝒰 h𝒰
  let c₀ : PointwiseContinuousMap X ℝ := PointwiseContinuousMap.const X 0
  let ℰ : Set (Finset (Set X)) :=
    {μ : Finset (Set X) |
      (∀ V ∈ μ, IsOpen V) ∧
      ∀ v : Fin n → Set X, (∀ i, v i ∈ μ) → ∃ G ∈ 𝒰, Set.pi Set.univ v ⊆ G}
  let A_of : Finset (Set X) → Set (PointwiseContinuousMap X ℝ) :=
    fun μ ↦ {f : PointwiseContinuousMap X ℝ | ∀ x : X, x ∉ ⋃ V ∈ μ, V → f x = 1}
  let A : Set (PointwiseContinuousMap X ℝ) := ⋃ μ ∈ ℰ, A_of μ
  have hc₀A : c₀ ∈ closure A := by
    rw [mem_closure_iff]
    intro W hWo hWc₀
    rcases PointwiseContinuousMap.isInducing_coeFn.isOpen_iff.mp hWo with ⟨W', hW'o, rfl⟩
    rcases isOpen_pi_iff.mp hW'o c₀ hWc₀ with ⟨K, U, hKU, hKW'⟩
    have hex_xi : ∀ ξ : Fin n → ↥K,
        ∃ (G : Set (Fin n → X)) (V : Fin n → Set X),
          G ∈ 𝒰 ∧ (∀ i, IsOpen (V i) ∧ (ξ i).1 ∈ V i) ∧ Set.pi Set.univ V ⊆ G := by
      intro ξ
      obtain ⟨G, hG𝒰, hξG⟩ := h𝒰.exists_mem fun i ↦ (ξ i).1
      rcases isOpen_pi_iff.mp (h𝒰.isOpen hG𝒰) (fun i ↦ (ξ i).1) hξG with ⟨I, t, hIt, hIG⟩
      let V : Fin n → Set X := fun i ↦ if i ∈ I then t i else Set.univ
      refine ⟨G, V, hG𝒰, fun i ↦ ?_, fun y hy ↦ hIG fun i hiI ↦ ?_⟩
      · by_cases hi : i ∈ I
        · simp only [V, ite_eq_left hi]; exact hIt i hi
        · simp only [V, ite_eq_right hi]; exact ⟨isOpen_univ, Set.mem_univ _⟩
      · have hyi : y i ∈ V i := hy i (Set.mem_univ i)
        dsimp only [V] at hyi
        rwa [ite_eq_left (Finset.mem_coe.mp hiI)] at hyi
    choose G V hG𝒰 hV hVG using hex_xi
    let θ_K : Finset (Set X) :=
      (Finset.univ : Finset (Fin n → ↥K)).biUnion fun ξ ↦
        (Finset.univ : Finset (Fin n)).image (V ξ)
    let W_pt : X → Set X := fun x ↦ ⋂ O ∈ θ_K.filter (fun O ↦ x ∈ O), O
    have hW_pt_open : ∀ x : X, IsOpen (W_pt x) := fun x ↦
      isOpen_biInter_finset fun O hO ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hO).1 with ⟨ξ, -, hOimg⟩
        rcases Finset.mem_image.mp hOimg with ⟨i, -, rfl⟩
        exact (hV ξ i).1
    have hW_pt_mem : ∀ x : X, x ∈ W_pt x := fun x ↦
      Set.mem_iInter₂.mpr fun O hO ↦ (Finset.mem_filter.mp hO).2
    let μ_K : Finset (Set X) := K.image W_pt
    have hμ_K : μ_K ∈ ℰ := by
      refine ⟨?_, ?_⟩
      · intro O hO
        rcases Finset.mem_image.mp hO with ⟨x, -, rfl⟩
        exact hW_pt_open x
      · intro v hv
        choose x hxK hxv using fun i ↦ Finset.mem_image.mp (hv i)
        let ξ : Fin n → ↥K := fun i ↦ ⟨x i, hxK i⟩
        refine ⟨G ξ, hG𝒰 ξ, (Set.pi_mono fun i _ ↦ ?_).trans (hVG ξ)⟩
        rw [← hxv i]
        refine Set.iInter₂_subset (V ξ i) (Finset.mem_filter.mpr ⟨?_, (hV ξ i).2⟩)
        exact Finset.mem_biUnion.mpr
          ⟨ξ, Finset.mem_univ ξ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let U_K : Set X := ⋃ O ∈ μ_K, O
    have hUK_open : IsOpen U_K :=
      isOpen_biUnion fun O hO ↦ (Finset.mem_image.mp hO).elim fun x ⟨_, hx⟩ ↦
        hx ▸ hW_pt_open x
    have hK_sub_UK : ∀ x ∈ K, x ∈ U_K := fun x hxK ↦
      Set.mem_iUnion₂.mpr ⟨W_pt x, Finset.mem_image_of_mem _ hxK, hW_pt_mem x⟩
    choose φ hφc hφ0 hφ1 using fun x : ↥K ↦
      CompletelyRegularSpace.completely_regular_isOpen x.1 U_K hUK_open (hK_sub_UK x.1 x.2)
    let gFun : X → ℝ := fun y ↦ ∏ x ∈ K.attach, ((φ x y : unitInterval) : ℝ)
    have hgCont : Continuous gFun :=
      continuous_finsetProd K.attach fun x _ ↦ continuous_subtype_val.comp (hφc x)
    let g : PointwiseContinuousMap X ℝ := PointwiseContinuousMap.ofContinuousMap ⟨gFun, hgCont⟩
    have hg_mem_A : g ∈ A := by
      refine Set.mem_iUnion₂.mpr ⟨μ_K, hμ_K, fun y hy ↦ ?_⟩
      change ∏ x ∈ K.attach, ((φ x y : unitInterval) : ℝ) = 1
      refine Finset.prod_eq_one fun x _ ↦ ?_
      have h1 : φ x y = 1 := hφ1 x hy
      simp [h1]
    have hg_mem_W : g ∈ DFunLike.coe ⁻¹' W' := by
      refine hKW' fun x hxK ↦ ?_
      have hgx : g x = 0 := by
        change ∏ z ∈ K.attach, ((φ z x : unitInterval) : ℝ) = 0
        refine Finset.prod_eq_zero (Finset.mem_attach K ⟨x, hxK⟩) ?_
        simp [hφ0 ⟨x, hxK⟩]
      rw [hgx]
      exact (hKU x hxK).2
    exact ⟨g, hg_mem_W, hg_mem_A⟩
  obtain ⟨B, hBA, hBcard, hc₀B⟩ := (topologicalTightness_le_iff.mp hκ_tt) hc₀A
  choose μ hμℰ hBμ using fun f : ↥B ↦ Set.mem_iUnion₂.mp (hBA f.2)
  choose G hG𝒰 hVG using fun (f : ↥B) (v : Fin n → ↥(μ f : Set (Set X))) ↦
    (hμℰ f).2 (fun i ↦ (v i).1) fun i ↦ (v i).2
  let idx : (Σ f : ↥B, Fin n → ↥(μ f : Set (Set X))) → Set (Fin n → X) :=
    fun p ↦ G p.1 p.2
  have hcard : #(Set.range idx) ≤ κ := by
    have h1 := Cardinal.sum_le_lift_mk_mul_iSup
      (fun f : ↥B ↦ #(Fin n → ↥(μ f : Set (Set X))))
    rw [Cardinal.lift_id] at h1
    have h2 : ⨆ f : ↥B, #(Fin n → ↥(μ f : Set (Set X))) ≤ Cardinal.aleph0.{u} :=
      ciSup_le' fun f ↦ (Cardinal.lt_aleph0_of_finite _).le
    have hdom : #(Σ f : ↥B, Fin n → ↥(μ f : Set (Set X))) ≤ κ := by
      rw [Cardinal.mk_sigma]
      calc
        Cardinal.sum (fun f : ↥B ↦ #(Fin n → ↥(μ f : Set (Set X))))
            ≤ #↥B * ⨆ f : ↥B, #(Fin n → ↥(μ f : Set (Set X))) := h1
        _ ≤ κ * Cardinal.aleph0.{u} := mul_le_mul' hBcard h2
        _ = κ := Cardinal.mul_eq_left hκ_inf hκ_inf Cardinal.aleph0_ne_zero
    exact Cardinal.mk_range_le.trans hdom
  refine ⟨Set.range idx, by rintro _ ⟨p, rfl⟩; exact hG𝒰 p.1 p.2, hcard, ?_⟩
  ext x
  simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
  let S_x : Set X := (Finset.univ.image x : Finset X)
  let O : Set (PointwiseContinuousMap X ℝ) :=
    PointwiseContinuousMap.setSubbaseSet S_x (Set.Iio (1 / 2 : ℝ))
  have hOo : IsOpen O :=
    PointwiseContinuousMap.isOpen_setSubbaseSet_of_finite (Finset.finite_toSet _) isOpen_Iio
  have hc₀O : c₀ ∈ O := by
    rw [PointwiseContinuousMap.mem_setSubbaseSet]
    intro y _
    change (0 : ℝ) < 1 / 2
    norm_num
  rcases mem_closure_iff.mp hc₀B O hOo hc₀O with ⟨f, hfO, hfB⟩
  rw [PointwiseContinuousMap.mem_setSubbaseSet] at hfO
  have hxi_in : ∀ i : Fin n, ∃ V ∈ μ ⟨f, hfB⟩, x i ∈ V := by
    intro i
    have hfi : f (x i) < 1 / 2 := hfO (Finset.mem_image_of_mem x (Finset.mem_univ i))
    by_contra hnot
    have hnot_u : x i ∉ ⋃ V ∈ μ ⟨f, hfB⟩, V := fun hmem ↦ by
      rcases Set.mem_iUnion₂.mp hmem with ⟨V, hVμ, hxiV⟩
      exact hnot ⟨V, hVμ, hxiV⟩
    have h1 : f (x i) = 1 := hBμ ⟨f, hfB⟩ (x i) hnot_u
    linarith
  choose v hvμ hxv using hxi_in
  exact ⟨⟨⟨f, hfB⟩, fun i ↦ ⟨v i, hvμ i⟩⟩, hVG ⟨f, hfB⟩ (fun i ↦ ⟨v i, hvμ i⟩)
    fun i _ ↦ hxv i⟩

/-- On the Sorgenfrey line $\mathbb{R}_\ell$, $l(\mathbb{R}_\ell) = \aleph_0$. -/
theorem lindelofNum_sorgenfreyLine : lindelofNum SorgenfreyLine = Cardinal.aleph0 :=
  (lindelofSpace_iff_lindelofNum_eq_aleph0 SorgenfreyLine).mp SorgenfreyLine.lindelofSpace

/-- The Sorgenfrey plane satisfies $\aleph_0 < l(\mathbb{R}_\ell \times \mathbb{R}_\ell)$. -/
theorem aleph0_lt_lindelofNum_sorgenfreyLine_prod_self :
    Cardinal.aleph0 < lindelofNum (SorgenfreyLine × SorgenfreyLine) := by
  rw [lindelofNum_eq_max]
  exact lt_max_of_lt_right SorgenfreyLine.aleph0_lt_lindelofDegree_prod_self

/-- On the Sorgenfrey line, $l(\mathbb{R}_\ell \times \mathbb{R}_\ell) \le t(C_p(\mathbb{R}_\ell,
\mathbb{R}))$. -/
theorem lindelofNum_sorgenfreyLine_prod_self_le_tight_pointwiseContinuousMap :
    lindelofNum (SorgenfreyLine × SorgenfreyLine) ≤
      tight (PointwiseContinuousMap SorgenfreyLine ℝ) := by
  have heq : lindelofDegree (SorgenfreyLine × SorgenfreyLine) =
      lindelofDegree (Fin 2 → SorgenfreyLine) :=
    (Homeomorph.finTwoArrow (X := SorgenfreyLine)).symm.lindelofDegree_eq
  rw [lindelofNum_eq_max, heq, ← lindelofNum_eq_max]
  exact lindelofNum_fin_le_tight_pointwiseContinuousMap SorgenfreyLine 2

/-- On the Sorgenfrey line $\mathbb{R}_\ell$,
$l(\mathbb{R}_\ell) = \aleph_0 < t(Q_p(\mathbb{R}_\ell, \mathbb{R}))$, so equality need not
hold in $l(X) \le t(Q_p(X, Y))$. -/
theorem lindelofNum_sorgenfreyLine_lt_tight_pointwiseQuasicontinuousMap :
    lindelofNum SorgenfreyLine < tight (PointwiseQuasicontinuousMap SorgenfreyLine ℝ) :=
  calc
    lindelofNum SorgenfreyLine = Cardinal.aleph0 := lindelofNum_sorgenfreyLine
    _ < lindelofNum (SorgenfreyLine × SorgenfreyLine) :=
      aleph0_lt_lindelofNum_sorgenfreyLine_prod_self
    _ ≤ tight (PointwiseContinuousMap SorgenfreyLine ℝ) :=
      lindelofNum_sorgenfreyLine_prod_self_le_tight_pointwiseContinuousMap
    _ ≤ tight (PointwiseQuasicontinuousMap SorgenfreyLine ℝ) :=
      tight_pointwiseContinuousMap_le_tight_pointwiseQuasicontinuousMap SorgenfreyLine ℝ

end SorgenfreyExample

end Papers.arxiv_2610_33506
