module

public import PaperLib.Topology.DomainTopology.WeaklyHausdorff
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Coherence and Weak Hausdorffness of Smyth Powerspaces

Formalization of Section 3 (Definition 3.1 through Corollary 3.7) of Rongqi Xiao and Xiaodong Jia,
"Coherence of Smyth powerspaces" (`arXiv:2607.05828`, 2026-07-07).

## Main declarations

- `Papers.arxiv_2607_05828.SmythFull`, `Papers.arxiv_2607_05828.SmythSpace`: the full Smyth
  powerspace $\mathcal{Q}_v(X)$ of all compact saturated subsets and the nonempty Smyth powerspace
  $\mathcal{Q}^*_v(X)$ equipped with the upper Vietoris topology.
- `Papers.arxiv_2607_05828.t2_iff_t1_and_weaklyHausdorff`,
  `Papers.arxiv_2607_05828.alexandrov_weaklyHausdorff`,
  `Papers.arxiv_2607_05828.coherent_locallyCompact_sober_weaklyHausdorff`: basic examples of
  weakly Hausdorff spaces (Hausdorff/$T_1$ characterization, Alexandroff posets, and coherent
  locally compact sober spaces).
- `Papers.arxiv_2607_05828.TopAdjoin`, `Papers.arxiv_2607_05828.topAdjoin_coherent_iff`,
  `Papers.arxiv_2607_05828.topAdjoin_weaklyHausdorff_iff`,
  `Papers.arxiv_2607_05828.smythFullHomeomorphTopAdjoin`,
  `Papers.arxiv_2607_05828.smythSpace_coherent_iff_smythFull`,
  `Papers.arxiv_2607_05828.smythSpace_weaklyHausdorff_iff_smythFull`: adding a top element
  $X^\top$ and the equivalence between $\mathcal{Q}^*_v(X)$ and $\mathcal{Q}_v(X)$.
- `Papers.arxiv_2607_05828.smythInter`, `Papers.arxiv_2607_05828.continuous_smythInter`:
  continuity of binary intersection $\cap : \mathcal{Q}_v(X) \times \mathcal{Q}_v(X) \to
  \mathcal{Q}_v(X)$ for coherent weakly Hausdorff spaces.
- `Papers.arxiv_2607_05828.coherent_of_smythFull_coherent`,
  `Papers.arxiv_2607_05828.weaklyHausdorff_of_smythFull_weaklyHausdorff`,
  `Papers.arxiv_2607_05828.coherent_and_weaklyHausdorff_tfae`,
  `Papers.arxiv_2607_05828.smythSpace_stronglyWellFiltered_of_t2`: reflection of coherence and
  weak Hausdorffness from Smyth powerspaces, the main equivalence theorem, and strong
  well-filteredness of $\mathcal{Q}^*_v(X)$ for Hausdorff $X$.

## Source correspondence

- `main.tex` (`arXiv:2607.05828`, Section 3):
  - Definition 3.1 (lines 148–150): `TopologicalSpace.WeaklyHausdorffSpace`.
  - Example 3.2 (lines 152–158): `t2_iff_t1_and_weaklyHausdorff`,
    `alexandrov_weaklyHausdorff`, `coherent_locallyCompact_sober_weaklyHausdorff`.
  - Remark 3.3 (`\label{remark-adding-top}`, lines 161–169): `TopAdjoin`,
    `topAdjoin_coherent_iff`, `topAdjoin_weaklyHausdorff_iff`, `smythFullHomeomorphTopAdjoin`,
    `smythSpace_coherent_iff_smythFull`, `smythSpace_weaklyHausdorff_iff_smythFull`.
  - Lemma 3.4 (`\label{lem:cap-continuous}`, lines 174–199): `smythInter`,
    `continuous_smythInter`.
  - Proposition 3.5 (`\label{prop:Qcoh/wh-Xcoh/wh}`, lines 201–216):
    `coherent_of_smythFull_coherent`, `coherent_of_smythSpace_coherent`,
    `weaklyHausdorff_of_smythFull_weaklyHausdorff`, `weaklyHausdorff_of_smythSpace_weaklyHausdorff`.
  - Theorem 3.6 (`\label{thm:coherence-of-Qv}`, lines 221–251):
    `coherent_and_weaklyHausdorff_tfae`.
  - Corollary 3.7 (lines 258–264): `smythSpace_stronglyWellFiltered_of_t2`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2607_05828

/-! ### Smyth powerspaces $\mathcal{Q}_v(X)$ and $\mathcal{Q}^*_v(X)$ -/

/-- The full Smyth powerspace $\mathcal{Q}_v(X)$ of all compact saturated subsets of $X$
equipped with the upper Vietoris topology. -/
abbrev SmythFull (X : Type*) [TopologicalSpace X] : Type _ :=
  UpperVietorisSpace {K : Set X | IsCompactSaturated K}

/-- The nonempty Smyth powerspace $\mathcal{Q}^*_v(X)$ of all nonempty compact saturated subsets
of $X$ equipped with the upper Vietoris topology. -/
abbrev SmythSpace (X : Type*) [TopologicalSpace X] : Type _ :=
  UpperVietorisSpace (nonemptyCompactSaturateds X)

/-! ### Examples of weakly Hausdorff spaces -/

section Examples

/-- A topological space is Hausdorff if and only if it is $T_1$ and weakly Hausdorff. -/
theorem t2_iff_t1_and_weaklyHausdorff (X : Type*) [TopologicalSpace X] :
    T2Space X ↔ T1Space X ∧ WeaklyHausdorffSpace X :=
  t2Space_iff_t1Space_and_weaklyHausdorffSpace

/-- Every poset equipped with the Alexandroff topology of upper sets is weakly Hausdorff. -/
theorem alexandrov_weaklyHausdorff (P : Type*) [Preorder P] :
    WeaklyHausdorffSpace (WithUpperSet P) :=
  WeaklyHausdorffSpace.of_alexandrovDiscrete

/-- Every coherent, locally compact, sober space is weakly Hausdorff. -/
theorem coherent_locallyCompact_sober_weaklyHausdorff (X : Type*) [TopologicalSpace X]
    [IsCoherentSpace X] [LocallyCompactSpace X] [QuasiSober X] :
    WeaklyHausdorffSpace X := by
  have hWF : IsWellFilteredSpace X := IsWellFilteredSpace.of_quasiSober
  refine ⟨fun Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦ ?_⟩
  let Nbh : Set X → Set (Set X) := fun Q ↦
    {K : Set X | IsCompactSaturated K ∧ ∃ U : Set X, IsOpen U ∧ Q ⊆ U ∧ U ⊆ K}
  have hNbh_filt : ∀ {Q : Set X}, IsCompactSaturated Q → IsFilteredFamily (Nbh Q) := by
    intro Q hQ
    obtain ⟨K₀, hK₀c, hQ_int, _⟩ :=
      exists_compact_between hQ.isCompact isOpen_univ (subset_univ Q)
    refine ⟨⟨nhdsKer K₀, hK₀c.isCompactSaturated_nhdsKer, interior K₀, isOpen_interior,
      hQ_int, interior_subset.trans subset_nhdsKer⟩, ?_⟩
    rintro K₁ ⟨hK₁, U₁, hU₁o, hQU₁, hU₁K₁⟩ K₂ ⟨hK₂, U₂, hU₂o, hQU₂, hU₂K₂⟩
    exact ⟨K₁ ∩ K₂, ⟨hK₁.inter hK₂, U₁ ∩ U₂, hU₁o.inter hU₂o,
      subset_inter hQU₁ hQU₂, inter_subset_inter hU₁K₁ hU₂K₂⟩,
      inter_subset_left, inter_subset_right⟩
  have hNbh_sInter : ∀ {Q : Set X}, IsCompactSaturated Q → ⋂₀ (Nbh Q) = Q := by
    intro Q hQ
    refine Subset.antisymm (fun x hx ↦ ?_) (subset_sInter fun _ ⟨_, U, _, hQU, hUK⟩ ↦ hQU.trans hUK)
    by_contra hxQ
    have hQ_eq : nhdsKer Q = Q := by
      refine Subset.antisymm (fun y hy ↦ ?_) subset_nhdsKer
      obtain ⟨z, hz, hyz⟩ := mem_nhdsKer_iff_specializes.mp hy
      exact hQ.stableUnderGeneralization hyz hz
    have hx_not : x ∉ nhdsKer Q := by rwa [hQ_eq]
    rw [mem_nhdsKer] at hx_not
    push Not at hx_not
    obtain ⟨V, hVo, hQV, hxV⟩ := hx_not
    obtain ⟨C, hCc, hQ_int, hCV⟩ := exists_compact_between hQ.isCompact hVo hQV
    have hK_mem : nhdsKer C ∈ Nbh Q :=
      ⟨hCc.isCompactSaturated_nhdsKer, interior C, isOpen_interior,
        hQ_int, interior_subset.trans subset_nhdsKer⟩
    have hxC : x ∈ nhdsKer C := mem_sInter.mp hx (nhdsKer C) hK_mem
    exact hxV (hVo.nhdsKer_subset.mpr hCV hxC)
  let ℱ : Set (Set X) := {M : Set X | ∃ K₁ ∈ Nbh Q₁, ∃ K₂ ∈ Nbh Q₂, M = K₁ ∩ K₂}
  have hℱ_filt : IsFilteredFamily ℱ := by
    obtain ⟨K₁₀, hK₁₀⟩ := (hNbh_filt hQ₁).nonempty
    obtain ⟨K₂₀, hK₂₀⟩ := (hNbh_filt hQ₂).nonempty
    refine ⟨⟨K₁₀ ∩ K₂₀, K₁₀, hK₁₀, K₂₀, hK₂₀, rfl⟩, ?_⟩
    rintro _ ⟨K₁, hK₁, K₂, hK₂, rfl⟩ _ ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    obtain ⟨M₁, hM₁, hM₁K, hM₁L⟩ := (hNbh_filt hQ₁).directedOn K₁ hK₁ L₁ hL₁
    obtain ⟨M₂, hM₂, hM₂K, hM₂L⟩ := (hNbh_filt hQ₂).directedOn K₂ hK₂ L₂ hL₂
    exact ⟨M₁ ∩ M₂, ⟨M₁, hM₁, M₂, hM₂, rfl⟩,
      inter_subset_inter hM₁K hM₂K, inter_subset_inter hM₁L hM₂L⟩
  have hℱ_cs : ∀ M ∈ ℱ, IsCompactSaturated M := by
    rintro _ ⟨K₁, hK₁, K₂, hK₂, rfl⟩
    exact hK₁.1.inter hK₂.1
  have hℱ_sub : ⋂₀ ℱ ⊆ W := by
    intro x hx
    apply hsub
    refine ⟨?_, ?_⟩
    · rw [← hNbh_sInter hQ₁, mem_sInter]
      intro K₁ hK₁
      obtain ⟨K₂₀, hK₂₀⟩ := (hNbh_filt hQ₂).nonempty
      exact (mem_sInter.mp hx (K₁ ∩ K₂₀) ⟨K₁, hK₁, K₂₀, hK₂₀, rfl⟩).1
    · rw [← hNbh_sInter hQ₂, mem_sInter]
      intro K₂ hK₂
      obtain ⟨K₁₀, hK₁₀⟩ := (hNbh_filt hQ₁).nonempty
      exact (mem_sInter.mp hx (K₁₀ ∩ K₂) ⟨K₁₀, hK₁₀, K₂, hK₂, rfl⟩).2
  obtain ⟨_, ⟨K₁, ⟨_, U, hUo, hQ₁U, hUK₁⟩, K₂, ⟨_, V, hVo, hQ₂V, hVK₂⟩, rfl⟩, hKW⟩ :=
    (isWellFilteredSpace_iff X).mp hWF hℱ_filt hℱ_cs hW hℱ_sub
  exact ⟨U, V, hUo, hVo, hQ₁U, hQ₂V, (inter_subset_inter hUK₁ hVK₂).trans hKW⟩

end Examples

/-! ### Adding a distinguished top element $X^\top$ -/

section TopExtension

/-- The space $X^\top = X \cup \{\top\}$ formed by adjoining a top element whose open sets are
$\emptyset$ and $U \cup \{\top\}$ for open $U \subseteq X$. -/
@[expose] def TopAdjoin (X : Type*) : Type _ := Option X

namespace TopAdjoin

/-- The distinguished top element $\top \in X^\top$. -/
@[expose] def top {X : Type*} : TopAdjoin X := none

/-- The embedding $X \hookrightarrow X^\top$. -/
@[expose] def of {X : Type*} (x : X) : TopAdjoin X := some x

/-- Case analysis eliminator on `TopAdjoin X`. -/
@[expose, elab_as_elim]
def casesOn {X : Type*} {motive : TopAdjoin X → Sort*} (z : TopAdjoin X)
    (top : motive TopAdjoin.top) (of : ∀ x : X, motive (TopAdjoin.of x)) : motive z :=
  Option.casesOn z top of

@[simp]
theorem casesOn_top {X : Type*} {motive : TopAdjoin X → Sort*}
    (top : motive TopAdjoin.top) (of : ∀ x : X, motive (TopAdjoin.of x)) :
    (TopAdjoin.top : TopAdjoin X).casesOn top of = top :=
  rfl

@[simp]
theorem casesOn_of {X : Type*} {motive : TopAdjoin X → Sort*} (x : X)
    (top : motive TopAdjoin.top) (of : ∀ x : X, motive (TopAdjoin.of x)) :
    (TopAdjoin.of x).casesOn top of = of x :=
  rfl

@[simp]
theorem top_ne_of {X : Type*} (x : X) : (TopAdjoin.top : TopAdjoin X) ≠ TopAdjoin.of x :=
  nofun

@[simp]
theorem of_ne_top {X : Type*} (x : X) : TopAdjoin.of x ≠ (TopAdjoin.top : TopAdjoin X) :=
  nofun

@[simp]
theorem of_inj {X : Type*} {x y : X} : TopAdjoin.of x = TopAdjoin.of y ↔ x = y :=
  Option.some_inj

@[simp]
theorem preimage_of_insert_top {X : Type*} (S : Set X) :
    (TopAdjoin.of : X → TopAdjoin X) ⁻¹' insert TopAdjoin.top (TopAdjoin.of '' S) = S := by
  ext x
  simp

instance {X : Type*} [TopologicalSpace X] : TopologicalSpace (TopAdjoin X) where
  IsOpen S := S = ∅ ∨ ∃ U : Set X, IsOpen U ∧ S = insert TopAdjoin.top (TopAdjoin.of '' U)
  isOpen_univ := Or.inr ⟨Set.univ, isOpen_univ, by
    ext z
    cases z using TopAdjoin.casesOn <;> simp⟩
  isOpen_inter := by
    rintro S₁ S₂ (rfl | ⟨U₁, hU₁, rfl⟩) (rfl | ⟨U₂, hU₂, rfl⟩)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (inter_empty _)
    · refine Or.inr ⟨U₁ ∩ U₂, hU₁.inter hU₂, ?_⟩
      ext z
      cases z using TopAdjoin.casesOn <;> simp
  isOpen_sUnion := by
    intro 𝒮 h𝒮
    by_cases hall : ∀ S ∈ 𝒮, S = ∅
    · exact Or.inl (sUnion_eq_empty.mpr hall)
    · push Not at hall
      obtain ⟨S₀, hS₀𝒮, hS₀ne⟩ := hall
      refine Or.inr ⟨⋃ S ∈ 𝒮, (TopAdjoin.of : X → TopAdjoin X) ⁻¹' S,
        isOpen_biUnion fun S hS ↦ ?_, ?_⟩
      · rcases h𝒮 S hS with rfl | ⟨U, hUo, rfl⟩
        · simp
        · rwa [preimage_of_insert_top]
      · ext z
        cases z using TopAdjoin.casesOn with
        | top =>
          simp only [mem_sUnion, mem_insert_iff, true_or, iff_true]
          rcases h𝒮 S₀ hS₀𝒮 with h0 | ⟨U₀, _, rfl⟩
          · exact (hS₀ne.ne_empty h0).elim
          · exact ⟨_, hS₀𝒮, mem_insert _ _⟩
        | of x =>
          simp [TopAdjoin.of_ne_top]

/-- Characterization of open subsets of $X^\top$. -/
theorem isOpen_iff {X : Type*} [TopologicalSpace X] {S : Set (TopAdjoin X)} :
    IsOpen S ↔ S = ∅ ∨ ∃ U : Set X, IsOpen U ∧ S = insert TopAdjoin.top (TopAdjoin.of '' U) :=
  Iff.rfl

/-- Every nonempty open subset of $X^\top$ contains $\top$. -/
theorem top_mem_of_isOpen_of_nonempty {X : Type*} [TopologicalSpace X]
    {S : Set (TopAdjoin X)} (hS : IsOpen S) (hne : S.Nonempty) :
    (TopAdjoin.top : TopAdjoin X) ∈ S := by
  rcases hS with rfl | ⟨U, _, rfl⟩
  · exact (hne.ne_empty rfl).elim
  · exact mem_insert _ _

/-- Characterization of compact saturated subsets of $X^\top$: every such set is either $\emptyset$
or $K \cup \{\top\}$ for a compact saturated subset $K \subseteq X$. -/
theorem isCompactSaturated_iff {X : Type*} [TopologicalSpace X] {S : Set (TopAdjoin X)} :
    IsCompactSaturated S ↔
      S = ∅ ∨ ∃ K : Set X, IsCompactSaturated K ∧ S = insert TopAdjoin.top (TopAdjoin.of '' K) := by
  constructor
  · intro hS
    by_cases hemp : S = ∅
    · exact Or.inl hemp
    · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hemp
      have htop : (TopAdjoin.top : TopAdjoin X) ∈ S := by
        obtain ⟨y, hy⟩ := hne
        have hsp : (TopAdjoin.top : TopAdjoin X) ⤳ y := by
          rw [specializes_iff_forall_open]
          intro W hWo hyW
          exact top_mem_of_isOpen_of_nonempty hWo ⟨y, hyW⟩
        exact hS.stableUnderGeneralization hsp hy
      have hSeq : S =
          insert TopAdjoin.top (TopAdjoin.of '' ((TopAdjoin.of : X → TopAdjoin X) ⁻¹' S)) := by
        ext z
        cases z using TopAdjoin.casesOn <;> simp [htop]
      refine Or.inr ⟨(TopAdjoin.of : X → TopAdjoin X) ⁻¹' S,
        ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_,
         fun x₁ x₂ hsp hx₁ ↦ ?_⟩, hSeq⟩
      · classical
        by_cases hi : Nonempty ι
        · obtain ⟨i₀⟩ := hi
          let W : ι → Set (TopAdjoin X) := fun i ↦ insert TopAdjoin.top (TopAdjoin.of '' U i)
          have hWo : ∀ i, IsOpen (W i) := fun i ↦ Or.inr ⟨U i, hUo i, rfl⟩
          have hScov : S ⊆ ⋃ i, W i := by
            intro z hz
            cases z using TopAdjoin.casesOn with
            | top => exact mem_iUnion.mpr ⟨i₀, mem_insert _ _⟩
            | of x =>
              obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hz)
              exact mem_iUnion.mpr ⟨i, Or.inr ⟨x, hxi, rfl⟩⟩
          obtain ⟨t, ht⟩ := hS.isCompact.elim_finite_subcover W hWo hScov
          refine ⟨t, fun x hx ↦ ?_⟩
          have hmem : TopAdjoin.of x ∈ ⋃ i ∈ t, W i := by
            apply ht
            rw [hSeq]
            exact Or.inr ⟨x, hx, rfl⟩
          simp only [W, mem_iUnion, mem_insert_iff, TopAdjoin.of_ne_top, mem_image,
            TopAdjoin.of_inj, exists_eq_right, false_or] at hmem
          exact mem_iUnion₂.mpr hmem
        · rw [not_nonempty_iff] at hi
          refine ⟨∅, fun x hx ↦ ?_⟩
          obtain ⟨i, _⟩ := mem_iUnion.mp (hcov hx)
          exact (hi.false i).elim
      · have hsp' : TopAdjoin.of x₂ ⤳ TopAdjoin.of x₁ := by
          rw [specializes_iff_forall_open] at hsp ⊢
          rintro W (rfl | ⟨U, hUo, rfl⟩) hx₁W
          · exact hx₁W
          · simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
              exists_eq_right, false_or] at hx₁W ⊢
            exact hsp U hUo hx₁W
        exact hS.stableUnderGeneralization hsp' hx₁
  · rintro (rfl | ⟨K, hK, rfl⟩)
    · exact isCompactSaturated_empty
    · refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} W hWo hcov ↦ ?_,
        fun z₁ z₂ hsp hz₁ ↦ ?_⟩
      · classical
        have htop_cov := hcov (mem_insert TopAdjoin.top (TopAdjoin.of '' K))
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp htop_cov
        let U : ι → Set X := fun i ↦ (TopAdjoin.of : X → TopAdjoin X) ⁻¹' W i
        have hUo : ∀ i, IsOpen (U i) := by
          intro i
          rcases hWo i with h0 | ⟨V, hVo, hWi⟩
          · simp [U, h0]
          · simp only [U, hWi, preimage_of_insert_top, hVo]
        have hKcov : K ⊆ ⋃ i, U i := by
          intro x hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (Or.inr ⟨x, hx, rfl⟩))
          exact mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨t, ht⟩ := hK.isCompact.elim_finite_subcover U hUo hKcov
        refine ⟨insert i₀ t, ?_⟩
        intro z hz
        cases z using TopAdjoin.casesOn with
        | top => exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
        | of x =>
          simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
            exists_eq_right, false_or] at hz
          obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hz)
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hxi⟩
      · cases z₂ using TopAdjoin.casesOn with
        | top => exact mem_insert _ _
        | of x₂ =>
          cases z₁ using TopAdjoin.casesOn with
          | top =>
            rw [specializes_iff_forall_open] at hsp
            have hmem := hsp (insert TopAdjoin.top (TopAdjoin.of '' ∅))
              (Or.inr ⟨∅, isOpen_empty, rfl⟩) (mem_insert _ _)
            simp at hmem
          | of x₁ =>
            simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
              exists_eq_right, false_or] at hz₁ ⊢
            have hsp' : x₂ ⤳ x₁ := by
              rw [specializes_iff_forall_open] at hsp ⊢
              intro U hUo hx₁U
              have hmem := hsp (insert TopAdjoin.top (TopAdjoin.of '' U))
                (Or.inr ⟨U, hUo, rfl⟩) (Or.inr ⟨x₁, hx₁U, rfl⟩)
              simpa using hmem
            exact hK.stableUnderGeneralization hsp' hz₁

end TopAdjoin

/-- A topological space $X$ is coherent if and only if $X^\top$ is coherent. -/
theorem topAdjoin_coherent_iff (X : Type*) [TopologicalSpace X] :
    IsCoherentSpace (TopAdjoin X) ↔ IsCoherentSpace X := by
  constructor
  · intro hTop
    refine ⟨fun Q₁ Q₂ hQ₁ hQ₂ ↦ ?_⟩
    have h₁ : IsCompactSaturated (insert TopAdjoin.top (TopAdjoin.of '' Q₁)) :=
      TopAdjoin.isCompactSaturated_iff.mpr (Or.inr ⟨Q₁, hQ₁, rfl⟩)
    have h₂ : IsCompactSaturated (insert TopAdjoin.top (TopAdjoin.of '' Q₂)) :=
      TopAdjoin.isCompactSaturated_iff.mpr (Or.inr ⟨Q₂, hQ₂, rfl⟩)
    have h12 := hTop.isCompactSaturated_inter h₁ h₂
    have heq : insert TopAdjoin.top (TopAdjoin.of '' Q₁) ∩
        insert TopAdjoin.top (TopAdjoin.of '' Q₂) =
        insert TopAdjoin.top (TopAdjoin.of '' (Q₁ ∩ Q₂)) := by
      ext z
      cases z using TopAdjoin.casesOn <;> simp
    rw [heq, TopAdjoin.isCompactSaturated_iff] at h12
    rcases h12 with h0 | ⟨K, hK, hKeq⟩
    · have htop : (TopAdjoin.top : TopAdjoin X) ∈ (∅ : Set (TopAdjoin X)) :=
        h0 ▸ mem_insert _ _
      exact htop.elim
    · have hK_sub : K = Q₁ ∩ Q₂ := by
        ext x
        have hx := congrArg (fun S : Set (TopAdjoin X) ↦ TopAdjoin.of x ∈ S) hKeq
        simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
          exists_eq_right, false_or, mem_inter_iff] at hx
        exact iff_of_eq hx.symm
      rwa [← hK_sub]
  · intro hX
    refine ⟨fun S₁ S₂ hS₁ hS₂ ↦ ?_⟩
    rcases TopAdjoin.isCompactSaturated_iff.mp hS₁ with rfl | ⟨K₁, hK₁, rfl⟩
    · rw [empty_inter]
      exact isCompactSaturated_empty
    · rcases TopAdjoin.isCompactSaturated_iff.mp hS₂ with rfl | ⟨K₂, hK₂, rfl⟩
      · rw [inter_empty]
        exact isCompactSaturated_empty
      · have heq : insert TopAdjoin.top (TopAdjoin.of '' K₁) ∩
            insert TopAdjoin.top (TopAdjoin.of '' K₂) =
            insert TopAdjoin.top (TopAdjoin.of '' (K₁ ∩ K₂)) := by
          ext z
          cases z using TopAdjoin.casesOn <;> simp
        rw [heq, TopAdjoin.isCompactSaturated_iff]
        exact Or.inr ⟨K₁ ∩ K₂, hK₁.inter hK₂, rfl⟩

/-- A topological space $X$ is weakly Hausdorff if and only if $X^\top$ is weakly Hausdorff. -/
theorem topAdjoin_weaklyHausdorff_iff (X : Type*) [TopologicalSpace X] :
    WeaklyHausdorffSpace (TopAdjoin X) ↔ WeaklyHausdorffSpace X := by
  constructor
  · intro hTop
    refine ⟨fun Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦ ?_⟩
    have h₁ : IsCompactSaturated (insert TopAdjoin.top (TopAdjoin.of '' Q₁)) :=
      TopAdjoin.isCompactSaturated_iff.mpr (Or.inr ⟨Q₁, hQ₁, rfl⟩)
    have h₂ : IsCompactSaturated (insert TopAdjoin.top (TopAdjoin.of '' Q₂)) :=
      TopAdjoin.isCompactSaturated_iff.mpr (Or.inr ⟨Q₂, hQ₂, rfl⟩)
    have hWo : IsOpen (insert TopAdjoin.top (TopAdjoin.of '' W)) :=
      Or.inr ⟨W, hW, rfl⟩
    have hinter : insert TopAdjoin.top (TopAdjoin.of '' Q₁) ∩
        insert TopAdjoin.top (TopAdjoin.of '' Q₂) ⊆
        insert TopAdjoin.top (TopAdjoin.of '' W) := by
      intro z ⟨hx₁, hx₂⟩
      cases z using TopAdjoin.casesOn with
      | top => exact mem_insert _ _
      | of x =>
        simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
          exists_eq_right, false_or] at hx₁ hx₂ ⊢
        exact hsub ⟨hx₁, hx₂⟩
    obtain ⟨U', V', hU'o, hV'o, h₁U', h₂V', hU'V'⟩ :=
      hTop.exists_open_superset_inter_subset h₁ h₂ hWo hinter
    rcases hU'o with rfl | ⟨U, hUo, rfl⟩
    · exact (h₁U' (mem_insert _ _)).elim
    · rcases hV'o with rfl | ⟨V, hVo, rfl⟩
      · exact (h₂V' (mem_insert _ _)).elim
      · refine ⟨U, V, hUo, hVo, ?_, ?_, ?_⟩
        · intro x hx
          have := h₁U' (Or.inr ⟨x, hx, rfl⟩)
          simpa using this
        · intro x hx
          have := h₂V' (Or.inr ⟨x, hx, rfl⟩)
          simpa using this
        · intro x ⟨hxU, hxV⟩
          have := hU'V' ⟨Or.inr ⟨x, hxU, rfl⟩, Or.inr ⟨x, hxV, rfl⟩⟩
          simpa using this
  · intro hX
    refine ⟨fun S₁ S₂ W' hS₁ hS₂ hW'o hinter ↦ ?_⟩
    rcases TopAdjoin.isCompactSaturated_iff.mp hS₁ with rfl | ⟨K₁, hK₁, rfl⟩
    · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, by simp⟩
    · rcases TopAdjoin.isCompactSaturated_iff.mp hS₂ with rfl | ⟨K₂, hK₂, rfl⟩
      · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, by simp⟩
      · rcases hW'o with rfl | ⟨W, hWo, rfl⟩
        · have htop : (TopAdjoin.top : TopAdjoin X) ∈
              insert TopAdjoin.top (TopAdjoin.of '' K₁) ∩
              insert TopAdjoin.top (TopAdjoin.of '' K₂) :=
            ⟨mem_insert _ _, mem_insert _ _⟩
          exact (hinter htop).elim
        · have hsub : K₁ ∩ K₂ ⊆ W := by
            intro x ⟨hx₁, hx₂⟩
            have := hinter ⟨Or.inr ⟨x, hx₁, rfl⟩, Or.inr ⟨x, hx₂, rfl⟩⟩
            simpa using this
          obtain ⟨U, V, hUo, hVo, hK₁U, hK₂V, hUVW⟩ :=
            hX.exists_open_superset_inter_subset hK₁ hK₂ hWo hsub
          refine ⟨insert TopAdjoin.top (TopAdjoin.of '' U),
            insert TopAdjoin.top (TopAdjoin.of '' V),
            Or.inr ⟨U, hUo, rfl⟩, Or.inr ⟨V, hVo, rfl⟩, ?_, ?_, ?_⟩
          · intro z hz
            cases z using TopAdjoin.casesOn with
            | top => exact mem_insert _ _
            | of x =>
              simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
                exists_eq_right, false_or] at hz ⊢
              exact hK₁U hz
          · intro z hz
            cases z using TopAdjoin.casesOn with
            | top => exact mem_insert _ _
            | of x =>
              simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
                exists_eq_right, false_or] at hz ⊢
              exact hK₂V hz
          · intro z ⟨hzU, hzV⟩
            cases z using TopAdjoin.casesOn with
            | top => exact mem_insert _ _
            | of x =>
              simp only [mem_insert_iff, TopAdjoin.of_ne_top, mem_image, TopAdjoin.of_inj,
                exists_eq_right, false_or] at hzU hzV ⊢
              exact hUVW ⟨hzU, hzV⟩

/-- Canonical homeomorphism $\mathcal{Q}_v(X) \simeq_t (\mathcal{Q}^*_v(X))^\top$ identifying
$\emptyset \in \mathcal{Q}_v(X)$ with the adjoined top element $\top$. -/
noncomputable def smythFullHomeomorphTopAdjoin (X : Type*) [TopologicalSpace X] :
    SmythFull X ≃ₜ TopAdjoin (SmythSpace X) := by
  classical
  let toF : SmythFull X → TopAdjoin (SmythSpace X) := fun K ↦
    if h : K.carrier.Nonempty then
      TopAdjoin.of ⟨K.carrier, h, Set.mem_ofPred_eq.mp K.mem_family⟩
    else
      TopAdjoin.top
  let invF : TopAdjoin (SmythSpace X) → SmythFull X := fun z ↦
    z.casesOn ⟨∅, isCompactSaturated_empty⟩
      (fun K ↦ ⟨K.carrier, (mem_nonemptyCompactSaturateds_iff.mp K.mem_family).2⟩)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun K ↦ by
        dsimp only [toF, invF]
        by_cases h : K.carrier.Nonempty
        · simp [h]
        · simp only [h, ↓reduceDIte, TopAdjoin.casesOn_top]
          rw [not_nonempty_iff_eq_empty] at h
          exact UpperVietorisSpace.ext h.symm
      right_inv := fun z ↦ by
        cases z using TopAdjoin.casesOn with
        | top => simp [toF, invF]
        | of K =>
          have hne : K.carrier.Nonempty := (mem_nonemptyCompactSaturateds_iff.mp K.mem_family).1
          simp [toF, invF, hne]
      continuous_toFun := by
        rw [continuous_def]
        rintro S (rfl | ⟨𝒰, h𝒰o, rfl⟩)
        · simp
        · rw [UpperVietorisSpace.isOpen_iff_exists_sUnion_upperBox] at h𝒰o
          obtain ⟨ℬ, hℬo, rfl⟩ := h𝒰o
          by_cases hℬ : ℬ.Nonempty
          · have heq : toF ⁻¹' insert TopAdjoin.top
                (TopAdjoin.of '' (⋃ U ∈ ℬ, (UpperVietorisSpace.upperBox U : Set (SmythSpace X)))) =
                ⋃ U ∈ ℬ, (UpperVietorisSpace.upperBox U : Set (SmythFull X)) := by
              ext K
              simp only [toF, mem_preimage, mem_insert_iff, mem_image, mem_iUnion,
                UpperVietorisSpace.mem_upperBox_iff]
              by_cases h : K.carrier.Nonempty
              · simp [h]
              · have hemp : K.carrier = ∅ := not_nonempty_iff_eq_empty.mp h
                simp only [hemp, Set.not_nonempty_empty, ↓reduceDIte, true_or, empty_subset,
                  exists_prop, and_true, true_iff]
                exact hℬ
            rw [heq]
            exact isOpen_biUnion fun U hUB ↦ UpperVietorisSpace.isOpen_upperBox (hℬo U hUB)
          · rw [not_nonempty_iff_eq_empty] at hℬ
            subst hℬ
            have heq : toF ⁻¹' insert TopAdjoin.top
                (TopAdjoin.of '' (⋃ U ∈ (∅ : Set (Set X)),
                  (UpperVietorisSpace.upperBox U : Set (SmythSpace X)))) =
                (UpperVietorisSpace.upperBox (∅ : Set X) : Set (SmythFull X)) := by
              ext K
              simp only [toF, mem_preimage, mem_insert_iff, mem_empty_iff_false,
                iUnion_of_empty, iUnion_empty, image_empty,
                UpperVietorisSpace.mem_upperBox_iff, subset_empty_iff]
              by_cases h : K.carrier.Nonempty
              · simp [h, h.ne_empty]
              · simp [not_nonempty_iff_eq_empty.mp h]
            rw [heq]
            exact UpperVietorisSpace.isOpen_upperBox isOpen_empty
      continuous_invFun := by
        rw [continuous_generateFrom_iff]
        rintro _ ⟨U, hUo, rfl⟩
        refine Or.inr ⟨UpperVietorisSpace.upperBox U, UpperVietorisSpace.isOpen_upperBox hUo, ?_⟩
        ext z
        cases z using TopAdjoin.casesOn <;> simp [invF] }

/-- $\mathcal{Q}^*_v(X)$ is coherent if and only if $\mathcal{Q}_v(X)$ is coherent. -/
theorem smythSpace_coherent_iff_smythFull (X : Type*) [TopologicalSpace X] :
    IsCoherentSpace (SmythSpace X) ↔ IsCoherentSpace (SmythFull X) := by
  rw [← topAdjoin_coherent_iff (SmythSpace X)]
  exact isCoherentSpace_congr (smythFullHomeomorphTopAdjoin X).symm

/-- $\mathcal{Q}^*_v(X)$ is weakly Hausdorff if and only if $\mathcal{Q}_v(X)$ is weakly
Hausdorff. -/
theorem smythSpace_weaklyHausdorff_iff_smythFull (X : Type*) [TopologicalSpace X] :
    WeaklyHausdorffSpace (SmythSpace X) ↔ WeaklyHausdorffSpace (SmythFull X) := by
  rw [← topAdjoin_weaklyHausdorff_iff (SmythSpace X)]
  exact weaklyHausdorffSpace_congr (smythFullHomeomorphTopAdjoin X).symm

end TopExtension

/-! ### Continuity of binary intersection and the main equivalence theorem -/

section MainTheorem

variable {X : Type*} [TopologicalSpace X]

/-- The binary intersection operation $(K, L) \mapsto K \cap L$ on $\mathcal{Q}_v(X)$ for a
coherent space $X$. -/
@[expose] def smythInter [IsCoherentSpace X] (p : SmythFull X × SmythFull X) : SmythFull X :=
  ⟨p.1.carrier ∩ p.2.carrier,
    (Set.mem_ofPred_eq.mp p.1.mem_family).inter (Set.mem_ofPred_eq.mp p.2.mem_family)⟩

/-- Definitional unfolding of `smythInter`. -/
lemma smythInter_def [IsCoherentSpace X] (p : SmythFull X × SmythFull X) :
    smythInter p = ⟨p.1.carrier ∩ p.2.carrier,
      (Set.mem_ofPred_eq.mp p.1.mem_family).inter (Set.mem_ofPred_eq.mp p.2.mem_family)⟩ :=
  rfl

/-- Carrier projection of `smythInter`. -/
@[simp, grind =]
lemma carrier_smythInter [IsCoherentSpace X] (p : SmythFull X × SmythFull X) :
    (smythInter p).carrier = p.1.carrier ∩ p.2.carrier :=
  rfl

/-- If $X$ is coherent and weakly Hausdorff, then binary intersection
$\cap : \mathcal{Q}_v(X) \times \mathcal{Q}_v(X) \to \mathcal{Q}_v(X)$ is continuous. -/
theorem continuous_smythInter [IsCoherentSpace X] [WeaklyHausdorffSpace X] :
    Continuous (smythInter (X := X)) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hUo, rfl⟩
  rw [isOpen_prod_iff]
  intro K₀ L₀ hmem
  simp only [mem_preimage, UpperVietorisSpace.mem_upperBox_iff, carrier_smythInter] at hmem
  obtain ⟨V, W, hVo, hWo, hK₀V, hL₀W, hVWU⟩ :=
    WeaklyHausdorffSpace.exists_open_superset_inter_subset
      (Set.mem_ofPred_eq.mp K₀.mem_family) (Set.mem_ofPred_eq.mp L₀.mem_family) hUo hmem
  refine ⟨UpperVietorisSpace.upperBox V, UpperVietorisSpace.upperBox W,
    UpperVietorisSpace.isOpen_upperBox hVo, UpperVietorisSpace.isOpen_upperBox hWo,
    hK₀V, hL₀W, ?_⟩
  rintro ⟨K, L⟩ ⟨hKV, hLW⟩
  exact (inter_subset_inter hKV hLW).trans hVWU

/-- If $\mathcal{Q}_v(X)$ is coherent, then $X$ is coherent. -/
theorem coherent_of_smythFull_coherent (h : IsCoherentSpace (SmythFull X)) :
    IsCoherentSpace X := by
  refine ⟨fun Q₁ Q₂ hQ₁ hQ₂ ↦ ?_⟩
  let 𝒦₁ : Set (SmythFull X) := {K | K.carrier ⊆ Q₁}
  let 𝒦₂ : Set (SmythFull X) := {K | K.carrier ⊆ Q₂}
  have h𝒦_cs : ∀ {Q : Set X}, IsCompactSaturated Q →
      IsCompactSaturated ({K : SmythFull X | K.carrier ⊆ Q}) := by
    intro Q hQ
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} 𝒰 h𝒰o hcov ↦ ?_,
      fun K₁ K₂ hsp hK₂ ↦ ?_⟩
    · classical
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp
        (hcov (show (⟨Q, hQ⟩ : SmythFull X).carrier ⊆ Q from Subset.rfl))
      refine ⟨{i₀}, fun K hK ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, ?_⟩⟩
      have hsp : K ⤳ (⟨Q, hQ⟩ : SmythFull X) :=
        (UpperVietorisSpace.specializes_iff_subset
          (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)).mpr hK
      exact hsp.mem_open (h𝒰o i₀) hi₀
    · have hsub : K₂.carrier ⊆ K₁.carrier :=
        (UpperVietorisSpace.specializes_iff_subset
          (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)).mp hsp
      exact hsub.trans hK₂
  have h12 : IsCompactSaturated (𝒦₁ ∩ 𝒦₂) :=
    @IsCompactSaturated.inter (SmythFull X) _ h _ _ (h𝒦_cs hQ₁) (h𝒦_cs hQ₂)
  have hunion_cs : IsCompactSaturated (⋃ K ∈ 𝒦₁ ∩ 𝒦₂, K.carrier) :=
    ⟨UpperVietorisSpace.isCompact_biUnion_of_isCompact
      (fun _ hK ↦ (Set.mem_ofPred_eq.mp hK).isCompact) h12.isCompact,
      UpperVietorisSpace.stableUnderGeneralization_biUnion_carrier
      (fun _ hK ↦ (Set.mem_ofPred_eq.mp hK).stableUnderGeneralization) (𝒦₁ ∩ 𝒦₂)⟩
  have heq : (⋃ K ∈ 𝒦₁ ∩ 𝒦₂, K.carrier) = Q₁ ∩ Q₂ := by
    refine Subset.antisymm (iUnion₂_subset fun K hK ↦ subset_inter hK.1 hK.2) fun x hx ↦ ?_
    have hker_sub : nhdsKer ({x} : Set X) ⊆ Q₁ ∩ Q₂ := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_nhdsKer_iff_specializes.mp hy
      rw [mem_singleton_iff] at hz
      subst hz
      exact ⟨hQ₁.stableUnderGeneralization hyz hx.1, hQ₂.stableUnderGeneralization hyz hx.2⟩
    let Kx : SmythFull X := ⟨nhdsKer {x}, isCompactSaturated_nhdsKer_singleton x⟩
    have hKx_mem : Kx ∈ 𝒦₁ ∩ 𝒦₂ := ⟨fun _ h ↦ (hker_sub h).1, fun _ h ↦ (hker_sub h).2⟩
    exact Set.mem_biUnion hKx_mem (subset_nhdsKer (mem_singleton x))
  rwa [← heq]

/-- If $\mathcal{Q}^*_v(X)$ is coherent, then $X$ is coherent. -/
theorem coherent_of_smythSpace_coherent (h : IsCoherentSpace (SmythSpace X)) :
    IsCoherentSpace X :=
  coherent_of_smythFull_coherent ((smythSpace_coherent_iff_smythFull X).mp h)

/-- If $\mathcal{Q}_v(X)$ is weakly Hausdorff, then $X$ is weakly Hausdorff. -/
theorem weaklyHausdorff_of_smythFull_weaklyHausdorff (h : WeaklyHausdorffSpace (SmythFull X)) :
    WeaklyHausdorffSpace X := by
  refine ⟨fun Q₁ Q₂ W hQ₁ hQ₂ hW hsub ↦ ?_⟩
  let 𝒦₁ : Set (SmythFull X) := {K | K.carrier ⊆ Q₁}
  let 𝒦₂ : Set (SmythFull X) := {K | K.carrier ⊆ Q₂}
  have h𝒦_cs : ∀ {Q : Set X}, IsCompactSaturated Q →
      IsCompactSaturated ({K : SmythFull X | K.carrier ⊆ Q}) := by
    intro Q hQ
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} 𝒰 h𝒰o hcov ↦ ?_,
      fun K₁ K₂ hsp hK₂ ↦ ?_⟩
    · classical
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp
        (hcov (show (⟨Q, hQ⟩ : SmythFull X).carrier ⊆ Q from Subset.rfl))
      refine ⟨{i₀}, fun K hK ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, ?_⟩⟩
      have hsp : K ⤳ (⟨Q, hQ⟩ : SmythFull X) :=
        (UpperVietorisSpace.specializes_iff_subset
          (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)).mpr hK
      exact hsp.mem_open (h𝒰o i₀) hi₀
    · have hsub' : K₂.carrier ⊆ K₁.carrier :=
        (UpperVietorisSpace.specializes_iff_subset
          (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)).mp hsp
      exact hsub'.trans hK₂
  have hinter : 𝒦₁ ∩ 𝒦₂ ⊆ (UpperVietorisSpace.upperBox W : Set (SmythFull X)) :=
    fun K hK ↦ (subset_inter hK.1 hK.2).trans hsub
  obtain ⟨𝒰, 𝒱, h𝒰o, h𝒱o, h₁𝒰, h₂𝒱, h𝒰𝒱⟩ :=
    @WeaklyHausdorffSpace.exists_open_superset_inter_subset (SmythFull X) _ h _ _ _
      (h𝒦_cs hQ₁) (h𝒦_cs hQ₂) (UpperVietorisSpace.isOpen_upperBox hW) hinter
  let ξ : X → SmythFull X := UpperVietorisSpace.principalUpper isCompactSaturated_nhdsKer_singleton
  have hξ_cont : Continuous ξ :=
    UpperVietorisSpace.continuous_principalUpper isCompactSaturated_nhdsKer_singleton
  refine ⟨ξ ⁻¹' 𝒰, ξ ⁻¹' 𝒱, h𝒰o.preimage hξ_cont, h𝒱o.preimage hξ_cont, ?_, ?_, ?_⟩
  · intro x hxQ₁
    apply h₁𝒰
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_nhdsKer_iff_specializes.mp hy
    rw [mem_singleton_iff] at hz
    subst hz
    exact hQ₁.stableUnderGeneralization hyz hxQ₁
  · intro x hxQ₂
    apply h₂𝒱
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_nhdsKer_iff_specializes.mp hy
    rw [mem_singleton_iff] at hz
    subst hz
    exact hQ₂.stableUnderGeneralization hyz hxQ₂
  · intro x ⟨hx𝒰, hx𝒱⟩
    exact h𝒰𝒱 ⟨hx𝒰, hx𝒱⟩ (subset_nhdsKer (mem_singleton x))

/-- If $\mathcal{Q}^*_v(X)$ is weakly Hausdorff, then $X$ is weakly Hausdorff. -/
theorem weaklyHausdorff_of_smythSpace_weaklyHausdorff (h : WeaklyHausdorffSpace (SmythSpace X)) :
    WeaklyHausdorffSpace X :=
  weaklyHausdorff_of_smythFull_weaklyHausdorff ((smythSpace_weaklyHausdorff_iff_smythFull X).mp h)

/-- $X$ is coherent and weakly Hausdorff if and only if $\mathcal{Q}_v(X)$ is coherent and weakly
Hausdorff. -/
theorem coherent_and_weaklyHausdorff_iff_smythFull :
    (IsCoherentSpace X ∧ WeaklyHausdorffSpace X) ↔
      (IsCoherentSpace (SmythFull X) ∧ WeaklyHausdorffSpace (SmythFull X)) := by
  constructor
  · rintro ⟨hCoh, hWH⟩
    have hcap : Continuous (smythInter (X := X)) :=
      @continuous_smythInter X _ hCoh hWH
    have hsp_rev : ∀ K L : SmythFull X, L ⤳ K ↔ L.carrier ⊆ K.carrier :=
      fun K L ↦ UpperVietorisSpace.specializes_iff_subset
        (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)
    have hcap_img : ∀ 𝒜 ℬ : Set (SmythFull X),
        IsCompactSaturated 𝒜 → IsCompactSaturated ℬ → 𝒜 ∩ ℬ = smythInter '' (𝒜 ×ˢ ℬ) := by
      intro 𝒜 ℬ h𝒜 hℬ
      refine Subset.antisymm
        (fun M hM ↦ ⟨(M, M), ⟨hM.1, hM.2⟩, UpperVietorisSpace.ext (inter_self _)⟩) ?_
      rintro _ ⟨⟨K, L⟩, ⟨hK𝒜, hLℬ⟩, rfl⟩
      refine ⟨h𝒜.stableUnderGeneralization
        ((hsp_rev K (smythInter (K, L))).mpr inter_subset_left) hK𝒜,
        hℬ.stableUnderGeneralization
        ((hsp_rev L (smythInter (K, L))).mpr inter_subset_right) hLℬ⟩
    refine ⟨⟨fun 𝒜 ℬ h𝒜 hℬ ↦ ?_⟩, ⟨fun 𝒜 ℬ 𝒲 h𝒜 hℬ h𝒲o hinter ↦ ?_⟩⟩
    · rw [hcap_img 𝒜 ℬ h𝒜 hℬ]
      refine ⟨(h𝒜.isCompact.prod hℬ.isCompact).image hcap, ?_⟩
      rw [← hcap_img 𝒜 ℬ h𝒜 hℬ]
      exact fun _ _ hsp hM ↦
        ⟨h𝒜.stableUnderGeneralization hsp hM.1, hℬ.stableUnderGeneralization hsp hM.2⟩
    · rw [hcap_img 𝒜 ℬ h𝒜 hℬ] at hinter
      have hprod_sub : 𝒜 ×ˢ ℬ ⊆ smythInter ⁻¹' 𝒲 := image_subset_iff.mp hinter
      obtain ⟨𝒰, 𝒱, h𝒰o, h𝒱o, h𝒜𝒰, hℬ𝒱, h𝒰𝒱⟩ :=
        generalized_tube_lemma h𝒜.isCompact hℬ.isCompact (h𝒲o.preimage hcap) hprod_sub
      refine ⟨𝒰, 𝒱, h𝒰o, h𝒱o, h𝒜𝒰, hℬ𝒱, fun M ⟨hM𝒰, hM𝒱⟩ ↦ ?_⟩
      have hMM : smythInter (M, M) ∈ 𝒲 := h𝒰𝒱 (mk_mem_prod hM𝒰 hM𝒱)
      have heqM : smythInter (M, M) = M := UpperVietorisSpace.ext (inter_self _)
      rwa [heqM] at hMM
  · exact fun ⟨hCoh, hWH⟩ ↦
      ⟨coherent_of_smythFull_coherent hCoh, weaklyHausdorff_of_smythFull_weaklyHausdorff hWH⟩

/-- $X$ is coherent and weakly Hausdorff if and only if $\mathcal{Q}^*_v(X)$ is coherent and
weakly Hausdorff. -/
theorem coherent_and_weaklyHausdorff_iff_smythSpace :
    (IsCoherentSpace X ∧ WeaklyHausdorffSpace X) ↔
      (IsCoherentSpace (SmythSpace X) ∧ WeaklyHausdorffSpace (SmythSpace X)) :=
  (coherent_and_weaklyHausdorff_iff_smythFull (X := X)).trans
    (and_congr (smythSpace_coherent_iff_smythFull X).symm
      (smythSpace_weaklyHausdorff_iff_smythFull X).symm)

/-- Main characterization: for any topological space $X$, the following are equivalent:
1. $X$ is coherent and weakly Hausdorff;
2. $\mathcal{Q}_v(X)$ is coherent and weakly Hausdorff;
3. $\mathcal{Q}^*_v(X)$ is coherent and weakly Hausdorff. -/
theorem coherent_and_weaklyHausdorff_tfae :
    List.TFAE [
      IsCoherentSpace X ∧ WeaklyHausdorffSpace X,
      IsCoherentSpace (SmythFull X) ∧ WeaklyHausdorffSpace (SmythFull X),
      IsCoherentSpace (SmythSpace X) ∧ WeaklyHausdorffSpace (SmythSpace X)
    ] := by
  tfae_have 1 ↔ 2 := coherent_and_weaklyHausdorff_iff_smythFull (X := X)
  tfae_have 1 ↔ 3 := coherent_and_weaklyHausdorff_iff_smythSpace (X := X)
  tfae_finish

/-- If $X$ is Hausdorff, then its Smyth powerspace $\mathcal{Q}^*_v(X)$ is strongly well-filtered
(answering Question 7.6 of Xu). -/
theorem smythSpace_stronglyWellFiltered_of_t2 [T2Space X] :
    IsStronglyWellFilteredSpace (SmythSpace X) := by
  have hCohX : IsCoherentSpace X := IsCoherentSpace.of_t2Space
  have hWHX : WeaklyHausdorffSpace X := WeaklyHausdorffSpace.of_t2Space
  have hWFX : IsWellFilteredSpace X := IsWellFilteredSpace.of_t2Space
  have hCohQ : IsCoherentSpace (SmythSpace X) :=
    ((coherent_and_weaklyHausdorff_iff_smythSpace (X := X)).mp ⟨hCohX, hWHX⟩).1
  have hWFQ : IsWellFilteredSpace (SmythSpace X) :=
    @IsWellFilteredSpace.upperVietoris_nonemptyCompactSaturateds X _ hWFX
  exact @IsStronglyWellFilteredSpace.of_isCoherentSpace_of_isWellFilteredSpace
    (SmythSpace X) _ hCohQ hWFQ

end MainTheorem

end Papers.arxiv_2607_05828
