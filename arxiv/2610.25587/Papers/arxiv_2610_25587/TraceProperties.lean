module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Miller, "Two Generalizations of the G_0
   Dichotomy", arXiv:2610.25587, https://arxiv.org/abs/2610.25587. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.KappaSouslin
public import PaperLib.SetTheory.Descriptive.QuasiBorel
public import TauCeti.SetTheory.Descriptive.BorelColoring

import PaperLib.Topology.Instances.SequenceMetric
import TauCeti.Topology.Instances.CantorSpace

/-!
# Category Trace, Stratifications, and $\kappa^+$-Borel Definability

This module formalizes the Baire-category trace and stratification machinery for $\kappa$-Souslin
graphs from Section 4 of B. Miller, *"Two Generalizations of the $\mathbb{G}_0$ Dichotomy"*
(`arXiv:2610.25587`):

1. **Horizontal sections and category traces (`horizSection`, `categoryTrace`)**:
   For $B \subseteq (\mathbb{N} \to K) \times X$, $x \in X$, and $s \in K^{<\mathbb{N}}$, the
   horizontal section `horizSection B x` is $\{\sigma \mid (\sigma, x) \in B\}$, and the category
   trace `categoryTrace K s B` is the set of $x \in X$ for which
   $\mathrm{wordCylinder}(s) \setminus \mathrm{horizSection}(B, x)$ is meager. We establish
   residual-filter equivalence on `PiNat.wordCylinder s`, monotonicity in $B$, prefix
   monotonicity in $s$, non-meager section extraction, and countable-union cylinder extraction.
2. **$\kappa^+$-Borel definability of category traces (`isKappaPlusBorel_categoryTrace`)**:
   Explicit formulas for the category trace of open sets
   (`categoryTrace_eq_iInter_iUnion_of_isOpen`), complements of quasi-Borel sets
   (`categoryTrace_compl`), and countable or open-separated unions of quasi-Borel sets
   (`categoryTrace_iUnion`), yielding by induction that `categoryTrace K s B` is $\kappa^+$-Borel
   whenever $X$ is $\kappa$-Souslin and $B$ is quasi-Borel.
3. **Stratifications (`stratificationSet`, `stratificationMap`, `IsStratification`)**:
   Closed-set and continuous-map stratification of any $K$-Souslin subset $A \subseteq X$ into
   $A' \subseteq (\mathbb{N} \to K) \times X$, together with comeagerness of horizontal sections
   `horizSection A' x` for all $x \in A$ (`isMeagre_compl_horizSection_of_isStratification`).
4. **Independence transfer (`isIndependent_categoryTrace`)**:
   If $G'$ is a stratification of $G \subseteq X \times X$ and every vertical section of $B$ is
   independent for the corresponding vertical section of $G'$, then `categoryTrace K s B` is
   $G$-independent.
5. **Active vertices and continuous images of $\kappa^+$-Borel sets**:
   $K$-Souslin regularity of the active-vertex set
   $\{x \mid \exists y, (x, y) \in G \lor (y, x) \in G\}$, representation of $K$-Souslin sets as
   continuous images of $\kappa^+$-Borel sets, and failure of $\aleph_2$-Borel separation for
   continuous images of $\aleph_2$-Borel sets under $\mathrm{MA}(\aleph_1)$.

## Main declarations

- `Papers.arxiv_2610_25587.horizSection`, `Papers.arxiv_2610_25587.horizSection_def`,
  `Papers.arxiv_2610_25587.mem_horizSection_iff`.
- `Papers.arxiv_2610_25587.categoryTrace`, `Papers.arxiv_2610_25587.categoryTrace_def`,
  `Papers.arxiv_2610_25587.mem_categoryTrace_iff`,
  `Papers.arxiv_2610_25587.mem_categoryTrace_iff_mem_residual`,
  `Papers.arxiv_2610_25587.categoryTrace_mono`,
  `Papers.arxiv_2610_25587.categoryTrace_anti_prefix`,
  `Papers.arxiv_2610_25587.not_isMeagre_wordCylinder_inter_horizSection_of_mem_categoryTrace`,
  `Papers.arxiv_2610_25587.exists_mem_wordCylinder_inter_horizSection_of_mem_categoryTrace`,
  `Papers.arxiv_2610_25587.exists_wordCylinder_of_mem_categoryTrace_iUnion_nat_of_baire`,
  `Papers.arxiv_2610_25587.exists_nonempty_wordCylinder_of_mem_categoryTrace_iUnion_nat`.
- `Papers.arxiv_2610_25587.categoryTrace_eq_iInter_iUnion_of_isOpen`,
  `Papers.arxiv_2610_25587.categoryTrace_compl`,
  `Papers.arxiv_2610_25587.categoryTrace_iUnion`,
  `Papers.arxiv_2610_25587.isKappaPlusBorel_categoryTrace`.
- `Papers.arxiv_2610_25587.stratificationSet`, `Papers.arxiv_2610_25587.stratificationSet_def`,
  `Papers.arxiv_2610_25587.mem_stratificationSet_iff`,
  `Papers.arxiv_2610_25587.isClosed_stratificationSet`,
  `Papers.arxiv_2610_25587.stratificationMap`, `Papers.arxiv_2610_25587.stratificationMap_def`,
  `Papers.arxiv_2610_25587.stratificationMap_apply`,
  `Papers.arxiv_2610_25587.continuous_stratificationMap`,
  `Papers.arxiv_2610_25587.IsStratification`, `Papers.arxiv_2610_25587.isStratification_def`,
  `Papers.arxiv_2610_25587.isStratification_iff`,
  `Papers.arxiv_2610_25587.IsKappaSouslin.exists_isStratification`,
  `Papers.arxiv_2610_25587.isMeagre_compl_horizSection_of_isStratification`,
  `Papers.arxiv_2610_25587.mem_categoryTrace_nil_of_isStratification`.
- `Papers.arxiv_2610_25587.isIndependent_categoryTrace`.
- `Papers.arxiv_2610_25587.activeVertices_eq_fst_union_snd`,
  `Papers.arxiv_2610_25587.isKappaSouslin_activeVertices`,
  `Papers.arxiv_2610_25587.isKappaSouslin_exists_continuous_image_isKappaPlusBorel`,
  `Papers.arxiv_2610_25587.isKappaSouslin_exists_continuous_image_isKappaPlusBorel_ambient`,
  `Papers.arxiv_2610_25587.exists_continuous_image_kappaPlusBorel_not_sep_of_ma`.

## Source correspondence

- `uniformgzero.tex`:
  - `\label{trace}`: `horizSection`, `categoryTrace`, `mem_categoryTrace_iff_mem_residual`,
    `categoryTrace_mono`, `categoryTrace_anti_prefix`,
    `exists_mem_wordCylinder_inter_horizSection_of_mem_categoryTrace`,
    `exists_nonempty_wordCylinder_of_mem_categoryTrace_iUnion_nat`.
  - `\label{trace:borel}`: `categoryTrace_eq_iInter_iUnion_of_isOpen`, `categoryTrace_compl`,
    `categoryTrace_iUnion`, `isKappaPlusBorel_categoryTrace`.
  - `\label{trace:edgecomeager}`: `stratificationSet`, `isClosed_stratificationSet`,
    `stratificationMap`, `continuous_stratificationMap`, `IsStratification`,
    `IsKappaSouslin.exists_isStratification`, `isMeagre_compl_horizSection_of_isStratification`,
    `mem_categoryTrace_nil_of_isStratification`.
  - `\label{trace:independent}`: `isIndependent_categoryTrace`.
  - `\label{introtheorem:kanovei}` and Section 4 remark: `isKappaSouslin_activeVertices`,
    `isKappaSouslin_exists_continuous_image_isKappaPlusBorel`,
    `isKappaSouslin_exists_continuous_image_isKappaPlusBorel_ambient`,
    `exists_continuous_image_kappaPlusBorel_not_sep_of_ma`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2610_25587

universe u v

/-! ### Horizontal Sections and Category Traces -/

section HorizontalAndTrace

/-- The horizontal section of `B ⊆ (ℕ → K) × X` over `x : X`, consisting of all sequences
`σ : ℕ → K` such that `(σ, x) ∈ B`. -/
def horizSection {K X : Type*} (B : Set ((ℕ → K) × X)) (x : X) : Set (ℕ → K) :=
  {σ | (σ, x) ∈ B}

/-- Definitional unfolding of `horizSection`. -/
lemma horizSection_def {K X : Type*} (B : Set ((ℕ → K) × X)) (x : X) :
    horizSection B x = {σ | (σ, x) ∈ B} :=
  rfl

/-- Membership characterization for `horizSection`. -/
@[simp, grind =]
lemma mem_horizSection_iff {K X : Type*} {B : Set ((ℕ → K) × X)} {x : X} {σ : ℕ → K} :
    σ ∈ horizSection B x ↔ (σ, x) ∈ B :=
  Iff.rfl

/-- The category trace of `B ⊆ (ℕ → K) × X` along `s : List K`, consisting of all `x : X` for
which `PiNat.wordCylinder s \ horizSection B x` is meager in `ℕ → K`. -/
def categoryTrace (K : Type*) [TopologicalSpace K] {X : Type*} (s : List K)
    (B : Set ((ℕ → K) × X)) : Set X :=
  {x | IsMeagre (PiNat.wordCylinder s \ horizSection B x)}

/-- Definitional unfolding of `categoryTrace`. -/
lemma categoryTrace_def (K : Type*) [TopologicalSpace K] {X : Type*} (s : List K)
    (B : Set ((ℕ → K) × X)) :
    categoryTrace K s B = {x | IsMeagre (PiNat.wordCylinder s \ horizSection B x)} :=
  rfl

/-- Membership characterization for `categoryTrace`. -/
@[simp, grind =]
lemma mem_categoryTrace_iff {K : Type*} [TopologicalSpace K] {X : Type*}
    {s : List K} {B : Set ((ℕ → K) × X)} {x : X} :
    x ∈ categoryTrace K s B ↔ IsMeagre (PiNat.wordCylinder s \ horizSection B x) :=
  Iff.rfl

/-- Membership `x ∈ categoryTrace K s B` holds if and only if the preimage of `horizSection B x`
in the open subspace `PiNat.wordCylinder s` belongs to `residual (PiNat.wordCylinder s)`. -/
theorem mem_categoryTrace_iff_mem_residual
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    {s : List K} {B : Set ((ℕ → K) × X)} {x : X} :
    x ∈ categoryTrace K s B ↔
      (Subtype.val ⁻¹' horizSection B x : Set (PiNat.wordCylinder s)) ∈
        residual (PiNat.wordCylinder s) := by
  let val : PiNat.wordCylinder s → ℕ → K := Subtype.val
  have hemb : Topology.IsOpenEmbedding val :=
    (PiNat.isOpen_wordCylinder s).isOpenEmbedding_subtypeVal
  let A : Set (PiNat.wordCylinder s) := (val ⁻¹' horizSection B x)ᶜ
  have hA_meagre : (val ⁻¹' horizSection B x : Set (PiNat.wordCylinder s)) ∈
      residual (PiNat.wordCylinder s) ↔ IsMeagre A := by
    rw [IsMeagre, compl_compl]
  have himg : val '' A = PiNat.wordCylinder s \ horizSection B x := by
    ext σ
    simp only [A, val, Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Subtype.exists,
      exists_and_right, exists_eq_right, Set.mem_sdiff]
    tauto
  rw [mem_categoryTrace_iff, hA_meagre, ← himg]
  refine ⟨fun h ↦ ?_, fun h ↦ hemb.isInducing.isMeagre_image h⟩
  rw [isMeagre_iff_countable_union_isNowhereDense] at h ⊢
  obtain ⟨T, hT_nd, hT_cnt, hT_cov⟩ := h
  refine ⟨(fun t : Set (ℕ → K) ↦ val ⁻¹' t) '' T, ?_, hT_cnt.image _, ?_⟩
  · rintro _ ⟨t, htT, rfl⟩
    rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hV_open : IsOpen (val '' interior (closure (val ⁻¹' t))) :=
      hemb.isOpenMap _ isOpen_interior
    have hV_sub : val '' interior (closure (val ⁻¹' t)) ⊆ closure t := by
      rintro _ ⟨z, hz, rfl⟩
      exact closure_mono (Set.image_preimage_subset val t)
        (image_closure_subset_closure_image hemb.continuous ⟨z, interior_subset hz, rfl⟩)
    have hV_int : val '' interior (closure (val ⁻¹' t)) ⊆ interior (closure t) :=
      interior_maximal hV_sub hV_open
    rw [hT_nd t htT] at hV_int
    exact hV_int ⟨y, hy, rfl⟩
  · intro y hy
    obtain ⟨t, htT, hyt⟩ := Set.mem_sUnion.mp (hT_cov ⟨y, hy, rfl⟩)
    exact Set.mem_sUnion.mpr ⟨val ⁻¹' t, ⟨t, htT, rfl⟩, hyt⟩

/-- Monotonicity of `categoryTrace` in the set `B`: if `B₁ ⊆ B₂`, then
`categoryTrace K s B₁ ⊆ categoryTrace K s B₂`. -/
theorem categoryTrace_mono (K : Type*) [TopologicalSpace K] {X : Type*} (s : List K)
    {B₁ B₂ : Set ((ℕ → K) × X)} (hB : B₁ ⊆ B₂) :
    categoryTrace K s B₁ ⊆ categoryTrace K s B₂ := by
  intro x hx
  rw [mem_categoryTrace_iff] at hx ⊢
  exact hx.mono (Set.sdiff_subset_sdiff_right fun σ hσ ↦ hB hσ)

/-- Prefix monotonicity of `categoryTrace`: if `s <+: t`, then
`categoryTrace K s B ⊆ categoryTrace K t B`. -/
theorem categoryTrace_anti_prefix {K : Type*} [TopologicalSpace K] {X : Type*}
    {s t : List K} (hst : s <+: t) (B : Set ((ℕ → K) × X)) :
    categoryTrace K s B ⊆ categoryTrace K t B := by
  intro x hx
  rw [mem_categoryTrace_iff] at hx ⊢
  exact hx.mono (Set.sdiff_subset_sdiff_left hst.wordCylinder_subset)

/-- If `x ∈ categoryTrace K s B` over a nonempty discrete space `K`, then
`PiNat.wordCylinder s ∩ horizSection B x` is non-meager. -/
theorem not_isMeagre_wordCylinder_inter_horizSection_of_mem_categoryTrace
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nonempty K]
    {s : List K} {B : Set ((ℕ → K) × X)} {x : X} (hx : x ∈ categoryTrace K s B) :
    ¬ IsMeagre (PiNat.wordCylinder s ∩ horizSection B x) := by
  intro hmeagre
  have hsub : PiNat.wordCylinder s ⊆
      (PiNat.wordCylinder s \ horizSection B x) ∪ (PiNat.wordCylinder s ∩ horizSection B x) := by
    intro σ hσ
    by_cases h : σ ∈ horizSection B x
    · exact Or.inr ⟨hσ, h⟩
    · exact Or.inl ⟨hσ, h⟩
  exact Descriptive.not_isMeagre_wordCylinder s ((hx.union hmeagre).mono hsub)

/-- If `x ∈ categoryTrace K s B` over a nonempty discrete space `K`, then `PiNat.wordCylinder s`
meets `horizSection B x`. -/
theorem exists_mem_wordCylinder_inter_horizSection_of_mem_categoryTrace
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nonempty K]
    {s : List K} {B : Set ((ℕ → K) × X)} {x : X} (hx : x ∈ categoryTrace K s B) :
    ∃ σ, σ ∈ PiNat.wordCylinder s ∩ horizSection B x :=
  nonempty_of_not_isMeagre
    (not_isMeagre_wordCylinder_inter_horizSection_of_mem_categoryTrace hx)

/-- If `x ∈ categoryTrace K [] (⋃ n : ℕ, B n)` and each horizontal section `horizSection (B n) x`
has the property of Baire over a nontrivial discrete space `K`, then there exist `n : ℕ` and
`s : List K` such that `x ∈ categoryTrace K s (B n)`. -/
theorem exists_wordCylinder_of_mem_categoryTrace_iUnion_nat_of_baire
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nontrivial K]
    {B : ℕ → Set ((ℕ → K) × X)} {x : X}
    (hB : ∀ n, BaireMeasurableSet (horizSection (B n) x))
    (hx : x ∈ categoryTrace K [] (⋃ n : ℕ, B n)) :
    ∃ n : ℕ, ∃ s : List K, x ∈ categoryTrace K s (B n) := by
  have hne : ¬ IsMeagre (PiNat.wordCylinder ([] : List K) ∩
      ⋃ n : ℕ, horizSection (B n) x) := by
    have hEq : (⋃ n : ℕ, horizSection (B n) x) = horizSection (⋃ n : ℕ, B n) x := by
      ext σ
      simp
    rw [hEq]
    exact not_isMeagre_wordCylinder_inter_horizSection_of_mem_categoryTrace hx
  obtain ⟨n, hn⟩ :=
    Descriptive.exists_not_isMeagre_inter_wordCylinder_of_countable_or_openSeparated
      (Or.inl inferInstance) hne
  obtain ⟨s, _, hs⟩ :=
    Descriptive.exists_isMeagre_wordCylinder_sdiff_of_baireMeasurableSet (hB n) hn
  exact ⟨n, s, hs⟩

/-- If `x ∈ categoryTrace K [] (⋃ n : ℕ, B n)` for a sequence of quasi-Borel sets `B n` over a
nontrivial discrete space `K`, then there exist `n : ℕ` and `s : List K` such that
`x ∈ categoryTrace K s (B n)`. -/
theorem exists_nonempty_wordCylinder_of_mem_categoryTrace_iUnion_nat
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nontrivial K]
    [TopologicalSpace X] {B : ℕ → Set ((ℕ → K) × X)}
    (hB : ∀ n, Descriptive.IsQuasiBorel (B n)) {x : X}
    (hx : x ∈ categoryTrace K [] (⋃ n : ℕ, B n)) :
    ∃ n : ℕ, ∃ s : List K, x ∈ categoryTrace K s (B n) :=
  exists_wordCylinder_of_mem_categoryTrace_iUnion_nat_of_baire
    (fun n ↦ ((hB n).preimage (continuous_id.prodMk continuous_const)).baireMeasurableSet) hx

end HorizontalAndTrace

/-! ### $\kappa^+$-Borel Definability of Category Traces -/

section TraceBorel

/-- Characterization of the category trace of an open subset `B ⊆ (ℕ → K) × X` over a nonempty
discrete space `K`. -/
theorem categoryTrace_eq_iInter_iUnion_of_isOpen
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nonempty K]
    [TopologicalSpace X] (s : List K) {B : Set ((ℕ → K) × X)} (hB : IsOpen B) :
    categoryTrace K s B =
      ⋂ u : {u : List K // s <+: u}, ⋃ v : {v : List K // u.1 <+: v},
        {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ PiNat.wordCylinder v.1 ×ˢ U ⊆ B} := by
  ext x
  simp only [mem_categoryTrace_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
    Subtype.exists]
  constructor
  · intro hx ⟨u, hsu⟩
    have hmu : IsMeagre (PiNat.wordCylinder u \ horizSection B x) :=
      hx.mono (Set.sdiff_subset_sdiff_left hsu.wordCylinder_subset)
    obtain ⟨σ, hσu, hσx⟩ := exists_mem_wordCylinder_inter_horizSection_of_mem_categoryTrace hmu
    obtain ⟨W, U, hWo, hUo, hσW, hxU, hWU⟩ := isOpen_prod_iff.mp hB σ x hσx
    have hmem_uW : σ ∈ PiNat.wordCylinder u ∩ W := ⟨hσu, hσW⟩
    obtain ⟨C, ⟨v, hvC⟩, hσv, hv_sub⟩ :=
      (PiNat.isTopologicalBasis_wordCylinder K).exists_subset_of_mem_open hmem_uW
        ((PiNat.isOpen_wordCylinder u).inter hWo)
    subst hvC
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hσu hσv with huv | hvu
    · exact ⟨v, huv, U, hUo, hxU,
        (Set.prod_mono_left (hv_sub.trans Set.inter_subset_right)).trans hWU⟩
    · exact ⟨u, List.prefix_refl u, U, hUo, hxU,
        (Set.prod_mono_left
          (hvu.wordCylinder_subset.trans (hv_sub.trans Set.inter_subset_right))).trans hWU⟩
  · intro hall
    refine Descriptive.isMeagre_wordCylinder_sdiff_of_forall_exists fun u hsu ↦ ?_
    obtain ⟨v, huv, U, _, hxU, hvU⟩ := hall ⟨u, hsu⟩
    refine ⟨v, huv, ?_⟩
    have hsub : PiNat.wordCylinder v \ horizSection B x = ∅ := by
      ext σ
      simp only [Set.mem_sdiff, mem_horizSection_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      exact fun hσv ↦ hvU ⟨hσv, hxU⟩
    rw [hsub]
    exact IsMeagre.empty

/-- Category trace of the complement of a quasi-Borel set `B ⊆ (ℕ → K) × X` over a nontrivial
discrete space `K`. -/
theorem categoryTrace_compl
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nontrivial K]
    [TopologicalSpace X] (s : List K) {B : Set ((ℕ → K) × X)}
    (hB : Descriptive.IsQuasiBorel B) :
    categoryTrace K s Bᶜ = (⋃ u : {u : List K // s <+: u}, categoryTrace K u.1 B)ᶜ := by
  ext x
  simp only [mem_categoryTrace_iff, Set.mem_compl_iff, Set.mem_iUnion, Subtype.exists, not_exists]
  have hdiff : PiNat.wordCylinder s \ horizSection Bᶜ x =
      PiNat.wordCylinder s ∩ horizSection B x := by
    ext σ
    simp [Set.sdiff_eq]
  rw [hdiff]
  constructor
  · intro hx u hsu hmu
    have hsub : PiNat.wordCylinder u ⊆
        (PiNat.wordCylinder u \ horizSection B x) ∪
          (PiNat.wordCylinder s ∩ horizSection B x) := by
      intro σ hσu
      by_cases hσx : σ ∈ horizSection B x
      · exact Or.inr ⟨hsu.wordCylinder_subset hσu, hσx⟩
      · exact Or.inl ⟨hσu, hσx⟩
    exact Descriptive.not_isMeagre_wordCylinder u ((hmu.union hx).mono hsub)
  · intro hall
    by_contra hne
    have hBaire : BaireMeasurableSet (horizSection B x) :=
      (hB.preimage (continuous_id.prodMk continuous_const)).baireMeasurableSet
    obtain ⟨u, hsu, hmu⟩ :=
      Descriptive.exists_isMeagre_wordCylinder_sdiff_of_baireMeasurableSet hBaire hne
    exact hall u hsu hmu

/-- Category trace of a countable or open-separated union of quasi-Borel sets
`E : I → Set ((ℕ → K) × X)` over a nontrivial discrete space `K`. -/
theorem categoryTrace_iUnion
    {K X I : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nontrivial K]
    [TopologicalSpace X] (s : List K) {E : I → Set ((ℕ → K) × X)}
    (hcov : Countable I ∨ Descriptive.IsOpenSeparated E)
    (hE : ∀ i, Descriptive.IsQuasiBorel (E i)) :
    categoryTrace K s (⋃ i, E i) =
      ⋂ u : {u : List K // s <+: u}, ⋃ v : {v : List K // u.1 <+: v},
        ⋃ i : I, categoryTrace K v.1 (E i) := by
  ext x
  simp only [mem_categoryTrace_iff, Set.mem_iInter, Set.mem_iUnion]
  have hsec : horizSection (⋃ i, E i) x = ⋃ i, horizSection (E i) x := by
    ext σ
    simp
  rw [hsec]
  constructor
  · intro hx ⟨u, hsu⟩
    have hmu : IsMeagre (PiNat.wordCylinder u \ ⋃ i, horizSection (E i) x) :=
      hx.mono (Set.sdiff_subset_sdiff_left hsu.wordCylinder_subset)
    have hne : ¬ IsMeagre (PiNat.wordCylinder u ∩ ⋃ i, horizSection (E i) x) := by
      intro hmeagre
      have hsub : PiNat.wordCylinder u ⊆
          (PiNat.wordCylinder u \ ⋃ i, horizSection (E i) x) ∪
            (PiNat.wordCylinder u ∩ ⋃ i, horizSection (E i) x) := by
        intro σ hσu
        by_cases hσx : σ ∈ ⋃ i, horizSection (E i) x
        · exact Or.inr ⟨hσu, hσx⟩
        · exact Or.inl ⟨hσu, hσx⟩
      exact Descriptive.not_isMeagre_wordCylinder u ((hmu.union hmeagre).mono hsub)
    have hcov_x : Countable I ∨ Descriptive.IsOpenSeparated (fun i ↦ horizSection (E i) x) :=
      hcov.elim Or.inl fun hsep ↦ Or.inr (hsep.preimage (continuous_id.prodMk continuous_const))
    obtain ⟨i, hi⟩ :=
      Descriptive.exists_not_isMeagre_inter_wordCylinder_of_countable_or_openSeparated hcov_x hne
    have hBaire : BaireMeasurableSet (horizSection (E i) x) :=
      ((hE i).preimage (continuous_id.prodMk continuous_const)).baireMeasurableSet
    obtain ⟨v, huv, hmv⟩ :=
      Descriptive.exists_isMeagre_wordCylinder_sdiff_of_baireMeasurableSet hBaire hi
    exact ⟨⟨v, huv⟩, i, hmv⟩
  · intro hall
    refine Descriptive.isMeagre_wordCylinder_sdiff_of_forall_exists fun u hsu ↦ ?_
    obtain ⟨⟨v, huv⟩, i, hmv⟩ := hall ⟨u, hsu⟩
    exact ⟨v, huv, hmv.mono (Set.sdiff_subset_sdiff_right (Set.subset_iUnion _ i))⟩

/-- For an infinite cardinal `κ`, a `Cardinal.Discrete κ`-Souslin space `X`, and a quasi-Borel
subset `B ⊆ (ℕ → Cardinal.Discrete κ) × X`, every category trace
`categoryTrace (Cardinal.Discrete κ) s B` is `κ⁺`-Borel (`Descriptive.IsKappaPlusBorel κ`). -/
theorem isKappaPlusBorel_categoryTrace
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    {X : Type u} [TopologicalSpace X]
    (hX : Descriptive.IsKappaSouslin (Cardinal.Discrete κ) (Set.univ : Set X))
    {B : Set ((ℕ → Cardinal.Discrete κ) × X)} (hB : Descriptive.IsQuasiBorel B)
    (s : List (Cardinal.Discrete κ)) :
    Descriptive.IsKappaPlusBorel κ (categoryTrace (Cardinal.Discrete κ) s B) := by
  let K := Cardinal.Discrete κ
  have _ : Nontrivial K := Cardinal.nontrivial_discrete_of_one_lt (one_lt_aleph0.trans_le hκ)
  have hcard_list : Cardinal.lift.{v} #(List K) ≤ Cardinal.lift.{v} κ := by
    simp only [K, Cardinal.lift_id, Cardinal.mk_list_eq_max, Cardinal.card_discrete]
    exact max_le hκ le_rfl
  have hcard_pref :
      ∀ w : List K, Cardinal.lift.{v} #{u : List K // w <+: u} ≤ Cardinal.lift.{v} κ :=
    fun w ↦ (Cardinal.lift_le.mpr (Cardinal.mk_subtype_le _)).trans hcard_list
  induction hB generalizing s with
  | @isOpen U hU =>
    rw [categoryTrace_eq_iInter_iUnion_of_isOpen s hU]
    refine Descriptive.IsKappaPlusBorel.iInter (hcard_pref s) fun u ↦
      Descriptive.IsKappaPlusBorel.iUnion (hcard_pref u.1) fun w ↦
        Descriptive.IsKappaPlusBorel.isOpen ?_
    have hEq : {x : X | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ PiNat.wordCylinder w.1 ×ˢ V ⊆ U} =
        ⋃₀ {V : Set X | IsOpen V ∧ PiNat.wordCylinder w.1 ×ˢ V ⊆ U} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sUnion]
      tauto
    rw [hEq]
    exact isOpen_sUnion fun _ hV ↦ hV.1
  | @compl A hA ih =>
    rw [categoryTrace_compl s hA]
    exact (Descriptive.IsKappaPlusBorel.iUnion (hcard_pref s) fun u ↦ ih u.1).compl
  | @iUnion_nat A hA ih =>
    rw [categoryTrace_iUnion s (Or.inl inferInstance) hA]
    refine Descriptive.IsKappaPlusBorel.iInter (hcard_pref s) fun u ↦
      Descriptive.IsKappaPlusBorel.iUnion (hcard_pref u.1) fun w ↦
        Descriptive.IsKappaPlusBorel.iUnion_nat hκ fun n ↦ ih n w.1
  | @sUnion_openSeparated 𝒜 hsep hmem ih =>
    let 𝒜' : Set (Set ((ℕ → K) × X)) := {A ∈ 𝒜 | A.Nonempty}
    have hsUnion_eq : ⋃₀ 𝒜 = ⋃ A : 𝒜', A.1 := by
      ext p
      simp only [Set.mem_sUnion, Set.mem_iUnion, Subtype.exists, 𝒜', Set.mem_ofPred_eq]
      constructor
      · rintro ⟨A, hA, hpA⟩
        exact ⟨A, ⟨hA, ⟨p, hpA⟩⟩, hpA⟩
      · rintro ⟨A, ⟨hA, _⟩, hpA⟩
        exact ⟨A, hA, hpA⟩
    have hinj : Function.Injective (fun A : 𝒜' ↦ (⟨A.1, A.2.1⟩ : 𝒜)) := by
      intro A₁ A₂ h
      exact Subtype.ext (congrArg (Subtype.val : 𝒜 → Set ((ℕ → K) × X)) h)
    have hsep' : Descriptive.IsOpenSeparated (Subtype.val : 𝒜' → Set ((ℕ → K) × X)) :=
      hsep.comp_injective hinj
    rw [hsUnion_eq, categoryTrace_iUnion s (Or.inr hsep') fun A ↦ hmem A.1 A.2.1]
    obtain ⟨W, hWo, hWd, hAW⟩ := hsep'
    have hcard_𝒜' : Cardinal.lift.{v} #𝒜' ≤ Cardinal.lift.{max v u} κ := by
      simpa [K, Cardinal.card_discrete] using
        Descriptive.IsKappaSouslin.card_le_of_pairwiseDisjoint_open hX
          (by simpa [K, Cardinal.card_discrete] using hκ)
          hWo hWd hAW (fun A ↦ A.2.2)
    refine Descriptive.IsKappaPlusBorel.iInter (hcard_pref s) fun u ↦
      Descriptive.IsKappaPlusBorel.iUnion (hcard_pref u.1) fun w ↦
        Descriptive.IsKappaPlusBorel.iUnion hcard_𝒜' fun A ↦ ih A.1 A.2.1 w.1

end TraceBorel

/-! ### Stratifications and Comeagerness of Horizontal Sections -/

section Stratifications

/-- The closed parameter set `{(σ, b) ∈ (ℕ → K) × (ℕ → ℕ) | σ ∘ b ∈ C}` associated with
`C : Set (ℕ → K)`. -/
def stratificationSet {K : Type*} (C : Set (ℕ → K)) : Set ((ℕ → K) × (ℕ → ℕ)) :=
  {p | p.1 ∘ p.2 ∈ C}

/-- Definitional unfolding of `stratificationSet`. -/
lemma stratificationSet_def {K : Type*} (C : Set (ℕ → K)) :
    stratificationSet C = {p | p.1 ∘ p.2 ∈ C} :=
  rfl

/-- Membership characterization for `stratificationSet`. -/
@[simp, grind =]
lemma mem_stratificationSet_iff {K : Type*} {C : Set (ℕ → K)} {p : (ℕ → K) × (ℕ → ℕ)} :
    p ∈ stratificationSet C ↔ p.1 ∘ p.2 ∈ C :=
  Iff.rfl

private lemma continuous_comp_pi_nat {K : Type*} [TopologicalSpace K] [DiscreteTopology K] :
    Continuous (fun p : (ℕ → K) × (ℕ → ℕ) ↦ p.1 ∘ p.2) := by
  refine continuous_pi fun n ↦ continuous_def.mpr fun S _ ↦ isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨σ₀, b₀⟩ hmem
  let k := b₀ n
  let U : Set ((ℕ → K) × (ℕ → ℕ)) :=
    ((fun σ : ℕ → K ↦ σ k) ⁻¹' {σ₀ k}) ×ˢ ((fun b : ℕ → ℕ ↦ b n) ⁻¹' {k})
  have hUo : IsOpen U :=
    ((isOpen_discrete _).preimage (continuous_apply k)).prod
      ((isOpen_discrete _).preimage (continuous_apply n))
  refine Filter.mem_of_superset (hUo.mem_nhds ⟨rfl, rfl⟩) ?_
  rintro ⟨σ, b⟩ ⟨hσ, hb⟩
  change σ (b n) ∈ S
  have hb' : b n = k := hb
  have hσ' : σ k = σ₀ k := hσ
  rw [hb', hσ']
  exact hmem

/-- If `C ⊆ ℕ → K` is closed over a discrete space `K`, then `stratificationSet C` is closed in
`(ℕ → K) × (ℕ → ℕ)`. -/
theorem isClosed_stratificationSet {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    {C : Set (ℕ → K)} (hC : IsClosed C) :
    IsClosed (stratificationSet C) :=
  hC.preimage continuous_comp_pi_nat

/-- The stratification map `stratificationSet C → (ℕ → K) × X` sending `(σ, b)` to
`(σ, φ (σ ∘ b))`. -/
def stratificationMap {K X : Type*} (C : Set (ℕ → K)) (φ : C → X) :
    stratificationSet C → (ℕ → K) × X :=
  fun p ↦ (p.1.1, φ ⟨p.1.1 ∘ p.1.2, p.2⟩)

/-- Definitional unfolding of `stratificationMap`. -/
lemma stratificationMap_def {K X : Type*} (C : Set (ℕ → K)) (φ : C → X) :
    stratificationMap C φ = fun p ↦ (p.1.1, φ ⟨p.1.1 ∘ p.1.2, p.2⟩) :=
  rfl

/-- Pointwise evaluation of `stratificationMap`. -/
@[simp, grind =]
lemma stratificationMap_apply {K X : Type*} (C : Set (ℕ → K)) (φ : C → X)
    (p : stratificationSet C) :
    stratificationMap C φ p = (p.1.1, φ ⟨p.1.1 ∘ p.1.2, p.2⟩) :=
  rfl

/-- Continuity of `stratificationMap C φ` whenever `φ : C → X` is continuous and `K` is discrete. -/
theorem continuous_stratificationMap {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] {C : Set (ℕ → K)} {φ : C → X} (hφ : Continuous φ) :
    Continuous (stratificationMap C φ) :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    (hφ.comp ((continuous_comp_pi_nat.comp continuous_subtype_val).subtype_mk _))

/-- A subset `A' ⊆ (ℕ → K) × X` is a **stratification** of `A ⊆ X` (`IsStratification K A A'`)
if there exist a closed set `C ⊆ ℕ → K` and a continuous map `φ : C → X` such that
`Set.range φ = A` and `A' = Set.range (stratificationMap C φ)`. -/
def IsStratification (K : Type*) [TopologicalSpace K] {X : Type*} [TopologicalSpace X]
    (A : Set X) (A' : Set ((ℕ → K) × X)) : Prop :=
  ∃ C : Set (ℕ → K), IsClosed C ∧ ∃ φ : C → X, Continuous φ ∧
    Set.range φ = A ∧ A' = Set.range (stratificationMap C φ)

/-- Definitional unfolding of `IsStratification`. -/
lemma isStratification_def (K : Type*) [TopologicalSpace K] {X : Type*} [TopologicalSpace X]
    (A : Set X) (A' : Set ((ℕ → K) × X)) :
    IsStratification K A A' =
      (∃ C : Set (ℕ → K), IsClosed C ∧ ∃ φ : C → X, Continuous φ ∧
        Set.range φ = A ∧ A' = Set.range (stratificationMap C φ)) :=
  rfl

/-- Characterization of `IsStratification`. -/
@[simp, grind =]
theorem isStratification_iff (K : Type*) [TopologicalSpace K] {X : Type*} [TopologicalSpace X]
    {A : Set X} {A' : Set ((ℕ → K) × X)} :
    IsStratification K A A' ↔
      ∃ C : Set (ℕ → K), IsClosed C ∧ ∃ φ : C → X, Continuous φ ∧
        Set.range φ = A ∧ A' = Set.range (stratificationMap C φ) :=
  Iff.rfl

/-- Every `K`-Souslin subset `A ⊆ X` admits a stratification `A' ⊆ (ℕ → K) × X`. -/
theorem IsKappaSouslin.exists_isStratification
    {K X : Type*} [TopologicalSpace K] [TopologicalSpace X] {A : Set X}
    (hA : Descriptive.IsKappaSouslin K A) :
    ∃ A' : Set ((ℕ → K) × X), IsStratification K A A' := by
  obtain ⟨C, hC, φ, hφ, hrange⟩ := hA
  exact ⟨Set.range (stratificationMap C φ), C, hC, φ, hφ, hrange, rfl⟩

/-- If `A' ⊆ (ℕ → K) × X` is a stratification of `A ⊆ X` over a discrete space `K` and `x ∈ A`,
then `{σ : ℕ → K | (σ, x) ∉ A'}` is meager in `ℕ → K`. -/
theorem isMeagre_compl_horizSection_of_isStratification
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : Set X} {A' : Set ((ℕ → K) × X)} (hA' : IsStratification K A A')
    {x : X} (hx : x ∈ A) :
    IsMeagre {σ : ℕ → K | (σ, x) ∉ A'} := by
  classical
  obtain ⟨C, _, φ, _, rfl, rfl⟩ := hA'
  obtain ⟨⟨τ, hτC⟩, rfl⟩ := hx
  let U : ℕ → Set (ℕ → K) := fun n ↦ ⋃ s : List K, PiNat.wordCylinder (s ++ [τ n])
  have hUo : ∀ n, IsOpen (U n) :=
    fun n ↦ isOpen_iUnion fun s ↦ PiNat.isOpen_wordCylinder (s ++ [τ n])
  have hUd : ∀ n, Dense (U n) := fun n σ₀ ↦ mem_closure_iff.mpr fun W hWo hσ₀ ↦ by
    obtain ⟨B, ⟨s, rfl⟩, _, hsW⟩ :=
      (PiNat.isTopologicalBasis_wordCylinder K).exists_subset_of_mem_open hσ₀ hWo
    exact ⟨PiNat.prependWord (s ++ [τ n]) σ₀,
      hsW ((List.prefix_append s [τ n]).wordCylinder_subset
        (PiNat.prependWord_mem_wordCylinder _ _)),
      Set.mem_iUnion.mpr ⟨s, PiNat.prependWord_mem_wordCylinder _ _⟩⟩
  have hres : (⋂ n, U n) ∈ residual (ℕ → K) :=
    countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hUo n) (hUd n)
  have hsub : {σ : ℕ → K | (σ, φ ⟨τ, hτC⟩) ∉ Set.range (stratificationMap C φ)} ⊆
      (⋂ n, U n)ᶜ := by
    intro σ hnot hmem
    apply hnot
    have hex : ∀ n : ℕ, ∃ s : List K, σ ∈ PiNat.wordCylinder (s ++ [τ n]) :=
      fun n ↦ Set.mem_iUnion.mp (Set.mem_iInter.mp hmem n)
    choose s hs using hex
    let b : ℕ → ℕ := fun n ↦ (s n).length
    have hcomp : σ ∘ b = τ := by
      ext n
      have hlt : (s n).length < (s n ++ [τ n]).length := by simp
      have hval := PiNat.mem_wordCylinder_iff.mp (hs n) (s n).length hlt
      simpa [b] using hval
    have hmemC : (σ, b) ∈ stratificationSet C := by
      rw [mem_stratificationSet_iff, hcomp]
      exact hτC
    refine ⟨⟨(σ, b), hmemC⟩, ?_⟩
    simp only [stratificationMap_apply, Prod.mk.injEq, true_and]
    congr 1
    exact Subtype.ext hcomp
  have hmeagre_compl : IsMeagre (⋂ n, U n)ᶜ := by
    rw [IsMeagre, compl_compl]
    exact hres
  exact hmeagre_compl.mono hsub

/-- If `A' ⊆ (ℕ → K) × X` is a stratification of `A ⊆ X` over a discrete space `K` and `x ∈ A`,
then `x ∈ categoryTrace K [] A'`. -/
theorem mem_categoryTrace_nil_of_isStratification
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : Set X} {A' : Set ((ℕ → K) × X)} (hA' : IsStratification K A A')
    {x : X} (hx : x ∈ A) :
    x ∈ categoryTrace K [] A' := by
  rw [mem_categoryTrace_iff]
  exact (isMeagre_compl_horizSection_of_isStratification hA' hx).mono fun _ h ↦ h.2

end Stratifications

/-! ### Independence Preservation Under Category Trace -/

section TraceIndependence

/-- If `G' ⊆ (ℕ → K) × (X × X)` is a stratification of `G ⊆ X × X` over a nonempty discrete space
`K`, and every vertical section `{x : X | (σ, x) ∈ B}` of `B ⊆ (ℕ → K) × X` is independent for
the vertical section `{p : X × X | (σ, p) ∈ G'}`, then `categoryTrace K s B` is `G`-independent
for every `s : List K`. -/
theorem isIndependent_categoryTrace
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nonempty K]
    [TopologicalSpace X] {G : Set (X × X)} {G' : Set ((ℕ → K) × (X × X))}
    (hG' : IsStratification K G G') {B : Set ((ℕ → K) × X)}
    (hB_indep : ∀ σ : ℕ → K,
      SetRel.IsIndependent {p : X × X | (σ, p) ∈ G'} {x : X | (σ, x) ∈ B})
    (s : List K) :
    SetRel.IsIndependent G (categoryTrace K s B) := by
  rw [SetRel.isIndependent_iff]
  intro x hx y hy hxy
  have hEx : IsMeagre (PiNat.wordCylinder s \ horizSection B x) := hx
  have hEy : IsMeagre (PiNat.wordCylinder s \ horizSection B y) := hy
  have hEG : IsMeagre {σ : ℕ → K | (σ, (x, y)) ∉ G'} :=
    isMeagre_compl_horizSection_of_isStratification hG' hxy
  have hsub : PiNat.wordCylinder s ⊆
      (PiNat.wordCylinder s \ horizSection B x) ∪
        (PiNat.wordCylinder s \ horizSection B y) ∪
        {σ : ℕ → K | (σ, (x, y)) ∉ G'} := by
    intro σ hσs
    by_cases hxB : (σ, x) ∈ B
    · by_cases hyB : (σ, y) ∈ B
      · exact Or.inr fun hGσ ↦ SetRel.isIndependent_iff.mp (hB_indep σ) hxB hyB hGσ
      · exact Or.inl (Or.inr ⟨hσs, hyB⟩)
    · exact Or.inl (Or.inl ⟨hσs, hxB⟩)
  exact Descriptive.not_isMeagre_wordCylinder s (((hEx.union hEy).union hEG).mono hsub)

end TraceIndependence

/-! ### Active Vertices and Continuous Images of $\kappa^+$-Borel Sets -/

section ActiveVerticesAndImages

/-- The set of vertices incident to at least one edge of `G : Set (X × X)` equals
`Prod.fst '' G ∪ Prod.snd '' G`. -/
lemma activeVertices_eq_fst_union_snd {X : Type*} (G : Set (X × X)) :
    {x : X | ∃ y : X, (x, y) ∈ G ∨ (y, x) ∈ G} = Prod.fst '' G ∪ Prod.snd '' G := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨y, hxy | hyx⟩
    · exact Or.inl ⟨x, y, hxy, rfl⟩
    · exact Or.inr ⟨y, x, hyx, rfl⟩
  · rintro (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · exact ⟨b, Or.inl hab⟩
    · exact ⟨a, Or.inr hab⟩

/-- For any `K`-Souslin relation `G : Set (X × X)` over a nontrivial discrete space `K`, the
active-vertex set `{x : X | ∃ y : X, (x, y) ∈ G ∨ (y, x) ∈ G}` is `K`-Souslin. -/
theorem isKappaSouslin_activeVertices
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [Nontrivial K]
    [TopologicalSpace X] {G : Set (X × X)} (hG : Descriptive.IsKappaSouslin K G) :
    Descriptive.IsKappaSouslin K {x : X | ∃ y : X, (x, y) ∈ G ∨ (y, x) ∈ G} := by
  rw [activeVertices_eq_fst_union_snd]
  exact (hG.image continuous_fst).union (hG.image continuous_snd)

/-- Every `K`-Souslin subset `A ⊆ X` is the continuous image of a `κ⁺`-Borel (in fact, closed)
subset `C ⊆ ℕ → K` for every cardinal `κ`. -/
theorem isKappaSouslin_exists_continuous_image_isKappaPlusBorel
    {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    (κ : Cardinal.{v}) {A : Set X} (hA : Descriptive.IsKappaSouslin K A) :
    ∃ C : Set (ℕ → K), Descriptive.IsKappaPlusBorel κ C ∧
      ∃ f : C → X, Continuous f ∧ Set.range f = A := by
  obtain ⟨C, hC, f, hf, rfl⟩ := hA
  exact ⟨C, hC.isKappaPlusBorel, f, hf, rfl⟩

/-- Every `K`-Souslin subset `A` of a nonempty space `X` over a discrete space `K` is the image
`f '' C` of a `κ⁺`-Borel (in fact, closed) subset `C ⊆ ℕ → K` under a continuous map
`f : (ℕ → K) → X`. -/
theorem isKappaSouslin_exists_continuous_image_isKappaPlusBorel_ambient
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [Nonempty X] (κ : Cardinal.{v}) {A : Set X}
    (hA : Descriptive.IsKappaSouslin K A) :
    ∃ C : Set (ℕ → K), Descriptive.IsKappaPlusBorel κ C ∧
      ∃ f : (ℕ → K) → X, Continuous f ∧ f '' C = A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨∅, Descriptive.isKappaPlusBorel_empty κ, fun _ ↦ Classical.arbitrary X,
      continuous_const, Set.image_empty _⟩
  · obtain ⟨C, hC, f, hf, rfl⟩ := hA
    obtain ⟨_, ⟨σ₀, hσ₀⟩, rfl⟩ := hAne
    have hex_empty : ∀ σ : ℕ → K, σ ∉ C → ∃ m : ℕ, ¬ (PiNat.cylinder σ m ∩ C).Nonempty := by
      intro σ hσC
      obtain ⟨V, ⟨τ, m, rfl⟩, hσV, hVC⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ ↦ K)).exists_subset_of_mem_open hσC
          hC.isOpen_compl
      rw [← PiNat.mem_cylinder_iff_eq.mp hσV] at hVC
      refine ⟨m, ?_⟩
      rintro ⟨y, hy1, hy2⟩
      exact hVC hy1 hy2
    have hprev_ne : ∀ (σ : ℕ → K) (hσC : σ ∉ C),
        (PiNat.wordCylinder (PiNat.res σ (Nat.find (hex_empty σ hσC) - 1)).reverse ∩
          C).Nonempty := by
      intro σ hσC
      have hn_pos : 0 < Nat.find (hex_empty σ hσC) := by
        by_contra h0
        have hn0 : Nat.find (hex_empty σ hσC) = 0 := Nat.eq_zero_of_not_pos h0
        have hspec := Nat.find_spec (hex_empty σ hσC)
        rw [hn0, PiNat.cylinder_zero, Set.univ_inter] at hspec
        exact hspec ⟨σ₀, hσ₀⟩
      have hmin := Nat.find_min (hex_empty σ hσC) (Nat.sub_lt hn_pos zero_lt_one)
      rw [not_not, ← PiNat.wordCylinder_reverse_res] at hmin
      exact hmin
    let pick : ∀ w : List K, (PiNat.wordCylinder w ∩ C).Nonempty → C :=
      fun _ hw ↦ ⟨hw.choose, hw.choose_spec.2⟩
    have hpick_mem : ∀ (w : List K) (hw : (PiNat.wordCylinder w ∩ C).Nonempty),
        (pick w hw).1 ∈ PiNat.wordCylinder w :=
      fun _ hw ↦ hw.choose_spec.1
    let r : (ℕ → K) → C := fun σ ↦
      if h : σ ∈ C then ⟨σ, h⟩
      else pick (PiNat.res σ (Nat.find (hex_empty σ h) - 1)).reverse (hprev_ne σ h)
    have hr_cont : Continuous r := by
      refine continuous_iff_continuousAt.mpr fun σ ↦ ?_
      by_cases hσC : σ ∈ C
      · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have hrσ : (Subtype.val ∘ r) σ = σ := by simp [r, hσC]
        rw [ContinuousAt, hrσ, tendsto_nhds]
        intro W hWo hσW
        obtain ⟨V, ⟨τ, k, rfl⟩, hσV, hVW⟩ :=
          (PiNat.isTopologicalBasis_cylinders (fun _ ↦ K)).exists_subset_of_mem_open hσW hWo
        rw [← PiNat.mem_cylinder_iff_eq.mp hσV] at hVW
        refine Filter.mem_of_superset
          ((PiNat.isOpen_cylinder (fun _ ↦ K) σ k).mem_nhds (PiNat.self_mem_cylinder σ k)) ?_
        intro σ' hσ'
        refine hVW ?_
        dsimp only [Function.comp_apply, r]
        split_ifs with hσ'C
        · exact hσ'
        · set n' := Nat.find (hex_empty σ' hσ'C)
          have hk_lt : k < n' := by
            by_contra hle
            have hn'_le : n' ≤ k := Nat.le_of_not_lt hle
            have hcyl_eq : PiNat.cylinder σ' n' = PiNat.cylinder σ n' :=
              PiNat.mem_cylinder_iff_eq.mp ((PiNat.cylinder_anti σ hn'_le) hσ')
            have hne' : (PiNat.cylinder σ' n' ∩ C).Nonempty := by
              rw [hcyl_eq]
              exact ⟨σ, PiNat.self_mem_cylinder σ n', hσC⟩
            exact Nat.find_spec (hex_empty σ' hσ'C) hne'
          have hk_le : k ≤ n' - 1 := Nat.le_sub_one_of_lt hk_lt
          have hmem_w : (pick (PiNat.res σ' (n' - 1)).reverse (hprev_ne σ' hσ'C)).1 ∈
              PiNat.cylinder σ' (n' - 1) := by
            rw [← PiNat.wordCylinder_reverse_res]
            exact hpick_mem _ _
          rw [← PiNat.mem_cylinder_iff_eq.mp hσ']
          exact PiNat.cylinder_anti σ' hk_le hmem_w
      · set m₀ := Nat.find (hex_empty σ hσC)
        have hconst : ∀ σ' ∈ PiNat.cylinder σ m₀, r σ' = r σ := by
          intro σ' hσ'
          have hσ'C : σ' ∉ C := fun hmem ↦
            Nat.find_spec (hex_empty σ hσC) ⟨σ', hσ', hmem⟩
          have hfind_eq : Nat.find (hex_empty σ' hσ'C) = m₀ := by
            refine le_antisymm ?_ ?_
            · exact Nat.find_min' (hex_empty σ' hσ'C)
                ((PiNat.mem_cylinder_iff_eq.mp hσ').symm ▸ Nat.find_spec (hex_empty σ hσC))
            · by_contra hlt
              have hm : Nat.find (hex_empty σ' hσ'C) < m₀ := not_le.mp hlt
              have hcyl_m : PiNat.cylinder σ' (Nat.find (hex_empty σ' hσ'C)) =
                  PiNat.cylinder σ (Nat.find (hex_empty σ' hσ'C)) :=
                PiNat.mem_cylinder_iff_eq.mp ((PiNat.cylinder_anti σ hm.le) hσ')
              exact Nat.find_min (hex_empty σ hσC) hm
                (hcyl_m ▸ Nat.find_spec (hex_empty σ' hσ'C))
          have hres_eq : PiNat.res σ' (m₀ - 1) = PiNat.res σ (m₀ - 1) := by
            rw [PiNat.res_eq_res]
            intro i hi
            exact PiNat.mem_cylinder_iff.mp hσ' i (lt_of_lt_of_le hi (Nat.sub_le m₀ 1))
          dsimp only [r]
          rw [dite_eq_right hσ'C, dite_eq_right hσC]
          congr 1
          rw [hfind_eq, hres_eq]
        exact continuousAt_const.congr
          (Filter.eventually_of_mem ((PiNat.isOpen_cylinder (fun _ ↦ K) σ m₀).mem_nhds
            (PiNat.self_mem_cylinder σ m₀)) fun σ' hσ' ↦ (hconst σ' hσ').symm)
    refine ⟨C, hC.isKappaPlusBorel, f ∘ r, hf.comp hr_cont, ?_⟩
    ext x
    simp only [Set.mem_image, Function.comp_apply, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨(r σ).1, (r σ).2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨σ, hσ, ?_⟩
      simp [r, hσ]

/-- Under Martin's Axiom `MA(ℵ₁)`, any $\boldsymbol{\Delta}^1_3$ subset `B ⊆ ℕ → ℕ` without
the property of Baire witnesses that `B` and `Bᶜ` are disjoint continuous images of
`ℵ₂`-Borel (`IsKappaPlusBorel (Cardinal.aleph 1)`) subsets of `ℕ → ℕ` that cannot be
separated by any `ℵ₂`-Borel set (in particular, neither `B` nor `Bᶜ` is `ℵ₂`-Borel). -/
theorem exists_continuous_image_kappaPlusBorel_not_sep_of_ma
    (hma : Cardinal.MartinsAxiom.{0} (Cardinal.aleph 1))
    {B : Set (ℕ → ℕ)} (hB_delta : Descriptive.IsProjectiveDelta 3 B)
    (hB_not_baire : ¬ BaireMeasurableSet B) :
    (∃ A₀ : Set (ℕ → ℕ), Descriptive.IsKappaPlusBorel (Cardinal.aleph.{0} 1) A₀ ∧
      ∃ f₀ : (ℕ → ℕ) → (ℕ → ℕ), Continuous f₀ ∧ f₀ '' A₀ = B) ∧
    (∃ A₁ : Set (ℕ → ℕ), Descriptive.IsKappaPlusBorel (Cardinal.aleph.{0} 1) A₁ ∧
      ∃ f₁ : (ℕ → ℕ) → (ℕ → ℕ), Continuous f₁ ∧ f₁ '' A₁ = Bᶜ) ∧
    ¬ Descriptive.IsKappaPlusBorel (Cardinal.aleph.{0} 1) B ∧
    ¬ Descriptive.IsKappaPlusBorel (Cardinal.aleph.{0} 1) Bᶜ ∧
    ¬ ∃ S : Set (ℕ → ℕ),
      Descriptive.IsKappaPlusBorel (Cardinal.aleph.{0} 1) S ∧ B ⊆ S ∧ Disjoint Bᶜ S := by
  have hB_sig :=
    hB_delta.isProjectiveSigma.exists_continuous_image_isKappaPlusBorel_alephOne_of_three
  have hBc_sig :=
    Descriptive.IsProjectiveSigma.exists_continuous_image_isKappaPlusBorel_alephOne_of_three
      hB_delta.isProjectivePi.isProjectiveSigma_compl
  refine ⟨hB_sig, hBc_sig,
    fun hB_kb ↦ hB_not_baire (hB_kb.baireMeasurableSet_of_martinsAxiom hma),
    fun hBc_kb ↦ hB_not_baire (hBc_kb.baireMeasurableSet_of_martinsAxiom hma).of_compl,
    ?_⟩
  rintro ⟨S, hS_kb, hBS, hdisj⟩
  have hSB : S = B := by
    ext x
    exact ⟨fun hxS ↦ by_contra fun hxBc ↦ Set.disjoint_left.mp hdisj hxBc hxS,
      fun hxB ↦ hBS hxB⟩
  exact hB_not_baire ((hSB ▸ hS_kb).baireMeasurableSet_of_martinsAxiom hma)

end ActiveVerticesAndImages

end Papers.arxiv_2610_25587

end
