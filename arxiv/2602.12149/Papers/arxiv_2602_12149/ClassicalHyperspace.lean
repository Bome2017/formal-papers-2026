module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ateş, F. Mynard, S. Sağıroğlu, "On
   some convergence approach structures on hyperspaces", arXiv:2602.12149,
   https://arxiv.org/abs/2602.12149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ApproachSpace.Preconvergence
import Mathlib.Topology.Order

/-!
# Classical Hyperspace Convergences, Topologies, and Nets

This module formalizes Subsection 1.1 (`Hyperspace convergences and topologies`) of Ateş, Mynard,
and Sağıroğlu, *On some convergence approach structures on hyperspaces* (`arXiv:2602.12149v1`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.12149».ClosedSubsets`: type of $L$-closed subsets of $X$, equipped with
  `SetLike`, `@[ext]`, `PartialOrder`, `EmptyCollection`, `OrderBot`, and `OrderTop` structure.
- `Papers.«arxiv-2602.12149».hitSet`, `Papers.«arxiv-2602.12149».missSet`,
  `Papers.«arxiv-2602.12149».erectedSet`, `Papers.«arxiv-2602.12149».erectedFilter`,
  `Papers.«arxiv-2602.12149».IsSaturatedSet`, `Papers.«arxiv-2602.12149».IsSaturatedFilter`:
  subbasic hyperspace sets, erected sets and filters, and saturated subsets and filters.
- `Papers.«arxiv-2602.12149».closedReduction`, `Papers.«arxiv-2602.12149».closedReduction_grill`,
  `Papers.«arxiv-2602.12149».neBot_generate_closedReduction`: hyperspace reduction operators and
  properness of the generated filter when $\mathfrak{F} \neq \{\emptyset\}^\uparrow$.
- `Papers.«arxiv-2602.12149».adherenceFamily`, `Papers.«arxiv-2602.12149».upperKuratowskiLimit`,
  `Papers.«arxiv-2602.12149».lowerKuratowskiLimit`, `Papers.«arxiv-2602.12149».kuratowskiLimit`,
  `Papers.«arxiv-2602.12149».upperFellLimit`, `Papers.«arxiv-2602.12149».lowerVietorisLimit`,
  `Papers.«arxiv-2602.12149».fellLimit`: upper/lower Kuratowski, Kuratowski, upper-Fell,
  lower-Vietoris, and Fell hyperspace convergences and topologies.
- `Papers.«arxiv-2602.12149».mem_grill_closedReduction_iff`,
  `Papers.«arxiv-2602.12149».mem_grill_iff_closedReduction_mem_grill`,
  `Papers.«arxiv-2602.12149».mem_grill_closedReduction_grill_iff`: grill-reduction duality
  (`lem:grillrdc`).
- `Papers.«arxiv-2602.12149».isPretopologicalSpace_lowerKuratowskiLimit`,
  `Papers.«arxiv-2602.12149».nhds_lowerKuratowskiLimit`: pretopologicity and neighborhood filters
  of lower Kuratowski convergence over a pretopological space (`prop:pretoplK`).
- `Papers.«arxiv-2602.12149».netFilter`, `Papers.«arxiv-2602.12149».IsResidual`,
  `Papers.«arxiv-2602.12149».IsCofinal`, `Papers.«arxiv-2602.12149».kuratowskiPainleveLi`,
  `Papers.«arxiv-2602.12149».kuratowskiPainleveLs`,
  `Papers.«arxiv-2602.12149».kuratowskiPainleveConverges_iff_mem_kuratowskiLimit`: eventuality
  filters of directed nets, residual/cofinal index sets, and equivalence of Kuratowski–Painlevé
  net convergence with Kuratowski filter convergence.
-/

namespace Papers.arxiv_2602_12149

@[expose] public section

open Filter Set
open scoped ENNReal Topology

section ClosedSubsetsSection

variable {X : Type*}

/-- The type $\mathcal{C}_L = \{A \subseteq X \mid \mathrm{IsClosed}\, L\, A\}$ of $L$-closed
subsets of $X$. -/
def ClosedSubsets (L : Filter X → Set X) : Type _ :=
  {A : Set X // FilterConvergence.IsClosed L A}

namespace ClosedSubsets

variable {L : Filter X → Set X}

instance instSetLike : SetLike (ClosedSubsets L) X where
  coe A := A.1
  coe_injective := Subtype.coe_injective

instance instPartialOrder : PartialOrder (ClosedSubsets L) :=
  PartialOrder.lift ((↑) : ClosedSubsets L → Set X) Subtype.coe_injective

/-- Extensionality for $L$-closed subsets via their underlying sets. -/
@[ext]
lemma ext {A B : ClosedSubsets L} (h : (A : Set X) = (B : Set X)) : A = B :=
  Subtype.ext h

/-- Coercion of `Subtype.mk` on `ClosedSubsets L`. -/
@[simp]
lemma coe_mk (A : Set X) (hA : FilterConvergence.IsClosed L A) :
    ((⟨A, hA⟩ : ClosedSubsets L) : Set X) = A :=
  rfl

/-- Every element of `ClosedSubsets L` is $L$-closed. -/
lemma isClosed (A : ClosedSubsets L) : FilterConvergence.IsClosed L (A : Set X) :=
  A.2

instance instEmptyCollection : EmptyCollection (ClosedSubsets L) where
  emptyCollection := ⟨∅, fun _ hF ↦ False.elim <| by
    rcases hF Set.univ Filter.univ_mem with ⟨_, _, hx⟩
    exact hx⟩

/-- Coercion of `∅ : ClosedSubsets L` is `(∅ : Set X)`. -/
@[simp]
lemma coe_empty : ((∅ : ClosedSubsets L) : Set X) = ∅ :=
  rfl

instance instBot : Bot (ClosedSubsets L) where
  bot := ∅

/-- Coercion of `⊥ : ClosedSubsets L` is `(∅ : Set X)`. -/
@[simp]
lemma coe_bot : ((⊥ : ClosedSubsets L) : Set X) = ∅ :=
  rfl

instance instOrderBot : OrderBot (ClosedSubsets L) where
  bot_le _ _ hx := False.elim hx

instance instTop : Top (ClosedSubsets L) where
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩

/-- Coercion of `⊤ : ClosedSubsets L` is `Set.univ`. -/
@[simp]
lemma coe_top : ((⊤ : ClosedSubsets L) : Set X) = Set.univ :=
  rfl

instance instOrderTop : OrderTop (ClosedSubsets L) where
  le_top _ _ _ := trivial

/-- Binary intersection of two $L$-closed subsets is $L$-closed. -/
def inter (A B : ClosedSubsets L) : ClosedSubsets L :=
  ⟨(A : Set X) ∩ (B : Set X), by
    have hEq : (A : Set X) ∩ (B : Set X) = ⋂₀ {(A : Set X), (B : Set X)} := by
      ext x
      simp
    rw [hEq]
    refine FilterConvergence.isClosed_sInter fun S hS ↦ ?_
    rcases hS with rfl | hS
    · exact A.2
    · rw [Set.mem_singleton_iff.mp hS]
      exact B.2⟩

/-- Coercion of `ClosedSubsets.inter` is set intersection. -/
@[simp]
lemma coe_inter (A B : ClosedSubsets L) :
    ((A.inter B : ClosedSubsets L) : Set X) = (A : Set X) ∩ (B : Set X) :=
  rfl

end ClosedSubsets

/-- In a topological space $X$, `FilterConvergence.IsClosed (FilterConvergence.topologicalLimit X)`
coincides with topological closedness `_root_.IsClosed`. -/
lemma isClosed_topologicalLimit_iff [TopologicalSpace X] {A : Set X} :
    FilterConvergence.IsClosed (FilterConvergence.topologicalLimit X) A ↔ _root_.IsClosed A := by
  rw [FilterConvergence.isClosed_iff_adherence_subset]
  refine ⟨fun h ↦ closure_subset_iff_isClosed.mp fun x hx ↦ h ?_, fun h x hx ↦ ?_⟩
  · refine ⟨𝓝 x, ?_, FilterConvergence.mem_topologicalLimit_iff.mpr le_rfl⟩
    exact Filter.mem_grill_iff_inf_principal_neBot.mpr ⟨mem_closure_iff_nhds_ne_bot.mp hx⟩
  · rcases hx with ⟨F, hAF, hFx⟩
    have hnhds : (𝓝 x ⊓ 𝓟 A).NeBot :=
      Filter.mem_grill_iff_inf_principal_neBot.mp (Filter.grill_mono_filter hFx hAF)
    exact h.closure_eq ▸ mem_closure_iff_nhds_ne_bot.mpr hnhds.ne

/-- Hit set $B^- = \{C \in \mathcal{C}_L \mid (C \cap B).\mathrm{Nonempty}\}$. -/
def hitSet {L : Filter X → Set X} (B : Set X) : Set (ClosedSubsets L) :=
  {C : ClosedSubsets L | ((C : Set X) ∩ B).Nonempty}

/-- Definitional unfolding of `hitSet`. -/
lemma hitSet_def {L : Filter X → Set X} (B : Set X) :
    hitSet (L := L) B = {C : ClosedSubsets L | ((C : Set X) ∩ B).Nonempty} :=
  rfl

/-- Membership characterization for `hitSet`. -/
@[simp, grind =]
lemma mem_hitSet_iff {L : Filter X → Set X} {B : Set X} {C : ClosedSubsets L} :
    C ∈ hitSet (L := L) B ↔ ((C : Set X) ∩ B).Nonempty :=
  Iff.rfl

/-- Monotonicity of `hitSet` under set inclusion. -/
lemma hitSet_mono {L : Filter X → Set X} {A B : Set X} (hAB : A ⊆ B) :
    hitSet (L := L) A ⊆ hitSet (L := L) B :=
  fun _ hC ↦ hC.mono (Set.inter_subset_inter_right _ hAB)

/-- `⊤ : ClosedSubsets L` belongs to `hitSet B` iff `B` is nonempty. -/
lemma top_mem_hitSet_iff {L : Filter X → Set X} {B : Set X} :
    (⊤ : ClosedSubsets L) ∈ hitSet B ↔ B.Nonempty := by
  simp [hitSet]

/-- Miss set $K^+ = \{C \in \mathcal{C}_L \mid \mathrm{Disjoint}\, C\, K\}$. -/
def missSet {L : Filter X → Set X} (K : Set X) : Set (ClosedSubsets L) :=
  {C : ClosedSubsets L | Disjoint (C : Set X) K}

/-- Definitional unfolding of `missSet`. -/
lemma missSet_def {L : Filter X → Set X} (K : Set X) :
    missSet (L := L) K = {C : ClosedSubsets L | Disjoint (C : Set X) K} :=
  rfl

/-- Membership characterization for `missSet`. -/
@[simp, grind =]
lemma mem_missSet_iff {L : Filter X → Set X} {K : Set X} {C : ClosedSubsets L} :
    C ∈ missSet (L := L) K ↔ Disjoint (C : Set X) K :=
  Iff.rfl

/-- The complement of `hitSet K` is `missSet K`. -/
@[simp]
lemma compl_hitSet {L : Filter X → Set X} (K : Set X) :
    (hitSet (L := L) K)ᶜ = missSet (L := L) K := by
  ext C
  simp [Set.disjoint_iff_inter_eq_empty, Set.nonempty_iff_ne_empty]

/-- The complement of `missSet K` is `hitSet K`. -/
@[simp]
lemma compl_missSet {L : Filter X → Set X} (K : Set X) :
    (missSet (L := L) K)ᶜ = hitSet (L := L) K := by
  rw [← compl_hitSet, compl_compl]

/-- Erected set $e(F) = \{C \in \mathcal{C}_L \mid C \subseteq F\}$ of a subset $F \subseteq X$. -/
def erectedSet (L : Filter X → Set X) (F : Set X) : Set (ClosedSubsets L) :=
  {C : ClosedSubsets L | (C : Set X) ⊆ F}

/-- Definitional unfolding of `erectedSet`. -/
lemma erectedSet_def (L : Filter X → Set X) (F : Set X) :
    erectedSet L F = {C : ClosedSubsets L | (C : Set X) ⊆ F} :=
  rfl

/-- Membership characterization for `erectedSet`. -/
@[simp, grind =]
lemma mem_erectedSet_iff {L : Filter X → Set X} {F : Set X} {C : ClosedSubsets L} :
    C ∈ erectedSet L F ↔ (C : Set X) ⊆ F :=
  Iff.rfl

/-- `erectedSet L F` coincides with `missSet Fᶜ`. -/
lemma erectedSet_eq_missSet_compl (L : Filter X → Set X) (F : Set X) :
    erectedSet L F = missSet (L := L) Fᶜ := by
  ext C
  rw [mem_erectedSet_iff, mem_missSet_iff, ← compl_compl F, Set.subset_compl_iff_disjoint_right,
    compl_compl]

/-- Erected filter $e^\natural(\mathcal{F})$ on $\mathcal{C}_L$ generated by
$\{e(F) \mid F \in \mathcal{F}\}$. -/
def erectedFilter (L : Filter X → Set X) (F : Filter X) : Filter (ClosedSubsets L) :=
  Filter.generate (erectedSet L '' F.sets)

/-- Definitional unfolding of `erectedFilter`. -/
lemma erectedFilter_def (L : Filter X → Set X) (F : Filter X) :
    erectedFilter L F = Filter.generate (erectedSet L '' F.sets) :=
  rfl

/-- Membership characterization for `erectedFilter`. -/
lemma mem_erectedFilter_iff {L : Filter X → Set X} {F : Filter X} {s : Set (ClosedSubsets L)} :
    s ∈ erectedFilter L F ↔ ∃ A ∈ F, erectedSet L A ⊆ s := by
  have hBasis : Filter.IsBasis (fun A : Set X ↦ A ∈ F) (erectedSet L) :=
    { nonempty := ⟨Set.univ, Filter.univ_mem⟩
      inter := fun {A B} hA hB ↦ ⟨A ∩ B, Filter.inter_mem hA hB, fun C hC ↦
        ⟨hC.trans Set.inter_subset_left, hC.trans Set.inter_subset_right⟩⟩ }
  have hEq : erectedFilter L F = hBasis.filter := by
    rw [erectedFilter_def, hBasis.filter_eq_generate]
    congr 1
  rw [hEq, hBasis.mem_filter_iff]

/-- A subset $\mathcal{A} \subseteq \mathcal{C}_L$ is *saturated* if every $L$-closed subset of
$\bigcup_{C \in \mathcal{A}} C$ belongs to $\mathcal{A}$. -/
def IsSaturatedSet {L : Filter X → Set X} (A : Set (ClosedSubsets L)) : Prop :=
  ∀ C : ClosedSubsets L, (C : Set X) ⊆ ⋃₀ (((↑) : ClosedSubsets L → Set X) '' A) → C ∈ A

/-- Unfolding characterization of `IsSaturatedSet`. -/
@[grind =]
lemma isSaturatedSet_iff {L : Filter X → Set X} {A : Set (ClosedSubsets L)} :
    IsSaturatedSet A ↔
      ∀ C : ClosedSubsets L, (C : Set X) ⊆ ⋃₀ (((↑) : ClosedSubsets L → Set X) '' A) → C ∈ A :=
  Iff.rfl

/-- Every erected set `erectedSet L F` is saturated. -/
lemma isSaturatedSet_erectedSet (L : Filter X → Set X) (F : Set X) :
    IsSaturatedSet (erectedSet L F) := by
  intro C hC
  refine hC.trans (Set.sUnion_subset fun S hS ↦ ?_)
  rcases hS with ⟨D, hDF, rfl⟩
  exact hDF

/-- Saturated subsets of $L$-closed subsets with disjoint nonempty members have disjoint unions
in $X$. -/
lemma disjoint_sUnion_image_of_isSaturatedSet {L : Filter X → Set X}
    {F H : Set (ClosedSubsets L)} (hF : IsSaturatedSet F) (hH : IsSaturatedSet H)
    (hdisj : Disjoint (F \ {⊥}) (H \ {⊥})) :
    Disjoint (⋃₀ (((↑) : ClosedSubsets L → Set X) '' F))
      (⋃₀ (((↑) : ClosedSubsets L → Set X) '' H)) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, ⟨C₁, hC₁F, rfl⟩, hx₁⟩ ⟨_, ⟨C₂, hC₂H, rfl⟩, hx₂⟩
  let C : ClosedSubsets L := C₁.inter C₂
  have hCne : C ≠ (⊥ : ClosedSubsets L) := by
    intro hbot
    have hxC : x ∈ (C : Set X) := ⟨hx₁, hx₂⟩
    rw [hbot, ClosedSubsets.coe_bot] at hxC
    exact hxC
  have hmem₁ : (C₁ : Set X) ∈ ((↑) : ClosedSubsets L → Set X) '' F := ⟨C₁, hC₁F, rfl⟩
  have hmem₂ : (C₂ : Set X) ∈ ((↑) : ClosedSubsets L → Set X) '' H := ⟨C₂, hC₂H, rfl⟩
  have hCF : C ∈ F \ {⊥} :=
    ⟨hF C (Set.inter_subset_left.trans (Set.subset_sUnion_of_mem hmem₁)), hCne⟩
  have hCH : C ∈ H \ {⊥} :=
    ⟨hH C (Set.inter_subset_right.trans (Set.subset_sUnion_of_mem hmem₂)), hCne⟩
  exact Set.disjoint_left.mp hdisj hCF hCH

/-- A filter $\mathfrak{F}$ on $\mathcal{C}_L$ is *saturated* if it has a filter-base of
saturated subsets. -/
def IsSaturatedFilter {L : Filter X → Set X} (FF : Filter (ClosedSubsets L)) : Prop :=
  ∀ s ∈ FF, ∃ t ∈ FF, IsSaturatedSet t ∧ t ⊆ s

/-- Unfolding characterization of `IsSaturatedFilter`. -/
@[grind =]
lemma isSaturatedFilter_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)} :
    IsSaturatedFilter FF ↔ ∀ s ∈ FF, ∃ t ∈ FF, IsSaturatedSet t ∧ t ⊆ s :=
  Iff.rfl

/-- Every erected filter `erectedFilter L F` is saturated. -/
lemma isSaturatedFilter_erectedFilter (L : Filter X → Set X) (F : Filter X) :
    IsSaturatedFilter (erectedFilter L F) := by
  intro s hs
  rcases mem_erectedFilter_iff.mp hs with ⟨A, hAF, hAs⟩
  exact ⟨erectedSet L A, mem_erectedFilter_iff.mpr ⟨A, hAF, Set.Subset.rfl⟩,
    isSaturatedSet_erectedSet L A, hAs⟩

end ClosedSubsetsSection

section ReductionAndKuratowski

variable {X : Type*}

/-- Hyperspace reduction
$\mathrm{rdc}\,\mathfrak{F} = \{\bigcup_{C \in \mathcal{F}} C \mid \mathcal{F} \in \mathfrak{F}\}$
of a filter $\mathfrak{F}$ on $\mathcal{C}_L$. -/
def closedReduction {L : Filter X → Set X} (FF : Filter (ClosedSubsets L)) : Set (Set X) :=
  Set.reduction
    ((fun s : Set (ClosedSubsets L) ↦ ((↑) : ClosedSubsets L → Set X) '' s) '' FF.sets)

/-- Definitional unfolding of `closedReduction`. -/
lemma closedReduction_def {L : Filter X → Set X} (FF : Filter (ClosedSubsets L)) :
    closedReduction FF =
      Set.reduction
        ((fun s : Set (ClosedSubsets L) ↦ ((↑) : ClosedSubsets L → Set X) '' s) '' FF.sets) :=
  rfl

/-- Membership characterization for `closedReduction`. -/
@[simp, grind =]
lemma mem_closedReduction_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)} {U : Set X} :
    U ∈ closedReduction FF ↔ ∃ s ∈ FF, ⋃₀ (((↑) : ClosedSubsets L → Set X) '' s) = U := by
  simp only [closedReduction, Set.mem_reduction_iff, Set.mem_image]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hU⟩ ↦ ⟨s, hs, hU⟩, fun ⟨s, hs, hU⟩ ↦ ⟨_, ⟨s, hs, rfl⟩, hU⟩⟩

/-- Hyperspace reduction $\mathrm{rdc}(\mathfrak{F}^\#)$ of the grill of a filter
$\mathfrak{F}$ on $\mathcal{C}_L$. -/
def closedReduction_grill {L : Filter X → Set X} (FF : Filter (ClosedSubsets L)) : Set (Set X) :=
  Set.reduction
    ((fun s : Set (ClosedSubsets L) ↦ ((↑) : ClosedSubsets L → Set X) '' s) '' FF.grill)

/-- Definitional unfolding of `closedReduction_grill`. -/
lemma closedReduction_grill_def {L : Filter X → Set X} (FF : Filter (ClosedSubsets L)) :
    closedReduction_grill FF =
      Set.reduction
        ((fun s : Set (ClosedSubsets L) ↦ ((↑) : ClosedSubsets L → Set X) '' s) '' FF.grill) :=
  rfl

/-- Membership characterization for `closedReduction_grill`. -/
@[simp, grind =]
lemma mem_closedReduction_grill_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    {U : Set X} :
    U ∈ closedReduction_grill FF ↔
      ∃ H ∈ FF.grill, ⋃₀ (((↑) : ClosedSubsets L → Set X) '' H) = U := by
  simp only [closedReduction_grill, Set.mem_reduction_iff, Set.mem_image]
  exact ⟨fun ⟨_, ⟨H, hH, rfl⟩, hU⟩ ↦ ⟨H, hH, hU⟩, fun ⟨H, hH, hU⟩ ↦ ⟨_, ⟨H, hH, rfl⟩, hU⟩⟩

/-- Every `closedReduction FF` forms a filter basis on $X$. -/
lemma isBasis_closedReduction {L : Filter X → Set X} (FF : Filter (ClosedSubsets L)) :
    Filter.IsBasis (fun U : Set X ↦ U ∈ closedReduction FF) id where
  nonempty := ⟨⋃₀ (((↑) : ClosedSubsets L → Set X) '' (Set.univ : Set (ClosedSubsets L))),
    mem_closedReduction_iff.mpr ⟨Set.univ, Filter.univ_mem, rfl⟩⟩
  inter {U₁ U₂} hU₁ hU₂ := by
    rcases mem_closedReduction_iff.mp hU₁ with ⟨s₁, hs₁, rfl⟩
    rcases mem_closedReduction_iff.mp hU₂ with ⟨s₂, hs₂, rfl⟩
    refine ⟨⋃₀ (((↑) : ClosedSubsets L → Set X) '' (s₁ ∩ s₂)),
      mem_closedReduction_iff.mpr ⟨s₁ ∩ s₂, Filter.inter_mem hs₁ hs₂, rfl⟩,
      Set.subset_inter (Set.sUnion_mono (Set.image_mono Set.inter_subset_left))
        (Set.sUnion_mono (Set.image_mono Set.inter_subset_right))⟩

/-- If $\mathfrak{F}$ is a filter on $\mathcal{C}_L$ not containing
$\{C \in \mathcal{C}_L \mid C = \emptyset\}$, then `Filter.generate (closedReduction FF)` is a
proper filter on $X$. -/
theorem neBot_generate_closedReduction {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    (hempty : {C : ClosedSubsets L | (C : Set X) = ∅} ∉ FF) :
    (Filter.generate (closedReduction FF)).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hemp_mem : (∅ : Set X) ∈ Filter.generate (closedReduction FF) := by
    rw [hbot]
    trivial
  rcases Filter.mem_generate_iff.mp hemp_mem with ⟨T, hTsub, hTfin, hTs⟩
  have hEx : ∀ F : Finset (Set X), (↑F : Set (Set X)) ⊆ closedReduction FF →
      ∃ s ∈ FF, ⋃₀ (((↑) : ClosedSubsets L → Set X) '' s) ⊆ ⋂₀ (↑F : Set (Set X)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Set.univ, Filter.univ_mem, by simp⟩
    | insert U F hU ih =>
      intro hsub
      rcases mem_closedReduction_iff.mp (hsub (Finset.mem_insert_self U F)) with ⟨s₁, hs₁, rfl⟩
      rcases ih fun V hV ↦ hsub (Finset.mem_insert_of_mem hV) with ⟨s₂, hs₂, hF⟩
      refine ⟨s₁ ∩ s₂, Filter.inter_mem hs₁ hs₂, ?_⟩
      rw [Finset.coe_insert, Set.sInter_insert]
      exact Set.subset_inter (Set.sUnion_mono (Set.image_mono Set.inter_subset_left))
        ((Set.sUnion_mono (Set.image_mono Set.inter_subset_right)).trans hF)
  lift T to Finset (Set X) using hTfin
  rcases hEx T hTsub with ⟨s, hs, hsub⟩
  have hs_sub : s ⊆ {C : ClosedSubsets L | (C : Set X) = ∅} := by
    intro C hCs
    have hmem : (C : Set X) ∈ ((↑) : ClosedSubsets L → Set X) '' s := ⟨C, hCs, rfl⟩
    exact Set.subset_empty_iff.mp ((Set.subset_sUnion_of_mem hmem).trans (hsub.trans hTs))
  exact hempty (Filter.mem_of_superset hs hs_sub)

/-- Ordering between `Filter.generate (closedReduction (erectedFilter L F))` and `F`
($(\mathrm{rdc}(e^\natural \mathcal{F}))^\uparrow \ge \mathcal{F}$). -/
lemma generate_closedReduction_erectedFilter_le (L : Filter X → Set X) (F : Filter X) :
    Filter.generate (closedReduction (erectedFilter L F)) ≤ F := by
  intro A hAF
  refine Filter.mem_generate_iff.mpr
    ⟨{⋃₀ (((↑) : ClosedSubsets L → Set X) '' erectedSet L A)}, fun _ h ↦ ?_,
      Set.finite_singleton _, ?_⟩
  · rw [Set.mem_singleton_iff.mp h]
    exact mem_closedReduction_iff.mpr ⟨erectedSet L A,
      mem_erectedFilter_iff.mpr ⟨A, hAF, Set.Subset.rfl⟩, rfl⟩
  · rw [Set.sInter_singleton]
    refine Set.sUnion_subset fun S hS ↦ ?_
    rcases hS with ⟨C, hCA, rfl⟩
    exact hCA

/-- Ordering between `FF` and `erectedFilter L (Filter.generate (closedReduction FF))`
($\mathfrak{F} \ge e^\natural(\mathrm{rdc}\,\mathfrak{F})$). -/
lemma le_erectedFilter_generate_closedReduction {L : Filter X → Set X}
    (FF : Filter (ClosedSubsets L)) :
    FF ≤ erectedFilter L (Filter.generate (closedReduction FF)) := by
  intro s hs
  rcases mem_erectedFilter_iff.mp hs with ⟨U, hU, hUs⟩
  rcases Filter.mem_generate_iff.mp hU with ⟨T, hTsub, hTfin, hTs⟩
  have hMem : ∀ V ∈ T, erectedSet L V ∈ FF := by
    intro V hVT
    rcases mem_closedReduction_iff.mp (hTsub hVT) with ⟨F, hFF, rfl⟩
    refine Filter.mem_of_superset hFF fun C hCF ↦ ?_
    have hmem : (C : Set X) ∈ ((↑) : ClosedSubsets L → Set X) '' F := ⟨C, hCF, rfl⟩
    exact Set.subset_sUnion_of_mem hmem
  have hInter : ⋂ V ∈ T, erectedSet L V ∈ FF := (Filter.biInter_mem hTfin).mpr hMem
  refine Filter.mem_of_superset hInter fun C hC ↦ hUs (mem_erectedSet_iff.mpr fun x hxC ↦ hTs ?_)
  exact Set.mem_sInter.mpr fun V hVT ↦ (Set.mem_iInter₂.mp hC V hVT) hxC

/-- Adherence $\mathrm{adh}_L(\mathcal{A}) = \bigcup_{\mathbb{F}X \ni \mathcal{G} \# \mathcal{A}}
L(\mathcal{G})$ of an arbitrary family $\mathcal{A} \subseteq \mathcal{P}(X)$ under $L$. -/
def adherenceFamily (L : Filter X → Set X) (A : Set (Set X)) : Set X :=
  {x : X | ∃ G : Filter X, Set.Meshes G.sets A ∧ x ∈ L G}

/-- Definitional unfolding of `adherenceFamily`. -/
lemma adherenceFamily_def (L : Filter X → Set X) (A : Set (Set X)) :
    adherenceFamily L A = {x : X | ∃ G : Filter X, Set.Meshes G.sets A ∧ x ∈ L G} :=
  rfl

/-- Membership characterization for `adherenceFamily`. -/
@[grind =]
lemma mem_adherenceFamily_iff {L : Filter X → Set X} {A : Set (Set X)} {x : X} :
    x ∈ adherenceFamily L A ↔ ∃ G : Filter X, Set.Meshes G.sets A ∧ x ∈ L G :=
  Iff.rfl

/-- When `A` is a filter basis, `adherenceFamily L A` coincides with
`adherenceFamily L (Filter.generate A).sets`. -/
lemma adherenceFamily_eq_adherenceFamily_generate {L : Filter X → Set X} {A : Set (Set X)}
    (hBasis : Filter.IsBasis (fun U : Set X ↦ U ∈ A) id) :
    adherenceFamily L A = adherenceFamily L (Filter.generate A).sets := by
  have hGen : Filter.generate A = hBasis.filter := by
    rw [hBasis.filter_eq_generate]
    congr 1
    ext U
    simp
  ext x
  simp only [mem_adherenceFamily_iff]
  refine ⟨fun ⟨G, hMesh, hx⟩ ↦ ⟨G, fun _ hS U hU ↦ ?_, hx⟩,
    fun ⟨G, hMesh, hx⟩ ↦ ⟨G, fun _ hS U hU ↦ ?_, hx⟩⟩
  · have hU' : U ∈ hBasis.filter := by
      rw [← hGen]
      exact hU
    rcases hBasis.mem_filter_iff.mp hU' with ⟨V, hVA, hVU⟩
    exact (hMesh hS V hVA).mono (Set.inter_subset_inter_right _ hVU)
  · have hU' : U ∈ (Filter.generate A).sets := Filter.mem_generate_of_mem hU
    exact hMesh hS U hU'

/-- For a pretopological convergence operator $L$, $x \in \mathrm{adh}_L(\mathcal{A})$ iff
$\mathcal{V}_L(x)$ meshes with $\mathcal{A}$. -/
lemma mem_adherenceFamily_iff_meshes_nhds {L : Filter X → Set X}
    (hL : FilterConvergence.IsPretopologicalSpace L) {A : Set (Set X)} {x : X} :
    x ∈ adherenceFamily L A ↔ Set.Meshes (FilterConvergence.nhds L x).sets A :=
  ⟨fun ⟨_, hMesh, hx⟩ _ hS ↦ hMesh (hL.mem_iff_le_nhds.mp hx hS),
    fun hMesh ↦ ⟨FilterConvergence.nhds L x, hMesh, hL.mem_iff_le_nhds.mpr le_rfl⟩⟩

/-- Upper Kuratowski convergence $\lim_{uK}$ on $\mathcal{C}_L$:
$A \in \lim_{uK}\mathfrak{F} \iff \mathrm{adh}_L(\mathrm{rdc}\,\mathfrak{F}) \subseteq A$. -/
def upperKuratowskiLimit (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    Set (ClosedSubsets L) :=
  {A : ClosedSubsets L | adherenceFamily L (closedReduction FF) ⊆ (A : Set X)}

/-- Definitional unfolding of `upperKuratowskiLimit`. -/
lemma upperKuratowskiLimit_def (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    upperKuratowskiLimit L FF =
      {A : ClosedSubsets L | adherenceFamily L (closedReduction FF) ⊆ (A : Set X)} :=
  rfl

/-- Membership characterization for `upperKuratowskiLimit`. -/
@[simp, grind =]
lemma mem_upperKuratowskiLimit_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    {A : ClosedSubsets L} :
    A ∈ upperKuratowskiLimit L FF ↔ adherenceFamily L (closedReduction FF) ⊆ (A : Set X) :=
  Iff.rfl

/-- Lower Kuratowski convergence $\lim_{lK}$ on $\mathcal{C}_L$:
$A \in \lim_{lK}\mathfrak{F} \iff A \subseteq \mathrm{adh}_L(\mathrm{rdc}(\mathfrak{F}^\#))$. -/
def lowerKuratowskiLimit (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    Set (ClosedSubsets L) :=
  {A : ClosedSubsets L | (A : Set X) ⊆ adherenceFamily L (closedReduction_grill FF)}

/-- Definitional unfolding of `lowerKuratowskiLimit`. -/
lemma lowerKuratowskiLimit_def (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    lowerKuratowskiLimit L FF =
      {A : ClosedSubsets L | (A : Set X) ⊆ adherenceFamily L (closedReduction_grill FF)} :=
  rfl

/-- Membership characterization for `lowerKuratowskiLimit`. -/
@[simp, grind =]
lemma mem_lowerKuratowskiLimit_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    {A : ClosedSubsets L} :
    A ∈ lowerKuratowskiLimit L FF ↔
      (A : Set X) ⊆ adherenceFamily L (closedReduction_grill FF) :=
  Iff.rfl

/-- Kuratowski convergence $\lim_K = \lim_{uK} \cap \lim_{lK}$ on $\mathcal{C}_L$. -/
def kuratowskiLimit (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    Set (ClosedSubsets L) :=
  upperKuratowskiLimit L FF ∩ lowerKuratowskiLimit L FF

/-- Definitional unfolding of `kuratowskiLimit`. -/
lemma kuratowskiLimit_def (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    kuratowskiLimit L FF = upperKuratowskiLimit L FF ∩ lowerKuratowskiLimit L FF :=
  rfl

/-- Membership characterization for `kuratowskiLimit`. -/
@[simp, grind =]
lemma mem_kuratowskiLimit_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    {A : ClosedSubsets L} :
    A ∈ kuratowskiLimit L FF ↔
      A ∈ upperKuratowskiLimit L FF ∧ A ∈ lowerKuratowskiLimit L FF :=
  Iff.rfl

/-- Upper Kuratowski convergence is a preconvergence on $\mathcal{C}_L$. -/
lemma isPreconvergence_upperKuratowskiLimit (L : Filter X → Set X) :
    FilterConvergence.IsPreconvergence (upperKuratowskiLimit L) := by
  intro FF GG hFG A hA x hx
  rcases hx with ⟨G, hMesh, hxG⟩
  refine hA ⟨G, fun S hS U hU ↦ ?_, hxG⟩
  rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
  exact hMesh hS (⋃₀ (((↑) : ClosedSubsets L → Set X) '' s))
    (mem_closedReduction_iff.mpr ⟨s, hFG hs, rfl⟩)

/-- Upper Kuratowski convergence is always centered on $\mathcal{C}_L$. -/
lemma isCentered_upperKuratowskiLimit (L : Filter X → Set X) :
    FilterConvergence.IsCentered (upperKuratowskiLimit L) := by
  intro A x hx
  rcases hx with ⟨G, hMesh, hxG⟩
  refine A.2 (fun S hS ↦ ?_) hxG
  have hmem : (A : Set X) ∈ closedReduction (pure A) :=
    mem_closedReduction_iff.mpr ⟨{A}, Filter.mem_pure.mpr rfl, by simp⟩
  exact hMesh hS (A : Set X) hmem

/-- Upper Kuratowski convergence is a Kent convergence space on $\mathcal{C}_L$. -/
lemma isKentSpace_upperKuratowskiLimit (L : Filter X → Set X) :
    FilterConvergence.IsKentSpace (upperKuratowskiLimit L) :=
  ⟨isPreconvergence_upperKuratowskiLimit L, isCentered_upperKuratowskiLimit L⟩

/-- Lower Kuratowski convergence is a preconvergence on $\mathcal{C}_L$. -/
lemma isPreconvergence_lowerKuratowskiLimit (L : Filter X → Set X) :
    FilterConvergence.IsPreconvergence (lowerKuratowskiLimit L) := by
  intro FF GG hFG A hA x hxA
  rcases hA hxA with ⟨G, hMesh, hxG⟩
  refine ⟨G, fun S hS U hU ↦ ?_, hxG⟩
  rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
  exact hMesh hS (⋃₀ (((↑) : ClosedSubsets L → Set X) '' H))
    (mem_closedReduction_grill_iff.mpr ⟨H, Filter.grill_mono_filter hFG hH, rfl⟩)

/-- Lower Kuratowski convergence is centered whenever $L$ is centered. -/
lemma isCentered_lowerKuratowskiLimit {L : Filter X → Set X} (hL : FilterConvergence.IsCentered L) :
    FilterConvergence.IsCentered (lowerKuratowskiLimit L) := by
  intro A x hxA
  refine ⟨pure x, fun S hS U hU ↦ ?_, hL x⟩
  rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
  rcases hH {A} (Filter.mem_pure.mpr rfl) with ⟨B, hBA, hBH⟩
  rw [Set.mem_singleton_iff.mp hBA] at hBH
  exact ⟨x, Filter.mem_pure.mp hS, Set.mem_sUnion.mpr ⟨(A : Set X), ⟨A, hBH, rfl⟩, hxA⟩⟩

/-- Lower Kuratowski convergence is a Kent convergence space whenever $L$ is centered. -/
lemma isKentSpace_lowerKuratowskiLimit {L : Filter X → Set X}
    (hL : FilterConvergence.IsCentered L) :
    FilterConvergence.IsKentSpace (lowerKuratowskiLimit L) :=
  ⟨isPreconvergence_lowerKuratowskiLimit L, isCentered_lowerKuratowskiLimit hL⟩

/-- Kuratowski convergence is a Kent convergence space whenever $L$ is centered. -/
lemma isKentSpace_kuratowskiLimit {L : Filter X → Set X} (hL : FilterConvergence.IsCentered L) :
    FilterConvergence.IsKentSpace (kuratowskiLimit L) :=
  ⟨fun _ _ hFG _ hA ↦ ⟨isPreconvergence_upperKuratowskiLimit L hFG hA.1,
      isPreconvergence_lowerKuratowskiLimit L hFG hA.2⟩,
    fun A ↦ ⟨isCentered_upperKuratowskiLimit L A, isCentered_lowerKuratowskiLimit hL A⟩⟩

section FellAndVietoris

variable [TopologicalSpace X]

/-- Cocompact (upper-Fell) topology on `ClosedSubsets L`, generated by subbasic sets `missSet K`
for compact $K \subseteq X$. -/
@[instance_reducible]
def upperFellTopology (L : Filter X → Set X) : TopologicalSpace (ClosedSubsets L) :=
  TopologicalSpace.generateFrom
    {S : Set (ClosedSubsets L) | ∃ K : Set X, IsCompact K ∧ S = missSet K}

/-- Lower Vietoris topology on `ClosedSubsets L`, generated by subbasic sets `hitSet U` for open
$U \subseteq X$. -/
@[instance_reducible]
def lowerVietorisTopology (L : Filter X → Set X) : TopologicalSpace (ClosedSubsets L) :=
  TopologicalSpace.generateFrom
    {S : Set (ClosedSubsets L) | ∃ U : Set X, IsOpen U ∧ S = hitSet U}

/-- Fell topology on `ClosedSubsets L`, generated by the union of the upper-Fell and
lower-Vietoris subbases (the supremum of `upperFellTopology L` and `lowerVietorisTopology L`). -/
@[instance_reducible]
def fellTopology (L : Filter X → Set X) : TopologicalSpace (ClosedSubsets L) :=
  TopologicalSpace.generateFrom
    ({S : Set (ClosedSubsets L) | ∃ K : Set X, IsCompact K ∧ S = missSet K} ∪
      {S : Set (ClosedSubsets L) | ∃ U : Set X, IsOpen U ∧ S = hitSet U})

/-- Upper-Fell (cocompact) filter limit operator on `ClosedSubsets L`. -/
def upperFellLimit (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    Set (ClosedSubsets L) :=
  @FilterConvergence.topologicalLimit (ClosedSubsets L) (upperFellTopology L) FF

/-- Definitional unfolding of `upperFellLimit`. -/
lemma upperFellLimit_def (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    upperFellLimit L FF =
      @FilterConvergence.topologicalLimit (ClosedSubsets L) (upperFellTopology L) FF :=
  rfl

/-- Subbasic characterization of `upperFellLimit`: $A \in \lim_{uF}\mathfrak{F}$ iff
$K^+ \in \mathfrak{F}$ for every compact $K \subseteq X$ disjoint from $A$. -/
lemma mem_upperFellLimit_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    {A : ClosedSubsets L} :
    A ∈ upperFellLimit L FF ↔
      ∀ K : Set X, IsCompact K → Disjoint (A : Set X) K → missSet (L := L) K ∈ FF := by
  let _ : TopologicalSpace (ClosedSubsets L) := upperFellTopology L
  rw [upperFellLimit_def, FilterConvergence.mem_topologicalLimit_iff]
  have hid : Filter.Tendsto id FF (𝓝 A) ↔ FF ≤ 𝓝 A := Iff.rfl
  rw [← hid, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  refine ⟨fun h K hK hdisj ↦ h (missSet K) ⟨K, hK, rfl⟩ hdisj, fun h S hS hAS ↦ ?_⟩
  rcases hS with ⟨K, hK, rfl⟩
  exact h K hK hAS

/-- Lower-Vietoris filter limit operator on `ClosedSubsets L`. -/
def lowerVietorisLimit (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    Set (ClosedSubsets L) :=
  @FilterConvergence.topologicalLimit (ClosedSubsets L) (lowerVietorisTopology L) FF

/-- Definitional unfolding of `lowerVietorisLimit`. -/
lemma lowerVietorisLimit_def (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    lowerVietorisLimit L FF =
      @FilterConvergence.topologicalLimit (ClosedSubsets L) (lowerVietorisTopology L) FF :=
  rfl

/-- Subbasic characterization of `lowerVietorisLimit`: $A \in \lim_{lV}\mathfrak{F}$ iff
$U^- \in \mathfrak{F}$ for every open $U \subseteq X$ meeting $A$. -/
lemma mem_lowerVietorisLimit_iff {L : Filter X → Set X} {FF : Filter (ClosedSubsets L)}
    {A : ClosedSubsets L} :
    A ∈ lowerVietorisLimit L FF ↔
      ∀ U : Set X, IsOpen U → ((A : Set X) ∩ U).Nonempty → hitSet (L := L) U ∈ FF := by
  let _ : TopologicalSpace (ClosedSubsets L) := lowerVietorisTopology L
  rw [lowerVietorisLimit_def, FilterConvergence.mem_topologicalLimit_iff]
  have hid : Filter.Tendsto id FF (𝓝 A) ↔ FF ≤ 𝓝 A := Iff.rfl
  rw [← hid, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  refine ⟨fun h U hU hAU ↦ h (hitSet U) ⟨U, hU, rfl⟩ hAU, fun h S hS hAS ↦ ?_⟩
  rcases hS with ⟨U, hU, rfl⟩
  exact h U hU hAS

/-- Fell filter limit operator on `ClosedSubsets L`. -/
def fellLimit (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    Set (ClosedSubsets L) :=
  @FilterConvergence.topologicalLimit (ClosedSubsets L) (fellTopology L) FF

/-- Definitional unfolding of `fellLimit`. -/
lemma fellLimit_def (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    fellLimit L FF =
      @FilterConvergence.topologicalLimit (ClosedSubsets L) (fellTopology L) FF :=
  rfl

/-- Fell convergence is the intersection of upper-Fell and lower-Vietoris convergences. -/
lemma fellLimit_eq_inter (L : Filter X → Set X) (FF : Filter (ClosedSubsets L)) :
    fellLimit L FF = upperFellLimit L FF ∩ lowerVietorisLimit L FF := by
  ext A
  rw [Set.mem_inter_iff, mem_upperFellLimit_iff, mem_lowerVietorisLimit_iff]
  let _ : TopologicalSpace (ClosedSubsets L) := fellTopology L
  rw [fellLimit_def, FilterConvergence.mem_topologicalLimit_iff]
  have hid : Filter.Tendsto id FF (𝓝 A) ↔ FF ≤ 𝓝 A := Iff.rfl
  rw [← hid, TopologicalSpace.tendsto_nhds_generateFrom_iff]
  refine ⟨fun h ↦ ⟨fun K hK hdisj ↦ h (missSet K) (Or.inl ⟨K, hK, rfl⟩) hdisj,
    fun U hU hAU ↦ h (hitSet U) (Or.inr ⟨U, hU, rfl⟩) hAU⟩, fun ⟨hu, hl⟩ S hS hAS ↦ ?_⟩
  rcases hS with ⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩
  · exact hu K hK hAS
  · exact hl U hU hAS

end FellAndVietoris

section GrillReductionAndPretop

variable {L : Filter X → Set X}

/-- Equation (`eq:BingrillofrdcF`) of Lemma `lem:grillrdc`:
$B \in (\mathrm{rdc}\,\mathfrak{F})^\# \iff B^- \in \mathfrak{F}^\#$. -/
theorem mem_grill_closedReduction_iff (FF : Filter (ClosedSubsets L)) (B : Set X) :
    B ∈ Set.grill (closedReduction FF) ↔ hitSet (L := L) B ∈ FF.grill := by
  simp only [Set.mem_grill_iff, mem_closedReduction_iff, Filter.mem_grill_iff]
  refine ⟨fun h s hs ↦ ?_, fun h U ⟨s, hs, hU⟩ ↦ ?_⟩
  · rcases h (⋃₀ (((↑) : ClosedSubsets L → Set X) '' s)) ⟨s, hs, rfl⟩ with ⟨x, hxB, hxU⟩
    rcases Set.mem_sUnion.mp hxU with ⟨_, ⟨C, hCs, rfl⟩, hxC⟩
    exact ⟨C, hCs, ⟨x, hxC, hxB⟩⟩
  · subst hU
    rcases h s hs with ⟨C, hCs, x, hxC, hxB⟩
    exact ⟨x, hxB, Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCs, rfl⟩, hxC⟩⟩

/-- Forward implication of the second part of Lemma `lem:grillrdc`: if
$(\mathcal{H} \setminus \{\emptyset\}) \in \mathfrak{F}^\#$, then
$\bigcup \mathcal{H} \in (\mathrm{rdc}\,\mathfrak{F})^\#$. -/
lemma mem_grill_closedReduction_of_mem_grill {FF : Filter (ClosedSubsets L)}
    {H : Set (ClosedSubsets L)} (hH : (H \ {⊥}) ∈ FF.grill) :
    ⋃₀ (((↑) : ClosedSubsets L → Set X) '' H) ∈ Set.grill (closedReduction FF) := by
  intro U hU
  rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
  rcases hH s hs with ⟨C, hCs, hCH, hCne⟩
  have hCnonempty : (C : Set X).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun hempty ↦ hCne ?_
    exact ClosedSubsets.ext (hempty.trans ClosedSubsets.coe_bot.symm)
  rcases hCnonempty with ⟨x, hxC⟩
  exact ⟨x, Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCH, rfl⟩, hxC⟩,
    Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCs, rfl⟩, hxC⟩⟩

/-- Backward implication of the second part of Lemma `lem:grillrdc`: for a saturated filter
$\mathfrak{F}$ and a saturated subset $\mathcal{H} \subseteq \mathcal{C}_L$,
$\bigcup \mathcal{H} \in (\mathrm{rdc}\,\mathfrak{F})^\# \implies
(\mathcal{H} \setminus \{\emptyset\}) \in \mathfrak{F}^\#$. -/
lemma mem_grill_of_mem_grill_closedReduction {FF : Filter (ClosedSubsets L)}
    {H : Set (ClosedSubsets L)} (hFF : IsSaturatedFilter FF) (hHsat : IsSaturatedSet H)
    (hmem : ⋃₀ (((↑) : ClosedSubsets L → Set X) '' H) ∈ Set.grill (closedReduction FF)) :
    (H \ {⊥}) ∈ FF.grill := by
  rw [Filter.mem_grill_iff_compl_notMem]
  intro hcompl
  rcases hFF (H \ {⊥})ᶜ hcompl with ⟨F, hFF', hFsat, hsub⟩
  have hdisj_diff : Disjoint (F \ {⊥}) (H \ {⊥}) := by
    rw [Set.disjoint_left]
    exact fun C hCF hCH ↦ hsub hCF.1 hCH
  have hdisj : Disjoint (⋃₀ (((↑) : ClosedSubsets L → Set X) '' F))
      (⋃₀ (((↑) : ClosedSubsets L → Set X) '' H)) :=
    disjoint_sUnion_image_of_isSaturatedSet hFsat hHsat hdisj_diff
  rcases hmem (⋃₀ (((↑) : ClosedSubsets L → Set X) '' F))
    (mem_closedReduction_iff.mpr ⟨F, hFF', rfl⟩) with ⟨x, hxH, hxF⟩
  exact Set.disjoint_left.mp hdisj hxF hxH

/-- Second part of Lemma `lem:grillrdc` (repaired for $\emptyset \in \mathcal{C}_L$): for a
saturated filter $\mathfrak{F}$ and a saturated subset $\mathcal{H} \subseteq \mathcal{C}_L$,
$(\mathcal{H} \setminus \{\emptyset\}) \in \mathfrak{F}^\# \iff
\bigcup \mathcal{H} \in (\mathrm{rdc}\,\mathfrak{F})^\#$. -/
theorem mem_grill_iff_closedReduction_mem_grill {FF : Filter (ClosedSubsets L)}
    {H : Set (ClosedSubsets L)} (hFF : IsSaturatedFilter FF) (hHsat : IsSaturatedSet H) :
    (H \ {⊥}) ∈ FF.grill ↔
      ⋃₀ (((↑) : ClosedSubsets L → Set X) '' H) ∈ Set.grill (closedReduction FF) :=
  ⟨mem_grill_closedReduction_of_mem_grill,
    mem_grill_of_mem_grill_closedReduction hFF hHsat⟩

/-- Equation (`eq:BingrillofrdcFgrill`) of Lemma `lem:grillrdc`:
$B \in (\mathrm{rdc}(\mathfrak{F}^\#))^\# \iff B^- \in \mathfrak{F}$. -/
theorem mem_grill_closedReduction_grill_iff (FF : Filter (ClosedSubsets L)) (B : Set X) :
    B ∈ Set.grill (closedReduction_grill FF) ↔ hitSet (L := L) B ∈ FF := by
  simp only [Set.mem_grill_iff, mem_closedReduction_grill_iff]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun h U ⟨H, hH, hU⟩ ↦ ?_⟩
  · have hcompl : (hitSet (L := L) B)ᶜ ∈ FF.grill :=
      Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot)
    rcases h (⋃₀ (((↑) : ClosedSubsets L → Set X) '' (hitSet (L := L) B)ᶜ))
      ⟨_, hcompl, rfl⟩ with ⟨x, hxB, hxU⟩
    rcases Set.mem_sUnion.mp hxU with ⟨_, ⟨C, hCnot, rfl⟩, hxC⟩
    exact hCnot ⟨x, hxC, hxB⟩
  · subst hU
    rcases hH (hitSet (L := L) B) h with ⟨C, hCB, hCH⟩
    rcases hCB with ⟨x, hxC, hxB⟩
    exact ⟨x, hxB, Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCH, rfl⟩, hxC⟩⟩

private lemma le_iInf_generate_hitSet_iff (FF : Filter (ClosedSubsets L)) (A : ClosedSubsets L) :
    FF ≤ ⨅ x ∈ (A : Set X),
        Filter.generate {hitSet (L := L) V | V ∈ FilterConvergence.nhds L x} ↔
      ∀ x ∈ (A : Set X), ∀ V ∈ FilterConvergence.nhds L x, hitSet (L := L) V ∈ FF := by
  simp only [le_iInf_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun h V hV ↦ h (Filter.mem_generate_of_mem ⟨V, hV, rfl⟩),
    fun h s hs ↦ ?_⟩
  rcases Filter.mem_generate_iff.mp hs with ⟨T, hTsub, hTfin, hTs⟩
  refine Filter.mem_of_superset ((Filter.sInter_mem hTfin).mpr fun u hu ↦ ?_) hTs
  rcases hTsub hu with ⟨V, hV, rfl⟩
  exact h V hV

private lemma mem_lowerKuratowskiLimit_iff_le_iInf
    (hL : FilterConvergence.IsPretopologicalSpace L) (FF : Filter (ClosedSubsets L))
    (A : ClosedSubsets L) :
    A ∈ lowerKuratowskiLimit L FF ↔
      FF ≤ ⨅ x ∈ (A : Set X),
        Filter.generate {hitSet (L := L) V | V ∈ FilterConvergence.nhds L x} := by
  rw [mem_lowerKuratowskiLimit_iff, le_iInf_generate_hitSet_iff]
  refine ⟨fun h x hxA V hV ↦ ?_, fun h x hxA ↦ ?_⟩
  · have hMesh := (mem_adherenceFamily_iff_meshes_nhds hL).mp (h hxA)
    exact (mem_grill_closedReduction_grill_iff FF V).mp (hMesh hV)
  · refine (mem_adherenceFamily_iff_meshes_nhds hL).mpr fun V hV ↦ ?_
    exact (mem_grill_closedReduction_grill_iff FF V).mpr (h x hxA V hV)

/-- Proposition `prop:pretoplK` (Part 1): if $(X, L)$ is a pretopological space, then
$(\mathcal{C}_L, \lim_{lK})$ is also a pretopological space. -/
theorem isPretopologicalSpace_lowerKuratowskiLimit
    (hL : FilterConvergence.IsPretopologicalSpace L) :
    FilterConvergence.IsPretopologicalSpace (lowerKuratowskiLimit L) := by
  refine ⟨isKentSpace_lowerKuratowskiLimit hL.1.2, fun Φ A hA ↦ ?_⟩
  rw [mem_lowerKuratowskiLimit_iff_le_iInf hL]
  refine sSup_le fun FF hFF ↦ ?_
  exact (mem_lowerKuratowskiLimit_iff_le_iInf hL FF A).mp (Set.mem_iInter₂.mp hA FF hFF)

/-- Proposition `prop:pretoplK` (Part 2): for every $A \in \mathcal{C}_L$, the neighborhood filter
$\mathcal{V}_{lK}(A)$ in a pretopological space $(X, L)$ equals the coarsest filter finer than
all $\{V^- \mid V \in \mathcal{V}_L(x)\}^\uparrow$ for $x \in A$. -/
theorem nhds_lowerKuratowskiLimit (hL : FilterConvergence.IsPretopologicalSpace L)
    (A : ClosedSubsets L) :
    FilterConvergence.nhds (lowerKuratowskiLimit L) A =
      ⨅ x ∈ (A : Set X),
        Filter.generate {hitSet (L := L) V | V ∈ FilterConvergence.nhds L x} := by
  let W := ⨅ x ∈ (A : Set X),
    Filter.generate {hitSet (L := L) V | V ∈ FilterConvergence.nhds L x}
  have hSet : {FF : Filter (ClosedSubsets L) | A ∈ lowerKuratowskiLimit L FF} = {FF | FF ≤ W} := by
    ext FF
    exact mem_lowerKuratowskiLimit_iff_le_iInf hL FF A
  rw [FilterConvergence.nhds_def, hSet]
  exact le_antisymm (sSup_le fun _ hFF ↦ hFF) (le_sSup (le_rfl : W ≤ W))

/-- In a topological space $X$, lower Vietoris convergence coincides with lower Kuratowski
convergence on $\mathcal{C}_X$. -/
theorem lowerVietorisLimit_eq_lowerKuratowskiLimit [TopologicalSpace X] :
    lowerVietorisLimit (FilterConvergence.topologicalLimit X) =
      lowerKuratowskiLimit (FilterConvergence.topologicalLimit X) := by
  ext FF A
  rw [mem_lowerVietorisLimit_iff,
    mem_lowerKuratowskiLimit_iff_le_iInf FilterConvergence.isPretopologicalSpace_topologicalLimit,
    le_iInf_generate_hitSet_iff]
  have hnhds : ∀ x : X,
      FilterConvergence.nhds (FilterConvergence.topologicalLimit X) x = 𝓝 x := fun x ↦ by
    rw [FilterConvergence.nhds_def]
    exact le_antisymm (sSup_le fun _ hG ↦ hG) (le_sSup (le_rfl : 𝓝 x ≤ 𝓝 x))
  simp only [hnhds]
  refine ⟨fun h x hxA V hV ↦ ?_, fun h U hU ⟨x, hxA, hxU⟩ ↦ h x hxA U (hU.mem_nhds hxU)⟩
  rcases mem_nhds_iff.mp hV with ⟨U, hUV, hU, hxU⟩
  exact Filter.mem_of_superset (h U hU ⟨x, hxA, hxU⟩) (hitSet_mono hUV)

end GrillReductionAndPretop

section NetsSection

variable {X : Type*}

/-- The eventuality filter $\mathcal{F}_{\mathcal{X}} = \mathrm{Filter.map}\, x\,
\mathrm{Filter.atTop}$ associated to a net $x : \Lambda \to X$ over a preordered index set. -/
def netFilter {Λ : Type*} [Preorder Λ] (x : Λ → X) : Filter X :=
  Filter.map x Filter.atTop

/-- Definitional unfolding of `netFilter`. -/
lemma netFilter_def {Λ : Type*} [Preorder Λ] (x : Λ → X) :
    netFilter x = Filter.map x Filter.atTop :=
  rfl

/-- Membership characterization for `netFilter` over a nonempty directed set. -/
lemma mem_netFilter_iff {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    {x : Λ → X} {S : Set X} :
    S ∈ netFilter x ↔ ∃ α : Λ, x '' Set.Ici α ⊆ S := by
  rw [netFilter_def, Filter.mem_map, Filter.mem_atTop_sets]
  simp only [Set.image_subset_iff]
  exact exists_congr fun _ ↦ Iff.rfl

/-- Grill characterization for `netFilter` over a nonempty directed set. -/
lemma mem_grill_netFilter_iff {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    {x : Λ → X} {S : Set X} :
    S ∈ (netFilter x).grill ↔ ∀ α : Λ, ∃ β ≥ α, x β ∈ S := by
  rw [Filter.mem_grill_iff_compl_notMem, mem_netFilter_iff]
  push Not
  simp only [Set.image_subset_iff, Set.not_subset, Set.mem_Ici, Set.mem_preimage,
    Set.mem_compl_iff, Classical.not_not]

/-- Generator characterization $\mathcal{F}_{\mathcal{X}} = \{\{x_\beta : \beta \ge \alpha\}
\mid \alpha \in \Lambda\}^\uparrow$ over a nonempty directed set. -/
lemma netFilter_eq_generate {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (x : Λ → X) :
    netFilter x = Filter.generate {S : Set X | ∃ α : Λ, x '' Set.Ici α = S} := by
  ext S
  rw [mem_netFilter_iff]
  have hBasis : Filter.IsBasis (fun _ : Λ ↦ True) (fun α : Λ ↦ x '' Set.Ici α) :=
    { nonempty := ⟨Classical.arbitrary Λ, trivial⟩
      inter := fun {α β} _ _ ↦ by
        rcases directed_of (· ≤ ·) α β with ⟨γ, hαγ, hβγ⟩
        refine ⟨γ, trivial, Set.subset_inter (Set.image_mono (Set.Ici_subset_Ici.mpr hαγ))
          (Set.image_mono (Set.Ici_subset_Ici.mpr hβγ))⟩ }
  have hGen : Filter.generate {S : Set X | ∃ α : Λ, x '' Set.Ici α = S} = hBasis.filter := by
    rw [hBasis.filter_eq_generate]
    congr 1
    ext U
    simp only [Set.mem_ofPred_eq, true_and]
  rw [hGen, hBasis.mem_filter_iff]
  simp only [true_and]

/-- Net convergence limit set $\lim_L \mathcal{X} = L(\mathcal{F}_{\mathcal{X}})$. -/
def netLimit (L : Filter X → Set X) {Λ : Type*} [Preorder Λ]
    (x : Λ → X) : Set X :=
  L (netFilter x)

/-- Definitional unfolding of `netLimit`. -/
lemma netLimit_def (L : Filter X → Set X) {Λ : Type*} [Preorder Λ]
    (x : Λ → X) :
    netLimit L x = L (netFilter x) :=
  rfl

/-- Quantitative approach net limit
$\lambda(\mathcal{X})(t) = \lambda(\mathcal{F}_{\mathcal{X}})(t)$ in a preconvergence approach
space. -/
def approachNet [PreconvergenceApproachSpace X] {Λ : Type*} [Preorder Λ]
    (x : Λ → X) (t : X) : ℝ≥0∞ :=
  PreconvergenceApproachSpace.approach (netFilter x) t

/-- Definitional unfolding of `approachNet`. -/
lemma approachNet_def [PreconvergenceApproachSpace X] {Λ : Type*} [Preorder Λ]
    (x : Λ → X) (t : X) :
    approachNet x t = PreconvergenceApproachSpace.approach (netFilter x) t :=
  rfl

/-- A subset $R \subseteq \Lambda$ of a preorder is *residual* if it contains a tail `Set.Ici α`. -/
def IsResidual {Λ : Type*} [Preorder Λ] (R : Set Λ) : Prop :=
  ∃ α : Λ, Set.Ici α ⊆ R

/-- Unfolding characterization of `IsResidual`. -/
@[grind =]
lemma isResidual_iff {Λ : Type*} [Preorder Λ] {R : Set Λ} :
    IsResidual R ↔ ∃ α : Λ, Set.Ici α ⊆ R :=
  Iff.rfl

/-- A subset $C \subseteq \Lambda$ of a preorder is *cofinal* if for every $\alpha \in \Lambda$
there exists $\beta \in C$ with $\alpha \le \beta$. -/
def IsCofinal {Λ : Type*} [Preorder Λ] (C : Set Λ) : Prop :=
  ∀ α : Λ, ∃ β ∈ C, α ≤ β

/-- Unfolding characterization of `IsCofinal`. -/
@[grind =]
lemma isCofinal_iff {Λ : Type*} [Preorder Λ] {C : Set Λ} :
    IsCofinal C ↔ ∀ α : Λ, ∃ β ∈ C, α ≤ β :=
  Iff.rfl

/-- A subset $C \subseteq \Lambda$ is cofinal iff its complement is not residual. -/
lemma isCofinal_iff_not_isResidual_compl {Λ : Type*} [Preorder Λ] (C : Set Λ) :
    IsCofinal C ↔ ¬ IsResidual Cᶜ := by
  simp only [IsCofinal, IsResidual, Set.subset_compl_iff_disjoint_right, Set.disjoint_left,
    Set.mem_Ici, not_exists, not_forall, Classical.not_not]
  exact ⟨fun h α ↦ by rcases h α with ⟨β, hβC, hαβ⟩; exact ⟨β, hαβ, hβC⟩,
    fun h α ↦ by rcases h α with ⟨β, hαβ, hβC⟩; exact ⟨β, hβC, hαβ⟩⟩

/-- Equation (`eq:residual`): if $R \subseteq \Lambda$ is residual, then
$\{x_\alpha : \alpha \in R\} \in \mathcal{F}_{\mathcal{X}}$. -/
lemma image_mem_netFilter_of_isResidual {Λ : Type*} [Preorder Λ]
    (x : Λ → X) {R : Set Λ} (hR : IsResidual R) :
    x '' R ∈ netFilter x := by
  rcases hR with ⟨α, hα⟩
  exact Filter.mem_of_superset (Filter.image_mem_map (Filter.mem_atTop α)) (Set.image_mono hα)

/-- Equation (`eq:cofinal`): if $C \subseteq \Lambda$ is cofinal over a nonempty directed set, then
$\{x_\alpha : \alpha \in C\} \in \mathcal{F}_{\mathcal{X}}^\#$. -/
lemma image_mem_grill_netFilter_of_isCofinal {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [Nonempty Λ] (x : Λ → X) {C : Set Λ} (hC : IsCofinal C) :
    x '' C ∈ (netFilter x).grill := by
  rw [mem_grill_netFilter_iff]
  intro α
  rcases hC α with ⟨β, hβC, hαβ⟩
  exact ⟨β, hαβ, ⟨β, hβC, rfl⟩⟩

/-- Converse of (`eq:residual`) for injective nets. -/
lemma isResidual_of_image_mem_netFilter {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [Nonempty Λ] {x : Λ → X} (hx : Function.Injective x) {R : Set Λ}
    (hR : x '' R ∈ netFilter x) :
    IsResidual R := by
  rcases mem_netFilter_iff.mp hR with ⟨α, hα⟩
  refine ⟨α, fun β hβ ↦ ?_⟩
  rcases hα ⟨β, hβ, rfl⟩ with ⟨γ, hγR, hEq⟩
  exact hx hEq ▸ hγR

/-- Converse of (`eq:cofinal`) for injective nets. -/
lemma isCofinal_of_image_mem_grill_netFilter {Λ : Type*} [Preorder Λ]
    {x : Λ → X} (hx : Function.Injective x) {C : Set Λ}
    (hC : x '' C ∈ (netFilter x).grill) :
    IsCofinal C := by
  rw [isCofinal_iff_not_isResidual_compl]
  intro hcompl
  have hmem : x '' Cᶜ ∈ netFilter x := image_mem_netFilter_of_isResidual x hcompl
  rcases hC (x '' Cᶜ) hmem with ⟨_, ⟨α, hαc, rfl⟩, ⟨β, hβC, hEq⟩⟩
  exact hαc (hx hEq ▸ hβC)

section KuratowskiPainleve

variable [TopologicalSpace X]

/-- Kuratowski–Painlevé lower limit
$\mathrm{Li}\,\mathcal{A} = \{x \in X \mid \forall V \in \mathcal{N}_X(x), \exists R \in
\mathfrak{R}(\Lambda),\ V \in \{A_\alpha : \alpha \in R\}^\#\}$ of a family of subsets indexed by
a preorder. -/
def kuratowskiPainleveLi {Λ : Type*} [Preorder Λ] (A : Λ → Set X) :
    Set X :=
  {x : X | ∀ V ∈ 𝓝 x, ∃ R : Set Λ, IsResidual R ∧ V ∈ Set.grill (A '' R)}

/-- Definitional unfolding of `kuratowskiPainleveLi`. -/
lemma kuratowskiPainleveLi_def {Λ : Type*} [Preorder Λ] (A : Λ → Set X) :
    kuratowskiPainleveLi A =
      {x : X | ∀ V ∈ 𝓝 x, ∃ R : Set Λ, IsResidual R ∧ V ∈ Set.grill (A '' R)} :=
  rfl

/-- Membership characterization for `kuratowskiPainleveLi`. -/
@[grind =]
lemma mem_kuratowskiPainleveLi_iff {Λ : Type*} [Preorder Λ]
    {A : Λ → Set X} {x : X} :
    x ∈ kuratowskiPainleveLi A ↔
      ∀ V ∈ 𝓝 x, ∃ R : Set Λ, IsResidual R ∧ V ∈ Set.grill (A '' R) :=
  Iff.rfl

/-- Kuratowski–Painlevé upper limit
$\mathrm{Ls}\,\mathcal{A} = \{x \in X \mid \forall V \in \mathcal{N}_X(x), \exists C \in
\mathfrak{C}(\Lambda),\ V \in \{A_\alpha : \alpha \in C\}^\#\}$ of a family of subsets indexed by
a preorder. -/
def kuratowskiPainleveLs {Λ : Type*} [Preorder Λ] (A : Λ → Set X) :
    Set X :=
  {x : X | ∀ V ∈ 𝓝 x, ∃ C : Set Λ, IsCofinal C ∧ V ∈ Set.grill (A '' C)}

/-- Definitional unfolding of `kuratowskiPainleveLs`. -/
lemma kuratowskiPainleveLs_def {Λ : Type*} [Preorder Λ] (A : Λ → Set X) :
    kuratowskiPainleveLs A =
      {x : X | ∀ V ∈ 𝓝 x, ∃ C : Set Λ, IsCofinal C ∧ V ∈ Set.grill (A '' C)} :=
  rfl

/-- Membership characterization for `kuratowskiPainleveLs`. -/
@[grind =]
lemma mem_kuratowskiPainleveLs_iff {Λ : Type*} [Preorder Λ]
    {A : Λ → Set X} {x : X} :
    x ∈ kuratowskiPainleveLs A ↔
      ∀ V ∈ 𝓝 x, ∃ C : Set Λ, IsCofinal C ∧ V ∈ Set.grill (A '' C) :=
  Iff.rfl

/-- Kuratowski–Painlevé convergence of a family $\mathcal{A}$ of subsets to $C \subseteq X$:
$\mathrm{Li}\,\mathcal{A} = C$ and $\mathrm{Ls}\,\mathcal{A} = C$. -/
def KuratowskiPainleveConverges {Λ : Type*} [Preorder Λ]
    (A : Λ → Set X) (C : Set X) : Prop :=
  kuratowskiPainleveLi A = C ∧ kuratowskiPainleveLs A = C

/-- Unfolding characterization of `KuratowskiPainleveConverges`. -/
@[grind =]
lemma kuratowskiPainleveConverges_iff {Λ : Type*} [Preorder Λ]
    {A : Λ → Set X} {C : Set X} :
    KuratowskiPainleveConverges A C ↔
      kuratowskiPainleveLi A = C ∧ kuratowskiPainleveLs A = C :=
  Iff.rfl

/-- For any directed net of subsets, $\mathrm{Li}\,\mathcal{A} \subseteq
\mathrm{Ls}\,\mathcal{A}$. -/
lemma kuratowskiPainleveLi_subset_kuratowskiPainleveLs {Λ : Type*} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (A : Λ → Set X) :
    kuratowskiPainleveLi A ⊆ kuratowskiPainleveLs A := by
  intro x hx V hV
  rcases hx V hV with ⟨R, ⟨α, hα⟩, hVR⟩
  refine ⟨Set.Ici α, fun β ↦ ?_, fun S hS ↦ hVR S (Set.image_mono hα hS)⟩
  rcases directed_of (· ≤ ·) α β with ⟨γ, hαγ, hβγ⟩
  exact ⟨γ, hαγ, hβγ⟩

/-- Proposition (Part 1): for any net $\mathcal{A}$ of subsets of a topological space $X$,
$\mathrm{Li}\,\mathcal{A} = \mathrm{adh}(\mathrm{rdc}(\mathcal{F}_{\mathcal{A}}^\#))$. -/
theorem kuratowskiPainleveLi_eq {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (A : Λ → Set X) :
    kuratowskiPainleveLi A =
      adherenceFamily (FilterConvergence.topologicalLimit X)
        (Set.reduction (netFilter A).grill) := by
  ext x
  rw [mem_adherenceFamily_iff_meshes_nhds FilterConvergence.isPretopologicalSpace_topologicalLimit,
    FilterConvergence.nhds_def]
  have hnhds : sSup {G : Filter X | x ∈ FilterConvergence.topologicalLimit X G} = 𝓝 x :=
    le_antisymm (sSup_le fun _ hG ↦ hG) (le_sSup (le_rfl : 𝓝 x ≤ 𝓝 x))
  rw [hnhds, mem_kuratowskiPainleveLi_iff]
  refine forall₂_congr fun V _ ↦ ?_
  have hGrill : V ∈ Set.grill (Set.reduction (netFilter A).grill) ↔
      {S : Set X | (V ∩ S).Nonempty} ∈ netFilter A := by
    simp only [Set.mem_grill_iff, Set.mem_reduction_iff]
    refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun h U ⟨H, hH, hU⟩ ↦ ?_⟩
    · have hcompl : {S : Set X | (V ∩ S).Nonempty}ᶜ ∈ (netFilter A).grill :=
        Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot)
      rcases h (⋃₀ {S : Set X | (V ∩ S).Nonempty}ᶜ) ⟨_, hcompl, rfl⟩ with ⟨y, hyV, hyU⟩
      rcases Set.mem_sUnion.mp hyU with ⟨S, hSnot, hyS⟩
      exact hSnot ⟨y, hyV, hyS⟩
    · subst hU
      rcases hH {S : Set X | (V ∩ S).Nonempty} h with ⟨S, hVS, hSH⟩
      rcases hVS with ⟨y, hyV, hyS⟩
      exact ⟨y, hyV, Set.mem_sUnion.mpr ⟨S, hSH, hyS⟩⟩
  rw [hGrill, mem_netFilter_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨R, ⟨α, hα⟩, hVR⟩
    exact ⟨α, fun S hS ↦ hVR S (Set.image_mono hα hS)⟩
  · rcases h with ⟨α, hα⟩
    exact ⟨Set.Ici α, ⟨α, Set.Subset.rfl⟩, fun S hS ↦ hα hS⟩

/-- Proposition (Part 2): for any net $\mathcal{A}$ of subsets of a topological space $X$,
$\mathrm{Ls}\,\mathcal{A} = \mathrm{adh}(\mathrm{rdc}\,\mathcal{F}_{\mathcal{A}})$. -/
theorem kuratowskiPainleveLs_eq {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (A : Λ → Set X) :
    kuratowskiPainleveLs A =
      adherenceFamily (FilterConvergence.topologicalLimit X)
        (Set.reduction (netFilter A).sets) := by
  ext x
  rw [mem_adherenceFamily_iff_meshes_nhds FilterConvergence.isPretopologicalSpace_topologicalLimit,
    FilterConvergence.nhds_def]
  have hnhds : sSup {G : Filter X | x ∈ FilterConvergence.topologicalLimit X G} = 𝓝 x :=
    le_antisymm (sSup_le fun _ hG ↦ hG) (le_sSup (le_rfl : 𝓝 x ≤ 𝓝 x))
  rw [hnhds, mem_kuratowskiPainleveLs_iff]
  refine forall₂_congr fun V _ ↦ ?_
  have hGrill : V ∈ Set.grill (Set.reduction (netFilter A).sets) ↔
      {S : Set X | (V ∩ S).Nonempty} ∈ (netFilter A).grill := by
    simp only [Set.mem_grill_iff, Set.mem_reduction_iff, Filter.mem_grill_iff, Filter.mem_sets]
    refine ⟨fun h F hF ↦ ?_, fun h U ⟨F, hF, hU⟩ ↦ ?_⟩
    · rcases h (⋃₀ F) ⟨F, hF, rfl⟩ with ⟨y, hyV, hyU⟩
      rcases Set.mem_sUnion.mp hyU with ⟨S, hSF, hyS⟩
      exact ⟨S, hSF, y, hyV, hyS⟩
    · subst hU
      rcases h F hF with ⟨S, hSF, y, hyV, hyS⟩
      exact ⟨y, hyV, Set.mem_sUnion.mpr ⟨S, hSF, hyS⟩⟩
  rw [hGrill, mem_grill_netFilter_iff]
  refine ⟨fun ⟨C, hC, hVC⟩ α ↦ ?_,
    fun h ↦ ⟨{β : Λ | (V ∩ A β).Nonempty}, fun α ↦ ?_, fun S ⟨β, hβ, hEq⟩ ↦ hEq ▸ hβ⟩⟩
  · rcases hC α with ⟨β, hβC, hαβ⟩
    exact ⟨β, hαβ, hVC (A β) ⟨β, hβC, rfl⟩⟩
  · rcases h α with ⟨β, hαβ, hβ⟩
    exact ⟨β, hβ, hαβ⟩

private lemma grill_closedReduction_netFilter_eq {Λ : Type*} [Preorder Λ]
    (A : Λ → ClosedSubsets (FilterConvergence.topologicalLimit X)) :
    Set.grill (closedReduction (netFilter A)) =
      Set.grill (Set.reduction (netFilter (fun α ↦ (A α : Set X))).sets) := by
  let coeC : ClosedSubsets (FilterConvergence.topologicalLimit X) → Set X := (↑)
  let A_set : Λ → Set X := fun α ↦ coeC (A α)
  have hmap : netFilter A_set = Filter.map coeC (netFilter A) := by
    simp [netFilter_def, A_set, Filter.map_map, Function.comp_def]
  ext V
  simp only [Set.mem_grill_iff, mem_closedReduction_iff, Set.mem_reduction_iff, Filter.mem_sets]
  refine ⟨fun h U ⟨F, hF, hU⟩ ↦ ?_, fun h U ⟨s, hs, hU⟩ ↦ ?_⟩
  · subst hU
    rw [hmap, Filter.mem_map] at hF
    rcases h (⋃₀ (coeC '' (coeC ⁻¹' F))) ⟨coeC ⁻¹' F, hF, rfl⟩ with ⟨y, hyV, hyU⟩
    exact ⟨y, hyV, Set.sUnion_mono (Set.image_preimage_subset coeC F) hyU⟩
  · subst hU
    have hF : coeC '' s ∈ netFilter A_set := by
      rw [hmap]
      exact Filter.image_mem_map hs
    exact h (⋃₀ (coeC '' s)) ⟨coeC '' s, hF, rfl⟩

private lemma grill_closedReduction_grill_netFilter_eq {Λ : Type*} [Preorder Λ]
    (A : Λ → ClosedSubsets (FilterConvergence.topologicalLimit X)) :
    Set.grill (closedReduction_grill (netFilter A)) =
      Set.grill (Set.reduction (netFilter (fun α ↦ (A α : Set X))).grill) := by
  let coeC : ClosedSubsets (FilterConvergence.topologicalLimit X) → Set X := (↑)
  let A_set : Λ → Set X := fun α ↦ coeC (A α)
  have hmap : netFilter A_set = Filter.map coeC (netFilter A) := by
    simp [netFilter_def, A_set, Filter.map_map, Function.comp_def]
  ext V
  simp only [Set.mem_grill_iff, mem_closedReduction_grill_iff, Set.mem_reduction_iff]
  refine ⟨fun h U ⟨H, hH, hU⟩ ↦ ?_, fun h U ⟨H, hH, hU⟩ ↦ ?_⟩
  · subst hU
    have hpre : coeC ⁻¹' H ∈ (netFilter A).grill := by
      intro s hs
      rw [hmap] at hH
      rcases hH (coeC '' s) (Filter.image_mem_map hs) with ⟨_, ⟨C, hCs, rfl⟩, hCH⟩
      exact ⟨C, hCs, hCH⟩
    rcases h (⋃₀ (coeC '' (coeC ⁻¹' H))) ⟨coeC ⁻¹' H, hpre, rfl⟩ with ⟨y, hyV, hyU⟩
    exact ⟨y, hyV, Set.sUnion_mono (Set.image_preimage_subset coeC H) hyU⟩
  · subst hU
    have himg : coeC '' H ∈ (netFilter A_set).grill := by
      rw [hmap]
      intro F hF
      rcases hH (coeC ⁻¹' F) (Filter.mem_map.mp hF) with ⟨C, hCF, hCH⟩
      exact ⟨coeC C, hCF, ⟨C, hCH, rfl⟩⟩
    exact h (⋃₀ (coeC '' H)) ⟨coeC '' H, himg, rfl⟩

/-- Equivalence of Kuratowski–Painlevé convergence of a net of closed subsets and Kuratowski
convergence of its eventuality filter (`kuratowskiLimit`): for a net $\mathcal{A}$ of closed
subsets of a topological space $X$ and $C \in \mathcal{C}_X$, $\mathcal{A}$ Kuratowski–Painlevé
converges to $C$ iff $C \in \lim_K \mathcal{F}_{\mathcal{A}}$. -/
theorem kuratowskiPainleveConverges_iff_mem_kuratowskiLimit {Λ : Type*} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (A : Λ → ClosedSubsets (FilterConvergence.topologicalLimit X))
    (C : ClosedSubsets (FilterConvergence.topologicalLimit X)) :
    KuratowskiPainleveConverges (fun α ↦ (A α : Set X)) (C : Set X) ↔
      C ∈ kuratowskiLimit (FilterConvergence.topologicalLimit X) (netFilter A) := by
  let A_set : Λ → Set X := fun α ↦ (A α : Set X)
  have hLs : kuratowskiPainleveLs A_set =
      adherenceFamily (FilterConvergence.topologicalLimit X) (closedReduction (netFilter A)) := by
    rw [kuratowskiPainleveLs_eq A_set]
    ext x
    rw [mem_adherenceFamily_iff_meshes_nhds
        FilterConvergence.isPretopologicalSpace_topologicalLimit,
      mem_adherenceFamily_iff_meshes_nhds
        FilterConvergence.isPretopologicalSpace_topologicalLimit]
    exact ⟨fun h V hV ↦ grill_closedReduction_netFilter_eq A ▸ h hV,
      fun h V hV ↦ (grill_closedReduction_netFilter_eq A).symm ▸ h hV⟩
  have hLi : kuratowskiPainleveLi A_set =
      adherenceFamily (FilterConvergence.topologicalLimit X)
        (closedReduction_grill (netFilter A)) := by
    rw [kuratowskiPainleveLi_eq A_set]
    ext x
    rw [mem_adherenceFamily_iff_meshes_nhds
        FilterConvergence.isPretopologicalSpace_topologicalLimit,
      mem_adherenceFamily_iff_meshes_nhds
        FilterConvergence.isPretopologicalSpace_topologicalLimit]
    exact ⟨fun h V hV ↦ grill_closedReduction_grill_netFilter_eq A ▸ h hV,
      fun h V hV ↦ (grill_closedReduction_grill_netFilter_eq A).symm ▸ h hV⟩
  rw [kuratowskiPainleveConverges_iff, mem_kuratowskiLimit_iff,
    mem_upperKuratowskiLimit_iff, mem_lowerKuratowskiLimit_iff, ← hLs, ← hLi]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.subset, h1.superset⟩, fun ⟨hu, hl⟩ ↦ ?_⟩
  have hsub : kuratowskiPainleveLi A_set ⊆ kuratowskiPainleveLs A_set :=
    kuratowskiPainleveLi_subset_kuratowskiPainleveLs A_set
  exact ⟨Set.Subset.antisymm (hsub.trans hu) hl, Set.Subset.antisymm hu (hl.trans hsub)⟩

end KuratowskiPainleve

end NetsSection

end ReductionAndKuratowski

end

end Papers.arxiv_2602_12149
