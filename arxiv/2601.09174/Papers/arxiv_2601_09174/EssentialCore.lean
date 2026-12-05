module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09174.IncidenceMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Essential Core, Peeling Procedure, and `-maxRank` Multiplicity

Formalizes the hypergraph essential core, peeling procedure, `-maxRank` multiplicity formula, and
collar multiplicity lower bounds from Section 4 of Kauê Cardoso, "Line Multigraphs of General
Hypergraphs" (`arXiv:2601.09174v2`, `Line_Arxiv.tex` lines 482–518) in
`namespace Papers.arxiv_2601_09174` under standard Lean axioms. The `2`-uniform simple-graph
specialization and Remark  (`Line_Arxiv.tex` lines 520–522) live in
`Papers.arxiv_2601_09174.EssentialCoreGraphs`.

## Main declarations

* `IsDoublyCovering`, `essentialCoreEdges`, `essentialCore`, `essentialCore_eq_bot_iff`,
  `essentialCore_isSubhypergraph_uniformCore`, `essentialCore_isSubhypergraph`,
  `essentialCore_isUniform`, `two_le_degree_essentialCore`: doubly covering families and the
  essential core `H*`.
* `IsPeelableEdge`, `PeelStep`, `PeelReachable`, `IsPeelTerminal`,
  `peelReachable_isPeelTerminal_eq_essentialCoreEdges`, `peelReachable_essentialCoreEdges`,
  `mulVec_eq_zero_outside_of_peelReachable`: order-independent peeling procedure and kernel support
  propagation.
* `extendByZeroCore`, `extendByZeroLine`, `restrictCore`, `coreNullspaceEquivEigenspace`,
  `coreNullspaceEquivKerSub`, `isHermitian_rootMultiplicity_eq_finrank_eigenspace`,
  `finrank_eigenspace_neg_maxRank_eq`, `rootMultiplicity_neg_maxRank_eq`,
  `neg_maxRank_isRoot_charpoly_iff_not_linearIndependent_cols`: linear isomorphism between
  `ker (B*)` and the `-maxRank`-eigenspace of `lineMultigraph H`, exact multiplicity formula, and
  column-dependence test.
* `collarSignedVec`, `collar_edgeSet_subset_essentialCoreEdges`,
  `collar_family_le_rootMultiplicity_neg_maxRank`,
  `collar_family_le_rootMultiplicity_neg_maxRank_of_isCollar`,
  `neg_maxRank_isRoot_charpoly_of_collar_family`: collar signed indicator vectors and linear
  independence multiplicity lower bounds.

## Source correspondence

Source file: `Line_Arxiv.tex` (Section 4, lines 482–518):
*  (lines 482–484): `IsDoublyCovering`, `essentialCoreEdges`,
  `essentialCore`.
*  (lines 486–491): `IsPeelableEdge`, `PeelStep`, `PeelReachable`,
  `IsPeelTerminal`, `peelReachable_isPeelTerminal_eq_essentialCoreEdges`,
  `peelReachable_essentialCoreEdges`.
*  (lines 493–508): `extendByZeroCore`, `extendByZeroLine`,
  `coreNullspaceEquivEigenspace`, `rootMultiplicity_neg_maxRank_eq`,
  `neg_maxRank_isRoot_charpoly_iff_not_linearIndependent_cols`.
*  (lines 510–518): `collarSignedVec`,
  `collar_family_le_rootMultiplicity_neg_maxRank`, `neg_maxRank_isRoot_charpoly_of_collar_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Matrix Polynomial

/-! ### 1. Doubly Covering Families and the Essential Core -/

section EssentialCore

variable {V : Type*}

/-- A hyperedge family `F` is *doubly covering* if every vertex of every `e ∈ F` belongs to
another `f ∈ F` with `f ≠ e`. -/
def IsDoublyCovering (F : Set (Set V)) : Prop :=
  ∀ e ∈ F, ∀ v ∈ e, ∃ f ∈ F, f ≠ e ∧ v ∈ f

/-- Characterization of `IsDoublyCovering`. -/
@[simp, grind =] theorem isDoublyCovering_iff (F : Set (Set V)) :
    IsDoublyCovering F ↔ ∀ e ∈ F, ∀ v ∈ e, ∃ f ∈ F, f ≠ e ∧ v ∈ f := Iff.rfl

/-- The empty family is doubly covering. -/
theorem isDoublyCovering_empty : IsDoublyCovering (∅ : Set (Set V)) :=
  fun _ he ↦ False.elim he

/-- Any union of doubly covering families is doubly covering. -/
theorem isDoublyCovering_sUnion {𝒮 : Set (Set (Set V))}
    (h𝒮 : ∀ F ∈ 𝒮, IsDoublyCovering F) : IsDoublyCovering (⋃₀ 𝒮) := by
  rintro e ⟨F, hF, he⟩ v hv; obtain ⟨f, hfF, hfe, hvf⟩ := h𝒮 F hF e he v hv
  exact ⟨f, Set.mem_sUnion_of_mem hfF hF, hfe, hvf⟩

/-- The binary union of two doubly covering families is doubly covering. -/
theorem isDoublyCovering_union {F₁ F₂ : Set (Set V)}
    (h₁ : IsDoublyCovering F₁) (h₂ : IsDoublyCovering F₂) : IsDoublyCovering (F₁ ∪ F₂) := by
  rw [← Set.sUnion_pair]
  exact isDoublyCovering_sUnion fun F hF ↦ by rcases hF with rfl | rfl <;> assumption

/-- A finite family `F` is doubly covering iff every `v ∈ ⋃₀ F` lies in at least `2` members. -/
theorem isDoublyCovering_iff_forall_two_le_ncard {F : Set (Set V)} (hF : F.Finite) :
    IsDoublyCovering F ↔ ∀ v ∈ ⋃₀ F, 2 ≤ {e ∈ F | v ∈ e}.ncard := by
  constructor
  · rintro hdc v ⟨e, he, hv⟩; obtain ⟨f, hf, hfe, hvf⟩ := hdc e he v hv
    have hsub : {e, f} ⊆ {g ∈ F | v ∈ g} := fun g hg ↦ hg.elim (· ▸ ⟨he, hv⟩) (· ▸ ⟨hf, hvf⟩)
    simpa only [Set.ncard_pair hfe.symm] using Set.ncard_le_ncard hsub (hF.subset fun _ h ↦ h.1)
  · intro hdeg e he v hv; have h2 := hdeg v (Set.mem_sUnion_of_mem hv he); by_contra! hnot
    have h1 := Set.ncard_le_ncard (fun g ⟨hgF, hgv⟩ ↦ by
      by_contra hne; exact hnot g hgF hne hgv : {g ∈ F | v ∈ g} ⊆ {e}) (Set.finite_singleton e)
    rw [Set.ncard_singleton] at h1; omega

/-- For finite `F ⊆ E(H)`, `F` is doubly covering iff every `v ∈ V(H.edgeInduce F)` has degree
at least `2`. -/
theorem isDoublyCovering_iff_forall_two_le_degree {H : Hypergraph V} {F : Set (Set V)}
    (hF : F.Finite) (hsub : F ⊆ E(H)) :
    IsDoublyCovering F ↔ ∀ v ∈ V(H.edgeInduce F), 2 ≤ (H.edgeInduce F).degree v := by
  rw [isDoublyCovering_iff_forall_two_le_ncard hF, (H.edgeInduce_eq_of_subset hsub).1]
  refine forall₂_congr fun v _ ↦ ?_
  have hinc : (H.edgeInduce F).incEdges v = {e ∈ F | v ∈ e} := by
    ext e; simp only [Hypergraph.mem_incEdges_iff, Hypergraph.edgeInduce_edgeSet,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨heF, _⟩, hv⟩ ↦ ⟨heF, hv⟩, fun ⟨heF, hv⟩ ↦ ⟨⟨heF, hsub heF⟩, hv⟩⟩
  rw [Hypergraph.degree_def, hinc]

/-- Union of all doubly covering subfamilies of `E(uniformCore H)`. -/
noncomputable def essentialCoreEdges (H : Hypergraph V) : Set (Set V) :=
  ⋃₀ {F : Set (Set V) | F ⊆ E(uniformCore H) ∧ IsDoublyCovering F}

/-- Definitional unfolding of `essentialCoreEdges`. -/
lemma essentialCoreEdges_def (H : Hypergraph V) :
    essentialCoreEdges H = ⋃₀ {F : Set (Set V) | F ⊆ E(uniformCore H) ∧ IsDoublyCovering F} :=
  (rfl)

/-- Every hyperedge of `essentialCoreEdges H` belongs to `E(uniformCore H)`. -/
theorem essentialCoreEdges_subset_uniformCore (H : Hypergraph V) :
    essentialCoreEdges H ⊆ E(uniformCore H) := fun _ ⟨_, ⟨hsub, _⟩, he⟩ ↦ hsub he

/-- Every hyperedge of `essentialCoreEdges H` belongs to `E(H)`. -/
theorem essentialCoreEdges_subset_edgeSet (H : Hypergraph V) :
    essentialCoreEdges H ⊆ E(H) :=
  (essentialCoreEdges_subset_uniformCore H).trans (uniformCore_isSubhypergraph H).2

/-- `essentialCoreEdges H` is doubly covering. -/
theorem isDoublyCovering_essentialCoreEdges (H : Hypergraph V) :
    IsDoublyCovering (essentialCoreEdges H) := isDoublyCovering_sUnion fun _ h ↦ h.2

/-- Every doubly covering subfamily of `E(uniformCore H)` lies in `essentialCoreEdges H`. -/
theorem subset_essentialCoreEdges {H : Hypergraph V} {F : Set (Set V)}
    (hsub : F ⊆ E(uniformCore H)) (hdc : IsDoublyCovering F) : F ⊆ essentialCoreEdges H :=
  Set.subset_sUnion_of_mem ⟨hsub, hdc⟩

/-- The *essential core* `H*` of `H`. -/
noncomputable def essentialCore (H : Hypergraph V) : Hypergraph V :=
  H.edgeInduce (essentialCoreEdges H)

/-- Definitional unfolding of `essentialCore`. -/
lemma essentialCore_def (H : Hypergraph V) :
    essentialCore H = H.edgeInduce (essentialCoreEdges H) := (rfl)

/-- The vertex set of `essentialCore H` is `⋃₀ essentialCoreEdges H`. -/
@[simp] theorem essentialCore_vertexSet (H : Hypergraph V) :
    V(essentialCore H) = ⋃₀ essentialCoreEdges H :=
  (H.edgeInduce_eq_of_subset (essentialCoreEdges_subset_edgeSet H)).1

/-- The hyperedge set of `essentialCore H` is `essentialCoreEdges H`. -/
@[simp] theorem essentialCore_edgeSet (H : Hypergraph V) :
    E(essentialCore H) = essentialCoreEdges H :=
  (H.edgeInduce_eq_of_subset (essentialCoreEdges_subset_edgeSet H)).2

/-- `essentialCore H = ⊥` iff `essentialCoreEdges H = ∅`. -/
theorem essentialCore_eq_bot_iff (H : Hypergraph V) :
    essentialCore H = ⊥ ↔ essentialCoreEdges H = ∅ :=
  ⟨fun h ↦ by simpa using congrArg Hypergraph.edgeSet h, fun h ↦ by ext x <;> simp [h]⟩

/-- The essential core of `⊥` is `⊥`. -/
@[simp] theorem bot_essentialCore : essentialCore (⊥ : Hypergraph V) = ⊥ := by
  rw [essentialCore_def, Hypergraph.bot_edgeInduce]

/-- `essentialCore H` is a subhypergraph of `uniformCore H`. -/
theorem essentialCore_isSubhypergraph_uniformCore (H : Hypergraph V) :
    (essentialCore H).IsSubhypergraph (uniformCore H) :=
  ⟨by rw [essentialCore_vertexSet, uniformCore_vertexSet, ← uniformCore_edgeSet]
      exact Set.sUnion_mono (essentialCoreEdges_subset_uniformCore H),
    by rw [essentialCore_edgeSet]; exact essentialCoreEdges_subset_uniformCore H⟩

/-- `essentialCore H` is a subhypergraph of `H`. -/
theorem essentialCore_isSubhypergraph (H : Hypergraph V) :
    (essentialCore H).IsSubhypergraph H := H.isSubhypergraph_edgeInduce (essentialCoreEdges H)

/-- On a finite-vertex hypergraph `H`, `essentialCore H` is `H.maxRank`-uniform. -/
theorem essentialCore_isUniform {H : Hypergraph V} (hV : V(H).Finite) :
    (essentialCore H).IsUniform H.maxRank :=
  fun _ he ↦ uniformCore_isUniform hV _ ((essentialCore_isSubhypergraph_uniformCore H).2 he)

/-- Every vertex in `V(essentialCore H)` has degree at least `2` when `E(essentialCore H).Finite`.
-/
theorem two_le_degree_essentialCore {H : Hypergraph V} (hE : E(essentialCore H).Finite)
    {v : V} (hv : v ∈ V(essentialCore H)) : 2 ≤ (essentialCore H).degree v := by
  rw [essentialCore_edgeSet] at hE; rw [essentialCore_def]
  exact (isDoublyCovering_iff_forall_two_le_degree hE (essentialCoreEdges_subset_edgeSet H)).mp
    (isDoublyCovering_essentialCoreEdges H) v (by simpa [essentialCore_def] using hv)

/-- Finite-vertex version of `two_le_degree_essentialCore`. -/
theorem two_le_degree_essentialCore_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} (hv : v ∈ V(essentialCore H)) : 2 ≤ (essentialCore H).degree v :=
  two_le_degree_essentialCore
    ((H.finite_edgeSet_of_finite_vertexSet hV).subset (essentialCore_isSubhypergraph H).2) hv

end EssentialCore

/-! ### 2. The Peeling Procedure -/

section Peeling

variable {V : Type*}

/-- A hyperedge `e ∈ F` is *peelable* in `F` if some `v ∈ e` lies in no other member of `F`. -/
def IsPeelableEdge (F : Set (Set V)) (e : Set V) : Prop :=
  e ∈ F ∧ ∃ v ∈ e, ∀ f ∈ F, f ≠ e → v ∉ f

/-- Characterization of `IsPeelableEdge`. -/
@[simp, grind =] theorem isPeelableEdge_iff (F : Set (Set V)) (e : Set V) :
    IsPeelableEdge F e ↔ e ∈ F ∧ ∃ v ∈ e, ∀ f ∈ F, f ≠ e → v ∉ f := Iff.rfl

/-- Single deletion step in the peeling procedure. -/
def PeelStep (F₁ F₂ : Set (Set V)) : Prop := ∃ e, IsPeelableEdge F₁ e ∧ F₂ = F₁ \ {e}

/-- Characterization of `PeelStep`. -/
@[simp, grind =] theorem peelStep_iff (F₁ F₂ : Set (Set V)) :
    PeelStep F₁ F₂ ↔ ∃ e, IsPeelableEdge F₁ e ∧ F₂ = F₁ \ {e} := Iff.rfl

/-- Every single peeling step produces a subset. -/
theorem PeelStep.subset {F₁ F₂ : Set (Set V)} (h : PeelStep F₁ F₂) : F₂ ⊆ F₁ := by
  obtain ⟨_, -, rfl⟩ := h; exact Set.sdiff_subset

/-- Reflexive-transitive closure of `PeelStep`. -/
def PeelReachable : Set (Set V) → Set (Set V) → Prop := Relation.ReflTransGen PeelStep

/-- Definitional unfolding of `PeelReachable`. -/
lemma peelReachable_def :
    (PeelReachable : Set (Set V) → Set (Set V) → Prop) = Relation.ReflTransGen PeelStep := (rfl)

/-- Reflexivity of `PeelReachable`. -/
theorem PeelReachable.refl (F : Set (Set V)) : PeelReachable F F := Relation.ReflTransGen.refl

/-- A single `PeelStep` implies `PeelReachable`. -/
theorem PeelReachable.step {F₁ F₂ : Set (Set V)} (h : PeelStep F₁ F₂) : PeelReachable F₁ F₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of `PeelReachable`. -/
theorem PeelReachable.trans {F₁ F₂ F₃ : Set (Set V)}
    (h₁ : PeelReachable F₁ F₂) (h₂ : PeelReachable F₂ F₃) : PeelReachable F₁ F₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Reachability by peeling preserves inclusion downwards. -/
theorem PeelReachable.subset {F₁ F₂ : Set (Set V)} (h : PeelReachable F₁ F₂) : F₂ ⊆ F₁ := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact hstep.subset.trans ih

/-- No member of any doubly covering subfamily `G ⊆ F₁` is deleted during peeling. -/
theorem PeelReachable.superset_of_isDoublyCovering {G F₁ F₂ : Set (Set V)}
    (hGF : G ⊆ F₁) (hG : IsDoublyCovering G) (hreach : PeelReachable F₁ F₂) : G ⊆ F₂ := by
  induction hreach with
  | refl => exact hGF
  | tail _ hstep ih =>
    obtain ⟨e, ⟨-, v, hv, huniq⟩, rfl⟩ := hstep
    intro f hf; refine ⟨ih hf, fun hfe ↦ ?_⟩; subst hfe
    obtain ⟨g, hgG, hge, hvg⟩ := hG f hf v hv; exact huniq g (ih hgG) hge hvg

/-- A family `F` is *peel-terminal* if no hyperedge in `F` is peelable. -/
def IsPeelTerminal (F : Set (Set V)) : Prop := ¬ ∃ e, IsPeelableEdge F e

/-- Definitional unfolding of `IsPeelTerminal`. -/
lemma isPeelTerminal_def (F : Set (Set V)) :
    IsPeelTerminal F ↔ ¬ ∃ e, IsPeelableEdge F e := Iff.rfl

/-- A family `F` is peel-terminal iff it is doubly covering. -/
theorem isPeelTerminal_iff_isDoublyCovering (F : Set (Set V)) :
    IsPeelTerminal F ↔ IsDoublyCovering F := by
  simp only [isPeelTerminal_def, isPeelableEdge_iff, isDoublyCovering_iff]; push Not; rfl

/-- Any peel-terminal family reachable from `E(uniformCore H)` equals `essentialCoreEdges H`. -/
theorem peelReachable_isPeelTerminal_eq_essentialCoreEdges {H : Hypergraph V} {F : Set (Set V)}
    (hreach : PeelReachable E(uniformCore H) F) (hterm : IsPeelTerminal F) :
    F = essentialCoreEdges H :=
  Set.Subset.antisymm
    (subset_essentialCoreEdges hreach.subset ((isPeelTerminal_iff_isDoublyCovering F).mp hterm))
    (hreach.superset_of_isDoublyCovering (essentialCoreEdges_subset_uniformCore H)
      (isDoublyCovering_essentialCoreEdges H))

/-- Every finite family `F` can be peeled to a peel-terminal family. -/
theorem exists_peelReachable_isPeelTerminal_of_finite {F : Set (Set V)} (hF : F.Finite) :
    ∃ F', PeelReachable F F' ∧ IsPeelTerminal F' := by
  suffices h : ∀ n : ℕ, ∀ G : Set (Set V), G.Finite → G.ncard = n →
      ∃ G', PeelReachable G G' ∧ IsPeelTerminal G' from h F.ncard F hF rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG hcard
    by_cases hterm : IsPeelTerminal G
    · exact ⟨G, PeelReachable.refl G, hterm⟩
    · rw [isPeelTerminal_def] at hterm; push Not at hterm; obtain ⟨e, he⟩ := hterm
      have hlt : (G \ {e}).ncard < n := by
        have := Set.ncard_sdiff_singleton_lt_of_mem he.1 hG; omega
      obtain ⟨G'', hreach, hterm''⟩ := ih (G \ {e}).ncard hlt (G \ {e}) hG.sdiff rfl
      exact ⟨G'', (PeelReachable.step ⟨e, he, rfl⟩).trans hreach, hterm''⟩

/-- When `V(H)` is finite, `E(uniformCore H)` can be peeled to a peel-terminal family. -/
theorem exists_peelReachable_isPeelTerminal {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ F, PeelReachable E(uniformCore H) F ∧ IsPeelTerminal F :=
  exists_peelReachable_isPeelTerminal_of_finite
    ((H.finite_edgeSet_of_finite_vertexSet hV).subset (uniformCore_isSubhypergraph H).2)

/-- When `V(H)` is finite, `essentialCoreEdges H` is peel-reachable from `E(uniformCore H)`. -/
theorem peelReachable_essentialCoreEdges {H : Hypergraph V} (hV : V(H).Finite) :
    PeelReachable E(uniformCore H) (essentialCoreEdges H) := by
  obtain ⟨F, hreach, hterm⟩ := exists_peelReachable_isPeelTerminal hV
  rwa [← peelReachable_isPeelTerminal_eq_essentialCoreEdges hreach hterm]

/-- If `B(H) *ᵥ x = 0`, `x` vanishes outside `F₁`, and `PeelReachable F₁ F₂`, then `x` vanishes
outside `F₂`. -/
theorem mulVec_eq_zero_outside_of_peelReachable {H : Hypergraph V} [Fintype E(H)]
    {F₁ F₂ : Set (Set V)} {x : E(H) → ℝ} (hBx : hypergraphIncidenceMatrix H ℝ *ᵥ x = 0)
    (hx : ∀ e : E(H), (e : Set V) ∉ F₁ → x e = 0) (hreach : PeelReachable F₁ F₂) :
    ∀ e : E(H), (e : Set V) ∉ F₂ → x e = 0 := by
  induction hreach with
  | refl => exact hx
  | @tail b _ _ hstep ih =>
    obtain ⟨e₀, ⟨-, v, hve₀, huniq⟩, rfl⟩ := hstep; intro e heF₂
    by_cases heb : (e : Set V) ∈ b
    · have hee₀ : (e : Set V) = e₀ := by by_contra hne; exact heF₂ ⟨heb, hne⟩
      have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet e.2 (hee₀ ▸ hve₀)
      have hrow := congrFun hBx ⟨v, hvV⟩; simp only [Matrix.mulVec, dotProduct,
        Pi.zero_apply] at hrow
      have hsum : ∑ f : E(H), hypergraphIncidenceMatrix H ℝ ⟨v, hvV⟩ f * x f =
          hypergraphIncidenceMatrix H ℝ ⟨v, hvV⟩ e * x e := by
        refine Finset.sum_eq_single e (fun f _ hfe ↦ ?_) (fun h ↦ absurd (Finset.mem_univ e) h)
        by_cases hvf : v ∈ (f : Set V)
        · rw [ih f fun hfb ↦ huniq f.1 hfb (fun heq ↦ hfe (Subtype.ext (heq.trans hee₀.symm))) hvf,
            mul_zero]
        · rw [hypergraphIncidenceMatrix_apply_of_notMem H ℝ hvf, zero_mul]
      rw [hsum, hypergraphIncidenceMatrix_apply_of_mem H ℝ (hee₀ ▸ hve₀), one_mul] at hrow
      exact hrow
    · exact ih e heb

end Peeling

/-! ### 3. Nullspace of `B*`, Eigenspace of `-maxRank`, and Multiplicity Formula -/

section Multiplicity

variable {V : Type*}

/-- Extension by zeros of `E(essentialCore H) → ℝ` to `E(H) → ℝ`. -/
noncomputable def extendByZeroCore (H : Hypergraph V) :
    (E(essentialCore H) → ℝ) →ₗ[ℝ] (E(H) → ℝ) where
  toFun y e := @dite ℝ ((e : Set V) ∈ E(essentialCore H)) (Classical.propDecidable _)
    (fun he ↦ y ⟨e.1, he⟩) (fun _ ↦ 0)
  map_add' y₁ y₂ := by
    ext e; by_cases he : (e : Set V) ∈ E(essentialCore H) <;>
      simp only [Pi.add_apply, he, ↓reduceDIte, add_zero]
  map_smul' c y := by
    ext e; by_cases he : (e : Set V) ∈ E(essentialCore H) <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, he, ↓reduceDIte, mul_zero]

/-- Definitional unfolding of `extendByZeroCore`. -/
lemma extendByZeroCore_def (H : Hypergraph V) (y : E(essentialCore H) → ℝ) (e : E(H)) :
    extendByZeroCore H y e = @dite ℝ ((e : Set V) ∈ E(essentialCore H))
      (Classical.propDecidable _) (fun he ↦ y ⟨e.1, he⟩) (fun _ ↦ 0) := by rfl

/-- Evaluation of `extendByZeroCore H y` on a hyperedge in `E(essentialCore H)`. -/
theorem extendByZeroCore_apply_of_mem (H : Hypergraph V) (y : E(essentialCore H) → ℝ)
    {e : E(H)} (he : (e : Set V) ∈ E(essentialCore H)) :
    extendByZeroCore H y e = y ⟨e.1, he⟩ := by rw [extendByZeroCore_def]; split_ifs; rfl

/-- Evaluation of `extendByZeroCore H y` outside `E(essentialCore H)`. -/
theorem extendByZeroCore_apply_of_notMem (H : Hypergraph V) (y : E(essentialCore H) → ℝ)
    {e : E(H)} (he : (e : Set V) ∉ E(essentialCore H)) :
    extendByZeroCore H y e = 0 := by rw [extendByZeroCore_def]; split_ifs; rfl

/-- `extendByZeroCore H` is injective. -/
theorem extendByZeroCore_injective (H : Hypergraph V) :
    Function.Injective (extendByZeroCore H) := by
  intro y₁ y₂ heq; ext e
  have h := congrFun heq ⟨e.1, (essentialCore_isSubhypergraph H).2 e.2⟩
  rwa [extendByZeroCore_apply_of_mem H y₁ e.2, extendByZeroCore_apply_of_mem H y₂ e.2] at h

/-- Extension by zeros of `E(essentialCore H) → ℝ` to `Graph.vertexSet (lineMultigraph H) → ℝ`. -/
noncomputable def extendByZeroLine (H : Hypergraph V) :
    (E(essentialCore H) → ℝ) →ₗ[ℝ] (Graph.vertexSet (lineMultigraph H) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (lineMultigraphVertexEquiv H)).toLinearMap.comp
    (extendByZeroCore H)

/-- Evaluation of `extendByZeroLine H y`. -/
@[simp] theorem extendByZeroLine_apply (H : Hypergraph V) (y : E(essentialCore H) → ℝ)
    (u : Graph.vertexSet (lineMultigraph H)) :
    extendByZeroLine H y u = extendByZeroCore H y (lineMultigraphVertexEquiv H u) := by rfl

/-- `extendByZeroLine H` is injective. -/
theorem extendByZeroLine_injective (H : Hypergraph V) : Function.Injective (extendByZeroLine H) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (lineMultigraphVertexEquiv H)).injective.comp
    (extendByZeroCore_injective H)

/-- Restriction of `E(H) → ℝ` to `E(essentialCore H) → ℝ`. -/
def restrictCore (H : Hypergraph V) : (E(H) → ℝ) →ₗ[ℝ] (E(essentialCore H) → ℝ) where
  toFun x e := x ⟨e.1, (essentialCore_isSubhypergraph H).2 e.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `restrictCore`. -/
@[simp] theorem restrictCore_apply (H : Hypergraph V) (x : E(H) → ℝ) (e : E(essentialCore H)) :
    restrictCore H x e = x ⟨e.1, (essentialCore_isSubhypergraph H).2 e.2⟩ := by rfl

/-- Restricting an extended-by-zeros vector recovers the original vector. -/
@[simp] theorem restrictCore_extendByZeroCore (H : Hypergraph V) (y : E(essentialCore H) → ℝ) :
    restrictCore H (extendByZeroCore H y) = y := by
  ext e; rw [restrictCore_apply, extendByZeroCore_apply_of_mem H y e.2]

/-- Extending a restricted vector supported on `E(essentialCore H)` recovers `x`. -/
theorem extendByZeroCore_restrictCore_of_outside {H : Hypergraph V} {x : E(H) → ℝ}
    (hx : ∀ e : E(H), (e : Set V) ∉ E(essentialCore H) → x e = 0) :
    extendByZeroCore H (restrictCore H x) = x := by
  ext e; by_cases he : (e : Set V) ∈ E(essentialCore H)
  · rw [extendByZeroCore_apply_of_mem H _ he, restrictCore_apply]
  · rw [extendByZeroCore_apply_of_notMem H _ he, (hx e he).symm]

private lemma incidenceMatrix_mulVec_extendByZeroCore_of_mem (H : Hypergraph V)
    [Fintype E(H)] [Fintype E(essentialCore H)] (y : E(essentialCore H) → ℝ)
    {v : V(H)} (hv : (v : V) ∈ V(essentialCore H)) :
    (hypergraphIncidenceMatrix H ℝ *ᵥ extendByZeroCore H y) v =
      (hypergraphIncidenceMatrix (essentialCore H) ℝ *ᵥ y) ⟨v.1, hv⟩ := by
  classical
  let s : Finset E(H) := Finset.univ.filter fun e ↦ (e : Set V) ∈ E(essentialCore H)
  have hsub : ∑ e : E(H), hypergraphIncidenceMatrix H ℝ v e * extendByZeroCore H y e =
      ∑ e ∈ s, hypergraphIncidenceMatrix H ℝ v e * extendByZeroCore H y e := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun e _ hns ↦ ?_).symm
    rw [extendByZeroCore_apply_of_notMem H y (by simpa [s] using hns), mul_zero]
  simp only [Matrix.mulVec, dotProduct] at hsub ⊢; rw [hsub]
  refine (Finset.sum_bij (fun (e : E(essentialCore H)) _ ↦
      ⟨e.1, (essentialCore_isSubhypergraph H).2 e.2⟩)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩) fun e _ ↦ ?_).symm
  rw [extendByZeroCore_apply_of_mem H y (e := ⟨e.1, (essentialCore_isSubhypergraph H).2 e.2⟩) e.2]
  simp only [hypergraphIncidenceMatrix_apply]

private lemma incidenceMatrix_mulVec_extendByZeroCore_of_notMem (H : Hypergraph V)
    [Fintype E(H)] (y : E(essentialCore H) → ℝ) {v : V(H)} (hv : (v : V) ∉ V(essentialCore H)) :
    (hypergraphIncidenceMatrix H ℝ *ᵥ extendByZeroCore H y) v = 0 := by
  simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases he : (e : Set V) ∈ E(essentialCore H)
  · rw [hypergraphIncidenceMatrix_apply_of_notMem H ℝ
      (fun hve ↦ hv ((essentialCore H).mem_vertexSet_of_mem_edgeSet he hve)), zero_mul]
  · rw [extendByZeroCore_apply_of_notMem H y he, mul_zero]

private lemma reindex_mulVec_lineMultigraph_comp (H : Hypergraph V)
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))] (x : E(H) → ℝ) :
    let ev := lineMultigraphVertexEquiv H
    graphAdjMatrix (lineMultigraph H) ℝ *ᵥ (x ∘ ev) =
      ((graphAdjMatrix (lineMultigraph H) ℝ).reindex ev ev *ᵥ x) ∘ ev := by
  intro ev; ext u
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply, Equiv.symm_apply_apply]
  exact Fintype.sum_equiv ev _ _ fun w ↦ by rw [Equiv.symm_apply_apply]

private lemma eigenspace_neg_maxRank_supports_core (H : Hypergraph V) [Finite V(H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    (z : Graph.vertexSet (lineMultigraph H) → ℝ)
    (hz : z ∈ Module.End.eigenspace (graphAdjMatrix (lineMultigraph H) ℝ).mulVecLin
      (-(H.maxRank : ℝ))) :
    let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
    let x : E(H) → ℝ := fun e ↦ z ((lineMultigraphVertexEquiv H).symm e)
    hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
      ∀ e : E(H), (e : Set V) ∉ E(essentialCore H) → x e = 0 := by
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  let x : E(H) → ℝ := fun e ↦ z ((lineMultigraphVertexEquiv H).symm e)
  have hzx : z = x ∘ lineMultigraphVertexEquiv H := by ext u; simp [x]
  have hz_eig := Module.End.mem_eigenspace_iff.mp hz
  rw [Matrix.mulVecLin_apply, hzx, reindex_mulVec_lineMultigraph_comp] at hz_eig
  have hAx : (graphAdjMatrix (lineMultigraph H) ℝ).reindex
      (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) *ᵥ x = -(H.maxRank : ℝ) • x := by
    ext e; simpa using congrFun hz_eig ((lineMultigraphVertexEquiv H).symm e)
  obtain ⟨hBx, hvan⟩ := (neg_maxRank_mulVec_lineMultigraph_iff H x).mp hAx
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  refine ⟨hBx, ?_⟩; rw [essentialCore_edgeSet]
  refine mulVec_eq_zero_outside_of_peelReachable hBx (fun e he_unif ↦ hvan e ?_)
    (peelReachable_essentialCoreEdges (Set.toFinite V(H)))
  have hle := H.le_maxRank_of_mem hE_fin e.2
  have hne : (e : Set V).ncard ≠ H.maxRank :=
    fun heq ↦ he_unif ((mem_uniformCore_edgeSet_iff H).mpr ⟨e.2, heq⟩)
  omega

/-- Linear isomorphism from `ker (B(essentialCore H))` onto the `-(H.maxRank : ℝ)`-eigenspace
of `A(lineMultigraph H)`, given by extension by zeros. -/
noncomputable def coreNullspaceEquivEigenspace (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))] :
    LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin ≃ₗ[ℝ]
      Module.End.eigenspace (graphAdjMatrix (lineMultigraph H) ℝ).mulVecLin
        (-(H.maxRank : ℝ)) where
  toFun y := ⟨extendByZeroLine H y.1, by
    let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    change graphAdjMatrix (lineMultigraph H) ℝ *ᵥ (extendByZeroCore H y.1 ∘
        lineMultigraphVertexEquiv H) =
      -(H.maxRank : ℝ) • (extendByZeroCore H y.1 ∘ lineMultigraphVertexEquiv H)
    rw [reindex_mulVec_lineMultigraph_comp]
    have hBx : hypergraphIncidenceMatrix H ℝ *ᵥ extendByZeroCore H y.1 = 0 := by
      ext v; by_cases hv : (v : V) ∈ V(essentialCore H)
      · rw [incidenceMatrix_mulVec_extendByZeroCore_of_mem H y.1 hv]
        exact congrFun (LinearMap.mem_ker.mp y.2) ⟨v.1, hv⟩
      · exact incidenceMatrix_mulVec_extendByZeroCore_of_notMem H y.1 hv
    have hAx := (neg_maxRank_mulVec_lineMultigraph_iff H (extendByZeroCore H y.1)).mpr
      ⟨hBx, fun e hlt ↦ extendByZeroCore_apply_of_notMem H y.1 fun he ↦ by
        have hcard := ((essentialCore_isSubhypergraph_uniformCore H).2 he)
        rw [mem_uniformCore_edgeSet_iff] at hcard; omega⟩
    ext u; exact congrFun hAx (lineMultigraphVertexEquiv H u)⟩
  invFun z := ⟨restrictCore H (fun e ↦ z.1 ((lineMultigraphVertexEquiv H).symm e)), by
    let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
    obtain ⟨hBx, hcore_out⟩ := eigenspace_neg_maxRank_supports_core H z.1 z.2
    have hx_eq := extendByZeroCore_restrictCore_of_outside hcore_out
    rw [LinearMap.mem_ker]; ext v
    have hrow := congrFun hBx ⟨v.1, (essentialCore_isSubhypergraph H).1 v.2⟩
    rwa [← hx_eq, incidenceMatrix_mulVec_extendByZeroCore_of_mem H _ v.2] at hrow⟩
  map_add' y₁ y₂ := Subtype.ext (map_add (extendByZeroLine H) y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (map_smul (extendByZeroLine H) c y.1)
  left_inv y := Subtype.ext (by
    ext e; change (restrictCore H fun e ↦ extendByZeroLine H y.1
      ((lineMultigraphVertexEquiv H).symm e)) e = y.1 e
    rw [restrictCore_apply, extendByZeroLine_apply, Equiv.apply_symm_apply,
      extendByZeroCore_apply_of_mem H _ e.2])
  right_inv z := Subtype.ext (by
    let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
    obtain ⟨-, hcore_out⟩ := eigenspace_neg_maxRank_supports_core H z.1 z.2
    ext u; change extendByZeroCore H (restrictCore H fun e ↦ z.1
      ((lineMultigraphVertexEquiv H).symm e)) (lineMultigraphVertexEquiv H u) = z.1 u
    rw [extendByZeroCore_restrictCore_of_outside hcore_out]; dsimp only
    rw [Equiv.symm_apply_apply])

/-- `coreNullspaceEquivEigenspace` applies `extendByZeroLine` on the underlying vector. -/
@[simp] theorem coreNullspaceEquivEigenspace_apply_coe (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    (y : LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin) :
    (coreNullspaceEquivEigenspace H y : Graph.vertexSet (lineMultigraph H) → ℝ) =
      extendByZeroLine H y.1 := by rfl

/-- The `μ`-eigenspace of `A.mulVecLin` equals `LinearMap.ker (A - μ • 1).mulVecLin`. -/
theorem eigenspace_mulVecLin_eq_ker {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (μ : ℝ) :
    Module.End.eigenspace A.mulVecLin μ = LinearMap.ker (A - μ • 1).mulVecLin := by
  ext x; simp only [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Kernel-form linear isomorphism corresponding to `coreNullspaceEquivEigenspace`. -/
noncomputable def coreNullspaceEquivKerSub (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] :
    LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker
        ((graphAdjMatrix (lineMultigraph H) ℝ - (-(H.maxRank : ℝ)) • 1).mulVecLin) :=
  (coreNullspaceEquivEigenspace H).trans (LinearEquiv.ofEq _ _ (eigenspace_mulVecLin_eq_ker _ _))

/-- `coreNullspaceEquivKerSub` applies `extendByZeroLine` on the underlying vector. -/
@[simp] theorem coreNullspaceEquivKerSub_apply_coe (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    (y : LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin) :
    (coreNullspaceEquivKerSub H y : Graph.vertexSet (lineMultigraph H) → ℝ) =
      extendByZeroLine H y.1 := by rfl

private lemma rootMultiplicity_prod_X_sub_C_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (μ : ℝ) : (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).rootMultiplicity μ =
      #{i ∈ s | f i = μ} := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hprod := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ s) ↦ Polynomial.X_sub_C_ne_zero (f i)
    rw [Finset.prod_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod),
      Polynomial.rootMultiplicity_X_sub_C, ih, Finset.filter_insert]
    split_ifs with h₁ h₂ h₂
    · rw [Finset.card_insert_of_notMem (by simp [ha]), add_comm]
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rw [zero_add]

/-- For a real Hermitian matrix `A`, `A.charpoly.rootMultiplicity μ` equals the dimension of its
`μ`-eigenspace. -/
theorem isHermitian_rootMultiplicity_eq_finrank_eigenspace {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    A.charpoly.rootMultiplicity μ = Module.finrank ℝ (Module.End.eigenspace A.mulVecLin μ) := by
  classical
  have hmult : A.charpoly.rootMultiplicity μ = Fintype.card {i : n // hA.eigenvalues i = μ} := by
    rw [hA.charpoly_eq]; simp only [RCLike.ofReal_real_eq_id, id_eq,
      rootMultiplicity_prod_X_sub_C_real, Fintype.card_subtype]
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU_unit : IsUnit U :=
    ⟨⟨U, star U, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩, rfl⟩
  have hspec : A - μ • 1 = U * Matrix.diagonal (fun i ↦ hA.eigenvalues i - μ) * star U := by
    have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * star U := by
      simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
        using hA.spectral_theorem
    have h1 : μ • (1 : Matrix n n ℝ) = U * (μ • (1 : Matrix n n ℝ)) * star U := by
      calc μ • (1 : Matrix n n ℝ) = μ • (U * star U) := by
            rw [show U * star U = 1 from Unitary.coe_mul_star_self hA.eigenvectorUnitary]
        _ = U * (μ • (1 : Matrix n n ℝ)) * star U := by simp
    conv_lhs => rw [hA_eq, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hrank : (A - μ • 1).rank = Fintype.card {i : n // hA.eigenvalues i ≠ μ} := by
    rw [hspec,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit.star),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit),
      Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ sub_ne_zero)
  have hrn := (A - μ • 1).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank, hrank, ← eigenspace_mulVecLin_eq_ker]
    at hrn
  have hcompl := Fintype.card_subtype_compl (fun i : n ↦ hA.eigenvalues i ≠ μ)
  have heq : Fintype.card {i : n // hA.eigenvalues i = μ} =
      Fintype.card {i : n // ¬ hA.eigenvalues i ≠ μ} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_ne_iff.symm)
  omega

/-- Geometric multiplicity of `-(H.maxRank : ℝ)` equals `finrank ℝ (ker B(essentialCore H))`. -/
theorem finrank_eigenspace_neg_maxRank_eq_finrank_ker (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))] :
    Module.finrank ℝ (Module.End.eigenspace (graphAdjMatrix (lineMultigraph H) ℝ).mulVecLin
        (-(H.maxRank : ℝ))) =
      Module.finrank ℝ (LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin) :=
  (coreNullspaceEquivEigenspace H).finrank_eq.symm

/-- Dimension formula for the `-(H.maxRank : ℝ)`-eigenspace: `|E*| - rank(B*)`. -/
theorem finrank_eigenspace_neg_maxRank_eq (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))] :
    Module.finrank ℝ (Module.End.eigenspace (graphAdjMatrix (lineMultigraph H) ℝ).mulVecLin
        (-(H.maxRank : ℝ))) =
      Fintype.card E(essentialCore H) - (hypergraphIncidenceMatrix (essentialCore H) ℝ).rank := by
  rw [finrank_eigenspace_neg_maxRank_eq_finrank_ker]
  have hrn :=
    (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at hrn; omega

/-- Root multiplicity of `-(H.maxRank : ℝ)` in `A(lineMultigraph H).charpoly` equals
`finrank ℝ (ker B(essentialCore H))`. -/
theorem rootMultiplicity_neg_maxRank_eq_finrank_ker (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.rootMultiplicity (-(H.maxRank : ℝ)) =
      Module.finrank ℝ (LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin)
        := by
  rw [isHermitian_rootMultiplicity_eq_finrank_eigenspace (isHermitian_graphAdjMatrix _ ℝ),
    finrank_eigenspace_neg_maxRank_eq_finrank_ker]

/-- Exact multiplicity formula for `-(H.maxRank : ℝ)` in `A(lineMultigraph H).charpoly`:
`|E*| - rank(B*)`. -/
theorem rootMultiplicity_neg_maxRank_eq (H : Hypergraph V) [Finite V(H)]
    [Fintype E(essentialCore H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.rootMultiplicity (-(H.maxRank : ℝ)) =
      Fintype.card E(essentialCore H) - (hypergraphIncidenceMatrix (essentialCore H) ℝ).rank := by
  rw [isHermitian_rootMultiplicity_eq_finrank_eigenspace (isHermitian_graphAdjMatrix _ ℝ),
    finrank_eigenspace_neg_maxRank_eq]

/-- A real matrix has linearly independent columns iff the kernel of `mulVecLin` is trivial. -/
theorem linearIndependent_cols_iff_ker_mulVecLin_eq_bot {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) :
    (LinearIndependent ℝ fun e : n ↦ fun v : m ↦ B v e) ↔ LinearMap.ker B.mulVecLin = ⊥ := by
  rw [Fintype.linearIndependent_iff, Submodule.eq_bot_iff]
  constructor
  · intro h y hy; ext e; apply h y; ext v
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
      congrFun (LinearMap.mem_ker.mp hy) v
  · intro h g hg e; refine congrFun (h g ?_) e
    rw [LinearMap.mem_ker]; ext v
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
      congrFun hg v

/-- `-(H.maxRank : ℝ)` is a root of `A(lineMultigraph H).charpoly` iff the columns of
`B(essentialCore H)` are linearly dependent. -/
theorem neg_maxRank_isRoot_charpoly_iff_not_linearIndependent_cols (H : Hypergraph V)
    [Finite V(H)] [Finite E(essentialCore H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(H.maxRank : ℝ)) ↔
      ¬ LinearIndependent ℝ fun e : E(essentialCore H) ↦ fun v : V(essentialCore H) ↦
        hypergraphIncidenceMatrix (essentialCore H) ℝ v e := by
  have _ : Fintype E(essentialCore H) := Fintype.ofFinite _
  rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,
    rootMultiplicity_neg_maxRank_eq_finrank_ker, Module.finrank_pos_iff (R := ℝ),
    Submodule.nontrivial_iff_ne_bot, ne_eq, linearIndependent_cols_iff_ker_mulVecLin_eq_bot]

end Multiplicity

/-! ### 4. Linearly Independent Collar Families -/

section CollarGeneral

variable {V : Type*}

/-- Signed indicator vector on `E(H)` for a `2`-colored subhypergraph `(C, f)`. -/
noncomputable def collarSignedVec (H C : Hypergraph V) (f : E(C) → Fin 2) : E(H) → ℝ :=
  fun e ↦ @dite ℝ ((e : Set V) ∈ E(C)) (Classical.propDecidable _)
    (fun he ↦ if f ⟨e.1, he⟩ = 0 then 1 else -1) (fun _ ↦ 0)

/-- Definitional unfolding of `collarSignedVec`. -/
lemma collarSignedVec_def (H C : Hypergraph V) (f : E(C) → Fin 2) (e : E(H)) :
    collarSignedVec H C f e = @dite ℝ ((e : Set V) ∈ E(C)) (Classical.propDecidable _)
      (fun he ↦ if f ⟨e.1, he⟩ = 0 then 1 else -1) (fun _ ↦ 0) := by rfl

/-- Evaluation of `collarSignedVec` on a color-`0` hyperedge of `C`. -/
theorem collarSignedVec_apply_zero (H C : Hypergraph V) (f : E(C) → Fin 2) {e : E(H)}
    (he : (e : Set V) ∈ E(C)) (hf : f ⟨e.1, he⟩ = 0) : collarSignedVec H C f e = 1 := by
  simp [collarSignedVec_def, he, hf]

/-- Evaluation of `collarSignedVec` on a color-`1` hyperedge of `C`. -/
theorem collarSignedVec_apply_one (H C : Hypergraph V) (f : E(C) → Fin 2) {e : E(H)}
    (he : (e : Set V) ∈ E(C)) (hf : f ⟨e.1, he⟩ = 1) : collarSignedVec H C f e = -1 := by
  simp [collarSignedVec_def, he, hf]

/-- Evaluation of `collarSignedVec` outside `E(C)`. -/
@[simp]
theorem collarSignedVec_apply_of_notMem (H C : Hypergraph V) (f : E(C) → Fin 2) {e : E(H)}
    (he : (e : Set V) ∉ E(C)) : collarSignedVec H C f e = 0 := by
  simp [collarSignedVec_def, he]

/-- Every `H.maxRank`-uniform `2`-regular subhypergraph `C` has `E(C) ⊆ essentialCoreEdges H`. -/
theorem collar_edgeSet_subset_essentialCoreEdges {H C : Hypergraph V}
    (hsub : C.IsSubhypergraph H) (hreg : C.IsRegularOfDegree 2)
    (hCu : C.IsUniform H.maxRank) : E(C) ⊆ essentialCoreEdges H := by
  refine subset_essentialCoreEdges
    (fun e he ↦ (mem_uniformCore_edgeSet_iff H).mpr ⟨hsub.2 he,
      hCu.ncard_eq he⟩) fun e he v hve ↦ ?_
  have hdeg : (C.incEdges v).ncard = 2 := by
    rw [← Hypergraph.degree_def,
      (Hypergraph.isRegularOfDegree_iff C 2).mp hreg _ (C.mem_vertexSet_of_mem_edgeSet he hve)]
  obtain ⟨a, b, hab, hinc⟩ := Set.ncard_eq_two.mp hdeg
  have ha : a ∈ C.incEdges v := hinc ▸ Set.mem_insert a {b}
  have hb : b ∈ C.incEdges v := hinc ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
  by_cases hae : a = e
  · exact ⟨b, hb.1, fun hbe ↦ hab (hae.trans hbe.symm), hb.2⟩
  · exact ⟨a, ha.1, hae, ha.2⟩

private lemma collarSignedVec_mem_ker_core {H C : Hypergraph V}
    [Fintype E(essentialCore H)] {f : E(C) → Fin 2} (hsub : C.IsSubhypergraph H)
    (hreg : C.IsRegularOfDegree 2) (hf : IsEdgeColoring C 2 f)
    (hCu : C.IsUniform H.maxRank) :
    restrictCore H (collarSignedVec H C f) ∈
        LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin ∧
      extendByZeroCore H (restrictCore H (collarSignedVec H C f)) = collarSignedVec H C f := by
  classical
  have hCsub : E(C) ⊆ E(essentialCore H) := by
    rw [essentialCore_edgeSet]; exact collar_edgeSet_subset_essentialCoreEdges hsub hreg hCu
  refine ⟨?_, extendByZeroCore_restrictCore_of_outside fun e he ↦
    collarSignedVec_apply_of_notMem H C f fun hc ↦ he (hCsub hc)⟩
  rw [LinearMap.mem_ker]; ext v
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  by_cases hvC : (v : V) ∈ V(C)
  · obtain ⟨e₀, e₁, hv₀, hv₁, hf₀, hf₁, hinc⟩ := IsCollar.exists_pair_incEdges hreg hf hvC
    let e₀s : E(essentialCore H) := ⟨e₀.1, hCsub e₀.2⟩
    let e₁s : E(essentialCore H) := ⟨e₁.1, hCsub e₁.2⟩
    have he_ne : e₀s ≠ e₁s := fun heq ↦ by
      have hc : e₀ = e₁ := Subtype.ext (Subtype.mk.inj heq)
      exact absurd (hf₀.symm.trans (hc ▸ hf₁)) (by decide)
    have hpair : ∑ e : E(essentialCore H), hypergraphIncidenceMatrix (essentialCore H) ℝ v e *
          restrictCore H (collarSignedVec H C f) e =
        ∑ e ∈ ({e₀s, e₁s} : Finset E(essentialCore H)),
          hypergraphIncidenceMatrix (essentialCore H) ℝ v e *
            restrictCore H (collarSignedVec H C f) e := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hve : (v : V) ∈ (e : Set V)
      · by_cases heC : (e : Set V) ∈ E(C)
        · have hmem : (e : Set V) ∈ C.incEdges (v : V) := Hypergraph.mem_incEdges_iff.mpr ⟨heC, hve⟩
          rw [hinc] at hmem; rcases hmem with he | he
          · exact absurd (Subtype.ext he) hnot.1
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp he)) hnot.2
        · rw [restrictCore_apply, collarSignedVec_apply_of_notMem H C f heC, mul_zero]
      · rw [hypergraphIncidenceMatrix_apply_of_notMem (essentialCore H) ℝ hve, zero_mul]
    rw [hpair, Finset.sum_pair he_ne, hypergraphIncidenceMatrix_apply_of_mem _ ℝ hv₀,
      hypergraphIncidenceMatrix_apply_of_mem _ ℝ hv₁, restrictCore_apply, restrictCore_apply,
      collarSignedVec_apply_zero H C f e₀.2 hf₀, collarSignedVec_apply_one H C f e₁.2 hf₁]; ring
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hve : (v : V) ∈ (e : Set V)
    · rw [restrictCore_apply, collarSignedVec_apply_of_notMem H C f
        (fun hc ↦ hvC (C.mem_vertexSet_of_mem_edgeSet hc hve)), mul_zero]
    · rw [hypergraphIncidenceMatrix_apply_of_notMem (essentialCore H) ℝ hve, zero_mul]

/-- If `H` contains `t` `H.maxRank`-uniform `2`-colored collars whose signed vectors are linearly
independent, then `(graphAdjMatrix (lineMultigraph H) ℝ).charpoly.rootMultiplicity (-maxRank) ≥ t`.
-/
theorem collar_family_le_rootMultiplicity_neg_maxRank (H : Hypergraph V) [Finite V(H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {t : ℕ} (C : Fin t → Hypergraph V) (f : ∀ i : Fin t, E(C i) → Fin 2)
    (hsub : ∀ i, (C i).IsSubhypergraph H) (hreg : ∀ i, (C i).IsRegularOfDegree 2)
    (hf : ∀ i, IsEdgeColoring (C i) 2 (f i)) (hCu : ∀ i, (C i).IsUniform H.maxRank)
    (hli : LinearIndependent ℝ fun i : Fin t ↦ collarSignedVec H (C i) (f i)) :
    t ≤ (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.rootMultiplicity (-(H.maxRank : ℝ)) := by
  classical
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  let _ : Fintype E(essentialCore H) :=
    ((Set.toFinite E(H)).subset (essentialCore_isSubhypergraph H).2).fintype
  have hker := fun i ↦ collarSignedVec_mem_ker_core (hsub i) (hreg i) (hf i) (hCu i)
  let y : Fin t → LinearMap.ker (hypergraphIncidenceMatrix (essentialCore H) ℝ).mulVecLin :=
    fun i ↦ ⟨restrictCore H (collarSignedVec H (C i) (f i)), (hker i).1⟩
  have hy_li : LinearIndependent ℝ y := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    apply (Fintype.linearIndependent_iff.mp hli) c _ i
    have hmap := congrArg (extendByZeroCore H)
      (by simpa using congrArg Subtype.val hc : ∑ j : Fin t, c j • (y j).1 = 0)
    rw [map_sum, map_zero] at hmap
    exact (hmap.symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, (hker j).2])).symm
  rw [rootMultiplicity_neg_maxRank_eq_finrank_ker]
  simpa only [Fintype.card_fin] using hy_li.fintype_card_le_finrank

/-- `IsCollar`-bundled form of `collar_family_le_rootMultiplicity_neg_maxRank`. -/
theorem collar_family_le_rootMultiplicity_neg_maxRank_of_isCollar (H : Hypergraph V) [Finite V(H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {t : ℕ} (C : Fin t → Hypergraph V) (f : ∀ i : Fin t, E(C i) → Fin 2)
    (hsub : ∀ i, (C i).IsSubhypergraph H) (hcol : ∀ i, IsCollar (C i))
    (hf : ∀ i, IsEdgeColoring (C i) 2 (f i)) (hCu : ∀ i, (C i).IsUniform H.maxRank)
    (hli : LinearIndependent ℝ fun i : Fin t ↦ collarSignedVec H (C i) (f i)) :
    t ≤ (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.rootMultiplicity (-(H.maxRank : ℝ)) :=
  collar_family_le_rootMultiplicity_neg_maxRank H C f hsub
    (fun i ↦ (hcol i).isRegularOfDegree) hf hCu hli

/-- When `1 ≤ t`, a linearly independent family of `t` `H.maxRank`-uniform collars forces
`-(H.maxRank : ℝ)` to be a root of `(graphAdjMatrix (lineMultigraph H) ℝ).charpoly`. -/
theorem neg_maxRank_isRoot_charpoly_of_collar_family (H : Hypergraph V) [Finite V(H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {t : ℕ} (ht : 1 ≤ t) (C : Fin t → Hypergraph V) (f : ∀ i : Fin t, E(C i) → Fin 2)
    (hsub : ∀ i, (C i).IsSubhypergraph H) (hreg : ∀ i, (C i).IsRegularOfDegree 2)
    (hf : ∀ i, IsEdgeColoring (C i) 2 (f i)) (hCu : ∀ i, (C i).IsUniform H.maxRank)
    (hli : LinearIndependent ℝ fun i : Fin t ↦ collarSignedVec H (C i) (f i)) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(H.maxRank : ℝ)) := by
  rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]
  exact lt_of_lt_of_le (Nat.succ_le_iff.mp ht)
    (collar_family_le_rootMultiplicity_neg_maxRank H C f hsub hreg hf hCu hli)

end CollarGeneral

end Papers.arxiv_2601_09174
