module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.PatternsMatchingHelpers
import Papers.arxiv_2606_16955.ExtensionsBasic

/-!
# Two-Edge Ordered Patterns, Constructive `S`-Cycle Branches, and Free Amalgamations

Shared constructive definitions and lemmas for Section 3.3 of
`arXiv:2606.16955`:

* `IsSeparatedEdges`, `IsOvertopEdges`, `IsCrossingEdges`, `IsPTwoEdges`, `IsLCherryEdges`,
  `IsRCherryEdges`, and `distinct_edges_pattern_cases`: the six ordered two-edge graph patterns and
  their exhaustive classification on distinct edges.
* `isNonStrictMinColored_iff_lcherry`, `isNonStrictMaxColored_iff_rcherry`, and homogeneity
  transfer lemmas for non-strict cherry colorings.
* `OrderedEdge`, `branchUnionGraph`, `branchUnionCopies`: explicit constructive free amalgamation
  of branch gadgets over a shared base copy `extInl : W ↪o ExtVert W I Vf`.
* `scycleBranchCopy`, `scycleBranchCopies`, `scycleBranchGraph`, `scycleBranch_isSCycleWith`, and
  `scycle_forcing_chain`: explicit `S`-cycle branch systems supporting `l ≥ 4` (when at least one
  skeleton edge is vertex-disjoint from all others) as well as all `l ≥ 5`.
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Six Ordered Two-Edge Patterns and Non-Strict Cherry Colorings -/

section PatternDefs

variable {W C : Type*} [LinearOrder W] {F : SimpleGraph W}

/-- Two edges `e₁, e₂` of an ordered graph form a `separated` matching (`max e₁ < min e₂`). -/
def IsSeparatedEdges (e₁ e₂ : F.edgeSet) : Prop :=
  edgeMax e₁.1 < edgeMin e₂.1

theorem isSeparatedEdges_def (e₁ e₂ : F.edgeSet) :
    IsSeparatedEdges e₁ e₂ = (edgeMax e₁.1 < edgeMin e₂.1) := by rfl

@[simp]
theorem isSeparatedEdges_iff {e₁ e₂ : F.edgeSet} :
    IsSeparatedEdges e₁ e₂ ↔ edgeMax e₁.1 < edgeMin e₂.1 := by rfl

/-- Two edges `e₁, e₂` form an `overtop` matching (`min e₂ < min e₁` and `max e₁ < max e₂`). -/
def IsOvertopEdges (e₁ e₂ : F.edgeSet) : Prop :=
  edgeMin e₂.1 < edgeMin e₁.1 ∧ edgeMax e₁.1 < edgeMax e₂.1

theorem isOvertopEdges_def (e₁ e₂ : F.edgeSet) :
    IsOvertopEdges e₁ e₂ = (edgeMin e₂.1 < edgeMin e₁.1 ∧ edgeMax e₁.1 < edgeMax e₂.1) := by rfl

@[simp]
theorem isOvertopEdges_iff {e₁ e₂ : F.edgeSet} :
    IsOvertopEdges e₁ e₂ ↔ edgeMin e₂.1 < edgeMin e₁.1 ∧ edgeMax e₁.1 < edgeMax e₂.1 := by rfl

/-- Two edges `e₁, e₂` form a `crossing` matching (`min e₁ < min e₂ < max e₁ < max e₂`). -/
def IsCrossingEdges (e₁ e₂ : F.edgeSet) : Prop :=
  edgeMin e₁.1 < edgeMin e₂.1 ∧ edgeMin e₂.1 < edgeMax e₁.1 ∧ edgeMax e₁.1 < edgeMax e₂.1

theorem isCrossingEdges_def (e₁ e₂ : F.edgeSet) :
    IsCrossingEdges e₁ e₂ =
      (edgeMin e₁.1 < edgeMin e₂.1 ∧ edgeMin e₂.1 < edgeMax e₁.1 ∧
        edgeMax e₁.1 < edgeMax e₂.1) := by rfl

@[simp]
theorem isCrossingEdges_iff {e₁ e₂ : F.edgeSet} :
    IsCrossingEdges e₁ e₂ ↔
      edgeMin e₁.1 < edgeMin e₂.1 ∧ edgeMin e₂.1 < edgeMax e₁.1 ∧
        edgeMax e₁.1 < edgeMax e₂.1 := by rfl

/-- Two edges `e₁, e₂` form a monotone 2-path `ptwo` (`max e₁ = min e₂`). -/
def IsPTwoEdges (e₁ e₂ : F.edgeSet) : Prop :=
  edgeMax e₁.1 = edgeMin e₂.1

theorem isPTwoEdges_def (e₁ e₂ : F.edgeSet) :
    IsPTwoEdges e₁ e₂ = (edgeMax e₁.1 = edgeMin e₂.1) := by rfl

@[simp]
theorem isPTwoEdges_iff {e₁ e₂ : F.edgeSet} :
    IsPTwoEdges e₁ e₂ ↔ edgeMax e₁.1 = edgeMin e₂.1 := by rfl

/-- Two edges `e₁, e₂` form a left cherry `lcherry` (`min e₁ = min e₂` and `max e₁ < max e₂`). -/
def IsLCherryEdges (e₁ e₂ : F.edgeSet) : Prop :=
  edgeMin e₁.1 = edgeMin e₂.1 ∧ edgeMax e₁.1 < edgeMax e₂.1

theorem isLCherryEdges_def (e₁ e₂ : F.edgeSet) :
    IsLCherryEdges e₁ e₂ = (edgeMin e₁.1 = edgeMin e₂.1 ∧ edgeMax e₁.1 < edgeMax e₂.1) := by rfl

@[simp]
theorem isLCherryEdges_iff {e₁ e₂ : F.edgeSet} :
    IsLCherryEdges e₁ e₂ ↔ edgeMin e₁.1 = edgeMin e₂.1 ∧ edgeMax e₁.1 < edgeMax e₂.1 := by rfl

/-- Two edges `e₁, e₂` form a right cherry `rcherry` (`max e₁ = max e₂` and `min e₂ < min e₁`,
matching `e₀' = x₀' x₁'` and `e₁' = x₀' x₂'` with `x₂' < x₁' < x₀'`). -/
def IsRCherryEdges (e₁ e₂ : F.edgeSet) : Prop :=
  edgeMax e₁.1 = edgeMax e₂.1 ∧ edgeMin e₂.1 < edgeMin e₁.1

theorem isRCherryEdges_def (e₁ e₂ : F.edgeSet) :
    IsRCherryEdges e₁ e₂ = (edgeMax e₁.1 = edgeMax e₂.1 ∧ edgeMin e₂.1 < edgeMin e₁.1) := by rfl

@[simp]
theorem isRCherryEdges_iff {e₁ e₂ : F.edgeSet} :
    IsRCherryEdges e₁ e₂ ↔ edgeMax e₁.1 = edgeMax e₂.1 ∧ edgeMin e₂.1 < edgeMin e₁.1 := by rfl

/-- Any two distinct edges of an ordered simple graph form (in one of the two orders) a copy of
`separated`, `overtop`, `crossing`, `ptwo`, `lcherry`, or `rcherry`. -/
theorem distinct_edges_pattern_cases {e₁ e₂ : F.edgeSet} (hne : e₁ ≠ e₂) :
    (IsSeparatedEdges e₁ e₂ ∨ IsSeparatedEdges e₂ e₁) ∨
    (IsOvertopEdges e₁ e₂ ∨ IsOvertopEdges e₂ e₁) ∨
    (IsCrossingEdges e₁ e₂ ∨ IsCrossingEdges e₂ e₁) ∨
    (IsPTwoEdges e₁ e₂ ∨ IsPTwoEdges e₂ e₁) ∨
    (IsLCherryEdges e₁ e₂ ∨ IsLCherryEdges e₂ e₁) ∨
    (IsRCherryEdges e₁ e₂ ∨ IsRCherryEdges e₂ e₁) := by
  rcases lt_trichotomy (edgeMin e₁.1) (edgeMin e₂.1) with ha | ha | ha
  · rcases lt_trichotomy (edgeMax e₁.1) (edgeMin e₂.1) with hb | hb | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hb))))
    · rcases lt_trichotomy (edgeMax e₁.1) (edgeMax e₂.1) with hc | hc | hc
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨ha, hb, hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc.symm, ha⟩)))))
      · exact Or.inr (Or.inl (Or.inr ⟨ha, hc⟩))
  · rcases lt_trichotomy (edgeMax e₁.1) (edgeMax e₂.1) with hc | hc | hc
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨ha, hc⟩)))))
    · exfalso
      apply hne
      apply Subtype.ext
      rw [← mk_edgeMin_edgeMax e₁.1, ← mk_edgeMin_edgeMax e₂.1, ha, hc]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨ha.symm, hc⟩)))))
  · rcases lt_trichotomy (edgeMax e₂.1) (edgeMin e₁.1) with hb | hb | hb
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hb))))
    · rcases lt_trichotomy (edgeMax e₂.1) (edgeMax e₁.1) with hc | hc | hc
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨ha, hb, hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc.symm, ha⟩)))))
      · exact Or.inr (Or.inl (Or.inl ⟨ha, hc⟩))

/-- A coloring of `F` is non-strictly min-colored iff every `lcherry` pair is monochromatic. -/
theorem isNonStrictMinColored_iff_lcherry {φ : F.edgeSet → C} :
    IsNonStrictMinColored F φ ↔ ∀ e₁ e₂ : F.edgeSet, IsLCherryEdges e₁ e₂ → φ e₁ = φ e₂ := by
  refine ⟨fun h e₁ e₂ hch => h e₁ e₂ hch.1, fun h e₁ e₂ hmin => ?_⟩
  rcases lt_trichotomy (edgeMax e₁.1) (edgeMax e₂.1) with hlt | heq | hgt
  · exact h e₁ e₂ ⟨hmin, hlt⟩
  · congr 1
    apply Subtype.ext
    rw [← mk_edgeMin_edgeMax e₁.1, ← mk_edgeMin_edgeMax e₂.1, hmin, heq]
  · exact (h e₂ e₁ ⟨hmin.symm, hgt⟩).symm

/-- A coloring of `F` is non-strictly max-colored iff every `rcherry` pair is monochromatic. -/
theorem isNonStrictMaxColored_iff_rcherry {φ : F.edgeSet → C} :
    IsNonStrictMaxColored F φ ↔ ∀ e₁ e₂ : F.edgeSet, IsRCherryEdges e₁ e₂ → φ e₁ = φ e₂ := by
  refine ⟨fun h e₁ e₂ hch => h e₁ e₂ hch.1, fun h e₁ e₂ hmax => ?_⟩
  rcases lt_trichotomy (edgeMin e₂.1) (edgeMin e₁.1) with hlt | heq | hgt
  · exact h e₁ e₂ ⟨hmax, hlt⟩
  · congr 1
    apply Subtype.ext
    rw [← mk_edgeMin_edgeMax e₁.1, ← mk_edgeMin_edgeMax e₂.1, heq, hmax]
  · exact (h e₂ e₁ ⟨hmax.symm, hgt⟩).symm

/-- Non-strict min-coloring transfers across homogeneous copies. -/
theorem isNonStrictMinColored_pullback_of_isHomogeneous
    {V : Type*} [Preorder V] {B : SimpleGraph V}
    {ℬ : Set (OrderedIndCopy F B)} {ψ : B.edgeSet → C}
    (hhom : IsHomogeneous ℬ ψ) {f₀ : OrderedIndCopy F B} (hf₀ : f₀ ∈ ℬ)
    (hmin₀ : IsNonStrictMinColored F (pullbackColoring f₀.toGraphEmbedding ψ))
    {f : OrderedIndCopy F B} (hf : f ∈ ℬ) :
    IsNonStrictMinColored F (pullbackColoring f.toGraphEmbedding ψ) := fun e₁ e₂ h =>
  (hhom f₀ hf₀ f hf e₁ e₂).mp (hmin₀ e₁ e₂ h)

/-- Non-strict max-coloring transfers across homogeneous copies. -/
theorem isNonStrictMaxColored_pullback_of_isHomogeneous
    {V : Type*} [Preorder V] {B : SimpleGraph V}
    {ℬ : Set (OrderedIndCopy F B)} {ψ : B.edgeSet → C}
    (hhom : IsHomogeneous ℬ ψ) {f₀ : OrderedIndCopy F B} (hf₀ : f₀ ∈ ℬ)
    (hmax₀ : IsNonStrictMaxColored F (pullbackColoring f₀.toGraphEmbedding ψ))
    {f : OrderedIndCopy F B} (hf : f ∈ ℬ) :
    IsNonStrictMaxColored F (pullbackColoring f.toGraphEmbedding ψ) := fun e₁ e₂ h =>
  (hhom f₀ hf₀ f hf e₁ e₂).mp (hmax₀ e₁ e₂ h)

end PatternDefs

/-! ### 2. Linearly Ordered Edge Representation and Constructive Free Amalgamation -/

section BranchUnion

/-- Canonical representation of an edge of an ordered simple graph `F` as a strictly increasing
pair in `W ×ₗ W`, automatically inheriting `LinearOrder`. -/
abbrev OrderedEdge {W : Type*} [LinearOrder W] (F : SimpleGraph W) : Type _ :=
  { p : W ×ₗ W // (ofLex p).1 < (ofLex p).2 ∧ F.Adj (ofLex p).1 (ofLex p).2 }

/-- Convert an `OrderedEdge F` to `F.edgeSet`. -/
def OrderedEdge.toEdgeSet {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : OrderedEdge F) : F.edgeSet :=
  ⟨s((ofLex e.1).1, (ofLex e.1).2), F.mem_edgeSet.mpr e.2.2⟩

/-- Convert `e : F.edgeSet` to its canonical `OrderedEdge F` representative. -/
def OrderedEdge.ofEdgeSet {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : F.edgeSet) : OrderedEdge F :=
  ⟨toLex (edgeMin e.1, edgeMax e.1), edgeMin_lt_edgeMax e, edgeMin_adj_edgeMax e⟩

@[simp]
theorem OrderedEdge.toEdgeSet_ofEdgeSet {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : F.edgeSet) :
    OrderedEdge.toEdgeSet (OrderedEdge.ofEdgeSet e) = e := by
  ext1
  exact mk_edgeMin_edgeMax e.1

@[simp]
theorem OrderedEdge.ofEdgeSet_toEdgeSet {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    (e : OrderedEdge F) :
    OrderedEdge.ofEdgeSet (OrderedEdge.toEdgeSet e) = e := by
  rcases e with ⟨p, hlt, _⟩
  apply Subtype.ext
  change toLex (min (ofLex p).1 (ofLex p).2, max (ofLex p).1 (ofLex p).2) = p
  rw [min_eq_left hlt.le, max_eq_right hlt.le, toLex_ofLex]

instance {W : Type*} [Finite W] [LinearOrder W] (F : SimpleGraph W) : Finite (OrderedEdge F) := by
  have : Finite (W ×ₗ W) := inferInstanceAs (Finite (W × W))
  exact Subtype.finite

/-- Constructive free amalgamation subgraph of branch subgraphs `Bf i` glued along their base
copies `ψ₀ i : W ↪o Vf` over `extInl : W ↪o ExtVert W I Vf`. -/
def branchUnionGraph {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    (F : SimpleGraph W) (Bf : I → Subgraph (⊤ : SimpleGraph Vf))
    (ψ₀ : I → (W ↪o Vf)) : Subgraph (⊤ : SimpleGraph (ExtVert W I Vf)) :=
  copySubgraph F extInl ⊔ ⨆ i : I, pushSubgraph (embedBranch i (ψ₀ i)) (Bf i)

/-- Constructive copy family of the free amalgamation over `extInl : W ↪o ExtVert W I Vf`. -/
def branchUnionCopies {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    (ℬf : I → Set (W ↪o Vf)) (ψ₀ : I → (W ↪o Vf)) : Set (W ↪o ExtVert W I Vf) :=
  insert extInl (⋃ i : I, (fun φ : W ↪o Vf => φ.trans (embedBranch i (ψ₀ i))) '' ℬf i)

theorem extInl_mem_branchUnionCopies {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    (ℬf : I → Set (W ↪o Vf)) (ψ₀ : I → (W ↪o Vf)) :
    (extInl : W ↪o ExtVert W I Vf) ∈ branchUnionCopies ℬf ψ₀ :=
  Set.mem_insert _ _

private theorem branchUnion_adj_branch_iff {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    {F : SimpleGraph W} {Bf : I → Subgraph (⊤ : SimpleGraph Vf)}
    {ℬf : I → Set (W ↪o Vf)} {ψ₀ : I → (W ↪o Vf)}
    (hψ₀ : ∀ i : I, ψ₀ i ∈ ℬf i)
    (hBf : ∀ i : I, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ)
    (i : I) (u v : Vf) :
    (branchUnionGraph F Bf ψ₀).Adj (embedBranch i (ψ₀ i) u) (embedBranch i (ψ₀ i) v) ↔
      (Bf i).Adj u v := by
  let η : I → (Vf ↪o ExtVert W I Vf) := fun j => embedBranch j (ψ₀ j)
  refine ⟨fun hadj => ?_, fun hadj =>
    Or.inr (Subgraph.iSup_adj.mpr ⟨i, (pushSubgraph_adj_apply (η i) (Bf i) u v).mpr hadj⟩)⟩
  rcases hadj with hbase | hbranches
  · obtain ⟨wa, wb, hwa, hwb, hF⟩ := hbase
    have hu_in : η i u ∈ Set.range (extInl : W ↪o ExtVert W I Vf) := ⟨wa, hwa⟩
    have hv_in : η i v ∈ Set.range (extInl : W ↪o ExtVert W I Vf) := ⟨wb, hwb⟩
    obtain ⟨ua, rfl⟩ := embedBranch_mem_range_extInl_iff.mp hu_in
    obtain ⟨ub, rfl⟩ := embedBranch_mem_range_extInl_iff.mp hv_in
    rw [embedBranch_apply_of_mem] at hwa hwb
    have hua : wa = ua := extInl.injective hwa
    have hub : wb = ub := extInl.injective hwb
    subst hua; subst hub
    exact ((hBf i (ψ₀ i) (hψ₀ i)).map_adj_iff wa wb).mpr hF
  · obtain ⟨j, hadj_j⟩ := Subgraph.iSup_adj.mp hbranches
    by_cases hij : i = j
    · subst hij
      exact (pushSubgraph_adj_apply (η i) (Bf i) u v).mp hadj_j
    · have hu_mem := pushSubgraph_verts (η j) (Bf j) ▸ hadj_j.fst_mem
      have hv_mem := pushSubgraph_verts (η j) (Bf j) ▸ hadj_j.snd_mem
      have hu_in : η i u ∈ Set.range (η i) ∩ Set.range (η j) :=
        ⟨Set.mem_range_self u, let ⟨x, _, hx⟩ := hu_mem; ⟨x, hx⟩⟩
      have hv_in : η i v ∈ Set.range (η i) ∩ Set.range (η j) :=
        ⟨Set.mem_range_self v, let ⟨x, _, hx⟩ := hv_mem; ⟨x, hx⟩⟩
      rw [range_embedBranch_inter hij] at hu_in hv_in
      obtain ⟨wa, hwa⟩ := hu_in
      obtain ⟨wb, hwb⟩ := hv_in
      have hF : F.Adj wa wb := by
        have hadj_push : (pushSubgraph (η j) (Bf j)).Adj (extInl wa) (extInl wb) :=
          hwa ▸ hwb ▸ hadj_j
        rw [← embedBranch_trans_eq j (ψ₀ j)] at hadj_push
        exact ((pushSubgraph_isIndCopyIn (hBf j (ψ₀ j) (hψ₀ j))).map_adj_iff wa wb).mp hadj_push
      have hBi : (pushSubgraph (η i) (Bf i)).Adj (η i u) (η i v) := by
        rw [← hwa, ← hwb, ← embedBranch_trans_eq i (ψ₀ i)]
        exact ((pushSubgraph_isIndCopyIn (hBf i (ψ₀ i) (hψ₀ i))).map_adj_iff wa wb).mpr hF
      exact (pushSubgraph_adj_apply (η i) (Bf i) u v).mp hBi

/-- Every copy in `branchUnionCopies` (including `extInl`) is an ordered induced copy of `F` in
`branchUnionGraph`. -/
theorem branchUnion_isIndCopyIn {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    {F : SimpleGraph W} {Bf : I → Subgraph (⊤ : SimpleGraph Vf)}
    {ℬf : I → Set (W ↪o Vf)} {ψ₀ : I → (W ↪o Vf)}
    (hψ₀ : ∀ i : I, ψ₀ i ∈ ℬf i)
    (hBf : ∀ i : I, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ) :
    ∀ φ ∈ branchUnionCopies ℬf ψ₀, IsIndCopyIn (branchUnionGraph F Bf ψ₀) F φ := by
  intro φ hφ
  rcases hφ with rfl | hmem
  · refine ⟨fun w => Or.inl (Set.mem_range_self w), fun u v => ?_⟩
    refine ⟨fun hadj => ?_, fun hadj =>
      Or.inl ((copySubgraph_adj_apply F (extInl : W ↪o ExtVert W I Vf) u v).mpr hadj)⟩
    rcases hadj with hbase | hbranches
    · exact (copySubgraph_adj_apply F (extInl : W ↪o ExtVert W I Vf) u v).mp hbase
    · obtain ⟨j, hadj_j⟩ := Subgraph.iSup_adj.mp hbranches
      rw [← embedBranch_apply_of_mem j (ψ₀ j) u, ← embedBranch_apply_of_mem j (ψ₀ j) v] at hadj_j
      exact ((hBf j (ψ₀ j) (hψ₀ j)).map_adj_iff u v).mp
        ((pushSubgraph_adj_apply (embedBranch j (ψ₀ j)) (Bf j) (ψ₀ j u) (ψ₀ j v)).mp hadj_j)
  · obtain ⟨i, φ', hφ', rfl⟩ := Set.mem_iUnion.mp hmem
    have hind := hBf i φ' hφ'
    refine ⟨fun w => Or.inr (Subgraph.verts_iSup ▸ Set.mem_iUnion.mpr
        ⟨i, (pushSubgraph_verts (embedBranch i (ψ₀ i)) (Bf i)).symm ▸
          ⟨φ' w, hind.mem_verts w, rfl⟩⟩),
      fun u v => (branchUnion_adj_branch_iff hψ₀ hBf i (φ' u) (φ' v)).trans (hind.map_adj_iff u v)⟩

/-- Induced graph embedding of branch `i` into `branchUnionGraph`. -/
def branchUnionEmb {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    {F : SimpleGraph W} {Bf : I → Subgraph (⊤ : SimpleGraph Vf)}
    {ℬf : I → Set (W ↪o Vf)} {ψ₀ : I → (W ↪o Vf)}
    (hψ₀ : ∀ i : I, ψ₀ i ∈ ℬf i)
    (hBf : ∀ i : I, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ)
    (i : I) : (Bf i).coe ↪g (branchUnionGraph F Bf ψ₀).coe where
  toFun a :=
    ⟨embedBranch i (ψ₀ i) a.1,
      Or.inr (Subgraph.verts_iSup ▸ Set.mem_iUnion.mpr
        ⟨i, (pushSubgraph_verts (embedBranch i (ψ₀ i)) (Bf i)).symm ▸ ⟨a.1, a.2, rfl⟩⟩)⟩
  inj' _ _ h := Subtype.ext ((embedBranch i (ψ₀ i)).injective (congrArg Subtype.val h))
  map_rel_iff' := branchUnion_adj_branch_iff hψ₀ hBf i _ _

/-- Pulling back a `branchUnionCopies`-homogeneous coloring along `branchUnionEmb` yields a
`(ℬf i)`-homogeneous coloring of branch `i`. -/
theorem branchUnion_pullback_isHomogeneous {W I Vf C : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    {F : SimpleGraph W} {Bf : I → Subgraph (⊤ : SimpleGraph Vf)}
    {ℬf : I → Set (W ↪o Vf)} {ψ₀ : I → (W ↪o Vf)}
    (hψ₀ : ∀ i : I, ψ₀ i ∈ ℬf i)
    (hBf : ∀ i : I, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ)
    {ψ : (branchUnionGraph F Bf ψ₀).coe.edgeSet → C}
    (hhom : IsHomogeneous (copySet (branchUnionGraph F Bf ψ₀) F (branchUnionCopies ℬf ψ₀)) ψ)
    (i : I) :
    IsHomogeneous (copySet (Bf i) F (ℬf i))
      (pullbackColoring (branchUnionEmb hψ₀ hBf i) ψ) := by
  have hB := branchUnion_isIndCopyIn hψ₀ hBf
  intro f₁ hf₁ f₂ hf₂ a b
  rw [mem_copySet_iff] at hf₁ hf₂
  let φ₁ := f₁.valOrderEmbedding.trans (embedBranch i (ψ₀ i))
  let φ₂ := f₂.valOrderEmbedding.trans (embedBranch i (ψ₀ i))
  have hφ₁ : φ₁ ∈ branchUnionCopies ℬf ψ₀ :=
    Or.inr (Set.mem_iUnion.mpr ⟨i, f₁.valOrderEmbedding, hf₁, rfl⟩)
  have hφ₂ : φ₂ ∈ branchUnionCopies ℬf ψ₀ :=
    Or.inr (Set.mem_iUnion.mpr ⟨i, f₂.valOrderEmbedding, hf₂, rfl⟩)
  have hmap : ∀ (f : OrderedIndCopy F (Bf i).coe)
      (hmem : f.valOrderEmbedding.trans (embedBranch i (ψ₀ i)) ∈ branchUnionCopies ℬf ψ₀)
      (e : F.edgeSet),
      pullbackColoring (branchUnionEmb hψ₀ hBf i) ψ (f.mapEdge e) =
        ψ ((hB _ hmem).toOrderedIndCopy.mapEdge e) := by
    intro f hmem e
    rw [pullbackColoring_apply]
    congr 1; apply Subtype.ext
    simp only [OrderedIndCopy.mapEdge_coe]
    rcases e with ⟨ep, _⟩
    induction ep using Sym2.ind with | _ u v => rfl
  rw [hmap f₁ hφ₁ a, hmap f₁ hφ₁ b, hmap f₂ hφ₂ a, hmap f₂ hφ₂ b]
  exact hhom ((hB φ₁ hφ₁).toOrderedIndCopy) hφ₁ ((hB φ₂ hφ₂).toOrderedIndCopy) hφ₂ a b

/-- On the base copy `ψ₀ i`, the pulled-back branch coloring agrees edge-by-edge with `ψ` on
`extInl`. -/
theorem branchUnion_pullback_mapEdge_extInl {W I Vf C : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder I] [LinearOrder Vf]
    {F : SimpleGraph W} {Bf : I → Subgraph (⊤ : SimpleGraph Vf)}
    {ℬf : I → Set (W ↪o Vf)} {ψ₀ : I → (W ↪o Vf)}
    (hψ₀ : ∀ i : I, ψ₀ i ∈ ℬf i)
    (hBf : ∀ i : I, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ)
    (ψ : (branchUnionGraph F Bf ψ₀).coe.edgeSet → C)
    (i : I) (e : F.edgeSet) :
    pullbackColoring (branchUnionEmb hψ₀ hBf i) ψ
      ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy.mapEdge e) =
    ψ (((branchUnion_isIndCopyIn hψ₀ hBf) extInl
        (extInl_mem_branchUnionCopies ℬf ψ₀)).toOrderedIndCopy.mapEdge e) := by
  rw [pullbackColoring_apply]
  congr 1; apply Subtype.ext
  simp only [OrderedIndCopy.mapEdge_coe]
  rcases e with ⟨ep, _⟩
  induction ep using Sym2.ind with
  | _ u v =>
    change s(branchUnionEmb hψ₀ hBf i ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy u),
        branchUnionEmb hψ₀ hBf i ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy v)) =
      s(((branchUnion_isIndCopyIn hψ₀ hBf) extInl
          (extInl_mem_branchUnionCopies ℬf ψ₀)).toOrderedIndCopy u,
        ((branchUnion_isIndCopyIn hψ₀ hBf) extInl
          (extInl_mem_branchUnionCopies ℬf ψ₀)).toOrderedIndCopy v)
    have hu : (branchUnionEmb hψ₀ hBf i ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy u) :
        ExtVert W I Vf) = extInl u := embedBranch_apply_of_mem i (ψ₀ i) u
    have hv : (branchUnionEmb hψ₀ hBf i ((hBf i (ψ₀ i) (hψ₀ i)).toOrderedIndCopy v) :
        ExtVert W I Vf) = extInl v := embedBranch_apply_of_mem i (ψ₀ i) v
    exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)

/-- `n`-conformity of `branchUnionGraph` when every branch `(Bf i, ℬf i)` is `n`-conform. -/
theorem branchUnion_isConform {W I Vf : Type*} [LinearOrder W] [Fintype W]
    [Finite I] [LinearOrder I] [Finite Vf] [LinearOrder Vf]
    {F : SimpleGraph W} {Bf : I → Subgraph (⊤ : SimpleGraph Vf)}
    {ℬf : I → Set (W ↪o Vf)} {ψ₀ : I → (W ↪o Vf)} {n : ℕ}
    (hψ₀ : ∀ i : I, ψ₀ i ∈ ℬf i)
    (hBf : ∀ i : I, ∀ φ ∈ ℬf i, IsIndCopyIn (Bf i) F φ)
    (hconf : ∀ i : I, IsConform F (Bf i).coe (copySet (Bf i) F (ℬf i)) n) :
    IsConform F (branchUnionGraph F Bf ψ₀).coe
      (copySet (branchUnionGraph F Bf ψ₀) F (branchUnionCopies ℬf ψ₀)) n := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype Vf := Fintype.ofFinite Vf
  by_cases hne : Nonempty I
  · obtain ⟨i₀⟩ := hne
    let Bs : I → Subgraph (⊤ : SimpleGraph (ExtVert W I Vf)) :=
      fun i => pushSubgraph (embedBranch i (ψ₀ i)) (Bf i)
    let ℬs : I → Set (W ↪o ExtVert W I Vf) :=
      fun i => (fun φ : W ↪o Vf => φ.trans (embedBranch i (ψ₀ i))) '' ℬf i
    have hbase_le : copySubgraph F extInl ≤ ⨆ i ∈ (Finset.univ : Finset I), Bs i := by
      refine le_trans ?_ (le_biSup Bs (Finset.mem_univ i₀))
      rw [← embedBranch_trans_eq i₀ (ψ₀ i₀)]
      exact (pushSubgraph_isIndCopyIn (hBf i₀ (ψ₀ i₀) (hψ₀ i₀))).copySubgraph_le
    have hgraph_eq : branchUnionGraph F Bf ψ₀ = ⨆ i ∈ (Finset.univ : Finset I), Bs i := by
      have hiSup : (⨆ i : I, Bs i) = ⨆ i ∈ (Finset.univ : Finset I), Bs i := by simp
      change copySubgraph F extInl ⊔ (⨆ i : I, Bs i) = _
      rw [hiSup, sup_eq_right.mpr hbase_le]
    have hcopies_eq : branchUnionCopies ℬf ψ₀ = ⋃ i ∈ (Finset.univ : Finset I), ℬs i := by
      ext φ
      simp only [branchUnionCopies, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_univ,
        exists_const]
      refine ⟨?_, fun h => Or.inr h⟩
      rintro (rfl | h)
      · exact ⟨i₀, ψ₀ i₀, hψ₀ i₀, embedBranch_trans_eq i₀ (ψ₀ i₀)⟩
      · exact h
    have huniv : (Finset.univ : Finset I).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    have hBs_ind : ∀ i ∈ (Finset.univ : Finset I), ∀ φ ∈ ℬs i, IsIndCopyIn (Bs i) F φ := by
      rintro i _ _ ⟨φ, hφ, rfl⟩
      exact pushSubgraph_isIndCopyIn (hBf i φ hφ)
    have hBs_conf : ∀ i ∈ (Finset.univ : Finset I),
        IsConform F (Bs i).coe (copySet (Bs i) F (ℬs i)) n := by
      intro i _
      have : Finite (Bf i).verts := Subtype.finite
      exact pushSubgraph_isConform (hBf i) (hconf i)
    have hφ₀_mem : ∀ i ∈ (Finset.univ : Finset I),
        (extInl : W ↪o ExtVert W I Vf) ∈ ℬs i := fun i _ =>
      ⟨ψ₀ i, hψ₀ i, embedBranch_trans_eq i (ψ₀ i)⟩
    have hinter : ∀ i ∈ (Finset.univ : Finset I), ∀ j ∈ (Finset.univ : Finset I),
        i ≠ j → Bs i ⊓ Bs j = copySubgraph F extInl := fun i _ j _ hij =>
      pushSubgraph_inf_eq_copySubgraph (hBf i (ψ₀ i) (hψ₀ i)) (hBf j (ψ₀ j) (hψ₀ j))
        (embedBranch_trans_eq i (ψ₀ i)) (embedBranch_trans_eq j (ψ₀ j))
        (range_embedBranch_inter hij (ψ₀ i) (ψ₀ j))
    rw [hgraph_eq, hcopies_eq]
    exact (isConform_biSup Finset.univ huniv Bs ℬs F extInl n
      (fun _ _ => Subtype.finite) hBs_ind hBs_conf hφ₀_mem hinter).2.2
  · have : IsEmpty I := not_nonempty_iff.mp hne
    let φ₀ : W ↪o ExtVert W I Vf := extInl
    have hgraph_eq : branchUnionGraph F Bf ψ₀ = copySubgraph F φ₀ := by
      change copySubgraph F φ₀ ⊔ (⨆ i : I, _) = copySubgraph F φ₀
      simp
    have hcopies_eq : branchUnionCopies ℬf ψ₀ = {φ₀} := by
      ext φ
      simp [branchUnionCopies, φ₀]
    rw [hgraph_eq, hcopies_eq]
    exact isConform_singleton_copySubgraph F φ₀ n

end BranchUnion

/-! ### 3. Constructive `S`-Cycle Branch Systems Supporting `l ≥ 4` -/

section SCycleBranch

/-- The `i`-th copy embedding of a constructive `S`-cycle branch system. -/
noncomputable def scycleBranchCopy {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (i : Fin l) : W ↪o ExtVert Af (Fin l) W :=
  extCopyMap i (K i) (ι i) (hmono i)

/-- Copy family of a constructive `S`-cycle branch system. -/
noncomputable def scycleBranchCopies {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b) :
    Set (W ↪o ExtVert Af (Fin l) W) :=
  Set.range (scycleBranchCopy K ι hmono)

/-- Ambient subgraph of a constructive `S`-cycle branch system. -/
noncomputable def scycleBranchGraph {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    (F : SimpleGraph W) {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b) :
    Subgraph (⊤ : SimpleGraph (ExtVert Af (Fin l) W)) :=
  ⨆ i : Fin l, copySubgraph F (scycleBranchCopy K ι hmono i)

private theorem isSCycleWith_of_four_le {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hl4 : 4 ≤ l)
    (hdisj : 5 ≤ l ∨ ∃ k₀ : Fin l, ∀ j : Fin l, j ≠ k₀ → ∀ v : V, v ∈ e k₀ → v ∉ e j)
    (hs : IsSCycleSkeleton S e)
    (hsup : Z = ⨆ i : Fin l, copySubgraph F (φ i))
    (hedge : ∀ i j : Fin l,
      e j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i)
    (hvs : ∀ i : Fin l, Set.range (φ i) ∩ S.verts = {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)})
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)}) :
    IsSCycleWith Z F S e φ := by
  rcases hdisj with hl5 | ⟨k₀, hk₀⟩
  · exact IsSCycleWith.of_five_le hl5 hs hsup hedge hvs hinter
  · have hinter_succ : ∀ i : Fin l,
        Set.range (φ i) ∩ Set.range (φ (cyclicSucc i)) = {v : V | v ∈ e (cyclicSucc i)} := by
      intro i
      have hne : i ≠ cyclicSucc i := (cyclicSucc_ne (by omega) i).symm
      rw [hinter i (cyclicSucc i) hne]
      ext v; simp only [Set.mem_inter_iff]
      refine ⟨?_, fun hv => ⟨Or.inr hv, Or.inl hv⟩⟩
      rintro ⟨h1 | h1, h2 | h2⟩
      · exact h2
      · have hne' : i ≠ cyclicSucc (cyclicSucc i) := (cyclicSucc_cyclicSucc_ne (by omega) i).symm
        rcases hs.consecutive i (cyclicSucc (cyclicSucc i)) hne' ⟨v, h1, h2⟩ with hc | hc
        · exact (cyclicSucc_ne (by omega) (cyclicSucc i) hc).elim
        · exact (cyclicSucc_three_ne hl4 i hc.symm).elim
      · exact h1
      · exact h1
    have hsub_s2 : ∀ i : Fin l,
        (Set.range (φ i) ∩ Set.range (φ (cyclicSucc (cyclicSucc i)))).Subsingleton := by
      intro i
      by_cases hl5 : 5 ≤ l
      · have hSw5 := IsSCycleWith.of_five_le hl5 hs hsup hedge hvs hinter
        exact hSw5.inter_subsingleton_of_non_consec (hl5 := hl5)
          (cyclicSucc_cyclicSucc_ne (by omega) i).symm
          (cyclicSucc_ne (by omega) (cyclicSucc i))
          (cyclicSucc_three_ne hl4 i).symm
      · have hl_eq : l = 4 := by omega
        have hij : i ≠ cyclicSucc (cyclicSucc i) := (cyclicSucc_cyclicSucc_ne (by omega) i).symm
        have h1 : cyclicSucc (cyclicSucc i) ≠ cyclicSucc i :=
          cyclicSucc_ne (by omega) (cyclicSucc i)
        have h_all : k₀ = i ∨ k₀ = cyclicSucc i ∨ k₀ = cyclicSucc (cyclicSucc i) ∨
            k₀ = cyclicSucc (cyclicSucc (cyclicSucc i)) := by
          have hklt : k₀.1 < 4 := hl_eq ▸ k₀.2
          have hilt : i.1 < 4 := hl_eq ▸ i.2
          have hs1 : (cyclicSucc i).1 = (i.1 + 1) % 4 := by simp [hl_eq]
          have hs2 : (cyclicSucc (cyclicSucc i)).1 = (i.1 + 2) % 4 := by
            simp [hl_eq]
          have hs3 : (cyclicSucc (cyclicSucc (cyclicSucc i))).1 = (i.1 + 3) % 4 := by
            simp [hl_eq]
          have hval : k₀.1 = i.1 ∨ k₀.1 = (i.1 + 1) % 4 ∨ k₀.1 = (i.1 + 2) % 4 ∨
              k₀.1 = (i.1 + 3) % 4 := by omega
          rcases hval with h | h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext (h.trans hs1.symm)))
          · exact Or.inr (Or.inr (Or.inl (Fin.ext (h.trans hs2.symm))))
          · exact Or.inr (Or.inr (Or.inr (Fin.ext (h.trans hs3.symm))))
        rcases h_all with rfl | rfl | rfl | h3
        · refine (hs.mem_inter_subsingleton h1.symm).anti fun v hv => ?_
          rw [hinter k₀ _ hij] at hv
          rcases hv with ⟨hi | hi, hj | hj⟩
          · exact (hk₀ _ hij.symm v hi hj).elim
          · exact (hk₀ _ (cyclicSucc_three_ne hl4 k₀) v hi hj).elim
          · exact ⟨hi, hj⟩
          · have hne3 : cyclicSucc k₀ ≠ cyclicSucc (cyclicSucc (cyclicSucc k₀)) :=
              (cyclicSucc_cyclicSucc_ne (by omega) (cyclicSucc k₀)).symm
            rcases hs.consecutive _ _ hne3 ⟨v, hi, hj⟩ with hc | hc
            · exact (cyclicSucc_ne (by omega) _ hc).elim
            · exact (cyclicSucc_three_ne hl4 _ hc.symm).elim
        · refine (hs.mem_inter_subsingleton (cyclicSucc_three_ne hl4 i).symm).anti fun v hv => ?_
          rw [hinter i _ hij] at hv
          rcases hv with ⟨hi | hi, hj | hj⟩
          · rcases hs.consecutive i _ hij ⟨v, hi, hj⟩ with hc | hc
            · exact (h1 hc).elim
            · exact (cyclicSucc_three_ne hl4 i hc.symm).elim
          · exact ⟨hi, hj⟩
          · exact (hk₀ _ h1 v hi hj).elim
          · exact (hk₀ _ (cyclicSucc_cyclicSucc_ne (by omega) (cyclicSucc i)) v hi hj).elim
        · refine (hs.mem_inter_subsingleton (cyclicSucc_three_ne hl4 i).symm).anti fun v hv => ?_
          rw [hinter i _ hij] at hv
          rcases hv with ⟨hi | hi, hj | hj⟩
          · exact (hk₀ _ hij v hj hi).elim
          · exact ⟨hi, hj⟩
          · exact (hk₀ _ h1.symm v hj hi).elim
          · have hne3 : cyclicSucc i ≠ cyclicSucc (cyclicSucc (cyclicSucc i)) :=
              (cyclicSucc_cyclicSucc_ne (by omega) (cyclicSucc i)).symm
            rcases hs.consecutive _ _ hne3 ⟨v, hi, hj⟩ with hc | hc
            · exact (cyclicSucc_ne (by omega) _ hc).elim
            · exact (cyclicSucc_three_ne hl4 _ hc.symm).elim
        · subst h3
          refine (hs.mem_inter_subsingleton h1.symm).anti fun v hv => ?_
          rw [hinter i _ hij] at hv
          rcases hv with ⟨hi | hi, hj | hj⟩
          · rcases hs.consecutive i _ hij ⟨v, hi, hj⟩ with hc | hc
            · exact (h1 hc).elim
            · exact (cyclicSucc_three_ne hl4 i hc.symm).elim
          · exact (hk₀ _ (cyclicSucc_three_ne hl4 i).symm v hj hi).elim
          · exact ⟨hi, hj⟩
          · exact (hk₀ _ (cyclicSucc_cyclicSucc_ne (by omega) (cyclicSucc i)).symm v hj hi).elim
    refine ⟨hs, fun i => ⟨fun w => ?_, fun u v => ?_⟩, hsup, hedge, hvs, hinter⟩
    · rw [hsup, Subgraph.verts_iSup, Set.mem_iUnion]
      exact ⟨i, Set.mem_range_self w⟩
    · refine ⟨fun hadj => ?_, fun hadj => ?_⟩
      · rw [hsup, Subgraph.iSup_adj] at hadj
        obtain ⟨j, hj⟩ := hadj
        by_cases hij : i = j
        · subst hij
          exact (copySubgraph_adj_apply F (φ i) u v).mp hj
        · have hu_in : φ i u ∈ Set.range (φ i) ∩ Set.range (φ j) :=
            ⟨Set.mem_range_self u, hj.fst_mem⟩
          have hv_in : φ i v ∈ Set.range (φ i) ∩ Set.range (φ j) :=
            ⟨Set.mem_range_self v, hj.snd_mem⟩
          have hne : φ i u ≠ φ i v := (copySubgraph F (φ j)).adj_sub hj
          have adj_of_edge : ∀ k : Fin l, (k = i ∨ k = cyclicSucc i) →
              Set.range (φ i) ∩ Set.range (φ j) = {v : V | v ∈ e k} → F.Adj u v := by
            intro k hk heq
            have hmem_u : φ i u ∈ e k := (Set.ext_iff.mp heq (φ i u)).mp hu_in
            have hmem_v : φ i v ∈ e k := (Set.ext_iff.mp heq (φ i v)).mp hv_in
            have hes : e k = s(φ i u, φ i v) := by
              induction hk_eq : e k using Sym2.ind with
              | _ a b =>
                rw [hk_eq, Sym2.mem_iff] at hmem_u hmem_v
                rcases hmem_u with rfl | rfl <;> rcases hmem_v with hvb | hvb
                · exact (hne hvb.symm).elim
                · rw [hvb]
                · rw [hvb, Sym2.eq_swap]
                · exact (hne hvb.symm).elim
            have heFi := (hedge i k).mpr hk
            rw [hes, SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj,
              copySubgraph_adj_apply] at heFi
            exact heFi
          by_cases h1 : j = cyclicSucc i
          · subst h1
            exact adj_of_edge (cyclicSucc i) (Or.inr rfl) (hinter_succ i)
          · by_cases h2 : i = cyclicSucc j
            · subst h2
              have heq := hinter_succ j
              rw [Set.inter_comm] at heq
              exact adj_of_edge (cyclicSucc j) (Or.inl rfl) heq
            · have hne_inter : (Set.range (φ i) ∩ Set.range (φ j)).Nonempty := ⟨φ i u, hu_in⟩
              have hcases : j = i ∨ j = cyclicSucc i ∨ i = cyclicSucc j ∨
                  j = cyclicSucc (cyclicSucc i) ∨ i = cyclicSucc (cyclicSucc j) := by
                obtain ⟨w, hw⟩ := hne_inter
                rw [hinter i j hij] at hw
                rcases hw with ⟨hwi | hwi, hwj | hwj⟩
                · rcases hs.consecutive i j hij ⟨w, hwi, hwj⟩ with c | c
                  · exact Or.inr (Or.inl c)
                  · exact Or.inr (Or.inr (Or.inl c))
                · by_cases hc : i = cyclicSucc j
                  · exact Or.inr (Or.inr (Or.inl hc))
                  · rcases hs.consecutive i (cyclicSucc j) hc ⟨w, hwi, hwj⟩ with c | c
                    · exact (hij (cyclicSucc_injective c.symm)).elim
                    · exact Or.inr (Or.inr (Or.inr (Or.inr c)))
                · by_cases hc : cyclicSucc i = j
                  · exact Or.inr (Or.inl hc.symm)
                  · rcases hs.consecutive (cyclicSucc i) j hc ⟨w, hwi, hwj⟩ with c | c
                    · exact Or.inr (Or.inr (Or.inr (Or.inl c)))
                    · exact (hij (cyclicSucc_injective c)).elim
                · have hc : cyclicSucc i ≠ cyclicSucc j := fun h' => hij (cyclicSucc_injective h')
                  rcases hs.consecutive (cyclicSucc i) (cyclicSucc j) hc ⟨w, hwi, hwj⟩ with c | c
                  · exact Or.inr (Or.inl (cyclicSucc_injective c))
                  · exact Or.inr (Or.inr (Or.inl (cyclicSucc_injective c)))
              rcases hcases with rfl | h' | h' | rfl | rfl
              · exact (hij rfl).elim
              · exact (h1 h').elim
              · exact (h2 h').elim
              · exact (hne (hsub_s2 i hu_in hv_in)).elim
              · rw [Set.inter_comm] at hu_in hv_in
                exact (hne (hsub_s2 j hu_in hv_in)).elim
      · rw [hsup, Subgraph.iSup_adj]
        exact ⟨i, (copySubgraph_adj_apply F (φ i) u v).mpr hadj⟩

/-- Constructive verification of `IsSCycleWith` for `(scycleBranchGraph F K ι hmono, ...)`,
applicable both for all `l ≥ 5` and for `l = 4` whenever one skeleton edge is vertex-disjoint
from all others. -/
theorem scycleBranch_isSCycleWith {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    (F : SimpleGraph W) {l : ℕ} (hl4 : 4 ≤ l)
    (ι₀ : W ↪o Af) (x y : Fin l → Af)
    (hxy : ∀ j : Fin l, x j < y j)
    (hxy_inj : ∀ i j : Fin l, x i = x j → y i = y j → i = j)
    (hconsec_A : ∀ i j : Fin l, i ≠ j →
      (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) →
      j = cyclicSucc i ∨ i = cyclicSucc j)
    (hdisj_A : 5 ≤ l ∨ ∃ k₀ : Fin l, ∀ j : Fin l, j ≠ k₀ →
      x k₀ ≠ x j ∧ x k₀ ≠ y j ∧ y k₀ ≠ x j ∧ y k₀ ≠ y j)
    (hS_range_ι₀ : ∀ j : Fin l, ∀ a ∈ ({x j, y j} : Set Af),
      a ∈ Set.range ι₀ ↔ j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩)
    (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (hι0 : ι ⟨0, by omega⟩ = ι₀)
    (hKi_img : ∀ i : Fin l, i ≠ ⟨0, by omega⟩ →
      ι i '' (K i : Set W) = {x i, y i, x (cyclicSucc i), y (cyclicSucc i)})
    (hedge_i : ∀ i : Fin l,
      (∃ g₁ : F.edgeSet, edgeMin g₁.1 ∈ K i ∧ edgeMax g₁.1 ∈ K i ∧
        ι i (edgeMin g₁.1) = x i ∧ ι i (edgeMax g₁.1) = y i) ∧
      (∃ g₂ : F.edgeSet, edgeMin g₂.1 ∈ K i ∧ edgeMax g₂.1 ∈ K i ∧
        ι i (edgeMin g₂.1) = x (cyclicSucc i) ∧ ι i (edgeMax g₂.1) = y (cyclicSucc i))) :
    let xV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (x j)
    let yV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (y j)
    have hxyV : ∀ j : Fin l, xV j ≠ yV j := fun j h => (hxy j).ne (extInl.injective h)
    IsSCycleWith (scycleBranchGraph F K ι hmono) F
      (skeletonOfPairs xV yV hxyV)
      (fun j => s(xV j, yV j))
      (scycleBranchCopy K ι hmono) := by
  intro xV yV hxyV
  let Vf := ExtVert Af (Fin l) W
  let eS : Fin l → Sym2 Vf := fun j => s(xV j, yV j)
  let S : Subgraph (⊤ : SimpleGraph Vf) := skeletonOfPairs xV yV hxyV
  let φ : Fin l → (W ↪o Vf) := scycleBranchCopy K ι hmono
  have hconsecV : ∀ i j : Fin l, i ≠ j → (∃ v : Vf, v ∈ eS i ∧ v ∈ eS j) →
      j = cyclicSucc i ∨ i = cyclicSucc j := by
    intro i j hij ⟨v, hvi, hvj⟩
    simp only [eS, xV, yV, Sym2.mem_iff] at hvi hvj
    apply hconsec_A i j hij
    rcases hvi with rfl | rfl <;> rcases hvj with h2 | h2
    · exact Or.inl (extInl.injective h2)
    · exact Or.inr (Or.inl (extInl.injective h2))
    · exact Or.inr (Or.inr (Or.inl (extInl.injective h2)))
    · exact Or.inr (Or.inr (Or.inr (extInl.injective h2)))
  have hSkel : IsSCycleSkeleton S eS :=
    { three_le := by omega
      mem_edgeSet := fun i => skeletonOfPairs_mem_edgeSet xV yV hxyV i
      edge_inj := by
        intro i j hij
        have hlt_i : xV i < yV i := (extInl : Af ↪o Vf).strictMono (hxy i)
        have hlt_j : xV j < yV j := (extInl : Af ↪o Vf).strictMono (hxy j)
        obtain ⟨hx_eq, hy_eq⟩ := sym2_eq_of_ordered_pair hlt_i hlt_j hij
        exact hxy_inj i j (extInl.injective hx_eq) (extInl.injective hy_eq)
      edge_surj := fun _ _ hadj => skeletonOfPairs_edge_surj xV yV hxyV hadj
      no_isolated := skeletonOfPairs_no_isolated xV yV hxyV
      consecutive := hconsecV
      at_most_two_edges := fun _ _ _ _ hij hjk hik hi hj hk =>
        IsSCycleSkeleton.at_most_two_edges_of_four_le hl4 hconsecV hij hjk hik hi hj hk }
  have hdisjV : 5 ≤ l ∨ ∃ k₀ : Fin l, ∀ j : Fin l, j ≠ k₀ → ∀ v : Vf, v ∈ eS k₀ → v ∉ eS j := by
    rcases hdisj_A with hl5 | ⟨k₀, hk₀⟩
    · exact Or.inl hl5
    · refine Or.inr ⟨k₀, fun j hj v hv₀ hvj => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hk₀ j hj
      simp only [eS, xV, yV, Sym2.mem_iff] at hv₀ hvj
      rcases hv₀ with rfl | rfl <;> rcases hvj with h | h
      · exact h1 (extInl.injective h)
      · exact h2 (extInl.injective h)
      · exact h3 (extInl.injective h)
      · exact h4 (extInl.injective h)
  have hφi_mem_eq : ∀ (i : Fin l) {w : W} (hw : w ∈ K i) {a : Af} (ha : ι i w = a),
      φ i w = extInl a := fun i _ hw _ ha =>
    (extCopyMap_of_mem (hmono i) hw).trans (congrArg extInl ha)
  have hedge : ∀ i j : Fin l,
      eS j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i := by
    intro i j
    refine ⟨fun hed => ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj, copySubgraph_adj] at hed
      obtain ⟨u, v, hu, hv, _⟩ := hed
      have huK : u ∈ K i := (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨x j, hu.symm⟩
      have hvK : v ∈ K i := (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨y j, hv.symm⟩
      have hιu : ι i u = x j := extInl.injective ((extCopyMap_of_mem (hmono i) huK).symm.trans hu)
      have hιv : ι i v = y j := extInl.injective ((extCopyMap_of_mem (hmono i) hvK).symm.trans hv)
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        rw [hι0] at hιu hιv
        rcases (hS_range_ι₀ j (x j) (Or.inl rfl)).mp ⟨u, hιu⟩ with h0 | h1
        · exact Or.inl h0
        · right; rw [h1]; apply Fin.ext; change 1 = (0 + 1) % l; rw [Nat.mod_eq_of_lt (by omega)]
      · have hxu : x j ∈ ι i '' (K i : Set W) := ⟨u, huK, hιu⟩
        have hyv : y j ∈ ι i '' (K i : Set W) := ⟨v, hvK, hιv⟩
        rw [hKi_img i hi0] at hxu hyv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxu hyv
        by_cases hji : j = i
        · exact Or.inl hji
        · by_cases hjs : j = cyclicSucc i
          · exact Or.inr hjs
          · exfalso
            have h_in_i : x j = x i ∨ x j = y i ∨ y j = x i ∨ y j = y i := by
              rcases hxu with hx | hx | hx | hx
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx)
              · rcases hyv with hy | hy | hy | hy
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact absurd (hxy_inj j (cyclicSucc i) hx hy) hjs
              · rcases hyv with hy | hy | hy | hy
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
                · have hlt := hxy j; rw [hx, hy] at hlt
                  exact absurd (hlt.trans (hxy (cyclicSucc i))) (lt_irrefl _)
                · exact absurd (hx.trans hy.symm) (hxy j).ne
            have h_in_si : x j = x (cyclicSucc i) ∨ x j = y (cyclicSucc i) ∨
                y j = x (cyclicSucc i) ∨ y j = y (cyclicSucc i) := by
              rcases hxu with hx | hx | hx | hx
              · rcases hyv with hy | hy | hy | hy
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact absurd (hxy_inj j i hx hy) hji
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
              · rcases hyv with hy | hy | hy | hy
                · have hlt := hxy j; rw [hx, hy] at hlt
                  exact absurd (hlt.trans (hxy i)) (lt_irrefl _)
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx)
            have h1 : i = cyclicSucc j :=
              (hconsec_A j i hji h_in_i).elim id fun h2 => absurd h2 hjs
            have h2 : j = cyclicSucc (cyclicSucc i) :=
              (hconsec_A j (cyclicSucc i) hjs h_in_si).elim
                (fun h => absurd (cyclicSucc_injective h.symm) hji) id
            have h3 : cyclicSucc (cyclicSucc (cyclicSucc j)) = j := by rw [← h1, ← h2]
            exact cyclicSucc_three_ne hl4 j h3
    · rintro (hj_eq | hj_eq)
      · rw [hj_eq]
        obtain ⟨g₁, ha, hb, hxa, hyb⟩ := (hedge_i i).1
        exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
          (edgeMin_adj_edgeMax g₁) (hφi_mem_eq i ha hxa) (hφi_mem_eq i hb hyb)
      · rw [hj_eq]
        obtain ⟨g₂, ha, hb, hxa, hyb⟩ := (hedge_i i).2
        exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
          (edgeMin_adj_edgeMax g₂) (hφi_mem_eq i ha hxa) (hφi_mem_eq i hb hyb)
  have hvs : ∀ i : Fin l,
      Set.range (φ i) ∩ S.verts = {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} := by
    intro i; ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨hvφ, hvS⟩
      obtain ⟨j, hjv⟩ := Set.mem_iUnion.mp (hSkel.no_isolated hvS)
      simp only [Set.mem_ofPred_eq, eS, xV, yV, Sym2.mem_iff] at hjv
      have hmem_case : ∀ {a : Af}, v = extInl a →
          (a = x j ∧ a ∈ ({x j, y j} : Set Af) ∨ a = y j ∧ a ∈ ({x j, y j} : Set Af)) →
          v ∈ eS i ∨ v ∈ eS (cyclicSucc i) := by
        intro a rfl ha_case
        have haK : a ∈ ι i '' (K i : Set W) := by
          obtain ⟨w, hw⟩ := hvφ
          have hwK : w ∈ K i := (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨a, hw.symm⟩
          exact ⟨w, hwK, extInl.injective ((extCopyMap_of_mem (hmono i) hwK).symm.trans hw)⟩
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          rw [hι0] at haK
          obtain ⟨w, _, hwa⟩ := haK
          have ha_mem : a ∈ ({x j, y j} : Set Af) := ha_case.elim And.right And.right
          rcases (hS_range_ι₀ j a ha_mem).mp ⟨w, hwa⟩ with h0 | h1
          · left; rw [← h0, Sym2.mem_iff]
            exact ha_case.elim (fun h => Or.inl (congrArg extInl h.1))
              (fun h => Or.inr (congrArg extInl h.1))
          · right
            have hs0 : cyclicSucc (⟨0, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by
              apply Fin.ext; change (0 + 1) % l = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [hs0, ← h1, Sym2.mem_iff]
            exact ha_case.elim (fun h => Or.inl (congrArg extInl h.1))
              (fun h => Or.inr (congrArg extInl h.1))
        · rw [hKi_img i hi0] at haK
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eS, xV, yV, Sym2.mem_iff] at haK ⊢
          rcases haK with h | h | h | h
          · exact Or.inl (Or.inl (congrArg extInl h))
          · exact Or.inl (Or.inr (congrArg extInl h))
          · exact Or.inr (Or.inl (congrArg extInl h))
          · exact Or.inr (Or.inr (congrArg extInl h))
      rcases hjv with rfl | rfl
      · exact hmem_case rfl (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact hmem_case rfl (Or.inr ⟨rfl, Or.inr rfl⟩)
    · intro hv
      have hv_in : ∀ k : Fin l, v ∈ eS k → k = i ∨ k = cyclicSucc i →
          v ∈ Set.range (φ i) ∧ v ∈ S.verts := by
        intro k hvk hk
        have hedS := hSkel.mem_edgeSet k
        have hedF := (hedge i k).mpr hk
        simp only [eS, xV, yV, Sym2.mem_iff] at hvk
        rcases hvk with rfl | rfl <;>
          rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hedS hedF
        · exact ⟨hedF.fst_mem, hedS.fst_mem⟩
        · exact ⟨hedF.snd_mem, hedS.snd_mem⟩
      exact hv.elim (fun h => hv_in i h (Or.inl rfl)) (fun h => hv_in (cyclicSucc i) h (Or.inr rfl))
  have hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} ∩
        {v : Vf | v ∈ eS j ∨ v ∈ eS (cyclicSucc j)} := by
    intro i j hij
    refine Set.Subset.antisymm ?_ fun v ⟨hvi, hvj⟩ =>
      ⟨((Set.ext_iff.mp (hvs i) v).mpr hvi).1, ((Set.ext_iff.mp (hvs j) v).mpr hvj).1⟩
    intro v ⟨hvi, hvj⟩
    have hv_in_range : v ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨hvi, hvj⟩
    dsimp only [φ, scycleBranchCopy] at hv_in_range
    rw [range_extCopyMap_inter hij] at hv_in_range
    obtain ⟨a, ⟨ha_i, ha_j⟩, rfl⟩ := hv_in_range
    have hvS : (extInl a : Vf) ∈ S.verts := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hij (h.trans hj0.symm)
        rw [hKi_img i hi0] at ha_i
        rcases ha_i with rfl | rfl | rfl | rfl
        · exact (hSkel.mem_edgeSet i).fst_mem
        · exact (hSkel.mem_edgeSet i).snd_mem
        · exact (hSkel.mem_edgeSet (cyclicSucc i)).fst_mem
        · exact (hSkel.mem_edgeSet (cyclicSucc i)).snd_mem
      · rw [hKi_img j hj0] at ha_j
        rcases ha_j with rfl | rfl | rfl | rfl
        · exact (hSkel.mem_edgeSet j).fst_mem
        · exact (hSkel.mem_edgeSet j).snd_mem
        · exact (hSkel.mem_edgeSet (cyclicSucc j)).fst_mem
        · exact (hSkel.mem_edgeSet (cyclicSucc j)).snd_mem
    exact ⟨(Set.ext_iff.mp (hvs i) (extInl a)).mp ⟨hvi, hvS⟩,
      (Set.ext_iff.mp (hvs j) (extInl a)).mp ⟨hvj, hvS⟩⟩
  exact isSCycleWith_of_four_le hl4 hdisjV hSkel rfl hedge hvs hinter

/-- General cyclic color-propagation chain along an `S`-cycle: if skeleton edge `0` is the image
of `f` in copy `0`, skeleton edge `1` is the image of `e_start` in copy `0`, and for every
`1 ≤ i < l` copy `i` maps some monochromatic pair of edges of copy `0` to skeleton edges `i` and
`cyclicSucc i`, then `e_start` and `f` have the same color in copy `0`. -/
theorem scycle_forcing_chain {W V C : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {x y : Fin l → V}
    {φ : Fin l → (W ↪o V)} (hl3 : 3 ≤ l)
    (hS : IsSCycleWith Z F S (fun j => s(x j, y j)) φ)
    {e_start f : F.edgeSet}
    {χ : Z.coe.edgeSet → C}
    (hhom : IsHomogeneous (copySet Z F (Set.range φ)) χ)
    (h0_f : Sym2.map (φ ⟨0, by omega⟩) f.1 = s(x ⟨0, by omega⟩, y ⟨0, by omega⟩))
    (h0_start : Sym2.map (φ ⟨0, by omega⟩) e_start.1 = s(x ⟨1, by omega⟩, y ⟨1, by omega⟩))
    (hstep : ∀ (i : Fin l), 1 ≤ i.1 →
      ∃ g₁ g₂ : F.edgeSet,
        χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge g₁) =
          χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge g₂) ∧
        Sym2.map (φ i) g₁.1 = s(x i, y i) ∧
        Sym2.map (φ i) g₂.1 = s(x (cyclicSucc i), y (cyclicSucc i))) :
    χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e_start) =
      χ ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge f) := by
  have he_adj : ∀ j : Fin l, Z.Adj (x j) (y j) := fun j =>
    (Subgraph.spanningCoe_le_of_le (hS.ind_copy j).copySubgraph_le)
      ((hS.edge_inter j j).mpr (Or.inl rfl))
  let c : Fin l → C := fun j =>
    χ ⟨s(⟨x j, (he_adj j).fst_mem⟩, ⟨y j, (he_adj j).snd_mem⟩), he_adj j⟩
  have hmap_eq : ∀ (i : Fin l) (g : F.edgeSet) (j : Fin l),
      Sym2.map (φ i) g.1 = s(x j, y j) →
      χ ((hS.ind_copy i).toOrderedIndCopy.mapEdge g) = c j := by
    intro i g j hmap
    dsimp only [c]
    congr 1; apply Subtype.ext
    rw [OrderedIndCopy.mapEdge_coe]
    rcases g with ⟨gp, _⟩
    induction gp using Sym2.ind with
    | _ a b =>
      change s(φ i a, φ i b) = s(x j, y j) at hmap
      rcases Sym2.eq_iff.mp hmap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
  have hstep_c : ∀ (i : Fin l), 1 ≤ i.1 → c i = c (cyclicSucc i) := by
    intro i hi1
    obtain ⟨g₁, g₂, heq0, hm1, hm2⟩ := hstep i hi1
    have heqi : χ ((hS.ind_copy i).toOrderedIndCopy.mapEdge g₁) =
        χ ((hS.ind_copy i).toOrderedIndCopy.mapEdge g₂) :=
      (hhom ((hS.ind_copy ⟨0, by omega⟩).toOrderedIndCopy) ⟨⟨0, by omega⟩, rfl⟩
        ((hS.ind_copy i).toOrderedIndCopy) ⟨i, rfl⟩ g₁ g₂).mp heq0
    rwa [hmap_eq i g₁ i hm1, hmap_eq i g₂ (cyclicSucc i) hm2] at heqi
  have hchain : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hml : m < l) → c ⟨1, by omega⟩ = c ⟨m, hml⟩ := by
    intro m hm1 hml
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; rfl
      · have hs_r : cyclicSucc (⟨r, by omega⟩ : Fin l) = ⟨r + 1, hml⟩ := by
          apply Fin.ext; change (r + 1) % l = r + 1; exact Nat.mod_eq_of_lt hml
        have hr1 : 1 ≤ r := by omega
        have hcr := hstep_c ⟨r, by omega⟩ hr1
        rw [hs_r] at hcr
        exact (ih hr1 (by omega)).trans hcr
  have hclast : c ⟨1, by omega⟩ = c ⟨l - 1, by omega⟩ := hchain (l - 1) (by omega) (by omega)
  have hsl : cyclicSucc (⟨l - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := by
    apply Fin.ext; change (l - 1 + 1) % l = 0
    rw [show l - 1 + 1 = l by omega, Nat.mod_self]
  have hc0 : c ⟨l - 1, by omega⟩ = c ⟨0, by omega⟩ := by
    have hl1 : 1 ≤ l - 1 := by omega
    have h := hstep_c ⟨l - 1, by omega⟩ hl1
    rwa [hsl] at h
  exact (hmap_eq ⟨0, by omega⟩ e_start ⟨1, by omega⟩ h0_start).trans
    (hclast.trans (hc0.trans (hmap_eq ⟨0, by omega⟩ f ⟨0, by omega⟩ h0_f).symm))

end SCycleBranch

end Papers.arxiv_2606_16955
