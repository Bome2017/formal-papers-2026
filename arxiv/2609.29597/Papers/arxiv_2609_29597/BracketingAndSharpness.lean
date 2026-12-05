module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29597.ChainNormalization
public import Papers.arxiv_2609_29597.CompositionClosure
public import Papers.arxiv_2609_29597.EventMergeCorrectness

/-!
# Bracketing Associativity, Route-Tree Exactness, and Sharpness Without Hypothesis `(H)`

Canonical-chain normal-form characterization of `composeChain`, full binary-bracketing tree
invariance and internal hypothesis `(H)` validity for temporal map sequences and DM-TDVRPTW route
leaves, concrete integer counterexamples demonstrating empty-domain failure and bracketing
non-associativity when domain hypothesis `(H)` is omitted, and double-tie corner exactness versus
naive pairwise diagonal interpolation under standard Lean axioms for Florian Rascoussier, Romain
Billot, Lina Fahed, and Christine Solnon, *KAYROS: An Anytime and Exact Solver for the
Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Canonical normal form of merged chains**:
  `normalizeChain_composeChain_eq_canonicalChain`, `normalizeChain_composeChain_congr`.
- **Temporal bracketing trees and DM-TDVRPTW route-tree exactness**:
  `Bracketing.map`, `Bracketing.AllInternalMeetDomainHyp`,
  `allInternalMeetDomainHyp_and_isAnchoredTemporal_of_leaves`,
  `allInternalMeetDomainHyp_and_isInnerTemporal_of_leaves`,
  `representsChain_evalChain_of_allInternalMeetDomainHyp`, `temporal_bracketing_spec`,
  `evalPFun_and_selectedFun_evalChain_eq_of_leaves_eq`,
  `representsChain_evalChain_routeLeaves`, `representsChain_evalChain_of_isFeasibleRoute`.
- **Sharpness without domain hypothesis `(H)`**:
  `noHypOuter`, `noHypInner`, `noHypInnerCanonical`, `noHypInnerRight`,
  `normalizeChain_noHypInner`, `selectedFun_noHypInner_eq_canonical`,
  `not_meetsDomainHyp_noHyp`, `comp_selectedFun_noHyp_eq_emptyPFun`,
  `composeChain_noHypOuter_noHypInnerCanonical`, `composeChain_noHypOuter_noHypInner`,
  `selectedFun_composeChain_noHyp_ne_comp`, `composeChain_noHyp_left_assoc`,
  `composeChain_noHyp_right_assoc`, `noHyp_bracketing_non_associative`.
- **Double-tie corner exactness**:
  `doubleTieOuter`, `doubleTieInner`, `doubleTieNaive`, `meetsDomainHyp_doubleTie`,
  `composeChain_doubleTie`, `representsChain_composeChain_doubleTie`,
  `evalTotal_doubleTie_exact_at_one`, `evalTotal_doubleTieNaive_at_one`,
  `evalTotal_doubleTie_ne_naive`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `theorem:merge` (`subsec:taxonomy`, `app:taxonomy-proofs`):
    `normalizeChain_composeChain_eq_canonicalChain`, `normalizeChain_composeChain_congr`.
  - `prop:temporal` (`subsec:taxonomy`, proof in `app:taxonomy-proofs`):
    `Bracketing.map`, `Bracketing.AllInternalMeetDomainHyp`,
    `allInternalMeetDomainHyp_and_isAnchoredTemporal_of_leaves`,
    `allInternalMeetDomainHyp_and_isInnerTemporal_of_leaves`,
    `representsChain_evalChain_of_allInternalMeetDomainHyp`, `temporal_bracketing_spec`,
    `evalPFun_and_selectedFun_evalChain_eq_of_leaves_eq`.
  - `prop:taxonomy` (`subsec:taxonomy`, proof in `app:taxonomy-proofs`):
    `representsChain_evalChain_routeLeaves`, `representsChain_evalChain_of_isFeasibleRoute`.
  - Paragraph *What fails without (H)* (`app:taxonomy-proofs`):
    `noHypOuter`, `noHypInner`, `noHypInnerCanonical`, `noHypInnerRight`,
    `not_meetsDomainHyp_noHyp`, `comp_selectedFun_noHyp_eq_emptyPFun`,
    `composeChain_noHypOuter_noHypInnerCanonical`, `composeChain_noHypOuter_noHypInner`,
    `selectedFun_composeChain_noHyp_ne_comp`, `composeChain_noHyp_left_assoc`,
    `composeChain_noHyp_right_assoc`, `noHyp_bracketing_non_associative`.
  - `subsec:composition` and *Two remarks on the shipped merge* (`app:taxonomy-exactness`):
    `doubleTieOuter`, `doubleTieInner`, `doubleTieNaive`, `meetsDomainHyp_doubleTie`,
    `composeChain_doubleTie`, `representsChain_composeChain_doubleTie`,
    `evalTotal_doubleTie_exact_at_one`, `evalTotal_doubleTieNaive_at_one`,
    `evalTotal_doubleTie_ne_naive`.
-/

public section

open Set

namespace Papers.arxiv_2609_29597

/-! ### 1. Canonical Normal Form of Merged Chains -/

/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`), normalizing `composeChain βf βg` for any
chains `βf` representing `f` and `βg` representing `g` yields `canonicalChain (f.comp g)`. -/
theorem normalizeChain_composeChain_eq_canonicalChain {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hH : MeetsDomainHyp f g) (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g) :
    normalizeChain (composeChain βf βg) = canonicalChain (f.comp g) := by
  obtain ⟨hch, hsel⟩ := representsChain_iff.1 (representsChain_composeChain hH hβf hβg)
  rw [normalizeChain_eq_canonicalChain hch, hsel]

/-- Representation invariance up to normalization under `(H)`: any two pairs of chains representing
the same `f` and `g` merge to chains having the exact same canonical normal form. -/
theorem normalizeChain_composeChain_congr {f g : ℝ →. ℝ} {βf₁ βf₂ βg₁ βg₂ : List (ℝ × ℝ)}
    (hH : MeetsDomainHyp f g)
    (hf₁ : RepresentsChain βf₁ f) (hf₂ : RepresentsChain βf₂ f)
    (hg₁ : RepresentsChain βg₁ g) (hg₂ : RepresentsChain βg₂ g) :
    normalizeChain (composeChain βf₁ βg₁) = normalizeChain (composeChain βf₂ βg₂) := by
  rw [normalizeChain_composeChain_eq_canonicalChain hH hf₁ hg₁,
    normalizeChain_composeChain_eq_canonicalChain hH hf₂ hg₂]

/-! ### 2. Temporal Bracketing Trees, Associativity, and DM-TDVRPTW Route Trees -/

/-- Functorial map of a function `φ : α → β` over the leaves of a binary `Bracketing` tree. -/
def Bracketing.map {α β : Type*} (φ : α → β) : Bracketing α → Bracketing β
  | .leaf x => .leaf (φ x)
  | .node o i => .node (o.map φ) (i.map φ)

@[simp, grind =]
theorem Bracketing.map_leaf {α β : Type*} (φ : α → β) (x : α) :
    (Bracketing.leaf x).map φ = .leaf (φ x) := by rfl

@[simp, grind =]
theorem Bracketing.map_node {α β : Type*} (φ : α → β) (o i : Bracketing α) :
    (Bracketing.node o i).map φ = .node (o.map φ) (i.map φ) := by rfl

@[simp, grind =]
theorem Bracketing.leaves_map {α β : Type*} (φ : α → β) (T : Bracketing α) :
    (T.map φ).leaves = T.leaves.map φ := by
  induction T with
  | leaf x => simp [Bracketing.map_leaf, Bracketing.leaves_leaf]
  | node o i ih_o ih_i => simp [Bracketing.map_node, Bracketing.leaves_node, ih_o, ih_i]

/-- Recursive predicate asserting that every internal composition node `.node o i` of a partial
function bracketing satisfies `MeetsDomainHyp o.evalPFun i.evalPFun`. -/
def Bracketing.AllInternalMeetDomainHyp : Bracketing (ℝ →. ℝ) → Prop
  | .leaf _ => True
  | .node o i =>
    MeetsDomainHyp o.evalPFun i.evalPFun ∧ o.AllInternalMeetDomainHyp ∧ i.AllInternalMeetDomainHyp

@[simp, grind =]
theorem Bracketing.allInternalMeetDomainHyp_leaf (f : ℝ →. ℝ) :
    (Bracketing.leaf f).AllInternalMeetDomainHyp = True := by rfl

@[simp, grind =]
theorem Bracketing.allInternalMeetDomainHyp_node (o i : Bracketing (ℝ →. ℝ)) :
    (Bracketing.node o i).AllInternalMeetDomainHyp =
      (MeetsDomainHyp o.evalPFun i.evalPFun ∧
        o.AllInternalMeetDomainHyp ∧ i.AllInternalMeetDomainHyp) := by rfl

/-- If every leaf of `B : Bracketing (ℝ →. ℝ)` belongs to `IsAnchoredTemporal a`, then every
internal node satisfies `MeetsDomainHyp` and `B.evalPFun` belongs to `IsAnchoredTemporal a`. -/
theorem allInternalMeetDomainHyp_and_isAnchoredTemporal_of_leaves {a : ℝ}
    {B : Bracketing (ℝ →. ℝ)} (hanc : ∀ f ∈ B.leaves, IsAnchoredTemporal a f) :
    B.AllInternalMeetDomainHyp ∧ IsAnchoredTemporal a B.evalPFun := by
  induction B with
  | leaf f =>
    rw [Bracketing.leaves_leaf] at hanc
    exact ⟨trivial, hanc f List.mem_cons_self⟩
  | node o i ih_o ih_i =>
    rw [Bracketing.leaves_node] at hanc
    obtain ⟨hoH, ho_anc⟩ := ih_o fun f hf ↦ hanc f (List.mem_append_right _ hf)
    obtain ⟨hiH, hi_anc⟩ := ih_i fun f hf ↦ hanc f (List.mem_append_left _ hf)
    rw [Bracketing.allInternalMeetDomainHyp_node, Bracketing.evalPFun_node]
    exact ⟨⟨meetsDomainHyp_of_isOuterTemporal_isInnerTemporal
        (isAnchoredTemporal_iff.1 ho_anc).1 (isAnchoredTemporal_iff.1 hi_anc).2, hoH, hiH⟩,
      isAnchoredTemporal_comp ho_anc hi_anc⟩

/-- If the inner-to-outer leaf list of `B : Bracketing (ℝ →. ℝ)` is `f₁ :: fs` with
`IsInnerTemporal a f₁` and `IsAnchoredTemporal a` for all `f ∈ fs`, then every internal node
satisfies `MeetsDomainHyp` and `B.evalPFun` belongs to `IsInnerTemporal a`. -/
theorem allInternalMeetDomainHyp_and_isInnerTemporal_of_leaves {a : ℝ}
    {B : Bracketing (ℝ →. ℝ)} {f₁ : ℝ →. ℝ} {fs : List (ℝ →. ℝ)}
    (hleaves : B.leaves = f₁ :: fs) (hf₁ : IsInnerTemporal a f₁)
    (hfs : ∀ f ∈ fs, IsAnchoredTemporal a f) :
    B.AllInternalMeetDomainHyp ∧ IsInnerTemporal a B.evalPFun := by
  induction B generalizing fs with
  | leaf g =>
    rw [Bracketing.leaves_leaf, List.cons.injEq] at hleaves
    rw [Bracketing.allInternalMeetDomainHyp_leaf, Bracketing.evalPFun_leaf, hleaves.1]
    exact ⟨trivial, hf₁⟩
  | node o i ih_o ih_i =>
    obtain ⟨g₁, gs, hi_eq⟩ := List.exists_cons_of_ne_nil i.leaves_ne_nil
    rw [Bracketing.leaves_node, hi_eq, List.cons_append, List.cons.injEq] at hleaves
    obtain ⟨rfl, hgs_app⟩ := hleaves
    obtain ⟨hiH, hi_in⟩ := ih_i hi_eq fun f hf ↦ hfs f (hgs_app ▸ List.mem_append_left _ hf)
    obtain ⟨hoH, ho_anc⟩ := allInternalMeetDomainHyp_and_isAnchoredTemporal_of_leaves
      (B := o) fun f hf ↦ hfs f (hgs_app ▸ List.mem_append_right _ hf)
    rw [Bracketing.allInternalMeetDomainHyp_node, Bracketing.evalPFun_node]
    exact ⟨⟨meetsDomainHyp_of_isOuterTemporal_isInnerTemporal
        (isAnchoredTemporal_iff.1 ho_anc).1 hi_in, hoH, hiH⟩,
      isInnerTemporal_comp_of_isOuterTemporal (isAnchoredTemporal_iff.1 ho_anc).1 hi_in⟩

/-- Evaluating `composeChain` along any chain bracketing `T` whose leaves are breakpoint chains and
whose mapped function tree satisfies `AllInternalMeetDomainHyp` yields a breakpoint chain
representing `(T.map selectedFun).evalPFun`. -/
theorem representsChain_evalChain_of_allInternalMeetDomainHyp {T : Bracketing (List (ℝ × ℝ))}
    (hchains : ∀ β ∈ T.leaves, IsBreakpointChain β)
    (hH : (T.map selectedFun).AllInternalMeetDomainHyp) :
    RepresentsChain T.evalChain (T.map selectedFun).evalPFun := by
  induction T with
  | leaf β =>
    rw [Bracketing.leaves_leaf] at hchains
    rw [Bracketing.evalChain_leaf, Bracketing.map_leaf, Bracketing.evalPFun_leaf,
      representsChain_iff]
    exact ⟨hchains β List.mem_cons_self, rfl⟩
  | node o i ih_o ih_i =>
    rw [Bracketing.leaves_node] at hchains
    rw [Bracketing.map_node, Bracketing.allInternalMeetDomainHyp_node] at hH
    rw [Bracketing.evalChain_node, Bracketing.map_node, Bracketing.evalPFun_node]
    exact representsChain_composeChain hH.1
      (ih_o (fun β hβ ↦ hchains β (List.mem_append_right _ hβ)) hH.2.1)
      (ih_i (fun β hβ ↦ hchains β (List.mem_append_left _ hβ)) hH.2.2)

private lemma forall₂_representsChain_props {βs : List (List (ℝ × ℝ))} {fs : List (ℝ →. ℝ)}
    (hrep : List.Forall₂ RepresentsChain βs fs) :
    (∀ β ∈ βs, IsBreakpointChain β) ∧ βs.map selectedFun = fs := by
  induction hrep with
  | nil => exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | cons h hd_tl ih =>
    obtain ⟨hβ, hsel⟩ := representsChain_iff.1 h
    refine ⟨fun γ hγ ↦ ?_, by simp [hsel, ih.2]⟩
    rcases List.mem_cons.1 hγ with rfl | hmem
    · exact hβ
    · exact ih.1 γ hmem

/-- Full temporal bracketing specification: for any chain bracketing `T` whose inner-to-outer leaves
represent `f₁ :: fs` with `IsInnerTemporal a f₁` and `IsAnchoredTemporal a` for all `f ∈ fs`, every
internal node satisfies `MeetsDomainHyp`, `(T.map selectedFun).evalPFun` belongs to
`IsInnerTemporal a` and equals the left fold of `f₁ :: fs`, and `T.evalChain` represents it. -/
theorem temporal_bracketing_spec {a : ℝ} {f₁ : ℝ →. ℝ} {fs : List (ℝ →. ℝ)}
    {T : Bracketing (List (ℝ × ℝ))} (hf₁ : IsInnerTemporal a f₁)
    (hfs : ∀ f ∈ fs, IsAnchoredTemporal a f)
    (hrep : List.Forall₂ RepresentsChain T.leaves (f₁ :: fs)) :
    (T.map selectedFun).AllInternalMeetDomainHyp ∧
      IsInnerTemporal a (T.map selectedFun).evalPFun ∧
      (T.map selectedFun).evalPFun = (f₁ :: fs).foldl (fun acc f ↦ f.comp acc) (PFun.id ℝ) ∧
      RepresentsChain T.evalChain (T.map selectedFun).evalPFun ∧
      normalizeChain T.evalChain = canonicalChain (T.map selectedFun).evalPFun := by
  obtain ⟨hchains, hmap_eq⟩ := forall₂_representsChain_props hrep
  have hleaves : (T.map selectedFun).leaves = f₁ :: fs := by
    rw [Bracketing.leaves_map, hmap_eq]
  obtain ⟨hH, hin⟩ := allInternalMeetDomainHyp_and_isInnerTemporal_of_leaves hleaves hf₁ hfs
  have hT_rep := representsChain_evalChain_of_allInternalMeetDomainHyp hchains hH
  obtain ⟨hT_ch, hT_sel⟩ := representsChain_iff.1 hT_rep
  refine ⟨hH, hin, ?_, hT_rep, by rw [normalizeChain_eq_canonicalChain hT_ch, hT_sel]⟩
  rw [(T.map selectedFun).evalPFun_eq_foldl, hleaves]

/-- Associativity across arbitrary bracketings `T₁, T₂` representing the same temporal leaf sequence
`f₁ :: fs`: both evaluate to the same partial function, select the same partial function on
`evalChain`, and normalize to the same canonical chain. -/
theorem evalPFun_and_selectedFun_evalChain_eq_of_forall₂ {a : ℝ} {f₁ : ℝ →. ℝ}
    {fs : List (ℝ →. ℝ)} {T₁ T₂ : Bracketing (List (ℝ × ℝ))}
    (hf₁ : IsInnerTemporal a f₁) (hfs : ∀ f ∈ fs, IsAnchoredTemporal a f)
    (hrep₁ : List.Forall₂ RepresentsChain T₁.leaves (f₁ :: fs))
    (hrep₂ : List.Forall₂ RepresentsChain T₂.leaves (f₁ :: fs)) :
    (T₁.map selectedFun).evalPFun = (T₂.map selectedFun).evalPFun ∧
      selectedFun T₁.evalChain = selectedFun T₂.evalChain ∧
      normalizeChain T₁.evalChain = normalizeChain T₂.evalChain := by
  obtain ⟨_, _, hfold₁, hrc₁, hnorm₁⟩ := temporal_bracketing_spec hf₁ hfs hrep₁
  obtain ⟨_, _, hfold₂, hrc₂, hnorm₂⟩ := temporal_bracketing_spec hf₁ hfs hrep₂
  have heval : (T₁.map selectedFun).evalPFun = (T₂.map selectedFun).evalPFun :=
    hfold₁.trans hfold₂.symm
  exact ⟨heval,
    (representsChain_iff.1 hrc₁).2.trans (heval.trans (representsChain_iff.1 hrc₂).2.symm),
    hnorm₁.trans (heval ▸ hnorm₂.symm)⟩

/-- Re-bracketing invariance for two chain bracketings `T₁, T₂` with the same leaf list
`T₁.leaves = T₂.leaves` representing a temporal sequence `f₁ :: fs`. -/
theorem evalPFun_and_selectedFun_evalChain_eq_of_leaves_eq {a : ℝ} {f₁ : ℝ →. ℝ}
    {fs : List (ℝ →. ℝ)} {T₁ T₂ : Bracketing (List (ℝ × ℝ))}
    (hf₁ : IsInnerTemporal a f₁) (hfs : ∀ f ∈ fs, IsAnchoredTemporal a f)
    (hrep₁ : List.Forall₂ RepresentsChain T₁.leaves (f₁ :: fs))
    (hleaves : T₁.leaves = T₂.leaves) :
    (T₁.map selectedFun).evalPFun = (T₂.map selectedFun).evalPFun ∧
      selectedFun T₁.evalChain = selectedFun T₂.evalChain ∧
      normalizeChain T₁.evalChain = normalizeChain T₂.evalChain :=
  evalPFun_and_selectedFun_evalChain_eq_of_forall₂ hf₁ hfs hrep₁ (hleaves ▸ hrep₁)

/-- DM-TDVRPTW route-tree exactness: for any well-posed instance `I`, any customer sequence `rC`
forming a valid arc-chain `RouteVertices rC`, and any chain bracketing `T` whose leaves represent
`I.routeLeaves rC` in order, every internal node satisfies `MeetsDomainHyp`, `T.evalChain`
represents `I.routeRTF rC`, and the one-pass chain readings match `I.routeMinDuration rC` and
`I.routeDispatchTime rC`. -/
theorem representsChain_evalChain_routeLeaves {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {rC : List C}
    (hchain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {T : Bracketing (List (ℝ × ℝ))}
    (hrep : List.Forall₂ RepresentsChain T.leaves (I.routeLeaves rC)) :
    (T.map selectedFun).AllInternalMeetDomainHyp ∧
      (T.map selectedFun).evalPFun = I.routeRTF rC ∧
      RepresentsChain T.evalChain (I.routeRTF rC) ∧
      chainMinDuration T.evalChain = I.routeMinDuration rC ∧
      chainDispatchTime T.evalChain = I.routeDispatchTime rC := by
  obtain ⟨_, hl0, hlk⟩ := isInnerTemporal_routeRTF_and_routeLeaves I hI hchain
  have hrl_cons : I.routeLeaves rC =
      I.routeLeaf rC 0 :: (List.range rC.length).map (fun j ↦ I.routeLeaf rC (j + 1)) := by
    rw [RoutingInstance.routeLeaves_def, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  have hfs : ∀ f ∈ (List.range rC.length).map (fun j ↦ I.routeLeaf rC (j + 1)),
      IsAnchoredTemporal I.arcLower f := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hj_lt : j < rC.length := List.mem_range.1 hj
    exact hlk (j + 1) (by omega) (by omega)
  obtain ⟨hH, _, hfold, hT_rep, _⟩ :=
    temporal_bracketing_spec hl0 hfs (hrl_cons ▸ hrep)
  have heval : (T.map selectedFun).evalPFun = I.routeRTF rC := by
    rw [hfold, ← hrl_cons, I.foldl_routeLeaves_eq_routeRTF rC]
  have hT_rtf : RepresentsChain T.evalChain (I.routeRTF rC) := heval ▸ hT_rep
  have hmin : chainMinDuration T.evalChain = I.routeMinDuration rC := by
    rw [← minDurationPFun_eq_chainMinDuration hT_rtf, minDurationPFun_def,
      RoutingInstance.routeMinDuration_def, RoutingInstance.routeRDF_def]
  have hdisp : chainDispatchTime T.evalChain = I.routeDispatchTime rC := by
    rw [← dispatchTimePFun_eq_chainDispatchTime hT_rtf, dispatchTimePFun_def,
      RoutingInstance.routeDispatchTime_def, RoutingInstance.routeRDF_def]
  exact ⟨hH, heval, hT_rtf, hmin, hdisp⟩

/-- Specialization of `representsChain_evalChain_routeLeaves` to any feasible route `rC` (`rC ≠ []`,
valid elementary arc-chain, capacity-feasible, and non-empty `I.routeRTF rC` domain), showing also
that `T.evalChain ≠ []`. -/
theorem representsChain_evalChain_of_isFeasibleRoute {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {rC : List C} (hr : I.IsFeasibleRoute rC)
    {T : Bracketing (List (ℝ × ℝ))}
    (hrep : List.Forall₂ RepresentsChain T.leaves (I.routeLeaves rC)) :
    T.evalChain ≠ [] ∧
      (T.map selectedFun).AllInternalMeetDomainHyp ∧
      RepresentsChain T.evalChain (I.routeRTF rC) ∧
      chainMinDuration T.evalChain = I.routeMinDuration rC ∧
      chainDispatchTime T.evalChain = I.routeDispatchTime rC := by
  obtain ⟨_, hpath⟩ := I.isFeasibleRoute_iff.1 hr
  obtain ⟨_, hchain, _, _, hdom_ne⟩ := I.isFeasiblePath_iff.1 hpath
  obtain ⟨hH, _, hT_rtf, hmin, hdisp⟩ :=
    representsChain_evalChain_routeLeaves I hI hchain hrep
  have hne : T.evalChain ≠ [] := fun hnil ↦ by
    have hempty : I.routeRTF rC = emptyPFun := representsChain_nil_iff.1 (hnil ▸ hT_rtf)
    rw [← RoutingInstance.routeRTF_def] at hdom_ne
    exact hdom_ne.ne_empty (hempty ▸ dom_emptyPFun)
  exact ⟨hne, hH, hT_rtf, hmin, hdisp⟩

/-! ### 3. Private Concrete-Chain and Single-Event Merge Helpers -/

private lemma dom_res_eq (f : ℝ → ℝ) (S : Set ℝ) : (PFun.res f S).Dom = S :=
  PFun.dom_restrict S.subset_univ

private lemma composeChain_eq_emit_of_lo_eq_hi {βf βg : List (ℝ × ℝ)}
    (hβf : IsBreakpointChain βf) (hf_ne : βf ≠ [])
    (hβg : IsBreakpointChain βg) (hg_ne : βg ≠ []) {v : ℝ}
    (hlo : max (βf.head hf_ne).1 (βg.head hg_ne).2 = v)
    (hhi : min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 = v) :
    let i₀ := advanceWhile (fun p ↦ p.1 < v) βf 0
    let j₀ := advanceWhile (fun p ↦ p.2 < v) βg 0
    let i₁ := advanceWhile (fun p ↦ p.1 = v) βf i₀
    let j₁ := advanceWhile (fun p ↦ p.2 = v) βg j₀
    composeChain βf βg =
      (MergeEvent.mk v (extractAxisSlice Prod.snd linearInterp βf v i₀ i₁)
        (extractAxisSlice Prod.fst ordinateInterp βg v j₀ j₁)).emit [] := by
  have hle : max (βf.head hf_ne).1 (βg.head hg_ne).2 ≤
      min (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 := by rw [hlo, hhi]
  rw [composeChain_eq_foldl_composeEvents, composeEvents_eq_composeRun_of_le hf_ne hg_ne hle]
  dsimp only
  rw [hlo, hhi]
  set i₀ := advanceWhile (fun p ↦ p.1 < v) βf 0
  set j₀ := advanceWhile (fun p ↦ p.2 < v) βg 0
  have hguard : (∃ hf : i₀ < βf.length, (βf[i₀]'hf).1 ≤ v) ∨
      (∃ hg : j₀ < βg.length, (βg[j₀]'hg).2 ≤ v) := by
    rcases min_choice (βf.getLast hf_ne).1 (βg.getLast hg_ne).2 with hmin | hmin
    · have hlast_v : (βf.getLast hf_ne).1 = v := hmin.symm.trans hhi
      have hlen_pos : 0 < βf.length := List.length_pos_of_ne_nil hf_ne
      have hn : βf.length - 1 < βf.length := by omega
      have hn_eq : βf[βf.length - 1]'hn = βf.getLast hf_ne := (List.getLast_eq_getElem hf_ne).symm
      have hi₀_lt : i₀ < βf.length := not_le.1 fun hge ↦ by
        have hlt := (prop_of_lt_advanceWhile (P := fun p ↦ p.1 < v) (β := βf)
          (Nat.zero_le (βf.length - 1)) (by omega)).2
        exact hlt.ne (congrArg Prod.fst hn_eq |>.trans hlast_v)
      refine Or.inl ⟨hi₀_lt, ?_⟩
      exact (pairwise_getElem_le_of_chain hβf hi₀_lt hn (by omega)).1.trans
        (by rw [hn_eq, hlast_v])
    · have hlast_v : (βg.getLast hg_ne).2 = v := hmin.symm.trans hhi
      have hlen_pos : 0 < βg.length := List.length_pos_of_ne_nil hg_ne
      have hn : βg.length - 1 < βg.length := by omega
      have hn_eq : βg[βg.length - 1]'hn = βg.getLast hg_ne := (List.getLast_eq_getElem hg_ne).symm
      have hj₀_lt : j₀ < βg.length := not_le.1 fun hge ↦ by
        have hlt := (prop_of_lt_advanceWhile (P := fun p ↦ p.2 < v) (β := βg)
          (Nat.zero_le (βg.length - 1)) (by omega)).2
        exact hlt.ne (congrArg Prod.snd hn_eq |>.trans hlast_v)
      refine Or.inr ⟨hj₀_lt, ?_⟩
      exact (pairwise_getElem_le_of_chain hβg hj₀_lt hn (by omega)).2.trans
        (by rw [hn_eq, hlast_v])
  have hev : chooseEventVal βf βg v i₀ j₀ = v := by
    obtain ⟨hev_le, _, _, hhit⟩ := chooseEventVal_spec hguard
    rcases hhit with ⟨hf, hfeq⟩ | ⟨hg, hgeq⟩
    · exact le_antisymm hev_le (hfeq ▸ not_lt.1 (not_prop_advanceWhile hf))
    · exact le_antisymm hev_le (hgeq ▸ not_lt.1 (not_prop_advanceWhile hg))
  set i₁ := advanceWhile (fun p ↦ p.1 = v) βf i₀
  set j₁ := advanceWhile (fun p ↦ p.2 = v) βg j₀
  have hstep : nextMergeStep βf βg v i₀ j₀ =
      (⟨v, extractAxisSlice Prod.snd linearInterp βf v i₀ i₁,
        extractAxisSlice Prod.fst ordinateInterp βg v j₀ j₁⟩, i₁, j₁) := by
    rw [nextMergeStep_def]; dsimp only; simp only [hev, i₁, j₁]
  have hstop : ¬ ((∃ hf : i₁ < βf.length, (βf[i₁]'hf).1 ≤ v) ∨
      (∃ hg : j₁ < βg.length, (βg[j₁]'hg).2 ≤ v)) := by
    rintro (⟨hf₁, hfle⟩ | ⟨hg₁, hgle⟩)
    · have hi₀_le : i₀ ≤ i₁ := le_advanceWhile _ βf i₀
      have hf₀ : i₀ < βf.length := lt_of_le_of_lt hi₀_le hf₁
      have hv_le : v ≤ (βf[i₁]'hf₁).1 :=
        (not_lt.1 (not_prop_advanceWhile hf₀)).trans
          (pairwise_getElem_le_of_chain hβf hf₀ hf₁ hi₀_le).1
      exact not_prop_advanceWhile hf₁ (le_antisymm hfle hv_le)
    · have hj₀_le : j₀ ≤ j₁ := le_advanceWhile _ βg j₀
      have hg₀ : j₀ < βg.length := lt_of_le_of_lt hj₀_le hg₁
      have hv_le : v ≤ (βg[j₁]'hg₁).2 :=
        (not_lt.1 (not_prop_advanceWhile hg₀)).trans
          (pairwise_getElem_le_of_chain hβg hg₀ hg₁ hj₀_le).2
      exact not_prop_advanceWhile hg₁ (le_antisymm hgle hv_le)
  rw [composeRun_step hguard, hstep]
  dsimp only
  rw [composeRun_stop hstop, List.foldl_cons, List.foldl_nil]

private lemma isBreakpointChain_pair_of_lt {p q : ℝ × ℝ}
    (h1 : p.1 ≤ q.1) (h2 : p.2 ≤ q.2) (hne : p.1 < q.1 ∨ p.2 < q.2) :
    IsBreakpointChain [p, q] :=
  isBreakpointChain_iff.2 (List.isChain_pair.2 ⟨h1, h2, fun heq ↦ by
    rcases hne with h | h
    · exact h.ne (congrArg Prod.fst heq)
    · exact h.ne (congrArg Prod.snd heq)⟩)

private lemma isBreakpointChain_triple_of_lt {p q r : ℝ × ℝ}
    (hpq1 : p.1 ≤ q.1) (hpq2 : p.2 ≤ q.2) (hpq_ne : p.1 < q.1 ∨ p.2 < q.2)
    (hqr1 : q.1 ≤ r.1) (hqr2 : q.2 ≤ r.2) (hqr_ne : q.1 < r.1 ∨ q.2 < r.2) :
    IsBreakpointChain [p, q, r] :=
  isBreakpointChain_iff.2 (List.isChain_cons_cons.2
    ⟨⟨hpq1, hpq2, fun heq ↦ by
        rcases hpq_ne with h | h
        · exact h.ne (congrArg Prod.fst heq)
        · exact h.ne (congrArg Prod.snd heq)⟩,
      isBreakpointChain_iff.1 (isBreakpointChain_pair_of_lt hqr1 hqr2 hqr_ne)⟩)

private lemma selectedFun_pair_eq_res {p q : ℝ × ℝ} (hlt : p.1 < q.1) (hle : p.2 ≤ q.2) :
    selectedFun [p, q] = PFun.res (linearInterp p q) (Set.Icc p.1 q.1) := by
  have hch := isBreakpointChain_pair_of_lt hlt.le hle (Or.inl hlt)
  have hdom : (selectedFun [p, q]).Dom = (PFun.res (linearInterp p q) (Set.Icc p.1 q.1)).Dom := by
    rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _), dom_res_eq]; rfl
  refine ext_dom_evalTotal.2 ⟨hdom, fun t ht ↦ ?_⟩
  rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)] at ht
  change t ∈ Set.Icc p.1 q.1 at ht
  rw [evalTotal_res ht]
  rcases eq_or_lt_of_le ht.1 with rfl | hpt
  · have hhead := evalTotal_selectedFun_head hch (List.cons_ne_nil _ _)
    simp only [List.head_cons] at hhead
    rw [hhead, linearInterp_self_left]
  · rcases eq_or_lt_of_le ht.2 with rfl | htq
    · rw [evalTotal_selectedFun_at_first hch (β₁ := [p]) (β₂ := []) rfl
        (fun a ha ↦ by simp only [List.mem_singleton.1 ha, hlt]),
        linearInterp_self_right hlt.ne]
    · exact evalTotal_selectedFun_between hch (β₁ := []) (β₂ := []) rfl ⟨hpt, htq⟩

private lemma selectedFun_triple_trailing_vertical {p q r : ℝ × ℝ}
    (hpq1 : p.1 < q.1) (hpq2 : p.2 ≤ q.2) (hqr1 : q.1 = r.1) (hqr2 : q.2 < r.2) :
    selectedFun [p, q, r] = selectedFun [p, q] := by
  have hch3 := isBreakpointChain_triple_of_lt hpq1.le hpq2 (Or.inl hpq1)
    hqr1.le hqr2.le (Or.inr hqr2)
  have hch2 := isBreakpointChain_pair_of_lt hpq1.le hpq2 (Or.inl hpq1)
  have hdom : (selectedFun [p, q, r]).Dom = (selectedFun [p, q]).Dom := by
    rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _),
      dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)]
    simp [hqr1]
  refine ext_dom_evalTotal.2 ⟨hdom, fun t ht ↦ ?_⟩
  rw [hdom, dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)] at ht
  change t ∈ Set.Icc p.1 q.1 at ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpt
  · exact (evalTotal_selectedFun_head hch3 (List.cons_ne_nil _ _)).trans
      (evalTotal_selectedFun_head hch2 (List.cons_ne_nil _ _)).symm
  · rcases eq_or_lt_of_le ht.2 with rfl | htq
    · have h1 := evalTotal_selectedFun_at_first hch3 (β₁ := [p]) (β₂ := [r]) rfl
        (fun a ha ↦ by simp only [List.mem_singleton.1 ha, hpq1])
      have h2 := evalTotal_selectedFun_at_first hch2 (β₁ := [p]) (β₂ := []) rfl
        (fun a ha ↦ by simp only [List.mem_singleton.1 ha, hpq1])
      exact h1.trans h2.symm
    · rw [evalTotal_selectedFun_between hch3 (β₁ := []) (β₂ := [r]) rfl ⟨hpt, htq⟩,
        evalTotal_selectedFun_between hch2 (β₁ := []) (β₂ := []) rfl ⟨hpt, htq⟩]

private lemma emit_singleton_singleton (ev y t : ℝ) :
    (MergeEvent.mk ev [y] [t]).emit [] = [(t, y)] := by
  rw [MergeEvent.emit_def]; simp

private lemma emit_singleton_pair (ev y t₁ t₂ : ℝ) (ht : t₁ ≠ t₂) :
    (MergeEvent.mk ev [y] [t₁, t₂]).emit [] = [(t₁, y), (t₂, y)] := by
  rw [MergeEvent.emit_def]
  simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, and_self, ↓reduceDIte, List.head_cons,
    List.getLast_cons, List.getLast_singleton, List.foldl_cons, List.foldl_nil, List.tail_cons,
    emitPoint_nil]
  rw [emitPoint_of_getLast_ne (List.cons_ne_nil _ _) (by simp [ht])]; rfl

private lemma emit_pair_pair (ev y₁ y₂ t₁ t₂ : ℝ) (ht : t₁ ≠ t₂) (hy : y₁ ≠ y₂) :
    (MergeEvent.mk ev [y₁, y₂] [t₁, t₂]).emit [] = [(t₁, y₁), (t₂, y₁), (t₂, y₂)] := by
  rw [MergeEvent.emit_def]
  simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, and_self, ↓reduceDIte, List.head_cons,
    List.getLast_cons, List.getLast_singleton, List.foldl_cons, List.foldl_nil, List.tail_cons,
    emitPoint_nil]
  rw [emitPoint_of_getLast_ne (List.cons_ne_nil _ _) (by simp [ht])]
  dsimp only [List.cons_append, List.nil_append]
  rw [emitPoint_of_getLast_ne (List.cons_ne_nil _ _) (by simp [hy])]; rfl

/-! ### 4. Sharpness Without Domain Hypothesis `(H)` -/

/-- Outer chain `[(8, 9)]` of the smallest integer counterexample violating `(H)`. -/
def noHypOuter : List (ℝ × ℝ) := [(8, 9)]

theorem noHypOuter_def : noHypOuter = [(8, 9)] := by rfl

/-- Inner chain `[(0, 0), (2, 6), (2, 9)]` carrying a trailing vertical run above `g(t) = 3 * t`
on `[0, 2]`. -/
def noHypInner : List (ℝ × ℝ) := [(0, 0), (2, 6), (2, 9)]

theorem noHypInner_def : noHypInner = [(0, 0), (2, 6), (2, 9)] := by rfl

/-- Canonical chain `[(0, 0), (2, 6)]` of `g(t) = 3 * t` on `[0, 2]`. -/
def noHypInnerCanonical : List (ℝ × ℝ) := [(0, 0), (2, 6)]

theorem noHypInnerCanonical_def : noHypInnerCanonical = [(0, 0), (2, 6)] := by rfl

/-- Rightmost constant chain `[(0, 2), (2, 2)]` witnessing bracketing non-associativity without
`(H)`. -/
def noHypInnerRight : List (ℝ × ℝ) := [(0, 2), (2, 2)]

theorem noHypInnerRight_def : noHypInnerRight = [(0, 2), (2, 2)] := by rfl

/-- `noHypOuter` is a valid breakpoint chain. -/
theorem isBreakpointChain_noHypOuter : IsBreakpointChain noHypOuter :=
  isBreakpointChain_singleton (8, 9)

/-- `noHypInner` is a valid breakpoint chain. -/
theorem isBreakpointChain_noHypInner : IsBreakpointChain noHypInner :=
  isBreakpointChain_triple_of_lt (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- `noHypInnerCanonical` is a valid breakpoint chain. -/
theorem isBreakpointChain_noHypInnerCanonical : IsBreakpointChain noHypInnerCanonical :=
  isBreakpointChain_pair_of_lt (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- `noHypInnerRight` is a valid breakpoint chain. -/
theorem isBreakpointChain_noHypInnerRight : IsBreakpointChain noHypInnerRight :=
  isBreakpointChain_pair_of_lt (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- Both `noHypInner` and `noHypInnerCanonical` select the continuous linear map `t ↦ 3 * t` on
`[0, 2]`. -/
theorem selectedFun_noHypInner_eq_canonical :
    selectedFun noHypInner = selectedFun noHypInnerCanonical ∧
      selectedFun noHypInnerCanonical = PFun.res (fun t ↦ 3 * t) (Set.Icc 0 2) := by
  have h32 : selectedFun noHypInner = selectedFun noHypInnerCanonical :=
    selectedFun_triple_trailing_vertical (p := (0, 0)) (q := (2, 6)) (r := (2, 9))
      (by norm_num) (by norm_num) rfl (by norm_num)
  refine ⟨h32, (selectedFun_pair_eq_res (by norm_num) (by norm_num)).trans ?_⟩
  congr 1; ext t; rw [linearInterp_def]; norm_num; ring

/-- Normalizing `noHypInner` removes the trailing vertical run and produces `noHypInnerCanonical`.
-/
theorem normalizeChain_noHypInner : normalizeChain noHypInner = noHypInnerCanonical := by
  rw [(selectedFun_eq_iff_normalizeChain_eq isBreakpointChain_noHypInner
      isBreakpointChain_noHypInnerCanonical).1 selectedFun_noHypInner_eq_canonical.1,
    noHypInnerCanonical_def, normalizeChain_pair]
  norm_num

/-- `selectedFun noHypOuter` and `selectedFun noHypInner` violate domain hypothesis `(H)` since
`domLower f = 8 > 0 = g(0)`. -/
theorem not_meetsDomainHyp_noHyp :
    ¬ MeetsDomainHyp (selectedFun noHypOuter) (selectedFun noHypInner) := by
  rw [meetsDomainHyp_iff]; push Not
  have hdf : (selectedFun noHypOuter).Dom = Set.Icc 8 8 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  have hdg : (selectedFun noHypInner).Dom = Set.Icc 0 2 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  have hhead := evalTotal_selectedFun_head isBreakpointChain_noHypInner (List.cons_ne_nil _ _)
  simp only [noHypInner_def, List.head_cons] at hhead
  refine ⟨⟨8, hdf ▸ by norm_num⟩, ⟨0, hdg ▸ by norm_num⟩, ?_⟩
  rw [domLower_of_dom_eq_Icc (by norm_num) hdf, domLower_of_dom_eq_Icc (by norm_num) hdg,
    noHypInner_def, hhead]
  norm_num

/-- Pointwise composition `(selectedFun noHypOuter).comp (selectedFun noHypInner)` is `emptyPFun`
because `3 * t ≤ 6 < 8` on `[0, 2]`. -/
theorem comp_selectedFun_noHyp_eq_emptyPFun :
    (selectedFun noHypOuter).comp (selectedFun noHypInner) = emptyPFun := by
  rw [eq_emptyPFun_iff_dom_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro t ht
  have hdf : (selectedFun noHypOuter).Dom = Set.Icc 8 8 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  rw [dom_comp_eq, selectedFun_noHypInner_eq_canonical.1,
    selectedFun_noHypInner_eq_canonical.2, dom_res_eq, hdf] at ht
  have hgt : evalTotal (PFun.res (fun x : ℝ ↦ 3 * x) (Set.Icc 0 2)) t = 3 * t := evalTotal_res ht.1
  have ht2 : (3 : ℝ) * t ∈ Set.Icc (8 : ℝ) 8 := hgt ▸ ht.2
  linarith [ht.1.2, ht2.1]

/-- On the canonical chain `noHypInnerCanonical`, `composeChain` returns `[]` (`hi = 6 < 8 = lo`).
-/
theorem composeChain_noHypOuter_noHypInnerCanonical :
    composeChain noHypOuter noHypInnerCanonical = [] :=
  composeChain_eq_nil_of_lt (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by
    simp only [noHypOuter_def, noHypInnerCanonical_def, List.head_cons,
      List.getLast_singleton]; norm_num)

/-- Without `(H)`, `composeChain noHypOuter noHypInner` interpolates inside the trailing vertical
connector and returns the spurious non-empty chain `[(2, 9)]`. -/
theorem composeChain_noHypOuter_noHypInner :
    composeChain noHypOuter noHypInner = [(2, 9)] := by
  rw [composeChain_eq_emit_of_lo_eq_hi isBreakpointChain_noHypOuter (List.cons_ne_nil _ _)
    isBreakpointChain_noHypInner (List.cons_ne_nil _ _) (v := 8)
    (by simp [noHypOuter_def, noHypInner_def])
    (by simp [noHypOuter_def, noHypInner_def]; norm_num)]
  have hi₀ : advanceWhile (fun p ↦ p.1 < 8) noHypOuter 0 = 0 :=
    advanceWhile_step_neg (by simp [noHypOuter_def]) (by simp [noHypOuter_def])
  have hj₀ : advanceWhile (fun p ↦ p.2 < 8) noHypInner 0 = 2 := by
    rw [advanceWhile_step_pos (by simp [noHypInner_def]) (by simp [noHypInner_def]),
      advanceWhile_step_pos (by simp [noHypInner_def]) (by simp [noHypInner_def]; norm_num),
      advanceWhile_step_neg (by simp [noHypInner_def]) (by simp [noHypInner_def]; norm_num)]
  have hi₁ : advanceWhile (fun p ↦ p.1 = 8) noHypOuter 0 = 1 := by
    rw [advanceWhile_step_pos (by simp [noHypOuter_def]) (by simp [noHypOuter_def]),
      advanceWhile_step_ge (by simp [noHypOuter_def])]
  have hj₁ : advanceWhile (fun p ↦ p.2 = 8) noHypInner 2 = 2 :=
    advanceWhile_step_neg (by simp [noHypInner_def]) (by simp [noHypInner_def])
  rw [hi₀, hj₀, hi₁, hj₁]
  have hys : extractAxisSlice Prod.snd linearInterp noHypOuter 8 0 1 = [9] := by
    rw [extractAxisSlice_def]; simp [noHypOuter_def]
  have hts : extractAxisSlice Prod.fst ordinateInterp noHypInner 8 2 2 = [2] := by
    rw [extractAxisSlice_def]; simp [noHypInner_def, ordinateInterp_of_fst_eq]
  rw [hys, hts, emit_singleton_singleton]

/-- Without `(H)`, `composeChain noHypOuter noHypInner` fails to represent `(selectedFun noHypOuter)
∘ (selectedFun noHypInner)`. -/
theorem selectedFun_composeChain_noHyp_ne_comp :
    selectedFun (composeChain noHypOuter noHypInner) ≠
      (selectedFun noHypOuter).comp (selectedFun noHypInner) := by
  rw [composeChain_noHypOuter_noHypInner, comp_selectedFun_noHyp_eq_emptyPFun]
  intro heq
  have hdom := congrArg PFun.Dom heq
  rw [dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _), dom_emptyPFun] at hdom
  exact Set.notMem_empty (2 : ℝ) (hdom ▸ Set.left_mem_Icc.2 le_rfl)

/-- Left-associated triple merge `(noHypOuter ∘ noHypInner) ∘ noHypInnerRight = [(0, 9), (2, 9)]`.
-/
theorem composeChain_noHyp_left_assoc :
    composeChain (composeChain noHypOuter noHypInner) noHypInnerRight = [(0, 9), (2, 9)] := by
  rw [composeChain_noHypOuter_noHypInner]
  rw [composeChain_eq_emit_of_lo_eq_hi (isBreakpointChain_singleton _) (List.cons_ne_nil _ _)
    isBreakpointChain_noHypInnerRight (List.cons_ne_nil _ _) (v := 2)
    (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def])]
  have hi₀ : advanceWhile (fun p : ℝ × ℝ ↦ p.1 < 2) [(2, 9)] 0 = 0 :=
    advanceWhile_step_neg (by simp) (by simp)
  have hj₀ : advanceWhile (fun p ↦ p.2 < 2) noHypInnerRight 0 = 0 :=
    advanceWhile_step_neg (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def])
  have hi₁ : advanceWhile (fun p : ℝ × ℝ ↦ p.1 = 2) [(2, 9)] 0 = 1 := by
    rw [advanceWhile_step_pos (by simp) (by simp), advanceWhile_step_ge (by simp)]
  have hj₁ : advanceWhile (fun p ↦ p.2 = 2) noHypInnerRight 0 = 2 := by
    rw [advanceWhile_step_pos (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def]),
      advanceWhile_step_pos (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def]),
      advanceWhile_step_ge (by simp [noHypInnerRight_def])]
  rw [hi₀, hj₀, hi₁, hj₁]
  have hys : extractAxisSlice Prod.snd linearInterp [(2, 9)] 2 0 1 = [9] := by
    rw [extractAxisSlice_def]; simp
  have hts : extractAxisSlice Prod.fst ordinateInterp noHypInnerRight 2 0 2 = [0, 2] := by
    rw [extractAxisSlice_def]; simp [noHypInnerRight_def]
  rw [hys, hts, emit_singleton_pair _ _ _ _ (by norm_num)]

/-- Inner pair merge `composeChain noHypInner noHypInnerRight = [(0, 6), (2, 6), (2, 9)]`. -/
theorem composeChain_noHypInner_noHypInnerRight :
    composeChain noHypInner noHypInnerRight = [(0, 6), (2, 6), (2, 9)] := by
  rw [composeChain_eq_emit_of_lo_eq_hi isBreakpointChain_noHypInner (List.cons_ne_nil _ _)
    isBreakpointChain_noHypInnerRight (List.cons_ne_nil _ _) (v := 2)
    (by simp [noHypInner_def, noHypInnerRight_def])
    (by simp [noHypInner_def, noHypInnerRight_def])]
  have hi₀ : advanceWhile (fun p ↦ p.1 < 2) noHypInner 0 = 1 := by
    rw [advanceWhile_step_pos (by simp [noHypInner_def]) (by simp [noHypInner_def]),
      advanceWhile_step_neg (by simp [noHypInner_def]) (by simp [noHypInner_def])]
  have hj₀ : advanceWhile (fun p ↦ p.2 < 2) noHypInnerRight 0 = 0 :=
    advanceWhile_step_neg (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def])
  have hi₁ : advanceWhile (fun p ↦ p.1 = 2) noHypInner 1 = 3 := by
    rw [advanceWhile_step_pos (by simp [noHypInner_def]) (by simp [noHypInner_def]),
      advanceWhile_step_pos (by simp [noHypInner_def]) (by simp [noHypInner_def]),
      advanceWhile_step_ge (by simp [noHypInner_def])]
  have hj₁ : advanceWhile (fun p ↦ p.2 = 2) noHypInnerRight 0 = 2 := by
    rw [advanceWhile_step_pos (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def]),
      advanceWhile_step_pos (by simp [noHypInnerRight_def]) (by simp [noHypInnerRight_def]),
      advanceWhile_step_ge (by simp [noHypInnerRight_def])]
  rw [hi₀, hj₀, hi₁, hj₁]
  have hys : extractAxisSlice Prod.snd linearInterp noHypInner 2 1 3 = [6, 9] := by
    rw [extractAxisSlice_def]; simp [noHypInner_def]
  have hts : extractAxisSlice Prod.fst ordinateInterp noHypInnerRight 2 0 2 = [0, 2] := by
    rw [extractAxisSlice_def]; simp [noHypInnerRight_def]
  rw [hys, hts, emit_pair_pair _ _ _ _ _ (by norm_num) (by norm_num)]

/-- Right-associated triple merge `noHypOuter ∘ (noHypInner ∘ noHypInnerRight) = [(2, 9)]`. -/
theorem composeChain_noHyp_right_assoc :
    composeChain noHypOuter (composeChain noHypInner noHypInnerRight) = [(2, 9)] := by
  rw [composeChain_noHypInner_noHypInnerRight]
  have hch_in : IsBreakpointChain [(0, 6), (2, 6), (2, 9)] :=
    isBreakpointChain_triple_of_lt (by norm_num) (by norm_num) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (Or.inr (by norm_num))
  rw [composeChain_eq_emit_of_lo_eq_hi isBreakpointChain_noHypOuter (List.cons_ne_nil _ _)
    hch_in (List.cons_ne_nil _ _) (v := 8)
    (by simp [noHypOuter_def]; norm_num) (by simp [noHypOuter_def]; norm_num)]
  have hi₀ : advanceWhile (fun p ↦ p.1 < 8) noHypOuter 0 = 0 :=
    advanceWhile_step_neg (by simp [noHypOuter_def]) (by simp [noHypOuter_def])
  have hj₀ : advanceWhile (fun p : ℝ × ℝ ↦ p.2 < 8) [(0, 6), (2, 6), (2, 9)] 0 = 2 := by
    rw [advanceWhile_step_pos (by simp) (by norm_num),
      advanceWhile_step_pos (by simp) (by norm_num),
      advanceWhile_step_neg (by simp) (by norm_num)]
  have hi₁ : advanceWhile (fun p ↦ p.1 = 8) noHypOuter 0 = 1 := by
    rw [advanceWhile_step_pos (by simp [noHypOuter_def]) (by simp [noHypOuter_def]),
      advanceWhile_step_ge (by simp [noHypOuter_def])]
  have hj₁ : advanceWhile (fun p : ℝ × ℝ ↦ p.2 = 8) [(0, 6), (2, 6), (2, 9)] 2 = 2 :=
    advanceWhile_step_neg (by simp) (by norm_num)
  rw [hi₀, hj₀, hi₁, hj₁]
  have hys : extractAxisSlice Prod.snd linearInterp noHypOuter 8 0 1 = [9] := by
    rw [extractAxisSlice_def]; simp [noHypOuter_def]
  have hts : extractAxisSlice Prod.fst ordinateInterp [(0, 6), (2, 6), (2, 9)] 8 2 2 = [2] := by
    rw [extractAxisSlice_def]; simp [ordinateInterp_of_fst_eq]
  rw [hys, hts, emit_singleton_singleton]

/-- Complete bracketing failure summary without `(H)`: the left- and right-associated merges of
`(noHypOuter, noHypInner, noHypInnerRight)` disagree both as chains (`[(0, 9), (2, 9)]` vs
`[(2, 9)]`) and under `selectedFun` (domains `[0, 2]` vs `{2}`), and both disagree with the true
triple composition `emptyPFun`. -/
theorem noHyp_bracketing_non_associative :
    composeChain (composeChain noHypOuter noHypInner) noHypInnerRight ≠
        composeChain noHypOuter (composeChain noHypInner noHypInnerRight) ∧
      selectedFun (composeChain (composeChain noHypOuter noHypInner) noHypInnerRight) ≠
        selectedFun (composeChain noHypOuter (composeChain noHypInner noHypInnerRight)) ∧
      ((selectedFun noHypOuter).comp (selectedFun noHypInner)).comp
          (selectedFun noHypInnerRight) = emptyPFun ∧
      (selectedFun noHypOuter).comp
          ((selectedFun noHypInner).comp (selectedFun noHypInnerRight)) = emptyPFun ∧
      selectedFun (composeChain (composeChain noHypOuter noHypInner) noHypInnerRight) ≠
        emptyPFun ∧
      selectedFun (composeChain noHypOuter (composeChain noHypInner noHypInnerRight)) ≠
        emptyPFun := by
  have htrue_left : ((selectedFun noHypOuter).comp (selectedFun noHypInner)).comp
      (selectedFun noHypInnerRight) = emptyPFun := by
    rw [comp_selectedFun_noHyp_eq_emptyPFun, emptyPFun_comp]
  have htrue_right : (selectedFun noHypOuter).comp
      ((selectedFun noHypInner).comp (selectedFun noHypInnerRight)) = emptyPFun := by
    rw [← PFun.comp_assoc, htrue_left]
  rw [composeChain_noHyp_left_assoc, composeChain_noHyp_right_assoc]
  have hdom_l : (selectedFun [(0, 9), (2, 9)]).Dom = Set.Icc (0 : ℝ) 2 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  have hdom_r : (selectedFun [(2, 9)]).Dom = Set.Icc (2 : ℝ) 2 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  refine ⟨by simp, fun hsel ↦ ?_, htrue_left, htrue_right, fun hl ↦ ?_, fun hr ↦ ?_⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (2 : ℝ) 2 :=
      hdom_r ▸ congrArg PFun.Dom hsel ▸ hdom_l.symm ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2)
    norm_num at h0
  · exact Set.notMem_empty (0 : ℝ)
      (dom_emptyPFun ▸ congrArg PFun.Dom hl ▸ hdom_l.symm ▸ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2))
  · exact Set.notMem_empty (2 : ℝ)
      (dom_emptyPFun ▸ congrArg PFun.Dom hr ▸ hdom_r.symm ▸ (by norm_num : (2 : ℝ) ∈ Set.Icc 2 2))

/-! ### 5. Double-Tie Corner Exactness vs. Naive Pairwise Diagonal -/

/-- Outer jump chain `[(1, 10), (1, 20)]` of the double-tie example. -/
def doubleTieOuter : List (ℝ × ℝ) := [(1, 10), (1, 20)]

theorem doubleTieOuter_def : doubleTieOuter = [(1, 10), (1, 20)] := by rfl

/-- Inner plateau chain `[(0, 1), (2, 1)]` meeting the jump of `doubleTieOuter` at `ev = 1`. -/
def doubleTieInner : List (ℝ × ℝ) := [(0, 1), (2, 1)]

theorem doubleTieInner_def : doubleTieInner = [(0, 1), (2, 1)] := by rfl

/-- Naive pairwise two-pointer output `[(0, 10), (2, 20)]` that interpolates diagonally across the
corner instead of emitting `(2, 10)`. -/
def doubleTieNaive : List (ℝ × ℝ) := [(0, 10), (2, 20)]

theorem doubleTieNaive_def : doubleTieNaive = [(0, 10), (2, 20)] := by rfl

/-- `doubleTieOuter` is a valid breakpoint chain. -/
theorem isBreakpointChain_doubleTieOuter : IsBreakpointChain doubleTieOuter :=
  isBreakpointChain_pair_of_lt (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- `doubleTieInner` is a valid breakpoint chain. -/
theorem isBreakpointChain_doubleTieInner : IsBreakpointChain doubleTieInner :=
  isBreakpointChain_pair_of_lt (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- `doubleTieNaive` is a valid breakpoint chain. -/
theorem isBreakpointChain_doubleTieNaive : IsBreakpointChain doubleTieNaive :=
  isBreakpointChain_pair_of_lt (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- `doubleTieOuter` and `doubleTieInner` satisfy domain hypothesis `(H)` (`domLower f = 1 ≤ 1 =
g(0)`). -/
theorem meetsDomainHyp_doubleTie :
    MeetsDomainHyp (selectedFun doubleTieOuter) (selectedFun doubleTieInner) := by
  rw [meetsDomainHyp_iff]; intro _ _
  have hdf : (selectedFun doubleTieOuter).Dom = Set.Icc 1 1 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  have hdg : (selectedFun doubleTieInner).Dom = Set.Icc 0 2 :=
    dom_selectedFun_of_ne_nil (List.cons_ne_nil _ _)
  have hhead := evalTotal_selectedFun_head isBreakpointChain_doubleTieInner (List.cons_ne_nil _ _)
  simp only [doubleTieInner_def, List.head_cons] at hhead
  rw [domLower_of_dom_eq_Icc (by norm_num) hdf, domLower_of_dom_eq_Icc (by norm_num) hdg,
    doubleTieInner_def, hhead]

/-- On the double tie at `ev = 1`, `composeChain` emits the bottom edge `(0, 10), (2, 10)` followed
by the right edge `(2, 20)`. -/
theorem composeChain_doubleTie :
    composeChain doubleTieOuter doubleTieInner = [(0, 10), (2, 10), (2, 20)] := by
  rw [composeChain_eq_emit_of_lo_eq_hi isBreakpointChain_doubleTieOuter (List.cons_ne_nil _ _)
    isBreakpointChain_doubleTieInner (List.cons_ne_nil _ _) (v := 1)
    (by simp [doubleTieOuter_def, doubleTieInner_def])
    (by simp [doubleTieOuter_def, doubleTieInner_def])]
  have hi₀ : advanceWhile (fun p ↦ p.1 < 1) doubleTieOuter 0 = 0 :=
    advanceWhile_step_neg (by simp [doubleTieOuter_def]) (by simp [doubleTieOuter_def])
  have hj₀ : advanceWhile (fun p ↦ p.2 < 1) doubleTieInner 0 = 0 :=
    advanceWhile_step_neg (by simp [doubleTieInner_def]) (by simp [doubleTieInner_def])
  have hi₁ : advanceWhile (fun p ↦ p.1 = 1) doubleTieOuter 0 = 2 := by
    rw [advanceWhile_step_pos (by simp [doubleTieOuter_def]) (by simp [doubleTieOuter_def]),
      advanceWhile_step_pos (by simp [doubleTieOuter_def]) (by simp [doubleTieOuter_def]),
      advanceWhile_step_ge (by simp [doubleTieOuter_def])]
  have hj₁ : advanceWhile (fun p ↦ p.2 = 1) doubleTieInner 0 = 2 := by
    rw [advanceWhile_step_pos (by simp [doubleTieInner_def]) (by simp [doubleTieInner_def]),
      advanceWhile_step_pos (by simp [doubleTieInner_def]) (by simp [doubleTieInner_def]),
      advanceWhile_step_ge (by simp [doubleTieInner_def])]
  rw [hi₀, hj₀, hi₁, hj₁]
  have hys : extractAxisSlice Prod.snd linearInterp doubleTieOuter 1 0 2 = [10, 20] := by
    rw [extractAxisSlice_def]; simp [doubleTieOuter_def]
  have hts : extractAxisSlice Prod.fst ordinateInterp doubleTieInner 1 0 2 = [0, 2] := by
    rw [extractAxisSlice_def]; simp [doubleTieInner_def]
  rw [hys, hts, emit_pair_pair _ _ _ _ _ (by norm_num) (by norm_num)]

/-- `composeChain doubleTieOuter doubleTieInner` represents the exact pointwise composition
`(selectedFun doubleTieOuter).comp (selectedFun doubleTieInner)`. -/
theorem representsChain_composeChain_doubleTie :
    RepresentsChain (composeChain doubleTieOuter doubleTieInner)
      ((selectedFun doubleTieOuter).comp (selectedFun doubleTieInner)) :=
  representsChain_composeChain meetsDomainHyp_doubleTie
    (representsChain_iff.2 ⟨isBreakpointChain_doubleTieOuter, rfl⟩)
    (representsChain_iff.2 ⟨isBreakpointChain_doubleTieInner, rfl⟩)

/-- At `t = 1`, the exact composed chain evaluates to `10` (`f(g(1)) = f(1) = 10`). -/
theorem evalTotal_doubleTie_exact_at_one :
    evalTotal (selectedFun (composeChain doubleTieOuter doubleTieInner)) 1 = 10 := by
  rw [composeChain_doubleTie,
    selectedFun_triple_trailing_vertical (p := (0, 10)) (q := (2, 10)) (r := (2, 20))
      (by norm_num) (by norm_num) rfl (by norm_num),
    selectedFun_pair_eq_res (by norm_num) (by norm_num),
    evalTotal_res (by norm_num : (1 : ℝ) ∈ Set.Icc 0 2), linearInterp_def]
  norm_num

/-- At `t = 1`, the naive diagonal chain `doubleTieNaive = [(0, 10), (2, 20)]` evaluates to `15`. -/
theorem evalTotal_doubleTieNaive_at_one :
    evalTotal (selectedFun doubleTieNaive) 1 = 15 := by
  rw [doubleTieNaive_def, selectedFun_pair_eq_res (by norm_num) (by norm_num),
    evalTotal_res (by norm_num : (1 : ℝ) ∈ Set.Icc 0 2), linearInterp_def]
  norm_num

/-- The naive pairwise diagonal chain disagrees with the exact value-axis merge at `t = 1`
(`10 ≠ 15`). -/
theorem evalTotal_doubleTie_ne_naive :
    evalTotal (selectedFun (composeChain doubleTieOuter doubleTieInner)) 1 ≠
      evalTotal (selectedFun doubleTieNaive) 1 := by
  rw [evalTotal_doubleTie_exact_at_one, evalTotal_doubleTieNaive_at_one]; norm_num

end Papers.arxiv_2609_29597
