module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Token
public import Papers.arxiv_2608_07319.CrossingDigraph

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Chen, Jinbo Geng, Zerui Wu,
   "Reachability under arc crossing changes", arXiv:2608.07319,
   https://arxiv.org/abs/2608.07319v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Token Layer Isomorphism, Internal Hamming Layer Connectivity, and Layer Bridges

This module formalizes the semi-arc layer subdigraph $B_k^\delta$, its isomorphism with the
$k$-token digraph $T_k(D_\delta)$, strong connectivity of every internal Hamming layer
$A_G[L_k]$ ($1 \le k \le s - 1$), and the directed bridges linking $L_k$ and $L_{k+2}$
($1 \le k \le s - 3$) — hence unifying all internal layers of the same parity into one strongly
connected component of $A_G$ — from Subsection 3.3 of Bo Chen,
Jinbo Geng, and Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319`,
`reachability_under_arc_crossing_changes.tex`).

## Main declarations

* `Papers.arxiv_2608_07319.KnotShadow.IsSemiArcMove`,
  `Papers.arxiv_2608_07319.KnotShadow.semiArcLayerDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.tokenLayerIso`,
  `Papers.arxiv_2608_07319.KnotShadow.isStronglyConnected_semiArcLayerDigraph`,
  `Papers.arxiv_2608_07319.KnotShadow.isStronglyConnected_induce_hammingLayer`,
  `Papers.arxiv_2608_07319.KnotShadow.reflTransGen_of_mem_hammingLayer`,
  `Papers.arxiv_2608_07319.KnotShadow.toSCC_eq_of_mem_hammingLayer`.
* `Papers.arxiv_2608_07319.KnotShadow.exists_adj_hammingLayer_add_two`,
  `Papers.arxiv_2608_07319.KnotShadow.exists_adj_hammingLayer_sub_two`,
  `Papers.arxiv_2608_07319.KnotShadow.toSCC_eq_of_mem_hammingLayer_add_two`,
  `Papers.arxiv_2608_07319.KnotShadow.toSCC_eq_of_mem_internal_hammingLayers`,
  `Papers.arxiv_2608_07319.KnotShadow.reflTransGen_of_mem_internal_hammingLayers`.
* `KnotShadow.isStronglyConnected_crossingDigraph_figureEight_and_layer_bridge`:
  intended-domain verification on the $4$-crossing figure-eight shadow `KnotShadow.figureEight`.

## Source correspondence

* `reachability_under_arc_crossing_changes.tex`
  (`\label{sec:non-source-scc}`, lines 633–670 and 691–733):
  * `\label{lem:strong-layers}`, `\label{eq:token-layer-isomorphism}` (lines 633–670, 691–695):
    `KnotShadow.IsSemiArcMove`, `KnotShadow.semiArcLayerDigraph`, `KnotShadow.tokenLayerIso`,
    `KnotShadow.isStronglyConnected_semiArcLayerDigraph`,
    `KnotShadow.isStronglyConnected_induce_hammingLayer`,
    `KnotShadow.reflTransGen_of_mem_hammingLayer`,
    `KnotShadow.toSCC_eq_of_mem_hammingLayer`.
  * `\label{lem:layer-bridges}` (lines 698–733):
    `KnotShadow.exists_adj_hammingLayer_add_two`,
    `KnotShadow.exists_adj_hammingLayer_sub_two`,
    `KnotShadow.toSCC_eq_of_mem_hammingLayer_add_two`,
    `KnotShadow.toSCC_eq_of_mem_internal_hammingLayers`,
    `KnotShadow.reflTransGen_of_mem_internal_hammingLayers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07319

open TauCeti

namespace KnotShadow

/-! ### Part 3: Semi-Arc Layer Digraph `B_k^δ` and Token Isomorphism -/

section SemiArcLayerAndTokenIso
variable {s : ℕ}

/-- A directed transition $\alpha \to \alpha'$ in $A_G$ induced by an arc crossing change on a
single semi-arc $(r, r + 1)$ of $G$. -/
def IsSemiArcMove (G : KnotShadow s) (α α' : Fin s → ZMod 2) : Prop :=
  ∃ r : Fin (2 * s), finRotate (2 * s) r ≠ r ∧
    IsCyclicArc (G.selectedSet α) r (finRotate (2 * s) r) ∧
    α' = arcChangeState α (G.word r) (G.word (finRotate (2 * s) r))
theorem isSemiArcMove_def (G : KnotShadow s) (α α' : Fin s → ZMod 2) :
    G.IsSemiArcMove α α' = (∃ r : Fin (2 * s), finRotate (2 * s) r ≠ r ∧
      IsCyclicArc (G.selectedSet α) r (finRotate (2 * s) r) ∧
      α' = arcChangeState α (G.word r) (G.word (finRotate (2 * s) r))) := by rfl
@[grind =] theorem isSemiArcMove_iff {G : KnotShadow s} {α α' : Fin s → ZMod 2} :
    G.IsSemiArcMove α α' ↔ ∃ r : Fin (2 * s), finRotate (2 * s) r ≠ r ∧
      IsCyclicArc (G.selectedSet α) r (finRotate (2 * s) r) ∧
      α' = arcChangeState α (G.word r) (G.word (finRotate (2 * s) r)) := .rfl

/-- Computable decidability of `G.IsSemiArcMove`. -/
instance instDecidableRelIsSemiArcMove (G : KnotShadow s) :
    DecidableRel G.IsSemiArcMove := fun α α' ↦
  decidable_of_iff
    (∃ r : Fin (2 * s), finRotate (2 * s) r ≠ r ∧
      IsCyclicArc (Finset.univ.filter fun x ↦ (G.diagram α).over x = false) r
        (finRotate (2 * s) r) ∧
      α' = arcChangeState α (G.word r) (G.word (finRotate (2 * s) r)))
    (by
      have hsel : G.selectedSet α = Finset.univ.filter fun x ↦ (G.diagram α).over x = false := by
        ext x; simp [mem_selectedSet_iff_over_eq_false]
      rw [isSemiArcMove_iff, hsel])

/-- Every semi-arc move $\alpha \to \alpha'$ is a directed arc in `G.arcStateDigraph`. -/
theorem IsSemiArcMove.adj_arcStateDigraph {G : KnotShadow s} {α α' : Fin s → ZMod 2}
    (h : G.IsSemiArcMove α α') : G.arcStateDigraph.Adj α α' :=
  let ⟨r, hne, harc, hα'⟩ := h
  (G.arcStateDigraph_adj α α').mpr ⟨r, finRotate (2 * s) r, hne.symm, harc, hα'⟩

/-- The semi-arc layer subdigraph $B_k^\delta$ on the $k$-th Hamming layer $L_k$, keeping
precisely those transitions induced by arc crossing changes on semi-arcs. -/
def semiArcLayerDigraph (G : KnotShadow s) (δ : Fin s → ZMod 2) (k : ℕ) :
    Digraph (hammingLayer δ k) where
  Adj x y := G.IsSemiArcMove x.val y.val
theorem semiArcLayerDigraph_def (G : KnotShadow s) (δ : Fin s → ZMod 2) (k : ℕ) :
    G.semiArcLayerDigraph δ k = ⟨fun x y ↦ G.IsSemiArcMove x.val y.val⟩ := by rfl
@[simp, grind =] theorem semiArcLayerDigraph_adj (G : KnotShadow s) (δ : Fin s → ZMod 2)
    (k : ℕ) (x y : hammingLayer δ k) :
    (G.semiArcLayerDigraph δ k).Adj x y ↔ G.IsSemiArcMove x.val y.val := .rfl

/-- Computable decidability of adjacency in `G.semiArcLayerDigraph δ k`. -/
instance instDecidableRelSemiArcLayerDigraphAdj (G : KnotShadow s) (δ : Fin s → ZMod 2) (k : ℕ) :
    DecidableRel (G.semiArcLayerDigraph δ k).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.IsSemiArcMove x.val y.val))

/-- `G.semiArcLayerDigraph δ k` is a spanning subdigraph of the induced layer digraph
`G.arcStateDigraph.induce (hammingLayer δ k)`. -/
theorem semiArcLayerDigraph_le_induce (G : KnotShadow s) (δ : Fin s → ZMod 2) (k : ℕ) :
    G.semiArcLayerDigraph δ k ≤ G.arcStateDigraph.induce (hammingLayer δ k) :=
  fun _ _ hadj ↦ Digraph.induce_adj.mpr hadj.adj_arcStateDigraph

/-- Explicit digraph isomorphism $\Phi_k : T_k(D_\delta) \cong B_k^\delta$ sending each
$k$-subset $S \subseteq \mathrm{Fin}\, s$ to the shifted state $\delta_S \in L_k$, for an
alternating state $\delta$. -/
def tokenLayerIso {G : KnotShadow s} {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ)
    (k : ℕ) :
    ((G.crossingDigraph δ).tokenDigraph k).Iso (G.semiArcLayerDigraph δ k) where
  toFun S := ⟨deltaShift δ S.val, deltaShift_mem_hammingLayer_iff.mpr S.property⟩
  invFun x := ⟨diffSupport δ x.val, mem_hammingLayer_iff.mp x.property⟩
  left_inv S := Subtype.ext (diffSupport_deltaShift δ S.val)
  right_inv x := Subtype.ext (deltaShift_diffSupport δ x.val)
  map_rel_iff' {S T} := by
    change G.IsSemiArcMove (deltaShift δ S.val) (deltaShift δ T.val) ↔
      ((G.crossingDigraph δ).tokenDigraph k).Adj S T
    rw [isSemiArcMove_iff, Digraph.tokenDigraph_adj_iff_insert_erase]
    constructor
    · rintro ⟨r, -, harc, hTeq⟩
      have hr_sel := (G.mem_selectedSet_deltaShift_iff δ S.val r).mp harc.left_mem
      have hr'_sel :=
        (G.mem_selectedSet_deltaShift_iff δ S.val (finRotate (2 * s) r)).mp harc.right_mem
      have halt := (G.isAlternatingState_iff_selectedSet δ).mp hδ r
      by_cases hr_mem : r ∈ G.selectedSet δ
      · have hr'_not : finRotate (2 * s) r ∉ G.selectedSet δ := fun h ↦ (halt.mp h) hr_mem
        have haS : G.word r ∉ S.val := fun ha ↦ (hr_sel.mp ha) hr_mem
        have hbS : G.word (finRotate (2 * s) r) ∈ S.val := hr'_sel.mpr hr'_not
        have hadj : (G.crossingDigraph δ).Adj (G.word (finRotate (2 * s) r)) (G.word r) :=
          (G.crossingDigraph_adj _ _ _).mpr ⟨r, Or.inr
            ⟨(G.markedWord_eq_O_iff _ _ _).mpr ⟨hr'_not, rfl⟩,
             (G.markedWord_eq_U_iff _ _ _).mpr ⟨hr_mem, rfl⟩⟩⟩
        have hTval :
            T.val = insert (G.word r) (S.val.erase (G.word (finRotate (2 * s) r))) := by
          apply deltaShift_injective δ
          rw [deltaShift_insert_erase hbS haS, arcChangeState_comm, ← hTeq]
        exact ⟨G.word (finRotate (2 * s) r), hbS, G.word r, haS, hadj, hTval⟩
      · have hr'_mem : finRotate (2 * s) r ∈ G.selectedSet δ := halt.mpr hr_mem
        have haS : G.word r ∈ S.val := hr_sel.mpr hr_mem
        have hbS : G.word (finRotate (2 * s) r) ∉ S.val := fun hb ↦ (hr'_sel.mp hb) hr'_mem
        have hadj : (G.crossingDigraph δ).Adj (G.word r) (G.word (finRotate (2 * s) r)) :=
          (G.crossingDigraph_adj _ _ _).mpr ⟨r, Or.inl
            ⟨(G.markedWord_eq_O_iff _ _ _).mpr ⟨hr_mem, rfl⟩,
             (G.markedWord_eq_U_iff _ _ _).mpr ⟨hr'_mem, rfl⟩⟩⟩
        have hTval :
            T.val = insert (G.word (finRotate (2 * s) r)) (S.val.erase (G.word r)) := by
          apply deltaShift_injective δ
          rw [deltaShift_insert_erase haS hbS, ← hTeq]
        exact ⟨G.word r, haS, G.word (finRotate (2 * s) r), hbS, hadj, hTval⟩
    · rintro ⟨i, hiS, j, hjS, hadj, hTval⟩
      rcases (G.crossingDigraph_adj δ i j).mp hadj with ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨hr_not, hwr⟩ := (G.markedWord_eq_O_iff _ _ _).mp h1
        obtain ⟨hr'_mem, hwr'⟩ := (G.markedWord_eq_U_iff _ _ _).mp h2
        have hne : finRotate (2 * s) r ≠ r := fun h ↦ hr_not (h ▸ hr'_mem)
        have hr_sel : r ∈ G.selectedSet (deltaShift δ S.val) :=
          (G.mem_selectedSet_deltaShift_iff δ S.val r).mpr
            (by rw [hwr]; exact ⟨fun _ ↦ hr_not, fun _ ↦ hiS⟩)
        have hr'_sel : finRotate (2 * s) r ∈ G.selectedSet (deltaShift δ S.val) :=
          (G.mem_selectedSet_deltaShift_iff δ S.val (finRotate (2 * s) r)).mpr
            (by rw [hwr']; exact ⟨fun h ↦ (hjS h).elim, fun h ↦ (h hr'_mem).elim⟩)
        refine ⟨r, hne, (isCyclicArc_finRotate_iff _ r).mpr ⟨hr_sel, hr'_sel⟩, ?_⟩
        rw [hTval, hwr, hwr', deltaShift_insert_erase hiS hjS]
      · obtain ⟨hr'_not, hwr'⟩ := (G.markedWord_eq_O_iff _ _ _).mp h1
        obtain ⟨hr_mem, hwr⟩ := (G.markedWord_eq_U_iff _ _ _).mp h2
        have hne : finRotate (2 * s) r ≠ r := fun h ↦ hr'_not (h.symm ▸ hr_mem)
        have hr_sel : r ∈ G.selectedSet (deltaShift δ S.val) :=
          (G.mem_selectedSet_deltaShift_iff δ S.val r).mpr
            (by rw [hwr]; exact ⟨fun h ↦ (hjS h).elim, fun h ↦ (h hr_mem).elim⟩)
        have hr'_sel : finRotate (2 * s) r ∈ G.selectedSet (deltaShift δ S.val) :=
          (G.mem_selectedSet_deltaShift_iff δ S.val (finRotate (2 * s) r)).mpr
            (by rw [hwr']; exact ⟨fun _ ↦ hr'_not, fun _ ↦ hiS⟩)
        refine ⟨r, hne, (isCyclicArc_finRotate_iff _ r).mpr ⟨hr_sel, hr'_sel⟩, ?_⟩
        rw [hTval, hwr, hwr', arcChangeState_comm, deltaShift_insert_erase hiS hjS]

@[simp, grind =] theorem val_tokenLayerIso_apply {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (k : ℕ) (S : {S : Finset (Fin s) // S.card = k}) :
    (G.tokenLayerIso hδ k S).val = deltaShift δ S.val := by rfl
@[simp, grind =] theorem tokenLayerIso_symm_apply {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (k : ℕ) (x : hammingLayer δ k) :
    (G.tokenLayerIso hδ k).symm x =
      ⟨diffSupport δ x.val, mem_hammingLayer_iff.mp x.property⟩ := by rfl

/-- Underlying `Finset` evaluation of `(G.tokenLayerIso hδ k).symm`. -/
theorem val_tokenLayerIso_symm_apply {G : KnotShadow s} {δ : Fin s → ZMod 2}
    (hδ : G.IsAlternatingState δ) (k : ℕ) (x : hammingLayer δ k) :
    ((G.tokenLayerIso hδ k).symm x).val = diffSupport δ x.val := by rfl

private lemma iso_isStronglyConnected_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have hE : E = D.mapEquiv φ.toEquiv := by
    ext u v; rw [Digraph.mapEquiv_adj, ← φ.map_rel_iff]
    change E.Adj u v ↔ E.Adj (φ (φ.symm u)) (φ (φ.symm v))
    rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]
  rw [hE, Digraph.isStronglyConnected_mapEquiv_iff]

/-- On an R1-reduced shadow $G$ with alternating state $\delta$, every internal semi-arc layer
digraph $B_k^\delta$ ($1 \le k \le s - 1$) is strongly connected. -/
theorem isStronglyConnected_semiArcLayerDigraph {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 1) :
    (G.semiArcLayerDigraph δ k).IsStronglyConnected := by
  have hs : 2 ≤ s := by omega
  rw [← iso_isStronglyConnected_iff (G.tokenLayerIso hδ k),
    Digraph.isStronglyConnected_tokenDigraph_iff hk₁ (by rw [Fintype.card_fin]; omega)]
  exact G.isStronglyConnected_crossingDigraph hs hR1 hδ

/-- On an R1-reduced shadow $G$ with alternating state $\delta$, the subdigraph $A_G[L_k]$
induced on every internal Hamming layer $L_k$ ($1 \le k \le s - 1$) is strongly connected. -/
theorem isStronglyConnected_induce_hammingLayer {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 1) :
    (G.arcStateDigraph.induce (hammingLayer δ k)).IsStronglyConnected :=
  (G.isStronglyConnected_semiArcLayerDigraph hR1 hδ hk₁ hk₂).mono
    (G.semiArcLayerDigraph_le_induce δ k)

private lemma reflTransGen_of_induce {V : Type*} {D : Digraph V} {S : Set V} {x y : S}
    (h : Relation.ReflTransGen (D.induce S).Adj x y) :
    Relation.ReflTransGen D.Adj x.val y.val := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)

/-- Any two states $\alpha, \beta$ in the same internal Hamming layer $L_k$ ($1 \le k \le s - 1$)
relative to an alternating state $\delta$ on an R1-reduced shadow $G$ are joined by a directed
walk in $A_G$. -/
theorem reflTransGen_of_mem_hammingLayer {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 1)
    {α β : Fin s → ZMod 2} (hα : α ∈ hammingLayer δ k) (hβ : β ∈ hammingLayer δ k) :
    Relation.ReflTransGen G.arcStateDigraph.Adj α β :=
  reflTransGen_of_induce
    ((G.isStronglyConnected_induce_hammingLayer hR1 hδ hk₁ hk₂).reflTransGen ⟨α, hα⟩ ⟨β, hβ⟩)

/-- Any two states $\alpha, \beta$ in the same internal Hamming layer $L_k$ ($1 \le k \le s - 1$)
relative to an alternating state $\delta$ on an R1-reduced shadow $G$ belong to the same
strongly connected component of $A_G$. -/
theorem toSCC_eq_of_mem_hammingLayer {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 1)
    {α β : Fin s → ZMod 2} (hα : α ∈ hammingLayer δ k) (hβ : β ∈ hammingLayer δ k) :
    G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC β :=
  Digraph.toSCC_eq_iff.mpr
    ⟨G.reflTransGen_of_mem_hammingLayer hR1 hδ hk₁ hk₂ hα hβ,
     G.reflTransGen_of_mem_hammingLayer hR1 hδ hk₁ hk₂ hβ hα⟩

end SemiArcLayerAndTokenIso

/-! ### Part 4: Directed Bridges Between Layers `L_k` and `L_{k+2}` -/

section LayerBridges
variable {s : ℕ}

private lemma cyclicForwardDist_finRotate_self {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    cyclicForwardDist r (finRotate m r) = 1 := by
  have hr := r.isLt
  rw [cyclicForwardDist_eq_ite]
  have hrot := Fin.coe_finRotate_eq_ite r
  split_ifs with hle <;> rw [Fin.le_def, hrot] at hle <;> rw [hrot] <;>
    split_ifs at hle ⊢ <;> omega

private lemma cyclicForwardDist_finRotate_two {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    cyclicForwardDist r (finRotate m (finRotate m r)) = 2 := by
  set r₁ := finRotate m r
  set r₂ := finRotate m r₁
  have hr := r.isLt
  have hr₁ := Fin.coe_finRotate_eq_ite r
  have hr₂ := Fin.coe_finRotate_eq_ite r₁
  rw [cyclicForwardDist_eq_ite]
  split_ifs with hle <;> rw [Fin.le_def] at hle <;> rw [hr₂] at hle ⊢ <;>
    rw [hr₁] at hle ⊢ <;> split_ifs at hle ⊢ <;> omega

private lemma finRotate_finRotate_ne_self {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    finRotate m (finRotate m r) ≠ r := by
  intro h
  have hd := cyclicForwardDist_finRotate_two hm r
  rw [h, cyclicForwardDist_self] at hd
  omega

private lemma openCyclicInterval_finRotate_finRotate {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    openCyclicInterval r (finRotate m (finRotate m r)) = {finRotate m r} := by
  have hne : r ≠ finRotate m (finRotate m r) := (finRotate_finRotate_ne_self hm r).symm
  ext x
  rw [mem_openCyclicInterval_iff_cyclicForwardDist hne, Finset.mem_singleton,
    cyclicForwardDist_finRotate_two hm r]
  refine ⟨fun ⟨hpos, hlt⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have h1 : cyclicForwardDist r x = 1 := by omega
    exact cyclicForwardDist_injective r
      (h1.trans (cyclicForwardDist_finRotate_self (by omega) r).symm)
  · rw [hx, cyclicForwardDist_finRotate_self (by omega) r]
    omega

private lemma card_triple_and_compl {a b c : Fin s} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin s)).card = 3 ∧ (({a, b, c} : Finset (Fin s))ᶜ).card = s - 3 := by
  have hc : ({a, b, c} : Finset (Fin s)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  exact ⟨hc, by rw [Finset.card_compl, Fintype.card_fin, hc]⟩

/-- Forward layer bridge: on an R1-reduced shadow $G$ with alternating state $\delta$ and
$1 \le k \le s - 3$, there is a directed arc in $A_G$ from some state in $L_k$ to some state
in $L_{k+2}$. -/
theorem exists_adj_hammingLayer_add_two {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 3) :
    ∃ α ∈ hammingLayer δ k, ∃ β ∈ hammingLayer δ (k + 2), G.arcStateDigraph.Adj α β := by
  have hs : 3 < s := by omega
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (by rw [G.card_selectedSet δ]; omega)
  let r₁ := finRotate (2 * s) r
  let r₂ := finRotate (2 * s) r₁
  have halt := (G.isAlternatingState_iff_selectedSet δ).mp hδ
  have hr₁_not : r₁ ∉ G.selectedSet δ := fun h ↦ ((halt r).mp h) hr_mem
  have hr₂_mem : r₂ ∈ G.selectedSet δ := (halt r₁).mpr hr₁_not
  have hne_rr₂ : r ≠ r₂ := (finRotate_finRotate_ne_self (by omega) r).symm
  let a := G.word r; let b := G.word r₁; let c := G.word r₂
  have hab : a ≠ b := hR1.word_ne_finRotate r
  have hbc : b ≠ c := hR1.word_ne_finRotate r₁
  have hac : a ≠ c := fun h ↦ hne_rr₂ (G.word_injOn_selectedSet δ hr_mem hr₂_mem h)
  obtain ⟨-, hcard_compl⟩ := card_triple_and_compl hab hac hbc
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hcard_compl ▸ hk₂)
  have haS : a ∉ S := fun ha ↦ (Finset.mem_compl.mp (hSsub ha)) (by simp)
  have hbS : b ∉ S := fun hb ↦ (Finset.mem_compl.mp (hSsub hb)) (by simp)
  have hcS : c ∉ S := fun hc ↦ (Finset.mem_compl.mp (hSsub hc)) (by simp)
  have hcard_union : (S ∪ {a, c}).card = k + 2 := by
    have hdisj : Disjoint S {a, c} := Finset.disjoint_right.mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      exacts [haS, Finset.mem_singleton.mp hx' ▸ hcS]
    rw [Finset.card_union_of_disjoint hdisj, hScard, Finset.card_pair hac]
  refine ⟨deltaShift δ S, deltaShift_mem_hammingLayer_iff.mpr hScard,
    deltaShift δ (S ∪ {a, c}), deltaShift_mem_hammingLayer_iff.mpr hcard_union, ?_⟩
  rw [G.arcStateDigraph_adj]
  refine ⟨r, r₂, hne_rr₂, ?_, deltaShift_union_pair haS hcS hac⟩
  rw [isCyclicArc_def, openCyclicInterval_finRotate_finRotate (by omega) r]
  refine ⟨(G.mem_selectedSet_deltaShift_iff δ S r).mpr
    ⟨fun h ↦ (haS h).elim, fun h ↦ (h hr_mem).elim⟩,
    (G.mem_selectedSet_deltaShift_iff δ S r₂).mpr
      ⟨fun h ↦ (hcS h).elim, fun h ↦ (h hr₂_mem).elim⟩, ?_⟩
  rw [Finset.disjoint_singleton_right, G.mem_selectedSet_deltaShift_iff]
  exact fun h ↦ hbS (h.mpr hr₁_not)

/-- Reverse layer bridge: on an R1-reduced shadow $G$ with alternating state $\delta$ and
$1 \le k \le s - 3$, there is a directed arc in $A_G$ from some state in $L_{k+2}$ to some
state in $L_k$. -/
theorem exists_adj_hammingLayer_sub_two {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 3) :
    ∃ β ∈ hammingLayer δ (k + 2), ∃ α ∈ hammingLayer δ k, G.arcStateDigraph.Adj β α := by
  have hs : 3 < s := by omega
  obtain ⟨r, hr_compl⟩ := Finset.card_pos.mp (by rw [G.card_compl_selectedSet δ]; omega)
  have hr_not : r ∉ G.selectedSet δ := Finset.mem_compl.mp hr_compl
  let r₁ := finRotate (2 * s) r
  let r₂ := finRotate (2 * s) r₁
  have halt := (G.isAlternatingState_iff_selectedSet δ).mp hδ
  have hr₁_mem : r₁ ∈ G.selectedSet δ := (halt r).mpr hr_not
  have hr₂_not : r₂ ∉ G.selectedSet δ := fun h ↦ ((halt r₁).mp h) hr₁_mem
  have hne_rr₂ : r ≠ r₂ := (finRotate_finRotate_ne_self (by omega) r).symm
  let a := G.word r; let b := G.word r₁; let c := G.word r₂
  have hab : a ≠ b := hR1.word_ne_finRotate r
  have hbc : b ≠ c := hR1.word_ne_finRotate r₁
  have hac : a ≠ c := by
    have hr_c : r ∈ G.selectedSet (δ + allOnesState s) := by
      rwa [G.selectedSet_add_allOnesState, Finset.mem_compl]
    have hr₂_c : r₂ ∈ G.selectedSet (δ + allOnesState s) := by
      rwa [G.selectedSet_add_allOnesState, Finset.mem_compl]
    exact fun h ↦ hne_rr₂ (G.word_injOn_selectedSet (δ + allOnesState s) hr_c hr₂_c h)
  obtain ⟨hcard_abc, hcard_compl⟩ := card_triple_and_compl hab hac hbc
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (by omega : k - 1 ≤ (({a, b, c} : Finset (Fin s))ᶜ).card)
  have haT : a ∉ T := fun ha ↦ (Finset.mem_compl.mp (hTsub ha)) (by simp)
  have hbT : b ∉ T := fun hb ↦ (Finset.mem_compl.mp (hTsub hb)) (by simp)
  have hcT : c ∉ T := fun hc ↦ (Finset.mem_compl.mp (hTsub hc)) (by simp)
  have hcard_T_abc : (T ∪ {a, b, c}).card = k + 2 := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_left hTsub disjoint_compl_left),
      hTcard, hcard_abc]
    omega
  have hcard_T_b : (T ∪ {b}).card = k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hbT),
      hTcard, Finset.card_singleton]
    omega
  refine ⟨deltaShift δ (T ∪ {a, b, c}), deltaShift_mem_hammingLayer_iff.mpr hcard_T_abc,
    deltaShift δ (T ∪ {b}), deltaShift_mem_hammingLayer_iff.mpr hcard_T_b, ?_⟩
  rw [G.arcStateDigraph_adj]
  refine ⟨r, r₂, hne_rr₂, ?_, (deltaShift_union_triple_to_singleton haT hcT hab hac hbc).symm⟩
  rw [isCyclicArc_def, openCyclicInterval_finRotate_finRotate (by omega) r]
  have ha_mem : a ∈ T ∪ {a, b, c} := by simp
  have hb_mem : b ∈ T ∪ {a, b, c} := by simp
  have hc_mem : c ∈ T ∪ {a, b, c} := by simp
  refine ⟨(G.mem_selectedSet_deltaShift_iff δ (T ∪ {a, b, c}) r).mpr
    ⟨fun _ ↦ hr_not, fun _ ↦ ha_mem⟩,
    (G.mem_selectedSet_deltaShift_iff δ (T ∪ {a, b, c}) r₂).mpr
      ⟨fun _ ↦ hr₂_not, fun _ ↦ hc_mem⟩, ?_⟩
  rw [Finset.disjoint_singleton_right, G.mem_selectedSet_deltaShift_iff]
  exact fun h ↦ (h.mp hb_mem) hr₁_mem

/-- On an R1-reduced shadow $G$ with alternating state $\delta$ and $1 \le k \le s - 3$, the
layers `hammingLayer δ k` and `hammingLayer δ (k + 2)` lie in the same strongly connected
component of `G.arcStateDigraph`. -/
theorem toSCC_eq_of_mem_hammingLayer_add_two {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s - 3)
    {α β : Fin s → ZMod 2} (hα : α ∈ hammingLayer δ k) (hβ : β ∈ hammingLayer δ (k + 2)) :
    G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC β := by
  obtain ⟨α₁, hα₁, β₁, hβ₁, hadj₁⟩ := G.exists_adj_hammingLayer_add_two hR1 hδ hk₁ hk₂
  obtain ⟨β₂, hβ₂, α₂, hα₂, hadj₂⟩ := G.exists_adj_hammingLayer_sub_two hR1 hδ hk₁ hk₂
  have hk_hi : k ≤ s - 1 := by omega
  have hk2_lo : 1 ≤ k + 2 := by omega
  have hk2_hi : k + 2 ≤ s - 1 := by omega
  have hle₁ : G.arcStateDigraph.toSCC α ≤ G.arcStateDigraph.toSCC β := by
    rw [G.toSCC_eq_of_mem_hammingLayer hR1 hδ hk₁ hk_hi hα hα₁,
      G.toSCC_eq_of_mem_hammingLayer hR1 hδ hk2_lo hk2_hi hβ hβ₁]
    exact Digraph.toSCC_le_of_adj hadj₁
  have hle₂ : G.arcStateDigraph.toSCC β ≤ G.arcStateDigraph.toSCC α := by
    rw [G.toSCC_eq_of_mem_hammingLayer hR1 hδ hk2_lo hk2_hi hβ hβ₂,
      G.toSCC_eq_of_mem_hammingLayer hR1 hδ hk₁ hk_hi hα hα₂]
    exact Digraph.toSCC_le_of_adj hadj₂
  exact le_antisymm hle₁ hle₂

private lemma toSCC_eq_of_mem_internal_hammingLayers_le {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂' : k₂ ≤ s - 1) (hpar : k₁ % 2 = k₂ % 2) (hle : k₁ ≤ k₂)
    {α β : Fin s → ZMod 2} (hα : α ∈ hammingLayer δ k₁) (hβ : β ∈ hammingLayer δ k₂) :
    G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC β := by
  have haux : ∀ m : ℕ, k₁ + 2 * m ≤ s - 1 →
      ∀ {γ : Fin s → ZMod 2}, γ ∈ hammingLayer δ (k₁ + 2 * m) →
        G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC γ := by
    intro m; induction m with
    | zero => intro _ _ hγ; exact G.toSCC_eq_of_mem_hammingLayer hR1 hδ hk₁ (by omega) hα hγ
    | succ m ih =>
      intro hm γ hγ
      let k' := k₁ + 2 * m
      obtain ⟨ξ, hξ⟩ := hammingLayer_nonempty_of_le δ (k := k') (by omega)
      have hk_add : k₁ + 2 * (m + 1) = k' + 2 := by omega
      rw [hk_add] at hγ
      exact (ih (by omega) hξ).trans
        (G.toSCC_eq_of_mem_hammingLayer_add_two hR1 hδ (by omega) (by omega) hξ hγ)
  have hk₂_eq : k₂ = k₁ + 2 * ((k₂ - k₁) / 2) := by omega
  rw [hk₂_eq] at hβ hk₂'
  exact haux ((k₂ - k₁) / 2) hk₂' hβ

/-- All internal Hamming layers $L_{k_1}$ and $L_{k_2}$ ($1 \le k_1, k_2 \le s - 1$) of the
same index parity modulo $2$ relative to an alternating state $\delta$ on an R1-reduced shadow
$G$ lie in the same strongly connected component of `G.arcStateDigraph`. -/
theorem toSCC_eq_of_mem_internal_hammingLayers {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ s - 1) (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ s - 1)
    (hpar : k₁ % 2 = k₂ % 2) {α β : Fin s → ZMod 2}
    (hα : α ∈ hammingLayer δ k₁) (hβ : β ∈ hammingLayer δ k₂) :
    G.arcStateDigraph.toSCC α = G.arcStateDigraph.toSCC β := by
  rcases le_total k₁ k₂ with hle | hle
  · exact toSCC_eq_of_mem_internal_hammingLayers_le hR1 hδ hk₁ hk₂' hpar hle hα hβ
  · exact (toSCC_eq_of_mem_internal_hammingLayers_le hR1 hδ hk₂ hk₁' hpar.symm hle hβ hα).symm

/-- Mutual directed reachability in `G.arcStateDigraph` between any two states in same-parity
internal Hamming layers $L_{k_1}, L_{k_2}$ ($1 \le k_1, k_2 \le s - 1$). -/
theorem reflTransGen_of_mem_internal_hammingLayers {G : KnotShadow s} (hR1 : G.IsR1Reduced)
    {δ : Fin s → ZMod 2} (hδ : G.IsAlternatingState δ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁' : k₁ ≤ s - 1) (hk₂ : 1 ≤ k₂) (hk₂' : k₂ ≤ s - 1)
    (hpar : k₁ % 2 = k₂ % 2) {α β : Fin s → ZMod 2}
    (hα : α ∈ hammingLayer δ k₁) (hβ : β ∈ hammingLayer δ k₂) :
    Relation.ReflTransGen G.arcStateDigraph.Adj α β :=
  (Digraph.toSCC_eq_iff.mp
    (G.toSCC_eq_of_mem_internal_hammingLayers hR1 hδ hk₁ hk₁' hk₂ hk₂' hpar hα hβ)).1

end LayerBridges

section FigureEightLayerSanity

/-- Intended-domain verification on the $4$-crossing figure-eight shadow
`KnotShadow.figureEight`: its crossing digraph at `evenUnderAltState` is strongly connected,
and the odd internal layers $L_1$ and $L_3$ lie in a single strongly connected component of
`figureEight.arcStateDigraph`. -/
theorem isStronglyConnected_crossingDigraph_figureEight_and_layer_bridge :
    (figureEight.crossingDigraph figureEight.evenUnderAltState).IsStronglyConnected ∧
      ∀ α ∈ hammingLayer figureEight.evenUnderAltState 1,
        ∀ β ∈ hammingLayer figureEight.evenUnderAltState 3,
          figureEight.arcStateDigraph.toSCC α = figureEight.arcStateDigraph.toSCC β :=
  ⟨figureEight.isStronglyConnected_crossingDigraph (by decide) isR1Reduced_figureEight
      figureEight.isAlternatingState_evenUnderAltState,
    fun _ hα _ hβ ↦
      figureEight.toSCC_eq_of_mem_hammingLayer_add_two isR1Reduced_figureEight
        figureEight.isAlternatingState_evenUnderAltState (by decide) (by decide) hα hβ⟩

end FigureEightLayerSanity
end KnotShadow
end Papers.arxiv_2608_07319
