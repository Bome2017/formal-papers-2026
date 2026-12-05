module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Prabha, B. Sandhiya, Paul Manuel, "The
   Edge Geodesic Transversal Problem", arXiv:2610.36821, https://arxiv.org/abs/2610.36821.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_36821/README.md.
-/

public import Papers.arxiv_2610_36821.Defs
public import Papers.arxiv_2610_36821.Families

/-!
# Cartesian Product Layer Cuts and Ladder Graph Geodesic Transversals

This module formalizes general Cartesian-product fiber transversal bounds, path-layer edge cuts in
$P_n \mathbin{\square} H$, and the exact edge and vertex geodesic transversal numbers of ladder
graphs $L_n = P_n \mathbin{\square} K_2 \simeq P_2 \mathbin{\square} P_n$ for R. Prabha,
B. Sandhiya, and Paul Manuel, *The Edge Geodesic Transversal Problem*, `arXiv:2610.36821v1`, in
standard Lean axioms:

1. **Fiber transversals in binary Cartesian products $G \mathbin{\square} H$**:
   lifting a finite edge geodesic transversal of $H$ across all $V$-fibers
   (`boxProdLiftRightFinset`, `isEdgeGeodesicTransversal_boxProdLiftRightFinset`) and symmetrically
   across $W$-fibers (`boxProdLiftLeftFinset`, `isEdgeGeodesicTransversal_boxProdLiftLeftFinset`),
   yielding $\mathrm{gt}_e(G \mathbin{\square} H) \le |V| \cdot \mathrm{gt}_e(H)$
   (`edgeGeodesicTransversalNum_boxProd_le_card_mul_right`) and
   $\mathrm{gt}_e(G \mathbin{\square} H) \le \mathrm{gt}_e(G) \cdot |W|$
   (`edgeGeodesicTransversalNum_boxProd_le_mul_card_left`).
2. **Path-layer cuts in $P_n \mathbin{\square} H$ ($n \ge 2$)**:
   the size-$|W|$ horizontal layer cut `pathBoxLayerZeroCut` separating layer $0$ from layers
   $\{1, \dots, n - 1\}$, its two-component disconnection property
   (`isEdgeCut_pathBoxLayerZeroCut`, `hasTwoConnectedComponents_deleteEdges_pathBoxLayerZeroCut`),
   single-edge intersection with every maximal geodesic
   (`ncard_edgeSet_inter_pathBoxLayerZeroCut_of_isMaximalGeodesic`), and the general upper bound
   $\mathrm{gt}_e(P_n \mathbin{\square} H) \le |W|$
   (`edgeGeodesicTransversalNum_pathGraph_boxProd_le_card`).
3. **Edge and vertex geodesic transversal numbers of ladder graphs ($n \ge 2$)**:
   the size-$2$ layer cut `ladderLayerZeroCut`, two explicit edge-disjoint maximal geodesics
   `ladderGeodesicZero` and `ladderGeodesicOne` forming `ladderGeodesicPacking`, exact evaluations
   $\mathrm{gt}_e(L_n) = 2$ (`edgeGeodesicTransversalNum_ladderGraph`,
   `edgeGeodesicTransversalNum_pathTwo_boxProd_pathGraph`,
   `edgeGeodesicTransversalNum_pathGraph_boxProd_pathTwo`), edge packing number `2`
   (`edgeGeodesicPackingNum_ladderGraph`), and vertex geodesic transversal number
   $\mathrm{gt}(L_n) = 2$ (`geodesicTransversalNum_ladderGraph`,
   `geodesicTransversalNum_pathTwo_boxProd_pathGraph`).
4. **Degenerate base cases ($n = 0, 1$) and rail-cut contrast ($n \ge 3$)**:
   at $n = 1$, $L_1 \simeq_g K_2$ (`ladderGraphOneIsoTop`) gives
   $\mathrm{gt}_e(L_1) = \mathrm{gt}(L_1) = 1 \ne 2$, at $n = 0$ both equal $0$, and the
   $K_2$-rail cut `ladderRailCut` has cardinality $n$ (`card_ladderRailCut`, $\ne 2$ for
   $n \ge 3$).

## Main declarations

* **Cartesian-product fiber transversals**:
  `Papers.arxiv_2610_36821.boxProdLiftRightFinset`,
  `Papers.arxiv_2610_36821.boxProdLiftLeftFinset`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicTransversal_boxProdLiftRightFinset`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_boxProd_le_card_mul_right`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_boxProd_le_mul_card_left`.
* **Path-layer edge cuts**:
  `Papers.arxiv_2610_36821.pathBoxLayerZeroCut`,
  `Papers.arxiv_2610_36821.card_pathBoxLayerZeroCut`,
  `Papers.arxiv_2610_36821.coe_pathBoxLayerZeroCut`,
  `Papers.arxiv_2610_36821.isEdgeCut_pathBoxLayerZeroCut`,
  `Papers.arxiv_2610_36821.hasTwoConnectedComponents_deleteEdges_pathBoxLayerZeroCut`,
  `Papers.arxiv_2610_36821.ncard_edgeSet_inter_pathBoxLayerZeroCut_of_isMaximalGeodesic`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_pathGraph_boxProd_le_card`.
* **Ladder graph edge and vertex geodesic transversals**:
  `Papers.arxiv_2610_36821.ladderLayerZeroCut`,
  `Papers.arxiv_2610_36821.ladderGeodesicZero`,
  `Papers.arxiv_2610_36821.ladderGeodesicOne`,
  `Papers.arxiv_2610_36821.ladderGeodesicPacking`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicPacking_ladderGeodesicPacking`,
  `Papers.arxiv_2610_36821.edgeGeodesicPackingNum_ladderGraph`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_ladderGraph`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicTransversalSet_ladderLayerZeroCut`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_pathTwo_boxProd_pathGraph`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_pathGraph_boxProd_pathTwo`,
  `Papers.arxiv_2610_36821.ladderVertexLayerZero`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_ladderGraph`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_pathTwo_boxProd_pathGraph`.
* **Boundary sharpness and rail-cut contrast**:
  `Papers.arxiv_2610_36821.ladderGraphOneIsoTop`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_ladderGraph_one`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_ladderGraph_one_ne_two`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_ladderGraph_one`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_ladderGraph_one_ne_two`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_ladderGraph_zero`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_ladderGraph_zero`,
  `Papers.arxiv_2610_36821.ladderRailCut`,
  `Papers.arxiv_2610_36821.card_ladderRailCut`,
  `Papers.arxiv_2610_36821.card_ladderRailCut_ne_two`.

## Source correspondence

* Section 4 (`main.tex` line 155): definition of the ladder graph $L_n = P_2 \mathbin{\square} P_n$
  and $P_n \mathbin{\square} K_2$.
* Section 4, Corollary 2 (`main.tex` lines 431–436): edge-cut transversal argument and evaluation
  $\mathrm{gt}_e(L_n) = 2$ (alongside $\mathrm{gt}(L_n) = 2$) for $n \ge 2$.

## Formalization Notes

* Section 4, Corollary 2 (`arXiv:2610.36821` / `arXiv:2610.36821v1`, `main.tex` lines 431–436)
  writes `$gt(L_n)=2$` (omitting the subscript `$e$` on $gt_e$, while citing the edge-cut
  transversal proof of Corollary 1). Under the standard nondegeneracy threshold $n \ge 2$, both
  $\mathrm{gt}_e(L_n) = 2$ (`edgeGeodesicTransversalNum_ladderGraph`) and $\mathrm{gt}(L_n) = 2$
  (`geodesicTransversalNum_ladderGraph`) hold (at the degenerate single-edge base case $n = 1$,
  $L_1 \simeq K_2$ has $\mathrm{gt}_e(L_1) = \mathrm{gt}(L_1) = 1$). Note also that decomposing
  $L_n = P_n \mathbin{\square} K_2$ along the $K_2$ factor yields the rail cut of size $n$
  (`card_ladderRailCut`), whereas the size-$2$ cut satisfying the edge-cut transversal theorem is
  the path-layer cut `ladderLayerZeroCut` separating $K_2$ and $P_{n-1} \mathbin{\square} K_2$.
-/

@[expose] public section

namespace Papers.arxiv_2610_36821

/-! ### 1. Fiber Transversals in Binary Cartesian Products (`G □ H`) -/

section BoxProdFiberTransversal
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma ofBoxProdRight_boxProdRight_het [DecidableEq V] [DecidableRel H.Adj]
    {a : V} {b₁ b₂ : W} (w : H.Walk b₁ b₂) :
    (w.boxProdRight G a).ofBoxProdRight = w := by
  induction w with
  | nil => rfl
  | cons h q ih =>
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_right.mpr h)
      (q.boxProdRight G a)).ofBoxProdRight = SimpleGraph.Walk.cons h q
    rw [ofBoxProdRight_cons_right _ h, ih]

private lemma exists_mem_support_of_mem_support_ofBoxProdLeft [DecidableEq W] [DecidableRel G.Adj]
    {x y : V × W} {p : (G □ H).Walk x y} {a : V} (ha : a ∈ p.ofBoxProdLeft.support) :
    ∃ b : W, (a, b) ∈ p.support := by
  induction p with
  | @nil z =>
    rcases z with ⟨a₀, b₀⟩
    simp only [SimpleGraph.Walk.ofBoxProdLeft, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    subst ha
    exact ⟨b₀, by simp⟩
  | @cons u v _ h q ih =>
    rcases u with ⟨u₁, v₁⟩; rcases v with ⟨u₂, v₂⟩
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, hv⟩ | ⟨_, hu⟩
    · dsimp at hG hv; subst hv
      rw [ofBoxProdLeft_cons_left h hG, SimpleGraph.Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact ⟨v₁, by simp⟩
      · obtain ⟨b, hb⟩ := ih ha'
        exact ⟨b, SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hb⟩
    · dsimp at hu; subst hu
      rw [ofBoxProdLeft_cons_right h] at ha
      obtain ⟨b, hb⟩ := ih ha
      exact ⟨b, SimpleGraph.Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hb⟩

private lemma sym2_map_fiber_right_injective (v : V) :
    Function.Injective (Sym2.map fun w : W ↦ (v, w)) :=
  Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).2

private lemma sym2_map_fiber_left_injective (w : W) :
    Function.Injective (Sym2.map fun v : V ↦ (v, w)) :=
  Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj h).1

/-- Lift of a finite edge set `T : Finset (Sym2 W)` across all `V`-fibers `{v} × W` in `V × W`. -/
def boxProdLiftRightFinset (V : Type*) [Fintype V] [DecidableEq V] {W : Type*} [DecidableEq W]
    (T : Finset (Sym2 W)) : Finset (Sym2 (V × W)) :=
  Finset.univ.biUnion fun v : V ↦ T.image (Sym2.map fun w ↦ (v, w))

/-- Definitional expansion of `boxProdLiftRightFinset`. -/
theorem boxProdLiftRightFinset_def (V : Type*) [Fintype V] [DecidableEq V] {W : Type*}
    [DecidableEq W] (T : Finset (Sym2 W)) :
    boxProdLiftRightFinset V T =
      Finset.univ.biUnion fun v : V ↦ T.image (Sym2.map fun w ↦ (v, w)) := rfl

/-- Membership characterization for `boxProdLiftRightFinset`. -/
@[simp, grind =]
theorem mem_boxProdLiftRightFinset_iff [Fintype V] [DecidableEq V] [DecidableEq W]
    {T : Finset (Sym2 W)} {e : Sym2 (V × W)} :
    e ∈ boxProdLiftRightFinset V T ↔
      ∃ v : V, ∃ d ∈ T, Sym2.map (fun w ↦ (v, w)) d = e := by
  simp [boxProdLiftRightFinset]

/-- Exact cardinality of `boxProdLiftRightFinset V T`. -/
@[simp, grind =]
theorem card_boxProdLiftRightFinset (V : Type*) [Fintype V] [DecidableEq V] {W : Type*}
    [DecidableEq W] (T : Finset (Sym2 W)) :
    (boxProdLiftRightFinset V T).card = Fintype.card V * T.card := by
  rw [boxProdLiftRightFinset_def, Finset.card_biUnion]
  · simp [Finset.card_image_of_injective _ (sym2_map_fiber_right_injective _)]
  · intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨d₁, -, rfl⟩ := he₁
    obtain ⟨d₂, -, heq⟩ := he₂
    refine hne.symm ?_
    have hfst : (Sym2.map (fun w ↦ (v₂, w)) d₂).map Prod.fst =
        (Sym2.map (fun w ↦ (v₁, w)) d₁).map Prod.fst := congrArg (Sym2.map Prod.fst) heq
    refine Sym2.ind (fun b₁ b₂ ↦ ?_) d₁ hfst
    refine Sym2.ind (fun c₁ c₂ h ↦ ?_) d₂
    simpa [Sym2.map_mk] using h

/-- Upper bound `(boxProdLiftRightFinset V T).card ≤ Fintype.card V * T.card`. -/
theorem card_boxProdLiftRightFinset_le (V : Type*) [Fintype V] [DecidableEq V] {W : Type*}
    [DecidableEq W] (T : Finset (Sym2 W)) :
    (boxProdLiftRightFinset V T).card ≤ Fintype.card V * T.card :=
  (card_boxProdLiftRightFinset V T).le

/-- Lifting a finite edge geodesic transversal `T` of `H` across all fibers `v : V` yields an edge
geodesic transversal of `G □ H`. -/
theorem isEdgeGeodesicTransversal_boxProdLiftRightFinset [Fintype V] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) {H : SimpleGraph W} {T : Finset (Sym2 W)}
    (hT : IsEdgeGeodesicTransversal H (T : Set (Sym2 W))) :
    IsEdgeGeodesicTransversal (G □ H)
      (boxProdLiftRightFinset V T : Set (Sym2 (V × W))) := by
  classical
  refine ⟨fun e he ↦ ?_, fun x y p hp ↦ ?_⟩
  · rw [Finset.mem_coe, mem_boxProdLiftRightFinset_iff] at he
    obtain ⟨v, d, hdT, rfl⟩ := he
    have hdH : d ∈ H.edgeSet := hT.1 hdT
    refine Sym2.ind (fun b₁ b₂ hb ↦ ?_) d hdH
    rw [SimpleGraph.mem_edgeSet] at hb
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact SimpleGraph.boxProd_adj_right.mpr hb
  · have hpR : p.ofBoxProdRight.IsMaximalGeodesic := ((isMaximalGeodesic_boxProd_iff p).mp hp).2
    obtain ⟨d, hdp, hdT⟩ := hT.2 p.ofBoxProdRight hpR
    refine Sym2.ind (fun b₁ b₂ hbp hbT ↦ ?_) d hdp hdT
    obtain ⟨a, -, hap⟩ := exists_mem_edges_of_mem_edges_ofBoxProdRight hbp
    refine ⟨s((a, b₁), (a, b₂)), hap, ?_⟩
    rw [Finset.mem_coe, mem_boxProdLiftRightFinset_iff]
    exact ⟨a, s(b₁, b₂), hbT, rfl⟩

/-- On any binary Cartesian product `G □ H` with finite `V` and finite nontrivial connected `H`,
$\mathrm{gt}_e(G \mathbin{\square} H) \le |V| \cdot \mathrm{gt}_e(H)$. -/
theorem edgeGeodesicTransversalNum_boxProd_le_card_mul_right [Fintype V] [Finite W] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.Connected) :
    edgeGeodesicTransversalNum (G □ H) ≤ Fintype.card V * edgeGeodesicTransversalNum H := by
  classical
  obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hH
  calc
    edgeGeodesicTransversalNum (G □ H)
      ≤ (boxProdLiftRightFinset V T).card :=
        edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal
          (isEdgeGeodesicTransversal_boxProdLiftRightFinset G hT)
    _ = Fintype.card V * T.card := card_boxProdLiftRightFinset V T
    _ = Fintype.card V * edgeGeodesicTransversalNum H := by rw [hTcard]

/-- Lift of a finite edge set `S : Finset (Sym2 V)` across all `W`-fibers `V × {w}` in `V × W`. -/
def boxProdLiftLeftFinset {V : Type*} [DecidableEq V] (W : Type*) [Fintype W] [DecidableEq W]
    (S : Finset (Sym2 V)) : Finset (Sym2 (V × W)) :=
  Finset.univ.biUnion fun w : W ↦ S.image (Sym2.map fun v ↦ (v, w))

/-- Definitional expansion of `boxProdLiftLeftFinset`. -/
theorem boxProdLiftLeftFinset_def {V : Type*} [DecidableEq V] (W : Type*) [Fintype W]
    [DecidableEq W] (S : Finset (Sym2 V)) :
    boxProdLiftLeftFinset W S =
      Finset.univ.biUnion fun w : W ↦ S.image (Sym2.map fun v ↦ (v, w)) := rfl

/-- Membership characterization for `boxProdLiftLeftFinset`. -/
@[simp, grind =]
theorem mem_boxProdLiftLeftFinset_iff [DecidableEq V] [Fintype W] [DecidableEq W]
    {S : Finset (Sym2 V)} {e : Sym2 (V × W)} :
    e ∈ boxProdLiftLeftFinset W S ↔
      ∃ w : W, ∃ d ∈ S, Sym2.map (fun v ↦ (v, w)) d = e := by
  simp [boxProdLiftLeftFinset]

/-- Exact cardinality of `boxProdLiftLeftFinset W S`. -/
@[simp, grind =]
theorem card_boxProdLiftLeftFinset {V : Type*} [DecidableEq V] (W : Type*) [Fintype W]
    [DecidableEq W] (S : Finset (Sym2 V)) :
    (boxProdLiftLeftFinset W S).card = S.card * Fintype.card W := by
  rw [boxProdLiftLeftFinset_def, Finset.card_biUnion]
  · simp [Finset.card_image_of_injective _ (sym2_map_fiber_left_injective _), Nat.mul_comm]
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨d₁, -, rfl⟩ := he₁
    obtain ⟨d₂, -, heq⟩ := he₂
    refine hne.symm ?_
    have hsnd : (Sym2.map (fun v ↦ (v, w₂)) d₂).map Prod.snd =
        (Sym2.map (fun v ↦ (v, w₁)) d₁).map Prod.snd := congrArg (Sym2.map Prod.snd) heq
    refine Sym2.ind (fun a₁ a₂ ↦ ?_) d₁ hsnd
    refine Sym2.ind (fun c₁ c₂ h ↦ ?_) d₂
    simpa [Sym2.map_mk] using h

/-- Lifting a finite edge geodesic transversal `S` of `G` across all fibers `w : W` yields an edge
geodesic transversal of `G □ H`. -/
theorem isEdgeGeodesicTransversal_boxProdLiftLeftFinset [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} (H : SimpleGraph W) {S : Finset (Sym2 V)}
    (hS : IsEdgeGeodesicTransversal G (S : Set (Sym2 V))) :
    IsEdgeGeodesicTransversal (G □ H)
      (boxProdLiftLeftFinset W S : Set (Sym2 (V × W))) := by
  classical
  refine ⟨fun e he ↦ ?_, fun x y p hp ↦ ?_⟩
  · rw [Finset.mem_coe, mem_boxProdLiftLeftFinset_iff] at he
    obtain ⟨w, d, hdS, rfl⟩ := he
    have hdG : d ∈ G.edgeSet := hS.1 hdS
    refine Sym2.ind (fun a₁ a₂ ha ↦ ?_) d hdG
    rw [SimpleGraph.mem_edgeSet] at ha
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact SimpleGraph.boxProd_adj_left.mpr ha
  · have hpL : p.ofBoxProdLeft.IsMaximalGeodesic := ((isMaximalGeodesic_boxProd_iff p).mp hp).1
    obtain ⟨d, hdp, hdS⟩ := hS.2 p.ofBoxProdLeft hpL
    refine Sym2.ind (fun a₁ a₂ hap haS ↦ ?_) d hdp hdS
    obtain ⟨b, -, hbp⟩ := exists_mem_edges_of_mem_edges_ofBoxProdLeft hap
    refine ⟨s((a₁, b), (a₂, b)), hbp, ?_⟩
    rw [Finset.mem_coe, mem_boxProdLiftLeftFinset_iff]
    exact ⟨b, s(a₁, a₂), haS, rfl⟩

/-- Symmetric fiber bound on `G □ H`: when `G` is finite, nontrivial, and connected and `W` is
finite, $\mathrm{gt}_e(G \mathbin{\square} H) \le \mathrm{gt}_e(G) \cdot |W|$. -/
theorem edgeGeodesicTransversalNum_boxProd_le_mul_card_left [Finite V] [Nontrivial V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) :
    edgeGeodesicTransversalNum (G □ H) ≤ edgeGeodesicTransversalNum G * Fintype.card W := by
  rw [Iso.edgeGeodesicTransversalNum_eq (SimpleGraph.boxProdComm G H), Nat.mul_comm]
  exact edgeGeodesicTransversalNum_boxProd_le_card_mul_right hG

end BoxProdFiberTransversal

/-! ### 2. Path-Layer Edge Cuts in `SimpleGraph.pathGraph n □ H` (`2 ≤ n`) -/

section PathBoxLayerCut

private def pathGraphInduceComplZeroIso {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))ᶜ ≃g
      SimpleGraph.pathGraph (n - 1) where
  toFun x := ⟨x.1.val - 1, by
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    omega⟩
  invFun i := ⟨⟨i.val + 1, by omega⟩, by simp [Fin.ext_iff]⟩
  left_inv x := by
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    ext; dsimp; omega
  right_inv i := by ext; simp

  map_rel_iff' := by
    intro x y
    have hx0 : x.1.val ≠ 0 := fun h ↦ x.2 (Fin.ext h)
    have hy0 : y.1.val ≠ 0 := fun h ↦ y.2 (Fin.ext h)
    change (SimpleGraph.pathGraph (n - 1)).Adj ⟨x.1.val - 1, _⟩ ⟨y.1.val - 1, _⟩ ↔
      (SimpleGraph.pathGraph n).Adj x.1 y.1
    rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
    dsimp
    omega

private lemma connected_induce_pathGraph_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    ((SimpleGraph.pathGraph n).induce ({⟨0, hn⟩} : Set (Fin n))).Connected := by
  have _ : Nonempty ({⟨0, hn⟩} : Set (Fin n)) := ⟨⟨⟨0, hn⟩, rfl⟩⟩
  have hsub : Subsingleton ({⟨0, hn⟩} : Set (Fin n)) :=
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (hx.trans hy.symm)⟩
  exact ⟨fun u v ↦ by rw [hsub.elim u v]⟩

private lemma connected_induce_pathGraph_compl_zero {n : ℕ} (hn : 2 ≤ n) :
    ((SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))ᶜ).Connected :=
  (pathGraphInduceComplZeroIso hn).connected_iff.mpr
    (SimpleGraph.connected_pathGraph.mpr (by omega))

private lemma edgeCut_pathGraph_singleton_zero {n : ℕ} (hn : 2 ≤ n) :
    edgeCut (SimpleGraph.pathGraph n) ({⟨0, by omega⟩} : Set (Fin n)) =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext e
  refine Sym2.ind (fun a b ↦ ?_) e
  rw [mk_mem_edgeCut_iff, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj]
  simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff]
  omega

/-- The horizontal layer-`0` edge cut in `SimpleGraph.pathGraph n □ H` (`2 ≤ n`), consisting of all
edges `s((0, w), (1, w))` across `w : W`. -/
def pathBoxLayerZeroCut (n : ℕ) (hn : 2 ≤ n) (W : Type*) [Fintype W] [DecidableEq W] :
    Finset (Sym2 (Fin n × W)) :=
  Finset.univ.image fun w : W ↦ s((⟨0, by omega⟩, w), (⟨1, by omega⟩, w))

/-- Definitional expansion of `pathBoxLayerZeroCut`. -/
theorem pathBoxLayerZeroCut_def (n : ℕ) (hn : 2 ≤ n) (W : Type*) [Fintype W] [DecidableEq W] :
    pathBoxLayerZeroCut n hn W =
      Finset.univ.image fun w : W ↦ s((⟨0, by omega⟩, w), (⟨1, by omega⟩, w)) := rfl

/-- Membership characterization for `pathBoxLayerZeroCut`. -/
@[simp, grind =]
theorem mem_pathBoxLayerZeroCut_iff {n : ℕ} {hn : 2 ≤ n} {W : Type*} [Fintype W] [DecidableEq W]
    {e : Sym2 (Fin n × W)} :
    e ∈ pathBoxLayerZeroCut n hn W ↔
      ∃ w : W, s((⟨0, by omega⟩, w), (⟨1, by omega⟩, w)) = e := by
  simp [pathBoxLayerZeroCut]

/-- `pathBoxLayerZeroCut n hn W` has cardinality `Fintype.card W`. -/
@[simp, grind =]
theorem card_pathBoxLayerZeroCut (n : ℕ) (hn : 2 ≤ n) (W : Type*) [Fintype W] [DecidableEq W] :
    (pathBoxLayerZeroCut n hn W).card = Fintype.card W := by
  rw [pathBoxLayerZeroCut_def, Finset.card_image_of_injective, Finset.card_univ]
  intro w₁ w₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨h0, -⟩ | ⟨h01, -⟩
  · exact (Prod.mk.inj h0).2
  · exact absurd (congrArg Fin.val (Prod.mk.inj h01).1) (by dsimp; omega)

/-- As a set of edges, `pathBoxLayerZeroCut n hn W` coincides with the lifted horizontal edge cut
`edgeCut (SimpleGraph.pathGraph n □ H) (Prod.fst ⁻¹' {0})`. -/
theorem coe_pathBoxLayerZeroCut (n : ℕ) (hn : 2 ≤ n) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) :
    (pathBoxLayerZeroCut n hn W : Set (Sym2 (Fin n × W))) =
      edgeCut (SimpleGraph.pathGraph n □ H) (Prod.fst ⁻¹' {⟨0, by omega⟩}) := by
  ext e
  rw [Finset.mem_coe, mem_pathBoxLayerZeroCut_iff, mem_edgeCut_boxProd_fst_iff,
    edgeCut_pathGraph_singleton_zero hn, Set.mem_singleton_iff]
  refine Sym2.ind (fun ⟨i, w₁⟩ ⟨j, w₂⟩ ↦ ?_) e
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj, Sym2.map_mk]
  simp only [Sym2.eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    · exact ⟨Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr rfl), rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rcases hadj with ⟨-, rfl⟩ | ⟨-, hij⟩
      · exact ⟨w₁, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      · exfalso; have := congrArg Fin.val hij; dsimp at this; omega
    · rcases hadj with ⟨-, rfl⟩ | ⟨-, hij⟩
      · exact ⟨w₁, Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      · exfalso; have := congrArg Fin.val hij; dsimp at this; omega

/-- When `H` is connected and `2 ≤ n`, `pathBoxLayerZeroCut n hn W` is an edge cut of
`SimpleGraph.pathGraph n □ H`. -/
theorem isEdgeCut_pathBoxLayerZeroCut {n : ℕ} (hn : 2 ≤ n) {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} (hH : H.Connected) :
    IsEdgeCut (SimpleGraph.pathGraph n □ H)
      (pathBoxLayerZeroCut n hn W : Set (Sym2 (Fin n × W))) := by
  rw [coe_pathBoxLayerZeroCut n hn H]
  exact (hasTwoConnectedComponents_deleteEdges_boxProd_fst
    (connected_induce_pathGraph_singleton_zero (by omega))
    (connected_induce_pathGraph_compl_zero hn) hH).1

/-- When `H` is connected and `2 ≤ n`, deleting `pathBoxLayerZeroCut n hn W` disconnects
`SimpleGraph.pathGraph n □ H` into two connected components. -/
theorem hasTwoConnectedComponents_deleteEdges_pathBoxLayerZeroCut {n : ℕ} (hn : 2 ≤ n)
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} (hH : H.Connected) :
    HasTwoConnectedComponents
      ((SimpleGraph.pathGraph n □ H).deleteEdges
        (pathBoxLayerZeroCut n hn W : Set (Sym2 (Fin n × W)))) := by
  rw [coe_pathBoxLayerZeroCut n hn H]
  exact (hasTwoConnectedComponents_deleteEdges_boxProd_fst
    (connected_induce_pathGraph_singleton_zero (by omega))
    (connected_induce_pathGraph_compl_zero hn) hH).2

/-- Every maximal geodesic of `SimpleGraph.pathGraph n □ H` (`2 ≤ n`) intersects
`pathBoxLayerZeroCut n hn W` in a single edge. -/
theorem ncard_edgeSet_inter_pathBoxLayerZeroCut_of_isMaximalGeodesic {n : ℕ} (hn : 2 ≤ n)
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {x y : Fin n × W}
    {p : (SimpleGraph.pathGraph n □ H).Walk x y} (hp : p.IsMaximalGeodesic) :
    (p.edgeSet ∩ (pathBoxLayerZeroCut n hn W : Set (Sym2 (Fin n × W)))).ncard = 1 := by
  classical
  have hpL : p.ofBoxProdLeft.IsMaximalGeodesic := ((isMaximalGeodesic_boxProd_iff p).mp hp).1
  rw [coe_pathBoxLayerZeroCut n hn H, ncard_edgeSet_inter_edgeCut_boxProd_fst hpL.isPath.isTrail,
    edgeCut_pathGraph_singleton_zero hn]
  have hedg : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈
      (SimpleGraph.pathGraph n).edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have he₀ : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈ p.ofBoxProdLeft.edgeSet :=
    SimpleGraph.Walk.mem_edgeSet.mpr (mem_edges_of_isMaximalGeodesic_pathGraph hpL hedg)
  have hinter : p.ofBoxProdLeft.edgeSet ∩ {s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)} =
      {s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he₀)
  rw [hinter, Set.ncard_singleton]

/-- When `H` is connected and `2 ≤ n`, `pathBoxLayerZeroCut n hn W` is an edge geodesic transversal
of `SimpleGraph.pathGraph n □ H`. -/
theorem isEdgeGeodesicTransversal_pathBoxLayerZeroCut {n : ℕ} (hn : 2 ≤ n) {W : Type*}
    [Fintype W] [DecidableEq W] {H : SimpleGraph W} (hH : H.Connected) :
    IsEdgeGeodesicTransversal (SimpleGraph.pathGraph n □ H)
      (pathBoxLayerZeroCut n hn W : Set (Sym2 (Fin n × W))) :=
  isEdgeGeodesicTransversal_of_isEdgeCut (isEdgeCut_pathBoxLayerZeroCut hn hH)
    fun _ _ _ hp ↦ ncard_edgeSet_inter_pathBoxLayerZeroCut_of_isMaximalGeodesic hn hp

/-- For any finite connected graph `H` and `2 ≤ n`,
$\mathrm{gt}_e(P_n \mathbin{\square} H) \le |W|$. -/
theorem edgeGeodesicTransversalNum_pathGraph_boxProd_le_card {n : ℕ} (hn : 2 ≤ n) {W : Type*}
    [Fintype W] {H : SimpleGraph W} (hH : H.Connected) :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph n □ H) ≤ Fintype.card W := by
  classical
  simpa [card_pathBoxLayerZeroCut] using
    edgeGeodesicTransversalNum_le_card_of_isEdgeCut (isEdgeCut_pathBoxLayerZeroCut hn hH)
      (fun _ _ _ hp ↦ ncard_edgeSet_inter_pathBoxLayerZeroCut_of_isMaximalGeodesic hn hp)

end PathBoxLayerCut

/-! ### 3. Ladder Graph Edge Cut, Geodesic Packing, and $\mathrm{gt}_e(L_n) = 2$ -/

section LadderEdgeGeodesicTransversal

/-- The size-`2` horizontal layer-`0` edge cut of `ladderGraph n` (`2 ≤ n`), consisting of the two
rail edges joining layer `0` to layer `1`. -/
def ladderLayerZeroCut (n : ℕ) (hn : 2 ≤ n) : Finset (Sym2 (Fin n × Fin 2)) :=
  pathBoxLayerZeroCut n hn (Fin 2)

/-- Definitional expansion of `ladderLayerZeroCut`. -/
theorem ladderLayerZeroCut_def (n : ℕ) (hn : 2 ≤ n) :
    ladderLayerZeroCut n hn = pathBoxLayerZeroCut n hn (Fin 2) := rfl

/-- `ladderLayerZeroCut n hn` has cardinality `2`. -/
@[simp, grind =]
theorem card_ladderLayerZeroCut (n : ℕ) (hn : 2 ≤ n) :
    (ladderLayerZeroCut n hn).card = 2 := by
  simp [ladderLayerZeroCut]

/-- Explicit two-edge presentation of `ladderLayerZeroCut n hn`. -/
theorem ladderLayerZeroCut_eq_pair (n : ℕ) (hn : 2 ≤ n) :
    ladderLayerZeroCut n hn =
      {s((⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0)),
        s((⟨0, by omega⟩, 1), (⟨1, by omega⟩, 1))} := by
  ext e
  simp only [ladderLayerZeroCut, mem_pathBoxLayerZeroCut_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨b, rfl⟩; fin_cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Coercion of `ladderLayerZeroCut n hn` equals the horizontal layer-`0` edge cut of
`ladderGraph n`. -/
theorem coe_ladderLayerZeroCut (n : ℕ) (hn : 2 ≤ n) :
    (ladderLayerZeroCut n hn : Set (Sym2 (Fin n × Fin 2))) =
      edgeCut (ladderGraph n) (Prod.fst ⁻¹' {⟨0, by omega⟩}) :=
  coe_pathBoxLayerZeroCut n hn (⊤ : SimpleGraph (Fin 2))

/-- For `2 ≤ n`, `ladderLayerZeroCut n hn` is an edge cut of `ladderGraph n`. -/
theorem isEdgeCut_ladderLayerZeroCut {n : ℕ} (hn : 2 ≤ n) :
    IsEdgeCut (ladderGraph n) (ladderLayerZeroCut n hn : Set (Sym2 (Fin n × Fin 2))) :=
  isEdgeCut_pathBoxLayerZeroCut hn SimpleGraph.connected_top

/-- Deleting `ladderLayerZeroCut n hn` (`2 ≤ n`) disconnects `ladderGraph n` into two connected
components. -/
theorem hasTwoConnectedComponents_deleteEdges_ladderLayerZeroCut {n : ℕ} (hn : 2 ≤ n) :
    HasTwoConnectedComponents
      ((ladderGraph n).deleteEdges (ladderLayerZeroCut n hn : Set (Sym2 (Fin n × Fin 2)))) :=
  hasTwoConnectedComponents_deleteEdges_pathBoxLayerZeroCut hn SimpleGraph.connected_top

/-- Every maximal geodesic of `ladderGraph n` (`2 ≤ n`) intersects `ladderLayerZeroCut n hn` in
exactly one edge. -/
theorem ncard_edgeSet_inter_ladderLayerZeroCut_of_isMaximalGeodesic {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n × Fin 2} {p : (ladderGraph n).Walk x y} (hp : p.IsMaximalGeodesic) :
    (p.edgeSet ∩ (ladderLayerZeroCut n hn : Set (Sym2 (Fin n × Fin 2)))).ncard = 1 :=
  ncard_edgeSet_inter_pathBoxLayerZeroCut_of_isMaximalGeodesic hn hp

private lemma fin_two_ne_one_sub (b : Fin 2) : b ≠ 1 - b := by
  fin_cases b <;> decide

private lemma support_boxProdLeft {V W : Type*} {G : SimpleGraph V} (H : SimpleGraph W)
    {a₁ a₂ : V} (b : W) (p : G.Walk a₁ a₂) :
    (p.boxProdLeft H b).support = p.support.map fun a ↦ (a, b) :=
  SimpleGraph.Walk.support_map (G.boxProdLeft H b).toHom p

private lemma support_boxProdRight {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).support = p.support.map fun b ↦ (a, b) :=
  SimpleGraph.Walk.support_map (G.boxProdRight H a).toHom p

/-- Single-edge walk from `b` to `1 - b` in `⊤ : SimpleGraph (Fin 2)`. -/
def ladderRungWalk (b : Fin 2) : (⊤ : SimpleGraph (Fin 2)).Walk b (1 - b) :=
  SimpleGraph.Walk.cons
    ((SimpleGraph.top_adj b (1 - b)).mpr (by fin_cases b <;> decide))
    SimpleGraph.Walk.nil

/-- Definitional expansion of `ladderRungWalk`. -/
theorem ladderRungWalk_def (b : Fin 2) :
    ladderRungWalk b =
      SimpleGraph.Walk.cons
        ((SimpleGraph.top_adj b (1 - b)).mpr (by fin_cases b <;> decide))
        SimpleGraph.Walk.nil := rfl

private lemma isMaximalGeodesic_ladderRungWalk (b : Fin 2) :
    (ladderRungWalk b).IsMaximalGeodesic :=
  (isMaximalGeodesic_top_iff (ladderRungWalk b)).mpr ⟨fin_two_ne_one_sub b, rfl⟩

/-- Walk in `ladderGraph n` (`1 ≤ n`) from `(0, b)` to `(n - 1, 1 - b)` taking the rung at `0`
followed by rail `1 - b`. -/
def ladderRungFirstWalk (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    (ladderGraph n).Walk (⟨0, hn⟩, b) (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, 1 - b) :=
  ((ladderRungWalk b).boxProdRight (SimpleGraph.pathGraph n) ⟨0, hn⟩).append
    ((pathGraphSpanWalk n hn).boxProdLeft (⊤ : SimpleGraph (Fin 2)) (1 - b))

/-- Definitional expansion of `ladderRungFirstWalk`. -/
theorem ladderRungFirstWalk_def (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    ladderRungFirstWalk n hn b =
      ((ladderRungWalk b).boxProdRight (SimpleGraph.pathGraph n) ⟨0, hn⟩).append
        ((pathGraphSpanWalk n hn).boxProdLeft (⊤ : SimpleGraph (Fin 2)) (1 - b)) := rfl

/-- Walk in `ladderGraph n` (`1 ≤ n`) from `(0, b)` to `(n - 1, 1 - b)` traversing rail `b`
followed by the rung at `n - 1`. -/
def ladderRailFirstWalk (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    (ladderGraph n).Walk (⟨0, hn⟩, b) (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, 1 - b) :=
  ((pathGraphSpanWalk n hn).boxProdLeft (⊤ : SimpleGraph (Fin 2)) b).append
    ((ladderRungWalk b).boxProdRight (SimpleGraph.pathGraph n) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

/-- Definitional expansion of `ladderRailFirstWalk`. -/
theorem ladderRailFirstWalk_def (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    ladderRailFirstWalk n hn b =
      ((pathGraphSpanWalk n hn).boxProdLeft (⊤ : SimpleGraph (Fin 2)) b).append
        ((ladderRungWalk b).boxProdRight (SimpleGraph.pathGraph n)
          ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := rfl

private lemma isMaximalGeodesic_ladderRungFirstWalk (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    (ladderRungFirstWalk n hn b).IsMaximalGeodesic := by
  rw [isMaximalGeodesic_boxProd_iff]
  constructor
  · simp [ladderRungFirstWalk, isMaximalGeodesic_pathGraphSpanWalk]
  · rw [ladderRungFirstWalk, ofBoxProdRight_append, ofBoxProdRight_boxProdRight_het,
      ofBoxProdRight_boxProdLeft, SimpleGraph.Walk.append_nil]
    exact isMaximalGeodesic_ladderRungWalk b

private lemma isMaximalGeodesic_ladderRailFirstWalk (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    (ladderRailFirstWalk n hn b).IsMaximalGeodesic := by
  rw [isMaximalGeodesic_boxProd_iff]
  constructor
  · simp [ladderRailFirstWalk, isMaximalGeodesic_pathGraphSpanWalk]
  · rw [ladderRailFirstWalk, ofBoxProdRight_append, ofBoxProdRight_boxProdLeft,
      ofBoxProdRight_boxProdRight_het, SimpleGraph.Walk.nil_append]
    exact isMaximalGeodesic_ladderRungWalk b

private lemma edges_ladderRungFirstWalk (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    (ladderRungFirstWalk n hn b).edges =
      s((⟨0, hn⟩, b), (⟨0, hn⟩, 1 - b)) ::
        (pathGraphSpanWalk n hn).edges.map (Sym2.map fun a ↦ (a, 1 - b)) := by
  rw [ladderRungFirstWalk, SimpleGraph.Walk.edges_append, edges_boxProdRight, edges_boxProdLeft]
  rfl

private lemma edges_ladderRailFirstWalk (n : ℕ) (hn : 1 ≤ n) (b : Fin 2) :
    (ladderRailFirstWalk n hn b).edges =
      (pathGraphSpanWalk n hn).edges.map (Sym2.map fun a ↦ (a, b)) ++
        [s((⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, b),
          (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, 1 - b))] := by
  rw [ladderRailFirstWalk, SimpleGraph.Walk.edges_append, edges_boxProdLeft, edges_boxProdRight]
  rfl

private lemma mem_support_ladderRungFirstWalk_imp {n : ℕ} (hn : 1 ≤ n) {b : Fin 2}
    {z : Fin n × Fin 2} (hz : z ∈ (ladderRungFirstWalk n hn b).support) :
    z = (⟨0, hn⟩, b) ∨ z.2 = 1 - b := by
  rw [ladderRungFirstWalk, SimpleGraph.Walk.mem_support_append_iff, support_boxProdRight,
    support_boxProdLeft] at hz
  rcases hz with hzL | hzR
  · simp only [ladderRungWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hzL
    rcases hzL with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [List.mem_map] at hzR
    obtain ⟨_, -, rfl⟩ := hzR
    exact Or.inr rfl

private lemma mem_support_ladderRailFirstWalk_imp {n : ℕ} (hn : 1 ≤ n) {b : Fin 2}
    {z : Fin n × Fin 2} (hz : z ∈ (ladderRailFirstWalk n hn b).support) :
    z.2 = b ∨ z = (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, 1 - b) := by
  rw [ladderRailFirstWalk, SimpleGraph.Walk.mem_support_append_iff, support_boxProdLeft,
    support_boxProdRight] at hz
  rcases hz with hzL | hzR
  · rw [List.mem_map] at hzL
    obtain ⟨_, -, rfl⟩ := hzL
    exact Or.inl rfl
  · simp only [ladderRungWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hzR
    rcases hzR with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- First canonical maximal geodesic of `ladderGraph n` (`2 ≤ n`): takes the rung at `0` from
`(0, 0)` to `(0, 1)` and then traverses rail `1` to `(n - 1, 1)`. -/
def ladderGeodesicZero (n : ℕ) (hn : 2 ≤ n) :
    (ladderGraph n).Walk (⟨0, by omega⟩, 0) (⟨n - 1, by omega⟩, 1) :=
  ladderRungFirstWalk n (by omega) 0

/-- Definitional expansion of `ladderGeodesicZero`. -/
theorem ladderGeodesicZero_def (n : ℕ) (hn : 2 ≤ n) :
    ladderGeodesicZero n hn = ladderRungFirstWalk n (by omega) 0 := rfl

/-- `ladderGeodesicZero n hn` is a maximal geodesic of `ladderGraph n`. -/
theorem isMaximalGeodesic_ladderGeodesicZero (n : ℕ) (hn : 2 ≤ n) :
    (ladderGeodesicZero n hn).IsMaximalGeodesic :=
  isMaximalGeodesic_ladderRungFirstWalk n (by omega) 0

/-- Second canonical maximal geodesic of `ladderGraph n` (`2 ≤ n`): traverses rail `0` from
`(0, 0)` to `(n - 1, 0)` and then takes the rung at `n - 1` to `(n - 1, 1)`. -/
def ladderGeodesicOne (n : ℕ) (hn : 2 ≤ n) :
    (ladderGraph n).Walk (⟨0, by omega⟩, 0) (⟨n - 1, by omega⟩, 1) :=
  ladderRailFirstWalk n (by omega) 0

/-- Definitional expansion of `ladderGeodesicOne`. -/
theorem ladderGeodesicOne_def (n : ℕ) (hn : 2 ≤ n) :
    ladderGeodesicOne n hn = ladderRailFirstWalk n (by omega) 0 := rfl

/-- `ladderGeodesicOne n hn` is a maximal geodesic of `ladderGraph n`. -/
theorem isMaximalGeodesic_ladderGeodesicOne (n : ℕ) (hn : 2 ≤ n) :
    (ladderGeodesicOne n hn).IsMaximalGeodesic :=
  isMaximalGeodesic_ladderRailFirstWalk n (by omega) 0

/-- For `2 ≤ n`, `ladderGeodesicZero n hn` and `ladderGeodesicOne n hn` are mutually
edge-disjoint. -/
theorem disjoint_edges_ladderGeodesicZero_ladderGeodesicOne {n : ℕ} (hn : 2 ≤ n)
    {e : Sym2 (Fin n × Fin 2)} (he₀ : e ∈ (ladderGeodesicZero n hn).edges) :
    e ∉ (ladderGeodesicOne n hn).edges := by
  intro he₁
  rw [ladderGeodesicZero, edges_ladderRungFirstWalk, List.mem_cons, List.mem_map] at he₀
  rw [ladderGeodesicOne, edges_ladderRailFirstWalk, List.mem_append, List.mem_map,
    List.mem_singleton] at he₁
  have hsnd_rail : ∀ {c : Fin 2} (d : Sym2 (Fin n)),
      (Sym2.map (fun a : Fin n ↦ (a, c)) d).map Prod.snd = s(c, c) :=
    Sym2.ind fun _ _ ↦ rfl
  rcases he₀ with rfl | ⟨d₀, -, rfl⟩
  · rcases he₁ with ⟨d₁, -, heq⟩ | heq
    · have hsnd := congrArg (Sym2.map Prod.snd) heq
      rw [hsnd_rail] at hsnd
      simp [Sym2.map_mk] at hsnd
    · have hfst := congrArg (Sym2.map Prod.fst) heq
      simp only [Sym2.map_mk, Sym2.eq_iff, and_self, or_self, Fin.ext_iff] at hfst
      omega
  · rcases he₁ with ⟨d₁, -, heq⟩ | heq
    · have hsnd := congrArg (Sym2.map Prod.snd) heq
      rw [hsnd_rail, hsnd_rail] at hsnd
      exact absurd hsnd (by decide)
    · have hsnd := congrArg (Sym2.map Prod.snd) heq
      rw [hsnd_rail] at hsnd
      simp [Sym2.map_mk] at hsnd

/-- `ladderGeodesicZero n hn` and `ladderGeodesicOne n hn` are distinct walks for `2 ≤ n`. -/
theorem ladderGeodesicZero_ne_ladderGeodesicOne {n : ℕ} (hn : 2 ≤ n) :
    ladderGeodesicZero n hn ≠ ladderGeodesicOne n hn := by
  intro heq
  have hmem : s((⟨0, by omega⟩, (0 : Fin 2)), (⟨0, by omega⟩, 1)) ∈
      (ladderGeodesicZero n hn).edges := by
    rw [ladderGeodesicZero, edges_ladderRungFirstWalk]
    exact List.mem_cons_self
  exact disjoint_edges_ladderGeodesicZero_ladderGeodesicOne hn hmem (heq ▸ hmem)

/-- Explicit `2`-element edge-disjoint maximal geodesic packing of `ladderGraph n` (`2 ≤ n`). -/
def ladderGeodesicPacking (n : ℕ) (hn : 2 ≤ n) :
    Finset (Σ u v : Fin n × Fin 2, (ladderGraph n).Walk u v) :=
  Finset.cons
    ⟨(⟨0, by omega⟩, 0), (⟨n - 1, by omega⟩, 1), ladderGeodesicZero n hn⟩
    {⟨(⟨0, by omega⟩, 0), (⟨n - 1, by omega⟩, 1), ladderGeodesicOne n hn⟩}
    (by
      simp only [Finset.mem_singleton, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact ladderGeodesicZero_ne_ladderGeodesicOne hn)

/-- Definitional expansion of `ladderGeodesicPacking`. -/
theorem ladderGeodesicPacking_def (n : ℕ) (hn : 2 ≤ n) :
    ladderGeodesicPacking n hn =
      Finset.cons
        ⟨(⟨0, by omega⟩, 0), (⟨n - 1, by omega⟩, 1), ladderGeodesicZero n hn⟩
        {⟨(⟨0, by omega⟩, 0), (⟨n - 1, by omega⟩, 1), ladderGeodesicOne n hn⟩}
        (by
          simp only [Finset.mem_singleton, Sigma.mk.injEq, heq_eq_eq, true_and]
          exact ladderGeodesicZero_ne_ladderGeodesicOne hn) := rfl

/-- `ladderGeodesicPacking n hn` has cardinality `2`. -/
@[simp, grind =]
theorem card_ladderGeodesicPacking (n : ℕ) (hn : 2 ≤ n) :
    (ladderGeodesicPacking n hn).card = 2 := rfl

/-- `ladderGeodesicPacking n hn` is an edge geodesic packing of `ladderGraph n`. -/
theorem isEdgeGeodesicPacking_ladderGeodesicPacking (n : ℕ) (hn : 2 ≤ n) :
    IsEdgeGeodesicPacking (ladderGraph n) (ladderGeodesicPacking n hn : Set _) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq e hep heq ↦ ?_⟩
  · simp only [ladderGeodesicPacking, Finset.mem_coe, Finset.mem_cons, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact isMaximalGeodesic_ladderGeodesicZero n hn
    · exact isMaximalGeodesic_ladderGeodesicOne n hn
  · simp only [ladderGeodesicPacking, Finset.mem_coe, Finset.mem_cons,
      Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hpq rfl
    · exact disjoint_edges_ladderGeodesicZero_ladderGeodesicOne hn hep heq
    · exact disjoint_edges_ladderGeodesicZero_ladderGeodesicOne hn heq hep
    · exact hpq rfl

/-- For every `n ≥ 2`, the edge geodesic transversal number of `ladderGraph n` equals `2`. -/
theorem edgeGeodesicTransversalNum_ladderGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicTransversalNum (ladderGraph n) = 2 := by
  have heq := edgeGeodesicTransversalNum_eq_card_of_isEdgeCut
    (isEdgeCut_ladderLayerZeroCut hn)
    (fun _ _ _ hp ↦ ncard_edgeSet_inter_ladderLayerZeroCut_of_isMaximalGeodesic hn hp)
    ⟨ladderGeodesicPacking n hn, by simp, isEdgeGeodesicPacking_ladderGeodesicPacking n hn⟩
  rwa [card_ladderLayerZeroCut] at heq

/-- For every `n ≥ 2`, `ladderLayerZeroCut n hn` is an edge geodesic transversal set
($\mathrm{gt}_e$-set) of `ladderGraph n`. -/
theorem isEdgeGeodesicTransversalSet_ladderLayerZeroCut {n : ℕ} (hn : 2 ≤ n) :
    IsEdgeGeodesicTransversalSet (ladderGraph n) (ladderLayerZeroCut n hn) :=
  isEdgeGeodesicTransversalSet_of_isEdgeCut
    (isEdgeCut_ladderLayerZeroCut hn)
    (fun _ _ _ hp ↦ ncard_edgeSet_inter_ladderLayerZeroCut_of_isMaximalGeodesic hn hp)
    ⟨ladderGeodesicPacking n hn, by simp, isEdgeGeodesicPacking_ladderGeodesicPacking n hn⟩

/-- For every `n ≥ 2`, the maximum number of mutually edge-disjoint maximal geodesics in
`ladderGraph n` equals `2`. -/
theorem edgeGeodesicPackingNum_ladderGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicPackingNum (ladderGraph n) = 2 := by
  have _ : Nontrivial (Fin n × Fin 2) :=
    ⟨⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), by simp⟩⟩
  have hconn : (ladderGraph n).Connected := connected_ladderGraph.mpr (by omega)
  refine le_antisymm ?_ ?_
  · exact (edgeGeodesicPackingNum_le_edgeGeodesicTransversalNum hconn).trans_eq
      (edgeGeodesicTransversalNum_ladderGraph hn)
  · simpa using card_le_edgeGeodesicPackingNum hconn
      (isEdgeGeodesicPacking_ladderGeodesicPacking n hn)

/-- For every `n ≥ 2`, $\mathrm{gt}_e(P_n \mathbin{\square} P_2) = 2$. -/
theorem edgeGeodesicTransversalNum_pathGraph_boxProd_pathTwo {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph 2) = 2 :=
  (Iso.edgeGeodesicTransversalNum_eq (ladderGraphIsoPathBoxPath n).symm).trans
    (edgeGeodesicTransversalNum_ladderGraph hn)

/-- For every `n ≥ 2`, $\mathrm{gt}_e(P_2 \mathbin{\square} P_n) = 2$. -/
theorem edgeGeodesicTransversalNum_pathTwo_boxProd_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n) = 2 :=
  (Iso.edgeGeodesicTransversalNum_eq (ladderGraphIsoBoxComm n).symm).trans
    (edgeGeodesicTransversalNum_ladderGraph hn)

end LadderEdgeGeodesicTransversal

/-! ### 4. Vertex Geodesic Transversal Number $\mathrm{gt}(L_n) = 2$ (`2 ≤ n`) -/

section LadderVertexGeodesicTransversal

/-- The two vertices `(0, 0)` and `(0, 1)` of layer `0` in `ladderGraph n` (`1 ≤ n`). -/
def ladderVertexLayerZero (n : ℕ) (hn : 1 ≤ n) : Finset (Fin n × Fin 2) :=
  Finset.univ.image fun b : Fin 2 ↦ (⟨0, hn⟩, b)

/-- Definitional expansion of `ladderVertexLayerZero`. -/
theorem ladderVertexLayerZero_def (n : ℕ) (hn : 1 ≤ n) :
    ladderVertexLayerZero n hn = Finset.univ.image fun b : Fin 2 ↦ (⟨0, hn⟩, b) := rfl

/-- Membership characterization for `ladderVertexLayerZero`. -/
@[simp, grind =]
theorem mem_ladderVertexLayerZero_iff {n : ℕ} {hn : 1 ≤ n} {z : Fin n × Fin 2} :
    z ∈ ladderVertexLayerZero n hn ↔ z.1 = ⟨0, hn⟩ := by
  simp only [ladderVertexLayerZero, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hb⟩ ↦ hb ▸ rfl, fun hz ↦ ⟨z.2, Prod.ext hz.symm rfl⟩⟩

/-- `ladderVertexLayerZero n hn` has cardinality `2`. -/
@[simp, grind =]
theorem card_ladderVertexLayerZero (n : ℕ) (hn : 1 ≤ n) :
    (ladderVertexLayerZero n hn).card = 2 := by
  rw [ladderVertexLayerZero_def, Finset.card_image_of_injective, Finset.card_univ,
    Fintype.card_fin]
  intro _ _ h
  exact (Prod.mk.inj h).2

/-- Explicit pair presentation `{(0, 0), (0, 1)}` of `ladderVertexLayerZero n hn`. -/
theorem ladderVertexLayerZero_eq_pair (n : ℕ) (hn : 1 ≤ n) :
    ladderVertexLayerZero n hn = {(⟨0, hn⟩, 0), (⟨0, hn⟩, 1)} := by
  ext ⟨i, b⟩
  simp only [mem_ladderVertexLayerZero_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases b <;> simp

/-- For every `n ≥ 1`, `ladderVertexLayerZero n hn` is a vertex geodesic transversal of
`ladderGraph n`. -/
theorem isGeodesicTransversal_ladderVertexLayerZero {n : ℕ} (hn : 1 ≤ n) :
    (ladderGraph n).IsGeodesicTransversal (ladderVertexLayerZero n hn : Set (Fin n × Fin 2)) := by
  intro x y p hp
  have hpL : p.ofBoxProdLeft.IsMaximalGeodesic := ((isMaximalGeodesic_boxProd_iff p).mp hp).1
  have h0 : (⟨0, hn⟩ : Fin n) ∈ p.ofBoxProdLeft.support :=
    mem_support_of_isMaximalGeodesic_pathGraph hpL ⟨0, hn⟩
  obtain ⟨b, hb⟩ := exists_mem_support_of_mem_support_ofBoxProdLeft h0
  exact ⟨(⟨0, hn⟩, b), hb, Finset.mem_coe.mpr (mem_ladderVertexLayerZero_iff.mpr rfl)⟩

/-- For `2 ≤ n`, no single vertex hits every maximal geodesic of `ladderGraph n`. -/
theorem not_isGeodesicTransversal_ladderGraph_singleton {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n × Fin 2) :
    ¬ (ladderGraph n).IsGeodesicTransversal ({z} : Set (Fin n × Fin 2)) := by
  rcases z with ⟨i, b⟩
  intro htrans
  by_cases hi0 : i.val = 0
  · obtain ⟨w, hwp, hwz⟩ := htrans (ladderRailFirstWalk n (by omega) (1 - b))
      (isMaximalGeodesic_ladderRailFirstWalk n (by omega) (1 - b))
    rw [Set.mem_singleton_iff] at hwz
    subst hwz
    rcases mem_support_ladderRailFirstWalk_imp (by omega) hwp with hb_eq | hend
    · exact fin_two_ne_one_sub b hb_eq
    · have hi_eq : i.val = n - 1 := congrArg Fin.val (Prod.mk.inj hend).1
      omega
  · obtain ⟨w, hwp, hwz⟩ := htrans (ladderRungFirstWalk n (by omega) b)
      (isMaximalGeodesic_ladderRungFirstWalk n (by omega) b)
    rw [Set.mem_singleton_iff] at hwz
    subst hwz
    rcases mem_support_ladderRungFirstWalk_imp (by omega) hwp with hstart | hb_eq
    · exact hi0 (congrArg Fin.val (Prod.mk.inj hstart).1)
    · exact fin_two_ne_one_sub b hb_eq

/-- Lower bound `2 ≤ (ladderGraph n).geodesicTransversalNum` for `2 ≤ n`. -/
theorem two_le_geodesicTransversalNum_ladderGraph {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ (ladderGraph n).geodesicTransversalNum := by
  have _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  obtain ⟨S, hScard, hS⟩ := (ladderGraph n).exists_finset_card_eq_geodesicTransversalNum
  rw [← hScard]
  by_contra hlt
  have hle1 : S.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨z, hsub⟩
  have hsub_set : (S : Set (Fin n × Fin 2)) ⊆ {z} := by
    simpa using Finset.coe_subset.mpr hsub
  exact not_isGeodesicTransversal_ladderGraph_singleton hn z (hS.mono hsub_set)

/-- For every `n ≥ 2`, the vertex geodesic transversal number of `ladderGraph n` equals `2`. -/
theorem geodesicTransversalNum_ladderGraph {n : ℕ} (hn : 2 ≤ n) :
    (ladderGraph n).geodesicTransversalNum = 2 := by
  refine le_antisymm ?_ (two_le_geodesicTransversalNum_ladderGraph hn)
  calc
    (ladderGraph n).geodesicTransversalNum
      ≤ (ladderVertexLayerZero n (by omega)).card :=
        SimpleGraph.geodesicTransversalNum_le_of_isGeodesicTransversal
          (isGeodesicTransversal_ladderVertexLayerZero (by omega))
    _ = 2 := card_ladderVertexLayerZero n (by omega)

/-- For every `n ≥ 2`, `ladderVertexLayerZero n _ = {(0, 0), (0, 1)}` is a geodesic transversal set
($\mathrm{gt}$-set) of `ladderGraph n`. -/
theorem isGeodesicTransversalSet_ladderVertexLayerZero {n : ℕ} (hn : 2 ≤ n) :
    IsGeodesicTransversalSet (ladderGraph n) (ladderVertexLayerZero n (by omega)) :=
  ⟨isGeodesicTransversal_ladderVertexLayerZero (by omega),
    (card_ladderVertexLayerZero n (by omega)).trans (geodesicTransversalNum_ladderGraph hn).symm⟩

/-- For every `n ≥ 2`, $\mathrm{gt}(P_n \mathbin{\square} P_2) = 2$. -/
theorem geodesicTransversalNum_pathGraph_boxProd_pathTwo {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph 2).geodesicTransversalNum = 2 :=
  (ladderGraphIsoPathBoxPath n).symm.geodesicTransversalNum_eq.trans
    (geodesicTransversalNum_ladderGraph hn)

/-- For every `n ≥ 2`, $\mathrm{gt}(P_2 \mathbin{\square} P_n) = 2$. -/
theorem geodesicTransversalNum_pathTwo_boxProd_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).geodesicTransversalNum = 2 :=
  (ladderGraphIsoBoxComm n).symm.geodesicTransversalNum_eq.trans
    (geodesicTransversalNum_ladderGraph hn)

end LadderVertexGeodesicTransversal

/-! ### 5. Boundary Sharpness (`n = 0, 1`) and Rail-Cut Contrast (`3 ≤ n`) -/

section BoundaryAndRailCut

/-- Canonical graph isomorphism `ladderGraph 1 ≃g (⊤ : SimpleGraph (Fin 2))`. -/
def ladderGraphOneIsoTop : ladderGraph 1 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun x := x.2
  invFun b := (0, b)
  left_inv x := Prod.ext (Subsingleton.elim 0 x.1) rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨i, b₁⟩ ⟨j, b₂⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp

/-- Forward evaluation of `ladderGraphOneIsoTop`. -/
@[simp, grind =]
theorem ladderGraphOneIsoTop_apply (x : Fin 1 × Fin 2) :
    ladderGraphOneIsoTop x = x.2 := rfl

/-- Inverse evaluation of `ladderGraphOneIsoTop`. -/
@[simp, grind =]
theorem ladderGraphOneIsoTop_symm_apply (b : Fin 2) :
    ladderGraphOneIsoTop.symm b = (0, b) := rfl

/-- At `n = 1`, `edgeGeodesicTransversalNum (ladderGraph 1) = 1`. -/
@[grind =]
theorem edgeGeodesicTransversalNum_ladderGraph_one :
    edgeGeodesicTransversalNum (ladderGraph 1) = 1 :=
  (Iso.edgeGeodesicTransversalNum_eq ladderGraphOneIsoTop).trans
    edgeGeodesicTransversalNum_top_fin_two.2.2

/-- Sharpness of `2 ≤ n` in `edgeGeodesicTransversalNum_ladderGraph`: at `n = 1`,
`edgeGeodesicTransversalNum (ladderGraph 1) ≠ 2`. -/
theorem edgeGeodesicTransversalNum_ladderGraph_one_ne_two :
    edgeGeodesicTransversalNum (ladderGraph 1) ≠ 2 := by
  rw [edgeGeodesicTransversalNum_ladderGraph_one]; decide

/-- At `n = 1`, `(ladderGraph 1).geodesicTransversalNum = 1`. -/
@[grind =]
theorem geodesicTransversalNum_ladderGraph_one :
    (ladderGraph 1).geodesicTransversalNum = 1 :=
  ladderGraphOneIsoTop.geodesicTransversalNum_eq.trans
    (by simpa using geodesicTransversalNum_top_fin (n := 2) (by decide))

/-- Sharpness of `2 ≤ n` in `geodesicTransversalNum_ladderGraph`: at `n = 1`,
`(ladderGraph 1).geodesicTransversalNum ≠ 2`. -/
theorem geodesicTransversalNum_ladderGraph_one_ne_two :
    (ladderGraph 1).geodesicTransversalNum ≠ 2 := by
  rw [geodesicTransversalNum_ladderGraph_one]; decide

/-- At `n = 0`, `edgeGeodesicTransversalNum (ladderGraph 0) = 0`. -/
@[grind =]
theorem edgeGeodesicTransversalNum_ladderGraph_zero :
    edgeGeodesicTransversalNum (ladderGraph 0) = 0 :=
  edgeGeodesicTransversalNum_of_subsingleton (ladderGraph 0)

/-- At `n = 0`, `(ladderGraph 0).geodesicTransversalNum = 0`. -/
@[grind =]
theorem geodesicTransversalNum_ladderGraph_zero :
    (ladderGraph 0).geodesicTransversalNum = 0 := by
  have htrans : (ladderGraph 0).IsGeodesicTransversal
      ((∅ : Finset (Fin 0 × Fin 2)) : Set (Fin 0 × Fin 2)) :=
    fun x ↦ x.1.elim0
  exact Nat.eq_zero_of_le_zero
    (SimpleGraph.geodesicTransversalNum_le_of_isGeodesicTransversal htrans)

/-- Complete evaluation of `edgeGeodesicTransversalNum (ladderGraph n)` for all `n : ℕ`. -/
theorem edgeGeodesicTransversalNum_ladderGraph_eq (n : ℕ) :
    edgeGeodesicTransversalNum (ladderGraph n) =
      if n = 0 then 0 else if n = 1 then 1 else 2 := by
  rcases n with _ | _ | m
  · simp
  · simp [edgeGeodesicTransversalNum_ladderGraph_one]
  · simp [edgeGeodesicTransversalNum_ladderGraph (by omega : 2 ≤ m + 2)]

/-- Complete evaluation of `(ladderGraph n).geodesicTransversalNum` for all `n : ℕ`. -/
theorem geodesicTransversalNum_ladderGraph_eq (n : ℕ) :
    (ladderGraph n).geodesicTransversalNum =
      if n = 0 then 0 else if n = 1 then 1 else 2 := by
  rcases n with _ | _ | m
  · simp [geodesicTransversalNum_ladderGraph_zero]
  · simp [geodesicTransversalNum_ladderGraph_one]
  · simp [geodesicTransversalNum_ladderGraph (by omega : 2 ≤ m + 2)]

/-- Decidable adjacency relation on `ladderGraph n`. -/
instance instDecidableRelLadderGraphAdj (n : ℕ) : DecidableRel (ladderGraph n).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((SimpleGraph.pathGraph n).Adj x.1 y.1 ∧ x.2 = y.2 ∨
      (⊤ : SimpleGraph (Fin 2)).Adj x.2 y.2 ∧ x.1 = y.1))

/-- The `K_2`-rail edge cut of `ladderGraph n` separating rail `0` (`x.2 = 0`) from rail `1`
(`x.2 = 1`), consisting of all `n` rungs. -/
def ladderRailCut (n : ℕ) : Finset (Sym2 (Fin n × Fin 2)) :=
  edgeCutFinset (ladderGraph n) (Finset.univ.filter fun x : Fin n × Fin 2 ↦ x.2 = 0)

/-- Definitional expansion of `ladderRailCut`. -/
theorem ladderRailCut_def (n : ℕ) :
    ladderRailCut n =
      edgeCutFinset (ladderGraph n) (Finset.univ.filter fun x : Fin n × Fin 2 ↦ x.2 = 0) := rfl

/-- Explicit presentation of `ladderRailCut n` as the image of all `n` rungs `s((i, 0), (i, 1))`. -/
theorem ladderRailCut_eq_image (n : ℕ) :
    ladderRailCut n = Finset.univ.image fun i : Fin n ↦ s((i, 0), (i, 1)) := by
  ext e
  rw [ladderRailCut_def, mem_edgeCutFinset]
  have hset : ((Finset.univ.filter fun x : Fin n × Fin 2 ↦ x.2 = 0 : Finset _) :
      Set (Fin n × Fin 2)) = Prod.snd ⁻¹' {(0 : Fin 2)} := by
    ext x; simp
  rw [hset, mem_edgeCut_boxProd_snd_iff, Finset.mem_image]
  refine Sym2.ind (fun ⟨i, b₁⟩ ⟨j, b₂⟩ ↦ ?_) e
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj, Sym2.map_mk, mk_mem_edgeCut_iff]
  simp only [Finset.mem_univ, true_and, SimpleGraph.top_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hadj, hbne, hside⟩
    rcases hadj with ⟨-, hbeq⟩ | ⟨-, rfl⟩
    · exact absurd hbeq hbne
    · refine ⟨i, ?_⟩
      fin_cases b₁ <;> fin_cases b₂ <;> simp_all
  · rintro ⟨k, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩ <;> simp

/-- The `K_2`-rail cut `edgeCutFinset (ladderGraph n) (Finset.univ.filter fun x ↦ x.2 = 0)` has
cardinality `n` (one rung per path vertex). -/
@[grind =]
theorem card_edgeCutFinset_ladderGraph_rail (n : ℕ) :
    (edgeCutFinset (ladderGraph n)
      (Finset.univ.filter fun x : Fin n × Fin 2 ↦ x.2 = 0)).card = n := by
  rw [← ladderRailCut_def, ladderRailCut_eq_image, Finset.card_image_of_injective,
    Finset.card_univ, Fintype.card_fin]
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h, -⟩ | ⟨h, -⟩ <;> exact (Prod.mk.inj h).1

/-- `ladderRailCut n` has cardinality `n`. -/
@[simp, grind =]
theorem card_ladderRailCut (n : ℕ) : (ladderRailCut n).card = n :=
  card_edgeCutFinset_ladderGraph_rail n

/-- For `3 ≤ n`, the `K_2`-rail cut of `ladderGraph n` has cardinality `n ≠ 2`, contrasting with
the size-`2` horizontal path-layer cut `ladderLayerZeroCut`. -/
theorem card_ladderRailCut_ne_two {n : ℕ} (hn : 3 ≤ n) :
    (edgeCutFinset (ladderGraph n)
      (Finset.univ.filter fun x : Fin n × Fin 2 ↦ x.2 = 0)).card ≠ 2 := by
  rw [card_edgeCutFinset_ladderGraph_rail]; omega

end BoundaryAndRailCut

end Papers.arxiv_2610_36821
