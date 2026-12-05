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
public import Papers.arxiv_2610_36821.HypercubePacking

/-!
# Edge Geodesic Transversals and Packings of Stacked Prism Graphs

This module formalizes the edge geodesic transversal and edge geodesic packing structure of the
stacked prism graph $SP_{n,k} = P_n \mathbin{\square} C_k$ (`stackedPrismGraph n k`) and its
transposed presentation $Y_{k,n} = C_k \mathbin{\square} P_n$ for $n \ge 2$ and $k \ge 3$ in R.
Prabha, B. Sandhiya, and Paul Manuel, *The Edge Geodesic Transversal Problem*,
`arXiv:2610.36821v1`, together with the sharp regime characterization, complete even-cycle and
$2$-layer formulas, and counterexamples, under standard Lean axioms:

1. **Layer-0 vertical edge cut and universal upper bounds**: `stackedPrismLayerZeroCut` of
   cardinality `k`, `isEdgeCut_stackedPrismLayerZeroCut`,
   `hasTwoConnectedComponents_deleteEdges_stackedPrismLayerZeroCut`, unique intersection with every
   maximal geodesic (`ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic`), the cut
   bound $\mathrm{gt}_e(SP_{n,k}) \le k$ (`edgeGeodesicTransversalNum_stackedPrismGraph_le_left`),
   and horizontal cycle-layer lifting bounds
   $\mathrm{gt}_e(SP_{n,k}) \le \min(k, n \cdot \mathrm{gt}_e(C_k))$, yielding
   $\mathrm{gt}_e(SP_{n,k}) \le \min(k, 2n)$ for even $k \ge 4$ and
   $\mathrm{gt}_e(SP_{n,k}) \le \min(k, 3n)$ for odd $k \ge 3$.
2. **Exact characterization of the packing hypothesis**: cycle-edge counting bound
   $|\mathcal{F}| \cdot \lfloor k / 2 \rfloor \le nk$
   (`card_mul_div_le_of_isEdgeGeodesicPacking_stackedPrismGraph`), explicit $k$-element staircase
   packing `stackedPrismStaircasePacking` whenever $\lfloor k / 2 \rfloor \le n$, equivalence
   `exists_packing_card_ge_stackedPrismGraph_iff` and
   `edgeGeodesicPackingNum_stackedPrismGraph_eq_iff`, and exact evaluation
   $\mathrm{gt}_e(SP_{n,k}) = k$ whenever $\lfloor k / 2 \rfloor \le n$
   (`edgeGeodesicTransversalNum_stackedPrismGraph_eq_of_div_le`).
3. **Exact closed-form formula for all even cycles ($n \ge 2$, $k \ge 4$ even)**: explicit packing
   `stackedPrismEvenPacking` of size $\min(k, 2n)$ proving
   $\mathrm{gt}_e(SP_{n,k}) = \min(k, 2n)$ (`edgeGeodesicTransversalNum_stackedPrismGraph_of_even`),
   so $\mathrm{gt}_e(SP_{n,k}) = k \iff k \le 2n$.
4. **Exact formula for prisms $SP_{2,k}$, odd-$k$ counterexamples, and vertex $\mathrm{gt}$**:
   sharp lower bound $\min(k, 6) \le \mathrm{gt}_e(SP_{2,k})$ for odd $k \ge 3$, exact evaluation
   $\mathrm{gt}_e(SP_{2,k}) = \min(k, 6)$ for odd $k \ge 3$ (so $\mathrm{gt}_e(SP_{2,k}) = k$ iff
   $k \le 5$), strict inequality $\mathrm{gt}_e(SP_{n,k}) < k$ whenever $k \ge 3$ is odd and
   $3n < k$, concrete counterexamples at $(n, k) \in \{(2, 6), (2, 7), (2, 8)\}$, and the
   isomorphism $SP_{2,4} \simeq_g Q_3$ (`stackedPrismTwoFourIsoHypercubeThree`) establishing
   $\mathrm{gt}(SP_{2,4}) = 3 \ne 4 = \mathrm{gt}_e(SP_{2,4})$.

## Main declarations

* **Layer-0 cut and upper bounds**: `Papers.arxiv_2610_36821.stackedPrismLayerZeroCut`,
  `Papers.arxiv_2610_36821.card_stackedPrismLayerZeroCut`,
  `Papers.arxiv_2610_36821.isEdgeCut_stackedPrismLayerZeroCut`,
  `Papers.arxiv_2610_36821.hasTwoConnectedComponents_deleteEdges_stackedPrismLayerZeroCut`,
  `Papers.arxiv_2610_36821.ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_le_left`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_le_mul`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_le_min`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_le_min_even`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_le_min_odd`.
* **Staircase packing and packing-threshold equivalence**:
  `Papers.arxiv_2610_36821.card_mul_div_le_of_isEdgeGeodesicPacking_stackedPrismGraph`,
  `Papers.arxiv_2610_36821.stackedPrismStaircasePacking`,
  `Papers.arxiv_2610_36821.exists_packing_card_ge_stackedPrismGraph_iff`,
  `Papers.arxiv_2610_36821.edgeGeodesicPackingNum_stackedPrismGraph_eq_iff`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_eq_of_div_le`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicTransversalSet_stackedPrismLayerZeroCut`.
* **Even-cycle exact formula**: `Papers.arxiv_2610_36821.stackedPrismEvenPacking`,
  `Papers.arxiv_2610_36821.edgeGeodesicPackingNum_stackedPrismGraph_of_even`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_of_even`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_eq_iff_of_even`.
* **$2$-layer prism formula and counterexamples**:
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_two_of_odd`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_two`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_two_eq_iff`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_lt_of_odd`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_two_six`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_two_seven`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_stackedPrismGraph_two_eight`,
  `Papers.arxiv_2610_36821.stackedPrismTwoFourIsoHypercubeThree`,
  `Papers.arxiv_2610_36821.geodesicTransversalNum_stackedPrismGraph_two_four`.

## Source correspondence

* Section 4, definition of stacked prism (`main.tex` line 155) and Corollary 3 (`main.tex`
  lines 438–443).

## Formalization Notes

* Section 4, Corollary 3 (`arXiv:2610.36821v1`, `main.tex` lines 438–443) states that for a stacked
  prism $SP_{n,k} = P_n \mathbin{\square} C_k$ ($n > 1$, $k \ge 3$), "$gt(SP_{n,k}) = k$" with proof
  "identical to that of Corollary 1" (applying the Edge-Cut Transversal Theorem, Theorem 5, to a
  $k$-edge inter-layer cut).
  1. Notation: the vertex parameter satisfies $\mathrm{gt}(SP_{2,4}) = \mathrm{gt}(Q_3) = 3 \ne 4$
     (`geodesicTransversalNum_stackedPrismGraph_two_four_ne`).
  2. Edge parameter $\mathrm{gt}_e(SP_{n,k})$: every maximal geodesic in $SP_{n,k}$ traverses
     $\lfloor k / 2 \rfloor$ cycle-direction edges while $SP_{n,k}$ has $nk$ cycle-direction edges
     in total, so $SP_{n,k}$ admits $k$ mutually edge-disjoint maximal geodesics if and only if
     $\lfloor k / 2 \rfloor \le n$ (`exists_packing_card_ge_stackedPrismGraph_iff`), under which
     $\mathrm{gt}_e(SP_{n,k}) = k$ holds
     (`edgeGeodesicTransversalNum_stackedPrismGraph_eq_of_div_le`). When
     $\lfloor k / 2 \rfloor > n$, lifting a minimum edge geodesic transversal of $C_k$ to all $n$
     layers gives $\mathrm{gt}_e(SP_{n,k}) = \min(k, 2n) < k$ for all even $k > 2n$ (e.g.
     $\mathrm{gt}_e(SP_{2,6}) = 4 \ne 6$ and $\mathrm{gt}_e(SP_{2,8}) = 4 \ne 8$) and
     $\mathrm{gt}_e(SP_{n,k}) \le \min(k, 3n) < k$ for all odd $k > 3n$ (e.g.
     $\mathrm{gt}_e(SP_{2,7}) = 6 \ne 7$).
-/

@[expose] public section

namespace Papers.arxiv_2610_36821

/-! ### 1. Layer-0 Edge Cut and Universal Upper Bounds -/

section LayerZeroCutAndUpperBounds

/-- The layer-0 vertical edge cut of `stackedPrismGraph n k` (`2 ≤ n`), consisting of the `k` edges
joining `(0, x)` and `(1, x)` across each cycle vertex `x : Fin k`. -/
def stackedPrismLayerZeroCut (n k : ℕ) (hn : 2 ≤ n) : Finset (Sym2 (Fin n × Fin k)) :=
  Finset.univ.image fun x : Fin k ↦ s((⟨0, by omega⟩, x), (⟨1, by omega⟩, x))

/-- Definitional expansion of `stackedPrismLayerZeroCut`. -/
theorem stackedPrismLayerZeroCut_def (n k : ℕ) (hn : 2 ≤ n) :
    stackedPrismLayerZeroCut n k hn =
      Finset.univ.image fun x : Fin k ↦ s((⟨0, by omega⟩, x), (⟨1, by omega⟩, x)) := rfl

/-- Membership characterization for `stackedPrismLayerZeroCut`. -/
@[simp, grind =]
theorem mem_stackedPrismLayerZeroCut_iff {n k : ℕ} (hn : 2 ≤ n) {e : Sym2 (Fin n × Fin k)} :
    e ∈ stackedPrismLayerZeroCut n k hn ↔
      ∃ x : Fin k, e = s((⟨0, by omega⟩, x), (⟨1, by omega⟩, x)) := by
  simp [stackedPrismLayerZeroCut, eq_comm]

private lemma stackedPrism_layerZeroEdge_injective {n k : ℕ} (hn : 2 ≤ n) :
    Function.Injective
      (fun x : Fin k ↦ (s((⟨0, by omega⟩, x), (⟨1, by omega⟩, x)) : Sym2 (Fin n × Fin k))) := by
  intro x y hxy
  rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact congrArg Prod.snd h1
  · exfalso
    have h01 : (0 : ℕ) = 1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
    omega

/-- `stackedPrismLayerZeroCut n k hn` has cardinality `k`. -/
@[simp, grind =]
theorem card_stackedPrismLayerZeroCut (n k : ℕ) (hn : 2 ≤ n) :
    (stackedPrismLayerZeroCut n k hn).card = k := by
  rw [stackedPrismLayerZeroCut,
    Finset.card_image_of_injective _ (stackedPrism_layerZeroEdge_injective hn),
    Finset.card_univ, Fintype.card_fin]

private lemma stackedPrism_length_pathGraphStepWalk {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n) (hij : i.val + d = j.val),
      (pathGraphStepWalk d i j hij).length = d
  | 0, _, _, _ => by simp [pathGraphStepWalk]
  | d + 1, i, j, hij => by
    simp [pathGraphStepWalk, stackedPrism_length_pathGraphStepWalk d ⟨i.val + 1, by omega⟩ j]

private lemma stackedPrism_mem_edges_pathGraphStepWalk_iff {n : ℕ} :
    ∀ (d : ℕ) (i j : Fin n) (hij : i.val + d = j.val) (e : Sym2 (Fin n)),
      e ∈ (pathGraphStepWalk d i j hij).edges ↔
        ∃ (m : ℕ) (_ : m < d), e = s((⟨i.val + m, by omega⟩ : Fin n), ⟨i.val + m + 1, by omega⟩)
  | 0, _, _, _, _ => by simp [pathGraphStepWalk]
  | d + 1, i, j, hij, e => by
    simp only [pathGraphStepWalk, SimpleGraph.Walk.edges_cons, List.mem_cons,
      stackedPrism_mem_edges_pathGraphStepWalk_iff d ⟨i.val + 1, by omega⟩ j (by dsimp; omega)]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ d, by simp⟩
      · refine ⟨m + 1, Nat.succ_lt_succ hm, ?_⟩
        rw [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    · rintro ⟨m, hm, rfl⟩
      cases m with
      | zero => exact Or.inl (by simp)
      | succ m' =>
        refine Or.inr ⟨m', Nat.lt_of_succ_lt_succ hm, ?_⟩
        rw [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

private lemma stackedPrism_connected_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).Connected := by
  let v₀ : Fin n := ⟨0, hn⟩
  have _ : Nonempty (Fin n) := ⟨v₀⟩
  have hreach : ∀ j : Fin n, (SimpleGraph.pathGraph n).Reachable v₀ j :=
    fun j ↦ ⟨pathGraphStepWalk j.val v₀ j (by simp [v₀])⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma stackedPrism_induce_singleton_zero_connected {n : ℕ} (hn : 2 ≤ n) :
    ((SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))).Connected := by
  have _ : Nonempty ↥({⟨0, by omega⟩} : Set (Fin n)) := ⟨⟨⟨0, by omega⟩, rfl⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hu hv
  subst hu; subst hv
  exact SimpleGraph.Reachable.rfl

private lemma stackedPrism_induce_compl_zero_connected {n : ℕ} (hn : 2 ≤ n) :
    ((SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))ᶜ).Connected := by
  let v₁ : ↥(({⟨0, by omega⟩} : Set (Fin n))ᶜ) := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have _ : Nonempty ↥(({⟨0, by omega⟩} : Set (Fin n))ᶜ) := ⟨v₁⟩
  have hreach_from : ∀ (d : ℕ) (b : Fin n) (_ : 1 + d = b.val)
      (hbm : b ∈ ({⟨0, by omega⟩} : Set (Fin n))ᶜ),
      ((SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))ᶜ).Reachable
        v₁ ⟨b, hbm⟩ := by
    intro d
    induction d with
    | zero =>
      intro b hb hbm
      have hb1 : (⟨b, hbm⟩ : ↥(({⟨0, by omega⟩} : Set (Fin n))ᶜ)) = v₁ :=
        Subtype.ext (Fin.ext (by dsimp [v₁]; omega))
      rw [hb1]
    | succ d' ih =>
      intro b hb hbm
      let a : Fin n := ⟨1 + d', by omega⟩
      have ham : a ∈ ({⟨0, by omega⟩} : Set (Fin n))ᶜ := by simp [a, Fin.ext_iff]
      have hadj : ((SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))ᶜ).Adj
          ⟨a, ham⟩ ⟨b, hbm⟩ := by
        change (SimpleGraph.pathGraph n).Adj a b
        exact SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [a]; omega))
      exact (ih a rfl ham).trans hadj.reachable
  have hreach : ∀ u : ↥(({⟨0, by omega⟩} : Set (Fin n))ᶜ),
      ((SimpleGraph.pathGraph n).induce ({⟨0, by omega⟩} : Set (Fin n))ᶜ).Reachable v₁ u := by
    rintro ⟨j, hj⟩
    have hj1 : 1 ≤ j.val := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fin.ext_iff] at hj
      omega
    exact hreach_from (j.val - 1) j (by omega) hj
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma stackedPrism_edgeCut_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    edgeCut (SimpleGraph.pathGraph n) ({⟨0, by omega⟩} : Set (Fin n)) =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext e
  refine Sym2.ind (fun a b ↦ ?_) e
  simp only [mk_mem_edgeCut_iff, Set.mem_singleton_iff, Sym2.eq_iff, SimpleGraph.pathGraph_adj,
    Fin.ext_iff]
  omega

private lemma stackedPrism_coe_layerZeroCut_eq_edgeCut {n k : ℕ} (hn : 2 ≤ n) :
    (stackedPrismLayerZeroCut n k hn : Set (Sym2 (Fin n × Fin k))) =
      edgeCut (stackedPrismGraph n k) (Prod.fst ⁻¹' ({⟨0, by omega⟩} : Set (Fin n))) := by
  ext e
  rw [Finset.mem_coe, mem_stackedPrismLayerZeroCut_iff, mem_edgeCut_boxProd_fst_iff,
    stackedPrism_edgeCut_pathGraph_zero hn, Set.mem_singleton_iff]
  refine Sym2.ind (fun ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ ↦ ?_) e
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj, Sym2.map_mk]
  constructor
  · rintro ⟨x, hx⟩
    rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), rfl⟩, rfl⟩
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨Or.inl ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr rfl), rfl⟩, Sym2.eq_swap⟩
  · rintro ⟨hadj, hfst⟩
    rcases Sym2.eq_iff.mp hfst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hadj with ⟨_, hx⟩ | ⟨_, h01⟩
      · dsimp at hx; subst hx; exact ⟨x₁, rfl⟩
      · exfalso; have hv : (0 : ℕ) = 1 := congrArg Fin.val h01; omega
    · rcases hadj with ⟨_, hx⟩ | ⟨_, h10⟩
      · dsimp at hx; subst hx; exact ⟨x₁, Sym2.eq_swap⟩
      · exfalso; have hv : (1 : ℕ) = 0 := congrArg Fin.val h10; omega

/-- For `2 ≤ n` and `3 ≤ k`, `stackedPrismLayerZeroCut n k hn` is an edge cut of
`stackedPrismGraph n k`. -/
theorem isEdgeCut_stackedPrismLayerZeroCut {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    IsEdgeCut (stackedPrismGraph n k)
      (stackedPrismLayerZeroCut n k hn : Set (Sym2 (Fin n × Fin k))) := by
  rw [stackedPrism_coe_layerZeroCut_eq_edgeCut hn]
  exact (hasTwoConnectedComponents_deleteEdges_boxProd_fst
    (stackedPrism_induce_singleton_zero_connected hn)
    (stackedPrism_induce_compl_zero_connected hn)
    (connected_cycleGraph_iff.mpr (by omega))).1

/-- For `2 ≤ n` and `3 ≤ k`, deleting `stackedPrismLayerZeroCut n k hn` splits
`stackedPrismGraph n k` into two connected components. -/
theorem hasTwoConnectedComponents_deleteEdges_stackedPrismLayerZeroCut {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) :
    HasTwoConnectedComponents
      ((stackedPrismGraph n k).deleteEdges
        (stackedPrismLayerZeroCut n k hn : Set (Sym2 (Fin n × Fin k)))) := by
  rw [stackedPrism_coe_layerZeroCut_eq_edgeCut hn]
  exact (hasTwoConnectedComponents_deleteEdges_boxProd_fst
    (stackedPrism_induce_singleton_zero_connected hn)
    (stackedPrism_induce_compl_zero_connected hn)
    (connected_cycleGraph_iff.mpr (by omega))).2

/-- Every maximal geodesic in `stackedPrismGraph n k` (`2 ≤ n`, `3 ≤ k`) intersects
`stackedPrismLayerZeroCut n k hn` in a single edge. -/
theorem ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) {u v : Fin n × Fin k} {p : (stackedPrismGraph n k).Walk u v}
    (hp : p.IsMaximalGeodesic) :
    (p.edgeSet ∩ (stackedPrismLayerZeroCut n k hn : Set (Sym2 (Fin n × Fin k)))).ncard = 1 := by
  classical
  have _ := hk
  obtain ⟨hpL, -⟩ := (isMaximalGeodesic_boxProd_iff p).mp hp
  rw [stackedPrism_coe_layerZeroCut_eq_edgeCut hn,
    ncard_edgeSet_inter_edgeCut_boxProd_fst hpL.isPath.isTrail,
    stackedPrism_edgeCut_pathGraph_zero hn]
  have hedge01 : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈
      (SimpleGraph.pathGraph n).edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  have hmem : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈ p.ofBoxProdLeft.edges :=
    mem_edges_of_isMaximalGeodesic_pathGraph hpL hedge01
  have hinter : p.ofBoxProdLeft.edgeSet ∩ {s(⟨0, by omega⟩, ⟨1, by omega⟩)} =
      {s(⟨0, by omega⟩, ⟨1, by omega⟩)} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)
  rw [hinter, Set.ncard_singleton]

/-- For `2 ≤ n` and `3 ≤ k`, `stackedPrismLayerZeroCut n k hn` is an edge geodesic transversal of
`stackedPrismGraph n k`. -/
theorem isEdgeGeodesicTransversal_stackedPrismLayerZeroCut {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    IsEdgeGeodesicTransversal (stackedPrismGraph n k)
      (stackedPrismLayerZeroCut n k hn : Set (Sym2 (Fin n × Fin k))) :=
  isEdgeGeodesicTransversal_of_isEdgeCut (isEdgeCut_stackedPrismLayerZeroCut hn hk)
    fun _ _ _ hp ↦ ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic hn hk hp

/-- Universal cut upper bound: for `2 ≤ n` and `3 ≤ k`,
$\mathrm{gt}_e(SP_{n,k}) \le k$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_le_left {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) ≤ k := by
  simpa [card_stackedPrismLayerZeroCut n k hn] using
    edgeGeodesicTransversalNum_le_card_of_isEdgeCut (isEdgeCut_stackedPrismLayerZeroCut hn hk)
      fun _ _ _ hp ↦ ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic hn hk hp

/-- Horizontal cycle-layer lifting upper bound: for every `n : ℕ` and `3 ≤ k`,
$\mathrm{gt}_e(SP_{n,k}) \le n \cdot \mathrm{gt}_e(C_k)$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_le_mul (n : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) ≤
      n * edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k) := by
  classical
  have _ : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hconnC : (SimpleGraph.cycleGraph k).Connected := connected_cycleGraph_iff.mpr (by omega)
  obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconnC
  let S : Finset (Sym2 (Fin n × Fin k)) :=
    Finset.univ.biUnion fun i : Fin n ↦ T.image (Sym2.map fun x ↦ (i, x))
  have htrans : IsEdgeGeodesicTransversal (stackedPrismGraph n k) (S : Set _) := by
    refine ⟨fun e he ↦ ?_, fun u v p hp ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_biUnion] at he
      obtain ⟨i, -, heT⟩ := he
      obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp heT
      refine Sym2.ind (fun x y hxy ↦ ?_) d (hT.1 hdT)
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      rw [SimpleGraph.mem_edgeSet] at hxy
      exact SimpleGraph.boxProd_adj_right.mpr hxy
    · obtain ⟨_, hpR⟩ := (isMaximalGeodesic_boxProd_iff p).mp hp
      obtain ⟨d, hdR, hdT⟩ := hT.2 p.ofBoxProdRight hpR
      refine Sym2.ind (fun b₁ b₂ hbR hbT ↦ ?_) d hdR hdT
      obtain ⟨i, -, hep⟩ := exists_mem_edges_of_mem_edges_ofBoxProdRight (p := p) hbR
      refine ⟨s((i, b₁), (i, b₂)), hep, ?_⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨s(b₁, b₂), hbT, rfl⟩⟩
  calc
    edgeGeodesicTransversalNum (stackedPrismGraph n k) ≤ S.card :=
      edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans
    _ ≤ ∑ i : Fin n, (T.image (Sym2.map fun x : Fin k ↦ (i, x))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, T.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = n * edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k) := by
      simp [hTcard]

/-- Combined cut and layer-lifting upper bound for `2 ≤ n` and `3 ≤ k`:
$\mathrm{gt}_e(SP_{n,k}) \le \min(k, n \cdot \mathrm{gt}_e(C_k))$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_le_min {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) ≤
      min k (n * edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k)) :=
  le_min (edgeGeodesicTransversalNum_stackedPrismGraph_le_left hn hk)
    (edgeGeodesicTransversalNum_stackedPrismGraph_le_mul n hk)

private lemma stackedPrism_edgeGeodesicTransversalNum_cycleGraph_le_two_of_even {k : ℕ}
    (hk : 4 ≤ k) (heven : Even k) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k) ≤ 2 := by
  obtain ⟨S, hSsub, hScard, hhit⟩ := exists_edgeFinset_card_two_hitting_cycleEdgeArc_of_even hk
    heven
  have htrans : IsEdgeGeodesicTransversal (SimpleGraph.cycleGraph k) (S : Set _) := by
    refine ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hSsub he), fun u v p hp ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_arc_edges_of_isMaximalGeodesic_cycleGraph (by omega) hp
    obtain ⟨e, hea, heS⟩ := hhit a
    exact ⟨e, List.mem_toFinset.mp (ha.symm ▸ hea), heS⟩
  exact hScard ▸ edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans

private lemma stackedPrism_edgeGeodesicTransversalNum_cycleGraph_le_three_of_odd {k : ℕ}
    (hk : 3 ≤ k) (hodd : Odd k) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k) ≤ 3 := by
  obtain ⟨S, hSsub, hScard, hhit⟩ := exists_edgeFinset_card_three_hitting_cycleEdgeArc_of_odd hk
    hodd
  have htrans : IsEdgeGeodesicTransversal (SimpleGraph.cycleGraph k) (S : Set _) := by
    refine ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hSsub he), fun u v p hp ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_arc_edges_of_isMaximalGeodesic_cycleGraph hk hp
    obtain ⟨e, hea, heS⟩ := hhit a
    exact ⟨e, List.mem_toFinset.mp (ha.symm ▸ hea), heS⟩
  exact hScard ▸ edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans

/-- For `2 ≤ n` and even `k ≥ 4`, $\mathrm{gt}_e(SP_{n,k}) \le \min(k, 2n)$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_le_min_even {n k : ℕ} (hn : 2 ≤ n)
    (hk : 4 ≤ k) (heven : Even k) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) ≤ min k (2 * n) := by
  refine le_min (edgeGeodesicTransversalNum_stackedPrismGraph_le_left hn (by omega)) ?_
  calc
    edgeGeodesicTransversalNum (stackedPrismGraph n k)
      ≤ n * edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k) :=
        edgeGeodesicTransversalNum_stackedPrismGraph_le_mul n (by omega)
    _ ≤ n * 2 := Nat.mul_le_mul_left n
        (stackedPrism_edgeGeodesicTransversalNum_cycleGraph_le_two_of_even hk heven)
    _ = 2 * n := Nat.mul_comm n 2

/-- For `2 ≤ n` and odd `k ≥ 3`, $\mathrm{gt}_e(SP_{n,k}) \le \min(k, 3n)$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_le_min_odd {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) (hodd : Odd k) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) ≤ min k (3 * n) := by
  refine le_min (edgeGeodesicTransversalNum_stackedPrismGraph_le_left hn hk) ?_
  calc
    edgeGeodesicTransversalNum (stackedPrismGraph n k)
      ≤ n * edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k) :=
        edgeGeodesicTransversalNum_stackedPrismGraph_le_mul n hk
    _ ≤ n * 3 := Nat.mul_le_mul_left n
        (stackedPrism_edgeGeodesicTransversalNum_cycleGraph_le_three_of_odd hk hodd)
    _ = 3 * n := Nat.mul_comm n 3

end LayerZeroCutAndUpperBounds

/-! ### 2. Exact Characterization of the Edge-Cut Transversal Packing Hypothesis -/

section StaircasePackingAndThreshold

/-- Weak-duality upper bound: for `2 ≤ n` and `3 ≤ k`, every finite edge geodesic packing in
`stackedPrismGraph n k` has cardinality at most `k`. -/
theorem card_le_of_isEdgeGeodesicPacking_stackedPrismGraph {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    {ℱ : Finset (Σ u v : Fin n × Fin k, (stackedPrismGraph n k).Walk u v)}
    (hℱ : IsEdgeGeodesicPacking (stackedPrismGraph n k) (ℱ : Set _)) :
    ℱ.card ≤ k := by
  simpa [card_stackedPrismLayerZeroCut n k hn] using
    card_le_card_of_isEdgeGeodesicPacking_isEdgeGeodesicTransversal hℱ
      (isEdgeGeodesicTransversal_stackedPrismLayerZeroCut hn hk)

/-- Cycle-edge counting bound: for `3 ≤ k`, every finite edge geodesic packing `ℱ` in
`stackedPrismGraph n k` satisfies $|\mathcal{F}| \cdot (k / 2) \le n k$. -/
theorem card_mul_div_le_of_isEdgeGeodesicPacking_stackedPrismGraph {n k : ℕ} (hk : 3 ≤ k)
    {ℱ : Finset (Σ u v : Fin n × Fin k, (stackedPrismGraph n k).Walk u v)}
    (hℱ : IsEdgeGeodesicPacking (stackedPrismGraph n k) (ℱ : Set _)) :
    ℱ.card * (k / 2) ≤ n * k := by
  classical
  let cycEdges : (Σ u v : Fin n × Fin k, (stackedPrismGraph n k).Walk u v) →
      Finset (Sym2 (Fin n × Fin k)) :=
    fun p ↦ (p.2.2.edges.filter fun e ↦ ¬ (e.map Prod.snd).IsDiag).toFinset
  let allHoriz : Finset (Sym2 (Fin n × Fin k)) :=
    (Finset.univ : Finset (Fin n × Fin k)).image fun ix ↦
      s((ix.1, ix.2), (ix.1, cycleShift ix.2 1))
  have hsub : ℱ.biUnion cycEdges ⊆ allHoriz := by
    intro e he
    obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.mp he
    rw [List.mem_toFinset, List.mem_filter] at hep
    obtain ⟨hep_mem, hnotdiag⟩ := hep
    have hedge := p.2.2.edges_subset_edgeSet hep_mem
    refine Sym2.ind (fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ hedge' hnd ↦ ?_) e hedge hnotdiag
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj] at hedge'
    rcases hedge' with ⟨_, hx⟩ | ⟨hC, hi⟩
    · dsimp at hx; subst hx; simp at hnd
    · dsimp at hC hi; subst hi
      have hC_mem : s(x₁, x₂) ∈ (SimpleGraph.cycleGraph k).edgeSet := by
        rwa [SimpleGraph.mem_edgeSet]
      obtain ⟨x, hx_eq⟩ := (mem_edgeSet_cycleGraph_iff hk).mp hC_mem
      rw [cycleEdge_def] at hx_eq
      refine Finset.mem_image.mpr ⟨(i₁, x), Finset.mem_univ _, ?_⟩
      rcases Sym2.eq_iff.mp hx_eq with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rw [hx1, hx2]
      · rw [hx1, hx2]; exact Sym2.eq_swap
  have hdisj : (ℱ : Set _).PairwiseDisjoint cycEdges := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun e hep heq ↦ ?_
    have hep' : e ∈ p.2.2.edges := (List.mem_filter.mp (List.mem_toFinset.mp hep)).1
    have heq' : e ∈ q.2.2.edges := (List.mem_filter.mp (List.mem_toFinset.mp heq)).1
    exact hℱ.2 hp hq hpq e hep' heq'
  have hcard_each : ∀ p ∈ ℱ, (cycEdges p).card = k / 2 := by
    intro p hp
    have hmax : p.2.2.IsMaximalGeodesic := hℱ.1 p hp
    obtain ⟨_, hmaxR⟩ := (isMaximalGeodesic_boxProd_iff p.2.2).mp hmax
    obtain ⟨hgeoR, hdistR⟩ := (isMaximalGeodesic_cycleGraph_iff hk p.2.2.ofBoxProdRight).mp hmaxR
    have hlenR : p.2.2.ofBoxProdRight.length = k / 2 :=
      (SimpleGraph.Walk.isGeodesic_iff.mp hgeoR).trans hdistR
    have hnodup : (p.2.2.edges.filter fun e ↦ ¬ (e.map Prod.snd).IsDiag).Nodup :=
      hmax.isPath.edges_nodup.filter _
    have hmap := map_snd_filter_edges_eq_edges_ofBoxProdRight p.2.2
    have hlenF : (p.2.2.edges.filter fun e ↦ ¬ (e.map Prod.snd).IsDiag).length = k / 2 := by
      have h1 := congrArg List.length hmap
      simpa [List.length_map, SimpleGraph.Walk.length_edges, hlenR] using h1
    dsimp [cycEdges]
    rw [List.toFinset_card_of_nodup hnodup, hlenF]
  calc
    ℱ.card * (k / 2) = ∑ p ∈ ℱ, (cycEdges p).card := by
      rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
    _ = (ℱ.biUnion cycEdges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ allHoriz.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n × Fin k)).card := Finset.card_image_le
    _ = n * k := by simp

private lemma stackedPrism_isMaximalGeodesic_of_length {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    {a₁ a₂ : Fin n} {b₁ b₂ : Fin k}
    (p : (stackedPrismGraph n k).Walk (a₁, b₁) (a₂, b₂))
    (ha : (a₁ = ⟨0, hn⟩ ∧ a₂ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∨
      (a₁ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧ a₂ = ⟨0, hn⟩))
    (hb : (SimpleGraph.cycleGraph k).dist b₁ b₂ = k / 2)
    (hlen : p.length = (n - 1) + k / 2) :
    p.IsMaximalGeodesic := by
  classical
  have hconnP : (SimpleGraph.pathGraph n).Connected := stackedPrism_connected_pathGraph hn
  have hconnC : (SimpleGraph.cycleGraph k).Connected := connected_cycleGraph_iff.mpr (by omega)
  have hdistP : (SimpleGraph.pathGraph n).dist a₁ a₂ = n - 1 := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dist_pathGraph]
  have hgeo : p.IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff, dist_boxProd hconnP hconnC, hdistP, hb, hlen]
  obtain ⟨hgeoL, hgeoR⟩ := (isGeodesic_boxProd_iff p).mp hgeo
  rw [isMaximalGeodesic_boxProd_iff]
  exact ⟨(isMaximalGeodesic_pathGraph_iff hn _).mpr ⟨hgeoL, ha⟩,
    (isMaximalGeodesic_cycleGraph_iff hk _).mpr ⟨hgeoR, hb⟩⟩

/-- Horizontal layer-`j` step of `stackedPrismStaircaseWalk`: advances by one cycle step when
`j < k / 2` and stays stationary once `k / 2 ≤ j`. -/
def stackedPrismStaircaseHorizStep {n k : ℕ} (hk : 3 ≤ k) (s : Fin k) (j : ℕ) (hj : j < n) :
    (stackedPrismGraph n k).Walk
      (⟨j, hj⟩, cycleShift s (min j (k / 2)))
      (⟨j, hj⟩, cycleShift s (min (j + 1) (k / 2))) :=
  if hlt : j < k / 2 then
    have hadj : (stackedPrismGraph n k).Adj
        (⟨j, hj⟩, cycleShift s j) (⟨j, hj⟩, cycleShift (cycleShift s j) 1) :=
      SimpleGraph.boxProd_adj_right.mpr (cycleGraph_adj_cycleShift_one hk (cycleShift s j))
    (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).copy
      (Prod.ext rfl (by rw [Nat.min_eq_left (Nat.le_of_lt hlt)]))
      (Prod.ext rfl (by rw [cycleShift_cycleShift, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]))
  else
    SimpleGraph.Walk.nil.copy rfl
      (Prod.ext rfl (by
        have hge : k / 2 ≤ j := Nat.le_of_not_lt hlt
        rw [Nat.min_eq_right hge, Nat.min_eq_right (Nat.le_succ_of_le hge)]))

private lemma length_stackedPrismStaircaseHorizStep {n k : ℕ} (hk : 3 ≤ k) (s : Fin k) (j : ℕ)
    (hj : j < n) :
    (stackedPrismStaircaseHorizStep hk s j hj).length = min (j + 1) (k / 2) - min j (k / 2) := by
  dsimp [stackedPrismStaircaseHorizStep]
  split_ifs with hlt <;> simp <;> omega

private lemma mem_edges_stackedPrismStaircaseHorizStep {n k : ℕ} (hk : 3 ≤ k) (s : Fin k) (j : ℕ)
    (hj : j < n) {e : Sym2 (Fin n × Fin k)}
    (he : e ∈ (stackedPrismStaircaseHorizStep hk s j hj).edges) :
    j < k / 2 ∧ e = s((⟨j, hj⟩, cycleShift s j), (⟨j, hj⟩, cycleShift (cycleShift s j) 1)) := by
  dsimp [stackedPrismStaircaseHorizStep] at he
  split_ifs at he with hlt
  · simp only [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton] at he
    exact ⟨hlt, he⟩
  · simp at he

/-- Suffix walk of `stackedPrismStaircaseWalk` from layer `j` across `r` remaining vertical cuts to
`(n - 1, cycleShift s (k / 2))`. -/
def stackedPrismStaircaseSuffix {n k : ℕ} (hk : 3 ≤ k) (hkn : k / 2 ≤ n) (s : Fin k) :
    ∀ (j r : ℕ) (_ : j + r + 1 = n),
      (stackedPrismGraph n k).Walk
        (⟨j, by omega⟩, cycleShift s (min j (k / 2)))
        (⟨n - 1, by omega⟩, cycleShift s (k / 2))
  | j, 0, hjr =>
    (stackedPrismStaircaseHorizStep hk s j (by omega)).copy rfl
      (Prod.ext (Fin.ext (by dsimp; omega))
        (by rw [Nat.min_eq_right (by omega : k / 2 ≤ j + 1)]))
  | j, r + 1, hjr =>
    have hj1 : j + 1 < n := by omega
    have hv : (stackedPrismGraph n k).Adj
        (⟨j, by omega⟩, cycleShift s (min (j + 1) (k / 2)))
        (⟨j + 1, hj1⟩, cycleShift s (min (j + 1) (k / 2))) :=
      SimpleGraph.boxProd_adj_left.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
    (stackedPrismStaircaseHorizStep hk s j (by omega)).append
      (SimpleGraph.Walk.cons hv (stackedPrismStaircaseSuffix hk hkn s (j + 1) r (by omega)))

private lemma length_stackedPrismStaircaseSuffix {n k : ℕ} (hk : 3 ≤ k) (hkn : k / 2 ≤ n)
    (s : Fin k) :
    ∀ (j r : ℕ) (hjr : j + r + 1 = n),
      (stackedPrismStaircaseSuffix hk hkn s j r hjr).length = r + (k / 2 - min j (k / 2))
  | j, 0, hjr => by
    simp only [stackedPrismStaircaseSuffix, SimpleGraph.Walk.length_copy,
      length_stackedPrismStaircaseHorizStep]
    have hge : k / 2 ≤ j + 1 := by omega
    rw [Nat.min_eq_right hge]
    omega
  | j, r + 1, hjr => by
    simp only [stackedPrismStaircaseSuffix, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_cons, length_stackedPrismStaircaseHorizStep,
      length_stackedPrismStaircaseSuffix hk hkn s (j + 1) r (by omega)]
    have hle1 : min j (k / 2) ≤ min (j + 1) (k / 2) := by omega
    have hle2 : min (j + 1) (k / 2) ≤ k / 2 := Nat.min_le_right _ _
    omega

private lemma mem_edges_stackedPrismStaircaseSuffix {n k : ℕ} (hk : 3 ≤ k) (hkn : k / 2 ≤ n)
    (s : Fin k) :
    ∀ (j r : ℕ) (hjr : j + r + 1 = n) {e : Sym2 (Fin n × Fin k)},
      e ∈ (stackedPrismStaircaseSuffix hk hkn s j r hjr).edges →
        (∃ (t : ℕ) (ht : t < n), t < k / 2 ∧
          e = s((⟨t, ht⟩, cycleShift s t), (⟨t, ht⟩, cycleShift (cycleShift s t) 1))) ∨
        (∃ (t : ℕ) (ht : t + 1 < n),
          e = s((⟨t, by omega⟩, cycleShift s (min (t + 1) (k / 2))),
                (⟨t + 1, ht⟩, cycleShift s (min (t + 1) (k / 2)))))
  | j, 0, hjr, e, he => by
    rw [stackedPrismStaircaseSuffix, SimpleGraph.Walk.edges_copy] at he
    obtain ⟨hlt, heq⟩ := mem_edges_stackedPrismStaircaseHorizStep hk s j (by omega) he
    exact Or.inl ⟨j, by omega, hlt, heq⟩
  | j, r + 1, hjr, e, he => by
    rw [stackedPrismStaircaseSuffix, SimpleGraph.Walk.edges_append, List.mem_append] at he
    rcases he with heH | heV
    · obtain ⟨hlt, heq⟩ := mem_edges_stackedPrismStaircaseHorizStep hk s j (by omega) heH
      exact Or.inl ⟨j, by omega, hlt, heq⟩
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at heV
      rcases heV with rfl | heSuf
      · exact Or.inr ⟨j, by omega, rfl⟩
      · exact mem_edges_stackedPrismStaircaseSuffix hk hkn s (j + 1) r (by omega) heSuf

/-- Explicit staircase maximal geodesic in `stackedPrismGraph n k` starting at `(0, s)` and ending
at `(n - 1, cycleShift s (k / 2))` when `k / 2 ≤ n`. -/
def stackedPrismStaircaseWalk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (hkn : k / 2 ≤ n) (s : Fin k) :
    (stackedPrismGraph n k).Walk
      (⟨0, by omega⟩, s) (⟨n - 1, by omega⟩, cycleShift s (k / 2)) :=
  (stackedPrismStaircaseSuffix hk hkn s 0 (n - 1) (by omega)).copy (by simp) rfl

/-- Every `stackedPrismStaircaseWalk hn hk hkn s` is a maximal geodesic in
`stackedPrismGraph n k`. -/
theorem isMaximalGeodesic_stackedPrismStaircaseWalk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hkn : k / 2 ≤ n) (s : Fin k) :
    (stackedPrismStaircaseWalk hn hk hkn s).IsMaximalGeodesic := by
  refine stackedPrism_isMaximalGeodesic_of_length (by omega) hk _
    (Or.inl ⟨rfl, rfl⟩) (dist_cycleGraph_cycleShift hk s le_rfl) ?_
  simp [stackedPrismStaircaseWalk, length_stackedPrismStaircaseSuffix]

private lemma pairwise_edges_disjoint_stackedPrismStaircaseWalk {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) (hkn : k / 2 ≤ n) {s s' : Fin k} (hne : s ≠ s') {e : Sym2 (Fin n × Fin k)}
    (he : e ∈ (stackedPrismStaircaseWalk hn hk hkn s).edges)
    (he' : e ∈ (stackedPrismStaircaseWalk hn hk hkn s').edges) : False := by
  rw [stackedPrismStaircaseWalk, SimpleGraph.Walk.edges_copy] at he he'
  rcases mem_edges_stackedPrismStaircaseSuffix hk hkn s 0 (n - 1) (by omega) he with
    ⟨t, ht, _, heq⟩ | ⟨t, ht, heq⟩ <;>
    rcases mem_edges_stackedPrismStaircaseSuffix hk hkn s' 0 (n - 1) (by omega) he' with
      ⟨t', ht', _, heq'⟩ | ⟨t', ht', heq'⟩
  · have hsym := heq.symm.trans heq'
    have htt' : (⟨t, ht⟩ : Fin n) = ⟨t', ht'⟩ := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Prod.fst h1
    have ht_val : t = t' := Fin.mk.inj htt'; subst ht_val
    have hsnd : cycleEdge (cycleShift s t) = cycleEdge (cycleShift s' t) := by
      simpa [cycleEdge_def] using congrArg (Sym2.map Prod.snd) hsym
    exact hne (by simpa using congrArg (fun z ↦ cycleSubShift z t) (cycleEdge_injective hk hsnd))
  · rcases Sym2.eq_iff.mp (heq.symm.trans heq') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have a1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
        have a2 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h2; dsimp at a1 a2; omega
  · rcases Sym2.eq_iff.mp (heq.symm.trans heq') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · have a1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
        have a2 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h2; dsimp at a1 a2; omega
  · rcases Sym2.eq_iff.mp (heq.symm.trans heq') with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht_val : t = t' := by simpa using congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
      subst ht_val
      have hshift : cycleShift s (min (t + 1) (k / 2)) = cycleShift s' (min (t + 1) (k / 2)) :=
        congrArg Prod.snd h1
      exact hne (by simpa using congrArg (fun z ↦ cycleSubShift z (min (t + 1) (k / 2))) hshift)
    · have a1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
      have a2 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h2; dsimp at a1 a2; omega

/-- Explicit `k`-element staircase family of mutually edge-disjoint maximal geodesics in
`stackedPrismGraph n k` whenever `2 ≤ n`, `3 ≤ k`, and `k / 2 ≤ n`. -/
def stackedPrismStaircasePacking {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (hkn : k / 2 ≤ n) :
    Finset (Σ u v : Fin n × Fin k, (stackedPrismGraph n k).Walk u v) :=
  Finset.univ.map
    ⟨fun s : Fin k ↦ ⟨_, _, stackedPrismStaircaseWalk hn hk hkn s⟩,
     fun _ _ h ↦ by simpa using congrArg (fun p ↦ p.1.2) h⟩

/-- `stackedPrismStaircasePacking hn hk hkn` has cardinality `k`. -/
@[simp, grind =]
theorem card_stackedPrismStaircasePacking {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (hkn : k / 2 ≤ n) :
    (stackedPrismStaircasePacking hn hk hkn).card = k := by
  simp [stackedPrismStaircasePacking]

/-- `stackedPrismStaircasePacking hn hk hkn` is an edge geodesic packing in
`stackedPrismGraph n k`. -/
theorem isEdgeGeodesicPacking_stackedPrismStaircasePacking {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hkn : k / 2 ≤ n) :
    IsEdgeGeodesicPacking (stackedPrismGraph n k)
      (stackedPrismStaircasePacking hn hk hkn : Set _) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq e hep heq ↦ ?_⟩
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    exact isMaximalGeodesic_stackedPrismStaircaseWalk hn hk hkn s
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨s', -, rfl⟩ := Finset.mem_map.mp hq
    have hss' : s ≠ s' := fun h ↦ hpq (congrArg _ h)
    exact pairwise_edges_disjoint_stackedPrismStaircaseWalk hn hk hkn hss' hep heq

/-- For `2 ≤ n` and `3 ≤ k`, `stackedPrismGraph n k` admits at least `k` mutually edge-disjoint
maximal geodesics if and only if `k / 2 ≤ n`. -/
theorem exists_packing_card_ge_stackedPrismGraph_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (∃ ℱ : Finset (Σ u v : Fin n × Fin k, (stackedPrismGraph n k).Walk u v),
      k ≤ ℱ.card ∧ IsEdgeGeodesicPacking (stackedPrismGraph n k) (ℱ : Set _)) ↔ k / 2 ≤ n := by
  refine ⟨fun ⟨ℱ, hkℱ, hℱ⟩ ↦ ?_, fun hkn ↦
    ⟨stackedPrismStaircasePacking hn hk hkn,
      (card_stackedPrismStaircasePacking hn hk hkn).ge,
      isEdgeGeodesicPacking_stackedPrismStaircasePacking hn hk hkn⟩⟩
  have hmul : (k / 2) * k ≤ n * k := calc
    (k / 2) * k = k * (k / 2) := Nat.mul_comm _ _
    _ ≤ ℱ.card * (k / 2) := Nat.mul_le_mul_right (k / 2) hkℱ
    _ ≤ n * k := card_mul_div_le_of_isEdgeGeodesicPacking_stackedPrismGraph hk hℱ
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma stackedPrism_nontrivial {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    Nontrivial (Fin n × Fin k) :=
  ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), fun h ↦ by
    have h01 : (0 : ℕ) = 1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h
    omega⟩⟩

/-- For `2 ≤ n` and `3 ≤ k`, the edge geodesic packing number of `stackedPrismGraph n k` equals
`k` if and only if `k / 2 ≤ n`. -/
theorem edgeGeodesicPackingNum_stackedPrismGraph_eq_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    edgeGeodesicPackingNum (stackedPrismGraph n k) = k ↔ k / 2 ≤ n := by
  have _ : Nontrivial (Fin n × Fin k) := stackedPrism_nontrivial hn hk
  have hconn : (stackedPrismGraph n k).Connected :=
    connected_stackedPrismGraph.mpr ⟨by omega, by omega⟩
  obtain ⟨ℱ₀, hℱ₀card, hℱ₀⟩ := exists_finset_card_eq_edgeGeodesicPackingNum hconn
  have hle_k : edgeGeodesicPackingNum (stackedPrismGraph n k) ≤ k :=
    hℱ₀card ▸ card_le_of_isEdgeGeodesicPacking_stackedPrismGraph hn hk hℱ₀
  refine ⟨fun heq ↦ (exists_packing_card_ge_stackedPrismGraph_iff hn hk).mp
    ⟨ℱ₀, by omega, hℱ₀⟩, fun hkn ↦ le_antisymm hle_k ?_⟩
  simpa [card_stackedPrismStaircasePacking hn hk hkn] using
    card_le_edgeGeodesicPackingNum hconn
      (isEdgeGeodesicPacking_stackedPrismStaircasePacking hn hk hkn)

/-- Whenever `2 ≤ n`, `3 ≤ k`, and `k / 2 ≤ n`, the edge geodesic transversal number of
`stackedPrismGraph n k` equals `k`. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_eq_of_div_le {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) (hkn : k / 2 ≤ n) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) = k := by
  have heq := edgeGeodesicTransversalNum_eq_card_of_isEdgeCut
    (isEdgeCut_stackedPrismLayerZeroCut hn hk)
    (fun _ _ _ hp ↦ ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic hn hk hp)
    ⟨stackedPrismStaircasePacking hn hk hkn,
      by rw [card_stackedPrismLayerZeroCut, card_stackedPrismStaircasePacking],
      isEdgeGeodesicPacking_stackedPrismStaircasePacking hn hk hkn⟩
  rwa [card_stackedPrismLayerZeroCut] at heq

/-- Whenever `2 ≤ n`, `3 ≤ k`, and `k / 2 ≤ n`, `stackedPrismLayerZeroCut n k hn` is a minimum-size
edge geodesic transversal ($\mathrm{gt}_e$-set) of `stackedPrismGraph n k`. -/
theorem isEdgeGeodesicTransversalSet_stackedPrismLayerZeroCut {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hkn : k / 2 ≤ n) :
    IsEdgeGeodesicTransversalSet (stackedPrismGraph n k) (stackedPrismLayerZeroCut n k hn) :=
  isEdgeGeodesicTransversalSet_of_isEdgeCut
    (isEdgeCut_stackedPrismLayerZeroCut hn hk)
    (fun _ _ _ hp ↦ ncard_edgeSet_inter_stackedPrismLayerZeroCut_of_isMaximalGeodesic hn hk hp)
    ⟨stackedPrismStaircasePacking hn hk hkn,
      by rw [card_stackedPrismLayerZeroCut, card_stackedPrismStaircasePacking],
      isEdgeGeodesicPacking_stackedPrismStaircasePacking hn hk hkn⟩

/-- Whenever `2 ≤ n`, `3 ≤ k`, and `k / 2 ≤ n`, the edge geodesic transversal number of
`SimpleGraph.cycleGraph k □ SimpleGraph.pathGraph n` equals `k`. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_eq_of_div_le {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hkn : k / 2 ≤ n) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k □ SimpleGraph.pathGraph n) = k :=
  (Iso.edgeGeodesicTransversalNum_eq (stackedPrismGraphIsoCycleBoxPath n k).symm).trans
    (edgeGeodesicTransversalNum_stackedPrismGraph_eq_of_div_le hn hk hkn)

end StaircasePackingAndThreshold

/-! ### 3. Exact Closed-Form Formula for All Even Cycles -/

section EvenCycleFormula

private lemma stackedPrism_length_boxProdLeft {V W : Type*} {G : SimpleGraph V}
    (H : SimpleGraph W) {a₁ a₂ : V} (b : W) (p : G.Walk a₁ a₂) :
    (p.boxProdLeft H b).length = p.length := by
  have h := congrArg List.length (edges_boxProdLeft (H := H) b p)
  simpa [SimpleGraph.Walk.length_edges] using h

private lemma stackedPrism_length_boxProdRight {V W : Type*} (G : SimpleGraph V)
    {H : SimpleGraph W} (a : V) {b₁ b₂ : W} (p : H.Walk b₁ b₂) :
    (p.boxProdRight G a).length = p.length := by
  have h := congrArg List.length (edges_boxProdRight (G := G) a p)
  simpa [SimpleGraph.Walk.length_edges] using h

/-- Walk in `stackedPrismGraph n k` (`2 ≤ n`, `3 ≤ k`) moving vertically in column `u` from layer
`0` to layer `i`, horizontally along `cycleAddWalk hk u (k / 2)` in layer `i`, and vertically in
column `cycleShift u (k / 2)` from layer `i` to layer `n - 1`. -/
def stackedPrismLayerTurnWalk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (i : Fin n) (u : Fin k) :
    (stackedPrismGraph n k).Walk
      (⟨0, by omega⟩, u) (⟨n - 1, by omega⟩, cycleShift u (k / 2)) :=
  ((pathGraphStepWalk i.val ⟨0, by omega⟩ i (by simp)).boxProdLeft
      (SimpleGraph.cycleGraph k) u).append
    (((cycleAddWalk hk u (k / 2)).boxProdRight (SimpleGraph.pathGraph n) i).append
      ((pathGraphStepWalk (n - 1 - i.val) i ⟨n - 1, by omega⟩ (by dsimp; omega)).boxProdLeft
        (SimpleGraph.cycleGraph k) (cycleShift u (k / 2))))

private lemma isMaximalGeodesic_stackedPrismLayerTurnWalk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (i : Fin n) (u : Fin k) :
    (stackedPrismLayerTurnWalk hn hk i u).IsMaximalGeodesic := by
  refine stackedPrism_isMaximalGeodesic_of_length (by omega) hk _
    (Or.inl ⟨rfl, rfl⟩) (dist_cycleGraph_cycleShift hk u le_rfl) ?_
  dsimp [stackedPrismLayerTurnWalk]
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
    stackedPrism_length_boxProdLeft, stackedPrism_length_boxProdRight,
    stackedPrism_length_boxProdLeft, stackedPrism_length_pathGraphStepWalk,
    length_cycleAddWalk, stackedPrism_length_pathGraphStepWalk]
  omega

private lemma mem_edges_stackedPrismLayerTurnWalk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (i : Fin n) (u : Fin k) {e : Sym2 (Fin n × Fin k)}
    (he : e ∈ (stackedPrismLayerTurnWalk hn hk i u).edges) :
    (∃ (a : ℕ) (ha : a + 1 < n), a < i.val ∧
      e = s((⟨a, by omega⟩, u), (⟨a + 1, ha⟩, u))) ∨
    (∃ j < k / 2,
      e = s((i, cycleShift u j), (i, cycleShift (cycleShift u j) 1))) ∨
    (∃ (a : ℕ) (ha : a + 1 < n), i.val ≤ a ∧
      e = s((⟨a, by omega⟩, cycleShift u (k / 2)), (⟨a + 1, ha⟩, cycleShift u (k / 2)))) := by
  dsimp [stackedPrismLayerTurnWalk] at he
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, List.mem_append,
    List.mem_append] at he
  rcases he with he1 | he2 | he3
  · rw [edges_boxProdLeft, List.mem_map] at he1
    obtain ⟨d, hd, rfl⟩ := he1
    obtain ⟨m, hm, rfl⟩ := (stackedPrism_mem_edges_pathGraphStepWalk_iff _ _ _ _ d).mp hd
    refine Or.inl ⟨m, by omega, hm, ?_⟩
    rw [Sym2.map_mk, Sym2.eq_iff]
    exact Or.inl ⟨Prod.ext (Fin.ext (by simp)) rfl, Prod.ext (Fin.ext (by simp)) rfl⟩
  · rw [edges_boxProdRight, List.mem_map] at he2
    obtain ⟨d, hd, rfl⟩ := he2
    obtain ⟨j, hj, rfl⟩ := (mem_edges_cycleAddWalk_iff hk u (k / 2) d).mp hd
    exact Or.inr (Or.inl ⟨j, hj, by rw [cycleEdge_def, Sym2.map_mk]⟩)
  · rw [edges_boxProdLeft, List.mem_map] at he3
    obtain ⟨d, hd, rfl⟩ := he3
    obtain ⟨m, hm, rfl⟩ := (stackedPrism_mem_edges_pathGraphStepWalk_iff _ _ _ _ d).mp hd
    exact Or.inr (Or.inr ⟨i.val + m, by omega, Nat.le_add_right _ _, by simp⟩)

private lemma stackedPrism_cycleShift_inj_of_lt {k : ℕ} (u : Fin k) {a b : ℕ}
    (ha : a < k) (hb : b < k) (h : cycleShift u a = cycleShift u b) : a = b := by
  have _ : NeZero k := u.neZero
  rw [cycleShift_eq_add_ofNat, cycleShift_eq_add_ofNat] at h
  have hval := congrArg Fin.val (add_left_cancel h)
  simpa [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

private lemma stackedPrism_cycleShift_self {k : ℕ} (u : Fin k) : cycleShift u k = u :=
  Fin.ext (by simp [cycleShift_def, Nat.mod_eq_of_lt u.isLt])

/-- Starting cycle coordinate in `Fin k` for index `tb : Fin (min (k / 2) n) × Bool` in
`stackedPrismEvenPacking`. -/
def stackedPrismEvenStartCol {n k : ℕ} (hk : 4 ≤ k) (tb : Fin (min (k / 2) n) × Bool) : Fin k :=
  have htk : tb.1.val < k := by omega
  if tb.2 then cycleShift ⟨tb.1.val, htk⟩ (k / 2) else ⟨tb.1.val, htk⟩

private lemma stackedPrismEvenStartCol_val_mod {n k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    (tb : Fin (min (k / 2) n) × Bool) :
    (stackedPrismEvenStartCol hk tb).val % (k / 2) = tb.1.val := by
  obtain ⟨m, hm⟩ := heven
  have hkm : k = 2 * m := by omega
  have hlt : tb.1.val < k / 2 := lt_of_lt_of_le tb.1.isLt (Nat.min_le_left _ _)
  dsimp [stackedPrismEvenStartCol]
  split_ifs with hb
  · rw [cycleShift_def]
    dsimp
    rw [Nat.mod_eq_of_lt (by omega : tb.1.val + k / 2 < k), Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt]
  · exact Nat.mod_eq_of_lt hlt

private lemma stackedPrismEvenStartCol_injective {n k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    Function.Injective (stackedPrismEvenStartCol (n := n) hk) := by
  obtain ⟨m, hm⟩ := heven
  intro tb tb' h
  have ht_val : tb.1.val = tb'.1.val := by
    rw [← stackedPrismEvenStartCol_val_mod hk ⟨m, hm⟩ tb,
      ← stackedPrismEvenStartCol_val_mod hk ⟨m, hm⟩ tb', h]
  have ht : tb.1 = tb'.1 := Fin.ext ht_val
  rcases tb with ⟨t, b⟩; rcases tb' with ⟨t', b'⟩
  dsimp at ht; subst ht
  refine Prod.ext rfl ?_
  by_contra hbb'
  have hlt : t.val < k / 2 := lt_of_lt_of_le t.isLt (Nat.min_le_left _ _)
  have hval := congrArg Fin.val h
  dsimp [stackedPrismEvenStartCol] at hval
  cases b <;> cases b'
  · exact hbb' rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, cycleShift_def] at hval
    rw [Nat.mod_eq_of_lt (by omega : t.val + k / 2 < k)] at hval
    omega
  · simp only [↓reduceIte, Bool.false_eq_true, cycleShift_def] at hval
    rw [Nat.mod_eq_of_lt (by omega : t.val + k / 2 < k)] at hval
    omega
  · exact hbb' rfl

private lemma stackedPrismEvenEndCol_val_mod {n k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    (tb : Fin (min (k / 2) n) × Bool) :
    (cycleShift (stackedPrismEvenStartCol hk tb) (k / 2)).val % (k / 2) = tb.1.val := by
  obtain ⟨m, hm⟩ := heven
  have h2 : k / 2 + k / 2 = k := by omega
  have heq : cycleShift (stackedPrismEvenStartCol hk tb) (k / 2) =
      stackedPrismEvenStartCol hk (tb.1, !tb.2) := by
    dsimp [stackedPrismEvenStartCol]
    cases tb.2
    · rfl
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, cycleShift_cycleShift, h2,
        stackedPrism_cycleShift_self]
  rw [heq, stackedPrismEvenStartCol_val_mod hk ⟨m, hm⟩]

/-- Explicit `min k (2 * n)`-element edge geodesic packing in `stackedPrismGraph n k` for
`2 ≤ n` and even `k ≥ 4`. -/
def stackedPrismEvenPacking {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k) :
    Finset (Σ u v : Fin n × Fin k, (stackedPrismGraph n k).Walk u v) :=
  (Finset.univ : Finset (Fin (min (k / 2) n) × Bool)).image fun tb ↦
    ⟨_, _,
      stackedPrismLayerTurnWalk hn (by omega)
        ⟨tb.1.val, lt_of_lt_of_le tb.1.isLt (Nat.min_le_right _ _)⟩
        (stackedPrismEvenStartCol hk tb)⟩

/-- For `2 ≤ n` and even `k ≥ 4`, `stackedPrismEvenPacking hn hk` has cardinality
`min k (2 * n)`. -/
theorem card_stackedPrismEvenPacking {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k) (heven : Even k) :
    (stackedPrismEvenPacking hn hk).card = min k (2 * n) := by
  obtain ⟨m, hm⟩ := heven
  rw [stackedPrismEvenPacking, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · intro tb tb' h
    exact stackedPrismEvenStartCol_injective hk ⟨m, hm⟩ (congrArg (fun p ↦ p.1.2) h)

/-- For `2 ≤ n` and even `k ≥ 4`, `stackedPrismEvenPacking hn hk` is an edge geodesic packing in
`stackedPrismGraph n k`. -/
theorem isEdgeGeodesicPacking_stackedPrismEvenPacking {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k)
    (heven : Even k) :
    IsEdgeGeodesicPacking (stackedPrismGraph n k) (stackedPrismEvenPacking hn hk : Set _) := by
  obtain ⟨m, hm⟩ := heven
  have h2 : k / 2 + k / 2 = k := by omega
  refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq e hep heq ↦ ?_⟩
  · obtain ⟨tb, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact isMaximalGeodesic_stackedPrismLayerTurnWalk hn (by omega) _ _
  · obtain ⟨tb, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨tb', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have htb_ne : tb ≠ tb' := by rintro rfl; exact hpq rfl
    have vert_vs_horiz : ∀ {a : ℕ} (ha : a + 1 < n) {c : Fin k} {i : Fin n} {y₁ y₂ : Fin k},
        (s((⟨a, by omega⟩, c), (⟨a + 1, ha⟩, c)) : Sym2 (Fin n × Fin k)) ≠
          s((i, y₁), (i, y₂)) := by
      intro a _ c i y₁ y₂ h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · have e1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
          have e2 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h2
          dsimp at e1 e2; omega
    have vert_eq : ∀ {a a' : ℕ} (ha : a + 1 < n) (ha' : a' + 1 < n) {c c' : Fin k},
        (s((⟨a, by omega⟩, c), (⟨a + 1, ha⟩, c)) : Sym2 (Fin n × Fin k)) =
          s((⟨a', by omega⟩, c'), (⟨a' + 1, ha'⟩, c')) → a = a' ∧ c = c' := by
      intro a a' _ _ c c' h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact ⟨by simpa using congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1,
          congrArg Prod.snd h1⟩
      · have e1 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
        have e2 := congrArg (fun p : Fin n × Fin k ↦ p.1.val) h2
        dsimp at e1 e2; omega
    rcases mem_edges_stackedPrismLayerTurnWalk hn (by omega) _ _ hep with
      ⟨a, ha, hlt, he1⟩ | ⟨j, hj, he2⟩ | ⟨a, ha, hge, he3⟩ <;>
      rcases mem_edges_stackedPrismLayerTurnWalk hn (by omega) _ _ heq with
        ⟨a', ha', hlt', he1'⟩ | ⟨j', hj', he2'⟩ | ⟨a', ha', hge', he3'⟩
    · obtain ⟨rfl, hc⟩ := vert_eq ha ha' (he1.symm.trans he1')
      exact htb_ne (stackedPrismEvenStartCol_injective hk ⟨m, hm⟩ hc)
    · exact vert_vs_horiz ha (he1.symm.trans he2')
    · obtain ⟨rfl, hc⟩ := vert_eq ha ha' (he1.symm.trans he3')
      have ht_eq : tb.1.val = tb'.1.val := by
        rw [← stackedPrismEvenStartCol_val_mod hk ⟨m, hm⟩ tb,
          ← stackedPrismEvenEndCol_val_mod hk ⟨m, hm⟩ tb', hc]
      dsimp at hlt hge'; omega
    · exact vert_vs_horiz ha' (he1'.symm.trans he2)
    · have hsym := he2.symm.trans he2'
      have ht_val : tb.1.val = tb'.1.val := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          simpa using congrArg (fun p : Fin n × Fin k ↦ p.1.val) h1
      rcases tb with ⟨t, b⟩; rcases tb' with ⟨t', b'⟩
      have ht : t = t' := Fin.ext ht_val; subst ht
      have hsnd : cycleEdge (cycleShift (stackedPrismEvenStartCol hk (t, b)) j) =
          cycleEdge (cycleShift (stackedPrismEvenStartCol hk (t, b')) j') := by
        simpa [cycleEdge_def] using congrArg (Sym2.map Prod.snd) hsym
      have hshift := cycleEdge_injective (by omega) hsnd
      cases b <;> cases b'
      · exact htb_ne rfl
      · dsimp [stackedPrismEvenStartCol] at hshift; rw [cycleShift_cycleShift] at hshift
        have := stackedPrism_cycleShift_inj_of_lt ⟨t.val, by omega⟩ (by omega) (by omega) hshift
        omega
      · dsimp [stackedPrismEvenStartCol] at hshift; rw [cycleShift_cycleShift] at hshift
        have := stackedPrism_cycleShift_inj_of_lt ⟨t.val, by omega⟩ (by omega) (by omega) hshift
        omega
      · exact htb_ne rfl
    · exact vert_vs_horiz ha' (he3'.symm.trans he2)
    · obtain ⟨rfl, hc⟩ := vert_eq ha ha' (he3.symm.trans he1')
      have ht_eq : tb.1.val = tb'.1.val := by
        rw [← stackedPrismEvenEndCol_val_mod hk ⟨m, hm⟩ tb,
          ← stackedPrismEvenStartCol_val_mod hk ⟨m, hm⟩ tb', hc]
      dsimp at hge hlt'; omega
    · exact vert_vs_horiz ha (he3.symm.trans he2')
    · obtain ⟨rfl, hc⟩ := vert_eq ha ha' (he3.symm.trans he3')
      have hstart : stackedPrismEvenStartCol hk tb = stackedPrismEvenStartCol hk tb' := by
        simpa using congrArg (fun z ↦ cycleSubShift z (k / 2)) hc
      exact htb_ne (stackedPrismEvenStartCol_injective hk ⟨m, hm⟩ hstart)

/-- Exact edge geodesic packing number of `stackedPrismGraph n k` for `2 ≤ n` and even `k ≥ 4`. -/
theorem edgeGeodesicPackingNum_stackedPrismGraph_of_even {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k)
    (heven : Even k) : edgeGeodesicPackingNum (stackedPrismGraph n k) = min k (2 * n) := by
  have _ : Nontrivial (Fin n × Fin k) := stackedPrism_nontrivial hn (by omega)
  have hconn : (stackedPrismGraph n k).Connected :=
    connected_stackedPrismGraph.mpr ⟨by omega, by omega⟩
  refine le_antisymm
    ((edgeGeodesicPackingNum_le_edgeGeodesicTransversalNum hconn).trans
      (edgeGeodesicTransversalNum_stackedPrismGraph_le_min_even hn hk heven)) ?_
  simpa [card_stackedPrismEvenPacking hn hk heven] using
    card_le_edgeGeodesicPackingNum hconn (isEdgeGeodesicPacking_stackedPrismEvenPacking hn hk heven)

/-- Exact edge geodesic transversal number of `stackedPrismGraph n k` for `2 ≤ n`, even `k ≥ 4`. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_of_even {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k)
    (heven : Even k) : edgeGeodesicTransversalNum (stackedPrismGraph n k) = min k (2 * n) := by
  have _ : Nontrivial (Fin n × Fin k) := stackedPrism_nontrivial hn (by omega)
  have hconn : (stackedPrismGraph n k).Connected :=
    connected_stackedPrismGraph.mpr ⟨by omega, by omega⟩
  refine le_antisymm (edgeGeodesicTransversalNum_stackedPrismGraph_le_min_even hn hk heven) ?_
  exact (edgeGeodesicPackingNum_stackedPrismGraph_of_even hn hk heven) ▸
    edgeGeodesicPackingNum_le_edgeGeodesicTransversalNum hconn

/-- For `2 ≤ n` and even `k ≥ 4`, $\mathrm{gt}_e(SP_{n,k}) = k \iff k \le 2n$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_eq_iff_of_even {n k : ℕ} (hn : 2 ≤ n)
    (hk : 4 ≤ k) (heven : Even k) :
    edgeGeodesicTransversalNum (stackedPrismGraph n k) = k ↔ k ≤ 2 * n := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_of_even hn hk heven]; omega

/-- Exact edge geodesic transversal number of `SimpleGraph.cycleGraph k □ SimpleGraph.pathGraph n`
for all `2 ≤ n` and even `k ≥ 4`. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_of_even {n k : ℕ} (hn : 2 ≤ n) (hk : 4 ≤ k)
    (heven : Even k) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph k □ SimpleGraph.pathGraph n) =
      min k (2 * n) :=
  (Iso.edgeGeodesicTransversalNum_eq (stackedPrismGraphIsoCycleBoxPath n k).symm).trans
    (edgeGeodesicTransversalNum_stackedPrismGraph_of_even hn hk heven)

end EvenCycleFormula

/-! ### 4. Exact Formula for `SP_{2,k}`, Odd-`k` Disproofs, and Vertex `gt` Counterexample -/

section PrismTwoLayersAndCounterexamples

private lemma stackedPrism_disjoint_cycleEdgeArc_cycleSubShift {m : ℕ} (hk : 3 ≤ 2 * m + 1)
    (z : Fin (2 * m + 1)) :
    Disjoint (cycleEdgeArc (cycleSubShift z m) m) (cycleEdgeArc z m) := by
  have hsub_eq : cycleSubShift z m = cycleShift z (m + 1) := by
    have h1 : cycleShift (cycleShift z (m + 1)) m = z := by
      rw [cycleShift_cycleShift, show m + 1 + m = 2 * m + 1 by omega, stackedPrism_cycleShift_self]
    have h2 := congrArg (fun w ↦ cycleSubShift w m) h1
    rw [cycleSubShift_cycleShift_cancel] at h2; exact h2.symm
  rw [hsub_eq, Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdgeArc.mp he1
  obtain ⟨j, hj, heq⟩ := mem_cycleEdgeArc.mp he2
  rw [cycleShift_cycleShift] at heq
  have hij := stackedPrism_cycleShift_inj_of_lt z (by omega) (by omega) (cycleEdge_injective hk heq)
  omega

private def prismLayerZeroFwdWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (stackedPrismGraph 2 k).Walk (0, a) (1, cycleShift a (k / 2)) :=
  ((cycleAddWalk hk a (k / 2)).boxProdRight (SimpleGraph.pathGraph 2) 0).concat
    (SimpleGraph.boxProd_adj_left.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))

private def prismLayerZeroRevWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (stackedPrismGraph 2 k).Walk (0, cycleShift a (k / 2)) (1, a) :=
  ((cycleAddWalk hk a (k / 2)).reverse.boxProdRight (SimpleGraph.pathGraph 2) 0).concat
    (SimpleGraph.boxProd_adj_left.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))

private def prismLayerOneFwdWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (stackedPrismGraph 2 k).Walk (0, a) (1, cycleShift a (k / 2)) :=
  SimpleGraph.Walk.cons
    (SimpleGraph.boxProd_adj_left.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
    ((cycleAddWalk hk a (k / 2)).boxProdRight (SimpleGraph.pathGraph 2) 1)

private def prismLayerOneRevWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (stackedPrismGraph 2 k).Walk (0, cycleShift a (k / 2)) (1, a) :=
  SimpleGraph.Walk.cons
    (SimpleGraph.boxProd_adj_left.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
    ((cycleAddWalk hk a (k / 2)).reverse.boxProdRight (SimpleGraph.pathGraph 2) 1)

private lemma isMaximalGeodesic_prismLayerZeroFwdWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (prismLayerZeroFwdWalk hk a).IsMaximalGeodesic := by
  refine stackedPrism_isMaximalGeodesic_of_length (by decide) hk _
    (Or.inl ⟨rfl, rfl⟩) (dist_cycleGraph_cycleShift hk a le_rfl) ?_
  simp [prismLayerZeroFwdWalk, stackedPrism_length_boxProdRight]; omega

private lemma isMaximalGeodesic_prismLayerZeroRevWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (prismLayerZeroRevWalk hk a).IsMaximalGeodesic := by
  refine stackedPrism_isMaximalGeodesic_of_length (by decide) hk _ (Or.inl ⟨rfl, rfl⟩)
    (by rw [SimpleGraph.dist_comm]; exact dist_cycleGraph_cycleShift hk a le_rfl) ?_
  simp [prismLayerZeroRevWalk, stackedPrism_length_boxProdRight]; omega

private lemma isMaximalGeodesic_prismLayerOneFwdWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (prismLayerOneFwdWalk hk a).IsMaximalGeodesic := by
  refine stackedPrism_isMaximalGeodesic_of_length (by decide) hk _
    (Or.inl ⟨rfl, rfl⟩) (dist_cycleGraph_cycleShift hk a le_rfl) ?_
  simp [prismLayerOneFwdWalk, stackedPrism_length_boxProdRight]; omega

private lemma isMaximalGeodesic_prismLayerOneRevWalk {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (prismLayerOneRevWalk hk a).IsMaximalGeodesic := by
  refine stackedPrism_isMaximalGeodesic_of_length (by decide) hk _ (Or.inl ⟨rfl, rfl⟩)
    (by rw [SimpleGraph.dist_comm]; exact dist_cycleGraph_cycleShift hk a le_rfl) ?_
  simp [prismLayerOneRevWalk, stackedPrism_length_boxProdRight]; omega

private lemma card_B_bounds_of_avoid_imp {m : ℕ} (hk : 3 ≤ 2 * m + 1)
    {T : Finset (Sym2 (Fin (2 * m + 1)))} {B : Finset (Fin (2 * m + 1))}
    (himp : ∀ a : Fin (2 * m + 1), (∀ d ∈ cycleEdgeArc a m, d ∉ T) →
      a ∈ B ∧ cycleShift a m ∈ B) :
    (T.card ≤ 1 → 2 * m + 1 ≤ B.card) ∧ (T.card < 3 → 2 ≤ B.card) := by
  refine ⟨fun hT1 ↦ ?_, fun hT3 ↦ ?_⟩
  · have hB_univ : B = Finset.univ := by
      ext z; simp only [Finset.mem_univ, iff_true]
      by_cases h1 : ∀ d ∈ cycleEdgeArc (cycleSubShift z m) m, d ∉ T
      · have hz := (himp (cycleSubShift z m) h1).2; rwa [cycleShift_cycleSubShift_cancel] at hz
      · push Not at h1; obtain ⟨d₁, hd₁A, hd₁T⟩ := h1
        refine (himp z fun d hdA hdT ↦ ?_).1
        have hd_ne : d ≠ d₁ := fun h ↦
          Finset.disjoint_left.mp (stackedPrism_disjoint_cycleEdgeArc_cycleSubShift hk z) hd₁A
            (h ▸ hdA)
        have h2le : 2 ≤ T.card := by
          simpa [Finset.card_pair hd_ne] using
            Finset.card_le_card (Finset.insert_subset hdT (Finset.singleton_subset_iff.mpr hd₁T))
        omega
    rw [hB_univ, Finset.card_univ, Fintype.card_fin]
  · have hnot := not_exists_card_lt_three_hitting_cycleEdgeArc_of_odd hk ⟨m, rfl⟩ hT3
    push Not at hnot; obtain ⟨a, ha⟩ := hnot
    rw [show (2 * m + 1) / 2 = m by omega] at ha
    obtain ⟨haB, hamB⟩ := himp a ha
    have hne : a ≠ cycleShift a m := fun h ↦ by
      have := stackedPrism_cycleShift_inj_of_lt a (by omega) (by omega)
        ((cycleShift_zero a).trans h)
      omega
    simpa [Finset.card_pair hne] using
      Finset.card_le_card (Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hamB))

/-- Sharp `2`-layer odd lower bound: for odd `k ≥ 3`, $\min(k, 6) \le \mathrm{gt}_e(SP_{2,k})$. -/
theorem le_edgeGeodesicTransversalNum_stackedPrismGraph_two_of_odd {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) : min k 6 ≤ edgeGeodesicTransversalNum (stackedPrismGraph 2 k) := by
  obtain ⟨m, rfl⟩ := hodd
  have _ : Nontrivial (Fin 2 × Fin (2 * m + 1)) := stackedPrism_nontrivial (by decide) hk
  have hconn : (stackedPrismGraph 2 (2 * m + 1)).Connected :=
    connected_stackedPrismGraph.mpr ⟨by decide, by omega⟩
  obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
  rw [← hScard]; by_contra! hlt
  let liftLayer (i : Fin 2) (d : Sym2 (Fin (2 * m + 1))) : Sym2 (Fin 2 × Fin (2 * m + 1)) :=
    d.map fun x ↦ (i, x)
  let vertEdge (x : Fin (2 * m + 1)) : Sym2 (Fin 2 × Fin (2 * m + 1)) := s((0, x), (1, x))
  let S₀ := (SimpleGraph.cycleGraph (2 * m + 1)).edgeFinset.filter fun d ↦ liftLayer 0 d ∈ S
  let S₁ := (SimpleGraph.cycleGraph (2 * m + 1)).edgeFinset.filter fun d ↦ liftLayer 1 d ∈ S
  let B : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun x ↦ vertEdge x ∈ S
  have hlift_inj : ∀ i : Fin 2, Function.Injective (liftLayer i) :=
    fun _ ↦ Sym2.map.injective (fun _ _ h ↦ congrArg Prod.snd h)
  have hvert_inj : Function.Injective vertEdge :=
    stackedPrism_layerZeroEdge_injective (by decide : 2 ≤ 2)
  have hfst0 : ∀ e ∈ S₀.image (liftLayer 0), e.map Prod.fst = s((0 : Fin 2), 0) := by
    intro e he; obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp he; refine Sym2.ind (fun _ _ ↦ rfl) d
  have hfst1 : ∀ e ∈ S₁.image (liftLayer 1), e.map Prod.fst = s((1 : Fin 2), 1) := by
    intro e he; obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp he; refine Sym2.ind (fun _ _ ↦ rfl) d
  have hfstB : ∀ e ∈ B.image vertEdge, e.map Prod.fst = s((0 : Fin 2), 1) := by
    intro e he; obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp he; rfl
  have hdisj01 : Disjoint (S₀.image (liftLayer 0)) (S₁.image (liftLayer 1)) :=
    Finset.disjoint_left.mpr fun e he0 he1 ↦
      absurd ((hfst0 e he0).symm.trans (hfst1 e he1)) (by decide)
  have hdisj01B : Disjoint (S₀.image (liftLayer 0) ∪ S₁.image (liftLayer 1))
      (B.image vertEdge) := Finset.disjoint_left.mpr fun e he01 heB ↦ by
    rcases Finset.mem_union.mp he01 with he0 | he1
    · exact absurd ((hfst0 e he0).symm.trans (hfstB e heB)) (by decide)
    · exact absurd ((hfst1 e he1).symm.trans (hfstB e heB)) (by decide)
  have hsubS : (S₀.image (liftLayer 0) ∪ S₁.image (liftLayer 1)) ∪ B.image vertEdge ⊆ S := by
    intro e he; rcases Finset.mem_union.mp he with he01 | heB
    · rcases Finset.mem_union.mp he01 with he0 | he1 <;>
        [obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he0;
         obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he1] <;>
        exact (Finset.mem_filter.mp hd).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp heB; exact (Finset.mem_filter.mp hx).2
  have hsum : S₀.card + S₁.card + B.card ≤ S.card := calc
    S₀.card + S₁.card + B.card
      = (S₀.image (liftLayer 0)).card + (S₁.image (liftLayer 1)).card +
          (B.image vertEdge).card := by
        rw [Finset.card_image_of_injective _ (hlift_inj 0),
          Finset.card_image_of_injective _ (hlift_inj 1),
          Finset.card_image_of_injective _ hvert_inj]
    _ = ((S₀.image (liftLayer 0) ∪ S₁.image (liftLayer 1)) ∪ B.image vertEdge).card := by
        rw [Finset.card_union_of_disjoint hdisj01B, Finset.card_union_of_disjoint hdisj01]
    _ ≤ S.card := Finset.card_le_card hsubS
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have harc_mem : ∀ (a : Fin (2 * m + 1)) {d : Sym2 (Fin (2 * m + 1))},
      d ∈ (cycleAddWalk hk a m).edges →
        d ∈ cycleEdgeArc a m ∧ d ∈ (SimpleGraph.cycleGraph (2 * m + 1)).edgeFinset :=
    fun a {_} hd ↦
      ⟨by rw [← edges_toFinset_cycleAddWalk hk a m, List.mem_toFinset]; exact hd,
        SimpleGraph.mem_edgeFinset.mpr ((cycleAddWalk hk a m).edges_subset_edgeSet hd)⟩
  have himp0 : ∀ a : Fin (2 * m + 1), (∀ d ∈ cycleEdgeArc a m, d ∉ S₀) →
      a ∈ B ∧ cycleShift a m ∈ B := fun a ha ↦ ⟨by
    obtain ⟨e, hep, heS⟩ := hS.2 (prismLayerZeroRevWalk hk a)
      (isMaximalGeodesic_prismLayerZeroRevWalk hk a)
    rw [prismLayerZeroRevWalk, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, edges_boxProdRight,
      SimpleGraph.Walk.edges_reverse, List.mem_map] at hep
    rcases hep with ⟨d, hd, rfl⟩ | rfl
    · rw [List.mem_reverse, hdiv] at hd; obtain ⟨hda, hde⟩ := harc_mem a hd
      exact absurd (Finset.mem_filter.mpr ⟨hde, heS⟩) (ha d hda)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, heS⟩, by
    obtain ⟨e, hep, heS⟩ := hS.2 (prismLayerZeroFwdWalk hk a)
      (isMaximalGeodesic_prismLayerZeroFwdWalk hk a)
    rw [prismLayerZeroFwdWalk, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, edges_boxProdRight, List.mem_map] at hep
    rcases hep with ⟨d, hd, rfl⟩ | rfl
    · rw [hdiv] at hd; obtain ⟨hda, hde⟩ := harc_mem a hd
      exact absurd (Finset.mem_filter.mpr ⟨hde, heS⟩) (ha d hda)
    · rw [hdiv] at heS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩⟩
  have himp1 : ∀ a : Fin (2 * m + 1), (∀ d ∈ cycleEdgeArc a m, d ∉ S₁) →
      a ∈ B ∧ cycleShift a m ∈ B := fun a ha ↦ ⟨by
    obtain ⟨e, hep, heS⟩ := hS.2 (prismLayerOneFwdWalk hk a)
      (isMaximalGeodesic_prismLayerOneFwdWalk hk a)
    rw [prismLayerOneFwdWalk, SimpleGraph.Walk.edges_cons, List.mem_cons, edges_boxProdRight,
      List.mem_map] at hep
    rcases hep with rfl | ⟨d, hd, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, heS⟩
    · rw [hdiv] at hd; obtain ⟨hda, hde⟩ := harc_mem a hd
      exact absurd (Finset.mem_filter.mpr ⟨hde, heS⟩) (ha d hda), by
    obtain ⟨e, hep, heS⟩ := hS.2 (prismLayerOneRevWalk hk a)
      (isMaximalGeodesic_prismLayerOneRevWalk hk a)
    rw [prismLayerOneRevWalk, SimpleGraph.Walk.edges_cons, List.mem_cons, edges_boxProdRight,
      SimpleGraph.Walk.edges_reverse, List.mem_map] at hep
    rcases hep with rfl | ⟨d, hd, rfl⟩
    · rw [hdiv] at heS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩
    · rw [List.mem_reverse, hdiv] at hd; obtain ⟨hda, hde⟩ := harc_mem a hd
      exact absurd (Finset.mem_filter.mpr ⟨hde, heS⟩) (ha d hda)⟩
  have ⟨h0_1, h0_3⟩ := card_B_bounds_of_avoid_imp hk himp0
  have ⟨h1_1, h1_3⟩ := card_B_bounds_of_avoid_imp hk himp1
  omega

/-- Exact edge geodesic transversal number of `stackedPrismGraph 2 k` for all odd `k ≥ 3`. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_of_odd {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) : edgeGeodesicTransversalNum (stackedPrismGraph 2 k) = min k 6 :=
  le_antisymm
    (edgeGeodesicTransversalNum_stackedPrismGraph_le_min_odd (by decide : 2 ≤ 2) hk hodd)
    (le_edgeGeodesicTransversalNum_stackedPrismGraph_two_of_odd hk hodd)

/-- Complete closed-form evaluation of `edgeGeodesicTransversalNum (stackedPrismGraph 2 k)` for
every `k ≥ 3`: equals `min k 4` when `k` is even and `min k 6` when `k` is odd. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two {k : ℕ} (hk : 3 ≤ k) :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 k) =
      if Even k then min k 4 else min k 6 := by
  split_ifs with heven
  · obtain ⟨m, hm⟩ := heven
    exact edgeGeodesicTransversalNum_stackedPrismGraph_of_even (by decide) (by omega) ⟨m, hm⟩
  · exact edgeGeodesicTransversalNum_stackedPrismGraph_two_of_odd hk (Nat.not_even_iff_odd.mp heven)

/-- For `k ≥ 3`, $\mathrm{gt}_e(SP_{2,k}) = k \iff k \le 5$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_eq_iff {k : ℕ} (hk : 3 ≤ k) :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 k) = k ↔ k ≤ 5 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_two hk]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · simp only [Even.add_self, ↓reduceIte]; omega
  · simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]; obtain ⟨m, rfl⟩ := hodd; omega

/-- Whenever `2 ≤ n`, `3 ≤ k`, `k` is odd, and `3 * n < k`, $\mathrm{gt}_e(SP_{n,k}) < k$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_lt_of_odd {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hodd : Odd k) (hkn : 3 * n < k) : edgeGeodesicTransversalNum (stackedPrismGraph n k) < k :=
  (edgeGeodesicTransversalNum_stackedPrismGraph_le_min_odd hn hk hodd).trans_lt (by omega)

/-- Whenever `2 ≤ n`, `3 ≤ k`, `k` is odd, and `3 * n < k`, $\mathrm{gt}_e(SP_{n,k}) \ne k$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_ne_of_odd {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hodd : Odd k) (hkn : 3 * n < k) : edgeGeodesicTransversalNum (stackedPrismGraph n k) ≠ k :=
  (edgeGeodesicTransversalNum_stackedPrismGraph_lt_of_odd hn hk hodd hkn).ne

/-- Concrete evaluation on the hexagonal prism $SP_{2,6}$: $\mathrm{gt}_e(SP_{2,6}) = 4$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_six :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 6) = 4 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_of_even (by decide) (by decide) ⟨3, rfl⟩]; decide

/-- Concrete counterexample on $SP_{2,6}$: $\mathrm{gt}_e(SP_{2,6}) \ne 6$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_six_ne :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 6) ≠ 6 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_two_six]; decide

/-- Concrete evaluation $\mathrm{gt}_e(C_6 \mathbin{\square} P_2) = 4$ on $Y_{6,2}$. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_six_two :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph 6 □ SimpleGraph.pathGraph 2) = 4 :=
  (Iso.edgeGeodesicTransversalNum_eq (stackedPrismGraphIsoCycleBoxPath 2 6).symm).trans
    edgeGeodesicTransversalNum_stackedPrismGraph_two_six

/-- Concrete counterexample $\mathrm{gt}_e(C_6 \mathbin{\square} P_2) \ne 6$ on $Y_{6,2}$. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_six_two_ne :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph 6 □ SimpleGraph.pathGraph 2) ≠ 6 := by
  rw [edgeGeodesicTransversalNum_cycleBoxPath_six_two]; decide

/-- Concrete evaluation on the heptagonal prism $SP_{2,7}$: $\mathrm{gt}_e(SP_{2,7}) = 6$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_seven :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 7) = 6 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_two_of_odd (k := 7) (by decide) ⟨3, rfl⟩]; decide

/-- Concrete odd-$k$ counterexample on $SP_{2,7}$: $\mathrm{gt}_e(SP_{2,7}) \ne 7$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_seven_ne :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 7) ≠ 7 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_two_seven]; decide

/-- Concrete evaluation $\mathrm{gt}_e(C_7 \mathbin{\square} P_2) = 6$ on $Y_{7,2}$. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_seven_two :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph 7 □ SimpleGraph.pathGraph 2) = 6 :=
  (Iso.edgeGeodesicTransversalNum_eq (stackedPrismGraphIsoCycleBoxPath 2 7).symm).trans
    edgeGeodesicTransversalNum_stackedPrismGraph_two_seven

/-- Concrete counterexample $\mathrm{gt}_e(C_7 \mathbin{\square} P_2) \ne 7$ on $Y_{7,2}$. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_seven_two_ne :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph 7 □ SimpleGraph.pathGraph 2) ≠ 7 := by
  rw [edgeGeodesicTransversalNum_cycleBoxPath_seven_two]; decide

/-- Concrete evaluation on the octagonal prism $SP_{2,8}$: $\mathrm{gt}_e(SP_{2,8}) = 4$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_eight :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 8) = 4 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_of_even (by decide) (by decide) ⟨4, rfl⟩]; decide

/-- Concrete counterexample on $SP_{2,8}$: $\mathrm{gt}_e(SP_{2,8}) \ne 8$. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_eight_ne :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 8) ≠ 8 := by
  rw [edgeGeodesicTransversalNum_stackedPrismGraph_two_eight]; decide

/-- Concrete evaluation $\mathrm{gt}_e(C_8 \mathbin{\square} P_2) = 4$ on $Y_{8,2}$. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_eight_two :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph 8 □ SimpleGraph.pathGraph 2) = 4 :=
  (Iso.edgeGeodesicTransversalNum_eq (stackedPrismGraphIsoCycleBoxPath 2 8).symm).trans
    edgeGeodesicTransversalNum_stackedPrismGraph_two_eight

/-- Concrete counterexample $\mathrm{gt}_e(C_8 \mathbin{\square} P_2) \ne 8$ on $Y_{8,2}$. -/
theorem edgeGeodesicTransversalNum_cycleBoxPath_eight_two_ne :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph 8 □ SimpleGraph.pathGraph 2) ≠ 8 := by
  rw [edgeGeodesicTransversalNum_cycleBoxPath_eight_two]; decide

private lemma cycleGraph_four_adj_iff (a b : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj a b ↔ b = a + 1 ∨ a = b + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ h.elim
    (fun hb ↦ hb ▸ TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) a)
    (fun ha ↦ ha ▸ (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) b).symm)⟩

/-- Explicit Gray-code graph isomorphism $SP_{2,4} \simeq_g Q_3$ identifying `stackedPrismGraph 2 4`
with `SimpleGraph.hypercubeGraph 3`. -/
def stackedPrismTwoFourIsoHypercubeThree :
    stackedPrismGraph 2 4 ≃g SimpleGraph.hypercubeGraph 3 where
  toFun ij := ![decide (ij.1 = 1), decide (ij.2 = 1 ∨ ij.2 = 2), decide (ij.2 = 2 ∨ ij.2 = 3)]
  invFun v :=
    (if v 0 then 1 else 0,
      match v 1, v 2 with
      | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3)
  left_inv := by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
  right_inv := by
    intro v
    have hv : v = ![v 0, v 1, v 2] := by funext t; fin_cases t <;> rfl
    rw [hv]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl
  map_rel_iff' := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one, stackedPrismGraph_def,
      SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, cycleGraph_four_adj_iff]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide

/-- Coordinate formula for `stackedPrismTwoFourIsoHypercubeThree`. -/
@[simp, grind =] theorem stackedPrismTwoFourIsoHypercubeThree_apply (ij : Fin 2 × Fin 4) :
    stackedPrismTwoFourIsoHypercubeThree ij =
      ![decide (ij.1 = 1), decide (ij.2 = 1 ∨ ij.2 = 2), decide (ij.2 = 2 ∨ ij.2 = 3)] := rfl

/-- Inverse coordinate formula for `stackedPrismTwoFourIsoHypercubeThree`. -/
@[simp, grind =] theorem stackedPrismTwoFourIsoHypercubeThree_symm_apply (v : Fin 3 → Bool) :
    stackedPrismTwoFourIsoHypercubeThree.symm v =
      (if v 0 then 1 else 0,
        match v 1, v 2 with
        | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3) := rfl

/-- The vertex geodesic transversal number of $SP_{2,4}$ equals `3`. -/
theorem geodesicTransversalNum_stackedPrismGraph_two_four :
    (stackedPrismGraph 2 4).geodesicTransversalNum = 3 :=
  stackedPrismTwoFourIsoHypercubeThree.geodesicTransversalNum_eq.trans
    geodesicTransversalNum_hypercubeGraph_three_eq_three

/-- Concrete counterexample for $\mathrm{gt}$ on $SP_{2,4}$: $\mathrm{gt}(SP_{2,4}) = 3 \ne 4$. -/
theorem geodesicTransversalNum_stackedPrismGraph_two_four_ne :
    (stackedPrismGraph 2 4).geodesicTransversalNum ≠ 4 := by
  rw [geodesicTransversalNum_stackedPrismGraph_two_four]; decide

/-- The vertex geodesic transversal number of $Y_{4,2} = C_4 \mathbin{\square} P_2$ equals `3`. -/
theorem geodesicTransversalNum_cycleBoxPath_four_two :
    (SimpleGraph.cycleGraph 4 □ SimpleGraph.pathGraph 2).geodesicTransversalNum = 3 :=
  (stackedPrismGraphIsoCycleBoxPath 2 4).symm.geodesicTransversalNum_eq.trans
    geodesicTransversalNum_stackedPrismGraph_two_four

/-- Concrete counterexample $\mathrm{gt}(C_4 \mathbin{\square} P_2) \ne 4$ on $Y_{4,2}$. -/
theorem geodesicTransversalNum_cycleBoxPath_four_two_ne :
    (SimpleGraph.cycleGraph 4 □ SimpleGraph.pathGraph 2).geodesicTransversalNum ≠ 4 := by
  rw [geodesicTransversalNum_cycleBoxPath_four_two]; decide

/-- Meanwhile, the edge geodesic transversal number of $SP_{2,4}$ equals `4`. -/
theorem edgeGeodesicTransversalNum_stackedPrismGraph_two_four :
    edgeGeodesicTransversalNum (stackedPrismGraph 2 4) = 4 :=
  edgeGeodesicTransversalNum_stackedPrismGraph_eq_of_div_le (by decide) (by decide) (by decide)

end PrismTwoLayersAndCounterexamples

end Papers.arxiv_2610_36821
