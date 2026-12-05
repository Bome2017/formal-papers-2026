module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26761.Defs
public import Papers.arxiv_2606_26761.MisPreprocessing

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2606_26761.PolyTimeAcyclic

/-!
# Balanced Bipartite Forest-Number Language and MIS Reduction Gadget

Formalizes the balanced bipartite forest-number decision problem and the edge-copy multiplier
gadget of Daniel Iľkovič, *Maximum Forest Number of General Bipartite Graphs: Structural and
Complexity Results* (`arXiv:2606.26761v1`), over `SimpleGraph.FinGraph` and
`SimpleGraph.encodeFinGraph` under standard Lean axioms:

1. **Balanced bipartite graphs & $\mathrm{NP}$ membership**:
   `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph`, baseline forest-number bounds
   ($f(B) \ge n + 1$ for $n \ge 1$), both the ambient `SimpleGraph.FinGraph` decision language
   `Papers.arxiv_2606_26761.balancedBipartiteForestLanguage`
   (`Papers.arxiv_2606_26761.inNP_balancedBipartiteForestLanguage`) and the balanced-bipartite
   subtype language `Papers.arxiv_2606_26761.balancedBipartiteSubtypeForestLanguage` over
   `Papers.arxiv_2606_26761.BalancedBipartiteFinGraph` verified purely via subset certificates
   $S \subseteq V(B)$ (`Papers.arxiv_2606_26761.inNP_balancedBipartiteSubtypeForestLanguage`).
2. **Edge-code indexing & balanced-bipartite MIS gadget**: strictly upper-triangular edge
   enumeration (`Papers.arxiv_2606_26761.upperEdgePred`,
   `Papers.arxiv_2606_26761.upperEdgeCodes`, `Papers.arxiv_2606_26761.upperEdgeCount`,
   `Papers.arxiv_2606_26761.isEndpointOfEdgeIdx`) and the balanced bipartite graph gadget
   `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite` ($M = v^2$, $n = M e + K - 1$),
   with `Papers.arxiv_2606_26761.isBalancedBipartiteFinGraph_normalizedMisToBalancedBipartite`.

## Main declarations

- **Balanced bipartite graphs & $\mathrm{NP}$ membership**:
  `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph`,
  `Papers.arxiv_2606_26761.isBalancedBipartiteFinGraph_def`,
  `Papers.arxiv_2606_26761.isBalancedBipartiteFinGraph_iff`,
  `Papers.arxiv_2606_26761.isBalancedBipartiteFinGraph_part_spec`,
  `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph.numVertices_mod_two`,
  `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph.two_mul_div_two`,
  `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph.div_two_add_one_le_forestNum`,
  `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph.forestNum_eq_div_two_add_one_iff`,
  `Papers.arxiv_2606_26761.balancedBipartiteForestLanguage`,
  `Papers.arxiv_2606_26761.balancedBipartiteForestLanguage_def`,
  `Papers.arxiv_2606_26761.mem_balancedBipartiteForestLanguage_iff`,
  `Papers.arxiv_2606_26761.inNP_balancedBipartiteForestLanguage`,
  `Papers.arxiv_2606_26761.BalancedBipartiteFinGraph`,
  `Papers.arxiv_2606_26761.encodeBalancedBipartiteFinGraph`,
  `Papers.arxiv_2606_26761.encodeBalancedBipartiteFinGraph_def`,
  `Papers.arxiv_2606_26761.balancedBipartiteSubtypeForestLanguage`,
  `Papers.arxiv_2606_26761.balancedBipartiteSubtypeForestLanguage_def`,
  `Papers.arxiv_2606_26761.mem_balancedBipartiteSubtypeForestLanguage_iff`,
  `Papers.arxiv_2606_26761.inNP_balancedBipartiteSubtypeForestLanguage`.
- **Edge-code indexing & balanced-bipartite MIS gadget**:
  `Papers.arxiv_2606_26761.upperEdgePred`, `Papers.arxiv_2606_26761.upperEdgePred_def`,
  `Papers.arxiv_2606_26761.upperEdgeCodes`, `Papers.arxiv_2606_26761.upperEdgeCodes_def`,
  `Papers.arxiv_2606_26761.upperEdgeCount`, `Papers.arxiv_2606_26761.upperEdgeCount_def`,
  `Papers.arxiv_2606_26761.upperEdgeEquiv`,
  `Papers.arxiv_2606_26761.upperEdgeCount_eq_card_edgeFinset`,
  `Papers.arxiv_2606_26761.isEndpointOfEdgeIdx`,
  `Papers.arxiv_2606_26761.isEndpointOfEdgeIdx_def`,
  `Papers.arxiv_2606_26761.isEndpointOfEdgeIdx_eq_true_iff`,
  `Papers.arxiv_2606_26761.computableInPolyTime_upperEdgePred`,
  `Papers.arxiv_2606_26761.computableInPolyTime_upperEdgeCount`,
  `Papers.arxiv_2606_26761.computableInPolyTime_isEndpointOfEdgeIdx`,
  `Papers.arxiv_2606_26761.bipCrossAdj`, `Papers.arxiv_2606_26761.bipCrossAdj_def`,
  `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite`,
  `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite_def`,
  `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite_numVertices`,
  `Papers.arxiv_2606_26761.misMult`, `Papers.arxiv_2606_26761.misMult_def`,
  `Papers.arxiv_2606_26761.misHalf`, `Papers.arxiv_2606_26761.misHalf_def`,
  `Papers.arxiv_2606_26761.numVertices_bip`,
  `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite_adj_iff`,
  `Papers.arxiv_2606_26761.isBalancedBipartiteFinGraph_normalizedMisToBalancedBipartite`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2606.26761v1`):
- Section 2 (line 71): `Papers.arxiv_2606_26761.IsBalancedBipartiteFinGraph` and
  `Papers.arxiv_2606_26761.BalancedBipartiteFinGraph`.
- Section 3, second theorem (lines 186--207):
  `Papers.arxiv_2606_26761.balancedBipartiteForestLanguage`,
  `Papers.arxiv_2606_26761.inNP_balancedBipartiteForestLanguage`,
  `Papers.arxiv_2606_26761.balancedBipartiteSubtypeForestLanguage`,
  `Papers.arxiv_2606_26761.inNP_balancedBipartiteSubtypeForestLanguage`, and the balanced
  bipartite graph construction `Papers.arxiv_2606_26761.normalizedMisToBalancedBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_26761

open Computability

/-! ### Section 1: Local Combinators and Adjacency-Matrix Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma computableInPolyTime_encodeFinGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma length_range_filter_bool (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ f u.1 = true).card := by
  have hlen : ((List.finRange n).filter fun u ↦ f u.1).length =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ f u.1 = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext x; simp
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hlen, hmap, List.filter_map, List.length_map]
  rfl

/-! ### Section 2: Balanced Bipartite Graphs and the Forest-Number Decision Language -/

/-- A finite simple graph `I : SimpleGraph.FinGraph` is **balanced bipartite** if its vertex set
`Fin I.1` admits a covering bipartition `(X, Y)` of `I.2` with `X.ncard = Y.ncard`. -/
@[expose]
def IsBalancedBipartiteFinGraph (I : SimpleGraph.FinGraph) : Prop :=
  ∃ X Y : Set (Fin I.1), I.2.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard

lemma isBalancedBipartiteFinGraph_def (I : SimpleGraph.FinGraph) :
    IsBalancedBipartiteFinGraph I =
      (∃ X Y : Set (Fin I.1), I.2.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard) :=
  rfl

@[simp, grind =]
theorem isBalancedBipartiteFinGraph_iff {I : SimpleGraph.FinGraph} :
    IsBalancedBipartiteFinGraph I ↔
      ∃ X Y : Set (Fin I.1), I.2.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard :=
  Iff.rfl

/-- Any balanced covering bipartition `(X, Y)` of `I : SimpleGraph.FinGraph` satisfies `Y = Xᶜ`,
`I.1 = 2 * X.ncard`, `X.ncard = I.1 / 2`, and `Y.ncard = I.1 / 2`. -/
theorem isBalancedBipartiteFinGraph_part_spec {I : SimpleGraph.FinGraph} {X Y : Set (Fin I.1)}
    (hB : I.2.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (heq : X.ncard = Y.ncard) :
    Y = Xᶜ ∧ I.1 = 2 * X.ncard ∧ X.ncard = I.1 / 2 ∧ Y.ncard = I.1 / 2 := by
  have hY : Y = Xᶜ := Set.ext fun u ↦
    ⟨fun huY ↦ Set.disjoint_right.mp hB.disjoint huY, fun huXc ↦ by
      rcases (hcov.symm ▸ Set.mem_univ u : u ∈ X ∪ Y) with huX | huY
      · exact (huXc huX).elim
      · exact huY⟩
  have hunion := Set.ncard_union_eq hB.disjoint X.toFinite Y.toFinite
  rw [hcov, Set.ncard_univ, Nat.card_fin, ← heq] at hunion
  exact ⟨hY, by omega, by omega, by omega⟩

/-- Every balanced bipartite `I : SimpleGraph.FinGraph` has an even number of vertices. -/
theorem IsBalancedBipartiteFinGraph.numVertices_mod_two {I : SimpleGraph.FinGraph}
    (h : IsBalancedBipartiteFinGraph I) : I.1 % 2 = 0 := by
  obtain ⟨X, Y, hB, hcov, heq⟩ := h
  have := isBalancedBipartiteFinGraph_part_spec hB hcov heq; omega

/-- For any balanced bipartite `I : SimpleGraph.FinGraph`, `2 * (I.1 / 2) = I.1`. -/
theorem IsBalancedBipartiteFinGraph.two_mul_div_two {I : SimpleGraph.FinGraph}
    (h : IsBalancedBipartiteFinGraph I) : 2 * (I.1 / 2) = I.1 := by
  have := IsBalancedBipartiteFinGraph.numVertices_mod_two h; omega

/-- Every nonempty balanced bipartite graph `I : SimpleGraph.FinGraph` (`0 < I.1`) satisfies
`I.1 / 2 + 1 ≤ forestNum I.2`. -/
theorem IsBalancedBipartiteFinGraph.div_two_add_one_le_forestNum {I : SimpleGraph.FinGraph}
    (h : IsBalancedBipartiteFinGraph I) (hpos : 0 < I.1) : I.1 / 2 + 1 ≤ forestNum I.2 := by
  obtain ⟨X, Y, hB, hcov, heq⟩ := h
  obtain ⟨_, h2X, _, hYcard⟩ := isBalancedBipartiteFinGraph_part_spec hB hcov heq
  exact hYcard ▸
    IsBipartiteWith.ncard_right_add_one_le_forestNum hB (Set.nonempty_of_ncard_ne_zero (by omega))

/-- For any nonempty balanced bipartite graph `I : SimpleGraph.FinGraph`, its forest number equals
the baseline `I.1 / 2 + 1` if and only if `¬ (I.1 / 2 + 2 ≤ forestNum I.2)`. -/
theorem IsBalancedBipartiteFinGraph.forestNum_eq_div_two_add_one_iff {I : SimpleGraph.FinGraph}
    (h : IsBalancedBipartiteFinGraph I) (hpos : 0 < I.1) :
    forestNum I.2 = I.1 / 2 + 1 ↔ ¬ (I.1 / 2 + 2 ≤ forestNum I.2) := by
  have := IsBalancedBipartiteFinGraph.div_two_add_one_le_forestNum h hpos; omega

/-- The canonical balanced-bipartite forest-number decision language: finite simple graphs
`I : SimpleGraph.FinGraph` that are balanced bipartite on $2n = I.1$ vertices and satisfy
$f(I.2) \ge n + 2$. -/
@[expose]
def balancedBipartiteForestLanguage : Set SimpleGraph.FinGraph :=
  {I | IsBalancedBipartiteFinGraph I ∧ I.1 / 2 + 2 ≤ forestNum I.2}

lemma balancedBipartiteForestLanguage_def :
    balancedBipartiteForestLanguage =
      {I : SimpleGraph.FinGraph | IsBalancedBipartiteFinGraph I ∧ I.1 / 2 + 2 ≤ forestNum I.2} :=
  rfl

@[simp, grind =]
theorem mem_balancedBipartiteForestLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ balancedBipartiteForestLanguage ↔
      IsBalancedBipartiteFinGraph I ∧ I.1 / 2 + 2 ≤ forestNum I.2 := Iff.rfl

/-- Deciding whether a balanced bipartite graph `I : SimpleGraph.FinGraph` on $2n$ vertices has
forest number at least $n + 2$ belongs to `InNP SimpleGraph.encodeFinGraph`. -/
theorem inNP_balancedBipartiteForestLanguage :
    InNP SimpleGraph.encodeFinGraph balancedBipartiteForestLanguage := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    hI.comp computableInPolyTime_numVertices_finGraph
  have hNdiv2 := pdiv hN (pconst 2)
  have hchkEven := peq (pmod hN (pconst 2)) (pconst 0)
  have hchkBal := peq (hN.count_lt (pgetD (pfst.comp hw) psnd)) hNdiv2
  have hbitsUV : ComputableInPolyTime encUV id
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((pfst.comp pfst).comp hI).comp computableInPolyTime_encodeFinGraph_bits
  have hNUV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1) := (pfst.comp pfst).comp hN
  have hwUV : ComputableInPolyTime encUV id (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp hw
  have huUV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hvUV : ComputableInPolyTime encUV unaryUnit Prod.snd := psnd
  have hadjUV := pgetD hbitsUV (padd (pmul huUV hNUV) hvUV)
  have hdiffSideUV := ((pgetD hwUV huUV).beq_bool (pgetD hwUV hvUV)).not
  have hchkBip := hN.forall_lt ((pfst.comp hN).forall_lt (hadjUV.not.or hdiffSideUV))
  have hcntS := hN.count_lt (pgetD (pfst.comp hw) (padd (pfst.comp hN) psnd))
  have hchkCardS := ple (padd hNdiv2 (pconst 2)) hcntS
  have hmaskS := hN.build_bool_list (pgetD (pfst.comp hw) (padd (pfst.comp hN) psnd))
  have hchkAcycS := (hI.prodMk hmaskS).comp computableInPolyTime_decideInducedAcyclicBool
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X, _,
    (((hchkEven.and hchkBal).and hchkBip).and hchkCardS).and hchkAcycS, fun I ↦ ?_⟩
  simp only [mem_balancedBipartiteForestLanguage_iff, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, SimpleGraph.length_encodeFinGraph, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_eq_false_iff_ne,
    Function.comp_apply, decideInducedAcyclicBool_eq_true_iff]
  constructor
  · rintro ⟨hbal, hfor⟩
    classical
    obtain ⟨X, Y, hB, hcov, heq⟩ := hbal
    obtain ⟨hYcompl, h2X, hXcard, _⟩ := isBalancedBipartiteFinGraph_part_spec hB hcov heq
    obtain ⟨S, hS_for, hS_card⟩ := le_forestNum_iff.mp hfor
    let wX : List Bool := (List.finRange I.1).map fun u ↦ decide (u ∈ X)
    let wS : List Bool := (List.finRange I.1).map fun u ↦ decide (u ∈ S)
    let w : List Bool := wX ++ wS
    have hwX_len : wX.length = I.1 := by simp [wX]
    have hw_len : w.length ≤ 2 * (I.1 * I.1) := by
      have hsq : I.1 ≤ I.1 * I.1 := Nat.le_mul_self I.1
      have hlen : w.length = 2 * I.1 := by simp [w, wX, wS]; omega
      omega
    have hw_left : ∀ {u : ℕ} (hu : u < I.1),
        w.getD u false = decide ((⟨u, hu⟩ : Fin I.1) ∈ X) := fun {u} hu ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwX_len]; exact hu)]
      simp [wX, hu]
    have hw_right : ∀ {u : ℕ} (hu : u < I.1),
        w.getD (I.1 + u) false = decide ((⟨u, hu⟩ : Fin I.1) ∈ S) := fun {u} hu ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hwX_len]; omega), hwX_len,
        show I.1 + u - I.1 = u by omega]
      simp [wS, hu]
    refine ⟨w, hw_len, ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [length_range_filter_bool, ← hXcard, Set.ncard_eq_toFinset_card X X.toFinite]
      congr 1; ext u; rw [Finset.mem_filter, hw_left u.2]; simp
    · intro u hu v hv
      by_cases hadj_bit : (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true
      · right
        have hent := encodeFinGraph_getD_entry I ⟨u, hu⟩ ⟨v, hv⟩
        change (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = _ at hent
        rw [hent] at hadj_bit
        have hadj : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hadj_bit
        rw [hw_left hu, hw_left hv]
        rcases hB.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
        · rw [hYcompl] at hvY; simp [huX, show (⟨v, hv⟩ : Fin I.1) ∉ X from hvY]
        · rw [hYcompl] at huY; simp [show (⟨u, hu⟩ : Fin I.1) ∉ X from huY, hvX]
      · left; exact Bool.eq_false_iff.mpr hadj_bit
    · rw [length_range_filter_bool]
      have hcard_S : ((Finset.univ : Finset (Fin I.1)).filter
          fun u ↦ w.getD (I.1 + u.1) false = true) = S := Finset.ext fun u ↦ by
        rw [Finset.mem_filter, hw_right u.2]; simp
      rwa [hcard_S]
    · have hset :
          {u : Fin I.1 | ((List.range I.1).map fun idx ↦ w.getD (I.1 + idx) false).getD u.1 false =
            true} = (S : Set (Fin I.1)) := Set.ext fun u ↦ by
        rw [Set.mem_ofPred_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range u.2, Option.map_some, Option.getD_some, hw_right u.2]
        simp
      rwa [hset, ← isInducedForest_iff]
  · rintro ⟨w, _, ⟨⟨⟨hmod, hcntX_eq⟩, hbip⟩, hcntS_ge⟩, hAcyc⟩
    let X : Set (Fin I.1) := {u | w.getD u.1 false = true}
    let Y : Set (Fin I.1) := Xᶜ
    have hXcard : X.ncard = I.1 / 2 := by
      rw [length_range_filter_bool] at hcntX_eq
      rw [Set.ncard_eq_toFinset_card X X.toFinite, ← hcntX_eq]
      congr 1; ext u; simp [X]
    have hcov : X ∪ Y = Set.univ := Set.union_compl_self X
    have hdisj : Disjoint X Y := disjoint_compl_right
    have hYcard : X.ncard = Y.ncard := by
      have hunion := Set.ncard_union_eq hdisj X.toFinite Y.toFinite
      rw [hcov, Set.ncard_univ, Nat.card_fin, hXcard] at hunion; omega
    have hB : I.2.IsBipartiteWith X Y := ⟨hdisj, fun u v hadj ↦ by
      have hent := encodeFinGraph_getD_entry I u v
      change (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false = _ at hent
      let _ := Classical.decRel I.2.Adj
      have hbit : (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false = true := by
        rw [hent]; exact decide_eq_true hadj
      rcases hbip u.1 u.2 v.1 v.2 with hfalse | hne_side
      · exact Bool.noConfusion (hfalse.symm.trans hbit)
      · cases hwu : w.getD u.1 false <;> cases hwv : w.getD v.1 false
        · exact (hne_side (hwu.trans hwv.symm)).elim
        · exact Or.inr ⟨fun huX : w.getD u.1 false = true ↦ Bool.noConfusion (hwu.symm.trans huX),
            hwv⟩
        · exact Or.inl ⟨hwu,
            fun hvX : w.getD v.1 false = true ↦ Bool.noConfusion (hwv.symm.trans hvX)⟩
        · exact (hne_side (hwu.trans hwv.symm)).elim⟩
    let S : Finset (Fin I.1) := Finset.univ.filter fun u ↦ w.getD (I.1 + u.1) false = true
    have hScard : I.1 / 2 + 2 ≤ S.card := by rwa [length_range_filter_bool] at hcntS_ge
    have hSfor : IsInducedForest I.2 (S : Set (Fin I.1)) := by
      rw [isInducedForest_iff]
      have hset : (S : Set (Fin I.1)) =
          {u : Fin I.1 | ((List.range I.1).map fun idx ↦ w.getD (I.1 + idx) false).getD u.1 false =
            true} := Set.ext fun u ↦ by simp [S, List.getD_eq_getElem?_getD]
      rwa [hset]
    exact ⟨⟨X, Y, hB, hcov, hYcard⟩, le_forestNum_iff.mpr ⟨S, hSfor, hScard⟩⟩

/-- Subtype of balanced bipartite finite simple graphs `B : SimpleGraph.FinGraph` satisfying
`IsBalancedBipartiteFinGraph B`. -/
abbrev BalancedBipartiteFinGraph : Type :=
  {I : SimpleGraph.FinGraph // IsBalancedBipartiteFinGraph I}

/-- Row-major adjacency-matrix encoding of a balanced bipartite graph
`B : BalancedBipartiteFinGraph`. -/
@[expose]
noncomputable def encodeBalancedBipartiteFinGraph (B : BalancedBipartiteFinGraph) : List Bool :=
  SimpleGraph.encodeFinGraph B.1

lemma encodeBalancedBipartiteFinGraph_def (B : BalancedBipartiteFinGraph) :
    encodeBalancedBipartiteFinGraph B = SimpleGraph.encodeFinGraph B.1 := rfl

/-- Threshold decision language on `BalancedBipartiteFinGraph`: balanced bipartite graphs `B` on
$2n = B.1.1$ vertices satisfying $f(B.1.2) \ge n + 2$. -/
@[expose]
def balancedBipartiteSubtypeForestLanguage : Set BalancedBipartiteFinGraph :=
  {B | B.1.1 / 2 + 2 ≤ forestNum B.1.2}

lemma balancedBipartiteSubtypeForestLanguage_def :
    balancedBipartiteSubtypeForestLanguage =
      {B : BalancedBipartiteFinGraph | B.1.1 / 2 + 2 ≤ forestNum B.1.2} := rfl

@[simp, grind =]
theorem mem_balancedBipartiteSubtypeForestLanguage_iff {B : BalancedBipartiteFinGraph} :
    B ∈ balancedBipartiteSubtypeForestLanguage ↔ B.1.1 / 2 + 2 ≤ forestNum B.1.2 := Iff.rfl

/-- On `BalancedBipartiteFinGraph`, deciding $f(B) \ge n + 2$ belongs to
`InNP encodeBalancedBipartiteFinGraph` using solely the vertex-subset certificate
`S ⊆ V(B)` of size at least $n + 2$. -/
theorem inNP_balancedBipartiteSubtypeForestLanguage :
    InNP encodeBalancedBipartiteFinGraph balancedBipartiteSubtypeForestLanguage := by
  have hg : ComputableInPolyTime encodeBalancedBipartiteFinGraph SimpleGraph.encodeFinGraph
      Subtype.val :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦
      (encodeBalancedBipartiteFinGraph_def _).symm
  have hk : ComputableInPolyTime encodeBalancedBipartiteFinGraph unaryUnit
      (fun B : BalancedBipartiteFinGraph ↦ B.1.1 / 2 + 2) :=
    padd (pdiv (hg.comp computableInPolyTime_numVertices_finGraph) (pconst 2)) (pconst 2)
  have hset : balancedBipartiteSubtypeForestLanguage =
      {B : BalancedBipartiteFinGraph | ∃ S : Finset (Fin B.1.1),
        (B.1.2.induce (S : Set (Fin B.1.1))).IsAcyclic ∧ B.1.1 / 2 + 2 ≤ S.card} := by
    ext B
    rw [mem_balancedBipartiteSubtypeForestLanguage_iff, le_forestNum_iff]
    rfl
  rw [hset]
  exact inNP_exists_inducedAcyclic_card_ge hg hk

/-! ### Section 3: Edge-Code Indexing and the Balanced-Bipartite MIS Gadget -/

private lemma mul_add_lt_mul {a b e M : ℕ} (ha : a < e) (hb : b < M) : a * M + b < M * e := by
  calc a * M + b < a * M + M := Nat.add_lt_add_left hb _
    _ = (a + 1) * M := (Nat.succ_mul a M).symm
    _ ≤ e * M := Nat.mul_le_mul_right M ha
    _ = M * e := Nat.mul_comm e M

private lemma exists_range_filter_eq_append {N p₀ : ℕ} (pred : ℕ → Bool)
    (hp₀ : p₀ < N) (hpred : pred p₀ = true) :
    ∃ suffix : List ℕ,
      (List.range N).filter pred = (List.range p₀).filter pred ++ p₀ :: suffix := by
  induction N with
  | zero => exact (Nat.not_lt_zero p₀ hp₀).elim
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hlt : p₀ < N
    · obtain ⟨suffix, hsuf⟩ := ih hlt
      exact ⟨suffix ++ ([N].filter pred), by rw [hsuf, List.append_assoc, List.cons_append]⟩
    · obtain rfl : p₀ = N := by omega
      exact ⟨[], by simp [hpred]⟩

private lemma getElem_range_filter_iff (N : ℕ) (pred : ℕ → Bool)
    {idx : ℕ} (hidx : idx < ((List.range N).filter pred).length) (p₀ : ℕ) :
    ((List.range N).filter pred)[idx]'hidx = p₀ ↔
      p₀ < N ∧ pred p₀ = true ∧ ((List.range p₀).filter pred).length = idx := by
  have hfwd : ∀ {q : ℕ} (hq : q < N) (hqp : pred q = true),
      ∃ hr : ((List.range q).filter pred).length < ((List.range N).filter pred).length,
        ((List.range N).filter pred)[((List.range q).filter pred).length]'hr = q := by
    intro q hq hqp
    obtain ⟨suffix, hsuf⟩ := exists_range_filter_eq_append pred hq hqp
    let r := ((List.range q).filter pred).length
    have hr : r < ((List.range N).filter pred).length := by
      rw [hsuf, List.length_append, List.length_cons]; omega
    refine ⟨hr, ?_⟩
    have hget : (((List.range q).filter pred) ++ q :: suffix)[r]'(by
        rw [List.length_append, List.length_cons]; omega) = q := by
      rw [List.getElem_append_right (le_refl r)]; simp [r]
    simp [hsuf]
  constructor
  · rintro rfl
    set q := ((List.range N).filter pred)[idx]'hidx
    obtain ⟨hq_range, hqp⟩ := List.mem_filter.mp (List.getElem_mem hidx)
    have hqN : q < N := List.mem_range.mp hq_range
    obtain ⟨_, hget_q⟩ := hfwd hqN hqp
    have hnodup : ((List.range N).filter pred).Nodup := List.nodup_range.filter pred
    exact ⟨hqN, hqp,
      (hnodup.getElem_inj_iff (i := ((List.range q).filter pred).length) (j := idx)).mp hget_q⟩
  · rintro ⟨hp₀, hpred, hr⟩
    obtain ⟨_, hget⟩ := hfwd hp₀ hpred
    simpa [hr] using hget

/-- Strictly upper-triangular row-major edge test on `G : SimpleGraph.FinGraph`: returns `true` on
code `p` when `p / G.1 < p % G.1` and bit `p` of `SimpleGraph.encodeFinGraph G` is `true`. -/
noncomputable def upperEdgePred (G : SimpleGraph.FinGraph) (p : ℕ) : Bool :=
  decide (p / G.1 < p % G.1) && (SimpleGraph.encodeFinGraph G).getD p false

lemma upperEdgePred_def (G : SimpleGraph.FinGraph) (p : ℕ) :
    upperEdgePred G p =
      (decide (p / G.1 < p % G.1) && (SimpleGraph.encodeFinGraph G).getD p false) := by rfl

/-- Increasing list of strictly upper-triangular row-major edge codes of `G : SimpleGraph.FinGraph`
in `0 .. G.1^2 - 1`. -/
noncomputable def upperEdgeCodes (G : SimpleGraph.FinGraph) : List ℕ :=
  (List.range (G.1 * G.1)).filter (upperEdgePred G)

lemma upperEdgeCodes_def (G : SimpleGraph.FinGraph) :
    upperEdgeCodes G = (List.range (G.1 * G.1)).filter (upperEdgePred G) := by rfl

/-- Number of edges of `G : SimpleGraph.FinGraph`, computed as `(upperEdgeCodes G).length`. -/
noncomputable def upperEdgeCount (G : SimpleGraph.FinGraph) : ℕ := (upperEdgeCodes G).length

lemma upperEdgeCount_def (G : SimpleGraph.FinGraph) :
    upperEdgeCount G = (upperEdgeCodes G).length := by rfl

private def codeFst {n p : ℕ} (hp : p < n * n) : Fin n := ⟨p / n, Nat.div_lt_of_lt_mul hp⟩

private def codeSnd {n p : ℕ} (hp : p < n * n) : Fin n :=
  ⟨p % n, Nat.mod_lt p (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp)⟩

private lemma upperEdgePred_eq_true_iff_of_lt (G : SimpleGraph.FinGraph) {p : ℕ}
    (hp : p < G.1 * G.1) :
    upperEdgePred G p = true ↔
      codeFst hp < codeSnd hp ∧ G.2.Adj (codeFst hp) (codeSnd hp) := by
  rw [upperEdgePred_def, Bool.and_eq_true, decide_eq_true_eq]
  have hp_eq : (codeFst hp).1 * G.1 + (codeSnd hp).1 = p := by
    dsimp only [codeFst, codeSnd]; rw [Nat.mul_comm]; exact Nat.div_add_mod p G.1
  have hent := encodeFinGraph_getD_entry G (codeFst hp) (codeSnd hp)
  rw [hp_eq] at hent; rw [hent]
  exact and_congr Iff.rfl (by let _ := Classical.decRel G.2.Adj; exact decide_eq_true_iff)

/-- Bijection between `Fin (upperEdgeCount G)` and `G.2.edgeFinset` induced by the sorted list
`upperEdgeCodes G` of strictly upper-triangular row-major edge codes. -/
noncomputable def upperEdgeEquiv (G : SimpleGraph.FinGraph) [DecidableRel G.2.Adj] :
    Fin (upperEdgeCount G) ≃ G.2.edgeFinset := by
  let toEdge : Fin (upperEdgeCount G) → G.2.edgeFinset := fun idx ↦
    let p₀ := (upperEdgeCodes G)[idx.1]'(by rw [← upperEdgeCount_def]; exact idx.2)
    have hspec := (getElem_range_filter_iff (G.1 * G.1) (upperEdgePred G)
      (by rw [← upperEdgeCodes_def, ← upperEdgeCount_def]; exact idx.2) p₀).mp rfl
    have hadj := ((upperEdgePred_eq_true_iff_of_lt G hspec.1).mp hspec.2.1).2
    ⟨s(codeFst hspec.1, codeSnd hspec.1), G.2.mem_edgeFinset.mpr hadj⟩
  refine Equiv.ofBijective toEdge ⟨?_, ?_⟩
  · intro idx₁ idx₂ heq
    let p₁ := (upperEdgeCodes G)[idx₁.1]'(by rw [← upperEdgeCount_def]; exact idx₁.2)
    let p₂ := (upperEdgeCodes G)[idx₂.1]'(by rw [← upperEdgeCount_def]; exact idx₂.2)
    have hs₁ := (getElem_range_filter_iff (G.1 * G.1) (upperEdgePred G)
      (by rw [← upperEdgeCodes_def, ← upperEdgeCount_def]; exact idx₁.2) p₁).mp rfl
    have hs₂ := (getElem_range_filter_iff (G.1 * G.1) (upperEdgePred G)
      (by rw [← upperEdgeCodes_def, ← upperEdgeCount_def]; exact idx₂.2) p₂).mp rfl
    have hlt₁ := ((upperEdgePred_eq_true_iff_of_lt G hs₁.1).mp hs₁.2.1).1
    have hlt₂ := ((upperEdgePred_eq_true_iff_of_lt G hs₂.1).mp hs₂.2.1).1
    have hsym : s(codeFst hs₁.1, codeSnd hs₁.1) = s(codeFst hs₂.1, codeSnd hs₂.1) :=
      congrArg Subtype.val heq
    have hp_eq : p₁ = p₂ := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv1 : p₁ / G.1 = p₂ / G.1 := Fin.mk.inj h1
        have hv2 : p₁ % G.1 = p₂ % G.1 := Fin.mk.inj h2
        rw [← Nat.div_add_mod p₁ G.1, ← Nat.div_add_mod p₂ G.1, hv1, hv2]
      · rw [h1, h2] at hlt₁
        exact (lt_asymm hlt₁ hlt₂).elim
    have hnodup : (upperEdgeCodes G).Nodup := by
      rw [upperEdgeCodes_def]; exact List.nodup_range.filter _
    exact Fin.ext ((hnodup.getElem_inj_iff (i := idx₁.1) (j := idx₂.1)).mp hp_eq)
  · rintro ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hadj : G.2.Adj a b := G.2.mem_edgeFinset.mp he₀
      have mkIdx : ∀ (u w : Fin G.1), u < w → G.2.Adj u w →
          ∃ idx : Fin (upperEdgeCount G), (toEdge idx).1 = s(u, w) := by
        intro u w hlt huw
        let p₀ := u.1 * G.1 + w.1
        have hp₀_lt : p₀ < G.1 * G.1 := mul_add_lt_mul u.2 w.2
        have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp₀_lt
        have hfst : codeFst hp₀_lt = u := Fin.ext (by
          dsimp [codeFst, p₀]
          rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt w.2, add_zero])
        have hsnd : codeSnd hp₀_lt = w := Fin.ext (by
          dsimp [codeSnd, p₀]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt w.2])
        have hpred : upperEdgePred G p₀ = true :=
          (upperEdgePred_eq_true_iff_of_lt G hp₀_lt).mpr
            ⟨by rwa [hfst, hsnd], by rwa [hfst, hsnd]⟩
        let r := ((List.range p₀).filter (upperEdgePred G)).length
        obtain ⟨suffix, hsuf⟩ := exists_range_filter_eq_append (upperEdgePred G) hp₀_lt hpred
        have hr_lt : r < upperEdgeCount G := by
          rw [upperEdgeCount_def, upperEdgeCodes_def, hsuf, List.length_append, List.length_cons]
          omega
        have hget : (upperEdgeCodes G)[r]'(by rw [← upperEdgeCount_def]; exact hr_lt) = p₀ :=
          (getElem_range_filter_iff (G.1 * G.1) (upperEdgePred G)
            (by rw [← upperEdgeCodes_def, ← upperEdgeCount_def]; exact hr_lt) p₀).mpr
            ⟨hp₀_lt, hpred, rfl⟩
        refine ⟨⟨r, hr_lt⟩, ?_⟩
        dsimp only [toEdge]
        have hfst' : codeFst (hget ▸ hp₀_lt) = u := Fin.ext (by
          have := congrArg Fin.val hfst; simpa [codeFst, hget] using this)
        have hsnd' : codeSnd (hget ▸ hp₀_lt) = w := Fin.ext (by
          have := congrArg Fin.val hsnd; simpa [codeSnd, hget] using this)
        exact congrArg₂ (fun x y ↦ s(x, y)) hfst' hsnd'
      rcases lt_or_gt_of_ne (G.2.ne_of_adj hadj) with hlt | hgt
      · obtain ⟨idx, hidx⟩ := mkIdx a b hlt hadj
        exact ⟨idx, Subtype.ext hidx⟩
      · obtain ⟨idx, hidx⟩ := mkIdx b a hgt hadj.symm
        exact ⟨idx, Subtype.ext (hidx.trans Sym2.eq_swap)⟩

/-- `upperEdgeCount G` equals `G.2.edgeFinset.card`. -/
theorem upperEdgeCount_eq_card_edgeFinset (G : SimpleGraph.FinGraph) :
    upperEdgeCount G = (let _ := Classical.decRel G.2.Adj; G.2.edgeFinset.card) := by
  let _ := Classical.decRel G.2.Adj
  have h := Fintype.card_congr (upperEdgeEquiv G)
  rwa [Fintype.card_fin, Fintype.card_coe] at h

/-- Algorithmic Boolean test checking whether vertex index `x` is an endpoint of the `idx`-th
strictly upper-triangular edge of `G : SimpleGraph.FinGraph`. -/
noncomputable def isEndpointOfEdgeIdx (G : SimpleGraph.FinGraph) (idx x : ℕ) : Bool :=
  (List.range (G.1 * G.1)).any fun p₀ ↦
    upperEdgePred G p₀ && decide (((List.range p₀).filter (upperEdgePred G)).length = idx) &&
      (decide (x = p₀ / G.1) || decide (x = p₀ % G.1))

lemma isEndpointOfEdgeIdx_def (G : SimpleGraph.FinGraph) (idx x : ℕ) :
    isEndpointOfEdgeIdx G idx x =
      (List.range (G.1 * G.1)).any fun p₀ ↦
        upperEdgePred G p₀ && decide (((List.range p₀).filter (upperEdgePred G)).length = idx) &&
          (decide (x = p₀ / G.1) || decide (x = p₀ % G.1)) := by rfl

/-- `isEndpointOfEdgeIdx G idx.1 u.1 = true` if and only if `u` is an endpoint of the `idx`-th
edge `upperEdgeEquiv G idx`. -/
lemma isEndpointOfEdgeIdx_eq_true_iff (G : SimpleGraph.FinGraph) [DecidableRel G.2.Adj]
    (idx : Fin (upperEdgeCount G)) (u : Fin G.1) :
    isEndpointOfEdgeIdx G idx.1 u.1 = true ↔ u ∈ ((upperEdgeEquiv G idx).1 : Sym2 (Fin G.1)) := by
  rw [isEndpointOfEdgeIdx_def, List.any_eq_true]
  let p₀ := (upperEdgeCodes G)[idx.1]'(by rw [← upperEdgeCount_def]; exact idx.2)
  have hspec := (getElem_range_filter_iff (G.1 * G.1) (upperEdgePred G)
    (by rw [← upperEdgeCodes_def, ← upperEdgeCount_def]; exact idx.2) p₀).mp rfl
  have hp₀_iff : ∀ q : ℕ,
      (q ∈ List.range (G.1 * G.1) ∧
        ((upperEdgePred G q && decide (((List.range q).filter (upperEdgePred G)).length = idx.1) &&
          (decide (u.1 = q / G.1) || decide (u.1 = q % G.1))) = true)) ↔
        q = p₀ ∧ (u.1 = q / G.1 ∨ u.1 = q % G.1) := fun q ↦ by
    simp only [List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    have hchar := getElem_range_filter_iff (G.1 * G.1) (upperEdgePred G)
      (by rw [← upperEdgeCodes_def, ← upperEdgeCount_def]; exact idx.2) q
    change p₀ = q ↔ _ at hchar
    exact ⟨fun ⟨hqN, ⟨hpred, hrank⟩, hend⟩ ↦ ⟨(hchar.mpr ⟨hqN, hpred, hrank⟩).symm, hend⟩,
      fun ⟨rfl, hend⟩ ↦ ⟨hspec.1, ⟨hspec.2.1, hspec.2.2⟩, hend⟩⟩
  simp only [hp₀_iff, exists_eq_left]
  have heq : (upperEdgeEquiv G idx).1 = s(codeFst hspec.1, codeSnd hspec.1) := rfl
  rw [heq]; simp only [Sym2.mem_iff, Fin.ext_iff, codeFst, codeSnd]

/-- `upperEdgePred` is computable in deterministic polynomial time. -/
lemma computableInPolyTime_upperEdgePred :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBool
      (fun q ↦ upperEdgePred q.1 q.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hp : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  have hbits := hG.comp computableInPolyTime_encodeFinGraph_bits
  exact (plt (pdiv hp hv) (pmod hp hv)).and (pgetD hbits hp)

/-- `upperEdgeCount` is computable in deterministic polynomial time. -/
lemma computableInPolyTime_upperEdgeCount :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit upperEdgeCount :=
  (pmul computableInPolyTime_numVertices_finGraph
    computableInPolyTime_numVertices_finGraph).count_lt computableInPolyTime_upperEdgePred

/-- `isEndpointOfEdgeIdx` is computable in deterministic polynomial time. -/
lemma computableInPolyTime_isEndpointOfEdgeIdx :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q ↦ isEndpointOfEdgeIdx q.1 q.2.1 q.2.2) := by
  let encA := encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)
  let encAP := encodeProdList encA unaryUnit
  have hvA : ComputableInPolyTime encA unaryUnit (fun q ↦ q.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hG_AP : ComputableInPolyTime encAP SimpleGraph.encodeFinGraph (fun s ↦ s.1.1) :=
    pfst.comp pfst
  have hv_AP : ComputableInPolyTime encAP unaryUnit (fun s ↦ s.1.1.1) := pfst.comp hvA
  have hidx_AP : ComputableInPolyTime encAP unaryUnit (fun s ↦ s.1.2.1) :=
    (pfst.comp psnd).comp pfst
  have hx_AP : ComputableInPolyTime encAP unaryUnit (fun s ↦ s.1.2.2) :=
    (pfst.comp psnd).comp psnd
  have hp0_AP : ComputableInPolyTime encAP unaryUnit Prod.snd := psnd
  have hpred_p0 := (hG_AP.prodMk hp0_AP).comp computableInPolyTime_upperEdgePred
  have hpred_r := ((pfst.comp hG_AP).prodMk (psnd (ea := encAP))).comp
    computableInPolyTime_upperEdgePred
  have hend_p0 := (peq hx_AP (pdiv hp0_AP hv_AP)).or (peq hx_AP (pmod hp0_AP hv_AP))
  exact (pmul hvA hvA).exists_lt
    ((hpred_p0.and (peq (hp0_AP.count_lt hpred_r) hidx_AP)).and hend_p0)

/-- Crossing adjacency condition between left-part offset `x < n` and right-part offset `y < n` in
`normalizedMisToBalancedBipartite I`. -/
@[expose]
def bipCrossAdj (I : IndependentSetInstance) (x y : ℕ) : Prop :=
  I.1.1 ≤ x ∨ (I.1.1 * I.1.1) * upperEdgeCount I.1 ≤ y ∨
    isEndpointOfEdgeIdx I.1 (y / (I.1.1 * I.1.1)) x = true

lemma bipCrossAdj_def (I : IndependentSetInstance) (x y : ℕ) :
    bipCrossAdj I x y =
      (I.1.1 ≤ x ∨ (I.1.1 * I.1.1) * upperEdgeCount I.1 ≤ y ∨
        isEndpointOfEdgeIdx I.1 (y / (I.1.1 * I.1.1)) x = true) := rfl

/-- Balanced-bipartite gadget mapping an Independent Set instance `I = (⟨v, G⟩, K)` with
$M = v^2$, $e = |E(G)|$, and $n = M e + K - 1$ to a balanced bipartite graph on `Fin (2 * n)` with
left part $V_1 = V \cup D_1$ (`0 .. n - 1`) and right part $V_2 = E^* \cup D_2$ (`n .. 2n - 1`). -/
@[expose]
noncomputable def normalizedMisToBalancedBipartite (I : IndependentSetInstance) :
    SimpleGraph.FinGraph :=
  let v := I.1.1; let M := v * v; let e := upperEdgeCount I.1; let n := M * e + I.2 - 1
  ⟨2 * n,
    { Adj := fun z₁ z₂ ↦
        (z₁.1 < n ∧ n ≤ z₂.1 ∧
          (v ≤ z₁.1 ∨ M * e ≤ z₂.1 - n ∨ isEndpointOfEdgeIdx I.1 ((z₂.1 - n) / M) z₁.1 = true)) ∨
        (z₂.1 < n ∧ n ≤ z₁.1 ∧
          (v ≤ z₂.1 ∨ M * e ≤ z₁.1 - n ∨ isEndpointOfEdgeIdx I.1 ((z₁.1 - n) / M) z₂.1 = true))
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun z h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩ }⟩

lemma normalizedMisToBalancedBipartite_def (I : IndependentSetInstance) :
    normalizedMisToBalancedBipartite I =
      (let v := I.1.1; let M := v * v; let e := upperEdgeCount I.1; let n := M * e + I.2 - 1
       ⟨2 * n,
         { Adj := fun z₁ z₂ ↦
             (z₁.1 < n ∧ n ≤ z₂.1 ∧
               (v ≤ z₁.1 ∨ M * e ≤ z₂.1 - n ∨
                 isEndpointOfEdgeIdx I.1 ((z₂.1 - n) / M) z₁.1 = true)) ∨
             (z₂.1 < n ∧ n ≤ z₁.1 ∧
               (v ≤ z₂.1 ∨ M * e ≤ z₁.1 - n ∨
                 isEndpointOfEdgeIdx I.1 ((z₁.1 - n) / M) z₂.1 = true))
           symm := ⟨fun _ _ h ↦ h.symm⟩
           loopless := ⟨fun z h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩ }⟩) := rfl

@[simp, grind =]
lemma normalizedMisToBalancedBipartite_numVertices (I : IndependentSetInstance) :
    (normalizedMisToBalancedBipartite I).1 =
      2 * ((I.1.1 * I.1.1) * upperEdgeCount I.1 + I.2 - 1) := rfl

/-- Edge-copy multiplicity $M = v^2$ of `normalizedMisToBalancedBipartite I`. -/
@[expose]
def misMult (I : IndependentSetInstance) : ℕ := I.1.1 * I.1.1

lemma misMult_def (I : IndependentSetInstance) : misMult I = I.1.1 * I.1.1 := rfl

/-- Half vertex count $n = M e + K - 1$ of `normalizedMisToBalancedBipartite I`. -/
@[expose]
noncomputable def misHalf (I : IndependentSetInstance) : ℕ :=
  misMult I * upperEdgeCount I.1 + I.2 - 1

lemma misHalf_def (I : IndependentSetInstance) :
    misHalf I = misMult I * upperEdgeCount I.1 + I.2 - 1 := rfl

/-- The vertex count of `normalizedMisToBalancedBipartite I` equals `2 * misHalf I`. -/
lemma numVertices_bip (I : IndependentSetInstance) :
    (normalizedMisToBalancedBipartite I).1 = 2 * misHalf I := rfl

/-- Characterization of adjacency in `normalizedMisToBalancedBipartite I` via `misHalf` and
`bipCrossAdj`. -/
lemma normalizedMisToBalancedBipartite_adj_iff (I : IndependentSetInstance)
    (z₁ z₂ : Fin (normalizedMisToBalancedBipartite I).1) :
    (normalizedMisToBalancedBipartite I).2.Adj z₁ z₂ ↔
      (z₁.1 < misHalf I ∧ misHalf I ≤ z₂.1 ∧ bipCrossAdj I z₁.1 (z₂.1 - misHalf I)) ∨
      (z₂.1 < misHalf I ∧ misHalf I ≤ z₁.1 ∧ bipCrossAdj I z₂.1 (z₁.1 - misHalf I)) := Iff.rfl

/-- `normalizedMisToBalancedBipartite I` is balanced bipartite for every
`I : IndependentSetInstance`. -/
theorem isBalancedBipartiteFinGraph_normalizedMisToBalancedBipartite (I : IndependentSetInstance) :
    IsBalancedBipartiteFinGraph (normalizedMisToBalancedBipartite I) := by
  let B := normalizedMisToBalancedBipartite I
  have hN : B.1 = 2 * misHalf I := rfl
  let X : Set (Fin B.1) := {z | z.1 < misHalf I}
  let Y : Set (Fin B.1) := {z | misHalf I ≤ z.1}
  have hdisj : Disjoint X Y := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    simp only [X, Y, Set.mem_ofPred_eq] at h1 h2; omega
  have hB : B.2.IsBipartiteWith X Y := ⟨hdisj, fun z₁ z₂ hadj ↦ by
    rcases (normalizedMisToBalancedBipartite_adj_iff I z₁ z₂).mp hadj with
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩⟩
  have hcov : X ∪ Y = Set.univ := Set.ext fun z ↦ by
    simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_or_ge z.1 (misHalf I)
  have hXcard : X.ncard = misHalf I := by
    let fX : Fin (misHalf I) → Fin B.1 := fun i ↦ ⟨i.1, by rw [hN]; omega⟩
    have hfX : Function.Injective fX := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    have hXr : X = Set.range fX := Set.ext fun z ↦
      ⟨fun hz ↦ ⟨⟨z.1, hz⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
    rw [hXr, Set.ncard_range_of_injective hfX, Nat.card_fin]
  have hunion := Set.ncard_union_eq hdisj X.toFinite Y.toFinite
  rw [hcov, Set.ncard_univ, Nat.card_fin, hXcard] at hunion
  exact ⟨X, Y, hB, hcov, by omega⟩

end Papers.arxiv_2606_26761
