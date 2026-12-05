module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, "Approximate Envy-Freeness and Pareto Optimality Beyond Additivity",
   arXiv:2607.18220, https://arxiv.org/abs/2607.18220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18220.BalancedVertexCover
public import Papers.arxiv_2607_18220.Nonexistence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# NP-Hardness of Determining Existence of EF1 + PO Allocations

Formalization of Section 5 (`sec:hardness-goods`, Theorem 3: `thm:hardness`, Claim 5.2:
`clm:forward`, and Claim 5.3: `clm:reverse`) of `arXiv:2607.18220` (*Approximate Envy-Freeness and
Pareto Optimality Beyond Additivity*).

Every constructed instance has `3` agents with explicitly encoded weighted coverage valuations
(hence normalized monotone submodular valuations), and the reduction maps graphs to `3`-agent
coverage instances in polynomial time.

## Formalization Note on Claim 5.3 (`clm:reverse`)

In Section 5 (`main.tex:335-341`), Claim 5.3 states without a parity assumption on `n = |V|` that
if `I(G)` admits an `EF1 + PO` allocation then `G` has a vertex cover of size at most `n / 2`.
Because agent `3` has additive binary valuation `|X ∩ P|`, removing one item from `X₁ ∩ P` leaves
`|X₁ ∩ P| - 1`, so agent `3` does not `EF1`-envy agent `1` iff `2 * |X₁ ∩ P| ≤ n + 1`, i.e.,
`|X₁ ∩ P| ≤ ⌈n / 2⌉`. For odd `n` this allows `|S| = (n + 1) / 2 > n / 2`; indeed on `K₃`
(`n = 3`, `|E| = 3`) the instance `I(K₃)` admits an `EF1 + PO` allocation while `K₃` has no vertex
cover of size at most `3 / 2` (`claim_reverse_counterexample_K3`). We prove the exact
characterization `reduceGraphToEF1PO_mem_iff` (`2 * |S| ≤ n + 1`) for all graphs, recover Claim 5.3
verbatim for even `n` (`claim_reverse_of_even`), and obtain Theorem 3 (`existEF1PO3_npHard`)
unconditionally via `EvenBalancedVertexCover`.

## Main definitions

* `Papers.arxiv_2607_18220.WeightedCoverageSpec`,
  `Papers.arxiv_2607_18220.ThreeAgentCoverageInstance`: succinct finite representation of
  `3`-agent weighted coverage (hence normalized monotone submodular) fair division instances and
  their canonical binary encodings `encWeightedCoverageSpec`, `encThreeAgentCoverageInstance`.
* `Papers.arxiv_2607_18220.ExistEF1PO3`: the decision language `Exist-EF1+PO` for `3` agents
  with weighted coverage valuations.
* `Papers.arxiv_2607_18220.reduceGraphToEF1PO`: the polynomial-time reduction `G ↦ I(G)` of
  Section 5 (`main.tex:320-326`).

## Main results

* `Papers.arxiv_2607_18220.ThreeAgentCoverageInstance.isSubmodularProfile`: every encoded
  instance induces normalized monotone submodular valuations for all three agents.
* `Papers.arxiv_2607_18220.reduceGraphToEF1PO_val_zero`,
  `Papers.arxiv_2607_18220.reduceGraphToEF1PO_val_one`,
  `Papers.arxiv_2607_18220.reduceGraphToEF1PO_val_two`: exact evaluation of `w₁, w₂, w₃`.
* `Papers.arxiv_2607_18220.claim_forward` (Claim 5.2, `clm:forward`): every graph in
  `BalancedVertexCover` maps into `ExistEF1PO3`.
* `Papers.arxiv_2607_18220.claim_reverse_counterexample_K3`: compiling counterexample to
  unrestricted odd-`n` Claim 5.3 on `K₃`.
* `Papers.arxiv_2607_18220.reduceGraphToEF1PO_mem_iff` and
  `Papers.arxiv_2607_18220.claim_reverse_of_even`: exact `2 * |S| ≤ n + 1` characterization and
  repaired even-`n` Claim 5.3.
* `Papers.arxiv_2607_18220.existEF1PO3_npHard` (Theorem 3, `thm:hardness`): `ExistEF1PO3` is
  `NP`-hard under `Cslib.Complexity.NPHard`.
-/

public section

namespace Papers.arxiv_2607_18220

open Cslib.Algorithms.Lean.Submodular
open Cslib.Complexity
open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Explicit finite representation of 3-agent weighted coverage instances -/

/-- Succinct finite specification of a weighted coverage valuation over `ℕ`: universe element `e`
has nonnegative integer weight `weights.getD e 0`, and item `g` covers the elements listed in
`covers.getD g []`. -/
@[ext]
structure WeightedCoverageSpec where
  /-- Nonnegative integer weights of coverage atoms `0, ..., weights.length - 1`. -/
  weights : List ℕ
  /-- Coverage sets `covers[g]` for each good `g`. -/
  covers : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `WeightedCoverageSpec` as framed `(weights, covers)`. -/
@[expose] def encWeightedCoverageSpec : WeightedCoverageSpec ↪ List Bool :=
  (⟨fun s ↦ (s.weights, s.covers), fun a b h ↦ by
    cases a; cases b; cases h; rfl⟩ :
    WeightedCoverageSpec ↪ List ℕ × List (List ℕ)).trans
    (encPair (encList encNat) (encList (encList encNat)))

/-- The weighted coverage set function `2^{[m]} → ℕ` induced by `spec`. -/
@[expose] def WeightedCoverageSpec.valuation (spec : WeightedCoverageSpec) (m : ℕ)
    (S : Finset (Fin m)) : ℕ :=
  weightedCoverage (fun g : Fin m ↦ (spec.covers.getD g.val []).toFinset)
    (fun e ↦ spec.weights.getD e 0) S

/-- Every `WeightedCoverageSpec` induces a normalized (`v ∅ = 0`) valuation. -/
theorem WeightedCoverageSpec.valuation_empty (spec : WeightedCoverageSpec) (m : ℕ) :
    spec.valuation m ∅ = 0 :=
  weightedCoverage_empty _ _

/-- Every `WeightedCoverageSpec` induces a monotone valuation. -/
theorem WeightedCoverageSpec.monotone_valuation (spec : WeightedCoverageSpec) (m : ℕ) :
    Monotone (spec.valuation m) :=
  monotone_weightedCoverage _ fun _ ↦ Nat.zero_le _

/-- Every `WeightedCoverageSpec` induces a submodular valuation. -/
theorem WeightedCoverageSpec.isSubmodular_valuation (spec : WeightedCoverageSpec) (m : ℕ) :
    IsSubmodular (spec.valuation m) :=
  isSubmodular_weightedCoverage _ fun _ ↦ Nat.zero_le _

/-- A three-agent fair division instance over `numGoods` indivisible goods in which each agent has
an explicitly encoded weighted coverage (hence normalized monotone submodular) valuation. -/
@[ext]
structure ThreeAgentCoverageInstance where
  /-- Number of indivisible goods `m`. -/
  numGoods : ℕ
  /-- Weighted coverage specification of agent `1` (index `0`). -/
  agent0 : WeightedCoverageSpec
  /-- Weighted coverage specification of agent `2` (index `1`). -/
  agent1 : WeightedCoverageSpec
  /-- Weighted coverage specification of agent `3` (index `2`). -/
  agent2 : WeightedCoverageSpec
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `ThreeAgentCoverageInstance`. -/
@[expose] def encThreeAgentCoverageInstance : ThreeAgentCoverageInstance ↪ List Bool :=
  (⟨fun I ↦ (I.numGoods, (I.agent0, (I.agent1, I.agent2))), fun a b h ↦ by
    cases a; cases b; cases h; rfl⟩ :
    ThreeAgentCoverageInstance ↪
      ℕ × WeightedCoverageSpec × WeightedCoverageSpec × WeightedCoverageSpec).trans
    (encPair encNat (encPair encWeightedCoverageSpec
      (encPair encWeightedCoverageSpec encWeightedCoverageSpec)))

/-- The `MonotoneValuation 3 I.numGoods ℕ` profile induced by `I : ThreeAgentCoverageInstance`. -/
@[expose] def ThreeAgentCoverageInstance.toMonotoneValuation
    (I : ThreeAgentCoverageInstance) : MonotoneValuation 3 I.numGoods ℕ where
  val
    | 0 => I.agent0.valuation I.numGoods
    | 1 => I.agent1.valuation I.numGoods
    | 2 => I.agent2.valuation I.numGoods
  mono i _ _ hST := by
    fin_cases i
    · exact I.agent0.monotone_valuation I.numGoods hST
    · exact I.agent1.monotone_valuation I.numGoods hST
    · exact I.agent2.monotone_valuation I.numGoods hST

/-- Every `ThreeAgentCoverageInstance` has normalized monotone submodular valuations for all three
agents. -/
theorem ThreeAgentCoverageInstance.isSubmodularProfile (I : ThreeAgentCoverageInstance) :
    IsSubmodularProfile I.toMonotoneValuation := fun i ↦ by
  fin_cases i
  · exact ⟨I.agent0.valuation_empty I.numGoods, I.agent0.isSubmodular_valuation I.numGoods⟩
  · exact ⟨I.agent1.valuation_empty I.numGoods, I.agent1.isSubmodular_valuation I.numGoods⟩
  · exact ⟨I.agent2.valuation_empty I.numGoods, I.agent2.isSubmodular_valuation I.numGoods⟩

/-- The decision problem `Exist-EF1+PO` for three agents with weighted coverage (normalized
monotone submodular) valuations: does `I` admit a complete `EF1 + PO` allocation? -/
@[expose] def ExistEF1PO3 : Set ThreeAgentCoverageInstance :=
  {I | ∃ A : BundleAllocation 3 I.numGoods,
    I.toMonotoneValuation.IsEF1 A ∧ I.toMonotoneValuation.IsParetoOptimal A}

/-! ### The Section 5 reduction `G ↦ I(G)` (`main.tex:320-326`) -/

/-- Table 1 coverage lists for agent `1` (index `0`), matching `tableCover 0`. -/
@[expose] def tableCoverList0 : List (List ℕ) :=
  [[0, 4], [1, 5], [2, 6], [4, 5, 6], [3, 4, 5, 6], [2, 3]]

/-- Table 1 coverage lists for agent `2` (index `1`), matching `tableCover 1`. -/
@[expose] def tableCoverList1 : List (List ℕ) :=
  [[0, 4], [1, 5], [2, 6], [4, 5, 6], [2, 3], [3, 4, 5, 6]]

/-- Six empty coverage lists for agent `3` on the six gadget items `M`. -/
@[expose] def emptyCoverList6 : List (List ℕ) :=
  [[], [], [], [], [], []]

/-- The Section 5 reduction mapping a graph `G` (with `n = G.distinctVertices.length` vertices and
`mE = (simpleEdgePairs G).length` undirected simple edges) to a `3`-agent weighted coverage
instance with `6 + n` goods (`main.tex:320-326`). -/
@[expose] def reduceGraphToEF1PO (G : Graph) : ThreeAgentCoverageInstance :=
  let n := G.distinctVertices.length
  let E := simpleEdgePairs G
  let mE := E.length
  { numGoods := 6 + n
    agent0 :=
      { weights := List.replicate 7 mE ++ List.replicate mE 1
        covers := tableCoverList0 ++
          (List.range n).map fun i ↦
            ((E.zipIdx).filter fun p ↦
              decide (p.1.1 = i) || decide (p.1.2 = i)).map fun p ↦ 7 + p.2 }
    agent1 :=
      { weights := List.replicate 7 mE
        covers := tableCoverList1 ++ List.replicate n [] }
    agent2 :=
      { weights := List.replicate n 1
        covers := emptyCoverList6 ++ (List.range n).map fun i ↦ [i] } }

/-! ### Restricting and embedding `M`-items and `P`-items -/

/-- The `M`-part `X ∩ M` of a bundle `X : Finset (Fin (6 + n))`. -/
@[expose] def restrictM {n : ℕ} (X : Finset (Fin (6 + n))) : Finset (Fin 6) :=
  Finset.univ.filter fun g : Fin 6 ↦ ⟨g.val, by omega⟩ ∈ X

/-- The `P`-part `X ∩ P` of a bundle `X : Finset (Fin (6 + n))`. -/
@[expose] def restrictP {n : ℕ} (X : Finset (Fin (6 + n))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ⟨6 + i.val, by omega⟩ ∈ X

/-- Embedding a gadget bundle `S ⊆ M` into `Fin (6 + n)`. -/
@[expose] def embedM {n : ℕ} (S : Finset (Fin 6)) : Finset (Fin (6 + n)) :=
  S.image fun g ↦ ⟨g.val, by omega⟩

/-- Embedding a vertex-item bundle `Q ⊆ P` into `Fin (6 + n)`. -/
@[expose] def embedP {n : ℕ} (Q : Finset (Fin n)) : Finset (Fin (6 + n)) :=
  Q.image fun i ↦ ⟨6 + i.val, by omega⟩

/-- Number of simple edges of `G` covered by the vertex-index set `Q : Finset (Fin n)`
(`v_cov(Q)` in `main.tex:320`). -/
@[expose] def edgeCoverage (G : Graph) (Q : Finset (Fin G.distinctVertices.length)) : ℕ :=
  ((Finset.range (simpleEdgePairs G).length).filter fun eIdx ↦
    let e := (simpleEdgePairs G).getD eIdx (0, 0)
    (∃ h : e.1 < G.distinctVertices.length, ⟨e.1, h⟩ ∈ Q) ∨
    (∃ h : e.2 < G.distinctVertices.length, ⟨e.2, h⟩ ∈ Q)).card

/-- `edgeCoverage G Q` never exceeds the number of edges `(simpleEdgePairs G).length`. -/
theorem edgeCoverage_le (G : Graph) (Q : Finset (Fin G.distinctVertices.length)) :
    edgeCoverage G Q ≤ (simpleEdgePairs G).length := by
  unfold edgeCoverage
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private lemma mem_restrictM {n : ℕ} {X : Finset (Fin (6 + n))} {g : Fin 6} :
    g ∈ restrictM X ↔ (⟨g.val, by omega⟩ : Fin (6 + n)) ∈ X := by
  simp [restrictM]

private lemma mem_restrictP {n : ℕ} {X : Finset (Fin (6 + n))} {i : Fin n} :
    i ∈ restrictP X ↔ (⟨6 + i.val, by omega⟩ : Fin (6 + n)) ∈ X := by
  simp [restrictP]

private lemma restrictM_disjoint {n : ℕ} {X Y : Finset (Fin (6 + n))} (h : Disjoint X Y) :
    Disjoint (restrictM X) (restrictM Y) :=
  Finset.disjoint_left.2 fun _ hgX hgY ↦
    Finset.disjoint_left.1 h (mem_restrictM.1 hgX) (mem_restrictM.1 hgY)

private lemma restrictP_disjoint {n : ℕ} {X Y : Finset (Fin (6 + n))} (h : Disjoint X Y) :
    Disjoint (restrictP X) (restrictP Y) :=
  Finset.disjoint_left.2 fun _ hiX hiY ↦
    Finset.disjoint_left.1 h (mem_restrictP.1 hiX) (mem_restrictP.1 hiY)

private lemma restrictM_union {n : ℕ} (X Y : Finset (Fin (6 + n))) :
    restrictM (X ∪ Y) = restrictM X ∪ restrictM Y := by
  ext g; simp [mem_restrictM]

private lemma restrictP_union {n : ℕ} (X Y : Finset (Fin (6 + n))) :
    restrictP (X ∪ Y) = restrictP X ∪ restrictP Y := by
  ext i; simp [mem_restrictP]

private lemma restrictM_embedM {n : ℕ} (S : Finset (Fin 6)) :
    restrictM (n := n) (embedM S) = S := by
  ext g
  simp only [mem_restrictM, embedM, Finset.mem_image, Fin.ext_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ (Fin.ext h : a = g) ▸ ha, fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma restrictP_embedM {n : ℕ} (S : Finset (Fin 6)) :
    restrictP (n := n) (embedM S) = ∅ := by
  ext i
  simp only [mem_restrictP, embedM, Finset.mem_image, Fin.ext_iff,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro g _ hEq
  omega

private lemma restrictM_embedP {n : ℕ} (Q : Finset (Fin n)) :
    restrictM (embedP Q) = ∅ := by
  ext g
  simp only [mem_restrictM, embedP, Finset.mem_image, Fin.ext_iff,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i _ hEq
  omega

private lemma restrictP_embedP {n : ℕ} (Q : Finset (Fin n)) :
    restrictP (embedP Q) = Q := by
  ext i
  simp only [mem_restrictP, embedP, Finset.mem_image, Fin.ext_iff]
  exact ⟨fun ⟨a, ha, h⟩ ↦ (Fin.ext (by omega) : a = i) ▸ ha, fun hi ↦ ⟨i, hi, rfl⟩⟩

private lemma disjoint_embedM_embedP {n : ℕ} (S : Finset (Fin 6)) (Q : Finset (Fin n)) :
    Disjoint (embedM S) (embedP Q) := by
  refine Finset.disjoint_left.2 fun _ hxM hxP ↦ ?_
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hxM
  obtain ⟨i, _, hEq⟩ := Finset.mem_image.1 hxP
  have := congrArg Fin.val hEq
  dsimp at this
  omega

private lemma disjoint_embedM {n : ℕ} {S₁ S₂ : Finset (Fin 6)} (h : Disjoint S₁ S₂) :
    Disjoint (embedM (n := n) S₁) (embedM S₂) := by
  refine Finset.disjoint_left.2 fun _ h1 h2 ↦ ?_
  obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨g2, hg2, hEq⟩ := Finset.mem_image.1 h2
  have hfg : g1 = g2 := Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
  subst hfg
  exact Finset.disjoint_left.1 h hg1 hg2

private lemma disjoint_embedP {n : ℕ} {Q₁ Q₂ : Finset (Fin n)} (h : Disjoint Q₁ Q₂) :
    Disjoint (embedP Q₁) (embedP Q₂) := by
  refine Finset.disjoint_left.2 fun _ h1 h2 ↦ ?_
  obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨i2, hi2, hEq⟩ := Finset.mem_image.1 h2
  have hfi : i1 = i2 := Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
  subst hfi
  exact Finset.disjoint_left.1 h hi1 hi2

private lemma tableCoverList0_getD (g : Fin 6) :
    (tableCoverList0.getD g.val []).toFinset = (tableCover 0 g).image Fin.val := by
  fin_cases g <;> decide

private lemma tableCoverList1_getD (g : Fin 6) :
    (tableCoverList1.getD g.val []).toFinset = (tableCover 1 g).image Fin.val := by
  fin_cases g <;> decide

/-- View `(reduceGraphToEF1PO G).toMonotoneValuation` with explicit item count
`6 + G.distinctVertices.length`. -/
private def reduceVal (G : Graph) : MonotoneValuation 3 (6 + G.distinctVertices.length) ℕ :=
  (reduceGraphToEF1PO G).toMonotoneValuation

private lemma reduceGraphToEF1PO_mem_iff_reduceVal (G : Graph) :
    reduceGraphToEF1PO G ∈ ExistEF1PO3 ↔
      ∃ A : BundleAllocation 3 (6 + G.distinctVertices.length),
        (reduceVal G).IsEF1 A ∧ (reduceVal G).IsParetoOptimal A :=
  Iff.rfl

private lemma reduceVal_zero (G : Graph)
    (X : Finset (Fin (6 + G.distinctVertices.length))) :
    (reduceVal G).val 0 X =
      (simpleEdgePairs G).length * tableValuation.val 0 (restrictM X) +
        edgeCoverage G (restrictP X) := by
  change ∑ e ∈ X.biUnion (fun g : Fin (6 + G.distinctVertices.length) ↦
      ((reduceGraphToEF1PO G).agent0.covers.getD g.val []).toFinset),
      (reduceGraphToEF1PO G).agent0.weights.getD e 0 =
    (simpleEdgePairs G).length * tableValuation.val 0 (restrictM X) +
      edgeCoverage G (restrictP X)
  let U_M : Finset ℕ := ((restrictM X).biUnion (tableCover 0)).image Fin.val
  let U_E : Finset ℕ := ((Finset.range (simpleEdgePairs G).length).filter fun eIdx ↦
    let e := (simpleEdgePairs G).getD eIdx (0, 0)
    (∃ h : e.1 < G.distinctVertices.length, ⟨e.1, h⟩ ∈ restrictP X) ∨
    (∃ h : e.2 < G.distinctVertices.length, ⟨e.2, h⟩ ∈ restrictP X)).image (7 + ·)
  have hbiUnion : X.biUnion (fun g : Fin (6 + G.distinctVertices.length) ↦
      ((reduceGraphToEF1PO G).agent0.covers.getD g.val []).toFinset) = U_M ∪ U_E := by
    ext e
    rw [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨g, hgX, he⟩
      rw [List.mem_toFinset] at he
      by_cases hg6 : g.val < 6
      · left
        have hget : (reduceGraphToEF1PO G).agent0.covers.getD g.val [] =
            tableCoverList0.getD g.val [] := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [tableCoverList0]; omega),
            List.getElem_append_left (by simp [tableCoverList0]; omega),
            List.getD_eq_getElem _ _ (by simp [tableCoverList0]; omega)]
        rw [hget] at he
        have he' : e ∈ (tableCoverList0.getD g.val []).toFinset := List.mem_toFinset.2 he
        have hgf : g.val = (⟨g.val, hg6⟩ : Fin 6).val := rfl
        rw [hgf, tableCoverList0_getD] at he'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he'
        exact Finset.mem_image.2 ⟨u, Finset.mem_biUnion.2 ⟨⟨g.val, hg6⟩, mem_restrictM.2 hgX, hu⟩,
          rfl⟩
      · right
        have hi : g.val - 6 < G.distinctVertices.length := by omega
        have hget : (reduceGraphToEF1PO G).agent0.covers.getD g.val [] =
            (((simpleEdgePairs G).zipIdx).filter fun p ↦
              decide (p.1.1 = g.val - 6) || decide (p.1.2 = g.val - 6)).map fun p ↦ 7 + p.2 := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [tableCoverList0]; omega),
            List.getElem_append_right (by simp [tableCoverList0]; omega)]
          simp only [tableCoverList0, List.length_cons, List.length_nil, List.getElem_map,
            List.getElem_range]
        rw [hget, List.mem_map] at he
        obtain ⟨⟨edge, idx⟩, hmem_filt, rfl⟩ := he
        rw [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hmem_filt
        obtain ⟨hzip, hinc⟩ := hmem_filt
        dsimp only at hinc
        obtain ⟨hidx_lt, hgetE⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hzip)
        refine Finset.mem_image.2 ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_range.2 hidx_lt, ?_⟩, rfl⟩
        have hEget : (simpleEdgePairs G).getD idx (0, 0) = edge := by
          rw [List.getD_eq_getElem _ _ hidx_lt, hgetE]
        dsimp only
        rw [hEget]
        rcases hinc with h1 | h2
        · left
          refine ⟨by omega, mem_restrictP.2 ?_⟩
          have hEq : (⟨6 + edge.1, by omega⟩ : Fin (6 + G.distinctVertices.length)) = g :=
            Fin.ext (by dsimp; omega)
          rwa [hEq]
        · right
          refine ⟨by omega, mem_restrictP.2 ?_⟩
          have hEq : (⟨6 + edge.2, by omega⟩ : Fin (6 + G.distinctVertices.length)) = g :=
            Fin.ext (by dsimp; omega)
          rwa [hEq]
    · rintro (heM | heE)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 heM
        obtain ⟨g, hgM, hug⟩ := Finset.mem_biUnion.1 hu
        refine ⟨⟨g.val, by omega⟩, mem_restrictM.1 hgM, ?_⟩
        rw [List.mem_toFinset]
        have hget : (reduceGraphToEF1PO G).agent0.covers.getD g.val [] =
            tableCoverList0.getD g.val [] := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [tableCoverList0]; omega),
            List.getElem_append_left (by simp [tableCoverList0]),
            List.getD_eq_getElem _ _ (by simp [tableCoverList0])]
        rw [hget, ← List.mem_toFinset, tableCoverList0_getD]
        exact Finset.mem_image_of_mem Fin.val hug
      · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 heE
        rw [Finset.mem_filter, Finset.mem_range] at hidx
        obtain ⟨hidx_lt, hinc⟩ := hidx
        have hEget : (simpleEdgePairs G).getD idx (0, 0) = (simpleEdgePairs G)[idx] :=
          List.getD_eq_getElem _ _ hidx_lt
        dsimp only at hinc
        rw [hEget] at hinc
        have hzip : ((simpleEdgePairs G)[idx], idx) ∈ (simpleEdgePairs G).zipIdx :=
          List.mem_zipIdx_iff_getElem?.2 (by simp [hidx_lt])
        rcases hinc with ⟨h1, hmem1⟩ | ⟨h2, hmem2⟩
        · refine ⟨⟨6 + (simpleEdgePairs G)[idx].1, by omega⟩, mem_restrictP.1 hmem1, ?_⟩
          rw [List.mem_toFinset]
          have hget :
              (reduceGraphToEF1PO G).agent0.covers.getD (6 + (simpleEdgePairs G)[idx].1) [] =
              (((simpleEdgePairs G).zipIdx).filter fun p ↦
                decide (p.1.1 = (simpleEdgePairs G)[idx].1) ||
                decide (p.1.2 = (simpleEdgePairs G)[idx].1)).map fun p ↦ 7 + p.2 := by
            simp only [reduceGraphToEF1PO]
            rw [List.getD_eq_getElem _ _ (by simp [tableCoverList0]; omega),
              List.getElem_append_right (by simp [tableCoverList0])]
            simp only [tableCoverList0, List.length_cons, List.length_nil, Nat.add_sub_cancel_left,
              List.getElem_map, List.getElem_range]
          rw [hget]
          exact List.mem_map.2 ⟨((simpleEdgePairs G)[idx], idx),
            List.mem_filter.2 ⟨hzip, by simp⟩, rfl⟩
        · refine ⟨⟨6 + (simpleEdgePairs G)[idx].2, by omega⟩, mem_restrictP.1 hmem2, ?_⟩
          rw [List.mem_toFinset]
          have hget :
              (reduceGraphToEF1PO G).agent0.covers.getD (6 + (simpleEdgePairs G)[idx].2) [] =
              (((simpleEdgePairs G).zipIdx).filter fun p ↦
                decide (p.1.1 = (simpleEdgePairs G)[idx].2) ||
                decide (p.1.2 = (simpleEdgePairs G)[idx].2)).map fun p ↦ 7 + p.2 := by
            simp only [reduceGraphToEF1PO]
            rw [List.getD_eq_getElem _ _ (by simp [tableCoverList0]; omega),
              List.getElem_append_right (by simp [tableCoverList0])]
            simp only [tableCoverList0, List.length_cons, List.length_nil, Nat.add_sub_cancel_left,
              List.getElem_map, List.getElem_range]
          rw [hget]
          exact List.mem_map.2 ⟨((simpleEdgePairs G)[idx], idx),
            List.mem_filter.2 ⟨hzip, by simp⟩, rfl⟩
  have hdisj : Disjoint U_M U_E := Finset.disjoint_left.2 fun _ heM heE ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 heM
    obtain ⟨idx, _, hEq⟩ := Finset.mem_image.1 heE
    omega
  rw [hbiUnion, Finset.sum_union hdisj]
  have hsumM : ∑ e ∈ U_M, (reduceGraphToEF1PO G).agent0.weights.getD e 0 =
      (simpleEdgePairs G).length * tableValuation.val 0 (restrictM X) := by
    have hconst : ∀ e ∈ U_M, (reduceGraphToEF1PO G).agent0.weights.getD e 0 =
        (simpleEdgePairs G).length := fun e he ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
      simp only [reduceGraphToEF1PO]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp), List.getElem_replicate]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_image_of_injective _ Fin.val_injective,
      tableValuation_val_eq_unweightedCoverage, unweightedCoverage_eq_card_biUnion]
  have hsumE : ∑ e ∈ U_E, (reduceGraphToEF1PO G).agent0.weights.getD e 0 =
      edgeCoverage G (restrictP X) := by
    have hconst : ∀ e ∈ U_E, (reduceGraphToEF1PO G).agent0.weights.getD e 0 = 1 := fun e he ↦ by
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.1 he
      have hlt : idx < (simpleEdgePairs G).length := Finset.mem_range.1 (Finset.mem_filter.1 hidx).1
      simp only [reduceGraphToEF1PO]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_replicate]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)]
    rfl
  rw [hsumM, hsumE]

/-- Exact evaluation of agent `1`'s valuation `w₁(X) = |E| · v₁(X ∩ M) + v_cov(X ∩ P)`
(`main.tex:322`). -/
theorem reduceGraphToEF1PO_val_zero (G : Graph)
    (X : Finset (Fin (6 + G.distinctVertices.length))) :
    (reduceGraphToEF1PO G).toMonotoneValuation.val 0 X =
      (simpleEdgePairs G).length * tableValuation.val 0 (restrictM X) +
        edgeCoverage G (restrictP X) :=
  reduceVal_zero G X

private lemma reduceVal_one (G : Graph)
    (X : Finset (Fin (6 + G.distinctVertices.length))) :
    (reduceVal G).val 1 X =
      (simpleEdgePairs G).length * tableValuation.val 1 (restrictM X) := by
  change ∑ e ∈ X.biUnion (fun g : Fin (6 + G.distinctVertices.length) ↦
      ((reduceGraphToEF1PO G).agent1.covers.getD g.val []).toFinset),
      (reduceGraphToEF1PO G).agent1.weights.getD e 0 =
    (simpleEdgePairs G).length * tableValuation.val 1 (restrictM X)
  let U_M : Finset ℕ := ((restrictM X).biUnion (tableCover 1)).image Fin.val
  have hbiUnion : X.biUnion (fun g : Fin (6 + G.distinctVertices.length) ↦
      ((reduceGraphToEF1PO G).agent1.covers.getD g.val []).toFinset) = U_M := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨g, hgX, he⟩
      rw [List.mem_toFinset] at he
      by_cases hg6 : g.val < 6
      · have hget : (reduceGraphToEF1PO G).agent1.covers.getD g.val [] =
            tableCoverList1.getD g.val [] := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [tableCoverList1]; omega),
            List.getElem_append_left (by simp [tableCoverList1]; omega),
            List.getD_eq_getElem _ _ (by simp [tableCoverList1]; omega)]
        rw [hget] at he
        have he' : e ∈ (tableCoverList1.getD g.val []).toFinset := List.mem_toFinset.2 he
        have hgf : g.val = (⟨g.val, hg6⟩ : Fin 6).val := rfl
        rw [hgf, tableCoverList1_getD] at he'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he'
        exact Finset.mem_image.2 ⟨u, Finset.mem_biUnion.2 ⟨⟨g.val, hg6⟩, mem_restrictM.2 hgX, hu⟩,
          rfl⟩
      · have hget : (reduceGraphToEF1PO G).agent1.covers.getD g.val [] = [] := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [tableCoverList1]; omega),
            List.getElem_append_right (by simp [tableCoverList1]; omega), List.getElem_replicate]
        rw [hget] at he
        exact nomatch he
    · intro heM
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 heM
      obtain ⟨g, hgM, hug⟩ := Finset.mem_biUnion.1 hu
      refine ⟨⟨g.val, by omega⟩, mem_restrictM.1 hgM, ?_⟩
      rw [List.mem_toFinset]
      have hget : (reduceGraphToEF1PO G).agent1.covers.getD g.val [] =
          tableCoverList1.getD g.val [] := by
        simp only [reduceGraphToEF1PO]
        rw [List.getD_eq_getElem _ _ (by simp [tableCoverList1]; omega),
          List.getElem_append_left (by simp [tableCoverList1]),
          List.getD_eq_getElem _ _ (by simp [tableCoverList1])]
      rw [hget, ← List.mem_toFinset, tableCoverList1_getD]
      exact Finset.mem_image_of_mem Fin.val hug
  rw [hbiUnion]
  have hconst : ∀ e ∈ U_M, (reduceGraphToEF1PO G).agent1.weights.getD e 0 =
      (simpleEdgePairs G).length := fun e he ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he
    simp only [reduceGraphToEF1PO]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
    Finset.card_image_of_injective _ Fin.val_injective,
    tableValuation_val_eq_unweightedCoverage, unweightedCoverage_eq_card_biUnion]

/-- Exact evaluation of agent `2`'s valuation `w₂(X) = |E| · v₂(X ∩ M)` (`main.tex:323`). -/
theorem reduceGraphToEF1PO_val_one (G : Graph)
    (X : Finset (Fin (6 + G.distinctVertices.length))) :
    (reduceGraphToEF1PO G).toMonotoneValuation.val 1 X =
      (simpleEdgePairs G).length * tableValuation.val 1 (restrictM X) :=
  reduceVal_one G X

private lemma reduceVal_two (G : Graph)
    (X : Finset (Fin (6 + G.distinctVertices.length))) :
    (reduceVal G).val 2 X = (restrictP X).card := by
  change ∑ e ∈ X.biUnion (fun g : Fin (6 + G.distinctVertices.length) ↦
      ((reduceGraphToEF1PO G).agent2.covers.getD g.val []).toFinset),
      (reduceGraphToEF1PO G).agent2.weights.getD e 0 = (restrictP X).card
  have hbiUnion : X.biUnion (fun g : Fin (6 + G.distinctVertices.length) ↦
      ((reduceGraphToEF1PO G).agent2.covers.getD g.val []).toFinset) =
      (restrictP X).image Fin.val := by
    ext e
    rw [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨g, hgX, he⟩
      rw [List.mem_toFinset] at he
      by_cases hg6 : g.val < 6
      · have hget : (reduceGraphToEF1PO G).agent2.covers.getD g.val [] = [] := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [emptyCoverList6]; omega),
            List.getElem_append_left (by simp [emptyCoverList6]; omega)]
          have hcases : g.val = 0 ∨ g.val = 1 ∨ g.val = 2 ∨ g.val = 3 ∨ g.val = 4 ∨ g.val = 5 :=
            by omega
          rcases hcases with h | h | h | h | h | h <;> simp [emptyCoverList6, h]
        rw [hget] at he
        exact nomatch he
      · have hi : g.val - 6 < G.distinctVertices.length := by omega
        have hget : (reduceGraphToEF1PO G).agent2.covers.getD g.val [] = [g.val - 6] := by
          simp only [reduceGraphToEF1PO]
          rw [List.getD_eq_getElem _ _ (by simp [emptyCoverList6]; omega),
            List.getElem_append_right (by simp [emptyCoverList6]; omega)]
          simp only [emptyCoverList6, List.length_cons, List.length_nil, List.getElem_map,
            List.getElem_range]
        rw [hget, List.mem_singleton] at he
        refine ⟨⟨g.val - 6, hi⟩, mem_restrictP.2 ?_, he.symm⟩
        have hEq : (⟨6 + (g.val - 6), by omega⟩ : Fin (6 + G.distinctVertices.length)) = g :=
          Fin.ext (by dsimp; omega)
        rwa [hEq]
    · rintro ⟨i, hiP, rfl⟩
      refine ⟨⟨6 + i.val, by omega⟩, mem_restrictP.1 hiP, ?_⟩
      rw [List.mem_toFinset]
      have hget : (reduceGraphToEF1PO G).agent2.covers.getD (6 + i.val) [] = [i.val] := by
        simp only [reduceGraphToEF1PO]
        rw [List.getD_eq_getElem _ _ (by simp [emptyCoverList6]; omega),
          List.getElem_append_right (by simp [emptyCoverList6])]
        simp only [emptyCoverList6, List.length_cons, List.length_nil, Nat.add_sub_cancel_left,
          List.getElem_map, List.getElem_range]
      rw [hget]
      exact List.mem_singleton_self _
  rw [hbiUnion]
  have hconst : ∀ e ∈ (restrictP X).image Fin.val,
      (reduceGraphToEF1PO G).agent2.weights.getD e 0 = 1 := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    simp only [reduceGraphToEF1PO]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_image_of_injective _ Fin.val_injective]

/-- Exact evaluation of agent `3`'s valuation `w₃(X) = |X ∩ P|` (`main.tex:324`). -/
theorem reduceGraphToEF1PO_val_two (G : Graph)
    (X : Finset (Fin (6 + G.distinctVertices.length))) :
    (reduceGraphToEF1PO G).toMonotoneValuation.val 2 X = (restrictP X).card :=
  reduceVal_two G X

/-- `edgeCoverage G Q = (simpleEdgePairs G).length` if and only if `Q` corresponds via
`G.vertexEquiv` to a vertex cover of `G.induced`. -/
theorem edgeCoverage_eq_length_iff (G : Graph) (Q : Finset (Fin G.distinctVertices.length)) :
    edgeCoverage G Q = (simpleEdgePairs G).length ↔
      G.induced.IsVertexCover (Q.map G.vertexEquiv.toEmbedding) := by
  unfold edgeCoverage
  have hiff_all :
      ((Finset.range (simpleEdgePairs G).length).filter fun eIdx ↦
        let e := (simpleEdgePairs G).getD eIdx (0, 0)
        (∃ h : e.1 < G.distinctVertices.length, ⟨e.1, h⟩ ∈ Q) ∨
        (∃ h : e.2 < G.distinctVertices.length, ⟨e.2, h⟩ ∈ Q)).card =
          (simpleEdgePairs G).length ↔
      ∀ eIdx < (simpleEdgePairs G).length,
        (∃ h : ((simpleEdgePairs G).getD eIdx (0, 0)).1 < G.distinctVertices.length,
          ⟨((simpleEdgePairs G).getD eIdx (0, 0)).1, h⟩ ∈ Q) ∨
        (∃ h : ((simpleEdgePairs G).getD eIdx (0, 0)).2 < G.distinctVertices.length,
          ⟨((simpleEdgePairs G).getD eIdx (0, 0)).2, h⟩ ∈ Q) := by
    have hstep :
        ((Finset.range (simpleEdgePairs G).length).filter fun eIdx ↦
          let e := (simpleEdgePairs G).getD eIdx (0, 0)
          (∃ h : e.1 < G.distinctVertices.length, ⟨e.1, h⟩ ∈ Q) ∨
          (∃ h : e.2 < G.distinctVertices.length, ⟨e.2, h⟩ ∈ Q)).card =
          (Finset.range (simpleEdgePairs G).length).card ↔
        ∀ eIdx ∈ Finset.range (simpleEdgePairs G).length,
          (∃ h : ((simpleEdgePairs G).getD eIdx (0, 0)).1 < G.distinctVertices.length,
            ⟨((simpleEdgePairs G).getD eIdx (0, 0)).1, h⟩ ∈ Q) ∨
          (∃ h : ((simpleEdgePairs G).getD eIdx (0, 0)).2 < G.distinctVertices.length,
            ⟨((simpleEdgePairs G).getD eIdx (0, 0)).2, h⟩ ∈ Q) :=
      Finset.card_filter_eq_iff
    simpa only [Finset.card_range, Finset.mem_range] using hstep
  rw [hiff_all]
  constructor
  · intro h u v huv
    let iu : Fin G.distinctVertices.length := G.vertexEquiv.symm u
    let iv : Fin G.distinctVertices.length := G.vertexEquiv.symm v
    have hgu : G.distinctVertices.getD iu.val 0 = u.1 := by
      rw [← Graph.vertexEquiv_apply G iu, Equiv.apply_symm_apply]
    have hgv : G.distinctVertices.getD iv.val 0 = v.1 := by
      rw [← Graph.vertexEquiv_apply G iv, Equiv.apply_symm_apply]
    have huv_ne : iu ≠ iv := fun hEq ↦ huv.ne (by
      have := congrArg G.vertexEquiv hEq
      simpa [iu, iv] using this)
    have hmem : ∀ (a b : Fin G.distinctVertices.length), a.val < b.val →
        G.toSimpleGraph.Adj (G.distinctVertices.getD a.val 0) (G.distinctVertices.getD b.val 0) →
        a ∈ Q ∨ b ∈ Q := fun a b hab hadj ↦ by
      have hp : (a.val, b.val) ∈ simpleEdgePairs G :=
        mem_simpleEdgePairs_iff.2 ⟨hab, b.isLt, hadj⟩
      obtain ⟨eIdx, heIdx, hget⟩ := List.getElem_of_mem hp
      have hEget : (simpleEdgePairs G).getD eIdx (0, 0) = (a.val, b.val) := by
        rw [List.getD_eq_getElem _ _ heIdx, hget]
      have hcov := h eIdx heIdx
      rw [hEget] at hcov
      rcases hcov with ⟨_, hm1⟩ | ⟨_, hm2⟩
      · exact Or.inl hm1
      · exact Or.inr hm2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with hlt | hgt
    · rcases hmem iu iv hlt (by rwa [hgu, hgv]) with h1 | h2
      · left; exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨iu, h1, Equiv.apply_symm_apply _ _⟩)
      · right; exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨iv, h2, Equiv.apply_symm_apply _ _⟩)
    · rcases hmem iv iu hgt (by rw [hgu, hgv]; exact huv.symm) with h1 | h2
      · right; exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨iv, h1, Equiv.apply_symm_apply _ _⟩)
      · left; exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨iu, h2, Equiv.apply_symm_apply _ _⟩)
  · intro hcov eIdx heIdx
    have hEget : (simpleEdgePairs G).getD eIdx (0, 0) = (simpleEdgePairs G)[eIdx] :=
      List.getD_eq_getElem _ _ heIdx
    rw [hEget]
    obtain ⟨h12, h2n, hadj⟩ := mem_simpleEdgePairs_iff.1 (List.getElem_mem heIdx)
    have h1n : (simpleEdgePairs G)[eIdx].1 < G.distinctVertices.length := h12.trans h2n
    let u := G.vertexEquiv ⟨(simpleEdgePairs G)[eIdx].1, h1n⟩
    let v := G.vertexEquiv ⟨(simpleEdgePairs G)[eIdx].2, h2n⟩
    have huv : G.induced.Adj u v := by
      rw [Graph.induced_adj, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
      exact hadj
    rcases hcov huv with hu | hv
    · rw [Finset.mem_coe, Finset.mem_map] at hu
      obtain ⟨a, haQ, haEq⟩ := hu
      have : a = ⟨(simpleEdgePairs G)[eIdx].1, h1n⟩ := G.vertexEquiv.injective haEq
      exact Or.inl ⟨h1n, this ▸ haQ⟩
    · rw [Finset.mem_coe, Finset.mem_map] at hv
      obtain ⟨b, hbQ, hbEq⟩ := hv
      have : b = ⟨(simpleEdgePairs G)[eIdx].2, h2n⟩ := G.vertexEquiv.injective hbEq
      exact Or.inr ⟨h2n, this ▸ hbQ⟩

/-! ### Helper: replacing the `M`-allocation while preserving all `P`-items -/

/-- Replace the `M`-part of a `3`-agent allocation `A` with a complete `2`-agent allocation `MAlloc`
while keeping every agent's `P`-bundle unchanged. -/
private def replaceMPart {n : ℕ} (A : BundleAllocation 3 (6 + n))
    (MAlloc : BundleAllocation 2 6) : BundleAllocation 3 (6 + n) where
  bundle
    | 0 => embedM (MAlloc.bundle 0) ∪ embedP (restrictP (A.bundle 0))
    | 1 => embedM (MAlloc.bundle 1) ∪ embedP (restrictP (A.bundle 1))
    | 2 => embedP (restrictP (A.bundle 2))
  pairwiseDisjoint i j hij := by
    have hMdisj : Disjoint (embedM (n := n) (MAlloc.bundle 0)) (embedM (MAlloc.bundle 1)) :=
      disjoint_embedM (MAlloc.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1))
    have hPdisj : ∀ a b : Fin 3, a ≠ b →
        Disjoint (embedP (restrictP (A.bundle a))) (embedP (restrictP (A.bundle b))) :=
      fun a b hab ↦ disjoint_embedP (restrictP_disjoint (A.pairwiseDisjoint hab))
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · exact Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_right.2 ⟨hMdisj, disjoint_embedM_embedP _ _⟩,
         Finset.disjoint_union_right.2 ⟨(disjoint_embedM_embedP _ _).symm,
          hPdisj 0 1 (by decide)⟩⟩
    · exact Finset.disjoint_union_left.2 ⟨disjoint_embedM_embedP _ _, hPdisj 0 2 (by decide)⟩
    · exact Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_right.2 ⟨hMdisj.symm, disjoint_embedM_embedP _ _⟩,
         Finset.disjoint_union_right.2 ⟨(disjoint_embedM_embedP _ _).symm,
          hPdisj 1 0 (by decide)⟩⟩
    · exact Finset.disjoint_union_left.2 ⟨disjoint_embedM_embedP _ _, hPdisj 1 2 (by decide)⟩
    · exact Finset.disjoint_union_right.2 ⟨(disjoint_embedM_embedP _ _).symm,
        hPdisj 2 0 (by decide)⟩
    · exact Finset.disjoint_union_right.2 ⟨(disjoint_embedM_embedP _ _).symm,
        hPdisj 2 1 (by decide)⟩

private lemma isComplete_replaceMPart {n : ℕ} {A : BundleAllocation 3 (6 + n)} (hA : A.IsComplete)
    {MAlloc : BundleAllocation 2 6} (hM : MAlloc.IsComplete) :
    (replaceMPart A MAlloc).IsComplete := fun g ↦ by
  by_cases hg6 : g.val < 6
  · obtain ⟨a, ha⟩ := hM ⟨g.val, hg6⟩
    fin_cases a
    · exact ⟨0, Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨g.val, hg6⟩, ha, rfl⟩)⟩
    · exact ⟨1, Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨g.val, hg6⟩, ha, rfl⟩)⟩
  · obtain ⟨a, ha⟩ := hA g
    have hEq : (⟨6 + (g.val - 6), by omega⟩ : Fin (6 + n)) = g := Fin.ext (by dsimp; omega)
    have hmemP : g ∈ embedP (restrictP (A.bundle a)) :=
      Finset.mem_image.2 ⟨⟨g.val - 6, by omega⟩, mem_restrictP.2 (hEq.symm ▸ ha), hEq⟩
    fin_cases a
    · exact ⟨0, Finset.mem_union_right _ hmemP⟩
    · exact ⟨1, Finset.mem_union_right _ hmemP⟩
    · exact ⟨2, hmemP⟩

private lemma replaceMPart_dominates (G : Graph)
    {A : BundleAllocation 3 (6 + G.distinctVertices.length)}
    (hA : A.IsComplete) (hmE : 0 < (simpleEdgePairs G).length)
    {MAlloc : BundleAllocation 2 6} (hM : MAlloc.IsComplete)
    (h0 : tableValuation.val 0 (restrictM (A.bundle 0)) ≤ tableValuation.val 0 (MAlloc.bundle 0))
    (h1 : tableValuation.val 1 (restrictM (A.bundle 1)) ≤ tableValuation.val 1 (MAlloc.bundle 1))
    (hlt : tableValuation.val 0 (restrictM (A.bundle 0)) < tableValuation.val 0 (MAlloc.bundle 0) ∨
      tableValuation.val 1 (restrictM (A.bundle 1)) < tableValuation.val 1 (MAlloc.bundle 1)) :
    ¬ (reduceVal G).IsParetoOptimal A := by
  rintro ⟨_, hnoDom⟩
  refine hnoDom ⟨replaceMPart A MAlloc, isComplete_replaceMPart hA hM, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change (reduceVal G).val 0 (A.bundle 0) ≤
        (reduceVal G).val 0 ((replaceMPart A MAlloc).bundle 0)
      rw [reduceVal_zero, reduceVal_zero]
      simp only [replaceMPart, restrictM_union, restrictM_embedM, restrictM_embedP,
        Finset.union_empty, restrictP_union, restrictP_embedM, restrictP_embedP, Finset.empty_union]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h0) _
    · change (reduceVal G).val 1 (A.bundle 1) ≤
        (reduceVal G).val 1 ((replaceMPart A MAlloc).bundle 1)
      rw [reduceVal_one, reduceVal_one]
      simp only [replaceMPart, restrictM_union, restrictM_embedM, restrictM_embedP,
        Finset.union_empty]
      exact Nat.mul_le_mul_left _ h1
    · change (reduceVal G).val 2 (A.bundle 2) ≤
        (reduceVal G).val 2 ((replaceMPart A MAlloc).bundle 2)
      rw [reduceVal_two, reduceVal_two]
      simp only [replaceMPart, restrictP_embedP, le_refl]
  · rcases hlt with h0lt | h1lt
    · refine ⟨0, ?_⟩
      rw [reduceVal_zero, reduceVal_zero]
      simp only [replaceMPart, restrictM_union, restrictM_embedM, restrictM_embedP,
        Finset.union_empty, restrictP_union, restrictP_embedM, restrictP_embedP, Finset.empty_union]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h0lt hmE) _
    · refine ⟨1, ?_⟩
      rw [reduceVal_one, reduceVal_one]
      simp only [replaceMPart, restrictM_union, restrictM_embedM, restrictM_embedP,
        Finset.union_empty]
      exact Nat.mul_lt_mul_of_pos_left h1lt hmE

/-! ### Exact characterization of `reduceGraphToEF1PO G ∈ ExistEF1PO3` -/

private lemma reduceGraphToEF1PO_reverse (G : Graph)
    (hI : reduceGraphToEF1PO G ∈ ExistEF1PO3) :
    ∃ S : Finset {v // v ∈ G.vertices},
      G.induced.IsVertexCover S ∧ 2 * S.card ≤ G.vertices.toFinset.card + 1 := by
  classical
  have hn_card : G.vertices.toFinset.card = G.distinctVertices.length :=
    G.length_distinctVertices.symm
  rw [hn_card]
  obtain ⟨A, hEF1, hPO⟩ := (reduceGraphToEF1PO_mem_iff_reduceVal G).1 hI
  have hA_comp : A.IsComplete := hPO.1
  have hnoDom := hPO.2
  by_cases hmE : (simpleEdgePairs G).length = 0
  · refine ⟨∅, ?_, by simp⟩
    intro u v huv
    let iu := G.vertexEquiv.symm u
    let iv := G.vertexEquiv.symm v
    have hgu : G.distinctVertices.getD iu.val 0 = u.1 := by
      rw [← Graph.vertexEquiv_apply G iu, Equiv.apply_symm_apply]
    have hgv : G.distinctVertices.getD iv.val 0 = v.1 := by
      rw [← Graph.vertexEquiv_apply G iv, Equiv.apply_symm_apply]
    have huv_ne : iu.val ≠ iv.val := fun hEq ↦ huv.ne (by
      have := congrArg G.vertexEquiv (Fin.ext hEq); simpa [iu, iv] using this)
    have hmem : ∃ p, p ∈ simpleEdgePairs G := by
      rcases lt_or_gt_of_ne huv_ne with hlt | hgt
      · exact ⟨(iu.val, iv.val), mem_simpleEdgePairs_iff.2 ⟨hlt, iv.isLt, by rwa [hgu, hgv]⟩⟩
      · exact ⟨(iv.val, iu.val),
          mem_simpleEdgePairs_iff.2 ⟨hgt, iu.isLt, by rw [hgu, hgv]; exact huv.symm⟩⟩
    obtain ⟨p, hp⟩ := hmem
    have hpos : 0 < (simpleEdgePairs G).length := List.length_pos_of_mem hp
    omega
  · have hmE_pos : 0 < (simpleEdgePairs G).length := Nat.pos_of_ne_zero hmE
    have hM_cases :
        (restrictM (A.bundle 0) = goodsBundleX1 ∧ restrictM (A.bundle 1) = goodsBundleX2) ∨
        (restrictM (A.bundle 0) = goodsBundleY1 ∧ restrictM (A.bundle 1) = goodsBundleY2) := by
      rcases table_disjoint_po_trichotomy
          (restrictM_disjoint (A.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1))) with
        hX | hY | ⟨ha, hb, hlt⟩ | ⟨ha, hb, hlt⟩
      · exact Or.inl hX
      · exact Or.inr hY
      · exact (replaceMPart_dominates G hA_comp hmE_pos isComplete_goodsPOAlloc₁
          (by rwa [goodsPOAlloc₁_bundle_zero, val_goodsBundleX1_zero])
          (by rwa [goodsPOAlloc₁_bundle_one, val_goodsBundleX2_one])
          (by rwa [goodsPOAlloc₁_bundle_zero, val_goodsBundleX1_zero,
            goodsPOAlloc₁_bundle_one, val_goodsBundleX2_one]) hPO).elim
      · exact (replaceMPart_dominates G hA_comp hmE_pos isComplete_goodsPOAlloc₂
          (by rwa [goodsPOAlloc₂_bundle_zero, val_goodsBundleY1_zero])
          (by rwa [goodsPOAlloc₂_bundle_one, val_goodsBundleY2_one])
          (by rwa [goodsPOAlloc₂_bundle_zero, val_goodsBundleY1_zero,
            goodsPOAlloc₂_bundle_one, val_goodsBundleY2_one]) hPO).elim
    have hY : restrictM (A.bundle 0) = goodsBundleY1 ∧ restrictM (A.bundle 1) = goodsBundleY2 := by
      rcases hM_cases with ⟨hX1, hX2⟩ | hY
      · exfalso
        rcases hEF1 1 0 with hle | ⟨g, hg, hle⟩
        · rw [reduceVal_one, reduceVal_one, hX1, hX2, val_goodsBundleX2_one] at hle
          have h7 : tableValuation.val 1 goodsBundleX1 = 7 := by decide
          rw [h7] at hle
          have := Nat.le_of_mul_le_mul_left hle hmE_pos
          omega
        · rw [reduceVal_one, reduceVal_one, hX2, val_goodsBundleX2_one] at hle
          by_cases hg6 : g.val < 6
          · have hrest : restrictM (A.bundle 0 \ {g}) = goodsBundleX1 \ {⟨g.val, hg6⟩} := by
              ext x
              rw [mem_restrictM, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_sdiff,
                Finset.mem_singleton, ← hX1, mem_restrictM, Fin.ext_iff, Fin.ext_iff]
            have hgM : (⟨g.val, hg6⟩ : Fin 6) ∈ goodsBundleX1 := hX1 ▸ mem_restrictM.2 hg
            rw [hrest, val_goodsBundleX1_erase_one hgM] at hle
            have := Nat.le_of_mul_le_mul_left hle hmE_pos
            omega
          · have hrest : restrictM (A.bundle 0 \ {g}) = goodsBundleX1 := by
              ext x
              rw [mem_restrictM, Finset.mem_sdiff, Finset.mem_singleton, ← hX1, mem_restrictM]
              exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩⟩
            have h7 : tableValuation.val 1 goodsBundleX1 = 7 := by decide
            rw [hrest, h7] at hle
            have := Nat.le_of_mul_le_mul_left hle hmE_pos
            omega
      · exact hY
    have hP1_empty : restrictP (A.bundle 1) = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      let g : Fin (6 + G.distinctVertices.length) := ⟨6 + i.val, by omega⟩
      have hg : g ∈ A.bundle 1 := mem_restrictP.1 hi
      let B := A.transferGood 1 2 g hg
      refine hnoDom ⟨B, BundleAllocation.isComplete_transferGood 1 2 g hg hA_comp, fun a ↦ ?_,
        ⟨2, ?_⟩⟩
      · fin_cases a
        · change (reduceVal G).val 0 (A.bundle 0) ≤ (reduceVal G).val 0 (B.bundle 0)
          rw [BundleAllocation.transferGood_bundle_other A g hg (by decide) (by decide)]
        · change (reduceVal G).val 1 (A.bundle 1) ≤ (reduceVal G).val 1 (B.bundle 1)
          rw [reduceVal_one, reduceVal_one]
          have hrest : restrictM (B.bundle 1) = restrictM (A.bundle 1) := by
            rw [BundleAllocation.transferGood_bundle_source A g hg (by decide)]
            ext x; rw [mem_restrictM, Finset.mem_sdiff, Finset.mem_singleton, mem_restrictM]
            exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun h ↦ by
              have := congrArg Fin.val h; dsimp [g] at this; omega⟩⟩
          rw [hrest]
        · change (reduceVal G).val 2 (A.bundle 2) ≤ (reduceVal G).val 2 (B.bundle 2)
          rw [reduceVal_two, reduceVal_two, BundleAllocation.transferGood_bundle_target]
          exact Finset.card_le_card fun j hj ↦ mem_restrictP.2
            (Finset.mem_insert_of_mem (mem_restrictP.1 hj))
      · change (reduceVal G).val 2 (A.bundle 2) < (reduceVal G).val 2 (B.bundle 2)
        rw [reduceVal_two, reduceVal_two, BundleAllocation.transferGood_bundle_target]
        have hsub : restrictP (insert g (A.bundle 2)) = insert i (restrictP (A.bundle 2)) := by
          ext j; rw [mem_restrictP, Finset.mem_insert, Finset.mem_insert, mem_restrictP]
          constructor
          · rintro (h | h)
            · left; exact Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
            · exact Or.inr h
          · rintro (rfl | h)
            · left; rfl
            · exact Or.inr h
        have hi_not : i ∉ restrictP (A.bundle 2) :=
          Finset.disjoint_left.1
            (restrictP_disjoint (A.pairwiseDisjoint (by decide : (1 : Fin 3) ≠ 2))) hi
        rw [hsub, Finset.card_insert_of_notMem hi_not]
        omega
    have hcov : edgeCoverage G (restrictP (A.bundle 0)) = (simpleEdgePairs G).length := by
      by_contra hne
      have hlt : edgeCoverage G (restrictP (A.bundle 0)) < (simpleEdgePairs G).length :=
        lt_of_le_of_ne (edgeCoverage_le G _) hne
      rcases hEF1 0 1 with hle | ⟨g, hg, hle⟩
      · rw [reduceVal_zero, reduceVal_zero, hY.1, hY.2, val_goodsBundleY1_zero] at hle
        have h7 : tableValuation.val 0 goodsBundleY2 = 7 := by decide
        rw [h7] at hle
        omega
      · rw [reduceVal_zero, reduceVal_zero, hY.1, val_goodsBundleY1_zero] at hle
        have hg6 : g.val < 6 := by
          by_contra hge
          have hi : (⟨g.val - 6, by omega⟩ : Fin G.distinctVertices.length) ∈
              restrictP (A.bundle 1) :=
            mem_restrictP.2 (by
              have hEq :
                  (⟨6 + (g.val - 6), by omega⟩ : Fin (6 + G.distinctVertices.length)) = g :=
                Fin.ext (by dsimp; omega)
              rwa [hEq])
          rw [hP1_empty] at hi
          exact nomatch hi
        have hrest : restrictM (A.bundle 1 \ {g}) = goodsBundleY2 \ {⟨g.val, hg6⟩} := by
          ext x
          rw [mem_restrictM, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_singleton, ← hY.2, mem_restrictM, Fin.ext_iff, Fin.ext_iff]
        have hgM : (⟨g.val, hg6⟩ : Fin 6) ∈ goodsBundleY2 := hY.2 ▸ mem_restrictM.2 hg
        rw [hrest, val_goodsBundleY2_erase_zero hgM] at hle
        omega
    have hcard_sum :
        (restrictP (A.bundle 0)).card + (restrictP (A.bundle 2)).card =
          G.distinctVertices.length := by
      have hunion : restrictP (A.bundle 0) ∪ restrictP (A.bundle 2) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        obtain ⟨a, ha⟩ := hA_comp ⟨6 + i.val, by omega⟩
        fin_cases a
        · exact Or.inl (mem_restrictP.2 ha)
        · exfalso
          have hi : i ∈ restrictP (A.bundle 1) := mem_restrictP.2 ha
          rw [hP1_empty] at hi
          exact nomatch hi
        · exact Or.inr (mem_restrictP.2 ha)
      rw [← Finset.card_union_of_disjoint
          (restrictP_disjoint (A.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2))),
        hunion, Finset.card_univ, Fintype.card_fin]
    have hcard_le : 2 * (restrictP (A.bundle 0)).card ≤ G.distinctVertices.length + 1 := by
      rcases hEF1 2 0 with hle | ⟨g, _, hle⟩
      · rw [reduceVal_two, reduceVal_two] at hle
        omega
      · rw [reduceVal_two, reduceVal_two] at hle
        have hsdiff : (restrictP (A.bundle 0)).card - 1 ≤ (restrictP (A.bundle 0 \ {g})).card := by
          by_cases hg6 : g.val < 6
          · have hEq : restrictP (A.bundle 0 \ {g}) = restrictP (A.bundle 0) := by
              ext j; rw [mem_restrictP, Finset.mem_sdiff, Finset.mem_singleton, mem_restrictP]
              exact ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega⟩⟩
            rw [hEq]; omega
          · have hEq : restrictP (A.bundle 0 \ {g}) =
                restrictP (A.bundle 0) \ {⟨g.val - 6, by omega⟩} := by
              ext j
              rw [mem_restrictP, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_sdiff,
                Finset.mem_singleton, mem_restrictP, Fin.ext_iff, Fin.ext_iff]
              dsimp only
              exact ⟨fun ⟨hj, hne⟩ ↦ ⟨hj, fun h ↦ hne (by omega)⟩,
                fun ⟨hj, hne⟩ ↦ ⟨hj, fun h ↦ hne (by omega)⟩⟩
            rw [hEq]
            have := Finset.card_sdiff_add_card_inter (restrictP (A.bundle 0))
              ({⟨g.val - 6, by omega⟩} : Finset (Fin G.distinctVertices.length))
            have hinter :
                (restrictP (A.bundle 0) ∩ {⟨g.val - 6, by omega⟩}).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton _)
            omega
        omega
    refine ⟨(restrictP (A.bundle 0)).map G.vertexEquiv.toEmbedding,
      (edgeCoverage_eq_length_iff G _).1 hcov, ?_⟩
    rwa [Finset.card_map]

private lemma reduceGraphToEF1PO_forward (G : Graph)
    (hvc : ∃ S : Finset {v // v ∈ G.vertices},
      G.induced.IsVertexCover S ∧ 2 * S.card ≤ G.vertices.toFinset.card + 1) :
    reduceGraphToEF1PO G ∈ ExistEF1PO3 := by
  classical
  rw [reduceGraphToEF1PO_mem_iff_reduceVal]
  have hn_card : G.vertices.toFinset.card = G.distinctVertices.length :=
    G.length_distinctVertices.symm
  rw [hn_card] at hvc
  obtain ⟨S₀, hS₀_cov, hS₀_card⟩ := hvc
  let Q₀ : Finset (Fin G.distinctVertices.length) := S₀.map G.vertexEquiv.symm.toEmbedding
  have hQ₀_cov : edgeCoverage G Q₀ = (simpleEdgePairs G).length := by
    rw [edgeCoverage_eq_length_iff]
    have hmap : Q₀.map G.vertexEquiv.toEmbedding = S₀ := by ext v; simp [Q₀]
    rwa [hmap]
  have hQ₀_card : Q₀.card = S₀.card := Finset.card_map _
  let allCovers : Finset (Finset (Fin G.distinctVertices.length)) :=
    Finset.univ.filter fun Q ↦ edgeCoverage G Q = (simpleEdgePairs G).length
  have hall_ne : allCovers.Nonempty := ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀_cov⟩⟩
  obtain ⟨Q, hQ_mem, hQ_min⟩ := Finset.exists_min_image allCovers Finset.card hall_ne
  have hQ_cov : edgeCoverage G Q = (simpleEdgePairs G).length := (Finset.mem_filter.1 hQ_mem).2
  have hQ_card : 2 * Q.card ≤ G.distinctVertices.length + 1 := by
    have hle : Q.card ≤ Q₀.card := hQ_min Q₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀_cov⟩)
    omega
  let X : BundleAllocation 3 (6 + G.distinctVertices.length) :=
    { bundle
        | 0 => embedM goodsBundleY1 ∪ embedP Q
        | 1 => embedM goodsBundleY2
        | 2 => embedP Qᶜ
      pairwiseDisjoint := fun i j hij ↦ by
        have hYdisj : Disjoint (embedM (n := G.distinctVertices.length) goodsBundleY1)
            (embedM goodsBundleY2) :=
          disjoint_embedM (goodsPOAlloc₂.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1))
        have hQdisj : Disjoint (embedP Q) (embedP Qᶜ) := disjoint_embedP disjoint_compl_right
        fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
        · exact Finset.disjoint_union_left.2 ⟨hYdisj, (disjoint_embedM_embedP _ _).symm⟩
        · exact Finset.disjoint_union_left.2 ⟨disjoint_embedM_embedP _ _, hQdisj⟩
        · exact Finset.disjoint_union_right.2 ⟨hYdisj.symm, disjoint_embedM_embedP _ _⟩
        · exact disjoint_embedM_embedP _ _
        · exact Finset.disjoint_union_right.2 ⟨(disjoint_embedM_embedP _ _).symm, hQdisj.symm⟩
        · exact (disjoint_embedM_embedP _ _).symm }
  have hX_comp : X.IsComplete := fun g ↦ by
    by_cases hg6 : g.val < 6
    · obtain ⟨a, ha⟩ := isComplete_goodsPOAlloc₂ ⟨g.val, hg6⟩
      fin_cases a
      · exact ⟨0, Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨g.val, hg6⟩, ha, rfl⟩)⟩
      · exact ⟨1, Finset.mem_image.2 ⟨⟨g.val, hg6⟩, ha, rfl⟩⟩
    · let i : Fin G.distinctVertices.length := ⟨g.val - 6, by omega⟩
      have hEq : (⟨6 + i.val, by omega⟩ : Fin (6 + G.distinctVertices.length)) = g :=
        Fin.ext (by dsimp [i]; omega)
      by_cases hi : i ∈ Q
      · exact ⟨0, Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, hi, hEq⟩)⟩
      · exact ⟨2, Finset.mem_image.2 ⟨i, Finset.mem_compl.2 hi, hEq⟩⟩
  have hX0 : (reduceVal G).val 0 (X.bundle 0) = 6 * (simpleEdgePairs G).length := by
    rw [reduceVal_zero]
    simp only [X, restrictM_union, restrictM_embedM, restrictM_embedP, Finset.union_empty,
      restrictP_union, restrictP_embedM, restrictP_embedP, Finset.empty_union,
      val_goodsBundleY1_zero, hQ_cov]
    omega
  have hX1 : (reduceVal G).val 1 (X.bundle 1) = 7 * (simpleEdgePairs G).length := by
    rw [reduceVal_one]
    simp only [X, restrictM_embedM, val_goodsBundleY2_one]
    omega
  have hX2 : (reduceVal G).val 2 (X.bundle 2) = G.distinctVertices.length - Q.card := by
    rw [reduceVal_two]
    simp only [X, restrictP_embedP, Finset.card_compl, Fintype.card_fin]
  refine ⟨X, ?_, hX_comp, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inl le_rfl
    · right
      let gp1 : Fin (6 + G.distinctVertices.length) := ⟨itemP1.val, by omega⟩
      refine ⟨gp1, Finset.mem_image.2 ⟨itemP1, by decide, rfl⟩, ?_⟩
      change (reduceVal G).val 0 (X.bundle 1 \ {gp1}) ≤ (reduceVal G).val 0 (X.bundle 0)
      rw [hX0, reduceVal_zero]
      have hrestM : restrictM (X.bundle 1 \ {gp1}) = goodsBundleY2 \ {itemP1} := by
        ext x
        rw [mem_restrictM, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_sdiff,
          Finset.mem_singleton]
        simp only [X, embedM, Finset.mem_image, Fin.ext_iff, gp1]
        constructor
        · rintro ⟨⟨y, hy, hEq⟩, hne⟩
          have : y = x := Fin.ext hEq
          subst this
          exact ⟨hy, hne⟩
        · rintro ⟨hx, hne⟩
          exact ⟨⟨x, hx, rfl⟩, hne⟩
      have hrestP : restrictP (X.bundle 1 \ {gp1}) = ∅ := by
        ext k
        rw [mem_restrictP, Finset.mem_sdiff]
        simp only [X, embedM, Finset.mem_image, Fin.ext_iff,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨y, _, hEq⟩ _
        omega
      have hcov0 : edgeCoverage G ∅ = 0 := by
        unfold edgeCoverage
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ _; simp
      rw [hrestM, hrestP, hcov0, val_goodsBundleY2_erase_zero (by decide)]
      omega
    · left
      change (reduceVal G).val 0 (X.bundle 2) ≤ (reduceVal G).val 0 (X.bundle 0)
      rw [hX0, reduceVal_zero]
      simp only [X, restrictM_embedP, restrictP_embedP, tableValuation_val_eq_unweightedCoverage,
        unweightedCoverage_empty, mul_zero, zero_add]
      exact (edgeCoverage_le G _).trans (by omega)
    · left
      change (reduceVal G).val 1 (X.bundle 0) ≤ (reduceVal G).val 1 (X.bundle 1)
      rw [hX1, reduceVal_one, mul_comm (simpleEdgePairs G).length]
      exact Nat.mul_le_mul_right _ (table_val_le_seven 1 _)
    · exact Or.inl le_rfl
    · left
      change (reduceVal G).val 1 (X.bundle 2) ≤ (reduceVal G).val 1 (X.bundle 1)
      rw [hX1, reduceVal_one, mul_comm (simpleEdgePairs G).length]
      exact Nat.mul_le_mul_right _ (table_val_le_seven 1 _)
    · rcases Q.eq_empty_or_nonempty with hQe | ⟨v, hv⟩
      · left
        change (reduceVal G).val 2 (X.bundle 0) ≤ (reduceVal G).val 2 (X.bundle 2)
        rw [hX2, reduceVal_two]
        simp only [X, restrictP_union, restrictP_embedM, restrictP_embedP, Finset.empty_union,
          hQe, Finset.card_empty, Nat.zero_le]
      · right
        let g : Fin (6 + G.distinctVertices.length) := ⟨6 + v.val, by omega⟩
        refine ⟨g, Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, hv, rfl⟩), ?_⟩
        change (reduceVal G).val 2 (X.bundle 0 \ {g}) ≤ (reduceVal G).val 2 (X.bundle 2)
        rw [hX2, reduceVal_two]
        have hrest : restrictP (X.bundle 0 \ {g}) = Q \ {v} := by
          ext k
          rw [mem_restrictP, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_singleton]
          simp only [X, Finset.mem_union, embedM, embedP, Finset.mem_image, Fin.ext_iff, g]
          constructor
          · rintro ⟨(⟨y, _, hEq⟩ | ⟨u, hu, hEq⟩), hne⟩
            · omega
            · have : u = k := Fin.ext (by omega)
              subst this
              exact ⟨hu, fun h ↦ hne (by omega)⟩
          · rintro ⟨hk, hne⟩
            exact ⟨Or.inr ⟨k, hk, rfl⟩, fun h ↦ hne (by omega)⟩
        rw [hrest, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hv),
          Finset.card_singleton]
        omega
    · left
      change (reduceVal G).val 2 (X.bundle 1) ≤ (reduceVal G).val 2 (X.bundle 2)
      rw [hX2, reduceVal_two]
      simp only [X, restrictP_embedM, Finset.card_empty, Nat.zero_le]
    · exact Or.inl le_rfl
  · rintro ⟨B, _, hle, i₀, hlt⟩
    by_cases hmE : (simpleEdgePairs G).length = 0
    · have hQ_empty : Q.card = 0 := by
        have h0cov : edgeCoverage G ∅ = (simpleEdgePairs G).length := by
          rw [hmE]; unfold edgeCoverage
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _; simp
        have := hQ_min ∅ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0cov⟩)
        simpa using this
      fin_cases i₀
      · change (reduceVal G).val 0 (X.bundle 0) < (reduceVal G).val 0 (B.bundle 0) at hlt
        rw [hX0, reduceVal_zero, hmE] at hlt
        have hcov0 : edgeCoverage G (restrictP (B.bundle 0)) ≤ 0 := hmE ▸ edgeCoverage_le G _
        omega
      · change (reduceVal G).val 1 (X.bundle 1) < (reduceVal G).val 1 (B.bundle 1) at hlt
        rw [hX1, reduceVal_one, hmE] at hlt
        omega
      · change (reduceVal G).val 2 (X.bundle 2) < (reduceVal G).val 2 (B.bundle 2) at hlt
        rw [hX2, hQ_empty, reduceVal_two] at hlt
        have hle_n : (restrictP (B.bundle 2)).card ≤ G.distinctVertices.length :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        omega
    · have hmE_pos : 0 < (simpleEdgePairs G).length := Nat.pos_of_ne_zero hmE
      have hB1_ge : 7 * (simpleEdgePairs G).length ≤ (reduceVal G).val 1 (B.bundle 1) := by
        simpa only [hX1] using hle 1
      rw [reduceVal_one, mul_comm 7] at hB1_ge
      have hBM1_le := table_val_le_seven 1 (restrictM (B.bundle 1))
      have hBM1_ge : 7 ≤ tableValuation.val 1 (restrictM (B.bundle 1)) :=
        Nat.le_of_mul_le_mul_left hB1_ge hmE_pos
      have hBM1_eq : tableValuation.val 1 (restrictM (B.bundle 1)) = 7 :=
        le_antisymm hBM1_le hBM1_ge
      have hBM0_le : tableValuation.val 0 (restrictM (B.bundle 0)) ≤ 5 :=
        (table_disjoint_claim_val75
          (restrictM_disjoint (B.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1)))).2 hBM1_eq
      have hB0_ge : 6 * (simpleEdgePairs G).length ≤ (reduceVal G).val 0 (B.bundle 0) := by
        simpa only [hX0] using hle 0
      rw [reduceVal_zero] at hB0_ge
      have hcovB0_le := edgeCoverage_le G (restrictP (B.bundle 0))
      have hmul_le : (simpleEdgePairs G).length * tableValuation.val 0 (restrictM (B.bundle 0)) ≤
          5 * (simpleEdgePairs G).length := by
        rw [mul_comm 5]; exact Nat.mul_le_mul_left _ hBM0_le
      have hcovB0_eq : edgeCoverage G (restrictP (B.bundle 0)) = (simpleEdgePairs G).length := by
        omega
      have hBM0_eq : tableValuation.val 0 (restrictM (B.bundle 0)) = 5 := by
        have h5le : (simpleEdgePairs G).length * 5 ≤
            (simpleEdgePairs G).length * tableValuation.val 0 (restrictM (B.bundle 0)) := by omega
        exact le_antisymm hBM0_le (Nat.le_of_mul_le_mul_left h5le hmE_pos)
      have hPB0_ge : Q.card ≤ (restrictP (B.bundle 0)).card :=
        hQ_min (restrictP (B.bundle 0)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcovB0_eq⟩)
      have hPB_sum : (restrictP (B.bundle 0)).card + (restrictP (B.bundle 2)).card ≤
          G.distinctVertices.length := by
        rw [← Finset.card_union_of_disjoint
          (restrictP_disjoint (B.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 2)))]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      fin_cases i₀
      · change (reduceVal G).val 0 (X.bundle 0) < (reduceVal G).val 0 (B.bundle 0) at hlt
        rw [hX0, reduceVal_zero, hBM0_eq, hcovB0_eq] at hlt; omega
      · change (reduceVal G).val 1 (X.bundle 1) < (reduceVal G).val 1 (B.bundle 1) at hlt
        rw [hX1, reduceVal_one, hBM1_eq] at hlt; omega
      · change (reduceVal G).val 2 (X.bundle 2) < (reduceVal G).val 2 (B.bundle 2) at hlt
        rw [hX2, reduceVal_two] at hlt; omega

/-- Exact reduction theorem (valid for every graph `G`, even or odd order): `reduceGraphToEF1PO G`
admits an `EF1 + PO` allocation if and only if `G` has a vertex cover `S` with `2 * |S| ≤ |V| + 1`
(i.e. `|S| ≤ ⌈|V| / 2⌉`). -/
theorem reduceGraphToEF1PO_mem_iff (G : Graph) :
    reduceGraphToEF1PO G ∈ ExistEF1PO3 ↔
      ∃ S : Finset {v // v ∈ G.vertices},
        G.induced.IsVertexCover S ∧ 2 * S.card ≤ G.vertices.toFinset.card + 1 :=
  ⟨reduceGraphToEF1PO_reverse G, reduceGraphToEF1PO_forward G⟩

/-- **Claim 5.2 (`clm:forward`, `main.tex:328-330`)**: if `G` has a vertex cover of size at most
`n / 2`, then `reduceGraphToEF1PO G` admits an `EF1 + PO` allocation. -/
theorem claim_forward {G : Graph} (hG : G ∈ BalancedVertexCover) :
    reduceGraphToEF1PO G ∈ ExistEF1PO3 := by
  obtain ⟨S, hcov, hcard⟩ := hG
  exact (reduceGraphToEF1PO_mem_iff G).2 ⟨S, hcov, by omega⟩

/-- **Repaired Claim 5.3 (`clm:reverse`, even-`n` form)**: if `G` has an even number of vertices
and `reduceGraphToEF1PO G` admits an `EF1 + PO` allocation, then `G` has a vertex cover of size at
most `n / 2`. -/
theorem claim_reverse_of_even {G : Graph} (heven : Even G.vertices.toFinset.card)
    (hI : reduceGraphToEF1PO G ∈ ExistEF1PO3) : G ∈ BalancedVertexCover := by
  obtain ⟨S, hcov, hcard⟩ := (reduceGraphToEF1PO_mem_iff G).1 hI
  obtain ⟨m, hm⟩ := heven
  exact ⟨S, hcov, by omega⟩

/-- Exact reduction equivalence on even-order graphs. -/
theorem reduceGraphToEF1PO_mem_iff_of_even {G : Graph} (heven : Even G.vertices.toFinset.card) :
    reduceGraphToEF1PO G ∈ ExistEF1PO3 ↔ G ∈ BalancedVertexCover :=
  ⟨claim_reverse_of_even heven, claim_forward⟩

/-! ### Case-1 Counterexample to Unrestricted Claim 5.3 on `K₃` -/

/-- Complete graph `K₃` on `{0, 1, 2}` (`n = 3`, `|E| = 3`). -/
@[expose] def graphK3 : Graph where
  vertices := [0, 1, 2]
  edges := [(0, 1), (1, 2), (0, 2)]

/-- **Counterexample to unrestricted Claim 5.3 (`clm:reverse`, `main.tex:335-337`)**: on `K₃`
(`n = 3` vertices, `|E| = 3` edges), the reduced instance `reduceGraphToEF1PO graphK3` admits an
`EF1 + PO` allocation, yet `graphK3` has no vertex cover of size at most `3 / 2`. -/
theorem claim_reverse_counterexample_K3 :
    reduceGraphToEF1PO graphK3 ∈ ExistEF1PO3 ∧ graphK3 ∉ BalancedVertexCover := by
  have hcard3 : graphK3.vertices.toFinset.card = 3 := by decide
  constructor
  · rw [reduceGraphToEF1PO_mem_iff, hcard3]
    let v0 : {v // v ∈ graphK3.vertices} := ⟨0, by decide⟩
    let v1 : {v // v ∈ graphK3.vertices} := ⟨1, by decide⟩
    have hvne : v0 ≠ v1 := by decide
    refine ⟨{v0, v1}, ?_, by rw [Finset.card_pair hvne]⟩
    intro u v huv
    have hu : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by
      have := u.2; simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at this
      exact this
    have hv : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 := by
      have := v.2; simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at this
      exact this
    have hne : u.1 ≠ v.1 := fun h ↦ huv.ne (Subtype.ext h)
    rcases hu with h0 | h1 | h2
    · left; simp [v0, Subtype.ext_iff, h0]
    · left; simp [v1, Subtype.ext_iff, h1]
    · rcases hv with h0 | h1 | h2'
      · right; simp [v0, Subtype.ext_iff, h0]
      · right; simp [v1, Subtype.ext_iff, h1]
      · exact absurd (h2.trans h2'.symm) hne
  · rw [mem_balancedVertexCover_iff, hcard3]
    rintro ⟨S, hSV, hcov, hcard⟩
    have hsub : S ⊆ {0, 1, 2} := fun v hv ↦ by
      have := hSV v hv
      simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false] at this
      simpa using this
    have hsdiff : 1 < ({0, 1, 2} \ S).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have h3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hsdiff
    rw [Finset.mem_sdiff] at hu hv
    have huV : u ∈ graphK3.vertices := by
      simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false]; simpa using hu.1
    have hvV : v ∈ graphK3.vertices := by
      simp only [graphK3, List.mem_cons, List.not_mem_nil, or_false]; simpa using hv.1
    have hadj : graphK3.toSimpleGraph.Adj u v := by
      rw [Graph.toSimpleGraph_adj]
      refine ⟨huv, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu.1 with rfl | rfl | rfl <;> rcases hv.1 with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | decide
    exact (hcov u huV v hvV hadj).elim hu.2 hv.2

/-! ### Polynomial-time computability of `reduceGraphToEF1PO` and Theorem 3 -/

private lemma encWeightedCoverageSpec_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List ℕ} {c : γ → List (List ℕ)}
    (hw : ComputableInPolyTime w encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x ↦ WeightedCoverageSpec.mk (w x) (c x)) encIn
      encWeightedCoverageSpec :=
  ComputableInPolyTime.of_enc_eq (hw.prod hc) fun _ ↦ rfl

private lemma encThreeAgentCoverageInstance_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {a0 a1 a2 : γ → WeightedCoverageSpec}
    (hm : ComputableInPolyTime m encIn encNat)
    (h0 : ComputableInPolyTime a0 encIn encWeightedCoverageSpec)
    (h1 : ComputableInPolyTime a1 encIn encWeightedCoverageSpec)
    (h2 : ComputableInPolyTime a2 encIn encWeightedCoverageSpec) :
    ComputableInPolyTime (fun x ↦ ThreeAgentCoverageInstance.mk (m x) (a0 x) (a1 x) (a2 x))
      encIn encThreeAgentCoverageInstance :=
  ComputableInPolyTime.of_enc_eq (hm.prod (h0.prod (h1.prod h2))) fun _ ↦ rfl

/-- `reduceGraphToEF1PO` is computable in polynomial time. -/
theorem computableInPolyTime_reduceGraphToEF1PO :
    ComputableInPolyTime reduceGraphToEF1PO encGraph encThreeAgentCoverageInstance := by
  unfold reduceGraphToEF1PO
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hE : ComputableInPolyTime simpleEdgePairs encGraph (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_simpleEdgePairs_unary
  have hmE : ComputableInPolyTime (fun G : Graph ↦ (simpleEdgePairs G).length) encGraph encUnary :=
    (length_list (encPair encUnary encUnary)).comp hE
  have hmE_bin : ComputableInPolyTime (fun G : Graph ↦ (simpleEdgePairs G).length)
      encGraph encNat := unary_to_binary.comp hmE
  have hnumGoods : ComputableInPolyTime (fun G : Graph ↦ 6 + G.distinctVertices.length)
      encGraph encNat := unary_to_binary.comp (unary_add' (const 6) hn)
  have hw0 : ComputableInPolyTime
      (fun G : Graph ↦ List.replicate 7 (simpleEdgePairs G).length ++
        List.replicate (simpleEdgePairs G).length 1)
      encGraph (encList encNat) :=
    (listAppend encNat).comp
      ((replicate (const 7) hmE_bin).prod (replicate hmE (const 1)))
  have hEzip : ComputableInPolyTime (fun G : Graph ↦ (simpleEdgePairs G).zipIdx)
      encGraph (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    (zipIdx (encPair encUnary encUnary)).comp hE
  have hPcov0 : ComputableInPolyTime
      (fun G : Graph ↦
        (List.range G.distinctVertices.length).map fun i ↦
          (((simpleEdgePairs G).zipIdx).filter fun p ↦
            decide (p.1.1 = i) || decide (p.1.2 = i)).map fun p ↦ 7 + p.2)
      encGraph (encList (encList encNat)) := by
    refine mapWithInput (range.comp hn) ?_
    have hzip1 : ComputableInPolyTime
        (fun q : Graph × ℕ ↦ (simpleEdgePairs q.1).zipIdx)
        (encPair encGraph encUnary) (encList (encPair (encPair encUnary encUnary) encUnary)) :=
      hEzip.comp (fst encGraph encUnary)
    have hfilt : ComputableInPolyTime
        (fun q : Graph × ℕ ↦
          ((simpleEdgePairs q.1).zipIdx).filter fun p ↦
            decide (p.1.1 = q.2) || decide (p.1.2 = q.2))
        (encPair encGraph encUnary) (encList (encPair (encPair encUnary encUnary) encUnary)) := by
      refine filterWithInput hzip1 ?_
      have hp11 : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.2.1.1)
          (encPair (encPair encGraph encUnary) (encPair (encPair encUnary encUnary) encUnary))
          encUnary :=
        (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp (snd _ _))
      have hp12 : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.2.1.2)
          (encPair (encPair encGraph encUnary) (encPair (encPair encUnary encUnary) encUnary))
          encUnary :=
        (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp (snd _ _))
      have hi : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.1.2)
          (encPair (encPair encGraph encUnary) (encPair (encPair encUnary encUnary) encUnary))
          encUnary :=
        (snd encGraph encUnary).comp (fst _ _)
      have heq1 : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) ↦ decide (r.2.1.1 = r.1.2))
          (encPair (encPair encGraph encUnary) (encPair (encPair encUnary encUnary) encUnary))
          encBool := (unary_beq hp11 hi).of_enc_eq fun _ ↦
            congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      have heq2 : ComputableInPolyTime
          (fun r : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) ↦ decide (r.2.1.2 = r.1.2))
          (encPair (encPair encGraph encUnary) (encPair (encPair encUnary encUnary) encUnary))
          encBool := (unary_beq hp12 hi).of_enc_eq fun _ ↦
            congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      exact bool_or.comp (heq1.prod heq2)
    refine mapWithInput hfilt ?_
    have hp2 : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ((ℕ × ℕ) × ℕ) ↦ r.2.2)
        (encPair (encPair encGraph encUnary) (encPair (encPair encUnary encUnary) encUnary))
        encUnary :=
      (snd (encPair encUnary encUnary) encUnary).comp (snd _ _)
    exact unary_to_binary.comp (unary_add' (const 7) hp2)
  have hc0 : ComputableInPolyTime
      (fun G : Graph ↦
        tableCoverList0 ++
          (List.range G.distinctVertices.length).map fun i ↦
            (((simpleEdgePairs G).zipIdx).filter fun p ↦
              decide (p.1.1 = i) || decide (p.1.2 = i)).map fun p ↦ 7 + p.2)
      encGraph (encList (encList encNat)) :=
    (listAppend (encList encNat)).comp ((const tableCoverList0).prod hPcov0)
  have ha0 : ComputableInPolyTime
      (fun G : Graph ↦
        WeightedCoverageSpec.mk
          (List.replicate 7 (simpleEdgePairs G).length ++
            List.replicate (simpleEdgePairs G).length 1)
          (tableCoverList0 ++
            (List.range G.distinctVertices.length).map fun i ↦
              (((simpleEdgePairs G).zipIdx).filter fun p ↦
                decide (p.1.1 = i) || decide (p.1.2 = i)).map fun p ↦ 7 + p.2))
      encGraph encWeightedCoverageSpec :=
    encWeightedCoverageSpec_mk_polyTime hw0 hc0
  have hw1 : ComputableInPolyTime (fun G : Graph ↦ List.replicate 7 (simpleEdgePairs G).length)
      encGraph (encList encNat) := replicate (const 7) hmE_bin
  have hc1 : ComputableInPolyTime
      (fun G : Graph ↦ tableCoverList1 ++ List.replicate G.distinctVertices.length [])
      encGraph (encList (encList encNat)) :=
    (listAppend (encList encNat)).comp ((const tableCoverList1).prod (replicate hn (const [])))
  have ha1 : ComputableInPolyTime
      (fun G : Graph ↦
        WeightedCoverageSpec.mk (List.replicate 7 (simpleEdgePairs G).length)
          (tableCoverList1 ++ List.replicate G.distinctVertices.length []))
      encGraph encWeightedCoverageSpec :=
    encWeightedCoverageSpec_mk_polyTime hw1 hc1
  have hw2 : ComputableInPolyTime (fun G : Graph ↦ List.replicate G.distinctVertices.length 1)
      encGraph (encList encNat) := replicate hn (const 1)
  have hPcov2 : ComputableInPolyTime
      (fun G : Graph ↦ (List.range G.distinctVertices.length).map fun i ↦ [i])
      encGraph (encList (encList encNat)) := by
    refine mapWithInput (range.comp hn) ?_
    exact (cons encNat).comp ((unary_to_binary.comp (snd encGraph encUnary)).prod (const []))
  have hc2 : ComputableInPolyTime
      (fun G : Graph ↦ emptyCoverList6 ++ (List.range G.distinctVertices.length).map fun i ↦ [i])
      encGraph (encList (encList encNat)) :=
    (listAppend (encList encNat)).comp ((const emptyCoverList6).prod hPcov2)
  have ha2 : ComputableInPolyTime
      (fun G : Graph ↦
        WeightedCoverageSpec.mk (List.replicate G.distinctVertices.length 1)
          (emptyCoverList6 ++ (List.range G.distinctVertices.length).map fun i ↦ [i]))
      encGraph encWeightedCoverageSpec :=
    encWeightedCoverageSpec_mk_polyTime hw2 hc2
  exact encThreeAgentCoverageInstance_mk_polyTime hnumGoods ha0 ha1 ha2

/-- Polynomial-time reduction from `VertexCover` to `ExistEF1PO3`, obtained by composing
`vcToEvenBVC` (which always outputs even-order graphs) with `reduceGraphToEF1PO`. -/
theorem polyTimeReducible_vertexCover_existEF1PO3 :
    PolyTimeReducible encVertexCoverInstance encThreeAgentCoverageInstance
      VertexCover ExistEF1PO3 := by
  refine ⟨fun x ↦ reduceGraphToEF1PO (vcToEvenBVC x),
    computableInPolyTime_reduceGraphToEF1PO.comp computableInPolyTime_vcToEvenBVC, fun x ↦ ?_⟩
  rw [reduceGraphToEF1PO_mem_iff_of_even (vcToEvenBVC_even_card x),
    vcToEvenBVC_mem_balancedVertexCover_iff]

/-- **Theorem 3 (`thm:hardness`, `main.tex:307-309`)**: given a fair division instance with three
agents and an arbitrary number of items where agents have weighted coverage (hence normalized
monotone submodular) valuations, determining whether the instance admits an `EF1 + PO` allocation
is `NP`-hard. -/
theorem existEF1PO3_npHard : NPHard encThreeAgentCoverageInstance ExistEF1PO3 :=
  VertexCover_npHard.trans polyTimeReducible_vertexCover_existEF1PO3

/-! ### Non-vacuity witnesses for `ExistEF1PO3` -/

/-- Complete graph `K₂` on `{0, 1}` (a single edge, vertex cover `{0}` of size `1 = 2 / 2`). -/
@[expose] def graphK2 : Graph where
  vertices := [0, 1]
  edges := [(0, 1)]

/-- Non-vacuity witness for `ExistEF1PO3`: `reduceGraphToEF1PO graphK2` is a YES-instance
(with `8` goods and `3` agents), while `reduceGraphToEF1PO graphK4` is a NO-instance
(with `10` goods and `3` agents). -/
theorem existEF1PO3_nontrivial :
    reduceGraphToEF1PO graphK2 ∈ ExistEF1PO3 ∧ reduceGraphToEF1PO graphK4 ∉ ExistEF1PO3 := by
  constructor
  · apply claim_forward
    rw [mem_balancedVertexCover_iff]
    refine ⟨{0}, by decide, ?_, by decide⟩
    intro u hu v hv huv
    rw [Graph.toSimpleGraph_adj] at huv
    simp only [graphK2, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv.1
    · exact Or.inl (Finset.mem_singleton_self 0)
    · exact Or.inr (Finset.mem_singleton_self 0)
    · exact absurd rfl huv.1
  · intro hmem
    have hev : Even graphK4.vertices.toFinset.card := by rw [graphK4_card]; exact ⟨2, rfl⟩
    exact graphK4_not_mem_balancedVertexCover (claim_reverse_of_even hev hmem)

end Papers.arxiv_2607_18220
