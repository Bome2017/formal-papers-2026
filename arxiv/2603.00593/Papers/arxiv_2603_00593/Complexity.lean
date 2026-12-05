module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András London, "Edge partitions into
   induced-$2K_2$-free bipartite graphs", arXiv:2603.00593 (v1),
   https://arxiv.org/abs/2603.00593v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00593.Basic
public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.Bipartite
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Computational Complexity of Ferrers $k$-Partition and Chain Graph Recognition

Formalizes Section 9.1 of András London,
*Edge partitions into induced-$2K_2$-free bipartite graphs* (`arXiv:2603.00593v1`), strictly inside
`namespace Papers.arxiv_2603_00593` and under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Decision languages and encodings (Problem 22, `prob:ferrers-k-partition`, and $k = 1$
  recognition)**:
  `ferrersKPartitionLanguage`, `ferrersKPartitionLanguage_def`,
  `mem_ferrersKPartitionLanguage_iff`, `mem_ferrersKPartitionLanguage_iff_le`,
  `encodeFerrersKPartitionBinary`, `encodeFerrersKPartitionBinary_def`,
  `chainGraphFinGraphLanguage`, `chainGraphFinGraphLanguage_def`,
  `mem_chainGraphFinGraphLanguage_iff`, `pair_one_mem_ferrersKPartitionLanguage_iff`.
- **Complexity upper bounds (`prop:fp-in-NP` in unary and binary `k`, and $k = 1$ in
  $\mathrm{P}$)**:
  `ferrersKPartitionLanguage_inNP`, `ferrersKPartitionLanguage_binary_inNP`,
  `chainGraphFinGraphLanguage_inP`.
- **Non-vacuity witnesses**: `yesWitnessFerrersKPartition`, `noWitnessFerrersKPartition`,
  `nonBipartiteWitnessFerrersKPartition`, `yesWitnessFerrersKPartition_mem`,
  `noWitnessFerrersKPartition_isBipartite`, `noWitnessFerrersKPartition_not_mem`,
  `nonBipartiteWitnessFerrersKPartition_not_mem`,
  `pathGraphFive_two_mem_ferrersKPartitionLanguage`,
  `exists_mem_and_not_mem_ferrersKPartitionLanguage`,
  `exists_mem_and_not_mem_chainGraphFinGraphLanguage`.

## Source correspondence

- `2K2free_LA_ars_revised_v2__1_.tex`:
  Section 9.1 (`prob:ferrers-k-partition`, `prop:fp-in-NP`, and $k = 1$ chain graph recognition).

## Formalization notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_00593

open Computability SimpleGraph

/-! ### 1. Decision Languages (`prob:ferrers-k-partition` and $k = 1$ Recognition) -/

/-- The **Ferrers-$k$-Partition** decision language over
`Computability.IndependentSetInstance = SimpleGraph.FinGraph × ℕ`, consisting of all pairs
`(⟨n, G⟩, k)` where `G` is bipartite, `1 ≤ k`, and `G` admits an edge partition into `k`
chain (Ferrers) spanning subgraphs. -/
def ferrersKPartitionLanguage : Set IndependentSetInstance :=
  {I | I.1.2.IsBipartite ∧ 1 ≤ I.2 ∧ HasFerrersPartition I.1.2 I.2}

/-- Definitional expansion of `ferrersKPartitionLanguage`. -/
lemma ferrersKPartitionLanguage_def :
    ferrersKPartitionLanguage =
      {I : IndependentSetInstance | I.1.2.IsBipartite ∧ 1 ≤ I.2 ∧ HasFerrersPartition I.1.2 I.2} :=
  rfl

/-- Membership characterization of `ferrersKPartitionLanguage`. -/
@[simp, grind =]
lemma mem_ferrersKPartitionLanguage_iff {I : IndependentSetInstance} :
    I ∈ ferrersKPartitionLanguage ↔
      I.1.2.IsBipartite ∧ 1 ≤ I.2 ∧ HasFerrersPartition I.1.2 I.2 :=
  Iff.rfl

/-- Characterization of `ferrersKPartitionLanguage` via `ferrersPartitionNum`: `(G, k)` belongs to
`ferrersKPartitionLanguage` if and only if `G` is bipartite and `fp(G) ≤ k`. -/
theorem mem_ferrersKPartitionLanguage_iff_le (I : IndependentSetInstance) :
    I ∈ ferrersKPartitionLanguage ↔ I.1.2.IsBipartite ∧ ferrersPartitionNum I.1.2 ≤ I.2 := by
  constructor
  · rintro ⟨hbip, _, hpart⟩
    exact ⟨hbip, ferrersPartitionNum_le_iff.mpr hpart⟩
  · rintro ⟨hbip, hle⟩
    exact ⟨hbip, (ferrersPartitionNum_pos I.1.2).trans hle, ferrersPartitionNum_le_iff.mp hle⟩

/-- Standard binary-parameter encoding of `Ferrers-k-Partition` instances `(G, k)`:
row-major adjacency matrix of `G` paired with the binary representation of `k`. -/
noncomputable def encodeFerrersKPartitionBinary :
    IndependentSetInstance → List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat

/-- Definitional expansion of `encodeFerrersKPartitionBinary`. -/
lemma encodeFerrersKPartitionBinary_def (I : IndependentSetInstance) :
    encodeFerrersKPartitionBinary I =
      encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat I :=
  rfl

/-- The chain (Ferrers) graph recognition language over `SimpleGraph.FinGraph`: finite simple graphs
`⟨n, G⟩` satisfying `G.IsChainGraph`. -/
def chainGraphFinGraphLanguage : Set SimpleGraph.FinGraph :=
  {G | G.2.IsChainGraph}

/-- Definitional expansion of `chainGraphFinGraphLanguage`. -/
lemma chainGraphFinGraphLanguage_def :
    chainGraphFinGraphLanguage = {G : SimpleGraph.FinGraph | G.2.IsChainGraph} :=
  rfl

/-- Membership characterization of `chainGraphFinGraphLanguage`. -/
@[simp, grind =]
lemma mem_chainGraphFinGraphLanguage_iff {G : SimpleGraph.FinGraph} :
    G ∈ chainGraphFinGraphLanguage ↔ G.2.IsChainGraph :=
  Iff.rfl

/-- Specialization at `k = 1`: **Ferrers-$k$-Partition** with `k = 1` coincides with chain
(Ferrers) graph recognition. -/
theorem pair_one_mem_ferrersKPartitionLanguage_iff (G : SimpleGraph.FinGraph) :
    (G, 1) ∈ ferrersKPartitionLanguage ↔ G ∈ chainGraphFinGraphLanguage := by
  rw [mem_ferrersKPartitionLanguage_iff_le, mem_chainGraphFinGraphLanguage_iff]
  constructor
  · rintro ⟨_, hle⟩
    exact ferrersPartitionNum_eq_one_iff.mp (le_antisymm hle (ferrersPartitionNum_pos G.2))
  · intro hch
    exact ⟨hch.isBipartite, (ferrersPartitionNum_eq_one_iff.mpr hch).le⟩

/-! ### 2. Local Polynomial-Time Combinators and Bit-Indexing Helpers -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma getElem?_flatMap_const {γ δ : Type*} {f : γ → List δ} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List γ) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private noncomputable def adjBit (G : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false

private lemma adjBit_eq_true_iff (G : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < G.1)
    (hv : v < G.1) : adjBit G u v = true ↔ G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  have hbit : (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false =
      decide (G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
    rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
    rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ u v hv]
    simp [hu, hv]
  rw [adjBit, hbit, decide_eq_true_eq]

private def partBit (n : ℕ) (w : List Bool) (i u v : ℕ) : Bool :=
  w.getD (i * (n * n) + u * n + v) false

private lemma padjBit {fG : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hG : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fG)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ adjBit (fG x) (fu x) (fv x)) := by
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (fG x).1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  exact pgetD (hG.comp hbits0) (padd (pmul hu hn) hv)

private lemma ppartBit {fn fi fu fv : α → ℕ} {fw : α → List Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) fw)
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ partBit (fn x) (fw x) (fi x) (fu x) (fv x)) :=
  pgetD hw (padd (padd (pmul hi (pmul hn hn)) (pmul hu hn)) hv)

private def twoK2FreeCheck (n : ℕ) (adj : ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun a ↦
    (List.range n).all fun b ↦
      (List.range n).all fun c ↦
        (List.range n).all fun d ↦
          !(adj a b && adj c d && !(adj a c) && !(adj a d) && !(adj b c) && !(adj b d))

private lemma twoK2FreeCheck_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v : Fin n, adj u.1 v.1 = true ↔ G.Adj u v) :
    twoK2FreeCheck n adj = true ↔ IsEmpty (twoK2Graph ↪g G) := by
  simp only [twoK2FreeCheck, List.all_eq_true, List.mem_range]
  constructor
  · intro h
    refine ⟨fun f ↦ ?_⟩
    let a : Fin n := f (.inl 0)
    let b : Fin n := f (.inl 1)
    let c : Fin n := f (.inr 0)
    let d : Fin n := f (.inr 1)
    have hab : adj a.1 b.1 = true :=
      (hadj a b).mpr (f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1)))
    have hcd : adj c.1 d.1 = true :=
      (hadj c d).mpr (f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1)))
    have hac : adj a.1 c.1 = false := Bool.eq_false_iff.mpr fun ht ↦
      (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 0)) (f.map_adj_iff.mp ((hadj a c).mp ht))
    have had : adj a.1 d.1 = false := Bool.eq_false_iff.mpr fun ht ↦
      (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 1)) (f.map_adj_iff.mp ((hadj a d).mp ht))
    have hbc : adj b.1 c.1 = false := Bool.eq_false_iff.mpr fun ht ↦
      (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 0)) (f.map_adj_iff.mp ((hadj b c).mp ht))
    have hbd : adj b.1 d.1 = false := Bool.eq_false_iff.mpr fun ht ↦
      (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 1)) (f.map_adj_iff.mp ((hadj b d).mp ht))
    have hspec := h a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2
    simp [hab, hcd, hac, had, hbc, hbd] at hspec
  · intro hempty a ha b hb c hc d hd
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro htrue
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at htrue
    obtain ⟨⟨⟨⟨⟨hab, hcd⟩, hac⟩, had⟩, hbc⟩, hbd⟩ := htrue
    have h01 : G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := (hadj ⟨a, ha⟩ ⟨b, hb⟩).mp hab
    have h23 : G.Adj ⟨c, hc⟩ ⟨d, hd⟩ := (hadj ⟨c, hc⟩ ⟨d, hd⟩).mp hcd
    have h02 : ¬ G.Adj ⟨a, ha⟩ ⟨c, hc⟩ := fun h ↦
      Bool.noConfusion (hac.symm.trans ((hadj ⟨a, ha⟩ ⟨c, hc⟩).mpr h))
    have h03 : ¬ G.Adj ⟨a, ha⟩ ⟨d, hd⟩ := fun h ↦
      Bool.noConfusion (had.symm.trans ((hadj ⟨a, ha⟩ ⟨d, hd⟩).mpr h))
    have h12 : ¬ G.Adj ⟨b, hb⟩ ⟨c, hc⟩ := fun h ↦
      Bool.noConfusion (hbc.symm.trans ((hadj ⟨b, hb⟩ ⟨c, hc⟩).mpr h))
    have h13 : ¬ G.Adj ⟨b, hb⟩ ⟨d, hd⟩ := fun h ↦
      Bool.noConfusion (hbd.symm.trans ((hadj ⟨b, hb⟩ ⟨d, hd⟩).mpr h))
    exact hempty.false (twoK2GraphEmbedding h01 h23 h02 h03 h12 h13)

private lemma computableInPolyTime_twoK2FreeCheck [Finite αΓ]
    {fn : α → ℕ} {fadj : (α × ℕ) × ℕ → Bool}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool fadj) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ twoK2FreeCheck (fn x) (fun u v ↦ fadj ((x, u), v))) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  have hx : ComputableInPolyTime enc4 ea (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have ha : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hb : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hc : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hd : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.2) := psnd
  have hab := ((hx.prodMk ha).prodMk hb).comp hadj
  have hcd := ((hx.prodMk hc).prodMk hd).comp hadj
  have hac := ((hx.prodMk ha).prodMk hc).comp hadj
  have had := ((hx.prodMk ha).prodMk hd).comp hadj
  have hbc := ((hx.prodMk hb).prodMk hc).comp hadj
  have hbd := ((hx.prodMk hb).prodMk hd).comp hadj
  have hbody := (((((hab.and hcd).and hac.not).and had.not).and hbc.not).and hbd.not).not
  have h3 := (((pfst.comp pfst).comp pfst).comp hn).forall_lt hbody
  have h2 := ((pfst.comp pfst).comp hn).forall_lt h3
  have h1 := (pfst.comp hn).forall_lt h2
  exact (hn.forall_lt h1).of_eq fun _ ↦ rfl

end LocalCombinators

/-! ### 3. $\mathrm{NP}$ Membership of `ferrersKPartitionLanguage` (`prop:fp-in-NP`) -/

section InNPProof

private def twoK2FreePartitionLanguage : Set IndependentSetInstance :=
  {I | 1 ≤ I.2 ∧ ∃ H : Fin I.2 → SimpleGraph (Fin I.1.1),
    (∀ i, H i ≤ I.1.2) ∧ (∀ i, IsEmpty (twoK2Graph ↪g H i)) ∧
      Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧ (⨆ i, H i) = I.1.2}

private lemma ferrersKPartitionLanguage_eq_inter :
    ferrersKPartitionLanguage =
      twoK2FreePartitionLanguage ∩ {I : IndependentSetInstance | I.1.2.IsBipartite} := by
  ext I
  simp only [mem_ferrersKPartitionLanguage_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    twoK2FreePartitionLanguage, hasFerrersPartition_def]
  constructor
  · rintro ⟨hbip, hk, _, H, hle, hchain, hdisj, hsup⟩
    exact ⟨⟨hk, H, hle, fun i ↦ (hchain i).isEmpty_twoK2Graph_embedding, hdisj, hsup⟩, hbip⟩
  · rintro ⟨⟨hk, H, hle, h2k2, hdisj, hsup⟩, hbip⟩
    refine ⟨hbip, hk, hk, H, hle, fun i ↦ ?_, hdisj, hsup⟩
    have hbip_i : (H i).IsBipartite := by
      obtain ⟨c⟩ := hbip
      exact ⟨c.comp (SimpleGraph.Hom.ofLE (hle i))⟩
    exact isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.mpr ⟨hbip_i, h2k2 i⟩

private noncomputable def chkSymmSub (I : IndependentSetInstance) (w : List Bool) : Bool :=
  (List.range I.2).all fun i ↦
    (List.range I.1.1).all fun u ↦
      (List.range I.1.1).all fun v ↦
        (partBit I.1.1 w i u v == partBit I.1.1 w i v u) &&
          (!(partBit I.1.1 w i u v) || adjBit I.1 u v)

private noncomputable def chkCov (I : IndependentSetInstance) (w : List Bool) : Bool :=
  (List.range I.1.1).all fun u ↦
    (List.range I.1.1).all fun v ↦
      !(adjBit I.1 u v) || (List.range I.2).any fun i ↦ partBit I.1.1 w i u v

private def chkDisj (I : IndependentSetInstance) (w : List Bool) : Bool :=
  (List.range I.2).all fun i ↦
    (List.range I.2).all fun j ↦
      (List.range I.1.1).all fun u ↦
        (List.range I.1.1).all fun v ↦
          decide (i = j) || !(partBit I.1.1 w i u v && partBit I.1.1 w j u v)

private def chkTwoK2 (I : IndependentSetInstance) (w : List Bool) : Bool :=
  (List.range I.2).all fun i ↦ twoK2FreeCheck I.1.1 (partBit I.1.1 w i)

private noncomputable def twoK2FreePartitionVerifier
    (p : IndependentSetInstance × List Bool) : Bool :=
  decide (1 ≤ p.1.2) && chkSymmSub p.1 p.2 && chkCov p.1 p.2 &&
    chkDisj p.1 p.2 && chkTwoK2 p.1 p.2

private noncomputable abbrev encPart :=
  encodeProdList encodeIndependentSet (id : List Bool → List Bool)

private lemma pPartG :
    ComputableInPolyTime encPart SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) :=
  pfst.comp computableInPolyTime_graph_independentSet

private lemma pPartN : ComputableInPolyTime encPart unaryUnit (fun p ↦ p.1.1.1) :=
  pfst.comp computableInPolyTime_numVertices_independentSet

private lemma pPartK : ComputableInPolyTime encPart unaryUnit (fun p ↦ p.1.2) :=
  pfst.comp computableInPolyTime_target_independentSet

private lemma pPartW :
    ComputableInPolyTime encPart (id : List Bool → List Bool) (fun p ↦ p.2) :=
  psnd

private lemma computableInPolyTime_chkSymmSub :
    ComputableInPolyTime encPart encodeBool
      (fun p : IndependentSetInstance × List Bool ↦ chkSymmSub p.1 p.2) := by
  let enc3 := encodeProdList (encodeProdList (encodeProdList encPart unaryUnit) unaryUnit) unaryUnit
  have hp3 : ComputableInPolyTime enc3 encPart (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hi3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hu3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
  have hpuv := ppartBit (hp3.comp pPartN) (hp3.comp pPartW) hi3 hu3 hv3
  have hpvu := ppartBit (hp3.comp pPartN) (hp3.comp pPartW) hi3 hv3 hu3
  have hadj := padjBit (hp3.comp pPartG) hu3 hv3
  have hbody := (hpuv.beq_bool hpvu).and (hpuv.not.or hadj)
  have h2 := ((pfst.comp pfst).comp pPartN).forall_lt hbody
  have h1 := (pfst.comp pPartN).forall_lt h2
  exact (pPartK.forall_lt h1).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_chkCov :
    ComputableInPolyTime encPart encodeBool
      (fun p : IndependentSetInstance × List Bool ↦ chkCov p.1 p.2) := by
  let enc2 := encodeProdList (encodeProdList encPart unaryUnit) unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hp2 : ComputableInPolyTime enc2 encPart (fun q ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hp3 : ComputableInPolyTime enc3 encPart (fun q ↦ q.1.1.1) := pfst.comp hp2
  have hu3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := pfst.comp hu2
  have hv3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp hv2
  have hi3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
  have hex := (hp2.comp pPartK).exists_lt (ppartBit (hp3.comp pPartN) (hp3.comp pPartW) hi3 hu3 hv3)
  have hadj := padjBit (hp2.comp pPartG) hu2 hv2
  have h1 := (pfst.comp pPartN).forall_lt (hadj.not.or hex)
  exact (pPartN.forall_lt h1).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_chkDisj :
    ComputableInPolyTime encPart encodeBool
      (fun p : IndependentSetInstance × List Bool ↦ chkDisj p.1 p.2) := by
  let enc4 := encodeProdList
    (encodeProdList (encodeProdList (encodeProdList encPart unaryUnit) unaryUnit) unaryUnit)
    unaryUnit
  have hp4 : ComputableInPolyTime enc4 encPart (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hi4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hj4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hu4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv4 : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.2) := psnd
  have hpi := ppartBit (hp4.comp pPartN) (hp4.comp pPartW) hi4 hu4 hv4
  have hpj := ppartBit (hp4.comp pPartN) (hp4.comp pPartW) hj4 hu4 hv4
  have hbody := (peq hi4 hj4).or (hpi.and hpj).not
  have h3 := (((pfst.comp pfst).comp pfst).comp pPartN).forall_lt hbody
  have h2 := ((pfst.comp pfst).comp pPartN).forall_lt h3
  have h1 := (pfst.comp pPartK).forall_lt h2
  exact (pPartK.forall_lt h1).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_chkTwoK2 :
    ComputableInPolyTime encPart encodeBool
      (fun p : IndependentSetInstance × List Bool ↦ chkTwoK2 p.1 p.2) := by
  let enc1 := encodeProdList encPart unaryUnit
  let enc3 := encodeProdList (encodeProdList enc1 unaryUnit) unaryUnit
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp pPartN
  have hp3 : ComputableInPolyTime enc3 encPart (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hi3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hu3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
  have hadj3 := ppartBit (hp3.comp pPartN) (hp3.comp pPartW) hi3 hu3 hv3
  have hpart := computableInPolyTime_twoK2FreeCheck hn1 hadj3
  exact (pPartK.forall_lt hpart).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_twoK2FreePartitionVerifier :
    ComputableInPolyTime encPart encodeBool twoK2FreePartitionVerifier := by
  have hpos := ple (pconst (ea := encPart) 1) pPartK
  exact ((((hpos.and computableInPolyTime_chkSymmSub).and
    computableInPolyTime_chkCov).and computableInPolyTime_chkDisj).and
    computableInPolyTime_chkTwoK2).of_eq fun _ ↦ rfl

private lemma twoK2FreePartitionLanguage_inNP :
    InNP encodeIndependentSet twoK2FreePartitionLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, twoK2FreePartitionVerifier,
    computableInPolyTime_twoK2FreePartitionVerifier, fun I ↦ ?_⟩
  constructor
  · rintro ⟨hk, H, hle, h2k2, hdisj, hsup⟩
    classical
    let mat : Fin I.2 → List Bool := fun i ↦
      (List.finRange I.1.1).flatMap fun u ↦
        (List.finRange I.1.1).map fun v ↦ decide ((H i).Adj u v)
    have hmat_len : ∀ i : Fin I.2, (mat i).length = I.1.1 * I.1.1 := fun i ↦ by
      simp [mat, List.length_flatMap, List.sum_replicate, smul_eq_mul]
    let w : List Bool := (List.finRange I.2).flatMap mat
    have hw_len : w.length = I.2 * (I.1.1 * I.1.1) := by
      simp [w, List.length_flatMap, hmat_len, List.sum_replicate, smul_eq_mul]
    have hle_len : w.length ≤ (Polynomial.X ^ 2).eval (encodeIndependentSet I).length := by
      rw [hw_len, Polynomial.eval_pow, Polynomial.eval_X, length_encodeIndependentSet, sq]
      exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have hw_bit : ∀ (i : Fin I.2) (u v : Fin I.1.1),
        partBit I.1.1 w i.1 u.1 v.1 = decide ((H i).Adj u v) := fun i u v ↦ by
      have huv_lt : u.1 * I.1.1 + v.1 < I.1.1 * I.1.1 := by nlinarith [u.2, v.2]
      rw [partBit, Nat.add_assoc, List.getD_eq_getElem?_getD]
      rw [getElem?_flatMap_const (m := I.1.1 * I.1.1) hmat_len _ i.1 (u.1 * I.1.1 + v.1) huv_lt]
      rw [List.getElem?_eq_getElem (by simp [i.2]), List.getElem_finRange]
      dsimp only [Option.bind_some, mat]
      rw [getElem?_flatMap_const (m := I.1.1) (fun _ ↦ by simp) _ u.1 v.1 v.2]
      simp [u.2, v.2]
    have hw_iff : ∀ (i : Fin I.2) (u v : Fin I.1.1),
        partBit I.1.1 w i.1 u.1 v.1 = true ↔ (H i).Adj u v := fun i u v ↦ by
      rw [hw_bit i u v, decide_eq_true_eq]
    refine ⟨w, hle_len, ?_⟩
    simp only [twoK2FreePartitionVerifier, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hk, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [chkSymmSub, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        Bool.or_eq_true, Bool.not_eq_true']
      intro i hi u hu v hv
      refine ⟨?_, ?_⟩
      · rw [hw_bit ⟨i, hi⟩ ⟨u, hu⟩ ⟨v, hv⟩, hw_bit ⟨i, hi⟩ ⟨v, hv⟩ ⟨u, hu⟩]
        exact decide_eq_decide.mpr ((H ⟨i, hi⟩).adj_comm ⟨u, hu⟩ ⟨v, hv⟩)
      · by_cases hbit : partBit I.1.1 w i u v = true
        · right
          exact (adjBit_eq_true_iff I.1 hu hv).mpr
            (hle ⟨i, hi⟩ ((hw_iff ⟨i, hi⟩ ⟨u, hu⟩ ⟨v, hv⟩).mp hbit))
        · left
          exact Bool.eq_false_iff.mpr hbit
    · simp only [chkCov, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_true]
      intro u hu v hv
      by_cases hadj : adjBit I.1 u v = true
      · right
        have huv : I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := (adjBit_eq_true_iff I.1 hu hv).mp hadj
        rw [← hsup, iSup_adj] at huv
        obtain ⟨i, hi⟩ := huv
        exact ⟨i.1, i.2, (hw_iff i ⟨u, hu⟩ ⟨v, hv⟩).mpr hi⟩
      · left
        exact Bool.eq_false_iff.mpr hadj
    · simp only [chkDisj, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro i hi j hj u hu v hv
      by_cases hij : i = j
      · exact Or.inl hij
      · right
        by_cases h1 : partBit I.1.1 w i u v = true
        · right
          refine Bool.eq_false_iff.mpr fun h2 ↦ ?_
          have hne : (⟨i, hi⟩ : Fin I.2) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
          have hd := Set.disjoint_left.mp (hdisj hne)
          exact hd (a := s(⟨u, hu⟩, ⟨v, hv⟩))
            ((hw_iff ⟨i, hi⟩ ⟨u, hu⟩ ⟨v, hv⟩).mp h1)
            ((hw_iff ⟨j, hj⟩ ⟨u, hu⟩ ⟨v, hv⟩).mp h2)
        · exact Or.inl (Bool.eq_false_iff.mpr h1)
    · simp only [chkTwoK2, List.all_eq_true, List.mem_range]
      intro i hi
      exact (twoK2FreeCheck_eq_true_iff (H ⟨i, hi⟩) (partBit I.1.1 w i) (hw_iff ⟨i, hi⟩)).mpr
        (h2k2 ⟨i, hi⟩)
  · rintro ⟨w, _, hV⟩
    simp only [twoK2FreePartitionVerifier, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨⟨hk, hsymmSub⟩, hcov⟩, hdisj⟩, h2k2⟩ := hV
    simp only [chkSymmSub, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at hsymmSub
    simp only [chkCov, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hcov
    simp only [chkDisj, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff] at hdisj
    simp only [chkTwoK2, List.all_eq_true, List.mem_range] at h2k2
    have hsub : ∀ (i : Fin I.2) (u v : Fin I.1.1),
        partBit I.1.1 w i.1 u.1 v.1 = true → I.1.2.Adj u v := fun i u v hbit ↦ by
      rcases (hsymmSub i.1 i.2 u.1 u.2 v.1 v.2).2 with hfalse | hadj
      · exact Bool.noConfusion (hfalse.symm.trans hbit)
      · exact (adjBit_eq_true_iff I.1 u.2 v.2).mp hadj
    let H : Fin I.2 → SimpleGraph (Fin I.1.1) := fun i ↦
      { Adj := fun u v ↦ partBit I.1.1 w i.1 u.1 v.1 = true
        symm := ⟨fun u v h ↦ ((hsymmSub i.1 i.2 u.1 u.2 v.1 v.2).1).symm.trans h⟩
        loopless := ⟨fun u h ↦ I.1.2.loopless.irrefl u (hsub i u u h)⟩ }
    refine ⟨hk, H, fun i u v h ↦ hsub i u v h, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · exact (twoK2FreeCheck_eq_true_iff (H i) (partBit I.1.1 w i.1) (fun _ _ ↦ Iff.rfl)).mp
        (h2k2 i.1 i.2)
    · refine Set.disjoint_left.mpr fun e hei hej ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have h1 : partBit I.1.1 w i.1 u.1 v.1 = true := hei
        have h2 : partBit I.1.1 w j.1 u.1 v.1 = true := hej
        rcases hdisj i.1 i.2 j.1 j.2 u.1 u.2 v.1 v.2 with heq | (hf1 | hf2)
        · exact hij (Fin.ext heq)
        · exact Bool.noConfusion (hf1.symm.trans h1)
        · exact Bool.noConfusion (hf2.symm.trans h2)
    · ext u v
      simp only [iSup_adj]
      constructor
      · rintro ⟨i, hi⟩
        exact hsub i u v hi
      · intro huv
        have hadj : adjBit I.1 u.1 v.1 = true := (adjBit_eq_true_iff I.1 u.2 v.2).mpr huv
        rcases hcov u.1 u.2 v.1 v.2 with hfalse | ⟨i, hi, hbit⟩
        · exact Bool.noConfusion (hfalse.symm.trans hadj)
        · exact ⟨⟨i, hi⟩, hbit⟩

/-- **Ferrers-$k$-Partition** belongs to `NP`
(`Computability.InNP Computability.encodeIndependentSet`). -/
theorem ferrersKPartitionLanguage_inNP :
    InNP encodeIndependentSet ferrersKPartitionLanguage := by
  rw [ferrersKPartitionLanguage_eq_inter]
  exact twoK2FreePartitionLanguage_inNP.inter_inP isBipartite_independentSet_inP

end InNPProof

/-! ### 3b. $\mathrm{NP}$ Membership under Binary Parameter Encoding -/

section BinaryInNPProof

private def clampFerrersInstance (I : IndependentSetInstance) : IndependentSetInstance :=
  (I.1, min I.2 (I.1.1 * I.1.1 + 1))

private lemma ferrersPartitionNum_fin_le_sq_add_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    ferrersPartitionNum G ≤ n * n + 1 := by
  classical
  have hfp : ferrersPartitionNum G ≤ max 1 (Nat.card G.edgeSet) :=
    ferrersPartitionNum_le_iff.mpr (hasFerrersPartition_max_one_card_edgeFinset G)
  have hcard_eq : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, Set.ncard_eq_toFinset_card']
    simp [Set.toFinset_card]
  have hsub : G.edgeFinset ⊆
      (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).image (fun p ↦ s(p.1, p.2)) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_univ u, Finset.mem_univ v⟩, rfl⟩
  have hcard_le : G.edgeFinset.card ≤ n * n :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  omega

private lemma clampFerrersInstance_mem_iff (I : IndependentSetInstance) :
    clampFerrersInstance I ∈ ferrersKPartitionLanguage ↔ I ∈ ferrersKPartitionLanguage := by
  rw [mem_ferrersKPartitionLanguage_iff_le, mem_ferrersKPartitionLanguage_iff_le]
  dsimp only [clampFerrersInstance]
  have hbound : ferrersPartitionNum I.1.2 ≤ I.1.1 * I.1.1 + 1 :=
    ferrersPartitionNum_fin_le_sq_add_one I.1.2
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.trans (min_le_left _ _), fun h ↦ le_min h hbound⟩

private lemma count_lt_range_eq_min (k M : ℕ) :
    ((List.range M).filter (fun j ↦ decide (j < k))).length = min k M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_singleton]
    by_cases h : M < k <;> simp [h] <;> omega

private lemma preencodeOut {α β γ αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ heq x ▸ M.outputsFun x }⟩

private lemma computableInPolyTime_unary_to_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have hnat : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode
      fun L ↦ (stripTrailingFalse_eq_encodeBinaryNat L).symm
  have henc : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
    preencodeOut (computableInPolyTime_id encodeBinaryNat) fun _ ↦ rfl
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (natOfBits p.2 + 1)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (((psnd.comp hnat).prodMk (pconst 1)).comp computableInPolyTime_add_binary).comp henc
  have hinv : ∀ m j, iterUnary step (fun _ ↦ []) m j = encodeBinaryNat j := by
    intro m j
    induction j with
    | zero => rw [iterUnary_zero]; exact encodeBinaryNat_zero.symm
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
    (Polynomial.X + Polynomial.C 1) fun m j hj ↦ by
      have hj' : j ≤ m := hj
      rw [hinv m j]
      have hlen : (encodeBinaryNat j).length ≤ j + 1 :=
        (length_encodeBinaryNat_le j).trans (Nat.add_le_add_right (Nat.log_le_self 2 j) 1)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_unaryUnit]
      omega
  exact preencodeOut (hiter.of_eq fun m ↦ hinv m m) fun _ ↦ rfl

private lemma computableInPolyTime_clampFerrersInstance :
    ComputableInPolyTime encodeFerrersKPartitionBinary encodeIndependentSet
      clampFerrersInstance := by
  let encBin := encodeFerrersKPartitionBinary
  have hG : ComputableInPolyTime encBin SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hK : ComputableInPolyTime encBin encodeBinaryNat Prod.snd := psnd
  have hn : ComputableInPolyTime encBin unaryUnit (fun I ↦ I.1.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  let bound : IndependentSetInstance → ℕ := fun I ↦ I.1.1 * I.1.1 + 1
  have hbound : ComputableInPolyTime encBin unaryUnit bound :=
    padd (pmul hn hn) (pconst 1)
  let encPair := encodeProdList encBin unaryUnit
  have hlt : ComputableInPolyTime encPair encodeBool
      (fun p : IndependentSetInstance × ℕ ↦ decide (p.2 < p.1.2)) :=
    ((psnd.comp computableInPolyTime_unary_to_binary).prodMk (pfst.comp hK)).comp
      computableInPolyTime_lt_binary
  have hmin : ComputableInPolyTime encBin unaryUnit (fun I ↦ min I.2 (I.1.1 * I.1.1 + 1)) :=
    (hbound.count_lt hlt).of_eq fun I ↦ count_lt_range_eq_min I.2 (bound I)
  exact preencodeOut (hG.prodMk hmin) fun I ↦ encodeIndependentSet_def (clampFerrersInstance I)

/-- **Ferrers-$k$-Partition** under standard binary encoding of the parameter `k`
(`encodeFerrersKPartitionBinary`) belongs to `NP`. -/
theorem ferrersKPartitionLanguage_binary_inNP :
    InNP encodeFerrersKPartitionBinary ferrersKPartitionLanguage :=
  ferrersKPartitionLanguage_inNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨clampFerrersInstance, computableInPolyTime_clampFerrersInstance,
        fun I ↦ (clampFerrersInstance_mem_iff I).symm⟩)

end BinaryInNPProof

/-! ### 4. Polynomial-Time Chain Graph Recognition ($k = 1$, Section 9.1) -/

section ChainGraphInP

private def twoK2FreeFinGraphLanguage : Set SimpleGraph.FinGraph :=
  {G | IsEmpty (twoK2Graph ↪g G.2)}

private lemma twoK2FreeFinGraphLanguage_inP :
    InP SimpleGraph.encodeFinGraph twoK2FreeFinGraphLanguage := by
  let enc1 := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hG2 : ComputableInPolyTime enc2 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hadj2 := padjBit hG2 hu2 hv2
  have hdec := computableInPolyTime_twoK2FreeCheck computableInPolyTime_numVertices_finGraph hadj2
  refine inP_iff.mpr ⟨fun G ↦ twoK2FreeCheck G.1 (adjBit G), fun G ↦ ?_, hdec⟩
  exact (twoK2FreeCheck_eq_true_iff G.2 (adjBit G)
    (fun u v ↦ adjBit_eq_true_iff G u.2 v.2)).symm

/-- Chain (Ferrers) graph recognition (`chainGraphFinGraphLanguage`, the `k = 1` case) belongs
to deterministic polynomial time `P` (`Computability.InP SimpleGraph.encodeFinGraph`). -/
theorem chainGraphFinGraphLanguage_inP :
    InP SimpleGraph.encodeFinGraph chainGraphFinGraphLanguage := by
  have heq : chainGraphFinGraphLanguage =
      bipartiteFinGraphLanguage ∩ twoK2FreeFinGraphLanguage := by
    ext G
    simp only [mem_chainGraphFinGraphLanguage_iff, Set.mem_inter_iff,
      mem_bipartiteFinGraphLanguage_iff, twoK2FreeFinGraphLanguage, Set.mem_ofPred_eq]
    exact isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph
  rw [heq]
  exact bipartiteFinGraphLanguage_inP.inter twoK2FreeFinGraphLanguage_inP

end ChainGraphInP

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete positive witness for `ferrersKPartitionLanguage`: the 4-cycle `C₄` with `k = 1`. -/
def yesWitnessFerrersKPartition : IndependentSetInstance :=
  (⟨4, cycleGraph 4⟩, 1)

/-- Concrete bipartite negative witness for `ferrersKPartitionLanguage`: the 5-vertex path `P₅`
with `k = 1` (bipartite, but contains an induced `2K₂`). -/
def noWitnessFerrersKPartition : IndependentSetInstance :=
  (⟨5, pathGraph 5⟩, 1)

/-- Concrete non-bipartite negative witness for `ferrersKPartitionLanguage`: the triangle `K₃`
with `k = 1`. -/
def nonBipartiteWitnessFerrersKPartition : IndependentSetInstance :=
  (oddCycleWitnessFinGraph, 1)

/-- `yesWitnessFerrersKPartition` belongs to `ferrersKPartitionLanguage` (and `C₄` is a chain
graph). -/
theorem yesWitnessFerrersKPartition_mem :
    yesWitnessFerrersKPartition ∈ ferrersKPartitionLanguage := by
  rw [yesWitnessFerrersKPartition, pair_one_mem_ferrersKPartitionLanguage_iff,
    mem_chainGraphFinGraphLanguage_iff, isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph]
  exact ⟨isBipartite_cycleGraph_even 2, isEmpty_twoK2Graph_embedding_cycleGraph_four⟩

/-- The underlying graph `P₅` of `noWitnessFerrersKPartition` is bipartite. -/
theorem noWitnessFerrersKPartition_isBipartite :
    noWitnessFerrersKPartition.1.2.IsBipartite := by
  dsimp only [noWitnessFerrersKPartition]
  refine ⟨⟨fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩, fun {u v} huv heq ↦ ?_⟩⟩
  rw [pathGraph_adj] at huv
  have hmod : u.1 % 2 = v.1 % 2 := congrArg Fin.val heq
  omega

/-- `noWitnessFerrersKPartition` (`(P₅, 1)`) does not belong to `ferrersKPartitionLanguage`. -/
theorem noWitnessFerrersKPartition_not_mem :
    noWitnessFerrersKPartition ∉ ferrersKPartitionLanguage := by
  rw [noWitnessFerrersKPartition, pair_one_mem_ferrersKPartitionLanguage_iff,
    mem_chainGraphFinGraphLanguage_iff]
  intro hch
  exact hch.isEmpty_twoK2Graph_embedding.false twoK2GraphEmbeddingPathGraphFive

/-- `nonBipartiteWitnessFerrersKPartition` (`(K₃, 1)`) does not belong to
`ferrersKPartitionLanguage`. -/
theorem nonBipartiteWitnessFerrersKPartition_not_mem :
    nonBipartiteWitnessFerrersKPartition ∉ ferrersKPartitionLanguage :=
  fun h ↦ oddCycleWitnessFinGraph_not_mem_bipartiteFinGraphLanguage h.1

/-- The 5-vertex path `P₅` with `k = 2` belongs to `ferrersKPartitionLanguage`, separating `k = 1`
from `k = 2` on the same bipartite graph. -/
theorem pathGraphFive_two_mem_ferrersKPartitionLanguage :
    (⟨5, pathGraph 5⟩, 2) ∈ ferrersKPartitionLanguage := by
  rw [mem_ferrersKPartitionLanguage_iff]
  dsimp only
  have hbip : (pathGraph 5).IsBipartite := noWitnessFerrersKPartition_isBipartite
  let H₀ : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
        (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let H₁ : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
        (u.1 = 3 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 3)
      symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let H : Fin 2 → SimpleGraph (Fin 5)
    | ⟨0, _⟩ => H₀
    | ⟨1, _⟩ => H₁
  have hle : ∀ i, H i ≤ pathGraph 5 := by
    rintro ⟨_ | _ | _, hi⟩ u v huv
    · rw [pathGraph_adj]; dsimp only [H, H₀] at huv; omega
    · rw [pathGraph_adj]; dsimp only [H, H₁] at huv; omega
    · omega
  have hchain : ∀ i, (H i).IsChainGraph := fun i ↦ by
    have hbip_i : (H i).IsBipartite := by
      obtain ⟨c⟩ := hbip
      exact ⟨c.comp (SimpleGraph.Hom.ofLE (hle i))⟩
    refine isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.mpr ⟨hbip_i, ⟨fun f ↦ ?_⟩⟩
    have h01 := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
    have h23 := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
    have hne02 : (f (.inl 0)).1 ≠ (f (.inr 0)).1 := Fin.val_ne_of_ne (f.injective.ne (by decide))
    have hne03 : (f (.inl 0)).1 ≠ (f (.inr 1)).1 := Fin.val_ne_of_ne (f.injective.ne (by decide))
    have hne12 : (f (.inl 1)).1 ≠ (f (.inr 0)).1 := Fin.val_ne_of_ne (f.injective.ne (by decide))
    have hne13 : (f (.inl 1)).1 ≠ (f (.inr 1)).1 := Fin.val_ne_of_ne (f.injective.ne (by decide))
    rcases i with ⟨_ | _ | _, hi⟩
    · dsimp only [H, H₀] at h01 h23; omega
    · dsimp only [H, H₁] at h01 h23; omega
    · omega
  refine ⟨hbip, by decide, hasFerrersPartition_of_edgePartition (by decide) H hle hchain ?_ ?_⟩
  · rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ hij u v ⟨h1, h2⟩ <;> omega
  · intro u v huv
    rw [pathGraph_adj] at huv
    have hu : u.1 < 5 := u.2
    have hv : v.1 < 5 := v.2
    rcases (by omega : (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
        (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
        (u.1 = 2 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2) ∨
        (u.1 = 3 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 3)) with h | h | h | h | h | h | h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr (Or.inl h)⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨0, Or.inr (Or.inr (Or.inr h))⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr (Or.inl h)⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inr h))⟩

/-- Non-vacuity: `ferrersKPartitionLanguage` is nontrivial, admitting both yes-instances and
bipartite no-instances. -/
theorem exists_mem_and_not_mem_ferrersKPartitionLanguage :
    ∃ I₁ I₂ : IndependentSetInstance,
      I₁ ∈ ferrersKPartitionLanguage ∧ I₂ ∉ ferrersKPartitionLanguage :=
  ⟨yesWitnessFerrersKPartition, noWitnessFerrersKPartition,
    yesWitnessFerrersKPartition_mem, noWitnessFerrersKPartition_not_mem⟩

/-- Non-vacuity: `chainGraphFinGraphLanguage` is nontrivial, admitting both yes-instances (`C₄`)
and no-instances (`P₅`). -/
theorem exists_mem_and_not_mem_chainGraphFinGraphLanguage :
    ∃ G₁ G₂ : SimpleGraph.FinGraph,
      G₁ ∈ chainGraphFinGraphLanguage ∧ G₂ ∉ chainGraphFinGraphLanguage :=
  ⟨yesWitnessFerrersKPartition.1, noWitnessFerrersKPartition.1,
    (pair_one_mem_ferrersKPartitionLanguage_iff _).mp yesWitnessFerrersKPartition_mem,
    fun h ↦ noWitnessFerrersKPartition_not_mem
      ((pair_one_mem_ferrersKPartitionLanguage_iff _).mpr h)⟩

end NonVacuity

end Papers.arxiv_2603_00593
