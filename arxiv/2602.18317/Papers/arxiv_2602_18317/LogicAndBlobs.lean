module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2602_18317.Defs

import Mathlib.Data.Set.Card

/-!
# Blob Graphs, Hereditary Classes, Weak Hyperfiniteness, and $\mathsf{CMSO}_2$ (`arXiv:2602.18317`)

Defines the blob graph $G^\circ$, hereditary and weakly hyperfinite graph classes, induced
$\mathcal{H}$-packings, and Counting Monadic Second Order Logic ($\mathsf{CMSO}_2$) syntax and
semantics with isomorphism invariance for `arXiv:2602.18317` (Sections 1 and 4).

## Main definitions

* `Papers.arxiv_2602_18317.blobGraph`, `finBlobGraph`, `finBlobGraphIso`: the blob graph
  $G^\circ$ and its finite-subset equivalent.
* `Papers.arxiv_2602_18317.GraphClass`, `IsIsoClosed`, `IsHereditaryClass`, `IsNonemptyClass`,
  `IsInducedPacking`, `IsWeaklyHyperfinite`, `maxPackingSize`, `maxPackingWeight`: graph classes
  and packing objectives.
* `Papers.arxiv_2602_18317.CMSO2Formula`, `CMSO2Sentence`, `CMSO2Sentence.Satisfies`,
  `CMSO2Sentence.IsHereditary`, `IsTwPsiSolution`, `maxTwPsiSize`: $\mathsf{CMSO}_2$ syntax,
  semantics, isomorphism invariance, and the $(\mathsf{tw} \le r, \psi)$-MWIS problem.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph

/-! ### 1. Blob Graphs -/

section BlobGraph

/-- Vertices of the blob graph `G°`: nonempty connected vertex subsets of `G` (`main.tex:765`). -/
abbrev BlobVertex {V : Type*} (G : SimpleGraph V) :=
  {X : Set V // (G.induce X).Connected}

/-- The blob graph `G°` of `G` (`main.tex:764-767`): two distinct connected subsets `X, Y` are
adjacent iff `G[X ∪ Y]` is connected. -/
def blobGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (BlobVertex G) where
  Adj X Y := X ≠ Y ∧ (G.induce (X.1 ∪ Y.1)).Connected
  symm.symm := fun _ _ ⟨hne, hconn⟩ ↦ ⟨hne.symm, by rwa [Set.union_comm]⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacent blobs have a connected union in `G`. -/
theorem blobGraph_adj_connected {V : Type*} {G : SimpleGraph V} {X Y : BlobVertex G}
    (h : (blobGraph G).Adj X Y) : (G.induce (X.1 ∪ Y.1)).Connected :=
  h.2

/-- Equivalent adjacency criterion in `blobGraph G`: `X` and `Y` are distinct and either intersect
or have a crossing edge in `G` (`main.tex:768`). -/
theorem blobGraph_adj_iff {V : Type*} {G : SimpleGraph V} {X Y : BlobVertex G} :
    (blobGraph G).Adj X Y ↔
      X ≠ Y ∧ ((X.1 ∩ Y.1).Nonempty ∨ ∃ x ∈ X.1, ∃ y ∈ Y.1, G.Adj x y) := by
  constructor
  · rintro ⟨hne, hconn⟩
    refine ⟨hne, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨hdisj, hnoedge⟩
    obtain ⟨⟨x₀, hx₀⟩⟩ := X.2.nonempty
    obtain ⟨⟨y₀, hy₀⟩⟩ := Y.2.nonempty
    obtain ⟨p⟩ := hconn ⟨x₀, Or.inl hx₀⟩ ⟨y₀, Or.inr hy₀⟩
    have hstay : ∀ {a b : ↑(X.1 ∪ Y.1)} (q : (G.induce (X.1 ∪ Y.1)).Walk a b),
        a.1 ∈ X.1 → b.1 ∈ X.1 := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v w huv q' ih =>
        intro hu
        rcases v.2 with hvX | hvY
        · exact ih hvX
        · exact (hnoedge u.1 hu v.1 hvY huv).elim
    have hy₀X : y₀ ∈ X.1 := hstay p hx₀
    have hne_inter : (X.1 ∩ Y.1).Nonempty := ⟨y₀, hy₀X, hy₀⟩
    exact Set.not_nonempty_empty (hdisj ▸ hne_inter)
  · rintro ⟨hne, htouch⟩
    refine ⟨hne, ?_⟩
    obtain ⟨⟨x₀, hx₀⟩⟩ := X.2.nonempty
    rw [connected_iff]
    refine ⟨?_, ⟨⟨x₀, Or.inl hx₀⟩⟩⟩
    have hbridge : ∃ x : ↑(X.1 ∪ Y.1), ∃ y : ↑(X.1 ∪ Y.1),
        x.1 ∈ X.1 ∧ y.1 ∈ Y.1 ∧ (G.induce (X.1 ∪ Y.1)).Reachable x y := by
      rcases htouch with ⟨z, hzX, hzY⟩ | ⟨x, hxX, y, hyY, hxy⟩
      · exact ⟨⟨z, Or.inl hzX⟩, ⟨z, Or.inr hzY⟩, hzX, hzY, Reachable.refl _⟩
      · exact ⟨⟨x, Or.inl hxX⟩, ⟨y, Or.inr hyY⟩, hxX, hyY, Adj.reachable hxy⟩
    obtain ⟨bx, by_, hbxX, hbyY, hbr⟩ := hbridge
    have hX : ∀ {a b : ↑(X.1 ∪ Y.1)}, a.1 ∈ X.1 → b.1 ∈ X.1 →
        (G.induce (X.1 ∪ Y.1)).Reachable a b := by
      intro a b ha hb
      obtain ⟨p⟩ := X.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩
      let ι : G.induce X.1 →g G.induce (X.1 ∪ Y.1) :=
        { toFun := fun z ↦ ⟨z.1, Or.inl z.2⟩, map_rel' := fun h ↦ h }
      exact ⟨p.map ι⟩
    have hY : ∀ {a b : ↑(X.1 ∪ Y.1)}, a.1 ∈ Y.1 → b.1 ∈ Y.1 →
        (G.induce (X.1 ∪ Y.1)).Reachable a b := by
      intro a b ha hb
      obtain ⟨p⟩ := Y.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩
      let ι : G.induce Y.1 →g G.induce (X.1 ∪ Y.1) :=
        { toFun := fun z ↦ ⟨z.1, Or.inr z.2⟩, map_rel' := fun h ↦ h }
      exact ⟨p.map ι⟩
    intro a b
    rcases a.2 with haX | haY <;> rcases b.2 with hbX | hbY
    · exact hX haX hbX
    · exact (hX haX hbxX).trans (hbr.trans (hY hbyY hbY))
    · exact (hY haY hbyY).trans (hbr.symm.trans (hX hbxX hbX))
    · exact hY haY hbY

/-- Finite-subset vertices of the blob graph `G°`. -/
abbrev FinBlobVertex {V : Type*} (G : SimpleGraph V) :=
  {X : Finset V // (G.induce (X : Set V)).Connected}

/-- Finite-subset version of the blob graph `G°`, isomorphic to `blobGraph G` on finite graphs. -/
def finBlobGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (FinBlobVertex G) where
  Adj X Y := X ≠ Y ∧ (G.induce ((X.1 : Set V) ∪ (Y.1 : Set V))).Connected
  symm.symm := fun _ _ ⟨hne, hconn⟩ ↦ ⟨hne.symm, by rwa [Set.union_comm]⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Equivalent adjacency criterion in `finBlobGraph G`: `X` and `Y` are distinct and either
intersect or have a crossing edge in `G`. -/
theorem finBlobGraph_adj_iff {V : Type*} {G : SimpleGraph V} {X Y : FinBlobVertex G} :
    (finBlobGraph G).Adj X Y ↔
      X ≠ Y ∧ (((X.1 : Set V) ∩ (Y.1 : Set V)).Nonempty ∨
        ∃ x ∈ (X.1 : Set V), ∃ y ∈ (Y.1 : Set V), G.Adj x y) := by
  let X' : BlobVertex G := ⟨(X.1 : Set V), X.2⟩
  let Y' : BlobVertex G := ⟨(Y.1 : Set V), Y.2⟩
  have hne : X ≠ Y ↔ X' ≠ Y' := by
    constructor <;> intro h heq
    · exact h (Subtype.ext (Finset.coe_inj.mp (congrArg Subtype.val heq)))
    · exact h (by subst heq; rfl)
  change (X ≠ Y ∧ (G.induce (X'.1 ∪ Y'.1)).Connected) ↔ _
  have h1 : (X ≠ Y ∧ (G.induce (X'.1 ∪ Y'.1)).Connected) ↔ (blobGraph G).Adj X' Y' :=
    and_congr_left' hne
  rw [h1, blobGraph_adj_iff, ← hne]

/-- On finite vertex types, `finBlobGraph G` is isomorphic to `blobGraph G`. -/
noncomputable def finBlobGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    finBlobGraph G ≃g blobGraph G := by
  classical
  exact
    { toFun := fun X ↦ ⟨(X.1 : Set V), X.2⟩
      invFun := fun X ↦ ⟨X.1.toFinset, by rw [Set.coe_toFinset]; exact X.2⟩
      left_inv := fun X ↦ by ext v; simp
      right_inv := fun X ↦ by ext v; simp
      map_rel_iff' := by
        intro X Y
        change (⟨(X.1 : Set V), X.2⟩ : BlobVertex G) ≠ ⟨(Y.1 : Set V), Y.2⟩ ∧
            (G.induce ((X.1 : Set V) ∪ (Y.1 : Set V))).Connected ↔
          X ≠ Y ∧ (G.induce ((X.1 : Set V) ∪ (Y.1 : Set V))).Connected
        refine and_congr_left' ?_
        constructor <;> intro h heq
        · exact h (by subst heq; rfl)
        · exact h (Subtype.ext (Finset.coe_inj.mp (congrArg Subtype.val heq))) }

end BlobGraph

/-! ### 2. Hereditary Classes, Weak Hyperfiniteness, and Induced Packings -/

section GraphClasses

/-- A class of finite graphs (indexed over vertex types in universe `0`). -/
abbrev GraphClass := ∀ {V : Type}, [Finite V] → SimpleGraph V → Prop

/-- A graph class is isomorphism-closed. -/
def IsIsoClosed (ℋ : GraphClass) : Prop :=
  ∀ {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
    Nonempty (G ≃g H) → ℋ G → ℋ H

/-- Characterization of `IsIsoClosed`. -/
theorem isIsoClosed_iff {ℋ : GraphClass} :
    IsIsoClosed ℋ ↔
      ∀ {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
        Nonempty (G ≃g H) → ℋ G → ℋ H :=
  Iff.rfl

/-- A graph class is hereditary if it is isomorphism-closed and closed under induced subgraphs
(`main.tex:275`). -/
def IsHereditaryClass (ℋ : GraphClass) : Prop :=
  IsIsoClosed ℋ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V),
    ℋ G → ℋ (G.induce S)

/-- Characterization of `IsHereditaryClass`. -/
theorem isHereditaryClass_iff {ℋ : GraphClass} :
    IsHereditaryClass ℋ ↔
      IsIsoClosed ℋ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V),
        ℋ G → ℋ (G.induce S) :=
  Iff.rfl

/-- A graph class is non-empty if some finite graph belongs to it. -/
def IsNonemptyClass (ℋ : GraphClass) : Prop :=
  ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), ℋ G

/-- Characterization of `IsNonemptyClass`. -/
theorem isNonemptyClass_iff {ℋ : GraphClass} :
    IsNonemptyClass ℋ ↔ ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), ℋ G :=
  Iff.rfl

/-- An induced `ℋ`-packing in `G` is a vertex subset `S` such that every connected component of
`G[S]` belongs to `ℋ` (`main.tex:806`). -/
def IsInducedPacking {V : Type} [Finite V] (G : SimpleGraph V) (ℋ : GraphClass)
    (S : Finset V) : Prop :=
  ∀ C : (G.induce (S : Set V)).ConnectedComponent, ℋ ((G.induce (S : Set V)).induce C.supp)

/-- Characterization of `IsInducedPacking`. -/
theorem isInducedPacking_iff {V : Type} [Finite V] {G : SimpleGraph V} {ℋ : GraphClass}
    {S : Finset V} :
    IsInducedPacking G ℋ S ↔
      ∀ C : (G.induce (S : Set V)).ConnectedComponent, ℋ ((G.induce (S : Set V)).induce C.supp) :=
  Iff.rfl

/-- A graph class `ℋ` is weakly hyperfinite if for every `δ > 0` there is `c : ℕ` such that every
graph `G ∈ ℋ` has a vertex set `S` of size `≤ δ * |V(G)|` whose removal leaves connected
components of size at most `c` (`main.tex:821`). -/
def IsWeaklyHyperfinite (ℋ : GraphClass) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ℋ G →
    ∃ S : Finset V, (S.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ∧
      ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent, C.supp.ncard ≤ c

/-- Characterization of `IsWeaklyHyperfinite`. -/
theorem isWeaklyHyperfinite_iff {ℋ : GraphClass} :
    IsWeaklyHyperfinite ℋ ↔
      ∀ δ : ℝ, 0 < δ → ∃ c : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ℋ G →
        ∃ S : Finset V, (S.card : ℝ) ≤ δ * (Fintype.card V : ℝ) ∧
          ∀ C : (G.induce (S : Set V)ᶜ).ConnectedComponent, C.supp.ncard ≤ c :=
  Iff.rfl

/-- Maximum size of an induced `ℋ`-packing in `G`. -/
noncomputable def maxPackingSize {V : Type} [Fintype V] (G : SimpleGraph V)
    (ℋ : GraphClass) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter fun S ↦ IsInducedPacking G ℋ S).sup Finset.card

/-- Every induced `ℋ`-packing has size at most `maxPackingSize G ℋ`. -/
theorem card_le_maxPackingSize {V : Type} [Fintype V] {G : SimpleGraph V} {ℋ : GraphClass}
    {S : Finset V} (hS : IsInducedPacking G ℋ S) :
    S.card ≤ maxPackingSize G ℋ := by
  classical
  unfold maxPackingSize
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper-bound criterion for `maxPackingSize G ℋ`. -/
theorem maxPackingSize_le {V : Type} [Fintype V] {G : SimpleGraph V} {ℋ : GraphClass} {k : ℕ}
    (h : ∀ S : Finset V, IsInducedPacking G ℋ S → S.card ≤ k) :
    maxPackingSize G ℋ ≤ k := by
  classical
  unfold maxPackingSize
  exact Finset.sup_le fun S hS ↦ h S (Finset.mem_filter.mp hS).2

/-- Maximum weight of an induced `ℋ`-packing in `(G, w)` (`main.tex:816`). -/
noncomputable def maxPackingWeight {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (ℋ : GraphClass) : ℝ := by
  classical
  let packings : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V ↦ IsInducedPacking G ℋ S
  have hne : packings.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, fun C ↦ ?_⟩⟩
    obtain ⟨⟨x, hx⟩, _⟩ := C.nonempty_supp
    exact absurd hx (by simp)
  exact packings.sup' hne (vertexSetWeight w)

/-- Every induced `ℋ`-packing has weight at most `maxPackingWeight G w ℋ`. -/
theorem vertexSetWeight_le_maxPackingWeight {V : Type} [Fintype V] {G : SimpleGraph V}
    {w : V → ℝ} {ℋ : GraphClass} {S : Finset V} (hS : IsInducedPacking G ℋ S) :
    vertexSetWeight w S ≤ maxPackingWeight G w ℋ := by
  classical
  unfold maxPackingWeight
  exact Finset.le_sup' (vertexSetWeight w) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- There exists an induced `ℋ`-packing attaining `maxPackingWeight G w ℋ`. -/
theorem exists_maxPackingWeight {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (ℋ : GraphClass) :
    ∃ S : Finset V, IsInducedPacking G ℋ S ∧ vertexSetWeight w S = maxPackingWeight G w ℋ := by
  classical
  unfold maxPackingWeight
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' _ (vertexSetWeight w)
  exact ⟨S, (Finset.mem_filter.mp hS).2, hEq.symm⟩

end GraphClasses

/-! ### 3. Counting Monadic Second Order Logic ($\mathsf{CMSO}_2$) -/

section CMSO2

/-- Syntax of Counting Monadic Second Order Logic ($\mathsf{CMSO}_2$) over graphs with `nv` vertex
variables, `ne` edge variables, `nV` vertex-set variables, and `nE` edge-set variables
(`main.tex:296`, footnote 1). -/
inductive CMSO2Formula : ℕ → ℕ → ℕ → ℕ → Type
  /-- Falsum. -/
  | bot {nv ne nV nE} : CMSO2Formula nv ne nV nE
  /-- Equality of vertex variables. -/
  | verEq {nv ne nV nE} (i j : Fin nv) : CMSO2Formula nv ne nV nE
  /-- Equality of edge variables. -/
  | edgeEq {nv ne nV nE} (i j : Fin ne) : CMSO2Formula nv ne nV nE
  /-- Vertex-edge incidence `v_i ∈ e_j`. -/
  | inc {nv ne nV nE} (i : Fin nv) (j : Fin ne) : CMSO2Formula nv ne nV nE
  /-- Vertex membership `v_i ∈ X_k`. -/
  | memV {nv ne nV nE} (i : Fin nv) (k : Fin nV) : CMSO2Formula nv ne nV nE
  /-- Edge membership `e_j ∈ Y_k`. -/
  | memE {nv ne nV nE} (j : Fin ne) (k : Fin nE) : CMSO2Formula nv ne nV nE
  /-- Modular vertex-set cardinality predicate `|X_k| ≡ r (mod m)` (for `m > 0`). -/
  | cardVMod {nv ne nV nE} (k : Fin nV) (r m : ℕ) : CMSO2Formula nv ne nV nE
  /-- Modular edge-set cardinality predicate `|Y_k| ≡ r (mod m)` (for `m > 0`). -/
  | cardEMod {nv ne nV nE} (k : Fin nE) (r m : ℕ) : CMSO2Formula nv ne nV nE
  /-- Implication. -/
  | imp {nv ne nV nE} (φ ψ : CMSO2Formula nv ne nV nE) : CMSO2Formula nv ne nV nE
  /-- Existential quantification over vertices. -/
  | exV {nv ne nV nE} (φ : CMSO2Formula (nv + 1) ne nV nE) : CMSO2Formula nv ne nV nE
  /-- Existential quantification over edges. -/
  | exE {nv ne nV nE} (φ : CMSO2Formula nv (ne + 1) nV nE) : CMSO2Formula nv ne nV nE
  /-- Existential quantification over vertex sets. -/
  | exVSet {nv ne nV nE} (φ : CMSO2Formula nv ne (nV + 1) nE) : CMSO2Formula nv ne nV nE
  /-- Existential quantification over edge sets. -/
  | exESet {nv ne nV nE} (φ : CMSO2Formula nv ne nV (nE + 1)) : CMSO2Formula nv ne nV nE

/-- A closed $\mathsf{CMSO}_2$ sentence (zero free variables of each sort). -/
abbrev CMSO2Sentence := CMSO2Formula 0 0 0 0

/-- Satisfaction semantics of `CMSO2Formula` on a finite simple graph `G`. -/
def CMSO2Formula.Eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ {nv ne nV nE}, CMSO2Formula nv ne nV nE →
      (Fin nv → V) → (Fin ne → G.edgeSet) → (Fin nV → Set V) → (Fin nE → Set G.edgeSet) → Prop
  | _, _, _, _, .bot, _, _, _, _ => False
  | _, _, _, _, .verEq i j, ρv, _, _, _ => ρv i = ρv j
  | _, _, _, _, .edgeEq i j, _, ρe, _, _ => ρe i = ρe j
  | _, _, _, _, .inc i j, ρv, ρe, _, _ => ρv i ∈ (ρe j).1
  | _, _, _, _, .memV i k, ρv, _, ρV, _ => ρv i ∈ ρV k
  | _, _, _, _, .memE j k, _, ρe, _, ρE => ρe j ∈ ρE k
  | _, _, _, _, .cardVMod k r m, _, _, ρV, _ => 0 < m ∧ (ρV k).ncard % m = r % m
  | _, _, _, _, .cardEMod k r m, _, _, _, ρE => 0 < m ∧ (ρE k).ncard % m = r % m
  | _, _, _, _, .imp φ ψ, ρv, ρe, ρV, ρE =>
      φ.Eval G ρv ρe ρV ρE → ψ.Eval G ρv ρe ρV ρE
  | _, _, _, _, .exV φ, ρv, ρe, ρV, ρE =>
      ∃ v : V, φ.Eval G (Fin.cons v ρv) ρe ρV ρE
  | _, _, _, _, .exE φ, ρv, ρe, ρV, ρE =>
      ∃ e : G.edgeSet, φ.Eval G ρv (Fin.cons e ρe) ρV ρE
  | _, _, _, _, .exVSet φ, ρv, ρe, ρV, ρE =>
      ∃ X : Set V, φ.Eval G ρv ρe (Fin.cons X ρV) ρE
  | _, _, _, _, .exESet φ, ρv, ρe, ρV, ρE =>
      ∃ Y : Set G.edgeSet, φ.Eval G ρv ρe ρV (Fin.cons Y ρE)

/-- A finite graph `G` satisfies a $\mathsf{CMSO}_2$ sentence `ψ` (`G ⊨ ψ`). -/
def CMSO2Sentence.Satisfies {V : Type*} [Finite V] (ψ : CMSO2Sentence) (G : SimpleGraph V) : Prop :=
  ψ.Eval G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0

/-- Characterization of `CMSO2Sentence.Satisfies` via `CMSO2Formula.Eval`. -/
theorem CMSO2Sentence.satisfies_iff {V : Type*} [Finite V] (ψ : CMSO2Sentence) (G : SimpleGraph V) :
    ψ.Satisfies G ↔ ψ.Eval G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 := by
  rfl

/-- Evaluation of `CMSO2Formula.bot`. -/
theorem CMSO2Formula.eval_bot {V : Type*} [Finite V] {nv ne nV nE : ℕ}
    (G : SimpleGraph V) (ρv : Fin nv → V) (ρe : Fin ne → G.edgeSet)
    (ρV : Fin nV → Set V) (ρE : Fin nE → Set G.edgeSet) :
    (CMSO2Formula.bot : CMSO2Formula nv ne nV nE).Eval G ρv ρe ρV ρE ↔ False := by
  rfl

/-- Evaluation of `CMSO2Formula.imp`. -/
theorem CMSO2Formula.eval_imp {V : Type*} [Finite V] {nv ne nV nE : ℕ}
    (φ ψ : CMSO2Formula nv ne nV nE) (G : SimpleGraph V) (ρv : Fin nv → V)
    (ρe : Fin ne → G.edgeSet) (ρV : Fin nV → Set V) (ρE : Fin nE → Set G.edgeSet) :
    (CMSO2Formula.imp φ ψ).Eval G ρv ρe ρV ρE ↔
      (φ.Eval G ρv ρe ρV ρE → ψ.Eval G ρv ρe ρV ρE) := by
  rfl

/-- Evaluation of `CMSO2Formula.exE`. -/
theorem CMSO2Formula.eval_exE {V : Type*} [Finite V] {nv ne nV nE : ℕ}
    (φ : CMSO2Formula nv (ne + 1) nV nE) (G : SimpleGraph V) (ρv : Fin nv → V)
    (ρe : Fin ne → G.edgeSet) (ρV : Fin nV → Set V) (ρE : Fin nE → Set G.edgeSet) :
    (CMSO2Formula.exE φ).Eval G ρv ρe ρV ρE ↔
      ∃ e : G.edgeSet, φ.Eval G ρv (Fin.cons e ρe) ρV ρE := by
  rfl

/-- Evaluation of `CMSO2Formula.edgeEq`. -/
theorem CMSO2Formula.eval_edgeEq {V : Type*} [Finite V] {nv ne nV nE : ℕ}
    (i j : Fin ne) (G : SimpleGraph V) (ρv : Fin nv → V)
    (ρe : Fin ne → G.edgeSet) (ρV : Fin nV → Set V) (ρE : Fin nE → Set G.edgeSet) :
    (CMSO2Formula.edgeEq i j : CMSO2Formula nv ne nV nE).Eval G ρv ρe ρV ρE ↔ ρe i = ρe j := by
  rfl

/-- Equivalence on edge sets induced by a graph isomorphism. -/
def isoEdgeEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet ≃ H.edgeSet where
  toFun x := ⟨Sym2.map e x.1, by
    rcases x with ⟨a, ha⟩
    induction a using Sym2.ind with
    | _ u v =>
      change H.Adj (e u) (e v)
      exact e.map_adj_iff.mpr ha⟩
  invFun y := ⟨Sym2.map e.symm y.1, by
    rcases y with ⟨a, ha⟩
    induction a using Sym2.ind with
    | _ u v =>
      change G.Adj (e.symm u) (e.symm v)
      exact e.symm.map_adj_iff.mpr ha⟩
  left_inv x := by
    apply Subtype.ext
    simp [Sym2.map_map]
  right_inv y := by
    apply Subtype.ext
    simp [Sym2.map_map]

/-- Graph isomorphisms preserve $\mathsf{CMSO}_2$ evaluation. -/
theorem CMSO2Formula.eval_iso_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ∀ {nv ne nV nE} (φ : CMSO2Formula nv ne nV nE)
      (ρv : Fin nv → V) (ρe : Fin ne → G.edgeSet)
      (ρV : Fin nV → Set V) (ρE : Fin nE → Set G.edgeSet),
      φ.Eval G ρv ρe ρV ρE ↔
        φ.Eval H (e ∘ ρv) (isoEdgeEquiv e ∘ ρe) (fun k ↦ e '' ρV k)
          (fun k ↦ isoEdgeEquiv e '' ρE k) := by
  intro nv ne nV nE φ
  induction φ with
  | bot => intro _ _ _ _; rfl
  | verEq i j =>
    intro ρv _ _ _
    exact e.injective.eq_iff.symm
  | edgeEq i j =>
    intro _ ρe _ _
    exact (isoEdgeEquiv e).injective.eq_iff.symm
  | inc i j =>
    intro ρv ρe _ _
    change ρv i ∈ (ρe j).1 ↔ e (ρv i) ∈ Sym2.map e (ρe j).1
    exact ⟨fun h ↦ Sym2.mem_map.mpr ⟨ρv i, h, rfl⟩, fun h ↦ by
      rcases Sym2.mem_map.mp h with ⟨u, hu, heq⟩
      rwa [← e.injective heq]⟩
  | memV i k =>
    intro ρv _ ρV _
    exact e.injective.mem_set_image.symm
  | memE j k =>
    intro _ ρe _ ρE
    exact (isoEdgeEquiv e).injective.mem_set_image.symm
  | cardVMod k r m =>
    intro _ _ ρV _
    simp [CMSO2Formula.Eval, Set.ncard_image_of_injective _ e.injective]
  | cardEMod k r m =>
    intro _ _ _ ρE
    simp [CMSO2Formula.Eval, Set.ncard_image_of_injective _ (isoEdgeEquiv e).injective]
  | imp φ ψ ihφ ihψ =>
    intro ρv ρe ρV ρE
    exact imp_congr (ihφ ρv ρe ρV ρE) (ihψ ρv ρe ρV ρE)
  | exV φ ih =>
    intro ρv ρe ρV ρE
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨e v, ?_⟩
      have h := (ih (Fin.cons v ρv) ρe ρV ρE).mp hv
      simpa [Fin.comp_cons] using h
    · rintro ⟨w, hw⟩
      refine ⟨e.symm w, (ih (Fin.cons (e.symm w) ρv) ρe ρV ρE).mpr ?_⟩
      simpa [Fin.comp_cons] using hw
  | exE φ ih =>
    intro ρv ρe ρV ρE
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨isoEdgeEquiv e x, ?_⟩
      have h := (ih ρv (Fin.cons x ρe) ρV ρE).mp hx
      simpa [Fin.comp_cons] using h
    · rintro ⟨y, hy⟩
      refine ⟨(isoEdgeEquiv e).symm y, (ih ρv (Fin.cons ((isoEdgeEquiv e).symm y) ρe) ρV ρE).mpr ?_⟩
      simpa [Fin.comp_cons] using hy
  | exVSet φ ih =>
    intro ρv ρe ρV ρE
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨e '' X, ?_⟩
      have h := (ih ρv ρe (Fin.cons X ρV) ρE).mp hX
      have hfun : (fun k ↦ e '' (Fin.cons (α := fun _ ↦ Set V) X ρV k)) =
          Fin.cons (α := fun _ ↦ Set W) (e '' X) (fun k ↦ e '' ρV k) := by
        funext k; refine Fin.cases rfl (fun _ ↦ rfl) k
      simpa only [hfun] using h
    · rintro ⟨Y, hY⟩
      refine ⟨e.symm '' Y, (ih ρv ρe (Fin.cons (e.symm '' Y) ρV) ρE).mpr ?_⟩
      have hfun : (fun k ↦ e '' (Fin.cons (α := fun _ ↦ Set V) (e.symm '' Y) ρV k)) =
          Fin.cons (α := fun _ ↦ Set W) Y (fun k ↦ e '' ρV k) := by
        funext k; refine Fin.cases ?_ (fun _ ↦ rfl) k
        simp [Set.image_image]
      simpa only [hfun] using hY
  | exESet φ ih =>
    intro ρv ρe ρV ρE
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨isoEdgeEquiv e '' X, ?_⟩
      have h := (ih ρv ρe ρV (Fin.cons X ρE)).mp hX
      have hfun : (fun k ↦ isoEdgeEquiv e '' (Fin.cons (α := fun _ ↦ Set G.edgeSet) X ρE k)) =
          Fin.cons (α := fun _ ↦ Set H.edgeSet) (isoEdgeEquiv e '' X)
            (fun k ↦ isoEdgeEquiv e '' ρE k) := by
        funext k; refine Fin.cases rfl (fun _ ↦ rfl) k
      simpa only [hfun] using h
    · rintro ⟨Y, hY⟩
      refine ⟨(isoEdgeEquiv e).symm '' Y,
        (ih ρv ρe ρV (Fin.cons ((isoEdgeEquiv e).symm '' Y) ρE)).mpr ?_⟩
      have hfun : (fun k ↦ isoEdgeEquiv e ''
            (Fin.cons (α := fun _ ↦ Set G.edgeSet) ((isoEdgeEquiv e).symm '' Y) ρE k)) =
          Fin.cons (α := fun _ ↦ Set H.edgeSet) Y (fun k ↦ isoEdgeEquiv e '' ρE k) := by
        funext k; refine Fin.cases ?_ (fun _ ↦ rfl) k
        simp [Set.image_image]
      simpa only [hfun] using hY

/-- Graph isomorphisms preserve satisfaction of $\mathsf{CMSO}_2$ sentences. -/
theorem CMSO2Sentence.satisfies_iso_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ψ : CMSO2Sentence) :
    ψ.Satisfies G ↔ ψ.Satisfies H := by
  have h := CMSO2Formula.eval_iso_iff e ψ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  have h1 : (e ∘ Fin.elim0) = Fin.elim0 := funext fun x ↦ x.elim0
  have h2 : (isoEdgeEquiv e ∘ Fin.elim0) = Fin.elim0 := funext fun x ↦ x.elim0
  have h3 : (fun k : Fin 0 ↦ e '' Fin.elim0 k) = Fin.elim0 := funext fun x ↦ x.elim0
  have h4 : (fun k : Fin 0 ↦ isoEdgeEquiv e '' Fin.elim0 k) = Fin.elim0 :=
    funext fun x ↦ x.elim0
  simpa only [CMSO2Sentence.Satisfies, h1, h2, h3, h4] using h

/-- A $\mathsf{CMSO}_2$ sentence `ψ` is hereditary (`main.tex:360-362`) if it is closed under
(i) taking induced subgraphs and (ii) taking disjoint unions. -/
def CMSO2Sentence.IsHereditary (ψ : CMSO2Sentence) : Prop :=
  (∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V),
      ψ.Satisfies G → ψ.Satisfies (G.induce S)) ∧
  (∀ {V W : Type} [Finite V] [Finite W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
      ψ.Satisfies G₁ → ψ.Satisfies G₂ → ψ.Satisfies (G₁ ⊕g G₂))

/-- Characterization of `CMSO2Sentence.IsHereditary`. -/
theorem CMSO2Sentence.isHereditary_iff {ψ : CMSO2Sentence} :
    ψ.IsHereditary ↔
      (∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V),
          ψ.Satisfies G → ψ.Satisfies (G.induce S)) ∧
      (∀ {V W : Type} [Finite V] [Finite W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W),
          ψ.Satisfies G₁ → ψ.Satisfies G₂ → ψ.Satisfies (G₁ ⊕g G₂)) :=
  Iff.rfl

/-- A vertex subset `S` is a valid solution to `(tw ≤ r, ψ)`-MWIS in `G` (`main.tex:298-306`). -/
def IsTwPsiSolution {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℕ) (ψ : CMSO2Sentence)
    (S : Finset V) : Prop :=
  ψ.Satisfies (G.induce (S : Set V)) ∧ (G.induce (S : Set V)).treewidth ≤ r

/-- Characterization of `IsTwPsiSolution`. -/
theorem isTwPsiSolution_iff {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    {ψ : CMSO2Sentence} {S : Finset V} :
    IsTwPsiSolution G r ψ S ↔
      ψ.Satisfies (G.induce (S : Set V)) ∧ (G.induce (S : Set V)).treewidth ≤ r :=
  Iff.rfl

/-- Maximum size of a solution to `(tw ≤ r, ψ)`-MWIS in `G` (returning `0` if none exists). -/
noncomputable def maxTwPsiSize {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (ψ : CMSO2Sentence) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter fun S ↦ IsTwPsiSolution G r ψ S).sup Finset.card

/-- Every valid `(tw ≤ r, ψ)`-MWIS solution has size at most `maxTwPsiSize G r ψ`. -/
theorem card_le_maxTwPsiSize {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {ψ : CMSO2Sentence} {S : Finset V} (hS : IsTwPsiSolution G r ψ S) :
    S.card ≤ maxTwPsiSize G r ψ := by
  classical
  unfold maxTwPsiSize
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Upper-bound criterion for `maxTwPsiSize G r ψ`. -/
theorem maxTwPsiSize_le {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {ψ : CMSO2Sentence} {k : ℕ}
    (h : ∀ S : Finset V, IsTwPsiSolution G r ψ S → S.card ≤ k) :
    maxTwPsiSize G r ψ ≤ k := by
  classical
  unfold maxTwPsiSize
  exact Finset.sup_le fun S hS ↦ h S (Finset.mem_filter.mp hS).2

end CMSO2

end Papers.arxiv_2602_18317

end
