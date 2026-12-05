module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.RootedGraph
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Zify

/-!
# Outside-Component Auxiliary Rooted Graphs (`arXiv:2610.09648`)

Attachment weights, outside-component vertex/edge partition predicates, and the auxiliary rooted
multigraph `compAuxGraph` for a component `K` of `G - V(H)`, with exact ordinary depths, ambient
exit-completeness (`IsAmbientAux`), and root eccentricity bounds on `partX` and `partY` from
Section 3 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_09648.attWeight`: attachment weight `w(s)` (`b(s) - r - 1` on `partX`,
  `a(s) - t - ε` on `partY`).
* `Papers.arxiv_2610_09648.compAttachments`, `compPosAttachments`, `compRealEdges`,
  `comp_and_attachments_subset_partX_or_partY`: attachments and single-part containment.
* `Papers.arxiv_2610_09648.mapRealVert`, `compAuxGraph`: auxiliary rooted multigraph for `K`.
* `Papers.arxiv_2610_09648.compAuxGraph_isAmbientAux`, `compAuxGraph_dist_ordVert`,
  `compAuxGraph_ecc_le_of_partX`, `compAuxGraph_ecc_le_of_partY`: Section 3 auxiliary-graph
  invariants and eccentricity bounds.

## Source correspondence

* `new.tex`, Section 3, Lemma 3.1
  (`\label{lem:auxiliary-attachments}`, lines 159–172).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2

/-- Attachment weight `w(s)`: `b(s) - (r + 1)` on `partX G p q`, and `a(s) - (t + ε)` on
`partY G p q`. -/
noncomputable def attWeight {V : Type*} (G : SimpleGraph V) (p q s : V) : ℕ := by
  classical exact if s ∈ partX G p q then G.dist q s - (halfDiam G.diam + 1)
    else G.dist p s - (excessRad G.diam (radNat G) + diamParity G.diam)

@[simp] lemma attWeight_of_mem_partX {V : Type*} {G : SimpleGraph V} {p q s : V}
    (hs : s ∈ partX G p q) : attWeight G p q s = G.dist q s - (halfDiam G.diam + 1) := by
  classical simp [attWeight, hs]

@[simp] lemma attWeight_of_mem_partY {V : Type*} {G : SimpleGraph V} {p q s : V}
    (hs : s ∈ partY G p q) :
    attWeight G p q s = G.dist p s - (excessRad G.diam (radNat G) + diamParity G.diam) := by
  classical have hnx : s ∉ partX G p q := notMem_partX_iff.mpr hs; simp [attWeight, hnx]

section ComponentAttachments
variable {V : Type*} {G : SimpleGraph V} {p q : V} {H K : Graph V (Sym2 V)}

/-- Attachments of an outside component `K` inside the central subgraph `H`. -/
def compAttachments (G : SimpleGraph V) (H K : Graph V (Sym2 V)) : Set V :=
  {s ∈ V(H) | ∃ x ∈ V(K), G.Adj x s}

/-- Positive-weight attachments of `K` in `H`. -/
def compPosAttachments (G : SimpleGraph V) (p q : V) (H K : Graph V (Sym2 V)) : Set V :=
  {s ∈ compAttachments G H K | 1 ≤ attWeight G p q s}

/-- Retained original edges of `G` having at least one endpoint in `V(K)`. -/
def compRealEdges (G : SimpleGraph V) (K : Graph V (Sym2 V)) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ x ∈ V(K), x ∈ e}

@[simp, grind =] lemma mem_compAttachments_iff {s : V} :
    s ∈ compAttachments G H K ↔ s ∈ V(H) ∧ ∃ x ∈ V(K), G.Adj x s := Iff.rfl

@[simp, grind =] lemma mem_compPosAttachments_iff {s : V} :
    s ∈ compPosAttachments G p q H K ↔ s ∈ compAttachments G H K ∧ 1 ≤ attWeight G p q s :=
  Iff.rfl

@[simp, grind =] lemma mem_compRealEdges_iff {e : Sym2 V} :
    e ∈ compRealEdges G K ↔ e ∈ G.edgeSet ∧ ∃ x ∈ V(K), x ∈ e := Iff.rfl

lemma notMem_core_of_mem_comp
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {x : V} (hx : x ∈ V(K)) : x ∉ V(H) := by
  have hmem := hK.le.vertexSet_mono hx; simpa [Graph.vertexSet_deleteVerts] using hmem

lemma mem_comp_or_attachments_of_adj
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {x y : V} (hx : x ∈ V(K)) (hadj : G.Adj x y) : y ∈ V(K) ∨ y ∈ compAttachments G H K := by
  by_cases hyH : y ∈ V(H)
  · exact Or.inr ⟨hyH, x, hx, hadj⟩
  · left; have hlink : ((Graph.ofSimpleGraph G).deleteVerts V(H)).IsLink s(x, y) x y := by
      rw [Graph.deleteVerts_isLink]
      exact ⟨by simp [Graph.ofSimpleGraph_isLink, hadj], notMem_core_of_mem_comp hK hx, hyH⟩
    exact (hK.isClosedSubgraph.mem_iff_of_isLink hlink).mp hx

/-- Every outside component `K` of `G - V(H)` together with its attachments in `H` lies entirely
in `partX G p q` or entirely in `partY G p q`. -/
theorem comp_and_attachments_subset_partX_or_partY
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    V(K) ∪ compAttachments G H K ⊆ partX G p q ∨ V(K) ∪ compAttachments G H K ⊆ partY G p q := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  have hstep : ∀ {u v : V}, u ∉ V(H) → G.Adj u v → (u ∈ partX G p q ↔ v ∈ partX G p q) :=
    fun huH hadj ↦ ⟨fun h ↦ by_contra fun hvX ↦
      huH (hcross _ h _ (notMem_partX_iff.mp hvX) hadj).1, fun h ↦ by_contra fun huX ↦
      huH (hcross _ h _ (notMem_partX_iff.mp huX) hadj.symm).2⟩
  have hwalk : ∀ {u v : V} (w : K.Walk u v), u ∈ V(K) → (u ∈ partX G p q ↔ v ∈ partX G p q) := by
    intro u v w huK; induction w with
    | nil => rfl
    | @cons u z v e he w' ih =>
      have hlG := he.mono (hK.le.trans Graph.deleteVerts_le)
      rw [Graph.ofSimpleGraph_isLink] at hlG
      exact (hstep (notMem_core_of_mem_comp hK huK) (G.mem_edgeSet.mp (hlG.1 ▸ hlG.2))).trans
        (ih he.right_mem)
  have hsame : ∀ u ∈ V(K) ∪ compAttachments G H K, (u ∈ partX G p q ↔ x₀ ∈ partX G p q) := by
    rintro u (huK | ⟨_, x, hxK, hadj⟩)
    · obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hK.connected.reachable hx₀ huK)
      exact (hwalk w hx₀).symm
    · obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hK.connected.reachable hx₀ hxK)
      exact ((hwalk w hx₀).trans (hstep (notMem_core_of_mem_comp hK hxK) hadj)).symm
  by_cases hx₀X : x₀ ∈ partX G p q
  · exact Or.inl fun u hu ↦ (hsame u hu).mpr hx₀X
  · exact Or.inr fun u hu ↦ notMem_partX_iff.mp fun huX ↦ hx₀X ((hsame u hu).mp huX)

lemma attWeight_adj_le (hG : G.Connected) {u v : V} (hadj : G.Adj u v)
    (hsame : (u ∈ partX G p q ∧ v ∈ partX G p q) ∨ (u ∈ partY G p q ∧ v ∈ partY G p q)) :
    attWeight G p q u ≤ attWeight G p q v + 1 := by
  have htri : ∀ a : V, G.dist a u ≤ G.dist a v + 1 := fun a ↦ by
    have := hG.dist_triangle (u := a) (v := v) (w := u)
    rwa [G.dist_comm (u := v) (v := u), SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this
  rcases hsame with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [attWeight_of_mem_partX hu, attWeight_of_mem_partX hv]; have := htri q; omega
  · rw [attWeight_of_mem_partY hu, attWeight_of_mem_partY hv]; have := htri p; omega

lemma attWeight_pos_of_notMem [Finite V] (hG : G.Connected) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    {v : V} (hvH : v ∉ V(H)) : 1 ≤ attWeight G p q v := by
  by_cases hvX : v ∈ partX G p q
  · rw [attWeight_of_mem_partX hvX]; have hge := halfDiam_add_one_le_dist_of_mem_partX hG hpq hvX
    by_contra hlt; have heq : G.dist q v = halfDiam G.diam + 1 := by omega
    have hvne : v ≠ q := fun h ↦ by subst h; simp at heq
    obtain ⟨hadj, _⟩ := geodesicParent_adj_and_dist hG (root := q) (override := fun _ ↦ none)
      (fun _ _ h ↦ by cases h) hvne
    have huY : geodesicParent G hG q (fun _ ↦ none) v ∈ partY G p q := notMem_partX_iff.mp fun h ↦
      by have := halfDiam_add_one_le_dist_of_mem_partX hG hpq h; omega
    exact hvH (hcross v hvX _ huY hadj).1
  · have hvY : v ∈ partY G p q := notMem_partX_iff.mp hvX; rw [attWeight_of_mem_partY hvY]
    have hte : 1 ≤ excessRad G.diam (radNat G) + diamParity G.diam := by
      rcases diamParity_eq_zero_or_one G.diam with h0 | _ <;>
        [exact Nat.le_add_right_of_le (heven h0); omega]
    have hge := critIdx_add_one_le_dist_of_mem_partY hG heven hpq hvY; rw [critIdx_def] at hge
    by_contra hlt
    have heq : G.dist p v = excessRad G.diam (radNat G) + diamParity G.diam := by omega
    have hvne : v ≠ p := fun h ↦ by subst h; simp at heq; omega
    obtain ⟨hadj, _⟩ := geodesicParent_adj_and_dist hG (root := p) (override := fun _ ↦ none)
      (fun _ _ h ↦ by cases h) hvne
    have huX : geodesicParent G hG p (fun _ ↦ none) v ∈ partX G p q := by_contra fun huX ↦ by
      have := critIdx_add_one_le_dist_of_mem_partY hG heven hpq (notMem_partX_iff.mp huX)
      rw [critIdx_def] at this; omega
    exact hvH (hcross _ huX v hvY hadj.symm).2

lemma attWeight_le_on_partX [Finite V] (hG : G.Connected) {v : V} (hv : v ∈ partX G p q) :
    attWeight G p q v ≤ halfDiam G.diam + diamParity G.diam - 1 := by
  rw [attWeight_of_mem_partX hv]; have := dist_le_diam_of_connected hG q v
  have := eq_two_mul_halfDiam_add_diamParity G.diam; omega

lemma attWeight_le_on_partY [Finite V] (hG : G.Connected) (hp : p ∈ G.center) {v : V}
    (hv : v ∈ partY G p q) : attWeight G p q v ≤ halfDiam G.diam := by
  rw [attWeight_of_mem_partY hv]; have := dist_le_radNat_of_mem_center hG hp v
  have := radNat_eq hG; omega

/-- Map a real vertex `v : V` into `V ⊕ ℕ`, sending zero-weight vertices of `V(H)` to
`Sum.inr 0` and all other vertices to `Sum.inl v`. -/
noncomputable def mapRealVert (G : SimpleGraph V) (p q : V) (H : Graph V (Sym2 V))
    (v : V) : V ⊕ ℕ := by
  classical exact if v ∈ V(H) ∧ attWeight G p q v = 0 then Sum.inr 0 else Sum.inl v

lemma mapRealVert_of_notMem {v : V} (hvH : v ∉ V(H)) :
    mapRealVert G p q H v = Sum.inl v := by classical simp [mapRealVert, hvH]

lemma mapRealVert_of_pos {v : V} (hw : attWeight G p q v ≠ 0) :
    mapRealVert G p q H v = Sum.inl v := by classical simp [mapRealVert, hw]

lemma mapRealVert_of_zero {v : V} (hvH : v ∈ V(H)) (hw : attWeight G p q v = 0) :
    mapRealVert G p q H v = Sum.inr 0 := by classical simp [mapRealVert, hvH, hw]

lemma mapRealVert_of_not_zero {v : V} (hv : ¬ (v ∈ V(H) ∧ attWeight G p q v = 0)) :
    mapRealVert G p q H v = Sum.inl v := by classical simp [mapRealVert, hv]

lemma mapRealVert_eq_inl_iff {v w : V} :
    mapRealVert G p q H v = Sum.inl w ↔ w = v ∧ ¬ (v ∈ V(H) ∧ attWeight G p q v = 0) := by
  classical
  simp only [mapRealVert]; split_ifs with h
  · simp [h]
  · exact ⟨fun h1 ↦ ⟨(Sum.inl.inj h1).symm, h⟩, fun ⟨rfl, _⟩ ↦ rfl⟩

lemma mapRealVert_eq_inr_iff {v : V} {k : ℕ} :
    mapRealVert G p q H v = Sum.inr k ↔ k = 0 ∧ v ∈ V(H) ∧ attWeight G p q v = 0 := by
  classical
  simp only [mapRealVert]; split_ifs with h
  · exact ⟨fun hk ↦ ⟨(Sum.inr.inj hk).symm, h⟩, fun ⟨rfl, _⟩ ↦ rfl⟩
  · exact ⟨fun hk ↦ by exact (by cases hk), fun ⟨_, h1, h2⟩ ↦ (h ⟨h1, h2⟩).elim⟩

private lemma compRealEdges_mem_iff {e : Sym2 V} :
    e ∈ compRealEdges G K ↔ ∃ x ∈ V(K), ∃ y, G.Adj x y ∧ e = s(x, y) :=
  ⟨fun ⟨heG, x, hxK, hxe⟩ ↦ ⟨x, hxK, _, G.mem_edgeSet.mp ((Sym2.other_spec hxe).symm ▸ heG),
      (Sym2.other_spec hxe).symm⟩,
   fun ⟨x, hxK, y, hadj, he⟩ ↦ ⟨he ▸ G.mem_edgeSet.mpr hadj, x, hxK, he ▸ Sym2.mem_mk_left x y⟩⟩

section CompAuxBuild
variable [Finite V]

private noncomputable def armEdgeCode (s : V) (b : Bool) (i : ℕ) : ℕ :=
  Nat.pair (Finite.equivFin V s).1 (Nat.pair (bif b then 1 else 0) i)
private noncomputable def armVertCode (s : V) (b : Bool) (i : ℕ) : ℕ := armEdgeCode s b i + 1
private lemma armEdgeCode_inj {s₁ s₂ : V} {b₁ b₂ : Bool} {i₁ i₂ : ℕ} :
    armEdgeCode s₁ b₁ i₁ = armEdgeCode s₂ b₂ i₂ ↔ s₁ = s₂ ∧ b₁ = b₂ ∧ i₁ = i₂ := by
  simp only [armEdgeCode, Nat.pair_eq_pair]
  refine ⟨fun ⟨hs, hb, hi⟩ ↦ ⟨(Finite.equivFin V).injective (Fin.ext hs), ?_, hi⟩,
    fun ⟨rfl, rfl, rfl⟩ ↦ ⟨rfl, rfl, rfl⟩⟩
  cases b₁ <;> cases b₂ <;> simp_all
private noncomputable def armNode (s : V) (b : Bool) (w i : ℕ) : V ⊕ ℕ :=
  if i = 0 then Sum.inr 0 else if i < w then Sum.inr (armVertCode s b i) else Sum.inl s
private lemma armNode_eq_cases {s₁ s₂ : V} {b₁ b₂ : Bool} {w₁ w₂ i j : ℕ}
    (h : armNode s₁ b₁ w₁ i = armNode s₂ b₂ w₂ j) :
    (i = 0 ∧ j = 0) ∨ (i ≠ 0 ∧ i < w₁ ∧ j ≠ 0 ∧ j < w₂ ∧ s₁ = s₂ ∧ b₁ = b₂ ∧ i = j) ∨
      (i ≠ 0 ∧ ¬ i < w₁ ∧ j ≠ 0 ∧ ¬ j < w₂ ∧ s₁ = s₂) := by
  simp only [armNode] at h
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] at h
  · exact Or.inl ⟨hi, hj⟩
  · split_ifs at h; cases h
  · split_ifs at h; cases h
  · by_cases hil : i < w₁ <;> by_cases hjl : j < w₂ <;> simp only [hil, hjl, ↓reduceIte] at h
    · simp only [Sum.inr.injEq, armVertCode, Nat.add_right_cancel_iff, armEdgeCode_inj] at h
      exact Or.inr (Or.inl ⟨hi, hil, hj, hjl, h⟩)
    · cases h
    · cases h
    · exact Or.inr (Or.inr ⟨hi, hil, hj, hjl, Sum.inl.inj h⟩)
private noncomputable def auxVerts (G : SimpleGraph V) (p q : V) (H K : Graph V (Sym2 V)) :
    Set (V ⊕ ℕ) :=
  {Sum.inr 0} ∪ (Sum.inl '' (V(K) ∪ compPosAttachments G p q H K)) ∪
    {u | ∃ s ∈ compPosAttachments G p q H K, ∃ (b : Bool) (i : ℕ),
      0 < i ∧ i < attWeight G p q s ∧ u = Sum.inr (armVertCode s b i)}
private noncomputable def auxEdges (G : SimpleGraph V) (p q : V) (H K : Graph V (Sym2 V)) :
    Set (Sym2 V ⊕ ℕ) :=
  (Sum.inl '' compRealEdges G K) ∪
    {e | ∃ s ∈ compPosAttachments G p q H K, ∃ (b : Bool) (i : ℕ),
      i < attWeight G p q s ∧ e = Sum.inr (armEdgeCode s b i)}
private lemma mem_auxEdges_inl {e : Sym2 V} :
    Sum.inl e ∈ auxEdges G p q H K ↔ e ∈ compRealEdges G K := by simp [auxEdges]
private lemma mem_auxEdges_inr {m : ℕ} :
    Sum.inr m ∈ auxEdges G p q H K ↔ ∃ s ∈ compPosAttachments G p q H K,
      ∃ (b : Bool) (i : ℕ), i < attWeight G p q s ∧ m = armEdgeCode s b i := by simp [auxEdges]
private noncomputable def auxEnds (G : SimpleGraph V) (p q : V) (H : Graph V (Sym2 V)) :
    (Sym2 V ⊕ ℕ) → Sym2 (V ⊕ ℕ)
  | Sum.inl e => e.map (mapRealVert G p q H)
  | Sum.inr m =>
    if h : m.unpair.1 < Nat.card V then
      let s := (Finite.equivFin V).symm ⟨m.unpair.1, h⟩
      let b := m.unpair.2.unpair.1 == 1; let i := m.unpair.2.unpair.2
      s(armNode s b (attWeight G p q s) i, armNode s b (attWeight G p q s) (i + 1))
    else s(Sum.inr 0, Sum.inr 0)
private lemma auxEnds_armEdgeCode (G : SimpleGraph V) (p q s : V) (H : Graph V (Sym2 V))
    (b : Bool) (i : ℕ) : auxEnds G p q H (Sum.inr (armEdgeCode s b i)) =
      s(armNode s b (attWeight G p q s) i, armNode s b (attWeight G p q s) (i + 1)) := by
  have hs : (Finite.equivFin V s).1 < Nat.card V := (Finite.equivFin V s).isLt
  have h1 : (armEdgeCode s b i).unpair =
      ((Finite.equivFin V s).1, Nat.pair (bif b then 1 else 0) i) := Nat.unpair_pair ..
  have h2 : (Nat.pair (bif b then 1 else 0) i).unpair = (bif b then 1 else 0, i) :=
    Nat.unpair_pair ..
  have hb : ((bif b then 1 else 0) == 1) = b := by cases b <;> rfl
  simp only [auxEnds, h1, h2, hb, hs, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
private lemma auxEnds_mem_auxVerts
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    ∀ e ∈ auxEdges G p q H K, ∀ u ∈ auxEnds G p q H e, u ∈ auxVerts G p q H K := by
  rintro (e | m) he u hu
  · obtain ⟨x, hxK, y, hadj, rfl⟩ := compRealEdges_mem_iff.mp (mem_auxEdges_inl.mp he)
    rw [auxEnds, Sym2.map_mk, mapRealVert_of_notMem (notMem_core_of_mem_comp hK hxK)] at hu
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact Or.inl (Or.inr ⟨x, Or.inl hxK, rfl⟩)
    · rcases mem_comp_or_attachments_of_adj hK hxK hadj with hyK | hyS
      · rw [mapRealVert_of_notMem (notMem_core_of_mem_comp hK hyK)]
        exact Or.inl (Or.inr ⟨y, Or.inl hyK, rfl⟩)
      · by_cases hw0 : attWeight G p q y = 0
        · rw [mapRealVert_of_zero hyS.1 hw0]; exact Or.inl (Or.inl rfl)
        · rw [mapRealVert_of_pos hw0]
          exact Or.inl (Or.inr ⟨y, Or.inr ⟨hyS, Nat.one_le_iff_ne_zero.mpr hw0⟩, rfl⟩)
  · obtain ⟨s, hs, b, i, hi, rfl⟩ := mem_auxEdges_inr.mp he; rw [auxEnds_armEdgeCode] at hu
    have hchk : ∀ j ≤ attWeight G p q s,
        armNode s b (attWeight G p q s) j ∈ auxVerts G p q H K := fun j _ ↦ by
      simp only [armNode]; split_ifs with hj0 hjl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨s, hs, b, j, Nat.pos_of_ne_zero hj0, hjl, rfl⟩
      · exact Or.inl (Or.inr ⟨s, Or.inr hs, rfl⟩)
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> [exact hchk i hi.le; exact hchk (i + 1) hi]
private noncomputable def compAuxRawGraph (G : SimpleGraph V) (p q : V) {H K : Graph V (Sym2 V)}
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ) :=
  mkGraphOfEnds (auxVerts G p q H K) (auxEdges G p q H K) (auxEnds G p q H)
    (auxEnds_mem_auxVerts hK)
private noncomputable def buildArmPrefix
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {s : V} (hs : s ∈ compPosAttachments G p q H K) (b : Bool) :
    ∀ (i : ℕ), i ≤ attWeight G p q s →
      {w : (compAuxRawGraph G p q hK).Walk (Sum.inr 0) (armNode s b (attWeight G p q s) i) //
        w.edges = (List.range i).map (fun j ↦ Sum.inr (armEdgeCode s b j)) ∧
        w.support = (List.range (i + 1)).map (armNode s b (attWeight G p q s)) ∧ w.length = i}
  | 0, _ => ⟨Graph.Walk.nil.copy rfl (by simp [armNode]), by simp, by simp [armNode], by simp⟩
  | i + 1, hi =>
    have hlink : (compAuxRawGraph G p q hK).IsLink (Sum.inr (armEdgeCode s b i))
        (armNode s b (attWeight G p q s) i) (armNode s b (attWeight G p q s) (i + 1)) := by
      rw [compAuxRawGraph, mkGraphOfEnds_isLink, auxEnds_armEdgeCode]
      exact ⟨mem_auxEdges_inr.mpr ⟨s, hs, b, i, hi, rfl⟩, rfl⟩
    let prev := buildArmPrefix hK hs b i (Nat.le_of_lt hi)
    ⟨prev.1.append hlink.toWalk, by simp [prev.2.1, List.range_succ], by
      simp [Graph.Walk.support_append, prev.2.2.1, List.range_succ], by simp [prev.2.2.2]⟩
private noncomputable def buildArmWalk
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {s : V} (hs : s ∈ compPosAttachments G p q H K) (b : Bool) :
    (compAuxRawGraph G p q hK).Walk (Sum.inr 0) (Sum.inl s) :=
  (buildArmPrefix hK hs b (attWeight G p q s) le_rfl).1.copy rfl
    (by have hw := hs.2; simp [armNode, show attWeight G p q s ≠ 0 by omega])
private lemma buildArmWalk_spec
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {s : V} (hs : s ∈ compPosAttachments G p q H K) (b : Bool) :
    (buildArmWalk hK hs b).edges =
      (List.range (attWeight G p q s)).map (fun i ↦ Sum.inr (armEdgeCode s b i)) ∧
    (buildArmWalk hK hs b).support =
      (List.range (attWeight G p q s + 1)).map (armNode s b (attWeight G p q s)) ∧
    (buildArmWalk hK hs b).length = attWeight G p q s ∧ (buildArmWalk hK hs b).IsPath := by
  have hp := (buildArmPrefix hK hs b (attWeight G p q s) le_rfl).2
  have hsp : (buildArmWalk hK hs b).support =
      (List.range (attWeight G p q s + 1)).map (armNode s b (attWeight G p q s)) := by
    simpa [buildArmWalk] using hp.2.1
  refine ⟨by simpa [buildArmWalk] using hp.1, hsp, by simpa [buildArmWalk] using hp.2.2, ?_⟩
  rw [Graph.Walk.isPath_def, hsp, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij; rw [List.mem_range] at hi hj
  rcases armNode_eq_cases hij with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, hi', _, hj', _⟩
  · rfl
  · exact h
  · omega
private noncomputable def auxLevel (G : SimpleGraph V) (p q : V) : V ⊕ ℕ → ℕ
  | Sum.inl v => attWeight G p q v | Sum.inr 0 => 0 | Sum.inr (k + 1) => k.unpair.2.unpair.2
private lemma auxLevel_armNode (G : SimpleGraph V) (p q s : V) (b : Bool) {i : ℕ}
    (hi : i ≤ attWeight G p q s) :
    auxLevel G p q (armNode s b (attWeight G p q s) i) = i := by
  simp only [armNode]; split_ifs with hi0 hil
  · subst hi0; rfl
  · simp [auxLevel, armVertCode, armEdgeCode, Nat.unpair_pair]
  · rw [show i = attWeight G p q s by omega]; rfl
private lemma auxLevel_walk_le (hG : G.Connected)
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {u v : V ⊕ ℕ} (w : (compAuxRawGraph G p q hK).Walk u v) :
    auxLevel G p q v ≤ auxLevel G p q u + w.length := by
  have hpart := comp_and_attachments_subset_partX_or_partY hcross hK
  have hlink_le : ∀ {a b : V ⊕ ℕ} {e : Sym2 V ⊕ ℕ},
      (compAuxRawGraph G p q hK).IsLink e a b → auxLevel G p q b ≤ auxLevel G p q a + 1 := by
    rintro a b (e₀ | m) ⟨he', hab⟩
    · obtain ⟨x, hxK, y, hadj, rfl⟩ := compRealEdges_mem_iff.mp (mem_auxEdges_inl.mp he')
      rw [auxEnds, Sym2.map_mk, mapRealVert_of_notMem (notMem_core_of_mem_comp hK hxK)] at hab
      have hy_mem : y ∈ V(K) ∪ compAttachments G H K :=
        (mem_comp_or_attachments_of_adj hK hxK hadj).imp id id
      have hs : (x ∈ partX G p q ∧ y ∈ partX G p q) ∨ (x ∈ partY G p q ∧ y ∈ partY G p q) :=
        hpart.elim (fun h ↦ Or.inl ⟨h (Or.inl hxK), h hy_mem⟩)
          (fun h ↦ Or.inr ⟨h (Or.inl hxK), h hy_mem⟩)
      have h1 := attWeight_adj_le hG hadj hs
      have h2 := attWeight_adj_le hG hadj.symm (hs.imp And.symm And.symm)
      have hy_le : auxLevel G p q (mapRealVert G p q H y) ≤ auxLevel G p q (Sum.inl x) + 1 ∧
          auxLevel G p q (Sum.inl x) ≤ auxLevel G p q (mapRealVert G p q H y) + 1 := by
        classical simp only [mapRealVert]; split_ifs with hy0 <;> simp [auxLevel] <;> omega
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hy_le.1; exact hy_le.2]
    · obtain ⟨s, _, b₀, i, hi, rfl⟩ := mem_auxEdges_inr.mp he'; rw [auxEnds_armEdgeCode] at hab
      have hl1 := auxLevel_armNode G p q s b₀ hi.le; have hl2 := auxLevel_armNode G p q s b₀ hi
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hl1, hl2] <;> omega
  induction w with
  | nil => simp
  | cons _ he w' ih => have := hlink_le he; simp; omega
private lemma exists_walk_from_root_of_walk_to_core
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {u target : V} (P : G.Walk u target) (huK : u ∈ V(K)) (hhit : ∃ z ∈ P.support, z ∈ V(H)) :
    ∃ s ∈ compAttachments G H K, ∃ (W : (compAuxRawGraph G p q hK).Walk (Sum.inr 0) (Sum.inl u))
      (k : ℕ), W.length + k = attWeight G p q s + P.length ∧ G.dist target s ≤ k := by
  induction P with
  | nil =>
    obtain ⟨z, hz, hzH⟩ := hhit
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact (notMem_core_of_mem_comp hK huK (hz ▸ hzH)).elim
  | @cons u w target hadj P' ih =>
    have he_m : s(u, w) ∈ compRealEdges G K := ⟨G.mem_edgeSet.mpr hadj, u, huK, by simp⟩
    have hu_m := mapRealVert_of_notMem (G := G) (p := p) (q := q) (notMem_core_of_mem_comp hK huK)
    by_cases hwH : w ∈ V(H)
    · have hwS : w ∈ compAttachments G H K := ⟨hwH, u, huK, hadj⟩
      have hd : G.dist target w ≤ P'.length := by
        rw [G.dist_comm (u := target) (v := w)]; exact SimpleGraph.dist_le P'
      by_cases hw0 : attWeight G p q w = 0
      · have hl : (compAuxRawGraph G p q hK).IsLink (Sum.inl s(u, w)) (Sum.inr 0) (Sum.inl u) :=
          ⟨mem_auxEdges_inl.mpr he_m, by
            rw [auxEnds, Sym2.map_mk, hu_m, mapRealVert_of_zero hwH hw0, Sym2.eq_swap]⟩
        exact ⟨w, hwS, hl.toWalk, P'.length, by simp [hw0]; omega, hd⟩
      · have hl : (compAuxRawGraph G p q hK).IsLink (Sum.inl s(u, w)) (Sum.inl w) (Sum.inl u) :=
          ⟨mem_auxEdges_inl.mpr he_m, by
            rw [auxEnds, Sym2.map_mk, hu_m, mapRealVert_of_pos hw0, Sym2.eq_swap]⟩
        let W := (buildArmWalk hK ⟨hwS, Nat.one_le_iff_ne_zero.mpr hw0⟩ false).append hl.toWalk
        have hWl := (buildArmWalk_spec hK ⟨hwS, Nat.one_le_iff_ne_zero.mpr hw0⟩ false).2.2.1
        exact ⟨w, hwS, W, P'.length, by simp [W, hWl]; omega, hd⟩
    · have hwK := (mem_comp_or_attachments_of_adj hK huK hadj).resolve_right (fun h ↦ hwH h.1)
      have hhit' : ∃ z ∈ P'.support, z ∈ V(H) := by
        obtain ⟨z, hz, hzH⟩ := hhit; rcases List.mem_cons.mp hz with rfl | hz'
        · exact (notMem_core_of_mem_comp hK huK hzH).elim
        · exact ⟨z, hz', hzH⟩
      obtain ⟨s, hsS, W', k, hlen, hdist⟩ := ih hwK hhit'
      have hl : (compAuxRawGraph G p q hK).IsLink (Sum.inl s(u, w)) (Sum.inl w) (Sum.inl u) :=
        ⟨mem_auxEdges_inl.mpr he_m, by
          rw [auxEnds, Sym2.map_mk, hu_m, mapRealVert_of_notMem hwH, Sym2.eq_swap]⟩
      exact ⟨s, hsS, W'.append hl.toWalk, k, by simp; omega, hdist⟩
private lemma exists_walk_from_root_comp (hG : G.Connected) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    ∀ u ∈ V(compAuxRawGraph G p q hK),
      ∃ w : (compAuxRawGraph G p q hK).Walk (Sum.inr 0) u, w.length = auxLevel G p q u := by
  have hpart := comp_and_attachments_subset_partX_or_partY hcross hK
  have hhit : ∀ {a b : V} (W : G.Walk a b),
      (a ∈ partX G p q ∧ b ∈ partY G p q) ∨ (a ∈ partY G p q ∧ b ∈ partX G p q) →
      ∃ z ∈ W.support, z ∈ V(H) := by
    intro a b W h; induction W with
    | nil => rcases h with ⟨hX, hY⟩ | ⟨hY, hX⟩ <;> exact (notMem_partX_iff.mpr hY hX).elim
    | @cons a c b hadj W' ih =>
      rcases h with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
      · by_cases hcX : c ∈ partX G p q
        · obtain ⟨z, hz, hzH⟩ := ih (Or.inl ⟨hcX, hbY⟩); exact ⟨z, List.mem_cons_of_mem a hz, hzH⟩
        · exact ⟨a, List.mem_cons_self, (hcross a haX c (notMem_partX_iff.mp hcX) hadj).1⟩
      · by_cases hcX : c ∈ partX G p q
        · exact ⟨a, List.mem_cons_self, (hcross c hcX a haY hadj.symm).2⟩
        · obtain ⟨z, hz, hzH⟩ := ih (Or.inr ⟨notMem_partX_iff.mp hcX, hbX⟩)
          exact ⟨z, List.mem_cons_of_mem a hz, hzH⟩
  intro u hu; rcases hu with (rfl | ⟨v, hvK | hvS, rfl⟩) | ⟨s, hs, b, i, hi0, hil, rfl⟩
  · exact ⟨.nil, by simp [auxLevel]⟩
  · have hbound : ∃ w : (compAuxRawGraph G p q hK).Walk (Sum.inr 0) (Sum.inl v),
        w.length ≤ attWeight G p q v := by
      rcases hpart with hX | hY
      · obtain ⟨P, _, hPl⟩ := hG.exists_path_of_dist v q
        obtain ⟨s, hsS, W, k, hl, hd⟩ := exists_walk_from_root_of_walk_to_core
          (p := p) (q := q) hK P hvK (hhit P (Or.inl ⟨hX (Or.inl hvK), mem_partY_right hG hpq⟩))
        have := halfDiam_add_one_le_dist_of_mem_partX hG hpq (hX (Or.inl hvK))
        have := halfDiam_add_one_le_dist_of_mem_partX hG hpq (hX (Or.inr hsS))
        rw [attWeight_of_mem_partX (hX (Or.inl hvK)),
          attWeight_of_mem_partX (hX (Or.inr hsS))] at *
        rw [G.dist_comm (u := v) (v := q)] at hPl; exact ⟨W, by omega⟩
      · obtain ⟨P, _, hPl⟩ := hG.exists_path_of_dist v p
        obtain ⟨s, hsS, W, k, hl, hd⟩ := exists_walk_from_root_of_walk_to_core (p := p) (q := q)
          hK P hvK (hhit P (Or.inr ⟨hY (Or.inl hvK), mem_partX_left hG heven hpq⟩))
        have hv_ge := critIdx_add_one_le_dist_of_mem_partY hG heven hpq (hY (Or.inl hvK))
        have hs_ge := critIdx_add_one_le_dist_of_mem_partY hG heven hpq (hY (Or.inr hsS))
        have : 1 ≤ excessRad G.diam (radNat G) + diamParity G.diam := by
          rcases diamParity_eq_zero_or_one G.diam with h0 | _ <;>
            [exact Nat.le_add_right_of_le (heven h0); omega]
        rw [critIdx_def] at hv_ge hs_ge
        rw [attWeight_of_mem_partY (hY (Or.inl hvK)),
          attWeight_of_mem_partY (hY (Or.inr hsS))] at *
        rw [G.dist_comm (u := v) (v := p)] at hPl; exact ⟨W, by omega⟩
    obtain ⟨W, hWle⟩ := hbound; have hge := auxLevel_walk_le hG hcross hK W
    exact ⟨W, by simp only [auxLevel] at hge ⊢; omega⟩
  · exact ⟨buildArmWalk hK hvS false, (buildArmWalk_spec hK hvS false).2.2.1⟩
  · have hn : armNode s b (attWeight G p q s) i = Sum.inr (armVertCode s b i) := by
      simp [armNode, Nat.ne_of_gt hi0, hil]
    have hP := buildArmPrefix hK hs b i hil.le
    exact ⟨hP.1.copy rfl hn,
      by rw [Graph.Walk.length_copy, hP.2.2.2, ← hn, auxLevel_armNode _ _ _ _ _ hil.le]⟩
private lemma compAuxRawGraph_connected_and_dist (hG : G.Connected) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    (compAuxRawGraph G p q hK).Connected ∧ ∀ u ∈ V(compAuxRawGraph G p q hK),
      (compAuxRawGraph G p q hK).dist (Sum.inr 0) u = auxLevel G p q u := by
  have hconn : (compAuxRawGraph G p q hK).Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨Sum.inr 0, Or.inl (Or.inl rfl)⟩, fun u v hu hv ↦ ?_⟩
    obtain ⟨wu, _⟩ := exists_walk_from_root_comp hG hpq heven hcross hK u hu
    obtain ⟨wv, _⟩ := exists_walk_from_root_comp hG hpq heven hcross hK v hv
    exact (Graph.reachable_def.mpr ⟨Or.inl (Or.inl rfl), ⟨wu⟩⟩).symm.trans
      (Graph.reachable_def.mpr ⟨Or.inl (Or.inl rfl), ⟨wv⟩⟩)
  refine ⟨hconn, fun u hu ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_walk_from_root_comp hG hpq heven hcross hK u hu
  obtain ⟨p₀, _, hp₀⟩ := (hconn.reachable (Or.inl (Or.inl rfl)) hu).exists_path_of_dist
  have hge := auxLevel_walk_le hG hcross hK p₀
  have h0 : auxLevel G p q (Sum.inr 0) = 0 := rfl; rw [h0, zero_add, hp₀] at hge
  exact le_antisymm (hw ▸ Graph.Walk.dist_le w (Or.inl (Or.inl rfl))) hge
private lemma compAuxRawGraph_bridgeless (hbridge : ∀ e, ¬ G.IsBridge e)
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    ∀ e, ¬ (compAuxRawGraph G p q hK).IsBridge e := by
  classical
  rintro (e₀ | m) hbr
  · obtain ⟨S₀, hSV, hcut₀⟩ := hbr.isEdgeCut_singleton.exists_edgeCut
    obtain ⟨S, hSV, hcut, h0not⟩ : ∃ S' ⊆ V(compAuxRawGraph G p q hK),
        (compAuxRawGraph G p q hK).edgeCut S' = {Sum.inl e₀} ∧ Sum.inr 0 ∉ S' :=
      if h0 : Sum.inr 0 ∈ S₀ then ⟨V(compAuxRawGraph G p q hK) \ S₀, sdiff_subset, by
        rw [Graph.edgeCut_vertexSet_diff, hcut₀], fun h ↦ h.2 h0⟩ else ⟨S₀, hSV, hcut₀, h0⟩
    have hpos_not : ∀ s ∈ compPosAttachments G p q H K, Sum.inl s ∉ S := fun s hs hsS ↦ by
      obtain ⟨e, he_w, he_c⟩ :=
        (buildArmWalk hK hs false).reverse.exists_mem_edges_mem_edgeCut hsS h0not
      rw [hcut, mem_singleton_iff] at he_c
      rw [Graph.Walk.edges_reverse, List.mem_reverse, (buildArmWalk_spec hK hs false).1,
        List.mem_map] at he_w; rcases he_w with ⟨_, _, hi⟩; rw [he_c] at hi; cases hi
    have hmap_not : ∀ z, (z ∈ V(K) ∨ z ∈ compAttachments G H K) →
        mapRealVert G p q H z ∈ S → z ∈ V(K) ∧ Sum.inl z ∈ S := by
      rintro z (hzK | hzS) hmS
      · exact ⟨hzK, mapRealVert_of_notMem (notMem_core_of_mem_comp hK hzK) ▸ hmS⟩
      · by_cases hw0 : attWeight G p q z = 0
        · exact (h0not (mapRealVert_of_zero hzS.1 hw0 ▸ hmS)).elim
        · exact (hpos_not z ⟨hzS, Nat.one_le_iff_ne_zero.mpr hw0⟩
            (mapRealVert_of_pos hw0 ▸ hmS)).elim
    let T : Set V := {x ∈ V(K) | Sum.inl x ∈ S}
    have hTcut : (Graph.ofSimpleGraph G).edgeCut T = {e₀} := by
      ext e; rw [Graph.mem_edgeCut_iff, mem_singleton_iff]; constructor
      · rintro ⟨x, y, hl, hxT, hyT⟩; rw [Graph.ofSimpleGraph_isLink] at hl
        rcases hl with ⟨rfl, hadj⟩; have hadj' : G.Adj x y := G.mem_edgeSet.mp hadj
        have hxm := mapRealVert_of_notMem (G := G) (p := p) (q := q)
          (notMem_core_of_mem_comp hK hxT.1)
        have hyn : mapRealVert G p q H y ∉ S := fun hm ↦
          hyT (hmap_not y (mem_comp_or_attachments_of_adj hK hxT.1 hadj') hm)
        have hm : Sum.inl s(x, y) ∈ (compAuxRawGraph G p q hK).edgeCut S :=
          Graph.mem_edgeCut_iff.mpr ⟨_, _, ⟨mem_auxEdges_inl.mpr ⟨hadj, x, hxT.1, by simp⟩,
            by simp [auxEnds, hxm]⟩, hxT.2, hyn⟩
        rw [hcut, mem_singleton_iff] at hm; exact Sum.inl.inj hm
      · rintro rfl; obtain ⟨_, _, ⟨he_aux, hends⟩, huS, hvS⟩ :=
          Graph.mem_edgeCut_iff.mp (by rw [hcut]; rfl : Sum.inl e ∈ _)
        obtain ⟨x₀, hx₀K, y₀, hadj₀, rfl⟩ := compRealEdges_mem_iff.mp (mem_auxEdges_inl.mp he_aux)
        rw [auxEnds, Sym2.map_mk] at hends
        have hin : ∀ z ∈ ({x₀, y₀} : Set V), mapRealVert G p q H z ∈ S → z ∈ T := fun z hz ↦
          hmap_not z (hz.elim (Or.inl <| · ▸ hx₀K)
            (· ▸ mem_comp_or_attachments_of_adj hK hx₀K hadj₀))
        have hout : ∀ z : V, mapRealVert G p q H z ∉ S → z ∉ T := fun z hns hzT ↦
          hns (mapRealVert_of_notMem (notMem_core_of_mem_comp hK hzT.1) ▸ hzT.2)
        rcases Sym2.eq_iff.mp hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x₀, y₀, by simp [Graph.ofSimpleGraph_isLink, hadj₀],
            hin x₀ (Or.inl rfl) huS, hout y₀ hvS⟩
        · exact ⟨y₀, x₀, by simp [Graph.ofSimpleGraph_isLink, Sym2.eq_swap, hadj₀],
            hin y₀ (Or.inr rfl) huS, hout x₀ hvS⟩
    exact hbridge e₀ (Graph.isBridge_ofSimpleGraph_iff.mp (Graph.isEdgeCut_iff.mpr ⟨T, hTcut⟩)).2
  · obtain ⟨s, hs, b, i, hi, rfl⟩ := mem_auxEdges_inr.mp hbr.mem_edgeSet
    obtain ⟨he0, hs0, hl0, hp0⟩ := buildArmWalk_spec hK hs false
    obtain ⟨he1, hs1, _, hp1⟩ := buildArmWalk_spec hK hs true
    have hcyc :
        ((buildArmWalk hK hs false).append (buildArmWalk hK hs true).reverse).IsCycle := by
      refine Graph.Walk.IsPath.isCycle_append hp0 ((Graph.Walk.isPath_reverse _).mpr hp1) ?_
        (fun e he_l he_r ↦ by
          rw [he0, List.mem_map] at he_l; rcases he_l with ⟨_, _, rfl⟩
          rw [Graph.Walk.edges_reverse, List.mem_reverse, he1, List.mem_map] at he_r
          rcases he_r with ⟨_, _, hj⟩
          exact Bool.noConfusion (armEdgeCode_inj.mp (Sum.inr.inj hj)).2.1)
        (Or.inl (hl0.symm ▸ hs.2))
      intro u hu0 hu1; have hm0 := List.mem_of_mem_tail hu0
      have hm1 : u ∈ (buildArmWalk hK hs true).support := by
        have := List.mem_of_mem_tail hu1
        rwa [Graph.Walk.support_reverse, List.mem_reverse] at this
      rw [hs0, List.mem_map] at hm0; rcases hm0 with ⟨j₁, hj₁, rfl⟩
      rw [hs1, List.mem_map] at hm1; rcases hm1 with ⟨j₂, hj₂, hij⟩
      rw [List.mem_range] at hj₁ hj₂
      rcases armNode_eq_cases hij.symm with
        ⟨rfl, _⟩ | ⟨_, _, _, _, _, hb, _⟩ | ⟨hi0, hil, _, _, _⟩
      · have hnd := hp0.support_nodup
        rw [← (buildArmWalk hK hs false).cons_tail_support, List.nodup_cons] at hnd
        exact hnd.1 (by simpa [armNode] using hu0)
      · exact Bool.noConfusion hb
      · have hnd := ((Graph.Walk.isPath_reverse _).mpr hp1).support_nodup
        rw [← (buildArmWalk hK hs true).reverse.cons_tail_support, List.nodup_cons] at hnd
        rw [show armNode s false (attWeight G p q s) j₁ = Sum.inl s by
          simp [armNode, hi0, hil]] at hu1
        exact hnd.1 hu1
    have hnot := hbr.notMem_edges_of_isCycle hcyc
    rw [Graph.Walk.edges_append, Graph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse, he0, he1] at hnot
    cases b <;> [exact hnot (Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩));
      exact hnot (Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
private noncomputable def posAttOf {u : V ⊕ ℕ}
    (hu : u ∈ Sum.inl '' compPosAttachments G p q H K) : V :=
  ((Set.mem_image Sum.inl (compPosAttachments G p q H K) u).mp hu).choose
omit [Finite V] in
private lemma posAttOf_spec {u : V ⊕ ℕ}
    (hu : u ∈ Sum.inl '' compPosAttachments G p q H K) :
    posAttOf hu ∈ compPosAttachments G p q H K ∧ Sum.inl (posAttOf hu) = u :=
  ((Set.mem_image Sum.inl (compPosAttachments G p q H K) u).mp hu).choose_spec
private noncomputable def compArm
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {u : V ⊕ ℕ} (hu : u ∈ Sum.inl '' compPosAttachments G p q H K) (b : Bool) :
    (compAuxRawGraph G p q hK).Walk (Sum.inr 0) u :=
  (buildArmWalk hK (posAttOf_spec hu).1 b).copy rfl (posAttOf_spec hu).2
private lemma compArm_edges
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {u : V ⊕ ℕ} (hu : u ∈ Sum.inl '' compPosAttachments G p q H K) (b : Bool) :
    (compArm hK hu b).edges = (List.range (attWeight G p q (posAttOf hu))).map
      (fun i ↦ Sum.inr (armEdgeCode (posAttOf hu) b i)) := by
  simpa [compArm] using (buildArmWalk_spec hK (posAttOf_spec hu).1 b).1
private lemma compArm_support
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {u : V ⊕ ℕ} (hu : u ∈ Sum.inl '' compPosAttachments G p q H K) (b : Bool) :
    (compArm hK hu b).support = (List.range (attWeight G p q (posAttOf hu) + 1)).map
      (armNode (posAttOf hu) b (attWeight G p q (posAttOf hu))) := by
  simpa [compArm] using (buildArmWalk_spec hK (posAttOf_spec hu).1 b).2.1
private lemma compArm_interior
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {u : V ⊕ ℕ} (hu : u ∈ Sum.inl '' compPosAttachments G p q H K) (b : Bool)
    {v : V ⊕ ℕ} (hv : v ∈ (compArm hK hu b).support) (hvr : v ≠ Sum.inr 0) (hvu : v ≠ u) :
    (∃ k : ℕ, v = Sum.inr k) ∧ ∀ e w, (compAuxRawGraph G p q hK).IsLink e v w →
      e ∈ (compArm hK hu b).edges := by
  rw [compArm_support, List.mem_map] at hv; rcases hv with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
  have hi0 : i ≠ 0 := fun h ↦ hvr (by simp [armNode, h])
  have hil : i < attWeight G p q (posAttOf hu) :=
    by_contra fun h ↦ hvu (by simp [armNode, hi0, h, (posAttOf_spec hu).2])
  have hn : armNode (posAttOf hu) b (attWeight G p q (posAttOf hu)) i =
      Sum.inr (armVertCode (posAttOf hu) b i) := by simp [armNode, hi0, hil]
  rw [hn]; refine ⟨⟨_, rfl⟩, fun e w ⟨he_aux, hends⟩ ↦ ?_⟩; rw [compArm_edges, List.mem_map]
  rcases he_aux with ⟨e₁, _, rfl⟩ | ⟨s', _, b', j, hj, rfl⟩
  · rcases Sym2.mem_map.mp (hends ▸ Sym2.mem_mk_left _ _ :
        Sum.inr (armVertCode (posAttOf hu) b i) ∈ auxEnds G p q H (Sum.inl e₁)) with ⟨z, _, hz⟩
    classical simp only [mapRealVert] at hz; split_ifs at hz; cases hz
  · rw [auxEnds_armEdgeCode] at hends
    have hmatch : ∀ k,
        armNode s' b' (attWeight G p q s') k = Sum.inr (armVertCode (posAttOf hu) b i) →
        s' = posAttOf hu ∧ b' = b ∧ k = i := fun k hk ↦ by
      rw [← hn] at hk
      rcases armNode_eq_cases hk with ⟨_, h0⟩ | ⟨_, _, _, _, hs, hb, hk'⟩ | ⟨_, _, _, hnl, _⟩
      · exact (hi0 h0).elim
      · exact ⟨hs, hb, hk'⟩
      · exact (hnl hil).elim
    rcases Sym2.mem_iff.mp (hends ▸ Sym2.mem_mk_left _ _) with heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := hmatch j heq.symm; exact ⟨j, List.mem_range.mpr hj, rfl⟩
    · obtain ⟨rfl, rfl, _⟩ := hmatch (j + 1) heq.symm; exact ⟨j, List.mem_range.mpr hj, rfl⟩

/-- Auxiliary rooted multigraph for an outside component `K` of `G - V(H)`. -/
noncomputable def compAuxGraph (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    ArmedRootedGraph V (Sym2 V) where
  graph := compAuxRawGraph G p q hK
  loopless := loopless_mkGraphOfEnds fun e he ↦ by
    rcases e with e₀ | m
    · obtain ⟨x, hxK, y, hadj, rfl⟩ := compRealEdges_mem_iff.mp (mem_auxEdges_inl.mp he)
      rw [auxEnds, Sym2.map_mk, Sym2.mk_isDiag_iff,
        mapRealVert_of_notMem (notMem_core_of_mem_comp hK hxK)]
      classical intro heq; simp only [mapRealVert] at heq
      split_ifs at heq; exact hadj.ne (Sum.inl.inj heq)
    · obtain ⟨s, _, b, i, hi, rfl⟩ := mem_auxEdges_inr.mp he
      rw [auxEnds_armEdgeCode, Sym2.mk_isDiag_iff]; intro h
      have hl := congrArg (auxLevel G p q) h
      rw [auxLevel_armNode G p q s b hi.le, auxLevel_armNode G p q s b hi] at hl; omega
  finite_verts := ((Set.finite_singleton _).union ((Set.toFinite _).image _)).union <|
    ((Set.toFinite (compPosAttachments G p q H K)).biUnion fun s _ ↦
      (Set.toFinite (univ : Set Bool)).biUnion fun b _ ↦
        (Set.finite_Iio (attWeight G p q s)).image fun i ↦ Sum.inr (armVertCode s b i)).subset
      fun _ hu ↦ by
        rcases hu with ⟨s, hs, b, i, _, hil, rfl⟩
        exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨b, mem_univ _, ⟨i, hil, rfl⟩⟩⟩
  finite_edges := ((Set.toFinite _).image _).union <|
    ((Set.toFinite (compPosAttachments G p q H K)).biUnion fun s _ ↦
      (Set.toFinite (univ : Set Bool)).biUnion fun b _ ↦
        (Set.finite_Iio (attWeight G p q s)).image fun i ↦ Sum.inr (armEdgeCode s b i)).subset
      fun _ he ↦ by
        rcases he with ⟨s, hs, b, i, hil, rfl⟩
        exact mem_iUnion₂.mpr ⟨s, hs, mem_iUnion₂.mpr ⟨b, mem_univ _, ⟨i, hil, rfl⟩⟩⟩
  connected := (compAuxRawGraph_connected_and_dist hG hpq heven hcross hK).1
  bridgeless := compAuxRawGraph_bridgeless hbridge hK
  root := Sum.inr 0; root_mem := Or.inl (Or.inl rfl)
  armTargets := Sum.inl '' compPosAttachments G p q H K
  armTargets_subset := by
    rintro _ ⟨s, hs, rfl⟩; exact ⟨Or.inl (Or.inr ⟨s, Or.inr hs, rfl⟩), by simp⟩
  armTargets_inl := by rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  mainArm := fun _ hu ↦ compArm hK hu false
  secArm := fun _ hu ↦ compArm hK hu true
  mainArm_isPath := fun _ hu ↦ by
    simpa [compArm, Graph.Walk.isPath_copy] using
      (buildArmWalk_spec hK (posAttOf_spec hu).1 false).2.2.2
  secArm_isPath := fun _ hu ↦ by
    simpa [compArm, Graph.Walk.isPath_copy] using
      (buildArmWalk_spec hK (posAttOf_spec hu).1 true).2.2.2
  mainArm_length := fun u hu ↦ by
    rw [compArm, Graph.Walk.length_copy, (buildArmWalk_spec hK (posAttOf_spec hu).1 false).2.2.1,
      (compAuxRawGraph_connected_and_dist hG hpq heven hcross hK).2 u
        (Or.inl (Or.inr ⟨posAttOf hu, Or.inr (posAttOf_spec hu).1, (posAttOf_spec hu).2⟩)),
      congrArg (auxLevel G p q) (posAttOf_spec hu).2.symm]; rfl
  secArm_length := fun u hu ↦ by
    rw [compArm, Graph.Walk.length_copy, (buildArmWalk_spec hK (posAttOf_spec hu).1 true).2.2.1,
      (compAuxRawGraph_connected_and_dist hG hpq heven hcross hK).2 u
        (Or.inl (Or.inr ⟨posAttOf hu, Or.inr (posAttOf_spec hu).1, (posAttOf_spec hu).2⟩)),
      congrArg (auxLevel G p q) (posAttOf_spec hu).2.symm]; rfl
  mainArm_edges_inr := fun _ hu e he ↦ by
    rw [compArm_edges, List.mem_map] at he; rcases he with ⟨i, _, rfl⟩; exact ⟨_, rfl⟩
  secArm_edges_inr := fun _ hu e he ↦ by
    rw [compArm_edges, List.mem_map] at he; rcases he with ⟨i, _, rfl⟩; exact ⟨_, rfl⟩
  arms_disjoint_edges := fun _ hu e he0 he1 ↦ by
    rw [compArm_edges, List.mem_map] at he0 he1
    rcases he0 with ⟨_, _, rfl⟩; rcases he1 with ⟨_, _, hj⟩
    exact Bool.noConfusion (armEdgeCode_inj.mp (Sum.inr.inj hj)).2.1
  arms_internallyDisjoint := fun u hu ↦ by
    rw [Graph.Walk.internallyDisjoint_def]; intro v hv0 hv1
    rw [compArm_support, List.mem_map] at hv0 hv1
    rcases hv0 with ⟨_, _, rfl⟩; rcases hv1 with ⟨_, _, hij⟩
    rcases armNode_eq_cases hij.symm with ⟨rfl, _⟩ | ⟨_, _, _, _, _, hb, _⟩ | ⟨hi0, hil, _, _, _⟩
    · left; simp [armNode]
    · exact Bool.noConfusion hb
    · right; simp [armNode, hi0, hil, (posAttOf_spec hu).2]
  arms_ne_disjoint_edges := fun _ hu₁ _ hu₂ hne e he₁ he₂ ↦ by
    have hsne : posAttOf hu₁ ≠ posAttOf hu₂ := fun h ↦
      hne ((posAttOf_spec hu₁).2.symm.trans (congrArg Sum.inl h |>.trans (posAttOf_spec hu₂).2))
    rw [List.mem_append, compArm_edges, compArm_edges, List.mem_map, List.mem_map] at he₁ he₂
    rcases he₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases he₂ with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;>
      exact hsne (armEdgeCode_inj.mp (Sum.inr.inj hj)).1.symm
  arms_ne_disjoint_support := fun _ hu₁ _ hu₂ hne v hv₁ hv₂ ↦ by
    have hsne : posAttOf hu₁ ≠ posAttOf hu₂ := fun h ↦
      hne ((posAttOf_spec hu₁).2.symm.trans (congrArg Sum.inl h |>.trans (posAttOf_spec hu₂).2))
    rw [List.mem_append, compArm_support, compArm_support, List.mem_map, List.mem_map] at hv₁ hv₂
    have hchk : ∀ {b₁ b₂ : Bool} {i j : ℕ},
        armNode (posAttOf hu₁) b₁ (attWeight G p q (posAttOf hu₁)) i =
        armNode (posAttOf hu₂) b₂ (attWeight G p q (posAttOf hu₂)) j →
        armNode (posAttOf hu₁) b₁ (attWeight G p q (posAttOf hu₁)) i = Sum.inr 0 := fun hij ↦ by
      rcases armNode_eq_cases hij with ⟨rfl, _⟩ | ⟨_, _, _, _, hs, _⟩ | ⟨_, _, _, _, hs⟩ <;>
        [simp [armNode]; exact (hsne hs).elim; exact (hsne hs).elim]
    rcases hv₁ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hv₂ with ⟨_, _, hj⟩ | ⟨_, _, hj⟩ <;>
      exact hchk hj.symm
  mainArm_interior := fun _ hu _ hv hvr hvu ↦ compArm_interior hK hu false hv hvr hvu
  secArm_interior := fun _ hu _ hv hvr hvu ↦ compArm_interior hK hu true hv hvr hvu
  ordVerts_inl := fun v hv hvr hna ↦ by
    rcases hv with (rfl | ⟨x, _, rfl⟩) | ⟨s, hs, b, i, hi0, hil, rfl⟩
    · exact (hvr rfl).elim
    · exact ⟨x, rfl⟩
    · have hu : (Sum.inl s : V ⊕ ℕ) ∈ Sum.inl '' compPosAttachments G p q H K := ⟨s, hs, rfl⟩
      have hch : posAttOf hu = s := Sum.inl.inj (posAttOf_spec hu).2
      have hsup : Sum.inr (armVertCode s b i) ∈ (compArm hK hu b).support := by
        rw [compArm_support, List.mem_map]
        exact ⟨i, List.mem_range.mpr (by rw [hch]; omega),
          by rw [hch]; simp [armNode, Nat.ne_of_gt hi0, hil]⟩
      cases b <;> [cases (hna (Sum.inl s) hu).1 hsup; cases (hna (Sum.inl s) hu).2 hsup]
  ordEdges_inl := fun e he hna ↦ by
    rcases he with ⟨e₀, _, rfl⟩ | ⟨s, hs, b, i, hil, rfl⟩
    · exact ⟨e₀, rfl⟩
    · have hu : (Sum.inl s : V ⊕ ℕ) ∈ Sum.inl '' compPosAttachments G p q H K := ⟨s, hs, rfl⟩
      have hch : posAttOf hu = s := Sum.inl.inj (posAttOf_spec hu).2
      have he_m : (Sum.inr (armEdgeCode s b i) : Sym2 V ⊕ ℕ) ∈ (compArm hK hu b).edges := by
        rw [compArm_edges, List.mem_map]
        exact ⟨i, List.mem_range.mpr (by rw [hch]; exact hil), by rw [hch]⟩
      cases b <;> [exact ((hna (Sum.inl s) hu).1 he_m).elim;
        exact ((hna (Sum.inl s) hu).2 he_m).elim]

@[simp] lemma compAuxGraph_root (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    (compAuxGraph hG hbridge hpq heven hcross hK).root = Sum.inr 0 := by simp [compAuxGraph]

@[simp] lemma compAuxGraph_armTargets (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    (compAuxGraph hG hbridge hpq heven hcross hK).armTargets =
      Sum.inl '' compPosAttachments G p q H K := by simp [compAuxGraph]

lemma inl_mem_edgeSet_compAuxGraph_iff (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) (e : Sym2 V) :
    Sum.inl e ∈ E((compAuxGraph hG hbridge hpq heven hcross hK).graph) ↔ e ∈ compRealEdges G K :=
  mem_auxEdges_inl

/-- `compAuxGraph` satisfies the ambient exit-completeness invariant `IsAmbientAux` on `V(K)`. -/
theorem compAuxGraph_isAmbientAux (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) :
    IsAmbientAux G (compAuxGraph hG hbridge hpq heven hcross hK) V(K) where
  root_notMem_inl := by rintro ⟨_, _, h⟩; cases h
  ordVerts_eq := by
    ext u; constructor
    · intro hu
      obtain ⟨x, rfl⟩ := (compAuxGraph hG hbridge hpq heven hcross hK).ordVerts_eq_inl hu
      rcases (compAuxGraph hG hbridge hpq heven hcross hK).ordVerts_subset hu with
        (h0 | ⟨y, hyK | hyS, heq⟩) | ⟨_, _, _, _, _, _, h⟩
      · cases h0
      · cases Sum.inl.inj heq; exact Or.inl ⟨x, hyK, rfl⟩
      · cases Sum.inl.inj heq; exact Or.inr ⟨x, hyS, rfl⟩
      · cases h
    · rintro (⟨x, hxK, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ((compAuxGraph hG hbridge hpq heven hcross hK).mem_ordVerts_inl_iff x).mpr
          ⟨Or.inl (Or.inr ⟨x, Or.inl hxK, rfl⟩), by simp⟩
      · exact ((compAuxGraph hG hbridge hpq heven hcross hK).mem_ordVerts_inl_iff s).mpr
          ⟨Or.inl (Or.inr ⟨s, Or.inr hs, rfl⟩), by simp⟩
  armTargets_notMem := fun s ⟨_, hs', heq⟩ hsK ↦ by
    cases Sum.inl.inj heq; exact notMem_core_of_mem_comp hK hsK hs'.1.1
  inl_edge_spec := fun e he ↦ by
    obtain ⟨x, hxK, y, hadj, rfl⟩ := compRealEdges_mem_iff.mp (mem_auxEdges_inl.mp he)
    have hxm := mapRealVert_of_notMem (G := G) (p := p) (q := q) (notMem_core_of_mem_comp hK hxK)
    by_cases hy0 : y ∈ V(H) ∧ attWeight G p q y = 0
    · right; refine ⟨x, hxK, ⟨mem_auxEdges_inl.mpr ⟨G.mem_edgeSet.mpr hadj, x, hxK, by simp⟩, by
        rw [compAuxGraph_root, auxEnds, Sym2.map_mk, hxm, mapRealVert_of_zero hy0.1 hy0.2]⟩,
        y, fun hyK ↦ notMem_core_of_mem_comp hK hyK hy0.1, hadj, rfl⟩
    · left; have hym := mapRealVert_of_not_zero (G := G) (p := p) (q := q) (H := H) hy0
      exact ⟨x, y, by simp, by simp,
        ⟨mem_auxEdges_inl.mpr ⟨G.mem_edgeSet.mpr hadj, x, hxK, by simp⟩,
          by rw [auxEnds, Sym2.map_mk, hxm, hym]⟩, hadj, rfl⟩
  exit_complete := fun x hxK y hadj ↦ by
    have hem : Sum.inl s(x, y) ∈ auxEdges G p q H K :=
      mem_auxEdges_inl.mpr ⟨G.mem_edgeSet.mpr hadj, x, hxK, by simp⟩
    have hxm := mapRealVert_of_notMem (G := G) (p := p) (q := q) (notMem_core_of_mem_comp hK hxK)
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · have hym : mapRealVert G p q H y = Sum.inl y := by
        rcases hc with hyK | ⟨_, hs, heq⟩
        · exact mapRealVert_of_notMem (notMem_core_of_mem_comp hK hyK)
        · cases Sum.inl.inj heq; exact mapRealVert_of_pos (by have := hs.2; omega)
      exact ⟨hem, by rw [auxEnds, Sym2.map_mk, hxm, hym]⟩
    · have hyS := (mem_comp_or_attachments_of_adj hK hxK hadj).resolve_left fun h ↦ hc (Or.inl h)
      have hw0 := by_contra fun hw ↦ hc (Or.inr ⟨y, ⟨hyS, Nat.one_le_iff_ne_zero.mpr hw⟩, rfl⟩)
      exact ⟨hem, by
        rw [compAuxGraph_root, auxEnds, Sym2.map_mk, hxm, mapRealVert_of_zero hyS.1 hw0]⟩

/-- Exact ordinary depth in `compAuxGraph`: `dist root (Sum.inl v) = attWeight G p q v`. -/
theorem compAuxGraph_dist_ordVert (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    {v : V} (hv : Sum.inl v ∈ (compAuxGraph hG hbridge hpq heven hcross hK).ordVerts) :
    (compAuxGraph hG hbridge hpq heven hcross hK).graph.dist
      (compAuxGraph hG hbridge hpq heven hcross hK).root (Sum.inl v) = attWeight G p q v :=
  (compAuxRawGraph_connected_and_dist hG hpq heven hcross hK).2 _
    ((compAuxGraph hG hbridge hpq heven hcross hK).ordVerts_subset hv)

private lemma compAuxGraph_ecc_le_of_bound (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H))) {k : ℕ}
    (hk : ∀ v ∈ V(K) ∪ compAttachments G H K, attWeight G p q v ≤ k) :
    (compAuxGraph hG hbridge hpq heven hcross hK).graph.ecc
      (compAuxGraph hG hbridge hpq heven hcross hK).root ≤ k := by
  let J := compAuxGraph hG hbridge hpq heven hcross hK; have : Finite V(J.graph) := J.finite_verts
  rw [J.connected.ecc_le_iff J.root_mem]; intro u hu
  change (compAuxRawGraph G p q hK).dist (Sum.inr 0) u ≤ k
  rw [(compAuxRawGraph_connected_and_dist hG hpq heven hcross hK).2 u hu]
  rcases hu with (rfl | ⟨v, hvK | hvS, rfl⟩) | ⟨s, hs, b, i, _, hil, rfl⟩
  · simp [auxLevel]
  · exact hk v (Or.inl hvK)
  · exact hk v (Or.inr hvS.1)
  · have hn : Sum.inr (armVertCode s b i) = armNode s b (attWeight G p q s) i := by
      simp [armNode, show i ≠ 0 by omega, hil]
    rw [hn, auxLevel_armNode G p q s b hil.le]; exact hil.le.trans (hk s (Or.inr hs.1))

/-- Root eccentricity of `compAuxGraph` on the `X`-side is at most `r + ε - 1`. -/
theorem compAuxGraph_ecc_le_of_partX (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    (hX : V(K) ∪ compAttachments G H K ⊆ partX G p q) :
    (compAuxGraph hG hbridge hpq heven hcross hK).graph.ecc
      (compAuxGraph hG hbridge hpq heven hcross hK).root ≤
      halfDiam G.diam + diamParity G.diam - 1 :=
  compAuxGraph_ecc_le_of_bound hG hbridge hpq heven hcross hK
    fun _ hv ↦ attWeight_le_on_partX hG (hX hv)

/-- Root eccentricity of `compAuxGraph` on the `Y`-side is at most `r`. -/
theorem compAuxGraph_ecc_le_of_partY (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e)
    (hp : p ∈ G.center) (hpq : G.dist p q = radNat G)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    (hcross : ∀ x ∈ partX G p q, ∀ y ∈ partY G p q, G.Adj x y → x ∈ V(H) ∧ y ∈ V(H))
    (hK : K.IsConnectedComponentOf ((Graph.ofSimpleGraph G).deleteVerts V(H)))
    (hY : V(K) ∪ compAttachments G H K ⊆ partY G p q) :
    (compAuxGraph hG hbridge hpq heven hcross hK).graph.ecc
      (compAuxGraph hG hbridge hpq heven hcross hK).root ≤ halfDiam G.diam :=
  compAuxGraph_ecc_le_of_bound hG hbridge hpq heven hcross hK fun _ hv ↦
    attWeight_le_on_partY hG hp (hY hv)

end CompAuxBuild
end ComponentAttachments
end Papers.arxiv_2610_09648
