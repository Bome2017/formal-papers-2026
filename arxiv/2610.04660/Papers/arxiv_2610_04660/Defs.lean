module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OrientedDiameter
public import PaperLib.Combinatorics.Domination.StepDomination
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Shared Definitions and Basic Bounds for Asymptotic Maximum Oriented Diameter

Foundational definitions and reusable metric/connectivity inequalities for the formalization of
Ai, Feng, Lei, and Ren, *The asymptotic maximum oriented diameter of graphs* (`arXiv:2610.04660`).

## Main declarations

- `Papers.arxiv_2610_04660.edgeMinCycleLen`: extended length of a shortest cycle containing a
  given edge `e` (equal to `⊤` if `e` is a bridge or non-edge).
- `Papers.arxiv_2610_04660.etaParam`: the maximum over edges `e` of `G` of `edgeMinCycleLen G e`.
- `Papers.arxiv_2610_04660.maxOrientedDiamSet`,
  `Papers.arxiv_2610_04660.maxOrientedDiam`: the extremal function `f(d)`, the maximum
  oriented diameter over finite connected bridgeless graphs of diameter `d`.
- `Papers.arxiv_2610_04660.IsSetEar`, `Papers.arxiv_2610_04660.IsAnchoredEar`,
  `Papers.arxiv_2610_04660.minAnchoredEarLen`: `(A, e)`-ear predicates and shortest ear length.
- `Papers.arxiv_2610_04660.radius_toNat_le_diam`,
  `Papers.arxiv_2610_04660.upper_bound_quadratic_arith`,
  `Papers.arxiv_2610_04660.upper_bound_quadratic_real`: metric and quadratic bound lemmas.

## Source correspondence

Corresponds to Section 1 (Introduction, definitions of $\ell_G(e)$, $\eta(G)$, $f(d)$) and
Section 2 (ear definitions) of `new4__2_.tex` (`arXiv:2610.04660`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Finset

section EdgeCycleInvariant

variable {V W : Type*}

/-- Extended length `ℓ_G(e) : ℕ∞` of a shortest simple cycle in `G` containing `e` (`⊤` when
no cycle contains `e`). -/
noncomputable def edgeMinCycleLen (G : SimpleGraph V) (e : Sym2 V) : ℕ∞ :=
  ⨅ (u : V) (c : G.Walk u u) (_ : c.IsCycle) (_ : e ∈ c.edges), (c.length : ℕ∞)

/-- Definitional unfolding of `edgeMinCycleLen`. -/
theorem edgeMinCycleLen_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeMinCycleLen G e =
      ⨅ (u : V) (c : G.Walk u u) (_ : c.IsCycle) (_ : e ∈ c.edges), (c.length : ℕ∞) := by
  rw [edgeMinCycleLen]

/-- Characterization of lower bounds on `edgeMinCycleLen G e`. -/
@[simp, grind =]
theorem le_edgeMinCycleLen_iff {G : SimpleGraph V} {e : Sym2 V} {n : ℕ∞} :
    n ≤ edgeMinCycleLen G e ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → e ∈ c.edges → n ≤ c.length := by
  simp [edgeMinCycleLen_def]

/-- Any cycle `c` containing `e` bounds `edgeMinCycleLen G e` from above by `c.length`. -/
theorem edgeMinCycleLen_le_of_isCycle {G : SimpleGraph V} {e : Sym2 V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (he : e ∈ c.edges) :
    edgeMinCycleLen G e ≤ c.length :=
  iInf₂_le_of_le u c (iInf₂_le hc he)

/-- Every cycle in a simple graph has length at least `3`, so `3 ≤ edgeMinCycleLen G e`. -/
theorem three_le_edgeMinCycleLen (G : SimpleGraph V) (e : Sym2 V) :
    3 ≤ edgeMinCycleLen G e := by
  rw [le_edgeMinCycleLen_iff]
  intro u c hc _
  exact_mod_cast hc.three_le_length

/-- A bridge `e` lies in no cycle, so `edgeMinCycleLen G e = ⊤`. -/
theorem edgeMinCycleLen_eq_top_of_isBridge {G : SimpleGraph V} {e : Sym2 V}
    (hb : G.IsBridge e) : edgeMinCycleLen G e = ⊤ := by
  rw [eq_top_iff, le_edgeMinCycleLen_iff]
  intro u c hc hce
  exact absurd hce (hb.notMem_edges_of_isCycle hc)

/-- If `e ∈ G.edgeSet` is not a bridge, some cycle containing `e` attains `edgeMinCycleLen G e`,
and in particular `edgeMinCycleLen G e ≠ ⊤`. -/
theorem exists_isCycle_length_eq_edgeMinCycleLen {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnb : ¬ G.IsBridge e) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ e ∈ c.edges ∧ (c.length : ℕ∞) = edgeMinCycleLen G e := by
  classical
  have hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges := by
    by_contra hnone
    push Not at hnone
    exact hnb ((G.isBridge_iff_forall_cycle_notMem he).mpr fun u c hc ↦ hnone u c hc)
  let S : Set ℕ := {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧ c.length = k}
  have hSne : S.Nonempty := by
    obtain ⟨u, c, hc, hce⟩ := hex
    exact ⟨c.length, u, c, hc, hce, rfl⟩
  obtain ⟨u, c, hc, hce, hclen⟩ := Nat.find_spec hSne
  refine ⟨u, c, hc, hce, le_antisymm ?_ (edgeMinCycleLen_le_of_isCycle hc hce)⟩
  rw [hclen, le_edgeMinCycleLen_iff]
  intro w p hp hpe
  exact Nat.cast_le.mpr (Nat.find_min' hSne ⟨w, p, hp, hpe, rfl⟩)

/-- If `e ∈ G.edgeSet` is not a bridge, `edgeMinCycleLen G e ≠ ⊤`. -/
theorem edgeMinCycleLen_ne_top {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnb : ¬ G.IsBridge e) : edgeMinCycleLen G e ≠ ⊤ := by
  obtain ⟨u, c, _, _, hlen⟩ := exists_isCycle_length_eq_edgeMinCycleLen he hnb
  rw [← hlen]
  exact ENat.natCast_ne_top _

/-- On a finite vertex type, if `e ∈ G.edgeSet` is not a bridge, then
`edgeMinCycleLen G e ≤ Fintype.card V`. -/
theorem edgeMinCycleLen_le_card [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hnb : ¬ G.IsBridge e) :
    edgeMinCycleLen G e ≤ Fintype.card V := by
  classical
  obtain ⟨u, c, hc, hce, hlen⟩ := exists_isCycle_length_eq_edgeMinCycleLen he hnb
  rw [← hlen, Nat.cast_le]
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hsub : c.support.tail.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hcard : c.support.tail.length ≤ Fintype.card V := by
    simpa [List.toFinset_card_of_nodup hnodup] using Finset.card_le_card hsub
  have hlen_tail : c.support.tail.length = c.length := by
    have := c.length_support
    cases hsupp : c.support with
    | nil => simp [Walk.support_ne_nil] at hsupp
    | cons _ tl => simp [hsupp] at this ⊢; omega
  omega

/-- Graph isomorphisms preserve `edgeMinCycleLen`. -/
theorem iso_edgeMinCycleLen_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (e : Sym2 V) : edgeMinCycleLen H (e.map φ) = edgeMinCycleLen G e := by
  refine le_antisymm ?_ ?_
  · rw [le_edgeMinCycleLen_iff]
    intro u c hc hce
    let c' : H.Walk (φ u) (φ u) := c.map φ.toHom
    have hc' : c'.IsCycle := hc.map φ.injective
    have hce' : e.map φ ∈ c'.edges := by
      rw [Walk.edges_map]
      exact List.mem_map_of_mem hce
    simpa [c'] using edgeMinCycleLen_le_of_isCycle hc' hce'
  · rw [le_edgeMinCycleLen_iff]
    intro v c hc hce
    let c' : G.Walk (φ.symm v) (φ.symm v) := c.map φ.symm.toHom
    have hc' : c'.IsCycle := hc.map φ.symm.injective
    have hce' : e ∈ c'.edges := by
      rw [Walk.edges_map]
      refine List.mem_map.mpr ⟨e.map φ, hce, ?_⟩
      induction e using Sym2.ind with | _ a b => simp
    simpa [c'] using edgeMinCycleLen_le_of_isCycle hc' hce'

/-- The cycle-length parameter `η(G) := max_{e ∈ E(G)} ℓ_G(e)` (`0` when `G` has no edges or
when `ℓ_G(e) = ⊤` for some edge). -/
noncomputable def etaParam (G : SimpleGraph V) : ℕ :=
  (⨆ (e : Sym2 V) (_ : e ∈ G.edgeSet), edgeMinCycleLen G e).toNat

/-- Definitional unfolding of `etaParam`. -/
theorem etaParam_def (G : SimpleGraph V) :
    etaParam G = (⨆ (e : Sym2 V) (_ : e ∈ G.edgeSet), edgeMinCycleLen G e).toNat := by
  rw [etaParam]

/-- On a finite bridgeless graph, `(etaParam G : ℕ∞)` equals the extended supremum
`⨆ e ∈ G.edgeSet, edgeMinCycleLen G e`. -/
theorem natCast_etaParam_eq_iSup [Finite V] {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2) :
    (etaParam G : ℕ∞) = ⨆ (e : Sym2 V) (_ : e ∈ G.edgeSet), edgeMinCycleLen G e := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [etaParam_def]
  refine ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) ?_)
  refine iSup₂_le fun e he ↦ ?_
  exact edgeMinCycleLen_le_card he (isEdgeConnected_two_iff_forall_not_isBridge.mp hbr e)

/-- On a finite bridgeless graph, every edge `e ∈ G.edgeSet` satisfies
`edgeMinCycleLen G e ≤ etaParam G`. -/
theorem edgeMinCycleLen_le_etaParam [Finite V] {G : SimpleGraph V}
    (hbr : G.IsEdgeConnected 2) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeMinCycleLen G e ≤ etaParam G := by
  rw [natCast_etaParam_eq_iSup hbr]
  exact le_iSup₂ (f := fun e _ ↦ edgeMinCycleLen G e) e he

/-- Every finite connected bridgeless graph on at least two vertices has `3 ≤ etaParam G`. -/
theorem three_le_etaParam [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbr : G.IsEdgeConnected 2) : 3 ≤ etaParam G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn u v
  have hp_not_nil : ¬ p.Nil := Walk.not_nil_of_ne huv
  have he : (p.firstDart hp_not_nil).edge ∈ G.edgeSet :=
    p.edges_subset_edgeSet (Walk.edge_mem_edges_of_mem_darts (Walk.firstDart_mem_darts hp_not_nil))
  rw [← Nat.cast_le (α := ℕ∞)]
  exact (three_le_edgeMinCycleLen G _).trans (edgeMinCycleLen_le_etaParam hbr he)

/-- On a finite bridgeless graph, `etaParam G ≤ Fintype.card V`. -/
theorem etaParam_le_card [Fintype V] {G : SimpleGraph V} (hbr : G.IsEdgeConnected 2) :
    etaParam G ≤ Fintype.card V := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_etaParam_eq_iSup hbr]
  exact iSup₂_le fun e he ↦ edgeMinCycleLen_le_card he
    (isEdgeConnected_two_iff_forall_not_isBridge.mp hbr e)

/-- Graph isomorphisms preserve `etaParam`. -/
theorem iso_etaParam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    etaParam H = etaParam G := by
  rw [etaParam_def, etaParam_def]
  congr 1
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) (iSup₂_le fun e he ↦ ?_)
  · let e := f.map φ.symm
    have he : e ∈ G.edgeSet := by
      induction f using Sym2.ind with
      | _ u v => exact φ.symm.map_adj_iff.mpr hf
    have hmap : e.map φ = f := by
      induction f using Sym2.ind with | _ u v => simp [e]
    rw [← hmap, iso_edgeMinCycleLen_eq φ e]
    exact le_iSup₂ (f := fun x _ ↦ edgeMinCycleLen G x) e he
  · have hf : e.map φ ∈ H.edgeSet := by
      induction e using Sym2.ind with
      | _ u v => exact φ.map_adj_iff.mpr he
    rw [← iso_edgeMinCycleLen_eq φ e]
    exact le_iSup₂ (f := fun x _ ↦ edgeMinCycleLen H x) (e.map φ) hf

end EdgeCycleInvariant

section ExtremalParameter

/-- The set of oriented diameters `G.orientedDiam` realized by finite connected bridgeless graphs
of diameter `d` (represented canonically on `Fin n`). -/
def maxOrientedDiamSet (d : ℕ) : Set ℕ :=
  {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected ∧ G.IsEdgeConnected 2 ∧ G.diam = d ∧ G.orientedDiam = k}

/-- Definitional unfolding of `maxOrientedDiamSet`. -/
theorem maxOrientedDiamSet_def (d : ℕ) :
    maxOrientedDiamSet d =
      {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected ∧ G.IsEdgeConnected 2 ∧ G.diam = d ∧ G.orientedDiam = k} := by
  rw [maxOrientedDiamSet]

/-- Membership characterization for `maxOrientedDiamSet`. -/
@[simp, grind =]
theorem mem_maxOrientedDiamSet_iff {d k : ℕ} :
    k ∈ maxOrientedDiamSet d ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected ∧ G.IsEdgeConnected 2 ∧ G.diam = d ∧ G.orientedDiam = k := by
  rw [maxOrientedDiamSet_def]; rfl

/-- The extremal function `f(d)`: the maximum oriented diameter among all finite connected
bridgeless graphs of diameter `d` (`0` if the set is empty or unbounded). -/
noncomputable def maxOrientedDiam (d : ℕ) : ℕ :=
  sSup (maxOrientedDiamSet d)

/-- Definitional unfolding of `maxOrientedDiam`. -/
theorem maxOrientedDiam_def (d : ℕ) : maxOrientedDiam d = sSup (maxOrientedDiamSet d) := by
  rw [maxOrientedDiam]

/-- Any finite connected bridgeless graph `G` on an arbitrary vertex type `V : Type*` realizes a
point in `maxOrientedDiamSet G.diam`. -/
theorem orientedDiam_mem_maxOrientedDiamSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbr : G.IsEdgeConnected 2) :
    G.orientedDiam ∈ maxOrientedDiamSet G.diam := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  have hconn' : G'.Connected := φ.connected_iff.mp hconn
  have hbr' : G'.IsEdgeConnected 2 := by
    rw [← SimpleGraph.orientedEdiam_ne_top_iff, ← φ.orientedEdiam_eq,
      SimpleGraph.orientedEdiam_ne_top_iff]
    exact hbr
  exact ⟨Fintype.card V, G', hconn', hbr', φ.diam_eq, φ.orientedDiam_eq.symm⟩

/-- Provided `maxOrientedDiamSet G.diam` is bounded above, every finite connected bridgeless
graph `G` has `G.orientedDiam ≤ maxOrientedDiam G.diam`. -/
theorem orientedDiam_le_maxOrientedDiam {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbr : G.IsEdgeConnected 2)
    (hbdd : BddAbove (maxOrientedDiamSet G.diam)) :
    G.orientedDiam ≤ maxOrientedDiam G.diam :=
  le_csSup hbdd (orientedDiam_mem_maxOrientedDiamSet hconn hbr)

/-- Upper bound on `maxOrientedDiam d` from a uniform upper bound on `maxOrientedDiamSet d`. -/
theorem maxOrientedDiam_le_of_forall {d M : ℕ}
    (hne : (maxOrientedDiamSet d).Nonempty)
    (hbound : ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)),
      G.Connected → G.IsEdgeConnected 2 → G.diam = d → G.orientedDiam ≤ M) :
    maxOrientedDiam d ≤ M := by
  rw [maxOrientedDiam_def]
  refine csSup_le hne ?_
  rintro k ⟨n, G, hconn, hbr, hdiam, rfl⟩
  exact hbound G hconn hbr hdiam

end ExtremalParameter

section EarPredicates

variable {V : Type*}

/-- A walk `p : G.Walk a b` is an `A`-ear if its endpoints `a, b` belong to `A`, all internal
vertices lie outside `A`, and either `a ≠ b` and `p` is a simple path, or `a = b` and `p` is a
simple cycle meeting `A` only at `a`. -/
def IsSetEar (G : SimpleGraph V) (A : Set V) {a b : V} (p : G.Walk a b) : Prop :=
  a ∈ A ∧ b ∈ A ∧ (∀ h : a = b, (p.copy rfl h.symm).IsCycle) ∧ (a ≠ b → p.IsPath) ∧
    ∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∉ A

/-- Definitional unfolding of `IsSetEar`. -/
theorem isSetEar_def (G : SimpleGraph V) (A : Set V) {a b : V} (p : G.Walk a b) :
    IsSetEar G A p =
      (a ∈ A ∧ b ∈ A ∧ (∀ h : a = b, (p.copy rfl h.symm).IsCycle) ∧ (a ≠ b → p.IsPath) ∧
        ∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∉ A) := by
  rw [IsSetEar]

/-- Characterization of `IsSetEar`. -/
@[simp, grind =]
theorem isSetEar_iff {G : SimpleGraph V} {A : Set V} {a b : V} {p : G.Walk a b} :
    IsSetEar G A p ↔
      a ∈ A ∧ b ∈ A ∧ (∀ h : a = b, (p.copy rfl h.symm).IsCycle) ∧ (a ≠ b → p.IsPath) ∧
        ∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∉ A := by
  rw [isSetEar_def]

/-- Every `A`-ear is a trail of length at least `1` (in fact at least `2` when anchored). -/
theorem IsSetEar.isTrail {G : SimpleGraph V} {A : Set V} {a b : V} {p : G.Walk a b}
    (hp : IsSetEar G A p) : p.IsTrail := by
  rw [isSetEar_iff] at hp
  rcases eq_or_ne a b with rfl | hab
  · simpa using (hp.2.2.1 rfl).isTrail
  · exact (hp.2.2.2.1 hab).isTrail

/-- Every `A`-ear is non-nil. -/
theorem IsSetEar.not_nil {G : SimpleGraph V} {A : Set V} {a b : V} {p : G.Walk a b}
    (hp : IsSetEar G A p) : ¬ p.Nil := by
  rw [isSetEar_iff] at hp
  rcases eq_or_ne a b with rfl | hab
  · simpa using (hp.2.2.1 rfl).not_nil
  · exact Walk.not_nil_of_ne hab

/-- Every `A`-ear has `dropLast` a simple path. -/
theorem IsSetEar.isPath_dropLast {G : SimpleGraph V} {A : Set V} {a b : V} {p : G.Walk a b}
    (hp : IsSetEar G A p) : p.dropLast.IsPath := by
  rw [isSetEar_iff] at hp
  rcases eq_or_ne a b with rfl | hab
  · simpa using (hp.2.2.1 rfl).isPath_dropLast
  · exact (hp.2.2.2.1 hab).dropLast

/-- Reversing an `A`-ear yields an `A`-ear. -/
theorem IsSetEar.reverse {G : SimpleGraph V} {A : Set V} {a b : V} {p : G.Walk a b}
    (hp : IsSetEar G A p) : IsSetEar G A p.reverse := by
  rw [isSetEar_iff] at hp ⊢
  refine ⟨hp.2.1, hp.1, fun hba ↦ ?_, fun hba ↦ ?_, fun i hi0 hilt ↦ ?_⟩
  · subst hba
    simpa using (hp.2.2.1 rfl).reverse
  · exact (hp.2.2.2.1 hba.symm).reverse
  · rw [Walk.length_reverse] at hilt
    rw [Walk.getVert_reverse p i]
    exact hp.2.2.2.2 (p.length - i) (by omega) (by omega)

/-- An `(A, av)`-ear is an `A`-ear starting at `a ∈ A` whose second vertex is `v ∉ A`. -/
def IsAnchoredEar (G : SimpleGraph V) (A : Set V) (a v : V) {b : V} (p : G.Walk a b) : Prop :=
  IsSetEar G A p ∧ v ∉ A ∧ p.getVert 1 = v

/-- Definitional unfolding of `IsAnchoredEar`. -/
theorem isAnchoredEar_def (G : SimpleGraph V) (A : Set V) (a v : V) {b : V} (p : G.Walk a b) :
    IsAnchoredEar G A a v p = (IsSetEar G A p ∧ v ∉ A ∧ p.getVert 1 = v) := by
  rw [IsAnchoredEar]

/-- Characterization of `IsAnchoredEar`. -/
@[simp, grind =]
theorem isAnchoredEar_iff {G : SimpleGraph V} {A : Set V} {a v b : V} {p : G.Walk a b} :
    IsAnchoredEar G A a v p ↔ IsSetEar G A p ∧ v ∉ A ∧ p.getVert 1 = v := by
  rw [isAnchoredEar_def]

/-- Every `(A, av)`-ear has length at least `2`. -/
theorem IsAnchoredEar.two_le_length {G : SimpleGraph V} {A : Set V} {a v b : V}
    {p : G.Walk a b} (hp : IsAnchoredEar G A a v p) : 2 ≤ p.length := by
  rw [isAnchoredEar_iff] at hp
  have h1 : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp hp.1.not_nil
  rcases Nat.eq_or_lt_of_le h1 with hlen1 | hgt1
  · have hget : p.getVert 1 = b := by
      have hlen : p.getVert p.length = b := Walk.getVert_length p
      rwa [← hlen1] at hlen
    exact absurd ((hget.symm.trans hp.2.2) ▸ hp.1.2.1) hp.2.1
  · exact hgt1

/-- Extended minimum length of an `(A, av)`-ear in `G`. -/
noncomputable def minAnchoredEarLen (G : SimpleGraph V) (A : Set V) (a v : V) : ℕ∞ :=
  ⨅ (b : V) (p : G.Walk a b) (_ : IsAnchoredEar G A a v p), (p.length : ℕ∞)

/-- Definitional unfolding of `minAnchoredEarLen`. -/
theorem minAnchoredEarLen_def (G : SimpleGraph V) (A : Set V) (a v : V) :
    minAnchoredEarLen G A a v =
      ⨅ (b : V) (p : G.Walk a b) (_ : IsAnchoredEar G A a v p), (p.length : ℕ∞) := by
  rw [minAnchoredEarLen]

/-- Any `(A, av)`-ear bounds `minAnchoredEarLen G A a v` from above. -/
theorem minAnchoredEarLen_le {G : SimpleGraph V} {A : Set V} {a v b : V}
    {p : G.Walk a b} (hp : IsAnchoredEar G A a v p) :
    minAnchoredEarLen G A a v ≤ p.length := by
  rw [minAnchoredEarLen_def]
  exact iInf₂_le_of_le b p (iInf_le _ hp)

end EarPredicates

section MetricAndArithmeticHelpers

variable {V : Type*}

/-- On a finite connected nontrivial graph, `G.diam ≠ 0` and `G.ediam = (G.diam : ℕ∞)`. -/
theorem diam_pos_of_connected [Finite V] [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) :
    0 < G.diam := by
  have : Nonempty V := hconn.nonempty
  have hed : G.ediam ≠ 0 := G.ediam_ne_zero
  have htop : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  exact Nat.pos_of_ne_zero (G.diam_ne_zero_of_ediam_ne_top htop)

/-- On a finite connected graph, `G.radius.toNat ≤ G.diam`. -/
theorem radius_toNat_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.radius.toNat ≤ G.diam := by
  have : Nonempty V := hconn.nonempty
  exact ENat.toNat_le_toNat G.radius_le_ediam (G.connected_iff_ediam_ne_top.mp hconn)

/-- On a finite connected graph, `G.diam ≤ 2 * G.radius.toNat`. -/
theorem diam_le_two_mul_radius_toNat [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam ≤ 2 * G.radius.toNat := by
  have : Nonempty V := hconn.nonempty
  have hrad_ne_top : G.radius ≠ ⊤ := SimpleGraph.radius_ne_top_iff.mpr hconn
  rw [← Nat.cast_le (α := ℕ∞), G.natCast_diam_eq_ediam_iff.mpr
    (G.connected_iff_ediam_ne_top.mp hconn), Nat.cast_mul, Nat.cast_ofNat,
    ENat.natCast_toNat hrad_ne_top]
  exact G.ediam_le_two_mul_radius

/-- Integer arithmetic bound: for `ρ ≤ d` and `R = d / 2`,
`2 * (2 * R * (R + 1) + 6 * ρ) ≤ d ^ 2 + 14 * d`. -/
theorem upper_bound_quadratic_arith {d ρ : ℕ} (hρ : ρ ≤ d) :
    2 * (2 * (d / 2) * (d / 2 + 1) + 6 * ρ) ≤ d ^ 2 + 14 * d := by
  have hd : 2 * (d / 2) ≤ d := by omega
  calc
    2 * (2 * (d / 2) * (d / 2 + 1) + 6 * ρ)
      = (2 * (d / 2)) * (2 * (d / 2) + 2) + 12 * ρ := by ring
    _ ≤ d * (d + 2) + 12 * d := by
        gcongr
    _ = d ^ 2 + 14 * d := by ring

/-- Real-valued form of the upper bound:
`2 * (d / 2) * (d / 2 + 1) + 6 * ρ ≤ (d : ℝ) ^ 2 / 2 + 7 * d` whenever `ρ ≤ d`. -/
theorem upper_bound_quadratic_real {d ρ : ℕ} (hρ : ρ ≤ d) :
    ((2 * (d / 2) * (d / 2 + 1) + 6 * ρ : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 / 2 + 7 * (d : ℝ) := by
  have h0 : 2 * (2 * (d / 2) * (d / 2 + 1) + 6 * ρ) ≤ d ^ 2 + 14 * d :=
    upper_bound_quadratic_arith hρ
  have h1 : ((2 * (2 * (d / 2) * (d / 2 + 1) + 6 * ρ) : ℕ) : ℝ) ≤
      ((d ^ 2 + 14 * d : ℕ) : ℝ) := by exact_mod_cast h0
  push_cast at h1 ⊢
  linarith

/-- Lower-bound / upper-bound sum comparison: `2 * ∑ i ∈ Icc 1 R, min (2 * i) m ≤ 2 * R * (R + 1)`.
-/
theorem two_mul_sum_min_le (R m : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 R, min (2 * i) m ≤ 2 * R * (R + 1) := by
  have hle : ∑ i ∈ Finset.Icc 1 R, min (2 * i) m ≤ ∑ i ∈ Finset.Icc 1 R, 2 * i :=
    Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.Icc 1 n, (2 * i) = 2 * n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), mul_add, ih]
      ring
  calc
    2 * ∑ i ∈ Finset.Icc 1 R, min (2 * i) m
      ≤ 2 * ∑ i ∈ Finset.Icc 1 R, (2 * i) := Nat.mul_le_mul_left 2 hle
    _ = 2 * R * (R + 1) := hsum R

end MetricAndArithmeticHelpers

end Papers.arxiv_2610_04660

end
