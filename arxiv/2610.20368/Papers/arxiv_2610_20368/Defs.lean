module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Kemp–Ramgoolam Degeneracy Graphs, Ancestor Paths, and Survival Sets

Formalizes the combinatorial foundations of Kemp–Ramgoolam degeneracy graphs, successive-block
node ordering, ancestor paths, path order, continuation-survival sets
$S^{(i)}_{[d_{i+1},\dots,d_L]}$, admissible child sets $R_i(v_{i-1}; d_{i+1},\dots,d_L)$, and the
explicit child-count profile constructor under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20368.DegeneracyGraph`: layered rooted tree $\Gamma$ with layers
  $V_0, \dots, V_L$, successive-block monotone parent maps, and non-empty child fibers.
- `Papers.arxiv_2610_20368.DegeneracyGraph.children`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.Siblings`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.ancestor`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.lt_iff_pathOrder`: child sets, sibling relation,
  root-to-leaf ancestor paths, and equivalence between integer order on $V_L$ and path order.
- `Papers.arxiv_2610_20368.DegeneracyGraph.survivingSet`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.survivingSet_anti`,
  `Papers.arxiv_2610_20368.DegeneracyGraph.admissibleChildren`: backward-recursive survival sets
  $S^{(i)}_{[d_{i+1},\dots,d_L]}$, coordinatewise antitonicity, and admissible child sets
  $R_i(v_{i-1}; d_{i+1},\dots,d_L)$.
- `Papers.arxiv_2610_20368.DegeneracyGraph.ofChildCounts`: explicit constructor building a
  degeneracy graph from positive child-count profiles.

## Source correspondence

Formalizes `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:ordconv` and the
graph-set preliminaries of Section `sec:admchld`:
- `sec:ordconv`: `DegeneracyGraph`, `DegeneracyGraph.children`, `DegeneracyGraph.Siblings`,
  `DegeneracyGraph.ofChildCounts`, `DegeneracyGraph.card_children_ofChildCounts`.
- `eq:path` and path order (`sec:admchld`): `DegeneracyGraph.ancestor`,
  `DegeneracyGraph.lt_iff_pathOrder`.
- `eq:SLm1`, `eq:Si`, `eq:R1`, `eq:Ri`, `eq:RL`, `eq:Smonotonicity`:
  `DegeneracyGraph.survivingSet`, `DegeneracyGraph.survivingSet_anti`,
  `DegeneracyGraph.admissibleChildren`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20368

/-! ### Continuation-tuple head/tail combinators and finite-set rank helpers -/

section Helpers

/-- First coordinate $d_{j+1}$ of a continuation tuple $d \in A^{L - j}$ at layer $j < L$. -/
def contHead {L : ℕ} {α : Type*} (j : Fin L) (d : Fin (L - j.castSucc.1) → α) : α :=
  d ⟨0, by simp only [Fin.val_castSucc]; exact Nat.sub_pos_of_lt j.isLt⟩

theorem contHead_def {L : ℕ} {α : Type*} (j : Fin L) (d : Fin (L - j.castSucc.1) → α) :
    contHead j d = d ⟨0, by simp only [Fin.val_castSucc]; exact Nat.sub_pos_of_lt j.isLt⟩ := by
  rfl

theorem contHead_apply {L : ℕ} {α : Type*} (j : Fin L) (d : Fin (L - j.castSucc.1) → α) :
    contHead j d = d ⟨0, by simp only [Fin.val_castSucc]; exact Nat.sub_pos_of_lt j.isLt⟩ := by
  rfl

/-- Tail $(d_{j+2}, \dots, d_L) \in A^{L - (j + 1)}$ of a continuation tuple $d \in A^{L - j}$. -/
def contTail {L : ℕ} {α : Type*} (j : Fin L) (d : Fin (L - j.castSucc.1) → α) :
    Fin (L - j.succ.1) → α :=
  fun r ↦ d ⟨r.1 + 1, by
    have hj := j.isLt
    have hr := r.isLt
    simp only [Fin.val_succ, Fin.val_castSucc] at hr ⊢
    omega⟩

theorem contTail_def {L : ℕ} {α : Type*} (j : Fin L) (d : Fin (L - j.castSucc.1) → α) :
    contTail j d = fun r ↦ d ⟨r.1 + 1, by
      have hj := j.isLt; have hr := r.isLt
      simp only [Fin.val_succ, Fin.val_castSucc] at hr ⊢; omega⟩ := by
  rfl

@[simp]
theorem contTail_apply {L : ℕ} {α : Type*} (j : Fin L) (d : Fin (L - j.castSucc.1) → α)
    (r : Fin (L - j.succ.1)) :
    contTail j d r = d ⟨r.1 + 1, by
      have hj := j.isLt; have hr := r.isLt
      simp only [Fin.val_succ, Fin.val_castSucc] at hr ⊢; omega⟩ := by
  rfl

/-- Prepends a head coordinate $h$ to a tail tuple $t \in A^{L - (j + 1)}$ to form a tuple in
$A^{L - j}$. -/
def contCons {L : ℕ} {α : Type*} (j : Fin L) (h : α) (t : Fin (L - j.succ.1) → α) :
    Fin (L - j.castSucc.1) → α :=
  fun r ↦ if hr : r.1 = 0 then h else t ⟨r.1 - 1, by
    have hj := j.isLt; have hrlt := r.isLt
    simp only [Fin.val_succ, Fin.val_castSucc] at hrlt ⊢; omega⟩

theorem contCons_def {L : ℕ} {α : Type*} (j : Fin L) (h : α) (t : Fin (L - j.succ.1) → α) :
    contCons j h t = fun r ↦ if hr : r.1 = 0 then h else t ⟨r.1 - 1, by
      have hj := j.isLt; have hrlt := r.isLt
      simp only [Fin.val_succ, Fin.val_castSucc] at hrlt ⊢; omega⟩ := by
  rfl

@[simp]
theorem contCons_zero {L : ℕ} {α : Type*} (j : Fin L) (h : α) (t : Fin (L - j.succ.1) → α)
    (h0 : 0 < L - j.castSucc.1) :
    contCons j h t ⟨0, h0⟩ = h := by
  simp [contCons]

@[simp]
theorem contCons_succ {L : ℕ} {α : Type*} (j : Fin L) (h : α) (t : Fin (L - j.succ.1) → α)
    (r : Fin (L - j.succ.1)) (hr : r.1 + 1 < L - j.castSucc.1) :
    contCons j h t ⟨r.1 + 1, hr⟩ = t r := by
  simp [contCons]

@[simp]
theorem contHead_contCons {L : ℕ} {α : Type*} (j : Fin L) (h : α)
    (t : Fin (L - j.succ.1) → α) :
    contHead j (contCons j h t) = h := by
  simp [contHead, contCons]

@[simp]
theorem contTail_contCons {L : ℕ} {α : Type*} (j : Fin L) (h : α)
    (t : Fin (L - j.succ.1) → α) :
    contTail j (contCons j h t) = t := by
  ext r
  simp [contTail, contCons]

@[simp]
theorem contCons_contHead_contTail {L : ℕ} {α : Type*} (j : Fin L)
    (d : Fin (L - j.castSucc.1) → α) :
    contCons j (contHead j d) (contTail j d) = d := by
  ext ⟨r, hr⟩
  rcases r with _ | r
  · simp [contHead, contCons]
  · simp [contTail, contCons]

/-- Zero-based order rank $|\{y \in s : y < x\}|$ of an element $x$ in a finite linearly ordered
set $s$. -/
def ordRank {α : Type*} [LinearOrder α] (s : Finset α) (x : α) : ℕ :=
  (s.filter (· < x)).card

theorem ordRank_def {α : Type*} [LinearOrder α] (s : Finset α) (x : α) :
    ordRank s x = (s.filter (· < x)).card := by
  rfl

theorem ordRank_apply {α : Type*} [LinearOrder α] (s : Finset α) (x : α) :
    ordRank s x = (s.filter (· < x)).card := by
  rfl

/-- The rank of any element $x \in s$ is strictly less than $|s|$. -/
theorem ordRank_lt_card {α : Type*} [LinearOrder α] {s : Finset α} {x : α} (hx : x ∈ s) :
    ordRank s x < s.card := by
  rw [ordRank_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq
  have hx' : x ∈ s.filter (· < x) := hEq.symm ▸ hx
  exact lt_irrefl x (Finset.mem_filter.mp hx').2

/-- Evaluating `ordRank s` on the $k$-th element of $s$ recovers $k$. -/
@[simp]
theorem ordRank_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) (k : Fin s.card) :
    ordRank s (s.orderEmbOfFin rfl k) = k.1 := by
  rw [ordRank_def]
  have hEq : s.filter (· < s.orderEmbOfFin rfl k) =
      (Finset.Iio k).map (s.orderEmbOfFin rfl).toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    refine ⟨fun ⟨hy, hlt⟩ ↦ ?_, ?_⟩
    · obtain ⟨j, hjEq⟩ := (s.orderIsoOfFin rfl).surjective ⟨y, hy⟩
      have hyEq : s.orderEmbOfFin rfl j = y := congrArg Subtype.val hjEq
      exact ⟨j, (s.orderEmbOfFin rfl).lt_iff_lt.mp (hyEq.symm ▸ hlt), hyEq⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s rfl j, (s.orderEmbOfFin rfl).lt_iff_lt.mpr hj⟩
  rw [hEq, Finset.card_map, Fin.card_Iio]

/-- Selecting the `(ordRank s x)`-th element of $s$ for $x \in s$ recovers $x$. -/
@[simp]
theorem orderEmbOfFin_ordRank {α : Type*} [LinearOrder α] {s : Finset α} {x : α} (hx : x ∈ s) :
    s.orderEmbOfFin rfl ⟨ordRank s x, ordRank_lt_card hx⟩ = x := by
  obtain ⟨k, hk⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
  have hkx : s.orderEmbOfFin rfl k = x := congrArg Subtype.val hk
  have hkEq : (⟨ordRank s x, ordRank_lt_card hx⟩ : Fin s.card) = k := by
    ext
    dsimp only
    rw [← hkx, ordRank_orderEmbOfFin]
  rw [hkEq]
  exact hkx

/-- `ordRank s` is strictly monotone on elements of $s$. -/
theorem ordRank_strictMonoOn {α : Type*} [LinearOrder α] (s : Finset α) :
    StrictMonoOn (ordRank s) s := by
  intro x hx y hy hxy
  have h1 := orderEmbOfFin_ordRank hx
  have h2 := orderEmbOfFin_ordRank hy
  rw [← h1, ← h2, (s.orderEmbOfFin rfl).lt_iff_lt, Fin.lt_def] at hxy
  exact hxy

end Helpers

/-! ### Kemp–Ramgoolam degeneracy graphs, paths, and path order -/

/-- A **Kemp–Ramgoolam degeneracy graph** with $L$ layers $V_0, V_1, \dots, V_L$, where $V_0$ has a
single root node, each node in $V_{i+1}$ has a unique parent in $V_i$, every node in $V_i$
($i < L$) has at least one child, and child labels form successive monotone blocks in $V_{i+1}$. -/
structure DegeneracyGraph (L : ℕ) where
  /-- Number of nodes $D_i = |V_i|$ at each layer $0 \le i \le L$. -/
  layerCard : Fin (L + 1) → ℕ
  /-- The root layer $V_0$ consists of a single root node ($D_0 = 1$). -/
  layerCard_zero : layerCard 0 = 1
  /-- Parent map sending each node of $V_{i+1}$ to its unique parent in $V_i$. -/
  parent : ∀ i : Fin L, Fin (layerCard i.succ) → Fin (layerCard i.castSucc)
  /-- Successive-block ordering convention: earlier parents have strictly earlier children. -/
  parent_mono : ∀ i : Fin L, Monotone (parent i)
  /-- Every node in $V_0, \dots, V_{L-1}$ has at least one child in the next layer. -/
  parent_surjective : ∀ i : Fin L, Function.Surjective (parent i)

namespace DegeneracyGraph

section Basic

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Type of nodes $V_i = \mathrm{Fin}(D_i)$ at layer $i$ of $\Gamma$. -/
abbrev Node (i : Fin (L + 1)) : Type := Fin (Γ.layerCard i)

/-- Type of final nodes $V_L = \mathrm{Fin}(D_L)$ at the last layer of $\Gamma$. -/
abbrev FinalNode : Type := Γ.Node (Fin.last L)

/-- The unique root node $v_0 \in V_0$. -/
def root : Γ.Node 0 := ⟨0, by rw [Γ.layerCard_zero]; exact Nat.one_pos⟩

theorem root_def : Γ.root = ⟨0, by rw [Γ.layerCard_zero]; exact Nat.one_pos⟩ := by
  rfl

@[simp]
theorem val_root : (Γ.root : ℕ) = 0 := by
  rfl

/-- Every layer $V_i$ of a degeneracy graph is non-empty ($D_i > 0$). -/
theorem layerCard_pos (i : Fin (L + 1)) : 0 < Γ.layerCard i := by
  induction i using Fin.induction with
  | zero => simp [Γ.layerCard_zero]
  | succ j ih =>
    obtain ⟨v, _⟩ := Γ.parent_surjective j ⟨0, ih⟩
    exact Nat.zero_lt_of_lt v.isLt

/-- `NeZero` instance for layer cardinalities $D_i$. -/
instance instNeZeroLayerCard (i : Fin (L + 1)) : NeZero (Γ.layerCard i) :=
  ⟨(Γ.layerCard_pos i).ne'⟩

/-- Every node layer $V_i$ is inhabited. -/
instance instNonemptyNode (i : Fin (L + 1)) : Nonempty (Γ.Node i) :=
  ⟨⟨0, Γ.layerCard_pos i⟩⟩

/-- The root layer $V_0$ has `Γ.root` as its unique element. -/
instance instUniqueNodeZero : Unique (Γ.Node 0) where
  default := Γ.root
  uniq u := by
    apply Fin.ext
    have hu : u.val < Γ.layerCard 0 := u.isLt
    have h0 := Γ.layerCard_zero
    change u.val = 0
    omega

theorem eq_root (u : Γ.Node 0) : u = Γ.root := Subsingleton.elim u Γ.root

/-- Set of children $\mathrm{Ch}_{i+1}(u) \subseteq V_{i+1}$ of a node $u \in V_i$. -/
def children (i : Fin L) (u : Γ.Node i.castSucc) : Finset (Γ.Node i.succ) :=
  Finset.univ.filter (fun v ↦ Γ.parent i v = u)

theorem children_def (i : Fin L) (u : Γ.Node i.castSucc) :
    Γ.children i u = Finset.univ.filter (fun v ↦ Γ.parent i v = u) := by
  rfl

@[simp, grind =]
theorem mem_children_iff {i : Fin L} {u : Γ.Node i.castSucc} {v : Γ.Node i.succ} :
    v ∈ Γ.children i u ↔ Γ.parent i v = u := by
  simp [children]

/-- Every node $u \in V_i$ ($0 \le i < L$) has at least one child in $V_{i+1}$. -/
theorem children_nonempty (i : Fin L) (u : Γ.Node i.castSucc) :
    (Γ.children i u).Nonempty := by
  obtain ⟨v, hv⟩ := Γ.parent_surjective i u
  exact ⟨v, Γ.mem_children_iff.mpr hv⟩

/-- All nodes of $V_1$ are children of the root $v_0 \in V_0$. -/
@[simp]
theorem children_zero_eq_univ {hL : 1 ≤ L} (u : Γ.Node (⟨0, hL⟩ : Fin L).castSucc) :
    Γ.children ⟨0, hL⟩ u = Finset.univ := by
  ext v
  simp only [mem_children_iff, Finset.mem_univ, iff_true]
  exact Subsingleton.elim (α := Γ.Node 0) (Γ.parent ⟨0, hL⟩ v) u

/-- If $u < u'$ in $V_i$, every child of $u$ precedes every child of $u'$ in $V_{i+1}$. -/
theorem lt_of_parent_lt {i : Fin L} {v w : Γ.Node i.succ}
    (h : Γ.parent i v < Γ.parent i w) : v < w := by
  by_contra hnot
  exact not_le_of_gt h (Γ.parent_mono i (le_of_not_gt hnot))

/-- Distinct parents in $V_i$ have disjoint child sets in $V_{i+1}$. -/
theorem disjoint_children {i : Fin L} {u u' : Γ.Node i.castSucc} (hne : u ≠ u') :
    Disjoint (Γ.children i u) (Γ.children i u') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact hne ((Γ.mem_children_iff.mp hv).symm.trans (Γ.mem_children_iff.mp hv'))

/-- The child sets $\mathrm{Ch}_{i+1}(u)$ partition $V_{i+1}$. -/
theorem biUnion_children_eq_univ (i : Fin L) :
    (Finset.univ : Finset (Γ.Node i.castSucc)).biUnion (Γ.children i) = Finset.univ := by
  ext v
  simp

/-- Two nodes in $V_{i+1}$ are **siblings** if they share the same parent in $V_i$. -/
def Siblings (i : Fin L) (v w : Γ.Node i.succ) : Prop :=
  Γ.parent i v = Γ.parent i w

theorem siblings_def (i : Fin L) (v w : Γ.Node i.succ) :
    Γ.Siblings i v w ↔ Γ.parent i v = Γ.parent i w := by
  rfl

@[simp, grind =]
theorem siblings_iff {i : Fin L} {v w : Γ.Node i.succ} :
    Γ.Siblings i v w ↔ Γ.parent i v = Γ.parent i w := by
  rfl

/-- Ancestor $v_i(T) \in V_i$ of a final node $T \in V_L$ along its unique root-to-leaf path. -/
def ancestor (T : Γ.FinalNode) (i : Fin (L + 1)) : Γ.Node i :=
  Fin.reverseInduction T (fun j u ↦ Γ.parent j u) i

theorem ancestor_def (T : Γ.FinalNode) (i : Fin (L + 1)) :
    Γ.ancestor T i = Fin.reverseInduction T (fun j u ↦ Γ.parent j u) i := by
  rfl

@[simp]
theorem ancestor_last (T : Γ.FinalNode) : Γ.ancestor T (Fin.last L) = T := by
  simp [ancestor]

@[simp]
theorem ancestor_castSucc (T : Γ.FinalNode) (j : Fin L) :
    Γ.ancestor T j.castSucc = Γ.parent j (Γ.ancestor T j.succ) := by
  simp [ancestor]

@[simp]
theorem ancestor_zero (T : Γ.FinalNode) : Γ.ancestor T 0 = Γ.root :=
  Γ.eq_root _

theorem ancestor_succ_mem_children (T : Γ.FinalNode) (j : Fin L) :
    Γ.ancestor T j.succ ∈ Γ.children j (Γ.ancestor T j.castSucc) := by
  simp

/-- Ancestor maps are monotone with respect to final-node order at every layer. -/
theorem ancestor_mono (i : Fin (L + 1)) : Monotone (fun T : Γ.FinalNode ↦ Γ.ancestor T i) := by
  induction i using Fin.reverseInduction with
  | last => intro T₁ T₂ h; simpa using h
  | cast j ih => intro T₁ T₂ h; simpa using Γ.parent_mono j (ih h)

/-- If $v_i(T') < v_i(T)$ at some layer, then $T' < T$ in $V_L$. -/
theorem lt_of_ancestor_lt {T' T : Γ.FinalNode} {i : Fin (L + 1)}
    (h : Γ.ancestor T' i < Γ.ancestor T i) : T' < T := by
  by_contra hnot
  exact not_le_of_gt h (Γ.ancestor_mono i (le_of_not_gt hnot))

/-- **Path order coincides with integer order on $V_L$**: $T' < T$ if and only if there is a first
layer $i + 1$ where the paths of $T'$ and $T$ diverge, and at that layer $v_{i+1}(T')$ is an
earlier sibling of $v_{i+1}(T)$. -/
theorem lt_iff_pathOrder {T' T : Γ.FinalNode} :
    T' < T ↔ ∃ i : Fin L,
      (∀ j : Fin (L + 1), j ≤ i.castSucc → Γ.ancestor T' j = Γ.ancestor T j) ∧
      Γ.ancestor T' i.succ < Γ.ancestor T i.succ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨i, _, hlt⟩ ↦ Γ.lt_of_ancestor_lt hlt⟩
  let P : ℕ → Prop := fun m ↦ ∃ hm : m < L + 1, Γ.ancestor T' ⟨m, hm⟩ ≠ Γ.ancestor T ⟨m, hm⟩
  have hEx : ∃ m, P m := ⟨L, Nat.lt_succ_self L, by
    change Γ.ancestor T' (Fin.last L) ≠ Γ.ancestor T (Fin.last L)
    simpa using hlt.ne⟩
  classical
  let m := Nat.find hEx
  obtain ⟨hm, hne⟩ := Nat.find_spec hEx
  have hm0 : m ≠ 0 := by
    intro h0
    have h0' : (⟨m, hm⟩ : Fin (L + 1)) = 0 := Fin.ext h0
    exact hne (by rw [h0']; exact Subsingleton.elim _ _)
  let i : Fin L := ⟨m - 1, by omega⟩
  have hi_succ : i.succ = ⟨m, hm⟩ := by ext; simp [i]; omega
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hjlt : j.1 < m := by
      have hji : j.1 ≤ i.1 := by simpa [Fin.le_iff_val_le_val] using hj
      dsimp only [i] at hji
      omega
    by_contra hjne
    exact Nat.find_min hEx hjlt ⟨j.isLt, hjne⟩
  · rw [hi_succ]
    exact lt_of_le_of_ne (Γ.ancestor_mono ⟨m, hm⟩ hlt.le) hne

end Basic

/-! ### Survival sets $S^{(i)}$ and admissible child sets $R_i$ -/

section AdmissibleSets

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Continuation survival sets $S^{(i)}_{[d_{i+1},\dots,d_L]} \subseteq V_i$, defined recursively
from right to left (`eq:SLm1`–`eq:Si`), with $S^{(L)}_{[]} = V_L$ at the final layer. -/
def survivingSet (i : Fin (L + 1)) : (Fin (L - i.1) → ℕ+) → Finset (Γ.Node i) :=
  Fin.reverseInduction
    (motive := fun k : Fin (L + 1) ↦ (Fin (L - k.1) → ℕ+) → Finset (Γ.Node k))
    (fun _ ↦ Finset.univ)
    (fun j sNext d ↦ Finset.univ.filter fun u ↦
      (contHead j d).1 ≤ (Γ.children j u ∩ sNext (contTail j d)).card)
    i

theorem survivingSet_def (i : Fin (L + 1)) :
    Γ.survivingSet i =
      Fin.reverseInduction
        (motive := fun k : Fin (L + 1) ↦ (Fin (L - k.1) → ℕ+) → Finset (Γ.Node k))
        (fun _ ↦ Finset.univ)
        (fun j sNext d ↦ Finset.univ.filter fun u ↦
          (contHead j d).1 ≤ (Γ.children j u ∩ sNext (contTail j d)).card)
        i := by
  rfl

@[simp]
theorem survivingSet_last (d : Fin (L - (Fin.last L).1) → ℕ+) :
    Γ.survivingSet (Fin.last L) d = Finset.univ := by
  simp [survivingSet]

theorem survivingSet_castSucc (j : Fin L) (d : Fin (L - j.castSucc.1) → ℕ+) :
    Γ.survivingSet j.castSucc d =
      Finset.univ.filter (fun u ↦
        (contHead j d).1 ≤ (Γ.children j u ∩ Γ.survivingSet j.succ (contTail j d)).card) := by
  rw [survivingSet_def, Fin.reverseInduction_castSucc, ← survivingSet_def]

@[simp, grind =]
theorem mem_survivingSet_castSucc {j : Fin L} {d : Fin (L - j.castSucc.1) → ℕ+}
    {u : Γ.Node j.castSucc} :
    u ∈ Γ.survivingSet j.castSucc d ↔
      (contHead j d).1 ≤ (Γ.children j u ∩ Γ.survivingSet j.succ (contTail j d)).card := by
  simp [survivingSet_castSucc]

/-- At the penultimate layer $L - 1$ (`eq:SLm1`), $u \in S^{(L-1)}_{[d_L]}$ holds iff $u$ has at
least $d_L$ children in $V_L$. -/
theorem mem_survivingSet_penultimate {hL : 1 ≤ L}
    (d : Fin (L - (⟨L - 1, by omega⟩ : Fin L).castSucc.1) → ℕ+)
    (u : Γ.Node (⟨L - 1, by omega⟩ : Fin L).castSucc) :
    u ∈ Γ.survivingSet (⟨L - 1, by omega⟩ : Fin L).castSucc d ↔
      (contHead (⟨L - 1, by omega⟩ : Fin L) d).1 ≤
        (Γ.children ⟨L - 1, by omega⟩ u).card := by
  let j : Fin L := ⟨L - 1, by omega⟩
  have hsucc : j.succ = Fin.last L := by ext; simp [j]; omega
  rw [mem_survivingSet_castSucc]
  have hInter : Γ.children j u ∩ Γ.survivingSet j.succ (contTail j d) = Γ.children j u := by
    apply Finset.inter_eq_left.mpr
    intro v _
    have hall : ∀ (k : Fin (L + 1)), k = Fin.last L →
        ∀ (e : Fin (L - k.1) → ℕ+) (w : Γ.Node k), w ∈ Γ.survivingSet k e := by
      rintro k rfl e w; simp
    exact hall j.succ hsucc (contTail j d) v
  rw [hInter]

/-- Admissible child sets $R_{j+1}(v; d_{j+2},\dots,d_L) = \mathrm{Ch}_{j+1}(v) \cap
S^{(j+1)}_{[d_{j+2},\dots,d_L]}$, unifying `eq:R1`, `eq:Ri`, and `eq:RL`. -/
def admissibleChildren (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+) :
    Finset (Γ.Node j.succ) :=
  Γ.children j v ∩ Γ.survivingSet j.succ d

theorem admissibleChildren_def (j : Fin L) (v : Γ.Node j.castSucc)
    (d : Fin (L - j.succ.1) → ℕ+) :
    Γ.admissibleChildren j v d = Γ.children j v ∩ Γ.survivingSet j.succ d := by
  rfl

@[simp, grind =]
theorem mem_admissibleChildren_iff {j : Fin L} {v : Γ.Node j.castSucc}
    {d : Fin (L - j.succ.1) → ℕ+} {w : Γ.Node j.succ} :
    w ∈ Γ.admissibleChildren j v d ↔ w ∈ Γ.children j v ∧ w ∈ Γ.survivingSet j.succ d := by
  simp [admissibleChildren]

theorem admissibleChildren_subset_children (j : Fin L) (v : Γ.Node j.castSucc)
    (d : Fin (L - j.succ.1) → ℕ+) :
    Γ.admissibleChildren j v d ⊆ Γ.children j v :=
  Finset.inter_subset_left

/-- Membership in $S^{(j)}_{[d]}$ is equivalent to having at least $d_{j+1}$ admissible children. -/
theorem mem_survivingSet_castSucc_iff_admissibleChildren {j : Fin L}
    {d : Fin (L - j.castSucc.1) → ℕ+} {u : Γ.Node j.castSucc} :
    u ∈ Γ.survivingSet j.castSucc d ↔
      (contHead j d).1 ≤ (Γ.admissibleChildren j u (contTail j d)).card := by
  simp [admissibleChildren]

/-- First-layer specialization (`eq:R1`): $R_1(v_0; d_2,\dots,d_L) = S^{(1)}_{[d_2,\dots,d_L]}$. -/
@[simp]
theorem admissibleChildren_zero {hL : 1 ≤ L}
    (v : Γ.Node (⟨0, hL⟩ : Fin L).castSucc)
    (d : Fin (L - (⟨0, hL⟩ : Fin L).succ.1) → ℕ+) :
    Γ.admissibleChildren ⟨0, hL⟩ v d = Γ.survivingSet (⟨0, hL⟩ : Fin L).succ d := by
  simp [admissibleChildren]

/-- Final-layer specialization (`eq:RL`): $R_L(v_{L-1}) = \mathrm{Ch}_L(v_{L-1})$. -/
@[simp]
theorem admissibleChildren_last {hL : 1 ≤ L}
    (v : Γ.Node (⟨L - 1, by omega⟩ : Fin L).castSucc)
    (d : Fin (L - (⟨L - 1, by omega⟩ : Fin L).succ.1) → ℕ+) :
    Γ.admissibleChildren ⟨L - 1, by omega⟩ v d = Γ.children ⟨L - 1, by omega⟩ v := by
  let j : Fin L := ⟨L - 1, by omega⟩
  have hsucc : j.succ = Fin.last L := by ext; simp [j]; omega
  rw [admissibleChildren, Finset.inter_eq_left]
  intro w _
  have hall : ∀ (k : Fin (L + 1)), k = Fin.last L →
      ∀ (e : Fin (L - k.1) → ℕ+) (x : Γ.Node k), x ∈ Γ.survivingSet k e := by
    rintro k rfl e x; simp
  exact hall j.succ hsucc d w

/-- Coordinatewise monotonicity (`eq:Smonotonicity`): decreasing any $d_r$ enlarges
$S^{(i)}_{[d_{i+1},\dots,d_L]}$. -/
theorem survivingSet_anti (i : Fin (L + 1)) {d' d : Fin (L - i.1) → ℕ+} (hd : d' ≤ d) :
    Γ.survivingSet i d ⊆ Γ.survivingSet i d' := by
  induction i using Fin.reverseInduction with
  | last => intro u _; simp
  | cast j ih =>
    intro u hu
    rw [mem_survivingSet_castSucc] at hu ⊢
    have hhead : (contHead j d').1 ≤ (contHead j d).1 :=
      Subtype.coe_le_coe.mpr
        (hd ⟨0, by simp only [Fin.val_castSucc]; exact Nat.sub_pos_of_lt j.isLt⟩)
    have htail : contTail j d' ≤ contTail j d := fun r ↦ hd ⟨r.1 + 1, by
      have hj := j.isLt; have hr := r.isLt
      simp only [Fin.val_succ, Fin.val_castSucc] at hr ⊢; omega⟩
    have hsub : Γ.children j u ∩ Γ.survivingSet j.succ (contTail j d) ⊆
        Γ.children j u ∩ Γ.survivingSet j.succ (contTail j d') :=
      Finset.inter_subset_inter subset_rfl (ih htail)
    exact hhead.trans (hu.trans (Finset.card_le_card hsub))

/-- Decreasing continuation data enlarges admissible child sets $R_i$. -/
theorem admissibleChildren_anti (j : Fin L) (v : Γ.Node j.castSucc)
    {d' d : Fin (L - j.succ.1) → ℕ+} (hd : d' ≤ d) :
    Γ.admissibleChildren j v d ⊆ Γ.admissibleChildren j v d' :=
  Finset.inter_subset_inter subset_rfl (Γ.survivingSet_anti j.succ hd)

/-- At the all-ones continuation tuple $(1, \dots, 1)$, every node survives. -/
@[simp]
theorem survivingSet_ones (i : Fin (L + 1)) :
    Γ.survivingSet i (fun _ ↦ 1) = Finset.univ := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast j ih =>
    ext u
    have htail : contTail j (fun _ : Fin (L - j.castSucc.1) ↦ (1 : ℕ+)) = fun _ ↦ 1 := by rfl
    simp only [Finset.mem_univ, iff_true, mem_survivingSet_castSucc, htail, ih, Finset.inter_univ,
      contHead_apply]
    exact (Γ.children_nonempty j u).card_pos

end AdmissibleSets

/-! ### Explicit constructor from positive child-count profiles -/

section Constructor

private def prefixSum (c : List ℕ) (k : ℕ) : ℕ :=
  (c.take k).sum

private theorem prefixSum_mono (c : List ℕ) : Monotone (prefixSum c) := by
  intro i j hij
  unfold prefixSum
  obtain ⟨t, ht⟩ := List.take_prefix_take_left hij
  rw [← ht, List.sum_append]
  omega

private theorem prefixSum_succ {c : List ℕ} {k : ℕ} (hk : k < c.length) :
    prefixSum c (k + 1) = prefixSum c k + c[k] := by
  unfold prefixSum
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
    List.sum_singleton]

private theorem prefixSum_length (c : List ℕ) : prefixSum c c.length = c.sum := by
  simp [prefixSum]

/-- Given a list of child counts $c = [c_1, \dots, c_m]$, builds the monotone parent map
$\mathrm{Fin}(\sum c) \to \mathrm{Fin}(m)$ assigning successive blocks of sizes
$c_1, \dots, c_m$. -/
def blockParent {m : ℕ} (c : List ℕ) (hlen : c.length = m) :
    Fin c.sum → Fin m := fun v ↦
  let P : ℕ → Prop := fun k ↦ ∃ _ : k < m, v.1 < prefixSum c (k + 1)
  have hEx : ∃ k, P k := ⟨m - 1, by
    have hm : 0 < m := by
      rcases m with _ | m
      · have hv := v.isLt; simp [List.eq_nil_of_length_eq_zero hlen] at hv
      · omega
    refine ⟨by omega, ?_⟩
    have hmlen : m - 1 + 1 = c.length := by omega
    rw [hmlen, prefixSum_length]
    exact v.isLt⟩
  ⟨Nat.find hEx, (Nat.find_spec hEx).1⟩

private theorem blockParent_iff {m : ℕ} {c : List ℕ} (hlen : c.length = m)
    (v : Fin c.sum) (u : Fin m) :
    blockParent c hlen v = u ↔
      prefixSum c u.1 ≤ v.1 ∧ v.1 < prefixSum c (u.1 + 1) := by
  dsimp only [blockParent]
  let P : ℕ → Prop := fun k ↦ ∃ _ : k < m, v.1 < prefixSum c (k + 1)
  have hEx : ∃ k, P k := ⟨m - 1, by
    have hm : 0 < m := by
      rcases m with _ | m
      · have hv := v.isLt; simp [List.eq_nil_of_length_eq_zero hlen] at hv
      · omega
    refine ⟨by omega, ?_⟩
    have hmlen : m - 1 + 1 = c.length := by omega
    rw [hmlen, prefixSum_length]
    exact v.isLt⟩
  rw [Fin.ext_iff]
  change Nat.find hEx = u.1 ↔ _
  refine ⟨fun hEq ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rw [← hEq]
    refine ⟨?_, (Nat.find_spec hEx).2⟩
    rcases eq_or_lt_of_le (Nat.zero_le (Nat.find hEx)) with h0 | hgt
    · rw [← h0]; simp [prefixSum]
    · have hmin := Nat.find_min hEx (Nat.sub_lt hgt Nat.one_pos)
      dsimp only [P] at hmin
      push Not at hmin
      have hltm : Nat.find hEx - 1 < m := by
        have := (Nat.find_spec hEx).1; omega
      have hge := hmin hltm
      rwa [Nat.sub_add_cancel hgt] at hge
  · refine le_antisymm (Nat.find_min' hEx ⟨u.isLt, hhi⟩) ?_
    by_contra hlt
    push Not at hlt
    have hspec := (Nat.find_spec hEx).2
    have hle : prefixSum c (Nat.find hEx + 1) ≤ prefixSum c u.1 :=
      prefixSum_mono c (Nat.succ_le_of_lt hlt)
    omega

private theorem blockParent_mono {m : ℕ} (c : List ℕ) (hlen : c.length = m) :
    Monotone (blockParent c hlen) := by
  intro v₁ v₂ hv
  by_contra hgt
  push Not at hgt
  have h1 := (blockParent_iff hlen v₁ (blockParent c hlen v₁)).mp rfl
  have h2 := (blockParent_iff hlen v₂ (blockParent c hlen v₂)).mp rfl
  have hle : prefixSum c ((blockParent c hlen v₂).1 + 1) ≤
      prefixSum c (blockParent c hlen v₁).1 :=
    prefixSum_mono c (Nat.succ_le_of_lt hgt)
  omega

private theorem blockParent_surjective {m : ℕ} (c : List ℕ) (hlen : c.length = m)
    (hpos : ∀ x ∈ c, 0 < x) : Function.Surjective (blockParent c hlen) := by
  intro u
  have huc : u.1 < c.length := hlen ▸ u.isLt
  have hcu : 0 < c[u.1] := hpos c[u.1] (List.getElem_mem huc)
  have hltSum : prefixSum c u.1 < c.sum := by
    calc prefixSum c u.1 < prefixSum c u.1 + c[u.1] := by omega
      _ = prefixSum c (u.1 + 1) := (prefixSum_succ huc).symm
      _ ≤ prefixSum c c.length := prefixSum_mono c (Nat.succ_le_of_lt huc)
      _ = c.sum := prefixSum_length c
  refine ⟨⟨prefixSum c u.1, hltSum⟩, (blockParent_iff hlen _ u).mpr ⟨le_rfl, ?_⟩⟩
  change prefixSum c u.1 < prefixSum c (u.1 + 1)
  rw [prefixSum_succ huc]
  omega

/-- Builds a `DegeneracyGraph L` from layer sizes $D_0, \dots, D_L$ (with $D_0 = 1$) and positive
child-count lists $c_i = [c_{i,1}, \dots, c_{i,D_i}]$ satisfying $\sum c_i = D_{i+1}$. -/
@[expose]
def ofChildCounts {L : ℕ} (D : Fin (L + 1) → ℕ) (hD0 : D 0 = 1)
    (c : Fin L → List ℕ)
    (hlen : ∀ i : Fin L, (c i).length = D i.castSucc)
    (hsum : ∀ i : Fin L, (c i).sum = D i.succ)
    (hpos : ∀ i : Fin L, ∀ x ∈ c i, 0 < x) :
    DegeneracyGraph L where
  layerCard := D
  layerCard_zero := hD0
  parent i v := blockParent (c i) (hlen i) (Fin.cast (hsum i).symm v)
  parent_mono i _ _ hv := by exact blockParent_mono (c i) (hlen i) hv
  parent_surjective i u := by
    obtain ⟨v, hv⟩ := blockParent_surjective (c i) (hlen i) (hpos i) u
    exact ⟨Fin.cast (hsum i) v, by simpa using hv⟩

theorem parent_ofChildCounts_iff {L : ℕ} (D : Fin (L + 1) → ℕ) (hD0 : D 0 = 1)
    (c : Fin L → List ℕ)
    (hlen : ∀ i : Fin L, (c i).length = D i.castSucc)
    (hsum : ∀ i : Fin L, (c i).sum = D i.succ)
    (hpos : ∀ i : Fin L, ∀ x ∈ c i, 0 < x)
    (i : Fin L) (v : (ofChildCounts D hD0 c hlen hsum hpos).Node i.succ)
    (u : (ofChildCounts D hD0 c hlen hsum hpos).Node i.castSucc) :
    (ofChildCounts D hD0 c hlen hsum hpos).parent i v = u ↔
      ((c i).take u.1).sum ≤ v.1 ∧ v.1 < ((c i).take (u.1 + 1)).sum := by
  exact blockParent_iff (hlen i) (Fin.cast (hsum i).symm v) u

/-- Number of children of node $u \in V_i$ in `ofChildCounts` equals the prescribed count
$c_{i, u}$. -/
theorem card_children_ofChildCounts {L : ℕ} (D : Fin (L + 1) → ℕ) (hD0 : D 0 = 1)
    (c : Fin L → List ℕ)
    (hlen : ∀ i : Fin L, (c i).length = D i.castSucc)
    (hsum : ∀ i : Fin L, (c i).sum = D i.succ)
    (hpos : ∀ i : Fin L, ∀ x ∈ c i, 0 < x)
    (i : Fin L) (u : (ofChildCounts D hD0 c hlen hsum hpos).Node i.castSucc) :
    ((ofChildCounts D hD0 c hlen hsum hpos).children i u).card =
      (c i)[u.1]'(by rw [hlen i]; exact u.isLt) := by
  have huc : u.1 < (c i).length := by rw [hlen i]; exact u.isLt
  let lo := prefixSum (c i) u.1
  let cnt := (c i)[u.1]'huc
  have hhi_le : lo + cnt ≤ D i.succ := by
    rw [← hsum i, ← prefixSum_length (c i), ← prefixSum_succ huc]
    exact prefixSum_mono (c i) (Nat.succ_le_of_lt huc)
  let emb : Fin cnt ↪ (ofChildCounts D hD0 c hlen hsum hpos).Node i.succ :=
    ⟨fun k ↦ ⟨lo + k.1, hhi_le.trans_lt' (by omega)⟩, fun k₁ k₂ h ↦ by
      ext
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega⟩
  have hEq : (ofChildCounts D hD0 c hlen hsum hpos).children i u = Finset.univ.map emb := by
    ext v
    rw [mem_children_iff, parent_ofChildCounts_iff D hD0 c hlen hsum hpos i v u]
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change prefixSum (c i) u.1 ≤ v.1 ∧ v.1 < prefixSum (c i) (u.1 + 1) ↔ _
    rw [prefixSum_succ huc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨v.1 - lo, by omega⟩, by
      apply Fin.ext
      change lo + (v.1 - lo) = v.1
      omega⟩, ?_⟩
    rintro ⟨k, rfl⟩
    change prefixSum (c i) u.1 ≤ lo + k.1 ∧ lo + k.1 < prefixSum (c i) u.1 + cnt
    exact ⟨by omega, by omega⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end Constructor

end DegeneracyGraph

end Papers.arxiv_2610_20368
