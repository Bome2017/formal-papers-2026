module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2609_30347.RingStructure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangulated Disks and Combinatorial $\{3, q\}$ Hyperbolic Patches

Formalizes triangulated topological disks without spurious 3-cliques,
the Euler–boundary edge and face count relations $E_{\mathrm{tot}} = 3V - 3 - b$ and
$F_{\mathrm{tot}} = 2V - 2 - b$, and the graph/face structure of the
finite $\{3, q\}$ ring-disk triangulation.

## Main declarations

* `TriangulatedDisk`: structure packaging a finite connected simple graph `G`, genuine triangular
  faces `faces` (matching the 3-cliques of `G` with no accidental triangles), boundary edges
  `boundaryEdges`, Euler characteristic $\chi = V - E + F = 1$, exact face–edge incidence counts
  (`edge_face_incidence`), and the combinatorial disk boundary-peeling property
  `exists_unique_face_edge_of_subset`.
* `TriangulatedDisk.cliqueFree_four`: every `TriangulatedDisk` graph is $K_4$-free.
* `disk_edge_face_counts_of_euler`, `TriangulatedDisk.mem_boundaryEdges_iff`,
  `TriangulatedDisk.incidence_count_eq`, `TriangulatedDisk.edge_count_eq`,
  `TriangulatedDisk.face_count_eq`: boundary-edge characterization, double-counted triangle–edge
  incidence $3F + b = 2E$, and derivation of $E = 3V - 3 - b$ and $F = 2V - 2 - b$.
* `HyperbolicDiskVertex`, `card_hyperbolicDiskVertex`, `hyperbolicDiskGraph`,
  `hyperbolicDiskBoundary`, `hyperbolicDiskFaces`, `hyperbolicDiskGraph_connected`: vertex set,
  adjacency graph, boundary edges, and triangular faces of the $\{3, q\}$ disk patch.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 2, 3, and 4.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

/-- A finite triangulated topological disk:
a connected simple graph `G` whose 3-cliques coincide with its genuine triangular `faces`,
with `boundaryEdges ⊆ G.edgeFinset`, Euler characteristic $\chi = V - E + F = 1$, exact
face–edge incidence counts ($1$ face per boundary edge, $2$ per interior edge), and the disk
boundary-peeling property that every nonempty subset of faces has an edge belonging to a unique
face in that subset. -/
structure TriangulatedDisk (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying simple graph of vertices and edges of the triangulation. -/
  G : SimpleGraph V
  /-- Decidability instance for adjacency in `G`. -/
  [decRel : DecidableRel G.Adj]
  /-- Set of genuine triangular 2-simplices of the triangulation. -/
  faces : Finset (Finset V)
  /-- Boundary edges incident to a single triangular face. -/
  boundaryEdges : Finset (Sym2 V)
  face_card_three : ∀ t ∈ faces, t.card = 3
  face_isClique : ∀ t ∈ faces, G.IsClique (t : Set V)
  clique_mem_faces : ∀ t : Finset V, t.card = 3 → G.IsClique (t : Set V) → t ∈ faces
  boundary_subset_edges : boundaryEdges ⊆ G.edgeFinset
  connected : G.Connected
  euler_eq_one : (Fintype.card V : ℤ) - G.edgeFinset.card + faces.card = 1
  edge_face_incidence : ∀ e ∈ G.edgeFinset,
    (faces.filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card = if e ∈ boundaryEdges then 1 else 2
  exists_unique_face_edge_of_subset :
    ∀ S ⊆ faces, S.Nonempty →
      ∃ t ∈ S, ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ∀ t' ∈ S, u ∈ t' → v ∈ t' → t' = t

/-- Local decidable adjacency instance extracted from a `TriangulatedDisk`. -/
local instance instDecidableRelTriangulatedDiskAdj {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) : DecidableRel D.G.Adj :=
  D.decRel

/-- Every `TriangulatedDisk` graph is $K_4$-free, so its flag complex
has dimension at most $2$. -/
theorem TriangulatedDisk.cliqueFree_four {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) : D.G.CliqueFree 4 := by
  intro s hs
  let S : Finset (Finset V) := s.powersetCard 3
  have hS_sub : S ⊆ D.faces := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    exact D.clique_mem_faces t ht.2 (hs.1.subset ht.1)
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hs.2]; omega : 0 < s.card)
    refine ⟨s.erase a, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset a s, ?_⟩⟩
    rw [Finset.card_erase_of_mem ha, hs.2]
  obtain ⟨t, htS, u, hut, v, hvt, huv, huniq⟩ :=
    D.exists_unique_face_edge_of_subset S hS_sub hS_ne
  rw [Finset.mem_powersetCard] at htS
  have hss : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨htS.1, fun h ↦ by
    have hc := congrArg Finset.card h
    rw [htS.2, hs.2] at hc
    exact absurd hc (by decide)⟩
  obtain ⟨w, hws, hwt⟩ := Finset.exists_of_ssubset hss
  have huw : u ≠ w := fun h ↦ hwt (h ▸ hut)
  have hvw : v ≠ w := fun h ↦ hwt (h ▸ hvt)
  let t' : Finset V := {u, v, w}
  have ht'_card : t'.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
  have ht'_sub : t' ⊆ s := by
    intro x hx
    simp only [t', Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact htS.1 hut
    · exact htS.1 hvt
    · exact hws
  have ht'_mem : t' ∈ S := Finset.mem_powersetCard.mpr ⟨ht'_sub, ht'_card⟩
  have heq : t' = t := huniq t' ht'_mem (by simp [t']) (by simp [t'])
  exact hwt (heq ▸ by simp [t'])

/-- Derivation of $E_{\mathrm{tot}} = 3V - 3 - b$ and $F_{\mathrm{tot}} = 2V - 2 - b$ from
Euler's disk relation $V - E + F = 1$ and the triangle-edge
incidence identity $3F + b = 2E$. -/
theorem disk_edge_face_counts_of_euler {V E F b : ℕ}
    (hEuler : (V : ℤ) - E + F = 1) (hInc : 3 * F + b = 2 * E) :
    E = 3 * V - 3 - b ∧ F = 2 * V - 2 - b := by
  omega

/-- An edge of `D.G` belongs to `D.boundaryEdges` if and only if it is incident to a unique
triangular face of `D`. -/
theorem TriangulatedDisk.mem_boundaryEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : TriangulatedDisk V} {e : Sym2 V} :
    e ∈ D.boundaryEdges ↔
      e ∈ D.G.edgeFinset ∧ (D.faces.filter (fun t ↦ ∀ x ∈ e, x ∈ t)).card = 1 := by
  constructor
  · intro he
    have heG : e ∈ D.G.edgeFinset := D.boundary_subset_edges he
    have hinc := D.edge_face_incidence e heG
    simp only [he, ↓reduceIte] at hinc
    exact ⟨heG, hinc⟩
  · rintro ⟨heG, hcard⟩
    have hinc := D.edge_face_incidence e heG
    by_cases he : e ∈ D.boundaryEdges
    · exact he
    · simp only [he, ↓reduceIte] at hinc
      omega

private lemma card_filter_edgeFinset_face {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) {t : Finset V} (ht : t ∈ D.faces) :
    (D.G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ t)).card = 3 := by
  have hcard : t.card = 3 := D.face_card_three t ht
  have hclq : D.G.IsClique (t : Set V) := D.face_isClique t ht
  rw [Finset.card_eq_three] at hcard
  rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hab_adj : D.G.Adj a b := hclq (by simp) (by simp) hab
  have hac_adj : D.G.Adj a c := hclq (by simp) (by simp) hac
  have hbc_adj : D.G.Adj b c := hclq (by simp) (by simp) hbc
  have hset : D.G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ ({a, b, c} : Finset V)) =
      {s(a, b), s(a, c), s(b, c)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, hx, hy⟩
        have hne : x ≠ y := D.G.ne_of_adj hadj
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | simp
      · intro h
        rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab_adj, by simp⟩
        · exact ⟨hab_adj.symm, by simp⟩
        · exact ⟨hac_adj, by simp⟩
        · exact ⟨hac_adj.symm, by simp⟩
        · exact ⟨hbc_adj, by simp⟩
        · exact ⟨hbc_adj.symm, by simp⟩
  rw [hset]
  have hne12 : s(a, b) ≠ s(a, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbc h2
    · exact hac h1
  have hne13 : s(a, b) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have hne23 : s(a, c) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab h1
    · exact hbc h2.symm
  rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

/-- Double-counting triangle–edge incidence identity $3F + b = 2E$:
each face contributes $3$ edges, while each boundary edge contributes $1$ face and each interior
edge contributes $2$ faces. -/
theorem TriangulatedDisk.incidence_count_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) :
    3 * D.faces.card + D.boundaryEdges.card = 2 * D.G.edgeFinset.card := by
  have hface_side :
      ∑ t ∈ D.faces, ∑ e ∈ D.G.edgeFinset, (if ∀ x ∈ e, x ∈ t then 1 else 0) =
        3 * D.faces.card := by
    have hcongr : ∀ t ∈ D.faces,
        (∑ e ∈ D.G.edgeFinset, (if ∀ x ∈ e, x ∈ t then 1 else 0)) = 3 := by
      intro t ht
      rw [← Finset.card_filter, card_filter_edgeFinset_face D ht]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hedge_side :
      (∑ e ∈ D.G.edgeFinset, ∑ t ∈ D.faces, (if ∀ x ∈ e, x ∈ t then 1 else 0)) +
          D.boundaryEdges.card =
        2 * D.G.edgeFinset.card := by
    have hcongr : ∀ e ∈ D.G.edgeFinset,
        (∑ t ∈ D.faces, (if ∀ x ∈ e, x ∈ t then 1 else 0)) =
          if e ∈ D.boundaryEdges then 1 else 2 := by
      intro e he
      rw [← Finset.card_filter, D.edge_face_incidence e he]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_sdiff D.boundary_subset_edges]
    have hsdiff :
        ∑ e ∈ D.G.edgeFinset \ D.boundaryEdges, (if e ∈ D.boundaryEdges then 1 else 2) =
          2 * (D.G.edgeFinset \ D.boundaryEdges).card := by
      have h2 : ∀ e ∈ D.G.edgeFinset \ D.boundaryEdges,
          (if e ∈ D.boundaryEdges then 1 else 2) = 2 := by
        intro e he
        simp [(Finset.mem_sdiff.mp he).2]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hbdry :
        ∑ e ∈ D.boundaryEdges, (if e ∈ D.boundaryEdges then 1 else 2) =
          D.boundaryEdges.card := by
      have h1 : ∀ e ∈ D.boundaryEdges, (if e ∈ D.boundaryEdges then 1 else 2) = 1 := by
        intro e he
        simp [he]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsdiff, hbdry]
    have hcard := Finset.card_sdiff_add_card_eq_card D.boundary_subset_edges
    omega
  have hcomm :
      ∑ t ∈ D.faces, ∑ e ∈ D.G.edgeFinset, (if ∀ x ∈ e, x ∈ t then 1 else 0) =
        ∑ e ∈ D.G.edgeFinset, ∑ t ∈ D.faces, (if ∀ x ∈ e, x ∈ t then 1 else 0) :=
    Finset.sum_comm
  omega

/-- Edge-count formula $E_{\mathrm{tot}} = 3V - 3 - b$ derived from Euler's disk relation and the
face–edge incidence identity. -/
theorem TriangulatedDisk.edge_count_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) :
    D.G.edgeFinset.card = 3 * Fintype.card V - 3 - D.boundaryEdges.card :=
  (disk_edge_face_counts_of_euler D.euler_eq_one D.incidence_count_eq).1

/-- Face-count formula $F_{\mathrm{tot}} = 2V - 2 - b$ derived from Euler's disk relation and the
face–edge incidence identity. -/
theorem TriangulatedDisk.face_count_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : TriangulatedDisk V) :
    D.faces.card = 2 * Fintype.card V - 2 - D.boundaryEdges.card :=
  (disk_edge_face_counts_of_euler D.euler_eq_one D.incidence_count_eq).2

/-- Vertices of the $\{3, q\}$ disk triangulation up to ring depth $N$: `Sum.inl ()` is the
central vertex (ring $0$), and `Sum.inr ⟨k, i⟩` is the `i`-th vertex of ring $k.1 + 1$
($0 \le k.1 < N$). -/
abbrev HyperbolicDiskVertex (q N : ℕ) : Type :=
  Unit ⊕ (Σ k : Fin N, Fin (ringCount q (k.1 + 1)))

/-- Total vertex count of `HyperbolicDiskVertex q N` equals `diskVertexCount q N`. -/
theorem card_hyperbolicDiskVertex (q N : ℕ) :
    Fintype.card (HyperbolicDiskVertex q N) = diskVertexCount q N := by
  unfold HyperbolicDiskVertex
  rw [diskVertexCount_def, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  congr 1
  induction N with
  | zero =>
    simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Fintype.card_fin] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, hIcc, Finset.sum_insert (by simp)]
    ring

private lemma ringCount_mono {q : ℕ} (hq : 7 ≤ q) (m : ℕ) :
    ringCount q (m + 1) ≤ ringCount q (m + 2) := by
  induction m with
  | zero =>
    rw [ringCount_one, ringCount_two]
    have : 3 ≤ q - 4 := by omega
    nlinarith
  | succ k' ih =>
    rw [show k' + 1 + 2 = k' + 3 by omega, ringCount_succ_three]
    have h2mul : 2 * ringCount q (k' + 2) ≤ (q - 4) * ringCount q (k' + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsub : (q - 4) * ringCount q (k' + 2) - ringCount q (k' + 1) + ringCount q (k' + 1) =
        (q - 4) * ringCount q (k' + 2) :=
      Nat.sub_add_cancel (by linarith)
    have h12 : ringCount q (k' + 1 + 1) = ringCount q (k' + 2) := rfl
    linarith

theorem ringCount_ge_seven {q : ℕ} (hq : 7 ≤ q) (m : ℕ) :
    7 ≤ ringCount q (m + 1) := by
  induction m with
  | zero =>
    rw [ringCount_one]
    exact hq
  | succ k ih =>
    exact ih.trans (ringCount_mono hq k)

/-- Number of child vertices in ring $k+1$ assigned to a vertex of type `eType` or `vType`
in ring $k$: $q - 4$ for `eType` and $q - 5$ for `vType`. -/
@[expose]
def substChildrenCount (q : ℕ) : RingVertexType → ℕ
  | .eType => q - 4
  | .vType => q - 5

private lemma substChildrenCount_eq_length {q : ℕ} (hq : 7 ≤ q) (x : RingVertexType) :
    substChildrenCount q x = (ringSubst q x).length := by
  cases x
  · simp only [substChildrenCount, ringSubst_eType, List.length_cons, List.length_replicate]
    omega
  · simp only [substChildrenCount, ringSubst_vType, List.length_cons, List.length_replicate]
    omega

/-- Starting index in ring $k$ of the block of children belonging to vertex $j$ of ring $k - 1$. -/
@[expose]
def ringChildOffset (q k : ℕ) (j : ℕ) : ℕ :=
  ∑ m ∈ Finset.range j, substChildrenCount q ((ringWord q k).getD m .eType)

theorem ringChildOffset_zero (q k : ℕ) : ringChildOffset q k 0 = 0 := by
  simp [ringChildOffset]

private lemma ringChildOffset_succ (q k j : ℕ) :
    ringChildOffset q k (j + 1) =
      ringChildOffset q k j + substChildrenCount q ((ringWord q k).getD j .eType) := by
  simp [ringChildOffset, Finset.sum_range_succ]

theorem ringChildOffset_mono (q k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ringChildOffset q k a ≤ ringChildOffset q k b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [ringChildOffset_succ]
    omega

theorem ringChildOffset_end {q : ℕ} (hq : 7 ≤ q) (k : ℕ) :
    ringChildOffset q (k + 1) (ringCount q (k + 1)) = ringCount q (k + 2) := by
  unfold ringChildOffset
  have hlen : (ringWord q (k + 1)).length = ringCount q (k + 1) := ringWord_length hq k
  rw [← hlen]
  have hcongr : ∀ m ∈ Finset.range (ringWord q (k + 1)).length,
      substChildrenCount q ((ringWord q (k + 1)).getD m .eType) =
        (ringSubst q ((ringWord q (k + 1)).getD m .eType)).length := by
    intro m _
    exact substChildrenCount_eq_length hq _
  rw [Finset.sum_congr rfl hcongr]
  have hflat :
      (∑ m ∈ Finset.range (ringWord q (k + 1)).length,
        (ringSubst q ((ringWord q (k + 1)).getD m .eType)).length) =
      ((ringWord q (k + 1)).flatMap (ringSubst q)).length := by
    induction (ringWord q (k + 1)) with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.flatMap_cons, List.length_append]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [ih]
      ring
  rw [hflat, ← ringWordSubst_def, ← ringWord_succ_two, ringWord_length hq (k + 1)]

private lemma substChildrenCount_pos {q : ℕ} (hq : 7 ≤ q) (x : RingVertexType) :
    2 ≤ substChildrenCount q x := by
  cases x <;> simp [substChildrenCount] <;> omega

theorem ringChildOffset_lt_next {q : ℕ} (hq : 7 ≤ q) (k : ℕ) (j : ℕ) :
    ringChildOffset q (k + 1) j + 2 ≤ ringChildOffset q (k + 1) (j + 1) := by
  rw [ringChildOffset_succ]
  have h := substChildrenCount_pos hq ((ringWord q (k + 1)).getD j .eType)
  omega

theorem ringChildOffset_lt_end {q : ℕ} (hq : 7 ≤ q) (k : ℕ) {j : ℕ}
    (hj : j < ringCount q (k + 1)) :
    ringChildOffset q (k + 1) j < ringCount q (k + 2) := by
  have h1 := ringChildOffset_lt_next hq k j
  have h2 := ringChildOffset_mono q (k + 1) (show j + 1 ≤ ringCount q (k + 1) by omega)
  rw [ringChildOffset_end hq k] at h2
  omega

/-- Left parent index in ring $k+1$ of vertex $i$ in ring $k+2$, defined as the largest $j$
whose `ringChildOffset` is at most $i$. -/
@[expose]
def parentIndex (q k : ℕ) (i : ℕ) : ℕ :=
  if h : 0 < ringCount q (k + 1) then
    ((Finset.range (ringCount q (k + 1))).filter
      (fun j ↦ ringChildOffset q (k + 1) j ≤ i)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, by simp [ringChildOffset_zero]⟩⟩
  else 0

theorem parentIndex_def (q k i : ℕ) :
    parentIndex q k i =
      if h : 0 < ringCount q (k + 1) then
        ((Finset.range (ringCount q (k + 1))).filter
          (fun j ↦ ringChildOffset q (k + 1) j ≤ i)).max'
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, by simp [ringChildOffset_zero]⟩⟩
      else 0 := rfl

theorem parentIndex_lt {q : ℕ} (hq : 7 ≤ q) (k i : ℕ) :
    parentIndex q k i < ringCount q (k + 1) := by
  have hpos := ringCount_pos hq (k + 1)
  simp only [parentIndex, hpos, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.range (ringCount q (k + 1))).filter (fun j ↦ ringChildOffset q (k + 1) j ≤ i))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, by simp [ringChildOffset_zero]⟩⟩
  exact Finset.mem_range.mp (Finset.mem_filter.mp hmem).1

private lemma ringChildOffset_parentIndex_le {q : ℕ} (hq : 7 ≤ q) (k i : ℕ) :
    ringChildOffset q (k + 1) (parentIndex q k i) ≤ i := by
  have hpos := ringCount_pos hq (k + 1)
  simp only [parentIndex, hpos, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.range (ringCount q (k + 1))).filter (fun j ↦ ringChildOffset q (k + 1) j ≤ i))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, by simp [ringChildOffset_zero]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma lt_ringChildOffset_parentIndex_succ {q : ℕ} (hq : 7 ≤ q) (k : ℕ) {i : ℕ}
    (hi : i < ringCount q (k + 2)) :
    i < ringChildOffset q (k + 1) (parentIndex q k i + 1) := by
  by_contra hle
  push Not at hle
  have hjlt := parentIndex_lt hq k i
  by_cases hlast : parentIndex q k i + 1 = ringCount q (k + 1)
  · rw [hlast, ringChildOffset_end hq k] at hle
    omega
  · have hpos := ringCount_pos hq (k + 1)
    have hmem : parentIndex q k i + 1 ∈
        (Finset.range (ringCount q (k + 1))).filter (fun j ↦ ringChildOffset q (k + 1) j ≤ i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have hmax : parentIndex q k i + 1 ≤ parentIndex q k i := by
      simp only [parentIndex, hpos, ↓reduceDIte] at hmem ⊢
      exact Finset.le_max' _ _ hmem
    omega

theorem parentIndex_eq_of_mem {q : ℕ} (hq : 7 ≤ q) (k j i : ℕ)
    (hj : j < ringCount q (k + 1)) (hlo : ringChildOffset q (k + 1) j ≤ i)
    (hhi : i < ringChildOffset q (k + 1) (j + 1)) :
    parentIndex q k i = j := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : j + 1 ≤ parentIndex q k i := hgt
    have h2 := ringChildOffset_mono q (k + 1) h1
    have h3 := ringChildOffset_parentIndex_le hq k i
    omega
  · have hpos := ringCount_pos hq (k + 1)
    simp only [parentIndex, hpos, ↓reduceDIte]
    exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hlo⟩)

theorem parentIndex_ringChildOffset {q : ℕ} (hq : 7 ≤ q) (k j : ℕ)
    (hj : j < ringCount q (k + 1)) :
    parentIndex q k (ringChildOffset q (k + 1) j) = j :=
  parentIndex_eq_of_mem hq k j _ hj le_rfl (by have := ringChildOffset_lt_next hq k j; omega)

theorem ringChildOffset_inj {q : ℕ} (hq : 7 ≤ q) (k : ℕ) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < ringCount q (k + 1)) (hj₂ : j₂ < ringCount q (k + 1))
    (heq : ringChildOffset q (k + 1) j₁ = ringChildOffset q (k + 1) j₂) :
    j₁ = j₂ := by
  have h1 := parentIndex_ringChildOffset hq k j₁ hj₁
  have h2 := parentIndex_ringChildOffset hq k j₂ hj₂
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Next vertex around a cycle of length $r$ (`(i + 1) mod r`). -/
@[expose]
def cyclicNext {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.1 + 1) % r, Nat.mod_lt _ hr⟩

theorem cyclicNext_val {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (cyclicNext hr i).1 = (i.1 + 1) % r := rfl

/-- Previous vertex around a cycle of length $r$ (`(i + r - 1) mod r`). -/
@[expose]
def cyclicPrev {r : ℕ} (hr : 0 < r) (i : Fin r) : Fin r :=
  ⟨(i.1 + (r - 1)) % r, Nat.mod_lt _ hr⟩

theorem cyclicPrev_val {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (cyclicPrev hr i).1 = (i.1 + (r - 1)) % r := rfl

theorem cyclicNext_ne_self {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    cyclicNext (by omega) i ≠ i := by
  intro h
  have hval : (i.1 + 1) % r = i.1 := congrArg Fin.val h
  by_cases hi : i.1 + 1 < r
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have heq : i.1 + 1 = r := by omega
    rw [heq, Nat.mod_self] at hval
    omega

theorem cyclicNext_ne_cyclicPrev {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    cyclicNext (by omega) i ≠ cyclicPrev (by omega) i := by
  intro h
  have hval : (i.1 + 1) % r = (i.1 + (r - 1)) % r := congrArg Fin.val h
  have hilt : i.1 < r := i.2
  by_cases hi0 : i.1 = 0
  · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · by_cases hir : i.1 + 1 = r
    · rw [hir, Nat.mod_self] at hval
      have h2 : i.1 + (r - 1) = r + (r - 2) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval
      have h2 : i.1 + (r - 1) = r + (i.1 - 1) := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
      omega

theorem cyclicPrev_cyclicNext {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    cyclicPrev hr (cyclicNext hr i) = i := by
  ext
  simp only [cyclicPrev, cyclicNext]
  rw [Nat.mod_add_mod]
  have h1 : i.1 + 1 + (r - 1) = i.1 + r := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem cyclicNext_cyclicPrev {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    cyclicNext hr (cyclicPrev hr i) = i := by
  ext
  simp only [cyclicPrev, cyclicNext]
  rw [Nat.mod_add_mod]
  have h1 : i.1 + (r - 1) + 1 = i.1 + r := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

theorem cyclicNext_inj {r : ℕ} (hr : 1 ≤ r) {i j : Fin r}
    (h : cyclicNext hr i = cyclicNext hr j) : i = j := by
  have := congrArg (cyclicPrev hr) h
  simpa [cyclicPrev_cyclicNext hr] using this

theorem cyclicPrev_inj {r : ℕ} (hr : 1 ≤ r) {i j : Fin r}
    (h : cyclicPrev hr i = cyclicPrev hr j) : i = j := by
  have := congrArg (cyclicNext hr) h
  simpa [cyclicNext_cyclicPrev hr] using this

theorem cyclicPrev_ne_self {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    cyclicPrev (by omega) i ≠ i := by
  intro h
  have := congrArg (cyclicNext (by omega)) h
  rw [cyclicNext_cyclicPrev] at this
  exact cyclicNext_ne_self hr i this.symm

/-- Raw adjacency relation for the $\{3, q\}$ triangulation to ring depth $N$. -/
@[expose]
def hyperbolicDiskAdj {q N : ℕ} (hq : 7 ≤ q) :
    HyperbolicDiskVertex q N → HyperbolicDiskVertex q N → Bool
  | .inl (), .inl () => false
  | .inl (), .inr ⟨k, _⟩ => k.1 == 0
  | .inr ⟨k, _⟩, .inl () => k.1 == 0
  | .inr ⟨k₁, i₁⟩, .inr ⟨k₂, i₂⟩ =>
    if _ : k₁ = k₂ then
      let r := ringCount q (k₁.1 + 1)
      ((i₁.1 + 1) % r == i₂.1) || ((i₂.1 + 1) % r == i₁.1)
    else if _ : k₁.1 + 1 = k₂.1 then
      let j := parentIndex q k₁.1 i₂.1
      let r₁ := ringCount q (k₁.1 + 1)
      let hr₁ : 0 < r₁ := ringCount_pos hq (k₁.1 + 1)
      (i₁.1 == j) ||
        ((i₂.1 == ringChildOffset q (k₁.1 + 1) j) &&
          (i₁ == cyclicPrev hr₁ ⟨j, parentIndex_lt hq k₁.1 i₂.1⟩))
    else if _ : k₂.1 + 1 = k₁.1 then
      let j := parentIndex q k₂.1 i₁.1
      let r₂ := ringCount q (k₂.1 + 1)
      let hr₂ : 0 < r₂ := ringCount_pos hq (k₂.1 + 1)
      (i₂.1 == j) ||
        ((i₁.1 == ringChildOffset q (k₂.1 + 1) j) &&
          (i₂ == cyclicPrev hr₂ ⟨j, parentIndex_lt hq k₂.1 i₁.1⟩))
    else
      false

private lemma hyperbolicDiskAdj_symm {q N : ℕ} (hq : 7 ≤ q)
    (u v : HyperbolicDiskVertex q N) :
    hyperbolicDiskAdj hq u v = hyperbolicDiskAdj hq v u := by
  rcases u with ⟨⟩ | ⟨k₁, i₁⟩ <;> rcases v with ⟨⟩ | ⟨k₂, i₂⟩
  · rfl
  · rfl
  · rfl
  · simp only [hyperbolicDiskAdj]
    by_cases h : k₁ = k₂
    · subst h
      simp [Bool.or_comm]
    · have h' : k₂ ≠ k₁ := Ne.symm h
      simp only [h, h', ↓reduceDIte]
      by_cases h1 : k₁.1 + 1 = k₂.1
      · have h2 : ¬ (k₂.1 + 1 = k₁.1) := by omega
        simp [h1, h2]
      · by_cases h2 : k₂.1 + 1 = k₁.1
        · simp [h1, h2]
        · simp [h1, h2]

private lemma hyperbolicDiskAdj_loopless {q N : ℕ} (hq : 7 ≤ q)
    (u : HyperbolicDiskVertex q N) :
    hyperbolicDiskAdj hq u u = false := by
  rcases u with ⟨⟩ | ⟨k, i⟩
  · rfl
  · simp only [hyperbolicDiskAdj, ↓reduceDIte, Bool.or_self, beq_eq_false_iff_ne]
    have hr := ringCount_ge_seven hq k.1
    intro heq
    exact cyclicNext_ne_self (by omega) i (Fin.ext heq)

/-- The $\{3, q\}$ ring-disk simple graph up to ring $N$. -/
@[expose]
def hyperbolicDiskGraph {q N : ℕ} (hq : 7 ≤ q) : SimpleGraph (HyperbolicDiskVertex q N) where
  Adj u v := hyperbolicDiskAdj hq u v = true
  symm := ⟨fun u v h ↦ by rw [hyperbolicDiskAdj_symm]; exact h⟩
  loopless := ⟨fun u h ↦ by rw [hyperbolicDiskAdj_loopless] at h; exact Bool.noConfusion h⟩

@[simp]
theorem hyperbolicDiskGraph_adj {q N : ℕ} (hq : 7 ≤ q) (u v : HyperbolicDiskVertex q N) :
    (hyperbolicDiskGraph (N := N) hq).Adj u v ↔ hyperbolicDiskAdj hq u v = true := Iff.rfl

@[simp]
theorem hyperbolicDiskAdj_center_center {q N : ℕ} (hq : 7 ≤ q) (u v : Unit) :
    hyperbolicDiskAdj (N := N) hq (.inl u) (.inl v) = false := rfl

@[simp]
theorem hyperbolicDiskAdj_center_ring {q N : ℕ} (hq : 7 ≤ q) (u : Unit) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    hyperbolicDiskAdj (N := N) hq (.inl u) (.inr ⟨k, i⟩) = (k.1 == 0) := rfl

@[simp]
theorem hyperbolicDiskAdj_ring_center {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) (u : Unit) :
    hyperbolicDiskAdj (N := N) hq (.inr ⟨k, i⟩) (.inl u) = (k.1 == 0) := rfl

theorem hyperbolicDiskAdj_ring_ring {q N : ℕ} (hq : 7 ≤ q) (k₁ k₂ : Fin N)
    (i₁ : Fin (ringCount q (k₁.1 + 1))) (i₂ : Fin (ringCount q (k₂.1 + 1))) :
    hyperbolicDiskAdj (N := N) hq (.inr ⟨k₁, i₁⟩) (.inr ⟨k₂, i₂⟩) =
      if _ : k₁ = k₂ then
        let r := ringCount q (k₁.1 + 1)
        ((i₁.1 + 1) % r == i₂.1) || ((i₂.1 + 1) % r == i₁.1)
      else if _ : k₁.1 + 1 = k₂.1 then
        let j := parentIndex q k₁.1 i₂.1
        let r₁ := ringCount q (k₁.1 + 1)
        let hr₁ : 0 < r₁ := ringCount_pos hq (k₁.1 + 1)
        (i₁.1 == j) ||
          ((i₂.1 == ringChildOffset q (k₁.1 + 1) j) &&
            (i₁ == cyclicPrev hr₁ ⟨j, parentIndex_lt hq k₁.1 i₂.1⟩))
      else if _ : k₂.1 + 1 = k₁.1 then
        let j := parentIndex q k₂.1 i₁.1
        let r₂ := ringCount q (k₂.1 + 1)
        let hr₂ : 0 < r₂ := ringCount_pos hq (k₂.1 + 1)
        (i₂.1 == j) ||
          ((i₁.1 == ringChildOffset q (k₂.1 + 1) j) &&
            (i₂ == cyclicPrev hr₂ ⟨j, parentIndex_lt hq k₂.1 i₁.1⟩))
      else
        false := rfl

instance instDecidableRelHyperbolicDiskAdj {q N : ℕ} (hq : 7 ≤ q) :
    DecidableRel (hyperbolicDiskGraph (N := N) hq).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (hyperbolicDiskAdj hq u v = true))

/-- Boundary edges of `hyperbolicDiskGraph`: the $r_N$ rim edges of the outermost ring $N$. -/
@[expose]
def hyperbolicDiskBoundary {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    Finset (Sym2 (HyperbolicDiskVertex q N)) :=
  let kLast : Fin N := ⟨N - 1, by omega⟩
  let r := ringCount q (kLast.1 + 1)
  let hr : 0 < r := ringCount_pos hq (kLast.1 + 1)
  Finset.univ.image (fun i : Fin r ↦
    s(Sum.inr ⟨kLast, i⟩, Sum.inr ⟨kLast, cyclicNext hr i⟩))

/-- The $q$ central triangular faces incident to the origin `Sum.inl ()` and ring $1$. -/
@[expose]
def centralDiskFaces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    Finset (Finset (HyperbolicDiskVertex q N)) :=
  let r₁ := ringCount q 1
  let hr₁ : 0 < r₁ := ringCount_pos hq 1
  Finset.univ.image (fun i : Fin r₁ ↦
    ({Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩,
      Sum.inr ⟨⟨0, hN⟩, cyclicNext hr₁ i⟩} : Finset (HyperbolicDiskVertex q N)))

theorem centralDiskFaces_def {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    centralDiskFaces (N := N) hq hN =
      let r₁ := ringCount q 1
      let hr₁ : 0 < r₁ := ringCount_pos hq 1
      Finset.univ.image (fun i : Fin r₁ ↦
        ({Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩,
          Sum.inr ⟨⟨0, hN⟩, cyclicNext hr₁ i⟩} : Finset (HyperbolicDiskVertex q N))) := rfl

/-- The $r_{k+1}$ downward-pointing triangles spanning an inner edge `(j - 1, j)` in ring
$k+1$ and their shared child `ringChildOffset j` in ring $k+2$. -/
@[expose]
def downwardStepFaces {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    Finset (Finset (HyperbolicDiskVertex q N)) :=
  let k₁ : Fin N := ⟨k.1, by omega⟩
  let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
  let r₁ := ringCount q (k₁.1 + 1)
  let hr₁ : 0 < r₁ := ringCount_pos hq (k₁.1 + 1)
  Finset.univ.image (fun j : Fin r₁ ↦
    ({Sum.inr ⟨k₁, cyclicPrev hr₁ j⟩, Sum.inr ⟨k₁, j⟩,
      Sum.inr ⟨k₂, ⟨ringChildOffset q (k₁.1 + 1) j.1,
        ringChildOffset_lt_end hq k₁.1 j.2⟩⟩} : Finset (HyperbolicDiskVertex q N)))

/-- The $r_{k+2}$ upward-pointing triangles spanning an outer edge `(i, i + 1)` in ring $k+2$
and their common left parent `parentIndex i` in ring $k+1$. -/
@[expose]
def upwardStepFaces {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    Finset (Finset (HyperbolicDiskVertex q N)) :=
  let k₁ : Fin N := ⟨k.1, by omega⟩
  let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
  let r₂ := ringCount q (k₂.1 + 1)
  let hr₂ : 0 < r₂ := ringCount_pos hq (k₂.1 + 1)
  Finset.univ.image (fun i : Fin r₂ ↦
    ({Sum.inr ⟨k₁, ⟨parentIndex q k₁.1 i.1, parentIndex_lt hq k₁.1 i.1⟩⟩,
      Sum.inr ⟨k₂, i⟩,
      Sum.inr ⟨k₂, cyclicNext hr₂ i⟩} : Finset (HyperbolicDiskVertex q N)))

/-- Genuine triangular faces of `hyperbolicDiskGraph`:
- $q$ central triangles `{center, (1, i), (1, i+1)}`;
- $r_k$ downward triangles `{(k, j-1), (k, j), (k+1, off_j)}` per ring step;
- $r_{k+1}$ upward triangles `{(k, parentLeft(i)), (k+1, i), (k+1, i+1)}` per ring step. -/
@[expose]
def hyperbolicDiskFaces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    Finset (Finset (HyperbolicDiskVertex q N)) :=
  centralDiskFaces hq hN ∪
    (Finset.univ.biUnion (fun k : Fin (N - 1) ↦ downwardStepFaces hq k ∪ upwardStepFaces hq k))

theorem hyperbolicDiskFaces_def {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    hyperbolicDiskFaces (N := N) hq hN =
      centralDiskFaces hq hN ∪
        (Finset.univ.biUnion
          (fun k : Fin (N - 1) ↦ downwardStepFaces hq k ∪ upwardStepFaces hq k)) := rfl

theorem adj_center_ring0 {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) (i : Fin (ringCount q 1)) :
    (hyperbolicDiskGraph (N := N) hq).Adj (.inl ()) (.inr ⟨⟨0, hN⟩, i⟩) := by
  simp [hyperbolicDiskGraph, hyperbolicDiskAdj]

theorem adj_ring_next {q N : ℕ} (hq : 7 ≤ q) (k : Fin N)
    (i : Fin (ringCount q (k.1 + 1))) :
    (hyperbolicDiskGraph (N := N) hq).Adj
      (.inr ⟨k, i⟩) (.inr ⟨k, cyclicNext (ringCount_pos hq (k.1 + 1)) i⟩) := by
  simp [hyperbolicDiskGraph, hyperbolicDiskAdj, cyclicNext]

theorem adj_parent_upward {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    (i : Fin (ringCount q (k.1 + 2))) :
    (hyperbolicDiskGraph (N := N) hq).Adj
      (.inr ⟨⟨k.1, by omega⟩, ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, i⟩) := by
  simp [hyperbolicDiskGraph, hyperbolicDiskAdj]

theorem adj_parent_shared {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    (j : Fin (ringCount q (k.1 + 1))) :
    (hyperbolicDiskGraph (N := N) hq).Adj
      (.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩) := by
  have hne : (⟨k.1, by omega⟩ : Fin N) ≠ ⟨k.1 + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [hyperbolicDiskGraph, hyperbolicDiskAdj, hne, ↓reduceDIte, Bool.or_eq_true,
    beq_iff_eq, parentIndex_ringChildOffset hq k.1 j.1 j.2]
  right
  simp

theorem adj_parent_cyclicNext {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1))
    (i : Fin (ringCount q (k.1 + 2))) :
    (hyperbolicDiskGraph (N := N) hq).Adj
      (.inr ⟨⟨k.1, by omega⟩, ⟨parentIndex q k.1 i.1, parentIndex_lt hq k.1 i.1⟩⟩)
      (.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩) := by
  have hr₂ : 0 < ringCount q (k.1 + 2) := ringCount_pos hq (k.1 + 2)
  have hr₁ : 0 < ringCount q (k.1 + 1) := ringCount_pos hq (k.1 + 1)
  have hj := parentIndex_lt hq k.1 i.1
  have hlo := ringChildOffset_parentIndex_le hq k.1 i.1
  have hhi := lt_ringChildOffset_parentIndex_succ hq k.1 i.2
  by_cases hwrap : i.1 + 1 = ringCount q (k.1 + 2)
  · have hnext0 : (cyclicNext hr₂ i).1 = 0 := by
      simp [cyclicNext, hwrap]
    have hj_last : parentIndex q k.1 i.1 + 1 = ringCount q (k.1 + 1) := by
      by_contra hne
      have hmono := ringChildOffset_mono q (k.1 + 1) (show parentIndex q k.1 i.1 + 1 + 1 ≤
        ringCount q (k.1 + 1) by omega)
      rw [ringChildOffset_end hq k.1] at hmono
      have hstep := ringChildOffset_lt_next hq k.1 (parentIndex q k.1 i.1 + 1)
      omega
    have h0_eq : (cyclicNext hr₂ i) = ⟨ringChildOffset q (k.1 + 1) 0,
        ringChildOffset_lt_end hq k.1 hr₁⟩ := by
      ext
      simp [hnext0, ringChildOffset_zero]
    rw [h0_eq]
    have hprev0 : (⟨parentIndex q k.1 i.1, hj⟩ : Fin (ringCount q (k.1 + 1))) =
        cyclicPrev hr₁ ⟨0, hr₁⟩ := by
      ext
      simp only [cyclicPrev, zero_add]
      rw [Nat.mod_eq_of_lt (by omega : ringCount q (k.1 + 1) - 1 < ringCount q (k.1 + 1))]
      omega
    rw [hprev0]
    exact adj_parent_shared hq k ⟨0, hr₁⟩
  · have hnext_eq : (cyclicNext hr₂ i).1 = i.1 + 1 := by
      simp [cyclicNext, Nat.mod_eq_of_lt (by omega : i.1 + 1 < ringCount q (k.1 + 2))]
    by_cases hsame : i.1 + 1 < ringChildOffset q (k.1 + 1) (parentIndex q k.1 i.1 + 1)
    · have hp_next : parentIndex q k.1 (cyclicNext hr₂ i).1 = parentIndex q k.1 i.1 := by
        rw [hnext_eq]
        exact parentIndex_eq_of_mem hq k.1 (parentIndex q k.1 i.1) (i.1 + 1) hj
          (by omega) hsame
      have hfin : (⟨parentIndex q k.1 i.1, hj⟩ : Fin (ringCount q (k.1 + 1))) =
          ⟨parentIndex q k.1 (cyclicNext hr₂ i).1, parentIndex_lt hq k.1 _⟩ := by
        ext; exact hp_next.symm
      rw [hfin]
      exact adj_parent_upward hq k (cyclicNext hr₂ i)
    · have heq_off : (cyclicNext hr₂ i).1 =
          ringChildOffset q (k.1 + 1) (parentIndex q k.1 i.1 + 1) := by omega
      have hj_succ : parentIndex q k.1 i.1 + 1 < ringCount q (k.1 + 1) := by
        by_contra hge
        have heq_r : parentIndex q k.1 i.1 + 1 = ringCount q (k.1 + 1) := by omega
        rw [heq_r, ringChildOffset_end hq k.1] at heq_off
        omega
      have hfin_next : cyclicNext hr₂ i =
          ⟨ringChildOffset q (k.1 + 1) (parentIndex q k.1 i.1 + 1),
            ringChildOffset_lt_end hq k.1 hj_succ⟩ := by
        ext; exact heq_off
      rw [hfin_next]
      have hprev : (⟨parentIndex q k.1 i.1, hj⟩ : Fin (ringCount q (k.1 + 1))) =
          cyclicPrev hr₁ ⟨parentIndex q k.1 i.1 + 1, hj_succ⟩ := by
        ext
        simp only [cyclicPrev]
        have hr7 := ringCount_ge_seven hq k.1
        have hsum : parentIndex q k.1 i.1 + 1 + (ringCount q (k.1 + 1) - 1) =
            ringCount q (k.1 + 1) + parentIndex q k.1 i.1 := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
      rw [hprev]
      exact adj_parent_shared hq k ⟨parentIndex q k.1 i.1 + 1, hj_succ⟩

/-- Connectedness of `hyperbolicDiskGraph`. -/
theorem hyperbolicDiskGraph_connected {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (hyperbolicDiskGraph (N := N) hq).Connected where
  preconnected := by
    suffices hcenter : ∀ u : HyperbolicDiskVertex q N,
        (hyperbolicDiskGraph (N := N) hq).Reachable u (.inl ()) by
      intro u v
      exact (hcenter u).trans (hcenter v).symm
    intro u
    rcases u with ⟨⟩ | ⟨k, i⟩
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨m, hm⟩ := k
      induction m with
      | zero =>
        exact (adj_center_ring0 hq hN i).symm.reachable
      | succ d ih =>
        let k' : Fin (N - 1) := ⟨d, by omega⟩
        let p : Fin (ringCount q (d + 1)) :=
          ⟨parentIndex q d i.1, parentIndex_lt hq d i.1⟩
        have hadj := adj_parent_upward hq k' i
        exact hadj.symm.reachable.trans (ih (by omega) p)
  nonempty := ⟨.inl ()⟩

private lemma card_centralDiskFaces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (centralDiskFaces (N := N) hq hN).card = ringCount q 1 := by
  unfold centralDiskFaces
  rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
  have hr7 : 7 ≤ ringCount q 1 := ringCount_ge_seven hq 0
  have hmem : (Sum.inr ⟨⟨0, hN⟩, i₁⟩ : HyperbolicDiskVertex q N) ∈
      ({Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i₂⟩,
        Sum.inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i₂⟩} :
        Finset (HyperbolicDiskVertex q N)) := by
    rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
    Sigma.mk.injEq, heq_eq_eq, true_and, false_or] at hmem
  rcases hmem with rfl | hnext
  · rfl
  · have hmem2 : (Sum.inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i₁⟩ :
        HyperbolicDiskVertex q N) ∈
        ({Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i₂⟩,
          Sum.inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i₂⟩} :
          Finset (HyperbolicDiskVertex q N)) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and, false_or] at hmem2
    rcases hmem2 with h1 | h2
    · exfalso
      rw [hnext] at h1
      have h1' := congrArg (cyclicPrev (ringCount_pos hq 1)) h1
      rw [cyclicPrev_cyclicNext] at h1'
      exact absurd h1' (cyclicNext_ne_cyclicPrev (by omega) i₂)
    · have h10 : 1 ≤ ringCount q (0 + 1) := by change 1 ≤ ringCount q 1; omega
      exact cyclicNext_inj h10 h2

private lemma card_downwardStepFaces {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    (downwardStepFaces (N := N) hq k).card = ringCount q (k.1 + 1) := by
  unfold downwardStepFaces
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ ?_), Finset.card_fin]
  have hmem : (Sum.inr ⟨⟨k.1 + 1, by omega⟩,
      ⟨ringChildOffset q (k.1 + 1) j₁.1, ringChildOffset_lt_end hq k.1 j₁.2⟩⟩ :
      HyperbolicDiskVertex q N) ∈
      ({Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j₂⟩,
        Sum.inr ⟨⟨k.1, by omega⟩, j₂⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩,
          ⟨ringChildOffset q (k.1 + 1) j₂.1, ringChildOffset_lt_end hq k.1 j₂.2⟩⟩} :
        Finset (HyperbolicDiskVertex q N)) := by
    rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sigma.mk.injEq,
    Nat.add_eq_left, one_ne_zero, false_and, false_or, true_and, heq_eq_eq,
    Fin.ext_iff] at hmem
  exact Fin.ext (ringChildOffset_inj hq k.1 j₁.2 j₂.2 hmem)

private lemma card_upwardStepFaces {q N : ℕ} (hq : 7 ≤ q) (k : Fin (N - 1)) :
    (upwardStepFaces (N := N) hq k).card = ringCount q (k.1 + 2) := by
  unfold upwardStepFaces
  rw [Finset.card_image_of_injective _ (fun i₁ i₂ h ↦ ?_), Finset.card_fin]
  have hr7 : 7 ≤ ringCount q (k.1 + 2) := ringCount_ge_seven hq (k.1 + 1)
  have hmem : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₁⟩ : HyperbolicDiskVertex q N) ∈
      ({Sum.inr ⟨⟨k.1, by omega⟩, ⟨parentIndex q k.1 i₂.1, parentIndex_lt hq k.1 i₂.1⟩⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩,
        Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i₂⟩} :
        Finset (HyperbolicDiskVertex q N)) := by
    rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sigma.mk.injEq,
    Fin.mk.injEq, true_and, heq_eq_eq] at hmem
  rcases hmem with ⟨hk, _⟩ | rfl | hnext
  · omega
  · rfl
  · have hmem2 : (Sum.inr ⟨⟨k.1 + 1, by omega⟩,
        cyclicNext (ringCount_pos hq (k.1 + 2)) i₁⟩ : HyperbolicDiskVertex q N) ∈
        ({Sum.inr ⟨⟨k.1, by omega⟩, ⟨parentIndex q k.1 i₂.1, parentIndex_lt hq k.1 i₂.1⟩⟩,
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, i₂⟩,
          Sum.inr ⟨⟨k.1 + 1, by omega⟩, cyclicNext (ringCount_pos hq (k.1 + 2)) i₂⟩} :
          Finset (HyperbolicDiskVertex q N)) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sigma.mk.injEq,
      Fin.mk.injEq, true_and, heq_eq_eq] at hmem2
    rcases hmem2 with ⟨hk, _⟩ | h1 | h2
    · omega
    · exfalso
      rw [hnext] at h1
      have h1' := congrArg (cyclicPrev (ringCount_pos hq (k.1 + 2))) h1
      rw [cyclicPrev_cyclicNext] at h1'
      have h3 : 3 ≤ ringCount q (k.1 + 2) := Nat.le_trans (by decide) hr7
      exact absurd h1' (cyclicNext_ne_cyclicPrev h3 i₂)
    · have h12 : 1 ≤ ringCount q (k.1 + 1 + 1) := by change 1 ≤ ringCount q (k.1 + 2); omega
      exact cyclicNext_inj h12 h2

/-- Total face count of `hyperbolicDiskFaces` equals $2V_N - 2 - b_N$. -/
theorem card_hyperbolicDiskFaces {q N : ℕ} (hq : 7 ≤ q) (hN : 1 ≤ N) :
    (hyperbolicDiskFaces (N := N) hq hN).card =
      2 * diskVertexCount q N - 2 - ringCount q N := by
  unfold hyperbolicDiskFaces
  have hdisj0 : Disjoint (centralDiskFaces (N := N) hq hN)
      (Finset.univ.biUnion (fun k : Fin (N - 1) ↦
        downwardStepFaces hq k ∪ upwardStepFaces hq k)) := by
    rw [Finset.disjoint_left]
    intro t ht0 hts
    rcases Finset.mem_image.mp ht0 with ⟨i, _, rfl⟩
    rcases Finset.mem_biUnion.mp hts with ⟨k, _, htk⟩
    have hcenter : (Sum.inl () : HyperbolicDiskVertex q N) ∈
        ({Sum.inl (), Sum.inr ⟨⟨0, hN⟩, i⟩,
          Sum.inr ⟨⟨0, hN⟩, cyclicNext (ringCount_pos hq 1) i⟩} :
          Finset (HyperbolicDiskVertex q N)) := by simp
    rcases Finset.mem_union.mp htk with hd | hu
    · rcases Finset.mem_image.mp hd with ⟨j, _, hdj⟩
      rw [← hdj] at hcenter
      simp at hcenter
    · rcases Finset.mem_image.mp hu with ⟨i', _, hui⟩
      rw [← hui] at hcenter
      simp at hcenter
  rw [Finset.card_union_of_disjoint hdisj0, card_centralDiskFaces hq hN]
  have hdisj_k : ∀ k₁ ∈ (Finset.univ : Finset (Fin (N - 1))),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin (N - 1))), k₁ ≠ k₂ →
      Disjoint (downwardStepFaces (N := N) hq k₁ ∪ upwardStepFaces hq k₁)
        (downwardStepFaces (N := N) hq k₂ ∪ upwardStepFaces hq k₂) := by
    intro k₁ _ k₂ _ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have hmax1 : ∀ u ∈ t, match u with | .inl () => False | .inr ⟨k, _⟩ => k.1 ≤ k₁.1 + 1 := by
      rcases Finset.mem_union.mp ht₁ with hd | hu
      · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
    have hmin1 : ∀ u ∈ t, match u with | .inl () => False | .inr ⟨k, _⟩ => k₁.1 ≤ k.1 := by
      rcases Finset.mem_union.mp ht₁ with hd | hu
      · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
    have hmax2 : ∀ u ∈ t, match u with | .inl () => False | .inr ⟨k, _⟩ => k.1 ≤ k₂.1 + 1 := by
      rcases Finset.mem_union.mp ht₂ with hd | hu
      · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
    have hmin2 : ∀ u ∈ t, match u with | .inl () => False | .inr ⟨k, _⟩ => k₂.1 ≤ k.1 := by
      rcases Finset.mem_union.mp ht₂ with hd | hu
      · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> dsimp <;> omega
    have hex1 : ∃ u ∈ t, match u with | .inl () => False | .inr ⟨k, _⟩ => k.1 = k₁.1 := by
      rcases Finset.mem_union.mp ht₁ with hd | hu
      · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        exact ⟨Sum.inr ⟨⟨k₁.1, by omega⟩, j⟩, by simp, rfl⟩
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ⟨Sum.inr ⟨⟨k₁.1, by omega⟩,
          ⟨parentIndex q k₁.1 i.1, parentIndex_lt hq k₁.1 i.1⟩⟩, by simp, rfl⟩
    have hex2 : ∃ u ∈ t, match u with | .inl () => False | .inr ⟨k, _⟩ => k.1 = k₂.1 := by
      rcases Finset.mem_union.mp ht₂ with hd | hu
      · rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
        exact ⟨Sum.inr ⟨⟨k₂.1, by omega⟩, j⟩, by simp, rfl⟩
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact ⟨Sum.inr ⟨⟨k₂.1, by omega⟩,
          ⟨parentIndex q k₂.1 i.1, parentIndex_lt hq k₂.1 i.1⟩⟩, by simp, rfl⟩
    rcases hex1 with ⟨u1, hu1, hk1⟩; have hb1 := hmin2 u1 hu1
    rcases hex2 with ⟨u2, hu2, hk2⟩; have hb2 := hmin1 u2 hu2
    rcases u1 with ⟨⟩ | ⟨r1, _⟩; · exact hk1
    rcases u2 with ⟨⟩ | ⟨r2, _⟩; · exact hk2
    have heq : k₁.1 = k₂.1 := by omega
    exact hne (Fin.ext heq)
  rw [Finset.card_biUnion hdisj_k]
  have hstep : ∀ k : Fin (N - 1),
      (downwardStepFaces (N := N) hq k ∪ upwardStepFaces hq k).card =
        ringCount q (k.1 + 1) + ringCount q (k.1 + 2) := by
    intro k
    have hdu : Disjoint (downwardStepFaces (N := N) hq k) (upwardStepFaces hq k) := by
      rw [Finset.disjoint_left]
      intro t hd hu
      rcases Finset.mem_image.mp hd with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨i, _, hti⟩
      have hmem : (Sum.inr ⟨⟨k.1 + 1, by omega⟩,
          cyclicNext (ringCount_pos hq (k.1 + 2)) i⟩ : HyperbolicDiskVertex q N) ∈
          ({Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩,
            Sum.inr ⟨⟨k.1, by omega⟩, j⟩,
            Sum.inr ⟨⟨k.1 + 1, by omega⟩,
              ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩} :
            Finset (HyperbolicDiskVertex q N)) := by
        rw [← hti]; simp
      have hmem2 : (Sum.inr ⟨⟨k.1 + 1, by omega⟩, i⟩ : HyperbolicDiskVertex q N) ∈
          ({Sum.inr ⟨⟨k.1, by omega⟩, cyclicPrev (ringCount_pos hq (k.1 + 1)) j⟩,
            Sum.inr ⟨⟨k.1, by omega⟩, j⟩,
            Sum.inr ⟨⟨k.1 + 1, by omega⟩,
              ⟨ringChildOffset q (k.1 + 1) j.1, ringChildOffset_lt_end hq k.1 j.2⟩⟩} :
            Finset (HyperbolicDiskVertex q N)) := by
        rw [← hti]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sigma.mk.injEq,
        Fin.mk.injEq, Nat.add_eq_left, one_ne_zero, false_and, false_or, true_and,
        heq_eq_eq] at hmem hmem2
      rw [← hmem2] at hmem
      have hr7 : 7 ≤ ringCount q (k.1 + 2) := ringCount_ge_seven hq (k.1 + 1)
      have h2 : 2 ≤ ringCount q (k.1 + 2) := Nat.le_trans (by decide) hr7
      have hmem' : cyclicNext (ringCount_pos hq (k.1 + 2)) i = i := by
        ext
        exact (congrArg Fin.val hmem : _ = _)
      exact cyclicNext_ne_self h2 i hmem'
    rw [Finset.card_union_of_disjoint hdu, card_downwardStepFaces hq k, card_upwardStepFaces hq k]
  simp only [hstep]
  clear hdisj0 hdisj_k hstep
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  simp only [Nat.succ_sub_one]
  induction M with
  | zero =>
    rw [diskVertexCount_def]
    simp only [Nat.succ_eq_add_one, zero_add, Finset.Icc_self, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    omega
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hV : diskVertexCount q (m + 2) = diskVertexCount q (m + 1) + ringCount q (m + 2) := by
      rw [diskVertexCount_def, diskVertexCount_def, hIcc, Finset.sum_insert (by simp)]
      ring
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← add_assoc, ih, hV]
    change 2 * diskVertexCount q (m + 1) - 2 - ringCount q (m + 1) +
        (ringCount q (m + 1) + ringCount q (m + 2)) =
      2 * (diskVertexCount q (m + 1) + ringCount q (m + 2)) - 2 - ringCount q (m + 2)
    have hpos1 : ringCount q (m + 1) ≤ 2 * diskVertexCount q (m + 1) - 2 := by
      rw [diskVertexCount_def]
      have hmem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hle := Finset.single_le_sum (f := fun n ↦ ringCount q n) (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    have hV1 : 1 ≤ diskVertexCount q (m + 1) := by
      rw [diskVertexCount_def]
      omega
    omega

end Papers.arxiv_2609_30347
