module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25188.LocalRules

/-!
# Boundary-Deletion Counterexample for Unmodified Local Graph Rewriting

This module constructs a genuine-carrier counterexample on spatial positions `ℤ`, three-port
alphabet `Fin 3`, boolean state set `Bool`, and the closed universal graph family
`Set.univ : Set (CausalGraph ℤ (Fin 3) Bool)`, demonstrating that a border-preserving local rule
without internal-position retention (`LocalRule.PreservesInternalPositions`) can delete a boundary
position inside its selected neighbourhood and strictly shrink the set of dangling edges, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25188.IsTriadAt`, `Papers.arxiv_2609_25188.isTriadAt_def`,
  `Papers.arxiv_2609_25188.IsTriadAt.positions_ne`,
  `Papers.arxiv_2609_25188.IsTriadAt.unique`
- `Papers.arxiv_2609_25188.errataNbhdScheme`,
  `Papers.arxiv_2609_25188.mem_errataNbhdScheme_dom_iff`,
  `Papers.arxiv_2609_25188.errataNbhdScheme_nbhd_of_isTriadAt`
- `Papers.arxiv_2609_25188.errataLocalRule`,
  `Papers.arxiv_2609_25188.not_preservesInternalPositions_errataLocalRule`
- `Papers.arxiv_2609_25188.errataAmbientGraph`,
  `Papers.arxiv_2609_25188.lemma_3_3_unmodified_counterexample`,
  `Papers.arxiv_2609_25188.errataAmbientGraph_apply_zero_interface`

## Source correspondence

- `main.tex`:
  - Def. 3.7 (line 1276): `isClosedFamily_univ` over `(ℤ, Fin 3, Bool)`.
  - Def. 3.9 & Def. 3.10 (lines 1411–1435, 1562–1573): `errataNbhdScheme`, `errataLocalRule`.
  - Lem. 3.3 (`\label{lem:border edges are preserved}`, lines 1625–1636) and Cor. 5.1
    (`\label{cor:* easy name preservation}`, lines 2230–2241) for length-1 schedule `ω = [0]`:
    `lemma_3_3_unmodified_counterexample`, `errataAmbientGraph_apply_zero_interface`,
    `not_preservesInternalPositions_errataLocalRule`.

## Formalization Notes

In `arXiv:2609.25188v1`, Definition 3.10 (`main.tex` lines 1562–1573) requires a local rule `A_x`
to preserve disk borders (`(A x (N.disk x G)).border = (N.disk x G).border`) without forbidding
deletion of an internal position inside `N.nbhd x G`. In Lemma 3.3 (`main.tex` line 1633) and
Corollary 5.1 (`main.tex` lines 2230–2241), from `e ∈ (A x H).edges` linking `u ∈ G.internal` at
a boundary position to `v ∈ G.border ⊆ H.internal`, `u` can become a border vertex of `A x H`
while `(A x G).border = G.border` remains attached to another internal vertex of `A x G` via a
second port (`lemma_3_3_unmodified_counterexample`, `errataAmbientGraph_apply_zero_interface`).
Full boundary-vertex and dangling-edge preservation holds under
`LocalRule.PreservesInternalPositions` (`boundary_and_danglingEdges_preserved`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### 1. Triad Pattern, Uniqueness, and Induced Disk Structure -/

/-- Explicit vertex-witness predicate for a directed three-vertex triad rooted at past position
`x` on a causal port graph over `(ℤ, Fin 3, Bool)`. -/
private def IsTriadWitness (x : ℤ) (u u_y v_z : Name ℤ)
    (G : CausalGraph ℤ (Fin 3) Bool) : Prop :=
  u ∈ G.past ∧ u.pos = x ∧
  u_y ∈ G.internal ∧
  v_z ∈ G.verts ∧
  (⟨u, 0⟩, ⟨u_y, 0⟩) ∈ G.edges ∧
  (⟨u, 1⟩, ⟨v_z, 1⟩) ∈ G.edges ∧
  (⟨u_y, 2⟩, ⟨v_z, 2⟩) ∈ G.edges ∧
  ∀ e ∈ G.edges, e.1 ≠ ⟨u, 2⟩ ∧ e.2 ≠ ⟨u, 2⟩ ∧ e.1 ≠ ⟨u_y, 1⟩ ∧ e.2 ≠ ⟨u_y, 1⟩

/-- Predicate asserting that `G : CausalGraph ℤ (Fin 3) Bool` carries a triad rooted at past
position `x`, with internal intermediate vertex at position `y` and target vertex at position `z`,
connected by port edges `(0 → 0)`, `(1 → 1)`, and `(2 → 2)`, and leaving ports `⟨u, 2⟩` and
`⟨u_y, 1⟩` incident to no edges of `G`. -/
def IsTriadAt (x y z : ℤ) (G : CausalGraph ℤ (Fin 3) Bool) : Prop :=
  ∃ u u_y v_z : Name ℤ,
    u ∈ G.past ∧ u.pos = x ∧
    u_y ∈ G.internal ∧ u_y.pos = y ∧
    v_z ∈ G.verts ∧ v_z.pos = z ∧
    (⟨u, 0⟩, ⟨u_y, 0⟩) ∈ G.edges ∧
    (⟨u, 1⟩, ⟨v_z, 1⟩) ∈ G.edges ∧
    (⟨u_y, 2⟩, ⟨v_z, 2⟩) ∈ G.edges ∧
    ∀ e ∈ G.edges, e.1 ≠ ⟨u, 2⟩ ∧ e.2 ≠ ⟨u, 2⟩ ∧ e.1 ≠ ⟨u_y, 1⟩ ∧ e.2 ≠ ⟨u_y, 1⟩

theorem isTriadAt_def (x y z : ℤ) (G : CausalGraph ℤ (Fin 3) Bool) :
    IsTriadAt x y z G = ∃ u u_y v_z : Name ℤ,
      u ∈ G.past ∧ u.pos = x ∧
      u_y ∈ G.internal ∧ u_y.pos = y ∧
      v_z ∈ G.verts ∧ v_z.pos = z ∧
      (⟨u, 0⟩, ⟨u_y, 0⟩) ∈ G.edges ∧
      (⟨u, 1⟩, ⟨v_z, 1⟩) ∈ G.edges ∧
      (⟨u_y, 2⟩, ⟨v_z, 2⟩) ∈ G.edges ∧
      ∀ e ∈ G.edges, e.1 ≠ ⟨u, 2⟩ ∧ e.2 ≠ ⟨u, 2⟩ ∧ e.1 ≠ ⟨u_y, 1⟩ ∧ e.2 ≠ ⟨u_y, 1⟩ := by
  rfl

private lemma isTriadAt_iff_witness {x y z : ℤ} {G : CausalGraph ℤ (Fin 3) Bool} :
    IsTriadAt x y z G ↔ ∃ u u_y v_z : Name ℤ,
      u_y.pos = y ∧ v_z.pos = z ∧ IsTriadWitness x u u_y v_z G := by
  simp only [IsTriadAt, IsTriadWitness]; constructor
  · rintro ⟨u, uy, vz, h1, h2, h3, hy, h4, hz, h5, h6, h7, h8⟩
    exact ⟨u, uy, vz, hy, hz, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨u, uy, vz, hy, hz, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨u, uy, vz, h1, h2, h3, hy, h4, hz, h5, h6, h7, h8⟩

private lemma causalGraph_ext_of_internal_edges {X Pi Sigma : Type*}
    {G₁ G₂ : CausalGraph X Pi Sigma} (hI : G₁.internal = G₂.internal)
    (hE : G₁.edges = G₂.edges) (hS : ∀ w ∈ G₁.internal, G₁.state w = G₂.state w) : G₁ = G₂ :=
  CausalGraph.ext hI (Set.ext fun w ↦ by rw [G₁.mem_border_iff, G₂.mem_border_iff, hI, hE]) hE hS

private lemma triadWitness_verts_ne {x : ℤ} {u u_y v_z : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G) :
    u ≠ u_y ∧ u ≠ v_z ∧ u_y ≠ v_z := by
  obtain ⟨_, _, _, _, he0, he1, he2, _⟩ := hw
  have hadj0 : G.toDigraph.Adj u u_y := (G.toDigraph_adj u u_y).mpr (G.adj_iff.mpr ⟨0, 0, he0⟩)
  have hadj1 : G.toDigraph.Adj u v_z := (G.toDigraph_adj u v_z).mpr (G.adj_iff.mpr ⟨1, 1, he1⟩)
  have hadj2 : G.toDigraph.Adj u_y v_z :=
    (G.toDigraph_adj u_y v_z).mpr (G.adj_iff.mpr ⟨2, 2, he2⟩)
  refine ⟨fun h ↦ G.acyclic u (.single (h ▸ hadj0)),
    fun h ↦ G.acyclic u (.single (h ▸ hadj1)),
    fun h ↦ G.acyclic u_y (.single (h ▸ hadj2))⟩

/-- Acyclicity forces the three positions `(x, y, z)` of any triad in `G` to be pairwise
distinct. -/
theorem IsTriadAt.positions_ne {x y z : ℤ} {G : CausalGraph ℤ (Fin 3) Bool}
    (h : IsTriadAt x y z G) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp h
  obtain ⟨hne1, hne2, hne3⟩ := triadWitness_verts_ne hw
  have huV : u ∈ G.verts := G.mem_verts_iff.mpr (Or.inl (G.mem_past_iff.mp hw.1).1)
  have huyV : u_y ∈ G.verts := G.mem_verts_iff.mpr (Or.inl hw.2.2.1)
  exact ⟨fun hp ↦ hne1 (G.unique_pos huV huyV (hw.2.1.trans hp)),
    fun hp ↦ hne2 (G.unique_pos huV hw.2.2.2.1 (hw.2.1.trans hp)),
    fun hp ↦ hne3 (G.unique_pos huyV hw.2.2.2.1 hp)⟩

private lemma triadWitness_unique {x : ℤ} {u₁ uy₁ vz₁ u₂ uy₂ vz₂ : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (h₁ : IsTriadWitness x u₁ uy₁ vz₁ G)
    (h₂ : IsTriadWitness x u₂ uy₂ vz₂ G) : u₁ = u₂ ∧ uy₁ = uy₂ ∧ vz₁ = vz₂ := by
  have hu₁V : u₁ ∈ G.verts := G.mem_verts_iff.mpr (Or.inl (G.mem_past_iff.mp h₁.1).1)
  have hu₂V : u₂ ∈ G.verts := G.mem_verts_iff.mpr (Or.inl (G.mem_past_iff.mp h₂.1).1)
  have hu : u₁ = u₂ := G.unique_pos hu₁V hu₂V (h₁.2.1.trans h₂.2.1.symm)
  subst hu
  have huy : uy₁ = uy₂ := congrArg PortRef.vertex
    ((G.port_saturated h₁.2.2.2.2.1 h₂.2.2.2.2.1).2.mp rfl)
  have hvz : vz₁ = vz₂ := congrArg PortRef.vertex
    ((G.port_saturated h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1).2.mp rfl)
  exact ⟨rfl, huy, hvz⟩

/-- Uniqueness of the intermediate and target positions `(y, z)` of a triad rooted at `(x, G)`. -/
theorem IsTriadAt.unique {x y₁ z₁ y₂ z₂ : ℤ} {G : CausalGraph ℤ (Fin 3) Bool}
    (h₁ : IsTriadAt x y₁ z₁ G) (h₂ : IsTriadAt x y₂ z₂ G) : y₁ = y₂ ∧ z₁ = z₂ := by
  obtain ⟨u₁, uy₁, vz₁, rfl, rfl, hw₁⟩ := isTriadAt_iff_witness.mp h₁
  obtain ⟨u₂, uy₂, vz₂, rfl, rfl, hw₂⟩ := isTriadAt_iff_witness.mp h₂
  obtain ⟨_, rfl, rfl⟩ := triadWitness_unique hw₁ hw₂
  exact ⟨rfl, rfl⟩

/-- Exact classification of all edges of `G` touching `u` or `u_y` in a triad witness. -/
private lemma triadWitness_incident_edges {x : ℤ} {u u_y v_z : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G)
    {e : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)} (he : e ∈ G.edges)
    (hend : e.1.vertex ∈ ({u, u_y} : Set (Name ℤ)) ∨
      e.2.vertex ∈ ({u, u_y} : Set (Name ℤ))) :
    e = (⟨u, 0⟩, ⟨u_y, 0⟩) ∨ e = (⟨u, 1⟩, ⟨v_z, 1⟩) ∨ e = (⟨u_y, 2⟩, ⟨v_z, 2⟩) := by
  obtain ⟨huP, _, _, _, he0, he1, he2, hfree⟩ := hw
  rcases e with ⟨⟨a, p⟩, ⟨b, q⟩⟩
  rcases hend with (rfl | rfl) | (rfl | rfl)
  · match p with
    | ⟨0, _⟩ => exact Or.inl (Prod.ext rfl ((G.port_saturated he he0).2.mp rfl))
    | ⟨1, _⟩ => exact Or.inr (Or.inl (Prod.ext rfl ((G.port_saturated he he1).2.mp rfl)))
    | ⟨2, _⟩ => exact absurd rfl (hfree _ he).1
    | ⟨n + 3, hn⟩ => omega
  · match p with
    | ⟨0, _⟩ => exact absurd rfl (G.port_saturated he he0).1
    | ⟨1, _⟩ => exact absurd rfl (hfree _ he).2.2.1
    | ⟨2, _⟩ => exact Or.inr (Or.inr (Prod.ext rfl ((G.port_saturated he he2).2.mp rfl)))
    | ⟨n + 3, hn⟩ => omega
  · exact absurd (G.adj_iff.mpr ⟨p, q, he⟩) ((G.mem_past_iff.mp huP).2 a)
  · match q with
    | ⟨0, _⟩ => exact Or.inl (Prod.ext ((G.port_saturated he he0).2.mpr rfl) rfl)
    | ⟨1, _⟩ => exact absurd rfl (hfree _ he).2.2.2
    | ⟨2, _⟩ => exact absurd rfl (G.port_saturated he2 he).1
    | ⟨n + 3, hn⟩ => omega

private lemma triadWitness_inducePos_spec {x : ℤ} {u u_y v_z : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G) :
    (G.inducePos {x, u_y.pos}).internal = {u, u_y} ∧
    (G.inducePos {x, u_y.pos}).edges =
      {(⟨u, 0⟩, ⟨u_y, 0⟩), (⟨u, 1⟩, ⟨v_z, 1⟩), (⟨u_y, 2⟩, ⟨v_z, 2⟩)} ∧
    (G.inducePos {x, u_y.pos}).border = {v_z} ∧
    IsTriadWitness x u u_y v_z (G.inducePos {x, u_y.pos}) ∧
    IsForwardCone Set.univ x (G.inducePos {x, u_y.pos}) := by
  have hne := triadWitness_verts_ne hw
  have ⟨huP, hux, huyI, _, he0, he1, he2, hfree⟩ := hw
  have huI : u ∈ G.internal := (G.mem_past_iff.mp huP).1
  have hDI : (G.inducePos {x, u_y.pos}).internal = {u, u_y} := by
    ext w; rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwI, hpos⟩ ↦ ?_, ?_⟩
    · rcases hpos with hpx | hpy
      · exact Or.inl (G.unique_pos (G.mem_verts_iff.mpr (Or.inl hwI))
          (G.mem_verts_iff.mpr (Or.inl huI)) (hpx.trans hux.symm))
      · exact Or.inr (G.unique_pos (G.mem_verts_iff.mpr (Or.inl hwI))
          (G.mem_verts_iff.mpr (Or.inl huyI)) hpy)
    · rintro (rfl | rfl)
      · exact ⟨huI, Or.inl hux⟩
      · exact ⟨huyI, Or.inr rfl⟩
  have hDI_raw : G.internal ∩ Name.liftPos {x, u_y.pos} = {u, u_y} := by
    rwa [← G.inducePos_internal]
  have hDE : (G.inducePos {x, u_y.pos}).edges =
      {(⟨u, 0⟩, ⟨u_y, 0⟩), (⟨u, 1⟩, ⟨v_z, 1⟩), (⟨u_y, 2⟩, ⟨v_z, 2⟩)} := by
    ext e; rw [G.inducePos_edges, hDI_raw]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨heG, hend⟩ ↦ triadWitness_incident_edges hw heG hend, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact ⟨he0, Or.inl (Or.inl rfl)⟩
    · exact ⟨he1, Or.inl (Or.inl rfl)⟩
    · exact ⟨he2, Or.inl (Or.inr rfl)⟩
  have hDB : (G.inducePos {x, u_y.pos}).border = {v_z} := by
    ext w; rw [(G.inducePos {x, u_y.pos}).mem_border_iff, hDI, hDE]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨⟨hwu, hwuy⟩, e, rfl | rfl | rfl, h1 | h2⟩
      · exact absurd h1.symm hwu
      · exact absurd h2.symm hwuy
      · exact absurd h1.symm hwu
      · exact h2.symm
      · exact absurd h1.symm hwuy
      · exact h2.symm
    · intro hw_eq; rw [hw_eq]
      exact ⟨⟨hne.2.1.symm, hne.2.2.symm⟩, (⟨u, 1⟩, ⟨v_z, 1⟩), Or.inr (Or.inl rfl), Or.inr rfl⟩
  let D := G.inducePos {x, u_y.pos}
  have huDP : u ∈ D.past := by
    rw [D.mem_past_iff, hDI]
    refine ⟨Or.inl rfl, fun w hw_adj ↦ (G.mem_past_iff.mp huP).2 w ?_⟩
    obtain ⟨p, q, heD⟩ := D.adj_iff.mp hw_adj
    exact G.adj_iff.mpr ⟨p, q, CausalGraph.edges_subset_of_le (G.inducePos_le _) heD⟩
  have hwD : IsTriadWitness x u u_y v_z D :=
    ⟨huDP, hux, by rw [hDI]; exact Or.inr rfl,
      D.mem_verts_iff.mpr (Or.inr (by rw [hDB]; rfl)),
      by rw [hDE]; exact Or.inl rfl,
      by rw [hDE]; exact Or.inr (Or.inl rfl),
      by rw [hDE]; exact Or.inr (Or.inr rfl),
      fun e heD ↦ hfree e (CausalGraph.edges_subset_of_le (G.inducePos_le _) heD)⟩
  have hcone : IsForwardCone Set.univ x D := by
    rw [isForwardCone_def]
    refine ⟨trivial, hux ▸ Name.pos_mem_posSet huDP, fun w hwI ↦ ⟨u, huDP, hux, ?_⟩⟩
    rw [hDI] at hwI
    rcases hwI with rfl | rfl
    · exact .refl
    · refine ReflTransGen.single ⟨by rw [hDI]; exact Or.inl rfl,
        by rw [hDI]; exact Or.inr rfl, D.adj_iff.mpr ⟨0, 0, by rw [hDE]; exact Or.inl rfl⟩⟩
  exact ⟨hDI, hDE, hDB, hwD, hcone⟩

private lemma triadWitness_of_inducePos_le {x : ℤ} {u u_y v_z : Name ℤ}
    {G H : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G)
    (hle : G.inducePos {x, u_y.pos} ≤ H) :
    IsTriadWitness x u u_y v_z H ∧ G.inducePos {x, u_y.pos} = H.inducePos {x, u_y.pos} := by
  let D := G.inducePos {x, u_y.pos}
  obtain ⟨hDI, _, _, hwD, _⟩ := triadWitness_inducePos_spec hw
  have hD_ind : D = H.induce D.internal := CausalGraph.le_iff_eq_induce_internal.mp hle
  have hsubI : D.internal ⊆ H.internal := CausalGraph.internal_subset_of_le hle
  have huHI : u ∈ H.internal := hsubI (by rw [hDI]; exact Or.inl rfl)
  have huyHI : u_y ∈ H.internal := hsubI (by rw [hDI]; exact Or.inr rfl)
  have hEdgeD : ∀ {e : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)}, e ∈ H.edges →
      (e.1.vertex = u ∨ e.2.vertex = u ∨ e.1.vertex = u_y ∨ e.2.vertex = u_y) → e ∈ D.edges := by
    intro e heH hend
    rw [hD_ind, H.induce_edges, Set.inter_eq_right.mpr hsubI, hDI]
    refine ⟨heH, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hend with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (Or.inr h4)
  have huHP : u ∈ H.past := by
    rw [H.mem_past_iff]
    refine ⟨huHI, fun w hw_adj ↦ (D.mem_past_iff.mp hwD.1).2 w ?_⟩
    obtain ⟨p, q, heH⟩ := H.adj_iff.mp hw_adj
    exact D.adj_iff.mpr ⟨p, q, hEdgeD heH (Or.inr (Or.inl rfl))⟩
  have hwH : IsTriadWitness x u u_y v_z H :=
    ⟨huHP, hw.2.1, huyHI, CausalGraph.verts_subset_of_le hle hwD.2.2.2.1,
      CausalGraph.edges_subset_of_le hle hwD.2.2.2.2.1,
      CausalGraph.edges_subset_of_le hle hwD.2.2.2.2.2.1,
      CausalGraph.edges_subset_of_le hle hwD.2.2.2.2.2.2.1,
      fun e heH ↦ ⟨fun h ↦ (hwD.2.2.2.2.2.2.2 e
          (hEdgeD heH (Or.inl (congrArg PortRef.vertex h)))).1 h,
        fun h ↦ (hwD.2.2.2.2.2.2.2 e
          (hEdgeD heH (Or.inr (Or.inl (congrArg PortRef.vertex h))))).2.1 h,
        fun h ↦ (hwD.2.2.2.2.2.2.2 e
          (hEdgeD heH (Or.inr (Or.inr (Or.inl (congrArg PortRef.vertex h)))))).2.2.1 h,
        fun h ↦ (hwD.2.2.2.2.2.2.2 e
          (hEdgeD heH (Or.inr (Or.inr (Or.inr (congrArg PortRef.vertex h)))))).2.2.2 h⟩⟩
  obtain ⟨hHI_ind, _, _, _, _⟩ := triadWitness_inducePos_spec hwH
  have hEq : D = H.inducePos {x, u_y.pos} := by
    rw [hD_ind, H.inducePos_def]
    refine causalGraph_ext_of_internal_edges ?_ ?_ ?_
    · rw [H.induce_internal, H.induce_internal, Set.inter_eq_right.mpr hsubI,
        ← H.inducePos_internal, hHI_ind, hDI]
    · rw [H.induce_edges, H.induce_edges, Set.inter_eq_right.mpr hsubI,
        ← H.inducePos_internal, hHI_ind, hDI]
    · intro w hwI; rw [H.induce_internal] at hwI
      rw [H.induce_state_of_mem _ hwI, H.induce_state_of_mem]
      rw [← H.inducePos_internal, hHI_ind, ← hDI]; exact hwI.2
  exact ⟨hwH, hEq⟩

private lemma triadWitness_renaming {x : ℤ} {u u_y v_z : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G) (R : Renaming ℤ) :
    IsTriadWitness (R.posEquiv x) (R.toNameEquiv u) (R.toNameEquiv u_y)
      (R.toNameEquiv v_z) (R.actGraph G) := by
  obtain ⟨huP, hux, huyI, hvzV, he0, he1, he2, hfree⟩ := hw
  have mapEdge : ∀ {a b : Name ℤ} {p q : Fin 3}, (⟨a, p⟩, ⟨b, q⟩) ∈ G.edges →
      (⟨R.toNameEquiv a, p⟩, ⟨R.toNameEquiv b, q⟩) ∈ (R.actGraph G).edges := fun he ↦ by
    rw [R.actGraph_edges]
    exact ⟨_, he, by simp [Prod.map, PortRef.mapEquiv_apply]⟩
  refine ⟨by rw [R.past_actGraph]; exact ⟨u, huP, rfl⟩, by simp [hux],
    by rw [R.actGraph_internal]; exact ⟨u_y, huyI, rfl⟩,
    by rw [R.actGraph_verts]; exact ⟨v_z, hvzV, rfl⟩,
    mapEdge he0, mapEdge he1, mapEdge he2, ?_⟩
  intro e heR; rw [R.actGraph_edges] at heR
  rcases heR with ⟨⟨⟨a, p⟩, ⟨b, q⟩⟩, heG, rfl⟩
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hfree _ heG
  simp only [Prod.map, PortRef.mapEquiv_apply]
  refine ⟨fun h ↦ hf1 ?_, fun h ↦ hf2 ?_, fun h ↦ hf3 ?_, fun h ↦ hf4 ?_⟩
  · exact PortRef.ext (R.toNameEquiv.injective (PortRef.ext_iff.mp h).1) (PortRef.ext_iff.mp h).2
  · exact PortRef.ext (R.toNameEquiv.injective (PortRef.ext_iff.mp h).1) (PortRef.ext_iff.mp h).2
  · exact PortRef.ext (R.toNameEquiv.injective (PortRef.ext_iff.mp h).1) (PortRef.ext_iff.mp h).2
  · exact PortRef.ext (R.toNameEquiv.injective (PortRef.ext_iff.mp h).1) (PortRef.ext_iff.mp h).2

theorem IsTriadAt.renaming {x y z : ℤ} {G : CausalGraph ℤ (Fin 3) Bool}
    (h : IsTriadAt x y z G) (R : Renaming ℤ) :
    IsTriadAt (R.posEquiv x) (R.posEquiv y) (R.posEquiv z) (R.actGraph G) := by
  obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp h
  exact isTriadAt_iff_witness.mpr ⟨_, _, _, by simp, by simp, triadWitness_renaming hw R⟩

/-! ### 2. Forward Neighbourhood Scheme `errataNbhdScheme` -/

private noncomputable def errataNbhd (x : ℤ) (G : CausalGraph ℤ (Fin 3) Bool) : Set ℤ := by
  classical
  exact if h : ∃ y z : ℤ, IsTriadAt x y z G then {x, Classical.choose h} else ∅

private lemma errataNbhd_of_isTriadAt {x y z : ℤ} {G : CausalGraph ℤ (Fin 3) Bool}
    (h : IsTriadAt x y z G) : errataNbhd x G = {x, y} := by
  classical
  rw [errataNbhd]; split_ifs with hdom
  · obtain ⟨_, h'⟩ := Classical.choose_spec hdom
    rw [(h'.unique h).1]
  · exact absurd ⟨y, z, h⟩ hdom

/-- Forward neighbourhood scheme on `Set.univ : Set (CausalGraph ℤ (Fin 3) Bool)` selecting
`{x, y}` whenever `G` carries a triad at `(x, y, z)`. -/
noncomputable def errataNbhdScheme :
    NeighbourhoodScheme (Set.univ : Set (CausalGraph ℤ (Fin 3) Bool)) where
  dom x := {G | ∃ y z : ℤ, IsTriadAt x y z G}
  nbhd := errataNbhd
  dom_subset _ _ _ := trivial
  cone {x G} hdom := by
    obtain ⟨y, z, htri⟩ := hdom
    rw [errataNbhd_of_isTriadAt htri]
    obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp htri
    refine ⟨?_, (triadWitness_inducePos_spec hw).2.2.2.2⟩
    rintro w (rfl | rfl)
    · exact hw.2.1 ▸ Name.pos_mem_posSet (G.mem_past_iff.mp hw.1).1
    · exact Name.pos_mem_posSet hw.2.2.1
  stability {x G H} hdom _ hle := by
    obtain ⟨y, z, htri⟩ := hdom
    rw [errataNbhd_of_isTriadAt htri] at hle
    obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp htri
    exact ⟨u_y.pos, v_z.pos,
      isTriadAt_iff_witness.mpr ⟨u, u_y, v_z, rfl, rfl, (triadWitness_of_inducePos_le hw hle).1⟩⟩
  extensivity {x G H} hdom _ hle _ := by
    obtain ⟨y, z, htri⟩ := hdom
    rw [errataNbhd_of_isTriadAt htri] at hle ⊢
    obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp htri
    obtain ⟨hwH, hdEq⟩ := triadWitness_of_inducePos_le hw hle
    have htriH : IsTriadAt x u_y.pos v_z.pos H :=
      isTriadAt_iff_witness.mpr ⟨u, u_y, v_z, rfl, rfl, hwH⟩
    rw [errataNbhd_of_isTriadAt htriH]
    exact hdEq
  renaming_dom {x G} hdom R := by
    obtain ⟨y, z, htri⟩ := hdom
    exact ⟨R.posEquiv y, R.posEquiv z, htri.renaming R⟩
  renaming_nbhd {x G} hdom R := by
    obtain ⟨y, z, htri⟩ := hdom
    rw [errataNbhd_of_isTriadAt htri, errataNbhd_of_isTriadAt (htri.renaming R)]
    ext w; simp

@[simp, grind =] theorem mem_errataNbhdScheme_dom_iff {x : ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} :
    G ∈ errataNbhdScheme.dom x ↔ ∃ y z : ℤ, IsTriadAt x y z G := by rfl

theorem errataNbhdScheme_nbhd_of_isTriadAt {x y z : ℤ} {G : CausalGraph ℤ (Fin 3) Bool}
    (h : IsTriadAt x y z G) : errataNbhdScheme.nbhd x G = {x, y} :=
  errataNbhd_of_isTriadAt h

/-! ### 3. Vertex-Pruning Operator and Local Rule `errataLocalRule` -/

private noncomputable def prunePortGraph (w₀ : Name ℤ)
    (e₀ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3))
    (G : CausalGraph ℤ (Fin 3) Bool) : PortGraph (Name ℤ) (Fin 3) Bool where
  internal := G.internal \ {w₀}
  border := {w | w ∉ G.internal \ {w₀} ∧
    ∃ e ∈ {e ∈ G.edges \ {e₀} | e.1.vertex ∈ G.internal \ {w₀} ∨ e.2.vertex ∈ G.internal \ {w₀}},
      e.1.vertex = w ∨ e.2.vertex = w}
  edges := {e ∈ G.edges \ {e₀} | e.1.vertex ∈ G.internal \ {w₀} ∨ e.2.vertex ∈ G.internal \ {w₀}}
  state w := by classical exact if w ∈ G.internal \ {w₀} then G.state w else none

/-- Removes internal vertex `w₀` and directed port edge `e₀` from `G`, retaining all remaining
edges incident to `G.internal \ {w₀}` and recomputing border vertices from attachment. -/
private noncomputable def pruneVertex (w₀ : Name ℤ)
    (e₀ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3))
    (G : CausalGraph ℤ (Fin 3) Bool) : CausalGraph ℤ (Fin 3) Bool :=
  ⟨prunePortGraph w₀ e₀ G, by
    let P := prunePortGraph w₀ e₀ G
    have hEsub : P.edges ⊆ G.edges := fun _ he ↦ he.1.1
    have hVsub : P.verts ⊆ G.verts := by
      intro w hw; rw [PortGraph.mem_verts_iff] at hw
      rcases hw with hwI | ⟨_, e, he, rfl | rfl⟩
      · exact G.mem_verts_iff.mpr (Or.inl hwI.1)
      · exact (G.edges_mem_verts (hEsub he)).1
      · exact (G.edges_mem_verts (hEsub he)).2
    have hle : P.toDigraph ≤ G.toDigraph := fun a b hab ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at hab
      obtain ⟨p, q, he⟩ := hab
      exact (G.toDigraph_adj a b).mpr (G.adj_iff.mpr ⟨p, q, hEsub he⟩)
    exact
      { state_none := fun w hw ↦ by
          classical
          dsimp [P, prunePortGraph]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hw
        disjoint_internal_border := Set.disjoint_left.mpr fun _ hwI hwB ↦ hwB.1 hwI
        edges_mem_verts := fun e he ↦
          ⟨by by_cases h1 : e.1.vertex ∈ P.internal
              · exact PortGraph.mem_verts_iff.mpr (Or.inl h1)
              · exact PortGraph.mem_verts_iff.mpr (Or.inr ⟨h1, e, he, Or.inl rfl⟩),
           by by_cases h2 : e.2.vertex ∈ P.internal
              · exact PortGraph.mem_verts_iff.mpr (Or.inl h2)
              · exact PortGraph.mem_verts_iff.mpr (Or.inr ⟨h2, e, he, Or.inr rfl⟩)⟩
        edges_not_both_border := fun _ he ↦ he.2
        border_attached := fun _ hw ↦ hw.2
        port_saturated := fun _ he₁ _ he₂ ↦ G.port_saturated (hEsub he₁) (hEsub he₂)
        acyclic := G.acyclic.anti hle
        chainFinite := G.chainFinite.anti hle
        unique_pos := fun a ha b hb ↦ G.unique_pos (hVsub ha) (hVsub hb) }⟩

private lemma pruneVertex_internal (w₀ : Name ℤ)
    (e₀ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) (G : CausalGraph ℤ (Fin 3) Bool) :
    (pruneVertex w₀ e₀ G).internal = G.internal \ {w₀} :=
  (pruneVertex w₀ e₀ G).internal_def

private lemma pruneVertex_edges (w₀ : Name ℤ)
    (e₀ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) (G : CausalGraph ℤ (Fin 3) Bool) :
    (pruneVertex w₀ e₀ G).edges =
      {e ∈ G.edges \ {e₀} | e.1.vertex ∈ G.internal \ {w₀} ∨ e.2.vertex ∈ G.internal \ {w₀}} :=
  (pruneVertex w₀ e₀ G).edges_def

private lemma pruneVertex_state_of_mem (w₀ : Name ℤ)
    (e₀ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) (G : CausalGraph ℤ (Fin 3) Bool)
    {w : Name ℤ} (hw : w ∈ G.internal \ {w₀}) :
    (pruneVertex w₀ e₀ G).state w = G.state w := by
  classical
  rw [(pruneVertex w₀ e₀ G).state_def]
  dsimp [pruneVertex, prunePortGraph]
  exact ite_eq_left_iff.mpr fun hc ↦ absurd hw hc

private lemma actGraph_pruneVertex (R : Renaming ℤ) (w₀ : Name ℤ)
    (e₀ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) (G : CausalGraph ℤ (Fin 3) Bool) :
    R.actGraph (pruneVertex w₀ e₀ G) =
      pruneVertex (R.toNameEquiv w₀)
        (Prod.map (PortRef.mapEquiv R.toNameEquiv) (PortRef.mapEquiv R.toNameEquiv) e₀)
        (R.actGraph G) := by
  let φ : PortName ℤ (Fin 3) × PortName ℤ (Fin 3) → PortName ℤ (Fin 3) × PortName ℤ (Fin 3) :=
    Prod.map (PortRef.mapEquiv R.toNameEquiv) (PortRef.mapEquiv R.toNameEquiv)
  have hφ_inj : Injective φ :=
    (PortRef.mapEquiv R.toNameEquiv).injective.prodMap (PortRef.mapEquiv R.toNameEquiv).injective
  have hI : (R.actGraph (pruneVertex w₀ e₀ G)).internal =
      (pruneVertex (R.toNameEquiv w₀) (φ e₀) (R.actGraph G)).internal := by
    rw [R.actGraph_internal, pruneVertex_internal, pruneVertex_internal, R.actGraph_internal,
      Set.image_sdiff R.toNameEquiv.injective, Set.image_singleton]
  refine causalGraph_ext_of_internal_edges hI ?_ ?_
  · rw [R.actGraph_edges, pruneVertex_edges, pruneVertex_edges, R.actGraph_edges,
      R.actGraph_internal]
    ext e'
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, ⟨⟨heG, hne⟩, hend⟩, rfl⟩
      have h1v : (φ e).1.vertex = R.toNameEquiv e.1.vertex := by
        simp [φ, Prod.map, PortRef.mapEquiv_apply]
      have h2v : (φ e).2.vertex = R.toNameEquiv e.2.vertex := by
        simp [φ, Prod.map, PortRef.mapEquiv_apply]
      refine ⟨⟨⟨e, heG, rfl⟩, fun h ↦ hne (hφ_inj h)⟩, ?_⟩
      exact hend.imp
        (fun ⟨h1, hn1⟩ ↦ ⟨⟨e.1.vertex, h1, h1v.symm⟩,
          fun h ↦ hn1 (R.toNameEquiv.injective (h1v.symm.trans h))⟩)
        (fun ⟨h2, hn2⟩ ↦ ⟨⟨e.2.vertex, h2, h2v.symm⟩,
          fun h ↦ hn2 (R.toNameEquiv.injective (h2v.symm.trans h))⟩)
    · rintro ⟨⟨⟨e, heG, rfl⟩, hne⟩, hend⟩
      have h1v : (φ e).1.vertex = R.toNameEquiv e.1.vertex := by
        simp [φ, Prod.map, PortRef.mapEquiv_apply]
      have h2v : (φ e).2.vertex = R.toNameEquiv e.2.vertex := by
        simp [φ, Prod.map, PortRef.mapEquiv_apply]
      refine ⟨e, ⟨⟨heG, fun h ↦ hne (congrArg φ h)⟩, ?_⟩, rfl⟩
      rcases hend with ⟨⟨a, ha, ha_eq⟩, hna⟩ | ⟨⟨b, hb, hb_eq⟩, hnb⟩
      · have ha' : a = e.1.vertex := R.toNameEquiv.injective (ha_eq.trans h1v)
        exact Or.inl ⟨ha' ▸ ha, fun h ↦ hna (h1v.trans (congrArg R.toNameEquiv h))⟩
      · have hb' : b = e.2.vertex := R.toNameEquiv.injective (hb_eq.trans h2v)
        exact Or.inr ⟨hb' ▸ hb, fun h ↦ hnb (h2v.trans (congrArg R.toNameEquiv h))⟩
  · intro w' hw'
    rw [R.actGraph_internal, pruneVertex_internal] at hw'
    rcases hw' with ⟨w, hw, rfl⟩
    have hwR : R.toNameEquiv w ∈ (R.actGraph G).internal \ {R.toNameEquiv w₀} := by
      rw [R.actGraph_internal, ← Set.image_singleton, ← Set.image_sdiff R.toNameEquiv.injective]
      exact ⟨w, hw, rfl⟩
    rw [R.actGraph_state, pruneVertex_state_of_mem _ _ _ hwR, R.actGraph_state,
      Equiv.symm_apply_apply, pruneVertex_state_of_mem _ _ _ hw]

private noncomputable def errataDiskAct (x : ℤ)
    (D : CausalGraph ℤ (Fin 3) Bool) : CausalGraph ℤ (Fin 3) Bool := by
  classical
  exact if h : ∃ p : Name ℤ × Name ℤ, ∃ v_z : Name ℤ, IsTriadWitness x p.1 p.2 v_z D then
    let p := Classical.choose h
    pruneVertex p.2 (⟨p.1, 0⟩, ⟨p.2, 0⟩) D
  else D

private lemma errataDiskAct_eq_pruneVertex {x : ℤ} {u u_y v_z : Name ℤ}
    {D : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z D) :
    errataDiskAct x D = pruneVertex u_y (⟨u, 0⟩, ⟨u_y, 0⟩) D := by
  classical
  rw [errataDiskAct]; split_ifs with hex
  · obtain ⟨vz', hw'⟩ := Classical.choose_spec hex
    obtain ⟨hu, huy, _⟩ := triadWitness_unique hw' hw
    have hp : Classical.choose hex = (u, u_y) := Prod.ext hu huy
    dsimp only; rw [hp]
  · exact absurd ⟨(u, u_y), v_z, hw⟩ hex

private lemma errataDiskAct_spec_on_disk {x : ℤ} {u u_y v_z : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G) :
    let D := G.inducePos {x, u_y.pos}
    (errataDiskAct x D).internal = {u} ∧
    (errataDiskAct x D).edges = {(⟨u, 1⟩, ⟨v_z, 1⟩)} ∧
    (errataDiskAct x D).border = {v_z} ∧
    (errataDiskAct x D).border = D.border := by
  obtain ⟨hDI, hDE, hDB, hwD, _⟩ := triadWitness_inducePos_spec hw
  have hne := triadWitness_verts_ne hw
  let D := G.inducePos {x, u_y.pos}
  have hact := errataDiskAct_eq_pruneVertex hwD
  have hI : (errataDiskAct x D).internal = {u} := by
    rw [hact, pruneVertex_internal, hDI]
    ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hnw⟩ ↦ h.resolve_right hnw, fun h ↦ ⟨Or.inl h, h ▸ hne.1⟩⟩
  have hE : (errataDiskAct x D).edges = {(⟨u, 1⟩, ⟨v_z, 1⟩)} := by
    rw [hact, pruneVertex_edges, hDI]
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hDE, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl, hne0⟩, ⟨h1 | h1, hn1⟩ | ⟨h2 | h2, hn2⟩⟩
      · exact absurd rfl hne0
      · exact absurd rfl hne0
      · exact absurd rfl hne0
      · exact absurd rfl hne0
      · rfl
      · exact absurd h1 hn1
      · exact absurd h2 hne.2.1.symm
      · exact absurd h2 hn2
      · exact absurd rfl hn1
      · exact absurd rfl hn1
      · exact absurd h2 hne.2.1.symm
      · exact absurd h2 hn2
    · rintro rfl
      refine ⟨⟨Or.inr (Or.inl rfl), fun h ↦ ?_⟩, Or.inl ⟨Or.inl rfl, hne.1⟩⟩
      have hp := congrArg (PortRef.port ∘ Prod.fst) h
      dsimp at hp; exact absurd hp (by decide)
  have hB : (errataDiskAct x D).border = {v_z} := by
    ext w; rw [(errataDiskAct x D).mem_border_iff, hI, hE]
    simp only [Set.mem_singleton_iff]
    exact ⟨fun ⟨hwu, _, rfl, h⟩ ↦ (h.resolve_left (Ne.symm hwu)).symm,
      fun hw ↦ ⟨hw ▸ hne.2.1.symm, _, rfl, Or.inr hw.symm⟩⟩
  exact ⟨hI, hE, hB, hB.trans hDB.symm⟩

private lemma errataDiskAct_compatible {x : ℤ} {G : CausalGraph ℤ (Fin 3) Bool}
    (hdom : G ∈ errataNbhdScheme.dom x) :
    CausalGraph.Compatible (errataDiskAct x (errataNbhdScheme.disk x G))
      (G.inducePos (errataNbhdScheme.nbhd x G)ᶜ) := by
  obtain ⟨y, z, htri⟩ := hdom
  obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp htri
  have hnbhd : errataNbhdScheme.nbhd x G = {x, u_y.pos} := errataNbhdScheme_nbhd_of_isTriadAt htri
  have hdisk : errataNbhdScheme.disk x G = G.inducePos {x, u_y.pos} := by
    rw [errataNbhdScheme.disk_def, hnbhd]
  rw [hdisk, hnbhd, CausalGraph.compatible_def]
  have huI : u ∈ G.internal := (G.mem_past_iff.mp hw.1).1
  have hne := triadWitness_verts_ne hw
  obtain ⟨hAI, hAE, _, _⟩ := errataDiskAct_spec_on_disk hw
  let e0 : PortName ℤ (Fin 3) × PortName ℤ (Fin 3) := (⟨u, 0⟩, ⟨u_y, 0⟩)
  let K := pruneVertex u_y e0 G
  have hKI_u : K.internal ∩ {u} = {u} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr
      (by rw [pruneVertex_internal]; exact ⟨huI, hne.1⟩))
  have hA_le_K : errataDiskAct x (G.inducePos {x, u_y.pos}) ≤ K := by
    refine ⟨{u}, causalGraph_ext_of_internal_edges ?_ ?_ ?_⟩
    · rw [K.induce_internal, hKI_u, hAI]
    · rw [K.induce_edges, hKI_u, hAE, pruneVertex_edges]
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        refine ⟨⟨⟨hw.2.2.2.2.2.1, fun h ↦ ?_⟩, Or.inl ⟨huI, hne.1⟩⟩, Or.inl rfl⟩
        have hp := congrArg (PortRef.port ∘ Prod.fst) h
        dsimp [e0] at hp; exact absurd hp (by decide)
      · rintro ⟨⟨⟨heG, hne0⟩, _⟩, hend⟩
        have hinc := triadWitness_incident_edges hw heG
          (hend.imp (fun h ↦ Set.mem_insert_iff.mpr (Or.inl h))
            (fun h ↦ Set.mem_insert_iff.mpr (Or.inl h)))
        rcases hinc with rfl | rfl | rfl
        · exact absurd rfl hne0
        · rfl
        · rcases hend with h1 | h2
          · exact absurd h1 hne.1.symm
          · exact absurd h2 hne.2.1.symm
    · intro w hwA; rw [hAI, Set.mem_singleton_iff] at hwA; rw [hwA]
      have huK : u ∈ K.internal ∩ {u} := by rw [hKI_u]; rfl
      rw [K.induce_state_of_mem {u} huK, pruneVertex_state_of_mem _ _ _ ⟨huI, hne.1⟩]
      obtain ⟨_, _, _, hwD, _⟩ := triadWitness_inducePos_spec hw
      rw [errataDiskAct_eq_pruneVertex hwD, pruneVertex_state_of_mem _ _ _,
        G.inducePos_state_of_mem _ huI (Or.inl hw.2.1)]
      rw [G.inducePos_internal]
      exact ⟨⟨huI, Name.mem_liftPos_iff.mpr (Or.inl hw.2.1)⟩, hne.1⟩
  have hCI_eq : G.internal ∩ Name.liftPos {x, u_y.pos}ᶜ = G.internal \ {u, u_y} := by
    ext w; simp only [Set.mem_inter_iff, Name.mem_liftPos_iff, Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, not_or]
    refine ⟨fun ⟨hwI, hnx, hny⟩ ↦ ⟨hwI, fun h ↦ hnx (h ▸ hw.2.1), fun h ↦ hny (h ▸ rfl)⟩, ?_⟩
    rintro ⟨hwI, hnu, hnuy⟩
    refine ⟨hwI, fun hx ↦ hnu ?_, fun hy ↦ hnuy ?_⟩
    · exact G.unique_pos (G.mem_verts_iff.mpr (Or.inl hwI))
        (G.mem_verts_iff.mpr (Or.inl huI)) (hx.trans hw.2.1.symm)
    · exact G.unique_pos (G.mem_verts_iff.mpr (Or.inl hwI))
        (G.mem_verts_iff.mpr (Or.inl hw.2.2.1)) hy
  have hKI_C : K.internal ∩ (G.internal \ {u, u_y}) = G.internal \ {u, u_y} :=
    Set.inter_eq_right.mpr fun w ⟨hwI, hnu⟩ ↦ by
      rw [pruneVertex_internal]
      exact ⟨hwI, fun h ↦ hnu (Or.inr h)⟩
  have hC_le_K : G.inducePos {x, u_y.pos}ᶜ ≤ K := by
    refine ⟨G.internal \ {u, u_y}, causalGraph_ext_of_internal_edges ?_ ?_ ?_⟩
    · rw [G.inducePos_internal, hCI_eq, K.induce_internal, hKI_C]
    · rw [G.inducePos_edges, hCI_eq, K.induce_edges, hKI_C, pruneVertex_edges]
      ext e; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      refine ⟨fun ⟨heG, hend⟩ ↦ ⟨⟨⟨heG, ?_⟩, ?_⟩, hend⟩, fun ⟨⟨⟨heG, _⟩, _⟩, hend⟩ ↦ ⟨heG, hend⟩⟩
      · rintro rfl
        rcases hend with ⟨_, hnu, _⟩ | ⟨_, _, hnuy⟩
        · exact hnu rfl
        · exact hnuy rfl
      · exact hend.imp (fun h ↦ ⟨h.1, h.2.2⟩) (fun h ↦ ⟨h.1, h.2.2⟩)
    · intro w hwC
      rw [G.inducePos_internal] at hwC
      have hwDiff : w ∈ G.internal \ {u, u_y} := hCI_eq ▸ hwC
      have hwK : w ∈ K.internal ∩ (G.internal \ {u, u_y}) := hKI_C.symm ▸ hwDiff
      rw [G.inducePos_state_of_mem _ hwC.1 (Name.mem_liftPos_iff.mp hwC.2),
        K.induce_state_of_mem _ hwK,
        pruneVertex_state_of_mem _ _ _ ⟨hwDiff.1, fun h ↦ hwDiff.2 (Or.inr h)⟩]
  exact ⟨K, hA_le_K, hC_le_K⟩

private lemma errataDiskAct_border {x : ℤ} {D : CausalGraph ℤ (Fin 3) Bool}
    (hD : D ∈ errataNbhdScheme.diskSet x) : (errataDiskAct x D).border = D.border := by
  obtain ⟨G, hG, rfl⟩ := errataNbhdScheme.mem_diskSet_iff.mp hD
  obtain ⟨y, z, htri⟩ := hG
  obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp htri
  rw [errataNbhdScheme.disk_def, errataNbhdScheme_nbhd_of_isTriadAt htri]
  exact (errataDiskAct_spec_on_disk hw).2.2.2

private lemma errataDiskAct_renaming {x : ℤ} {D : CausalGraph ℤ (Fin 3) Bool}
    (hD : D ∈ errataNbhdScheme.diskSet x) (R : Renaming ℤ) :
    errataDiskAct (R.posEquiv x) (R.actGraph D) = R.actGraph (errataDiskAct x D) := by
  obtain ⟨G, hG, rfl⟩ := errataNbhdScheme.mem_diskSet_iff.mp hD
  obtain ⟨y, z, htri⟩ := hG
  obtain ⟨u, u_y, v_z, rfl, rfl, hw⟩ := isTriadAt_iff_witness.mp htri
  rw [errataNbhdScheme.disk_def, errataNbhdScheme_nbhd_of_isTriadAt htri]
  obtain ⟨_, _, _, hwD, _⟩ := triadWitness_inducePos_spec hw
  have hwRD := triadWitness_renaming hwD R
  rw [errataDiskAct_eq_pruneVertex hwD, errataDiskAct_eq_pruneVertex hwRD, actGraph_pruneVertex]
  congr 1; simp [Prod.map, PortRef.mapEquiv_apply]

/-- Border-preserving local rule on `errataNbhdScheme` contracting the intermediate triad vertex
`u_y` and edge `(⟨u, 0⟩, ⟨u_y, 0⟩)` on every triad disk while keeping `u`, `v_z`, and
`(⟨u, 1⟩, ⟨v_z, 1⟩)`. -/
noncomputable def errataLocalRule : LocalRule errataNbhdScheme :=
  LocalRule.ofDiskAction errataDiskAct
    (fun hdom ↦ errataDiskAct_compatible hdom)
    (fun _ ↦ Set.mem_univ _)
    (fun hD ↦ errataDiskAct_border hD)
    (fun hD R ↦ errataDiskAct_renaming hD R)

private lemma errataLocalRule_apply_disk {x : ℤ} {u u_y v_z : Name ℤ}
    {G : CausalGraph ℤ (Fin 3) Bool} (hw : IsTriadWitness x u u_y v_z G) :
    (errataLocalRule x (errataNbhdScheme.disk x G)).internal = {u} ∧
    (errataLocalRule x (errataNbhdScheme.disk x G)).edges = {(⟨u, 1⟩, ⟨v_z, 1⟩)} ∧
    (errataLocalRule x (errataNbhdScheme.disk x G)).border = {v_z} := by
  have htri : IsTriadAt x u_y.pos v_z.pos G :=
    isTriadAt_iff_witness.mpr ⟨u, u_y, v_z, rfl, rfl, hw⟩
  have hdom : G ∈ errataNbhdScheme.dom x := ⟨u_y.pos, v_z.pos, htri⟩
  have happ : errataLocalRule x (errataNbhdScheme.disk x G) =
      errataDiskAct x (errataNbhdScheme.disk x G) := by
    rw [errataLocalRule]
    exact LocalRule.ofDiskAction_apply_of_mem_diskSet errataDiskAct
      (fun hdom ↦ errataDiskAct_compatible hdom)
      (fun _ ↦ Set.mem_univ _)
      (fun hD ↦ errataDiskAct_border hD)
      (fun hD R ↦ errataDiskAct_renaming hD R)
      (errataNbhdScheme.disk_mem_diskSet hdom)
  rw [happ, errataNbhdScheme.disk_def, errataNbhdScheme_nbhd_of_isTriadAt htri]
  obtain ⟨hI, hE, hB, _⟩ := errataDiskAct_spec_on_disk hw
  exact ⟨hI, hE, hB⟩

/-! ### 4. Concrete Ambient Graph `errataAmbientGraph` and Counterexample Theorems -/

private def errataAmbientPortGraph : PortGraph (Name ℤ) (Fin 3) Bool where
  internal := {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩}
  border := ∅
  edges := {(⟨⟨0, 0⟩, 0⟩, ⟨⟨0, 1⟩, 0⟩), (⟨⟨0, 0⟩, 1⟩, ⟨⟨0, 2⟩, 1⟩),
    (⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩)}
  state u := if u = ⟨0, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, 2⟩ then some true else none

private lemma errataAmbientPortGraph_adj_bounds {a b : Name ℤ}
    (h : errataAmbientPortGraph.toDigraph.Adj a b) :
    0 ≤ a.pos ∧ a.pos < b.pos ∧ b.pos ≤ 2 := by
  rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at h
  obtain ⟨p, q, he⟩ := h
  rcases he with he | he | he <;>
    (have h1 := congrArg (Name.pos ∘ PortRef.vertex ∘ Prod.fst) he
     have h2 := congrArg (Name.pos ∘ PortRef.vertex ∘ Prod.snd) he
     dsimp at h1 h2; omega)

/-- Concrete three-vertex causal port graph on `(ℤ, Fin 3, Bool)` with internal vertices
`{⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩}`, empty border, and triad port edges `(0 → 0)`, `(1 → 1)`, and
`(2 → 2)`. -/
def errataAmbientGraph : CausalGraph ℤ (Fin 3) Bool := by
  have hacyc : errataAmbientPortGraph.toDigraph.IsAcyclic := fun v hv ↦ by
    have hlt : ∀ {a b : Name ℤ}, TransGen errataAmbientPortGraph.toDigraph.Adj a b →
        a.pos < b.pos := fun htr ↦ by
      induction htr with
      | single h => exact (errataAmbientPortGraph_adj_bounds h).2.1
      | tail _ h ih => have hb := errataAmbientPortGraph_adj_bounds h; omega
    exact lt_irrefl v.pos (hlt hv)
  refine ⟨errataAmbientPortGraph,
    { state_none := fun u hu ↦ by
        simp only [errataAmbientPortGraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hu
      disjoint_internal_border := by simp [errataAmbientPortGraph]
      edges_mem_verts := by
        rintro e (rfl | rfl | rfl) <;> simp [errataAmbientPortGraph, PortGraph.verts_def]
      edges_not_both_border := by
        rintro e (rfl | rfl | rfl) <;> simp [errataAmbientPortGraph]
      border_attached := fun _ hu ↦ hu.elim
      port_saturated := by
        rintro e₁ (rfl | rfl | rfl) e₂ (rfl | rfl | rfl) <;>
          simp [PortRef.ext_iff, Name.ext_iff]
      acyclic := hacyc
      chainFinite := (isChainFinite_iff_no_infinite_walk hacyc).mpr
        ⟨fun ⟨f, hf⟩ ↦ by
           have h0 := errataAmbientPortGraph_adj_bounds
             (show errataAmbientPortGraph.toDigraph.Adj (f 0) (f 1) from hf 0)
           have h1 := errataAmbientPortGraph_adj_bounds
             (show errataAmbientPortGraph.toDigraph.Adj (f 1) (f 2) from hf 1)
           have h2 := errataAmbientPortGraph_adj_bounds
             (show errataAmbientPortGraph.toDigraph.Adj (f 2) (f 3) from hf 2)
           omega,
         fun ⟨f, hf⟩ ↦ by
           have h0 := errataAmbientPortGraph_adj_bounds
             (show errataAmbientPortGraph.toDigraph.Adj (f 1) (f 0) from hf 0)
           have h1 := errataAmbientPortGraph_adj_bounds
             (show errataAmbientPortGraph.toDigraph.Adj (f 2) (f 1) from hf 1)
           have h2 := errataAmbientPortGraph_adj_bounds
             (show errataAmbientPortGraph.toDigraph.Adj (f 3) (f 2) from hf 2)
           omega⟩
      unique_pos := fun u hu v hv hpos ↦ by
        simp only [errataAmbientPortGraph, PortGraph.verts_def, Set.union_empty,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          exact Name.ext rfl hpos }⟩

@[simp] theorem errataAmbientGraph_internal :
    errataAmbientGraph.internal = {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩} := errataAmbientGraph.internal_def

@[simp] theorem errataAmbientGraph_border : errataAmbientGraph.border = ∅ :=
  errataAmbientGraph.border_def

@[simp] theorem errataAmbientGraph_edges :
    errataAmbientGraph.edges =
      {(⟨⟨0, 0⟩, 0⟩, ⟨⟨0, 1⟩, 0⟩), (⟨⟨0, 0⟩, 1⟩, ⟨⟨0, 2⟩, 1⟩),
        (⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩)} := errataAmbientGraph.edges_def

@[simp] theorem errataAmbientGraph_verts :
    errataAmbientGraph.verts = {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩} := by
  rw [errataAmbientGraph.verts_def, errataAmbientGraph_internal, errataAmbientGraph_border,
    Set.union_empty]

private lemma isTriadWitness_errataAmbientGraph :
    IsTriadWitness 0 ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 2⟩ errataAmbientGraph := by
  refine ⟨?_, rfl, by simp, by simp, by simp, by simp, by simp, ?_⟩
  · rw [errataAmbientGraph.mem_past_iff]
    refine ⟨by simp, fun v hv ↦ ?_⟩
    obtain ⟨p, q, he⟩ := errataAmbientGraph.adj_iff.mp hv
    rw [errataAmbientGraph_edges] at he
    rcases he with he | he | he <;>
      (have hp := congrArg (Name.pos ∘ PortRef.vertex ∘ Prod.snd) he
       dsimp at hp; omega)
  · intro e he; rw [errataAmbientGraph_edges] at he
    rcases he with rfl | rfl | rfl <;> simp [PortRef.ext_iff, Name.ext_iff]

/-- `errataLocalRule` does not satisfy `LocalRule.PreservesInternalPositions`, since rewriting the
disk of `errataAmbientGraph` at `0` deletes internal position `1`. -/
theorem not_preservesInternalPositions_errataLocalRule :
    ¬ errataLocalRule.PreservesInternalPositions := by
  rw [LocalRule.preservesInternalPositions_def]
  intro hP
  have htri : IsTriadAt 0 1 2 errataAmbientGraph :=
    isTriadAt_iff_witness.mpr ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, rfl, rfl,
      isTriadWitness_errataAmbientGraph⟩
  have hdom : errataAmbientGraph ∈ errataNbhdScheme.dom 0 := ⟨1, 2, htri⟩
  have h1 : (1 : ℤ) ∈ Name.posSet (errataNbhdScheme.disk 0 errataAmbientGraph).internal := by
    rw [errataNbhdScheme.posSet_internal_disk hdom, errataNbhdScheme_nbhd_of_isTriadAt htri]
    exact Or.inr rfl
  have h1' := hP 0 errataAmbientGraph hdom h1
  rw [(errataLocalRule_apply_disk isTriadWitness_errataAmbientGraph).1,
    Name.posSet_singleton] at h1'
  exact absurd (Set.mem_singleton_iff.mp h1') (by decide)

/-- Genuine-carrier counterexample on `(ℤ, Fin 3, Bool)` over the closed family `Set.univ`
showing that `errataAmbientGraph` and its disk `G = errataNbhdScheme.disk 0 errataAmbientGraph`
satisfy `errataAmbientGraph ∈ errataNbhdScheme.dom 0`, `ValidSeq ... [0]`, and
`G.verts ⊆ errataAmbientGraph.internal`, with boundary vertex `⟨0, 1⟩ ∈ G.internal` at
`(⟨0, 1⟩ : Name ℤ).pos ∈ errataAmbientGraph.boundary (errataNbhdScheme.nbhd 0 errataAmbientGraph)`,
yet `⟨0, 1⟩ ∉ (errataLocalRule 0 G).internal` (nor in `(actSeq errataLocalRule [0] G).internal`)
and `G.danglingEdges ≠ (errataLocalRule 0 G).danglingEdges`. -/
theorem lemma_3_3_unmodified_counterexample :
    errataAmbientGraph ∈ errataNbhdScheme.dom 0 ∧
    ValidSeq errataNbhdScheme errataLocalRule errataAmbientGraph [0] ∧
    (errataNbhdScheme.disk 0 errataAmbientGraph).verts ⊆ errataAmbientGraph.internal ∧
    (⟨0, 1⟩ : Name ℤ) ∈ (errataNbhdScheme.disk 0 errataAmbientGraph).internal ∧
    (⟨0, 1⟩ : Name ℤ).pos ∈
      errataAmbientGraph.boundary (errataNbhdScheme.nbhd 0 errataAmbientGraph) ∧
    (⟨0, 1⟩ : Name ℤ) ∉
      (errataLocalRule 0 (errataNbhdScheme.disk 0 errataAmbientGraph)).internal ∧
    (⟨0, 1⟩ : Name ℤ) ∉
      (actSeq errataLocalRule [0] (errataNbhdScheme.disk 0 errataAmbientGraph)).internal ∧
    ((⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩) : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) ∈
      (errataNbhdScheme.disk 0 errataAmbientGraph).danglingEdges \
        (errataLocalRule 0 (errataNbhdScheme.disk 0 errataAmbientGraph)).danglingEdges ∧
    (errataNbhdScheme.disk 0 errataAmbientGraph).danglingEdges ≠
      (errataLocalRule 0 (errataNbhdScheme.disk 0 errataAmbientGraph)).danglingEdges ∧
    (errataNbhdScheme.disk 0 errataAmbientGraph).danglingEdges ≠
      (actSeq errataLocalRule [0] (errataNbhdScheme.disk 0 errataAmbientGraph)).danglingEdges := by
  have hw := isTriadWitness_errataAmbientGraph
  have htri : IsTriadAt 0 1 2 errataAmbientGraph :=
    isTriadAt_iff_witness.mpr ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, rfl, rfl, hw⟩
  have hdom : errataAmbientGraph ∈ errataNbhdScheme.dom 0 := ⟨1, 2, htri⟩
  have hnbhd : errataNbhdScheme.nbhd 0 errataAmbientGraph = {0, 1} :=
    errataNbhdScheme_nbhd_of_isTriadAt htri
  obtain ⟨hGI, hGE, hGB, _, _⟩ := triadWitness_inducePos_spec hw
  obtain ⟨hAI, hAE, _⟩ := errataLocalRule_apply_disk hw
  let G := errataNbhdScheme.disk 0 errataAmbientGraph
  have hG_eq : G = errataAmbientGraph.inducePos {0, 1} := by
    change errataNbhdScheme.disk 0 errataAmbientGraph = _
    rw [errataNbhdScheme.disk_def, hnbhd]
  have hsub : G.verts ⊆ errataAmbientGraph.internal := by
    intro w hwV
    have hwH := CausalGraph.verts_subset_of_le (errataNbhdScheme.disk_le 0 errataAmbientGraph) hwV
    rwa [errataAmbientGraph_verts, ← errataAmbientGraph_internal] at hwH
  have hu1_G : (⟨0, 1⟩ : Name ℤ) ∈ G.internal := by
    rw [hG_eq, hGI]; exact Or.inr rfl
  have h1_bnd : (⟨0, 1⟩ : Name ℤ).pos ∈
      errataAmbientGraph.boundary (errataNbhdScheme.nbhd 0 errataAmbientGraph) := by
    rw [hnbhd, CausalGraph.mem_boundary_iff]
    refine ⟨Or.inr rfl, fun hInt ↦ ?_⟩
    have hsub1 := (CausalGraph.mem_interior_iff.mp hInt).2
    have he12_ind : ((⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩) : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) ∈
        (errataAmbientGraph.inducePos {1}).edges := by
      rw [errataAmbientGraph.inducePos_edges]
      exact ⟨by simp, Or.inl ⟨by simp, Name.mem_liftPos_iff.mpr rfl⟩⟩
    have h2_mem : (2 : ℤ) ∈ ({0, 1} : Set ℤ) :=
      hsub1 (Name.pos_mem_posSet
        (((errataAmbientGraph.inducePos {1}).edges_mem_verts he12_ind).2))
    simp at h2_mem
  have hu1_notA : (⟨0, 1⟩ : Name ℤ) ∉ (errataLocalRule 0 G).internal := by
    rw [hAI, Set.mem_singleton_iff]; simp [Name.ext_iff]
  let e12 : PortName ℤ (Fin 3) × PortName ℤ (Fin 3) := (⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩)
  have he12_Gdang : e12 ∈ G.danglingEdges := by
    rw [G.mem_danglingEdges_iff, hG_eq, hGE, hGB]
    exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
  have he12_notAdang : e12 ∉ (errataLocalRule 0 G).danglingEdges := fun hd ↦ by
    have heA := ((errataLocalRule 0 G).mem_danglingEdges_iff.mp hd).1
    rw [hAE, Set.mem_singleton_iff] at heA
    exact absurd heA (by simp [e12, Prod.ext_iff, PortRef.ext_iff, Name.ext_iff])
  have hdang_ne : G.danglingEdges ≠ (errataLocalRule 0 G).danglingEdges :=
    fun heq ↦ he12_notAdang (heq ▸ he12_Gdang)
  exact ⟨hdom, validSeq_singleton_iff.mpr hdom, hsub, hu1_G, h1_bnd, hu1_notA,
    by rwa [actSeq_singleton], ⟨he12_Gdang, he12_notAdang⟩, hdang_ne,
    by rwa [actSeq_singleton]⟩

/-- In the rewritten ambient graph `errataLocalRule 0 errataAmbientGraph`, the dangling edge
`(⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩)` remains an edge of `errataLocalRule 0 errataAmbientGraph` via the
context `errataAmbientGraph.inducePos (errataNbhdScheme.nbhd 0 errataAmbientGraph)ᶜ`, while
`⟨0, 1⟩` becomes a border vertex of `errataLocalRule 0 errataAmbientGraph`. -/
theorem errataAmbientGraph_apply_zero_interface :
    ((⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩) : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) ∈
      (errataLocalRule 0 errataAmbientGraph).edges ∧
    (⟨0, 1⟩ : Name ℤ) ∈ (errataLocalRule 0 errataAmbientGraph).border := by
  have hw := isTriadWitness_errataAmbientGraph
  have htri : IsTriadAt 0 1 2 errataAmbientGraph :=
    isTriadAt_iff_witness.mpr ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, rfl, rfl, hw⟩
  have hdom : errataAmbientGraph ∈ errataNbhdScheme.dom 0 := ⟨1, 2, htri⟩
  have hnbhd : errataNbhdScheme.nbhd 0 errataAmbientGraph = {0, 1} :=
    errataNbhdScheme_nbhd_of_isTriadAt htri
  obtain ⟨hAI, _, _⟩ := errataLocalRule_apply_disk hw
  have hcomp := errataLocalRule.compatible_on_dom hdom
  have he12_C : ((⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩) : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) ∈
      (errataAmbientGraph.inducePos (errataNbhdScheme.nbhd 0 errataAmbientGraph)ᶜ).edges := by
    rw [hnbhd, errataAmbientGraph.inducePos_edges]
    refine ⟨by simp, Or.inr ⟨by simp, ?_⟩⟩
    rw [Name.mem_liftPos_iff, Set.mem_compl_iff]; simp
  have he12_AH : ((⟨⟨0, 1⟩, 2⟩, ⟨⟨0, 2⟩, 2⟩) : PortName ℤ (Fin 3) × PortName ℤ (Fin 3)) ∈
      (errataLocalRule 0 errataAmbientGraph).edges := by
    rw [errataLocalRule.apply_of_mem_dom hdom, CausalGraph.join_edges hcomp]
    exact Or.inr he12_C
  refine ⟨he12_AH, ?_⟩
  rw [CausalGraph.mem_border_iff]
  refine ⟨?_, _, he12_AH, Or.inl rfl⟩
  rw [errataLocalRule.apply_of_mem_dom hdom, CausalGraph.join_internal hcomp, hAI, hnbhd,
    errataAmbientGraph.inducePos_internal]
  rintro (h1 | ⟨_, h2⟩)
  · have hp := congrArg Name.pos (Set.mem_singleton_iff.mp h1)
    dsimp at hp; omega
  · rw [Name.mem_liftPos_iff, Set.mem_compl_iff] at h2
    exact h2 (Or.inr rfl)

end Papers.arxiv_2609_25188
