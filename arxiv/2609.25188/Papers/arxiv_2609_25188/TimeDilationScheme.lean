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

public import Papers.arxiv_2609_25188.TimeDilationDefs

/-!
# Time-Dilation Neighbourhood Scheme and Local Vertex Rewrite

This module formalizes the forward neighbourhood scheme `tdNbhdScheme` and the local past-vertex
rewrite/dilation operation `flipOrDilateTDVertex` for Section 4.3 of Pablo
Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph rewriting* (`arXiv:2609.25188v1`), under
standard Lean axioms.

## Main declarations and source correspondence

* `main.tex` (Section 4.3, lines 1914–1974):
  - Forward neighbourhood scheme: `tdNbhdPos`, `tdDom`, `tdNbhdPos_eq_triple`, `td_disk_data`,
    `td_witness_unique`, `tdNbhdScheme`, `mem_tdNbhdScheme_dom_iff`, `tdNbhdScheme_nbhd_apply`.
  - Local vertex flip/dilation operation: `edge_eq_of_touch_tdSource`, `tdFlip_basics`,
    `flipOrDilateTDVertex`, `flipOrDilateTDVertex_internal`, `flipOrDilateTDVertex_border`,
    `flipOrDilateTDVertex_edges`, `flipOrDilateTDVertex_state`, `flipOrDilateTDVertex_verts`,
    `flipOrDilateTDVertex_posSet_verts`, `flipOrDilateTDVertex_eq_of_eq`,
    `actGraph_flipOrDilateTDVertex`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

private lemma state_mk_apply {X Pi Sigma : Type*} (P : PortGraph (Name X) Pi Sigma)
    (hP : IsCausalGraph P) (u : Name X) : CausalGraph.state ⟨P, hP⟩ u = P.state u :=
  congrFun (CausalGraph.state_def ⟨P, hP⟩) u

private lemma causalGraph_ext_of_internal_edges {X Pi Sigma : Type*}
    {G H : CausalGraph X Pi Sigma} (hI : G.internal = H.internal) (hE : G.edges = H.edges)
    (hS : ∀ z ∈ G.internal, G.state z = H.state z) : G = H :=
  CausalGraph.ext hI (Set.ext fun z ↦ by rw [G.mem_border_iff, H.mem_border_iff, hI, hE]) hE hS

private lemma mem_actGraph_edges_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨u, p⟩, ⟨v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨R.toNameEquiv.symm u, p⟩, ⟨R.toNameEquiv.symm v, q⟩) ∈ G.edges := by
  rw [R.actGraph_edges]
  refine ⟨fun ⟨⟨⟨a, pa⟩, ⟨b, pb⟩⟩, he, hEq⟩ ↦ ?_, fun h ↦ ⟨_, h, by simp⟩⟩
  simp only [Prod.map_apply, PortRef.mapEquiv_apply, Prod.mk.injEq, PortRef.mk.injEq] at hEq
  rcases hEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simpa using he

private lemma actGraph_edge_map_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨R.toNameEquiv u, p⟩, ⟨R.toNameEquiv v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by
  rw [mem_actGraph_edges_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-! ### 1. Forward Neighbourhood Scheme `tdNbhdScheme` -/

/-- Spatial neighbourhood selector around position `x` for time-dilation causal graphs. -/
def tdNbhdPos (x : ℤ) (G : CausalGraph ℤ TDPort TDState) : Set ℤ :=
  {y | ∃ u ∈ G.internal, u.pos = x ∧
    (y = x ∨ ∃ (v : Name ℤ) (p q : TDPort), (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges ∧ v.pos = y)}

theorem tdNbhdPos_def (x : ℤ) (G : CausalGraph ℤ TDPort TDState) :
    tdNbhdPos x G = {y | ∃ u ∈ G.internal, u.pos = x ∧
      (y = x ∨ ∃ (v : Name ℤ) (p q : TDPort), (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges ∧ v.pos = y)} := by rfl

/-- Domain `tdDom x ⊆ tdClosedFamily` of graphs whose past contains an active vertex at `x` with
both left-port and right-port neighbors internal. -/
def tdDom (x : ℤ) : Set (CausalGraph ℤ TDPort TDState) :=
  {G | G ∈ tdClosedFamily ∧ ∃ u ∈ G.past, u.pos = x ∧
    ∃ (v w : Name ℤ) (pl pw : TDPort), pl.isLeft = true ∧ pw.isLeft = true ∧
      v ∈ G.internal ∧ w ∈ G.internal ∧
      (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges}

theorem tdDom_def (x : ℤ) : tdDom x = {G | G ∈ tdClosedFamily ∧ ∃ u ∈ G.past, u.pos = x ∧
    ∃ (v w : Name ℤ) (pl pw : TDPort), pl.isLeft = true ∧ pw.isLeft = true ∧
      v ∈ G.internal ∧ w ∈ G.internal ∧
      (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges} := by rfl

/-- Membership characterization for `tdDom x`. -/
theorem mem_tdDom_iff {x : ℤ} {G : CausalGraph ℤ TDPort TDState} :
    G ∈ tdDom x ↔ G ∈ tdClosedFamily ∧ ∃ u ∈ G.past, u.pos = x ∧
      ∃ (v w : Name ℤ) (pl pw : TDPort), pl.isLeft = true ∧ pw.isLeft = true ∧
        v ∈ G.internal ∧ w ∈ G.internal ∧
        (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges := by rfl

/-- In any `G ∈ tdClosedFamily`, the spatial neighbourhood `tdNbhdPos x G` around an internal
vertex `u` at position `x` with outgoing edges to `v` and `w` is `{x, v.pos, w.pos}`. -/
theorem tdNbhdPos_eq_triple {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {x : ℤ} {u v w : Name ℤ} {pl pw : TDPort} (hpl : pl.isLeft = true)
    (hu : u ∈ G.internal) (hux : u.pos = x)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges) :
    tdNbhdPos x G = {x, v.pos, w.pos} := by
  ext y; refine ⟨fun ⟨u', hu', hu'x, h⟩ ↦ ?_, ?_⟩
  · rcases h with rfl | ⟨z, p, q, he, rfl⟩; · exact Or.inl rfl
    obtain rfl := G.unique_pos (G.mem_verts_iff.mpr (Or.inl hu'))
      (G.mem_verts_iff.mpr (Or.inl hu)) (hu'x.trans hux.symm)
    cases hp : p.isLeft
    · rw [TDPort.not_isLeft_iff.mp hp] at he
      exact Or.inr (Or.inr (congrArg (Name.pos ∘ PortRef.vertex)
        ((G.port_saturated he her).2.mp rfl)))
    · cases tdClosedFamily_left_port_eq hG hp hpl he hel (Or.inl rfl) (Or.inl rfl)
      exact Or.inr (Or.inl (congrArg (Name.pos ∘ PortRef.vertex)
        ((G.port_saturated he hel).2.mp rfl)))
  · rintro (rfl | rfl | rfl)
    exacts [⟨u, hu, hux, Or.inl rfl⟩, ⟨u, hu, hux, Or.inr ⟨v, pl, .r, hel, rfl⟩⟩,
      ⟨u, hu, hux, Or.inr ⟨w, .r, pw, her, rfl⟩⟩]

private lemma td_past_of_disk_le {H : CausalGraph ℤ TDPort TDState} (hH : H ∈ tdClosedFamily)
    {u v w : Name ℤ} {pl pw : TDPort} (hpl : pl.isLeft = true)
    (huH : u ∈ H.internal) (helH : (⟨u, pl⟩, ⟨v, .r⟩) ∈ H.edges)
    (herH : (⟨u, .r⟩, ⟨w, pw⟩) ∈ H.edges) : u ∈ H.past :=
  H.mem_past_iff.mpr ⟨huH, fun _ ha ↦ by
    obtain ⟨_, q, he⟩ := H.adj_iff.mp ha; cases hq : q.isLeft
    · rw [TDPort.not_isLeft_iff.mp hq] at he; exact absurd rfl (H.port_saturated herH he).1
    · exact absurd (congrArg (PortRef.mk u)
        (tdClosedFamily_left_port_eq hH hq hpl he helH (Or.inr rfl) (Or.inl rfl)).symm)
        (H.port_saturated helH he).1⟩

/-- Structural summary of the induced disk `D = G.inducePos (tdNbhdPos x G)` around a witness
`(u, v, w)` in `G ∈ tdClosedFamily`: `D ∈ tdClosedFamily`, `D.internal = {u, v, w}`, `u ∈ D.past`,
and both outgoing edges remain in `D.edges`. -/
theorem td_disk_data {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {x : ℤ} {u v w : Name ℤ} {pl pw : TDPort} (hpl : pl.isLeft = true)
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges) :
    let D := G.inducePos (tdNbhdPos x G)
    D ∈ tdClosedFamily ∧ tdNbhdPos x G = {x, v.pos, w.pos} ∧ D.internal = {u, v, w} ∧
      u ∈ D.past ∧ v ∈ D.internal ∧ w ∈ D.internal ∧
      (⟨u, pl⟩, ⟨v, .r⟩) ∈ D.edges ∧ (⟨u, .r⟩, ⟨w, pw⟩) ∈ D.edges := by
  have huI := (G.mem_past_iff.mp huP).1
  have hDmem := isClosedFamily_tdClosedFamily.le_mem hG (G.inducePos_le (tdNbhdPos x G))
  have hnbhd := tdNbhdPos_eq_triple hG hpl huI hux hel her
  have uniq {a b : Name ℤ} (ha : a ∈ G.internal) (hb : b ∈ G.internal)
      (hp : a.pos = b.pos) :=
    G.unique_pos (G.mem_verts_iff.mpr (Or.inl ha)) (G.mem_verts_iff.mpr (Or.inl hb)) hp
  have hDI : (G.inducePos (tdNbhdPos x G)).internal = {u, v, w} := by
    ext z; rw [CausalGraph.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff, hnbhd]
    exact ⟨fun ⟨hzI, hz⟩ ↦ hz.elim (fun h ↦ Or.inl (uniq hzI huI (h.trans hux.symm)))
        (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (uniq hzI hv h)))
          fun h ↦ Or.inr (Or.inr (uniq hzI hw h))),
      by rintro (rfl | rfl | rfl) <;> simp [huI, hux, hv, hw]⟩
  have huL : u ∈ G.internal ∩ Name.liftPos (tdNbhdPos x G) := by
    rw [← G.inducePos_internal, hDI]; exact Or.inl rfl
  have helD : (⟨u, pl⟩, ⟨v, .r⟩) ∈ (G.inducePos (tdNbhdPos x G)).edges := by
    rw [G.inducePos_edges]; exact ⟨hel, Or.inl huL⟩
  have herD : (⟨u, .r⟩, ⟨w, pw⟩) ∈ (G.inducePos (tdNbhdPos x G)).edges := by
    rw [G.inducePos_edges]; exact ⟨her, Or.inl huL⟩
  exact ⟨hDmem, hnbhd, hDI, td_past_of_disk_le hDmem hpl (hDI ▸ Or.inl rfl) helD herD,
    hDI ▸ Or.inr (Or.inl rfl), hDI ▸ Or.inr (Or.inr rfl), helD, herD⟩

/-- Uniqueness of the active witness `(u, v, w, pl, pw)` at spatial position `x` in any
`G ∈ tdClosedFamily`. -/
theorem td_witness_unique {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {x : ℤ} {u₁ v₁ w₁ u₂ v₂ w₂ : Name ℤ} {pl₁ pw₁ pl₂ pw₂ : TDPort}
    (hpl₁ : pl₁.isLeft = true) (hpl₂ : pl₂.isLeft = true)
    (hu₁ : u₁ ∈ G.internal) (hx₁ : u₁.pos = x)
    (hl₁ : (⟨u₁, pl₁⟩, ⟨v₁, .r⟩) ∈ G.edges) (hr₁ : (⟨u₁, .r⟩, ⟨w₁, pw₁⟩) ∈ G.edges)
    (hu₂ : u₂ ∈ G.internal) (hx₂ : u₂.pos = x)
    (hl₂ : (⟨u₂, pl₂⟩, ⟨v₂, .r⟩) ∈ G.edges) (hr₂ : (⟨u₂, .r⟩, ⟨w₂, pw₂⟩) ∈ G.edges) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ ∧ pl₁ = pl₂ ∧ pw₁ = pw₂ := by
  obtain rfl := G.unique_pos (G.mem_verts_iff.mpr (Or.inl hu₁))
    (G.mem_verts_iff.mpr (Or.inl hu₂)) (hx₁.trans hx₂.symm)
  obtain rfl := tdClosedFamily_left_port_eq hG hpl₁ hpl₂ hl₁ hl₂ (Or.inl rfl) (Or.inl rfl)
  have h2 := (G.port_saturated hr₁ hr₂).2.mp rfl
  exact ⟨rfl, congrArg PortRef.vertex ((G.port_saturated hl₁ hl₂).2.mp rfl),
    congrArg PortRef.vertex h2, rfl, congrArg PortRef.port h2⟩

/-- Forward neighbourhood scheme on `tdClosedFamily` selecting the 3-vertex forward cone around
each past vertex `u` at position `x`. -/
def tdNbhdScheme : NeighbourhoodScheme tdClosedFamily where
  dom := tdDom
  nbhd := tdNbhdPos
  dom_subset _ _ h := h.1
  cone {x G} hdom := by
    rcases hdom with ⟨hG, u, huP, hux, v, w, pl, pw, hpl, _, hvI, hwI, hel, her⟩
    obtain ⟨hDmem, hnbhd, hDI, huDP, hvD, hwD, helD, herD⟩ :=
      td_disk_data hG hpl huP hux hvI hwI hel her
    refine ⟨fun y hy ↦ ?_, (isForwardCone_def _ _ _).mpr ⟨hDmem, Name.mem_posSet_iff.mpr
      ⟨u.time, (show u = ⟨u.time, x⟩ from Name.ext rfl hux) ▸ huDP⟩, fun z hz ↦ ⟨u, huDP, hux, ?_⟩⟩⟩
    · rw [hnbhd] at hy; rcases hy with rfl | rfl | rfl
      exacts [hux ▸ Name.pos_mem_posSet (G.mem_past_iff.mp huP).1,
        Name.pos_mem_posSet hvI, Name.pos_mem_posSet hwI]
    · rw [hDI] at hz; rcases hz with rfl | rfl | rfl
      exacts [.refl, .single ⟨hDI ▸ Or.inl rfl, hvD, (G.inducePos _).adj_iff.mpr ⟨pl, .r, helD⟩⟩,
        .single ⟨hDI ▸ Or.inl rfl, hwD, (G.inducePos _).adj_iff.mpr ⟨.r, pw, herD⟩⟩]
  stability {x G H} hdom hH hle := by
    rcases hdom with ⟨hG, u, huP, hux, v, w, pl, pw, hpl, hpw, hvI, hwI, hel, her⟩
    obtain ⟨_, _, _, huDP, hvD, hwD, helD, herD⟩ := td_disk_data hG hpl huP hux hvI hwI hel her
    have huH := CausalGraph.internal_subset_of_le hle (CausalGraph.mem_past_iff.mp huDP).1
    have helH := CausalGraph.edges_subset_of_le hle helD
    have herH := CausalGraph.edges_subset_of_le hle herD
    exact ⟨hH, u, td_past_of_disk_le hH hpl huH helH herH, hux, v, w, pl, pw, hpl, hpw,
      CausalGraph.internal_subset_of_le hle hvD, CausalGraph.internal_subset_of_le hle hwD,
      helH, herH⟩
  extensivity {x G H} hdom hH hle hleHG := by
    rcases hdom with ⟨hG, u, huP, hux, v, w, pl, pw, hpl, _, hvI, hwI, hel, her⟩
    obtain ⟨_, hnbhdG, _, huDP, _, _, helD, herD⟩ := td_disk_data hG hpl huP hux hvI hwI hel her
    rw [tdNbhdPos_eq_triple hH hpl
      (CausalGraph.internal_subset_of_le hle (CausalGraph.mem_past_iff.mp huDP).1) hux
      (CausalGraph.edges_subset_of_le hle helD) (CausalGraph.edges_subset_of_le hle herD),
      ← hnbhdG]
    exact le_antisymm (by simpa only [CausalGraph.inducePos_inducePos, Set.inter_self] using
      CausalGraph.inducePos_mono hle (Set.Subset.refl (tdNbhdPos x G)))
      (CausalGraph.inducePos_mono hleHG le_rfl)
  renaming_dom {x G} hdom R := by
    rcases hdom with ⟨hG, u, huP, hux, v, w, pl, pw, hpl, hpw, hvI, hwI, hel, her⟩
    exact ⟨isClosedFamily_tdClosedFamily.renaming_mem hG R, R.toNameEquiv u,
      R.past_actGraph G ▸ ⟨u, huP, rfl⟩, by simp [hux], R.toNameEquiv v, R.toNameEquiv w, pl, pw,
      hpl, hpw, R.actGraph_internal G ▸ ⟨v, hvI, rfl⟩, R.actGraph_internal G ▸ ⟨w, hwI, rfl⟩,
      (actGraph_edge_map_iff R G).mpr hel, (actGraph_edge_map_iff R G).mpr her⟩
  renaming_nbhd {x G} _ R := by
    ext y; simp only [tdNbhdPos, Renaming.actGraph_internal, Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, huI, rfl⟩, hux, rfl | ⟨v', p, q, he', rfl⟩⟩
      · exact ⟨x, ⟨u, huI, R.posEquiv.injective (by simpa using hux), Or.inl rfl⟩, rfl⟩
      · rw [mem_actGraph_edges_iff, Equiv.symm_apply_apply] at he'
        exact ⟨(R.toNameEquiv.symm v').pos, ⟨u, huI, R.posEquiv.injective (by simpa using hux),
          Or.inr ⟨R.toNameEquiv.symm v', p, q, he', rfl⟩⟩,
          by rw [← R.toNameEquiv_pos, Equiv.apply_symm_apply]⟩
    · rintro ⟨_, ⟨u, huI, hux, rfl | ⟨v, p, q, he, rfl⟩⟩, rfl⟩
      exacts [⟨_, ⟨u, huI, rfl⟩, by simp [hux], Or.inl rfl⟩,
        ⟨_, ⟨u, huI, rfl⟩, by simp [hux],
          Or.inr ⟨R.toNameEquiv v, p, q, (actGraph_edge_map_iff R G).mpr he, by simp⟩⟩]

@[simp, grind =] theorem mem_tdNbhdScheme_dom_iff {x : ℤ} {G : CausalGraph ℤ TDPort TDState} :
    G ∈ tdNbhdScheme.dom x ↔ G ∈ tdDom x := by rfl

@[simp, grind =] theorem tdNbhdScheme_nbhd_apply {x : ℤ} {G : CausalGraph ℤ TDPort TDState} :
    tdNbhdScheme.nbhd x G = tdNbhdPos x G := by rfl

/-! ### 2. Local Past-Vertex Flip/Dilation `flipOrDilateTDVertex` -/

/-- Any edge of `G ∈ tdClosedFamily` incident to an active source vertex `u` with outgoing edges
`(⟨u, pl⟩, ⟨v, .r⟩)` and `(⟨u, .r⟩, ⟨w, pw⟩)` is one of those two edges. -/
theorem edge_eq_of_touch_tdSource {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u v w : Name ℤ} {pl pw : TDPort} (hpl : pl.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {e : PortName ℤ TDPort × PortName ℤ TDPort} (he : e ∈ G.edges)
    (htouch : e.1.vertex = u ∨ e.2.vertex = u) :
    e = (⟨u, pl⟩, ⟨v, .r⟩) ∨ e = (⟨u, .r⟩, ⟨w, pw⟩) := by
  rcases e with ⟨⟨a, p⟩, ⟨b, q⟩⟩; rcases htouch with rfl | rfl
  · cases hp : p.isLeft
    · cases TDPort.not_isLeft_iff.mp hp
      exact Or.inr (Prod.ext rfl ((G.port_saturated he her).2.mp rfl))
    · cases tdClosedFamily_left_port_eq hG hp hpl he hel (Or.inl rfl) (Or.inl rfl)
      exact Or.inl (Prod.ext rfl ((G.port_saturated he hel).2.mp rfl))
  · cases hq : q.isLeft
    · cases TDPort.not_isLeft_iff.mp hq; exact absurd rfl (G.port_saturated her he).1
    · cases tdClosedFamily_left_port_eq hG hq hpl he hel (Or.inr rfl) (Or.inl rfl)
      exact absurd rfl (G.port_saturated hel he).1

/-- Pairwise distinctness properties of `{u, u' = ⟨u.time + 1, u.pos⟩, v, w}` for an internal
source `u` with internal neighbors `v, w` in `G ∈ tdClosedFamily`. -/
theorem tdFlip_basics {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    u' ≠ u ∧ u' ∉ G.verts ∧ v ≠ u ∧ w ≠ u ∧ v ≠ u' ∧ w ≠ u' ∧ v ≠ w := by
  intro u'
  have hu'u : u' ≠ u := fun h ↦ by have ht := congrArg Name.time h; dsimp [u'] at ht; omega
  have hu'V : u' ∉ G.verts := fun hV ↦
    hu'u (G.unique_pos hV (G.mem_verts_iff.mpr (Or.inl hu)) rfl)
  exact ⟨hu'u, hu'V,
    fun h ↦ G.acyclic u (.single ((G.toDigraph_adj u u).mpr (G.adj_iff.mpr ⟨pl, .r, h ▸ hel⟩))),
    fun h ↦ G.acyclic u (.single ((G.toDigraph_adj u u).mpr (G.adj_iff.mpr ⟨.r, pw, h ▸ her⟩))),
    fun h ↦ hu'V (h ▸ G.mem_verts_iff.mpr (Or.inl hv)),
    fun h ↦ hu'V (h ▸ G.mem_verts_iff.mpr (Or.inl hw)),
    tdClosedFamily_neighbors_ne hG hpl hpw (Or.inl hel) (Or.inl her)⟩

private noncomputable def flipOrDilateTDPortGraph (G : CausalGraph ℤ TDPort TDState)
    (u v w : Name ℤ) (pl pw : TDPort) (dilate : Bool) (su' sv' sw' : TDState) :
    PortGraph (Name ℤ) TDPort TDState :=
  let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
  { internal := insert u' (G.internal \ {u}), border := G.border
    edges := insert (⟨v, .r⟩, ⟨u', .l⟩) (insert
      (if dilate then (⟨u', .r⟩, ⟨w, .l'⟩) else (⟨w, .l⟩, ⟨u', .r⟩))
      (G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)}))
    state := fun z ↦
      @ite _ (z = u') (Classical.propDecidable _) (some su') <|
      @ite _ (z = v) (Classical.propDecidable _) (some sv') <|
      @ite _ (z = w) (Classical.propDecidable _) (some sw') <|
      @ite _ (z = u) (Classical.propDecidable _) none (G.state z) }

private lemma transGen_flip {V : Type*} {R : V → V → Prop} {a b : V}
    (h : TransGen (flip R) a b) : TransGen R b a := by
  induction h with
  | single h => exact .single h
  | tail _ hbc ih => exact .trans (.single hbc) ih

private lemma isCausalGraph_flipOrDilateTDPortGraph {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    IsCausalGraph (flipOrDilateTDPortGraph G u v w pl pw dilate su' sv' sw') := by
  classical
  let P := flipOrDilateTDPortGraph G u v w pl pw dilate su' sv' sw'
  let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
  obtain ⟨hu'u, hu'notV, hvu, hwu, hvu', hwu', hvw⟩ :=
    tdFlip_basics hG hu hv hw hpl hpw hel her
  have hrem_u : ∀ {e}, e ∈ G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)} →
      e.1.vertex ≠ u ∧ e.2.vertex ≠ u := fun ⟨he, hne⟩ ↦
    ⟨fun h ↦ hne (edge_eq_of_touch_tdSource hG hpl hel her he (Or.inl h)),
     fun h ↦ hne (edge_eq_of_touch_tdSource hG hpl hel her he (Or.inr h))⟩
  have hrem_u' : ∀ {e}, e ∈ G.edges → e.1.vertex ≠ u' ∧ e.2.vertex ≠ u' := fun he ↦
    ⟨fun h ↦ hu'notV (by dsimp [u'] at h; exact h ▸ (G.edges_mem_verts he).1),
     fun h ↦ hu'notV (by dsimp [u'] at h; exact h ▸ (G.edges_mem_verts he).2)⟩
  have hadj_cases : ∀ {a b}, P.toDigraph.Adj a b →
      (a = v ∧ b = u') ∨ (dilate = true ∧ a = u' ∧ b = w) ∨
        (dilate = false ∧ a = w ∧ b = u') ∨ (a ≠ u' ∧ b ≠ u' ∧ G.toDigraph.Adj a b) := by
    intro a b hab; rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at hab
    rcases hab with ⟨p, q, h1 | h2 | ⟨he, _⟩⟩
    · exact Or.inl ⟨congrArg (·.1.vertex) h1, congrArg (·.2.vertex) h1⟩
    · by_cases hd : dilate
      · simp only [hd, ↓reduceIte] at h2
        exact Or.inr (Or.inl ⟨hd, congrArg (·.1.vertex) h2, congrArg (·.2.vertex) h2⟩)
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2
        exact Or.inr (Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hd,
          congrArg (·.1.vertex) h2, congrArg (·.2.vertex) h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(hrem_u' he).1, (hrem_u' he).2,
        (G.toDigraph_adj a b).mpr (G.adj_iff.mpr ⟨p, q, he⟩)⟩))
  have hadj_G {a b} (hab : P.toDigraph.Adj a b) (ha : a ≠ u') (hb : b ≠ u') :
      G.toDigraph.Adj a b := by
    rcases hadj_cases hab with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩ <;>
      first | exact absurd rfl ha | exact absurd rfl hb | exact h
  have hnowalk := tdClosedFamily_no_directed_walk_right_to_left hG hpl hpw hel her
  have hacyc : P.toDigraph.IsAcyclic := by
    by_cases hd : dilate
    · have hinv : ∀ {x y : Name ℤ}, TransGen P.toDigraph.Adj x y →
          (x = u' → y ≠ u' ∧ ReflTransGen G.Adj w y) ∧
          (x ≠ u' → y ≠ u' → TransGen G.toDigraph.Adj x y ∨
            (ReflTransGen G.Adj x v ∧ ReflTransGen G.Adj w y)) ∧
          (x ≠ u' → y = u' → ReflTransGen G.Adj x v) := fun {x y} hxy ↦ by
        induction hxy with
        | single h =>
          rcases hadj_cases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hf, _⟩ | ⟨hx, hy, hG⟩
          exacts [⟨(absurd · hvu'), fun _ hh ↦ absurd rfl hh, fun _ _ ↦ .refl⟩,
            ⟨fun _ ↦ ⟨hwu', .refl⟩, fun hh _ ↦ absurd rfl hh, fun hh _ ↦ absurd rfl hh⟩,
            absurd hd (by simp [hf]),
            ⟨(absurd · hx), fun _ _ ↦ Or.inl (.single hG), fun _ ↦ (absurd · hy)⟩]
        | @tail c d _ hcd ih =>
          rcases hadj_cases hcd with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hf, _⟩ | ⟨hc, hd', hG⟩
          · exact ⟨fun hx ↦ absurd (ih.1 hx).2 hnowalk, fun _ ↦ absurd rfl, fun hx _ ↦
              (ih.2.1 hx hvu').elim (fun h ↦ ReflTransGen.mono (fun _ _ e ↦
                (G.toDigraph_adj _ _).mp e) _ _ h.to_reflTransGen) fun h ↦ absurd h.2 hnowalk⟩
          · exact ⟨fun hx ↦ absurd rfl (ih.1 hx).1, fun hx _ ↦ Or.inr ⟨ih.2.2 hx rfl, .refl⟩,
              fun _ ↦ (absurd · hwu')⟩
          · exact absurd hd (by simp [hf])
          · have hGcd : G.Adj c d := (G.toDigraph_adj c d).mp hG
            exact ⟨fun hx ↦ ⟨hd', (ih.1 hx).2.tail hGcd⟩, fun hx _ ↦ (ih.2.1 hx hc).elim
              (fun h ↦ Or.inl (h.tail hG)) fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2.tail hGcd⟩,
              fun _ ↦ (absurd · hd')⟩
      intro a ha; by_cases hau : a = u'
      · exact ((hinv ha).1 hau).1 hau
      · exact ((hinv ha).2.1 hau hau).elim (G.acyclic a)
          fun ⟨hav, hwa⟩ ↦ hnowalk (hwa.trans hav)
    · have hsink : ∀ c, ¬ P.toDigraph.Adj u' c := fun c hc ↦ by
        rcases hadj_cases hc with ⟨h1, _⟩ | ⟨ht, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩ <;>
          first | exact hvu' h1.symm | exact hd ht | exact hwu' h1.symm | exact h1 rfl
      have htr : ∀ {x y}, TransGen P.toDigraph.Adj x y →
          y ≠ u' → TransGen G.toDigraph.Adj x y := fun hxy hy ↦ by
        induction hxy with
        | single h => exact .single (hadj_G h (fun h1 ↦ hsink _ (h1 ▸ h)) hy)
        | @tail _ d _ hcd ih =>
          have hcu : _ ≠ u' := fun h ↦ hsink d (h ▸ hcd)
          exact (ih hcu).tail (hadj_G hcd hcu hy)
      intro a ha; rcases TransGen.head'_iff.mp ha with ⟨b, hab, _⟩
      exact G.acyclic a (htr ha fun h ↦ hsink b (h ▸ hab))
  have no_tail : ∀ (R : Name ℤ → Name ℤ → Prop), (∀ x, ¬ TransGen R x x) →
      ∀ (f : ℕ → Name ℤ), (∀ n, R (f n) (f (n + 1))) → ∃ m₀, ∀ n, f (m₀ + n) ≠ u' := by
    intro R hirr f hf
    have hr : ∀ i k, TransGen R (f i) (f (i + k + 1)) := fun i k ↦ by
      induction k with
      | zero => exact .single (hf i)
      | succ k ih => exact ih.tail (hf (i + k + 1))
    by_cases h : ∃ m, f m = u'
    · obtain ⟨m, hm⟩ := h; refine ⟨m + 1, fun n hn ↦ hirr u' ?_⟩
      have htr := hr m n; rwa [show m + n + 1 = m + 1 + n by omega, hm, hn] at htr
    · exact ⟨0, fun n hn ↦ h ⟨n, by simpa using hn⟩⟩
  have hcf : P.toDigraph.IsChainFinite := (isChainFinite_iff_no_infinite_walk hacyc).mpr
    ⟨fun ⟨f, hf⟩ ↦ let ⟨m₀, hm₀⟩ := no_tail _ hacyc f hf
      G.acyclic.not_exists_infinite_forward_walk G.chainFinite
        ⟨fun n ↦ f (m₀ + n), fun n ↦ hadj_G (hf (m₀ + n)) (hm₀ n) (hm₀ (n + 1))⟩,
     fun ⟨f, hf⟩ ↦ let ⟨m₀, hm₀⟩ := no_tail _ (fun x hx ↦ hacyc x (transGen_flip hx)) f hf
      G.acyclic.not_exists_infinite_backward_walk G.chainFinite
        ⟨fun n ↦ f (m₀ + n), fun n ↦ hadj_G (hf (m₀ + n)) (hm₀ (n + 1)) (hm₀ n)⟩⟩
  refine { state_none := fun z hz ↦ ?_, disjoint_internal_border := Set.disjoint_left.mpr ?_,
           edges_mem_verts := fun e he ↦ ?_, edges_not_both_border := fun e he ↦ ?_,
           border_attached := fun b hb ↦ ?_, port_saturated := fun e₁ he₁ e₂ he₂ ↦ ?_,
           acyclic := hacyc, unique_pos := fun a ha b hb hp ↦ ?_, chainFinite := hcf }
  · simp only [flipOrDilateTDPortGraph, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff] at hz ⊢
    split_ifs with h1 h2 h3 h4
    exacts [absurd (Or.inl h1) hz, absurd (Or.inr ⟨h2 ▸ hv, h2 ▸ hvu⟩) hz,
      absurd (Or.inr ⟨h3 ▸ hw, h3 ▸ hwu⟩) hz, rfl,
      G.state_eq_none fun hzG ↦ hz (Or.inr ⟨hzG, h4⟩)]
  · rintro z (rfl | ⟨hzG, _⟩) hzB
    exacts [hu'notV (G.mem_verts_iff.mpr (Or.inr hzB)), G.not_mem_border_of_mem_internal hzG hzB]
  · simp only [PortGraph.verts_def, flipOrDilateTDPortGraph, Set.mem_union, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff] at he ⊢
    rcases he with rfl | h2 | ⟨he, hu1⟩
    · exact ⟨Or.inl (Or.inr ⟨hv, hvu⟩), Or.inl (Or.inl rfl)⟩
    · by_cases hd : dilate <;> simp only [hd, ↓reduceIte] at h2 <;> subst h2
      · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨hw, hwu⟩)⟩
      · exact ⟨Or.inl (Or.inr ⟨hw, hwu⟩), Or.inl (Or.inl rfl)⟩
    · rcases G.edges_mem_verts he with ⟨h1, h2⟩; rcases hrem_u ⟨he, hu1⟩ with ⟨h1u, h2u⟩
      exact ⟨(G.mem_verts_iff.mp h1).imp (fun h ↦ Or.inr ⟨h, h1u⟩) id,
        (G.mem_verts_iff.mp h2).imp (fun h ↦ Or.inr ⟨h, h2u⟩) id⟩
  · rcases he with rfl | h2 | he
    · exact Or.inr (Or.inl rfl)
    · by_cases hd : dilate <;> simp only [hd, ↓reduceIte] at h2 <;> subst h2
      exacts [Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)]
    · exact (G.edges_not_both_border he.1).imp (fun h ↦ Or.inr ⟨h, (hrem_u he).1⟩)
        (fun h ↦ Or.inr ⟨h, (hrem_u he).2⟩)
  · obtain ⟨e, he, heb⟩ := G.border_attached hb
    refine ⟨e, Or.inr (Or.inr ⟨he, fun h ↦ ?_⟩), heb⟩
    rcases h with rfl | rfl <;> rcases heb with rfl | rfl <;>
      exact G.not_mem_border_of_mem_internal ‹_› hb
  · let T : Set (PortName ℤ TDPort) := {⟨v, .r⟩, ⟨w, .l⟩, ⟨w, .l'⟩, ⟨u', .l⟩, ⟨u', .r⟩}
    have hrem_T : ∀ {e}, e ∈ G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)} →
        e.1 ∉ T ∧ e.2 ∉ T := by
      rintro e ⟨he, hne⟩
      have hnT {x : PortName ℤ TDPort} (hx : x = e.1 ∨ x = e.2) (h : x ∈ T) : False := by
        have hwL {q : TDPort} (hq : q.isLeft = true) (hq' : x = ⟨w, q⟩) : False := by
          have heq := tdClosedFamily_left_port_eq hG hq hpw he her
            (hx.elim (fun h1 ↦ Or.inl (h1 ▸ hq')) (fun h2 ↦ Or.inr (h2 ▸ hq'))) (Or.inr rfl)
          subst heq; rcases hx with h1 | h2
          · exact (G.port_saturated he her).1 (h1 ▸ hq')
          · exact hne (Or.inr (Prod.ext ((G.port_saturated he her).2.mpr (h2 ▸ hq')) (h2 ▸ hq')))
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact hx.elim (fun h1 ↦ (G.port_saturated he hel).1 h1.symm)
            fun h2 ↦ hne (Or.inl (Prod.ext ((G.port_saturated he hel).2.mpr h2.symm) h2.symm))
        · exact hwL TDPort.isLeft_l rfl
        · exact hwL TDPort.isLeft_l' rfl
        all_goals exact hx.elim (fun h1 ↦ (hrem_u' he).1 (congrArg PortRef.vertex h1.symm))
                          (fun h2 ↦ (hrem_u' he).2 (congrArg PortRef.vertex h2.symm))
      exact ⟨hnT (Or.inl rfl), hnT (Or.inr rfl)⟩
    have hcross : ∀ {a b : PortName ℤ TDPort × PortName ℤ TDPort},
        (a.1 ∈ T ∧ a.2 ∈ T) → (b.1 ∉ T ∧ b.2 ∉ T) →
        (a.1 ≠ b.2 ∧ (a.1 = b.1 ↔ a.2 = b.2)) ∧
          (b.1 ≠ a.2 ∧ (b.1 = a.1 ↔ b.2 = a.2)) := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
      ⟨⟨fun h ↦ hb2 (h ▸ ha1), ⟨fun h ↦ (hb1 (h ▸ ha1)).elim, fun h ↦ (hb2 (h ▸ ha2)).elim⟩⟩,
       ⟨fun h ↦ hb1 (h ▸ ha2),
        ⟨fun h ↦ (hb1 (h.symm ▸ ha1)).elim, fun h ↦ (hb2 (h.symm ▸ ha2)).elim⟩⟩⟩
    have h1T : (⟨v, .r⟩ : PortName ℤ TDPort) ∈ T ∧ (⟨u', .l⟩ : PortName ℤ TDPort) ∈ T := by
      simp [T]
    have h2T : ((if dilate then (⟨u', .r⟩, ⟨w, .l'⟩) else (⟨w, .l⟩, ⟨u', .r⟩)) :
        PortName ℤ TDPort × PortName ℤ TDPort).1 ∈ T ∧
        ((if dilate then (⟨u', .r⟩, ⟨w, .l'⟩) else (⟨w, .l⟩, ⟨u', .r⟩)) :
          PortName ℤ TDPort × PortName ℤ TDPort).2 ∈ T := by by_cases hd : dilate <;> simp [hd, T]
    simp only [flipOrDilateTDPortGraph, Set.mem_insert_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | he₁ <;> rcases he₂ with rfl | rfl | he₂
    · exact ⟨fun h ↦ hvu' (congrArg PortRef.vertex h), by simp⟩
    · by_cases hd : dilate
      · simp [hd, PortRef.mk.injEq, hvu']
      · simp [hd, PortRef.mk.injEq, hvu']
    · exact (hcross h1T (hrem_T he₂)).1
    · by_cases hd : dilate
      · simp [hd, PortRef.mk.injEq, hvu'.symm]
      · simp [hd, PortRef.mk.injEq, hwu']
    · by_cases hd : dilate <;> simp [hd]
    · exact (hcross h2T (hrem_T he₂)).1
    · exact (hcross h1T (hrem_T he₁)).2
    · exact (hcross h2T (hrem_T he₁)).2
    · exact G.port_saturated he₁.1 he₂.1
  · simp only [PortGraph.verts_def, flipOrDilateTDPortGraph, Set.mem_union, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    have hV : ∀ {z}, (z = u' ∨ z ∈ G.internal ∧ z ≠ u) ∨ z ∈ G.border →
        z = u' ∨ (z ∈ G.verts ∧ z ≠ u) := fun h ↦
      h.elim (fun h1 ↦ h1.imp id fun ⟨hI, hne⟩ ↦ ⟨G.mem_verts_iff.mpr (Or.inl hI), hne⟩)
        fun hB ↦ Or.inr ⟨G.mem_verts_iff.mpr (Or.inr hB),
          fun h ↦ G.not_mem_border_of_mem_internal hu (h ▸ hB)⟩
    rcases hV ha with rfl | ⟨haV, hau⟩ <;> rcases hV hb with rfl | ⟨hbV, hbu⟩
    · rfl
    · exact absurd (G.unique_pos hbV (G.mem_verts_iff.mpr (Or.inl hu)) hp.symm) hbu
    · exact absurd (G.unique_pos haV (G.mem_verts_iff.mpr (Or.inl hu)) hp) hau
    · exact G.unique_pos haV hbV hp

/-- Local past-vertex rewrite/dilation on `G ∈ tdClosedFamily`. -/
noncomputable def flipOrDilateTDVertex {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) : CausalGraph ℤ TDPort TDState :=
  ⟨flipOrDilateTDPortGraph G u v w pl pw dilate su' sv' sw',
    isCausalGraph_flipOrDilateTDPortGraph hG hu hv hw hpl hpw hel her dilate su' sv' sw'⟩

@[simp, grind =] theorem flipOrDilateTDVertex_internal {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw').internal =
      insert ⟨u.time + 1, u.pos⟩ (G.internal \ {u}) := by rw [CausalGraph.internal_def]; rfl

@[simp, grind =] theorem flipOrDilateTDVertex_border {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw').border = G.border := by
  rw [CausalGraph.border_def]; rfl

@[simp, grind =] theorem flipOrDilateTDVertex_edges {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw').edges =
      insert (⟨v, .r⟩, ⟨⟨u.time + 1, u.pos⟩, .l⟩) (insert
        (if dilate then (⟨⟨u.time + 1, u.pos⟩, .r⟩, ⟨w, .l'⟩)
         else (⟨w, .l⟩, ⟨⟨u.time + 1, u.pos⟩, .r⟩))
        (G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)})) := by
  rw [CausalGraph.edges_def]; rfl

/-- Pointwise vertex state specification of `flipOrDilateTDVertex`. -/
theorem flipOrDilateTDVertex_state {G : CausalGraph ℤ TDPort TDState} (hG : G ∈ tdClosedFamily)
    {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) (z : Name ℤ) :
    (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw').state z =
      if z = ⟨u.time + 1, u.pos⟩ then some su' else if z = v then some sv'
      else if z = w then some sw' else if z = u then none else G.state z := by
  rw [flipOrDilateTDVertex, state_mk_apply]; dsimp [flipOrDilateTDPortGraph]; congr

@[simp] theorem flipOrDilateTDVertex_verts {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw').verts =
      insert ⟨u.time + 1, u.pos⟩ (G.verts \ {u}) := by
  rw [CausalGraph.verts_def, flipOrDilateTDVertex_internal, flipOrDilateTDVertex_border,
    CausalGraph.verts_def]
  have huB := G.not_mem_border_of_mem_internal hu
  ext z; by_cases hzu : z = u
  · simp [hzu, huB]
  · simp [hzu]; tauto

/-- Rewriting or dilating a vertex with `flipOrDilateTDVertex` preserves `Name.posSet G.verts`. -/
theorem flipOrDilateTDVertex_posSet_verts {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    Name.posSet (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw').verts =
      Name.posSet G.verts := by
  rw [flipOrDilateTDVertex_verts]; ext x; simp only [Name.mem_posSet_iff, Set.mem_insert_iff,
    Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, h⟩ ↦ h.elim (fun e ↦ ?_) fun ⟨htV, _⟩ ↦ ⟨t, htV⟩, fun ⟨t, htV⟩ ↦ ?_⟩
  · have hx : x = u.pos := congrArg Name.pos e
    exact hx ▸ ⟨u.time, G.mem_verts_iff.mpr (Or.inl hu)⟩
  · by_cases htu : (⟨t, x⟩ : Name ℤ) = u
    exacts [⟨u.time + 1, Or.inl (by simp [← congrArg Name.pos htu])⟩, ⟨t, Or.inr ⟨htV, htu⟩⟩]

/-- Congruence lemma for `flipOrDilateTDVertex` across equal graphs, witnesses, and states. -/
theorem flipOrDilateTDVertex_eq_of_eq {G H : CausalGraph ℤ TDPort TDState} (hGH : G = H)
    {hG : G ∈ tdClosedFamily} {hH : H ∈ tdClosedFamily} {u₁ u₂ v₁ v₂ w₁ w₂ : Name ℤ}
    {hu₁ : u₁ ∈ G.internal} {hu₂ : u₂ ∈ H.internal}
    {hv₁ : v₁ ∈ G.internal} {hv₂ : v₂ ∈ H.internal}
    {hw₁ : w₁ ∈ G.internal} {hw₂ : w₂ ∈ H.internal}
    {pl₁ pl₂ pw₁ pw₂ : TDPort} {hpl₁ : pl₁.isLeft = true} {hpl₂ : pl₂.isLeft = true}
    {hpw₁ : pw₁.isLeft = true} {hpw₂ : pw₂.isLeft = true}
    {hel₁ : (⟨u₁, pl₁⟩, ⟨v₁, .r⟩) ∈ G.edges} {hel₂ : (⟨u₂, pl₂⟩, ⟨v₂, .r⟩) ∈ H.edges}
    {her₁ : (⟨u₁, .r⟩, ⟨w₁, pw₁⟩) ∈ G.edges} {her₂ : (⟨u₂, .r⟩, ⟨w₂, pw₂⟩) ∈ H.edges}
    {d₁ d₂ : Bool} {su₁ su₂ sv₁ sv₂ sw₁ sw₂ : TDState}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂) (hpl : pl₁ = pl₂) (hpw : pw₁ = pw₂)
    (hd : d₁ = d₂) (hsu : su₁ = su₂) (hsv : sv₁ = sv₂) (hsw : sw₁ = sw₂) :
    flipOrDilateTDVertex hG hu₁ hv₁ hw₁ hpl₁ hpw₁ hel₁ her₁ d₁ su₁ sv₁ sw₁ =
      flipOrDilateTDVertex hH hu₂ hv₂ hw₂ hpl₂ hpw₂ hel₂ her₂ d₂ su₂ sv₂ sw₂ := by
  subst hGH hu hv hw hpl hpw hd hsu hsv hsw; rfl

/-- `flipOrDilateTDVertex` commutes with any vertex renaming `R : Renaming ℤ`. -/
theorem actGraph_flipOrDilateTDVertex (R : Renaming ℤ) {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    R.actGraph (flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw') =
      flipOrDilateTDVertex (isClosedFamily_tdClosedFamily.renaming_mem hG R)
        (u := R.toNameEquiv u) (v := R.toNameEquiv v) (w := R.toNameEquiv w)
        (by rw [R.actGraph_internal]; exact ⟨u, hu, rfl⟩)
        (by rw [R.actGraph_internal]; exact ⟨v, hv, rfl⟩)
        (by rw [R.actGraph_internal]; exact ⟨w, hw, rfl⟩)
        hpl hpw (by rw [R.actGraph_edges]; exact ⟨_, hel, by simp⟩)
        (by rw [R.actGraph_edges]; exact ⟨_, her, by simp⟩) dilate su' sv' sw' := by
  classical
  have hu' : R.toNameEquiv ⟨u.time + 1, u.pos⟩ =
      ⟨(R.toNameEquiv u).time + 1, (R.toNameEquiv u).pos⟩ := by ext <;> simp [Int.add_right_comm]
  refine causalGraph_ext_of_internal_edges ?_ ?_ fun z _ ↦ ?_
  · ext z; rw [R.actGraph_internal, Set.mem_image_equiv, flipOrDilateTDVertex_internal,
      flipOrDilateTDVertex_internal, R.actGraph_internal]
    simp [Set.mem_image_equiv, Equiv.symm_apply_eq, hu']
  · ext ⟨⟨a, pa⟩, ⟨b, pb⟩⟩
    rw [mem_actGraph_edges_iff, flipOrDilateTDVertex_edges, flipOrDilateTDVertex_edges]
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [mem_actGraph_edges_iff]
    cases dilate <;> simp [Equiv.symm_apply_eq, hu']
  · rw [R.actGraph_state, flipOrDilateTDVertex_state, flipOrDilateTDVertex_state]
    simp only [Equiv.symm_apply_eq, hu', R.actGraph_state]

end Papers.arxiv_2609_25188
