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

public import Papers.arxiv_2609_25188.GraphExamples
public import Papers.arxiv_2609_25188.SequentialLocality

/-!
# Particle-System Neighbourhood Scheme, Local Rule, and Concrete Evolution Examples

This module formalizes the particle-system neighbourhood scheme, two-port local-rule
construction, concrete single-step and sequential updates, sequential neighbourhoods, and
$*$-locality example of Pablo Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph
rewriting* (`arXiv:2609.25188v1`), under standard Lean axioms.

## Main declarations and source correspondence

* Example 3.4 (`\label{ex:PS---NS}`, `main.tex` lines 1427–1447, `figs/Neighbourhood_{1,2}.png`):
  `psNbhdDom`, `psNbhdPos`, `psNbhdScheme`, `psNbhdExampleGraph`,
  `psNbhdExampleGraph_mem_psNbhdScheme_dom`, `psNbhdScheme_psNbhdExampleGraph_three`,
  `psNbhdExampleGraph_disk_three`, `psNbhdExampleGraph_three_mem_interior`,
  `psNbhdExampleGraph_two_four_mem_boundary`.
* Example 3.7 (`\label{ex:PS---LR}`, `main.tex` lines 1579–1598, `figs/Dynamic_ex1_{1,2}.tex`):
  `twoPortLocalRule`, `twoPortLocalRule_apply_of_mem_dom`,
  `twoPortLocalRule_preservesInternalPositions`, `psStep`, `psLocalRule`,
  `preservesInternalPositions_psLocalRule`, `psLocalRule_apply_disk`.
* Example 4.1 (`main.tex` lines 1744–1765, `figs/PS_sequences_{1..3}.png`):
  `psSeqExampleGraph`, `psSeqExampleGraph_mem_psClosedFamily`,
  `validSeq_psSeqExampleGraph_five_three`, `validSeq_psSeqExampleGraph_four_five_three`,
  `not_validSeq_psSeqExampleGraph_six_five_three`, `actSeq_psSeqExampleGraph_five_three`.
* Examples 5.1 & 5.2 (`main.tex` lines 2006–2021, 2204–2219, `figs/omega_neighbourhood_{1,2}.png`,
  `figs/star-locality_{1,2}.png`):
  `psOmegaExampleGraph`, `psOmegaExampleGraph_mem_psClosedFamily`,
  `validSeq_psOmegaExampleGraph_6745`, `seqNbhd_psOmegaExampleGraph_6745`,
  `psOmegaExampleGraph_seqDisk_6745`, `psOmegaExampleGraph_starLocal_6745`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

private lemma causalGraph_ext_of_internal_edges {X Pi Sigma : Type*}
    {G H : CausalGraph X Pi Sigma} (hI : G.internal = H.internal) (hE : G.edges = H.edges)
    (hS : ∀ z ∈ G.internal, G.state z = H.state z) : G = H :=
  CausalGraph.ext hI (Set.ext fun z ↦ by rw [G.mem_border_iff, H.mem_border_iff, hI, hE]) hE hS

private lemma edge_eq_of_twoPort_out {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges)
    (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) {e : PortName X Port2 × PortName X Port2}
    (he : e ∈ G.edges) (htouch : e.1.vertex = u ∨ e.2.vertex = u) :
    e = (⟨u, .l⟩, ⟨v, .r⟩) ∨ e = (⟨u, .r⟩, ⟨w, .l⟩) := by
  rcases e with ⟨⟨a, p⟩, ⟨b, q⟩⟩; rcases htouch with rfl | rfl
  · cases p <;> [exact Or.inl (Prod.ext rfl ((G.port_saturated he hel).2.mp rfl));
      exact Or.inr (Prod.ext rfl ((G.port_saturated he her).2.mp rfl))]
  · cases q <;> [exact absurd rfl (G.port_saturated hel he).1;
      exact absurd rfl (G.port_saturated her he).1]

private lemma mem_actGraph_edges_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨u, p⟩, ⟨v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨R.toNameEquiv.symm u, p⟩, ⟨R.toNameEquiv.symm v, q⟩) ∈ G.edges := by
  rw [R.actGraph_edges]
  refine ⟨fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, he, h⟩ ↦ ?_, fun h ↦ ⟨_, h, by simp⟩⟩
  simp only [Prod.map_apply, PortRef.mapEquiv_apply, Prod.mk.injEq, PortRef.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simpa using he

private lemma nextTime_not_mem_verts {X Pi Sigma : Type*} {G : CausalGraph X Pi Sigma}
    {u : Name X} (hu : u ∈ G.internal) : (⟨u.time + 1, u.pos⟩ : Name X) ∉ G.verts := fun hV ↦ by
  have ht := congrArg Name.time (G.unique_pos hV (G.mem_verts_iff.mpr (Or.inl hu)) rfl)
  dsimp at ht; omega

private lemma inducePos_internal_eq {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    {S : Set ℤ} {A : Set (Name ℤ)} (hA : ∀ u ∈ G.internal, u.pos ∈ S ↔ u ∈ A)
    (hsub : A ⊆ G.internal) : (G.inducePos S).internal = A := by
  ext u; simp only [CausalGraph.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
  exact ⟨fun ⟨huI, hp⟩ ↦ (hA u huI).mp hp, fun huA ↦ ⟨hsub huA, (hA u (hsub huA)).mpr huA⟩⟩

private lemma border_eq_pair {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma) (b₁ b₂ : Name X)
    (hb₁ : b₁ ∉ G.internal) (hb₂ : b₂ ∉ G.internal)
    (he₁ : ∃ e ∈ G.edges, e.1.vertex = b₁ ∨ e.2.vertex = b₁)
    (he₂ : ∃ e ∈ G.edges, e.1.vertex = b₂ ∨ e.2.vertex = b₂)
    (hcov : ∀ e ∈ G.edges, (e.1.vertex ∈ G.internal ∨ e.1.vertex = b₁ ∨ e.1.vertex = b₂) ∧
      (e.2.vertex ∈ G.internal ∨ e.2.vertex = b₁ ∨ e.2.vertex = b₂)) : G.border = {b₁, b₂} := by
  ext w; rw [G.mem_border_iff]
  refine ⟨fun ⟨hnI, e, he, h⟩ ↦ ?_, by rintro (rfl | rfl); exacts [⟨hb₁, he₁⟩, ⟨hb₂, he₂⟩]⟩
  rcases h with rfl | rfl <;>
    [exact (hcov e he).1.resolve_left hnI; exact (hcov e he).2.resolve_left hnI]

/-! ### 1. Particle-System Neighbourhood Scheme (Example 3.4) -/

/-- Domain `psNbhdDom Sigma x` of causal graphs in `psClosedFamily Sigma` admitting a past vertex
`u` at spatial position `x` whose left and right outgoing neighbours `v` and `w` are internal. -/
def psNbhdDom (Sigma : Type*) (x : ℤ) : Set (CausalGraph ℤ Port2 Sigma) :=
  {G | G ∈ psClosedFamily Sigma ∧ ∃ u v w : Name ℤ, u ∈ G.past ∧ u.pos = x ∧
    v ∈ G.internal ∧ w ∈ G.internal ∧ (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges}
theorem psNbhdDom_def (Sigma : Type*) (x : ℤ) :
    psNbhdDom Sigma x = {G | G ∈ psClosedFamily Sigma ∧ ∃ u v w : Name ℤ,
      u ∈ G.past ∧ u.pos = x ∧ v ∈ G.internal ∧ w ∈ G.internal ∧
      (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges} := by rfl
@[simp, grind =] theorem mem_psNbhdDom_iff {Sigma : Type*} {x : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} :
    G ∈ psNbhdDom Sigma x ↔ G ∈ psClosedFamily Sigma ∧ ∃ u v w : Name ℤ,
      u ∈ G.past ∧ u.pos = x ∧ v ∈ G.internal ∧ w ∈ G.internal ∧
      (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges := by rfl

/-- Spatial neighbourhood selector `psNbhdPos x G`, collecting `x` together with the spatial
positions of all out-neighbours of any internal vertex of `G` at position `x`. -/
def psNbhdPos {Sigma : Type*} (x : ℤ) (G : CausalGraph ℤ Port2 Sigma) : Set ℤ :=
  {y | ∃ u ∈ G.internal, u.pos = x ∧ (y = x ∨
    ∃ (v : Name ℤ) (p q : Port2), (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges ∧ v.pos = y)}
theorem psNbhdPos_def {Sigma : Type*} (x : ℤ) (G : CausalGraph ℤ Port2 Sigma) :
    psNbhdPos x G = {y | ∃ u ∈ G.internal, u.pos = x ∧ (y = x ∨
      ∃ (v : Name ℤ) (p q : Port2), (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges ∧ v.pos = y)} := by rfl
@[simp, grind =] theorem mem_psNbhdPos_iff {Sigma : Type*} {x y : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} :
    y ∈ psNbhdPos x G ↔ ∃ u ∈ G.internal, u.pos = x ∧ (y = x ∨
      ∃ (v : Name ℤ) (p q : Port2), (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges ∧ v.pos = y) := by rfl

private lemma witness_unique {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma} {x : ℤ}
    {u₁ v₁ w₁ u₂ v₂ w₂ : Name ℤ} (hu₁ : u₁ ∈ G.internal) (hx₁ : u₁.pos = x)
    (hl₁ : (⟨u₁, .l⟩, ⟨v₁, .r⟩) ∈ G.edges) (hr₁ : (⟨u₁, .r⟩, ⟨w₁, .l⟩) ∈ G.edges)
    (hu₂ : u₂ ∈ G.internal) (hx₂ : u₂.pos = x)
    (hl₂ : (⟨u₂, .l⟩, ⟨v₂, .r⟩) ∈ G.edges) (hr₂ : (⟨u₂, .r⟩, ⟨w₂, .l⟩) ∈ G.edges) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  obtain rfl := G.unique_pos (G.mem_verts_iff.mpr (Or.inl hu₁))
    (G.mem_verts_iff.mpr (Or.inl hu₂)) (hx₁.trans hx₂.symm)
  exact ⟨rfl, congrArg PortRef.vertex ((G.port_saturated hl₁ hl₂).2.mp rfl),
    congrArg PortRef.vertex ((G.port_saturated hr₁ hr₂).2.mp rfl)⟩

/-- Whenever `u` is an internal vertex at position `x` with outgoing edges `(⟨u, .l⟩, ⟨v, .r⟩)`
and `(⟨u, .r⟩, ⟨w, .l⟩)`, `psNbhdPos x G` equals `{x, v.pos, w.pos}`. -/
theorem psNbhdPos_eq_triple {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma} {x : ℤ}
    {u v w : Name ℤ} (hu : u ∈ G.internal) (hux : u.pos = x)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) :
    psNbhdPos x G = {x, v.pos, w.pos} := by
  ext y; simp only [mem_psNbhdPos_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, by rintro (rfl | rfl | rfl); exacts [⟨u, hu, hux, Or.inl rfl⟩,
    ⟨u, hu, hux, Or.inr ⟨v, .l, .r, hel, rfl⟩⟩, ⟨u, hu, hux, Or.inr ⟨w, .r, .l, her, rfl⟩⟩]⟩
  rintro ⟨u', hu', hu'x, rfl | ⟨v', p, q, he', rfl⟩⟩; · exact Or.inl rfl
  obtain rfl := G.unique_pos (G.mem_verts_iff.mpr (Or.inl hu'))
    (G.mem_verts_iff.mpr (Or.inl hu)) (hu'x.trans hux.symm)
  exact (edge_eq_of_twoPort_out G hel her he' (Or.inl rfl)).elim
    (fun h ↦ Or.inr (Or.inl (congrArg (·.2.vertex.pos) h)))
    (fun h ↦ Or.inr (Or.inr (congrArg (·.2.vertex.pos) h)))

private lemma past_of_twoPort_edges {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    {u v w : Name ℤ} (hu : u ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) : u ∈ G.past :=
  G.mem_past_iff.mpr ⟨hu, fun _ ha ↦ let ⟨_, q, he⟩ := G.adj_iff.mp ha
    match q with | .l => absurd rfl (G.port_saturated hel he).1
                 | .r => absurd rfl (G.port_saturated her he).1⟩

private lemma disk_data_of_twoPort {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma} {x : ℤ}
    {u v w : Name ℤ} (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges)
    (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) :
    let D := G.inducePos (psNbhdPos x G)
    psNbhdPos x G = {x, v.pos, w.pos} ∧ D.internal = {u, v, w} ∧ u ∈ D.past ∧
      v ∈ D.internal ∧ w ∈ D.internal ∧ (⟨u, .l⟩, ⟨v, .r⟩) ∈ D.edges ∧
      (⟨u, .r⟩, ⟨w, .l⟩) ∈ D.edges := by
  have huI := (G.mem_past_iff.mp huP).1; have hnbhd := psNbhdPos_eq_triple huI hux hel her
  have hU {a b} (ha : a ∈ G.internal) (hb : b ∈ G.internal) (hp : a.pos = b.pos) :=
    G.unique_pos (G.mem_verts_iff.mpr (Or.inl ha)) (G.mem_verts_iff.mpr (Or.inl hb)) hp
  have hDI : (G.inducePos (psNbhdPos x G)).internal = {u, v, w} :=
    inducePos_internal_eq (fun z hzI ↦ by
      rw [hnbhd]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro (h | h | h); exacts [Or.inl (hU hzI huI (h.trans hux.symm)),
          Or.inr (Or.inl (hU hzI hv h)), Or.inr (Or.inr (hU hzI hw h))],
        by rintro (rfl | rfl | rfl); exacts [Or.inl hux, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]⟩)
      (by rintro z (rfl | rfl | rfl) <;> assumption)
  have huL : u ∈ G.internal ∩ Name.liftPos (psNbhdPos x G) :=
    ⟨huI, Name.mem_liftPos_iff.mpr (hnbhd ▸ hux ▸ Or.inl rfl)⟩
  have helD : (⟨u, .l⟩, ⟨v, .r⟩) ∈ (G.inducePos (psNbhdPos x G)).edges := by
    rw [G.inducePos_edges]; exact ⟨hel, Or.inl huL⟩
  have herD : (⟨u, .r⟩, ⟨w, .l⟩) ∈ (G.inducePos (psNbhdPos x G)).edges := by
    rw [G.inducePos_edges]; exact ⟨her, Or.inl huL⟩
  exact ⟨hnbhd, hDI, past_of_twoPort_edges (hDI ▸ Or.inl rfl) helD herD,
    hDI ▸ Or.inr (Or.inl rfl), hDI ▸ Or.inr (Or.inr rfl), helD, herD⟩

/-- Particle-system forward neighbourhood scheme `psNbhdScheme Sigma` on `psClosedFamily Sigma`.
-/
def psNbhdScheme (Sigma : Type*) : NeighbourhoodScheme (psClosedFamily Sigma) where
  dom := psNbhdDom Sigma
  nbhd := psNbhdPos
  dom_subset _ _ hG := hG.1
  cone {x G} hG := by
    rcases hG with ⟨hGS, u, v, w, huP, hux, hvI, hwI, hel, her⟩
    obtain ⟨hnbhd, hDI, huDP, hvD, hwD, helD, herD⟩ :=
      disk_data_of_twoPort huP hux hvI hwI hel her
    refine ⟨fun y hy ↦ ?_, (isForwardCone_def _ _ _).mpr
      ⟨(isClosedFamily_psClosedFamily Sigma).le_mem hGS (G.inducePos_le _),
       by have hp := Name.pos_mem_posSet huDP; rwa [hux] at hp, fun z hzD ↦ ⟨u, huDP, hux, ?_⟩⟩⟩
    · rw [hnbhd] at hy; rcases hy with rfl | rfl | rfl
      exacts [by have hp := Name.pos_mem_posSet (G.mem_past_iff.mp huP).1; rwa [hux] at hp,
        Name.pos_mem_posSet hvI, Name.pos_mem_posSet hwI]
    · rw [hDI] at hzD; rcases hzD with rfl | rfl | rfl
      exacts [.refl, .single ⟨hDI ▸ Or.inl rfl, hvD, (G.inducePos _).adj_iff.mpr ⟨.l, .r, helD⟩⟩,
        .single ⟨hDI ▸ Or.inl rfl, hwD, (G.inducePos _).adj_iff.mpr ⟨.r, .l, herD⟩⟩]
  stability {x G H} hG hHS hle := by
    rcases hG with ⟨_, u, v, w, huP, hux, hvI, hwI, hel, her⟩
    obtain ⟨_, hDI, _, hvD, hwD, helD, herD⟩ := disk_data_of_twoPort huP hux hvI hwI hel her
    exact ⟨hHS, u, v, w, past_of_twoPort_edges (CausalGraph.internal_subset_of_le hle
      (hDI ▸ Or.inl rfl)) (CausalGraph.edges_subset_of_le hle helD)
      (CausalGraph.edges_subset_of_le hle herD), hux, CausalGraph.internal_subset_of_le hle hvD,
      CausalGraph.internal_subset_of_le hle hwD, CausalGraph.edges_subset_of_le hle helD,
      CausalGraph.edges_subset_of_le hle herD⟩
  extensivity {x G H} hG _ hdisk hle := by
    rcases hG with ⟨_, u, v, w, huP, hux, hvI, hwI, hel, her⟩
    obtain ⟨hnbhdG, hDI, _, _, _, helD, herD⟩ := disk_data_of_twoPort huP hux hvI hwI hel her
    have hnbhdH := psNbhdPos_eq_triple (CausalGraph.internal_subset_of_le hdisk (hDI ▸ Or.inl rfl))
      hux (CausalGraph.edges_subset_of_le hdisk helD) (CausalGraph.edges_subset_of_le hdisk herD)
    rw [← hnbhdG.trans hnbhdH.symm]
    exact le_antisymm (by simpa only [CausalGraph.inducePos_inducePos, Set.inter_self] using
      CausalGraph.inducePos_mono hdisk (Set.Subset.refl (psNbhdPos x G)))
      (CausalGraph.inducePos_mono hle le_rfl)
  renaming_dom {x G} hG R := by
    rcases hG with ⟨hGS, u, v, w, huP, hux, hvI, hwI, hel, her⟩
    exact ⟨(isClosedFamily_psClosedFamily Sigma).renaming_mem hGS R, R.toNameEquiv u,
      R.toNameEquiv v, R.toNameEquiv w, R.past_actGraph G ▸ ⟨u, huP, rfl⟩, by simp [hux],
      R.actGraph_internal G ▸ ⟨v, hvI, rfl⟩, R.actGraph_internal G ▸ ⟨w, hwI, rfl⟩,
      (mem_actGraph_edges_iff R G).mpr (by simpa using hel),
      (mem_actGraph_edges_iff R G).mpr (by simpa using her)⟩
  renaming_nbhd {x G} _ R := by
    ext y; simp only [mem_psNbhdPos_iff, R.actGraph_internal, Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, huI, rfl⟩, hux, rfl | ⟨v', p, q, he', rfl⟩⟩
      · exact ⟨x, ⟨u, huI, R.posEquiv.injective (by simpa using hux), Or.inl rfl⟩, rfl⟩
      · rw [mem_actGraph_edges_iff, Equiv.symm_apply_apply] at he'
        exact ⟨(R.toNameEquiv.symm v').pos, ⟨u, huI, R.posEquiv.injective (by simpa using hux),
          Or.inr ⟨R.toNameEquiv.symm v', p, q, he', rfl⟩⟩,
          by rw [← Renaming.toNameEquiv_pos, Equiv.apply_symm_apply]⟩
    · rintro ⟨z, ⟨u, huI, hux, rfl | ⟨v, p, q, he, rfl⟩⟩, rfl⟩
      exacts [⟨R.toNameEquiv u, ⟨u, huI, rfl⟩, by simp [hux], Or.inl rfl⟩,
        ⟨R.toNameEquiv u, ⟨u, huI, rfl⟩, by simp [hux], Or.inr ⟨R.toNameEquiv v, p, q,
          (mem_actGraph_edges_iff R G).mpr (by simpa using he), by simp⟩⟩]

theorem psNbhdScheme_dom_def (Sigma : Type*) (x : ℤ) :
    (psNbhdScheme Sigma).dom x = psNbhdDom Sigma x := by rfl
@[simp, grind =] theorem mem_psNbhdScheme_dom_iff {Sigma : Type*} {x : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} :
    G ∈ (psNbhdScheme Sigma).dom x ↔ G ∈ psNbhdDom Sigma x := by rfl
theorem psNbhdScheme_nbhd_def (Sigma : Type*) (x : ℤ) :
    (psNbhdScheme Sigma).nbhd x = psNbhdPos x := by rfl
@[simp, grind =] theorem psNbhdScheme_nbhd_apply {Sigma : Type*} (x : ℤ)
    (G : CausalGraph ℤ Port2 Sigma) : (psNbhdScheme Sigma).nbhd x G = psNbhdPos x G := by rfl

private def psNbhdExamplePortGraph : PortGraph (Name ℤ) Port2 ParticleState where
  internal := {⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩}
  border := {⟨1, 1⟩, ⟨1, 7⟩}
  edges := {(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), (⟨⟨1, 3⟩, .l⟩, ⟨⟨1, 2⟩, .r⟩),
    (⟨⟨1, 3⟩, .r⟩, ⟨⟨1, 4⟩, .l⟩), (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩),
    (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), (⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩)}
  state u :=
    if u = ⟨1, 3⟩ ∨ u = ⟨1, 4⟩ ∨ u = ⟨1, 5⟩ then some (false, false)
    else if u = ⟨1, 2⟩ then some (false, true)
    else if u = ⟨1, 6⟩ then some (true, false) else none

private lemma isCausalGraph_psNbhdExamplePortGraph :
    IsCausalGraph psNbhdExamplePortGraph := by
  have hstep : ∀ u v, psNbhdExamplePortGraph.toDigraph.Adj u v →
      u.pos % 2 ≠ 0 ∧ v.pos % 2 = 0 := fun u v h ↦ by
    rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at h
    rcases h with ⟨_, _, h | h | h | h | h | h⟩ <;> cases h <;> decide
  have hacyc : psNbhdExamplePortGraph.toDigraph.IsAcyclic := fun u hu ↦ by
    rcases TransGen.head'_iff.mp hu with ⟨b, hub, _⟩
    rcases TransGen.tail'_iff.mp hu with ⟨c, _, hcu⟩
    exact (hstep u b hub).1 (hstep c u hcu).2
  have hcf : psNbhdExamplePortGraph.toDigraph.IsChainFinite :=
    (isChainFinite_iff_no_infinite_walk hacyc).mpr
      ⟨fun ⟨f, hf⟩ ↦ (hstep _ _ (hf 1)).1 (hstep _ _ (hf 0)).2,
       fun ⟨f, hf⟩ ↦ (hstep _ _ (hf 0)).1 (hstep _ _ (hf 1)).2⟩
  refine { state_none := fun u hu ↦ by
             simp only [psNbhdExamplePortGraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
             split_ifs <;> tauto
           disjoint_internal_border := Set.disjoint_left.mpr fun u hu hB ↦ by
             rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [psNbhdExamplePortGraph] at hB
           edges_mem_verts := fun e he ↦ by
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
               simp [PortGraph.verts_def, psNbhdExamplePortGraph]
           edges_not_both_border := fun e he ↦ by
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [psNbhdExamplePortGraph]
           border_attached := fun u hu ↦ by
             rcases hu with rfl | rfl
             · exact ⟨(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), by simp [psNbhdExamplePortGraph], Or.inl rfl⟩
             · exact ⟨(⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩), by simp [psNbhdExamplePortGraph], Or.inl rfl⟩
           port_saturated := fun e₁ he₁ e₂ he₂ ↦ by
             rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
               rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
           acyclic := hacyc, unique_pos := fun u hu v hv hp ↦ ?_, chainFinite := hcf }
  simp only [PortGraph.verts_def, psNbhdExamplePortGraph, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    rcases hv with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    first | rfl | simp at hp

/-- Example 3.4 concrete graph (`figs/Neighbourhood_1.png`) on positions `1` through `7`, with
internal vertices `{1.2, 1.3, 1.4, 1.5, 1.6}`, border `{1.1, 1.7}`, and states `1.2 ↦ (0, 1)`,
`1.6 ↦ (1, 0)`, and `1.3, 1.4, 1.5 ↦ (0, 0)`. -/
def psNbhdExampleGraph : CausalGraph ℤ Port2 ParticleState :=
  ⟨psNbhdExamplePortGraph, isCausalGraph_psNbhdExamplePortGraph⟩

@[simp, grind =] theorem psNbhdExampleGraph_internal :
    psNbhdExampleGraph.internal = {⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩} := by
  rw [CausalGraph.internal_def]; rfl
@[simp, grind =] theorem psNbhdExampleGraph_border :
    psNbhdExampleGraph.border = {⟨1, 1⟩, ⟨1, 7⟩} := by
  rw [CausalGraph.border_def]; rfl
@[simp, grind =] theorem psNbhdExampleGraph_edges : psNbhdExampleGraph.edges =
    {(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), (⟨⟨1, 3⟩, .l⟩, ⟨⟨1, 2⟩, .r⟩),
     (⟨⟨1, 3⟩, .r⟩, ⟨⟨1, 4⟩, .l⟩), (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩),
     (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), (⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩)} := by
  rw [CausalGraph.edges_def]; rfl
@[simp, grind =] theorem psNbhdExampleGraph_state_1_2 :
    psNbhdExampleGraph.state ⟨1, 2⟩ = some (false, true) := by
  exact (congrFun (CausalGraph.state_def psNbhdExampleGraph) ⟨1, 2⟩).trans
    (by simp [psNbhdExampleGraph, psNbhdExamplePortGraph])
@[simp, grind =] theorem psNbhdExampleGraph_state_1_3 :
    psNbhdExampleGraph.state ⟨1, 3⟩ = some (false, false) := by
  exact (congrFun (CausalGraph.state_def psNbhdExampleGraph) ⟨1, 3⟩).trans
    (by simp [psNbhdExampleGraph, psNbhdExamplePortGraph])
@[simp, grind =] theorem psNbhdExampleGraph_state_1_4 :
    psNbhdExampleGraph.state ⟨1, 4⟩ = some (false, false) := by
  exact (congrFun (CausalGraph.state_def psNbhdExampleGraph) ⟨1, 4⟩).trans
    (by simp [psNbhdExampleGraph, psNbhdExamplePortGraph])
@[simp, grind =] theorem psNbhdExampleGraph_state_1_5 :
    psNbhdExampleGraph.state ⟨1, 5⟩ = some (false, false) := by
  exact (congrFun (CausalGraph.state_def psNbhdExampleGraph) ⟨1, 5⟩).trans
    (by simp [psNbhdExampleGraph, psNbhdExamplePortGraph])
@[simp, grind =] theorem psNbhdExampleGraph_state_1_6 :
    psNbhdExampleGraph.state ⟨1, 6⟩ = some (true, false) := by
  exact (congrFun (CausalGraph.state_def psNbhdExampleGraph) ⟨1, 6⟩).trans
    (by simp [psNbhdExampleGraph, psNbhdExamplePortGraph])

/-- Example 3.4's `psNbhdExampleGraph` belongs to `psClosedFamily ParticleState`. -/
theorem psNbhdExampleGraph_mem_psClosedFamily :
    psNbhdExampleGraph ∈ psClosedFamily ParticleState := by
  let σ₀ : ℤ → ParticleState := fun k ↦
    if k = 1 then (false, true) else if k = 5 then (true, false) else (false, false)
  let e1 : ℤ ≃ ℤ := ⟨(· + 1), (· - 1), fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
  let R : Renaming ℤ := ⟨e1, fun _ ↦ 1⟩
  have hmk : ∀ t x, R.toNameEquiv ⟨t, x⟩ = ⟨t + 1, x + 1⟩ := fun t x ↦ by ext <;> simp [R, e1]
  have hsymm : ∀ t y, R.toNameEquiv.symm ⟨t, y⟩ = ⟨t - 1, y - 1⟩ := fun t y ↦ by
    rw [Equiv.symm_apply_eq]; ext <;> simp [R, e1]
  have hmem : (R.actGraph (alternatingLineGraph σ₀)).inducePos {2, 3, 4, 5, 6} ∈
      psClosedFamily ParticleState :=
    (isClosedFamily_psClosedFamily ParticleState).le_mem
      ((isClosedFamily_psClosedFamily ParticleState).renaming_mem
        (alternatingLineGraph_mem_psClosedFamily σ₀) R) (CausalGraph.inducePos_le _ _)
  suffices hEq :
      psNbhdExampleGraph = (R.actGraph (alternatingLineGraph σ₀)).inducePos {2, 3, 4, 5, 6} from
    hEq ▸ hmem
  have hRI : (R.actGraph (alternatingLineGraph σ₀)).internal ∩ Name.liftPos {2, 3, 4, 5, 6} =
      psNbhdExampleGraph.internal := by
    ext ⟨t, x⟩
    simp only [Renaming.actGraph_internal, alternatingLineGraph_internal, Set.mem_inter_iff,
      Set.mem_image, Set.mem_ofPred, Name.mem_liftPos_iff, psNbhdExampleGraph_internal,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨⟨_, k⟩, rfl, hRk⟩, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [hmk, zero_add, Name.mk.injEq] at hRk
      rcases hRk with ⟨rfl, rfl⟩
      have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases h with h | h | h | h | h <;> cases h
      · exact ⟨⟨⟨0, 1⟩, rfl, by simp [hmk]⟩, by simp⟩
      · exact ⟨⟨⟨0, 2⟩, rfl, by simp [hmk]⟩, by simp⟩
      · exact ⟨⟨⟨0, 3⟩, rfl, by simp [hmk]⟩, by simp⟩
      · exact ⟨⟨⟨0, 4⟩, rfl, by simp [hmk]⟩, by simp⟩
      · exact ⟨⟨⟨0, 5⟩, rfl, by simp [hmk]⟩, by simp⟩
  refine causalGraph_ext_of_internal_edges (by rw [CausalGraph.inducePos_internal, hRI]) ?_
    fun u hu ↦ ?_
  · rw [CausalGraph.inducePos_edges, hRI]; ext e
    simp only [Renaming.actGraph_edges, alternatingLineGraph_edges, Set.mem_image, Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rw [psNbhdExampleGraph_edges]; rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨(⟨⟨0, 0⟩, .r⟩, ⟨⟨0, 1⟩, .l⟩), ⟨0, rfl⟩, by simp [hmk]⟩,
          by simp [psNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 2⟩, .l⟩, ⟨⟨0, 1⟩, .r⟩), ⟨1, rfl⟩, by simp [hmk]⟩,
          by simp [psNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 2⟩, .r⟩, ⟨⟨0, 3⟩, .l⟩), ⟨2, rfl⟩, by simp [hmk]⟩,
          by simp [psNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 4⟩, .l⟩, ⟨⟨0, 3⟩, .r⟩), ⟨3, rfl⟩, by simp [hmk]⟩,
          by simp [psNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 4⟩, .r⟩, ⟨⟨0, 5⟩, .l⟩), ⟨4, rfl⟩, by simp [hmk]⟩,
          by simp [psNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 6⟩, .l⟩, ⟨⟨0, 5⟩, .r⟩), ⟨5, rfl⟩, by simp [hmk]⟩,
          by simp [psNbhdExampleGraph_internal]⟩
    · rintro ⟨⟨e₀, ⟨k, hk⟩, rfl⟩, htouch⟩
      have hk_range : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
        by_cases hkE : Even k <;>
          simp only [hkE, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hk <;>
          subst hk <;>
          simp only [Prod.map_apply, PortRef.mapEquiv_apply, hmk, zero_add,
            psNbhdExampleGraph_internal, Set.mem_insert_iff, Set.mem_singleton_iff] at htouch <;>
          (rcases htouch with (h | h | h | h | h) | (h | h | h | h | h) <;>
            (have hp := congrArg Name.pos h; dsimp at hp; omega))
      rcases hk_range with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp at hk; subst hk; simp [hmk, psNbhdExampleGraph_edges])
  · have hu' : u ∈ (R.actGraph (alternatingLineGraph σ₀)).internal ∩ Name.liftPos {2, 3, 4, 5, 6} :=
      hRI.symm ▸ hu
    rw [CausalGraph.inducePos_state_of_mem _ _ hu'.1 (Name.mem_liftPos_iff.mp hu'.2),
      Renaming.actGraph_state]
    rw [psNbhdExampleGraph_internal] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [hsymm, σ₀]

/-- On Example 3.4's `psNbhdExampleGraph`, position `3` lies in
`(psNbhdScheme ParticleState).dom 3`. -/
theorem psNbhdExampleGraph_mem_psNbhdScheme_dom :
    psNbhdExampleGraph ∈ (psNbhdScheme ParticleState).dom 3 := by
  refine ⟨psNbhdExampleGraph_mem_psClosedFamily, ⟨1, 3⟩, ⟨1, 2⟩, ⟨1, 4⟩, ?_, rfl,
    by simp, by simp, by rw [psNbhdExampleGraph_edges]; simp,
    by rw [psNbhdExampleGraph_edges]; simp⟩
  rw [CausalGraph.mem_past_iff, psNbhdExampleGraph_internal]
  simp only [CausalGraph.adj_iff, psNbhdExampleGraph_edges, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨by simp, fun _ ⟨_, _, h⟩ ↦ ?_⟩
  rcases h with h | h | h | h | h | h <;> cases h

/-- Example 3.4: `(psNbhdScheme ParticleState).nbhd 3 psNbhdExampleGraph = {2, 3, 4}`. -/
theorem psNbhdScheme_psNbhdExampleGraph_three :
    (psNbhdScheme ParticleState).nbhd 3 psNbhdExampleGraph = {2, 3, 4} := by
  rw [psNbhdScheme_nbhd_apply, psNbhdPos_eq_triple (u := ⟨1, 3⟩) (v := ⟨1, 2⟩) (w := ⟨1, 4⟩)
    (by simp) rfl (by rw [psNbhdExampleGraph_edges]; simp)
    (by rw [psNbhdExampleGraph_edges]; simp)]
  ext z; simp; tauto

/-- Internal and border vertices of `psNbhdExampleGraph`'s disk at position `3`, matching
`figs/Neighbourhood_2.png`. -/
theorem psNbhdExampleGraph_disk_three :
    ((psNbhdScheme ParticleState).disk 3 psNbhdExampleGraph).internal =
        {⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩} ∧
      ((psNbhdScheme ParticleState).disk 3 psNbhdExampleGraph).border = {⟨1, 1⟩, ⟨1, 5⟩} := by
  rw [(psNbhdScheme ParticleState).disk_def, psNbhdScheme_psNbhdExampleGraph_three]
  have hI : (psNbhdExampleGraph.inducePos {2, 3, 4}).internal = {⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩} :=
    inducePos_internal_eq (fun u hu ↦ by
      rw [psNbhdExampleGraph_internal] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rintro u (rfl | rfl | rfl) <;> simp)
  refine ⟨hI, border_eq_pair _ _ _ (by simp [hI]) (by simp [hI])
    ⟨(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), by rw [CausalGraph.inducePos_edges,
      ← CausalGraph.inducePos_internal, hI, psNbhdExampleGraph_edges]; simp, Or.inl rfl⟩
    ⟨(⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩), by rw [CausalGraph.inducePos_edges,
      ← CausalGraph.inducePos_internal, hI, psNbhdExampleGraph_edges]; simp, Or.inl rfl⟩
    fun e he ↦ ?_⟩
  rw [CausalGraph.inducePos_edges, ← CausalGraph.inducePos_internal, hI,
    psNbhdExampleGraph_edges] at he
  rcases he.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at he ⊢

/-- Position `3` belongs to the interior of `psNbhdExampleGraph`'s neighbourhood `{2, 3, 4}`
(Ex. 3.4). -/
theorem psNbhdExampleGraph_three_mem_interior :
    (3 : ℤ) ∈ psNbhdExampleGraph.interior
      ((psNbhdScheme ParticleState).nbhd 3 psNbhdExampleGraph) := by
  rw [psNbhdScheme_psNbhdExampleGraph_three, psNbhdExampleGraph.mem_interior_iff]
  refine ⟨by simp, fun y hy ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ (psNbhdExampleGraph.inducePos {3}).verts, u.pos = y :=
    let ⟨t, ht⟩ := Name.mem_posSet_iff.mp hy; ⟨⟨t, y⟩, ht, rfl⟩
  rw [(psNbhdExampleGraph.inducePos {3}).mem_verts_iff, CausalGraph.inducePos_internal,
    CausalGraph.inducePos_border, psNbhdExampleGraph_internal, psNbhdExampleGraph_edges] at hu
  rcases hu with ⟨h, hp⟩ | ⟨_, _, h, ht1, hEq⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Name.mem_liftPos_iff] at hp ⊢
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hEq with rfl | rfl <;>
      simp [Name.mem_liftPos_iff] at ht1 ⊢

/-- Positions `2` and `4` belong to the boundary of `psNbhdExampleGraph`'s neighbourhood `{2, 3, 4}`
(Ex. 3.4). -/
theorem psNbhdExampleGraph_two_four_mem_boundary :
    (2 : ℤ) ∈ psNbhdExampleGraph.boundary
        ((psNbhdScheme ParticleState).nbhd 3 psNbhdExampleGraph) ∧
      (4 : ℤ) ∈ psNbhdExampleGraph.boundary
        ((psNbhdScheme ParticleState).nbhd 3 psNbhdExampleGraph) := by
  have hnot (y : ℤ) (u : Name ℤ) (huB : u ∈ (psNbhdExampleGraph.inducePos {y}).border)
      (hyu : u.pos ∉ ({2, 3, 4} : Set ℤ)) : y ∉ psNbhdExampleGraph.interior {2, 3, 4} := fun h ↦
    hyu ((psNbhdExampleGraph.mem_interior_iff.mp h).2
      (Name.pos_mem_posSet ((psNbhdExampleGraph.inducePos {y}).mem_verts_iff.mpr (Or.inr huB))))
  rw [psNbhdScheme_psNbhdExampleGraph_three, psNbhdExampleGraph.mem_boundary_iff,
    psNbhdExampleGraph.mem_boundary_iff]
  refine ⟨⟨Or.inl rfl, hnot 2 ⟨1, 1⟩ ?_ (by simp)⟩,
    ⟨Or.inr (Or.inr rfl), hnot 4 ⟨1, 5⟩ ?_ (by simp)⟩⟩ <;>
    rw [CausalGraph.mem_border_iff, CausalGraph.inducePos_internal, CausalGraph.inducePos_edges,
      psNbhdExampleGraph_internal, psNbhdExampleGraph_edges]
  · exact ⟨fun h ↦ by simp [Name.mem_liftPos_iff] at h,
      (⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), by simp, Or.inl rfl⟩
  · exact ⟨fun h ↦ by simp [Name.mem_liftPos_iff] at h,
      (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩), by simp, Or.inl rfl⟩

/-! ### 2. Two-Port Disk-Update Builder and Particle-System Local Rule (Example 3.7) -/

private lemma flipPastVertex_eq_of_eq {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u₁ v₁ w₁ u₂ v₂ w₂ : Name X} (hu₁ : u₁ ∈ G.internal) (hv₁ : v₁ ∈ G.internal)
    (hw₁ : w₁ ∈ G.internal) (hl₁ : (⟨u₁, .l⟩, ⟨v₁, .r⟩) ∈ G.edges)
    (hr₁ : (⟨u₁, .r⟩, ⟨w₁, .l⟩) ∈ G.edges) (hu₂ : u₂ ∈ G.internal) (hv₂ : v₂ ∈ G.internal)
    (hw₂ : w₂ ∈ G.internal) (hl₂ : (⟨u₂, .l⟩, ⟨v₂, .r⟩) ∈ G.edges)
    (hr₂ : (⟨u₂, .r⟩, ⟨w₂, .l⟩) ∈ G.edges) {su₁ sv₁ sw₁ su₂ sv₂ sw₂ : Sigma}
    (heu : u₁ = u₂) (hev : v₁ = v₂) (hew : w₁ = w₂) (hesu : su₁ = su₂) (hesv : sv₁ = sv₂)
    (hesw : sw₁ = sw₂) : flipPastVertex G hu₁ hv₁ hw₁ hl₁ hr₁ su₁ sv₁ sw₁ =
      flipPastVertex G hu₂ hv₂ hw₂ hl₂ hr₂ su₂ sv₂ sw₂ := by subst heu hev hew hesu hesv hesw; rfl

private noncomputable def twoPortDiskAct {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) (x : ℤ)
    (D : CausalGraph ℤ Port2 Sigma) : CausalGraph ℤ Port2 Sigma :=
  @dite _ (D ∈ psNbhdDom Sigma x) (Classical.propDecidable _)
    (fun h ↦ let hw := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2))
      let huI := (D.mem_past_iff.mp hw.1).1
      let out := upd (Classical.choose (psClosedFamily_state_isSome h.1 huI))
        (Classical.choose (psClosedFamily_state_isSome h.1 hw.2.2.1))
        (Classical.choose (psClosedFamily_state_isSome h.1 hw.2.2.2.1))
      flipPastVertex D huI hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2 out.1 out.2.1 out.2.2)
    (fun _ ↦ D)

private lemma twoPortDiskAct_eq_flipPastVertex {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) {x : ℤ}
    {D : CausalGraph ℤ Port2 Sigma} (hD : D ∈ psClosedFamily Sigma) {u v w : Name ℤ}
    (huP : u ∈ D.past) (hux : u.pos = x) (hv : v ∈ D.internal) (hw : w ∈ D.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ D.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ D.edges)
    {su sv sw : Sigma} (hsu : D.state u = some su) (hsv : D.state v = some sv)
    (hsw : D.state w = some sw) :
    twoPortDiskAct upd x D = flipPastVertex D (D.mem_past_iff.mp huP).1 hv hw hel her
      (upd su sv sw).1 (upd su sv sw).2.1 (upd su sv sw).2.2 := by
  have hdom : D ∈ psNbhdDom Sigma x := ⟨hD, u, v, w, huP, hux, hv, hw, hel, her⟩
  rw [twoPortDiskAct, dite_eq_left hdom]
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hdom.2))
  have hu₀I := (D.mem_past_iff.mp hs.1).1; have huI := (D.mem_past_iff.mp huP).1
  obtain ⟨heu, hev, hew⟩ := witness_unique hu₀I hs.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 huI hux hel her
  have hst {a b : Name ℤ} {s : Sigma} (ha : a ∈ D.internal) (hb : a = b)
      (hs' : D.state b = some s) : Classical.choose (psClosedFamily_state_isSome hD ha) = s :=
    Option.some.inj ((Classical.choose_spec (psClosedFamily_state_isSome hD ha)).symm.trans
      (hb ▸ hs'))
  refine flipPastVertex_eq_of_eq D hu₀I hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    huI hv hw hel her heu hev hew ?_ ?_ ?_ <;>
    simp only [hst hu₀I heu hsu, hst hs.2.2.1 hev hsv, hst hs.2.2.2.1 hew hsw]

private lemma flipPastVertex_inducePos_nbhd {Sigma : Type*}
    {G : CausalGraph ℤ Port2 Sigma} {x : ℤ} {u v w : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    let huI := (G.mem_past_iff.mp huP).1; let D := G.inducePos (psNbhdPos x G)
    have hdata := disk_data_of_twoPort huP hux hv hw hel her
    (flipPastVertex G huI hv hw hel her su' sv' sw').inducePos (psNbhdPos x G) =
        flipPastVertex D (D.mem_past_iff.mp hdata.2.2.1).1 hdata.2.2.2.1 hdata.2.2.2.2.1
          hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2 su' sv' sw' ∧
      (flipPastVertex G huI hv hw hel her su' sv' sw').inducePos (psNbhdPos x G)ᶜ =
        G.inducePos (psNbhdPos x G)ᶜ := by
  intro huI D hdata; rcases hdata with ⟨hnbhd, hDI, huDP, hvD, hwD, helD, herD⟩
  let G' := flipPastVertex G huI hv hw hel her su' sv' sw'
  let D' := flipPastVertex D (D.mem_past_iff.mp huDP).1 hvD hwD helD herD su' sv' sw'
  have huL : (⟨u.time + 1, u.pos⟩ : Name ℤ) ∈ Name.liftPos (psNbhdPos x G) :=
    Name.mem_liftPos_iff.mpr (hnbhd ▸ hux ▸ Or.inl rfl)
  have hI_disk : (G'.inducePos (psNbhdPos x G)).internal = D'.internal := by
    rw [CausalGraph.inducePos_internal]; dsimp only [G', D']
    rw [flipPastVertex_internal, flipPastVertex_internal, Set.insert_inter_of_mem huL,
      ← Set.inter_sdiff_right_comm, ← G.inducePos_internal, hDI]
  have htouch {e} (he : e ∈ G.edges) (hne : e ∉ ({(⟨u, .l⟩, ⟨v, .r⟩),
      (⟨u, .r⟩, ⟨w, .l⟩)} : Set (PortName ℤ Port2 × PortName ℤ Port2))) :
      (e.1.vertex ∈ D'.internal ∨ e.2.vertex ∈ D'.internal) ↔
        (e.1.vertex ∈ D.internal ∨ e.2.vertex ∈ D.internal) := by
    have hz {z} (hzV : z ∈ G.verts) (hn : z ≠ u) : z ∈ D'.internal ↔ z ∈ D.internal := by
      have hn' : z ≠ ⟨u.time + 1, u.pos⟩ := fun h ↦ nextTime_not_mem_verts huI (h ▸ hzV)
      dsimp only [D']; rw [flipPastVertex_internal, hDI]; simp [hn, hn']
    have hV := G.edges_mem_verts he
    rw [hz hV.1 fun h ↦ hne (edge_eq_of_twoPort_out G hel her he (Or.inl h)),
      hz hV.2 fun h ↦ hne (edge_eq_of_twoPort_out G hel her he (Or.inr h))]
  refine ⟨causalGraph_ext_of_internal_edges hI_disk ?_ fun z hz ↦ ?_, ?_⟩
  · rw [CausalGraph.inducePos_edges, ← G'.inducePos_internal, hI_disk]; dsimp only [G', D']
    rw [flipPastVertex_edges, flipPastVertex_edges]; dsimp only [D]
    rw [G.inducePos_edges, ← G.inducePos_internal]
    ext e; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | ⟨he, hne⟩, ht⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl),
        Or.inr (Or.inr ⟨⟨he, (htouch he hne).mp ht⟩, hne⟩)]
    · rintro (rfl | rfl | ⟨⟨he, ht⟩, hne⟩)
      · exact ⟨Or.inl rfl, Or.inr (by simp [flipPastVertex_internal])⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (by simp [flipPastVertex_internal])⟩
      · exact ⟨Or.inr (Or.inr ⟨he, hne⟩), (htouch he hne).mpr ht⟩
  · have hz' := G'.inducePos_internal _ ▸ hz
    rw [G'.inducePos_state_of_mem _ hz'.1 (Name.mem_liftPos_iff.mp hz'.2), hI_disk] at *
    dsimp only [G', D'] at hz ⊢; rw [flipPastVertex_state, flipPastVertex_state]
    rw [flipPastVertex_internal, hDI] at hz
    rcases hz with rfl | ⟨rfl | rfl | rfl, hzu⟩ <;> first | exact absurd rfl hzu | simp
  · have hIc : (G'.inducePos (psNbhdPos x G)ᶜ).internal =
        (G.inducePos (psNbhdPos x G)ᶜ).internal := by
      ext z; simp only [CausalGraph.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff,
        Set.mem_compl_iff, G', flipPastVertex_internal, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, hnbhd]
      exact ⟨fun ⟨h, hS⟩ ↦ ⟨h.elim (fun e ↦ (hS (e ▸ hux ▸ Or.inl rfl)).elim) (·.1), hS⟩,
        fun ⟨hI, hS⟩ ↦ ⟨Or.inr ⟨hI, fun h ↦ hS (h ▸ hux ▸ Or.inl rfl)⟩, hS⟩⟩
    have hno {z : Name ℤ} (hz : z ∈ (G.inducePos (psNbhdPos x G)ᶜ).internal) :
        z.pos ∉ ({x, v.pos, w.pos} : Set ℤ) :=
      hnbhd ▸ Name.mem_liftPos_iff.mp (G.inducePos_internal _ ▸ hz).2
    refine causalGraph_ext_of_internal_edges hIc ?_ fun z hz ↦ ?_
    · rw [CausalGraph.inducePos_edges, CausalGraph.inducePos_edges,
        ← G'.inducePos_internal, ← G.inducePos_internal, hIc, flipPastVertex_edges]
      have hvC : v ∉ (G.inducePos (psNbhdPos x G)ᶜ).internal := fun h ↦ hno h (by simp)
      have hwC : w ∉ (G.inducePos (psNbhdPos x G)ᶜ).internal := fun h ↦ hno h (by simp)
      have huC : u ∉ (G.inducePos (psNbhdPos x G)ᶜ).internal := fun h ↦ hno h (by simp [hux])
      have hu'C : (⟨u.time + 1, u.pos⟩ : Name ℤ) ∉ (G.inducePos (psNbhdPos x G)ᶜ).internal :=
        fun h ↦ hno h (by simp [hux])
      ext e; simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, fun ⟨he, ht⟩ ↦ ⟨Or.inr (Or.inr ⟨he, ?_⟩), ht⟩⟩
      · rintro ⟨rfl | rfl | ⟨he, _⟩, ht⟩
        exacts [(not_or_intro hvC hu'C ht).elim, (not_or_intro hwC hu'C ht).elim, ⟨he, ht⟩]
      · rintro (rfl | rfl)
        exacts [not_or_intro huC hvC ht, not_or_intro huC hwC ht]
    · have hzG := G.inducePos_internal _ ▸ (hIc ▸ hz); have hzG' := G'.inducePos_internal _ ▸ hz
      rw [G'.inducePos_state_of_mem _ hzG'.1 (Name.mem_liftPos_iff.mp hzG'.2),
        G.inducePos_state_of_mem _ hzG.1 (Name.mem_liftPos_iff.mp hzG.2)]
      dsimp only [G']; rw [flipPastVertex_state]
      have hne (a : Name ℤ) (ha : a.pos ∈ ({x, v.pos, w.pos} : Set ℤ)) : z ≠ a :=
        fun h ↦ hno (hIc ▸ hz) (h ▸ ha)
      simp [hne ⟨u.time + 1, u.pos⟩ (by simp [hux]), hne v (by simp), hne w (by simp),
        hne u (by simp [hux])]

private lemma twoPortDiskAct_disk_join_eq {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) {x : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} (hG : G ∈ psClosedFamily Sigma) {u v w : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    {su sv sw : Sigma} (hsu : G.state u = some su) (hsv : G.state v = some sv)
    (hsw : G.state w = some sw) :
    CausalGraph.Compatible (twoPortDiskAct upd x ((psNbhdScheme Sigma).disk x G))
        (G.inducePos ((psNbhdScheme Sigma).nbhd x G)ᶜ) ∧
      (twoPortDiskAct upd x ((psNbhdScheme Sigma).disk x G)).join
        (G.inducePos ((psNbhdScheme Sigma).nbhd x G)ᶜ) =
        flipPastVertex G (G.mem_past_iff.mp huP).1 hv hw hel her
          (upd su sv sw).1 (upd su sv sw).2.1 (upd su sv sw).2.2 := by
  have hDmem := (psNbhdScheme Sigma).disk_mem_family ⟨hG, u, v, w, huP, hux, hv, hw, hel, her⟩
  have hle := (psNbhdScheme Sigma).disk_le x G
  rw [NeighbourhoodScheme.disk_def, psNbhdScheme_nbhd_apply] at hDmem hle ⊢
  obtain ⟨_, _, huDP, hvD, hwD, helD, herD⟩ := disk_data_of_twoPort huP hux hv hw hel her
  rw [twoPortDiskAct_eq_flipPastVertex upd hDmem huDP hux hvD hwD helD herD
      ((CausalGraph.state_eq_of_le hle (CausalGraph.mem_past_iff.mp huDP).1).trans hsu)
      ((CausalGraph.state_eq_of_le hle hvD).trans hsv)
      ((CausalGraph.state_eq_of_le hle hwD).trans hsw)]
  have hsplit := flipPastVertex_inducePos_nbhd huP hux hv hw hel her
    (upd su sv sw).1 (upd su sv sw).2.1 (upd su sv sw).2.2
  dsimp only at hsplit; rw [← hsplit.2, ← hsplit.1]; exact CausalGraph.split_inducePos _ _

private lemma twoPortDiskAct_compat_mem {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) {x : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} (hG : G ∈ (psNbhdScheme Sigma).dom x) :
    CausalGraph.Compatible (twoPortDiskAct upd x ((psNbhdScheme Sigma).disk x G))
        (G.inducePos ((psNbhdScheme Sigma).nbhd x G)ᶜ) ∧
      (twoPortDiskAct upd x ((psNbhdScheme Sigma).disk x G)).join
        (G.inducePos ((psNbhdScheme Sigma).nbhd x G)ᶜ) ∈ psClosedFamily Sigma := by
  rcases hG with ⟨hGS, u, v, w, huP, hux, hv, hw, hel, her⟩
  obtain ⟨su, hsu⟩ := psClosedFamily_state_isSome hGS (G.mem_past_iff.mp huP).1
  obtain ⟨sv, hsv⟩ := psClosedFamily_state_isSome hGS hv
  obtain ⟨sw, hsw⟩ := psClosedFamily_state_isSome hGS hw
  obtain ⟨hcomp, heq⟩ := twoPortDiskAct_disk_join_eq upd hGS huP hux hv hw hel her hsu hsv hsw
  exact ⟨hcomp, heq ▸ flipPastVertex_mem_psClosedFamily hGS
    (G.mem_past_iff.mp huP).1 hv hw hel her _ _ _⟩

private lemma diskSet_witness {Sigma : Type*} {x : ℤ} {D : CausalGraph ℤ Port2 Sigma}
    (hD : D ∈ (psNbhdScheme Sigma).diskSet x) :
    D ∈ psClosedFamily Sigma ∧ ∃ (u v w : Name ℤ) (su sv sw : Sigma),
      u ∈ D.past ∧ u.pos = x ∧ v ∈ D.internal ∧ w ∈ D.internal ∧
      (⟨u, .l⟩, ⟨v, .r⟩) ∈ D.edges ∧ (⟨u, .r⟩, ⟨w, .l⟩) ∈ D.edges ∧
      D.state u = some su ∧ D.state v = some sv ∧ D.state w = some sw := by
  rw [NeighbourhoodScheme.mem_diskSet_iff] at hD; obtain ⟨G, hG, rfl⟩ := hD
  rcases (psNbhdScheme Sigma).disk_mem_dom hG with ⟨hDS, u, v, w, huP, hux, hv, hw, hel, her⟩
  obtain ⟨su, hsu⟩ := psClosedFamily_state_isSome hDS (CausalGraph.mem_past_iff.mp huP).1
  obtain ⟨sv, hsv⟩ := psClosedFamily_state_isSome hDS hv
  obtain ⟨sw, hsw⟩ := psClosedFamily_state_isSome hDS hw
  exact ⟨hDS, u, v, w, su, sv, sw, huP, hux, hv, hw, hel, her, hsu, hsv, hsw⟩

private lemma twoPortDiskAct_border {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) {x : ℤ}
    {D : CausalGraph ℤ Port2 Sigma} (hD : D ∈ (psNbhdScheme Sigma).diskSet x) :
    (twoPortDiskAct upd x D).border = D.border := by
  rcases diskSet_witness hD with ⟨hDS, u, v, w, su, sv, sw, huP, hux, hv, hw, hel, her,
    hsu, hsv, hsw⟩
  rw [twoPortDiskAct_eq_flipPastVertex upd hDS huP hux hv hw hel her hsu hsv hsw,
    flipPastVertex_border]

private lemma twoPortDiskAct_ren {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) {x : ℤ}
    {D : CausalGraph ℤ Port2 Sigma} (hD : D ∈ (psNbhdScheme Sigma).diskSet x) (R : Renaming ℤ) :
    twoPortDiskAct upd (R.posEquiv x) (R.actGraph D) = R.actGraph (twoPortDiskAct upd x D) := by
  rcases diskSet_witness hD with ⟨hDS, u, v, w, su, sv, sw, huP, hux, hv, hw, hel, her,
    hsu, hsv, hsw⟩
  rw [twoPortDiskAct_eq_flipPastVertex upd
      ((isClosedFamily_psClosedFamily Sigma).renaming_mem hDS R)
      (u := R.toNameEquiv u) (v := R.toNameEquiv v) (w := R.toNameEquiv w)
      (by rw [R.past_actGraph]; exact ⟨u, huP, rfl⟩) (by simp [hux])
      (by rw [R.actGraph_internal]; exact ⟨v, hv, rfl⟩)
      (by rw [R.actGraph_internal]; exact ⟨w, hw, rfl⟩)
      ((mem_actGraph_edges_iff R _).mpr (by simpa using hel))
      ((mem_actGraph_edges_iff R _).mpr (by simpa using her)) (su := su) (sv := sv) (sw := sw)
      (by simp [R.actGraph_state, hsu]) (by simp [R.actGraph_state, hsv])
      (by simp [R.actGraph_state, hsw]),
    twoPortDiskAct_eq_flipPastVertex upd hDS huP hux hv hw hel her hsu hsv hsw,
    actGraph_flipPastVertex]

/-- Reusable two-port local rule builder `twoPortLocalRule upd` on `psNbhdScheme Sigma`, replacing
every past vertex `u` whose left and right neighbours `v, w` are internal by `⟨u.time + 1, u.pos⟩`
with flipped incoming edges and updated states `(su', sv', sw') = upd su sv sw`. -/
noncomputable def twoPortLocalRule {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) : LocalRule (psNbhdScheme Sigma) :=
  LocalRule.ofDiskAction (N := psNbhdScheme Sigma) (twoPortDiskAct upd)
    (fun h ↦ (twoPortDiskAct_compat_mem upd h).1) (fun h ↦ (twoPortDiskAct_compat_mem upd h).2)
    (twoPortDiskAct_border upd) (twoPortDiskAct_ren upd)

/-- Direct global evaluation of `twoPortLocalRule upd x G` when `G ∈ psClosedFamily Sigma` has a
past vertex `u` at position `x` with internal neighbours `v` and `w` and states `su`, `sv`, `sw`.
-/
theorem twoPortLocalRule_apply_of_mem_dom {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma)
    {x : ℤ} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u v w : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    {su sv sw : Sigma}
    (hsu : G.state u = some su) (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    twoPortLocalRule upd x G =
      flipPastVertex G (G.mem_past_iff.mp huP).1 hv hw hel her
        (upd su sv sw).1 (upd su sv sw).2.1 (upd su sv sw).2.2 := by
  have hdom : G ∈ (psNbhdScheme Sigma).dom x := ⟨hG, u, v, w, huP, hux, hv, hw, hel, her⟩
  rw [(twoPortLocalRule upd).apply_of_mem_dom hdom, twoPortLocalRule,
    LocalRule.ofDiskAction_apply_of_mem_diskSet (twoPortDiskAct upd)
      (fun h ↦ (twoPortDiskAct_compat_mem upd h).1) (fun h ↦ (twoPortDiskAct_compat_mem upd h).2)
      (twoPortDiskAct_border upd) (twoPortDiskAct_ren upd)
      ((psNbhdScheme Sigma).disk_mem_diskSet hdom)]
  exact (twoPortDiskAct_disk_join_eq upd hG huP hux hv hw hel her hsu hsv hsw).2

/-- Every local rule constructed via `twoPortLocalRule` preserves internal spatial positions. -/
theorem twoPortLocalRule_preservesInternalPositions {Sigma : Type*}
    (upd : Sigma → Sigma → Sigma → Sigma × Sigma × Sigma) :
    (twoPortLocalRule upd).PreservesInternalPositions := by
  rw [LocalRule.preservesInternalPositions_def]; intro x G hG
  rcases diskSet_witness ((psNbhdScheme Sigma).disk_mem_diskSet hG) with
    ⟨hDS, u, v, w, su, sv, sw, huP, hux, hv, hw, hel, her, hsu, hsv, hsw⟩
  rw [twoPortLocalRule_apply_of_mem_dom upd hDS huP hux hv hw hel her hsu hsv hsw,
    flipPastVertex_internal]
  intro y hy; obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hy; rw [Name.mem_posSet_iff]
  exact if htu : (⟨t, y⟩ : Name ℤ) = u then ⟨u.time + 1, Or.inl (congrArg Name.pos htu ▸ rfl)⟩
    else ⟨t, Or.inr ⟨ht, htu⟩⟩

/-- Particle-system two-port step function matching Example 3.7 (`figs/Dynamic_ex1_{1,2}.tex`):
from `(su, sv, sw)`, creates state `(sw.1, sv.2)` at `(t + 1).x`, resets the right-mover bit of
`v`, and resets the left-mover bit of `w`. -/
def psStep (_su sv sw : ParticleState) : ParticleState × ParticleState × ParticleState :=
  ((sw.1, sv.2), (sv.1, false), (false, sw.2))
theorem psStep_def :
    psStep = fun _ sv sw ↦ ((sw.1, sv.2), (sv.1, false), (false, sw.2)) := by rfl
@[simp, grind =] theorem psStep_apply (su sv sw : ParticleState) :
    psStep su sv sw = ((sw.1, sv.2), (sv.1, false), (false, sw.2)) := by rfl

/-- Particle-system local rule `psLocalRule` of Example 3.7. -/
noncomputable def psLocalRule : LocalRule (psNbhdScheme ParticleState) := twoPortLocalRule psStep
theorem psLocalRule_def : psLocalRule = twoPortLocalRule psStep := by rfl

/-- `psLocalRule` preserves internal spatial positions. -/
theorem preservesInternalPositions_psLocalRule : psLocalRule.PreservesInternalPositions :=
  twoPortLocalRule_preservesInternalPositions psStep

private lemma psLocalRule_eq_flip {x : ℤ} {G : CausalGraph ℤ Port2 ParticleState}
    (hG : G ∈ psClosedFamily ParticleState) {u v w : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    {sv sw : ParticleState} (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    psLocalRule x G = flipPastVertex G (G.mem_past_iff.mp huP).1 hv hw hel her
      (sw.1, sv.2) (sv.1, false) (false, sw.2) := by
  obtain ⟨_, hsu⟩ := psClosedFamily_state_isSome hG (G.mem_past_iff.mp huP).1
  rw [psLocalRule_def, twoPortLocalRule_apply_of_mem_dom psStep hG huP hux hv hw hel her
    hsu hsv hsw]; rfl

/-- Explicit concrete disk update of `psLocalRule` matching Example 3.7
(`figs/Dynamic_ex1_{1,2}.tex`): moves `v`'s right-mover `i` and `w`'s left-mover `j` into
`⟨u.time + 1, x⟩`, clears those consumed slots on `v` and `w`, and flips the two edges. -/
theorem psLocalRule_apply_disk {x : ℤ} {G : CausalGraph ℤ Port2 ParticleState}
    (hG : G ∈ psClosedFamily ParticleState) {u v w : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    {su : ParticleState} {vl i j wr : Bool}
    (_hsu : G.state u = some su) (hsv : G.state v = some (vl, i))
    (hsw : G.state w = some (j, wr)) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    (psLocalRule x G).internal = insert u' (G.internal \ {u}) ∧
      (psLocalRule x G).border = G.border ∧
      (psLocalRule x G).edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨w, .l⟩, ⟨u', .r⟩)
        (G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)})) ∧
      (psLocalRule x G).state u' = some (j, i) ∧
      (psLocalRule x G).state v = some (vl, false) ∧
      (psLocalRule x G).state w = some (false, wr) := by
  have hu'notV := nextTime_not_mem_verts (G.mem_past_iff.mp huP).1
  have hvu' : v ≠ ⟨u.time + 1, u.pos⟩ := fun h ↦ hu'notV (h ▸ G.mem_verts_iff.mpr (Or.inl hv))
  have hwu' : w ≠ ⟨u.time + 1, u.pos⟩ := fun h ↦ hu'notV (h ▸ G.mem_verts_iff.mpr (Or.inl hw))
  rw [psLocalRule_eq_flip hG huP hux hv hw hel her hsv hsw]
  refine ⟨flipPastVertex_internal .., flipPastVertex_border .., flipPastVertex_edges .., ?_, ?_, ?_⟩
  · rw [flipPastVertex_state]; simp
  · rw [flipPastVertex_state]; simp [hvu']
  · rw [flipPastVertex_state]; simp [hwu', (psClosedFamily_out_neighbors_ne hG hel her).symm]

/-! ### 3. Bounded Line-Segment Constructors and Step Characterization Helpers -/

private lemma acyclic_and_chainFinite_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hr : ∀ v, r v ≤ 2) (hstep : ∀ u v, D.Adj u v → r u < r v) :
    D.IsAcyclic ∧ D.IsChainFinite := by
  have htr : ∀ {u v : V}, TransGen D.Adj u v → r u < r v := fun huv ↦ by
    induction huv with | single h => exact hstep _ _ h | tail _ h ih => exact ih.trans (hstep _ _ h)
  have hacyc : D.IsAcyclic := fun u hu ↦ Nat.lt_irrefl _ (htr hu)
  refine ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr ⟨?_, ?_⟩⟩ <;>
    · rintro ⟨f, hf⟩; have := hstep _ _ (hf 0); have := hstep _ _ (hf 1)
      have := hstep _ _ (hf 2); have := hr (f 3); have := hr (f 0)
      simp only [Nat.reduceAdd] at *; omega

section BoundedLine
variable {dir : ℤ → Bool} {σ : ℤ → ParticleState} {r : ℤ → ℕ} {off : ℤ → ℤ}
  {hrmax : ∀ x, r x ≤ 2}
  {hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k}

private def lineGraphOfDir (dir : ℤ → Bool) (σ : ℤ → ParticleState) (r : ℤ → ℕ)
    (hrmax : ∀ x, r x ≤ 2)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    CausalGraph ℤ Port2 ParticleState :=
  let P : PortGraph (Name ℤ) Port2 ParticleState :=
    { internal := {u | u.time = 0}, border := ∅
      edges := {e | ∃ k : ℤ, if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
        else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)}
      state := fun u ↦ if u.time = 0 then some (σ u.pos) else none }
  have hb := acyclic_and_chainFinite_of_rank (D := P.toDigraph) (fun u ↦ r u.pos)
    (fun u ↦ hrmax u.pos) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv; rcases huv with ⟨_, _, k, hk⟩
      have hk' := hdir k
      by_cases hd : dir k <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk hk' <;>
        cases hk <;> exact hk'
  ⟨P, { state_none := fun u hu ↦ by simpa [P] using hu
        disjoint_internal_border := by simp [P]
        edges_mem_verts := fun _ ⟨k, hk⟩ ↦ by
          split_ifs at hk <;> subst hk <;> simp [P, PortGraph.verts_def]
        edges_not_both_border := fun _ ⟨k, hk⟩ ↦ by split_ifs at hk <;> subst hk <;> simp [P]
        border_attached := fun _ hu ↦ hu.elim
        port_saturated := fun _ ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ ↦ by
          by_cases h₁ : dir k₁ <;> by_cases h₂ : dir k₂ <;>
            simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hk₁ hk₂ <;>
            subst hk₁ hk₂ <;> refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
          all_goals simp at h
          all_goals obtain rfl : k₁ = k₂ := by omega
          all_goals simp_all
        acyclic := hb.1
        unique_pos := fun u hu v hv hp ↦ by
          simp only [P, PortGraph.verts_def, Set.union_empty, Set.mem_ofPred_eq] at hu hv
          exact Name.ext (hu.trans hv.symm) hp
        chainFinite := hb.2 }⟩

private noncomputable def boundedLineGraph (a b : ℤ) (dir : ℤ → Bool) (σ : ℤ → ParticleState)
    (r : ℤ → ℕ) (off : ℤ → ℤ) (hrmax : ∀ x, r x ≤ 2)
    (hdir : ∀ k : ℤ, if dir k then r k < r (k + 1) else r (k + 1) < r k) :
    CausalGraph ℤ Port2 ParticleState :=
  ((⟨Equiv.refl ℤ, off⟩ : Renaming ℤ).actGraph
    (lineGraphOfDir dir σ r hrmax hdir)).inducePos {x | a ≤ x ∧ x ≤ b}

private lemma boundedLineGraph_mem_psClosedFamily (a b : ℤ) :
    boundedLineGraph a b dir σ r off hrmax hdir ∈ psClosedFamily ParticleState := by
  have hL : lineGraphOfDir dir σ r hrmax hdir ∈ psClosedFamily ParticleState := by
    refine infiniteLineGraphs_subset_psClosedFamily ParticleState
      (mem_infiniteLineGraphs_iff.mpr ((isStandardLineGraph_def _).mpr ?_))
    refine ⟨Renaming.refl ℤ, dir, σ,
      fun u ↦ by rw [Renaming.actGraph_refl, CausalGraph.internal_def]; rfl,
      by rw [Renaming.actGraph_refl]; exact CausalGraph.border_def _,
      fun x ↦ by rw [Renaming.actGraph_refl]; exact (congrFun (CausalGraph.state_def _)
        ⟨0, x⟩).trans (by simp [lineGraphOfDir]),
      by rw [Renaming.actGraph_refl]; exact CausalGraph.edges_def _⟩
  exact (isClosedFamily_psClosedFamily ParticleState).le_mem
    ((isClosedFamily_psClosedFamily ParticleState).renaming_mem hL _) (CausalGraph.inducePos_le _ _)

private lemma boundedLineGraph_internal (a b : ℤ) (u : Name ℤ) :
    u ∈ (boundedLineGraph a b dir σ r off hrmax hdir).internal ↔
      a ≤ u.pos ∧ u.pos ≤ b ∧ u = ⟨off u.pos, u.pos⟩ := by
  rw [boundedLineGraph, CausalGraph.inducePos_internal, Renaming.actGraph_internal,
    CausalGraph.internal_def]
  simp only [lineGraphOfDir, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq,
    Name.mem_liftPos_iff]
  refine ⟨fun ⟨⟨⟨t, k⟩, ht, hk⟩, ha, hb⟩ ↦ ?_,
    fun ⟨ha, hb, hu⟩ ↦ ⟨⟨⟨0, u.pos⟩, rfl, by rw [hu]; ext <;> simp⟩, ha, hb⟩⟩
  dsimp at ht; subst ht
  obtain rfl : k = u.pos := by simpa [Renaming.toNameEquiv_pos] using congrArg Name.pos hk
  exact ⟨ha, hb, hk.symm.trans (by ext <;> simp)⟩

private lemma boundedLineGraph_edges {a b : ℤ} (hab : a ≤ b)
    (e : PortName ℤ Port2 × PortName ℤ Port2) :
    e ∈ (boundedLineGraph a b dir σ r off hrmax hdir).edges ↔
      ∃ k : ℤ, a - 1 ≤ k ∧ k ≤ b ∧
        e = if dir k then (⟨⟨off k, k⟩, .r⟩, ⟨⟨off (k + 1), k + 1⟩, .l⟩)
            else (⟨⟨off (k + 1), k + 1⟩, .l⟩, ⟨⟨off k, k⟩, .r⟩) := by
  let R : Renaming ℤ := ⟨Equiv.refl ℤ, off⟩
  have hRs (t x : ℤ) : R.toNameEquiv.symm ⟨t, x⟩ = ⟨t - off x, x⟩ := by
    rw [Equiv.symm_apply_eq]; exact Name.ext (by simp [R]) (by simp [R])
  have hLe : ∀ e₀, e₀ ∈ (lineGraphOfDir dir σ r hrmax hdir).edges ↔
      ∃ k : ℤ, if dir k then e₀ = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
        else e₀ = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩) := fun _ ↦ by rw [CausalGraph.edges_def]; rfl
  rcases e with ⟨⟨u, p⟩, ⟨v, q⟩⟩
  rw [boundedLineGraph, CausalGraph.inducePos_edges, ← CausalGraph.inducePos_internal]
  change ((⟨u, p⟩, ⟨v, q⟩) ∈ (R.actGraph (lineGraphOfDir dir σ r hrmax hdir)).edges ∧
      (u ∈ (boundedLineGraph a b dir σ r off hrmax hdir).internal ∨
       v ∈ (boundedLineGraph a b dir σ r off hrmax hdir).internal)) ↔ _
  rw [mem_actGraph_edges_iff, boundedLineGraph_internal, boundedLineGraph_internal, hLe]
  refine ⟨fun ⟨⟨k, hk⟩, ht⟩ ↦ ?_, fun ⟨k, ha, hb, he⟩ ↦ ?_⟩
  · have hR {w : Name ℤ} {m : ℤ} (h : R.toNameEquiv.symm w = ⟨0, m⟩) : w = ⟨off m, m⟩ :=
      (R.toNameEquiv.symm_apply_eq.mp h).trans (Name.ext (by simp [R]) (by simp [R]))
    by_cases hd : dir k <;> simp only [hd, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq, PortRef.mk.injEq] at hk <;>
      rcases hk with ⟨⟨hu, rfl⟩, ⟨hv, rfl⟩⟩ <;>
      (obtain rfl := hR hu; obtain rfl := hR hv;
       rcases ht with h | h <;> (dsimp at h; exact ⟨k, by omega, by omega, by simp [hd]⟩))
  · have ht : (a ≤ k ∧ k ≤ b) ∨ (a ≤ k + 1 ∧ k + 1 ≤ b) :=
      if hk : a ≤ k then Or.inl ⟨hk, hb⟩ else Or.inr ⟨by omega, by omega⟩
    by_cases hd : dir k <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at he ⊢ <;>
      cases he <;> refine ⟨⟨k, by simp [hd, hRs]⟩, ?_⟩ <;>
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private lemma boundedLineGraph_state_of_mem {a b : ℤ} {u : Name ℤ}
    (hu : u ∈ (boundedLineGraph a b dir σ r off hrmax hdir).internal) :
    (boundedLineGraph a b dir σ r off hrmax hdir).state u = some (σ u.pos) := by
  let R : Renaming ℤ := ⟨Equiv.refl ℤ, off⟩
  have hRs : R.toNameEquiv.symm ⟨off u.pos, u.pos⟩ = ⟨0, u.pos⟩ := by
    rw [Equiv.symm_apply_eq]; exact Name.ext (by simp [R]) (by simp [R])
  have huL := CausalGraph.inducePos_internal _ _ ▸ hu
  rw [boundedLineGraph, CausalGraph.inducePos_state_of_mem _ _ huL.1
    (Name.mem_liftPos_iff.mp huL.2), R.actGraph_state,
    ((boundedLineGraph_internal a b u).mp hu).2.2, hRs]
  exact (congrFun (CausalGraph.state_def _) ⟨0, u.pos⟩).trans (by simp [lineGraphOfDir])
end BoundedLine

private lemma flipPastVertex_adj_of_mem_internal {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w z : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) {a : Name X} (hz : z ∈ G.internal) :
    (flipPastVertex G hu hv hw hel her su' sv' sw').Adj a z ↔ G.Adj a z ∧ a ≠ u := by
  have hne : z ≠ ⟨u.time + 1, u.pos⟩ :=
    fun h ↦ nextTime_not_mem_verts hu (h ▸ G.mem_verts_iff.mpr (Or.inl hz))
  rw [CausalGraph.adj_iff, flipPastVertex_edges]
  refine ⟨?_, fun ⟨hadj, hau⟩ ↦ let ⟨p, q, he⟩ := G.adj_iff.mp hadj
    ⟨p, q, Or.inr (Or.inr ⟨he, fun h ↦ h.elim (fun e ↦ hau (congrArg (·.1.vertex) e))
      (fun e ↦ hau (congrArg (·.1.vertex) e))⟩)⟩⟩
  rintro ⟨p, q, h | h | ⟨he, hneE⟩⟩
  exacts [absurd (congrArg (·.2.vertex) h) hne, absurd (congrArg (·.2.vertex) h) hne,
    ⟨G.adj_iff.mpr ⟨p, q, he⟩, fun hau ↦ hneE (edge_eq_of_twoPort_out G hel her he (Or.inl hau))⟩]

private lemma psLocalRule_step_char {x : ℤ} {G : CausalGraph ℤ Port2 ParticleState}
    (hG : G ∈ psClosedFamily ParticleState) {u v w u' : Name ℤ}
    (huP : u ∈ G.past) (hux : u.pos = x) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (hu' : u' = ⟨u.time + 1, u.pos⟩) {sv sw : ParticleState}
    (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    let G' := psLocalRule x G
    G ∈ (psNbhdScheme ParticleState).dom x ∧
      (psNbhdScheme ParticleState).nbhd x G = {x, v.pos, w.pos} ∧
      G'.internal = insert u' (G.internal \ {u}) ∧ G'.border = G.border ∧
      G'.edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨w, .l⟩, ⟨u', .r⟩)
        (G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)})) ∧
      (∀ z, G'.state z = if z = u' then some (sw.1, sv.2) else if z = v then some (sv.1, false)
        else if z = w then some (false, sw.2) else if z = u then none else G.state z) ∧
      (∀ z ∈ G.internal, ∀ a, G'.Adj a z ↔ G.Adj a z ∧ a ≠ u) := by
  have huI := (G.mem_past_iff.mp huP).1
  have happ := psLocalRule_eq_flip hG huP hux hv hw hel her hsv hsw; subst hu'
  exact ⟨⟨hG, u, v, w, huP, hux, hv, hw, hel, her⟩,
    by rw [psNbhdScheme_nbhd_apply, psNbhdPos_eq_triple huI hux hel her],
    by rw [happ, flipPastVertex_internal], by rw [happ, flipPastVertex_border],
    by rw [happ, flipPastVertex_edges], fun z ↦ by rw [happ, flipPastVertex_state],
    fun z hz a ↦ by rw [happ, flipPastVertex_adj_of_mem_internal G huI hv hw hel her _ _ _ hz]⟩

/-! ### 4. Concrete Sequences (Example 4.1) -/

private def psSeqDir (k : ℤ) : Bool :=
  if 1 ≤ k ∧ k ≤ 6 then (k = 3 ∨ k = 5 ∨ k = 6) else decide (Even k)
private def psSeqσ (k : ℤ) : ParticleState :=
  if k = 2 then (false, true) else if k = 6 then (true, false) else (false, false)
private def psSeqRank (x : ℤ) : ℕ :=
  if 2 ≤ x ∧ x ≤ 6 then (if x = 2 ∨ x = 6 then 1 else if x = 3 ∨ x = 5 then 0 else 2)
  else if Even x then 0 else 2
private def psSeqOff (x : ℤ) : ℤ := if x = 1 ∨ x = 7 then 2 else 1

private lemma psSeq_hrmax (x : ℤ) : psSeqRank x ≤ 2 := by dsimp [psSeqRank]; split_ifs <;> omega
private lemma psSeq_hdir (k : ℤ) :
    if psSeqDir k then psSeqRank k < psSeqRank (k + 1) else psSeqRank (k + 1) < psSeqRank k := by
  by_cases hk : 1 ≤ k ∧ k ≤ 6
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [psSeqDir, psSeqRank, show ¬ Even (7 : ℤ) by decide]
  · have hE1 : Even (k + 1) ↔ ¬ Even k := by rw [Int.even_iff, Int.even_iff]; omega
    by_cases hE : Even k <;> simp [psSeqDir, psSeqRank, hk, hE, hE1] <;> split_ifs <;> omega

/-- Initial causal graph `G` of Example 4.1 (`figs/PS_sequences_1.png`). -/
noncomputable def psSeqExampleGraph : CausalGraph ℤ Port2 ParticleState :=
  boundedLineGraph 2 6 psSeqDir psSeqσ psSeqRank psSeqOff psSeq_hrmax psSeq_hdir

/-- `psSeqExampleGraph` belongs to `psClosedFamily ParticleState`. -/
theorem psSeqExampleGraph_mem_psClosedFamily :
    psSeqExampleGraph ∈ psClosedFamily ParticleState := boundedLineGraph_mem_psClosedFamily 2 6

@[simp, grind =] theorem psSeqExampleGraph_internal :
    psSeqExampleGraph.internal = {⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩} := by
  ext u; rw [psSeqExampleGraph, boundedLineGraph_internal]
  refine ⟨fun ⟨_, _, hu⟩ ↦ ?_, by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [psSeqOff]⟩
  rcases (show u.pos = 2 ∨ u.pos = 3 ∨ u.pos = 4 ∨ u.pos = 5 ∨ u.pos = 6 by omega) with
    hx | hx | hx | hx | hx <;> rw [hx] at hu <;> simp [psSeqOff, hu]

@[simp, grind =] theorem psSeqExampleGraph_edges :
    psSeqExampleGraph.edges =
      {(⟨⟨1, 2⟩, .l⟩, ⟨⟨2, 1⟩, .r⟩), (⟨⟨1, 3⟩, .l⟩, ⟨⟨1, 2⟩, .r⟩),
       (⟨⟨1, 3⟩, .r⟩, ⟨⟨1, 4⟩, .l⟩), (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩),
       (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), (⟨⟨1, 6⟩, .r⟩, ⟨⟨2, 7⟩, .l⟩)} := by
  ext e; rw [psSeqExampleGraph, boundedLineGraph_edges (by decide)]; constructor
  · rintro ⟨k, ha, hb, rfl⟩
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [psSeqDir, psSeqOff]
  · intro h; rcases h with h | h | h | h | h | h <;>
      exact ⟨if e.1.port = .r then e.1.vertex.pos else e.1.vertex.pos - 1,
        by rw [h]; decide, by rw [h]; decide, by rw [h]; simp [psSeqDir, psSeqOff]⟩

@[simp, grind =] theorem psSeqExampleGraph_border :
    psSeqExampleGraph.border = {⟨2, 1⟩, ⟨2, 7⟩} := by
  refine border_eq_pair _ _ _ (by simp) (by simp)
    ⟨(⟨⟨1, 2⟩, .l⟩, ⟨⟨2, 1⟩, .r⟩), by rw [psSeqExampleGraph_edges]; simp, Or.inr rfl⟩
    ⟨(⟨⟨1, 6⟩, .r⟩, ⟨⟨2, 7⟩, .l⟩), by rw [psSeqExampleGraph_edges]; simp, Or.inr rfl⟩
    fun e he ↦ ?_
  rw [psSeqExampleGraph_edges] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

@[simp, grind =] theorem psSeqExampleGraph_state_apply (u : Name ℤ) :
    psSeqExampleGraph.state u =
      if u = ⟨1, 2⟩ then some (false, true)
      else if u = ⟨1, 6⟩ then some (true, false)
      else if u = ⟨1, 3⟩ ∨ u = ⟨1, 4⟩ ∨ u = ⟨1, 5⟩ then some (false, false) else none := by
  by_cases hI : u ∈ psSeqExampleGraph.internal
  · rw [psSeqExampleGraph, boundedLineGraph_state_of_mem hI]
    rw [psSeqExampleGraph_internal] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> simp [psSeqσ]
  · rw [CausalGraph.state_eq_none _ hI]; rw [psSeqExampleGraph_internal] at hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hI; simp [hI]

private lemma psSeq_adj_elim {a z : Name ℤ} (ha : psSeqExampleGraph.Adj a z) :
    z ≠ ⟨1, 3⟩ ∧ z ≠ ⟨1, 5⟩ ∧ (z = ⟨1, 6⟩ → a = ⟨1, 5⟩) ∧
      (z = ⟨1, 4⟩ → a = ⟨1, 3⟩ ∨ a = ⟨1, 5⟩) := by
  obtain ⟨_, _, he⟩ := psSeqExampleGraph.adj_iff.mp ha; rw [psSeqExampleGraph_edges] at he
  rcases he with h | h | h | h | h | h <;> cases h <;> simp

private lemma psSeq_steps :
    let G2 := actSeq psLocalRule [5, 3] psSeqExampleGraph
    psSeqExampleGraph ∈ (psNbhdScheme ParticleState).dom 3 ∧
      actSeq psLocalRule [3] psSeqExampleGraph ∈ (psNbhdScheme ParticleState).dom 5 ∧
      G2.internal = {⟨1, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨2, 5⟩, ⟨1, 6⟩} ∧
      G2.border = {⟨2, 1⟩, ⟨2, 7⟩} ∧ ⟨1, 6⟩ ∈ G2.past ∧ ⟨1, 4⟩ ∈ G2.past ∧
      (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩) ∈ G2.edges ∧ (⟨⟨1, 4⟩, .r⟩, ⟨⟨2, 5⟩, .l⟩) ∈ G2.edges ∧
      (⟨⟨1, 6⟩, .r⟩, ⟨⟨2, 7⟩, .l⟩) ∈ G2.edges ∧
      G2.state ⟨1, 2⟩ = some (false, false) ∧ G2.state ⟨2, 3⟩ = some (false, true) ∧
      G2.state ⟨1, 4⟩ = some (false, false) ∧ G2.state ⟨2, 5⟩ = some (true, false) ∧
      G2.state ⟨1, 6⟩ = some (false, false) := by
  have h3P : ⟨1, 3⟩ ∈ psSeqExampleGraph.past :=
    psSeqExampleGraph.mem_past_iff.mpr ⟨by simp, fun a ha ↦ (psSeq_adj_elim ha).1 rfl⟩
  obtain ⟨hdom3, _, hI3, hB3, hE3, hS3, hAdj3⟩ := psLocalRule_step_char
    psSeqExampleGraph_mem_psClosedFamily h3P rfl (v := ⟨1, 2⟩) (w := ⟨1, 4⟩) (u' := ⟨2, 3⟩)
    (by simp) (by simp) (by rw [psSeqExampleGraph_edges]; simp)
    (by rw [psSeqExampleGraph_edges]; simp) rfl (by simp; rfl) (by simp; rfl)
  rw [← actSeq_singleton] at hI3 hB3 hE3 hS3 hAdj3
  have h5P : ⟨1, 5⟩ ∈ (actSeq psLocalRule [3] psSeqExampleGraph).past := by
    rw [CausalGraph.mem_past_iff, hI3]
    exact ⟨by simp, fun a ha ↦ (psSeq_adj_elim ((hAdj3 ⟨1, 5⟩ (by simp) a).mp ha).1).2.1 rfl⟩
  obtain ⟨hdom5, _, hI5, hB5, hE5, hS5, hAdj5⟩ := psLocalRule_step_char
    (actSeq_mem psLocalRule [3] psSeqExampleGraph_mem_psClosedFamily) h5P rfl (v := ⟨1, 4⟩)
    (w := ⟨1, 6⟩) (u' := ⟨2, 5⟩) (by rw [hI3]; simp) (by rw [hI3]; simp) (by rw [hE3]; simp)
    (by rw [hE3]; simp) rfl (by rw [hS3]; simp; rfl) (by rw [hS3]; simp; rfl)
  rw [← actSeq_cons] at hI5 hB5 hE5 hS5 hAdj5
  have hI_eq : (actSeq psLocalRule [5, 3] psSeqExampleGraph).internal =
      {⟨1, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨2, 5⟩, ⟨1, 6⟩} := by
    rw [hI5, hI3, psSeqExampleGraph_internal]; ext u
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro (rfl | rfl | rfl | rfl | rfl) <;> simp⟩
    rintro (rfl | ⟨rfl | ⟨rfl | rfl | rfl | rfl | rfl, h3⟩, h5⟩) <;>
      first | (simp; done) | exact absurd rfl h3 | exact absurd rfl h5
  refine ⟨hdom3, hdom5, hI_eq, by rw [hB5, hB3, psSeqExampleGraph_border], ?_, ?_,
    by rw [hE5, hE3]; simp, by rw [hE5]; simp, by rw [hE5, hE3]; simp, by rw [hS5, hS3]; simp,
    by rw [hS5, hS3]; simp, by rw [hS5]; simp, by rw [hS5]; simp, by rw [hS5]; simp⟩
  · rw [CausalGraph.mem_past_iff, hI_eq]; refine ⟨by simp, fun a ha ↦ ?_⟩
    rw [hAdj5 ⟨1, 6⟩ (by rw [hI3]; simp), hAdj3 ⟨1, 6⟩ (by simp)] at ha
    exact ha.2 ((psSeq_adj_elim ha.1.1).2.2.1 rfl)
  · rw [CausalGraph.mem_past_iff, hI_eq]; refine ⟨by simp, fun a ha ↦ ?_⟩
    rw [hAdj5 ⟨1, 4⟩ (by rw [hI3]; simp), hAdj3 ⟨1, 4⟩ (by simp)] at ha
    exact ((psSeq_adj_elim ha.1.1).2.2.2 rfl).elim ha.1.2 ha.2

/-- Example 4.1: `[5, 3]` is valid on `psSeqExampleGraph`. -/
theorem validSeq_psSeqExampleGraph_five_three :
    ValidSeq (psNbhdScheme ParticleState) psLocalRule psSeqExampleGraph [5, 3] :=
  validSeq_cons_iff.mpr ⟨validSeq_singleton_iff.mpr psSeq_steps.1, psSeq_steps.2.1⟩

/-- Explicit states, internal vertices, and border of `A_{53} G` (`actSeq psLocalRule [5, 3] G`)
matching `figs/PS_sequences_3.png`. -/
theorem actSeq_psSeqExampleGraph_five_three :
    let G2 := actSeq psLocalRule [5, 3] psSeqExampleGraph
    G2.internal = {⟨1, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨2, 5⟩, ⟨1, 6⟩} ∧
      G2.border = {⟨2, 1⟩, ⟨2, 7⟩} ∧ ⟨1, 6⟩ ∈ G2.past ∧
      G2.state ⟨1, 2⟩ = some (false, false) ∧ G2.state ⟨2, 3⟩ = some (false, true) ∧
      G2.state ⟨1, 4⟩ = some (false, false) ∧ G2.state ⟨2, 5⟩ = some (true, false) ∧
      G2.state ⟨1, 6⟩ = some (false, false) := by
  rcases psSeq_steps with ⟨_, _, hI, hB, h6, _, _, _, _, hS⟩; exact ⟨hI, hB, h6, hS⟩

/-- Example 4.1: `[4, 5, 3]` is valid on `psSeqExampleGraph`. -/
theorem validSeq_psSeqExampleGraph_four_five_three :
    ValidSeq (psNbhdScheme ParticleState) psLocalRule psSeqExampleGraph [4, 5, 3] :=
  validSeq_cons_iff.mpr ⟨validSeq_psSeqExampleGraph_five_three,
    ⟨actSeq_mem psLocalRule [5, 3] psSeqExampleGraph_mem_psClosedFamily,
     ⟨1, 4⟩, ⟨2, 3⟩, ⟨2, 5⟩, psSeq_steps.2.2.2.2.2.1, rfl,
     by rw [psSeq_steps.2.2.1]; simp, by rw [psSeq_steps.2.2.1]; simp,
     psSeq_steps.2.2.2.2.2.2.1, psSeq_steps.2.2.2.2.2.2.2.1⟩⟩

/-- Example 4.1: `[6, 5, 3]` is invalid on `psSeqExampleGraph`, even though `⟨1, 6⟩` is past in
`A_{53} G`, because its right neighbour `⟨2, 7⟩` lies in `psSeqExampleGraph.border`. -/
theorem not_validSeq_psSeqExampleGraph_six_five_three :
    ¬ ValidSeq (psNbhdScheme ParticleState) psLocalRule psSeqExampleGraph [6, 5, 3] := by
  intro hval; set G2 := actSeq psLocalRule [5, 3] psSeqExampleGraph
  rcases (validSeq_cons_iff.mp hval).2 with ⟨_, u, _, w, huP, hux, _, hwI, _, her⟩
  have hu : u = ⟨1, 6⟩ := G2.unique_pos
    (G2.mem_verts_iff.mpr (Or.inl (G2.mem_past_iff.mp huP).1))
    (G2.mem_verts_iff.mpr (Or.inl (G2.mem_past_iff.mp psSeq_steps.2.2.2.2.1).1)) hux
  have hw : w = ⟨2, 7⟩ := congrArg PortRef.vertex
    ((G2.port_saturated (show (⟨⟨1, 6⟩, .r⟩, ⟨w, .l⟩) ∈ G2.edges from hu ▸ her)
      psSeq_steps.2.2.2.2.2.2.2.2.1).2.mp rfl)
  exact G2.not_mem_border_of_mem_internal (hw ▸ hwI) (psSeq_steps.2.2.2.1 ▸ Or.inr rfl)

/-! ### 5. Sequential Neighbourhood and `*`-Locality Examples (Examples 5.1 & 5.2) -/

private def psOmDir (k : ℤ) : Bool :=
  if 0 ≤ k ∧ k ≤ 9 then (k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 7 ∨ k = 9) else decide (Odd k)
private def psOmσ (k : ℤ) : ParticleState :=
  if k = 4 then (false, true) else if k = 7 then (true, false) else (false, false)
private def psOmRank (x : ℤ) : ℕ :=
  if 1 ≤ x ∧ x ≤ 9 then (if x = 2 ∨ x = 4 then 1 else if x = 3 ∨ x = 6 ∨ x = 8 then 2 else 0)
  else if Odd x then 0 else 2
private def psOmOff (x : ℤ) : ℤ := if x = 0 ∨ x = 3 ∨ x = 10 then 2 else 1

private lemma psOm_hrmax (x : ℤ) : psOmRank x ≤ 2 := by dsimp [psOmRank]; split_ifs <;> omega
private lemma psOm_hdir (k : ℤ) :
    if psOmDir k then psOmRank k < psOmRank (k + 1) else psOmRank (k + 1) < psOmRank k := by
  by_cases hk : 0 ≤ k ∧ k ≤ 9
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [psOmDir, psOmRank, show ¬ Odd (10 : ℤ) by decide]
  · have hO1 : Odd (k + 1) ↔ ¬ Odd k := by rw [Int.odd_iff, Int.odd_iff]; omega
    by_cases hO : Odd k <;> simp [psOmDir, psOmRank, hk, hO, hO1] <;> split_ifs <;> omega

/-- Initial causal graph `G` of Examples 5.1 and 5.2 (`figs/omega_neighbourhood_1.png`). -/
noncomputable def psOmegaExampleGraph : CausalGraph ℤ Port2 ParticleState :=
  boundedLineGraph 1 9 psOmDir psOmσ psOmRank psOmOff psOm_hrmax psOm_hdir

/-- `psOmegaExampleGraph` belongs to `psClosedFamily ParticleState`. -/
theorem psOmegaExampleGraph_mem_psClosedFamily :
    psOmegaExampleGraph ∈ psClosedFamily ParticleState := boundedLineGraph_mem_psClosedFamily 1 9

@[simp, grind =] theorem psOmegaExampleGraph_internal :
    psOmegaExampleGraph.internal =
      {⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨1, 7⟩, ⟨1, 8⟩, ⟨1, 9⟩} := by
  ext u; rw [psOmegaExampleGraph, boundedLineGraph_internal]
  refine ⟨fun ⟨_, _, hu⟩ ↦ ?_,
    by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [psOmOff]⟩
  rcases (show u.pos = 1 ∨ u.pos = 2 ∨ u.pos = 3 ∨ u.pos = 4 ∨ u.pos = 5 ∨ u.pos = 6 ∨
      u.pos = 7 ∨ u.pos = 8 ∨ u.pos = 9 by omega) with
    hx | hx | hx | hx | hx | hx | hx | hx | hx <;> rw [hx] at hu <;> simp [psOmOff, hu]

@[simp, grind =] theorem psOmegaExampleGraph_edges :
    psOmegaExampleGraph.edges =
      {(⟨⟨1, 1⟩, .l⟩, ⟨⟨2, 0⟩, .r⟩), (⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩),
       (⟨⟨1, 2⟩, .r⟩, ⟨⟨2, 3⟩, .l⟩), (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩),
       (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩), (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩),
       (⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩), (⟨⟨1, 7⟩, .r⟩, ⟨⟨1, 8⟩, .l⟩),
       (⟨⟨1, 9⟩, .l⟩, ⟨⟨1, 8⟩, .r⟩), (⟨⟨1, 9⟩, .r⟩, ⟨⟨2, 10⟩, .l⟩)} := by
  ext e; rw [psOmegaExampleGraph, boundedLineGraph_edges (by decide)]; constructor
  · rintro ⟨k, ha, hb, rfl⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [psOmDir, psOmOff]
  · intro h; rcases h with h | h | h | h | h | h | h | h | h | h <;>
      exact ⟨if e.1.port = .r then e.1.vertex.pos else e.1.vertex.pos - 1,
        by rw [h]; decide, by rw [h]; decide, by rw [h]; simp [psOmDir, psOmOff]⟩

@[simp, grind =] theorem psOmegaExampleGraph_border :
    psOmegaExampleGraph.border = {⟨2, 0⟩, ⟨2, 10⟩} := by
  refine border_eq_pair _ _ _ (by simp) (by simp)
    ⟨(⟨⟨1, 1⟩, .l⟩, ⟨⟨2, 0⟩, .r⟩), by rw [psOmegaExampleGraph_edges]; simp, Or.inr rfl⟩
    ⟨(⟨⟨1, 9⟩, .r⟩, ⟨⟨2, 10⟩, .l⟩), by rw [psOmegaExampleGraph_edges]; simp, Or.inr rfl⟩
    fun e he ↦ ?_
  rw [psOmegaExampleGraph_edges] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

@[simp, grind =] theorem psOmegaExampleGraph_state_apply (u : Name ℤ) :
    psOmegaExampleGraph.state u =
      if u = ⟨1, 4⟩ then some (false, true)
      else if u = ⟨1, 7⟩ then some (true, false)
      else if u = ⟨1, 1⟩ ∨ u = ⟨1, 2⟩ ∨ u = ⟨2, 3⟩ ∨ u = ⟨1, 5⟩ ∨ u = ⟨1, 6⟩ ∨
          u = ⟨1, 8⟩ ∨ u = ⟨1, 9⟩ then some (false, false)
      else none := by
  by_cases hI : u ∈ psOmegaExampleGraph.internal
  · rw [psOmegaExampleGraph, boundedLineGraph_state_of_mem hI]
    rw [psOmegaExampleGraph_internal] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [psOmσ]
  · rw [CausalGraph.state_eq_none _ hI]; rw [psOmegaExampleGraph_internal] at hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hI; simp [hI]

private lemma psOm_adj_elim {a z : Name ℤ} (ha : psOmegaExampleGraph.Adj a z) :
    z ≠ ⟨1, 5⟩ ∧ z ≠ ⟨1, 7⟩ ∧ (z = ⟨1, 4⟩ → a = ⟨1, 5⟩) ∧
      (z = ⟨1, 6⟩ → a = ⟨1, 5⟩ ∨ a = ⟨1, 7⟩) := by
  obtain ⟨_, _, he⟩ := psOmegaExampleGraph.adj_iff.mp ha; rw [psOmegaExampleGraph_edges] at he
  rcases he with h | h | h | h | h | h | h | h | h | h <;> cases h <;> simp

private lemma psOm_steps :
    let G4 := actSeq psLocalRule [6, 7, 4, 5] psOmegaExampleGraph
    ValidSeq (psNbhdScheme ParticleState) psLocalRule psOmegaExampleGraph [6, 7, 4, 5] ∧
      seqNbhd (psNbhdScheme ParticleState) psLocalRule psOmegaExampleGraph [6, 7, 4, 5] =
        {3, 4, 5, 6, 7, 8} ∧
      G4.internal = {⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨1, 8⟩, ⟨1, 9⟩} ∧
      G4.state ⟨2, 6⟩ = some (false, true) ∧ G4.state ⟨2, 3⟩ = some (false, false) ∧
      G4.state ⟨2, 4⟩ = some (false, false) ∧ G4.state ⟨2, 5⟩ = some (false, false) ∧
      G4.state ⟨2, 7⟩ = some (false, false) ∧ G4.state ⟨1, 8⟩ = some (false, false) := by
  have h5P : ⟨1, 5⟩ ∈ psOmegaExampleGraph.past :=
    psOmegaExampleGraph.mem_past_iff.mpr ⟨by simp, fun a ha ↦ (psOm_adj_elim ha).1 rfl⟩
  obtain ⟨hdom5, hnb5, hI5, _, hE5, hS5, hAdj5⟩ := psLocalRule_step_char
    psOmegaExampleGraph_mem_psClosedFamily h5P rfl (v := ⟨1, 4⟩) (w := ⟨1, 6⟩) (u' := ⟨2, 5⟩)
    (by simp) (by simp) (by rw [psOmegaExampleGraph_edges]; simp)
    (by rw [psOmegaExampleGraph_edges]; simp) rfl (by simp; rfl) (by simp; rfl)
  rw [← actSeq_singleton] at hI5 hE5 hS5 hAdj5
  have h4P : ⟨1, 4⟩ ∈ (actSeq psLocalRule [5] psOmegaExampleGraph).past := by
    rw [CausalGraph.mem_past_iff, hI5]; refine ⟨by simp, fun a ha ↦ ?_⟩
    rw [hAdj5 ⟨1, 4⟩ (by simp)] at ha; exact ha.2 ((psOm_adj_elim ha.1).2.2.1 rfl)
  obtain ⟨hdom4, hnb4, hI4, _, hE4, hS4, hAdj4⟩ := psLocalRule_step_char
    (actSeq_mem psLocalRule [5] psOmegaExampleGraph_mem_psClosedFamily) h4P rfl (v := ⟨2, 3⟩)
    (w := ⟨2, 5⟩) (u' := ⟨2, 4⟩) (by rw [hI5]; simp) (by rw [hI5]; simp)
    (by rw [hE5]; simp [psOmegaExampleGraph_edges]) (by rw [hE5]; simp) rfl
    (by rw [hS5]; simp; rfl) (by rw [hS5]; simp; rfl)
  rw [← actSeq_cons] at hI4 hE4 hS4 hAdj4
  have h7P : ⟨1, 7⟩ ∈ (actSeq psLocalRule [4, 5] psOmegaExampleGraph).past := by
    rw [CausalGraph.mem_past_iff, hI4, hI5]; refine ⟨by simp, fun a ha ↦ ?_⟩
    rw [hAdj4 ⟨1, 7⟩ (by rw [hI5]; simp), hAdj5 ⟨1, 7⟩ (by simp)] at ha
    exact (psOm_adj_elim ha.1.1).2.1 rfl
  obtain ⟨hdom7, hnb7, hI7, _, hE7, hS7, hAdj7⟩ := psLocalRule_step_char
    (actSeq_mem psLocalRule [4, 5] psOmegaExampleGraph_mem_psClosedFamily) h7P rfl (v := ⟨1, 6⟩)
    (w := ⟨1, 8⟩) (u' := ⟨2, 7⟩) (by rw [hI4, hI5]; simp) (by rw [hI4, hI5]; simp)
    (by rw [hE4, hE5]; simp [psOmegaExampleGraph_edges])
    (by rw [hE4, hE5]; simp [psOmegaExampleGraph_edges]) rfl
    (by rw [hS4, hS5]; simp; rfl) (by rw [hS4, hS5]; simp; rfl)
  rw [← actSeq_cons] at hI7 hE7 hS7 hAdj7
  have h6P : ⟨1, 6⟩ ∈ (actSeq psLocalRule [7, 4, 5] psOmegaExampleGraph).past := by
    rw [CausalGraph.mem_past_iff, hI7, hI4, hI5]; refine ⟨by simp, fun a ha ↦ ?_⟩
    rw [hAdj7 ⟨1, 6⟩ (by rw [hI4, hI5]; simp), hAdj4 ⟨1, 6⟩ (by rw [hI5]; simp),
      hAdj5 ⟨1, 6⟩ (by simp)] at ha
    exact ((psOm_adj_elim ha.1.1.1).2.2.2 rfl).elim ha.1.1.2 ha.2
  obtain ⟨hdom6, hnb6, hI6, _, _, hS6, _⟩ := psLocalRule_step_char
    (actSeq_mem psLocalRule [7, 4, 5] psOmegaExampleGraph_mem_psClosedFamily) h6P rfl (v := ⟨2, 5⟩)
    (w := ⟨2, 7⟩) (u' := ⟨2, 6⟩) (by rw [hI7, hI4, hI5]; simp) (by rw [hI7]; simp)
    (by rw [hE7, hE4, hE5]; simp) (by rw [hE7]; simp) rfl
    (by rw [hS7, hS4]; simp; rfl) (by rw [hS7]; simp; rfl)
  rw [← actSeq_cons] at hI6 hS6
  refine ⟨validSeq_cons_iff.mpr ⟨validSeq_cons_iff.mpr ⟨validSeq_cons_iff.mpr
      ⟨validSeq_singleton_iff.mpr hdom5, hdom4⟩, hdom7⟩, hdom6⟩, ?_, ?_,
    by rw [hS6]; simp, by rw [hS6, hS7, hS4]; simp, by rw [hS6, hS7, hS4]; simp,
    by rw [hS6]; simp, by rw [hS6]; simp, by rw [hS6, hS7]; simp⟩
  · rw [seqNbhd_cons, seqNbhd_cons, seqNbhd_cons, seqNbhd_singleton, hnb5, hnb4, hnb7, hnb6]
    ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · rw [hI6, hI7, hI4, hI5, psOmegaExampleGraph_internal]; ext u
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp⟩
    rintro (rfl | ⟨rfl | ⟨rfl | ⟨rfl | ⟨h, h5⟩, h4⟩, h7⟩, h6⟩) <;>
      try rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (simp; done)
      | exact absurd rfl h5
      | exact absurd rfl h4
      | exact absurd rfl h7
      | exact absurd rfl h6

/-- Example 5.1: `[6, 7, 4, 5]` is valid on `psOmegaExampleGraph`. -/
theorem validSeq_psOmegaExampleGraph_6745 :
    ValidSeq (psNbhdScheme ParticleState) psLocalRule psOmegaExampleGraph [6, 7, 4, 5] :=
  psOm_steps.1

/-- Example 5.1 (`figs/omega_neighbourhood_2.png`): the sequential neighbourhood of `[6, 7, 4, 5]`
on `psOmegaExampleGraph` is `{3, 4, 5, 6, 7, 8}`. -/
theorem seqNbhd_psOmegaExampleGraph_6745 :
    seqNbhd (psNbhdScheme ParticleState) psLocalRule psOmegaExampleGraph [6, 7, 4, 5] =
      {3, 4, 5, 6, 7, 8} := psOm_steps.2.1

/-- Internal and border vertices of the sequential disk `seqDisk` of `[6, 7, 4, 5]` on
`psOmegaExampleGraph`, matching `figs/omega_neighbourhood_2.png` and `figs/star-locality_1.png`. -/
theorem psOmegaExampleGraph_seqDisk_6745 :
    let D := (psNbhdScheme ParticleState).seqDisk psLocalRule psOmegaExampleGraph [6, 7, 4, 5]
    D.internal = {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨1, 7⟩, ⟨1, 8⟩} ∧
      D.border = {⟨1, 2⟩, ⟨1, 9⟩} := by
  dsimp only; rw [NeighbourhoodScheme.seqDisk_def, seqNbhd_psOmegaExampleGraph_6745]
  have hI : (psOmegaExampleGraph.inducePos {3, 4, 5, 6, 7, 8}).internal =
      {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨1, 7⟩, ⟨1, 8⟩} :=
    inducePos_internal_eq (fun u hu ↦ by
      rw [psOmegaExampleGraph_internal] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rintro u (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  refine ⟨hI, border_eq_pair _ _ _ (by simp [hI]) (by simp [hI])
    ⟨(⟨⟨1, 2⟩, .r⟩, ⟨⟨2, 3⟩, .l⟩), by rw [CausalGraph.inducePos_edges,
      ← CausalGraph.inducePos_internal, hI, psOmegaExampleGraph_edges]; simp, Or.inl rfl⟩
    ⟨(⟨⟨1, 9⟩, .l⟩, ⟨⟨1, 8⟩, .r⟩), by rw [CausalGraph.inducePos_edges,
      ← CausalGraph.inducePos_internal, hI, psOmegaExampleGraph_edges]; simp, Or.inl rfl⟩
    fun e he ↦ ?_⟩
  rw [CausalGraph.inducePos_edges, ← CausalGraph.inducePos_internal, hI,
    psOmegaExampleGraph_edges] at he
  rcases he.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at he ⊢

/-- Example 5.2 (`figs/star-locality_2.png`): explicit $*$-locality decomposition of
`actSeq psLocalRule [6, 7, 4, 5] psOmegaExampleGraph` over the sequential disk on
`{3, 4, 5, 6, 7, 8}` and its complement context. Under `psLocalRule` of Example 3.7, `2.6`
receives `(false, true)` from `1.4` via `2.5`, while `1.7`'s initial state `(true, false)` is
consumed when `1.7` updates to `2.7`. -/
theorem psOmegaExampleGraph_starLocal_6745 :
    let D := (psNbhdScheme ParticleState).seqDisk psLocalRule psOmegaExampleGraph [6, 7, 4, 5]
    let C := psOmegaExampleGraph.inducePos ({3, 4, 5, 6, 7, 8} : Set ℤ)ᶜ
    CausalGraph.Compatible (actSeq psLocalRule [6, 7, 4, 5] D) C ∧
      actSeq psLocalRule [6, 7, 4, 5] psOmegaExampleGraph =
        (actSeq psLocalRule [6, 7, 4, 5] D).join C ∧
      (actSeq psLocalRule [6, 7, 4, 5] D).internal =
        {⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨1, 8⟩} ∧
      (actSeq psLocalRule [6, 7, 4, 5] D).border = {⟨1, 2⟩, ⟨1, 9⟩} ∧
      (actSeq psLocalRule [6, 7, 4, 5] D).state ⟨2, 6⟩ = some (false, true) ∧
      (∀ u ∈ (actSeq psLocalRule [6, 7, 4, 5] D).internal, u ≠ ⟨2, 6⟩ →
        (actSeq psLocalRule [6, 7, 4, 5] D).state u = some (false, false)) := by
  have hloc := (isOmegaLocal_def _ _ _).mp ((isStarLocal_def _ _).mp
    (isStarLocal (isClosedFamily_psClosedFamily ParticleState) psLocalRule) [6, 7, 4, 5])
    psOmegaExampleGraph_mem_psClosedFamily validSeq_psOmegaExampleGraph_6745
  rw [seqNbhd_psOmegaExampleGraph_6745] at hloc; rcases hloc with ⟨hcomp, heq⟩
  set D := (psNbhdScheme ParticleState).seqDisk psLocalRule psOmegaExampleGraph [6, 7, 4, 5]
  have hpos : Name.posSet (actSeq psLocalRule [6, 7, 4, 5] D).internal ⊆ {3, 4, 5, 6, 7, 8} := by
    rw [← seqNbhd_psOmegaExampleGraph_6745, ← posSet_internal_seqDisk
      (isClosedFamily_psClosedFamily ParticleState) psLocalRule
      psOmegaExampleGraph_mem_psClosedFamily validSeq_psOmegaExampleGraph_6745]
    exact posSet_internal_actSeq_seqDisk_subset (isClosedFamily_psClosedFamily ParticleState)
      psLocalRule psOmegaExampleGraph_mem_psClosedFamily rfl
  have hI_act : (actSeq psLocalRule [6, 7, 4, 5] D).internal =
      {⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 5⟩, ⟨2, 6⟩, ⟨2, 7⟩, ⟨1, 8⟩} := by
    ext u; refine ⟨fun huD ↦ ?_, fun huS ↦ ?_⟩
    · have hp := hpos (Name.pos_mem_posSet huD)
      have hF := CausalGraph.internal_subset_of_le (heq ▸ CausalGraph.le_join_left hcomp) huD
      rw [psOm_steps.2.2.1] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hp ⊢
    · have hF : u ∈ (actSeq psLocalRule [6, 7, 4, 5] psOmegaExampleGraph).internal := by
        rw [psOm_steps.2.2.1]; rcases huS with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [heq, CausalGraph.join_internal hcomp] at hF
      exact hF.resolve_right fun huC ↦ by
        rw [CausalGraph.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff] at huC
        rcases huS with rfl | rfl | rfl | rfl | rfl | rfl <;> exact huC.2 (by simp)
  have hB_act : (actSeq psLocalRule [6, 7, 4, 5] D).border = {⟨1, 2⟩, ⟨1, 9⟩} :=
    (border_actSeq_eq (isClosedFamily_psClosedFamily ParticleState)
      preservesInternalPositions_psLocalRule [6, 7, 4, 5]
      ((psNbhdScheme ParticleState).seqDisk_mem_family (isClosedFamily_psClosedFamily ParticleState)
        psLocalRule psOmegaExampleGraph_mem_psClosedFamily [6, 7, 4, 5])).trans
      psOmegaExampleGraph_seqDisk_6745.2
  have hst {u} (hu : u ∈ (actSeq psLocalRule [6, 7, 4, 5] D).internal) :
      (actSeq psLocalRule [6, 7, 4, 5] D).state u =
        (actSeq psLocalRule [6, 7, 4, 5] psOmegaExampleGraph).state u := by
    rw [← CausalGraph.join_state_left hcomp hu, ← heq]
  refine ⟨hcomp, heq, hI_act, hB_act, (hst (by rw [hI_act]; simp)).trans psOm_steps.2.2.2.1,
    fun u huD hne ↦ (hst huD).trans ?_⟩
  rw [hI_act] at huD; rcases huD with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [psOm_steps.2.2.2.2.1, psOm_steps.2.2.2.2.2.1, psOm_steps.2.2.2.2.2.2.1,
    absurd rfl hne, psOm_steps.2.2.2.2.2.2.2.1, psOm_steps.2.2.2.2.2.2.2.2]

end Papers.arxiv_2609_25188
