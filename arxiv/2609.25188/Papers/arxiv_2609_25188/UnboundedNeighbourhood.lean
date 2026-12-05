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
public import Papers.arxiv_2609_25188.LocalRules

/-!
# Unbounded Extensive Neighbourhood Scheme on the Particle-System Closed Family

This module formalizes Example 3.6 ("An extensive unbounded neighbourhood") from Section 3.2 of
Pablo Arrighi, Marin Costes, and Luidnel Maignan, *Causal graph rewriting* (`arXiv:2609.25188v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25188.unboundedNbhdDom`,
  `Papers.arxiv_2609_25188.unboundedNbhdPos`,
  `Papers.arxiv_2609_25188.unboundedNbhdScheme`
- `Papers.arxiv_2609_25188.infiniteNbhdExampleGraph`,
  `Papers.arxiv_2609_25188.infiniteNbhdExampleGraph_mem_psClosedFamily`,
  `Papers.arxiv_2609_25188.unboundedNbhdScheme_nbhd_five_infiniteNbhdExampleGraph`,
  `Papers.arxiv_2609_25188.unboundedNbhdScheme_disk_five_internal`,
  `Papers.arxiv_2609_25188.unboundedNbhdScheme_disk_five_border`
- `Papers.arxiv_2609_25188.directedRayLineGraph`,
  `Papers.arxiv_2609_25188.unboundedNbhdScheme_unbounded`

## Source correspondence

- `main.tex`, Example 3.6 (`\label{ex:infinite neighbourhood}`,
  lines 1512–1537), `figs/infinite_neighbourhood_0.png`, `figs/infinite_neighbourhood.png`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

private lemma state_mk_apply {X Pi Sigma : Type*} (P : PortGraph (Name X) Pi Sigma)
    (hP : IsCausalGraph P) (u : Name X) :
    CausalGraph.state ⟨P, hP⟩ u = P.state u :=
  congrFun (CausalGraph.state_def ⟨P, hP⟩) u

private lemma toNameEquiv_mk {X : Type*} (R : Renaming X) (t : ℤ) (x : X) :
    R.toNameEquiv ⟨t, x⟩ = ⟨t + R.timeOffset x, R.posEquiv x⟩ := by ext <;> simp

private lemma toNameEquiv_symm_mk {X : Type*} (R : Renaming X) (t : ℤ) (y : X) :
    R.toNameEquiv.symm ⟨t, y⟩ = ⟨t - R.timeOffset (R.posEquiv.symm y), R.posEquiv.symm y⟩ := by
  rw [Equiv.symm_apply_eq]; ext <;> simp

private lemma mapEquiv_portRef_mk {V W Pi : Type*} (e : V ≃ W) (v : V) (p : Pi) :
    PortRef.mapEquiv e ⟨v, p⟩ = ⟨e v, p⟩ := PortRef.mapEquiv_apply e ⟨v, p⟩

/-! ### 1. Unbounded Forward-Reachability Neighbourhood Scheme on `psClosedFamily` -/

private def internalAdj {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma)
    (a b : Name X) : Prop :=
  a ∈ G.internal ∧ b ∈ G.internal ∧ G.Adj a b

/-- Domain of `unboundedNbhdScheme`: graphs in `psClosedFamily Sigma` having a past vertex at
spatial position `x`. -/
def unboundedNbhdDom (Sigma : Type*) (x : ℤ) : Set (CausalGraph ℤ Port2 Sigma) :=
  {G | G ∈ psClosedFamily Sigma ∧ x ∈ Name.posSet G.past}

/-- Unapplied definitional expansion of `unboundedNbhdDom`. -/
theorem unboundedNbhdDom_def (Sigma : Type*) (x : ℤ) :
    unboundedNbhdDom Sigma x = {G | G ∈ psClosedFamily Sigma ∧ x ∈ Name.posSet G.past} := by rfl

/-- Membership characterization for `unboundedNbhdDom`. -/
@[simp, grind =] theorem mem_unboundedNbhdDom_iff {Sigma : Type*} {x : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} :
    G ∈ unboundedNbhdDom Sigma x ↔ G ∈ psClosedFamily Sigma ∧ x ∈ Name.posSet G.past := by rfl

/-- Positions of all internal vertices of `G` reachable from a past vertex at `x` along a directed
path staying inside `G.internal`. -/
def unboundedNbhdPos {Sigma : Type*} (x : ℤ) (G : CausalGraph ℤ Port2 Sigma) : Set ℤ :=
  Name.posSet {v ∈ G.internal | ∃ u ∈ G.past, u.pos = x ∧
    ReflTransGen (internalAdj G) u v}

/-- Unapplied definitional expansion of `unboundedNbhdPos`. -/
theorem unboundedNbhdPos_def {Sigma : Type*} (x : ℤ) (G : CausalGraph ℤ Port2 Sigma) :
    unboundedNbhdPos x G = Name.posSet {v ∈ G.internal | ∃ u ∈ G.past, u.pos = x ∧
      ReflTransGen (fun a b ↦ a ∈ G.internal ∧ b ∈ G.internal ∧ G.Adj a b) u v} := by rfl

/-- Membership characterization for `unboundedNbhdPos`. -/
@[simp, grind =] theorem mem_unboundedNbhdPos_iff {Sigma : Type*} {x y : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} :
    y ∈ unboundedNbhdPos x G ↔ ∃ v ∈ G.internal, v.pos = y ∧ ∃ u ∈ G.past, u.pos = x ∧
      ReflTransGen (fun a b ↦ a ∈ G.internal ∧ b ∈ G.internal ∧ G.Adj a b) u v := by
  rw [unboundedNbhdPos_def, Name.mem_posSet_iff]
  refine ⟨fun ⟨t, hv, u, hu, hux, hp⟩ ↦ ⟨⟨t, y⟩, hv, rfl, u, hu, hux, hp⟩, ?_⟩
  rintro ⟨v, hv, rfl, u, hu, hux, hp⟩
  exact ⟨v.time, hv, u, hu, hux, hp⟩

private lemma unboundedNbhdPos_subset_posSet_internal {Sigma : Type*} (x : ℤ)
    (G : CausalGraph ℤ Port2 Sigma) : unboundedNbhdPos x G ⊆ Name.posSet G.internal := by
  intro y hy
  obtain ⟨v, hv, rfl, _⟩ := mem_unboundedNbhdPos_iff.mp hy
  exact Name.pos_mem_posSet hv

private lemma internalAdj_mono {X Pi Sigma : Type*} {H G : CausalGraph X Pi Sigma}
    (hle : H ≤ G) {a b : Name X} (h : internalAdj H a b) : internalAdj G a b :=
  ⟨CausalGraph.internal_subset_of_le hle h.1,
   CausalGraph.internal_subset_of_le hle h.2.1,
   let ⟨p, q, he⟩ := H.adj_iff.mp h.2.2
   G.adj_iff.mpr ⟨p, q, CausalGraph.edges_subset_of_le hle he⟩⟩

private lemma mem_disk_path_of_mem_path {Sigma : Type*} {x : ℤ}
    {G : CausalGraph ℤ Port2 Sigma} {u v : Name ℤ} (hu : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hp : ReflTransGen (internalAdj G) u v) :
    u ∈ (G.inducePos (unboundedNbhdPos x G)).past ∧
      v ∈ (G.inducePos (unboundedNbhdPos x G)).internal ∧
      ReflTransGen (internalAdj (G.inducePos (unboundedNbhdPos x G))) u v := by
  let S := unboundedNbhdPos x G
  let D := G.inducePos S
  have huI : u ∈ G.internal := (G.mem_past_iff.mp hu).1
  have huS : u.pos ∈ S := mem_unboundedNbhdPos_iff.mpr ⟨u, huI, rfl, u, hu, hux, .refl⟩
  have huD : u ∈ D.internal := by
    rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]; exact ⟨huI, huS⟩
  have huDP : u ∈ D.past := D.mem_past_iff.mpr ⟨huD, fun a ha ↦
    (G.mem_past_iff.mp hu).2 a ((G.inducePos_def S ▸ G.induce_adj_iff (Name.liftPos S)).mp ha).1⟩
  have hvD : v ∈ D.internal := by
    rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
    exact ⟨hv, mem_unboundedNbhdPos_iff.mpr ⟨v, hv, rfl, u, hu, hux, hp⟩⟩
  have hpath : ∀ {w}, w ∈ G.internal → ReflTransGen (internalAdj G) u w →
      ReflTransGen (internalAdj D) u w := by
    intro w _ hw
    induction hw with
    | refl => exact .refl
    | @tail a b h_ua hab ih =>
      have haD : a ∈ D.internal := by
        rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
        exact ⟨hab.1, mem_unboundedNbhdPos_iff.mpr ⟨a, hab.1, rfl, u, hu, hux, h_ua⟩⟩
      have hbD : b ∈ D.internal := by
        rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff]
        exact ⟨hab.2.1, mem_unboundedNbhdPos_iff.mpr
          ⟨b, hab.2.1, rfl, u, hu, hux, h_ua.tail hab⟩⟩
      have hadj : D.Adj a b := by
        dsimp only [D]; rw [G.inducePos_def, G.induce_adj_iff]
        exact ⟨hab.2.2, Or.inl (by rwa [← G.inducePos_internal])⟩
      exact (ih hab.1).tail ⟨haD, hbD, hadj⟩
  exact ⟨huDP, hvD, hpath hv hp⟩

private lemma past_mem_of_disk_le {Sigma : Type*} {x : ℤ} {G H : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u : Name ℤ} (hu : u ∈ G.past) (hux : u.pos = x)
    (hdisk : G.inducePos (unboundedNbhdPos x G) ≤ H) : u ∈ H.past := by
  let D := G.inducePos (unboundedNbhdPos x G)
  have huD := (mem_disk_path_of_mem_path hu hux (G.mem_past_iff.mp hu).1 .refl).1
  have huDI : u ∈ D.internal := (D.mem_past_iff.mp huD).1
  have huHI : u ∈ H.internal := CausalGraph.internal_subset_of_le hdisk huDI
  obtain ⟨⟨v, hel⟩, ⟨w, her⟩⟩ := psClosedFamily_past_out_edges hG hu
  have helD : (⟨u, .l⟩, ⟨v, .r⟩) ∈ D.edges := by
    rw [G.inducePos_edges]; exact ⟨hel, Or.inl (by rwa [← G.inducePos_internal])⟩
  have herD : (⟨u, .r⟩, ⟨w, .l⟩) ∈ D.edges := by
    rw [G.inducePos_edges]; exact ⟨her, Or.inl (by rwa [← G.inducePos_internal])⟩
  have helH : (⟨u, .l⟩, ⟨v, .r⟩) ∈ H.edges := CausalGraph.edges_subset_of_le hdisk helD
  have herH : (⟨u, .r⟩, ⟨w, .l⟩) ∈ H.edges := CausalGraph.edges_subset_of_le hdisk herD
  rw [H.mem_past_iff]
  refine ⟨huHI, fun a ha ↦ ?_⟩
  obtain ⟨p, q, he⟩ := H.adj_iff.mp ha
  cases q
  · exact (H.port_saturated helH he).1 rfl
  · exact (H.port_saturated herH he).1 rfl

/-- Equivariance of `unboundedNbhdPos` under arbitrary spatial-temporal renamings `R`. -/
theorem unboundedNbhdPos_actGraph {Sigma : Type*} (R : Renaming ℤ) (x : ℤ)
    (G : CausalGraph ℤ Port2 Sigma) :
    unboundedNbhdPos (R.posEquiv x) (R.actGraph G) = R.posEquiv '' unboundedNbhdPos x G := by
  have hfwd : ∀ {a b : Name ℤ}, ReflTransGen (internalAdj G) a b →
      ReflTransGen (internalAdj (R.actGraph G)) (R.toNameEquiv a) (R.toNameEquiv b) := by
    intro a b hp
    induction hp with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      refine ih.tail ⟨by rw [R.actGraph_internal]; exact ⟨c, hcd.1, rfl⟩,
        by rw [R.actGraph_internal]; exact ⟨d, hcd.2.1, rfl⟩, ?_⟩
      rw [R.actGraph_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hcd.2.2
  have hbwd : ∀ {a' b' : Name ℤ}, ReflTransGen (internalAdj (R.actGraph G)) a' b' →
      ReflTransGen (internalAdj G) (R.toNameEquiv.symm a') (R.toNameEquiv.symm b') := by
    intro a' b' hp
    induction hp with
    | refl => exact .refl
    | @tail c' d' _ hcd ih =>
      obtain ⟨hc', hd', hadj⟩ := hcd
      refine ih.tail ⟨?_, ?_, ?_⟩
      · rw [R.actGraph_internal] at hc'
        obtain ⟨c, hc, hcc'⟩ := hc'; rwa [← hcc', Equiv.symm_apply_apply]
      · rw [R.actGraph_internal] at hd'
        obtain ⟨d, hd, hdd'⟩ := hd'; rwa [← hdd', Equiv.symm_apply_apply]
      · rw [R.actGraph_adj] at hadj; exact hadj
  ext y; refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨v', hv', rfl, u', hu', hux, hp⟩ := mem_unboundedNbhdPos_iff.mp hy
    rw [R.actGraph_internal] at hv'
    obtain ⟨v, hv, rfl⟩ := hv'
    rw [R.past_actGraph] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    have hpG := hbwd hp
    simp only [Equiv.symm_apply_apply] at hpG
    rw [Renaming.toNameEquiv_pos] at hux
    exact ⟨v.pos, mem_unboundedNbhdPos_iff.mpr
      ⟨v, hv, rfl, u, hu, R.posEquiv.injective hux, hpG⟩, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨v, hv, rfl, u, hu, hux, hp⟩ := mem_unboundedNbhdPos_iff.mp hz
    exact mem_unboundedNbhdPos_iff.mpr ⟨R.toNameEquiv v,
      by rw [R.actGraph_internal]; exact ⟨v, hv, rfl⟩, by simp, R.toNameEquiv u,
      by rw [R.past_actGraph]; exact ⟨u, hu, rfl⟩, by simp [hux], hfwd hp⟩

/-- Extensive unbounded forward-reachability neighbourhood scheme on `psClosedFamily Sigma`
(Example 3.6): starting from `x ∈ Name.posSet G.past`, `nbhd x G` explores forward along directed
edges inside `G.internal`, stopping at borders or reversed edges. -/
def unboundedNbhdScheme (Sigma : Type*) : NeighbourhoodScheme (psClosedFamily Sigma) where
  dom := unboundedNbhdDom Sigma
  nbhd := unboundedNbhdPos
  dom_subset _ _ h := h.1
  cone {x G} hG := by
    refine ⟨unboundedNbhdPos_subset_posSet_internal x G, ?_⟩
    rw [isForwardCone_def]
    obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hG.2
    have hD := mem_disk_path_of_mem_path ht rfl (G.mem_past_iff.mp ht).1 .refl
    refine ⟨(isClosedFamily_psClosedFamily Sigma).le_mem hG.1 (G.inducePos_le _),
      Name.pos_mem_posSet hD.1, fun v hv ↦ ?_⟩
    have hv' := hv
    rw [G.inducePos_internal, Set.mem_inter_iff, Name.mem_liftPos_iff] at hv'
    obtain ⟨v₀, hv₀I, hv₀p, u, huP, hux, hp⟩ := mem_unboundedNbhdPos_iff.mp hv'.2
    have hv_eq : v₀ = v := G.unique_pos (G.mem_verts_iff.mpr (Or.inl hv₀I))
      (G.mem_verts_iff.mpr (Or.inl hv'.1)) hv₀p
    subst hv_eq
    have hpathD := mem_disk_path_of_mem_path huP hux hv'.1 hp
    exact ⟨u, hpathD.1, hux, hpathD.2.2⟩
  stability {x G H} hG hH hdisk := by
    obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hG.2
    exact ⟨hH, Name.pos_mem_posSet (past_mem_of_disk_le hG.1 ht rfl hdisk)⟩
  extensivity {x G H} hG hH hdisk hle := by
    have hnbhd : unboundedNbhdPos x G = unboundedNbhdPos x H := by
      ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨v, hv, rfl, u, hu, hux, hp⟩ := mem_unboundedNbhdPos_iff.mp hy
        have hD := mem_disk_path_of_mem_path hu hux hv hp
        exact mem_unboundedNbhdPos_iff.mpr ⟨v, CausalGraph.internal_subset_of_le hdisk hD.2.1, rfl,
          u, past_mem_of_disk_le hG.1 hu hux hdisk, hux,
          Relation.ReflTransGen.mono (fun _ _ ↦ internalAdj_mono hdisk) u v hD.2.2⟩
      · obtain ⟨v, hv, rfl, u, hu, hux, hp⟩ := mem_unboundedNbhdPos_iff.mp hy
        obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hG.2
        have hu_eq : u = ⟨t, x⟩ := G.unique_pos (G.mem_verts_iff.mpr (Or.inl
            (CausalGraph.internal_subset_of_le hle (H.mem_past_iff.mp hu).1)))
          (G.mem_verts_iff.mpr (Or.inl (G.mem_past_iff.mp ht).1)) hux
        exact mem_unboundedNbhdPos_iff.mpr ⟨v, CausalGraph.internal_subset_of_le hle hv, rfl,
          u, hu_eq ▸ ht, hux, Relation.ReflTransGen.mono (fun _ _ ↦ internalAdj_mono hle) u v hp⟩
    rw [← hnbhd]
    refine (CausalGraph.inducePos_eq_inducePos_of_le hle ?_).symm
    rintro y ⟨_, hy⟩
    have hyD : y ∈ Name.posSet (G.inducePos (unboundedNbhdPos x G)).internal := by
      rwa [G.posSet_internal_inducePos_of_subset (unboundedNbhdPos_subset_posSet_internal x G)]
    exact Name.posSet_mono (CausalGraph.internal_subset_of_le hdisk) hyD
  renaming_dom {x G} hG R := by
    refine ⟨(isClosedFamily_psClosedFamily Sigma).renaming_mem hG.1 R, ?_⟩
    rw [R.past_actGraph, R.posSet_image_toNameEquiv]
    exact ⟨x, hG.2, rfl⟩
  renaming_nbhd {x G} _ R := unboundedNbhdPos_actGraph R x G

/-- Definitional evaluation of `(unboundedNbhdScheme Sigma).dom x`. -/
@[simp, grind =] theorem unboundedNbhdScheme_dom (Sigma : Type*) (x : ℤ) :
    (unboundedNbhdScheme Sigma).dom x = unboundedNbhdDom Sigma x := by rfl

/-- Definitional evaluation of `(unboundedNbhdScheme Sigma).nbhd x G`. -/
@[simp, grind =] theorem unboundedNbhdScheme_nbhd (Sigma : Type*) (x : ℤ)
    (G : CausalGraph ℤ Port2 Sigma) :
    (unboundedNbhdScheme Sigma).nbhd x G = unboundedNbhdPos x G := by rfl

/-! ### 2. Eventually Alternating Bi-Infinite Line Graphs -/

private def linePortGraph {Sigma : Type*} (dir : ℤ → Bool) (σ : ℤ → Sigma) :
    PortGraph (Name ℤ) Port2 Sigma where
  internal := {u | u.time = 0}
  border := ∅
  edges := {e | ∃ k : ℤ, if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
    else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)}
  state u := if u.time = 0 then some (σ u.pos) else none

private lemma linePortGraph_step_cases {Sigma : Type*} {dir : ℤ → Bool} {σ : ℤ → Sigma}
    {a b : Name ℤ} (h : (linePortGraph dir σ).toDigraph.Adj a b) :
    (a.time = 0 ∧ b = ⟨0, a.pos + 1⟩ ∧ dir a.pos = true) ∨
      (a = ⟨0, b.pos + 1⟩ ∧ b.time = 0 ∧ dir b.pos = false) := by
  rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at h
  obtain ⟨_, _, k, hk⟩ := h
  by_cases hd : dir k = true <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk <;>
    cases hk
  · exact Or.inl ⟨rfl, rfl, hd⟩
  · exact Or.inr ⟨rfl, rfl, Bool.eq_false_iff.mpr hd⟩

private lemma linePortGraph_transGen {Sigma : Type*} {dir : ℤ → Bool} {σ : ℤ → Sigma}
    {u v : Name ℤ} (h : TransGen (linePortGraph dir σ).toDigraph.Adj u v) :
    (u.pos < v.pos ∧ ∃ k : ℤ, v = ⟨0, k + 1⟩ ∧ dir k = true) ∨
      (v.pos < u.pos ∧ v.time = 0 ∧ dir v.pos = false) := by
  induction h with
  | @single b hab =>
    rcases linePortGraph_step_cases hab with ⟨_, hb, hd⟩ | ⟨ha, hb, hd⟩
    · exact Or.inl ⟨by rw [hb]; dsimp; omega, u.pos, hb, hd⟩
    · exact Or.inr ⟨by rw [ha]; dsimp; omega, hb, hd⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨huc, k, hc, hdk⟩ | ⟨hcu, _, hdc⟩
    · rcases linePortGraph_step_cases hcd with ⟨_, hd, hdc⟩ | ⟨hc', hd, hdd⟩
      · exact Or.inl ⟨by rw [hd]; dsimp; omega, c.pos, hd, hdc⟩
      · have hkd : k = d.pos := by
          have hp := congrArg Name.pos (hc.symm.trans hc'); dsimp at hp; omega
        exact absurd hdk (hkd ▸ by simp [hdd])
    · rcases linePortGraph_step_cases hcd with ⟨_, _, hdc'⟩ | ⟨hc', hd, hdd⟩
      · exact absurd hdc' (by simp [hdc])
      · exact Or.inr ⟨by rw [hc'] at hcu; dsimp at hcu; omega, hd, hdd⟩

private lemma linePortGraph_two_step {Sigma : Type*} {dir : ℤ → Bool} {σ : ℤ → Sigma}
    {a b : ℤ} (hab : ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k))
    {u v w : Name ℤ} (huv : (linePortGraph dir σ).toDigraph.Adj u v)
    (hvw : (linePortGraph dir σ).toDigraph.Adj v w) :
    a ≤ v.pos ∧ v.pos ≤ b ∧ w.pos - v.pos = v.pos - u.pos ∧
      (v.pos - u.pos = 1 ∨ v.pos - u.pos = -1) := by
  have heq_dir : ∀ x : ℤ, dir (x - 1) = dir x → a ≤ x ∧ x ≤ b := fun x hx ↦ by
    by_contra! h
    have hev : (x < a ∨ b + 1 ≤ x) := by
      rcases lt_or_ge x a with hxa | hax
      · exact Or.inl hxa
      · exact Or.inr (by have := h hax; omega)
    have h1 : dir (x - 1) = decide (Even (x - 1)) :=
      hab (x - 1) (hev.elim (fun hxa ↦ Or.inl (by omega)) (fun hbx ↦ Or.inr (by omega)))
    have h2 : dir x = decide (Even x) :=
      hab x (hev.elim (fun hxa ↦ Or.inl hxa) (fun hbx ↦ Or.inr (by omega)))
    rw [h1, h2] at hx
    by_cases he : Even x
    · have hn : ¬ Even (x - 1) := by rw [Int.even_sub_one]; exact not_not.mpr he
      simp [he, hn] at hx
    · have hp : Even (x - 1) := Int.even_sub_one.mpr he
      simp [he, hp] at hx
  rcases linePortGraph_step_cases huv with ⟨_, rfl, hd1⟩ | ⟨rfl, _, hd1⟩ <;>
    rcases linePortGraph_step_cases hvw with ⟨_, rfl, hd2⟩ | ⟨hvw', _, hd2⟩
  · have hpos := heq_dir (u.pos + 1) (by simpa [hd1] using hd2)
    refine ⟨hpos.1, hpos.2, by dsimp; omega, Or.inl (by dsimp; omega)⟩
  · have hk := congrArg Name.pos hvw'; dsimp at hk
    have hku : u.pos = w.pos := by omega
    exact absurd hd1 (by rw [hku]; simp [hd2])
  · exact absurd hd1 (by simp [hd2])
  · have hk := congrArg Name.pos hvw'; dsimp at hk
    have hdir_eq : dir (v.pos - 1) = dir v.pos := by
      rw [show v.pos - 1 = w.pos by omega]; exact hd2.trans hd1.symm
    have hpos := heq_dir v.pos hdir_eq
    refine ⟨hpos.1, hpos.2, by dsimp; omega, Or.inr (by dsimp; omega)⟩

private lemma isCausalGraph_linePortGraph {Sigma : Type*} (dir : ℤ → Bool)
    (hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k)) (σ : ℤ → Sigma) :
    IsCausalGraph (linePortGraph dir σ) := by
  let D := (linePortGraph dir σ).toDigraph
  have hacyc : D.IsAcyclic := fun u hu ↦ by
    rcases linePortGraph_transGen hu with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
  obtain ⟨a, b, hab⟩ := hdir
  let K : ℕ := (max 0 (b - a)).toNat + 3
  have hno_walk : ¬ ∃ g : ℕ → Name ℤ, ∀ i : ℕ, i < K → D.Adj (g i) (g (i + 1)) := by
    rintro ⟨g, hg⟩
    have h2step : ∀ i : ℕ, i + 1 < K →
        a ≤ (g (i + 1)).pos ∧ (g (i + 1)).pos ≤ b ∧
        (g (i + 2)).pos - (g (i + 1)).pos = (g (i + 1)).pos - (g i).pos ∧
        ((g (i + 1)).pos - (g i).pos = 1 ∨ (g (i + 1)).pos - (g i).pos = -1) :=
      fun i hi ↦ linePortGraph_two_step hab (hg i (by omega)) (hg (i + 1) hi)
    have hstep : ∀ i : ℕ, i < K → (g (i + 1)).pos - (g i).pos = (g 1).pos - (g 0).pos := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih => exact (h2step i hi).2.2.1.trans (ih (by omega))
    have hpos : ∀ i : ℕ, i ≤ K → (g i).pos = (g 0).pos + i * ((g 1).pos - (g 0).pos) := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have hs := hstep i hi
        have hi' := ih (by omega)
        push_cast; linarith
    have h1 := h2step 0 (by omega : 1 < K)
    have hK := h2step (K - 2) (by omega : K - 2 + 1 < K)
    rw [show K - 2 + 1 = K - 1 by omega] at hK
    have hKpos : (g (K - 1)).pos = (g 0).pos + ((K : ℤ) - 1) * ((g 1).pos - (g 0).pos) := by
      have hp := hpos (K - 1) (by omega)
      have hcast : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
      rwa [hcast] at hp
    have h1pos := hpos 1 (by omega)
    rcases h1.2.2.2 with hs | hs <;> (rw [hs] at hKpos h1pos; omega)
  refine { state_none := fun u hu ↦ by simpa [linePortGraph] using hu,
           disjoint_internal_border := by simp [linePortGraph],
           edges_mem_verts := fun _ ⟨k, hk⟩ ↦ by
             split_ifs at hk <;> subst hk <;> simp [PortGraph.verts_def, linePortGraph],
           edges_not_both_border := fun _ ⟨k, hk⟩ ↦ by
             split_ifs at hk <;> subst hk <;> simp [linePortGraph],
           border_attached := fun _ hu ↦ hu.elim,
           port_saturated := fun _ ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ ↦ ?_,
           acyclic := hacyc,
           unique_pos := fun u hu v hv hp ↦ by
             simp only [PortGraph.verts_def, linePortGraph, Set.union_empty,
               Set.mem_ofPred] at hu hv
             exact Name.ext (hu.trans hv.symm) hp,
           chainFinite := (isChainFinite_iff_no_infinite_walk hacyc).mpr
             ⟨fun ⟨f, hf⟩ ↦ hno_walk ⟨f, fun i _ ↦ hf i⟩,
              fun ⟨f, hf⟩ ↦ hno_walk ⟨fun i ↦ f (K - i), fun i hi ↦ by
                dsimp only; rw [show K - i = K - (i + 1) + 1 by omega]; exact hf (K - (i + 1))⟩⟩ }
  cases h₁ : dir k₁ <;> cases h₂ : dir k₂ <;>
    simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hk₁ hk₂ <;>
    subst hk₁ hk₂ <;> refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simp at h
  · have hp := congrArg (·.vertex.pos) h; dsimp at hp
    have hk : k₁ = k₂ := (by omega)
    subst hk; rfl
  · have hp := congrArg (·.vertex.pos) h; dsimp at hp
    have hk : k₁ = k₂ := (by omega)
    subst hk; rfl
  · have hp := congrArg (·.vertex.pos) h; dsimp at hp
    have hk : k₁ = k₂ := (by omega)
    subst hk; exact absurd h₁ (by simp [h₂])
  · simp at h
  · simp at h
  · have hp := congrArg (·.vertex.pos) h; dsimp at hp
    have hk : k₁ = k₂ := (by omega)
    subst hk; exact absurd h₁ (by simp [h₂])
  · simp at h
  · simp at h
  · simp at h
  · have hp := congrArg (·.vertex.pos) h; dsimp at hp
    have hk : k₁ = k₂ := (by omega)
    subst hk; rfl
  · have hp := congrArg (·.vertex.pos) h; dsimp at hp
    have hk : k₁ = k₂ := (by omega)
    subst hk; rfl

private def lineGraph {Sigma : Type*} (dir : ℤ → Bool)
    (hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k))
    (σ : ℤ → Sigma) : CausalGraph ℤ Port2 Sigma :=
  ⟨linePortGraph dir σ, isCausalGraph_linePortGraph dir hdir σ⟩

private lemma lineGraph_internal {Sigma : Type*} (dir : ℤ → Bool)
    (hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k))
    (σ : ℤ → Sigma) : (lineGraph dir hdir σ).internal = {u | u.time = 0} := by
  rw [CausalGraph.internal_def]; rfl

private lemma lineGraph_edges {Sigma : Type*} (dir : ℤ → Bool)
    (hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k))
    (σ : ℤ → Sigma) :
    (lineGraph dir hdir σ).edges = {e | ∃ k : ℤ,
      if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)} := by
  rw [CausalGraph.edges_def]; rfl

private lemma lineGraph_state {Sigma : Type*} (dir : ℤ → Bool)
    (hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k))
    (σ : ℤ → Sigma) (x : ℤ) : (lineGraph dir hdir σ).state ⟨0, x⟩ = some (σ x) := by
  rw [lineGraph, state_mk_apply]; simp [linePortGraph]

private lemma lineGraph_mem_psClosedFamily {Sigma : Type*} (dir : ℤ → Bool)
    (hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dir k = decide (Even k))
    (σ : ℤ → Sigma) : lineGraph dir hdir σ ∈ psClosedFamily Sigma := by
  refine infiniteLineGraphs_subset_psClosedFamily Sigma ?_
  rw [mem_infiniteLineGraphs_iff, isStandardLineGraph_def]
  refine ⟨Renaming.refl ℤ, dir, σ, fun u ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · simp [lineGraph_internal]
  · rw [Renaming.actGraph_border, CausalGraph.border_def]
    change (Renaming.refl ℤ).toNameEquiv '' (linePortGraph dir σ).border = ∅
    simp [linePortGraph]
  · simp [lineGraph_state]
  · simp [lineGraph_edges]

/-! ### 3. Concrete Figure 8 Example Graph (`infiniteNbhdExampleGraph`) -/

private lemma acyclic_and_chainFinite_of_rank {V : Type*} {D : Digraph V} {K : ℕ}
    (rank : V → ℕ) (hb : ∀ v, rank v < K) (hstep : ∀ u v, D.Adj u v → rank u < rank v) :
    D.IsAcyclic ∧ D.IsChainFinite := by
  have htr : ∀ {u v : V}, TransGen D.Adj u v → rank u < rank v := fun {u v} h ↦ by
    induction h with
    | single huv => exact hstep _ _ huv
    | tail _ hbc ih => exact lt_trans ih (hstep _ _ hbc)
  have hacyc : D.IsAcyclic := fun u hu ↦ Nat.lt_irrefl _ (htr hu)
  refine ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr
    ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩⟩
  · have hgrow : ∀ n : ℕ, rank (f 0) + n ≤ rank (f n) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => have := hstep _ _ (hf n); omega
    exact absurd (le_trans (Nat.le_add_left K _) (hgrow K)) (Nat.not_le_of_lt (hb (f K)))
  · have hdrop : ∀ n : ℕ, rank (f n) + n ≤ rank (f 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => have := hstep _ _ (hf n); omega
    exact absurd (Nat.le_trans (Nat.le_add_left (rank (f 0) + 1) _) (hdrop (rank (f 0) + 1)))
      (Nat.not_le_of_lt (Nat.lt_succ_self _))

private def infiniteNbhdExamplePortGraph : PortGraph (Name ℤ) Port2 ParticleState where
  internal := {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨2, 7⟩, ⟨1, 8⟩}
  border := {⟨2, 2⟩, ⟨2, 9⟩}
  edges :=
    {(⟨⟨2, 3⟩, .l⟩, ⟨⟨2, 2⟩, .r⟩), (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩),
     (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩), (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩),
     (⟨⟨1, 6⟩, .r⟩, ⟨⟨2, 7⟩, .l⟩), (⟨⟨1, 8⟩, .l⟩, ⟨⟨2, 7⟩, .r⟩),
     (⟨⟨1, 8⟩, .r⟩, ⟨⟨2, 9⟩, .l⟩)}
  state u :=
    if u = ⟨2, 3⟩ ∨ u = ⟨1, 4⟩ ∨ u = ⟨1, 5⟩ ∨ u = ⟨1, 6⟩ ∨ u = ⟨2, 7⟩ ∨ u = ⟨1, 8⟩ then
      some (false, false)
    else none

private lemma isCausalGraph_infiniteNbhdExamplePortGraph :
    IsCausalGraph infiniteNbhdExamplePortGraph := by
  let rank : Name ℤ → ℕ := fun u ↦
    if u.pos = 5 ∨ u.pos = 8 then 0
    else if u.pos = 4 ∨ u.pos = 6 ∨ u.pos = 9 then 1
    else if u.pos = 3 ∨ u.pos = 7 then 2
    else 3
  have hb := acyclic_and_chainFinite_of_rank (D := infiniteNbhdExamplePortGraph.toDigraph)
    (K := 4) rank (fun v ↦ by dsimp only [rank]; split_ifs <;> omega) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv
      rcases huv with ⟨_, _, h | h | h | h | h | h | h⟩ <;> cases h <;>
        (dsimp only [rank]; split_ifs <;> omega)
  refine { state_none := fun u hu ↦ by
             simp only [infiniteNbhdExamplePortGraph, Set.mem_insert_iff,
               Set.mem_singleton_iff] at hu ⊢
             exact ite_eq_right_iff.mpr fun h ↦ absurd h hu,
           disjoint_internal_border := Set.disjoint_left.mpr fun u hu hB ↦ by
             rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
               simp [infiniteNbhdExamplePortGraph] at hB,
           edges_mem_verts := fun _ he ↦ by
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
               simp [PortGraph.verts_def, infiniteNbhdExamplePortGraph],
           edges_not_both_border := fun _ he ↦ by
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
               simp [infiniteNbhdExamplePortGraph],
           border_attached := fun _ hu ↦ by
             rcases hu with rfl | rfl
             · exact ⟨(⟨⟨2, 3⟩, .l⟩, ⟨⟨2, 2⟩, .r⟩),
                 by simp [infiniteNbhdExamplePortGraph], Or.inr rfl⟩
             · exact ⟨(⟨⟨1, 8⟩, .r⟩, ⟨⟨2, 9⟩, .l⟩),
                 by simp [infiniteNbhdExamplePortGraph], Or.inr rfl⟩,
           port_saturated := fun _ he₁ _ he₂ ↦ by
             rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
               rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
           acyclic := hb.1, unique_pos := fun u hu v hv hp ↦ ?_, chainFinite := hb.2 }
  simp only [PortGraph.verts_def, infiniteNbhdExamplePortGraph, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    first | rfl | simp at hp

/-- Concrete eight-vertex causal graph of Example 3.6 (Figure 8a,
`figs/infinite_neighbourhood_0.png`), with internal vertices `{2.3, 1.4, 1.5, 1.6, 2.7, 1.8}` and
border vertices `{2.2, 2.9}`. -/
def infiniteNbhdExampleGraph : CausalGraph ℤ Port2 ParticleState :=
  ⟨infiniteNbhdExamplePortGraph, isCausalGraph_infiniteNbhdExamplePortGraph⟩

/-- Internal vertex set of `infiniteNbhdExampleGraph`. -/
@[simp, grind =] theorem infiniteNbhdExampleGraph_internal :
    infiniteNbhdExampleGraph.internal = {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨2, 7⟩, ⟨1, 8⟩} := by
  rw [CausalGraph.internal_def]; rfl

/-- Border vertex set of `infiniteNbhdExampleGraph`. -/
@[simp, grind =] theorem infiniteNbhdExampleGraph_border :
    infiniteNbhdExampleGraph.border = {⟨2, 2⟩, ⟨2, 9⟩} := by
  rw [CausalGraph.border_def]; rfl

/-- Edge set of `infiniteNbhdExampleGraph`. -/
@[simp, grind =] theorem infiniteNbhdExampleGraph_edges :
    infiniteNbhdExampleGraph.edges =
      {(⟨⟨2, 3⟩, .l⟩, ⟨⟨2, 2⟩, .r⟩), (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩),
       (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩), (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩),
       (⟨⟨1, 6⟩, .r⟩, ⟨⟨2, 7⟩, .l⟩), (⟨⟨1, 8⟩, .l⟩, ⟨⟨2, 7⟩, .r⟩),
       (⟨⟨1, 8⟩, .r⟩, ⟨⟨2, 9⟩, .l⟩)} := by
  rw [CausalGraph.edges_def]; rfl

/-- Every internal vertex of `infiniteNbhdExampleGraph` carries the empty particle state
`(false, false)`. -/
theorem infiniteNbhdExampleGraph_state_of_mem {u : Name ℤ}
    (hu : u ∈ infiniteNbhdExampleGraph.internal) :
    infiniteNbhdExampleGraph.state u = some (false, false) := by
  rw [infiniteNbhdExampleGraph_internal] at hu
  rw [infiniteNbhdExampleGraph, state_mk_apply]
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [infiniteNbhdExamplePortGraph]

/-- Past vertex set `{1.5, 1.8}` of `infiniteNbhdExampleGraph`. -/
@[simp] theorem infiniteNbhdExampleGraph_past :
    infiniteNbhdExampleGraph.past = {⟨1, 5⟩, ⟨1, 8⟩} := by
  ext u; rw [CausalGraph.mem_past_iff, infiniteNbhdExampleGraph_internal]
  simp only [CausalGraph.adj_iff, infiniteNbhdExampleGraph_edges, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hno⟩
    · exact absurd ⟨.l, .r, Or.inr (Or.inl rfl)⟩ (hno ⟨1, 4⟩)
    · exact absurd ⟨.l, .r, Or.inr (Or.inr (Or.inl rfl))⟩ (hno ⟨1, 5⟩)
    · exact Or.inl rfl
    · exact absurd ⟨.r, .l, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ (hno ⟨1, 5⟩)
    · exact absurd ⟨.r, .l, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩ (hno ⟨1, 6⟩)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun _ ⟨_, _, h⟩ ↦ by
        rcases h with h | h | h | h | h | h | h <;> cases h⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun _ ⟨_, _, h⟩ ↦ by
        rcases h with h | h | h | h | h | h | h <;> cases h⟩

/-- Spatial positions `{5, 8}` of the past vertices of `infiniteNbhdExampleGraph`. -/
theorem infiniteNbhdExampleGraph_posSet_past :
    Name.posSet infiniteNbhdExampleGraph.past = {5, 8} := by
  simp [infiniteNbhdExampleGraph_past]

/-- `infiniteNbhdExampleGraph` belongs to `psClosedFamily ParticleState`, realized by renaming a
line graph and inducing on `{3, 4, 5, 6, 7, 8}`. -/
theorem infiniteNbhdExampleGraph_mem_psClosedFamily :
    infiniteNbhdExampleGraph ∈ psClosedFamily ParticleState := by
  let dirEx : ℤ → Bool := fun k ↦
    if k = 5 ∨ k = 6 ∨ k = 8 then true
    else if k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 7 then false
    else decide (Even k)
  have hdir : ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → dirEx k = decide (Even k) := by
    refine ⟨2, 9, fun k hk ↦ ?_⟩
    dsimp only [dirEx]; split_ifs <;> first | rfl | omega
  let L := lineGraph dirEx hdir (fun _ ↦ (false, false))
  have hLI : L.internal = {u | u.time = 0} := lineGraph_internal _ _ _
  have hLE : L.edges = {e | ∃ k : ℤ, if dirEx k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)} := lineGraph_edges _ _ _
  let R : Renaming ℤ :=
    ⟨Equiv.refl ℤ, fun x ↦ if x = 2 ∨ x = 3 ∨ x = 7 ∨ x = 9 then 2 else 1⟩
  have hmem : (R.actGraph L).inducePos {3, 4, 5, 6, 7, 8} ∈ psClosedFamily ParticleState :=
    (isClosedFamily_psClosedFamily ParticleState).le_mem
      ((isClosedFamily_psClosedFamily ParticleState).renaming_mem
        (lineGraph_mem_psClosedFamily dirEx hdir _) R)
      (CausalGraph.inducePos_le _ _)
  suffices hEq : infiniteNbhdExampleGraph = (R.actGraph L).inducePos {3, 4, 5, 6, 7, 8} from
    hEq ▸ hmem
  have hRI : (R.actGraph L).internal ∩ Name.liftPos {3, 4, 5, 6, 7, 8} =
      infiniteNbhdExampleGraph.internal := by
    ext ⟨t, x⟩
    rw [Renaming.actGraph_internal, hLI]
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred, Name.mem_liftPos_iff,
      infiniteNbhdExampleGraph_internal, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨⟨_, k⟩, hkt, hRk⟩, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · dsimp at hkt; subst hkt
      simp only [toNameEquiv_mk, Equiv.refl_apply, zero_add, Name.mk.injEq, R] at hRk
      rcases hRk with ⟨rfl, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases h with h | h | h | h | h | h <;> cases h
      · exact ⟨⟨⟨0, 3⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 4⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 5⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 6⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 7⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 8⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
  have hRE : ((R.actGraph L).inducePos {3, 4, 5, 6, 7, 8}).edges =
      infiniteNbhdExampleGraph.edges := by
    rw [CausalGraph.inducePos_edges, hRI, Renaming.actGraph_edges, hLE]; ext e
    simp only [Set.mem_image, Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e₀, ⟨k, hk⟩, rfl⟩, htouch⟩
      have hk_range : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
        by_cases hd : dirEx k = true <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk <;>
          subst hk <;>
          simp only [Prod.map_apply, mapEquiv_portRef_mk, toNameEquiv_mk, Equiv.refl_apply,
            zero_add, R, infiniteNbhdExampleGraph_internal, Set.mem_insert_iff,
            Set.mem_singleton_iff] at htouch <;>
          (rcases htouch with (h | h | h | h | h | h) | (h | h | h | h | h | h) <;>
            (have hp := congrArg Name.pos h; dsimp at hp; omega))
      rcases hk_range with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [dirEx] at hk; subst hk; simp [toNameEquiv_mk, R, infiniteNbhdExampleGraph_edges])
    · rw [infiniteNbhdExampleGraph_edges]; rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨(⟨⟨0, 3⟩, .l⟩, ⟨⟨0, 2⟩, .r⟩), ⟨2, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 4⟩, .l⟩, ⟨⟨0, 3⟩, .r⟩), ⟨3, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 5⟩, .l⟩, ⟨⟨0, 4⟩, .r⟩), ⟨4, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 5⟩, .r⟩, ⟨⟨0, 6⟩, .l⟩), ⟨5, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 6⟩, .r⟩, ⟨⟨0, 7⟩, .l⟩), ⟨6, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 8⟩, .l⟩, ⟨⟨0, 7⟩, .r⟩), ⟨7, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 8⟩, .r⟩, ⟨⟨0, 9⟩, .l⟩), ⟨8, by simp [dirEx]⟩, by simp [toNameEquiv_mk, R]⟩,
          by simp [infiniteNbhdExampleGraph_internal]⟩
  refine CausalGraph.ext (by rw [CausalGraph.inducePos_internal, hRI])
    (Set.ext fun z ↦ by
      rw [infiniteNbhdExampleGraph.mem_border_iff,
        ((R.actGraph L).inducePos {3, 4, 5, 6, 7, 8}).mem_border_iff,
        CausalGraph.inducePos_internal, hRI, hRE]) hRE.symm fun u hu ↦ ?_
  have hu' : u ∈ (R.actGraph L).internal ∩ Name.liftPos {3, 4, 5, 6, 7, 8} := hRI.symm ▸ hu
  rw [CausalGraph.inducePos_state_of_mem _ _ hu'.1 (Name.mem_liftPos_iff.mp hu'.2),
    Renaming.actGraph_state, infiniteNbhdExampleGraph_state_of_mem hu]
  have hLstate : ∀ x : ℤ, L.state ⟨0, x⟩ = some (false, false) := fun x ↦ lineGraph_state _ _ _ x
  rw [infiniteNbhdExampleGraph_internal] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [toNameEquiv_symm_mk, R, hLstate]

/-- `infiniteNbhdExampleGraph` lies in the domain of `unboundedNbhdScheme` at position `5`. -/
theorem infiniteNbhdExampleGraph_mem_dom_five :
    infiniteNbhdExampleGraph ∈ (unboundedNbhdScheme ParticleState).dom 5 :=
  ⟨infiniteNbhdExampleGraph_mem_psClosedFamily, by simp⟩

/-- In Figure 8 (`infiniteNbhdExampleGraph`), `unboundedNbhdPos` at `5` is `{3, 4, 5, 6, 7}`. -/
@[simp] theorem unboundedNbhdPos_five_infiniteNbhdExampleGraph :
    unboundedNbhdPos 5 infiniteNbhdExampleGraph = {3, 4, 5, 6, 7} := by
  let S5 : Set (Name ℤ) := {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨2, 7⟩}
  have hreach_sub : ∀ {a b : Name ℤ},
      ReflTransGen (internalAdj infiniteNbhdExampleGraph) a b → a ∈ S5 → b ∈ S5 := by
    intro a b hp ha
    induction hp with
    | refl => exact ha
    | @tail c d _ hcd ih =>
      obtain ⟨p, q, he⟩ := infiniteNbhdExampleGraph.adj_iff.mp hcd.2.2
      rw [infiniteNbhdExampleGraph_edges] at he
      rcases he with he | he | he | he | he | he | he <;> cases he
      · have hd := hcd.2.1; simp at hd
      · simp [S5]
      · simp [S5]
      · simp [S5]
      · simp [S5]
      · simp [S5]
      · have hc := ih; simp [S5] at hc
  have adj_of_edge : ∀ {a b : Name ℤ} (p q : Port2),
      (⟨a, p⟩, ⟨b, q⟩) ∈ infiniteNbhdExampleGraph.edges →
      a ∈ infiniteNbhdExampleGraph.internal → b ∈ infiniteNbhdExampleGraph.internal →
      internalAdj infiniteNbhdExampleGraph a b :=
    fun p q he ha hb ↦ ⟨ha, hb, infiniteNbhdExampleGraph.adj_iff.mpr ⟨p, q, he⟩⟩
  have h15P : (⟨1, 5⟩ : Name ℤ) ∈ infiniteNbhdExampleGraph.past := by simp
  have h15_14 : internalAdj infiniteNbhdExampleGraph ⟨1, 5⟩ ⟨1, 4⟩ :=
    adj_of_edge .l .r (by simp) (by simp) (by simp)
  have h14_23 : internalAdj infiniteNbhdExampleGraph ⟨1, 4⟩ ⟨2, 3⟩ :=
    adj_of_edge .l .r (by simp) (by simp) (by simp)
  have h15_16 : internalAdj infiniteNbhdExampleGraph ⟨1, 5⟩ ⟨1, 6⟩ :=
    adj_of_edge .r .l (by simp) (by simp) (by simp)
  have h16_27 : internalAdj infiniteNbhdExampleGraph ⟨1, 6⟩ ⟨2, 7⟩ :=
    adj_of_edge .r .l (by simp) (by simp) (by simp)
  ext y
  rw [mem_unboundedNbhdPos_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, _, rfl, u, hu, hux, hp⟩
    rw [infiniteNbhdExampleGraph_past] at hu
    have hu_eq : u = ⟨1, 5⟩ := by
      rcases hu with rfl | rfl
      · rfl
      · simp at hux
    subst hu_eq
    rcases hreach_sub hp (by simp [S5]) with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨2, 3⟩, by simp, rfl, ⟨1, 5⟩, h15P, rfl, (ReflTransGen.single h15_14).tail h14_23⟩
    · exact ⟨⟨1, 4⟩, by simp, rfl, ⟨1, 5⟩, h15P, rfl, ReflTransGen.single h15_14⟩
    · exact ⟨⟨1, 5⟩, by simp, rfl, ⟨1, 5⟩, h15P, rfl, .refl⟩
    · exact ⟨⟨1, 6⟩, by simp, rfl, ⟨1, 5⟩, h15P, rfl, ReflTransGen.single h15_16⟩
    · exact ⟨⟨2, 7⟩, by simp, rfl, ⟨1, 5⟩, h15P, rfl, (ReflTransGen.single h15_16).tail h16_27⟩

/-- In Figure 8 (`infiniteNbhdExampleGraph`), the neighbourhood of `5` is `{3, 4, 5, 6, 7}`. -/
theorem unboundedNbhdScheme_nbhd_five_infiniteNbhdExampleGraph :
    (unboundedNbhdScheme ParticleState).nbhd 5 infiniteNbhdExampleGraph = {3, 4, 5, 6, 7} := by
  simp

/-- Internal vertex set `{2.3, 1.4, 1.5, 1.6, 2.7}` of the extracted disk
`(unboundedNbhdScheme ParticleState).disk 5 infiniteNbhdExampleGraph` (Figure 8b). -/
@[simp] theorem unboundedNbhdScheme_disk_five_internal :
    ((unboundedNbhdScheme ParticleState).disk 5 infiniteNbhdExampleGraph).internal =
      {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨2, 7⟩} := by
  have hnb := unboundedNbhdScheme_nbhd_five_infiniteNbhdExampleGraph
  rw [NeighbourhoodScheme.disk_def, hnb]
  ext u
  simp only [CausalGraph.inducePos_internal, infiniteNbhdExampleGraph_internal,
    Set.mem_inter_iff, Name.mem_liftPos_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hp⟩ ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hp ⊢,
    fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩

/-- Border vertex set `{2.2, 1.8}` of the extracted disk
`(unboundedNbhdScheme ParticleState).disk 5 infiniteNbhdExampleGraph` (Figure 8b,
`figs/infinite_neighbourhood.png`). -/
@[simp] theorem unboundedNbhdScheme_disk_five_border :
    ((unboundedNbhdScheme ParticleState).disk 5 infiniteNbhdExampleGraph).border =
      {⟨2, 2⟩, ⟨1, 8⟩} := by
  have hnb := unboundedNbhdScheme_nbhd_five_infiniteNbhdExampleGraph
  have hI : (infiniteNbhdExampleGraph.inducePos {3, 4, 5, 6, 7}).internal =
      {⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩, ⟨2, 7⟩} := by
    have h := unboundedNbhdScheme_disk_five_internal
    rwa [NeighbourhoodScheme.disk_def, hnb] at h
  rw [NeighbourhoodScheme.disk_def, hnb]
  ext w
  rw [(infiniteNbhdExampleGraph.inducePos {3, 4, 5, 6, 7}).mem_border_iff,
    CausalGraph.inducePos_edges, ← CausalGraph.inducePos_internal, hI,
    infiniteNbhdExampleGraph_edges]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hnI, _, ⟨h, ht⟩, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hEq with rfl | rfl <;>
      simp at hnI ht ⊢
  · rcases h with rfl | rfl
    · exact ⟨by simp, (⟨⟨2, 3⟩, .l⟩, ⟨⟨2, 2⟩, .r⟩), by simp, Or.inr rfl⟩
    · exact ⟨by simp, (⟨⟨1, 8⟩, .l⟩, ⟨⟨2, 7⟩, .r⟩), by simp, Or.inl rfl⟩

/-! ### 4. Unbounded Neighbourhood Size across `psClosedFamily` -/

private def rayDir (n : ℕ) (k : ℤ) : Bool :=
  if 0 ≤ k ∧ k < n then true
  else if k = -1 then false
  else decide (Even k)

private lemma rayDir_eventually_alternating (n : ℕ) :
    ∃ a b : ℤ, ∀ k : ℤ, k < a ∨ b ≤ k → rayDir n k = decide (Even k) := by
  refine ⟨-1, n, fun k hk ↦ ?_⟩
  dsimp only [rayDir]; split_ifs <;> first | rfl | omega

/-- Parametric family of bi-infinite line graphs over `PUnit` exhibiting a directed forward ray
from `⟨0, 0⟩` through `⟨0, n⟩`, with `⟨0, 0⟩` as a past vertex. -/
def directedRayLineGraph (n : ℕ) : CausalGraph ℤ Port2 PUnit :=
  lineGraph (rayDir n) (rayDir_eventually_alternating n) (fun _ ↦ PUnit.unit)

private lemma directedRayLineGraph_internal (n : ℕ) :
    (directedRayLineGraph n).internal = {u | u.time = 0} :=
  lineGraph_internal _ _ _

private lemma directedRayLineGraph_edges (n : ℕ) :
    (directedRayLineGraph n).edges = {e | ∃ k : ℤ,
      if rayDir n k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)} :=
  lineGraph_edges _ _ _

/-- Every `directedRayLineGraph n` lies in `psClosedFamily PUnit`. -/
theorem directedRayLineGraph_mem_psClosedFamily (n : ℕ) :
    directedRayLineGraph n ∈ psClosedFamily PUnit :=
  lineGraph_mem_psClosedFamily (rayDir n) (rayDir_eventually_alternating n) _

private lemma zero_mem_directedRayLineGraph_past (n : ℕ) :
    (⟨0, 0⟩ : Name ℤ) ∈ (directedRayLineGraph n).past := by
  rw [(directedRayLineGraph n).mem_past_iff, directedRayLineGraph_internal]
  refine ⟨rfl, fun v hv ↦ ?_⟩
  obtain ⟨_, _, he⟩ := (directedRayLineGraph n).adj_iff.mp hv
  rw [directedRayLineGraph_edges] at he
  obtain ⟨k, hk⟩ := he
  by_cases hd : rayDir n k = true <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
  · have hk1 : k = -1 := by have h := congrArg (·.2.vertex.pos) hk.symm; dsimp at h; omega
    subst hk1; simp [rayDir] at hd
  · have hk0 : k = 0 := by have h := congrArg (·.2.vertex.pos) hk.symm; dsimp at h; omega
    subst hk0; dsimp only [rayDir] at hd
    split_ifs at hd
    · exact absurd hd (by decide)
    · omega
    · exact absurd hd (by decide)

/-- Every `directedRayLineGraph n` lies in `(unboundedNbhdScheme PUnit).dom 0`. -/
theorem directedRayLineGraph_mem_dom_zero (n : ℕ) :
    directedRayLineGraph n ∈ (unboundedNbhdScheme PUnit).dom 0 :=
  ⟨directedRayLineGraph_mem_psClosedFamily n,
    Name.pos_mem_posSet (zero_mem_directedRayLineGraph_past n)⟩

/-- Every position `k ≤ n` belongs to `(unboundedNbhdScheme PUnit).nbhd 0 (directedRayLineGraph n)`.
-/
theorem mem_nbhd_zero_directedRayLineGraph {n k : ℕ} (hk : k ≤ n) :
    (k : ℤ) ∈ (unboundedNbhdScheme PUnit).nbhd 0 (directedRayLineGraph n) := by
  have hI : ∀ m : ℕ, (⟨0, (m : ℤ)⟩ : Name ℤ) ∈ (directedRayLineGraph n).internal := fun m ↦ by
    rw [directedRayLineGraph_internal]; rfl
  have hpath : ∀ m : ℕ, m ≤ n →
      ReflTransGen (internalAdj (directedRayLineGraph n)) ⟨0, 0⟩ ⟨0, (m : ℤ)⟩ := fun m hm ↦ by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      refine (ih (Nat.le_of_succ_le hm)).tail ⟨hI m, hI (m + 1), ?_⟩
      refine (directedRayLineGraph n).adj_iff.mpr ⟨.r, .l, ?_⟩
      rw [directedRayLineGraph_edges]
      refine ⟨(m : ℤ), ?_⟩
      have hd : rayDir n (m : ℤ) = true := by
        dsimp only [rayDir]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h
      simp [hd, Nat.cast_add, Nat.cast_one]
  rw [unboundedNbhdScheme_nbhd, mem_unboundedNbhdPos_iff]
  exact ⟨⟨0, (k : ℤ)⟩, hI k, rfl, ⟨0, 0⟩, zero_mem_directedRayLineGraph_past n, rfl, hpath k hk⟩

/-- Unboundedness of `unboundedNbhdScheme`: for every `n : ℕ`, there exists a causal graph
`G ∈ (unboundedNbhdScheme PUnit).dom 0` whose neighbourhood at `0` contains `{0, 1, ..., n}`. -/
theorem unboundedNbhdScheme_unbounded :
    ∀ n : ℕ, ∃ G ∈ (unboundedNbhdScheme PUnit).dom 0,
      ∀ k ≤ n, (k : ℤ) ∈ (unboundedNbhdScheme PUnit).nbhd 0 G :=
  fun n ↦ ⟨directedRayLineGraph n, directedRayLineGraph_mem_dom_zero n,
    fun _ hk ↦ mem_nbhd_zero_directedRayLineGraph hk⟩

end Papers.arxiv_2609_25188
