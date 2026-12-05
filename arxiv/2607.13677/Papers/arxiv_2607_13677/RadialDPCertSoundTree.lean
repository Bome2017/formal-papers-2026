module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialDPCert

import Mathlib.Tactic.Linarith

/-!
# Spanning-Tree & Ancestor-Info Soundness for `RadialDPCert`

This module performs Steps 1–6 of the soundness proof of `RadialDPCert` (`main.tex:1250-1390`):
1. `RadialMapEnv` and `exists_radialMapEnv`: unpacks `planarMapCert_sound` together with canonical
   cyclic dart sequences `rotDart v k` and `faceDart f k`.
2. `RadialCompTD` and `exists_radialCompTD`: for every `≤ p`-color subset `s` and every connected
   component `K` of `R(G)[color⁻¹(I)]`, reconstructs a verified `SpanningTD` of height
   `planarTreeHeight p`, proves `hface_loop` (face prefix-OR soundness), and proves exact equality
   between each certified `ancInfo` and `FinAncInfo.ofLocalAncInfo (planarLocalAncInfo ...)`.

Step 7 (cyclic child extraction and bottom-up DP verification `radialCert_sound`) lives in
`RadialDPCertSound.lean`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section RadialCertSoundTree

/-- Unpacked combinatorial planar map and canonical cyclic dart sequences extracted from an
accepted `RadialCert` assignment. -/
structure RadialMapEnv {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (id : V → ℕ) {p : ℕ} (proto : DPProto p)
    (cert : V → RadialCert proto) where
  /-- Reconstructed combinatorial planar map on `G`. -/
  M : PlanarMap G
  /-- Certified dart record for each dart `d : G.Dart`. -/
  dRec : G.Dart → DartRec (NodePayload proto) (DartAuxRec proto)
  /-- Injective face identifier map. -/
  faceIdFn : Face M → ℕ × ℕ
  /-- Face-level `NodePayload`. -/
  facePayload : Face M → NodePayload proto
  /-- Injectivity of `faceIdFn`. -/
  faceId_inj : Function.Injective faceIdFn
  /-- Outgoing dart lookup matches `dRec`. -/
  rec_out : ∀ d : G.Dart,
    edgeOutDart (id d.fst) (id d.snd) (cert d.fst).pmap (cert d.snd).pmap = some (dRec d)
  /-- Incoming dart lookup matches `dRec`. -/
  rec_in : ∀ d : G.Dart,
    edgeInDart (id d.snd) (id d.fst) (cert d.snd).pmap (cert d.fst).pmap = some (dRec d)
  /-- Rotation index bound, next neighbor ID, and cyclic step. -/
  rot_spec : ∀ d : G.Dart,
    (dRec d).rotIdx < G.degree d.fst ∧
    id (M.rot d).snd = (dRec d).rotNextId ∧
    (dRec (M.rot d)).rotIdx = ((dRec d).rotIdx + 1) % G.degree d.fst
  /-- Rotation index injectivity at each vertex. -/
  rot_inj : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst → (dRec d₁).rotIdx = (dRec d₂).rotIdx → d₁ = d₂
  /-- Face metadata invariants on every dart. -/
  face_spec : ∀ d : G.Dart,
    (dRec d).faceId = faceIdFn (faceOf M d) ∧
    (dRec d).faceData = facePayload (faceOf M d) ∧
    0 < (dRec d).faceLen ∧ (dRec d).faceIdx < (dRec d).faceLen ∧
    (dRec (M.facePerm d)).faceIdx = ((dRec d).faceIdx + 1) % (dRec d).faceLen ∧
    (dRec (M.facePerm d)).faceLen = (dRec d).faceLen
  /-- Every vertex has positive degree. -/
  deg_pos : ∀ v : V, 0 < G.degree v
  /-- Neighbor finset image cardinality equals degree. -/
  card_nbr : ∀ [DecidableEq (RadialCert proto)] (v : V),
    ((G.neighborFinset v).image fun u ↦ (id u, cert u)).card = G.degree v
  /-- Canonical `k`-th outgoing dart around vertex `v`. -/
  rotDart : V → ℕ → G.Dart
  /-- Tail of `rotDart v k` is `v`. -/
  rotDart_fst : ∀ v k, (rotDart v k).fst = v
  /-- Rotation index of `rotDart v k` is `k` for `k < G.degree v`. -/
  rotDart_idx : ∀ v k, k < G.degree v → (dRec (rotDart v k)).rotIdx = k
  /-- `M.rot` advances `rotDart v k` to `rotDart v (k + 1)`. -/
  rotDart_next : ∀ v k, M.rot (rotDart v k) = rotDart v (k + 1)
  /-- Every dart appears in `rotDart d.fst`. -/
  rotDart_mem : ∀ d : G.Dart, ∃ k < G.degree d.fst, rotDart d.fst k = d
  /-- Common boundary length of face `f`. -/
  faceLenFn : Face M → ℕ
  /-- Face length is positive. -/
  faceLen_pos : ∀ f : Face M, 0 < faceLenFn f
  /-- Dart `faceLen` agrees with `faceLenFn (faceOf M d)`. -/
  faceLen_eq : ∀ d : G.Dart, (dRec d).faceLen = faceLenFn (faceOf M d)
  /-- Canonical `k`-th dart around face `f`. -/
  faceDart : Face M → ℕ → G.Dart
  /-- Face of `faceDart f k` is `f`. -/
  faceDart_face : ∀ f k, faceOf M (faceDart f k) = f
  /-- Face index of `faceDart f k` is `k` for `k < faceLenFn f`. -/
  faceDart_idx : ∀ f k, k < faceLenFn f → (dRec (faceDart f k)).faceIdx = k
  /-- `M.facePerm` advances `faceDart f k` to `faceDart f (k + 1)`. -/
  faceDart_next : ∀ f k, M.facePerm (faceDart f k) = faceDart f (k + 1)
  /-- Every dart appears in `faceDart (faceOf M d)`. -/
  faceDart_mem : ∀ d : G.Dart, ∃ k < faceLenFn (faceOf M d), faceDart (faceOf M d) k = d

/-- Combined vertex/face payload in `RadialMapEnv`. -/
@[expose]
def RadialMapEnv.payload {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    (E : RadialMapEnv G id proto cert) :
    V ⊕ Face E.M → NodePayload proto :=
  Sum.elim (fun v ↦ (cert v).node) E.facePayload

/-- Vertex branch of `RadialMapEnv.payload`. -/
@[simp]
theorem RadialMapEnv.payload_inl {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    (E : RadialMapEnv G id proto cert) (v : V) :
    E.payload (.inl v) = (cert v).node :=
  rfl

/-- Face branch of `RadialMapEnv.payload`. -/
@[simp]
theorem RadialMapEnv.payload_inr {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    (E : RadialMapEnv G id proto cert) (f : Face E.M) :
    E.payload (.inr f) = E.facePayload f :=
  rfl

/-- Combined vertex/face low-treedepth color in `RadialMapEnv`. -/
@[expose]
def RadialMapEnv.color {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    (E : RadialMapEnv G id proto cert) (x : V ⊕ Face E.M) :
    Fin (planarColorNum p) :=
  (E.payload x).color

/-- Extract `RadialMapEnv` from an accepted `RadialCert` assignment. -/
theorem exists_radialMapEnv {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {id : V → ℕ} (hid : Function.Injective id)
    {p : ℕ} (proto : DPProto p) [DecidableEq (RadialCert proto)] (cert : V → RadialCert proto)
    (hacc : ∀ v : V,
      RadialLocalOK proto (id v) (cert v) ((G.neighborFinset v).image fun u ↦ (id u, cert u))) :
    Nonempty (RadialMapEnv G id proto cert) := by
  let _ : DecidableEq (NodePayload proto) := Classical.decEq _
  let _ : DecidableEq (DartAuxRec proto) := Classical.decEq _
  have hpmap_acc : ∀ v : V,
      checkPlanarMapCert (id v) (cert v).pmap
        ((G.neighborFinset v).image fun u ↦ (id u, (cert u).pmap)) = true := fun v ↦ by
    have h0 := (hacc v).1
    dsimp only at h0
    have himg : (((G.neighborFinset v).image fun u ↦ (id u, cert u)).image
        fun q ↦ (q.1, q.2.pmap)) =
        (G.neighborFinset v).image fun u ↦ (id u, (cert u).pmap) := by
      ext ⟨i, c⟩; simp
    rwa [himg] at h0
  obtain ⟨M, dRec, faceIdFn, facePayload, hrec_out, hrec_in,
      hrot, hrot_inj', hfid_inj, hface, hface_uniq, _, _⟩ :=
    planarMapCert_sound hconn hid (fun v ↦ (cert v).pmap) hpmap_acc
  have hrot_inj : ∀ {d₁ d₂ : G.Dart}, d₁.fst = d₂.fst → (dRec d₁).rotIdx = (dRec d₂).rotIdx →
      d₁ = d₂ := fun {d₁ d₂} hfst hidx ↦ hrot_inj' d₁.fst d₁ d₂ rfl hfst.symm hidx
  have hcard_nbr : ∀ [DecidableEq (RadialCert proto)] (v : V),
      ((G.neighborFinset v).image fun u ↦ (id u, cert u)).card = G.degree v := fun v ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ hid (congrArg Prod.fst h)),
      G.card_neighborFinset_eq_degree v]
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have h0 := (checkPlanarMapCert_iff _ _ _).mp (hpmap_acc v)
    have hc : ((G.neighborFinset v).image fun u ↦ (id u, (cert u).pmap)).card = G.degree v := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hid (congrArg Prod.fst h)),
        G.card_neighborFinset_eq_degree v]
    rw [hc] at h0; exact h0.1
  have hrot_ex0 : ∀ v : V, ∃ d₀ : G.Dart, d₀.fst = v ∧ (dRec d₀).rotIdx = 0 := fun v ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree v]; exact hdeg_pos v)
    let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
    have hpow_fst : ∀ (k : ℕ) (e : G.Dart), ((M.rot ^ k) e).fst = e.fst := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst, ih]
    have hpow_idx : ∀ (k : ℕ) (e : G.Dart),
        (dRec ((M.rot ^ k) e)).rotIdx = ((dRec e).rotIdx + k) % G.degree e.fst := fun k ↦ by
      induction k with
      | zero => intro e; simpa using (Nat.mod_eq_of_lt (hrot e).1).symm
      | succ k ih =>
        intro e
        rw [pow_succ', Equiv.Perm.mul_apply, (hrot _).2.2, hpow_fst, ih,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    let step := (G.degree v - (dRec d).rotIdx) % G.degree v
    refine ⟨(M.rot ^ step) d, hpow_fst step d, ?_⟩
    rw [hpow_idx step d]
    have h1 : (dRec d).rotIdx < G.degree v := (hrot d).1
    dsimp only [step]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (dRec d).rotIdx + (G.degree v - (dRec d).rotIdx) = G.degree v by omega, Nat.mod_self]
  let rotDart (v : V) (k : ℕ) : G.Dart := (M.rot ^ k) (hrot_ex0 v).choose
  have hrotDart_fst : ∀ v k, (rotDart v k).fst = v := fun v k ↦ by
    induction k with
    | zero => exact (hrot_ex0 v).choose_spec.1
    | succ k ih => dsimp only [rotDart]; rw [pow_succ', Equiv.Perm.mul_apply, M.rot_fst]; exact ih
  have hrotDart_idx : ∀ v k, k < G.degree v → (dRec (rotDart v k)).rotIdx = k := fun v k hk ↦ by
    induction k with
    | zero => exact (hrot_ex0 v).choose_spec.2
    | succ k ih =>
      dsimp only [rotDart]
      rw [pow_succ', Equiv.Perm.mul_apply, (hrot _).2.2, hrotDart_fst v k, ih (by omega),
        Nat.mod_eq_of_lt hk]
  have hrotDart_next : ∀ v k, M.rot (rotDart v k) = rotDart v (k + 1) := fun v k ↦ by
    dsimp only [rotDart]; rw [pow_succ', Equiv.Perm.mul_apply]
  have hrotDart_mem : ∀ d : G.Dart, ∃ k < G.degree d.fst, rotDart d.fst k = d := fun d ↦
    ⟨(dRec d).rotIdx, (hrot d).1,
      hrot_inj (hrotDart_fst d.fst _) (hrotDart_idx d.fst _ (hrot d).1)⟩
  let faceRoot (f : Face M) : G.Dart := (hface_uniq f).choose
  have hfaceRoot_spec : ∀ f, faceOf M (faceRoot f) = f ∧ (dRec (faceRoot f)).faceIdx = 0 :=
    fun f ↦ (hface_uniq f).choose_spec.1
  have hface_len_same : ∀ {d₁ d₂ : G.Dart}, faceOf M d₁ = faceOf M d₂ →
      (dRec d₁).faceLen = (dRec d₂).faceLen := by
    intro d₁ d₂ hEq
    obtain ⟨k, hk⟩ := (faceOf_eq_iff M).mp hEq
    have hpow : ∀ (m : ℕ) (e : G.Dart), (dRec ((M.facePerm ^ m) e)).faceLen = (dRec e).faceLen :=
      fun m ↦ by
        induction m with
        | zero => intro _; rfl
        | succ m ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, (hface _).2.2.2.2.2, ih]
    let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
    rw [← hk, perm_zpow_mod_period M.facePerm d₁ k, hpow]
  let faceLenFn (f : Face M) : ℕ := (dRec (faceRoot f)).faceLen
  have hfaceLen_eq : ∀ d : G.Dart, (dRec d).faceLen = faceLenFn (faceOf M d) := fun d ↦
    hface_len_same (hfaceRoot_spec (faceOf M d)).1.symm
  have hfaceLen_pos : ∀ f : Face M, 0 < faceLenFn f := fun f ↦ (hface (faceRoot f)).2.2.1
  let faceDart (f : Face M) (k : ℕ) : G.Dart := (M.facePerm ^ k) (faceRoot f)
  have hfaceDart_face : ∀ f k, faceOf M (faceDart f k) = f := fun f k ↦ by
    induction k with
    | zero => exact (hfaceRoot_spec f).1
    | succ k ih =>
      dsimp only [faceDart]; rw [pow_succ', Equiv.Perm.mul_apply, faceOf_facePerm]; exact ih
  have hfaceDart_idx : ∀ f k, k < faceLenFn f → (dRec (faceDart f k)).faceIdx = k := fun f k hk ↦ by
    induction k with
    | zero => exact (hfaceRoot_spec f).2
    | succ k ih =>
      dsimp only [faceDart]
      rw [pow_succ', Equiv.Perm.mul_apply, (hface _).2.2.2.2.1, hfaceLen_eq, hfaceDart_face f k,
        ih (by omega), Nat.mod_eq_of_lt hk]
  have hfaceDart_next : ∀ f k, M.facePerm (faceDart f k) = faceDart f (k + 1) := fun f k ↦ by
    dsimp only [faceDart]; rw [pow_succ', Equiv.Perm.mul_apply]
  have hfaceDart_mem : ∀ d : G.Dart, ∃ k < faceLenFn (faceOf M d),
      faceDart (faceOf M d) k = d := fun d ↦ by
    set f := faceOf M d
    have hlt : (dRec d).faceIdx < faceLenFn f := by rw [← hfaceLen_eq]; exact (hface d).2.2.2.1
    refine ⟨(dRec d).faceIdx, hlt, ?_⟩
    have hpow_f : ∀ (k : ℕ) (e : G.Dart), faceOf M ((M.facePerm ^ k) e) = faceOf M e := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, faceOf_facePerm, ih]
    have hpow_idx : ∀ (k : ℕ) (e : G.Dart),
        (dRec ((M.facePerm ^ k) e)).faceIdx = ((dRec e).faceIdx + k) % faceLenFn (faceOf M e) :=
      fun k ↦ by
        induction k with
        | zero =>
          intro e; have := (hface e).2.2.2.1; rw [hfaceLen_eq] at this
          simpa using (Nat.mod_eq_of_lt this).symm
        | succ k ih =>
          intro e
          rw [pow_succ', Equiv.Perm.mul_apply, (hface _).2.2.2.2.1, hfaceLen_eq, hpow_f, ih e,
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    let step := (faceLenFn f - (dRec d).faceIdx) % faceLenFn f
    have hz : ∀ e : G.Dart, faceOf M e = f → (dRec e).faceIdx = (dRec d).faceIdx →
        (M.facePerm ^ step) e = faceRoot f := by
      intro e he hidx
      refine (hface_uniq f).choose_spec.2 _ ⟨by rw [hpow_f, he], ?_⟩
      rw [hpow_idx step e, he, hidx]
      dsimp only [step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show (dRec d).faceIdx + (faceLenFn f - (dRec d).faceIdx) = faceLenFn f by omega,
        Nat.mod_self]
    exact (M.facePerm ^ step).injective
      ((hz (faceDart f (dRec d).faceIdx) (hfaceDart_face f _) (hfaceDart_idx f _ hlt)).trans
        (hz d rfl rfl).symm)
  exact ⟨⟨M, dRec, faceIdFn, facePayload, hfid_inj, hrec_out, hrec_in, hrot, @hrot_inj, hface,
    hdeg_pos, @hcard_nbr, rotDart, hrotDart_fst, hrotDart_idx, hrotDart_next, hrotDart_mem,
    faceLenFn, hfaceLen_pos, hfaceLen_eq, faceDart, hfaceDart_face, hfaceDart_idx,
    hfaceDart_next, hfaceDart_mem⟩⟩

/-- Component-level spanning-TD and verified ancestor-info bundle for a single `≤ p`-color
component `K` of `R(G)`. -/
structure RadialCompTD {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    (E : RadialMapEnv G id proto cert)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent)
    where
  /-- Certified `TDNodeRec` extracted for every node in `K`. -/
  nodeRec :
    {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp} → TDNodeRec proto
  /-- `payload x` has `entries s = some (nodeRec x)`. -/
  nodeRec_eq : ∀ x, (E.payload x.1).entries s = some (nodeRec x)
  /-- Membership of `entries s` iff `color x ∈ I`. -/
  mem_some : ∀ x : V ⊕ Face E.M,
    ((E.payload x).entries s).isSome ↔ E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2
  /-- Spanning-tree parent pointer on `K`. -/
  tdParent :
    {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp} →
    Option {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}
  /-- Unique spanning-tree root in `K`. -/
  root :
    {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}
  /-- Parent strictly decreases level. -/
  level_parent_lt : ∀ v u, tdParent v = some u → (nodeRec u).1 < (nodeRec v).1
  /-- Every edge in `K` joins ancestor-comparable nodes. -/
  edge_comparable : ∀ ⦃u v⦄, ((augRadialGraph E.M).induce _).Adj u v →
    IsForestAncestor tdParent u v ∨ IsForestAncestor tdParent v u
  /-- Root has no parent. -/
  parent_root : tdParent root = none
  /-- Root lies at level `0`. -/
  level_root : (nodeRec root).1.1 = 0
  /-- Every non-root node has an adjacent parent one level higher. -/
  parent_of_ne_root : ∀ v, v ≠ root →
    ∃ par, tdParent v = some par ∧ ((augRadialGraph E.M).induce _).Adj v par ∧
      (nodeRec par).1.1 + 1 = (nodeRec v).1.1
  /-- Parent-child consistency along every spanning-tree edge. -/
  par_spec : ∀ {x par}, tdParent x = some par →
    (augRadialGraph E.M).Adj x.1 par.1 ∧
    ParentChildMatch (nodeIdOf id E.faceIdFn par.1) (nodeRec par) (nodeRec x)
  /-- Recovering `tdParent x = some par` from matching `parentId` when `x ≠ root`. -/
  par_of_id : ∀ {x par}, x ≠ root →
    nodeIdOf id E.faceIdFn par.1 = (nodeRec x).2.parentId → tdParent x = some par
  /-- Soundness of the face prefix-OR loop along `E.faceDart f 0, ..., L - 1`. -/
  face_loop : ∀ (f : Face E.M) (hfK : (Sum.inr f : V ⊕ Face E.M) ∈
      {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}),
    let recF := nodeRec ⟨.inr f, hfK⟩
    ∀ k < E.faceLenFn f,
      ∃ fAux : FaceSlotAux proto recF.1.1,
        (E.dRec (E.faceDart f k)).aux.faceSlot s = some ⟨recF.1, fAux⟩ ∧
        (fAux.seenParent = true ↔
          ∃ j ≤ k, recF.2.parentDart =
            ((id (E.faceDart f j).fst, id (E.faceDart f j).snd), false)) ∧
        (∀ i : Fin recF.1.1, fAux.seenAnc i = true ↔
          ∃ j ≤ k, vertNodeId (id (E.faceDart f j).fst) = recF.2.ancInfo.anc i.castSucc)
  /-- Exact equality between certified `ancInfo` and `planarLocalAncInfo`. -/
  ancInfo_eq :
    let S : SpanningTD ((augRadialGraph E.M).induce _) (planarTreeHeight p) :=
      { td := ⟨tdParent, fun x ↦ (nodeRec x).1, level_parent_lt, edge_comparable⟩
        root := root
        parent_root := parent_root
        level_root := level_root
        parent_of_ne_root := parent_of_ne_root }
    ∀ x, (nodeRec x).2.ancInfo =
      FinAncInfo.ofLocalAncInfo
        ((planarLocalAncInfo E.M (fun i ↦ (S.ancAtChild x i).1)).map
          (nodeIdOf id E.faceIdFn) isVertNat)
  /-- Root acceptance check holds at `root`. -/
  root_ok : proto.checkRoot (proto.tabCast level_root (nodeRec root).2.tab)

/-- Underlying `SpanningTD` of a `RadialCompTD`, with `level x` definitionally equal to
`(C.nodeRec x).1`. -/
@[expose]
def RadialCompTD.toSpanningTD {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    {E : RadialMapEnv G id proto cert}
    {s : Fin (colorSubsets (planarColorNum p) p).length}
    {K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent}
    (C : RadialCompTD E s K) :
    SpanningTD
      ((augRadialGraph E.M).induce
        {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
          ⟨x, hx⟩ ∈ K.supp})
      (planarTreeHeight p) where
  td := ⟨C.tdParent, fun x ↦ (C.nodeRec x).1, C.level_parent_lt, C.edge_comparable⟩
  root := C.root
  parent_root := C.parent_root
  level_root := C.level_root
  parent_of_ne_root := C.parent_of_ne_root

/-- Construct `RadialCompTD` (Steps 2–6 of soundness) for any `≤ p`-color subset `s` and
connected component `K`. -/
theorem exists_radialCompTD {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    {p : ℕ} (proto : DPProto p) [DecidableEq (RadialCert proto)] (cert : V → RadialCert proto)
    (hacc : ∀ v : V,
      RadialLocalOK proto (id v) (cert v) ((G.neighborFinset v).image fun u ↦ (id u, cert u)))
    (E : RadialMapEnv G id proto cert)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent) :
    Nonempty (RadialCompTD E s K) := by
  let M := E.M
  let _ : DecidableEq (Face M) := Classical.decEq _
  let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
  let H_I := (augRadialGraph M).induce {x : V ⊕ Face M | E.color x ∈ I}
  let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : E.color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
  let _ : DecidableEq KSet := Classical.decEq _
  let nodeId : V ⊕ Face M → ℕ := nodeIdOf id E.faceIdFn
  have hnode_inj : Function.Injective nodeId := nodeIdOf_injective hid E.faceId_inj
  -- Step 2: Extract `nodeRec x : TDNodeRec proto` for every `x ∈ KSet`.
  have hmem_some : ∀ x : V ⊕ Face M, ((E.payload x).entries s).isSome ↔ E.color x ∈ I := fun x ↦ by
    cases x with
    | inl v => exact ((hacc v).2 s).1
    | inr f =>
      let d := E.faceDart f 0
      have hdf : faceOf E.M d = f := E.faceDart_face f 0
      have h1c := ((hacc d.fst).2 s).2.2.1 (id d.snd, cert d.snd)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset d.fst d.snd).mpr d.adj))
        (E.dRec d) (E.rec_out d)
      simpa [I, RadialMapEnv.payload, RadialMapEnv.color, (E.face_spec d).2.1, hdf] using h1c.1
  let nodeRec (x : KSet) : TDNodeRec proto :=
    Option.get ((E.payload x.1).entries s) ((hmem_some x.1).mpr x.2.choose)
  have hnodeRec_eq : ∀ x : KSet, (E.payload x.1).entries s = some (nodeRec x) := fun x ↦
    (Option.some_get _).symm
  -- Step 3: Edge root-agreement and comparability on `KSet`.
  have hedge_ok : ∀ {x y : KSet}, (augRadialGraph M).Adj x.1 y.1 →
      (nodeRec x).2.rootId = (nodeRec y).2.rootId ∧
      ((∃ i, (nodeRec y).2.ancInfo.anc i = nodeId x.1) ∨
       (∃ i, (nodeRec x).2.ancInfo.anc i = nodeId y.1)) := by
    intro x y hxy
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    cases x with
    | inl u =>
      cases y with
      | inl w =>
        have hadj : G.Adj u w := hxy
        have hloc := ((hacc u).2 s).2.1 (nodeRec ⟨.inl u, hx⟩) (hnodeRec_eq ⟨.inl u, hx⟩)
        exact hloc.2.2.2.2.2.2.1 (id w, cert w)
          (Finset.mem_image_of_mem _ ((G.mem_neighborFinset u w).mpr hadj))
          (nodeRec ⟨.inl w, hy⟩) (hnodeRec_eq ⟨.inl w, hy⟩)
      | inr f =>
        obtain ⟨d, hdf, hdu⟩ := (vertexIncidentFace_iff M).mp hxy
        subst hdu
        have hloc := ((hacc d.fst).2 s).2.1 (nodeRec ⟨.inl d.fst, hx⟩)
          (hnodeRec_eq ⟨.inl d.fst, hx⟩)
        have hres := hloc.2.2.2.2.2.2.2.1 (id d.snd, cert d.snd)
          (Finset.mem_image_of_mem _ ((G.mem_neighborFinset d.fst d.snd).mpr d.adj))
          (E.dRec d) (E.rec_out d) (nodeRec ⟨.inr f, hy⟩)
          (by rw [(E.face_spec d).2.1, hdf]; exact hnodeRec_eq ⟨.inr f, hy⟩)
        simpa [nodeId, M, (E.face_spec d).1, hdf] using hres
    | inr f =>
      cases y with
      | inl u =>
        obtain ⟨d, hdf, hdu⟩ := (vertexIncidentFace_iff M).mp hxy
        subst hdu
        have hloc := ((hacc d.fst).2 s).2.1 (nodeRec ⟨.inl d.fst, hy⟩)
          (hnodeRec_eq ⟨.inl d.fst, hy⟩)
        have hres := hloc.2.2.2.2.2.2.2.1 (id d.snd, cert d.snd)
          (Finset.mem_image_of_mem _ ((G.mem_neighborFinset d.fst d.snd).mpr d.adj))
          (E.dRec d) (E.rec_out d) (nodeRec ⟨.inr f, hx⟩)
          (by rw [(E.face_spec d).2.1, hdf]; exact hnodeRec_eq ⟨.inr f, hx⟩)
        rw [(E.face_spec d).1, hdf] at hres
        exact ⟨hres.1.symm, hres.2.symm⟩
      | inr g => exact (augRadialGraph_adj_inr_inr M f g hxy).elim
  have hroot_const : ∀ x y : KSet, (nodeRec x).2.rootId = (nodeRec y).2.rootId := by
    intro x y
    have hreach : H_I.Reachable ⟨x.1, x.2.choose⟩ ⟨y.1, y.2.choose⟩ :=
      ConnectedComponent.exact (x.2.choose_spec.trans y.2.choose_spec.symm)
    obtain ⟨w⟩ := hreach
    suffices ∀ {a b : {z : V ⊕ Face M | E.color z ∈ I}} (q : H_I.Walk a b)
        (ha : a ∈ K.supp), (nodeRec ⟨a.1, a.2, ha⟩).2.rootId =
          (nodeRec ⟨b.1, b.2, by
            rw [ConnectedComponent.mem_supp_iff] at ha ⊢
            exact (ConnectedComponent.sound ⟨q⟩).symm.trans ha⟩).2.rootId from
      this w x.2.choose_spec
    intro a b q ha
    induction q with
    | nil => rfl
    | @cons u v _ huv q' ih =>
      have hv : v ∈ K.supp := by
        rw [ConnectedComponent.mem_supp_iff] at ha ⊢
        exact (ConnectedComponent.sound (Adj.reachable huv)).symm.trans ha
      exact (hedge_ok (x := ⟨u.1, u.2, ha⟩) (y := ⟨v.1, v.2, hv⟩) huv).1.trans (ih hv)
  -- Face prefix-OR loop along `E.faceDart f 0, ..., L - 1`.
  have hface_loop : ∀ (f : Face M) (hfK : (Sum.inr f : V ⊕ Face M) ∈ KSet),
      let recF := nodeRec ⟨.inr f, hfK⟩
      ∀ k < E.faceLenFn f,
        ∃ fAux : FaceSlotAux proto recF.1.1,
          (E.dRec (E.faceDart f k)).aux.faceSlot s = some ⟨recF.1, fAux⟩ ∧
          (fAux.seenParent = true ↔
            ∃ j ≤ k, recF.2.parentDart =
              ((id (E.faceDart f j).fst, id (E.faceDart f j).snd), false)) ∧
          (∀ i : Fin recF.1.1, fAux.seenAnc i = true ↔
            ∃ j ≤ k, vertNodeId (id (E.faceDart f j).fst) = recF.2.ancInfo.anc i.castSucc) := by
    intro f hfK recF k
    induction k with
    | zero =>
      intro hk
      let d0 := E.faceDart f 0
      have hd0_f : faceOf M d0 = f := E.faceDart_face f 0
      have hd0_idx : (E.dRec d0).faceIdx = 0 := E.faceDart_idx f 0 hk
      have h1c := ((hacc d0.fst).2 s).2.2.1 (id d0.snd, cert d0.snd)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset d0.fst d0.snd).mpr d0.adj))
        (E.dRec d0) (E.rec_out d0)
      obtain ⟨_, fAux, haux, hbase⟩ := h1c.2 recF
        (by rw [(E.face_spec d0).2.1, hd0_f]; exact hnodeRec_eq ⟨.inr f, hfK⟩)
      obtain ⟨hsp, hsa, _⟩ := hbase hd0_idx
      refine ⟨fAux, haux, ?_, fun i ↦ ?_⟩
      · rw [hsp, decide_eq_true_eq]
        exact ⟨fun h ↦ ⟨0, le_rfl, h⟩, fun ⟨j, hj, h⟩ ↦ by
          have hj0 : j = 0 := by omega
          subst hj0; exact h⟩
      · rw [hsa i, decide_eq_true_eq]
        exact ⟨fun h ↦ ⟨0, le_rfl, h⟩, fun ⟨j, hj, h⟩ ↦ by
          have hj0 : j = 0 := by omega
          subst hj0; exact h⟩
    | succ k ih =>
      intro hk
      obtain ⟨fAux, haux, hsp_prev, hsa_prev⟩ := ih (by omega)
      let dk := E.faceDart f k
      let dk1 := E.faceDart f (k + 1)
      have hdk_f : faceOf M dk = f := E.faceDart_face f k
      have hdk_idx : (E.dRec dk).faceIdx = k := E.faceDart_idx f k (by omega)
      have hdk_len : (E.dRec dk).faceLen = E.faceLenFn f := by rw [E.faceLen_eq, hdk_f]
      have h1d := ((hacc dk.snd).2 s).2.2.2 (id dk.fst, cert dk.fst)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dk.snd dk.fst).mpr dk.adj.symm))
        (E.dRec dk) (E.dRec dk.symm) (E.rec_in dk) (E.rec_out dk.symm)
        recF (by rw [(E.face_spec dk).2.1, hdk_f]; exact hnodeRec_eq ⟨.inr f, hfK⟩)
      obtain ⟨fAux0, haux0, hstep_f, _⟩ := h1d
      have hfAux_eq : fAux0 = fAux := eq_of_heq
        (Sigma.mk.inj_iff.mp (Option.some.inj (haux0.symm.trans haux))).2
      subst hfAux_eq
      obtain ⟨q', hq', hqid, rNext, hrNext, fAux', haux', hsp', hsa', _⟩ :=
        hstep_f (by rw [hdk_idx, hdk_len]; exact hk)
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq'
      have hw'_eq : w' = dk1.snd := by
        have h1 : id w' = id (M.facePerm dk).snd := hqid.trans (E.rot_spec dk.symm).2.1.symm
        rw [E.faceDart_next f k] at h1; exact hid h1
      have hdk1_fst : dk1.fst = dk.snd := by
        have := M.facePerm_fst dk; rwa [E.faceDart_next f k] at this
      have hrNext_eq : rNext = E.dRec dk1 := by
        have ho := E.rec_out dk1
        have hr' : edgeOutDart (id dk1.fst) (id dk1.snd) (cert dk1.fst).pmap (cert dk1.snd).pmap =
            some rNext := by rwa [hdk1_fst, ← hw'_eq]
        exact Option.some.inj (hr'.symm.trans ho)
      subst hrNext_eq
      dsimp only [dk1] at hdk1_fst hw'_eq
      refine ⟨fAux', haux', ?_, fun i ↦ ?_⟩
      · rw [hsp', Bool.or_eq_true, decide_eq_true_eq, hsp_prev, ← hdk1_fst]
        dsimp only
        rw [hw'_eq]
        constructor
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by omega, h⟩
          · exact ⟨k + 1, le_rfl, h⟩
        · rintro ⟨j, hj, h⟩
          by_cases hjk : j ≤ k
          · exact Or.inl ⟨j, hjk, h⟩
          · have hjeq : j = k + 1 := by omega
            subst hjeq; exact Or.inr h
      · rw [hsa' i, Bool.or_eq_true, decide_eq_true_eq, hsa_prev i, ← hdk1_fst]
        constructor
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, by omega, h⟩
          · exact ⟨k + 1, le_rfl, h⟩
        · rintro ⟨j, hj, h⟩
          by_cases hjk : j ≤ k
          · exact Or.inl ⟨j, hjk, h⟩
          · have hjeq : j = k + 1 := by omega
            subst hjeq; exact Or.inr h
  -- Step 4: Verify root-vs-parent property for every `x : KSet`.
  have hroot_or_parent : ∀ x : KSet,
      if h0 : (nodeRec x).1.1 = 0 then
        (nodeRec x).2.rootId = nodeId x.1 ∧ (nodeRec x).2.parentId = nodeId x.1 ∧
        proto.checkRoot (proto.tabCast h0 (nodeRec x).2.tab)
      else
        (nodeRec x).2.rootId ≠ nodeId x.1 ∧
        ∃ par : KSet, (augRadialGraph M).Adj x.1 par.1 ∧
          ParentChildMatch (nodeId par.1) (nodeRec par) (nodeRec x) := by
    intro x
    rcases x with ⟨x, hx⟩
    cases x with
    | inl v =>
      have hloc := ((hacc v).2 s).2.1 (nodeRec ⟨.inl v, hx⟩) (hnodeRec_eq ⟨.inl v, hx⟩)
      have hrp := hloc.2.2.2.2.2.1
      by_cases h0 : (nodeRec ⟨.inl v, hx⟩).1.1 = 0
      · rw [dite_eq_left h0] at hrp ⊢; exact hrp
      · rw [dite_eq_right h0] at hrp ⊢
        refine ⟨hrp.1, ?_⟩
        have hbr := hrp.2
        by_cases hpd : (nodeRec ⟨.inl v, hx⟩).2.parentDart.2 = true
        · rw [ite_eq_left hpd] at hbr
          obtain ⟨q, hq, _, recW, hrecW, hpm⟩ := hbr
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          have hw_col : E.color (.inl w) ∈ I :=
            (hmem_some (.inl w)).mp (Option.isSome_iff_exists.mpr ⟨recW, hrecW⟩)
          have hw_K : (⟨.inl w, hw_col⟩ : {z | E.color z ∈ I}) ∈ K.supp := by
            have h1 := hx.choose_spec
            rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
            have hadj_H : H_I.Adj ⟨.inl v, hx.choose⟩ ⟨.inl w, hw_col⟩ :=
              (augRadialGraph_adj_inl_inl M v w).mpr hadj
            exact (ConnectedComponent.sound (Adj.reachable hadj_H)).symm.trans h1
          have hrecW_eq : recW = nodeRec ⟨.inl w, hw_col, hw_K⟩ :=
            Option.some.inj (hrecW.symm.trans (hnodeRec_eq ⟨.inl w, hw_col, hw_K⟩))
          subst hrecW_eq
          exact ⟨⟨.inl w, hw_col, hw_K⟩, hadj, hpm⟩
        · rw [ite_eq_right hpd] at hbr
          obtain ⟨q, hq, _, r, hr, recF, hrecF, hpm⟩ := hbr
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          let d : G.Dart := ⟨(v, w), hadj⟩
          have hr_eq : r = E.dRec d := Option.some.inj (hr.symm.trans (E.rec_out d))
          subst hr_eq
          set f := faceOf M d
          have hrecF' : (E.payload (.inr f)).entries s = some recF := by
            simpa [RadialMapEnv.payload, (E.face_spec d).2.1, f] using hrecF
          have hf_col : E.color (.inr f) ∈ I := (hmem_some (.inr f)).mp (by simp [hrecF'])
          have hadj_vf : (augRadialGraph M).Adj (.inl v) (.inr f) := vertexIncidentFace_fst M d
          have hf_K : (⟨.inr f, hf_col⟩ : {z | E.color z ∈ I}) ∈ K.supp := by
            have h1 := hx.choose_spec
            rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
            have hadj_H : H_I.Adj ⟨.inl v, hx.choose⟩ ⟨.inr f, hf_col⟩ := hadj_vf
            exact (ConnectedComponent.sound (Adj.reachable hadj_H)).symm.trans h1
          have hrecF_eq : recF = nodeRec ⟨.inr f, hf_col, hf_K⟩ :=
            Option.some.inj (hrecF'.symm.trans (hnodeRec_eq ⟨.inr f, hf_col, hf_K⟩))
          subst hrecF_eq
          refine ⟨⟨.inr f, hf_col, hf_K⟩, hadj_vf, ?_⟩
          simpa [nodeId, (E.face_spec d).1, f] using hpm
    | inr f =>
      set L := E.faceLenFn f
      have hL : 0 < L := E.faceLen_pos f
      let dL := E.faceDart f (L - 1)
      have hdL_f : faceOf M dL = f := E.faceDart_face f (L - 1)
      have hdL_idx : (E.dRec dL).faceIdx = L - 1 :=
        E.faceDart_idx f (L - 1) (Nat.sub_lt hL (by omega))
      have hdL_len : (E.dRec dL).faceLen = L := by rw [E.faceLen_eq, hdL_f]
      obtain ⟨fAux, haux, hsp, _⟩ := hface_loop f hx (L - 1) (Nat.sub_lt hL (by omega))
      have h1d := ((hacc dL.snd).2 s).2.2.2 (id dL.fst, cert dL.fst)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dL.snd dL.fst).mpr dL.adj.symm))
        (E.dRec dL) (E.dRec dL.symm) (E.rec_in dL) (E.rec_out dL.symm)
        (nodeRec ⟨.inr f, hx⟩)
        (by rw [(E.face_spec dL).2.1, hdL_f]; exact hnodeRec_eq ⟨.inr f, hx⟩)
      obtain ⟨fAux0, haux0, _, hlast⟩ := h1d
      have hfAux_eq : fAux0 = fAux := eq_of_heq
        (Sigma.mk.inj_iff.mp (Option.some.inj (haux0.symm.trans haux))).2
      subst hfAux_eq
      have hfin := hlast (by rw [hdL_idx, hdL_len]; exact Nat.sub_add_cancel hL)
      have hrp := hfin.2.2.2.2.2.1
      by_cases h0 : (nodeRec ⟨.inr f, hx⟩).1.1 = 0
      · rw [dite_eq_left h0] at hrp ⊢
        simpa [nodeId, M, (E.face_spec dL).1, hdL_f] using hrp
      · rw [dite_eq_right h0] at hrp ⊢
        refine ⟨by simpa [nodeId, M, (E.face_spec dL).1, hdL_f] using hrp.1, ?_⟩
        obtain ⟨j, _, hjpd⟩ := hsp.mp hrp.2
        let dj := E.faceDart f j
        have hdj_f : faceOf M dj = f := E.faceDart_face f j
        have h1c := ((hacc dj.fst).2 s).2.2.1 (id dj.snd, cert dj.snd)
          (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dj.fst dj.snd).mpr dj.adj))
          (E.dRec dj) (E.rec_out dj)
        obtain ⟨hpar_f, _⟩ := h1c.2 (nodeRec ⟨.inr f, hx⟩)
          (by rw [(E.face_spec dj).2.1, hdj_f]; exact hnodeRec_eq ⟨.inr f, hx⟩)
        obtain ⟨recV, hrecV, hpm⟩ := hpar_f (by omega) hjpd
        have hv_col : E.color (.inl dj.fst) ∈ I :=
          (hmem_some (.inl dj.fst)).mp (Option.isSome_iff_exists.mpr ⟨recV, hrecV⟩)
        have hadj_fv : (augRadialGraph M).Adj (.inr f) (.inl dj.fst) := by
          have := vertexIncidentFace_fst M dj; rwa [hdj_f] at this
        have hv_K : (⟨.inl dj.fst, hv_col⟩ : {z | E.color z ∈ I}) ∈ K.supp := by
          have h1 := hx.choose_spec
          rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
          have hadj_H : H_I.Adj ⟨.inr f, hx.choose⟩ ⟨.inl dj.fst, hv_col⟩ := hadj_fv
          exact (ConnectedComponent.sound (Adj.reachable hadj_H)).symm.trans h1
        have hrecV_eq : recV = nodeRec ⟨.inl dj.fst, hv_col, hv_K⟩ :=
          Option.some.inj (hrecV.symm.trans (hnodeRec_eq ⟨.inl dj.fst, hv_col, hv_K⟩))
        subst hrecV_eq
        exact ⟨⟨.inl dj.fst, hv_col, hv_K⟩, hadj_fv, hpm⟩
  -- Step 5: Construct unique root `r0 : KSet` and `S : SpanningTD`.
  have hex_root : ∃ r0 : KSet, (nodeRec r0).1.1 = 0 := by
    obtain ⟨x0, hx0⟩ := K.nonempty_supp
    have hclimb : ∀ (m : ℕ) (x : KSet),
        (nodeRec x).1.1 = m → ∃ r0 : KSet, (nodeRec r0).1.1 = 0 := by
      intro m
      induction m with
      | zero => intro x hx; exact ⟨x, hx⟩
      | succ m ih =>
        intro x hx
        have hrp := hroot_or_parent x
        rw [dite_eq_right (by omega : ¬ (nodeRec x).1.1 = 0)] at hrp
        obtain ⟨par, _, _, _, hlev, _⟩ := hrp.2
        exact ih par (by omega)
    exact hclimb _ ⟨x0.1, x0.2, hx0⟩ rfl
  let r0 : KSet := hex_root.choose
  have hr0_lev : (nodeRec r0).1.1 = 0 := hex_root.choose_spec
  have hr0_spec : (nodeRec r0).2.rootId = nodeId r0.1 ∧
      proto.checkRoot (proto.tabCast hr0_lev (nodeRec r0).2.tab) := by
    have hrp := hroot_or_parent r0
    rw [dite_eq_left hr0_lev] at hrp
    exact ⟨hrp.1, hrp.2.2⟩
  have hlev0_iff : ∀ x : KSet, (nodeRec x).1.1 = 0 ↔ x = r0 := fun x ↦ by
    constructor
    · intro h0
      have hrp := hroot_or_parent x
      rw [dite_eq_left h0] at hrp
      exact Subtype.ext (hnode_inj (hrp.1.symm.trans ((hroot_const x r0).trans hr0_spec.1)))
    · rintro rfl; exact hr0_lev
  have hpar_ex : ∀ x : KSet, x ≠ r0 →
      ∃ par : KSet, (augRadialGraph M).Adj x.1 par.1 ∧
        ParentChildMatch (nodeId par.1) (nodeRec par) (nodeRec x) := fun x hne ↦ by
    have h0 : (nodeRec x).1.1 ≠ 0 := fun h ↦ hne ((hlev0_iff x).mp h)
    have hrp := hroot_or_parent x
    rw [dite_eq_right h0] at hrp
    exact hrp.2
  let parentFn : KSet → Option KSet := fun x ↦
    if h : x = r0 then none else some (hpar_ex x h).choose
  have hpar_spec : ∀ {x par : KSet}, parentFn x = some par →
      (augRadialGraph M).Adj x.1 par.1 ∧
        ParentChildMatch (nodeId par.1) (nodeRec par) (nodeRec x) := by
    intro x par hp
    dsimp only [parentFn] at hp
    by_cases hx : x = r0
    · simp [hx] at hp
    · rw [dite_eq_right hx] at hp
      have heq : (hpar_ex x hx).choose = par := Option.some.inj hp
      rw [← heq]; exact (hpar_ex x hx).choose_spec
  have hpar_of_id : ∀ {x par : KSet}, x ≠ r0 → nodeId par.1 = (nodeRec x).2.parentId →
      parentFn x = some par := by
    intro x par hx hid_p
    have hsp := (hpar_ex x hx).choose_spec
    have hp_eq : (hpar_ex x hx).choose = par :=
      Subtype.ext (hnode_inj (hsp.2.2.1.symm.trans hid_p.symm))
    simp [parentFn, hx, hp_eq]
  have hself_anc : ∀ x : KSet,
      (nodeRec x).2.ancInfo.anc (Fin.last (nodeRec x).1.1) = nodeId x.1 := by
    intro x
    rcases x with ⟨x, hx'⟩
    cases x with
    | inl v => exact (((hacc v).2 s).2.1 (nodeRec ⟨.inl v, hx'⟩) (hnodeRec_eq ⟨.inl v, hx'⟩)).1
    | inr f =>
      set L := E.faceLenFn f; have hL := E.faceLen_pos f
      let dL := E.faceDart f (L - 1)
      have h1d := ((hacc dL.snd).2 s).2.2.2 (id dL.fst, cert dL.fst)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dL.snd dL.fst).mpr dL.adj.symm))
        (E.dRec dL) (E.dRec dL.symm) (E.rec_in dL) (E.rec_out dL.symm)
        (nodeRec ⟨.inr f, hx'⟩)
        (by rw [(E.face_spec dL).2.1, E.faceDart_face f (L - 1)]; exact hnodeRec_eq ⟨.inr f, hx'⟩)
      obtain ⟨_, _, _, hlast⟩ := h1d
      have hdL_f : faceOf E.M dL = f := E.faceDart_face f (L - 1)
      have hfin := hlast (by
        rw [E.faceDart_idx f (L - 1) (Nat.sub_lt hL (by omega)), E.faceLen_eq,
          hdL_f]; exact Nat.sub_add_cancel hL)
      simpa [nodeId, (E.face_spec dL).1, hdL_f] using hfin.1
  have hanc_eq_ancestor : ∀ (m : ℕ) (x : KSet) (hx : (nodeRec x).1.1 = m),
      (∀ i : Fin (m + 1), ∃ a : KSet, IsForestAncestor parentFn a x ∧
        (nodeRec a).1.1 = i.1 ∧
        (nodeRec x).2.ancInfo.anc (Fin.cast (by omega) i) = nodeId a.1) := by
    intro m
    induction m with
    | zero =>
      intro x hx i
      have hi0 : i.1 = 0 := by omega
      refine ⟨x, isForestAncestor_refl parentFn x, by omega, ?_⟩
      have hfin : (Fin.cast (by omega) i : Fin ((nodeRec x).1.1 + 1)) =
          Fin.last (nodeRec x).1.1 := Fin.ext (by simp [hx])
      rw [hfin]; exact hself_anc x
    | succ m ih =>
      intro x hx i
      have hne : x ≠ r0 := fun h ↦ by rw [h, hr0_lev] at hx; omega
      obtain ⟨par, hp_eq⟩ : ∃ par, parentFn x = some par :=
        ⟨(hpar_ex x hne).choose, by simp [parentFn, hne]⟩
      obtain ⟨_, _, _, hlev, hcopy⟩ := hpar_spec hp_eq
      by_cases hilt : i.1 < m + 1
      · obtain ⟨a, ha_anc, ha_lev, ha_id⟩ := ih par (by omega) ⟨i.1, hilt⟩
        refine ⟨a, ha_anc.trans (isForestAncestor_of_parent hp_eq), ha_lev, ?_⟩
        have hcp := hcopy.1 ⟨i.1, by omega⟩
        have hfin1 : (Fin.cast hlev ⟨i.1, by omega⟩).castSucc = Fin.cast (by omega) i :=
          Fin.ext rfl
        have hfin2 : (⟨i.1, by omega⟩ : Fin ((nodeRec par).1.1 + 1)) =
            Fin.cast (by omega) (⟨i.1, hilt⟩ : Fin (m + 1)) := Fin.ext rfl
        rw [← hfin1, hcp, hfin2, ha_id]
      · have hilast : i.1 = m + 1 := by omega
        refine ⟨x, isForestAncestor_refl parentFn x, by omega, ?_⟩
        have hfin : (Fin.cast (by omega) i : Fin ((nodeRec x).1.1 + 1)) =
            Fin.last (nodeRec x).1.1 := Fin.ext (by simp [hx, hilast])
        rw [hfin]; exact hself_anc x
  let S : SpanningTD ((augRadialGraph M).induce KSet) (planarTreeHeight p) :=
    { td :=
        { parent := parentFn
          level := fun x ↦ (nodeRec x).1
          level_parent_lt := fun v u hvu ↦ by
            obtain ⟨_, _, _, hlev, _⟩ := hpar_spec hvu
            omega
          edge_comparable := fun {u v} huv ↦ by
            rcases (hedge_ok huv).2 with ⟨i, hi⟩ | ⟨i, hi⟩
            · obtain ⟨a, ha_anc, _, ha_id⟩ := hanc_eq_ancestor (nodeRec v).1.1 v rfl i
              have hau : a = u := Subtype.ext (hnode_inj (ha_id.symm.trans hi))
              subst hau; exact Or.inl ha_anc
            · obtain ⟨a, ha_anc, _, ha_id⟩ := hanc_eq_ancestor (nodeRec u).1.1 u rfl i
              have hav : a = v := Subtype.ext (hnode_inj (ha_id.symm.trans hi))
              subst hav; exact Or.inr ha_anc }
      root := r0
      parent_root := by simp [parentFn]
      level_root := hr0_lev
      parent_of_ne_root := fun v hne ↦ by
        obtain ⟨hadj, _, _, hlev, _⟩ := (hpar_ex v hne).choose_spec
        exact ⟨(hpar_ex v hne).choose, by simp [parentFn, hne], hadj, hlev⟩ }
  -- Step 6: Prove exact equality of `(nodeRec x).2.ancInfo` with `planarLocalAncInfo`.
  have hanc_uniq : ∀ (m : ℕ) (x a : KSet) (hx : (nodeRec x).1.1 = m),
      IsForestAncestor parentFn a x →
      ∀ i : Fin ((nodeRec x).1.1 + 1), (nodeRec a).1.1 = i.1 → a = S.ancAtChild x i := by
    intro m
    induction m with
    | zero =>
      intro x a hx ha_anc i hi
      rw [SpanningTD.ancAtChild_eq, dite_eq_right (by change ¬ i.1 < (nodeRec x).1.1; omega)]
      by_contra hne
      have := S.td.level_lt_of_ancestor ha_anc hne
      change (nodeRec a).1.1 < (nodeRec x).1.1 at this; omega
    | succ m ih =>
      intro x a hx ha_anc i hi
      by_cases hilt : i.1 < (nodeRec x).1.1
      · have hne : x ≠ r0 := fun h ↦ by rw [h, hr0_lev] at hx; omega
        obtain ⟨par, hp_eq⟩ : ∃ par, parentFn x = some par :=
          ⟨(hpar_ex x hne).choose, by simp [parentFn, hne]⟩
        obtain ⟨_, _, _, hlev, _⟩ := hpar_spec hp_eq
        have ha_ne : a ≠ x := fun h ↦ by rw [h] at hi; omega
        have ha_par : IsForestAncestor parentFn a par := by
          rw [isForestAncestor_iff] at ha_anc ⊢
          rcases Relation.ReflTransGen.cases_tail ha_anc with rfl | ⟨p', hp'a, hp'x⟩
          · exact (ha_ne rfl).elim
          · have : p' = par := Option.some.inj (hp'x.symm.trans hp_eq)
            rwa [← this]
        have h1 := ih par a (by omega) ha_par ⟨i.1, by omega⟩ hi
        rw [SpanningTD.ancAtChild_eq] at h1
        rw [SpanningTD.ancAtChild_eq, dite_eq_left hilt]
        have hch := S.ancAt_child_eq hp_eq ⟨i.1, hilt⟩
        rw [hch]
        exact h1
      · rw [SpanningTD.ancAtChild_eq, dite_eq_right hilt]
        by_contra hne
        have := S.td.level_lt_of_ancestor ha_anc hne
        change (nodeRec a).1.1 < (nodeRec x).1.1 at this; omega
  have hanc_vec : ∀ x : KSet, (nodeRec x).2.ancInfo.anc =
      fun i : Fin ((nodeRec x).1.1 + 1) ↦ nodeId (S.ancAtChild x i).1 := by
    intro x
    funext i
    obtain ⟨a, ha_anc, ha_lev, ha_id⟩ := hanc_eq_ancestor (nodeRec x).1.1 x rfl i
    have hfin_eq : (Fin.cast (by omega) i : Fin ((nodeRec x).1.1 + 1)) = i := Fin.ext rfl
    rw [hfin_eq] at ha_id
    rw [ha_id, hanc_uniq (nodeRec x).1.1 x a rfl ha_anc i ha_lev]
  have hancInfo_eq : ∀ x : KSet,
      (nodeRec x).2.ancInfo =
        FinAncInfo.ofLocalAncInfo
          ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map nodeId isVertNat) := by
    have hrow_last : ∀ (x : KSet),
        let t := (nodeRec x).1.1
        let A := (nodeRec x).2.ancInfo
        let P := (planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map nodeId isVertNat
        (A.adjRad (Fin.last t) (Fin.last t) = P.adjRad (Fin.last t) (Fin.last t) ∧
         A.adjG (Fin.last t) (Fin.last t) = P.adjG (Fin.last t) (Fin.last t) ∧
         A.edgeFaces (Fin.last t) (Fin.last t) = P.edgeFaces (Fin.last t) (Fin.last t)) ∧
        (∀ i : Fin t,
          A.adjRad i.castSucc (Fin.last t) = P.adjRad i.castSucc (Fin.last t) ∧
          A.adjRad (Fin.last t) i.castSucc = P.adjRad (Fin.last t) i.castSucc ∧
          A.adjG i.castSucc (Fin.last t) = P.adjG i.castSucc (Fin.last t) ∧
          A.adjG (Fin.last t) i.castSucc = P.adjG (Fin.last t) i.castSucc ∧
          A.edgeFaces i.castSucc (Fin.last t) = P.edgeFaces i.castSucc (Fin.last t) ∧
          A.edgeFaces (Fin.last t) i.castSucc = P.edgeFaces (Fin.last t) i.castSucc) := by
      intro x
      set t := (nodeRec x).1.1
      set A := (nodeRec x).2.ancInfo
      set ancX : Fin (t + 1) → V ⊕ Face M := fun i ↦ (S.ancAtChild x i).1
      have hlast_anc : ancX (Fin.last t) = x.1 := by
        dsimp only [ancX]
        rw [SpanningTD.ancAtChild_eq, dite_eq_right (by change ¬ t < t; omega)]
      have hanc_i : ∀ k : Fin (t + 1), A.anc k = nodeId (ancX k) := fun k ↦
        congrFun (hanc_vec x) k
      have hdiag_P :
          ((planarLocalAncInfo M ancX).map nodeId isVertNat).adjRad (Fin.last t) (Fin.last t) =
            false ∧
          ((planarLocalAncInfo M ancX).map nodeId isVertNat).adjG (Fin.last t) (Fin.last t) =
            false ∧
          ((planarLocalAncInfo M ancX).map nodeId isVertNat).edgeFaces (Fin.last t) (Fin.last t) =
            [] := by
        have hradF : (planarLocalAncInfo M ancX).adjRad (Fin.last t) (Fin.last t) = false :=
          Bool.eq_false_iff.mpr fun h ↦
            (radialGraph M).loopless.irrefl _ ((planarLocalAncInfo_adjRad _ _ _).mp h)
        have hGF : (planarLocalAncInfo M ancX).adjG (Fin.last t) (Fin.last t) = false :=
          Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
            exact G.loopless.irrefl u (Sum.inl.inj (hu.symm.trans hw) ▸ hadj)
        have hefF : (planarLocalAncInfo M ancX).edgeFaces (Fin.last t) (Fin.last t) = [] :=
          planarLocalAncInfo_edgeFaces_of_adjG_false hGF
        simp [hradF, hGF, hefF]
      rcases x with ⟨x, hx⟩
      cases x with
      | inl v =>
        have hloc := ((hacc v).2 s).2.1 (nodeRec ⟨.inl v, hx⟩) (hnodeRec_eq ⟨.inl v, hx⟩)
        refine ⟨⟨hloc.2.1.trans hdiag_P.1.symm, hloc.2.2.1.trans hdiag_P.2.1.symm,
            hloc.2.2.2.1.trans hdiag_P.2.2.symm⟩, fun i ↦ ?_⟩
        obtain ⟨hrad1, hrad2, hG1, hG2, hef_pos, hef_neg⟩ := hloc.2.2.2.2.1 i
        have hrad_eq : A.adjRad i.castSucc (Fin.last t) =
            (planarLocalAncInfo M ancX).adjRad i.castSucc (Fin.last t) := by
          apply Bool.eq_iff_iff.mpr
          rw [hrad1, planarLocalAncInfo_adjRad, hlast_anc]
          constructor
          · rintro ⟨q, hq, r, hr, hanc_eq⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
            let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
            have hr_eq : r = E.dRec d := Option.some.inj (hr.symm.trans (E.rec_out d))
            subst hr_eq
            have hax : ancX i.castSucc = .inr (faceOf M d) :=
              hnode_inj ((hanc_i i.castSucc).symm.trans
                (by simpa [nodeId, (E.face_spec d).1] using hanc_eq))
            rw [hax]
            exact (radialGraph_adj_inr_inl M (faceOf M d) v).mpr (vertexIncidentFace_fst M d)
          · intro hrad
            cases hax : ancX i.castSucc with
            | inl u => rw [hax] at hrad; exact (radialGraph_adj_inl_inl M u v hrad).elim
            | inr f =>
              rw [hax] at hrad
              obtain ⟨d, hdf, hdv⟩ := (vertexIncidentFace_iff M).mp hrad
              subst hdv
              refine ⟨(id d.snd, cert d.snd),
                Finset.mem_image_of_mem _ ((G.mem_neighborFinset d.fst d.snd).mpr d.adj),
                E.dRec d, E.rec_out d, ?_⟩
              rw [hanc_i i.castSucc, hax, (E.face_spec d).1, hdf]; rfl
        have hrad_sym : (planarLocalAncInfo M ancX).adjRad (Fin.last t) i.castSucc =
            (planarLocalAncInfo M ancX).adjRad i.castSucc (Fin.last t) := by
          apply Bool.eq_iff_iff.mpr
          simp only [planarLocalAncInfo_adjRad]
          exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
        have hG_eq : A.adjG i.castSucc (Fin.last t) =
            (planarLocalAncInfo M ancX).adjG i.castSucc (Fin.last t) := by
          apply Bool.eq_iff_iff.mpr
          rw [hG1, planarLocalAncInfo_adjG, hlast_anc]
          constructor
          · rintro ⟨q, hq, hanc_eq⟩
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
            have hax : ancX i.castSucc = .inl w :=
              hnode_inj ((hanc_i i.castSucc).symm.trans hanc_eq)
            exact ⟨w, v, hax, rfl, ((G.mem_neighborFinset v w).mp hw).symm⟩
          · rintro ⟨u, w, hu, hw, hadj⟩
            have hwv : w = v := Sum.inl.inj hw.symm; subst hwv
            refine ⟨(id u, cert u),
              Finset.mem_image_of_mem _ ((G.mem_neighborFinset w u).mpr hadj.symm), ?_⟩
            rw [hanc_i i.castSucc, hu]; rfl
        have hG_sym : (planarLocalAncInfo M ancX).adjG (Fin.last t) i.castSucc =
            (planarLocalAncInfo M ancX).adjG i.castSucc (Fin.last t) := by
          apply Bool.eq_iff_iff.mpr
          simp only [planarLocalAncInfo_adjG]
          exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩,
            fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩
        have hef_eq :
            A.edgeFaces i.castSucc (Fin.last t) =
              ((planarLocalAncInfo M ancX).edgeFaces i.castSucc (Fin.last t)).map nodeId ∧
            A.edgeFaces (Fin.last t) i.castSucc =
              ((planarLocalAncInfo M ancX).edgeFaces (Fin.last t) i.castSucc).map nodeId := by
          by_cases hex : ∃ q ∈ (G.neighborFinset v).image fun u ↦ (id u, cert u),
              A.anc i.castSucc = vertNodeId q.1
          · obtain ⟨q, hq, hanc_q⟩ := hex
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
            have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
            let dOut : G.Dart := ⟨(v, w), hadj⟩
            let dIn : G.Dart := ⟨(w, v), hadj.symm⟩
            have hax : ancX i.castSucc = .inl w :=
              hnode_inj ((hanc_i i.castSucc).symm.trans hanc_q)
            obtain ⟨hef1, hef2⟩ := hef_pos (id w, cert w)
              (Finset.mem_image_of_mem _ hw) hanc_q (E.dRec dOut) (E.dRec dIn)
              (E.rec_out dOut) (E.rec_in dIn)
            have hp1 := planarLocalAncInfo_edgeFaces_of_adj hax hlast_anc hadj.symm
            have hp2 := planarLocalAncInfo_edgeFaces_of_adj hlast_anc hax hadj
            have hsym_iff : faceNodeId (E.dRec dIn).faceId = faceNodeId (E.dRec dOut).faceId ↔
                faceOf M dIn = faceOf M dOut := by
              rw [(E.face_spec dIn).1, (E.face_spec dOut).1]
              exact ⟨fun h ↦ E.faceId_inj (faceNodeId_injective h), fun h ↦ by rw [h]⟩
            constructor
            · rw [hef1, hp1]
              split_ifs with h1 h2 h3
              · simp [dIn, M, (E.face_spec dIn).1, nodeId]
              · exact (h2 (hsym_iff.mp h1)).elim
              · exact (h1 (hsym_iff.mpr h3)).elim
              · simp [dIn, dOut, M, (E.face_spec dIn).1, (E.face_spec dOut).1, nodeId]
            · rw [hef2, hp2]
              split_ifs with h1 h2 h3
              · simp [dOut, M, (E.face_spec dOut).1, nodeId]
              · exact (h2 (hsym_iff.mp h1.symm).symm).elim
              · exact (h1 (hsym_iff.mpr h3.symm).symm).elim
              · simp [dIn, dOut, M, (E.face_spec dIn).1, (E.face_spec dOut).1, nodeId]
          · obtain ⟨hef1, hef2⟩ := hef_neg hex
            have hGF1 : (planarLocalAncInfo M ancX).adjG i.castSucc (Fin.last t) = false := by
              rw [← hG_eq]; exact Bool.eq_false_iff.mpr fun h ↦ hex (hG1.mp h)
            have hGF2 : (planarLocalAncInfo M ancX).adjG (Fin.last t) i.castSucc = false := by
              rw [hG_sym]; exact hGF1
            rw [hef1, hef2, planarLocalAncInfo_edgeFaces_of_adjG_false hGF1,
              planarLocalAncInfo_edgeFaces_of_adjG_false hGF2]
            exact ⟨rfl, rfl⟩
        exact ⟨hrad_eq.trans (LocalAncInfo.map_adjRad _ _ _ _ _).symm,
          (hrad2.trans (hrad_eq.trans hrad_sym.symm)).trans
            (LocalAncInfo.map_adjRad _ _ _ _ _).symm,
          hG_eq.trans (LocalAncInfo.map_adjG _ _ _ _ _).symm,
          (hG2.trans (hG_eq.trans hG_sym.symm)).trans (LocalAncInfo.map_adjG _ _ _ _ _).symm,
          hef_eq.1.trans (LocalAncInfo.map_edgeFaces _ _ _ _ _).symm,
          hef_eq.2.trans (LocalAncInfo.map_edgeFaces _ _ _ _ _).symm⟩
      | inr f =>
        set L := E.faceLenFn f; have hL := E.faceLen_pos f
        let dL := E.faceDart f (L - 1)
        have hdL_f : faceOf M dL = f := E.faceDart_face f (L - 1)
        obtain ⟨fAux, haux, _, hsa⟩ := hface_loop f hx (L - 1) (Nat.sub_lt hL (by omega))
        have h1d := ((hacc dL.snd).2 s).2.2.2 (id dL.fst, cert dL.fst)
          (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dL.snd dL.fst).mpr dL.adj.symm))
          (E.dRec dL) (E.dRec dL.symm) (E.rec_in dL) (E.rec_out dL.symm)
          (nodeRec ⟨.inr f, hx⟩)
          (by rw [(E.face_spec dL).2.1, hdL_f]; exact hnodeRec_eq ⟨.inr f, hx⟩)
        obtain ⟨fAux0, haux0, _, hlast⟩ := h1d
        have hfAux_eq : fAux0 = fAux := eq_of_heq
          (Sigma.mk.inj_iff.mp (Option.some.inj (haux0.symm.trans haux))).2
        rw [hfAux_eq] at hlast
        have hfin := hlast (by
          rw [E.faceDart_idx f (L - 1) (Nat.sub_lt hL (by omega)), E.faceLen_eq, hdL_f]
          exact Nat.sub_add_cancel hL)
        refine ⟨⟨hfin.2.1.trans hdiag_P.1.symm, hfin.2.2.1.trans hdiag_P.2.1.symm,
            hfin.2.2.2.1.trans hdiag_P.2.2.symm⟩, fun i ↦ ?_⟩
        obtain ⟨hr1, hr2, hG1, hG2, he1, he2⟩ := hfin.2.2.2.2.1 i
        have hrad_eq : fAux.seenAnc i =
            (planarLocalAncInfo M ancX).adjRad i.castSucc (Fin.last t) := by
          apply Bool.eq_iff_iff.mpr
          rw [hsa i, planarLocalAncInfo_adjRad, hlast_anc]
          constructor
          · rintro ⟨j, _, hj⟩
            let dj := E.faceDart f j
            have hax : ancX i.castSucc = .inl dj.fst :=
              hnode_inj ((hanc_i i.castSucc).symm.trans hj.symm)
            rw [hax]
            have := vertexIncidentFace_fst M dj
            rwa [E.faceDart_face f j] at this
          · intro hrad
            cases hax : ancX i.castSucc with
            | inr g => rw [hax] at hrad; exact (radialGraph_adj_inr_inr M g f hrad).elim
            | inl u =>
              rw [hax] at hrad
              obtain ⟨d, hdf, hdu⟩ := (vertexIncidentFace_iff M).mp hrad
              subst hdu
              obtain ⟨j, hjlt, hjeq⟩ := E.faceDart_mem d
              rw [hdf] at hjlt hjeq
              refine ⟨j, by omega, ?_⟩
              rw [hjeq, hanc_i i.castSucc, hax]; rfl
        have hrad_sym : (planarLocalAncInfo M ancX).adjRad (Fin.last t) i.castSucc =
            (planarLocalAncInfo M ancX).adjRad i.castSucc (Fin.last t) := by
          apply Bool.eq_iff_iff.mpr; simp only [planarLocalAncInfo_adjRad]
          exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
        have hGF1 : (planarLocalAncInfo M ancX).adjG i.castSucc (Fin.last t) = false :=
          Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨_, _, _, hw, _⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
            rw [hlast_anc] at hw; exact Sum.inl_ne_inr hw.symm
        have hGF2 : (planarLocalAncInfo M ancX).adjG (Fin.last t) i.castSucc = false :=
          Bool.eq_false_iff.mpr fun h ↦ by
            obtain ⟨_, _, hu, _, _⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
            rw [hlast_anc] at hu; exact Sum.inl_ne_inr hu.symm
        refine ⟨(hr1.trans hrad_eq).trans (LocalAncInfo.map_adjRad _ _ _ _ _).symm,
          (hr2.trans (hrad_eq.trans hrad_sym.symm)).trans
            (LocalAncInfo.map_adjRad _ _ _ _ _).symm,
          (hG1.trans hGF1.symm).trans (LocalAncInfo.map_adjG _ _ _ _ _).symm,
          (hG2.trans hGF2.symm).trans (LocalAncInfo.map_adjG _ _ _ _ _).symm, ?_, ?_⟩
        · rw [he1, LocalAncInfo.map_edgeFaces, planarLocalAncInfo_edgeFaces_of_adjG_false hGF1]; rfl
        · rw [he2, LocalAncInfo.map_edgeFaces, planarLocalAncInfo_edgeFaces_of_adjG_false hGF2]; rfl
    have hind_anc : ∀ (m : ℕ) (x : KSet), (nodeRec x).1.1 = m →
        (nodeRec x).2.ancInfo =
          FinAncInfo.ofLocalAncInfo
            ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map nodeId isVertNat) := by
      intro m
      induction m with
      | zero =>
        intro x hx
        obtain ⟨hdiag, _⟩ := hrow_last x
        apply FinAncInfo.ext
        · funext i
          rw [FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc, planarLocalAncInfo_anc]
          exact congrFun (hanc_vec x) i
        · funext i j
          have hi : i = Fin.last _ := Fin.ext (by omega)
          have hj : j = Fin.last _ := Fin.ext (by omega)
          subst hi; subst hj; exact hdiag.1
        · funext i j
          have hi : i = Fin.last _ := Fin.ext (by omega)
          have hj : j = Fin.last _ := Fin.ext (by omega)
          subst hi; subst hj; exact hdiag.2.1
        · funext i j
          have hi : i = Fin.last _ := Fin.ext (by omega)
          have hj : j = Fin.last _ := Fin.ext (by omega)
          subst hi; subst hj; exact hdiag.2.2
      | succ m ih =>
        intro x hx
        have hne : x ≠ r0 := fun h ↦ by rw [h, hr0_lev] at hx; omega
        obtain ⟨par, hp_eq⟩ : ∃ par, parentFn x = some par :=
          ⟨(hpar_ex x hne).choose, by simp [parentFn, hne]⟩
        obtain ⟨_, _, _, hlev, hcopy⟩ := hpar_spec hp_eq
        have hih := ih par (by omega)
        obtain ⟨hdiag, hlast_i⟩ := hrow_last x
        have hanc_sub : ∀ i : Fin ((nodeRec par).1.1 + 1),
            S.ancAtChild x (Fin.cast hlev i).castSucc = S.ancAtChild par i := fun i ↦ by
          have hi_lt : (Fin.cast hlev i).castSucc.1 < (nodeRec x).1.1 := by
            change i.1 < (nodeRec x).1.1; omega
          rw [SpanningTD.ancAtChild_eq, dite_eq_left hi_lt]
          have hch := S.ancAt_child_eq hp_eq ⟨(Fin.cast hlev i).castSucc.1, hi_lt⟩
          rw [hch, SpanningTD.ancAtChild_eq]
          split_ifs with h1 h2 h3
          · rfl
          · exact (h2 h1).elim
          · exact (h1 h3).elim
          · rfl
        have hsub_eq : ∀ i j : Fin ((nodeRec par).1.1 + 1),
            let i' := (Fin.cast hlev i).castSucc
            let j' := (Fin.cast hlev j).castSucc
            ((planarLocalAncInfo M (fun k ↦ (S.ancAtChild x k).1)).map
                nodeId isVertNat).adjRad i' j' =
              ((planarLocalAncInfo M (fun k ↦ (S.ancAtChild par k).1)).map
                nodeId isVertNat).adjRad i j ∧
            ((planarLocalAncInfo M (fun k ↦ (S.ancAtChild x k).1)).map
                nodeId isVertNat).adjG i' j' =
              ((planarLocalAncInfo M (fun k ↦ (S.ancAtChild par k).1)).map
                nodeId isVertNat).adjG i j ∧
            ((planarLocalAncInfo M (fun k ↦ (S.ancAtChild x k).1)).map
                nodeId isVertNat).edgeFaces i' j' =
              ((planarLocalAncInfo M (fun k ↦ (S.ancAtChild par k).1)).map
                nodeId isVertNat).edgeFaces i j := by
          intro i j i' j'
          have hi_eq : (S.ancAtChild x i').1 = (S.ancAtChild par i).1 :=
            congrArg Subtype.val (hanc_sub i)
          have hj_eq : (S.ancAtChild x j').1 = (S.ancAtChild par j).1 :=
            congrArg Subtype.val (hanc_sub j)
          refine ⟨?_, ?_, ?_⟩
          · simp only [LocalAncInfo.map_adjRad]
            apply Bool.eq_iff_iff.mpr; simp only [planarLocalAncInfo_adjRad, hi_eq, hj_eq]
          · simp only [LocalAncInfo.map_adjG]
            apply Bool.eq_iff_iff.mpr; simp only [planarLocalAncInfo_adjG, hi_eq, hj_eq]
          · simp only [LocalAncInfo.map_edgeFaces]; congr 1
            by_cases hG : (planarLocalAncInfo M (fun k ↦ (S.ancAtChild par k).1)).adjG i j = true
            · obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp hG
              rw [planarLocalAncInfo_edgeFaces_of_adj (hi_eq.trans hu) (hj_eq.trans hw) hadj,
                planarLocalAncInfo_edgeFaces_of_adj hu hw hadj]
            · have hGF : (planarLocalAncInfo M (fun k ↦ (S.ancAtChild par k).1)).adjG i j = false :=
                Bool.eq_false_iff.mpr hG
              have hGFx :
                  (planarLocalAncInfo M (fun k ↦ (S.ancAtChild x k).1)).adjG i' j' = false := by
                apply Bool.eq_false_iff.mpr; intro h
                obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG _ _ _).mp h
                exact hG ((planarLocalAncInfo_adjG _ _ _).mpr ⟨u, w, hi_eq ▸ hu, hj_eq ▸ hw, hadj⟩)
              rw [planarLocalAncInfo_edgeFaces_of_adjG_false hGFx,
                planarLocalAncInfo_edgeFaces_of_adjG_false hGF]
        apply FinAncInfo.ext
        · funext i
          rw [FinAncInfo.ofLocalAncInfo_anc, LocalAncInfo.map_anc, planarLocalAncInfo_anc]
          exact congrFun (hanc_vec x) i
        · funext i j
          cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => exact hdiag.1
            | cast j0 => exact (hlast_i j0).2.1
          | cast i0 =>
            cases j using Fin.lastCases with
            | last => exact (hlast_i i0).1
            | cast j0 =>
              let i1 : Fin ((nodeRec par).1.1 + 1) := Fin.cast hlev.symm i0
              let j1 : Fin ((nodeRec par).1.1 + 1) := Fin.cast hlev.symm j0
              have hi1 : (Fin.cast hlev i1).castSucc = i0.castSucc := Fin.ext rfl
              have hj1 : (Fin.cast hlev j1).castSucc = j0.castSucc := Fin.ext rfl
              rw [← hi1, ← hj1, hcopy.2.1 i1 j1, hih]
              exact (hsub_eq i1 j1).1.symm
        · funext i j
          cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => exact hdiag.2.1
            | cast j0 => exact (hlast_i j0).2.2.2.1
          | cast i0 =>
            cases j using Fin.lastCases with
            | last => exact (hlast_i i0).2.2.1
            | cast j0 =>
              let i1 : Fin ((nodeRec par).1.1 + 1) := Fin.cast hlev.symm i0
              let j1 : Fin ((nodeRec par).1.1 + 1) := Fin.cast hlev.symm j0
              have hi1 : (Fin.cast hlev i1).castSucc = i0.castSucc := Fin.ext rfl
              have hj1 : (Fin.cast hlev j1).castSucc = j0.castSucc := Fin.ext rfl
              rw [← hi1, ← hj1, hcopy.2.2.1 i1 j1, hih]
              exact (hsub_eq i1 j1).2.1.symm
        · funext i j
          cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => exact hdiag.2.2
            | cast j0 => exact (hlast_i j0).2.2.2.2.2
          | cast i0 =>
            cases j using Fin.lastCases with
            | last => exact (hlast_i i0).2.2.2.2.1
            | cast j0 =>
              let i1 : Fin ((nodeRec par).1.1 + 1) := Fin.cast hlev.symm i0
              let j1 : Fin ((nodeRec par).1.1 + 1) := Fin.cast hlev.symm j0
              have hi1 : (Fin.cast hlev i1).castSucc = i0.castSucc := Fin.ext rfl
              have hj1 : (Fin.cast hlev j1).castSucc = j0.castSucc := Fin.ext rfl
              rw [← hi1, ← hj1, hcopy.2.2.2 i1 j1, hih]
              exact (hsub_eq i1 j1).2.2.symm
    exact fun x ↦ hind_anc (nodeRec x).1.1 x rfl
  exact ⟨⟨nodeRec, hnodeRec_eq, hmem_some, parentFn, r0, S.td.level_parent_lt, S.td.edge_comparable,
    S.parent_root, S.level_root, S.parent_of_ne_root, @hpar_spec, @hpar_of_id, hface_loop,
    hancInfo_eq, hr0_spec.2⟩⟩

end RadialCertSoundTree

end Papers.arxiv_2607_13677
