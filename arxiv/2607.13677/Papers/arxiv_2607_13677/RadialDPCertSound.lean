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

public import Papers.arxiv_2607_13677.RadialDPCertSoundTree

import Mathlib.Tactic.Linarith

/-!
# Soundness of Parametric 1-Round Treedepth-DP Certification on `R(G)`

Completes Step 7 of the soundness proof of `RadialDPCert` (`main.tex:1250-1390`): building on
`RadialDPCertSoundTree` (`exists_radialMapEnv`, `exists_radialCompTD`), proves `radialCert_sound`
by extracting `Nodup` child lists and verified bottom-up DP prefix-merge chains around every vertex
and every face via `optionPrefixChain_sound`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section RadialCertSound

/-- Helper: `filterMap id` of a list of options is `Nodup` when any two indices carrying the same
`some u` are equal. -/
private lemma filterMap_id_nodup_of_inj {α : Type*} {L : List (Option α)}
    (hinj : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (a : α),
      L[i]'hi = some a → L[j]'hj = some a → i = j) :
    (L.filterMap id).Nodup := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have htl : (tl.filterMap id).Nodup := ih fun i j hi hj a ha hb ↦
      Nat.succ.inj (hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) a ha hb)
    cases hd with
    | none => simpa using htl
    | some a =>
      simp only [List.filterMap_cons, id_eq, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, htl⟩
      obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hmem
      cases o with
      | none => simp at hoid
      | some b =>
        have hab : b = a := Option.some.inj hoid; subst hab
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
        have h0 := hinj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) b rfl hget
        omega

/-- Map an optional component node to its cast DP table at level `t + 1`. -/
private def liftTabOpt {KSet : Type*} {p : ℕ} (proto : DPProto p)
    (nodeRec : KSet → TDNodeRec proto) (t : ℕ) : Option KSet → Option (proto.Tab (t + 1))
  | none => none
  | some u =>
    if h : (nodeRec u).1.1 = t + 1 then some (proto.tabCast h (nodeRec u).2.tab) else none

/-- Length preservation of `liftTabOpt` under `List.filterMap id`. -/
private lemma filterMap_liftTabOpt_length {KSet : Type*} {p : ℕ} (proto : DPProto p)
    (nodeRec : KSet → TDNodeRec proto) (t : ℕ) (L : List (Option KSet))
    (hL : ∀ u, some u ∈ L → (nodeRec u).1.1 = t + 1) :
    ((L.map (liftTabOpt proto nodeRec t)).filterMap id).length = (L.filterMap id).length := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [List.map_cons, liftTabOpt, List.filterMap_cons, id_eq]
      exact ih fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)
    | some u =>
      have hu1 : (nodeRec u).1.1 = t + 1 := hL u List.mem_cons_self
      simp only [List.map_cons, liftTabOpt, dite_eq_left hu1, List.filterMap_cons, id_eq,
        List.length_cons]
      exact congrArg Nat.succ (ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw))

/-- Elementwise formula for `liftTabOpt` under `List.filterMap id`. -/
private lemma filterMap_liftTabOpt_getElem {KSet : Type*} {p : ℕ} (proto : DPProto p)
    (nodeRec : KSet → TDNodeRec proto) (t : ℕ) (L : List (Option KSet))
    (hL : ∀ u, some u ∈ L → (nodeRec u).1.1 = t + 1)
    (j : ℕ) (hj : j < (L.filterMap id).length)
    (hlev : (nodeRec ((L.filterMap id)[j]'hj)).1.1 = t + 1) :
    ((L.map (liftTabOpt proto nodeRec t)).filterMap id)[j]'
      (by rw [filterMap_liftTabOpt_length proto nodeRec t L hL]; exact hj) =
      proto.tabCast hlev (nodeRec ((L.filterMap id)[j]'hj)).2.tab := by
  induction L generalizing j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases hd with
    | none =>
      simp only [List.map_cons, liftTabOpt, List.filterMap_cons, id_eq] at hj hlev ⊢
      exact ih (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)) j hj hlev
    | some u =>
      have hu1 : (nodeRec u).1.1 = t + 1 := hL u List.mem_cons_self
      simp only [List.map_cons, liftTabOpt, dite_eq_left hu1, List.filterMap_cons, id_eq]
        at hj hlev ⊢
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_succ] at hlev ⊢
        exact ih (fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)) j' (by simpa using hj) hlev

/-- Level `0` characterizes the unique root of a `RadialCompTD`. -/
private lemma radialCompTD_level_zero_iff {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vid : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    {E : RadialMapEnv G vid proto cert}
    {s : Fin (colorSubsets (planarColorNum p) p).length}
    {K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent}
    (C : RadialCompTD E s K)
    (x : {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}) :
    (C.nodeRec x).1.1 = 0 ↔ x = C.root := by
  constructor
  · intro h0
    by_contra hne
    obtain ⟨par, _, _, hlev⟩ := C.parent_of_ne_root x hne
    omega
  · rintro rfl; exact C.level_root

/-- Characterize `parentDart` along every spanning-tree parent edge `C.tdParent u = some x`. -/
private lemma radialSound_child_tag {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vid : V → ℕ} (hid : Function.Injective vid)
    {p : ℕ} (proto : DPProto p) [DecidableEq (RadialCert proto)] (cert : V → RadialCert proto)
    (hacc : ∀ v : V,
      RadialLocalOK proto (vid v) (cert v) ((G.neighborFinset v).image fun u ↦ (vid u, cert u)))
    (E : RadialMapEnv G vid proto cert)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent)
    (C : RadialCompTD E s K)
    {u x : {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
      ⟨x, hx⟩ ∈ K.supp}}
    (hux : C.tdParent u = some x) :
    match x.1, u.1 with
    | .inl v, .inl w => G.Adj v w ∧ (C.nodeRec u).2.parentDart = ((vid v, vid w), true)
    | .inl v, .inr f => ∃ d : G.Dart, d.fst = v ∧ faceOf E.M d = f ∧
        (C.nodeRec u).2.parentDart = ((vid d.fst, vid d.snd), false)
    | .inr f, .inl v => ∃ d : G.Dart, d.fst = v ∧ faceOf E.M d = f ∧
        (C.nodeRec u).2.parentDart = ((vid d.fst, vid d.snd), false)
    | .inr _, .inr _ => False := by
  have hsp := C.par_spec hux
  have hu_ne : u ≠ C.root := fun h ↦ by rw [h, C.parent_root] at hux; simp at hux
  have hu_lev : (C.nodeRec u).1.1 ≠ 0 := fun h ↦ hu_ne ((radialCompTD_level_zero_iff C u).mp h)
  rcases x with ⟨x, hx⟩; rcases u with ⟨u, hu⟩
  cases u with
  | inl w =>
    have hloc := ((hacc w).2 s).2.1 (C.nodeRec ⟨.inl w, hu⟩) (C.nodeRec_eq ⟨.inl w, hu⟩)
    have hrp := hloc.2.2.2.2.2.1
    rw [dite_eq_right hu_lev] at hrp
    have hbr := hrp.2
    cases x with
    | inl v =>
      dsimp only
      by_cases hpd : (C.nodeRec ⟨.inl w, hu⟩).2.parentDart.2 = true
      · rw [ite_eq_left hpd] at hbr
        obtain ⟨q, hq, htag, _, _, _, hpid, _⟩ := hbr
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hq
        have hv_eq : v' = v := hid (vertNodeId_injective (hpid.symm.trans hsp.2.2.1))
        subst hv_eq
        exact ⟨((G.mem_neighborFinset w v').mp hv').symm, htag⟩
      · rw [ite_eq_right hpd] at hbr
        obtain ⟨q, _, _, r, _, _, _, _, hpid, _⟩ := hbr
        exact (vertNodeId_ne_faceNodeId (vid v) r.faceId (hsp.2.2.1.symm.trans hpid)).elim
    | inr f =>
      dsimp only
      by_cases hpd : (C.nodeRec ⟨.inl w, hu⟩).2.parentDart.2 = true
      · rw [ite_eq_left hpd] at hbr
        obtain ⟨q, _, _, _, _, _, hpid, _⟩ := hbr
        exact (vertNodeId_ne_faceNodeId q.1 (E.faceIdFn f) (hpid.symm.trans hsp.2.2.1)).elim
      · rw [ite_eq_right hpd] at hbr
        obtain ⟨q, hq, htag, r, hr, _, _, _, hpid, _⟩ := hbr
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq
        let d : G.Dart := ⟨(w, w'), (G.mem_neighborFinset w w').mp hw'⟩
        have hr_eq : r = E.dRec d := Option.some.inj (hr.symm.trans (E.rec_out d))
        subst hr_eq
        have hf_eq : faceOf E.M d = f :=
          E.faceId_inj (faceNodeId_injective (by
            have h1 := hpid.symm.trans hsp.2.2.1
            simpa [(E.face_spec d).1] using h1))
        exact ⟨d, rfl, hf_eq, htag⟩
  | inr f =>
    cases x with
    | inr g => exact (augRadialGraph_adj_inr_inr E.M f g hsp.1).elim
    | inl v =>
      dsimp only
      set L := E.faceLenFn f; have hL := E.faceLen_pos f
      let dL := E.faceDart f (L - 1)
      obtain ⟨fAux, haux, hseen, _⟩ := C.face_loop f hu (L - 1) (Nat.sub_lt hL (by omega))
      have h1d := ((hacc dL.snd).2 s).2.2.2 (vid dL.fst, cert dL.fst)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dL.snd dL.fst).mpr dL.adj.symm))
        (E.dRec dL) (E.dRec dL.symm) (E.rec_in dL) (E.rec_out dL.symm)
        (C.nodeRec ⟨.inr f, hu⟩)
        (by rw [(E.face_spec dL).2.1, E.faceDart_face f (L - 1)]; exact C.nodeRec_eq ⟨.inr f, hu⟩)
      obtain ⟨fAux0, haux0, _, hlast⟩ := h1d
      have hfAux_eq : fAux0 = fAux := eq_of_heq
        (Sigma.mk.inj_iff.mp (Option.some.inj (haux0.symm.trans haux))).2
      subst hfAux_eq
      have hfin := hlast (by
        rw [E.faceDart_idx f (L - 1) (Nat.sub_lt hL (by omega)), E.faceLen_eq,
          E.faceDart_face f (L - 1)]; exact Nat.sub_add_cancel hL)
      have hrp := hfin.2.2.2.2.2.1
      rw [dite_eq_right hu_lev] at hrp
      obtain ⟨j, _, hjtag⟩ := hseen.mp hrp.2
      let dj := E.faceDart f j
      have h1c := ((hacc dj.fst).2 s).2.2.1 (vid dj.snd, cert dj.snd)
        (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dj.fst dj.snd).mpr dj.adj))
        (E.dRec dj) (E.rec_out dj)
      obtain ⟨hpar_f, _⟩ := h1c.2 (C.nodeRec ⟨.inr f, hu⟩)
        (by rw [(E.face_spec dj).2.1, E.faceDart_face f j]; exact C.nodeRec_eq ⟨.inr f, hu⟩)
      obtain ⟨_, _, _, hpid, _⟩ := hpar_f (Nat.pos_of_ne_zero hu_lev) hjtag
      have hv_eq : dj.fst = v := hid (vertNodeId_injective (hpid.symm.trans hsp.2.2.1))
      exact ⟨dj, hv_eq, E.faceDart_face f j, hjtag⟩

/-- Local child list and verified bottom-up DP prefix-merge chain invariant at node `x ∈ KSet`. -/
private def NodeChildrenOK {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vid : V → ℕ} {p : ℕ} {proto : DPProto p}
    {cert : V → RadialCert proto}
    {E : RadialMapEnv G vid proto cert}
    {s : Fin (colorSubsets (planarColorNum p) p).length}
    {K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent}
    (C : RadialCompTD E s K)
    (x : {x : V ⊕ Face E.M |
      ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2, ⟨x, hx⟩ ∈ K.supp}) :
    Prop :=
  ∃ (ch : List {x : V ⊕ Face E.M |
      ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2, ⟨x, hx⟩ ∈ K.supp})
    (pr : Fin ch.length → proto.Tab ((C.nodeRec x).1.1 + 1)),
    ch.Nodup ∧
    (∀ u, u ∈ ch ↔ C.tdParent u = some x) ∧
    (ch = [] →
      proto.checkLeaf (C.nodeRec x).1.1 (C.nodeRec x).2.ancInfo
        (nodeIdOf vid E.faceIdFn x.1) (C.nodeRec x).2.tab) ∧
    (∀ (hpos : 0 < ch.length)
        (hlev : (C.nodeRec (ch[0]'hpos)).1.1 = (C.nodeRec x).1.1 + 1),
      pr ⟨0, hpos⟩ = proto.tabCast hlev (C.nodeRec (ch[0]'hpos)).2.tab) ∧
    (∀ (j : ℕ) (hj : j + 1 < ch.length)
        (hlev : (C.nodeRec (ch[j + 1]'hj)).1.1 = (C.nodeRec x).1.1 + 1),
      proto.checkMerge ((C.nodeRec x).1.1 + 1) (C.nodeRec x).2.ancInfo
        (pr ⟨j, by omega⟩) (proto.tabCast hlev (C.nodeRec (ch[j + 1]'hj)).2.tab)
        (pr ⟨j + 1, hj⟩)) ∧
    (∀ hpos : 0 < ch.length,
      proto.checkParent (C.nodeRec x).1.1 (C.nodeRec x).2.ancInfo
        (pr ⟨ch.length - 1, Nat.sub_lt hpos (by omega)⟩) (C.nodeRec x).2.tab)

/-- Extract `Nodup` children list and verified bottom-up DP prefix-merge chain at a vertex node
`.inl v ∈ KSet`. -/
private lemma radialSound_vertex_children {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vid : V → ℕ} (hid : Function.Injective vid)
    {p : ℕ} (proto : DPProto p) [DecidableEq (RadialCert proto)] (cert : V → RadialCert proto)
    (hacc : ∀ v : V,
      RadialLocalOK proto (vid v) (cert v) ((G.neighborFinset v).image fun u ↦ (vid u, cert u)))
    (E : RadialMapEnv G vid proto cert)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent)
    (C : RadialCompTD E s K) (v : V)
    (hx : (Sum.inl v : V ⊕ Face E.M) ∈
      {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}) :
    NodeChildrenOK C ⟨.inl v, hx⟩ := by
  let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
  let H_I := (augRadialGraph E.M).induce {x : V ⊕ Face E.M | E.color x ∈ I}
  let KSet : Set (V ⊕ Face E.M) := {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
  set t := (C.nodeRec ⟨.inl v, hx⟩).1.1
  set deg := G.degree v
  have hdeg : 0 < deg := E.deg_pos v
  let slotK (idx : Fin (2 * deg)) : Option KSet :=
    let d := E.rotDart v (idx.1 / 2)
    if idx.1 % 2 = 0 then
      @dite _ (∃ y : KSet, y.1 = .inl d.snd ∧ C.tdParent y = some ⟨.inl v, hx⟩ ∧
          (C.nodeRec y).2.parentDart = ((vid v, vid d.snd), true))
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
    else
      @dite _ (∃ y : KSet, y.1 = .inr (faceOf E.M d) ∧ C.tdParent y = some ⟨.inl v, hx⟩ ∧
          (C.nodeRec y).2.parentDart = ((vid v, vid d.snd), false))
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  let optList : List (Option KSet) := (List.finRange (2 * deg)).map slotK
  let ch : List KSet := optList.filterMap id
  have hch_mem : ∀ u, u ∈ ch ↔ C.tdParent u = some ⟨.inl v, hx⟩ := by
    intro u
    simp only [ch, optList, List.mem_filterMap, List.mem_map, List.mem_finRange, true_and, id_eq]
    constructor
    · rintro ⟨o, ⟨idx, rfl⟩, hu⟩
      dsimp only [slotK] at hu
      by_cases hpar : idx.1 % 2 = 0
      · rw [ite_eq_left hpar] at hu
        split_ifs at hu with h1
        have hEq : h1.choose = u := Option.some.inj hu; rw [← hEq]; exact h1.choose_spec.2.1
      · rw [ite_eq_right hpar] at hu
        split_ifs at hu with h2
        have hEq : h2.choose = u := Option.some.inj hu; rw [← hEq]; exact h2.choose_spec.2.1
    · intro hpar
      have htag := radialSound_child_tag hid proto cert hacc E s K C hpar
      rcases u with ⟨u, hu⟩
      cases u with
      | inl w =>
        obtain ⟨hadj, hpd⟩ := htag
        let d : G.Dart := ⟨(v, w), hadj⟩
        obtain ⟨k, hklt, hkeq⟩ := E.rotDart_mem d
        change k < deg at hklt
        refine ⟨some ⟨.inl w, hu⟩, ⟨⟨2 * k, by omega⟩, ?_⟩, rfl⟩
        have hdiv : (2 * k) / 2 = k := by omega
        have hmod : (2 * k) % 2 = 0 := by omega
        have hd_snd : (E.rotDart v k).snd = w := by rw [hkeq]
        have hex : ∃ y : KSet, y.1 = .inl (E.rotDart v ((2 * k) / 2)).snd ∧
            C.tdParent y = some ⟨.inl v, hx⟩ ∧
            (C.nodeRec y).2.parentDart =
              ((vid v, vid (E.rotDart v ((2 * k) / 2)).snd), true) :=
          ⟨⟨.inl w, hu⟩, by simp [hdiv, hd_snd], hpar, by simp [hdiv, hd_snd, hpd]⟩
        dsimp only [slotK]
        rw [ite_eq_left hmod, dite_eq_left hex]
        congr 1; apply Subtype.ext
        exact hex.choose_spec.1.trans (by simp [hdiv, hd_snd])
      | inr f =>
        obtain ⟨d, hdfst, hdf, hpd⟩ := htag
        obtain ⟨k, hklt, hkeq⟩ := E.rotDart_mem d
        rw [hdfst] at hklt hkeq
        change k < deg at hklt
        refine ⟨some ⟨.inr f, hu⟩, ⟨⟨2 * k + 1, by omega⟩, ?_⟩, rfl⟩
        have hdiv : (2 * k + 1) / 2 = k := by omega
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd_snd : (E.rotDart v k).snd = d.snd := by rw [hkeq]
        have hex : ∃ y : KSet, y.1 = .inr (faceOf E.M (E.rotDart v ((2 * k + 1) / 2))) ∧
            C.tdParent y = some ⟨.inl v, hx⟩ ∧
            (C.nodeRec y).2.parentDart =
              ((vid v, vid (E.rotDart v ((2 * k + 1) / 2)).snd), false) :=
          ⟨⟨.inr f, hu⟩, by simp [hdiv, hkeq, hdf], hpar, by
            rw [hdiv, hd_snd, ← hdfst]; exact hpd⟩
        dsimp only [slotK]
        rw [ite_eq_right hmod, dite_eq_left hex]
        congr 1; apply Subtype.ext
        exact hex.choose_spec.1.trans (by simp [hdiv, hkeq, hdf])
  have hch_nd : ch.Nodup := by
    apply filterMap_id_nodup_of_inj
    intro i j hi hj a ha hb
    simp only [optList, List.length_map, List.length_finRange] at hi hj
    simp only [optList, List.getElem_map, List.getElem_finRange] at ha hb
    dsimp only [slotK, Fin.cast] at ha hb
    by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0
    · rw [ite_eq_left hpi] at ha; rw [ite_eq_left hpj] at hb
      split_ifs at ha with h1a; split_ifs at hb with h1b
      have heqa : h1a.choose = a := Option.some.inj ha
      have heqb : h1b.choose = a := Option.some.inj hb
      have hsnd : (E.rotDart v (i / 2)).snd = (E.rotDart v (j / 2)).snd :=
        Sum.inl.inj ((heqa ▸ h1a.choose_spec.1).symm.trans (heqb ▸ h1b.choose_spec.1))
      have hdeq : E.rotDart v (i / 2) = E.rotDart v (j / 2) := SimpleGraph.Dart.ext _ _
        (Prod.ext ((E.rotDart_fst v _).trans (E.rotDart_fst v _).symm) hsnd)
      have hk : i / 2 = j / 2 := by
        have := congrArg (fun d ↦ (E.dRec d).rotIdx) hdeq
        rwa [E.rotDart_idx v (i / 2) (by omega), E.rotDart_idx v (j / 2) (by omega)] at this
      omega
    · rw [ite_eq_left hpi] at ha; rw [ite_eq_right hpj] at hb
      split_ifs at ha with h1a; split_ifs at hb with h2b
      have heqa : h1a.choose = a := Option.some.inj ha
      have heqb : h2b.choose = a := Option.some.inj hb
      exact (Sum.inl_ne_inr
        ((heqa ▸ h1a.choose_spec.1).symm.trans (heqb ▸ h2b.choose_spec.1))).elim
    · rw [ite_eq_right hpi] at ha; rw [ite_eq_left hpj] at hb
      split_ifs at ha with h2a; split_ifs at hb with h1b
      have heqa : h2a.choose = a := Option.some.inj ha
      have heqb : h1b.choose = a := Option.some.inj hb
      exact (Sum.inl_ne_inr
        ((heqb ▸ h1b.choose_spec.1).symm.trans (heqa ▸ h2a.choose_spec.1))).elim
    · rw [ite_eq_right hpi] at ha; rw [ite_eq_right hpj] at hb
      split_ifs at ha with h2a; split_ifs at hb with h2b
      have heqa : h2a.choose = a := Option.some.inj ha
      have heqb : h2b.choose = a := Option.some.inj hb
      have hpd_eq := (heqa ▸ h2a.choose_spec.2.2).symm.trans (heqb ▸ h2b.choose_spec.2.2)
      have hsnd : (E.rotDart v (i / 2)).snd = (E.rotDart v (j / 2)).snd :=
        hid (congrArg (fun p : (ℕ × ℕ) × Bool ↦ p.1.2) hpd_eq)
      have hdeq : E.rotDart v (i / 2) = E.rotDart v (j / 2) := SimpleGraph.Dart.ext _ _
        (Prod.ext ((E.rotDart_fst v _).trans (E.rotDart_fst v _).symm) hsnd)
      have hk : i / 2 = j / 2 := by
        have := congrArg (fun d ↦ (E.dRec d).rotIdx) hdeq
        rwa [E.rotDart_idx v (i / 2) (by omega), E.rotDart_idx v (j / 2) (by omega)] at this
      omega
  let tabList : List (Option (proto.Tab (t + 1))) := optList.map (liftTabOpt proto C.nodeRec t)
  have htab_len : tabList.length = 2 * deg := by simp [tabList, optList]
  have htab_slot : ∀ (k : ℕ) (hk : k < deg),
      let d := E.rotDart v k
      tabList[2 * k]'(by omega) =
        childSlotTab proto t (vertNodeId (vid v)) ((vid v, vid d.snd), true)
          ((cert d.snd).node.entries s) ∧
      tabList[2 * k + 1]'(by omega) =
        childSlotTab proto t (vertNodeId (vid v)) ((vid v, vid d.snd), false)
          ((E.dRec d).faceData.entries s) := by
    intro k hk d
    constructor
    · simp only [tabList, optList, List.getElem_map, List.getElem_finRange]
      have hdiv : (2 * k) / 2 = k := by omega
      have hmod : (2 * k) % 2 = 0 := by omega
      dsimp only [slotK, liftTabOpt, Fin.cast]
      rw [ite_eq_left hmod]
      cases hw_ent : (cert d.snd).node.entries s with
      | none =>
        have hno : ¬ ∃ y : KSet, y.1 = .inl (E.rotDart v ((2 * k) / 2)).snd ∧
            C.tdParent y = some ⟨.inl v, hx⟩ ∧
            (C.nodeRec y).2.parentDart =
              ((vid v, vid (E.rotDart v ((2 * k) / 2)).snd), true) := by
          rintro ⟨y, hy, _, _⟩
          have h1 := C.nodeRec_eq y; rw [hy] at h1
          simp only [RadialMapEnv.payload_inl, hdiv] at h1
          rw [hw_ent] at h1; simp at h1
        rw [dite_eq_right hno]; rfl
      | some recW =>
        have hw_col : E.color (.inl d.snd) ∈ I :=
          (C.mem_some (.inl d.snd)).mp (Option.isSome_iff_exists.mpr ⟨recW, hw_ent⟩)
        have hadj : G.Adj v d.snd := by rw [← E.rotDart_fst v k]; exact d.adj
        have hw_K : (⟨.inl d.snd, hw_col⟩ : {z | E.color z ∈ I}) ∈ K.supp := by
          have h1 := hx.choose_spec; rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
          have hadj_H : H_I.Adj ⟨.inl v, hx.choose⟩ ⟨.inl d.snd, hw_col⟩ :=
            (augRadialGraph_adj_inl_inl E.M v d.snd).mpr hadj
          exact (ConnectedComponent.sound (Adj.reachable hadj_H)).symm.trans h1
        let yW : KSet := ⟨.inl d.snd, hw_col, hw_K⟩
        have hrecW_eq : recW = C.nodeRec yW :=
          Option.some.inj (hw_ent.symm.trans (C.nodeRec_eq yW))
        subst hrecW_eq
        rw [childSlotTab_some]
        by_cases hcond : (C.nodeRec yW).1.1 = t + 1 ∧
            (C.nodeRec yW).2.parentId = vertNodeId (vid v) ∧
            (C.nodeRec yW).2.parentDart = ((vid v, vid d.snd), true)
        · have hy_ne : yW ≠ C.root := fun h ↦ by
            have := (radialCompTD_level_zero_iff C yW).mpr h; omega
          have hpy : C.tdParent yW = some ⟨.inl v, hx⟩ := C.par_of_id hy_ne hcond.2.1.symm
          have hex : ∃ y : KSet, y.1 = .inl (E.rotDart v ((2 * k) / 2)).snd ∧
              C.tdParent y = some ⟨.inl v, hx⟩ ∧
              (C.nodeRec y).2.parentDart =
                ((vid v, vid (E.rotDart v ((2 * k) / 2)).snd), true) :=
            ⟨yW, by simp [yW, hdiv, d], hpy, by simp [hdiv, d, hcond.2.2]⟩
          rw [dite_eq_left hex, dite_eq_left hcond]
          have hch_eq : hex.choose = yW := Subtype.ext (hex.choose_spec.1.trans (by
            simp [yW, hdiv, d]))
          dsimp only [liftTabOpt]
          rw [hch_eq, dite_eq_left hcond.1]
        · rw [dite_eq_right hcond]
          have hno : ¬ ∃ y : KSet, y.1 = .inl (E.rotDart v ((2 * k) / 2)).snd ∧
              C.tdParent y = some ⟨.inl v, hx⟩ ∧
              (C.nodeRec y).2.parentDart =
                ((vid v, vid (E.rotDart v ((2 * k) / 2)).snd), true) := by
            rintro ⟨y, hy, hpy, hpd⟩
            have hy_eq : y = yW := Subtype.ext (by simp only [hdiv] at hy; exact hy)
            subst hy_eq
            obtain ⟨_, _, hpid, hlev, _⟩ := C.par_spec hpy
            exact hcond ⟨hlev.symm, hpid, by simpa [hdiv, d] using hpd⟩
          rw [dite_eq_right hno]
    · simp only [tabList, optList, List.getElem_map, List.getElem_finRange]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      dsimp only [slotK, liftTabOpt, Fin.cast]
      rw [ite_eq_right hmod]
      set f := faceOf E.M d
      rw [(E.face_spec d).2.1]
      cases hf_ent : (E.facePayload f).entries s with
      | none =>
        have hno : ¬ ∃ y : KSet, y.1 = .inr (faceOf E.M (E.rotDart v ((2 * k + 1) / 2))) ∧
            C.tdParent y = some ⟨.inl v, hx⟩ ∧
            (C.nodeRec y).2.parentDart =
              ((vid v, vid (E.rotDart v ((2 * k + 1) / 2)).snd), false) := by
          rintro ⟨y, hy, _, _⟩
          have h1 := C.nodeRec_eq y; rw [hy] at h1
          simp only [RadialMapEnv.payload_inr, hdiv] at h1
          rw [hf_ent] at h1; simp at h1
        rw [dite_eq_right hno]; rfl
      | some recF =>
        have hf_col : E.color (.inr f) ∈ I :=
          (C.mem_some (.inr f)).mp (Option.isSome_iff_exists.mpr ⟨recF, hf_ent⟩)
        have hadj_vf : (augRadialGraph E.M).Adj (.inl v) (.inr f) := by
          have := vertexIncidentFace_fst E.M d; rwa [E.rotDart_fst v k] at this
        have hf_K : (⟨.inr f, hf_col⟩ : {z | E.color z ∈ I}) ∈ K.supp := by
          have h1 := hx.choose_spec; rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
          have hadj_H : H_I.Adj ⟨.inl v, hx.choose⟩ ⟨.inr f, hf_col⟩ := hadj_vf
          exact (ConnectedComponent.sound (Adj.reachable hadj_H)).symm.trans h1
        let yF : KSet := ⟨.inr f, hf_col, hf_K⟩
        have hrecF_eq : recF = C.nodeRec yF :=
          Option.some.inj (hf_ent.symm.trans (C.nodeRec_eq yF))
        subst hrecF_eq
        rw [childSlotTab_some]
        by_cases hcond : (C.nodeRec yF).1.1 = t + 1 ∧
            (C.nodeRec yF).2.parentId = vertNodeId (vid v) ∧
            (C.nodeRec yF).2.parentDart = ((vid v, vid d.snd), false)
        · have hy_ne : yF ≠ C.root := fun h ↦ by
            have := (radialCompTD_level_zero_iff C yF).mpr h; omega
          have hpy : C.tdParent yF = some ⟨.inl v, hx⟩ := C.par_of_id hy_ne hcond.2.1.symm
          have hex : ∃ y : KSet, y.1 = .inr (faceOf E.M (E.rotDart v ((2 * k + 1) / 2))) ∧
              C.tdParent y = some ⟨.inl v, hx⟩ ∧
              (C.nodeRec y).2.parentDart =
                ((vid v, vid (E.rotDart v ((2 * k + 1) / 2)).snd), false) :=
            ⟨yF, by simp [yF, hdiv, f, d], hpy, by simp [hdiv, d, hcond.2.2]⟩
          rw [dite_eq_left hex, dite_eq_left hcond]
          have hch_eq : hex.choose = yF := Subtype.ext (hex.choose_spec.1.trans (by
            simp [yF, hdiv, f, d]))
          dsimp only [liftTabOpt]
          rw [hch_eq, dite_eq_left hcond.1]
        · rw [dite_eq_right hcond]
          have hno : ¬ ∃ y : KSet, y.1 = .inr (faceOf E.M (E.rotDart v ((2 * k + 1) / 2))) ∧
              C.tdParent y = some ⟨.inl v, hx⟩ ∧
              (C.nodeRec y).2.parentDart =
                ((vid v, vid (E.rotDart v ((2 * k + 1) / 2)).snd), false) := by
            rintro ⟨y, hy, hpy, hpd⟩
            have hy_eq : y = yF := Subtype.ext (by simp only [hdiv] at hy; exact hy)
            subst hy_eq
            obtain ⟨_, _, hpid, hlev, _⟩ := C.par_spec hpy
            exact hcond ⟨hlev.symm, hpid, by simpa [hdiv, d] using hpd⟩
          rw [dite_eq_right hno]
  have hdAux_ex : ∀ (k : ℕ) (_ : k < deg),
      let d := E.rotDart v k
      ∃ dAux : DartSlotAux proto t,
        (E.dRec d).aux.vertSlot s = some ⟨(C.nodeRec ⟨.inl v, hx⟩).1, dAux⟩ ∧
        OptMergeStep (proto.checkMerge (t + 1) (C.nodeRec ⟨.inl v, hx⟩).2.ancInfo)
          dAux.pref1
          (childSlotTab proto t (vertNodeId (vid v)) ((vid v, vid d.snd), false)
            ((E.dRec d).faceData.entries s))
          dAux.pref2 ∧
        (k = 0 → dAux.pref1 =
          childSlotTab proto t (vertNodeId (vid v)) ((vid v, vid d.snd), true)
            ((cert d.snd).node.entries s)) ∧
        (∀ _ : k + 1 < deg,
          ∃ dAux' : DartSlotAux proto t,
            (E.dRec (E.rotDart v (k + 1))).aux.vertSlot s =
              some ⟨(C.nodeRec ⟨.inl v, hx⟩).1, dAux'⟩ ∧
            OptMergeStep (proto.checkMerge (t + 1) (C.nodeRec ⟨.inl v, hx⟩).2.ancInfo)
              dAux.pref2
              (childSlotTab proto t (vertNodeId (vid v))
                ((vid v, vid (E.rotDart v (k + 1)).snd), true)
                ((cert (E.rotDart v (k + 1)).snd).node.entries s))
              dAux'.pref1) ∧
        (k + 1 = deg →
          match dAux.pref2 with
          | none => proto.checkLeaf t (C.nodeRec ⟨.inl v, hx⟩).2.ancInfo
              (vertNodeId (vid v)) (C.nodeRec ⟨.inl v, hx⟩).2.tab
          | some Tlast => proto.checkParent t (C.nodeRec ⟨.inl v, hx⟩).2.ancInfo
              Tlast (C.nodeRec ⟨.inl v, hx⟩).2.tab) := by
    intro k hk d
    have hloc := ((hacc v).2 s).2.1 (C.nodeRec ⟨.inl v, hx⟩) (C.nodeRec_eq ⟨.inl v, hx⟩)
    have hd_adj : G.Adj v d.snd := by rw [← E.rotDart_fst v k]; exact d.adj
    have hr_out : edgeOutDart (vid v) (vid d.snd) (cert v).pmap (cert d.snd).pmap =
        some (E.dRec d) := by
      have ho := E.rec_out d; rwa [E.rotDart_fst v k] at ho
    obtain ⟨dAux, haux, hst2, hbase, hnext, hlast⟩ := hloc.2.2.2.2.2.2.2.2
      (vid d.snd, cert d.snd)
      (Finset.mem_image_of_mem _ ((G.mem_neighborFinset v d.snd).mpr hd_adj))
      (E.dRec d) hr_out
    refine ⟨dAux, haux, hst2, fun hk0 ↦ hbase (by rw [E.rotDart_idx v k hk, hk0]),
      fun hk1 ↦ ?_, fun hkl ↦ hlast (by rw [E.rotDart_idx v k hk, E.card_nbr v]; exact hkl)⟩
    obtain ⟨q', hq', hqid, r', hr', dAux', haux', hstep'⟩ :=
      hnext (by rw [E.rotDart_idx v k hk, E.card_nbr v]; exact hk1)
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq'
    have hw'_eq : w' = (E.rotDart v (k + 1)).snd := by
      have h1 : vid w' = vid (E.M.rot d).snd := hqid.trans (E.rot_spec d).2.1.symm
      rw [E.rotDart_next v k] at h1; exact hid h1
    have hr'_eq : r' = E.dRec (E.rotDart v (k + 1)) := by
      have ho := E.rec_out (E.rotDart v (k + 1))
      rw [E.rotDart_fst v (k + 1), ← hw'_eq] at ho
      exact Option.some.inj (hr'.symm.trans ho)
    subst hr'_eq; rw [hw'_eq] at hstep'
    exact ⟨dAux', haux', hstep'⟩
  let acc : Fin tabList.length → Option (proto.Tab (t + 1)) := fun i ↦
    let k := i.1 / 2
    have hk : k < deg := by omega
    if i.1 % 2 = 0 then (hdAux_ex k hk).choose.pref1 else (hdAux_ex k hk).choose.pref2
  have hdAux_congr : ∀ {k₁ k₂ : ℕ} (h1 : k₁ < deg) (h2 : k₂ < deg), k₁ = k₂ →
      (hdAux_ex k₁ h1).choose = (hdAux_ex k₂ h2).choose := by
    rintro k₁ _ h1 h2 rfl; rfl
  have hpos_tab : 0 < tabList.length := by omega
  have hacc0 : acc ⟨0, hpos_tab⟩ = tabList[0]'hpos_tab := by
    have h0_slot : tabList[0]'hpos_tab =
        childSlotTab proto t (vertNodeId (vid v)) ((vid v, vid (E.rotDart v 0).snd), true)
          ((cert (E.rotDart v 0).snd).node.entries s) := by
      simpa using (htab_slot 0 hdeg).1
    dsimp only [acc]
    rw [ite_eq_left (rfl : (0 : ℕ) % 2 = 0)]
    have hsp := (hdAux_ex (0 / 2) (by omega)).choose_spec.2.2.1 (Nat.zero_div 2)
    simpa only [Nat.zero_div] using hsp.trans (by simpa only [Nat.zero_div] using h0_slot.symm)
  have hacc_step : ∀ (i : ℕ) (hi : i + 1 < tabList.length),
      OptMergeStep (proto.checkMerge (t + 1) (C.nodeRec ⟨.inl v, hx⟩).2.ancInfo)
        (acc ⟨i, by omega⟩) (tabList[i + 1]'hi) (acc ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases hev : i % 2 = 0
    · set k := i / 2
      have hk : k < deg := by omega
      have hi1_div : (i + 1) / 2 = k := by omega
      have hi1_mod : (i + 1) % 2 ≠ 0 := by omega
      have hi_eq : i + 1 = 2 * k + 1 := by omega
      dsimp only [acc]
      simp only [hev, ↓reduceIte, ite_eq_right hi1_mod]
      have h1 : tabList[i + 1]'hi =
          childSlotTab proto t (vertNodeId (vid v)) ((vid v, vid (E.rotDart v k).snd), false)
            ((E.dRec (E.rotDart v k)).faceData.entries s) := by
        have := (htab_slot k hk).2; simpa [hi_eq] using this
      rw [h1, hdAux_congr (by omega) hk hi1_div]
      exact (hdAux_ex k hk).choose_spec.2.1
    · set k := i / 2
      have hk : k < deg := by omega
      have hk1 : k + 1 < deg := by omega
      have hi1_div : (i + 1) / 2 = k + 1 := by omega
      have hi1_mod : (i + 1) % 2 = 0 := by omega
      have hi_eq : i + 1 = 2 * (k + 1) := by omega
      dsimp only [acc]
      simp only [ite_eq_right hev, hi1_mod, ↓reduceIte]
      have h1 : tabList[i + 1]'hi =
          childSlotTab proto t (vertNodeId (vid v))
            ((vid v, vid (E.rotDart v (k + 1)).snd), true)
            ((cert (E.rotDart v (k + 1)).snd).node.entries s) := by
        have := (htab_slot (k + 1) hk1).1; simpa [hi_eq] using this
      rw [h1]
      obtain ⟨dAux', haux', hstep'⟩ := (hdAux_ex k hk).choose_spec.2.2.2.1 hk1
      have haux'_eq : dAux' = (hdAux_ex ((i + 1) / 2) (by omega)).choose := by
        have h2 := (hdAux_ex (k + 1) hk1).choose_spec.1
        have h3 : dAux' = (hdAux_ex (k + 1) hk1).choose := eq_of_heq
          (Sigma.mk.inj_iff.mp (Option.some.inj (haux'.symm.trans h2))).2
        exact h3.trans (hdAux_congr hk1 (by omega) hi1_div.symm)
      rwa [← haux'_eq]
  obtain ⟨hchain_nil, hchain_pos⟩ := optionPrefixChain_sound hpos_tab hacc0 hacc_step
  have hopt_lev : ∀ u, some u ∈ optList → (C.nodeRec u).1.1 = t + 1 := fun u hu ↦
    (C.par_spec ((hch_mem u).mp (List.mem_filterMap.mpr ⟨some u, hu, rfl⟩))).2.2.2.choose.symm
  have hC_len : (tabList.filterMap id).length = ch.length :=
    filterMap_liftTabOpt_length proto C.nodeRec t optList hopt_lev
  have hC_get : ∀ (j : ℕ) (hj : j < ch.length)
      (hlev : (C.nodeRec (ch[j]'hj)).1.1 = t + 1),
      (tabList.filterMap id)[j]'(by omega) =
        proto.tabCast hlev (C.nodeRec (ch[j]'hj)).2.tab := fun j hj hlev ↦
    filterMap_liftTabOpt_getElem proto C.nodeRec t optList hopt_lev j hj hlev
  have hlast_acc : acc ⟨tabList.length - 1, Nat.sub_lt hpos_tab (by omega)⟩ =
      (hdAux_ex (deg - 1) (Nat.sub_lt hdeg (by omega))).choose.pref2 := by
    dsimp only [acc]
    have hodd : (tabList.length - 1) % 2 ≠ 0 := by omega
    have hdiv : (tabList.length - 1) / 2 = deg - 1 := by omega
    rw [ite_eq_right hodd]
    exact congrArg DartSlotAux.pref2 (hdAux_congr (by omega) (Nat.sub_lt hdeg (by omega)) hdiv)
  have hlast_chk := (hdAux_ex (deg - 1) (Nat.sub_lt hdeg (by omega))).choose_spec.2.2.2.2 (by omega)
  by_cases hch_nil : ch = []
  · refine ⟨ch, fun j ↦ (by rw [hch_nil] at j; exact Fin.elim0 j), hch_nd, hch_mem,
      fun _ ↦ ?_, fun hp ↦ by simp [hch_nil] at hp, fun _ hj ↦ by simp [hch_nil] at hj,
      fun hp ↦ by simp [hch_nil] at hp⟩
    have hC_nil : tabList.filterMap id = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hC_len, hch_nil]; rfl)
    have hnone := hchain_nil hC_nil
    rw [hlast_acc] at hnone
    simpa [hnone] using hlast_chk
  · have hch_pos : 0 < ch.length := List.length_pos_iff.mpr hch_nil
    obtain ⟨pr0, hpr0_zero, hpr0_succ, hpr0_last⟩ := hchain_pos (by omega)
    let pr : Fin ch.length → proto.Tab (t + 1) := fun j ↦ pr0 ⟨j.1, by omega⟩
    refine ⟨ch, pr, hch_nd, hch_mem, fun hn ↦ (hch_nil hn).elim,
      fun hpos hlev ↦ hpr0_zero.trans (hC_get 0 hpos hlev),
      fun j hj hlev ↦ ?_, fun _ ↦ ?_⟩
    · have hstep := hpr0_succ j (by omega)
      rwa [hC_get (j + 1) hj hlev] at hstep
    · rw [hlast_acc] at hpr0_last
      rw [hpr0_last] at hlast_chk
      have hfin_last :
          (⟨(tabList.filterMap id).length - 1, Nat.sub_lt (by omega) (by omega)⟩ :
            Fin (tabList.filterMap id).length) =
          ⟨ch.length - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      dsimp only [pr]
      rwa [← hfin_last]

/-- Extract `Nodup` children list and verified bottom-up DP prefix-merge chain at a face node
`.inr f ∈ KSet`. -/
private lemma radialSound_face_children {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {vid : V → ℕ} (hid : Function.Injective vid)
    {p : ℕ} (proto : DPProto p) [DecidableEq (RadialCert proto)] (cert : V → RadialCert proto)
    (hacc : ∀ v : V,
      RadialLocalOK proto (vid v) (cert v) ((G.neighborFinset v).image fun u ↦ (vid u, cert u)))
    (E : RadialMapEnv G vid proto cert)
    (s : Fin (colorSubsets (planarColorNum p) p).length)
    (K : ((augRadialGraph E.M).induce
      {x : V ⊕ Face E.M |
        E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2}).ConnectedComponent)
    (C : RadialCompTD E s K) (f : Face E.M)
    (hx : (Sum.inr f : V ⊕ Face E.M) ∈
      {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ (colorSubsets (planarColorNum p) p)[s.1]'s.2,
        ⟨x, hx⟩ ∈ K.supp}) :
    NodeChildrenOK C ⟨.inr f, hx⟩ := by
  let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
  let H_I := (augRadialGraph E.M).induce {x : V ⊕ Face E.M | E.color x ∈ I}
  let KSet : Set (V ⊕ Face E.M) := {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
  set t := (C.nodeRec ⟨.inr f, hx⟩).1.1
  set Lf := E.faceLenFn f
  have hLf : 0 < Lf := E.faceLen_pos f
  let slotK (idx : Fin Lf) : Option KSet :=
    let d := E.faceDart f idx.1
    @dite _ (∃ y : KSet, y.1 = .inl d.fst ∧ C.tdParent y = some ⟨.inr f, hx⟩ ∧
        (C.nodeRec y).2.parentDart = ((vid d.fst, vid d.snd), false))
      (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)
  let optList : List (Option KSet) := (List.finRange Lf).map slotK
  let ch : List KSet := optList.filterMap id
  have hch_mem : ∀ u, u ∈ ch ↔ C.tdParent u = some ⟨.inr f, hx⟩ := by
    intro u
    simp only [ch, optList, List.mem_filterMap, List.mem_map, List.mem_finRange, true_and, id_eq]
    constructor
    · rintro ⟨o, ⟨idx, rfl⟩, hu⟩
      dsimp only [slotK] at hu
      split_ifs at hu with h1
      have hEq : h1.choose = u := Option.some.inj hu; rw [← hEq]; exact h1.choose_spec.2.1
    · intro hpar
      have htag := radialSound_child_tag hid proto cert hacc E s K C hpar
      rcases u with ⟨u, hu⟩
      cases u with
      | inr g => exact htag.elim
      | inl v =>
        obtain ⟨d, hdfst, hdf, hpd⟩ := htag
        obtain ⟨k, hklt, hkeq⟩ := E.faceDart_mem d
        rw [hdf] at hklt hkeq
        refine ⟨some ⟨.inl v, hu⟩, ⟨⟨k, hklt⟩, ?_⟩, rfl⟩
        have hex : ∃ y : KSet, y.1 = .inl (E.faceDart f k).fst ∧
            C.tdParent y = some ⟨.inr f, hx⟩ ∧
            (C.nodeRec y).2.parentDart =
              ((vid (E.faceDart f k).fst, vid (E.faceDart f k).snd), false) :=
          ⟨⟨.inl v, hu⟩, by simp [hkeq, hdfst], hpar, by simp [hkeq, hpd]⟩
        dsimp only [slotK]
        rw [dite_eq_left hex]
        congr 1; apply Subtype.ext
        exact hex.choose_spec.1.trans (by simp [hkeq, hdfst])
  have hch_nd : ch.Nodup := by
    apply filterMap_id_nodup_of_inj
    intro i j hi hj a ha hb
    simp only [optList, List.length_map, List.length_finRange] at hi hj
    simp only [optList, List.getElem_map, List.getElem_finRange] at ha hb
    dsimp only [slotK, Fin.cast] at ha hb
    split_ifs at ha with h1a; split_ifs at hb with h1b
    have heqa : h1a.choose = a := Option.some.inj ha
    have heqb : h1b.choose = a := Option.some.inj hb
    have hpd_eq := (heqa ▸ h1a.choose_spec.2.2).symm.trans (heqb ▸ h1b.choose_spec.2.2)
    have hfst : (E.faceDart f i).fst = (E.faceDart f j).fst :=
      hid (congrArg (fun p : (ℕ × ℕ) × Bool ↦ p.1.1) hpd_eq)
    have hsnd : (E.faceDart f i).snd = (E.faceDart f j).snd :=
      hid (congrArg (fun p : (ℕ × ℕ) × Bool ↦ p.1.2) hpd_eq)
    have hdeq : E.faceDart f i = E.faceDart f j :=
      SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
    have := congrArg (fun d ↦ (E.dRec d).faceIdx) hdeq
    rwa [E.faceDart_idx f i hi, E.faceDart_idx f j hj] at this
  let tabList : List (Option (proto.Tab (t + 1))) := optList.map (liftTabOpt proto C.nodeRec t)
  have htab_len : tabList.length = Lf := by simp [tabList, optList]
  have htab_slot : ∀ (k : ℕ) (hk : k < Lf),
      let d := E.faceDart f k
      tabList[k]'(by omega) =
        childSlotTab proto t (faceNodeId (E.faceIdFn f)) ((vid d.fst, vid d.snd), false)
          ((cert d.fst).node.entries s) := by
    intro k hk d
    simp only [tabList, optList, List.getElem_map, List.getElem_finRange]
    dsimp only [slotK, liftTabOpt, Fin.cast]
    cases hv_ent : (cert d.fst).node.entries s with
    | none =>
      have hno : ¬ ∃ y : KSet, y.1 = .inl d.fst ∧ C.tdParent y = some ⟨.inr f, hx⟩ ∧
          (C.nodeRec y).2.parentDart = ((vid d.fst, vid d.snd), false) := by
        rintro ⟨y, hy, _, _⟩
        have h1 := C.nodeRec_eq y; rw [hy] at h1
        simp only [RadialMapEnv.payload_inl] at h1
        rw [hv_ent] at h1; simp at h1
      rw [dite_eq_right hno]; rfl
    | some recV =>
      have hv_col : E.color (.inl d.fst) ∈ I :=
        (C.mem_some (.inl d.fst)).mp (Option.isSome_iff_exists.mpr ⟨recV, hv_ent⟩)
      have hadj_fv : (augRadialGraph E.M).Adj (.inr f) (.inl d.fst) := by
        have := vertexIncidentFace_fst E.M d; rwa [E.faceDart_face f k] at this
      have hv_K : (⟨.inl d.fst, hv_col⟩ : {z | E.color z ∈ I}) ∈ K.supp := by
        have h1 := hx.choose_spec; rw [ConnectedComponent.mem_supp_iff] at h1 ⊢
        have hadj_H : H_I.Adj ⟨.inr f, hx.choose⟩ ⟨.inl d.fst, hv_col⟩ := hadj_fv
        exact (ConnectedComponent.sound (Adj.reachable hadj_H)).symm.trans h1
      let yV : KSet := ⟨.inl d.fst, hv_col, hv_K⟩
      have hrecV_eq : recV = C.nodeRec yV :=
        Option.some.inj (hv_ent.symm.trans (C.nodeRec_eq yV))
      subst hrecV_eq
      rw [childSlotTab_some]
      by_cases hcond : (C.nodeRec yV).1.1 = t + 1 ∧
          (C.nodeRec yV).2.parentId = faceNodeId (E.faceIdFn f) ∧
          (C.nodeRec yV).2.parentDart = ((vid d.fst, vid d.snd), false)
      · have hy_ne : yV ≠ C.root := fun h ↦ by
          have := (radialCompTD_level_zero_iff C yV).mpr h; omega
        have hpy : C.tdParent yV = some ⟨.inr f, hx⟩ := C.par_of_id hy_ne hcond.2.1.symm
        have hex : ∃ y : KSet, y.1 = .inl d.fst ∧ C.tdParent y = some ⟨.inr f, hx⟩ ∧
            (C.nodeRec y).2.parentDart = ((vid d.fst, vid d.snd), false) :=
          ⟨yV, rfl, hpy, hcond.2.2⟩
        rw [dite_eq_left hex, dite_eq_left hcond]
        have hch_eq : hex.choose = yV := Subtype.ext hex.choose_spec.1
        dsimp only [liftTabOpt]
        rw [hch_eq, dite_eq_left hcond.1]
      · rw [dite_eq_right hcond]
        have hno : ¬ ∃ y : KSet, y.1 = .inl d.fst ∧ C.tdParent y = some ⟨.inr f, hx⟩ ∧
            (C.nodeRec y).2.parentDart = ((vid d.fst, vid d.snd), false) := by
          rintro ⟨y, hy, hpy, hpd⟩
          have hy_eq : y = yV := Subtype.ext hy
          subst hy_eq
          obtain ⟨_, _, hpid, hlev, _⟩ := C.par_spec hpy
          exact hcond ⟨hlev.symm, hpid, hpd⟩
        rw [dite_eq_right hno]
  let acc : Fin tabList.length → Option (proto.Tab (t + 1)) := fun i ↦
    (C.face_loop f hx i.1 (by omega)).choose.pref
  have hpos_tab : 0 < tabList.length := by omega
  have hacc0 : acc ⟨0, hpos_tab⟩ = tabList[0]'hpos_tab := by
    dsimp only [acc]
    let d0 := E.faceDart f 0
    have hd0_f : faceOf E.M d0 = f := E.faceDart_face f 0
    have h1c := ((hacc d0.fst).2 s).2.2.1 (vid d0.snd, cert d0.snd)
      (Finset.mem_image_of_mem _ ((G.mem_neighborFinset d0.fst d0.snd).mpr d0.adj))
      (E.dRec d0) (E.rec_out d0)
    obtain ⟨_, fAux0, haux0, hbase⟩ := h1c.2 (C.nodeRec ⟨.inr f, hx⟩)
      (by rw [(E.face_spec d0).2.1, hd0_f]; exact C.nodeRec_eq ⟨.inr f, hx⟩)
    have hfAux_eq : fAux0 = (C.face_loop f hx 0 hLf).choose := eq_of_heq
      (Sigma.mk.inj_iff.mp (Option.some.inj (haux0.symm.trans
        (C.face_loop f hx 0 hLf).choose_spec.1))).2
    subst hfAux_eq
    have hpref0 := (hbase (E.faceDart_idx f 0 hLf)).2.2
    rw [(E.face_spec d0).1, hd0_f] at hpref0
    exact hpref0.trans (htab_slot 0 hLf).symm
  have hacc_step : ∀ (i : ℕ) (hi : i + 1 < tabList.length),
      OptMergeStep (proto.checkMerge (t + 1) (C.nodeRec ⟨.inr f, hx⟩).2.ancInfo)
        (acc ⟨i, by omega⟩) (tabList[i + 1]'hi) (acc ⟨i + 1, hi⟩) := by
    intro i hi
    dsimp only [acc]
    let di := E.faceDart f i
    let di1 := E.faceDart f (i + 1)
    have hdi_f : faceOf E.M di = f := E.faceDart_face f i
    have h1d := ((hacc di.snd).2 s).2.2.2 (vid di.fst, cert di.fst)
      (Finset.mem_image_of_mem _ ((G.mem_neighborFinset di.snd di.fst).mpr di.adj.symm))
      (E.dRec di) (E.dRec di.symm) (E.rec_in di) (E.rec_out di.symm)
      (C.nodeRec ⟨.inr f, hx⟩)
      (by rw [(E.face_spec di).2.1, hdi_f]; exact C.nodeRec_eq ⟨.inr f, hx⟩)
    obtain ⟨fAux0, haux0, hstep_f, _⟩ := h1d
    have hf0 : fAux0 = (C.face_loop f hx i (by omega)).choose := eq_of_heq
      (Sigma.mk.inj_iff.mp (Option.some.inj (haux0.symm.trans
        (C.face_loop f hx i (by omega)).choose_spec.1))).2
    subst hf0
    obtain ⟨q', hq', hqid, rNext, hrNext, fAux', haux', _, _, hmerge⟩ :=
      hstep_f (by rw [E.faceDart_idx f i (by omega), E.faceLen_eq, hdi_f]; omega)
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hq'
    have hw'_eq : w' = di1.snd := by
      have h1 : vid w' = vid (E.M.facePerm di).snd := hqid.trans (E.rot_spec di.symm).2.1.symm
      rw [E.faceDart_next f i] at h1; exact hid h1
    have hdi1_fst : di1.fst = di.snd := by
      have := E.M.facePerm_fst di; rwa [E.faceDart_next f i] at this
    have hrNext_eq : rNext = E.dRec di1 := by
      have ho : edgeOutDart (vid di.snd) (vid w') (cert di.snd).pmap (cert w').pmap =
          some (E.dRec di1) := by
        have h1 := E.rec_out di1; rwa [hdi1_fst, ← hw'_eq] at h1
      exact Option.some.inj (hrNext.symm.trans ho)
    subst hrNext_eq
    have hf1 : fAux' = (C.face_loop f hx (i + 1) (by omega)).choose := eq_of_heq
      (Sigma.mk.inj_iff.mp (Option.some.inj (haux'.symm.trans
        (C.face_loop f hx (i + 1) (by omega)).choose_spec.1))).2
    subst hf1
    rw [htab_slot (i + 1) (by omega)]
    simpa [(E.face_spec di).1, hdi_f, ← hdi1_fst, hw'_eq] using hmerge
  obtain ⟨hchain_nil, hchain_pos⟩ := optionPrefixChain_sound hpos_tab hacc0 hacc_step
  have hopt_lev : ∀ u, some u ∈ optList → (C.nodeRec u).1.1 = t + 1 := fun u hu ↦
    (C.par_spec ((hch_mem u).mp (List.mem_filterMap.mpr ⟨some u, hu, rfl⟩))).2.2.2.choose.symm
  have hC_len : (tabList.filterMap id).length = ch.length :=
    filterMap_liftTabOpt_length proto C.nodeRec t optList hopt_lev
  have hC_get : ∀ (j : ℕ) (hj : j < ch.length)
      (hlev : (C.nodeRec (ch[j]'hj)).1.1 = t + 1),
      (tabList.filterMap id)[j]'(by omega) =
        proto.tabCast hlev (C.nodeRec (ch[j]'hj)).2.tab := fun j hj hlev ↦
    filterMap_liftTabOpt_getElem proto C.nodeRec t optList hopt_lev j hj hlev
  let dL := E.faceDart f (Lf - 1)
  have hdL_f : faceOf E.M dL = f := E.faceDart_face f (Lf - 1)
  have h1d_last := ((hacc dL.snd).2 s).2.2.2 (vid dL.fst, cert dL.fst)
    (Finset.mem_image_of_mem _ ((G.mem_neighborFinset dL.snd dL.fst).mpr dL.adj.symm))
    (E.dRec dL) (E.dRec dL.symm) (E.rec_in dL) (E.rec_out dL.symm)
    (C.nodeRec ⟨.inr f, hx⟩)
    (by rw [(E.face_spec dL).2.1, hdL_f]; exact C.nodeRec_eq ⟨.inr f, hx⟩)
  obtain ⟨fAuxL, hauxL, _, hlastL⟩ := h1d_last
  have hfAuxL_eq : fAuxL = (C.face_loop f hx (Lf - 1) (Nat.sub_lt hLf (by omega))).choose :=
    eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (hauxL.symm.trans
      (C.face_loop f hx (Lf - 1) (Nat.sub_lt hLf (by omega))).choose_spec.1))).2
  subst hfAuxL_eq
  have hlast_chk := (hlastL (by
    rw [E.faceDart_idx f (Lf - 1) (Nat.sub_lt hLf (by omega)), E.faceLen_eq,
      hdL_f]; exact Nat.sub_add_cancel hLf)).2.2.2.2.2.2
  have hfl_congr : ∀ {k₁ k₂ : ℕ} (h1 : k₁ < Lf) (h2 : k₂ < Lf), k₁ = k₂ →
      (C.face_loop f hx k₁ h1).choose = (C.face_loop f hx k₂ h2).choose := by
    rintro k₁ _ h1 h2 rfl; rfl
  have hlast_acc : acc ⟨tabList.length - 1, Nat.sub_lt hpos_tab (by omega)⟩ =
      (C.face_loop f hx (Lf - 1) (Nat.sub_lt hLf (by omega))).choose.pref := by
    dsimp only [acc]
    exact congrArg FaceSlotAux.pref
      (hfl_congr (by omega) (Nat.sub_lt hLf (by omega)) (by omega))
  by_cases hch_nil : ch = []
  · refine ⟨ch, fun j ↦ (by rw [hch_nil] at j; exact Fin.elim0 j), hch_nd, hch_mem,
      fun _ ↦ ?_, fun hp ↦ by simp [hch_nil] at hp, fun _ hj ↦ by simp [hch_nil] at hj,
      fun hp ↦ by simp [hch_nil] at hp⟩
    have hC_nil : tabList.filterMap id = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hC_len, hch_nil]; rfl)
    have hnone := hchain_nil hC_nil
    rw [hlast_acc] at hnone
    simpa [hnone, (E.face_spec dL).1, hdL_f] using hlast_chk
  · have hch_pos : 0 < ch.length := List.length_pos_iff.mpr hch_nil
    obtain ⟨pr0, hpr0_zero, hpr0_succ, hpr0_last⟩ := hchain_pos (by omega)
    let pr : Fin ch.length → proto.Tab (t + 1) := fun j ↦ pr0 ⟨j.1, by omega⟩
    refine ⟨ch, pr, hch_nd, hch_mem, fun hn ↦ (hch_nil hn).elim,
      fun hpos hlev ↦ hpr0_zero.trans (hC_get 0 hpos hlev),
      fun j hj hlev ↦ ?_, fun _ ↦ ?_⟩
    · have hstep := hpr0_succ j (by omega)
      rwa [hC_get (j + 1) hj hlev] at hstep
    · rw [hlast_acc] at hpr0_last
      rw [hpr0_last] at hlast_chk
      have hfin_last :
          (⟨(tabList.filterMap id).length - 1, Nat.sub_lt (by omega) (by omega)⟩ :
            Fin (tabList.filterMap id).length) =
          ⟨ch.length - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      dsimp only [pr]
      rw [← hfin_last]
      simpa [(E.face_spec dL).1, hdL_f] using hlast_chk

/-- **Soundness of `RadialDPCert`**: if every vertex of a finite connected graph `G` with injective
identifiers `vid` passes `RadialLocalOK`, then there exist a combinatorial planar map
`M : PlanarMap G`, an injective face-ID map `faceIdFn`, and a `planarColorNum p`-coloring `color`
of `V ⊕ Face M` such that every connected component `K` of every `≤ p`-color induced subgraph of
`R(G)` admits a `SpanningTD` of height `planarTreeHeight p`, a `Nodup` child list, and DP tables
satisfying all leaf, child-merge, parent-promotion, and root checks of `proto` with exact
`planarLocalAncInfo` boundary info. -/
theorem radialCert_sound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {vid : V → ℕ} (hid : Function.Injective vid)
    {p : ℕ} (proto : DPProto p) [DecidableEq (RadialCert proto)] (cert : V → RadialCert proto)
    (hacc : ∀ v : V,
      RadialLocalOK proto (vid v) (cert v) ((G.neighborFinset v).image fun u ↦ (vid u, cert u))) :
    ∃ (M : PlanarMap G) (faceIdFn : Face M → ℕ × ℕ) (color : V ⊕ Face M → Fin (planarColorNum p)),
      Function.Injective faceIdFn ∧
      ∀ (s : Fin (colorSubsets (planarColorNum p) p).length),
        let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
        let H_I := (augRadialGraph M).induce {x : V ⊕ Face M | color x ∈ I}
        ∀ (K : H_I.ConnectedComponent),
          let KSet : Set (V ⊕ Face M) := {x : V ⊕ Face M | ∃ hx : color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
          ∃ (S : SpanningTD ((augRadialGraph M).induce KSet) (planarTreeHeight p))
            (children : KSet → List KSet)
            (tab : ∀ x : KSet, proto.Tab (S.td.level x))
            (pref : ∀ x : KSet, Fin (children x).length → proto.Tab ((S.td.level x : ℕ) + 1)),
            (∀ x, (children x).Nodup) ∧
            (∀ x u, u ∈ children x ↔ S.td.parent u = some x) ∧
            (∀ x, children x = [] →
              proto.checkLeaf (S.td.level x)
                (FinAncInfo.ofLocalAncInfo
                  ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                    (nodeIdOf vid faceIdFn) isVertNat))
                (nodeIdOf vid faceIdFn x.1) (tab x)) ∧
            (∀ (x : KSet) (hpos : 0 < (children x).length)
                (hlev : (S.td.level ((children x)[0]'hpos) : ℕ) = (S.td.level x : ℕ) + 1),
              pref x ⟨0, hpos⟩ = proto.tabCast hlev (tab ((children x)[0]'hpos))) ∧
            (∀ (x : KSet) (j : ℕ) (hj : j + 1 < (children x).length)
                (hlev : (S.td.level ((children x)[j + 1]'hj) : ℕ) = (S.td.level x : ℕ) + 1),
              proto.checkMerge ((S.td.level x : ℕ) + 1)
                (FinAncInfo.ofLocalAncInfo
                  ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                    (nodeIdOf vid faceIdFn) isVertNat))
                (pref x ⟨j, by omega⟩) (proto.tabCast hlev (tab ((children x)[j + 1]'hj)))
                (pref x ⟨j + 1, hj⟩)) ∧
            (∀ (x : KSet) (hpos : 0 < (children x).length),
              proto.checkParent (S.td.level x)
                (FinAncInfo.ofLocalAncInfo
                  ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild x i).1)).map
                    (nodeIdOf vid faceIdFn) isVertNat))
                (pref x ⟨(children x).length - 1, Nat.sub_lt hpos (by omega)⟩) (tab x)) ∧
            proto.checkRoot (proto.tabCast S.level_root (tab S.root)) := by
  obtain ⟨E⟩ := exists_radialMapEnv hconn hid proto cert hacc
  refine ⟨E.M, E.faceIdFn, E.color, E.faceId_inj, fun s K ↦ ?_⟩
  obtain ⟨C⟩ := exists_radialCompTD hid proto cert hacc E s K
  let I := (colorSubsets (planarColorNum p) p)[s.1]'s.2
  let KSet : Set (V ⊕ Face E.M) := {x : V ⊕ Face E.M | ∃ hx : E.color x ∈ I, ⟨x, hx⟩ ∈ K.supp}
  have hnode_children : ∀ x : KSet, NodeChildrenOK C x := by
    rintro ⟨x, hx⟩
    cases x with
    | inl v => exact radialSound_vertex_children hid proto cert hacc E s K C v hx
    | inr f => exact radialSound_face_children hid proto cert hacc E s K C f hx
  let children : KSet → List KSet := fun x ↦ (hnode_children x).choose
  let pref : ∀ x : KSet, Fin (children x).length →
      proto.Tab ((C.toSpanningTD.td.level x : ℕ) + 1) :=
    fun x ↦ (hnode_children x).choose_spec.choose
  have hanc_C : ∀ x : KSet, (C.nodeRec x).2.ancInfo =
      FinAncInfo.ofLocalAncInfo
        ((planarLocalAncInfo E.M (fun i ↦ (C.toSpanningTD.ancAtChild x i).1)).map
          (nodeIdOf vid E.faceIdFn) isVertNat) := C.ancInfo_eq
  refine ⟨C.toSpanningTD, children, fun x ↦ (C.nodeRec x).2.tab, pref,
    fun x ↦ (hnode_children x).choose_spec.choose_spec.1,
    fun x u ↦ (hnode_children x).choose_spec.choose_spec.2.1 u,
    fun x hnil ↦ ?_, fun x hpos hlev ↦ ?_, fun x j hj hlev ↦ ?_, fun x hpos ↦ ?_, C.root_ok⟩
  · rw [← hanc_C x]
    exact (hnode_children x).choose_spec.choose_spec.2.2.1 hnil
  · exact (hnode_children x).choose_spec.choose_spec.2.2.2.1 hpos hlev
  · rw [← hanc_C x]
    exact (hnode_children x).choose_spec.choose_spec.2.2.2.2.1 j hj hlev
  · rw [← hanc_C x]
    exact (hnode_children x).choose_spec.choose_spec.2.2.2.2.2 hpos

end RadialCertSound

end Papers.arxiv_2607_13677
