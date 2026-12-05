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

public import Papers.arxiv_2609_25188.TimeDilationRule

/-!
# Time-Dilation Local Rule and 2:1 Space-Time Trajectory

This module formalizes the concrete 2:1 time-dilation space-time diagram
(`figs/Space_time_diagram_ex2.tex`) from Section 4.3 and Example 4.3 of Pablo Arrighi, Marin
Costes, and Luidnel Maignan, *Causal graph
rewriting* (`arXiv:2609.25188v1`), under standard Lean axioms.

## Main declarations and source correspondence

* `main.tex` (Section 4.3, lines 1914–1974;
  `figs/Space_time_diagram_ex2.tex`):
  - Initial 1D graph: `tdSpaceTimeInit`, `tdSpaceTimeInit_mem_tdClosedFamily`.
  - Concrete 2:1 schedule and trajectory theorems: `tdSpaceTimeSchedule`,
    `tdSpaceTimeSchedule_def`, `tdSpaceTimeSchedule_valid`, `tdSpaceTime_blocked_at_one`,
    `tdSpaceTimeDiagram_two_to_one`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### Concrete 2:1 Time-Dilation Space-Time Diagram (`figs/Space_time_diagram_ex2.tex`) -/

private def tdInitSigma (k : ℤ) : TDState :=
  if k = -5 then .normal (false, true)
  else if k = 0 then .red
  else if k = 1 then .normal (false, true)
  else .normal (false, false)

private def tdInitRank (k : ℤ) : ℕ := if k % 2 = 0 then 0 else 1

private lemma tdInitRank_le (x : ℤ) : tdInitRank x ≤ 1 := by
  dsimp [tdInitRank]; split_ifs <;> omega

private lemma tdInitRank_dir (k : ℤ) :
    if decide (Even k) then tdInitRank k < tdInitRank (k + 1)
    else tdInitRank (k + 1) < tdInitRank k := by
  dsimp [tdInitRank]
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · have he : decide (Even k) = true := decide_eq_true (Int.even_iff.mpr hk)
    simp only [he, ↓reduceIte]; split_ifs <;> omega
  · have hne : decide (Even k) = false := decide_eq_false (by rw [Int.even_iff]; omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/-- Initial 1D causal graph for the 2:1 time-dilation example, induced on positions
`{-5, -4, -3, -2, -1, 0, 1, 2, 3}` with a `.red` dilation vertex at `0` and right-moving test
particles at `-5` (left region) and `1` (right region). -/
noncomputable def tdSpaceTimeInit : CausalGraph ℤ TDPort TDState :=
  (tdLineGraph (fun k ↦ decide (Even k)) (fun _ ↦ true) tdInitSigma tdInitRank 1
    tdInitRank_le tdInitRank_dir).inducePos {x | -5 ≤ x ∧ x ≤ 3}

/-- The initial space-time graph `tdSpaceTimeInit` belongs to `tdClosedFamily`. -/
theorem tdSpaceTimeInit_mem_tdClosedFamily : tdSpaceTimeInit ∈ tdClosedFamily :=
  isClosedFamily_tdClosedFamily.le_mem
    (tdLineGraph_mem_tdClosedFamily _ _ _ _ _ tdInitRank_le tdInitRank_dir)
    (CausalGraph.inducePos_le _ _)

private def nameEq (a b : Name ℤ) : Bool := a.time == b.time && a.pos == b.pos

private lemma nameEq_iff {a b : Name ℤ} : nameEq a b = true ↔ a = b := by
  rcases a; rcases b; simp [nameEq, Name.mk.injEq]

private lemma neg_nameEq {a b : Name ℤ} : (!nameEq a b) = true ↔ a ≠ b := by
  by_cases h : nameEq a b <;> simp [h, ← nameEq_iff]

private def tdPortEq : TDPort → TDPort → Bool
  | .l, .l => true | .l', .l' => true | .r, .r => true | _, _ => false

private lemma tdPortEq_iff {a b : TDPort} : tdPortEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [tdPortEq]

private def portRefEq (a b : PortName ℤ TDPort) : Bool :=
  nameEq a.vertex b.vertex && tdPortEq a.port b.port

private lemma portRefEq_iff {a b : PortName ℤ TDPort} : portRefEq a b = true ↔ a = b := by
  rcases a; rcases b; simp [portRefEq, nameEq_iff, tdPortEq_iff, PortRef.mk.injEq]

private def edgeEq (e₁ e₂ : PortName ℤ TDPort × PortName ℤ TDPort) : Bool :=
  portRefEq e₁.1 e₂.1 && portRefEq e₁.2 e₂.2

private lemma edgeEq_iff {e₁ e₂ : PortName ℤ TDPort × PortName ℤ TDPort} :
    edgeEq e₁ e₂ = true ↔ e₁ = e₂ := by
  rcases e₁; rcases e₂; simp [edgeEq, portRefEq_iff, Prod.ext_iff]

private lemma neg_edgeEq {e₁ e₂ : PortName ℤ TDPort × PortName ℤ TDPort} :
    (!edgeEq e₁ e₂) = true ↔ e₁ ≠ e₂ := by
  by_cases h : edgeEq e₁ e₂ <;> simp [h, ← edgeEq_iff]

private def tdStateEq : TDState → TDState → Bool
  | .normal (l₁, r₁), .normal (l₂, r₂) => l₁ == l₂ && r₁ == r₂
  | .green, .green => true
  | .red, .red => true
  | _, _ => false

private lemma tdStateEq_iff {a b : TDState} : tdStateEq a b = true ↔ a = b := by
  cases a with
  | normal p =>
    rcases p with ⟨l₁, r₁⟩
    cases b with
    | normal q => rcases q with ⟨l₂, r₂⟩; simp [tdStateEq]
    | green | red => simp [tdStateEq]
  | green => cases b <;> simp [tdStateEq]
  | red => cases b <;> simp [tdStateEq]

private lemma tdStep_fst (u v w : Name ℤ) (su' sv' sw' : TDState) (p : Name ℤ × TDState) :
    (if nameEq p.1 u then (⟨u.time + 1, u.pos⟩, su')
     else if nameEq p.1 v then (p.1, sv')
     else if nameEq p.1 w then (p.1, sw') else p).1 =
      if p.1 = u then ⟨u.time + 1, u.pos⟩ else p.1 := by
  simp only [nameEq_iff]; split_ifs <;> rfl

private structure TDGraphSpec where
  internals : List (Name ℤ × TDState)
  edges : List (PortName ℤ TDPort × PortName ℤ TDPort)

private def lookupState (l : List (Name ℤ × TDState)) (z : Name ℤ) : Option TDState :=
  (l.find? fun p ↦ nameEq p.1 z).map Prod.snd

private lemma lookupState_mem_of_pairwise {l : List (Name ℤ × TDState)}
    (hpw : l.Pairwise (fun a b ↦ !nameEq a.1 b.1)) {z : Name ℤ} {s : TDState} :
    lookupState l z = some s ↔ (z, s) ∈ l := by
  induction l with
  | nil => simp [lookupState]
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw; rcases hd with ⟨u, su⟩
    by_cases hzu : nameEq u z = true
    · obtain rfl := nameEq_iff.mp hzu
      have hnot : ∀ s', (u, s') ∉ tl := fun s' hm ↦ by
        have := hpw.1 (u, s') hm; simp [nameEq] at this
      simp [lookupState, hzu, eq_comm, hnot]
    · have hneq : u ≠ z := fun h ↦ hzu (nameEq_iff.mpr h)
      simpa [lookupState, Bool.eq_false_iff.mpr hzu, hneq.symm] using ih hpw.2

private def MatchesSpec (G : CausalGraph ℤ TDPort TDState) (sp : TDGraphSpec) : Prop :=
  G ∈ tdClosedFamily ∧ sp.internals.Pairwise (fun a b ↦ !nameEq a.1 b.1) ∧
  (∀ u, u ∈ G.internal ↔ ∃ p ∈ sp.internals, p.1 = u) ∧
  (∀ e, e ∈ G.edges ↔ e ∈ sp.edges) ∧
  (∀ u ∈ G.internal, G.state u = lookupState sp.internals u)

private def tdIsLeft : TDPort → Bool | .l => true | .l' => true | .r => false
private lemma tdIsLeft_eq (p : TDPort) : tdIsLeft p = p.isLeft := by cases p <;> simp [tdIsLeft]

private def tdIsRed : TDState → Bool | .red => true | _ => false
private lemma tdIsRed_eq (s : TDState) : tdIsRed s = s.isRed := by cases s <;> simp [tdIsRed]

private def tdClearLeft : TDState → TDState | .normal (_, r) => .normal (false, r) | s => s
private lemma tdClearLeft_eq (s : TDState) : tdClearLeft s = s.clearLeft := by
  cases s with
  | normal p => rcases p with ⟨l, r⟩; simp [tdClearLeft]
  | green => simp [tdClearLeft]
  | red => simp [tdClearLeft]

private def tdClearRight : TDState → TDState | .normal (l, _) => .normal (l, false) | s => s
private lemma tdClearRight_eq (s : TDState) : tdClearRight s = s.clearRight := by
  cases s with
  | normal p => rcases p with ⟨l, r⟩; simp [tdClearRight]
  | green => simp [tdClearRight]
  | red => simp [tdClearRight]

private def tdLeftP : TDState → Bool | .normal (l, _) => l | _ => false
private lemma tdLeftP_eq (s : TDState) : tdLeftP s = s.leftParticle := by
  cases s with
  | normal p => rcases p with ⟨l, r⟩; simp [tdLeftP]
  | green => simp [tdLeftP]
  | red => simp [tdLeftP]

private def tdRightP : TDState → Bool | .normal (_, r) => r | _ => false
private lemma tdRightP_eq (s : TDState) : tdRightP s = s.rightParticle := by
  cases s with
  | normal p => rcases p with ⟨l, r⟩; simp [tdRightP]
  | green => simp [tdRightP]
  | red => simp [tdRightP]

private def tdNextCenter : TDState → TDState → TDState → TDState
  | .normal _, sv, sw => .normal (tdLeftP sw, tdRightP sv)
  | .green, _, _ => .red
  | .red, _, _ => .green
private lemma tdNextCenter_eq (su sv sw : TDState) :
    tdNextCenter su sv sw = su.nextCenter sv sw := by
  cases su with
  | normal p => rcases p with ⟨l, r⟩; simp [tdNextCenter, tdLeftP_eq, tdRightP_eq]
  | green => simp [tdNextCenter]
  | red => simp [tdNextCenter]

private def tdSpecStep (x : ℤ) (sp : TDGraphSpec) : Option TDGraphSpec :=
  match sp.internals.find? fun p ↦ p.1.pos == x with
  | none => none
  | some (u, su) =>
    if sp.edges.any fun e ↦ nameEq e.2.vertex u then none else
    match sp.edges.find?
        fun e ↦ nameEq e.1.vertex u && tdIsLeft e.1.port && tdPortEq e.2.port .r with
    | none => none
    | some eL =>
      match sp.edges.find?
          fun e ↦ nameEq e.1.vertex u && tdPortEq e.1.port .r && tdIsLeft e.2.port with
      | none => none
      | some eR =>
        match lookupState sp.internals eL.2.vertex, lookupState sp.internals eR.2.vertex with
        | some sv, some sw =>
          let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
          let ints' := sp.internals.map fun p ↦
            if nameEq p.1 u then (u', tdNextCenter su sv sw)
            else if nameEq p.1 eL.2.vertex then (p.1, tdClearRight sv)
            else if nameEq p.1 eR.2.vertex then (p.1, tdClearLeft sw) else p
          let eNew := if tdIsRed su then (⟨u', .r⟩, ⟨eR.2.vertex, .l'⟩)
            else (⟨eR.2.vertex, .l⟩, ⟨u', .r⟩)
          some ⟨ints', (⟨eL.2.vertex, .r⟩, ⟨u', .l⟩) :: eNew ::
            sp.edges.filter fun e ↦ !edgeEq e eL && !edgeEq e eR⟩
        | _, _ => none

private def tdCheckTrace : List ℤ → TDGraphSpec → Option TDGraphSpec
  | [], sp => some sp
  | x :: ω, sp =>
    match tdCheckTrace ω sp with
    | none => none
    | some sp₁ => tdSpecStep x sp₁

private lemma matchesSpec_step {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    {sp sp' : TDGraphSpec} (hm : MatchesSpec G sp) (hstep : tdSpecStep x sp = some sp') :
    G ∈ tdNbhdScheme.dom x ∧ MatchesSpec (tdLocalRule x G) sp' := by
  rcases hm with ⟨hG, hpw, hI, hE, hS⟩; dsimp [tdSpecStep] at hstep
  rcases hfu : sp.internals.find? (fun p ↦ p.1.pos == x) with _ | ⟨u, su⟩
  · simp [hfu] at hstep
  have hpu := List.mem_of_find?_eq_some hfu
  have hux : u.pos = x := by simpa using List.find?_some hfu
  have huI : u ∈ G.internal := (hI u).mpr ⟨(u, su), hpu, rfl⟩
  by_cases hany : (sp.edges.any fun e ↦ nameEq e.2.vertex u) = true
  · simp [hfu, hany] at hstep
  have huP : u ∈ G.past := G.mem_past_iff.mpr ⟨huI, fun _ ha ↦ by
    obtain ⟨_, _, he⟩ := G.adj_iff.mp ha
    exact hany (List.any_eq_true.mpr ⟨_, (hE _).mp he, nameEq_iff.mpr rfl⟩)⟩
  simp only [hfu, Bool.eq_false_iff.mpr hany, Bool.false_eq_true, ↓reduceIte] at hstep
  rcases hfeL : sp.edges.find?
      (fun e ↦ nameEq e.1.vertex u && tdIsLeft e.1.port && tdPortEq e.2.port .r) with
      _ | ⟨⟨aL, pl⟩, ⟨v, rL⟩⟩; · simp [hfeL] at hstep
  have heL_mem := List.mem_of_find?_eq_some hfeL
  obtain ⟨⟨hau, hpl⟩, hrL⟩ : (aL = u ∧ pl.isLeft = true) ∧ rL = .r := by
    simpa [nameEq_iff, tdIsLeft_eq, tdPortEq_iff] using List.find?_some hfeL
  have hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges := (hE _).mpr (hau ▸ hrL ▸ heL_mem)
  rcases hfeR : sp.edges.find?
      (fun e ↦ nameEq e.1.vertex u && tdPortEq e.1.port .r && tdIsLeft e.2.port) with
      _ | ⟨⟨aR, rR⟩, ⟨w, pw⟩⟩; · simp [hfeL, hfeR] at hstep
  have heR_mem := List.mem_of_find?_eq_some hfeR
  obtain ⟨⟨haR, hrR⟩, hpwL⟩ : (aR = u ∧ rR = .r) ∧ pw.isLeft = true := by
    simpa [nameEq_iff, tdIsLeft_eq, tdPortEq_iff] using List.find?_some hfeR
  have her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges := (hE _).mpr (haR ▸ hrR ▸ heR_mem)
  simp only [hfeL, hfeR] at hstep
  rcases hsvL : lookupState sp.internals v with _ | sv; · simp [hsvL] at hstep
  rcases hswL : lookupState sp.internals w with _ | sw; · simp [hsvL, hswL] at hstep
  simp only [hsvL, hswL, Option.some.injEq] at hstep; subst hstep
  simp only [tdNextCenter_eq, tdClearRight_eq, tdClearLeft_eq, tdIsRed_eq]
  have hlk := @lookupState_mem_of_pairwise _ hpw
  have hvI : v ∈ G.internal := (hI v).mpr ⟨_, hlk.mp hsvL, rfl⟩
  have hwI : w ∈ G.internal := (hI w).mpr ⟨_, hlk.mp hswL, rfl⟩
  have hsuG : G.state u = some su := (hS u huI).trans (hlk.mpr hpu)
  have hsvG : G.state v = some sv := (hS v hvI).trans hsvL
  have hswG : G.state w = some sw := (hS w hwI).trans hswL
  refine ⟨mem_tdNbhdScheme_dom_iff.mpr
    (mem_tdDom_iff.mpr ⟨hG, u, huP, hux, v, w, pl, pw, hpl, hpwL, hvI, hwI, hel, her⟩), ?_⟩
  have hparts :=
    tdLocalRule_apply_disk_parts hG hpl hpwL huP hux hvI hwI hel her hsuG hsvG hswG
  obtain ⟨_, hu'notV, hvu, hwu, _, _, hvw⟩ := tdFlip_basics hG huI hvI hwI hpl hpwL hel her
  have hu'notI : (⟨u.time + 1, u.pos⟩ : Name ℤ) ∉ G.internal :=
    fun h ↦ hu'notV (G.mem_verts_iff.mpr (Or.inl h))
  have hpw' : (List.map (fun p : Name ℤ × TDState ↦
      if nameEq p.1 u then (⟨u.time + 1, u.pos⟩, su.nextCenter sv sw)
      else if nameEq p.1 v then (p.1, sv.clearRight)
      else if nameEq p.1 w then (p.1, sw.clearLeft) else p) sp.internals).Pairwise
      (fun a b ↦ !nameEq a.1 b.1) := by
    rw [List.pairwise_map]; refine hpw.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have hne := neg_nameEq.mp hab; rw [neg_nameEq, tdStep_fst, tdStep_fst]
    split_ifs with ha1 hb1
    · exact absurd (ha1.trans hb1.symm) hne
    · exact fun h ↦ hu'notI (h.symm ▸ (hI b.1).mpr ⟨b, hb, rfl⟩)
    · exact fun h ↦ hu'notI (h ▸ (hI a.1).mpr ⟨a, ha, rfl⟩)
    · exact hne
  refine ⟨tdLocalRule.apply_mem hG, hpw', fun z ↦ ?_, fun e ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hparts.1]; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      List.mem_map]
    refine ⟨?_, fun ⟨_, ⟨⟨a, sa⟩, ham, rfl⟩, hEq⟩ ↦ ?_⟩
    · rintro (rfl | ⟨hzI, hzu⟩)
      · exact ⟨_, ⟨(u, su), hpu, rfl⟩, by simp [nameEq_iff]⟩
      · obtain ⟨p, hpm, rfl⟩ := (hI z).mp hzI
        exact ⟨_, ⟨p, hpm, rfl⟩, by simp [tdStep_fst, hzu]⟩
    · rw [← hEq, tdStep_fst]; split_ifs with h1
      exacts [Or.inl rfl, Or.inr ⟨(hI _).mpr ⟨_, ham, rfl⟩, h1⟩]
  · rw [hparts.2.2.1]; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      List.mem_cons, List.mem_filter, Bool.and_eq_true, neg_edgeEq, hau, hrL, haR, hrR, hE]
    tauto
  · rw [hparts.1] at hz; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | ⟨hzI, hzu⟩
    · rw [hparts.2.2.2.1, eq_comm, lookupState_mem_of_pairwise hpw', List.mem_map]
      exact ⟨(u, su), hpu, by simp [nameEq_iff]⟩
    · by_cases hzv : z = v
      · rw [hzv, hparts.2.2.2.2.1, eq_comm, lookupState_mem_of_pairwise hpw', List.mem_map]
        exact ⟨(v, sv), hlk.mp hsvL, by simp [hvu, nameEq_iff]⟩
      by_cases hzw : z = w
      · rw [hzw, hparts.2.2.2.2.2, eq_comm, lookupState_mem_of_pairwise hpw', List.mem_map]
        exact ⟨(w, sw), hlk.mp hswL, by simp [hwu, hvw.symm, nameEq_iff]⟩
      obtain ⟨sz, hsz⟩ := tdClosedFamily_state_isSome hG hzI
      have hzu' : z ≠ ⟨u.time + 1, u.pos⟩ := fun h ↦ hu'notI (h ▸ hzI)
      rw [tdLocalRule_apply_of_mem_dom hG hpl hpwL huP hux hvI hwI hel her hsuG hsvG hswG,
        flipOrDilateTDVertex_state]
      simp only [hzu', hzv, hzw, hzu, ↓reduceIte, hsz]
      rw [eq_comm, lookupState_mem_of_pairwise hpw', List.mem_map]
      exact ⟨(z, sz), hlk.mp ((hS z hzI).symm.trans hsz), by simp [hzv, hzw, hzu, nameEq_iff]⟩

private lemma validSeq_of_tdCheckTrace {ω : List ℤ} {G : CausalGraph ℤ TDPort TDState}
    {sp sp' : TDGraphSpec} (hm : MatchesSpec G sp) (hchk : tdCheckTrace ω sp = some sp') :
    ValidSeq tdNbhdScheme tdLocalRule G ω ∧ MatchesSpec (actSeq tdLocalRule ω G) sp' := by
  induction ω generalizing sp' with
  | nil =>
    simp only [tdCheckTrace, Option.some.injEq] at hchk; subst hchk
    exact ⟨validSeq_nil _ _ G, by simpa [actSeq_nil] using hm⟩
  | cons x ω ih =>
    dsimp [tdCheckTrace] at hchk
    rcases hc : tdCheckTrace ω sp with _ | sp₁; · simp [hc] at hchk
    simp only [hc] at hchk; obtain ⟨hval, hm₁⟩ := ih hc
    obtain ⟨hdom, hm'⟩ := matchesSpec_step hm₁ hchk
    exact ⟨validSeq_cons_iff.mpr ⟨hval, hdom⟩, by simpa [actSeq_cons] using hm'⟩

private def hasName (sp : TDGraphSpec) (u : Name ℤ) : Bool :=
  sp.internals.any fun p ↦ nameEq p.1 u

private lemma spec_name {G : CausalGraph ℤ TDPort TDState} {sp : TDGraphSpec}
    (hm : MatchesSpec G sp) {u : Name ℤ} (h : hasName sp u = true) : u ∈ G.internal := by
  rw [hasName, List.any_eq_true] at h; rcases h with ⟨p, hp, hpu⟩
  exact (hm.2.2.1 u).mpr ⟨p, hp, nameEq_iff.mp hpu⟩

private def hasInternalState (sp : TDGraphSpec) (u : Name ℤ) (s : TDState) : Bool :=
  sp.internals.any fun p ↦ nameEq p.1 u && tdStateEq p.2 s

private lemma spec_state {G : CausalGraph ℤ TDPort TDState} {sp : TDGraphSpec}
    (hm : MatchesSpec G sp) {u : Name ℤ} {s : TDState}
    (h : hasInternalState sp u s = true) : u ∈ G.internal ∧ G.state u = some s := by
  rw [hasInternalState, List.any_eq_true] at h; rcases h with ⟨⟨v, sv⟩, hv, hEq⟩
  simp only [Bool.and_eq_true, tdStateEq_iff, nameEq_iff] at hEq
  rcases hEq with ⟨hvu, rfl⟩; subst hvu
  have hu : v ∈ G.internal := (hm.2.2.1 v).mpr ⟨_, hv, rfl⟩
  exact ⟨hu, (hm.2.2.2.2 v hu).trans ((lookupState_mem_of_pairwise hm.2.1).mpr hv)⟩

private def hasEdge (sp : TDGraphSpec) (e : PortName ℤ TDPort × PortName ℤ TDPort) : Bool :=
  sp.edges.any fun e' ↦ edgeEq e' e

private lemma spec_edge {G : CausalGraph ℤ TDPort TDState} {sp : TDGraphSpec}
    (hm : MatchesSpec G sp) {e : PortName ℤ TDPort × PortName ℤ TDPort}
    (h : hasEdge sp e = true) : e ∈ G.edges := by
  rw [hasEdge, List.any_eq_true] at h; rcases h with ⟨e', he', hEq⟩
  exact (hm.2.2.2.1 e).mpr ((edgeEq_iff.mp hEq) ▸ he')

private def tdInitSpec : TDGraphSpec where
  internals := ([-5, -4, -3, -2, -1, 0, 1, 2, 3] : List ℤ).map fun x ↦ (⟨0, x⟩, tdInitSigma x)
  edges := ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3] : List ℤ).map fun k ↦
    if k % 2 == 0 then (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
    else (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)

private lemma matchesSpec_tdSpaceTimeInit : MatchesSpec tdSpaceTimeInit tdInitSpec := by
  have hpw : tdInitSpec.internals.Pairwise (fun a b ↦ !nameEq a.1 b.1) := by decide
  have hev : ∀ k : ℤ, decide (Even k) = (k % 2 == 0) :=
    fun k ↦ by rw [Bool.eq_iff_iff]; simp [Int.even_iff]
  let L := tdLineGraph (fun k ↦ decide (Even k)) (fun _ ↦ true) tdInitSigma tdInitRank 1
    tdInitRank_le tdInitRank_dir
  have hI :
      ∀ u : Name ℤ, u ∈ tdSpaceTimeInit.internal ↔ ∃ p ∈ tdInitSpec.internals, p.1 = u := by
    rintro ⟨t, x⟩; simp only [tdSpaceTimeInit, CausalGraph.inducePos_internal, tdLineGraph_internal,
      Set.mem_inter_iff, Set.mem_ofPred, Name.mem_liftPos_iff, tdInitSpec, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨_, ⟨x, by omega, rfl⟩, rfl⟩,
      fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ by cases h; exact ⟨rfl, by omega⟩⟩
  have hE : ∀ e, e ∈ tdSpaceTimeInit.edges ↔ e ∈ tdInitSpec.edges := fun e ↦ by
    simp only [tdSpaceTimeInit, CausalGraph.inducePos_edges, tdLineGraph_edges,
      tdLineGraph_internal, Set.mem_ofPred, Set.mem_inter_iff, Name.mem_liftPos_iff, tdInitSpec,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun ⟨⟨k, hk⟩, h⟩ ↦ ?_, ?_⟩
    · by_cases he : k % 2 = 0 <;> simp only [hev k, beq_iff_eq, he, ↓reduceIte] at hk <;>
        subst hk <;> rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
        exact ⟨k, by dsimp at h1 h2; omega, by simp [he]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, by by_cases he : k % 2 = 0 <;> simp [hev, he]⟩, ?_⟩
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨rfl, by decide⟩ | exact Or.inr ⟨rfl, by decide⟩
  refine ⟨tdSpaceTimeInit_mem_tdClosedFamily, hpw, hI, hE, fun u hu ↦ ?_⟩
  obtain ⟨⟨z, sz⟩, hzm, huEq⟩ := (hI u).mp hu; dsimp at huEq; subst huEq
  have huL : z ∈ L.internal ∩ Name.liftPos {x | -5 ≤ x ∧ x ≤ 3} :=
    CausalGraph.inducePos_internal _ _ ▸ hu
  rw [tdSpaceTimeInit,
    CausalGraph.inducePos_state_of_mem _ _ huL.1 (Name.mem_liftPos_iff.mp huL.2)]
  obtain ⟨k, hk, hEq⟩ := List.mem_map.mp hzm; cases hEq
  rw [show L.state ⟨0, k⟩ = some (tdInitSigma k) from tdLineGraph_state_zero ..]
  symm; exact (lookupState_mem_of_pairwise hpw).mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)

/-- Valid 10-step update schedule exhibiting the 2:1 time-dilation rate anomaly on
`tdSpaceTimeInit`: right-to-left execution fires `-4, -2, 0 (red→green), 2, -3, -1,
0 (green→red), 1, -2, -1`. -/
def tdSpaceTimeSchedule : List ℤ := [-1, -2, 1, 0, -1, -3, 2, 0, -2, -4]

theorem tdSpaceTimeSchedule_def :
    tdSpaceTimeSchedule = [-1, -2, 1, 0, -1, -3, 2, 0, -2, -4] := by rfl

private def tdVerifyMid : Bool :=
  match tdCheckTrace [2, 0, -2, -4] tdInitSpec with
  | none => false
  | some sp => hasInternalState sp ⟨1, 0⟩ .green &&
      hasEdge sp (⟨⟨1, 0⟩, .r⟩, ⟨⟨0, 1⟩, .l'⟩) && hasName sp ⟨0, 1⟩

private def tdVerifyFinal : Bool :=
  match tdCheckTrace tdSpaceTimeSchedule tdInitSpec with
  | none => false
  | some sp => hasName sp ⟨2, -2⟩ && hasName sp ⟨2, -1⟩ &&
      hasInternalState sp ⟨2, 0⟩ .red && hasName sp ⟨1, 1⟩ && hasName sp ⟨1, 2⟩ &&
      hasInternalState sp ⟨2, -1⟩ (.normal (false, true)) &&
      hasInternalState sp ⟨1, 2⟩ (.normal (false, true))

/-- `tdSpaceTimeSchedule` is a valid asynchronous update sequence from `tdSpaceTimeInit`. -/
theorem tdSpaceTimeSchedule_valid :
    ValidSeq tdNbhdScheme tdLocalRule tdSpaceTimeInit tdSpaceTimeSchedule := by
  have hv : tdVerifyFinal = true := by decide
  rcases hc : tdCheckTrace tdSpaceTimeSchedule tdInitSpec with _ | sp
  · simp [tdVerifyFinal, hc] at hv
  · exact (validSeq_of_tdCheckTrace matchesSpec_tdSpaceTimeInit hc).1

/-- Anomaly obstruction: after the first 4 steps `[2, 0, -2, -4]`, vertex `⟨0, 1⟩` is blocked
from updating because `0` (`⟨0, 0⟩ → ⟨1, 0⟩`, `.green`) created the anomalous forward edge
`(⟨⟨1, 0⟩, .r⟩, ⟨⟨0, 1⟩, .l'⟩)`. -/
theorem tdSpaceTime_blocked_at_one :
    let G₄ := actSeq tdLocalRule [2, 0, -2, -4] tdSpaceTimeInit
    G₄.state ⟨1, 0⟩ = some .green ∧
      (⟨⟨1, 0⟩, .r⟩, ⟨⟨0, 1⟩, .l'⟩) ∈ G₄.edges ∧
      G₄ ∉ tdNbhdScheme.dom 1 := by
  have hv : tdVerifyMid = true := by decide
  rcases hc : tdCheckTrace [2, 0, -2, -4] tdInitSpec with _ | sp
  · simp [tdVerifyMid, hc] at hv
  · simp only [tdVerifyMid, hc, Bool.and_eq_true] at hv
    obtain ⟨_, hm⟩ := validSeq_of_tdCheckTrace matchesSpec_tdSpaceTimeInit hc
    have he := spec_edge hm hv.1.2
    refine ⟨(spec_state hm hv.1.1).2, he, fun hdom ↦ ?_⟩
    rw [mem_tdNbhdScheme_dom_iff, mem_tdDom_iff] at hdom
    rcases hdom with ⟨_, u, huP, hux, _⟩
    have hu_eq := (actSeq ..).unique_pos
      ((actSeq ..).mem_verts_iff.mpr (Or.inl (CausalGraph.mem_past_iff.mp huP).1))
      ((actSeq ..).mem_verts_iff.mpr (Or.inl (spec_name hm hv.2))) hux
    exact (CausalGraph.mem_past_iff.mp huP).2 ⟨1, 0⟩
      ((actSeq ..).adj_iff.mpr ⟨.r, .l', hu_eq ▸ he⟩)

/-- Concrete 2:1 time-dilation theorem: under `tdLocalRule`,
`H' = actSeq tdLocalRule tdSpaceTimeSchedule tdSpaceTimeInit` lies in
`spaceTimeDiagram tdNbhdScheme tdLocalRule tdSpaceTimeInit`, the dilation vertex at `0` completes
two cycles (`red → green → red`) to `⟨2, 0⟩`, left positions `-2, -1` reach time `2` with the
left test particle advancing to `⟨2, -1⟩`, while right positions `1, 2` reach only time `1` with
the right test particle at `⟨1, 2⟩`. -/
theorem tdSpaceTimeDiagram_two_to_one :
    let H' := actSeq tdLocalRule tdSpaceTimeSchedule tdSpaceTimeInit
    H' ∈ spaceTimeDiagram tdNbhdScheme tdLocalRule tdSpaceTimeInit ∧
      ⟨2, -2⟩ ∈ H'.internal ∧ ⟨2, -1⟩ ∈ H'.internal ∧
      ⟨2, 0⟩ ∈ H'.internal ∧ H'.state ⟨2, 0⟩ = some .red ∧
      ⟨1, 1⟩ ∈ H'.internal ∧ ⟨1, 2⟩ ∈ H'.internal ∧
      H'.state ⟨2, -1⟩ = some (.normal (false, true)) ∧
      H'.state ⟨1, 2⟩ = some (.normal (false, true)) := by
  have hv : tdVerifyFinal = true := by decide
  rcases hc : tdCheckTrace tdSpaceTimeSchedule tdInitSpec with _ | sp
  · simp [tdVerifyFinal, hc] at hv
  · simp only [tdVerifyFinal, hc, Bool.and_eq_true] at hv
    obtain ⟨hval, hm⟩ := validSeq_of_tdCheckTrace matchesSpec_tdSpaceTimeInit hc
    rcases hv with ⟨⟨⟨⟨⟨⟨h2m2, h2m1⟩, h20⟩, h11⟩, h12⟩, h2m1s⟩, h12s⟩
    have s20 := spec_state hm h20
    have s2m1 := spec_state hm h2m1s
    have s12 := spec_state hm h12s
    exact ⟨actSeq_mem_spaceTimeDiagram hval, spec_name hm h2m2, spec_name hm h2m1,
      s20.1, s20.2, spec_name hm h11, spec_name hm h12, s2m1.2, s12.2⟩

end Papers.arxiv_2609_25188
