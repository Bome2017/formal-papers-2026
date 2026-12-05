module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.WitnessLrcDefs

import Mathlib.Tactic.FinCases

/-!
# Proposition 1: `L_rc ∈ ℒ(DCPCFA(k))` for `k ≥ 3`

Formalization of Proposition 1 (`main.tex:536-542`) of Jana Schulz,
*"Parallel Communicating Finite Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`).

## Main results

* `dcpcfaLrc_language`: `dcpcfaLrc.language false = langLrc`.
* `lrc_mem_dcpcfa`, `lrc_mem_nfDCPCFA` (Proposition 1): for all `k ≥ 3`,
  `L_rc ∈ ℒ(DCPCFA(k))` and `L_rc ∈ ℒ(nfDCPCFA(k))`.
-/

public section

namespace Papers.arxiv_2606_26684

section Prop1DCPCFA

private abbrev lrcIdx0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private abbrev lrcIdx2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩

/-- Helper: while `A_1` waits querying `A_3` for `k` macro-steps (with `A_3` in `.a3Scan _ _ _`
before the last step and `A_2` defined), `A_1`'s tape stays fixed and ends in `A_3`'s state. -/
private theorem dcpcfaLrc_wait_a3 {w t0 : List Sym5} (nstart : ℕ) :
    ∀ k s0 s2 s3 t2 t3,
      (∃ ph v0 tick, s0 = .a3Scan ph v0 tick) →
      a2Run w nstart = some (s2, t2) →
      a3Run w nstart = some (s3, t3) →
      (∀ j, j < k →
        ∃ s2' t2' s3' t3',
          a2Run w (nstart + j + 1) = some (s2', t2') ∧
          a3Run w (nstart + j + 1) = some (s3', t3') ∧
          (j + 1 < k → ∃ ph v0 tick, s3' = .a3Scan ph v0 tick)) →
      ∃ s0' s2' s3' t2' t3',
        a2Run w (nstart + k) = some (s2', t2') ∧
        a3Run w (nstart + k) = some (s3', t3') ∧
        (k = 0 → s0' = s0) ∧
        (k > 0 → s0' = s3') ∧
        Relation.ReflTransGen (dcpcfaLrc.Step false)
          (mkLrcCfg s0 s2 s3 t0 t2 t3) (mkLrcCfg s0' s2' s3' t0 t2' t3') := by
  intro k
  induction k with
  | zero =>
    intro s0 s2 s3 t2 t3 _ h2 h3 _
    exact ⟨s0, s2, s3, t2, t3, h2, h3, fun _ => rfl, fun h => by omega, .refl⟩
  | succ k ih =>
    intro s0 s2 s3 t2 t3 hs0 h2 h3 hsteps
    rcases ih s0 s2 s3 t2 t3 hs0 h2 h3 (fun j hj => by
      rcases hsteps j (by omega) with ⟨a, b, c, d, ha, hc, hmid⟩
      exact ⟨a, b, c, d, ha, hc, fun hlt => hmid (by omega)⟩) with
      ⟨s0m, s2m, s3m, t2m, t3m, h2m, h3m, hm0, hmp, hrm⟩
    rcases hsteps k (by omega) with ⟨s2f, t2f, s3f, t3f, h2f, h3f, _⟩
    have hs0m_ok : ∃ ph v0 tick, s0m = .a3Scan ph v0 tick := by
      cases k with
      | zero => rw [hm0 rfl]; exact hs0
      | succ k' =>
        rcases hsteps k' (by omega) with ⟨_, _, s3p, _, _, h3p, hok⟩
        have heq1 : s3m = s3p := by
          rw [show nstart + (k' + 1) = nstart + k' + 1 by omega] at h3m
          rw [h3m] at h3p; exact (Prod.mk.inj (Option.some.inj h3p)).1
        rw [hmp (Nat.succ_pos _), heq1]
        exact hok (by omega)
    have hstep2 : a2Step s2m t2m = some (s2f, t2f) := by
      rw [show nstart + k + 1 = (nstart + k) + 1 by omega, a2Run_succ, h2m, Option.bind_some] at h2f
      exact h2f
    have hstep3 : a3Step s3m t3m = some (s3f, t3f) := by
      rw [show nstart + k + 1 = (nstart + k) + 1 by omega, a3Run_succ, h3m, Option.bind_some] at h3f
      exact h3f
    have h0q : qA3 ∈ dcpcfaLrc.δ lrcIdx0 s0m .eps := by
      rcases hs0m_ok with ⟨ph, v0, tick, rfl⟩; rfl
    exact ⟨s3f, s2f, s3f, t2f, t3f, h2f, h3f, fun h => by omega, fun _ => rfl,
      hrm.trans (dcpcfaLrc_macro_query3 (Or.inl ⟨h0q, rfl⟩) hstep2 hstep3)⟩

private def a2SymState : List Sym5 → LrcState
  | [] => .a2Hash2
  | .a :: _ => .a2U2a
  | .b :: _ => .a2U2b
  | _ => .a2Hash2

private def a3SymState : List Sym5 → LrcState
  | [] => .a3Veoi
  | .a :: _ => .a3Va
  | .b :: _ => .a3Vb
  | _ => .a3Veoi

private theorem dcpcfaLrc_halt_a1 {s0 s2 s3 : LrcState} {t0 t2 t3 : List Sym5}
    (hne : s0 ≠ .a1Accept)
    (he : dcpcfaLrc.δ lrcIdx0 s0 .eps = ∅)
    (hs : dcpcfaLrc.δ lrcIdx0 s0 (.sym (headSym t0)) = ∅) :
    (∀ c', ¬ dcpcfaLrc.Step false (mkLrcCfg s0 s2 s3 t0 t2 t3) c') ∧
    ¬ dcpcfaLrc.IsAcceptingConfig (mkLrcCfg s0 s2 s3 t0 t2 t3) := by
  constructor
  · intro c' hstep
    cases hstep with
    | comm hres _ _ =>
      rcases hres with ⟨_, hj⟩
      rw [PCFAConfig.isAnsweredTarget_iff] at hj
      rcases hj with ⟨_, m, _, hqm⟩
      fin_cases m <;> cases hqm
    | ordinary _ hord =>
      rcases hord lrcIdx0 with ⟨s', hs', h1 | h2⟩
      · cases PCFAState.state.inj hs'; rw [he] at h1; exact h1.1
      · cases PCFAState.state.inj hs'
        have h2' : c'.state lrcIdx0 ∈ dcpcfaLrc.δ lrcIdx0 s0 (.sym (headSym t0)) := h2.1
        rw [hs] at h2'; exact h2'
  · intro hacc'
    rw [PCFA.isAcceptingConfig_iff] at hacc'
    rcases hacc'.2 with ⟨i, s, hsi, hsacc, _, _⟩
    fin_cases i
    · cases PCFAState.state.inj hsi; exact hne hsacc
    · exact hsacc
    · exact hsacc

private theorem dcpcfaLrc_halt_a3 {s0 s2 s3 : LrcState} {t0 t2 t3 : List Sym5}
    (hne : s0 ≠ .a1Accept)
    (he : dcpcfaLrc.δ lrcIdx2 s3 .eps = ∅)
    (hs : dcpcfaLrc.δ lrcIdx2 s3 (.sym (headSym t3)) = ∅) :
    (∀ c', ¬ dcpcfaLrc.Step false (mkLrcCfg s0 s2 s3 t0 t2 t3) c') ∧
    ¬ dcpcfaLrc.IsAcceptingConfig (mkLrcCfg s0 s2 s3 t0 t2 t3) := by
  constructor
  · intro c' hstep
    cases hstep with
    | comm hres _ _ =>
      rcases hres with ⟨_, hj⟩
      rw [PCFAConfig.isAnsweredTarget_iff] at hj
      rcases hj with ⟨_, m, _, hqm⟩
      fin_cases m <;> cases hqm
    | ordinary _ hord =>
      rcases hord lrcIdx2 with ⟨s', hs', h1 | h2⟩
      · cases PCFAState.state.inj hs'; rw [he] at h1; exact h1.1
      · cases PCFAState.state.inj hs'
        have h2' : c'.state lrcIdx2 ∈ dcpcfaLrc.δ lrcIdx2 s3 (.sym (headSym t3)) := h2.1
        rw [hs] at h2'; exact h2'
  · intro hacc'
    rw [PCFA.isAcceptingConfig_iff] at hacc'
    rcases hacc'.2 with ⟨i, s, hsi, hsacc, _, _⟩
    fin_cases i
    · cases PCFAState.state.inj hsi; exact hne hsacc
    · exact hsacc
    · exact hsacc

private theorem dcpcfaLrc_accepts_of_reach_acc {w : List Sym5} {s2 s3 : LrcState}
    {t0 t2 t3 : List Sym5}
    (hreach : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
      (mkLrcCfg .a1Accept s2 s3 t0 t2 t3)) :
    dcpcfaLrc.Accepts false w := by
  refine (PCFA.accepts_iff _ _ _).2 ⟨mkLrcCfg .a1Accept s2 s3 t0 t2 t3, hreach,
    (PCFA.isAcceptingConfig_iff _ _).2 ⟨fun j => by fin_cases j <;> exact ⟨_, rfl⟩,
      lrcIdx0, .a1Accept, rfl, rfl, rfl, ?_⟩⟩
  cases headSym t0 with | eoi => rfl | sym s => cases s <;> rfl

/-- Phase 1: `A_1` waits querying `A_2` until `tdol`, when `A_2` reaches `.a2Dollar` at
`u' # v'`. -/
private theorem dcpcfaLrc_phase1_reach_dol {u v u' v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hu' : IsABWord u') (hv' : IsABWord v') :
    let w := wordLrcGen u v x u' v'
    let tdol := u.length + 1 + x + v.length + 1
    let remU := [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ u' ++ [.hash] ++ v'
    ∃ s3d t3d,
      a3Run w tdol = some (s3d, t3d) ∧
      Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
        (mkLrcCfg .a2Dollar .a2Dollar s3d (u ++ remU) (u' ++ [.hash] ++ v') t3d) := by
  intro w tdol remU
  let t3 := 3 * (u.length + 1 + x + v.length + 1 + u'.length + 1)
  rcases a2Run_wordLrcGen (x := x) hu hv hu' hv' with ⟨ha2_def, ha2_pre, ha2_dol⟩
  rcases a3Run_wordLrcGen (x := x) (v' := v') hu hv hu' with ⟨_, ha3_pre⟩
  have hinit : dcpcfaLrc.initConfig w =
      mkLrcCfg .a1Init .a2U (.a3Scan .scanU none ⟨0, Nat.zero_lt_succ 2⟩) w w w := by
    apply PCFAConfig.ext <;> funext i <;> fin_cases i <;> rfl
  have hstep : ∀ k, k ≤ tdol →
      ∃ s0 s2 s3 t2 t3',
        a2Run w k = some (s2, t2) ∧
        a3Run w k = some (s3, t3') ∧
        (k = 0 → s0 = .a1Init) ∧
        (k > 0 → s0 = s2) ∧
        Relation.ReflTransGen (dcpcfaLrc.Step false)
          (mkLrcCfg .a1Init .a2U (.a3Scan .scanU none ⟨0, Nat.zero_lt_succ 2⟩) w w w)
          (mkLrcCfg s0 s2 s3 w t2 t3') := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨.a1Init, .a2U, .a3Scan .scanU none ⟨0, Nat.zero_lt_succ 2⟩, w, w, rfl, rfl,
        fun _ => rfl, fun h => by omega, .refl⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨s0m, s2m, s3m, t2m, t3m, h2m, h3m, hm0, hmp, hrm⟩
      have hs0m : s0m = .a1Init ∨ s0m = .a2U ∨ s0m = .a2C ∨ s0m = .a2V := by
        cases k with
        | zero => exact Or.inl (hm0 rfl)
        | succ k' =>
          rcases ha2_pre (k' + 1) (by dsimp only [tdol] at hk; omega) with ⟨s2p, _, h2p, hok⟩
          rw [h2m] at h2p
          have hst := (Prod.mk.inj (Option.some.inj h2p)).1
          rw [hmp (Nat.succ_pos _), hst]
          exact Or.inr hok
      rcases Option.isSome_iff_exists.1 (ha2_def (k + 1)) with ⟨⟨s2f, t2f⟩, h2f⟩
      rcases ha3_pre (k + 1) (by dsimp only [tdol, t3] at hk ⊢; omega) with
        ⟨ph, v0, tick, t3f, h3f⟩
      have hs2 : a2Step s2m t2m = some (s2f, t2f) := by
        rw [a2Run_succ, h2m, Option.bind_some] at h2f; exact h2f
      have hs3 : a3Step s3m t3m = some (.a3Scan ph v0 tick, t3f) := by
        rw [a3Run_succ, h3m, Option.bind_some] at h3f; exact h3f
      have h0q : qA2 ∈ dcpcfaLrc.δ lrcIdx0 s0m .eps := by
        rcases hs0m with rfl | rfl | rfl | rfl <;> rfl
      exact ⟨s2f, s2f, .a3Scan ph v0 tick, t2f, t3f, h2f, h3f, fun h => by omega, fun _ => rfl,
        hrm.trans (dcpcfaLrc_macro_query2 (Or.inl ⟨h0q, rfl⟩) hs2 hs3)⟩
  rcases hstep tdol (le_refl _) with ⟨s0, s2, s3, t2, t3', h2, h3, _, hpos, hr⟩
  rw [ha2_dol] at h2
  rcases Prod.mk.inj (Option.some.inj h2) with ⟨rfl, rfl⟩
  rw [hpos (by dsimp only [tdol]; omega)] at hr
  have hw_eq : w = u ++ remU := by simp [w, wordLrcGen_eq_append_u, remU, List.append_assoc]
  exact ⟨s3, t3', h3, by rw [hinit, ← hw_eq]; exact hr⟩

/-- Phase 2: compare `u` against `u'`, halting non-accepting on mismatch and advancing `A_1` to
`.a1SkipC` on `c^x v $ u' # v'` on match. -/
private theorem dcpcfaLrc_phase2_cmpU {u v u' v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hu' : IsABWord u') (hv' : IsABWord v') :
    let w := wordLrcGen u v x u' v'
    let tdol := u.length + 1 + x + v.length + 1
    let remV := [.dollar] ++ u' ++ [.hash] ++ v'
    (u ≠ u' → ¬ dcpcfaLrc.Accepts false w) ∧
    (u = u' → ∃ s2c0 s3c0 t2c0 t3c0,
      a2Run w (tdol + 1 + u.length + 1) = some (s2c0, t2c0) ∧
      a3Run w (tdol + 1 + u.length + 1) = some (s3c0, t3c0) ∧
      Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
        (mkLrcCfg .a1SkipC s2c0 s3c0 (List.replicate x .c ++ v ++ remV) t2c0 t3c0)) := by
  intro w tdol remV
  let t3 := 3 * (u.length + 1 + x + v.length + 1 + u'.length + 1)
  let remU := [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ u' ++ [.hash] ++ v'
  rcases a2Run_wordLrcGen (x := x) hu hv hu' hv' with ⟨ha2_def, _, ha2_dol⟩
  rcases a3Run_wordLrcGen (x := x) (v' := v') hu hv hu' with ⟨_, ha3_pre⟩
  rcases dcpcfaLrc_phase1_reach_dol (x := x) hu hv hu' hv' with ⟨s3d, t3d, h3d, hr1⟩
  have ha2_readU : ∀ (st : LrcState) (u2 : List Sym5),
      (st = .a2Dollar ∨ st = .a2U2a ∨ st = .a2U2b) → IsABWord u2 →
      a2Step st (u2 ++ [.hash] ++ v') =
        some (a2SymState u2, advanceTape (u2 ++ [.hash] ++ v') .right) := by
    intro st u2 hst hu2
    cases u2 with
    | nil => rcases hst with rfl | rfl | rfl <;> rfl
    | cons s t =>
      rcases isABWord_cons.1 hu2 with ⟨rfl | rfl, _⟩ <;>
        (rcases hst with rfl | rfl | rfl <;> rfl)
  rcases ha3_pre (tdol + 1) (by dsimp only [tdol, t3]; omega) with ⟨ph1, v01, tk1, t3p, h3p⟩
  have hs3p : a3Step s3d t3d = some (.a3Scan ph1 v01 tk1, t3p) := by
    rw [a3Run_succ, h3d, Option.bind_some] at h3p; exact h3p
  have hs2p := ha2_readU .a2Dollar u' (Or.inl rfl) hu'
  have hr2 : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
      (mkLrcCfg (a2SymState u') (a2SymState u') (.a3Scan ph1 v01 tk1)
        (u ++ remU) (advanceTape (u' ++ [.hash] ++ v') .right) t3p) :=
    hr1.trans (dcpcfaLrc_macro_query2 (Or.inl ⟨rfl, rfl⟩) hs2p hs3p)
  have h2p : a2Run w (tdol + 1) =
      some (a2SymState u', advanceTape (u' ++ [.hash] ++ v') .right) := by
    rw [a2Run_succ, ha2_dol, Option.bind_some, hs2p]
  have hcmpU : ∀ (u1 u2 : List Sym5) (n : ℕ) (s3 : LrcState) (t3' : List Sym5),
      IsABWord u1 → IsABWord u2 →
      n + u1.length + 1 < t3 →
      a2Run w n = some (a2SymState u2, advanceTape (u2 ++ [.hash] ++ v') .right) →
      a3Run w n = some (s3, t3') →
      Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
        (mkLrcCfg (a2SymState u2) (a2SymState u2) s3
          (u1 ++ remU) (advanceTape (u2 ++ [.hash] ++ v') .right) t3') →
      (u1 ≠ u2 → ¬ dcpcfaLrc.Accepts false w) ∧
      (u1 = u2 → ∃ s2f s3f t2f t3f,
        a2Run w (n + u1.length + 1) = some (s2f, t2f) ∧
        a3Run w (n + u1.length + 1) = some (s3f, t3f) ∧
        Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
          (mkLrcCfg .a1SkipC s2f s3f (List.replicate x .c ++ v ++ remV) t2f t3f)) := by
    intro u1
    induction u1 with
    | nil =>
      intro u2 n s3 t3' _ hu2 hlt h2n h3n hrn
      cases u2 with
      | nil =>
        refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
        rcases Option.isSome_iff_exists.1 (ha2_def (n + 1)) with ⟨⟨s2f, t2f⟩, h2f⟩
        rcases ha3_pre (n + 1) (by omega) with ⟨phf, v0f, tkf, t3f, h3f⟩
        have hs2 : a2Step .a2Hash2 (advanceTape ([.hash] ++ v') .right) = some (s2f, t2f) := by
          rw [a2Run_succ, h2n, Option.bind_some] at h2f; exact h2f
        have hs3 : a3Step s3 t3' = some (.a3Scan phf v0f tkf, t3f) := by
          rw [a3Run_succ, h3n, Option.bind_some] at h3f; exact h3f
        have hstep : dcpcfaLrc.Step false
            (mkLrcCfg .a2Hash2 .a2Hash2 s3 remU (advanceTape ([.hash] ++ v') .right) t3')
            (mkLrcCfg .a1SkipC s2f (.a3Scan phf v0f tkf)
              (List.replicate x .c ++ v ++ remV) t2f t3f) := by
          refine dcpcfaLrc_macro_innate (Or.inr ⟨rfl, ?_⟩) hs2 hs3
          simp [remU, remV, List.append_assoc]
        exact ⟨s2f, .a3Scan phf v0f tkf, t2f, t3f, by simpa using h2f, by simpa using h3f,
          hrn.tail hstep⟩
      | cons s2 t2 =>
        refine ⟨fun _ => ?_, fun h => by cases h⟩
        rcases isABWord_cons.1 hu2 with ⟨rfl | rfl, _⟩
        · have hh := dcpcfaLrc_halt_a1 (s0 := .a2U2a) (s2 := .a2U2a) (s3 := s3)
            (t0 := remU) (t2 := advanceTape ((.a :: t2) ++ [.hash] ++ v') .right) (t3 := t3')
            (fun h => by cases h) rfl rfl
          rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
          exact hh.2
        · have hh := dcpcfaLrc_halt_a1 (s0 := .a2U2b) (s2 := .a2U2b) (s3 := s3)
            (t0 := remU) (t2 := advanceTape ((.b :: t2) ++ [.hash] ++ v') .right) (t3 := t3')
            (fun h => by cases h) rfl rfl
          rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
          exact hh.2
    | cons s1 t1 ih =>
      intro u2 n s3 t3' hu1 hu2 hlt h2n h3n hrn
      rcases isABWord_cons.1 hu1 with ⟨hs1, ht1⟩
      cases u2 with
      | nil =>
        refine ⟨fun _ => ?_, fun h => by cases h⟩
        rcases hs1 with rfl | rfl
        · have hh := dcpcfaLrc_halt_a1 (s0 := .a2Hash2) (s2 := .a2Hash2) (s3 := s3)
            (t0 := (.a :: t1) ++ remU) (t2 := advanceTape ([.hash] ++ v') .right) (t3 := t3')
            (fun h => by cases h) rfl rfl
          rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
          exact hh.2
        · have hh := dcpcfaLrc_halt_a1 (s0 := .a2Hash2) (s2 := .a2Hash2) (s3 := s3)
            (t0 := (.b :: t1) ++ remU) (t2 := advanceTape ([.hash] ++ v') .right) (t3 := t3')
            (fun h => by cases h) rfl rfl
          rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
          exact hh.2
      | cons s2 t2 =>
        rcases isABWord_cons.1 hu2 with ⟨hs2, ht2⟩
        by_cases heq : s1 = s2
        · subst heq
          rcases ha3_pre (n + 1) (by simp at hlt; omega) with ⟨ph', v0', tk', t3n, h3n'⟩
          have hs3' : a3Step s3 t3' = some (.a3Scan ph' v0' tk', t3n) := by
            rw [a3Run_succ, h3n, Option.bind_some] at h3n'; exact h3n'
          have ha2_st : a2SymState (s1 :: t2) = .a2U2a ∨ a2SymState (s1 :: t2) = .a2U2b := by
            rcases hs1 with rfl | rfl <;> simp [a2SymState]
          have htp_eq : advanceTape ((s1 :: t2) ++ [.hash] ++ v') .right = t2 ++ [.hash] ++ v' :=
            rfl
          have hs2' : a2Step (a2SymState (s1 :: t2)) (t2 ++ [.hash] ++ v') =
              some (a2SymState t2, advanceTape (t2 ++ [.hash] ++ v') .right) :=
            ha2_readU _ t2 (Or.inr ha2_st) ht2
          have h0q : qA2 ∈ dcpcfaLrc.δ lrcIdx0 (a2SymState (s1 :: t2))
              (.sym (headSym ((s1 :: t1) ++ remU))) := by
            rcases hs1 with rfl | rfl <;> rfl
          have hrn' : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
              (mkLrcCfg (a2SymState t2) (a2SymState t2) (.a3Scan ph' v0' tk')
                (t1 ++ remU) (advanceTape (t2 ++ [.hash] ++ v') .right) t3n) :=
            hrn.trans (dcpcfaLrc_macro_query2 (Or.inr ⟨h0q, rfl⟩) (htp_eq ▸ hs2') hs3')
          have h2n' : a2Run w (n + 1) =
              some (a2SymState t2, advanceTape (t2 ++ [.hash] ++ v') .right) := by
            rw [a2Run_succ, h2n, Option.bind_some, htp_eq, hs2']
          rcases ih t2 (n + 1) (.a3Scan ph' v0' tk') t3n ht1 ht2
              (by simp at hlt ⊢; omega) h2n' h3n' hrn' with ⟨hne_ih, heq_ih⟩
          refine ⟨fun hne => hne_ih (fun ht => hne (congrArg _ ht)), fun heq' => ?_⟩
          have ht : t1 = t2 := (List.cons.inj heq').2
          rcases heq_ih ht with ⟨a, b, c, d, ha, hb, hc⟩
          exact ⟨a, b, c, d, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha,
            by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb, hc⟩
        · refine ⟨fun _ => ?_, fun h => False.elim (heq (List.cons.inj h).1)⟩
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact False.elim (heq rfl)
          · have hh := dcpcfaLrc_halt_a1 (s0 := .a2U2b) (s2 := .a2U2b) (s3 := s3)
              (t0 := (.a :: t1) ++ remU) (t2 := advanceTape ((.b :: t2) ++ [.hash] ++ v') .right)
              (t3 := t3') (fun h => by cases h) rfl rfl
            rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
            exact hh.2
          · have hh := dcpcfaLrc_halt_a1 (s0 := .a2U2a) (s2 := .a2U2a) (s3 := s3)
              (t0 := (.b :: t1) ++ remU) (t2 := advanceTape ((.a :: t2) ++ [.hash] ++ v') .right)
              (t3 := t3') (fun h => by cases h) rfl rfl
            rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
            exact hh.2
          · exact False.elim (heq rfl)
  exact hcmpU u u' (tdol + 1) (.a3Scan ph1 v01 tk1) t3p hu hu'
    (by dsimp only [tdol, t3]; omega) h2p h3p hr2

/-- Phases 3–4 (when `u = u'`): skip `c^x`, consume `v[0]` or `$`, and wait querying `A_3` until
`t3`, reaching `.a3CheckV0 (firstAB v)` with `A_3` positioned at `v'`. -/
private theorem dcpcfaLrc_phase34_waitA3 {u v v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hv' : IsABWord v')
    {s2c0 s3c0 : LrcState} {t2c0 t3c0 : List Sym5}
    (h2c0 : a2Run (wordLrcGen u v x u v') ((u.length + 1 + x + v.length + 1) + 1 + u.length + 1) =
      some (s2c0, t2c0))
    (h3c0 : a3Run (wordLrcGen u v x u v') ((u.length + 1 + x + v.length + 1) + 1 + u.length + 1) =
      some (s3c0, t3c0))
    (hrc0 : Relation.ReflTransGen (dcpcfaLrc.Step false)
      (dcpcfaLrc.initConfig (wordLrcGen u v x u v'))
      (mkLrcCfg .a1SkipC s2c0 s3c0
        (List.replicate x .c ++ v ++ [.dollar] ++ u ++ [.hash] ++ v') t2c0 t3c0)) :
    let w := wordLrcGen u v x u v'
    let t3 := 3 * (u.length + 1 + x + v.length + 1 + u.length + 1)
    let remV := [.dollar] ++ u ++ [.hash] ++ v'
    ∃ s2w t2w,
      a2Run w t3 = some (s2w, t2w) ∧
      Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
        (mkLrcCfg (.a3CheckV0 (firstAB v)) s2w (.a3CheckV0 (firstAB v))
          (advanceTape (v ++ remV) .right) t2w v') := by
  intro w t3 remV
  let tdol := u.length + 1 + x + v.length + 1
  rcases a2Run_wordLrcGen (x := x) hu hv hu hv' with ⟨ha2_def, _, _⟩
  rcases a3Run_wordLrcGen (x := x) (v' := v') hu hv hu with ⟨ha3_t3, ha3_pre⟩
  have hrc0' : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
      (mkLrcCfg .a1SkipC s2c0 s3c0 (List.replicate x .c ++ v ++ remV) t2c0 t3c0) := by
    simpa [remV, List.append_assoc] using hrc0
  have hskipC : ∀ (k : ℕ) (n : ℕ) (s2 s3 : LrcState) (t2 t3' : List Sym5),
      n + k < t3 →
      a2Run w n = some (s2, t2) →
      a3Run w n = some (s3, t3') →
      Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
        (mkLrcCfg .a1SkipC s2 s3 (List.replicate k .c ++ v ++ remV) t2 t3') →
      ∃ s2f s3f t2f t3f,
        a2Run w (n + k) = some (s2f, t2f) ∧
        a3Run w (n + k) = some (s3f, t3f) ∧
        Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
          (mkLrcCfg .a1SkipC s2f s3f (v ++ remV) t2f t3f) := by
    intro k
    induction k with
    | zero =>
      intro n s2 s3 t2 t3' _ h2 h3 hr
      exact ⟨s2, s3, t2, t3', h2, h3, by simpa using hr⟩
    | succ k ih =>
      intro n s2 s3 t2 t3' hlt h2 h3 hr
      rcases Option.isSome_iff_exists.1 (ha2_def (n + 1)) with ⟨⟨s2', t2'⟩, h2'⟩
      rcases ha3_pre (n + 1) (by omega) with ⟨ph', v0', tk', t3n, h3'⟩
      have hs2 : a2Step s2 t2 = some (s2', t2') := by
        rw [a2Run_succ, h2, Option.bind_some] at h2'; exact h2'
      have hs3 : a3Step s3 t3' = some (.a3Scan ph' v0' tk', t3n) := by
        rw [a3Run_succ, h3, Option.bind_some] at h3'; exact h3'
      have hstep : dcpcfaLrc.Step false
          (mkLrcCfg .a1SkipC s2 s3 (List.replicate (k + 1) .c ++ v ++ remV) t2 t3')
          (mkLrcCfg .a1SkipC s2' (.a3Scan ph' v0' tk') (List.replicate k .c ++ v ++ remV) t2' t3n)
            :=
        dcpcfaLrc_macro_innate
          (Or.inr ⟨by simp only [List.replicate_succ, List.cons_append]; rfl,
            by simp [List.replicate_succ]⟩) hs2 hs3
      rcases ih (n + 1) s2' (.a3Scan ph' v0' tk') t2' t3n (by omega) h2' h3' (hr.tail hstep) with
        ⟨a, b, c, d, ha, hb, hc⟩
      exact ⟨a, b, c, d, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha,
        by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb, hc⟩
  let nSkip := tdol + 1 + u.length + 1 + x
  rcases hskipC x (tdol + 1 + u.length + 1) s2c0 s3c0 t2c0 t3c0
      (by dsimp only [tdol, t3]; omega) h2c0 h3c0 hrc0' with ⟨s2s, s3s, t2s, t3s, h2s, h3s, hrs⟩
  rcases Option.isSome_iff_exists.1 (ha2_def (nSkip + 1)) with ⟨⟨s2q, t2q⟩, h2q⟩
  rcases ha3_pre (nSkip + 1) (by dsimp only [nSkip, tdol, t3]; omega) with
    ⟨phq, v0q, tkq, t3q, h3q⟩
  have hs2q : a2Step s2s t2s = some (s2q, t2q) := by
    rw [a2Run_succ, h2s, Option.bind_some] at h2q; exact h2q
  have hs3q : a3Step s3s t3s = some (.a3Scan phq v0q tkq, t3q) := by
    rw [a3Run_succ, h3s, Option.bind_some] at h3q; exact h3q
  have h0q3 : qA3 ∈ dcpcfaLrc.δ lrcIdx0 .a1SkipC (.sym (headSym (v ++ remV))) := by
    cases hvc : v with
    | nil => rfl
    | cons sv tv =>
      rcases (isABWord_cons.1 (hvc ▸ hv)).1 with rfl | rfl <;> rfl
  have hrq : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
      (mkLrcCfg (.a3Scan phq v0q tkq) s2q (.a3Scan phq v0q tkq)
        (advanceTape (v ++ remV) .right) t2q t3q) :=
    hrs.trans (dcpcfaLrc_macro_query3 (Or.inr ⟨h0q3, rfl⟩) hs2q hs3q)
  have hlt_t3 : nSkip + 1 < t3 := by dsimp only [nSkip, tdol, t3]; omega
  rcases dcpcfaLrc_wait_a3 (w := w) (t0 := advanceTape (v ++ remV) .right) (nSkip + 1)
      (t3 - (nSkip + 1)) (.a3Scan phq v0q tkq) s2q (.a3Scan phq v0q tkq) t2q t3q
      ⟨phq, v0q, tkq, rfl⟩ h2q h3q (fun j hj => by
        rcases Option.isSome_iff_exists.1 (ha2_def (nSkip + 1 + j + 1)) with ⟨⟨a2', b2'⟩, ha2'⟩
        by_cases hlast : j + 1 < t3 - (nSkip + 1)
        · rcases ha3_pre (nSkip + 1 + j + 1) (by omega) with ⟨p, q, r, t3', h3'⟩
          exact ⟨a2', b2', .a3Scan p q r, t3', ha2', h3', fun _ => ⟨p, q, r, rfl⟩⟩
        · have heq_t3 : nSkip + 1 + j + 1 = t3 := by omega
          exact ⟨a2', b2', .a3CheckV0 (firstAB v), v', ha2', heq_t3 ▸ ha3_t3,
            fun hlt => False.elim (hlast hlt)⟩) with
    ⟨s0w, s2w, s3w, t2w, t3w, h2w, h3w, _, hposw, hrw⟩
  have hsum_t3 : nSkip + 1 + (t3 - (nSkip + 1)) = t3 := by omega
  rw [hsum_t3] at h2w h3w
  rw [ha3_t3] at h3w
  rcases Prod.mk.inj (Option.some.inj h3w) with ⟨rfl, rfl⟩
  rw [hposw (by omega)] at hrw
  exact ⟨s2w, t2w, h2w, hrq.trans hrw⟩

/-- Phase 5: from `.a3CheckV0 (firstAB v)` with `A_3` at `v'`, `dcpcfaLrc` accepts iff `v = v'`. -/
private theorem dcpcfaLrc_phase5_cmpV {u v v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hv' : IsABWord v')
    {s2w : LrcState} {t2w : List Sym5}
    (h2w : a2Run (wordLrcGen u v x u v') (3 * (u.length + 1 + x + v.length + 1 + u.length + 1)) =
      some (s2w, t2w))
    (hrt3 : Relation.ReflTransGen (dcpcfaLrc.Step false)
      (dcpcfaLrc.initConfig (wordLrcGen u v x u v'))
      (mkLrcCfg (.a3CheckV0 (firstAB v)) s2w (.a3CheckV0 (firstAB v))
        (advanceTape (v ++ [.dollar] ++ u ++ [.hash] ++ v') .right) t2w v')) :
    dcpcfaLrc.Accepts false (wordLrcGen u v x u v') ↔ v = v' := by
  let w := wordLrcGen u v x u v'
  let t3 := 3 * (u.length + 1 + x + v.length + 1 + u.length + 1)
  let remV := [.dollar] ++ u ++ [.hash] ++ v'
  rcases a2Run_wordLrcGen (x := x) hu hv hu hv' with ⟨ha2_def, _, _⟩
  have hrt3' : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
      (mkLrcCfg (.a3CheckV0 (firstAB v)) s2w (.a3CheckV0 (firstAB v))
        (advanceTape (v ++ remV) .right) t2w v') := by
    simpa [remV, List.append_assoc] using hrt3
  change dcpcfaLrc.Accepts false w ↔ v = v'
  cases hvc : v with
  | nil =>
    simp only [hvc, firstAB_nil] at hrt3'
    cases hv'c : v' with
    | nil =>
      simp only [hv'c, iff_true] at hrt3' ⊢
      rcases Option.isSome_iff_exists.1 (ha2_def (t3 + 1)) with ⟨⟨s2e1, t2e1⟩, h2e1⟩
      have hs2e1 : a2Step s2w t2w = some (s2e1, t2e1) := by
        rw [a2Run_succ, h2w, Option.bind_some] at h2e1; exact h2e1
      rcases Option.isSome_iff_exists.1 (ha2_def (t3 + 2)) with ⟨⟨s2e2, t2e2⟩, h2e2⟩
      have hs2e2 : a2Step s2e1 t2e1 = some (s2e2, t2e2) := by
        rw [a2Run_succ, h2e1, Option.bind_some] at h2e2; exact h2e2
      have hstep1 := dcpcfaLrc_macro_query3 (s0 := .a3CheckV0 none) (s1 := s2w)
        (s2 := .a3CheckV0 none) (s2' := .a3EmptyOk) (t0 := advanceTape ([] ++ remV) .right)
        (t1 := t2w) (t2 := []) (t2' := []) (Or.inl ⟨rfl, rfl⟩) hs2e1 rfl
      have hstep2 := dcpcfaLrc_macro_innate (s0 := .a3EmptyOk) (s0' := .a1Accept)
        (s1 := s2e1) (s2 := .a3EmptyOk) (s2' := .a3EmptyOk) (t0 := advanceTape ([] ++ remV) .right)
        (t1 := t2e1) (t2 := []) (t2' := []) (Or.inl ⟨rfl, rfl⟩) hs2e2 rfl
      exact dcpcfaLrc_accepts_of_reach_acc ((hrt3'.trans hstep1).tail hstep2)
    | cons sv' tv' =>
      simp only [hv'c, reduceCtorEq, iff_false] at hrt3' ⊢
      have hh := dcpcfaLrc_halt_a3 (s0 := .a3CheckV0 none) (s2 := s2w) (s3 := .a3CheckV0 none)
        (t0 := advanceTape ([] ++ remV) .right) (t2 := t2w) (t3 := sv' :: tv')
        (fun h => by cases h) rfl (by cases sv' <;> rfl)
      rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrt3' hh.1]
      exact hh.2
  | cons sv tv =>
    rcases isABWord_cons.1 (hvc ▸ hv) with ⟨hsv, htv⟩
    have htp_v : advanceTape ((sv :: tv) ++ remV) .right = tv ++ remV := rfl
    rw [hvc, htp_v] at hrt3'
    cases hv'c : v' with
    | nil =>
      simp only [hv'c, reduceCtorEq, iff_false] at hrt3' ⊢
      rcases hsv with rfl | rfl
      · have hh := dcpcfaLrc_halt_a3 (s0 := .a3CheckV0 (some false)) (s2 := s2w)
          (s3 := .a3CheckV0 (some false)) (t0 := tv ++ remV) (t2 := t2w) (t3 := [])
          (fun h => by cases h) rfl rfl
        rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrt3' hh.1]
        exact hh.2
      · have hh := dcpcfaLrc_halt_a3 (s0 := .a3CheckV0 (some true)) (s2 := s2w)
          (s3 := .a3CheckV0 (some true)) (t0 := tv ++ remV) (t2 := t2w) (t3 := [])
          (fun h => by cases h) rfl rfl
        rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrt3' hh.1]
        exact hh.2
    | cons sv' tv' =>
      rcases isABWord_cons.1 (hv'c ▸ hv') with ⟨hsv', htv'⟩
      by_cases hveq : sv = sv'
      · subst hveq
        rw [hv'c] at hrt3'
        rcases Option.isSome_iff_exists.1 (ha2_def (t3 + 1)) with ⟨⟨s2v1, t2v1⟩, h2v1⟩
        have hs2v1 : a2Step s2w t2w = some (s2v1, t2v1) := by
          rw [a2Run_succ, h2w, Option.bind_some] at h2v1; exact h2v1
        have hs3v1 : a3Step (.a3CheckV0 (firstAB (sv :: tv))) (sv :: tv') =
            some (.a3V0Ok, tv') := by
          rcases hsv with rfl | rfl <;> rfl
        have hrv1 : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
            (mkLrcCfg .a3V0Ok s2v1 .a3V0Ok (tv ++ remV) t2v1 tv') :=
          hrt3'.trans (dcpcfaLrc_macro_query3 (Or.inl ⟨rfl, rfl⟩) hs2v1 hs3v1)
        have ha3_readV : ∀ (st : LrcState) (r : List Sym5),
            (st = .a3V0Ok ∨ st = .a3Va ∨ st = .a3Vb) → IsABWord r →
            a3Step st r = some (a3SymState r, advanceTape r .right) := by
          intro st r hst hr
          cases r with
          | nil => rcases hst with rfl | rfl | rfl <;> rfl
          | cons s t =>
            rcases isABWord_cons.1 hr with ⟨rfl | rfl, _⟩ <;>
              (rcases hst with rfl | rfl | rfl <;> rfl)
        rcases Option.isSome_iff_exists.1 (ha2_def (t3 + 2)) with ⟨⟨s2v2, t2v2⟩, h2v2⟩
        have hs2v2 : a2Step s2v1 t2v1 = some (s2v2, t2v2) := by
          rw [a2Run_succ, h2v1, Option.bind_some] at h2v2; exact h2v2
        have hs3v2 := ha3_readV .a3V0Ok tv' (Or.inl rfl) htv'
        have hrv2 : Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
            (mkLrcCfg (a3SymState tv') s2v2 (a3SymState tv')
              (tv ++ remV) t2v2 (advanceTape tv' .right)) :=
          hrv1.trans (dcpcfaLrc_macro_query3 (Or.inl ⟨rfl, rfl⟩) hs2v2 hs3v2)
        have hcmpV : ∀ (v1 v2 : List Sym5) (n : ℕ) (s2 : LrcState) (t2 : List Sym5),
            IsABWord v1 → IsABWord v2 →
            a2Run w n = some (s2, t2) →
            Relation.ReflTransGen (dcpcfaLrc.Step false) (dcpcfaLrc.initConfig w)
              (mkLrcCfg (a3SymState v2) s2 (a3SymState v2)
                (v1 ++ remV) t2 (advanceTape v2 .right)) →
            (dcpcfaLrc.Accepts false w ↔ v1 = v2) := by
          intro v1
          induction v1 with
          | nil =>
            intro v2 n s2 t2 _ hv2 h2n hrn
            cases v2 with
            | nil =>
              simp only [iff_true]
              rcases Option.isSome_iff_exists.1 (ha2_def (n + 1)) with ⟨⟨s2f, t2f⟩, h2f⟩
              have hs2f : a2Step s2 t2 = some (s2f, t2f) := by
                rw [a2Run_succ, h2n, Option.bind_some] at h2f; exact h2f
              have hstep := dcpcfaLrc_macro_innate (s0 := .a3Veoi) (s0' := .a1Accept)
                (s1 := s2) (s2 := .a3Veoi) (s2' := .a3Veoi) (t0 := remV) (t1 := t2) (t2 := [])
                (t2' := []) (Or.inr ⟨rfl, rfl⟩) hs2f rfl
              exact dcpcfaLrc_accepts_of_reach_acc (hrn.tail hstep)
            | cons s2' t2' =>
              simp only [reduceCtorEq, iff_false]
              rcases isABWord_cons.1 hv2 with ⟨rfl | rfl, _⟩
              · have hh := dcpcfaLrc_halt_a1 (s0 := .a3Va) (s2 := s2) (s3 := .a3Va)
                  (t0 := remV) (t2 := t2) (t3 := t2') (fun h => by cases h) rfl rfl
                rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
                exact hh.2
              · have hh := dcpcfaLrc_halt_a1 (s0 := .a3Vb) (s2 := s2) (s3 := .a3Vb)
                  (t0 := remV) (t2 := t2) (t3 := t2') (fun h => by cases h) rfl rfl
                rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
                exact hh.2
          | cons s1 t1 ih =>
            intro v2 n s2 t2 hv1 hv2 h2n hrn
            rcases isABWord_cons.1 hv1 with ⟨hs1, ht1⟩
            cases v2 with
            | nil =>
              simp only [reduceCtorEq, iff_false]
              rcases hs1 with rfl | rfl
              · have hh := dcpcfaLrc_halt_a1 (s0 := .a3Veoi) (s2 := s2) (s3 := .a3Veoi)
                  (t0 := (.a :: t1) ++ remV) (t2 := t2) (t3 := []) (fun h => by cases h) rfl rfl
                rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
                exact hh.2
              · have hh := dcpcfaLrc_halt_a1 (s0 := .a3Veoi) (s2 := s2) (s3 := .a3Veoi)
                  (t0 := (.b :: t1) ++ remV) (t2 := t2) (t3 := []) (fun h => by cases h) rfl rfl
                rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
                exact hh.2
            | cons s2' t2' =>
              rcases isABWord_cons.1 hv2 with ⟨hs2', ht2'⟩
              by_cases hseq : s1 = s2'
              · subst hseq
                rcases Option.isSome_iff_exists.1 (ha2_def (n + 1)) with ⟨⟨s2n, t2n⟩, h2n'⟩
                have hs2n : a2Step s2 t2 = some (s2n, t2n) := by
                  rw [a2Run_succ, h2n, Option.bind_some] at h2n'; exact h2n'
                have ha3_st : a3SymState (s1 :: t2') = .a3Va ∨ a3SymState (s1 :: t2') = .a3Vb := by
                  rcases hs1 with rfl | rfl <;> simp [a3SymState]
                have hs3n := ha3_readV _ t2' (Or.inr ha3_st) ht2'
                have h0q : qA3 ∈ dcpcfaLrc.δ lrcIdx0 (a3SymState (s1 :: t2'))
                    (.sym (headSym ((s1 :: t1) ++ remV))) := by
                  rcases hs1 with rfl | rfl <;> rfl
                have hrn' := hrn.trans (dcpcfaLrc_macro_query3 (Or.inr ⟨h0q, rfl⟩) hs2n hs3n)
                rw [ih t2' (n + 1) s2n t2n ht1 ht2' h2n' hrn']
                simp
              · simp only [List.cons.injEq, hseq, false_and, iff_false]
                rcases hs1 with rfl | rfl <;> rcases hs2' with rfl | rfl
                · exact False.elim (hseq rfl)
                · have hh := dcpcfaLrc_halt_a1 (s0 := .a3Vb) (s2 := s2) (s3 := .a3Vb)
                    (t0 := (.a :: t1) ++ remV) (t2 := t2) (t3 := t2') (fun h => by cases h) rfl rfl
                  rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
                  exact hh.2
                · have hh := dcpcfaLrc_halt_a1 (s0 := .a3Va) (s2 := s2) (s3 := .a3Va)
                    (t0 := (.b :: t1) ++ remV) (t2 := t2) (t3 := t2') (fun h => by cases h) rfl rfl
                  rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrn hh.1]
                  exact hh.2
                · exact False.elim (hseq rfl)
        rw [hcmpV tv tv' (t3 + 2) s2v2 t2v2 htv htv' h2v2 hrv2]
        simp
      · simp only [List.cons.injEq, hveq, false_and, iff_false]
        rw [hv'c] at hrt3'
        rcases hsv with rfl | rfl <;> rcases hsv' with rfl | rfl
        · exact False.elim (hveq rfl)
        · have hh := dcpcfaLrc_halt_a3 (s0 := .a3CheckV0 (some false)) (s2 := s2w)
            (s3 := .a3CheckV0 (some false)) (t0 := tv ++ remV) (t2 := t2w) (t3 := .b :: tv')
            (fun h => by cases h) rfl rfl
          rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrt3' hh.1]
          exact hh.2
        · have hh := dcpcfaLrc_halt_a3 (s0 := .a3CheckV0 (some true)) (s2 := s2w)
            (s3 := .a3CheckV0 (some true)) (t0 := tv ++ remV) (t2 := t2w) (t3 := .a :: tv')
            (fun h => by cases h) rfl rfl
          rw [PCFA.accepts_iff_of_reach_halt dcpcfaLrc_isDeterministic false hrt3' hh.1]
          exact hh.2
        · exact False.elim (hveq rfl)

/-- Exact acceptance characterization on every formatted word `w = u # c^x v $ u' # v'`:
`dcpcfaLrc` deterministically halts accepting iff `u = u' ∧ v = v'`. -/
private theorem dcpcfaLrc_accepts_formatted_iff {u v u' v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hu' : IsABWord u') (hv' : IsABWord v') :
    dcpcfaLrc.Accepts false (wordLrcGen u v x u' v') ↔ u = u' ∧ v = v' := by
  rcases dcpcfaLrc_phase2_cmpU (x := x) hu hv hu' hv' with ⟨hu_ne, hu_eq⟩
  by_cases hueq : u = u'
  · subst hueq
    rcases hu_eq rfl with ⟨s2c0, s3c0, t2c0, t3c0, h2c0, h3c0, hrc0⟩
    have hrc0' : Relation.ReflTransGen (dcpcfaLrc.Step false)
        (dcpcfaLrc.initConfig (wordLrcGen u v x u v'))
        (mkLrcCfg .a1SkipC s2c0 s3c0
          (List.replicate x .c ++ v ++ [.dollar] ++ u ++ [.hash] ++ v') t2c0 t3c0) := by
      simpa [List.append_assoc] using hrc0
    rcases dcpcfaLrc_phase34_waitA3 hu hv hv' h2c0 h3c0 hrc0' with ⟨s2w, t2w, h2w, hrt3⟩
    have hrt3' : Relation.ReflTransGen (dcpcfaLrc.Step false)
        (dcpcfaLrc.initConfig (wordLrcGen u v x u v'))
        (mkLrcCfg (.a3CheckV0 (firstAB v)) s2w (.a3CheckV0 (firstAB v))
          (advanceTape (v ++ [.dollar] ++ u ++ [.hash] ++ v') .right) t2w v') := by
      simpa [List.append_assoc] using hrt3
    simp only [true_and]
    exact dcpcfaLrc_phase5_cmpV hu hv hv' h2w hrt3'
  · simp only [hueq, false_and, iff_false]
    exact hu_ne hueq

/-- Exact language recognition of `dcpcfaLrc`: `dcpcfaLrc.language false = langLrc`. -/
theorem dcpcfaLrc_language : dcpcfaLrc.language false = langLrc := by
  ext w
  rw [PCFA.mem_language_iff, mem_langLrc_iff]
  constructor
  · intro hacc
    rcases dcpcfaLrc_sound_format hacc with ⟨u, v, x, u', v', hu, hv, hu', hv', rfl⟩
    rcases (dcpcfaLrc_accepts_formatted_iff hu hv hu' hv').1 hacc with ⟨rfl, rfl⟩
    exact ⟨u, v, x, hu, hv, rfl⟩
  · rintro ⟨u, v, x, hu, hv, rfl⟩
    exact (dcpcfaLrc_accepts_formatted_iff hu hv hu hv).2 ⟨rfl, rfl⟩

/-- **Proposition 1** (`main.tex:536-542`): for every `k ≥ 3`, `L_rc ∈ ℒ(DCPCFA(k))`. -/
theorem lrc_mem_dcpcfa {k : ℕ} (hk : 3 ≤ k) : langLrc ∈ dcpcfaLang k Sym5 := by
  have h3 : langLrc ∈ dcpcfaLang 3 Sym5 := by
    rw [mem_pcfaFamily_iff]
    exact ⟨LrcState, inferInstance, dcpcfaLrc, fun _ => dcpcfaLrc_isDeterministic,
      fun _ => dcpcfaLrc_isCentralized, dcpcfaLrc_language⟩
  exact pcfaFamily_mono_degree (by decide : 1 ≤ 3) hk Sym5 h3

/-- **Proposition 1** corollary (`main.tex:537`): for every `k ≥ 3`, `L_rc ∈ ℒ(nfDCPCFA(k))`. -/
theorem lrc_mem_nfDCPCFA {k : ℕ} (hk : 3 ≤ k) : langLrc ∈ nfDCPCFALang k Sym5 :=
  dcpcfaLang_subset_nfDCPCFALang k Sym5 (lrc_mem_dcpcfa hk)

end Prop1DCPCFA

end Papers.arxiv_2606_26684
