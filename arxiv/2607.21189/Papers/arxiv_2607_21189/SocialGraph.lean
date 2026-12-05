module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.Guards
public import Papers.arxiv_2607_21189.MaGLP

import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# The Grassroots Social Graph in GLP (Section 4)

This module formalizes the signature, verbatim guarded clauses, and executable pure-SRSW program
of Section 4 (`sec:ma-social-graph`, `main.tex:500-582`) of Ehud Shapiro, *GLP: A Grassroots,
Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`).

## Main definitions

- `SocialGraphFn`, `SocialGraphRel`, `SocialGraphLang`: first-order signature for the grassroots
  social graph (channels, cold-call befriending, friend-mediated introduction, text messaging, and
  output stream routing) instantiated inside `MaGLPLang`.
- `sgNewChannelClause`, `sgSendChClause`, `sgReceiveChClause`, `sgConnectGuardedClause`,
  `sgIntroGuardedClause`, `sgDecisionGuardedClause`, `sgIntroduceGuardedClause`,
  `sgSendTextGuardedClause`, `sgRecvTextGuardedClause`: the 9 guarded clauses quoted in Section 4
  (`main.tex:513-576`).
- `socialGraphProgram`: executable pure-SRSW, agent-agnostic maGLP program implementing the
  universal boot clause `agent(ch(_?,_), ch(_?,_))` (`main.tex:579`), cold-call befriending,
  channel operations, introduction, text messaging, and output routers.

## Main results

- `socialGraphGuardedClauses_srsw`: every quoted guarded clause of Section 4 satisfies
  `GuardedClause.SatisfiesGuardedSRSW`.
- `socialGraphProgram_agentAgnostic`: `socialGraphProgram` contains zero `agentId` constants.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v

/-! ### Social Graph Signature and Builders -/

/-- Application function symbols for the Section 4 grassroots social graph (`main.tex:500-582`). -/
inductive SocialGraphFn : ℕ → Type u
  | userTag : SocialGraphFn 0
  | agentTag : SocialGraphFn 0
  | yesTag : SocialGraphFn 0
  | noTag : SocialGraphFn 0
  | connect : SocialGraphFn 1
  | intro : SocialGraphFn 2
  | befriend : SocialGraphFn 2
  | response : SocialGraphFn 1
  | decision : SocialGraphFn 3
  | accept : SocialGraphFn 1
  | introduce : SocialGraphFn 2
  | sendCmd : SocialGraphFn 2
  | text : SocialGraphFn 1
  | received : SocialGraphFn 2
  | msg3 : SocialGraphFn 3
  | outs : SocialGraphFn 3

/-- Application relation symbols for the Section 4 grassroots social graph (`main.tex:500-582`). -/
inductive SocialGraphRel : ℕ → Type v
  | agent4 : SocialGraphRel 4
  | agentLoop : SocialGraphRel 3
  | newChannel : SocialGraphRel 2
  | sendCh : SocialGraphRel 3
  | receiveCh : SocialGraphRel 3
  | sendNet : SocialGraphRel 3
  | sendUser : SocialGraphRel 3
  | sendFriend : SocialGraphRel 4
  | injectMsg : SocialGraphRel 5
  | injectResp : SocialGraphRel 3
  | bindResponse : SocialGraphRel 8

/-- First-order maGLP language of the Section 4 grassroots social graph. -/
abbrev SocialGraphLang (Ag : Type u) :=
  MaGLPLang Ag SocialGraphFn.{u} SocialGraphRel.{v}

section SGBuilders

variable {Ag : Type u} {α : Type*}

/-- Constant tag `'_user'` identifying the agent's user endpoint. -/
@[expose] def sgUserTag : (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.userTag Fin.elim0

/-- Constant tag `'_agent'` identifying the agent endpoint. -/
@[expose] def sgAgentTag : (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.agentTag Fin.elim0

/-- Term `connect(t)` requesting a cold-call connection to `t`. -/
@[expose] def sgConnect (t : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.connect ![t]

/-- Term `intro(fromAg, resp)` carrying a cold-call introduction and response variable. -/
@[expose] def sgIntro (fromAg resp : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.intro ![fromAg, resp]

/-- Term `befriend(fromAg, resp)` notifying the user of an incoming introduction. -/
@[expose] def sgBefriend (fromAg resp : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.befriend ![fromAg, resp]

/-- Term `response(resp)` wrapping a befriending response. -/
@[expose] def sgResponse (resp : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.response ![resp]

/-- Term `decision(dec, fromAg, resp)` carrying the user's accept/reject decision. -/
@[expose] def sgDecision (dec fromAg resp : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.decision ![dec, fromAg, resp]

/-- Term `introduce(p, q)` asking an agent to introduce friends `p` and `q`. -/
@[expose] def sgIntroduce (p q : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.introduce ![p, q]

/-- Term `send(target, txt)` asking an agent to send text `txt` to `target`. -/
@[expose] def sgSendCmd (target txt : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.sendCmd ![target, txt]

/-- Term `text(txt)` wrapping a text message payload. -/
@[expose] def sgText (txt : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.text ![txt]

/-- Term `received(fromAg, txt)` delivering a received text message to the user. -/
@[expose] def sgReceived (fromAg txt : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.received ![fromAg, txt]

/-- Three-argument message term `msg(fromAg, toAg, body)`. -/
@[expose] def sgMsg3 (fromAg toAg body : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.msg3 ![fromAg, toAg, body]

/-- Output-bundle term `outs(uOut, nOut, friends)` holding user, network, and friend outputs. -/
@[expose] def sgOuts (uOut nOut friends : (SocialGraphLang.{u, v} Ag).Term α) :
    (SocialGraphLang.{u, v} Ag).Term α :=
  mgAppFn SocialGraphFn.outs ![uOut, nOut, friends]

/-- Four-argument agent predicate `agent(id, uIn, nIn, outs)` from Section 4 (`main.tex:525`). -/
@[expose] def sgAgent4 (id uIn nIn outs : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.agent4 ![id, uIn, nIn, outs]

/-- Three-argument agent-agnostic loop predicate `agentLoop(uIn, nIn, outs)`. -/
@[expose] def sgAgentLoop (uIn nIn outs : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.agentLoop ![uIn, nIn, outs]

/-- Channel-creation predicate `new_channel(c1, c2)` (`main.tex:513`). -/
@[expose] def sgNewChannel (c1 c2 : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.newChannel ![c1, c2]

/-- Channel-send predicate `send(x, cIn, cOut)` (`main.tex:517`). -/
@[expose] def sgSendCh (x cIn cOut : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.sendCh ![x, cIn, cOut]

/-- Channel-receive predicate `receive(x, cIn, cOut)` (`main.tex:518`). -/
@[expose] def sgReceiveCh (x cIn cOut : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.receiveCh ![x, cIn, cOut]

/-- Network-output router predicate `send_net(m, oIn, oOut)` (`main.tex:506, 527`). -/
@[expose] def sgSendNet (m oIn oOut : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.sendNet ![m, oIn, oOut]

/-- User-output router predicate `send_user(m, oIn, oOut)` (`main.tex:506`). -/
@[expose] def sgSendUser (m oIn oOut : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.sendUser ![m, oIn, oOut]

/-- Friend-output router predicate `send_friend(tgt, m, oIn, oOut)`. -/
@[expose] def sgSendFriend (tgt m oIn oOut : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.sendFriend ![tgt, m, oIn, oOut]

/-- Message-injection predicate `inject_msg(resp, tgt, id, uIn, uIn1)` (`main.tex:528`). -/
@[expose] def sgInjectMsg (resp tgt id uIn uIn1 : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.injectMsg ![resp, tgt, id, uIn, uIn1]

/-- Agent-agnostic response-injection predicate `inject_resp(resp, uIn, uIn1)`. -/
@[expose] def sgInjectResp (resp uIn uIn1 : (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.injectResp ![resp, uIn, uIn1]

/-- Response-binding predicate `bind_response(id, dec, fromAg, resp, oIn, oOut, nIn, nOut)`. -/
@[expose] def sgBindResponse (id dec fromAg resp oIn oOut nIn nOut :
    (SocialGraphLang.{u, v} Ag).Term α) :
    Atom (SocialGraphLang.{u, v} Ag) α :=
  mgAppRel SocialGraphRel.bindResponse ![id, dec, fromAg, resp, oIn, oOut, nIn, nOut]

theorem termVars_sgUserTag :
    termVars (sgUserTag (Ag := Ag) (α := α)) = [] := rfl

theorem termVars_sgAgentTag :
    termVars (sgAgentTag (Ag := Ag) (α := α)) = [] := rfl

theorem termVars_sgConnect (t : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgConnect t) = termVars t := by
  change termVars t ++ [] = termVars t; simp

theorem termVars_sgIntro (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgIntro a b) = termVars a ++ termVars b := by
  change termVars a ++ (termVars b ++ []) = _; simp

theorem termVars_sgBefriend (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgBefriend a b) = termVars a ++ termVars b := by
  change termVars a ++ (termVars b ++ []) = _; simp

theorem termVars_sgResponse (a : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgResponse a) = termVars a := by
  change termVars a ++ [] = _; simp

theorem termVars_sgDecision (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgDecision a b c) = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem termVars_sgIntroduce (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgIntroduce a b) = termVars a ++ termVars b := by
  change termVars a ++ (termVars b ++ []) = _; simp

theorem termVars_sgSendCmd (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgSendCmd a b) = termVars a ++ termVars b := by
  change termVars a ++ (termVars b ++ []) = _; simp

theorem termVars_sgText (a : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgText a) = termVars a := by
  change termVars a ++ [] = _; simp

theorem termVars_sgReceived (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgReceived a b) = termVars a ++ termVars b := by
  change termVars a ++ (termVars b ++ []) = _; simp

theorem termVars_sgMsg3 (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgMsg3 a b c) = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem termVars_sgOuts (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    termVars (sgOuts a b c) = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgAgent4 (a b c d : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgAgent4 a b c d).vars = termVars a ++ termVars b ++ termVars c ++ termVars d := by
  change termVars a ++ (termVars b ++ (termVars c ++ (termVars d ++ []))) = _
  simp [List.append_assoc]

theorem atomVars_sgAgentLoop (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgAgentLoop a b c).vars = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgNewChannel (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgNewChannel a b).vars = termVars a ++ termVars b := by
  change termVars a ++ (termVars b ++ []) = _; simp

theorem atomVars_sgSendCh (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgSendCh a b c).vars = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgReceiveCh (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgReceiveCh a b c).vars = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgSendNet (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgSendNet a b c).vars = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgSendUser (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgSendUser a b c).vars = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgSendFriend (a b c d : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgSendFriend a b c d).vars = termVars a ++ termVars b ++ termVars c ++ termVars d := by
  change termVars a ++ (termVars b ++ (termVars c ++ (termVars d ++ []))) = _
  simp [List.append_assoc]

theorem atomVars_sgInjectMsg (a b c d e : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgInjectMsg a b c d e).vars =
      termVars a ++ termVars b ++ termVars c ++ termVars d ++ termVars e := by
  change termVars a ++ (termVars b ++ (termVars c ++ (termVars d ++ (termVars e ++ [])))) = _
  simp [List.append_assoc]

theorem atomVars_sgInjectResp (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgInjectResp a b c).vars = termVars a ++ termVars b ++ termVars c := by
  change termVars a ++ (termVars b ++ (termVars c ++ [])) = _; simp [List.append_assoc]

theorem atomVars_sgBindResponse (a b c d e f g h : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgBindResponse a b c d e f g h).vars =
      termVars a ++ termVars b ++ termVars c ++ termVars d ++
      termVars e ++ termVars f ++ termVars g ++ termVars h := by
  change termVars a ++ (termVars b ++ (termVars c ++ (termVars d ++
    (termVars e ++ (termVars f ++ (termVars g ++ (termVars h ++ []))))))) = _
  simp [List.append_assoc]

theorem relabel_sgUserTag {β : Type*} (f : α → β) :
    (sgUserTag (Ag := Ag)).relabel f = sgUserTag := by
  unfold sgUserTag; rw [relabel_mgAppFn]; congr 1; funext i; exact Fin.elim0 i

theorem relabel_sgConnect {β : Type*} (f : α → β)
    (t : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgConnect t).relabel f = sgConnect (t.relabel f) := by
  unfold sgConnect; rw [relabel_mgAppFn]; congr 1; funext i; fin_cases i; rfl

theorem relabel_sgIntro {β : Type*} (f : α → β)
    (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgIntro a b).relabel f = sgIntro (a.relabel f) (b.relabel f) := by
  unfold sgIntro; rw [relabel_mgAppFn]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_sgMsg3 {β : Type*} (f : α → β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgMsg3 a b c).relabel f = sgMsg3 (a.relabel f) (b.relabel f) (c.relabel f) := by
  unfold sgMsg3; rw [relabel_mgAppFn]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_sgOuts {β : Type*} (f : α → β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgOuts a b c).relabel f = sgOuts (a.relabel f) (b.relabel f) (c.relabel f) := by
  unfold sgOuts; rw [relabel_mgAppFn]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_sgAgentLoop {β : Type*} (f : α → β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgAgentLoop a b c).relabel f = sgAgentLoop (a.relabel f) (b.relabel f) (c.relabel f) := by
  unfold sgAgentLoop; rw [relabel_mgAppRel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_sgSendNet {β : Type*} (f : α → β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgSendNet a b c).relabel f = sgSendNet (a.relabel f) (b.relabel f) (c.relabel f) := by
  unfold sgSendNet; rw [relabel_mgAppRel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_sgInjectResp {β : Type*} (f : α → β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgInjectResp a b c).relabel f = sgInjectResp (a.relabel f) (b.relabel f) (c.relabel f) := by
  unfold sgInjectResp; rw [relabel_mgAppRel]; congr 1; funext i; fin_cases i <;> rfl

theorem relabel_sgMgNil {β : Type*} (f : α → β) :
    (mgNil (Ag := Ag) (AppFn := SocialGraphFn.{u}) (AppRel := SocialGraphRel.{v})).relabel f =
      mgNil :=
  relabel_mgNil f

theorem subst_sgMgNil {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β) :
    (mgNil (Ag := Ag) (AppFn := SocialGraphFn.{u}) (AppRel := SocialGraphRel.{v})).subst f =
      mgNil :=
  subst_mgNil f

theorem subst_sgUserTag {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β) :
    (sgUserTag (Ag := Ag)).subst f = sgUserTag := by
  unfold sgUserTag; rw [subst_mgAppFn]; congr 1; funext i; exact Fin.elim0 i

theorem subst_sgConnect {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (t : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgConnect t).subst f = sgConnect (t.subst f) := by
  unfold sgConnect; rw [subst_mgAppFn]; congr 1; funext i; fin_cases i; rfl

theorem subst_sgIntro {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (a b : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgIntro a b).subst f = sgIntro (a.subst f) (b.subst f) := by
  unfold sgIntro; rw [subst_mgAppFn]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_sgMsg3 {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgMsg3 a b c).subst f = sgMsg3 (a.subst f) (b.subst f) (c.subst f) := by
  unfold sgMsg3; rw [subst_mgAppFn]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_sgOuts {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgOuts a b c).subst f = sgOuts (a.subst f) (b.subst f) (c.subst f) := by
  unfold sgOuts; rw [subst_mgAppFn]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_sgAgentLoop {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgAgentLoop a b c).subst f = sgAgentLoop (a.subst f) (b.subst f) (c.subst f) := by
  unfold sgAgentLoop; rw [subst_mgAppRel]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_sgSendNet {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgSendNet a b c).subst f = sgSendNet (a.subst f) (b.subst f) (c.subst f) := by
  unfold sgSendNet; rw [subst_mgAppRel]; congr 1; funext i; fin_cases i <;> rfl

theorem subst_sgInjectResp {β : Type*} (f : α → (SocialGraphLang.{u, v} Ag).Term β)
    (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    (sgInjectResp a b c).subst f = sgInjectResp (a.subst f) (b.subst f) (c.subst f) := by
  unfold sgInjectResp; rw [subst_mgAppRel]; congr 1; funext i; fin_cases i <;> rfl

theorem sgAgentLoop_inj {a₁ b₁ c₁ a₂ b₂ c₂ : (SocialGraphLang.{u, v} Ag).Term α}
    (h : sgAgentLoop a₁ b₁ c₁ = sgAgentLoop a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfn : (![a₁, b₁, c₁] : Fin 3 → (SocialGraphLang.{u, v} Ag).Term α) = ![a₂, b₂, c₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact ⟨congrFun hfn 0, congrFun hfn 1, congrFun hfn 2⟩

theorem sgSendNet_inj {a₁ b₁ c₁ a₂ b₂ c₂ : (SocialGraphLang.{u, v} Ag).Term α}
    (h : sgSendNet a₁ b₁ c₁ = sgSendNet a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfn : (![a₁, b₁, c₁] : Fin 3 → (SocialGraphLang.{u, v} Ag).Term α) = ![a₂, b₂, c₂] :=
    eq_of_heq ((Atom.mk.injEq ..).mp h).2.2
  exact ⟨congrFun hfn 0, congrFun hfn 1, congrFun hfn 2⟩

theorem sgOuts_inj {a₁ b₁ c₁ a₂ b₂ c₂ : (SocialGraphLang.{u, v} Ag).Term α}
    (h : sgOuts a₁ b₁ c₁ = sgOuts a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfn : (![a₁, b₁, c₁] : Fin 3 → (SocialGraphLang.{u, v} Ag).Term α) = ![a₂, b₂, c₂] := by
    injection h
  exact ⟨congrFun hfn 0, congrFun hfn 1, congrFun hfn 2⟩

theorem sgMsg3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : (SocialGraphLang.{u, v} Ag).Term α}
    (h : sgMsg3 a₁ b₁ c₁ = sgMsg3 a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hfn : (![a₁, b₁, c₁] : Fin 3 → (SocialGraphLang.{u, v} Ag).Term α) = ![a₂, b₂, c₂] := by
    injection h
  exact ⟨congrFun hfn 0, congrFun hfn 1, congrFun hfn 2⟩

theorem sgConnect_inj {a₁ a₂ : (SocialGraphLang.{u, v} Ag).Term α}
    (h : sgConnect a₁ = sgConnect a₂) : a₁ = a₂ := by
  have hfn : (![a₁] : Fin 1 → (SocialGraphLang.{u, v} Ag).Term α) = ![a₂] := by
    injection h
  exact congrFun hfn 0

@[simp] theorem isWriterTerm_sgMsg3 {V : Type*}
    (a b c : (SocialGraphLang.{u, v} Ag).Term (GLPVar V)) :
    isWriterTerm (sgMsg3 a b c) = false := rfl

@[simp] theorem isWriterTerm_sgOuts {V : Type*}
    (a b c : (SocialGraphLang.{u, v} Ag).Term (GLPVar V)) :
    isWriterTerm (sgOuts a b c) = false := rfl

@[simp] theorem isWriterTerm_sgIntro {V : Type*}
    (a b : (SocialGraphLang.{u, v} Ag).Term (GLPVar V)) :
    isWriterTerm (sgIntro a b) = false := rfl

theorem termAgentIds_sgUserTag :
    termAgentIds (sgUserTag (Ag := Ag) (α := α)) = [] := rfl

theorem termAgentIds_sgConnect (t : (SocialGraphLang.{u, v} Ag).Term α) :
    termAgentIds (sgConnect t) = termAgentIds t := by
  change termAgentIds t ++ [] = termAgentIds t; simp

theorem termAgentIds_sgMsg3 (a b c : (SocialGraphLang.{u, v} Ag).Term α) :
    termAgentIds (sgMsg3 a b c) = termAgentIds a ++ termAgentIds b ++ termAgentIds c := by
  change termAgentIds a ++ (termAgentIds b ++ (termAgentIds c ++ [])) = _
  simp [List.append_assoc]

end SGBuilders

/-! ### Part A: Verbatim Section 4 Guarded Clauses (`main.tex:513-576`) -/

section VerbatimGuardedClauses

variable {Ag : Type u}

/-- Writer variable term over `ℕ` for guarded social graph clauses. -/
abbrev sgNatW (k : ℕ) : (SocialGraphLang.{u, v} Ag).Term (GLPVar ℕ) :=
  Term.var (.writer k)

/-- Reader variable term over `ℕ` for guarded social graph clauses. -/
abbrev sgNatR (k : ℕ) : (SocialGraphLang.{u, v} Ag).Term (GLPVar ℕ) :=
  Term.var (.reader k)

local notation "nw" => sgNatW
local notation "nr" => sgNatR

/-- `new_channel(ch(Xs?, Ys), ch(Ys?, Xs)).` (`main.tex:513`). -/
@[expose] def sgNewChannelClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgNewChannel (mgCh (nr 0) (nw 1)) (mgCh (nr 1) (nw 0))
  guards := []
  body := []

/-- `send(X, ch(In, [X?|Out?]), ch(In?, Out)).` (`main.tex:517`). -/
@[expose] def sgSendChClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgSendCh (nw 0) (mgCh (nw 1) (mgCons (nr 0) (nr 2))) (mgCh (nr 1) (nw 2))
  guards := []
  body := []

/-- `receive(X?, ch([X|In], Out?), ch(In?, Out)).` (`main.tex:518`). -/
@[expose] def sgReceiveChClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgReceiveCh (nr 0) (mgCh (mgCons (nw 0) (nw 1)) (nr 2)) (mgCh (nr 1) (nw 2))
  guards := []
  body := []

/-- Cold-call initiation clause (`main.tex:525-529`). -/
@[expose] def sgConnectGuardedClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgAgent4 (nw 0)
    (mgCons (sgMsg3 sgUserTag (nw 1) (sgConnect (nw 2))) (nw 3)) (nw 4) (nw 5)
  guards := [.eqGround (nr 0) (nr 1), .ground (nr 2)]
  body :=
    [ sgSendNet (mgMsg (nr 2) (sgIntro (nr 0) (nw 6))) (nr 5) (nw 7),
      sgInjectMsg (nr 6) (nr 2) (nr 0) (nr 3) (nw 8),
      sgAgent4 (nr 0) (nr 8) (nr 4) (nr 7) ]

/-- Incoming cold-call `intro` clause (`main.tex:533-536`). -/
@[expose] def sgIntroGuardedClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgAgent4 (nw 0) (nw 1)
    (mgCons (mgMsg (nw 2) (sgIntro (nw 3) (nr 4))) (nw 5)) (nw 6)
  guards := [.eqGround (nr 0) (nr 2)]
  body :=
    [ sgSendUser (sgMsg3 sgAgentTag sgUserTag (sgBefriend (nr 3) (nw 4))) (nr 6) (nw 7),
      sgAgent4 (nr 0) (nr 1) (nr 5) (nr 7) ]

/-- User decision clause (`main.tex:540-544`). -/
@[expose] def sgDecisionGuardedClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgAgent4 (nw 0)
    (mgCons (sgMsg3 sgUserTag (nw 1) (sgDecision (nw 2) (nw 3) (sgResponse (nr 4)))) (nw 5))
    (nw 6) (nw 7)
  guards := [.eqGround (nr 0) (nr 1)]
  body :=
    [ sgBindResponse (nr 0) (nr 2) (nr 3) (nw 4) (nr 7) (nw 8) (nr 6) (nw 9),
      sgAgent4 (nr 0) (nr 5) (nr 9) (nr 8) ]

/-- Friend-mediated introduction clause (`main.tex:553-558`). The pure channel constructor
`new_channel(PQCh, QPCh)` is placed as the first body goal so that `guards` contains strictly
standard `StdGuard` predicates (`=?=`, `ground`, `~(=?=)`), preserving operational equivalence
and guarded SRSW. -/
@[expose] def sgIntroduceGuardedClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgAgent4 (nw 0)
    (mgCons (sgMsg3 sgUserTag (nw 1) (sgIntroduce (nw 2) (nw 3))) (nw 4)) (nw 5) (nw 6)
  guards :=
    [ .eqGround (nr 0) (nr 1), .ground (nr 2), .ground (nr 3), .neqGround (nr 2) (nr 3) ]
  body :=
    [ sgNewChannel (nw 7) (nw 8),
      sgSendFriend (nr 2) (sgMsg3 (nr 0) (nr 2) (sgIntro (nr 3) (nr 8))) (nr 6) (nw 9),
      sgSendFriend (nr 3) (sgMsg3 (nr 0) (nr 3) (sgIntro (nr 2) (nr 7))) (nr 9) (nw 10),
      sgAgent4 (nr 0) (nr 4) (nr 5) (nr 10) ]

/-- Outgoing text messaging clause (`main.tex:565-568`). -/
@[expose] def sgSendTextGuardedClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgAgent4 (nw 0)
    (mgCons (sgMsg3 sgUserTag (nw 1) (sgSendCmd (nw 2) (nw 3))) (nw 4)) (nw 5) (nw 6)
  guards := [.eqGround (nr 0) (nr 1), .ground (nr 2)]
  body :=
    [ sgSendFriend (nr 2) (sgMsg3 (nr 0) (nr 2) (sgText (nr 3))) (nr 6) (nw 7),
      sgAgent4 (nr 0) (nr 4) (nr 5) (nr 7) ]

/-- Incoming text messaging clause (`main.tex:572-575`). -/
@[expose] def sgRecvTextGuardedClause : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ where
  head := sgAgent4 (nw 0) (nw 1)
    (mgCons (sgMsg3 (nw 2) (nw 3) (sgText (nw 4))) (nw 5)) (nw 6)
  guards := [.eqGround (nr 0) (nr 3)]
  body :=
    [ sgSendUser (sgMsg3 sgAgentTag sgUserTag (sgReceived (nr 2) (nr 4))) (nr 6) (nw 7),
      sgAgent4 (nr 0) (nr 1) (nr 5) (nr 7) ]

/-- All 9 guarded clauses quoted in Section 4 (`main.tex:513-576`). -/
@[expose] def socialGraphGuardedClauses : List (GuardedClause (SocialGraphLang.{u, v} Ag) ℕ) :=
  [ sgNewChannelClause, sgSendChClause, sgReceiveChClause,
    sgConnectGuardedClause, sgIntroGuardedClause, sgDecisionGuardedClause,
    sgIntroduceGuardedClause, sgSendTextGuardedClause, sgRecvTextGuardedClause ]

/-- Transparent `Bool × ℕ` encoding of `GLPVar ℕ` so finite `Nodup`/`count`/pairing checks
reduce by `decide` without unfolding opaque `instDecidableEqGLPVar`. -/
private def glpNatCode : GLPVar ℕ → Bool × ℕ
  | .writer k => (false, k)
  | .reader k => (true, k)

private theorem glpNatCode_injective : Function.Injective glpNatCode := by
  intro a b h
  cases a <;> cases b <;>
    simp only [glpNatCode, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, true_and,
      false_and] at h
  · exact congrArg GLPVar.writer h
  · exact congrArg GLPVar.reader h

private theorem glpNat_nodup_of_code {l : List (GLPVar ℕ)} (h : (l.map glpNatCode).Nodup) :
    l.Nodup :=
  List.Nodup.of_map glpNatCode h

private theorem glpNat_paired_of_code {l : List (GLPVar ℕ)}
    (h : ∀ p ∈ l.map glpNatCode, (!p.1, p.2) ∈ l.map glpNatCode) :
    ∀ v : GLPVar ℕ, v ∈ l ↔ v.pair ∈ l := by
  have hcode : ∀ v : GLPVar ℕ, glpNatCode v.pair = (!(glpNatCode v).1, (glpNatCode v).2) := by
    intro v; cases v <;> rfl
  have hmem : ∀ v : GLPVar ℕ, v ∈ l ↔ glpNatCode v ∈ l.map glpNatCode :=
    fun v => (List.mem_map_of_injective glpNatCode_injective).symm
  intro v
  rw [hmem v, hmem v.pair, hcode v]
  constructor
  · exact h (glpNatCode v)
  · intro hp; simpa using h _ hp

private theorem glpNat_count_le_one_of_filtered {l : List (GLPVar ℕ)} (guarded : List ℕ)
    (hnd : ((l.map glpNatCode).filter (fun p => !(p.1 && guarded.contains p.2))).Nodup)
    {v : GLPVar ℕ} (hnv : ¬ ∃ x, v = GLPVar.reader x ∧ x ∈ guarded) :
    l.count v ≤ 1 := by
  have hpred : (!(glpNatCode v).1 || !(guarded.contains (glpNatCode v).2)) = true := by
    cases v with
    | writer k => rfl
    | reader k =>
      simp only [glpNatCode, Bool.not_true, Bool.false_or, Bool.not_eq_true']
      cases hc : guarded.contains k with
      | false => rfl
      | true =>
        exact False.elim (hnv ⟨k, rfl, List.contains_iff_mem.mp hc⟩)
  have hkeep : (!( (glpNatCode v).1 && guarded.contains (glpNatCode v).2 )) = true := by
    simpa [Bool.not_and] using hpred
  have hcount : ∀ (xs : List (Bool × ℕ)) (p : Bool × ℕ → Bool) (a : Bool × ℕ),
      p a = true → (xs.filter p).count a = xs.count a := by
    intro xs p a ha
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      by_cases hhd : p hd = true
      · simp only [List.filter_cons_of_pos hhd, List.count_cons, ih]
      · have hne : (hd == a) = false := by
          cases h : (hd == a) with
          | false => rfl
          | true =>
            have heq : hd = a := eq_of_beq h
            subst heq; exact False.elim (hhd ha)
        simp only [List.filter_cons_of_neg hhd, List.count_cons, hne, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, ih]
  have hle := List.nodup_iff_count_le_one.mp hnd (glpNatCode v)
  rw [hcount _ _ _ hkeep, List.count_map_of_injective l glpNatCode glpNatCode_injective v] at hle
  exact hle

private theorem sg_guarded_clause_srsw_helper
    (c : GuardedClause (SocialGraphLang.{u, v} Ag) ℕ)
    (hH hG hB : List (GLPVar ℕ)) (guarded : List ℕ)
    (heqH : c.head.vars = hH) (heqG : c.guards.flatMap StdGuard.vars = hG)
    (heqB : goalVars c.body = hB)
    (hgg : ∀ x ∈ guarded, c.IsGroundGuarded x)
    (hgap : c.GuardArgsPaired)
    (hndH : (hH.map glpNatCode).Nodup)
    (hflt : (((hH ++ hB).map glpNatCode).filter
      (fun p => !(p.1 && guarded.contains p.2))).Nodup)
    (hpair : ∀ p ∈ (hH ++ hG ++ hB).map glpNatCode,
      (!p.1, p.2) ∈ (hH ++ hG ++ hB).map glpNatCode) :
    c.SatisfiesGuardedSRSW := by
  rw [GuardedClause.satisfiesGuardedSRSW_iff]
  refine ⟨hgap, heqH ▸ glpNat_nodup_of_code hndH, ?_, ?_⟩
  · intro v hnv
    rw [heqH, heqB]
    exact glpNat_count_le_one_of_filtered guarded hflt
      (fun ⟨x, hvx, hxg⟩ => hnv ⟨x, hvx, hgg x hxg⟩)
  · intro v
    simp only [GuardedClause.vars_eq_append, heqH, heqG, heqB]
    exact glpNat_paired_of_code hpair v

/-- Every quoted guarded clause of Section 4 (`main.tex:513-576`) satisfies the guarded SRSW
restriction (`rem:guards-srsw`). -/
theorem socialGraphGuardedClauses_srsw :
    ∀ c ∈ socialGraphGuardedClauses (Ag := Ag), c.SatisfiesGuardedSRSW := by
  intro c hc
  simp only [socialGraphGuardedClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. new_channel
    refine sg_guarded_clause_srsw_helper _
      [.reader 0, .writer 1, .reader 1, .writer 0] [] [] []
      (by simp [sgNewChannelClause, atomVars_sgNewChannel, termVars_mgCh, termVars_var]) rfl rfl
      (by simp) ?_ (by decide) (by decide) (by decide)
    rw [GuardedClause.guardArgsPaired_iff]; simp [sgNewChannelClause]
  · -- 2. send
    refine sg_guarded_clause_srsw_helper _
      [.writer 0, .writer 1, .reader 0, .reader 2, .reader 1, .writer 2] [] [] []
      (by simp [sgSendChClause, atomVars_sgSendCh, termVars_mgCh, termVars_mgCons, termVars_var])
      rfl rfl (by simp) ?_ (by decide) (by decide) (by decide)
    rw [GuardedClause.guardArgsPaired_iff]; simp [sgSendChClause]
  · -- 3. receive
    refine sg_guarded_clause_srsw_helper _
      [.reader 0, .writer 0, .writer 1, .reader 2, .reader 1, .writer 2] [] [] []
      (by simp [sgReceiveChClause, atomVars_sgReceiveCh, termVars_mgCh, termVars_mgCons,
        termVars_var])
      rfl rfl (by simp) ?_ (by decide) (by decide) (by decide)
    rw [GuardedClause.guardArgsPaired_iff]; simp [sgReceiveChClause]
  · -- 4. connect
    have hH : sgConnectGuardedClause (Ag := Ag).head.vars =
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4, .writer 5] := by
      simp [sgConnectGuardedClause, atomVars_sgAgent4, termVars_mgCons, termVars_sgMsg3,
        termVars_sgUserTag, termVars_sgConnect, termVars_var]
    refine sg_guarded_clause_srsw_helper _ _
      [.reader 0, .reader 1, .reader 2]
      [.reader 2, .reader 0, .writer 6, .reader 5, .writer 7,
       .reader 6, .reader 2, .reader 0, .reader 3, .writer 8,
       .reader 0, .reader 8, .reader 4, .reader 7]
      [0, 2] hH
      (by simp [sgConnectGuardedClause])
      (by simp [sgConnectGuardedClause, atomVars_sgSendNet, atomVars_sgInjectMsg,
        atomVars_sgAgent4, termVars_mgMsg, termVars_sgIntro, termVars_var])
      ?_ ?_ (by decide) (by decide) (by decide)
    · intro x hx
      rw [GuardedClause.isGroundGuarded_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.eqGround (nr 0) (nr 1), by simp [sgConnectGuardedClause], Or.inl rfl⟩
      · exact ⟨.ground (nr 2), by simp [sgConnectGuardedClause], rfl⟩
    · rw [GuardedClause.guardArgsPaired_iff]
      intro g hg v hv
      simp only [sgConnectGuardedClause, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp only [StdGuard.vars_eqGround, termVars_var, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨0, rfl, by rw [hH]; simp⟩
        · exact ⟨1, rfl, by rw [hH]; simp⟩
      · simp only [StdGuard.vars_ground, termVars_var, List.mem_singleton] at hv
        subst hv; exact ⟨2, rfl, by rw [hH]; simp⟩
  · -- 5. incoming intro
    have hH : sgIntroGuardedClause (Ag := Ag).head.vars =
        [.writer 0, .writer 1, .writer 2, .writer 3, .reader 4, .writer 5, .writer 6] := by
      simp [sgIntroGuardedClause, atomVars_sgAgent4, termVars_mgCons, termVars_mgMsg,
        termVars_sgIntro, termVars_var]
    refine sg_guarded_clause_srsw_helper _ _
      [.reader 0, .reader 2]
      [.reader 3, .writer 4, .reader 6, .writer 7,
       .reader 0, .reader 1, .reader 5, .reader 7]
      [] hH
      (by simp [sgIntroGuardedClause])
      (by simp [sgIntroGuardedClause, atomVars_sgSendUser, atomVars_sgAgent4,
        termVars_sgMsg3, termVars_sgAgentTag, termVars_sgUserTag, termVars_sgBefriend,
        termVars_var])
      (by simp) ?_ (by decide) (by decide) (by decide)
    rw [GuardedClause.guardArgsPaired_iff]
    intro g hg v hv
    simp only [sgIntroGuardedClause, List.mem_singleton] at hg; subst hg
    simp only [StdGuard.vars_eqGround, termVars_var, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, rfl, by rw [hH]; simp⟩
    · exact ⟨2, rfl, by rw [hH]; simp⟩
  · -- 6. decision
    have hH : sgDecisionGuardedClause (Ag := Ag).head.vars =
        [.writer 0, .writer 1, .writer 2, .writer 3,
         .reader 4, .writer 5, .writer 6, .writer 7] := by
      simp [sgDecisionGuardedClause, atomVars_sgAgent4, termVars_mgCons, termVars_sgMsg3,
        termVars_sgUserTag, termVars_sgDecision, termVars_sgResponse, termVars_var]
    refine sg_guarded_clause_srsw_helper _ _
      [.reader 0, .reader 1]
      [.reader 0, .reader 2, .reader 3, .writer 4, .reader 7, .writer 8, .reader 6, .writer 9,
       .reader 0, .reader 5, .reader 9, .reader 8]
      [0] hH
      (by simp [sgDecisionGuardedClause])
      (by simp [sgDecisionGuardedClause, atomVars_sgBindResponse, atomVars_sgAgent4,
        termVars_var])
      ?_ ?_ (by decide) (by decide) (by decide)
    · intro x hx
      rw [GuardedClause.isGroundGuarded_iff]
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨.eqGround (nr 0) (nr 1), by simp [sgDecisionGuardedClause], Or.inl rfl⟩
    · rw [GuardedClause.guardArgsPaired_iff]
      intro g hg v hv
      simp only [sgDecisionGuardedClause, List.mem_singleton] at hg; subst hg
      simp only [StdGuard.vars_eqGround, termVars_var, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, rfl, by rw [hH]; simp⟩
      · exact ⟨1, rfl, by rw [hH]; simp⟩
  · -- 7. introduce
    have hH : sgIntroduceGuardedClause (Ag := Ag).head.vars =
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4, .writer 5, .writer 6] := by
      simp [sgIntroduceGuardedClause, atomVars_sgAgent4, termVars_mgCons, termVars_sgMsg3,
        termVars_sgUserTag, termVars_sgIntroduce, termVars_var]
    refine sg_guarded_clause_srsw_helper _ _
      [.reader 0, .reader 1, .reader 2, .reader 3, .reader 2, .reader 3]
      [.writer 7, .writer 8,
       .reader 2, .reader 0, .reader 2, .reader 3, .reader 8, .reader 6, .writer 9,
       .reader 3, .reader 0, .reader 3, .reader 2, .reader 7, .reader 9, .writer 10,
       .reader 0, .reader 4, .reader 5, .reader 10]
      [0, 2, 3] hH
      (by simp [sgIntroduceGuardedClause])
      (by simp [sgIntroduceGuardedClause, atomVars_sgNewChannel, atomVars_sgSendFriend,
        atomVars_sgAgent4, termVars_sgMsg3, termVars_sgIntro, termVars_var])
      ?_ ?_ (by decide) (by decide) (by decide)
    · intro x hx
      rw [GuardedClause.isGroundGuarded_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨.eqGround (nr 0) (nr 1), by simp [sgIntroduceGuardedClause], Or.inl rfl⟩
      · exact ⟨.ground (nr 2), by simp [sgIntroduceGuardedClause], rfl⟩
      · exact ⟨.ground (nr 3), by simp [sgIntroduceGuardedClause], rfl⟩
    · rw [GuardedClause.guardArgsPaired_iff]
      intro g hg v hv
      simp only [sgIntroduceGuardedClause, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · simp only [StdGuard.vars_eqGround, termVars_var, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨0, rfl, by rw [hH]; simp⟩
        · exact ⟨1, rfl, by rw [hH]; simp⟩
      · simp only [StdGuard.vars_ground, termVars_var, List.mem_singleton] at hv
        subst hv; exact ⟨2, rfl, by rw [hH]; simp⟩
      · simp only [StdGuard.vars_ground, termVars_var, List.mem_singleton] at hv
        subst hv; exact ⟨3, rfl, by rw [hH]; simp⟩
      · simp only [StdGuard.vars_neqGround, termVars_var, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨2, rfl, by rw [hH]; simp⟩
        · exact ⟨3, rfl, by rw [hH]; simp⟩
  · -- 8. send text
    have hH : sgSendTextGuardedClause (Ag := Ag).head.vars =
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4, .writer 5, .writer 6] := by
      simp [sgSendTextGuardedClause, atomVars_sgAgent4, termVars_mgCons, termVars_sgMsg3,
        termVars_sgUserTag, termVars_sgSendCmd, termVars_var]
    refine sg_guarded_clause_srsw_helper _ _
      [.reader 0, .reader 1, .reader 2]
      [.reader 2, .reader 0, .reader 2, .reader 3, .reader 6, .writer 7,
       .reader 0, .reader 4, .reader 5, .reader 7]
      [0, 2] hH
      (by simp [sgSendTextGuardedClause])
      (by simp [sgSendTextGuardedClause, atomVars_sgSendFriend, atomVars_sgAgent4,
        termVars_sgMsg3, termVars_sgText, termVars_var])
      ?_ ?_ (by decide) (by decide) (by decide)
    · intro x hx
      rw [GuardedClause.isGroundGuarded_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.eqGround (nr 0) (nr 1), by simp [sgSendTextGuardedClause], Or.inl rfl⟩
      · exact ⟨.ground (nr 2), by simp [sgSendTextGuardedClause], rfl⟩
    · rw [GuardedClause.guardArgsPaired_iff]
      intro g hg v hv
      simp only [sgSendTextGuardedClause, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp only [StdGuard.vars_eqGround, termVars_var, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨0, rfl, by rw [hH]; simp⟩
        · exact ⟨1, rfl, by rw [hH]; simp⟩
      · simp only [StdGuard.vars_ground, termVars_var, List.mem_singleton] at hv
        subst hv; exact ⟨2, rfl, by rw [hH]; simp⟩
  · -- 9. recv text
    have hH : sgRecvTextGuardedClause (Ag := Ag).head.vars =
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4, .writer 5, .writer 6] := by
      simp [sgRecvTextGuardedClause, atomVars_sgAgent4, termVars_mgCons, termVars_sgMsg3,
        termVars_sgText, termVars_var]
    refine sg_guarded_clause_srsw_helper _ _
      [.reader 0, .reader 3]
      [.reader 2, .reader 4, .reader 6, .writer 7,
       .reader 0, .reader 1, .reader 5, .reader 7]
      [] hH
      (by simp [sgRecvTextGuardedClause])
      (by simp [sgRecvTextGuardedClause, atomVars_sgSendUser, atomVars_sgAgent4,
        termVars_sgMsg3, termVars_sgAgentTag, termVars_sgUserTag, termVars_sgReceived,
        termVars_var])
      (by simp) ?_ (by decide) (by decide) (by decide)
    rw [GuardedClause.guardArgsPaired_iff]
    intro g hg v hv
    simp only [sgRecvTextGuardedClause, List.mem_singleton] at hg; subst hg
    simp only [StdGuard.vars_eqGround, termVars_var, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, rfl, by rw [hH]; simp⟩
    · exact ⟨3, rfl, by rw [hH]; simp⟩

end VerbatimGuardedClauses

/-! ### Part B: Executable Pure-SRSW Agent-Agnostic Social Graph Program -/

section ExecutableSocialGraph

variable {Ag : Type u}

/-- Template base variable `sgVar k` in `AgentVar Ag ℕ` (renamed to fresh `q`-owned variables on
every agent `q`'s reduction). -/
@[expose] noncomputable def sgVar [Nonempty Ag] (k : ℕ) : AgentVar Ag ℕ :=
  AgentVar.fresh (Classical.arbitrary Ag) k

theorem sgVar_injective [Nonempty Ag] : Function.Injective (sgVar (Ag := Ag)) := by
  intro a b h
  simp only [sgVar, AgentVar.fresh.injEq] at h
  exact h.2

/-- Template writer variable term `sgVar k` in `socialGraphProgram`. -/
noncomputable abbrev sgTplW [Nonempty Ag] (k : ℕ) :
    (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
  Term.var (.writer (sgVar k))

/-- Template reader variable term `sgVar k?` in `socialGraphProgram`. -/
noncomputable abbrev sgTplR [Nonempty Ag] (k : ℕ) :
    (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
  Term.var (.reader (sgVar k))

local notation "sw" => sgTplW
local notation "sr" => sgTplR

/-- Clause 0 (Boot, `main.tex:579`): reduces universal `agent(ch(UserIn, UserOut?),
ch(NetIn, NetOut?))` to `agentLoop(UserIn?, NetIn?, outs(UserOut, NetOut, []))`. -/
@[expose, simps] noncomputable def sgBootClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := mgAgent (mgCh (sw 0) (sr 1)) (mgCh (sw 2) (sr 3))
  body := [sgAgentLoop (sr 0) (sr 2) (sgOuts (sw 1) (sw 3) mgNil)]

/-- Clause 1 (Cold-call `connect`, `main.tex:525-529`): pure-SRSW executable clause dispatching
`msg(Target?, intro(Id?, Resp))` to `send_net` and injecting `Resp?` into the user input stream. -/
@[expose, simps] noncomputable def sgConnectExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgAgentLoop (mgCons (sgMsg3 sgUserTag (sw 0) (sgConnect (sw 1))) (sw 2)) (sw 3) (sw 4)
  body :=
    [ sgSendNet (mgMsg (sr 1) (sgIntro (sr 0) (sw 5))) (sr 4) (sw 6),
      sgInjectResp (sr 5) (sr 2) (sw 7),
      sgAgentLoop (sr 7) (sr 3) (sr 6) ]

/-- Clause 2 (`send_net` router, `main.tex:506, 527`): appends `Msg?` to the agent's network output
stream inside `outs(UserOut, NetOut, Friends)`. -/
@[expose, simps] noncomputable def sgSendNetClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgSendNet (sw 0) (sgOuts (sr 1) (mgCons (sr 0) (sr 2)) (sw 3))
    (sgOuts (sw 1) (sw 2) (sr 3))
  body := []

/-- Clause 3 (`new_channel`, `main.tex:513`). -/
@[expose] noncomputable def sgNewChannelExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgNewChannel (mgCh (sr 0) (sw 1)) (mgCh (sr 1) (sw 0))
  body := []

/-- Clause 4 (`send`, `main.tex:517`). -/
@[expose] noncomputable def sgSendChExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgSendCh (sw 0) (mgCh (sw 1) (mgCons (sr 0) (sr 2))) (mgCh (sr 1) (sw 2))
  body := []

/-- Clause 5 (`receive`, `main.tex:518`). -/
@[expose] noncomputable def sgReceiveChExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgReceiveCh (sr 0) (mgCh (mgCons (sw 0) (sw 1)) (sr 2)) (mgCh (sr 1) (sw 2))
  body := []

/-- Clause 6 (incoming `intro`, `main.tex:533-536`). -/
@[expose] noncomputable def sgIntroExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgAgentLoop (sw 0) (mgCons (mgMsg (sw 1) (sgIntro (sw 2) (sr 3))) (sw 4)) (sw 5)
  body :=
    [ sgSendUser (sgMsg3 (sr 1) sgUserTag (sgBefriend (sr 2) (sw 3))) (sr 5) (sw 6),
      sgAgentLoop (sr 0) (sr 4) (sr 6) ]

/-- Clause 7 (`decision`, `main.tex:540-544`). -/
@[expose] noncomputable def sgDecisionExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgAgentLoop
    (mgCons (sgMsg3 sgUserTag (sw 0) (sgDecision (sw 1) (sw 2) (sgResponse (sr 3)))) (sw 4))
    (sw 5) (sw 6)
  body :=
    [ sgBindResponse (sr 0) (sr 1) (sr 2) (sw 3) (sr 6) (sw 7) (sr 5) (sw 8),
      sgAgentLoop (sr 4) (sr 8) (sr 7) ]

/-- Clause 8 (`introduce`, `main.tex:553-558`). -/
@[expose] noncomputable def sgIntroduceExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgAgentLoop
    (mgCons (sgMsg3 sgUserTag (sw 0) (sgIntroduce (sw 1) (sw 2))) (sw 3)) (sw 4) (sw 5)
  body :=
    [ sgNewChannel (sw 6) (sw 7),
      sgSendFriend (sr 1) (sgMsg3 (sr 0) sgAgentTag (sr 7)) (sr 5) (sw 8),
      sgSendFriend (sr 2) (sr 6) (sr 8) (sw 9),
      sgAgentLoop (sr 3) (sr 4) (sr 9) ]

/-- Clause 9 (`send_text`, `main.tex:565-568`). -/
@[expose] noncomputable def sgSendTextExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgAgentLoop (mgCons (sgMsg3 sgUserTag (sw 0) (sgText (sw 1))) (sw 2)) (sw 3) (sw 4)
  body :=
    [ sgSendFriend (sr 0) (sr 1) (sr 4) (sw 5),
      sgAgentLoop (sr 2) (sr 3) (sr 5) ]

/-- Clause 10 (incoming `text`, `main.tex:572-575`). -/
@[expose] noncomputable def sgRecvTextExecClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgAgentLoop (sw 0) (mgCons (mgMsg (sw 1) (sgText (sw 2))) (sw 3)) (sw 4)
  body :=
    [ sgSendUser (sgMsg3 sgAgentTag sgUserTag (sgReceived (sr 1) (sr 2))) (sr 4) (sw 5),
      sgAgentLoop (sr 0) (sr 3) (sr 5) ]

/-- Clause 11 (`send_user` router, `main.tex:506`). -/
@[expose] noncomputable def sgSendUserClause [Nonempty Ag] :
    Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ)) where
  head := sgSendUser (sw 0) (sgOuts (mgCons (sr 0) (sr 1)) (sr 2) (sw 3))
    (sgOuts (sw 1) (sw 2) (sr 3))
  body := []

private noncomputable def sgMapVar [Nonempty Ag] :
    GLPVar ℕ → GLPVar (AgentVar Ag ℕ)
  | .writer k => .writer (sgVar k)
  | .reader k => .reader (sgVar k)

private theorem sgMapVar_injective [Nonempty Ag] :
    Function.Injective (sgMapVar (Ag := Ag)) := by
  intro a b h
  cases a <;> cases b <;> simp only [sgMapVar, GLPVar.writer.injEq, GLPVar.reader.injEq,
    reduceCtorEq] at h
  · exact congrArg GLPVar.writer (sgVar_injective h)
  · exact congrArg GLPVar.reader (sgVar_injective h)

private theorem sg_srsw_of_nat_list [Nonempty Ag]
    {c : Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ))}
    (l : List (GLPVar ℕ)) (hvars : c.vars = l.map (sgMapVar (Ag := Ag)))
    (hnd : (l.map glpNatCode).Nodup)
    (hpair : ∀ p ∈ l.map glpNatCode, (!p.1, p.2) ∈ l.map glpNatCode) :
    c.SatisfiesSRSW := by
  rw [Clause.satisfiesSRSW_iff]
  refine ⟨?_, ?_⟩
  · rw [Clause.satisfiesSO_iff, hvars]
    exact (glpNat_nodup_of_code hnd).map sgMapVar_injective
  · have hp := glpNat_paired_of_code hpair
    intro v
    rw [hvars]
    constructor
    · intro hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      refine List.mem_map.mpr ⟨u.pair, (hp u).mp hu, ?_⟩
      cases u <;> rfl
    · intro hv
      rcases List.mem_map.mp hv with ⟨u, hu, hEq⟩
      refine List.mem_map.mpr ⟨u.pair, (hp u).mp hu, ?_⟩
      cases v <;> cases u <;>
        simp only [sgMapVar, GLPVar.pair_writer, GLPVar.pair_reader] at hEq ⊢ <;>
        cases hEq <;> rfl

/-- Executable pure-SRSW GLP program for the Section 4 Grassroots Social Graph. -/
@[expose, simps] noncomputable def socialGraphProgram [Nonempty Ag] :
    GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) where
  clauses :=
    [ sgBootClause, sgConnectExecClause, sgSendNetClause,
      sgNewChannelExecClause, sgSendChExecClause, sgReceiveChExecClause,
      sgIntroExecClause, sgDecisionExecClause, sgIntroduceExecClause,
      sgSendTextExecClause, sgRecvTextExecClause, sgSendUserClause ]
  srsw := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine sg_srsw_of_nat_list
        [.writer 0, .reader 1, .writer 2, .reader 3,
         .reader 0, .reader 2, .writer 1, .writer 3] ?_ (by decide) (by decide)
      simp [sgBootClause, atomVars_mgAgent, termVars_mgCh,
        atomVars_sgAgentLoop, termVars_sgOuts, termVars_mgNil, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4,
         .reader 1, .reader 0, .writer 5, .reader 4, .writer 6,
         .reader 5, .reader 2, .writer 7,
         .reader 7, .reader 3, .reader 6] ?_ (by decide) (by decide)
      simp [sgConnectExecClause, atomVars_sgAgentLoop,
        atomVars_sgSendNet, atomVars_sgInjectResp, termVars_mgCons, termVars_sgMsg3,
        termVars_sgUserTag, termVars_sgConnect, termVars_mgMsg, termVars_sgIntro,
        termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .reader 1, .reader 0, .reader 2, .writer 3,
         .writer 1, .writer 2, .reader 3] ?_ (by decide) (by decide)
      simp [sgSendNetClause, atomVars_sgSendNet, termVars_sgOuts,
        termVars_mgCons, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.reader 0, .writer 1, .reader 1, .writer 0] ?_ (by decide) (by decide)
      simp [sgNewChannelExecClause, atomVars_sgNewChannel,
        termVars_mgCh, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .reader 0, .reader 2, .reader 1, .writer 2]
        ?_ (by decide) (by decide)
      simp [sgSendChExecClause, atomVars_sgSendCh, termVars_mgCh,
        termVars_mgCons, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.reader 0, .writer 0, .writer 1, .reader 2, .reader 1, .writer 2]
        ?_ (by decide) (by decide)
      simp [sgReceiveChExecClause, atomVars_sgReceiveCh, termVars_mgCh,
        termVars_mgCons, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .writer 2, .reader 3, .writer 4, .writer 5,
         .reader 1, .reader 2, .writer 3, .reader 5, .writer 6,
         .reader 0, .reader 4, .reader 6] ?_ (by decide) (by decide)
      simp [sgIntroExecClause, atomVars_sgAgentLoop, atomVars_sgSendUser,
        termVars_mgCons, termVars_mgMsg, termVars_sgIntro, termVars_sgMsg3, termVars_sgUserTag,
        termVars_sgBefriend, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .writer 2, .reader 3, .writer 4, .writer 5, .writer 6,
         .reader 0, .reader 1, .reader 2, .writer 3, .reader 6, .writer 7, .reader 5, .writer 8,
         .reader 4, .reader 8, .reader 7] ?_ (by decide) (by decide)
      simp [sgDecisionExecClause, atomVars_sgAgentLoop,
        atomVars_sgBindResponse, termVars_mgCons, termVars_sgMsg3, termVars_sgUserTag,
        termVars_sgDecision, termVars_sgResponse, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4, .writer 5,
         .writer 6, .writer 7,
         .reader 1, .reader 0, .reader 7, .reader 5, .writer 8,
         .reader 2, .reader 6, .reader 8, .writer 9,
         .reader 3, .reader 4, .reader 9] ?_ (by decide) (by decide)
      simp [sgIntroduceExecClause, atomVars_sgAgentLoop,
        atomVars_sgNewChannel, atomVars_sgSendFriend, termVars_mgCons, termVars_sgMsg3,
        termVars_sgUserTag, termVars_sgAgentTag, termVars_sgIntroduce, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4,
         .reader 0, .reader 1, .reader 4, .writer 5,
         .reader 2, .reader 3, .reader 5] ?_ (by decide) (by decide)
      simp [sgSendTextExecClause, atomVars_sgAgentLoop,
        atomVars_sgSendFriend, termVars_mgCons, termVars_sgMsg3, termVars_sgUserTag,
        termVars_sgText, termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .writer 1, .writer 2, .writer 3, .writer 4,
         .reader 1, .reader 2, .reader 4, .writer 5,
         .reader 0, .reader 3, .reader 5] ?_ (by decide) (by decide)
      simp [sgRecvTextExecClause, atomVars_sgAgentLoop,
        atomVars_sgSendUser, termVars_mgCons, termVars_mgMsg, termVars_sgText,
        termVars_sgMsg3, termVars_sgAgentTag, termVars_sgUserTag, termVars_sgReceived,
        termVars_var, sgMapVar]
    · refine sg_srsw_of_nat_list
        [.writer 0, .reader 0, .reader 1, .reader 2, .writer 3,
         .writer 1, .writer 2, .reader 3] ?_ (by decide) (by decide)
      simp [sgSendUserClause, atomVars_sgSendUser, termVars_sgOuts,
        termVars_mgCons, termVars_var, sgMapVar]

/-- The grassroots social graph program is agent-agnostic (contains zero `agentId` constants). -/
theorem socialGraphProgram_agentAgnostic [Nonempty Ag] :
    AgentAgnosticProgram (socialGraphProgram (Ag := Ag) :
      GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ)) := by
  rw [agentAgnosticProgram_iff]
  intro c hc
  simp only [socialGraphProgram, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

end ExecutableSocialGraph

end Papers.arxiv_2607_21189
