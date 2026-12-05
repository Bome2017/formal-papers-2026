module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Dilho Alves, João Carlos Alves
   Barata, "The Contextual Modal Logic of a Wigner's Friend Generalization", arXiv:2603.29028
   (v1), https://arxiv.org/abs/2603.29028v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29028.EpistemicKripke
public import Papers.arxiv_2603_29028.QuantumProtocol

/-!
# Frauchiger–Renner No-Go Theorem and Epistemic Deduction Chain

This module formalizes Section IV ("Frauchinger-Renner No-Go Result",
`ArticleQuantumContextualLogic.tex`, lines 242–436, Theorem IV.1 and Equations 8–41) of
Felipe Dilho Alves and João Carlos Alves Barata, *The Contextual Modal Logic of a Wigner's Friend
Generalization* (`arXiv:2603.29028v1`):

- **Agents and propositions (`FRAgent`, `TimedFRAgent`, `FRAtom`)**: the four experimental agents
  $F_1, F_2, W_1, W_2$, their time-stamped epistemic views $F_1^{t=0,1,2}$, $F_1^{t=1}$,
  $F_1^{t<3}$, $F_1^{t=4}$, $F_2^{t=1}$, $F_2^{t=1,2}$, $F_2^{t=2}$, $F_2^{t<3}$, $W_1^{t=2}$,
  $W_1^{t=2,3}$, $W_1^{t=3}$, $W_1^{t\ge 2}$, $W_1^{t<4}$, $W_2^{t=3}$, $W_2^{t=4}$, and the four
  protocol propositions $S_1 = \psi$, $S_2 = \psi$, $P_\chi L_1 \neq 0$, and $P_\chi L_2 = 0$
  (with $P_\chi L_2 \neq 0$ represented as $\neg(P_\chi L_2 = 0)$).
- **Trust hierarchy (Eq. 8, line 278)**:
  $F_1^{t=4} \trusts W_2^{t=3} \trusts W_1^{t\ge 2} \trusts F_2^{t=2} \trusts F_1^{t=0,1,2}$
  together with self-trust (`SatisfiesFRTrustHierarchy`).
- **Pre-experiment protocol deductions and higher-order communications (Eqs. 9–22, lines 284–337)**:
  `prop1Formula` (`\label{prop1}`, Eq. 9), `prop2Formula` (`\label{prop2}`, Eq. 10),
  `prop8Formula` (`\label{prop8}`, Eq. 13), and their higher-order communicated forms Eqs.
  (14)–(22), derived via the knowledge generalization axiom (Definition III.3).
- **Step-by-step modal reduction to `\label{krabre}` (Eqs. 23–27, lines 339–359)**:
  `valid_eq23`, `valid_eq24` (via $F_2 \trusts F_1$), `valid_eq25` (via distribution for $F_2$),
  `valid_firstoner` (`\label{firstoner}`, Eq. 26), and `valid_krabre` (`\label{krabre}`, Eq. 27,
  via $W_1 \trusts F_2$ and distribution for $W_1$).
- **Halting scenario deduction and Theorem IV.1 (Eqs. 28–35, lines 246–248 and 361–402)**:
  `forces_eq31`, `forces_eq32`, `forces_w2_trust_w1` (unnumbered `align*`, line 384, via
  $W_2 \trusts W_1$), `forces_eq33` (via distribution), `forces_eq34` (via $W_2 \trusts W_2$),
  `frauchiger_renner_w2_contradiction` (Eq. 35, via condition **(S)**), and **Theorem IV.1**
  (`frauchiger_renner_nogo`).
- **All-agents contradiction (Eqs. 36–41, lines 403–436)**:
  `forces_prop21` (`\label{prop21}`, Eqs. 36–37 for $F_1$), `forces_eq38` (Eq. 38) and
  `forces_prop22` (`\label{prop22}`, Eq. 39 for $F_2$), `valid_w1_imp_w2` (Eq. 40) and
  `forces_prop23` (`\label{prop23}`, Eq. 41 for $W_1$), and
  `agent_global_contradiction` / `all_agents_global_contradiction` (line 435).
-/

public section

namespace Papers.arxiv_2603_29028

open MultiModal

universe w

/-! ### Agents, Time-Stamped Agent Views, and Protocol Atomic Propositions -/

/-- The four measuring agents in the Frauchiger–Renner Gedankenexperiment
(Section II, lines 95 and 140–150):
internal friends $F_1, F_2$ and external Wigner observers $W_1, W_2$. -/
inductive FRAgent : Type
  /-- Experimenter $F_1$ inside laboratory $L_1$. -/
  | F1 : FRAgent
  /-- Experimenter $F_2$ inside laboratory $L_2$. -/
  | F2 : FRAgent
  /-- External observer $W_1$ measuring laboratory $L_1$. -/
  | W1 : FRAgent
  /-- External observer $W_2$ measuring laboratory $L_2$. -/
  | W2 : FRAgent
  deriving DecidableEq, Repr

instance instFintypeFRAgent : Fintype FRAgent where
  elems := {.F1, .F2, .W1, .W2}
  complete x := by cases x <;> decide

/-- The time-stamped agent views appearing in Equations (8)–(41) of Section IV
(`ArticleQuantumContextualLogic.tex`, lines 270–435). -/
inductive TimedFRAgent : Type
  /-- $F_1^{t=0,1,2}$ (Eqs. 8, 10, 15, 19, 21, 23, 24). -/
  | F1_t012 : TimedFRAgent
  /-- $F_1^{t=1}$ (Eqs. 9, 14, 17, 18, 22, 23, 24, 36). -/
  | F1_t1 : TimedFRAgent
  /-- $F_1^{t<3}$ (Eqs. 9, 14, 17, 18, 22, 23, 36, 37, 38). -/
  | F1_tLt3 : TimedFRAgent
  /-- $F_1^{t=4}$ (Eq. 8 and line 435). -/
  | F1_t4 : TimedFRAgent
  /-- $F_2^{t=1}$ (Eqs. 10, 15, 19, 21, 23–26). -/
  | F2_t1 : TimedFRAgent
  /-- $F_2^{t=1,2}$ (Eqs. 13, 16, 20, 26). -/
  | F2_t12 : TimedFRAgent
  /-- $F_2^{t=2}$ (Eqs. 8, 14, 17, 18, 22–26, 38, 39). -/
  | F2_t2 : TimedFRAgent
  /-- $F_2^{t<3}$ (Eqs. 10, 15, 19, 21). -/
  | F2_tLt3 : TimedFRAgent
  /-- $W_1^{t=2}$ (Eqs. 28, 32, unnumbered line 384). -/
  | W1_t2 : TimedFRAgent
  /-- $W_1^{t=2,3}$ (Eqs. 28, 30, 31). -/
  | W1_t23 : TimedFRAgent
  /-- $W_1^{t=3}$ (Eqs. 13, 15, 17–27, 32, 40, 41). -/
  | W1_t3 : TimedFRAgent
  /-- $W_1^{t\ge 2}$ (Eq. 8). -/
  | W1_tGe2 : TimedFRAgent
  /-- $W_1^{t<4}$ (Eqs. 13, 16, 20). -/
  | W1_tLt4 : TimedFRAgent
  /-- $W_2^{t=3}$ (Eqs. 8, 28, 30–35). -/
  | W2_t3 : TimedFRAgent
  /-- $W_2^{t=4}$ (Eqs. 9, 14, 16–27, 32–33, 36–41). -/
  | W2_t4 : TimedFRAgent
  deriving DecidableEq, Repr

/-- Underlying physical agent $A \in \{F_1, F_2, W_1, W_2\}$ of a time-stamped agent view. -/
def TimedFRAgent.agent : TimedFRAgent → FRAgent
  | .F1_t012 | .F1_t1 | .F1_tLt3 | .F1_t4 => .F1
  | .F2_t1 | .F2_t12 | .F2_t2 | .F2_tLt3 => .F2
  | .W1_t2 | .W1_t23 | .W1_t3 | .W1_tGe2 | .W1_tLt4 => .W1
  | .W2_t3 | .W2_t4 => .W2

/-- The atomic measurement propositions of the Frauchiger–Renner Gedankenexperiment
(Section IV, lines 284–401):
- `s1EqPsi`: "$S_1 = \psi$" ($F_1$ measures outcome $\psi$ on $S_1$),
- `s2EqPsi`: "$S_2 = \psi$" ($F_2$ measures outcome $\psi$ on $S_2$),
- `pChiL1NeZero`: "$P_\chi L_1 \neq 0$" ($W_1$ obtains a non-null outcome under $P_\chi$ on $L_1$),
- `pChiL2EqZero`: "$P_\chi L_2 = 0$" ($W_2$ obtains a null outcome under $P_\chi$ on $L_2$), so
  that "$P_\chi L_2 \neq 0$" is the negation `(Formula.var .pChiL2EqZero).neg`. -/
inductive FRAtom : Type
  /-- Atomic proposition "$S_1 = \psi$". -/
  | s1EqPsi : FRAtom
  /-- Atomic proposition "$S_2 = \psi$". -/
  | s2EqPsi : FRAtom
  /-- Atomic proposition "$P_\chi L_1 \neq 0$". -/
  | pChiL1NeZero : FRAtom
  /-- Atomic proposition "$P_\chi L_2 = 0$". -/
  | pChiL2EqZero : FRAtom
  deriving DecidableEq, Repr

/-- Formula abbreviation for "$S_1 = \psi$". -/
abbrev atomS1Psi {Agent : Type*} : Formula Agent FRAtom := .var .s1EqPsi

/-- Formula abbreviation for "$S_2 = \psi$". -/
abbrev atomS2Psi {Agent : Type*} : Formula Agent FRAtom := .var .s2EqPsi

/-- Formula abbreviation for "$P_\chi L_1 \neq 0$". -/
abbrev atomPChiL1NeZero {Agent : Type*} : Formula Agent FRAtom := .var .pChiL1NeZero

/-- Formula abbreviation for "$P_\chi L_2 = 0$". -/
abbrev atomPChiL2EqZero {Agent : Type*} : Formula Agent FRAtom := .var .pChiL2EqZero

/-- Formula abbreviation for "$P_\chi L_2 \neq 0$", i.e., $\neg (P_\chi L_2 = 0)$
(matching Condition **(S)** in Eq. 7, lines 256–260, and Eqs. 34–35, lines 396–401). -/
abbrev formPChiL2NeZero {Agent : Type*} : Formula Agent FRAtom :=
  (atomPChiL2EqZero : Formula Agent FRAtom).neg

/-! ### Trust Hierarchy (Eq. 8, lines 270–279) -/

/-- **Equation (8) (Trust hierarchy `\label{hie}`, Section IV, lines 270–279 and 394, 435)**:
$$F_1^{t=4} \trusts W_2^{t=3} \trusts W_1^{t\ge 2} \trusts F_2^{t=2} \trusts F_1^{t=0,1,2},$$
together with trivial self-trust $A \trusts A$ of each agent across time steps. -/
structure SatisfiesFRTrustHierarchy
    (M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom) : Prop where
  /-- $F_1^{t=4} \trusts W_2^{t=3}$ (line 270, Eq. 8). -/
  f1_trusts_w2 : M.Trusts .F1 .W2
  /-- $W_2^{t=3} \trusts W_1^{t\ge 2}$ (line 270, Eq. 8). -/
  w2_trusts_w1 : M.Trusts .W2 .W1
  /-- $W_1^{t\ge 2} \trusts F_2^{t=2}$ (line 272, Eq. 8). -/
  w1_trusts_f2 : M.Trusts .W1 .F2
  /-- $F_2^{t=2} \trusts F_1^{t=0,1,2}$ (line 274, Eq. 8). -/
  f2_trusts_f1 : M.Trusts .F2 .F1
  /-- Trivial self-trust $A \trusts A$ of each agent (lines 394 and 435). -/
  trusts_self : ∀ A : FRAgent, M.Trusts A A

/-! ### Pre-Experiment Protocol Deductions (Eqs. 9, 10, 13) and Communications (Eqs. 14–22) -/

/-- Inner implication $\mathscr{K}_{F_1}(S_1 = \psi) \Rightarrow \mathscr{K}_{W_2}(P_\chi L_2 = 0)$
of Eq. (9) (`\label{prop1}`, line 285). -/
def prop1Core : Formula FRAgent FRAtom :=
  (knows .F1 atomS1Psi).imp (knows .W2 atomPChiL2EqZero)

/-- **Equation (9) (`\label{prop1}`, Section IV, line 285)**:
$\mathscr{K}_{F_1^{t<3}}\bigl[\mathscr{K}_{F_1^{t=1}}(S_1 = \psi) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]$. -/
def prop1Formula : Formula FRAgent FRAtom :=
  knows .F1 prop1Core

/-- Inner implication $\mathscr{K}_{F_2}(S_2 = \psi) \Rightarrow \mathscr{K}_{F_1}(S_1 = \psi)$
of Eq. (10) (`\label{prop2}`, line 290). -/
def prop2Core : Formula FRAgent FRAtom :=
  (knows .F2 atomS2Psi).imp (knows .F1 atomS1Psi)

/-- **Equation (10) (`\label{prop2}`, Section IV, line 290)**:
$\mathscr{K}_{F_2^{t<3}}\bigl[\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow
\mathscr{K}_{F_1^{t=0,1,2}}(S_1 = \psi)\bigr]$. -/
def prop2Formula : Formula FRAgent FRAtom :=
  knows .F2 prop2Core

/-- Inner implication $\mathscr{K}_{W_1}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{F_2}(S_2 = \psi)$ of Eq. (13) (`\label{prop8}`, line 302). -/
def prop8Core : Formula FRAgent FRAtom :=
  (knows .W1 atomPChiL1NeZero).imp (knows .F2 atomS2Psi)

/-- **Equation (13) (`\label{prop8}`, Section IV, line 302)**:
$\mathscr{K}_{W_1^{t<4}}\bigl[\mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{F_2^{t=1,2}}(S_2 = \psi)\bigr]$. -/
def prop8Formula : Formula FRAgent FRAtom :=
  knows .W1 prop8Core

/-- **Equation (14) (`\label{prop3}`, Section IV, line 307)**:
$\Vdash \mathscr{K}_{F_2^{t=2}}\mathscr{K}_{F_1^{t<3}}\bigl[\mathscr{K}_{F_1^{t=1}}(S_1 = \psi)
\Rightarrow \mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]$, derived from Eq. (9) by the knowledge
generalization axiom (Definition III.3). -/
theorem valid_prop3_of_prop1 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h1 : M.Valid prop1Formula) :
    M.Valid (knows .F2 prop1Formula) :=
  M.knowledge_generalization_axiom h1 .F2

/-- **Equation (15) (`\label{prop9}`, Section IV, line 310)**:
$\Vdash \mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t<3}}\bigl[\mathscr{K}_{F_2^{t=1}}(S_2 = \psi)
\Rightarrow \mathscr{K}_{F_1^{t=0,1,2}}(S_1 = \psi)\bigr]$, derived from Eq. (10) by the knowledge
generalization axiom (Definition III.3). -/
theorem valid_prop9_of_prop2 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h2 : M.Valid prop2Formula) :
    M.Valid (knows .W1 prop2Formula) :=
  M.knowledge_generalization_axiom h2 .W1

/-- **Equations (16) and (20) (`\label{prop5}`, Section IV, lines 313 and 330)**:
$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t<4}}\bigl[\mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq
0) \Rightarrow \mathscr{K}_{F_2^{t=1,2}}(S_2 = \psi)\bigr]$, derived from Eq. (13) by the knowledge
generalization axiom (Definition III.3). -/
theorem valid_prop5_of_prop8 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h8 : M.Valid prop8Formula) :
    M.Valid (knows .W2 prop8Formula) :=
  M.knowledge_generalization_axiom h8 .W2

/-- **Equation (17) (`\label{prop10}`, Section IV, line 319)**:
$\Vdash \mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t=2}}\mathscr{K}_{F_1^{t<3}}\bigl[
\mathscr{K}_{F_1^{t=1}}(S_1 = \psi) \Rightarrow \mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]$,
derived from Eq. (14) by the knowledge generalization axiom. -/
theorem valid_prop10_of_prop1 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h1 : M.Valid prop1Formula) :
    M.Valid (knows .W1 (knows .F2 prop1Formula)) :=
  M.knowledge_generalization_axiom (valid_prop3_of_prop1 h1) .W1

/-- **Equations (19) and (21) (`\label{prop6}`, Section IV, lines 325 and 333)**:
$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t<3}}\bigl[
\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow \mathscr{K}_{F_1^{t=0,1,2}}(S_1 = \psi)\bigr]$,
derived from Eq. (15) by the knowledge generalization axiom. -/
theorem valid_prop6_of_prop2 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h2 : M.Valid prop2Formula) :
    M.Valid (knows .W2 (knows .W1 prop2Formula)) :=
  M.knowledge_generalization_axiom (valid_prop9_of_prop2 h2) .W2

/-- **Equations (18) and (22) (`\label{prop7}`, Section IV, lines 322 and 336)**:
$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t=2}}
\mathscr{K}_{F_1^{t<3}}\bigl[\mathscr{K}_{F_1^{t=1}}(S_1 = \psi) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]$, derived from Eq. (17) by the knowledge
generalization axiom. -/
theorem valid_prop7_of_prop1 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h1 : M.Valid prop1Formula) :
    M.Valid (knows .W2 (knows .W1 (knows .F2 prop1Formula))) :=
  M.knowledge_generalization_axiom (valid_prop10_of_prop1 h1) .W2

/-! ### Step-by-Step Reduction to `\label{krabre}` (Equations 23–27, lines 339–359) -/

/-- **Equation (23) (Combining `\label{prop6}` and `\label{prop7}`, Section IV, lines 341–343)**:
$$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t=2}}\Bigl[
\bigl[\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow \mathscr{K}_{F_1^{t=0,1,2}}(S_1 = \psi)\bigr]
\wedge \mathscr{K}_{F_1^{t<3}}\bigl[\mathscr{K}_{F_1^{t=1}}(S_1 = \psi) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]\Bigr].$$ -/
theorem valid_eq23 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) :
    M.Valid (knows .W2 (knows .W1 (knows .F2 (prop2Core.and prop1Formula)))) := by
  intro s t hst u htu v huv
  exact ⟨valid_prop6_of_prop2 h2 s t hst u htu v huv,
    valid_prop7_of_prop1 h1 s t hst u htu v huv⟩

/-- **Equation (24) (Applying $F_2^{t=2} \trusts F_1^{t=0,1,2}$, Section IV, lines 344–347)**:
$$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t=2}}\Bigl[
\bigl[\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow \mathscr{K}_{F_1^{t=0,1,2}}(S_1 = \psi)\bigr]
\wedge \bigl[\mathscr{K}_{F_1^{t=1}}(S_1 = \psi) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]\Bigr].$$ -/
theorem valid_eq24 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (htrust : M.Trusts .F2 .F1)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) :
    M.Valid (knows .W2 (knows .W1 (knows .F2 (prop2Core.and prop1Core)))) := by
  intro s t hst u htu
  have h6 := valid_prop6_of_prop2 h2 s t hst u htu
  have h7 := htrust u prop1Core (valid_prop7_of_prop1 h1 s t hst u htu)
  exact fun v huv ↦ ⟨h6 v huv, h7 v huv⟩

/-- **Equation (25) (Applying the distribution axiom for $F_2$, Section IV, lines 348–351)**:
$$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\mathscr{K}_{F_2^{t=2}}\bigl[
\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow \mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr].$$ -/
theorem valid_eq25 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (htrust : M.Trusts .F2 .F1)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) :
    M.Valid (knows .W2 (knows .W1 (knows .F2
      ((knows .F2 atomS2Psi).imp (knows .W2 atomPChiL2EqZero))))) := by
  intro s t hst u htu
  exact M.forces_knows_imp_trans u .F2 (knows .F2 atomS2Psi) (knows .F1 atomS1Psi)
    (knows .W2 atomPChiL2EqZero) (valid_eq24 htrust h1 h2 s t hst u htu)

/-- **Equation (26) (`\label{firstoner}`, Combining `\label{prop5}` with Eq. 25, Section IV,
lines 352–355)**:
$$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\Bigl[
\bigl[\mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{F_2^{t=1,2}}(S_2 = \psi)\bigr]
\wedge \mathscr{K}_{F_2^{t=2}}\bigl[\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]\Bigr].$$ -/
theorem valid_firstoner {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (htrust : M.Trusts .F2 .F1)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula) :
    M.Valid (knows .W2 (knows .W1 (prop8Core.and
      (knows .F2 ((knows .F2 atomS2Psi).imp (knows .W2 atomPChiL2EqZero)))))) := by
  intro s t hst u htu
  exact ⟨valid_prop5_of_prop8 h8 s t hst u htu,
    valid_eq25 htrust h1 h2 s t hst u htu⟩

/-- **Equation (27) (`\label{krabre}`, Applying $W_1^{t\ge 2} \trusts F_2^{t=2}$ and the
distribution axiom for $W_1$, Section IV, lines 356–359)**:
$$\Vdash \mathscr{K}_{W_2^{t=4}}\mathscr{K}_{W_1^{t=3}}\bigl[
\mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr].$$ -/
theorem valid_krabre {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula) :
    M.Valid (knows .W2 (knows .W1
      ((knows .W1 atomPChiL1NeZero).imp (knows .W2 atomPChiL2EqZero)))) := by
  intro s t hst
  have h5 := valid_prop5_of_prop8 h8 s t hst
  have h25 := hW1F2 t ((knows FRAgent.F2 atomS2Psi).imp (knows FRAgent.W2 atomPChiL2EqZero))
    (valid_eq25 hF2F1 h1 h2 s t hst)
  have hcomb : M.Forces t (knows .W1 (prop8Core.and
      ((knows .F2 atomS2Psi).imp (knows .W2 atomPChiL2EqZero)))) :=
    fun u htu ↦ ⟨h5 u htu, h25 u htu⟩
  exact M.forces_knows_imp_trans t .W1 (knows .W1 atomPChiL1NeZero) (knows .F2 atomS2Psi)
    (knows .W2 atomPChiL2EqZero) hcomb

/-! ### Halting Scenario Deduction and Theorem IV.1 (Equations 28–35, lines 361–402) -/

/-- **Equation (31) (Section IV, lines 373–376)**:
in the halting scenario $s \in \Sigma$ where
$s \Vdash \mathscr{K}_{W_1}(P_\chi L_1 \neq 0) \wedge \mathscr{K}_{W_2}(P_\chi L_2 \neq 0)$
(Eq. 30, line 371), since $W_1$ publicly communicates his outcome to $W_2$ (Eq. 28, line 362) and
$W_2$ introspects on his own outcome (Definition III.4), $W_2$ knows both outcomes at $t = 3$:
$$s \Vdash \mathscr{K}_{W_2^{t=3}}\bigl[\mathscr{K}_{W_1^{t=2,3}}(P_\chi L_1 \neq 0) \wedge
\mathscr{K}_{W_2^{t=3}}(P_\chi L_2 \neq 0)\bigr].$$ -/
theorem forces_eq31 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    {s : M.State}
    (hs : M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows .W2 ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) := by
  have h1 := hannW1 s hs.1
  have h2 := hposW2 s formPChiL2NeZero hs.2
  exact fun t hst ↦ ⟨h1 t hst, h2 t hst⟩

/-- **Equation (32) (Combining Eq. 31 with `\label{krabre}`, Section IV, lines 377–381)**:
$$s \Vdash \mathscr{K}_{W_2^{t=3}}\Bigl[\bigl[\mathscr{K}_{W_1^{t=2}}(P_\chi L_1 \neq 0) \wedge
\mathscr{K}_{W_2^{t=3}}(P_\chi L_2 \neq 0)\bigr] \wedge \mathscr{K}_{W_1^{t=3}}\bigl[
\mathscr{K}_{W_1^{t=2}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]\Bigr].$$ -/
theorem forces_eq32 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    {s : M.State}
    (hs : M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows .W2
      (((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero)).and
        (knows .W1 ((knows .W1 atomPChiL1NeZero).imp (knows .W2 atomPChiL2EqZero))))) := by
  have h31 := forces_eq31 hposW2 hannW1 hs
  have hkr := valid_krabre hF2F1 hW1F2 h1 h2 h8 s
  exact fun t hst ↦ ⟨h31 t hst, hkr t hst⟩

/-- **Unnumbered `align*` display (Applying $W_2^{t=3} \trusts W_1^{t=2}$, Section IV,
lines 382–386)**:
$$s \Vdash \mathscr{K}_{W_2^{t=3}}\Bigl[\bigl[\mathscr{K}_{W_2^{t=3}}(P_\chi L_2 \neq 0) \wedge
\mathscr{K}_{W_1^{t=2}}(P_\chi L_1 \neq 0)\bigr] \wedge \bigl[
\mathscr{K}_{W_1^{t=2}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]\Bigr].$$ -/
theorem forces_w2_trust_w1 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2) (hW2W1 : M.Trusts .W2 .W1)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    {s : M.State}
    (hs : M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows .W2
      (((knows .W2 formPChiL2NeZero).and (knows .W1 atomPChiL1NeZero)).and
        ((knows .W1 atomPChiL1NeZero).imp (knows .W2 atomPChiL2EqZero)))) := by
  have h31 := forces_eq31 hposW2 hannW1 hs
  have hkr := hW2W1 s ((knows FRAgent.W1 atomPChiL1NeZero).imp (knows FRAgent.W2 atomPChiL2EqZero))
    (valid_krabre hF2F1 hW1F2 h1 h2 h8 s)
  exact fun t hst ↦ ⟨⟨(h31 t hst).2, (h31 t hst).1⟩, hkr t hst⟩

/-- **Equation (33) (Applying the distribution axiom inside $\mathscr{K}_{W_2}$, Section IV,
lines 388–392)**:
$$s \Vdash \mathscr{K}_{W_2^{t=3}}\bigl[\mathscr{K}_{W_2^{t=3}}(P_\chi L_2 \neq 0) \wedge
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr].$$ -/
theorem forces_eq33 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2) (hW2W1 : M.Trusts .W2 .W1)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    {s : M.State}
    (hs : M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows .W2
      ((knows .W2 formPChiL2NeZero).and (knows .W2 atomPChiL2EqZero))) := by
  have hw2 := forces_w2_trust_w1 hF2F1 hW1F2 hW2W1 hposW2 hannW1 h1 h2 h8 hs
  intro t hst
  have ht : M.Forces t
      (((knows .W2 formPChiL2NeZero).and (knows .W1 atomPChiL1NeZero)).and
        ((knows .W1 atomPChiL1NeZero).imp (knows .W2 atomPChiL2EqZero))) := hw2 t hst
  rw [M.forces_and, M.forces_and, M.forces_imp] at ht
  exact ⟨ht.1.1, ht.2 ht.1.2⟩

/-- **Equation (34) (Applying trivial self-trust $W_2^{t=3} \trusts W_2^{t=3}$, Section IV,
lines 394–397)**:
$$s \Vdash \mathscr{K}_{W_2^{t=3}}\bigl[(P_\chi L_2 \neq 0) \wedge (P_\chi L_2 = 0)\bigr].$$ -/
theorem forces_eq34 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2) (hW2W1 : M.Trusts .W2 .W1)
    (hW2W2 : M.Trusts .W2 .W2)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    {s : M.State}
    (hs : M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows .W2 (formPChiL2NeZero.and atomPChiL2EqZero)) := by
  have h33 := forces_eq33 hF2F1 hW1F2 hW2W1 hposW2 hannW1 h1 h2 h8 hs
  have hleft : M.Forces s (knows .W2 formPChiL2NeZero) :=
    hW2W2 s formPChiL2NeZero (fun t hst ↦ (h33 t hst).1)
  have hright : M.Forces s (knows .W2 atomPChiL2EqZero) :=
    hW2W2 s atomPChiL2EqZero (fun t hst ↦ (h33 t hst).2)
  exact fun t hst ↦ ⟨hleft t hst, hright t hst⟩

/-- **Equation (35) (Global contradiction from Condition (S), Section IV, lines 398–401)**:
in the halting scenario $s \in \Sigma$, condition **(S)** yields the explicit global contradiction
$\bigl(s \Vdash \mathscr{K}_{W_2^{t=3}}(P_\chi L_2 = 0)\bigr) \wedge
\neg \bigl(s \Vdash \mathscr{K}_{W_2^{t=3}}(P_\chi L_2 = 0)\bigr)$. -/
theorem frauchiger_renner_w2_contradiction
    {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (htrust : SatisfiesFRTrustHierarchy M)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hSW2 : M.SatisfiesUnivaluation .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    {s : M.State}
    (hs : M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows .W2 atomPChiL2EqZero) ∧ ¬ M.Forces s (knows .W2 atomPChiL2EqZero) := by
  have h34 := forces_eq34 htrust.f2_trusts_f1 htrust.w1_trusts_f2 htrust.w2_trusts_w1
    (htrust.trusts_self .W2) hposW2 hannW1 h1 h2 h8 hs
  exact hSW2.global_contradiction_of_neg_and s atomPChiL2EqZero h34

/-- **Theorem IV.1 (Frauchinger–Renner No-Go Theorem)** (`ArticleQuantumContextualLogic.tex`,
Section IV, lines 246–248 and 264–402):
any epistemic Kripke structure $M$ for the Frauchiger–Renner Gedankenexperiment that satisfies:
- **Born's rule (Q)**: validity of the zero-probability protocol deductions Eqs. (9), (10), (13)
  (`h1`, `h2`, `h8`) and existence of a state $s \in \Sigma$ realizing the halting outcome
  $\mathscr{K}_{W_1}(P_\chi L_1 \neq 0) \wedge \mathscr{K}_{W_2}(P_\chi L_2 \neq 0)$ of Born
  probability $1/12 > 0$ (`hex`, Eq. 30),
- **Consistency / Trust generalization (C)**: the non-contextual trust hierarchy of Eq. (8)
  (`htrust`), positive introspection (`hposW2`), and public communication of $W_1$'s outcome to
  $W_2$ (`hannW1`, Eq. 28), and
- **Univaluation (S)**: epistemic univaluation of measurement results (`hSW2`, Eq. 7),
leads to a logical contradiction (`False`). -/
theorem frauchiger_renner_nogo
    {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (htrust : SatisfiesFRTrustHierarchy M)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hSW2 : M.SatisfiesUnivaluation .W2)
    (hannW1 : ∀ s : M.State,
      M.Forces s (knows .W1 atomPChiL1NeZero) →
        M.Forces s (knows .W2 (knows .W1 atomPChiL1NeZero)))
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    (hex : ∃ s : M.State,
      M.Forces s ((knows .W1 atomPChiL1NeZero).and (knows .W2 formPChiL2NeZero))) :
    False := by
  obtain ⟨s, hs⟩ := hex
  have hc := frauchiger_renner_w2_contradiction htrust hposW2 hSW2 hannW1 h1 h2 h8 hs
  exact hc.2 hc.1

/-! ### All-Agents Contradiction (Equations 36–41, lines 403–436) -/

/-- **Equations (36)–(37) (`\label{prop21}`, Deduction of agent $F_1$, Section IV, lines 405–412)**:
in scenario $s \in \Sigma$ where $s \Vdash \mathscr{K}_{F_1^{t=1}}(S_1 = \psi)$, from Eq. (9),
positive introspection for $F_1$, and the distribution axiom, agent $F_1$ deduces
$$s \Vdash \mathscr{K}_{F_1^{t<3}}\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0).$$ -/
theorem forces_prop21 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hposF1 : M.SatisfiesPositiveIntrospection .F1)
    (h1 : M.Valid prop1Formula) {s : M.State}
    (hsF1 : M.Forces s (knows .F1 atomS1Psi)) :
    M.Forces s (knows .F1 (knows .W2 atomPChiL2EqZero)) := by
  have hkk : M.Forces s (knows .F1 (knows .F1 atomS1Psi)) := hposF1 s atomS1Psi hsF1
  exact M.distribution_axiom s .F1 (knows .F1 atomS1Psi) (knows .W2 atomPChiL2EqZero)
    ⟨hkk, h1 s⟩

/-- **Equation (38) (Intermediate deduction of agent $F_2$, Section IV, lines 414–418)**:
in scenario $s \in \Sigma$ where $s \Vdash \mathscr{K}_{F_2^{t=1}}(S_2 = \psi)$, from Eqs. (10)
and (14), positive introspection for $F_2$, and the
distribution axiom,
$$s \Vdash \mathscr{K}_{F_2^{t=2}}\mathscr{K}_{F_1^{t<3}}\bigl[
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]$$
(using positive introspection for $F_1$ or trust $F_2 \trusts F_1$). -/
theorem forces_eq38 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hposF1 : M.SatisfiesPositiveIntrospection .F1)
    (hposF2 : M.SatisfiesPositiveIntrospection .F2)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) {s : M.State}
    (hsF2 : M.Forces s (knows .F2 atomS2Psi)) :
    M.Forces s (knows .F2 (knows .F1 (knows .W2 atomPChiL2EqZero))) := by
  have hkk : M.Forces s (knows .F2 (knows .F2 atomS2Psi)) := hposF2 s atomS2Psi hsF2
  have hF2F1 : M.Forces s (knows .F2 (knows .F1 atomS1Psi)) :=
    M.distribution_axiom s .F2 (knows .F2 atomS2Psi) (knows .F1 atomS1Psi) ⟨hkk, h2 s⟩
  intro t hst
  exact forces_prop21 hposF1 h1 (hF2F1 t hst)

/-- **Equation (39) (`\label{prop22}`, Deduction of agent $F_2$, Section IV, lines 419–422)**:
applying the trust relation $F_2 \trusts F_1$ from the trust hierarchy to Eq. (38)
yields
$$s \Vdash \mathscr{K}_{F_2^{t=2}}\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0).$$ -/
theorem forces_prop22 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1)
    (hposF2 : M.SatisfiesPositiveIntrospection .F2)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) {s : M.State}
    (hsF2 : M.Forces s (knows .F2 atomS2Psi)) :
    M.Forces s (knows .F2 (knows .W2 atomPChiL2EqZero)) := by
  have hkk : M.Forces s (knows .F2 (knows .F2 atomS2Psi)) := hposF2 s atomS2Psi hsF2
  have hF2F1_psi : M.Forces s (knows .F2 (knows .F1 atomS1Psi)) :=
    M.distribution_axiom s .F2 (knows .F2 atomS2Psi) (knows .F1 atomS1Psi) ⟨hkk, h2 s⟩
  have h3 : M.Forces s (knows .F2 prop1Core) :=
    hF2F1 s prop1Core (valid_prop3_of_prop1 h1 s)
  exact M.distribution_axiom s .F2 (knows .F1 atomS1Psi) (knows .W2 atomPChiL2EqZero)
    ⟨hF2F1_psi, h3⟩

/-- **Equation (40) (Pre-experiment implication deduced by agent $W_1$, Section IV,
lines 424–428)**:
from Eqs. (13), (15), and (17), trust
$F_2 \trusts F_1$ and $W_1 \trusts F_2$, and the distribution axiom,
$$\Vdash \mathscr{K}_{W_1^{t=3}}\bigl[\mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr].$$ -/
theorem valid_w1_imp_w2 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula) :
    M.Valid (knows .W1 ((knows .W1 atomPChiL1NeZero).imp (knows .W2 atomPChiL2EqZero))) := by
  intro s
  have h9 : M.Forces s (knows .W1 (knows .F2 prop2Core)) := valid_prop9_of_prop2 h2 s
  have h10 : M.Forces s (knows .W1 (knows .F2 prop1Core)) :=
    fun t hst ↦ hF2F1 t prop1Core (valid_prop10_of_prop1 h1 s t hst)
  have hF2_imp : M.Forces s (knows .W1 (knows .F2
      ((knows .F2 atomS2Psi).imp (knows .W2 atomPChiL2EqZero)))) :=
    fun t hst ↦ M.forces_knows_imp_trans t .F2 (knows .F2 atomS2Psi) (knows .F1 atomS1Psi)
      (knows .W2 atomPChiL2EqZero) (fun u htu ↦ ⟨h9 t hst u htu, h10 t hst u htu⟩)
  have hW1_imp : M.Forces s (knows .W1
      ((knows .F2 atomS2Psi).imp (knows .W2 atomPChiL2EqZero))) :=
    hW1F2 s ((knows .F2 atomS2Psi).imp (knows .W2 atomPChiL2EqZero)) hF2_imp
  exact M.forces_knows_imp_trans s .W1 (knows .W1 atomPChiL1NeZero) (knows .F2 atomS2Psi)
    (knows .W2 atomPChiL2EqZero) (fun t hst ↦ ⟨h8 s t hst, hW1_imp t hst⟩)

/-- **Equation (41) (`\label{prop23}`, Deduction of agent $W_1$, Section IV, lines 429–433)**:
in scenario $s \in \Sigma$ where $s \Vdash \mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq 0)$, using
Eq. (40), positive introspection for $W_1$, and the distribution axiom,
$$s \Vdash \mathscr{K}_{W_1^{t=3}}\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0).$$ -/
theorem forces_prop23 {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (hF2F1 : M.Trusts .F2 .F1) (hW1F2 : M.Trusts .W1 .F2)
    (hposW1 : M.SatisfiesPositiveIntrospection .W1)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    {s : M.State} (hsW1 : M.Forces s (knows .W1 atomPChiL1NeZero)) :
    M.Forces s (knows .W1 (knows .W2 atomPChiL2EqZero)) := by
  have hkk : M.Forces s (knows .W1 (knows .W1 atomPChiL1NeZero)) :=
    hposW1 s atomPChiL1NeZero hsW1
  have h40 := valid_w1_imp_w2 hF2F1 hW1F2 h1 h2 h8 s
  exact M.distribution_axiom s .W1 (knows .W1 atomPChiL1NeZero) (knows .W2 atomPChiL2EqZero)
    ⟨hkk, h40⟩

/-- **Final paragraph of the proof of Theorem IV.1 (Section IV, line 435)**:
for any agent $A \in \{F_1, F_2, W_1, W_2\}$ who has deduced
$s \Vdash \mathscr{K}_A \mathscr{K}_{W_2}(P_\chi L_2 = 0)$ (via Eqs. 37, 39, or 41), when $W_2$
informs every agent at the end of Step $t = 3$ of his outcome $\mathscr{K}_{W_2}(P_\chi L_2 \neq 0)$
(`hannW2 : s Vdash K_A K_{W_2}(P_χ L_2 ≠ 0)`) and agent $A$ trusts $W_2$ (`hAW2 : M.Trusts A .W2`)
and satisfies condition **(S)** (`hSA : M.SatisfiesUnivaluation A`), agent $A$ arrives at the
global logical contradiction
$\bigl(s \Vdash \mathscr{K}_A(P_\chi L_2 = 0)\bigr) \wedge
\neg \bigl(s \Vdash \mathscr{K}_A(P_\chi L_2 = 0)\bigr)$. -/
theorem agent_global_contradiction
    {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom} {A : FRAgent} {s : M.State}
    (hAW2 : M.Trusts A .W2) (hSA : M.SatisfiesUnivaluation A)
    (hpred : M.Forces s (knows A (knows .W2 atomPChiL2EqZero)))
    (hannW2 : M.Forces s (knows A (knows .W2 formPChiL2NeZero))) :
    M.Forces s (knows A atomPChiL2EqZero) ∧ ¬ M.Forces s (knows A atomPChiL2EqZero) := by
  have h0 : M.Forces s (knows A atomPChiL2EqZero) := hAW2 s atomPChiL2EqZero hpred
  have hne : M.Forces s (knows A formPChiL2NeZero) := hAW2 s formPChiL2NeZero hannW2
  have hloc : M.Forces s (knows A (formPChiL2NeZero.and atomPChiL2EqZero)) :=
    fun t hst ↦ ⟨hne t hst, h0 t hst⟩
  exact hSA.global_contradiction_of_neg_and s atomPChiL2EqZero hloc

/-- Transitivity of trust along the hierarchy $A \trusts W_2$: if $F_2 \trusts F_1$,
$W_1 \trusts F_2$, $W_2 \trusts W_1$, and $F_1 \trusts W_2$, and each agent trusts the public
announcement of $W_2$ ($A \trusts W_2$) and satisfies positive introspection and condition **(S)**,
then in scenario $s \in \Sigma$ where $s \Vdash \mathscr{K}_{F_1}(S_1 = \psi)$,
$s \Vdash \mathscr{K}_{F_2}(S_2 = \psi)$, $s \Vdash \mathscr{K}_{W_1}(P_\chi L_1 \neq 0)$, and
every agent $A$ learns $s \Vdash \mathscr{K}_A \mathscr{K}_{W_2}(P_\chi L_2 \neq 0)$, **every**
agent $A \in \{F_1, F_2, W_1, W_2\}$ simultaneously obtains the global contradiction
$(s \Vdash \mathscr{K}_A(P_\chi L_2 = 0)) \wedge \neg(s \Vdash \mathscr{K}_A(P_\chi L_2 = 0))$
(Section IV, lines 403–436). -/
theorem all_agents_global_contradiction
    {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom} {s : M.State}
    (htrust : SatisfiesFRTrustHierarchy M)
    (hAW2 : ∀ A : FRAgent, M.Trusts A .W2)
    (hpos : ∀ A : FRAgent, M.SatisfiesPositiveIntrospection A)
    (hS : ∀ A : FRAgent, M.SatisfiesUnivaluation A)
    (h1 : M.Valid prop1Formula) (h2 : M.Valid prop2Formula) (h8 : M.Valid prop8Formula)
    (hsF1 : M.Forces s (knows .F1 atomS1Psi))
    (hsF2 : M.Forces s (knows .F2 atomS2Psi))
    (hsW1 : M.Forces s (knows .W1 atomPChiL1NeZero))
    (hannW2 : ∀ A : FRAgent, M.Forces s (knows A (knows .W2 formPChiL2NeZero)))
    (A : FRAgent) :
    M.Forces s (knows A atomPChiL2EqZero) ∧ ¬ M.Forces s (knows A atomPChiL2EqZero) := by
  have hpred : M.Forces s (knows A (knows .W2 atomPChiL2EqZero)) := by
    cases A with
    | F1 => exact forces_prop21 (hpos .F1) h1 hsF1
    | F2 => exact forces_prop22 htrust.f2_trusts_f1 (hpos .F2) h1 h2 hsF2
    | W1 => exact forces_prop23 htrust.f2_trusts_f1 htrust.w1_trusts_f2 (hpos .W1) h1 h2 h8 hsW1
    | W2 =>
      have hW1_pred :=
        forces_prop23 htrust.f2_trusts_f1 htrust.w1_trusts_f2 (hpos .W1) h1 h2 h8 hsW1
      have hW1_0 : M.Forces s (knows .W1 atomPChiL2EqZero) :=
        hAW2 .W1 s atomPChiL2EqZero hW1_pred
      exact False.elim ((hS .W1).not_forces_knows_and_neg s atomPChiL2EqZero
        (fun t hst ↦ ⟨hW1_0 t hst, hAW2 .W1 s formPChiL2NeZero (hannW2 .W1) t hst⟩))
  exact agent_global_contradiction (hAW2 A) (hS A) hpred (hannW2 A)

/-! ### Explicit Time-Indexed Formulation (`TimedFRAgent`, Equations 8–35) -/

/-- Pullback of an `EpistemicKripkeModel FRAgent FRAtom` to time-stamped agent views
`TimedFRAgent` via `TimedFRAgent.agent`, modeling the paper's identification of each agent across
time steps under temporal self-persistence (Section IV, lines 394 and 435). -/
@[expose]
def EpistemicKripkeModel.toTimed (M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom) :
    EpistemicKripkeModel.{0, 0, w} TimedFRAgent FRAtom where
  State := M.State
  nonempty := M.nonempty
  interp := M.interp
  rel i := M.rel i.agent

/-- Satisfaction of a modality-relabelled formula `φ.mapModality TimedFRAgent.agent` in `M`
coincides with satisfaction of `φ` in `M.toTimed`. -/
theorem EpistemicKripkeModel.forces_toTimed_iff
    (M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom) (s : M.State)
    (φ : Formula TimedFRAgent FRAtom) :
    M.toTimed.Forces s φ ↔ M.Forces s (φ.mapModality TimedFRAgent.agent) := by
  exact (Formula.kripkeSatisfies_mapModality (R := M.rel) (V := M.valuation) (w := s)
    (f := TimedFRAgent.agent) (φ := φ)).symm

/-- Literal time-indexed Eq. (9) (`\label{prop1}`, line 285):
$\mathscr{K}_{F_1^{t<3}}\bigl[\mathscr{K}_{F_1^{t=1}}(S_1 = \psi) \Rightarrow
\mathscr{K}_{W_2^{t=4}}(P_\chi L_2 = 0)\bigr]$. -/
def timedProp1Formula : Formula TimedFRAgent FRAtom :=
  knows .F1_tLt3 ((knows .F1_t1 atomS1Psi).imp (knows .W2_t4 atomPChiL2EqZero))

/-- Literal time-indexed Eq. (10) (`\label{prop2}`, line 290):
$\mathscr{K}_{F_2^{t<3}}\bigl[\mathscr{K}_{F_2^{t=1}}(S_2 = \psi) \Rightarrow
\mathscr{K}_{F_1^{t=0,1,2}}(S_1 = \psi)\bigr]$. -/
def timedProp2Formula : Formula TimedFRAgent FRAtom :=
  knows .F2_tLt3 ((knows .F2_t1 atomS2Psi).imp (knows .F1_t012 atomS1Psi))

/-- Literal time-indexed Eq. (13) (`\label{prop8}`, line 302):
$\mathscr{K}_{W_1^{t<4}}\bigl[\mathscr{K}_{W_1^{t=3}}(P_\chi L_1 \neq 0) \Rightarrow
\mathscr{K}_{F_2^{t=1,2}}(S_2 = \psi)\bigr]$. -/
def timedProp8Formula : Formula TimedFRAgent FRAtom :=
  knows .W1_tLt4 ((knows .W1_t3 atomPChiL1NeZero).imp (knows .F2_t12 atomS2Psi))

@[simp]
theorem mapModality_timedProp1Formula :
    timedProp1Formula.mapModality TimedFRAgent.agent = prop1Formula := by rfl

@[simp]
theorem mapModality_timedProp2Formula :
    timedProp2Formula.mapModality TimedFRAgent.agent = prop2Formula := by rfl

@[simp]
theorem mapModality_timedProp8Formula :
    timedProp8Formula.mapModality TimedFRAgent.agent = prop8Formula := by rfl

/-- **Time-indexed Theorem IV.1 (Section IV, Equations 8–35, lines 277–402)**:
in the time-stamped model `M.toTimed`, the literal time-indexed equations Eqs. (9), (10), (13)
(`timedProp1Formula`, `timedProp2Formula`, `timedProp8Formula`) and the time-indexed halting
scenario $\exists s \in \Sigma, s \Vdash \mathscr{K}_{W_1^{t=2,3}}(P_\chi L_1 \neq 0) \wedge
\mathscr{K}_{W_2^{t=3}}(P_\chi L_2 \neq 0)$ (Eq. 30, line 371) yield `False`. -/
theorem timed_frauchiger_renner_nogo
    {M : EpistemicKripkeModel.{0, 0, w} FRAgent FRAtom}
    (htrust : SatisfiesFRTrustHierarchy M)
    (hposW2 : M.SatisfiesPositiveIntrospection .W2)
    (hSW2 : M.SatisfiesUnivaluation .W2)
    (hannW1 : ∀ s : M.State,
      M.toTimed.Forces s (knows .W1_t2 atomPChiL1NeZero) →
        M.toTimed.Forces s (knows .W2_t3 (knows .W1_t23 atomPChiL1NeZero)))
    (h1 : M.toTimed.Valid timedProp1Formula)
    (h2 : M.toTimed.Valid timedProp2Formula)
    (h8 : M.toTimed.Valid timedProp8Formula)
    (hex : ∃ s : M.State,
      M.toTimed.Forces s
        ((knows .W1_t23 atomPChiL1NeZero).and (knows .W2_t3 formPChiL2NeZero))) :
    False := by
  refine frauchiger_renner_nogo htrust hposW2 hSW2
    (fun s hs ↦ (M.forces_toTimed_iff s _).mp (hannW1 s ((M.forces_toTimed_iff s _).mpr hs)))
    (fun s ↦ (M.forces_toTimed_iff s timedProp1Formula).mp (h1 s))
    (fun s ↦ (M.forces_toTimed_iff s timedProp2Formula).mp (h2 s))
    (fun s ↦ (M.forces_toTimed_iff s timedProp8Formula).mp (h8 s)) ?_
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, (M.forces_toTimed_iff s _).mp hs⟩

end Papers.arxiv_2603_29028
