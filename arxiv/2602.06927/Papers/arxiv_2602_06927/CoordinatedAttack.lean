module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Namachivayam, "Topological
   Semantics for Common Inductive Knowledge", arXiv:2602.06927 (v3),
   https://arxiv.org/abs/2602.06927v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06927.Semantics
public import Papers.arxiv_2602_06927.DiagramExample

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic

/-!
# Inductive Coordinated Attack (`arXiv:2602.06927v3`)

This module formalizes Section 7 (`example.tex:863–938`) from Siddharth Namachivayam,
*Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2602_06927.AttestationAnswer`,
  `Papers.arxiv_2602_06927.AttestationStrategy`,
  `Papers.arxiv_2602_06927.AttestationProtocol`,
  `Papers.arxiv_2602_06927.SolvesCoordinatedAttack`: attestation strategies, protocols,
  success sets, and the Validity, Agreement, and Nontriviality conditions
  (`example.tex:873–882`).
- `Papers.arxiv_2602_06927.coordinatedAttack_iff`: **Theorem 7.0** (`example.tex:885–891`),
  characterizing success sets of protocols solving coordinated attack for $P$ as non-empty
  subsets of $P$ that are $(n_i + 1)$-open in each $\mathcal{T}_i$.
- `Papers.arxiv_2602_06927.isDiffOpen_succ_subset_iff_fixpoint_generatesCIKOp`,
  `Papers.arxiv_2602_06927.inter_generatesCIKOp_fixpoint`: **Theorem 7.1**
  (`example.tex:896–904`), characterizing $(n_i + 1)$-open subsets of $P$ via fixed points of
  $X \mapsto X \cap \mathbf{G}_X(P)$.
- `Papers.arxiv_2602_06927.InductiveFrame.lewisCIKOp`,
  `Papers.arxiv_2602_06927.successSet_subset_lewisCIKOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.lewisCIKOp_subset_cikOp`,
  `Papers.arxiv_2602_06927.successSet_subset_cikOp`: the Lewisian common
  inductive knowledge operator $\mathbf{L}(P)$, **Lemma 7.0**
  ($\mathbf{L}(P) \subseteq \mathbf{C}(P)$, `example.tex:907–915`), and containment of
  coordinated-attack success sets in $\mathbf{C}(P)$ (`example.tex:918`).
- `Papers.arxiv_2602_06927.InductiveFrame.exists_isDiffOpen_succ_cikOp`,
  `Papers.arxiv_2602_06927.InductiveFrame.minDiffOpenIndex`: **Lemma 7.1**
  (`example.tex:921–931`) and minimum difference-hierarchy index $n^*_{i, P}$ on finite $\Omega$.
- `Papers.arxiv_2602_06927.coordinatedAttack_cikOp_of_minDiffOpenIndex_le`,
  `Papers.arxiv_2602_06927.InductiveFrame.lewisCIKOp_eq_cikOp_of_minDiffOpenIndex_le`,
  `Papers.arxiv_2602_06927.coordinatedAttack_cikOp_of_pos_tolerance_threshold`:
  **Theorem 7.2** (`example.tex:933–937`), showing that above threshold $n^*_{i, P}$ an
  attestation protocol achieves success set $\mathbf{C}(P)$ and $\mathbf{L}(P) = \mathbf{C}(P)$.
- `Papers.arxiv_2602_06927.coordinatedAttack_witness`,
  `Papers.arxiv_2602_06927.coordinatedAttack_impossibility_witness`,
  `Papers.arxiv_2602_06927.aliceBob_arbitrary_tolerance_shift_lewisCIKOp`,
  `Papers.arxiv_2602_06927.infinite_frames_lewisCIKOp_ne_cikOp`: non-vacuity and sharpness
  witnesses on `aliceBobFrame`, arbitrary-tolerance-shift jump of $\mathbf{L}(P_N)$ on
  `genAliceBobFrame`, and multi-agent sharpness witnesses for Theorem 7.2 and Footnote 12
  (`example.tex:933`).
-/

public section

namespace Papers.arxiv_2602_06927

open Set TopologicalSpace PaperLib

universe u v

/-! ### Attestation Answers, Strategies, and Protocols (`example.tex:873–882`) -/

/-- The two possible outputs of an attestation strategy: attesting `Yes` or deferring judgement
(`?`) (`example.tex:873`). -/
inductive AttestationAnswer : Type
  /-- Attest that $P$ holds (`Yes`). -/
  | yes
  /-- Defer judgement (`?`). -/
  | defer
  deriving DecidableEq, Inhabited

namespace AttestationAnswer

/-- Convert an `AttestationAnswer` to a `DecisionAnswer` (`Yes ↦ Yes`, `? ↦ No`). -/
def toDecisionAnswer : AttestationAnswer → DecisionAnswer
  | .yes => .yes
  | .defer => .no

/-- Definitional equality for `AttestationAnswer.toDecisionAnswer`. -/
theorem toDecisionAnswer_def :
    toDecisionAnswer = fun a ↦ match a with | .yes => .yes | .defer => .no := by rfl

/-- Converting `.yes` yields `DecisionAnswer.yes`. -/
@[simp, grind =]
theorem toDecisionAnswer_yes : toDecisionAnswer .yes = .yes := by rfl

/-- Converting `.defer` yields `DecisionAnswer.no`. -/
@[simp, grind =]
theorem toDecisionAnswer_defer : toDecisionAnswer .defer = .no := by rfl

/-- `toDecisionAnswer` equals `.yes` iff the answer is `.yes`. -/
@[simp, grind =]
theorem toDecisionAnswer_eq_yes_iff (a : AttestationAnswer) :
    a.toDecisionAnswer = .yes ↔ a = .yes := by
  cases a <;> decide

/-- `toDecisionAnswer` equals `.no` iff the answer is `.defer`. -/
@[simp, grind =]
theorem toDecisionAnswer_eq_no_iff (a : AttestationAnswer) :
    a.toDecisionAnswer = .no ↔ a = .defer := by
  cases a <;> decide

/-- `AttestationAnswer.toDecisionAnswer` is injective. -/
theorem toDecisionAnswer_injective : Function.Injective toDecisionAnswer := by
  intro a b hab
  cases a <;> cases b <;> simp_all

end AttestationAnswer

namespace DecisionAnswer

/-- Convert a `DecisionAnswer` to an `AttestationAnswer` (`Yes ↦ Yes`, `No ↦ ?`). -/
def toAttestationAnswer : DecisionAnswer → AttestationAnswer
  | .yes => .yes
  | .no => .defer

/-- Definitional equality for `DecisionAnswer.toAttestationAnswer`. -/
theorem toAttestationAnswer_def :
    toAttestationAnswer = fun a ↦ match a with | .yes => .yes | .no => .defer := by rfl

/-- Converting `.yes` yields `AttestationAnswer.yes`. -/
@[simp, grind =]
theorem toAttestationAnswer_yes : toAttestationAnswer .yes = .yes := by rfl

/-- Converting `.no` yields `AttestationAnswer.defer`. -/
@[simp, grind =]
theorem toAttestationAnswer_no : toAttestationAnswer .no = .defer := by rfl

/-- `toAttestationAnswer` equals `.yes` iff the answer is `.yes`. -/
@[simp, grind =]
theorem toAttestationAnswer_eq_yes_iff (a : DecisionAnswer) :
    a.toAttestationAnswer = .yes ↔ a = .yes := by
  cases a <;> decide

/-- `toAttestationAnswer` equals `.defer` iff the answer is `.no`. -/
@[simp, grind =]
theorem toAttestationAnswer_eq_defer_iff (a : DecisionAnswer) :
    a.toAttestationAnswer = .defer ↔ a = .no := by
  cases a <;> decide

/-- `DecisionAnswer.toAttestationAnswer` is injective. -/
theorem toAttestationAnswer_injective : Function.Injective toAttestationAnswer := by
  intro a b hab
  cases a <;> cases b <;> simp_all

/-- Round-trip cancellation `a.toAttestationAnswer.toDecisionAnswer = a`. -/
@[simp, grind =]
theorem toDecisionAnswer_toAttestationAnswer (a : DecisionAnswer) :
    a.toAttestationAnswer.toDecisionAnswer = a := by
  cases a <;> rfl

end DecisionAnswer

namespace AttestationAnswer

/-- Round-trip cancellation `a.toDecisionAnswer.toAttestationAnswer = a`. -/
@[simp, grind =]
theorem toAttestationAnswer_toDecisionAnswer (a : AttestationAnswer) :
    a.toDecisionAnswer.toAttestationAnswer = a := by
  cases a <;> rfl

end AttestationAnswer

/-- An **attestation strategy** for an agent with information basis $\mathcal{E}$ and tolerance
$n_{\mathrm{tol}}$: a map $s_i : \mathcal{E} \to \{\mathrm{Yes}, ?\}$ whose induced decision
method (`Yes` vs `No`) has at most $n_{\mathrm{tol}}$ switches after saying `Yes`
(`example.tex:873`). -/
structure AttestationStrategy {Ω : Type u} (ℰ : InfoBasis Ω) (n_tol : ℕ) where
  /-- Output assigned to each piece of evidence. -/
  toFun : ↥ℰ.sets → AttestationAnswer
  /-- The induced decision method has at most `n_tol` switches after `.yes`. -/
  hasAtMostSwitches :
    HasAtMostSwitchesAfter (fun E ↦ (toFun E).toDecisionAnswer) .yes n_tol

namespace AttestationStrategy

variable {Ω : Type u} {ℰ : InfoBasis Ω} {n_tol : ℕ}

/-- Extensionality for `AttestationStrategy`. -/
@[ext]
theorem ext {s₁ s₂ : AttestationStrategy ℰ n_tol} (h : s₁.toFun = s₂.toFun) : s₁ = s₂ := by
  cases s₁
  cases s₂
  simp only [mk.injEq]
  exact h

/-- The underlying `DecisionMethod` $m_i$ induced by an attestation strategy $s_i$
(`example.tex:873`). -/
def decisionMethod (s : AttestationStrategy ℰ n_tol) : DecisionMethod ℰ :=
  fun E ↦ (s.toFun E).toDecisionAnswer

/-- Definitional equality for `AttestationStrategy.decisionMethod`. -/
theorem decisionMethod_def (s : AttestationStrategy ℰ n_tol) :
    s.decisionMethod = fun E ↦ (s.toFun E).toDecisionAnswer := by rfl

/-- Pointwise evaluation of `AttestationStrategy.decisionMethod`. -/
@[simp, grind =]
theorem decisionMethod_apply (s : AttestationStrategy ℰ n_tol) (E : ↥ℰ.sets) :
    s.decisionMethod E = (s.toFun E).toDecisionAnswer := by rfl

/-- The induced decision method of an attestation strategy has at most `n_tol` switches after
`.yes`. -/
theorem hasAtMostSwitchesAfter_decisionMethod (s : AttestationStrategy ℰ n_tol) :
    HasAtMostSwitchesAfter s.decisionMethod .yes n_tol :=
  s.hasAtMostSwitches

/-- The induced decision method of an attestation strategy has bounded switches. -/
theorem hasBoundedSwitches_decisionMethod (s : AttestationStrategy ℰ n_tol) :
    HasBoundedSwitches s.decisionMethod :=
  s.hasAtMostSwitches.hasBoundedSwitches

/-- The limiting output $\sigma_{s_i}(w) \in \{\mathrm{Yes}, ?\}$ to which attestation strategy
$s_i$ converges in world $w$ (`example.tex:873`). -/
noncomputable def limitOutput (s : AttestationStrategy ℰ n_tol) (w : Ω) : AttestationAnswer :=
  (Papers.arxiv_2602_06927.limitOutput s.decisionMethod w).toAttestationAnswer

/-- Definitional equality for `AttestationStrategy.limitOutput`. -/
theorem limitOutput_def (s : AttestationStrategy ℰ n_tol) (w : Ω) :
    s.limitOutput w =
      (Papers.arxiv_2602_06927.limitOutput s.decisionMethod w).toAttestationAnswer := by
  rfl

/-- `s.limitOutput w = .yes` iff `s.decisionMethod` stabilizes to `.yes` at `w`. -/
@[simp, grind =]
theorem limitOutput_eq_yes_iff (s : AttestationStrategy ℰ n_tol) (w : Ω) :
    s.limitOutput w = .yes ↔ StabilizesTo s.decisionMethod .yes w := by
  rw [limitOutput_def, DecisionAnswer.toAttestationAnswer_eq_yes_iff,
    Papers.arxiv_2602_06927.limitOutput_eq_yes_iff]

/-- `s.limitOutput w = .defer` iff `s.decisionMethod` stabilizes to `.no` at `w`. -/
@[simp, grind =]
theorem limitOutput_eq_defer_iff (s : AttestationStrategy ℰ n_tol) (w : Ω) :
    s.limitOutput w = .defer ↔ StabilizesTo s.decisionMethod .no w := by
  rw [limitOutput_def, DecisionAnswer.toAttestationAnswer_eq_defer_iff,
    s.hasBoundedSwitches_decisionMethod.limitOutput_eq_no_iff w]

/-- Construct an `AttestationStrategy` from a `DecisionMethod` with at most `n_tol` switches
after `.yes`. -/
def ofDecisionMethod (m : DecisionMethod ℰ) (hm : HasAtMostSwitchesAfter m .yes n_tol) :
    AttestationStrategy ℰ n_tol where
  toFun E := (m E).toAttestationAnswer
  hasAtMostSwitches := by
    simpa only [DecisionAnswer.toDecisionAnswer_toAttestationAnswer] using hm

/-- Definitional equality for `AttestationStrategy.ofDecisionMethod`. -/
theorem ofDecisionMethod_def (m : DecisionMethod ℰ)
    (hm : HasAtMostSwitchesAfter m .yes n_tol) :
    ofDecisionMethod m hm =
      { toFun := fun E ↦ (m E).toAttestationAnswer
        hasAtMostSwitches := by
          simpa only [DecisionAnswer.toDecisionAnswer_toAttestationAnswer] using hm } := by
  rfl

/-- The decision method recovered from `ofDecisionMethod m hm` is `m`. -/
@[simp, grind =]
theorem decisionMethod_ofDecisionMethod (m : DecisionMethod ℰ)
    (hm : HasAtMostSwitchesAfter m .yes n_tol) :
    (ofDecisionMethod m hm).decisionMethod = m := by
  funext E
  simp [ofDecisionMethod]

/-- `ofDecisionMethod m hm` converges to `.yes` at `w` iff `m` does. -/
theorem limitOutput_ofDecisionMethod_eq_yes_iff (m : DecisionMethod ℰ)
    (hm : HasAtMostSwitchesAfter m .yes n_tol) (w : Ω) :
    (ofDecisionMethod m hm).limitOutput w = .yes ↔
      Papers.arxiv_2602_06927.limitOutput m w = .yes := by
  rw [limitOutput_eq_yes_iff, decisionMethod_ofDecisionMethod,
    Papers.arxiv_2602_06927.limitOutput_eq_yes_iff]

end AttestationStrategy

/-- An **attestation protocol** for a frame $\mathcal{F} = (\Omega, (\mathcal{E}_i, n_i)_{i \in
N})$ assigns an attestation strategy $s_i$ to every agent $i \in N$ (`example.tex:873`). -/
abbrev AttestationProtocol {Ω : Type u} {Agent : Type v} (F : InductiveFrame Ω Agent) :=
  ∀ i : Agent, AttestationStrategy (F.basis i) (F.tolerance i)

namespace AttestationProtocol

variable {Ω : Type u} {Agent : Type v} {F : InductiveFrame Ω Agent}

/-- The set $\sigma_{s_i}^{-1}(\mathrm{Yes})$ of worlds where agent $i$ converges to attesting
$P$ under protocol `s` (`example.tex:878`). -/
def yesSet (s : AttestationProtocol F) (i : Agent) : Set Ω :=
  {w : Ω | (s i).limitOutput w = .yes}

/-- Definitional equality for `AttestationProtocol.yesSet`. -/
theorem yesSet_def (s : AttestationProtocol F) (i : Agent) :
    yesSet s i = {w : Ω | (s i).limitOutput w = .yes} := by rfl

/-- Membership characterization for `AttestationProtocol.yesSet`. -/
@[simp, grind =]
theorem mem_yesSet_iff (s : AttestationProtocol F) (i : Agent) (w : Ω) :
    w ∈ yesSet s i ↔ (s i).limitOutput w = .yes := by rfl

/-- `s.yesSet i` coincides with `{w | limitOutput (s i).decisionMethod w = .yes}`. -/
theorem yesSet_eq_decisionMethod_preimage (s : AttestationProtocol F) (i : Agent) :
    yesSet s i = {w : Ω | limitOutput (s i).decisionMethod w = .yes} := by
  ext w
  rw [mem_yesSet_iff, AttestationStrategy.limitOutput_eq_yes_iff, mem_ofPred_eq,
    Papers.arxiv_2602_06927.limitOutput_eq_yes_iff]

/-- The **success set** $\bigcap_{i \in N} \sigma_{s_i}^{-1}(\mathrm{Yes})$ of an attestation
protocol `s` (`example.tex:882`). -/
def successSet (s : AttestationProtocol F) : Set Ω :=
  ⋂ i : Agent, yesSet s i

/-- Definitional equality for `AttestationProtocol.successSet`. -/
theorem successSet_def (s : AttestationProtocol F) :
    successSet s = ⋂ i : Agent, yesSet s i := by rfl

/-- Membership characterization for `AttestationProtocol.successSet`. -/
@[simp, grind =]
theorem mem_successSet_iff (s : AttestationProtocol F) (w : Ω) :
    w ∈ successSet s ↔ ∀ i : Agent, w ∈ yesSet s i := by
  simp [successSet_def]

end AttestationProtocol

/-- An attestation protocol `s` **solves coordinated attack for** $P$ if it satisfies
Validity ($\forall i,\, \sigma_{s_i}^{-1}(\mathrm{Yes}) \subseteq P$),
Agreement ($\forall i\, j,\, \sigma_{s_i}^{-1}(\mathrm{Yes}) = \sigma_{s_j}^{-1}(\mathrm{Yes})$),
and Nontriviality ($\bigcap_{i \in N} \sigma_{s_i}^{-1}(\mathrm{Yes}) \ne \varnothing$)
(`example.tex:876–881`). -/
def SolvesCoordinatedAttack {Ω : Type u} {Agent : Type v} (F : InductiveFrame Ω Agent)
    (P : Set Ω) (s : AttestationProtocol F) : Prop :=
  (∀ i : Agent, AttestationProtocol.yesSet s i ⊆ P) ∧
    (∀ i j : Agent, AttestationProtocol.yesSet s i = AttestationProtocol.yesSet s j) ∧
    (AttestationProtocol.successSet s).Nonempty

/-- Definitional equality for `SolvesCoordinatedAttack`. -/
theorem solvesCoordinatedAttack_def {Ω : Type u} {Agent : Type v} (F : InductiveFrame Ω Agent)
    (P : Set Ω) (s : AttestationProtocol F) :
    SolvesCoordinatedAttack F P s =
      ((∀ i : Agent, AttestationProtocol.yesSet s i ⊆ P) ∧
        (∀ i j : Agent, AttestationProtocol.yesSet s i = AttestationProtocol.yesSet s j) ∧
        (AttestationProtocol.successSet s).Nonempty) := by
  rfl

/-- Characterization of `SolvesCoordinatedAttack`. -/
@[grind =]
theorem solvesCoordinatedAttack_iff {Ω : Type u} {Agent : Type v} (F : InductiveFrame Ω Agent)
    (P : Set Ω) (s : AttestationProtocol F) :
    SolvesCoordinatedAttack F P s ↔
      (∀ i : Agent, AttestationProtocol.yesSet s i ⊆ P) ∧
        (∀ i j : Agent, AttestationProtocol.yesSet s i = AttestationProtocol.yesSet s j) ∧
        (AttestationProtocol.successSet s).Nonempty := by
  rfl

namespace SolvesCoordinatedAttack

variable {Ω : Type u} {Agent : Type v} {F : InductiveFrame Ω Agent} {P : Set Ω}
  {s : AttestationProtocol F}

/-- Validity condition extracted from `SolvesCoordinatedAttack`. -/
theorem validity (h : SolvesCoordinatedAttack F P s) (i : Agent) :
    AttestationProtocol.yesSet s i ⊆ P :=
  h.1 i

/-- Agreement condition extracted from `SolvesCoordinatedAttack`. -/
theorem agreement (h : SolvesCoordinatedAttack F P s) (i j : Agent) :
    AttestationProtocol.yesSet s i = AttestationProtocol.yesSet s j :=
  h.2.1 i j

/-- Nontriviality condition extracted from `SolvesCoordinatedAttack`. -/
theorem nontriviality (h : SolvesCoordinatedAttack F P s) :
    (AttestationProtocol.successSet s).Nonempty :=
  h.2.2

/-- Under agreement, every agent's acceptance set equals the protocol's success set. -/
theorem yesSet_eq_successSet (h : SolvesCoordinatedAttack F P s) (i : Agent) :
    AttestationProtocol.yesSet s i = AttestationProtocol.successSet s := by
  have : Nonempty Agent := ⟨i⟩
  rw [AttestationProtocol.successSet_def,
    iInter_congr (fun j ↦ (h.agreement i j).symm), iInter_const]

/-- Under `SolvesCoordinatedAttack`, the success set is contained in $P$. -/
theorem successSet_subset [Nonempty Agent] (h : SolvesCoordinatedAttack F P s) :
    AttestationProtocol.successSet s ⊆ P := by
  obtain ⟨i⟩ := ‹Nonempty Agent›
  rw [← h.yesSet_eq_successSet i]
  exact h.validity i

end SolvesCoordinatedAttack

/-! ### Theorem 7.0 (`example.tex:885–891`) -/

/-- **Theorem 7.0** (`example.tex:885–891`): there exists an attestation protocol solving
coordinated attack for $P$ with success set $W$ iff $W$ is non-empty, $W \subseteq P$, and $W$
is $(n_i + 1)$-open in $\mathcal{T}_i$ for every agent $i$. -/
theorem coordinatedAttack_iff {Ω : Type u} {Agent : Type v} [Nonempty Agent]
    (F : InductiveFrame Ω Agent) (P W : Set Ω) :
    (∃ s : AttestationProtocol F, SolvesCoordinatedAttack F P s ∧
        AttestationProtocol.successSet s = W) ↔
      W.Nonempty ∧ W ⊆ P ∧
        ∀ i : Agent, @Topology.IsDiffOpen Ω (F.basis i).topology (F.tolerance i + 1) W := by
  constructor
  · rintro ⟨s, hsol, rfl⟩
    refine ⟨hsol.nontriviality, hsol.successSet_subset, fun i ↦ ?_⟩
    rw [← hsol.yesSet_eq_successSet i, AttestationProtocol.yesSet_eq_decisionMethod_preimage]
    exact (canLimitDecideAfter_yes_iff_isDiffOpen (F.basis i) (F.tolerance i)
      {w | limitOutput (s i).decisionMethod w = .yes}).mp
      ((canLimitDecideAfter_iff (F.basis i) .yes (F.tolerance i) _).mpr
        ⟨(s i).decisionMethod, (s i).hasAtMostSwitchesAfter_decisionMethod, rfl⟩)
  · rintro ⟨hW_ne, hWP, hW_open⟩
    have hex : ∀ i : Agent, ∃ m : DecisionMethod (F.basis i),
        HasAtMostSwitchesAfter m .yes (F.tolerance i) ∧
          {w : Ω | limitOutput m w = .yes} = W :=
      fun i ↦ (canLimitDecideAfter_iff (F.basis i) .yes (F.tolerance i) W).mp
        ((canLimitDecideAfter_yes_iff_isDiffOpen (F.basis i) (F.tolerance i) W).mpr (hW_open i))
    choose m hm hW_eq using hex
    let s : AttestationProtocol F :=
      fun i ↦ AttestationStrategy.ofDecisionMethod (m i) (hm i)
    have hyes : ∀ i : Agent, AttestationProtocol.yesSet s i = W := by
      intro i
      ext w
      rw [AttestationProtocol.mem_yesSet_iff]
      dsimp only [s]
      rw [AttestationStrategy.limitOutput_ofDecisionMethod_eq_yes_iff]
      exact Set.ext_iff.mp (hW_eq i) w
    have hsucc : AttestationProtocol.successSet s = W := by
      rw [AttestationProtocol.successSet_def, iInter_congr hyes, iInter_const]
    refine ⟨s, ⟨fun i ↦ (hyes i).symm ▸ hWP, fun i j ↦ (hyes i).trans (hyes j).symm, ?_⟩,
      hsucc⟩
    rw [hsucc]
    exact hW_ne

/-! ### Theorem 7.1 (`example.tex:896–904`) -/

section Theorem71

variable {Ω : Type u} {Agent : Type v}

/-- Soundness helper matching $\mathbf{Ax}_{\mathsf{G1}}$ (`example.tex:787–791`). -/
private lemma generatesCIKOp_subset_hasReasonOp (F : InductiveFrame Ω Agent) (i : Agent)
    (W P : Set Ω) : F.generatesCIKOp W P ⊆ F.hasReasonOp i W P := by
  intro w hw
  have h1 := (F.mem_generatesCIKOp_iff W P w).mp hw 0
  rw [Function.iterate_one, F.mem_everyoneHasReasonStep_iff] at h1
  exact h1 i

/-- Soundness helper matching $\mathbf{Ax}_{\mathsf{G2}}$ (`example.tex:794–798`). -/
private lemma generatesCIKOp_subset_hasReasonOp_generatesCIKOp (F : InductiveFrame Ω Agent)
    (i : Agent) (W P : Set Ω) :
    F.generatesCIKOp W P ⊆ F.hasReasonOp i W (F.generatesCIKOp W P) := by
  intro w hw
  refine (F.mem_hasReasonOp_iff i W (F.generatesCIKOp W P) w).mpr ⟨?_, ?_⟩
  · exact F.hasReasonOp_subset_reasonOp i W P (generatesCIKOp_subset_hasReasonOp F i W P hw)
  · rw [F.generatesCIKOp_def, F.indicatesOp_iInter, mem_iInter]
    intro k
    have hk := (F.mem_generatesCIKOp_iff W P w).mp hw (k + 1)
    rw [Function.iterate_succ_apply', F.mem_everyoneHasReasonStep_iff] at hk
    exact ((F.mem_hasReasonOp_iff i W _ w).mp (hk i)).2

/-- Soundness helper matching $\mathbf{Ax}_{\mathsf{B2}}$ (`example.tex:752–756`). -/
private lemma hasReasonOp_subset_reasonOp_inter (F : InductiveFrame Ω Agent) (i : Agent)
    (W P : Set Ω) : F.hasReasonOp i W P ⊆ F.reasonOp i (W ∩ P) := by
  intro w hw
  obtain ⟨hwR, hwI⟩ := (F.mem_hasReasonOp_iff i W P w).mp hw
  obtain ⟨E, hEw, hYes⟩ := (F.mem_reasonOp_iff i W w).mp hwR
  have hWE_sub : W ∩ E ⊆ P := (F.mem_indicatesOp_iff i W P w).mp hwI E hEw hYes
  have h_eq : W ∩ E = (W ∩ P) ∩ E := by
    ext x
    exact ⟨fun ⟨hxW, hxE⟩ ↦ ⟨⟨hxW, hWE_sub ⟨hxW, hxE⟩⟩, hxE⟩,
      fun ⟨⟨hxW, _⟩, hxE⟩ ↦ ⟨hxW, hxE⟩⟩
  refine (F.mem_reasonOp_iff i (W ∩ P) w).mpr ⟨E, hEw, ?_⟩
  exact (givesReasonYes_of_inter_eq (F.basis i) (F.tolerance i) h_eq).mp hYes

/-- Soundness helper matching $\mathbf{Ax}_{\mathsf{S1}}$ (`example.tex:759–763`). -/
private lemma inter_hasReasonOp_subset_someTrueReasonOp (F : InductiveFrame Ω Agent) (i : Agent)
    (W P : Set Ω) : W ∩ F.hasReasonOp i W P ⊆ F.someTrueReasonOp i P :=
  fun _ ⟨hwW, hwB⟩ ↦ (F.mem_someTrueReasonOp_iff i P _).mpr ⟨W, hwW, hwB⟩

/-- If $W \subseteq P$, then $W$ vacuously indicates $P$ everywhere. -/
private lemma indicatesOp_eq_univ_of_subset (F : InductiveFrame Ω Agent) (i : Agent)
    {W P : Set Ω} (hWP : W ⊆ P) : F.indicatesOp i W P = Set.univ := by
  ext w
  simp only [InductiveFrame.mem_indicatesOp_iff, mem_univ, iff_true]
  exact fun _ _ _ ↦ inter_subset_left.trans hWP

/-- **Theorem 7.1 (part 1)** (`example.tex:896–903`): $W$ is an $(n_i + 1)$-open subset of $P$
in each $\mathcal{T}_i$ iff $W = W \cap \mathbf{G}_W(P)$. -/
theorem isDiffOpen_succ_subset_iff_fixpoint_generatesCIKOp [Nonempty Agent]
    (F : InductiveFrame Ω Agent) (P W : Set Ω) :
    (W ⊆ P ∧ ∀ i : Agent,
        @Topology.IsDiffOpen Ω (F.basis i).topology (F.tolerance i + 1) W) ↔
      W = W ∩ F.generatesCIKOp W P := by
  constructor
  · rintro ⟨hWP, hW_open⟩
    have hR : ∀ i : Agent, W ⊆ F.reasonOp i W :=
      fun i ↦ (F.isDiffOpen_succ_iff_subset_reasonOp i W).mp (hW_open i)
    have hstepW : W ⊆ F.everyoneHasReasonStep W W := by
      rw [F.everyoneHasReasonStep_def]
      refine subset_iInter fun i ↦ ?_
      rw [F.hasReasonOp_def, F.indicatesOp_self, inter_univ]
      exact hR i
    have hstepP : W ⊆ F.everyoneHasReasonStep W P := by
      rw [F.everyoneHasReasonStep_def]
      refine subset_iInter fun i ↦ ?_
      rw [F.hasReasonOp_def, indicatesOp_eq_univ_of_subset F i hWP, inter_univ]
      exact hR i
    exact left_eq_inter.mpr (F.subset_generatesCIKOp_of_subset hstepW hstepP)
  · intro hfix
    have hWG : W ⊆ F.generatesCIKOp W P := fun w hw ↦ (hfix ▸ hw).2
    obtain ⟨i₀⟩ := ‹Nonempty Agent›
    have hWP : W ⊆ P := by
      have h1 : W ⊆ W ∩ F.hasReasonOp i₀ W P :=
        subset_inter Subset.rfl (hWG.trans (generatesCIKOp_subset_hasReasonOp F i₀ W P))
      exact h1.trans ((inter_hasReasonOp_subset_someTrueReasonOp F i₀ W P).trans
        (F.someTrueReasonOp_subset i₀ P))
    refine ⟨hWP, fun i ↦ (F.isDiffOpen_succ_iff_subset_reasonOp i W).mpr ?_⟩
    exact hWG.trans ((generatesCIKOp_subset_hasReasonOp F i W P).trans
      (F.hasReasonOp_subset_reasonOp i W P))

/-- **Theorem 7.1 (part 2)** (`example.tex:896, 904`): for every $W \subseteq \Omega$,
$W \cap \mathbf{G}_W(P)$ is a fixed point of $X \mapsto X \cap \mathbf{G}_X(P)$. -/
theorem inter_generatesCIKOp_fixpoint [Nonempty Agent] (F : InductiveFrame Ω Agent)
    (P W : Set Ω) :
    W ∩ F.generatesCIKOp W P =
      (W ∩ F.generatesCIKOp W P) ∩ F.generatesCIKOp (W ∩ F.generatesCIKOp W P) P := by
  set X : Set Ω := W ∩ F.generatesCIKOp W P
  have hXR : ∀ i : Agent, X ⊆ F.reasonOp i X := fun i ↦
    inter_subset_right.trans ((generatesCIKOp_subset_hasReasonOp_generatesCIKOp F i W P).trans
      (hasReasonOp_subset_reasonOp_inter F i W (F.generatesCIKOp W P)))
  have hstepX : X ⊆ F.everyoneHasReasonStep X X := by
    rw [F.everyoneHasReasonStep_def]
    refine subset_iInter fun i ↦ ?_
    rw [F.hasReasonOp_def, F.indicatesOp_self, inter_univ]
    exact hXR i
  obtain ⟨i₀⟩ := ‹Nonempty Agent›
  have hXP : X ⊆ P := by
    have h1 : X ⊆ W ∩ F.hasReasonOp i₀ W P :=
      inter_subset_inter_right W (generatesCIKOp_subset_hasReasonOp F i₀ W P)
    exact h1.trans ((inter_hasReasonOp_subset_someTrueReasonOp F i₀ W P).trans
      (F.someTrueReasonOp_subset i₀ P))
  have hstepP : X ⊆ F.everyoneHasReasonStep X P := by
    rw [F.everyoneHasReasonStep_def]
    refine subset_iInter fun i ↦ ?_
    rw [F.hasReasonOp_def, indicatesOp_eq_univ_of_subset F i hXP, inter_univ]
    exact hXR i
  exact left_eq_inter.mpr (F.subset_generatesCIKOp_of_subset hstepX hstepP)

end Theorem71

/-! ### Lewisian Common Inductive Knowledge and Lemma 7.0 (`example.tex:907–915`) -/

namespace InductiveFrame

variable {Ω : Type u} {Agent : Type v}

/-- The **Lewisian common inductive knowledge operator** $\mathbf{L}(P) = \{w \in \Omega \mid
\exists W \subseteq \Omega,\, w \in W \cap \mathbf{G}_W(P)\}$ (`example.tex:908`). -/
def lewisCIKOp (F : InductiveFrame Ω Agent) (P : Set Ω) : Set Ω :=
  {w : Ω | ∃ W : Set Ω, w ∈ W ∩ F.generatesCIKOp W P}

/-- Definitional equality for `InductiveFrame.lewisCIKOp`. -/
theorem lewisCIKOp_def (F : InductiveFrame Ω Agent) (P : Set Ω) :
    F.lewisCIKOp P = {w : Ω | ∃ W : Set Ω, w ∈ W ∩ F.generatesCIKOp W P} := by rfl

/-- Membership characterization for `InductiveFrame.lewisCIKOp`. -/
@[simp, grind =]
theorem mem_lewisCIKOp_iff (F : InductiveFrame Ω Agent) (P : Set Ω) (w : Ω) :
    w ∈ F.lewisCIKOp P ↔ ∃ W : Set Ω, w ∈ W ∧ w ∈ F.generatesCIKOp W P := by rfl

/-- Any witness intersection $W \cap \mathbf{G}_W(P)$ is contained in $\mathbf{L}(P)$. -/
theorem inter_generatesCIKOp_subset_lewisCIKOp (F : InductiveFrame Ω Agent) (W P : Set Ω) :
    W ∩ F.generatesCIKOp W P ⊆ F.lewisCIKOp P :=
  fun _ hw ↦ ⟨W, hw⟩

end InductiveFrame

/-- Every success set of an attestation protocol solving coordinated attack for $P$ is contained
in $\mathbf{L}(P)$ (`example.tex:909, 918`). -/
theorem successSet_subset_lewisCIKOp {Ω : Type u} {Agent : Type v} [Nonempty Agent]
    (F : InductiveFrame Ω Agent) (P : Set Ω) (s : AttestationProtocol F)
    (h : SolvesCoordinatedAttack F P s) :
    AttestationProtocol.successSet s ⊆ F.lewisCIKOp P := by
  have hchar := (coordinatedAttack_iff F P (AttestationProtocol.successSet s)).mp ⟨s, h, rfl⟩
  have hfix := (isDiffOpen_succ_subset_iff_fixpoint_generatesCIKOp F P
    (AttestationProtocol.successSet s)).mp hchar.2
  intro w hw
  exact (F.mem_lewisCIKOp_iff P w).mpr ⟨AttestationProtocol.successSet s, hw, (hfix ▸ hw).2⟩

namespace InductiveFrame

variable {Ω : Type u} {Agent : Type v}

/-- **Lemma 7.0** (`example.tex:911–915`): $\mathbf{L}(P) \subseteq \mathbf{C}(P)$. -/
theorem lewisCIKOp_subset_cikOp [Nonempty Agent] (F : InductiveFrame Ω Agent) (P : Set Ω) :
    F.lewisCIKOp P ⊆ F.cikOp P := by
  intro w hw
  rcases (F.mem_lewisCIKOp_iff P w).mp hw with ⟨W, hwW, hwG⟩
  set X : Set Ω := W ∩ F.generatesCIKOp W P
  have hX_props : X ⊆ P ∧
      ∀ i : Agent, @Topology.IsDiffOpen Ω (F.basis i).topology (F.tolerance i + 1) X :=
    (isDiffOpen_succ_subset_iff_fixpoint_generatesCIKOp F P X).mpr
      (inter_generatesCIKOp_fixpoint F P W)
  have hX_cik : X ⊆ F.cikOp P := by
    refine F.le_cikOp (subset_inter hX_props.1 (subset_iInter fun i ↦ ?_))
    rw [F.someTrueReasonOp_eq_sUnion_isDiffOpen]
    exact subset_sUnion_of_mem ⟨hX_props.2 i, Subset.rfl⟩
  exact hX_cik ⟨hwW, hwG⟩

end InductiveFrame

/-- Every success set of an attestation protocol solving coordinated attack for $P$ is contained
in $\mathbf{C}(P)$ (`example.tex:918`). -/
theorem successSet_subset_cikOp {Ω : Type u} {Agent : Type v} [Nonempty Agent]
    (F : InductiveFrame Ω Agent) (P : Set Ω) (s : AttestationProtocol F)
    (h : SolvesCoordinatedAttack F P s) :
    AttestationProtocol.successSet s ⊆ F.cikOp P :=
  (successSet_subset_lewisCIKOp F P s h).trans (F.lewisCIKOp_subset_cikOp P)

/-! ### Lemma 7.1, $n^*_{i, P}$, and Theorem 7.2 (`example.tex:921–937`) -/

section Lemma71

private lemma exists_setsAt_subset_finset {Ω : Type u} (ℰ : InfoBasis Ω) (w : Ω)
    {α : Type*} (S : Finset α) (E : α → Set Ω)
    (hE : ∀ a ∈ S, E a ∈ ℰ.setsAt w) :
    ∃ E_star ∈ ℰ.setsAt w, ∀ a ∈ S, E_star ⊆ E a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨E₀, hE₀⟩ := ℰ.setsAt_nonempty w
    exact ⟨E₀, hE₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a T ha ih =>
    obtain ⟨E_T, hE_T, hsub_T⟩ := ih (fun b hb ↦ hE b (Finset.mem_insert_of_mem hb))
    obtain ⟨E_star, hE_star, hsub⟩ :=
      ℰ.setsAt_inter_subset w (hE a (Finset.mem_insert_self a T)) hE_T
    refine ⟨E_star, hE_star, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbT
    · exact hsub.trans inter_subset_left
    · exact hsub.trans (inter_subset_right.trans (hsub_T b hbT))

private lemma isDiffOpen_biUnion_two_finset {Ω : Type u} (ℰ : InfoBasis Ω)
    (S : Finset (Set Ω)) (hS : ∀ W ∈ S, @Topology.IsDiffOpen Ω ℰ.topology 2 W) :
    @Topology.IsDiffOpen Ω ℰ.topology ((2 * S.card + 1) + 1) (⋃ W ∈ S, W) := by
  classical
  have hdecomp : ∀ W : ↥S, ∃ O₁ O₂ : Set Ω,
      @IsOpen Ω ℰ.topology O₁ ∧ @IsOpen Ω ℰ.topology O₂ ∧ W.1 = O₁ \ O₂ := by
    intro W
    rcases (@Topology.isDiffOpen_iff Ω ℰ.topology 2 W.1).mp (hS W.1 W.2) with
      ⟨fam, hfam_open, _, hWeq⟩
    refine ⟨fam 0, fam 1, hfam_open 0, hfam_open 1, ?_⟩
    rwa [Topology.nestedDiff_two] at hWeq
  choose O₁ O₂ hO₁ hO₂ hWeq using hdecomp
  let m : DecisionMethod ℰ := fun E ↦
    if ∃ W : ↥S, E.1 ⊆ O₁ W ∧ (W.1 ∩ E.1).Nonempty then .yes else .no
  have hm_switches : HasAtMostSwitchesAfter m .yes (2 * S.card + 1) := by
    rw [hasAtMostSwitchesAfter_iff_not_succ]
    rintro ⟨seq, hseq⟩
    obtain ⟨hanti, hout⟩ := (isSwitchingSeq_iff m .yes (2 * S.card + 2) seq).mp hseq
    have hex_witness : ∀ s : Fin (S.card + 2), ∃ W : ↥S,
        (seq ⟨2 * s.val, by omega⟩).1 ⊆ O₁ W ∧
          (W.1 ∩ (seq ⟨2 * s.val, by omega⟩).1).Nonempty := by
      intro s
      have hm_yes : m (seq ⟨2 * s.val, by omega⟩) = .yes := by
        rw [hout ⟨2 * s.val, by omega⟩]
        simp [even_two_mul s.val]
      dsimp only [m] at hm_yes
      split_ifs at hm_yes with h
      exact h
    choose f hf_sub hf_ne using hex_witness
    have hcard : Fintype.card ↥S < Fintype.card (Fin (S.card + 2)) := by
      rw [Fintype.card_coe S, Fintype.card_fin]
      omega
    obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hord : ∃ a b : Fin (S.card + 2), a < b ∧ f a = f b := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨s₁, s₂, hlt, heq⟩
      · exact ⟨s₂, s₁, hlt, heq.symm⟩
    rcases hord with ⟨a, b, hab, hfab⟩
    let idxOdd : Fin (2 * S.card + 3) := ⟨2 * a.val + 1, by omega⟩
    have hm_no : m (seq idxOdd) = .no := by
      rw [hout idxOdd]
      simp [idxOdd]
    have hsub_O₁ : (seq idxOdd).1 ⊆ O₁ (f a) :=
      (hanti (Fin.mk_le_mk.mpr (Nat.le_succ (2 * a.val)))).trans (hf_sub a)
    obtain ⟨w, hwW, hwB⟩ := hf_ne b
    have hwOdd : w ∈ (seq idxOdd).1 :=
      hanti (Fin.mk_le_mk.mpr (show 2 * a.val + 1 ≤ 2 * b.val by omega)) hwB
    have hne_odd : ((f a).1 ∩ (seq idxOdd).1).Nonempty := ⟨w, hfab ▸ hwW, hwOdd⟩
    have hm_yes : m (seq idxOdd) = .yes := by
      dsimp only [m]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨f a, hsub_O₁, hne_odd⟩)
    rw [hm_yes] at hm_no
    cases hm_no
  have hm_eq : {w : Ω | limitOutput m w = .yes} = ⋃ W ∈ S, W := by
    ext w
    rw [mem_ofPred_eq, limitOutput_eq_yes_iff, mem_iUnion₂]
    constructor
    · intro hstab_yes
      by_contra hnot
      push Not at hnot
      have hloc : ∀ W : ↥S, ∃ E_W ∈ ℰ.setsAt w,
          ∀ E' : ↥ℰ.sets, w ∈ E'.1 → E'.1 ⊆ E_W →
            ¬ (E'.1 ⊆ O₁ W ∧ (W.1 ∩ E'.1).Nonempty) := by
        intro W
        have hw_not : w ∉ W.1 := hnot W.1 W.2
        rw [hWeq W, mem_sdiff] at hw_not
        by_cases hwO₁ : w ∈ O₁ W
        · have hwO₂ : w ∈ O₂ W := by
            by_contra hw_nO₂
            exact hw_not ⟨hwO₁, hw_nO₂⟩
          obtain ⟨E_W, hE_W, hE_sub⟩ := ℰ.exists_subset_of_isOpen (hO₂ W) hwO₂
          refine ⟨E_W, hE_W, fun E' _ hE' ⟨_, x, hxW, hxE'⟩ ↦ ?_⟩
          rw [hWeq W] at hxW
          exact hxW.2 (hE_sub (hE' hxE'))
        · obtain ⟨E_W, hE_W⟩ := ℰ.setsAt_nonempty w
          refine ⟨E_W, hE_W, fun E' hwE' _ ⟨hE'O₁, _⟩ ↦ hwO₁ (hE'O₁ hwE')⟩
      choose E_fun hE_mem hE_prop using hloc
      let E_map : Set Ω → Set Ω :=
        fun W ↦ if hW : W ∈ S then E_fun ⟨W, hW⟩ else Set.univ
      have hE_map_mem : ∀ W ∈ S, E_map W ∈ ℰ.setsAt w := by
        intro W hW
        simpa [E_map, hW] using hE_mem ⟨W, hW⟩
      obtain ⟨E_star, hE_star, hE_sub⟩ := exists_setsAt_subset_finset ℰ w S E_map hE_map_mem
      have hE_star_parts := (ℰ.mem_setsAt_iff w E_star).mp hE_star
      have hstab_no : StabilizesTo m .no w := by
        refine (stabilizesTo_iff m .no w).mpr ⟨⟨E_star, hE_star_parts.1⟩, hE_star_parts.2, ?_⟩
        intro E' hwE' hE'sub
        dsimp only [m]
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨W, hWO₁, hWne⟩
        have hsub_W : E'.1 ⊆ E_fun W := by
          refine hE'sub.trans ?_
          simpa [E_map, W.2] using hE_sub W.1 W.2
        exact False.elim (hE_prop W E' hwE' hsub_W ⟨hWO₁, hWne⟩)
      exact stabilizesTo_disjoint m w ⟨hstab_yes, hstab_no⟩
    · rintro ⟨W, hWS, hwW⟩
      let Ws : ↥S := ⟨W, hWS⟩
      have hw_diff : w ∈ O₁ Ws \ O₂ Ws := hWeq Ws ▸ hwW
      obtain ⟨E_w, hEw_mem, hEw_sub⟩ := ℰ.exists_subset_of_isOpen (hO₁ Ws) hw_diff.1
      have hEw_parts := (ℰ.mem_setsAt_iff w E_w).mp hEw_mem
      refine (stabilizesTo_iff m .yes w).mpr ⟨⟨E_w, hEw_parts.1⟩, hEw_parts.2, ?_⟩
      intro E' hwE' hE'sub
      dsimp only [m]
      exact ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot ⟨Ws, hE'sub.trans hEw_sub, ⟨w, hwW, hwE'⟩⟩)
  exact (canLimitDecideAfter_yes_iff_isDiffOpen ℰ (2 * S.card + 1) (⋃ W ∈ S, W)).mp
    ((canLimitDecideAfter_iff ℰ .yes (2 * S.card + 1) (⋃ W ∈ S, W)).mpr
      ⟨m, hm_switches, hm_eq⟩)

end Lemma71

namespace InductiveFrame

variable {Ω : Type u} {Agent : Type v}

/-- **Lemma 7.1** (`example.tex:921–931`): when $\Omega$ is finite, $\mathbf{C}(P)$ is
$(n + 1)$-open in $\mathcal{T}_i$ for some $n \in \mathbb{N}$. -/
theorem exists_isDiffOpen_succ_cikOp [Finite Ω] (F : InductiveFrame Ω Agent) (i : Agent)
    (P : Set Ω) :
    ∃ n : ℕ, @Topology.IsDiffOpen Ω (F.basis i).topology (n + 1) (F.cikOp P) := by
  classical
  have hC_eq_S : F.cikOp P = F.someTrueReasonOp i (F.cikOp P) := by
    refine Subset.antisymm ?_ (F.someTrueReasonOp_subset i (F.cikOp P))
    have hfix := F.cikOp_eq_cikStep P
    exact fun w hw ↦ ((mem_iInter.mp (hfix ▸ hw).2) i)
  have hfin_union : ∃ S : Finset (Set Ω),
      (∀ W ∈ S, @Topology.IsDiffOpen Ω (F.basis i).topology 2 W) ∧
        F.cikOp P = ⋃ W ∈ S, W := by
    by_cases hi : F.tolerance i = 0
    · have hC_open : @IsOpen Ω (F.basis i).topology (F.cikOp P) := by
        rw [hC_eq_S, F.someTrueReasonOp_eq_interior_of_tolerance_zero i hi]
        let _ := (F.basis i).topology
        exact isOpen_interior
      have hC_two : @Topology.IsDiffOpen Ω (F.basis i).topology 2 (F.cikOp P) :=
        (@Topology.IsDiffOpen.mono Ω (F.basis i).topology 1 2 (by decide) _
          ((@Topology.isDiffOpen_one_iff Ω (F.basis i).topology _).mpr hC_open))
      refine ⟨{F.cikOp P}, ?_, ?_⟩
      · intro W hW
        rw [Finset.mem_singleton] at hW
        exact hW ▸ hC_two
      · simp
    · have hpos : 0 < F.tolerance i := Nat.pos_of_ne_zero hi
      let ℱ : Set (Set Ω) :=
        {W : Set Ω | @Topology.IsDiffOpen Ω (F.basis i).topology 2 W ∧ W ⊆ F.cikOp P}
      have hC_sUnion : F.cikOp P = ⋃₀ ℱ := by
        rw [hC_eq_S, F.someTrueReasonOp_eq_sUnion_isDiffOpen_two i hpos (F.cikOp P)]
      have hfin : ℱ.Finite := Set.toFinite ℱ
      refine ⟨hfin.toFinset, ?_, ?_⟩
      · intro W hW
        exact ((hfin.mem_toFinset).mp hW).1
      · rw [hC_sUnion]
        ext w
        simp [hfin.mem_toFinset]
  obtain ⟨S, hS_two, hS_eq⟩ := hfin_union
  exact ⟨2 * S.card + 1, hS_eq ▸ isDiffOpen_biUnion_two_finset (F.basis i) S hS_two⟩

/-- The minimum index $n^*_{i, P}$ (`example.tex:921`) such that $\mathbf{C}(P)$ is
$(n + 1)$-open in $\mathcal{T}_i$ for finite $\Omega$. -/
noncomputable def minDiffOpenIndex [Finite Ω] (F : InductiveFrame Ω Agent) (i : Agent)
    (P : Set Ω) : ℕ :=
  @Nat.find _ (Classical.decPred _) (F.exists_isDiffOpen_succ_cikOp i P)

/-- Definitional equality for `InductiveFrame.minDiffOpenIndex`. -/
theorem minDiffOpenIndex_def [Finite Ω] (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω) :
    F.minDiffOpenIndex i P =
      @Nat.find _ (Classical.decPred _) (F.exists_isDiffOpen_succ_cikOp i P) := by rfl

/-- $\mathbf{C}(P)$ is $(n^*_{i, P} + 1)$-open in $\mathcal{T}_i$ (`example.tex:921, 937`). -/
theorem isDiffOpen_succ_minDiffOpenIndex [Finite Ω] (F : InductiveFrame Ω Agent) (i : Agent)
    (P : Set Ω) :
    @Topology.IsDiffOpen Ω (F.basis i).topology (F.minDiffOpenIndex i P + 1) (F.cikOp P) :=
  @Nat.find_spec _ (Classical.decPred _) (F.exists_isDiffOpen_succ_cikOp i P)

/-- Minimality of $n^*_{i, P}$: any $n$ with $\mathbf{C}(P)$ $(n + 1)$-open in $\mathcal{T}_i$
satisfies $n^*_{i, P} \le n$. -/
theorem minDiffOpenIndex_le [Finite Ω] (F : InductiveFrame Ω Agent) (i : Agent) (P : Set Ω)
    {n : ℕ} (hn : @Topology.IsDiffOpen Ω (F.basis i).topology (n + 1) (F.cikOp P)) :
    F.minDiffOpenIndex i P ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) (F.exists_isDiffOpen_succ_cikOp i P) n hn

/-- No $n < n^*_{i, P}$ makes $\mathbf{C}(P)$ $(n + 1)$-open in $\mathcal{T}_i$. -/
theorem lt_minDiffOpenIndex_not_isDiffOpen [Finite Ω] (F : InductiveFrame Ω Agent) (i : Agent)
    (P : Set Ω) {n : ℕ} (hn : n < F.minDiffOpenIndex i P) :
    ¬ @Topology.IsDiffOpen Ω (F.basis i).topology (n + 1) (F.cikOp P) :=
  @Nat.find_min _ (Classical.decPred _) (F.exists_isDiffOpen_succ_cikOp i P) n hn

end InductiveFrame

/-! ### Theorem 7.2 (`example.tex:933–937`) -/

/-- **Theorem 7.2** (`example.tex:933–937`): on a finite world space $\Omega$, if every agent's
tolerance satisfies $n_i \ge n^*_{i, P}$ and $\mathbf{C}(P) \ne \varnothing$, then there is an
attestation protocol solving coordinated attack for $P$ with success set $\mathbf{C}(P)$, and
$\mathbf{L}(P) = \mathbf{C}(P)$. -/
theorem coordinatedAttack_cikOp_of_minDiffOpenIndex_le {Ω : Type u} {Agent : Type v}
    [Finite Ω] [Nonempty Agent] (F : InductiveFrame Ω Agent) (P : Set Ω)
    (htol : ∀ i : Agent, F.minDiffOpenIndex i P ≤ F.tolerance i)
    (hne : (F.cikOp P).Nonempty) :
    (∃ s : AttestationProtocol F, SolvesCoordinatedAttack F P s ∧
        AttestationProtocol.successSet s = F.cikOp P) ∧
      F.lewisCIKOp P = F.cikOp P := by
  have hC_sub_P : F.cikOp P ⊆ P := (F.cikOp_eq_cikStep P).subset.trans inter_subset_left
  have hC_open : ∀ i : Agent,
      @Topology.IsDiffOpen Ω (F.basis i).topology (F.tolerance i + 1) (F.cikOp P) := by
    intro i
    let _ := (F.basis i).topology
    exact (F.isDiffOpen_succ_minDiffOpenIndex i P).mono (Nat.succ_le_succ (htol i))
  have hex : ∃ s : AttestationProtocol F,
      SolvesCoordinatedAttack F P s ∧ AttestationProtocol.successSet s = F.cikOp P :=
    (coordinatedAttack_iff F P (F.cikOp P)).mpr ⟨hne, hC_sub_P, hC_open⟩
  obtain ⟨s, hsol, hsucc⟩ := hex
  refine ⟨⟨s, hsol, hsucc⟩, Subset.antisymm (F.lewisCIKOp_subset_cikOp P) ?_⟩
  rw [← hsucc]
  exact successSet_subset_lewisCIKOp F P s hsol

/-- **Theorem 7.2 (unconditional equality $\mathbf{L}(P) = \mathbf{C}(P)$)**
(`example.tex:933–937`): on a finite world space $\Omega$, if every agent's tolerance satisfies
$n_i \ge n^*_{i, P}$, then $\mathbf{L}(P) = \mathbf{C}(P)$ even when $\mathbf{C}(P) =
  \varnothing$. -/
theorem InductiveFrame.lewisCIKOp_eq_cikOp_of_minDiffOpenIndex_le {Ω : Type u} {Agent : Type v}
    [Finite Ω] [Nonempty Agent] (F : InductiveFrame Ω Agent) (P : Set Ω)
    (htol : ∀ i : Agent, F.minDiffOpenIndex i P ≤ F.tolerance i) :
    F.lewisCIKOp P = F.cikOp P := by
  by_cases hne : (F.cikOp P).Nonempty
  · exact (coordinatedAttack_cikOp_of_minDiffOpenIndex_le F P htol hne).2
  · exact Subset.antisymm (F.lewisCIKOp_subset_cikOp P) (fun _ h ↦ False.elim (hne ⟨_, h⟩))

/-- **Theorem 7.2 (positive-tolerance threshold / Footnote 12)** (`example.tex:933–937`): on a
finite world space $\Omega$, given any positive-tolerance reference frame $\mathcal{F}_0$ and
any tolerance profile `tol` with $\max(1, n^*_{i, P}) \le \mathrm{tol}(i)$ for all $i$,
$\mathbf{C}(P)$ agrees on $\mathcal{F}_0[\mathrm{tol}]$ and $\mathcal{F}_0$, and whenever
$\mathbf{C}(P) \ne \varnothing$, $\mathcal{F}_0[\mathrm{tol}]$ admits an attestation protocol
solving coordinated attack for $P$ with success set $\mathbf{C}(P)$ and satisfies
$\mathbf{L}(P) = \mathbf{C}(P)$. -/
theorem coordinatedAttack_cikOp_of_pos_tolerance_threshold {Ω : Type u} {Agent : Type v}
    [Finite Ω] [Nonempty Agent] (F₀ : InductiveFrame Ω Agent) (P : Set Ω)
    (hpos : ∀ i : Agent, 0 < F₀.tolerance i) (tol : Agent → ℕ)
    (htol : ∀ i : Agent, max 1 (F₀.minDiffOpenIndex i P) ≤ tol i) :
    (F₀.withTolerance tol).cikOp P = F₀.cikOp P ∧
      ((F₀.cikOp P).Nonempty →
        (∃ s : AttestationProtocol (F₀.withTolerance tol),
          SolvesCoordinatedAttack (F₀.withTolerance tol) P s ∧
            AttestationProtocol.successSet s = (F₀.withTolerance tol).cikOp P) ∧
          (F₀.withTolerance tol).lewisCIKOp P = (F₀.withTolerance tol).cikOp P) := by
  have hpos_tol : ∀ i : Agent, 0 < (F₀.withTolerance tol).tolerance i := fun i ↦ by
    rw [InductiveFrame.withTolerance_tolerance]
    exact lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans (htol i))
  have hcik_eq : (F₀.withTolerance tol).cikOp P = F₀.cikOp P :=
    InductiveFrame.cikOp_eq_of_pos_tolerance (F₀.withTolerance_basis tol) hpos_tol hpos P
  refine ⟨hcik_eq, fun hne ↦ ?_⟩
  have htol' : ∀ i : Agent,
      (F₀.withTolerance tol).minDiffOpenIndex i P ≤ (F₀.withTolerance tol).tolerance i := by
    intro i
    have hidx_le : (F₀.withTolerance tol).minDiffOpenIndex i P ≤ F₀.minDiffOpenIndex i P := by
      refine (F₀.withTolerance tol).minDiffOpenIndex_le i P ?_
      rw [InductiveFrame.withTolerance_basis, hcik_eq]
      exact F₀.isDiffOpen_succ_minDiffOpenIndex i P
    rw [InductiveFrame.withTolerance_tolerance]
    exact hidx_le.trans ((le_max_right 1 _).trans (htol i))
  exact coordinatedAttack_cikOp_of_minDiffOpenIndex_le (F₀.withTolerance tol) P htol'
    (hcik_eq ▸ hne)

/-! ### Non-Vacuity Witness (`aliceBobFrame`, `aliceBobTarget`) -/

private lemma aliceBobTarget_nonempty_and_ssubset :
    aliceBobTarget.Nonempty ∧ aliceBobTarget ⊂ Set.univ := by
  have hA1 :
      (aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget = ({2} : Set (Fin 3)) :=
    aliceBob_diagram_example.2.1
  have hP_ne : aliceBobTarget.Nonempty := by
    have h2 : (2 : Fin 3) ∈ (aliceBobFrame 1 1).hasReasonOp false aliceBobTarget aliceBobTarget :=
      hA1.symm ▸ mem_singleton 2
    obtain ⟨E, hEw, hYes⟩ := ((aliceBobFrame 1 1).mem_reasonOp_iff false aliceBobTarget 2).mp
      ((aliceBobFrame 1 1).hasReasonOp_subset_reasonOp false aliceBobTarget aliceBobTarget h2)
    have hE_mem := (((aliceBobFrame 1 1).basis false).mem_setsAt_iff 2 E).mp hEw
    obtain ⟨x, hxP, _⟩ := givesReasonYes_inter_nonempty _ hE_mem.1 hYes
    exact ⟨x, hxP⟩
  have hP_ssub : aliceBobTarget ⊂ Set.univ := by
    refine ssubset_univ_iff.mpr fun huniv ↦ ?_
    have hEq : (aliceBobFrame 1 1).hasReasonOp false Set.univ Set.univ = ({2} : Set (Fin 3)) := by
      simpa [huniv] using hA1
    have hUniv :
        (aliceBobFrame 1 1).hasReasonOp false Set.univ Set.univ = Set.univ := by
      rw [InductiveFrame.hasReasonOp_def, InductiveFrame.reasonOp_univ,
        InductiveFrame.indicatesOp_univ, inter_univ]
    have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hEq ▸ hUniv.symm ▸ mem_univ 0
    simp at h0
  exact ⟨hP_ne, hP_ssub⟩

/-- Non-vacuity check for Section 7 on a finite two-agent frame (`Fin 3`, `Bool`, proper
non-empty target $P \subset \Omega$, realized via `aliceBobFrame 2 1` and `aliceBobTarget` from
`Diagram.png`): coordinated attack for $P$ is solvable with success set $\mathbf{C}(P)$, and
$\mathbf{L}(P) = \mathbf{C}(P)$ holds. -/
theorem coordinatedAttack_witness :
    ∃ (F : InductiveFrame (Fin 3) Bool) (P : Set (Fin 3)),
      P.Nonempty ∧ P ⊂ Set.univ ∧
      (∃ s : AttestationProtocol F,
        SolvesCoordinatedAttack F P s ∧ AttestationProtocol.successSet s = F.cikOp P) ∧
      F.lewisCIKOp P = F.cikOp P := by
  have hdiag := aliceBob_diagram_example
  have hfix : aliceBobTarget =
      aliceBobTarget ∩ (aliceBobFrame 2 1).generatesCIKOp aliceBobTarget aliceBobTarget :=
    hdiag.2.2.2.2.2.2.2.2.1.symm
  have hcik : (aliceBobFrame 2 1).cikOp aliceBobTarget = aliceBobTarget :=
    hdiag.2.2.2.2.2.2.2.2.2 2 1 (by decide) (by decide)
  obtain ⟨hP_ne, hP_ssub⟩ := aliceBobTarget_nonempty_and_ssubset
  have hopen := (isDiffOpen_succ_subset_iff_fixpoint_generatesCIKOp (aliceBobFrame 2 1)
    aliceBobTarget aliceBobTarget).mpr hfix
  have hsol : ∃ s : AttestationProtocol (aliceBobFrame 2 1),
      SolvesCoordinatedAttack (aliceBobFrame 2 1) aliceBobTarget s ∧
        AttestationProtocol.successSet s = (aliceBobFrame 2 1).cikOp aliceBobTarget := by
    rw [hcik]
    exact (coordinatedAttack_iff (aliceBobFrame 2 1) aliceBobTarget aliceBobTarget).mpr
      ⟨hP_ne, hopen.1, hopen.2⟩
  refine ⟨aliceBobFrame 2 1, aliceBobTarget, hP_ne, hP_ssub, hsol, ?_⟩
  refine Subset.antisymm ((aliceBobFrame 2 1).lewisCIKOp_subset_cikOp aliceBobTarget) ?_
  rw [hcik]
  intro w hw
  exact ((aliceBobFrame 2 1).mem_lewisCIKOp_iff aliceBobTarget w).mpr
    ⟨aliceBobTarget, hw, (hfix ▸ hw).2⟩

/-- Sharpness witness from `Diagram.png` (`aliceBobFrame 1 1` and `aliceBobTarget`): there exist a
finite frame and proper non-empty target $P \subset \Omega$ with $\mathbf{C}(P)$ non-empty,
yet $\mathbf{L}(P) = \varnothing \ne \mathbf{C}(P)$ and no attestation protocol solves
coordinated attack for $P$. -/
theorem coordinatedAttack_impossibility_witness :
    ∃ (F : InductiveFrame (Fin 3) Bool) (P : Set (Fin 3)),
      P.Nonempty ∧ P ⊂ Set.univ ∧ (F.cikOp P).Nonempty ∧
      F.lewisCIKOp P = ∅ ∧ F.lewisCIKOp P ≠ F.cikOp P ∧
      ¬ ∃ s : AttestationProtocol F, SolvesCoordinatedAttack F P s := by
  have hdiag := aliceBob_diagram_example
  have hL1 : ∀ W : Set (Fin 3),
      W ∩ (aliceBobFrame 1 1).generatesCIKOp W aliceBobTarget = ∅ :=
    hdiag.2.2.2.2.1
  have hcik1 : (aliceBobFrame 1 1).cikOp aliceBobTarget = aliceBobTarget :=
    hdiag.2.2.2.2.2.2.2.2.2 1 1 (by decide) (by decide)
  obtain ⟨hP_ne, hP_ssub⟩ := aliceBobTarget_nonempty_and_ssubset
  have hlewis_empty : (aliceBobFrame 1 1).lewisCIKOp aliceBobTarget = ∅ := by
    ext w
    simp only [InductiveFrame.mem_lewisCIKOp_iff, mem_empty_iff_false, iff_false, not_exists]
    intro W hw
    have hw_empty : w ∈ (∅ : Set (Fin 3)) := (hL1 W) ▸ hw
    exact hw_empty
  have hne_cik : (aliceBobFrame 1 1).lewisCIKOp aliceBobTarget ≠
      (aliceBobFrame 1 1).cikOp aliceBobTarget := by
    rw [hlewis_empty, hcik1]
    intro h
    obtain ⟨x, hx⟩ := hP_ne
    rw [← h] at hx
    exact hx
  have hno_sol : ¬ ∃ s : AttestationProtocol (aliceBobFrame 1 1),
      SolvesCoordinatedAttack (aliceBobFrame 1 1) aliceBobTarget s := by
    rintro ⟨s, hsol⟩
    have hsub := successSet_subset_lewisCIKOp (aliceBobFrame 1 1) aliceBobTarget s hsol
    rw [hlewis_empty] at hsub
    obtain ⟨w, hw⟩ := hsol.nontriviality
    exact hsub hw
  have hcik_ne : ((aliceBobFrame 1 1).cikOp aliceBobTarget).Nonempty := by
    rw [hcik1]
    exact hP_ne
  exact ⟨aliceBobFrame 1 1, aliceBobTarget, hP_ne, hP_ssub, hcik_ne,
    hlewis_empty, hne_cik, hno_sol⟩

/-- Arbitrary-switching-tolerance jump for Lewisian common inductive knowledge
$\mathbf{L}(P_N)$ on `genAliceBobFrame N hN nA nB` (`example.tex:581`):
$\mathbf{L}(P_N) = \emptyset$ for all $1 \le n_a \le N$ and $\mathbf{L}(P_N) = P_N$ for all
$n_a \ge N + 1$ ($n_b \ge 1$). -/
theorem aliceBob_arbitrary_tolerance_shift_lewisCIKOp (N : ℕ) (hN : 1 ≤ N) :
    (∀ nA nB : ℕ, 1 ≤ nA → nA ≤ N → 1 ≤ nB →
      (genAliceBobFrame N hN nA nB).lewisCIKOp (genAliceBobTarget N) = ∅) ∧
    (∀ nA nB : ℕ, N + 1 ≤ nA → 1 ≤ nB →
      (genAliceBobFrame N hN nA nB).lewisCIKOp (genAliceBobTarget N) = genAliceBobTarget N) := by
  have hshift := aliceBob_arbitrary_tolerance_shift N hN
  refine ⟨fun nA nB hnA hnA_le hnB ↦ ?_, fun nA nB hnA hnB ↦ ?_⟩
  · ext w
    simp only [InductiveFrame.mem_lewisCIKOp_iff, mem_empty_iff_false, iff_false, not_exists]
    intro W hw
    have hw_empty : w ∈ (∅ : Set (Fin (N + 2))) :=
      (hshift.2.2.1 nA nB hnA hnA_le hnB W) ▸ hw
    exact hw_empty
  · refine Subset.antisymm ?_ ?_
    · calc (genAliceBobFrame N hN nA nB).lewisCIKOp (genAliceBobTarget N)
        _ ⊆ (genAliceBobFrame N hN nA nB).cikOp (genAliceBobTarget N) :=
          (genAliceBobFrame N hN nA nB).lewisCIKOp_subset_cikOp (genAliceBobTarget N)
        _ = genAliceBobTarget N := hshift.2.2.2.2 nA nB (by omega) hnB
    · intro w hw
      have hw' : w ∈ genAliceBobTarget N ∩
          (genAliceBobFrame N hN nA nB).generatesCIKOp
            (genAliceBobTarget N) (genAliceBobTarget N) := by
        rwa [hshift.2.2.2.1 nA nB hnA hnB]
      exact ((genAliceBobFrame N hN nA nB).mem_lewisCIKOp_iff (genAliceBobTarget N) w).mpr
        ⟨genAliceBobTarget N, hw'⟩

/-- Sharpness of the multi-agent tolerance condition in Theorem 7.2 and Footnote 12
(`example.tex:933`): over $\Omega = \mathrm{Fin}\, 3$ with two agents (`Bool`), holding Alice's
tolerance at $1$ while varying Bob's tolerance $n_b \ge 1$ yields infinitely many frames with
$\mathbf{L}(P) \ne \mathbf{C}(P)$ (demonstrating why Theorem 7.2 / Footnote 12 requires every
agent's tolerance $n_i$ to be sufficiently high). -/
theorem infinite_frames_lewisCIKOp_ne_cikOp :
    Set.Infinite {F : InductiveFrame (Fin 3) Bool |
      F.lewisCIKOp (genAliceBobTarget 1) ≠ F.cikOp (genAliceBobTarget 1)} := by
  have hshift := aliceBob_arbitrary_tolerance_shift 1 le_rfl
  have hlewis := (aliceBob_arbitrary_tolerance_shift_lewisCIKOp 1 le_rfl).1
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ genAliceBobFrame 1 le_rfl 1 (n + 1)) ?_ ?_
  · intro m n hmn
    have htol := congrArg (fun F ↦ F.tolerance true) hmn
    simp only [genAliceBobFrame_tolerance_true] at htol
    omega
  · intro n
    rw [mem_ofPred_eq, hlewis 1 (n + 1) le_rfl le_rfl (Nat.succ_pos n),
      hshift.2.2.2.2 1 (n + 1) le_rfl (Nat.succ_pos n)]
    intro h
    obtain ⟨w, hw⟩ := hshift.1
    rw [← h] at hw
    exact hw

end Papers.arxiv_2602_06927
