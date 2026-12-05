module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Sandeep Damera, John S. Baras,
   "Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control", arXiv:2607.12742,
   https://arxiv.org/abs/2607.12742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Bimatrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2607_12742.PassivePhase
public import Papers.arxiv_2607_12742.PrecisionWindow
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2: The Active Re-Keying Stackelberg Game

Formalizes Section 6.3 (`apte:subsec:flipit`, equations `apte:eq:compromise`, `apte:eq:payoffs`,
`apte:eq:tstar`, Figure 2 `apte:fig:decisionmatrix`), Section 6.5 (`apte:subsec:phase2_scope`),
and the Figure 3(b) leakage ledger (`apte:fig:regimemap`) of Damera and Baras,
*Stability Buys Time: A Re-Keying Game for Encrypted Multi-Agent Control* (`arXiv:2607.12742`).

Connects finite-grid instances directly to upstream `Cslib.GameTheory.BimatrixGame`.

## Main definitions

- `Posture`: adversary posture $a \in \{\mathrm{p}, \mathrm{s}, \mathrm{g}\}$ (passive,
  stealthy-active, aggressive-active).
- `RekeyingGame`: full parameter specification for the Phase-2 Stackelberg re-keying game.
- `RekeyingGame.compromiseIndicator`, `RekeyingGame.defenderPayoff`,
  `RekeyingGame.adversaryPayoff`: compromise indicator (`apte:eq:compromise`) and leader/follower
  payoffs (`apte:eq:payoffs`).
- `RekeyingGame.IsAdversaryBestResponse`, `RekeyingGame.IsStackelbergEquilibrium`,
  `RekeyingGame.IsNatStackelbergEquilibrium`: Stackelberg equilibrium predicates on finite cadence
  grids and positive integer cycles.
- `RekeyingGame.safeCadenceSet`, `RekeyingGame.optimalCadence`: safe cadence band
  $\{T \in \mathcal{T} : a_s T < Q_{\mathrm{break}}\}$ and equilibrium cadence $T^\star$
  (`apte:eq:tstar`).
- `RekeyingGame.toBimatrixGame`: canonical `Cslib.GameTheory.BimatrixGame` representation on any
  finite cadence grid.

## Main results

- `aggressive_strictly_dominated`: detection strictly dominates aggressive manipulation in every
  topology (`main.tex:444`).
- `adversary_bestResponse_of_safe`, `adversary_bestResponse_of_stealth_band`,
  `adversary_bestResponse_of_passive_band`, `compromise_at_bestResponse_iff`: complete follower
  best-response characterization showing compromise occurs iff $a_s T \ge Q_{\mathrm{break}}$.
- `stackelberg_equilibrium_eq_tstar`: exact uniqueness of the Stackelberg equilibrium
  $(T^\star, \mathrm{p})$ on any finite positive cadence grid (`apte:eq:tstar`).
- `stackelberg_equilibrium_nat_cycles`: exact closed-form discrete-cycle equilibrium
  $T^\star = \lceil Q_{\mathrm{break}} / a_s \rceil - 1$.
- `bimatrix_pureBestResponse₂_iff`: equivalence with `Cslib.GameTheory.BimatrixGame`.
- `optimalCadence_mono_qBreak`, `optimalCadence_mono_sigmaMax`: cross-topology equilibrium
  ordering independent of the stealthy acceleration magnitude $a_s$ (`main.tex:442, 461`).
- `value_of_detection_cadence_ge`: detection expands the defender's safe cadence band relative to
  an undetected aggressive adversary (`main.tex:444`).
- `per_topology_equilibrium_instantiation`, `ring_leakage_ledger_behavior`: exact verification
  of the torus (200), ring (600), and complete (1500) Stackelberg equilibria at $\Delta = 2^{37}$
  and the Figure 3(b) ring ledger.
-/

public section

namespace Papers.arxiv_2607_12742

section GameDefs

/-- Adversary posture $a \in \{\mathrm{p}, \mathrm{s}, \mathrm{g}\}$ in Phase 2
(`apte:subsec:flipit`, `main.tex:426`). -/
inductive Posture where
  /-- Passive eavesdropping ($\lambda_{\mathrm{p}} = 1$, $p_{\mathrm{p}} = \alpha$). -/
  | passive
  /-- Stealthy active manipulation ($\lambda_{\mathrm{s}} = a_s > 1$,
  $p_{\mathrm{s}} \in (\alpha, 1)$). -/
  | stealthy
  /-- Aggressive active manipulation ($\lambda_{\mathrm{g}} = a_g > a_s$,
  $p_{\mathrm{g}} = 1$, foiled by the detector). -/
  | aggressive
  deriving DecidableEq

/-- Canonical finite enumeration of the three adversary postures. -/
instance instFintypePosture : Fintype Posture where
  elems := {.passive, .stealthy, .aggressive}
  complete := by
    intro a
    cases a <;> simp

/-- Parameterization of the Phase-2 Stackelberg re-keying game (`apte:subsec:flipit`,
`main.tex:426–440`). -/
@[ext]
structure RekeyingGame where
  /-- Key-recovery observation threshold $Q_{\mathrm{break}}(\sigma_{\max})$. -/
  qBreak : ℝ
  /-- Stealthy-active per-cycle leakage acceleration $a_s > 1$. -/
  stealthRate : ℝ
  /-- Aggressive-active per-cycle leakage acceleration $a_g > a_s$. -/
  aggressiveRate : ℝ
  /-- Detector false-alarm probability $\alpha$ under passive eavesdropping. -/
  falseAlarmProb : ℝ
  /-- Per-epoch detection probability $p_s$ under stealthy manipulation. -/
  stealthDetectProb : ℝ
  /-- Defender's loss $L_{\mathrm{key}}$ from key compromise. -/
  keyLoss : ℝ
  /-- Adversary's value $V_{\mathrm{key}}$ from key compromise. -/
  keyValue : ℝ
  /-- Disruption cost $c_{\mathrm{rk}}$ per re-key (mission cost scales as $c_{\mathrm{rk}}/T$). -/
  rekeyCost : ℝ
  /-- Adversary's penalty $c_{\mathrm{det}}$ upon detection. -/
  detectPenalty : ℝ

namespace RekeyingGame

/-- Replace the recovery threshold $Q_{\mathrm{break}}$ while keeping all threat-model and cost
parameters fixed across topologies (`main.tex:442, 461`). -/
def withQBreak (G : RekeyingGame) (Q : ℝ) : RekeyingGame :=
  { G with qBreak := Q }

/-- Per-cycle leakage rate $\lambda_a \in \{1, a_s, a_g\}$ (`main.tex:426`). -/
def leakageRate (G : RekeyingGame) : Posture → ℝ
  | .passive => 1
  | .stealthy => G.stealthRate
  | .aggressive => G.aggressiveRate

/-- Per-epoch detection probability $p_a \in \{\alpha, p_s, 1\}$ (`main.tex:426`). -/
def detectProb (G : RekeyingGame) : Posture → ℝ
  | .passive => G.falseAlarmProb
  | .stealthy => G.stealthDetectProb
  | .aggressive => 1

/-- Compromise indicator $\mathcal{K}(T, a)$ (`apte:eq:compromise`, `main.tex:429`):
$\mathbf{1}[\lambda_a T \ge Q_{\mathrm{break}}]$ for $a \in \{\mathrm{p}, \mathrm{s}\}$, and
$0$ for $a = \mathrm{g}$ because detection forces an unscheduled reset before recovery. -/
noncomputable def compromiseIndicator (G : RekeyingGame) (T : ℝ) : Posture → ℝ
  | .passive => if G.qBreak ≤ T then 1 else 0
  | .stealthy => if G.qBreak ≤ G.stealthRate * T then 1 else 0
  | .aggressive => 0

/-- Defender (leader) payoff $U_D(T, a) = -L_{\mathrm{key}} \mathcal{K}(T, a) - c_{\mathrm{rk}}/T$
(`apte:eq:payoffs`, `main.tex:434`). -/
noncomputable def defenderPayoff (G : RekeyingGame) (T : ℝ) (a : Posture) : ℝ :=
  -G.keyLoss * G.compromiseIndicator T a - G.rekeyCost / T

/-- Adversary (follower) payoff $U_A(T, a) = V_{\mathrm{key}} \mathcal{K}(T, a) -
c_{\mathrm{det}} p_a$ (`apte:eq:payoffs`, `main.tex:434`). -/
noncomputable def adversaryPayoff (G : RekeyingGame) (T : ℝ) (a : Posture) : ℝ :=
  G.keyValue * G.compromiseIndicator T a - G.detectPenalty * G.detectProb a

/-- Follower best-response predicate against a committed blind re-key cadence `T`. -/
def IsAdversaryBestResponse (G : RekeyingGame) (T : ℝ) (a : Posture) : Prop :=
  ∀ a' : Posture, G.adversaryPayoff T a' ≤ G.adversaryPayoff T a

/-- Stackelberg equilibrium predicate on a finite cadence grid `grid`: `Tstar ∈ grid`, `astar` is
a follower best response to `Tstar`, and `(Tstar, astar)` maximizes defender payoff over every
`T ∈ grid` and every follower best response `a` to `T`. -/
def IsStackelbergEquilibrium (G : RekeyingGame) (grid : Finset ℝ)
    (Tstar : ℝ) (astar : Posture) : Prop :=
  Tstar ∈ grid ∧
  G.IsAdversaryBestResponse Tstar astar ∧
  ∀ T ∈ grid, ∀ a : Posture, G.IsAdversaryBestResponse T a →
    G.defenderPayoff T a ≤ G.defenderPayoff Tstar astar

/-- Stackelberg equilibrium predicate over discrete positive integer cycle cadences `T ≥ 1`. -/
def IsNatStackelbergEquilibrium (G : RekeyingGame) (Tstar : ℕ) (astar : Posture) : Prop :=
  1 ≤ Tstar ∧
  G.IsAdversaryBestResponse (Tstar : ℝ) astar ∧
  ∀ T : ℕ, 1 ≤ T → ∀ a : Posture, G.IsAdversaryBestResponse (T : ℝ) a →
    G.defenderPayoff (T : ℝ) a ≤ G.defenderPayoff (Tstar : ℝ) astar

/-- Set of safe cadences on a grid `grid` denying stealthy compromise:
$\{T \in \mathcal{T} : a_s T < Q_{\mathrm{break}}\}$ (`apte:eq:tstar`, `main.tex:439`). -/
def safeCadenceSet (G : RekeyingGame) (grid : Finset ℝ) : Set ℝ :=
  {T : ℝ | T ∈ grid ∧ G.stealthRate * T < G.qBreak}

/-- Laziest safe cadence $T^\star = \max\{T \in \mathcal{T} : a_s T < Q_{\mathrm{break}}\}$
defined via `sSup` on `safeCadenceSet G grid` (`apte:eq:tstar`, `main.tex:439`). -/
noncomputable def optimalCadence (G : RekeyingGame) (grid : Finset ℝ) : ℝ :=
  sSup (G.safeCadenceSet grid)

/-- Laziest safe positive integer cycle cadence $T^\star = \lceil Q_{\mathrm{break}} / a_s \rceil
- 1$ (`apte:eq:tstar`, `main.tex:426, 439`). -/
noncomputable def optimalNatCadence (G : RekeyingGame) : ℕ :=
  Nat.ceil (G.qBreak / G.stealthRate) - 1

/-- Set of cadences safe against an undetected aggressive adversary ($\lambda_g T <
Q_{\mathrm{break}}$), used to quantify the value of residual detection (`main.tex:444`). -/
def noDetectorSafeCadenceSet (G : RekeyingGame) (grid : Finset ℝ) : Set ℝ :=
  {T : ℝ | T ∈ grid ∧ G.aggressiveRate * T < G.qBreak}

/-- Laziest safe cadence in the absence of a residual detector (`main.tex:444`). -/
noncomputable def noDetectorOptimalCadence (G : RekeyingGame) (grid : Finset ℝ) : ℝ :=
  sSup (G.noDetectorSafeCadenceSet grid)

/-- Canonical `Cslib.GameTheory.BimatrixGame` on any finite indexed cadence grid
`grid : Fin k → ℝ` (`apte:fig:decisionmatrix`, `main.tex:442–450`). -/
noncomputable def toBimatrixGame {k : ℕ} (G : RekeyingGame) (grid : Fin k → ℝ) :
    Cslib.GameTheory.BimatrixGame (Fin k) Posture where
  A := fun i a ↦ G.defenderPayoff (grid i) a
  B := fun i a ↦ G.adversaryPayoff (grid i) a

/-- Helper: `compromiseIndicator` is always nonnegative. -/
theorem compromiseIndicator_nonneg (G : RekeyingGame) (T : ℝ) (a : Posture) :
    0 ≤ G.compromiseIndicator T a := by
  cases a <;> unfold compromiseIndicator <;> split_ifs <;> norm_num

/-- **Strict dominance of the aggressive posture** (`apte:subsec:flipit`, `main.tex:436, 444`):
whenever $V_{\mathrm{key}} \ge 0$, $c_{\mathrm{det}} > 0$, $\alpha < 1$, and $p_s < 1$,
aggressive manipulation is strictly dominated by both passive and stealthy postures for every
cadence $T$, and is never a best response. -/
theorem aggressive_strictly_dominated (G : RekeyingGame)
    (hV : 0 ≤ G.keyValue) (hcd : 0 < G.detectPenalty)
    (hα : G.falseAlarmProb < 1) (hps : G.stealthDetectProb < 1) (T : ℝ) :
    G.adversaryPayoff T .aggressive < G.adversaryPayoff T .passive ∧
    G.adversaryPayoff T .aggressive < G.adversaryPayoff T .stealthy ∧
    ¬ G.IsAdversaryBestResponse T .aggressive := by
  have h1 : G.adversaryPayoff T .aggressive < G.adversaryPayoff T .passive := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [mul_zero, zero_sub, mul_one]
    have hv : 0 ≤ G.keyValue * (if G.qBreak ≤ T then (1 : ℝ) else 0) := by
      split_ifs <;> nlinarith
    nlinarith
  have h2 : G.adversaryPayoff T .aggressive < G.adversaryPayoff T .stealthy := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [mul_zero, zero_sub, mul_one]
    have hv : 0 ≤ G.keyValue * (if G.qBreak ≤ G.stealthRate * T then (1 : ℝ) else 0) := by
      split_ifs <;> nlinarith
    nlinarith
  refine ⟨h1, h2, fun hbr ↦ ?_⟩
  have hle := hbr .passive
  linarith

/-- Follower best response in the safe band ($a_s T < Q_{\mathrm{break}}$): passive eavesdropping
is the unique best response (with zero compromise). -/
theorem adversary_bestResponse_of_safe (G : RekeyingGame)
    (has : 1 < G.stealthRate) (hV : 0 ≤ G.keyValue) (hcd : 0 < G.detectPenalty)
    (hαps : G.falseAlarmProb < G.stealthDetectProb) (hps : G.stealthDetectProb < 1)
    {T : ℝ} (hT : 0 < T) (hsafe : G.stealthRate * T < G.qBreak) (a : Posture) :
    G.IsAdversaryBestResponse T a ↔ a = .passive := by
  have hT_lt : T < G.qBreak := by nlinarith
  have hp_pay : G.adversaryPayoff T .passive = -G.detectPenalty * G.falseAlarmProb := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [not_le_of_gt hT_lt, ↓reduceIte]
    ring
  have hs_pay : G.adversaryPayoff T .stealthy = -G.detectPenalty * G.stealthDetectProb := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [not_le_of_gt hsafe, ↓reduceIte]
    ring
  have hg_lt := (G.aggressive_strictly_dominated hV hcd (hαps.trans hps) hps T).1
  have hs_lt : G.adversaryPayoff T .stealthy < G.adversaryPayoff T .passive := by
    rw [hp_pay, hs_pay]
    nlinarith
  constructor
  · intro hbr
    cases a with
    | passive => rfl
    | stealthy => linarith [hbr .passive]
    | aggressive => linarith [hbr .passive]
  · rintro rfl a'
    cases a' with
    | passive => exact le_rfl
    | stealthy => exact hs_lt.le
    | aggressive => exact hg_lt.le

/-- Follower best response in the stealthy compromise band
($Q_{\mathrm{break}} / a_s \le T < Q_{\mathrm{break}}$): whenever the key value exceeds the
incremental stealthy detection cost ($V_{\mathrm{key}} > c_{\mathrm{det}} (p_s - \alpha)$),
stealthy manipulation is the unique best response and compromises the key. -/
theorem adversary_bestResponse_of_stealth_band (G : RekeyingGame)
    (hcd : 0 < G.detectPenalty) (hαps : G.falseAlarmProb < G.stealthDetectProb)
    (hps : G.stealthDetectProb < 1)
    (hVdom : G.detectPenalty * (G.stealthDetectProb - G.falseAlarmProb) < G.keyValue)
    {T : ℝ} (hstealth : G.qBreak ≤ G.stealthRate * T) (hpass : T < G.qBreak) (a : Posture) :
    G.IsAdversaryBestResponse T a ↔ a = .stealthy := by
  have hV_pos : 0 < G.keyValue := by nlinarith
  have hp_pay : G.adversaryPayoff T .passive = -G.detectPenalty * G.falseAlarmProb := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [not_le_of_gt hpass, ↓reduceIte]
    ring
  have hs_pay : G.adversaryPayoff T .stealthy =
      G.keyValue - G.detectPenalty * G.stealthDetectProb := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [hstealth, ↓reduceIte]
    ring
  have hp_lt : G.adversaryPayoff T .passive < G.adversaryPayoff T .stealthy := by
    rw [hp_pay, hs_pay]
    nlinarith
  have hg_lt := (G.aggressive_strictly_dominated hV_pos.le hcd (hαps.trans hps) hps T).2.1
  constructor
  · intro hbr
    cases a with
    | passive => linarith [hbr .stealthy]
    | stealthy => rfl
    | aggressive => linarith [hbr .stealthy]
  · rintro rfl a'
    cases a' with
    | passive => exact hp_lt.le
    | stealthy => exact le_rfl
    | aggressive => exact hg_lt.le

/-- Follower best response in the passive compromise band ($Q_{\mathrm{break}} \le T$): passive
eavesdropping already compromises the key with lower detection probability than stealthy
manipulation, so passive is the unique best response (with compromise indicator `1`). -/
theorem adversary_bestResponse_of_passive_band (G : RekeyingGame)
    (has : 1 < G.stealthRate) (hV : 0 ≤ G.keyValue) (hcd : 0 < G.detectPenalty)
    (hαps : G.falseAlarmProb < G.stealthDetectProb) (hps : G.stealthDetectProb < 1)
    {T : ℝ} (hT : 0 < T) (hpass : G.qBreak ≤ T) (a : Posture) :
    G.IsAdversaryBestResponse T a ↔ a = .passive := by
  have hstealth : G.qBreak ≤ G.stealthRate * T := by nlinarith
  have hp_pay : G.adversaryPayoff T .passive =
      G.keyValue - G.detectPenalty * G.falseAlarmProb := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [hpass, ↓reduceIte]
    ring
  have hs_pay : G.adversaryPayoff T .stealthy =
      G.keyValue - G.detectPenalty * G.stealthDetectProb := by
    unfold adversaryPayoff compromiseIndicator detectProb
    simp only [hstealth, ↓reduceIte]
    ring
  have hs_lt : G.adversaryPayoff T .stealthy < G.adversaryPayoff T .passive := by
    rw [hp_pay, hs_pay]
    nlinarith
  have hg_lt := (G.aggressive_strictly_dominated hV hcd (hαps.trans hps) hps T).1
  constructor
  · intro hbr
    cases a with
    | passive => rfl
    | stealthy => linarith [hbr .passive]
    | aggressive => linarith [hbr .passive]
  · rintro rfl a'
    cases a' with
    | passive => exact le_rfl
    | stealthy => exact hs_lt.le
    | aggressive => exact hg_lt.le

/-- Unified best-response compromise characterization (`apte:subsec:flipit`, `main.tex:436`):
against any follower best response `a` at positive cadence `T`, key compromise occurs iff
$a_s T \ge Q_{\mathrm{break}}$. -/
theorem compromise_at_bestResponse_iff (G : RekeyingGame)
    (has : 1 < G.stealthRate) (hcd : 0 < G.detectPenalty)
    (hαps : G.falseAlarmProb < G.stealthDetectProb) (hps : G.stealthDetectProb < 1)
    (hVdom : G.detectPenalty * (G.stealthDetectProb - G.falseAlarmProb) < G.keyValue)
    {T : ℝ} (hT : 0 < T) {a : Posture} (hbr : G.IsAdversaryBestResponse T a) :
    (G.compromiseIndicator T a = 1 ↔ G.qBreak ≤ G.stealthRate * T) ∧
    (G.compromiseIndicator T a = 0 ↔ G.stealthRate * T < G.qBreak) := by
  have hV_nonneg : 0 ≤ G.keyValue := by nlinarith
  by_cases hsafe : G.stealthRate * T < G.qBreak
  · have ha : a = .passive :=
      (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hT hsafe a).mp hbr
    subst ha
    have hT_lt : T < G.qBreak := by nlinarith
    have hK0 : G.compromiseIndicator T .passive = 0 := by
      unfold compromiseIndicator
      simp only [not_le_of_gt hT_lt, ↓reduceIte]
    rw [hK0]
    exact ⟨⟨by norm_num, fun h ↦ absurd h (not_le_of_gt hsafe)⟩,
      ⟨fun _ ↦ hsafe, fun _ ↦ rfl⟩⟩
  · push Not at hsafe
    have hK1 : G.compromiseIndicator T a = 1 := by
      by_cases hpass : T < G.qBreak
      · have ha : a = .stealthy :=
          (G.adversary_bestResponse_of_stealth_band hcd hαps hps hVdom hsafe hpass a).mp hbr
        subst ha
        unfold compromiseIndicator
        simp only [hsafe, ↓reduceIte]
      · push Not at hpass
        have ha : a = .passive :=
          (G.adversary_bestResponse_of_passive_band has hV_nonneg hcd hαps hps hT hpass a).mp hbr
        subst ha
        unfold compromiseIndicator
        simp only [hpass, ↓reduceIte]
    rw [hK1]
    exact ⟨⟨fun _ ↦ hsafe, fun _ ↦ rfl⟩,
      ⟨by norm_num, fun h ↦ absurd h (not_lt_of_ge hsafe)⟩⟩

/-- Connection to upstream `Cslib.GameTheory.BimatrixGame`: pure follower best response to row `i`
in `G.toBimatrixGame grid` coincides with `G.IsAdversaryBestResponse (grid i)`. -/
theorem bimatrix_pureBestResponse₂_iff {k : ℕ} (G : RekeyingGame) (grid : Fin k → ℝ)
    (i : Fin k) (a : Posture) :
    (G.toBimatrixGame grid).IsPureBestResponse₂ (Pi.single i (1 : ℝ)) a ↔
      G.IsAdversaryBestResponse (grid i) a := by
  rw [Cslib.GameTheory.BimatrixGame.isPureBestResponse₂_iff]
  unfold IsAdversaryBestResponse
  refine forall_congr' fun a' ↦ ?_
  have hvec : ∀ b : Posture,
      Matrix.vecMul (Pi.single i (1 : ℝ)) (G.toBimatrixGame grid).B b =
        G.adversaryPayoff (grid i) b := by
    intro b
    simp [Matrix.vecMul, dotProduct, toBimatrixGame, Pi.single_apply]
  rw [hvec a', hvec a]

end RekeyingGame

end GameDefs

section StackelbergEquilibrium

/-- On any finite grid `grid`, whenever `safeCadenceSet G grid` is nonempty, `optimalCadence G grid`
is its unique greatest element (`apte:eq:tstar`, `main.tex:439`). -/
theorem isGreatest_optimalCadence (G : RekeyingGame) (grid : Finset ℝ)
    (hne : (G.safeCadenceSet grid).Nonempty) :
    IsGreatest (G.safeCadenceSet grid) (G.optimalCadence grid) := by
  have hfin : (G.safeCadenceSet grid).Finite :=
    grid.finite_toSet.subset (fun _ h ↦ h.1)
  have hclosed : IsClosed (G.safeCadenceSet grid) := hfin.isClosed
  have hbdd : BddAbove (G.safeCadenceSet grid) := hfin.bddAbove
  exact ⟨hclosed.csSup_mem hne hbdd, fun _ h ↦ le_csSup hbdd h⟩

/-- **Stackelberg equilibrium of the active re-keying game (`apte:eq:tstar`, `main.tex:436–440`)**:
on any finite grid of positive cadences with at least one safe cadence, when key loss dominates
re-keying disruption ($L_{\mathrm{key}} > c_{\mathrm{rk}} / T^\star$) and key value exceeds the
incremental stealthy detection cost ($V_{\mathrm{key}} > c_{\mathrm{det}}(p_s - \alpha)$),
$(T^\star, \mathrm{p})$ with $T^\star = \max\{T \in \mathcal{T} : a_s T < Q_{\mathrm{break}}\}$
is the unique Stackelberg equilibrium. -/
theorem stackelberg_equilibrium_eq_tstar (G : RekeyingGame) (grid : Finset ℝ)
    (hpos : ∀ T ∈ grid, 0 < T)
    (hne : (G.safeCadenceSet grid).Nonempty)
    (has : 1 < G.stealthRate) (hcd : 0 < G.detectPenalty)
    (hαps : G.falseAlarmProb < G.stealthDetectProb) (hps : G.stealthDetectProb < 1)
    (hVdom : G.detectPenalty * (G.stealthDetectProb - G.falseAlarmProb) < G.keyValue)
    (hcrk : 0 < G.rekeyCost)
    (hLdom : G.rekeyCost / G.optimalCadence grid < G.keyLoss) :
    G.IsStackelbergEquilibrium grid (G.optimalCadence grid) .passive ∧
    ∀ T ∈ grid, ∀ a : Posture, G.IsStackelbergEquilibrium grid T a →
      T = G.optimalCadence grid ∧ a = .passive := by
  set Tstar := G.optimalCadence grid
  have hgr : IsGreatest (G.safeCadenceSet grid) Tstar := isGreatest_optimalCadence G grid hne
  have hTstar_mem : Tstar ∈ grid := hgr.1.1
  have hTstar_safe : G.stealthRate * Tstar < G.qBreak := hgr.1.2
  have hTstar_pos : 0 < Tstar := hpos Tstar hTstar_mem
  have hV_nonneg : 0 ≤ G.keyValue := by nlinarith
  have hbr_star : G.IsAdversaryBestResponse Tstar .passive :=
    (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hTstar_pos
      hTstar_safe .passive).mpr rfl
  have hK_star : G.compromiseIndicator Tstar .passive = 0 :=
    (G.compromise_at_bestResponse_iff has hcd hαps hps hVdom hTstar_pos hbr_star).2.mpr hTstar_safe
  have hUD_star : G.defenderPayoff Tstar .passive = -(G.rekeyCost / Tstar) := by
    unfold RekeyingGame.defenderPayoff
    rw [hK_star]
    ring
  have hstrict : ∀ T ∈ grid, T ≠ Tstar → ∀ a : Posture, G.IsAdversaryBestResponse T a →
      G.defenderPayoff T a < G.defenderPayoff Tstar .passive := by
    intro T hTmem hTne a hbr
    have hTpos : 0 < T := hpos T hTmem
    by_cases hsafe : G.stealthRate * T < G.qBreak
    · have hK0 : G.compromiseIndicator T a = 0 :=
        (G.compromise_at_bestResponse_iff has hcd hαps hps hVdom hTpos hbr).2.mpr hsafe
      have hTlt : T < Tstar := lt_of_le_of_ne (hgr.2 ⟨hTmem, hsafe⟩) hTne
      have hdiv : G.rekeyCost / Tstar < G.rekeyCost / T :=
        div_lt_div_of_pos_left hcrk hTpos hTlt
      rw [hUD_star]
      unfold RekeyingGame.defenderPayoff
      rw [hK0]
      linarith
    · push Not at hsafe
      have hK1 : G.compromiseIndicator T a = 1 :=
        (G.compromise_at_bestResponse_iff has hcd hαps hps hVdom hTpos hbr).1.mpr hsafe
      have hcrk_T : 0 < G.rekeyCost / T := div_pos hcrk hTpos
      rw [hUD_star]
      unfold RekeyingGame.defenderPayoff
      rw [hK1]
      linarith
  have heq_star : G.IsStackelbergEquilibrium grid Tstar .passive := by
    refine ⟨hTstar_mem, hbr_star, fun T hTmem a hbr ↦ ?_⟩
    by_cases hT : T = Tstar
    · subst hT
      have ha : a = .passive :=
        (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hTstar_pos hTstar_safe a).mp
          hbr
      subst ha
      exact le_rfl
    · exact (hstrict T hTmem hT a hbr).le
  refine ⟨heq_star, fun T hTmem a hEq ↦ ?_⟩
  have hT_eq : T = Tstar := by
    by_contra hneT
    have hlt := hstrict T hTmem hneT a hEq.2.1
    have hge := hEq.2.2 Tstar hTstar_mem .passive hbr_star
    linarith
  subst hT_eq
  exact ⟨rfl, (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hTstar_pos hTstar_safe
    a).mp hEq.2.1⟩

/-- **Discrete-cycle Stackelberg equilibrium** (`apte:eq:tstar`, `main.tex:426, 439`):
over positive integer cycle cadences $T \in \mathbb{N}_+$, whenever $a_s < Q_{\mathrm{break}}$
and $L_{\mathrm{key}} > c_{\mathrm{rk}}$ (since $T^\star \ge 1$), the unique Stackelberg
equilibrium cadence is $T^\star = \lceil Q_{\mathrm{break}} / a_s \rceil - 1$. -/
theorem stackelberg_equilibrium_nat_cycles (G : RekeyingGame)
    (has : 1 < G.stealthRate) (hfeasible : G.stealthRate < G.qBreak)
    (hcd : 0 < G.detectPenalty)
    (hαps : G.falseAlarmProb < G.stealthDetectProb) (hps : G.stealthDetectProb < 1)
    (hVdom : G.detectPenalty * (G.stealthDetectProb - G.falseAlarmProb) < G.keyValue)
    (hcrk : 0 < G.rekeyCost) (hLdom : G.rekeyCost < G.keyLoss) :
    IsGreatest {T : ℕ | 1 ≤ T ∧ G.stealthRate * (T : ℝ) < G.qBreak} G.optimalNatCadence ∧
    G.IsNatStackelbergEquilibrium G.optimalNatCadence .passive ∧
    ∀ T : ℕ, ∀ a : Posture, G.IsNatStackelbergEquilibrium T a →
      T = G.optimalNatCadence ∧ a = .passive := by
  set c : ℕ := Nat.ceil (G.qBreak / G.stealthRate)
  set Tstar : ℕ := G.optimalNatCadence
  have hTstar_def : Tstar = c - 1 := rfl
  have has_pos : 0 < G.stealthRate := by linarith
  have hratio_gt1 : 1 < G.qBreak / G.stealthRate := (one_lt_div has_pos).mpr hfeasible
  have hc_ge2 : 2 ≤ c := by
    have h1 : 1 < c := Nat.lt_ceil.mpr (by simpa using hratio_gt1)
    omega
  have hTstar_ge1 : 1 ≤ Tstar := by omega
  have hTstar_lt_c : Tstar < c := by omega
  have hTstar_safe : G.stealthRate * (Tstar : ℝ) < G.qBreak := by
    have hlt : (Tstar : ℝ) < G.qBreak / G.stealthRate := by
      have hnot : ¬ G.qBreak / G.stealthRate ≤ (Tstar : ℝ) := by
        intro hle
        have := Nat.ceil_le.mpr hle
        omega
      linarith
    exact (lt_div_iff₀ has_pos).mp hlt |> fun h ↦ by linarith
  have hmax : IsGreatest {T : ℕ | 1 ≤ T ∧ G.stealthRate * (T : ℝ) < G.qBreak} Tstar := by
    refine ⟨⟨hTstar_ge1, hTstar_safe⟩, fun T ⟨_, hTsafe⟩ ↦ ?_⟩
    have hlt_ratio : (T : ℝ) < G.qBreak / G.stealthRate :=
      (lt_div_iff₀ has_pos).mpr (by linarith)
    have hlt_c : T < c := Nat.lt_ceil.mpr hlt_ratio
    omega
  have hTstar_pos : (0 : ℝ) < (Tstar : ℝ) := by exact_mod_cast (show 0 < Tstar by omega)
  have hV_nonneg : 0 ≤ G.keyValue := by nlinarith
  have hbr_star : G.IsAdversaryBestResponse (Tstar : ℝ) .passive :=
    (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hTstar_pos hTstar_safe
      .passive).mpr rfl
  have hK_star : G.compromiseIndicator (Tstar : ℝ) .passive = 0 :=
    (G.compromise_at_bestResponse_iff has hcd hαps hps hVdom hTstar_pos hbr_star).2.mpr hTstar_safe
  have hUD_star : G.defenderPayoff (Tstar : ℝ) .passive = -(G.rekeyCost / (Tstar : ℝ)) := by
    unfold RekeyingGame.defenderPayoff
    rw [hK_star]
    ring
  have hLdom' : G.rekeyCost / (Tstar : ℝ) < G.keyLoss := by
    have hge1 : (1 : ℝ) ≤ (Tstar : ℝ) := by exact_mod_cast hTstar_ge1
    have hdiv_le : G.rekeyCost / (Tstar : ℝ) ≤ G.rekeyCost :=
      div_le_self hcrk.le hge1
    linarith
  have hstrict : ∀ T : ℕ, 1 ≤ T → T ≠ Tstar → ∀ a : Posture,
      G.IsAdversaryBestResponse (T : ℝ) a →
      G.defenderPayoff (T : ℝ) a < G.defenderPayoff (Tstar : ℝ) .passive := by
    intro T hTge1 hTne a hbr
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    by_cases hsafe : G.stealthRate * (T : ℝ) < G.qBreak
    · have hK0 : G.compromiseIndicator (T : ℝ) a = 0 :=
        (G.compromise_at_bestResponse_iff has hcd hαps hps hVdom hTpos hbr).2.mpr hsafe
      have hTle : T ≤ Tstar := hmax.2 ⟨hTge1, hsafe⟩
      have hTlt_nat : T < Tstar := lt_of_le_of_ne hTle hTne
      have hTlt : (T : ℝ) < (Tstar : ℝ) := by exact_mod_cast hTlt_nat
      have hdiv : G.rekeyCost / (Tstar : ℝ) < G.rekeyCost / (T : ℝ) :=
        div_lt_div_of_pos_left hcrk hTpos hTlt
      rw [hUD_star]
      unfold RekeyingGame.defenderPayoff
      rw [hK0]
      linarith
    · push Not at hsafe
      have hK1 : G.compromiseIndicator (T : ℝ) a = 1 :=
        (G.compromise_at_bestResponse_iff has hcd hαps hps hVdom hTpos hbr).1.mpr hsafe
      have hcrk_T : 0 < G.rekeyCost / (T : ℝ) := div_pos hcrk hTpos
      rw [hUD_star]
      unfold RekeyingGame.defenderPayoff
      rw [hK1]
      linarith
  have heq_star : G.IsNatStackelbergEquilibrium Tstar .passive := by
    refine ⟨hTstar_ge1, hbr_star, fun T hTge1 a hbr ↦ ?_⟩
    by_cases hT : T = Tstar
    · subst hT
      have ha : a = .passive :=
        (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hTstar_pos hTstar_safe a).mp
          hbr
      subst ha
      exact le_rfl
    · exact (hstrict T hTge1 hT a hbr).le
  refine ⟨hmax, heq_star, fun T a hEq ↦ ?_⟩
  have hT_eq : T = Tstar := by
    by_contra hneT
    have hlt := hstrict T hEq.1 hneT a hEq.2.1
    have hge := hEq.2.2 Tstar hTstar_ge1 .passive hbr_star
    linarith
  subst hT_eq
  exact ⟨rfl, (G.adversary_bestResponse_of_safe has hV_nonneg hcd hαps hps hTstar_pos hTstar_safe
    a).mp hEq.2.1⟩

/-- **Cross-topology monotonicity in $Q_{\mathrm{break}}$** (`apte:subsec:flipit`,
`apte:subsec:phase2_scope`, `main.tex:442, 461`): for ANY shared cadence grid `grid` and ANY
stealthy acceleration $a_s$, increasing $Q_{\mathrm{break}}$ can only enlarge the safe band and
hence yield a lazier (larger or equal) equilibrium cadence $T^\star$. -/
theorem optimalCadence_mono_qBreak (G : RekeyingGame) (grid : Finset ℝ)
    {Q₁ Q₂ : ℝ} (hQ : Q₁ ≤ Q₂)
    (hne₁ : ((G.withQBreak Q₁).safeCadenceSet grid).Nonempty) :
    (G.withQBreak Q₁).optimalCadence grid ≤ (G.withQBreak Q₂).optimalCadence grid := by
  have hsub : (G.withQBreak Q₁).safeCadenceSet grid ⊆ (G.withQBreak Q₂).safeCadenceSet grid := by
    intro T ⟨hmem, hlt⟩
    exact ⟨hmem, lt_of_lt_of_le hlt hQ⟩
  have hfin₂ : ((G.withQBreak Q₂).safeCadenceSet grid).Finite :=
    grid.finite_toSet.subset (fun _ h ↦ h.1)
  exact csSup_le_csSup hfin₂.bddAbove hne₁ hsub

/-- **Cross-topology ordering in $\sigma_{\max}$ independent of $a_s$** (`apte:subsec:flipit`,
`apte:subsec:phase2_scope`, `main.tex:442, 461`): if topology 2 tolerates at least as much
flooding as topology 1 ($0 \le \sigma_{\max}^{(1)} \le \sigma_{\max}^{(2)}$), then at any shared
operating point $(\Delta, s, e)$ ($\Delta, e > 0$) and any stealthy acceleration $a_s$, topology 2
tolerates a lazier equilibrium cadence than topology 1. -/
theorem optimalCadence_mono_sigmaMax (G : RekeyingGame) (grid : Finset ℝ)
    {σ₁ σ₂ Δ s e : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) (hΔ : 0 < Δ) (he : 0 < e)
    (hne₁ : ((G.withQBreak (openfheRekeyHorizon σ₁ Δ s e)).safeCadenceSet grid).Nonempty) :
    (G.withQBreak (openfheRekeyHorizon σ₁ Δ s e)).optimalCadence grid ≤
    (G.withQBreak (openfheRekeyHorizon σ₂ Δ s e)).optimalCadence grid := by
  have hmono := (openfheRekeyHorizon_strictMono_sigma (s := s) hΔ he).monotoneOn
  have hQ : openfheRekeyHorizon σ₁ Δ s e ≤ openfheRekeyHorizon σ₂ Δ s e :=
    hmono hσ₁ (hσ₁.trans hσ) hσ
  exact optimalCadence_mono_qBreak G grid hQ hne₁

/-- **Value of residual detection** (`apte:subsec:flipit`, `main.tex:444`): because detection foils
aggressive manipulation ($a_g > a_s$), the safe cadence set with detection contains the safe
cadence set without detection, so the defender holds the key at least as long between re-keys. -/
theorem value_of_detection_cadence_ge (G : RekeyingGame) (grid : Finset ℝ)
    (hpos : ∀ T ∈ grid, 0 < T) (hagg : G.stealthRate ≤ G.aggressiveRate)
    (hne : (G.noDetectorSafeCadenceSet grid).Nonempty) :
    G.noDetectorOptimalCadence grid ≤ G.optimalCadence grid := by
  have hsub : G.noDetectorSafeCadenceSet grid ⊆ G.safeCadenceSet grid := by
    intro T ⟨hmem, hlt⟩
    have hTpos : 0 < T := hpos T hmem
    exact ⟨hmem, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hagg hTpos.le) hlt⟩
  have hfin : (G.safeCadenceSet grid).Finite :=
    grid.finite_toSet.subset (fun _ h ↦ h.1)
  exact csSup_le_csSup hfin.bddAbove hne hsub

end StackelbergEquilibrium

section PaperInstantiation

/-- Shared four-tier cadence grid `{200, 600, 1500, 10000}` (Vigilant, Moderate, Lazy, Static)
matching Figure 2 (`apte:fig:decisionmatrix`, `main.tex:442, 449`). -/
noncomputable def paperCadenceGrid : Finset ℝ :=
  {200, 600, 1500, 10000}

/-- Reference Phase-2 threat-model and cost template used to instantiate Figure 2
(`apte:fig:decisionmatrix`, `main.tex:442, 449`). -/
noncomputable def paperBaseGame : RekeyingGame where
  qBreak := 0
  stealthRate := 2
  aggressiveRate := 30
  falseAlarmProb := 1 / 100
  stealthDetectProb := 2 / 5
  keyLoss := 100
  keyValue := 10
  rekeyCost := 1
  detectPenalty := 5

/-- Per-topology Phase-2 game at the operating point $\Delta = 2^{37}$, $s = 30$, $e = 2^{14}$
parameterized solely by the topology's control-tolerable flooding $\sigma_{\max}$
(`apte:subsec:flipit`, `main.tex:442, 513`). -/
noncomputable def paperTopologyGame (σmax : ℝ) : RekeyingGame :=
  paperBaseGame.withQBreak
    (openfheRekeyHorizon σmax ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)))

/-- Helper: exact evaluation of `optimalCadence` on `paperCadenceGrid` when a grid point `Tstar`
is the unique greatest safe element. -/
private theorem optimalCadence_eq_of_isGreatest (G : RekeyingGame) (grid : Finset ℝ) {Tstar : ℝ}
    (hgr : IsGreatest (G.safeCadenceSet grid) Tstar) :
    G.optimalCadence grid = Tstar :=
  (isGreatest_optimalCadence G grid ⟨Tstar, hgr.1⟩).unique hgr

/-- **Per-topology Stackelberg equilibrium instantiation** (`apte:subsec:flipit`, Figure 2
`apte:fig:decisionmatrix`, `main.tex:442, 513`): at the operating point $\Delta = 2^{37}$,
$s = 30$, $e = 2^{14}$ with stealthy acceleration $a_s = 2$ on `paperCadenceGrid`:
- Torus ($\sigma_{\max} = 0.30$, $Q_{\mathrm{break}} = 491.52$): equilibrium $T^\star = 200$.
- Ring ($\sigma_{\max} = 0.60$, $Q_{\mathrm{break}} = 1966.08$): equilibrium $T^\star = 600$.
- Complete ($\sigma_{\max} = 0.75$, $Q_{\mathrm{break}} = 3072$): equilibrium $T^\star = 1500$.
This witnesses joint non-vacuity and the strict cross-topology shift $200 < 600 < 1500$. -/
theorem per_topology_equilibrium_instantiation :
    (paperTopologyGame (3 / 10)).IsStackelbergEquilibrium paperCadenceGrid 200 .passive ∧
    (paperTopologyGame (3 / 5)).IsStackelbergEquilibrium paperCadenceGrid 600 .passive ∧
    (paperTopologyGame (3 / 4)).IsStackelbergEquilibrium paperCadenceGrid 1500 .passive ∧
    (paperTopologyGame (3 / 10)).optimalCadence paperCadenceGrid = 200 ∧
    (paperTopologyGame (3 / 5)).optimalCadence paperCadenceGrid = 600 ∧
    (paperTopologyGame (3 / 4)).optimalCadence paperCadenceGrid = 1500 := by
  obtain ⟨htor, hring, hcomp⟩ := operatingPoint_rekeyHorizons
  have hgrid_pos : ∀ T ∈ paperCadenceGrid, (0 : ℝ) < T := by
    intro T hT
    simp only [paperCadenceGrid, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> norm_num
  have hgr_tor : IsGreatest ((paperTopologyGame (3 / 10)).safeCadenceSet paperCadenceGrid) 200 := by
    refine ⟨⟨by simp [paperCadenceGrid], ?_⟩, fun T ⟨hmem, hlt⟩ ↦ ?_⟩
    · simp only [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame, htor]; norm_num
    · simp only [paperCadenceGrid, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame, htor] at hlt
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
  have hgr_ring : IsGreatest ((paperTopologyGame (3 / 5)).safeCadenceSet paperCadenceGrid) 600 := by
    refine ⟨⟨by simp [paperCadenceGrid], ?_⟩, fun T ⟨hmem, hlt⟩ ↦ ?_⟩
    · simp only [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame, hring]; norm_num
    · simp only [paperCadenceGrid, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame, hring] at hlt
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
  have hgr_comp :
      IsGreatest ((paperTopologyGame (3 / 4)).safeCadenceSet paperCadenceGrid) 1500 := by
    refine ⟨⟨by simp [paperCadenceGrid], ?_⟩, fun T ⟨hmem, hlt⟩ ↦ ?_⟩
    · simp only [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame, hcomp]; norm_num
    · simp only [paperCadenceGrid, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame, hcomp] at hlt
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
  have hopt_tor : (paperTopologyGame (3 / 10)).optimalCadence paperCadenceGrid = 200 :=
    optimalCadence_eq_of_isGreatest _ paperCadenceGrid hgr_tor
  have hopt_ring : (paperTopologyGame (3 / 5)).optimalCadence paperCadenceGrid = 600 :=
    optimalCadence_eq_of_isGreatest _ paperCadenceGrid hgr_ring
  have hopt_comp : (paperTopologyGame (3 / 4)).optimalCadence paperCadenceGrid = 1500 :=
    optimalCadence_eq_of_isGreatest _ paperCadenceGrid hgr_comp
  have heq_of : ∀ (σ Tstar : ℝ),
      IsGreatest ((paperTopologyGame σ).safeCadenceSet paperCadenceGrid) Tstar →
      (paperTopologyGame σ).optimalCadence paperCadenceGrid = Tstar →
      (1 : ℝ) / Tstar < 100 →
      (paperTopologyGame σ).IsStackelbergEquilibrium paperCadenceGrid Tstar .passive := by
    intro σ Tstar hgr hopt hdom
    rw [← hopt]
    exact (stackelberg_equilibrium_eq_tstar (paperTopologyGame σ) paperCadenceGrid hgrid_pos
      ⟨Tstar, hgr.1⟩
      (by simp [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame])
      (by simp [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame])
      (by simp [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame]; norm_num)
      (by simp [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame]; norm_num)
      (by simp [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame]; norm_num)
      (by simp [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame])
      (by rw [hopt]; simpa [paperTopologyGame, RekeyingGame.withQBreak, paperBaseGame] using
        hdom)).1
  exact ⟨heq_of _ 200 hgr_tor hopt_tor (by norm_num),
    heq_of _ 600 hgr_ring hopt_ring (by norm_num),
    heq_of _ 1500 hgr_comp hopt_comp (by norm_num),
    hopt_tor, hopt_ring, hopt_comp⟩

/-- **Figure 3(b) ring leakage ledger** (`apte:fig:regimemap`, `main.tex:530`): at the ring
operating point ($Q_{\mathrm{break}} = 49152 / 25 = 1966.08$), the equilibrium cadence
$T^\star = 600$ keeps the ledger strictly below compromise even under stealthy acceleration
$a_s = 2$, whereas a lazy cadence $T = 2500$ crosses the threshold at cycle $1967$. -/
theorem ring_leakage_ledger_behavior :
    (2 : ℝ) * 600 < openfheRekeyHorizon (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) ∧
    (1966 : ℝ) < openfheRekeyHorizon (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) ∧
    openfheRekeyHorizon (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) < (1967 : ℝ) ∧
    openfheRekeyHorizon (3 / 5) ((2 : ℝ) ^ (37 : ℝ)) 30 ((2 : ℝ) ^ (14 : ℝ)) ≤ (2500 : ℝ) := by
  rw [operatingPoint_rekeyHorizons.2.1]
  norm_num

end PaperInstantiation

end Papers.arxiv_2607_12742
