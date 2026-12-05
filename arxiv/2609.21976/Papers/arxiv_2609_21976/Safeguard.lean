module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.SelfPlay
public import Papers.arxiv_2609_21976.Adversarial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safeguarded Self-Play Coincidence, Main Regret Guarantees, and Benchmark Instantiation

This module completes the formalization of **Multiplicatively Optimistic Regret Matching**
(`MORM`) under standard Lean axioms by uniting the coupled fixed-game self-play guarantee with the
adaptive learning-rate safeguard:

- **Safeguard inactivity under self-play**:
  `Papers.arxiv_2609_21976.coupledSafeguard_eq_selfPlay` proving by simultaneous induction over
  all players and rounds that every player's learning rate remains fixed at
  $\eta = 1 / (32 \sqrt{n})$ and the safeguarded trajectory coincides round by round with
  fixed-rate self-play, together with `Papers.arxiv_2609_21976.coupledSafeguard_regret_and_cce`.
- **Main regret guarantees**: `Papers.arxiv_2609_21976.morm_main_regret_bounds` (explicit
  constants $96 \sqrt{n} (2 + \log d)$ and $21 \sqrt{T (2 + \log d)}$ plus safeguarded self-play
  trajectory preservation) and `Papers.arxiv_2609_21976.morm_main_regret_asymptotic_log`
  (explicit universal positive constants $C_1 = 96 (1 + 2 / \log 2)$ and
  $C_2 = 21 \sqrt{1 + 2 / \log 2}$ yielding $\mathcal{O}(\sqrt{n} \log d)$ and
  $\mathcal{O}(\sqrt{n} \log d + \sqrt{T \log d})$ uniformly over all $T \ge 1$).
- **Intended-domain benchmark**: `Papers.arxiv_2609_21976.benchmarkGame` (an asymmetric
  general-sum $2$-player, $3$-action game in $[0, 1]$ with no pure Nash equilibrium) and
  `Papers.arxiv_2609_21976.benchmarkAdv` (a non-constant history-dependent adaptive adversary),
  instantiated jointly in `Papers.arxiv_2609_21976.benchmarkGame_morm_guarantees`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2.3 (`Regret and Equilibrium Guarantees`): Theorem 2.4 and
  Corollary 2.5.
- Appendix E.3: Proposition E.2.
- Appendix E.4 (`Completing the Main Guarantee`): proof of `\label{thm:main}` including the
  universal logarithmic comparison $2 + \log d \le (1 + 2 / \log 2) \log d$ for $d \ge 2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset

/-! ### Safeguard Inactivity and Trajectory Coincidence under Self-Play -/

section SafeguardSelfPlay

/-- Simultaneous induction step over all players on round index `k` (`t = k + 1`) showing that
coupled safeguarded MORM self-play retains the initial learning rate $\eta = 1 / (32 \sqrt{n})$
and matches fixed-rate MORM self-play in strategy, cumulative utility, and centered utility. -/
private theorem coupledSafeguard_eq_selfPlay_aux
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    ∀ i : ι,
      coupledSafeguardEta c η u (k + 1) i = η ∧
        coupledSafeguardStrategy c η u (k + 1) i = selfPlayStrategy c η u (k + 1) i ∧
        coupledSafeguardCumUtil c η u (k + 1) i = selfPlayCumUtil c η u (k + 1) i ∧
        coupledSafeguardCenteredUtil c η u k i = selfPlayCenteredUtil c η u k i := by
  intro c η
  induction k with
  | zero =>
      intro i
      refine ⟨coupledSafeguardEta_one c η u i, ?_, ?_, ?_⟩
      · rw [coupledSafeguardStrategy_def, selfPlayStrategy_def, coupledSafeguardEta_one,
          coupledSafeguardCumUtil_one, selfPlayCumUtil_one]
        simp
      · rw [coupledSafeguardCumUtil_one, selfPlayCumUtil_one]
      · rw [coupledSafeguardCenteredUtil_zero, selfPlayCenteredUtil_zero]
  | succ k ih =>
      have ht : 1 ≤ k + 1 := Nat.succ_pos k
      have hx : coupledSafeguardStrategy c η u (k + 1) = selfPlayStrategy c η u (k + 1) :=
        funext fun j ↦ (ih j).2.1
      intro i
      have hstep := coupledSafeguard_step_eq c η u ht i
      have hcent :
          coupledSafeguardCenteredUtil c η u (k + 1) i =
            selfPlayCenteredUtil c η u (k + 1) i := by
        rw [hstep.2.1, hx, ← selfPlayCenteredUtil_eq u ht i]
      have hcum :
          coupledSafeguardCumUtil c η u (k + 2) i =
            selfPlayCumUtil c η u (k + 2) i := by
        rw [hstep.1, (ih i).2.2.1, hcent, ← selfPlayCumUtil_succ u ht i]
      have hpot : potential c (η • selfPlayCumUtil c η u (k + 2) i) ≤ 4 * c :=
        (selfPlay_path_length_and_potential hd hcard hu ht).2 i
      have heta : coupledSafeguardEta c η u (k + 2) i = η := by
        rw [hstep.2.2, (ih i).1, hcum]
        have hexcess : max (potential c (η • selfPlayCumUtil c η u (k + 2) i) - 4 * c) 0 = 0 :=
          max_eq_right (by linarith)
        rw [hexcess, zero_div, add_zero, div_one]
      have hstrat :
          coupledSafeguardStrategy c η u (k + 2) i =
            selfPlayStrategy c η u (k + 2) i := by
        rw [coupledSafeguardStrategy_def, selfPlayStrategy_def, heta, hcum]
        simpa using congrArg (mormResponse c η (selfPlayCumUtil c η u (k + 2) i)) hcent
      exact ⟨heta, hstrat, hcum, hcent⟩

/-- Under fixed-game self-play with $c = 2 + \log d$ and $\eta = 1 / (32 \sqrt{n})$, the adaptive
learning-rate safeguard is inactive: for every round $t \ge 1$ and player $i$, $\eta_i^{(t)} =
\eta$, and the played mixed strategies, cumulative centered utilities, and preceding centered
utilities coincide round by round with fixed-rate self-play. -/
theorem coupledSafeguard_eq_selfPlay
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    coupledSafeguardEta c η u t i = η ∧
      coupledSafeguardStrategy c η u t i = selfPlayStrategy c η u t i ∧
      coupledSafeguardCumUtil c η u t i = selfPlayCumUtil c η u t i ∧
      coupledSafeguardCenteredUtil c η u (t - 1) i = selfPlayCenteredUtil c η u (t - 1) i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simpa using coupledSafeguard_eq_selfPlay_aux hd hcard hu k i

/-- Centered utility vectors in coupled safeguarded self-play coincide with fixed-rate self-play
at every index $t \in \mathbb{N}$. -/
theorem coupledSafeguardCenteredUtil_eq_selfPlay
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    (t : ℕ) (i : ι) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    coupledSafeguardCenteredUtil c η u t i = selfPlayCenteredUtil c η u t i := by
  simpa using (coupledSafeguard_eq_selfPlay hd hcard hu (Nat.succ_pos t) i).2.2.2

/-- The empirical time-average joint distribution over rounds $1, \ldots, T$ of coupled
safeguarded self-play equals `selfPlayEmpiricalJoint`. -/
theorem coupledSafeguard_empiricalJoint_eq_selfPlay
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    GameTheory.averageStdSimplex (Finset.Ico 1 (T + 1)) (Finset.nonempty_Ico.mpr (by omega))
        (fun t ↦ GameTheory.productStdSimplex (coupledSafeguardStrategy c η u t)) =
      selfPlayEmpiricalJoint c η u T hT := by
  intro c η
  rw [selfPlayEmpiricalJoint_def]
  ext s
  rw [GameTheory.weights_averageStdSimplex_apply, GameTheory.weights_averageStdSimplex_apply]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hx : coupledSafeguardStrategy c η u t = selfPlayStrategy c η u t :=
    funext fun j ↦ (coupledSafeguard_eq_selfPlay hd hcard hu (Finset.mem_Ico.mp ht).1 j).2.1
  rw [hx]

/-- Because the safeguard is inactive under fixed-game self-play, coupled safeguarded self-play
retains the constant external regret bound $96 \sqrt{n} (2 + \log d)$ and the
$(96 \sqrt{n} (2 + \log d) / T)$-coarse correlated equilibrium guarantee for every horizon
$T \ge 1$. -/
theorem coupledSafeguard_regret_and_cce
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let c := mormScale d
    let η := mormEta (Fintype.card ι)
    (∀ i, externalRegret (coupledSafeguardCumUtil c η u (T + 1) i) ≤
        96 * Real.sqrt (Fintype.card ι) * (2 + Real.log d)) ∧
      GameTheory.IsEpsCoarseCorrelatedEquilibrium u
        (96 * Real.sqrt (Fintype.card ι) * (2 + Real.log d) / (T : ℝ))
        (GameTheory.averageStdSimplex (Finset.Ico 1 (T + 1))
          (Finset.nonempty_Ico.mpr (by omega))
          (fun t ↦ GameTheory.productStdSimplex (coupledSafeguardStrategy c η u t))) := by
  intro c η
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [(coupledSafeguard_eq_selfPlay hd hcard hu (Nat.le_succ_of_le hT) i).2.2.1]
    exact selfPlay_individual_regret hd hcard hu i hT
  · rw [coupledSafeguard_empiricalJoint_eq_selfPlay hd hcard hu hT]
    exact selfPlay_isEpsCoarseCorrelatedEquilibrium hd hcard hu hT

end SafeguardSelfPlay

/-! ### Main Regret Theorem (Explicit and Universal Logarithmic Constants) -/

section MainRegretTheorem

/-- Main regret guarantee for MORM in an $n$-player finite game with at most $d \ge 2$ actions per
player and payoffs in $[0, 1]$ at parameters $c = 2 + \log d$ and $\eta = 1 / (32 \sqrt{n})$:
1. Under fixed-rate self-play, every player $i$ achieves constant horizon-independent external
   regret $\mathrm{Reg}_i^{(T)} \le 96 \sqrt{n} (2 + \log d)$ for all $T \ge 1$.
2. Under coupled safeguarded self-play, every player's learning rate remains $\eta$, strategies
   coincide round by round with fixed-rate self-play, and external regret satisfies the same
   $96 \sqrt{n} (2 + \log d)$ bound for all $T \ge 1$.
3. Against any causal adaptive adversary outputting utility vectors in $[0, 1]^{A_i}$, the
   safeguarded rule for any individual player $i$ guarantees
   $\mathrm{Reg}_i^{(T)} \le 96 \sqrt{n} (2 + \log d) + 21 \sqrt{T (2 + \log d)}$ uniformly over
   all $T \ge 1$. -/
theorem morm_main_regret_bounds
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1) :
    let n := Fintype.card ι
    let c := mormScale d
    let η := mormEta n
    (∀ (T : ℕ), 1 ≤ T → ∀ i,
        externalRegret (selfPlayCumUtil c η u (T + 1) i) ≤
          96 * Real.sqrt n * (2 + Real.log d)) ∧
      (∀ (T : ℕ), 1 ≤ T → ∀ i,
        coupledSafeguardEta c η u T i = η ∧
          coupledSafeguardStrategy c η u T i = selfPlayStrategy c η u T i ∧
          externalRegret (coupledSafeguardCumUtil c η u (T + 1) i) ≤
            96 * Real.sqrt n * (2 + Real.log d)) ∧
      (∀ (i : ι) (adv : List (Convexity.StdSimplex ℝ (A i)) → A i → ℝ),
        (∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1) →
        ∀ (T : ℕ), 1 ≤ T →
          externalRegret (safeguardCumUtil c η adv (T + 1)) ≤
            96 * Real.sqrt n * (2 + Real.log d) +
              21 * Real.sqrt ((T : ℝ) * (2 + Real.log d))) := by
  intro n c η
  refine ⟨fun T hT i ↦ selfPlay_individual_regret hd hcard hu i hT, ?_, ?_⟩
  · intro T hT i
    have hcoinc := coupledSafeguard_eq_selfPlay hd hcard hu hT i
    exact ⟨hcoinc.1, hcoinc.2.1, (coupledSafeguard_regret_and_cce hd hcard hu hT).1 i⟩
  · intro i adv hadv T hT
    exact adversarial_regret_bound Fintype.card_pos hd (hcard i) hadv hT

/-- Asymptotic logarithmic form of the main MORM regret theorem with explicit universal positive
constants $C_1 = 96 (1 + 2 / \log 2)$ and $C_2 = 21 \sqrt{1 + 2 / \log 2}$ independent of
$n, d, u, \mathrm{adv}, T$: using $2 + \log d \le (1 + 2 / \log 2) \log d$ for $d \ge 2$, both
fixed-rate and safeguarded self-play satisfy $\mathrm{Reg}_i^{(T)} \le C_1 \sqrt{n} \log d$, and
safeguarded adversarial play satisfies
$\mathrm{Reg}_i^{(T)} \le C_1 \sqrt{n} \log d + C_2 \sqrt{T \log d}$ for all $T \ge 1$. -/
theorem morm_main_regret_asymptotic_log
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ℕ} (hd : 2 ≤ d) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (hcard : ∀ i, Fintype.card (A i) ≤ d)
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j s, u j s ∈ Set.Icc (0 : ℝ) 1) :
    let n := Fintype.card ι
    let c := mormScale d
    let η := mormEta n
    let C₁ : ℝ := 96 * (1 + 2 / Real.log 2)
    let C₂ : ℝ := 21 * Real.sqrt (1 + 2 / Real.log 2)
    0 < C₁ ∧ 0 < C₂ ∧
      (∀ (T : ℕ), 1 ≤ T → ∀ i,
        externalRegret (selfPlayCumUtil c η u (T + 1) i) ≤
          C₁ * Real.sqrt n * Real.log d ∧
          externalRegret (coupledSafeguardCumUtil c η u (T + 1) i) ≤
            C₁ * Real.sqrt n * Real.log d) ∧
      (∀ (i : ι) (adv : List (Convexity.StdSimplex ℝ (A i)) → A i → ℝ),
        (∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1) →
        ∀ (T : ℕ), 1 ≤ T →
          externalRegret (safeguardCumUtil c η adv (T + 1)) ≤
            C₁ * Real.sqrt n * Real.log d + C₂ * Real.sqrt ((T : ℝ) * Real.log d)) := by
  intro n c η C₁ C₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfactor_pos : 0 < 1 + 2 / Real.log 2 := by positivity
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hscale : 2 + Real.log d ≤ (1 + 2 / Real.log 2) * Real.log d :=
    (mormScale_def d).symm ▸ mormScale_le_const_mul_log hd
  have hsp_le : 96 * Real.sqrt n * (2 + Real.log d) ≤ C₁ * Real.sqrt n * Real.log d := by
    calc
      96 * Real.sqrt n * (2 + Real.log d)
        ≤ 96 * Real.sqrt n * ((1 + 2 / Real.log 2) * Real.log d) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = C₁ * Real.sqrt n * Real.log d := by dsimp [C₁]; ring
  have hmain := morm_main_regret_bounds hd hcard hu
  refine ⟨hC₁_pos, hC₂_pos, fun T hT i ↦
    ⟨(hmain.1 T hT i).trans hsp_le, (hmain.2.1 T hT i).2.2.trans hsp_le⟩, ?_⟩
  intro i adv hadv T hT
  have hrad : (T : ℝ) * (2 + Real.log d) ≤ (1 + 2 / Real.log 2) * ((T : ℝ) * Real.log d) := by
    calc
      (T : ℝ) * (2 + Real.log d)
        ≤ (T : ℝ) * ((1 + 2 / Real.log 2) * Real.log d) :=
          mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg T)
      _ = (1 + 2 / Real.log 2) * ((T : ℝ) * Real.log d) := by ring
  have hsqrt : Real.sqrt ((T : ℝ) * (2 + Real.log d)) ≤
      Real.sqrt (1 + 2 / Real.log 2) * Real.sqrt ((T : ℝ) * Real.log d) :=
    (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_mul hfactor_pos.le _)
  have hadv_term :
      21 * Real.sqrt ((T : ℝ) * (2 + Real.log d)) ≤ C₂ * Real.sqrt ((T : ℝ) * Real.log d) := by
    calc
      21 * Real.sqrt ((T : ℝ) * (2 + Real.log d))
        ≤ 21 * (Real.sqrt (1 + 2 / Real.log 2) * Real.sqrt ((T : ℝ) * Real.log d)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = C₂ * Real.sqrt ((T : ℝ) * Real.log d) := by dsimp [C₂]; ring
  exact (hmain.2.2 i adv hadv T hT).trans (add_le_add hsp_le hadv_term)

end MainRegretTheorem

/-! ### Non-Degenerate General-Sum Cyclic Game and Adaptive Adversary Benchmark -/

section BenchmarkInstantiation

/-- Concrete asymmetric general-sum $2$-player, $3$-action cyclic strategic-form game with payoffs
in $[0, 1]$ and no pure Nash equilibrium: ties yield $(1/2, 1/3)$ while cyclic wins on `Fin 3`
yield $(1, 0)$ or $(0, 1)$. -/
noncomputable def benchmarkGame (i : Fin 2) (s : Fin 2 → Fin 3) : ℝ :=
  if i = 0 then
    if s 0 = s 1 then 1 / 2 else if s 0 = s 1 + 1 then 1 else 0
  else
    if s 0 = s 1 then 1 / 3 else if s 1 = s 0 + 1 then 1 else 0

/-- Unapplied definitional equation for `benchmarkGame`. -/
theorem benchmarkGame_def :
    benchmarkGame = fun i s ↦
      if i = 0 then
        if s 0 = s 1 then 1 / 2 else if s 0 = s 1 + 1 then 1 else 0
      else
        if s 0 = s 1 then 1 / 3 else if s 1 = s 0 + 1 then 1 else 0 := by
  rfl

/-- Player-$0$ evaluation formula for `benchmarkGame`. -/
@[simp]
theorem benchmarkGame_zero (s : Fin 2 → Fin 3) :
    benchmarkGame 0 s =
      if s 0 = s 1 then 1 / 2 else if s 0 = s 1 + 1 then 1 else 0 := by
  rfl

/-- Player-$1$ evaluation formula for `benchmarkGame`. -/
@[simp]
theorem benchmarkGame_one (s : Fin 2 → Fin 3) :
    benchmarkGame 1 s =
      if s 0 = s 1 then 1 / 3 else if s 1 = s 0 + 1 then 1 else 0 := by
  rfl

/-- Every payoff of `benchmarkGame` lies in $[0, 1]$. -/
theorem benchmarkGame_mem_Icc (j : Fin 2) (s : Fin 2 → Fin 3) :
    benchmarkGame j s ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, benchmarkGame_zero, benchmarkGame_one] <;>
    split_ifs <;> norm_num

/-- `benchmarkGame` is genuinely general-sum (not constant-sum): the sum of player payoffs is
$5/6$ on action profile $(0, 0)$ and $1$ on action profile $(0, 1)$. -/
theorem benchmarkGame_not_constant_sum :
    benchmarkGame 0 (fun _ ↦ 0) + benchmarkGame 1 (fun _ ↦ 0) ≠
      benchmarkGame 0 ![0, 1] + benchmarkGame 1 ![0, 1] := by
  norm_num [benchmarkGame_zero, benchmarkGame_one]

/-- `benchmarkGame` admits no pure-strategy Nash equilibrium. -/
theorem not_exists_isNashEquilibrium_benchmarkGame :
    ¬ ∃ s : Fin 2 → Fin 3, GameTheory.IsNashEquilibrium benchmarkGame s := by
  rintro ⟨s, hne⟩
  rw [GameTheory.isNashEquilibrium_iff] at hne
  have h0 := hne 0 (s 1 + 1)
  have h1 := hne 1 (s 0 + 1)
  rcases h : (s 0, s 1) with ⟨a₀, a₁⟩
  have hs0 : s 0 = a₀ := congrArg Prod.fst h
  have hs1 : s 1 = a₁ := congrArg Prod.snd h
  fin_cases a₀ <;> fin_cases a₁
  all_goals
    dsimp only at hs0 hs1
    simp [hs0, hs1] at h0 h1
    linarith

/-- Non-constant causal history-dependent adaptive adversary on `Fin 3` that inspects the
learner's most recently played mixed strategy $\vec{x}^{(t)} \in \Delta(\mathrm{Fin}\, 3)$ and
assigns utility $1 - \vec{x}^{(t)}[a] \in [0, 1]$ to each action $a$. -/
noncomputable def benchmarkAdv (hist : List (Convexity.StdSimplex ℝ (Fin 3))) (a : Fin 3) : ℝ :=
  1 - (hist.getLastD Convexity.StdSimplex.barycenter).weights a

/-- Unapplied definitional equation for `benchmarkAdv`. -/
theorem benchmarkAdv_def :
    benchmarkAdv = fun hist a ↦
      1 - (hist.getLastD Convexity.StdSimplex.barycenter).weights a := by
  rfl

/-- Pointwise evaluation equation for `benchmarkAdv`. -/
@[simp]
theorem benchmarkAdv_apply (hist : List (Convexity.StdSimplex ℝ (Fin 3))) (a : Fin 3) :
    benchmarkAdv hist a = 1 - (hist.getLastD Convexity.StdSimplex.barycenter).weights a := by
  rfl

/-- `benchmarkAdv` outputs utilities in $[0, 1]$ for every history and action. -/
theorem benchmarkAdv_mem_Icc
    (hist : List (Convexity.StdSimplex ℝ (Fin 3))) (a : Fin 3) :
    benchmarkAdv hist a ∈ Set.Icc (0 : ℝ) 1 := by
  let x := hist.getLastD Convexity.StdSimplex.barycenter
  have hnn : 0 ≤ x.weights a := x.weights_nonneg a
  have hle : x.weights a ≤ 1 := by
    calc
      x.weights a ≤ ∑ b : Fin 3, x.weights b :=
        Finset.single_le_sum (fun b _ ↦ x.weights_nonneg b) (Finset.mem_univ a)
      _ = 1 := x.total_of_fintype
  rw [benchmarkAdv_apply]
  exact ⟨by linarith, by linarith⟩

/-- `benchmarkAdv` is genuinely history-dependent (non-constant across non-empty strategy
histories). -/
theorem benchmarkAdv_history_dependent :
    ∃ h₁ h₂ : List (Convexity.StdSimplex ℝ (Fin 3)),
      h₁ ≠ [] ∧ h₂ ≠ [] ∧ benchmarkAdv h₁ 0 ≠ benchmarkAdv h₂ 0 := by
  refine ⟨[Convexity.StdSimplex.single 0], [Convexity.StdSimplex.single 1],
    List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
  simp [benchmarkAdv_apply, Finsupp.single_eq_of_ne' (by decide : (1 : Fin 3) ≠ 0)]

/-- Joint intended-domain instantiation of MORM on the general-sum $2 \times 3$ cyclic game
`benchmarkGame` (which has no pure Nash equilibrium) and the adaptive adversary `benchmarkAdv`:
all self-play, safeguarded trajectory coincidence, coarse correlated equilibrium, and adversarial
regret bounds hold simultaneously for every horizon $T \ge 1$. -/
theorem benchmarkGame_morm_guarantees :
    let c := mormScale 3
    let η := mormEta 2
    (¬ ∃ s : Fin 2 → Fin 3, GameTheory.IsNashEquilibrium benchmarkGame s) ∧
      (∀ (T : ℕ), 1 ≤ T → ∀ i : Fin 2,
        coupledSafeguardEta c η benchmarkGame T i = η ∧
          coupledSafeguardStrategy c η benchmarkGame T i =
            selfPlayStrategy c η benchmarkGame T i ∧
          externalRegret (selfPlayCumUtil c η benchmarkGame (T + 1) i) ≤
            96 * Real.sqrt 2 * (2 + Real.log 3) ∧
          externalRegret (coupledSafeguardCumUtil c η benchmarkGame (T + 1) i) ≤
            96 * Real.sqrt 2 * (2 + Real.log 3)) ∧
      (∀ (T : ℕ) (hT : 1 ≤ T),
        GameTheory.IsEpsCoarseCorrelatedEquilibrium benchmarkGame
          (96 * Real.sqrt 2 * (2 + Real.log 3) / (T : ℝ))
          (selfPlayEmpiricalJoint c η benchmarkGame T hT)) ∧
      (∀ (T : ℕ), 1 ≤ T →
        externalRegret (safeguardCumUtil c η benchmarkAdv (T + 1)) ≤
          96 * Real.sqrt 2 * (2 + Real.log 3) +
            21 * Real.sqrt ((T : ℝ) * (2 + Real.log 3))) := by
  intro c η
  have hd : 2 ≤ 3 := by decide
  have hcard : ∀ i : Fin 2, Fintype.card (Fin 3) ≤ 3 := fun _ ↦ by simp
  have hmain := morm_main_regret_bounds hd hcard benchmarkGame_mem_Icc
  have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  refine ⟨not_exists_isNashEquilibrium_benchmarkGame, ?_, ?_, ?_⟩
  · intro T hT i
    have hsp := hmain.1 T hT i
    have hcs := hmain.2.1 T hT i
    simp only [hcard2, Nat.cast_ofNat] at hsp hcs
    exact ⟨hcs.1, hcs.2.1, hsp, hcs.2.2⟩
  · intro T hT
    have hcce :=
      selfPlay_isEpsCoarseCorrelatedEquilibrium hd hcard benchmarkGame_mem_Icc hT
    simpa only [hcard2, Nat.cast_ofNat] using hcce
  · intro T hT
    have hadv := hmain.2.2 0 benchmarkAdv (fun hist _ a ↦ benchmarkAdv_mem_Icc hist a) T hT
    simpa only [hcard2, Nat.cast_ofNat] using hadv

end BenchmarkInstantiation

end Papers.arxiv_2609_21976
