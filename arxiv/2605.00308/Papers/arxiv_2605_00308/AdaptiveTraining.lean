module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00308.AdaptiveQuadAlgorithm
public import Papers.arxiv_2605_00308.ManifoldStrang

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Refresh-Based DLS Training and End-to-End Strang Convergence

Formalization of Section 5 (`\label{sec:methodology}`,
`methodology.tex:1–89`) of `arXiv:2605.00308` and end-to-end coupling of Sections 2–5:

* `onlineRelQuadIndicator`, `onlineRelQuadIndicator_nonneg`, `onlineRelQuadIndicator_lt_iff`:
  totalized-division-guarded online relative quadrature error indicator $\eta$ comparing primal and
  reference discrete losses (`methodology.tex:9–10, 47–49`).
* `DlsEpochTrace`, `dlsInitTrace`, `dlsEpochStep`, `dlsEpochLoop`, `no_refresh_when_lt_tau`,
  `refresh_records_history`, `epoch_zero_triggers_refresh`: deterministic refresh-based DLS
  training loop, forcing an initial adaptive quadrature step via
  $\eta_{\mathcal{T}}^0 \gets \tau$ and rebuilding $\mathcal{T}$ only when $\eta_{\mathcal{T}}^i
  \ge \tau$.
* `online_indicator_controls_rel_pert`, `dlsEpochStep_invariant`, `dlsEpochLoop_invariant`,
  `dlsEpochLoop_local_rel_pert`, `dlsEpochLoop_active_strang`,
  `adaptive_dls_strang_shear_witness`: local `(A1)` control from $\eta < \tau$ at the active
  iterate, trace invariants of `alg:dls-training`, active-partition nonlinear Strang convergence,
  and a concrete 2D multi-epoch witness with partition- and iterate-dependent `trainStep`
  stepping `(2, 0) → (2, 1/4) → (2, 1/2)`.

## Source correspondence

* `methodology.tex`, Section 5 (`\label{sec:methodology}`,
  `lines 1–89`):
  - Online relative quadrature indicator and refresh threshold $\tau \ge \xi$ (`lines 9–18`):
    `onlineRelQuadIndicator`, `online_indicator_controls_rel_pert`.
  - Algorithm 2 (`\label{alg:dls-training}`, `lines 19–58`): `DlsEpochTrace`, `dlsInitTrace`,
    `dlsEpochStep`, `dlsEpochLoop`, `no_refresh_when_lt_tau`, `refresh_records_history`,
    `epoch_zero_triggers_refresh`, `dlsEpochStep_invariant`, `dlsEpochLoop_invariant`.
  - Active-partition Strang coupling and multi-epoch witness: `dlsEpochLoop_local_rel_pert`,
    `dlsEpochLoop_active_strang`, `adaptive_dls_strang_shear_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00308

open MeasureTheory

/-! ### Refresh-based training (`alg:dls-training`) and end-to-end Strang convergence -/

section RefreshTrainingAndConvergence

/-- Guarded online relative quadrature error indicator `\eta` (`methodology.tex:9–10, 47–49`). -/
noncomputable def onlineRelQuadIndicator (Jtilde Jtilde' τ : ℝ) : ℝ :=
  if 0 < Jtilde then |Jtilde' - Jtilde| / Jtilde else if Jtilde' = 0 then 0 else τ
@[simp, grind =] theorem onlineRelQuadIndicator_apply (Jtilde Jtilde' τ : ℝ) :
    onlineRelQuadIndicator Jtilde Jtilde' τ =
      if 0 < Jtilde then |Jtilde' - Jtilde| / Jtilde else if Jtilde' = 0 then 0 else τ := rfl
theorem onlineRelQuadIndicator_nonneg (Jtilde Jtilde' : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ onlineRelQuadIndicator Jtilde Jtilde' τ := by
  rw [onlineRelQuadIndicator_apply]; split_ifs <;> [positivity; exact le_rfl; exact hτ]
theorem onlineRelQuadIndicator_lt_iff {Jtilde Jtilde' τ : ℝ} (hτ : 0 < τ) :
    onlineRelQuadIndicator Jtilde Jtilde' τ < τ ↔
      (0 < Jtilde ∧ |Jtilde' - Jtilde| < τ * Jtilde) ∨ (Jtilde ≤ 0 ∧ Jtilde' = 0) := by
  rw [onlineRelQuadIndicator_apply]; split_ifs with hp hz
  · rw [div_lt_iff₀ hp]
    exact ⟨fun h ↦ Or.inl ⟨hp, h⟩, by rintro (⟨_, h⟩ | ⟨hle, _⟩) <;> linarith⟩
  · exact ⟨fun _ ↦ Or.inr ⟨le_of_not_gt hp, hz⟩, fun _ ↦ hτ⟩
  · exact ⟨fun h ↦ absurd h (lt_irrefl τ), by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> contradiction⟩

/-- Epoch record of `alg:dls-training` (`methodology.tex:19–58`). -/
@[ext] structure DlsEpochTrace (X : Type*) (d : ℕ) where
  /-- Current training epoch index `i`. -/
  epoch : ℕ
  /-- Current network realization `u_{θ_i} ∈ X`. -/
  iterate : X
  /-- Active composite quadrature partition `T`. -/
  partition : Finset (AxisBox d)
  /-- Online relative quadrature error indicator `η^i_T`. -/
  indicator : ℝ
  /-- Recorded refresh log `[(i, u_{θ_i}, T), ...]`. -/
  refreshHistory : List (ℕ × X × Finset (AxisBox d))

/-- Initial epoch-0 state (`methodology.tex:31`), setting `η⁰_T = τ` to force initial refresh. -/
noncomputable def dlsInitTrace {X : Type*} {d : ℕ} (v₀ : X) (T_init : Finset (AxisBox d))
    (τ : ℝ) : DlsEpochTrace X d where
  epoch := 0; iterate := v₀; partition := T_init; indicator := τ; refreshHistory := []
@[simp, grind =] theorem dlsInitTrace_indicator {X : Type*} {d : ℕ} (v₀ : X)
    (T_init : Finset (AxisBox d)) (τ : ℝ) : (dlsInitTrace v₀ T_init τ).indicator = τ := rfl
@[simp, grind =] theorem dlsInitTrace_epoch {X : Type*} {d : ℕ} (v₀ : X)
    (T_init : Finset (AxisBox d)) (τ : ℝ) : (dlsInitTrace v₀ T_init τ).epoch = 0 := rfl

/-- Single epoch transition of `alg:dls-training` (`methodology.tex:35–49`). -/
noncomputable def dlsEpochStep {X : Type*} {d : ℕ} (refreshPartition : X → Finset (AxisBox d))
    (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimalLoss evalRefLoss : Finset (AxisBox d) → X → ℝ)
    (τ : ℝ) (s : DlsEpochTrace X d) : DlsEpochTrace X d := by
  classical
  let T_act := if τ ≤ s.indicator then refreshPartition s.iterate else s.partition
  let v_next := trainStep T_act s.iterate
  exact {
    epoch := s.epoch + 1, iterate := v_next, partition := T_act
    indicator := onlineRelQuadIndicator (evalPrimalLoss T_act v_next) (evalRefLoss T_act v_next) τ
    refreshHistory := if τ ≤ s.indicator
      then s.refreshHistory ++ [(s.epoch, s.iterate, T_act)] else s.refreshHistory }

/-- Bounded epoch loop of `alg:dls-training` (`methodology.tex:33–57`). -/
noncomputable def dlsEpochLoop {X : Type*} {d : ℕ} (refreshPartition : X → Finset (AxisBox d))
    (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimalLoss evalRefLoss : Finset (AxisBox d) → X → ℝ)
    (τ : ℝ) (stopCrit : DlsEpochTrace X d → Prop) : ℕ → DlsEpochTrace X d → DlsEpochTrace X d
  | 0, s => s
  | n + 1, s => by
    classical
    let s₁ := dlsEpochStep refreshPartition trainStep evalPrimalLoss evalRefLoss τ s
    exact if stopCrit s₁ then s₁
      else dlsEpochLoop refreshPartition trainStep evalPrimalLoss evalRefLoss τ stopCrit n s₁

theorem no_refresh_when_lt_tau {X : Type*} {d : ℕ} (refreshPartition : X → Finset (AxisBox d))
    (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimalLoss evalRefLoss : Finset (AxisBox d) → X → ℝ)
    {τ : ℝ} {s : DlsEpochTrace X d} (hlt : s.indicator < τ) :
    let s' := dlsEpochStep refreshPartition trainStep evalPrimalLoss evalRefLoss τ s
    s'.partition = s.partition ∧ s'.refreshHistory = s.refreshHistory := by
  classical
  dsimp only [dlsEpochStep]; simp only [not_le.mpr hlt, ↓reduceIte, and_self]

theorem refresh_records_history {X : Type*} {d : ℕ} (refreshPartition : X → Finset (AxisBox d))
    (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimalLoss evalRefLoss : Finset (AxisBox d) → X → ℝ)
    {τ : ℝ} {s : DlsEpochTrace X d} (hle : τ ≤ s.indicator) :
    let s' := dlsEpochStep refreshPartition trainStep evalPrimalLoss evalRefLoss τ s
    s'.partition = refreshPartition s.iterate ∧ s'.refreshHistory =
      s.refreshHistory ++ [(s.epoch, s.iterate, refreshPartition s.iterate)] := by
  classical
  dsimp only [dlsEpochStep]; simp only [hle, ↓reduceIte, and_self]

theorem epoch_zero_triggers_refresh {X : Type*} {d : ℕ} (refreshPartition : X → Finset (AxisBox d))
    (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimalLoss evalRefLoss : Finset (AxisBox d) → X → ℝ)
    (v₀ : X) (T_init : Finset (AxisBox d)) (τ : ℝ) :
    let s₁ := dlsEpochStep refreshPartition trainStep evalPrimalLoss evalRefLoss τ
      (dlsInitTrace v₀ T_init τ)
    s₁.partition = refreshPartition v₀ ∧ s₁.refreshHistory = [(0, v₀, refreshPartition v₀)] := by
  simpa [dlsInitTrace] using refresh_records_history refreshPartition trainStep
    evalPrimalLoss evalRefLoss (s := dlsInitTrace v₀ T_init τ) le_rfl

/-- **Online relative indicator controls local relative perturbation `(A1)`**. -/
theorem online_indicator_controls_rel_pert {X : Type*} {J Jtilde Jtilde' : X → ℝ}
    {v : X} {K_rel τ : ℝ} (hK : 0 < K_rel) (hτ_nn : 0 ≤ τ) (hKτ : K_rel * τ < 1)
    (hJtilde_nn : 0 ≤ Jtilde v) (href : |J v - Jtilde v| ≤ K_rel * |Jtilde' v - Jtilde v|)
    (hη : onlineRelQuadIndicator (Jtilde v) (Jtilde' v) τ < τ) :
    0 ≤ K_rel * τ / (1 - K_rel * τ) ∧ |J v - Jtilde v| ≤ (K_rel * τ / (1 - K_rel * τ)) * J v ∧
      (K_rel * τ < 1 / 2 → K_rel * τ / (1 - K_rel * τ) < 1) := by
  have hτ_pos := lt_of_le_of_lt (onlineRelQuadIndicator_nonneg (Jtilde v) (Jtilde' v) hτ_nn) hη
  have hdiff_le : |Jtilde' v - Jtilde v| ≤ τ * Jtilde v := by
    rcases (onlineRelQuadIndicator_lt_iff hτ_pos).mp hη with ⟨_, hlt⟩ | ⟨hle, hz⟩
    · exact hlt.le
    · rw [le_antisymm hle hJtilde_nn, hz, sub_zero, abs_zero, mul_zero]
  have hrel_Jt := href.trans
    ((mul_le_mul_of_nonneg_left hdiff_le hK.le).trans_eq (mul_assoc _ _ _).symm)
  have hden_pos : 0 < 1 - K_rel * τ := sub_pos.mpr hKτ
  have hlow : (1 - K_rel * τ) * Jtilde v ≤ J v := by
    linarith [(abs_sub_comm (J v) (Jtilde v) ▸ le_abs_self (Jtilde v - J v) :
      Jtilde v - J v ≤ |J v - Jtilde v|)]
  exact ⟨div_nonneg (mul_nonneg hK.le hτ_nn) hden_pos.le,
    hrel_Jt.trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀' hden_pos).mpr hlow)
      (mul_nonneg hK.le hτ_nn)).trans_eq (by ring)),
    fun _ ↦ (div_lt_one hden_pos).mpr (by linarith)⟩

private lemma dlsEpochLoop_succ_of_stop {X : Type*} {d : ℕ}
    (refreshPartition : X → Finset (AxisBox d)) (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ) (τ : ℝ)
    (stopCrit : DlsEpochTrace X d → Prop) (n : ℕ) (s : DlsEpochTrace X d)
    (hstop : stopCrit (dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s)) :
    dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit (n + 1) s =
      dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s := by
  classical
  dsimp only [dlsEpochLoop]; simp only [hstop, ↓reduceIte]

private lemma dlsEpochLoop_succ_of_not_stop {X : Type*} {d : ℕ}
    (refreshPartition : X → Finset (AxisBox d)) (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ) (τ : ℝ)
    (stopCrit : DlsEpochTrace X d → Prop) (n : ℕ) (s : DlsEpochTrace X d)
    (hnstop : ¬ stopCrit (dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s)) :
    dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit (n + 1) s =
      dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
        (dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s) := by
  classical
  dsimp only [dlsEpochLoop]; simp only [hnstop, ↓reduceIte]

/-- Single-step invariant of `dlsEpochStep`: increments `epoch`, preserves `IsBoxPartition K₀`,
updates `indicator` to `onlineRelQuadIndicator` at the active `(partition, iterate)`, and keeps
every record `(k, x, T)` in `refreshHistory` satisfying `T = refreshPartition x ∧ k < epoch`. -/
theorem dlsEpochStep_invariant {X : Type*} {d : ℕ} (K₀ : AxisBox d)
    (refreshPartition : X → Finset (AxisBox d)) (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ) (τ : ℝ)
    (hrefresh : ∀ x : X, IsBoxPartition K₀ (refreshPartition x))
    {s : DlsEpochTrace X d} (hpart : IsBoxPartition K₀ s.partition)
    (hhist : ∀ rec ∈ s.refreshHistory, rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s.epoch) :
    let s' := dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s
    s'.epoch = s.epoch + 1 ∧ IsBoxPartition K₀ s'.partition ∧
      s'.indicator =
        onlineRelQuadIndicator (evalPrimal s'.partition s'.iterate)
          (evalRef s'.partition s'.iterate) τ ∧
      (∀ rec ∈ s'.refreshHistory, rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s'.epoch) ∧
      (∀ rec₀, s.refreshHistory.head? = some rec₀ →
        s'.refreshHistory.head? = some rec₀) := by
  classical
  intro s'
  have hs'_part : IsBoxPartition K₀ s'.partition := by
    by_cases hle : τ ≤ s.indicator
    · rw [(refresh_records_history refreshPartition trainStep evalPrimal evalRef hle).1]
      exact hrefresh s.iterate
    · rw [(no_refresh_when_lt_tau refreshPartition trainStep evalPrimal evalRef
        (lt_of_not_ge hle)).1]
      exact hpart
  have hs'_hist : ∀ rec ∈ s'.refreshHistory,
      rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s'.epoch := by
    intro rec hrec
    by_cases hle : τ ≤ s.indicator
    · rw [(refresh_records_history refreshPartition trainStep evalPrimal evalRef hle).2] at hrec
      rcases List.mem_append.mp hrec with h_old | h_new
      · obtain ⟨heq, hlt⟩ := hhist rec h_old
        exact ⟨heq, Nat.lt_succ_of_lt hlt⟩
      · obtain rfl := List.mem_singleton.mp h_new
        exact ⟨rfl, Nat.lt_succ_self s.epoch⟩
    · rw [(no_refresh_when_lt_tau refreshPartition trainStep evalPrimal evalRef
        (lt_of_not_ge hle)).2] at hrec
      obtain ⟨heq, hlt⟩ := hhist rec hrec
      exact ⟨heq, Nat.lt_succ_of_lt hlt⟩
  have hs'_head : ∀ rec₀, s.refreshHistory.head? = some rec₀ →
      s'.refreshHistory.head? = some rec₀ := by
    intro rec₀ hrec₀
    by_cases hle : τ ≤ s.indicator
    · rw [(refresh_records_history refreshPartition trainStep evalPrimal evalRef hle).2]
      cases hL : s.refreshHistory with
      | nil => simp only [hL, List.head?_nil, reduceCtorEq] at hrec₀
      | cons a l =>
          rw [hL] at hrec₀
          rw [List.cons_append, List.head?_cons]
          rw [List.head?_cons] at hrec₀
          exact hrec₀
    · rw [(no_refresh_when_lt_tau refreshPartition trainStep evalPrimal evalRef
        (lt_of_not_ge hle)).2]
      exact hrec₀
  exact ⟨rfl, hs'_part, rfl, hs'_hist, hs'_head⟩

private lemma dlsEpochLoop_step_inv {X : Type*} {d : ℕ} (K₀ : AxisBox d)
    (refreshPartition : X → Finset (AxisBox d)) (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ) (τ : ℝ)
    (stopCrit : DlsEpochTrace X d → Prop) (v₀ : X)
    (hrefresh : ∀ x : X, IsBoxPartition K₀ (refreshPartition x)) :
    ∀ (k : ℕ) (s : DlsEpochTrace X d),
      IsBoxPartition K₀ s.partition →
      s.indicator =
        onlineRelQuadIndicator (evalPrimal s.partition s.iterate)
          (evalRef s.partition s.iterate) τ →
      (∀ rec ∈ s.refreshHistory, rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s.epoch) →
      s.refreshHistory.head? = some (0, v₀, refreshPartition v₀) →
      let s_out := dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit k s
      s.epoch ≤ s_out.epoch ∧ s_out.epoch ≤ s.epoch + k ∧ IsBoxPartition K₀ s_out.partition ∧
        s_out.indicator =
          onlineRelQuadIndicator (evalPrimal s_out.partition s_out.iterate)
            (evalRef s_out.partition s_out.iterate) τ ∧
        (∀ rec ∈ s_out.refreshHistory,
          rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s_out.epoch) ∧
        s_out.refreshHistory.head? = some (0, v₀, refreshPartition v₀)
  | 0, s, hpart, hind, hhist, hhead => ⟨le_rfl, le_rfl, hpart, hind, hhist, hhead⟩
  | k + 1, s, hpart, _, hhist, hhead => by
      have hstep := dlsEpochStep_invariant K₀ refreshPartition trainStep evalPrimal
        evalRef τ hrefresh hpart hhist
      let s₁ := dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s
      by_cases hstop : stopCrit s₁
      · rw [dlsEpochLoop_succ_of_stop _ _ _ _ _ _ _ _ hstop]
        exact ⟨le_trans (Nat.le_succ s.epoch) hstep.1.ge,
          by rw [hstep.1]; omega, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2 _ hhead⟩
      · rw [dlsEpochLoop_succ_of_not_stop _ _ _ _ _ _ _ _ hstop]
        have hrec := dlsEpochLoop_step_inv K₀ refreshPartition trainStep evalPrimal evalRef τ
          stopCrit v₀ hrefresh k s₁ hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 (hstep.2.2.2.2 _ hhead)
        refine ⟨le_trans (le_trans (Nat.le_succ s.epoch) hstep.1.ge) hrec.1, ?_,
          hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
        have hle := hrec.2.1
        dsimp only [s₁] at hle
        rw [hstep.1] at hle
        omega

/-- **Trace invariant of `dlsEpochLoop` (`alg:dls-training`)**: starting from
`dlsInitTrace v₀ T_init τ` for `0 < n` epochs, the final trace `s_out` satisfies `1 ≤ s_out.epoch
≤ n`, nonempty refresh history headed by `(0, v₀, refreshPartition v₀)` with every entry
satisfying `T = refreshPartition x ∧ k < s_out.epoch`, valid partition `IsBoxPartition K₀
s_out.partition`, and active indicator `s_out.indicator = onlineRelQuadIndicator ...`. -/
theorem dlsEpochLoop_invariant {X : Type*} {d : ℕ} (K₀ : AxisBox d)
    (refreshPartition : X → Finset (AxisBox d)) (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ) (τ : ℝ)
    (stopCrit : DlsEpochTrace X d → Prop) {n : ℕ} (hn : 0 < n) (v₀ : X)
    (T_init : Finset (AxisBox d))
    (hrefresh : ∀ x : X, IsBoxPartition K₀ (refreshPartition x)) :
    let s_out := dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
      (dlsInitTrace v₀ T_init τ)
    1 ≤ s_out.epoch ∧ s_out.epoch ≤ n ∧ s_out.refreshHistory ≠ [] ∧
      s_out.refreshHistory.head? = some (0, v₀, refreshPartition v₀) ∧
      (∀ rec ∈ s_out.refreshHistory,
        rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s_out.epoch) ∧
      IsBoxPartition K₀ s_out.partition ∧
      s_out.indicator =
        onlineRelQuadIndicator (evalPrimal s_out.partition s_out.iterate)
          (evalRef s_out.partition s_out.iterate) τ := by
  intro s_out
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  let s₀ := dlsInitTrace v₀ T_init τ
  have h0 := epoch_zero_triggers_refresh refreshPartition trainStep evalPrimal evalRef v₀ T_init τ
  let s₁ := dlsEpochStep refreshPartition trainStep evalPrimal evalRef τ s₀
  have hs1_ep : s₁.epoch = 1 := rfl
  have hs1_ind : s₁.indicator =
      onlineRelQuadIndicator (evalPrimal s₁.partition s₁.iterate)
        (evalRef s₁.partition s₁.iterate) τ := rfl
  have hs1_hist : ∀ rec ∈ s₁.refreshHistory,
      rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s₁.epoch := by
    intro rec hrec; rw [h0.2] at hrec; obtain rfl := List.mem_singleton.mp hrec
    exact ⟨rfl, by simp [hs1_ep]⟩
  have hs1_head : s₁.refreshHistory.head? = some (0, v₀, refreshPartition v₀) := by
    rw [h0.2]; rfl
  have hrun : 1 ≤ s_out.epoch ∧ s_out.epoch ≤ m + 1 ∧ IsBoxPartition K₀ s_out.partition ∧
      s_out.indicator =
        onlineRelQuadIndicator (evalPrimal s_out.partition s_out.iterate)
          (evalRef s_out.partition s_out.iterate) τ ∧
      (∀ rec ∈ s_out.refreshHistory, rec.2.2 = refreshPartition rec.2.1 ∧ rec.1 < s_out.epoch) ∧
      s_out.refreshHistory.head? = some (0, v₀, refreshPartition v₀) := by
    by_cases hstop : stopCrit s₁
    · have hloop : s_out = s₁ := dlsEpochLoop_succ_of_stop _ _ _ _ _ _ _ _ hstop
      rw [hloop, hs1_ep]
      exact ⟨le_rfl, Nat.le_add_left 1 m, h0.1 ▸ hrefresh v₀, hs1_ind,
        hs1_ep ▸ hs1_hist, hs1_head⟩
    · have hloop : s_out =
          dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit m s₁ :=
        dlsEpochLoop_succ_of_not_stop _ _ _ _ _ _ _ _ hstop
      rw [hloop]
      have hinv := dlsEpochLoop_step_inv K₀ refreshPartition trainStep evalPrimal evalRef τ
        stopCrit v₀ hrefresh m s₁ (h0.1 ▸ hrefresh v₀) hs1_ind hs1_hist hs1_head
      rw [hs1_ep, add_comm] at hinv
      exact hinv
  have hne : s_out.refreshHistory ≠ [] := by
    intro he; have hh := hrun.2.2.2.2.2; simp [he] at hh
  exact ⟨hrun.1, hrun.2.1, hne, hrun.2.2.2.2.2, hrun.2.2.2.2.1, hrun.2.2.1, hrun.2.2.2.1⟩

/-- **Single-iterate local relative perturbation control on `dlsEpochLoop`**: at the terminated
state `s_out` of `dlsEpochLoop` (`0 < n`), if `s_out.indicator < τ` and the reference difference
bounds the discretization error at the single active `(s_out.partition, s_out.iterate)` (with no
global quantification over `N`), then local `(A1)` holds at `(s_out.partition, s_out.iterate)`. -/
theorem dlsEpochLoop_local_rel_pert {X : Type*} {d : ℕ} (K₀ : AxisBox d)
    (refreshPartition : X → Finset (AxisBox d)) (trainStep : Finset (AxisBox d) → X → X)
    (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ) (J : X → ℝ) {τ K_rel : ℝ}
    (stopCrit : DlsEpochTrace X d → Prop) {n : ℕ} (hn : 0 < n) (v₀ : X)
    (T_init : Finset (AxisBox d)) (hrefresh : ∀ x : X, IsBoxPartition K₀ (refreshPartition x))
    (hK : 0 < K_rel) (hτ_nn : 0 ≤ τ) (hKτ : K_rel * τ < 1) :
    let s_out := dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
      (dlsInitTrace v₀ T_init τ)
    0 ≤ evalPrimal s_out.partition s_out.iterate →
    |J s_out.iterate - evalPrimal s_out.partition s_out.iterate| ≤
      K_rel * |evalRef s_out.partition s_out.iterate - evalPrimal s_out.partition s_out.iterate| →
    s_out.indicator < τ →
    0 ≤ K_rel * τ / (1 - K_rel * τ) ∧
      |J s_out.iterate - evalPrimal s_out.partition s_out.iterate| ≤
        (K_rel * τ / (1 - K_rel * τ)) * J s_out.iterate := by
  intro s_out hnn href hη
  have hind := (dlsEpochLoop_invariant K₀ refreshPartition trainStep evalPrimal evalRef τ
    stopCrit hn v₀ T_init hrefresh).2.2.2.2.2.2
  rw [hind] at hη
  have hctrl := online_indicator_controls_rel_pert hK hτ_nn hKτ hnn href hη
  exact ⟨hctrl.1, hctrl.2.1⟩

/-- **Active-partition nonlinear Strang convergence on `dlsEpochLoop`**: coupling the loop
invariants of `alg:dls-training` (`dlsEpochLoop`) with Section 2 well-posedness and Section 3
Strang theory on the frozen active discrete loss `evalPrimal s_out.partition` under `(A1)` and
`(A2)` at `(s_out.partition, s_out.iterate)`. -/
theorem dlsEpochLoop_active_strang {X Y : Type*} {d : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (C_T α : ℝ) [IsWellPosedResidualOp T C_T α] (ℓ : Y) {p : ℝ} (hp : 1 ≤ p)
    (N : Set X) (K₀ : AxisBox d) (refreshPartition : X → Finset (AxisBox d))
    (trainStep : Finset (AxisBox d) → X → X) (evalPrimal evalRef : Finset (AxisBox d) → X → ℝ)
    (τ : ℝ) (stopCrit : DlsEpochTrace X d → Prop) {n : ℕ} (hn : 0 < n) (v₀ : X)
    (T_init : Finset (AxisBox d)) (hrefresh : ∀ x : X, IsBoxPartition K₀ (refreshPartition x))
    {ε_rel ε_opt : ℝ}
    (hrel : HasRelPertError N (residualLoss T ℓ p)
      (evalPrimal (dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
        (dlsInitTrace v₀ T_init τ)).partition) ε_rel)
    (hrel_lt : ε_rel < 1)
    (hopt : HasOptimisationError N
      (evalPrimal (dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
        (dlsInitTrace v₀ T_init τ)).partition)
      (dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
        (dlsInitTrace v₀ T_init τ)).iterate ε_opt) :
    let s_out := dlsEpochLoop refreshPartition trainStep evalPrimal evalRef τ stopCrit n
      (dlsInitTrace v₀ T_init τ)
    let u := (existsUnique_eq_of_isWellPosedResidualOp T C_T α ℓ).choose
    1 ≤ s_out.epoch ∧ s_out.epoch ≤ n ∧ IsBoxPartition K₀ s_out.partition ∧
      s_out.refreshHistory.head? = some (0, v₀, refreshPartition v₀) ∧
      T u = ℓ ∧
      ‖s_out.iterate - u‖ ≤ (1 / α) * ((1 / (1 - ε_rel)) *
        ((1 + ε_rel) * sInf (residualLoss T ℓ p '' closure N) + ε_opt)) ^ (1 / p) ∧
      ‖s_out.iterate - u‖ ≤ (1 / α) * ((1 / (1 - ε_rel)) * (C_T ^ p * (1 + ε_rel) *
        sInf ((fun w : X ↦ ‖u - w‖ ^ p) '' closure N) + ε_opt)) ^ (1 / p) := by
  intro s_out u
  have hinv := dlsEpochLoop_invariant K₀ refreshPartition trainStep evalPrimal evalRef τ
    stopCrit hn v₀ T_init hrefresh
  have hstrang := nonlinear_strang_rel_of_isWellPosed T C_T α ℓ hp hrel hrel_lt hopt
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.1,
    hstrang.1, hstrang.2.1, hstrang.2.2⟩

private lemma boxGL_const_mul {d k : ℕ} (a b : Fin d → ℝ) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Quadrature.boxGaussLegendreEval d k a b (fun x ↦ r * f x) =
      r * Quadrature.boxGaussLegendreEval d k a b f := by
  change Quadrature.boxGaussLegendreEval d k a b (fun x ↦ r • f x) = _
  rw [Quadrature.boxGaussLegendreEval_apply, Quadrature.boxEval_smul, smul_eq_mul,
    ← Quadrature.boxGaussLegendreEval_apply]

private lemma sqrt_const_mul_sq {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (a * c ^ 2) ^ (1 / (2 : ℝ)) = Real.sqrt a * c := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ha, Real.sqrt_sq hc]

private lemma unitSquare_quartic_aq_run {c : ℝ} (hc : 0 < c) :
    let K₀ : AxisBox 2 := ⟨0, 1, fun _ ↦ zero_le_one⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 5 * c ^ 2 * x 1 ^ 4
    let Q : AxisBox 2 → ℝ := fun B ↦ Quadrature.boxGaussLegendreEval 2 1 B.lower B.upper f
    let Q' : AxisBox 2 → ℝ := fun B ↦ Quadrature.boxGaussLegendreEval 2 2 B.lower B.upper f
    let zeta : AxisBox 2 → Fin 2 → ℝ := fun B j ↦ genzMalikIndicator f B (1 / 4) j
    let T₁ : Finset (AxisBox 2) := {K₀.bisectMinus 1, K₀.bisectPlus 1}
    (adaptQuadRun (by decide) Q Q' zeta 2 0 (1 / 10) 2 (adaptQuadInit Q Q' {K₀})).partition =
        T₁ ∧ ∑ B ∈ T₁, Q B = (575 / 576 : ℝ) * c ^ 2 ∧ ∑ B ∈ T₁, Q' B = c ^ 2 := by
  intro K₀ f Q Q' zeta T₁
  have hK₀_pos : K₀.IsPositive := fun _ ↦ zero_lt_one; have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hQp_e : ∀ B, Q' B = 5 * c ^ 2 * ∫ x in B.openSet, x 1 ^ 4 := fun B ↦ by
    rw [show Q' B = _ from boxGL_const_mul _ _ _ _, boxGaussLegendreEval_two_quartic_coord B 1]
  have hdel_s : ∀ {B : AxisBox 2}, B.IsPositive → cellErrorEst Q Q' B =
      5 * c ^ 2 * ((1 / 180 : ℝ) * B.edgeLength 0 * B.edgeLength 1 ^ 5) := fun {B} hB ↦ by
    rw [← cellErrorEst_quartic hB, cellErrorEst_apply, cellErrorEst_apply, hQp_e,
      show Q B = _ from boxGL_const_mul _ _ _ _, ← boxGaussLegendreEval_two_quartic_coord B 1,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hne_mp : K₀.bisectMinus 1 ≠ K₀.bisectPlus 1 := bisectMinus_ne_bisectPlus (hK₀_pos 1)
  have hsumQ : ∑ B ∈ T₁, Q B = (575 / 576 : ℝ) * c ^ 2 := by
    dsimp only [Q, f]
    rw [Finset.sum_pair hne_mp, boxGL_const_mul, boxGL_const_mul,
      boxGaussLegendreEval_one_quartic_coord _ 1, boxGaussLegendreEval_one_quartic_coord _ 1]
    simp [K₀, h01]; ring
  have hsumQp : ∑ B ∈ T₁, Q' B = c ^ 2 := by
    rw [Finset.sum_pair hne_mp, hQp_e, hQp_e, ← mul_add,
      ← integral_openSet_eq_bisectMinus_add_bisectPlus K₀ 1
        ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 4).continuousOn
          |>.integrableOn_compact (Quadrature.isCompact_closedBox K₀.lower K₀.upper)),
      integral_openSet_quartic_coord hK₀_pos 1]; simp [K₀]; ring
  let s₀ := adaptQuadInit Q Q' {K₀}
  have hnstop0 : ¬ adaptQuadStopCrit 2 0 (1 / 10) s₀ := by
    have hI0 : s₀.integralEst = (35 / 36 : ℝ) * c ^ 2 := by
      rw [show s₀.integralEst = Q K₀ from Finset.sum_singleton _ _]; dsimp only [Q, f]
      rw [boxGL_const_mul, boxGaussLegendreEval_one_quartic_coord K₀ 1]; simp [K₀]; ring
    have hE0 : s₀.errorEst = (1 / 36 : ℝ) * c ^ 2 := by
      change globalErrorEst {K₀} Q Q' = _
      rw [globalErrorEst_def, Finset.sum_singleton, hdel_s hK₀_pos]; simp [K₀]; ring
    rw [adaptQuadStopCrit_iff, hI0, hE0, sqrt_const_mul_sq (by norm_num) hc.le,
      sqrt_const_mul_sq (by norm_num) hc.le, show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    have hlt1 : Real.sqrt (35 / 36) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    intro hle; rcases le_max_iff.mp hle with h0 | h1 <;> [linarith; nlinarith [hc]]
  have hKmark : markedCell Q Q' {K₀} (Finset.singleton_nonempty K₀) = K₀ :=
    Finset.mem_singleton.mp (markedCell_mem Q Q' {K₀} _)
  have hjmark : markedAxis (by decide : 0 < 2) zeta K₀ = 1 := by
    have ⟨hz0, hz1⟩ := genzMalikIndicator_unitSquare_quartic (a := 5 * c ^ 2) (lam := 1 / 4)
      (by positivity)
    change zeta K₀ 0 = 0 at hz0; change zeta K₀ 1 = 24 * (5 * c ^ 2) * (1 / 4) ^ 4 at hz1
    have hle := le_markedAxis (by decide : 0 < 2) zeta K₀ 1; by_contra hne
    have h0 : markedAxis (by decide : 0 < 2) zeta K₀ = 0 := Fin.ext (by
      have := (markedAxis (by decide : 0 < 2) zeta K₀).isLt; have := Fin.ext_iff.not.mp hne; omega)
    rw [h0, hz0, hz1] at hle; linarith [(by positivity : 0 < 24 * (5 * c ^ 2) * (1 / 4 : ℝ) ^ 4)]
  let s₁ := adaptQuadRefineStep (by decide : 0 < 2) Q Q' zeta s₀
  have hs1_part : s₁.partition = T₁ := by
    dsimp only [s₁]; rw [adaptQuadRefineStep_eq (by decide : 0 < 2) Q Q' zeta (s := s₀)
      (Finset.singleton_nonempty K₀)]
    simp only [s₀, adaptQuadInit_partition, hKmark, hjmark, Finset.erase_singleton,
      Finset.empty_union]; rfl
  have hs1_m := (adaptQuadRefineStep_spec (by decide : 0 < 2) Q Q' zeta
    (isBoxPartition_singleton hK₀_pos) (adaptQuadInit_matchesQuadSums Q Q' {K₀})).2.2
  have hstop1 : adaptQuadStopCrit 2 0 (1 / 10) s₁ := by
    have hE1 : s₁.errorEst = (1 / 576 : ℝ) * c ^ 2 := by
      rw [hs1_m.2, hs1_part, globalErrorEst_def, Finset.sum_pair hne_mp,
        hdel_s (isPositive_bisectMinus hK₀_pos 1), hdel_s (isPositive_bisectPlus hK₀_pos 1)]
      simp [K₀, h01]; ring
    rw [adaptQuadStopCrit_iff, hs1_m.1, hs1_part, hsumQ, hE1, sqrt_const_mul_sq (by norm_num) hc.le,
      sqrt_const_mul_sq (by norm_num) hc.le, show (1 / 576 : ℝ) = (1 / 24) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    have h910 : (9 / 10 : ℝ) ≤ Real.sqrt (575 / 576) := by
      rw [Real.le_sqrt' (by norm_num)]; norm_num
    exact le_max_of_le_right (by nlinarith [hc])
  rw [adaptQuadRun_succ_of_not_stop (by decide) Q Q' zeta 2 0 (1 / 10) 1 hnstop0,
    adaptQuadRun_succ_of_stop (by decide) Q Q' zeta 2 0 (1 / 10) 0 hstop1]
  exact ⟨hs1_part, hsumQ, hsumQp⟩

/-- Full-pipeline concrete multi-epoch witness on `[0, 1]^2` and `shearResidualOp`:
anisotropic bisection along axis `1` in `adaptQuadRun`, partition- and iterate-dependent gradient
step `(2, 0) → (2, 1/4) → (2, 1/2)`, epoch-0 refresh and epoch-1 reuse (`τ = 1 / 5`),
`trace.indicator < τ`, `trace.partition = part u_tilde`, and the active-partition Strang bound
from `dlsEpochLoop_active_strang`. -/
theorem adaptive_dls_strang_shear_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let N : Set X := {x : X | x 0 = 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 / 2}
    let ℓ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 5 else 3
    let u_tilde : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 1 / 2
    let u₀ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 0
    let K₀ : AxisBox 2 := ⟨0, 1, fun _ ↦ zero_le_one⟩
    let f_v : X → EuclideanSpace ℝ (Fin 2) → ℝ := fun v x ↦
      5 * (residualLoss shearResidualOp ℓ 2 v) ^ 2 * x 1 ^ 4
    let Q_cell : X → AxisBox 2 → ℝ := fun v B ↦
      Quadrature.boxGaussLegendreEval 2 1 B.lower B.upper (f_v v)
    let Q'_cell : X → AxisBox 2 → ℝ := fun v B ↦
      Quadrature.boxGaussLegendreEval 2 2 B.lower B.upper (f_v v)
    let zeta : X → AxisBox 2 → Fin 2 → ℝ := fun v B j ↦ genzMalikIndicator (f_v v) B (1 / 4) j
    let aqRun : X → AdaptiveQuadIter 2 := fun v ↦
      adaptQuadRun (by decide) (Q_cell v) (Q'_cell v) (zeta v) 2 0 (1 / 10) 2
        (adaptQuadInit (Q_cell v) (Q'_cell v) {K₀})
    let part : X → Finset (AxisBox 2) := fun v ↦ (aqRun v).partition
    let evalPrimal : Finset (AxisBox 2) → X → ℝ := fun T v ↦ compositeQuadLoss T (Q_cell v) 2
    let evalRef : Finset (AxisBox 2) → X → ℝ := fun T v ↦ compositeQuadLoss T (Q'_cell v) 2
    let stepCand : X → X := fun x ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 else min (1 / 2) (x 1 + 1 / 4)
    let trainStep : Finset (AxisBox 2) → X → X := fun T x ↦
      if evalPrimal T (stepCand x) < evalPrimal T x then stepCand x else x
    let trace := dlsEpochLoop part trainStep evalPrimal evalRef (1 / 5)
      (fun s ↦ s.epoch = 2) 2 (dlsInitTrace u₀ {K₀} (1 / 5))
    let u := (existsUnique_eq_of_isWellPosedResidualOp shearResidualOp 4 1 ℓ).choose
    trace.epoch = 2 ∧ trace.iterate = u_tilde ∧ trace.refreshHistory = [(0, u₀, part u₀)] ∧
      trace.partition = part u_tilde ∧ IsBoxPartition K₀ trace.partition ∧
      trace.partition.card = 2 ∧ trace.indicator < 1 / 5 ∧
      ‖trace.iterate - u‖ ≤ (1 / 1) * ((1 / (1 - (1 / 4 : ℝ))) *
        ((4 : ℝ) ^ (2 : ℝ) * (1 + (1 / 4 : ℝ)) *
          sInf ((fun w : X ↦ ‖u - w‖ ^ (2 : ℝ)) '' closure N) + 0)) ^ (1 / (2 : ℝ)) := by
  intro X N ℓ u_tilde u₀ K₀ f_v Q_cell Q'_cell zeta aqRun part evalPrimal evalRef stepCand
    trainStep trace u
  have hK₀_pos : K₀.IsPositive := fun _ ↦ zero_lt_one
  let T₁ : Finset (AxisBox 2) := {K₀.bisectMinus 1, K₀.bisectPlus 1}
  have hne_mp : K₀.bisectMinus 1 ≠ K₀.bisectPlus 1 := bisectMinus_ne_bisectPlus (hK₀_pos 1)
  have hJ_pos : ∀ v ∈ N, 0 < residualLoss shearResidualOp ℓ 2 v := fun v ⟨hv0, _, _⟩ ↦ by
    rw [residualLoss_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [shearResidualOp_apply, PiLp.sub_apply, Fin.isValue, ℓ, hv0, Real.norm_eq_abs,
      sq_abs]; norm_num; nlinarith
  let u₁ : X := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 2 else 1 / 4
  have hu0_mem : u₀ ∈ N := by simp [N, u₀]
  have hu1_mem : u₁ ∈ N := by simp [N, u₁]; norm_num
  have hut_mem : u_tilde ∈ N := by simp [N, u_tilde]
  have haq_all : ∀ v ∈ N, part v = T₁ ∧
      evalPrimal T₁ v = Real.sqrt (575 / 576) * residualLoss shearResidualOp ℓ 2 v ∧
      evalRef T₁ v = residualLoss shearResidualOp ℓ 2 v := fun v hv ↦ by
    obtain ⟨hpv, hQs, hQps⟩ := unitSquare_quartic_aq_run (hJ_pos v hv)
    have hpv' : part v = T₁ := hpv
    have hQs' : ∑ B ∈ T₁, Q_cell v B =
        (575 / 576 : ℝ) * (residualLoss shearResidualOp ℓ 2 v) ^ 2 := hQs
    have hQps' : ∑ B ∈ T₁, Q'_cell v B = (residualLoss shearResidualOp ℓ 2 v) ^ 2 := hQps
    refine ⟨hpv', ?_, ?_⟩
    · rw [show evalPrimal T₁ v = compositeQuadLoss T₁ (Q_cell v) 2 from rfl,
        compositeQuadLoss_apply, hQs', sqrt_const_mul_sq (by norm_num) (hJ_pos v hv).le]
    · rw [show evalRef T₁ v = compositeQuadLoss T₁ (Q'_cell v) 2 from rfl,
        compositeQuadLoss_apply, hQps', ← Real.sqrt_eq_rpow, Real.sqrt_sq (hJ_pos v hv).le]
  have hη_lt : ∀ v ∈ N,
      onlineRelQuadIndicator (evalPrimal T₁ v) (evalRef T₁ v) (1 / 5) < 1 / 5 := by
    intro v hv; have hJv := hJ_pos v hv
    have h910 : (9 / 10 : ℝ) < Real.sqrt (575 / 576) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hlt1 : Real.sqrt (575 / 576) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hp : 0 < Real.sqrt (575 / 576) * residualLoss shearResidualOp ℓ 2 v := by positivity
    rw [(haq_all v hv).2.1, (haq_all v hv).2.2, onlineRelQuadIndicator_apply]
    simp only [hp, ↓reduceIte]; rw [div_lt_iff₀ hp, show residualLoss shearResidualOp ℓ 2 v -
        Real.sqrt (575 / 576) * residualLoss shearResidualOp ℓ 2 v =
        (1 - Real.sqrt (575 / 576)) * residualLoss shearResidualOp ℓ 2 v by ring,
      abs_of_nonneg (mul_nonneg (by linarith) hJv.le)]; nlinarith
  have hcand0 : stepCand u₀ = u₁ := by
    ext i; fin_cases i <;> simp [stepCand, u₀, u₁]; norm_num
  have hcand1 : stepCand u₁ = u_tilde := by
    ext i; fin_cases i <;> simp [stepCand, u₁, u_tilde]; norm_num
  have hJu0 : residualLoss shearResidualOp ℓ 2 u₀ = 10 := by
    rw [residualLoss_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [shearResidualOp_apply, u₀, ℓ]; norm_num
  have hJu1 : residualLoss shearResidualOp ℓ 2 u₁ = 45 / 8 := by
    rw [residualLoss_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [shearResidualOp_apply, u₁, ℓ]; norm_num
  have hJut : residualLoss shearResidualOp ℓ 2 u_tilde = 5 / 2 := by
    rw [residualLoss_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [shearResidualOp_apply, u_tilde, ℓ]; norm_num
  have hstep0_tr : trainStep (part u₀) u₀ = u₁ := by
    dsimp only [trainStep]; rw [(haq_all u₀ hu0_mem).1, hcand0, (haq_all u₁ hu1_mem).2.1,
      (haq_all u₀ hu0_mem).2.1, hJu1, hJu0]
    have hsq : 0 < Real.sqrt (575 / 576) := Real.sqrt_pos.mpr (by norm_num)
    simp only [mul_lt_mul_iff_right₀ hsq]; norm_num
  have hstep1_tr : trainStep T₁ u₁ = u_tilde := by
    dsimp only [trainStep]; rw [hcand1, (haq_all u_tilde hut_mem).2.1, (haq_all u₁ hu1_mem).2.1,
      hJut, hJu1]
    have hsq : 0 < Real.sqrt (575 / 576) := Real.sqrt_pos.mpr (by norm_num)
    simp only [mul_lt_mul_iff_right₀ hsq]; norm_num
  have hstep0 := epoch_zero_triggers_refresh part trainStep evalPrimal evalRef u₀ {K₀} (1 / 5)
  let s₁ := dlsEpochStep part trainStep evalPrimal evalRef (1 / 5) (dlsInitTrace u₀ {K₀} (1 / 5))
  have hs1_part : s₁.partition = T₁ := hstep0.1.trans (haq_all u₀ hu0_mem).1
  have hs1_iter : s₁.iterate = u₁ := by
    dsimp only [s₁, dlsEpochStep]
    simp only [dlsInitTrace, le_rfl, ↓reduceIte]
    exact hstep0_tr
  have hs1_ind : s₁.indicator < 1 / 5 := by
    change onlineRelQuadIndicator (evalPrimal s₁.partition s₁.iterate)
      (evalRef s₁.partition s₁.iterate) (1 / 5) < 1 / 5
    rw [hs1_part, hs1_iter]; exact hη_lt u₁ hu1_mem
  have htrace_eq : trace = dlsEpochStep part trainStep evalPrimal evalRef (1 / 5) s₁ := by
    classical
    have hs1_nstop : ¬ (s₁.epoch = 2) := by change ¬ (1 = 2); decide
    dsimp only [trace, dlsEpochLoop]; split_ifs with h1 <;> [exact absurd h1 hs1_nstop; rfl; rfl]
  have hno1 := no_refresh_when_lt_tau part trainStep evalPrimal evalRef hs1_ind
  have htrace_part : trace.partition = T₁ := by rw [htrace_eq, hno1.1, hs1_part]
  have htrace_iter : trace.iterate = u_tilde := by
    rw [htrace_eq]; dsimp only [dlsEpochStep]
    simp only [not_le.mpr hs1_ind, ↓reduceIte, hs1_part, hs1_iter]
    exact hstep1_tr
  have htrace_hist : trace.refreshHistory = [(0, u₀, part u₀)] := by
    rw [htrace_eq, hno1.2, hstep0.2]
  have htrace_ind : trace.indicator < 1 / 5 := by
    rw [htrace_eq]; dsimp only [dlsEpochStep]
    simp only [not_le.mpr hs1_ind, ↓reduceIte, hs1_part, hs1_iter, hstep1_tr]
    exact hη_lt u_tilde hut_mem
  have hN_closed : IsClosed N := by
    rw [show N = (EuclideanSpace.proj 0) ⁻¹' {2} ∩ ((EuclideanSpace.proj 1) ⁻¹' Set.Icc 0 (1 / 2))
      from by ext x; simp [N, Set.mem_Icc]]
    exact (isClosed_singleton.preimage (EuclideanSpace.proj 0).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
  have hrefresh : ∀ x : X, IsBoxPartition K₀ (part x) := fun x ↦
    (adaptQuadRun_invariant (by decide) (Q_cell x) (Q'_cell x) (zeta x) 2 0 (1 / 10) K₀ 2
      (isBoxPartition_singleton hK₀_pos) (adaptQuadInit_matchesQuadSums (Q_cell x) (Q'_cell x)
        {K₀})).1
  have hrel_T1 : HasRelPertError N (residualLoss shearResidualOp ℓ 2) (evalPrimal trace.partition)
      (1 / 4) := by
    refine ⟨by norm_num, fun v hv ↦ ?_⟩
    rw [htrace_part, (haq_all v hv).2.1]
    have h910 : (9 / 10 : ℝ) ≤ Real.sqrt (575 / 576) := by
      rw [Real.le_sqrt' (by norm_num)]; norm_num
    have hlt1 : Real.sqrt (575 / 576) ≤ 1 := by rw [Real.sqrt_le_iff]; norm_num
    have hnn := residualLoss_nonneg shearResidualOp ℓ 2 v
    rw [show residualLoss shearResidualOp ℓ 2 v -
        Real.sqrt (575 / 576) * residualLoss shearResidualOp ℓ 2 v =
        (1 - Real.sqrt (575 / 576)) * residualLoss shearResidualOp ℓ 2 v by ring,
      abs_of_nonneg (mul_nonneg (by linarith) hnn)]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn
  have hmin_ut : trace.iterate ∈ manifoldArgminSet N (evalPrimal trace.partition) := by
    rw [htrace_iter, htrace_part, mem_manifoldArgminSet_iff, hN_closed.closure_eq]
    refine ⟨hut_mem, fun w hw ↦ ?_⟩
    rw [(haq_all w hw).2.1, (haq_all u_tilde hut_mem).2.1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases hw with ⟨hw0, _, _⟩
    simp only [residualLoss_apply, Real.rpow_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      shearResidualOp_apply, PiLp.sub_apply, Fin.isValue, u_tilde, ℓ, hw0, Real.norm_eq_abs,
      sq_abs]; norm_num; nlinarith [sq_nonneg (w 1 - 1 / 2)]
  have hopt_T1 : HasOptimisationError N (evalPrimal trace.partition) trace.iterate 0 :=
    ⟨htrace_iter ▸ hut_mem, trace.iterate, hmin_ut, by simp⟩
  have hstrang := (dlsEpochLoop_active_strang shearResidualOp 4 1 ℓ (by norm_num : (1 : ℝ) ≤ 2)
    N K₀ part trainStep evalPrimal evalRef (1 / 5) (fun s ↦ s.epoch = 2) (by decide) u₀ {K₀}
    hrefresh hrel_T1 (by norm_num) hopt_T1).2.2.2.2.2.2
  have hpart_T1 : IsBoxPartition K₀ T₁ := by simpa [T₁] using
    (isBoxPartition_bisect (isBoxPartition_singleton hK₀_pos) (Finset.mem_singleton_self K₀) 1).1
  exact ⟨by rw [htrace_eq]; rfl, htrace_iter, htrace_hist,
    htrace_part.trans (haq_all u_tilde hut_mem).1.symm, htrace_part ▸ hpart_T1,
    htrace_part ▸ Finset.card_pair hne_mp, htrace_ind, hstrang⟩

end RefreshTrainingAndConvergence

end Papers.arxiv_2605_00308
