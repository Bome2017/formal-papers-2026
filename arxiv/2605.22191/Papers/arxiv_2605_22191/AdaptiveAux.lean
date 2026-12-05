module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.EpochLyapunov

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Horizon-Free Rollout and Anytime Epoch Regret for `TP-VR-Opt+`

Formalization of the horizon-free nested time/sensitivity-doubling rollout of `TP-VR-Opt+`
(`alg:tp-vr-adaptive`), filtration adaptedness, domain feasibility, good-prefix optimistic OGD
recurrence, and anytime epoch regret bounds (`lem:epoch-regret-anytime`) in `arXiv:2605.22191v1`.

## Main declarations

- `Papers.arxiv_2605_22191.adaptiveEta`, `Papers.arxiv_2605_22191.phaseOfRound`,
  `Papers.arxiv_2605_22191.tpvrPlusStep`, `Papers.arxiv_2605_22191.tpvrPlusPhaseInit`,
  `Papers.arxiv_2605_22191.tpvrPlusPhaseStep`, `Papers.arxiv_2605_22191.tpvrPlusEpoch`,
  `Papers.arxiv_2605_22191.tpvrPlusAux`, `Papers.arxiv_2605_22191.tpvrPlusCenter`,
  `Papers.arxiv_2605_22191.tpvrPlusPlay`, `Papers.arxiv_2605_22191.tpvrPlusGrad`:
  horizon-free anytime rollout of `TP-VR-Opt+` (`alg:tp-vr-adaptive`), adaptedness, and domain
  feasibility.
- `Papers.arxiv_2605_22191.pathwise_epoch_regret_le`,
  `Papers.arxiv_2605_22191.epoch_regret_anytime_trigger`,
  `Papers.arxiv_2605_22191.epoch_regret_anytime`: anytime epoch regret bounds on `J_{k,e}`
  (`lem:epoch-regret-anytime`, repaired with the stopping-round trigger term).

## Source correspondence

Corresponds to `arXiv:2605.22191v1`, `sec:tp-vr-adaptive` (`twopoint_vr.tex` lines 246–297) and
`app_two_point.tex` lines 683–725:
- Algorithm `alg:tp-vr-adaptive` (`TP-VR-Opt+`): `tpvrPlusStep`, `tpvrPlusPhaseInit`,
  `tpvrPlusCenter`, `tpvrPlusPlay`, `tpvrPlusGrad`.
- Lemma `lem:epoch-regret-anytime`: `epoch_regret_anytime_trigger`, `epoch_regret_anytime`.

## Formalization Notes

See `README.md#formalization-notes` for the stopping-round conditioning repair on
`lem:epoch-regret-anytime` (`app_two_point.tex:699`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Adaptive Step-Size Schedule and Round-to-Phase Index -/

section AdaptiveRollout

/-- Adaptive step size `η = D / √(8 d S)` used in `TP-VR-Opt+` (`alg:tp-vr-adaptive`). -/
def adaptiveEta (D : ℝ) (d : ℕ) (S : ℝ) : ℝ :=
  D / Real.sqrt (8 * (d : ℝ) * S)

lemma adaptiveEta_def :
    adaptiveEta = fun (D : ℝ) (d : ℕ) (S : ℝ) ↦ D / Real.sqrt (8 * (d : ℝ) * S) := by rfl

@[simp] lemma adaptiveEta_apply (D : ℝ) (d : ℕ) (S : ℝ) :
    adaptiveEta D d S = D / Real.sqrt (8 * (d : ℝ) * S) := by rfl

lemma adaptiveEta_pos {D S : ℝ} {d : ℕ} [NeZero d] (hD : 0 < D) (hS : 0 < S) :
    0 < adaptiveEta D d S := by
  rw [adaptiveEta_apply]
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  positivity

lemma adaptiveEta_nonneg {D : ℝ} (hD : 0 ≤ D) (d : ℕ) (S : ℝ) :
    0 ≤ adaptiveEta D d S := by
  rw [adaptiveEta_apply]; positivity

/-- Evaluation of `D^2 / (2 η) + η R ≤ 3 √2 D √(d S)` when `η = adaptiveEta D d S` and
`R ≤ 8 d S` (the optimistic OGD term in `lem:epoch-regret-anytime`). -/
lemma adaptiveEta_regret_bound {D S R : ℝ} {d : ℕ} [NeZero d]
    (hD : 0 < D) (hS : 0 < S) (hR : R ≤ 8 * (d : ℝ) * S) :
    D ^ 2 / (2 * adaptiveEta D d S) + adaptiveEta D d S * R ≤
      3 * Real.sqrt 2 * D * Real.sqrt ((d : ℝ) * S) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have h8dS : 0 < 8 * (d : ℝ) * S := by positivity
  have hsq_pos : 0 < Real.sqrt (8 * (d : ℝ) * S) := Real.sqrt_pos.2 h8dS
  have hη_nn : 0 ≤ adaptiveEta D d S := (adaptiveEta_pos hD hS).le
  have hmul : adaptiveEta D d S * R ≤ adaptiveEta D d S * (8 * (d : ℝ) * S) :=
    mul_le_mul_of_nonneg_left hR hη_nn
  have hsq8 : Real.sqrt (8 * (d : ℝ) * S) =
      2 * Real.sqrt 2 * Real.sqrt ((d : ℝ) * S) := by
    rw [show 8 * (d : ℝ) * S = (2 : ℝ) ^ 2 * (2 * ((d : ℝ) * S)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, Real.sqrt_mul zero_le_two]
    ring
  have h1 : D ^ 2 / (2 * adaptiveEta D d S) = (D / 2) * Real.sqrt (8 * (d : ℝ) * S) := by
    rw [adaptiveEta_apply]; field_simp [hD.ne', hsq_pos.ne']
  have h2 : adaptiveEta D d S * (8 * (d : ℝ) * S) = D * Real.sqrt (8 * (d : ℝ) * S) := by
    rw [adaptiveEta_apply, div_mul_eq_mul_div, div_eq_iff hsq_pos.ne']
    rw [mul_assoc D, Real.mul_self_sqrt h8dS.le]
  calc D ^ 2 / (2 * adaptiveEta D d S) + adaptiveEta D d S * R
      ≤ D ^ 2 / (2 * adaptiveEta D d S) + adaptiveEta D d S * (8 * (d : ℝ) * S) := by linarith
    _ = (3 / 2) * D * Real.sqrt (8 * (d : ℝ) * S) := by rw [h1, h2]; ring
    _ = 3 * Real.sqrt 2 * D * Real.sqrt ((d : ℝ) * S) := by rw [hsq8]; ring

/-- Zero-based phase index `k = ⌊log₂(t + 1)⌋` containing 0-based round `t`. -/
def phaseOfRound (t : ℕ) : ℕ :=
  Nat.log 2 (t + 1)

lemma phaseOfRound_def : phaseOfRound = fun t ↦ Nat.log 2 (t + 1) := by rfl

@[simp] lemma phaseOfRound_apply (t : ℕ) : phaseOfRound t = Nat.log 2 (t + 1) := by rfl

lemma phaseStart_phaseOfRound_le (t : ℕ) : phaseStart (phaseOfRound t) ≤ t := by
  have h := Nat.pow_log_le_self 2 (by omega : t + 1 ≠ 0)
  rw [phaseStart_apply, phaseOfRound_apply]; omega

lemma lt_phaseStart_phaseOfRound_succ (t : ℕ) : t < phaseStart (phaseOfRound t + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t + 1)
  have h1 : 1 ≤ 2 ^ (Nat.log 2 (t + 1) + 1) := Nat.one_le_pow _ 2 (by decide)
  rw [phaseStart_apply, phaseOfRound_apply]; omega

lemma mem_Ico_phaseOfRound (t : ℕ) :
    t ∈ Finset.Ico (phaseStart (phaseOfRound t)) (phaseStart (phaseOfRound t + 1)) :=
  Finset.mem_Ico.2 ⟨phaseStart_phaseOfRound_le t, lt_phaseStart_phaseOfRound_succ t⟩

lemma phaseOfRound_eq_of_mem_Ico {k t : ℕ}
    (ht : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1))) :
    phaseOfRound t = k := by
  rw [Finset.mem_Ico, phaseStart_apply, phaseStart_apply] at ht
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  rw [phaseOfRound_apply, Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
  omega

lemma phaseOfRound_eq_of_mem_phaseRounds {T k t : ℕ} (ht : t ∈ phaseRounds T k) :
    phaseOfRound t = k := by
  rw [mem_phaseRounds] at ht
  exact phaseOfRound_eq_of_mem_Ico (Finset.mem_Ico.2 ⟨ht.1, ht.2.2⟩)

/-! ### Horizon-Free `TP-VR-Opt+` Rollout (`alg:tp-vr-adaptive`) -/

/-- Per-round transition of `TP-VR-Opt+` inside phase `k` with phase-entry vector `init`. -/
def tpvrPlusStep {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (k : ℕ) (init : Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Ω → (EuclideanSpace ℝ (Fin d) × ℝ) :=
  fun t e st ω ↦
    let raw := if t = phaseStart k then init ω else st
    let S_e := phaseBudget (adaptiveSmin L) e
    let η_e := adaptiveEta dom.D d S_e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    let y'_in := dom.projShrunk (δ_e / dom.r) raw
    let y_t := dom.projShrunk (δ_e / dom.r) (y'_in - η_e • m t ω)
    let gHat_t := tpvrGradEst d (f t) y_t (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ_e
    let y'_next := dom.projShrunk (δ_e / dom.r) (y'_in - η_e • gHat_t)
    (y'_next, ‖gHat_t - m t ω‖ ^ 2)

lemma tpvrPlusStep_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (k : ℕ) (init : Ω → EuclideanSpace ℝ (Fin d)) (t e : ℕ)
    (st : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    tpvrPlusStep dom L β f m v k init t e st ω =
      let raw := if t = phaseStart k then init ω else st
      let S_e := phaseBudget (adaptiveSmin L) e
      let η_e := adaptiveEta dom.D d S_e
      let δ_e := adaptiveDelta dom β (phaseLen k) S_e
      let y'_in := dom.projShrunk (δ_e / dom.r) raw
      let y_t := dom.projShrunk (δ_e / dom.r) (y'_in - η_e • m t ω)
      let gHat_t := tpvrGradEst d (f t) y_t (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ_e
      let y'_next := dom.projShrunk (δ_e / dom.r) (y'_in - η_e • gHat_t)
      (y'_next, ‖gHat_t - m t ω‖ ^ 2) := by rfl

/-- Phase-entry iterate `y'_{a_k}` passed into phase `k` of `TP-VR-Opt+` (`alg:tp-vr-adaptive`). -/
def tpvrPlusPhaseInit {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ y0
  | k + 1 =>
      phaseRunState
        (tpvrPlusStep dom L β f m v k (tpvrPlusPhaseInit dom L β f m v y0 k))
        (adaptiveSmin L) d (phaseStart k) 0 (phaseStart (k + 1))

@[simp] lemma tpvrPlusPhaseInit_zero {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    tpvrPlusPhaseInit dom L β f m v y0 0 ω = y0 := by rfl

/-- Instantiated per-round transition of `TP-VR-Opt+` in phase `k`. -/
def tpvrPlusPhaseStep {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin d) → Ω → (EuclideanSpace ℝ (Fin d) × ℝ) :=
  tpvrPlusStep dom L β f m v k (tpvrPlusPhaseInit dom L β f m v y0 k)

lemma tpvrPlusPhaseStep_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    tpvrPlusPhaseStep dom L β f m v y0 k =
      tpvrPlusStep dom L β f m v k (tpvrPlusPhaseInit dom L β f m v y0 k) := by rfl

lemma tpvrPlusPhaseInit_succ {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    tpvrPlusPhaseInit dom L β f m v y0 (k + 1) =
      phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
        (adaptiveSmin L) d (phaseStart k) 0 (phaseStart (k + 1)) := by rfl

/-- Horizon-free active sensitivity epoch index at global 0-based round `t` of `TP-VR-Opt+`. -/
def tpvrPlusEpoch {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℕ :=
  let k := phaseOfRound t
  phaseRunEpoch (tpvrPlusPhaseStep dom L β f m v y0 k) (adaptiveSmin L) d (phaseStart k) 0 t ω

lemma tpvrPlusEpoch_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrPlusEpoch dom L β f m v y0 t ω =
      phaseRunEpoch (tpvrPlusPhaseStep dom L β f m v y0 (phaseOfRound t))
        (adaptiveSmin L) d (phaseStart (phaseOfRound t)) 0 t ω := by rfl

/-- Horizon-free projected auxiliary iterate `y'_t` at round `t` of `TP-VR-Opt+` (projected onto
the active shrunken domain at phase and epoch boundaries). -/
def tpvrPlusAux {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let k := phaseOfRound t
  let e := tpvrPlusEpoch dom L β f m v y0 t ω
  let δ_e := adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L) e)
  let raw := if t = phaseStart k then tpvrPlusPhaseInit dom L β f m v y0 k ω
    else phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 t ω
  dom.projShrunk (δ_e / dom.r) raw

lemma tpvrPlusAux_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrPlusAux dom L β f m v y0 t ω =
      let k := phaseOfRound t
      let e := tpvrPlusEpoch dom L β f m v y0 t ω
      let δ_e := adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L) e)
      let raw := if t = phaseStart k then tpvrPlusPhaseInit dom L β f m v y0 k ω
        else phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
          (adaptiveSmin L) d (phaseStart k) 0 t ω
      dom.projShrunk (δ_e / dom.r) raw := by rfl

/-- Horizon-free center sequence `y_t = Π_{X_α}(y'_t - η_t m_t)` of `TP-VR-Opt+`
(`alg:tp-vr-adaptive`). -/
def tpvrPlusCenter {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let k := phaseOfRound t
  let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
  let η_e := adaptiveEta dom.D d S_e
  let δ_e := adaptiveDelta dom β (phaseLen k) S_e
  dom.projShrunk (δ_e / dom.r) (tpvrPlusAux dom L β f m v y0 t ω - η_e • m t ω)

lemma tpvrPlusCenter_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrPlusCenter dom L β f m v y0 t ω =
      let k := phaseOfRound t
      let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
      let η_e := adaptiveEta dom.D d S_e
      let δ_e := adaptiveDelta dom β (phaseLen k) S_e
      dom.projShrunk (δ_e / dom.r) (tpvrPlusAux dom L β f m v y0 t ω - η_e • m t ω) := by rfl

/-- Horizon-free played decision sequence `x_t = y_t + δ_t v_t` of `TP-VR-Opt+`
(`alg:tp-vr-adaptive`). -/
def tpvrPlusPlay {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let k := phaseOfRound t
  let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
  let δ_e := adaptiveDelta dom β (phaseLen k) S_e
  tpvrPlusCenter dom L β f m v y0 t ω + δ_e • (v t ω : EuclideanSpace ℝ (Fin d))

lemma tpvrPlusPlay_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrPlusPlay dom L β f m v y0 t ω =
      let k := phaseOfRound t
      let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
      let δ_e := adaptiveDelta dom β (phaseLen k) S_e
      tpvrPlusCenter dom L β f m v y0 t ω +
        δ_e • (v t ω : EuclideanSpace ℝ (Fin d)) := by rfl

/-- Horizon-free variance-reduced gradient estimator `gHat_t` of `TP-VR-Opt+`
(`alg:tp-vr-adaptive`). -/
def tpvrPlusGrad {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let k := phaseOfRound t
  let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
  let δ_e := adaptiveDelta dom β (phaseLen k) S_e
  tpvrGradEst d (f t) (tpvrPlusCenter dom L β f m v y0 t ω) (m t ω)
    (v t ω : EuclideanSpace ℝ (Fin d)) δ_e

lemma tpvrPlusGrad_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrPlusGrad dom L β f m v y0 t ω =
      let k := phaseOfRound t
      let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
      let δ_e := adaptiveDelta dom β (phaseLen k) S_e
      tpvrGradEst d (f t) (tpvrPlusCenter dom L β f m v y0 t ω) (m t ω)
        (v t ω : EuclideanSpace ℝ (Fin d)) δ_e := by rfl

lemma tpvrPlusEpoch_eq_of_mem {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k t : ℕ}
    (ht : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1))) (ω : Ω) :
    tpvrPlusEpoch dom L β f m v y0 t ω =
      phaseRunEpoch (tpvrPlusPhaseStep dom L β f m v y0 k)
        (adaptiveSmin L) d (phaseStart k) 0 t ω := by
  dsimp only [tpvrPlusEpoch]
  rw [phaseOfRound_eq_of_mem_Ico ht]

lemma tpvrPlusStepRes_eq_of_mem {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k t : ℕ}
    (ht : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1))) (ω : Ω) :
    phaseStepRes (tpvrPlusPhaseStep dom L β f m v y0 k)
        (adaptiveSmin L) d (phaseStart k) 0 t ω =
      ‖tpvrPlusGrad dom L β f m v y0 t ω - m t ω‖ ^ 2 := by
  have hk := phaseOfRound_eq_of_mem_Ico ht
  rw [phaseStepRes_eq]
  dsimp only [tpvrPlusGrad, tpvrPlusCenter, tpvrPlusAux, tpvrPlusEpoch]
  rw [hk]
  rfl

lemma tpvrPlusPhaseState_succ_of_mem {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k t : ℕ}
    (ht : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1))) (ω : Ω) :
    let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
    let η_e := adaptiveEta dom.D d S_e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
        (adaptiveSmin L) d (phaseStart k) 0 (t + 1) ω =
      dom.projShrunk (δ_e / dom.r)
        (tpvrPlusAux dom L β f m v y0 t ω - η_e • tpvrPlusGrad dom L β f m v y0 t ω) := by
  have ha : phaseStart k ≤ t := (Finset.mem_Ico.1 ht).1
  have hk := phaseOfRound_eq_of_mem_Ico ht
  rw [phaseRunState_succ_of_le _ _ _ _ _ ha ω]
  dsimp only [tpvrPlusGrad, tpvrPlusCenter, tpvrPlusAux, tpvrPlusEpoch]
  rw [hk]
  rfl

/-- On consecutive rounds inside `phaseEpochGoodRounds`, `tpvrPlusAux` follows the exact
uninterrupted optimistic projected-gradient update without re-projection drift. -/
lemma tpvrPlusAux_succ_of_mem_goodRounds {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k b e t : ℕ} (hb : b ≤ phaseStart (k + 1)) {ω : Ω}
    (ht : t ∈ phaseEpochGoodRounds (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 b e ω)
    (ht1 : t + 1 ∈ phaseEpochGoodRounds (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 b e ω) :
    let S_e := phaseBudget (adaptiveSmin L) e
    let η_e := adaptiveEta dom.D d S_e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    tpvrPlusAux dom L β f m v y0 (t + 1) ω =
      dom.projShrunk (δ_e / dom.r)
        (tpvrPlusAux dom L β f m v y0 t ω - η_e • tpvrPlusGrad dom L β f m v y0 t ω) := by
  have ht_ep := (mem_phaseEpochGoodRounds _ _ _ _ _ _ _ _ _).1 ht
  have ht1_ep := (mem_phaseEpochGoodRounds _ _ _ _ _ _ _ _ _).1 ht1
  rw [mem_phaseEpochRounds] at ht_ep ht1_ep
  have ht_Ico : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
    Finset.mem_Ico.2 ⟨ht_ep.1.1, ht_ep.1.2.1.trans_le hb⟩
  have ht1_Ico : t + 1 ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
    Finset.mem_Ico.2 ⟨ht1_ep.1.1, ht1_ep.1.2.1.trans_le hb⟩
  have hk_t1 := phaseOfRound_eq_of_mem_Ico ht1_Ico
  have hep_t : tpvrPlusEpoch dom L β f m v y0 t ω = e := by
    rw [tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ ht_Ico, ht_ep.1.2.2]
  have hep_t1 : tpvrPlusEpoch dom L β f m v y0 (t + 1) ω = e := by
    rw [tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ ht1_Ico, ht1_ep.1.2.2]
  have hne : t + 1 ≠ phaseStart k := by have := ht_ep.1.1; omega
  have hsucc := tpvrPlusPhaseState_succ_of_mem dom L β f m v y0 ht_Ico ω
  dsimp only at hsucc ⊢
  rw [hep_t] at hsucc
  change (let k' := phaseOfRound (t + 1)
    let e' := tpvrPlusEpoch dom L β f m v y0 (t + 1) ω
    let δ' := adaptiveDelta dom β (phaseLen k') (phaseBudget (adaptiveSmin L) e')
    let raw := if t + 1 = phaseStart k' then tpvrPlusPhaseInit dom L β f m v y0 k' ω
      else phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k')
        (adaptiveSmin L) d (phaseStart k') 0 (t + 1) ω
    dom.projShrunk (δ' / dom.r) raw) = _
  rw [hk_t1, hep_t1]
  dsimp only
  simp only [hne, ↓reduceIte]
  rw [hsucc]
  exact Optimization.metricProj_idem _ _

/-! ### Feasibility and Filtration Adaptedness of `TP-VR-Opt+` -/

lemma tpvrPlusAux_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    let k := phaseOfRound t
    let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
    tpvrPlusAux dom L β f m v y0 t ω ∈
      dom.shrunkSet (adaptiveDelta dom β (phaseLen k) S_e / dom.r) :=
  dom.projShrunk_mem _ _

lemma tpvrPlusCenter_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L β : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    let k := phaseOfRound t
    let S_e := phaseBudget (adaptiveSmin L) (tpvrPlusEpoch dom L β f m v y0 t ω)
    tpvrPlusCenter dom L β f m v y0 t ω ∈
      dom.shrunkSet (adaptiveDelta dom β (phaseLen k) S_e / dom.r) :=
  dom.projShrunk_mem _ _

/-- Every played action `tpvrPlusPlay` of `TP-VR-Opt+` belongs to the feasible domain `dom.X`. -/
lemma tpvrPlusPlay_mem_X {Ω : Type*} {d : ℕ} (dom : BcoDomain d) (L : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    tpvrPlusPlay dom L β f m v y0 t ω ∈ dom.X :=
  dom.add_perturbation_mem_X (adaptiveDelta_nonneg dom hβ) (adaptiveDelta_le_r dom β _ _)
    (tpvrPlusCenter_mem_shrunkSet dom L β f m v y0 t ω) (by simp)

private lemma measurable_select_epoch {Ω α : Type*} [MeasurableSpace α] {m : MeasurableSpace Ω}
    (N : ℕ) {ep : Ω → ℕ} (hep : Measurable[m] ep) (hbdd : ∀ ω, ep ω ≤ N)
    {g : ℕ → Ω → α} (hg : ∀ e ≤ N, Measurable[m] (g e)) :
    Measurable[m] (fun ω ↦ g (ep ω) ω) := by
  induction N generalizing ep with
  | zero =>
      have heq : (fun ω ↦ g (ep ω) ω) = g 0 := by ext1 ω; rw [Nat.le_zero.1 (hbdd ω)]
      rw [heq]; exact hg 0 le_rfl
  | succ N ih =>
      let ep' : Ω → ℕ := fun ω ↦ min (ep ω) N
      have hep' : Measurable[m] ep' := (measurable_of_countable (fun n : ℕ ↦ min n N)).comp hep
      have himp : Measurable[m] (fun ω ↦ g (ep' ω) ω) :=
        ih hep' (fun _ ↦ min_le_right _ _) (fun e he ↦ hg e (Nat.le_succ_of_le he))
      have hset : MeasurableSet[m] {ω | ep ω = N + 1} := hep (MeasurableSet.singleton (N + 1))
      have hpw : (fun ω ↦ g (ep ω) ω) =
          Set.piecewise {ω | ep ω = N + 1} (g (N + 1)) (fun ω ↦ g (ep' ω) ω) := by
        ext1 ω
        by_cases h : ep ω = N + 1
        · simp [Set.piecewise, h]
        · have hle : ep ω ≤ N := by have := hbdd ω; omega
          simp [Set.piecewise, h, ep', Nat.min_eq_left hle]
      rw [hpw]
      let _ : MeasurableSpace Ω := m
      exact Measurable.piecewise hset (hg (N + 1) le_rfl) himp

/-- Causal `F (t + 1)`-adaptedness of the state and residual outputs of `tpvrPlusStep`. -/
lemma tpvrPlusStep_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (k : ℕ) {init : Ω → EuclideanSpace ℝ (Fin d)} (hinit : Measurable[F (phaseStart k)] init) :
    (∀ t ≥ phaseStart k, ∀ e ≤ t - phaseStart k, ∀ st : Ω → EuclideanSpace ℝ (Fin d),
      Measurable[F t] st →
        Measurable[F (t + 1)] (fun ω ↦ (tpvrPlusStep dom L β f m v k init t e (st ω) ω).1)) ∧
    (∀ t ≥ phaseStart k, ∀ e ≤ t - phaseStart k, ∀ st : Ω → EuclideanSpace ℝ (Fin d),
      Measurable[F t] st →
        Measurable[F (t + 1)] (fun ω ↦ (tpvrPlusStep dom L β f m v k init t e (st ω) ω).2)) := by
  have hcommon : ∀ t ≥ phaseStart k, ∀ e, ∀ st : Ω → EuclideanSpace ℝ (Fin d),
      Measurable[F t] st →
      let S_e := phaseBudget (adaptiveSmin L) e
      let η_e := adaptiveEta dom.D d S_e
      let δ_e := adaptiveDelta dom β (phaseLen k) S_e
      let raw : Ω → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ if t = phaseStart k then init ω else st ω
      let y'_in : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ dom.projShrunk (δ_e / dom.r) (raw ω)
      let y_t : Ω → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ dom.projShrunk (δ_e / dom.r) (y'_in ω - η_e • m t ω)
      let gHat_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
        tpvrGradEst d (f t) (y_t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ_e
      Measurable[F (t + 1)] y'_in ∧ Measurable[F (t + 1)] gHat_t := by
    intro t ht e st hst S_e η_e δ_e raw y'_in y_t gHat_t
    have hraw_t : Measurable[F t] raw := by
      by_cases heq : t = phaseStart k
      · have hfn : raw = init := by ext1 ω; simp only [raw, heq, ↓reduceIte]
        rw [hfn]; exact hinit.mono (F.mono ht) le_rfl
      · have hfn : raw = st := by ext1 ω; simp only [raw, heq, ↓reduceIte]
        rw [hfn]; exact hst
    have hy'in_t : Measurable[F t] y'_in := (dom.measurable_projShrunk _).comp hraw_t
    have hy_t : Measurable[F t] y_t :=
      (dom.measurable_projShrunk _).comp (hy'in_t.sub ((hm_adapt t).const_smul η_e))
    have hy'in_t1 : Measurable[F (t + 1)] y'_in := hy'in_t.mono (F.mono (Nat.le_succ t)) le_rfl
    have hy_t1 : Measurable[F (t + 1)] y_t := hy_t.mono (F.mono (Nat.le_succ t)) le_rfl
    have hm_t1 : Measurable[F (t + 1)] (m t) := (hm_adapt t).mono (F.mono (Nat.le_succ t)) le_rfl
    have hgHat_t1 : Measurable[F (t + 1)] gHat_t :=
      measurable_tpvrGradEst_of (f t) (hf_meas t) hy_t1 hm_t1 (hv_adapt t) δ_e
    exact ⟨hy'in_t1, hgHat_t1⟩
  refine ⟨fun t ht e _ st hst ↦ ?_, fun t ht e _ st hst ↦ ?_⟩
  · obtain ⟨hy'in_t1, hgHat_t1⟩ := hcommon t ht e st hst
    let _ : MeasurableSpace Ω := F (t + 1)
    let η_e := adaptiveEta dom.D d (phaseBudget (adaptiveSmin L) e)
    exact (dom.measurable_projShrunk _).comp (hy'in_t1.sub (hgHat_t1.const_smul η_e))
  · obtain ⟨_, hgHat_t1⟩ := hcommon t ht e st hst
    have hm_t1 : Measurable[F (t + 1)] (m t) := (hm_adapt t).mono (F.mono (Nat.le_succ t)) le_rfl
    let _ : MeasurableSpace Ω := F (t + 1)
    exact ((hgHat_t1.sub hm_t1).norm).pow_const 2

/-- `F (phaseStart k)`-measurability of the phase-entry iterate `tpvrPlusPhaseInit`. -/
lemma measurable_tpvrPlusPhaseInit {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, Measurable[F (phaseStart k)] (tpvrPlusPhaseInit dom L β f m v y0 k)
  | 0 => measurable_const
  | k + 1 => by
      have ih := measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k
      obtain ⟨h1, h2⟩ := tpvrPlusStep_adapted F dom L β hf_meas hm_adapt hv_adapt k ih
      exact measurable_phaseRunState F (tpvrPlusPhaseStep dom L β f m v y0 k)
        (adaptiveSmin L) d (phaseStart k) 0 h1 h2 (phaseStart (k + 1))

lemma measurable_tpvrPlusPhaseEpoch {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (k s : ℕ) :
    Measurable[F s] (phaseRunEpoch (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 s) :=
  let ⟨h1, h2⟩ := tpvrPlusStep_adapted F dom L β hf_meas hm_adapt hv_adapt k
    (measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k)
  measurable_phaseRunEpoch F _ (adaptiveSmin L) d (phaseStart k) 0 h1 h2 s

lemma measurable_tpvrPlusPhaseState {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (k s : ℕ) :
    Measurable[F s] (phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 s) :=
  let ⟨h1, h2⟩ := tpvrPlusStep_adapted F dom L β hf_meas hm_adapt hv_adapt k
    (measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k)
  measurable_phaseRunState F _ (adaptiveSmin L) d (phaseStart k) 0 h1 h2 s

/-- Pre-decision `F t`-measurability of `tpvrPlusEpoch` at round `t`. -/
lemma measurable_tpvrPlusEpoch {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F t] (tpvrPlusEpoch dom L β f m v y0 t) :=
  measurable_tpvrPlusPhaseEpoch F dom L β hf_meas hm_adapt hv_adapt y0 (phaseOfRound t) t

/-- Pre-decision `F t`-measurability of `tpvrPlusAux` at round `t`. -/
lemma measurable_tpvrPlusAux {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F t] (tpvrPlusAux dom L β f m v y0 t) := by
  let k := phaseOfRound t
  have ha : phaseStart k ≤ t := phaseStart_phaseOfRound_le t
  let raw : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    if t = phaseStart k then tpvrPlusPhaseInit dom L β f m v y0 k ω
    else phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 t ω
  have hraw : Measurable[F t] raw := by
    by_cases heq : t = phaseStart k
    · have hfn : raw = tpvrPlusPhaseInit dom L β f m v y0 k := by
        ext1 ω; simp only [raw, heq, ↓reduceIte]
      rw [hfn]
      exact (measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k).mono
        (F.mono ha) le_rfl
    · have hfn : raw = phaseRunState (tpvrPlusPhaseStep dom L β f m v y0 k)
          (adaptiveSmin L) d (phaseStart k) 0 t := by
        ext1 ω; simp only [raw, heq, ↓reduceIte]
      rw [hfn]
      exact measurable_tpvrPlusPhaseState F dom L β hf_meas hm_adapt hv_adapt y0 k t
  exact measurable_select_epoch (t - phaseStart k)
    (measurable_tpvrPlusEpoch F dom L β hf_meas hm_adapt hv_adapt y0 t)
    (phaseRunEpoch_le_sub _ _ _ _ _ t)
    (g := fun e ω ↦ dom.projShrunk
      (adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L) e) / dom.r) (raw ω))
    (fun e _ ↦ (dom.measurable_projShrunk _).comp hraw)

/-- Pre-decision `F t`-measurability of `tpvrPlusCenter` at round `t`. -/
lemma measurable_tpvrPlusCenter {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F t] (tpvrPlusCenter dom L β f m v y0 t) := by
  let k := phaseOfRound t
  have haux := measurable_tpvrPlusAux F dom L β hf_meas hm_adapt hv_adapt y0 t
  let _ : MeasurableSpace Ω := F t
  exact measurable_select_epoch (t - phaseStart k)
    (measurable_tpvrPlusEpoch F dom L β hf_meas hm_adapt hv_adapt y0 t)
    (phaseRunEpoch_le_sub _ _ _ _ _ t)
    (g := fun e ω ↦
      let S_e := phaseBudget (adaptiveSmin L) e
      dom.projShrunk (adaptiveDelta dom β (phaseLen k) S_e / dom.r)
        (tpvrPlusAux dom L β f m v y0 t ω - adaptiveEta dom.D d S_e • m t ω))
    (fun e _ ↦ (dom.measurable_projShrunk _).comp
      (haux.sub ((hm_adapt t).const_smul (adaptiveEta dom.D d (phaseBudget (adaptiveSmin L) e)))))

/-- Post-query `F (t + 1)`-measurability of `tpvrPlusPlay` at round `t`. -/
lemma measurable_tpvrPlusPlay {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F (t + 1)] (tpvrPlusPlay dom L β f m v y0 t) := by
  let k := phaseOfRound t
  have hc := (measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  have hep := (measurable_tpvrPlusEpoch F dom L β hf_meas hm_adapt hv_adapt y0 t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  let _ : MeasurableSpace Ω := F (t + 1)
  have hv0 : Measurable (fun ω ↦ (v t ω : EuclideanSpace ℝ (Fin d))) :=
    continuous_subtype_val.measurable.comp (hv_adapt t)
  exact measurable_select_epoch (t - phaseStart k) hep
    (phaseRunEpoch_le_sub _ _ _ _ _ t)
    (g := fun e ω ↦ tpvrPlusCenter dom L β f m v y0 t ω +
      adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L) e) •
        (v t ω : EuclideanSpace ℝ (Fin d)))
    (fun e _ ↦ hc.add
      (hv0.const_smul (adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L) e))))

/-- Post-query `F (t + 1)`-measurability of `tpvrPlusGrad` at round `t`. -/
lemma measurable_tpvrPlusGrad {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) (L β : ℝ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Measurable[F (t + 1)] (tpvrPlusGrad dom L β f m v y0 t) := by
  let k := phaseOfRound t
  have hc := (measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  have hm1 := (hm_adapt t).mono (F.mono (Nat.le_succ t)) le_rfl
  have hep := (measurable_tpvrPlusEpoch F dom L β hf_meas hm_adapt hv_adapt y0 t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  exact measurable_select_epoch (t - phaseStart k) hep
    (phaseRunEpoch_le_sub _ _ _ _ _ t)
    (g := fun e ω ↦ tpvrGradEst d (f t) (tpvrPlusCenter dom L β f m v y0 t ω) (m t ω)
      (v t ω : EuclideanSpace ℝ (Fin d))
      (adaptiveDelta dom β (phaseLen k) (phaseBudget (adaptiveSmin L) e)))
    (fun e _ ↦ measurable_tpvrGradEst_of (f t) (hf_meas t) hc hm1 (hv_adapt t) _)

end AdaptiveRollout

/-! ### Lemma `lem:epoch-regret-anytime` (`app_two_point.tex:683–724`) -/

section EpochRegret

private lemma meas_mono_adapt {Ω α : Type*} [MeasurableSpace α] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → α} (hf : Measurable[m] f) : Measurable[mΩ] f :=
  hf.mono hm le_rfl

/-- Optimistic projected-gradient bound over the good prefix `J_{k,e}^\circ` in phase `k`. -/
private lemma goodRounds_ogd_sum_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    (L : ℝ) {β : ℝ} (hβ : 0 < β) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k b e : ℕ} (hb : b ≤ phaseStart (k + 1))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ dom.X) (ω : Ω) :
    let S_e := phaseBudget (adaptiveSmin L) e
    let η_e := adaptiveEta dom.D d S_e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    let yStar_e : EuclideanSpace ℝ (Fin d) := (1 - δ_e / dom.r) • xStar
    let J_good := phaseEpochGoodRounds (tpvrPlusPhaseStep dom L β f m v y0 k)
      (adaptiveSmin L) d (phaseStart k) 0 b e ω
    ∑ t ∈ J_good, ⟪tpvrPlusGrad dom L β f m v y0 t ω,
        tpvrPlusCenter dom L β f m v y0 t ω - yStar_e⟫_ℝ ≤
      dom.D ^ 2 / (2 * η_e) +
        η_e * ∑ t ∈ J_good, ‖tpvrPlusGrad dom L β f m v y0 t ω - m t ω‖ ^ 2 := by
  intro S_e η_e δ_e yStar_e J_good
  have hS_pos : 0 < S_e := phaseBudget_pos (adaptiveSmin_pos L) e
  have hη_pos : 0 < η_e := adaptiveEta_pos dom.D_pos hS_pos
  have hδ0 : 0 ≤ δ_e := adaptiveDelta_nonneg dom hβ.le
  have hδr : δ_e ≤ dom.r := adaptiveDelta_le_r dom β (phaseLen k) S_e
  have hα0 : 0 ≤ δ_e / dom.r := div_nonneg hδ0 dom.r_pos.le
  have hα1 : δ_e / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  rcases lt_or_ge b (phaseStart k) with hlt | hab
  · have hemp : J_good = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun t ht ↦ ?_
      have ht' := Finset.mem_Ico.1
        ((phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)
          ((phaseEpochGoodRounds_subset _ _ _ _ _ b e ω) ht))
      omega
    rw [hemp, Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero]
    positivity [dom.D_nonneg]
  · obtain ⟨lo, hi, _, hlohi, hhib, hIco⟩ :=
      exists_Ico_eq_phaseEpochGoodRounds (tpvrPlusPhaseStep dom L β f m v y0 k)
        (adaptiveSmin L) d (phaseStart k) 0 hab e ω
    dsimp only [J_good]
    rw [hIco]
    rcases hlohi.eq_or_lt with rfl | hlt_lh
    · simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
      positivity [dom.D_nonneg]
    · let C := dom.shrunkSet (δ_e / dom.r)
      let y's : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦
        Nat.rec (tpvrPlusAux dom L β f m v y0 lo ω)
          (fun r acc ↦ dom.projShrunk (δ_e / dom.r)
            (acc - η_e • tpvrPlusGrad dom L β f m v y0 (lo + r) ω)) s
      let ys : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦
        dom.projShrunk (δ_e / dom.r) (y's s - η_e • m (lo + s) ω)
      have hy's_eq : ∀ s < hi - lo, y's s = tpvrPlusAux dom L β f m v y0 (lo + s) ω := by
        intro s hs
        induction s with
        | zero => simp [y's]
        | succ s ih =>
            have hs_lt : s < hi - lo := Nat.lt_of_succ_lt hs
            have hmem0 : lo + s ∈ J_good := by dsimp only [J_good]; rw [hIco, Finset.mem_Ico]; omega
            have hmem1 : lo + s + 1 ∈ J_good := by
              dsimp only [J_good]; rw [hIco, Finset.mem_Ico]; omega
            have hstep := tpvrPlusAux_succ_of_mem_goodRounds dom L β f m v y0 hb hmem0 hmem1
            dsimp only at hstep
            change dom.projShrunk (δ_e / dom.r)
              (y's s - η_e • tpvrPlusGrad dom L β f m v y0 (lo + s) ω) =
              tpvrPlusAux dom L β f m v y0 (lo + (s + 1)) ω
            rw [ih hs_lt, show lo + (s + 1) = lo + s + 1 by omega, hstep]
      have hys_eq : ∀ s < hi - lo, ys s = tpvrPlusCenter dom L β f m v y0 (lo + s) ω := by
        intro s hs
        have hmem : lo + s ∈ J_good := by dsimp only [J_good]; rw [hIco, Finset.mem_Ico]; omega
        have hep_m := (mem_phaseEpochGoodRounds _ _ _ _ _ _ _ _ _).1 hmem
        rw [mem_phaseEpochRounds] at hep_m
        have hIco_k : lo + s ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
          Finset.mem_Ico.2 ⟨hep_m.1.1, hep_m.1.2.1.trans_le hb⟩
        have hk_eq := phaseOfRound_eq_of_mem_Ico hIco_k
        have hep_eq : tpvrPlusEpoch dom L β f m v y0 (lo + s) ω = e := by
          rw [tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco_k, hep_m.1.2.2]
        dsimp only [ys, tpvrPlusCenter]
        rw [hy's_eq s hs, hk_eq, hep_eq]
      have hyStar_C : yStar_e ∈ C := dom.smul_mem_shrunkSet hxStar
      have hyStar_X : yStar_e ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 hyStar_C
      have hlo_mem : lo ∈ J_good := by
        dsimp only [J_good]; rw [hIco, Finset.mem_Ico]; exact ⟨le_rfl, hlt_lh⟩
      have hlo_ep := (mem_phaseEpochGoodRounds _ _ _ _ _ _ _ _ _).1 hlo_mem
      rw [mem_phaseEpochRounds] at hlo_ep
      have hlo_Ico : lo ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
        Finset.mem_Ico.2 ⟨hlo_ep.1.1, hlo_ep.1.2.1.trans_le hb⟩
      have hy'0_C : y's 0 ∈ C := by
        have hmem := tpvrPlusAux_mem_shrunkSet dom L β f m v y0 lo ω
        dsimp only at hmem
        rwa [phaseOfRound_eq_of_mem_Ico hlo_Ico,
          tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hlo_Ico, hlo_ep.1.2.2] at hmem
      have hy'0_X : y's 0 ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 hy'0_C
      have hogd := optimistic_ogd_sum (dom.shrunkSet_nonempty (δ_e / dom.r))
        (dom.shrunkSet_isClosed (δ_e / dom.r)) (dom.shrunkSet_convex (δ_e / dom.r))
        y's ys (fun s ↦ m (lo + s) ω) (fun s ↦ tpvrPlusGrad dom L β f m v y0 (lo + s) ω)
        hη_pos hyStar_C (fun _ ↦ rfl) (fun _ ↦ rfl) (hi - lo)
      have hsum_L : ∑ t ∈ Finset.Ico lo hi,
          ⟪tpvrPlusGrad dom L β f m v y0 t ω,
            tpvrPlusCenter dom L β f m v y0 t ω - yStar_e⟫_ℝ =
          ∑ s ∈ Finset.range (hi - lo),
            ⟪tpvrPlusGrad dom L β f m v y0 (lo + s) ω, ys s - yStar_e⟫_ℝ := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [hys_eq s (Finset.mem_range.1 hs)]
      have hsum_R : ∑ t ∈ Finset.Ico lo hi,
          ‖tpvrPlusGrad dom L β f m v y0 t ω - m t ω‖ ^ 2 =
          ∑ s ∈ Finset.range (hi - lo),
            ‖tpvrPlusGrad dom L β f m v y0 (lo + s) ω - m (lo + s) ω‖ ^ 2 :=
        Finset.sum_Ico_eq_sum_range _ lo hi
      have hdiam : ‖yStar_e - y's 0‖ ^ 2 / (2 * η_e) ≤ dom.D ^ 2 / (2 * η_e) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (dom.norm_sub_le_D hyStar_X hy'0_X) 2)
          (by positivity)
      rw [hsum_L, hsum_R]
      linarith

/-- Pathwise decomposition of epoch static regret over `J_{k,e}` into deterministic `√S_e` terms
(guarded by `J_{k,e}.Nonempty`), the full-epoch martingale bias sum over `J_{k,e}`, and the
stopping-round trigger remainder on `O_{k,e}`. -/
lemma pathwise_epoch_regret_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) {k b e : ℕ} (hb : b ≤ phaseStart (k + 1))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ dom.X) (ω : Ω) :
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrPlusPhaseStep dom L β fFn m v y0 k
    let S_e := phaseBudget (adaptiveSmin L) e
    let δ_e := adaptiveDelta dom β (phaseLen k) S_e
    let yStar_e : EuclideanSpace ℝ (Fin d) := (1 - δ_e / dom.r) • xStar
    let x := tpvrPlusPlay dom L β fFn m v y0
    let y := tpvrPlusCenter dom L β fFn m v y0
    let gHat := tpvrPlusGrad dom L β fFn m v y0
    let J := phaseEpochRounds step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
    let O_trig := phaseEpochTrigger step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
    finsetStaticRegret fFn (fun t ↦ x t ω) xStar J ≤
      (if J.Nonempty then
        3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e) +
          (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β)
      else 0) +
      ∑ t ∈ J, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ +
      dom.D * (∑ t ∈ O_trig, ‖gHat t ω - m t ω‖) +
      3 * L * dom.D * (O_trig.card : ℝ) := by
  intro fFn step_k S_e δ_e yStar_e x y gHat J O_trig
  by_cases hJne : J.Nonempty
  · simp only [hJne, ↓reduceIte]
    have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
    have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have hSmin : 0 < adaptiveSmin L := adaptiveSmin_pos L
    have hS_pos : 0 < S_e := phaseBudget_pos hSmin e
    have hδ0 : 0 ≤ δ_e := adaptiveDelta_nonneg dom hβ.le
    have hδr : δ_e ≤ dom.r := adaptiveDelta_le_r dom β (phaseLen k) S_e
    have hα0 : 0 ≤ δ_e / dom.r := div_nonneg hδ0 dom.r_pos.le
    have hα1 : δ_e / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
    have hyStar_X : yStar_e ∈ dom.X :=
      dom.shrunkSet_subset_X hα0 hα1 (dom.smul_mem_shrunkSet hxStar)
    let J_good := phaseEpochGoodRounds step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
    have hJ_mem_Ico : ∀ t ∈ J, t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) ∧
        tpvrPlusEpoch dom L β fFn m v y0 t ω = e := by
      intro t ht
      have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
      have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
        Finset.mem_Ico.2 ⟨h1.1, h1.2.1.trans_le hb⟩
      exact ⟨hIco, (tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω).trans h1.2.2⟩
    have hy_mem_J : ∀ t ∈ J, y t ω ∈ dom.shrunkSet (δ_e / dom.r) := by
      intro t ht
      obtain ⟨hIco, hep⟩ := hJ_mem_Ico t ht
      have hm_sh := tpvrPlusCenter_mem_shrunkSet dom L β fFn m v y0 t ω
      dsimp only at hm_sh
      rwa [phaseOfRound_eq_of_mem_Ico hIco, hep] at hm_sh
    have hy_X_J : ∀ t ∈ J, y t ω ∈ dom.X :=
      fun t ht ↦ dom.shrunkSet_subset_X hα0 hα1 (hy_mem_J t ht)
    have hx_X : ∀ t, x t ω ∈ dom.X :=
      fun t ↦ tpvrPlusPlay_mem_X dom L hβ.le fFn m v y0 t ω
    have hxy_J : ∀ t ∈ J, ‖x t ω - y t ω‖ ≤ δ_e := by
      intro t ht
      obtain ⟨hIco, hep⟩ := hJ_mem_Ico t ht
      have hx_eq : x t ω = y t ω + δ_e • (v t ω : EuclideanSpace ℝ (Fin d)) := by
        dsimp only [x, y, tpvrPlusPlay]
        rw [phaseOfRound_eq_of_mem_Ico hIco, hep]
      rw [hx_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0,
        norm_eq_of_mem_sphere, mul_one]
    have hreg_split : finsetStaticRegret fFn (fun t ↦ x t ω) xStar J =
        finsetStaticRegret fFn (fun t ↦ x t ω) xStar J_good +
          ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn xStar) := by
      change ∑ t ∈ J, (fFn t (x t ω) - fFn t xStar) =
        (∑ t ∈ J_good, (fFn t (x t ω) - fFn t xStar)) +
          ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn xStar)
      dsimp only [J, J_good, O_trig, fFn]
      rw [← phaseEpochGoodRounds_union_trigger step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω,
        Finset.sum_union
          (disjoint_phaseEpochGoodRounds_trigger step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω)]
    have htrig_loss : ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn xStar) ≤
        L * dom.D * (O_trig.card : ℝ) := by
      calc ∑ t ∈ O_trig, ((f t).fn (x t ω) - (f t).fn xStar)
          ≤ ∑ _ ∈ O_trig, (L * dom.D) := Finset.sum_le_sum fun t _ ↦
              ((f t).sub_le_of_mem hL (hx_X t) hxStar).trans
                (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_X t) hxStar) hL)
        _ = L * dom.D * (O_trig.card : ℝ) := by simp [mul_comm]
    have hshrunk := finsetStaticRegret_le_shrunk dom f (x := fun t ↦ x t ω) (y := fun t ↦ y t ω)
      (xStar := xStar) (J := J_good) (α := δ_e / dom.r) (δ := δ_e) hL hxStar hα0 hα1
      (fun t _ ↦ hx_X t)
      (fun t ht ↦ hy_X_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))
      (fun t ht ↦ hxy_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht))
    have hH_pos : (0 : ℝ) < phaseLen k := by exact_mod_cast phaseLen_pos k
    have hcard_good : (J_good.card : ℝ) ≤ (phaseLen k : ℝ) := by
      have hsub : J_good ⊆ Finset.Ico (phaseStart k) b :=
        (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _).trans
          (phaseEpochRounds_subset_Ico _ _ _ _ _ _ _ _)
      have hc1 : J_good.card ≤ b - phaseStart k :=
        (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
      have hc2 : b - phaseStart k ≤ phaseLen k := by
        have hs := phaseStart_succ k; omega
      exact_mod_cast hc1.trans hc2
    have hδ_term : (L * δ_e + L * (δ_e / dom.r) * dom.D) * (J_good.card : ℝ) ≤
        (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) := by
      have hδH : δ_e * (J_good.card : ℝ) ≤ Real.sqrt S_e / ((d : ℝ) * β) := by
        calc δ_e * (J_good.card : ℝ)
            ≤ δ_e * (phaseLen k : ℝ) := mul_le_mul_of_nonneg_left hcard_good hδ0
          _ ≤ (Real.sqrt S_e / ((d : ℝ) * β * (phaseLen k : ℝ))) * (phaseLen k : ℝ) :=
              mul_le_mul_of_nonneg_right (adaptiveDelta_le_sqrt_div dom β (phaseLen k) S_e)
                hH_pos.le
          _ = Real.sqrt S_e / ((d : ℝ) * β) := by field_simp [hd.ne', hβ.ne', hH_pos.ne']
      calc (L * δ_e + L * (δ_e / dom.r) * dom.D) * (J_good.card : ℝ)
          = (L + L * dom.D / dom.r) * (δ_e * (J_good.card : ℝ)) := by ring
        _ ≤ (L + L * dom.D / dom.r) * (Real.sqrt S_e / ((d : ℝ) * β)) :=
            mul_le_mul_of_nonneg_left hδH (by positivity [dom.D_nonneg, dom.r_pos])
        _ = (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) := by ring
    have hconv : ∑ t ∈ J_good, ((f t).fn (y t ω) - (f t).fn yStar_e) ≤
        ∑ t ∈ J_good, ⟪gHat t ω, y t ω - yStar_e⟫_ℝ +
          ∑ t ∈ J_good, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hc := (f t).sub_le_inner_grad
        (hy_X_J t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht)) hyStar_X
      rw [show (f t).grad (y t ω) = gHat t ω + ((f t).grad (y t ω) - gHat t ω) by abel,
        inner_add_left] at hc
      linarith
    have hogd := goodRounds_ogd_sum_le dom L hβ fFn m v y0 hb hxStar ω (e := e)
    have hres_good : ∑ t ∈ J_good, ‖gHat t ω - m t ω‖ ^ 2 ≤ 8 * (d : ℝ) * S_e := by
      have heq : ∑ t ∈ J_good, ‖gHat t ω - m t ω‖ ^ 2 =
          ∑ t ∈ J_good, phaseStepRes step_k (adaptiveSmin L) d (phaseStart k) 0 t ω := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hIco := (hJ_mem_Ico t (phaseEpochGoodRounds_subset _ _ _ _ _ _ _ _ ht)).1
        exact (tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω).symm
      rw [heq]
      exact phaseEpochGoodRounds_sum_le step_k hSmin.le d (phaseStart k) 0 b e fun t ht ↦ by
        have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
          Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, (Finset.mem_Ico.1 ht).2.trans_le hb⟩
        rw [tpvrPlusStepRes_eq_of_mem dom L β fFn m v y0 hIco ω]
        positivity
    have htermA : ∑ t ∈ J_good, ⟪gHat t ω, y t ω - yStar_e⟫_ℝ ≤
        3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e) :=
      hogd.trans (adaptiveEta_regret_bound dom.D_pos hS_pos hres_good)
    have hbias_split : ∑ t ∈ J_good, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ =
        ∑ t ∈ J, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ +
          ∑ t ∈ O_trig, ⟪gHat t ω - (f t).grad (y t ω), y t ω - yStar_e⟫_ℝ := by
      rw [sum_goodRounds_eq_sum_rounds_sub_trigger step_k (adaptiveSmin L) d (phaseStart k)
        0 b e ω, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← inner_neg_left, neg_sub]
    have htrig_inner := sum_trigger_inner_le dom f step_k (adaptiveSmin L) (phaseStart k) 0 b e ω
      y m gHat (fun _ ↦ yStar_e)
      (fun t ht ↦ hy_X_J t (phaseEpochTrigger_subset _ _ _ _ _ _ _ _ ht))
      (fun t _ ↦ hm_bdd t ω) (fun _ _ ↦ hyStar_X)
    linarith
  · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.1 hJne
    have hO0 : O_trig = ∅ :=
      Finset.subset_empty.1 (hJ0 ▸ phaseEpochTrigger_subset _ _ _ _ _ _ _ _)
    have hreg0 : finsetStaticRegret fFn (fun t ↦ x t ω) xStar ∅ = 0 := Finset.sum_empty
    simp [hJ0, hO0, hreg0]

/-! #### Pointwise Residual Bound and Epoch-Indicator Integrability -/

/-- Worst-case per-round residual norm bound `‖gHat_t - m_t‖ ≤ 2 d L` for `TP-VR-Opt+`. -/
lemma norm_tpvrPlusGrad_sub_le {Ω : Type*} {d : ℕ} [NeZero d] (dom : BcoDomain d)
    {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L)
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖tpvrPlusGrad dom L β (fun s ↦ (f s).fn) m v y0 t ω - m t ω‖ ≤ 2 * (d : ℝ) * L := by
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  let k := phaseOfRound t
  let S_e := phaseBudget (adaptiveSmin L)
    (tpvrPlusEpoch dom L β (fun s ↦ (f s).fn) m v y0 t ω)
  let δ_e := adaptiveDelta dom β (phaseLen k) S_e
  have hδ0 : 0 < δ_e :=
    adaptiveDelta_pos dom hβ (phaseLen_pos k) (phaseBudget_pos (adaptiveSmin_pos L) _)
  have hδr : δ_e ≤ dom.r := adaptiveDelta_le_r dom β (phaseLen k) S_e
  exact norm_tpvrGradEst_sub_pred_le_two_mul dom (f t) hL hδ0 hδr
    (tpvrPlusCenter_mem_shrunkSet dom L β (fun s ↦ (f s).fn) m v y0 t ω)
    (hm_bdd t ω) (by simp)

private lemma integrable_sum_epoch_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (a b : ℕ) {S : Ω → Finset ℕ}
    (hsub : ∀ ω, S ω ⊆ Finset.Ico a b)
    (hmeas_set : ∀ t ∈ Finset.Ico a b, MeasurableSet[mΩ] {ω | t ∈ S ω})
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ t ∈ Finset.Ico a b, Measurable[mΩ] (g t))
    {B : ℝ} (hg_bdd : ∀ t ∈ Finset.Ico a b, ∀ ω, |g t ω| ≤ B) :
    Integrable (fun ω ↦ ∑ t ∈ S ω, g t ω) P := by
  have hrew : (fun ω ↦ ∑ t ∈ S ω, g t ω) =
      fun ω ↦ ∑ t ∈ Finset.Ico a b, {ω' | t ∈ S ω'}.indicator (g t) ω := by
    ext1 ω
    have hfilt : S ω = (Finset.Ico a b).filter (fun t ↦ t ∈ S ω) := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hsub ω h, h⟩, fun h ↦ h.2⟩
    conv_lhs => rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : t ∈ S ω <;> simp [h]
  rw [hrew]
  refine integrable_finsetSum _ fun t ht ↦ ?_
  refine (Integrable.of_bound (hg_meas t ht).aestronglyMeasurable B
    (Eventually.of_forall fun ω ↦ ?_)).indicator (hmeas_set t ht)
  rw [Real.norm_eq_abs]; exact hg_bdd t ht ω

/-- **Lemma `lem:epoch-regret-anytime` (sharp trigger-aware form)**: expected static regret of
`TP-VR-Opt+` on epoch `e` of phase `k` (up to cutoff `b ≤ phaseStart (k + 1)`), retaining the
exact stopping-round trigger expectation on `O_{k,e}` for telescopic phase summation. -/
theorem epoch_regret_anytime_trigger {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d))
    {k b : ℕ} (hb : b ≤ phaseStart (k + 1)) (e : ℕ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrPlusPhaseStep dom L β fFn m v y0 k
    let S_e := phaseBudget (adaptiveSmin L) e
    let x := tpvrPlusPlay dom L β fFn m v y0
    let gHat := tpvrPlusGrad dom L β fFn m v y0
    let J := fun ω ↦ phaseEpochRounds step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
    let O_trig := fun ω ↦ phaseEpochTrigger step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
    ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J ω) ∂P ≤
      3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e) +
        (dom.D / 2) * Real.sqrt S_e +
        (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) +
        dom.D * ∫ ω, (∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) ∂P +
        3 * L * dom.D * ∫ ω, ((O_trig ω).card : ℝ) ∂P := by
  intro fFn step_k S_e x gHat J O_trig
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hv_meas : ∀ t, Measurable[mΩ] (v t) := fun t ↦ meas_mono_adapt (F.le (t + 1)) (hv_adapt t)
  let δ_e := adaptiveDelta dom β (phaseLen k) S_e
  let yStar_e : EuclideanSpace ℝ (Fin d) := (1 - δ_e / dom.r) • xStar
  let y := tpvrPlusCenter dom L β fFn m v y0
  have hδ0 : 0 < δ_e :=
    adaptiveDelta_pos dom hβ (phaseLen_pos k) (phaseBudget_pos (adaptiveSmin_pos L) e)
  have hδr : δ_e ≤ dom.r := adaptiveDelta_le_r dom β (phaseLen k) S_e
  have hyStar_X : yStar_e ∈ dom.X :=
    dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le) ((div_le_one dom.r_pos).2 hδr)
      (dom.smul_mem_shrunkSet hxStar)
  obtain ⟨hstep1, hstep2⟩ := tpvrPlusStep_adapted F dom L β hf_meas hm_adapt hv_adapt k
    (measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k)
  have hJ_meas : ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ J ω} :=
    fun t _ ↦ F.le t _ (measurableSet_mem_phaseEpochRounds F step_k (adaptiveSmin L)
      d (phaseStart k) 0 hstep1 hstep2 b e t)
  have hO_meas : ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ O_trig ω} :=
    fun t _ ↦ F.le (t + 1) _ (measurableSet_mem_phaseEpochTrigger F step_k (adaptiveSmin L)
      d (phaseStart k) 0 hstep1 hstep2 b e t)
  have hx_X : ∀ t ω, x t ω ∈ dom.X := fun t ω ↦ tpvrPlusPlay_mem_X dom L hβ.le fFn m v y0 t ω
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦ by
    have hm_sh := tpvrPlusCenter_mem_shrunkSet dom L β fFn m v y0 t ω
    exact dom.shrunkSet_subset_X
      (div_nonneg (adaptiveDelta_nonneg dom hβ.le) dom.r_pos.le)
      ((div_le_one dom.r_pos).2 (adaptiveDelta_le_r dom β _ _)) hm_sh
  have hreg_int : Integrable (fun ω ↦ finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J ω)) P :=
    integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω) hJ_meas
      (fun t _ ↦ ((f t).measurable_fn.comp (meas_mono_adapt (F.le (t + 1))
        (measurable_tpvrPlusPlay F dom L β hf_meas hm_adapt hv_adapt y0 t))).sub_const _)
      (B := L * dom.D) (fun t _ ω ↦ ((f t).abs_sub_le_of_mem hL (hx_X t ω) hxStar).trans
        (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_X t ω) hxStar) hL))
  have hbias_int : Integrable
      (fun ω ↦ ∑ t ∈ J ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ) P :=
    integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω) hJ_meas
      (fun t _ ↦ by
        let _ : MeasurableSpace Ω := mΩ
        have hy0 := meas_mono_adapt (F.le t)
          (measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t)
        have hg0 := meas_mono_adapt (F.le (t + 1))
          (measurable_tpvrPlusGrad F dom L β hf_meas hm_adapt hv_adapt y0 t)
        exact measurable_inner_of (((f t).measurable_grad.comp hy0).sub hg0)
          (hy0.sub_const yStar_e))
      (B := (2 * L + 2 * (d : ℝ) * L) * dom.D) (fun t _ ω ↦ by
        have hsplit : (f t).grad (y t ω) - gHat t ω =
            ((f t).grad (y t ω) - m t ω) - (gHat t ω - m t ω) := by abel
        have hnorm : ‖(f t).grad (y t ω) - gHat t ω‖ ≤ 2 * L + 2 * (d : ℝ) * L := by
          rw [hsplit]
          have h1 : ‖(f t).grad (y t ω) - m t ω‖ ≤ 2 * L :=
            (norm_sub_le _ _).trans (by linarith [(f t).grad_norm_le _ (hy_X t ω), hm_bdd t ω])
          have h2 := norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hnorm (dom.norm_sub_le_D (hy_X t ω) hyStar_X) (norm_nonneg _)
            (by positivity)))
  have htrig_norm_int : Integrable (fun ω ↦ ∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) P :=
    integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ (phaseEpochTrigger_subset _ _ _ _ _ b e ω).trans
        (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)) hO_meas
      (fun t _ ↦ by
        let _ : MeasurableSpace Ω := mΩ
        exact ((meas_mono_adapt (F.le (t + 1))
          (measurable_tpvrPlusGrad F dom L β hf_meas hm_adapt hv_adapt y0 t)).sub
          (meas_mono_adapt (F.le t) (hm_adapt t))).norm)
      (B := 2 * (d : ℝ) * L) (fun t _ ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω)
  have htrig_card_int : Integrable (fun ω ↦ ((O_trig ω).card : ℝ)) P := by
    have heq : (fun ω ↦ ((O_trig ω).card : ℝ)) = fun ω ↦ ∑ _ ∈ O_trig ω, (1 : ℝ) := by
      ext1 ω; simp
    rw [heq]
    exact integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ (phaseEpochTrigger_subset _ _ _ _ _ b e ω).trans
        (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)) hO_meas
      (fun _ _ ↦ measurable_const) (B := 1) (fun _ _ _ ↦ by norm_num)
  let C_det : ℝ := 3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e) +
    (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β)
  have hC_nn : 0 ≤ C_det := by
    dsimp only [C_det]
    positivity [dom.D_nonneg, dom.r_pos]
  have hpw : ∀ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J ω) ≤
      C_det + (∑ t ∈ J ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ) +
        dom.D * (∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) +
        3 * L * dom.D * ((O_trig ω).card : ℝ) := fun ω ↦ by
    have hp := pathwise_epoch_regret_le dom f hβ hm_bdd v y0 hb hxStar ω (e := e)
    dsimp only at hp
    have hite : (if (J ω).Nonempty then C_det else 0) ≤ C_det := by
      split_ifs <;> [exact le_rfl; exact hC_nn]
    linarith
  let f1 : Ω → ℝ := fun _ ↦ C_det
  let f2 : Ω → ℝ := fun ω ↦ ∑ t ∈ J ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ
  let f3 : Ω → ℝ := fun ω ↦ dom.D * ∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖
  let f4 : Ω → ℝ := fun ω ↦ 3 * L * dom.D * ((O_trig ω).card : ℝ)
  have hi1 : Integrable f1 P := integrable_const C_det
  have hi2 : Integrable f2 P := hbias_int
  have hi3 : Integrable f3 P := htrig_norm_int.const_mul dom.D
  have hi4 : Integrable f4 P := htrig_card_int.const_mul (3 * L * dom.D)
  have hi12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ (f1 ω + f2 ω) + f3 ω) P := hi12.add hi3
  have hi1234 : Integrable (fun ω ↦ ((f1 ω + f2 ω) + f3 ω) + f4 ω) P := hi123.add hi4
  have hint := integral_mono hreg_int hi1234 hpw
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2] at hint
  dsimp only [f1, f2, f3, f4] at hint
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_const_mul] at hint
  have hbH : b - phaseStart k ≤ phaseLen k := by
    have hs := phaseStart_succ k; omega
  have hbias_eq : ∫ ω, (∑ t ∈ J ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar_e⟫_ℝ) ∂P =
      ∫ ω, (∑ t ∈ J ω, ⟪(f t).grad (y t ω) -
        tpvrGradEst d (f t).fn (y t ω) (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ_e,
        y t ω - yStar_e⟫_ℝ) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun t ht ↦ ?_)
    have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
    have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
      Finset.mem_Ico.2 ⟨h1.1, h1.2.1.trans_le hb⟩
    have hge : gHat t ω = tpvrGradEst d (f t).fn (y t ω) (m t ω)
        (v t ω : EuclideanSpace ℝ (Fin d)) δ_e := by
      dsimp only [gHat, y, tpvrPlusGrad]
      rw [phaseOfRound_eq_of_mem_Ico hIco, tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω, h1.2.2]
    rw [hge]
  have hbias_le := expected_epochRounds_bias_le_sqrt F hv_meas hv_law hv_indep dom f hβ
    (phaseLen_pos k) step_k (adaptiveSmin_pos L) (phaseStart k) 0 hbH e
    (fun t _ ↦ measurable_tpvrPlusPhaseEpoch F dom L β hf_meas hm_adapt hv_adapt y0 k t)
    y m (fun t _ ↦ measurable_tpvrPlusCenter F dom L β hf_meas hm_adapt hv_adapt y0 t)
    (fun t _ ω ht ↦ by
      have h1 := (mem_phaseEpochRounds _ _ _ _ _ _ _ _ _).1 ht
      have hIco : t ∈ Finset.Ico (phaseStart k) (phaseStart (k + 1)) :=
        Finset.mem_Ico.2 ⟨h1.1, h1.2.1.trans_le hb⟩
      have hm_sh := tpvrPlusCenter_mem_shrunkSet dom L β fFn m v y0 t ω
      dsimp only at hm_sh
      rwa [phaseOfRound_eq_of_mem_Ico hIco, tpvrPlusEpoch_eq_of_mem _ _ _ _ _ _ _ hIco ω,
        h1.2.2] at hm_sh)
    (fun t _ ↦ hm_adapt t) (fun t _ ω ↦ hm_bdd t ω)
    (fun _ ↦ yStar_e) (fun _ _ ↦ hyStar_X)
  dsimp only at hbias_le
  rw [hbias_eq] at hint
  dsimp only [C_det] at hint
  linarith

/-- **Lemma `lem:epoch-regret-anytime` (standalone single-epoch bound)**: bounding the single
trigger round `|O_{k,e}| ≤ 1` via `‖gHat_t - m_t‖ ≤ 2 d L` yields the closed-form epoch bound
`3 √2 D √(d S_e) + (D / 2) √S_e + (L + L D / r) √S_e / (d β) + (2 d + 3) L D`. -/
theorem epoch_regret_anytime {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) (y0 : EuclideanSpace ℝ (Fin d))
    {k b : ℕ} (hb : b ≤ phaseStart (k + 1)) (e : ℕ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ dom.X) :
    let fFn := fun t ↦ (f t).fn
    let step_k := tpvrPlusPhaseStep dom L β fFn m v y0 k
    let S_e := phaseBudget (adaptiveSmin L) e
    let x := tpvrPlusPlay dom L β fFn m v y0
    let J := fun ω ↦ phaseEpochRounds step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
    ∫ ω, finsetStaticRegret fFn (fun t ↦ x t ω) xStar (J ω) ∂P ≤
      3 * Real.sqrt 2 * dom.D * Real.sqrt ((d : ℝ) * S_e) +
        (dom.D / 2) * Real.sqrt S_e +
        (L + L * dom.D / dom.r) * Real.sqrt S_e / ((d : ℝ) * β) +
        (2 * (d : ℝ) + 3) * L * dom.D := by
  intro fFn step_k S_e x J
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  let gHat := tpvrPlusGrad dom L β fFn m v y0
  let O_trig := fun ω ↦ phaseEpochTrigger step_k (adaptiveSmin L) d (phaseStart k) 0 b e ω
  have hbase := epoch_regret_anytime_trigger F hv_adapt hv_law hv_indep dom f hβ
    hm_adapt hm_bdd y0 hb e hxStar
  dsimp only at hbase
  obtain ⟨hstep1, hstep2⟩ := tpvrPlusStep_adapted F dom L β hf_meas hm_adapt hv_adapt k
    (measurable_tpvrPlusPhaseInit F dom L β hf_meas hm_adapt hv_adapt y0 k)
  have hO_meas : ∀ t ∈ Finset.Ico (phaseStart k) b, MeasurableSet[mΩ] {ω | t ∈ O_trig ω} :=
    fun t _ ↦ F.le (t + 1) _ (measurableSet_mem_phaseEpochTrigger F step_k (adaptiveSmin L)
      d (phaseStart k) 0 hstep1 hstep2 b e t)
  have htrig_norm_int : Integrable (fun ω ↦ ∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) P :=
    integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ (phaseEpochTrigger_subset _ _ _ _ _ b e ω).trans
        (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)) hO_meas
      (fun t _ ↦ by
        let _ : MeasurableSpace Ω := mΩ
        exact ((meas_mono_adapt (F.le (t + 1))
          (measurable_tpvrPlusGrad F dom L β hf_meas hm_adapt hv_adapt y0 t)).sub
          (meas_mono_adapt (F.le t) (hm_adapt t))).norm)
      (B := 2 * (d : ℝ) * L) (fun t _ ω ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω)
  have htrig_card_int : Integrable (fun ω ↦ ((O_trig ω).card : ℝ)) P := by
    have heq : (fun ω ↦ ((O_trig ω).card : ℝ)) = fun ω ↦ ∑ _ ∈ O_trig ω, (1 : ℝ) := by
      ext1 ω; simp
    rw [heq]
    exact integrable_sum_epoch_indicator (phaseStart k) b
      (fun ω ↦ (phaseEpochTrigger_subset _ _ _ _ _ b e ω).trans
        (phaseEpochRounds_subset_Ico _ _ _ _ _ b e ω)) hO_meas
      (fun _ _ ↦ measurable_const) (B := 1) (fun _ _ _ ↦ by norm_num)
  have hcard_pw : ∀ ω, ((O_trig ω).card : ℝ) ≤ 1 := fun ω ↦ by
    have hc : (O_trig ω).card ≤ 1 :=
      phaseEpochTrigger_card_le step_k (adaptiveSmin L) d (phaseStart k)
        (0 : EuclideanSpace ℝ (Fin d)) b e ω
    exact_mod_cast hc
  have hnorm_le : ∫ ω, (∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) ∂P ≤ 2 * (d : ℝ) * L := by
    have h1 := integral_mono htrig_norm_int (integrable_const (2 * (d : ℝ) * L)) fun ω ↦ by
      calc ∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖
          ≤ ∑ _ ∈ O_trig ω, (2 * (d : ℝ) * L) :=
            Finset.sum_le_sum fun t _ ↦ norm_tpvrPlusGrad_sub_le dom f hβ hm_bdd v y0 t ω
        _ = ((O_trig ω).card : ℝ) * (2 * (d : ℝ) * L) := by simp
        _ ≤ 1 * (2 * (d : ℝ) * L) := mul_le_mul_of_nonneg_right (hcard_pw ω) (by positivity)
        _ = 2 * (d : ℝ) * L := one_mul _
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
    exact h1
  have hcard_le : ∫ ω, ((O_trig ω).card : ℝ) ∂P ≤ 1 := by
    have h1 := integral_mono htrig_card_int (integrable_const (1 : ℝ)) hcard_pw
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
    exact h1
  have hD_nn := dom.D_nonneg
  have hm1 : dom.D * ∫ ω, (∑ t ∈ O_trig ω, ‖gHat t ω - m t ω‖) ∂P ≤
      2 * (d : ℝ) * L * dom.D :=
    (mul_le_mul_of_nonneg_left hnorm_le hD_nn).trans_eq (by ring)
  have hm2 : 3 * L * dom.D * ∫ ω, ((O_trig ω).card : ℝ) ∂P ≤ 3 * L * dom.D :=
    (mul_le_mul_of_nonneg_left hcard_le (by positivity)).trans_eq (mul_one _)
  linarith

end EpochRegret

end Papers.arxiv_2605_22191

end
