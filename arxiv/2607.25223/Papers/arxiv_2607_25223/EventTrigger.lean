module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2607_25223.GradientSystem

import Mathlib.Tactic.FinCases

/-!
# Event-Triggered Discrete-Time Multivariable Extremum Seeking

Formalizes the static event-triggered discrete-time multivariable extremum seeking closed-loop
state machine, augmented frozen-field dynamics and exact window restriction, average
closed-loop event-triggered system with linear inter-event closed forms, and concrete parameter
non-vacuity witnesses (`TAC2026ROKA_v1.tex`, `arXiv:2607.25223v1`).

## Main declarations
- Event-triggered closed-loop system: `etState`, `etThetaTilde`, `etGradEst`, `etHeldGrad`,
  `etError`, `etControl`, `etTriggered`, `etControl_eq_sub_error`, `etThetaTilde_succ_eq_control`,
  `norm_etError_le`, `etGradEst_step_closedLoop`, `etThetaTilde_step_closedLoop`, `etTriggerSet`,
  `etNextTrigger?`, `etHeldGrad_eq_of_noTrigger`, `etNextTrigger?_eq_some_sInf`,
  `etNextTrigger?_eq_some_find`.
- Augmented state and frozen vector field: `AugState`, `etAugState`, `frozenField1`,
  `frozenField2`, `frozenField`, `frozenOrbit`, `etAugState_step_eq`,
  `frozenOrbit_eq_etAugState_on_window`.
- Average event-triggered system: `avgState`, `avgThetaTilde`, `avgGradEst`, `avgHeldGrad`,
  `avgError`, `avgControl`, `avgTriggered`, `avgGradEst_eq_H_mul_avgThetaTilde`,
  `avgGradEst_succ_eq_closedLoop`, `avgThetaTilde_succ_eq_closedLoop`, `norm_avgError_le`,
  `avgError_succ_eq_held`, `avgGradEst_interEvent_eq`, `avgError_interEvent_eq`,
  `avgTriggerSet`, `avgNextTrigger?`, `avgNextTrigger?_eq_some_sInf`,
  `avgNextTrigger?_eq_some_find`.
- Non-vacuity witnesses: `sectionV_avgGradEst_zero_ne_zero`, `sectionV_avgTriggered_one`,
  `sectionV_avgTriggered_two_false`, `sectionV_avgTriggered_three_false`,
  `sectionV_smallStep_avgTriggered_one_false`, `sectionV_etState_witness`.

## Source correspondence
- Sections III-C–D (`eq:u_discrete_event`–`eq:e_discrete_event_2`, `def:staticEvent_discrete`,
  `eq:k_next_event`): `etState` through `etNextTrigger?_eq_none_iff`.
- Section III-E (`eq:zeta_1`–`eq:f2_20260321_1`) and Appendix B (`lem:B`): `AugState`,
  `frozenField1`, `frozenField2`, `frozenField`, `frozenOrbit`, `etAugState_step_eq`, and
  `frozenOrbit_eq_etAugState_on_window`.
- Section III-E (`eq:hatG_av_k+1_1`–`eq:e_av_k_1`, `def:staticEvent_discrete_av`, `eq:U_MD2`) and
  Section IV (`eq:eAv_upperBound`, `eq:eav_recursion`–`eq:eav_closed`): `avgState` through
  `avgNextTrigger?_eq_none_iff`.
- Section V simulation parameters: concrete non-vacuity theorems at the end of the file.

## Formalization Notes
- `eq:f1_20260321_1` repeats the ill-typed `M̃[k] x₂[k]` product from `eq:hatG_20260313_4`;
  `frozenField1` uses `deltaHessianDiff HStar a ω h k` (`ΔH̃*[k]`) acting on `x₂`, matching
  `eq:hatG_20260313_3` and `gradEst_step_closedLoop`.
-/

@[expose] public section

namespace Papers.arxiv_2607_25223

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

section TriggerHelpers
variable {n : ℕ}

private lemma held_eq_of_noTrigger_aux (g held : ℕ → EuclideanSpace ℝ (Fin n))
    (trig : ℕ → Bool) (hsucc : ∀ k, trig (k + 1) = false → held (k + 1) = held k)
    {k_l m : ℕ} (hkl : held k_l = g k_l)
    (hno : ∀ j, k_l < j → j < m → trig j = false) :
    ∀ k, k_l ≤ k → k < m → held k = g k_l := by
  intro k hlk hkm; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction j with
  | zero => simpa using hkl
  | succ j ih =>
    rw [← add_assoc, hsucc (k_l + j) (hno (k_l + j + 1) (by omega) hkm)]
    exact ih (by omega) (by omega)

private lemma nextTrigger_find_aux (g held : ℕ → EuclideanSpace ℝ (Fin n)) (trig : ℕ → Bool)
    (σ α : ℝ)
    (htrig_iff : ∀ k, trig (k + 1) = true ↔
      Real.sqrt σ * ‖g (k + 1)‖ - α * ‖held k - g (k + 1)‖ < 0)
    (hsucc_false : ∀ k, trig (k + 1) = false → held (k + 1) = held k)
    {k_l : ℕ} (hkl : held k_l = g k_l)
    (hne : ∃ k : ℕ, k_l < k ∧ Real.sqrt σ * ‖g k‖ - α * ‖g k_l - g k‖ < 0) :
    let next? := by
      classical
      exact (if h : ∃ k : ℕ, k_l < k ∧ trig k = true then some (Nat.find h) else none)
    let m := @Nat.find (fun k ↦ k_l < k ∧ Real.sqrt σ * ‖g k‖ - α * ‖g k_l - g k‖ < 0)
      (Classical.decPred _) hne
    next? = some m ∧ k_l < m ∧ trig m = true ∧
      (∀ j, k_l < j → j < m → trig j = false) ∧ (∀ k, k_l ≤ k → k < m → held k = g k_l) := by
  classical
  let p := fun k ↦ k_l < k ∧ Real.sqrt σ * ‖g k‖ - α * ‖g k_l - g k‖ < 0
  let m := @Nat.find p (Classical.decPred _) hne
  have hm_spec : p m := @Nat.find_spec p (Classical.decPred _) hne
  have hno : ∀ j, k_l < j → j < m → trig j = false := by
    intro j hkj hjm
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨r, rfl⟩
      have hr : held r = g k_l := held_eq_of_noTrigger_aux g held trig hsucc_false hkl
        (fun s hs1 hs2 ↦ ih s (by omega) hs1 (by omega)) r (by omega) (by omega)
      rw [Bool.eq_false_iff, ne_eq, htrig_iff, hr]
      exact fun hlt ↦ @Nat.find_min p (Classical.decPred _) hne _ hjm ⟨hkj, hlt⟩
  have hm_prev : held (m - 1) = g k_l :=
    held_eq_of_noTrigger_aux g held trig hsucc_false hkl hno (m - 1) (by omega) (by omega)
  have hm_trig : trig m = true := by
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [hm_eq, htrig_iff, ← hm_eq, hm_prev]; exact hm_spec.2
  have hex : ∃ k : ℕ, k_l < k ∧ trig k = true := ⟨m, hm_spec.1, hm_trig⟩
  have hfind_eq : ∀ (h : ∃ k : ℕ, k_l < k ∧ trig k = true), Nat.find h = m := fun h ↦ by
    refine le_antisymm (Nat.find_le ⟨hm_spec.1, hm_trig⟩) ?_
    by_contra hlt; push Not at hlt; have hsp := Nat.find_spec h
    have hfl := hno (Nat.find h) hsp.1 hlt; rw [hsp.2] at hfl; exact Bool.noConfusion hfl
  refine ⟨?_, hm_spec.1, hm_trig, hno, held_eq_of_noTrigger_aux g held trig hsucc_false hkl hno⟩
  split_ifs
  exact congrArg some (hfind_eq ‹_›)

private lemma nextTrigger_none_iff_aux (g held : ℕ → EuclideanSpace ℝ (Fin n))
    (trig : ℕ → Bool) (σ α : ℝ)
    (htrig_iff : ∀ k, trig (k + 1) = true ↔
      Real.sqrt σ * ‖g (k + 1)‖ - α * ‖held k - g (k + 1)‖ < 0)
    (hsucc_false : ∀ k, trig (k + 1) = false → held (k + 1) = held k)
    {k_l : ℕ} (hkl : held k_l = g k_l) :
    (by
      classical
      exact (if h : ∃ k : ℕ, k_l < k ∧ trig k = true then some (Nat.find h) else none)) = none ↔
      ¬ (∃ k : ℕ, k_l < k ∧ Real.sqrt σ * ‖g k‖ - α * ‖g k_l - g k‖ < 0) := by
  classical
  constructor
  · intro hnone hne
    have hsome := (nextTrigger_find_aux g held trig σ α htrig_iff hsucc_false hkl hne).1
    rw [hnone] at hsome; cases hsome
  · intro hne; split_ifs with hex
    · exfalso; let m := Nat.find hex; have hsp := Nat.find_spec hex
      have hno : ∀ j, k_l < j → j < m → trig j = false := fun j h1 h2 ↦ by
        rw [Bool.eq_false_iff, ne_eq]; exact fun ht ↦ Nat.find_min hex h2 ⟨h1, ht⟩
      have hm_prev :=
        held_eq_of_noTrigger_aux g held trig hsucc_false hkl hno (m - 1) (by omega) (by omega)
      have hm_eq : m = (m - 1) + 1 := by omega
      have htrig : trig m = true := hsp.2
      rw [hm_eq, htrig_iff, ← hm_eq, hm_prev] at htrig; exact hne ⟨m, hsp.1, htrig⟩
    · rfl

end TriggerHelpers

/-! ### Closed-loop event-triggered state machine -/

section EventTriggeredSystem
variable {n : ℕ}

/-- Recursive closed-loop state `(θ̃[k], ζ[k])` of the event-triggered discrete-time
gradient-based extremum seeking system over `k : ℕ`, starting from `k₀ = 0`. -/
noncomputable def etState (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (thetaTilde0, gradEst a ω h
      (quadMap QStar HStar thetaStar (thetaStar + thetaTilde0 + ditherVec a ω h 0)) 0)
  | k + 1 => by
    classical
    let st := etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k
    let thetaNext := st.1 - h • Matrix.toEuclideanCLM (𝕜 := ℝ) K st.2
    let gNext := gradEst a ω h (quadMap QStar HStar thetaStar
      (thetaStar + thetaNext + ditherVec a ω h ((k + 1 : ℕ) : ℤ))) ((k + 1 : ℕ) : ℤ)
    exact (thetaNext, if Real.sqrt σ * ‖gNext‖ - α * ‖st.2 - gNext‖ < 0 then gNext else st.2)

/-- Parameter estimation error `θ̃[k]` of the event-triggered closed-loop system. -/
noncomputable def etThetaTilde (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).1
theorem etThetaTilde_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 =
      fun k ↦ (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).1 := rfl
theorem etThetaTilde_apply (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).1 := rfl

/-- Instantaneous gradient estimate `Ĝ[k]` along the event-triggered closed-loop trajectory. -/
noncomputable def etGradEst (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  gradEst a ω h (quadMap QStar HStar thetaStar
    (thetaStar + etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k +
      ditherVec a ω h (k : ℤ))) (k : ℤ)
theorem etGradEst_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 = fun k ↦
      gradEst a ω h (quadMap QStar HStar thetaStar
        (thetaStar + etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k +
          ditherVec a ω h (k : ℤ))) (k : ℤ) := rfl
theorem etGradEst_apply (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      gradEst a ω h (quadMap QStar HStar thetaStar
        (thetaStar + etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k +
          ditherVec a ω h (k : ℤ))) (k : ℤ) := rfl

/-- Held gradient estimate `ζ[k] = Ĝ[k_{l(k)}]` updated at triggering instants. -/
noncomputable def etHeldGrad (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).2
theorem etHeldGrad_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 =
      fun k ↦ (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).2 := rfl
theorem etHeldGrad_apply (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).2 := rfl

/-- Post-reset event-triggering measurement error `e[k] = ζ[k] - Ĝ[k]`. -/
noncomputable def etError (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
    etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k
theorem etError_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etError QStar HStar K thetaStar a ω h σ α thetaTilde0 = fun k ↦
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k := rfl
theorem etError_apply (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etError QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k := rfl

/-- Held feedback control input `u[k] = -K ζ[k]`. -/
noncomputable def etControl (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  -Matrix.toEuclideanCLM (𝕜 := ℝ) K
    (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k)
theorem etControl_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 = fun k ↦
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K
        (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k) := rfl
@[simp, grind =] theorem etControl_apply (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K
        (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k) := rfl

/-- Boolean indicator of whether an event triggers at step `k : ℕ`. -/
noncomputable def etTriggered (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) : ℕ → Bool
  | 0 => true
  | k + 1 => by
    classical
    exact decide (Real.sqrt σ *
        ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)‖ -
      α * ‖etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)‖ < 0)
@[simp, grind =] theorem etTriggered_zero (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = true := rfl
@[grind =] theorem etTriggered_succ_iff (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = true ↔
      Real.sqrt σ * ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)‖ -
        α * ‖etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
          etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)‖ < 0 := by
  classical simp [etTriggered]
theorem etTriggered_succ_false_iff (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = false ↔
      ¬ (Real.sqrt σ * ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)‖ -
        α * ‖etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
          etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)‖ < 0) := by
  rw [Bool.eq_false_iff, ne_eq, etTriggered_succ_iff]

@[simp, grind =] theorem etThetaTilde_zero (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = thetaTilde0 := rfl
@[simp, grind =] theorem etThetaTilde_succ (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) K
          (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k) := rfl
@[simp, grind =] theorem etHeldGrad_zero (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 0 =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 := rfl
@[simp, grind =] theorem etHeldGrad_succ (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      if etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = true then
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)
      else etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k := by
  classical
  change (etState QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)).2 = _
  simp only [etState, etTriggered_succ_iff]; rfl
theorem etHeldGrad_succ_of_triggered (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = true) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) := by simp [ht]
theorem etHeldGrad_succ_of_not_triggered (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = false) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k := by simp [ht]
theorem etHeldGrad_eq_of_triggered (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 k = true) :
    etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k := by
  cases k with | zero => simp | succ k => exact etHeldGrad_succ_of_triggered _ _ _ _ _ _ _ _ _ _ ht
@[simp, grind =] theorem etError_zero (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etError QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 := by simp [etError_apply]
theorem etError_succ_of_triggered (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = true) :
    etError QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = 0 := by simp [etError_apply, ht]
theorem etError_succ_of_not_triggered (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) = false) :
    etError QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k -
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) := by
  simp [etError_apply, ht]

/-- Event-triggered control decomposition `u[k] = -K Ĝ[k] - K e[k]`. -/
theorem etControl_eq_sub_error (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K
          (etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K
          (etError QStar HStar K thetaStar a ω h σ α thetaTilde0 k) :=
  controlInput_eq_sub_error K _ _

/-- Closed-loop update `θ̃[k + 1] = θ̃[k] + h u[k]`. -/
theorem etThetaTilde_succ_eq_control (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k +
        h • etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 k := by
  simp [sub_eq_add_neg, smul_neg]

/-- Post-reset event-triggering invariant `α ‖e[k]‖ ≤ √σ ‖Ĝ[k]‖` for all `k : ℕ`. -/
theorem norm_etError_le (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    α * ‖etError QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ ≤
      Real.sqrt σ * ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ := by
  cases k with
  | zero =>
    rw [etError_zero, norm_zero, mul_zero]; exact mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg _)
  | succ k =>
    cases htrig : etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1)
    · rw [etError_succ_of_not_triggered _ _ _ _ _ _ _ _ _ _ htrig]
      rw [etTriggered_succ_false_iff, not_lt, sub_nonneg] at htrig; exact htrig
    · rw [etError_succ_of_triggered _ _ _ _ _ _ _ _ _ _ htrig, norm_zero, mul_zero]
      exact mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg _)

/-- Norm bound `‖e[k]‖ ≤ (√σ / α) ‖Ĝ[k]‖` when `0 < α`. -/
theorem norm_etError_le_div (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ : ℝ) {α : ℝ}
    (hα : 0 < α) (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖etError QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ ≤
      (Real.sqrt σ / α) * ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]; exact norm_etError_le _ _ _ _ _ _ _ _ _ _ _

/-- Closed-loop difference equation for `etGradEst` via `gradEst_step_closedLoop`. -/
theorem etGradEst_step_closedLoop (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) (h σ α : ℝ) (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let G := etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0
    let tt := etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0
    let e := etError QStar HStar K thetaStar a ω h σ α thetaTilde0
    G (k + 1) = G k + ((1 / 2 : ℝ) * (WithLp.ofLp (tt k) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (tt k))) • demodDiff a ω h (k : ℤ) + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (G k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (G k))) •
        (demodVec a ω h (k : ℤ) + demodDiff a ω h (k : ℤ)) + ((h ^ 2 / 2 : ℝ) *
        (WithLp.ofLp (e k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (e k))) •
        (demodVec a ω h (k : ℤ) + demodDiff a ω h (k : ℤ)) + (h ^ 2 *
        (WithLp.ofLp (G k) ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp (e k))) •
        (demodVec a ω h (k : ℤ) + demodDiff a ω h (k : ℤ)) - (h *
        (WithLp.ofLp (tt k) ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp (G k))) •
        (demodVec a ω h (k : ℤ) + demodDiff a ω h (k : ℤ)) - (h *
        (WithLp.ofLp (tt k) ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp (e k))) •
        (demodVec a ω h (k : ℤ) + demodDiff a ω h (k : ℤ)) +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessianDiff HStar a ω h (k : ℤ)) (tt k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h (k : ℤ) +
        deltaHessianDiff HStar a ω h (k : ℤ)) * K) (G k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h (k : ℤ) +
        deltaHessianDiff HStar a ω h (k : ℤ)) * K) (e k) +
      perturbationDiff QStar HStar a ω h (k : ℤ) := by
  let ttZ : ℤ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 j.toNat
  let uZ : ℤ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 j.toNat
  let eZ : ℤ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ etError QStar HStar K thetaStar a ω h σ α thetaTilde0 j.toNat
  have hstep : ttZ ((k : ℤ) + 1) = ttZ (k : ℤ) + h • uZ (k : ℤ) := by
    dsimp only [ttZ, uZ]; rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast]
    exact etThetaTilde_succ_eq_control QStar HStar K thetaStar a ω h σ α thetaTilde0 k
  have hu : uZ (k : ℤ) = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω h (quadMap QStar HStar thetaStar
        (thetaStar + ttZ (k : ℤ) + ditherVec a ω h (k : ℤ))) (k : ℤ)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (eZ (k : ℤ)) := by
    dsimp only [ttZ, uZ, eZ]; rw [Int.toNat_natCast, ← etGradEst_apply]
    exact etControl_eq_sub_error QStar HStar K thetaStar a ω h σ α thetaTilde0 k
  have hcl := gradEst_step_closedLoop QStar hH thetaStar ha ω h K ttZ uZ eZ (k : ℤ) hstep hu
  dsimp only [ttZ, eZ] at hcl
  rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast] at hcl
  dsimp only
  rw [etGradEst_apply QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1), Nat.cast_succ]
  simpa only [← etGradEst_apply] using hcl

/-- Closed-loop difference equation for `etThetaTilde` via `thetaTilde_step_closedLoop`. -/
theorem etThetaTilde_step_closedLoop (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) (h σ α : ℝ) (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let tt := etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0
    let e := etError QStar HStar K thetaStar a ω h σ α thetaTilde0
    tt (k + 1) = tt k - ((h / 2 : ℝ) * (WithLp.ofLp (tt k) ⬝ᵥ HStar *ᵥ
        WithLp.ofLp (tt k))) • Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h (k : ℤ)) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω h (k : ℤ)))
        (tt k) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω h (k : ℤ)) -
      h • Matrix.toEuclideanCLM (𝕜 := ℝ) K (e k) := by
  let ttZ : ℤ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 j.toNat
  let uZ : ℤ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ etControl QStar HStar K thetaStar a ω h σ α thetaTilde0 j.toNat
  let eZ : ℤ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ etError QStar HStar K thetaStar a ω h σ α thetaTilde0 j.toNat
  have hstep : ttZ ((k : ℤ) + 1) = ttZ (k : ℤ) + h • uZ (k : ℤ) := by
    dsimp only [ttZ, uZ]; rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast]
    exact etThetaTilde_succ_eq_control QStar HStar K thetaStar a ω h σ α thetaTilde0 k
  have hu : uZ (k : ℤ) = -Matrix.toEuclideanCLM (𝕜 := ℝ) K
      (gradEst a ω h (quadMap QStar HStar thetaStar
        (thetaStar + ttZ (k : ℤ) + ditherVec a ω h (k : ℤ))) (k : ℤ)) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (eZ (k : ℤ)) := by
    dsimp only [ttZ, uZ, eZ]; rw [Int.toNat_natCast, ← etGradEst_apply]
    exact etControl_eq_sub_error QStar HStar K thetaStar a ω h σ α thetaTilde0 k
  have hcl := thetaTilde_step_closedLoop QStar hH thetaStar ha ω h K ttZ uZ eZ (k : ℤ) hstep hu
  dsimp only [ttZ, eZ] at hcl
  rwa [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast] at hcl

/-- Set of candidate future triggering steps after `k_l` based on deviation from `Ĝ[k_l]`. -/
def etTriggerSet (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k_l : ℕ) : Set ℕ :=
  {k : ℕ | k_l < k ∧
    Real.sqrt σ * ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ -
      α * ‖etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l -
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ < 0}

/-- Next triggering instant `k_{l + 1}` strictly after `k_l`, or `none` if no future event
triggers. -/
noncomputable def etNextTrigger? (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k_l : ℕ) : Option ℕ := by
  classical
  exact if hne : ∃ k : ℕ, k_l < k ∧
      etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 k = true then
    some (Nat.find hne)
  else none

/-- On `[k_l, m)` with `etHeldGrad k_l = etGradEst k_l` and no trigger in `(k_l, m)`,
`etHeldGrad` stays equal to `etGradEst k_l`. -/
theorem etHeldGrad_eq_of_noTrigger (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l m : ℕ}
    (hkl : etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
    (hno : ∀ j, k_l < j → j < m →
      etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 j = false) :
    ∀ k, k_l ≤ k → k < m →
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
        etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l :=
  held_eq_of_noTrigger_aux _ _ _
    (fun _ ht ↦ etHeldGrad_succ_of_not_triggered QStar HStar K thetaStar a ω h σ α thetaTilde0 ht)
    hkl hno

theorem etNextTrigger?_some_spec (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l kNext : ℕ}
    (hs : etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l = some kNext) :
    k_l < kNext ∧ etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 kNext = true ∧
      ∀ j, k_l < j → j < kNext →
        etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 j = false := by
  classical
  dsimp only [etNextTrigger?] at hs; split_ifs at hs with hne
  · obtain rfl := Option.some.inj hs; have hsp := Nat.find_spec hne
    refine ⟨hsp.1, hsp.2, fun j h1 h2 ↦ ?_⟩; rw [Bool.eq_false_iff, ne_eq]
    exact fun ht ↦ Nat.find_min hne h2 ⟨h1, ht⟩

/-- Infimum (`sInf`) characterization of `etNextTrigger?` matching `eq:k_next_event`. -/
theorem etNextTrigger?_eq_some_sInf (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
    (hne : (etTriggerSet QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l).Nonempty) :
    let m := sInf (etTriggerSet QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
    etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l = some m ∧
      k_l < m ∧ etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 m = true ∧
      (∀ j, k_l < j → j < m →
        etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 j = false) ∧
      (∀ k, k_l ≤ k → k < m →
        etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
          etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) := by
  classical rw [Nat.sInf_def hne]
  exact nextTrigger_find_aux _ _ _ σ α
    (etTriggered_succ_iff QStar HStar K thetaStar a ω h σ α thetaTilde0)
    (fun k ht ↦ etHeldGrad_succ_of_not_triggered QStar HStar K thetaStar a ω h σ α thetaTilde0 ht)
    hkl hne

/-- `Nat.find` characterization of `etNextTrigger?` when `etTriggerSet` is nonempty. -/
theorem etNextTrigger?_eq_some_find (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
    (hne : ∃ k : ℕ, k ∈ etTriggerSet QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) :
    let m := @Nat.find (fun k ↦ k ∈ etTriggerSet QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
      (Classical.decPred _) hne
    etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l = some m ∧
      k_l < m ∧ etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 m = true ∧
      (∀ j, k_l < j → j < m →
        etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 j = false) ∧
      (∀ k, k_l ≤ k → k < m →
        etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k =
          etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) := by
  simpa only [← Nat.sInf_def hne] using
    etNextTrigger?_eq_some_sInf QStar HStar K thetaStar a ω h σ α thetaTilde0 hkl hne

theorem etNextTrigger?_eq_none_iff (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) :
    etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l = none ↔
      ¬ (∃ k : ℕ, k ∈ etTriggerSet QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) :=
  nextTrigger_none_iff_aux _ _ _ σ α
    (etTriggered_succ_iff QStar HStar K thetaStar a ω h σ α thetaTilde0)
    (fun _ ht ↦ etHeldGrad_succ_of_not_triggered QStar HStar K thetaStar a ω h σ α thetaTilde0 ht)
    hkl

end EventTriggeredSystem

/-! ### Augmented state, frozen vector field, and window restriction (`lem:B`) -/

section FrozenDynamics
variable {n : ℕ}

/-- Augmented state space `WithLp 2 (ℝⁿ × ℝⁿ)` carrying the true Euclidean 2-norm. -/
abbrev AugState (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

private lemma augState_ext {x y : AugState n} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Augmented state `x[k] = (Ĝ[k], θ̃[k])` of the event-triggered closed-loop system. -/
noncomputable def etAugState (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : AugState n :=
  WithLp.toLp 2 (etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k,
    etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k)
theorem etAugState_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 = fun k ↦
      WithLp.toLp 2 (etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k,
        etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k) := rfl
@[simp, grind =] theorem etAugState_fst (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).fst =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k := rfl
@[simp, grind =] theorem etAugState_snd (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k).snd =
      etThetaTilde QStar HStar K thetaStar a ω h σ α thetaTilde0 k := rfl

/-- First block `f₁(k, x, h; ζ)` of the frozen-trigger vector field, using repaired
`deltaHessianDiff` (`ΔH̃*[k]`) on `x₂`. -/
noncomputable def frozenField1 (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let x₁ := x.fst; let x₂ := x.snd; let e := zeta - x₁
  ((1 / (2 * h) : ℝ) * (WithLp.ofLp x₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp x₂)) • demodDiff a ω h k +
    ((h / 2 : ℝ) * (WithLp.ofLp x₁ ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp x₁)) •
      (demodVec a ω h k + demodDiff a ω h k) +
    ((h / 2 : ℝ) * (WithLp.ofLp e ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp e)) •
      (demodVec a ω h k + demodDiff a ω h k) +
    (h * (WithLp.ofLp x₁ ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp e)) •
      (demodVec a ω h k + demodDiff a ω h k) -
    (WithLp.ofLp x₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp x₁) •
      (demodVec a ω h k + demodDiff a ω h k) -
    (WithLp.ofLp x₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp e) •
      (demodVec a ω h k + demodDiff a ω h k) +
    (1 / h : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessianDiff HStar a ω h k) x₂ -
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h k +
      deltaHessianDiff HStar a ω h k) * K) x₁ -
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h k +
      deltaHessianDiff HStar a ω h k) * K) e +
    (1 / h : ℝ) • perturbationDiff QStar HStar a ω h k

/-- Second block `f₂(k, x, h; ζ)` of the frozen-trigger vector field. -/
noncomputable def frozenField2 (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let x₁ := x.fst; let x₂ := x.snd; let e := zeta - x₁;
  -((1 / 2 : ℝ) * (WithLp.ofLp x₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp x₂)) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k) -
    Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω h k)) x₂ -
    Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω h k) -
    Matrix.toEuclideanCLM (𝕜 := ℝ) K e

/-- Frozen-trigger vector field `f(k, x, h; ζ) = (f₁(k, x, h; ζ), f₂(k, x, h; ζ))`. -/
noncomputable def frozenField (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) : AugState n :=
  WithLp.toLp 2 (frozenField1 QStar HStar K a ω k x h zeta,
    frozenField2 QStar HStar K a ω k x h zeta)

theorem frozenField1_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    frozenField1 QStar HStar K a ω k x h zeta =
      let x₁ := x.fst; let x₂ := x.snd; let e := zeta - x₁
      ((1 / (2 * h) : ℝ) * (WithLp.ofLp x₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp x₂)) • demodDiff a ω h k +
        ((h / 2 : ℝ) * (WithLp.ofLp x₁ ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp x₁)) •
          (demodVec a ω h k + demodDiff a ω h k) +
        ((h / 2 : ℝ) * (WithLp.ofLp e ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp e)) •
          (demodVec a ω h k + demodDiff a ω h k) +
        (h * (WithLp.ofLp x₁ ⬝ᵥ (Kᵀ * HStar * K) *ᵥ WithLp.ofLp e)) •
          (demodVec a ω h k + demodDiff a ω h k) -
        (WithLp.ofLp x₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp x₁) •
          (demodVec a ω h k + demodDiff a ω h k) -
        (WithLp.ofLp x₂ ⬝ᵥ (HStar * K) *ᵥ WithLp.ofLp e) •
          (demodVec a ω h k + demodDiff a ω h k) +
        (1 / h : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) (deltaHessianDiff HStar a ω h k) x₂ -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h k +
          deltaHessianDiff HStar a ω h k) * K) x₁ -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((HStar + deltaHessian HStar a ω h k +
          deltaHessianDiff HStar a ω h k) * K) e +
        (1 / h : ℝ) • perturbationDiff QStar HStar a ω h k := rfl
theorem frozenField2_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    frozenField2 QStar HStar K a ω k x h zeta =
      let x₁ := x.fst; let x₂ := x.snd; let e := zeta - x₁;
      -((1 / 2 : ℝ) * (WithLp.ofLp x₂ ⬝ᵥ HStar *ᵥ WithLp.ofLp x₂)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) K (demodVec a ω h k) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (K * (HStar + deltaHessian HStar a ω h k)) x₂ -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K (perturbationVec QStar HStar a ω h k) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K e := rfl
theorem frozenField_def (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    frozenField QStar HStar K a ω k x h zeta =
      WithLp.toLp 2 (frozenField1 QStar HStar K a ω k x h zeta,
        frozenField2 QStar HStar K a ω k x h zeta) := rfl
@[simp, grind =] theorem frozenField_fst (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    (frozenField QStar HStar K a ω k x h zeta).fst =
      frozenField1 QStar HStar K a ω k x h zeta := rfl
@[simp, grind =] theorem frozenField_snd (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (k : ℤ) (x : AugState n) (h : ℝ)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    (frozenField QStar HStar K a ω k x h zeta).snd =
      frozenField2 QStar HStar K a ω k x h zeta := rfl

/-- Auxiliary trajectory `x^{(l)}[k₀ + j]` evolved under `frozenField` with constant `ζ`. -/
noncomputable def frozenOrbit (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k₀ : ℕ) (x₀ : AugState n)
    (zeta : EuclideanSpace ℝ (Fin n)) : ℕ → AugState n
  | 0 => x₀
  | j + 1 =>
    let xj := frozenOrbit QStar HStar K a ω h k₀ x₀ zeta j
    xj + h • frozenField QStar HStar K a ω ((k₀ + j : ℕ) : ℤ) xj h zeta
@[simp, grind =] theorem frozenOrbit_zero (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k₀ : ℕ) (x₀ : AugState n)
    (zeta : EuclideanSpace ℝ (Fin n)) :
    frozenOrbit QStar HStar K a ω h k₀ x₀ zeta 0 = x₀ := rfl
@[simp, grind =] theorem frozenOrbit_succ (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (a ω : Fin n → ℝ) (h : ℝ) (k₀ : ℕ) (x₀ : AugState n)
    (zeta : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    frozenOrbit QStar HStar K a ω h k₀ x₀ zeta (j + 1) =
      let xj := frozenOrbit QStar HStar K a ω h k₀ x₀ zeta j
      xj + h • frozenField QStar HStar K a ω ((k₀ + j : ℕ) : ℤ) xj h zeta := rfl

/-- Single-step representation `x[k + 1] = x[k] + h f(k, x[k], h; ζ[k])` for `etAugState`. -/
theorem etAugState_step_eq (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0) (σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 (k + 1) =
      etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k +
        h • frozenField QStar HStar K a ω (k : ℤ)
          (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k) h
          (etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k) := by
  refine augState_ext ?_ ?_
  · rw [WithLp.add_fst, WithLp.smul_fst, etAugState_fst, etAugState_fst, frozenField_fst,
      etGradEst_step_closedLoop QStar hH K thetaStar ha ω h σ α thetaTilde0 k]
    dsimp only [frozenField1, etAugState_fst, etAugState_snd]; rw [← etError_apply]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hh]; ring
  · rw [WithLp.add_snd, WithLp.smul_snd, etAugState_snd, etAugState_snd, frozenField_snd,
      etThetaTilde_step_closedLoop QStar hH K thetaStar ha ω h σ α thetaTilde0 k]
    dsimp only [frozenField2, etAugState_fst, etAugState_snd]; rw [← etError_apply]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Exact window restriction: whenever `etHeldGrad` stays equal to `ζ_l` on `[k_l, k_l + m)`,
the true augmented trajectory coincides with `frozenOrbit` at `k_l + j` for all `j ≤ m`. -/
theorem frozenOrbit_eq_etAugState_on_window (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0) (σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k_l m : ℕ)
    (zeta_l : EuclideanSpace ℝ (Fin n))
    (hheld : ∀ k, k_l ≤ k → k < k_l + m →
      etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k = zeta_l) :
    ∀ j ≤ m,
      etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 (k_l + j) =
        frozenOrbit QStar HStar K a ω h k_l
          (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) zeta_l j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj)
    have hheld_step :
        etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 (k_l + j) = zeta_l :=
      hheld (k_l + j) (Nat.le_add_right k_l j) (by omega)
    rw [← add_assoc,
      etAugState_step_eq QStar hH K thetaStar ha ω hh σ α thetaTilde0 (k_l + j),
      hprev, hheld_step, frozenOrbit_succ]

/-- Window restriction on `[k_l, kNext]` when `etHeldGrad k_l = etGradEst k_l` and no trigger
fires in `(k_l, kNext)`. -/
theorem frozenOrbit_eq_etAugState_of_noTrigger (QStar : ℝ) {HStar : Matrix (Fin n) (Fin n) ℝ}
    (hH : HStar.IsSymm) (K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (ω : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0) (σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l kNext : ℕ}
    (hkl : etHeldGrad QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l =
      etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
    (hno : ∀ k, k_l < k → k < kNext →
      etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 k = false) :
    ∀ j ≤ kNext - k_l,
      etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 (k_l + j) =
        frozenOrbit QStar HStar K a ω h k_l
          (etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
          (etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l) j :=
  frozenOrbit_eq_etAugState_on_window QStar hH K thetaStar ha ω hh σ α thetaTilde0
    k_l (kNext - k_l) (etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 k_l)
    (fun k hk1 hk2 ↦
      etHeldGrad_eq_of_noTrigger QStar HStar K thetaStar a ω h σ α thetaTilde0 hkl hno k hk1
        (by omega))

end FrozenDynamics

/-! ### Average closed-loop event-triggered system (`eq:hatG_av_k+1_1`--`eq:eav_closed`) -/

section AverageEventTriggeredSystem
variable {n : ℕ}

/-- Recursive state `(θ̃_av[k], Ĝ_av[k], ζ_av[k])` of the average event-triggered system. -/
noncomputable def avgState (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => let g0 := Matrix.toEuclideanCLM (𝕜 := ℝ) HStar thetaTilde0; (thetaTilde0, g0, g0)
  | k + 1 => by
    classical
    let st := avgState HStar K h σ α thetaTilde0 k
    let thetaNext := st.1 - h • Matrix.toEuclideanCLM (𝕜 := ℝ) K st.2.2
    let gNext := st.2.1 - h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K) st.2.2
    exact (thetaNext, gNext,
      if Real.sqrt σ * ‖gNext‖ - α * ‖st.2.2 - gNext‖ < 0 then gNext else st.2.2)

/-- Parameter estimation error `θ̃_av[k]` of the average event-triggered system. -/
noncomputable def avgThetaTilde (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (avgState HStar K h σ α thetaTilde0 k).1
theorem avgThetaTilde_def (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgThetaTilde HStar K h σ α thetaTilde0 =
      fun k ↦ (avgState HStar K h σ α thetaTilde0 k).1 := rfl
theorem avgThetaTilde_apply (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgThetaTilde HStar K h σ α thetaTilde0 k =
      (avgState HStar K h σ α thetaTilde0 k).1 := rfl

/-- Gradient estimate `Ĝ_av[k]` of the average event-triggered system. -/
noncomputable def avgGradEst (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (avgState HStar K h σ α thetaTilde0 k).2.1
theorem avgGradEst_def (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgGradEst HStar K h σ α thetaTilde0 =
      fun k ↦ (avgState HStar K h σ α thetaTilde0 k).2.1 := rfl
theorem avgGradEst_apply (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgGradEst HStar K h σ α thetaTilde0 k =
      (avgState HStar K h σ α thetaTilde0 k).2.1 := rfl

/-- Held average gradient estimate `ζ_av[k] = Ĝ_av[k_{l(k)}]`. -/
noncomputable def avgHeldGrad (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (avgState HStar K h σ α thetaTilde0 k).2.2
theorem avgHeldGrad_def (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgHeldGrad HStar K h σ α thetaTilde0 =
      fun k ↦ (avgState HStar K h σ α thetaTilde0 k).2.2 := rfl
theorem avgHeldGrad_apply (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgHeldGrad HStar K h σ α thetaTilde0 k =
      (avgState HStar K h σ α thetaTilde0 k).2.2 := rfl

/-- Post-reset average measurement error `e_av[k] = ζ_av[k] - Ĝ_av[k]`. -/
noncomputable def avgError (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  avgHeldGrad HStar K h σ α thetaTilde0 k - avgGradEst HStar K h σ α thetaTilde0 k
theorem avgError_def (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgError HStar K h σ α thetaTilde0 = fun k ↦
      avgHeldGrad HStar K h σ α thetaTilde0 k - avgGradEst HStar K h σ α thetaTilde0 k := rfl
theorem avgError_apply (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgError HStar K h σ α thetaTilde0 k =
      avgHeldGrad HStar K h σ α thetaTilde0 k - avgGradEst HStar K h σ α thetaTilde0 k := rfl

/-- Average held feedback control input `u_av[k] = -K ζ_av[k]`. -/
noncomputable def avgControl (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  -Matrix.toEuclideanCLM (𝕜 := ℝ) K (avgHeldGrad HStar K h σ α thetaTilde0 k)
theorem avgControl_def (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgControl HStar K h σ α thetaTilde0 = fun k ↦
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K (avgHeldGrad HStar K h σ α thetaTilde0 k) := rfl
@[simp, grind =] theorem avgControl_apply (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgControl HStar K h σ α thetaTilde0 k =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K (avgHeldGrad HStar K h σ α thetaTilde0 k) := rfl

/-- Boolean indicator of whether the average event-triggering condition fires at step `k : ℕ`. -/
noncomputable def avgTriggered (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) : ℕ → Bool
  | 0 => true
  | k + 1 => by
    classical
    exact decide (Real.sqrt σ * ‖avgGradEst HStar K h σ α thetaTilde0 (k + 1)‖ -
      α * ‖avgHeldGrad HStar K h σ α thetaTilde0 k -
        avgGradEst HStar K h σ α thetaTilde0 (k + 1)‖ < 0)
@[simp, grind =] theorem avgTriggered_zero (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgTriggered HStar K h σ α thetaTilde0 0 = true := rfl
@[grind =] theorem avgTriggered_succ_iff (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgTriggered HStar K h σ α thetaTilde0 (k + 1) = true ↔
      Real.sqrt σ * ‖avgGradEst HStar K h σ α thetaTilde0 (k + 1)‖ -
        α * ‖avgHeldGrad HStar K h σ α thetaTilde0 k -
          avgGradEst HStar K h σ α thetaTilde0 (k + 1)‖ < 0 := by
  classical simp [avgTriggered]
theorem avgTriggered_succ_false_iff (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgTriggered HStar K h σ α thetaTilde0 (k + 1) = false ↔
      ¬ (Real.sqrt σ * ‖avgGradEst HStar K h σ α thetaTilde0 (k + 1)‖ -
        α * ‖avgHeldGrad HStar K h σ α thetaTilde0 k -
          avgGradEst HStar K h σ α thetaTilde0 (k + 1)‖ < 0) := by
  rw [Bool.eq_false_iff, ne_eq, avgTriggered_succ_iff]

@[simp, grind =] theorem avgThetaTilde_zero (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgThetaTilde HStar K h σ α thetaTilde0 0 = thetaTilde0 := rfl
@[simp, grind =] theorem avgThetaTilde_succ (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgThetaTilde HStar K h σ α thetaTilde0 (k + 1) =
      avgThetaTilde HStar K h σ α thetaTilde0 k -
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) K (avgHeldGrad HStar K h σ α thetaTilde0 k) := rfl
@[simp, grind =] theorem avgGradEst_zero (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgGradEst HStar K h σ α thetaTilde0 0 =
      Matrix.toEuclideanCLM (𝕜 := ℝ) HStar thetaTilde0 := rfl
@[simp, grind =] theorem avgGradEst_succ (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgGradEst HStar K h σ α thetaTilde0 (k + 1) =
      avgGradEst HStar K h σ α thetaTilde0 k -
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K)
          (avgHeldGrad HStar K h σ α thetaTilde0 k) := rfl
@[simp, grind =] theorem avgHeldGrad_zero (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgHeldGrad HStar K h σ α thetaTilde0 0 = avgGradEst HStar K h σ α thetaTilde0 0 := rfl
@[simp, grind =] theorem avgHeldGrad_succ (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgHeldGrad HStar K h σ α thetaTilde0 (k + 1) =
      if avgTriggered HStar K h σ α thetaTilde0 (k + 1) = true then
        avgGradEst HStar K h σ α thetaTilde0 (k + 1)
      else avgHeldGrad HStar K h σ α thetaTilde0 k := by
  classical
  change (avgState HStar K h σ α thetaTilde0 (k + 1)).2.2 = _
  simp only [avgState, avgTriggered_succ_iff]; rfl
theorem avgHeldGrad_succ_of_triggered (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : avgTriggered HStar K h σ α thetaTilde0 (k + 1) = true) :
    avgHeldGrad HStar K h σ α thetaTilde0 (k + 1) =
      avgGradEst HStar K h σ α thetaTilde0 (k + 1) := by simp [ht]
theorem avgHeldGrad_succ_of_not_triggered (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : avgTriggered HStar K h σ α thetaTilde0 (k + 1) = false) :
    avgHeldGrad HStar K h σ α thetaTilde0 (k + 1) =
      avgHeldGrad HStar K h σ α thetaTilde0 k := by simp [ht]
theorem avgHeldGrad_eq_of_triggered (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : avgTriggered HStar K h σ α thetaTilde0 k = true) :
    avgHeldGrad HStar K h σ α thetaTilde0 k = avgGradEst HStar K h σ α thetaTilde0 k := by
  cases k with | zero => simp | succ k => exact avgHeldGrad_succ_of_triggered _ _ _ _ _ _ ht
@[simp, grind =] theorem avgError_zero (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    avgError HStar K h σ α thetaTilde0 0 = 0 := by simp [avgError_apply]
theorem avgError_succ_of_triggered (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : avgTriggered HStar K h σ α thetaTilde0 (k + 1) = true) :
    avgError HStar K h σ α thetaTilde0 (k + 1) = 0 := by simp [avgError_apply, ht]
theorem avgError_succ_of_not_triggered (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : avgTriggered HStar K h σ α thetaTilde0 (k + 1) = false) :
    avgError HStar K h σ α thetaTilde0 (k + 1) =
      avgHeldGrad HStar K h σ α thetaTilde0 k -
        avgGradEst HStar K h σ α thetaTilde0 (k + 1) := by simp [avgError_apply, ht]

/-- Average gradient identity `Ĝ_av[k] = H* θ̃_av[k]` for all `k : ℕ`. -/
theorem avgGradEst_eq_H_mul_avgThetaTilde (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgGradEst HStar K h σ α thetaTilde0 k =
      Matrix.toEuclideanCLM (𝕜 := ℝ) HStar (avgThetaTilde HStar K h σ α thetaTilde0 k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [avgGradEst_succ, ih, avgThetaTilde_succ, map_sub, map_smul, map_mul, mul_apply_eq_comp]

/-- Average gradient closed-loop step `Ĝ_av[k + 1] = (I - h H* K) Ĝ_av[k] - h H* K e_av[k]`. -/
theorem avgGradEst_succ_eq_closedLoop (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgGradEst HStar K h σ α thetaTilde0 (k + 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (HStar * K))
          (avgGradEst HStar K h σ α thetaTilde0 k) -
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K)
          (avgError HStar K h σ α thetaTilde0 k) := by
  rw [avgGradEst_succ, avgError_apply]
  simp only [map_sub, map_one, map_smul, sub_apply, one_apply_eq_self, smul_apply, smul_sub]; abel

/-- Average parameter-error closed-loop step
`θ̃_av[k + 1] = (I - h K H*) θ̃_av[k] - h K e_av[k]`. -/
theorem avgThetaTilde_succ_eq_closedLoop (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgThetaTilde HStar K h σ α thetaTilde0 (k + 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - h • (K * HStar))
          (avgThetaTilde HStar K h σ α thetaTilde0 k) -
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) K
          (avgError HStar K h σ α thetaTilde0 k) := by
  rw [avgThetaTilde_succ, avgError_apply, avgGradEst_eq_H_mul_avgThetaTilde]
  simp only [map_sub, map_one, map_smul, map_mul, sub_apply, one_apply_eq_self, smul_apply,
    mul_apply_eq_comp, smul_sub]
  abel

/-- Average control decomposition `u_av[k] = -K Ĝ_av[k] - K e_av[k]`. -/
theorem avgControl_eq_sub_error (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    avgControl HStar K h σ α thetaTilde0 k =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) K (avgGradEst HStar K h σ α thetaTilde0 k) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) K (avgError HStar K h σ α thetaTilde0 k) :=
  controlInput_eq_sub_error K _ _

/-- Post-reset average event-triggering invariant `α ‖e_av[k]‖ ≤ √σ ‖Ĝ_av[k]‖`. -/
theorem norm_avgError_le (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    α * ‖avgError HStar K h σ α thetaTilde0 k‖ ≤
      Real.sqrt σ * ‖avgGradEst HStar K h σ α thetaTilde0 k‖ := by
  cases k with
  | zero =>
    rw [avgError_zero, norm_zero, mul_zero]; exact mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg _)
  | succ k =>
    cases htrig : avgTriggered HStar K h σ α thetaTilde0 (k + 1)
    · rw [avgError_succ_of_not_triggered _ _ _ _ _ _ htrig]
      rw [avgTriggered_succ_false_iff, not_lt, sub_nonneg] at htrig; exact htrig
    · rw [avgError_succ_of_triggered _ _ _ _ _ _ htrig, norm_zero, mul_zero]
      exact mul_nonneg (Real.sqrt_nonneg σ) (norm_nonneg _)

/-- Average norm bound `‖e_av[k]‖ ≤ (√σ / α) ‖Ĝ_av[k]‖` when `0 < α`. -/
theorem norm_avgError_le_div (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ : ℝ) {α : ℝ}
    (hα : 0 < α) (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖avgError HStar K h σ α thetaTilde0 k‖ ≤
      (Real.sqrt σ / α) * ‖avgGradEst HStar K h σ α thetaTilde0 k‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm]; exact norm_avgError_le _ _ _ _ _ _ _

/-- Inter-event error recursion `e_av[k + 1] = e_av[k] + h H* K ζ_av[k]` when no trigger fires
at `k + 1`. -/
theorem avgError_succ_eq_held (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (ht : avgTriggered HStar K h σ α thetaTilde0 (k + 1) = false) :
    avgError HStar K h σ α thetaTilde0 (k + 1) =
      avgError HStar K h σ α thetaTilde0 k +
        h • Matrix.toEuclideanCLM (𝕜 := ℝ) (HStar * K)
          (avgHeldGrad HStar K h σ α thetaTilde0 k) := by
  rw [avgError_succ_of_not_triggered _ _ _ _ _ _ ht, avgError_apply, avgGradEst_succ]; abel

/-- Inter-event closed form `Ĝ_av[k_l + j] = (I - j h H* K) Ĝ_av[k_l]` whenever `avgHeldGrad`
stays equal to `Ĝ_av[k_l]` on `[k_l, k_l + j)`. -/
theorem avgGradEst_interEvent_eq (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l j : ℕ}
    (hheld : ∀ r < j, avgHeldGrad HStar K h σ α thetaTilde0 (k_l + r) =
      avgGradEst HStar K h σ α thetaTilde0 k_l) :
    avgGradEst HStar K h σ α thetaTilde0 (k_l + j) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - (j : ℝ) • h • (HStar * K))
        (avgGradEst HStar K h σ α thetaTilde0 k_l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (fun r hr ↦ hheld r (Nat.lt_succ_of_lt hr))
    rw [← add_assoc, avgGradEst_succ, hprev, hheld j (Nat.lt_succ_self j)]
    simp only [map_sub, map_one, map_smul, sub_apply, one_apply_eq_self, smul_apply,
      Nat.cast_add, Nat.cast_one]
    module

/-- Inter-event closed form `e_av[k_l + j] = j h H* K Ĝ_av[k_l]` whenever `avgHeldGrad` stays
equal to `Ĝ_av[k_l]` on `[k_l, k_l + j]`. -/
theorem avgError_interEvent_eq (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l j : ℕ}
    (hheld : ∀ r ≤ j, avgHeldGrad HStar K h σ α thetaTilde0 (k_l + r) =
      avgGradEst HStar K h σ α thetaTilde0 k_l) :
    avgError HStar K h σ α thetaTilde0 (k_l + j) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((j : ℝ) • h • (HStar * K))
        (avgGradEst HStar K h σ α thetaTilde0 k_l) := by
  have hg := avgGradEst_interEvent_eq HStar K h σ α thetaTilde0
    (fun r hr ↦ hheld r (Nat.le_of_lt hr))
  rw [avgError_apply, hheld j le_rfl, hg]
  simp only [map_sub, map_one, map_smul, sub_apply, one_apply_eq_self, smul_apply]; abel

/-- Candidate future average triggering steps strictly after `k_l`. -/
def avgTriggerSet (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k_l : ℕ) : Set ℕ :=
  {k : ℕ | k_l < k ∧
    Real.sqrt σ * ‖avgGradEst HStar K h σ α thetaTilde0 k‖ -
      α * ‖avgGradEst HStar K h σ α thetaTilde0 k_l -
        avgGradEst HStar K h σ α thetaTilde0 k‖ < 0}

/-- Next triggering instant `k_{l + 1}` strictly after `k_l` for the average system. -/
noncomputable def avgNextTrigger? (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) (k_l : ℕ) : Option ℕ := by
  classical
  exact if hne : ∃ k : ℕ, k_l < k ∧
      avgTriggered HStar K h σ α thetaTilde0 k = true then
    some (Nat.find hne)
  else none

/-- On `[k_l, m)` with `avgHeldGrad k_l = Ĝ_av[k_l]` and no average trigger in `(k_l, m)`,
`avgHeldGrad` stays equal to `Ĝ_av[k_l]`. -/
theorem avgHeldGrad_eq_of_noTrigger (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l m : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hno : ∀ j, k_l < j → j < m → avgTriggered HStar K h σ α thetaTilde0 j = false) :
    ∀ k, k_l ≤ k → k < m →
      avgHeldGrad HStar K h σ α thetaTilde0 k = avgGradEst HStar K h σ α thetaTilde0 k_l :=
  held_eq_of_noTrigger_aux _ _ _
    (fun _ ht ↦ avgHeldGrad_succ_of_not_triggered HStar K h σ α thetaTilde0 ht) hkl hno

/-- Inter-event closed form for `Ĝ_av[k_l + j]` when no trigger fires on `(k_l, k_l + j)`. -/
theorem avgGradEst_interEvent_eq_of_noTrigger (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l j : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hno : ∀ i, 0 < i → i < j →
      avgTriggered HStar K h σ α thetaTilde0 (k_l + i) = false) :
    avgGradEst HStar K h σ α thetaTilde0 (k_l + j) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - (j : ℝ) • h • (HStar * K))
        (avgGradEst HStar K h σ α thetaTilde0 k_l) :=
  avgGradEst_interEvent_eq HStar K h σ α thetaTilde0 fun r hr ↦
    avgHeldGrad_eq_of_noTrigger HStar K h σ α thetaTilde0 (m := k_l + j) hkl (fun s hs1 hs2 ↦ by
      have hs := hno (s - k_l) (by omega) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at hs) (k_l + r) (Nat.le_add_right k_l r) (by omega)

/-- Inter-event closed form for `e_av[k_l + j]` when no trigger fires on `(k_l, k_l + j]`. -/
theorem avgError_interEvent_eq_of_noTrigger (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l j : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hno : ∀ i, 0 < i → i ≤ j →
      avgTriggered HStar K h σ α thetaTilde0 (k_l + i) = false) :
    avgError HStar K h σ α thetaTilde0 (k_l + j) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((j : ℝ) • h • (HStar * K))
        (avgGradEst HStar K h σ α thetaTilde0 k_l) :=
  avgError_interEvent_eq HStar K h σ α thetaTilde0 fun r hr ↦
    avgHeldGrad_eq_of_noTrigger HStar K h σ α thetaTilde0 (m := k_l + j + 1) hkl
      (fun s hs1 hs2 ↦ by
        have hs := hno (s - k_l) (by omega) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at hs)
      (k_l + r) (Nat.le_add_right k_l r) (by omega)

theorem avgNextTrigger?_some_spec (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l kNext : ℕ}
    (hs : avgNextTrigger? HStar K h σ α thetaTilde0 k_l = some kNext) :
    k_l < kNext ∧ avgTriggered HStar K h σ α thetaTilde0 kNext = true ∧
      ∀ j, k_l < j → j < kNext → avgTriggered HStar K h σ α thetaTilde0 j = false := by
  classical
  dsimp only [avgNextTrigger?] at hs; split_ifs at hs with hne
  · obtain rfl := Option.some.inj hs; have hsp := Nat.find_spec hne
    refine ⟨hsp.1, hsp.2, fun j h1 h2 ↦ ?_⟩; rw [Bool.eq_false_iff, ne_eq]
    exact fun ht ↦ Nat.find_min hne h2 ⟨h1, ht⟩

/-- Infimum (`sInf`) characterization of `avgNextTrigger?` matching `eq:k_next_event_av`. -/
theorem avgNextTrigger?_eq_some_sInf (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hne : (avgTriggerSet HStar K h σ α thetaTilde0 k_l).Nonempty) :
    let m := sInf (avgTriggerSet HStar K h σ α thetaTilde0 k_l)
    avgNextTrigger? HStar K h σ α thetaTilde0 k_l = some m ∧
      k_l < m ∧ avgTriggered HStar K h σ α thetaTilde0 m = true ∧
      (∀ j, k_l < j → j < m → avgTriggered HStar K h σ α thetaTilde0 j = false) ∧
      (∀ k, k_l ≤ k → k < m →
        avgHeldGrad HStar K h σ α thetaTilde0 k =
          avgGradEst HStar K h σ α thetaTilde0 k_l) := by
  classical rw [Nat.sInf_def hne]
  exact nextTrigger_find_aux _ _ _ σ α
    (avgTriggered_succ_iff HStar K h σ α thetaTilde0)
    (fun k ht ↦ avgHeldGrad_succ_of_not_triggered HStar K h σ α thetaTilde0 ht) hkl hne

/-- `Nat.find` characterization of `avgNextTrigger?` when `avgTriggerSet` is nonempty. -/
theorem avgNextTrigger?_eq_some_find (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l)
    (hne : ∃ k : ℕ, k ∈ avgTriggerSet HStar K h σ α thetaTilde0 k_l) :
    let m := @Nat.find (fun k ↦ k ∈ avgTriggerSet HStar K h σ α thetaTilde0 k_l)
      (Classical.decPred _) hne
    avgNextTrigger? HStar K h σ α thetaTilde0 k_l = some m ∧
      k_l < m ∧ avgTriggered HStar K h σ α thetaTilde0 m = true ∧
      (∀ j, k_l < j → j < m → avgTriggered HStar K h σ α thetaTilde0 j = false) ∧
      (∀ k, k_l ≤ k → k < m →
        avgHeldGrad HStar K h σ α thetaTilde0 k =
          avgGradEst HStar K h σ α thetaTilde0 k_l) := by
  simpa only [← Nat.sInf_def hne] using
    avgNextTrigger?_eq_some_sInf HStar K h σ α thetaTilde0 hkl hne

theorem avgNextTrigger?_eq_none_iff (HStar K : Matrix (Fin n) (Fin n) ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) {k_l : ℕ}
    (hkl : avgHeldGrad HStar K h σ α thetaTilde0 k_l =
      avgGradEst HStar K h σ α thetaTilde0 k_l) :
    avgNextTrigger? HStar K h σ α thetaTilde0 k_l = none ↔
      ¬ (∃ k : ℕ, k ∈ avgTriggerSet HStar K h σ α thetaTilde0 k_l) :=
  nextTrigger_none_iff_aux _ _ _ σ α
    (avgTriggered_succ_iff HStar K h σ α thetaTilde0)
    (fun _ ht ↦ avgHeldGrad_succ_of_not_triggered HStar K h σ α thetaTilde0 ht) hkl

end AverageEventTriggeredSystem

/-! ### Non-vacuity concrete witnesses (Section V parameters) -/

section NonVacuityWitnesses

private noncomputable def secVHStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
private noncomputable def secVK : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
private noncomputable def secVTheta0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 1]

private lemma trigger_of_lt_sq {σ α : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    {g e : EuclideanSpace ℝ (Fin 2)} (hlt : σ * ‖g‖ ^ 2 < α ^ 2 * ‖e‖ ^ 2) :
    Real.sqrt σ * ‖g‖ - α * ‖e‖ < 0 := by
  have hsq : (Real.sqrt σ * ‖g‖) ^ 2 < (α * ‖e‖) ^ 2 := by
    calc (Real.sqrt σ * ‖g‖) ^ 2 = σ * ‖g‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hσ]
      _ < α ^ 2 * ‖e‖ ^ 2 := hlt
      _ = (α * ‖e‖) ^ 2 := by ring
  have hlt' := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg hα (norm_nonneg _))).mp hsq
  linarith

private lemma not_trigger_of_sq_le {σ α : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α)
    {g e : EuclideanSpace ℝ (Fin 2)} (hle : α ^ 2 * ‖e‖ ^ 2 ≤ σ * ‖g‖ ^ 2) :
    ¬ (Real.sqrt σ * ‖g‖ - α * ‖e‖ < 0) := by
  have hsq : (α * ‖e‖) ^ 2 ≤ (Real.sqrt σ * ‖g‖) ^ 2 := by
    calc (α * ‖e‖) ^ 2 = α ^ 2 * ‖e‖ ^ 2 := by ring
      _ ≤ σ * ‖g‖ ^ 2 := hle
      _ = (Real.sqrt σ * ‖g‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hσ]
  have hle' := (sq_le_sq₀ (mul_nonneg hα (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  linarith

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma toEuclideanCLM_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v =
      WithLp.toLp 2 ![A 0 0 * v 0 + A 0 1 * v 1, A 1 0 * v 0 + A 1 1 * v 1] := by
  ext i
  have h := congr_fun (Matrix.ofLp_toEuclideanCLM A v) i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h ⊢

private lemma sectionV_avg_step0 :
    avgGradEst secVHStar secVK 0.18 0.8 1.70 secVTheta0 0 = WithLp.toLp 2 ![80, 35] := by
  rw [avgGradEst_zero, toEuclideanCLM_fin2]
  ext i; fin_cases i <;> simp [secVHStar, secVTheta0] <;> norm_num

private lemma sectionV_avg_step1 :
    avgGradEst secVHStar secVK 0.18 0.8 1.70 secVTheta0 1 = WithLp.toLp 2 ![-1.45, 7.1] := by
  rw [avgGradEst_succ, avgHeldGrad_zero, sectionV_avg_step0, toEuclideanCLM_fin2]
  ext i; fin_cases i <;> simp [secVHStar, secVK] <;> norm_num

/-- Non-vacuity check on the Section V system: `Ĝ_av[0] ≠ 0`. -/
theorem sectionV_avgGradEst_zero_ne_zero :
    avgGradEst !![(100 : ℝ), 30; 30, 20] ((0.05 : ℝ) • 1) 0.18 0.8 1.70
      (WithLp.toLp 2 ![0.5, 1]) 0 ≠ 0 := by
  change avgGradEst secVHStar secVK 0.18 0.8 1.70 secVTheta0 0 ≠ 0
  rw [sectionV_avg_step0]; intro h0
  have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num at hval

/-- On the exact Section V parameter choice (`h = 0.18`, `θ̃₀ = [0.5, 1]ᵀ`), the fast mode
`λ₁ = 110` satisfies `0.18 · 0.05 · 110 = 0.99`, so the average event condition fires at `k = 1`. -/
theorem sectionV_avgTriggered_one :
    avgTriggered !![(100 : ℝ), 30; 30, 20] ((0.05 : ℝ) • 1) 0.18 0.8 1.70
      (WithLp.toLp 2 ![0.5, 1]) 1 = true := by
  change avgTriggered secVHStar secVK 0.18 0.8 1.70 secVTheta0 1 = true
  rw [avgTriggered_succ_iff, avgHeldGrad_zero, sectionV_avg_step0, sectionV_avg_step1]
  refine trigger_of_lt_sq (by norm_num) (by norm_num) ?_
  rw [norm_sq_fin2, norm_sq_fin2]; norm_num

private lemma sectionV_avg_step2 :
    avgGradEst secVHStar secVK 0.18 0.8 1.70 secVTheta0 2 = WithLp.toLp 2 ![-2.062, 6.2135] := by
  have h1 : avgHeldGrad secVHStar secVK 0.18 0.8 1.70 secVTheta0 1 =
      WithLp.toLp 2 ![-1.45, 7.1] := by
    rw [avgHeldGrad_succ_of_triggered secVHStar secVK 0.18 0.8 1.70 secVTheta0
      sectionV_avgTriggered_one, sectionV_avg_step1]
  rw [avgGradEst_succ, sectionV_avg_step1, h1, toEuclideanCLM_fin2]
  ext i; fin_cases i <;> simp [secVHStar, secVK] <;> norm_num

/-- On the exact Section V system, no average trigger fires at `k = 2`. -/
theorem sectionV_avgTriggered_two_false :
    avgTriggered !![(100 : ℝ), 30; 30, 20] ((0.05 : ℝ) • 1) 0.18 0.8 1.70
      (WithLp.toLp 2 ![0.5, 1]) 2 = false := by
  change avgTriggered secVHStar secVK 0.18 0.8 1.70 secVTheta0 2 = false
  have h1 : avgHeldGrad secVHStar secVK 0.18 0.8 1.70 secVTheta0 1 =
      WithLp.toLp 2 ![-1.45, 7.1] := by
    rw [avgHeldGrad_succ_of_triggered secVHStar secVK 0.18 0.8 1.70 secVTheta0
      sectionV_avgTriggered_one, sectionV_avg_step1]
  rw [avgTriggered_succ_false_iff, h1, sectionV_avg_step2]
  refine not_trigger_of_sq_le (by norm_num) (by norm_num) ?_
  rw [norm_sq_fin2, norm_sq_fin2]; norm_num

private lemma sectionV_avg_step3 :
    avgGradEst secVHStar secVK 0.18 0.8 1.70 secVTheta0 3 = WithLp.toLp 2 ![-2.674, 5.327] := by
  have h1 : avgHeldGrad secVHStar secVK 0.18 0.8 1.70 secVTheta0 1 =
      WithLp.toLp 2 ![-1.45, 7.1] := by
    rw [avgHeldGrad_succ_of_triggered secVHStar secVK 0.18 0.8 1.70 secVTheta0
      sectionV_avgTriggered_one, sectionV_avg_step1]
  have h2 : avgHeldGrad secVHStar secVK 0.18 0.8 1.70 secVTheta0 2 =
      WithLp.toLp 2 ![-1.45, 7.1] := by
    rw [avgHeldGrad_succ_of_not_triggered secVHStar secVK 0.18 0.8 1.70 secVTheta0
      sectionV_avgTriggered_two_false, h1]
  rw [avgGradEst_succ, sectionV_avg_step2, h2, toEuclideanCLM_fin2]
  ext i; fin_cases i <;> simp [secVHStar, secVK] <;> norm_num

/-- On the exact Section V system, no average trigger fires at `k = 3` either (yielding a
multi-step held window starting at `k₁ = 1`). -/
theorem sectionV_avgTriggered_three_false :
    avgTriggered !![(100 : ℝ), 30; 30, 20] ((0.05 : ℝ) • 1) 0.18 0.8 1.70
      (WithLp.toLp 2 ![0.5, 1]) 3 = false := by
  change avgTriggered secVHStar secVK 0.18 0.8 1.70 secVTheta0 3 = false
  have h1 : avgHeldGrad secVHStar secVK 0.18 0.8 1.70 secVTheta0 1 =
      WithLp.toLp 2 ![-1.45, 7.1] := by
    rw [avgHeldGrad_succ_of_triggered secVHStar secVK 0.18 0.8 1.70 secVTheta0
      sectionV_avgTriggered_one, sectionV_avg_step1]
  rw [avgTriggered_succ_false_iff,
    avgHeldGrad_succ_of_not_triggered secVHStar secVK 0.18 0.8 1.70 secVTheta0
      sectionV_avgTriggered_two_false,
    h1, sectionV_avg_step3]
  refine not_trigger_of_sq_le (by norm_num) (by norm_num) ?_
  rw [norm_sq_fin2, norm_sq_fin2]; norm_num

/-- With the Section V matrix/gains and smaller step size `h = 0.01`, `Ĝ_av[0] ≠ 0` and no
trigger fires at `k = 1`, verifying non-consecutive triggering in the small-`h` regime. -/
theorem sectionV_smallStep_avgTriggered_one_false :
    avgGradEst !![(100 : ℝ), 30; 30, 20] ((0.05 : ℝ) • 1) 0.01 0.8 1.70
      (WithLp.toLp 2 ![0.5, 1]) 0 ≠ 0 ∧
      avgTriggered !![(100 : ℝ), 30; 30, 20] ((0.05 : ℝ) • 1) 0.01 0.8 1.70
        (WithLp.toLp 2 ![0.5, 1]) 1 = false := by
  change avgGradEst secVHStar secVK 0.01 0.8 1.70 secVTheta0 0 ≠ 0 ∧
    avgTriggered secVHStar secVK 0.01 0.8 1.70 secVTheta0 1 = false
  have h0 : avgGradEst secVHStar secVK 0.01 0.8 1.70 secVTheta0 0 =
      WithLp.toLp 2 ![80, 35] := by
    rw [avgGradEst_zero, toEuclideanCLM_fin2]
    ext i; fin_cases i <;> simp [secVHStar, secVTheta0] <;> norm_num
  have h1 : avgGradEst secVHStar secVK 0.01 0.8 1.70 secVTheta0 1 =
      WithLp.toLp 2 ![75.475, 33.45] := by
    rw [avgGradEst_succ, avgHeldGrad_zero, h0, toEuclideanCLM_fin2]
    ext i; fin_cases i <;> simp [secVHStar, secVK] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [h0]; intro hzero
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero; norm_num at hval
  · rw [avgTriggered_succ_false_iff, avgHeldGrad_zero, h0, h1]
    refine not_trigger_of_sq_le (by norm_num) (by norm_num) ?_
    rw [norm_sq_fin2, norm_sq_fin2]; norm_num

/-- Non-vacuity witness on the actual Section V closed-loop `etState` parameters: `H*` is
symmetric, `a` is coordinatewise nonzero, `h ≠ 0`, and `etGradEst ... 1 ≠ 0`. -/
theorem sectionV_etState_witness :
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let a : Fin 2 → ℝ := ![0.1, 0.1]
    HStar.IsSymm ∧ (∀ i, a i ≠ 0) ∧ (0.18 : ℝ) ≠ 0 ∧
      etGradEst 100 HStar ((0.05 : ℝ) • 1) (WithLp.toLp 2 ![2, 4]) a ![7, 5] 0.18 0.8 1.70
        (WithLp.toLp 2 ![0.5, 1]) 1 ≠ 0 := by
  change secVHStar.IsSymm ∧ (∀ i : Fin 2, (![(0.1 : ℝ), 0.1] : Fin 2 → ℝ) i ≠ 0) ∧
    (0.18 : ℝ) ≠ 0 ∧ etGradEst 100 secVHStar secVK (WithLp.toLp 2 ![2, 4]) ![0.1, 0.1] ![7, 5]
      0.18 0.8 1.70 secVTheta0 1 ≠ 0
  have hsymm : secVHStar.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [secVHStar]
  have ha : ∀ i : Fin 2, (![(0.1 : ℝ), 0.1] : Fin 2 → ℝ) i ≠ 0 := by
    intro i; fin_cases i <;> norm_num
  refine ⟨hsymm, ha, by norm_num, ?_⟩; intro h0
  have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp only [etGradEst_apply, gradEst_apply, quadMap_apply, PiLp.zero_apply,
    Nat.cast_one] at hcomp
  set x := WithLp.toLp 2 (![2, 4] : Fin 2 → ℝ) +
    etThetaTilde 100 secVHStar secVK (WithLp.toLp 2 ![2, 4]) ![0.1, 0.1] ![7, 5] 0.18 0.8 1.70
      secVTheta0 1 + ditherVec ![0.1, 0.1] ![7, 5] 0.18 1 - WithLp.toLp 2 ![2, 4]
  have hq : 0 ≤ WithLp.ofLp x ⬝ᵥ secVHStar *ᵥ WithLp.ofLp x := by
    have hsq : WithLp.ofLp x ⬝ᵥ secVHStar *ᵥ WithLp.ofLp x =
        (10 * WithLp.ofLp x 0 + 3 * WithLp.ofLp x 1) ^ 2 + 11 * WithLp.ofLp x 1 ^ 2 := by
      rw [dotProduct, Fin.sum_univ_two]
      change WithLp.ofLp x 0 * (secVHStar 0 ⬝ᵥ WithLp.ofLp x) +
        WithLp.ofLp x 1 * (secVHStar 1 ⬝ᵥ WithLp.ofLp x) = _
      rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
      norm_num [secVHStar]
      ring
    rw [hsq]; positivity
  have hsin : 0 < Real.sin ((![(7 : ℝ), 5] : Fin 2 → ℝ) 0 * 0.18 * ((1 : ℕ) : ℤ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by norm_num) ?_
    have hpi := Real.two_le_pi; norm_num at *; linarith
  have hy : 0 < (100 : ℝ) + (1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ secVHStar *ᵥ WithLp.ofLp x) := by
    linarith
  have hpos : 0 < ((100 : ℝ) + (1 / 2 : ℝ) * (WithLp.ofLp x ⬝ᵥ secVHStar *ᵥ WithLp.ofLp x)) *
      (2 * Real.sin ((![(7 : ℝ), 5] : Fin 2 → ℝ) 0 * 0.18 * ((1 : ℕ) : ℤ)) /
        (![(0.1 : ℝ), 0.1] : Fin 2 → ℝ) 0) :=
    mul_pos hy (div_pos (mul_pos (by norm_num) hsin) (by norm_num))
  exact hpos.ne' hcomp

end NonVacuityWitnesses

end Papers.arxiv_2607_25223
