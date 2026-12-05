module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06565.Environment

/-!
# Pathwise Jump-Diffusion Recursion and Shift Identities

This module defines the deterministic pathwise jump-diffusion trajectory `capitalPath` and its
underlying clock recursion (`clockRec`, `stepRec`, `stepIdx`, `thetaPath`,
`stochasticAssetFactorPath`), together with shift-invariance and monotonicity identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open Filter Set ProbabilityTheory
open scoped NNReal Topology

/-! ### Pathwise Recursive Jump-Diffusion Construction -/

/-- One-step update of `(regime, time)` clocks at event index `n`. -/
def clockNext {E : Type*} (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ)
    (st : E × ℝ≥0) : E × ℝ≥0 :=
  (match marks n st.1 with | Sum.inl j => j | Sum.inr _ => st.1,
    st.2 + (waits n st.1).toNNReal)

/-- Definitional equation for `clockNext`. -/
theorem clockNext_def {E : Type*} (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ)
    (st : E × ℝ≥0) :
    clockNext waits marks n st =
      (match marks n st.1 with | Sum.inl j => j | Sum.inr _ => st.1,
        st.2 + (waits n st.1).toNNReal) := by rfl

/-- Recursive `(regime, arrivalTime)` state after `n` events starting at regime `i`. -/
def clockRec {E : Type*} (i : E) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ)
    (n : ℕ) : E × ℝ≥0 := Nat.rec (i, 0) (clockNext waits marks) n

/-- Base case of `clockRec` at step `0`. -/
theorem clockRec_zero {E : Type*} (i : E) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) :
    clockRec i waits marks 0 = (i, 0) := by rfl

/-- Inductive step of `clockRec` at step `n + 1`. -/
theorem clockRec_succ {E : Type*} (i : E) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ)
    (n : ℕ) :
    clockRec i waits marks (n + 1) = clockNext waits marks n (clockRec i waits marks n) := by rfl

section PathwiseProcess

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- One-step state transition for `(regime, time, assetFactor, capital)` at event `n`. -/
def stepNext (env : RegimeEnv E) (w : ℝ≥0 → ℝ) (waits : ℕ → E → ℝ)
    (marks : ℕ → E → Sum E ℝ) (n : ℕ) (st : E × ℝ≥0 × ℝ × ℝ) : E × ℝ≥0 × ℝ × ℝ :=
  let i := st.1; let τ := st.2.1; let e := st.2.2.1; let u := st.2.2.2
  let δ := (waits n i).toNNReal; let wn := shiftW τ w
  let y := affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u wn δ
  (match marks n i with | Sum.inl j => j | Sum.inr _ => i, τ + δ,
    e * affineExpFactorPath (env.a i) (env.sigma i) wn δ,
    match marks n i with | Sum.inl _ => y | Sum.inr z => y + z)

/-- Definitional equation for `stepNext`. -/
theorem stepNext_def (env : RegimeEnv E) (w : ℝ≥0 → ℝ) (waits : ℕ → E → ℝ)
    (marks : ℕ → E → Sum E ℝ) (n : ℕ) (st : E × ℝ≥0 × ℝ × ℝ) :
    stepNext env w waits marks n st =
      let i := st.1; let τ := st.2.1; let e := st.2.2.1; let u := st.2.2.2
      let δ := (waits n i).toNNReal; let wn := shiftW τ w
      let y := affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u wn δ
      (match marks n i with | Sum.inl j => j | Sum.inr _ => i, τ + δ,
        e * affineExpFactorPath (env.a i) (env.sigma i) wn δ,
        match marks n i with | Sum.inl _ => y | Sum.inr z => y + z) := by rfl

/-- Recursive state `(regime, arrivalTime, assetFactor, capital)` right after `n` events. -/
def stepRec (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ) : E × ℝ≥0 × ℝ × ℝ :=
  Nat.rec (i, 0, 1, u) (stepNext env w waits marks) n

/-- Base case of `stepRec` at step `0`. -/
theorem stepRec_zero (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) :
    stepRec env i u w waits marks 0 = (i, 0, 1, u) := by rfl

/-- Inductive step of `stepRec` at step `n + 1`. -/
theorem stepRec_succ (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ) :
    stepRec env i u w waits marks (n + 1) =
      stepNext env w waits marks n (stepRec env i u w waits marks n) := by rfl

/-- Agreement between `(regime, arrivalTime)` projections of `stepRec` and `clockRec`. -/
theorem stepRec_fst_snd_eq_clockRec (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ) :
    ((stepRec env i u w waits marks n).1, (stepRec env i u w waits marks n).2.1) =
      clockRec i waits marks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stepRec_succ, clockRec_succ]
    have h1 := congrArg Prod.fst ih; have h2 := congrArg Prod.snd ih
    dsimp only [stepNext, clockNext] at h1 h2 ⊢; rw [h1, h2]

/-- Monotonicity of event arrival times along `stepRec`. -/
theorem stepRec_mono_time (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) :
    Monotone (fun n ↦ (stepRec env i u w waits marks n).2.1) :=
  monotone_nat_of_le_succ fun n ↦ by rw [stepRec_succ]; exact le_self_add

/-- Congruence of `stepRec` when step-0 waits/marks agree at the initial regime `i` and steps
`k + 1` agree everywhere. -/
theorem stepRec_congr_zero_coord (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    {waits waits' : ℕ → E → ℝ} {marks marks' : ℕ → E → Sum E ℝ}
    (hw0 : waits 0 i = waits' 0 i) (hm0 : marks 0 i = marks' 0 i)
    (hw_succ : ∀ k, waits (k + 1) = waits' (k + 1))
    (hm_succ : ∀ k, marks (k + 1) = marks' (k + 1)) (n : ℕ) :
    stepRec env i u w waits marks n = stepRec env i u w waits' marks' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stepRec_succ, stepRec_succ, ih]
    cases n with
    | zero => simp [stepRec_zero, stepNext, hw0, hm0]
    | succ m => simp [stepNext, hw_succ m, hm_succ m]

/-- Affine dependence of `stepRec` on initial capital `u`. -/
theorem stepRec_sub (env : RegimeEnv E) (i : E) (u' u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ) :
    (stepRec env i u' w waits marks n).1 = (stepRec env i u w waits marks n).1 ∧
    (stepRec env i u' w waits marks n).2.1 = (stepRec env i u w waits marks n).2.1 ∧
    (stepRec env i u' w waits marks n).2.2.1 = (stepRec env i u w waits marks n).2.2.1 ∧
    (stepRec env i u' w waits marks n).2.2.2 - (stepRec env i u w waits marks n).2.2.2 =
      (u' - u) * (stepRec env i u w waits marks n).2.2.1 := by
  induction n with
  | zero => simp [stepRec_zero]
  | succ n ih =>
    rcases ih with ⟨hi, hτ, he, hu⟩
    rw [stepRec_succ, stepRec_succ]; simp only [stepNext, hi, hτ, he, true_and]
    have hy : affineDiffusionPath (env.a (stepRec env i u w waits marks n).1)
        (env.c (stepRec env i u w waits marks n).1)
        (env.sigma (stepRec env i u w waits marks n).1)
        (stepRec env i u' w waits marks n).2.2.2
        (shiftW (stepRec env i u w waits marks n).2.1 w)
        ((waits n (stepRec env i u w waits marks n).1).toNNReal) -
      affineDiffusionPath (env.a (stepRec env i u w waits marks n).1)
        (env.c (stepRec env i u w waits marks n).1)
        (env.sigma (stepRec env i u w waits marks n).1)
        (stepRec env i u w waits marks n).2.2.2
        (shiftW (stepRec env i u w waits marks n).2.1 w)
        ((waits n (stepRec env i u w waits marks n).1).toNNReal) =
      (u' - u) * ((stepRec env i u w waits marks n).2.2.1 *
        affineExpFactorPath (env.a (stepRec env i u w waits marks n).1)
          (env.sigma (stepRec env i u w waits marks n).1)
          (shiftW (stepRec env i u w waits marks n).2.1 w)
          ((waits n (stepRec env i u w waits marks n).1).toNNReal)) := by
      rw [affineDiffusionPath_sub, hu]; ring
    cases marks n (stepRec env i u w waits marks n).1 <;> simpa using hy

/-- First-event shift relation for `stepRec`. -/
theorem stepRec_succ_shift (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (n : ℕ) :
    let st₁ := stepRec env i u w waits marks 1
    let st := stepRec env i u w waits marks (n + 1)
    let st' := stepRec env st₁.1 st₁.2.2.2 (shiftW st₁.2.1 w)
      (fun k ↦ waits (k + 1)) (fun k ↦ marks (k + 1)) n
    st.1 = st'.1 ∧ st.2.1 = st₁.2.1 + st'.2.1 ∧ st.2.2.1 = st₁.2.2.1 * st'.2.2.1 ∧
      st.2.2.2 = st'.2.2.2 := by
  induction n with
  | zero => simp [stepRec_zero]
  | succ n ih =>
    dsimp only at ih ⊢; rcases ih with ⟨hi, hτ, he, hu⟩
    rw [stepRec_succ env i u w waits marks (n + 1),
      stepRec_succ env _ _ (shiftW (stepRec env i u w waits marks 1).2.1 w)
        (fun k ↦ waits (k + 1)) (fun k ↦ marks (k + 1)) n]
    dsimp only [stepNext]
    rw [hi, hτ, he, hu, ← shiftW_add]
    exact ⟨rfl, add_assoc _ _ _, mul_assoc _ _ _, rfl⟩

private lemma toNNReal_sub_of_le_toNNReal {x : ℝ} {t₀ : ℝ≥0} (ht₀ : t₀ ≤ x.toNNReal) :
    (x - (t₀ : ℝ)).toNNReal = x.toNNReal - t₀ := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ t₀) with rfl | ht₀_pos
  · simp
  · have hpos := Real.lt_toNNReal_iff_coe_lt.mp (lt_of_lt_of_le ht₀_pos ht₀)
    have hle : (t₀ : ℝ) ≤ x := by
      simpa [Real.coe_toNNReal _ hpos.le] using NNReal.coe_le_coe.mpr ht₀
    ext; rw [Real.coe_toNNReal _ (sub_nonneg.mpr hle), NNReal.coe_sub ht₀,
      Real.coe_toNNReal _ hpos.le]

private lemma stepRec_unit_shift (env : RegimeEnv E) (i : E) (u : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ)
    {t₀ : ℝ≥0} (ht₀ : t₀ ≤ (waits 0 i).toNNReal) (n : ℕ) :
    let u₀' := affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u w t₀
    let e₀' := affineExpFactorPath (env.a i) (env.sigma i) w t₀
    let waits' : ℕ → E → ℝ := fun k j ↦ if k = 0 ∧ j = i then waits 0 i - (t₀ : ℝ) else waits k j
    let st := stepRec env i u w waits marks (n + 1)
    let st' := stepRec env i u₀' (shiftW t₀ w) waits' marks (n + 1)
    st.1 = st'.1 ∧ st.2.1 = t₀ + st'.2.1 ∧ st.2.2.1 = e₀' * st'.2.2.1 ∧ st.2.2.2 = st'.2.2.2 := by
  induction n with
  | zero =>
    dsimp only
    have hδ' := toNNReal_sub_of_le_toNNReal ht₀
    have hadd_t := add_tsub_cancel_of_le ht₀
    rw [stepRec_succ, stepRec_succ, stepRec_zero, stepRec_zero]; dsimp only [stepNext]
    simp only [true_and, ↓reduceIte, hδ', shiftW_zero_left (by simp : shiftW t₀ w 0 = 0),
      shiftW_zero_left hw0, zero_add, one_mul]
    have he_eq := affineExpFactorPath_add_shift (env.a i) (env.sigma i) w t₀
      ((waits 0 i).toNNReal - t₀)
    have hy_eq := affineDiffusionPath_add_shift (env.a i) (env.c i) (env.sigma i) u hw t₀
      ((waits 0 i).toNNReal - t₀)
    rw [hadd_t] at he_eq hy_eq; rw [he_eq, hy_eq, hadd_t]
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢; rcases ih with ⟨hi, hτ, he, hu⟩
    rw [stepRec_succ env i u w waits marks (n + 1),
      stepRec_succ env i _ (shiftW t₀ w) _ marks (n + 1)]
    dsimp only [stepNext]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Nat.succ_ne_zero n))]
    rw [hi, hτ, he, hu, ← shiftW_add]
    exact ⟨rfl, add_assoc _ _ _, mul_assoc _ _ _, rfl⟩

/-- Index of the inter-event interval `[τ_k, τ_{k+1})` containing `t`, or `none` on explosion. -/
def stepIdx (env : RegimeEnv E) (i : E) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) : Option ℕ := by
  classical
  exact if h : ∃ n : ℕ, t < (stepRec env i 0 w waits marks (n + 1)).2.1 then
    some (Nat.find h) else none

/-- Characterization of `stepIdx env i w waits marks t = some k`. -/
theorem stepIdx_eq_some_iff (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) (k : ℕ) :
    stepIdx env i w waits marks t = some k ↔
      (stepRec env i u w waits marks k).2.1 ≤ t ∧
        t < (stepRec env i u w waits marks (k + 1)).2.1 := by
  classical
  constructor
  · intro hk; unfold stepIdx at hk; split_ifs at hk with h
    · injection hk with hk_eq; subst hk_eq
      have hle : (stepRec env i 0 w waits marks (Nat.find h)).2.1 ≤ t := by
        cases hk0 : Nat.find h with
        | zero => simp [stepRec_zero]
        | succ m => exact not_lt.mp (Nat.find_min h (m := m) (by omega))
      rw [(stepRec_sub env i u 0 w waits marks _).2.1,
        (stepRec_sub env i u 0 w waits marks _).2.1]
      exact ⟨hle, Nat.find_spec h⟩
  · rintro ⟨hle, hlt⟩
    have hlt0 : t < (stepRec env i 0 w waits marks (k + 1)).2.1 := by
      rwa [← (stepRec_sub env i u 0 w waits marks (k + 1)).2.1]
    have hex : ∃ n : ℕ, t < (stepRec env i 0 w waits marks (n + 1)).2.1 := ⟨k, hlt0⟩
    have hfind : Nat.find hex = k := le_antisymm (Nat.find_le hlt0) (by
      by_contra hlt_k; push Not at hlt_k
      have hmono := stepRec_mono_time env i 0 w waits marks hlt_k
      dsimp only at hmono
      rw [← (stepRec_sub env i u 0 w waits marks k).2.1] at hmono
      exact not_le_of_gt (Nat.find_spec hex) (hmono.trans hle))
    simp [stepIdx, hex, hfind]

/-- Pathwise regime process `θ_t`. -/
def thetaPath (env : RegimeEnv E) (i : E) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) : E :=
  match stepIdx env i w waits marks t with
  | some k => (stepRec env i 0 w waits marks k).1
  | none => i

/-- Definitional equation for `thetaPath`. -/
theorem thetaPath_def (env : RegimeEnv E) (i : E) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    thetaPath env i w waits marks t =
      match stepIdx env i w waits marks t with
      | some k => (stepRec env i 0 w waits marks k).1
      | none => i := by rfl

/-- Pathwise multiplicative asset exponential `E^i_t`. -/
def stochasticAssetFactorPath (env : RegimeEnv E) (i : E) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) : ℝ :=
  match stepIdx env i w waits marks t with
  | some k =>
    let st := stepRec env i 0 w waits marks k
    st.2.2.1 * affineExpFactorPath (env.a st.1) (env.sigma st.1) (shiftW st.2.1 w) (t - st.2.1)
  | none => 1

/-- Definitional equation for `stochasticAssetFactorPath`. -/
theorem stochasticAssetFactorPath_def (env : RegimeEnv E) (i : E) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    stochasticAssetFactorPath env i w waits marks t =
      match stepIdx env i w waits marks t with
      | some k =>
        let st := stepRec env i 0 w waits marks k
        st.2.2.1 *
          affineExpFactorPath (env.a st.1) (env.sigma st.1) (shiftW st.2.1 w) (t - st.2.1)
      | none => 1 := by rfl

/-- Pathwise capital process `X^{i, u}_t`. -/
def capitalPath (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) : ℝ :=
  match stepIdx env i w waits marks t with
  | some k =>
    let st := stepRec env i u w waits marks k
    affineDiffusionPath (env.a st.1) (env.c st.1) (env.sigma st.1) st.2.2.2
      (shiftW st.2.1 w) (t - st.2.1)
  | none => u

/-- Definitional equation for `capitalPath`. -/
theorem capitalPath_def (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    capitalPath env i u w waits marks t =
      match stepIdx env i w waits marks t with
      | some k =>
        let st := stepRec env i u w waits marks k
        affineDiffusionPath (env.a st.1) (env.c st.1) (env.sigma st.1) st.2.2.2
          (shiftW st.2.1 w) (t - st.2.1)
      | none => u := by rfl

/-- Strict positivity of the pathwise asset factor `stochasticAssetFactorPath`. -/
theorem stochasticAssetFactorPath_pos (env : RegimeEnv E) (i : E) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    0 < stochasticAssetFactorPath env i w waits marks t := by
  have he_pos : ∀ n, 0 < (stepRec env i 0 w waits marks n).2.2.1 := fun n ↦ by
    induction n with
    | zero => simp [stepRec_zero]
    | succ n ih => rw [stepRec_succ]; exact mul_pos ih (affineExpFactorPath_pos _ _ _ _)
  unfold stochasticAssetFactorPath
  cases stepIdx env i w waits marks t with
  | none => exact zero_lt_one
  | some k => exact mul_pos (he_pos k) (affineExpFactorPath_pos _ _ _ _)

/-- Affine dependence of `capitalPath` on initial capital `u`. -/
theorem capitalPath_sub (env : RegimeEnv E) (i : E) (u' u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    capitalPath env i u' w waits marks t - capitalPath env i u w waits marks t =
      (u' - u) * stochasticAssetFactorPath env i w waits marks t := by
  unfold capitalPath stochasticAssetFactorPath
  cases stepIdx env i w waits marks t with
  | none => simp
  | some k =>
    rcases stepRec_sub env i u' u w waits marks k with ⟨hi, hτ, _, hu⟩
    rcases stepRec_sub env i u 0 w waits marks k with ⟨hi0, hτ0, he0, _⟩
    dsimp only; rw [hi, hτ, affineDiffusionPath_sub, hu, hi0, hτ0, he0]; ring

/-- Monotonicity of `capitalPath` in initial capital `u`. -/
theorem capitalPath_mono (env : RegimeEnv E) (i : E) {u u' : ℝ} (hu : u ≤ u')
    (w : ℝ≥0 → ℝ) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) (t : ℝ≥0) :
    capitalPath env i u w waits marks t ≤ capitalPath env i u' w waits marks t := by
  have hdiff :=
    mul_nonneg (sub_nonneg.mpr hu) (stochasticAssetFactorPath_pos env i w waits marks t).le
  linarith [capitalPath_sub env i u' u w waits marks t]

/-- Congruence of `capitalPath` when step-0 waits/marks agree at the initial regime `i` and steps
`k + 1` agree everywhere. -/
theorem capitalPath_congr_zero_coord (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    {waits waits' : ℕ → E → ℝ} {marks marks' : ℕ → E → Sum E ℝ}
    (hw0 : waits 0 i = waits' 0 i) (hm0 : marks 0 i = marks' 0 i)
    (hw_succ : ∀ k, waits (k + 1) = waits' (k + 1))
    (hm_succ : ∀ k, marks (k + 1) = marks' (k + 1)) (t : ℝ≥0) :
    capitalPath env i u w waits marks t = capitalPath env i u w waits' marks' t := by
  have hstep : ∀ v n, stepRec env i v w waits marks n = stepRec env i v w waits' marks' n :=
    fun v n ↦ stepRec_congr_zero_coord env i v w hw0 hm0 hw_succ hm_succ n
  have hidx : stepIdx env i w waits marks t = stepIdx env i w waits' marks' t := by
    classical
    simp only [stepIdx, hstep 0]
  unfold capitalPath; rw [hidx]
  cases stepIdx env i w waits' marks' t with
  | none => rfl
  | some k => dsimp only; rw [hstep u k]

/-- Equality between `capitalPath` and `affineDiffusionPath` before the first event time. -/
theorem capitalPath_preEvent (env : RegimeEnv E) (i : E) (u : ℝ) {w : ℝ≥0 → ℝ}
    (hw0 : w 0 = 0) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) {t : ℝ≥0}
    (ht : t < (waits 0 i).toNNReal) :
    capitalPath env i u w waits marks t =
      affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u w t := by
  have hk0 : stepIdx env i w waits marks t = some 0 :=
    (stepIdx_eq_some_iff env i u w waits marks t 0).mpr
      ⟨by simp [stepRec_zero], by simpa [stepRec_succ, stepRec_zero, stepNext] using ht⟩
  simp [capitalPath, hk0, stepRec_zero, shiftW_zero_left hw0]

/-- First-event shift invariance of `capitalPath` at the first arrival time `τ₁`. -/
theorem capitalPath_shift_firstEvent (env : RegimeEnv E) (i : E) (u : ℝ) (w : ℝ≥0 → ℝ)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ) {s : ℝ≥0}
    (hnonexp : ∃ n : ℕ, s <
      (stepRec env (stepRec env i u w waits marks 1).1
        (stepRec env i u w waits marks 1).2.2.2
        (shiftW (stepRec env i u w waits marks 1).2.1 w)
        (fun k ↦ waits (k + 1)) (fun k ↦ marks (k + 1)) (n + 1)).2.1) :
    let st₁ := stepRec env i u w waits marks 1
    capitalPath env i u w waits marks (st₁.2.1 + s) =
      capitalPath env st₁.1 st₁.2.2.2 (shiftW st₁.2.1 w)
        (fun k ↦ waits (k + 1)) (fun k ↦ marks (k + 1)) s := by
  dsimp only; set st₁ := stepRec env i u w waits marks 1
  have hnonexp0 : ∃ n : ℕ, s < (stepRec env st₁.1 0 (shiftW st₁.2.1 w)
      (fun k ↦ waits (k + 1)) (fun k ↦ marks (k + 1)) (n + 1)).2.1 := by
    rcases hnonexp with ⟨n, hn⟩; refine ⟨n, ?_⟩
    rwa [← (stepRec_sub env st₁.1 st₁.2.2.2 0 _ _ _ (n + 1)).2.1]
  classical
  let k := Nat.find hnonexp0
  have hk : stepIdx env st₁.1 (shiftW st₁.2.1 w)
      (fun m ↦ waits (m + 1)) (fun m ↦ marks (m + 1)) s = some k := by
    simp [stepIdx, hnonexp0, k]
  obtain ⟨hle_s, hlt_s⟩ := (stepIdx_eq_some_iff env st₁.1 st₁.2.2.2 (shiftW st₁.2.1 w)
    (fun m ↦ waits (m + 1)) (fun m ↦ marks (m + 1)) s k).mp hk
  have hk1 : stepIdx env i w waits marks (st₁.2.1 + s) = some (k + 1) :=
    (stepIdx_eq_some_iff env i u w waits marks (st₁.2.1 + s) (k + 1)).mpr
      ⟨by rw [(stepRec_succ_shift env i u w waits marks k).2.1]; exact add_le_add_right hle_s _,
       by
         rw [(stepRec_succ_shift env i u w waits marks (k + 1)).2.1]
         exact add_lt_add_right hlt_s _⟩
  rcases stepRec_succ_shift env i u w waits marks k with ⟨hi, hτ, _, hu⟩
  unfold capitalPath; rw [hk, hk1]; dsimp only
  rw [hi, hτ, hu, shiftW_add, add_tsub_add_eq_tsub_left]

/-- Pre-event deterministic time-shift identity for `capitalPath` for `t₀ < waits 0 i`. -/
theorem capitalPath_shift_unitTime (env : RegimeEnv E) (i : E) (u : ℝ) {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (hw0 : w 0 = 0) (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ)
    {t₀ s : ℝ≥0} (ht₀ : t₀ < (waits 0 i).toNNReal)
    (hnonexp : ∃ n : ℕ, t₀ + s < (stepRec env i u w waits marks (n + 1)).2.1) :
    let u₀' := affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u w t₀
    let waits' : ℕ → E → ℝ := fun k j ↦
      if k = 0 ∧ j = i then waits 0 i - (t₀ : ℝ) else waits k j
    capitalPath env i u w waits marks (t₀ + s) =
      capitalPath env i u₀' (shiftW t₀ w) waits' marks s := by
  dsimp only
  set u₀' := affineDiffusionPath (env.a i) (env.c i) (env.sigma i) u w t₀
  let waits' : ℕ → E → ℝ := fun k j ↦ if k = 0 ∧ j = i then waits 0 i - (t₀ : ℝ) else waits k j
  have hnonexp0 : ∃ n : ℕ, t₀ + s < (stepRec env i 0 w waits marks (n + 1)).2.1 := by
    rcases hnonexp with ⟨n, hn⟩; refine ⟨n, ?_⟩
    rwa [← (stepRec_sub env i u 0 w waits marks (n + 1)).2.1]
  classical
  generalize hk_eq : Nat.find hnonexp0 = k
  have hk : stepIdx env i w waits marks (t₀ + s) = some k := by simp [stepIdx, hnonexp0, hk_eq]
  obtain ⟨hle, hlt⟩ := (stepIdx_eq_some_iff env i u w waits marks (t₀ + s) k).mp hk
  cases k with
  | zero =>
    have hτ₁ : (stepRec env i u w waits marks 1).2.1 = (waits 0 i).toNNReal := by
      simp [stepRec_succ, stepRec_zero, stepNext]
    have hδ' : (waits' 0 i).toNNReal = (waits 0 i).toNNReal - t₀ := by
      simpa [waits'] using toNNReal_sub_of_le_toNNReal ht₀.le
    have hs_lt : s < (waits' 0 i).toNNReal := by
      rw [hδ']
      exact lt_tsub_iff_left.mpr (hτ₁ ▸ (by simpa only [zero_add] using hlt))
    have hk' : stepIdx env i (shiftW t₀ w) waits' marks s = some 0 :=
      (stepIdx_eq_some_iff env i u₀' (shiftW t₀ w) waits' marks s 0).mpr
        ⟨by simp [stepRec_zero], by simpa [stepRec_succ, stepRec_zero, stepNext] using hs_lt⟩
    unfold capitalPath; rw [hk, hk']; dsimp only
    simp only [stepRec_zero, tsub_zero, shiftW_zero_left hw0,
      shiftW_zero_left (by simp : shiftW t₀ w 0 = 0)]
    dsimp only [u₀']
    exact affineDiffusionPath_add_shift _ _ _ _ hw t₀ s
  | succ m =>
    rcases stepRec_unit_shift env i u hw hw0 waits marks ht₀.le m with ⟨hi, hτ, _, hu⟩
    rcases stepRec_unit_shift env i u hw hw0 waits marks ht₀.le (m + 1) with ⟨_, hτ_s, _, _⟩
    have hk' : stepIdx env i (shiftW t₀ w) waits' marks s = some (m + 1) :=
      (stepIdx_eq_some_iff env i u₀' (shiftW t₀ w) waits' marks s (m + 1)).mpr
        ⟨(add_le_add_iff_left t₀).mp (hτ ▸ hle), (add_lt_add_iff_left t₀).mp (hτ_s ▸ hlt)⟩
    unfold capitalPath; rw [hk, hk']; dsimp only
    rw [hi, hτ, hu, ← shiftW_add, add_tsub_add_eq_tsub_left]

end PathwiseProcess

end Papers.arxiv_2608_06565
