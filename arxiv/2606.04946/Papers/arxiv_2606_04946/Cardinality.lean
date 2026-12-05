module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04946.Scheduling
public import Papers.arxiv_2606_04946.MatroidRun
public import Papers.arxiv_2606_04946.RobustGreedy
public import CslibFrontier.Algorithms.Lean.Submodular.Greedy

/-!
# `ConsistentCardinality`: Dynamic Consistent Submodular Maximization under Cardinality Constraints

This module formalizes **Section 5** and **Appendix A.1** (`main.tex:703-737, 859-971`) for
cardinality constraints `|ALG_t| ≤ k`:
* Single-level scheduling parameters (`cardScheduleParams`) with `d = ⌊ε² k⌋`, `w = ⌊ε d⌋`,
  `s = ⌈d / ε⌉`, and `r = k - (s + d)` when `4 ≤ ε³ k`, falling back to
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy` when `ε³ k < 4`.
* Full dynamic execution trace `runCardPrefix` and randomized algorithm `consistentCardinalityPMF`.
* **Lemma A.1** (`lem:robustness_card`, `main.tex:864-904`): deletion robustness
  `𝔼[f(ALG_t)] ≥ (1 - 2ε) · 𝔼[f(ALG_t^T)]` (proved via the sharper `(1 - ε)` factor).
* **Lemma A.2** (`lem:theta`, `main.tex:908-929`): existence of threshold `θ ≥ 0` bounding
  `f(I_{t'}) ≥ |I_{t'}| · θ` and `f(x | ALG_t^T) ≤ θ` for all `x ∈ X_t \ ALG_t^T`.
* **Repaired Lemma A.3** (`lem:consistenty_cardinality`, `main.tex:931-937`): at most `1` change
  at every non-transition step and sharp `O(1 / ε³)` consistency (`≤ 8 / ε³ + 3`) overall
  (see `CardinalityCounterexample.lean` for the formal disproof of the literal `O(1 / ε²)` claim).
* **Repaired Theorem 5.1** (`main.tex:713-715, 940-971`): feasibility `|ALG_t| ≤ k`, exact
  `(1/2 - 3ε)` expected approximation, and `O(1 / ε³)` consistency for all `k : ℕ`,
  `ε ∈ (0, 1/2)`, and dynamic streams `S`.

## Main definitions
* `Papers.arxiv_2606_04946.cardScheduleParams`
* `Papers.arxiv_2606_04946.CardStepState`
* `Papers.arxiv_2606_04946.runCardPrefix`
* `Papers.arxiv_2606_04946.consistentCardinalityPMF`

## Main results
* `Papers.arxiv_2606_04946.lemma_robustness_card`
* `Papers.arxiv_2606_04946.lemma_theta_card`
* `Papers.arxiv_2606_04946.lemma_consistency_cardinality_repaired`
* `Papers.arxiv_2606_04946.consistentCardinality_approx_and_consistent`

## References
* Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Ola Svensson,
  Morteza Zadimoghaddam, *A General Framework for Dynamic Consistent Submodular Maximization*,
  arXiv:2606.04946 (Section 5 & Appendix A.1).
-/

namespace Papers.arxiv_2606_04946

open Cslib.Algorithms.Lean.Submodular
open Cslib.Probability
open scoped symmDiff

public section

section CardinalityParameters

/-- Single-level deletion-robustness parameter `d = ⌊ε² k⌋` for `ConsistentCardinality`. -/
@[expose] noncomputable def cardD (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (ε ^ 2 * (k : ℝ))

/-- Single-level transition window length `w = ⌊ε d⌋` (`≈ ε³ k`) for `ConsistentCardinality`. -/
@[expose] noncomputable def cardW (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (ε * (cardD k ε : ℝ))

/-- Candidate threshold `s = ⌈d / ε⌉` (`≈ ε k`) for `Robust-Greedy`. -/
@[expose] noncomputable def cardS (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((cardD k ε : ℝ) / ε)

/-- Number of iterations `r = k - (s + d)` (`≥ (1 - 2ε) k`) of `Robust-Greedy`. -/
@[expose] noncomputable def cardR (k : ℕ) (ε : ℝ) : ℕ :=
  k - (cardS k ε + cardD k ε)

/-- Arithmetic calibration bounds for `cardD`, `cardW`, `cardS`, `cardR` when `ε ∈ (0, 1/2)` and
`4 ≤ ε³ k`. -/
theorem cardParams_bounds {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hk : 4 ≤ ε ^ 3 * (k : ℝ)) :
    8 ≤ cardD k ε ∧
    3 ≤ cardW k ε ∧
    2 * cardW k ε ≤ cardD k ε ∧
    cardW k ε < cardD k ε ∧
    (cardW k ε : ℝ) ≤ ε * (cardD k ε : ℝ) ∧
    (k : ℝ) / (cardW k ε : ℝ) ≤ 2 / ε ^ 3 ∧
    1 ≤ cardS k ε ∧
    (cardD k ε : ℝ) ≤ ε * (cardS k ε : ℝ) ∧
    cardR k ε + cardS k ε + cardD k ε = k ∧
    (1 - 2 * ε) * (k : ℝ) ≤ (cardR k ε : ℝ) := by
  have heps2_pos : 0 < ε ^ 2 := pow_pos hε0 2
  have heps3_pos : 0 < ε ^ 3 := pow_pos hε0 3
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by nlinarith
  have heps2k_ge : 8 < ε ^ 2 * (k : ℝ) := by
    have : 4 < (1 / 2 : ℝ) * (ε ^ 2 * (k : ℝ)) := by nlinarith
    linarith
  have hd_le : (cardD k ε : ℝ) ≤ ε ^ 2 * (k : ℝ) :=
    Nat.floor_le (by positivity)
  have hd_gt : ε ^ 2 * (k : ℝ) - 1 < (cardD k ε : ℝ) := by
    have := Nat.lt_floor_add_one (ε ^ 2 * (k : ℝ))
    unfold cardD; linarith
  have hd_ge8 : 8 ≤ cardD k ε := by
    have h7 : (7 : ℝ) < (cardD k ε : ℝ) := by linarith
    have h7n : 7 < cardD k ε := by exact_mod_cast h7
    omega
  have hed_gt : ε ^ 3 * (k : ℝ) - ε < ε * (cardD k ε : ℝ) := by
    have hmul : ε * (ε ^ 2 * (k : ℝ) - 1) < ε * (cardD k ε : ℝ) :=
      mul_lt_mul_of_pos_left hd_gt hε0
    have hring : ε * (ε ^ 2 * (k : ℝ) - 1) = ε ^ 3 * (k : ℝ) - ε := by ring
    linarith
  have hw_le : (cardW k ε : ℝ) ≤ ε * (cardD k ε : ℝ) :=
    Nat.floor_le (by positivity)
  have hw_gt : ε * (cardD k ε : ℝ) - 1 < (cardW k ε : ℝ) := by
    have := Nat.lt_floor_add_one (ε * (cardD k ε : ℝ))
    unfold cardW; linarith
  have hw_gt2 : (2 : ℝ) < (cardW k ε : ℝ) := by linarith
  have hw_ge3 : 3 ≤ cardW k ε := by
    have h2n : 2 < cardW k ε := by exact_mod_cast hw_gt2
    omega
  have h2w_lt_d_r : 2 * (cardW k ε : ℝ) < (cardD k ε : ℝ) := by
    have hd_pos : (0 : ℝ) < (cardD k ε : ℝ) := by exact_mod_cast (by omega : 0 < cardD k ε)
    nlinarith
  have h2w_le_d : 2 * cardW k ε ≤ cardD k ε := by
    have : ((2 * cardW k ε : ℕ) : ℝ) ≤ (cardD k ε : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hw_lt_d : cardW k ε < cardD k ε := by omega
  have hw_ge_half : (1 / 2 : ℝ) * (ε ^ 3 * (k : ℝ)) ≤ (cardW k ε : ℝ) := by linarith
  have hk_div_w : (k : ℝ) / (cardW k ε : ℝ) ≤ 2 / ε ^ 3 := by
    have hw_pos_r : (0 : ℝ) < (cardW k ε : ℝ) := by exact_mod_cast (by omega : 0 < cardW k ε)
    rw [div_le_div_iff₀ hw_pos_r heps3_pos]
    linarith
  have hs_ge_div : (cardD k ε : ℝ) / ε ≤ (cardS k ε : ℝ) := Nat.le_ceil _
  have hs_lt_add : (cardS k ε : ℝ) < (cardD k ε : ℝ) / ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hd_le_es : (cardD k ε : ℝ) ≤ ε * (cardS k ε : ℝ) := by
    rwa [div_le_iff₀ hε0, mul_comm] at hs_ge_div
  have hs_ge1 : 1 ≤ cardS k ε := by
    have hd_pos : (0 : ℝ) < (cardD k ε : ℝ) := by exact_mod_cast (by omega : 0 < cardD k ε)
    have hpos : (0 : ℝ) < (cardS k ε : ℝ) := lt_of_lt_of_le (div_pos hd_pos hε0) hs_ge_div
    have : 0 < cardS k ε := by exact_mod_cast hpos
    omega
  have hd_div_le : (cardD k ε : ℝ) / ε ≤ ε * (k : ℝ) := by
    rw [div_le_iff₀ hε0]
    nlinarith
  have heps_k_gt : 16 < ε * (k : ℝ) := by
    have h1 : 4 < (1 / 4 : ℝ) * (ε * (k : ℝ)) := by nlinarith
    linarith
  have hsd_lt_2ek : ((cardS k ε + cardD k ε : ℕ) : ℝ) < 2 * ε * (k : ℝ) := by
    push_cast
    nlinarith
  have hsd_lt_k : cardS k ε + cardD k ε < k := by
    have : ((cardS k ε + cardD k ε : ℕ) : ℝ) < (k : ℝ) := by nlinarith
    exact_mod_cast this
  have hr_sum : cardR k ε + cardS k ε + cardD k ε = k := by
    unfold cardR; omega
  have hr_ge : (1 - 2 * ε) * (k : ℝ) ≤ (cardR k ε : ℝ) := by
    have hsum_r : (cardR k ε : ℝ) + ((cardS k ε + cardD k ε : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast (by omega : cardR k ε + (cardS k ε + cardD k ε) = k)
    linarith
  exact ⟨hd_ge8, hw_ge3, h2w_le_d, hw_lt_d, hw_le, hk_div_w, hs_ge1, hd_le_es, hr_sum, hr_ge⟩

/-- Single-level `ScheduleParams` (`maxLevel = 0`, `baseRobust = d`, `baseWindow = w`) for
`ConsistentCardinality` when `4 ≤ ε³ k`. -/
@[expose] noncomputable def cardScheduleParams (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hk : 4 ≤ ε ^ 3 * (k : ℝ)) : ScheduleParams where
  maxLevel := 0
  baseRobust := cardD k ε
  baseWindow := cardW k ε
  baseWindow_pos := by have h := cardParams_bounds hε0 hε2 hk; omega
  totalWindow_lt := by have h := cardParams_bounds hε0 hε2 hk; simp; omega

theorem cardScheduleParams_effEps_le (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (hk : 4 ≤ ε ^ 3 * (k : ℝ)) :
    (cardScheduleParams k ε hε0 hε2 hk).effEps ≤ ε := by
  have hb := cardParams_bounds hε0 hε2 hk
  rw [ScheduleParams.effEps_eq_of_maxLevel_zero rfl]
  dsimp only [cardScheduleParams]
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < cardD k ε))]
  linarith [hb.2.2.2.2.1]

end CardinalityParameters

section CardinalityExecution

variable {α : Type*} [DecidableEq α]

/-- Trace state maintained by `ConsistentCardinality` under a fixed single-level schedule
`(P, τ)`. -/
structure CardStepState (α : Type*) where
  /-- Saved output `(I_u, C_u)` of `Robust-Greedy` at every past transition start `u ∈ T_0`. -/
  robustOut : ℕ → Option (Finset α × Finset α)
  /-- Maintained feasible solution `ALG_s` at each time step `s`. -/
  alg : ℕ → Finset α

/-- Initial empty trace state before step `0`. -/
@[expose] def CardStepState.empty : CardStepState α where
  robustOut := fun _ => none
  alg := fun _ => ∅

/-- Look up the stored `(I_u, C_u)` and active set `X_u` at an optional reference time `t'`,
defaulting to `(∅, ∅, ∅)` when `t' = none`. -/
@[expose] noncomputable def lookupCardRef {n : ℕ} (S : DynamicStream α n)
    (robustOut : ℕ → Option (Finset α × Finset α)) (t' : Option ℕ) :
    Finset α × Finset α × Finset α :=
  match t' with
  | none => (∅, ∅, ∅)
  | some u =>
    match robustOut u with
    | none => (∅, ∅, ∅)
    | some (I, C) => (I, C, S.activeSet u)

/-- Temporary solution `ALG_s^T = I_{t'} ∪ (C_{t'} ∩ X_s) ∪ (X_s \ X_{t'})` before removing
elements of `I_{t'}` deleted since `t'` (Section 5 & Appendix A.1, `main.tex:872, 906`). -/
@[expose] noncomputable def cardTempSol {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (robustOut : ℕ → Option (Finset α × Finset α)) (s : ℕ) : Finset α :=
  let ref := lookupCardRef S robustOut (lastTransBefore P τ 0 s)
  ref.1 ∪ (ref.2.1 ∩ S.activeSet s) ∪ (S.activeSet s \ ref.2.2)

/-- Single dynamic step `s` of `ConsistentCardinality` under fixed single-level schedule `(P, τ)`.
Inside a transition window `[s₀, s₀ + P.baseWindow)`, transitions smoothly from `prevAlg alg s₀`
to `I_{s₀} ∪ C_{s₀}` via `cardChunkedTransition` while absorbing newly arrived elements
`X_s \ X_{s₀}`; at non-transition steps, outputs `cardTempSol ∩ X_s`; on wrapped-before-0 steps,
outputs `X_s`. -/
@[expose] noncomputable def stepCard {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (s_cand r : ℕ) (s : ℕ)
    (state : CardStepState α) : PMF (CardStepState α) :=
  match activeWindowCover P τ s with
  | none =>
    if isNonTrans P τ s then
      let algS := cardTempSol P τ S state.robustOut s ∩ S.activeSet s
      PMF.pure { robustOut := state.robustOut, alg := Function.update state.alg s algS }
    else
      PMF.pure { robustOut := state.robustOut, alg := Function.update state.alg s (S.activeSet s) }
  | some (_, s₀) =>
    if s = s₀ then
      let A := prevAlg state.alg s
      (robustGreedyPMF f s_cand r (S.activeSet s)).map fun p =>
        let B := p.1 ∪ p.2
        let algS := cardChunkedTransition A B P.baseWindow 0 ∩ S.activeSet s
        { robustOut := Function.update state.robustOut s (some p)
          alg := Function.update state.alg s algS }
    else
      let A := prevAlg state.alg s₀
      let B := match state.robustOut s₀ with
        | some p => p.1 ∪ p.2
        | none => ∅
      let algS := (cardChunkedTransition A B P.baseWindow (s - s₀) ∩ S.activeSet s) ∪
        (S.activeSet s \ S.activeSet s₀)
      PMF.pure { robustOut := state.robustOut, alg := Function.update state.alg s algS }

/-- Distribution over `CardStepState` after processing the first `m` stream steps. -/
@[expose] noncomputable def runCardPrefix {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (s_cand r : ℕ) :
    ℕ → PMF (CardStepState α)
  | 0 => PMF.pure CardStepState.empty
  | m + 1 => (runCardPrefix P τ S f s_cand r m).bind (stepCard P τ S f s_cand r m)

/-- Full dynamic `ConsistentCardinality` algorithm distribution over output sequences
`ℕ → Finset α` (Section 5, `main.tex:703-732`). For `4 ≤ ε³ k`, runs the single-level
`Random-Scheduling` + `Robust-Greedy` framework; for `ε³ k < 4`, invokes deterministic
`Cslib.Algorithms.Lean.Submodular.submodularGreedy` on `X_t` at each step. -/
@[expose] noncomputable def consistentCardinalityPMF {n : ℕ} (f : Finset α → ℝ)
    (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε < 1 / 2) (S : DynamicStream α n) :
    PMF (ℕ → Finset α) :=
  if hk : 4 ≤ ε ^ 3 * (k : ℝ) then
    let P := cardScheduleParams k ε hε0 hε2 hk
    (randomSchedulingPMF P).bind fun τ =>
      (runCardPrefix P τ S f (cardS k ε) (cardR k ε) n).map (fun st => st.alg)
  else
    PMF.pure (fun t => submodularGreedy f (S.activeSet t).toList k)

theorem support_stepCard_finite {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (s_cand r s : ℕ) (state : CardStepState α) :
    (stepCard P τ S f s_cand r s state).support.Finite := by
  unfold stepCard
  cases activeWindowCover P τ s with
  | none =>
    dsimp only
    by_cases hnt : isNonTrans P τ s
    · simp only [hnt, ↓reduceIte]; exact support_pure_finite _
    · simp only [hnt, ↓reduceIte]; exact support_pure_finite _
  | some q =>
    rcases q with ⟨_, s₀⟩
    dsimp only
    by_cases heq : s = s₀
    · simp only [heq, ↓reduceIte]
      exact support_map_finite (support_robustGreedyPMF_finite _ _ _ _) _
    · simp only [heq, ↓reduceIte]; exact support_pure_finite _

theorem support_runCardPrefix_finite {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (s_cand r m : ℕ) :
    (runCardPrefix P τ S f s_cand r m).support.Finite := by
  induction m with
  | zero => exact support_pure_finite _
  | succ m ih =>
    exact support_bind_finite ih (fun st _ => support_stepCard_finite P τ S f s_cand r m st)

theorem support_consistentCardinalityPMF_finite {n : ℕ} (f : Finset α → ℝ)
    (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε < 1 / 2) (S : DynamicStream α n) :
    (consistentCardinalityPMF f k ε hε0 hε2 S).support.Finite := by
  unfold consistentCardinalityPMF
  split_ifs with hk
  · exact support_bind_finite (support_randomSchedulingPMF_finite _) fun τ _ =>
      support_map_finite (support_runCardPrefix_finite _ τ S f _ _ n) _
  · exact support_pure_finite _

theorem stepCard_preserves_lt {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (s_cand r s : ℕ)
    {state state' : CardStepState α}
    (hsupp : state' ∈ (stepCard P τ S f s_cand r s state).support) :
    (∀ u < s, state'.robustOut u = state.robustOut u) ∧
    (∀ u < s, state'.alg u = state.alg u) := by
  unfold stepCard at hsupp
  cases hcov : activeWindowCover P τ s with
  | none =>
    rw [hcov] at hsupp
    dsimp only at hsupp
    by_cases hnt : isNonTrans P τ s
    · simp only [hnt, ↓reduceIte, PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      exact ⟨fun _ _ => rfl, fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩
    · simp only [hnt, ↓reduceIte, PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      exact ⟨fun _ _ => rfl, fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩
  | some q =>
    rcases q with ⟨_, s₀⟩
    rw [hcov] at hsupp
    dsimp only at hsupp
    by_cases heq : s = s₀
    · subst s₀
      simp only [↓reduceIte, PMF.mem_support_map_iff] at hsupp
      obtain ⟨p, _, rfl⟩ := hsupp
      exact ⟨fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _,
        fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩
    · simp only [heq, ↓reduceIte, PMF.mem_support_pure_iff] at hsupp
      subst hsupp
      exact ⟨fun _ _ => rfl, fun u hu => Function.update_of_ne (Nat.ne_of_lt hu) _ _⟩

/-- Prefix-expectation freezing lemma for `runCardPrefix`. -/
theorem expectedVal_runCardPrefix_congr_tail {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (s_cand r : ℕ)
    {m m' : ℕ} (hmm' : m ≤ m') (g : CardStepState α → ℝ)
    (hg : ∀ st₁ st₂ : CardStepState α,
      (∀ u < m, st₁.robustOut u = st₂.robustOut u) →
      (∀ u < m, st₁.alg u = st₂.alg u) → g st₁ = g st₂) :
    expectedVal (runCardPrefix P τ S f s_cand r m') g =
      expectedVal (runCardPrefix P τ S f s_cand r m) g := by
  induction m', hmm' using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [runCardPrefix, expectedVal_bind (support_runCardPrefix_finite _ _ _ _ _ _ j)
      (fun st _ => support_stepCard_finite _ _ _ _ _ _ j st)]
    have hstep : ∀ st ∈ (runCardPrefix P τ S f s_cand r j).support,
        expectedVal (stepCard P τ S f s_cand r j st) g = g st := by
      intro st _
      have hfin := support_stepCard_finite P τ S f s_cand r j st
      rw [← expectedVal_const hfin (g st)]
      apply expectedVal_congr hfin
      intro st' hst'
      obtain ⟨hr, ha⟩ := stepCard_preserves_lt P τ S f s_cand r j hst'
      exact hg st' st (fun u hu => hr u (lt_of_lt_of_le hu hj))
        (fun u hu => ha u (lt_of_lt_of_le hu hj))
    rw [expectedVal_congr (support_runCardPrefix_finite _ _ _ _ _ _ j) hstep, ih]

/-- Realization-wise invariant maintained by `runCardPrefix` on a single-level schedule
(`P.maxLevel = 0`, `r + s_cand + P.baseRobust = k`, `2 * P.baseWindow ≤ P.baseRobust`). -/
structure CardRunInvariant {n : ℕ} (P : ScheduleParams) (τ : Fin P.period)
    (S : DynamicStream α n) (f : Finset α → ℝ) (k s_cand r m : ℕ)
    (state : CardStepState α) : Prop where
  /-- Every maintained solution `ALG_u` (`u < m`) has cardinality at most `k`. -/
  alg_card_le : ∀ u < m, (state.alg u).card ≤ k
  /-- Every maintained solution `ALG_u` (`u < m`) consists only of active elements `X_u`. -/
  alg_subset_active : ∀ u < m, state.alg u ⊆ S.activeSet u
  /-- Exact `Robust-Greedy` specification at every past transition start `u < m`. -/
  robust_spec : ∀ u < m, isTransStart P τ 0 u →
    ∃ p : Finset α × Finset α,
      state.robustOut u = some p ∧
      p ∈ (robustGreedyPMF f s_cand r (S.activeSet u)).support
  /-- Exact output formula at every past non-transition step `u < m`. -/
  alg_nonTrans : ∀ u < m, isNonTrans P τ u →
    state.alg u = cardTempSol P τ S state.robustOut u ∩ S.activeSet u
  /-- Exact output formula at every past covered transition-window step `u < m`. -/
  alg_covered : ∀ u < m, ∀ s₀, activeWindowCover P τ u = some (0, s₀) →
    ∃ p : Finset α × Finset α,
      state.robustOut s₀ = some p ∧
      state.alg u = (cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2)
        P.baseWindow (u - s₀) ∩ S.activeSet u) ∪ (S.activeSet u \ S.activeSet s₀)
  /-- Exact output formula at every past wrapped-before-0 step `u < m`. -/
  alg_wrapped : ∀ u < m, ¬ isNonTrans P τ u → activeWindowCover P τ u = none →
    state.alg u = S.activeSet u

/-- Helper: on a single-level schedule (`P.maxLevel = 0`), any covered step has level `0`. -/
private theorem activeWindowCover_level_zero {P : ScheduleParams} (h0 : P.maxLevel = 0)
    (τ : Fin P.period) {s i s₀ : ℕ} (hcov : activeWindowCover P τ s = some (i, s₀)) :
    i = 0 := by
  have hstart := ((activeWindowCover_eq_some_iff P τ s i s₀).mp hcov).1
  have hi := hstart.1
  omega

/-- Helper: on a single-level schedule (`P.maxLevel = 0`), any wrapped-before-0 step satisfies
`s < P.baseWindow`. -/
private theorem wrapped_lt_baseWindow {P : ScheduleParams} (h0 : P.maxLevel = 0)
    (τ : Fin P.period) {s : ℕ} (hnot_nt : ¬ isNonTrans P τ s)
    (hcov : activeWindowCover P τ s = none) :
    s < P.baseWindow := by
  have hwin : isInTransWindow P τ s := isInTransWindow_of_not_isNonTrans hnot_nt
  obtain ⟨i, hi, _, j, hj, hlo, hhi⟩ := hwin
  have hi0 : i = 0 := by omega
  subst hi0
  have hj0 : j = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hj; exact hj
  subst hj0
  rw [P.baseStart_zero] at hlo hhi
  have hwl : P.winLen 0 = P.baseWindow := P.winLen_zero_of_maxLevel_zero h0
  rw [hwl] at hhi
  by_contra hge
  have hle : unshiftedPos P τ s ≤ s := by omega
  set s₀ := s - unshiftedPos P τ s
  have hs₀_start : isTransStart P τ 0 s₀ := by
    refine ⟨by omega, 0, by simp, ?_⟩
    rw [P.baseStart_zero, unshiftedPos_sub P τ hle le_rfl, Nat.sub_self]
  have hcs := (activeWindowCover_eq_some_iff P τ s 0 s₀).mpr
    ⟨hs₀_start, by omega, by rw [hwl]; omega⟩
  rw [hcov] at hcs
  cases hcs

/-- Preservation of `CardRunInvariant` across every realization in the support of
`runCardPrefix`. -/
theorem runCardPrefix_invariant {n : ℕ} (P : ScheduleParams) (h0 : P.maxLevel = 0)
    (τ : Fin P.period) (S : DynamicStream α n) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {k s_cand r : ℕ} (hs : 0 < s_cand) (hsum : r + s_cand + P.baseRobust = k)
    (h2w : 2 * P.baseWindow ≤ P.baseRobust) (m : ℕ)
    {state : CardStepState α}
    (hsupp : state ∈ (runCardPrefix P τ S f s_cand r m).support) :
    CardRunInvariant P τ S f k s_cand r m state := by
  have hwl0 : P.winLen 0 = P.baseWindow := P.winLen_zero_of_maxLevel_zero h0
  have hd0 : P.d 0 = P.baseRobust := P.d_zero_of_maxLevel_zero h0
  induction m generalizing state with
  | zero =>
    rw [runCardPrefix, PMF.mem_support_pure_iff] at hsupp
    subst hsupp
    exact
      { alg_card_le := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_subset_active := fun _ h => absurd h (Nat.not_lt_zero _)
        robust_spec := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_nonTrans := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_covered := fun _ h => absurd h (Nat.not_lt_zero _)
        alg_wrapped := fun _ h => absurd h (Nat.not_lt_zero _) }
  | succ m ih =>
    rw [runCardPrefix, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨prev, hprev_supp, hstep_supp⟩ := hsupp
    have hinv := ih hprev_supp
    obtain ⟨hpres_rob, hpres_alg⟩ := stepCard_preserves_lt P τ S f s_cand r m hstep_supp
    have hprev_alg_eq : ∀ u ≤ m, prevAlg state.alg u = prevAlg prev.alg u := by
      intro u hu
      cases u with
      | zero => rfl
      | succ t => exact hpres_alg t (by omega)
    have hprev_temp_eq : ∀ u < m,
        cardTempSol P τ S state.robustOut u = cardTempSol P τ S prev.robustOut u := by
      intro u hu
      dsimp only [cardTempSol]
      cases hlt : lastTransBefore P τ 0 u with
      | none => rfl
      | some w =>
        have hwu : w < u := ((lastTransBefore_eq_some_iff P τ 0 u w).mp hlt).1
        simp only [lookupCardRef, hpres_rob w (lt_trans hwu hu)]
    have hold_rob : ∀ u < m, isTransStart P τ 0 u →
        ∃ p, state.robustOut u = some p ∧
          p ∈ (robustGreedyPMF f s_cand r (S.activeSet u)).support := by
      intro u hu hts
      obtain ⟨p, hp_eq, hp_supp⟩ := hinv.robust_spec u hu hts
      exact ⟨p, by rw [hpres_rob u hu, hp_eq], hp_supp⟩
    have hold_nt : ∀ u < m, isNonTrans P τ u →
        state.alg u = cardTempSol P τ S state.robustOut u ∩ S.activeSet u := by
      intro u hu hnt
      rw [hpres_alg u hu, hprev_temp_eq u hu]
      exact hinv.alg_nonTrans u hu hnt
    have hold_cov : ∀ u < m, ∀ s₀, activeWindowCover P τ u = some (0, s₀) →
        ∃ p, state.robustOut s₀ = some p ∧
          state.alg u = (cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2)
            P.baseWindow (u - s₀) ∩ S.activeSet u) ∪ (S.activeSet u \ S.activeSet s₀) := by
      intro u hu s₀ hcov
      have hs₀_le : s₀ ≤ u := ((activeWindowCover_eq_some_iff P τ u 0 s₀).mp hcov).2.1
      obtain ⟨p, hp_eq, halg⟩ := hinv.alg_covered u hu s₀ hcov
      exact ⟨p, by rw [hpres_rob s₀ (lt_of_le_of_lt hs₀_le hu), hp_eq], by
        rw [hpres_alg u hu, hprev_alg_eq s₀ (le_of_lt (lt_of_le_of_lt hs₀_le hu)), halg]⟩
    have hold_wrap : ∀ u < m, ¬ isNonTrans P τ u → activeWindowCover P τ u = none →
        state.alg u = S.activeSet u := by
      intro u hu hnt hcov
      rw [hpres_alg u hu]
      exact hinv.alg_wrapped u hu hnt hcov
    unfold stepCard at hstep_supp
    cases hcov_m : activeWindowCover P τ m with
    | none =>
      rw [hcov_m] at hstep_supp
      dsimp only at hstep_supp
      have hnot_start_m : ¬ isTransStart P τ 0 m := by
        intro hts
        have := activeWindowCover_of_isTransStart P τ hts
        rw [hcov_m] at this
        cases this
      by_cases hnt_m : isNonTrans P τ m
      · simp only [hnt_m, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_supp
        subst hstep_supp
        have hcard_m : (cardTempSol P τ S prev.robustOut m ∩ S.activeSet m).card ≤ k := by
          have hdist := schedule_last_transition_dist P τ hnt_m (Nat.zero_le _)
          rw [hd0] at hdist
          dsimp only [cardTempSol]
          cases hlast : lastTransBefore P τ 0 m with
          | none =>
            rw [hlast] at hdist
            simp only [lookupCardRef, Finset.empty_inter, Finset.union_empty, Finset.sdiff_empty,
              Finset.empty_union, Finset.inter_self]
            have := S.card_activeSet_le m
            omega
          | some u =>
            rw [hlast] at hdist
            have hstart_u := ((lastTransBefore_eq_some_iff P τ 0 m u).mp hlast).2.1
            obtain ⟨p, hp_eq, hp_supp⟩ := hinv.robust_spec u hdist.1 hstart_u
            obtain ⟨_, _, _, hp1_le, hp2_le, _⟩ := robustGreedyPMF_spec hf hs hp_supp
            simp only [lookupCardRef, hp_eq]
            have h1 : ((p.1 ∪ (p.2 ∩ S.activeSet m) ∪ (S.activeSet m \ S.activeSet u)) ∩
                S.activeSet m).card ≤
                (p.1 ∪ (p.2 ∩ S.activeSet m) ∪ (S.activeSet m \ S.activeSet u)).card :=
              Finset.card_le_card Finset.inter_subset_left
            have h2 := Finset.card_union_le (p.1 ∪ (p.2 ∩ S.activeSet m))
              (S.activeSet m \ S.activeSet u)
            have h3 := Finset.card_union_le p.1 (p.2 ∩ S.activeSet m)
            have h4 : (p.2 ∩ S.activeSet m).card ≤ p.2.card :=
              Finset.card_le_card Finset.inter_subset_left
            have h5 : (S.activeSet m \ S.activeSet u).card ≤ P.baseRobust :=
              le_trans (S.card_sdiff_activeSet_le (le_of_lt hdist.1)) hdist.2
            omega
        refine
          { alg_card_le := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_card_le u hlt
              · simp only [Function.update_self]; exact hcard_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]; exact Finset.inter_subset_right
            robust_spec := fun u hu hts => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_rob u hlt hts
              · exact False.elim (hnot_start_m hts)
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_nt u hlt hnt
              · simp only [Function.update_self]
            alg_covered := fun u hu s₀ hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_cov u hlt s₀ hcov
              · rw [hcov_m] at hcov; cases hcov
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_wrap u hlt hnt hcov
              · exact False.elim (hnt hnt_m) }
      · simp only [hnt_m, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_supp
        subst hstep_supp
        have hm_lt : m < P.baseWindow := wrapped_lt_baseWindow h0 τ hnt_m hcov_m
        have hcard_m : (S.activeSet m).card ≤ k := by
          have := S.card_activeSet_le m
          omega
        refine
          { alg_card_le := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_card_le u hlt
              · simp only [Function.update_self]; exact hcard_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]; exact Finset.Subset.refl _
            robust_spec := fun u hu hts => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_rob u hlt hts
              · exact False.elim (hnot_start_m hts)
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_nt u hlt hnt
              · exact False.elim (hnt_m hnt)
            alg_covered := fun u hu s₀ hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_cov u hlt s₀ hcov
              · rw [hcov_m] at hcov; cases hcov
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_wrap u hlt hnt hcov
              · simp only [Function.update_self] }
    | some q =>
      rcases q with ⟨i, s₀⟩
      have hi0 : i = 0 := activeWindowCover_level_zero h0 τ hcov_m
      subst hi0
      rw [hcov_m] at hstep_supp
      dsimp only at hstep_supp
      obtain ⟨hs₀_start, hs₀_le, hs₀_lt⟩ := (activeWindowCover_eq_some_iff P τ m 0 s₀).mp hcov_m
      rw [hwl0] at hs₀_lt
      have hnot_nt_m : ¬ isNonTrans P τ m := by
        intro hnt
        have hnone := activeWindowCover_of_isNonTrans P τ hnt
        rw [hcov_m] at hnone
        cases hnone
      by_cases hms₀ : m = s₀
      · subst s₀
        simp only [↓reduceIte, PMF.mem_support_map_iff] at hstep_supp
        obtain ⟨p, hp_supp, rfl⟩ := hstep_supp
        obtain ⟨_, _, _, hp1_le, hp2_le, _⟩ := robustGreedyPMF_spec hf hs hp_supp
        have hA_le : (prevAlg prev.alg m).card ≤ k := by
          cases m with
          | zero => simp [prevAlg_zero]
          | succ m' => exact hinv.alg_card_le m' (Nat.lt_succ_self m')
        have hB_le : (p.1 ∪ p.2).card + P.baseRobust ≤ k := by
          have := Finset.card_union_le p.1 p.2
          omega
        have hmid_le : (cardChunkedTransition (prevAlg prev.alg m) (p.1 ∪ p.2)
            P.baseWindow 0).card ≤ k := by
          have := cardChunkedTransition_card_add_le (prevAlg prev.alg m) (p.1 ∪ p.2)
            hA_le hB_le P.baseWindow_pos h2w P.baseWindow_pos
          omega
        have hcard_m : (cardChunkedTransition (prevAlg prev.alg m) (p.1 ∪ p.2)
            P.baseWindow 0 ∩ S.activeSet m).card ≤ k :=
          le_trans (Finset.card_le_card Finset.inter_subset_left) hmid_le
        refine
          { alg_card_le := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_card_le u hlt
              · simp only [Function.update_self]; exact hcard_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]; exact Finset.inter_subset_right
            robust_spec := fun u hu hts => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_rob u hlt hts
              · exact ⟨p, by simp, hp_supp⟩
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_nt u hlt hnt
              · exact False.elim (hnot_nt_m hnt)
            alg_covered := fun u hu s₀' hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_cov u hlt s₀' hcov
              · rw [hcov_m, Option.some.injEq, Prod.mk.injEq] at hcov
                rcases hcov with ⟨_, rfl⟩
                refine ⟨p, by simp, ?_⟩
                have hpa := hprev_alg_eq u le_rfl
                dsimp only at hpa
                simp only [Function.update_self, Nat.sub_self, Finset.sdiff_self,
                  Finset.union_empty, hpa]
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_wrap u hlt hnt hcov
              · rw [hcov_m] at hcov; cases hcov }
      · simp only [hms₀, ↓reduceIte, PMF.mem_support_pure_iff] at hstep_supp
        subst hstep_supp
        have hs₀_lt_m : s₀ < m := lt_of_le_of_ne hs₀_le (Ne.symm hms₀)
        obtain ⟨p, hp_eq, hp_supp⟩ := hinv.robust_spec s₀ hs₀_lt_m hs₀_start
        obtain ⟨_, _, _, hp1_le, hp2_le, _⟩ := robustGreedyPMF_spec hf hs hp_supp
        have hA_le : (prevAlg prev.alg s₀).card ≤ k := by
          cases s₀ with
          | zero => simp [prevAlg_zero]
          | succ s' => exact hinv.alg_card_le s' (by omega)
        have hB_le : (p.1 ∪ p.2).card + P.baseRobust ≤ k := by
          have := Finset.card_union_le p.1 p.2
          omega
        have hmid_add : (cardChunkedTransition (prevAlg prev.alg s₀) (p.1 ∪ p.2)
            P.baseWindow (m - s₀)).card + (m - s₀) ≤ k :=
          cardChunkedTransition_card_add_le (prevAlg prev.alg s₀) (p.1 ∪ p.2)
            hA_le hB_le P.baseWindow_pos h2w (by omega)
        have hcard_m : ((cardChunkedTransition (prevAlg prev.alg s₀) (p.1 ∪ p.2)
            P.baseWindow (m - s₀) ∩ S.activeSet m) ∪ (S.activeSet m \ S.activeSet s₀)).card ≤
              k := by
          have h1 := Finset.card_union_le
            (cardChunkedTransition (prevAlg prev.alg s₀) (p.1 ∪ p.2) P.baseWindow (m - s₀) ∩
              S.activeSet m)
            (S.activeSet m \ S.activeSet s₀)
          have h2 : (cardChunkedTransition (prevAlg prev.alg s₀) (p.1 ∪ p.2)
              P.baseWindow (m - s₀) ∩ S.activeSet m).card ≤
              (cardChunkedTransition (prevAlg prev.alg s₀) (p.1 ∪ p.2)
              P.baseWindow (m - s₀)).card := Finset.card_le_card Finset.inter_subset_left
          have h3 := S.card_sdiff_activeSet_le (le_of_lt hs₀_lt_m)
          omega
        have hnot_start_m : ¬ isTransStart P τ 0 m := by
          intro hts
          have := activeWindowCover_of_isTransStart P τ hts
          rw [hcov_m, Option.some.injEq, Prod.mk.injEq] at this
          exact hms₀ this.2.symm
        refine
          { alg_card_le := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_card_le u hlt
              · simp only [Function.update_self, hp_eq]; exact hcard_m
            alg_subset_active := fun u hu => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · rw [hpres_alg u hlt]; exact hinv.alg_subset_active u hlt
              · simp only [Function.update_self]
                exact Finset.union_subset Finset.inter_subset_right Finset.sdiff_subset
            robust_spec := fun u hu hts => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_rob u hlt hts
              · exact False.elim (hnot_start_m hts)
            alg_nonTrans := fun u hu hnt => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_nt u hlt hnt
              · exact False.elim (hnot_nt_m hnt)
            alg_covered := fun u hu s₀' hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_cov u hlt s₀' hcov
              · rw [hcov_m, Option.some.injEq, Prod.mk.injEq] at hcov
                rcases hcov with ⟨_, rfl⟩
                refine ⟨p, hp_eq, ?_⟩
                have hpa := hprev_alg_eq s₀ (le_of_lt hs₀_lt_m)
                dsimp only at hpa
                simp only [hp_eq] at hpa
                simp only [Function.update_self, hp_eq, hpa]
            alg_wrapped := fun u hu hnt hcov => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
              · exact hold_wrap u hlt hnt hcov
              · rw [hcov_m] at hcov; cases hcov }

end CardinalityExecution

section CardinalityAnalysis

variable {α : Type*} [DecidableEq α]

/-- **Lemma A.1** (`lem:robustness_card`, `main.tex:864-904`): At any non-transition time `t < n`
under fixed single-level schedule `(P, τ)`,
`𝔼[f(ALG_t)] ≥ (1 - ε) · 𝔼[f(ALG_t^T)] ≥ (1 - 2ε) · 𝔼[f(ALG_t^T)]`. -/
theorem lemma_robustness_card_sharp {n : ℕ} (P : ScheduleParams) (h0 : P.maxLevel = 0)
    (τ : Fin P.period) (S : DynamicStream α n) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {k s_cand r : ℕ} {ε : ℝ} (hs : 0 < s_cand) (hε : 0 ≤ ε)
    (hd_le : (P.baseRobust : ℝ) ≤ ε * (s_cand : ℝ))
    (hsum : r + s_cand + P.baseRobust = k) (h2w : 2 * P.baseWindow ≤ P.baseRobust)
    {t : ℕ} (ht : t < n) (hnt : isNonTrans P τ t) :
    (1 - ε) * expectedVal (runCardPrefix P τ S f s_cand r n)
        (fun st => f (cardTempSol P τ S st.robustOut t)) ≤
      expectedVal (runCardPrefix P τ S f s_cand r n) (fun st => f (st.alg t)) := by
  set μ := runCardPrefix P τ S f s_cand r n
  have hfin := support_runCardPrefix_finite P τ S f s_cand r n
  have hd0 : P.d 0 = P.baseRobust := P.d_zero_of_maxLevel_zero h0
  have hdist := schedule_last_transition_dist P τ hnt (Nat.zero_le _)
  rw [hd0] at hdist
  -- Rewrite `st.alg t` as `cardTempSol ... ∩ S.activeSet t` on the support
  have halg_congr : expectedVal μ (fun st => f (st.alg t)) =
      expectedVal μ (fun st => f (cardTempSol P τ S st.robustOut t ∩ S.activeSet t)) := by
    apply expectedVal_congr hfin
    intro st hst
    have hinv := runCardPrefix_invariant P h0 τ S f hf hs hsum h2w n hst
    rw [hinv.alg_nonTrans t ht hnt]
  rw [halg_congr]
  cases hlast : lastTransBefore P τ 0 t with
  | none =>
    have hconst : ∀ st : CardStepState α,
        cardTempSol P τ S st.robustOut t ∩ S.activeSet t = cardTempSol P τ S st.robustOut t := by
      intro st
      simp [cardTempSol, hlast, lookupCardRef]
    have hcongr : expectedVal μ (fun st => f (cardTempSol P τ S st.robustOut t ∩ S.activeSet t)) =
        expectedVal μ (fun st => f (cardTempSol P τ S st.robustOut t)) :=
      expectedVal_congr hfin (fun st _ => by rw [hconst st])
    rw [hcongr]
    have hnn : 0 ≤ expectedVal μ (fun st => f (cardTempSol P τ S st.robustOut t)) :=
      expectedVal_nonneg hfin fun st _ => hf.nonneg _
    nlinarith
  | some u =>
    rw [hlast] at hdist
    obtain ⟨hut, htu_le⟩ := hdist
    have hu_start : isTransStart P τ 0 u := ((lastTransBefore_eq_some_iff P τ 0 t u).mp hlast).2.1
    have hdep : ∀ st₁ st₂ : CardStepState α,
        (∀ w < u + 1, st₁.robustOut w = st₂.robustOut w) →
        cardTempSol P τ S st₁.robustOut t = cardTempSol P τ S st₂.robustOut t := by
      intro st₁ st₂ hr
      simp only [cardTempSol, hlast, lookupCardRef, hr u (Nat.lt_succ_self u)]
    have hun : u + 1 ≤ n := by omega
    rw [expectedVal_runCardPrefix_congr_tail P τ S f s_cand r hun _
        (fun st₁ st₂ hr _ => by rw [hdep st₁ st₂ hr]),
      expectedVal_runCardPrefix_congr_tail P τ S f s_cand r hun _
        (fun st₁ st₂ hr _ => by rw [hdep st₁ st₂ hr])]
    rw [runCardPrefix,
      expectedVal_bind (support_runCardPrefix_finite P τ S f s_cand r u)
        (fun st _ => support_stepCard_finite P τ S f s_cand r u st),
      expectedVal_bind (support_runCardPrefix_finite P τ S f s_cand r u)
        (fun st _ => support_stepCard_finite P τ S f s_cand r u st),
      ← expectedVal_const_mul (support_runCardPrefix_finite P τ S f s_cand r u)]
    apply expectedVal_mono (support_runCardPrefix_finite P τ S f s_cand r u)
    intro prev _
    have hcov_u : activeWindowCover P τ u = some (0, u) :=
      activeWindowCover_of_isTransStart P τ hu_start
    have hstep_eq : stepCard P τ S f s_cand r u prev =
        (robustGreedyPMF f s_cand r (S.activeSet u)).map fun p =>
          let algS := cardChunkedTransition (prevAlg prev.alg u) (p.1 ∪ p.2) P.baseWindow 0 ∩
            S.activeSet u
          { robustOut := Function.update prev.robustOut u (some p)
            alg := Function.update prev.alg u algS } := by
      simp [stepCard, hcov_u]
    rw [hstep_eq,
      expectedVal_map (support_robustGreedyPMF_finite _ _ _ _),
      expectedVal_map (support_robustGreedyPMF_finite _ _ _ _)]
    let D := S.activeSet u \ S.activeSet t
    have hD_le : (D.card : ℝ) ≤ ε * (s_cand : ℝ) := by
      have hcard : D.card ≤ P.baseRobust :=
        le_trans (S.card_activeSet_sdiff_le (le_of_lt hut)) htu_le
      have hcast : (D.card : ℝ) ≤ (P.baseRobust : ℝ) := by exact_mod_cast hcard
      linarith
    have hrob := robustGreedyPMF_deletion_robust hf (r := r) hs hε D hD_le (S.activeSet u)
    have hfin_rg := support_robustGreedyPMF_finite f s_cand r (S.activeSet u)
    have hcongrL :
        expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
          (fun p => f (cardTempSol P τ S (Function.update prev.robustOut u (some p)) t)) =
        expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
          (fun p => f p.1 + (f (p.1 ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) -
            f p.1)) := by
      apply expectedVal_congr hfin_rg
      intro p _
      simp only [cardTempSol, hlast, lookupCardRef, Function.update_self, Finset.union_assoc]
      ring
    have hcongrR :
        expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
          (fun p => f (cardTempSol P τ S (Function.update prev.robustOut u (some p)) t ∩
            S.activeSet t)) =
        expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
          (fun p => f (p.1 \ D) +
            (f ((p.1 \ D) ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) -
              f (p.1 \ D))) := by
      apply expectedVal_congr hfin_rg
      intro p hp
      have hp1_sub := (robustGreedyPMF_spec hf hs hp).1
      have hset : (p.1 ∪ (p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u)) ∩ S.activeSet t =
          (p.1 \ D) ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u)) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, D]
        constructor
        · rintro ⟨(hx1 | ⟨hx2, _⟩) | ⟨hxt, hxu⟩, hxt'⟩
          · exact Or.inl ⟨hx1, fun h => h.2 hxt'⟩
          · exact Or.inr (Or.inl ⟨hx2, hxt'⟩)
          · exact Or.inr (Or.inr ⟨hxt, hxu⟩)
        · rintro (⟨hx1, hnotD⟩ | ⟨hx2, hxt⟩ | ⟨hxt, hxu⟩)
          · refine ⟨Or.inl (Or.inl hx1), ?_⟩
            by_contra hxt
            exact hnotD ⟨hp1_sub hx1, hxt⟩
          · exact ⟨Or.inl (Or.inr ⟨hx2, hxt⟩), hxt⟩
          · exact ⟨Or.inr ⟨hxt, hxu⟩, hxt⟩
      simp only [cardTempSol, hlast, lookupCardRef, Function.update_self]
      rw [hset]
      ring
    rw [hcongrL, hcongrR, expectedVal_add hfin_rg, expectedVal_add hfin_rg, mul_add]
    have htail :
        (1 - ε) * expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
            (fun p => f (p.1 ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) -
              f p.1) ≤
          expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
            (fun p => f ((p.1 \ D) ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) -
              f (p.1 \ D)) := by
      have h1 : expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
            (fun p => f (p.1 ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) -
              f p.1) ≤
          expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
            (fun p => f ((p.1 \ D) ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) -
              f (p.1 \ D)) := by
        apply expectedVal_mono hfin_rg
        intro p _
        set R := (p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u)
        have hsubmod := hf.submodular (p.1 \ D ∪ R) p.1
        have hun : (p.1 \ D ∪ R) ∪ p.1 = p.1 ∪ R := by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        have hint : p.1 \ D ⊆ (p.1 \ D ∪ R) ∩ p.1 :=
          Finset.subset_inter Finset.subset_union_left Finset.sdiff_subset
        have hmono := hf.monotone hint
        rw [hun] at hsubmod
        linarith
      have hnn : 0 ≤ expectedVal (robustGreedyPMF f s_cand r (S.activeSet u))
          (fun p => f (p.1 ∪ ((p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u))) - f p.1) :=
        expectedVal_nonneg hfin_rg fun p _ => sub_nonneg.mpr (hf.monotone Finset.subset_union_left)
      nlinarith
    linarith

/-- **Lemma A.1 (verbatim `(1 - 2ε)` statement)** (`lem:robustness_card`, `main.tex:864-870`):
Immediate corollary of `lemma_robustness_card_sharp`. -/
theorem lemma_robustness_card {n : ℕ} (P : ScheduleParams) (h0 : P.maxLevel = 0)
    (τ : Fin P.period) (S : DynamicStream α n) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {k s_cand r : ℕ} {ε : ℝ} (hs : 0 < s_cand) (hε : 0 ≤ ε)
    (hd_le : (P.baseRobust : ℝ) ≤ ε * (s_cand : ℝ))
    (hsum : r + s_cand + P.baseRobust = k) (h2w : 2 * P.baseWindow ≤ P.baseRobust)
    {t : ℕ} (ht : t < n) (hnt : isNonTrans P τ t) :
    (1 - 2 * ε) * expectedVal (runCardPrefix P τ S f s_cand r n)
        (fun st => f (cardTempSol P τ S st.robustOut t)) ≤
      expectedVal (runCardPrefix P τ S f s_cand r n) (fun st => f (st.alg t)) := by
  have h1 := lemma_robustness_card_sharp P h0 τ S f hf hs hε hd_le hsum h2w ht hnt
  have hnn : 0 ≤ expectedVal (runCardPrefix P τ S f s_cand r n)
      (fun st => f (cardTempSol P τ S st.robustOut t)) :=
    expectedVal_nonneg (support_runCardPrefix_finite P τ S f s_cand r n) fun st _ => hf.nonneg _
  nlinarith

/-- **Lemma A.2** (`lem:theta`, `main.tex:908-929`): At any non-transition time `t < n` and for
every realization `st` in the support of `runCardPrefix`, there exists a threshold `θ ≥ 0` such
that:
(i) `f(I_{t'}) ≥ |I_{t'}| · θ`,
(ii) `f(x | ALG_t^T) ≤ θ` for all `x ∈ X_t \ ALG_t^T`,
and moreover `θ = 0` whenever `|I_{t'}| < r`. -/
theorem lemma_theta_card {n : ℕ} (P : ScheduleParams) (h0 : P.maxLevel = 0)
    (τ : Fin P.period) (S : DynamicStream α n) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {k s_cand r : ℕ} (hs : 0 < s_cand) (hsum : r + s_cand + P.baseRobust = k)
    (h2w : 2 * P.baseWindow ≤ P.baseRobust) {t : ℕ} (ht : t < n)
    {state : CardStepState α}
    (hsupp : state ∈ (runCardPrefix P τ S f s_cand r n).support) :
    let ref := lookupCardRef S state.robustOut (lastTransBefore P τ 0 t)
    let algT := cardTempSol P τ S state.robustOut t
    ∃ θ : ℝ, 0 ≤ θ ∧ (ref.1.card : ℝ) * θ ≤ f ref.1 ∧
      (∀ x ∈ S.activeSet t \ algT, marginalGain f algT x ≤ θ) ∧
      (ref.1.card < r → θ = 0) := by
  have hinv := runCardPrefix_invariant P h0 τ S f hf hs hsum h2w n hsupp
  dsimp only [cardTempSol]
  cases hlast : lastTransBefore P τ 0 t with
  | none =>
    simp only [lookupCardRef, Finset.empty_inter, Finset.union_empty, Finset.sdiff_empty,
      Finset.empty_union, Finset.sdiff_self]
    exact ⟨0, le_rfl, by simp [hf.map_empty], fun _ hx => by simp at hx, fun _ => rfl⟩
  | some u =>
    have hsp := (lastTransBefore_eq_some_iff P τ 0 t u).mp hlast
    obtain ⟨p, hp_eq, hp_supp⟩ := hinv.robust_spec u (lt_trans hsp.1 ht) hsp.2.1
    obtain ⟨_, _, _, _, _, θ, hθ_nn, hθ_val, hθ_mg, hθ_lt⟩ := robustGreedyPMF_spec hf hs hp_supp
    simp only [lookupCardRef, hp_eq]
    refine ⟨θ, hθ_nn, hθ_val, ?_, hθ_lt⟩
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff] at hx
    have hx_u : x ∈ S.activeSet u := by tauto
    have hx_not1 : x ∉ p.1 := by tauto
    have hx_not2 : x ∉ p.2 := by tauto
    have hsub : p.1 ⊆ p.1 ∪ (p.2 ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet u) :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    exact le_trans (hf.marginalGain_anti hsub x)
      (hθ_mg x (Finset.mem_sdiff.mpr ⟨hx_u, fun h => (Finset.mem_union.mp h).elim hx_not1 hx_not2⟩))

/-- **Repaired Lemma A.3** (`lem:consistenty_cardinality`, `main.tex:931-937`):
For every realization `state ∈ (runCardPrefix P τ S f s_cand r n).support` on a single-level
schedule (`P.maxLevel = 0`, `r + s_cand + P.baseRobust = k`, `2 * P.baseWindow ≤ P.baseRobust`):
1. At every non-transition step `t < n` (and every wrapped-before-0 step), at most `1` element
   changes: `|ALG_t ∆ ALG_{t-1}| ≤ 1`.
2. At every step `t < n` (including inside transition windows), at most
   `2 * (k / P.baseWindow) + 3` elements change. -/
theorem lemma_consistency_cardinality_repaired {n : ℕ} (P : ScheduleParams) (h0 : P.maxLevel = 0)
    (τ : Fin P.period) (S : DynamicStream α n) (f : Finset α → ℝ) (hf : IsNormMonoSubmod f)
    {k s_cand r : ℕ} (hs : 0 < s_cand) (hsum : r + s_cand + P.baseRobust = k)
    (h2w : 2 * P.baseWindow ≤ P.baseRobust)
    {state : CardStepState α}
    (hsupp : state ∈ (runCardPrefix P τ S f s_cand r n).support) :
    (∀ t < n, isNonTrans P τ t → (state.alg t ∆ prevAlg state.alg t).card ≤ 1) ∧
    IsConsistent state.alg n (2 * ((k / P.baseWindow : ℕ) : ℝ) + 3) := by
  have hinv := runCardPrefix_invariant P h0 τ S f hf hs hsum h2w n hsupp
  have hwl0 : P.winLen 0 = P.baseWindow := P.winLen_zero_of_maxLevel_zero h0
  have hstep_X : ∀ t : ℕ, 0 < t → (S.activeSet t ∆ S.activeSet (t - 1)).card ≤ 1 := by
    intro t ht_pos
    have h1 := S.card_symmDiff_activeSet_step t
    have heq : S.activeSetBefore t = S.activeSet (t - 1) := by
      cases t with
      | zero => omega
      | succ s' => exact S.activeSetBefore_succ s'
    rwa [heq] at h1
  have hnt_step : ∀ t < n, isNonTrans P τ t → (state.alg t ∆ prevAlg state.alg t).card ≤ 1 := by
    intro t ht hnt
    by_cases ht0 : t = 0
    · subst ht0
      simp only [prevAlg_zero]
      rw [card_symmDiff_empty_right]
      exact le_trans (Finset.card_le_card (hinv.alg_subset_active 0 ht)) (S.card_activeSet_le 0)
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hpa : prevAlg state.alg t = state.alg (t - 1) := by
        cases t with
        | zero => omega
        | succ s' => rfl
      rw [hpa]
      have hF_symm : ∀ (I C X_u X Y : Finset α),
          (((I ∪ (C ∩ X) ∪ (X \ X_u)) ∩ X) ∆ ((I ∪ (C ∩ Y) ∪ (Y \ X_u)) ∩ Y)).card ≤
            (X ∆ Y).card := by
        intro I C X_u X Y
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union,
          Finset.mem_sdiff] at hx ⊢
        tauto
      by_cases hnt_prev : isNonTrans P τ (t - 1)
      · rw [hinv.alg_nonTrans t ht hnt, hinv.alg_nonTrans (t - 1) (by omega) hnt_prev]
        have hlast_eq : lastTransBefore P τ 0 t = lastTransBefore P τ 0 (t - 1) :=
          lastTransBefore_pred_of_nonTrans P τ ht_pos hnt_prev
        dsimp only [cardTempSol]
        rw [hlast_eq]
        exact le_trans (hF_symm _ _ _ _ _) (hstep_X t ht_pos)
      · have hprev_win : isInTransWindow P τ (t - 1) :=
          isInTransWindow_of_not_isNonTrans hnt_prev
        have hpred := pred_of_nonTrans_of_inTransWindow P τ ht_pos hnt hprev_win
        rw [h0, hwl0] at hpred
        rcases hpred with ⟨hwle, _, hlast_l, hcov_prev⟩ | ⟨_, hlast_none, hcov_prev⟩
        · set s₀ := t - P.baseWindow
          obtain ⟨p, hp_eq, halg_prev⟩ := hinv.alg_covered (t - 1) (by omega) s₀ hcov_prev
          have hlast_idx : t - 1 - s₀ = P.baseWindow - 1 := by omega
          rw [hlast_idx, cardChunkedTransition_last _ _ P.baseWindow_pos] at halg_prev
          rw [hinv.alg_nonTrans t ht hnt, halg_prev]
          have heq_prev : ((p.1 ∪ p.2) ∩ S.activeSet (t - 1)) ∪
              (S.activeSet (t - 1) \ S.activeSet s₀) =
              (p.1 ∪ (p.2 ∩ S.activeSet (t - 1)) ∪ (S.activeSet (t - 1) \ S.activeSet s₀)) ∩
                S.activeSet (t - 1) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            tauto
          rw [heq_prev]
          dsimp only [cardTempSol]
          rw [hlast_l]
          simp only [lookupCardRef, hp_eq]
          exact le_trans (hF_symm _ _ _ _ _) (hstep_X t ht_pos)
        · have halg_prev := hinv.alg_wrapped (t - 1) (by omega) hnt_prev hcov_prev
          rw [hinv.alg_nonTrans t ht hnt, halg_prev]
          dsimp only [cardTempSol]
          rw [hlast_none]
          simp only [lookupCardRef, Finset.empty_inter, Finset.union_empty, Finset.sdiff_empty,
            Finset.empty_union, Finset.inter_self]
          exact hstep_X t ht_pos
  refine ⟨hnt_step, ?_⟩
  rw [isConsistent_iff]
  intro t ht
  cases hcov : activeWindowCover P τ t with
  | none =>
    by_cases hnt : isNonTrans P τ t
    · have h1 := hnt_step t ht hnt
      have hcast : ((state.alg t ∆ prevAlg state.alg t).card : ℝ) ≤ 1 := by exact_mod_cast h1
      have hnn : (0 : ℝ) ≤ ((k / P.baseWindow : ℕ) : ℝ) := by positivity
      linarith
    · have halg_t := hinv.alg_wrapped t ht hnt hcov
      by_cases ht0 : t = 0
      · subst ht0
        simp only [prevAlg_zero]
        rw [halg_t, card_symmDiff_empty_right]
        have h1 := S.card_activeSet_le 0
        have hcast : ((S.activeSet 0).card : ℝ) ≤ 1 := by exact_mod_cast h1
        have hnn : (0 : ℝ) ≤ ((k / P.baseWindow : ℕ) : ℝ) := by positivity
        linarith
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
        have hpa : prevAlg state.alg t = state.alg (t - 1) := by
          cases t with
          | zero => omega
          | succ s' => rfl
        have ht_lt_w : t < P.baseWindow := wrapped_lt_baseWindow h0 τ hnt hcov
        have hprev_win : isInTransWindow P τ (t - 1) := by
          have hw_t : isInTransWindow P τ t := isInTransWindow_of_not_isNonTrans hnt
          obtain ⟨i, hi, _, j, hj, hlo, hhi⟩ := hw_t
          have hi0 : i = 0 := by omega
          subst hi0
          have hj0 : j = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hj; exact hj
          subst hj0
          rw [P.baseStart_zero] at hlo hhi
          rw [hwl0] at hhi
          have hu_gt : t < unshiftedPos P τ t := by
            by_contra hle
            have hle' : unshiftedPos P τ t ≤ t := Nat.le_of_not_lt hle
            set s₀ := t - unshiftedPos P τ t
            have hs₀_start : isTransStart P τ 0 s₀ := by
              refine ⟨by omega, 0, by simp, ?_⟩
              rw [P.baseStart_zero, unshiftedPos_sub P τ hle' le_rfl, Nat.sub_self]
            have hcs := (activeWindowCover_eq_some_iff P τ t 0 s₀).mpr
              ⟨hs₀_start, by omega, by rw [hwl0]; omega⟩
            rw [hcov] at hcs; cases hcs
          have hu_pred :=
            unshiftedPos_sub P τ (by omega : 1 ≤ t) (by omega : 1 ≤ unshiftedPos P τ t)
          refine ⟨0, Nat.zero_le _, Nat.zero_le _, 0, by simp, ?_, ?_⟩
          · rw [P.baseStart_zero]; omega
          · rw [P.baseStart_zero, hwl0, hu_pred]; omega
        have hnot_nt_prev : ¬ isNonTrans P τ (t - 1) := fun h => h hprev_win
        have hcov_prev : activeWindowCover P τ (t - 1) = none := by
          rw [activeWindowCover_eq_none_iff]
          intro i' s₀ hs₀ hs₀_le
          have hi0 : i' = 0 := by have := hs₀.1; omega
          subst hi0
          rw [hwl0]
          by_contra hlt_c
          have hcs := (activeWindowCover_eq_some_iff P τ t 0 s₀).mpr
            ⟨hs₀, by omega, by rw [hwl0]; omega⟩
          rw [hcov] at hcs; cases hcs
        have halg_prev := hinv.alg_wrapped (t - 1) (by omega) hnot_nt_prev hcov_prev
        rw [hpa, halg_t, halg_prev]
        have h1 := hstep_X t ht_pos
        have hcast : ((S.activeSet t ∆ S.activeSet (t - 1)).card : ℝ) ≤ 1 := by exact_mod_cast h1
        have hnn : (0 : ℝ) ≤ ((k / P.baseWindow : ℕ) : ℝ) := by positivity
        linarith
  | some q =>
    rcases q with ⟨i, s₀⟩
    have hi0 : i = 0 := activeWindowCover_level_zero h0 τ hcov
    subst hi0
    obtain ⟨hstart, hs₀_le, ht_lt⟩ := (activeWindowCover_eq_some_iff P τ t 0 s₀).mp hcov
    rw [hwl0] at ht_lt
    obtain ⟨p, hp_eq, halg_t⟩ := hinv.alg_covered t ht s₀ hcov
    obtain ⟨p', hp'_eq, hp'_supp⟩ := hinv.robust_spec s₀ (lt_of_le_of_lt hs₀_le ht) hstart
    rw [hp_eq, Option.some.injEq] at hp'_eq
    subst hp'_eq
    obtain ⟨_, _, _, hp1_le, hp2_le, _⟩ := robustGreedyPMF_spec hf hs hp'_supp
    have hA_le : (prevAlg state.alg s₀).card ≤ k := by
      cases s₀ with
      | zero => simp [prevAlg_zero]
      | succ s' => exact hinv.alg_card_le s' (by omega)
    have hB_le : (p.1 ∪ p.2).card ≤ k := by
      have := Finset.card_union_le p.1 p.2
      omega
    have hdivA : (prevAlg state.alg s₀ \ (p.1 ∪ p.2)).card / P.baseWindow ≤ k / P.baseWindow :=
      Nat.div_le_div_right (le_trans (Finset.card_le_card Finset.sdiff_subset) hA_le)
    have hdivB : ((p.1 ∪ p.2) \ prevAlg state.alg s₀).card / P.baseWindow ≤ k / P.baseWindow :=
      Nat.div_le_div_right (le_trans (Finset.card_le_card Finset.sdiff_subset) hB_le)
    by_cases hts₀ : t = s₀
    · subst hts₀
      rw [halg_t, Nat.sub_self, Finset.sdiff_self, Finset.union_empty]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [prevAlg_zero]
        rw [card_symmDiff_empty_right]
        have h1 : (cardChunkedTransition ∅ (p.1 ∪ p.2) P.baseWindow 0 ∩ S.activeSet 0).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (S.card_activeSet_le 0)
        have hcast : ((cardChunkedTransition ∅ (p.1 ∪ p.2) P.baseWindow 0 ∩
            S.activeSet 0).card : ℝ) ≤ 1 := by exact_mod_cast h1
        have hnn : (0 : ℝ) ≤ ((k / P.baseWindow : ℕ) : ℝ) := by positivity
        linarith
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
        have hpa_sub : prevAlg state.alg t ⊆ S.activeSet (t - 1) := by
          cases t with
          | zero => omega
          | succ s' => exact hinv.alg_subset_active s' (by omega)
        have hpa_inter : prevAlg state.alg t = prevAlg state.alg t ∩ S.activeSet (t - 1) :=
          (Finset.inter_eq_left.mpr hpa_sub).symm
        have htri := card_symmDiff_triangle
          (cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2) P.baseWindow 0 ∩ S.activeSet t)
          (prevAlg state.alg t ∩ S.activeSet t)
          (prevAlg state.alg t ∩ S.activeSet (t - 1))
        have h1 := card_symmDiff_inter_right_le
          (cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2) P.baseWindow 0)
          (prevAlg state.alg t) (S.activeSet t)
        have h2 := card_symmDiff_inter_left_le (prevAlg state.alg t)
          (S.activeSet t) (S.activeSet (t - 1))
        have hch := cardChunkedTransition_first_symmDiff_le (prevAlg state.alg t) (p.1 ∪ p.2)
          P.baseWindow_pos
        have hX := hstep_X t ht_pos
        have hnat : ((cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2) P.baseWindow 0 ∩
            S.activeSet t) ∆ prevAlg state.alg t).card ≤ 2 * (k / P.baseWindow) + 3 := by
          have heq : ((cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2) P.baseWindow 0 ∩
                S.activeSet t) ∆ prevAlg state.alg t).card =
              ((cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2) P.baseWindow 0 ∩
                S.activeSet t) ∆ (prevAlg state.alg t ∩ S.activeSet (t - 1))).card :=
            congrArg (fun Z => ((cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2)
              P.baseWindow 0 ∩ S.activeSet t) ∆ Z).card) hpa_inter
          rw [heq]
          omega
        have hcast : (((cardChunkedTransition (prevAlg state.alg t) (p.1 ∪ p.2) P.baseWindow 0 ∩
            S.activeSet t) ∆ prevAlg state.alg t).card : ℝ) ≤
            ((2 * (k / P.baseWindow) + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        exact hcast
    · have ht_pos : 0 < t := by omega
      have hcov_prev : activeWindowCover P τ (t - 1) = some (0, s₀) :=
        (activeWindowCover_eq_some_iff P τ (t - 1) 0 s₀).mpr ⟨hstart, by omega, by rw [hwl0]; omega⟩
      obtain ⟨p2, hp2_eq, halg_prev⟩ := hinv.alg_covered (t - 1) (by omega) s₀ hcov_prev
      rw [hp_eq, Option.some.injEq] at hp2_eq
      subst hp2_eq
      have hpa : prevAlg state.alg t = state.alg (t - 1) := by
        cases t with
        | zero => omega
        | succ s' => rfl
      rw [hpa, halg_t, halg_prev]
      have hidx : t - s₀ = (t - 1 - s₀) + 1 := by omega
      rw [hidx]
      have hG_symm : ∀ (M₁ M₀ X₁ X₀ : Finset α),
          (((M₁ ∩ X₁) ∪ (X₁ \ S.activeSet s₀)) ∆ ((M₀ ∩ X₀) ∪ (X₀ \ S.activeSet s₀))).card ≤
            (M₁ ∆ M₀).card + (X₁ ∆ X₀).card := by
        intro M₁ M₀ X₁ X₀
        have hsub : ((M₁ ∩ X₁) ∪ (X₁ \ S.activeSet s₀)) ∆ ((M₀ ∩ X₀) ∪ (X₀ \ S.activeSet s₀)) ⊆
            (M₁ ∆ M₀) ∪ (X₁ ∆ X₀) := by
          intro x hx
          simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_inter,
            Finset.mem_sdiff] at hx ⊢
          by_cases hX1 : x ∈ X₁ <;> by_cases hX0 : x ∈ X₀
          · left
            rcases hx with ⟨hL, hR⟩ | ⟨hL, hR⟩
            · rcases hL with ⟨hM1, _⟩ | ⟨_, hns⟩
              · exact Or.inl ⟨hM1, fun hM0 => hR (Or.inl ⟨hM0, hX0⟩)⟩
              · exact False.elim (hR (Or.inr ⟨hX0, hns⟩))
            · rcases hL with ⟨hM0, _⟩ | ⟨_, hns⟩
              · exact Or.inr ⟨hM0, fun hM1 => hR (Or.inl ⟨hM1, hX1⟩)⟩
              · exact False.elim (hR (Or.inr ⟨hX1, hns⟩))
          · exact Or.inr (Or.inl ⟨hX1, hX0⟩)
          · exact Or.inr (Or.inr ⟨hX0, hX1⟩)
          · exfalso
            rcases hx with ⟨hL, _⟩ | ⟨hL, _⟩
            · rcases hL with ⟨_, h1⟩ | ⟨h1, _⟩ <;> exact hX1 h1
            · rcases hL with ⟨_, h0⟩ | ⟨h0, _⟩ <;> exact hX0 h0
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h1 := hG_symm
        (cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2) P.baseWindow ((t - 1 - s₀) + 1))
        (cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2) P.baseWindow (t - 1 - s₀))
        (S.activeSet t) (S.activeSet (t - 1))
      have hch := cardChunkedTransition_step_symmDiff_le (prevAlg state.alg s₀) (p.1 ∪ p.2)
        (j := t - 1 - s₀) P.baseWindow_pos
      have hX := hstep_X t ht_pos
      have hnat : ((((cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2) P.baseWindow
            ((t - 1 - s₀) + 1) ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet s₀)) ∆
          ((cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2) P.baseWindow (t - 1 - s₀) ∩
            S.activeSet (t - 1)) ∪ (S.activeSet (t - 1) \ S.activeSet s₀)))).card ≤
          2 * (k / P.baseWindow) + 3 := by omega
      have hcast : (((((cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2) P.baseWindow
            ((t - 1 - s₀) + 1) ∩ S.activeSet t) ∪ (S.activeSet t \ S.activeSet s₀)) ∆
          ((cardChunkedTransition (prevAlg state.alg s₀) (p.1 ∪ p.2) P.baseWindow (t - 1 - s₀) ∩
            S.activeSet (t - 1)) ∪ (S.activeSet (t - 1) \ S.activeSet s₀)))).card : ℝ) ≤
          ((2 * (k / P.baseWindow) + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast

/-- **Repaired Theorem 5.1** (`main.tex:713-715, 940-971`):
For every cardinality bound `k : ℕ`, every normalized monotone submodular function `f`, every
precision `ε ∈ (0, 1/2)`, and every dynamic stream `S` of length `n`, `ConsistentCardinality`
maintains a feasible dynamic solution (`|ALG_t| ≤ k`, `ALG_t ⊆ X_t`) with:
1. Expected value at least `(1/2 - 3ε) · f(OPT_t)` at every time step `t < n`;
2. Realization-wise sharp `O(1 / ε³)` consistency: `IsConsistent alg n (8 / ε³ + 3)`
   (repairing the `O(1 / ε²)` claim in `main.tex:714, 933`, refuted in
   `cardinality_inv_sq_consistency_counterexample`). -/
theorem consistentCardinality_approx_and_consistent {n : ℕ} (f : Finset α → ℝ)
    (hf : IsNormMonoSubmod f) (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2)
    (S : DynamicStream α n) :
    (∀ alg ∈ (consistentCardinalityPMF f k ε hε0 hε2 S).support,
      (∀ t < n, (alg t).card ≤ k ∧ alg t ⊆ S.activeSet t) ∧
      IsConsistent alg n (8 / ε ^ 3 + 3)) ∧
    (∀ t < n,
      (1 / 2 - 3 * ε) * cardOpt k f (S.activeSet t) ≤
        expectedVal (consistentCardinalityPMF f k ε hε0 hε2 S) (fun alg => f (alg t))) := by
  unfold consistentCardinalityPMF
  by_cases hk : 4 ≤ ε ^ 3 * (k : ℝ)
  · simp only [hk, ↓reduceDIte]
    set P := cardScheduleParams k ε hε0 hε2 hk
    have hb := cardParams_bounds hε0 hε2 hk
    have hP0 : P.maxLevel = 0 := rfl
    have hP_eps := cardScheduleParams_effEps_le k hε0 hε2 hk
    have hs_pos : 0 < cardS k ε := by omega
    have hsum : cardR k ε + cardS k ε + P.baseRobust = k := hb.2.2.2.2.2.2.2.2.1
    have h2w : 2 * P.baseWindow ≤ P.baseRobust := hb.2.2.1
    have hd_le : (P.baseRobust : ℝ) ≤ ε * (cardS k ε : ℝ) := hb.2.2.2.2.2.2.2.1
    have hcons_le : 2 * ((k / P.baseWindow : ℕ) : ℝ) + 3 ≤ 8 / ε ^ 3 + 3 := by
      have hdiv1 : ((k / P.baseWindow : ℕ) : ℝ) ≤ (k : ℝ) / (P.baseWindow : ℝ) := Nat.cast_div_le
      have hdiv2 : (k : ℝ) / (P.baseWindow : ℝ) ≤ 2 / ε ^ 3 := hb.2.2.2.2.2.1
      have hpos : (0 : ℝ) ≤ 1 / ε ^ 3 := by positivity
      have hring1 : 2 / ε ^ 3 = 2 * (1 / ε ^ 3) := by ring
      have hring2 : 8 / ε ^ 3 = 8 * (1 / ε ^ 3) := by ring
      linarith
    constructor
    · intro alg halg
      rw [PMF.mem_support_bind_iff] at halg
      obtain ⟨τ, _, hmap⟩ := halg
      rw [PMF.mem_support_map_iff] at hmap
      obtain ⟨st, hst, rfl⟩ := hmap
      have hinv := runCardPrefix_invariant P hP0 τ S f hf hs_pos hsum h2w n hst
      have hcons := (lemma_consistency_cardinality_repaired P hP0 τ S f hf hs_pos hsum h2w hst).2
      refine ⟨fun t ht => ⟨hinv.alg_card_le t ht, hinv.alg_subset_active t ht⟩, ?_⟩
      rw [isConsistent_iff] at hcons ⊢
      exact fun t ht => le_trans (hcons t ht) hcons_le
    · intro t ht
      rw [expectedVal_bind (support_randomSchedulingPMF_finite P)
        (fun τ _ => support_map_finite (support_runCardPrefix_finite P τ S f _ _ n) _)]
      have hopt_nn := cardOpt_nonneg k (hf.nonneg ∅) (S.activeSet t)
      have h12_pos : 0 < 1 - 2 * ε := by linarith
      have h11_pos : 0 < 1 - ε := by linarith
      obtain ⟨OPT, hOPT_sub, hOPT_card, hOPT_eq⟩ := exists_cardOpt_eq k f (S.activeSet t)
      -- Pointwise non-transition approximation: `(1 - 2ε) · f(OPT_t) ≤ 2(1 - ε) · f(ALG_t^T)`
      have hnt_approx : ∀ τ : Fin P.period, isNonTrans P τ t →
          (1 / 2 - ε) * cardOpt k f (S.activeSet t) ≤
            expectedVal (runCardPrefix P τ S f (cardS k ε) (cardR k ε) n)
              (fun st => f (st.alg t)) := by
        intro τ hnt
        set μτ := runCardPrefix P τ S f (cardS k ε) (cardR k ε) n
        have hfin_τ := support_runCardPrefix_finite P τ S f (cardS k ε) (cardR k ε) n
        have hpoint : ∀ st ∈ μτ.support,
            (1 - 2 * ε) * cardOpt k f (S.activeSet t) ≤
              2 * (1 - ε) * f (cardTempSol P τ S st.robustOut t) := by
          intro st hst
          obtain ⟨θ, hθ_nn, hθ_I, hθ_mg, hθ_lt⟩ :=
            lemma_theta_card P hP0 τ S f hf hs_pos hsum h2w ht hst
          set algT := cardTempSol P τ S st.robustOut t
          set ref := lookupCardRef S st.robustOut (lastTransBefore P τ 0 t)
          have hsub_OPT : f OPT - f algT ≤ ∑ x ∈ OPT, marginalGain f algT x :=
            hf.submodular.sub_le_sum_marginalGain_full_of_monotone hf.monotone algT OPT
          have hterm : ∀ x ∈ OPT, marginalGain f algT x ≤ θ := by
            intro x hx
            by_cases hxT : x ∈ algT
            · rw [marginalGain_of_mem hxT]; exact hθ_nn
            · exact hθ_mg x (Finset.mem_sdiff.mpr ⟨hOPT_sub hx, hxT⟩)
          have hsum_le : ∑ x ∈ OPT, marginalGain f algT x ≤ (k : ℝ) * θ := by
            calc
              ∑ x ∈ OPT, marginalGain f algT x ≤ ∑ _x ∈ OPT, θ :=
                Finset.sum_le_sum hterm
              _ = (OPT.card : ℝ) * θ := by simp
              _ ≤ (k : ℝ) * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hOPT_card) hθ_nn
          have hOPT_le : cardOpt k f (S.activeSet t) ≤ f algT + (k : ℝ) * θ := by
            rw [← hOPT_eq]; linarith
          have hI_le_T : f ref.1 ≤ f algT :=
            hf.monotone (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
          by_cases hlt : ref.1.card < cardR k ε
          · have hθ0 := hθ_lt hlt
            rw [hθ0, mul_zero, add_zero] at hOPT_le
            have hfT_nn : 0 ≤ f algT := hf.nonneg algT
            nlinarith
          · have hr_le_card : cardR k ε ≤ ref.1.card := Nat.le_of_not_lt hlt
            have h12k_le : (1 - 2 * ε) * (k : ℝ) ≤ (ref.1.card : ℝ) :=
              le_trans hb.2.2.2.2.2.2.2.2.2 (by exact_mod_cast hr_le_card)
            have hkθ : (1 - 2 * ε) * ((k : ℝ) * θ) ≤ f algT := by
              have h1 : (1 - 2 * ε) * ((k : ℝ) * θ) = ((1 - 2 * ε) * (k : ℝ)) * θ := by ring
              rw [h1]
              exact le_trans (mul_le_mul_of_nonneg_right h12k_le hθ_nn) (le_trans hθ_I hI_le_T)
            have hmul : (1 - 2 * ε) * cardOpt k f (S.activeSet t) ≤
                (1 - 2 * ε) * (f algT + (k : ℝ) * θ) :=
              mul_le_mul_of_nonneg_left hOPT_le (le_of_lt h12_pos)
            linarith
        have hexp_T : (1 - 2 * ε) * cardOpt k f (S.activeSet t) ≤
            2 * (1 - ε) * expectedVal μτ (fun st => f (cardTempSol P τ S st.robustOut t)) := by
          rw [← expectedVal_const hfin_τ ((1 - 2 * ε) * cardOpt k f (S.activeSet t)),
            ← expectedVal_const_mul hfin_τ]
          exact expectedVal_mono hfin_τ hpoint
        have hrob := lemma_robustness_card_sharp P hP0 τ S f hf hs_pos (le_of_lt hε0) hd_le
          hsum h2w ht hnt
        linarith
      -- Average over random cyclic shift `τ`
      have hstep : ∀ τ ∈ (randomSchedulingPMF P).support,
          (if isNonTrans P τ t then (1 : ℝ) else 0) *
            ((1 / 2 - ε) * cardOpt k f (S.activeSet t)) ≤
          expectedVal ((runCardPrefix P τ S f (cardS k ε) (cardR k ε) n).map (fun st => st.alg))
            (fun alg => f (alg t)) := by
        intro τ _
        rw [expectedVal_map (support_runCardPrefix_finite P τ S f (cardS k ε) (cardR k ε) n)]
        by_cases hnt : isNonTrans P τ t
        · simp only [hnt, ↓reduceIte, one_mul]
          exact hnt_approx τ hnt
        · simp only [hnt, ↓reduceIte, zero_mul]
          exact expectedVal_nonneg (support_runCardPrefix_finite P τ S f _ _ n)
            fun st _ => hf.nonneg _
      have hmono := expectedVal_mono (support_randomSchedulingPMF_finite P) hstep
      have hmul_c : expectedVal (randomSchedulingPMF P)
          (fun τ => (if isNonTrans P τ t then (1 : ℝ) else 0) *
            ((1 / 2 - ε) * cardOpt k f (S.activeSet t))) =
          (1 - P.effEps) * ((1 / 2 - ε) * cardOpt k f (S.activeSet t)) := by
        have hcomm : expectedVal (randomSchedulingPMF P)
            (fun τ => (if isNonTrans P τ t then (1 : ℝ) else 0) *
              ((1 / 2 - ε) * cardOpt k f (S.activeSet t))) =
            expectedVal (randomSchedulingPMF P)
              (fun τ => ((1 / 2 - ε) * cardOpt k f (S.activeSet t)) *
                (if isNonTrans P τ t then (1 : ℝ) else 0)) :=
          expectedVal_congr (support_randomSchedulingPMF_finite P) fun τ _ => mul_comm _ _
        rw [hcomm, expectedVal_const_mul (support_randomSchedulingPMF_finite P),
          schedule_nontransition_prob P t, mul_comm]
      have h12e_nn : 0 ≤ 1 / 2 - ε := by linarith
      have heps_mul : (1 - ε) * ((1 / 2 - ε) * cardOpt k f (S.activeSet t)) ≤
          (1 - P.effEps) * ((1 / 2 - ε) * cardOpt k f (S.activeSet t)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h12e_nn hopt_nn)
      have hquad : (1 / 2 - 3 * ε) * cardOpt k f (S.activeSet t) ≤
          (1 - ε) * ((1 / 2 - ε) * cardOpt k f (S.activeSet t)) := by
        have hcoeff : 1 / 2 - 3 * ε ≤ (1 - ε) * (1 / 2 - ε) := by nlinarith
        have := mul_le_mul_of_nonneg_right hcoeff hopt_nn
        linarith
      linarith
  · -- Small-`k` regime `ε³ k < 4`: deterministic `submodularGreedy` from `CslibFrontier`
    simp only [hk, ↓reduceDIte]
    have hk_lt : ε ^ 3 * (k : ℝ) < 4 := lt_of_not_ge hk
    have heps3_pos : 0 < ε ^ 3 := pow_pos hε0 3
    have hk_div : (k : ℝ) < 4 / ε ^ 3 := by rwa [lt_div_iff₀ heps3_pos, mul_comm]
    have hspec_t : ∀ t : ℕ,
        (submodularGreedy f (S.activeSet t).toList k).card ≤ k ∧
        submodularGreedy f (S.activeSet t).toList k ⊆ S.activeSet t ∧
        (1 / 2 - 3 * ε) * cardOpt k f (S.activeSet t) ≤
          f (submodularGreedy f (S.activeSet t).toList k) := by
      intro t
      have hto : (S.activeSet t).toList.toFinset = S.activeSet t := by ext x; simp
      have hcard := card_submodularGreedy_le f (S.activeSet t).toList k
      have hsub : submodularGreedy f (S.activeSet t).toList k ⊆ S.activeSet t := by
        simpa [hto] using submodularGreedy_subset_toFinset f (S.activeSet t).toList k
      obtain ⟨OPT, hOPT_sub, hOPT_card, hOPT_eq⟩ := exists_cardOpt_eq k f (S.activeSet t)
      have hgreedy := one_sub_exp_neg_one_mul_le_submodularGreedy hf.submodular hf.monotone
        (hf.nonneg ∅) (S.activeSet t).toList k (by rwa [hto]) hOPT_card
      rw [hOPT_eq] at hgreedy
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hexp_neg : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hopt_nn := cardOpt_nonneg k (hf.nonneg ∅) (S.activeSet t)
      have h12 : (1 / 2 - 3 * ε) * cardOpt k f (S.activeSet t) ≤
          (1 - Real.exp (-1)) * cardOpt k f (S.activeSet t) :=
        mul_le_mul_of_nonneg_right (by linarith) hopt_nn
      exact ⟨hcard, hsub, le_trans h12 hgreedy⟩
    constructor
    · intro alg halg
      rw [PMF.mem_support_pure_iff] at halg
      subst halg
      refine ⟨fun t _ => ⟨(hspec_t t).1, (hspec_t t).2.1⟩, ?_⟩
      rw [isConsistent_iff]
      intro t _
      have h1 := (hspec_t t).1
      have h2 : (prevAlg (fun s => submodularGreedy f (S.activeSet s).toList k) t).card ≤ k := by
        cases t with
        | zero => simp [prevAlg_zero]
        | succ s' => exact (hspec_t s').1
      have hle : ((submodularGreedy f (S.activeSet t).toList k ∆
          prevAlg (fun s => submodularGreedy f (S.activeSet s).toList k) t).card : ℝ) ≤
          2 * (k : ℝ) := by
        have := card_symmDiff_le_card_add (submodularGreedy f (S.activeSet t).toList k)
          (prevAlg (fun s => submodularGreedy f (S.activeSet s).toList k) t)
        have : (submodularGreedy f (S.activeSet t).toList k ∆
          prevAlg (fun s => submodularGreedy f (S.activeSet s).toList k) t).card ≤ 2 * k := by
          omega
        exact_mod_cast this
      have hring : 8 / ε ^ 3 = 2 * (4 / ε ^ 3) := by ring
      linarith
    · intro t _
      rw [expectedVal_pure]
      exact (hspec_t t).2.2

end CardinalityAnalysis

end

end Papers.arxiv_2606_04946
