module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import Papers.arxiv_2602_16170.ConstructiveHeuristics

import PaperLib.Optimization.Combinatorial.FacilityLayout.LocalSearch
import Mathlib.Data.Finset.Max

/-!
# Induced *p*-Median Problem with Upgrades: Local Search, Multi-Start GRASP, and IpMU Bridges

This module formalizes Section 4.3 (`\label{sub:GRASP}`, Algorithms 5 and 6) and the end-to-end
IpMU feasibility bridges of Sergio Salazar, Abraham Duarte, Mauricio G. C. Resende, and J. Manuel
Colmenar, *Metaheuristic algorithms for the induced $p$-median problem with upgrades*
(`IpMU.tex`, arXiv:2602.16170v1):

- Algorithms 3–4 (`khStep*`, `khHeuristic*`, `rclThreshold`, `rclSet*`, `buildStep*`, `buildRun*`)
  are imported and publicly re-exported from `Papers.arxiv_2602_16170.ConstructiveHeuristics`.
- Concrete discrepancy witnesses for Notes 4–6 (`exists_fin3_khLiteral_loops_on_singleton`,
  `exists_fin3_localSearch_argmax_stops_at_non_localMin`, `exists_fin2_grasp_empty_init_stuck`)
  reside in `Papers.arxiv_2602_16170.HeuristicWitnesses`.

1. **Algorithm 5 — Best-Improvement Swap Local Search**: literal
   `localSearchStepLiteral` (`argmax` over `swapNeighborhood`) and stalling lemma
   `localSearchStepLiteral_eq_self_of_exists_max_ge`, repaired `localSearchStep` and
   `localSearch`, cardinality/descent/fixed-point/local-optimality theorems, and exact equivalence
   `localSearch_eq_vndLoop` and termination theorem `vndLoop_localSearch_fst` with
   `Optimization.vndLoop`.
2. **Algorithm 6 — Multi-Start GRASP**: literal `graspUpdateLiteral` and
   `graspRunLiteral`, repaired `Option (Finset V)` incumbent update `graspUpdate`,
   `graspIterState`, `IsGraspVisited`, `graspLoop`, `graspRun`, and full `buildRun`-backed `grasp`.
3. **End-to-End IpMU Feasibility Bridges**: `isIpMUSolFeasible_of_card_evalMedians`,
   `grasp_isIpMUSolFeasible`, and `grasp_isIpMUMilpFeasible`.

## Main declarations

- `Papers.arxiv_2602_16170.localSearchStepLiteral`,
  `Papers.arxiv_2602_16170.localSearchStepLiteral_def`,
  `Papers.arxiv_2602_16170.localSearchStepLiteral_eq_self_of_exists_max_ge`,
  `Papers.arxiv_2602_16170.localSearchStep`,
  `Papers.arxiv_2602_16170.localSearchStep_def`,
  `Papers.arxiv_2602_16170.localSearch`,
  `Papers.arxiv_2602_16170.localSearch_def`,
  `Papers.arxiv_2602_16170.localSearch_eq_vndLoop`,
  `Papers.arxiv_2602_16170.localSearch_card`,
  `Papers.arxiv_2602_16170.localSearch_obj_le`,
  `Papers.arxiv_2602_16170.localSearch_fixedPt`,
  `Papers.arxiv_2602_16170.localSearch_isSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.vndLoop_localSearch_fst`.
- `Papers.arxiv_2602_16170.graspUpdateLiteral`,
  `Papers.arxiv_2602_16170.graspUpdateLiteral_def`,
  `Papers.arxiv_2602_16170.graspUpdateLiteral_empty_of_le`,
  `Papers.arxiv_2602_16170.graspRunLiteralState`,
  `Papers.arxiv_2602_16170.graspRunLiteralState_zero`,
  `Papers.arxiv_2602_16170.graspRunLiteralState_succ`,
  `Papers.arxiv_2602_16170.graspRunLiteral`,
  `Papers.arxiv_2602_16170.graspRunLiteral_def`,
  `Papers.arxiv_2602_16170.graspRunLiteral_eq_empty_of_empty_le`,
  `Papers.arxiv_2602_16170.graspUpdate`,
  `Papers.arxiv_2602_16170.graspUpdate_def`,
  `Papers.arxiv_2602_16170.graspUpdate_none`,
  `Papers.arxiv_2602_16170.graspUpdate_some`,
  `Papers.arxiv_2602_16170.graspIterState`,
  `Papers.arxiv_2602_16170.graspIterState_zero`,
  `Papers.arxiv_2602_16170.graspIterState_succ`,
  `Papers.arxiv_2602_16170.IsGraspVisited`,
  `Papers.arxiv_2602_16170.isGraspVisited_def`,
  `Papers.arxiv_2602_16170.isGraspVisited_iff`,
  `Papers.arxiv_2602_16170.isGraspVisited_zero`,
  `Papers.arxiv_2602_16170.graspLoop`,
  `Papers.arxiv_2602_16170.graspLoop_def`,
  `Papers.arxiv_2602_16170.graspLoop_zero_left`,
  `Papers.arxiv_2602_16170.graspLoop_zero_right`,
  `Papers.arxiv_2602_16170.graspLoop_isSome`,
  `Papers.arxiv_2602_16170.graspRun`,
  `Papers.arxiv_2602_16170.graspRun_def`,
  `Papers.arxiv_2602_16170.graspRun_card`,
  `Papers.arxiv_2602_16170.graspRun_isSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.graspRun_obj_le`,
  `Papers.arxiv_2602_16170.grasp`,
  `Papers.arxiv_2602_16170.grasp_def`,
  `Papers.arxiv_2602_16170.grasp_card`,
  `Papers.arxiv_2602_16170.grasp_isSwapLocalMinimum`,
  `Papers.arxiv_2602_16170.grasp_obj_le`.
- `Papers.arxiv_2602_16170.isIpMUSolFeasible_of_card_evalMedians`,
  `Papers.arxiv_2602_16170.grasp_isIpMUSolFeasible`,
  `Papers.arxiv_2602_16170.grasp_isIpMUMilpFeasible`.

## Source correspondence

- `IpMU.tex` (`arXiv:2602.16170v1`):
  - Algorithm 5 (`\label{alg:SWAP_LS}`, lines 528–562): `localSearchStepLiteral`, `localSearchStep`,
    `localSearch`, `localSearch_eq_vndLoop`.
  - Algorithm 6 (`\label{alg:GRASP}`, lines 564–588): `graspUpdateLiteral`, `graspRunLiteral`,
    `graspUpdate`, `graspIterState`, `graspLoop`, `graspRun`, `grasp`.

## Formalization notes

- **Algorithm 5 selection direction (`IpMU.tex:552`)**: `S' \gets \arg\max_{S \in \Omega}` picks the
  worst swap neighbor instead of `\arg\min`, stalling at non-local-minima
  (`localSearchStepLiteral_eq_self_of_exists_max_ge`; concrete witness in
  `Papers.arxiv_2602_16170.HeuristicWitnesses`).
- **Algorithm 6 empty incumbent and loop guard (`IpMU.tex:571, 574, 579`)**:
  `S^\star \gets \emptyset` has `\mathcal{F}(\emptyset) = 0 \le \mathcal{F}(S)` when `ω ≥ 0` and
  `u \le c^2`, so `\mathcal{F}(S) < \mathcal{F}(S^\star)` never updates `S^\star`
  (`graspUpdateLiteral_empty_of_le`, `graspRunLiteral_eq_empty_of_empty_le`; concrete witness in
  `Papers.arxiv_2602_16170.HeuristicWitnesses`), and `iters ≤ maxIters` runs `maxIters + 1`
  iterations.
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

open PaperLib

/-! ### Algorithm 5: Best-improvement swap local search -/

section SwapLocalSearch

/-- Literal single iteration of Algorithm 5: selects a maximizer `S' ∈ swapNeighborhood V p S`
(`argmax`) and accepts `S'` if `f S' < f S`, otherwise returning `S`. -/
noncomputable def localSearchStepLiteral (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : Finset V) : Finset V := by
  classical
  exact if hΩ : (swapNeighborhood V p S).Nonempty then
    let S' := Classical.choose (Finset.exists_max_image (swapNeighborhood V p S) f hΩ)
    if f S' < f S then S' else S
  else S

/-- Definitional unfolding of `Papers.arxiv_2602_16170.localSearchStepLiteral`. -/
lemma localSearchStepLiteral_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : Finset V) :
    localSearchStepLiteral V f p S = (by
      classical
      exact if hΩ : (swapNeighborhood V p S).Nonempty then
        let S' := Classical.choose (Finset.exists_max_image (swapNeighborhood V p S) f hΩ)
        if f S' < f S then S' else S
      else S) := rfl

/-- Whenever `swapNeighborhood V p S` contains a neighbor `T` with `f S ≤ f T`, literal
`localSearchStepLiteral V f p S` stalls and returns `S`. -/
theorem localSearchStepLiteral_eq_self_of_exists_max_ge {V : Type*} [Fintype V]
    {f : Finset V → ℝ} {p : ℕ} {S T : Finset V} (hT : T ∈ swapNeighborhood V p S)
    (hle : f S ≤ f T) : localSearchStepLiteral V f p S = S := by
  classical
  have hΩ : (swapNeighborhood V p S).Nonempty := ⟨T, hT⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image (swapNeighborhood V p S) f hΩ)
  have hge : f S ≤ f (Classical.choose
      (Finset.exists_max_image (swapNeighborhood V p S) f hΩ)) := hle.trans (hspec.2 T hT)
  rw [localSearchStepLiteral_def]
  simp only [hΩ, ↓reduceDIte, not_lt_of_ge hge, ↓reduceIte]

/-- Repaired best-improvement swap local search step, choosing a minimizer over
`swapNeighborhood V p S` whenever a strictly improving neighbor exists. -/
noncomputable def localSearchStep (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S : Finset V) : Finset V :=
  bestImprovingSwap V f p S

/-- Definitional unfolding of `Papers.arxiv_2602_16170.localSearchStep`. -/
lemma localSearchStep_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    localSearchStep V f p S = bestImprovingSwap V f p S := rfl

/-- Repaired best-improvement swap local search: iterates `bestImprovingSwap V f p` for the
worst-case combinatorial bound `(Fintype.card V).choose p` steps from `S₀`. -/
noncomputable def localSearch (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S₀ : Finset V) : Finset V :=
  (bestImprovingSwap V f p)^[(Fintype.card V).choose p] S₀

/-- Definitional unfolding of `Papers.arxiv_2602_16170.localSearch`. -/
lemma localSearch_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ) (S₀ : Finset V) :
    localSearch V f p S₀ = (bestImprovingSwap V f p)^[(Fintype.card V).choose p] S₀ := rfl

private lemma acceptIfBetter_bestImprovingSwap_snd {V : Type*} [Fintype V]
    (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    (Optimization.acceptIfBetter f (bestImprovingSwap V f p) S).2 =
      bestImprovingSwap V f p S := by
  by_cases hlt : f (bestImprovingSwap V f p S) < f S
  · exact Optimization.acceptIfBetter_snd_of_lt hlt
  · have hfix : bestImprovingSwap V f p S = S := by
      have hlt' := hlt
      classical
      rw [bestImprovingSwap_def] at hlt' ⊢
      split_ifs at hlt' ⊢ with h
      · exact absurd (Classical.choose_spec (exists_min_swapNeighborhood f h.2)).2.1 hlt'
      · rfl
    rw [Optimization.acceptIfBetter_snd_of_le (not_lt.mp hlt), hfix]

private lemma vndSweep_bestImprovingSwap_snd {V : Type*} [Fintype V]
    (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    (Optimization.vndSweep f (fun _ : Fin 1 ↦ bestImprovingSwap V f p) S).2 =
      bestImprovingSwap V f p S := by
  rw [Optimization.vndSweep_def,
    Optimization.vndSweepFrom_of_lt f (fun _ : Fin 1 ↦ bestImprovingSwap V f p) (by decide : 0 < 1)]
  dsimp only
  split_ifs with hr
  · exact acceptIfBetter_bestImprovingSwap_snd f p S
  · rw [Optimization.vndSweepFrom_of_ge f (fun _ : Fin 1 ↦ bestImprovingSwap V f p)
      (le_refl 1) S]
    have hnot : ¬ f (bestImprovingSwap V f p S) < f S := by
      simpa [Optimization.acceptIfBetter_fst_eq_true_iff] using hr
    symm
    rw [← acceptIfBetter_bestImprovingSwap_snd f p S,
      Optimization.acceptIfBetter_snd_of_le (not_lt.mp hnot)]

private lemma vndSweep_bestImprovingSwap_fst_eq_false_iff {V : Type*} [Fintype V]
    (f : Finset V → ℝ) (p : ℕ) (S : Finset V) :
    (Optimization.vndSweep f (fun _ : Fin 1 ↦ bestImprovingSwap V f p) S).1 = false ↔
      bestImprovingSwap V f p S = S := by
  rw [Optimization.vndSweep_fst_eq_false_iff_isLocalMinimum, Optimization.isLocalMinimum_iff]
  refine ⟨fun h ↦ ?_, fun heq _ ↦ by rw [heq]⟩
  rw [← acceptIfBetter_bestImprovingSwap_snd f p S, Optimization.acceptIfBetter_snd_of_le (h 0)]

private lemma vndLoop_bestImprovingSwap_snd {V : Type*} [Fintype V]
    (f : Finset V → ℝ) (p fuel : ℕ) (S : Finset V) :
    (Optimization.vndLoop f (fun _ : Fin 1 ↦ bestImprovingSwap V f p) fuel S).2 =
      (bestImprovingSwap V f p)^[fuel] S := by
  induction fuel generalizing S with
  | zero => simp
  | succ fuel ih =>
    rw [Optimization.vndLoop_succ, Function.iterate_succ_apply]; dsimp only
    split_ifs with hr
    · rw [ih, vndSweep_bestImprovingSwap_snd]
    · have hfalse := Bool.eq_false_iff.mpr hr
      have hfix := (vndSweep_bestImprovingSwap_fst_eq_false_iff f p S).mp hfalse
      rw [Optimization.vndSweep_snd_eq_of_fst_eq_false hfalse, hfix,
        Function.IsFixedPt.iterate hfix fuel]

/-- Exact equivalence between `localSearch V f p S₀` and the single-neighborhood
`Optimization.vndLoop` over `fun _ : Fin 1 ↦ bestImprovingSwap V f p` with fuel
`(Fintype.card V).choose p`. -/
theorem localSearch_eq_vndLoop (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (S₀ : Finset V) :
    localSearch V f p S₀ =
      (Optimization.vndLoop f (fun _ : Fin 1 ↦ bestImprovingSwap V f p)
        ((Fintype.card V).choose p) S₀).2 := by
  rw [localSearch_def, vndLoop_bestImprovingSwap_snd]

/-- `localSearch` preserves the cardinality `p` of the starting configuration `S₀`. -/
theorem localSearch_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ} {S₀ : Finset V}
    (hS₀ : S₀.card = p) : (localSearch V f p S₀).card = p := by
  rw [localSearch_eq_vndLoop]
  exact Optimization.vndLoop_preserves (Feas := fun S : Finset V ↦ S.card = p)
    (fun _ y hy ↦ bestImprovingSwap_card f hy) _ hS₀

/-- `localSearch` never worsens the objective value `f`. -/
theorem localSearch_obj_le {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) (S₀ : Finset V) :
    f (localSearch V f p S₀) ≤ f S₀ := by
  rw [localSearch_eq_vndLoop]
  exact Optimization.vndLoop_snd_le f (fun _ : Fin 1 ↦ bestImprovingSwap V f p)
    ((Fintype.card V).choose p) S₀

private lemma exists_fixedPt_bestImprovingSwap_lt_choose {V : Type*} [Fintype V]
    (f : Finset V → ℝ) {p : ℕ} {S₀ : Finset V} (hS₀ : S₀.card = p) :
    ∃ t < (Fintype.card V).choose p,
      bestImprovingSwap V f p ((bestImprovingSwap V f p)^[t] S₀) =
        (bestImprovingSwap V f p)^[t] S₀ := by
  let step : MedianConfig V p → MedianConfig V p :=
    fun S ↦ ⟨bestImprovingSwap V f p S.1, bestImprovingSwap_card f S.2⟩
  have hstep : ∀ S : MedianConfig V p, step S = S ∨ f (step S).1 < f S.1 := fun S ↦ by
    by_cases hmin : IsSwapLocalMinimum f p S.1
    · exact Or.inl (Subtype.ext (bestImprovingSwap_eq_self_of_isSwapLocalMinimum hmin))
    · exact Or.inr (bestImprovingSwap_lt_of_not_isSwapLocalMinimum S.2 hmin)
  have himp : ∀ S : MedianConfig V p,
      (∃ T ∈ {U : MedianConfig V p | U.1 ∈ swapNeighborhood V p S.1}, f T.1 < f S.1) →
      f (step S).1 < f S.1 := by
    rintro S ⟨T, hT, hlt⟩
    exact bestImprovingSwap_lt_of_not_isSwapLocalMinimum S.2 fun hmin ↦
      not_lt_of_ge (hmin T.1 hT) hlt
  obtain ⟨t, ht, hfix, _⟩ := FacilityLayout.exists_local_min_of_improving_step
    (fun S : MedianConfig V p ↦ f S.1)
    (fun S : MedianConfig V p ↦ {U : MedianConfig V p | U.1 ∈ swapNeighborhood V p S.1})
    step hstep himp ⟨S₀, hS₀⟩
  have hiter : ∀ k : ℕ, (step^[k] ⟨S₀, hS₀⟩).1 = (bestImprovingSwap V f p)^[k] S₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (bestImprovingSwap V f p) ih
  rw [← card_medianConfig V p]
  refine ⟨t, ht, ?_⟩
  have hval := congrArg Subtype.val hfix
  change bestImprovingSwap V f p (step^[t] ⟨S₀, hS₀⟩).1 = (step^[t] ⟨S₀, hS₀⟩).1 at hval
  rwa [hiter t] at hval

/-- Starting from any `p`-element set `S₀`, `localSearch V f p S₀` is a fixed point of
`bestImprovingSwap V f p`. -/
theorem localSearch_fixedPt {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ} {S₀ : Finset V}
    (hS₀ : S₀.card = p) :
    bestImprovingSwap V f p (localSearch V f p S₀) = localSearch V f p S₀ := by
  obtain ⟨t, ht, hfix⟩ := exists_fixedPt_bestImprovingSwap_lt_choose f hS₀
  have hiter : localSearch V f p S₀ = (bestImprovingSwap V f p)^[t] S₀ := by
    rw [localSearch_def,
      show (Fintype.card V).choose p = ((Fintype.card V).choose p - t) + t by omega,
      Function.iterate_add_apply]
    exact Function.IsFixedPt.iterate hfix ((Fintype.card V).choose p - t)
  rw [hiter, hfix]

/-- Starting from any `p`-element set `S₀`, `localSearch V f p S₀` is a swap local minimum of
`f` at size `p`. -/
theorem localSearch_isSwapLocalMinimum {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ}
    {S₀ : Finset V} (hS₀ : S₀.card = p) :
    IsSwapLocalMinimum f p (localSearch V f p S₀) :=
  (bestImprovingSwap_eq_self_iff (localSearch_card f hS₀)).mp (localSearch_fixedPt f hS₀)

private lemma vndLoop_succ_fst_of_fixedPt {V : Type*} [Fintype V] (f : Finset V → ℝ) (p : ℕ) :
    ∀ (k : ℕ) (S : Finset V),
      bestImprovingSwap V f p ((bestImprovingSwap V f p)^[k] S) =
        (bestImprovingSwap V f p)^[k] S →
      (Optimization.vndLoop f (fun _ : Fin 1 ↦ bestImprovingSwap V f p) (k + 1) S).1 = true
  | 0, S, hfix => by
    rw [Optimization.vndLoop_succ]; dsimp only
    have hfalse := (vndSweep_bestImprovingSwap_fst_eq_false_iff f p S).mpr (by simpa using hfix)
    simp [hfalse]
  | k + 1, S, hfix => by
    rw [Optimization.vndLoop_succ]; dsimp only
    split_ifs with hr
    · rw [vndSweep_bestImprovingSwap_snd]
      exact vndLoop_succ_fst_of_fixedPt f p k _
        (by simpa only [Function.iterate_succ_apply] using hfix)
    · rfl

/-- When `S₀.card = p`, the single-neighborhood `Optimization.vndLoop` underlying `localSearch`
terminates with convergence flag `true` within `(Fintype.card V).choose p` steps. -/
theorem vndLoop_localSearch_fst {V : Type*} [Fintype V] (f : Finset V → ℝ) {p : ℕ}
    {S₀ : Finset V} (hS₀ : S₀.card = p) :
    (Optimization.vndLoop f (fun _ : Fin 1 ↦ bestImprovingSwap V f p)
      ((Fintype.card V).choose p) S₀).1 = true := by
  obtain ⟨t, ht, hfix⟩ := exists_fixedPt_bestImprovingSwap_lt_choose f hS₀
  have hconv := vndLoop_succ_fst_of_fixedPt f p t S₀ hfix
  rw [Optimization.vndLoop_eq_of_le_of_fst (by omega) hconv, hconv]

end SwapLocalSearch

/-! ### Algorithm 6: Multi-start GRASP -/

section GraspMultiStart

/-- Literal incumbent update of Algorithm 6 (`IpMU.tex:579`): replaces `Sstar` with `S` iff
`f S < f Sstar`. -/
noncomputable def graspUpdateLiteral {V : Type*} (f : Finset V → ℝ) (Sstar S : Finset V) :
    Finset V := by
  classical exact if f S < f Sstar then S else Sstar

/-- Definitional unfolding of `Papers.arxiv_2602_16170.graspUpdateLiteral`. -/
lemma graspUpdateLiteral_def {V : Type*} (f : Finset V → ℝ) (Sstar S : Finset V) :
    graspUpdateLiteral f Sstar S =
      (by classical exact if f S < f Sstar then S else Sstar) := rfl

/-- When `f ∅ ≤ f S`, `graspUpdateLiteral f ∅ S` leaves the empty incumbent unchanged. -/
@[simp]
theorem graspUpdateLiteral_empty_of_le {V : Type*} {f : Finset V → ℝ} {S : Finset V}
    (hle : f ∅ ≤ f S) : graspUpdateLiteral f ∅ S = ∅ := by
  classical
  simp [graspUpdateLiteral_def, not_lt_of_ge hle]

/-- Step-indexed state `(itersWi, Sstar)` of literal Algorithm 6 initialized at `(0, ∅)` and
terminating when `itersWi > maxItersWi`. -/
noncomputable def graspRunLiteralState (V : Type*) [Fintype V] (f : Finset V → ℝ) (p : ℕ)
    (maxItersWi : ℕ) (builds : ℕ → Finset V) : ℕ → ℕ × Finset V
  | 0 => (0, ∅)
  | k + 1 =>
    let st := graspRunLiteralState V f p maxItersWi builds k
    if st.1 ≤ maxItersWi then
      let cand := localSearch V f p (builds k)
      let S' := graspUpdateLiteral f st.2 cand
      by classical exact if f cand < f st.2 then (0, S') else (st.1 + 1, S')
    else st

/-- At iteration `0`, `Papers.arxiv_2602_16170.graspRunLiteralState` starts at `(0, ∅)`. -/
@[simp, grind =]
theorem graspRunLiteralState_zero (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxItersWi : ℕ)
    (builds : ℕ → Finset V) : graspRunLiteralState V f p maxItersWi builds 0 = (0, ∅) := rfl

/-- One-step recurrence for `Papers.arxiv_2602_16170.graspRunLiteralState`. -/
theorem graspRunLiteralState_succ (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxItersWi : ℕ)
    (builds : ℕ → Finset V) (k : ℕ) :
    graspRunLiteralState V f p maxItersWi builds (k + 1) =
      let st := graspRunLiteralState V f p maxItersWi builds k
      if st.1 ≤ maxItersWi then
        let cand := localSearch V f p (builds k)
        let S' := graspUpdateLiteral f st.2 cand
        by classical exact if f cand < f st.2 then (0, S') else (st.1 + 1, S')
      else st := rfl

/-- Literal Algorithm 6 (`IpMU.tex:570–585`) starting from `S^\star = ∅` and executing while
`iters ≤ maxIters` and `iters_{wi} ≤ maxIters_{wi}`. -/
noncomputable def graspRunLiteral (V : Type*) [Fintype V] (f : Finset V → ℝ)
    (p maxIters maxItersWi : ℕ) (builds : ℕ → Finset V) : Finset V :=
  (graspRunLiteralState V f p maxItersWi builds (maxIters + 1)).2

/-- Definitional unfolding of `Papers.arxiv_2602_16170.graspRunLiteral`. -/
lemma graspRunLiteral_def (V : Type*) [Fintype V] (f : Finset V → ℝ)
    (p maxIters maxItersWi : ℕ) (builds : ℕ → Finset V) :
    graspRunLiteral V f p maxIters maxItersWi builds =
      (graspRunLiteralState V f p maxItersWi builds (maxIters + 1)).2 := rfl

/-- When `f ∅ ≤ f S` for every subset `S`, literal `graspRunLiteral` never replaces `∅`. -/
theorem graspRunLiteral_eq_empty_of_empty_le {V : Type*} [Fintype V] {f : Finset V → ℝ}
    (hle : ∀ S : Finset V, f ∅ ≤ f S) (p maxIters maxItersWi : ℕ) (builds : ℕ → Finset V) :
    graspRunLiteral V f p maxIters maxItersWi builds = ∅ := by
  have hst : ∀ k : ℕ, (graspRunLiteralState V f p maxItersWi builds k).2 = ∅ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [graspRunLiteralState_succ]; dsimp only
      split_ifs with hwi hlt
      · rw [ih] at hlt; exact absurd hlt (not_lt_of_ge (hle _))
      · rw [ih, graspUpdateLiteral_empty_of_le (hle _)]
      · exact ih
  rw [graspRunLiteral_def, hst]

/-- Repaired incumbent update for Algorithm 6 using an `Option (Finset V)` incumbent:
initializes to `(true, some S)` when `best = none`, and replaces `some Sstar` with
`(true, some S)` when `f S < f Sstar` (returning `(false, some Sstar)` otherwise). -/
noncomputable def graspUpdate {V : Type*} (f : Finset V → ℝ) (best : Option (Finset V))
    (S : Finset V) : Bool × Option (Finset V) := by
  classical
  exact match best with
  | none => (true, some S)
  | some Sstar => if f S < f Sstar then (true, some S) else (false, some Sstar)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.graspUpdate`. -/
lemma graspUpdate_def (V : Type*) (f : Finset V → ℝ) (best : Option (Finset V)) (S : Finset V) :
    graspUpdate f best S = (by
      classical
      exact match best with
      | none => (true, some S)
      | some Sstar => if f S < f Sstar then (true, some S) else (false, some Sstar)) := rfl

/-- Evaluating `Papers.arxiv_2602_16170.graspUpdate` with no prior incumbent (`none`)
initializes to `(true, some S)`. -/
@[simp, grind =]
theorem graspUpdate_none {V : Type*} (f : Finset V → ℝ) (S : Finset V) :
    graspUpdate f none S = (true, some S) := rfl

/-- Evaluation of `graspUpdate` on an existing incumbent `some Sstar`. -/
theorem graspUpdate_some {V : Type*} (f : Finset V → ℝ) (Sstar S : Finset V) :
    graspUpdate f (some Sstar) S =
      (by classical exact if f S < f Sstar then (true, some S) else (false, some Sstar)) := rfl

private lemma graspUpdate_isSome {V : Type*} (f : Finset V → ℝ) (best : Option (Finset V))
    (S : Finset V) : (graspUpdate f best S).2.isSome = true := by
  cases best with
  | none => simp
  | some Sstar => classical rw [graspUpdate_some]; split_ifs <;> rfl

private lemma graspUpdate_preserves {V : Type*} (f : Finset V → ℝ) {P : Finset V → Prop}
    {best : Option (Finset V)} {S S' : Finset V}
    (hbest : ∀ T, best = some T → P T) (hS : P S)
    (h : (graspUpdate f best S).2 = some S') : P S' := by
  cases best with
  | none => simp only [graspUpdate_none, Option.some.injEq] at h; exact h ▸ hS
  | some Sstar =>
    classical rw [graspUpdate_some] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    exacts [h ▸ hS, h ▸ hbest Sstar rfl]

private lemma graspUpdate_le_new {V : Type*} {f : Finset V → ℝ} {best : Option (Finset V)}
    {S S' : Finset V} (h : (graspUpdate f best S).2 = some S') : f S' ≤ f S := by
  cases best with
  | none => simp only [graspUpdate_none, Option.some.injEq] at h; rw [h]
  | some Sstar =>
    classical rw [graspUpdate_some] at h
    split_ifs at h with hlt <;> simp only [Option.some.injEq] at h
    exacts [h ▸ le_rfl, h ▸ not_lt.mp hlt]

private lemma graspUpdate_le_old {V : Type*} {f : Finset V → ℝ} {Sstar S S' : Finset V}
    (h : (graspUpdate f (some Sstar) S).2 = some S') : f S' ≤ f Sstar := by
  classical rw [graspUpdate_some] at h
  split_ifs at h with hlt <;> simp only [Option.some.injEq] at h
  exacts [h ▸ hlt.le, h ▸ le_rfl]

/-- Step-indexed state `(itersWi, best)` of repaired multi-start GRASP after `k` iterations,
halting state transitions once `itersWi ≥ maxItersWi`. -/
noncomputable def graspIterState (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxItersWi : ℕ)
    (builds : ℕ → Finset V) : ℕ → ℕ × Option (Finset V)
  | 0 => (0, none)
  | k + 1 =>
    let st := graspIterState V f p maxItersWi builds k
    if st.1 < maxItersWi then
      let cand := localSearch V f p (builds k)
      let upd := graspUpdate f st.2 cand
      (if upd.1 then 0 else st.1 + 1, upd.2)
    else st

/-- At iteration `0`, `Papers.arxiv_2602_16170.graspIterState` starts at `(0, none)`. -/
@[simp, grind =]
theorem graspIterState_zero (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxItersWi : ℕ)
    (builds : ℕ → Finset V) : graspIterState V f p maxItersWi builds 0 = (0, none) := rfl

/-- One-step recurrence for `Papers.arxiv_2602_16170.graspIterState`. -/
theorem graspIterState_succ (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxItersWi : ℕ)
    (builds : ℕ → Finset V) (k : ℕ) :
    graspIterState V f p maxItersWi builds (k + 1) =
      let st := graspIterState V f p maxItersWi builds k
      if st.1 < maxItersWi then
        let cand := localSearch V f p (builds k)
        let upd := graspUpdate f st.2 cand
        (if upd.1 then 0 else st.1 + 1, upd.2)
      else st := rfl

/-- Iteration `k` is visited by `graspLoop` when `k < maxIters` and the non-improving counter has
not yet reached `maxItersWi` prior to step `k`. -/
def IsGraspVisited (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxIters maxItersWi : ℕ)
    (builds : ℕ → Finset V) (k : ℕ) : Prop :=
  k < maxIters ∧ (graspIterState V f p maxItersWi builds k).1 < maxItersWi

/-- Definitional unfolding of `Papers.arxiv_2602_16170.IsGraspVisited`. -/
lemma isGraspVisited_def (V : Type*) [Fintype V] (f : Finset V → ℝ)
    (p maxIters maxItersWi : ℕ) (builds : ℕ → Finset V) (k : ℕ) :
    IsGraspVisited V f p maxIters maxItersWi builds k =
      (k < maxIters ∧ (graspIterState V f p maxItersWi builds k).1 < maxItersWi) := rfl

/-- Characterization of `Papers.arxiv_2602_16170.IsGraspVisited`. -/
@[simp, grind =]
theorem isGraspVisited_iff {V : Type*} [Fintype V] {f : Finset V → ℝ}
    {p maxIters maxItersWi : ℕ} {builds : ℕ → Finset V} {k : ℕ} :
    IsGraspVisited V f p maxIters maxItersWi builds k ↔
      k < maxIters ∧ (graspIterState V f p maxItersWi builds k).1 < maxItersWi := Iff.rfl

/-- Whenever `1 ≤ maxIters` and `1 ≤ maxItersWi`, iteration `0` is visited. -/
theorem isGraspVisited_zero {V : Type*} [Fintype V] (f : Finset V → ℝ) {p maxIters maxItersWi : ℕ}
    (builds : ℕ → Finset V) (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    IsGraspVisited V f p maxIters maxItersWi builds 0 := by
  rw [isGraspVisited_iff, graspIterState_zero]; exact ⟨hIters, hWi⟩

/-- Repaired multi-start GRASP loop returning `Option (Finset V)`: executes at most `maxIters`
iterations and stops early after `maxItersWi` consecutive iterations without improvement. -/
noncomputable def graspLoop (V : Type*) [Fintype V] (f : Finset V → ℝ)
    (p maxIters maxItersWi : ℕ) (builds : ℕ → Finset V) : Option (Finset V) :=
  (graspIterState V f p maxItersWi builds maxIters).2

/-- Definitional unfolding of `Papers.arxiv_2602_16170.graspLoop`. -/
lemma graspLoop_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxIters maxItersWi : ℕ)
    (builds : ℕ → Finset V) :
    graspLoop V f p maxIters maxItersWi builds =
      (graspIterState V f p maxItersWi builds maxIters).2 := rfl

/-- With `maxIters = 0`, `Papers.arxiv_2602_16170.graspLoop` executes zero iterations and
returns `none`. -/
@[simp, grind =]
theorem graspLoop_zero_left (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxItersWi : ℕ)
    (builds : ℕ → Finset V) : graspLoop V f p 0 maxItersWi builds = none := rfl

/-- With `maxItersWi = 0`, `Papers.arxiv_2602_16170.graspLoop` executes zero iterations and
returns `none`. -/
@[simp, grind =]
theorem graspLoop_zero_right (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxIters : ℕ)
    (builds : ℕ → Finset V) : graspLoop V f p maxIters 0 builds = none := by
  rw [graspLoop_def]
  induction maxIters with
  | zero => rfl
  | succ k ih =>
    rw [graspIterState_succ]; dsimp only
    simp only [Nat.not_lt_zero, ↓reduceIte]; exact ih

private lemma graspIterState_preserves {V : Type*} [Fintype V] (f : Finset V → ℝ)
    {p maxItersWi : ℕ} (builds : ℕ → Finset V)
    (P : Finset V → Prop) (hP : ∀ k, P (localSearch V f p (builds k))) :
    ∀ k : ℕ, ∀ S, (graspIterState V f p maxItersWi builds k).2 = some S → P S
  | 0, _, h => by simp at h
  | k + 1, S, h => by
    rw [graspIterState_succ] at h; dsimp only at h
    by_cases hwi : (graspIterState V f p maxItersWi builds k).1 < maxItersWi
    · simp only [hwi, ↓reduceIte] at h
      exact graspUpdate_preserves f (graspIterState_preserves f builds P hP k) (hP k) h
    · simp only [hwi, ↓reduceIte] at h
      exact graspIterState_preserves f builds P hP k S h

private lemma graspIterState_isSome_mono {V : Type*} [Fintype V] (f : Finset V → ℝ)
    (p maxItersWi : ℕ) (builds : ℕ → Finset V) :
    ∀ {m n : ℕ}, m ≤ n →
      (graspIterState V f p maxItersWi builds m).2.isSome = true →
      (graspIterState V f p maxItersWi builds n).2.isSome = true := by
  intro m n hmn hm
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact hm
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · rw [graspIterState_succ]; dsimp only
      by_cases hwi : (graspIterState V f p maxItersWi builds n).1 < maxItersWi
      · simp only [hwi, ↓reduceIte]; exact graspUpdate_isSome f _ _
      · simp only [hwi, ↓reduceIte]; exact ih (Nat.lt_succ_iff.mp hlt)
    · exact hm

private lemma graspIterState_mono {V : Type*} [Fintype V] (f : Finset V → ℝ)
    (p maxItersWi : ℕ) (builds : ℕ → Finset V) :
    ∀ {m n : ℕ}, m ≤ n → ∀ S_m S_n,
      (graspIterState V f p maxItersWi builds m).2 = some S_m →
      (graspIterState V f p maxItersWi builds n).2 = some S_n → f S_n ≤ f S_m := by
  intro m n hmn S_m S_n hSm hSn
  induction n generalizing S_n with
  | zero =>
    obtain rfl : m = 0 := by omega
    rw [hSm] at hSn; cases hSn; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | rfl
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      obtain ⟨S_prev, hprev⟩ := Option.isSome_iff_exists.mp
        (graspIterState_isSome_mono f p maxItersWi builds hle (by simp [hSm]))
      have ih_prev := ih hle S_prev hprev
      rw [graspIterState_succ] at hSn; dsimp only at hSn
      by_cases hwi : (graspIterState V f p maxItersWi builds n).1 < maxItersWi
      · simp only [hwi, ↓reduceIte, hprev] at hSn
        exact (graspUpdate_le_old hSn).trans ih_prev
      · simp only [hwi, ↓reduceIte, hprev] at hSn; cases hSn; exact ih_prev
    · rw [hSm] at hSn; cases hSn; exact le_rfl

/-- Whenever `1 ≤ maxIters` and `1 ≤ maxItersWi`, `graspLoop` returns `some S*`. -/
theorem graspLoop_isSome {V : Type*} [Fintype V] (f : Finset V → ℝ) {p maxIters maxItersWi : ℕ}
    (builds : ℕ → Finset V) (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    (graspLoop V f p maxIters maxItersWi builds).isSome = true := by
  have h1 : (graspIterState V f p maxItersWi builds 1).2.isSome = true := by
    rw [graspIterState_succ]; dsimp only
    have h0 : (graspIterState V f p maxItersWi builds 0).1 < maxItersWi := by
      rw [graspIterState_zero]; exact hWi
    simp only [h0, ↓reduceIte]
    exact graspUpdate_isSome f _ _
  exact graspIterState_isSome_mono f p maxItersWi builds hIters h1

/-- Repaired multi-start GRASP runner returning the best local-minimum configuration found (or `∅`
if zero iterations are performed). -/
noncomputable def graspRun (V : Type*) [Fintype V] (f : Finset V → ℝ)
    (p maxIters maxItersWi : ℕ) (builds : ℕ → Finset V) : Finset V :=
  (graspLoop V f p maxIters maxItersWi builds).getD ∅

/-- Definitional unfolding of `Papers.arxiv_2602_16170.graspRun`. -/
lemma graspRun_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (p maxIters maxItersWi : ℕ)
    (builds : ℕ → Finset V) :
    graspRun V f p maxIters maxItersWi builds =
      (graspLoop V f p maxIters maxItersWi builds).getD ∅ := rfl

/-- When `1 ≤ maxIters`, `1 ≤ maxItersWi`, and every constructed set has size `p`,
`graspRun` returns a subset of exact cardinality `p`. -/
theorem graspRun_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {p maxIters maxItersWi : ℕ}
    {builds : ℕ → Finset V} (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi)
    (hbuilds : ∀ k, (builds k).card = p) :
    (graspRun V f p maxIters maxItersWi builds).card = p := by
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (graspLoop_isSome f builds hIters hWi)
  rw [graspRun_def, hS, Option.getD_some]
  exact graspIterState_preserves f builds (fun T ↦ T.card = p)
    (fun k ↦ localSearch_card f (hbuilds k)) maxIters S hS

/-- When `1 ≤ maxIters`, `1 ≤ maxItersWi`, and every constructed set has size `p`,
`graspRun` returns a swap local minimum of `f` at size `p`. -/
theorem graspRun_isSwapLocalMinimum {V : Type*} [Fintype V] (f : Finset V → ℝ)
    {p maxIters maxItersWi : ℕ} {builds : ℕ → Finset V}
    (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) (hbuilds : ∀ k, (builds k).card = p) :
    IsSwapLocalMinimum f p (graspRun V f p maxIters maxItersWi builds) := by
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (graspLoop_isSome f builds hIters hWi)
  rw [graspRun_def, hS, Option.getD_some]
  exact graspIterState_preserves f builds (IsSwapLocalMinimum f p)
    (fun k ↦ localSearch_isSwapLocalMinimum f (hbuilds k)) maxIters S hS

/-- For every visited iteration `k`, `graspRun` achieves objective at most
`f (localSearch V f p (builds k)) ≤ f (builds k)`. -/
theorem graspRun_obj_le {V : Type*} [Fintype V] (f : Finset V → ℝ)
    {p maxIters maxItersWi : ℕ} {builds : ℕ → Finset V} {k : ℕ}
    (hk : IsGraspVisited V f p maxIters maxItersWi builds k) :
    f (graspRun V f p maxIters maxItersWi builds) ≤ f (localSearch V f p (builds k)) ∧
      f (localSearch V f p (builds k)) ≤ f (builds k) := by
  obtain ⟨hk_lt, hk_wi⟩ := isGraspVisited_iff.mp hk
  have hk1_some : (graspIterState V f p maxItersWi builds (k + 1)).2.isSome = true := by
    rw [graspIterState_succ]; dsimp only; simp only [hk_wi, ↓reduceIte]
    exact graspUpdate_isSome f _ _
  obtain ⟨S_k, hS_k⟩ := Option.isSome_iff_exists.mp hk1_some
  have h1 : 1 ≤ maxIters := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk_lt)
  have h2 : 1 ≤ maxItersWi := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk_wi)
  obtain ⟨S_n, hS_n⟩ := Option.isSome_iff_exists.mp (graspLoop_isSome f builds h1 h2)
  have hSk_le : f S_k ≤ f (localSearch V f p (builds k)) := by
    rw [graspIterState_succ] at hS_k; dsimp only at hS_k; simp only [hk_wi, ↓reduceIte] at hS_k
    exact graspUpdate_le_new hS_k
  have hSn_le : f S_n ≤ f S_k :=
    graspIterState_mono f p maxItersWi builds hk_lt S_k S_n hS_k hS_n
  rw [graspRun_def, hS_n, Option.getD_some]
  exact ⟨hSn_le.trans hSk_le, localSearch_obj_le f p (builds k)⟩

/-- Complete repaired GRASP heuristic combining `buildRun` (Algorithm 4) and `localSearch`
(Algorithm 5) inside the multi-start `graspRun` loop (Algorithm 6). -/
noncomputable def grasp (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (p maxIters maxItersWi : ℕ) (pick : ℕ → ℕ → Finset V → V) : Finset V :=
  graspRun V f p maxIters maxItersWi (fun k ↦ buildRun V f α (pick k) p)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.grasp`. -/
lemma grasp_def (V : Type*) [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    (p maxIters maxItersWi : ℕ) (pick : ℕ → ℕ → Finset V → V) :
    grasp V f α p maxIters maxItersWi pick =
      graspRun V f p maxIters maxItersWi (fun k ↦ buildRun V f α (pick k) p) := rfl

/-- `grasp` returns a median set of exact cardinality `p` whenever `α ≤ 1`,
`p ≤ Fintype.card V`, `1 ≤ maxIters`, and `1 ≤ maxItersWi`. -/
theorem grasp_card {V : Type*} [Fintype V] (f : Finset V → ℝ) {α : ℝ}
    {p maxIters maxItersWi : ℕ} (pick : ℕ → ℕ → Finset V → V)
    (hα1 : α ≤ 1) (hp : p ≤ Fintype.card V)
    (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    (grasp V f α p maxIters maxItersWi pick).card = p := by
  rw [grasp_def]
  exact graspRun_card f hIters hWi fun k ↦ buildRun_card_eq f hα1 (pick k) hp

/-- `grasp` returns a swap local minimum of `f` at size `p` whenever `α ≤ 1`,
`p ≤ Fintype.card V`, `1 ≤ maxIters`, and `1 ≤ maxItersWi`. -/
theorem grasp_isSwapLocalMinimum {V : Type*} [Fintype V] (f : Finset V → ℝ) {α : ℝ}
    {p maxIters maxItersWi : ℕ} (pick : ℕ → ℕ → Finset V → V)
    (hα1 : α ≤ 1) (hp : p ≤ Fintype.card V)
    (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    IsSwapLocalMinimum f p (grasp V f α p maxIters maxItersWi pick) := by
  rw [grasp_def]
  exact graspRun_isSwapLocalMinimum f hIters hWi fun k ↦ buildRun_card_eq f hα1 (pick k) hp

/-- For every visited iteration `k`, `grasp` attains objective at most the local-search improvement
of `buildRun V f α (pick k) p` and at most `f (buildRun V f α (pick k) p)`. -/
theorem grasp_obj_le {V : Type*} [Fintype V] (f : Finset V → ℝ) (α : ℝ)
    {p maxIters maxItersWi : ℕ} (pick : ℕ → ℕ → Finset V → V) {k : ℕ}
    (hk : IsGraspVisited V f p maxIters maxItersWi (fun j ↦ buildRun V f α (pick j) p) k) :
    f (grasp V f α p maxIters maxItersWi pick) ≤
        f (localSearch V f p (buildRun V f α (pick k) p)) ∧
      f (localSearch V f p (buildRun V f α (pick k) p)) ≤ f (buildRun V f α (pick k) p) := by
  rw [grasp_def]; exact graspRun_obj_le f hk

end GraspMultiStart

/-! ### End-to-end IpMU feasibility and optimality bridge -/

section IpMUBridge

variable {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Any `p`-element median set `S` (`1 ≤ p`) induces a combinatorially feasible IpMU solution
`(S, serveMedian C1 C2 S, relaxEdges ...)` attaining objective `evalMedians ω B u C1 C2 FP S`. -/
theorem isIpMUSolFeasible_of_card_evalMedians {p : ℕ} {B : ℝ} {u : Arc V → ℝ}
    {C1 C2 : V → V → ℝ} {FP : V → V → Finset (Arc V)} {ω : V → ℝ} {S : Finset V}
    (hp : 1 ≤ p) (hS : S.card = p) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B) :
    let assign := serveMedian C1 C2 S
    let b := relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S)
    IsIpMUSolFeasible p B u C1 S assign b ∧
      ipmuSolObjective ω C2 FP assign b = evalMedians ω B u C1 C2 FP S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (hS ▸ hp)
  have hfeas := relaxEdges_feasible (V := V) hu hB (edgeUpgradeWeight ω C1 C2 FP S)
  refine ⟨⟨hS, fun i ↦ serveMedian_mem hSne i, fun i s hs ↦ serveMedian_time_le hSne i hs,
    fun a ↦ ⟨hfeas.nonneg (Finset.mem_univ a), hfeas.le_cap (Finset.mem_univ a)⟩,
    by simpa using hfeas.budget_le⟩, ?_⟩
  rw [evalMedians_of_nonempty ω B u C1 C2 FP hSne]

/-- Running `grasp` on `evalMedians` over a strongly connected bi-weighted digraph produces a
swap local minimum whose induced assignment and `relaxEdges` allocation satisfy `IsIpMUSolFeasible`
and attain the `evalMedians` objective. -/
theorem grasp_isIpMUSolFeasible {c1 c2 u : Arc V → ℝ} {ω : V → ℝ} {B α : ℝ}
    {p maxIters maxItersWi : ℕ} (pick : ℕ → ℕ → Finset V → V)
    (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (hα1 : α ≤ 1) (hp1 : 1 ≤ p) (hpV : p ≤ Fintype.card V)
    (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    let C1 := fastestTime c1 c2 hc1 hsc
    let C2 := fastestCost c1 c2 hc1 hsc
    let FP := fastestArcs c1 c2 hc1 hsc
    let f := evalMedians ω B u C1 C2 FP
    let S := grasp V f α p maxIters maxItersWi pick
    let assign := serveMedian C1 C2 S
    let b := relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S)
    IsIpMUSolFeasible p B u C1 S assign b ∧ IsSwapLocalMinimum f p S ∧
      ipmuSolObjective ω C2 FP assign b = f S := by
  intro C1 C2 FP f S assign b
  have hsol := isIpMUSolFeasible_of_card_evalMedians (B := B) (u := u) (C1 := C1) (C2 := C2)
    (FP := FP) (ω := ω) hp1 (grasp_card f pick hα1 hpV hIters hWi) hu hB
  exact ⟨hsol.1, grasp_isSwapLocalMinimum f pick hα1 hpV hIters hWi, hsol.2⟩

/-- Running `grasp` on `evalMedians` lifts via `IsIpMUSolFeasible.toMilp` to a repaired MILP
feasible solution `(solMedianVec S, solAssignMat assign, b)` attaining `f S`. -/
theorem grasp_isIpMUMilpFeasible {c1 c2 u : Arc V → ℝ} {ω : V → ℝ} {B α : ℝ}
    {p maxIters maxItersWi : ℕ} (pick : ℕ → ℕ → Finset V → V)
    (hc1 : ∀ a, 0 ≤ c1 a) (hsc : IsStronglyConnected V) (hu : ∀ a, 0 ≤ u a) (hB : 0 ≤ B)
    (hα1 : α ≤ 1) (hp1 : 1 ≤ p) (hpV : p ≤ Fintype.card V)
    (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    let C1 := fastestTime c1 c2 hc1 hsc
    let C2 := fastestCost c1 c2 hc1 hsc
    let FP := fastestArcs c1 c2 hc1 hsc
    let f := evalMedians ω B u C1 C2 FP
    let S := grasp V f α p maxIters maxItersWi pick
    let assign := serveMedian C1 C2 S
    let b := relaxEdges V B u (edgeUpgradeWeight ω C1 C2 FP S)
    IsIpMUMilpFeasible p B u C1 (solMedianVec S) (solAssignMat assign) b ∧
      IsSwapLocalMinimum f p S ∧ ipmuObjective ω C2 FP (solAssignMat assign) b = f S := by
  intro C1 C2 FP f S assign b
  obtain ⟨hsol, hmin, hobj⟩ :=
    grasp_isIpMUSolFeasible pick hc1 hsc hu hB hα1 hp1 hpV hIters hWi
  exact ⟨hsol.toMilp, hmin, (ipmuObjective_solAssignMat ω C2 FP assign b).trans hobj⟩

end IpMUBridge

end Papers.arxiv_2602_16170
