module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029,
   https://arxiv.org/abs/2607.29029. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.Case5Stability
public import Papers.arxiv_2607_29029.Case6WeakSol
public import Papers.arxiv_2607_29029.Case7WeakSol
public import Papers.arxiv_2607_29029.ClassicalRarefactionInteractions
public import Papers.arxiv_2607_29029.ClassicalShockInteractions
public import Papers.arxiv_2607_29029.NumericalScheme

/-!
# Theorem 3.1: Global Weak Solutions and Radon-Measure Stability of Riemann Solutions

This module synthesizes the complete wave-interaction classification (Cases 1–7 and all
equality/vacuum boundaries) to prove the main theorem of the paper and
Remark 1 under standard Lean axioms:

1. **Exhaustive regime classification**: every triple `(vMinus, vMid, vPlus) ∈ [0, ∞)^3` falls
   into one of the five interaction regimes (Regimes A, B, C, D1, D2), and the two local Riemann
   problems at `x = -ε` and `x = ε` can never simultaneously generate initial delta-shock waves
   (`not_both_initial_deltaShock`).
2. **Global Cauchy and distributional weak solutions**: for every continuous
   damping rate `σ : ℝ → ℝ`, all physical states `(vMinus, wMinus), (vMid, wMid), (vPlus, wPlus)`
   in `[0, ∞) × ℝ`, and every perturbation scale `ε > 0`, the unified perturbed Riemann solution
   `(perturbedRiemannSolV, perturbedRiemannSolWMeasure)` satisfies both `IsCauchyWeakSolution`
   and `IsDistributionalWeakSolution` with initial data `\label{PRP}`.
3. **Vanishing-perturbation stability**: as `ε → 0⁺`, `perturbedRiemannSolV`
   converges to `riemannSolV` in `L¹_loc([-R, R] × [0, T])`, and `(perturbedRiemannSolVMeasure,
   perturbedRiemannSolWMeasure)` converges to `(riemannSolVMeasure, riemannSolWMeasure)` in the
   locally finite signed Radon measure space `M_loc(ClosedUpperHalfPlane)`.
4. **Classical `L¹_loc` convergence (Remark 1)**: whenever neither local Riemann problem generates
   a delta shock (`isClassicalWaveInteraction`, covering Cases 1–4 and all classical boundaries),
   the second component carries zero singular Dirac mass and `perturbedRiemannSolWReg` also
   converges to `riemannSolWReg` in `L¹_loc([-R, R] × [0, T])`.
5. **Intended-domain joint non-vacuity**: `exists_nondegenerate_perturbedRiemann_witness`
   instantiates all hypotheses jointly on the bounded-growth chromatography rate `numericalSigma`
   for both classical and delta-shock benchmark initial data.

## Main declarations

* `Papers.arxiv_2607_29029.isClassicalWaveInteraction`,
  `Papers.arxiv_2607_29029.perturbed_riemann_regime_cases`: exhaustive classification of
  `[0, ∞)^3` into classical and delta-shock interaction regimes.
* `Papers.arxiv_2607_29029.perturbedRiemannSolV`,
  `Papers.arxiv_2607_29029.perturbedRiemannSolWReg`,
  `Papers.arxiv_2607_29029.perturbedRiemannSolVMeasure`,
  `Papers.arxiv_2607_29029.perturbedRiemannSolWMeasure`: unified global perturbed Riemann
  solution across all `0 ≤ vMinus, 0 ≤ vMid, 0 ≤ vPlus`.
* `Papers.arxiv_2607_29029.isCauchyWeakSolution_perturbedRiemannSol`,
  `Papers.arxiv_2607_29029.isDistributionalWeakSolution_perturbedRiemannSol`,
  `Papers.arxiv_2607_29029.tendsto_perturbedRiemannSol_as_eps_zero`,
  `Papers.arxiv_2607_29029.main_thm_global_weak_and_stability`: Theorem 3.1.
* `Papers.arxiv_2607_29029.tendsto_perturbedRiemannSol_L1_classical`: Remark 1 `L¹_loc` stability
  for classical wave interactions.
* `Papers.arxiv_2607_29029.exists_nondegenerate_perturbedRiemann_witness`: concrete joint
  non-vacuity witness on `numericalSigma` for Cases 1 and 7.

## Source correspondence

* `\label{main_thm}` (Section 3, Theorem 3.1) — `isCauchyWeakSolution_perturbedRiemannSol`,
  `isDistributionalWeakSolution_perturbedRiemannSol`, `tendsto_perturbedRiemannSol_as_eps_zero`,
  `main_thm_global_weak_and_stability`.
* Section 3, Remark 1 — `isClassicalWaveInteraction`, `isClassicalWaveInteraction_iff`,
  `tendsto_perturbedRiemannSol_L1_classical`.
* Section 3, Remarks 3 & 4 — `perturbed_riemann_regime_cases`, `not_both_initial_deltaShock`.

## Formalization Notes

None (all source discrepancies are documented with counterexamples in `Case5Stability` and
`NumericalScheme`, and resolved in the unified solution).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Exhaustive Regime Classification on `[0, ∞)³` -/

/-- Predicate characterizing classical wave interactions (Cases 1–4 and their classical equality
or vacuum boundaries), i.e., triples `(vMinus, vMid, vPlus)` for which neither the left local
Riemann problem at `-ε` nor the right local Riemann problem at `ε` generates an initial delta
shock. -/
def isClassicalWaveInteraction (vMinus vMid vPlus : ℝ) : Prop :=
  ¬ (vMinus = 0 ∧ 0 < vMid) ∧ ¬ (vMid = 0 ∧ 0 < vPlus)

theorem isClassicalWaveInteraction_def (vMinus vMid vPlus : ℝ) :
    isClassicalWaveInteraction vMinus vMid vPlus =
      (¬ (vMinus = 0 ∧ 0 < vMid) ∧ ¬ (vMid = 0 ∧ 0 < vPlus)) := by
  unfold isClassicalWaveInteraction; rfl

private lemma regime_D2_of_not_others {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus))
    (hB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)))
    (hC : ¬ (vMid = 0 ∧ 0 < vPlus))
    (hD1 : ¬ (vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus)) :
    vMinus = 0 ∧ 0 < vMid ∧ vPlus < vMid := by
  rcases hvMinus.eq_or_lt with rfl | hvm
  · rcases hvMid.eq_or_lt with rfl | hvd
    · rcases hvPlus.eq_or_lt with rfl | hvp
      · exact (hB (Or.inr ⟨rfl, rfl, rfl⟩)).elim
      · exact (hC ⟨rfl, hvp⟩).elim
    · refine ⟨rfl, hvd, ?_⟩
      by_contra hle
      exact hD1 ⟨rfl, hvd, not_lt.mp hle⟩
  · rcases hvMid.eq_or_lt with rfl | hvd
    · rcases hvPlus.eq_or_lt with rfl | hvp
      · exact (hB (Or.inl ⟨hvm, le_rfl, le_rfl⟩)).elim
      · exact (hC ⟨rfl, hvp⟩).elim
    · by_cases hlt : vMid < vPlus
      · exact (hA ⟨hvm, hvd, hlt⟩).elim
      · exact (hB (Or.inl ⟨hvm, hvPlus, not_lt.mp hlt⟩)).elim

/-- **Exhaustive 5-Regime Classification**: every physical triple `(vMinus, vMid, vPlus)` with
`0 ≤ vMinus`, `0 ≤ vMid`, `0 ≤ vPlus` belongs to one of the five interaction regimes (Regimes A,
B, C, D1, D2). -/
theorem perturbed_riemann_regime_cases {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) ∨
      ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) ∨
      (0 ≤ vMinus ∧ vMid = 0 ∧ 0 < vPlus) ∨
      (vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus) ∨
      (vMinus = 0 ∧ 0 ≤ vPlus ∧ vPlus < vMid) := by
  by_cases hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus
  · exact Or.inl hA
  · by_cases hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
        (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)
    · exact Or.inr (Or.inl hB)
    · by_cases hC : vMid = 0 ∧ 0 < vPlus
      · exact Or.inr (Or.inr (Or.inl ⟨hvMinus, hC.1, hC.2⟩))
      · by_cases hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus
        · exact Or.inr (Or.inr (Or.inr (Or.inl hD1)))
        · obtain ⟨rfl, _, hlt⟩ := regime_D2_of_not_others hvMinus hvMid hvPlus hA hB hC hD1
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvPlus, hlt⟩)))

/-- Equivalence between `isClassicalWaveInteraction` and belonging to the classical shock or
classical rarefaction regimes (Cases 1–4 and their classical boundaries). -/
theorem isClassicalWaveInteraction_iff {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    isClassicalWaveInteraction vMinus vMid vPlus ↔
      (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) ∨
        ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
  rw [isClassicalWaveInteraction_def]
  constructor
  · rintro ⟨hL, hR⟩
    rcases perturbed_riemann_regime_cases hvMinus hvMid hvPlus with
      hA | hB | ⟨_, hvd0, hvp⟩ | ⟨hvm0, hvd, _⟩ | ⟨hvm0, _, hlt⟩
    · exact Or.inl hA
    · exact Or.inr hB
    · exact (hR ⟨hvd0, hvp⟩).elim
    · exact (hL ⟨hvm0, hvd⟩).elim
    · exact (hL ⟨hvm0, hvPlus.trans_lt hlt⟩).elim
  · rintro (⟨hvm, hvd, _⟩ | (⟨hvm, _, _⟩ | ⟨rfl, rfl, rfl⟩))
    · exact ⟨fun h ↦ hvm.ne' h.1, fun h ↦ hvd.ne' h.1⟩
    · exact ⟨fun h ↦ hvm.ne' h.1, fun ⟨hvd0, hvp⟩ ↦ by linarith⟩
    · exact ⟨fun h ↦ lt_irrefl 0 h.2, fun h ↦ lt_irrefl 0 h.2⟩

/-! ### 2. Unified Global Perturbed Riemann Solution and Branch Reductions -/

/-- Unified global first-component solution `v_ε(x, t)` of the perturbed Riemann problem across
all physical initial states `(vMinus, vMid, vPlus) ∈ [0, ∞)³`. -/
noncomputable def perturbedRiemannSolV (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) : ℝ :=
  if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolV σ vMinus vMid vPlus ε x t
  else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolV σ vMinus vMid vPlus ε x t
  else if vMid = 0 ∧ 0 < vPlus then
    case5SolV σ vMinus vPlus ε x t
  else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolV σ vMid vPlus ε x t
  else
    case7SolV σ vMid vPlus ε x t

/-- Unified global regular second-component field `w_ε^reg(x, t)` of the perturbed Riemann
problem across all physical initial states. -/
noncomputable def perturbedRiemannSolWReg (σ : ℝ → ℝ)
    (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
  else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
  else if vMid = 0 ∧ 0 < vPlus then
    case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t
  else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t
  else
    case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t

/-- Unified global signed Radon measure `v_ε ∈ M_loc(ClosedUpperHalfPlane)` associated with
`perturbedRiemannSolV` for all `0 ≤ vMinus`, `0 ≤ vMid`, `0 ≤ vPlus`. -/
noncomputable def perturbedRiemannSolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus : ℝ) (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (ε : ℝ) : LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  if hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolVMeasure hσ hA.1 hA.2.1 hA.2.2 ε
  else if hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolVMeasure hσ ε hB
  else if hC : vMid = 0 ∧ 0 < vPlus then
    case5SolVMeasure hσ hvMinus hC.2 ε
  else if hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolVMeasure hσ hD1.2.1 hD1.2.2 ε
  else
    have hD2 := regime_D2_of_not_others hvMinus hvMid hvPlus hA hB hC hD1
    case7SolVMeasure hσ hvPlus hD2.2.2 ε

/-- Unified global signed Radon measure `w_ε ∈ M_loc(ClosedUpperHalfPlane)` combining the regular
spacetime field and any singular Dirac delta-shock / delta-contact curve masses across all
`0 ≤ vMinus`, `0 ≤ vMid`, `0 ≤ vPlus`. -/
noncomputable def perturbedRiemannSolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ) (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid)
    (hvPlus : 0 ≤ vPlus) (ε : ℝ) : LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  if hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolWMeasure hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 ε
  else if hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolWMeasure hσ wMinus wMid wPlus ε hB
  else if hC : vMid = 0 ∧ 0 < vPlus then
    case5SolWMeasure hσ wMinus wMid wPlus hvMinus hC.2 ε
  else if hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolWMeasure hσ wMinus wMid wPlus hD1.2.1 hD1.2.2 ε
  else
    have hD2 := regime_D2_of_not_others hvMinus hvMid hvPlus hA hB hC hD1
    case7SolWMeasure hσ wMinus wMid wPlus hvPlus hD2.2.2 ε

theorem perturbedRiemannSolV_def (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) :
    perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
        classicalShockSolV σ vMinus vMid vPlus ε x t
      else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
          (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
        classicalRareSolV σ vMinus vMid vPlus ε x t
      else if vMid = 0 ∧ 0 < vPlus then
        case5SolV σ vMinus vPlus ε x t
      else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
        case6SolV σ vMid vPlus ε x t
      else
        case7SolV σ vMid vPlus ε x t := by
  unfold perturbedRiemannSolV; rfl

theorem perturbedRiemannSolWReg_def (σ : ℝ → ℝ)
    (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) :
    perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
        classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
      else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
          (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
        classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
      else if vMid = 0 ∧ 0 < vPlus then
        case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t
      else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
        case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t
      else
        case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t := by
  unfold perturbedRiemannSolWReg; rfl

private lemma perturbedRiemann_regimeA_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      classicalShockSolV σ vMinus vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      classicalShockSolVMeasure hσ hA.1 hA.2.1 hA.2.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      classicalShockSolWMeasure hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 ε := by
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeB_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      classicalRareSolV σ vMinus vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      classicalRareSolVMeasure hσ ε hB ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      classicalRareSolWMeasure hσ wMinus wMid wPlus ε hB := by
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := by
    rintro ⟨_, _, hlt⟩
    rcases hB with ⟨_, _, hle⟩ | ⟨_, rfl, rfl⟩
    · exact not_lt_of_ge hle hlt
    · exact lt_irrefl 0 hlt
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeC_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hC : vMid = 0 ∧ 0 < vPlus) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      case5SolV σ vMinus vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      case5SolVMeasure hσ hvMinus hC.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      case5SolWMeasure hσ wMinus wMid wPlus hvMinus hC.2 ε := by
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := fun h ↦ h.2.1.ne' hC.1
  have hnotB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
    rintro (⟨_, _, hle⟩ | ⟨_, _, rfl⟩)
    · linarith [hC.1, hC.2]
    · exact lt_irrefl 0 hC.2
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeD1_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      case6SolV σ vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      case6SolVMeasure hσ hD1.2.1 hD1.2.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      case6SolWMeasure hσ wMinus wMid wPlus hD1.2.1 hD1.2.2 ε := by
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := fun h ↦ h.1.ne' hD1.1
  have hnotB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
    rintro (⟨hvm, _, _⟩ | ⟨_, hvd, _⟩)
    · exact hvm.ne' hD1.1
    · exact hD1.2.1.ne' hvd
  have hnotC : ¬ (vMid = 0 ∧ 0 < vPlus) := fun h ↦ hD1.2.1.ne' h.1
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeD2_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hD2 : vMinus = 0 ∧ 0 ≤ vPlus ∧ vPlus < vMid) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      case7SolV σ vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      case7SolVMeasure hσ hvPlus hD2.2.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      case7SolWMeasure hσ wMinus wMid wPlus hvPlus hD2.2.2 ε := by
  have hvd : 0 < vMid := hvPlus.trans_lt hD2.2.2
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := fun h ↦ h.1.ne' hD2.1
  have hnotB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
    rintro (⟨hvm, _, _⟩ | ⟨_, hvd0, _⟩)
    · exact hvm.ne' hD2.1
    · exact hvd.ne' hvd0
  have hnotC : ¬ (vMid = 0 ∧ 0 < vPlus) := fun h ↦ hvd.ne' h.1
  have hnotD1 : ¬ (vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus) :=
    fun h ↦ not_lt_of_ge h.2.2 hD2.2.2
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

/-! ### 3. Theorem 3.1 and Remark 1 Stability Theorems -/

/-- **Global Cauchy Weak Solution Existence**: for every continuous damping rate `σ : ℝ → ℝ`,
all physical states `(vMinus, wMinus), (vMid, wMid), (vPlus, wPlus) ∈ [0, ∞) × ℝ`, and every
perturbation parameter `ε > 0`, `(perturbedRiemannSolV, perturbedRiemannSolWMeasure)` is a global
Cauchy weak solution of the nonautonomous Langmuir chromatography system with three-state perturbed
Riemann initial data `(perturbedInitV, perturbedInitW)`. -/
theorem isCauchyWeakSolution_perturbedRiemannSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus ε : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV vMinus vMid vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε)
      (perturbedRiemannSolV σ vMinus vMid vPlus ε)
      (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ε) := by
  rcases perturbed_riemann_regime_cases hvMinus hvMid hvPlus with
    hA | hB | ⟨_, rfl, hvp⟩ | hD1 | ⟨rfl, _, hlt⟩
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus hA ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_classicalShockSol hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus hB ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_classicalRareSol hσ wMinus wMid wPlus hB hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus hvMinus hvMid hvPlus
        ⟨rfl, hvp⟩ ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_case5Sol hσ wMinus wMid wPlus hvMinus hvp hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε
    rcases hD1 with ⟨rfl, hvd, hle⟩
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_case6Sol hσ wMinus wMid wPlus hvd hle hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus
        ⟨rfl, hvPlus, hlt⟩ ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_case7Sol hσ wMinus wMid wPlus hvPlus hlt hε

/-- **Global Distributional Weak Solution Corollary**: `(perturbedRiemannSolV,
perturbedRiemannSolWMeasure)` satisfies `IsDistributionalWeakSolution` on the open upper half-plane
for all `0 ≤ vMinus, 0 ≤ vMid, 0 ≤ vPlus` and `0 < ε`. -/
theorem isDistributionalWeakSolution_perturbedRiemannSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus ε : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) :
    IsDistributionalWeakSolution σ
      (perturbedRiemannSolV σ vMinus vMid vPlus ε)
      (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ε) :=
  (isCauchyWeakSolution_perturbedRiemannSol hσ vMinus wMinus vMid wMid vPlus wPlus ε
    hvMinus hvMid hvPlus hε).isDistributionalWeakSolution

/-- **Vanishing-Perturbation Stability in `L¹_loc` and `M_loc`**: as `ε → 0⁺`, for every
continuous `σ : ℝ → ℝ` and all physical states `(vMinus, wMinus), (vMid, wMid),
(vPlus, wPlus) ∈ [0, ∞) × ℝ`:
1. `perturbedRiemannSolV` converges to `riemannSolV` in `L¹([-R, R] × [0, T])` for every
   `R ≥ 0, T ≥ 0`;
2. `perturbedRiemannSolVMeasure` converges to `riemannSolVMeasure` in
   `LocallyFiniteRadonMeasure ClosedUpperHalfPlane`;
3. `perturbedRiemannSolWMeasure` converges to `riemannSolWMeasure` in
   `LocallyFiniteRadonMeasure ClosedUpperHalfPlane`. -/
theorem tendsto_perturbedRiemannSol_as_eps_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolVMeasure hσ hvMinus hvPlus)) ∧
    Tendsto (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus)) := by
  rcases perturbed_riemann_regime_cases hvMinus hvMid hvPlus with
    hA | hB | ⟨_, rfl, hvp⟩ | hD1 | ⟨rfl, _, hlt⟩
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
        classicalShockSolV σ vMinus vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalShockSolVMeasure hσ hA.1 hA.2.1 hA.2.2 ε := funext fun ε ↦
      (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalShockSolWMeasure hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 ε :=
      funext fun ε ↦
        (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
          hvMinus hvMid hvPlus hA ε).2.2.2
    obtain ⟨h1, h2⟩ := tendsto_classicalShockSolV_L1_and_radon hσ hA.1 hA.2.1 hA.2.2
    obtain ⟨_, h3⟩ :=
      tendsto_classicalShockSolW_L1_and_radon hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
        classicalRareSolV σ vMinus vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalRareSolVMeasure hσ ε hB := funext fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalRareSolWMeasure hσ wMinus wMid wPlus ε hB := funext fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.2.2
    obtain ⟨h1, h2⟩ := tendsto_classicalRareSolV_L1_and_radon hσ hB
    obtain ⟨_, h3⟩ := tendsto_classicalRareSolW_L1_and_radon hσ wMinus wMid wPlus hB
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus 0 vPlus ε x t =
        case5SolV σ vMinus vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvp⟩ ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus 0 vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case5SolVMeasure hσ hvMinus hvp ε := funext fun ε ↦
      (perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvp⟩ ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus 0 wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvp ε := funext fun ε ↦
      (perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvp⟩ ε).2.2.2
    obtain ⟨h1, h2, h3, _⟩ := tendsto_case5Sol_as_eps_zero hσ wMinus wMid wPlus hvMinus hvp
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
        case6SolV σ vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case6SolVMeasure hσ hD1.2.1 hD1.2.2 ε := funext fun ε ↦
      (perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case6SolWMeasure hσ wMinus wMid wPlus hD1.2.1 hD1.2.2 ε := funext fun ε ↦
      (perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε).2.2.2
    rcases hD1 with ⟨rfl, hvd, hle⟩
    obtain ⟨h1, h2, h3⟩ := tendsto_case6Sol_as_eps_zero hσ wMinus wMid wPlus hvd hle
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ 0 vMid vPlus ε x t =
        case7SolV σ vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvPlus, hlt⟩ ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ 0 vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case7SolVMeasure hσ hvPlus hlt ε := funext fun ε ↦
      (perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvPlus, hlt⟩ ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ 0 wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case7SolWMeasure hσ wMinus wMid wPlus hvPlus hlt ε := funext fun ε ↦
      (perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvPlus, hlt⟩ ε).2.2.2
    obtain ⟨h1, h2, h3⟩ := tendsto_case7Sol_as_eps_zero hσ wMinus wMid wPlus hvPlus hlt
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3

/-- **Unified Global Weak Solution and Stability**: combines global Cauchy/distributional
weak-solution existence for all `ε > 0` with `L¹_loc` and `M_loc(ClosedUpperHalfPlane)` stability
as `ε → 0⁺` for arbitrary step-like three-state perturbed Riemann initial data on `[0, ∞) × ℝ`. -/
theorem main_thm_global_weak_and_stability {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    (∀ ε : ℝ, 0 < ε →
      IsCauchyWeakSolution σ (perturbedInitV vMinus vMid vPlus ε)
        (perturbedInitW wMinus wMid wPlus ε)
        (perturbedRiemannSolV σ vMinus vMid vPlus ε)
        (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
          hvMinus hvMid hvPlus ε) ∧
      IsDistributionalWeakSolution σ
        (perturbedRiemannSolV σ vMinus vMid vPlus ε)
        (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
          hvMinus hvMid hvPlus ε)) ∧
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolVMeasure hσ hvMinus hvPlus)) ∧
    Tendsto (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus)) :=
  ⟨fun ε hε ↦ ⟨isCauchyWeakSolution_perturbedRiemannSol hσ vMinus wMinus vMid wMid vPlus wPlus ε
      hvMinus hvMid hvPlus hε,
    isDistributionalWeakSolution_perturbedRiemannSol hσ vMinus wMinus vMid wMid vPlus wPlus ε
      hvMinus hvMid hvPlus hε⟩,
   tendsto_perturbedRiemannSol_as_eps_zero hσ vMinus wMinus vMid wMid vPlus wPlus
    hvMinus hvMid hvPlus⟩

/-- **Classical-Regime Joint `L¹_loc` Stability**: in every classical wave-interaction regime
(`isClassicalWaveInteraction`, covering Cases 1–4 and all classical boundaries), both components
`(perturbedRiemannSolV, perturbedRiemannSolWReg)` converge to `(riemannSolV, riemannSolWReg)` in
`L¹([-R, R] × [0, T])` for every `R ≥ 0, T ≥ 0` as `ε → 0⁺`. -/
theorem tendsto_perturbedRiemannSol_L1_classical {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hclass : isClassicalWaveInteraction vMinus vMid vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t|)
        (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨(tendsto_perturbedRiemannSol_as_eps_zero hσ vMinus wMinus vMid wMid vPlus wPlus
    hvMinus hvMid hvPlus).1, fun R T hR hT ↦ ?_⟩
  rcases (isClassicalWaveInteraction_iff hvMinus hvMid hvPlus).mp hclass with hA | hB
  · have hW_eq : ∀ ε x t,
        perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
          classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).2.1
    simpa only [hW_eq] using
      (tendsto_classicalShockSolW_L1_and_radon hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2).1 R T hR hT
  · have hW_eq : ∀ ε x t,
        perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
          classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.1
    simpa only [hW_eq] using
      (tendsto_classicalRareSolW_L1_and_radon hσ wMinus wMid wPlus hB).1 R T hR hT

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

/-- **Joint Intended-Domain Non-Vacuity Witness**: instantiates the bounded-growth chromatography
damping rate `numericalSigma` (`0.0880 / (1 + max t 0) ^ 2`) jointly on the Case 1 classical shock
benchmark `(1, 2), (2, 3), (4, 1)` and the Case 7 delta-shock benchmark `(0, 2), (3, 1), (1, 3)`,
verifying positive interaction times, global Cauchy weak-solution existence, `M_loc` / `L¹_loc`
convergence, and strict positivity of the delta-shock singular weight. -/
theorem exists_nondegenerate_perturbedRiemann_witness :
    Continuous numericalSigma ∧
    Tendsto (rescaledTime numericalSigma) atTop atTop ∧
    (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      rescaledTime numericalSigma t₁ = shockRightTau1 2 4 (1 / 2) ∧
      rescaledTime numericalSigma t₂ = case1Tau2 1 2 4 (1 / 2)) ∧
    IsCauchyWeakSolution numericalSigma (perturbedInitV 1 2 4 (1 / 2))
      (perturbedInitW 2 3 1 (1 / 2)) (perturbedRiemannSolV numericalSigma 1 2 4 (1 / 2))
      (perturbedRiemannSolWMeasure continuous_numericalSigma 1 2 2 3 4 1
        (by norm_num) (by norm_num) (by norm_num) (1 / 2)) ∧
    (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      rescaledTime numericalSigma t₁ = contactEntryTau 3 (1 / 2) ∧
      rescaledTime numericalSigma t₂ = contactExitTau 3 1 (1 / 2) ∧
      0 < case7DeltaWeight numericalSigma 2 3 1 (1 / 2) t₂) ∧
    IsCauchyWeakSolution numericalSigma (perturbedInitV 0 3 1 (1 / 2))
      (perturbedInitW 2 1 3 (1 / 2)) (perturbedRiemannSolV numericalSigma 0 3 1 (1 / 2))
      (perturbedRiemannSolWMeasure continuous_numericalSigma 0 2 3 1 1 3
        le_rfl (by norm_num) (by norm_num) (1 / 2)) := by
  obtain ⟨⟨t₁, ht₁, _⟩, ⟨t₂, ht₂, _⟩, hord, _, _⟩ := case1_benchmark_profile_time_ordering
  obtain ⟨⟨s₁, hs₁, _⟩, ⟨s₂, hs₂, _⟩, hord7, _⟩ := case7_benchmark_profile_time_ordering
  have h1 := hord t₁ t₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2
  have h7 := hord7 s₁ s₂ hs₁.1 hs₁.2 hs₂.1 hs₂.2
  refine ⟨continuous_numericalSigma, tendsto_rescaledTime_numericalSigma_atTop,
    ⟨t₁, t₂, by linarith, by linarith, ht₁.2, ht₂.2⟩,
    isCauchyWeakSolution_perturbedRiemannSol continuous_numericalSigma 1 2 2 3 4 1 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨s₁, s₂, by linarith, by linarith, hs₁.2, hs₂.2, ?_⟩,
    isCauchyWeakSolution_perturbedRiemannSol continuous_numericalSigma 0 2 3 1 1 3 (1 / 2)
      le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  rw [(case7_benchmark_weights (hs₂.2.trans case7_benchmark_invariants.2.2.1)).1]
  exact mul_pos (by norm_num) (dampingFactor_pos numericalSigma s₂)

end Papers.arxiv_2607_29029
